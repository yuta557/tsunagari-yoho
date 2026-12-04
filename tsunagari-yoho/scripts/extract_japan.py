"""Speedtest by Ookla のオープンデータ（モバイル）から日本周辺の分だけを取り出し、
地図アプリが読み込める小さなJSONファイルに分けて保存する。

直近1年分（4つの四半期）を合わせて、測定のあるマスを増やしている。

GitHub Actions で実行する想定（.github/workflows/pages.yml）。
手元で動かす場合: pip install pyarrow numpy pandas requests && python scripts/extract_japan.py
"""
import datetime as dt
import json
import os
import shutil
import sys
import tempfile
from collections import defaultdict

import numpy as np
import pandas as pd
import pyarrow.parquet as pq
import requests

BASE = "https://ookla-open-data.s3.amazonaws.com/parquet/performance/type=mobile"
OUT = os.path.join(os.path.dirname(__file__), "..", "data")
Z = 16            # Ookla のマスはズーム16（約610m四方）
SHARD_SHIFT = 6   # ズーム10ごとにファイルを分ける（64×64マス）

# 日本の範囲（経度122〜154度、緯度24〜46度）をズーム16のマス番号に直したもの
def lonlat_to_tile(lon, lat, z=Z):
    n = 2 ** z
    x = int((lon + 180) / 360 * n)
    r = np.radians(lat)
    y = int((1 - np.log(np.tan(r) + 1 / np.cos(r)) / np.pi) / 2 * n)
    return x, y

X0, Y0 = lonlat_to_tile(122.0, 46.0)
X1, Y1 = lonlat_to_tile(154.0, 24.0)


MAX_QUARTERS = 4  # 直近1年分（4つの四半期）を合わせる


def find_quarters(limit=MAX_QUARTERS):
    """公開されている四半期のファイルを、新しい順に limit 個まで探す"""
    today = dt.date.today()
    found = []
    for year in range(today.year, today.year - 3, -1):
        for q in (4, 3, 2, 1):
            month = (q - 1) * 3 + 1
            if dt.date(year, month, 1) > today:
                continue
            name = f"{year}-{month:02d}-01_performance_mobile_tiles.parquet"
            url = f"{BASE}/year={year}/quarter={q}/{name}"
            try:
                ok = requests.head(url, timeout=30, allow_redirects=True).status_code == 200
            except requests.RequestException:
                ok = False
            if ok:
                found.append((url, f"{year}-{month:02d}-01"))
                if len(found) == limit:
                    return found
    return found


def decode_quadkeys(qks):
    """quadkey（16桁の文字列）をマスの x, y に変換する"""
    raw = np.frombuffer("".join(qks).encode("ascii"), dtype=np.uint8).reshape(-1, Z) - 48
    x = np.zeros(len(qks), dtype=np.int64)
    y = np.zeros(len(qks), dtype=np.int64)
    for i in range(Z):
        bit = 1 << (Z - 1 - i)
        x |= np.where(raw[:, i] & 1, bit, 0)
        y |= np.where(raw[:, i] & 2, bit, 0)
    return x, y


def download(url):
    tmp = tempfile.NamedTemporaryFile(suffix=".parquet", delete=False)
    with requests.get(url, stream=True, timeout=120) as r:
        r.raise_for_status()
        for chunk in r.iter_content(1 << 20):
            tmp.write(chunk)
    tmp.close()
    return tmp.name


def japan_rows(path):
    """1つの四半期のファイルから、日本の分だけを x, y, 下り, 上り, 遅延, 測定回数 の表にして返す"""
    cols = ["quadkey", "avg_d_kbps", "avg_u_kbps", "avg_lat_ms", "tests"]
    t = pq.read_table(path, columns=cols).to_pandas()
    t = t.dropna(subset=cols)
    t = t[t["quadkey"].str.len() == Z]
    x, y = decode_quadkeys(t["quadkey"].tolist())
    keep = (x >= X0) & (x <= X1) & (y >= Y0) & (y <= Y1)
    t, x, y = t[keep], x[keep], y[keep]
    # 四角い範囲に入ってしまう韓国・ロシア・中国の沿岸などを外す（マスの中心の経度・緯度で判断）
    n = 2 ** Z
    lon = (x + 0.5) / n * 360 - 180
    lat = np.degrees(np.arctan(np.sinh(np.pi * (1 - 2 * (y + 0.5) / n))))
    outside = (((lon < 129.6) & (lat > 34.9)) | ((lon < 128.0) & (lat > 32.9)) | ((lon < 131.0) & (lat > 38.0))
               | ((lon < 139.3) & (lat > 42.0)) | (lat > 45.56) | ((lon < 123.0) & (lat > 25.0)))
    t, x, y = t[~outside], x[~outside], y[~outside]
    return pd.DataFrame({"x": x, "y": y, "d": t["avg_d_kbps"].to_numpy(float), "u": t["avg_u_kbps"].to_numpy(float),
                         "lat": t["avg_lat_ms"].to_numpy(float), "tests": t["tests"].to_numpy(float)})


def merge(frames):
    """同じマスが複数の四半期にあるときは、測定回数で重みを付けて平均する（測定回数は合計）"""
    df = pd.concat(frames, ignore_index=True)
    df["w"] = df["tests"].clip(lower=1)
    for c in ("d", "u", "lat"):
        df[c] = df[c] * df["w"]
    g = df.groupby(["x", "y"], sort=False)[["d", "u", "lat", "w", "tests"]].sum().reset_index()
    for c in ("d", "u", "lat"):
        g[c] = g[c] / g["w"]
    return g


def main(paths=None):
    """paths: [(ファイルの場所, "2026-07-01"), ...] を渡すと、ダウンロードせずにそのファイルを使う"""
    frames, quarters = [], []
    if paths:
        for path, quarter in paths:
            frames.append(japan_rows(path))
            quarters.append(quarter)
    else:
        for url, quarter in find_quarters():
            print("ダウンロード:", url)
            try:
                path = download(url)
            except requests.RequestException as e:
                print("  取れませんでした:", e)
                continue
            try:
                frames.append(japan_rows(path))
                quarters.append(quarter)
                print("  日本周辺のマス数:", len(frames[-1]))
            finally:
                os.unlink(path)
    if not frames:
        sys.exit("Ooklaのデータが見つかりませんでした")
    g = merge(frames)
    quarters.sort()
    print("合わせたあとのマス数:", len(g), "／使った期間:", quarters)

    shards = defaultdict(dict)
    for xi, yi, d, u, lat, n in zip(g["x"], g["y"], g["d"], g["u"], g["lat"], g["tests"]):
        xi, yi = int(xi), int(yi)
        key = f"{xi >> SHARD_SHIFT}_{yi >> SHARD_SHIFT}"
        shards[key][f"{xi},{yi}"] = [int(round(d)), int(round(u)), int(round(lat)), int(n)]

    tiles_dir = os.path.join(OUT, "tiles")
    if os.path.isdir(tiles_dir):
        shutil.rmtree(tiles_dir)
    os.makedirs(tiles_dir)
    for key, rows in shards.items():
        with open(os.path.join(tiles_dir, key + ".json"), "w") as f:
            json.dump(rows, f, separators=(",", ":"))
    meta = {"quarter": quarters[-1], "quarters": quarters, "tiles": int(len(g)), "shards": len(shards),
            "shard_keys": sorted(shards),
            "zoom": Z, "shard_shift": SHARD_SHIFT,
            "generated": dt.date.today().isoformat(),
            "source": "Speedtest by Ookla Global Fixed and Mobile Network Performance Maps (CC BY-NC-SA 4.0)"}
    with open(os.path.join(OUT, "meta.json"), "w") as f:
        json.dump(meta, f, ensure_ascii=False, indent=1)
    print("保存:", {k: v for k, v in meta.items() if k != "shard_keys"})


if __name__ == "__main__":
    # 手元のファイルで試すとき: python extract_japan.py ファイル1 2026-07-01 ファイル2 2026-04-01 ...
    args = sys.argv[1:]
    ok = True
    try:
        main(list(zip(args[0::2], args[1::2])) if args else None)
    except (Exception, SystemExit) as e:         # 通信データが取れなくても、道の地図づくりは試す
        import traceback
        traceback.print_exc()
        print("通信データの更新に失敗:", e)
        ok = False
    if not args:
        # 道順を自分で探すための「大きな道だけの地図」も作る（失敗しても全体は止めない）
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        import build_roads
        build_roads.main()
    sys.exit(0 if ok else 1)
