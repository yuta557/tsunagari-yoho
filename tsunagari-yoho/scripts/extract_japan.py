"""Speedtest by Ookla のオープンデータ（モバイル）から日本周辺の分だけを取り出し、
地図アプリが読み込める小さなJSONファイルに分けて保存する。

GitHub Actions で実行する想定（.github/workflows/update-data.yml）。
手元で動かす場合: pip install pyarrow numpy requests && python scripts/extract_japan.py
"""
import datetime as dt
import json
import os
import shutil
import sys
import tempfile
from collections import defaultdict

import numpy as np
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


def find_latest():
    """公開されている一番新しい四半期のファイルを探す"""
    today = dt.date.today()
    for year in range(today.year, today.year - 3, -1):
        for q in (4, 3, 2, 1):
            month = (q - 1) * 3 + 1
            if dt.date(year, month, 1) > today:
                continue
            name = f"{year}-{month:02d}-01_performance_mobile_tiles.parquet"
            url = f"{BASE}/year={year}/quarter={q}/{name}"
            if requests.head(url, timeout=30).status_code == 200:
                return url, f"{year}-{month:02d}-01"
    sys.exit("Ooklaのデータが見つかりませんでした")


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


def main(path=None, quarter=None):
    tmp = None
    if path is None:
        url, quarter = find_latest()
        print("ダウンロード:", url)
        tmp = tempfile.NamedTemporaryFile(suffix=".parquet", delete=False)
        with requests.get(url, stream=True, timeout=120) as r:
            r.raise_for_status()
            for chunk in r.iter_content(1 << 20):
                tmp.write(chunk)
        tmp.close()
        path = tmp.name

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
    print("日本周辺のマス数:", len(t))

    shards = defaultdict(dict)
    for xi, yi, d, u, lat, n in zip(x, y, t["avg_d_kbps"], t["avg_u_kbps"], t["avg_lat_ms"], t["tests"]):
        key = f"{xi >> SHARD_SHIFT}_{yi >> SHARD_SHIFT}"
        shards[key][f"{xi},{yi}"] = [int(d), int(u), int(lat), int(n)]

    tiles_dir = os.path.join(OUT, "tiles")
    if os.path.isdir(tiles_dir):
        shutil.rmtree(tiles_dir)
    os.makedirs(tiles_dir)
    for key, rows in shards.items():
        with open(os.path.join(tiles_dir, key + ".json"), "w") as f:
            json.dump(rows, f, separators=(",", ":"))
    meta = {"quarter": quarter, "tiles": int(len(t)), "shards": len(shards),
            "zoom": Z, "shard_shift": SHARD_SHIFT,
            "generated": dt.date.today().isoformat(),
            "source": "Speedtest by Ookla Global Fixed and Mobile Network Performance Maps (CC BY-NC-SA 4.0)"}
    with open(os.path.join(OUT, "meta.json"), "w") as f:
        json.dump(meta, f, ensure_ascii=False, indent=1)
    print("保存:", meta)
    if tmp:
        os.unlink(tmp.name)


if __name__ == "__main__":
    if len(sys.argv) == 3:
        main(sys.argv[1], sys.argv[2])
    else:
        main()
