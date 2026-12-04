"""OpenStreetMap から「大きな道」だけを取り出し、アプリが道順を自分で探すための
「道のつながりデータ」を作る。

使う道：高速道路・国道・都道府県道と、2車線以上の市町村道
        （OpenStreetMap の motorway / trunk / primary / secondary / tertiary と、
          車線数が2以上と記録されている unclassified / residential）
使わない道：それ以外の細い道

出力：data/roads/{x}_{y}.json（ズーム11のマスごと）と data/roads/index.json
GitHub Actions では extract_japan.py の最後に呼ばれる。
手元で試すとき: python scripts/build_roads.py 地図ファイル.osm.pbf [出力フォルダ]
"""
import array
import datetime as dt
import json
import math
import os
import shutil
import sys
import tempfile
import time
import traceback

import numpy as np

# 日本全体の OpenStreetMap データ（2GB強）。配布元は混んでいると極端に遅くなるので、
# 最初の45秒で遅すぎる（毎秒2MB未満）と分かったら次の配布元を試す。最後の1つは遅くても最後まで待つ
URLS = ["https://download.geofabrik.de/asia/japan-latest.osm.pbf",
        "https://download.openstreetmap.fr/extracts/asia/japan-latest.osm.pbf",
        "https://download.geofabrik.de/asia/japan-latest.osm.pbf"]


class TooSlow(Exception):
    pass
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "data", "roads")
LOG = os.path.join(HERE, "..", "data", "roads_log.txt")
Z = 11             # ファイルを分けるマスの大きさ（ズーム11＝約16km四方）
TOL = 10.0         # 形を間引くときに許すずれ（メートル）

# 道の種類 → 番号（小さいほど大きな道）
CLASS = {"motorway": 0, "trunk": 1, "primary": 2, "secondary": 3, "tertiary": 4,
         "unclassified": 5, "residential": 5}
# 速度の目安（km/h）。道順サービス OSRM の車用の設定に合わせている
SPEED = {"motorway": 90, "motorway_link": 45, "trunk": 85, "trunk_link": 40,
         "primary": 65, "primary_link": 30, "secondary": 55, "secondary_link": 25,
         "tertiary": 40, "tertiary_link": 20, "unclassified": 25, "residential": 25}
F_LINK, F_ONEWAY, F_TUNNEL, F_TOLL, F_MOTORROAD = 8, 16, 32, 64, 128
NO = ("no", "private")

_log_lines = []


def log(*a):
    line = time.strftime("%H:%M:%S ") + " ".join(str(x) for x in a)
    print(line, flush=True)
    _log_lines.append(line)


def save_log():
    try:
        os.makedirs(os.path.dirname(LOG), exist_ok=True)
        with open(LOG, "w", encoding="utf-8") as f:
            f.write("\n".join(_log_lines) + "\n")
    except OSError:
        pass


def download(url, min_rate=None, guard_s=45):
    """min_rate（バイト/秒）を渡すと、最初の45秒でそれより遅いときに TooSlow を出してやめる"""
    import requests
    tmp = tempfile.NamedTemporaryFile(suffix=".osm.pbf", delete=False)
    got, mark, t0, checked = 0, 0, time.time(), False
    try:
        with requests.get(url, stream=True, timeout=(30, 300)) as r:
            r.raise_for_status()
            total = int(r.headers.get("content-length") or 0)
            for chunk in r.iter_content(1 << 20):
                tmp.write(chunk)
                got += len(chunk)
                el = time.time() - t0
                if min_rate and not checked and el >= guard_s:
                    checked = True
                    if got / el < min_rate:
                        raise TooSlow(f"遅すぎます（{round(got / 1e6 / el, 2)} MB/秒）")
                if got - mark >= 250e6:             # どこまで進んだかを、ときどき書き出す
                    mark = got
                    log(f"  {round(got / 1e6)} / {round(total / 1e6)} MB（{round(got / 1e6 / max(1, el), 1)} MB/秒）")
        tmp.close()
    except BaseException:
        tmp.close()
        os.unlink(tmp.name)
        raise
    log("ダウンロード完了", round(got / 1e6), "MB／", round((time.time() - t0) / 60, 1), "分")
    return tmp.name


def num(v):
    """'40' や '5.5 m' のような値の先頭の数字を取り出す（無ければ None）"""
    if not v:
        return None
    s = ""
    for ch in v.strip():
        if ch.isdigit() or (ch == "." and "." not in s):
            s += ch
        else:
            break
    try:
        return float(s) if s else None
    except ValueError:
        return None


def read_ways(path):
    """大きな道だけを読む。戻り値：道ごとの (属性番号, 点の番号の列, 緯度の列, 経度の列) と属性の表"""
    import osmium
    f = osmium.filter
    values = list(SPEED)
    fp = (osmium.FileProcessor(path)
          .with_locations(storage="sparse_mmap_array")   # 日本全体でもメモリが足りる方式
          .with_filter(f.EntityFilter(osmium.osm.WAY))
          .with_filter(f.TagFilter(*[("highway", v) for v in values])))
    attrs, attr_ids = [], {}
    # 点の数が多い（日本全体で数千万）ので、メモリを食わない型付きの配列にためる
    way_attr, offs = array.array("i"), array.array("q", [0])
    refs, lats, lons = array.array("q"), array.array("d"), array.array("d")
    n_seen = 0
    for o in fp:
        if not o.is_way():
            continue
        t = o.tags
        hw = t.get("highway")
        if hw not in SPEED:
            continue
        n_seen += 1
        base = hw[:-5] if hw.endswith("_link") else hw
        if base in ("unclassified", "residential"):
            lanes = num(t.get("lanes"))
            if lanes is None or lanes < 2:
                continue
        if (t.get("access") in NO or t.get("motor_vehicle") in NO or t.get("motorcar") in NO
                or t.get("vehicle") in NO or t.get("area") == "yes"):
            continue
        ow = t.get("oneway")
        oneway = ow in ("yes", "true", "1", "-1", "reverse") or (
            ow not in ("no", "false", "0") and (base == "motorway" or t.get("junction") in ("roundabout", "circular")))
        flags = CLASS[base]
        if hw.endswith("_link"):
            flags |= F_LINK
        if oneway:
            flags |= F_ONEWAY
        if t.get("tunnel") in ("yes", "true", "building_passage", "avalanche_protector") or t.get("covered") == "yes":
            flags |= F_TUNNEL
        if t.get("toll") == "yes":
            flags |= F_TOLL
        if t.get("motorroad") == "yes":            # 自動車専用道路
            flags |= F_MOTORROAD
        ms = num(t.get("maxspeed"))
        speed = int(round(ms * 0.8)) if ms and 10 <= ms <= 130 else SPEED[hw]
        speed = max(10, min(110, speed))
        name = (t.get("name") or "").split(";")[0].strip()
        if not name:
            ref = (t.get("ref") or "").split(";")[0].strip()
            if ref and base == "trunk" and ref.isdigit():
                name = f"国道{ref}号"
            elif ref and base == "motorway":
                name = ref
        key = (flags, speed, name)
        a = attr_ids.get(key)
        if a is None:
            a = attr_ids[key] = len(attrs)
            attrs.append(key)
        r, la, lo = [], [], []
        for n in o.nodes:
            loc = n.location
            if loc.valid():
                r.append(n.ref)
                la.append(loc.lat)
                lo.append(loc.lon)
        if len(r) < 2:
            continue
        if ow in ("-1", "reverse"):
            r.reverse(); la.reverse(); lo.reverse()
        way_attr.append(a)
        refs.extend(r); lats.extend(la); lons.extend(lo)
        offs.append(len(refs))
    log("道路として読んだ線:", n_seen, "／使う線:", len(way_attr), "／点:", len(refs))
    f8 = lambda a: np.frombuffer(a, dtype=np.float64) if len(a) else np.zeros(0)
    return (np.frombuffer(way_attr, dtype=np.int32) if len(way_attr) else np.zeros(0, np.int32),
            np.frombuffer(refs, dtype=np.int64) if len(refs) else np.zeros(0, np.int64),
            np.round(f8(lats) * 1e5).astype(np.int32), np.round(f8(lons) * 1e5).astype(np.int32),
            np.frombuffer(offs, dtype=np.int64), attrs)


def simplify(la, lo):
    """ダグラス・ポイカー法で点を間引く（la, lo は 1e5倍した整数の配列）。残す点の番号を返す"""
    n = len(la)
    if n <= 2:
        return np.arange(n)
    ky = 1.1054                                   # 1e5倍した緯度1 ≒ 1.1054 m
    kx = 1.1132 * math.cos(math.radians(la[0] / 1e5))
    x = lo.astype(np.float64) * kx
    y = la.astype(np.float64) * ky
    keep = np.zeros(n, dtype=bool)
    keep[0] = keep[-1] = True
    stack = [(0, n - 1)]
    while stack:
        i, j = stack.pop()
        if j - i < 2:
            continue
        dx, dy = x[j] - x[i], y[j] - y[i]
        px, py = x[i + 1:j] - x[i], y[i + 1:j] - y[i]
        L = math.hypot(dx, dy)
        d = np.hypot(px, py) if L < 1e-9 else np.abs(px * dy - py * dx) / L
        k = int(np.argmax(d))
        if d[k] > TOL:
            m = i + 1 + k
            keep[m] = True
            stack.append((i, m))
            stack.append((m, j))
    return np.nonzero(keep)[0]


def build(path, out=OUT):
    try:                                            # 地図データがいつ時点のものかを記録しておく
        import osmium
        h = osmium.io.Reader(path).header()
        log("地図データの時点:", h.get("osmosis_replication_timestamp") or h.get("timestamp") or "不明")
    except Exception as e:                          # noqa: BLE001
        log("地図データの時点は読めませんでした:", e)
    return assemble(*read_ways(path), out=out)


def assemble(way_attr, refs, lat5, lon5, offs, attrs, out=OUT):
    n_way = len(way_attr)
    if n_way == 0:
        raise RuntimeError("使える道が1本もありませんでした")

    # ---- 交差点（2本以上の線が通る点）と線の端で、線を区間に切る
    uniq, first, inv, cnt = np.unique(refs, return_index=True, return_inverse=True, return_counts=True)
    nlat, nlon = lat5[first], lon5[first]          # 点ごとの位置
    cut = cnt[inv] >= 2
    cut[offs[:-1]] = True
    cut[offs[1:] - 1] = True
    way_of = np.repeat(np.arange(n_way), np.diff(offs))
    cpos = np.nonzero(cut)[0]
    same = way_of[cpos[:-1]] == way_of[cpos[1:]]
    seg_s, seg_e = cpos[:-1][same], cpos[1:][same]
    seg_attr = way_attr[way_of[seg_s]]
    n_seg = len(seg_s)
    na, nb = inv[seg_s], inv[seg_e]
    log("区間:", n_seg, "／点の種類:", len(uniq))

    # ---- 交差点ではない「ただのつなぎ目」（同じ属性の区間が2本だけ集まる点）を見つける
    A_seg = np.full(len(uniq), -1, dtype=np.int32); A_end = np.zeros(len(uniq), dtype=np.int8)
    B_seg = np.full(len(uniq), -1, dtype=np.int32); B_end = np.zeros(len(uniq), dtype=np.int8)
    ends_node = np.concatenate([na, nb])
    ends_seg = np.concatenate([np.arange(n_seg), np.arange(n_seg)]).astype(np.int32)
    ends_pos = np.concatenate([np.zeros(n_seg, np.int8), np.ones(n_seg, np.int8)])
    order = np.argsort(ends_node, kind="stable")
    en, es, ep = ends_node[order], ends_seg[order], ends_pos[order]
    deg = np.bincount(ends_node, minlength=len(uniq))
    start = np.nonzero(np.r_[True, en[1:] != en[:-1]])[0]
    two = start[deg[en[start]] == 2]
    s1, s2, e1, e2, nd = es[two], es[two + 1], ep[two], ep[two + 1], en[two]
    oneway = np.array([a[0] & F_ONEWAY for a in attrs], dtype=bool)[seg_attr[s1]]
    ok = (s1 != s2) & (seg_attr[s1] == seg_attr[s2]) & (~oneway | (e1 != e2))
    A_seg[nd[ok]], A_end[nd[ok]], B_seg[nd[ok]], B_end[nd[ok]] = s1[ok], e1[ok], s2[ok], e2[ok]
    log("つなぎ目:", int(ok.sum()))

    def through(node, seg):
        """つなぎ目 node で、区間 seg の反対側につながる (区間, その区間のどちらの端か) を返す"""
        a = A_seg[node]
        if a < 0:
            return None
        return (int(B_seg[node]), int(B_end[node])) if a == seg else (int(a), int(A_end[node]))

    def seg_nodes(s, rev):
        v = inv[seg_s[s]:seg_e[s] + 1]
        return v[::-1] if rev else v

    # ---- つなぎ目でつながる区間を1本にまとめ、形を間引いて、マスごとに振り分ける
    used = np.zeros(n_seg, dtype=bool)
    tiles = {}
    node_id = {}
    n2 = 2 ** Z
    total_m = 0.0
    n_edge = 0
    n_pts = 0

    def tile_of(la, lo):
        lat, lon = la / 1e5, lo / 1e5
        r = math.radians(lat)
        return int((lon + 180) / 360 * n2), int((1 - math.log(math.tan(r) + 1 / math.cos(r)) / math.pi) / 2 * n2)

    for s in range(n_seg):
        if used[s]:
            continue
        used[s] = True
        parts = [seg_nodes(s, False)]
        last, end = s, int(nb[s])
        while True:                                 # 前へ伸ばす
            nx = through(end, last)
            if nx is None or used[nx[0]]:
                break
            t, pos = nx
            used[t] = True
            parts.append(seg_nodes(t, pos == 1)[1:])
            end = int(nb[t] if pos == 0 else na[t])
            last = t
        last, beg = s, int(na[s])
        front = []
        while True:                                 # 後ろへ伸ばす
            nx = through(beg, last)
            if nx is None or used[nx[0]]:
                break
            t, pos = nx
            used[t] = True
            front.append(seg_nodes(t, pos == 0)[:-1])
            beg = int(na[t] if pos == 1 else nb[t])
            last = t
        nodes = np.concatenate(front[::-1] + parts) if (front or len(parts) > 1) else parts[0]
        la, lo = nlat[nodes], nlon[nodes]
        kx = 1.1132 * math.cos(math.radians(la[0] / 1e5))
        length = float(np.hypot(np.diff(lo) * kx, np.diff(la) * 1.1054).sum())
        if length < 1:
            continue
        flags, speed, name = attrs[int(seg_attr[s])]
        if not flags & F_TUNNEL:                    # トンネルは、ルートと点どうしで照らし合わせるので間引かない
            k = simplify(la, lo)
            la, lo = la[k], lo[k]
        a = node_id.setdefault(int(nodes[0]), len(node_id))
        b = node_id.setdefault(int(nodes[-1]), len(node_id))
        pts = [int(la[0]), int(lo[0])]
        dla, dlo = np.diff(la), np.diff(lo)
        for i in range(len(dla)):
            pts.append(int(dla[i])); pts.append(int(dlo[i]))
        ta, tb = tile_of(la[0], lo[0]), tile_of(la[-1], lo[-1])
        for tk in {ta, tb}:
            t = tiles.get(tk)
            if t is None:
                t = tiles[tk] = {"names": [""], "ix": {"": 0}, "e": []}
            ni = t["ix"].get(name)
            if ni is None:
                ni = t["ix"][name] = len(t["names"])
                t["names"].append(name)
            t["e"].append([a, b, flags, speed, ni, int(round(length)), pts])
        total_m += length
        n_edge += 1
        n_pts += len(la)
    log("道のつながり：辺", n_edge, "／交差点", len(node_id), "／形の点", n_pts, "／長さ", round(total_m / 1000), "km")

    # ---- 保存（うまくいったときだけ、前のデータと入れ替える）
    tmp = out.rstrip("/\\") + "_new"
    if os.path.isdir(tmp):
        shutil.rmtree(tmp)
    os.makedirs(tmp)
    size = 0
    for (x, y), t in tiles.items():
        p = os.path.join(tmp, f"{x}_{y}.json")
        with open(p, "w", encoding="utf-8") as f:
            json.dump({"names": t["names"], "e": t["e"]}, f, ensure_ascii=False, separators=(",", ":"))
        size += os.path.getsize(p)
    # v=2：トンネルの形を間引かずに入れている（ルートと点どうしで照らし合わせられる）
    index = {"v": 2, "z": Z, "tiles": sorted(f"{x}_{y}" for x, y in tiles), "edges": n_edge, "nodes": len(node_id),
             "km": round(total_m / 1000), "built": dt.date.today().isoformat(),
             "source": "© OpenStreetMap contributors (ODbL)"}
    with open(os.path.join(tmp, "index.json"), "w", encoding="utf-8") as f:
        json.dump(index, f, ensure_ascii=False, separators=(",", ":"))
    if os.path.isdir(out):
        shutil.rmtree(out)
    os.rename(tmp, out)
    log("保存：マス", len(tiles), "個／合計", round(size / 1e6, 1), "MB")
    return index


def main(path=None, out=OUT):
    """失敗しても例外を外へ出さない（通信データの更新やサイトの公開を止めないため）"""
    tmp = None
    try:
        if path is None:
            import subprocess
            subprocess.run([sys.executable, "-m", "pip", "install", "-q", "osmium>=4,<5"], check=True)
            for i, url in enumerate(URLS):
                try:
                    log("ダウンロード開始:", url)
                    path = tmp = download(url, 2e6 if i < len(URLS) - 1 else None)
                    break
                except Exception as e:              # noqa: BLE001
                    log("取れませんでした:", e)
            if path is None:
                raise RuntimeError("地図データをダウンロードできませんでした")
        build(path, out)
        log("完了")
        ok = True
    except Exception:                               # noqa: BLE001
        log("失敗しました\n" + traceback.format_exc())
        ok = False
    finally:
        if tmp and os.path.exists(tmp):
            os.unlink(tmp)
        half = out.rstrip("/\\") + "_new"           # 途中で止まったときの作りかけを消す
        if os.path.isdir(half):
            shutil.rmtree(half, ignore_errors=True)
        save_log()
    return ok


if __name__ == "__main__":
    a = sys.argv[1:]
    sys.exit(0 if main(a[0] if a else None, a[1] if len(a) > 1 else OUT) else 1)
