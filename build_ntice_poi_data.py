#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
ntice 位置工作台（v8.68）圖資產生腳本（Google Colab / 本機 Python 3 皆可直接執行）
免 API Key，一次產出兩個 GitHub Pages 靜態圖資檔：
  1. toilets.json ：環境部 FAC_P_07.json 去重（同店名＋正規化地址＋80m）
                    ＋ OpenStreetMap 全台景區／步道／露營區 amenity=toilets 補漏（僅保留距離環境部 > 80m 點位，標記 "s":"o"）
  2. parking.json ：OpenStreetMap 全台 amenity=parking 分格網預抓靜態檔（免 Overpass 限流、App 查詢毫秒級）

使用方式（Google Colab）：
  直接將整份程式貼入一個 Colab Cell 執行即可，結束時會自動下載 toilets.json 與 parking.json。
  上傳至 https://github.com/ntice/location （與既有 toilets.json 同目錄）即可被 v8.68 自動讀取。

使用方式（本機終端機）：
  pip install requests
  python3 build_ntice_poi_data.py
  產出檔案位於 ./ntice_poi_output/
"""

import argparse
import gzip
import json
import math
import os
import re
import time
from collections import defaultdict
from typing import Dict, List, Optional, Tuple

try:
    import requests
except ImportError:
    raise SystemExit("請先安裝 requests：pip install requests")

# ==================== 可調參數 ====================
OUTPUT_DIR = os.environ.get("NTICE_OUT_DIR", "./ntice_poi_output")
MOENV_API_KEY = os.environ.get("MOENV_API_KEY", "").strip()
MOENV_URL = (
    f"https://data.moenv.gov.tw/api/v2/FAC_P_07"
    f"?api_key={MOENV_API_KEY}&limit=100000&sort=ImportDate%20desc&format=JSON"
)
# 若 MOENV API 需要自行下載，可將檔案放於此路徑並自動讀取（Colab 亦會提供上傳提示）
MOENV_LOCAL_FALLBACK = "FAC_P_07.json"

TOILET_DEDUP_DIST_M = 80.0     # 環境部內部同址合併半徑（公尺）
OSM_TOILET_MIN_DIST_M = 80.0   # OSM 補漏點須距離所有環境部點位超過此公尺數才收錄
PARKING_DEDUP_DIST_M = 35.0    # 同名同類型停車場去重半徑（公尺）
INCLUDE_RESTRICTED_PARKING = True  # True=保留私人管制停車場並標 r:1（供 App「全部／公開停車」切換）

# Overpass 多鏡像備援池（避開單點限流）
OVERPASS_MIRRORS = [
    "https://overpass.private.coffee/api/interpreter",
    "https://overpass-api.de/api/interpreter",
    "https://maps.vk.com/osm/tools/overpass/api/interpreter",
]
OVERPASS_TIMEOUT_S = 60
OVERPASS_PAUSE_S = 1.6         # 每格查詢間隔秒數，降低 429 風險

# 台灣本島＋離島覆蓋格網（south, west, north, east）
# 拆分為適中區域避免單次 Overpass 逾時
TAIWAN_TILES_TOILET = [
    (21.85, 120.00, 22.90, 121.65),  # 高屏南澎南端
    (22.90, 120.00, 23.85, 121.65),  # 雲嘉南花東中段
    (23.85, 120.15, 24.70, 121.90),  # 苗中彰投花北
    (24.70, 120.85, 25.35, 122.05),  # 北北基桃竹宜
    (23.15, 119.30, 23.85, 119.75),  # 澎湖
    (24.30, 118.15, 24.60, 118.55),  # 金門
    (25.90, 119.85, 26.45, 120.55),  # 馬祖
    (21.95, 121.45, 22.80, 121.70),  # 綠島蘭嶼
]

# 停車場密度較高，再切細格網避免超過 Overpass 單格上限
TAIWAN_TILES_PARKING = [
    (21.85, 120.40, 22.65, 121.25),  # 屏東
    (22.55, 120.15, 23.15, 120.95),  # 高雄
    (22.95, 120.00, 23.55, 120.75),  # 台南
    (23.35, 120.10, 23.85, 120.95),  # 嘉義雲林
    (23.80, 120.20, 24.40, 121.05),  # 彰化台中南
    (24.05, 120.55, 24.45, 121.35),  # 台中南投
    (24.35, 120.60, 24.85, 121.35),  # 苗栗新竹
    (24.80, 120.85, 25.25, 121.45),  # 新竹桃園
    (24.90, 121.40, 25.32, 121.75),  # 雙北核心
    (24.90, 121.65, 25.32, 122.05),  # 基隆新北東
    (24.30, 121.30, 24.95, 121.95),  # 宜蘭
    (23.25, 121.15, 24.35, 121.75),  # 花蓮
    (22.25, 120.75, 23.30, 121.60),  # 台東
    (23.15, 119.30, 23.85, 119.75),  # 澎湖
    (24.30, 118.15, 24.60, 118.55),  # 金門
    (25.90, 119.85, 26.45, 120.55),  # 馬祖
]

GRADE_RANK = {"特優級": 4, "優等級": 3, "普通級": 2, "加強級": 1, "改善級": 0}
SCENIC_RE = re.compile(
    r"風景|國家公園|森林遊樂|遊樂區|步道|觀景|景區|遊客中心|露營|休息站|服務區|老街|瀑布|吊橋|燈塔|漁港|牧場|農場|溫泉|海岸|濕地|古道|生態|保護區|公園|廣場"
)


# ==================== 幾何與正規化工具 ====================
def haversine_m(lat1: float, lng1: float, lat2: float, lng2: float) -> float:
    r = 6371000.0
    p1, p2 = math.radians(lat1), math.radians(lat2)
    dp = math.radians(lat2 - lat1)
    dl = math.radians(lng2 - lng1)
    a = math.sin(dp / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2
    return 2.0 * r * math.asin(min(1.0, math.sqrt(a)))


def valid_tw_coord(lat: float, lng: float) -> bool:
    return 21.5 <= lat <= 26.6 and 118.0 <= lng <= 122.3


def normalize_addr(s: str) -> str:
    if not s:
        return ""
    s = s.replace("臺", "台").replace("　", "").replace(" ", "")
    s = re.sub(r"[，,、；;()（）\[\]]", "", s)
    return s.strip().lower()


def base_toilet_name(name: str) -> str:
    n = (name or "").replace("臺", "台").strip()
    n = re.sub(r"[-－—_()（）\s]*(男廁所?|女廁所?|無障礙廁所?|親子廁所?|混合廁所?|性別友善廁所?|通用廁所?|身障廁所?|兒童廁所?)$", "", n)
    n = re.sub(r"[-－—_()（）\s]*([0-9一二三四五六七八九十]+F|[0-9]+樓|B[0-9]+)$", "", n, flags=re.I)
    return n.strip() or (name or "公共廁所").strip()


class SpatialGrid:
    """輕量空間網格索引（每格約 0.002 度 ≈ 200m），加速去重與 >80m 比對。"""

    def __init__(self, cell_deg: float = 0.002):
        self.cell_deg = cell_deg
        self.cells: Dict[Tuple[int, int], List[int]] = defaultdict(list)
        self.points: List[Tuple[float, float]] = []

    def add(self, lat: float, lng: float) -> int:
        idx = len(self.points)
        self.points.append((lat, lng))
        cx, cy = int(lat / self.cell_deg), int(lng / self.cell_deg)
        self.cells[(cx, cy)].append(idx)
        return idx

    def query_near(self, lat: float, lng: float, max_dist_m: float) -> List[int]:
        span = max(1, int(math.ceil(max_dist_m / (self.cell_deg * 100000.0))))
        cx, cy = int(lat / self.cell_deg), int(lng / self.cell_deg)
        hits = []
        for dx in range(-span, span + 1):
            for dy in range(-span, span + 1):
                for idx in self.cells.get((cx + dx, cy + dy), ()):
                    plat, plng = self.points[idx]
                    if haversine_m(lat, lng, plat, plng) <= max_dist_m:
                        hits.append(idx)
        return hits


# ==================== Overpass 查詢工具 ====================
def overpass_query(query: str, max_rounds: int = 2) -> dict:
    headers = {
        "User-Agent": "ntice-location-poi-builder/8.68 (https://ntice.github.io/location/)",
        "Content-Type": "application/x-www-form-urlencoded; charset=UTF-8",
    }
    last_err = None
    for rnd in range(max_rounds):
        for ep in OVERPASS_MIRRORS:
            try:
                res = requests.post(
                    ep,
                    data={"data": query},
                    headers=headers,
                    timeout=(15, OVERPASS_TIMEOUT_S),
                )
                if res.status_code == 200:
                    return res.json()
                last_err = f"{ep} HTTP {res.status_code}"
                print(f"  [警告] {last_err}，切換下一鏡像…")
                if res.status_code in (429, 504, 502):
                    time.sleep(2.5)
            except Exception as e:
                last_err = f"{ep} {type(e).__name__}: {e}"
                print(f"  [警告] {last_err}，切換下一鏡像…")
        if rnd < max_rounds - 1:
            wait_s = 5 * (rnd + 1)
            print(f"  [等待] 全鏡像忙碌，{wait_s} 秒後重試…")
            time.sleep(wait_s)
    raise RuntimeError(f"Overpass 全部鏡像失敗：{last_err}")


# ==================== 1. 環境部公廁 + OSM 景區補漏 ====================
def fetch_moenv_api_all_pages() -> List[dict]:
    """環境部 OpenData API v2 分頁抓取（自動處理單頁筆數上限，避免只抓到第一頁 1,000～3,000 筆）。"""
    base_url = "https://data.moenv.gov.tw/api/v2/FAC_P_07"
    page_limit = 1000
    max_pages = 150
    offset = 0
    all_records: List[dict] = []
    seen_page_sigs = set()
    headers = {"User-Agent": "Mozilla/5.0 (compatible; ntice-location-poi-builder/8.68)"}

    for page_idx in range(1, max_pages + 1):
        params = {
            "format": "json",
            "limit": page_limit,
            "offset": offset,
            "sort": "ImportDate desc",
        }
        if MOENV_API_KEY:
            params["api_key"] = MOENV_API_KEY

        data = None
        last_err = None
        for attempt in range(3):
            try:
                res = requests.get(base_url, params=params, timeout=(15, 60), headers=headers)
                res.raise_for_status()
                data = res.json()
                break
            except Exception as e:
                last_err = e
                print(f"  [環境部第 {page_idx} 頁重試 {attempt+1}/3] {e}")
                time.sleep(2.0 * (attempt + 1))
        if data is None:
            if page_idx == 1:
                raise RuntimeError(f"環境部 API 第 1 頁失敗：{last_err}")
            print(f"  [警告] 第 {page_idx} 頁失敗（{last_err}），結束分頁。")
            break

        if isinstance(data, dict):
            records = data.get("records") or data.get("data") or []
        elif isinstance(data, list):
            records = data
        else:
            records = []

        if not records:
            print(f"  環境部分頁抓取完成：共 {page_idx - 1} 頁，合計 {len(all_records):,} 筆")
            break

        sig = json.dumps(records[0], sort_keys=True, ensure_ascii=False)[:160] + f"|{len(records)}"
        if offset > 0 and sig in seen_page_sigs:
            print(f"  [保護] 偵測到重複分頁，停止抓取（累計 {len(all_records):,} 筆）")
            break
        seen_page_sigs.add(sig)

        all_records.extend(records)
        if page_idx == 1 or page_idx % 5 == 0 or len(records) < page_limit:
            print(f"  已抓環境部第 {page_idx} 頁（本頁 {len(records):,} 筆，累計 {len(all_records):,} 筆）")

        offset += len(records)
        time.sleep(0.25)

    return all_records


def load_moenv_raw(headless: bool = False) -> List[dict]:
    if os.path.exists(MOENV_LOCAL_FALLBACK):
        print(f"從本機檔案讀取環境部公廁：{MOENV_LOCAL_FALLBACK}")
        with open(MOENV_LOCAL_FALLBACK, "r", encoding="utf-8-sig") as f:
            data = json.load(f)
        if isinstance(data, dict):
            data = data.get("records") or data.get("data") or []
        if not isinstance(data, list):
            raise ValueError("FAC_P_07 JSON 格式異常")
        return data

    key_hint = "有設定 MOENV_API_KEY" if MOENV_API_KEY else "未設定 MOENV_API_KEY"
    print(f"嘗試從環境部 OpenData API v2 分頁下載 FAC_P_07（{key_hint}）…")
    try:
        return fetch_moenv_api_all_pages()
    except Exception as e:
        print(f"[提示] 自動下載失敗（{e}）。")
        if headless:
            raise
        print("請至 https://data.moenv.gov.tw/dataset/detail/FAC_P_07 下載 JSON 改名為 FAC_P_07.json 後重跑。")
        # Google Colab 互動上傳支援
        try:
            from google.colab import files  # type: ignore
            print("偵測到 Colab 環境，請選擇 FAC_P_07.json 上傳：")
            uploaded = files.upload()
            first_name = next(iter(uploaded.keys()))
            data = json.loads(uploaded[first_name].decode("utf-8-sig"))
            if isinstance(data, dict):
                data = data.get("records") or data.get("data") or []
            if not isinstance(data, list):
                raise ValueError("FAC_P_07 JSON 格式異常")
            return data
        except Exception:
            raise


def load_existing_moenv_from_toilets_json(path: str) -> List[dict]:
    """當自動下載環境部 API 失敗時，從既有的 toilets.json 沿用非 OSM 的基底公廁資料。"""
    if not path or not os.path.exists(path):
        return []
    with open(path, "r", encoding="utf-8-sig") as f:
        arr = json.load(f)
    if not isinstance(arr, list):
        return []
    base = [it for it in arr if isinstance(it, dict) and str(it.get("s") or "").lower() != "o"]
    print(f"沿用既有 {path} 中的環境部公廁基底：{len(base):,} 筆")
    return base


def count_json_items(path: str) -> int:
    if not path or not os.path.exists(path):
        return 0
    try:
        with open(path, "r", encoding="utf-8-sig") as f:
            arr = json.load(f)
        return len(arr) if isinstance(arr, list) else 0
    except Exception:
        return 0


def dedup_moenv_records(raw_records: List[dict]) -> List[dict]:
    merged: List[dict] = []
    # key -> list of indices in merged
    by_key: Dict[str, List[int]] = defaultdict(list)

    for r in raw_records:
        if not isinstance(r, dict):
            continue
        rl = {str(k).lower(): v for k, v in r.items()}
        try:
            lat = float(rl.get("latitude") or rl.get("lat") or 0)
            lng = float(rl.get("longitude") or rl.get("lng") or 0)
        except Exception:
            continue
        if not valid_tw_coord(lat, lng):
            continue

        raw_name = str(rl.get("name") or rl.get("n") or "").strip()
        addr = str(rl.get("address") or rl.get("a") or "").strip()
        grade = str(rl.get("grade") or rl.get("g") or "").strip()
        t_type = str(rl.get("type") or rl.get("t") or "").strip()
        t_type2 = str(rl.get("type2") or "").strip()
        if t_type2 and t_type2 not in t_type:
            t_type = f"{t_type}、{t_type2}" if t_type else t_type2
        diaper = 1 if str(rl.get("diaper") or rl.get("d") or "").strip() in ("1", "Y", "y", "是", "有", "True", "true") else 0

        bname = base_toilet_name(raw_name)
        naddr = normalize_addr(addr)
        key = f"{bname}|{naddr}"

        hit_idx = None
        for idx in by_key.get(key, ()):
            if haversine_m(lat, lng, merged[idx]["lat"], merged[idx]["lng"]) <= TOILET_DEDUP_DIST_M:
                hit_idx = idx
                break

        if hit_idx is None:
            rec = {
                "n": raw_name or "公共廁所",
                "lat": round(lat, 5),
                "lng": round(lng, 5),
                "t": t_type,
                "g": grade,
                "d": diaper,
                "a": addr,
            }
            by_key[key].append(len(merged))
            merged.append(rec)
        else:
            cur = merged[hit_idx]
            if diaper == 1:
                cur["d"] = 1
            if GRADE_RANK.get(grade, -1) > GRADE_RANK.get(cur["g"], -1):
                cur["g"] = grade
            # 合併類型標籤（如男廁所／女廁所／無障礙廁所）
            cur_tags = [x for x in cur["t"].split("、") if x]
            for tag in t_type.split("、"):
                tag = tag.strip()
                if tag and tag not in cur_tags:
                    cur_tags.append(tag)
            cur["t"] = "、".join(cur_tags)
            if len(bname) < len(cur["n"]) and raw_name:
                # 保留較簡潔但不含「男廁/女廁」後綴的代表名稱
                cur["n"] = bname

    print(f"環境部公廁：{len(raw_records):,} 筆 → 去重後 {len(merged):,} 筆")
    return merged


def fetch_osm_toilets_supplement(moenv_list: List[dict]) -> List[dict]:
    moenv_grid = SpatialGrid(cell_deg=0.002)
    for it in moenv_list:
        moenv_grid.add(it["lat"], it["lng"])

    osm_grid = SpatialGrid(cell_deg=0.002)
    added: List[dict] = []
    seen_ids = set()

    print(f"開始抓取 OSM amenity=toilets 補漏（共 {len(TAIWAN_TILES_TOILET)} 格）…")
    for ti, (s, w, n, e) in enumerate(TAIWAN_TILES_TOILET, 1):
        q = (
            f'[out:json][timeout:45];'
            f'(node["amenity"="toilets"]({s},{w},{n},{e});'
            f'way["amenity"="toilets"]({s},{w},{n},{e}););'
            f'out center tags;'
        )
        print(f"  [{ti}/{len(TAIWAN_TILES_TOILET)}] bbox=({s},{w},{n},{e})")
        try:
            data = overpass_query(q)
        except Exception as err:
            print(f"  [略過格 {ti}] {err}")
            continue

        els = data.get("elements") or []
        tile_add = 0
        for el in els:
            oid = f"{el.get('type')}/{el.get('id')}"
            if oid in seen_ids:
                continue
            seen_ids.add(oid)
            tags = el.get("tags") or {}
            # 排除明顯不可對外使用或已拆除
            if str(tags.get("access", "")).lower() in ("private", "no", "staff"):
                continue
            if str(tags.get("disused", "")).lower() == "yes":
                continue

            lat = el.get("lat") if el.get("lat") is not None else (el.get("center") or {}).get("lat")
            lng = el.get("lon") if el.get("lon") is not None else (el.get("center") or {}).get("lon")
            if lat is None or lng is None:
                continue
            lat, lng = float(lat), float(lng)
            if not valid_tw_coord(lat, lng):
                continue

            # 與環境部公廁比對：距離 ≤ 80m 視為重複，不收錄
            if moenv_grid.query_near(lat, lng, OSM_TOILET_MIN_DIST_M):
                continue
            # 與已收錄 OSM 公廁去重（30m）
            if osm_grid.query_near(lat, lng, 30.0):
                continue

            name = (tags.get("name:zh") or tags.get("name") or "").strip()
            operator = (tags.get("operator") or "").strip()
            desc = (tags.get("description") or tags.get("note") or "").strip()
            if not name:
                if operator:
                    name = f"{operator} 公廁"
                else:
                    name = "公共廁所（OSM）"

            t_parts = ["OSM補充"]
            if SCENIC_RE.search(f"{name} {operator} {desc}"):
                t_parts.append("景區／戶外")
            if str(tags.get("wheelchair", "")).lower() in ("yes", "limited"):
                t_parts.append("無障礙")
            if str(tags.get("fee", "")).lower() == "yes":
                t_parts.append("收費")
            elif str(tags.get("fee", "")).lower() == "no":
                t_parts.append("免費")
            if str(tags.get("unisex", "")).lower() == "yes":
                t_parts.append("通用")
            if str(tags.get("male", "")).lower() == "yes":
                t_parts.append("男廁")
            if str(tags.get("female", "")).lower() == "yes":
                t_parts.append("女廁")

            diaper = 1 if str(tags.get("changing_table", "")).lower() in ("yes", "limited") else 0
            addr = (
                (tags.get("addr:full") or "")
                or f"{tags.get('addr:city', '')}{tags.get('addr:district', '')}{tags.get('addr:street', '')}{tags.get('addr:housenumber', '')}"
            ).strip()
            if not addr and desc:
                addr = desc[:48]
            elif not addr and operator:
                addr = operator

            osm_grid.add(lat, lng)
            rec = {
                "n": name,
                "lat": round(lat, 5),
                "lng": round(lng, 5),
                "t": "、".join(t_parts),
                "g": "",
                "d": diaper,
                "a": addr,
                "s": "o",  # 標記 OSM 補充點位（App v8.68 支援「景區補充」篩選與徽章）
            }
            added.append(rec)
            tile_add += 1

        print(f"    取得 {len(els)} 筆，新增補漏 {tile_add} 筆")
        time.sleep(OVERPASS_PAUSE_S)

    print(f"OSM 公廁補漏總計：新增 {len(added):,} 筆（皆距離環境部 > {int(OSM_TOILET_MIN_DIST_M)}m）")
    return added


# ==================== 2. 全台 OSM 停車場靜態檔 ====================
def fetch_osm_parking() -> List[dict]:
    items: List[dict] = []
    seen_ids = set()
    by_name: Dict[str, List[int]] = defaultdict(list)

    print(f"開始抓取 OSM amenity=parking（共 {len(TAIWAN_TILES_PARKING)} 格）…")
    for ti, (s, w, n, e) in enumerate(TAIWAN_TILES_PARKING, 1):
        q = (
            f'[out:json][timeout:55];'
            f'(node["amenity"="parking"]({s},{w},{n},{e});'
            f'way["amenity"="parking"]({s},{w},{n},{e}););'
            f'out center tags;'
        )
        print(f"  [{ti}/{len(TAIWAN_TILES_PARKING)}] bbox=({s},{w},{n},{e})")
        try:
            data = overpass_query(q)
        except Exception as err:
            print(f"  [略過格 {ti}] {err}")
            continue

        els = data.get("elements") or []
        tile_add = 0
        for el in els:
            oid = f"{el.get('type')}/{el.get('id')}"
            if oid in seen_ids:
                continue
            seen_ids.add(oid)
            tags = el.get("tags") or {}
            acc = str(tags.get("access", "")).lower()
            is_restricted = acc in ("private", "no", "residents", "permit", "employees", "staff")
            if is_restricted and not INCLUDE_RESTRICTED_PARKING:
                continue
            if str(tags.get("disused", "")).lower() == "yes":
                continue

            lat = el.get("lat") if el.get("lat") is not None else (el.get("center") or {}).get("lat")
            lng = el.get("lon") if el.get("lon") is not None else (el.get("center") or {}).get("lon")
            if lat is None or lng is None:
                continue
            lat, lng = float(lat), float(lng)
            if not valid_tw_coord(lat, lng):
                continue

            name = (tags.get("name:zh") or tags.get("name") or "").strip() or "停車場"
            p_raw = str(tags.get("parking", "")).lower()
            p_code = {"surface": "s", "underground": "u", "multi-storey": "m", "rooftop": "m", "street_side": "r", "lane": "r"}.get(p_raw, "x")
            fee_raw = str(tags.get("fee", "")).lower()
            fee_code = "free" if fee_raw == "no" else ("paid" if fee_raw in ("yes", "interval", "pay") else "")
            cap_raw = re.sub(r"[^\d]", "", str(tags.get("capacity", "")))
            cap = int(cap_raw) if cap_raw.isdigit() else 0
            operator = (tags.get("operator") or "").strip()[:32]
            hours = (tags.get("opening_hours") or "").strip()[:32]
            addr = (
                (tags.get("addr:full") or "")
                or f"{tags.get('addr:city', '')}{tags.get('addr:district', '')}{tags.get('addr:street', '')}{tags.get('addr:housenumber', '')}"
            ).strip()[:48]

            dedup_key = f"{name}|{p_code}"
            dup = False
            for idx in by_name.get(dedup_key, ()):
                if haversine_m(lat, lng, items[idx]["lat"], items[idx]["lng"]) <= PARKING_DEDUP_DIST_M:
                    dup = True
                    break
            if dup:
                continue

            rec = {"n": name, "lat": round(lat, 5), "lng": round(lng, 5)}
            if p_code != "x":
                rec["p"] = p_code
            if fee_code:
                rec["f"] = fee_code
            if is_restricted:
                rec["r"] = 1
            if cap > 0:
                rec["c"] = cap
            if operator:
                rec["o"] = operator
            if hours:
                rec["h"] = hours
            if addr:
                rec["a"] = addr

            by_name[dedup_key].append(len(items))
            items.append(rec)
            tile_add += 1

        print(f"    取得 {len(els)} 筆，去重後新增 {tile_add} 筆")
        time.sleep(OVERPASS_PAUSE_S)

    print(f"全台停車場靜態圖資總計：{len(items):,} 筆")
    return items


# ==================== 寫檔與大小報告 ====================
def write_compact_json(path: str, data: list) -> None:
    raw = json.dumps(data, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    with open(path, "wb") as f:
        f.write(raw)
    gz_size = len(gzip.compress(raw, compresslevel=6))
    print(f"  已輸出：{path}")
    print(f"  筆數：{len(data):,} ｜ 原始大小：{len(raw)/1024/1024:.2f} MB ｜ gzip 傳輸大小：{gz_size/1024:.1f} KB")


def write_summary_line(msg: str) -> None:
    summary_path = os.environ.get("GITHUB_STEP_SUMMARY", "")
    if summary_path:
        try:
            with open(summary_path, "a", encoding="utf-8") as sf:
                sf.write(msg + "\n")
        except Exception:
            pass


def parse_args():
    parser = argparse.ArgumentParser(description="產生 ntice 位置工作台 toilets.json 與 parking.json")
    parser.add_argument("--out-dir", default=OUTPUT_DIR, help="輸出目錄（預設 ./ntice_poi_output；CI 可設為 .）")
    parser.add_argument("--existing-toilets", default="toilets.json", help="既有 toilets.json 路徑（環境部失敗時沿用基底與安全門檻比對）")
    parser.add_argument("--existing-parking", default="parking.json", help="既有 parking.json 路徑（用於安全門檻比對）")
    parser.add_argument("--headless", action="store_true", help="非互動模式（GitHub Actions 自動啟用）")
    parser.add_argument("--min-toilets", type=int, default=0, help="強制最低公廁筆數門檻（未達則不覆蓋）")
    parser.add_argument("--min-parking", type=int, default=0, help="強制最低停車場筆數門檻（未達則不覆蓋）")
    # Colab 會帶入隱藏 -f 參數，使用 parse_known_args 避免衝突
    args, _ = parser.parse_known_args()
    return args


def main():
    args = parse_args()
    headless = args.headless or os.environ.get("GITHUB_ACTIONS", "").lower() == "true"
    out_dir = args.out_dir
    os.makedirs(out_dir, exist_ok=True)
    t0 = time.time()

    existing_toilet_cnt = count_json_items(args.existing_toilets)
    existing_parking_cnt = count_json_items(args.existing_parking)
    toilet_guard = max(args.min_toilets, int(existing_toilet_cnt * 0.85) if existing_toilet_cnt > 1000 else 0)
    parking_guard = max(args.min_parking, int(existing_parking_cnt * 0.80) if existing_parking_cnt > 500 else 0)

    toilets_path = os.path.join(out_dir, "toilets.json")
    parking_path = os.path.join(out_dir, "parking.json")

    write_summary_line("## ntice 圖資自動更新結果")

    print("=== [1/2] 產生合併版 toilets.json（環境部＋OSM 景區補漏）===")
    moenv_source = "環境部最新資料"
    moenv_clean: List[dict] = []
    try:
        moenv_raw = load_moenv_raw(headless=headless)
        moenv_clean = dedup_moenv_records(moenv_raw)
        if existing_toilet_cnt > 1000 and len(moenv_clean) < int(existing_toilet_cnt * 0.5):
            raise RuntimeError(f"環境部僅回傳去重後 {len(moenv_clean):,} 筆（異常偏少），改沿用既有基底")
    except Exception as err:
        fallback_base = load_existing_moenv_from_toilets_json(args.existing_toilets)
        if fallback_base:
            moenv_clean = fallback_base
            moenv_source = "沿用既有環境部基底"
        else:
            print(f"[跳過 toilets.json] 無法取得環境部資料且無既有基底：{err}")
            write_summary_line(f"- `toilets.json`：⚠️ 略過（{err}）")

    if moenv_clean:
        osm_toilets = fetch_osm_toilets_supplement(moenv_clean)
        merged_toilets = moenv_clean + osm_toilets
        if len(merged_toilets) >= toilet_guard and len(merged_toilets) > 0:
            write_compact_json(toilets_path, merged_toilets)
            write_summary_line(
                f"- `toilets.json`：✅ 已更新 **{len(merged_toilets):,}** 筆（{moenv_source} {len(moenv_clean):,} ＋ OSM 補漏 {len(osm_toilets):,}）"
            )
        else:
            print(f"[保護] toilets.json 新筆數 {len(merged_toilets):,} 低於門檻 {toilet_guard:,}，保留舊檔不覆蓋")
            write_summary_line(
                f"- `toilets.json`：🛡️ 已保護保留舊檔（新筆數 {len(merged_toilets):,} 低於門檻 {toilet_guard:,}）"
            )

    print("\n=== [2/2] 產生全台靜態 parking.json（Overpass 離線備案）===")
    parking_list = fetch_osm_parking()
    if len(parking_list) >= parking_guard and len(parking_list) > 0:
        write_compact_json(parking_path, parking_list)
        write_summary_line(f"- `parking.json`：✅ 已更新 **{len(parking_list):,}** 筆")
    else:
        print(f"[保護] parking.json 新筆數 {len(parking_list):,} 低於門檻 {parking_guard:,}，保留舊檔不覆蓋")
        write_summary_line(
            f"- `parking.json`：🛡️ 已保護保留舊檔（新筆數 {len(parking_list):,} 低於門檻 {parking_guard:,}）"
        )

    elapsed = time.time() - t0
    print(f"\n全部完成！總耗時 {elapsed:.1f} 秒")
    write_summary_line(f"- 總耗時：`{elapsed:.1f}` 秒")
    if not headless:
        print("請將 toilets.json 與 parking.json 上傳至 https://github.com/ntice/location")
        # Google Colab 自動觸發下載
        try:
            from google.colab import files  # type: ignore
            if os.path.exists(toilets_path):
                files.download(toilets_path)
            if os.path.exists(parking_path):
                files.download(parking_path)
        except Exception:
            pass


if __name__ == "__main__":
    main()
