#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
ntice 位置工作台（對應前端 v8.97）圖資產生腳本（Google Colab / 本機 Python 3 皆可直接執行）
更新日期：2026-12-28（v8.68 基底 → v8.97 對應版）
主要修正：
  1. merge_tdx_into_parking() 合併 TDX 時，若 OSM 原名稱為泛稱（如「停車場」）或較短簡稱，改用較完整的 TDX 全名
  2. 修復配對評分 Bug：原 best_score = -1.0 導致非同名但 35m 內候選（score = -距離）全部無法選中，改為 float("-inf")
  3. fetch_osm_parking() Overpass 查詢補入 relation["amenity"="parking"]，涵蓋多重多邊形立體／地下停車場
  4. fetch_osm_parking() 擴充 OSM 多標籤名稱優先序，避開僅抓 name 遺漏 official_name / alt_name / brand 等全名；
     並改以 SpatialGrid 去重，合併 35m 內同點位時保留較完整名稱與較多屬性欄位
  5. fetch_tdx_parking() 放寬請求間隔（TDX_PAUSE_S: 0.6 → 1.5）、加入指數退避重試（支援 Retry-After），
     並將各縣市 HTTP 狀態與收錄筆數寫入 GitHub Actions Summary（$GITHUB_STEP_SUMMARY）

免 API Key，一次產出兩個 GitHub Pages 靜態圖資檔：
  1. toilets.json ：環境部 FAC_P_07.json 去重（同店名＋正規化地址＋80m）
                    ＋ OpenStreetMap 全台景區／步道／露營區 amenity=toilets 補漏（僅保留距離環境部 > 80m 點位，標記 "s":"o"）
  2. parking.json ：OpenStreetMap 全台 amenity=parking 分格網預抓靜態檔（含 charge/maxstay/payment/phone）
                    ＋（選填）交通部 TDX 路外停車場靜態費率合併（需設定環境變數 TDX_CLIENT_ID / TDX_CLIENT_SECRET）

使用方式（Google Colab）：
  直接將整份程式貼入一個 Colab Cell 執行即可，結束時會自動下載 toilets.json 與 parking.json。
  上傳至 https://github.com/ntice/location （與既有 toilets.json 同目錄）即可被 v8.97 自動讀取。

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
TDX_MERGE_DIST_M = 65.0        # TDX 與 OSM 停車場合併距離門檻（公尺）
INCLUDE_RESTRICTED_PARKING = True  # True=保留私人管制停車場並標 r:1（供 App「全部／公開停車」切換）

# 交通部 TDX API（選填；未設定金鑰時自動跳過，不影響既有更新）
TDX_CLIENT_ID = os.environ.get("TDX_CLIENT_ID", "").strip()
TDX_CLIENT_SECRET = os.environ.get("TDX_CLIENT_SECRET", "").strip()
TDX_TOKEN_URL = "https://tdx.transportdata.tw/auth/realms/TDXConnect/protocol/openid-connect/token"
TDX_CARPARK_URL_TPL = "https://tdx.transportdata.tw/api/basic/v1/Parking/OffStreet/CarPark/City/{city}"
TDX_CITIES = [
    "Taipei", "NewTaipei", "Taoyuan", "Taichung", "Tainan", "Kaohsiung",
    "Keelung", "Hsinchu", "HsinchuCounty", "MiaoliCounty", "ChanghuaCounty",
    "NantouCounty", "YunlinCounty", "Chiayi", "ChiayiCounty", "PingtungCounty",
    "YilanCounty", "HualienCounty", "TaitungCounty", "PenghuCounty",
    "KinmenCounty", "LienchiangCounty",
]
# 放寬 TDX 請求間隔並增加重試，避免觸發 429 限流導致部分縣市靜默略過（舊值 0.6）
TDX_PAUSE_S = 1.5
TDX_MAX_RETRIES = 3

# OSM 停車場名稱多標籤優先序（依序尋找非泛稱全名；description 僅在簡短且非收費說明時採用）
OSM_PARKING_NAME_TAGS = (
    "name:zh-Hant", "name:zh-TW", "name:zh",
    "official_name:zh-Hant", "official_name:zh-TW", "official_name:zh", "official_name",
    "name",
    "alt_name:zh-Hant", "alt_name:zh", "alt_name",
    "loc_name:zh-Hant", "loc_name:zh", "loc_name",
    "short_name:zh-Hant", "short_name:zh", "short_name",
    "old_name",
    "brand:zh-Hant", "brand:zh", "brand",
    "description",
)

# 常見泛稱停車場字詞正規式（完全符合時視為未具全名，允許由其他標籤或 TDX 升級覆蓋）
GENERIC_PARKING_NAME_RE = re.compile(
    r"^(?:"
    r"(?:公有|民營|路外|平面|地下|立體|頂樓|室內|室外|露天|收費|免費|臨時|小型車|汽機車|汽車|機車|員工|訪客|顧客|專用|附設|園區|社區|學校)?"
    r"(?:停車場|停車格|停車塔|停車區|停車空間|停車站|停)|"
    r"路邊停車格|路邊停車|"
    r"parking(?:lot|area|space|garage|deck)?|carpark|p"
    r")$",
    re.IGNORECASE,
)

OSM_PAYMENT_LABELS = [
    ("easycard", "悠遊卡"),
    ("ipass", "一卡通"),
    ("icash", "icash"),
    ("credit_cards", "信用卡"),
    ("debit_cards", "金融卡"),
    ("cash", "現金"),
    ("coins", "硬幣"),
    ("notes", "紙鈔"),
    ("line_pay", "LINE Pay"),
    ("apple_pay", "Apple Pay"),
    ("google_pay", "Google Pay"),
    ("contactless", "感應支付"),
    ("app", "App"),
    ("electronic_purses", "電子票證"),
]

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
    # 改用 SpatialGrid 做近距去重與欄位合併，避免名稱從泛稱升級後產生索引不同步
    grid = SpatialGrid(cell_deg=0.001)
    osm_name_upgraded = 0

    print(f"開始抓取 OSM amenity=parking（含 relation，共 {len(TAIWAN_TILES_PARKING)} 格）…")
    for ti, (s, w, n, e) in enumerate(TAIWAN_TILES_PARKING, 1):
        q = (
            f'[out:json][timeout:55];'
            f'(node["amenity"="parking"]({s},{w},{n},{e});'
            f'way["amenity"="parking"]({s},{w},{n},{e});'
            f'relation["amenity"="parking"]({s},{w},{n},{e}););'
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

            name = pick_osm_parking_name(tags)
            p_raw = str(tags.get("parking", "")).lower()
            p_code = {"surface": "s", "underground": "u", "multi-storey": "m", "rooftop": "m", "street_side": "r", "lane": "r"}.get(p_raw, "x")
            fare = clean_text_field(tags.get("charge") or "", 96)
            maxstay = clean_text_field(tags.get("maxstay") or "", 24)
            payment = extract_osm_payment(tags)
            phone = clean_text_field(tags.get("phone") or tags.get("contact:phone") or "", 24)
            fee_raw = str(tags.get("fee", "")).lower()
            fee_code = "free" if fee_raw == "no" else ("paid" if fee_raw in ("yes", "interval", "pay") else "")
            if not fee_code and fare:
                fee_code = infer_fee_code_from_fare(fare)
            cap_raw = re.sub(r"[^\d]", "", str(tags.get("capacity", "")))
            cap = int(cap_raw) if cap_raw.isdigit() else 0
            operator = clean_text_field(tags.get("operator") or "", 32)
            hours = clean_text_field(tags.get("opening_hours") or "", 32)
            addr = clean_text_field(
                (tags.get("addr:full") or "")
                or f"{tags.get('addr:city', '')}{tags.get('addr:district', '')}{tags.get('addr:street', '')}{tags.get('addr:housenumber', '')}",
                48,
            )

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
            if fare:
                rec["fr"] = fare
            if maxstay:
                rec["ms"] = maxstay
            if payment:
                rec["py"] = payment
            if phone:
                rec["ph"] = phone

            # 在 35m 內尋找既有相符點位：優先同名，其次允許泛稱與具名合併並補齊屬性
            best_idx = None
            # 初始值須為 -inf，否則泛稱與具名配對時 score=-d（負數）會全部落選
            best_score = float("-inf")
            for idx in grid.query_near(lat, lng, PARKING_DEDUP_DIST_M):
                cand = items[idx]
                d = haversine_m(lat, lng, cand["lat"], cand["lng"])
                if d > PARKING_DEDUP_DIST_M:
                    continue
                cand_p = cand.get("p", "x")
                if cand_p != "x" and p_code != "x" and cand_p != p_code:
                    continue
                cand_name = cand.get("n", "")
                exact_name = (cand_name == name)
                either_generic = is_generic_parking_name(cand_name) or is_generic_parking_name(name)
                if not exact_name and not either_generic:
                    continue
                score = (100.0 if exact_name else 0.0) - d
                if score > best_score:
                    best_score = score
                    best_idx = idx

            if best_idx is not None:
                cur = items[best_idx]
                if should_upgrade_parking_name(cur.get("n", ""), rec["n"]):
                    cur["n"] = rec["n"]
                    osm_name_upgraded += 1
                if rec.get("fr") and (not cur.get("fr") or len(rec["fr"]) > len(cur.get("fr", ""))):
                    cur["fr"] = rec["fr"]
                if rec.get("c") and (not cur.get("c") or rec["c"] > cur.get("c", 0)):
                    cur["c"] = rec["c"]
                for field in ("p", "f", "o", "h", "a", "ms", "py", "ph"):
                    if rec.get(field) and not cur.get(field):
                        cur[field] = rec[field]
                continue

            grid.add(rec["lat"], rec["lng"])
            items.append(rec)
            tile_add += 1

        print(f"    取得 {len(els)} 筆，去重後新增 {tile_add} 筆")
        time.sleep(OVERPASS_PAUSE_S)

    fare_cnt = sum(1 for it in items if it.get("fr"))
    named_cnt = sum(1 for it in items if not is_generic_parking_name(it.get("n", "")))
    print(
        f"全台 OSM 停車場靜態圖資總計：{len(items):,} 筆"
        f"（具全名 {named_cnt:,} 筆、去重合併升級名稱 {osm_name_upgraded:,} 筆、含 charge 費率 {fare_cnt:,} 筆）"
    )
    return items


def clean_text_field(val: object, max_len: int) -> str:
    s = re.sub(r"\s+", " ", str(val or "")).strip()
    return s[:max_len] if max_len > 0 else s


def is_generic_parking_name(raw: object) -> bool:
    """判斷停車場名稱是否為空值或泛稱（如「停車場」、「公有停車場」、「parking lot」）。"""
    s = re.sub(r"[\s\-_()（）\[\]【】./／:：]+", "", str(raw or "")).strip()
    if not s:
        return True
    return bool(GENERIC_PARKING_NAME_RE.match(s))


def should_upgrade_parking_name(cur_name: str, new_name: str) -> bool:
    """判斷是否應以 new_name 升級取代 cur_name（僅限泛稱→具名，或較短子字串→較完整全名）。"""
    nn = clean_text_field(new_name, 48)
    cn = clean_text_field(cur_name, 48)
    if not nn or is_generic_parking_name(nn):
        return False
    if not cn or is_generic_parking_name(cn):
        return True
    nc = re.sub(r"\s+", "", cn).replace("臺", "台").lower()
    nw = re.sub(r"\s+", "", nn).replace("臺", "台").lower()
    if nc != nw and nc in nw and len(nn) > len(cn):
        return True
    return False


def pick_osm_parking_name(tags: dict) -> str:
    """依多標籤優先序取出最具體的 OSM 停車場名稱，避免 name 為泛稱時漏抓其他標籤全名。"""
    first_non_empty = ""
    for tag in OSM_PARKING_NAME_TAGS:
        raw = clean_text_field(tags.get(tag) or "", 48)
        if not raw:
            continue
        # description 僅在簡短且不含收費／限制語句時才視為名稱候選
        if tag == "description":
            if len(raw) > 32 or re.search(r"元|收費|免費|僅供|員工|住戶|月租|禁止|。", raw):
                continue
        if not first_non_empty:
            first_non_empty = raw
        if not is_generic_parking_name(raw):
            return raw
    return first_non_empty or "停車場"


def extract_osm_payment(tags: dict) -> str:
    found: List[str] = []
    for key, label in OSM_PAYMENT_LABELS:
        v = str(tags.get(f"payment:{key}", "")).strip().lower()
        if v in ("yes", "only", "true", "1") and label not in found:
            found.append(label)
    return " / ".join(found[:5])


def infer_fee_code_from_fare(fare_text: str) -> str:
    t = str(fare_text or "").strip().lower()
    if not t:
        return ""
    if re.search(r"免費|free|\b0\s*元|\b0\s*twd|\b0\s*nt", t) and not re.search(r"[1-9]\d*\s*元|[1-9]\d*\s*(?:twd|nt|\$)|收費", t):
        return "free"
    if re.search(r"[1-9]\d*\s*元|[1-9]\d*\s*(?:twd|nt|\$)|每小時|每半小時|計次|計時|收費|上限|元/", t):
        return "paid"
    return ""


def norm_park_name_for_match(name: str) -> str:
    s = str(name or "").replace("臺", "台").replace("　", "").replace(" ", "").lower()
    s = re.sub(r"(?:公有|民營|路外|平面|地下|立體|臨時|收費)?停車場|停車塔|停\d+|[()（）\-－_]", "", s)
    return s.strip()


def names_similar_park(a: str, b: str) -> bool:
    na, nb = norm_park_name_for_match(a), norm_park_name_for_match(b)
    if not na or not nb:
        return False
    if na == nb or na in nb or nb in na:
        return True
    # 檢查雙字重疊率
    if len(na) >= 2 and len(nb) >= 2:
        ba = {na[i:i + 2] for i in range(len(na) - 1)}
        bb = {nb[i:i + 2] for i in range(len(nb) - 1)}
        if ba and bb and len(ba & bb) / min(len(ba), len(bb)) >= 0.5:
            return True
    return False


def _pick_tdx_zh(val: object) -> str:
    if isinstance(val, dict):
        return clean_text_field(val.get("Zh_tw") or val.get("zh_tw") or val.get("En") or "", 140)
    return clean_text_field(val, 140)


def _format_tdx_hours(item: dict) -> str:
    # 常見欄位：OperationTimes / ServiceTime / OpeningHours
    svc = clean_text_field(item.get("ServiceTime") or item.get("OpeningHours") or "", 36)
    if svc:
        return svc
    op_times = item.get("OperationTimes")
    if isinstance(op_times, list) and op_times:
        first = op_times[0]
        if isinstance(first, dict):
            s_t = str(first.get("StartTime") or "").strip()
            e_t = str(first.get("EndTime") or "").strip()
            if s_t and e_t:
                return f"{s_t}-{e_t}"[:36]
            desc = _pick_tdx_zh(first.get("Description") or "")
            if desc:
                return desc[:36]
    return ""


def _map_tdx_parking_type(item: dict) -> str:
    raw = str(item.get("ParkingType") or "")
    name = _pick_tdx_zh(item.get("CarParkName"))
    if raw == "1" or "平面" in name:
        return "s"
    if raw == "2" or "立體" in name or "停車塔" in name:
        return "m"
    if raw == "3" or "地下" in name:
        return "u"
    return "x"


def fetch_tdx_access_token(client_id: str, client_secret: str) -> str:
    res = requests.post(
        TDX_TOKEN_URL,
        data={
            "grant_type": "client_credentials",
            "client_id": client_id,
            "client_secret": client_secret,
        },
        headers={"Content-Type": "application/x-www-form-urlencoded"},
        timeout=(15, 30),
    )
    res.raise_for_status()
    tok = (res.json() or {}).get("access_token") or ""
    if not tok:
        raise RuntimeError("TDX 回應缺少 access_token")
    return tok


def _parse_retry_after(val: object, default_s: float) -> float:
    """解析 HTTP Retry-After 秒數標頭，並限制於合理等待區間（2～25 秒）。"""
    try:
        sec = float(str(val or "").strip())
        if math.isfinite(sec) and sec > 0:
            return max(2.0, min(25.0, sec))
    except Exception:
        pass
    return default_s


def fetch_tdx_parking(
    client_id: str = "",
    client_secret: str = "",
    stats_out: Optional[List[Tuple[str, str]]] = None,
) -> List[dict]:
    cid = (client_id or TDX_CLIENT_ID).strip()
    csec = (client_secret or TDX_CLIENT_SECRET).strip()
    if not cid or not csec:
        print("[TDX] 未設定 TDX_CLIENT_ID / TDX_CLIENT_SECRET，略過 TDX 費率合併。")
        return []

    print("開始取得交通部 TDX Access Token…")
    token = fetch_tdx_access_token(cid, csec)
    headers = {
        "Authorization": f"Bearer {token}",
        "Accept": "application/json",
        "User-Agent": "ntice-location-poi-builder/8.97",
    }

    out: List[dict] = []
    seen_keys = set()
    print(f"開始抓取 TDX 路外停車場靜態資料（共 {len(TDX_CITIES)} 縣市，間隔 {TDX_PAUSE_S:.1f}s，最多重試 {TDX_MAX_RETRIES} 次）…")
    for idx, city in enumerate(TDX_CITIES, 1):
        url = TDX_CARPARK_URL_TPL.format(city=city)
        res = None
        last_err: Optional[Exception] = None
        for attempt in range(1, TDX_MAX_RETRIES + 1):
            try:
                res = requests.get(url, params={"$format": "JSON"}, headers=headers, timeout=(15, 40))
                last_err = None
                if res.status_code == 404:
                    break
                if res.status_code in (429, 500, 502, 503, 504) and attempt < TDX_MAX_RETRIES:
                    wait_s = _parse_retry_after(res.headers.get("Retry-After"), 3.0 * (2 ** (attempt - 1)))
                    print(f"  [{idx}/{len(TDX_CITIES)}] {city}：HTTP {res.status_code}，等待 {wait_s:.1f}s 後重試（{attempt}/{TDX_MAX_RETRIES}）")
                    time.sleep(wait_s)
                    continue
                break
            except requests.RequestException as err:
                last_err = err
                if attempt < TDX_MAX_RETRIES:
                    wait_s = 2.5 * attempt
                    print(f"  [{idx}/{len(TDX_CITIES)}] {city}：連線異常，等待 {wait_s:.1f}s 後重試（{attempt}/{TDX_MAX_RETRIES}）：{err}")
                    time.sleep(wait_s)
                    continue
                break

        try:
            if last_err is not None or res is None:
                status_msg = f"異常略過（{clean_text_field(last_err or '無回應', 60)}）"
                print(f"  [{idx}/{len(TDX_CITIES)}] {city}：{status_msg}")
                if stats_out is not None:
                    stats_out.append((city, status_msg))
                time.sleep(TDX_PAUSE_S)
                continue
            if res.status_code == 404:
                status_msg = "HTTP 404（無資料）"
                print(f"  [{idx}/{len(TDX_CITIES)}] {city}：{status_msg}")
                if stats_out is not None:
                    stats_out.append((city, status_msg))
                time.sleep(TDX_PAUSE_S)
                continue
            if res.status_code != 200:
                reason = "限流略過" if res.status_code == 429 else "略過"
                status_msg = f"HTTP {res.status_code}（{reason}）"
                print(f"  [{idx}/{len(TDX_CITIES)}] {city}：{status_msg}")
                if stats_out is not None:
                    stats_out.append((city, status_msg))
                time.sleep(TDX_PAUSE_S)
                continue
            payload = res.json()
            rows = payload.get("CarParks") if isinstance(payload, dict) else (payload if isinstance(payload, list) else [])
            if not isinstance(rows, list):
                rows = []
            added_city = 0
            for it in rows:
                if not isinstance(it, dict):
                    continue
                pos = it.get("CarParkPosition") or {}
                try:
                    lat = float(pos.get("PositionLat") or it.get("PositionLat") or 0)
                    lng = float(pos.get("PositionLon") or pos.get("PositionLng") or it.get("PositionLon") or 0)
                except Exception:
                    continue
                if not valid_tw_coord(lat, lng):
                    continue
                cp_id = str(it.get("CarParkID") or "").strip()
                ukey = f"{city}|{cp_id}" if cp_id else f"{city}|{lat:.5f}|{lng:.5f}"
                if ukey in seen_keys:
                    continue
                seen_keys.add(ukey)

                # 若 CarParkName 為空或泛稱，改檢查 CarParkShortName 是否更具辨識度
                cp_name = _pick_tdx_zh(it.get("CarParkName"))
                cp_short = _pick_tdx_zh(it.get("CarParkShortName"))
                name = cp_name
                if (not name or is_generic_parking_name(name)) and cp_short and not is_generic_parking_name(cp_short):
                    name = cp_short
                if not name:
                    name = "公有停車場"
                fare = clean_text_field(it.get("FareDescription") or "", 140)
                desc = clean_text_field(it.get("Description") or "", 100)
                if not fare and desc and re.search(r"元|收費|免費|計時|計次|上限", desc):
                    fare = desc
                fee_code = infer_fee_code_from_fare(fare)
                if not fee_code and str(it.get("ChargeTypes") or "").strip():
                    fee_code = "paid"

                addr = clean_text_field(it.get("Address") or "", 48)
                phone = clean_text_field(it.get("Telephone") or "", 24)
                operator = clean_text_field(it.get("ManagementUnit") or it.get("OperatorID") or "", 32)
                hours = _format_tdx_hours(it)
                p_code = _map_tdx_parking_type(it)

                cap = 0
                ps = it.get("ParkingSpaces")
                if isinstance(ps, dict):
                    for ck in ("Total", "SmallCar", "Car"):
                        try:
                            cv = int(ps.get(ck) or 0)
                            if cv > cap:
                                cap = cv
                        except Exception:
                            pass
                elif isinstance(it.get("TotalCapacity"), (int, float, str)):
                    try:
                        cap = int(float(it.get("TotalCapacity") or 0))
                    except Exception:
                        cap = 0

                rec: dict = {"n": name[:48], "lat": round(lat, 5), "lng": round(lng, 5), "s": "t"}
                if p_code != "x":
                    rec["p"] = p_code
                if fee_code:
                    rec["f"] = fee_code
                if cap > 0:
                    rec["c"] = cap
                if operator:
                    rec["o"] = operator
                if hours:
                    rec["h"] = hours
                if addr:
                    rec["a"] = addr
                if fare:
                    rec["fr"] = fare
                if phone:
                    rec["ph"] = phone

                out.append(rec)
                added_city += 1
            status_msg = f"HTTP 200（收錄 {added_city:,} 筆）"
            print(f"  [{idx}/{len(TDX_CITIES)}] {city}：{status_msg}")
            if stats_out is not None:
                stats_out.append((city, status_msg))
        except Exception as err:
            status_msg = f"解析異常（{clean_text_field(err, 60)}）"
            print(f"  [{idx}/{len(TDX_CITIES)}] {city}：{status_msg}")
            if stats_out is not None:
                stats_out.append((city, status_msg))
        time.sleep(TDX_PAUSE_S)

    fare_cnt = sum(1 for it in out if it.get("fr"))
    print(f"TDX 路外停車場總計：{len(out):,} 筆（含費率說明 {fare_cnt:,} 筆）")
    return out


def merge_tdx_into_parking(osm_items: List[dict], tdx_items: List[dict]) -> Tuple[List[dict], int, int]:
    if not tdx_items:
        return osm_items, 0, 0
    grid = SpatialGrid(cell_deg=0.002)
    for it in osm_items:
        grid.add(it["lat"], it["lng"])

    merged_cnt = 0
    added_cnt = 0
    name_fixed_cnt = 0
    result = list(osm_items)

    for tr in tdx_items:
        hits = grid.query_near(tr["lat"], tr["lng"], TDX_MERGE_DIST_M)
        best_idx = None
        # 修復原版 -1.0 Bug：OSM 名稱為泛稱時 same_name 為 False，score=-d（< -1m）會導致永遠無法合併
        best_score = float("-inf")
        for idx in hits:
            cand = result[idx]
            d = haversine_m(tr["lat"], tr["lng"], cand["lat"], cand["lng"])
            same_name = names_similar_park(tr["n"], cand["n"])
            if not same_name and d > 35.0:
                continue
            score = (100.0 if same_name else 0.0) - d
            if score > best_score:
                best_score = score
                best_idx = idx

        if best_idx is not None:
            cur = result[best_idx]
            # 關鍵修復：若 OSM 原名稱為泛稱（如「停車場」）或較短簡稱，改用較完整的 TDX 全名
            if should_upgrade_parking_name(cur.get("n", ""), tr.get("n", "")):
                cur["n"] = clean_text_field(tr["n"], 48)
                name_fixed_cnt += 1
            # 以 TDX 較完整的費率與欄位補齊 OSM 既有資料
            if tr.get("fr") and (not cur.get("fr") or len(tr["fr"]) > len(cur.get("fr", ""))):
                cur["fr"] = tr["fr"]
            if tr.get("f") and not cur.get("f"):
                cur["f"] = tr["f"]
            if tr.get("c") and (not cur.get("c") or tr["c"] > cur.get("c", 0)):
                cur["c"] = tr["c"]
            for field in ("p", "o", "h", "a", "ph"):
                if tr.get(field) and not cur.get(field):
                    cur[field] = tr[field]
            cur["s"] = "m"  # OSM + TDX 合併
            merged_cnt += 1
        else:
            result.append(tr)
            grid.add(tr["lat"], tr["lng"])
            added_cnt += 1

    print(
        f"TDX 合併完成：補齊既有 {merged_cnt:,} 筆（升級名稱 {name_fixed_cnt:,} 筆）、"
        f"新增官方點位 {added_cnt:,} 筆（合計 {len(result):,} 筆）"
    )
    return result, merged_cnt, added_cnt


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
    parser.add_argument("--skip-tdx", action="store_true", help="強制略過 TDX 停車場費率合併")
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

    print("\n=== [2/2] 產生全台靜態 parking.json（OSM + 選填 TDX 費率合併）===")
    parking_list = fetch_osm_parking()
    tdx_merged_cnt = 0
    tdx_added_cnt = 0
    tdx_city_stats: List[Tuple[str, str]] = []
    if not args.skip_tdx and TDX_CLIENT_ID and TDX_CLIENT_SECRET:
        try:
            tdx_list = fetch_tdx_parking(stats_out=tdx_city_stats)
            parking_list, tdx_merged_cnt, tdx_added_cnt = merge_tdx_into_parking(parking_list, tdx_list)
        except Exception as err:
            print(f"[警告] TDX 合併失敗（{err}），保留 OSM 停車場資料繼續輸出。")
            write_summary_line(f"- `TDX 停車場費率`：⚠️ 略過（{err}）")
    elif args.skip_tdx:
        print("[TDX] 已指定 --skip-tdx，略過 TDX 費率合併。")
    else:
        print("[TDX] 未設定 TDX_CLIENT_ID / TDX_CLIENT_SECRET，僅輸出 OSM 停車場（含 charge/maxstay/payment/phone）。")

    if len(parking_list) >= parking_guard and len(parking_list) > 0:
        write_compact_json(parking_path, parking_list)
        fare_total = sum(1 for it in parking_list if it.get("fr"))
        tdx_note = f"（TDX 補齊 {tdx_merged_cnt:,}、新增 {tdx_added_cnt:,}）" if (tdx_merged_cnt or tdx_added_cnt) else ""
        named_total = sum(1 for it in parking_list if not is_generic_parking_name(it.get("n", "")))
        write_summary_line(
            f"- `parking.json`：✅ 已更新 **{len(parking_list):,}** 筆（具全名 **{named_total:,}** 筆），含費率文字 **{fare_total:,}** 筆{tdx_note}"
        )
    else:
        print(f"[保護] parking.json 新筆數 {len(parking_list):,} 低於門檻 {parking_guard:,}，保留舊檔不覆蓋")
        write_summary_line(
            f"- `parking.json`：🛡️ 已保護保留舊檔（新筆數 {len(parking_list):,} 低於門檻 {parking_guard:,}）"
        )

    # 將 TDX 各縣市 HTTP 狀態寫入 GitHub Actions Summary，方便排查無資料／404／429 限流
    if tdx_city_stats:
        zero_or_err = [f"{c}: {st}" for c, st in tdx_city_stats if "收錄 0 筆" in st or "HTTP 200" not in st]
        if zero_or_err:
            print("[TDX 縣市檢查] 非 200 或 0 筆：" + " ｜ ".join(zero_or_err))
        write_summary_line("\n<details><summary>TDX 各縣市抓取狀態明細</summary>\n")
        write_summary_line("| 縣市 | 狀態 |")
        write_summary_line("| --- | --- |")
        for city, st in tdx_city_stats:
            write_summary_line(f"| `{city}` | {st} |")
        write_summary_line("\n</details>\n")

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
