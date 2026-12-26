"""Taiwan speed camera & tech-enforcement open data ETL pipeline.

Fetches official Taiwan National Police Agency (data.gov.tw) fixed speed camera
datasets plus optional extra CSV/JSON sources, normalizes coordinates (WGS84 &
TWD97 TM2), parses Chinese compass bearings, classifies roadClass
(surface / expressway / freeway), deduplicates nearby points, validates against
schemas/tw_cameras.schema.json, and writes tw_cameras.json.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import io
import json
import math
import re
from datetime import date
from pathlib import Path
from typing import Any, Literal

import httpx
import jsonschema

RoadClass = Literal["surface", "expressway", "freeway"]

# Official Taiwan NPA (內政部警政署) nationwide speed enforcement camera dataset on data.gov.tw
# Dataset 7320 is updated daily; resolving via data.gov.tw API avoids hardcoded stale resource UUIDs.
DEFAULT_DATA_GOV_DATASETS: list[dict[str, Any]] = [
    {
        "name": "npa_fixed_speed_7320",
        "dataset_id": 7320,
        "type": "fixed_speed",
    },
]

SCHEMA_PATH = Path(__file__).resolve().parents[1] / "schemas" / "tw_cameras.schema.json"
SEED_PATH = Path(__file__).resolve().parent / "seed_tw_cameras.json"

FREEWAY_PATTERN = re.compile(
    r"(國道|高速公路|(?<![建愛經興開中民萬復報救衛立定])國(?:10|[一二三四五六七八九十1-9])(?:號|線|甲|乙|K|k|北|南|東|西|\s|$))"
)
EXPRESSWAY_PATTERN = re.compile(
    r"(快速公路|快速道路|台6[124568]|台7[2468]|台8[2468]|高架|環東大道|洲美快速|建國高架|市民高架|新生高架|水源快速|中彰快速|東西向快速)"
)


def twd97_to_wgs84(x: float, y: float) -> tuple[float, float]:
    """Convert TWD97 / TM2 (EPSG:3826, central meridian 121°E) to WGS84 (lat, lng)."""
    a = 6378137.0
    b = 6356752.314245
    lon0 = math.radians(121.0)
    k0 = 0.9999
    dx = 250000.0
    dy = 0.0

    e = math.sqrt(1.0 - (b * b) / (a * a))
    e2 = (e * e) / (1.0 - e * e)

    x_adj = x - dx
    y_adj = y - dy

    m = y_adj / k0
    mu = m / (a * (1.0 - e**2 / 4.0 - 3.0 * e**4 / 64.0 - 5.0 * e**6 / 256.0))
    e1 = (1.0 - math.sqrt(1.0 - e * e)) / (1.0 + math.sqrt(1.0 - e * e))

    j1 = 3.0 * e1 / 2.0 - 27.0 * e1**3 / 32.0
    j2 = 21.0 * e1**2 / 16.0 - 55.0 * e1**4 / 32.0
    j3 = 151.0 * e1**3 / 96.0
    j4 = 1097.0 * e1**4 / 512.0

    fp = (
        mu
        + j1 * math.sin(2.0 * mu)
        + j2 * math.sin(4.0 * mu)
        + j3 * math.sin(6.0 * mu)
        + j4 * math.sin(8.0 * mu)
    )

    c1 = e2 * (math.cos(fp) ** 2)
    t1 = math.tan(fp) ** 2
    r1 = a * (1.0 - e * e) / ((1.0 - (e * math.sin(fp)) ** 2) ** 1.5)
    n1 = a / math.sqrt(1.0 - (e * math.sin(fp)) ** 2)
    d = x_adj / (n1 * k0)

    q1 = n1 * math.tan(fp) / r1
    q2 = (d**2) / 2.0
    q3 = (5.0 + 3.0 * t1 + 10.0 * c1 - 4.0 * c1**2 - 9.0 * e2) * (d**4) / 24.0
    q4 = (
        (61.0 + 90.0 * t1 + 298.0 * c1 + 45.0 * t1**2 - 3.0 * c1**2 - 252.0 * e2)
        * (d**6)
        / 720.0
    )
    lat = fp - q1 * (q2 - q3 + q4)

    q5 = d
    q6 = (1.0 + 2.0 * t1 + c1) * (d**3) / 6.0
    q7 = (5.0 - 2.0 * c1 + 28.0 * t1 - 3.0 * c1**2 + 8.0 * e2 + 24.0 * t1**2) * (d**5) / 120.0
    lng = lon0 + (q5 - q6 + q7) / math.cos(fp)

    return round(math.degrees(lat), 6), round(math.degrees(lng), 6)


def parse_bearing(text: str | None) -> tuple[float | None, bool]:
    """Parse Taiwan Chinese road direction text into (bearing_degrees, bidirectional)."""
    cleaned = (text or "").strip().replace(" ", "")
    if not cleaned:
        return None, True

    if any(token in cleaned for token in ("雙向", "雙", "各方向", "全方位", "多向")):
        return None, True

    # Explicit "A往B" / "A向B" patterns indicate travel toward B
    from_to = re.search(r"[東南西北]往([東南西北]{1,2})", cleaned)
    if from_to:
        target = from_to.group(1)
    else:
        target = cleaned

    direction_map: list[tuple[str, float]] = [
        ("東北", 45.0),
        ("東南", 135.0),
        ("西南", 225.0),
        ("西北", 315.0),
        ("北", 0.0),
        ("東", 90.0),
        ("南", 180.0),
        ("西", 270.0),
    ]
    for token, deg in direction_map:
        if token in target:
            return deg, False

    return None, True


def classify_road_class(road: str, district: str = "") -> RoadClass:
    """Classify road into freeway / expressway / surface for white-plate scooter filtering."""
    combined = f"{district} {road}"
    if FREEWAY_PATTERN.search(combined):
        return "freeway"
    if EXPRESSWAY_PATTERN.search(combined):
        return "expressway"
    return "surface"


def parse_speed_limit(raw: Any) -> int | None:
    """Extract numeric speed limit in [20, 130] km/h or return None."""
    if raw is None:
        return None
    if isinstance(raw, (int, float)):
        val = int(raw)
        return val if 20 <= val <= 130 else None
    match = re.search(r"(\d{2,3})", str(raw))
    if not match:
        return None
    val = int(match.group(1))
    return val if 20 <= val <= 130 else None


def _clean_row_keys(row: dict[str, Any]) -> dict[str, Any]:
    return {k.lstrip("\ufeff").strip(): (v.strip() if isinstance(v, str) else v) for k, v in row.items() if k is not None}


def _first_present(row: dict[str, Any], keys: tuple[str, ...]) -> Any:
    for key in keys:
        if key in row and row[key] not in (None, ""):
            return row[key]
    return None


def _extract_lat_lng(row: dict[str, Any]) -> tuple[float, float] | None:
    raw_lng = _first_present(row, ("經度", "Longitude", "longitude", "lng", "lon", "WGS84經度", "X", "x", "TWD97_X"))
    raw_lat = _first_present(row, ("緯度", "Latitude", "latitude", "lat", "WGS84緯度", "Y", "y", "TWD97_Y"))
    if raw_lng is None or raw_lat is None:
        return None
    try:
        x_or_lng = float(str(raw_lng).strip())
        y_or_lat = float(str(raw_lat).strip())
    except ValueError:
        return None

    # Detect TWD97 meters vs WGS84 degrees
    if 100000.0 <= x_or_lng <= 400000.0 and 2400000.0 <= y_or_lat <= 2900000.0:
        lat, lng = twd97_to_wgs84(x_or_lng, y_or_lat)
    else:
        lat, lng = round(y_or_lat, 6), round(x_or_lng, 6)

    if not (21.5 <= lat <= 26.5 and 118.0 <= lng <= 123.0):
        return None
    return lat, lng


def _infer_camera_type(row: dict[str, Any], default_type: str) -> str:
    text = " ".join(
        str(_first_present(row, (k,)) or "")
        for k in ("執法項目", "取締項目", "類型", "type", "設置地址", "Address", "地點")
    )
    if "區間" in text:
        return "interval_speed"
    if any(k in text for k in ("科技執法", "闖紅燈", "兩段式", "未依規定", "違規停車", "跨越雙白線")):
        return "tech_enforcement"
    return default_type


def normalize_rows(
    rows: list[dict[str, Any]],
    default_type: str = "fixed_speed",
) -> tuple[list[dict[str, Any]], dict[str, int]]:
    """Normalize raw CSV/JSON rows into schema-compliant camera dicts."""
    cameras: list[dict[str, Any]] = []
    skipped = 0

    for raw in rows:
        row = _clean_row_keys(raw)
        coords = _extract_lat_lng(row)
        if coords is None:
            skipped += 1
            continue
        lat, lng = coords

        city = str(_first_present(row, ("設置市縣", "CityName", "縣市", "city")) or "")
        region = str(_first_present(row, ("設置鄉鎮市區", "RegionName", "行政區", "鄉鎮市區", "district")) or "")
        district = f"{city}{region}".strip() or "台灣"
        road = str(_first_present(row, ("設置地址", "Address", "設置地點", "地點", "路段", "road")) or "").strip()
        if not road:
            road = district

        direction_raw = _first_present(row, ("拍攝方向", "direct", "方向", "行向", "bearing"))
        if isinstance(direction_raw, (int, float)) and 0 <= float(direction_raw) <= 360:
            bearing, bidirectional = float(direction_raw), bool(row.get("bidirectional", False))
        else:
            bearing, bidirectional = parse_bearing(str(direction_raw or ""))

        speed_limit = parse_speed_limit(_first_present(row, ("速限", "limit", "限速", "speedLimit")))
        explicit_type = str(row.get("type") or "").strip()
        cam_type = (
            explicit_type
            if explicit_type in ("fixed_speed", "interval_speed", "tech_enforcement")
            else _infer_camera_type(row, default_type)
        )
        road_class = str(row.get("roadClass") or classify_road_class(road, district))
        if road_class not in ("surface", "expressway", "freeway"):
            road_class = classify_road_class(road, district)

        raw_id = str(row.get("id") or "").strip()
        if not raw_id:
            digest = hashlib.sha1(f"{lat:.5f},{lng:.5f},{cam_type},{road}".encode("utf-8")).hexdigest()[:10]
            raw_id = f"tw-{digest}"

        cam: dict[str, Any] = {
            "id": raw_id,
            "lat": lat,
            "lng": lng,
            "type": cam_type,
            "roadClass": road_class,
            "speedLimit": speed_limit,
            "bearing": bearing,
            "bidirectional": bidirectional,
            "road": road,
            "district": district,
        }
        cameras.append(cam)

    return cameras, {"total": len(rows), "valid": len(cameras), "skipped": skipped}


def _haversine_meters(lat1: float, lng1: float, lat2: float, lng2: float) -> float:
    r = 6371000.0
    p1, p2 = math.radians(lat1), math.radians(lat2)
    dp = math.radians(lat2 - lat1)
    dl = math.radians(lng2 - lng1)
    a = math.sin(dp / 2.0) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2.0) ** 2
    return 2.0 * r * math.asin(math.sqrt(a))


def _detail_score(cam: dict[str, Any]) -> int:
    score = 0
    if cam.get("speedLimit") is not None:
        score += 4
    if cam.get("bearing") is not None and not cam.get("bidirectional", True):
        score += 3
    if cam.get("type") != "fixed_speed":
        score += 1
    score += min(len(cam.get("road", "")), 20) // 5
    return score


def deduplicate_cameras(cameras: list[dict[str, Any]], threshold_meters: float = 35.0) -> list[dict[str, Any]]:
    """Merge duplicate camera entries within threshold_meters, keeping richer metadata."""
    kept: list[dict[str, Any]] = []
    # Simple spatial bucket (~0.001 deg ~ 110m) keeps deduplication O(N)
    buckets: dict[tuple[int, int], list[int]] = {}

    for cam in cameras:
        bx = int(cam["lat"] * 1000)
        by = int(cam["lng"] * 1000)
        merged_idx: int | None = None
        for dx in (-1, 0, 1):
            for dy in (-1, 0, 1):
                for idx in buckets.get((bx + dx, by + dy), []):
                    existing = kept[idx]
                    if existing["type"] == cam["type"] and _haversine_meters(
                        existing["lat"], existing["lng"], cam["lat"], cam["lng"]
                    ) <= threshold_meters:
                        merged_idx = idx
                        break
                if merged_idx is not None:
                    break
            if merged_idx is not None:
                break

        if merged_idx is None:
            new_idx = len(kept)
            kept.append(cam)
            buckets.setdefault((bx, by), []).append(new_idx)
        else:
            if _detail_score(cam) > _detail_score(kept[merged_idx]):
                kept[merged_idx] = cam

    return kept


def build_payload(cameras: list[dict[str, Any]], source: str, version: str | None = None) -> dict[str, Any]:
    return {
        "version": version or date.today().isoformat(),
        "source": source,
        "cameras": cameras,
    }


def validate_payload(payload: dict[str, Any], schema_path: Path = SCHEMA_PATH) -> None:
    schema = json.loads(schema_path.read_text(encoding="utf-8"))
    jsonschema.validate(instance=payload, schema=schema)


def _resolve_data_gov_urls(dataset_id: int, timeout: float = 20.0) -> list[str]:
    meta_url = f"https://data.gov.tw/api/v2/rest/dataset/{dataset_id}"
    headers = {"User-Agent": "VoiceNav-Taiwan-DataPipeline/1.0"}
    with httpx.Client(timeout=timeout, follow_redirects=True, headers=headers) as client:
        resp = client.get(meta_url)
        resp.raise_for_status()
        data = resp.json()
        dists = data.get("result", {}).get("distribution", [])
        urls = [d["resourceDownloadUrl"] for d in dists if d.get("resourceDownloadUrl")]
        return urls


def _fetch_remote_rows(url: str, timeout: float = 25.0) -> list[dict[str, Any]]:
    headers = {"User-Agent": "VoiceNav-Taiwan-DataPipeline/1.0"}
    with httpx.Client(timeout=timeout, follow_redirects=True, headers=headers) as client:
        resp = client.get(url)
        resp.raise_for_status()
        content_type = resp.headers.get("content-type", "").lower()
        text = resp.content.decode("utf-8-sig", errors="replace")

        if "json" in content_type or text.lstrip().startswith(("{", "[")):
            parsed = json.loads(text)
            if isinstance(parsed, list):
                return parsed
            if isinstance(parsed, dict):
                result = parsed.get("result")
                if isinstance(result, dict) and isinstance(result.get("records"), list):
                    return result["records"]
                if isinstance(parsed.get("cameras"), list):
                    return parsed["cameras"]
            return []

        # NPA CSV sometimes includes a second Chinese description row right after the English header row
        reader = csv.DictReader(io.StringIO(text))
        return list(reader)


def _load_local_file(path: Path) -> list[dict[str, Any]]:
    if path.suffix.lower() == ".json":
        parsed = json.loads(path.read_text(encoding="utf-8-sig"))
        if isinstance(parsed, dict) and isinstance(parsed.get("cameras"), list):
            return parsed["cameras"]
        if isinstance(parsed, list):
            return parsed
        return []
    with path.open("r", encoding="utf-8-sig", newline="") as f:
        return list(csv.DictReader(f))


def main() -> int:
    parser = argparse.ArgumentParser(description="Fetch and normalize Taiwan speed cameras")
    parser.add_argument("--output", type=Path, required=True, help="Output tw_cameras.json path")
    parser.add_argument("--extra-csv", type=Path, action="append", default=[], help="Optional extra CSV/JSON files")
    parser.add_argument("--offline-seed", action="store_true", help="Skip live network fetch and use seed data")
    args = parser.parse_args()

    all_cameras: list[dict[str, Any]] = []
    sources_used: list[str] = []

    if not args.offline_seed:
        for ds in DEFAULT_DATA_GOV_DATASETS:
            try:
                urls = _resolve_data_gov_urls(ds["dataset_id"])
                for url in urls:
                    rows = _fetch_remote_rows(url)
                    cams, stats = normalize_rows(rows, default_type=ds["type"])
                    if cams:
                        all_cameras.extend(cams)
                        sources_used.append(ds["name"])
                        print(f"[{ds['name']}] fetched {stats['valid']} valid cameras (skipped {stats['skipped']})")
                        break
            except Exception as exc:
                print(f"[{ds['name']}] fetch skipped ({exc})")

    if SEED_PATH.exists():
        seed_rows = _load_local_file(SEED_PATH)
        seed_cams, _ = normalize_rows(seed_rows, default_type="fixed_speed")
        all_cameras.extend(seed_cams)
        sources_used.append("tw_curated_seed")

    for extra in args.extra_csv:
        extra_rows = _load_local_file(extra)
        extra_cams, stats = normalize_rows(extra_rows, default_type="tech_enforcement")
        all_cameras.extend(extra_cams)
        sources_used.append(extra.name)
        print(f"[{extra.name}] loaded {stats['valid']} valid cameras (skipped {stats['skipped']})")

    deduped = deduplicate_cameras(all_cameras, threshold_meters=35.0)
    payload = build_payload(deduped, source="+".join(sources_used) or "empty")
    validate_payload(payload)

    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8")
    print(f"Wrote {len(deduped)} validated Taiwan cameras to {args.output}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
