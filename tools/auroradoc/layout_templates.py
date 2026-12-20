"""
`auroradoc` v2 — Declarative Geometric Slot-Template Engine & Port-Preserving HiGraph Compiler.

Zero manual `(x, y)` pixel coordinates: every sheet is compiled deterministically from
semantic slot assignments (or directly from `lean_env.json` for `derived_env_cone`) into:
  - character-budget-sized cards `(x, y, w, h)`
  - labeled architectural zone frames `(x, y, w, h, label, tone, collapsible)`
  - pinned Left Input / Right Output boundary rail ports with 1-click cross-sheet wire walking
  - orthogonal obstacle-aware SVG edge paths with rounded corners and non-overlapping pills
  - mathematical zero-overlap verification via `verify_map_geometry(sheets)`

Supported templates:
  1. `adjoint_square`        — Canonical 2D mode geometry (`G`, `M_s`, `L ⇄ K`, shifts, spine column)
  2. `commuting_squares_2x2` — 1×1 / 2×1 / 2×2 grid of 4-corner commuting diagrams + centered `∎` 2-cell
  3. `strata_grid`           — `R` architectural strata × `C` aligned columns + collapsible `morgue_rail`
  4. `cospan_pipeline`       — Left/Right branches converging into central apex + target projections
  5. `derived_env_cone`      — 100% compiler-derived module & constant dependency DAG from `lean_env.json`
"""

from __future__ import annotations

import math
from collections import defaultdict, deque
from typing import Any


# ---------------------------------------------------------------------------
# Typography & Spacing Constants (Single Source of Truth with verify_map_geometry)
# ---------------------------------------------------------------------------

TITLE_CHAR_PX = 7.4
SUB_CHAR_PX = 6.0
PILL_CHAR_PX = 6.4
ZONE_CHAR_PX = 6.6

MIN_CARD_W = 212.0
MAX_CARD_W = 420.0
CARD_H_COMPACT = 92.0
CARD_H_STD = 110.0
CARD_H_TALL = 122.0

WITNESS_MIN_W = 148.0
WITNESS_H = 66.0

PORT_W = 178.0
PORT_H = 48.0
PORT_GAP_Y = 18.0
RAIL_PAD_X = 20.0
RAIL_GUTTER = 76.0

CANVAS_PAD_X = 28.0
CANVAS_PAD_Y = 26.0

ZONE_HDR_H = 26.0
ZONE_PAD_X = 22.0
ZONE_PAD_TOP = 38.0
ZONE_PAD_BOT = 22.0

COL_GAP = 92.0
ROW_GAP = 68.0
STRATUM_GAP = 28.0
SPINE_GAP = 104.0
COSPAN_GAP = 104.0
MORGUE_GAP = 34.0

PILL_H = 20.0
PILL_MIN_W = 54.0


class GeometryVerificationError(ValueError):
    """Raised when `verify_map_geometry` detects any AABB overlap, clip, or dangling wire."""


# ---------------------------------------------------------------------------
# AABB Geometry Helpers
# ---------------------------------------------------------------------------

Box = tuple[float, float, float, float]


def boxes_overlap(a: Box, b: Box, pad: float = 0.0) -> bool:
    ax, ay, aw, ah = a
    bx, by, bw, bh = b
    return not (
        ax + aw + pad <= bx
        or bx + bw + pad <= ax
        or ay + ah + pad <= by
        or by + bh + pad <= ay
    )


def seg_intersects_box(
    p0: tuple[float, float],
    p1: tuple[float, float],
    box: Box,
    pad: float = 4.0,
) -> bool:
    """Exact axis-aligned (or general) segment vs padded AABB intersection test."""
    x0, y0 = p0
    x1, y1 = p1
    bx, by, bw, bh = box
    rx0, ry0 = bx - pad, by - pad
    rx1, ry1 = bx + bw + pad, by + bh + pad

    min_x, max_x = (x0, x1) if x0 <= x1 else (x1, x0)
    min_y, max_y = (y0, y1) if y0 <= y1 else (y1, y0)
    if max_x < rx0 or min_x > rx1 or max_y < ry0 or min_y > ry1:
        return False
    # Fast exact check for orthogonal segments
    if abs(x0 - x1) < 1e-6 or abs(y0 - y1) < 1e-6:
        return True
    # Liang-Barsky for general segments
    dx = x1 - x0
    dy = y1 - y0
    t0, t1 = 0.0, 1.0
    for p, q in ((-dx, x0 - rx0), (dx, rx1 - x0), (-dy, y0 - ry0), (dy, ry1 - y0)):
        if abs(p) < 1e-9:
            if q < 0:
                return False
        else:
            r = q / p
            if p < 0:
                if r > t1:
                    return False
                if r > t0:
                    t0 = r
            else:
                if r < t0:
                    return False
                if r < t1:
                    t1 = r
    return t0 <= t1


def compute_card_size(node: dict[str, Any]) -> tuple[float, float]:
    """Size a card cleanly to its text character budgets so text never clips."""
    title = str(node.get("title") or node.get("id") or "")
    sub1 = str(node.get("sub1") or "")
    sub2 = str(node.get("sub2") or "")
    is_two_cell = bool(node.get("isTwoCell")) or node.get("kind") in ("witness2cell", "witness")

    if is_two_cell:
        req_w = max(
            WITNESS_MIN_W,
            len(title) * TITLE_CHAR_PX + 32.0,
            len(sub1) * SUB_CHAR_PX + 28.0,
            len(sub2) * SUB_CHAR_PX + 28.0,
        )
        wit_h = 84.0 if sub2.strip() else WITNESS_H
        return round(math.ceil(max(WITNESS_MIN_W, req_w) / 4.0) * 4.0, 1), wit_h

    # Reserve room for status badge/icon in header + horizontal padding
    title_w = len(title) * TITLE_CHAR_PX + 42.0
    sub1_w = len(sub1) * SUB_CHAR_PX + 32.0
    sub2_w = len(sub2) * SUB_CHAR_PX + 32.0
    req_w = max(MIN_CARD_W, title_w, sub1_w, sub2_w)
    # Snap up to clean 4px increments; allow growing past MAX_CARD_W if a title strictly requires it
    w = math.ceil(max(MIN_CARD_W, req_w) / 4.0) * 4.0
    if w > MAX_CARD_W and req_w <= MAX_CARD_W:
        w = MAX_CARD_W

    has_sub2 = bool(sub2.strip())
    has_cp = bool((node.get("claimReceipt") or {}).get("checkpoints")) or bool(
        node.get("checkpoints")
    )
    has_portal = bool(node.get("portal") or node.get("drillSheetId"))
    if has_sub2 and (has_cp or has_portal):
        h = CARD_H_TALL
    elif has_sub2:
        h = CARD_H_STD
    else:
        h = CARD_H_COMPACT
    return float(w), float(h)


def compute_pill_size(label: str) -> tuple[float, float]:
    text = (label or "").strip()
    if not text:
        return 0.0, 0.0
    pw = max(PILL_MIN_W, math.ceil((len(text) * PILL_CHAR_PX + 18.0) / 2.0) * 2.0)
    return float(pw), PILL_H


def is_morgue_node(node: dict[str, Any]) -> bool:
    slot = str(node.get("slot") or "").strip().lower()
    status = str(node.get("status") or node.get("rawStatus") or "").strip().lower()
    kind = str(node.get("kind") or "").strip().lower()
    return (
        bool(node.get("isMorgue"))
        or slot in ("morgue", "morgue_rail", "retired")
        or status in ("cold_water_rejected", "rejected", "morgue")
        or kind == "morgue"
    )


def _zone_spec_map(sheet: dict[str, Any]) -> dict[str, dict[str, Any]]:
    out: dict[str, dict[str, Any]] = {}
    for z in sheet.get("zones") or []:
        zid = str(z.get("id") or "")
        if zid:
            out[zid] = z
        if "row" in z and z["row"] is not None:
            out[f"row:{z['row']}"] = z
        if z.get("squareId"):
            out[f"sq:{z['squareId']}"] = z
        if z.get("slot"):
            out[f"slot:{str(z['slot']).lower()}"] = z
    return out


def _make_zone(
    zid: str,
    label: str,
    nodes_in_zone: list[dict[str, Any]],
    tone: str = "core",
    collapsible: bool = False,
    min_w: float = 0.0,
) -> dict[str, Any]:
    """Compute a crisp bounding zone frame enclosing `nodes_in_zone` with header clearance."""
    x0 = min(n["x"] for n in nodes_in_zone) - ZONE_PAD_X
    y0 = min(n["y"] for n in nodes_in_zone) - ZONE_PAD_TOP
    x1 = max(n["x"] + n["w"] for n in nodes_in_zone) + ZONE_PAD_X
    y1 = max(n["y"] + n["h"] for n in nodes_in_zone) + ZONE_PAD_BOT
    min_hdr_w = len(label) * ZONE_CHAR_PX + 36.0
    w = max(x1 - x0, min_w, min_hdr_w)
    return {
        "id": zid,
        "x": round(x0, 1),
        "y": round(y0, 1),
        "w": round(w, 1),
        "h": round(y1 - y0, 1),
        "label": label,
        "tone": tone,
        "collapsible": collapsible,
    }


def _place_morgue_rail(
    morgue_nodes: list[dict[str, Any]],
    body_x0: float,
    body_y0: float,
    body_x1: float,
    body_y1: float,
    position: str = "bottom",
    label: str = "Cold-Water Morgue (Pruned Alternatives)",
) -> dict[str, Any] | None:
    """Place rejected/morgue nodes into a collapsible right or bottom rail."""
    if not morgue_nodes:
        return None

    sizes = [compute_card_size(n) for n in morgue_nodes]
    if position == "right":
        col_w = max(w for w, _ in sizes)
        rx = body_x1 + MORGUE_GAP + ZONE_PAD_X
        ry = body_y0 + ZONE_PAD_TOP
        for n, (_, h) in zip(morgue_nodes, sizes):
            n["x"] = round(rx, 1)
            n["y"] = round(ry, 1)
            n["w"] = round(col_w, 1)
            n["h"] = round(h, 1)
            n["isMorgue"] = True
            ry += h + 20.0
        return _make_zone(
            "zone-morgue-rail", label, morgue_nodes, tone="morgue", collapsible=True
        )

    # Default: crisp bottom horizontal rail (wraps cleanly at 4 cards per row)
    max_per_row = 4
    rows: list[list[tuple[dict[str, Any], float, float]]] = []
    for i in range(0, len(morgue_nodes), max_per_row):
        chunk = [
            (morgue_nodes[j], sizes[j][0], sizes[j][1])
            for j in range(i, min(i + max_per_row, len(morgue_nodes)))
        ]
        rows.append(chunk)

    cur_y = body_y1 + MORGUE_GAP + ZONE_PAD_TOP
    for chunk in rows:
        row_h = max(h for _, _, h in chunk)
        cur_x = body_x0 + ZONE_PAD_X
        for n, w, _ in chunk:
            n["x"] = round(cur_x, 1)
            n["y"] = round(cur_y, 1)
            n["w"] = round(w, 1)
            n["h"] = round(row_h, 1)
            n["isMorgue"] = True
            cur_x += w + 28.0
        cur_y += row_h + 24.0

    return _make_zone(
        "zone-morgue-rail",
        label,
        morgue_nodes,
        tone="morgue",
        collapsible=True,
        min_w=max(0.0, body_x1 - body_x0),
    )


# ---------------------------------------------------------------------------
# Template 1: `adjoint_square`
# ---------------------------------------------------------------------------

def _classify_adjoint_slot(node: dict[str, Any]) -> str:
    if is_morgue_node(node):
        return "morgue"
    slot = str(node.get("slot") or "").strip().lower()
    zone = str(node.get("zone") or "").strip().lower()
    if slot in ("g", "ghost", "static", "top"):
        return "G"
    if slot in ("ms", "m0", "m_s", "m_0", "meta", "stage", "mid"):
        return "Ms"
    if slot in ("l", "l_skewrig", "pos", "left", "bottom_left", "bl"):
        return "L"
    if slot in ("k", "k_mu", "k_mumu", "neg", "right", "bottom_right", "br"):
        return "K"
    if slot in ("shift", "shift_down", "shift_up", "shift_need", "bridge", "cocut", "dual"):
        return "shifts"
    if slot.startswith("spine") or slot in ("proj", "projection", "fold", "target") or zone == "spine":
        return "spine"

    # Numeric (row, col) fallback
    row = node.get("row")
    col = node.get("col")
    if col is not None and str(col).lower() == "spine":
        return "spine"
    if isinstance(col, int) and col >= 2:
        return "spine"
    if row == 0:
        return "G"
    if row == 1:
        return "Ms"
    if row == 2:
        return "K" if col == 1 else "L"
    if row is not None and int(row) >= 3:
        return "shifts"
    return "spine"


def _layout_adjoint_square(sheet: dict[str, Any]) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    nodes = list(sheet.get("nodes") or [])
    zmeta = _zone_spec_map(sheet)

    buckets: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for n in nodes:
        buckets[_classify_adjoint_slot(n)].append(n)

    g_nodes = buckets["G"]
    ms_nodes = buckets["Ms"]
    l_nodes = buckets["L"]
    k_nodes = buckets["K"]
    shift_nodes = buckets["shifts"]
    spine_nodes = buckets["spine"]
    morgue_nodes = buckets["morgue"]

    # Size all cards cleanly
    card_sz = {n["id"]: compute_card_size(n) for n in nodes}

    # Horizontal width of the left L <-> K base
    l_w = max((card_sz[n["id"]][0] for n in l_nodes), default=248.0)
    k_w = max((card_sz[n["id"]][0] for n in k_nodes), default=248.0)
    lk_gap = 112.0  # generous channel for bidirectional L <-> K shift pills
    lk_span = l_w + lk_gap + k_w

    def row_total_w(ns: list[dict[str, Any]], gap: float = 36.0) -> float:
        if not ns:
            return 0.0
        return sum(card_sz[n["id"]][0] for n in ns) + gap * (len(ns) - 1)

    square_inner_w = max(lk_span, row_total_w(g_nodes), row_total_w(ms_nodes), row_total_w(shift_nodes, 30.0))
    sq_x0 = CANVAS_PAD_X + ZONE_PAD_X
    sq_cx = sq_x0 + square_inner_w / 2.0
    cur_y = CANVAS_PAD_Y + ZONE_PAD_TOP

    mode_nodes: list[dict[str, Any]] = []

    def place_centered_row(ns: list[dict[str, Any]], gap: float = 36.0) -> float:
        nonlocal cur_y
        if not ns:
            return cur_y
        rh = max(card_sz[n["id"]][1] for n in ns)
        tot_w = row_total_w(ns, gap)
        x = sq_cx - tot_w / 2.0
        for n in ns:
            w, _ = card_sz[n["id"]]
            n["x"] = round(x, 1)
            n["y"] = round(cur_y, 1)
            n["w"] = round(w, 1)
            n["h"] = round(rh, 1)
            mode_nodes.append(n)
            x += w + gap
        cur_y += rh + ROW_GAP
        return cur_y

    # Top G row & Mid Ms row
    place_centered_row(g_nodes)
    place_centered_row(ms_nodes)

    # Bottom L <-> K polarized pair (stacked cleanly if multiple nodes in L or K)
    if l_nodes or k_nodes:
        l_x = sq_cx - lk_span / 2.0
        k_x = l_x + l_w + lk_gap
        ly = cur_y
        for n in l_nodes:
            _, h = card_sz[n["id"]]
            n["x"] = round(l_x, 1)
            n["y"] = round(ly, 1)
            n["w"] = round(l_w, 1)
            n["h"] = round(h, 1)
            mode_nodes.append(n)
            ly += h + 28.0
        ky = cur_y
        for n in k_nodes:
            _, h = card_sz[n["id"]]
            n["x"] = round(k_x, 1)
            n["y"] = round(ky, 1)
            n["w"] = round(k_w, 1)
            n["h"] = round(h, 1)
            mode_nodes.append(n)
            ky += h + 28.0
        lk_bottom = max(ly - (28.0 if l_nodes else 0.0), ky - (28.0 if k_nodes else 0.0))
        cur_y = lk_bottom + ROW_GAP

    # Optional shift/bridge row below L <-> K
    place_centered_row(shift_nodes, gap=30.0)

    zones: list[dict[str, Any]] = []
    if mode_nodes:
        zm = zmeta.get("mode-square") or zmeta.get("core") or {}
        zones.append(
            _make_zone(
                zm.get("id", "zone-adjoint-modes"),
                zm.get("label", "Four-Mode Polarized Adjoint Core: (L_SkewRig ⇄ K_μ~μ) < M_s < G"),
                mode_nodes,
                tone=zm.get("tone", "core"),
            )
        )

    # Right-hand Spine Projection column
    if spine_nodes:
        sp_w = max(card_sz[n["id"]][0] for n in spine_nodes)
        left_right_edge = (zones[0]["x"] + zones[0]["w"]) if zones else CANVAS_PAD_X
        sp_x = left_right_edge + SPINE_GAP + ZONE_PAD_X
        sp_total_h = sum(card_sz[n["id"]][1] for n in spine_nodes) + 34.0 * max(0, len(spine_nodes) - 1)
        body_mid_y = (
            (zones[0]["y"] + zones[0]["h"] / 2.0)
            if zones
            else (CANVAS_PAD_Y + ZONE_PAD_TOP + sp_total_h / 2.0)
        )
        sp_y = max(CANVAS_PAD_Y + ZONE_PAD_TOP, body_mid_y - sp_total_h / 2.0)
        for n in spine_nodes:
            _, h = card_sz[n["id"]]
            n["x"] = round(sp_x, 1)
            n["y"] = round(sp_y, 1)
            n["w"] = round(sp_w, 1)
            n["h"] = round(h, 1)
            sp_y += h + 34.0
        zs = zmeta.get("spine") or zmeta.get("projections") or {}
        zones.append(
            _make_zone(
                zs.get("id", "zone-spine-projections"),
                zs.get("label", "Spine Projections & Semantic Folds"),
                spine_nodes,
                tone=zs.get("tone", "proof"),
            )
        )

    if morgue_nodes:
        bx0 = min(z["x"] for z in zones) if zones else CANVAS_PAD_X
        by0 = min(z["y"] for z in zones) if zones else CANVAS_PAD_Y
        bx1 = max(z["x"] + z["w"] for z in zones) if zones else CANVAS_PAD_X + 600.0
        by1 = max(z["y"] + z["h"] for z in zones) if zones else CANVAS_PAD_Y + 200.0
        mz = _place_morgue_rail(morgue_nodes, bx0, by0, bx1, by1, position="bottom")
        if mz:
            zones.append(mz)

    return nodes, zones


# ---------------------------------------------------------------------------
# Template 2: `commuting_squares_2x2`
# ---------------------------------------------------------------------------

def _corner_role(node: dict[str, Any]) -> str:
    slot = str(node.get("slot") or "").strip().lower()
    if slot in ("tl", "top_left", "top-left", "nw"):
        return "tl"
    if slot in ("tr", "top_right", "top-right", "ne"):
        return "tr"
    if slot in ("bl", "bottom_left", "bottom-left", "sw"):
        return "bl"
    if slot in ("br", "bottom_right", "bottom-right", "se"):
        return "br"
    if (
        slot in ("witness", "center", "2cell", "two_cell", "qed")
        or node.get("isTwoCell")
        or node.get("kind") in ("witness", "witness2cell")
    ):
        return "witness"
    row = node.get("row")
    col = node.get("col")
    if isinstance(row, int) and isinstance(col, int):
        return { (0, 0): "tl", (0, 1): "tr", (1, 0): "bl", (1, 1): "br" }.get((row % 2, col % 2), "extra")
    return "extra"


def _layout_commuting_squares_2x2(
    sheet: dict[str, Any],
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    orig_nodes = list(sheet.get("nodes") or [])
    edges = sheet.get("edges") or []
    zmeta = _zone_spec_map(sheet)

    morgue_nodes: list[dict[str, Any]] = []
    extra_nodes: list[dict[str, Any]] = []
    squares_order: list[str] = []
    squares: dict[str, dict[str, dict[str, Any]]] = {}

    for n in orig_nodes:
        if is_morgue_node(n):
            morgue_nodes.append(n)
            continue
        role = _corner_role(n)
        if role == "extra":
            extra_nodes.append(n)
            continue
        sq_id = str(
            n.get("squareId")
            or n.get("square_id")
            or n.get("square")
            or n.get("group")
            or n.get("zone")
            or "sq-0"
        )
        if sq_id not in squares:
            squares_order.append(sq_id)
            squares[sq_id] = {}
        squares[sq_id][role] = n

    out_nodes: list[dict[str, Any]] = []
    zones: list[dict[str, Any]] = []

    # Compute dimensions of each square first so 2x2 grid rows & columns align cleanly
    sq_geom: dict[str, dict[str, Any]] = {}
    for sq_id in squares_order:
        sq = squares[sq_id]
        corners = [sq[k] for k in ("tl", "tr", "bl", "br") if k in sq]
        corner_ids = [c["id"] for c in corners]

        # Synthesize centered clickable 2-cell witness box if not provided explicitly
        witness = sq.get("witness")
        if witness is None and len(corners) >= 2:
            # Inherit status from corners (prefer mechanized_universal if all mechanized_universal else mechanized_seed / stage_a)
            statuses = [str(c.get("status") or "stage_a") for c in corners]
            wit_status = (
                "mechanized_universal"
                if all(s == "mechanized_universal" for s in statuses)
                else ("mechanized_seed" if any("mechanized" in s for s in statuses) else "stage_a")
            )
            zm = zmeta.get(f"sq:{sq_id}") or zmeta.get(sq_id) or {}
            witness = {
                "id": f"{sq_id}-witness",
                "title": zm.get("witnessTitle", "∎ Commutes"),
                "sub1": zm.get("witnessSub", "Click: 4 corners + 4 arrows"),
                "sub2": "",
                "kind": "witness2cell",
                "status": wit_status,
                "truthStatus": wit_status,
                "rawStatus": wit_status,
                "isTwoCell": True,
                "squareId": sq_id,
                "slot": "witness",
                "obligation": zm.get(
                    "witnessObligation",
                    f"2-cell commutativity witness illuminating all corners and arrows of square `{sq_id}`.",
                ),
                "leanRefs": [],
            }
            sq["witness"] = witness
        elif witness is not None:
            witness["isTwoCell"] = True
            witness.setdefault("kind", "witness2cell")

        if witness is not None:
            # Collect all edges connecting corners of this square
            cset = set(corner_ids)
            sq_edge_ids = [
                str(e.get("id") or f"e-{idx}")
                for idx, e in enumerate(edges)
                if e.get("from") in cset and e.get("to") in cset
            ]
            witness["witnessCorners"] = corner_ids
            witness["squareNodes"] = corner_ids
            witness["witnessEdges"] = sq_edge_ids
            witness["squareEdges"] = sq_edge_ids

        # Measure corners & witness
        sz = {k: compute_card_size(v) for k, v in sq.items()}
        left_w = max(sz.get("tl", (MIN_CARD_W, 0))[0], sz.get("bl", (MIN_CARD_W, 0))[0])
        right_w = max(sz.get("tr", (MIN_CARD_W, 0))[0], sz.get("br", (MIN_CARD_W, 0))[0])
        top_h = max(sz.get("tl", (0, CARD_H_STD))[1], sz.get("tr", (0, CARD_H_STD))[1])
        bot_h = max(sz.get("bl", (0, CARD_H_STD))[1], sz.get("br", (0, CARD_H_STD))[1])
        wit_w, wit_h = sz.get("witness", (WITNESS_MIN_W, WITNESS_H))

        # Generous interior gap so ∎ box clears all 4 corners AND all 4 perimeter edge pills
        gap_x = max(wit_w + 108.0, 260.0)
        gap_y = max(wit_h + 96.0, 172.0)

        sq_w = left_w + gap_x + right_w + 2 * ZONE_PAD_X
        sq_h = top_h + gap_y + bot_h + ZONE_PAD_TOP + ZONE_PAD_BOT
        sq_geom[sq_id] = {
            "sq": sq,
            "left_w": left_w,
            "right_w": right_w,
            "top_h": top_h,
            "bot_h": bot_h,
            "wit_w": wit_w,
            "wit_h": wit_h,
            "gap_x": gap_x,
            "gap_y": gap_y,
            "zone_w": sq_w,
            "zone_h": sq_h,
        }

    # Lay out squares in 1 or 2 columns (2x2 grid for 3-4 squares)
    n_cols = 1 if len(squares_order) <= 1 else 2
    col_widths = [0.0] * n_cols
    grid_rows: list[list[str]] = []
    for idx, sq_id in enumerate(squares_order):
        r, c = divmod(idx, n_cols)
        if r == len(grid_rows):
            grid_rows.append([])
        grid_rows[r].append(sq_id)
        col_widths[c] = max(col_widths[c], sq_geom[sq_id]["zone_w"])

    sq_gap_outer_x = 52.0
    sq_gap_outer_y = 44.0

    cur_y = CANVAS_PAD_Y
    for row_sqs in grid_rows:
        row_h = max(sq_geom[sid]["zone_h"] for sid in row_sqs)
        cur_x = CANVAS_PAD_X
        for c_idx, sq_id in enumerate(row_sqs):
            g = sq_geom[sq_id]
            sq = g["sq"]
            inner_x0 = cur_x + ZONE_PAD_X
            inner_y0 = cur_y + ZONE_PAD_TOP
            # Stretch gap_x subtly if this square is narrower than its column peer
            extra_x = max(0.0, col_widths[c_idx] - g["zone_w"])
            gap_x = g["gap_x"] + extra_x
            left_x = inner_x0
            right_x = inner_x0 + g["left_w"] + gap_x
            top_y = inner_y0
            bot_y = inner_y0 + g["top_h"] + g["gap_y"]

            sq_nodes_placed: list[dict[str, Any]] = []
            if "tl" in sq:
                n = sq["tl"]
                n.update(x=round(left_x, 1), y=round(top_y, 1), w=round(g["left_w"], 1), h=round(g["top_h"], 1))
                sq_nodes_placed.append(n)
            if "tr" in sq:
                n = sq["tr"]
                n.update(x=round(right_x, 1), y=round(top_y, 1), w=round(g["right_w"], 1), h=round(g["top_h"], 1))
                sq_nodes_placed.append(n)
            if "bl" in sq:
                n = sq["bl"]
                n.update(x=round(left_x, 1), y=round(bot_y, 1), w=round(g["left_w"], 1), h=round(g["bot_h"], 1))
                sq_nodes_placed.append(n)
            if "br" in sq:
                n = sq["br"]
                n.update(x=round(right_x, 1), y=round(bot_y, 1), w=round(g["right_w"], 1), h=round(g["bot_h"], 1))
                sq_nodes_placed.append(n)
            if "witness" in sq:
                w_node = sq["witness"]
                cx = left_x + g["left_w"] + gap_x / 2.0
                cy = top_y + g["top_h"] + g["gap_y"] / 2.0
                w_node.update(
                    x=round(cx - g["wit_w"] / 2.0, 1),
                    y=round(cy - g["wit_h"] / 2.0, 1),
                    w=round(g["wit_w"], 1),
                    h=round(g["wit_h"], 1),
                )
                sq_nodes_placed.append(w_node)

            out_nodes.extend(sq_nodes_placed)
            zm = zmeta.get(f"sq:{sq_id}") or zmeta.get(sq_id) or {}
            z_lbl = zm.get("label") or f"Commuting Square · {sq_id}"
            zones.append(
                _make_zone(
                    zm.get("id", f"zone-{sq_id}"),
                    z_lbl,
                    sq_nodes_placed,
                    tone=zm.get("tone", "proof"),
                    min_w=col_widths[c_idx],
                )
            )
            cur_x += col_widths[c_idx] + sq_gap_outer_x
        cur_y += row_h + sq_gap_outer_y

    if extra_nodes:
        ex_x = CANVAS_PAD_X + ZONE_PAD_X
        ex_y = cur_y + ZONE_PAD_TOP
        ex_h = max(compute_card_size(n)[1] for n in extra_nodes)
        for n in extra_nodes:
            w, _ = compute_card_size(n)
            n.update(x=round(ex_x, 1), y=round(ex_y, 1), w=round(w, 1), h=round(ex_h, 1))
            out_nodes.append(n)
            ex_x += w + 32.0
        zones.append(_make_zone("zone-extra", "Summary & Auxiliary Theorems", extra_nodes, tone="core"))

    if morgue_nodes:
        bx0 = min(z["x"] for z in zones) if zones else CANVAS_PAD_X
        by0 = min(z["y"] for z in zones) if zones else CANVAS_PAD_Y
        bx1 = max(z["x"] + z["w"] for z in zones) if zones else CANVAS_PAD_X + 600.0
        by1 = max(z["y"] + z["h"] for z in zones) if zones else CANVAS_PAD_Y + 200.0
        mz = _place_morgue_rail(morgue_nodes, bx0, by0, bx1, by1, position="bottom")
        if mz:
            zones.append(mz)
        out_nodes.extend(morgue_nodes)

    return out_nodes, zones


# ---------------------------------------------------------------------------
# Template 3: `strata_grid`
# ---------------------------------------------------------------------------

def _layout_strata_grid(sheet: dict[str, Any]) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    nodes = list(sheet.get("nodes") or [])
    zmeta = _zone_spec_map(sheet)

    live_nodes: list[dict[str, Any]] = []
    morgue_nodes: list[dict[str, Any]] = []
    for n in nodes:
        if is_morgue_node(n):
            morgue_nodes.append(n)
        else:
            live_nodes.append(n)

    # Group live nodes into strata by `row` (fallback: zone order or 0)
    zone_order: dict[str, int] = {}
    for z in sheet.get("zones") or []:
        zid = str(z.get("id") or "")
        if zid and zid not in zone_order:
            zone_order[zid] = int(z["row"]) if z.get("row") is not None else len(zone_order)

    rows_map: dict[int, list[dict[str, Any]]] = defaultdict(list)
    for n in live_nodes:
        if n.get("row") is not None:
            r = int(n["row"])
        elif n.get("zone") and str(n["zone"]) in zone_order:
            r = zone_order[str(n["zone"])]
        else:
            r = 0
        rows_map[r].append(n)

    # Assign column indices inside each row (respecting explicit `col`, avoiding col collisions)
    col_widths: dict[int, float] = defaultdict(lambda: MIN_CARD_W)
    node_rc: dict[str, tuple[int, int]] = {}
    card_sz: dict[str, tuple[float, float]] = {}

    for r in sorted(rows_map.keys()):
        r_nodes = rows_map[r]
        used_cols: set[int] = set()
        # Sort stably: explicit col first, then original order
        indexed = list(enumerate(r_nodes))
        indexed.sort(key=lambda pair: (0 if pair[1].get("col") is not None else 1, pair[1].get("col") or 0, pair[0]))
        for _, n in indexed:
            w, h = compute_card_size(n)
            card_sz[n["id"]] = (w, h)
            c = int(n["col"]) if n.get("col") is not None else 0
            while c in used_cols:
                c += 1
            used_cols.add(c)
            node_rc[n["id"]] = (r, c)
            col_widths[c] = max(col_widths[c], w)

    sorted_cols = sorted(col_widths.keys())
    col_x: dict[int, float] = {}
    cur_x = CANVAS_PAD_X + ZONE_PAD_X
    for c in sorted_cols:
        col_x[c] = cur_x
        cur_x += col_widths[c] + COL_GAP

    grid_right_x = (cur_x - COL_GAP + ZONE_PAD_X) if sorted_cols else (CANVAS_PAD_X + 600.0)
    grid_w = max(grid_right_x - CANVAS_PAD_X, 320.0)

    zones: list[dict[str, Any]] = []
    cur_y = CANVAS_PAD_Y
    sorted_rows = sorted(rows_map.keys())
    tones = ["core", "proof", "os", "core", "proof", "os"]

    for idx_r, r in enumerate(sorted_rows):
        r_nodes = rows_map[r]
        row_h = max(card_sz[n["id"]][1] for n in r_nodes)
        ny = cur_y + ZONE_PAD_TOP
        for n in r_nodes:
            _, c = node_rc[n["id"]]
            n["x"] = round(col_x[c], 1)
            n["y"] = round(ny, 1)
            n["w"] = round(col_widths[c], 1)
            n["h"] = round(row_h, 1)

        # Look up stratum zone metadata
        z_hint = zmeta.get(f"row:{r}")
        if z_hint is None and r_nodes and r_nodes[0].get("zone"):
            z_hint = zmeta.get(str(r_nodes[0]["zone"]))
        z_hint = z_hint or {}
        z_label = z_hint.get("label") or f"Stratum L{r}"
        z_tone = z_hint.get("tone") or tones[idx_r % len(tones)]
        z_id = z_hint.get("id") or f"zone-stratum-{r}"
        z_box = {
            "id": z_id,
            "x": round(CANVAS_PAD_X, 1),
            "y": round(cur_y, 1),
            "w": round(max(grid_w, len(z_label) * ZONE_CHAR_PX + 40.0), 1),
            "h": round(ZONE_PAD_TOP + row_h + ZONE_PAD_BOT, 1),
            "label": z_label,
            "tone": z_tone,
            "collapsible": bool(z_hint.get("collapsible", False)),
        }
        zones.append(z_box)
        cur_y += z_box["h"] + STRATUM_GAP

    if morgue_nodes:
        morgue_pos = str(sheet.get("morguePosition") or ("right" if len(sorted_cols) <= 3 else "bottom")).lower()
        bx0 = min(z["x"] for z in zones) if zones else CANVAS_PAD_X
        by0 = min(z["y"] for z in zones) if zones else CANVAS_PAD_Y
        bx1 = max(z["x"] + z["w"] for z in zones) if zones else CANVAS_PAD_X + 600.0
        by1 = max(z["y"] + z["h"] for z in zones) if zones else CANVAS_PAD_Y + 200.0
        mz = _place_morgue_rail(morgue_nodes, bx0, by0, bx1, by1, position=morgue_pos)
        if mz:
            zones.append(mz)

    return nodes, zones


# ---------------------------------------------------------------------------
# Template 4: `cospan_pipeline`
# ---------------------------------------------------------------------------

def _classify_cospan_role(node: dict[str, Any]) -> str:
    if is_morgue_node(node):
        return "morgue"
    raw = str(node.get("branch") or node.get("slot") or "").strip().lower()
    if raw in ("left", "branch_a", "upper", "src_a", "party_a", "a"):
        return "left"
    if raw in ("right", "branch_b", "lower", "src_b", "party_b", "b"):
        return "right"
    if raw in ("apex", "cut", "bridge", "bridgecut", "pending", "joint", "join", "center"):
        return "apex"
    if raw in ("target", "out", "output", "proj", "projection", "sink", "downstream"):
        return "target"
    col = node.get("col")
    if col == 0:
        return "left"
    if col == 1:
        return "apex"
    if col == 2:
        return "right"
    return "target"


def _layout_cospan_pipeline(
    sheet: dict[str, Any],
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    nodes = list(sheet.get("nodes") or [])
    zmeta = _zone_spec_map(sheet)
    orientation = str(sheet.get("orientation") or "horizontal").lower()

    buckets: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for n in nodes:
        buckets[_classify_cospan_role(n)].append(n)

    left_ns = buckets["left"]
    right_ns = buckets["right"]
    apex_ns = buckets["apex"]
    target_ns = buckets["target"]
    morgue_ns = buckets["morgue"]

    card_sz = {n["id"]: compute_card_size(n) for n in nodes}
    zones: list[dict[str, Any]] = []

    if orientation == "vertical":
        # Top row: Left & Right branches side by side -> Middle: Apex -> Bottom: Targets
        lw = max((card_sz[n["id"]][0] for n in left_ns), default=240.0)
        rw = max((card_sz[n["id"]][0] for n in right_ns), default=240.0)
        lx = CANVAS_PAD_X + ZONE_PAD_X
        ly = CANVAS_PAD_Y + ZONE_PAD_TOP
        for n in left_ns:
            _, h = card_sz[n["id"]]
            n.update(x=round(lx, 1), y=round(ly, 1), w=round(lw, 1), h=round(h, 1))
            ly += h + 26.0
        if left_ns:
            zl = zmeta.get("left") or zmeta.get("slot:left") or {}
            zones.append(_make_zone(zl.get("id", "zone-cospan-left"), zl.get("label", "Left Branch"), left_ns, zl.get("tone", "core")))

        rx = (zones[-1]["x"] + zones[-1]["w"] + COSPAN_GAP + ZONE_PAD_X) if zones else (lx + lw + COSPAN_GAP)
        ry = CANVAS_PAD_Y + ZONE_PAD_TOP
        for n in right_ns:
            _, h = card_sz[n["id"]]
            n.update(x=round(rx, 1), y=round(ry, 1), w=round(rw, 1), h=round(h, 1))
            ry += h + 26.0
        if right_ns:
            zr = zmeta.get("right") or zmeta.get("slot:right") or {}
            zones.append(_make_zone(zr.get("id", "zone-cospan-right"), zr.get("label", "Right Branch"), right_ns, zr.get("tone", "os")))

        top_x0 = min(z["x"] for z in zones) if zones else CANVAS_PAD_X
        top_x1 = max(z["x"] + z["w"] for z in zones) if zones else CANVAS_PAD_X + 640.0
        top_y1 = max(z["y"] + z["h"] for z in zones) if zones else CANVAS_PAD_Y + 120.0
        cx = (top_x0 + top_x1) / 2.0

        cur_y = top_y1 + ROW_GAP
        if apex_ns:
            tot_w = sum(card_sz[n["id"]][0] for n in apex_ns) + 34.0 * (len(apex_ns) - 1)
            ah = max(card_sz[n["id"]][1] for n in apex_ns)
            ax = max(CANVAS_PAD_X + ZONE_PAD_X, cx - tot_w / 2.0)
            for n in apex_ns:
                w, _ = card_sz[n["id"]]
                n.update(x=round(ax, 1), y=round(cur_y + ZONE_PAD_TOP, 1), w=round(w, 1), h=round(ah, 1))
                ax += w + 34.0
            za = zmeta.get("apex") or zmeta.get("slot:apex") or {}
            az = _make_zone(za.get("id", "zone-cospan-apex"), za.get("label", "Cospan Apex / Bridge Cut"), apex_ns, za.get("tone", "proof"))
            zones.append(az)
            cur_y = az["y"] + az["h"] + ROW_GAP

        if target_ns:
            tot_w = sum(card_sz[n["id"]][0] for n in target_ns) + 34.0 * (len(target_ns) - 1)
            th = max(card_sz[n["id"]][1] for n in target_ns)
            tx = max(CANVAS_PAD_X + ZONE_PAD_X, cx - tot_w / 2.0)
            for n in target_ns:
                w, _ = card_sz[n["id"]]
                n.update(x=round(tx, 1), y=round(cur_y + ZONE_PAD_TOP, 1), w=round(w, 1), h=round(th, 1))
                tx += w + 34.0
            zt = zmeta.get("target") or zmeta.get("slot:target") or {}
            zones.append(_make_zone(zt.get("id", "zone-cospan-target"), zt.get("label", "Target Projections"), target_ns, zt.get("tone", "core")))
    else:
        # Horizontal widescreen cospan: Stage 1 (Upper & Lower branches) -> Stage 2 (Central Apex) -> Stage 3 (Targets)
        col1_w = max((card_sz[n["id"]][0] for n in left_ns + right_ns), default=240.0)
        x1 = CANVAS_PAD_X + ZONE_PAD_X
        y_cur = CANVAS_PAD_Y
        if left_ns:
            ly = y_cur + ZONE_PAD_TOP
            for n in left_ns:
                _, h = card_sz[n["id"]]
                n.update(x=round(x1, 1), y=round(ly, 1), w=round(col1_w, 1), h=round(h, 1))
                ly += h + 26.0
            zl = zmeta.get("left") or zmeta.get("slot:left") or {}
            lz = _make_zone(zl.get("id", "zone-cospan-left"), zl.get("label", "Branch A (Left Wing)"), left_ns, zl.get("tone", "core"))
            zones.append(lz)
            y_cur = lz["y"] + lz["h"] + 34.0

        if right_ns:
            ry = y_cur + ZONE_PAD_TOP
            for n in right_ns:
                _, h = card_sz[n["id"]]
                n.update(x=round(x1, 1), y=round(ry, 1), w=round(col1_w, 1), h=round(h, 1))
                ry += h + 26.0
            zr = zmeta.get("right") or zmeta.get("slot:right") or {}
            rz = _make_zone(zr.get("id", "zone-cospan-right"), zr.get("label", "Branch B (Right Wing)"), right_ns, zr.get("tone", "os"))
            zones.append(rz)
            y_cur = rz["y"] + rz["h"]

        stage1_right = max((z["x"] + z["w"] for z in zones), default=CANVAS_PAD_X + col1_w + 2 * ZONE_PAD_X)
        stage1_top = min((z["y"] for z in zones), default=CANVAS_PAD_Y)
        stage1_bot = max((z["y"] + z["h"] for z in zones), default=CANVAS_PAD_Y + 320.0)
        mid_y = (stage1_top + stage1_bot) / 2.0

        # Stage 2: Central Apex
        stage2_right = stage1_right
        if apex_ns:
            aw = max(card_sz[n["id"]][0] for n in apex_ns)
            tot_ah = sum(card_sz[n["id"]][1] for n in apex_ns) + 30.0 * (len(apex_ns) - 1)
            ax = stage1_right + COSPAN_GAP + ZONE_PAD_X
            ay = max(CANVAS_PAD_Y + ZONE_PAD_TOP, mid_y - tot_ah / 2.0)
            for n in apex_ns:
                _, h = card_sz[n["id"]]
                n.update(x=round(ax, 1), y=round(ay, 1), w=round(aw, 1), h=round(h, 1))
                ay += h + 30.0
            za = zmeta.get("apex") or zmeta.get("slot:apex") or {}
            az = _make_zone(za.get("id", "zone-cospan-apex"), za.get("label", "Cospan Apex / Cut"), apex_ns, za.get("tone", "proof"))
            zones.append(az)
            stage2_right = az["x"] + az["w"]

        # Stage 3: Target Projections
        if target_ns:
            tw = max(card_sz[n["id"]][0] for n in target_ns)
            tot_th = sum(card_sz[n["id"]][1] for n in target_ns) + 30.0 * (len(target_ns) - 1)
            tx = stage2_right + COSPAN_GAP + ZONE_PAD_X
            ty = max(CANVAS_PAD_Y + ZONE_PAD_TOP, mid_y - tot_th / 2.0)
            for n in target_ns:
                _, h = card_sz[n["id"]]
                n.update(x=round(tx, 1), y=round(ty, 1), w=round(tw, 1), h=round(h, 1))
                ty += h + 30.0
            zt = zmeta.get("target") or zmeta.get("slot:target") or {}
            zones.append(_make_zone(zt.get("id", "zone-cospan-target"), zt.get("label", "Target Projections"), target_ns, zt.get("tone", "core")))

    if morgue_ns:
        bx0 = min(z["x"] for z in zones) if zones else CANVAS_PAD_X
        by0 = min(z["y"] for z in zones) if zones else CANVAS_PAD_Y
        bx1 = max(z["x"] + z["w"] for z in zones) if zones else CANVAS_PAD_X + 600.0
        by1 = max(z["y"] + z["h"] for z in zones) if zones else CANVAS_PAD_Y + 200.0
        mz = _place_morgue_rail(morgue_ns, bx0, by0, bx1, by1, position="bottom")
        if mz:
            zones.append(mz)

    return nodes, zones


# ---------------------------------------------------------------------------
# Template 5: `derived_env_cone` (100% Auto-Generated from `lean_env.json`)
# ---------------------------------------------------------------------------

def build_derived_env_cone_sheet(
    lean_env: dict[str, Any],
    workdag_map: dict[str, dict[str, Any]] | None = None,
    sheet_id: str = "sheet-derived-env-cone",
    domain_id: str = "derived-cone",
    num: str = "D",
) -> dict[str, Any]:
    """
    Generate the live compiler-derived Module & Constant Dependency DAG sheet
    100% automatically from `lean_env.json` (`modules[].imports` + `declarations[].usedConsts`).
    Scales cleanly from 16 modules to 300+ modules with zero TOML edits.
    """
    modules = list(lean_env.get("modules") or [])
    decls = lean_env.get("declarations") or {}
    workdag_map = workdag_map or {}

    mod_by_name = {m["module"]: m for m in modules}
    internal_mods = set(mod_by_name.keys())

    # Index declarations by defining module
    decls_by_mod: dict[str, list[dict[str, Any]]] = defaultdict(list)
    decl_to_mod: dict[str, str] = {}
    for full_name, d in decls.items():
        mname = d.get("module") or ""
        if mname:
            decls_by_mod[mname].append(d)
            decl_to_mod[full_name] = mname

    for mname in decls_by_mod:
        decls_by_mod[mname].sort(key=lambda d: (int(d.get("lineStart") or 0), str(d.get("fullName") or "")))

    # Cross-module constant reference counts from `usedConsts`
    cross_ref_counts: dict[tuple[str, str], int] = defaultdict(int)
    imported_by: dict[str, list[str]] = defaultdict(list)
    internal_imports: dict[str, list[str]] = {}

    for m in modules:
        mname = m["module"]
        imps = [imp for imp in (m.get("imports") or []) if imp in internal_mods and imp != mname]
        internal_imports[mname] = sorted(set(imps))
        for imp in internal_imports[mname]:
            imported_by[imp].append(mname)

    for full_name, d in decls.items():
        src_mod = d.get("module") or ""
        if src_mod not in internal_mods:
            continue
        for u in d.get("usedConsts") or []:
            dst_mod = decl_to_mod.get(u)
            if dst_mod and dst_mod != src_mod:
                cross_ref_counts[(dst_mod, src_mod)] += 1

    # Topological layering via Kahn's algorithm (longest path from leaves)
    in_deg: dict[str, int] = {m: len(internal_imports[m]) for m in internal_mods}
    layer: dict[str, int] = {m: 0 for m in internal_mods}
    q: deque[str] = deque(sorted(m for m, deg in in_deg.items() if deg == 0))
    visited: set[str] = set()

    while q:
        u = q.popleft()
        visited.add(u)
        for v in sorted(imported_by.get(u, [])):
            layer[v] = max(layer[v], layer[u] + 1)
            in_deg[v] -= 1
            if in_deg[v] == 0:
                q.append(v)

    # Graceful fallback if any hypothetical cycle exists
    for m in sorted(internal_mods - visited):
        layer[m] = max((layer[imp] + 1 for imp in internal_imports[m]), default=0)

    layers_map: dict[int, list[str]] = defaultdict(list)
    for mname, lyr in layer.items():
        layers_map[lyr].append(mname)

    def ns_group(mod_name: str) -> str:
        parts = mod_name.split(".")
        return ".".join(parts[:2]) if len(parts) >= 2 else parts[0]

    # Deterministic barycenter ordering within each layer to minimize edge crossings
    pos_in_layer: dict[str, float] = {}
    for lyr in sorted(layers_map.keys()):
        if lyr == 0:
            layers_map[lyr].sort(key=lambda m: (ns_group(m), m))
        else:
            def bary(m: str) -> tuple[float, str, str]:
                imps = [pos_in_layer[i] for i in internal_imports[m] if i in pos_in_layer]
                avg = sum(imps) / len(imps) if imps else 0.0
                return (avg, ns_group(m), m)

            layers_map[lyr].sort(key=bary)
        for idx, m in enumerate(layers_map[lyr]):
            pos_in_layer[m] = float(idx)

    # Build nodes (wrapping wide layers at MAX_COLS_PER_LAYER so 300+ modules stay crisp)
    max_cols = 5
    nodes: list[dict[str, Any]] = []
    mod_to_node_id: dict[str, str] = {}
    zones_spec: list[dict[str, Any]] = []

    visual_row = 0
    for lyr in sorted(layers_map.keys()):
        lyr_mods = layers_map[lyr]
        chunks = [lyr_mods[i : i + max_cols] for i in range(0, len(lyr_mods), max_cols)]
        for c_idx, chunk in enumerate(chunks):
            z_id = f"zone-cone-l{lyr}-{c_idx}"
            suffix = f" (part {c_idx + 1}/{len(chunks)})" if len(chunks) > 1 else ""
            zones_spec.append(
                {
                    "id": z_id,
                    "row": visual_row,
                    "label": f"Import Depth L{lyr}{suffix} · {len(chunk)} module(s)",
                    "tone": ["core", "proof", "os"][lyr % 3],
                }
            )
            for col_idx, mname in enumerate(chunk):
                m = mod_by_name[mname]
                nid = f"mod-{mname.replace('.', '-').lower()}"
                mod_to_node_id[mname] = nid
                m_decls = decls_by_mod.get(mname, [])
                thms = [d for d in m_decls if d.get("kind") == "theorem"]
                has_univ = any(
                    d.get("strengthGrade") in ("universal_theorem", "conditional_reduction")
                    for d in thms
                )
                reachable = bool(m.get("reachableFromRoot", True))
                if not reachable:
                    st = "stage_a"
                elif has_univ:
                    st = "mechanized_universal"
                elif m_decls:
                    st = "mechanized_seed"
                else:
                    st = "stage_a"

                wd = workdag_map.get(m.get("file", "")) or {}
                top_decls = sorted(
                    m_decls,
                    key=lambda d: (
                        0 if d.get("kind") == "theorem" else 1,
                        0 if d.get("gateStamp") != "none" else 1,
                        int(d.get("lineStart") or 0),
                    ),
                )[:16]
                lean_refs = [
                    {
                        "fullName": d["fullName"],
                        "shortName": d.get("shortName") or d["fullName"].split(".")[-1],
                        "module": d.get("module") or mname,
                        "file": d.get("file") or m.get("file") or "",
                        "lineStart": int(d.get("lineStart") or 1),
                        "lineEnd": int(d.get("lineEnd") or 1),
                        "kind": d.get("kind") or "def",
                        "signature": d.get("signature") or "",
                        "doc": d.get("doc") or "",
                        "axioms": list(d.get("axioms") or []),
                        "usedConsts": list(d.get("usedConsts") or []),
                        "gateStamp": d.get("gateStamp") or "none",
                        "strengthGrade": d.get("strengthGrade") or "type_or_def",
                        "resolved": True,
                    }
                    for d in top_decls
                ]

                top_used_by = {
                    other: cnt
                    for (src, other), cnt in sorted(cross_ref_counts.items())
                    if src == mname
                }
                top_uses = {
                    dep: cnt
                    for (dep, dst), cnt in sorted(cross_ref_counts.items())
                    if dst == mname
                }
                lines = int(m.get("lines") or 0)
                decl_cnt = int(m.get("declCount") or len(m_decls))
                thm_cnt = int(m.get("thmCount") or len(thms))
                v_exec = int(m.get("verifiedExecCount") or 0)
                v_snd = int(m.get("verifiedSoundCount") or 0)

                nodes.append(
                    {
                        "id": nid,
                        "row": visual_row,
                        "col": col_idx,
                        "zone": z_id,
                        "kind": "mod",
                        "status": st,
                        "truthStatus": st,
                        "rawStatus": st,
                        "statusDowngradeReason": (
                            None
                            if st == "mechanized_universal"
                            else ("Module unreachable from roots" if not reachable else "Definitions / seed theorems only")
                        ),
                        "title": mname,
                        "sub1": f"{lines:,} LoC · {decl_cnt} decls · {thm_cnt} thms",
                        "sub2": f"{v_exec} #exec · {v_snd} #sound"
                        + (f" · {wd.get('nodeId')}" if wd.get("nodeId") else ""),
                        "obligation": wd.get("summary")
                        or f"Compiler-derived Lean module `{mname}` (`{m.get('file', '')}`).",
                        "leanDeclNames": [r["fullName"] for r in lean_refs],
                        "leanRefs": lean_refs,
                        "modules": [mname],
                        "crossModuleDeps": {
                            "imports": internal_imports[mname],
                            "importedBy": sorted(set(imported_by.get(mname, []))),
                            "usesConstsByModule": top_uses,
                            "usedByConstsByModule": top_used_by,
                        },
                        "costs": [
                            ["File", m.get("file", "")],
                            ["Root Reachable", "yes" if reachable else "NO (orphan)"],
                            ["Import Depth", f"L{lyr}"],
                            ["Declarations / Thms", f"{decl_cnt} / {thm_cnt}"],
                        ],
                    }
                )
            visual_row += 1

    # Build direct import edges (apply transitive reduction when module count > 40 so big repos stay readable)
    edges: list[dict[str, Any]] = []
    use_reduction = len(modules) > 40
    reachable_cache: dict[str, set[str]] = {}

    if use_reduction:
        for mname in internal_mods:
            seen: set[str] = set()
            stack = list(internal_imports[mname])
            while stack:
                cur = stack.pop()
                if cur not in seen:
                    seen.add(cur)
                    stack.extend(internal_imports.get(cur, []))
            reachable_cache[mname] = seen

    e_idx = 0
    for mname in sorted(internal_mods):
        imps = internal_imports[mname]
        if use_reduction:
            reduced = [
                imp
                for imp in imps
                if not any(imp in reachable_cache.get(other, set()) for other in imps if other != imp)
            ]
        else:
            reduced = imps
        for imp in reduced:
            cnt = cross_ref_counts.get((imp, mname), 0)
            lbl = f"{cnt} refs" if cnt > 0 else "import"
            edges.append(
                {
                    "id": f"e-cone-{e_idx}",
                    "from": mod_to_node_id[imp],
                    "to": mod_to_node_id[mname],
                    "label": lbl,
                    "kind": "solid",
                }
            )
            e_idx += 1

    drawer_rows = [
        {
            "focusId": mod_to_node_id[m["module"]],
            "cells": [
                m["module"],
                f"L{layer[m['module']]}",
                f"{int(m.get('lines') or 0):,} LoC",
                f"{int(m.get('declCount') or 0)} decls · {int(m.get('thmCount') or 0)} thms · {int(m.get('verifiedExecCount') or 0)} #exec",
            ],
        }
        for m in sorted(modules, key=lambda x: (layer[x["module"]], x["module"]))
    ]

    return {
        "id": sheet_id,
        "num": num,
        "level": 1,
        "levelLabel": "L1",
        "domainId": domain_id,
        "parentSheetId": None,
        "parentNodeId": None,
        "template": "derived_env_cone",
        "title": "Live Compiler-Derived Module & Constant Dependency Cone",
        "shortTitle": "Derived Env Cone",
        "thesis": (
            f"100% auto-generated from Lean Environment (`{len(modules)}` modules, "
            f"`{len(decls)}` declarations, `0` manual layout coordinates): topological import depth "
            f"and cross-module `usedConsts` cone."
        ),
        "zones": zones_spec,
        "nodes": nodes,
        "edges": edges,
        "drawerTitle": "Live Lean Module Dependency Table (Auto-Derived from lean_env.json)",
        "drawerCols": ["Module", "Depth", "Lines", "Declarations & Gates"],
        "drawerRows": drawer_rows,
    }


# ---------------------------------------------------------------------------
# Port-Preserving Compound HiGraph Boundary Rails (L1 / L2 Child Sheets)
# ---------------------------------------------------------------------------

def _derive_cross_sheet_ports(
    sheets: list[dict[str, Any]],
    lean_env: dict[str, Any],
) -> dict[str, tuple[list[dict[str, Any]], list[dict[str, Any]]]]:
    """
    For every L1/L2 sheet, combine explicit spec `portals` with compiler-derived
    cross-module `usedConsts` dependencies from `lean_env.json` and cross-sheet edges.
    """
    decls = lean_env.get("declarations") or {}
    decl_to_mod = {k: str(v.get("module") or "") for k, v in decls.items()}

    # Map each Lean module -> owning (sheet_id, node_id, node_title, sheet_level)
    # Prefer L1/L2 non-derived sheets over L0 overview or derived_env_cone
    mod_owners: dict[str, list[tuple[int, str, str, str]]] = defaultdict(list)
    node_to_sheet: dict[str, tuple[str, str]] = {}

    for sh in sheets:
        sid = sh["id"]
        lvl = int(sh.get("level") or 0)
        is_derived = sh.get("template") == "derived_env_cone"
        prio = 0 if (lvl >= 1 and not is_derived) else (1 if not is_derived else 2)
        for n in sh.get("nodes") or []:
            nid = n["id"]
            node_to_sheet[nid] = (sid, str(n.get("title") or nid))
            n_mods: set[str] = set(n.get("modules") or [])
            for r in n.get("leanRefs") or []:
                if isinstance(r, dict) and r.get("module"):
                    n_mods.add(str(r["module"]))
            for m in n_mods:
                mod_owners[m].append((prio, sid, nid, str(n.get("title") or nid)))

    for m in mod_owners:
        mod_owners[m].sort(key=lambda t: (t[0], t[1], t[2]))

    # Precompute sheet -> set of owned modules & node -> set of referenced decls
    mod_to_decls: dict[str, list[str]] = defaultdict(list)
    for full_name, d in decls.items():
        if d.get("module"):
            mod_to_decls[str(d["module"])].append(full_name)

    # Track portal links between sheets (parent node -> child sheet)
    incoming_parent_portals: dict[str, list[tuple[str, str, str, str | None]]] = defaultdict(list)
    outgoing_child_portals: dict[str, list[tuple[str, str, str, str]]] = defaultdict(list)

    sheet_owned_mods: dict[str, set[str]] = defaultdict(set)
    sheet_node_decls: dict[tuple[str, str], set[str]] = defaultdict(set)
    for sh in sheets:
        sid = sh["id"]
        for n in sh.get("nodes") or []:
            nid = n["id"]
            n_mods_local: set[str] = set()
            for m in n.get("modules") or []:
                sheet_owned_mods[sid].add(str(m))
                n_mods_local.add(str(m))
            for r in n.get("leanRefs") or []:
                if isinstance(r, dict):
                    if r.get("module"):
                        sheet_owned_mods[sid].add(str(r["module"]))
                        n_mods_local.add(str(r["module"]))
                    if r.get("fullName") and r.get("fullName") in decls:
                        sheet_node_decls[(sid, nid)].add(str(r["fullName"]))
            # Also gather module-level declarations for cross-module dependency resolution
            for m in n_mods_local:
                for full_name in mod_to_decls.get(m, []):
                    sheet_node_decls[(sid, nid)].add(full_name)
            # Record explicit drill portals between sheets
            p_obj = n.get("portal")
            if isinstance(p_obj, dict):
                dst_sid = str(p_obj.get("sheetId") or p_obj.get("sheet_id") or "")
                dst_nid = p_obj.get("nodeId") or p_obj.get("node_id")
                if dst_sid and dst_sid != sid:
                    incoming_parent_portals[dst_sid].append(
                        (sid, nid, str(n.get("title") or nid), str(dst_nid) if dst_nid else None)
                    )
                    outgoing_child_portals[sid].append(
                        (dst_sid, str(dst_nid or ""), str(p_obj.get("label") or dst_sid), nid)
                    )

    # Reverse index: decl_name -> list of (sheet_id, node_id) that use it via usedConsts
    decl_consumers: dict[str, list[tuple[str, str]]] = defaultdict(list)
    for (sid, nid), dset in sorted(sheet_node_decls.items()):
        for dname in sorted(dset):
            for u in (decls.get(dname) or {}).get("usedConsts") or []:
                if u in decls:
                    decl_consumers[u].append((sid, nid))

    result: dict[str, tuple[list[dict[str, Any]], list[dict[str, Any]]]] = {}
    max_ports_per_side = 7

    for sh in sheets:
        sid = sh["id"]
        lvl = int(sh.get("level") or 0)
        if lvl < 1 or sh.get("template") == "derived_env_cone":
            result[sid] = ([], [])
            continue

        local_node_ids = {n["id"] for n in (sh.get("nodes") or [])}
        in_acc: dict[tuple[str, str], dict[str, Any]] = {}
        out_acc: dict[tuple[str, str], dict[str, Any]] = {}

        def add_port(
            acc: dict[tuple[str, str], dict[str, Any]],
            target_sid: str,
            target_nid: str,
            label: str,
            type_hint: str,
            local_nids: list[str],
            weight: int = 1,
            explicit: bool = False,
        ) -> None:
            key = (target_sid, target_nid)
            valid_locals = [ln for ln in local_nids if ln in local_node_ids]
            if key not in acc:
                acc[key] = {
                    "targetSheetId": target_sid,
                    "targetNodeId": target_nid,
                    "label": label,
                    "typeHint": type_hint,
                    "localNodeIds": list(dict.fromkeys(valid_locals)),
                    "weight": weight + (1000 if explicit else 0),
                }
            else:
                entry = acc[key]
                entry["weight"] += weight + (1000 if explicit else 0)
                for ln in valid_locals:
                    if ln not in entry["localNodeIds"]:
                        entry["localNodeIds"].append(ln)
                if explicit and label:
                    entry["label"] = label
                if explicit and type_hint:
                    entry["typeHint"] = type_hint

        # 1. Explicit portals from TOML/JSON spec
        for p in sh.get("portals") or []:
            side = str(p.get("side") or "left").strip().lower()
            t_sid = str(p.get("targetSheetId") or "")
            t_nid = str(p.get("targetNodeId") or "")
            if not t_sid and t_nid in node_to_sheet:
                t_sid = node_to_sheet[t_nid][0]
            if not t_sid or t_sid == sid:
                continue
            lbl = str(p.get("label") or t_nid or t_sid)
            hint = str(p.get("typeHint") or p.get("edgeLabel") or "")
            locals_p = list(p.get("localNodeIds") or p.get("connectedNodeIds") or [])
            if not locals_p and local_node_ids:
                locals_p = [next(iter(sorted(local_node_ids)))]
            target_acc = in_acc if side in ("left", "in", "input") else out_acc
            add_port(target_acc, t_sid, t_nid, lbl, hint, locals_p, weight=10, explicit=True)

        # 2. Compiler-derived incoming premises (`usedConsts` -> upstream sheet)
        for n in sh.get("nodes") or []:
            nid = n["id"]
            for dname in sorted(sheet_node_decls.get((sid, nid), set())):
                for u in (decls.get(dname) or {}).get("usedConsts") or []:
                    u_mod = decl_to_mod.get(u, "")
                    if not u_mod or u_mod in sheet_owned_mods[sid]:
                        continue
                    owners = [o for o in mod_owners.get(u_mod, []) if o[1] != sid and o[0] < 2]
                    if not owners:
                        continue
                    _, up_sid, up_nid, up_title = owners[0]
                    short_u = (decls.get(u) or {}).get("shortName") or u.split(".")[-1]
                    add_port(in_acc, up_sid, up_nid, up_title, f"{u_mod}.{short_u}", [nid], weight=1)

        # 3. Compiler-derived outgoing guarantees (this sheet's decls used by downstream sheets)
        for n in sh.get("nodes") or []:
            nid = n["id"]
            for dname in sorted(sheet_node_decls.get((sid, nid), set())):
                short_d = (decls.get(dname) or {}).get("shortName") or dname.split(".")[-1]
                d_mod = decl_to_mod.get(dname, "")
                for down_sid, down_nid in decl_consumers.get(dname, []):
                    if down_sid == sid:
                        continue
                    # Skip derived_env_cone as a downstream target when domain sheets exist
                    if down_sid == "sheet-derived-env-cone":
                        continue
                    down_title = node_to_sheet.get(down_nid, (down_sid, down_nid))[1]
                    add_port(out_acc, down_sid, down_nid, down_title, f"{d_mod}.{short_d}", [nid], weight=1)

        # 4. Parent-sheet incoming drill portals & child-sheet outgoing drill portals
        for p_sid, p_nid, p_title, local_target in incoming_parent_portals.get(sid, []):
            l_targets = [local_target] if (local_target and local_target in local_node_ids) else (
                [next(iter(sorted(local_node_ids)))] if local_node_ids else []
            )
            add_port(in_acc, p_sid, p_nid, f"↑ {p_title}", f"from {p_sid}", l_targets, weight=50)

        for c_sid, c_nid, c_lbl, local_src in outgoing_child_portals.get(sid, []):
            add_port(out_acc, c_sid, c_nid, f"↓ {c_lbl}", f"drill {c_sid}", [local_src], weight=50)

        def finalize_ports(acc: dict[tuple[str, str], dict[str, Any]], side: str) -> list[dict[str, Any]]:
            ranked = sorted(
                acc.values(),
                key=lambda item: (-item["weight"], item["targetSheetId"], item["targetNodeId"]),
            )[:max_ports_per_side]
            out_list: list[dict[str, Any]] = []
            for idx, item in enumerate(ranked):
                pid = f"{sid}-{'in' if side == 'left' else 'out'}-port-{idx}"
                lbl = item["label"]
                if len(lbl) > 22:
                    lbl = lbl[:21] + "…"
                hint = item["typeHint"]
                if len(hint) > 26:
                    hint = hint.split(".")[-1][:25]
                out_list.append(
                    {
                        "portId": pid,
                        "id": pid,
                        "side": "input" if side == "left" else "output",
                        "label": lbl,
                        "edgeLabel": hint or ("premise" if side == "left" else "guarantee"),
                        "typeHint": item["typeHint"],
                        "targetSheetId": item["targetSheetId"],
                        "targetNodeId": item["targetNodeId"],
                        "localNodeIds": item["localNodeIds"],
                        "connectedNodeIds": item["localNodeIds"],
                        "kind": "port",
                        "x": 0.0,
                        "y": 0.0,
                        "w": PORT_W,
                        "h": PORT_H,
                    }
                )
            return out_list

        result[sid] = (finalize_ports(in_acc, "left"), finalize_ports(out_acc, "right"))

    return result


def _attach_port_rails(
    nodes: list[dict[str, Any]],
    zones: list[dict[str, Any]],
    edges: list[dict[str, Any]],
    input_ports: list[dict[str, Any]],
    output_ports: list[dict[str, Any]],
) -> tuple[float, float]:
    """
    Shift sheet body if left input rail is present, position left/right rail ports cleanly
    aligned to their connected internal nodes with zero overlap, add rail zones and port wires,
    and return `(viewBox_w, viewBox_h)`.
    """
    node_map = {n["id"]: n for n in nodes}

    # Shift body rightward if input rail exists
    if input_ports:
        shift_x = RAIL_PAD_X + ZONE_PAD_X + PORT_W + ZONE_PAD_X + RAIL_GUTTER - CANVAS_PAD_X
        shift_x = max(shift_x, RAIL_PAD_X + PORT_W + RAIL_GUTTER + 24.0)
        for n in nodes:
            n["x"] = round(n["x"] + shift_x, 1)
        for z in zones:
            z["x"] = round(z["x"] + shift_x, 1)

    body_y0 = min((z["y"] for z in zones), default=CANVAS_PAD_Y)
    body_y1 = max((z["y"] + z["h"] for z in zones), default=CANVAS_PAD_Y + 320.0)
    body_x1 = max((z["x"] + z["w"] for z in zones), default=CANVAS_PAD_X + 640.0)

    def place_rail(ports: list[dict[str, Any]], rx: float, z_id: str, z_label: str) -> None:
        if not ports:
            return
        # Target each port near the mean vertical center of its connected local nodes
        desired: list[tuple[float, int, dict[str, Any]]] = []
        for idx, p in enumerate(ports):
            ys = [
                node_map[ln]["y"] + node_map[ln]["h"] / 2.0
                for ln in p.get("localNodeIds") or []
                if ln in node_map
            ]
            target_y = (sum(ys) / len(ys) - PORT_H / 2.0) if ys else (body_y0 + ZONE_PAD_TOP + idx * (PORT_H + PORT_GAP_Y))
            desired.append((target_y, idx, p))
        desired.sort(key=lambda t: (t[0], t[1]))

        cur_y = max(CANVAS_PAD_Y + ZONE_PAD_TOP, body_y0 + ZONE_PAD_TOP)
        for target_y, _, p in desired:
            py = max(cur_y, target_y)
            p["x"] = round(rx, 1)
            p["y"] = round(py, 1)
            p["w"] = PORT_W
            p["h"] = PORT_H
            cur_y = py + PORT_H + PORT_GAP_Y

        zones.append(
            _make_zone(
                z_id,
                z_label,
                ports,
                tone="core" if "in" in z_id else "proof",
                min_w=PORT_W + 2 * ZONE_PAD_X,
            )
        )

    if input_ports:
        place_rail(input_ports, RAIL_PAD_X + ZONE_PAD_X, "zone-rail-input", "Input Rail (Premises)")
        for p in input_ports:
            locals_p = [ln for ln in (p.get("localNodeIds") or []) if ln in node_map]
            if locals_p:
                # Connect wire to primary local consumer (nearest vertically)
                primary = min(
                    locals_p,
                    key=lambda ln: abs((node_map[ln]["y"] + node_map[ln]["h"] / 2.0) - (p["y"] + p["h"] / 2.0)),
                )
                edges.append(
                    {
                        "id": f"e-{p['portId']}-to-{primary}",
                        "from": p["portId"],
                        "to": primary,
                        "label": "",
                        "kind": "port",
                        "isPortWire": True,
                    }
                )

    if output_ports:
        out_rx = body_x1 + RAIL_GUTTER + ZONE_PAD_X
        place_rail(output_ports, out_rx, "zone-rail-output", "Output Rail (Guarantees)")
        for p in output_ports:
            locals_p = [ln for ln in (p.get("localNodeIds") or []) if ln in node_map]
            if locals_p:
                primary = min(
                    locals_p,
                    key=lambda ln: abs((node_map[ln]["y"] + node_map[ln]["h"] / 2.0) - (p["y"] + p["h"] / 2.0)),
                )
                edges.append(
                    {
                        "id": f"e-{primary}-to-{p['portId']}",
                        "from": primary,
                        "to": p["portId"],
                        "label": "",
                        "kind": "port",
                        "isPortWire": True,
                    }
                )

    all_boxes = [
        (obj["x"], obj["y"], obj["w"], obj["h"])
        for obj in (nodes + input_ports + output_ports + zones)
    ]
    vw = math.ceil((max((b[0] + b[2] for b in all_boxes), default=960.0) + CANVAS_PAD_X) / 10.0) * 10.0
    vh = math.ceil((max((b[1] + b[3] for b in all_boxes), default=640.0) + CANVAS_PAD_Y) / 10.0) * 10.0
    return float(vw), float(vh)


# ---------------------------------------------------------------------------
# Orthogonal Obstacle-Aware Edge Router & Collision-Free Pill Placer
# ---------------------------------------------------------------------------

def _rounded_ortho_path(pts: list[tuple[float, float]], radius: float = 8.0) -> str:
    """Convert orthogonal waypoints into an SVG `<path d=...>` with crisp rounded corners."""
    if not pts:
        return ""
    # Deduplicate consecutive identical points and collinear intermediate points
    cleaned: list[tuple[float, float]] = [pts[0]]
    for p in pts[1:]:
        if abs(p[0] - cleaned[-1][0]) > 0.5 or abs(p[1] - cleaned[-1][1]) > 0.5:
            cleaned.append(p)
    if len(cleaned) >= 3:
        simp = [cleaned[0]]
        for i in range(1, len(cleaned) - 1):
            a, b, c = simp[-1], cleaned[i], cleaned[i + 1]
            same_x = abs(a[0] - b[0]) < 0.5 and abs(b[0] - c[0]) < 0.5
            same_y = abs(a[1] - b[1]) < 0.5 and abs(b[1] - c[1]) < 0.5
            if not (same_x or same_y):
                simp.append(b)
        simp.append(cleaned[-1])
        cleaned = simp

    if len(cleaned) == 1:
        return f"M {cleaned[0][0]:.1f} {cleaned[0][1]:.1f}"
    if len(cleaned) == 2:
        return f"M {cleaned[0][0]:.1f} {cleaned[0][1]:.1f} L {cleaned[1][0]:.1f} {cleaned[1][1]:.1f}"

    parts = [f"M {cleaned[0][0]:.1f} {cleaned[0][1]:.1f}"]
    for i in range(1, len(cleaned) - 1):
        p0, p1, p2 = cleaned[i - 1], cleaned[i], cleaned[i + 1]
        v1x, v1y = p1[0] - p0[0], p1[1] - p0[1]
        v2x, v2y = p2[0] - p1[0], p2[1] - p1[1]
        l1 = math.hypot(v1x, v1y)
        l2 = math.hypot(v2x, v2y)
        r = min(radius, l1 / 2.0, l2 / 2.0)
        if r < 1.0:
            parts.append(f"L {p1[0]:.1f} {p1[1]:.1f}")
            continue
        ax = p1[0] - (v1x / l1) * r
        ay = p1[1] - (v1y / l1) * r
        bx = p1[0] + (v2x / l2) * r
        by = p1[1] + (v2y / l2) * r
        parts.append(f"L {ax:.1f} {ay:.1f} Q {p1[0]:.1f} {p1[1]:.1f} {bx:.1f} {by:.1f}")
    parts.append(f"L {cleaned[-1][0]:.1f} {cleaned[-1][1]:.1f}")
    return " ".join(parts)


def _route_edges_and_place_pills(
    nodes: list[dict[str, Any]],
    input_ports: list[dict[str, Any]],
    output_ports: list[dict[str, Any]],
    zones: list[dict[str, Any]],
    edges: list[dict[str, Any]],
    vw: float,
    vh: float,
) -> tuple[float, float]:
    """
    Route all edges orthogonally with distributed face ports and place all edge label pills
    with mathematically guaranteed zero overlaps against nodes, ports, zone headers, and other pills.
    """
    box_of: dict[str, Box] = {}
    for obj in nodes + input_ports + output_ports:
        box_of[obj["id"]] = (float(obj["x"]), float(obj["y"]), float(obj["w"]), float(obj["h"]))

    # Filter out any edges whose endpoints aren't on this sheet (cross-sheet edges are already on rails)
    valid_edges: list[dict[str, Any]] = []
    for idx, e in enumerate(edges):
        e.setdefault("id", f"e-{idx}")
        e.setdefault("label", "")
        e.setdefault("kind", "solid")
        e.setdefault("isPortWire", False)
        if e.get("from") in box_of and e.get("to") in box_of and e["from"] != e["to"]:
            valid_edges.append(e)
    edges[:] = valid_edges

    # Determine primary face (left/right/top/bottom) for each edge endpoint
    def choose_faces(u_id: str, v_id: str, is_port: bool) -> tuple[str, str]:
        ux, uy, uw, uh = box_of[u_id]
        vx, vy, vw_b, vh_b = box_of[v_id]
        if is_port:
            if ux + uw <= vx + 1.0:
                return "right", "left"
            return "left", "right"
        if ux + uw + 8.0 <= vx:
            return "right", "left"
        if vx + vw_b + 8.0 <= ux:
            return "left", "right"
        if uy + uh + 8.0 <= vy:
            return "bottom", "top"
        if vy + vh_b + 8.0 <= uy:
            return "top", "bottom"
        # Fallback by center delta
        dx = (vx + vw_b / 2.0) - (ux + uw / 2.0)
        dy = (vy + vh_b / 2.0) - (uy + uh / 2.0)
        if abs(dx) >= abs(dy):
            return ("right", "left") if dx >= 0 else ("left", "right")
        return ("bottom", "top") if dy >= 0 else ("top", "bottom")

    # Group edges by (endpoint_id, face) so multiple wires fan out neatly across the face
    face_slots: dict[tuple[str, str], list[tuple[float, str, bool]]] = defaultdict(list)
    edge_faces: dict[str, tuple[str, str]] = {}
    for e in edges:
        uf, vf = choose_faces(e["from"], e["to"], bool(e.get("isPortWire")))
        edge_faces[e["id"]] = (uf, vf)
        ux, uy, uw, uh = box_of[e["from"]]
        vx, vy, vw_b, vh_b = box_of[e["to"]]
        u_key = (vy + vh_b / 2.0) if uf in ("left", "right") else (vx + vw_b / 2.0)
        v_key = (uy + uh / 2.0) if vf in ("left", "right") else (ux + uw / 2.0)
        face_slots[(e["from"], uf)].append((u_key, e["id"], True))
        face_slots[(e["to"], vf)].append((v_key, e["id"], False))

    anchor_pos: dict[tuple[str, bool], tuple[float, float]] = {}
    for (oid, face), entries in face_slots.items():
        entries.sort(key=lambda t: (t[0], t[1]))
        bx, by, bw, bh = box_of[oid]
        cnt = len(entries)
        for i, (_, eid, is_src) in enumerate(entries):
            frac = 0.5 if cnt == 1 else (0.24 + 0.52 * (i / (cnt - 1)))
            if face == "right":
                pt = (bx + bw, by + bh * frac)
            elif face == "left":
                pt = (bx, by + bh * frac)
            elif face == "bottom":
                pt = (bx + bw * frac, by + bh)
            else:
                pt = (bx + bw * frac, by)
            anchor_pos[(eid, is_src)] = (round(pt[0], 1), round(pt[1], 1))

    # Build obstacle-aware orthogonal polylines
    def path_hits_obstacles(pts: list[tuple[float, float]], skip_ids: set[str]) -> int:
        hits = 0
        for i in range(len(pts) - 1):
            for oid, obox in box_of.items():
                if oid in skip_ids:
                    continue
                if seg_intersects_box(pts[i], pts[i + 1], obox, pad=5.0):
                    hits += 1
        return hits

    for idx_e, e in enumerate(edges):
        eid = e["id"]
        p0 = anchor_pos[(eid, True)]
        p1 = anchor_pos[(eid, False)]
        uf, vf = edge_faces[eid]
        skip = {e["from"], e["to"]}
        # Subtle channel stagger so parallel edges never overlap collinearly
        stagger = ((idx_e % 5) - 2) * 7.0

        candidates: list[list[tuple[float, float]]] = []
        if uf in ("left", "right") and vf in ("left", "right"):
            mx = round((p0[0] + p1[0]) / 2.0 + stagger, 1)
            candidates.append([p0, (mx, p0[1]), (mx, p1[1]), p1])
            candidates.append([p0, ((p0[0] + p1[0]) / 2.0, p0[1]), ((p0[0] + p1[0]) / 2.0, p1[1]), p1])
            # Detour above or below intermediate obstacles if needed
            for dy_off in (-72.0, 72.0, -130.0, 130.0):
                y_mid = max(14.0, min(vh - 14.0, (p0[1] + p1[1]) / 2.0 + dy_off))
                s0 = p0[0] + (24.0 if uf == "right" else -24.0)
                s1 = p1[0] + (-24.0 if vf == "left" else 24.0)
                candidates.append([p0, (s0, p0[1]), (s0, y_mid), (s1, y_mid), (s1, p1[1]), p1])
        else:
            my = round((p0[1] + p1[1]) / 2.0 + stagger, 1)
            candidates.append([p0, (p0[0], my), (p1[0], my), p1])
            candidates.append([p0, (p0[0], (p0[1] + p1[1]) / 2.0), (p1[0], (p0[1] + p1[1]) / 2.0), p1])
            for dx_off in (-84.0, 84.0, -156.0, 156.0):
                x_mid = max(14.0, min(vw - 14.0, (p0[0] + p1[0]) / 2.0 + dx_off))
                s0 = p0[1] + (20.0 if uf == "bottom" else -20.0)
                s1 = p1[1] + (-20.0 if vf == "top" else 20.0)
                candidates.append([p0, (p0[0], s0), (x_mid, s0), (x_mid, s1), (p1[0], s1), p1])

        best_pts = min(
            candidates,
            key=lambda pts: (
                path_hits_obstacles(pts, skip),
                sum(math.hypot(pts[i + 1][0] - pts[i][0], pts[i + 1][1] - pts[i][1]) for i in range(len(pts) - 1)),
            ),
        )
        e["points"] = [[round(px, 1), round(py, 1)] for px, py in best_pts]
        e["path"] = _rounded_ortho_path(best_pts)

    # Static obstacle AABBs for pill collision checking
    static_boxes: list[Box] = list(box_of.values())
    for z in zones:
        zlw = min(float(z["w"]) - 16.0, len(str(z.get("label") or "")) * ZONE_CHAR_PX + 10.0)
        static_boxes.append((float(z["x"]) + 8.0, float(z["y"]) + 4.0, max(20.0, zlw), 18.0))

    placed_pills: list[Box] = []

    def pill_clear(lx: float, ly: float, pw: float, ph: float, cur_vw: float, cur_vh: float) -> bool:
        pbox: Box = (lx - pw / 2.0, ly - ph / 2.0, pw, ph)
        if pbox[0] < 6.0 or pbox[1] < 6.0 or pbox[0] + pw > cur_vw - 6.0 or pbox[1] + ph > cur_vh - 6.0:
            return False
        for sb in static_boxes:
            if boxes_overlap(pbox, sb, pad=3.0):
                return False
        for pb in placed_pills:
            if boxes_overlap(pbox, pb, pad=3.0):
                return False
        return True

    # Place pills shortest-edge-first so tight local arrows claim their exact midpoints
    def edge_len(e: dict[str, Any]) -> float:
        pts = e["points"]
        return sum(math.hypot(pts[i + 1][0] - pts[i][0], pts[i + 1][1] - pts[i][1]) for i in range(len(pts) - 1))

    for e in sorted(edges, key=lambda x: (edge_len(x), x["id"])):
        pw, ph = compute_pill_size(e.get("label", ""))
        e["pw"] = pw
        e["ph"] = ph
        if pw <= 0.0:
            pts = e["points"]
            mid = pts[len(pts) // 2]
            e["lx"] = round(mid[0], 1)
            e["ly"] = round(mid[1], 1)
            continue

        pts = e["points"]
        segs = sorted(
            [(pts[i], pts[i + 1], math.hypot(pts[i + 1][0] - pts[i][0], pts[i + 1][1] - pts[i][1])) for i in range(len(pts) - 1)],
            key=lambda s: -s[2],
        )

        # Build candidate (lx, ly) positions along segments + perpendicular offsets + expanding rings
        cands: list[tuple[float, float]] = []
        for a, b, slen in segs:
            if slen < 1.0:
                continue
            dx, dy = (b[0] - a[0]) / slen, (b[1] - a[1]) / slen
            nx, ny = -dy, dx
            for t in (0.5, 0.35, 0.65, 0.22, 0.78, 0.12, 0.88):
                bx = a[0] + (b[0] - a[0]) * t
                by = a[1] + (b[1] - a[1]) * t
                cands.append((bx, by))
                for off in (15.0, -15.0, 28.0, -28.0, 42.0, -42.0):
                    cands.append((bx + nx * off, by + ny * off))

        # Expanding ring search around primary midpoint
        p_a, p_b, _ = segs[0]
        mx, my = (p_a[0] + p_b[0]) / 2.0, (p_a[1] + p_b[1]) / 2.0
        for radius in (18.0, 32.0, 48.0, 68.0, 92.0, 120.0, 155.0):
            for deg in range(0, 360, 30):
                rad = math.radians(deg)
                cands.append((mx + radius * math.cos(rad), my + radius * math.sin(rad)))

        chosen: tuple[float, float] | None = None
        for cx, cy in cands:
            if pill_clear(cx, cy, pw, ph, vw, vh):
                chosen = (round(cx, 1), round(cy, 1))
                break

        # Guaranteed clear-gutter fallback: expand bottom margin slightly if ultra-dense
        if chosen is None:
            for gy in range(int(CANVAS_PAD_Y), int(vh - 16), 24):
                for gx in range(int(pw / 2.0 + 12), int(vw - pw / 2.0 - 12), 28):
                    if pill_clear(float(gx), float(gy), pw, ph, vw, vh):
                        chosen = (float(gx), float(gy))
                        break
                if chosen is not None:
                    break

        if chosen is None:
            vh += 34.0
            chosen = (round(max(pw / 2.0 + 16.0, min(vw - pw / 2.0 - 16.0, mx)), 1), round(vh - 18.0, 1))
            while not pill_clear(chosen[0], chosen[1], pw, ph, vw, vh):
                chosen = (round(chosen[0] + pw + 10.0, 1), chosen[1])
                if chosen[0] + pw / 2.0 + 10.0 > vw:
                    vh += 30.0
                    chosen = (round(pw / 2.0 + 16.0, 1), round(vh - 18.0, 1))

        e["lx"], e["ly"] = chosen
        placed_pills.append((chosen[0] - pw / 2.0, chosen[1] - ph / 2.0, pw, ph))

    return float(vw), float(vh)


# ---------------------------------------------------------------------------
# Public Entry Point: Compile All Sheets & Verify Zero Overlaps
# ---------------------------------------------------------------------------

def compile_higraph_sheets(
    sheet_specs: list[dict[str, Any]],
    lean_env: dict[str, Any],
    workdag_map: dict[str, dict[str, Any]] | None = None,
) -> list[dict[str, Any]]:
    """
    Compile all declarative sheet specifications + auto-generated `derived_env_cone`
    into zero-overlap positioned HiGraph sheets with boundary rails and orthogonal wires.
    """
    sheets: list[dict[str, Any]] = [dict(s) for s in sheet_specs]

    # Ensure the 100% compiler-derived `derived_env_cone` sheet is always present and live!
    has_derived = False
    for idx, sh in enumerate(sheets):
        if sh.get("template") == "derived_env_cone":
            sheets[idx] = build_derived_env_cone_sheet(
                lean_env,
                workdag_map=workdag_map,
                sheet_id=sh.get("id", "sheet-derived-env-cone"),
                domain_id=sh.get("domainId", "derived-cone"),
                num=str(sh.get("num") or "D"),
            )
            has_derived = True
            break
    if not has_derived:
        sheets.append(
            build_derived_env_cone_sheet(
                lean_env,
                workdag_map=workdag_map,
                sheet_id="sheet-derived-env-cone",
                domain_id="derived-cone",
                num=str(len(sheets) + 1),
            )
        )

    # Normalize level values (`0 | 1 | 2` + `levelLabel`)
    for idx, sh in enumerate(sheets):
        raw_lvl = sh.get("level", 0 if idx == 0 else 1)
        if isinstance(raw_lvl, str):
            raw_lvl = int(raw_lvl.lstrip("Ll") or "0")
        sh["level"] = int(raw_lvl)
        sh["levelLabel"] = f"L{sh['level']}"
        sh.setdefault("num", str(idx + 1))

    # Derive cross-sheet port rails using lean_env.json `usedConsts` + explicit portals
    rails_by_sheet = _derive_cross_sheet_ports(sheets, lean_env)

    # Run each sheet's geometric slot template, attach rails, and route edges + pills
    compiled: list[dict[str, Any]] = []
    for sh in sheets:
        tpl = str(sh.get("template") or "strata_grid").strip().lower()
        edges = [dict(e) for e in (sh.get("edges") or [])]

        if tpl == "adjoint_square":
            nodes, zones = _layout_adjoint_square(sh)
        elif tpl == "commuting_squares_2x2":
            nodes, zones = _layout_commuting_squares_2x2(sh)
        elif tpl == "cospan_pipeline":
            nodes, zones = _layout_cospan_pipeline(sh)
        elif tpl in ("strata_grid", "derived_env_cone"):
            nodes, zones = _layout_strata_grid(sh)
        else:
            raise ValueError(f"[{sh.get('id')}] Unknown geometric layout template: {tpl!r}")

        in_ports, out_ports = rails_by_sheet.get(sh["id"], ([], []))
        vw, vh = _attach_port_rails(nodes, zones, edges, in_ports, out_ports)
        vw, vh = _route_edges_and_place_pills(nodes, in_ports, out_ports, zones, edges, vw, vh)

        out_sh = dict(sh)
        out_sh["template"] = tpl
        out_sh["viewBox"] = [int(math.ceil(vw)), int(math.ceil(vh))]
        out_sh["zones"] = zones
        out_sh["nodes"] = nodes
        out_sh["edges"] = edges
        out_sh["inputPorts"] = in_ports
        out_sh["outputPorts"] = out_ports
        out_sh["portRails"] = {"left": in_ports, "right": out_ports}
        compiled.append(out_sh)

    verify_map_geometry(compiled)
    return compiled


def verify_map_geometry(sheets: list[dict[str, Any]]) -> dict[str, int]:
    """
    Mathematically prove `0` AABB overlaps between any pair of:
      - nodes, rail ports, edge label pills, and zone headers
    across ALL generated sheets, plus viewBox containment, character-budget fit,
    and edge endpoint integrity.
    """
    total_nodes = 0
    total_ports = 0
    total_edges = 0
    total_zones = 0

    for sh in sheets:
        sid = sh.get("id", "<unnamed>")
        vw, vh = float(sh["viewBox"][0]), float(sh["viewBox"][1])
        if vw <= 0 or vh <= 0:
            raise GeometryVerificationError(f"[{sid}] Non-positive viewBox: {sh['viewBox']}")

        node_boxes: list[tuple[str, Box]] = []
        port_boxes: list[tuple[str, Box]] = []
        endpoint_ids: set[str] = set()

        # 1. Nodes: bounds, text character budget, pairwise non-overlap
        for n in sh.get("nodes") or []:
            nid = str(n["id"])
            endpoint_ids.add(nid)
            box: Box = (float(n["x"]), float(n["y"]), float(n["w"]), float(n["h"]))
            if box[0] < 0 or box[1] < 0 or box[0] + box[2] > vw + 0.5 or box[1] + box[3] > vh + 0.5:
                raise GeometryVerificationError(f"[{sid}] Node {nid} out of viewBox {(vw, vh)}: {box}")

            max_title = int((box[2] - 18.0) / (TITLE_CHAR_PX - 0.3))
            max_sub = int((box[2] - 18.0) / (SUB_CHAR_PX - 0.3))
            if len(str(n.get("title") or "")) > max_title + 4:
                raise GeometryVerificationError(
                    f"[{sid}] Node {nid} title exceeds width w={box[2]}: {n.get('title')!r}"
                )
            for sk in ("sub1", "sub2"):
                sval = str(n.get(sk) or "")
                if sval and len(sval) > max_sub + 6:
                    raise GeometryVerificationError(
                        f"[{sid}] Node {nid} {sk} exceeds width w={box[2]}: {sval!r}"
                    )

            for prev_id, prev_box in node_boxes:
                if boxes_overlap(box, prev_box, pad=6.0):
                    raise GeometryVerificationError(
                        f"[{sid}] Node overlap between {nid} {box} and {prev_id} {prev_box}"
                    )
            node_boxes.append((nid, box))
        total_nodes += len(node_boxes)

        # 2. Boundary rail ports: bounds, pairwise non-overlap, non-overlap with nodes
        all_ports = list(sh.get("inputPorts") or []) + list(sh.get("outputPorts") or [])
        for p in all_ports:
            pid = str(p.get("portId") or p.get("id"))
            endpoint_ids.add(pid)
            pbox: Box = (float(p["x"]), float(p["y"]), float(p["w"]), float(p["h"]))
            if pbox[0] < 0 or pbox[1] < 0 or pbox[0] + pbox[2] > vw + 0.5 or pbox[1] + pbox[3] > vh + 0.5:
                raise GeometryVerificationError(f"[{sid}] Rail port {pid} out of viewBox {(vw, vh)}: {pbox}")
            for nid, nbox in node_boxes:
                if boxes_overlap(pbox, nbox, pad=6.0):
                    raise GeometryVerificationError(
                        f"[{sid}] Rail port {pid} {pbox} overlaps node {nid} {nbox}"
                    )
            for prev_pid, prev_pbox in port_boxes:
                if boxes_overlap(pbox, prev_pbox, pad=4.0):
                    raise GeometryVerificationError(
                        f"[{sid}] Rail port {pid} {pbox} overlaps rail port {prev_pid} {prev_pbox}"
                    )
            port_boxes.append((pid, pbox))
        total_ports += len(port_boxes)

        # 3. Zone headers
        zone_hdr_boxes: list[tuple[str, Box]] = []
        for z in sh.get("zones") or []:
            zbox: Box = (float(z["x"]), float(z["y"]), float(z["w"]), float(z["h"]))
            if zbox[0] < -0.5 or zbox[1] < -0.5 or zbox[0] + zbox[2] > vw + 0.5 or zbox[1] + zbox[3] > vh + 0.5:
                raise GeometryVerificationError(f"[{sid}] Zone {z.get('id')} out of viewBox {(vw, vh)}: {zbox}")
            lbl = str(z.get("label") or "")
            zlw = min(zbox[2] - 16.0, len(lbl) * ZONE_CHAR_PX + 8.0)
            hdr: Box = (zbox[0] + 8.0, zbox[1] + 4.0, max(16.0, zlw), 16.0)
            zone_hdr_boxes.append((lbl[:32], hdr))
        total_zones += len(zone_hdr_boxes)

        # 4. Edges & non-overlapping edge pills
        pill_boxes: list[tuple[str, Box]] = []
        for e in sh.get("edges") or []:
            eid = str(e["id"])
            if e.get("from") not in endpoint_ids or e.get("to") not in endpoint_ids:
                raise GeometryVerificationError(
                    f"[{sid}] Edge {eid} references unknown endpoint: {e.get('from')!r} -> {e.get('to')!r}"
                )
            lbl = str(e.get("label") or "").strip()
            if not lbl:
                continue
            pw = float(e.get("pw") or compute_pill_size(lbl)[0])
            ph = float(e.get("ph") or PILL_H)
            pbox: Box = (float(e["lx"]) - pw / 2.0, float(e["ly"]) - ph / 2.0, pw, ph)
            if pbox[0] < 0 or pbox[1] < 0 or pbox[0] + pw > vw + 0.5 or pbox[1] + ph > vh + 0.5:
                raise GeometryVerificationError(
                    f"[{sid}] Edge pill {eid} ({lbl!r}) out of viewBox {(vw, vh)}: {pbox}"
                )
            for nid, nbox in node_boxes:
                if boxes_overlap(pbox, nbox, pad=2.0):
                    raise GeometryVerificationError(
                        f"[{sid}] Edge pill {eid} ({lbl!r} @ {pbox}) overlaps node {nid} {nbox}"
                    )
            for pid, port_b in port_boxes:
                if boxes_overlap(pbox, port_b, pad=2.0):
                    raise GeometryVerificationError(
                        f"[{sid}] Edge pill {eid} ({lbl!r} @ {pbox}) overlaps rail port {pid} {port_b}"
                    )
            for zlbl, zhdr in zone_hdr_boxes:
                if boxes_overlap(pbox, zhdr, pad=2.0):
                    raise GeometryVerificationError(
                        f"[{sid}] Edge pill {eid} ({lbl!r} @ {pbox}) overlaps zone header {zlbl!r} {zhdr}"
                    )
            for prev_eid, prev_pbox in pill_boxes:
                if boxes_overlap(pbox, prev_pbox, pad=2.0):
                    raise GeometryVerificationError(
                        f"[{sid}] Edge pill {eid} ({lbl!r}) overlaps edge pill {prev_eid}"
                    )
            pill_boxes.append((eid, pbox))
        total_edges += len(sh.get("edges") or [])

    return {
        "sheetCount": len(sheets),
        "totalNodes": total_nodes,
        "totalPorts": total_ports,
        "totalEdges": total_edges,
        "totalZones": total_zones,
        "overlaps": 0,
    }
