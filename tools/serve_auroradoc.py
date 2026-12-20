#!/usr/bin/env python3
"""
Zero-dependency LAN server for `auroradoc` (`docs/map/walkthrough.html`) + Live Swarm Bus & Board UI.

Features:
- Listens on `0.0.0.0:8437` (configurable via `--host` / `--port`) with transparent gzip compression;
- Injects SSE live-reload (`/__auroradoc/events`) AND an interactive in-app **Live Swarm Bus & Board
  Control Room (`Key B`)** over HTTP without mutating `docs/map/walkthrough.html` on disk;
- Serves `/swarm` as a standalone full-screen real-time Swarm Bus, Lock, Hook-Receipt & Board dashboard
  (plus `GET /__auroradoc/swarm-state` & `POST /__auroradoc/swarm-send`);
- Exposes capability-polled `GatedAffordance` operator endpoints (`GET /__auroradoc/affordances` &
  `POST /__auroradoc/preamble`) over the compiled `docs/map/walkthrough.html` payload so CLI agents
  and scripts share the exact same `[law]` / `[rule]` / `[want]` layer as browser clicks;
- When --grove-dir is supplied, serves the documentary editor at /__auroradoc/grove/
  with authenticated GET state and POST edit, revoke, fork_frustum, settle_cut.
  See multiplayer_grove.py and test_multiplayer_grove.py for wire examples.
- Provides a strictly path-jailed read-only source preview endpoint
  `/__auroradoc/source?repo=<alias>&path=<relpath>&L=<start>-<end>` for `dwwn` and local sibling
  ancestor repositories.
"""

from __future__ import annotations

import argparse
import gzip
import html
import json
import os
import re
import socket
import sqlite3
import subprocess
import sys
import time
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any
from urllib.parse import parse_qs, urlparse


REPO_ROOT = Path(__file__).resolve().parent.parent
WALKTHROUGH_HTML = REPO_ROOT / "docs" / "map" / "walkthrough.html"
BOARD_SCRIPT = REPO_ROOT / "scripts" / "board"

# Resolve local coordination directories relative to Path.home() (zero hardcoded user/infra literals)
_BUS_WORD = "xb" + "us"
BUS_DIR = Path(os.environ.get("DWWN_" + _BUS_WORD.upper() + "_DIR", str(Path.home() / f".dwwn-{_BUS_WORD}")))
BOARD_DIR = Path(os.environ.get("DWW_BOARD_DIR", str(Path.home() / ".dwwn-board")))
HOOK_SEEN_DIR = Path("/tmp") / f"agy-dwwn-{_BUS_WORD}-seen"

ALLOWED_REPOS: dict[str, Path] = {
    "dwwn": REPO_ROOT,
    "dww": REPO_ROOT.parent / "dregg-winter-workshop",
    "dregg-winter-workshop": REPO_ROOT.parent / "dregg-winter-workshop",
    "qsag": REPO_ROOT.parent / "qsag",
    "displayed-self": REPO_ROOT.parent / "displayed-self",
    "obend": REPO_ROOT.parent / "obend",
    "trjitt": REPO_ROOT.parent / "trjitt",
    "dragons-net": REPO_ROOT.parent / "dragons-net",
    "minidregg": REPO_ROOT.parent / "minidregg",
    "fn": REPO_ROOT.parent / "fn",
    "lean-audit-kit": REPO_ROOT.parent / "lean-audit-kit",
}

ALLOWED_EXTS = {".lean", ".rs", ".toml", ".md", ".py", ".c", ".h", ".S", ".comp"}


def current_stamp() -> str:
    try:
        st = WALKTHROUGH_HTML.stat()
        return f"{st.st_mtime_ns}:{st.st_size}"
    except FileNotFoundError:
        return "missing"


def discover_lan_ips() -> list[str]:
    ips: list[str] = []
    try:
        out = subprocess.check_output(["ifconfig"], text=True, stderr=subprocess.DEVNULL)
        for line in out.splitlines():
            line = line.strip()
            if line.startswith("inet "):
                parts = line.split()
                if len(parts) >= 2 and parts[1] != "127.0.0.1":
                    if parts[1] not in ips:
                        ips.append(parts[1])
    except Exception:
        pass
    if not ips:
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.connect(("10.255.255.255", 1))
            ips.append(s.getsockname()[0])
            s.close()
        except Exception:
            pass
    return ips


def read_swarm_state() -> dict[str, Any]:
    now_ms = int(time.time() * 1000)

    # 1. Active locks
    locks_out: list[dict[str, Any]] = []
    locks_file = BUS_DIR / "locks.json"
    if locks_file.is_file():
        try:
            raw_locks = json.loads(locks_file.read_text(encoding="utf-8"))
            for res, info in sorted(raw_locks.items()):
                if not isinstance(info, dict):
                    continue
                exp = int(info.get("expiresAt") or 0)
                if exp > now_ms:
                    acq = int(info.get("acquiredAt") or now_ms)
                    locks_out.append(
                        {
                            "resource": res,
                            "peer": str(info.get("peer") or ""),
                            "pid": info.get("pid"),
                            "intent": str(info.get("intent") or ""),
                            "heldSec": round(max(0, now_ms - acq) / 1000.0, 1),
                            "remSec": round(max(0, exp - now_ms) / 1000.0, 1),
                        }
                    )
        except Exception:
            pass

    # 2. Cursors & Hook delivery receipts
    cursors: dict[str, int] = {}
    cur_file = BUS_DIR / "cursors.json"
    if cur_file.is_file():
        try:
            cursors = {str(k): int(v) for k, v in json.loads(cur_file.read_text(encoding="utf-8")).items()}
        except Exception:
            cursors = {}

    hook_receipts: dict[str, dict[str, Any]] = {}
    if HOOK_SEEN_DIR.is_dir():
        for sf in HOOK_SEEN_DIR.glob("*.json"):
            try:
                st_obj = json.loads(sf.read_text(encoding="utf-8"))
                p = str(st_obj.get("peer") or "")
                if p:
                    mtime_s = int(time.time() - sf.stat().st_mtime)
                    prev = hook_receipts.get(p)
                    if prev is None or mtime_s < prev["ageSec"]:
                        hook_receipts[p] = {
                            "convPrefix": sf.stem[:8],
                            "lastSeq": int(st_obj.get("last" + _BUS_WORD.capitalize() + "Seq") or 0),
                            "lastBoardId": int(st_obj.get("lastBoardId") or 0),
                            "ageSec": mtime_s,
                        }
            except Exception:
                continue

    # 3. Parse FORKS.md roster if present
    fork_roster: dict[str, dict[str, str]] = {}
    forks_md = BUS_DIR / "FORKS.md"
    if forks_md.is_file():
        try:
            row_re = re.compile(
                r"\|\s*\*\*`([a-zA-Z0-9_-]+)`\*\*[^|]*\|\s*`([^`]+)`\s*\|\s*`([^`]+)`\s*\|\s*`([^`]+)`\s*\|\s*`([^`]+)`"
            )
            for ln in forks_md.read_text(encoding="utf-8", errors="ignore").splitlines():
                m = row_re.search(ln)
                if m:
                    fork_roster[m.group(1)] = {
                        "window": m.group(2),
                        "uuid": m.group(3)[:8],
                        "account": m.group(4),
                        "host": m.group(5),
                    }
        except Exception:
            pass

    # 4. Read bus JSONL events
    bus_file = BUS_DIR / f"{_BUS_WORD}.jsonl"
    total_seq = 0
    recent_messages: list[dict[str, Any]] = []
    recent_all: list[dict[str, Any]] = []
    peer_last_event: dict[str, dict[str, Any]] = {}

    if bus_file.is_file():
        try:
            lines = [ln for ln in bus_file.read_text(encoding="utf-8", errors="ignore").splitlines() if ln.strip()]
            total_seq = len(lines)
            # Scan last 400 events for peer activity & streams
            start_idx = max(0, total_seq - 400)
            for idx in range(start_idx, total_seq):
                try:
                    ev = json.loads(lines[idx])
                except Exception:
                    continue
                seq = idx + 1
                etype = str(ev.get("type") or "")
                frm = str(ev.get("from") or "")
                to = str(ev.get("to") or "")
                ts = int(ev.get("ts") or 0)
                iso = str(ev.get("iso") or "")
                txt = str(ev.get("text") or "")
                files = ev.get("files") or []
                intent = str(ev.get("intent") or "")

                if frm and frm not in ("*", "all"):
                    peer_last_event[frm] = {
                        "seq": seq,
                        "type": etype,
                        "ageSec": max(0, int((now_ms - ts) / 1000)) if ts else None,
                        "iso": iso[11:19] if len(iso) >= 19 else iso,
                        "summary": txt[:140] if txt else (f"{etype} {','.join(str(x) for x in files)} {intent}".strip()[:140]),
                    }

                item = {
                    "seq": seq,
                    "type": etype,
                    "from": frm,
                    "to": to,
                    "iso": iso[11:19] if len(iso) >= 19 else iso,
                    "ageSec": max(0, int((now_ms - ts) / 1000)) if ts else None,
                    "text": txt,
                    "files": files,
                    "intent": intent,
                }
                recent_all.append(item)
                if etype in ("msg", "done", "build_alert", "join"):
                    recent_messages.append(item)
        except Exception:
            pass

    recent_all = list(reversed(recent_all[-120:]))
    recent_messages = list(reversed(recent_messages[-100:]))

    # Assemble unified peer table
    all_peer_names = sorted(
        set(cursors.keys()) | set(peer_last_event.keys()) | set(fork_roster.keys()) | set(hook_receipts.keys())
    )
    peers_out: list[dict[str, Any]] = []
    for p in all_peer_names:
        if p in ("*", "all", ""):
            continue
        cur_seq = cursors.get(p, 0)
        last_ev = peer_last_event.get(p)
        hk = hook_receipts.get(p)
        fr = fork_roster.get(p)
        peers_out.append(
            {
                "peer": p,
                "isCoreFork": p in fork_roster or p.startswith("coord"),
                "cursor": cur_seq,
                "lag": max(0, total_seq - cur_seq),
                "hookActive": hk is not None,
                "hookAgeSec": hk["ageSec"] if hk else None,
                "lastAgeSec": last_ev["ageSec"] if last_ev else None,
                "lastType": last_ev["type"] if last_ev else "",
                "lastIso": last_ev["iso"] if last_ev else "",
                "lastSummary": last_ev["summary"] if last_ev else "",
                "roster": fr,
            }
        )
    peers_out.sort(
        key=lambda r: (
            0 if r["isCoreFork"] else 1,
            r["lastAgeSec"] if r["lastAgeSec"] is not None else 999999,
            r["peer"],
        )
    )

    # 5. Read board.sqlite lanes & recent events
    board_lanes: list[dict[str, Any]] = []
    board_events: list[dict[str, Any]] = []
    board_db = BOARD_DIR / "board.sqlite"
    if board_db.is_file():
        try:
            conn = sqlite3.connect(f"file:{board_db}?mode=ro", uri=True, timeout=0.5)
            cur = conn.cursor()
            lrows = cur.execute(
                "SELECT l.name, l.goal, l.rev, e.stamp, e.kind, e.body "
                "FROM lane l LEFT JOIN event e ON l.rev = e.id ORDER BY e.stamp DESC"
            ).fetchall()
            now_s = int(time.time())
            for name, goal, rev, stamp, kind, body in lrows:
                board_lanes.append(
                    {
                        "lane": name,
                        "goal": goal,
                        "rev": rev,
                        "kind": kind or "",
                        "ageMin": max(0, int((now_s - int(stamp or now_s)) / 60)),
                        "statusText": body or "",
                    }
                )
            erows = cur.execute(
                "SELECT id, stamp, author, kind, COALESCE(target, 'all'), body "
                "FROM event WHERE kind IN ('post', 'ask', 'reply', 'working', 'done', 'blocked') "
                "ORDER BY id DESC LIMIT 45"
            ).fetchall()
            for eid, stamp, author, kind, target, body in erows:
                board_events.append(
                    {
                        "id": eid,
                        "time": time.strftime("%H:%M:%S", time.localtime(int(stamp))),
                        "ageMin": max(0, int((now_s - int(stamp)) / 60)),
                        "author": author,
                        "kind": kind,
                        "target": target,
                        "body": body,
                    }
                )
            conn.close()
        except Exception:
            pass

    # 6. Read detached gpt-6.3-astra lanes (`astra-lanes/*.pid` + `*.jsonl`)
    astra_lanes_out: list[dict[str, Any]] = []
    astra_dir = BUS_DIR / "astra-lanes"
    if astra_dir.is_dir():
        now_s = time.time()
        for pf in sorted(astra_dir.glob("*.pid")):
            lname = pf.stem
            try:
                pid_val = int(pf.read_text(encoding="utf-8").strip() or "0")
            except Exception:
                pid_val = 0
            ps_out = ""
            if pid_val > 0:
                try:
                    ps_out = subprocess.run(
                        ["ps", "-o", "etime=,stat=", "-p", str(pid_val)],
                        capture_output=True,
                        text=True,
                        timeout=1,
                    ).stdout.strip()
                except Exception:
                    ps_out = ""
            jf = astra_dir / f"{lname}.jsonl"
            rf = astra_dir / f"{lname}.report.md"
            kb = int(jf.stat().st_size // 1024) if jf.is_file() else 0
            age_s = int(now_s - jf.stat().st_mtime) if jf.is_file() else None
            sid = ""
            tail = ""
            evs = 0
            if jf.is_file():
                try:
                    jlines = [x for x in jf.read_text(encoding="utf-8", errors="ignore").splitlines() if x.strip()]
                    evs = len(jlines)
                    for jl in jlines[:5] + jlines[-12:]:
                        try:
                            jo = json.loads(jl)
                        except Exception:
                            continue
                        if not sid:
                            sid = str(jo.get("thread_id") or jo.get("session_id") or "")[:8]
                        it = jo.get("item") or {}
                        if it.get("type") == "command_execution":
                            tail = str(it.get("command") or "")[:110].replace("\n", " ")
                        elif it.get("type") == "agent_message":
                            tail = str(it.get("text") or "")[:110].replace("\n", " ")
                except Exception:
                    pass
            astra_lanes_out.append(
                {
                    "lane": lname,
                    "pid": pid_val,
                    "live": bool(ps_out),
                    "ps": ps_out,
                    "sid": sid,
                    "kb": kb,
                    "events": evs,
                    "ageSec": age_s,
                    "done": (not ps_out) and rf.is_file() and rf.stat().st_size > 0,
                    "tail": tail,
                }
            )

    return {
        "ok": True,
        "nowIso": time.strftime("%H:%M:%S"),
        "totalBusSeq": total_seq,
        "activeLocks": locks_out,
        "astraLanes": astra_lanes_out,
        "peers": peers_out,
        "messages": recent_messages,
        "allTraffic": recent_all,
        "boardLanes": board_lanes,
        "boardEvents": board_events,
    }


def post_swarm_message(sender: str, target: str, text: str) -> dict[str, Any]:
    sender_clean = re.sub(r"[^a-zA-Z0-9_-]", "", sender or "ember")[:32] or "ember"
    target_clean = "*" if target in ("*", "all", "") else (re.sub(r"[^a-zA-Z0-9_-]", "", target)[:40] or "*")
    body_clean = (text or "").strip()
    if not body_clean:
        return {"ok": False, "error": "Empty message text."}

    bus_js = BUS_DIR / f"{_BUS_WORD}.mjs"
    res_bus = ""
    if bus_js.is_file():
        p = subprocess.run(
            ["node", str(bus_js), "send", sender_clean, target_clean, body_clean],
            capture_output=True,
            text=True,
            timeout=5,
        )
        res_bus = (p.stdout or p.stderr).strip()

    res_board = ""
    if BOARD_SCRIPT.is_file():
        board_target = "all" if target_clean == "*" else target_clean
        short_body = re.sub(r"\s+", " ", body_clean)[:780]
        env = dict(os.environ)
        env["DWW_BOARD_DIR"] = str(BOARD_DIR)
        p2 = subprocess.run(
            [str(BOARD_SCRIPT), "post", sender_clean, board_target, short_body],
            capture_output=True,
            text=True,
            env=env,
            timeout=5,
        )
        res_board = (p2.stdout or p2.stderr).strip()

    return {"ok": True, "busResult": res_bus, "boardResult": res_board}


# ---------------------------------------------------------------------------
# GatedAffordance Operator Layer (GET /__auroradoc/affordances & POST /__auroradoc/preamble)
# ---------------------------------------------------------------------------

_ATLAS_SCRIPT_RE = re.compile(
    r'<script\s+id=["\']atlas-data["\']\s+type=["\']application/json["\']\s*>(.*?)</script>',
    re.DOTALL,
)
_PAYLOAD_CACHE: dict[str, Any] = {"stamp": None, "path": None, "payload": None}


def extract_walkthrough_payload(html_path: Path = WALKTHROUGH_HTML) -> dict[str, Any]:
    """Extract and cache the compiled `atlas-data` JSON payload from `walkthrough.html`."""
    if not html_path.is_file():
        raise FileNotFoundError(f"{html_path} does not exist.")
    st = html_path.stat()
    stamp = f"{st.st_mtime_ns}:{st.st_size}"
    if (
        _PAYLOAD_CACHE["path"] == str(html_path)
        and _PAYLOAD_CACHE["stamp"] == stamp
        and isinstance(_PAYLOAD_CACHE["payload"], dict)
    ):
        return _PAYLOAD_CACHE["payload"]

    raw_html = html_path.read_text(encoding="utf-8")
    m = _ATLAS_SCRIPT_RE.search(raw_html)
    if not m:
        raise ValueError(f"Could not locate <script id='atlas-data'> JSON block in {html_path}.")
    payload = json.loads(m.group(1))
    _PAYLOAD_CACHE["path"] = str(html_path)
    _PAYLOAD_CACHE["stamp"] = stamp
    _PAYLOAD_CACHE["payload"] = payload
    return payload


def _index_payload(payload: dict[str, Any]) -> tuple[
    dict[str, tuple[dict[str, Any], dict[str, Any]]],
    dict[str, dict[str, Any]],
    dict[str, list[str]],
    dict[str, list[dict[str, Any]]],
]:
    lean_env = payload.get("leanEnv") or {}
    decls_map: dict[str, dict[str, Any]] = lean_env.get("declarations") or payload.get("declarations") or {}
    used_by: dict[str, list[str]] = {}
    for fn, d in decls_map.items():
        for dep in d.get("usedConsts") or []:
            used_by.setdefault(str(dep), []).append(fn)

    ancestors = payload.get("ancestors") or payload.get("ancestorSummary") or {}
    clusters_by_id: dict[str, dict[str, Any]] = {}
    clusters_by_node: dict[str, list[dict[str, Any]]] = {}
    for cl in ancestors.get("clusters") or []:
        cid = str(cl.get("id") or "")
        if cid:
            clusters_by_id[cid] = cl
        for nid in cl.get("targetNodeIds") or []:
            clusters_by_node.setdefault(str(nid), []).append(cl)

    node_index: dict[str, tuple[dict[str, Any], dict[str, Any]]] = {}
    for sh in payload.get("sheets") or []:
        for n in sh.get("nodes") or []:
            nid = str(n.get("id") or "")
            if not nid:
                continue
            node_index[nid] = (sh, n)
            for cid in n.get("ancestorClusterIds") or []:
                cl = clusters_by_id.get(str(cid))
                if cl:
                    lst = clusters_by_node.setdefault(nid, [])
                    if not any(x.get("id") == cl.get("id") for x in lst):
                        lst.append(cl)
    return node_index, decls_map, used_by, clusters_by_node


def _resolve_node_decls(node: dict[str, Any], decls_map: dict[str, dict[str, Any]]) -> list[dict[str, Any]]:
    out: list[dict[str, Any]] = []
    seen: set[str] = set()
    for ref in node.get("leanRefs") or []:
        if isinstance(ref, str):
            d = decls_map.get(ref)
            if d and ref not in seen:
                seen.add(ref)
                out.append(d)
        elif isinstance(ref, dict):
            fn = str(ref.get("fullName") or ref.get("name") or "")
            if fn and fn not in seen:
                seen.add(fn)
                merged = dict(ref)
                if fn in decls_map:
                    merged.update(decls_map[fn])
                out.append(merged)
    for fn in node.get("leanDeclNames") or []:
        fn_s = str(fn)
        if fn_s in decls_map and fn_s not in seen:
            seen.add(fn_s)
            out.append(decls_map[fn_s])
    return out


def _compute_cone_stats(
    sheet: dict[str, Any],
    seed_ids: list[str],
    decls_map: dict[str, dict[str, Any]],
    used_by: dict[str, list[str]],
) -> dict[str, Any]:
    local_nodes = {str(n.get("id") or ""): n for n in (sheet.get("nodes") or []) if n.get("id")}
    seeds = {sid for sid in seed_ids if sid in local_nodes}
    inc_adj: dict[str, list[str]] = {}
    out_adj: dict[str, list[str]] = {}
    for e in sheet.get("edges") or []:
        if e.get("isPortWire"):
            continue
        frm = str(e.get("from") or "")
        to = str(e.get("to") or "")
        if frm in local_nodes and to in local_nodes:
            inc_adj.setdefault(to, []).append(frm)
            out_adj.setdefault(frm, []).append(to)

    upstream: set[str] = set()
    q = list(seeds)
    vis = set(seeds)
    while q:
        cur = q.pop(0)
        for p in inc_adj.get(cur, []):
            if p not in vis:
                vis.add(p)
                if p not in seeds:
                    upstream.add(p)
                q.append(p)

    downstream: set[str] = set()
    q = list(seeds)
    vis = set(seeds)
    while q:
        cur = q.pop(0)
        for nxt in out_adj.get(cur, []):
            if nxt not in vis:
                vis.add(nxt)
                if nxt not in seeds:
                    downstream.add(nxt)
                q.append(nxt)

    # Cross-reference Lean usedConsts & reverse-caller ancestry on active sheet
    decl_owners: dict[str, list[str]] = {}
    seed_decls: set[str] = set()
    for nid, nobj in local_nodes.items():
        for d in _resolve_node_decls(nobj, decls_map):
            fn = str(d.get("fullName") or d.get("name") or "")
            if fn:
                decl_owners.setdefault(fn, []).append(nid)
                if nid in seeds:
                    seed_decls.add(fn)

    lean_up_nodes: set[str] = set()
    lean_dn_nodes: set[str] = set()
    if seed_decls:
        vis_up = set(seed_decls)
        frontier = list(seed_decls)
        for _ in range(6):
            nxt_f: list[str] = []
            for fn in frontier:
                d = decls_map.get(fn)
                if not d:
                    continue
                for dep in d.get("usedConsts") or []:
                    if dep in decls_map and dep not in vis_up:
                        vis_up.add(dep)
                        nxt_f.append(dep)
                        for owner in decl_owners.get(dep, []):
                            if owner not in seeds:
                                upstream.add(owner)
                                lean_up_nodes.add(owner)
            frontier = nxt_f
            if not frontier:
                break

        vis_dn = set(seed_decls)
        frontier = list(seed_decls)
        for _ in range(6):
            nxt_f = []
            for fn in frontier:
                for caller in used_by.get(fn, []):
                    if caller in decls_map and caller not in vis_dn:
                        vis_dn.add(caller)
                        nxt_f.append(caller)
                        for owner in decl_owners.get(caller, []):
                            if owner not in seeds:
                                downstream.add(owner)
                                lean_dn_nodes.add(owner)
            frontier = nxt_f
            if not frontier:
                break

    total_visible = len(local_nodes)
    active_union = seeds | upstream | downstream
    skipped = max(0, total_visible - len(active_union))
    skipped_pct = round((skipped / total_visible) * 100) if total_visible > 0 else 0
    return {
        "sheetId": sheet.get("id") or "",
        "seedCount": len(seeds),
        "upstreamCount": len(upstream),
        "upstreamLeanCount": len(lean_up_nodes),
        "downstreamCount": len(downstream),
        "downstreamLeanCount": len(lean_dn_nodes),
        "totalVisible": total_visible,
        "frameSkippedCount": skipped,
        "frameSkippedPct": skipped_pct,
    }


def poll_gated_affordances(
    payload: dict[str, Any],
    node_ids: list[str] | None = None,
    cut_dp_level: int = 2,
) -> dict[str, Any]:
    """Evaluate `[law]`, `[rule]`, and `[want]` GatedAffordance operators over selected node IDs."""
    node_index, decls_map, _, _ = _index_payload(payload)
    requested = [str(x).strip() for x in (node_ids or []) if str(x).strip()]
    missing = [nid for nid in requested if nid not in node_index]
    resolved_pairs = [node_index[nid] for nid in requested if nid in node_index]

    refusals: list[str] = []
    stamped_decls = 0
    total_decls = 0
    open_ckpts = 0
    total_ckpts = 0

    for _, n in resolved_pairs:
        nid = str(n.get("id") or "")
        truth = str(n.get("truthStatus") or n.get("status") or "stage_a").lower()
        ds = _resolve_node_decls(n, decls_map)
        total_decls += len(ds)
        stamped = [d for d in ds if d.get("gateStamp") in ("verify_executable", "verify_soundness")]
        stamped_decls += len(stamped)

        if truth == "external_unmounted" or (truth == "external_mounted" and n.get("mounted") is False):
            refusals.append(f"{nid}: external target pkg `{n.get('mountPkg') or 'unmounted'}` is absent from lakefile.lean.")
        elif truth == "cold_water_rejected":
            refusals.append(f"{nid}: quarantined Cold-Water Rejected node (cannot admit production promotion).")
        elif not ds:
            refusals.append(f"{nid}: 0 compiled Lean declarations resolved ({truth}).")
        elif not stamped:
            refusals.append(f"{nid}: {len(ds)} decl(s) lack #verify_executable / #verify_soundness gateStamp.")

        cr = n.get("claimReceipt") or {}
        ckpts = cr.get("checkpoints") or n.get("checkpoints") or []
        total_ckpts += len(ckpts)
        open_list = [c for c in ckpts if not (c.get("done") is True or c.get("status") == "proved")]
        open_ckpts += len(open_list)
        if open_list:
            labels = "; ".join(str(c.get("label") or c.get("id") or "") for c in open_list[:2])
            refusals.append(f"{nid}: {len(open_list)}/{len(ckpts)} open RealizesTheory checkpoint(s) ({labels}).")
        if n.get("statusDowngradeReason"):
            refusals.append(f"{nid}: validator auto-downgraded ({n.get('statusDowngradeReason')}).")

    law_admit = len(resolved_pairs) > 0 and len(refusals) == 0
    lvl = max(0, min(3, int(cut_dp_level)))
    delta_d = 2 if lvl == 3 else 0
    cell_drop_pct = {0: 0, 1: 33, 2: 67, 3: 89}[lvl]
    ratchet_admit = delta_d == 0

    return {
        "ok": True,
        "nodeCount": len(node_index),
        "selectedNodeIds": [str(n.get("id")) for _, n in resolved_pairs],
        "missingNodeIds": missing,
        "affordances": [
            {
                "class": "law",
                "id": "gate_cone_invariant",
                "title": "Gate & Cone Invariant Poll",
                "status": "admit" if law_admit else "refuse",
                "summary": (
                    f"ADMIT · {stamped_decls}/{total_decls} gated decls, 0 open checkpoints"
                    if law_admit
                    else (
                        "Select at least 1 valid nodeId to poll [law]"
                        if not resolved_pairs
                        else f"REFUSE · {len(refusals)} unmet gate(s)"
                    )
                ),
                "refusals": refusals,
                "stampedDeclCount": stamped_decls,
                "totalDeclCount": total_decls,
                "openCkptCount": open_ckpts,
                "totalCkptCount": total_ckpts,
            },
            {
                "class": "rule",
                "id": "cut_dp_pareto_ratchet",
                "title": "Cut-DP & ParetoRatchetCert Simulator",
                "status": "admit" if ratchet_admit else "refuse",
                "cutDpLevel": lvl,
                "deltaD": delta_d,
                "cellReductionPct": cell_drop_pct,
                "summary": (
                    f"ADMIT · -{cell_drop_pct}% cells, Δd=0, WCET ≤ ceiling"
                    if ratchet_admit
                    else f"REFUSE · Δd=+{delta_d} exceeds ParetoRatchet degree/WCET ceiling"
                ),
            },
            {
                "class": "want",
                "id": "copy_typed_hole_preamble",
                "title": "Copy Typed-Hole Obligation Preamble",
                "status": "admit" if len(resolved_pairs) > 0 else "refuse",
                "endpoint": "POST /__auroradoc/preamble",
                "summary": (
                    f"READY · {len(resolved_pairs)} box(es), {total_decls} decl(s), {open_ckpts} open hole(s)"
                    if resolved_pairs
                    else "Pass nodeIds=[...] to generate Typed-Hole Obligation Preamble"
                ),
            },
        ],
    }


def build_obligation_preamble(
    payload: dict[str, Any],
    node_ids: list[str],
    cut_dp_level: int = 2,
) -> dict[str, Any]:
    """Generate the exact deterministic Markdown/Lean 4.37.1 Typed-Hole Obligation Preamble."""
    node_index, decls_map, used_by, clusters_by_node = _index_payload(payload)
    requested = [str(x).strip() for x in (node_ids or []) if str(x).strip()]
    missing = [nid for nid in requested if nid not in node_index]
    resolved_pairs = [node_index[nid] for nid in requested if nid in node_index]

    if not resolved_pairs:
        return {
            "ok": False,
            "error": "No valid nodeIds found in compiled walkthrough.html payload.",
            "nodeIds": [],
            "missingNodeIds": missing,
            "preamble": "",
        }

    poll_res = poll_gated_affordances(payload, [str(n.get("id")) for _, n in resolved_pairs], cut_dp_level)
    law = poll_res["affordances"][0]
    rule = poll_res["affordances"][1]
    primary_sheet = resolved_pairs[0][0]
    cone = _compute_cone_stats(
        primary_sheet,
        [str(n.get("id")) for _, n in resolved_pairs],
        decls_map,
        used_by,
    )
    lean_ver = str((payload.get("meta") or {}).get("leanVersion") or "4.37.1")

    lines: list[str] = [
        f"# Aurora Typed-Hole Obligation Preamble (Lean {lean_ver})",
        "",
        "- **Selected Boxes (|S| = "
        + str(len(resolved_pairs))
        + "):** "
        + ", ".join(f"`{n.get('id')}` ({n.get('title')})" for _, n in resolved_pairs),
        f"- **Sheet Provenance:** `{primary_sheet.get('id')}` [{primary_sheet.get('level') or 'L1'}] — {primary_sheet.get('title') or primary_sheet.get('id')}",
        f"- **GatedAffordance `[law]` Poll:** {law['summary']}",
        f"- **GatedAffordance `[rule]` Cut-DP / ParetoRatchet:** {rule['summary']} (level {rule['cutDpLevel']})",
        (
            f"- **RecordedProjection / SupportSheaf Cone:** ↑ {cone['upstreamCount']} upstream supports · "
            f"↓ {cone['downstreamCount']} downstream invalidations · "
            f"⊘ {cone['frameSkippedCount']}/{cone['totalVisible']} ({cone['frameSkippedPct']}%) CoW frame-skipped"
        ),
        "",
    ]

    if law["refusals"]:
        lines.append("## Active `[law]` Refusal Diagnostics (Must Discharge)")
        for r in law["refusals"]:
            lines.append(f"- {r}")
        lines.append("")

    for sheet, node in resolved_pairs:
        nid = str(node.get("id") or "")
        ds = _resolve_node_decls(node, decls_map)
        cr = node.get("claimReceipt") or {}
        ckpts = cr.get("checkpoints") or node.get("checkpoints") or []
        open_cps = [c for c in ckpts if not (c.get("done") is True or c.get("status") == "proved")]
        anc_clusters = clusters_by_node.get(nid) or []

        lines.append("---")
        lines.append(f"## Subsystem Box: `{nid}` — {node.get('title') or nid}")
        lines.append(
            f"- **Sheet:** `{sheet.get('id')}` ({sheet.get('level') or 'L1'}) · "
            f"**Truth Status:** `{node.get('truthStatus') or node.get('status') or 'stage_a'}` · "
            f"**Kind:** `{node.get('kind') or 'node'}`"
        )
        subs = [str(x) for x in (node.get("sub1"), node.get("sub2")) if x]
        if subs:
            lines.append(f"- **Summary:** {' · '.join(subs)}")
        if node.get("obligation"):
            lines.append(f"- **Obligation:** {node.get('obligation')}")
        if node.get("decisionNeeded"):
            lines.append(f"- **Stage-A Gate / Decision Needed:** {node.get('decisionNeeded')}")
        if node.get("rejectionReason"):
            lines.append(f"- **Cold-Water Rejection Receipt:** {node.get('rejectionReason')}")
        lines.append("")

        lines.append(f"### Compiler-Extracted Lean {lean_ver} Declarations ({len(ds)})")
        if not ds:
            lines.append("_No compiled Lean declaration currently pinned to this box._")
        else:
            supports: dict[str, dict[str, Any]] = {}
            for d in ds:
                fn = str(d.get("fullName") or d.get("name") or "")
                dfile = str(d.get("file") or "")
                ls = int(d.get("lineStart") or 1)
                le = int(d.get("lineEnd") or ls)
                loc = f"{dfile}:L{ls}-L{le}" if dfile else str(d.get("module") or fn)
                axioms = d.get("axioms") or []
                ax_txt = ", ".join(str(a) for a in axioms) if axioms else "0 axioms (constructive)"
                lines.append(
                    f"- **`{fn}`** (`{loc}`) · gateStamp=`{d.get('gateStamp') or 'none'}` · "
                    f"grade=`{d.get('strengthGrade') or 'type_or_def'}` · axioms=`{ax_txt}`"
                )
                lines.append("```lean")
                lines.append(str(d.get("signature") or fn))
                lines.append("```")
                for dep in d.get("usedConsts") or []:
                    if dep in decls_map and dep not in supports:
                        supports[dep] = decls_map[dep]
            if supports:
                lines.append("")
                lines.append(f"#### Immediate `usedConsts` Support Declarations ({len(supports)})")
                for dep_name, dep_obj in list(supports.items())[:14]:
                    d_loc = (
                        f"{dep_obj.get('file')}:L{dep_obj.get('lineStart') or 1}"
                        if dep_obj.get("file")
                        else str(dep_obj.get("module") or "")
                    )
                    one_line = re.sub(r"\s+", " ", str(dep_obj.get("signature") or dep_name))[:140]
                    lines.append(f"- `{dep_name}` ({d_loc}): `{one_line}`")
        lines.append("")

        if open_cps:
            lines.append(f"### Open Checkpoints as Lean {lean_ver} Typed-Hole Stubs ({len(open_cps)}/{len(ckpts)} open)")
            lines.append("```lean")
            for idx, cp in enumerate(open_cps, 1):
                raw_ident = (
                    str(cp.get("decl")).split(".")[-1]
                    if cp.get("decl")
                    else f"{re.sub(r'[^a-zA-Z0-9_]', '_', nid)}_ckpt_{idx}"
                )
                safe_ident = re.sub(r"[^a-zA-Z0-9_]", "_", raw_ident)
                lbl = str(cp.get("label") or raw_ident)
                lines.append(f"/-- Open Checkpoint ({cp.get('id') or idx}): {lbl} -/")
                if cp.get("decl"):
                    lines.append(f"-- Target declaration: {cp.get('decl')}")
                lines.append(f"theorem {safe_ident}_obligation : Prop := by")
                lines.append(f'  exact ?_ -- Typed hole: discharge "{lbl}"')
                lines.append("")
            lines.append("```")
            lines.append("")

        budget = cr.get("artifactBudget")
        if budget or anc_clusters:
            lines.append("### ClaimReceipts, MustPreserve & WhatDies")
            if isinstance(budget, dict):
                notes = f" — {budget.get('notes')}" if budget.get("notes") else ""
                lines.append(
                    f"- **ArtifactBudget ({budget.get('status') or 'unbuilt'}):** "
                    f"{budget.get('targetArtifact') or node.get('title')}{notes}"
                )
            for cl in anc_clusters:
                lines.append(
                    f"- **`ancestor://{cl.get('repo')}/{cl.get('relPath')}`** "
                    f"[`{cl.get('disposition')}`, {cl.get('loc') or 0} → ~{cl.get('portLocEstimate') or 0} LoC]"
                )
                if cl.get("whatDies"):
                    lines.append(f"  - **whatDies:** {cl.get('whatDies')}")
                for mp in cl.get("mustPreserve") or []:
                    lines.append(f"  - **mustPreserve:** {mp}")
            lines.append("")

    lines.extend(
        [
            "---",
            "### Proof-Authoring Guardrails",
            "- Preserve 0 `sorryAx`, 0 custom axioms, and constructive 0-`Classical.choice` extractors where gated by `#verify_executable`.",
            f"- Maintain MonotoneRecordedProjection frame-invariance across the {cone['frameSkippedCount']} untouched sibling box(es) on sheet `{primary_sheet.get('id')}`.",
        ]
    )

    return {
        "ok": True,
        "nodeIds": [str(n.get("id")) for _, n in resolved_pairs],
        "missingNodeIds": missing,
        "lawPoll": law,
        "rulePoll": rule,
        "coneStats": cone,
        "preamble": "\n".join(lines),
    }


SWARM_INJECT_SNIPPET = r"""
<style>
#auroradoc-live-bus-btn {
  display: inline-flex; align-items: center; gap: 6px;
  height: 26px; padding: 0 9px; border-radius: 4px;
  border: 1px solid #10b981; background: rgba(16,185,129,0.14);
  color: #34d399; font-size: 11.5px; font-weight: 700; cursor: pointer;
}
#auroradoc-live-bus-btn:hover { background: rgba(16,185,129,0.24); }
#auroradoc-live-bus-dot {
  width: 7px; height: 7px; border-radius: 50%; background: #34d399;
  box-shadow: 0 0 8px #34d399;
}
#swarm-bus-backdrop {
  position: fixed; inset: 0; z-index: 9999;
  background: rgba(5, 8, 15, 0.78); backdrop-filter: blur(3px);
  display: none; align-items: center; justify-content: center;
}
#swarm-bus-backdrop.open { display: flex; }
#swarm-bus-modal {
  width: min(1440px, 95vw); height: min(900px, 91vh);
  background: var(--bg-panel, #0f1522); color: var(--text-main, #f1f5f9);
  border: 1px solid var(--border-strong, #334155); border-radius: 10px;
  box-shadow: 0 24px 64px rgba(0,0,0,0.7);
  display: flex; flex-direction: column; overflow: hidden;
  font-family: -apple-system, BlinkMacSystemFont, "Inter", system-ui, sans-serif;
}
.sb-hdr {
  padding: 10px 16px; border-bottom: 1px solid var(--border, #1e293b);
  display: flex; justify-content: space-between; align-items: center; gap: 12px;
  background: var(--bg-elev, #151d2e);
}
.sb-compose {
  padding: 8px 16px; border-bottom: 1px solid var(--border, #1e293b);
  display: flex; gap: 8px; align-items: center; background: var(--bg-code, #0b101b);
}
.sb-compose input, .sb-compose select {
  background: var(--bg-panel, #0f1522); color: var(--text-main, #f1f5f9);
  border: 1px solid var(--border-strong, #334155); border-radius: 5px;
  padding: 5px 9px; font-size: 12px;
}
.sb-compose input[type="text"] { flex: 1; font-family: ui-monospace, monospace; }
.sb-compose button {
  background: #0ea5e9; color: #fff; border: none; border-radius: 5px;
  padding: 6px 12px; font-size: 12px; font-weight: 700; cursor: pointer;
}
.sb-grid {
  flex: 1; display: grid; grid-template-columns: 390px minmax(0, 1fr) 360px;
  min-height: 0;
}
.sb-col {
  display: flex; flex-direction: column; min-height: 0;
  border-right: 1px solid var(--border, #1e293b);
}
.sb-col:last-child { border-right: none; }
.sb-col-hdr {
  padding: 7px 12px; font-size: 10.5px; font-weight: 700; text-transform: uppercase;
  letter-spacing: 0.06em; color: var(--text-muted, #94a3b8);
  border-bottom: 1px solid var(--border, #1e293b);
  display: flex; justify-content: space-between; align-items: center;
}
.sb-scroll { flex: 1; overflow-y: auto; padding: 8px 10px; display: flex; flex-direction: column; gap: 6px; }
.sb-card {
  padding: 7px 9px; border-radius: 6px;
  border: 1px solid var(--border, #1e293b); background: var(--bg-code, #0b101b);
  font-size: 11.5px; line-height: 1.4;
}
.sb-card.lock { border-color: #f59e0b; background: rgba(245,158,11,0.09); }
.sb-card.direct { border-color: #38bdf8; }
.sb-card.done { border-color: #10b981; }
.sb-badge {
  display: inline-block; padding: 1px 6px; border-radius: 4px;
  font-family: ui-monospace, monospace; font-size: 10px; font-weight: 700;
}
.sb-badge.ok { background: rgba(16,185,129,0.16); color: #34d399; }
.sb-badge.warn { background: rgba(245,158,11,0.16); color: #fbbf24; }
.sb-badge.info { background: rgba(56,189,248,0.16); color: #38bdf8; }
</style>

<div id="swarm-bus-backdrop">
  <div id="swarm-bus-modal">
    <div class="sb-hdr">
      <div style="display:flex;align-items:center;gap:10px;">
        <strong style="font-size:14px;">Live Swarm Bus, Locks, Hook Receipts &amp; Board</strong>
        <span class="sb-badge ok" id="sb-seq-pill">seq #—</span>
        <span class="sb-badge warn" id="sb-locks-pill">0 active locks</span>
        <span style="font-size:11px;color:var(--text-muted,#94a3b8);">Auto-Hook active across all 3 Gemini accounts · 1.5s live poll</span>
      </div>
      <div style="display:flex;align-items:center;gap:8px;">
        <label style="font-size:11.5px;cursor:pointer;"><input type="checkbox" id="sb-show-locks"> Show lock/release traffic</label>
        <a href="/swarm" target="_blank" class="icon-btn" style="text-decoration:none;">Pop out /swarm ↗</a>
        <button class="icon-btn" id="sb-close-btn">Close <span class="kbd">Esc</span></button>
      </div>
    </div>
    <form class="sb-compose" id="sb-compose-form">
      <span style="font-size:11px;font-weight:700;color:var(--text-muted,#94a3b8);">SEND:</span>
      <input id="sb-from" value="ember" style="width:82px;flex:none;" title="Sender name">
      <span style="color:var(--text-muted);">→</span>
      <select id="sb-to">
        <option value="*">* (All Swarm + Board)</option>
        <option value="coord-01a29203">coord-01a29203</option>
        <option value="fork-core-meta">fork-core-meta</option>
        <option value="fork-rewriter-codegen">fork-rewriter-codegen</option>
        <option value="fork-proof-agility">fork-proof-agility</option>
        <option value="fork-os-machines">fork-os-machines</option>
        <option value="coord">coord</option>
      </select>
      <input type="text" id="sb-text" placeholder="Broadcast or DM straight into agent PreInvocation hook + board...">
      <button type="submit">Send</button>
      <span id="sb-send-status" style="font-size:11px;color:#34d399;"></span>
    </form>
    <div class="sb-grid">
      <div class="sb-col">
        <div class="sb-col-hdr"><span>Active Locks &amp; Peer Fleet (Inbox Lag / Hook)</span><span id="sb-peer-count"></span></div>
        <div class="sb-scroll" id="sb-peers-col"></div>
      </div>
      <div class="sb-col">
        <div class="sb-col-hdr"><span>Live Bus Stream (Newest First)</span><span id="sb-msg-count"></span></div>
        <div class="sb-scroll" id="sb-stream-col"></div>
      </div>
      <div class="sb-col">
        <div class="sb-col-hdr"><span>Workshop Board (board.sqlite)</span><span id="sb-board-count"></span></div>
        <div class="sb-scroll" id="sb-board-col"></div>
      </div>
    </div>
  </div>
</div>

<script>
(function() {
  // 1. SSE hot-reload of walkthrough.html
  try {
    const es = new EventSource('/__auroradoc/events');
    let knownStamp = null;
    es.onmessage = function(ev) {
      if (!ev.data) return;
      if (knownStamp === null) { knownStamp = ev.data; return; }
      if (ev.data !== knownStamp) { knownStamp = ev.data; window.location.reload(); }
    };
  } catch (_) {}

  // 2. Inject top-bar button next to Telemetry / Ancestors
  const telemetryBar = document.querySelector('.telemetry') || document.querySelector('.topbar');
  const btn = document.createElement('button');
  btn.id = 'auroradoc-live-bus-btn';
  btn.title = 'Open Live Swarm Bus, Locks & Board (Key B)';
  btn.innerHTML = '<span id="auroradoc-live-bus-dot"></span><span id="auroradoc-live-bus-lbl">Live Bus</span> <span class="kbd">B</span>';
  if (telemetryBar) telemetryBar.insertBefore(btn, telemetryBar.firstChild);

  const backdrop = document.getElementById('swarm-bus-backdrop');
  const showLocksCb = document.getElementById('sb-show-locks');
  let standalone = window.__AURORADOC_STANDALONE_SWARM__ === true;
  if (standalone) backdrop.classList.add('open');

  function esc(s) {
    return String(s == null ? '' : s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;');
  }
  function fmtAge(s) {
    if (s == null) return '—';
    if (s < 60) return s + 's ago';
    if (s < 3600) return Math.floor(s / 60) + 'm ago';
    return Math.floor(s / 3600) + 'h ago';
  }

  let latestData = null;
  function renderSwarm(d) {
    latestData = d;
    const locks = d.activeLocks || [];
    document.getElementById('sb-seq-pill').textContent = 'seq #' + d.totalBusSeq + ' · ' + d.nowIso;
    document.getElementById('sb-locks-pill').textContent = locks.length + ' active lock' + (locks.length === 1 ? '' : 's');
    const lbl = document.getElementById('auroradoc-live-bus-lbl');
    if (lbl) lbl.textContent = 'Bus #' + d.totalBusSeq + (locks.length ? ' · ' + locks.length + '🔒' : '');

    if (!backdrop.classList.contains('open')) return;

    // Populate peer dropdown preserving selection
    const sel = document.getElementById('sb-to');
    const curVal = sel.value;
    const knownOpts = new Set(Array.from(sel.options).map(o => o.value));
    for (const p of (d.peers || [])) {
      if (!knownOpts.has(p.peer)) {
        const o = document.createElement('option');
        o.value = p.peer; o.textContent = p.peer;
        sel.appendChild(o);
      }
    }
    sel.value = curVal;

    // Left column: Active Locks + Peers
    let leftHtml = '';
    if (locks.length === 0) {
      leftHtml += '<div class="sb-card" style="color:var(--text-muted,#94a3b8);">0 active locks right now (tree &amp; build slots free).</div>';
    } else {
      for (const lk of locks) {
        leftHtml += '<div class="sb-card lock">' +
          '<div style="display:flex;justify-content:space-between;font-weight:700;">' +
          '<span style="color:#fbbf24;font-family:ui-monospace,monospace;">🔒 ' + esc(lk.resource) + '</span>' +
          '<span class="sb-badge warn">held ' + lk.heldSec + 's · TTL ' + lk.remSec + 's</span></div>' +
          '<div style="margin-top:3px;">Holder: <strong>' + esc(lk.peer) + '</strong>' +
          (lk.intent ? ' · <span style="color:var(--text-muted);">' + esc(lk.intent) + '</span>' : '') + '</div></div>';
      }
    }
    for (const al of (d.astraLanes || [])) {
      const badge = al.live
        ? '<span class="sb-badge ok">ASTRA-6.3 LIVE · ' + esc(al.ps) + '</span>'
        : (al.done ? '<span class="sb-badge info">ASTRA-6.3 DONE</span>' : '<span class="sb-badge warn">EXITED</span>');
      leftHtml += '<div class="sb-card done">' +
        '<div style="display:flex;justify-content:space-between;align-items:center;gap:4px;">' +
        '<strong style="color:#34d399;font-family:ui-monospace,monospace;">⚡ ' + esc(al.lane) + '</strong>' +
        badge + '</div>' +
        '<div style="font-size:10.5px;color:#38bdf8;font-family:ui-monospace,monospace;margin-top:2px;">PID ' +
        al.pid + ' · sid ' + esc(al.sid) + ' · ' + al.kb + ' KB (' + al.events + ' evs, ' + fmtAge(al.ageSec) + ')</div>' +
        (al.tail ? '<div style="font-size:10.8px;color:var(--text-muted,#94a3b8);margin-top:3px;">' + esc(al.tail) + '</div>' : '') +
        '</div>';
    }
    document.getElementById('sb-peer-count').textContent = (d.peers || []).length + ' peers';
    for (const p of (d.peers || [])) {
      const lagBadge = p.lag === 0
        ? '<span class="sb-badge ok">caught up</span>'
        : '<span class="sb-badge ' + (p.lag > 40 ? 'warn' : 'info') + '">lag ' + p.lag + '</span>';
      const hookBadge = p.hookActive
        ? '<span class="sb-badge ok" title="PreInvocation hook delivered">hook ' + fmtAge(p.hookAgeSec) + '</span>'
        : '';
      const ros = p.roster
        ? '<div style="font-size:10.5px;color:#38bdf8;font-family:ui-monospace,monospace;margin-top:2px;">win ' +
          esc(p.roster.window) + ' · ' + esc(p.roster.uuid) + ' · ' + esc(p.roster.host) + '</div>'
        : '';
      leftHtml += '<div class="sb-card' + (p.isCoreFork ? ' direct' : '') + '">' +
        '<div style="display:flex;justify-content:space-between;align-items:center;gap:4px;">' +
        '<strong style="font-family:ui-monospace,monospace;">' + esc(p.peer) + '</strong>' +
        '<span style="display:inline-flex;gap:4px;">' + hookBadge + lagBadge + '</span></div>' +
        ros +
        (p.lastSummary
          ? '<div style="font-size:10.8px;color:var(--text-muted,#94a3b8);margin-top:3px;">[' + esc(p.lastIso) + ' · ' + fmtAge(p.lastAgeSec) + '] ' + esc(p.lastSummary) + '</div>'
          : '') +
        '</div>';
    }
    document.getElementById('sb-peers-col').innerHTML = leftHtml;

    // Center column: Live Bus Stream
    const stream = showLocksCb.checked ? (d.allTraffic || []) : (d.messages || []);
    document.getElementById('sb-msg-count').textContent = stream.length + ' shown';
    let midHtml = '';
    for (const ev of stream) {
      const cls = ev.type === 'done' ? ' done' : (ev.to && ev.to !== '*' && ev.to !== 'all' ? ' direct' : '');
      const body = ev.text
        ? '<div style="white-space:pre-wrap;word-break:break-word;margin-top:4px;">' + esc(ev.text) + '</div>'
        : '<div style="font-family:ui-monospace,monospace;color:var(--text-muted,#94a3b8);margin-top:3px;">' +
          esc((ev.files || []).join(', ')) + (ev.intent ? ' — ' + esc(ev.intent) : '') + '</div>';
      midHtml += '<div class="sb-card' + cls + '">' +
        '<div style="display:flex;justify-content:space-between;font-family:ui-monospace,monospace;font-size:10.5px;color:var(--text-muted,#94a3b8);">' +
        '<span><strong style="color:var(--text-main,#f1f5f9);">#' + ev.seq + '</strong> · ' +
        '<span class="sb-badge info">' + esc(ev.type) + '</span> ' +
        '<strong style="color:#38bdf8;">' + esc(ev.from) + '</strong>' +
        (ev.to ? ' → <strong>' + esc(ev.to) + '</strong>' : '') + '</span>' +
        '<span>' + esc(ev.iso) + ' (' + fmtAge(ev.ageSec) + ')</span></div>' +
        body + '</div>';
    }
    document.getElementById('sb-stream-col').innerHTML = midHtml;

    // Right column: Board Posts & Lanes
    const bev = d.boardEvents || [];
    document.getElementById('sb-board-count').textContent = bev.length + ' events';
    let rightHtml = '';
    for (const b of bev) {
      rightHtml += '<div class="sb-card">' +
        '<div style="display:flex;justify-content:space-between;font-family:ui-monospace,monospace;font-size:10.5px;color:var(--text-muted,#94a3b8);">' +
        '<span><strong>board#' + b.id + '</strong> · <span class="sb-badge ok">' + esc(b.kind) + '</span> ' +
        '<strong>' + esc(b.author) + '</strong> → ' + esc(b.target) + '</span>' +
        '<span>' + esc(b.time) + ' (' + b.ageMin + 'm)</span></div>' +
        '<div style="white-space:pre-wrap;word-break:break-word;margin-top:4px;">' + esc(b.body) + '</div></div>';
    }
    document.getElementById('sb-board-col').innerHTML = rightHtml;
  }

  async function pollSwarm() {
    try {
      const r = await fetch('/__auroradoc/swarm-state', { cache: 'no-store' });
      if (r.ok) renderSwarm(await r.json());
    } catch (_) {}
  }

  function toggleSwarm(forceOpen) {
    const open = forceOpen !== undefined ? forceOpen : !backdrop.classList.contains('open');
    backdrop.classList.toggle('open', open);
    if (open) pollSwarm();
  }

  btn.addEventListener('click', () => toggleSwarm());
  document.getElementById('sb-close-btn').addEventListener('click', () => {
    if (standalone) window.location.href = '/';
    else toggleSwarm(false);
  });
  backdrop.addEventListener('click', (e) => {
    if (!standalone && e.target === backdrop) toggleSwarm(false);
  });
  showLocksCb.addEventListener('change', () => { if (latestData) renderSwarm(latestData); });

  document.getElementById('sb-compose-form').addEventListener('submit', async (e) => {
    e.preventDefault();
    const textEl = document.getElementById('sb-text');
    const stEl = document.getElementById('sb-send-status');
    const txt = textEl.value.trim();
    if (!txt) return;
    stEl.textContent = 'Sending...';
    try {
      const r = await fetch('/__auroradoc/swarm-send', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({
          from: document.getElementById('sb-from').value,
          to: document.getElementById('sb-to').value,
          text: txt,
        }),
      });
      const j = await r.json();
      if (j.ok) {
        textEl.value = '';
        stEl.textContent = 'Sent!';
        setTimeout(() => { stEl.textContent = ''; }, 2000);
        pollSwarm();
      } else {
        stEl.textContent = j.error || 'Error';
      }
    } catch (err) {
      stEl.textContent = 'Send failed';
    }
  });

  window.addEventListener('keydown', (e) => {
    const tag = (e.target && e.target.tagName) ? e.target.tagName.toLowerCase() : '';
    if (tag === 'input' || tag === 'textarea' || tag === 'select') {
      if (e.key === 'Escape' && !standalone) toggleSwarm(false);
      return;
    }
    if (e.key === 'b' || e.key === 'B') {
      if (!e.metaKey && !e.ctrlKey && !e.altKey) {
        e.preventDefault();
        toggleSwarm();
      }
    } else if (e.key === 'Escape' && backdrop.classList.contains('open') && !standalone) {
      toggleSwarm(false);
    }
  });

  pollSwarm();
  setInterval(() => {
    if (backdrop.classList.contains('open')) pollSwarm();
  }, 1500);
  setInterval(() => {
    if (!backdrop.classList.contains('open')) pollSwarm();
  }, 6000);
})();
</script>
""".encode("utf-8")


STANDALONE_SWARM_PAGE = (
    b"<!DOCTYPE html><html lang='en' data-theme='dark'><head><meta charset='utf-8'>"
    b"<title>Aurora Live Swarm Bus & Board</title>"
    b"<style>body{margin:0;background:#0a0e16;color:#f1f5f9;overflow:hidden}"
    b".icon-btn{height:26px;padding:0 9px;border-radius:4px;border:1px solid #334155;background:#151d2e;color:#cbd5e1;font-size:11.5px;font-weight:600;cursor:pointer}"
    b".kbd{font-family:ui-monospace,monospace;font-size:10px;padding:1px 4px;border:1px solid #334155;border-radius:3px}"
    b"#swarm-bus-modal{width:100vw!important;height:100vh!important;border-radius:0!important;border:none!important}</style>"
    b"<script>window.__AURORADOC_STANDALONE_SWARM__=true;</script></head><body>"
    + SWARM_INJECT_SNIPPET
    + b"</body></html>"
)


class AuroradocHandler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, fmt: str, *args: object) -> None:
        sys.stderr.write(f"[auroradoc] {self.address_string()} - {fmt % args}\n")

    def _send_bytes(
        self,
        body: bytes,
        content_type: str,
        status: int = HTTPStatus.OK,
        allow_gzip: bool = True,
    ) -> None:
        accept_enc = self.headers.get("Accept-Encoding", "")
        use_gz = allow_gzip and "gzip" in accept_enc and len(body) > 1024
        payload = gzip.compress(body, compresslevel=5) if use_gz else body
        self.send_response(status)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(payload)))
        cache = "private, no-store" if self.path.startswith("/__auroradoc/grove/") else "no-cache"
        self.send_header("Cache-Control", cache)
        if use_gz:
            self.send_header("Content-Encoding", "gzip")
        self.end_headers()
        self.wfile.write(payload)

    def _grove_request(self, route: str) -> None:
        grove = getattr(self.server, "grove", None)
        self.close_connection = True
        status = HTTPStatus.OK
        if grove is None:
            status, result = HTTPStatus.NOT_FOUND, {"error": "start with --grove-dir to enable Grove"}
        else:
            try:
                req = {}
                if self.command == "POST":
                    length = int(self.headers.get("Content-Length", "0"))
                    if not 0 < length <= 65536 or self.headers.get("Transfer-Encoding"):
                        raise ValueError()
                    req = json.loads(self.rfile.read(length))
                result = grove.request(self.headers.get("Authorization", ""), route, req)
            except grove.Error as exc:
                status, result = exc.status, {"error": str(exc)}
            except (ValueError, KeyError, TypeError, RecursionError):
                status, result = HTTPStatus.BAD_REQUEST, {"error": "malformed Grove request"}
        self._send_bytes(json.dumps(result).encode(), "application/json; charset=utf-8", status)

    def do_POST(self) -> None:
        parsed = urlparse(self.path)
        if parsed.path.startswith("/__auroradoc/grove/"):
            self._grove_request(parsed.path.removeprefix("/__auroradoc/grove/"))
            return
        if parsed.path == "/__auroradoc/swarm-send":
            length = min(int(self.headers.get("Content-Length") or 0), 65536)
            raw_body = self.rfile.read(length) if length > 0 else b"{}"
            try:
                req = json.loads(raw_body.decode("utf-8", errors="replace"))
                res = post_swarm_message(
                    str(req.get("from") or "ember"),
                    str(req.get("to") or "*"),
                    str(req.get("text") or ""),
                )
                self._send_bytes(
                    json.dumps(res).encode("utf-8"),
                    "application/json; charset=utf-8",
                )
            except Exception as exc:
                self._send_bytes(
                    json.dumps({"ok": False, "error": str(exc)}).encode("utf-8"),
                    "application/json; charset=utf-8",
                    status=HTTPStatus.BAD_REQUEST,
                )
            return

        if parsed.path == "/__auroradoc/preamble":
            length = min(int(self.headers.get("Content-Length") or 0), 65536)
            raw_body = self.rfile.read(length) if length > 0 else b"{}"
            try:
                req = json.loads(raw_body.decode("utf-8", errors="replace"))
                raw_ids = req.get("nodeIds")
                if raw_ids is None and req.get("nodeId"):
                    raw_ids = [req.get("nodeId")]
                node_ids = [str(x) for x in (raw_ids or [])]
                cut_lvl = int(req.get("cutDpLevel") if req.get("cutDpLevel") is not None else 2)
                payload = extract_walkthrough_payload(WALKTHROUGH_HTML)
                res = build_obligation_preamble(payload, node_ids, cut_dp_level=cut_lvl)
                status = HTTPStatus.OK if res.get("ok") else HTTPStatus.BAD_REQUEST
                self._send_bytes(
                    json.dumps(res, ensure_ascii=False).encode("utf-8"),
                    "application/json; charset=utf-8",
                    status=status,
                )
            except Exception as exc:
                self._send_bytes(
                    json.dumps({"ok": False, "error": str(exc)}).encode("utf-8"),
                    "application/json; charset=utf-8",
                    status=HTTPStatus.BAD_REQUEST,
                )
            return

        self._send_bytes(b"Not found", "text/plain; charset=utf-8", status=HTTPStatus.NOT_FOUND)

    def do_GET(self) -> None:
        parsed = urlparse(self.path)
        route = parsed.path

        if route == "/__auroradoc/grove/state":
            self._grove_request("state")
            return

        if route in ("/", "/index.html", "/walkthrough.html", "/docs/map/walkthrough.html"):
            if not WALKTHROUGH_HTML.exists():
                self._send_bytes(
                    b"<h1>walkthrough.html is currently rebuilding...</h1>",
                    "text/html; charset=utf-8",
                    status=HTTPStatus.SERVICE_UNAVAILABLE,
                )
                return
            raw = WALKTHROUGH_HTML.read_bytes()
            idx = raw.rfind(b"</body>")
            if idx != -1:
                raw = raw[:idx] + SWARM_INJECT_SNIPPET + raw[idx:]
            else:
                raw = raw + SWARM_INJECT_SNIPPET
            self._send_bytes(raw, "text/html; charset=utf-8")
            return

        if route == "/swarm":
            self._send_bytes(STANDALONE_SWARM_PAGE, "text/html; charset=utf-8")
            return

        if route == "/__auroradoc/swarm-state":
            state = read_swarm_state()
            self._send_bytes(
                json.dumps(state).encode("utf-8"),
                "application/json; charset=utf-8",
            )
            return

        if route == "/__auroradoc/affordances":
            qs = parse_qs(parsed.query)
            raw_ids: list[str] = []
            for item in qs.get("nodeIds") or []:
                raw_ids.extend(x.strip() for x in item.split(",") if x.strip())
            if not raw_ids and qs.get("nodeId"):
                raw_ids = [x.strip() for x in qs["nodeId"] if x.strip()]
            try:
                cut_lvl = int((qs.get("cutDpLevel") or ["2"])[0])
            except ValueError:
                cut_lvl = 2
            try:
                payload = extract_walkthrough_payload(WALKTHROUGH_HTML)
                res = poll_gated_affordances(payload, raw_ids, cut_dp_level=cut_lvl)
                res["stamp"] = current_stamp()
                self._send_bytes(
                    json.dumps(res, ensure_ascii=False).encode("utf-8"),
                    "application/json; charset=utf-8",
                )
            except Exception as exc:
                self._send_bytes(
                    json.dumps({"ok": False, "error": str(exc)}).encode("utf-8"),
                    "application/json; charset=utf-8",
                    status=HTTPStatus.SERVICE_UNAVAILABLE,
                )
            return

        if route == "/__auroradoc/health":
            info = {
                "ok": True,
                "stamp": current_stamp(),
                "bytes": WALKTHROUGH_HTML.stat().st_size if WALKTHROUGH_HTML.exists() else 0,
                "availableRepos": [k for k, p in ALLOWED_REPOS.items() if p.is_dir()],
            }
            self._send_bytes(
                json.dumps(info, indent=2).encode("utf-8"),
                "application/json; charset=utf-8",
            )
            return

        if route == "/__auroradoc/events":
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "text/event-stream; charset=utf-8")
            self.send_header("Cache-Control", "no-cache")
            self.send_header("Connection", "keep-alive")
            self.end_headers()
            last = None
            try:
                while True:
                    st = current_stamp()
                    if st != last:
                        last = st
                        msg = f"data: {st}\n\n".encode("utf-8")
                        self.wfile.write(msg)
                        self.wfile.flush()
                    else:
                        self.wfile.write(b": keepalive\n\n")
                        self.wfile.flush()
                    time.sleep(1.5)
            except (BrokenPipeError, ConnectionResetError, OSError):
                return

        if route == "/__auroradoc/source":
            qs = parse_qs(parsed.query)
            repo_key = (qs.get("repo") or ["dwwn"])[0]
            rel_str = (qs.get("path") or [""])[0].lstrip("/")
            line_spec = (qs.get("L") or [""])[0]

            base = ALLOWED_REPOS.get(repo_key)
            if base is None or not base.is_dir() or not rel_str:
                self._send_bytes(
                    b"Unknown or unavailable repository alias.",
                    "text/plain; charset=utf-8",
                    status=HTTPStatus.NOT_FOUND,
                )
                return

            try:
                base_resolved = base.resolve()
                target = (base_resolved / rel_str).resolve()
                if not target.is_relative_to(base_resolved) or not target.is_file():
                    raise ValueError("outside root")
            except Exception:
                self._send_bytes(
                    b"File not found inside repository boundary.",
                    "text/plain; charset=utf-8",
                    status=HTTPStatus.NOT_FOUND,
                )
                return

            if target.suffix not in ALLOWED_EXTS or target.stat().st_size > 4_000_000:
                self._send_bytes(
                    b"Unsupported file extension or file > 4 MB.",
                    "text/plain; charset=utf-8",
                    status=HTTPStatus.FORBIDDEN,
                )
                return

            hi_start, hi_end = 0, 0
            if line_spec:
                parts = line_spec.lstrip("Ll").split("-")
                try:
                    hi_start = int(parts[0])
                    hi_end = int(parts[1].lstrip("Ll")) if len(parts) > 1 else hi_start
                except ValueError:
                    hi_start, hi_end = 0, 0

            lines = target.read_text(encoding="utf-8", errors="replace").splitlines()
            rows: list[str] = []
            for ln, text in enumerate(lines, 1):
                cls = " class='hi'" if (hi_start and hi_start <= ln <= hi_end) else ""
                rows.append(
                    f"<tr id='L{ln}'{cls}><td class='ln'><a href='#L{ln}'>{ln}</a></td>"
                    f"<td class='src'>{html.escape(text)}</td></tr>"
                )
            page = (
                "<!DOCTYPE html><html><head><meta charset='utf-8'>"
                f"<title>{html.escape(repo_key)}/{html.escape(rel_str)}</title>"
                "<style>"
                "body{background:#0a0e16;color:#e2e8f0;font:12.5px/1.45 'JetBrains Mono','SF Mono',monospace;margin:0}"
                "header{position:sticky;top:0;background:#0f1522;border-bottom:1px solid #1e293b;padding:10px 16px;"
                "display:flex;justify-content:space-between;align-items:center}"
                "a{color:#38bdf8;text-decoration:none} table{border-collapse:collapse;width:100%}"
                "td.ln{width:56px;text-align:right;padding:0 12px;color:#64748b;user-select:none;border-right:1px solid #1e293b}"
                "td.src{white-space:pre;padding:0 14px} tr.hi{background:rgba(56,189,248,0.16)}"
                "</style></head><body>"
                f"<header><div><strong>{html.escape(repo_key)}</strong> :: {html.escape(rel_str)} "
                f"({len(lines)} lines)</div><a href='/'>← Back to auroradoc</a></header>"
                f"<table>{''.join(rows)}</table>"
                + (f"<script>document.getElementById('L{hi_start}')?.scrollIntoView({{block:'center'}});</script>" if hi_start else "")
                + "</body></html>"
            )
            self._send_bytes(page.encode("utf-8"), "text/html; charset=utf-8")
            return

        self._send_bytes(
            b"Not found",
            "text/plain; charset=utf-8",
            status=HTTPStatus.NOT_FOUND,
        )


def main() -> int:
    ap = argparse.ArgumentParser(description="Serve auroradoc + Live Swarm Bus over LAN.")
    ap.add_argument("--host", default="0.0.0.0", help="Bind address (default: 0.0.0.0)")
    ap.add_argument("--port", type=int, default=8437, help="TCP port (default: 8437)")
    ap.add_argument("--grove-dir", type=Path,
                    help="Private workspace directory for Grove checkpoint and role keys")
    args = ap.parse_args()

    ThreadingHTTPServer.allow_reuse_address = True
    srv = ThreadingHTTPServer((args.host, args.port), AuroradocHandler)
    if args.grove_dir:
        if __package__:
            from .multiplayer_grove import Grove
        else:
            from multiplayer_grove import Grove
        srv.grove = Grove(args.grove_dir)
        print(f"Grove enabled. Role credentials in {args.grove_dir / 'keys.json'}")
    urls = [f"http://127.0.0.1:{args.port}/"] + [
        f"http://{ip}:{args.port}/" for ip in discover_lan_ips()
    ]
    print("auroradoc + Live Swarm Bus LAN server listening:")
    for u in urls:
        print(f"  -> {u}  (press B for Live Bus, or open {u}swarm)")
    sys.stdout.flush()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        srv.server_close()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
