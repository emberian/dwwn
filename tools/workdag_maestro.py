#!/usr/bin/env python3
"""
Maestro (arXiv:2610.25920) Structured Failure-Packet Clustering &
`lean-transport` Spec-Sensitivity Blast-Radius CLI for Aurora & aul4.

Subcommands:
  1. `report-stuck`: validates a 4-field Maestro failure diagnosis
     (`node`, `decl`, `error`, `need_lemma`), clusters duplicate `need-lemma`
     requests across workers so the coordinator promotes shared bridge lemmas
     once, and optionally tests `--suspect-cex` live against `aurora-pbt`.
  2. `blast-radius`: computes exact static reverse-cone blast radius from
     `build/auroradoc/lean_env.json` (`usedConsts` transitive closure + reverse
     module imports + affected `WORKDAG.toml` nodes) and delegates to
     `../lean-transport` (`--no-repair`) whenever present relative to repo root.
  3. `list-clusters`: displays active clustered `need-lemma` promotion queues.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
import time
import tomllib
from collections import deque
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple


REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_WORKDAG = REPO_ROOT / "WORKDAG.toml"
DEFAULT_LEAN_ENV = REPO_ROOT / "build" / "auroradoc" / "lean_env.json"
DEFAULT_PACKET_STORE = REPO_ROOT / "build" / "auroradoc" / "maestro_packets.json"
DEFAULT_PBT_BIN = REPO_ROOT / ".lake" / "build" / "bin" / "aurora-pbt"
TRANSPORT_BIN = REPO_ROOT.parent / "lean-transport" / ".lake" / "build" / "bin" / "transport"


def load_workdag(path: Path) -> Dict[str, Any]:
    if not path.is_file():
        return {"nodes": []}
    with path.open("rb") as f:
        return tomllib.load(f)


def load_lean_env(path: Path) -> Dict[str, Any]:
    if not path.is_file():
        return {"modules": [], "declarations": {}}
    return json.loads(path.read_text(encoding="utf-8"))


def normalize_lemma_sig(sig: str) -> str:
    """Canonicalize a Lean lemma signature for cross-worker duplicate clustering."""
    s = sig.strip()
    s = re.sub(r"^(theorem|lemma|axiom|def)\s+[A-Za-z0-9_.']+\s*", "", s)
    s = re.sub(r"\s+", " ", s)
    # Normalize ASCII arrows/quantifiers to Unicode canonical forms
    s = s.replace("->", "→").replace("<->", "↔").replace("forall ", "∀ ").replace("exists ", "∃ ")
    s = re.sub(r"\s*([:()\[\]{},=→↔∧∨])\s*", r" \1 ", s)
    s = re.sub(r"\s+", " ", s).strip()
    return s


def lemma_cluster_id(normalized_sig: str) -> str:
    digest = hashlib.sha256(normalized_sig.encode("utf-8")).hexdigest()[:12]
    return f"lemma-{digest}"


def probe_suspect_cex(cex_raw: str, pbt_bin: Path) -> Dict[str, Any]:
    try:
        payload = json.loads(cex_raw)
    except json.JSONDecodeError as exc:
        return {"validJson": False, "error": f"invalid JSON in --suspect-cex: {exc}"}

    if not pbt_bin.is_file():
        return {
            "validJson": True,
            "invoked": False,
            "reason": "aurora-pbt binary not built; build with `lake build aurora-pbt`",
            "payload": payload,
        }

    if isinstance(payload, dict) and "op" in payload:
        proc = subprocess.run(
            [str(pbt_bin), "--diffo-driver"],
            input=json.dumps(payload, separators=(",", ":")) + "\n",
            capture_output=True,
            text=True,
            timeout=15,
            check=False,
        )
        stdout = proc.stdout.strip()
        if proc.returncode == 0 and stdout:
            try:
                resp = json.loads(stdout.splitlines()[0])
                return {
                    "validJson": True,
                    "invoked": True,
                    "mode": "diffo-driver",
                    "driverResponse": resp,
                }
            except json.JSONDecodeError:
                return {
                    "validJson": True,
                    "invoked": True,
                    "mode": "diffo-driver",
                    "rawStdout": stdout,
                }
        return {
            "validJson": True,
            "invoked": True,
            "mode": "diffo-driver",
            "returncode": proc.returncode,
            "stderr": proc.stderr.strip(),
        }

    # Otherwise run a quick seeded PBT check to surface counterexamples on standard properties
    seed = int(payload.get("seed", 20261220)) if isinstance(payload, dict) else 20261220
    samples = int(payload.get("samples", 64)) if isinstance(payload, dict) else 64
    proc = subprocess.run(
        [str(pbt_bin), "--samples", str(samples), "--seed", str(seed)],
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )
    return {
        "validJson": True,
        "invoked": True,
        "mode": "pbt-sweep",
        "returncode": proc.returncode,
        "summaryLines": proc.stdout.strip().splitlines()[-6:],
    }


def cmd_report_stuck(args: argparse.Namespace) -> int:
    workdag = load_workdag(args.workdag)
    valid_nodes = {n["id"]: n for n in workdag.get("nodes", [])}

    # Strict 4-field Maestro failure-diagnosis validation
    errors: List[str] = []
    if not args.node or not args.node.strip():
        errors.append("field 1 (--node) is required")
    elif valid_nodes and args.node not in valid_nodes:
        errors.append(
            f"unknown WORKDAG node '{args.node}'; valid nodes: {sorted(valid_nodes.keys())}"
        )
    if not args.decl or not args.decl.strip() or "." not in args.decl:
        errors.append("field 2 (--decl) must be a qualified Lean declaration name (e.g. Aurora.Foo.bar)")
    if not args.error or len(args.error.strip()) < 3:
        errors.append("field 3 (--error) must contain a concrete compiler/proof error message")
    if not args.need_lemma or len(args.need_lemma.strip()) < 3:
        errors.append("field 4 (--need-lemma) must specify the missing bridge lemma signature")

    if errors:
        for e in errors:
            print(f"[maestro] VALIDATION ERROR: {e}", file=sys.stderr)
        return 2

    lean_env = load_lean_env(args.lean_env)
    decl_meta = lean_env.get("declarations", {}).get(args.decl)
    norm_sig = normalize_lemma_sig(args.need_lemma)
    cid = lemma_cluster_id(norm_sig)

    cex_check: Optional[Dict[str, Any]] = None
    if args.suspect_cex:
        cex_check = probe_suspect_cex(args.suspect_cex, args.pbt_bin)
        if not cex_check.get("validJson", False):
            print(f"[maestro] ERROR: {cex_check['error']}", file=sys.stderr)
            return 2

    store_path: Path = args.store
    if store_path.is_file():
        store = json.loads(store_path.read_text(encoding="utf-8"))
    else:
        store = {"schema": "maestro-v1", "packets": [], "clusters": {}}

    packet = {
        "packetId": f"pkt-{len(store['packets']) + 1:04d}",
        "timestamp": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "worker": args.worker,
        "diagnosis": {
            "node": args.node,
            "decl": args.decl,
            "error": args.error.strip(),
            "needLemma": args.need_lemma.strip(),
        },
        "normalizedNeedLemma": norm_sig,
        "clusterId": cid,
        "declFoundInLeanEnv": decl_meta is not None,
        "declModule": decl_meta.get("module") if decl_meta else None,
        "declFile": decl_meta.get("file") if decl_meta else None,
        "suspectCexCheck": cex_check,
    }
    store["packets"].append(packet)

    cluster = store["clusters"].get(
        cid,
        {
            "clusterId": cid,
            "normalizedNeedLemma": norm_sig,
            "canonicalSignature": args.need_lemma.strip(),
            "count": 0,
            "workers": [],
            "nodes": [],
            "decls": [],
            "packetIds": [],
            "promoteSharedBridgeLemma": False,
        },
    )
    cluster["count"] += 1
    if args.worker not in cluster["workers"]:
        cluster["workers"].append(args.worker)
    if args.node not in cluster["nodes"]:
        cluster["nodes"].append(args.node)
    if args.decl not in cluster["decls"]:
        cluster["decls"].append(args.decl)
    cluster["packetIds"].append(packet["packetId"])
    cluster["promoteSharedBridgeLemma"] = cluster["count"] >= 2
    store["clusters"][cid] = cluster

    store_path.parent.mkdir(parents=True, exist_ok=True)
    store_path.write_text(json.dumps(store, indent=2) + "\n", encoding="utf-8")

    result = {
        "ok": True,
        "packet": packet,
        "cluster": cluster,
        "storePath": str(store_path),
    }
    if args.json:
        print(json.dumps(result, indent=2))
    else:
        print(f"=== Maestro Failure Packet Recorded ({packet['packetId']}) ===")
        print(f"  Node        : {args.node}")
        print(f"  Declaration : {args.decl} (in lean_env: {packet['declFoundInLeanEnv']})")
        print(f"  Cluster     : {cid} (requests={cluster['count']}, workers={cluster['workers']})")
        print(f"  Need Lemma  : {norm_sig}")
        if cluster["promoteSharedBridgeLemma"]:
            print("  ACTION      : PROMOTE SHARED BRIDGE LEMMA (duplicate need-lemma clustered!)")
        if cex_check is not None:
            print(f"  Suspect CEX : {json.dumps(cex_check)}")
    return 0


def cmd_list_clusters(args: argparse.Namespace) -> int:
    store_path: Path = args.store
    if not store_path.is_file():
        out = {"clusters": [], "totalPackets": 0}
        print(json.dumps(out, indent=2) if args.json else "No Maestro failure packets recorded yet.")
        return 0
    store = json.loads(store_path.read_text(encoding="utf-8"))
    clusters = sorted(
        store.get("clusters", {}).values(),
        key=lambda c: (-c["count"], c["clusterId"]),
    )
    if args.json:
        print(json.dumps({"totalPackets": len(store.get("packets", [])), "clusters": clusters}, indent=2))
    else:
        print(f"=== Maestro Need-Lemma Clusters ({len(clusters)} clusters, {len(store.get('packets', []))} packets) ===")
        for c in clusters:
            flag = " [PROMOTE]" if c["promoteSharedBridgeLemma"] else ""
            print(f"  {c['clusterId']}{flag}: count={c['count']} workers={c['workers']} decls={c['decls']}")
            print(f"    sig: {c['normalizedNeedLemma']}")
    return 0


def normalize_rel_path(p: str) -> str:
    raw = Path(p)
    if raw.is_absolute():
        try:
            return raw.resolve().relative_to(REPO_ROOT.resolve()).as_posix()
        except ValueError:
            return raw.as_posix()
    return Path(p).as_posix().lstrip("./")


def _sanitize_obj(obj: Any) -> Any:
    home = str(Path.home())
    root = str(REPO_ROOT)
    if isinstance(obj, str):
        return obj.replace(root + "/", "").replace(root, ".").replace(home, "~")
    if isinstance(obj, list):
        return [_sanitize_obj(x) for x in obj]
    if isinstance(obj, dict):
        return {k: _sanitize_obj(v) for k, v in obj.items()}
    return obj


def run_lean_transport_no_repair(changed_files: List[str]) -> Dict[str, Any]:
    # The transport subprocess runs through Lake. Keep the static analysis local.
    if sys.platform == "darwin":
        return {
            "available": TRANSPORT_BIN.is_file(),
            "invoked": False,
            "reason": "run Lean transport on a Linux build host",
        }
    if not TRANSPORT_BIN.is_file():
        return {
            "available": False,
            "invoked": False,
            "relativePath": "../lean-transport/.lake/build/bin/transport",
            "reason": "lean-transport binary not present",
        }
    with tempfile.TemporaryDirectory(prefix="maestro-transport-") as tmpdir:
        cmd = ["lake", "env", str(TRANSPORT_BIN), "run", "--root", ".", "--out", tmpdir, "--no-repair"]
        for cf in changed_files:
            cmd.extend(["--changed", cf])
        try:
            proc = subprocess.run(
                cmd,
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                timeout=90,
                check=False,
            )
        except subprocess.TimeoutExpired:
            return {
                "available": True,
                "invoked": True,
                "relativePath": "../lean-transport/.lake/build/bin/transport",
                "status": "timeout",
            }
        census_path = Path(tmpdir) / "census.json"
        census_data: Any = None
        if census_path.is_file():
            try:
                census_data = _sanitize_obj(json.loads(census_path.read_text(encoding="utf-8")))
            except json.JSONDecodeError:
                census_data = None
        return {
            "available": True,
            "invoked": True,
            "relativePath": "../lean-transport/.lake/build/bin/transport",
            "returncode": proc.returncode,
            "census": census_data,
            "stdoutTail": _sanitize_obj(proc.stdout.strip().splitlines()[-12:]),
            "stderrTail": _sanitize_obj(proc.stderr.strip().splitlines()[-8:]),
        }


def cmd_blast_radius(args: argparse.Namespace) -> int:
    changed_files = [normalize_rel_path(c) for c in args.changed]
    lean_env = load_lean_env(args.lean_env)
    workdag = load_workdag(args.workdag)

    modules = lean_env.get("modules", [])
    decls: Dict[str, Dict[str, Any]] = lean_env.get("declarations", {})

    file_to_mod = {m["file"]: m["module"] for m in modules}
    mod_to_file = {m["module"]: m["file"] for m in modules}

    seed_modules: Set[str] = set()
    for cf in changed_files:
        if cf in file_to_mod:
            seed_modules.add(file_to_mod[cf])
        elif cf.endswith(".lean"):
            seed_modules.add(cf[:-5].replace("/", "."))

    # 1. Reverse module import closure
    rev_imports: Dict[str, Set[str]] = {}
    for m in modules:
        for imp in m.get("imports", []):
            rev_imports.setdefault(imp, set()).add(m["module"])

    mod_depth: Dict[str, int] = {m: 0 for m in seed_modules}
    mq: deque[str] = deque(sorted(seed_modules))
    while mq:
        cur = mq.popleft()
        d = mod_depth[cur]
        for nxt in sorted(rev_imports.get(cur, set())):
            if nxt not in mod_depth:
                mod_depth[nxt] = d + 1
                mq.append(nxt)

    # 2. Static reverse-cone closure over `usedConsts`
    rev_consts: Dict[str, Set[str]] = {}
    for full_name, info in decls.items():
        for used in info.get("usedConsts", []):
            rev_consts.setdefault(used, set()).add(full_name)

    seed_decls: Set[str] = set()
    for full_name, info in decls.items():
        if info.get("file") in changed_files or info.get("module") in seed_modules:
            seed_decls.add(full_name)

    decl_depth: Dict[str, int] = {d: 0 for d in seed_decls}
    dq: deque[str] = deque(sorted(seed_decls))
    while dq:
        cur = dq.popleft()
        d = decl_depth[cur]
        for dep in sorted(rev_consts.get(cur, set())):
            if dep not in decl_depth:
                decl_depth[dep] = d + 1
                dq.append(dep)

    downstream_decls = [
        {
            "fullName": name,
            "module": decls[name].get("module"),
            "file": decls[name].get("file"),
            "kind": decls[name].get("kind"),
            "strengthGrade": decls[name].get("strengthGrade"),
            "hopDepth": depth,
        }
        for name, depth in sorted(decl_depth.items(), key=lambda kv: (kv[1], kv[0]))
        if depth > 0
    ]

    affected_files: Set[str] = set(changed_files)
    for m in mod_depth:
        if m in mod_to_file:
            affected_files.add(mod_to_file[m])
    for item in downstream_decls:
        if item["file"]:
            affected_files.add(item["file"])

    affected_workdag_nodes = sorted({
        node["id"]
        for node in workdag.get("nodes", [])
        if any(f in affected_files for f in node.get("modules", []))
    })

    by_kind: Dict[str, int] = {}
    by_module: Dict[str, int] = {}
    for item in downstream_decls:
        k = item["kind"] or "unknown"
        by_kind[k] = by_kind.get(k, 0) + 1
        m = item["module"] or "unknown"
        by_module[m] = by_module.get(m, 0) + 1

    transport_res: Dict[str, Any]
    if args.skip_transport:
        transport_res = {
            "available": TRANSPORT_BIN.is_file(),
            "invoked": False,
            "reason": "skipped via --skip-transport",
        }
    else:
        transport_res = run_lean_transport_no_repair(changed_files)

    report = {
        "tool": "workdag_maestro",
        "command": "blast-radius",
        "changedFiles": changed_files,
        "seedModules": sorted(seed_modules),
        "seedDeclCount": len(seed_decls),
        "downstreamDeclCount": len(downstream_decls),
        "downstreamByKind": by_kind,
        "downstreamByModule": by_module,
        "affectedModules": [
            {"module": m, "file": mod_to_file.get(m), "hopDepth": d}
            for m, d in sorted(mod_depth.items(), key=lambda kv: (kv[1], kv[0]))
        ],
        "affectedWorkdagNodes": affected_workdag_nodes,
        "downstreamDeclarations": downstream_decls,
        "leanTransport": transport_res,
    }

    if args.json:
        print(json.dumps(report, indent=2))
    else:
        print(f"=== Maestro Blast-Radius Analysis ({', '.join(changed_files)}) ===")
        print(f"  Seed modules         : {sorted(seed_modules)}")
        print(f"  Seed declarations    : {len(seed_decls)}")
        print(f"  Downstream decls     : {len(downstream_decls)} ({by_kind})")
        print(f"  Affected WORKDAG     : {affected_workdag_nodes}")
        print(f"  Downstream by module : {by_module}")
        preview = downstream_decls[:15]
        if preview:
            print("  Sample downstream declarations:")
            for item in preview:
                print(f"    [hop={item['hopDepth']}] {item['fullName']} ({item['kind']}, {item['module']})")
            if len(downstream_decls) > len(preview):
                print(f"    ... +{len(downstream_decls) - len(preview)} more (use --json for full list)")
        tr = transport_res
        print(
            f"  lean-transport       : available={tr.get('available')} invoked={tr.get('invoked')} "
            f"rc={tr.get('returncode', 'n/a')}"
        )
    return 0


def main(argv: Optional[List[str]] = None) -> int:
    ap = argparse.ArgumentParser(
        description="Maestro Failure-Packet Clustering & lean-transport Blast-Radius CLI"
    )
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_stuck = sub.add_parser("report-stuck", help="Record & cluster a 4-field Maestro failure diagnosis")
    p_stuck.add_argument("--node", required=True, help="WORKDAG.toml node id")
    p_stuck.add_argument("--decl", required=True, help="Qualified Lean declaration name (e.g. Aurora.Foo.bar)")
    p_stuck.add_argument("--error", required=True, help="Concrete compiler/proof error message")
    p_stuck.add_argument("--need-lemma", required=True, help="Signature of missing bridge lemma")
    p_stuck.add_argument("--worker", default="anonymous", help="Reporting worker identifier")
    p_stuck.add_argument("--suspect-cex", default=None, help="Optional JSON suspect counterexample for aurora-pbt")
    p_stuck.add_argument("--store", type=Path, default=DEFAULT_PACKET_STORE, help="Packet store JSON path")
    p_stuck.add_argument("--workdag", type=Path, default=DEFAULT_WORKDAG)
    p_stuck.add_argument("--lean-env", type=Path, default=DEFAULT_LEAN_ENV)
    p_stuck.add_argument("--pbt-bin", type=Path, default=DEFAULT_PBT_BIN)
    p_stuck.add_argument("--json", action="store_true")
    p_stuck.set_defaults(func=cmd_report_stuck)

    p_list = sub.add_parser("list-clusters", help="List clustered need-lemma promotion requests")
    p_list.add_argument("--store", type=Path, default=DEFAULT_PACKET_STORE)
    p_list.add_argument("--json", action="store_true")
    p_list.set_defaults(func=cmd_list_clusters)

    p_blast = sub.add_parser("blast-radius", help="Compute static reverse-cone & lean-transport blast radius")
    p_blast.add_argument("--changed", action="append", required=True, help="Changed Lean file path (repeatable)")
    p_blast.add_argument("--workdag", type=Path, default=DEFAULT_WORKDAG)
    p_blast.add_argument("--lean-env", type=Path, default=DEFAULT_LEAN_ENV)
    p_blast.add_argument("--skip-transport", action="store_true", help="Skip invoking ../lean-transport")
    p_blast.add_argument("--json", action="store_true")
    p_blast.set_defaults(func=cmd_blast_radius)

    args = ap.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    raise SystemExit(main())
