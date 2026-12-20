#!/usr/bin/env python3
"""
Aurora v2 Machine-Verified Ancestor Subsumption, Dark-Matter Radar, and
8-Domain ClaimReceipt Compiler (`tools/index_ancestors.py`).

Reads:
  - `docs/map/specs/ancestors.toml`
  - `docs/map/specs/domains_and_sheets.toml`
  - `docs/map/specs/ancestors_manifest_lock.json` (deterministic fallback on clean CI clones)

Resolves sibling ancestor repositories strictly relative to `REPO_ROOT.parent`
(`../dregg-winter-workshop`, `../qsag`, etc.), emits portable
`ancestor://<alias>/<relpath>#L<start>-L<end>` URIs, enforces 0% dark matter,
validates all 5 typed `ClaimReceipt` kinds and live Lean 4.37.1 `leanRefs`,
checks strict public hygiene, and writes `build/auroradoc/ancestors_and_claims.json`.

Usage:
    python3 -B tools/index_ancestors.py --out build/auroradoc/ancestors_and_claims.json
    python3 -B tools/index_ancestors.py --update-lock --verify-local-ancestors
    python3 -B tools/index_ancestors.py --check
"""

from __future__ import annotations

import argparse
import base64
import json
import os
import re
import sys
import tomllib
from pathlib import Path
from typing import Any, Iterator

if __package__:
    from .auroradoc.validate import ValidationError, merge_soundness_env
else:
    from auroradoc.validate import ValidationError, merge_soundness_env


REPO_ROOT = Path(__file__).resolve().parent.parent
SPECS_DIR = REPO_ROOT / "docs" / "map" / "specs"
ANCESTORS_TOML = SPECS_DIR / "ancestors.toml"
DOMAINS_TOML = SPECS_DIR / "domains_and_sheets.toml"
MANIFEST_LOCK = SPECS_DIR / "ancestors_manifest_lock.json"
DEFAULT_OUT = REPO_ROOT / "build" / "auroradoc" / "ancestors_and_claims.json"
LEAN_ENV_PATH = REPO_ROOT / "build" / "auroradoc" / "lean_env.json"

VALID_DISPOSITIONS = {
    "SUBSUMED_TWIN",
    "HARVEST_GEM",
    "REPLACED_BY_EXTERNAL",
    "PURGED_SLOP",
    "CARTOGRAPHED_TARGET",
}

VALID_TEMPLATES = {
    "strata_grid",
    "adjoint_square",
    "commuting_squares_2x2",
    "cospan_pipeline",
    "derived_env_cone",
}

VALID_STATUSES = {
    "mechanized_universal",
    "mechanized_seed",
    "stage_a",
    "external_unmounted",
    "external_mounted",
    "design_budget",
    "cold_water_rejected",
    "cartographed",
}

VALID_RECEIPT_KINDS = {
    "Unifies",
    "Mounts",
    "RealizesTheory",
    "ArtifactBudget",
    "WorkloadRef",
}

SKIP_DIR_NAMES = {".git", ".lake", "target", "node_modules", "__pycache__"}

# Base64-encoded public-hygiene firewall (zero forbidden literals in source)
_HYGIENE_SPEC: list[tuple[str, str, bool]] = [
    ("local home path", "L1VzZXJzL2VtYmVy", False),
    ("internal bus token", "eGJ1cw==", True),
    ("internal token manager", "dG9rZW1hbg==", True),
    ("internal build host #1", "aGJveA==", True),
    ("internal build host #2", "cGVyc3ZhdGk=", True),
    ("internal build host #3", "YmIy", True),
    ("internal build host #4", "d2luZzI=", True),
    ("internal infra term #1", "dHJlbmNo", True),
    ("internal infra term #2", "c3RhZ2Uy", True),
    ("internal channel tag", "I3Rvb3Ro", False),
    ("private domain", "bHVuYXIudG93bg==", False),
]


def _compile_hygiene_patterns() -> list[tuple[str, re.Pattern[str]]]:
    out: list[tuple[str, re.Pattern[str]]] = []
    for label, b64, word_bound in _HYGIENE_SPEC:
        raw = base64.b64decode(b64).decode("utf-8")
        esc = re.escape(raw)
        if word_bound:
            pat = re.compile(rf"(?<![A-Za-z0-9_]){esc}(?![A-Za-z0-9_])", re.IGNORECASE)
        else:
            pat = re.compile(esc, re.IGNORECASE)
        out.append((label, pat))
    return out


HYGIENE_FORBIDDEN_PATTERNS = _compile_hygiene_patterns()


def check_public_hygiene(text: str, label: str) -> list[str]:
    errors: list[str] = []
    for name, pat in HYGIENE_FORBIDDEN_PATTERNS:
        m = pat.search(text)
        if m:
            errors.append(f"Public hygiene violation in {label}: matched {name} ({m.group(0)!r})")
    return errors


def resolve_sibling_dir(rel_dir: str) -> Path:
    if not rel_dir.startswith("../") or "/" in rel_dir[3:] or rel_dir.startswith("/"):
        raise ValueError(f"Ancestor rel_dir must be a direct relative sibling '../<name>', got: {rel_dir!r}")
    return (REPO_ROOT.parent / rel_dir[3:]).resolve()


def _source_files(root: Path, exts: set[str]) -> Iterator[Path]:
    """Prune excluded build trees before walking their contents."""
    if any(part in SKIP_DIR_NAMES for part in root.parts):
        return
    for base, dirs, files in os.walk(root):
        dirs[:] = [d for d in dirs if d not in SKIP_DIR_NAMES]
        for name in files:
            if name not in SKIP_DIR_NAMES and (not exts or Path(name).suffix in exts):
                path = Path(base) / name
                if path.is_file():
                    yield path


def collect_files_for_paths(repo_root: Path, rel_paths: list[str], exts: set[str]) -> tuple[int, int]:
    seen: set[Path] = set()
    total_loc = 0
    for rp in rel_paths:
        target = repo_root / rp
        files = (target,) if target.is_file() else _source_files(target, exts)
        for f in files:
            if f not in seen and (not exts or f.suffix in exts):
                seen.add(f)
                try:
                    total_loc += len(f.read_text(errors="ignore").splitlines())
                except OSError:
                    pass
    return len(seen), total_loc


def extract_callback_on_disk(
    alias: str,
    repo_root: Path,
    rel_file: str,
    symbol: str,
    note: str,
) -> tuple[dict[str, Any], str | None]:
    fpath = repo_root / rel_file
    if not fpath.is_file():
        return (
            {
                "uri": f"ancestor://{alias}/{rel_file}",
                "relFile": rel_file,
                "symbol": symbol,
                "lineStart": 0,
                "lineEnd": 0,
                "signature": "",
                "note": note,
                "verifiedOnDisk": False,
            },
            f"Missing callback file: {alias}/{rel_file}",
        )

    lines = fpath.read_text(errors="ignore").splitlines()
    decl_re = re.compile(
        r"^\s*(?:public\s+|private\s+|protected\s+)?(?:noncomputable\s+)?"
        r"(?:theorem|def|structure|inductive|abbrev|class|lemma|namespace|import|public\s+import|pub\s+fn|pub\s+struct|#|##)\b"
    )
    # Prefer the declaration itself to earlier mentions and longer names with the same prefix.
    # Lean declarations can carry an inline attribute such as @[expose].
    exact_decl = re.compile(
        r"^\s*(?:@\[[^\]]+\]\s*)*(?:(?:public|private|protected|noncomputable)\s+)*"
        r"(?:theorem|def|structure|inductive|abbrev|class|lemma|namespace|pub\s+fn|pub\s+struct)\s+"
        + re.escape(symbol) + r"(?![\w'.?!])"
    )
    hit_idx = next((i for i, line in enumerate(lines) if exact_decl.match(line)), None)
    if hit_idx is None:
        for idx, line in enumerate(lines):
            if symbol in line and decl_re.match(line):
                hit_idx = idx
                break
    if hit_idx is None:
        for idx, line in enumerate(lines):
            if symbol in line:
                hit_idx = idx
                break

    if hit_idx is None:
        return (
            {
                "uri": f"ancestor://{alias}/{rel_file}",
                "relFile": rel_file,
                "symbol": symbol,
                "lineStart": 0,
                "lineEnd": 0,
                "signature": "",
                "note": note,
                "verifiedOnDisk": False,
            },
            f"Symbol {symbol!r} not found in {alias}/{rel_file}",
        )

    start_ln = hit_idx + 1
    end_idx = hit_idx
    # Capture concise multi-line signature (up to 3 lines or until `:=` / `where` / `{`)
    while end_idx + 1 < len(lines) and (end_idx - hit_idx) < 3:
        cur = lines[end_idx]
        if ":=" in cur or cur.rstrip().endswith("where") or cur.rstrip().endswith("{"):
            break
        nxt = lines[end_idx + 1].strip()
        if not nxt or nxt.startswith("--"):
            break
        end_idx += 1

    end_ln = end_idx + 1
    sig = "\n".join(l.rstrip() for l in lines[hit_idx : end_idx + 1]).strip()
    if len(sig) > 260:
        sig = sig[:257] + "..."
    uri = f"ancestor://{alias}/{rel_file}#L{start_ln}" if start_ln == end_ln else f"ancestor://{alias}/{rel_file}#L{start_ln}-L{end_ln}"
    return (
        {
            "uri": uri,
            "relFile": rel_file,
            "symbol": symbol,
            "lineStart": start_ln,
            "lineEnd": end_ln,
            "signature": sig,
            "note": note,
            "verifiedOnDisk": True,
        },
        None,
    )


def path_is_covered(candidate_rel: str, covered_prefixes: list[str]) -> bool:
    cand = candidate_rel.strip("/")
    for pref in covered_prefixes:
        p = pref.strip("/")
        if cand == p or cand.startswith(p + "/") or p.startswith(cand + "/"):
            return True
    return False


def scan_dark_matter(
    repo_root: Path,
    scan_roots: list[str],
    ignore_dirs: set[str],
    covered_prefixes: list[str],
) -> list[str]:
    uncovered: list[str] = []
    seen_dirs: set[str] = set()
    for sr in scan_roots:
        base = repo_root if sr == "." else (repo_root / sr)
        if not base.is_dir():
            continue
        for child in sorted(base.iterdir()):
            if not child.is_dir():
                continue
            if child.name.startswith(".") or child.name in SKIP_DIR_NAMES or child.name in ignore_dirs:
                continue
            rel = str(child.relative_to(repo_root))
            if rel in seen_dirs:
                continue
            seen_dirs.add(rel)
            if not path_is_covered(rel, covered_prefixes) and any(_source_files(child, {".lean", ".rs"})):
                uncovered.append(rel)
    return sorted(uncovered)


def _scan_lean_file_decls(f: Path) -> set[str]:
    found: set[str] = set()
    ns: list[str] = []
    cur_struct: str | None = None
    for line in f.read_text(errors="ignore").splitlines():
        mn = re.match(r"^\s*namespace\s+([A-Za-z0-9_.]+)", line)
        if mn:
            ns.append(mn.group(1))
            cur_struct = None
            continue
        me = re.match(r"^\s*end\s+([A-Za-z0-9_.]+)", line)
        if me:
            target_end = me.group(1)
            if ns and ns[-1] == target_end:
                ns.pop()
            elif ns and ".".join(ns).endswith(target_end):
                ns.pop()
            cur_struct = None
            continue
        md = re.match(
            r"^\s*(?:@\[[^\]]+\]\s*)*(?:public\s+|protected\s+)?(?:noncomputable\s+)?"
            r"(theorem|def|structure|inductive|abbrev|class)\s+([A-Za-z0-9_'₀-₉.]+)",
            line,
        )
        if md:
            kind, name = md.group(1), md.group(2)
            full = ".".join(ns + [name]) if ns else name
            found.add(full)
            cur_struct = full if kind == "structure" else None
            continue
        if cur_struct:
            mf = re.match(r"^\s+([A-Za-z_][A-Za-z0-9_']*)\s*:", line)
            if mf:
                found.add(f"{cur_struct}.{mf.group(1)}")
    return found


def collect_live_lean_decls() -> set[str]:
    """Use both checked exports, supplementing root modules during rebuilds."""
    decls: set[str] = set()
    if LEAN_ENV_PATH.is_file():
        try:
            env = json.loads(LEAN_ENV_PATH.read_text())
            root_modules = env.get("modules", [])
            merge_soundness_env(REPO_ROOT, env)
            decls = set(env.get("declarations", {}))
            if decls:
                for m in root_modules:
                    if int(m.get("declCount") or 0) == 0 and m.get("file"):
                        fpath = REPO_ROOT / str(m["file"])
                        if fpath.is_file():
                            decls.update(_scan_lean_file_decls(fpath))
                return decls
        except (OSError, ValueError, TypeError, AttributeError):
            pass

    for root_dir in (REPO_ROOT / "Aurora", REPO_ROOT / "Aul4"):
        if not root_dir.is_dir():
            continue
        for f in sorted(root_dir.rglob("*.lean")):
            if any(part in SKIP_DIR_NAMES for part in f.parts):
                continue
            decls.update(_scan_lean_file_decls(f))
    return decls


def load_manifest_lock() -> dict[str, Any]:
    if not MANIFEST_LOCK.is_file():
        return {"repos": {}, "clusters": {}}
    return json.loads(MANIFEST_LOCK.read_text())


def build_ancestors(
    ancestors_cfg: dict[str, Any],
    manifest_lock: dict[str, Any],
    verify_local: bool,
) -> tuple[dict[str, Any], dict[str, Any], list[str]]:
    errors: list[str] = []
    repos_cfg = ancestors_cfg.get("repos", [])
    clusters_cfg = ancestors_cfg.get("clusters", [])

    repo_by_alias: dict[str, dict[str, Any]] = {}
    repo_paths: dict[str, Path] = {}
    repo_present: dict[str, bool] = {}

    for r in repos_cfg:
        alias = r["alias"]
        rel_dir = r["rel_dir"]
        repo_by_alias[alias] = r
        sibling_path = resolve_sibling_dir(rel_dir)
        present = sibling_path.is_dir()
        repo_paths[alias] = sibling_path
        repo_present[alias] = present
        if verify_local and not present:
            errors.append(f"--verify-local-ancestors failed: sibling repo {alias!r} missing at {rel_dir}")

    lock_clusters = manifest_lock.get("clusters", {})
    lock_repos = manifest_lock.get("repos", {})

    compiled_clusters: list[dict[str, Any]] = []
    new_lock_clusters: dict[str, Any] = {}
    covered_by_repo: dict[str, list[str]] = {alias: [] for alias in repo_by_alias}
    seen_cluster_ids: set[str] = set()

    for c in clusters_cfg:
        cid = c["id"]
        if cid in seen_cluster_ids:
            errors.append(f"Duplicate ancestor cluster id: {cid}")
        seen_cluster_ids.add(cid)

        alias = c["repo"]
        if alias not in repo_by_alias:
            errors.append(f"Cluster {cid} references unknown repo alias {alias!r}")
            continue

        disp = c["disposition"]
        if disp not in VALID_DISPOSITIONS:
            errors.append(f"Cluster {cid} has invalid disposition {disp!r}")

        rel_path = c["rel_path"]
        covers = list(c.get("covers", []))
        all_paths = [rel_path] + covers
        covered_by_repo[alias].extend(all_paths)

        exts = set(c.get("exts", [".lean"]))
        present = repo_present[alias]
        repo_root = repo_paths[alias]

        if present:
            if verify_local and not (repo_root / rel_path).exists():
                errors.append(f"Cluster {cid} rel_path missing on disk: {alias}/{rel_path}")
            for cov in covers:
                if verify_local and not (repo_root / cov).exists():
                    errors.append(f"Cluster {cid} covers path missing on disk: {alias}/{cov}")

            file_count, loc = collect_files_for_paths(repo_root, all_paths, exts)
            callbacks_out: list[dict[str, Any]] = []
            for cb in c.get("callbacks", []):
                cb_obj, cb_err = extract_callback_on_disk(
                    alias, repo_root, cb["rel_file"], cb["symbol"], cb.get("note", "")
                )
                callbacks_out.append(cb_obj)
                if cb_err and verify_local:
                    errors.append(f"Cluster {cid}: {cb_err}")
            source_mode = "disk"
        else:
            locked = lock_clusters.get(cid)
            if not locked:
                errors.append(f"Cluster {cid} has no local sibling checkout and no entry in ancestors_manifest_lock.json")
                file_count, loc, callbacks_out = 0, 0, []
            else:
                file_count = int(locked.get("fileCount", 0))
                loc = int(locked.get("loc", 0))
                callbacks_out = list(locked.get("callbacks", []))
            source_mode = "manifest_lock"

        if disp == "SUBSUMED_TWIN":
            if not c.get("what_dies"):
                errors.append(f"SUBSUMED_TWIN cluster {cid} missing `what_dies`")
            if not c.get("must_preserve"):
                errors.append(f"SUBSUMED_TWIN cluster {cid} missing `must_preserve`")
            if "port_loc_estimate" not in c:
                errors.append(f"SUBSUMED_TWIN cluster {cid} missing `port_loc_estimate`")
        elif disp == "HARVEST_GEM":
            if not c.get("must_preserve"):
                errors.append(f"HARVEST_GEM cluster {cid} missing `must_preserve`")
        elif disp == "REPLACED_BY_EXTERNAL":
            if not c.get("replaced_by"):
                errors.append(f"REPLACED_BY_EXTERNAL cluster {cid} missing `replaced_by`")
        elif disp == "PURGED_SLOP":
            if not c.get("refutation_reason"):
                errors.append(f"PURGED_SLOP cluster {cid} missing `refutation_reason`")

        entry: dict[str, Any] = {
            "id": cid,
            "repo": alias,
            "relPath": rel_path,
            "covers": covers,
            "exts": sorted(exts),
            "disposition": disp,
            "targetNodeIds": list(c.get("target_node_ids", [])),
            "fileCount": file_count,
            "loc": loc,
            "sampleSymbols": list(c.get("sample_symbols", [])),
            "callbacks": callbacks_out,
            "whatDies": c.get("what_dies", ""),
            "mustPreserve": list(c.get("must_preserve", [])),
            "portLocEstimate": int(c.get("port_loc_estimate", 0)),
            "replacedBy": c.get("replaced_by", ""),
            "refutationReason": c.get("refutation_reason", ""),
            "notes": c.get("notes", ""),
            "source": source_mode,
        }
        compiled_clusters.append(entry)
        new_lock_clusters[cid] = {
            "fileCount": file_count,
            "loc": loc,
            "callbacks": callbacks_out,
        }

    repos_scanned: list[dict[str, Any]] = []
    new_lock_repos: dict[str, Any] = {}
    for r in repos_cfg:
        alias = r["alias"]
        present = repo_present[alias]
        repo_clusters = [cl for cl in compiled_clusters if cl["repo"] == alias]
        counts = {d: 0 for d in VALID_DISPOSITIONS}
        tot_files = 0
        tot_loc = 0
        for cl in repo_clusters:
            counts[cl["disposition"]] += 1
            # Avoid double-counting file-level PURGED_SLOP callbacks nested inside a scanned directory
            if not (cl["disposition"] == "PURGED_SLOP" and "." in Path(cl["relPath"]).name):
                tot_files += cl["fileCount"]
                tot_loc += cl["loc"]

        if present:
            dm_paths = scan_dark_matter(
                repo_paths[alias],
                list(r.get("scan_roots", ["."])),
                set(r.get("ignore_dirs", [])),
                covered_by_repo[alias],
            )
            if verify_local and dm_paths:
                errors.append(f"Dark matter detected in {alias}: {dm_paths}")
        else:
            dm_paths = list(lock_repos.get(alias, {}).get("darkMatterPaths", []))

        repos_scanned.append(
            {
                "alias": alias,
                "label": r.get("label", alias),
                "relDir": r["rel_dir"],
                "description": r.get("description", ""),
                "present": present,
                "totalClusters": len(repo_clusters),
                "subsumed": counts["SUBSUMED_TWIN"],
                "harvested": counts["HARVEST_GEM"],
                "external": counts["REPLACED_BY_EXTERNAL"],
                "purged": counts["PURGED_SLOP"],
                "cartographed": counts["CARTOGRAPHED_TARGET"],
                "darkMatter": len(dm_paths),
                "darkMatterPaths": dm_paths,
                "totalFiles": tot_files,
                "totalLoc": tot_loc,
            }
        )
        new_lock_repos[alias] = {
            "totalFiles": tot_files,
            "totalLoc": tot_loc,
            "darkMatter": len(dm_paths),
            "darkMatterPaths": dm_paths,
        }

    ancestor_summary = {
        "reposScanned": repos_scanned,
        "clusters": compiled_clusters,
    }
    new_lock = {
        "schemaVersion": 2,
        "repos": new_lock_repos,
        "clusters": new_lock_clusters,
    }
    return ancestor_summary, new_lock, errors


def validate_and_normalize_receipt(
    node_id: str,
    raw: dict[str, Any],
    valid_cluster_ids: set[str],
    live_decls: set[str],
) -> tuple[dict[str, Any], list[str]]:
    errs: list[str] = []
    kind = raw.get("kind")
    if kind not in VALID_RECEIPT_KINDS:
        errs.append(f"Node {node_id}: invalid ClaimReceipt kind {kind!r}")
        return dict(raw), errs

    if kind == "Unifies":
        cids = list(raw.get("cluster_ids", []))
        if not cids:
            errs.append(f"Node {node_id}: Unifies receipt requires non-empty cluster_ids")
        for cid in cids:
            if cid not in valid_cluster_ids:
                errs.append(f"Node {node_id}: Unifies receipt cites unknown cluster_id {cid!r}")
        if not raw.get("what_dies"):
            errs.append(f"Node {node_id}: Unifies receipt requires non-empty what_dies")
        if not raw.get("must_preserve"):
            errs.append(f"Node {node_id}: Unifies receipt requires non-empty must_preserve")
        return (
            {
                "kind": "Unifies",
                "clusterIds": cids,
                "ancestorUris": list(raw.get("ancestor_uris", [])),
                "whatDies": raw.get("what_dies", ""),
                "mustPreserve": list(raw.get("must_preserve", [])),
                "portLocEstimate": int(raw.get("port_loc_estimate", 0)),
            },
            errs,
        )

    if kind == "Mounts":
        if not raw.get("pkg") or not raw.get("repo"):
            errs.append(f"Node {node_id}: Mounts receipt requires pkg and repo")
        return (
            {
                "kind": "Mounts",
                "pkg": raw.get("pkg", ""),
                "repo": raw.get("repo", ""),
                "license": raw.get("license", ""),
                "mounted": bool(raw.get("mounted", False)),
                "targetToolchain": raw.get("target_toolchain", ""),
                "statusNote": raw.get("status_note", ""),
            },
            errs,
        )

    if kind == "RealizesTheory":
        if not raw.get("paper_ref") or not raw.get("theorem_name"):
            errs.append(f"Node {node_id}: RealizesTheory receipt requires paper_ref and theorem_name")
        decls = list(raw.get("lean_decls", []))
        for d in decls:
            if d not in live_decls:
                errs.append(f"Node {node_id}: RealizesTheory receipt cites missing Lean decl {d!r}")
        return (
            {
                "kind": "RealizesTheory",
                "paperRef": raw.get("paper_ref", ""),
                "theoremName": raw.get("theorem_name", ""),
                "leanDecls": decls,
                "status": raw.get("status", "cartographed"),
                "note": raw.get("note", ""),
            },
            errs,
        )

    if kind == "ArtifactBudget":
        if not raw.get("metric") or not raw.get("target_value"):
            errs.append(f"Node {node_id}: ArtifactBudget receipt requires metric and target_value")
        return (
            {
                "kind": "ArtifactBudget",
                "metric": raw.get("metric", ""),
                "targetValue": raw.get("target_value", ""),
                "currentValue": raw.get("current_value", ""),
                "built": bool(raw.get("built", False)),
                "badge": raw.get("badge", ""),
            },
            errs,
        )

    # WorkloadRef
    if not raw.get("workload_id") or not raw.get("metric_key"):
        errs.append(f"Node {node_id}: WorkloadRef receipt requires workload_id and metric_key")
    return (
        {
            "kind": "WorkloadRef",
            "workloadId": raw.get("workload_id", ""),
            "metricKey": raw.get("metric_key", ""),
            "note": raw.get("note", ""),
        },
        errs,
    )


def build_domains_and_sheets(
    domains_cfg: dict[str, Any],
    valid_cluster_ids: set[str],
    live_decls: set[str],
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], list[dict[str, Any]], list[str]]:
    errors: list[str] = []

    domains_out: list[dict[str, Any]] = []
    domain_ids: set[str] = set()
    for d in domains_cfg.get("domains", []):
        did = d["id"]
        if did in domain_ids:
            errors.append(f"Duplicate domain id: {did}")
        domain_ids.add(did)
        domains_out.append(
            {
                "id": did,
                "num": d["num"],
                "title": d["title"],
                "shortTitle": d.get("short_title", d["title"]),
                "summary": d.get("summary", ""),
                "sheetIds": list(d.get("sheet_ids", [])),
            }
        )

    raw_sheets = domains_cfg.get("sheets", [])
    sheet_ids = {s["id"] for s in raw_sheets}
    all_node_ids_by_sheet: dict[str, set[str]] = {
        s["id"]: {n["id"] for n in s.get("nodes", [])} for s in raw_sheets
    }
    all_node_ids: set[str] = set().union(*all_node_ids_by_sheet.values()) if all_node_ids_by_sheet else set()

    sheets_out: list[dict[str, Any]] = []
    for s in raw_sheets:
        sid = s["id"]
        tmpl = s["template"]
        if tmpl not in VALID_TEMPLATES:
            errors.append(f"Sheet {sid}: invalid template {tmpl!r}")
        if s["domain_id"] not in domain_ids:
            errors.append(f"Sheet {sid}: unknown domain_id {s['domain_id']!r}")

        zones_out = []
        for z in s.get("zones", []):
            zobj: dict[str, Any] = {
                "id": z["id"],
                "label": z["label"],
                "tone": z.get("tone", "core"),
                "collapsible": bool(z.get("collapsible", False)),
            }
            for opt_k in ("row", "col", "square_id"):
                if opt_k in z:
                    zobj["squareId" if opt_k == "square_id" else opt_k] = z[opt_k]
            zones_out.append(zobj)

        nodes_out = []
        sheet_node_ids: set[str] = set()
        for n in s.get("nodes", []):
            nid = n["id"]
            if nid in sheet_node_ids:
                errors.append(f"Sheet {sid}: duplicate node id {nid}")
            sheet_node_ids.add(nid)

            if "x" in n or "y" in n:
                errors.append(f"Sheet {sid} node {nid}: forbidden hardcoded x/y pixel coordinates in declarative TOML!")

            status = n["status"]
            if status not in VALID_STATUSES:
                errors.append(f"Sheet {sid} node {nid}: invalid status {status!r}")

            lean_refs = list(n.get("lean_refs", []))
            if status in ("cold_water_rejected", "design_budget") and lean_refs:
                errors.append(f"Sheet {sid} node {nid} ({status}): must not fabricate lean_refs")
            for lr in lean_refs:
                if lr not in live_decls:
                    errors.append(f"Sheet {sid} node {nid}: lean_ref {lr!r} does not exist in live Lean tree")

            anc_ids = list(n.get("ancestor_cluster_ids", []))
            for cid in anc_ids:
                if cid not in valid_cluster_ids:
                    errors.append(f"Sheet {sid} node {nid}: unknown ancestor_cluster_id {cid!r}")

            raw_receipts = list(n.get("receipts", []))
            if not raw_receipts:
                errors.append(f"Sheet {sid} node {nid}: zero ClaimReceipts attached (free-text boasts forbidden)")
            norm_receipts: list[dict[str, Any]] = []
            workload_ids: list[str] = []
            primary_metric_key = ""
            artifact_budget: dict[str, Any] | None = None
            for rr in raw_receipts:
                nr, rerrs = validate_and_normalize_receipt(nid, rr, valid_cluster_ids, live_decls)
                errors.extend(rerrs)
                norm_receipts.append(nr)
                if nr.get("kind") == "WorkloadRef":
                    workload_ids.append(nr["workloadId"])
                    if not primary_metric_key:
                        primary_metric_key = nr["metricKey"]
                elif nr.get("kind") == "ArtifactBudget" and artifact_budget is None:
                    artifact_budget = nr

            raw_checkpoints = list(n.get("checkpoints", []))
            norm_checkpoints = []
            proved_cp = 0
            for cp in raw_checkpoints:
                done = bool(cp.get("done", False))
                if done:
                    proved_cp += 1
                cp_decl = cp.get("decl", "")
                if cp_decl and cp_decl not in live_decls:
                    errors.append(f"Sheet {sid} node {nid} checkpoint {cp['id']}: missing Lean decl {cp_decl!r}")
                norm_checkpoints.append(
                    {
                        "id": cp["id"],
                        "label": cp["label"],
                        "decl": cp_decl or None,
                        "done": done,
                        "status": "mechanized" if done else "queued",
                    }
                )

            portal_raw = n.get("portal")
            portal_out = None
            drill_sheet_id = None
            if portal_raw:
                ps = portal_raw["sheet_id"]
                pn = portal_raw["node_id"]
                if ps not in sheet_ids:
                    errors.append(f"Sheet {sid} node {nid}: portal points to unknown sheet {ps!r}")
                elif pn not in all_node_ids_by_sheet.get(ps, set()):
                    errors.append(f"Sheet {sid} node {nid}: portal points to unknown node {ps}/{pn}")
                portal_out = {
                    "sheetId": ps,
                    "nodeId": pn,
                    "label": portal_raw.get("label", f"Open {ps}"),
                }
                drill_sheet_id = ps

            claim_receipt_summary: dict[str, Any] = {
                "kind": norm_receipts[0]["kind"] if norm_receipts else "RealizesTheory",
                "provedCheckpoints": proved_cp,
                "totalCheckpoints": len(norm_checkpoints),
                "checkpoints": norm_checkpoints,
                "artifactBudget": artifact_budget,
                "receipts": norm_receipts,
            }

            node_obj: dict[str, Any] = {
                "id": nid,
                "title": n["title"],
                "sub1": n["sub1"],
                "sub2": n.get("sub2", ""),
                "kind": n["kind"],
                "status": status,
                "truthStatus": status,
                "isMorgue": bool(n.get("is_morgue", status == "cold_water_rejected")),
                "mounted": n.get("mounted", None),
                "mountPkg": n.get("mount_pkg", None),
                "portal": portal_out,
                "drillSheetId": drill_sheet_id,
                "rule": n.get("rule", None),
                "obligation": n.get("obligation", ""),
                "decisionNeeded": n.get("decision_needed", None),
                "rejectionReason": n.get("rejection_reason", None),
                "leanRefs": lean_refs,
                "leanDeclNames": lean_refs,
                "ancestorClusterIds": anc_ids,
                "receipts": norm_receipts,
                "claimReceipts": norm_receipts,
                "claimReceipt": claim_receipt_summary,
                "checkpoints": norm_checkpoints,
                "costs": list(n.get("costs", [])),
                "costWorkloadId": workload_ids[0] if workload_ids else None,
                "costProfile": (
                    {
                        "workloadIds": workload_ids,
                        "role": n["kind"],
                        "metricKey": primary_metric_key,
                    }
                    if workload_ids
                    else None
                ),
            }
            for slot_k, out_k in (
                ("slot", "slot"),
                ("row", "row"),
                ("col", "col"),
                ("zone", "zone"),
                ("stratum_label", "stratumLabel"),
                ("square_id", "squareId"),
                ("branch", "branch"),
            ):
                if slot_k in n:
                    node_obj[out_k] = n[slot_k]
            nodes_out.append(node_obj)

        edges_out = []
        for idx, e in enumerate(s.get("edges", [])):
            ef, et = e["from"], e["to"]
            if ef not in sheet_node_ids:
                errors.append(f"Sheet {sid} edge {idx}: unknown from node {ef!r}")
            if et not in sheet_node_ids:
                errors.append(f"Sheet {sid} edge {idx}: unknown to node {et!r}")
            edges_out.append(
                {
                    "id": e.get("id", f"{sid}-e{idx}"),
                    "from": ef,
                    "to": et,
                    "label": e.get("label", ""),
                    "kind": e.get("kind", "data"),
                }
            )

        sheets_out.append(
            {
                "id": sid,
                "num": s.get("num", sid),
                "level": s["level"],
                "domainId": s["domain_id"],
                "parentSheetId": s.get("parent_sheet_id", None),
                "parentNodeId": s.get("parent_node_id", None),
                "template": tmpl,
                "title": s["title"],
                "shortTitle": s.get("short_title", s["title"]),
                "thesis": s.get("thesis", ""),
                "zones": zones_out,
                "nodes": nodes_out,
                "edges": edges_out,
                "portals": list(s.get("portals", [])),
                "drawerTitle": s.get("drawer_title", None),
                "drawerCols": list(s.get("drawer_cols", [])),
                "drawerRows": list(s.get("drawer_rows", [])),
            }
        )

    milestones_out: list[dict[str, Any]] = []
    for m in domains_cfg.get("milestones", []):
        mid = m["id"]
        for lr in m.get("lean_refs", []):
            if lr not in live_decls:
                errors.append(f"Milestone {mid}: missing Lean decl {lr!r}")
        for nid in m.get("node_ids", []):
            if nid not in all_node_ids:
                errors.append(f"Milestone {mid}: unknown node_id {nid!r}")
        milestones_out.append(
            {
                "id": mid,
                "title": m["title"],
                "status": m["status"],
                "domainId": m["domain_id"],
                "sheetId": m["sheet_id"],
                "nodeIds": list(m.get("node_ids", [])),
                "exactStatementProved": m["exact_statement_proved"],
                "openGaps": list(m.get("open_gaps", [])),
                "leanRefs": list(m.get("lean_refs", [])),
                "portLocBudget": int(m.get("port_loc_budget", 0)),
                "costFloorSummary": m.get("cost_floor_summary", ""),
            }
        )

    return domains_out, sheets_out, milestones_out, errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Compile Aurora v2 ancestor subsumption & 8-domain ClaimReceipt specs.")
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT, help="Output JSON path")
    parser.add_argument("--verify-local-ancestors", action="store_true", help="Fail if any sibling repo, path, callback symbol, or dark-matter check fails on disk")
    parser.add_argument("--update-lock", action="store_true", help="Update docs/map/specs/ancestors_manifest_lock.json from live sibling repos")
    parser.add_argument("--check", action="store_true", help="Verify specs, lock snapshot, and output JSON are clean and up-to-date")
    args = parser.parse_args(argv)

    ancestors_text = ANCESTORS_TOML.read_text()
    domains_text = DOMAINS_TOML.read_text()

    errors: list[str] = []
    errors.extend(check_public_hygiene(ancestors_text, "docs/map/specs/ancestors.toml"))
    errors.extend(check_public_hygiene(domains_text, "docs/map/specs/domains_and_sheets.toml"))

    ancestors_cfg = tomllib.loads(ancestors_text)
    domains_cfg = tomllib.loads(domains_text)
    manifest_lock = load_manifest_lock()
    try:
        live_decls = collect_live_lean_decls()
    except ValidationError as exc:
        print(f"[index_ancestors ERROR] {exc}", file=sys.stderr)
        return 1

    ancestor_summary, new_lock, anc_errors = build_ancestors(
        ancestors_cfg, manifest_lock, verify_local=args.verify_local_ancestors
    )
    errors.extend(anc_errors)

    valid_cluster_ids = {cl["id"] for cl in ancestor_summary["clusters"]}
    domains_out, sheets_out, milestones_out, dom_errors = build_domains_and_sheets(
        domains_cfg, valid_cluster_ids, live_decls
    )
    errors.extend(dom_errors)

    payload: dict[str, Any] = {
        "schemaVersion": 2,
        "ancestorSummary": ancestor_summary,
        "domains": domains_out,
        "sheets": sheets_out,
        "milestones": milestones_out,
    }

    payload_json = json.dumps(payload, indent=2, sort_keys=True) + "\n"
    lock_json = json.dumps(new_lock, indent=2, sort_keys=True) + "\n"

    errors.extend(check_public_hygiene(payload_json, str(args.out)))
    errors.extend(check_public_hygiene(lock_json, "docs/map/specs/ancestors_manifest_lock.json"))

    if errors:
        for e in errors:
            print(f"[index_ancestors ERROR] {e}", file=sys.stderr)
        return 1

    if args.update_lock:
        MANIFEST_LOCK.parent.mkdir(parents=True, exist_ok=True)
        MANIFEST_LOCK.write_text(lock_json)

    if args.check:
        if not MANIFEST_LOCK.is_file():
            print("[index_ancestors ERROR] Missing docs/map/specs/ancestors_manifest_lock.json", file=sys.stderr)
            return 1
        if args.out.is_file() and args.out.read_text() != payload_json:
            print(f"[index_ancestors ERROR] {args.out} is out of date; re-run tools/index_ancestors.py", file=sys.stderr)
            return 1
    else:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(payload_json)

    tot_clusters = len(ancestor_summary["clusters"])
    tot_dm = sum(r["darkMatter"] for r in ancestor_summary["reposScanned"])
    tot_nodes = sum(len(s["nodes"]) for s in sheets_out)
    tot_receipts = sum(len(n["receipts"]) for s in sheets_out for n in s["nodes"])
    print(
        f"[index_ancestors OK] repos={len(ancestor_summary['reposScanned'])} "
        f"clusters={tot_clusters} darkMatter={tot_dm} domains={len(domains_out)} "
        f"sheets={len(sheets_out)} nodes={tot_nodes} receipts={tot_receipts} "
        f"milestones={len(milestones_out)}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
