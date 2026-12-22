#!/usr/bin/env python3
"""
`auroradoc` v2 — Compiler-Coupled Architectural HiGraph, First-Principles Cost-Floor,
and Ancestor Subsumption Workbench Orchestrator.

Pipeline (zero regex `.lean` scraping, zero hardcoded `(x, y)` coordinates, zero stubs):
  1. Ensure `build/auroradoc/lean_env.json` is fresh via `lake exe auroradoc-extract`
     (re-running automatically whenever any `.lean` file or `lakefile.lean` is newer).
  2. Run `tools/index_ancestors.py` -> `build/auroradoc/ancestors_and_claims.json`.
  3. Run `tools/auroradoc/validate.py` (exact declaration resolution, strength-grade honesty
     downgrade, lakefile mount verification, boast/hygiene firewall, and live repo audit)
     and `tools/auroradoc/layout_templates.py` (declarative slot templates, port-preserving
     rails, `derived_env_cone`, and mathematical `verify_map_geometry`).
  4. Render deterministic single-file zero-CDN `docs/map/walkthrough.html` via
     `tools/auroradoc/ui_template.render_auroradoc_html(payload)` and verify zero hygiene leaks.

Usage:
    python3 tools/build_walkthrough.py
    python3 tools/build_walkthrough.py --check
    python3 tools/build_walkthrough.py --check --strict-repo
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path
from typing import Any


REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "tools"))

from auroradoc.layout_templates import (  # noqa: E402
    GeometryVerificationError,
    compile_higraph_sheets,
    verify_map_geometry,
)
from auroradoc.telemetry import load_and_index_telemetry  # noqa: E402
from auroradoc.ui_template import render_auroradoc_html  # noqa: E402
from auroradoc.validate import (  # noqa: E402
    ValidationError,
    load_workdag,
    scan_text_for_hygiene_leaks,
    load_lint_findings,
    validate_and_enrich,
)


BUILD_DIR = REPO_ROOT / "build" / "auroradoc"
LEAN_ENV_PATH = BUILD_DIR / "lean_env.json"
# Written by `aurora-lint --json build/auroradoc/lint_findings.json` on a build host.
LINT_FINDINGS_PATH = BUILD_DIR / "lint_findings.json"
ANCESTORS_PATH = BUILD_DIR / "ancestors_and_claims.json"
INDEX_ANCESTORS_SCRIPT = REPO_ROOT / "tools" / "index_ancestors.py"
OUT_PATH = REPO_ROOT / "docs" / "map" / "walkthrough.html"


def _newest_lean_mtime() -> float:
    """Return newest modification timestamp across all Lean sources and `lakefile.lean`."""
    candidates: list[Path] = [
        REPO_ROOT / "Aurora.lean",
        REPO_ROOT / "Aul4.lean",
        REPO_ROOT / "lakefile.lean",
        REPO_ROOT / "lakefile.toml",
    ]
    for sub in ("Aurora", "Aul4"):
        base = REPO_ROOT / sub
        if base.exists():
            candidates.extend(base.rglob("*.lean"))
    newest = 0.0
    for p in candidates:
        if p.exists():
            mt = p.stat().st_mtime
            if mt > newest:
                newest = mt
    return newest


def ensure_lean_env(skip_extract: bool = False) -> dict[str, Any]:
    """Ensure `build/auroradoc/lean_env.json` exists and is fresher than every `.lean` source."""
    needs_run = not LEAN_ENV_PATH.exists()
    if not needs_run and not skip_extract:
        if _newest_lean_mtime() > LEAN_ENV_PATH.stat().st_mtime:
            needs_run = True

    if needs_run:
        if skip_extract:
            raise FileNotFoundError(
                f"{LEAN_ENV_PATH.relative_to(REPO_ROOT)} does not exist and --skip-extract was set."
            )
        rel_out = LEAN_ENV_PATH.relative_to(REPO_ROOT).as_posix()
        if sys.platform == "darwin":
            reason = (
                f"{rel_out} does not exist"
                if not LEAN_ENV_PATH.exists()
                else f"{rel_out} is older than one or more Lean source files"
            )
            raise RuntimeError(
                f"Refusing to run `lake exe auroradoc-extract` locally on macOS ({reason}). "
                f"Generate `{rel_out}` via `auroradoc-extract` on a remote Linux build node, "
                f"sync it back, and re-run `python3 tools/build_walkthrough.py --skip-extract`."
            )
        BUILD_DIR.mkdir(parents=True, exist_ok=True)
        cmd = ["lake", "exe", "auroradoc-extract", rel_out]
        print(f"[EXTRACT] Running: {' '.join(cmd)}", file=sys.stderr)
        subprocess.run(cmd, cwd=REPO_ROOT, check=True)

    return json.loads(LEAN_ENV_PATH.read_text(encoding="utf-8"))


def ensure_ancestors_and_claims(skip_ancestors: bool = False) -> dict[str, Any]:
    """Run `tools/index_ancestors.py` to refresh `build/auroradoc/ancestors_and_claims.json`."""
    if not skip_ancestors:
        if not INDEX_ANCESTORS_SCRIPT.exists():
            raise FileNotFoundError(
                f"{INDEX_ANCESTORS_SCRIPT.relative_to(REPO_ROOT)} does not exist."
            )
        BUILD_DIR.mkdir(parents=True, exist_ok=True)
        cmd = [sys.executable, str(INDEX_ANCESTORS_SCRIPT)]
        print(f"[INDEX]   Running: python3 {INDEX_ANCESTORS_SCRIPT.relative_to(REPO_ROOT)}", file=sys.stderr)
        subprocess.run(cmd, cwd=REPO_ROOT, check=True)

    if not ANCESTORS_PATH.exists():
        raise FileNotFoundError(
            f"{ANCESTORS_PATH.relative_to(REPO_ROOT)} does not exist."
        )
    return json.loads(ANCESTORS_PATH.read_text(encoding="utf-8"))


def compile_atlas_payload(
    lean_env: dict[str, Any],
    ancestors_data: dict[str, Any],
    strict_repo: bool = False,
) -> dict[str, Any]:
    """Validate, enrich, lay out, and geometry-verify the complete `CompiledAtlasPayload`."""
    _, workdag_map = load_workdag(REPO_ROOT)

    # 1. Ruthless compiler-coupled truth, mount, boast, & hygiene validation
    domains, enriched_sheet_specs, validation_report = validate_and_enrich(
        REPO_ROOT,
        lean_env,
        ancestors_data,
        strict_repo=strict_repo,
        lint_findings=load_lint_findings(LINT_FINDINGS_PATH),
    )

    # 2. Deterministic zero-overlap geometric slot-template compilation + port rails + derived cone
    sheets = compile_higraph_sheets(
        enriched_sheet_specs,
        lean_env,
        workdag_map=workdag_map,
    )
    geom_report = verify_map_geometry(sheets)

    # Ensure `derived_env_cone` sheet is registered in a domain for sidebar navigation
    derived_sheets = [s for s in sheets if s.get("template") == "derived_env_cone"]
    all_dom_sids = {sid for d in domains for sid in (d.get("sheetIds") or [])}
    for ds in derived_sheets:
        if ds["id"] not in all_dom_sids:
            domains.append(
                {
                    "id": ds.get("domainId") or "derived-cone",
                    "num": str(len(domains) + 1),
                    "title": "Compiler-Derived Module & Constant Cone",
                    "shortTitle": "Derived Env Cone",
                    "summary": "100% auto-generated topological import DAG and cross-module `usedConsts` dependency graph from Lean Environment.",
                    "sheetIds": [ds["id"]],
                }
            )

    # Enrich module records with WORKDAG metadata deterministically
    enriched_modules: list[dict[str, Any]] = []
    for m in sorted(lean_env.get("modules") or [], key=lambda x: str(x.get("module") or "")):
        rec = dict(m)
        wd = workdag_map.get(str(rec.get("file") or ""))
        if wd:
            rec["workdagNodeId"] = wd["nodeId"]
            rec["workdagStage"] = wd["stage"]
            rec["workdagSummary"] = wd["summary"]
        enriched_modules.append(rec)

    decls = lean_env.get("declarations") or {}
    cost_catalog = lean_env.get("costCatalog") or {"hardwareProfiles": [], "workloads": []}
    soundcalc_catalog = lean_env.get("soundcalcCatalog")
    telemetry = load_and_index_telemetry(BUILD_DIR, lean_env)
    ancestor_summary = ancestors_data.get("ancestorSummary") or {"reposScanned": [], "clusters": []}
    milestones = list(ancestors_data.get("milestones") or [])

    repos_scanned = ancestor_summary.get("reposScanned") or []
    clusters = ancestor_summary.get("clusters") or []

    total_loc = sum(int(m.get("lines") or 0) for m in enriched_modules)
    total_thms = sum(int(m.get("thmCount") or 0) for m in enriched_modules)
    verified_exec = sum(int(m.get("verifiedExecCount") or 0) for m in enriched_modules)
    verified_sound = sum(int(m.get("verifiedSoundCount") or 0) for m in enriched_modules)
    dark_matter = sum(int(r.get("darkMatter") or 0) for r in repos_scanned)
    node_count = sum(len(s.get("nodes") or []) for s in sheets)

    tel_sc = telemetry["soundcalc"]
    tel_la = telemetry["leanAudit"]
    tel_pbt = telemetry["pbt"]
    tel_diffo = telemetry["diffo"]
    tel_pmu = telemetry["pmu"]

    payload: dict[str, Any] = {
        "meta": {
            "leanVersion": lean_env.get("leanVersion") or "4.37.1",
            "roots": list(lean_env.get("roots") or []),
            "generatedAt": None,  # Deterministic output — zero wall-clock timestamps
            "stats": {
                "moduleCount": len(enriched_modules),
                "totalLoc": total_loc,
                "declCount": len(decls),
                "totalDecls": len(decls),
                "thmCount": total_thms,
                "totalThms": total_thms,
                "verifiedExecCount": verified_exec,
                "verifiedSoundCount": verified_sound,
                "sheetCount": len(sheets),
                "domainCount": len(domains),
                "nodeCount": node_count,
                "ancestorClusters": len(clusters),
                "ancestorDarkMatter": dark_matter,
                "darkMatterCount": dark_matter,
                "downgradedCount": len(validation_report.get("downgradedNodes") or []),
                "unmountedCount": len(validation_report.get("unmountedTargets") or []),
                "repoAuditCount": len(validation_report.get("repoAuditFindings") or []),
                "geometryOverlaps": geom_report["overlaps"],
                "soundcalcProfiles": len(tel_sc.get("profiles") or []),
                "auditFindings": int(tel_la.get("findingsTotal") or len(tel_la.get("findings") or [])),
                "auditP0": int(tel_la.get("p0Count") or 0),
                "auditWallpaper": int(tel_la.get("wallpaperCount") or 0),
                "auditMutantKillPct": tel_la.get("mutation", {}).get("killRatePct", 0),
                "pbtPropertiesPassed": int(tel_pbt.get("propertiesPassed") or 0),
                "pbtPropertiesTotal": int(tel_pbt.get("propertiesTotal") or 0),
                "pbtPlantedKilled": int(tel_pbt.get("plantedKilled") or 0),
                "pbtPlantedTotal": int(tel_pbt.get("plantedTotal") or 0),
                "diffoChecksPassed": int(tel_diffo.get("checksPassed") or 0),
                "diffoChecksTotal": int(tel_diffo.get("checksTotal") or 0),
                "diffoMutantKillPct": tel_diffo.get("mutation", {}).get("killRatePct", 0),
                "pmuKernels": len(tel_pmu.get("kernels") or []),
                "pmuArchProfile": tel_pmu.get("archProfile") or "",
            },
        },
        "domains": domains,
        "sheets": sheets,
        "milestones": milestones,
        "modules": enriched_modules,
        "declarations": decls,
        "costCatalog": cost_catalog,
        "soundcalcCatalog": soundcalc_catalog,
        "telemetry": telemetry,
        "ancestorSummary": ancestor_summary,
        "validationReport": validation_report,
        "repoAuditFindings": validation_report.get("repoAuditFindings") or [],
        "geometryReport": geom_report,
    }
    return payload


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Build deterministic docs/map/walkthrough.html via auroradoc v2 pipeline."
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Run all validation & geometry gates and verify docs/map/walkthrough.html is byte-identical without writing.",
    )
    parser.add_argument(
        "--strict-repo",
        action="store_true",
        help="Promote live repo-state audit findings (orphan .lean files, unreachable modules, doc drift) to hard errors.",
    )
    parser.add_argument(
        "--skip-extract",
        action="store_true",
        help="Use existing build/auroradoc/lean_env.json without invoking `lake exe auroradoc-extract`.",
    )
    parser.add_argument(
        "--skip-ancestors",
        action="store_true",
        help="Use existing build/auroradoc/ancestors_and_claims.json without invoking `tools/index_ancestors.py`.",
    )
    parser.add_argument(
        "--dump-payload",
        type=Path,
        default=None,
        help="Optional path to dump the compiled CompiledAtlasPayload JSON.",
    )
    args = parser.parse_args(argv)

    try:
        lean_env = ensure_lean_env(skip_extract=args.skip_extract)
        ancestors_data = ensure_ancestors_and_claims(skip_ancestors=args.skip_ancestors)
        payload = compile_atlas_payload(lean_env, ancestors_data, strict_repo=args.strict_repo)
        html_out = render_auroradoc_html(payload)

        # Final hygiene leak scan over rendered HTML
        html_leaks = scan_text_for_hygiene_leaks(html_out, "docs/map/walkthrough.html")
        if html_leaks:
            raise ValidationError(html_leaks)
    except (
        ValidationError,
        GeometryVerificationError,
        FileNotFoundError,
        RuntimeError,
        subprocess.CalledProcessError,
    ) as exc:
        print(f"[FAIL] {exc}", file=sys.stderr)
        return 1

    if args.dump_payload is not None:
        args.dump_payload.parent.mkdir(parents=True, exist_ok=True)
        args.dump_payload.write_text(
            json.dumps(payload, indent=2, ensure_ascii=False), encoding="utf-8"
        )

    stats = payload["meta"]["stats"]
    geom = payload["geometryReport"]
    audit_cnt = stats["repoAuditCount"]
    audit_note = f", {audit_cnt} repoAuditFindings" if audit_cnt else ""

    if args.check:
        if not OUT_PATH.exists():
            print(f"[FAIL] {OUT_PATH.relative_to(REPO_ROOT)} does not exist.", file=sys.stderr)
            return 1
        existing = OUT_PATH.read_text(encoding="utf-8")
        if existing != html_out:
            print(
                f"[FAIL] {OUT_PATH.relative_to(REPO_ROOT)} is out of date; re-run `python3 tools/build_walkthrough.py`.",
                file=sys.stderr,
            )
            return 1
        print(
            f"[OK] {OUT_PATH.relative_to(REPO_ROOT)} is fresh & verified "
            f"({stats['moduleCount']} modules, {stats['declCount']} decls, "
            f"{geom['sheetCount']} sheets, {geom['totalNodes']} nodes, {geom['totalPorts']} rail ports, "
            f"{geom['overlaps']} overlaps, {len(html_out):,} bytes{audit_note})."
        )
        return 0

    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUT_PATH.write_text(html_out, encoding="utf-8")
    print(
        f"[WROTE] {OUT_PATH.relative_to(REPO_ROOT)} "
        f"({stats['moduleCount']} modules, {stats['totalLoc']:,} LoC, {stats['declCount']} decls, "
        f"{geom['sheetCount']} zero-overlap sheets, {geom['totalNodes']} nodes, {geom['totalPorts']} rail ports, "
        f"{len(html_out):,} bytes{audit_note})."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
