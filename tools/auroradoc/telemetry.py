"""
`auroradoc` v2.1 — Deterministic Verification & Compiler-Telemetry Loader & Indexer.

Gracefully loads optional telemetry artifacts from `build/auroradoc/`:
  - `lean_audit.json`      (`lean-audit v0.5.0`: findings, `O(N^k)` costs, kernel heartbeats,
                            `--bisect-hotspots` `unfoldedDefs`, `--compiled` evidence, `--mutate`)
  - `soundcalcCatalog`     (inside `lean_env.json` from `Aurora.Proof.Soundcalc`)
  - `pbt_report.json`      (`aurora-pbt`: constrained inductive PBT + shrunk planted-conjecture kills)
  - `diffo_report.json`    (`Diffo`: 7-check anti-masking differential audit + blinded mutant kill rate)
  - `pmu_calibration.json` (`tools/calibrate_pmu.py`: hardware PMU `WorkSlop` / `PerOpSlop` vs `CostModel`)

All outputs are strictly deterministic (sorted keys, zero wall-clock timestamps injected) and
scanned through `scan_text_for_hygiene_leaks` so zero forbidden internal tokens can enter
`CompiledAtlasPayload` or `docs/map/walkthrough.html`.
"""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

from auroradoc.validate import ValidationError, scan_text_for_hygiene_leaks


_AUX_SUFFIX_RE = re.compile(
    r"(?:\._redArg|\._cstage\d+|\._proof_\d+|\._lambda_\d+|\._closed_\d+|\._unsafe_rec|\._rarg)+$"
)


def _norm_name(raw: Any) -> str:
    """Normalize a Lean Name serialized as string (or legacy structure) to dotted string."""
    if raw is None:
        return ""
    if isinstance(raw, str):
        return raw.strip()
    if isinstance(raw, list):
        return ".".join(str(x) for x in raw if x is not None)
    return str(raw).strip()


def _base_decl_name(name: str, known_decls: set[str]) -> str:
    """Map auxiliary IR/proof helper names back to their owning declaration if present."""
    if not name:
        return ""
    if name in known_decls:
        return name
    stripped = _AUX_SUFFIX_RE.sub("", name)
    if stripped in known_decls:
        return stripped
    # Handle Lean specialized loop helpers like `List.mapTR.loop._at_.Aurora.Core.CostModel.catalogToJsonString.spec_1`
    if "._at_." in stripped:
        after_at = stripped.split("._at_.", 1)[1]
        parts_at = after_at.split(".")
        while len(parts_at) >= 1:
            cand = ".".join(parts_at)
            if cand in known_decls:
                return cand
            parts_at.pop()
    # Strip trailing `.match_N` / `.eq_N` style compiler suffixes if base exists
    parts = stripped.split(".")
    while len(parts) > 1:
        parts.pop()
        cand = ".".join(parts)
        if cand in known_decls:
            return cand
    return stripped


def _load_optional_json(path: Path, rel_label: str) -> dict[str, Any] | list[Any] | None:
    """Read and hygiene-scan an optional JSON artifact, returning None if absent."""
    if not path.exists():
        return None
    raw_text = path.read_text(encoding="utf-8")
    leaks = scan_text_for_hygiene_leaks(raw_text, rel_label)
    if leaks:
        raise ValidationError(leaks)
    return json.loads(raw_text)


def _normalize_soundcalc(lean_env: dict[str, Any], build_dir: Path) -> dict[str, Any]:
    """Extract and normalize `soundcalcCatalog` from `lean_env.json` (or standalone JSON fallback)."""
    raw = lean_env.get("soundcalcCatalog")
    if raw is None:
        raw = _load_optional_json(
            build_dir / "soundcalc_catalog.json",
            "build/auroradoc/soundcalc_catalog.json",
        )
    if not raw:
        return {
            "present": False,
            "allowedRegimes": [],
            "profiles": [],
            "passCount": 0,
            "rejectedCount": 0,
        }

    if isinstance(raw, list):
        profiles_in = raw
        allowed_regimes: list[str] = ["uniqueDecoding", "provenJohnsonDkt26"]
    elif isinstance(raw, dict):
        profiles_in = list(raw.get("profiles") or raw.get("rows") or [])
        allowed_regimes = [str(x) for x in (raw.get("allowedRegimes") or [])]
    else:
        profiles_in = []
        allowed_regimes = []

    profiles: list[dict[str, Any]] = []
    pass_cnt = 0
    rej_cnt = 0
    for row in profiles_in:
        if not isinstance(row, dict):
            continue
        verdict = str(row.get("verdict") or "")
        is_rej = verdict.upper().startswith("REJECT") or verdict.upper().startswith("FAIL")
        if is_rej:
            rej_cnt += 1
        else:
            pass_cnt += 1
        profiles.append(
            {
                "id": str(row.get("id") or ""),
                "scheme": str(row.get("scheme") or ""),
                "field": str(row.get("field") or ""),
                "codeLogN": int(row.get("codeLogN") or 0),
                "rateInv": int(row.get("rateInv") or 0),
                "queries": int(row.get("queries") or 0),
                "powBits": int(row.get("powBits") or 0),
                "digestBits": int(row.get("digestBits") or 0),
                "qromLogQ": int(row.get("qromLogQ") or 0),
                "rbrBits": int(row.get("rbrBits") or 0),
                "romBits": int(row.get("romBits") or 0),
                "qromBits": int(row.get("qromBits") or 0),
                "theoremName": _norm_name(row.get("theoremName") or row.get("theorem")),
                "verdict": verdict,
                "isRejected": is_rej,
            }
        )

    return {
        "present": len(profiles) > 0,
        "allowedRegimes": allowed_regimes,
        "profiles": profiles,
        "passCount": pass_cnt,
        "rejectedCount": rej_cnt,
    }


def _normalize_lean_audit(
    raw: Any,
    lean_env: dict[str, Any],
) -> dict[str, Any]:
    """Index `lean_audit.json` per-declaration, per-module, and globally."""
    if not isinstance(raw, dict):
        return {
            "present": False,
            "leanVersion": lean_env.get("leanVersion") or "4.37.1",
            "definitions": 0,
            "irBodies": 0,
            "theoremCount": 0,
            "p0Count": 0,
            "p1Count": 0,
            "p2Count": 0,
            "wallpaperCount": 0,
            "closedSeedCount": 0,
            "irIssueCount": 0,
            "findings": [],
            "costs": [],
            "hotspots": [],
            "kernelGroups": [],
            "kernelClusters": [],
            "compiled": None,
            "mutation": {
                "present": False,
                "total": 0,
                "killed": 0,
                "survived": 0,
                "killRatePct": 0,
                "survivors": [],
            },
            "byDecl": {},
            "byModule": {},
        }

    decls_map: dict[str, dict[str, Any]] = lean_env.get("declarations") or {}
    known_decls = set(decls_map.keys())

    by_decl: dict[str, dict[str, Any]] = {}
    by_module: dict[str, dict[str, Any]] = {}

    def _ensure_decl(name: str) -> dict[str, Any]:
        rec = by_decl.get(name)
        if rec is None:
            rec = {
                "kernelHeartbeats": None,
                "kernelNanos": None,
                "proofShape": None,
                "unfoldedDefs": [],
                "culprits": [],
                "algoCostPaths": [],
                "irFindings": [],
                "specFindings": [],
                "mutationStats": {
                    "survivors": [],
                    "hasSurvivor": False,
                },
                "zeroBoxFip": None,
            }
            by_decl[name] = rec
        return rec

    def _module_of(decl_name: str, explicit_mod: str = "") -> str:
        if explicit_mod:
            return explicit_mod
        d = decls_map.get(decl_name)
        if d and d.get("module"):
            return str(d["module"])
        parts = decl_name.split(".")
        return ".".join(parts[:-1]) if len(parts) > 1 else decl_name

    def _ensure_mod(mod_name: str) -> dict[str, Any]:
        rec = by_module.get(mod_name)
        if rec is None:
            rec = {
                "module": mod_name,
                "totalHeartbeats": 0,
                "hottestDecl": None,
                "hottestHeartbeats": 0,
                "p0Count": 0,
                "p1Count": 0,
                "p2Count": 0,
                "wallpaperCount": 0,
                "closedSeedCount": 0,
                "irFindingCount": 0,
                "algoCostCount": 0,
                "survivorCount": 0,
            }
            by_module[mod_name] = rec
        return rec

    # 1. Findings (spec.wallpaper, spec.closed_seed, ir.heapBox, ir.sharing, ir.closurePap, mutate.survivor, ...)
    findings_out: list[dict[str, Any]] = []
    p0_cnt = p1_cnt = p2_cnt = 0
    wallpaper_cnt = closed_seed_cnt = ir_issue_cnt = 0
    bad_fip_decls: set[str] = set()

    for f in raw.get("findings") or []:
        if not isinstance(f, dict):
            continue
        sev = str(f.get("severity") or "P2").upper()
        rule = str(f.get("rule") or "")
        raw_decl = _norm_name(f.get("decl"))
        decl = _base_decl_name(raw_decl, known_decls)
        detail = str(f.get("detail") or "")
        if sev == "P0":
            p0_cnt += 1
        elif sev == "P1":
            p1_cnt += 1
        else:
            p2_cnt += 1

        if rule == "spec.wallpaper":
            wallpaper_cnt += 1
        elif rule == "spec.closed_seed":
            closed_seed_cnt += 1
        if rule.startswith("ir."):
            ir_issue_cnt += 1
            if rule in ("ir.heapBox", "ir.box", "ir.sharing", "ir.closurePap", "ir.runtime"):
                bad_fip_decls.add(decl)
                bad_fip_decls.add(raw_decl)

        f_obj = {
            "severity": sev,
            "rule": rule,
            "decl": decl or raw_decl,
            "rawDecl": raw_decl,
            "detail": detail,
        }
        findings_out.append(f_obj)

        if decl:
            drec = _ensure_decl(decl)
            if rule.startswith("ir."):
                drec["irFindings"].append({"severity": sev, "rule": rule, "detail": detail})
            else:
                drec["specFindings"].append({"severity": sev, "rule": rule, "detail": detail})
                if rule == "mutate.survivor":
                    drec["mutationStats"]["hasSurvivor"] = True
            mname = _module_of(decl)
            if mname:
                mrec = _ensure_mod(mname)
                if sev == "P0":
                    mrec["p0Count"] += 1
                elif sev == "P1":
                    mrec["p1Count"] += 1
                else:
                    mrec["p2Count"] += 1
                if rule == "spec.wallpaper":
                    mrec["wallpaperCount"] += 1
                elif rule == "spec.closed_seed":
                    mrec["closedSeedCount"] += 1
                if rule.startswith("ir."):
                    mrec["irFindingCount"] += 1

    # 2. Algorithmic O(N^k) cost paths
    costs_out: list[dict[str, Any]] = []
    for c in raw.get("costs") or []:
        if not isinstance(c, dict):
            continue
        raw_decl = _norm_name(c.get("decl"))
        decl = _base_decl_name(raw_decl, known_decls)
        degree = int(c.get("degree") or 0)
        path_list = [_norm_name(p) for p in (c.get("path") or [])]
        feedback = bool(c.get("feedback", False))
        c_obj = {
            "decl": decl or raw_decl,
            "degree": degree,
            "path": path_list,
            "feedback": feedback,
        }
        costs_out.append(c_obj)
        if decl:
            _ensure_decl(decl)["algoCostPaths"].append(
                {"degree": degree, "path": path_list, "feedback": feedback}
            )
            mname = _module_of(decl)
            if mname:
                _ensure_mod(mname)["algoCostCount"] += 1

    # 3. Kernel heartbeat replay samples, groups, clusters, and --bisect-hotspots
    for s in raw.get("kernel") or []:
        if not isinstance(s, dict):
            continue
        raw_decl = _norm_name(s.get("decl"))
        decl = _base_decl_name(raw_decl, known_decls)
        hb = int(s.get("rawHeartbeats") or 0)
        nanos = int(s.get("nanos") or 0)
        shape = str(s.get("shape") or "other")
        unfolded = [_norm_name(u) for u in (s.get("unfoldedDefs") or [])]
        mod_explicit = _norm_name(s.get("moduleName"))
        if decl:
            drec = _ensure_decl(decl)
            if drec["kernelHeartbeats"] is None or hb > drec["kernelHeartbeats"]:
                drec["kernelHeartbeats"] = hb
                drec["kernelNanos"] = nanos
                drec["proofShape"] = shape
            if unfolded:
                merged = list(dict.fromkeys(drec["unfoldedDefs"] + unfolded))
                drec["unfoldedDefs"] = merged
            mname = _module_of(decl, mod_explicit)
            if mname:
                mrec = _ensure_mod(mname)
                mrec["totalHeartbeats"] += hb
                if hb > mrec["hottestHeartbeats"]:
                    mrec["hottestHeartbeats"] = hb
                    mrec["hottestDecl"] = decl

    kernel_groups_out: list[dict[str, Any]] = []
    for g in raw.get("kernelGroups") or []:
        if not isinstance(g, dict):
            continue
        raw_decl = _norm_name(g.get("decl"))
        decl = _base_decl_name(raw_decl, known_decls)
        hb = int(g.get("rawHeartbeats") or 0)
        nanos = int(g.get("nanos") or 0)
        members = [_norm_name(m) for m in (g.get("members") or [])]
        kernel_groups_out.append(
            {
                "decl": decl or raw_decl,
                "rawHeartbeats": hb,
                "nanos": nanos,
                "memberCount": len(members),
            }
        )
        if decl:
            drec = _ensure_decl(decl)
            # Group aggregate includes nested proof helpers, so prefer max
            if drec["kernelHeartbeats"] is None or hb > drec["kernelHeartbeats"]:
                drec["kernelHeartbeats"] = hb
                drec["kernelNanos"] = nanos

    hotspots_out: list[dict[str, Any]] = []
    for h in raw.get("hotspots") or []:
        if not isinstance(h, dict):
            continue
        raw_decl = _norm_name(h.get("decl"))
        decl = _base_decl_name(raw_decl, known_decls)
        hb = int(h.get("rawHeartbeats") or 0)
        unfolded = [_norm_name(u) for u in (h.get("unfoldedDefs") or [])]
        culprits = [
            {
                "decl": _norm_name(cu.get("decl")),
                "bodySize": int(cu.get("bodySize") or 0),
                "callDepth": int(cu.get("callDepth") or 0),
                "score": int(cu.get("score") or 0),
            }
            for cu in (h.get("culprits") or [])
            if isinstance(cu, dict)
        ]
        if not unfolded and culprits:
            unfolded = [cu["decl"] for cu in culprits if cu["decl"]]
        hotspots_out.append(
            {
                "decl": decl or raw_decl,
                "rawHeartbeats": hb,
                "unfoldedDefs": unfolded,
                "culprits": culprits,
            }
        )
        if decl:
            drec = _ensure_decl(decl)
            if drec["kernelHeartbeats"] is None or hb > drec["kernelHeartbeats"]:
                drec["kernelHeartbeats"] = hb
            if unfolded:
                drec["unfoldedDefs"] = list(dict.fromkeys(drec["unfoldedDefs"] + unfolded))
            if culprits:
                drec["culprits"] = culprits

    # Also synthesize top hotspots from kernelGroups if --bisect-hotspots wasn't populated
    if not hotspots_out and kernel_groups_out:
        for g in kernel_groups_out[:12]:
            drec = by_decl.get(g["decl"]) or {}
            hotspots_out.append(
                {
                    "decl": g["decl"],
                    "rawHeartbeats": g["rawHeartbeats"],
                    "unfoldedDefs": list(drec.get("unfoldedDefs") or []),
                    "culprits": list(drec.get("culprits") or []),
                }
            )

    kernel_clusters_out = [
        {
            "moduleName": _norm_name(cl.get("moduleName")),
            "shape": str(cl.get("shape") or "other"),
            "terms": int(cl.get("terms") or 0),
            "rawHeartbeats": int(cl.get("rawHeartbeats") or 0),
            "hottest": _norm_name(cl.get("hottest")),
            "peak": int(cl.get("peak") or 0),
        }
        for cl in (raw.get("kernelClusters") or [])
        if isinstance(cl, dict)
    ]

    # 4. Compiled IR evidence (--compiled)
    compiled_raw = raw.get("compiled")
    compiled_out: dict[str, Any] | None = None
    if isinstance(compiled_raw, dict):
        retained_list = []
        for ret in compiled_raw.get("retained") or []:
            if not isinstance(ret, dict):
                continue
            caller = _base_decl_name(_norm_name(ret.get("caller")), known_decls)
            bad_fip_decls.add(caller)
            retained_list.append(
                {
                    "caller": caller,
                    "receiver": str(ret.get("receiver") or ""),
                    "result": str(ret.get("result") or ""),
                    "sink": _norm_name(ret.get("sink")),
                }
            )
        compiled_out = {
            "bodies": int(compiled_raw.get("bodies") or 0),
            "selected": int(compiled_raw.get("selected") or 0),
            "retainedCount": len(retained_list),
            "retained": retained_list[:40],
            "rescanCount": len(compiled_raw.get("rescans") or []),
            "rewriteCount": len(compiled_raw.get("rewrites") or []),
        }

    # 5. In-RAM Kernel Mutation Testing (--mutate)
    mut_raw = raw.get("mutate")
    survivors_out: list[dict[str, Any]] = []
    if isinstance(mut_raw, dict):
        total_m = int(mut_raw.get("totalMutants") or mut_raw.get("total") or 0)
        killed_m = int(mut_raw.get("killedByKernel") or mut_raw.get("killed") or 0)
        survived_m = int(mut_raw.get("survived") or max(0, total_m - killed_m))
        kill_pct = (
            float(mut_raw["killRatePct"])
            if mut_raw.get("killRatePct") is not None
            else (round((killed_m * 100.0) / total_m, 1) if total_m > 0 else 100.0)
        )
        for sv in mut_raw.get("survivors") or []:
            if not isinstance(sv, dict):
                continue
            def_name = _base_decl_name(_norm_name(sv.get("defName")), known_decls)
            mkind = str(sv.get("mutantKind") or "")
            sidx = int(sv.get("siteIndex") or 0)
            st_list = [_base_decl_name(_norm_name(t), known_decls) for t in (sv.get("survivingTheorems") or [])]
            sv_obj = {
                "defName": def_name,
                "mutantKind": mkind,
                "siteIndex": sidx,
                "survivingTheorems": st_list,
            }
            survivors_out.append(sv_obj)
            if def_name:
                drec = _ensure_decl(def_name)
                drec["mutationStats"]["survivors"].append(sv_obj)
                drec["mutationStats"]["hasSurvivor"] = True
                mname = _module_of(def_name)
                if mname:
                    _ensure_mod(mname)["survivorCount"] += 1
            for thm in st_list:
                if thm:
                    drec = _ensure_decl(thm)
                    drec["mutationStats"]["survivors"].append(sv_obj)
                    drec["mutationStats"]["hasSurvivor"] = True
        mutation_out = {
            "present": True,
            "total": total_m,
            "killed": killed_m,
            "survived": survived_m,
            "killRatePct": kill_pct,
            "survivors": survivors_out,
        }
    else:
        mutation_out = {
            "present": False,
            "total": 0,
            "killed": 0,
            "survived": 0,
            "killRatePct": 0,
            "survivors": [],
        }

    # 6. Mark `zeroBoxFip = True` on executable defs/abbrevs audited with 0 IR box/sharing/retained issues
    if int(raw.get("irBodies") or 0) > 0:
        for dname, dinfo in decls_map.items():
            if dinfo.get("kind") in ("def", "abbrev") and dinfo.get("gateStamp") == "verify_executable":
                drec = _ensure_decl(dname)
                drec["zeroBoxFip"] = (
                    dname not in bad_fip_decls and len(drec["irFindings"]) == 0
                )

    # Sort deterministically for byte-identical `--check`
    sorted_by_decl = {k: by_decl[k] for k in sorted(by_decl.keys())}
    sorted_by_module = {k: by_module[k] for k in sorted(by_module.keys())}

    return {
        "present": True,
        "leanVersion": str(raw.get("leanVersion") or lean_env.get("leanVersion") or "4.37.1"),
        "definitions": int(raw.get("definitions") or 0),
        "irBodies": int(raw.get("irBodies") or 0),
        "theoremCount": len(raw.get("proofs") or []),
        "p0Count": p0_cnt,
        "p1Count": p1_cnt,
        "p2Count": p2_cnt,
        "wallpaperCount": wallpaper_cnt,
        "closedSeedCount": closed_seed_cnt,
        "irIssueCount": ir_issue_cnt,
        "findings": findings_out[:300],
        "findingsTotal": len(findings_out),
        "costs": costs_out[:120],
        "hotspots": hotspots_out[:40],
        "kernelGroups": kernel_groups_out[:40],
        "kernelClusters": kernel_clusters_out[:30],
        "compiled": compiled_out,
        "mutation": mutation_out,
        "byDecl": sorted_by_decl,
        "byModule": sorted_by_module,
    }


def _normalize_pbt(raw: Any) -> dict[str, Any]:
    """Normalize `build/auroradoc/pbt_report.json` (`aurora-pbt`)."""
    if not isinstance(raw, dict):
        return {
            "present": False,
            "ok": False,
            "seed": "",
            "samplesPerProperty": 0,
            "totalSamples": 0,
            "totalDiscards": 0,
            "propertiesPassed": 0,
            "propertiesTotal": 0,
            "plantedKilled": 0,
            "plantedTotal": 0,
            "properties": [],
            "plantedConjectures": [],
        }

    props_in = raw.get("properties") or []
    planted_in = raw.get("plantedConjectures") or raw.get("planted_conjectures") or []

    props = []
    for p in props_in:
        if not isinstance(p, dict):
            continue
        props.append(
            {
                "name": str(p.get("name") or ""),
                "targetDecl": _norm_name(p.get("targetDecl") or p.get("target_decl")),
                "samples": int(p.get("samples") or 0),
                "passed": int(p.get("passed") or 0),
                "discards": int(p.get("discards") or 0),
                "discardRatePct": float(p.get("discardRatePct") or 0),
                "ok": bool(p.get("ok", False)),
                "counterexample": p.get("counterexample"),
            }
        )

    planted = []
    for f in planted_in:
        if not isinstance(f, dict):
            continue
        planted.append(
            {
                "id": str(f.get("id") or ""),
                "conjecture": str(f.get("conjecture") or ""),
                "refuted": bool(f.get("refuted", False)),
                "samplesToRefute": int(f.get("samplesToRefute") or f.get("samples_to_refute") or 0),
                "shrinkSteps": int(f.get("shrinkSteps") or f.get("shrink_steps") or 0),
                "minimalCounterexample": str(
                    f.get("minimalCounterexample") or f.get("minimal_counterexample") or ""
                ),
            }
        )

    p_passed = sum(1 for p in props if p["ok"])
    f_killed = sum(1 for f in planted if f["refuted"])
    return {
        "present": True,
        "tool": str(raw.get("tool") or "aurora-pbt"),
        "leanVersion": str(raw.get("leanVersion") or "4.37.1"),
        "seed": str(raw.get("seed") or ""),
        "samplesPerProperty": int(raw.get("samplesPerProperty") or 0),
        "totalSamples": int(raw.get("totalSamples") or sum(p["samples"] for p in props)),
        "totalDiscards": int(raw.get("totalDiscards") or sum(p["discards"] for p in props)),
        "propertiesPassed": p_passed,
        "propertiesTotal": len(props),
        "plantedKilled": f_killed,
        "plantedTotal": len(planted),
        "ok": bool(raw.get("ok", p_passed == len(props) and f_killed == len(planted))),
        "properties": props,
        "plantedConjectures": planted,
    }


def _normalize_diffo(raw: Any) -> dict[str, Any]:
    """Normalize `build/auroradoc/diffo_report.json` (Diffo 7-check anti-masking audit + blinded mutants)."""
    if not isinstance(raw, dict):
        return {
            "present": False,
            "ok": False,
            "methodology": "",
            "corpusSize": 0,
            "agreements": 0,
            "discrepanciesCount": 0,
            "harnessAccepted": False,
            "checksPassed": 0,
            "checksTotal": 0,
            "checks": [],
            "targets": [],
            "fiveReasonSelfTest": None,
            "mutation": {
                "killed": 0,
                "total": 0,
                "killRatePct": 0.0,
                "survivors": [],
                "mutants": [],
            },
        }

    # Normalize 7 acceptance checks (Diffo `acceptanceChecks` or generic `checks`)
    raw_checks = (
        raw.get("acceptanceChecks")
        or raw.get("checks")
        or raw.get("sevenChecks")
        or raw.get("seven_checks")
        or raw.get("auditChecks")
        or []
    )
    checks: list[dict[str, Any]] = []
    check7_mut: dict[str, Any] | None = None

    if isinstance(raw_checks, dict):
        for k, v in raw_checks.items():
            if isinstance(v, dict):
                checks.append(
                    {
                        "id": str(v.get("check") or v.get("id") or k),
                        "name": str(v.get("name") or v.get("title") or v.get("check") or k),
                        "passed": bool(v.get("passed", v.get("ok", False))),
                        "detail": str(v.get("detail") or v.get("summary") or v.get("notes") or ""),
                    }
                )
            else:
                checks.append({"id": str(k), "name": str(k), "passed": bool(v), "detail": ""})
    elif isinstance(raw_checks, list):
        for idx, item in enumerate(raw_checks):
            if not isinstance(item, dict):
                continue
            cid = str(item.get("check") or item.get("id") or f"check-{idx + 1}")
            detail = str(item.get("detail") or item.get("summary") or item.get("evidence") or "")
            if not detail:
                parts: list[str] = []
                if "probes" in item:
                    parts.append(f"{item['probes']} probes, {item.get('mismatches', 0)} mismatches")
                if "nonRefusalShare" in item:
                    parts.append(
                        f"execShare={float(item['nonRefusalShare']) * 100:.1f}%, "
                        f"refusalMismatches={item.get('refusalMismatches', 0)}"
                    )
                if "totalMutants" in item:
                    kr = float(item.get("killRate") or 0.0) * 100.0
                    parts.append(f"{item.get('killed', 0)}/{item['totalMutants']} killed ({kr:.1f}%)")
                    check7_mut = item
                if "passes" in item:
                    parts.append(f"{item['passes']} deterministic passes")
                if "vectors" in item or "pinnedVectors" in item:
                    vlen = item.get("vectors") or item.get("pinnedVectors")
                    if isinstance(vlen, list):
                        parts.append(f"{len(vlen)} pinned vectors replayed")
                    elif isinstance(vlen, int):
                        parts.append(f"{vlen} pinned vectors replayed")
                if "targetsVerified" in item:
                    tv = item["targetsVerified"]
                    parts.append(f"{len(tv) if isinstance(tv, list) else tv} live Lean targets verified")
                if "driver" in item:
                    parts.append(f"driver={item['driver']}")
                detail = " · ".join(parts)
            elif "totalMutants" in item:
                check7_mut = item
            checks.append(
                {
                    "id": cid,
                    "name": str(item.get("name") or item.get("title") or cid),
                    "passed": bool(item.get("passed", item.get("ok", False))),
                    "detail": detail,
                }
            )

    # Normalize targets (optional)
    raw_targets = raw.get("targets") or raw.get("targetResults") or raw.get("target_results") or []
    targets: list[dict[str, Any]] = []
    if isinstance(raw_targets, list):
        for t in raw_targets:
            if not isinstance(t, dict):
                continue
            targets.append(
                {
                    "name": str(t.get("name") or t.get("target") or t.get("op") or ""),
                    "tests": int(t.get("tests") or t.get("total") or t.get("samples") or 0),
                    "passed": int(t.get("passed") or t.get("agreed") or 0),
                    "refusals": int(t.get("refusals") or t.get("refusalsMatched") or 0),
                    "ok": bool(t.get("ok", True)),
                }
            )

    # Normalize blinded mutant kill statistics (Check 7 inside acceptanceChecks OR top-level mutation)
    mut_src = check7_mut or raw.get("mutation") or raw.get("mutants") or raw.get("mutationAudit") or {}
    m_mutants: list[dict[str, Any]] = []
    if isinstance(mut_src, dict):
        m_total = int(mut_src.get("totalMutants") or mut_src.get("total") or raw.get("totalMutants") or 0)
        m_killed = int(mut_src.get("killed") or mut_src.get("killedMutants") or raw.get("killedMutants") or 0)
        m_survivors = list(mut_src.get("survived") or mut_src.get("survivors") or [])
        m_mutants = list(mut_src.get("mutants") or [])
        if mut_src.get("killRatePct") is not None:
            m_pct = float(mut_src["killRatePct"])
        elif mut_src.get("killRate") is not None:
            kr_val = float(mut_src["killRate"])
            m_pct = round(kr_val * 100.0, 1) if kr_val <= 1.0 else round(kr_val, 1)
        else:
            m_pct = round((m_killed * 100.0) / m_total, 1) if m_total > 0 else 0.0
    else:
        m_total = m_killed = 0
        m_survivors = []
        m_pct = 0.0

    c_passed = sum(1 for c in checks if c["passed"])
    c_total = len(checks)
    overall_ok = bool(raw.get("ok", raw.get("harnessAccepted", c_total > 0 and c_passed == c_total)))
    five_st = raw.get("fiveReasonClassifierSelfTest")

    # Three-way execution has its own corpus and compiled mutants. Keep those
    # denominators separate from the reference harness above.
    def corpus_summary(key: str) -> dict[str, Any] | None:
        report = raw.get(key)
        if not isinstance(report, dict):
            return None
        return {
            "passed": report.get("passed") is True,
            "agreements": int(report.get("agreements") or 0),
            "corpusSize": int(report.get("corpusSize") or 0),
            "killed": int(report.get("killed") or 0),
            "totalMutants": int(report.get("totalMutants") or 0),
            "perTarget": {str(k): int(v) for k, v in (report.get("perTarget") or {}).items()},
        }

    os_summary = corpus_summary("osFastpath")
    market_summary = corpus_summary("dreggfi")
    overall_ok = overall_ok and all(r["passed"] for r in (os_summary, market_summary) if r)

    return {
        "present": True,
        "tool": str(raw.get("tool") or "diffo_harness"),
        "methodology": str(raw.get("methodology") or ""),
        "seed": raw.get("seed"),
        "corpusSize": int(raw.get("corpusSize") or 0),
        "agreements": int(raw.get("agreements") or 0),
        "discrepanciesCount": int(raw.get("discrepanciesCount") or len(raw.get("discrepancies") or [])),
        "harnessAccepted": bool(raw.get("harnessAccepted", overall_ok)),
        "ok": overall_ok,
        "checksPassed": c_passed,
        "checksTotal": c_total,
        "checks": checks,
        "targets": targets,
        "osFastpath": os_summary,
        "dreggfi": market_summary,
        "fiveReasonSelfTest": five_st if isinstance(five_st, dict) else None,
        "mutation": {
            "killed": m_killed,
            "total": m_total,
            "killRatePct": m_pct,
            "survivors": m_survivors,
            "mutants": m_mutants,
        },
    }


def _normalize_pmu(raw: Any) -> dict[str, Any]:
    """Normalize `build/auroradoc/pmu_calibration.json`."""
    if not isinstance(raw, dict):
        return {
            "present": False,
            "archProfile": "",
            "mode": "",
            "hasHardwarePmu": False,
            "summary": {},
            "costModelProfileRef": {},
            "kernels": [],
        }
    return {
        "present": True,
        "schemaVersion": str(raw.get("schemaVersion") or "1.0"),
        "archProfile": str(raw.get("archProfile") or "unknown"),
        "mode": str(raw.get("mode") or ""),
        "hasHardwarePmu": bool(raw.get("hasHardwarePmu", False)),
        "cpuPinned": bool(raw.get("cpuPinned", False)),
        "compilerFlags": str(raw.get("compilerFlags") or ""),
        "c99Lines": int(raw.get("c99Lines") or 0),
        "costModelProfileRef": dict(raw.get("costModelProfileRef") or {}),
        "summary": dict(raw.get("summary") or {}),
        "kernels": list(raw.get("kernels") or []),
    }


def load_and_index_telemetry(build_dir: Path, lean_env: dict[str, Any]) -> dict[str, Any]:
    """
    Gracefully load and deterministically index all optional verification & compiler
    telemetry artifacts from `build_dir` and `lean_env`.
    """
    soundcalc = _normalize_soundcalc(lean_env, build_dir)
    lean_audit_raw = _load_optional_json(build_dir / "lean_audit.json", "build/auroradoc/lean_audit.json")
    pbt_raw = _load_optional_json(build_dir / "pbt_report.json", "build/auroradoc/pbt_report.json")
    diffo_raw = _load_optional_json(build_dir / "diffo_report.json", "build/auroradoc/diffo_report.json")
    pmu_raw = _load_optional_json(build_dir / "pmu_calibration.json", "build/auroradoc/pmu_calibration.json")

    lean_audit = _normalize_lean_audit(lean_audit_raw, lean_env)
    pbt = _normalize_pbt(pbt_raw)
    diffo = _normalize_diffo(diffo_raw)
    pmu = _normalize_pmu(pmu_raw)

    return {
        "sources": {
            "soundcalc": soundcalc["present"],
            "leanAudit": lean_audit["present"],
            "pbt": pbt["present"],
            "diffo": diffo["present"],
            "pmu": pmu["present"],
        },
        "soundcalc": soundcalc,
        "leanAudit": lean_audit,
        "pbt": pbt,
        "diffo": diffo,
        "pmu": pmu,
    }
