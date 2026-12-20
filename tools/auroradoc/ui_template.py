"""
Interactive zero-CDN HTML/CSS/JS workbench renderer for `auroradoc` v2.

Consumes a validated `CompiledAtlasPayload` produced by `tools/auroradoc/layout_templates.py`
and `tools/auroradoc/validate.py`, and emits a deterministic, single-file interactive
workbench (`docs/map/walkthrough.html`) featuring:

1. Hierarchical multi-scale `rustdoc` navigation (L0 Master Atlas -> 8 Domains -> L1/L2
   Mechanism Sheets + Live Compiler Module/Constant Dependency Cone) with pinned parent
   input/output port rails and `M` cold-water morgue rail toggle.
2. In-place semantic overlays (`S` Truth, `P` Performance/Roofline, `C` Trust/Soundness Cone,
   `W` Ancestor Subsumption) that re-color nodes and scale edges without moving coordinates.
3. 60fps single-source Lean-AST `CostExpr` interpreter and interactive Roofline & Workload
   modeler (zero hand-duplicated math) separating Design Overhead, Work Slop, and Per-Op Slop,
   with historical implementation baselines quarantined.
4. Zero-boast 7-state truth badges, `RealizesTheory` `k/N` checkpoint checklists,
   `ArtifactBudget` receipts, validator auto-downgrade notices, full untruncated Lean
   `Environment` signatures, and transitive axiom lists.
5. First-class Ancestor Subsumption callbacks (`ancestor://` + 1-click relative path copy +
   `whatDies` + `MustPreserve` edge-case checklists), top-bar Ancestor Accounting & Dark-Matter
   Radar (`A`), and End-to-End Milestone Cards `M1..M7` (`G`).
"""

from __future__ import annotations

import html
import json
from typing import Any


def _normalize_payload(payload: dict[str, Any]) -> dict[str, Any]:
    """Normalize a CompiledAtlasPayload without mutating the caller's dict."""
    sheets = payload.get("sheets")
    if sheets is None:
        sheets = payload.get("maps", [])
    domains = payload.get("domains", [])

    lean_env_in = payload.get("leanEnv") or {}
    lean_env = {
        "leanVersion": (
            lean_env_in.get("leanVersion")
            or (payload.get("meta") or {}).get("leanVersion")
            or "4.37.1"
        ),
        "roots": lean_env_in.get("roots") or (payload.get("meta") or {}).get("roots") or [],
        "modules": lean_env_in.get("modules") or payload.get("modules") or [],
        "declarations": lean_env_in.get("declarations") or payload.get("declarations") or {},
        "costCatalog": lean_env_in.get("costCatalog") or payload.get("costCatalog") or {
            "hardwareProfiles": [],
            "workloads": [],
        },
    }

    ancestors_in = payload.get("ancestors") or {}
    ancestor_summary = payload.get("ancestorSummary") or {}
    ancestors = {
        "reposScanned": (
            ancestors_in.get("reposScanned")
            or ancestor_summary.get("reposScanned")
            or []
        ),
        "clusters": (
            ancestors_in.get("clusters")
            or ancestor_summary.get("clusters")
            or []
        ),
        "milestones": (
            ancestors_in.get("milestones")
            or payload.get("milestones")
            or []
        ),
    }

    modules = lean_env["modules"]
    decls = lean_env["declarations"]
    clusters = ancestors["clusters"]
    repos = ancestors["reposScanned"]

    meta_in = payload.get("meta") or {}
    stats_in = meta_in.get("stats") or payload.get("stats") or {}

    total_loc = stats_in.get("totalLoc")
    if total_loc is None:
        total_loc = sum(int(m.get("lines", 0)) for m in modules)

    decl_count = stats_in.get("declCount") or stats_in.get("totalDecls")
    if decl_count is None:
        decl_count = len(decls) if decls else sum(int(m.get("declCount", 0)) for m in modules)

    thm_count = stats_in.get("thmCount") or stats_in.get("totalThms")
    if thm_count is None:
        thm_count = sum(int(m.get("thmCount", 0)) for m in modules)

    verified_exec = stats_in.get("verifiedExecCount")
    if verified_exec is None:
        verified_exec = sum(
            int(m.get("verifiedExecCount", m.get("verifiedCount", 0))) for m in modules
        )

    verified_sound = stats_in.get("verifiedSoundCount")
    if verified_sound is None:
        verified_sound = sum(int(m.get("verifiedSoundCount", 0)) for m in modules)

    dark_matter = stats_in.get("ancestorDarkMatter")
    if dark_matter is None:
        dark_matter = stats_in.get("darkMatterCount")
    if dark_matter is None:
        dark_matter = sum(int(r.get("darkMatter", 0)) for r in repos)

    node_count = stats_in.get("nodeCount")
    if node_count is None:
        node_count = sum(len(s.get("nodes", [])) for s in sheets)

    validation_report = payload.get("validationReport") or {
        "ok": True,
        "errors": [],
        "warnings": [],
        "checkedFiles": len(modules),
        "downgradedNodes": [],
        "unmountedTargets": [],
    }

    downgraded_count = stats_in.get("downgradedCount")
    if downgraded_count is None:
        downgraded_count = len(validation_report.get("downgradedNodes") or [])

    unmounted_count = stats_in.get("unmountedCount")
    if unmounted_count is None:
        unmounted_count = len(validation_report.get("unmountedTargets") or [])

    meta = {
        "leanVersion": lean_env["leanVersion"],
        "roots": lean_env["roots"],
        "generatedAt": meta_in.get("generatedAt"),
        "stats": {
            "moduleCount": stats_in.get("moduleCount", len(modules)),
            "totalLoc": total_loc,
            "declCount": decl_count,
            "thmCount": thm_count,
            "verifiedExecCount": verified_exec,
            "verifiedSoundCount": verified_sound,
            "sheetCount": stats_in.get("sheetCount", len(sheets)),
            "domainCount": stats_in.get("domainCount", len(domains)),
            "nodeCount": node_count,
            "ancestorClusters": stats_in.get("ancestorClusters", len(clusters)),
            "ancestorDarkMatter": dark_matter,
            "downgradedCount": downgraded_count,
            "unmountedCount": unmounted_count,
        },
    }

    return {
        "meta": meta,
        "domains": domains,
        "sheets": sheets,
        "leanEnv": lean_env,
        "ancestors": ancestors,
        "telemetry": payload.get("telemetry") or {
            "sources": {
                "soundcalc": False,
                "leanAudit": False,
                "pbt": False,
                "diffo": False,
                "pmu": False,
            },
            "soundcalc": {"present": False, "allowedRegimes": [], "profiles": [], "passCount": 0, "rejectedCount": 0},
            "leanAudit": {"present": False, "findings": [], "costs": [], "hotspots": [], "kernelGroups": [], "kernelClusters": [], "mutation": {"present": False, "total": 0, "killed": 0, "survived": 0, "killRatePct": 0, "survivors": []}, "byDecl": {}, "byModule": {}},
            "pbt": {"present": False, "properties": [], "plantedConjectures": []},
            "diffo": {"present": False, "checks": [], "targets": [], "mutation": {"killed": 0, "total": 0, "killRatePct": 0, "survivors": [], "mutants": []}},
            "pmu": {"present": False, "kernels": [], "summary": {}, "costModelProfileRef": {}},
        },
        "validationReport": validation_report,
        "repoAuditFindings": payload.get("repoAuditFindings")
        or validation_report.get("repoAuditFindings")
        or [],
        "geometryReport": payload.get("geometryReport") or {},
    }


_CSS = r"""
:root, [data-theme="dark"] {
  --bg-app: #090d15;
  --bg-panel: #0f1522;
  --bg-elev: #151d2e;
  --bg-canvas: #070b12;
  --bg-code: #0b101b;
  --bg-hover: #1c263b;
  --grid-dot: rgba(148, 163, 184, 0.12);
  --border: #1e293b;
  --border-strong: #334155;
  --text-main: #f1f5f9;
  --text-sec: #cbd5e1;
  --text-muted: #94a3b8;
  --text-dim: #64748b;
  --accent: #38bdf8;
  --accent-soft: rgba(56, 189, 248, 0.14);

  /* 7-State Zero-Boast Truth Palette */
  --st-univ-fg: #34d399;
  --st-univ-bg: rgba(16, 185, 129, 0.14);
  --st-univ-bd: #10b981;
  --st-univ-fill: #0b201c;

  --st-seed-fg: #2dd4bf;
  --st-seed-amber: #fbbf24;
  --st-seed-bg: linear-gradient(90deg, rgba(20, 184, 166, 0.18) 0%, rgba(245, 158, 11, 0.18) 100%);
  --st-seed-bd: #14b8a6;
  --st-seed-fill: #0f1f22;

  --st-stagea-fg: #fbbf24;
  --st-stagea-bg: rgba(245, 158, 11, 0.14);
  --st-stagea-bd: #f59e0b;
  --st-stagea-fill: #22190c;

  --st-ext-unm-fg: #93c5fd;
  --st-ext-unm-bg: rgba(100, 116, 139, 0.18);
  --st-ext-unm-bd: #64748b;
  --st-ext-unm-fill: #111927;

  --st-ext-mnt-fg: #60a5fa;
  --st-ext-mnt-bg: rgba(59, 130, 246, 0.16);
  --st-ext-mnt-bd: #3b82f6;
  --st-ext-mnt-fill: #0d1c36;

  --st-budget-fg: #c084fc;
  --st-budget-bg: rgba(168, 85, 247, 0.15);
  --st-budget-bd: #a855f7;
  --st-budget-fill: #1c1229;

  --st-rej-fg: #f87171;
  --st-rej-bg: rgba(239, 68, 68, 0.14);
  --st-rej-bd: #ef4444;
  --st-rej-fill: #241015;

  /* Roofline & Overlay Palette */
  --ov-dram: #fb923c;
  --ov-dram-bg: rgba(249, 115, 22, 0.16);
  --ov-compute: #38bdf8;
  --ov-compute-bg: rgba(56, 189, 248, 0.15);
  --ov-hash: #facc15;
  --ov-hash-bg: rgba(234, 179, 8, 0.15);
  --ov-verify: #c084fc;
  --ov-verify-bg: rgba(168, 85, 247, 0.16);

  /* rustdoc item-kind colors */
  --kd-thm: #34d399;
  --kd-struct: #fb923c;
  --kd-ind: #22d3ee;
  --kd-def: #60a5fa;
  --kd-rule: #c084fc;
  --kd-mod: #a3e635;
  --kd-probe: #fbbf24;
  --kd-ext: #38bdf8;
  --kd-morgue: #f87171;
  --kd-budget: #c084fc;

  /* Zone backdrop tints */
  --zone-core-bg: rgba(56, 189, 248, 0.038);
  --zone-core-bd: rgba(56, 189, 248, 0.24);
  --zone-proof-bg: rgba(16, 185, 129, 0.038);
  --zone-proof-bd: rgba(16, 185, 129, 0.24);
  --zone-os-bg: rgba(168, 85, 247, 0.038);
  --zone-os-bd: rgba(168, 85, 247, 0.24);
  --zone-ext-bg: rgba(59, 130, 246, 0.038);
  --zone-ext-bd: rgba(59, 130, 246, 0.24);
  --zone-budget-bg: rgba(192, 132, 252, 0.045);
  --zone-budget-bd: rgba(192, 132, 252, 0.28);
  --zone-morgue-bg: rgba(239, 68, 68, 0.045);
  --zone-morgue-bd: rgba(239, 68, 68, 0.30);

  --rail-bg: rgba(15, 23, 42, 0.86);
  --rail-bd: rgba(56, 189, 248, 0.35);
  --pill-bg: #111927;
  --shadow-lg: 0 18px 46px rgba(0, 0, 0, 0.62);
}

[data-theme="light"] {
  --bg-app: #f5f5f2;
  --bg-panel: #fbfbf9;
  --bg-elev: #f0efe9;
  --bg-canvas: #f8f8f5;
  --bg-code: #f2f1ec;
  --bg-hover: #e7e5dd;
  --grid-dot: rgba(71, 85, 105, 0.16);
  --border: #d6d3c9;
  --border-strong: #a8a29e;
  --text-main: #18181b;
  --text-sec: #27272a;
  --text-muted: #52525b;
  --text-dim: #71717a;
  --accent: #0369a1;
  --accent-soft: rgba(3, 105, 161, 0.11);

  --st-univ-fg: #047857;
  --st-univ-bg: #ecfdf5;
  --st-univ-bd: #059669;
  --st-univ-fill: #f0fdf7;

  --st-seed-fg: #0f766e;
  --st-seed-amber: #b45309;
  --st-seed-bg: linear-gradient(90deg, #ccfbf1 0%, #fef3c7 100%);
  --st-seed-bd: #0d9488;
  --st-seed-fill: #f0fdfa;

  --st-stagea-fg: #b45309;
  --st-stagea-bg: #fffbeb;
  --st-stagea-bd: #d97706;
  --st-stagea-fill: #fffbeb;

  --st-ext-unm-fg: #334155;
  --st-ext-unm-bg: #f1f5f9;
  --st-ext-unm-bd: #64748b;
  --st-ext-unm-fill: #f8fafc;

  --st-ext-mnt-fg: #1d4ed8;
  --st-ext-mnt-bg: #eff6ff;
  --st-ext-mnt-bd: #2563eb;
  --st-ext-mnt-fill: #eff6ff;

  --st-budget-fg: #7e22ce;
  --st-budget-bg: #faf5ff;
  --st-budget-bd: #9333ea;
  --st-budget-fill: #faf5ff;

  --st-rej-fg: #b91c1c;
  --st-rej-bg: #fef2f2;
  --st-rej-bd: #dc2626;
  --st-rej-fill: #fef2f2;

  --ov-dram: #c2410c;
  --ov-dram-bg: #fff7ed;
  --ov-compute: #0369a1;
  --ov-compute-bg: #f0f9ff;
  --ov-hash: #a16207;
  --ov-hash-bg: #fefce8;
  --ov-verify: #7e22ce;
  --ov-verify-bg: #faf5ff;

  --kd-thm: #047857;
  --kd-struct: #c2410c;
  --kd-ind: #0e7490;
  --kd-def: #1d4ed8;
  --kd-rule: #7e22ce;
  --kd-mod: #4d7c0f;
  --kd-probe: #b45309;
  --kd-ext: #0369a1;
  --kd-morgue: #b91c1c;
  --kd-budget: #7e22ce;

  --zone-core-bg: rgba(3, 105, 161, 0.035);
  --zone-core-bd: rgba(3, 105, 161, 0.25);
  --zone-proof-bg: rgba(5, 150, 105, 0.035);
  --zone-proof-bd: rgba(5, 150, 105, 0.25);
  --zone-os-bg: rgba(126, 34, 206, 0.035);
  --zone-os-bd: rgba(126, 34, 206, 0.25);
  --zone-ext-bg: rgba(37, 99, 235, 0.035);
  --zone-ext-bd: rgba(37, 99, 235, 0.25);
  --zone-budget-bg: rgba(147, 51, 234, 0.04);
  --zone-budget-bd: rgba(147, 51, 234, 0.28);
  --zone-morgue-bg: rgba(220, 38, 38, 0.04);
  --zone-morgue-bd: rgba(220, 38, 38, 0.28);

  --rail-bg: rgba(248, 250, 252, 0.92);
  --rail-bd: rgba(3, 105, 161, 0.35);
  --pill-bg: #ffffff;
  --shadow-lg: 0 14px 34px rgba(15, 23, 42, 0.16);
}

* { box-sizing: border-box; margin: 0; padding: 0; }
html, body {
  width: 100%;
  height: 100%;
  overflow: hidden;
  background: var(--bg-app);
  color: var(--text-main);
  font-family: -apple-system, BlinkMacSystemFont, "Inter", "Segoe UI", system-ui, sans-serif;
  font-size: 13px;
  line-height: 1.42;
  -webkit-font-smoothing: antialiased;
}
code, pre, .mono {
  font-family: "JetBrains Mono", "SF Mono", "Fira Code", "Menlo", ui-monospace, monospace;
}

/* Top rustdoc command header */
.topbar {
  height: 46px;
  display: flex;
  align-items: center;
  justify-content: space-between;
  padding: 0 10px;
  background: var(--bg-panel);
  border-bottom: 1px solid var(--border);
  gap: 8px;
  user-select: none;
}
.brand {
  display: flex;
  align-items: center;
  gap: 6px;
  white-space: nowrap;
}
.brand-crate {
  font-family: "JetBrains Mono", "SF Mono", ui-monospace, monospace;
  font-weight: 700;
  font-size: 13.5px;
  color: var(--text-main);
  letter-spacing: -0.02em;
}
.brand-ver {
  font-size: 10.5px;
  padding: 1px 6px;
  border-radius: 4px;
  background: var(--accent-soft);
  color: var(--accent);
  font-weight: 700;
}

.nav-crumb-wrap {
  display: flex;
  align-items: center;
  gap: 5px;
  min-width: 0;
  flex: 1;
}
.icon-btn {
  height: 27px;
  padding: 0 8px;
  border-radius: 4px;
  border: 1px solid var(--border);
  background: var(--bg-elev);
  color: var(--text-sec);
  font-size: 11.2px;
  font-weight: 600;
  cursor: pointer;
  display: inline-flex;
  align-items: center;
  gap: 4px;
  white-space: nowrap;
}
.icon-btn:hover:not(:disabled) {
  background: var(--bg-hover);
  border-color: var(--border-strong);
  color: var(--text-main);
}
.icon-btn.active {
  border-color: var(--accent);
  background: var(--accent-soft);
  color: var(--accent);
}
.icon-btn:disabled {
  opacity: 0.36;
  cursor: default;
}

.breadcrumbs {
  display: flex;
  align-items: center;
  gap: 4px;
  font-size: 11.8px;
  color: var(--text-muted);
  white-space: nowrap;
  overflow: hidden;
  text-overflow: ellipsis;
}
.crumb-link {
  color: var(--accent);
  font-weight: 600;
  cursor: pointer;
}
.crumb-link:hover { text-decoration: underline; }
.crumb-cur { color: var(--text-main); font-weight: 700; }

.telemetry {
  display: flex;
  align-items: center;
  gap: 5px;
  white-space: nowrap;
}
.stat-chip {
  font-size: 10.8px;
  padding: 2px 7px;
  border-radius: 4px;
  border: 1px solid var(--border);
  background: var(--bg-elev);
  color: var(--text-sec);
  display: inline-flex;
  align-items: center;
  gap: 4px;
}
.stat-chip.ok { border-color: var(--st-univ-bd); color: var(--st-univ-fg); background: var(--st-univ-bg); }
.stat-chip.warn { border-color: var(--st-stagea-bd); color: var(--st-stagea-fg); background: var(--st-stagea-bg); }
.stat-chip.err { border-color: var(--st-rej-bd); color: var(--st-rej-fg); background: var(--st-rej-bg); }
.stat-chip.clickable { cursor: pointer; font-weight: 600; }
.stat-chip.clickable:hover { filter: brightness(1.12); }

.search-trigger {
  height: 27px;
  padding: 0 9px;
  border-radius: 5px;
  border: 1px solid var(--border-strong);
  background: var(--bg-code);
  color: var(--text-muted);
  font-size: 11.5px;
  cursor: pointer;
  display: inline-flex;
  align-items: center;
  gap: 7px;
  white-space: nowrap;
}
.search-trigger:hover { border-color: var(--accent); color: var(--text-main); }
.kbd {
  font-family: ui-monospace, monospace;
  font-size: 10px;
  padding: 0px 4px;
  border-radius: 3px;
  border: 1px solid var(--border-strong);
  background: var(--bg-elev);
  color: var(--text-sec);
}

/* 3-column workbench */
.workbench {
  display: grid;
  grid-template-columns: 288px minmax(0, 1fr) 442px;
  height: calc(100vh - 46px);
  width: 100vw;
}

/* Left rustdoc sidebar */
.sidebar {
  background: var(--bg-panel);
  border-right: 1px solid var(--border);
  display: flex;
  flex-direction: column;
  overflow-y: auto;
  min-height: 0;
}
.side-sec {
  padding: 9px 10px 8px;
  border-bottom: 1px solid var(--border);
}
.side-hdr {
  font-size: 10.2px;
  font-weight: 700;
  text-transform: uppercase;
  letter-spacing: 0.06em;
  color: var(--text-dim);
  margin-bottom: 6px;
  display: flex;
  justify-content: space-between;
  align-items: center;
}

/* 4-mode In-Place Semantic Overlay Switcher */
.overlay-grid {
  display: grid;
  grid-template-columns: 1fr 1fr;
  gap: 4px;
}
.ov-btn {
  padding: 5px 7px;
  border-radius: 5px;
  border: 1px solid var(--border);
  background: var(--bg-elev);
  color: var(--text-sec);
  font-size: 11px;
  font-weight: 600;
  cursor: pointer;
  display: flex;
  align-items: center;
  gap: 5px;
  text-align: left;
}
.ov-btn:hover { background: var(--bg-hover); border-color: var(--border-strong); color: var(--text-main); }
.ov-btn.active {
  background: var(--accent-soft);
  border-color: var(--accent);
  color: var(--text-main);
}
.ov-key {
  width: 17px;
  height: 17px;
  border-radius: 3px;
  background: var(--bg-code);
  border: 1px solid var(--border-strong);
  font-family: ui-monospace, monospace;
  font-size: 10px;
  font-weight: 700;
  color: var(--accent);
  display: inline-flex;
  align-items: center;
  justify-content: center;
  flex-shrink: 0;
}
.ov-btn.active .ov-key {
  background: var(--accent);
  color: #081018;
  border-color: var(--accent);
}

/* Hierarchical Concept Tree */
.tree-root-btn {
  width: 100%;
  text-align: left;
  padding: 6px 8px;
  border-radius: 5px;
  border: 1px solid transparent;
  background: var(--bg-elev);
  color: var(--text-sec);
  cursor: pointer;
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 6px;
  margin-bottom: 4px;
}
.tree-root-btn:hover { background: var(--bg-hover); color: var(--text-main); }
.tree-root-btn.active {
  background: var(--accent-soft);
  border-color: var(--accent);
  color: var(--text-main);
}
.tree-left {
  display: flex;
  align-items: center;
  gap: 7px;
  min-width: 0;
}
.lvl-pill {
  font-family: ui-monospace, monospace;
  font-size: 9.5px;
  font-weight: 700;
  padding: 1px 4px;
  border-radius: 3px;
  background: var(--bg-code);
  border: 1px solid var(--border-strong);
  color: var(--accent);
  flex-shrink: 0;
}
.tree-title {
  font-size: 11.8px;
  font-weight: 600;
  overflow: hidden;
  text-overflow: ellipsis;
  white-space: nowrap;
}
.domain-group {
  margin-bottom: 4px;
  border: 1px solid var(--border);
  border-radius: 5px;
  background: var(--bg-elev);
  overflow: hidden;
}
.domain-summary {
  padding: 5px 7px;
  cursor: pointer;
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 5px;
  list-style: none;
  font-size: 11.6px;
  font-weight: 600;
  color: var(--text-sec);
}
.domain-summary::-webkit-details-marker { display: none; }
.domain-summary:hover { background: var(--bg-hover); color: var(--text-main); }
.domain-group.has-active > .domain-summary { color: var(--text-main); background: rgba(56, 189, 248, 0.08); }
.dom-num {
  width: 18px;
  height: 18px;
  border-radius: 4px;
  background: var(--bg-code);
  border: 1px solid var(--border-strong);
  font-family: ui-monospace, monospace;
  font-size: 10.5px;
  font-weight: 700;
  color: var(--accent);
  display: inline-flex;
  align-items: center;
  justify-content: center;
  flex-shrink: 0;
}
.dom-badges {
  display: flex;
  align-items: center;
  gap: 3px;
  flex-shrink: 0;
}
.micro-cnt {
  font-family: ui-monospace, monospace;
  font-size: 9.2px;
  font-weight: 700;
  padding: 0 3px;
  border-radius: 3px;
}
.micro-cnt.u { color: var(--st-univ-fg); background: var(--st-univ-bg); }
.micro-cnt.s { color: var(--st-seed-fg); background: rgba(20, 184, 166, 0.16); }
.micro-cnt.p { color: var(--st-stagea-fg); background: var(--st-stagea-bg); }

.sheet-sublist {
  border-top: 1px solid var(--border);
  background: var(--bg-code);
  padding: 3px 4px;
  display: flex;
  flex-direction: column;
  gap: 2px;
}
.sheet-item {
  width: 100%;
  border: 1px solid transparent;
  border-radius: 4px;
  background: transparent;
  padding: 4px 6px;
  text-align: left;
  cursor: pointer;
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 5px;
  color: var(--text-sec);
  font-size: 11.2px;
}
.sheet-item:hover { background: var(--bg-hover); color: var(--text-main); }
.sheet-item.active {
  background: var(--accent-soft);
  border-color: var(--accent);
  color: var(--text-main);
  font-weight: 600;
}

/* Status filter pills */
.status-filters {
  display: grid;
  grid-template-columns: 1fr 1fr;
  gap: 4px;
}
.st-filter-btn {
  padding: 3.5px 6px;
  border-radius: 4px;
  border: 1px solid var(--border);
  background: var(--bg-elev);
  color: var(--text-sec);
  font-size: 10.6px;
  font-weight: 600;
  cursor: pointer;
  text-align: left;
  display: flex;
  align-items: center;
  gap: 5px;
  white-space: nowrap;
  overflow: hidden;
  text-overflow: ellipsis;
}
.st-filter-btn:hover { border-color: var(--border-strong); }
.st-filter-btn.active { border-color: var(--accent); background: var(--accent-soft); color: var(--text-main); }
.st-filter-btn.span2 { grid-column: span 2; }
.dot { width: 7px; height: 7px; border-radius: 50%; display: inline-block; flex-shrink: 0; }
.dot.univ { background: var(--st-univ-bd); }
.dot.seed { background: linear-gradient(90deg, #14b8a6 50%, #f59e0b 50%); }
.dot.stagea { background: var(--st-stagea-bd); }
.dot.ext { background: var(--st-ext-mnt-bd); }
.dot.budget { background: var(--st-budget-bd); }
.dot.rej { background: var(--st-rej-bd); }

/* Module browser */
.mod-tree {
  padding: 8px 10px 18px;
  flex: 1;
}
.mod-filter-input {
  width: 100%;
  padding: 4px 7px;
  margin-bottom: 6px;
  border-radius: 4px;
  border: 1px solid var(--border-strong);
  background: var(--bg-code);
  color: var(--text-main);
  font-family: ui-monospace, monospace;
  font-size: 11px;
  outline: none;
}
.mod-filter-input:focus { border-color: var(--accent); }
.mod-group {
  margin-bottom: 4px;
  border: 1px solid var(--border);
  border-radius: 5px;
  background: var(--bg-elev);
  overflow: hidden;
}
.mod-summary {
  padding: 4.5px 7px;
  font-size: 11px;
  font-weight: 600;
  cursor: pointer;
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 5px;
  list-style: none;
}
.mod-summary::-webkit-details-marker { display: none; }
.mod-summary:hover { background: var(--bg-hover); }
.mod-name {
  font-family: ui-monospace, monospace;
  font-size: 10.6px;
  color: var(--text-main);
  overflow: hidden;
  text-overflow: ellipsis;
  white-space: nowrap;
}
.mod-meta { display: flex; align-items: center; gap: 3px; flex-shrink: 0; }
.mini-tag {
  font-family: ui-monospace, monospace;
  font-size: 9px;
  padding: 1px 4px;
  border-radius: 3px;
  font-weight: 700;
}
.mini-tag.ve { background: var(--st-univ-bg); color: var(--st-univ-fg); }
.mini-tag.vs { background: var(--accent-soft); color: var(--accent); }
.mini-tag.unreach { background: var(--st-rej-bg); color: var(--st-rej-fg); }

.decl-list {
  border-top: 1px solid var(--border);
  background: var(--bg-code);
  max-height: 200px;
  overflow-y: auto;
  padding: 2px 0;
}
.decl-row {
  display: flex;
  align-items: center;
  gap: 3px;
  padding: 2px 6px;
}
.decl-row:hover { background: var(--bg-hover); }
.decl-item {
  flex: 1;
  min-width: 0;
  border: none;
  background: transparent;
  padding: 2px 2px;
  text-align: left;
  cursor: pointer;
  display: flex;
  align-items: center;
  gap: 5px;
  color: var(--text-sec);
  font-family: ui-monospace, monospace;
  font-size: 10.5px;
}
.decl-item:hover { color: var(--text-main); }
.cone-mini-btn {
  border: 1px solid var(--border);
  background: var(--bg-elev);
  color: var(--accent);
  font-size: 10px;
  padding: 0px 4px;
  border-radius: 3px;
  cursor: pointer;
  flex-shrink: 0;
}
.cone-mini-btn:hover { border-color: var(--accent); background: var(--accent-soft); }

.grade-ico {
  font-size: 10px;
  flex-shrink: 0;
}
.grade-ico.universal_theorem { color: var(--st-univ-fg); }
.grade-ico.conditional_reduction { color: var(--accent); }
.grade-ico.closed_instance_seed { color: var(--st-stagea-fg); }

.kind-pill {
  font-family: ui-monospace, monospace;
  font-size: 9.3px;
  font-weight: 700;
  text-transform: lowercase;
  padding: 0 4px;
  border-radius: 3px;
  background: rgba(148, 163, 184, 0.13);
  flex-shrink: 0;
}
.kind-pill.theorem, .kind-pill.thm { color: var(--kd-thm); }
.kind-pill.structure, .kind-pill.struct { color: var(--kd-struct); }
.kind-pill.inductive, .kind-pill.ind { color: var(--kd-ind); }
.kind-pill.def, .kind-pill.abbrev { color: var(--kd-def); }
.kind-pill.rule { color: var(--kd-rule); }
.kind-pill.mod { color: var(--kd-mod); }
.kind-pill.probe { color: var(--kd-probe); }
.kind-pill.ext { color: var(--kd-ext); }
.kind-pill.morgue { color: var(--kd-morgue); }
.kind-pill.budget { color: var(--kd-budget); }

/* Center spatial canvas column */
.center-stage {
  display: flex;
  flex-direction: column;
  height: 100%;
  min-width: 0;
  background: var(--bg-canvas);
}
.stage-bar {
  padding: 6px 11px;
  background: var(--bg-panel);
  border-bottom: 1px solid var(--border);
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 10px;
}
.stage-title-wrap { min-width: 0; flex: 1; }
.stage-title-row { display: flex; align-items: center; gap: 6px; }
.stage-title {
  font-size: 13.2px;
  font-weight: 700;
  color: var(--text-main);
  white-space: nowrap;
  overflow: hidden;
  text-overflow: ellipsis;
}
.stage-thesis {
  font-size: 11.2px;
  color: var(--text-muted);
  white-space: nowrap;
  overflow: hidden;
  text-overflow: ellipsis;
}
.stage-controls {
  display: flex;
  align-items: center;
  gap: 4px;
  flex-shrink: 0;
}

/* Interactive Workload & Roofline Scenario Bar */
.roofline-bar {
  display: none;
  flex-direction: column;
  gap: 7px;
  padding: 8px 11px;
  background: var(--bg-elev);
  border-bottom: 1px solid var(--border-strong);
  font-size: 11.2px;
}
.roofline-bar.open { display: flex; }
.rf-top-row {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 8px;
}
.rf-ctrl {
  display: inline-flex;
  align-items: center;
  gap: 5px;
  background: var(--bg-code);
  border: 1px solid var(--border);
  border-radius: 4px;
  padding: 3px 6px;
}
.rf-ctrl label {
  font-size: 10px;
  text-transform: uppercase;
  font-weight: 700;
  color: var(--text-dim);
  white-space: nowrap;
}
.rf-select {
  background: transparent;
  border: none;
  color: var(--text-main);
  font-family: ui-monospace, monospace;
  font-size: 11px;
  font-weight: 600;
  outline: none;
  cursor: pointer;
}
.rf-select option { background: var(--bg-panel); color: var(--text-main); }
.rf-slider {
  width: 72px;
  accent-color: var(--accent);
  cursor: pointer;
}
.rf-val {
  font-family: ui-monospace, monospace;
  font-size: 10.8px;
  font-weight: 700;
  color: var(--accent);
  min-width: 24px;
  text-align: right;
}
.rf-seg {
  display: inline-flex;
  border-radius: 3px;
  overflow: hidden;
  border: 1px solid var(--border-strong);
}
.rf-seg button {
  border: none;
  background: var(--bg-elev);
  color: var(--text-muted);
  font-family: ui-monospace, monospace;
  font-size: 10px;
  font-weight: 700;
  padding: 2px 6px;
  cursor: pointer;
}
.rf-seg button.active {
  background: var(--accent);
  color: #071018;
}
.rf-bottleneck-pill {
  margin-left: auto;
  font-family: ui-monospace, monospace;
  font-size: 10.5px;
  font-weight: 700;
  padding: 3px 8px;
  border-radius: 4px;
  border: 1px solid;
}
.rf-bottleneck-pill.dram { color: var(--ov-dram); background: var(--ov-dram-bg); border-color: var(--ov-dram); }
.rf-bottleneck-pill.compute { color: var(--ov-compute); background: var(--ov-compute-bg); border-color: var(--ov-compute); }
.rf-bottleneck-pill.hash { color: var(--ov-hash); background: var(--ov-hash-bg); border-color: var(--ov-hash); }
.rf-bottleneck-pill.verifier { color: var(--ov-verify); background: var(--ov-verify-bg); border-color: var(--ov-verify); }

.rf-vector-grid {
  display: grid;
  grid-template-columns: repeat(4, minmax(0, 1fr));
  gap: 6px;
}
.rf-row-card {
  background: var(--bg-code);
  border: 1px solid var(--border);
  border-radius: 5px;
  padding: 5px 7px;
  display: flex;
  flex-direction: column;
  gap: 2px;
}
.rf-row-card.theory { border-color: var(--accent); }
.rf-row-card.quarantine { border-color: var(--st-stagea-bd); }
.rf-row-title {
  display: flex;
  justify-content: space-between;
  align-items: center;
  font-size: 10px;
  font-weight: 700;
  text-transform: uppercase;
  color: var(--text-dim);
}
.rf-row-main {
  font-family: ui-monospace, monospace;
  font-size: 11.4px;
  font-weight: 700;
  color: var(--text-main);
}
.rf-row-sub {
  font-family: ui-monospace, monospace;
  font-size: 10px;
  color: var(--text-muted);
  line-height: 1.32;
}
.quarantine-tag {
  font-family: ui-monospace, monospace;
  font-size: 9.2px;
  font-weight: 700;
  padding: 1px 4px;
  border-radius: 3px;
  background: var(--st-stagea-bg);
  color: var(--st-stagea-fg);
  border: 1px solid var(--st-stagea-bd);
}

/* Canvas Viewport */
.canvas-viewport {
  position: relative;
  flex: 1;
  min-height: 0;
  overflow: hidden;
  background-color: var(--bg-canvas);
  background-image: radial-gradient(var(--grid-dot) 1px, transparent 1px);
  background-size: 18px 18px;
  cursor: grab;
}
.canvas-viewport.dragging { cursor: grabbing; }
#concept-svg {
  width: 100%;
  height: 100%;
  display: block;
  user-select: none;
}

/* SVG Zones */
.svg-zone-rect {
  fill: var(--zone-core-bg);
  stroke: var(--zone-core-bd);
  rx: 8px;
  ry: 8px;
  stroke-width: 1.2px;
  stroke-dasharray: 5 4;
}
.svg-zone-rect.rail { fill: var(--rail-bg); stroke: var(--rail-bd); stroke-dasharray: none; }
.svg-zone-rect.core { fill: var(--zone-core-bg); stroke: var(--zone-core-bd); }
.svg-zone-rect.proof { fill: var(--zone-proof-bg); stroke: var(--zone-proof-bd); }
.svg-zone-rect.os { fill: var(--zone-os-bg); stroke: var(--zone-os-bd); }
.svg-zone-rect.ext { fill: var(--zone-ext-bg); stroke: var(--zone-ext-bd); }
.svg-zone-rect.budget { fill: var(--zone-budget-bg); stroke: var(--zone-budget-bd); }
.svg-zone-rect.morgue { fill: var(--zone-morgue-bg); stroke: var(--zone-morgue-bd); }
.svg-zone-label {
  font-size: 10.2px;
  font-weight: 700;
  letter-spacing: 0.07em;
  fill: var(--text-dim);
}

/* SVG Pinned Parent Port Rails */
.svg-rail-track {
  fill: var(--rail-bg);
  stroke: var(--rail-bd);
  stroke-width: 1px;
  rx: 6px;
}
.svg-rail-hdr {
  font-family: ui-monospace, monospace;
  font-size: 9px;
  font-weight: 700;
  letter-spacing: 0.08em;
  fill: var(--accent);
}
.svg-port-group { cursor: pointer; }
.svg-port-card {
  fill: var(--bg-elev);
  stroke: var(--accent);
  stroke-width: 1.3px;
  rx: 5px;
}
.svg-port-group:hover .svg-port-card {
  fill: var(--accent-soft);
  stroke-width: 2.1px;
}
.svg-port-title {
  font-family: ui-monospace, monospace;
  font-size: 10px;
  font-weight: 700;
  fill: var(--text-main);
}
.svg-port-hint {
  font-family: ui-monospace, monospace;
  font-size: 8.8px;
  fill: var(--text-muted);
}
.svg-port-wire {
  fill: none;
  stroke: var(--accent);
  stroke-width: 1.2px;
  stroke-dasharray: 4 3;
  opacity: 0.55;
  pointer-events: none;
}
.svg-port-wire.active {
  stroke-width: 2.4px;
  stroke-dasharray: none;
  opacity: 1;
}

/* SVG Edges */
.svg-edge-path {
  fill: none;
  stroke: var(--border-strong);
  stroke-width: 1.7px;
  transition: opacity 0.14s, stroke 0.14s, stroke-width 0.14s;
}
.svg-edge-path.probe, .svg-edge-path.stage_a { stroke: var(--st-stagea-bd); stroke-dasharray: 5 3; }
.svg-edge-path.ext { stroke: var(--st-ext-mnt-bd); }
.svg-edge-path.budget { stroke: var(--st-budget-bd); stroke-dasharray: 4 3; }
.svg-edge-path.rejected { stroke: var(--st-rej-bd); stroke-dasharray: 3 3; }
.svg-edge-path.portwire { stroke: var(--accent); stroke-dasharray: 4 3; opacity: 0.72; }
.svg-edge-group { cursor: pointer; }
.svg-edge-group.dimmed { opacity: 0.15; }
.svg-edge-group.upstream .svg-edge-path { stroke: #38bdf8; stroke-width: 2.7px; stroke-dasharray: none; }
.svg-edge-group.downstream .svg-edge-path { stroke: #34d399; stroke-width: 2.7px; stroke-dasharray: none; }
.svg-edge-group.selected .svg-edge-path { stroke: var(--st-stagea-fg); stroke-width: 3.1px; }

.svg-edge-pill {
  fill: var(--pill-bg);
  stroke: var(--border-strong);
  stroke-width: 1px;
  rx: 8px;
  ry: 8px;
}
.svg-edge-group:hover .svg-edge-pill,
.svg-edge-group.selected .svg-edge-pill {
  stroke: var(--accent);
  stroke-width: 1.8px;
}
.svg-edge-text {
  font-family: "JetBrains Mono", "SF Mono", ui-monospace, monospace;
  font-size: 10px;
  font-weight: 600;
  fill: var(--text-sec);
  text-anchor: middle;
  dominant-baseline: central;
}

/* SVG Nodes (7-state truth + 4 overlays) */
.svg-node { cursor: pointer; transition: opacity 0.14s; }
.svg-node.dimmed { opacity: 0.2; }
.svg-node-card {
  rx: 7px;
  ry: 7px;
  stroke-width: 1.65px;
  transition: stroke-width 0.12s, stroke 0.15s, fill 0.15s;
}
.svg-node.mechanized_universal .svg-node-card { fill: var(--st-univ-fill); stroke: var(--st-univ-bd); }
.svg-node.mechanized_seed .svg-node-card { fill: var(--st-seed-fill); stroke: url(#grad-seed-border); stroke-width: 2px; }
.svg-node.stage_a .svg-node-card { fill: var(--st-stagea-fill); stroke: var(--st-stagea-bd); stroke-dasharray: 6 3; }
.svg-node.external_unmounted .svg-node-card { fill: var(--st-ext-unm-fill); stroke: var(--st-ext-unm-bd); stroke-dasharray: 5 3; }
.svg-node.external_mounted .svg-node-card { fill: var(--st-ext-mnt-fill); stroke: var(--st-ext-mnt-bd); }
.svg-node.design_budget .svg-node-card { fill: var(--st-budget-fill); stroke: var(--st-budget-bd); stroke-dasharray: 4 3; }
.svg-node.cold_water_rejected .svg-node-card { fill: var(--st-rej-fill); stroke: var(--st-rej-bd); stroke-dasharray: 3 3; }

/* In-Place Overlay Re-Coloring (positions never change) */
.svg-node.ov-p-dram .svg-node-card { stroke: var(--ov-dram) !important; stroke-width: 2.5px; stroke-dasharray: none !important; }
.svg-node.ov-p-compute .svg-node-card { stroke: var(--ov-compute) !important; stroke-width: 2.2px; }
.svg-node.ov-p-hash .svg-node-card { stroke: var(--ov-hash) !important; stroke-width: 2.2px; }
.svg-node.ov-p-verifier .svg-node-card { stroke: var(--ov-verify) !important; stroke-width: 2.2px; }

.svg-node.ov-c-clean .svg-node-card { stroke: var(--st-univ-bd) !important; stroke-width: 2.3px; }
.svg-node.ov-c-axiom .svg-node-card { stroke: var(--accent) !important; stroke-width: 2.1px; }
.svg-node.ov-c-warn .svg-node-card { stroke: var(--st-stagea-bd) !important; stroke-width: 2.2px; }

.svg-node.ov-w-heavy .svg-node-card { stroke: var(--st-univ-bd) !important; stroke-width: 2.6px; }
.svg-node.ov-w-gem .svg-node-card { stroke: var(--st-stagea-bd) !important; stroke-width: 2.4px; }
.svg-node.ov-w-purge .svg-node-card { stroke: var(--st-rej-bd) !important; stroke-width: 2.2px; }

.svg-node:hover .svg-node-card { stroke-width: 2.6px; }
.svg-node.selected .svg-node-card {
  stroke: var(--accent) !important;
  stroke-width: 3.1px !important;
  stroke-dasharray: none !important;
}
.svg-node.upstream .svg-node-card { stroke: #38bdf8; stroke-width: 2.4px; }
.svg-node.downstream .svg-node-card { stroke: #34d399; stroke-width: 2.4px; }
.svg-node.cone-upstream .svg-node-card {
  stroke: #06b6d4 !important;
  stroke-width: 2.8px !important;
  stroke-dasharray: none !important;
  filter: drop-shadow(0 0 6px rgba(6, 182, 212, 0.42));
}
.svg-node.cone-downstream .svg-node-card {
  stroke: #f59e0b !important;
  stroke-width: 2.8px !important;
  stroke-dasharray: none !important;
  filter: drop-shadow(0 0 6px rgba(245, 158, 11, 0.38));
}
.svg-node.cone-both .svg-node-card {
  stroke: #10b981 !important;
  stroke-width: 2.9px !important;
  stroke-dasharray: none !important;
  filter: drop-shadow(0 0 7px rgba(16, 185, 129, 0.45));
}
.svg-node.cow-frame-skipped {
  opacity: 0.27;
  filter: saturate(0.4);
}
.svg-edge-group.cone-upstream .svg-edge-path {
  stroke: #06b6d4 !important;
  stroke-width: 2.7px !important;
  stroke-dasharray: none !important;
}
.svg-edge-group.cone-downstream .svg-edge-path {
  stroke: #f59e0b !important;
  stroke-width: 2.7px !important;
  stroke-dasharray: none !important;
}
.svg-multiselect-badge {
  fill: var(--accent);
  stroke: var(--bg-canvas);
  stroke-width: 1.2px;
}
.svg-multiselect-txt {
  font-family: ui-monospace, monospace;
  font-size: 9px;
  font-weight: 800;
  fill: #071018;
  text-anchor: middle;
  dominant-baseline: central;
}

/* Floating Multi-Select & Obligation-Cone Stats Pill */
.selection-cone-pill {
  position: absolute;
  top: 10px;
  right: 12px;
  z-index: 25;
  display: none;
  flex-direction: column;
  gap: 5px;
  max-width: 470px;
  padding: 7px 10px;
  border-radius: 7px;
  background: var(--bg-panel);
  border: 1px solid var(--border-strong);
  box-shadow: var(--shadow-lg);
  font-size: 11px;
  color: var(--text-sec);
}
.selection-cone-pill.visible { display: flex; }
.scp-top {
  display: flex;
  align-items: center;
  flex-wrap: wrap;
  gap: 6px;
}
.scp-count {
  font-family: ui-monospace, monospace;
  font-size: 10.6px;
  font-weight: 700;
  padding: 2px 7px;
  border-radius: 4px;
  background: var(--accent-soft);
  color: var(--accent);
  border: 1px solid var(--accent);
}
.scp-stats {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 7px;
  font-family: ui-monospace, monospace;
  font-size: 10.2px;
}
.scp-stat-up { color: #22d3ee; font-weight: 700; }
.scp-stat-down { color: #fbbf24; font-weight: 700; }
.scp-stat-cow { color: var(--st-univ-fg); font-weight: 700; }
.scp-hint { font-size: 9.8px; color: var(--text-dim); }

/* Capability-Polled GatedAffordance Workbench Bar */
.affordance-bar {
  display: flex;
  flex-direction: column;
  gap: 6px;
  padding: 7px 9px;
  border-radius: 6px;
  background: var(--bg-elev);
  border: 1px solid var(--border-strong);
  flex-shrink: 0;
}
.aff-bar-hdr {
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 6px;
  font-size: 9.8px;
  font-weight: 700;
  text-transform: uppercase;
  letter-spacing: 0.06em;
  color: var(--text-dim);
}
.aff-btn-row {
  display: grid;
  grid-template-columns: 1fr 1fr 1.25fr;
  gap: 5px;
}
.aff-btn {
  display: flex;
  flex-direction: column;
  align-items: flex-start;
  gap: 2px;
  padding: 5px 7px;
  border-radius: 5px;
  border: 1px solid var(--border-strong);
  background: var(--bg-code);
  color: var(--text-sec);
  cursor: pointer;
  text-align: left;
  transition: border-color 0.14s, background 0.14s;
}
.aff-btn:hover { background: var(--bg-hover); color: var(--text-main); }
.aff-btn.active { border-color: var(--accent); background: var(--accent-soft); }
.aff-btn.admit { border-left: 3px solid var(--st-univ-bd); }
.aff-btn.refuse { border-left: 3px solid var(--st-stagea-bd); }
.aff-btn.want-primary {
  border-color: var(--accent);
  border-left: 3px solid var(--accent);
  background: var(--accent-soft);
  color: var(--text-main);
}
.aff-btn.want-primary:hover { filter: brightness(1.12); }
.aff-tag {
  font-family: ui-monospace, monospace;
  font-size: 9.4px;
  font-weight: 700;
  display: flex;
  width: 100%;
  justify-content: space-between;
  align-items: center;
}
.aff-tag .admit-lbl { color: var(--st-univ-fg); }
.aff-tag .refuse-lbl { color: var(--st-stagea-fg); }
.aff-name {
  font-size: 10.6px;
  font-weight: 700;
  color: var(--text-main);
}
.aff-drawer {
  padding: 7px 8px;
  border-radius: 5px;
  background: var(--bg-code);
  border: 1px solid var(--border);
  font-size: 10.8px;
  color: var(--text-sec);
  display: flex;
  flex-direction: column;
  gap: 4px;
}
.aff-drawer ul { margin-left: 15px; }
.aff-drawer li { margin-bottom: 2px; }

/* System D Polarity & Poly_D Cut-DP Explorer */
.cutdp-wrap {
  display: flex;
  flex-direction: column;
  gap: 8px;
}
.cutdp-preset-row {
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 6px;
}
.cutdp-preset-sel {
  flex: 1;
  min-width: 0;
  background: var(--bg-code);
  color: var(--text-main);
  border: 1px solid var(--border-strong);
  border-radius: 4px;
  padding: 4px 7px;
  font-family: ui-monospace, monospace;
  font-size: 10.5px;
  font-weight: 600;
  outline: none;
}
.cutdp-slider-box {
  background: var(--bg-code);
  border: 1px solid var(--border);
  border-radius: 5px;
  padding: 7px 9px;
  display: flex;
  flex-direction: column;
  gap: 5px;
}
.cutdp-slider {
  width: 100%;
  accent-color: var(--accent);
  cursor: pointer;
}
.cutdp-stops {
  display: grid;
  grid-template-columns: repeat(4, 1fr);
  gap: 3px;
  font-family: ui-monospace, monospace;
  font-size: 9.3px;
}
.cutdp-stop-btn {
  border: 1px solid transparent;
  background: transparent;
  color: var(--text-dim);
  border-radius: 3px;
  padding: 2px 3px;
  cursor: pointer;
  text-align: center;
  font-family: inherit;
  font-size: inherit;
  font-weight: 600;
}
.cutdp-stop-btn:hover { color: var(--text-main); background: var(--bg-hover); }
.cutdp-stop-btn.active {
  color: var(--accent);
  border-color: var(--accent);
  background: var(--accent-soft);
}
.cutdp-stop-btn.optimal.active {
  color: var(--st-univ-fg);
  border-color: var(--st-univ-bd);
  background: var(--st-univ-bg);
}
.cutdp-metrics {
  display: flex;
  flex-direction: column;
  gap: 6px;
}
.cutdp-metric {
  display: flex;
  flex-direction: column;
  gap: 2px;
}
.cutdp-metric-hdr {
  display: flex;
  justify-content: space-between;
  align-items: baseline;
  gap: 6px;
  font-size: 10.4px;
}
.cutdp-metric-lbl { color: var(--text-muted); font-weight: 600; }
.cutdp-metric-val { font-family: ui-monospace, monospace; font-weight: 700; color: var(--text-main); }
.cutdp-bar-track {
  height: 7px;
  border-radius: 4px;
  background: var(--bg-code);
  border: 1px solid var(--border);
  overflow: hidden;
}
.cutdp-bar-fill {
  height: 100%;
  border-radius: 3px;
  transition: width 220ms cubic-bezier(0.22, 1, 0.36, 1), background-color 180ms ease;
}
.cutdp-bar-fill.cells { background: linear-gradient(90deg, #10b981, #38bdf8); }
.cutdp-bar-fill.deg { background: linear-gradient(90deg, #38bdf8, #a855f7); }
.cutdp-bar-fill.deg-warn { background: linear-gradient(90deg, #f59e0b, #ef4444); }
.cutdp-bar-fill.ops { background: linear-gradient(90deg, #06b6d4, #3b82f6); }
.cutdp-bar-fill.rbr-zero { background: #10b981; }
.cutdp-bar-fill.rbr-loss { background: #f59e0b; }
.cutdp-note {
  font-size: 10.5px;
  line-height: 1.38;
  padding: 5px 7px;
  border-radius: 4px;
  border-left: 3px solid var(--accent);
  background: var(--bg-code);
  color: var(--text-sec);
}
.cutdp-note.optimal {
  border-left-color: var(--st-univ-bd);
  background: var(--st-univ-bg);
  color: var(--text-main);
}
.cutdp-note.tradeoff {
  border-left-color: var(--st-stagea-bd);
  background: var(--st-stagea-bg);
  color: var(--text-main);
}

/* Preamble Export Modal */
.preamble-textarea {
  width: 100%;
  min-height: 390px;
  background: var(--bg-code);
  color: var(--text-main);
  border: 1px solid var(--border-strong);
  border-radius: 6px;
  padding: 10px 12px;
  font-family: "JetBrains Mono", "SF Mono", ui-monospace, monospace;
  font-size: 11px;
  line-height: 1.45;
  resize: vertical;
  outline: none;
}
.preamble-textarea:focus { border-color: var(--accent); }

.svg-node-kbadge {
  font-family: "JetBrains Mono", "SF Mono", ui-monospace, monospace;
  font-size: 9.2px;
  font-weight: 700;
  text-transform: uppercase;
}
.svg-node.mechanized_universal .svg-node-kbadge { fill: var(--st-univ-fg); }
.svg-node.mechanized_seed .svg-node-kbadge { fill: var(--st-seed-fg); }
.svg-node.stage_a .svg-node-kbadge { fill: var(--st-stagea-fg); }
.svg-node.external_unmounted .svg-node-kbadge { fill: var(--st-ext-unm-fg); }
.svg-node.external_mounted .svg-node-kbadge { fill: var(--st-ext-mnt-fg); }
.svg-node.design_budget .svg-node-kbadge { fill: var(--st-budget-fg); }
.svg-node.cold_water_rejected .svg-node-kbadge { fill: var(--st-rej-fg); }

.svg-portal-rect {
  fill: var(--accent-soft);
  stroke: var(--accent);
  stroke-width: 0.9px;
  rx: 4px;
}
.svg-portal-text {
  font-family: "JetBrains Mono", "SF Mono", ui-monospace, monospace;
  font-size: 9px;
  font-weight: 700;
  fill: var(--accent);
}
.svg-ov-pill {
  fill: var(--pill-bg);
  stroke: var(--border-strong);
  stroke-width: 0.9px;
  rx: 4px;
}
.svg-ov-pill-txt {
  font-family: ui-monospace, monospace;
  font-size: 8.8px;
  font-weight: 700;
  fill: var(--text-main);
}
.svg-node-title { font-size: 12.8px; font-weight: 700; fill: var(--text-main); }
.svg-node-sub { font-family: ui-monospace, monospace; font-size: 10.2px; fill: var(--text-sec); }
.svg-node-sub2 { font-family: ui-monospace, monospace; font-size: 9.8px; fill: var(--text-muted); }

.canvas-hud {
  position: absolute;
  left: 10px;
  bottom: 8px;
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 8px;
  padding: 4px 9px;
  border-radius: 5px;
  background: var(--bg-panel);
  border: 1px solid var(--border);
  font-size: 10.8px;
  color: var(--text-muted);
  pointer-events: none;
  opacity: 0.94;
}
.cone-key { display: inline-flex; align-items: center; gap: 4px; }
.cone-swatch { width: 9px; height: 3px; border-radius: 2px; display: inline-block; }

/* Bottom collapsible ledger strip */
.bottom-drawer {
  height: 164px;
  background: var(--bg-panel);
  border-top: 1px solid var(--border);
  display: flex;
  flex-direction: column;
}
.bottom-drawer.collapsed { height: 29px; }
.drawer-hdr {
  height: 29px;
  padding: 0 11px;
  display: flex;
  align-items: center;
  justify-content: space-between;
  background: var(--bg-elev);
  border-bottom: 1px solid var(--border);
  cursor: pointer;
  user-select: none;
  flex-shrink: 0;
}
.drawer-title { font-size: 11.2px; font-weight: 700; color: var(--text-sec); }
.drawer-table-wrap { flex: 1; overflow-y: auto; }
.bottom-drawer.collapsed .drawer-table-wrap { display: none; }
.matrix-table { width: 100%; border-collapse: collapse; font-size: 11.2px; }
.matrix-table th {
  position: sticky;
  top: 0;
  background: var(--bg-panel);
  color: var(--text-dim);
  font-size: 10px;
  text-transform: uppercase;
  letter-spacing: 0.05em;
  text-align: left;
  padding: 5px 9px;
  border-bottom: 1px solid var(--border);
}
.matrix-table td {
  padding: 5px 9px;
  border-bottom: 1px solid var(--border);
  color: var(--text-sec);
  vertical-align: top;
}
.matrix-table tr { cursor: pointer; }
.matrix-table tbody tr:hover { background: var(--bg-hover); }
.matrix-table tbody tr.active-row { background: var(--accent-soft); }
.matrix-table td:first-child {
  font-family: ui-monospace, monospace;
  font-weight: 600;
  color: var(--text-main);
  white-space: nowrap;
}

/* Right rustdoc Inspector */
.inspector {
  background: var(--bg-panel);
  border-left: 1px solid var(--border);
  overflow-y: auto;
  padding: 12px 13px 28px;
  display: flex;
  flex-direction: column;
  gap: 10px;
  min-height: 0;
}
.insp-head {
  border-bottom: 1px solid var(--border);
  padding-bottom: 9px;
  flex-shrink: 0;
}
.insp-badges {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 5px;
  margin-bottom: 6px;
}
.honesty-badge {
  font-size: 10.3px;
  font-weight: 700;
  padding: 2px 7px;
  border-radius: 4px;
  border: 1px solid;
  letter-spacing: 0.01em;
}
.honesty-badge.mechanized_universal { color: var(--st-univ-fg); background: var(--st-univ-bg); border-color: var(--st-univ-bd); }
.honesty-badge.mechanized_seed { color: var(--text-main); background: var(--st-seed-bg); border-color: var(--st-seed-bd); }
.honesty-badge.stage_a { color: var(--st-stagea-fg); background: var(--st-stagea-bg); border-color: var(--st-stagea-bd); border-style: dashed; }
.honesty-badge.external_unmounted { color: var(--st-ext-unm-fg); background: var(--st-ext-unm-bg); border-color: var(--st-ext-unm-bd); border-style: dashed; }
.honesty-badge.external_mounted { color: var(--st-ext-mnt-fg); background: var(--st-ext-mnt-bg); border-color: var(--st-ext-mnt-bd); }
.honesty-badge.design_budget { color: var(--st-budget-fg); background: var(--st-budget-bg); border-color: var(--st-budget-bd); border-style: dashed; }
.honesty-badge.cold_water_rejected { color: var(--st-rej-fg); background: var(--st-rej-bg); border-color: var(--st-rej-bd); }

.portal-jump-btn {
  font-size: 10.5px;
  font-weight: 700;
  padding: 2px 8px;
  border-radius: 4px;
  border: 1px solid var(--accent);
  background: var(--accent-soft);
  color: var(--accent);
  cursor: pointer;
}
.portal-jump-btn:hover { filter: brightness(1.15); }

.insp-title {
  font-size: 15.5px;
  font-weight: 700;
  color: var(--text-main);
  letter-spacing: -0.01em;
  line-height: 1.28;
}
.insp-sub {
  margin-top: 3px;
  font-family: ui-monospace, monospace;
  font-size: 11px;
  color: var(--text-muted);
}

.insp-card {
  border: 1px solid var(--border);
  border-radius: 6px;
  background: var(--bg-elev);
  overflow: hidden;
  flex-shrink: 0;
}
.insp-card-hdr {
  padding: 6px 10px;
  font-size: 10.2px;
  font-weight: 700;
  text-transform: uppercase;
  letter-spacing: 0.06em;
  color: var(--text-dim);
  border-bottom: 1px solid var(--border);
  background: rgba(148, 163, 184, 0.04);
  display: flex;
  justify-content: space-between;
  align-items: center;
  gap: 6px;
}
.insp-card-body {
  padding: 8px 10px;
  font-size: 12px;
  color: var(--text-sec);
}

/* Callouts */
.callout {
  border-radius: 6px;
  padding: 8px 10px;
  font-size: 11.8px;
  border: 1px solid;
  flex-shrink: 0;
}
.callout.probe { background: var(--st-stagea-bg); border-color: var(--st-stagea-bd); color: var(--text-main); }
.callout.rejected { background: var(--st-rej-bg); border-color: var(--st-rej-bd); color: var(--text-main); }
.callout.downgrade { background: var(--st-budget-bg); border-color: var(--st-budget-bd); color: var(--text-main); }
.callout-title {
  font-size: 10.3px;
  font-weight: 700;
  text-transform: uppercase;
  letter-spacing: 0.05em;
  margin-bottom: 3px;
}
.callout.probe .callout-title { color: var(--st-stagea-fg); }
.callout.rejected .callout-title { color: var(--st-rej-fg); }
.callout.downgrade .callout-title { color: var(--st-budget-fg); }

/* RealizesTheory Checkpoints */
.ckpt-progress {
  height: 6px;
  border-radius: 3px;
  background: var(--bg-code);
  border: 1px solid var(--border);
  overflow: hidden;
  margin-bottom: 7px;
}
.ckpt-progress-bar {
  height: 100%;
  background: linear-gradient(90deg, var(--st-univ-bd), var(--accent));
}
.ckpt-list { display: flex; flex-direction: column; gap: 5px; }
.ckpt-row {
  display: flex;
  align-items: flex-start;
  justify-content: space-between;
  gap: 6px;
  padding: 5px 7px;
  border-radius: 4px;
  background: var(--bg-code);
  border: 1px solid var(--border);
  font-size: 11.2px;
}
.ckpt-left { display: flex; align-items: flex-start; gap: 6px; min-width: 0; }
.ckpt-sym { font-family: ui-monospace, monospace; font-weight: 700; flex-shrink: 0; }
.ckpt-sym.proved { color: var(--st-univ-fg); }
.ckpt-sym.seed { color: var(--st-seed-amber); }
.ckpt-sym.queued { color: var(--text-dim); }
.ckpt-decl-btn {
  border: none;
  background: transparent;
  color: var(--accent);
  font-family: ui-monospace, monospace;
  font-size: 10.2px;
  cursor: pointer;
  text-align: left;
  padding: 0;
  word-break: break-all;
}
.ckpt-decl-btn:hover { text-decoration: underline; }

/* Inference rule */
.infer-rule {
  background: var(--bg-code);
  border: 1px solid var(--border);
  border-radius: 5px;
  padding: 8px 9px;
  font-family: "JetBrains Mono", "SF Mono", ui-monospace, monospace;
  font-size: 11px;
  overflow-x: auto;
}
.infer-premises { display: flex; flex-direction: column; gap: 2px; color: var(--text-sec); padding-bottom: 4px; }
.infer-bar-row { display: flex; align-items: center; gap: 6px; margin: 2px 0 4px; }
.infer-bar { flex: 1; height: 1.5px; background: var(--text-muted); }
.infer-name { font-size: 9.6px; font-weight: 700; color: var(--accent); white-space: nowrap; }
.infer-concl { color: var(--text-main); font-weight: 600; }

/* Lean Declarations (0 truncation) */
.lean-decl-block {
  border: 1px solid var(--border);
  border-radius: 5px;
  background: var(--bg-code);
  margin-bottom: 8px;
  overflow: hidden;
}
.lean-decl-block:last-child { margin-bottom: 0; }
.lean-decl-top {
  padding: 5px 8px;
  background: rgba(148, 163, 184, 0.06);
  border-bottom: 1px solid var(--border);
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 5px;
  flex-wrap: wrap;
}
.lean-loc {
  font-family: ui-monospace, monospace;
  font-size: 10.3px;
  color: var(--accent);
  font-weight: 600;
  text-decoration: none;
}
.lean-loc-link:hover, .anc-uri-link:hover { text-decoration: underline; }
.lean-stamps { display: flex; align-items: center; gap: 4px; flex-wrap: wrap; }
.vc-stamp {
  font-family: ui-monospace, monospace;
  font-size: 9.4px;
  font-weight: 700;
  padding: 1px 5px;
  border-radius: 3px;
}
.vc-stamp.exec { background: var(--st-univ-bg); color: var(--st-univ-fg); }
.vc-stamp.sound { background: var(--accent-soft); color: var(--accent); }
.vc-stamp.grade-u { background: var(--st-univ-bg); color: var(--st-univ-fg); }
.vc-stamp.grade-c { background: var(--accent-soft); color: var(--accent); }
.vc-stamp.grade-s { background: var(--st-stagea-bg); color: var(--st-stagea-fg); }
.vc-stamp.def { background: rgba(148, 163, 184, 0.14); color: var(--text-sec); }

.lean-sig {
  padding: 7px 9px;
  font-family: "JetBrains Mono", "SF Mono", ui-monospace, monospace;
  font-size: 10.5px;
  line-height: 1.44;
  color: var(--text-main);
  white-space: pre-wrap;
  word-break: break-word;
  overflow-x: auto;
}
.kw { color: #c084fc; font-weight: 600; }
.ty { color: #38bdf8; }
.axiom-bar {
  padding: 4px 8px;
  border-top: 1px solid var(--border);
  background: rgba(148, 163, 184, 0.04);
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  justify-content: space-between;
  gap: 5px;
  font-family: ui-monospace, monospace;
  font-size: 9.8px;
  color: var(--text-muted);
}
.axiom-chip {
  padding: 1px 5px;
  border-radius: 3px;
  background: var(--bg-elev);
  border: 1px solid var(--border-strong);
  color: var(--text-sec);
}
.axiom-chip.clean { color: var(--st-univ-fg); border-color: var(--st-univ-bd); background: var(--st-univ-bg); }
.axiom-chip.classical { color: var(--st-stagea-fg); border-color: var(--st-stagea-bd); background: var(--st-stagea-bg); }

/* Compiler & Verification Telemetry Pills (per-declaration & modal) */
.decl-tel-bar {
  padding: 5px 8px;
  border-top: 1px dashed var(--border);
  background: rgba(56, 189, 248, 0.035);
  display: flex;
  flex-direction: column;
  gap: 5px;
  font-family: ui-monospace, monospace;
  font-size: 9.8px;
}
.tel-pill-row {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 4px;
}
.tel-pill {
  display: inline-flex;
  align-items: center;
  gap: 3px;
  padding: 1.5px 6px;
  border-radius: 3px;
  border: 1px solid var(--border-strong);
  background: var(--bg-elev);
  color: var(--text-sec);
  font-weight: 700;
  font-size: 9.5px;
}
.tel-pill.hb { color: var(--accent); border-color: var(--accent); background: var(--accent-soft); }
.tel-pill.hb-hot { color: var(--st-stagea-fg); border-color: var(--st-stagea-bd); background: var(--st-stagea-bg); }
.tel-pill.fip { color: var(--st-univ-fg); border-color: var(--st-univ-bd); background: var(--st-univ-bg); }
.tel-pill.algo { color: var(--st-stagea-fg); border-color: var(--st-stagea-bd); background: var(--st-stagea-bg); }
.tel-pill.mut-ok { color: var(--st-univ-fg); border-color: var(--st-univ-bd); background: var(--st-univ-bg); }
.tel-pill.mut-warn, .tel-pill.wallpaper { color: var(--st-rej-fg); border-color: var(--st-rej-bd); background: var(--st-rej-bg); }
.tel-pill.ir-warn { color: var(--st-stagea-fg); border-color: var(--st-stagea-bd); background: var(--st-stagea-bg); }

.tel-unfold-det {
  background: var(--bg-panel);
  border: 1px solid var(--border);
  border-radius: 4px;
  padding: 3px 6px;
}
.tel-unfold-det summary {
  cursor: pointer;
  color: var(--text-muted);
  font-size: 9.6px;
  font-weight: 600;
}
.tel-unfold-det summary:hover { color: var(--text-main); }
.tel-unfold-list {
  margin-top: 4px;
  display: flex;
  flex-wrap: wrap;
  gap: 4px;
}
.tel-tabs {
  display: flex;
  flex-wrap: wrap;
  gap: 6px;
  padding: 8px 14px;
  background: var(--bg-code);
  border-bottom: 1px solid var(--border);
}
.tel-tab-btn {
  padding: 5px 10px;
  border-radius: 5px;
  border: 1px solid var(--border-strong);
  background: var(--bg-elev);
  color: var(--text-sec);
  font-size: 11.4px;
  font-weight: 700;
  cursor: pointer;
  display: inline-flex;
  align-items: center;
  gap: 6px;
}
.tel-tab-btn:hover { background: var(--bg-hover); color: var(--text-main); }
.tel-tab-btn.active {
  background: var(--accent-soft);
  border-color: var(--accent);
  color: var(--text-main);
}
.tel-sec-hdr {
  font-size: 11px;
  font-weight: 700;
  text-transform: uppercase;
  letter-spacing: 0.05em;
  color: var(--text-dim);
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 8px;
}
.tel-check-grid {
  display: grid;
  grid-template-columns: 1fr 1fr;
  gap: 7px;
}
.tel-check-card {
  background: var(--bg-code);
  border: 1px solid var(--border);
  border-radius: 5px;
  padding: 7px 9px;
  display: flex;
  flex-direction: column;
  gap: 3px;
}
.tel-check-card.ok { border-left: 3px solid var(--st-univ-bd); }
.tel-check-card.fail { border-left: 3px solid var(--st-rej-bd); background: var(--st-rej-bg); }
.tel-verdict {
  font-family: ui-monospace, monospace;
  font-size: 9.6px;
  font-weight: 700;
  padding: 1.5px 6px;
  border-radius: 3px;
  border: 1px solid;
  white-space: nowrap;
}
.tel-verdict.pass { color: var(--st-univ-fg); background: var(--st-univ-bg); border-color: var(--st-univ-bd); }
.tel-verdict.rej { color: var(--st-rej-fg); background: var(--st-rej-bg); border-color: var(--st-rej-bd); }
.tel-verdict.warn { color: var(--st-stagea-fg); background: var(--st-stagea-bg); border-color: var(--st-stagea-bd); }
.tel-planted-card {
  background: var(--bg-code);
  border: 1px solid var(--st-univ-bd);
  border-radius: 5px;
  padding: 8px 10px;
  display: flex;
  flex-direction: column;
  gap: 4px;
}
.tel-planted-card.missed { border-color: var(--st-rej-bd); background: var(--st-rej-bg); }
.tel-mono-box {
  background: var(--bg-panel);
  border: 1px solid var(--border);
  border-radius: 4px;
  padding: 5px 7px;
  font-family: ui-monospace, monospace;
  font-size: 10.3px;
  color: var(--text-main);
  white-space: pre-wrap;
  word-break: break-word;
}

/* Ancestor Subsumption Callbacks */
.anc-details summary {
  cursor: pointer;
  list-style: none;
}
.anc-details summary::-webkit-details-marker { display: none; }
.anc-group-hdr {
  font-family: ui-monospace, monospace;
  font-size: 9.8px;
  font-weight: 700;
  text-transform: uppercase;
  margin: 7px 0 4px;
  display: flex;
  align-items: center;
  gap: 6px;
}
.anc-group-hdr:first-child { margin-top: 0; }
.disp-pill {
  font-family: ui-monospace, monospace;
  font-size: 9.2px;
  font-weight: 700;
  padding: 1px 5px;
  border-radius: 3px;
  border: 1px solid;
}
.disp-pill.SUBSUMED_TWIN { color: var(--st-univ-fg); background: var(--st-univ-bg); border-color: var(--st-univ-bd); }
.disp-pill.HARVEST_GEM { color: var(--st-stagea-fg); background: var(--st-stagea-bg); border-color: var(--st-stagea-bd); }
.disp-pill.REPLACED_BY_EXTERNAL { color: var(--st-ext-mnt-fg); background: var(--st-ext-mnt-bg); border-color: var(--st-ext-mnt-bd); }
.disp-pill.PURGED_SLOP { color: var(--st-rej-fg); background: var(--st-rej-bg); border-color: var(--st-rej-bd); }
.disp-pill.CARTOGRAPHED_TARGET { color: var(--text-sec); background: var(--bg-code); border-color: var(--border-strong); }

.anc-cluster-card {
  border: 1px solid var(--border);
  border-radius: 5px;
  background: var(--bg-code);
  padding: 7px 8px;
  margin-bottom: 6px;
}
.anc-cluster-card:last-child { margin-bottom: 0; }
.anc-top {
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 6px;
  flex-wrap: wrap;
  margin-bottom: 4px;
}
.anc-uri {
  font-family: ui-monospace, monospace;
  font-size: 10.6px;
  font-weight: 700;
  color: var(--accent);
  word-break: break-all;
  text-decoration: none;
}
.copy-rel-btn {
  font-family: ui-monospace, monospace;
  font-size: 9.6px;
  font-weight: 600;
  padding: 2px 6px;
  border-radius: 3px;
  border: 1px solid var(--border-strong);
  background: var(--bg-elev);
  color: var(--text-sec);
  cursor: pointer;
}
.copy-rel-btn:hover { border-color: var(--accent); color: var(--text-main); }
.anc-metrics {
  font-family: ui-monospace, monospace;
  font-size: 10px;
  color: var(--text-muted);
  margin-bottom: 4px;
}
.anc-syms {
  display: flex;
  flex-wrap: wrap;
  gap: 4px;
  margin-bottom: 5px;
}
.sym-chip {
  font-family: ui-monospace, monospace;
  font-size: 9.6px;
  padding: 1px 5px;
  border-radius: 3px;
  background: var(--bg-elev);
  border: 1px solid var(--border);
  color: var(--text-sec);
}
.anc-dies {
  font-size: 11px;
  color: var(--text-sec);
  padding: 4px 6px;
  border-left: 2px solid var(--st-rej-bd);
  background: rgba(239, 68, 68, 0.06);
  margin-bottom: 5px;
}
.anc-preserve {
  font-size: 11px;
  color: var(--text-main);
  padding: 4px 6px;
  border-left: 2px solid var(--st-stagea-bd);
  background: rgba(245, 158, 11, 0.07);
}
.anc-preserve ul { margin-left: 14px; margin-top: 2px; }
.anc-preserve li { margin-bottom: 2px; }

/* Deterministic Cost Grid */
.cost-grid { display: grid; grid-template-columns: 1fr 1fr; gap: 5px; }
.cost-cell {
  background: var(--bg-code);
  border: 1px solid var(--border);
  border-radius: 4px;
  padding: 5px 7px;
}
.cost-k { font-size: 9.6px; text-transform: uppercase; letter-spacing: 0.04em; color: var(--text-dim); margin-bottom: 2px; }
.cost-v { font-family: ui-monospace, monospace; font-size: 10.8px; font-weight: 600; color: var(--text-main); }

/* Graph neighbor chips */
.neighbor-group { margin-top: 6px; }
.neighbor-group:first-child { margin-top: 0; }
.neighbor-lbl { font-size: 9.8px; font-weight: 700; text-transform: uppercase; color: var(--text-dim); margin-bottom: 4px; }
.chip-wrap { display: flex; flex-wrap: wrap; gap: 4px; }
.nav-chip {
  font-family: ui-monospace, monospace;
  font-size: 10.4px;
  padding: 3px 7px;
  border-radius: 4px;
  border: 1px solid var(--border-strong);
  background: var(--bg-code);
  color: var(--text-sec);
  cursor: pointer;
}
.nav-chip:hover { border-color: var(--accent); color: var(--text-main); }
.nav-chip.up { border-left: 3px solid #38bdf8; }
.nav-chip.down { border-left: 3px solid #34d399; }
.nav-chip.rail { border-left: 3px solid var(--st-budget-bd); }

/* Modals (Search, Ancestor Radar, Milestones) */
.modal-backdrop {
  position: fixed;
  inset: 0;
  background: rgba(2, 6, 23, 0.74);
  display: none;
  align-items: flex-start;
  justify-content: center;
  padding-top: 44px;
  z-index: 100;
}
.modal-backdrop.open { display: flex; }
.search-modal {
  width: 680px;
  max-width: 94vw;
  background: var(--bg-panel);
  border: 1px solid var(--border-strong);
  border-radius: 8px;
  box-shadow: var(--shadow-lg);
  overflow: hidden;
}
.wide-modal {
  width: 1080px;
  max-width: 95vw;
  max-height: 86vh;
  background: var(--bg-panel);
  border: 1px solid var(--border-strong);
  border-radius: 8px;
  box-shadow: var(--shadow-lg);
  display: flex;
  flex-direction: column;
  overflow: hidden;
}
.modal-hdr {
  padding: 10px 14px;
  background: var(--bg-elev);
  border-bottom: 1px solid var(--border);
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 10px;
}
.modal-title { font-size: 14px; font-weight: 700; color: var(--text-main); }
.modal-body {
  padding: 12px 14px;
  overflow-y: auto;
  display: flex;
  flex-direction: column;
  gap: 12px;
}
.kpi-strip {
  display: grid;
  grid-template-columns: repeat(5, minmax(0, 1fr));
  gap: 8px;
}
.kpi-box {
  background: var(--bg-code);
  border: 1px solid var(--border);
  border-radius: 6px;
  padding: 8px 10px;
}
.kpi-box.ok { border-color: var(--st-univ-bd); background: var(--st-univ-bg); }
.kpi-box.err { border-color: var(--st-rej-bd); background: var(--st-rej-bg); }
.kpi-lbl { font-size: 10px; text-transform: uppercase; color: var(--text-dim); font-weight: 700; }
.kpi-val { font-family: ui-monospace, monospace; font-size: 16px; font-weight: 700; color: var(--text-main); margin-top: 2px; }

.filter-row { display: flex; flex-wrap: wrap; align-items: center; gap: 6px; }
.cluster-grid {
  display: grid;
  grid-template-columns: 1fr 1fr;
  gap: 8px;
}
.milestone-grid {
  display: grid;
  grid-template-columns: 1fr 1fr;
  gap: 10px;
}
.ms-card {
  background: var(--bg-elev);
  border: 1px solid var(--border-strong);
  border-radius: 7px;
  padding: 11px 12px;
  display: flex;
  flex-direction: column;
  gap: 7px;
}
.ms-top { display: flex; align-items: center; justify-content: space-between; gap: 8px; }
.ms-id {
  font-family: ui-monospace, monospace;
  font-size: 11px;
  font-weight: 700;
  padding: 2px 7px;
  border-radius: 4px;
  background: var(--accent-soft);
  color: var(--accent);
}
.ms-stmt {
  background: var(--bg-code);
  border: 1px solid var(--border);
  border-radius: 5px;
  padding: 7px 9px;
  font-family: ui-monospace, monospace;
  font-size: 10.8px;
  color: var(--text-main);
  white-space: pre-wrap;
}

.search-input-row {
  display: flex;
  align-items: center;
  padding: 10px 12px;
  border-bottom: 1px solid var(--border);
  gap: 8px;
}
.search-input {
  flex: 1;
  background: transparent;
  border: none;
  outline: none;
  color: var(--text-main);
  font-family: ui-monospace, monospace;
  font-size: 13px;
}
.search-results { max-height: 410px; overflow-y: auto; }
.s-item {
  width: 100%;
  border: none;
  border-bottom: 1px solid var(--border);
  background: transparent;
  padding: 8px 12px;
  text-align: left;
  cursor: pointer;
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 10px;
  color: var(--text-sec);
}
.s-item:hover, .s-item.active { background: var(--accent-soft); color: var(--text-main); }
.s-main { display: flex; align-items: center; gap: 7px; min-width: 0; }
.s-name {
  font-family: ui-monospace, monospace;
  font-size: 11.8px;
  font-weight: 600;
  color: var(--text-main);
  white-space: nowrap;
  overflow: hidden;
  text-overflow: ellipsis;
}
.s-ctx { font-size: 10.6px; color: var(--text-muted); white-space: nowrap; flex-shrink: 0; }

@media (max-width: 1220px) {
  .workbench { grid-template-columns: 244px minmax(0, 1fr) 368px; }
  .rf-vector-grid { grid-template-columns: 1fr 1fr; }
  .cluster-grid, .milestone-grid { grid-template-columns: 1fr; }
}
"""

_BODY_HTML = r"""
<header class="topbar">
  <div class="brand">
    <span class="brand-crate">auroradoc</span>
    <span class="brand-ver" id="brand-lean-ver">Lean 4.37.1</span>
  </div>

  <div class="nav-crumb-wrap">
    <button class="icon-btn" id="btn-back" title="Back (Alt+←)" disabled>←</button>
    <button class="icon-btn" id="btn-fwd" title="Forward (Alt+→)" disabled>→</button>
    <div class="breadcrumbs" id="breadcrumbs"></div>
  </div>

  <div class="telemetry" id="topbar-telemetry"></div>

  <button class="icon-btn" id="btn-open-roofline" title="Workload & Roofline Modeler (P)">Roofline <span class="kbd">P</span></button>
  <button class="icon-btn" id="btn-open-affordances" title="GatedAffordance Operators & Copy Typed-Hole Preamble (O)">Affordances <span class="kbd">O</span></button>
  <button class="icon-btn" id="btn-open-ancestors" title="Ancestor Accounting & Dark-Matter Radar (A)">Ancestors <span class="kbd">A</span></button>
  <button class="icon-btn" id="btn-open-milestones" title="End-to-End Milestones M1–M7 (G)">M1–M7 <span class="kbd">G</span></button>
  <button class="icon-btn" id="btn-open-telemetry" title="Verification & Compiler Telemetry (V)">Telemetry <span class="kbd">V</span></button>

  <button class="search-trigger" id="btn-open-search" title="Spotlight Search (/ or Cmd+K)">
    <span>Jump to symbol / sheet…</span>
    <span class="kbd">/</span>
  </button>

  <button class="icon-btn" id="btn-theme" title="Toggle Blueprint Dark / rustdoc Paper Light (T)">Theme <span class="kbd">T</span></button>
</header>

<div class="workbench">
  <!-- Left hierarchical rustdoc sidebar -->
  <aside class="sidebar">
    <div class="side-sec">
      <div class="side-hdr">
        <span>In-Place Semantic Overlays</span>
        <span class="mono">S · P · C · W</span>
      </div>
      <div class="overlay-grid" id="overlay-switcher">
        <button class="ov-btn active" data-ov="S" title="Semantic Truth & Seed Honesty (Key S)"><span class="ov-key">S</span>Truth</button>
        <button class="ov-btn" data-ov="P" title="Performance & Roofline Bottlenecks (Key P)"><span class="ov-key">P</span>Roofline</button>
        <button class="ov-btn" data-ov="C" title="Recorded-Read & Transitive Obligation Cone + Trust (Key C)"><span class="ov-key">C</span>Oblig Cone</button>
        <button class="ov-btn" data-ov="W" title="Ancestor Subsumption Fan-In (Key W)"><span class="ov-key">W</span>Ancestors</button>
      </div>
    </div>

    <div class="side-sec">
      <div class="side-hdr">
        <span>Multi-Scale Concept Tree</span>
        <span class="mono">Keys 0–9</span>
      </div>
      <div id="concept-tree"></div>
    </div>

    <div class="side-sec">
      <div class="side-hdr">
        <span>Zero-Boast Truth Filter</span>
      </div>
      <div class="status-filters" id="status-filters">
        <button class="st-filter-btn span2 active" data-st="all">All Architectural Nodes</button>
        <button class="st-filter-btn" data-st="mechanized_universal"><span class="dot univ"></span>Universal</button>
        <button class="st-filter-btn" data-st="mechanized_seed"><span class="dot seed"></span>Seed k/N</button>
        <button class="st-filter-btn" data-st="stage_a"><span class="dot stagea"></span>Stage-A</button>
        <button class="st-filter-btn" data-st="external"><span class="dot ext"></span>External</button>
        <button class="st-filter-btn" data-st="design_budget"><span class="dot budget"></span>Budget</button>
        <button class="st-filter-btn" data-st="cold_water_rejected"><span class="dot rej"></span>Morgue</button>
      </div>
    </div>

    <div class="mod-tree">
      <div class="side-hdr">
        <span>Live Compiler Crates</span>
        <span class="mono" id="mod-decl-total">0 decls</span>
      </div>
      <input type="text" class="mod-filter-input" id="mod-filter" placeholder="Filter modules / decls…" autocomplete="off">
      <div id="module-tree"></div>
    </div>
  </aside>

  <!-- Center spatial HiGraph + Roofline + Cone stage -->
  <main class="center-stage">
    <div class="stage-bar">
      <div class="stage-title-wrap">
        <div class="stage-title-row">
          <span class="lvl-pill" id="stage-level-pill">L0</span>
          <div class="stage-title" id="stage-title"></div>
        </div>
        <div class="stage-thesis" id="stage-thesis"></div>
      </div>
      <div class="stage-controls">
        <button class="icon-btn" id="btn-oblig-cone" title="Toggle Transitive Recorded-Read & Obligation Cone Lens (Key C)">◎ Oblig Cone <span class="kbd">C</span></button>
        <button class="icon-btn" id="btn-morgue-toggle" title="Collapse/Expand Cold-Water Morgue rails (M)">Morgue: On</button>
        <button class="icon-btn" id="btn-cone-mode" title="Live Compiler Dependency Cone">☍ Cone</button>
        <button class="icon-btn" id="btn-zoom-out" title="Zoom out">−</button>
        <span class="stat-chip mono" id="zoom-label">100%</span>
        <button class="icon-btn" id="btn-zoom-in" title="Zoom in">+</button>
        <button class="icon-btn" id="btn-zoom-fit" title="Fit diagram">Fit</button>
        <button class="icon-btn" id="btn-clear-cone" title="Toggle focus cone (Esc)">Focus</button>
        <button class="icon-btn" id="btn-toggle-drawer" title="Toggle reference ledger">Ledger ▾</button>
      </div>
    </div>

    <!-- Single-Source Lean-AST Workload & Roofline Bar -->
    <section class="roofline-bar" id="roofline-bar" aria-label="First-Principles Cost and Roofline Modeler">
      <div class="rf-top-row" id="rf-controls"></div>
      <div class="rf-vector-grid" id="rf-vector"></div>
    </section>

    <div class="canvas-viewport" id="canvas-viewport">
      <svg id="concept-svg" xmlns="http://www.w3.org/2000/svg"></svg>
      <div class="selection-cone-pill" id="selection-cone-pill" aria-live="polite"></div>
      <div class="canvas-hud" id="canvas-hud">
        <span class="cone-key"><span class="cone-swatch" style="background:#06b6d4"></span>Upstream Recorded-Read</span>
        <span class="cone-key"><span class="cone-swatch" style="background:#f59e0b"></span>Downstream Invalidation</span>
        <span id="hud-mode-note">· Shift+Click multi-select · C Obligation Cone · O Preamble · Double-click ⤢ to dive</span>
      </div>
    </div>

    <section class="bottom-drawer" id="bottom-drawer">
      <div class="drawer-hdr" id="drawer-hdr">
        <span class="drawer-title" id="drawer-title">Reference Ledger</span>
        <span class="mono" id="drawer-chevron">▾ Hide</span>
      </div>
      <div class="drawer-table-wrap">
        <table class="matrix-table">
          <thead id="drawer-thead"></thead>
          <tbody id="drawer-tbody"></tbody>
        </table>
      </div>
    </section>
  </main>

  <!-- Right rustdoc ClaimReceipt & Ancestor Inspector -->
  <aside class="inspector" id="inspector"></aside>
</div>

<!-- Spotlight Search Modal (/ or Cmd+K) -->
<div class="modal-backdrop" id="search-backdrop">
  <div class="search-modal" role="dialog" aria-label="Symbol, concept, and ancestor jump">
    <div class="search-input-row">
      <span class="mono" style="color:var(--accent);font-weight:700;">∷</span>
      <input type="text" class="search-input" id="search-input" placeholder="Jump to sheet, node, morphism, Lean theorem, ancestor cluster, or milestone…" autocomplete="off">
      <span class="kbd">Esc</span>
    </div>
    <div class="search-results" id="search-results"></div>
  </div>
</div>

<!-- Ancestor Accounting & Dark-Matter Radar Modal (A) -->
<div class="modal-backdrop" id="ancestors-backdrop">
  <div class="wide-modal" role="dialog" aria-label="Ancestor Accounting and Dark-Matter Radar">
    <div class="modal-hdr">
      <div class="modal-title">Ancestor Subsumption Accounting &amp; Repo-Wide Dark-Matter Radar</div>
      <button class="icon-btn" id="btn-close-ancestors">Close <span class="kbd">Esc</span></button>
    </div>
    <div class="modal-body" id="ancestors-modal-body"></div>
  </div>
</div>

<!-- End-to-End Milestones M1..M7 Modal (G) -->
<div class="modal-backdrop" id="milestones-backdrop">
  <div class="wide-modal" role="dialog" aria-label="End-to-End Milestones M1 to M7">
    <div class="modal-hdr">
      <div class="modal-title">End-to-End Milestones (M1–M7) — Exact Formal Statements &amp; Proof Gates</div>
      <button class="icon-btn" id="btn-close-milestones">Close <span class="kbd">Esc</span></button>
    </div>
    <div class="modal-body" id="milestones-modal-body"></div>
  </div>
</div>

<!-- Verification & Compiler Telemetry Modal (V) -->
<div class="modal-backdrop" id="telemetry-backdrop">
  <div class="wide-modal" role="dialog" aria-label="Verification and Compiler Telemetry Workbench">
    <div class="modal-hdr">
      <div class="modal-title">Verification &amp; Compiler Telemetry — Soundcalc · lean-audit v0.5 · Diffo/PBT · Zen 5 PMU</div>
      <button class="icon-btn" id="btn-close-telemetry">Close <span class="kbd">Esc</span></button>
    </div>
    <div class="tel-tabs" id="telemetry-tabs">
      <button class="tel-tab-btn active" data-tel-tab="soundcalc">1. Soundcalc Security Ledger</button>
      <button class="tel-tab-btn" data-tel-tab="audit">2. lean-audit v0.5</button>
      <button class="tel-tab-btn" data-tel-tab="diffo">3. Diffo 7-Check &amp; aurora-pbt</button>
      <button class="tel-tab-btn" data-tel-tab="pmu">4. Zen 5 PMU Calibration</button>
    </div>
    <div class="modal-body" id="telemetry-modal-body"></div>
  </div>
</div>

<!-- GatedAffordance Operator & Typed-Hole Obligation Preamble Modal (O) -->
<div class="modal-backdrop" id="affordance-backdrop">
  <div class="wide-modal" role="dialog" aria-label="GatedAffordance Operator and Typed-Hole Obligation Preamble">
    <div class="modal-hdr">
      <div class="modal-title">GatedAffordance Workbench — [law] / [rule] / [want] Typed-Hole Obligation Preamble</div>
      <div style="display:flex;align-items:center;gap:6px;">
        <button class="portal-jump-btn" id="btn-modal-copy-preamble">Copy Preamble to Clipboard</button>
        <button class="icon-btn" id="btn-modal-download-preamble">Download .md</button>
        <button class="icon-btn" id="btn-close-affordances">Close <span class="kbd">Esc</span></button>
      </div>
    </div>
    <div class="modal-body" id="affordance-modal-body"></div>
  </div>
</div>
"""

_JS = r"""
(() => {
  'use strict';

  const DATA = JSON.parse(document.getElementById('atlas-data').textContent);
  const SVG_NS = 'http://www.w3.org/2000/svg';
  const IS_HTTP = typeof window !== 'undefined' && Boolean(window.location && window.location.protocol && window.location.protocol.startsWith('http'));

  function sourceHref(repo, relPath, lineRange) {
    return `/__auroradoc/source?repo=${encodeURIComponent(repo || 'dwwn')}&path=${encodeURIComponent(relPath || '')}&L=${encodeURIComponent(lineRange || '')}`;
  }

  const TRUTH_META = {
    mechanized_universal: { badge: '● Mechanized (Universal)', short: '● UNIV', group: 'mechanized_universal' },
    mechanized_seed:      { badge: '◐ Mechanized Seed',        short: '◐ SEED', group: 'mechanized_seed' },
    stage_a:              { badge: '◌ Stage-A / Blueprint',    short: '◌ STAGE-A', group: 'stage_a' },
    external_unmounted:   { badge: '◇ Unmounted External Target', short: '◇ EXT (UNMOUNTED)', group: 'external' },
    external_mounted:     { badge: '◆ Mounted External Target',   short: '◆ EXT (MOUNTED)',   group: 'external' },
    design_budget:        { badge: '▣ Design Budget (Unbuilt Artifact)', short: '▣ BUDGET', group: 'design_budget' },
    cold_water_rejected:  { badge: '✕ Cold-Water Rejected',    short: '✕ REJECTED', group: 'cold_water_rejected' }
  };

  const KIND_FULL = {
    thm: 'pub theorem', theorem: 'pub theorem',
    struct: 'pub structure', structure: 'pub structure',
    ind: 'pub inductive', inductive: 'pub inductive',
    def: 'pub def', abbrev: 'pub abbrev',
    rule: 'formal typing rule', mod: 'pub module',
    probe: 'stage-a blueprint', ext: 'external target',
    budget: 'design budget', morgue: 'cold-water refutation'
  };

  const GRADE_META = {
    universal_theorem:     { icon: '★', label: 'Universal Theorem', cls: 'grade-u' },
    conditional_reduction: { icon: '⇶', label: 'Conditional Reduction', cls: 'grade-c' },
    closed_instance_seed:  { icon: '◐', label: 'Closed Instance Seed', cls: 'grade-s' },
    type_or_def:           { icon: '∷', label: 'Type / Def', cls: 'def' }
  };

  const DISP_ORDER = ['SUBSUMED_TWIN', 'HARVEST_GEM', 'REPLACED_BY_EXTERNAL', 'PURGED_SLOP', 'CARTOGRAPHED_TARGET'];

  function normalizeTruthStatus(n) {
    const raw = String(n.truthStatus || n.status || 'stage_a').toLowerCase();
    if (TRUTH_META[raw]) {
      if (raw === 'external_mounted' && n.mounted === false) return 'external_unmounted';
      return raw;
    }
    if (raw === 'mechanized' || raw === 'universal' || raw === 'proved') {
      const cr = n.claimReceipt;
      if (cr && cr.totalCheckpoints > 0 && cr.provedCheckpoints < cr.totalCheckpoints) return 'mechanized_seed';
      return 'mechanized_universal';
    }
    if (raw === 'seed' || raw === 'partial') return 'mechanized_seed';
    if (raw === 'external' || raw === 'ext') return n.mounted === true ? 'external_mounted' : 'external_unmounted';
    if (raw === 'budget' || raw === 'design_budget' || raw === 'artifact_budget') return 'design_budget';
    if (raw === 'rejected' || raw === 'morgue' || raw === 'cold_water') return 'cold_water_rejected';
    return 'stage_a';
  }

  function normLevel(lv) {
    if (lv === 0 || lv === '0' || lv === 'L0') return 'L0';
    if (lv === 1 || lv === '1' || lv === 'L1') return 'L1';
    if (lv === 2 || lv === '2' || lv === 'L2') return 'L2';
    return String(lv || 'L1');
  }

  // ---- Single-Source Lean-AST CostExpr Interpreter (< 50 lines, matches Aurora.Core.CostModel) ----
  function evalCostExpr(expr, env) {
    if (expr == null) return 0;
    if (typeof expr === 'number') return Number.isFinite(expr) ? expr : 0;
    if (typeof expr === 'string') return Number(env[expr] ?? 0);
    const op = expr.op || expr.tag || expr.kind || Object.keys(expr)[0];
    const v = expr[op];
    const ev = (x) => evalCostExpr(x, env);
    switch (op) {
      case 'const': case 'lit': case 'nat':
        return Number(expr.v ?? expr.value ?? expr.val ?? expr.n ?? (typeof v === 'number' ? v : 0));
      case 'param': case 'var': {
        const k = expr.name ?? expr.key ?? expr.id ?? (typeof v === 'string' ? v : '');
        return Number(env[k] ?? 0);
      }
      case 'add':
        return ev(expr.a ?? expr.lhs ?? v?.[0]) + ev(expr.b ?? expr.rhs ?? v?.[1]);
      case 'mul':
        return ev(expr.a ?? expr.lhs ?? v?.[0]) * ev(expr.b ?? expr.rhs ?? v?.[1]);
      case 'sub':
        return Math.max(0, ev(expr.a ?? expr.lhs ?? v?.[0]) - ev(expr.b ?? expr.rhs ?? v?.[1]));
      case 'divCeil': case 'div_ceil': {
        const a = ev(expr.a ?? expr.lhs ?? v?.[0]);
        const b = ev(expr.b ?? expr.rhs ?? v?.[1]);
        return b <= 0 ? 0 : Math.floor((a + b - 1) / b);
      }
      case 'pow2': {
        const x = ev(expr.e ?? expr.x ?? expr.a ?? expr.exp ?? (Array.isArray(v) ? v[0] : v));
        return Math.pow(2, Math.max(0, Math.min(60, x)));
      }
      case 'log2Ceil': case 'log2_ceil': {
        const x = ev(expr.a ?? expr.x ?? (Array.isArray(v) ? v[0] : v));
        return x <= 1 ? 0 : Math.ceil(Math.log2(x));
      }
      case 'max':
        return Math.max(ev(expr.a ?? expr.lhs ?? v?.[0]), ev(expr.b ?? expr.rhs ?? v?.[1]));
      case 'min':
        return Math.min(ev(expr.a ?? expr.lhs ?? v?.[0]), ev(expr.b ?? expr.rhs ?? v?.[1]));
      case 'ifLt': case 'if_lt': {
        const l = ev(expr.lhs ?? expr.l ?? expr.a ?? v?.[0]);
        const r = ev(expr.rhs ?? expr.r ?? expr.b ?? v?.[1]);
        return l < r
          ? ev(expr.then ?? expr.thenE ?? expr.thenExpr ?? expr.t ?? v?.[2])
          : ev(expr.else ?? expr.elseE ?? expr.elseExpr ?? expr.e ?? v?.[3]);
      }
      default:
        return 0;
    }
  }

  // ---- Build Normalized Indices ----
  const leanEnv = DATA.leanEnv || { modules: [], declarations: {}, costCatalog: { hardwareProfiles: [], workloads: [] } };
  const declsMap = leanEnv.declarations || {};
  const modulesList = leanEnv.modules || [];
  const costCatalog = leanEnv.costCatalog || { hardwareProfiles: [], workloads: [] };
  const ancestors = DATA.ancestors || { reposScanned: [], clusters: [], milestones: [] };
  const telemetry = DATA.telemetry || {
    sources: {},
    soundcalc: { present: false, allowedRegimes: [], profiles: [], passCount: 0, rejectedCount: 0 },
    leanAudit: { present: false, findings: [], costs: [], hotspots: [], kernelGroups: [], kernelClusters: [], mutation: { present: false, total: 0, killed: 0, survived: 0, killRatePct: 0, survivors: [] }, byDecl: {}, byModule: {} },
    pbt: { present: false, properties: [], plantedConjectures: [] },
    diffo: { present: false, checks: [], targets: [], mutation: { killed: 0, total: 0, killRatePct: 0, survivors: [], mutants: [] } },
    pmu: { present: false, kernels: [], summary: {}, costModelProfileRef: {} }
  };

  const sheets = DATA.sheets || [];
  const domains = DATA.domains || [];
  const sheetsById = new Map();
  const domainsById = new Map();
  const nodeIndex = new Map();
  const declToNode = new Map();
  const shortToFullDecls = new Map();
  const usedByIndex = new Map();
  const clustersById = new Map();
  const clustersByNodeId = new Map();

  for (const d of domains) domainsById.set(d.id, d);

  for (const [fullName, decl] of Object.entries(declsMap)) {
    const shortName = decl.shortName || fullName.split('.').pop();
    if (!shortToFullDecls.has(shortName)) shortToFullDecls.set(shortName, []);
    shortToFullDecls.get(shortName).push(fullName);
    for (const dep of (decl.usedConsts || [])) {
      if (!usedByIndex.has(dep)) usedByIndex.set(dep, []);
      usedByIndex.get(dep).push(fullName);
    }
  }

  for (const cl of (ancestors.clusters || [])) {
    clustersById.set(cl.id, cl);
    for (const nid of (cl.targetNodeIds || [])) {
      if (!clustersByNodeId.has(nid)) clustersByNodeId.set(nid, []);
      clustersByNodeId.get(nid).push(cl);
    }
  }

  for (const s of sheets) {
    s._level = normLevel(s.level);
    sheetsById.set(s.id, s);
    for (const n of (s.nodes || [])) {
      n._truth = normalizeTruthStatus(n);
      n._portal = n.portal || (n.drillSheetId ? { sheetId: n.drillSheetId, nodeId: null, label: n.drillLabel || 'Dive' } : null);
      if (n._portal && !n._portal.sheetId && n._portal.mapId) n._portal.sheetId = n._portal.mapId;
      nodeIndex.set(n.id, { sheet: s, node: n });

      // Attach ancestorClusterIds -> clustersByNodeId without duplicates
      for (const cid of (n.ancestorClusterIds || [])) {
        const cl = clustersById.get(cid);
        if (cl) {
          if (!clustersByNodeId.has(n.id)) clustersByNodeId.set(n.id, []);
          const arr = clustersByNodeId.get(n.id);
          if (!arr.some(x => x.id === cl.id)) arr.push(cl);
        }
      }

      const declNames = new Set(n.leanDeclNames || []);
      for (const lr of (n.leanRefs || [])) {
        if (typeof lr === 'string') {
          declNames.add(lr);
        } else if (lr && (lr.fullName || lr.name)) {
          const fn = lr.fullName || lr.name;
          declNames.add(fn);
          if (lr.file && lr.name) declToNode.set(lr.file + '::' + lr.name, { sheetId: s.id, nodeId: n.id });
        }
      }
      for (const dn of declNames) {
        if (!declToNode.has(dn)) declToNode.set(dn, { sheetId: s.id, nodeId: n.id });
        const sn = dn.split('.').pop();
        if (!declToNode.has(sn)) declToNode.set(sn, { sheetId: s.id, nodeId: n.id });
      }
    }
  }

  function resolveNodeDecls(n) {
    const out = [];
    const seen = new Set();
    const pushDecl = (obj) => {
      if (!obj) return;
      const key = obj.fullName || (obj.file + '::' + obj.name);
      if (seen.has(key)) return;
      seen.add(key);
      out.push(obj);
    };
    for (const ref of (n.leanRefs || [])) {
      if (typeof ref === 'string') {
        const d = declsMap[ref] || (shortToFullDecls.get(ref)?.[0] ? declsMap[shortToFullDecls.get(ref)[0]] : null);
        if (d) pushDecl(d);
      } else if (ref) {
        const envHit = ref.fullName ? declsMap[ref.fullName] : null;
        pushDecl(envHit ? { ...ref, ...envHit } : ref);
      }
    }
    for (const fn of (n.leanDeclNames || [])) {
      const d = declsMap[fn] || (shortToFullDecls.get(fn)?.[0] ? declsMap[shortToFullDecls.get(fn)[0]] : null);
      if (d) pushDecl(d);
    }
    return out;
  }

  function getSheetPortRails(s) {
    if (s.portRails) {
      return {
        left: s.portRails.left || [],
        right: s.portRails.right || []
      };
    }
    return {
      left: s.inputPorts || [],
      right: s.outputPorts || []
    };
  }

  // ---- Application State ----
  const initialSheet = sheets[0] || { id: 'empty', title: 'No Sheets Loaded', thesis: '', viewBox: [1200, 720], zones: [], nodes: [], edges: [] };
  const initialWl = (costCatalog.workloads || [])[0] || null;
  const initialHw = (costCatalog.hardwareProfiles || [])[0] || null;

  function defaultParamsForWorkload(wl) {
    const out = {};
    if (wl && Array.isArray(wl.params)) {
      for (const p of wl.params) out[p.name] = Number(p.defaultVal ?? 0);
    } else if (wl && wl.defaultParams) {
      Object.assign(out, wl.defaultParams);
    }
    return out;
  }

  const state = {
    viewMode: 'higraph', // 'higraph' | 'cone'
    sheetId: initialSheet.id,
    selectedNodeId: initialSheet.nodes?.[0]?.id || null,
    selectedNodeIds: new Set(initialSheet.nodes?.[0]?.id ? [initialSheet.nodes[0].id] : []),
    selectedEdgeId: null,
    coneDeclName: Object.keys(declsMap)[0] || null,
    overlay: 'S', // 'S' | 'P' | 'C' | 'W'
    obligationConeLens: false,
    rooflineOpen: false,
    hideMorgue: false,
    coneActive: true,
    statusFilter: 'all',
    highlightDecl: null,
    zoom: 1,
    panX: 0,
    panY: 0,
    history: [],
    histIdx: -1,
    // System D Polarity & Poly_D Cut-DP Explorer state
    cutDpPreset: 'ext3_karatsuba',
    cutDpLevel: 2, // 0=↓⁺ All Committed, 1=↓_need DAG-Shared, 2=Poly_D Optimal Cut, 3=↑⁻ Max Virtual Pullback
    affExpanded: null, // null | 'law' | 'rule'
    // Scenario parameters for CostExpr AST evaluation (per-workload ParamSpecs from CostModel.lean)
    workloadId: initialWl ? initialWl.id : null,
    hwId: initialHw ? initialHw.id : null,
    params: defaultParamsForWorkload(initialWl),
    ancFilterRepo: 'all',
    ancFilterDisp: 'all',
    ancFilterQuery: '',
    telemetryTab: 'soundcalc',
    soundcalcFilter: 'all',
    auditFindingFilter: 'all'
  };

  function pushHistory(entry) {
    const cur = state.history[state.histIdx];
    if (cur && cur.viewMode === entry.viewMode && cur.sheetId === entry.sheetId &&
        cur.nodeId === entry.nodeId && cur.coneDeclName === entry.coneDeclName) return;
    state.history = state.history.slice(0, state.histIdx + 1);
    state.history.push(entry);
    state.histIdx = state.history.length - 1;
    updateHistoryButtons();
  }

  function updateHistoryButtons() {
    document.getElementById('btn-back').disabled = state.histIdx <= 0;
    document.getElementById('btn-fwd').disabled = state.histIdx >= state.history.length - 1;
  }

  function escHtml(s) {
    return String(s ?? '')
      .replace(/&/g, '&amp;')
      .replace(/</g, '&lt;')
      .replace(/>/g, '&gt;')
      .replace(/"/g, '&quot;');
  }

  // Use the same typed receipt in the inspector and the exported selection.
  function artifactReceipt(node) {
    const b = node.claimReceipt?.artifactBudget;
    if (!b) return null;
    const rows = [...(b.budgetMetrics || [])];
    if (b.targetValue) rows.push(['Target', b.targetValue]);
    if (b.currentValue) rows.push(['Current', b.currentValue]);
    return {
      status: typeof b.built === 'boolean' ? (b.built ? 'built' : 'unbuilt') : (b.status || 'unbuilt'),
      title: b.metric || b.targetArtifact || node.title,
      rows,
      note: [b.badge, b.notes].filter(Boolean).join(' ')
    };
  }

  function highlightLean(sig) {
    let h = escHtml(sig || '');
    h = h.replace(/\b(theorem|def|structure|inductive|abbrev|class|instance|where|let|in|if|then|else|match|with|fun|by|forall|exists|private|protected|public|import|module|namespace|section|end)\b/g, '<span class="kw">$1</span>');
    h = h.replace(/\b(Prop|Type|Sort|Nat|Int|Bool|UInt64|UInt32|UInt16|UInt8|BitVec|ByteArray|String|List|Array|Option|Fin|Unit|Empty|False|True)\b/g, '<span class="ty">$1</span>');
    return h;
  }

  function fmtNum(n) {
    if (!Number.isFinite(n)) return '—';
    const abs = Math.abs(n);
    if (abs >= 1e12) return (n / 1e12).toFixed(2) + 'T';
    if (abs >= 1e9) return (n / 1e9).toFixed(2) + 'G';
    if (abs >= 1e6) return (n / 1e6).toFixed(2) + 'M';
    if (abs >= 1e3) return (n / 1e3).toFixed(1) + 'K';
    return Number.isInteger(n) ? String(n) : n.toFixed(2);
  }

  function fmtBytes(b) {
    if (!Number.isFinite(b) || b <= 0) return '0 B';
    if (b >= 1e9) return (b / 1e9).toFixed(2) + ' GB';
    if (b >= 1e6) return (b / 1e6).toFixed(2) + ' MB';
    if (b >= 1e3) return (b / 1e3).toFixed(1) + ' KiB';
    return Math.round(b) + ' B';
  }

  function fmtMs(ms) {
    if (!Number.isFinite(ms)) return '—';
    if (ms >= 1000) return (ms / 1000).toFixed(2) + ' s';
    if (ms >= 1) return ms.toFixed(2) + ' ms';
    if (ms >= 0.001) return (ms * 1000).toFixed(1) + ' µs';
    return (ms * 1e6).toFixed(0) + ' ns';
  }

  function createSvgEl(tag, attrs = {}) {
    const el = document.createElementNS(SVG_NS, tag);
    for (const [k, v] of Object.entries(attrs)) el.setAttribute(k, String(v));
    return el;
  }

  function copyText(text, btnEl) {
    const done = () => {
      if (!btnEl) return;
      const old = btnEl.textContent;
      btnEl.textContent = 'Copied ✓';
      setTimeout(() => { btnEl.textContent = old; }, 1200);
    };
    if (navigator.clipboard && navigator.clipboard.writeText) {
      navigator.clipboard.writeText(text).then(done).catch(() => fallbackCopy(text, done));
    } else {
      fallbackCopy(text, done);
    }
  }

  function fallbackCopy(text, cb) {
    const ta = document.createElement('textarea');
    ta.value = text;
    ta.style.position = 'fixed';
    ta.style.opacity = '0';
    document.body.appendChild(ta);
    ta.select();
    try { document.execCommand('copy'); } catch (_) {}
    document.body.removeChild(ta);
    if (cb) cb();
  }

  // ---- Topbar Telemetry ----
  function renderTopbarTelemetry() {
    const st = DATA.meta?.stats || {};
    document.getElementById('brand-lean-ver').textContent = `Lean ${DATA.meta?.leanVersion || '4.37.1'}`;
    const wrap = document.getElementById('topbar-telemetry');
    const dm = Number(st.ancestorDarkMatter || 0);
    const dmClass = dm === 0 ? 'ok' : 'err';
    const dmTxt = dm === 0 ? `100% Ancestors` : `⚠ ${dm} Dark Matter`;
    const dg = Number(st.downgradedCount || 0);
    const dgHtml = dg > 0
      ? `<span class="stat-chip warn" title="Validator downgraded overstated status claims">↓ ${dg} downgraded</span>`
      : '';
    wrap.innerHTML = `
      <span class="stat-chip">${st.moduleCount || 0} mods · ${fmtNum(st.totalLoc || 0)} LoC</span>
      <span class="stat-chip ok" title="#verify_executable / #verify_soundness">✓ ${st.verifiedExecCount || 0}E · ${st.verifiedSoundCount || 0}S</span>
      <span class="stat-chip ${dmClass} clickable" id="chip-anc-radar" title="Open Ancestor Accounting & Dark-Matter Radar (A)">${dmTxt}</span>
      ${dgHtml}
    `;
    const ancChip = document.getElementById('chip-anc-radar');
    if (ancChip) ancChip.addEventListener('click', () => openModal('ancestors'));
    document.getElementById('mod-decl-total').textContent = `${st.declCount || 0} decls`;

    // Live Telemetry button indicator (Key V)
    const telBtn = document.getElementById('btn-open-telemetry');
    if (telBtn) {
      const srcs = telemetry.sources || {};
      const liveCnt = ['soundcalc', 'leanAudit', 'pbt', 'diffo', 'pmu'].filter(k => srcs[k]).length;
      const hasAlert = (telemetry.leanAudit?.p0Count || 0) > 0 ||
        (telemetry.leanAudit?.wallpaperCount || 0) > 0 ||
        (telemetry.leanAudit?.mutation?.survived || 0) > 0 ||
        (telemetry.diffo?.present && !telemetry.diffo?.ok) ||
        (telemetry.pbt?.present && !telemetry.pbt?.ok);
      const dotClr = hasAlert ? 'var(--st-rej-bd)' : (liveCnt > 0 ? 'var(--st-univ-bd)' : 'var(--text-dim)');
      telBtn.innerHTML = `<span class="dot" style="background:${dotClr};"></span>Telemetry (${liveCnt}/5) <span class="kbd">V</span>`;
    }
  }

  // ---- Single-Source Cost & Roofline Evaluation ----
  function activeWorkload() {
    const list = costCatalog.workloads || [];
    return list.find(w => w.id === state.workloadId) || list[0] || null;
  }

  function activeHw() {
    const list = costCatalog.hardwareProfiles || [];
    return list.find(h => h.id === state.hwId) || list[0] || null;
  }

  function buildParamEnv(wl) {
    const defaults = defaultParamsForWorkload(wl);
    return { ...defaults, ...state.params };
  }

  function evaluateScenario() {
    const wl = activeWorkload();
    const hw = activeHw();
    if (!wl) return null;
    const env = buildParamEnv(wl);

    const lp = wl.lProblem || wl.L_problem || {};
    const fc = wl.fClear || wl.F_clear || {};
    const ct = wl.cTheory || wl.C_theory || {};
    const cImpls = Array.isArray(wl.cImpls) ? wl.cImpls : (wl.C_impl ? [wl.C_impl] : []);

    const lProblemIoBytes = evalCostExpr(lp.ioBytesMin ?? lp.minBytes ?? lp.bytes ?? 0, env);
    const lProblemOps = evalCostExpr(lp.ringOpsMin ?? lp.minOps ?? lp.ops ?? 0, env);
    const lProblemProofBytes = evalCostExpr(lp.proofBytesMin ?? 0, env);
    const lProblemStatus = lp.status || 'open';

    const fClearOps = evalCostExpr(fc.nativeOps ?? fc.ops ?? fc.ringOps ?? 0, env);
    const fClearBytes = evalCostExpr(fc.memBytesReadWrite ?? fc.dramBytes ?? fc.bytes ?? 0, env);

    const baseMuls = evalCostExpr(ct.baseMuls ?? 0, env);
    const extMuls = evalCostExpr(ct.extMuls ?? 0, env);
    const ringOps = evalCostExpr(ct.ringOps ?? 0, env) || (baseMuls + extMuls);
    const spongeBlocks = evalCostExpr(ct.spongeBlocks ?? 0, env);
    const committedBits = evalCostExpr(ct.committedBits ?? 0, env);
    const dramSweepBytes = evalCostExpr(ct.llcDramSweepBytes ?? ct.dramSweepBytes ?? 0, env);
    const trafficBytes = ct.windowDramBytes == null ? dramSweepBytes : evalCostExpr(ct.windowDramBytes, env);
    const randomTouches = evalCostExpr(ct.randomTableTouches ?? ct.randomTouches ?? 0, env);
    const proofBytes = evalCostExpr(ct.proofBytes ?? 0, env);
    const verifierMuls = evalCostExpr(ct.verifierMuls ?? ct.verifierOps ?? 0, env);
    const verifierHashes = evalCostExpr(ct.verifierHashes ?? 0, env);
    const verifierOps = verifierMuls + verifierHashes;
    const rbrBits = evalCostExpr(ct.rbrErrorLog2 ?? ct.rbrSecurityBitsAst ?? ct.rbrSecurityBits ?? 128, env);

    // Hardware roofline projection (CPU/GPU vs Chain VM verifier target)
    const isChainVm = hw?.category === 'chain_vm' || (Number(hw?.gasOrCuLimit ?? 0) > 0 && Number(hw?.dramBandwidthGBs ?? 0) === 0);
    const dramGBs = Number(hw?.dramBandwidthGBs ?? hw?.dramGBs ?? 400);
    const clmulGops = Number(hw?.clmulGops ?? hw?.fieldGops ?? 4);
    const primeGops = Number(hw?.primeMulGops ?? clmulGops);
    const hashMBs = Number(hw?.hashMBs ?? 2600);
    const effGops = hw?.category === 'dram_only' ? 0 : /prime|goldilocks|babybear|mersenne/i.test(wl.regime || '') ? Math.max(1, primeGops) : Math.max(1, clmulGops);

    const dramMs = (!isChainVm && dramGBs > 0) ? (trafficBytes / (dramGBs * 1e9)) * 1000 : 0;
    const computeMs = (!isChainVm && effGops > 0) ? (ringOps / (effGops * 1e9)) * 1000 : 0;
    const hashMs = (!isChainVm && hashMBs > 0) ? ((spongeBlocks * (wl.spongeBlockBytes ?? 64)) / (hashMBs * 1e6)) * 1000 : 0;
    const clearDramMs = (!isChainVm && dramGBs > 0) ? (fClearBytes / (dramGBs * 1e9)) * 1000 : 0;
    const clearCompMs = (!isChainVm && effGops > 0) ? (fClearOps / (effGops * 1e9)) * 1000 : 0;
    const clearRooflineMs = Math.max(clearDramMs, clearCompMs);
    const clearMs = Math.max(clearRooflineMs, 1e-6);
    const rooflineMs = Math.max(dramMs, computeMs, hashMs, 1e-6);

    let dominant = 'dram';
    if (isChainVm) {
      dominant = 'verifier';
    } else if (computeMs >= dramMs && computeMs >= hashMs) {
      dominant = 'compute';
    } else if (hashMs >= dramMs && hashMs >= computeMs) {
      dominant = 'hash';
    }

    // Chain-VM Verifier Budgets (CancunEvm / Eip8288Draft gas + SolanaSbfV3 CU including calldata bytes)
    const hwProfiles = costCatalog.hardwareProfiles || [];
    const activeIsSolana = Boolean(hw && /solana|sbf/i.test(hw.id || hw.label || ''));
    const activeIsEvm = Boolean(isChainVm && !activeIsSolana);
    const evmProfile = activeIsEvm
      ? hw
      : (hwProfiles.find(h => h.id === 'CancunEvm') || hwProfiles.find(h => h.id === 'Eip8288Draft') || null);
    const solProfile = activeIsSolana
      ? hw
      : (hwProfiles.find(h => h.id === 'SolanaSbfV3') || null);

    const computeChainVmCost = (prof, isSol) => {
      if (!prof) return 0;
      const execCost = verifierMuls * Number(prof.clmulGasOrCuCost ?? 1) + verifierHashes * Number(prof.hashGasOrCuCost ?? 1);
      const calldataCost = isSol ? proofBytes : (proofBytes * 16);
      return execCost + calldataCost;
    };
    const verifierGas = evmProfile ? computeChainVmCost(evmProfile, false) : 0;
    const verifierGasProfileId = evmProfile ? evmProfile.id : '';
    const verifierCu = solProfile ? computeChainVmCost(solProfile, true) : 0;

    let verifierLimitNote = '';
    if (isChainVm && Number(hw?.gasOrCuLimit ?? 0) > 0) {
      const unit = activeIsSolana ? 'CU' : 'gas';
      const totalCost = activeIsSolana ? verifierCu : verifierGas;
      const pct = ((totalCost / hw.gasOrCuLimit) * 100).toFixed(1);
      verifierLimitNote = `${fmtNum(totalCost)} / ${fmtNum(hw.gasOrCuLimit)} ${unit} (${pct}%)`;
    }

    // Physical roofline design overhead: captures DRAM bandwidth blowup alongside arithmetic ops ratio
    const opsRatio = fClearOps > 0 ? (ringOps / fClearOps) : 0;
    const dramRatio = fClearBytes > 0 ? (trafficBytes / fClearBytes) : 0;
    const rooflineRatio = (!isChainVm && clearRooflineMs > 0) ? (rooflineMs / clearRooflineMs) : 0;
    const designOverhead = hw?.category === 'dram_only' ? dramRatio : (!isChainVm && clearRooflineMs > 0)
      ? Math.max(rooflineRatio, opsRatio)
      : (opsRatio > 0 ? opsRatio : (dramRatio > 0 ? dramRatio : (rooflineMs / clearMs)));

    const implRecords = cImpls.map(ci => {
      const prov = String(ci.provenance || 'target_budget');
      const isHistDww = prov === 'historical_unaudited_dww' || Boolean(ci.isHistoricalDww) || /historical|unaudited.*dww/i.test(prov);
      const provTag = isHistDww
        ? '[Historical DWW — Unaudited Impl]'
        : prov === 'measured_aurora'
        ? '[Measured Aurora]'
        : prov === 'external_published'
        ? '[External Published]'
        : '[Target Budget — Unbuilt]';
      return {
        provenance: prov,
        provTag,
        isHistoricalDww: isHistDww,
        label: ci.label || prov,
        hardwareId: ci.hardwareId || '',
        workSlop: ci.workSlopRatioMilli ? (ci.workSlopRatioMilli / 1000) : (ci.workSlop || null),
        perOpSlop: ci.perOpSlopRatioMilli ? (ci.perOpSlopRatioMilli / 1000) : (ci.perOpSlop || null),
        wallMs: ci.wallUs ? (ci.wallUs / 1000) : (ci.wallMs || 0),
        proofBytes: ci.proofBytes || 0,
        notes: ci.notes || ci.note || ''
      };
    });

    return {
      wl, hw, env, isChainVm,
      lProblemStatus, lProblemIoBytes, lProblemOps, lProblemProofBytes, lProblemNote: lp.statement || lp.notes || '',
      fClearOps, fClearBytes, clearMs, clearRooflineMs, fClearDesc: fc.description || '',
      baseMuls, extMuls, ringOps, spongeBlocks, committedBits,
      dramSweepBytes, trafficBytes, randomTouches, proofBytes, verifierMuls, verifierHashes, verifierOps, rbrBits,
      verifierGas, verifierGasProfileId, verifierCu,
      dramMs, computeMs, hashMs, rooflineMs, dominant,
      opsRatio, dramRatio, rooflineRatio,
      verifierLimitNote, designOverhead, implRecords
    };
  }

  function renderRooflineBar() {
    const bar = document.getElementById('roofline-bar');
    bar.classList.toggle('open', state.rooflineOpen);
    document.getElementById('btn-open-roofline').classList.toggle('active', state.rooflineOpen);
    if (!state.rooflineOpen) return;

    const wls = costCatalog.workloads || [];
    const hws = costCatalog.hardwareProfiles || [];
    const ctrlWrap = document.getElementById('rf-controls');
    const vecWrap = document.getElementById('rf-vector');

    if (wls.length === 0) {
      ctrlWrap.innerHTML = `<span style="color:var(--text-muted)">No CostExpr workloads in lean_env.json costCatalog yet.</span>`;
      vecWrap.innerHTML = '';
      return;
    }

    const res = evaluateScenario();
    const wlOpts = wls.map(w => `<option value="${escHtml(w.id)}" ${w.id === res.wl.id ? 'selected' : ''}>${escHtml(w.title || w.name || w.id)}</option>`).join('');
    const hwOpts = hws.map(h => `<option value="${escHtml(h.id)}" ${h.id === res.hw?.id ? 'selected' : ''}>${escHtml(h.label || h.name || h.id)}</option>`).join('');

    // Dynamically render every ParamSpec authored in Aurora/Core/CostModel.lean
    const paramSpecs = Array.isArray(res.wl.params) ? res.wl.params : [];
    const paramCtrlsHtml = paramSpecs.map(p => {
      const curVal = Number(res.env[p.name] ?? p.defaultVal ?? 0);
      const isBoolToggle = p.minVal === 0 && p.maxVal === 1 && (p.step === 1 || !p.step);
      if (isBoolToggle) {
        return `
          <div class="rf-ctrl" title="${escHtml(p.label)} (${escHtml(p.unit || '')})">
            <label>${escHtml(p.label)}</label>
            <div class="rf-seg" data-param-toggle="${escHtml(p.name)}">
              <button data-v="1" class="${curVal === 1 ? 'active' : ''}">On</button>
              <button data-v="0" class="${curVal === 0 ? 'active' : ''}">Off</button>
            </div>
          </div>`;
      }
      return `
        <div class="rf-ctrl" title="${escHtml(p.label)} (${p.minVal}..${p.maxVal} ${escHtml(p.unit || '')})">
          <label>${escHtml(p.label)}</label>
          <input type="range" class="rf-slider" data-param-slider="${escHtml(p.name)}" min="${p.minVal}" max="${p.maxVal}" step="${p.step || 1}" value="${curVal}">
          <span class="rf-val">${curVal}${p.unit && p.unit.length <= 4 ? escHtml(p.unit) : ''}</span>
        </div>`;
    }).join('');

    const domLabel = res.hw?.category === 'dram_only'
      ? `DRAM FLOOR · ${fmtMs(res.dramMs)} (${fmtBytes(res.trafficBytes)})`
      : res.dominant === 'dram'
      ? `DRAM-BOUND · ${fmtMs(res.dramMs)} (${fmtBytes(res.trafficBytes)})`
      : res.dominant === 'compute'
      ? `COMPUTE-BOUND · ${fmtMs(res.computeMs)}`
      : res.dominant === 'hash'
      ? `HASH-BOUND · ${fmtMs(res.hashMs)}`
      : `CHAIN VERIFIER · ${res.verifierLimitNote || fmtNum(res.verifierOps) + ' ops'}`;

    ctrlWrap.innerHTML = `
      <div class="rf-ctrl"><label>Workload</label><select class="rf-select" id="rf-wl">${wlOpts}</select></div>
      <div class="rf-ctrl"><label>HW</label><select class="rf-select" id="rf-hw">${hwOpts}</select></div>
      ${paramCtrlsHtml}
      <span class="rf-bottleneck-pill ${res.dominant}">${escHtml(domLabel)}</span>
    `;

    const hasQuarantine = res.implRecords.some(r => r.isHistoricalDww);
    const implLines = res.implRecords.map(r => `
      <div style="margin-top:3px;padding-top:3px;border-top:1px dashed var(--border);">
        <span class="${r.isHistoricalDww ? 'quarantine-tag' : 'mono'}" style="font-size:9.3px;">${escHtml(r.provTag)}</span>
        <span class="mono" style="font-size:10px;color:var(--text-main);font-weight:600;">
          ${r.wallMs > 0 ? fmtMs(r.wallMs) : '—'} · WorkSlop ${r.workSlop ? r.workSlop.toFixed(2) + '×' : '—'} · PerOp ${r.perOpSlop ? r.perOpSlop.toFixed(2) + '×' : '—'}
        </span>
        <div style="font-size:9.6px;color:var(--text-muted);">${escHtml(r.label)}${r.hardwareId ? ' (' + escHtml(r.hardwareId) + ')' : ''}</div>
        ${r.notes ? `<div style="font-size:9.6px;color:var(--text-muted);">${escHtml(r.notes)}</div>` : ''}
      </div>`).join('');

    vecWrap.innerHTML = `
      <div class="rf-row-card">
        <div class="rf-row-title"><span>1. L_problem (Lower Bound)</span><span class="mono">${escHtml(res.lProblemStatus.toUpperCase())}</span></div>
        <div class="rf-row-main">I/O ≥ ${fmtBytes(res.lProblemIoBytes)} · Ring ≥ ${fmtNum(res.lProblemOps)}</div>
        <div class="rf-row-sub">Proof ≥ ${(res.lProblemProofBytes / 1024).toFixed(1)} KiB · ${escHtml(res.lProblemNote)}</div>
      </div>
      <div class="rf-row-card">
        <div class="rf-row-title"><span>2. F_clear (Cleartext Baseline)</span><span class="mono">${escHtml(res.hw?.label || res.hw?.id || 'HW')}</span></div>
        <div class="rf-row-main">${res.isChainVm ? fmtNum(res.fClearOps) + ' native ops' : fmtMs(res.clearMs) + ' · ' + fmtNum(res.fClearOps) + ' ops'}</div>
        <div class="rf-row-sub">Mem ${fmtBytes(res.fClearBytes)} · Design Overhead: <strong>${res.designOverhead.toFixed(1)}×</strong>${res.dramRatio > 1.5 ? ` (DRAM ${res.dramRatio.toFixed(1)}×)` : ''} (${escHtml(res.fClearDesc)})</div>
      </div>
      <div class="rf-row-card theory">
        <div class="rf-row-title"><span>3. C_theory (Lean CostExpr AST)</span><span class="mono">RBR ${Math.round(res.rbrBits)}b</span></div>
        <div class="rf-row-main">${res.isChainVm ? escHtml(res.verifierLimitNote || fmtNum(res.verifierOps) + ' verif ops') : fmtMs(res.rooflineMs)} · Proof ${(res.proofBytes / 1024).toFixed(1)} KiB</div>
        <div class="rf-row-sub">
          Muls ${fmtNum(res.baseMuls)}b/${fmtNum(res.extMuls)}e · Sponge ${fmtNum(res.spongeBlocks)} ·
          Commit ${fmtBytes(res.committedBits / 8)} · ${res.trafficBytes === res.dramSweepBytes ? "DRAM" : `Dispatch weights (B × K) ${fmtBytes(res.dramSweepBytes)} · Receipt DRAM`} ${fmtBytes(res.trafficBytes)} (${fmtMs(res.dramMs)}) ·
          Rand ${fmtNum(res.randomTouches)} · Verif ${fmtNum(res.verifierMuls)}m/${fmtNum(res.verifierHashes)}h
        </div>
      </div>
      <div class="rf-row-card ${hasQuarantine ? 'quarantine' : ''}">
        <div class="rf-row-title"><span>4. C_impl (Work vs Per-Op Slop)</span><span class="mono">Design ${res.designOverhead.toFixed(1)}×</span></div>
        <div class="rf-row-sub">${implLines || 'No empirical C_impl records yet.'}</div>
      </div>
    `;

    // Bind interactive controls
    document.getElementById('rf-wl').addEventListener('change', (ev) => {
      state.workloadId = ev.target.value;
      state.params = defaultParamsForWorkload(activeWorkload());
      renderRooflineBar();
      if (state.overlay === 'P') renderCanvas();
    });
    document.getElementById('rf-hw').addEventListener('change', (ev) => {
      state.hwId = ev.target.value;
      renderRooflineBar();
      if (state.overlay === 'P') renderCanvas();
    });
    for (const sl of ctrlWrap.querySelectorAll('[data-param-slider]')) {
      sl.addEventListener('input', (ev) => {
        const pn = sl.getAttribute('data-param-slider');
        state.params[pn] = Number(ev.target.value);
        renderRooflineBar();
        if (state.overlay === 'P') renderCanvas();
      });
    }
    for (const grp of ctrlWrap.querySelectorAll('[data-param-toggle]')) {
      const pn = grp.getAttribute('data-param-toggle');
      for (const b of grp.querySelectorAll('button')) {
        b.addEventListener('click', () => {
          state.params[pn] = Number(b.getAttribute('data-v'));
          renderRooflineBar();
          if (state.overlay === 'P') renderCanvas();
        });
      }
    }
  }

  // ---- Left Sidebar: Hierarchical Concept Tree ----
  function renderConceptTree() {
    const wrap = document.getElementById('concept-tree');
    wrap.innerHTML = '';

    // L0 Master Atlas sheet(s)
    const l0Sheets = sheets.filter(s => s._level === 'L0' || !s.domainId);
    for (const s of l0Sheets) {
      if (s.domainId && domainsById.has(s.domainId)) continue;
      const btn = document.createElement('button');
      btn.className = 'tree-root-btn' + (state.viewMode === 'higraph' && state.sheetId === s.id ? ' active' : '');
      btn.innerHTML = `
        <span class="tree-left">
          <span class="lvl-pill">${escHtml(s._level)}</span>
          <span class="tree-title">${escHtml(s.shortTitle || s.title)}</span>
        </span>
        <span class="mono" style="font-size:10px;color:var(--text-dim);">${(s.nodes || []).length}</span>
      `;
      btn.addEventListener('click', () => navigateToSheet(s.id, null, true));
      wrap.appendChild(btn);
    }

    // 1..8 Domain Groups -> L1/L2 Mechanism Sheets
    for (const dom of domains) {
      const domSheets = (dom.sheetIds || []).map(id => sheetsById.get(id)).filter(Boolean);
      // Fallback: match sheets by domainId if sheetIds not listed
      if (domSheets.length === 0) {
        for (const s of sheets) if (s.domainId === dom.id) domSheets.push(s);
      }
      if (domSheets.length === 0) continue;

      let uCnt = 0, sCnt = 0, pCnt = 0;
      for (const s of domSheets) {
        for (const n of (s.nodes || [])) {
          if (n._truth === 'mechanized_universal') uCnt++;
          else if (n._truth === 'mechanized_seed') sCnt++;
          else if (n._truth === 'stage_a') pCnt++;
        }
      }

      const hasActive = state.viewMode === 'higraph' && domSheets.some(s => s.id === state.sheetId);
      const det = document.createElement('details');
      det.className = 'domain-group' + (hasActive ? ' has-active' : '');
      if (hasActive) det.open = true;

      const sum = document.createElement('summary');
      sum.className = 'domain-summary';
      sum.innerHTML = `
        <span class="tree-left">
          <span class="dom-num">${escHtml(dom.num ?? '')}</span>
          <span class="tree-title" title="${escHtml(dom.title)}">${escHtml(dom.shortTitle || dom.title)}</span>
        </span>
        <span class="dom-badges">
          ${uCnt ? `<span class="micro-cnt u" title="${uCnt} universal">●${uCnt}</span>` : ''}
          ${sCnt ? `<span class="micro-cnt s" title="${sCnt} seed">◐${sCnt}</span>` : ''}
          ${pCnt ? `<span class="micro-cnt p" title="${pCnt} stage-A">◌${pCnt}</span>` : ''}
        </span>
      `;
      det.appendChild(sum);

      const list = document.createElement('div');
      list.className = 'sheet-sublist';
      for (const s of domSheets) {
        const sb = document.createElement('button');
        sb.className = 'sheet-item' + (state.viewMode === 'higraph' && state.sheetId === s.id ? ' active' : '');
        const indent = s._level === 'L2' ? 'padding-left:14px;' : '';
        sb.setAttribute('style', indent);
        sb.innerHTML = `
          <span class="tree-left">
            <span class="lvl-pill">${escHtml(s._level)}</span>
            <span class="tree-title" title="${escHtml(s.title)}">${escHtml(s.shortTitle || s.title)}</span>
          </span>
          <span class="mono" style="font-size:9.6px;color:var(--text-dim);">${(s.nodes || []).length}</span>
        `;
        sb.addEventListener('click', () => navigateToSheet(s.id, null, true));
        list.appendChild(sb);
      }
      det.appendChild(list);
      wrap.appendChild(det);
    }

    // Live Compiler Dependency Cone Explorer entry
    const coneBtn = document.createElement('button');
    coneBtn.className = 'tree-root-btn' + (state.viewMode === 'cone' ? ' active' : '');
    coneBtn.style.marginTop = '5px';
    coneBtn.innerHTML = `
      <span class="tree-left">
        <span class="lvl-pill">☍</span>
        <span class="tree-title">Live Compiler Dependency Cone</span>
      </span>
      <span class="mono" style="font-size:9.6px;color:var(--accent);">${Object.keys(declsMap).length}</span>
    `;
    coneBtn.addEventListener('click', () => openConeView(state.coneDeclName, true));
    wrap.appendChild(coneBtn);
  }

  // ---- Left Sidebar: Live Compiler Crate / Module / Decl Browser ----
  function renderModuleTree(filterText = '') {
    const wrap = document.getElementById('module-tree');
    wrap.innerHTML = '';
    const q = filterText.trim().toLowerCase();

    // Group declarations by module
    const declsByMod = new Map();
    for (const d of Object.values(declsMap)) {
      if (!declsByMod.has(d.module)) declsByMod.set(d.module, []);
      declsByMod.get(d.module).push(d);
    }

    let rendered = 0;
    for (const mod of modulesList) {
      const mDecls = declsByMod.get(mod.module) || mod.decls || [];
      const modMatch = !q || mod.module.toLowerCase().includes(q) || (mod.file || '').toLowerCase().includes(q);
      const filteredDecls = q && !modMatch
        ? mDecls.filter(d => (d.shortName || d.name || '').toLowerCase().includes(q) || (d.fullName || '').toLowerCase().includes(q))
        : mDecls;

      if (q && !modMatch && filteredDecls.length === 0) continue;
      if (mDecls.length === 0 && !modMatch) continue;
      rendered++;

      const det = document.createElement('details');
      det.className = 'mod-group';
      if (q && filteredDecls.length > 0 && rendered <= 8) det.open = true;

      const ve = mod.verifiedExecCount ?? mod.verifiedCount ?? 0;
      const vs = mod.verifiedSoundCount ?? 0;
      const unreach = mod.reachableFromRoot === false ? `<span class="mini-tag unreach" title="Unreachable from root">!</span>` : '';
      const veTag = ve > 0 ? `<span class="mini-tag ve" title="#verify_executable">✓${ve}E</span>` : '';
      const vsTag = vs > 0 ? `<span class="mini-tag vs" title="#verify_soundness">✓${vs}S</span>` : '';

      const sum = document.createElement('summary');
      sum.className = 'mod-summary';
      sum.innerHTML = `<span class="mod-name" title="${escHtml(mod.file || mod.module)} (${mod.lines || 0} LoC)">${escHtml(mod.module)}</span><span class="mod-meta">${unreach}${veTag}${vsTag}</span>`;
      det.appendChild(sum);

      const list = document.createElement('div');
      list.className = 'decl-list';
      for (const d of filteredDecls) {
        const fn = d.fullName || `${mod.module}.${d.shortName || d.name}`;
        const sn = d.shortName || d.name || fn.split('.').pop();
        const shortKind = d.kind === 'theorem' ? 'thm' : d.kind === 'structure' ? 'struct' : d.kind === 'inductive' ? 'ind' : (d.kind || 'def');
        const gm = GRADE_META[d.strengthGrade] || null;
        const gradeHtml = (d.kind === 'theorem' && gm)
          ? `<span class="grade-ico ${escHtml(d.strengthGrade)}" title="${escHtml(gm.label)}">${gm.icon}</span>`
          : '';

        const row = document.createElement('div');
        row.className = 'decl-row';
        row.innerHTML = `
          <button class="decl-item" title="${escHtml(fn)} (${escHtml(d.file || mod.file || '')}:L${d.lineStart || 0})">
            <span class="kind-pill ${escHtml(d.kind || 'def')}">${escHtml(shortKind)}</span>
            ${gradeHtml}
            <span style="overflow:hidden;text-overflow:ellipsis;white-space:nowrap;">${escHtml(sn)}</span>
          </button>
          <button class="cone-mini-btn" title="Open Live Dependency Cone for ${escHtml(sn)}">☍</button>
        `;
        row.querySelector('.decl-item').addEventListener('click', () => jumpToDeclaration(fn, d));
        row.querySelector('.cone-mini-btn').addEventListener('click', (ev) => {
          ev.stopPropagation();
          openConeView(fn, true);
        });
        list.appendChild(row);
      }
      det.appendChild(list);
      wrap.appendChild(det);
    }

    if (rendered === 0) {
      wrap.innerHTML = `<div style="font-size:11px;color:var(--text-dim);padding:6px;">No matching Lean modules or declarations.</div>`;
    }
  }

  function jumpToDeclaration(fullName, declObj) {
    const d = declsMap[fullName] || declObj;
    const sn = d?.shortName || d?.name || fullName.split('.').pop();
    const fileKey = d?.file ? `${d.file}::${sn}` : '';
    const hit = declToNode.get(fullName) || (fileKey && declToNode.get(fileKey)) || declToNode.get(sn);
    if (hit) {
      state.highlightDecl = d;
      navigateToSheet(hit.sheetId, hit.nodeId, true);
    } else {
      openConeView(fullName, true);
    }
  }

  // ---- Port Anchor & Overlay Helpers ----
  function portAnchor(src, dst) {
    const scx = src.x + src.w / 2, scy = src.y + src.h / 2;
    const dcx = dst.x + dst.w / 2, dcy = dst.y + dst.h / 2;
    const dx = dcx - scx, dy = dcy - scy;
    if (Math.abs(dx) * 0.72 >= Math.abs(dy)) {
      return dx >= 0
        ? { x1: src.x + src.w, y1: scy, x2: dst.x, y2: dcy }
        : { x1: src.x, y1: scy, x2: dst.x + dst.w, y2: dcy };
    }
    return dy >= 0
      ? { x1: scx, y1: src.y + src.h, x2: dcx, y2: dst.y }
      : { x1: scx, y1: src.y, x2: dcx, y2: dst.y + dst.h };
  }

  function computeOverlayClassAndBadge(n, scenario) {
    const ov = state.overlay;
    if (ov === 'S') {
      const cr = n.claimReceipt;
      if (n._truth === 'mechanized_seed' && cr && cr.totalCheckpoints > 0) {
        return { cls: '', badge: `${cr.provedCheckpoints}/${cr.totalCheckpoints} ckpts` };
      }
      return { cls: '', badge: n.overlayBadges?.S?.badge || '' };
    }
    if (ov === 'P') {
      const cp = n.costProfile || {};
      let bn = cp.bottleneck || n.overlayBadges?.P?.bottleneck || 'none';
      if (bn === 'auto' && scenario) bn = scenario.dominant;
      let badge = n.overlayBadges?.P?.badge || '';
      if (scenario && cp.metricKey) {
        if (cp.metricKey === 'dramSweepBytes' || cp.metricKey === 'llcDramSweepBytes') {
          badge = `${scenario.wl.cTheory?.windowDramBytes ? "Dispatch weights" : "DRAM"} ${fmtBytes(scenario.dramSweepBytes)}`;
          if (bn === 'none') bn = 'dram';
        } else if (cp.metricKey === 'windowDramBytes') {
          badge = `Receipt DRAM ${fmtBytes(scenario.trafficBytes)}`;
          if (bn === 'none') bn = 'dram';
        } else if (cp.metricKey === 'ringOps') {
          badge = `${fmtNum(scenario.ringOps)} ops`;
          if (bn === 'none') bn = 'compute';
        } else if (cp.metricKey === 'baseMuls') {
          badge = `${fmtNum(scenario.baseMuls)} bmuls`;
          if (bn === 'none') bn = 'compute';
        } else if (cp.metricKey === 'extMuls') {
          badge = `${fmtNum(scenario.extMuls)} emuls`;
          if (bn === 'none') bn = 'compute';
        } else if (cp.metricKey === 'spongeBlocks') {
          badge = `${fmtNum(scenario.spongeBlocks)} hash`;
          if (bn === 'none') bn = 'hash';
        } else if (cp.metricKey === 'committedBits') {
          badge = `Commit ${fmtBytes(scenario.committedBits / 8)}`;
        } else if (cp.metricKey === 'randomTableTouches') {
          badge = `${fmtNum(scenario.randomTouches)} rand`;
        } else if (cp.metricKey === 'proofBytes') {
          badge = `${(scenario.proofBytes / 1024).toFixed(1)} KiB`;
        } else if (cp.metricKey === 'verifierGas') {
          badge = scenario.verifierGas > 0
            ? `${fmtNum(scenario.verifierGas)} gas`
            : `V: ${fmtNum(scenario.verifierOps)} ops`;
          if (bn === 'none') bn = 'verifier';
        } else if (cp.metricKey === 'verifierCu') {
          badge = scenario.verifierCu > 0
            ? `${fmtNum(scenario.verifierCu)} CU`
            : `V: ${fmtNum(scenario.verifierOps)} ops`;
          if (bn === 'none') bn = 'verifier';
        } else if (cp.metricKey === 'verifierOps' || cp.metricKey === 'verifierMuls' || cp.metricKey === 'verifierHashes') {
          badge = `V: ${fmtNum(scenario.verifierOps)}`;
          if (bn === 'none') bn = 'verifier';
        } else if (cp.metricKey === 'rbrErrorLog2') {
          badge = `RBR ${Math.round(scenario.rbrBits)}b`;
        }
      } else if (!badge && bn !== 'none') {
        badge = bn.toUpperCase();
      }
      const cls = bn !== 'none' ? `ov-p-${bn}` : '';
      return { cls, badge };
    }
    if (ov === 'C') {
      const ds = resolveNodeDecls(n);
      const axSet = new Set();
      let execCnt = 0, soundCnt = 0;
      for (const d of ds) {
        for (const ax of (d.axioms || [])) axSet.add(ax);
        if (d.gateStamp === 'verify_executable') execCnt++;
        if (d.gateStamp === 'verify_soundness') soundCnt++;
      }
      if (n._truth === 'external_unmounted') return { cls: 'ov-c-warn', badge: 'UNMOUNTED' };
      if (axSet.has('Classical.choice')) return { cls: 'ov-c-warn', badge: `Classical · ${axSet.size} ax` };
      if (ds.length > 0 && axSet.size === 0) return { cls: 'ov-c-clean', badge: `0 ax · ${execCnt}E/${soundCnt}S` };
      if (ds.length > 0) return { cls: 'ov-c-axiom', badge: `${axSet.size} ax · ${execCnt}E/${soundCnt}S` };
      return { cls: '', badge: n.overlayBadges?.C?.badge || '' };
    }
    if (ov === 'W') {
      const clsList = clustersByNodeId.get(n.id) || [];
      if (clsList.length === 0) return { cls: '', badge: n.overlayBadges?.W?.badge || '' };
      const totLoc = clsList.reduce((a, c) => a + (c.loc || 0), 0);
      const portLoc = clsList.reduce((a, c) => a + (c.portLocEstimate || 0), 0);
      const hasGem = clsList.some(c => c.disposition === 'HARVEST_GEM');
      const hasPurge = clsList.every(c => c.disposition === 'PURGED_SLOP');
      const cls = hasPurge ? 'ov-w-purge' : hasGem ? 'ov-w-gem' : 'ov-w-heavy';
      return { cls, badge: `${clsList.length} anc · ${fmtNum(totLoc)}→${fmtNum(portLoc)}` };
    }
    return { cls: '', badge: '' };
  }

  // ---- Render Center SVG Canvas (HiGraph OR Live Compiler Cone) ----
  function renderCanvas() {
    document.getElementById('btn-cone-mode').classList.toggle('active', state.viewMode === 'cone');
    document.getElementById('btn-morgue-toggle').textContent = state.hideMorgue ? 'Morgue: Hidden' : 'Morgue: On';
    document.getElementById('btn-morgue-toggle').classList.toggle('active', state.hideMorgue);
    if (state.viewMode === 'cone') {
      renderLiveConeSvg();
    } else {
      renderHiGraphSvg();
    }
  }

  function appendSharedSvgDefs(defs) {
    // Seed teal-to-amber split border gradient
    const sg = createSvgEl('linearGradient', { id: 'grad-seed-border', x1: '0%', y1: '0%', x2: '100%', y2: '0%' });
    sg.appendChild(createSvgEl('stop', { offset: '0%', 'stop-color': '#14b8a6' }));
    sg.appendChild(createSvgEl('stop', { offset: '50%', 'stop-color': '#14b8a6' }));
    sg.appendChild(createSvgEl('stop', { offset: '50%', 'stop-color': '#f59e0b' }));
    sg.appendChild(createSvgEl('stop', { offset: '100%', 'stop-color': '#f59e0b' }));
    defs.appendChild(sg);

    const markers = [
      ['arr-default', '#64748b'],
      ['arr-probe', '#f59e0b'],
      ['arr-ext', '#3b82f6'],
      ['arr-budget', '#a855f7'],
      ['arr-rej', '#ef4444'],
      ['arr-up', '#38bdf8'],
      ['arr-down', '#34d399'],
      ['arr-cone-up', '#06b6d4'],
      ['arr-cone-down', '#f59e0b'],
      ['arr-port', '#38bdf8']
    ];
    for (const [id, color] of markers) {
      const mk = createSvgEl('marker', {
        id, viewBox: '0 0 10 10', refX: '8.5', refY: '5',
        markerWidth: '6.2', markerHeight: '6.2', orient: 'auto-start-reverse'
      });
      mk.appendChild(createSvgEl('path', { d: 'M 0 1.5 L 9 5 L 0 8.5 z', fill: color }));
      defs.appendChild(mk);
    }
  }

  // ---- Recorded-Read & Transitive Obligation-Cone Engine (SupportSheaf / EvalDepGraph) ----
  function computeTransitiveObligationCone(sheetObj, seedIds, localNodesMap) {
    const visibleMap = localNodesMap || new Map((sheetObj?.nodes || []).map(n => [n.id, n]));
    const seeds = new Set((seedIds || []).filter(id => visibleMap.has(id)));
    const upstreamNodes = new Set();
    const downstreamNodes = new Set();
    const upstreamLean = new Set();
    const downstreamLean = new Set();
    const upstreamEdges = new Set();
    const downstreamEdges = new Set();

    if (seeds.size === 0 || !sheetObj) {
      return {
        seeds, upstreamNodes, downstreamNodes, upstreamLean, downstreamLean,
        upstreamEdges, downstreamEdges,
        totalVisible: visibleMap.size,
        frameSkippedCount: visibleMap.size,
        frameSkippedPct: visibleMap.size > 0 ? 100 : 0
      };
    }

    // 1. Build directed local adjacency on active sheet edges
    const incEdges = new Map();
    const outEdges = new Map();
    for (const e of (sheetObj.edges || [])) {
      if (e.isPortWire) continue;
      if (!visibleMap.has(e.from) || !visibleMap.has(e.to)) continue;
      if (!incEdges.has(e.to)) incEdges.set(e.to, []);
      incEdges.get(e.to).push(e);
      if (!outEdges.has(e.from)) outEdges.set(e.from, []);
      outEdges.get(e.from).push(e);
    }

    // Transitive Upstream BFS (Recorded-Read Support Cone)
    const upQ = Array.from(seeds);
    const upVisited = new Set(seeds);
    while (upQ.length > 0) {
      const cur = upQ.shift();
      for (const e of (incEdges.get(cur) || [])) {
        upstreamEdges.add(e.id);
        if (!upVisited.has(e.from)) {
          upVisited.add(e.from);
          if (!seeds.has(e.from)) upstreamNodes.add(e.from);
          upQ.push(e.from);
        }
      }
    }

    // Transitive Downstream BFS (SupportSheaf / EvalDepGraph Invalidation Cone)
    const dnQ = Array.from(seeds);
    const dnVisited = new Set(seeds);
    while (dnQ.length > 0) {
      const cur = dnQ.shift();
      for (const e of (outEdges.get(cur) || [])) {
        downstreamEdges.add(e.id);
        if (!dnVisited.has(e.to)) {
          dnVisited.add(e.to);
          if (!seeds.has(e.to)) downstreamNodes.add(e.to);
          dnQ.push(e.to);
        }
      }
    }

    // Include commuting-square 2-cell witness vertices for any selected witness node
    for (const sid of seeds) {
      const snObj = visibleMap.get(sid);
      if (!snObj) continue;
      const sqN = snObj.squareNodes || snObj.witnessCorners || [];
      const sqE = snObj.squareEdges || snObj.witnessEdges || [];
      sqN.forEach((sn, idx) => {
        if (!seeds.has(sn) && visibleMap.has(sn)) {
          (idx < 2 ? upstreamNodes : downstreamNodes).add(sn);
        }
      });
      sqE.forEach((se, idx) => (idx % 2 === 0 ? upstreamEdges : downstreamEdges).add(se));
    }

    // 2. Cross-reference Lean `usedConsts` & reverse-caller ancestry across nodes on this sheet
    const declToLocalNodes = new Map();
    const seedDecls = new Set();
    for (const [nid, nObj] of visibleMap.entries()) {
      for (const d of resolveNodeDecls(nObj)) {
        const fn = d.fullName || d.name;
        if (!fn) continue;
        if (!declToLocalNodes.has(fn)) declToLocalNodes.set(fn, []);
        declToLocalNodes.get(fn).push(nid);
        if (seeds.has(nid)) seedDecls.add(fn);
      }
    }

    if (seedDecls.size > 0) {
      // Upstream Lean usedConsts closure (bounded depth 6)
      const leanUpVisited = new Set(seedDecls);
      let frontier = Array.from(seedDecls);
      for (let depth = 0; depth < 6 && frontier.length > 0; depth++) {
        const next = [];
        for (const fn of frontier) {
          const d = declsMap[fn];
          if (!d) continue;
          for (const dep of (d.usedConsts || [])) {
            if (!declsMap[dep] || leanUpVisited.has(dep)) continue;
            leanUpVisited.add(dep);
            next.push(dep);
            for (const ownerId of (declToLocalNodes.get(dep) || [])) {
              if (!seeds.has(ownerId)) {
                upstreamNodes.add(ownerId);
                upstreamLean.add(ownerId);
              }
            }
          }
        }
        frontier = next;
      }

      // Downstream Lean reverse-impact closure (bounded depth 6)
      const leanDnVisited = new Set(seedDecls);
      frontier = Array.from(seedDecls);
      for (let depth = 0; depth < 6 && frontier.length > 0; depth++) {
        const next = [];
        for (const fn of frontier) {
          for (const caller of (usedByIndex.get(fn) || [])) {
            if (!declsMap[caller] || leanDnVisited.has(caller)) continue;
            leanDnVisited.add(caller);
            next.push(caller);
            for (const ownerId of (declToLocalNodes.get(caller) || [])) {
              if (!seeds.has(ownerId)) {
                downstreamNodes.add(ownerId);
                downstreamLean.add(ownerId);
              }
            }
          }
        }
        frontier = next;
      }
    }

    // 3. CoW Frame-Invariant Nodes (MonotoneRecordedProjection = 0 re-evaluation)
    const activeUnion = new Set([...seeds, ...upstreamNodes, ...downstreamNodes]);
    const totalVisible = visibleMap.size;
    const frameSkippedCount = Math.max(0, totalVisible - activeUnion.size);
    const frameSkippedPct = totalVisible > 0 ? Math.round((frameSkippedCount / totalVisible) * 100) : 0;

    return {
      seeds, upstreamNodes, downstreamNodes, upstreamLean, downstreamLean,
      upstreamEdges, downstreamEdges,
      totalVisible, frameSkippedCount, frameSkippedPct
    };
  }

  function renderSelectionConePill(cone, seedIds, useTransitiveCone) {
    const pill = document.getElementById('selection-cone-pill');
    if (!pill) return;
    const show = state.viewMode === 'higraph' && (seedIds.length > 1 || useTransitiveCone);
    pill.classList.toggle('visible', show);
    if (!show) return;

    const upLeanNote = cone.upstreamLean.size > 0 ? ` (${cone.upstreamLean.size} Lean)` : '';
    const dnLeanNote = cone.downstreamLean.size > 0 ? ` (${cone.downstreamLean.size} Lean)` : '';
    pill.innerHTML = `
      <div class="scp-top">
        <span class="scp-count">${seedIds.length} selected</span>
        <button class="icon-btn ${state.obligationConeLens ? 'active' : ''}" id="scp-toggle-cone" style="height:22px;padding:0 7px;font-size:10.3px;">◎ Cone ${state.obligationConeLens ? 'ON' : 'Auto'}</button>
        <button class="portal-jump-btn" id="scp-copy-preamble" style="padding:2px 7px;font-size:10.3px;">Copy Preamble <span class="kbd">O</span></button>
        ${seedIds.length > 1 ? `<button class="icon-btn" id="scp-clear-sel" style="height:22px;padding:0 7px;font-size:10.3px;">Clear</button>` : ''}
      </div>
      <div class="scp-stats">
        <span class="scp-stat-up" title="Transitive incoming Recorded-Read graph edges + Lean usedConsts ancestry">↑ Upstream Supports: ${cone.upstreamNodes.size}${escHtml(upLeanNote)}</span>
        <span class="scp-stat-down" title="SupportSheaf / EvalDepGraph downstream invalidation cone">↓ Downstream Cone: ${cone.downstreamNodes.size}${escHtml(dnLeanNote)}</span>
        <span class="scp-stat-cow" title="MonotoneRecordedProjection CoW frame-invariant nodes (0 re-evaluation)">⊘ CoW Frame-Skipped: ${cone.frameSkippedCount}/${cone.totalVisible} (${cone.frameSkippedPct}%)</span>
      </div>
      <div class="scp-hint">Shift+Click boxes to multi-select across sheet · SceneArena MonotoneRecordedProjection</div>
    `;

    const tog = document.getElementById('scp-toggle-cone');
    if (tog) tog.addEventListener('click', () => { toggleObligationCone(); });
    const cpBtn = document.getElementById('scp-copy-preamble');
    if (cpBtn) cpBtn.addEventListener('click', () => { openAffordanceModal(true); });
    const clrBtn = document.getElementById('scp-clear-sel');
    if (clrBtn) clrBtn.addEventListener('click', () => { clearMultiSelect(); });
  }

  // ---- System D Polarity & Poly_D Cut-DP Explorer ----
  const CUT_DP_STOPS = [
    { level: 0, short: '0 · ↓⁺ Commit', label: '0 = All Committed (shiftCommit ↓⁺)', tag: 'shiftCommit ↓⁺' },
    { level: 1, short: '1 · ↓_need DAG', label: '1 = DAG-Shared (letNeed ↓_need)', tag: 'letNeed ↓_need' },
    { level: 2, short: '2 · Poly_D Cut', label: '2 = Poly_D Affine-Hub Optimal Cut (CutAssignCert)', tag: 'Poly_D Optimal' },
    { level: 3, short: '3 · ↑⁻ Pullback', label: '3 = Max Virtual Coterm Pullback (virtPullback ↑⁻)', tag: 'virtPullback ↑⁻' }
  ];

  const CUT_DP_PRESETS = {
    ext3_karatsuba: {
      id: 'ext3_karatsuba',
      title: 'GF(2^192) Ext3 Karatsuba Mul (9 → 3 cells @ D=2)',
      fieldLabel: 'GF(2^192)',
      fieldBits: 192,
      baseDegree: 2,
      levels: [
        { cells: 9, degree: 2, roundOps: 27, deltaD: 0, note: 'All 6 partial products + 3 affine recombinations materialized as committed witness columns.' },
        { cells: 6, degree: 2, roundOps: 18, deltaD: 0, note: 'letNeed DAG-shares (a0+a1), (b0+b1), and z1 hubs while still committing linear sums.' },
        { cells: 3, degree: 2, roundOps: 12, deltaD: 0, optimal: true, note: 'Poly_D commits strictly above the affine Karatsuba recombination hub: drops 9 → 3 committed cells (66.7% savings) with 0 degree increase (Δd = 0) and 0 RBR soundness loss (Δε = 0)!' },
        { cells: 1, degree: 4, roundOps: 34, deltaD: 2, note: 'Pushing ↑⁻ past degree D=2 pulls quadratic Karatsuba products into virtual coterms: saves 2 cells at +2 sumcheck degree, 2.8× round ops, and Δε = +2 / 2^192.' }
      ]
    },
    rv64_alu_mux: {
      id: 'rv64_alu_mux',
      title: 'RV64IM ALU 12-Way gammaMux (12 → 1 cell)',
      fieldLabel: 'GF(2^192)',
      fieldBits: 192,
      baseDegree: 2,
      levels: [
        { cells: 12, degree: 2, roundOps: 36, deltaD: 0, note: 'Commits all 12 parallel RV64IM ALU lane outputs (ADD/SUB/SLT/XOR/OR/AND/SLL/SRL/SRA/LUI/AUIPC/MUL).' },
        { cells: 6, degree: 2, roundOps: 22, deltaD: 0, note: 'letNeed shares adder, shifter, and bitwise sub-limbs across opcode families.' },
        { cells: 1, degree: 2, roundOps: 14, deltaD: 0, optimal: true, note: 'Poly_D pulls all 12 mutually-exclusive opcode lanes across the linear gammaMux affine hub into 1 committed cell (91.7% reduction) with 0 degree increase and 0 RBR loss!' },
        { cells: 0, degree: 5, roundOps: 48, deltaD: 3, note: 'Max ↑⁻ inlines ALU selection into the register-file virtual claim: 0 local ALU cells, but degree jumps 2 → 5 (+3) with 3.4× round interpolation cost.' }
      ]
    },
    qwen4_moe_ein: {
      id: 'qwen4_moe_ein',
      title: 'Qwen4 MoE EinSumcheck Layer Pullback',
      fieldLabel: 'GF(2^192)',
      fieldBits: 192,
      baseDegree: 2,
      levels: [
        { cells: 640, degree: 2, roundOps: 1920, deltaD: 0, note: 'Commits every Q/K/V projection, router logit, and 8-expert FFN matmul intermediate per layer.' },
        { cells: 320, degree: 2, roundOps: 1080, deltaD: 0, note: 'letNeed deduplicates shared RMSNorm, RoPE, and MXFP4 E8M0 scale-block reads across experts.' },
        { cells: 40, degree: 2, roundOps: 340, deltaD: 0, optimal: true, note: 'Poly_D commits only at non-linear SwiGLU/Softmax cuts while pulling linear MoE matvecs back through EinSumcheck: 640 → 40 cells/layer (93.8% drop) with Δd = 0 and Δε = 0!' },
        { cells: 8, degree: 5, roundOps: 1140, deltaD: 3, note: 'Max ↑⁻ folds polynomial SwiGLU into degree-5 virtual coterms: cuts to 8 cells/layer at +3 degree, 3.35× round ops, and Δε = +3 / 2^192.' }
      ]
    },
    active_node_workload: {
      id: 'active_node_workload',
      title: 'Active Node CostCatalog Workload (Live Scaled)',
      fieldLabel: 'GF(2^192)',
      fieldBits: 192,
      baseDegree: 2,
      dynamic: true
    }
  };

  function evaluateWorkloadForNode(nodeObj) {
    const wlId = nodeObj?.costWorkloadId || nodeObj?.costProfile?.workloadIds?.[0] || state.workloadId;
    const wl = (costCatalog.workloads || []).find(w => w.id === wlId) || activeWorkload();
    if (!wl) return null;
    const env = wl.id === state.workloadId ? buildParamEnv(wl) : defaultParamsForWorkload(wl);
    const ct = wl.cTheory || wl.C_theory || {};
    const committedBits = evalCostExpr(ct.committedBits ?? 0, env);
    const baseMuls = evalCostExpr(ct.baseMuls ?? 0, env);
    const extMuls = evalCostExpr(ct.extMuls ?? 0, env);
    const ringOps = evalCostExpr(ct.ringOps ?? 0, env) || (baseMuls + extMuls);
    const dramSweepBytes = evalCostExpr(ct.llcDramSweepBytes ?? ct.dramSweepBytes ?? 0, env);
    const fieldBits = Number(env.fieldBits || 192);
    return { wl, committedBits, ringOps, dramSweepBytes, fieldBits };
  }

  function evalCutDpModel(presetId, level, nodeObj) {
    const lv = Math.max(0, Math.min(3, Number(level ?? 2)));
    const preset = CUT_DP_PRESETS[presetId] || CUT_DP_PRESETS.ext3_karatsuba;

    if (preset.dynamic) {
      const dyn = evaluateWorkloadForNode(nodeObj);
      const fb = dyn?.fieldBits || 192;
      const optCells = Math.max(1, Math.round((dyn?.committedBits || 192 * 64) / fb));
      const optOps = Math.max(12, Math.round(dyn?.ringOps || 1024));
      const dynLevels = [
        { cells: Math.round(optCells * 2.5), degree: 2, roundOps: Math.round(optOps * 1.45), deltaD: 0, note: `All-committed ↓⁺ materializes every intermediate of ${dyn?.wl?.id || 'active workload'} (~2.5× Poly_D committed cells).` },
        { cells: Math.round(optCells * 1.6), degree: 2, roundOps: Math.round(optOps * 1.18), deltaD: 0, note: `letNeed ↓_need memoizes shared DAG sub-terms (~1.6× Poly_D committed cells, Δd = 0).` },
        { cells: optCells, degree: 2, roundOps: optOps, deltaD: 0, optimal: true, note: `Poly_D CutAssignCert baseline for ${dyn?.wl?.title || 'active workload'}: commits above affine sums with 0 degree increase and 0 RBR soundness loss.` },
        { cells: Math.max(1, Math.round(optCells * 0.35)), degree: 4, roundOps: Math.round(optOps * 2.15), deltaD: 2, note: `Max virtual pullback ↑⁻ trades 65% fewer committed cells against +2 sumcheck degree, 2.15× round ops, and Δε = +2 / 2^${fb}.` }
      ];
      const cur = dynLevels[lv];
      const maxCells = Math.max(1, dynLevels[0].cells);
      const maxOps = Math.max(1, ...dynLevels.map(x => x.roundOps));
      return {
        presetTitle: dyn?.wl ? `CostCatalog: ${dyn.wl.title}` : preset.title,
        fieldLabel: `GF(2^${fb})`,
        fieldBits: fb,
        baseDegree: 2,
        level: lv,
        stop: CUT_DP_STOPS[lv],
        baselineCells: maxCells,
        maxOps,
        ...cur
      };
    }

    const cur = preset.levels[lv];
    const maxCells = Math.max(1, preset.levels[0].cells);
    const maxOps = Math.max(1, ...preset.levels.map(x => x.roundOps));
    return {
      presetTitle: preset.title,
      fieldLabel: preset.fieldLabel,
      fieldBits: preset.fieldBits,
      baseDegree: preset.baseDegree,
      level: lv,
      stop: CUT_DP_STOPS[lv],
      baselineCells: maxCells,
      maxOps,
      ...cur
    };
  }

  function renderCutDpCard(nodeObj) {
    const m = evalCutDpModel(state.cutDpPreset, state.cutDpLevel, nodeObj);
    const cellPct = Math.min(100, Math.round((m.cells / Math.max(1, m.baselineCells)) * 100));
    const cellDropPct = Math.round(((m.baselineCells - m.cells) / Math.max(1, m.baselineCells)) * 100);
    const degPct = Math.min(100, Math.round((m.degree / 6) * 100));
    const opsPct = Math.min(100, Math.round((m.roundOps / Math.max(1, m.maxOps)) * 100));
    const rbrPct = m.deltaD === 0 ? 12 : Math.min(100, 28 + m.deltaD * 22);
    const rbrFormula = m.deltaD === 0
      ? `0 / 2^${m.fieldBits} = 0 (0.00b loss)`
      : `+${m.deltaD} / 2^${m.fieldBits} (+${Math.log2(m.deltaD + 1).toFixed(2)}b factor)`;

    const presetOpts = Object.values(CUT_DP_PRESETS).map(p =>
      `<option value="${escHtml(p.id)}" ${p.id === state.cutDpPreset ? 'selected' : ''}>${escHtml(p.title)}</option>`
    ).join('');
    const stopsHtml = CUT_DP_STOPS.map(st =>
      `<button type="button" class="cutdp-stop-btn ${st.level === 2 ? 'optimal' : ''} ${st.level === state.cutDpLevel ? 'active' : ''}" data-cutdp-stop="${st.level}" title="${escHtml(st.label)}">${escHtml(st.short)}</button>`
    ).join('');

    const badgeTxt = m.optimal
      ? '★ ZERO-LOSS POLY_D OPTIMAL'
      : m.deltaD > 0
      ? `Δd = +${m.deltaD} DEGREE TRADEOFF`
      : m.stop.tag;
    const noteCls = m.optimal ? 'optimal' : (m.deltaD > 0 ? 'tradeoff' : '');

    return `
      <section class="insp-card" id="cutdp-explorer-card">
        <div class="insp-card-hdr">
          <span>System D Polarity &amp; Poly_D Cut-DP Explorer</span>
          <span class="mono" style="color:${m.optimal ? 'var(--st-univ-fg)' : (m.deltaD > 0 ? 'var(--st-stagea-fg)' : 'var(--accent)')};">${escHtml(badgeTxt)}</span>
        </div>
        <div class="insp-card-body cutdp-wrap">
          <div class="cutdp-preset-row">
            <select class="cutdp-preset-sel" id="cutdp-preset-sel" aria-label="Cut-DP Workload Preset">${presetOpts}</select>
          </div>
          <div class="cutdp-slider-box">
            <input type="range" class="cutdp-slider" id="cutdp-slider" min="0" max="3" step="1" value="${state.cutDpLevel}" aria-label="System D Cut-DP Polarity Level">
            <div class="cutdp-stops">${stopsHtml}</div>
          </div>
          <div class="cutdp-metrics">
            <div class="cutdp-metric">
              <div class="cutdp-metric-hdr">
                <span class="cutdp-metric-lbl">Committed Cells (|V_cut|)</span>
                <span class="cutdp-metric-val">${fmtNum(m.cells)} cells${cellDropPct > 0 ? ` (−${cellDropPct}% vs ↓⁺)` : ' (baseline)'}</span>
              </div>
              <div class="cutdp-bar-track"><div class="cutdp-bar-fill cells" style="width:${Math.max(4, cellPct)}%"></div></div>
            </div>
            <div class="cutdp-metric">
              <div class="cutdp-metric-hdr">
                <span class="cutdp-metric-lbl">Max Algebraic Degree D</span>
                <span class="cutdp-metric-val" style="color:${m.deltaD === 0 ? 'var(--st-univ-fg)' : 'var(--st-stagea-fg)'};">D = ${m.degree} (Δd = ${m.deltaD === 0 ? '0' : '+' + m.deltaD})</span>
              </div>
              <div class="cutdp-bar-track"><div class="cutdp-bar-fill ${m.deltaD === 0 ? 'deg' : 'deg-warn'}" style="width:${degPct}%"></div></div>
            </div>
            <div class="cutdp-metric">
              <div class="cutdp-metric-hdr">
                <span class="cutdp-metric-lbl">Sumcheck Round Ops ((D+1)·evals)</span>
                <span class="cutdp-metric-val">${fmtNum(m.roundOps)} ops</span>
              </div>
              <div class="cutdp-bar-track"><div class="cutdp-bar-fill ops" style="width:${Math.max(6, opsPct)}%"></div></div>
            </div>
            <div class="cutdp-metric">
              <div class="cutdp-metric-hdr">
                <span class="cutdp-metric-lbl">RBR Soundness Shift Δε = Δd / |𝔽|</span>
                <span class="cutdp-metric-val" style="color:${m.deltaD === 0 ? 'var(--st-univ-fg)' : 'var(--st-stagea-fg)'};">${escHtml(rbrFormula)}</span>
              </div>
              <div class="cutdp-bar-track"><div class="cutdp-bar-fill ${m.deltaD === 0 ? 'rbr-zero' : 'rbr-loss'}" style="width:${rbrPct}%"></div></div>
            </div>
          </div>
          <div class="cutdp-note ${noteCls}">${escHtml(m.note)}</div>
        </div>
      </section>`;
  }

  // ---- Capability-Polled GatedAffordance ([law] / [rule] / [want]) & Obligation Preamble ----
  function getActiveSelectionNodes() {
    const s = sheetsById.get(state.sheetId) || initialSheet;
    const localMap = new Map((s.nodes || []).map(n => [n.id, n]));
    const out = [];
    for (const id of state.selectedNodeIds) {
      if (localMap.has(id)) out.push({ sheet: s, node: localMap.get(id) });
    }
    if (out.length === 0 && state.selectedNodeId && nodeIndex.has(state.selectedNodeId)) {
      out.push(nodeIndex.get(state.selectedNodeId));
    }
    if (out.length === 0 && s.nodes?.[0]) {
      out.push({ sheet: s, node: s.nodes[0] });
    }
    return out;
  }

  function pollGatedAffordances(selectionEntries) {
    const entries = selectionEntries || getActiveSelectionNodes();
    const nodes = entries.map(e => e.node);

    // [law] Gate & Cone Invariant Poll (refusal-only diagnostics)
    const refusals = [];
    let stampedDeclCount = 0;
    let totalDeclCount = 0;
    let openCkptCount = 0;
    let totalCkptCount = 0;

    for (const n of nodes) {
      const ds = resolveNodeDecls(n);
      totalDeclCount += ds.length;
      const stamped = ds.filter(d => d.gateStamp === 'verify_executable' || d.gateStamp === 'verify_soundness');
      stampedDeclCount += stamped.length;
      if (n._truth === 'external_unmounted') {
        refusals.push(`${n.id}: external target pkg \`${n.mountPkg || 'unmounted'}\` is absent from lakefile.lean.`);
      } else if (n._truth === 'cold_water_rejected') {
        refusals.push(`${n.id}: quarantined Cold-Water Rejected node (cannot admit production promotion).`);
      } else if (ds.length === 0) {
        refusals.push(`${n.id}: 0 compiled Lean declarations resolved (${n._truth}).`);
      } else if (stamped.length === 0) {
        refusals.push(`${n.id}: ${ds.length} decl(s) lack #verify_executable / #verify_soundness gateStamp.`);
      }

      const ckpts = n.claimReceipt?.checkpoints || n.checkpoints || [];
      totalCkptCount += ckpts.length;
      const openCps = ckpts.filter(c => !(c.done === true || c.status === 'proved'));
      openCkptCount += openCps.length;
      if (openCps.length > 0) {
        refusals.push(`${n.id}: ${openCps.length}/${ckpts.length} open RealizesTheory checkpoint(s) (${openCps.slice(0, 2).map(c => c.label || c.id).join('; ')}).`);
      }
      if (n.statusDowngradeReason) {
        refusals.push(`${n.id}: validator auto-downgraded (${n.statusDowngradeReason}).`);
      }
    }

    const lawAdmit = nodes.length > 0 && refusals.length === 0;
    const law = {
      kind: 'law',
      id: 'gate_cone_invariant',
      status: lawAdmit ? 'admit' : 'refuse',
      summary: lawAdmit
        ? `ADMIT · ${stampedDeclCount}/${totalDeclCount} gated decls, 0 open checkpoints`
        : `REFUSE · ${refusals.length} unmet gate(s)`,
      refusals,
      stampedDeclCount,
      totalDeclCount,
      openCkptCount,
      totalCkptCount
    };

    // [rule] Cut-DP & ParetoRatchet Simulator
    const primaryNode = nodes[0] || null;
    const cutEval = evalCutDpModel(state.cutDpPreset, state.cutDpLevel, primaryNode);
    const scen = evaluateScenario();
    const cellReductionPct = Math.round(((cutEval.baselineCells - cutEval.cells) / Math.max(1, cutEval.baselineCells)) * 100);
    const wcetNonIncreasing = cutEval.deltaD === 0 && cutEval.roundOps <= cutEval.maxOps;
    const memNonIncreasing = cutEval.cells <= cutEval.baselineCells;
    const ratchetAdmit = wcetNonIncreasing && memNonIncreasing;
    const rule = {
      kind: 'rule',
      id: 'cut_dp_pareto_ratchet',
      status: ratchetAdmit ? 'admit' : 'refuse',
      summary: ratchetAdmit
        ? `ADMIT · −${cellReductionPct}% cells, Δd=0, WCET ≤ ceiling`
        : `REFUSE · Δd=+${cutEval.deltaD} exceeds ParetoRatchet degree/WCET ceiling`,
      wcetNonIncreasing,
      memNonIncreasing,
      cellReductionPct,
      cutEval,
      rooflineMs: scen ? scen.rooflineMs : 0,
      trafficBytes: scen ? scen.trafficBytes : 0
    };

    // [want] Copy Typed-Hole Obligation Preamble
    const wantAdmit = nodes.length > 0;
    const want = {
      kind: 'want',
      id: 'copy_typed_hole_preamble',
      status: wantAdmit ? 'admit' : 'refuse',
      summary: wantAdmit
        ? `READY · ${nodes.length} box(es), ${totalDeclCount} decl(s), ${openCkptCount} open hole(s)`
        : 'Select at least 1 box',
      nodeCount: nodes.length,
      declCount: totalDeclCount,
      openCkptCount
    };

    return { law, rule, want };
  }

  function buildObligationPreamble(selectionEntries) {
    const entries = selectionEntries || getActiveSelectionNodes();
    const s = entries[0]?.sheet || sheetsById.get(state.sheetId) || initialSheet;
    const seedIds = entries.map(e => e.node.id);
    const cone = computeTransitiveObligationCone(s, seedIds);
    const poll = pollGatedAffordances(entries);
    const leanVer = DATA.meta?.leanVersion || '4.37.1';

    const lines = [];
    lines.push(`# Aurora Typed-Hole Obligation Preamble (Lean ${leanVer})`);
    lines.push('');
    lines.push(`- **Selected Boxes (|S| = ${entries.length}):** ${entries.map(e => `\`${e.node.id}\` (${e.node.title})`).join(', ')}`);
    lines.push(`- **Sheet Provenance:** \`${s.id}\` [${s._level || 'L1'}] — ${s.title || s.id}`);
    lines.push(`- **GatedAffordance \`[law]\` Poll:** ${poll.law.summary}`);
    lines.push(`- **GatedAffordance \`[rule]\` Cut-DP / ParetoRatchet:** ${poll.rule.summary} (${poll.rule.cutEval.presetTitle}, level ${poll.rule.cutEval.level})`);
    lines.push(`- **RecordedProjection / SupportSheaf Cone:** ↑ ${cone.upstreamNodes.size} upstream supports · ↓ ${cone.downstreamNodes.size} downstream invalidations · ⊘ ${cone.frameSkippedCount}/${cone.totalVisible} (${cone.frameSkippedPct}%) CoW frame-skipped`);
    lines.push('');

    if (poll.law.refusals.length > 0) {
      lines.push('## Active `[law]` Refusal Diagnostics (Must Discharge)');
      for (const r of poll.law.refusals) lines.push(`- ${r}`);
      lines.push('');
    }

    for (const { sheet, node } of entries) {
      const ds = resolveNodeDecls(node);
      const ckpts = node.claimReceipt?.checkpoints || node.checkpoints || [];
      const openCps = ckpts.filter(c => !(c.done === true || c.status === 'proved'));
      const ancClusters = clustersByNodeId.get(node.id) || [];

      lines.push(`---`);
      lines.push(`## Subsystem Box: \`${node.id}\` — ${node.title}`);
      lines.push(`- **Sheet:** \`${sheet.id}\` (${sheet._level || 'L1'}) · **Truth Status:** \`${node._truth}\` · **Kind:** \`${node.kind || 'node'}\``);
      if (node.sub1 || node.sub2) {
        lines.push(`- **Summary:** ${[node.sub1, node.sub2].filter(Boolean).join(' · ')}`);
      }
      if (node.obligation) {
        lines.push(`- **Obligation:** ${node.obligation}`);
      }
      if (node.decisionNeeded) {
        lines.push(`- **Stage-A Gate / Decision Needed:** ${node.decisionNeeded}`);
      }
      if (node.rejectionReason) {
        lines.push(`- **Cold-Water Rejection Receipt:** ${node.rejectionReason}`);
      }
      lines.push('');

      // Compiler-extracted Lean 4 declarations + immediate usedConsts supports
      lines.push(`### Compiler-Extracted Lean ${leanVer} Declarations (${ds.length})`);
      if (ds.length === 0) {
        lines.push('_No compiled Lean declaration currently pinned to this box._');
      } else {
        const supportDecls = new Map();
        for (const d of ds) {
          const fn = d.fullName || d.name || '';
          const loc = d.file ? `${d.file}:L${d.lineStart || 1}-L${d.lineEnd || d.lineStart || 1}` : (d.module || fn);
          const axTxt = (d.axioms && d.axioms.length > 0) ? d.axioms.join(', ') : '0 axioms (constructive)';
          lines.push(`- **\`${fn}\`** (\`${loc}\`) · gateStamp=\`${d.gateStamp || 'none'}\` · grade=\`${d.strengthGrade || 'type_or_def'}\` · axioms=\`${axTxt}\``);
          lines.push('```lean');
          lines.push(d.signature || fn);
          lines.push('```');
          for (const dep of (d.usedConsts || [])) {
            if (declsMap[dep] && !supportDecls.has(dep)) supportDecls.set(dep, declsMap[dep]);
          }
        }
        if (supportDecls.size > 0) {
          lines.push('');
          lines.push(`#### Immediate \`usedConsts\` Support Declarations (${supportDecls.size})`);
          for (const [depName, depObj] of Array.from(supportDecls.entries()).slice(0, 14)) {
            const dLoc = depObj.file ? `${depObj.file}:L${depObj.lineStart || 1}` : (depObj.module || '');
            const oneLineSig = String(depObj.signature || depName).replace(/\s+/g, ' ').slice(0, 140);
            lines.push(`- \`${depName}\` (${dLoc}): \`${oneLineSig}\``);
          }
        }
      }
      lines.push('');

      // Open Checkpoints -> Ready-to-fill Lean 4 Typed Holes
      if (openCps.length > 0) {
        lines.push(`### Open Checkpoints as Lean ${leanVer} Typed-Hole Stubs (${openCps.length}/${ckpts.length} open)`);
        lines.push('```lean');
        openCps.forEach((c, idx) => {
          const rawIdent = c.decl ? String(c.decl).split('.').pop() : `${node.id.replace(/[^a-zA-Z0-9_]/g, '_')}_ckpt_${idx + 1}`;
          const safeIdent = rawIdent.replace(/[^a-zA-Z0-9_]/g, '_');
          lines.push(`/-- Open Checkpoint (${c.id || idx + 1}): ${c.label || rawIdent} -/`);
          if (c.decl) lines.push(`-- Target declaration: ${c.decl}`);
          lines.push(`theorem ${safeIdent}_obligation : Prop := by`);
          lines.push(`  exact ?_ -- Typed hole: discharge "${c.label || rawIdent}"`);
          lines.push('');
        });
        lines.push('```');
        lines.push('');
      }

      // ClaimReceipts & Ancestor MustPreserve / whatDies
      const budget = artifactReceipt(node);
      if (budget || ancClusters.length > 0) {
        lines.push('### ClaimReceipts, MustPreserve & WhatDies');
        if (budget) {
          lines.push(`- **${budget.title} (${budget.status})**`);
          for (const [k, v] of budget.rows) lines.push(`  - ${k} · ${v}`);
          if (budget.note) lines.push(`  - ${budget.note}`);
        }
        for (const cl of ancClusters) {
          lines.push(`- **\`ancestor://${cl.repo}/${cl.relPath}\`** [\`${cl.disposition}\`, ${cl.loc || 0} → ~${cl.portLocEstimate || 0} LoC]`);
          if (cl.whatDies) lines.push(`  - **whatDies:** ${cl.whatDies}`);
          for (const mp of (cl.mustPreserve || [])) {
            lines.push(`  - **mustPreserve:** ${mp}`);
          }
        }
        lines.push('');
      }
    }

    lines.push('---');
    lines.push('### Proof-Authoring Guardrails');
    lines.push('- Preserve 0 `sorryAx`, 0 custom axioms, and constructive 0-`Classical.choice` extractors where gated by `#verify_executable`.');
    lines.push(`- Maintain MonotoneRecordedProjection frame-invariance across the ${cone.frameSkippedCount} untouched sibling box(es) on sheet \`${s.id}\`.`);
    return lines.join('\n');
  }

  function renderAffordanceBar(selectionEntries) {
    const poll = pollGatedAffordances(selectionEntries);
    const lawCls = poll.law.status === 'admit' ? 'admit' : 'refuse';
    const ruleCls = poll.rule.status === 'admit' ? 'admit' : 'refuse';

    let drawerHtml = '';
    if (state.affExpanded === 'law') {
      const items = poll.law.refusals.length > 0
        ? `<ul>${poll.law.refusals.map(r => `<li>${escHtml(r)}</li>`).join('')}</ul>`
        : `<div style="color:var(--st-univ-fg);font-weight:600;">✓ All selected box(es) satisfy gateStamp, receipt backing, and lakefile mount integrity.</div>`;
      drawerHtml = `
        <div class="aff-drawer">
          <div class="mono" style="font-weight:700;color:var(--text-main);">[law] Gate &amp; Cone Invariant Poll (${escHtml(poll.law.status.toUpperCase())})</div>
          ${items}
        </div>`;
    } else if (state.affExpanded === 'rule') {
      drawerHtml = `
        <div class="aff-drawer">
          <div class="mono" style="font-weight:700;color:var(--text-main);">[rule] Cut-DP &amp; ParetoRatchetCert Preview (${escHtml(poll.rule.status.toUpperCase())})</div>
          <div>Preset: <strong>${escHtml(poll.rule.cutEval.presetTitle)}</strong> @ ${escHtml(poll.rule.cutEval.stop.tag)}</div>
          <div class="mono">WCET non-increasing: ${poll.rule.wcetNonIncreasing ? '✓ YES' : '✕ NO (Δd > 0)'} · Mem/Cells non-increasing: ${poll.rule.memNonIncreasing ? '✓ YES' : '✕ NO'} (−${poll.rule.cellReductionPct}% cells)</div>
          <div class="mono" style="color:var(--text-muted);">Active Roofline: ${fmtMs(poll.rule.rooflineMs)} · DRAM ${fmtBytes(poll.rule.trafficBytes)}</div>
        </div>`;
    }

    return `
      <div class="affordance-bar" id="gated-affordance-bar">
        <div class="aff-bar-hdr">
          <span>GatedAffordance Operator Bar (poll)</span>
          <span class="mono">${selectionEntries.length} selected · Key O</span>
        </div>
        <div class="aff-btn-row">
          <button type="button" class="aff-btn ${lawCls} ${state.affExpanded === 'law' ? 'active' : ''}" id="aff-btn-law" title="${escHtml(poll.law.summary)}">
            <span class="aff-tag"><span>[law]</span><span class="${lawCls}-lbl">${poll.law.status === 'admit' ? '✓ ADMIT' : '✕ REFUSE'}</span></span>
            <span class="aff-name">Gate &amp; Cone</span>
          </button>
          <button type="button" class="aff-btn ${ruleCls} ${state.affExpanded === 'rule' ? 'active' : ''}" id="aff-btn-rule" title="${escHtml(poll.rule.summary)}">
            <span class="aff-tag"><span>[rule]</span><span class="${ruleCls}-lbl">${poll.rule.status === 'admit' ? '✓ RATCHET' : '⚠ CHECK'}</span></span>
            <span class="aff-name">ParetoRatchet</span>
          </button>
          <button type="button" class="aff-btn want-primary" id="aff-btn-want" title="Copy Typed-Hole Obligation Preamble &amp; open modal (Key O)">
            <span class="aff-tag"><span>[want]</span><span style="color:var(--accent);">COPY ↗</span></span>
            <span class="aff-name">Prompt Preamble</span>
          </button>
        </div>
        ${drawerHtml}
      </div>`;
  }

  let lastGeneratedPreamble = '';

  function renderAffordanceModal() {
    const body = document.getElementById('affordance-modal-body');
    if (!body) return;
    const entries = getActiveSelectionNodes();
    const poll = pollGatedAffordances(entries);
    const preamble = buildObligationPreamble(entries);
    lastGeneratedPreamble = preamble;

    const lawBoxCls = poll.law.status === 'admit' ? 'ok' : 'err';
    const ruleBoxCls = poll.rule.status === 'admit' ? 'ok' : '';
    const refList = poll.law.refusals.length > 0
      ? `<div class="callout probe"><div class="callout-title">[law] Refusal Diagnostics (${poll.law.refusals.length})</div><ul style="margin-left:16px;">${poll.law.refusals.map(r => `<li>${escHtml(r)}</li>`).join('')}</ul></div>`
      : `<div class="tel-check-card ok"><div class="mono" style="color:var(--st-univ-fg);font-weight:700;">✓ [law] ADMIT — All selected boxes satisfy gateStamp, checkpoint, and mount invariants.</div></div>`;

    body.innerHTML = `
      <div class="kpi-strip">
        <div class="kpi-box"><div class="kpi-lbl">Selected Boxes</div><div class="kpi-val">${entries.length}</div></div>
        <div class="kpi-box"><div class="kpi-lbl">Lean Decls</div><div class="kpi-val">${poll.law.totalDeclCount}</div></div>
        <div class="kpi-box"><div class="kpi-lbl">Open Typed Holes</div><div class="kpi-val">${poll.law.openCkptCount}</div></div>
        <div class="kpi-box ${lawBoxCls}"><div class="kpi-lbl">[law] Gate Poll</div><div class="kpi-val" style="font-size:13px;">${poll.law.status.toUpperCase()}</div></div>
        <div class="kpi-box ${ruleBoxCls}"><div class="kpi-lbl">[rule] Ratchet</div><div class="kpi-val" style="font-size:13px;">${poll.rule.status.toUpperCase()}</div></div>
      </div>
      ${refList}
      <div class="tel-sec-hdr">
        <span>[want] Deterministic Aurora Proof-Authoring Prompt Preamble (Offline &amp; LAN Ready)</span>
        <span class="mono">${preamble.length.toLocaleString()} chars · POST /__auroradoc/preamble</span>
      </div>
      <textarea class="preamble-textarea" id="preamble-textarea" readonly spellcheck="false"></textarea>
    `;
    const ta = document.getElementById('preamble-textarea');
    if (ta) ta.value = preamble;
  }

  function openAffordanceModal(autoCopy = false) {
    openModal('affordance');
    if (autoCopy && lastGeneratedPreamble) {
      const btn = document.getElementById('btn-modal-copy-preamble');
      copyText(lastGeneratedPreamble, btn);
    }
  }

  function toggleMultiSelectNode(nodeId) {
    if (!nodeIndex.has(nodeId)) return;
    const hit = nodeIndex.get(nodeId);
    if (hit.sheet.id !== state.sheetId) {
      navigateToSheet(hit.sheet.id, nodeId, true);
      return;
    }
    if (state.selectedNodeIds.has(nodeId)) {
      if (state.selectedNodeIds.size > 1) {
        state.selectedNodeIds.delete(nodeId);
        if (state.selectedNodeId === nodeId) {
          state.selectedNodeId = Array.from(state.selectedNodeIds)[state.selectedNodeIds.size - 1];
        }
      }
    } else {
      state.selectedNodeIds.add(nodeId);
      state.selectedNodeId = nodeId;
    }
    state.coneActive = true;
    renderAll(false);
  }

  function clearMultiSelect() {
    if (state.selectedNodeId) {
      state.selectedNodeIds = new Set([state.selectedNodeId]);
    } else {
      state.selectedNodeIds = new Set();
    }
    renderAll(false);
  }

  function toggleObligationCone(forceVal) {
    state.obligationConeLens = forceVal !== undefined ? Boolean(forceVal) : !state.obligationConeLens;
    if (state.obligationConeLens) state.coneActive = true;
    renderCanvas();
    renderInspector();
  }

  function renderHiGraphSvg() {
    const s = sheetsById.get(state.sheetId) || initialSheet;
    const svg = document.getElementById('concept-svg');
    svg.innerHTML = '';
    const [vw, vh] = s.viewBox || [1280, 760];
    svg.setAttribute('viewBox', `0 0 ${vw} ${vh}`);

    document.getElementById('stage-level-pill').textContent = s._level || 'L1';
    document.getElementById('stage-title').textContent = s.title || s.id;
    document.getElementById('stage-thesis').textContent = s.thesis || '';

    const defs = createSvgEl('defs');
    appendSharedSvgDefs(defs);
    svg.appendChild(defs);

    const rootG = createSvgEl('g', { id: 'svg-pan-zoom' });
    applyTransformToGroup(rootG);

    const isMorgueZone = (z) => z.tone === 'morgue' || z.collapsible === true;
    const isMorgueNode = (n) => Boolean(n.isMorgue) || n._truth === 'cold_water_rejected' || n.slot === 'morgue';

    let hiddenMorgueCount = 0;
    const visibleNodes = (s.nodes || []).filter(n => {
      if (state.hideMorgue && isMorgueNode(n)) {
        hiddenMorgueCount++;
        return false;
      }
      return true;
    });
    const localNodes = new Map(visibleNodes.map(n => [n.id, n]));

    // Layer 0: Zones
    for (const z of (s.zones || [])) {
      if (state.hideMorgue && isMorgueZone(z)) continue;
      const zg = createSvgEl('g');
      zg.appendChild(createSvgEl('rect', {
        x: z.x, y: z.y, width: z.w, height: z.h,
        class: `svg-zone-rect ${z.tone || 'core'}`
      }));
      const zt = createSvgEl('text', { x: z.x + 11, y: z.y + 16, class: 'svg-zone-label' });
      zt.textContent = z.label || '';
      zg.appendChild(zt);
      rootG.appendChild(zg);
    }

    // ---- Recorded-Read & Transitive Obligation-Cone Lens (MonotoneRecordedProjection + SupportSheaf) ----
    function getSheetSelectedIds(sheetObj, visibleMap) {
      const ids = [];
      for (const id of state.selectedNodeIds) {
        if (visibleMap.has(id)) ids.push(id);
      }
      if (ids.length === 0 && state.selectedNodeId && visibleMap.has(state.selectedNodeId)) {
        ids.push(state.selectedNodeId);
      }
      return ids;
    }

    const seedIds = getSheetSelectedIds(s, localNodes);
    const seedSet = new Set(seedIds);
    const useTransitiveCone = state.obligationConeLens || state.overlay === 'C' || seedSet.size > 1;
    const obligCone = computeTransitiveObligationCone(s, seedIds, localNodes);

    const upNodes = new Set();
    const downNodes = new Set();
    const upEdges = new Set();
    const downEdges = new Set();
    if (useTransitiveCone && seedSet.size > 0) {
      for (const id of obligCone.upstreamNodes) upNodes.add(id);
      for (const id of obligCone.downstreamNodes) downNodes.add(id);
      for (const eid of obligCone.upstreamEdges) upEdges.add(eid);
      for (const eid of obligCone.downstreamEdges) downEdges.add(eid);
    } else if (state.coneActive && state.selectedNodeId && localNodes.has(state.selectedNodeId)) {
      const sel = localNodes.get(state.selectedNodeId);
      for (const e of (s.edges || [])) {
        if (e.to === state.selectedNodeId) { upNodes.add(e.from); upEdges.add(e.id); }
        if (e.from === state.selectedNodeId) { downNodes.add(e.to); downEdges.add(e.id); }
      }
      const sqN = sel.squareNodes || sel.witnessCorners || [];
      const sqE = sel.squareEdges || sel.witnessEdges || [];
      sqN.forEach((sn, idx) => (idx < 2 ? upNodes : downNodes).add(sn));
      sqE.forEach((se, idx) => (idx % 2 === 0 ? upEdges : downEdges).add(se));
    }

    // Layer 1: Pinned Parent Port Rails (Left Input Premises + Right Output Guarantees)
    const rails = getSheetPortRails(s);
    const zoneIds = new Set((s.zones || []).map(z => z.id));
    const hasExplicitPortWires = (s.edges || []).some(e => e.isPortWire);
    const renderPortRail = (ports, side) => {
      if (!ports || ports.length === 0) return;
      const isLeft = side === 'left';
      const defaultW = 148;
      const defaultH = 42;
      const defaultX = isLeft ? 10 : (vw - defaultW - 10);
      const trackX = ports[0].x != null ? Math.min(...ports.map(p => p.x)) - 6 : defaultX - 6;
      const trackW = (ports[0].w || defaultW) + 12;
      const trackY = ports[0].y != null ? Math.max(8, Math.min(...ports.map(p => p.y)) - 22) : 34;
      const maxY = ports[0].y != null
        ? Math.max(...ports.map(p => p.y + (p.h || defaultH))) + 10
        : (trackY + 26 + ports.length * (defaultH + 10));

      const hasPrebuiltZone = isLeft ? zoneIds.has('zone-rail-input') : zoneIds.has('zone-rail-output');
      if (!hasPrebuiltZone) {
        rootG.appendChild(createSvgEl('rect', {
          x: trackX, y: trackY, width: trackW, height: Math.max(60, maxY - trackY),
          class: 'svg-rail-track'
        }));
        const hdr = createSvgEl('text', { x: trackX + 8, y: trackY + 14, class: 'svg-rail-hdr' });
        hdr.textContent = isLeft ? '↦ INPUT PREMISES' : 'OUTPUT GUARANTEES ↦';
        rootG.appendChild(hdr);
      }

      ports.forEach((p, idx) => {
        const pid = p.portId || p.id || `port-${side}-${idx}`;
        const px = p.x != null ? p.x : defaultX;
        const py = p.y != null ? p.y : (trackY + 22 + idx * (defaultH + 10));
        const pw = p.w || defaultW;
        const ph = p.h || defaultH;

        // Draw fallback boundary wires only when layout_templates did not emit orthogonal isPortWire edges
        const localTargets = p.localNodeIds || p.connectedNodeIds || [];
        const wireEls = [];
        if (!hasExplicitPortWires) {
          for (const lid of localTargets) {
            const ln = localNodes.get(lid);
            if (!ln) continue;
            const x1 = isLeft ? (px + pw) : px;
            const y1 = py + ph / 2;
            const x2 = isLeft ? ln.x : (ln.x + ln.w);
            const y2 = ln.y + ln.h / 2;
            const mx = (x1 + x2) / 2;
            const wEl = createSvgEl('path', {
              d: `M ${x1} ${y1} C ${mx} ${y1} ${mx} ${y2} ${x2} ${y2}`,
              class: 'svg-port-wire' + (state.selectedNodeId === lid ? ' active' : '')
            });
            rootG.appendChild(wEl);
            wireEls.push(wEl);
          }
        }

        const pg = createSvgEl('g', { class: 'svg-port-group', 'data-port-id': pid, tabindex: '0', role: 'button' });
        pg.appendChild(createSvgEl('rect', { x: px, y: py, width: pw, height: ph, class: 'svg-port-card' }));
        const clipId = `clip-port-${side}-${idx}`;
        const cp = createSvgEl('clipPath', { id: clipId });
        cp.appendChild(createSvgEl('rect', { x: px + 4, y: py + 2, width: pw - 8, height: ph - 4 }));
        defs.appendChild(cp);

        const inner = createSvgEl('g', { 'clip-path': `url(#${clipId})` });
        const pt = createSvgEl('text', { x: px + 7, y: py + 16, class: 'svg-port-title' });
        pt.textContent = (isLeft ? '← ' : '') + (p.label || p.portId || 'Port') + (isLeft ? '' : ' →');
        inner.appendChild(pt);
        const phTxt = createSvgEl('text', { x: px + 7, y: py + 31, class: 'svg-port-hint' });
        phTxt.textContent = p.typeHint || p.edgeLabel || (p.targetSheetId ? `Jump: ${p.targetSheetId}` : '');
        inner.appendChild(phTxt);
        pg.appendChild(inner);

        pg.addEventListener('mouseenter', () => {
          wireEls.forEach(w => w.classList.add('active'));
          for (const w of rootG.querySelectorAll(`[data-port-wire="${CSS.escape(pid)}"]`)) w.classList.add('upstream');
        });
        pg.addEventListener('mouseleave', () => {
          wireEls.forEach(w => w.classList.remove('active'));
          for (const w of rootG.querySelectorAll(`[data-port-wire="${CSS.escape(pid)}"]`)) w.classList.remove('upstream');
        });
        pg.addEventListener('click', (ev) => {
          ev.stopPropagation();
          if (p.targetSheetId && sheetsById.has(p.targetSheetId)) {
            navigateToSheet(p.targetSheetId, p.targetNodeId || null, true);
          } else if (localTargets[0] && localNodes.has(localTargets[0])) {
            selectNode(localTargets[0], true);
          }
        });
        rootG.appendChild(pg);
      });
    };
    renderPortRail(rails.left, 'left');
    renderPortRail(rails.right, 'right');

    // Layer 2: Edges + Clickable Morphism Pills
    const scenario = state.overlay === 'P' ? evaluateScenario() : null;
    for (const e of (s.edges || [])) {
      const src = localNodes.get(e.from);
      const dst = localNodes.get(e.to);
      if (!e.path && (!src || !dst)) continue;
      if (state.hideMorgue && ((e.from && !src && !e.isPortWire) || (e.to && !dst && !e.isPortWire))) continue;

      let dPath = e.path;
      let lx = e.lx, ly = e.ly;
      if (!dPath && src && dst) {
        const { x1, y1, x2, y2 } = portAnchor(src, dst);
        lx = lx ?? (x1 + x2) / 2;
        ly = ly ?? (y1 + y2) / 2;
        dPath = `M ${x1} ${y1} Q ${lx} ${ly} ${x2} ${y2}`;
      } else if (dPath && (lx == null || ly == null)) {
        lx = 0; ly = 0;
      }

      const isUp = upEdges.has(e.id);
      const isDown = downEdges.has(e.id);
      const isSelEdge = state.selectedEdgeId === e.id;
      const eKind = e.isPortWire ? 'portwire' : (e.kind || 'default');

      let markerId = 'arr-default';
      if (isUp) markerId = useTransitiveCone ? 'arr-cone-up' : 'arr-up';
      else if (isDown) markerId = useTransitiveCone ? 'arr-cone-down' : 'arr-down';
      else if (eKind === 'portwire') markerId = 'arr-port';
      else if (eKind === 'probe' || eKind === 'stage_a') markerId = 'arr-probe';
      else if (eKind === 'ext') markerId = 'arr-ext';
      else if (eKind === 'budget') markerId = 'arr-budget';
      else if (eKind === 'rejected') markerId = 'arr-rej';

      let egClass = 'svg-edge-group';
      if (isSelEdge) egClass += ' selected';
      if (isUp) egClass += useTransitiveCone ? ' cone-upstream' : ' upstream';
      if (isDown) egClass += useTransitiveCone ? ' cone-downstream' : ' downstream';
      if ((state.coneActive || useTransitiveCone) && seedSet.size > 0 && !isUp && !isDown && !isSelEdge && !e.isPortWire) {
        egClass += ' dimmed';
      }

      const ovWeight = e.overlayWeights?.[state.overlay];
      const pathAttrs = {
        d: dPath,
        class: `svg-edge-path ${eKind}`,
        'marker-end': `url(#${markerId})`
      };
      if (ovWeight && !isUp && !isDown && !isSelEdge) {
        pathAttrs.style = `stroke-width: ${(1.5 * Math.max(0.7, Math.min(2.6, Number(ovWeight)))).toFixed(2)}px;`;
      }

      const egAttrs = { class: egClass, 'data-edge-id': e.id };
      if (e.isPortWire) {
        const portRef = localNodes.has(e.from) ? e.to : e.from;
        if (portRef) egAttrs['data-port-wire'] = portRef;
      }
      const eg = createSvgEl('g', egAttrs);
      eg.appendChild(createSvgEl('path', pathAttrs));

      if (e.label && lx != null && ly != null) {
        const pw = e.pw || Math.max(52, e.label.length * 6.1 + 14);
        const ph = e.ph || 18;
        eg.appendChild(createSvgEl('rect', {
          x: lx - pw / 2, y: ly - ph / 2, width: pw, height: ph,
          class: 'svg-edge-pill'
        }));
        const et = createSvgEl('text', { x: lx, y: ly, class: 'svg-edge-text' });
        et.textContent = e.label;
        eg.appendChild(et);
      }

      eg.addEventListener('click', (ev) => {
        ev.stopPropagation();
        state.selectedEdgeId = e.id;
        if (e.to && localNodes.has(e.to)) state.selectedNodeId = e.to;
        state.coneActive = true;
        renderAll(false);
      });
      rootG.appendChild(eg);
    }

    // Layer 3: Spatial Concept Nodes (fixed coordinates across all overlays!)
    for (const n of visibleNodes) {
      const isSel = seedSet.has(n.id);
      const isUp = upNodes.has(n.id);
      const isDown = downNodes.has(n.id);
      const tMeta = TRUTH_META[n._truth] || TRUTH_META.stage_a;
      const filterMatch = state.statusFilter === 'all'
        || n._truth === state.statusFilter
        || tMeta.group === state.statusFilter;

      const { cls: ovCls, badge: ovBadgeBase } = computeOverlayClassAndBadge(n, scenario);
      let ovBadge = ovBadgeBase;
      if (useTransitiveCone && !isSel) {
        if (isUp && isDown) ovBadge = '↑↓ READ+INVAL';
        else if (isUp) ovBadge = obligCone.upstreamLean.has(n.id) ? '↑ READ (Lean)' : '↑ READ';
        else if (isDown) ovBadge = obligCone.downstreamLean.has(n.id) ? '↓ INVAL (Lean)' : '↓ INVAL';
      }

      let nClass = `svg-node ${n._truth}`;
      if (ovCls) nClass += ` ${ovCls}`;
      if (isSel) nClass += ' selected';
      else if (useTransitiveCone && isUp && isDown) nClass += ' cone-both';
      else if (useTransitiveCone && isUp) nClass += ' cone-upstream';
      else if (useTransitiveCone && isDown) nClass += ' cone-downstream';
      else if (isUp) nClass += ' upstream';
      else if (isDown) nClass += ' downstream';

      if (!filterMatch) nClass += ' dimmed';
      else if (useTransitiveCone && seedSet.size > 0 && !isSel && !isUp && !isDown) nClass += ' cow-frame-skipped';
      else if (state.coneActive && state.selectedNodeId && !isSel && !isUp && !isDown) nClass += ' dimmed';

      const ng = createSvgEl('g', {
        class: nClass,
        'data-node-id': n.id,
        tabindex: '0',
        role: 'button',
        'aria-label': n.title
      });

      const clipId = `clip-node-${n.id}`;
      const cp = createSvgEl('clipPath', { id: clipId });
      cp.appendChild(createSvgEl('rect', { x: n.x + 3, y: n.y + 2, width: n.w - 6, height: n.h - 4 }));
      defs.appendChild(cp);

      ng.appendChild(createSvgEl('rect', {
        x: n.x, y: n.y, width: n.w, height: n.h,
        class: 'svg-node-card'
      }));

      // Teal-amber top split ribbon for Mechanized Seed nodes
      if (n._truth === 'mechanized_seed') {
        ng.appendChild(createSvgEl('rect', { x: n.x + 1, y: n.y + 1, width: (n.w - 2) / 2, height: 3, fill: '#14b8a6', rx: 2 }));
        ng.appendChild(createSvgEl('rect', { x: n.x + 1 + (n.w - 2) / 2, y: n.y + 1, width: (n.w - 2) / 2, height: 3, fill: '#f59e0b', rx: 2 }));
      }

      const inner = createSvgEl('g', { 'clip-path': `url(#${clipId})` });

      // Row 1: zero-boast truth badge + kind
      const kb = createSvgEl('text', { x: n.x + 9, y: n.y + 16, class: 'svg-node-kbadge' });
      const twoCellMark = n.isTwoCell ? '∎ ' : '';
      kb.textContent = `${twoCellMark}${tMeta.short} · ${n.kind || 'node'}`;
      inner.appendChild(kb);

      // Right-aligned badge: overlay pill OR portal chip
      if (ovBadge && (state.overlay !== 'S' || (useTransitiveCone && (isUp || isDown)))) {
        const bw = Math.min(n.w - 18, ovBadge.length * 5.6 + 10);
        const bx = n.x + n.w - bw - 7;
        const by = n.y + 5;
        inner.appendChild(createSvgEl('rect', { x: bx, y: by, width: bw, height: 15, class: 'svg-ov-pill' }));
        const bt = createSvgEl('text', { x: bx + 5, y: by + 10.5, class: 'svg-ov-pill-txt' });
        bt.textContent = ovBadge;
        inner.appendChild(bt);
      } else if (n._portal && n._portal.sheetId) {
        const plbl = `⤢ ${n._portal.label || 'Dive'}`;
        const pw = plbl.length * 5.7 + 10;
        const px = n.x + n.w - pw - 7;
        const py = n.y + 5;
        const pBtn = createSvgEl('g', { class: 'svg-portal-chip' });
        pBtn.appendChild(createSvgEl('rect', { x: px, y: py, width: pw, height: 15, class: 'svg-portal-rect' }));
        const pt = createSvgEl('text', { x: px + 5, y: py + 10.5, class: 'svg-portal-text' });
        pt.textContent = plbl;
        pBtn.appendChild(pt);
        pBtn.addEventListener('click', (ev) => {
          ev.stopPropagation();
          state.highlightDecl = null;
          navigateToSheet(n._portal.sheetId, n._portal.nodeId || null, true);
        });
        inner.appendChild(pBtn);
      } else if (ovBadge) {
        const bw = Math.min(n.w - 18, ovBadge.length * 5.6 + 10);
        const bx = n.x + n.w - bw - 7;
        const by = n.y + 5;
        inner.appendChild(createSvgEl('rect', { x: bx, y: by, width: bw, height: 15, class: 'svg-ov-pill' }));
        const bt = createSvgEl('text', { x: bx + 5, y: by + 10.5, class: 'svg-ov-pill-txt' });
        bt.textContent = ovBadge;
        inner.appendChild(bt);
      }

      // Row 2: Title
      const tt = createSvgEl('text', { x: n.x + 9, y: n.y + 36, class: 'svg-node-title' });
      tt.textContent = n.title || n.id;
      inner.appendChild(tt);

      // Row 3 & 4: Mathematical subtitles
      if (n.sub1) {
        const s1 = createSvgEl('text', { x: n.x + 9, y: n.y + 52, class: 'svg-node-sub' });
        s1.textContent = n.sub1;
        inner.appendChild(s1);
      }
      if (n.sub2 && n.h >= 68) {
        const s2 = createSvgEl('text', { x: n.x + 9, y: n.y + 67, class: 'svg-node-sub2' });
        s2.textContent = n.sub2;
        inner.appendChild(s2);
      }

      ng.appendChild(inner);

      // Multi-select corner check badge when > 1 box is selected
      if (isSel && seedSet.size > 1) {
        ng.appendChild(createSvgEl('circle', { cx: n.x + n.w - 3, cy: n.y + 3, r: 8, class: 'svg-multiselect-badge' }));
        const ck = createSvgEl('text', { x: n.x + n.w - 3, y: n.y + 3.4, class: 'svg-multiselect-txt' });
        ck.textContent = '✓';
        ng.appendChild(ck);
      }

      ng.addEventListener('click', (ev) => {
        ev.stopPropagation();
        state.selectedEdgeId = null;
        state.highlightDecl = null;
        if (ev.shiftKey) {
          toggleMultiSelectNode(n.id);
        } else {
          selectNode(n.id, true);
        }
      });
      ng.addEventListener('dblclick', (ev) => {
        ev.stopPropagation();
        if (n._portal && n._portal.sheetId) {
          state.highlightDecl = null;
          navigateToSheet(n._portal.sheetId, n._portal.nodeId || null, true);
        }
      });
      ng.addEventListener('keydown', (ev) => {
        if (ev.key === 'Enter' || ev.key === ' ') {
          ev.preventDefault();
          if (ev.shiftKey) toggleMultiSelectNode(n.id);
          else selectNode(n.id, true);
        }
      });
      rootG.appendChild(ng);
    }

    svg.appendChild(rootG);

    // Update Floating Selection & Transitive Obligation-Cone Pill
    renderSelectionConePill(obligCone, seedIds, useTransitiveCone);

    const obligBtn = document.getElementById('btn-oblig-cone');
    if (obligBtn) obligBtn.classList.toggle('active', Boolean(state.obligationConeLens));

    const hudNote = document.getElementById('hud-mode-note');
    const morgueTxt = state.hideMorgue && hiddenMorgueCount > 0 ? ` · ${hiddenMorgueCount} morgue hidden (M)` : '';
    const coneTxt = useTransitiveCone
      ? ` · Cone ↑${obligCone.upstreamNodes.size} / ↓${obligCone.downstreamNodes.size} / CoW Skip ${obligCone.frameSkippedPct}%`
      : '';
    hudNote.textContent = `· Overlay [${state.overlay}]${coneTxt} · Shift+Click multi-select · O Preamble${morgueTxt}`;
  }

  // ---- Live Module / Theorem Dependency Cone Explorer ----
  function renderLiveConeSvg() {
    const pill = document.getElementById('selection-cone-pill');
    if (pill) pill.classList.remove('visible');
    const svg = document.getElementById('concept-svg');
    svg.innerHTML = '';
    const vw = 1280, vh = 760;
    svg.setAttribute('viewBox', `0 0 ${vw} ${vh}`);

    const declName = state.coneDeclName;
    const decl = declName ? declsMap[declName] : null;
    document.getElementById('stage-level-pill').textContent = 'CONE';
    document.getElementById('stage-title').textContent = decl
      ? `Live Dependency Cone: ${decl.fullName}`
      : 'Live Compiler Module/Theorem Dependency Cone';
    document.getElementById('stage-thesis').textContent = decl
      ? `${decl.module} (${decl.file || ''}:L${decl.lineStart || 0}) — upstream usedConsts & reverse-impact downstream callers from Lean Environment`
      : 'Click any Lean declaration in the left sidebar to inspect its live upstream and downstream dependency cone.';

    const defs = createSvgEl('defs');
    appendSharedSvgDefs(defs);
    svg.appendChild(defs);

    const rootG = createSvgEl('g', { id: 'svg-pan-zoom' });
    applyTransformToGroup(rootG);

    if (!decl) {
      const msg = createSvgEl('text', { x: 640, y: 360, 'text-anchor': 'middle', class: 'svg-node-title' });
      msg.textContent = 'No Lean declarations loaded in lean_env.json yet.';
      rootG.appendChild(msg);
      svg.appendChild(rootG);
      return;
    }

    const upAll = (decl.usedConsts || []).filter(c => Boolean(declsMap[c]));
    const extUpCount = (decl.usedConsts || []).length - upAll.length;
    const downAll = (usedByIndex.get(decl.fullName) || []).filter(c => Boolean(declsMap[c]));

    const upList = upAll.slice(0, 12);
    const downList = downAll.slice(0, 12);

    // 3 zones
    const zones = [
      { x: 24, y: 24, w: 360, h: vh - 48, label: `UPSTREAM USED CONSTS (${upAll.length} local${extUpCount ? ` · +${extUpCount} std` : ''})`, tone: 'core' },
      { x: 430, y: 24, w: 420, h: vh - 48, label: 'FOCUSED LEAN DECLARATION', tone: 'proof' },
      { x: 896, y: 24, w: 360, h: vh - 48, label: `DOWNSTREAM REVERSE IMPACT (${downAll.length})`, tone: 'os' }
    ];
    for (const z of zones) {
      rootG.appendChild(createSvgEl('rect', { x: z.x, y: z.y, width: z.w, height: z.h, class: `svg-zone-rect ${z.tone}` }));
      const zt = createSvgEl('text', { x: z.x + 12, y: z.y + 18, class: 'svg-zone-label' });
      zt.textContent = z.label;
      rootG.appendChild(zt);
    }

    const centerBox = { x: 460, y: Math.round(vh / 2 - 58), w: 360, h: 116 };

    const drawDeclNode = (dObj, box, role) => {
      const truthCls = dObj.strengthGrade === 'universal_theorem' ? 'mechanized_universal'
        : dObj.strengthGrade === 'closed_instance_seed' ? 'mechanized_seed'
        : dObj.gateStamp === 'verify_executable' || dObj.gateStamp === 'verify_soundness' ? 'mechanized_universal'
        : 'external_mounted';
      const ng = createSvgEl('g', { class: `svg-node ${truthCls} ${role}` });
      ng.appendChild(createSvgEl('rect', { x: box.x, y: box.y, width: box.w, height: box.h, class: 'svg-node-card' }));
      const clipId = `clip-cone-${role}-${dObj.fullName.replace(/[^a-zA-Z0-9]/g, '_')}`;
      const cp = createSvgEl('clipPath', { id: clipId });
      cp.appendChild(createSvgEl('rect', { x: box.x + 4, y: box.y + 2, width: box.w - 8, height: box.h - 4 }));
      defs.appendChild(cp);
      const inner = createSvgEl('g', { 'clip-path': `url(#${clipId})` });

      const gm = GRADE_META[dObj.strengthGrade] || GRADE_META.type_or_def;
      const kb = createSvgEl('text', { x: box.x + 9, y: box.y + 15, class: 'svg-node-kbadge' });
      kb.textContent = `${gm.icon} ${dObj.kind} · ${(dObj.axioms || []).length} ax`;
      inner.appendChild(kb);

      const tt = createSvgEl('text', { x: box.x + 9, y: box.y + 33, class: 'svg-node-title' });
      tt.textContent = dObj.shortName || dObj.fullName.split('.').pop();
      inner.appendChild(tt);

      if (box.h >= 56) {
        const s1 = createSvgEl('text', { x: box.x + 9, y: box.y + 49, class: 'svg-node-sub' });
        s1.textContent = dObj.module || '';
        inner.appendChild(s1);
      }
      if (box.h >= 84) {
        const s2 = createSvgEl('text', { x: box.x + 9, y: box.y + 68, class: 'svg-node-sub2' });
        s2.textContent = `${dObj.file || ''}:L${dObj.lineStart || 0}–L${dObj.lineEnd || 0}`;
        inner.appendChild(s2);
        const s3 = createSvgEl('text', { x: box.x + 9, y: box.y + 88, class: 'svg-node-sub2' });
        s3.textContent = `Gate: ${dObj.gateStamp || 'none'} · ${gm.label}`;
        inner.appendChild(s3);
      }
      ng.appendChild(inner);
      ng.addEventListener('click', (ev) => {
        ev.stopPropagation();
        if (role !== 'selected') openConeView(dObj.fullName, true);
      });
      rootG.appendChild(ng);
    };

    const rowStep = (n) => Math.min(54, Math.max(46, Math.floor((vh - 104) / Math.max(1, n))));

    // Draw upstream nodes + edges
    const upStep = rowStep(upList.length);
    const upStart = Math.max(58, Math.round((vh - upList.length * upStep) / 2));
    upList.forEach((cn, i) => {
      const box = { x: 42, y: upStart + i * upStep, w: 324, h: 42 };
      const x1 = box.x + box.w, y1 = box.y + box.h / 2;
      const x2 = centerBox.x, y2 = centerBox.y + centerBox.h / 2;
      const mx = (x1 + x2) / 2;
      rootG.appendChild(createSvgEl('path', {
        d: `M ${x1} ${y1} C ${mx} ${y1} ${mx} ${y2} ${x2} ${y2}`,
        class: 'svg-edge-path',
        style: 'stroke:#38bdf8;stroke-width:1.8px;',
        'marker-end': 'url(#arr-up)'
      }));
      drawDeclNode(declsMap[cn], box, 'upstream');
    });

    // Draw downstream nodes + edges
    const dnStep = rowStep(downList.length);
    const dnStart = Math.max(58, Math.round((vh - downList.length * dnStep) / 2));
    downList.forEach((cn, i) => {
      const box = { x: 914, y: dnStart + i * dnStep, w: 324, h: 42 };
      const x1 = centerBox.x + centerBox.w, y1 = centerBox.y + centerBox.h / 2;
      const x2 = box.x, y2 = box.y + box.h / 2;
      const mx = (x1 + x2) / 2;
      rootG.appendChild(createSvgEl('path', {
        d: `M ${x1} ${y1} C ${mx} ${y1} ${mx} ${y2} ${x2} ${y2}`,
        class: 'svg-edge-path',
        style: 'stroke:#34d399;stroke-width:1.8px;',
        'marker-end': 'url(#arr-down)'
      }));
      drawDeclNode(declsMap[cn], box, 'downstream');
    });

    // Center focused node
    drawDeclNode(decl, centerBox, 'selected');
    svg.appendChild(rootG);

    document.getElementById('hud-mode-note').textContent = '· Click any upstream/downstream Lean declaration to re-center live dependency cone';
  }

  function applyTransformToGroup(g) {
    if (!g) g = document.getElementById('svg-pan-zoom');
    if (!g) return;
    g.setAttribute('transform', `translate(${state.panX}, ${state.panY}) scale(${state.zoom})`);
    document.getElementById('zoom-label').textContent = `${Math.round(state.zoom * 100)}%`;
  }

  // ---- Bottom Contextual Reference Ledger ----
  function renderDrawer() {
    const thead = document.getElementById('drawer-thead');
    const tbody = document.getElementById('drawer-tbody');
    if (state.viewMode === 'cone') {
      const decl = state.coneDeclName ? declsMap[state.coneDeclName] : null;
      document.getElementById('drawer-title').textContent = decl
        ? `Transitive Constant Footprint for ${decl.shortName || decl.fullName}`
        : 'Live Compiler Dependency Ledger';
      thead.innerHTML = '<tr><th>Direction</th><th>Constant</th><th>Module</th><th>Kind</th><th>Strength / Gate</th></tr>';
      tbody.innerHTML = '';
      if (!decl) return;
      const rows = [
        ...(decl.usedConsts || []).filter(c => declsMap[c]).map(c => ({ dir: '← Upstream', d: declsMap[c] })),
        ...(usedByIndex.get(decl.fullName) || []).filter(c => declsMap[c]).map(c => ({ dir: '→ Downstream', d: declsMap[c] }))
      ];
      for (const r of rows) {
        const tr = document.createElement('tr');
        tr.innerHTML = `<td>${escHtml(r.dir)}</td><td>${escHtml(r.d.fullName)}</td><td>${escHtml(r.d.module)}</td><td>${escHtml(r.d.kind)}</td><td>${escHtml(r.d.strengthGrade || r.d.gateStamp || '—')}</td>`;
        tr.addEventListener('click', () => openConeView(r.d.fullName, true));
        tbody.appendChild(tr);
      }
      return;
    }

    const s = sheetsById.get(state.sheetId) || initialSheet;
    document.getElementById('drawer-title').textContent = s.drawerTitle || `${s.shortTitle || s.title} — Reference Ledger`;
    const cols = s.drawerCols || ['Node', 'Truth Status', 'Summary', 'Lean Refs'];
    thead.innerHTML = '<tr>' + cols.map(c => `<th>${escHtml(c)}</th>`).join('') + '</tr>';
    tbody.innerHTML = '';

    const rows = s.drawerRows || (s.nodes || []).map(n => ({
      focusId: n.id,
      cells: [
        n.title,
        (TRUTH_META[n._truth] || TRUTH_META.stage_a).badge,
        n.sub1 || '',
        String(resolveNodeDecls(n).length)
      ]
    }));

    for (const row of rows) {
      const tr = document.createElement('tr');
      if (row.focusId === state.selectedNodeId) tr.className = 'active-row';
      tr.innerHTML = (row.cells || []).map(c => `<td>${escHtml(c)}</td>`).join('');
      tr.addEventListener('click', () => {
        state.highlightDecl = null;
        if (row.focusId) selectNode(row.focusId, true);
      });
      tbody.appendChild(tr);
    }
  }

  // ---- Right rustdoc Inspector (ClaimReceipt + Untruncated Lean + Ancestor Callbacks) ----
  function renderLeanDeclBlock(d) {
    const fn = d.fullName || d.name || '';
    const gm = GRADE_META[d.strengthGrade] || null;
    const gateHtml = d.gateStamp === 'verify_executable'
      ? `<span class="vc-stamp exec">✓ #verify_executable</span>`
      : d.gateStamp === 'verify_soundness'
      ? `<span class="vc-stamp sound">✓ #verify_soundness</span>`
      : d.constructive
      ? `<span class="vc-stamp exec">✓ #verify_executable</span>`
      : `<span class="vc-stamp def">${escHtml(d.kind || 'def')}</span>`;

    const gradeHtml = (d.kind === 'theorem' && gm)
      ? `<span class="vc-stamp ${gm.cls}" title="Theorem Strength Grade">${gm.icon} ${escHtml(gm.label)}</span>`
      : '';

    const axioms = d.axioms || [];
    const axiomChips = axioms.length === 0
      ? `<span class="axiom-chip clean">0 axioms (purely constructive)</span>`
      : axioms.map(ax => `<span class="axiom-chip ${ax.includes('Classical') ? 'classical' : ''}">${escHtml(ax)}</span>`).join('');

    const coneBtnHtml = declsMap[fn]
      ? `<button class="cone-mini-btn" data-cone-decl="${escHtml(fn)}" title="Explore live usedConsts / downstream cone">☍ Cone (${(d.usedConsts || []).length}↑ / ${(usedByIndex.get(fn) || []).length}↓)</button>`
      : '';

    const locTxt = d.file
      ? `${d.file}:L${d.lineStart || 0}${d.lineEnd ? '–L' + d.lineEnd : ''}`
      : (d.module || fn);
    const lineRange = d.lineStart ? `${d.lineStart}-${d.lineEnd || d.lineStart}` : '';
    const locElHtml = (IS_HTTP && d.file)
      ? `<a class="lean-loc lean-loc-link" target="_blank" rel="noopener" href="${sourceHref('dwwn', d.file, lineRange)}" title="Open syntax-highlighted source in LAN viewer">${escHtml(locTxt)} ↗</a>`
      : d.file
      ? `<span style="display:inline-flex;align-items:center;gap:4px;"><span class="lean-loc">${escHtml(locTxt)}</span><button class="copy-rel-btn" data-copy-path="${escHtml(d.file)}" title="Copy relative path">Copy</button></span>`
      : `<span class="lean-loc">${escHtml(locTxt)}</span>`;

    return `
      <div class="lean-decl-block">
        <div class="lean-decl-top">
          ${locElHtml}
          <span class="lean-stamps">${gateHtml}${gradeHtml}${coneBtnHtml}</span>
        </div>
        <pre class="lean-sig">${highlightLean(d.signature || fn)}</pre>
        <div class="axiom-bar">
          <span>Axioms:</span>
          <span style="display:flex;flex-wrap:wrap;gap:4px;">${axiomChips}</span>
        </div>
        ${renderDeclTelemetryStrip(d, fn)}
      </div>`;
  }

  function renderDeclTelemetryStrip(d, fn) {
    const la = telemetry.leanAudit || {};
    const dt = (la.byDecl && fn) ? la.byDecl[fn] : null;
    const pills = [];
    const detailsBlocks = [];

    if (dt) {
      // 1. Kernel heartbeats + --bisect-hotspots unfoldedDefs
      if (dt.kernelHeartbeats != null) {
        const hb = Number(dt.kernelHeartbeats);
        const hbTxt = hb >= 1000 ? `${(hb / 1000).toFixed(hb >= 10000 ? 0 : 1)}K` : String(hb);
        const hotCls = hb >= 25000 ? 'hb-hot' : 'hb';
        pills.push(`<span class="tel-pill ${hotCls}" title="Lean kernel replay raw heartbeats${dt.kernelNanos ? ' (' + Math.round(dt.kernelNanos / 1000) + ' µs)' : ''}">♥ ${escHtml(hbTxt)} heartbeats</span>`);
      }

      // 2. Algorithmic O(N^k) cost paths OR 0-Box FIP ✓
      const algos = dt.algoCostPaths || [];
      if (algos.length > 0) {
        const maxDeg = Math.max(...algos.map(a => Number(a.degree || 1)));
        const firstPath = (algos[0].path || []).join(' → ');
        pills.push(`<span class="tel-pill algo" title="${escHtml(firstPath)}">O(N^${maxDeg})${algos[0].feedback ? ' (feedback)' : ''}</span>`);
      }
      if (dt.zeroBoxFip === true) {
        pills.push(`<span class="tel-pill fip" title="Zero ir.heapBox / ir.sharing / ir.closurePap / retained findings in lean-audit --compiled">0-Box FIP ✓</span>`);
      }

      // 3. IR findings (ir.sharing, ir.heapBox, ir.closurePap, ...)
      for (const irf of (dt.irFindings || []).slice(0, 3)) {
        pills.push(`<span class="tel-pill ir-warn" title="${escHtml(irf.detail || '')}">⚠ ${escHtml(irf.rule)}</span>`);
      }

      // 4. Spec findings (spec.wallpaper, spec.closed_seed, ...)
      for (const sf of (dt.specFindings || [])) {
        if (sf.rule === 'mutate.survivor') continue;
        const cls = (sf.rule === 'spec.wallpaper' || sf.severity === 'P0') ? 'wallpaper' : 'ir-warn';
        pills.push(`<span class="tel-pill ${cls}" title="${escHtml(sf.detail || '')}">⚑ ${escHtml(sf.rule)}</span>`);
      }

      // 5. Mutation stats (highlight survivors in crimson; show suite kill rate when audited)
      const mutGlobal = la.mutation || {};
      const mutDecl = dt.mutationStats || {};
      if (mutDecl.hasSurvivor || (mutDecl.survivors && mutDecl.survivors.length > 0)) {
        const svs = mutDecl.survivors || [];
        const svSummary = svs.map(sv => `${sv.mutantKind}@${sv.siteIndex}`).join(', ') || 'survivor';
        pills.push(`<span class="tel-pill mut-warn" title="In-RAM kernel mutant survived: ${escHtml(svSummary)}">⚔ Mutant Survivor: ${escHtml(svSummary)}</span>`);
      } else if (mutGlobal.present && (d.kind === 'theorem' || d.kind === 'def')) {
        pills.push(`<span class="tel-pill mut-ok" title="Suite-wide in-RAM kernel mutation testing (0 survivors on this declaration)">⚔ Mutants: ${mutGlobal.killed}/${mutGlobal.total} (${mutGlobal.killRatePct}%)</span>`);
      }

      // Expandable unfoldedDefs from --bisect-hotspots
      const unfolded = dt.unfoldedDefs || [];
      const culprits = dt.culprits || [];
      if (unfolded.length > 0 || culprits.length > 0) {
        const items = culprits.length > 0
          ? culprits.map(c => {
              const lbl = `${c.decl.split('.').pop()} (dag=${c.bodySize}, d=${c.callDepth})`;
              return declsMap[c.decl]
                ? `<button class="cone-mini-btn" data-cone-decl="${escHtml(c.decl)}" title="${escHtml(c.decl)}">${escHtml(lbl)}</button>`
                : `<span class="sym-chip" title="${escHtml(c.decl)}">${escHtml(lbl)}</span>`;
            }).join('')
          : unfolded.map(u => declsMap[u]
              ? `<button class="cone-mini-btn" data-cone-decl="${escHtml(u)}" title="${escHtml(u)}">${escHtml(u.split('.').pop())}</button>`
              : `<span class="sym-chip" title="${escHtml(u)}">${escHtml(u.split('.').pop())}</span>`
            ).join('');
        detailsBlocks.push(`
          <details class="tel-unfold-det">
            <summary>Unfolded in kernel (${culprits.length || unfolded.length} defs)</summary>
            <div class="tel-unfold-list">${items}</div>
          </details>`);
      }
    }

    if (pills.length === 0 && detailsBlocks.length === 0) return '';
    return `<div class="decl-tel-bar"><div class="tel-pill-row">${pills.join('')}</div>${detailsBlocks.join('')}</div>`;
  }

  function renderAncestorCallbacksCard(nodeId) {
    const clsList = clustersByNodeId.get(nodeId) || [];
    if (clsList.length === 0) return '';
    const totalLoc = clsList.reduce((a, c) => a + (c.loc || 0), 0);
    const portLoc = clsList.reduce((a, c) => a + (c.portLocEstimate || 0), 0);

    const grouped = new Map();
    for (const d of DISP_ORDER) grouped.set(d, []);
    for (const cl of clsList) {
      const k = grouped.has(cl.disposition) ? cl.disposition : 'CARTOGRAPHED_TARGET';
      grouped.get(k).push(cl);
    }

    let bodyHtml = '';
    for (const disp of DISP_ORDER) {
      const items = grouped.get(disp);
      if (!items || items.length === 0) continue;
      bodyHtml += `<div class="anc-group-hdr"><span class="disp-pill ${disp}">${disp}</span><span>(${items.length})</span></div>`;
      for (const cl of items) {
        const uri = `ancestor://${cl.repo}/${cl.relPath}`;
        const repoObj = (ancestors.reposScanned || []).find(r => r.alias === cl.repo);
        const relBase = repoObj?.relDir || `../${cl.repo}`;
        const copyPath = `${relBase.replace(/\/$/, '')}/${String(cl.relPath || '').replace(/^\//, '')}`;
        const uriHtml = IS_HTTP
          ? `<a class="anc-uri anc-uri-link" target="_blank" rel="noopener" href="${sourceHref(cl.repo, cl.relPath, cl.lineRange || '')}" title="Open ancestor source in LAN viewer">${escHtml(uri)} ↗</a>`
          : `<span class="anc-uri">${escHtml(uri)}</span>`;
        const symsHtml = (cl.sampleSymbols || []).map(sym => `<span class="sym-chip">${escHtml(sym)}</span>`).join('');
        const preserveList = (cl.mustPreserve || []).map(p => `<li>${escHtml(p)}</li>`).join('');

        bodyHtml += `
          <div class="anc-cluster-card">
            <div class="anc-top">
              ${uriHtml}
              <button class="copy-rel-btn" data-copy-path="${escHtml(copyPath)}" title="Copy relative path ${escHtml(copyPath)}">Copy ${escHtml(copyPath.length > 26 ? '../…/' + cl.relPath.split('/').pop() : copyPath)}</button>
            </div>
            <div class="anc-metrics">${cl.fileCount || 0} files · ${fmtNum(cl.loc || 0)} LoC → ~${fmtNum(cl.portLocEstimate || 0)} port est.</div>
            ${symsHtml ? `<div class="anc-syms">${symsHtml}</div>` : ''}
            ${cl.whatDies ? `<div class="anc-dies"><strong>What dies:</strong> ${escHtml(cl.whatDies)}</div>` : ''}
            ${preserveList ? `<div class="anc-preserve"><strong>MustPreserve Edge-Case Checklist:</strong><ul>${preserveList}</ul></div>` : ''}
          </div>`;
      }
    }

    return `
      <details class="insp-card anc-details" open>
        <summary class="insp-card-hdr">
          <span>Ancestor Unification &amp; Subsumption Callbacks</span>
          <span class="mono">${clsList.length} clusters · ${fmtNum(totalLoc)} → ${fmtNum(portLoc)} LoC ▾</span>
        </summary>
        <div class="insp-card-body">${bodyHtml}</div>
      </details>`;
  }

  function renderInspector() {
    const insp = document.getElementById('inspector');

    if (state.viewMode === 'cone') {
      const decl = state.coneDeclName ? declsMap[state.coneDeclName] : null;
      if (!decl) {
        insp.innerHTML = `<div style="color:var(--text-muted);padding:12px;">Select a Lean declaration from the sidebar to inspect its full signature and dependency cone.</div>`;
        return;
      }
      const owning = declToNode.get(decl.fullName) || declToNode.get(decl.shortName);
      const jumpBtn = owning
        ? `<button class="portal-jump-btn" id="insp-cone-jump-node">⤢ Jump to Concept Node</button>`
        : '';
      const upLocal = (decl.usedConsts || []).filter(c => declsMap[c]);
      const downLocal = (usedByIndex.get(decl.fullName) || []).filter(c => declsMap[c]);
      insp.innerHTML = `
        <div class="insp-head">
          <div class="insp-badges">
            <span class="kind-pill ${escHtml(decl.kind || 'def')}" style="font-size:10.5px;padding:2px 6px;">${escHtml(KIND_FULL[decl.kind] || decl.kind)}</span>
            ${jumpBtn}
          </div>
          <h2 class="insp-title mono" style="font-size:14.2px;word-break:break-all;">${escHtml(decl.fullName)}</h2>
          <div class="insp-sub">${escHtml(decl.module)} · ${escHtml(decl.file || '')}:L${decl.lineStart || 0}–L${decl.lineEnd || 0}</div>
        </div>
        ${decl.doc ? `<section class="insp-card"><div class="insp-card-hdr"><span>Docstring</span></div><div class="insp-card-body">${escHtml(decl.doc)}</div></section>` : ''}
        <section class="insp-card">
          <div class="insp-card-hdr"><span>Full Lean Environment Signature</span><span class="mono">0 truncation</span></div>
          <div class="insp-card-body">${renderLeanDeclBlock(decl)}</div>
        </section>
        <section class="insp-card">
          <div class="insp-card-hdr"><span>Live Dependency Cone (${upLocal.length}↑ · ${downLocal.length}↓)</span></div>
          <div class="insp-card-body">
            <div class="neighbor-group">
              <div class="neighbor-lbl">Upstream usedConsts (${upLocal.length} project)</div>
              <div class="chip-wrap">${upLocal.map(c => `<button class="nav-chip up" data-cone-decl="${escHtml(c)}">← ${escHtml(declsMap[c].shortName || c)}</button>`).join('') || '<span style="color:var(--text-dim);font-size:11px;">None in project root</span>'}</div>
            </div>
            <div class="neighbor-group">
              <div class="neighbor-lbl">Downstream Reverse Impact (${downLocal.length})</div>
              <div class="chip-wrap">${downLocal.map(c => `<button class="nav-chip down" data-cone-decl="${escHtml(c)}">${escHtml(declsMap[c].shortName || c)} →</button>`).join('') || '<span style="color:var(--text-dim);font-size:11px;">Leaf theorem / top-level root</span>'}</div>
            </div>
          </div>
        </section>`;
      const jBtn = document.getElementById('insp-cone-jump-node');
      if (jBtn && owning) jBtn.addEventListener('click', () => navigateToSheet(owning.sheetId, owning.nodeId, true));
      for (const b of insp.querySelectorAll('[data-cone-decl]')) {
        b.addEventListener('click', () => openConeView(b.getAttribute('data-cone-decl'), true));
      }
      for (const b of insp.querySelectorAll('[data-copy-path]')) {
        b.addEventListener('click', () => copyText(b.getAttribute('data-copy-path'), b));
      }
      return;
    }

    const s = sheetsById.get(state.sheetId) || initialSheet;
    const entry = nodeIndex.get(state.selectedNodeId) || { sheet: s, node: s.nodes?.[0] };
    const n = entry?.node;
    if (!n) {
      insp.innerHTML = `<div style="color:var(--text-muted);padding:12px;">No node selected on this sheet.</div>`;
      return;
    }

    const tMeta = TRUTH_META[n._truth] || TRUTH_META.stage_a;
    const cr = n.claimReceipt || null;
    const seedSuffix = (n._truth === 'mechanized_seed' && cr && cr.totalCheckpoints > 0)
      ? ` (${cr.provedCheckpoints}/${cr.totalCheckpoints})`
      : '';
    const mountTag = (n._truth === 'external_unmounted' || n._truth === 'external_mounted') && n.mountPkg
      ? `<span class="stat-chip mono" style="font-size:10px;">pkg: ${escHtml(n.mountPkg)} (${n.mounted ? 'mounted' : 'not in lakefile'})</span>`
      : '';
    const portalBtn = (n._portal && n._portal.sheetId)
      ? `<button class="portal-jump-btn" id="insp-portal-btn">⤢ Dive into ${escHtml(n._portal.label || n._portal.sheetId)}</button>`
      : '';

    let calloutHtml = '';
    if (n.statusDowngradeReason) {
      calloutHtml += `
        <div class="callout downgrade">
          <div class="callout-title">↓ Validator Auto-Downgrade (${escHtml(n.rawStatus || '?')} → ${escHtml(n._truth)})</div>
          <div>${escHtml(n.statusDowngradeReason)}</div>
        </div>`;
    }
    if (n.decisionNeeded) {
      calloutHtml += `
        <div class="callout probe">
          <div class="callout-title">▲ Architectural Alignment / Stage-A Gate</div>
          <div>${escHtml(n.decisionNeeded)}</div>
        </div>`;
    }
    if (n.rejectionReason) {
      calloutHtml += `
        <div class="callout rejected">
          <div class="callout-title">✕ Primary-Source Cold-Water Refutation</div>
          <div>${escHtml(n.rejectionReason)}</div>
        </div>`;
    }

    // RealizesTheory k/N Checkpoint Checklist + ArtifactBudget Receipt
    let receiptHtml = '';
    const ckpts = cr?.checkpoints || n.checkpoints || [];
    if (ckpts.length > 0) {
      const proved = cr?.provedCheckpoints ?? ckpts.filter(c => c.done === true || c.status === 'proved').length;
      const total = cr?.totalCheckpoints ?? ckpts.length;
      const pct = total > 0 ? Math.round((proved / total) * 100) : 0;
      const rowsHtml = ckpts.map(c => {
        const st = c.status || (c.done ? 'proved' : 'queued');
        const sym = st === 'proved' ? '●' : st === 'seed' ? '◐' : st === 'missing' ? '✕' : '◌';
        const gm = GRADE_META[c.strengthGrade];
        const declHtml = c.decl
          ? `<div><button class="ckpt-decl-btn" data-cone-decl="${escHtml(c.decl)}">${escHtml(c.decl)}</button></div>`
          : '';
        return `
          <div class="ckpt-row">
            <div class="ckpt-left">
              <span class="ckpt-sym ${st}">${sym}</span>
              <div>
                <div>${escHtml(c.label || c.id)}</div>
                ${declHtml}
              </div>
            </div>
            ${gm ? `<span class="vc-stamp ${gm.cls}" title="${escHtml(gm.label)}">${gm.icon}</span>` : ''}
          </div>`;
      }).join('');
      receiptHtml += `
        <section class="insp-card">
          <div class="insp-card-hdr">
            <span>RealizesTheory Checkpoint Receipt</span>
            <span class="mono">${proved}/${total} mechanized (${pct}%)</span>
          </div>
          <div class="insp-card-body">
            <div class="ckpt-progress"><div class="ckpt-progress-bar" style="width:${pct}%"></div></div>
            <div class="ckpt-list">${rowsHtml}</div>
          </div>
        </section>`;
    }

    const budget = artifactReceipt(n);
    if (budget) {
      const bCells = budget.rows.map(([k, v]) => `
        <div class="cost-cell"><div class="cost-k">${escHtml(k)}</div><div class="cost-v">${escHtml(v)}</div></div>`).join('');
      receiptHtml += `
        <section class="insp-card">
          <div class="insp-card-hdr">
            <span>▣ Artifact budget</span>
            <span class="mono">${escHtml(budget.status)}</span>
          </div>
          <div class="insp-card-body">
            <div style="margin-bottom:6px;font-weight:600;color:var(--text-main);">${escHtml(budget.title)}</div>
            ${bCells ? `<div class="cost-grid" style="grid-template-columns:1fr;margin-bottom:6px;">${bCells}</div>` : ''}
            ${budget.note ? `<div style="font-size:11.2px;color:var(--text-muted);">${escHtml(budget.note)}</div>` : ''}
          </div>
        </section>`;
    }

    // Formal Judgment / Commuting Law
    const rule = n.rule || { name: n.id, premises: n.sub1 ? [n.sub1] : [], conclusion: n.sub2 || n.title };
    const premisesHtml = (rule.premises || []).map(p => `<div>${escHtml(p)}</div>`).join('');

    // Full untruncated Lean Environment Declarations
    const declsToRender = resolveNodeDecls(n);
    if (state.highlightDecl && !declsToRender.some(d => (d.fullName || d.name) === (state.highlightDecl.fullName || state.highlightDecl.name))) {
      declsToRender.unshift(state.highlightDecl);
    }
    const leanBlocksHtml = declsToRender.map(renderLeanDeclBlock).join('');

    // Deterministic Cost & Envelope Grid
    const costsHtml = (n.costs || []).map(([k, v]) => `
      <div class="cost-cell"><div class="cost-k">${escHtml(k)}</div><div class="cost-v">${escHtml(v)}</div></div>`).join('');

    // Obligation Cone Neighborhood + Cross-Sheet Port Rail Connections
    const incoming = (s.edges || []).filter(e => e.to === n.id && !e.isPortWire);
    const outgoing = (s.edges || []).filter(e => e.from === n.id && !e.isPortWire);
    const rails = getSheetPortRails(s);
    const linkedLeftPorts = rails.left.filter(p => (p.localNodeIds || p.connectedNodeIds || []).includes(n.id));
    const linkedRightPorts = rails.right.filter(p => (p.localNodeIds || p.connectedNodeIds || []).includes(n.id));

    let neighborsHtml = '';
    if (incoming.length > 0) {
      neighborsHtml += `<div class="neighbor-group"><div class="neighbor-lbl">Upstream Premises (${incoming.length})</div><div class="chip-wrap">` +
        incoming.map(e => {
          const sn = nodeIndex.get(e.from)?.node;
          return `<button class="nav-chip up" data-jump-node="${escHtml(e.from)}">← ${escHtml(e.label || '')} · ${escHtml(sn ? sn.title : e.from)}</button>`;
        }).join('') + `</div></div>`;
    }
    if (outgoing.length > 0) {
      neighborsHtml += `<div class="neighbor-group"><div class="neighbor-lbl">Downstream Consumers (${outgoing.length})</div><div class="chip-wrap">` +
        outgoing.map(e => {
          const dn = nodeIndex.get(e.to)?.node;
          return `<button class="nav-chip down" data-jump-node="${escHtml(e.to)}">${escHtml(e.label || '')} → ${escHtml(dn ? dn.title : e.to)}</button>`;
        }).join('') + `</div></div>`;
    }
    const sqNodes = n.squareNodes || n.witnessCorners || [];
    if (sqNodes.length > 0) {
      neighborsHtml += `<div class="neighbor-group"><div class="neighbor-lbl">∎ Commuting Square Vertices (${sqNodes.length})</div><div class="chip-wrap">` +
        sqNodes.map((snId, idx) => {
          const sn = nodeIndex.get(snId)?.node;
          return `<button class="nav-chip ${idx < 2 ? 'up' : 'down'}" data-jump-node="${escHtml(snId)}">∎ ${escHtml(sn ? sn.title : snId)}</button>`;
        }).join('') + `</div></div>`;
    }
    if (linkedLeftPorts.length + linkedRightPorts.length > 0) {
      neighborsHtml += `<div class="neighbor-group"><div class="neighbor-lbl">Cross-Sheet Boundary Wires</div><div class="chip-wrap">` +
        [...linkedLeftPorts, ...linkedRightPorts].map(p =>
          `<button class="nav-chip rail" data-jump-sheet="${escHtml(p.targetSheetId || '')}" data-jump-target="${escHtml(p.targetNodeId || '')}">↦ ${escHtml(p.label)} (${escHtml(p.targetSheetId || 'parent')})</button>`
        ).join('') + `</div></div>`;
    }
    if (!neighborsHtml) {
      neighborsHtml = `<div style="color:var(--text-dim);font-size:11.2px;">Quarantined or standalone architectural element.</div>`;
    }

    const selectionEntries = getActiveSelectionNodes();
    const multiBadgeHtml = selectionEntries.length > 1
      ? `<span class="stat-chip ok mono" style="font-size:10px;">${selectionEntries.length} boxes selected (Shift+Click)</span>`
      : '';

    insp.innerHTML = `
      ${renderAffordanceBar(selectionEntries)}

      <div class="insp-head">
        <div class="insp-badges">
          <span class="honesty-badge ${n._truth}">${escHtml(tMeta.badge + seedSuffix)}</span>
          <span class="kind-pill ${escHtml(n.kind || 'def')}" style="font-size:10.3px;padding:2px 6px;">${escHtml(KIND_FULL[n.kind] || n.kind || 'concept')}</span>
          ${mountTag}
          ${multiBadgeHtml}
          ${portalBtn}
        </div>
        <h2 class="insp-title">${escHtml(n.title)}</h2>
        <div class="insp-sub">${escHtml([n.sub1, n.sub2].filter(Boolean).join(' · '))}</div>
      </div>

      ${calloutHtml}
      ${receiptHtml}

      ${renderCutDpCard(n)}

      <section class="insp-card">
        <div class="insp-card-hdr">
          <span>Formal Judgment / Commuting Law</span>
          <span class="mono">${escHtml(rule.name || n.id)}</span>
        </div>
        <div class="insp-card-body">
          <div class="infer-rule">
            <div class="infer-premises">${premisesHtml}</div>
            <div class="infer-bar-row">
              <div class="infer-bar"></div>
              <span class="infer-name">[${escHtml(rule.name || n.id)}]</span>
            </div>
            <div class="infer-concl">${escHtml(rule.conclusion || '')}</div>
          </div>
        </div>
      </section>

      <section class="insp-card">
        <div class="insp-card-hdr">
          <span>Live Lean Environment Declarations</span>
          <span class="mono">${declsToRender.length} decl(s) · 0 truncation</span>
        </div>
        <div class="insp-card-body">
          ${leanBlocksHtml || '<div style="color:var(--text-muted);font-size:11.5px;">No local Lean declaration pinned (external target, design budget, or Stage-A blueprint).</div>'}
        </div>
      </section>

      ${renderAncestorCallbacksCard(n.id)}

      ${n.obligation ? `
      <section class="insp-card">
        <div class="insp-card-hdr"><span>Equivalence &amp; Soundness Obligation</span></div>
        <div class="insp-card-body">${escHtml(n.obligation)}</div>
      </section>` : ''}

      ${costsHtml ? `
      <section class="insp-card">
        <div class="insp-card-hdr"><span>Deterministic Cost &amp; Concrete Envelope</span></div>
        <div class="insp-card-body"><div class="cost-grid">${costsHtml}</div></div>
      </section>` : ''}

      <section class="insp-card">
        <div class="insp-card-hdr"><span>Obligation Cone &amp; Boundary Wires</span></div>
        <div class="insp-card-body">${neighborsHtml}</div>
      </section>
    `;

    // Bind GatedAffordance bar & Cut-DP explorer interactions
    const lawBtn = document.getElementById('aff-btn-law');
    if (lawBtn) lawBtn.addEventListener('click', () => {
      state.affExpanded = state.affExpanded === 'law' ? null : 'law';
      renderInspector();
    });
    const ruleBtn = document.getElementById('aff-btn-rule');
    if (ruleBtn) ruleBtn.addEventListener('click', () => {
      state.affExpanded = state.affExpanded === 'rule' ? null : 'rule';
      renderInspector();
    });
    const wantBtn = document.getElementById('aff-btn-want');
    if (wantBtn) wantBtn.addEventListener('click', () => {
      openAffordanceModal(true);
    });
    const cutPresetSel = document.getElementById('cutdp-preset-sel');
    if (cutPresetSel) cutPresetSel.addEventListener('change', (ev) => {
      state.cutDpPreset = ev.target.value;
      renderInspector();
    });
    const cutSlider = document.getElementById('cutdp-slider');
    if (cutSlider) cutSlider.addEventListener('input', (ev) => {
      state.cutDpLevel = Number(ev.target.value);
      renderInspector();
    });
    for (const sb of insp.querySelectorAll('[data-cutdp-stop]')) {
      sb.addEventListener('click', () => {
        state.cutDpLevel = Number(sb.getAttribute('data-cutdp-stop'));
        renderInspector();
      });
    }

    // Bind inspector interactions
    const pBtn = document.getElementById('insp-portal-btn');
    if (pBtn && n._portal?.sheetId) {
      pBtn.addEventListener('click', () => {
        state.highlightDecl = null;
        navigateToSheet(n._portal.sheetId, n._portal.nodeId || null, true);
      });
    }
    for (const chip of insp.querySelectorAll('[data-jump-node]')) {
      chip.addEventListener('click', () => {
        state.highlightDecl = null;
        selectNode(chip.getAttribute('data-jump-node'), true);
      });
    }
    for (const chip of insp.querySelectorAll('[data-jump-sheet]')) {
      chip.addEventListener('click', () => {
        const sid = chip.getAttribute('data-jump-sheet');
        const nid = chip.getAttribute('data-jump-target') || null;
        if (sid && sheetsById.has(sid)) navigateToSheet(sid, nid, true);
      });
    }
    for (const b of insp.querySelectorAll('[data-cone-decl]')) {
      b.addEventListener('click', () => {
        const dn = b.getAttribute('data-cone-decl');
        if (declsMap[dn]) openConeView(dn, true);
      });
    }
    for (const b of insp.querySelectorAll('[data-copy-path]')) {
      b.addEventListener('click', () => copyText(b.getAttribute('data-copy-path'), b));
    }
  }

  // ---- Breadcrumb Scale Trail ----
  function renderBreadcrumbs() {
    const bc = document.getElementById('breadcrumbs');
    if (state.viewMode === 'cone') {
      bc.innerHTML = `
        <span class="crumb-link" id="bc-root">L0 Atlas</span>
        <span>▸</span>
        <span class="crumb-cur">☍ Live Cone: ${escHtml(state.coneDeclName || 'Declarations')}</span>
      `;
      document.getElementById('bc-root').addEventListener('click', () => navigateToSheet(initialSheet.id, null, true));
      return;
    }

    const s = sheetsById.get(state.sheetId) || initialSheet;
    const chain = [];
    let cur = s;
    const guard = new Set();
    while (cur && !guard.has(cur.id)) {
      guard.add(cur.id);
      chain.unshift(cur);
      cur = cur.parentSheetId ? sheetsById.get(cur.parentSheetId) : null;
    }
    if (chain[0] && chain[0]._level !== 'L0' && initialSheet._level === 'L0' && chain[0].id !== initialSheet.id) {
      chain.unshift(initialSheet);
    }

    const n = nodeIndex.get(state.selectedNodeId)?.node;
    const parts = chain.map((sh) => `<span class="crumb-link" data-bc-sheet="${escHtml(sh.id)}">${escHtml(sh._level)} ${escHtml(sh.shortTitle || sh.title)}</span>`);
    if (n) parts.push(`<span class="crumb-cur">${escHtml(n.title)}</span>`);
    bc.innerHTML = parts.join(' <span>▸</span> ');

    for (const el of bc.querySelectorAll('[data-bc-sheet]')) {
      el.addEventListener('click', () => {
        const sid = el.getAttribute('data-bc-sheet');
        if (sid === state.sheetId) {
          state.coneActive = false;
          resetZoom();
          renderCanvas();
        } else {
          navigateToSheet(sid, null, true);
        }
      });
    }
  }

  // ---- Ancestor Accounting & Dark-Matter Radar Modal (A) ----
  function renderAncestorsModal() {
    const body = document.getElementById('ancestors-modal-body');
    const repos = ancestors.reposScanned || [];
    const clusters = ancestors.clusters || [];
    const totalDark = repos.reduce((a, r) => a + (r.darkMatter || 0), 0);
    const totalLoc = clusters.reduce((a, c) => a + (c.loc || 0), 0);
    const portLoc = clusters.reduce((a, c) => a + (c.portLocEstimate || 0), 0);
    const ratio = portLoc > 0 ? (totalLoc / portLoc).toFixed(1) + '×' : '—';

    const repoRows = repos.map(r => `
      <tr data-filter-repo="${escHtml(r.alias)}">
        <td>${escHtml(r.alias)}</td>
        <td class="mono">${escHtml(r.relDir || '../' + r.alias)}</td>
        <td>${r.present ? '● Live' : '◌ Manifest'}</td>
        <td class="mono">${r.totalClusters || 0}</td>
        <td class="mono">${r.subsumed || 0}</td>
        <td class="mono">${r.harvested || 0}</td>
        <td class="mono">${r.external || 0}</td>
        <td class="mono">${r.purged || 0}</td>
        <td class="mono" style="color:${(r.darkMatter || 0) === 0 ? 'var(--st-univ-fg)' : 'var(--st-rej-fg)'};font-weight:700;">${r.darkMatter || 0}</td>
      </tr>`).join('');

    const filtered = clusters.filter(cl => {
      if (state.ancFilterRepo !== 'all' && cl.repo !== state.ancFilterRepo) return false;
      if (state.ancFilterDisp !== 'all' && cl.disposition !== state.ancFilterDisp) return false;
      if (state.ancFilterQuery) {
        const hay = `${cl.id} ${cl.repo} ${cl.relPath} ${(cl.sampleSymbols || []).join(' ')} ${cl.whatDies || ''}`.toLowerCase();
        if (!hay.includes(state.ancFilterQuery.toLowerCase())) return false;
      }
      return true;
    });

    const clusterCards = filtered.map(cl => {
      const repoObj = repos.find(r => r.alias === cl.repo);
      const copyPath = `${(repoObj?.relDir || '../' + cl.repo).replace(/\/$/, '')}/${String(cl.relPath || '').replace(/^\//, '')}`;
      const jumpChips = (cl.targetNodeIds || []).map(nid => {
        const hit = nodeIndex.get(nid);
        return `<button class="nav-chip down" data-anc-jump-node="${escHtml(nid)}">→ ${escHtml(hit ? hit.node.title : nid)}</button>`;
      }).join('');
      const pres = (cl.mustPreserve || []).map(p => `<li>${escHtml(p)}</li>`).join('');
      const ancUriTxt = `ancestor://${cl.repo}/${cl.relPath}`;
      const ancUriEl = IS_HTTP
        ? `<a class="anc-uri anc-uri-link" target="_blank" rel="noopener" href="${sourceHref(cl.repo, cl.relPath, cl.lineRange || '')}" title="Open ancestor source in LAN viewer">${escHtml(ancUriTxt)} ↗</a>`
        : `<span class="anc-uri">${escHtml(ancUriTxt)}</span>`;
      return `
        <div class="anc-cluster-card">
          <div class="anc-top">
            ${ancUriEl}
            <span style="display:flex;gap:4px;align-items:center;">
              <span class="disp-pill ${escHtml(cl.disposition)}">${escHtml(cl.disposition)}</span>
              <button class="copy-rel-btn" data-copy-path="${escHtml(copyPath)}">Copy relpath</button>
            </span>
          </div>
          <div class="anc-metrics">${cl.fileCount || 0} files · ${fmtNum(cl.loc || 0)} LoC → ~${fmtNum(cl.portLocEstimate || 0)} port est.</div>
          ${cl.whatDies ? `<div class="anc-dies"><strong>Dies:</strong> ${escHtml(cl.whatDies)}</div>` : ''}
          ${pres ? `<div class="anc-preserve"><strong>MustPreserve:</strong><ul>${pres}</ul></div>` : ''}
          ${jumpChips ? `<div class="chip-wrap" style="margin-top:6px;">${jumpChips}</div>` : ''}
        </div>`;
    }).join('');

    const repoOpts = `<option value="all">All Repos (${repos.length})</option>` +
      repos.map(r => `<option value="${escHtml(r.alias)}" ${state.ancFilterRepo === r.alias ? 'selected' : ''}>${escHtml(r.alias)} (${r.totalClusters || 0})</option>`).join('');
    const dispOpts = `<option value="all">All Dispositions</option>` +
      DISP_ORDER.map(d => `<option value="${d}" ${state.ancFilterDisp === d ? 'selected' : ''}>${d}</option>`).join('');

    body.innerHTML = `
      <div class="kpi-strip">
        <div class="kpi-box"><div class="kpi-lbl">Repos Scanned</div><div class="kpi-val">${repos.length}</div></div>
        <div class="kpi-box"><div class="kpi-lbl">Accounted Clusters</div><div class="kpi-val">${clusters.length}</div></div>
        <div class="kpi-box"><div class="kpi-lbl">Ancestor LoC</div><div class="kpi-val">${fmtNum(totalLoc)}</div></div>
        <div class="kpi-box"><div class="kpi-lbl">Port Est. (Compression)</div><div class="kpi-val">${fmtNum(portLoc)} (${ratio})</div></div>
        <div class="kpi-box ${totalDark === 0 ? 'ok' : 'err'}"><div class="kpi-lbl">Dark Matter Radar</div><div class="kpi-val">${totalDark === 0 ? '0 · 100%' : totalDark + ' UNACCOUNTED'}</div></div>
      </div>

      <table class="matrix-table" style="border:1px solid var(--border);border-radius:6px;overflow:hidden;">
        <thead><tr><th>Repo</th><th>Relative Dir</th><th>Status</th><th>Clusters</th><th>Subsumed</th><th>Harvested</th><th>External</th><th>Purged</th><th>Dark Matter</th></tr></thead>
        <tbody>${repoRows || '<tr><td colspan="9">No ancestor repos indexed yet.</td></tr>'}</tbody>
      </table>

      <div class="filter-row">
        <div class="rf-ctrl"><label>Repo</label><select class="rf-select" id="anc-repo-sel">${repoOpts}</select></div>
        <div class="rf-ctrl"><label>Disposition</label><select class="rf-select" id="anc-disp-sel">${dispOpts}</select></div>
        <input type="text" class="mod-filter-input" id="anc-q-inp" style="max-width:300px;margin:0;" value="${escHtml(state.ancFilterQuery)}" placeholder="Search paths, symbols, whatDies…">
        <span class="mono" style="margin-left:auto;font-size:11px;color:var(--text-muted);">Showing ${filtered.length} / ${clusters.length} clusters</span>
      </div>

      <div class="cluster-grid">${clusterCards || '<div style="color:var(--text-dim);">No clusters match this filter.</div>'}</div>
    `;

    document.getElementById('anc-repo-sel').addEventListener('change', (ev) => { state.ancFilterRepo = ev.target.value; renderAncestorsModal(); });
    document.getElementById('anc-disp-sel').addEventListener('change', (ev) => { state.ancFilterDisp = ev.target.value; renderAncestorsModal(); });
    document.getElementById('anc-q-inp').addEventListener('input', (ev) => { state.ancFilterQuery = ev.target.value; renderAncestorsModal(); });
    for (const tr of body.querySelectorAll('[data-filter-repo]')) {
      tr.addEventListener('click', () => {
        const r = tr.getAttribute('data-filter-repo');
        state.ancFilterRepo = state.ancFilterRepo === r ? 'all' : r;
        renderAncestorsModal();
      });
    }
    for (const b of body.querySelectorAll('[data-copy-path]')) {
      b.addEventListener('click', () => copyText(b.getAttribute('data-copy-path'), b));
    }
    for (const b of body.querySelectorAll('[data-anc-jump-node]')) {
      b.addEventListener('click', () => {
        const nid = b.getAttribute('data-anc-jump-node');
        const hit = nodeIndex.get(nid);
        closeModals();
        if (hit) navigateToSheet(hit.sheet.id, hit.node.id, true);
      });
    }
  }

  // ---- End-to-End Milestones M1..M7 Modal (G) ----
  function renderMilestonesModal() {
    const body = document.getElementById('milestones-modal-body');
    const msList = ancestors.milestones || [];
    if (msList.length === 0) {
      body.innerHTML = `<div style="color:var(--text-muted);">No milestones (M1..M7) defined in payload yet.</div>`;
      return;
    }

    const cards = msList.map(ms => {
      const truth = normalizeTruthStatus(ms);
      const tMeta = TRUTH_META[truth] || TRUTH_META.stage_a;
      const proved = ms.provedCheckpoints ?? 0;
      const total = ms.totalCheckpoints ?? (ms.checkpoints?.length || 0);
      const pct = total > 0 ? Math.round((proved / total) * 100) : 0;
      const nodeChips = (ms.nodeIds || ms.targetNodeIds || []).map(nid => {
        const hit = nodeIndex.get(nid);
        return `<button class="nav-chip down" data-ms-node="${escHtml(nid)}">→ ${escHtml(hit ? hit.node.title : nid)}</button>`;
      }).join('');
      const declChips = (ms.leanRefs || ms.targetDecls || ms.leanDecls || []).map(dn =>
        `<button class="nav-chip up" data-ms-decl="${escHtml(dn)}">☍ ${escHtml(String(dn).split('.').pop())}</button>`
      ).join('');
      const stmtTxt = ms.exactStatementProved || ms.exactStatement || ms.statement || ms.goal || '';
      const envTxt = ms.costFloorSummary || ms.budgetSummary || ms.costTarget || '';
      const gapsList = Array.isArray(ms.openGaps) ? ms.openGaps : (ms.openGaps ? [ms.openGaps] : []);
      const gapsHtml = gapsList.length > 0
        ? `<div style="font-size:10.5px;color:var(--st-stagea-fg);margin-top:2px;"><strong>Open Gaps:</strong> ${gapsList.map(g => escHtml(String(g))).join(' · ')}</div>`
        : '';
      const portHtml = ms.portLocBudget !== undefined
        ? `<span class="stat-chip" style="font-size:10px;">Port/Delta Est: ${escHtml(String(ms.portLocBudget))} LoC</span>`
        : '';
      return `
        <div class="ms-card">
          <div class="ms-top">
            <span class="ms-id">${escHtml(ms.id || 'M?')}</span>
            <span style="display:inline-flex;gap:6px;align-items:center;">${portHtml}<span class="honesty-badge ${truth}">${escHtml(tMeta.badge)}${total > 0 ? ` (${proved}/${total})` : ''}</span></span>
          </div>
          <div style="font-size:13.5px;font-weight:700;color:var(--text-main);">${escHtml(ms.title || '')}</div>
          <div style="font-size:11px;color:var(--text-muted);">What exact statement does this milestone prove?</div>
          <div class="ms-stmt">${escHtml(stmtTxt)}</div>
          ${total > 0 ? `<div class="ckpt-progress"><div class="ckpt-progress-bar" style="width:${pct}%"></div></div>` : ''}
          ${envTxt ? `<div class="mono" style="font-size:10.5px;color:var(--accent);">Cost-floor envelope: ${escHtml(envTxt)}</div>` : ''}
          ${gapsHtml}
          ${(nodeChips || declChips) ? `<div class="chip-wrap">${nodeChips}${declChips}</div>` : ''}
        </div>`;
    }).join('');

    body.innerHTML = `<div class="milestone-grid">${cards}</div>`;
    for (const b of body.querySelectorAll('[data-ms-node]')) {
      b.addEventListener('click', () => {
        const hit = nodeIndex.get(b.getAttribute('data-ms-node'));
        closeModals();
        if (hit) navigateToSheet(hit.sheet.id, hit.node.id, true);
      });
    }
    for (const b of body.querySelectorAll('[data-ms-decl]')) {
      b.addEventListener('click', () => {
        const dn = b.getAttribute('data-ms-decl');
        closeModals();
        if (declsMap[dn]) openConeView(dn, true);
      });
    }
  }

  // ---- Verification & Compiler Telemetry Modal (V) ----
  function updateTelemetryTabButtons() {
    const sc = telemetry.soundcalc || {};
    const la = telemetry.leanAudit || {};
    const pbt = telemetry.pbt || {};
    const df = telemetry.diffo || {};
    const pmu = telemetry.pmu || {};
    const labels = {
      soundcalc: `1. Soundcalc (${(sc.profiles || []).length})`,
      audit: `2. lean-audit v0.5 (${la.present ? (la.findingsTotal ?? (la.findings || []).length) + ' findings' : 'pending'})`,
      diffo: `3. Diffo & PBT (${df.present ? df.checksPassed + '/' + df.checksTotal : '—'} · ${pbt.present ? pbt.propertiesPassed + '/' + pbt.propertiesTotal : '—'})`,
      pmu: `4. Zen 5 PMU (${(pmu.kernels || []).length} kernels)`
    };
    for (const btn of document.querySelectorAll('#telemetry-tabs .tel-tab-btn')) {
      const tid = btn.getAttribute('data-tel-tab');
      btn.classList.toggle('active', tid === state.telemetryTab);
      if (labels[tid]) btn.textContent = labels[tid];
    }
  }

  function renderTelemetryModal() {
    updateTelemetryTabButtons();
    const body = document.getElementById('telemetry-modal-body');
    const tab = state.telemetryTab || 'soundcalc';

    if (tab === 'soundcalc') {
      const sc = telemetry.soundcalc || {};
      const profiles = sc.profiles || [];
      if (!sc.present || profiles.length === 0) {
        body.innerHTML = `<div class="callout probe"><div class="callout-title">Soundcalc Catalog Not Yet Loaded</div><div>Run <code>lake exe auroradoc-extract build/auroradoc/lean_env.json</code> with <code>Aurora.Proof.Soundcalc</code> to populate exact-rational RBR / ROM / QROM security rows.</div></div>`;
        return;
      }
      const filtered = profiles.filter(r => {
        if (state.soundcalcFilter === 'pass') return !r.isRejected;
        if (state.soundcalcFilter === 'rej') return r.isRejected;
        return true;
      });
      const rowsHtml = filtered.map(r => {
        const vCls = r.isRejected ? 'rej' : 'pass';
        const thmShort = (r.theoremName || '').split('.').pop();
        const thmBtn = r.theoremName
          ? `<button class="cone-mini-btn" data-tel-cone="${escHtml(r.theoremName)}" title="${escHtml(r.theoremName)}">☍ ${escHtml(thmShort)}</button>`
          : '—';
        return `
          <tr>
            <td><strong>${escHtml(r.scheme)}</strong><div class="mono" style="font-size:9.8px;color:var(--text-muted);">${escHtml(r.field)} · ${escHtml(r.id)}</div></td>
            <td class="mono">2^${r.codeLogN} · ρ=1/${r.rateInv}<div style="font-size:9.6px;color:var(--text-muted);">q=${r.queries} · PoW=${r.powBits}b · H=${r.digestBits}b</div></td>
            <td class="mono" style="font-weight:700;color:${r.rbrBits >= 80 ? 'var(--st-univ-fg)' : 'var(--st-rej-fg)'};">${r.rbrBits}b</td>
            <td class="mono" style="font-weight:700;">${r.romBits > 0 ? r.romBits + 'b' : '—'}</td>
            <td class="mono" style="font-weight:700;color:${r.qromBits >= 128 ? 'var(--st-univ-fg)' : (r.qromBits > 0 && r.qromBits <= 64 ? 'var(--st-rej-fg)' : 'var(--text-sec)')};">${r.qromBits > 0 ? r.qromBits + 'b' : '—'}<div style="font-size:9.4px;color:var(--text-dim);">Q=2^${r.qromLogQ}</div></td>
            <td><span class="tel-verdict ${vCls}">${escHtml(r.verdict)}</span></td>
            <td>${thmBtn}</td>
          </tr>`;
      }).join('');

      body.innerHTML = `
        <div class="kpi-strip">
          <div class="kpi-box"><div class="kpi-lbl">Kernel-Proved Profiles</div><div class="kpi-val">${profiles.length}</div></div>
          <div class="kpi-box ok"><div class="kpi-lbl">Passing Regimes</div><div class="kpi-val">${sc.passCount || 0}</div></div>
          <div class="kpi-box err"><div class="kpi-lbl">Cold-Water Refuted</div><div class="kpi-val">${sc.rejectedCount || 0}</div></div>
          <div class="kpi-box" style="grid-column: span 2;"><div class="kpi-lbl">Allowed Proof Regimes</div><div class="kpi-val" style="font-size:12px;">${escHtml((sc.allowedRegimes || []).join(' · ') || 'uniqueDecoding · provenJohnsonDkt26')}</div></div>
        </div>
        <div class="filter-row">
          <button class="icon-btn ${state.soundcalcFilter === 'all' ? 'active' : ''}" data-sc-filter="all">All (${profiles.length})</button>
          <button class="icon-btn ${state.soundcalcFilter === 'pass' ? 'active' : ''}" data-sc-filter="pass">Passing (${sc.passCount || 0})</button>
          <button class="icon-btn ${state.soundcalcFilter === 'rej' ? 'active' : ''}" data-sc-filter="rej">Cold-Water Refuted (${sc.rejectedCount || 0})</button>
        </div>
        <table class="matrix-table" style="border:1px solid var(--border);border-radius:6px;overflow:hidden;">
          <thead><tr><th>Scheme &amp; Field</th><th>Code / Queries / Digest</th><th>RBR</th><th>ROM</th><th>QROM</th><th>Verdict</th><th>Proving Theorem</th></tr></thead>
          <tbody>${rowsHtml}</tbody>
        </table>`;
      for (const b of body.querySelectorAll('[data-sc-filter]')) {
        b.addEventListener('click', () => { state.soundcalcFilter = b.getAttribute('data-sc-filter'); renderTelemetryModal(); });
      }
    } else if (tab === 'audit') {
      const la = telemetry.leanAudit || {};
      if (!la.present) {
        body.innerHTML = `<div class="callout probe"><div class="callout-title">lean-audit v0.5 Telemetry Not Yet Loaded</div><div>Generate <code>build/auroradoc/lean_audit.json</code> with <code>lean-audit --compiled --kernel --bisect-hotspots --mutate --json build/auroradoc/lean_audit.json ...</code> to populate heartbeat bisection, O(N^k) paths, wallpaper findings, and in-RAM kernel mutation testing.</div></div>`;
        return;
      }
      const mut = la.mutation || {};
      const hotspots = la.hotspots || [];
      const costs = la.costs || [];
      const findings = la.findings || [];
      const comp = la.compiled || null;

      const filteredFindings = findings.filter(f => {
        const flt = state.auditFindingFilter || 'all';
        if (flt === 'all') return true;
        if (flt === 'P0' || flt === 'P1' || flt === 'P2') return f.severity === flt;
        if (flt === 'spec') return String(f.rule).startsWith('spec.');
        if (flt === 'ir') return String(f.rule).startsWith('ir.');
        if (flt === 'mutate') return String(f.rule).startsWith('mutate.');
        return true;
      });

      const hotspotRows = hotspots.slice(0, 15).map(h => {
        const hb = Number(h.rawHeartbeats || 0);
        const hbStr = hb >= 1000 ? `${(hb / 1000).toFixed(1)}K` : String(hb);
        const culprits = h.culprits || [];
        const unfolded = h.unfoldedDefs || [];
        const chips = (culprits.length > 0
          ? culprits.slice(0, 6).map(c => `<span class="sym-chip">${escHtml(c.decl.split('.').pop())} (dag=${c.bodySize}, d=${c.callDepth})</span>`)
          : unfolded.slice(0, 6).map(u => `<span class="sym-chip">${escHtml(u.split('.').pop())}</span>`)
        ).join(' ');
        const btn = declsMap[h.decl]
          ? `<button class="cone-mini-btn" data-tel-cone="${escHtml(h.decl)}">☍ ${escHtml(h.decl)}</button>`
          : `<span class="mono">${escHtml(h.decl)}</span>`;
        return `<tr><td>${btn}</td><td class="mono" style="color:${hb >= 25000 ? 'var(--st-stagea-fg)' : 'var(--accent)'};font-weight:700;">♥ ${escHtml(hbStr)}</td><td>${chips || '<span style="color:var(--text-dim);">—</span>'}</td></tr>`;
      }).join('');

      const costRows = costs.slice(0, 15).map(c => `
        <tr>
          <td class="mono">${escHtml(c.decl)}</td>
          <td><span class="tel-verdict warn">O(N^${c.degree})${c.feedback ? ' · feedback' : ''}</span></td>
          <td class="mono" style="font-size:10.2px;">${escHtml((c.path || []).join(' → '))}</td>
        </tr>`).join('');

      const findingRows = filteredFindings.slice(0, 60).map(f => {
        const vCls = f.severity === 'P0' || f.rule === 'spec.wallpaper' || f.rule === 'mutate.survivor' ? 'rej' : (f.severity === 'P1' ? 'warn' : 'pass');
        const btn = declsMap[f.decl]
          ? `<button class="cone-mini-btn" data-tel-cone="${escHtml(f.decl)}">☍ ${escHtml(f.decl)}</button>`
          : `<span class="mono">${escHtml(f.decl)}</span>`;
        return `<tr><td><span class="tel-verdict ${vCls}">${escHtml(f.severity)} · ${escHtml(f.rule)}</span></td><td>${btn}</td><td style="font-size:11px;">${escHtml(f.detail)}</td></tr>`;
      }).join('');

      const survivorRows = (mut.survivors || []).map(sv => `
        <tr>
          <td class="mono">${escHtml(sv.defName)}</td>
          <td><span class="tel-verdict rej">${escHtml(sv.mutantKind)} @ site ${sv.siteIndex}</span></td>
          <td class="mono" style="font-size:10px;">${escHtml((sv.survivingTheorems || []).join(', ') || '—')}</td>
        </tr>`).join('');

      body.innerHTML = `
        <div class="kpi-strip">
          <div class="kpi-box"><div class="kpi-lbl">Audited Surface</div><div class="kpi-val" style="font-size:13px;">${la.definitions}d · ${la.irBodies}ir · ${la.theoremCount}t</div></div>
          <div class="kpi-box ${la.p0Count > 0 ? 'err' : 'ok'}"><div class="kpi-lbl">P0 / P1 / P2</div><div class="kpi-val">${la.p0Count} / ${la.p1Count} / ${la.p2Count}</div></div>
          <div class="kpi-box ${la.wallpaperCount > 0 ? 'err' : 'ok'}"><div class="kpi-lbl">Wallpaper / Seed</div><div class="kpi-val">${la.wallpaperCount} / ${la.closedSeedCount}</div></div>
          <div class="kpi-box"><div class="kpi-lbl">O(N^k) / Compiled</div><div class="kpi-val" style="font-size:13px;">${costs.length} paths · ${comp ? comp.retainedCount + ' ret' : '—'}</div></div>
          <div class="kpi-box ${mut.present && mut.survived === 0 ? 'ok' : (mut.survived > 0 ? 'err' : '')}"><div class="kpi-lbl">Kernel Mutants</div><div class="kpi-val">${mut.present ? mut.killed + '/' + mut.total + ' (' + mut.killRatePct + '%)' : 'n/a'}</div></div>
        </div>

        <div class="tel-sec-hdr"><span>Hottest Theorems &amp; --bisect-hotspots Unfolded Culprits</span><span class="mono">${hotspots.length} profiled</span></div>
        <table class="matrix-table" style="border:1px solid var(--border);border-radius:6px;overflow:hidden;">
          <thead><tr><th>Theorem</th><th>Heartbeats</th><th>Unfolded Definitions (isDefEq Culprits)</th></tr></thead>
          <tbody>${hotspotRows || '<tr><td colspan="3" style="color:var(--text-dim);">No kernel replay hotspots captured.</td></tr>'}</tbody>
        </table>

        ${costs.length > 0 ? `
        <div class="tel-sec-hdr"><span>Algorithmic Cost Paths O(N^k)</span><span class="mono">${costs.length} paths</span></div>
        <table class="matrix-table" style="border:1px solid var(--border);border-radius:6px;overflow:hidden;">
          <thead><tr><th>Root Decl</th><th>Degree</th><th>Call Path</th></tr></thead>
          <tbody>${costRows}</tbody>
        </table>` : ''}

        ${mut.present ? `
        <div class="tel-sec-hdr"><span>In-RAM Kernel Mutation Testing (--mutate)</span><span class="mono">${mut.killed} killed / ${mut.total} total (${mut.killRatePct}%)</span></div>
        <div class="ckpt-progress"><div class="ckpt-progress-bar" style="width:${Math.min(100, Number(mut.killRatePct || 0))}%"></div></div>
        ${(mut.survivors || []).length > 0
          ? `<table class="matrix-table" style="border:1px solid var(--border);border-radius:6px;overflow:hidden;"><thead><tr><th>Mutated Def</th><th>Mutant</th><th>Surviving Theorems</th></tr></thead><tbody>${survivorRows}</tbody></table>`
          : `<div class="tel-check-card ok"><div class="mono" style="color:var(--st-univ-fg);font-weight:700;">✓ 0 Mutant Survivors — Lean kernel rejected every injected spec/def mutation.</div></div>`}` : ''}

        <div class="tel-sec-hdr"><span>Findings (spec.wallpaper, spec.closed_seed, ir.*, mutate.*)</span><span class="mono">Showing ${filteredFindings.length} / ${findings.length}</span></div>
        <div class="filter-row">
          ${['all', 'P0', 'P1', 'P2', 'spec', 'ir', 'mutate'].map(k =>
            `<button class="icon-btn ${state.auditFindingFilter === k ? 'active' : ''}" data-la-filter="${k}">${k.toUpperCase()}</button>`
          ).join('')}
        </div>
        <table class="matrix-table" style="border:1px solid var(--border);border-radius:6px;overflow:hidden;">
          <thead><tr><th>Severity &amp; Rule</th><th>Declaration</th><th>Detail</th></tr></thead>
          <tbody>${findingRows || '<tr><td colspan="3" style="color:var(--st-univ-fg);">✓ 0 matching findings.</td></tr>'}</tbody>
        </table>`;
      for (const b of body.querySelectorAll('[data-la-filter]')) {
        b.addEventListener('click', () => { state.auditFindingFilter = b.getAttribute('data-la-filter'); renderTelemetryModal(); });
      }
    } else if (tab === 'diffo') {
      const df = telemetry.diffo || {};
      const pbt = telemetry.pbt || {};
      if (!df.present && !pbt.present) {
        body.innerHTML = `<div class="callout probe"><div class="callout-title">Diffo &amp; aurora-pbt Reports Not Yet Loaded</div><div>Run <code>lake exe aurora-pbt --json build/auroradoc/pbt_report.json</code> and <code>python3 tools/diffo_harness.py --out build/auroradoc/diffo_report.json</code> to populate this tab.</div></div>`;
        return;
      }
      const count = n => Number(n).toLocaleString('en-US');
      const corpusCard = (report, title) => !report ? '' : `
        <div class="tel-sec-hdr"><span>${escHtml(title)}</span>
          <span class="tel-verdict ${report.passed ? 'pass' : 'rej'}">${report.passed ? 'PASS' : 'FAIL'}</span></div>
        <div class="tel-check-card ${report.passed ? 'ok' : 'fail'}">
          <strong>${count(report.agreements)} / ${count(report.corpusSize)} results agree</strong>
          ${report.totalMutants ? ' · ' + count(report.killed) + ' / ' + count(report.totalMutants) + ' compiled C99 mutants detected' : ''}
          <div class="mono">${Object.entries(report.perTarget).map(([name,n]) =>
            escHtml(name) + ' ' + count(n)).join(' · ')}</div>
        </div>`;
      const dMut = df.mutation || {};
      const checksHtml = (df.checks || []).map((c, idx) => `
        <div class="tel-check-card ${c.passed ? 'ok' : 'fail'}">
          <div style="display:flex;justify-content:space-between;align-items:center;gap:6px;">
            <span class="mono" style="font-weight:700;color:var(--text-main);">${idx + 1}. ${escHtml(c.name)}</span>
            <span class="tel-verdict ${c.passed ? 'pass' : 'rej'}">${c.passed ? 'PASS' : 'FAIL'}</span>
          </div>
          ${c.detail ? `<div class="mono" style="font-size:10px;color:var(--text-muted);">${escHtml(c.detail)}</div>` : ''}
        </div>`).join('');

      const fiveSt = df.fiveReasonSelfTest;
      const fiveHtml = fiveSt ? `
        <div class="tel-check-card ${fiveSt.passed ? 'ok' : 'fail'}">
          <div style="display:flex;justify-content:space-between;align-items:center;">
            <span class="mono" style="font-weight:700;">Diffo 5-Reason Discrepancy Classifier Self-Test (Table 1 / Fig. 7b)</span>
            <span class="tel-verdict ${fiveSt.passed ? 'pass' : 'rej'}">${fiveSt.exactMatches}/${fiveSt.totalReasons} EXACT</span>
          </div>
          <div class="mono" style="font-size:10px;color:var(--text-muted);">${(fiveSt.cases || []).map(c => `${c.expected}✓`).join(' · ')}</div>
        </div>` : '';

      const pbtPropRows = (pbt.properties || []).map(p => {
        const dBtn = p.targetDecl && declsMap[p.targetDecl]
          ? `<button class="cone-mini-btn" data-tel-cone="${escHtml(p.targetDecl)}">☍ ${escHtml(p.targetDecl.split('.').pop())}</button>`
          : `<span class="mono">${escHtml(p.targetDecl || '—')}</span>`;
        return `
          <tr>
            <td><strong>${escHtml(p.name)}</strong></td>
            <td>${dBtn}</td>
            <td class="mono">${p.passed}/${p.samples}</td>
            <td class="mono" style="color:${p.discards === 0 ? 'var(--st-univ-fg)' : 'var(--st-stagea-fg)'};">${p.discards} (${p.discardRatePct}%)</td>
            <td><span class="tel-verdict ${p.ok ? 'pass' : 'rej'}">${p.ok ? 'PASS' : 'FAIL'}</span></td>
          </tr>`;
      }).join('');

      const plantedCards = (pbt.plantedConjectures || []).map(f => `
        <div class="tel-planted-card ${f.refuted ? '' : 'missed'}">
          <div style="display:flex;justify-content:space-between;align-items:center;gap:6px;">
            <span class="mono" style="font-weight:700;color:var(--text-main);">${escHtml(f.id)}: ${escHtml(f.conjecture)}</span>
            <span class="tel-verdict ${f.refuted ? 'pass' : 'rej'}">${f.refuted ? 'KILLED & SHRUNK' : 'MISSED'}</span>
          </div>
          <div class="mono" style="font-size:10px;color:var(--text-muted);">Refuted in ${f.samplesToRefute} sample(s) · ${f.shrinkSteps} shrink step(s)</div>
          <div class="tel-mono-box">${escHtml(f.minimalCounterexample)}</div>
        </div>`).join('');

      const mutDetails = (dMut.mutants || []).length > 0 ? `
        <details class="tel-unfold-det">
          <summary>Blinded Mutant Kill Ledger (${dMut.killed}/${dMut.total} = ${dMut.killRatePct}%)</summary>
          <div style="margin-top:6px;">
            <table class="matrix-table">
              <thead><tr><th>Mutant</th><th>Op</th><th>Description</th><th>Status</th></tr></thead>
              <tbody>${(dMut.mutants || []).map(m => `
                <tr>
                  <td class="mono">${escHtml(m.mutantId)}</td>
                  <td class="mono">${escHtml(m.op)}</td>
                  <td>${escHtml(m.description)}</td>
                  <td><span class="tel-verdict ${m.killed ? 'pass' : 'rej'}">${m.killed ? 'KILLED #' + m.killingCorpusIndex : 'SURVIVED'}</span></td>
                </tr>`).join('')}
              </tbody>
            </table>
          </div>
        </details>` : '';

      body.innerHTML = `
        <div class="kpi-strip">
          <div class="kpi-box ${df.present && df.ok ? 'ok' : (df.present ? 'err' : '')}"><div class="kpi-lbl">Diffo 7-Check Gate</div><div class="kpi-val">${df.present ? df.checksPassed + '/' + df.checksTotal : 'pending'}</div></div>
          <div class="kpi-box ${dMut.killRatePct >= 95 ? 'ok' : (dMut.total > 0 ? 'err' : '')}"><div class="kpi-lbl">Blinded Mutants (≥95%)</div><div class="kpi-val">${dMut.total > 0 ? dMut.killed + '/' + dMut.total + ' (' + dMut.killRatePct + '%)' : 'pending'}</div></div>
          <div class="kpi-box ${df.present && df.discrepanciesCount === 0 ? 'ok' : ''}"><div class="kpi-lbl">Corpus Agreement</div><div class="kpi-val">${df.present ? df.agreements + '/' + df.corpusSize : 'pending'}</div></div>
          <div class="kpi-box ${pbt.present && pbt.propertiesPassed === pbt.propertiesTotal ? 'ok' : ''}"><div class="kpi-lbl">aurora-pbt Properties</div><div class="kpi-val">${pbt.present ? pbt.propertiesPassed + '/' + pbt.propertiesTotal + ' · ' + pbt.totalDiscards + ' disc' : 'pending'}</div></div>
          <div class="kpi-box ${pbt.present && pbt.plantedKilled === pbt.plantedTotal ? 'ok' : ''}"><div class="kpi-lbl">Planted Conjectures</div><div class="kpi-val">${pbt.present ? pbt.plantedKilled + '/' + pbt.plantedTotal + ' killed' : 'pending'}</div></div>
        </div>

        ${df.present ? `
        <div class="tel-sec-hdr"><span>Diffo 7-Check Anti-Masking Harness</span><span class="mono">${escHtml(df.methodology || 'Diffo')}</span></div>
        <div class="tel-check-grid">${checksHtml}</div>
        ${fiveHtml}
        ${mutDetails}
        ${corpusCard(df.osFastpath, 'OS fast paths · Lean, C99 and Python')}
        ${corpusCard(df.dreggfi, 'DreggFi · Lean and Python')}` : ''}

        ${pbt.present ? `
        <div class="tel-sec-hdr"><span>aurora-pbt Constrained Inductive-Relation Properties (${count(pbt.totalSamples)} samples · ${pbt.totalDiscards} discards)</span><span class="mono">seed=${escHtml(pbt.seed)}</span></div>
        <table class="matrix-table" style="border:1px solid var(--border);border-radius:6px;overflow:hidden;">
          <thead><tr><th>Property</th><th>Target Decl</th><th>Passed / Samples</th><th>Discards</th><th>Status</th></tr></thead>
          <tbody>${pbtPropRows}</tbody>
        </table>
        <div class="tel-sec-hdr"><span>Planted False-Conjecture Kill &amp; Shrink Witnesses</span><span class="mono">${pbt.plantedKilled}/${pbt.plantedTotal} refuted</span></div>
        <div style="display:flex;flex-direction:column;gap:7px;">${plantedCards}</div>` : ''}`;
    } else if (tab === 'pmu') {
      const pmu = telemetry.pmu || {};
      const kernels = pmu.kernels || [];
      if (!pmu.present || kernels.length === 0) {
        body.innerHTML = `<div class="callout probe"><div class="callout-title">PMU Calibration Not Yet Captured</div><div>Run <code>python3 tools/calibrate_pmu.py --ssh-host $AURORA_BENCH_HOST</code> (or <code>--offline-local</code>) to generate <code>build/auroradoc/pmu_calibration.json</code>.</div></div>`;
        return;
      }
      const sm = pmu.summary || {};
      const prof = pmu.costModelProfileRef || {};
      const rowsHtml = kernels.map(k => {
        const ws = Number(k.workSlopRatio || 0);
        const po = Number(k.perOpSlopRatio || 0);
        const tr = Number(k.totalRooflineRatio || 0);
        const refBtn = k.costModelRef && declsMap[k.costModelRef]
          ? `<button class="cone-mini-btn" data-tel-cone="${escHtml(k.costModelRef)}">☍ ${escHtml(k.costModelRef.split('.').pop())}</button>`
          : `<span class="mono" style="font-size:9.8px;color:var(--text-muted);">${escHtml(k.costModelRef || '')}</span>`;
        return `
          <tr>
            <td><strong>${escHtml(k.title || k.id)}</strong><div class="mono" style="font-size:9.6px;color:var(--text-muted);">${escHtml(k.id)} · ${fmtNum(k.iterations)} iters · csum ${escHtml(k.checksum || '')}</div></td>
            <td class="mono">${k.instructionsPerOp}<div style="font-size:9.4px;color:var(--text-dim);">theory ${k.theoryMinInsnsPerOp}</div></td>
            <td class="mono">${k.cyclesPerOp} (${k.nsPerOpAt4GHz} ns)<div style="font-size:9.4px;color:var(--text-dim);">theory ${k.theoryRooflineCyclesPerOp} cyc</div></td>
            <td class="mono">${k.ipc}<div style="font-size:9.4px;color:var(--text-dim);">${k.cacheMissesPer1kOps}/1k miss</div></td>
            <td class="mono">${k.bytesTouchedPerOp} B</td>
            <td class="mono" style="font-weight:700;color:${ws <= 2.0 ? 'var(--st-univ-fg)' : 'var(--st-stagea-fg)'};">${ws.toFixed(2)}×</td>
            <td class="mono" style="font-weight:700;color:${po <= 1.25 ? 'var(--st-univ-fg)' : 'var(--st-stagea-fg)'};">${po.toFixed(2)}×</td>
            <td class="mono" style="font-weight:700;">${tr.toFixed(2)}×</td>
            <td>${refBtn}</td>
          </tr>`;
      }).join('');

      body.innerHTML = `
        <div class="kpi-strip">
          <div class="kpi-box ok"><div class="kpi-lbl">Arch Profile</div><div class="kpi-val" style="font-size:12.5px;">${escHtml(pmu.archProfile)}</div></div>
          <div class="kpi-box"><div class="kpi-lbl">PMU Mode</div><div class="kpi-val" style="font-size:12.5px;">${pmu.hasHardwarePmu ? 'perf stat HW PMU' : escHtml(pmu.mode)}</div></div>
          <div class="kpi-box"><div class="kpi-lbl">Geomean WorkSlop</div><div class="kpi-val">${Number(sm.geomeanWorkSlopRatio || 0).toFixed(2)}×</div></div>
          <div class="kpi-box ok"><div class="kpi-lbl">Geomean PerOpSlop</div><div class="kpi-val">${Number(sm.geomeanPerOpSlopRatio || 0).toFixed(2)}×</div></div>
          <div class="kpi-box"><div class="kpi-lbl">Total vs Roofline</div><div class="kpi-val">${Number(sm.geomeanTotalRooflineRatio || 0).toFixed(2)}×</div></div>
        </div>
        <div class="tel-check-card ok">
          <div class="mono" style="font-weight:700;color:var(--text-main);">CostModel Reference: ${escHtml(prof.id || 'Zen5_1T')} — ${escHtml(prof.label || '')}</div>
          <div class="mono" style="font-size:10.2px;color:var(--text-muted);">
            DRAM ${prof.dramBandwidthGBs || 90} GB/s · L2 SRAM ${prof.l2SramBandwidthGBs || 960} GB/s · CLMUL ${prof.clmulGops || 4} GOPS · Hash ${prof.hashMBs || 3200} MB/s · C99 ${pmu.c99Lines || 0} LoC (${escHtml(pmu.compilerFlags || '')})
          </div>
          <div class="mono" style="font-size:10px;color:var(--accent);">Exact Factorization: ${escHtml(sm.identityCheck || 'workSlopRatio * perOpSlopRatio == cyclesPerOp / theoryRooflineCyclesPerOp')}</div>
        </div>
        <table class="matrix-table" style="border:1px solid var(--border);border-radius:6px;overflow:hidden;">
          <thead><tr><th>Aurora Primitive Kernel</th><th>instructions:u / op</th><th>cycles:u / op</th><th>IPC / Misses</th><th>Bytes/op</th><th>WorkSlop</th><th>PerOpSlop</th><th>Total</th><th>CostModel Ref</th></tr></thead>
          <tbody>${rowsHtml}</tbody>
        </table>`;
    }

    for (const b of body.querySelectorAll('[data-tel-cone]')) {
      b.addEventListener('click', () => {
        const dn = b.getAttribute('data-tel-cone');
        closeModals();
        if (declsMap[dn]) openConeView(dn, true);
      });
    }
  }

  // ---- Navigation & Overlay Actions ----
  function resetZoom() {
    state.zoom = 1; state.panX = 0; state.panY = 0;
    applyTransformToGroup();
  }

  function setOverlay(ov) {
    if (!['S', 'P', 'C', 'W'].includes(ov)) return;
    state.overlay = ov;
    if (ov === 'P') state.rooflineOpen = true;
    if (ov === 'C') state.obligationConeLens = true;
    for (const b of document.querySelectorAll('#overlay-switcher .ov-btn')) {
      b.classList.toggle('active', b.getAttribute('data-ov') === ov);
    }
    renderRooflineBar();
    renderCanvas();
    renderInspector();
    syncHash();
  }

  function selectNode(nodeId, recordHist) {
    if (!nodeIndex.has(nodeId)) return;
    const hit = nodeIndex.get(nodeId);
    if (hit.sheet.id !== state.sheetId) {
      navigateToSheet(hit.sheet.id, nodeId, recordHist);
      return;
    }
    state.viewMode = 'higraph';
    state.selectedNodeId = nodeId;
    state.selectedNodeIds = new Set([nodeId]);
    state.coneActive = true;
    if (recordHist) pushHistory({ viewMode: 'higraph', sheetId: state.sheetId, nodeId, coneDeclName: null });
    renderAll(false);
  }

  function navigateToSheet(sheetId, nodeId, recordHist) {
    const s = sheetsById.get(sheetId);
    if (!s) return;
    const changed = state.viewMode !== 'higraph' || state.sheetId !== sheetId;
    state.viewMode = 'higraph';
    state.sheetId = sheetId;
    const validNode = nodeId && nodeIndex.get(nodeId)?.sheet.id === sheetId;
    state.selectedNodeId = validNode ? nodeId : (s.nodes?.[0]?.id || null);
    state.selectedNodeIds = new Set(state.selectedNodeId ? [state.selectedNodeId] : []);
    state.selectedEdgeId = null;
    state.coneActive = true;
    if (changed) { state.zoom = 1; state.panX = 0; state.panY = 0; }
    if (recordHist) pushHistory({ viewMode: 'higraph', sheetId: state.sheetId, nodeId: state.selectedNodeId, coneDeclName: null });
    renderAll(true);
  }

  function openConeView(declName, recordHist) {
    const resolved = (declName && declsMap[declName])
      ? declName
      : (shortToFullDecls.get(declName)?.[0] || state.coneDeclName || Object.keys(declsMap)[0] || null);
    state.viewMode = 'cone';
    state.coneDeclName = resolved;
    state.zoom = 1; state.panX = 0; state.panY = 0;
    if (recordHist) pushHistory({ viewMode: 'cone', sheetId: state.sheetId, nodeId: null, coneDeclName: resolved });
    renderAll(true);
  }

  function syncHash() {
    try {
      const h = state.viewMode === 'cone'
        ? `#cone=${encodeURIComponent(state.coneDeclName || '')}&ov=${state.overlay}`
        : `#sheet=${encodeURIComponent(state.sheetId || '')}&node=${encodeURIComponent(state.selectedNodeId || '')}&ov=${state.overlay}`;
      if (window.location.hash !== h) history.replaceState(null, '', h);
    } catch (_) {}
  }

  function restoreFromHash() {
    try {
      const raw = (window.location.hash || '').replace(/^#/, '');
      if (!raw) return;
      const p = new URLSearchParams(raw);
      const ov = p.get('ov');
      if (ov && ['S', 'P', 'C', 'W'].includes(ov)) {
        state.overlay = ov;
        if (ov === 'P') state.rooflineOpen = true;
      }
      const cone = p.get('cone');
      if (cone && declsMap[cone]) {
        state.viewMode = 'cone';
        state.coneDeclName = cone;
        return;
      }
      const sid = p.get('sheet');
      const nid = p.get('node');
      if (sid && sheetsById.has(sid)) {
        state.sheetId = sid;
        if (nid && nodeIndex.get(nid)?.sheet.id === sid) state.selectedNodeId = nid;
        else state.selectedNodeId = sheetsById.get(sid).nodes?.[0]?.id || null;
        state.selectedNodeIds = new Set(state.selectedNodeId ? [state.selectedNodeId] : []);
      }
      if (state.overlay === 'C') state.obligationConeLens = true;
    } catch (_) {}
  }

  function renderAll(rebuildTree) {
    if (rebuildTree) renderConceptTree();
    renderBreadcrumbs();
    renderRooflineBar();
    renderCanvas();
    renderDrawer();
    renderInspector();
    syncHash();
  }

  // ---- Modals Management ----
  const searchBackdrop = document.getElementById('search-backdrop');
  const ancestorsBackdrop = document.getElementById('ancestors-backdrop');
  const milestonesBackdrop = document.getElementById('milestones-backdrop');
  const telemetryBackdrop = document.getElementById('telemetry-backdrop');
  const affordanceBackdrop = document.getElementById('affordance-backdrop');

  function closeModals() {
    searchBackdrop.classList.remove('open');
    ancestorsBackdrop.classList.remove('open');
    milestonesBackdrop.classList.remove('open');
    telemetryBackdrop.classList.remove('open');
    affordanceBackdrop.classList.remove('open');
  }

  function openModal(which) {
    closeModals();
    if (which === 'search') {
      searchBackdrop.classList.add('open');
      searchInput.value = '';
      updateSearchResults('');
      setTimeout(() => searchInput.focus(), 10);
    } else if (which === 'ancestors') {
      renderAncestorsModal();
      ancestorsBackdrop.classList.add('open');
    } else if (which === 'milestones') {
      renderMilestonesModal();
      milestonesBackdrop.classList.add('open');
    } else if (which === 'telemetry') {
      renderTelemetryModal();
      telemetryBackdrop.classList.add('open');
    } else if (which === 'affordance') {
      renderAffordanceModal();
      affordanceBackdrop.classList.add('open');
    }
  }

  function openTelemetryTab(tabId) {
    if (['soundcalc', 'audit', 'diffo', 'pmu'].includes(tabId)) {
      state.telemetryTab = tabId;
    }
    openModal('telemetry');
  }

  // ---- Unified Spotlight Search Index ----
  const searchIndex = [];
  for (const s of sheets) {
    searchIndex.push({
      kind: 'mod',
      label: `[${s._level}] ${s.title}`,
      ctx: `Sheet · ${(s.nodes || []).length} nodes`,
      hay: `${s.id} ${s.title} ${s.shortTitle || ''} ${s.thesis || ''}`.toLowerCase(),
      action: () => navigateToSheet(s.id, null, true)
    });
    for (const n of (s.nodes || [])) {
      searchIndex.push({
        kind: n.kind || 'def',
        label: n.title,
        ctx: `${s._level} ${s.shortTitle || s.id} · ${(TRUTH_META[n._truth] || TRUTH_META.stage_a).short}`,
        hay: `${n.id} ${n.title} ${n.sub1 || ''} ${n.sub2 || ''} ${n.obligation || ''}`.toLowerCase(),
        action: () => { state.highlightDecl = null; navigateToSheet(s.id, n.id, true); }
      });
    }
    for (const e of (s.edges || [])) {
      if (!e.label) continue;
      searchIndex.push({
        kind: 'rule',
        label: `→ ${e.label}`,
        ctx: `${s._level} ${s.shortTitle || s.id} Morphism`,
        hay: `${e.label} ${s.title}`.toLowerCase(),
        action: () => {
          state.highlightDecl = null;
          navigateToSheet(s.id, e.to, true);
          state.selectedEdgeId = e.id;
          renderCanvas();
        }
      });
    }
  }
  for (const d of Object.values(declsMap)) {
    searchIndex.push({
      kind: d.kind || 'def',
      label: d.fullName,
      ctx: `${d.file || d.module}:L${d.lineStart || 0}`,
      hay: `${d.fullName} ${d.shortName || ''} ${d.module || ''} ${d.doc || ''}`.toLowerCase(),
      action: () => jumpToDeclaration(d.fullName, d)
    });
  }
  for (const cl of (ancestors.clusters || [])) {
    searchIndex.push({
      kind: 'ext',
      label: `ancestor://${cl.repo}/${cl.relPath}`,
      ctx: `${cl.disposition} · ${fmtNum(cl.loc || 0)} LoC`,
      hay: `${cl.id} ${cl.repo} ${cl.relPath} ${(cl.sampleSymbols || []).join(' ')} ${cl.whatDies || ''}`.toLowerCase(),
      action: () => { state.ancFilterQuery = cl.relPath; openModal('ancestors'); }
    });
  }
  for (const ms of (ancestors.milestones || [])) {
    searchIndex.push({
      kind: 'thm',
      label: `${ms.id}: ${ms.title}`,
      ctx: 'End-to-End Milestone',
      hay: `${ms.id} ${ms.title} ${ms.exactStatement || ms.statement || ''}`.toLowerCase(),
      action: () => openModal('milestones')
    });
  }

  const searchInput = document.getElementById('search-input');
  const searchResults = document.getElementById('search-results');
  let activeSearchIdx = 0;
  let currentMatches = [];

  function updateSearchResults(q) {
    const terms = q.toLowerCase().trim().split(/\s+/).filter(Boolean);
    currentMatches = terms.length === 0
      ? searchIndex.slice(0, 36)
      : searchIndex.filter(it => terms.every(t => it.hay.includes(t))).slice(0, 52);
    activeSearchIdx = 0;
    renderSearchList();
  }

  function renderSearchList() {
    searchResults.innerHTML = '';
    if (currentMatches.length === 0) {
      searchResults.innerHTML = `<div style="padding:14px;color:var(--text-dim);">No matching concept, theorem, ancestor cluster, or milestone.</div>`;
      return;
    }
    currentMatches.forEach((it, idx) => {
      const btn = document.createElement('button');
      btn.className = 's-item' + (idx === activeSearchIdx ? ' active' : '');
      const shortKind = it.kind === 'theorem' ? 'thm' : it.kind === 'structure' ? 'struct' : it.kind === 'inductive' ? 'ind' : it.kind;
      btn.innerHTML = `
        <span class="s-main">
          <span class="kind-pill ${escHtml(it.kind)}">${escHtml(shortKind)}</span>
          <span class="s-name">${escHtml(it.label)}</span>
        </span>
        <span class="s-ctx mono">${escHtml(it.ctx)}</span>
      `;
      btn.addEventListener('click', () => { closeModals(); it.action(); });
      searchResults.appendChild(btn);
    });
  }

  // ---- Interactive Pan & Wheel Zoom ----
  const viewport = document.getElementById('canvas-viewport');
  let dragStart = null;
  viewport.addEventListener('mousedown', (ev) => {
    if (ev.target.closest('.svg-node') || ev.target.closest('.svg-edge-group') || ev.target.closest('.svg-port-group')) return;
    dragStart = { x: ev.clientX, y: ev.clientY, px: state.panX, py: state.panY, moved: false };
    viewport.classList.add('dragging');
  });
  window.addEventListener('mousemove', (ev) => {
    if (!dragStart) return;
    const dx = ev.clientX - dragStart.x;
    const dy = ev.clientY - dragStart.y;
    if (Math.abs(dx) > 3 || Math.abs(dy) > 3) dragStart.moved = true;
    const rect = viewport.getBoundingClientRect();
    const s = sheetsById.get(state.sheetId) || initialSheet;
    const vw = state.viewMode === 'cone' ? 1280 : (s.viewBox?.[0] || 1280);
    const scaleSvg = vw / Math.max(1, rect.width);
    state.panX = dragStart.px + dx * scaleSvg;
    state.panY = dragStart.py + dy * scaleSvg;
    applyTransformToGroup();
  });
  window.addEventListener('mouseup', () => {
    if (dragStart && !dragStart.moved && state.viewMode === 'higraph') {
      state.coneActive = false;
      state.selectedEdgeId = null;
      renderCanvas();
    }
    dragStart = null;
    viewport.classList.remove('dragging');
  });
  viewport.addEventListener('wheel', (ev) => {
    ev.preventDefault();
    const factor = ev.deltaY < 0 ? 1.12 : 0.89;
    state.zoom = Math.min(2.8, Math.max(0.45, state.zoom * factor));
    applyTransformToGroup();
  }, { passive: false });

  // ---- Wire Controls & Shortcuts ----
  for (const btn of document.querySelectorAll('#overlay-switcher .ov-btn')) {
    btn.addEventListener('click', () => setOverlay(btn.getAttribute('data-ov')));
  }
  for (const btn of document.querySelectorAll('#status-filters .st-filter-btn')) {
    btn.addEventListener('click', () => {
      for (const b of document.querySelectorAll('#status-filters .st-filter-btn')) b.classList.remove('active');
      btn.classList.add('active');
      state.statusFilter = btn.getAttribute('data-st');
      if (state.statusFilter !== 'all') state.coneActive = false;
      renderCanvas();
    });
  }

  document.getElementById('mod-filter').addEventListener('input', (ev) => renderModuleTree(ev.target.value));
  document.getElementById('btn-zoom-in').addEventListener('click', () => { state.zoom = Math.min(2.8, state.zoom * 1.18); applyTransformToGroup(); });
  document.getElementById('btn-zoom-out').addEventListener('click', () => { state.zoom = Math.max(0.45, state.zoom / 1.18); applyTransformToGroup(); });
  document.getElementById('btn-zoom-fit').addEventListener('click', resetZoom);
  document.getElementById('btn-clear-cone').addEventListener('click', () => { state.coneActive = !state.coneActive; renderCanvas(); });
  document.getElementById('btn-oblig-cone').addEventListener('click', () => toggleObligationCone());
  document.getElementById('btn-morgue-toggle').addEventListener('click', () => { state.hideMorgue = !state.hideMorgue; renderCanvas(); });
  document.getElementById('btn-cone-mode').addEventListener('click', () => {
    if (state.viewMode === 'cone') navigateToSheet(state.sheetId, state.selectedNodeId, true);
    else openConeView(state.coneDeclName, true);
  });

  const drawer = document.getElementById('bottom-drawer');
  const toggleDrawer = () => {
    drawer.classList.toggle('collapsed');
    document.getElementById('drawer-chevron').textContent = drawer.classList.contains('collapsed') ? '▴ Show' : '▾ Hide';
  };
  document.getElementById('btn-toggle-drawer').addEventListener('click', toggleDrawer);
  document.getElementById('drawer-hdr').addEventListener('click', toggleDrawer);

  function goBack() {
    if (state.histIdx <= 0) return;
    state.histIdx--;
    const h = state.history[state.histIdx];
    updateHistoryButtons();
    if (h.viewMode === 'cone') openConeView(h.coneDeclName, false);
    else navigateToSheet(h.sheetId, h.nodeId, false);
  }
  function goForward() {
    if (state.histIdx >= state.history.length - 1) return;
    state.histIdx++;
    const h = state.history[state.histIdx];
    updateHistoryButtons();
    if (h.viewMode === 'cone') openConeView(h.coneDeclName, false);
    else navigateToSheet(h.sheetId, h.nodeId, false);
  }
  document.getElementById('btn-back').addEventListener('click', goBack);
  document.getElementById('btn-fwd').addEventListener('click', goForward);

  document.getElementById('btn-open-roofline').addEventListener('click', () => {
    state.rooflineOpen = !state.rooflineOpen;
    renderRooflineBar();
  });
  document.getElementById('btn-open-affordances').addEventListener('click', () => openAffordanceModal(false));
  document.getElementById('btn-open-ancestors').addEventListener('click', () => openModal('ancestors'));
  document.getElementById('btn-open-milestones').addEventListener('click', () => openModal('milestones'));
  document.getElementById('btn-open-telemetry').addEventListener('click', () => openModal('telemetry'));
  document.getElementById('btn-open-search').addEventListener('click', () => openModal('search'));
  document.getElementById('btn-close-ancestors').addEventListener('click', closeModals);
  document.getElementById('btn-close-milestones').addEventListener('click', closeModals);
  document.getElementById('btn-close-telemetry').addEventListener('click', closeModals);
  document.getElementById('btn-close-affordances').addEventListener('click', closeModals);
  document.getElementById('btn-modal-copy-preamble').addEventListener('click', (ev) => {
    const ta = document.getElementById('preamble-textarea');
    copyText(ta ? ta.value : lastGeneratedPreamble, ev.currentTarget);
  });
  document.getElementById('btn-modal-download-preamble').addEventListener('click', () => {
    const ta = document.getElementById('preamble-textarea');
    const txt = ta ? ta.value : lastGeneratedPreamble;
    const blob = new Blob([txt], { type: 'text/markdown;charset=utf-8' });
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url;
    a.download = `aurora-obligation-preamble-${state.sheetId || 'selection'}.md`;
    document.body.appendChild(a);
    a.click();
    document.body.removeChild(a);
    setTimeout(() => URL.revokeObjectURL(url), 500);
  });
  for (const btn of document.querySelectorAll('#telemetry-tabs .tel-tab-btn')) {
    btn.addEventListener('click', () => {
      state.telemetryTab = btn.getAttribute('data-tel-tab') || 'soundcalc';
      renderTelemetryModal();
    });
  }
  document.getElementById('btn-theme').addEventListener('click', () => {
    const cur = document.documentElement.getAttribute('data-theme');
    document.documentElement.setAttribute('data-theme', cur === 'dark' ? 'light' : 'dark');
  });

  for (const bd of [searchBackdrop, ancestorsBackdrop, milestonesBackdrop, telemetryBackdrop, affordanceBackdrop]) {
    bd.addEventListener('click', (ev) => { if (ev.target === bd) closeModals(); });
  }
  searchInput.addEventListener('input', () => updateSearchResults(searchInput.value));
  searchInput.addEventListener('keydown', (ev) => {
    if (ev.key === 'Escape') { ev.preventDefault(); closeModals(); }
    else if (ev.key === 'ArrowDown') { ev.preventDefault(); activeSearchIdx = Math.min(currentMatches.length - 1, activeSearchIdx + 1); renderSearchList(); }
    else if (ev.key === 'ArrowUp') { ev.preventDefault(); activeSearchIdx = Math.max(0, activeSearchIdx - 1); renderSearchList(); }
    else if (ev.key === 'Enter' && currentMatches[activeSearchIdx]) {
      ev.preventDefault();
      const chosen = currentMatches[activeSearchIdx];
      closeModals();
      chosen.action();
    }
  });

  window.addEventListener('keydown', (ev) => {
    const modalOpen = searchBackdrop.classList.contains('open') ||
      ancestorsBackdrop.classList.contains('open') ||
      milestonesBackdrop.classList.contains('open') ||
      telemetryBackdrop.classList.contains('open') ||
      affordanceBackdrop.classList.contains('open');

    if (ev.key === 'Escape') {
      if (modalOpen) { closeModals(); return; }
      if (state.obligationConeLens || state.selectedNodeIds.size > 1) {
        state.obligationConeLens = false;
        clearMultiSelect();
        return;
      }
      state.coneActive = false;
      state.selectedEdgeId = null;
      renderCanvas();
      return;
    }
    if (modalOpen) return;
    if (ev.target.tagName === 'INPUT' || ev.target.tagName === 'TEXTAREA' || ev.target.tagName === 'SELECT') return;

    if (ev.altKey && ev.key === 'ArrowLeft') { ev.preventDefault(); goBack(); return; }
    if (ev.altKey && ev.key === 'ArrowRight') { ev.preventDefault(); goForward(); return; }

    if (ev.key === '/' || ((ev.metaKey || ev.ctrlKey) && ev.key.toLowerCase() === 'k')) {
      ev.preventDefault(); openModal('search'); return;
    }
    if (ev.metaKey || ev.ctrlKey || ev.altKey) return;

    const k = ev.key.toLowerCase();
    if (k === 's') setOverlay('S');
    else if (k === 'p') setOverlay('P');
    else if (k === 'c') {
      if (state.overlay !== 'C') setOverlay('C');
      else toggleObligationCone();
    }
    else if (k === 'w') setOverlay('W');
    else if (k === 'o') openAffordanceModal(false);
    else if (k === 'a') openModal('ancestors');
    else if (k === 'g') openModal('milestones');
    else if (k === 'v') openModal('telemetry');
    else if (k === 'm') { state.hideMorgue = !state.hideMorgue; renderCanvas(); }
    else if (k === 't') {
      const cur = document.documentElement.getAttribute('data-theme');
      document.documentElement.setAttribute('data-theme', cur === 'dark' ? 'light' : 'dark');
    } else if (ev.key === '0') {
      navigateToSheet(initialSheet.id, null, true);
    } else if (ev.key >= '1' && ev.key <= '9') {
      const n = Number(ev.key);
      if (domains.length > 0 && n <= domains.length) {
        const d = domains[n - 1];
        const sid = (d.sheetIds && d.sheetIds[0]) || sheets.find(sh => sh.domainId === d.id)?.id;
        if (sid) navigateToSheet(sid, null, true);
      } else if (n === 9 && domains.length <= 8) {
        openConeView(state.coneDeclName, true);
      } else if (sheets[n - 1]) {
        navigateToSheet(sheets[n - 1].id, null, true);
      }
    }
  });

  // ---- Deterministic Self-Test & Automation Hook ----
  window.__AURORADOC__ = {
    version: '2.2',
    getState: () => ({ ...state, selectedNodeIds: Array.from(state.selectedNodeIds), params: { ...state.params } }),
    evalCostExpr,
    evaluateScenario,
    setOverlay,
    toggleObligationCone,
    toggleMultiSelectNode,
    clearMultiSelect,
    computeTransitiveObligationCone: (ids) => computeTransitiveObligationCone(sheetsById.get(state.sheetId) || initialSheet, ids || Array.from(state.selectedNodeIds)),
    evalCutDpModel: (preset, level) => evalCutDpModel(preset || state.cutDpPreset, level ?? state.cutDpLevel, nodeIndex.get(state.selectedNodeId)?.node),
    setCutDp: (preset, level) => {
      if (preset) state.cutDpPreset = preset;
      if (level !== undefined) state.cutDpLevel = Math.max(0, Math.min(3, Number(level)));
      renderInspector();
    },
    pollGatedAffordances: () => pollGatedAffordances(getActiveSelectionNodes()),
    buildObligationPreamble: () => buildObligationPreamble(getActiveSelectionNodes()),
    openAffordanceModal,
    navigateToSheet: (sid, nid) => navigateToSheet(sid, nid || null, true),
    openConeView: (dn) => openConeView(dn, true),
    openModal,
    openTelemetryTab,
    closeModals,
    toggleMorgue: () => { state.hideMorgue = !state.hideMorgue; renderCanvas(); }
  };

  // ---- Boot ----
  restoreFromHash();
  for (const b of document.querySelectorAll('#overlay-switcher .ov-btn')) {
    b.classList.toggle('active', b.getAttribute('data-ov') === state.overlay);
  }
  renderTopbarTelemetry();
  renderModuleTree('');
  pushHistory({ viewMode: state.viewMode, sheetId: state.sheetId, nodeId: state.selectedNodeId, coneDeclName: state.coneDeclName });
  renderAll(true);
})();
"""


def render_auroradoc_html(payload: dict[str, Any]) -> str:
    """Render a complete, deterministic, zero-CDN single-file HTML workbench."""
    normalized = _normalize_payload(payload)
    lean_ver = html.escape(str(normalized["meta"].get("leanVersion", "4.37.1")))
    json_blob = json.dumps(
        normalized, ensure_ascii=False, separators=(",", ":")
    ).replace("</", "<\\/")

    return (
        "<!DOCTYPE html>\n"
        '<html lang="en" data-theme="dark">\n'
        "<head>\n"
        '<meta charset="utf-8">\n'
        '<meta name="viewport" content="width=device-width, initial-scale=1">\n'
        f"<title>auroradoc {lean_ver} — Aurora &amp; aul4 Architectural Workbench</title>\n"
        f"<style>{_CSS}</style>\n"
        "</head>\n"
        "<body>\n"
        f"{_BODY_HTML}\n"
        f'<script id="atlas-data" type="application/json">{json_blob}</script>\n'
        f"<script>{_JS}</script>\n"
        "</body>\n"
        "</html>\n"
    )
