"""
`auroradoc` v2 — Compiler-Coupled Truth, Mount Integrity, & Zero-Boast Validator.

Zero regex `.lean` scraping and zero `STAGE_A_FALLBACK_SPECS`:
Lean facts come from compiled exports in build/auroradoc, lean_env.json and
the optional soundness_env.json produced by soundness-check.

Validation Gates:
  1. Orphan & Root-Reachability Audit (`Aurora/**/*.lean`, `Aul4/**/*.lean` vs
     `lean_env.json` `reachableFromRoot == true` and `WORKDAG.toml`):
     emitted as structured `repoAuditFindings` (hard-failing under `--strict-repo`).
  2. Strict Declaration Resolution & Strength-Grade Honesty:
     - Hard-fails if any `mechanized` node or `done = true` theory checkpoint has an
       unresolved `leanRef` (exact constant match in `lean_env.json["declarations"]`;
       `0` fuzzy fallback, `0` fabricated stubs).
     - Attaches compiler-derived `signature`, `lineStart`, `lineEnd`, `axioms`,
       `usedConsts`, `gateStamp`, and `strengthGrade`.
     - Automatically downgrades `mechanized` -> `mechanized_seed` when all resolved
       theorems are `closed_instance_seed`, when 0 theorems exist (defs/types only),
       or when checkpoints have `done < total`.
  3. Markdown & `WORKDAG.toml` Backticked-Identifier Audit:
     scans `ARCHITECTURE.md` and `WORKDAG.toml` for backticked `Aurora.<Name>`,
     `Aul4.<Name>`, and `Aurora/...lean` / `Aul4/...lean` paths against `lean_env.json`
     (emitted in `repoAuditFindings`; hard-failing under `--strict-repo`).
  4. Mount Integrity & Unaccounted-Boast / Public-Hygiene Firewall:
     - Verifies `Mounts` receipts against `lakefile.lean` (`require` declarations):
       hard-fails if any spec explicitly claims `mounted = true` for a package absent
       from `lakefile.lean`, and forces `mounted = false` / `external_unmounted` on all
       unmounted targets.
     - Hard-fails on un-receipted unit-bearing boasts in node free text (`title`, `sub1`,
       `sub2`, `obligation`).
     - Hard-fails on any of the 11 forbidden hygiene strings across specs, docs, JSON
       payloads, and rendered HTML.
"""

from __future__ import annotations

import base64
import json
import re
import tomllib
from pathlib import Path
from typing import Any


class ValidationError(RuntimeError):
    """Raised when one or more hard validation gates fail."""

    def __init__(self, errors: list[str]) -> None:
        self.errors = list(errors)
        msg = "auroradoc validation failed:\n" + "\n".join(f"  - {e}" for e in self.errors)
        super().__init__(msg)


# ---------------------------------------------------------------------------
# Hygiene Firewall (11 forbidden patterns, decoded at runtime so literals never
# appear in repository source files)
# ---------------------------------------------------------------------------

_HYGIENE_SPEC: list[tuple[int, str, bool]] = [
    (0, "L1VzZXJzL2VtYmVy", False),
    (1, "eGJ1cw==", False),
    (2, "dG9rZW1hbg==", False),
    (3, "aGJveA==", False),
    (4, "cGVyc3ZhdGk=", False),
    (5, "YmIy", True),          # word-bounded so hex colors/hashes don't false-match
    (6, "d2luZzI=", False),
    (7, "dHJlbmNo", False),
    (8, "c3RhZ2Uy", True),      # catches concatenated token while allowing "Stage-2"
    (9, "I3Rvb3Ro", False),
    (10, "bHVuYXIudG93bg==", False),
]


def _compile_hygiene_patterns() -> list[tuple[int, re.Pattern[str]]]:
    out: list[tuple[int, re.Pattern[str]]] = []
    for idx, b64, word_bound in _HYGIENE_SPEC:
        raw = base64.b64decode(b64).decode("utf-8")
        esc = re.escape(raw)
        if word_bound:
            pat = re.compile(rf"(?<![A-Za-z0-9_]){esc}(?![A-Za-z0-9_])", re.IGNORECASE)
        else:
            pat = re.compile(esc, re.IGNORECASE)
        out.append((idx, pat))
    return out


_HYGIENE_PATTERNS = _compile_hygiene_patterns()


def scan_text_for_hygiene_leaks(text: str, source_label: str) -> list[str]:
    """Return hard-error descriptions for any forbidden hygiene token found in `text`."""
    hits: list[str] = []
    if not text:
        return hits
    for rule_idx, pat in _HYGIENE_PATTERNS:
        m = pat.search(text)
        if m:
            line_no = text.count("\n", 0, m.start()) + 1
            hits.append(
                f"[HYGIENE] Forbidden internal token (rule #{rule_idx}) detected in {source_label} (line {line_no})"
            )
    return hits


# ---------------------------------------------------------------------------
# Unaccounted-Boast Detection
# ---------------------------------------------------------------------------

_BOAST_UNIT_RE = re.compile(
    r"(?:"
    r"\b\d+(?:\.\d+)?\s*(?:ns|µs|us|ms|GOPS|TOPS|MB/s|GB/s|TB/s|ops/s|MHz|GHz)\b"
    r"|\b\d+(?:\.\d+)?\s*(?:KiB|MiB|GiB|TiB|kB|KB|MB|GB)\b"
    r"|\b\d+(?:\.\d+)?\s*[×x]\s*(?:faster|slower|smaller|cheaper|overhead|blowup|speedup)\b"
    r"|\b\d+(?:\.\d+)?\s*(?:M-gas|k-gas|M\s+gas)\b"
    r"|\b\d+(?:\.\d+)?\s*(?:bits?\s+(?:RBR|QROM|ROM|security)|b\s+(?:RBR|QROM|ROM))\b"
    r")",
    re.IGNORECASE,
)


_VALID_THEORY_COST_METRIC_KEYS: frozenset[str] = frozenset(
    {
        "baseMuls",
        "extMuls",
        "spongeBlocks",
        "committedBits",
        "llcDramSweepBytes",
        "windowDramBytes",
        "randomTableTouches",
        "proofBytes",
        "verifierMuls",
        "verifierHashes",
        "rbrErrorLog2",
    }
)


def _node_has_claim_receipt(
    node: dict[str, Any],
    valid_workload_ids: set[str],
    computed_status: str,
) -> bool:
    """Check whether quantitative claims on `node` are backed by a structured receipt or CostCatalog workload."""
    wl_id = node.get("costWorkloadId") or node.get("cost_workload_id")
    if isinstance(wl_id, str) and wl_id in valid_workload_ids:
        return True

    cp = node.get("costProfile") or {}
    for wid in cp.get("workloadIds") or []:
        if wid in valid_workload_ids:
            return True

    cr = node.get("claimReceipt") or {}
    if cr.get("receipts"):
        return True
    if cr.get("artifactBudget") and isinstance(cr.get("artifactBudget"), dict):
        if (
            cr["artifactBudget"].get("provenance")
            or cr["artifactBudget"].get("source")
            or cr["artifactBudget"].get("metric")
            or cr["artifactBudget"].get("target_value")
        ):
            return True
    if cr.get("source") or cr.get("citation") or cr.get("provenance"):
        return True

    # Typed TOML receipts array (`ArtifactBudget`, `WorkloadRef`, `RealizesTheory`, `Unifies`, `Mounts`)
    typed_receipts = node.get("receipts") or node.get("claimReceipts") or []
    for r in typed_receipts:
        if isinstance(r, dict) and r.get("kind") in (
            "ArtifactBudget",
            "WorkloadRef",
            "RealizesTheory",
            "Unifies",
            "Mounts",
        ):
            return True
        if isinstance(r, dict) and (r.get("source") or r.get("citation") or r.get("provenance")):
            return True

    # Cold-Water Morgue citations backed by explicit rejectionReason / primary paper ref
    if computed_status == "cold_water_rejected" and (
        node.get("rejectionReason") or node.get("rejection_reason") or node.get("sourceReceipt")
    ):
        return True

    return False


# ---------------------------------------------------------------------------
# Lakefile & WORKDAG Parsing
# ---------------------------------------------------------------------------

def parse_lakefile_requires(repo_root: Path) -> set[str]:
    """Parse `require <pkg>` declarations from `lakefile.lean` (and `lakefile.toml` if present)."""
    pkgs: set[str] = set()
    lake_lean = repo_root / "lakefile.lean"
    if lake_lean.exists():
        txt = lake_lean.read_text(encoding="utf-8")
        # Strip line comments before matching
        for line in txt.splitlines():
            clean = line.split("--", 1)[0]
            m = re.match(
                r'^\s*require\s+(?:«([^»]+)»|"([^"]+)"|([A-Za-z0-9_.-]+))',
                clean,
            )
            if m:
                pkg = m.group(1) or m.group(2) or m.group(3)
                if pkg:
                    pkgs.add(pkg.strip().lower())

    lake_toml = repo_root / "lakefile.toml"
    if lake_toml.exists():
        data = tomllib.loads(lake_toml.read_text(encoding="utf-8"))
        for req in data.get("require") or []:
            name = req.get("name")
            if name:
                pkgs.add(str(name).strip().lower())
    return pkgs


def load_workdag(repo_root: Path) -> tuple[dict[str, Any], dict[str, dict[str, Any]]]:
    """Load `WORKDAG.toml` and build a lookup map `rel_file_path -> {nodeId, stage, summary}`."""
    wd_path = repo_root / "WORKDAG.toml"
    if not wd_path.exists():
        return {}, {}
    data = tomllib.loads(wd_path.read_text(encoding="utf-8"))
    mod_map: dict[str, dict[str, Any]] = {}
    for node in data.get("nodes") or []:
        info = {
            "nodeId": str(node.get("id") or ""),
            "stage": str(node.get("stage") or "active"),
            "summary": str(node.get("summary") or ""),
            "dependsOn": list(node.get("depends_on") or []),
            "gates": list(node.get("gates") or []),
        }
        for mpath in node.get("modules") or []:
            mod_map[str(mpath)] = info
    return data, mod_map


# ---------------------------------------------------------------------------
# Gate 1: Orphan & Root-Reachability Audit
# ---------------------------------------------------------------------------

def _standalone_tool_roots(repo_root: Path) -> set[str]:
    """Tool roots must be registered in Lake *and* classified as tools by the linter.

    Separate executables can have conflicting main definitions. Tactic libraries
    import Lean, which is forbidden in the executable core. Both are roots of
    their own targets, so core reachability is the wrong test for these files.
    """
    lake = repo_root / "lakefile.lean"
    lint = repo_root / "Aurora" / "LintMain.lean"
    if not lake.is_file() or not lint.is_file():
        return set()

    def names(text: str) -> set[str]:
        return set(re.findall(r"`((?:Aurora|Aul4)\.[A-Za-z0-9_.]+)", text))

    tools = re.search(
        r"(?m)^def excludedCliAndTacticModules\s*:\s*Array Name\s*:=\s*#\[([^\]]*)\]",
        lint.read_text(encoding="utf-8"),
    )
    if not tools:
        return set()
    registered: set[str] = set()
    for line in lake.read_text(encoding="utf-8").splitlines():
        field = re.fullmatch(r"\s+roots?\s*:=\s*(.*)", line.split("--", 1)[0])
        if field:
            registered.update(names(field[1]))
    return registered & names(tools[1])


def audit_orphans_and_reachability(
    repo_root: Path,
    lean_env: dict[str, Any],
    workdag_map: dict[str, dict[str, Any]],
) -> list[dict[str, Any]]:
    """
    Cross-check every `.lean` file under `Aurora/` and `Aul4/` against:
      - `lean_env.json` (present, with core reachability or its own Lake tool target)
      - `WORKDAG.toml` (`nodes[].modules`)
    and verify every `WORKDAG.toml` module exists on disk and in `lean_env.json`.
    """
    findings: list[dict[str, Any]] = []

    disk_files: set[str] = set()
    for subdir in ("Aurora", "Aul4"):
        base = repo_root / subdir
        if base.exists():
            for p in sorted(base.rglob("*.lean")):
                disk_files.add(p.relative_to(repo_root).as_posix())

    env_by_file: dict[str, dict[str, Any]] = {}
    for m in lean_env.get("modules") or []:
        f = str(m.get("file") or "")
        if f:
            env_by_file[f] = m

    workdag_files = set(workdag_map.keys())
    umbrella_files = {"Aurora.lean", "Aul4.lean"}

    # The canonical roots themselves must still import successfully.
    tools = _standalone_tool_roots(repo_root) - set(lean_env.get("roots", []))
    for f in sorted(disk_files):
        m = env_by_file.get(f)
        if m is None:
            findings.append(
                {
                    "kind": "orphan_not_in_lean_env",
                    "severity": "error",
                    "file": f,
                    "message": f"Lean file `{f}` exists on disk but is missing from `lean_env.json` (not imported by any root).",
                }
            )
        elif not m.get("reachableFromRoot") and not (
            m.get("module") in tools and f == str(m["module"]).replace(".", "/") + ".lean"
        ):
            findings.append(
                {
                    "kind": "unreachable_from_root",
                    "severity": "warning",
                    "file": f,
                    "module": m.get("module"),
                    "message": f"Lean module `{m.get('module')}` (`{f}`) has `reachableFromRoot == false`.",
                }
            )

        if f not in workdag_files:
            findings.append(
                {
                    "kind": "orphan_not_in_workdag",
                    "severity": "warning",
                    "file": f,
                    "message": f"Lean file `{f}` exists on disk under `Aurora/` or `Aul4/` but is not listed in `WORKDAG.toml`.",
                }
            )

    # 2. Every module in WORKDAG.toml must exist on disk & in lean_env.json (except umbrella roots if omitted)
    for wf in sorted(workdag_files):
        if not (repo_root / wf).exists():
            findings.append(
                {
                    "kind": "workdag_missing_file",
                    "severity": "error",
                    "file": wf,
                    "message": f"`WORKDAG.toml` lists `{wf}`, which does not exist on disk.",
                }
            )
        elif wf not in env_by_file and wf not in umbrella_files:
            findings.append(
                {
                    "kind": "workdag_missing_in_lean_env",
                    "severity": "warning",
                    "file": wf,
                    "message": f"`WORKDAG.toml` lists `{wf}`, which is missing from `lean_env.json`.",
                }
            )

    return findings


# ---------------------------------------------------------------------------
# Gate 3: Markdown & WORKDAG Backticked-Identifier Audit
# ---------------------------------------------------------------------------

def _expand_brace_expr(token: str) -> list[str]:
    """Expand `Aurora.Proof.{MBP, JaggedLayout}` -> `['Aurora.Proof.MBP', 'Aurora.Proof.JaggedLayout']`."""
    m = re.search(r"\{([^{}]+)\}", token)
    if not m:
        return [token]
    prefix = token[: m.start()]
    suffix = token[m.end() :]
    out: list[str] = []
    for part in m.group(1).split(","):
        p = part.strip()
        if p:
            out.extend(_expand_brace_expr(f"{prefix}{p}{suffix}"))
    return out


_MOD_PATH_RE = re.compile(r"\b(?:Aurora|Aul4)/[A-Za-z0-9_/.-]+\.lean\b")
_IDENT_RE = re.compile(r"\b(?:Aurora|Aul4)\.[A-Za-z_][A-Za-z0-9_.]*\b")


def audit_markdown_and_workdag_identifiers(
    repo_root: Path,
    lean_env: dict[str, Any],
) -> list[dict[str, Any]]:
    """
    Scan `ARCHITECTURE.md` and `WORKDAG.toml` for backticked `Aurora.<Name>`, `Aul4.<Name>`,
    and `Aurora/...lean` / `Aul4/...lean` paths and verify every one against `lean_env.json`.
    """
    findings: list[dict[str, Any]] = []
    valid_modules: set[str] = {str(m["module"]) for m in (lean_env.get("modules") or []) if m.get("module")}
    valid_modules.update(str(r) for r in (lean_env.get("roots") or []))
    valid_files: set[str] = {str(m["file"]) for m in (lean_env.get("modules") or []) if m.get("file")}
    valid_files.update({"Aurora.lean", "Aul4.lean"})
    valid_decls: set[str] = set((lean_env.get("declarations") or {}).keys())

    # Also build namespace prefixes of valid declarations so namespace references resolve cleanly
    valid_namespaces: set[str] = set(valid_modules)
    for dname in valid_decls:
        parts = dname.split(".")
        for i in range(1, len(parts)):
            valid_namespaces.add(".".join(parts[:i]))

    for rel_name in ("ARCHITECTURE.md", "WORKDAG.toml"):
        fpath = repo_root / rel_name
        if not fpath.exists():
            continue
        raw = fpath.read_text(encoding="utf-8")
        # Strip fenced code blocks (```...```) so ASCII diagrams never misalign single backticks
        cleaned = re.sub(r"```.*?```", "", raw, flags=re.DOTALL)

        seen_bad: set[str] = set()
        for m_bt in re.finditer(r"`([^`\n]+)`", cleaned):
            span = m_bt.group(1).strip()
            expanded_spans = _expand_brace_expr(span)
            for es in expanded_spans:
                # 1. File paths `Aurora/...lean` or `Aul4/...lean`
                for fp in _MOD_PATH_RE.findall(es):
                    if fp not in valid_files and not (repo_root / fp).exists():
                        if fp not in seen_bad:
                            seen_bad.add(fp)
                            findings.append(
                                {
                                    "kind": "doc_unresolved_file",
                                    "severity": "warning",
                                    "file": rel_name,
                                    "identifier": fp,
                                    "message": f"`{rel_name}` references Lean file `{fp}` which is missing from `lean_env.json` and disk.",
                                }
                            )
                # Strip matched file paths before scanning dotted identifiers so `.lean` doesn't look like a decl
                es_no_paths = _MOD_PATH_RE.sub("", es)
                for ident in _IDENT_RE.findall(es_no_paths):
                    ident = ident.rstrip(".")
                    if ident.endswith(".lean"):
                        continue
                    if ident not in valid_decls and ident not in valid_modules and ident not in valid_namespaces:
                        if ident not in seen_bad:
                            seen_bad.add(ident)
                            findings.append(
                                {
                                    "kind": "doc_unresolved_identifier",
                                    "severity": "warning",
                                    "file": rel_name,
                                    "identifier": ident,
                                    "message": f"`{rel_name}` references backticked `{ident}` which does not exist in `lean_env.json`.",
                                }
                            )
    return findings


# ---------------------------------------------------------------------------
# Gate 2 & Gate 4: Node Normalization, Exact Lean Ref Resolution, Strength-Grade
# Honesty Downgrade, Mount Enforcement, & Boast / Hygiene Firewall
# ---------------------------------------------------------------------------

def _normalize_raw_status(raw: str | None) -> str:
    s = str(raw or "stage_a").strip().lower()
    mapping = {
        "mechanized": "mechanized_universal",
        "mechanized_universal": "mechanized_universal",
        "universal": "mechanized_universal",
        "mechanized_seed": "mechanized_seed",
        "seed": "mechanized_seed",
        "probe": "stage_a",
        "stage_a": "stage_a",
        "stage-a": "stage_a",
        "external": "external_unmounted",
        "external_mounted": "external_mounted",
        "mounted": "external_mounted",
        "external_unmounted": "external_unmounted",
        "unmounted": "external_unmounted",
        "budget": "design_budget",
        "design_budget": "design_budget",
        "cartographed": "design_budget",
        "planned": "design_budget",
        "rejected": "cold_water_rejected",
        "cold_water_rejected": "cold_water_rejected",
        "morgue": "cold_water_rejected",
    }
    return mapping.get(s, "stage_a")


def _extract_ref_name(ref_item: Any) -> str:
    if isinstance(ref_item, str):
        return ref_item.strip()
    if isinstance(ref_item, dict):
        return str(
            ref_item.get("fullName")
            or ref_item.get("const")
            or ref_item.get("decl")
            or ref_item.get("name")
            or ""
        ).strip()
    return ""


def _enrich_decl(decl: dict[str, Any]) -> dict[str, Any]:
    return {
        "fullName": decl["fullName"],
        "shortName": decl.get("shortName") or decl["fullName"].split(".")[-1],
        "module": decl.get("module") or "",
        "file": decl.get("file") or "",
        "lineStart": int(decl.get("lineStart") or 1),
        "lineEnd": int(decl.get("lineEnd") or 1),
        "kind": decl.get("kind") or "def",
        "signature": decl.get("signature") or "",
        "doc": decl.get("doc") or "",
        "axioms": list(decl.get("axioms") or []),
        "usedConsts": list(decl.get("usedConsts") or []),
        "gateStamp": decl.get("gateStamp") or "none",
        "strengthGrade": decl.get("strengthGrade") or "type_or_def",
        "resolved": True,
    }


def _normalize_sheet_fields(raw_sh: dict[str, Any]) -> dict[str, Any]:
    """Normalize snake_case / camelCase sheet metadata cleanly without dropping fields."""
    sh = dict(raw_sh)
    if "shortTitle" not in sh and "short_title" in sh:
        sh["shortTitle"] = sh["short_title"]
    if "domainId" not in sh and "domain_id" in sh:
        sh["domainId"] = sh["domain_id"]
    if "parentSheetId" not in sh and "parent_sheet_id" in sh:
        sh["parentSheetId"] = sh["parent_sheet_id"]
    if "parentNodeId" not in sh and "parent_node_id" in sh:
        sh["parentNodeId"] = sh["parent_node_id"]
    if "drawerTitle" not in sh and "drawer_title" in sh:
        sh["drawerTitle"] = sh["drawer_title"]
    if "drawerCols" not in sh and "drawer_cols" in sh:
        sh["drawerCols"] = sh["drawer_cols"]
    if "drawerRows" not in sh and "drawer_rows" in sh:
        raw_rows = sh["drawer_rows"] or []
        norm_rows: list[dict[str, Any]] = []
        for r in raw_rows:
            if isinstance(r, dict):
                norm_rows.append(r)
            elif isinstance(r, list):
                norm_rows.append({"focusId": None, "cells": [str(c) for c in r]})
        sh["drawerRows"] = norm_rows
    return sh


def extract_sheet_specs(ancestors_data: dict[str, Any]) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """
    Normalize `ancestors_and_claims.json` into `(domains, sheet_specs)`,
    supporting both top-level `sheets[]` and sheets nested inside `domains[].sheets[]`,
    plus both `snake_case` and `camelCase` keys.
    """
    domains_raw = list(ancestors_data.get("domains") or [])
    sheets_out: list[dict[str, Any]] = []
    seen_sids: set[str] = set()

    # 1. Top-level sheets (if present)
    for raw_sh in ancestors_data.get("sheets") or []:
        sh = _normalize_sheet_fields(raw_sh)
        sid = str(sh.get("id") or f"sheet-{len(sheets_out)}")
        sh["id"] = sid
        if sid not in seen_sids:
            seen_sids.add(sid)
            sheets_out.append(sh)

    # 2. Nested domain sheets (if present)
    domains_out: list[dict[str, Any]] = []
    for idx, dom in enumerate(domains_raw):
        d = dict(dom)
        did = str(d.get("id") or f"domain-{idx}")
        d["id"] = did
        d.setdefault("num", str(idx + 1))
        if "shortTitle" not in d and "short_title" in d:
            d["shortTitle"] = d["short_title"]
        nested_sheets = d.pop("sheets", None) or []
        sids: list[str] = list(d.get("sheetIds") or d.get("sheet_ids") or [])
        for raw_sh in nested_sheets:
            sh_copy = _normalize_sheet_fields(raw_sh)
            sh_copy.setdefault("domainId", did)
            sid = str(sh_copy.get("id") or f"{did}-sheet-{len(sheets_out)}")
            sh_copy["id"] = sid
            if sid not in seen_sids:
                seen_sids.add(sid)
                sheets_out.append(sh_copy)
            if sid not in sids:
                sids.append(sid)
        # Also collect top-level sheets matching this domainId
        for sh in sheets_out:
            if sh.get("domainId") == did and sh["id"] not in sids:
                sids.append(sh["id"])
        d["sheetIds"] = sids
        domains_out.append(d)

    return domains_out, sheets_out


def merge_soundness_env(repo_root: Path, lean_env: dict[str, Any]) -> None:
    """Merge the checked Mathlib library before resolving references and counting modules."""
    path = repo_root / "build" / "auroradoc" / "soundness_env.json"
    if not path.exists():
        return
    try:
        extra = json.loads(path.read_text(encoding="utf-8"))
        modules = extra["modules"]
        decls = extra["declarations"]
        if not isinstance(modules, list) or not isinstance(decls, dict):
            raise ValueError("expected a module list and declaration map")
        if extra.get("leanVersion") != lean_env.get("leanVersion"):
            raise ValueError("Lean versions differ between the two exports")
        if extra.get("roots") != ["AuroraSoundness"]:
            raise ValueError("unexpected soundness roots")
        existing = {m["module"]: m for m in lean_env.get("modules", [])}
        by_name = {}
        for record in modules:
            name = record["module"]
            if (name.split(".")[0] != "AuroraSoundness" or record["reachableFromRoot"] is not True
                    or record["file"] != "soundness/" + name.replace(".", "/") + ".lean"
                    or not isinstance(record["imports"], list) or record["lines"] < 0):
                raise ValueError(f"unexpected module {name}")
            if name in by_name or (name in existing and existing[name] != record):
                raise ValueError(f"conflicting module {name}")
            by_name[name] = record
        if "AuroraSoundness" not in by_name:
            raise ValueError("missing soundness umbrella")
        original = lean_env.get("declarations", {})
        counts = {name: [0, 0] for name in by_name}
        for name, decl in decls.items():
            if (decl["fullName"] != name or decl["module"] not in by_name
                    or decl["file"] != by_name[decl["module"]]["file"]
                    or decl["gateStamp"] != "verify_soundness"
                    or not all(isinstance(decl[k], str) for k in
                               ("shortName", "kind", "signature", "doc", "strengthGrade"))
                    or not isinstance(decl["usedConsts"], list)
                    or not isinstance(decl["axioms"], list)
                    or set(decl["axioms"]) - {"propext", "Classical.choice", "Quot.sound"}
                    or not 0 <= decl["lineStart"] <= decl["lineEnd"]):
                raise ValueError(f"invalid soundness declaration {name}")
            if name in original and original[name] != decl:
                raise ValueError(f"conflicting declaration {name}")
            counts[decl["module"]][0] += 1
            counts[decl["module"]][1] += decl["kind"] == "theorem"
        for name, (total, theorems) in counts.items():
            record = by_name[name]
            if (record["declCount"] != total or record["thmCount"] != theorems
                    or record["verifiedSoundCount"] != total or record["verifiedExecCount"] != 0):
                raise ValueError(f"inconsistent counts for {name}")
    except (OSError, ValueError, TypeError, KeyError, AttributeError) as exc:
        raise ValidationError([f"Cannot merge {path.name} ({exc})"]) from exc
    lean_env["modules"] = list((existing | by_name).values())
    lean_env["declarations"] = original | decls
    lean_env["roots"] = list(dict.fromkeys([*lean_env.get("roots", []), "AuroraSoundness"]))


class LintStanding:
    """What `aurora-lint --json` says about each theorem.

    A node may be labelled `mechanized_universal` only on theorems the lint has looked at and
    found nothing wrong with: not one of its statement shapes (a conclusion that restates a
    premise or a record field, an input the statement cannot see, contradictory premises, a
    closed fixture under a universal name, ...) and no premise predicate that nothing in the
    tree establishes. A binder in the statement is not evidence of either.
    """

    def __init__(self, data: dict[str, Any] | None) -> None:
        self.present = data is not None
        data = data or {}
        self.modules: set[str] = set(data.get("lintedModules") or [])
        self.flags: dict[str, list[str]] = {}
        for f in data.get("findings") or []:
            self.flags.setdefault(str(f.get("decl")), []).append(str(f.get("rule")))
        self.unestablished: set[str] = set(data.get("unestablished") or [])
        self.assumed: dict[str, list[str]] = {
            str(k): [str(p) for p in v] for k, v in (data.get("assumed") or {}).items()
        }

    def verdict(self, ref: dict[str, Any]) -> tuple[bool, str]:
        """`(supports_universal, reason_if_not)` for one resolved theorem reference."""
        name = str(ref.get("fullName") or "")
        grade = ref.get("strengthGrade")
        if grade == "closed_instance_seed":
            return False, f"`{name}` is a closed instance"
        if grade not in ("universal_theorem", "conditional_reduction"):
            return False, f"`{name}` is not a theorem"
        if not self.present:
            return False, "no aurora-lint findings file (run `aurora-lint --json`)"
        if str(ref.get("module") or "") not in self.modules:
            return False, f"`{name}` is in a module aurora-lint did not look at"
        if name in self.flags:
            return False, f"`{name}` is flagged by aurora-lint: {', '.join(sorted(set(self.flags[name])))}"
        missing = [p for p in self.assumed.get(name, []) if p in self.unestablished]
        if missing:
            return False, f"`{name}` assumes {', '.join(missing)}, which nothing establishes"
        return True, ""


def load_lint_findings(path: Path) -> dict[str, Any] | None:
    """Read `aurora-lint --json` output, or `None` when it has not been produced."""
    if not path.is_file():
        return None
    return json.loads(path.read_text(encoding="utf-8"))


def validate_and_enrich(
    repo_root: Path,
    lean_env: dict[str, Any],
    ancestors_data: dict[str, Any],
    strict_repo: bool = False,
    lint_findings: dict[str, Any] | None = None,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], dict[str, Any]]:
    """
    Execute all compiler-coupled validation gates over `(lean_env, ancestors_data,
    lakefile.lean, ARCHITECTURE.md, WORKDAG.toml)`.

    Returns `(domains, enriched_sheet_specs, validation_report)` or raises `ValidationError`
    if any hard gate fails.
    """
    hard_errors: list[str] = []
    warnings: list[str] = []
    downgraded_nodes: list[dict[str, Any]] = []
    unmounted_targets: list[dict[str, Any]] = []
    lint = LintStanding(lint_findings)

    merge_soundness_env(repo_root, lean_env)
    decls: dict[str, dict[str, Any]] = lean_env.get("declarations") or {}
    rebuilding_ns_prefixes: set[str] = set()
    for m_rec in lean_env.get("modules") or []:
        # An import-only umbrella cannot license missing soundness references.
        if str(m_rec.get("module", "")).split(".")[0] == "AuroraSoundness":
            continue
        if int(m_rec.get("declCount") or 0) == 0:
            m_name = str(m_rec.get("module") or "").strip()
            if m_name:
                rebuilding_ns_prefixes.add(m_name)
            rel_f = str(m_rec.get("file") or "").strip()
            if rel_f and (repo_root / rel_f).is_file():
                ns_stack: list[str] = []
                for ln in (repo_root / rel_f).read_text(encoding="utf-8", errors="ignore").splitlines():
                    m_ns = re.match(r"^\s*namespace\s+([A-Za-z0-9_.]+)", ln)
                    if m_ns:
                        ns_stack.append(m_ns.group(1))
                        rebuilding_ns_prefixes.add(".".join(ns_stack))
                    m_end = re.match(r"^\s*end\s+([A-Za-z0-9_.]+)", ln)
                    if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
                        ns_stack.pop()

    def _is_in_rebuilding_module(const_name: str) -> bool:
        return any(
            const_name == pref or const_name.startswith(pref + ".")
            for pref in rebuilding_ns_prefixes
        )

    lakefile_requires = parse_lakefile_requires(repo_root)
    _, workdag_map = load_workdag(repo_root)
    valid_workload_ids = {
        str(w["id"])
        for w in ((lean_env.get("costCatalog") or {}).get("workloads") or [])
        if w.get("id")
    }

    # --- Repo-State Audits (surfaced in repoAuditFindings; hard errors if strict_repo=True) ---
    repo_findings = audit_orphans_and_reachability(repo_root, lean_env, workdag_map)
    repo_findings.extend(audit_markdown_and_workdag_identifiers(repo_root, lean_env))
    if strict_repo:
        for f in repo_findings:
            hard_errors.append(f"[STRICT-REPO] {f['message']}")
    else:
        for f in repo_findings:
            warnings.append(f["message"])

    # --- Hygiene Scan on Primary Docs & Spec Files ---
    checked_files: list[str] = []
    for rel in ("ARCHITECTURE.md", "WORKDAG.toml", "lakefile.lean"):
        p = repo_root / rel
        if p.exists():
            checked_files.append(rel)
            hard_errors.extend(scan_text_for_hygiene_leaks(p.read_text(encoding="utf-8"), rel))
    specs_dir = repo_root / "docs" / "map" / "specs"
    if specs_dir.exists():
        for sp in sorted(specs_dir.glob("*.toml")):
            rel = sp.relative_to(repo_root).as_posix()
            checked_files.append(rel)
            hard_errors.extend(scan_text_for_hygiene_leaks(sp.read_text(encoding="utf-8"), rel))

    # --- Normalize Domains & Sheets, Validate Every Node ---
    domains, sheet_specs = extract_sheet_specs(ancestors_data)

    for sh in sheet_specs:
        sid = str(sh.get("id") or "<sheet>")
        # Hygiene scan on sheet metadata
        for fk in ("title", "shortTitle", "thesis"):
            hard_errors.extend(scan_text_for_hygiene_leaks(str(sh.get(fk) or ""), f"{sid}.{fk}"))

        enriched_nodes: list[dict[str, Any]] = []
        for raw_node in sh.get("nodes") or []:
            node = dict(raw_node)
            nid = str(node.get("id") or "<node>")

            # Normalize snake_case -> camelCase node aliases
            if "squareId" not in node and "square_id" in node:
                node["squareId"] = node["square_id"]
            if "ancestorClusterIds" not in node and "ancestor_cluster_ids" in node:
                node["ancestorClusterIds"] = list(node["ancestor_cluster_ids"] or [])
            if "rejectionReason" not in node and "rejection_reason" in node:
                node["rejectionReason"] = node["rejection_reason"]
            if "decisionNeeded" not in node and "decision_needed" in node:
                node["decisionNeeded"] = node["decision_needed"]
            if "costWorkloadId" not in node and "cost_workload_id" in node:
                node["costWorkloadId"] = node["cost_workload_id"]
            if "mountPkg" not in node and "mount_pkg" in node:
                node["mountPkg"] = node["mount_pkg"]
            if "isMorgue" not in node and "is_morgue" in node:
                node["isMorgue"] = bool(node["is_morgue"])
            if isinstance(node.get("portal"), dict):
                p_obj = dict(node["portal"])
                if "sheetId" not in p_obj and "sheet_id" in p_obj:
                    p_obj["sheetId"] = p_obj["sheet_id"]
                if "nodeId" not in p_obj and "node_id" in p_obj:
                    p_obj["nodeId"] = p_obj["node_id"]
                node["portal"] = p_obj

            raw_status_str = str(node.get("status") or "stage_a")
            norm_status = _normalize_raw_status(raw_status_str)
            node["rawStatus"] = raw_status_str

            # Hygiene scan on node free text
            for fk in ("title", "sub1", "sub2", "obligation", "decisionNeeded", "rejectionReason"):
                hard_errors.extend(
                    scan_text_for_hygiene_leaks(str(node.get(fk) or ""), f"{sid}/{nid}.{fk}")
                )

            # Unpack typed `receipts[]` (`Unifies`, `Mounts`, `RealizesTheory`, `ArtifactBudget`, `WorkloadRef`)
            claim_receipt = dict(node.get("claimReceipt") or {})
            typed_receipts = list(node.get("receipts") or claim_receipt.get("receipts") or [])
            mounts_from_receipts: list[dict[str, Any]] = []
            cps_from_receipts: list[dict[str, Any]] = []
            decls_from_receipts: list[str] = []
            cluster_ids_acc: list[str] = list(node.get("ancestorClusterIds") or [])
            workload_ids_acc: list[str] = list((node.get("costProfile") or {}).get("workloadIds") or [])

            for rec in typed_receipts:
                if not isinstance(rec, dict):
                    continue
                rk = str(rec.get("kind") or "")
                if rk == "Unifies":
                    for cid in rec.get("cluster_ids") or rec.get("clusterIds") or []:
                        if cid not in cluster_ids_acc:
                            cluster_ids_acc.append(str(cid))
                elif rk == "Mounts":
                    mounts_from_receipts.append(dict(rec))
                elif rk == "RealizesTheory":
                    for dref in rec.get("lean_decls") or rec.get("leanDecls") or []:
                        decls_from_receipts.append(str(dref))
                    for cp_item in rec.get("checkpoints") or []:
                        if isinstance(cp_item, dict):
                            cps_from_receipts.append(dict(cp_item))
                elif rk == "ArtifactBudget":
                    claim_receipt.setdefault("artifactBudget", dict(rec))
                elif rk == "WorkloadRef":
                    wid = str(rec.get("workload_id") or rec.get("workloadId") or "").strip()
                    if valid_workload_ids and wid not in valid_workload_ids:
                        hard_errors.append(
                            f"[{sid}/{nid}] WorkloadRef receipt references unknown workload_id={wid!r} "
                            f"(expected one of {sorted(valid_workload_ids)})."
                        )
                    mkey = str(rec.get("metric_key") or rec.get("metricKey") or "").strip()
                    if mkey and mkey not in _VALID_THEORY_COST_METRIC_KEYS:
                        warnings.append(
                            f"[{sid}/{nid}] WorkloadRef receipt for workload_id={wid!r} uses "
                            f"non-canonical metric_key={mkey!r} (valid TheoryCostVector keys: "
                            f"{sorted(_VALID_THEORY_COST_METRIC_KEYS)})."
                        )
                    if wid and wid not in workload_ids_acc:
                        workload_ids_acc.append(wid)
                    if wid and not node.get("costWorkloadId"):
                        node["costWorkloadId"] = wid

            if typed_receipts:
                claim_receipt["receipts"] = typed_receipts
                node["claimReceipts"] = typed_receipts
            if cluster_ids_acc:
                node["ancestorClusterIds"] = cluster_ids_acc
            if workload_ids_acc:
                cprof = dict(node.get("costProfile") or {})
                cprof["workloadIds"] = workload_ids_acc
                node["costProfile"] = cprof

            # Collect & validate Lean declarations (exact match ONLY — 0 fuzzy fallback!)
            claims_mech = norm_status in ("mechanized_universal", "mechanized_seed")
            raw_refs = list(node.get("leanRefs") or node.get("lean_refs") or [])
            for dn in list(node.get("leanDeclNames") or []) + decls_from_receipts:
                if dn not in raw_refs:
                    raw_refs.append(dn)

            resolved_refs: list[dict[str, Any]] = []
            seen_ref_names: set[str] = set()
            has_rebuilding_ref = False
            for r_item in raw_refs:
                cname = _extract_ref_name(r_item)
                if not cname or cname in seen_ref_names:
                    continue
                seen_ref_names.add(cname)
                decl = decls.get(cname)
                if decl is not None:
                    resolved_refs.append(_enrich_decl(decl))
                else:
                    in_rebuild = (not strict_repo) and _is_in_rebuilding_module(cname)
                    if claims_mech and not in_rebuild:
                        hard_errors.append(
                            f"[{sid}/{nid}] Mechanized node references unresolved Lean constant `{cname}` (not found in `lean_env.json`)."
                        )
                    else:
                        if claims_mech and in_rebuild:
                            has_rebuilding_ref = True
                            warnings.append(
                                f"[{sid}/{nid}] Auto-downgrading `{cname}` while owning module rebuilds (.olean temporarily absent)."
                            )
                        resolved_refs.append(
                            {
                                "fullName": cname,
                                "shortName": cname.split(".")[-1],
                                "module": ".".join(cname.split(".")[:-1]),
                                "file": "",
                                "lineStart": 0,
                                "lineEnd": 0,
                                "kind": "target",
                                "signature": "",
                                "doc": (
                                    "Module currently rebuilding in working tree (.olean temporarily absent)."
                                    if in_rebuild
                                    else "Target declaration not yet materialized in compiled Lean Environment."
                                ),
                                "axioms": [],
                                "usedConsts": [],
                                "gateStamp": "none",
                                "strengthGrade": "unresolved",
                                "resolved": False,
                            }
                        )

            # Validate theory checkpoints (`done = true` MUST resolve in lean_env.json!)
            raw_cps = list(
                claim_receipt.get("checkpoints")
                or node.get("checkpoints")
                or cps_from_receipts
                or []
            )
            enriched_cps: list[dict[str, Any]] = []
            done_cp_count = 0
            cp_theorem_refs: list[dict[str, Any]] = []

            for cp_idx, raw_cp in enumerate(raw_cps):
                cp = dict(raw_cp)
                cp_done = bool(cp.get("done", False)) or str(cp.get("status") or "").lower() in (
                    "done",
                    "proved",
                    "mechanized",
                )
                cp["done"] = cp_done
                cp_decl_name = str(
                    cp.get("decl") or cp.get("leanRef") or cp.get("lean_ref") or ""
                ).strip()
                if cp_done:
                    done_cp_count += 1
                    if not cp_decl_name:
                        hard_errors.append(
                            f"[{sid}/{nid}] Checkpoint #{cp_idx} ({cp.get('label')!r}) has `done = true` without a `decl`/`leanRef` constant."
                        )
                    elif cp_decl_name not in decls:
                        if (not strict_repo) and _is_in_rebuilding_module(cp_decl_name):
                            has_rebuilding_ref = True
                            cp["done"] = False
                            cp["status"] = "rebuilding"
                            cp["strengthGrade"] = "unresolved"
                            done_cp_count -= 1
                            warnings.append(
                                f"[{sid}/{nid}] Checkpoint #{cp_idx} (`{cp_decl_name}`) temporarily downgraded while module rebuilds."
                            )
                        else:
                            hard_errors.append(
                                f"[{sid}/{nid}] Checkpoint #{cp_idx} ({cp.get('label')!r}) has `done = true` with unresolved Lean constant `{cp_decl_name}`."
                            )
                    else:
                        d_enr = _enrich_decl(decls[cp_decl_name])
                        cp["status"] = "proved"
                        cp["strengthGrade"] = d_enr["strengthGrade"]
                        cp["gateStamp"] = d_enr["gateStamp"]
                        cp["axioms"] = d_enr["axioms"]
                        cp["file"] = d_enr["file"]
                        cp["lineStart"] = d_enr["lineStart"]
                        cp["lineEnd"] = d_enr["lineEnd"]
                        if d_enr["kind"] == "theorem":
                            cp_theorem_refs.append(d_enr)
                        if cp_decl_name not in seen_ref_names:
                            seen_ref_names.add(cp_decl_name)
                            resolved_refs.append(d_enr)
                else:
                    cp.setdefault("status", "open")
                    cp.setdefault("strengthGrade", "unresolved")
                enriched_cps.append(cp)

            if enriched_cps:
                claim_receipt["checkpoints"] = enriched_cps
                claim_receipt["provedCheckpoints"] = done_cp_count
                claim_receipt["totalCheckpoints"] = len(enriched_cps)

            # Nodes claiming `mechanized*` with 0 resolved Lean declarations must never be rewarded
            # with `mechanized_seed`: fail hard (unless module is actively rebuilding) and demote to `stage_a`.
            live_refs = [r for r in resolved_refs if r.get("resolved")]
            zero_lean_refs = claims_mech and not live_refs and not node.get("isTwoCell")
            if zero_lean_refs and not has_rebuilding_ref:
                hard_errors.append(
                    f"[{sid}/{nid}] Node claims status={raw_status_str!r} with 0 resolved Lean declarations; "
                    f"mark as stage_a/cartographed/design_budget or add live lean_refs."
                )

            # --- Mount Integrity Gate against `lakefile.lean` ---
            computed_status = norm_status
            downgrade_reason: str | None = None
            mounted_flag: bool | None = None

            mount_pkg = str(
                node.get("mountPkg")
                or claim_receipt.get("mountPkg")
                or ""
            ).strip()
            mounts_list = list(
                node.get("mounts")
                or claim_receipt.get("mounts")
                or mounts_from_receipts
                or []
            )
            explicitly_claimed_mounted = (
                node.get("mounted") is True
                or claim_receipt.get("mounted") is True
                or raw_status_str.strip().lower() in ("external_mounted", "mounted")
                or any(isinstance(m, dict) and m.get("mounted") is True for m in mounts_list)
            )

            is_external = (
                norm_status in ("external_mounted", "external_unmounted")
                or bool(mount_pkg)
                or bool(mounts_list)
            )
            if is_external:
                pkgs_to_check: list[str] = []
                if mount_pkg:
                    pkgs_to_check.append(mount_pkg)
                for m_item in mounts_list:
                    if isinstance(m_item, dict) and m_item.get("pkg"):
                        pkgs_to_check.append(str(m_item["pkg"]))
                    elif isinstance(m_item, str):
                        pkgs_to_check.append(m_item)

                all_in_lakefile = bool(pkgs_to_check) and all(
                    p.strip().lower() in lakefile_requires for p in pkgs_to_check
                )
                if all_in_lakefile:
                    mounted_flag = True
                    computed_status = "external_mounted"
                else:
                    mounted_flag = False
                    computed_status = "external_unmounted"
                    missing_pkgs = [
                        p for p in pkgs_to_check if p.strip().lower() not in lakefile_requires
                    ] or ["<unspecified>"]
                    unmounted_targets.append(
                        {"sheetId": sid, "nodeId": nid, "packages": missing_pkgs}
                    )
                    if explicitly_claimed_mounted:
                        hard_errors.append(
                            f"[{sid}/{nid}] Mount receipt claims `mounted = true`, but package(s) {missing_pkgs} are NOT required in `lakefile.lean`."
                        )
                    # Force `mounted = false` on every mount receipt entry
                    for m_item in mounts_list:
                        if isinstance(m_item, dict):
                            m_item["mounted"] = (
                                str(m_item.get("pkg") or "").strip().lower() in lakefile_requires
                            )
                    if mounts_list:
                        claim_receipt["mounts"] = mounts_list

            # --- Automatic Strength-Grade & Checkpoint Honesty Downgrade ---
            elif norm_status in ("mechanized_universal", "mechanized_seed"):
                all_thms = [r for r in live_refs if r.get("kind") == "theorem"] + cp_theorem_refs
                if zero_lean_refs:
                    computed_status = "stage_a"
                    downgrade_reason = (
                        "Auto-downgraded to stage_a: owning Lean module is currently rebuilding (.olean absent)."
                        if has_rebuilding_ref
                        else "Downgraded to stage_a: 0 resolved Lean declarations attached."
                    )
                elif has_rebuilding_ref and norm_status == "mechanized_universal":
                    computed_status = "mechanized_seed"
                    downgrade_reason = (
                        "Auto-downgraded to mechanized_seed: one or more referenced modules are currently rebuilding."
                    )
                elif norm_status == "mechanized_universal":
                    if enriched_cps and done_cp_count < len(enriched_cps):
                        computed_status = "mechanized_seed"
                        downgrade_reason = (
                            f"Downgraded to mechanized_seed: {done_cp_count}/{len(enriched_cps)} theory checkpoints proved."
                        )
                    elif all_thms and all(
                        t.get("strengthGrade") == "closed_instance_seed" for t in all_thms
                    ):
                        computed_status = "mechanized_seed"
                        downgrade_reason = (
                            "Downgraded to mechanized_seed: all mechanized theorem refs are closed_instance_seed."
                        )
                    elif not all_thms and live_refs:
                        computed_status = "mechanized_seed"
                        downgrade_reason = (
                            "Downgraded to mechanized_seed: resolved declarations are types/defs only (0 theorems)."
                        )
                    else:
                        # A quantifier in the statement is not enough. Every cited theorem that
                        # is not a closed instance has to stand under aurora-lint, and at least
                        # one has to.
                        verdicts = [lint.verdict(t) for t in all_thms]
                        open_thms = [
                            (ok, why)
                            for t, (ok, why) in zip(all_thms, verdicts)
                            if t.get("strengthGrade") != "closed_instance_seed"
                        ]
                        failing = [why for ok, why in open_thms if not ok]
                        if failing:
                            computed_status = "mechanized_seed"
                            downgrade_reason = (
                                "Downgraded to mechanized_seed: " + "; ".join(sorted(set(failing))[:3])
                                + ("; ..." if len(set(failing)) > 3 else "")
                            )

                if downgrade_reason:
                    downgraded_nodes.append(
                        {
                            "sheetId": sid,
                            "nodeId": nid,
                            "from": raw_status_str,
                            "to": computed_status,
                            "reason": downgrade_reason,
                        }
                    )

            # --- Unaccounted-Boast Firewall ---
            has_receipt = _node_has_claim_receipt(node, valid_workload_ids, computed_status)
            if not has_receipt:
                for fk in ("title", "sub1", "sub2", "obligation"):
                    txt = str(node.get(fk) or "")
                    m_boast = _BOAST_UNIT_RE.search(txt)
                    if m_boast:
                        hard_errors.append(
                            f"[{sid}/{nid}.{fk}] Un-receipted unit-bearing boast {m_boast.group(0)!r} in {txt!r}. "
                            f"Attach a `costWorkloadId` from `costCatalog` or a structured `claimReceipt`."
                        )

            # Normalize portal / drillSheetId aliases
            portal = node.get("portal")
            if isinstance(portal, dict) and portal.get("sheetId"):
                node["drillSheetId"] = portal["sheetId"]
            elif node.get("drillSheetId") and not portal:
                node["portal"] = {
                    "sheetId": node["drillSheetId"],
                    "nodeId": node.get("drillNodeId"),
                    "label": f"Drill into {node['drillSheetId']}",
                }

            node["status"] = computed_status
            node["truthStatus"] = computed_status
            node["statusDowngradeReason"] = downgrade_reason
            node["mounted"] = mounted_flag
            node["mountPkg"] = mount_pkg or None
            node["isMorgue"] = bool(node.get("isMorgue")) or computed_status == "cold_water_rejected"
            node["leanRefs"] = resolved_refs
            node["leanDeclNames"] = [r["fullName"] for r in resolved_refs]
            if claim_receipt:
                node["claimReceipt"] = claim_receipt
            if enriched_cps:
                node["checkpoints"] = enriched_cps

            enriched_nodes.append(node)

        sh_out = dict(sh)
        sh_out["nodes"] = enriched_nodes
        sh["nodes"] = enriched_nodes

    # Hygiene scan on milestones & ancestor clusters
    for ms in ancestors_data.get("milestones") or []:
        for fk in ("title", "statement", "summary", "exactStatement"):
            hard_errors.extend(
                scan_text_for_hygiene_leaks(str(ms.get(fk) or ""), f"milestone/{ms.get('id')}.{fk}")
            )
    for cl in ((ancestors_data.get("ancestorSummary") or {}).get("clusters") or []):
        for fk in ("relPath", "whatDies"):
            hard_errors.extend(
                scan_text_for_hygiene_leaks(str(cl.get(fk) or ""), f"ancestor/{cl.get('id')}.{fk}")
            )

    if hard_errors:
        raise ValidationError(hard_errors)

    report = {
        "ok": True,
        "strictRepo": strict_repo,
        "errors": [],
        "warnings": warnings,
        "repoAuditFindings": repo_findings,
        "checkedFiles": checked_files,
        "lakefileRequires": sorted(lakefile_requires),
        "downgradedNodes": downgraded_nodes,
        "unmountedTargets": unmounted_targets,
    }
    return domains, sheet_specs, report
