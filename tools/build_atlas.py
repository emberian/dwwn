#!/usr/bin/env python3
"""
Deterministic Spec- & Code-Derived Interactive Multi-Projection Architecture Atlas Compiler for `dwwn`.

Extracts all normative Markdown specifications (`foundations/*`, `proof-machine/*`,
`machines-and-silicon/*`, `semantic-os/*`, `protocols-and-roadmap/*`), primary-source
archaeology dossiers (`archaeology/*`), and live Lean 4.37+ modules (`Aurora/**/*.lean`,
`Aul4/**/*.lean`, `Aurora.lean`, `Aul4.lean`) directly from disk, validates local Markdown
links, and compiles a 100% offline, zero-external-dependency interactive HTML atlas
(`atlas/index.html`).

Usage:
    python3 tools/build_atlas.py                  # generate atlas/index.html
    python3 tools/build_atlas.py --check          # verify atlas/index.html is up-to-date (CI gate)
    python3 tools/build_atlas.py --root DIR --out FILE
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple

NORMATIVE_DIRS: Tuple[str, ...] = (
    "foundations",
    "proof-machine",
    "machines-and-silicon",
    "semantic-os",
    "protocols-and-roadmap",
)
ARCHAEOLOGY_DIR = "archaeology"
LEAN_ROOT_DIRS: Tuple[str, ...] = ("Aurora", "Aul4")
LEAN_ROOT_FILES: Tuple[str, ...] = ("Aurora.lean", "Aul4.lean")

FOLDER_DEFAULT_STRATUM: Dict[str, str] = {
    "foundations": "L1",
    "proof-machine": "L2",
    "machines-and-silicon": "L3",
    "semantic-os": "L4",
    "protocols-and-roadmap": "L5",
    "archaeology": "ARCH",
}

STRATUM_RANK: Dict[str, int] = {
    "ARCH": 0,
    "L0": 1,
    "L1": 2,
    "L2": 3,
    "L3": 3,
    "L4": 4,
    "L5": 5,
}

STRATUM_LABELS: Dict[str, Dict[str, str]] = {
    "L5": {
        "name": "L5 — Cryptography, Verifiable AI & Protocols",
        "short": "L5 Protocols & AI",
        "desc": "Oblivious naming, PQ encryption profiles, shielded vaults, 3-gear zkML, RNS Matrix-FHE, and CommonsMind.",
    },
    "L4": {
        "name": "L4 — The Semantic Operating System",
        "short": "L4 Semantic OS",
        "desc": "SemVm, ZkAurora, MetaBushel ratchets, 16-ary Umem, seL4-RT budgets, Soonvars, Anchorcalls, and Grove live books.",
    },
    "L3": {
        "name": "L3 — Machines, Binary TV, Silicon & aul4",
        "short": "L3 Machines & aul4",
        "desc": "Two-stage Sail/Svm/Jaune ISA lifters, AuroraIslaris binary TV, CIRCT RTL, ZNS storage, and aul4 cross-arch microkernel.",
    },
    "L2": {
        "name": "L2 — The Unified Proof Machine",
        "short": "L2 Proof Machine",
        "desc": "Aff_M free affine programs, Read-Once MBPs, prefix-causal SplitRed, VEIL hiding, 4 parametric algebras, and 6-target receivers.",
    },
    "L1": {
        "name": "L1 — Substructural Memory, Staging, Polygraphs & Hypermechanization",
        "short": "L1 Hypermechanization",
        "desc": "6-point SkewRig, (Phi ; Delta) bunched Umem, 2LTT staging, SlottedEgglog, Pres squares, UC agility, and OPLSS engines.",
    },
    "L0": {
        "name": "L0 — Polarized Adjoint Core & Constructivity Gates",
        "short": "L0 AuroraCore",
        "desc": "4-mode (L <-> K) < M0 < G lattice, valence-typed ABT(KernelOp), 64-bit CamSummary64 fast-filters, and NoScar gates.",
    },
    "ARCH": {
        "name": "Primary-Source Archaeology & Metatheory Dossiers",
        "short": "Archaeology",
        "desc": "Forensic audits across 15+ ancestor repositories, anti-collage generalizations, OPLSS designs, and review reconciliation.",
    },
}

SEAM_PATTERNS: Dict[str, List[str]] = {
    "cut-pbq": [
        r"<P\s*\|\s*B\s*\|\s*Q>",
        r"freezeCutDA",
        r"CoReceipt",
        r"System D",
        r"let_cell",
        r"let_virt",
        r"let_share",
        r"Cut\(",
        r"SysDPolarity",
        r"calDual",
    ],
    "mbp-layout": [
        r"\bMBP\b",
        r"Matrix Branching Program",
        r"evalMleFast",
        r"evalUnaryMleFast",
        r"prefixLtMbp",
        r"xorDisplaceMbp",
        r"jaggedIntervalMbp",
        r"LinearWiring",
        r"Hankel",
    ],
    "codeword-48b": [
        r"Codeword-IS-Storage",
        r"rt_Umem",
        r"TensorZoda",
        r"Digest48",
        r"roShoutPage",
        r"roSensory",
        r"Veiled",
        r"ZNS",
    ],
    "dna-cam-orn": [
        r"AuroraCAM",
        r"CamSummary64",
        r"\bABT\b",
        r"KernelOp",
        r"GIDesc",
        r"Orn₀",
        r"BunchedUmem",
        r"UmemView",
    ],
    "aul4-sail": [
        r"\baul4\b",
        r"\bAul4\b",
        r"KernelFeatures",
        r"RadixWalkSpec",
        r"walkTwoStage",
        r"hoisted_twostage_tlb_sound",
        r"AuroraIslaris",
        r"Sail",
    ],
}

SALIENT_ANCHOR_RE = re.compile(
    r"^(?:Aurora[A-Za-z0-9_.]*|Aul4[A-Za-z0-9_.]*|FIPGrade|SkewRig|GIDesc|CoDesc|Orn₀|"
    r"ABT|KernelOp|CamSummary64|UmemView|SplitView|pcmCore|MBP|UnaryLayer|Aff_M|"
    r"SplitRed|Recv|RbrGhost|Pres|JudgeSpec|CostVector|MDACospan|SlottedCert3|"
    r"BiCTree|SpatialKey|evalLi|Choreo|ProtocolTag|SemVm|ZkAurora|MetaBushel|"
    r"Soonvar|SoonSlot|CoReceipt|TensorZoda|JointOpening|CycleSound|KernelFeatures|"
    r"RadixWalkSpec|walkTwoStage|hoisted_twostage_tlb_sound|CommonsMind|Grove|"
    r"#verify_constructive|#assert_no_symbol|#assert_no_scar|<P \| B \| Q>|"
    r"Codeword-IS-Storage|[a-z][A-Za-z0-9_]*_(?:sound|eq|iff|valid|inv|bypass|lock|frames)[A-Za-z0-9_]*)$"
)

MD_LINK_RE = re.compile(r"\[([^\]]+)\]\(([^)]+)\)")
BACKTICK_RE = re.compile(r"`([^`\n]{2,90})`")


def strip_code_and_math_for_links(line: str) -> str:
    """Remove inline `code` and $math$ / $$math$$ spans before scanning for Markdown links."""
    s = re.sub(r"`[^`]*`", " ", line)
    s = re.sub(r"\$\$[^$]*\$\$", " ", s)
    s = re.sub(r"\$[^$]*\$", " ", s)
    return s


def clean_heading_text(raw: str) -> str:
    text = raw.strip()
    text = re.sub(r"\s+#+$", "", text)
    return text


def slugify(text: str) -> str:
    s = re.sub(r"[`*_~]", "", text.lower())
    s = re.sub(r"[^a-z0-9]+", "-", s).strip("-")
    return s or "section"


def detect_seams(text: str) -> List[str]:
    found: List[str] = []
    for seam_id, patterns in SEAM_PATTERNS.items():
        for pat in patterns:
            if re.search(pat, text):
                found.append(seam_id)
                break
    return found


def resolve_local_md_link(
    src_file: Path, root: Path, raw_target: str, pending_out: Optional[Path] = None
) -> Tuple[Optional[str], Optional[str]]:
    """Return (repo_rel_target, error_msg_if_broken)."""
    target = raw_target.strip()
    if not target or target.startswith(("#", "http://", "https://", "mailto:", "dregg://")):
        return None, None
    if target.startswith("<") and target.endswith(">"):
        return None, None
    path_part = target.split("#", 1)[0].strip()
    if not path_part:
        return None, None
    candidate = (src_file.parent / path_part).resolve()
    try:
        rel = candidate.relative_to(root.resolve()).as_posix()
    except ValueError:
        return None, f"{src_file.relative_to(root)}: link escapes repository root: {raw_target}"
    if not candidate.exists() and (pending_out is None or candidate != pending_out.resolve()):
        return None, f"{src_file.relative_to(root)}: broken relative link -> {raw_target} (expected {rel})"
    return rel, None


def parse_markdown_tables(lines: List[str]) -> List[Dict[str, Any]]:
    tables: List[Dict[str, Any]] = []
    in_fence = False
    cur_section = "Overview"
    i = 0
    n = len(lines)
    while i < n:
        stripped = lines[i].strip()
        if stripped.startswith("```") or stripped.startswith("~~~"):
            in_fence = not in_fence
            i += 1
            continue
        if not in_fence:
            m_sec = re.match(r"^(#{1,3})\s+(.+)$", stripped)
            if m_sec:
                cur_section = clean_heading_text(m_sec.group(2))
            if (
                "|" in stripped
                and stripped.startswith("|")
                and i + 1 < n
                and re.match(r"^\|\s*:?-{2,}:?\s*(\|\s*:?-{2,}:?\s*)+\|?$", lines[i + 1].strip())
            ):
                header_cells = [c.strip() for c in stripped.strip("|").split("|")]
                start_line = i + 1
                i += 2
                rows: List[List[str]] = []
                while i < n and lines[i].strip().startswith("|"):
                    row_cells = [c.strip() for c in lines[i].strip().strip("|").split("|")]
                    rows.append(row_cells)
                    i += 1
                preview = [
                    [re.sub(r"<br\s*/?>", " / ", c)[:110] for c in r[:5]]
                    for r in rows[:4]
                ]
                tables.append(
                    {
                        "section": cur_section,
                        "line": start_line,
                        "headers": [h[:60] for h in header_cells[:5]],
                        "rowCount": len(rows),
                        "previewRows": preview,
                    }
                )
                continue
        i += 1
    return tables


def parse_markdown_file(
    md_path: Path, root: Path, pending_out: Optional[Path] = None
) -> Tuple[Dict[str, Any], List[str]]:
    rel_path = md_path.relative_to(root).as_posix()
    text = md_path.read_text(encoding="utf-8")
    lines = text.splitlines()
    folder = md_path.parent.relative_to(root).as_posix()
    if folder == ".":
        folder = "root"

    kind = (
        "archaeology"
        if folder == ARCHAEOLOGY_DIR
        else ("normative" if folder in NORMATIVE_DIRS else "index")
    )

    title = md_path.stem
    for line in lines:
        if line.startswith("# "):
            title = clean_heading_text(line[2:])
            break

    position_text = ""
    connects_raw_links: List[str] = []
    errors: List[str] = []

    for line in lines[:25]:
        m_pos = re.match(r"^\*\*(?:Position in stack|Scope):\*\*\s*(.+)$", line.strip())
        if m_pos and not position_text:
            position_text = m_pos.group(1).strip()
        m_conn = re.match(r"^\*\*Connects to:\*\*\s*(.+)$", line.strip())
        if m_conn:
            for _lbl, tgt in MD_LINK_RE.findall(m_conn.group(1)):
                resolved, err = resolve_local_md_link(md_path, root, tgt, pending_out)
                if err:
                    errors.append(err)
                elif resolved and resolved not in connects_raw_links:
                    connects_raw_links.append(resolved)

    # Extract stratum tags from `**Position in stack:**`
    pos_strata = re.findall(r"`(L[0-5][a-z]?)`", position_text)
    num_prefix_match = re.match(r"^(\d+)-", md_path.name)
    file_num = int(num_prefix_match.group(1)) if num_prefix_match else 0

    if kind == "archaeology":
        stratum = "ARCH"
        sub_stratum = f"A{file_num:02d}" if file_num else "ARCH"
    elif kind == "normative":
        if pos_strata:
            sub_stratum = pos_strata[0]
            stratum = sub_stratum[:2]
        elif folder == "foundations" and file_num == 1:
            stratum = "L0"
            sub_stratum = "L0"
        else:
            stratum = FOLDER_DEFAULT_STRATUM.get(folder, "L1")
            suffix = chr(ord("a") + max(0, file_num - 1)) if file_num else ""
            sub_stratum = f"{stratum}{suffix}"
    else:
        stratum = "INDEX"
        sub_stratum = "ROOT"

    # Parse sections and all inline relative links outside fenced code blocks
    sections: List[Dict[str, Any]] = []
    inline_links: List[str] = []
    in_fence = False
    for idx, line in enumerate(lines, start=1):
        stripped = line.strip()
        if stripped.startswith("```") or stripped.startswith("~~~"):
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        m_h = re.match(r"^(#{2,3})\s+(.+)$", stripped)
        if m_h:
            sec_title = clean_heading_text(m_h.group(2))
            sections.append(
                {
                    "level": len(m_h.group(1)),
                    "title": sec_title,
                    "line": idx,
                    "slug": slugify(sec_title),
                }
            )
        for _lbl, tgt in MD_LINK_RE.findall(strip_code_and_math_for_links(line)):
            resolved, err = resolve_local_md_link(md_path, root, tgt, pending_out)
            if err:
                errors.append(err)
            elif resolved and resolved != rel_path and resolved not in inline_links:
                inline_links.append(resolved)

    tables = parse_markdown_tables(lines)

    # Extract backticked tokens for anchors and Lean cross-linking
    raw_tokens = BACKTICK_RE.findall(text)
    token_set: Set[str] = set()
    anchors: List[str] = []
    for tok in raw_tokens:
        cleaned = tok.strip()
        token_set.add(cleaned)
        # Also split qualified identifiers like `Aurora.Core.FIPGrade.closure_lock`
        if "." in cleaned and not cleaned.endswith(".md"):
            parts = cleaned.split(".")
            if len(parts[-1]) >= 4:
                token_set.add(parts[-1])
        if SALIENT_ANCHOR_RE.match(cleaned) and cleaned not in anchors:
            anchors.append(cleaned)

    seams = detect_seams(text)
    clean_summary = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", position_text)
    clean_summary = re.sub(r"\*\*([^*]+)\*\*", r"\1", clean_summary).strip()
    if not clean_summary:
        # Fallback to first non-empty prose paragraph
        for line in lines[1:25]:
            s = line.strip()
            if s and not s.startswith(("#", "---", ">", "|", "**Connects")):
                clean_summary = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", s)
                break

    doc_record: Dict[str, Any] = {
        "id": f"doc:{rel_path}",
        "relPath": rel_path,
        "kind": kind,
        "folder": folder,
        "fileNum": file_num,
        "title": title,
        "stratum": stratum,
        "subStratum": sub_stratum,
        "posStrata": pos_strata,
        "summary": clean_summary[:360],
        "lines": len(lines),
        "bytes": len(text.encode("utf-8")),
        "words": len(text.split()),
        "connectsTo": connects_raw_links,
        "inlineLinks": inline_links,
        "sections": sections,
        "tableCount": len(tables),
        "tables": tables,
        "anchors": anchors[:18],
        "seams": seams,
        "_tokenSet": token_set,
    }
    return doc_record, errors


def strip_lean_comments_keep_lines(text: str) -> Tuple[List[str], str, List[Tuple[int, int, str]]]:
    """
    Parse Lean source, returning:
      - code_lines: 1-indexed list (0-based array) of code with comments/strings blanked out,
      - module_doc: first `/-! ... -/` block text,
      - doc_blocks: list of (start_line, end_line, doc_text) for `/-- ... -/` docstrings.
    """
    n = len(text)
    i = 0
    line_no = 1
    depth = 0
    in_string = False
    in_line_comment = False
    out_chars: List[str] = []

    module_doc = ""
    doc_blocks: List[Tuple[int, int, str]] = []
    cur_block_kind: Optional[str] = None
    cur_block_start = 1
    cur_block_chars: List[str] = []

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if ch == "\n":
            if depth > 0 and cur_block_kind is not None:
                cur_block_chars.append("\n")
            in_line_comment = False
            out_chars.append("\n")
            line_no += 1
            i += 1
            continue

        if in_line_comment:
            out_chars.append(" ")
            i += 1
            continue

        if depth > 0:
            if ch == "/" and nxt == "-":
                if cur_block_kind is not None:
                    cur_block_chars.append("/-")
                depth += 1
                out_chars.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                depth -= 1
                out_chars.append("  ")
                i += 2
                if depth == 0 and cur_block_kind is not None:
                    raw_doc = "".join(cur_block_chars).strip()
                    if cur_block_kind == "module" and not module_doc:
                        module_doc = raw_doc
                    elif cur_block_kind == "decl":
                        doc_blocks.append((cur_block_start, line_no, raw_doc))
                    cur_block_kind = None
                    cur_block_chars = []
                elif cur_block_kind is not None:
                    cur_block_chars.append("-/")
                continue
            if cur_block_kind is not None:
                cur_block_chars.append(ch)
            out_chars.append(" ")
            i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out_chars.append("  ")
                if nxt == "\n":
                    line_no += 1
                i += 2
                continue
            if ch == '"':
                in_string = False
            out_chars.append(" ")
            i += 1
            continue

        # Normal code state
        if ch == "-" and nxt == "-":
            in_line_comment = True
            out_chars.append("  ")
            i += 2
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            third = text[i + 2] if i + 2 < n else ""
            fourth = text[i + 3] if i + 3 < n else ""
            cur_block_start = line_no
            cur_block_chars = []
            if third == "!" and fourth != "/":
                cur_block_kind = "module"
                out_chars.append("   ")
                i += 3
            elif third == "-" and fourth != "/":
                cur_block_kind = "decl"
                out_chars.append("   ")
                i += 3
            else:
                cur_block_kind = None
                out_chars.append("  ")
                i += 2
            continue
        if ch == '"':
            in_string = True
            out_chars.append(" ")
            i += 1
            continue

        out_chars.append(ch)
        i += 1

    code_text = "".join(out_chars)
    return code_text.splitlines(), module_doc, doc_blocks


def infer_lean_stratum(module_name: str) -> Tuple[str, str]:
    if module_name.startswith("Aurora.Gate"):
        return "L0", "L0"
    if module_name in ("Aurora.Core.ModesAndGrades", "Aurora.Core.ABTAndCAM"):
        return "L0", "L0"
    if module_name.startswith("Aurora.Core"):
        return "L1", "L1a"
    if module_name.startswith("Aurora.Proof"):
        if "Pres" in module_name or "Poly" in module_name:
            return "L1", "L1c"
        if "MBP" in module_name:
            return "L2", "L2a"
        return "L2", "L2b"
    if module_name.startswith("Aul4"):
        return "L3", "L3d"
    if module_name.startswith("Aurora.Machine"):
        return "L3", "L3a"
    if module_name.startswith("Aurora.OS"):
        return "L4", "L4a"
    if module_name.startswith("Aurora.Protocol"):
        return "L5", "L5a"
    return "L0", "L0"


def parse_lean_file(lean_path: Path, root: Path) -> Dict[str, Any]:
    rel_path = lean_path.relative_to(root).as_posix()
    module_name = rel_path[:-5].replace("/", ".")
    raw_text = lean_path.read_text(encoding="utf-8")
    raw_lines = raw_text.splitlines()
    code_lines, module_doc, doc_blocks = strip_lean_comments_keep_lines(raw_text)

    doc_by_end_line: Dict[int, str] = {}
    for _start_l, end_l, doc_txt in doc_blocks:
        doc_by_end_line[end_l] = doc_txt

    # Title and summary from module docstring
    mod_title = module_name
    mod_summary = ""
    if module_doc:
        doc_lines = [ln.strip() for ln in module_doc.splitlines()]
        for idx, ln in enumerate(doc_lines):
            if ln.startswith("# "):
                mod_title = clean_heading_text(ln[2:])
                rest = [x for x in doc_lines[idx + 1 :] if x and not x.startswith("#")]
                if rest:
                    mod_summary = " ".join(rest[:3])[:340]
                break
        if not mod_summary:
            non_empty = [x for x in doc_lines if x]
            mod_summary = " ".join(non_empty[:3])[:340]

    imports: List[str] = []
    for cl in code_lines:
        m_imp = re.match(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+([A-Za-z0-9_.]+)", cl)
        if m_imp:
            imp_name = m_imp.group(1)
            if imp_name not in imports:
                imports.append(imp_name)

    # Parse `#verify_constructive` and `#assert_no_symbol` / `#assert_no_scar` gates
    constructive_gates: List[str] = []
    no_symbol_gates: List[Dict[str, Any]] = []
    guard_msgs_active = False

    idx = 0
    total_lines = len(code_lines)
    while idx < total_lines:
        cl = code_lines[idx].strip()
        if not cl:
            idx += 1
            continue
        if cl.startswith("#guard_msgs"):
            guard_msgs_active = True
            idx += 1
            continue
        if cl.startswith("#verify_constructive"):
            tail_tokens: List[str] = cl[len("#verify_constructive") :].split()
            j = idx + 1
            while j < total_lines:
                nxt_cl = code_lines[j]
                nxt_strip = nxt_cl.strip()
                if not nxt_strip:
                    break
                if re.match(r"^(?:[A-Za-z_][A-Za-z0-9_'.]*\s*)+$", nxt_strip) and (
                    nxt_cl.startswith(" ") or not tail_tokens
                ):
                    if re.match(
                        r"^(?:theorem|def|abbrev|structure|inductive|class|namespace|section|end|public|private|mutual|#)\b",
                        nxt_strip,
                    ):
                        break
                    tail_tokens.extend(nxt_strip.split())
                    j += 1
                else:
                    break
            if not guard_msgs_active:
                for tok in tail_tokens:
                    if tok not in constructive_gates:
                        constructive_gates.append(tok)
            guard_msgs_active = False
            idx = j
            continue

        m_nosym = re.match(r"^#(?:assert_no_symbol|assert_no_scar)\s+([A-Za-z0-9_'.]+)\s+in\b(.*)$", cl)
        if m_nosym:
            forbidden = m_nosym.group(1)
            targets = m_nosym.group(2).split()
            j = idx + 1
            while j < total_lines:
                nxt_cl = code_lines[j]
                nxt_strip = nxt_cl.strip()
                if not nxt_strip:
                    break
                if nxt_cl.startswith(" ") and not nxt_strip.startswith("#"):
                    if re.match(
                        r"^(?:theorem|def|abbrev|structure|inductive|class|namespace|section|end|public|private|mutual)\b",
                        nxt_strip,
                    ):
                        break
                    targets.extend(nxt_strip.split())
                    j += 1
                else:
                    break
            if not guard_msgs_active:
                no_symbol_gates.append({"forbidden": forbidden, "targets": targets})
            guard_msgs_active = False
            idx = j
            continue

        if not cl.startswith("#"):
            guard_msgs_active = False
        idx += 1

    constructive_set: Set[str] = set(constructive_gates)
    constructive_short_set: Set[str] = {g.split(".")[-1] for g in constructive_gates}

    # Track namespaces/sections and declarations
    scope_stack: List[Tuple[str, str]] = []  # ("ns" | "sec", name)
    declarations: List[Dict[str, Any]] = []
    pending_expose = False
    pending_private = False

    decl_re = re.compile(
        r"^\s*(?:(@\[[^\]]*\]\s*)*)"
        r"(?:(private|protected|public|noncomputable|partial|unsafe)\s+)*"
        r"(inductive|structure|class|def|abbrev|theorem|syntax)\b\s*(.*)$"
    )

    for line_idx, cl in enumerate(code_lines, start=1):
        stripped = cl.strip()
        if not stripped:
            continue

        # Track standalone attribute lines like `@[expose]`
        if re.match(r"^@\[[^\]]+\]$", stripped):
            if "expose" in stripped:
                pending_expose = True
            continue

        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_'.]+)\s*$", stripped)
        if m_ns:
            scope_stack.append(("ns", m_ns.group(1)))
            pending_expose = False
            continue

        m_sec = re.match(r"^(?:public\s+)?(?:meta\s+)?section(?:\s+([A-Za-z0-9_'.]+))?\s*$", stripped)
        if m_sec:
            sec_name = m_sec.group(1) or ""
            scope_stack.append(("sec", sec_name))
            pending_expose = False
            continue

        m_end = re.match(r"^end(?:\s+([A-Za-z0-9_'.]+))?\s*$", stripped)
        if m_end:
            end_name = m_end.group(1) or ""
            if scope_stack:
                if end_name:
                    # Pop until matching scope name
                    for k in range(len(scope_stack) - 1, -1, -1):
                        if scope_stack[k][1] == end_name:
                            scope_stack = scope_stack[:k]
                            break
                else:
                    scope_stack.pop()
            pending_expose = False
            continue

        m_decl = decl_re.match(cl)
        if m_decl:
            attrs = m_decl.group(1) or ""
            vis_kw = m_decl.group(2) or ""
            kind = m_decl.group(3)
            rest = m_decl.group(4).strip()

            name = ""
            if kind == "syntax":
                m_syn = re.search(r"\(name\s*:=\s*([A-Za-z0-9_']+)\)", rest)
                name = m_syn.group(1) if m_syn else "syntaxRule"
            else:
                # Skip optional universe parameters `{u v}` right after keyword if any
                rest_clean = re.sub(r"^\{[^}]*\}\s*", "", rest)
                m_nm = re.match(r"^([A-Za-z_][A-Za-z0-9_'.]*)", rest_clean)
                if m_nm:
                    name = m_nm.group(1)

            if not name:
                pending_expose = False
                continue

            ns_parts = [nm for kind_s, nm in scope_stack if kind_s == "ns" and nm]
            ns_prefix = ".".join(ns_parts)
            full_name = f"{ns_prefix}.{name}" if ns_prefix else name

            is_exposed = ("expose" in attrs) or pending_expose
            is_private = (vis_kw == "private") or pending_private or any(
                nm == "GateSelfTests" for _, nm in scope_stack
            )
            visibility = "private" if is_private else ("exposed" if is_exposed else "public")
            pending_expose = False
            pending_private = False

            # Preceding docstring within 1-3 lines above
            doc_txt = ""
            for back in range(1, 4):
                if (line_idx - back) in doc_by_end_line:
                    doc_txt = doc_by_end_line[line_idx - back]
                    break
            doc_clean = " ".join(ln.strip() for ln in doc_txt.splitlines() if ln.strip())[:280]

            # Compact signature preview from raw_lines
            sig_chunks: List[str] = []
            for k in range(line_idx - 1, min(len(raw_lines), line_idx + 4)):
                rl = raw_lines[k].strip()
                if not rl:
                    break
                sig_chunks.append(rl)
                if ":=" in rl or rl.endswith("where") or " where " in rl:
                    break
            sig_preview = " ".join(sig_chunks)
            if ":=" in sig_preview and kind in ("theorem", "def", "abbrev"):
                sig_preview = sig_preview.split(":=", 1)[0].strip()
            elif sig_preview.endswith("where"):
                sig_preview = sig_preview[:-5].strip()
            sig_preview = sig_preview[:200]

            is_verified = (
                full_name in constructive_set
                or (not is_private and name in constructive_short_set and any(
                    g.endswith(f".{name}") or g == name for g in constructive_gates
                ))
            )

            declarations.append(
                {
                    "kind": kind,
                    "name": name,
                    "fullName": full_name,
                    "line": line_idx,
                    "visibility": visibility,
                    "signature": sig_preview,
                    "doc": doc_clean,
                    "verifiedConstructive": is_verified,
                }
            )

    # Detect real code-level `sorry` tokens
    sorry_lines: List[int] = []
    for line_idx, cl in enumerate(code_lines, start=1):
        if re.search(r"\bsorry\b", cl):
            sorry_lines.append(line_idx)

    stratum, sub_stratum = infer_lean_stratum(module_name)
    seams = detect_seams(raw_text)

    pub_decls = [d for d in declarations if d["visibility"] != "private"]
    thm_count = sum(1 for d in pub_decls if d["kind"] == "theorem")
    verified_count = sum(1 for d in declarations if d["verifiedConstructive"])

    return {
        "id": f"lean:{module_name}",
        "moduleName": module_name,
        "relPath": rel_path,
        "stratum": stratum,
        "subStratum": sub_stratum,
        "title": mod_title,
        "summary": mod_summary,
        "lines": len(raw_lines),
        "bytes": len(raw_text.encode("utf-8")),
        "imports": imports,
        "declarations": declarations,
        "publicDeclCount": len(pub_decls),
        "theoremCount": thm_count,
        "verifiedCount": verified_count,
        "constructiveGates": constructive_gates,
        "noSymbolGates": no_symbol_gates,
        "sorryLines": sorry_lines,
        "seams": seams,
    }


def doc_sort_key(doc: Dict[str, Any]) -> Tuple[int, str, int, str]:
    s_rank = STRATUM_RANK.get(doc["stratum"], 9)
    return (s_rank, doc["subStratum"], doc["fileNum"], doc["relPath"])


def build_repository_model(
    root: Path, pending_out: Optional[Path] = None
) -> Tuple[Dict[str, Any], List[str]]:
    errors: List[str] = []
    source_hasher = hashlib.sha256()

    # 1. Discover Markdown files
    md_files: List[Path] = []
    readme_path = root / "README.md"
    if readme_path.exists():
        md_files.append(readme_path)
    for folder in (*NORMATIVE_DIRS, ARCHAEOLOGY_DIR):
        dir_p = root / folder
        if dir_p.is_dir():
            md_files.extend(sorted(dir_p.glob("*.md")))

    docs: List[Dict[str, Any]] = []
    for mp in sorted(md_files, key=lambda p: p.relative_to(root).as_posix()):
        rel = mp.relative_to(root).as_posix()
        raw_bytes = mp.read_bytes()
        source_hasher.update(rel.encode("utf-8") + b"\0" + raw_bytes + b"\0")
        doc, errs = parse_markdown_file(mp, root, pending_out)
        docs.append(doc)
        errors.extend(errs)

    # 2. Discover live Lean 4.37+ modules
    lean_paths: List[Path] = []
    for rf in LEAN_ROOT_FILES:
        rp = root / rf
        if rp.is_file():
            lean_paths.append(rp)
    for ldir in LEAN_ROOT_DIRS:
        dp = root / ldir
        if dp.is_dir():
            lean_paths.extend(sorted(dp.rglob("*.lean")))

    lean_modules: List[Dict[str, Any]] = []
    seen_lean: Set[str] = set()
    for lp in sorted(lean_paths, key=lambda p: p.relative_to(root).as_posix()):
        rel = lp.relative_to(root).as_posix()
        if rel in seen_lean or "/.lake/" in rel:
            continue
        seen_lean.add(rel)
        raw_bytes = lp.read_bytes()
        source_hasher.update(rel.encode("utf-8") + b"\0" + raw_bytes + b"\0")
        lean_modules.append(parse_lean_file(lp, root))

    source_digest = source_hasher.hexdigest()[:12]

    docs_by_path: Dict[str, Dict[str, Any]] = {d["relPath"]: d for d in docs}
    lean_by_mod: Dict[str, Dict[str, Any]] = {m["moduleName"]: m for m in lean_modules}

    # 3. Automatic cross-linking between live Lean modules and Markdown specifications
    # Uses exact backticked identifier & concept overlap plus stratum proximity.
    GENERIC_DECL_STOPWORDS: Set[str] = {
        "add", "mul", "sub", "eval", "step", "init", "run", "check", "sound",
        "arity", "words", "forget", "rename", "subst", "valence", "capabilities",
    }

    for mod in lean_modules:
        mod_short = mod["moduleName"].split(".")[-1]
        pub_names = {
            d["name"]
            for d in mod["declarations"]
            if d["visibility"] != "private"
            and len(d["name"]) >= 5
            and d["name"] not in GENERIC_DECL_STOPWORDS
        }
        pub_full_names = {
            d["fullName"]
            for d in mod["declarations"]
            if d["visibility"] != "private"
        }
        matched_docs: List[Tuple[int, str, List[str]]] = []

        for doc in docs:
            if doc["kind"] == "index":
                continue
            toks: Set[str] = doc["_tokenSet"]
            hits: List[str] = []
            score = 0

            if mod["moduleName"] in toks or mod["relPath"] in toks:
                score += 8
                hits.append(mod["moduleName"])
            if len(mod_short) >= 3 and mod_short in toks:
                score += 4
                hits.append(mod_short)
            for fn in sorted(pub_full_names):
                if fn in toks:
                    score += 5
                    hits.append(fn)
            for sn in sorted(pub_names):
                if sn in toks:
                    score += 2
                    if sn not in hits:
                        hits.append(sn)
            for gate_cmd in ("#verify_constructive", "#assert_no_symbol", "#assert_no_scar"):
                if mod["moduleName"].endswith("NoScar") and gate_cmd in toks:
                    score += 4
                    if gate_cmd not in hits:
                        hits.append(gate_cmd)

            # Boost when module stratum matches normative chapter stratum
            if doc["kind"] == "normative" and doc["stratum"] == mod["stratum"] and score > 0:
                score += 5

            if score >= 4:
                matched_docs.append((score, doc["relPath"], hits[:6]))

        matched_docs.sort(key=lambda item: (-item[0], item[1]))
        mod["governedByDocs"] = [
            {"relPath": rp, "score": sc, "matchedAnchors": h}
            for sc, rp, h in matched_docs[:6]
        ]

    # Populate reverse links & derive live chapter implementation status
    for doc in docs:
        linked_mods: List[Dict[str, Any]] = []
        primary_mods: List[str] = []
        for mod in lean_modules:
            for g in mod["governedByDocs"]:
                if g["relPath"] == doc["relPath"]:
                    is_primary = (doc["stratum"] == mod["stratum"]) or (g["score"] >= 9)
                    linked_mods.append(
                        {
                            "moduleName": mod["moduleName"],
                            "relPath": mod["relPath"],
                            "lines": mod["lines"],
                            "theoremCount": mod["theoremCount"],
                            "verifiedCount": mod["verifiedCount"],
                            "primary": is_primary,
                            "matchedAnchors": g["matchedAnchors"],
                        }
                    )
                    if is_primary:
                        primary_mods.append(mod["moduleName"])

        # Count archaeology backing links (both outgoing to archaeology/ and incoming from archaeology/)
        arch_backing: Set[str] = set()
        for tgt in doc["connectsTo"] + doc["inlineLinks"]:
            if tgt.startswith("archaeology/"):
                arch_backing.add(tgt)
        for other in docs:
            if other["kind"] == "archaeology" and (
                doc["relPath"] in other["connectsTo"] or doc["relPath"] in other["inlineLinks"]
            ):
                arch_backing.add(other["relPath"])

        doc["linkedLeanModules"] = linked_mods
        doc["archBacking"] = sorted(arch_backing)
        doc["mechanizedLeanLoc"] = sum(m["lines"] for m in linked_mods if m["primary"])
        doc["mechanizedTheorems"] = sum(m["theoremCount"] for m in linked_mods if m["primary"])

        if doc["kind"] == "archaeology":
            doc["status"] = "Primary-Source Dossier"
        elif doc["kind"] == "index":
            doc["status"] = "Master Map"
        elif primary_mods:
            doc["status"] = "Mechanized in Lean 4.37.1"
        elif arch_backing:
            doc["status"] = "Archaeology Backed"
        else:
            doc["status"] = "Specified"

    # 4. Build unified cycle-free Depsgraph nodes & directed prerequisite -> consumer edges
    norm_and_arch = [d for d in docs if d["kind"] in ("normative", "archaeology")]
    norm_and_arch.sort(key=doc_sort_key)

    node_order_rank: Dict[str, Tuple[int, int, str]] = {}
    for d in norm_and_arch:
        s_rank = STRATUM_RANK.get(d["stratum"], 1)
        # Within L2 vs L3, keep both at rank 3; within same folder, order by fileNum
        sub_ord = d["fileNum"]
        if d["folder"] == "foundations" and d["stratum"] == "L1":
            sub_ord = d["fileNum"]
        node_order_rank[d["id"]] = (s_rank, sub_ord, d["relPath"])

    for m in lean_modules:
        s_rank = STRATUM_RANK.get(m["stratum"], 1)
        # Place Lean modules right below/beside the spec chapters they mechanize
        sub_ord = 0 if m["moduleName"].endswith("NoScar") else 1
        node_order_rank[m["id"]] = (s_rank, sub_ord, m["moduleName"])

    edges_map: Dict[Tuple[str, str], Dict[str, Any]] = {}

    def add_edge(src: str, dst: str, kind: str, seams: List[str]) -> None:
        if src == dst:
            return
        key = (src, dst)
        if key not in edges_map:
            edges_map[key] = {"source": src, "target": dst, "kind": kind, "seams": sorted(set(seams))}
        else:
            merged = set(edges_map[key]["seams"]) | set(seams)
            edges_map[key]["seams"] = sorted(merged)

    # 4a. Spec <-> Spec edges oriented strictly from prerequisite (lower rank) to consumer (higher rank)
    for d in norm_and_arch:
        all_targets = list(dict.fromkeys(d["connectsTo"] + d["inlineLinks"]))
        for tgt_rel in all_targets:
            tgt_doc = docs_by_path.get(tgt_rel)
            if not tgt_doc or tgt_doc["kind"] not in ("normative", "archaeology"):
                continue
            a_id = d["id"]
            b_id = tgt_doc["id"]
            ra = node_order_rank[a_id]
            rb = node_order_rank[b_id]
            shared_seams = sorted(set(d["seams"]) & set(tgt_doc["seams"]))
            edge_kind = "arch-backs" if (d["kind"] == "archaeology" or tgt_doc["kind"] == "archaeology") else "spec-flow"
            if ra < rb:
                add_edge(a_id, b_id, edge_kind, shared_seams)
            elif rb < ra:
                add_edge(b_id, a_id, edge_kind, shared_seams)

    # 4b. Lean import edges (`imported -> importer`)
    for m in lean_modules:
        for imp in m["imports"]:
            if imp in lean_by_mod:
                imp_mod = lean_by_mod[imp]
                shared_seams = sorted(set(m["seams"]) & set(imp_mod["seams"]))
                add_edge(imp_mod["id"], m["id"], "lean-import", shared_seams)

    # 4c. Lean module -> Primary governed normative chapter (`lean:M -> doc:S`)
    for m in lean_modules:
        for g in m["governedByDocs"]:
            tgt_doc = docs_by_path.get(g["relPath"])
            if not tgt_doc or tgt_doc["kind"] != "normative":
                continue
            is_primary = (tgt_doc["stratum"] == m["stratum"]) or (g["score"] >= 9)
            if is_primary:
                shared_seams = sorted(set(m["seams"]) & set(tgt_doc["seams"]))
                add_edge(m["id"], tgt_doc["id"], "mechanizes", shared_seams)

    edges = sorted(edges_map.values(), key=lambda e: (e["source"], e["target"]))

    # 5. Flagship Release-1 Critical-Path Slices (computed against live repo graph!)
    slice_specs = [
        {
            "id": "slice-a-moe",
            "code": "Slice A",
            "title": "Solana Sub-1.5x 35B-A3B Sparse MoE Verifiable Inference + Settlement",
            "goal": (
                "Prove bit-exact quantized Sparse MoE (MXFP4 + Sable Q/K exponent split + [RRR16] sparse "
                "integer row-checksums + negative-coterm K^- Optic linear pullback) over TensorZoda weight "
                "commitments and settle via a single compiled SBPFv3 receiver on Solana."
            ),
            "docPaths": [
                "foundations/01-polarized-adjoint-core.md",
                "foundations/02-skewrig-fip-and-memory.md",
                "foundations/03-staging-nbe-and-supercompile.md",
                "foundations/06-oplss-hypermechanization-and-lean-monorepo.md",
                "proof-machine/01-aff-programs-and-index-mbps.md",
                "proof-machine/02-oracle-algebra-and-hiding.md",
                "proof-machine/03-multi-algebra-backends.md",
                "proof-machine/04-receivers-recursion-and-chains.md",
                "machines-and-silicon/01-isa-lifting-and-binary-tv.md",
                "machines-and-silicon/05-capability-tcu-and-systolic-codesign.md",
                "semantic-os/03-open-world-soonvars-and-portals.md",
                "protocols-and-roadmap/02-verifiable-confidential-ai-poa.md",
            ],
            "leanPrefixes": ["Aurora.Gate", "Aurora.Core", "Aurora.Proof"],
            "nextUpModules": [
                {
                    "module": "Aurora.Proof.OpticPullback",
                    "stratum": "L2a",
                    "governingDoc": "protocols-and-roadmap/02-verifiable-confidential-ai-poa.md",
                    "deliverable": "Negative-coterm K^- linear-adjoint pullback + MXFP4 (@Prover[Hid] E8M0 scales) & [RRR16] Y = X*A row-checksum rules.",
                },
                {
                    "module": "Aurora.Choreo.ToPublic",
                    "stratum": "L2d",
                    "governingDoc": "proof-machine/04-receivers-recursion-and-chains.md",
                    "deliverable": "Prover-erased C.toPublic algebraic + transcript-shell receiver compiler targeting trjitt Solana SBPFv3.",
                },
                {
                    "module": "Aurora.Proof.TensorZodaWeights",
                    "stratum": "L2c",
                    "governingDoc": "proof-machine/03-multi-algebra-backends.md",
                    "deliverable": "144 B TensorZoda 2D RS model-weight DA root welded to T-batched speculative-prefill WHIR opening.",
                },
            ],
        },
        {
            "id": "slice-b-alpenglow",
            "code": "Slice B",
            "title": "Solana Svm Execution + Alpenglow Finality Light-Client Verifier",
            "goal": (
                "Verify Solana Svm sBPF execution and Alpenglow post-quantum slot-finality certificate "
                "chains via generic Table lifting, canonical GIDesc statement encoding (closing FlatCSound), "
                "and 2^b-key CycleSound recursion into < 10 ms WASM & L1 portal verifiers."
            ),
            "docPaths": [
                "foundations/01-polarized-adjoint-core.md",
                "foundations/02-skewrig-fip-and-memory.md",
                "foundations/04-arrows-refinement-and-judges.md",
                "foundations/06-oplss-hypermechanization-and-lean-monorepo.md",
                "proof-machine/01-aff-programs-and-index-mbps.md",
                "proof-machine/02-oracle-algebra-and-hiding.md",
                "proof-machine/03-multi-algebra-backends.md",
                "proof-machine/04-receivers-recursion-and-chains.md",
                "machines-and-silicon/01-isa-lifting-and-binary-tv.md",
                "semantic-os/01-panzk-semvm-and-zklean.md",
                "semantic-os/03-open-world-soonvars-and-portals.md",
                "protocols-and-roadmap/01-authmesh-dreggfi-and-onion.md",
            ],
            "leanPrefixes": ["Aurora.Gate", "Aurora.Core", "Aurora.Proof"],
            "nextUpModules": [
                {
                    "module": "Aurora.Machine.SvmTable",
                    "stratum": "L3a",
                    "governingDoc": "machines-and-silicon/01-isa-lifting-and-binary-tv.md",
                    "deliverable": "Generic Machine/Table instantiation over Svm sBPF step semantics + region-mapped account projection.",
                },
                {
                    "module": "Aurora.Proof.FlatPlanSound",
                    "stratum": "L2b",
                    "governingDoc": "proof-machine/02-oracle-algebra-and-hiding.md",
                    "deliverable": "Canonical GIDesc encodeWords statement codec + Lean jagged placement closing FlatCSound's RunCounted & hplan.",
                },
                {
                    "module": "Aurora.Protocol.AlpenglowChain",
                    "stratum": "L2d",
                    "governingDoc": "proof-machine/04-receivers-recursion-and-chains.md",
                    "deliverable": "2^b-key CycleSound slot-chain accumulator & C.toPublic light-client receiver (WASM128, C99, Jaune EVM).",
                },
            ],
        },
        {
            "id": "slice-c-aul4",
            "code": "Slice C",
            "title": "aul4 Cross-Architecture RV64-HYP Microkernel Binary Verifier",
            "goal": (
                "Certify the feature-parametric aul4 / seL4 RISC-V hypervisor microkernel binary "
                "(including trap-entry assembly, lazy VCPU/FPU residency tokens, and 15x hoisted Sv39 x Sv39x4 "
                "two-stage TLB walks) directly above official Sail RV64IMAC+H semantics via AuroraIslaris."
            ),
            "docPaths": [
                "foundations/01-polarized-adjoint-core.md",
                "foundations/02-skewrig-fip-and-memory.md",
                "foundations/03-staging-nbe-and-supercompile.md",
                "foundations/06-oplss-hypermechanization-and-lean-monorepo.md",
                "proof-machine/01-aff-programs-and-index-mbps.md",
                "proof-machine/02-oracle-algebra-and-hiding.md",
                "machines-and-silicon/01-isa-lifting-and-binary-tv.md",
                "machines-and-silicon/03-tigerstyle-storage-transports-and-rack.md",
                "machines-and-silicon/04-aul4-cross-arch-microkernel.md",
                "semantic-os/02-umem-sel4rt-and-resumptions.md",
            ],
            "leanPrefixes": ["Aurora.Gate", "Aurora.Core", "Aurora.Proof", "Aul4"],
            "nextUpModules": [
                {
                    "module": "Aul4.SailPrivTable",
                    "stratum": "L3a",
                    "governingDoc": "machines-and-silicon/01-isa-lifting-and-binary-tv.md",
                    "deliverable": "RVSDG gamma-mux + parallel-write step datum extending derive_sem to Sail encdec, step, H-ext CSRs, and traps.",
                },
                {
                    "module": "Aul4.IslarisTrapFastpath",
                    "stratum": "L3d",
                    "governingDoc": "machines-and-silicon/04-aul4-cross-arch-microkernel.md",
                    "deliverable": "AuroraLithium evalLi + bv_decide LRAT membership proofs (asm in [[tau]]) for traps_rv64.S, IPC fastpath & lazy VCPU/FPU switch.",
                },
                {
                    "module": "Aul4.HotwireTlbLink",
                    "stratum": "L2a",
                    "governingDoc": "proof-machine/01-aff-programs-and-index-mbps.md",
                    "deliverable": "Block-strided Hotwire PointerLink discharge connecting Aul4.hoisted_twostage_tlb_sound's region LUT to SplitRed receipts.",
                },
            ],
        },
    ]

    slices: List[Dict[str, Any]] = []
    for sp in slice_specs:
        valid_docs: List[str] = []
        for dp in sp["docPaths"]:
            if dp in docs_by_path:
                valid_docs.append(f"doc:{dp}")
        slice_lean_mods = [
            m for m in lean_modules
            if any(m["moduleName"].startswith(pref) for pref in sp["leanPrefixes"])
        ]
        slice_lean_ids = [m["id"] for m in slice_lean_mods]
        slices.append(
            {
                "id": sp["id"],
                "code": sp["code"],
                "title": sp["title"],
                "goal": sp["goal"],
                "nodeIds": valid_docs + slice_lean_ids,
                "docCount": len(valid_docs),
                "leanModuleCount": len(slice_lean_mods),
                "leanLoc": sum(m["lines"] for m in slice_lean_mods),
                "verifiedTheorems": sum(m["verifiedCount"] for m in slice_lean_mods),
                "mechanizedModules": [m["moduleName"] for m in slice_lean_mods],
                "nextUpModules": sp["nextUpModules"],
            }
        )

    # Strip internal `_tokenSet` before JSON serialization
    for doc in docs:
        doc.pop("_tokenSet", None)

    norm_docs = [d for d in docs if d["kind"] == "normative"]
    arch_docs = [d for d in docs if d["kind"] == "archaeology"]

    summary = {
        "sourceDigest": source_digest,
        "totalMarkdownDocs": len(docs),
        "normativeCount": len(norm_docs),
        "archaeologyCount": len(arch_docs),
        "markdownLines": sum(d["lines"] for d in docs),
        "leanModuleCount": len(lean_modules),
        "leanLines": sum(m["lines"] for m in lean_modules),
        "leanPublicDecls": sum(m["publicDeclCount"] for m in lean_modules),
        "leanTheorems": sum(m["theoremCount"] for m in lean_modules),
        "verifiedConstructiveCount": sum(len(m["constructiveGates"]) for m in lean_modules),
        "noSymbolGateCount": sum(len(m["noSymbolGates"]) for m in lean_modules),
        "totalSorryCount": sum(len(m["sorryLines"]) for m in lean_modules),
        "mechanizedChapterCount": sum(
            1 for d in norm_docs if d["status"] == "Mechanized in Lean 4.37.1"
        ),
        "edgeCount": len(edges),
    }

    model = {
        "summary": summary,
        "strata": STRATUM_LABELS,
        "docs": docs,
        "leanModules": lean_modules,
        "edges": edges,
        "slices": slices,
    }
    return model, errors


HTML_SHELL = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>dwwn — Aurora Multi-Projection Architecture &amp; Lean 4.37+ Atlas</title>
<style>
  :root {
    --bg: #0a0d12;
    --bg-elev: #11161f;
    --bg-panel: #151b26;
    --bg-card: #18202d;
    --bg-subtle: #1f293a;
    --bg-code: #0d1118;
    --fg: #e7edf6;
    --fg-soft: #b6c2d6;
    --muted: #7d8ba3;
    --line: #273247;
    --line-strong: #3a4a68;
    --accent: #63a4ff;
    --accent-soft: rgba(99, 164, 255, 0.14);
    --emerald: #44d483;
    --emerald-soft: rgba(68, 212, 131, 0.14);
    --teal: #34cfc0;
    --teal-soft: rgba(52, 207, 192, 0.14);
    --amber: #f4b347;
    --amber-soft: rgba(244, 179, 71, 0.15);
    --violet: #b088ff;
    --violet-soft: rgba(176, 136, 255, 0.15);
    --sky: #55caf2;
    --sky-soft: rgba(85, 202, 242, 0.14);
    --rose: #ff758f;
    --rose-soft: rgba(255, 117, 143, 0.14);
    --shadow: 0 14px 36px rgba(0, 0, 0, 0.45);
    --font-sans: ui-sans-serif, -apple-system, BlinkMacSystemFont, "SF Pro Text", "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
    --font-mono: ui-monospace, "SF Mono", "JetBrains Mono", Menlo, Monaco, Consolas, monospace;
  }
  [data-theme="light"] {
    --bg: #f3f6fb;
    --bg-elev: #ffffff;
    --bg-panel: #f9fbfe;
    --bg-card: #ffffff;
    --bg-subtle: #eaf0f8;
    --bg-code: #eef2f8;
    --fg: #131924;
    --fg-soft: #2e3a4e;
    --muted: #5a677e;
    --line: #d3dceb;
    --line-strong: #adbcd4;
    --accent: #1c5fd4;
    --accent-soft: rgba(28, 95, 212, 0.10);
    --emerald: #138243;
    --emerald-soft: rgba(19, 130, 67, 0.10);
    --teal: #0b877a;
    --teal-soft: rgba(11, 135, 122, 0.10);
    --amber: #b06706;
    --amber-soft: rgba(176, 103, 6, 0.11);
    --violet: #683dd4;
    --violet-soft: rgba(104, 61, 212, 0.10);
    --sky: #0b769e;
    --sky-soft: rgba(11, 118, 158, 0.10);
    --rose: #c72848;
    --rose-soft: rgba(199, 40, 72, 0.10);
    --shadow: 0 10px 28px rgba(16, 28, 48, 0.12);
  }
  * { box-sizing: border-box; }
  html, body {
    margin: 0; padding: 0; height: 100%;
    background: var(--bg); color: var(--fg);
    font-family: var(--font-sans); font-size: 13.5px; line-height: 1.48;
  }
  code, pre { font-family: var(--font-mono); }
  code {
    font-size: 0.88em; background: var(--bg-subtle); padding: 1px 5px;
    border-radius: 4px; border: 1px solid var(--line); overflow-wrap: anywhere;
  }
  a { color: var(--accent); text-decoration: none; }
  a:hover { text-decoration: underline; }

  /* Top Projection Bar */
  header.topbar {
    position: sticky; top: 0; z-index: 50;
    background: var(--bg-elev); border-bottom: 1px solid var(--line);
    padding: 7px 14px; display: flex; flex-wrap: wrap; align-items: center; gap: 10px 14px;
  }
  .brand { display: flex; align-items: center; gap: 9px; }
  .blender-cube {
    width: 24px; height: 24px; border-radius: 6px;
    background: linear-gradient(135deg, var(--amber), var(--accent));
    display: grid; place-items: center; color: #0a0d12; font-weight: 900;
    font-family: var(--font-mono); font-size: 12px;
  }
  .brand-title { font-weight: 700; font-size: 14.5px; letter-spacing: -0.01em; display: flex; align-items: center; gap: 6px; }
  .brand-sub { font-size: 10.8px; color: var(--muted); font-family: var(--font-mono); }

  nav.workspace-tabs { display: flex; flex-wrap: wrap; gap: 4px; flex: 1; justify-content: center; }
  nav.workspace-tabs button {
    appearance: none; background: var(--bg-panel); color: var(--fg-soft);
    border: 1px solid var(--line); padding: 5px 11px; border-radius: 6px;
    cursor: pointer; font-size: 12px; font-weight: 600;
    display: inline-flex; align-items: center; gap: 6px; white-space: nowrap;
    transition: all 0.12s;
  }
  nav.workspace-tabs button:hover { border-color: var(--line-strong); color: var(--fg); }
  nav.workspace-tabs button.active {
    background: var(--accent-soft); color: var(--accent); border-color: var(--accent);
  }
  .kbd {
    font-family: var(--font-mono); font-size: 10px; padding: 0px 4px;
    border-radius: 3px; background: var(--bg-subtle); color: var(--muted);
    border: 1px solid var(--line);
  }
  nav.workspace-tabs button.active .kbd { color: var(--accent); border-color: var(--accent); }

  .top-controls { display: flex; align-items: center; gap: 7px; }
  .search-box { position: relative; }
  .search-box input {
    width: 230px; padding: 5px 10px; border-radius: 6px;
    border: 1px solid var(--line); background: var(--bg); color: var(--fg);
    font-size: 12px; outline: none;
  }
  .search-box input:focus { border-color: var(--accent); }
  .search-results {
    position: absolute; top: calc(100% + 5px); right: 0; width: 420px; max-width: 92vw;
    max-height: 430px; overflow-y: auto; background: var(--bg-elev);
    border: 1px solid var(--line-strong); border-radius: 9px; box-shadow: var(--shadow);
    display: none; z-index: 80; padding: 5px;
  }
  .search-results.open { display: block; }
  .search-hit {
    padding: 6px 9px; border-radius: 6px; cursor: pointer;
    border: 1px solid transparent; display: flex; flex-direction: column; gap: 2px;
  }
  .search-hit:hover { background: var(--bg-subtle); border-color: var(--line); }
  .search-hit-top { display: flex; justify-content: space-between; gap: 8px; font-size: 12.2px; font-weight: 600; }
  .search-hit-sub { font-size: 10.8px; color: var(--muted); font-family: var(--font-mono); }

  .btn {
    appearance: none; background: var(--bg-subtle); color: var(--fg);
    border: 1px solid var(--line); padding: 5px 10px; border-radius: 6px;
    cursor: pointer; font-size: 11.8px; font-weight: 600;
  }
  .btn:hover { border-color: var(--accent); color: var(--accent); }
  .btn.active { background: var(--accent-soft); color: var(--accent); border-color: var(--accent); }

  /* Telemetry Summary Subbar */
  .telemetry-bar {
    background: var(--bg-panel); border-bottom: 1px solid var(--line);
    padding: 5px 16px; display: flex; flex-wrap: wrap; align-items: center; gap: 8px 16px;
    font-size: 11.3px; font-family: var(--font-mono); color: var(--fg-soft);
  }
  .tele-item b { color: var(--fg); }
  .tele-dot { width: 7px; height: 7px; border-radius: 99px; display: inline-block; margin-right: 5px; }

  /* Split Studio Layout (Main Viewport + Docked Schema Inspector) */
  .studio-shell {
    display: grid;
    grid-template-columns: minmax(0, 1fr) 390px;
    min-height: calc(100vh - 76px);
  }
  @media (max-width: 1160px) {
    .studio-shell { grid-template-columns: minmax(0, 1fr); }
  }
  main.viewport-area {
    padding: 16px 18px 48px;
    overflow-x: hidden;
  }
  section.editor-view { display: none; }
  section.editor-view.active { display: block; }

  aside.rna-inspector {
    background: var(--bg-panel);
    border-left: 1px solid var(--line);
    padding: 14px 15px 32px;
    overflow-y: auto;
    position: sticky;
    top: 42px;
    max-height: calc(100vh - 42px);
  }
  @media (max-width: 1160px) {
    aside.rna-inspector {
      position: static; max-height: none; border-left: none; border-top: 1px solid var(--line);
    }
  }

  /* Badges & Pills */
  .badge {
    display: inline-flex; align-items: center; gap: 4px;
    font-family: var(--font-mono); font-size: 10.2px; font-weight: 600;
    padding: 1.5px 6px; border-radius: 4px; border: 1px solid transparent; white-space: nowrap;
  }
  .b-mech { background: var(--emerald-soft); color: var(--emerald); border-color: var(--emerald); }
  .b-arch { background: var(--sky-soft); color: var(--sky); border-color: var(--sky); }
  .b-spec { background: var(--amber-soft); color: var(--amber); border-color: var(--amber); }
  .b-lean { background: var(--teal-soft); color: var(--teal); border-color: var(--teal); }
  .b-violet { background: var(--violet-soft); color: var(--violet); border-color: var(--violet); }
  .b-rose { background: var(--rose-soft); color: var(--rose); border-color: var(--rose); }
  .b-muted { background: var(--bg-subtle); color: var(--fg-soft); border-color: var(--line); }

  .pill-bar { display: flex; flex-wrap: wrap; gap: 6px; align-items: center; margin-bottom: 12px; }
  .pill {
    appearance: none; background: var(--bg-card); color: var(--fg-soft);
    border: 1px solid var(--line); padding: 4px 10px; border-radius: 999px;
    font-size: 11.6px; font-weight: 600; cursor: pointer; transition: all 0.12s;
  }
  .pill:hover { border-color: var(--accent); color: var(--fg); }
  .pill.active { background: var(--accent-soft); color: var(--accent); border-color: var(--accent); }

  /* View 1: 5-Stratum System Map */
  .view-head { margin-bottom: 14px; }
  .view-head h2 { margin: 0 0 4px; font-size: 18px; letter-spacing: -0.01em; }
  .view-head p { margin: 0; color: var(--muted); font-size: 12.6px; max-width: 92ch; }

  .seam-banner {
    display: grid; grid-template-columns: repeat(3, minmax(0, 1fr)); gap: 10px; margin-bottom: 14px;
  }
  @media (max-width: 900px) { .seam-banner { grid-template-columns: 1fr; } }
  .seam-card {
    background: var(--bg-card); border: 1px solid var(--line); border-radius: 8px;
    padding: 9px 12px; cursor: pointer; transition: border-color 0.12s;
  }
  .seam-card:hover, .seam-card.active { border-color: var(--accent); background: var(--accent-soft); }
  .seam-card-title { font-weight: 700; font-size: 12.2px; display: flex; justify-content: space-between; align-items: center; }
  .seam-card-desc { font-size: 11.4px; color: var(--fg-soft); margin-top: 3px; }

  .stratum-block {
    background: var(--bg-panel); border: 1px solid var(--line); border-radius: 10px;
    padding: 12px 14px; margin-bottom: 12px;
  }
  .stratum-dual {
    display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 12px; margin-bottom: 12px;
  }
  @media (max-width: 960px) { .stratum-dual { grid-template-columns: 1fr; } }
  .stratum-dual .stratum-block { margin-bottom: 0; }

  .stratum-hdr {
    display: flex; flex-wrap: wrap; justify-content: space-between; align-items: baseline;
    gap: 8px; margin-bottom: 9px; padding-bottom: 7px; border-bottom: 1px solid var(--line);
  }
  .stratum-hdr h3 { margin: 0; font-size: 13.8px; display: flex; align-items: center; gap: 7px; }
  .stratum-hdr .s-desc { font-size: 11.5px; color: var(--muted); }

  .cards-grid {
    display: grid; grid-template-columns: repeat(auto-fill, minmax(265px, 1fr)); gap: 9px;
  }
  .doc-card {
    background: var(--bg-card); border: 1px solid var(--line); border-radius: 8px;
    padding: 10px 12px; cursor: pointer; display: flex; flex-direction: column; gap: 6px;
    transition: border-color 0.13s, transform 0.1s;
  }
  .doc-card:hover { border-color: var(--accent); }
  .doc-card.selected { border-color: var(--accent); box-shadow: 0 0 0 2px var(--accent-soft); }
  .doc-card-top { display: flex; justify-content: space-between; gap: 6px; align-items: center; flex-wrap: wrap; }
  .doc-card-title { font-weight: 700; font-size: 12.8px; line-height: 1.32; color: var(--fg); }
  .doc-card-sum { font-size: 11.6px; color: var(--fg-soft); display: -webkit-box; -webkit-line-clamp: 2; -webkit-box-orient: vertical; overflow: hidden; }
  .doc-card-meta { display: flex; flex-wrap: wrap; gap: 5px; align-items: center; margin-top: auto; pt: 3px; }

  /* View 2: Depsgraph & Cut-Elimination Node Explorer */
  .graph-toolbar {
    display: flex; flex-wrap: wrap; gap: 7px; align-items: center; justify-content: space-between;
    margin-bottom: 10px; background: var(--bg-panel); border: 1px solid var(--line);
    padding: 8px 11px; border-radius: 8px;
  }
  .cone-banner {
    background: var(--bg-card); border: 1px solid var(--line); border-radius: 8px;
    padding: 8px 12px; margin-bottom: 10px; font-size: 12px;
    display: flex; flex-wrap: wrap; justify-content: space-between; align-items: center; gap: 8px;
  }
  .graph-canvas-wrap {
    background: var(--bg-code); border: 1px solid var(--line); border-radius: 10px;
    overflow: auto; position: relative; height: 670px;
    background-image: radial-gradient(var(--line) 1px, transparent 1px);
    background-size: 20px 20px;
  }
  .graph-canvas-wrap svg { display: block; user-select: none; }
  .g-node { cursor: pointer; transition: opacity 0.15s; }
  .g-node.dimmed { opacity: 0.16; }
  .g-node rect.n-body { transition: stroke-width 0.12s; }
  .g-node:hover rect.n-body { stroke: var(--fg); stroke-width: 2px; }
  .g-node.sel rect.n-body { stroke: var(--accent); stroke-width: 2.8px; }
  .g-node.upstream rect.n-body { stroke: var(--amber); stroke-width: 2.3px; }
  .g-node.downstream rect.n-body { stroke: var(--sky); stroke-width: 2.3px; }
  .g-edge { fill: none; transition: opacity 0.15s, stroke-width 0.15s; pointer-events: none; }
  .g-edge.dimmed { opacity: 0.06; }
  .g-edge.upstream { stroke: var(--amber) !important; stroke-width: 2.6px !important; opacity: 1 !important; }
  .g-edge.downstream { stroke: var(--sky) !important; stroke-width: 2.6px !important; opacity: 1 !important; }
  .g-edge.seam-hl { stroke: var(--violet) !important; stroke-width: 2.7px !important; opacity: 1 !important; }

  /* View 3: Flagship Release Critical-Path Slicer */
  .slice-presets {
    display: grid; grid-template-columns: repeat(4, minmax(0, 1fr)); gap: 10px; margin-bottom: 14px;
  }
  @media (max-width: 1000px) { .slice-presets { grid-template-columns: repeat(2, minmax(0, 1fr)); } }
  .slice-btn-card {
    text-align: left; appearance: none; background: var(--bg-card); color: var(--fg);
    border: 1px solid var(--line); border-radius: 9px; padding: 11px 13px; cursor: pointer;
    display: flex; flex-direction: column; gap: 5px; transition: all 0.13s;
  }
  .slice-btn-card:hover { border-color: var(--accent); }
  .slice-btn-card.active { border-color: var(--accent); background: var(--accent-soft); box-shadow: 0 0 0 1px var(--accent); }
  .slice-code { font-family: var(--font-mono); font-size: 11px; font-weight: 700; color: var(--accent); }
  .slice-name { font-weight: 700; font-size: 12.7px; line-height: 1.3; }

  .kpi-row {
    display: grid; grid-template-columns: repeat(5, minmax(0, 1fr)); gap: 9px; margin-bottom: 14px;
  }
  @media (max-width: 900px) { .kpi-row { grid-template-columns: repeat(2, minmax(0, 1fr)); } }
  .kpi-box { background: var(--bg-card); border: 1px solid var(--line); border-radius: 8px; padding: 10px 12px; }
  .kpi-val { font-family: var(--font-mono); font-size: 19px; font-weight: 700; color: var(--accent); }
  .kpi-lbl { font-size: 11.2px; color: var(--muted); margin-top: 2px; }

  .slice-columns { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 13px; }
  @media (max-width: 920px) { .slice-columns { grid-template-columns: 1fr; } }

  /* View 4: Live Lean 4.37.1 Outliner & Constructivity Inspector */
  .outliner-grid {
    display: grid; grid-template-columns: 295px minmax(0, 1fr); gap: 14px; align-items: start;
  }
  @media (max-width: 940px) { .outliner-grid { grid-template-columns: 1fr; } }
  .tree-panel {
    background: var(--bg-card); border: 1px solid var(--line); border-radius: 9px; padding: 10px;
  }
  .tree-item {
    padding: 7px 9px; border-radius: 6px; cursor: pointer; display: flex;
    justify-content: space-between; align-items: center; gap: 6px;
    font-family: var(--font-mono); font-size: 11.6px; border: 1px solid transparent;
    margin-bottom: 3px;
  }
  .tree-item:hover { background: var(--bg-subtle); }
  .tree-item.active { background: var(--accent-soft); color: var(--accent); border-color: var(--accent); }

  .table-wrap {
    overflow-x: auto; border: 1px solid var(--line); border-radius: 9px; background: var(--bg-card);
  }
  table.data { width: 100%; border-collapse: collapse; font-size: 12px; }
  table.data th, table.data td {
    padding: 8px 10px; border-bottom: 1px solid var(--line); text-align: left; vertical-align: top;
  }
  table.data thead th {
    background: var(--bg-subtle); font-size: 10.6px; text-transform: uppercase;
    letter-spacing: 0.05em; color: var(--muted);
  }
  table.data tbody tr:last-child td { border-bottom: none; }
  table.data tbody tr.row-click { cursor: pointer; }
  table.data tbody tr.row-click:hover { background: var(--accent-soft); }

  /* RNA Inspector Content */
  .rna-hdr {
    display: flex; align-items: center; justify-content: space-between; gap: 8px;
    padding-bottom: 9px; margin-bottom: 11px; border-bottom: 1px solid var(--line);
  }
  .rna-hdr-label { font-family: var(--font-mono); font-size: 10.8px; text-transform: uppercase; letter-spacing: 0.06em; color: var(--muted); font-weight: 700; }
  .rna-title { font-size: 15px; font-weight: 700; margin: 0 0 5px; line-height: 1.32; }
  .rna-path { font-family: var(--font-mono); font-size: 11.2px; color: var(--accent); margin-bottom: 9px; word-break: break-all; }
  .rna-sec { margin-top: 13px; padding-top: 11px; border-top: 1px solid var(--line); }
  .rna-sec-title { font-size: 10.6px; font-weight: 700; text-transform: uppercase; letter-spacing: 0.06em; color: var(--muted); margin-bottom: 6px; }
  .rna-list { list-style: none; padding: 0; margin: 0; display: flex; flex-direction: column; gap: 4px; }
  .rna-list li {
    font-size: 11.8px; padding: 4px 7px; border-radius: 5px; background: var(--bg-card);
    border: 1px solid var(--line); cursor: pointer; display: flex; justify-content: space-between; gap: 6px;
  }
  .rna-list li:hover { border-color: var(--accent); }
  .mini-table { width: 100%; border-collapse: collapse; font-size: 10.8px; margin-top: 5px; }
  .mini-table th, .mini-table td { border: 1px solid var(--line); padding: 3px 5px; text-align: left; }
  .mini-table th { background: var(--bg-subtle); color: var(--muted); }
</style>
</head>
<body>

<header class="topbar">
  <div class="brand">
    <div class="blender-cube" aria-hidden="true">A</div>
    <div>
      <div class="brand-title">dwwn Aurora Architecture Atlas <span class="badge b-lean" id="digest-pill"></span></div>
      <div class="brand-sub">Derived live from Markdown specs &amp; Lean 4.37+ modules (0 hardcoded lore)</div>
    </div>
  </div>

  <nav class="workspace-tabs" id="workspace-tabs" role="tablist" aria-label="Aurora Projection Views">
    <button type="button" class="active" data-view="stratum" role="tab" aria-selected="true"><span class="kbd">1</span> 5-Stratum Map</button>
    <button type="button" data-view="depsgraph" role="tab" aria-selected="false"><span class="kbd">2</span> Dependency &amp; Cut Graph</button>
    <button type="button" data-view="slicer" role="tab" aria-selected="false"><span class="kbd">3</span> Critical-Path Slicer</button>
    <button type="button" data-view="outliner" role="tab" aria-selected="false"><span class="kbd">4</span> Lean 4.37.1 Outliner</button>
  </nav>

  <div class="top-controls">
    <div class="search-box">
      <input id="global-search" type="search" placeholder="Search specs, theorems, seams (/)" autocomplete="off" aria-label="Search atlas">
      <div class="search-results" id="search-results"></div>
    </div>
    <button type="button" class="btn" id="theme-btn">Light</button>
  </div>
</header>

<div class="telemetry-bar" id="telemetry-bar"></div>

<div class="studio-shell">
  <main class="viewport-area">
    <!-- EDITOR VIEW 1: 5-STRATUM SYSTEM MAP -->
    <section class="editor-view active" id="view-stratum">
      <div class="view-head">
        <h2>5-Stratum System Viewport (L5 Protocols/AI &rarr; L0 AuroraCore + Membrane Seams)</h2>
        <p>Live implementation projection across all normative chapters, Lean 4.37+ modules (<code>Aurora/*</code>, <code>Aul4/*</code>), and primary-source archaeology dossiers. Click any card to inspect its <code>RNA</code> schema, tables, and linked Lean theorems.</p>
      </div>
      <div class="seam-banner" id="seam-banner"></div>
      <div class="pill-bar" id="stratum-filters"></div>
      <div id="stratum-lanes"></div>
    </section>

    <!-- EDITOR VIEW 2: DEPSGRAPH & CUT-ELIMINATION NODE EXPLORER -->
    <section class="editor-view" id="view-depsgraph">
      <div class="view-head">
        <h2>Recorded-Read Dependency &amp; Cut-Elimination Hypergraph</h2>
        <p>Click any chapter or Lean 4.37+ module node to trace its <b>full transitive upstream prerequisite cone</b> (amber) and <b>downstream impact cone</b> (sky), or highlight cross-stratum membrane seams.</p>
      </div>
      <div class="graph-toolbar" id="graph-toolbar"></div>
      <div class="cone-banner" id="cone-banner"></div>
      <div class="graph-canvas-wrap" id="graph-canvas-wrap">
        <svg id="depsgraph-svg" xmlns="http://www.w3.org/2000/svg"></svg>
      </div>
    </section>

    <!-- EDITOR VIEW 3: FLAGSHIP RELEASE CRITICAL-PATH SLICER -->
    <section class="editor-view" id="view-slicer">
      <div class="view-head">
        <h2>Flagship Release-1 Critical-Path Slicer ("What Do We Actually Need to Build?")</h2>
        <p>Select a Release-1 target workload to isolate its minimal vertical prerequisite subgraph across L0&ndash;L5, separating live mechanized <code>Aurora/</code> &amp; <code>Aul4/</code> Lean 4.37+ code from the exact next modules to land.</p>
      </div>
      <div class="slice-presets" id="slice-presets"></div>
      <div class="kpi-row" id="slice-kpis"></div>
      <div id="slice-body"></div>
    </section>

    <!-- EDITOR VIEW 4: LIVE LEAN 4.37.1 OUTLINER & CONSTRUCTIVITY INSPECTOR -->
    <section class="editor-view" id="view-outliner">
      <div class="view-head">
        <h2>Live Lean 4.37.1 Outliner &amp; Constructivity Inspector (<code>Aurora/</code> &amp; <code>Aul4/</code>)</h2>
        <p>Every declaration, import edge, <code>#verify_constructive</code> gate, and <code>#assert_no_symbol</code> scar check extracted directly from the monorepo's <code>.lean</code> files, linked back to governing normative chapters.</p>
      </div>
      <div class="pill-bar" id="outliner-filters"></div>
      <div class="outliner-grid">
        <div class="tree-panel" id="outliner-tree"></div>
        <div id="outliner-detail"></div>
      </div>
    </section>
  </main>

  <aside class="rna-inspector" id="rna-inspector" aria-label="Schema & Gate Inspector"></aside>
</div>

<script id="atlas-data" type="application/json">__ATLAS_JSON__</script>
<script>
"use strict";
(function () {
  const DATA = JSON.parse(document.getElementById("atlas-data").textContent);
  const S = DATA.summary;

  const docsById = new Map();
  const docsByPath = new Map();
  DATA.docs.forEach((d) => {
    docsById.set(d.id, d);
    docsByPath.set(d.relPath, d);
  });

  const leanById = new Map();
  const leanByMod = new Map();
  DATA.leanModules.forEach((m) => {
    leanById.set(m.id, m);
    leanByMod.set(m.moduleName, m);
  });

  function getNode(id) {
    return docsById.get(id) || leanById.get(id) || null;
  }

  // Build adjacency lists for transitive cones (edges are prerequisite -> consumer)
  const inEdges = new Map();
  const outEdges = new Map();
  DATA.edges.forEach((e) => {
    if (!outEdges.has(e.source)) outEdges.set(e.source, []);
    if (!inEdges.has(e.target)) inEdges.set(e.target, []);
    outEdges.get(e.source).push(e);
    inEdges.get(e.target).push(e);
  });

  function computeCone(startId, adjMap) {
    const visited = new Set();
    const queue = [startId];
    while (queue.length > 0) {
      const cur = queue.shift();
      const list = adjMap.get(cur) || [];
      for (const e of list) {
        const nxt = adjMap === inEdges ? e.source : e.target;
        if (!visited.has(nxt)) {
          visited.add(nxt);
          queue.push(nxt);
        }
      }
    }
    return visited;
  }

  // UI State
  const state = {
    activeView: "stratum",
    selectedId: "doc:foundations/01-polarized-adjoint-core.md",
    statusFilter: "ALL",
    seamFilter: "ALL",
    textFilter: "",
    showArchInView1: false,
    graphShowArch: false,
    graphShowLean: true,
    graphSeam: "ALL",
    graphSliceIds: null,
    graphScale: 1.0,
    activeSliceId: DATA.slices[0] ? DATA.slices[0].id : "slice-a-moe",
    selectedLeanMod: "ALL",
    declKindFilter: "ALL",
    onlyConstructive: false,
  };

  function esc(str) {
    return String(str == null ? "" : str)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  function statusBadgeClass(st) {
    if (st === "Mechanized in Lean 4.37.1") return "b-mech";
    if (st === "Archaeology Backed" || st === "Primary-Source Dossier") return "b-arch";
    return "b-spec";
  }

  // Top bar & Telemetry
  document.getElementById("digest-pill").textContent = "sha256:" + S.sourceDigest;
  document.getElementById("telemetry-bar").innerHTML = [
    `<span class="tele-item"><span class="tele-dot" style="background:var(--emerald)"></span><b>DNA:</b> ${S.leanModuleCount} Lean 4.37+ modules (${S.leanLines.toLocaleString()} LoC, ${S.leanTheorems} theorems)</span>`,
    `<span class="tele-item"><span class="tele-dot" style="background:var(--teal)"></span><b>Gates:</b> ${S.verifiedConstructiveCount} <code>#verify_constructive</code> &middot; ${S.noSymbolGateCount} <code>#assert_no_symbol</code> &middot; ${S.totalSorryCount} <code>sorry</code></span>`,
    `<span class="tele-item"><span class="tele-dot" style="background:var(--accent)"></span><b>Specifications:</b> ${S.normativeCount} normative chapters (${S.mechanizedChapterCount} mechanized) + ${S.archaeologyCount} archaeology dossiers (${S.markdownLines.toLocaleString()} lines)</span>`,
    `<span class="tele-item"><span class="tele-dot" style="background:var(--violet)"></span><b>Dependency DAG:</b> ${S.edgeCount} verified DAG edges</span>`,
  ].join("");

  // Workspace tab switching
  function switchView(viewId) {
    state.activeView = viewId;
    document.querySelectorAll("#workspace-tabs button").forEach((btn) => {
      const act = btn.dataset.view === viewId;
      btn.classList.toggle("active", act);
      btn.setAttribute("aria-selected", act ? "true" : "false");
    });
    document.querySelectorAll("section.editor-view").forEach((sec) => {
      sec.classList.toggle("active", sec.id === "view-" + viewId);
    });
    if (viewId === "depsgraph") renderDepsgraph();
    if (viewId === "slicer") renderSlicer();
    if (viewId === "outliner") renderOutliner();
    if (viewId === "stratum") renderStratumView();
  }

  document.querySelectorAll("#workspace-tabs button").forEach((btn) => {
    btn.addEventListener("click", () => switchView(btn.dataset.view));
  });

  // Select any node and update RNA Inspector
  function selectNode(nodeId, focusGraph) {
    if (!getNode(nodeId)) return;
    state.selectedId = nodeId;
    renderInspector();
    if (focusGraph) {
      state.graphSliceIds = null;
      if (nodeId.startsWith("doc:archaeology/")) state.graphShowArch = true;
      if (nodeId.startsWith("lean:")) state.graphShowLean = true;
      switchView("depsgraph");
    } else if (state.activeView === "stratum") {
      renderStratumView();
    } else if (state.activeView === "depsgraph") {
      renderDepsgraph();
    }
  }

  // ==================== RNA INSPECTOR ====================
  function renderInspector() {
    const box = document.getElementById("rna-inspector");
    const node = getNode(state.selectedId);
    if (!node) {
      box.innerHTML = `<div class="rna-hdr"><span class="rna-hdr-label">Schema &amp; Gate Inspector</span></div><p>Select any card or node.</p>`;
      return;
    }
    const upCone = computeCone(node.id, inEdges);
    const downCone = computeCone(node.id, outEdges);

    if (node.id.startsWith("lean:")) {
      const pubDecls = node.declarations.filter((d) => d.visibility !== "private");
      const govList = (node.governedByDocs || [])
        .map((g) => {
          const gd = docsByPath.get(g.relPath);
          return gd
            ? `<li data-goto="${esc(gd.id)}"><span>${esc(gd.subStratum)} &middot; ${esc(gd.title)}</span><span class="badge b-muted">${g.matchedAnchors.length} anchors</span></li>`
            : "";
        })
        .join("");
      const declItems = pubDecls
        .slice(0, 18)
        .map(
          (d) =>
            `<li data-leanmod="${esc(node.moduleName)}"><span><code>${esc(d.kind)}</code> ${esc(d.name)}</span><span>${
              d.verifiedConstructive ? '<span class="badge b-mech">#verify</span>' : ""
            } <span class="badge b-muted">L${d.line}</span></span></li>`
        )
        .join("");

      box.innerHTML = `
        <div class="rna-hdr">
          <span class="rna-hdr-label">Schema &amp; Gate Inspector &middot; Lean 4.37.1</span>
          <button type="button" class="btn" id="rna-focus-graph">Focus Dependency Graph</button>
        </div>
        <div style="display:flex;flex-wrap:wrap;gap:5px;margin-bottom:7px;">
          <span class="badge b-lean">${esc(node.stratum)} (${esc(node.subStratum)})</span>
          <span class="badge b-mech">${node.verifiedCount} #verify_constructive</span>
          <span class="badge ${node.sorryLines.length === 0 ? "b-mech" : "b-rose"}">${node.sorryLines.length} sorry</span>
        </div>
        <h3 class="rna-title">${esc(node.moduleName)}</h3>
        <div class="rna-path"><a href="../${esc(node.relPath)}">${esc(node.relPath)}</a> &middot; ${node.lines} LoC &middot; ${node.publicDeclCount} public decls</div>
        <p style="font-size:12px;color:var(--fg-soft);margin:0;">${esc(node.summary)}</p>

        <div class="rna-sec">
          <div class="rna-sec-title">Depsgraph Cone (${upCone.size} upstream &rarr; ${downCone.size} downstream)</div>
          <div style="display:flex;gap:6px;flex-wrap:wrap;">
            ${node.imports.map((imp) => `<span class="badge b-muted">import ${esc(imp)}</span>`).join("") || '<span class="badge b-muted">0 local imports (root gate)</span>'}
          </div>
        </div>

        <div class="rna-sec">
          <div class="rna-sec-title">Governing Normative Specifications</div>
          <ul class="rna-list">${govList || "<li><span>Foundation utility module</span></li>"}</ul>
        </div>

        <div class="rna-sec">
          <div class="rna-sec-title">Public Declarations (${pubDecls.length})</div>
          <ul class="rna-list">${declItems}</ul>
        </div>
      `;
    } else {
      const d = node;
      const leanItems = (d.linkedLeanModules || [])
        .map(
          (m) =>
            `<li data-goto="lean:${esc(m.moduleName)}"><span><code>${esc(m.moduleName)}</code></span><span class="badge ${
              m.primary ? "b-mech" : "b-lean"
            }">${m.lines} LoC &middot; ${m.verifiedCount} gates</span></li>`
        )
        .join("");
      const secItems = (d.sections || [])
        .filter((s) => s.level === 2)
        .slice(0, 12)
        .map((s) => `<li><span>&sect; ${esc(s.title)}</span><span class="badge b-muted">L${s.line}</span></li>`)
        .join("");
      const connItems = (d.connectsTo || [])
        .slice(0, 10)
        .map((rp) => {
          const td = docsByPath.get(rp);
          return td
            ? `<li data-goto="${esc(td.id)}"><span>${esc(td.subStratum)} &middot; ${esc(td.title)}</span></li>`
            : "";
        })
        .join("");
      const tblPreview = (d.tables || [])
        .slice(0, 2)
        .map(
          (t) => `
          <div style="margin-bottom:8px;">
            <div style="font-size:11.2px;font-weight:600;">${esc(t.section)} <span class="badge b-muted">${t.rowCount} rows &middot; L${t.line}</span></div>
            <table class="mini-table">
              <thead><tr>${t.headers.map((h) => `<th>${esc(h)}</th>`).join("")}</tr></thead>
              <tbody>${t.previewRows
                .slice(0, 2)
                .map((r) => `<tr>${r.map((c) => `<td>${esc(c)}</td>`).join("")}</tr>`)
                .join("")}</tbody>
            </table>
          </div>`
        )
        .join("");

      box.innerHTML = `
        <div class="rna-hdr">
          <span class="rna-hdr-label">RNA Inspector &middot; Specification Block</span>
          <button type="button" class="btn" id="rna-focus-graph">Focus Dependency Graph</button>
        </div>
        <div style="display:flex;flex-wrap:wrap;gap:5px;margin-bottom:7px;">
          <span class="badge b-violet">${esc(d.subStratum)}</span>
          <span class="badge ${statusBadgeClass(d.status)}">${esc(d.status)}</span>
          <span class="badge b-muted">${d.lines} lines &middot; ${d.tableCount} tables</span>
        </div>
        <h3 class="rna-title">${esc(d.title)}</h3>
        <div class="rna-path"><a href="../${esc(d.relPath)}">${esc(d.relPath)}</a></div>
        <p style="font-size:12px;color:var(--fg-soft);margin:0;">${esc(d.summary)}</p>

        <div class="rna-sec">
          <div class="rna-sec-title">Depsgraph Cone &amp; Membrane Seams</div>
          <div style="display:flex;flex-wrap:wrap;gap:5px;margin-bottom:6px;">
            <span class="badge b-spec">${upCone.size} upstream prereqs</span>
            <span class="badge b-arch">${downCone.size} downstream impacted</span>
            ${(d.seams || []).map((sm) => `<span class="badge b-violet">${esc(sm)}</span>`).join("")}
          </div>
          <div style="display:flex;flex-wrap:wrap;gap:4px;">
            ${(d.anchors || []).slice(0, 10).map((a) => `<code>${esc(a)}</code>`).join(" ")}
          </div>
        </div>

        ${
          leanItems
            ? `<div class="rna-sec"><div class="rna-sec-title">Linked Lean 4.37.1 Modules</div><ul class="rna-list">${leanItems}</ul></div>`
            : ""
        }

        <div class="rna-sec">
          <div class="rna-sec-title">Chapter Sections (${d.sections.length})</div>
          <ul class="rna-list">${secItems}</ul>
        </div>

        ${
          tblPreview
            ? `<div class="rna-sec"><div class="rna-sec-title">Extracted Spec Tables (${d.tableCount})</div>${tblPreview}</div>`
            : ""
        }

        <div class="rna-sec">
          <div class="rna-sec-title">Connected Chapters (${d.connectsTo.length})</div>
          <ul class="rna-list">${connItems}</ul>
        </div>
      `;
    }

    const focusBtn = document.getElementById("rna-focus-graph");
    if (focusBtn) {
      focusBtn.addEventListener("click", () => selectNode(node.id, true));
    }
    box.querySelectorAll("[data-goto]").forEach((el) => {
      el.addEventListener("click", () => selectNode(el.dataset.goto, false));
    });
    box.querySelectorAll("[data-leanmod]").forEach((el) => {
      el.addEventListener("click", () => {
        state.selectedLeanMod = el.dataset.leanmod;
        switchView("outliner");
      });
    });
  }

  // ==================== VIEW 1: 5-STRATUM SYSTEM MAP ====================
  const SEAM_CARDS = [
    {
      id: "cut-pbq",
      title: "Membrane Seam 1: <P | B | Q> Commitment Cuts",
      badge: "System D + freezeCutDA",
      desc: "Unifies let_cell (down+), blinded stranger ports, and offline-Alice PublicDA half-cuts under one (phase, holder) boundary.",
    },
    {
      id: "mbp-layout",
      title: "Membrane Seam 2: Ordered Read-Once MBP Layouts",
      badge: "w=1..3 Tensor-Trains",
      desc: "Collapses 12 hand-rolled layout evaluators, jagged contiguous intervals, and width-1 XOR butterfly transposes into one MLE theorem.",
    },
    {
      id: "codeword-48b",
      title: "Membrane Seam 3: Codeword-IS-Storage 48B Roots",
      badge: "Pre-Butterfly LCH + ZNS",
      desc: "Aligns Umem Sensory pages, TensorZoda 2D RS strips, and PrefixBinPcs Stage-0 columns on Digest48 with LCH-linear Veiled masking.",
    },
  ];

  function renderStratumView() {
    document.getElementById("seam-banner").innerHTML = SEAM_CARDS.map(
      (sc) => `
      <div class="seam-card ${state.seamFilter === sc.id ? "active" : ""}" data-seam="${sc.id}">
        <div class="seam-card-title"><span>${esc(sc.title)}</span><span class="badge b-violet">${esc(sc.badge)}</span></div>
        <div class="seam-card-desc">${esc(sc.desc)}</div>
      </div>`
    ).join("");

    document.querySelectorAll("#seam-banner .seam-card").forEach((el) => {
      el.addEventListener("click", () => {
        state.seamFilter = state.seamFilter === el.dataset.seam ? "ALL" : el.dataset.seam;
        renderStratumView();
      });
    });

    const statuses = ["ALL", "Mechanized in Lean 4.37.1", "Archaeology Backed", "Specified"];
    document.getElementById("stratum-filters").innerHTML =
      statuses
        .map(
          (st) =>
            `<button type="button" class="pill ${state.statusFilter === st ? "active" : ""}" data-st="${esc(st)}">${
              st === "ALL" ? "All Chapters" : esc(st)
            }</button>`
        )
        .join("") +
      `<button type="button" class="pill ${state.seamFilter === "dna-cam-orn" ? "active" : ""}" data-seam-pill="dna-cam-orn">DNA: AuroraCAM &amp; Orn&#8320;</button>` +
      `<button type="button" class="pill ${state.seamFilter === "aul4-sail" ? "active" : ""}" data-seam-pill="aul4-sail">aul4 &amp; Sail RV64-HYP</button>` +
      `<button type="button" class="pill ${state.showArchInView1 ? "active" : ""}" id="toggle-arch-v1">Archaeology Dossiers (${S.archaeologyCount})</button>` +
      `<input type="search" id="v1-filter-input" value="${esc(state.textFilter)}" placeholder="Filter cards by keyword..." style="margin-left:auto;padding:4px 9px;border-radius:6px;border:1px solid var(--line);background:var(--bg-card);color:var(--fg);font-size:11.8px;">`;

    document.querySelectorAll("#stratum-filters [data-st]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.statusFilter = btn.dataset.st;
        renderStratumView();
      });
    });
    document.querySelectorAll("#stratum-filters [data-seam-pill]").forEach((btn) => {
      btn.addEventListener("click", () => {
        const sm = btn.dataset.seamPill;
        state.seamFilter = state.seamFilter === sm ? "ALL" : sm;
        renderStratumView();
      });
    });
    document.getElementById("toggle-arch-v1").addEventListener("click", () => {
      state.showArchInView1 = !state.showArchInView1;
      renderStratumView();
    });
    const inp = document.getElementById("v1-filter-input");
    inp.addEventListener("input", () => {
      state.textFilter = inp.value;
      renderStratumLanesOnly();
    });

    renderStratumLanesOnly();
  }

  function docMatchesFilter(d) {
    if (state.statusFilter !== "ALL" && d.status !== state.statusFilter) return false;
    if (state.seamFilter !== "ALL" && !(d.seams || []).includes(state.seamFilter)) return false;
    if (state.textFilter.trim()) {
      const q = state.textFilter.trim().toLowerCase();
      const hay = (d.title + " " + d.summary + " " + d.relPath + " " + (d.anchors || []).join(" ")).toLowerCase();
      if (!hay.includes(q)) return false;
    }
    return true;
  }

  function renderDocCard(d) {
    const primaryLean = (d.linkedLeanModules || []).filter((m) => m.primary);
    const leanBadge =
      primaryLean.length > 0
        ? `<span class="badge b-lean">${primaryLean.length} .lean &middot; ${d.mechanizedLeanLoc} LoC</span>`
        : d.archBacking.length > 0
        ? `<span class="badge b-muted">${d.archBacking.length} arch dossiers</span>`
        : "";
    return `
      <article class="doc-card ${state.selectedId === d.id ? "selected" : ""}" data-node="${esc(d.id)}">
        <div class="doc-card-top">
          <span class="badge b-violet">${esc(d.subStratum)}</span>
          <span class="badge ${statusBadgeClass(d.status)}">${esc(d.status)}</span>
        </div>
        <div class="doc-card-title">${esc(d.title)}</div>
        <div class="doc-card-sum">${esc(d.summary)}</div>
        <div class="doc-card-meta">
          <span class="badge b-muted">${d.lines} lines</span>
          ${leanBadge}
          ${(d.seams || []).slice(0, 2).map((s) => `<span class="badge b-muted">${esc(s)}</span>`).join("")}
        </div>
      </article>`;
  }

  function renderStratumBox(stKey) {
    const meta = DATA.strata[stKey];
    const docs = DATA.docs.filter((d) => d.stratum === stKey && docMatchesFilter(d));
    const leanMods = DATA.leanModules.filter((m) => {
      if (m.stratum !== stKey) return false;
      if (state.seamFilter !== "ALL" && !(m.seams || []).includes(state.seamFilter)) return false;
      if (state.textFilter.trim()) {
        const q = state.textFilter.trim().toLowerCase();
        if (!(m.moduleName + " " + m.summary).toLowerCase().includes(q)) return false;
      }
      return true;
    });

    const leanStrip =
      leanMods.length > 0
        ? `<div style="display:flex;flex-wrap:wrap;gap:6px;margin-bottom:9px;">
            ${leanMods
              .map(
                (m) =>
                  `<button type="button" class="btn ${state.selectedId === m.id ? "active" : ""}" data-node="${esc(
                    m.id
                  )}" style="font-family:var(--font-mono);font-size:11px;">&#9670; ${esc(m.moduleName)} (${
                    m.lines
                  } LoC &middot; ${m.verifiedCount} #verify)</button>`
              )
              .join("")}
          </div>`
        : "";

    return `
      <div class="stratum-block" data-stratum="${stKey}">
        <div class="stratum-hdr">
          <h3><span class="badge b-violet">${stKey}</span> ${esc(meta.name)}</h3>
          <span class="s-desc">${esc(meta.desc)}</span>
        </div>
        ${leanStrip}
        <div class="cards-grid">
          ${docs.map(renderDocCard).join("") || `<div style="color:var(--muted);font-size:12px;">No chapters match current filter in ${stKey}.</div>`}
        </div>
      </div>`;
  }

  function renderStratumLanesOnly() {
    const container = document.getElementById("stratum-lanes");
    let html = "";
    html += renderStratumBox("L5");
    html += renderStratumBox("L4");
    html += `<div class="stratum-dual">${renderStratumBox("L3")}${renderStratumBox("L2")}</div>`;
    html += renderStratumBox("L1");
    html += renderStratumBox("L0");
    if (state.showArchInView1) {
      html += renderStratumBox("ARCH");
    }
    container.innerHTML = html;

    container.querySelectorAll("[data-node]").forEach((el) => {
      el.addEventListener("click", () => selectNode(el.dataset.node, false));
    });
  }

  // ==================== VIEW 2: DEPSGRAPH & CUTS ====================
  function renderDepsgraph() {
    const toolbar = document.getElementById("graph-toolbar");
    toolbar.innerHTML = `
      <div style="display:flex;flex-wrap:wrap;gap:5px;align-items:center;">
        <button type="button" class="btn ${state.graphSeam === "ALL" && !state.graphSliceIds ? "active" : ""}" data-gseam="ALL">All Wires</button>
        <button type="button" class="btn ${state.graphSeam === "cut-pbq" ? "active" : ""}" data-gseam="cut-pbq">&lt;P | B | Q&gt; Cuts</button>
        <button type="button" class="btn ${state.graphSeam === "mbp-layout" ? "active" : ""}" data-gseam="mbp-layout">MBP Layouts</button>
        <button type="button" class="btn ${state.graphSeam === "codeword-48b" ? "active" : ""}" data-gseam="codeword-48b">Codeword-IS-Storage 48B</button>
        <button type="button" class="btn ${state.graphSeam === "aul4-sail" ? "active" : ""}" data-gseam="aul4-sail">aul4 &amp; Sail</button>
      </div>
      <div style="display:flex;flex-wrap:wrap;gap:5px;align-items:center;">
        <button type="button" class="btn ${state.graphShowLean ? "active" : ""}" id="g-tog-lean">Lean Modules (${S.leanModuleCount})</button>
        <button type="button" class="btn ${state.graphShowArch ? "active" : ""}" id="g-tog-arch">Archaeology (${S.archaeologyCount})</button>
        <button type="button" class="btn" id="g-zoom-out">&minus;</button>
        <button type="button" class="btn" id="g-zoom-fit">100%</button>
        <button type="button" class="btn" id="g-zoom-in">+</button>
        <button type="button" class="btn" id="g-clear-sel">Reset Cone</button>
      </div>
    `;

    toolbar.querySelectorAll("[data-gseam]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.graphSeam = btn.dataset.gseam;
        state.graphSliceIds = null;
        renderDepsgraph();
      });
    });
    document.getElementById("g-tog-lean").addEventListener("click", () => {
      state.graphShowLean = !state.graphShowLean;
      renderDepsgraph();
    });
    document.getElementById("g-tog-arch").addEventListener("click", () => {
      state.graphShowArch = !state.graphShowArch;
      renderDepsgraph();
    });
    document.getElementById("g-zoom-in").addEventListener("click", () => {
      state.graphScale = Math.min(1.5, +(state.graphScale + 0.15).toFixed(2));
      renderDepsgraphSvgOnly();
    });
    document.getElementById("g-zoom-out").addEventListener("click", () => {
      state.graphScale = Math.max(0.65, +(state.graphScale - 0.15).toFixed(2));
      renderDepsgraphSvgOnly();
    });
    document.getElementById("g-zoom-fit").addEventListener("click", () => {
      state.graphScale = 1.0;
      renderDepsgraphSvgOnly();
    });
    document.getElementById("g-clear-sel").addEventListener("click", () => {
      state.selectedId = null;
      state.graphSliceIds = null;
      state.graphSeam = "ALL";
      renderDepsgraph();
    });

    renderDepsgraphSvgOnly();
  }

  function renderDepsgraphSvgOnly() {
    // Columns left-to-right: ARCH (optional) -> L0 -> L1 -> L2 -> L3 -> L4 -> L5
    const cols = [];
    if (state.graphShowArch) cols.push({ key: "ARCH", label: "ARCH Dossiers", color: "#55caf2" });
    cols.push({ key: "L0", label: "L0 AuroraCore", color: "#44d483" });
    cols.push({ key: "L1", label: "L1 Hypermech", color: "#63a4ff" });
    cols.push({ key: "L2", label: "L2 Proof Machine", color: "#34cfc0" });
    cols.push({ key: "L3", label: "L3 Machines & aul4", color: "#f4b347" });
    cols.push({ key: "L4", label: "L4 Semantic OS", color: "#55caf2" });
    cols.push({ key: "L5", label: "L5 Protocols & AI", color: "#b088ff" });

    const visibleNodes = [];
    const colBuckets = new Map(cols.map((c) => [c.key, []]));

    if (state.graphShowLean) {
      DATA.leanModules.forEach((m) => {
        if (colBuckets.has(m.stratum)) {
          colBuckets.get(m.stratum).push({ kind: "lean", data: m });
          visibleNodes.push(m.id);
        }
      });
    }
    DATA.docs.forEach((d) => {
      if (d.kind === "index") return;
      if (d.kind === "archaeology" && !state.graphShowArch) return;
      if (colBuckets.has(d.stratum)) {
        colBuckets.get(d.stratum).push({ kind: "doc", data: d });
        visibleNodes.push(d.id);
      }
    });

    const visSet = new Set(visibleNodes);
    const nodeW = 204;
    const nodeH = 56;
    const colGap = 258;
    const rowGap = 70;
    const padX = 28;
    const padY = 52;

    const coords = new Map();
    let maxRows = 1;
    cols.forEach((col, cIdx) => {
      const items = colBuckets.get(col.key) || [];
      if (items.length > maxRows) maxRows = items.length;
      const x = padX + cIdx * colGap;
      items.forEach((item, rIdx) => {
        const y = padY + rIdx * rowGap;
        coords.set(item.data.id, { x, y, colColor: col.color, kind: item.kind, data: item.data });
      });
    });

    const svgW = padX * 2 + Math.max(1, cols.length - 1) * colGap + nodeW;
    const svgH = padY + maxRows * rowGap + 36;

    const selId = state.selectedId && visSet.has(state.selectedId) ? state.selectedId : null;
    const upCone = selId ? computeCone(selId, inEdges) : new Set();
    const downCone = selId ? computeCone(selId, outEdges) : new Set();

    // Update Cone Telemetry Banner
    const banner = document.getElementById("cone-banner");
    if (state.graphSliceIds) {
      banner.innerHTML = `<span><b>Critical-Path Slice Overlay Active:</b> Highlighting ${state.graphSliceIds.size} nodes on active Release-1 slice.</span><span class="badge b-mech">Click any node to inspect cone</span>`;
    } else if (selId) {
      const sn = getNode(selId);
      const label = sn.moduleName || sn.title;
      const upVis = [...upCone].filter((id) => visSet.has(id));
      const downVis = [...downCone].filter((id) => visSet.has(id));
      banner.innerHTML = `
        <span><b>Selected Node:</b> <code>${esc(label)}</code></span>
        <span style="display:flex;gap:8px;flex-wrap:wrap;">
          <span class="badge b-spec">&#9664; Upstream Prerequisite Cone: ${upVis.length} visible (${upCone.size} total)</span>
          <span class="badge b-arch">Downstream Impact Cone: ${downVis.length} visible (${downCone.size} total) &#9654;</span>
        </span>`;
    } else {
      banner.innerHTML = `<span><b>Full Depsgraph View:</b> Click any node to compute its transitive upstream prerequisite cone &amp; downstream impact cone.</span><span class="badge b-muted">${visSet.size} nodes visible</span>`;
    }

    // Build SVG Edges
    const edgePaths = [];
    DATA.edges.forEach((e) => {
      if (!coords.has(e.source) || !coords.has(e.target)) return;
      const s = coords.get(e.source);
      const t = coords.get(e.target);
      const x1 = s.x + nodeW;
      const y1 = s.y + nodeH / 2;
      const x2 = t.x;
      const y2 = t.y + nodeH / 2;

      let dPath;
      if (Math.abs(s.x - t.x) < 5) {
        // Same-column vertical prerequisite arc on the right rail
        const arcX = s.x + nodeW + 22;
        dPath = `M ${x1} ${y1} C ${arcX} ${y1}, ${arcX} ${y2}, ${x1} ${y2}`;
      } else {
        const dx = Math.max(48, Math.abs(x2 - x1) * 0.45);
        dPath = `M ${x1} ${y1} C ${x1 + dx} ${y1}, ${x2 - dx} ${y2}, ${x2} ${y2}`;
      }

      let baseStroke = "#384865";
      if (e.kind === "lean-import") baseStroke = "#44d483";
      else if (e.kind === "mechanizes") baseStroke = "#34cfc0";

      let cls = "g-edge";
      if (state.graphSliceIds) {
        if (state.graphSliceIds.has(e.source) && state.graphSliceIds.has(e.target)) {
          cls += " seam-hl";
        } else {
          cls += " dimmed";
        }
      } else if (state.graphSeam !== "ALL") {
        if ((e.seams || []).includes(state.graphSeam)) {
          cls += " seam-hl";
        } else {
          cls += " dimmed";
        }
      } else if (selId) {
        const isUp = (e.target === selId || upCone.has(e.target)) && upCone.has(e.source);
        const isDown = (e.source === selId || downCone.has(e.source)) && downCone.has(e.target);
        if (isUp) cls += " upstream";
        else if (isDown) cls += " downstream";
        else cls += " dimmed";
      }

      edgePaths.push(`<path class="${cls}" d="${dPath}" stroke="${baseStroke}" stroke-width="1.5" opacity="0.58"/>`);
    });

    // Column Headers
    const colHdrs = cols
      .map((col, cIdx) => {
        const x = padX + cIdx * colGap;
        return `<g transform="translate(${x}, 14)">
          <rect x="0" y="0" width="${nodeW}" height="24" rx="5" fill="#151b26" stroke="${col.color}" stroke-opacity="0.6"/>
          <text x="10" y="16" fill="${col.color}" font-size="11.2" font-weight="700" font-family="ui-monospace, monospace">${esc(
            col.label
          )}</text>
        </g>`;
      })
      .join("");

    // Nodes
    const nodeGroups = [];
    coords.forEach((info, id) => {
      let cls = "g-node";
      if (state.graphSliceIds) {
        if (state.graphSliceIds.has(id)) cls += " sel";
        else cls += " dimmed";
      } else if (state.graphSeam !== "ALL") {
        const hasSeam = (info.data.seams || []).includes(state.graphSeam);
        if (!hasSeam) cls += " dimmed";
      } else if (selId) {
        if (id === selId) cls += " sel";
        else if (upCone.has(id)) cls += " upstream";
        else if (downCone.has(id)) cls += " downstream";
        else cls += " dimmed";
      }

      const isLean = info.kind === "lean";
      const hdrColor = isLean ? "#1c4d3c" : "#1d2738";
      const strokeColor = isLean ? "#44d483" : info.colColor;
      const tagTxt = isLean ? "LEAN 4.37" : info.data.subStratum;
      const rawLabel = isLean
        ? info.data.moduleName
        : info.data.title.replace(/^\d+\s*[—-]\s*/, "");
      const line1 = rawLabel.length > 27 ? rawLabel.slice(0, 26) + "…" : rawLabel;
      const subTxt = isLean
        ? `${info.data.lines} LoC · ${info.data.verifiedCount} #verify`
        : `${info.data.status === "Mechanized in Lean 4.37.1" ? "● Mechanized" : "○ " + info.data.status} · ${info.data.lines}L`;

      nodeGroups.push(`
        <g class="${cls}" transform="translate(${info.x}, ${info.y})" data-gnode="${esc(id)}">
          <rect class="n-body" x="0" y="0" width="${nodeW}" height="${nodeH}" rx="7" fill="#141a24" stroke="${strokeColor}" stroke-width="1.3"/>
          <path d="M 1 7 Q 1 1 7 1 L ${nodeW - 7} 1 Q ${nodeW - 1} 1 ${nodeW - 1} 7 L ${nodeW - 1} 19 L 1 19 Z" fill="${hdrColor}"/>
          <circle cx="0" cy="${nodeH / 2}" r="3.6" fill="${strokeColor}"/>
          <circle cx="${nodeW}" cy="${nodeH / 2}" r="3.6" fill="${strokeColor}"/>
          <text x="8" y="13.5" fill="${strokeColor}" font-size="9.6" font-weight="700" font-family="ui-monospace, monospace">${esc(tagTxt)}</text>
          <text x="8" y="34" fill="#e7edf6" font-size="11.2" font-weight="600">${esc(line1)}</text>
          <text x="8" y="48" fill="#8b9ab3" font-size="9.7" font-family="ui-monospace, monospace">${esc(subTxt)}</text>
        </g>`);
    });

    const svg = document.getElementById("depsgraph-svg");
    svg.setAttribute("viewBox", `0 0 ${svgW} ${svgH}`);
    svg.style.width = Math.round(svgW * state.graphScale) + "px";
    svg.style.height = Math.round(svgH * state.graphScale) + "px";
    svg.innerHTML = colHdrs + edgePaths.join("") + nodeGroups.join("");

    svg.querySelectorAll("[data-gnode]").forEach((g) => {
      g.addEventListener("click", () => {
        state.graphSliceIds = null;
        state.graphSeam = "ALL";
        selectNode(g.dataset.gnode, false);
      });
    });
  }

  // ==================== VIEW 3: CRITICAL-PATH SLICER ====================
  function getActiveSliceObject() {
    if (state.activeSliceId === "ALL_UNION") {
      const unionNodes = new Set();
      const unionLean = new Set();
      const nextMap = new Map();
      DATA.slices.forEach((s) => {
        s.nodeIds.forEach((n) => unionNodes.add(n));
        s.mechanizedModules.forEach((m) => unionLean.add(m));
        s.nextUpModules.forEach((nu) => nextMap.set(nu.module, nu));
      });
      const mods = DATA.leanModules.filter((m) => unionLean.has(m.moduleName));
      return {
        id: "ALL_UNION",
        code: "Release-1 Union",
        title: "Combined Release-1 Subgraph (Slices A + B + C)",
        goal: "Minimal union across Sparse MoE Verifiable Inference, Solana Svm + Alpenglow Light Client, and aul4 RV64-HYP Binary Verification.",
        nodeIds: [...unionNodes],
        docCount: [...unionNodes].filter((x) => x.startsWith("doc:")).length,
        leanModuleCount: mods.length,
        leanLoc: mods.reduce((a, m) => a + m.lines, 0),
        verifiedTheorems: mods.reduce((a, m) => a + m.verifiedCount, 0),
        mechanizedModules: mods.map((m) => m.moduleName),
        nextUpModules: [...nextMap.values()],
      };
    }
    return DATA.slices.find((s) => s.id === state.activeSliceId) || DATA.slices[0];
  }

  function renderSlicer() {
    const presetsEl = document.getElementById("slice-presets");
    const cards = DATA.slices.map(
      (s) => `
      <button type="button" class="slice-btn-card ${state.activeSliceId === s.id ? "active" : ""}" data-slice="${esc(s.id)}">
        <span class="slice-code">${esc(s.code)} &middot; ${s.nodeIds.length} nodes</span>
        <span class="slice-name">${esc(s.title)}</span>
        <span style="font-size:11px;color:var(--muted);font-family:var(--font-mono);">${s.leanModuleCount} .lean mechanized &middot; ${s.nextUpModules.length} next up</span>
      </button>`
    );
    cards.push(`
      <button type="button" class="slice-btn-card ${state.activeSliceId === "ALL_UNION" ? "active" : ""}" data-slice="ALL_UNION">
        <span class="slice-code">Union &middot; A &cup; B &cup; C</span>
        <span class="slice-name">All Three Flagship Release-1 Workloads</span>
        <span style="font-size:11px;color:var(--muted);font-family:var(--font-mono);">Shared L0–L2 AuroraCore leverage</span>
      </button>`);
    presetsEl.innerHTML = cards.join("");

    presetsEl.querySelectorAll("[data-slice]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.activeSliceId = btn.dataset.slice;
        renderSlicer();
      });
    });

    const sl = getActiveSliceObject();
    const prunePct = Math.round((1 - sl.docCount / S.normativeCount) * 100);

    document.getElementById("slice-kpis").innerHTML = `
      <div class="kpi-box"><div class="kpi-val">${sl.nodeIds.length}</div><div class="kpi-lbl">Minimal Subgraph Nodes (${sl.docCount}/${S.normativeCount} normative chapters, ${prunePct}% pruned)</div></div>
      <div class="kpi-box"><div class="kpi-val" style="color:var(--emerald)">${sl.leanModuleCount}</div><div class="kpi-lbl">Live Mechanized Lean 4.37.1 Modules</div></div>
      <div class="kpi-box"><div class="kpi-val" style="color:var(--emerald)">${sl.leanLoc.toLocaleString()}</div><div class="kpi-lbl">Mechanized Lean LoC On-Slice</div></div>
      <div class="kpi-box"><div class="kpi-val" style="color:var(--teal)">${sl.verifiedTheorems}</div><div class="kpi-lbl"><code>#verify_constructive</code> Gates On-Slice</div></div>
      <div class="kpi-box"><div class="kpi-val" style="color:var(--amber)">${sl.nextUpModules.length}</div><div class="kpi-lbl">Next-Up Target Lean Modules</div></div>
    `;

    const mechRows = sl.mechanizedModules
      .map((mName) => {
        const m = leanByMod.get(mName);
        if (!m) return "";
        const topThms = m.declarations
          .filter((d) => d.kind === "theorem" && d.visibility !== "private")
          .slice(0, 3)
          .map((d) => `<code>${esc(d.name)}</code>`)
          .join(", ");
        return `<tr class="row-click" data-goto="${esc(m.id)}">
          <td><code>${esc(m.moduleName)}</code><br><span class="badge b-lean">${esc(m.subStratum)}</span></td>
          <td>${m.lines} LoC</td>
          <td><span class="badge b-mech">${m.verifiedCount} #verify</span></td>
          <td>${topThms}</td>
        </tr>`;
      })
      .join("");

    const nextRows = sl.nextUpModules
      .map(
        (nu) => `<tr class="row-click" data-goto="doc:${esc(nu.governingDoc)}">
          <td><code>${esc(nu.module)}</code><br><span class="badge b-spec">${esc(nu.stratum)} &middot; Next Up</span></td>
          <td>${esc(nu.deliverable)}<br><span style="font-size:11px;color:var(--muted);">Spec: <code>${esc(nu.governingDoc)}</code></span></td>
        </tr>`
      )
      .join("");

    const sliceDocs = sl.nodeIds
      .filter((id) => id.startsWith("doc:"))
      .map((id) => docsById.get(id))
      .filter(Boolean);

    document.getElementById("slice-body").innerHTML = `
      <div class="stratum-block" style="margin-bottom:13px;">
        <div style="display:flex;flex-wrap:wrap;justify-content:space-between;align-items:center;gap:10px;">
          <div>
            <div style="font-weight:700;font-size:14px;">${esc(sl.code)} &mdash; ${esc(sl.title)}</div>
            <div style="font-size:12.2px;color:var(--fg-soft);margin-top:3px;">${esc(sl.goal)}</div>
          </div>
          <button type="button" class="btn active" id="btn-slice-to-graph">Highlight Subgraph in Depsgraph &rarr;</button>
        </div>
      </div>

      <div class="slice-columns">
        <div>
          <h3 style="margin:0 0 8px;font-size:14px;color:var(--emerald);">&#10003; Already Mechanized in <code>Aurora/</code> &amp; <code>Aul4/</code> (${sl.leanModuleCount} Modules)</h3>
          <div class="table-wrap">
            <table class="data">
              <thead><tr><th>Module</th><th>LoC</th><th>Gates</th><th>Key Verified Theorems</th></tr></thead>
              <tbody>${mechRows}</tbody>
            </table>
          </div>
        </div>

        <div>
          <h3 style="margin:0 0 8px;font-size:14px;color:var(--amber);">&#9654; Next Up to Mechanize for Release 1 (${sl.nextUpModules.length} Modules)</h3>
          <div class="table-wrap">
            <table class="data">
              <thead><tr><th>Target Module</th><th>Exact Release-1 Deliverable &amp; Governing Spec</th></tr></thead>
              <tbody>${nextRows}</tbody>
            </table>
          </div>
        </div>
      </div>

      <h3 style="margin:16px 0 8px;font-size:14px;">Governing Normative Chapters in Minimal Slice (${sliceDocs.length})</h3>
      <div class="cards-grid">${sliceDocs.map(renderDocCard).join("")}</div>
    `;

    document.getElementById("btn-slice-to-graph").addEventListener("click", () => {
      state.graphSliceIds = new Set(sl.nodeIds);
      state.graphShowLean = true;
      switchView("depsgraph");
    });
    document.querySelectorAll("#slice-body [data-goto]").forEach((el) => {
      el.addEventListener("click", () => selectNode(el.dataset.goto, false));
    });
    document.querySelectorAll("#slice-body [data-node]").forEach((el) => {
      el.addEventListener("click", () => selectNode(el.dataset.node, false));
    });
  }

  // ==================== VIEW 4: LIVE LEAN 4.37.1 OUTLINER ====================
  function renderOutliner() {
    const kinds = ["ALL", "theorem", "def", "structure", "inductive", "syntax"];
    document.getElementById("outliner-filters").innerHTML =
      kinds
        .map(
          (k) =>
            `<button type="button" class="pill ${state.declKindFilter === k ? "active" : ""}" data-dk="${k}">${
              k === "ALL" ? "All Declarations" : k + "s"
            }</button>`
        )
        .join("") +
      `<button type="button" class="pill ${state.onlyConstructive ? "active" : ""}" id="tog-only-constr"><code>#verify_constructive</code> Only (${S.verifiedConstructiveCount})</button>`;

    document.querySelectorAll("#outliner-filters [data-dk]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.declKindFilter = btn.dataset.dk;
        renderOutliner();
      });
    });
    document.getElementById("tog-only-constr").addEventListener("click", () => {
      state.onlyConstructive = !state.onlyConstructive;
      renderOutliner();
    });

    // Left module tree
    const treeHtml =
      `<div class="tree-item ${state.selectedLeanMod === "ALL" ? "active" : ""}" data-lmod="ALL">
        <span><b>All Modules (${S.leanModuleCount})</b></span>
        <span class="badge b-mech">${S.leanLines} LoC</span>
      </div>` +
      DATA.leanModules
        .map(
          (m) => `
        <div class="tree-item ${state.selectedLeanMod === m.moduleName ? "active" : ""}" data-lmod="${esc(
            m.moduleName
          )}">
          <span>${esc(m.moduleName)}</span>
          <span class="badge ${m.sorryLines.length === 0 ? "b-lean" : "b-rose"}">${m.lines}L &middot; ${
            m.verifiedCount
          }&#10003;</span>
        </div>`
        )
        .join("");
    const treeEl = document.getElementById("outliner-tree");
    treeEl.innerHTML = treeHtml;
    treeEl.querySelectorAll("[data-lmod]").forEach((el) => {
      el.addEventListener("click", () => {
        state.selectedLeanMod = el.dataset.lmod;
        if (el.dataset.lmod !== "ALL") {
          selectNode("lean:" + el.dataset.lmod, false);
        }
        renderOutliner();
      });
    });

    // Right declaration table
    const mods =
      state.selectedLeanMod === "ALL"
        ? DATA.leanModules
        : DATA.leanModules.filter((m) => m.moduleName === state.selectedLeanMod);

    const rows = [];
    mods.forEach((m) => {
      const govChips = (m.governedByDocs || [])
        .slice(0, 2)
        .map((g) => {
          const gd = docsByPath.get(g.relPath);
          return gd
            ? `<span class="badge b-violet" data-goto="${esc(gd.id)}" style="cursor:pointer;">${esc(gd.subStratum)}</span>`
            : "";
        })
        .join(" ");

      m.declarations.forEach((d) => {
        if (d.visibility === "private") return;
        if (state.declKindFilter !== "ALL" && d.kind !== state.declKindFilter) return;
        if (state.onlyConstructive && !d.verifiedConstructive) return;
        rows.push(`
          <tr class="row-click" data-goto="${esc(m.id)}">
            <td><code>${esc(d.kind)}</code></td>
            <td>
              <b><code>${esc(d.fullName)}</code></b>
              ${d.doc ? `<div style="font-size:11.2px;color:var(--fg-soft);margin-top:2px;">${esc(d.doc)}</div>` : ""}
              <div style="font-size:10.6px;color:var(--muted);font-family:var(--font-mono);margin-top:2px;">${esc(d.signature)}</div>
            </td>
            <td style="white-space:nowrap;"><a href="../${esc(m.relPath)}#L${d.line}">${esc(m.relPath)}:${d.line}</a></td>
            <td>
              ${
                d.verifiedConstructive
                  ? '<span class="badge b-mech">#verify_constructive</span>'
                  : '<span class="badge b-muted">public</span>'
              }
              ${govChips}
            </td>
          </tr>`);
      });
    });

    const noSymSummary = mods
      .flatMap((m) =>
        m.noSymbolGates.map(
          (g) =>
            `<span class="badge b-teal">${esc(m.moduleName)}: #assert_no_symbol ${esc(g.forbidden)} in ${g.targets.join(", ")}</span>`
        )
      )
      .join(" ");

    const detailEl = document.getElementById("outliner-detail");
    detailEl.innerHTML = `
      ${noSymSummary ? `<div style="margin-bottom:9px;display:flex;flex-wrap:wrap;gap:6px;">${noSymSummary}</div>` : ""}
      <div class="table-wrap">
        <table class="data">
          <thead><tr><th>Kind</th><th>Declaration, Docstring &amp; Signature</th><th>Source Location</th><th>Constructivity &amp; Spec</th></tr></thead>
          <tbody>${rows.join("") || `<tr><td colspan="4" style="color:var(--muted);">No declarations match filter.</td></tr>`}</tbody>
        </table>
      </div>
    `;
    detailEl.querySelectorAll("[data-goto]").forEach((el) => {
      el.addEventListener("click", (ev) => {
        ev.stopPropagation();
        selectNode(el.dataset.goto, false);
      });
    });
  }

  // ==================== GLOBAL SEARCH & KEYBOARD SHORTCUTS ====================
  const searchInput = document.getElementById("global-search");
  const searchBox = document.getElementById("search-results");

  const searchIndex = [];
  DATA.docs.forEach((d) => {
    if (d.kind === "index") return;
    searchIndex.push({
      label: `${d.subStratum} · ${d.title}`,
      sub: `${d.relPath} (${d.status})`,
      hay: (d.title + " " + d.summary + " " + d.relPath + " " + (d.anchors || []).join(" ")).toLowerCase(),
      action: () => {
        selectNode(d.id, false);
        if (d.kind === "archaeology") state.showArchInView1 = true;
        switchView("stratum");
      },
    });
  });
  DATA.leanModules.forEach((m) => {
    searchIndex.push({
      label: `Lean Module · ${m.moduleName}`,
      sub: `${m.relPath} (${m.lines} LoC, ${m.verifiedCount} #verify_constructive)`,
      hay: (m.moduleName + " " + m.summary + " " + m.relPath).toLowerCase(),
      action: () => {
        state.selectedLeanMod = m.moduleName;
        selectNode(m.id, false);
        switchView("outliner");
      },
    });
    m.declarations.forEach((d) => {
      if (d.visibility === "private") return;
      searchIndex.push({
        label: `${d.kind} ${d.fullName}`,
        sub: `${m.relPath}:${d.line}${d.verifiedConstructive ? " · #verify_constructive" : ""}`,
        hay: (d.fullName + " " + d.doc + " " + d.signature).toLowerCase(),
        action: () => {
          state.selectedLeanMod = m.moduleName;
          selectNode(m.id, false);
          switchView("outliner");
        },
      });
    });
  });

  searchInput.addEventListener("input", () => {
    const q = searchInput.value.trim().toLowerCase();
    if (!q) {
      searchBox.classList.remove("open");
      return;
    }
    const hits = searchIndex.filter((item) => item.hay.includes(q)).slice(0, 16);
    searchBox.innerHTML = hits.length
      ? hits
          .map(
            (h, i) => `
          <div class="search-hit" data-hit="${i}">
            <div class="search-hit-top"><span>${esc(h.label)}</span></div>
            <div class="search-hit-sub">${esc(h.sub)}</div>
          </div>`
          )
          .join("")
      : `<div style="padding:8px 10px;color:var(--muted);font-size:12px;">No matches for "${esc(q)}"</div>`;
    searchBox.classList.add("open");
    searchBox.querySelectorAll("[data-hit]").forEach((el) => {
      el.addEventListener("click", () => {
        hits[Number(el.dataset.hit)].action();
        searchBox.classList.remove("open");
        searchInput.value = "";
      });
    });
  });

  document.addEventListener("click", (ev) => {
    if (!ev.target.closest(".search-box")) searchBox.classList.remove("open");
  });

  document.addEventListener("keydown", (ev) => {
    const tag = (ev.target && ev.target.tagName) || "";
    if (tag === "INPUT" || tag === "TEXTAREA") {
      if (ev.key === "Escape") {
        ev.target.blur();
        searchBox.classList.remove("open");
      }
      return;
    }
    if (ev.key === "/") {
      ev.preventDefault();
      searchInput.focus();
    } else if (ev.key === "1") switchView("stratum");
    else if (ev.key === "2") switchView("depsgraph");
    else if (ev.key === "3") switchView("slicer");
    else if (ev.key === "4") switchView("outliner");
  });

  // Theme Toggle
  const themeBtn = document.getElementById("theme-btn");
  themeBtn.addEventListener("click", () => {
    const isLight = document.documentElement.getAttribute("data-theme") === "light";
    if (isLight) {
      document.documentElement.removeAttribute("data-theme");
      themeBtn.textContent = "Light";
    } else {
      document.documentElement.setAttribute("data-theme", "light");
      themeBtn.textContent = "Dark";
    }
  });

  // Initial render
  renderStratumView();
  renderInspector();
})();
</script>
</body>
</html>
"""


def compile_atlas_html(model: Dict[str, Any]) -> str:
    payload = json.dumps(model, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    # Escape `</script>` defensively inside JSON
    payload = payload.replace("</", "<\\/")
    return HTML_SHELL.replace("__ATLAS_JSON__", payload)


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Compile or verify dwwn's spec- & Lean-derived interactive Blender-Workspace Atlas."
    )
    default_root = Path(__file__).resolve().parent.parent
    parser.add_argument(
        "--root",
        type=Path,
        default=default_root,
        help="Root directory of the dwwn repository (default: parent of tools/).",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help="Output HTML file path (default: <root>/atlas/index.html).",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify that the existing atlas/index.html matches live sources byte-for-byte and exit 0/1.",
    )
    args = parser.parse_args(argv)

    root = args.root.resolve()
    out_path = (args.out or (root / "atlas" / "index.html")).resolve()

    model, errors = build_repository_model(root, None if args.check else out_path)
    if errors:
        for err in errors:
            print(f"build_atlas: ERROR: {err}", file=sys.stderr)
        return 1

    rendered = compile_atlas_html(model)
    s = model["summary"]

    if args.check:
        if not out_path.is_file():
            print(f"build_atlas --check: FAILED — missing {out_path}", file=sys.stderr)
            return 1
        existing = out_path.read_text(encoding="utf-8")
        if existing != rendered:
            print(
                f"build_atlas --check: FAILED — {out_path} is out of sync with live Markdown/Lean sources "
                f"(expected digest {s['sourceDigest']}). Run `python3 tools/build_atlas.py` to regenerate.",
                file=sys.stderr,
            )
            return 1
        print(
            f"build_atlas --check: OK (sha256:{s['sourceDigest']}, {s['totalMarkdownDocs']} docs, "
            f"{s['leanModuleCount']} Lean modules, {s['leanLines']} Lean LoC, "
            f"{s['verifiedConstructiveCount']} #verify_constructive gates, 0 broken links)"
        )
        return 0

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(rendered, encoding="utf-8")
    print(
        f"build_atlas: wrote {out_path} ({len(rendered):,} bytes, sha256:{s['sourceDigest']}, "
        f"{s['totalMarkdownDocs']} docs, {s['leanModuleCount']} Lean modules, "
        f"{s['leanLines']} Lean LoC, {s['verifiedConstructiveCount']} #verify_constructive gates)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
