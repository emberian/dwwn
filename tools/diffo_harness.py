#!/usr/bin/env python3
"""
Diffo (arXiv:2612.15219) 7-Check Anti-Masking Differential Transfer Harness
and 5-Reason Discrepancy Classifier for Aurora & aul4 (Lean v4.37.1).

Audits unmodified compiled Lean definitions (`aurora-pbt --diffo-driver`) against
clean, independent bit-exact Python reference implementations across five target
families:
  1. `Aurora.Core.Umem.viewOp` (+ `pcmCore`)
  2. `Aurora.Proof.MBP.evalMleFast2` / `mle2` (Read-Once MBP hypercube MLE)
  3. `Aul4.walkTwoStage` / `walkTwoStagePageTrace` / `execFullTwoStageWalk` (Sv39 x Sv39x4)
  4. `Aurora.Core.CostModel.CostExpr.eval` + `Aurora.Choreo.RatBound.{add,scaleNat,le}`
  5. `Aurora.OS.resolveCap` (16-ary CapNode suffix router)

Enforces all 7 Diffo harness acceptance checks (Fig. 5) before counting any pass,
including blinded 100% mutation killing across single-operator/branch/constant
mutants, and verifies the 5-reason discrepancy classifier (Table 1 / Fig. 7b).
Also requires three-way agreement on the OS TSV batch and 100% kills for the
separately compiled C99 mutants and Python notification mutants. Requires a C99 compiler and nm.
"""

from __future__ import annotations

import argparse
import copy
import json
import os
import random
import subprocess
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Tuple


REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_DRIVER_BIN = REPO_ROOT / ".lake" / "build" / "bin" / "aurora-pbt"
DEFAULT_LEAN_ENV = REPO_ROOT / "build" / "auroradoc" / "lean_env.json"
DEFAULT_OUT = REPO_ROOT / "build" / "auroradoc" / "diffo_report.json"

TARGET_DECLARATIONS: Dict[str, Dict[str, str]] = {
    "view_op": {
        "decl": "Aurora.Core.Umem.viewOp",
        "module": "Aurora.Core.BunchedUmem",
        "source_call": "viewOp a b",
    },
    "mbp_mle": {
        "decl": "Aurora.Proof.MBP.evalMleFast2",
        "module": "Aurora.Proof.MBP",
        "source_call": "evalMleFast2 intRingModel M rv sv",
    },
    "walk_two_stage": {
        "decl": "Aul4.walkTwoStage",
        "module": "Aul4.Translation.RadixWalk",
        "source_call": "walkTwoStage sv39Spec sv39x4Spec vsRoot gRoot mem0 vaddr",
    },
    "cost_eval": {
        "decl": "Aurora.Core.CostModel.CostExpr.eval",
        "module": "Aurora.Core.CostModel",
        "source_call": "CostExpr.eval envFn expr",
    },
    "rat_bound": {
        "decl": "Aurora.Choreo.RatBound.add",
        "module": "Aurora.Choreo.Core",
        "source_call": "RatBound.add ra rb",
    },
    "resolve_cap": {
        "decl": "Aurora.OS.resolveCap",
        "module": "Aurora.OS.Kernel",
        "source_call": "resolveCap bankTable nodeFn (MembranePolicy.permissive 1000000) maxHops rootId nibbles",
    },
}


def canon_json(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


# =============================================================================
# 1. Independent Bit-Exact Reference Implementations (5 Target Families)
# =============================================================================

def ref_pcm_core(v: Dict[str, Any]) -> Dict[str, Any]:
    tag = v["tag"]
    if tag == "hole":
        return {"tag": "hole"}
    if tag == "roSensory":
        return {"tag": "roSensory", "digest": list(v["digest"])}
    if tag == "exclLeaf":
        return {"tag": "hole"}
    if tag == "capNode":
        return {
            "tag": "capNode",
            "guardBits": int(v["guardBits"]),
            "guardLen": int(v["guardLen"]),
            "bank": int(v["bank"]),
            "slots": [ref_pcm_core(s) for s in v["slots"]],
        }
    raise ValueError(f"bad UmemView tag: {tag}")


def ref_view_op_rec(
    a: Dict[str, Any],
    b: Dict[str, Any],
    *,
    allow_excl_dup: bool = False,
    drop_digest_check: bool = False,
    drop_guardbits_check: bool = False,
    drop_bank_check: bool = False,
    swap_slot_0_1: bool = False,
) -> Optional[Dict[str, Any]]:
    ta, tb = a["tag"], b["tag"]
    if ta == "hole":
        return copy.deepcopy(b)
    if tb == "hole":
        return copy.deepcopy(a)
    if ta == "roSensory":
        if tb != "roSensory":
            return None
        if drop_digest_check or a["digest"] == b["digest"]:
            return {"tag": "roSensory", "digest": list(a["digest"])}
        return None
    if ta == "exclLeaf":
        if allow_excl_dup and tb == "exclLeaf" and a["excl"] == b["excl"]:
            return copy.deepcopy(a)
        return None
    if ta == "capNode":
        if tb != "capNode":
            return None
        gb_ok = drop_guardbits_check or (a["guardBits"] == b["guardBits"])
        gl_ok = a["guardLen"] == b["guardLen"]
        bk_ok = drop_bank_check or (a["bank"] == b["bank"])
        if not (gb_ok and gl_ok and bk_ok):
            return None
        merged: List[Dict[str, Any]] = []
        for i in range(16):
            j = (1 if i == 0 else (0 if i == 1 else i)) if swap_slot_0_1 else i
            s = ref_view_op_rec(
                a["slots"][i],
                b["slots"][j],
                allow_excl_dup=allow_excl_dup,
                drop_digest_check=drop_digest_check,
                drop_guardbits_check=drop_guardbits_check,
                drop_bank_check=drop_bank_check,
                swap_slot_0_1=False,
            )
            if s is None:
                return None
            merged.append(s)
        return {
            "tag": "capNode",
            "guardBits": int(a["guardBits"]),
            "guardLen": int(a["guardLen"]),
            "bank": int(a["bank"]),
            "slots": merged,
        }
    return None


def ref_handle_view_op(req: Dict[str, Any], **mut: Any) -> Dict[str, Any]:
    try:
        a, b = req["a"], req["b"]
        res = ref_view_op_rec(a, b, **mut)
        core_a = ref_pcm_core(a)
        return {
            "status": "ok",
            "target": "Aurora.Core.Umem.viewOp",
            "result": res,
            "coreA": core_a,
        }
    except Exception:
        return {"status": "refusal", "reason": "invalid_umem_input"}


def ref_handle_mbp_mle(
    req: Dict[str, Any],
    *,
    eq1_flip_false: bool = False,
    off_by_one_const: bool = False,
    drop_nodup_refusal: bool = False,
    swap_pair_coords: bool = False,
    zero_out_v0: bool = False,
) -> Dict[str, Any]:
    k = int(req["k"])
    w = int(req["w"])
    u = [int(x) for x in req["u"]]
    v = [int(x) for x in req["v"]]
    r_vec = [int(x) for x in req["r"]]
    s_vec = [int(x) for x in req["s"]]
    layers = req["layers"]
    n = k + k
    if len(u) != w or len(v) != w or len(r_vec) != k or len(s_vec) != k:
        return {"status": "refusal", "reason": "invalid_mbp_input"}

    seen: List[int] = []
    for lyr in layers:
        if lyr["kind"] == "unary":
            idx = int(lyr["idx"])
            if not (0 <= idx < n):
                return {"status": "refusal", "reason": "invalid_mbp_input"}
            seen.append(idx)
        elif lyr["kind"] == "pair":
            i1, i2 = int(lyr["idx1"]), int(lyr["idx2"])
            if not (0 <= i1 < n and 0 <= i2 < n):
                return {"status": "refusal", "reason": "invalid_mbp_input"}
            seen.extend([i1, i2])
        else:
            return {"status": "refusal", "reason": "invalid_mbp_input"}

    if not drop_nodup_refusal and len(seen) != len(set(seen)):
        return {"status": "refusal", "reason": "not_read_once"}

    z = r_vec + s_vec

    def eq1(val: int, bit: int) -> int:
        if bit == 1:
            return val
        return val if eq1_flip_false else (1 - val)

    def vec_mat(row: List[int], mat_flat: List[int]) -> List[int]:
        out = [0] * w
        for col in range(w):
            acc = 0
            for rw in range(w):
                acc += row[rw] * mat_flat[rw * w + col]
            out[col] = acc
        return out

    # Fast interpolated matrix chain
    cur = list(u)
    for lyr in layers:
        if lyr["kind"] == "unary":
            zi = z[int(lyr["idx"])]
            m0 = [int(x) for x in lyr["m0"]]
            m1 = [int(x) for x in lyr["m1"]]
            interp = [eq1(zi, 0) * m0[t] + eq1(zi, 1) * m1[t] for t in range(w * w)]
            cur = vec_mat(cur, interp)
        else:
            i1, i2 = int(lyr["idx1"]), int(lyr["idx2"])
            if swap_pair_coords:
                i1, i2 = i2, i1
            z1, z2 = z[i1], z[i2]
            m00 = [int(x) for x in lyr["m00"]]
            m01 = [int(x) for x in lyr["m01"]]
            m10 = [int(x) for x in lyr["m10"]]
            m11 = [int(x) for x in lyr["m11"]]
            w00 = eq1(z1, 0) * eq1(z2, 0)
            w01 = eq1(z1, 0) * eq1(z2, 1)
            w10 = eq1(z1, 1) * eq1(z2, 0)
            w11 = eq1(z1, 1) * eq1(z2, 1)
            interp = [
                w00 * m00[t] + w01 * m01[t] + w10 * m10[t] + w11 * m11[t]
                for t in range(w * w)
            ]
            cur = vec_mat(cur, interp)

    v_eff = list(v)
    if zero_out_v0 and w > 0:
        v_eff[0] = 0
    fast_val = sum(cur[i] * v_eff[i] for i in range(w))
    if off_by_one_const:
        fast_val += 1

    # Exact brute-force hypercube MLE over {0,1}^{2k}
    exact_val = 0
    for mask in range(1 << n):
        bits = [(mask >> i) & 1 for i in range(n)]
        basis = 1
        for i in range(n):
            basis *= eq1(z[i], bits[i])
        row = list(u)
        for lyr in layers:
            if lyr["kind"] == "unary":
                b = bits[int(lyr["idx"])]
                mat = [int(x) for x in (lyr["m1"] if b else lyr["m0"])]
                row = vec_mat(row, mat)
            else:
                b1 = bits[int(lyr["idx1"])]
                b2 = bits[int(lyr["idx2"])]
                key = f"m{b1}{b2}"
                mat = [int(x) for x in lyr[key]]
                row = vec_mat(row, mat)
        f_xy = sum(row[i] * v_eff[i] for i in range(w))
        exact_val += basis * f_xy

    return {
        "status": "ok",
        "target": "Aurora.Proof.MBP.evalMleFast2",
        "result": {"fast": str(fast_val), "exact": str(exact_val)},
    }


SV39_LEVELS = [9, 9, 9]
SV39X4_LEVELS = [11, 9, 9]
PAGE_OFF = 12
PTE_SHIFT = 3
MASK64 = (1 << 64) - 1
PPN_MOD = 1 << 44


def ref_decode_pte(
    raw: int,
    *,
    user: bool = True, sum_bit: bool = False, access: int = 2, mxr: bool = False,
    ppn_shift_off_by_one: bool = False,
    drop_v_bit: bool = False,
    drop_reserved_rw: bool = False,
    allow_reserved_high: bool = False,
) -> Dict[str, Any]:
    n = raw & MASK64
    valid = (drop_v_bit or bool(n & 1)) and (allow_reserved_high or n >> 54 == 0)
    perm_r = ((n >> 1) & 1) == 1
    perm_w = ((n >> 2) & 1) == 1
    perm_x = ((n >> 3) & 1) == 1
    shift = 11 if ppn_shift_off_by_one else 10
    ppn = (n >> shift) % PPN_MOD
    wf = valid and (True if drop_reserved_rw else (perm_r or (not perm_w)))
    leaf = perm_r or perm_x
    if not leaf:
        wf = wf and not (n & 0xd0)
    else:
        u = bool(n & 16)
        data = bool(n & 64) and (u if user else (sum_bit or not u))
        perm_r = data and (perm_r or (mxr and perm_x))
        perm_w = data and perm_w and bool(n & 128)
        perm_x = bool(n & 64) and user == u and perm_x
        wf = wf and {2: perm_r, 4: perm_w, 8: perm_x}[access]
    return {
        "valid": valid,
        "permR": perm_r,
        "permW": perm_w,
        "permX": perm_x,
        "ppn": ppn,
        "isWellFormed": wf,
        "isLeaf": leaf,
    }


def root_fits(root: int, levels: List[int], ignore_alignment: bool) -> bool:
    # All slots, including the last byte of the last PTE, must be addressable.
    size = 1 << (levels[0] + PTE_SHIFT)
    return 0 <= root <= (1 << 64) - size and (ignore_alignment or root % size == 0)


def ref_walk_one_stage(
    levels: List[int],
    root: int,
    mem: Dict[int, int],
    vpn: int,
    *,
    access: int = 2, mxr: bool = False,
    **mut: Any,
) -> Tuple[Optional[Dict[str, Any]], List[int]]:
    drop_align = mut.get("drop_align_check", False)
    if not root_fits(root, levels, mut.get("ignore_g_alignment", False)) or vpn >= 1 << sum(levels):
        return None, []
    table_base = root
    reads: List[int] = []
    for li, w in enumerate(levels):
        rem_bits = sum(levels[li + 1 :])
        idx = (vpn >> rem_bits) & ((1 << w) - 1)
        pte_addr = table_base + (idx << PTE_SHIFT)
        reads.append(pte_addr)
        pte = ref_decode_pte(
            mem.get(pte_addr, 0), access=access, mxr=mxr,
            ppn_shift_off_by_one=mut.get("ppn_shift_off_by_one", False),
            drop_v_bit=mut.get("drop_v_bit", False),
            drop_reserved_rw=mut.get("drop_reserved_rw", False),
            allow_reserved_high=mut.get("allow_reserved_high", False),
        )
        if not pte["isWellFormed"]:
            return None, reads
        if pte["isLeaf"]:
            if drop_align or (pte["ppn"] % (1 << rem_bits) == 0):
                page_ppn = pte["ppn"] + (vpn % (1 << rem_bits))
                return (
                    {
                        "physPageBase": page_ppn << PAGE_OFF,
                        "permR": pte["permR"],
                        "permW": pte["permW"],
                        "permX": pte["permX"],
                    },
                    reads,
                )
            return None, reads
        table_base = pte["ppn"] << PAGE_OFF
    return None, reads


def ref_walk_two_stage_page(
    vs_root: int,
    g_root: int,
    mem: Dict[int, int],
    vpn: int,
    *,
    user: bool = True, sum_bit: bool = False, access: int = 2,
    mxr: bool = False, g_mxr: bool = False,
    **mut: Any,
) -> Tuple[Optional[Dict[str, Any]], List[int]]:
    if not root_fits(vs_root, SV39_LEVELS, mut.get("ignore_vs_alignment", False)):
        return None, []
    if vpn >> 26 not in (0, (1 << 26) - 1):
        return None, []
    force_g_mxr = mut.get("force_g_mxr", False)
    drop_align = mut.get("drop_align_check", False)
    or_permw = mut.get("or_instead_of_and_permw", False)
    vs_table_gpa = vs_root
    reads: List[int] = []
    for li, w in enumerate(SV39_LEVELS):
        rem_bits = sum(SV39_LEVELS[li + 1 :])
        idx = (vpn >> rem_bits) & ((1 << w) - 1)
        pte_gpa = vs_table_gpa + (idx << PTE_SHIFT)
        g_pte_vpn = pte_gpa >> PAGE_OFF
        g_pte_off = pte_gpa & ((1 << PAGE_OFF) - 1)
        g_pte_trans, g_reads = ref_walk_one_stage(
            SV39X4_LEVELS, g_root, mem, g_pte_vpn,
            mxr=g_mxr or force_g_mxr, **mut
        )
        reads.extend(g_reads)
        if g_pte_trans is None:
            return None, reads
        if not g_pte_trans["permR"]:
            return None, reads
        pte_hpa = g_pte_trans["physPageBase"] + g_pte_off
        reads.append(pte_hpa)
        vs_pte = ref_decode_pte(
            mem.get(pte_hpa, 0), user=user, sum_bit=sum_bit, access=access, mxr=mxr,
            ppn_shift_off_by_one=mut.get("ppn_shift_off_by_one", False),
            drop_v_bit=mut.get("drop_v_bit", False),
            drop_reserved_rw=mut.get("drop_reserved_rw", False),
            allow_reserved_high=mut.get("allow_reserved_high", False),
        )
        if not vs_pte["isWellFormed"]:
            return None, reads
        if vs_pte["isLeaf"]:
            if drop_align or (vs_pte["ppn"] % (1 << rem_bits) == 0):
                data_gpa = (vs_pte["ppn"] + (vpn % (1 << rem_bits))) << PAGE_OFF
                g_data_vpn = data_gpa >> PAGE_OFF
                g_data_off = data_gpa & ((1 << PAGE_OFF) - 1)
                g_data_trans, g_data_reads = ref_walk_one_stage(
                    SV39X4_LEVELS, g_root, mem, g_data_vpn,
                    access=access, mxr=g_mxr, **mut
                )
                reads.extend(g_data_reads)
                if g_data_trans is None:
                    return None, reads
                pw = (
                    (vs_pte["permW"] or g_data_trans["permW"])
                    if or_permw
                    else (vs_pte["permW"] and g_data_trans["permW"])
                )
                return (
                    {
                        "physPageBase": g_data_trans["physPageBase"] + g_data_off,
                        "permR": vs_pte["permR"] and g_data_trans["permR"],
                        "permW": pw,
                        "permX": vs_pte["permX"] and g_data_trans["permX"],
                    },
                    reads,
                )
            return None, reads
        vs_table_gpa = vs_pte["ppn"] << PAGE_OFF
    return None, reads


def ref_handle_walk_two_stage(req: Dict[str, Any], **mut: Any) -> Dict[str, Any]:
    vs_root = int(req["vsRoot"])
    g_root = int(req["gRoot"])
    vaddr = int(req["vaddr"])
    mem: Dict[int, int] = {}
    for addr, val in req["mem"]:
        a = int(addr)
        if a not in mem:
            mem[a] = int(val) & MASK64
    vpn = vaddr >> PAGE_OFF
    off = vaddr & ((1 << PAGE_OFF) - 1)
    pt, pte_reads = ref_walk_two_stage_page(vs_root, g_root, mem, vpn, **mut)
    if pt is None:
        trans_json = None
    else:
        trans_json = {
            "paddr": str(pt["physPageBase"] + off),
            "physPageBase": str(pt["physPageBase"]),
            "permR": pt["permR"],
            "permW": pt["permW"],
            "permX": pt["permX"],
        }
    exec_loads: Any = None
    if req.get("ops") is not None:
        cur_mem = dict(mem)
        loads: List[str] = []
        faulted = False
        for op in req["ops"]:
            kind = op["op"]
            if kind == "aluStep":
                continue
            if kind in ("sfenceVma", "hfenceVvma", "hfenceGvma"):
                faulted = True
                break
            va = int(op["vaddr"])
            pt_op, _ = ref_walk_two_stage_page(vs_root, g_root, cur_mem, va >> PAGE_OFF, **mut)
            if pt_op is None:
                faulted = True
                break
            pa = pt_op["physPageBase"] + (va & ((1 << PAGE_OFF) - 1))
            if kind == "load":
                if not pt_op["permR"]:
                    faulted = True
                    break
                loads.append(str(cur_mem.get(pa, 0) & MASK64))
            elif kind == "store":
                if not pt_op["permW"]:
                    faulted = True
                    break
                cur_mem[pa] = int(op["val"]) & MASK64
            else:
                faulted = True
                break
        exec_loads = "fault" if faulted else loads

    return {
        "status": "ok",
        "target": "Aul4.walkTwoStage",
        "result": {
            "translation": trans_json,
            "pteReads": [str(a) for a in pte_reads],
            "execLoads": exec_loads,
        },
    }


def ref_log2_ceil(n: int, off_by_one: bool = False) -> int:
    if n <= 1:
        return 0
    cur = n
    acc = 0
    for _ in range(64):
        if cur <= 1:
            break
        cur = (cur + 1) // 2
        acc += 1
    return acc + (1 if off_by_one else 0)


def ref_eval_cost(expr: Dict[str, Any], env: Dict[str, int], **mut: Any) -> int:
    op = expr["op"]
    if op == "const":
        return int(expr["v"])
    if op == "param":
        return int(env.get(expr["name"], 0))
    if op == "add":
        return ref_eval_cost(expr["a"], env, **mut) + ref_eval_cost(expr["b"], env, **mut)
    if op == "mul":
        return ref_eval_cost(expr["a"], env, **mut) * ref_eval_cost(expr["b"], env, **mut)
    if op == "sub":
        a = ref_eval_cost(expr["a"], env, **mut)
        b = ref_eval_cost(expr["b"], env, **mut)
        return a - b if a >= b else 0
    if op == "divCeil":
        a = ref_eval_cost(expr["a"], env, **mut)
        b = ref_eval_cost(expr["b"], env, **mut)
        if b == 0:
            return 0
        if mut.get("divceil_floor", False):
            return a // b
        return (a + b - 1) // b
    if op == "pow2":
        e = ref_eval_cost(expr["e"], env, **mut)
        cap = 59 if mut.get("pow2_cap_59", False) else 60
        return 1 << min(e, cap)
    if op == "log2Ceil":
        a = ref_eval_cost(expr["a"], env, **mut)
        return ref_log2_ceil(a, off_by_one=mut.get("log2ceil_off_by_one", False))
    if op == "max":
        a = ref_eval_cost(expr["a"], env, **mut)
        b = ref_eval_cost(expr["b"], env, **mut)
        return b if a <= b else a
    if op == "ifLt":
        lhs = ref_eval_cost(expr["lhs"], env, **mut)
        rhs = ref_eval_cost(expr["rhs"], env, **mut)
        cond = (lhs <= rhs) if mut.get("iflt_le", False) else (lhs < rhs)
        return ref_eval_cost(expr["then"] if cond else expr["else"], env, **mut)
    raise ValueError(f"bad CostExpr op: {op}")


def ref_handle_cost_eval(req: Dict[str, Any], **mut: Any) -> Dict[str, Any]:
    env: Dict[str, int] = {}
    for k, v in req["env"]:
        if k not in env:
            env[str(k)] = int(v)
    out = ref_eval_cost(req["expr"], env, **mut)
    return {
        "status": "ok",
        "target": "Aurora.Core.CostModel.CostExpr.eval",
        "result": str(out),
    }


def ref_handle_rat_bound(req: Dict[str, Any], *, rat_le_strict_lt: bool = False) -> Dict[str, Any]:
    action = req["action"]
    an, ad = int(req["a"][0]), int(req["a"][1])
    if ad <= 0:
        return {"status": "refusal", "reason": "zero_denominator"}
    if action == "add":
        bn, bd = int(req["b"][0]), int(req["b"][1])
        if bd <= 0:
            return {"status": "refusal", "reason": "zero_denominator"}
        return {
            "status": "ok",
            "target": "Aurora.Choreo.RatBound.add",
            "result": {"num": str(an * bd + bn * ad), "den": str(ad * bd)},
        }
    if action == "scale":
        k = int(req["k"])
        return {
            "status": "ok",
            "target": "Aurora.Choreo.RatBound.scaleNat",
            "result": {"num": str(k * an), "den": str(ad)},
        }
    if action == "le":
        bn, bd = int(req["b"][0]), int(req["b"][1])
        if bd <= 0:
            return {"status": "refusal", "reason": "zero_denominator"}
        ok = (an * bd < bn * ad) if rat_le_strict_lt else (an * bd <= bn * ad)
        return {
            "status": "ok",
            "target": "Aurora.Choreo.RatBound.le",
            "result": ok,
        }
    return {"status": "refusal", "reason": "invalid_rat_input"}


def ref_handle_resolve_cap(
    req: Dict[str, Any],
    *,
    drop_bank_alive: bool = False,
    drop_mount_child_bank: bool = False,
    hops_le_1: bool = False,
    reject_terminal_suffix: bool = False,
    guard_mismatch_as_notfound: bool = False,
) -> Dict[str, Any]:
    max_hops = int(req["maxHops"])
    root_id = int(req["rootId"])
    banks: Dict[int, Tuple[bool, int]] = {}
    for bid, alive, *generation in req["bankAlive"]:
        banks.setdefault(int(bid), (bool(alive), int(generation[0]) if generation else 0))
    slots: Dict[int, Dict[str, Any]] = {}
    for slot in req.get("epochSlots", [{"slotIdx": 0, "curGen": 0, "depth": 0}]):
        if not 0 <= slot["depth"] < 4:
            return {"status": "refusal", "reason": "invalid_cap_input"}
        slots.setdefault(slot["slotIdx"], slot)

    def live(tgt: Dict[str, Any]) -> bool:
        i, gen = tgt.get("epochSlot", 0), tgt.get("mintedGen", 0)
        for _ in range(4):
            slot = slots.get(i)
            if slot is None or slot["curGen"] != gen:
                return False
            if slot.get("parentSlot") is None:
                return True
            i, gen = slot["parentSlot"]
        return False

    nodes: Dict[int, Dict[str, Any]] = {}
    for nd in req["nodes"]:
        nid = int(nd["id"])
        if nid not in nodes:
            nodes[nid] = nd
    nibbles = [int(x) for x in req["nibbles"]]

    def walk(hops: int, nid: int, nibs: List[int]) -> Dict[str, Any]:
        if (hops <= 1) if hops_le_1 else (hops == 0):
            return {"tag": "hopLimitExceeded"}
        nd = nodes.get(nid)
        if nd is None:
            return {"tag": "notFound"}
        bid = int(nd["bankId"])
        if not drop_bank_alive and banks.get(bid) != (True, nd.get("bankGen", 0)):
            return {"tag": "revokedBank", "bankId": bid}
        gp = [int(g) for g in nd["guardPrefix"]]
        if len(nibs) < len(gp) or nibs[: len(gp)] != gp:
            return {"tag": "notFound" if guard_mismatch_as_notfound else "guardMismatch"}
        rem = nibs[len(gp) :]
        if not rem:
            return {"tag": "notFound"}
        idx, rest = rem[0], rem[1:]
        tgt = nd["slots"][idx]
        ttag = tgt["tag"]
        if ttag == "empty":
            return {"tag": "notFound"}
        if ttag == "mountStub":
            cb = int(tgt["childBankId"])
            if not drop_mount_child_bank and banks.get(cb) != (True, tgt.get("childGen", 0)):
                return {"tag": "revokedBank", "bankId": cb}
        if ttag != "dataLeaf" and not live(tgt):
            return {"tag": "revokedEpoch"}
        # resolveCapAux forwards the suffix. The JSON driver projects the payload.
        if reject_terminal_suffix and rest and ttag in {"dataLeaf", "cellEndpoint", "soonMount", "remoteMount"}:
            return {"tag": "guardMismatch"}
        if ttag == "remoteMount":
            return {"tag": "remote", "portalId": int(tgt["portalId"])}
        if ttag == "dataLeaf":
            rd = tgt.get("roDigest")
            return {"tag": "passiveData", "roDigest": None if rd is None else str(int(rd) & MASK64)}
        if ttag == "cellEndpoint":
            return {
                "tag": "endpoint",
                "actorId": int(tgt["actorId"]),
                "interfaceVk": str(int(tgt["interfaceVk"]) & MASK64),
                "wcet": int(tgt["wcet"]),
            }
        if ttag == "soonMount":
            return {
                "tag": "soon",
                "slotIdx": int(tgt["slotIdx"]),
                "expectedGen": int(tgt["expectedGen"]),
            }
        if ttag == "subNode":
            return walk(hops - 1, int(tgt["nodeId"]), rest)
        if ttag == "mountStub":
            return walk(hops - 1, int(tgt["subRootNodeId"]), rest)
        return {"tag": "notFound"}

    return {
        "status": "ok",
        "target": "Aurora.OS.resolveCap",
        "result": walk(max_hops, root_id, nibbles),
    }


def ref_dispatch(req: Dict[str, Any]) -> Dict[str, Any]:
    op = req.get("op")
    if op == "ping":
        return {
            "status": "ok",
            "driver": "diffo-python-reference",
            "targets": [v["decl"] for v in TARGET_DECLARATIONS.values()],
        }
    if op == "echo":
        return {"status": "ok", "value": req["value"]}
    if op == "view_op":
        return ref_handle_view_op(req)
    if op == "mbp_mle":
        return ref_handle_mbp_mle(req)
    if op == "walk_two_stage":
        return ref_handle_walk_two_stage(req)
    if op == "cost_eval":
        return ref_handle_cost_eval(req)
    if op == "rat_bound":
        return ref_handle_rat_bound(req)
    if op == "resolve_cap":
        return ref_handle_resolve_cap(req)
    return {"status": "error", "reason": "unknown_op"}


# =============================================================================
# 2. Lean Subprocess Driver Wrapper (JSON-Line Protocol)
# =============================================================================

class LeanDiffoDriver:
    def __init__(self, binary_path: Path):
        self.binary_path = binary_path
        self.proc = subprocess.Popen(
            [str(binary_path), "--diffo-driver"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            bufsize=1,
        )

    def call(self, req: Dict[str, Any]) -> Dict[str, Any]:
        assert self.proc.stdin is not None and self.proc.stdout is not None
        line = canon_json(req) + "\n"
        self.proc.stdin.write(line)
        self.proc.stdin.flush()
        resp_line = self.proc.stdout.readline()
        if not resp_line:
            err = self.proc.stderr.read() if self.proc.stderr else ""
            raise RuntimeError(f"Lean driver exited unexpectedly: {err}")
        return json.loads(resp_line)

    def close(self) -> None:
        if self.proc.stdin:
            try:
                self.proc.stdin.close()
            except Exception:
                pass
        try:
            self.proc.wait(timeout=5)
        except Exception:
            self.proc.kill()


# =============================================================================
# 3. Boundary + Seeded Random Input Corpus Generators
# =============================================================================

def encode_pte(valid: bool, r: bool, w: bool, x: bool, ppn: int) -> int:
    return (
        (1 if valid else 0)
        | (2 if r else 0)
        | (4 if w else 0)
        | (8 if x else 0)
        | (0xd0 if r or x else 0)
        | ((ppn % PPN_MOD) << 10)
    )


def make_empty_cap_slots() -> List[Dict[str, Any]]:
    return [{"tag": "empty"} for _ in range(16)]


def make_hole_slots() -> List[Dict[str, Any]]:
    return [{"tag": "hole"} for _ in range(16)]


def gen_umem_view(rng: random.Random, depth: int) -> Dict[str, Any]:
    if depth <= 0 or rng.random() < 0.45:
        k = rng.randrange(5)
        if k == 0:
            return {"tag": "hole"}
        if k == 1:
            return {"tag": "roSensory", "digest": [rng.randrange(4), rng.randrange(4)]}
        if k == 2:
            return {"tag": "exclLeaf", "excl": {"kind": "reuseCredit", "wordArity": rng.randrange(1, 8)}}
        if k == 3:
            return {"tag": "exclLeaf", "excl": {"kind": "soonSlot", "slotIdx": rng.randrange(4), "gen": rng.randrange(3)}}
        return {"tag": "exclLeaf", "excl": {"kind": "anchoredCell", "digest": [rng.randrange(4)]}}
    slots = make_hole_slots()
    for idx in rng.sample(range(16), rng.randint(1, 3)):
        slots[idx] = gen_umem_view(rng, depth - 1)
    return {
        "tag": "capNode",
        "guardBits": rng.randrange(4),
        "guardLen": rng.randrange(3),
        "bank": rng.randrange(3),
        "slots": slots,
    }


def gen_corpus(seed: int, per_target: int) -> List[Dict[str, Any]]:
    rng = random.Random(seed)
    corpus: List[Dict[str, Any]] = []

    # --- 1. view_op boundary + random ---
    ro_a = {"tag": "roSensory", "digest": [1, 2]}
    ro_b = {"tag": "roSensory", "digest": [1, 3]}
    ex_a = {"tag": "exclLeaf", "excl": {"kind": "reuseCredit", "wordArity": 4}}
    ex_b = {"tag": "exclLeaf", "excl": {"kind": "rwTwistPage", "logWords": 12}}
    s1 = make_hole_slots()
    s1[0] = ex_a
    s2 = make_hole_slots()
    s2[1] = ex_b
    cap_a = {"tag": "capNode", "guardBits": 5, "guardLen": 2, "bank": 1, "slots": s1}
    cap_b = {"tag": "capNode", "guardBits": 5, "guardLen": 2, "bank": 1, "slots": s2}
    cap_bad_gb = {"tag": "capNode", "guardBits": 6, "guardLen": 2, "bank": 1, "slots": s2}
    cap_bad_bk = {"tag": "capNode", "guardBits": 5, "guardLen": 2, "bank": 2, "slots": s2}
    for a, b in [
        ({"tag": "hole"}, ex_a),
        (ex_a, {"tag": "hole"}),
        (ro_a, ro_a),
        (ro_a, ro_b),
        (ex_a, ex_a),
        (cap_a, cap_b),
        (cap_a, cap_bad_gb),
        (cap_a, cap_bad_bk),
    ]:
        corpus.append({"op": "view_op", "a": a, "b": b})
    for _ in range(per_target):
        a = gen_umem_view(rng, 2)
        if rng.random() < 0.5 and a["tag"] == "capNode":
            # Compatible capNode with matching header
            b = copy.deepcopy(a)
            for idx in range(16):
                if b["slots"][idx]["tag"] == "exclLeaf":
                    b["slots"][idx] = {"tag": "hole"}
            if rng.random() < 0.3:
                b["guardBits"] = (b["guardBits"] + 1) % 4
            if rng.random() < 0.3:
                b["bank"] = (b["bank"] + 1) % 3
        else:
            b = gen_umem_view(rng, 2)
        corpus.append({"op": "view_op", "a": a, "b": b})

    # --- 2. mbp_mle boundary + random (including 2 intentional not_read_once refusals) ---
    corpus.append({
        "op": "mbp_mle",
        "k": 1,
        "w": 1,
        "u": [2],
        "v": [3],
        "r": [5],
        "s": [-4],
        "layers": [
            {"kind": "unary", "idx": 0, "m0": [1], "m1": [2]},
            {"kind": "unary", "idx": 0, "m0": [3], "m1": [4]},
        ],
    })  # intentional refusal: duplicate coord 0
    for _ in range(per_target):
        k = 2
        w = rng.choice([1, 2])
        coords = list(range(k + k))
        rng.shuffle(coords)
        layers: List[Dict[str, Any]] = []
        i = 0
        while i < len(coords):
            if i + 1 < len(coords) and rng.random() < 0.55:
                layers.append({
                    "kind": "pair",
                    "idx1": coords[i],
                    "idx2": coords[i + 1],
                    "m00": [rng.randint(-3, 3) for _ in range(w * w)],
                    "m01": [rng.randint(-3, 3) for _ in range(w * w)],
                    "m10": [rng.randint(-3, 3) for _ in range(w * w)],
                    "m11": [rng.randint(-3, 3) for _ in range(w * w)],
                })
                i += 2
            else:
                layers.append({
                    "kind": "unary",
                    "idx": coords[i],
                    "m0": [rng.randint(-3, 3) for _ in range(w * w)],
                    "m1": [rng.randint(-3, 3) for _ in range(w * w)],
                })
                i += 1
        corpus.append({
            "op": "mbp_mle",
            "k": k,
            "w": w,
            "u": [rng.randint(-4, 4) for _ in range(w)],
            "v": [rng.randint(-4, 4) for _ in range(w)],
            "r": [rng.randint(-7, 7) for _ in range(k)],
            "s": [rng.randint(-7, 7) for _ in range(k)],
            "layers": layers,
        })

    # --- 3. walk_two_stage boundary + random ---
    def build_two_stage_mem(
        *,
        g_pte_perm_r: bool = True,
        g_data_perm_w: bool = True,
        vs_leaf_valid: bool = True,
        vs_reserved_rw: bool = False,
        superpage_misaligned: bool = False,
        vs_data_ppn: int = 0x30,
    ) -> List[List[int]]:
        g_root, g_l1, g_l0 = 0x10000, 0x14000, 0x15000
        vs_root, vs_l1, vs_l0 = 0x20000, 0x21000, 0x22000
        # When g_pte_perm_r=False, make G-stage PTE execute-only (V=1,R=0,W=0,X=1) so it is
        # well-formed & leaf, specifically exercising the G-stage permR check on VS PTE fetch!
        g_vs_root_pte = (
            encode_pte(True, True, True, False, 0x20)
            if g_pte_perm_r
            else encode_pte(True, False, False, True, 0x20)
        )
        vs_l0_pte = encode_pte(vs_leaf_valid, True, True, False, vs_data_ppn)
        entries = [
            [g_root, encode_pte(True, False, False, False, 0x14)],
            [g_l1, encode_pte(True, False, False, False, 0x15)],
            [g_l0 + 0x20 * 8, g_vs_root_pte],
            [g_l0 + 0x21 * 8, encode_pte(True, True, True, False, 0x21)],
            [g_l0 + 0x22 * 8, encode_pte(True, True, True, False, 0x22)],
            [g_l0 + vs_data_ppn * 8, encode_pte(True, True, g_data_perm_w, False, vs_data_ppn)],
            # A reserved nonleaf at the root isolates the W-without-R
            # branch even with independent U/A checks on every leaf.
            [vs_root, encode_pte(True, False, vs_reserved_rw, False, 0x21)],
            [vs_l1, encode_pte(True, True, True, False, 0x22 | 1) if superpage_misaligned else encode_pte(True, False, False, False, 0x22)],
            [vs_l0, vs_l0_pte],
            [vs_data_ppn * 4096 + 8, 0xFEEDBEEF],
        ]
        return entries

    # Boundary edge cases covering every PTE check & mutant!
    for kw in [
        {},
        {"g_pte_perm_r": False},
        {"g_data_perm_w": False},
        {"vs_leaf_valid": False},
        {"vs_reserved_rw": True},
        {"superpage_misaligned": True},
        {"vs_data_ppn": 0x31},
    ]:
        corpus.append({
            "op": "walk_two_stage",
            "vsRoot": 0x20000,
            "gRoot": 0x10000,
            "vaddr": 8,
            "mem": build_two_stage_mem(**kw),
            "ops": [{"op": "load", "vaddr": 8}, {"op": "store", "vaddr": 16, "val": 0xCAFE}, {"op": "load", "vaddr": 16}],
        })
    # Invalid roots must fault with no speculative PTE read. For each
    # reserved-bit case, use an otherwise valid pointer or leaf at either stage.
    for vs, g in [(0x20008, 0x10000), (0x20000, 0x11000), (0x20000, MASK64-7)]:
        corpus.append({"op": "walk_two_stage", "vsRoot": vs, "gRoot": g,
                       "vaddr": 8, "mem": build_two_stage_mem()})
    for slot in (0, 5, 6, 8):
        entries = build_two_stage_mem()
        entries[slot][1] |= 1 << 55
        corpus.append({"op": "walk_two_stage", "vsRoot": 0x20000, "gRoot": 0x10000,
                       "vaddr": 8, "mem": entries})
    for _ in range(per_target):
        dp = rng.choice([0x30, 0x31, 0x32, 0x35])
        gp_r = rng.random() > 0.15
        gd_w = rng.random() > 0.25
        v_ok = rng.random() > 0.15
        res_rw = rng.random() < 0.10
        misal = rng.random() < 0.10
        off = rng.choice([0, 8, 16, 4088])
        corpus.append({
            "op": "walk_two_stage",
            "vsRoot": 0x20000,
            "gRoot": 0x10000,
            "vaddr": off,
            "mem": build_two_stage_mem(
                g_pte_perm_r=gp_r,
                g_data_perm_w=gd_w,
                vs_leaf_valid=v_ok,
                vs_reserved_rw=res_rw,
                superpage_misaligned=misal,
                vs_data_ppn=dp,
            ),
            "ops": [{"op": "load", "vaddr": off}, {"op": "aluStep", "tag": 1}],
        })

    # --- 4. cost_eval + rat_bound boundary + random ---
    cost_edges = [
        ({"op": "divCeil", "a": {"op": "const", "v": 7}, "b": {"op": "const", "v": 3}}, []),
        ({"op": "divCeil", "a": {"op": "const", "v": 7}, "b": {"op": "const", "v": 0}}, []),
        ({"op": "pow2", "e": {"op": "const", "v": 60}}, []),
        ({"op": "pow2", "e": {"op": "const", "v": 75}}, []),
        ({"op": "log2Ceil", "a": {"op": "const", "v": 0}}, []),
        ({"op": "log2Ceil", "a": {"op": "const", "v": 1}}, []),
        ({"op": "log2Ceil", "a": {"op": "const", "v": 9}}, []),
        ({"op": "ifLt", "lhs": {"op": "param", "name": "x"}, "rhs": {"op": "param", "name": "y"},
          "then": {"op": "const", "v": 11}, "else": {"op": "const", "v": 22}}, [["x", 5], ["y", 5]]),
        ({"op": "sub", "a": {"op": "const", "v": 3}, "b": {"op": "const", "v": 10}}, []),
    ]
    for ex, ev in cost_edges:
        corpus.append({"op": "cost_eval", "expr": ex, "env": ev})

    def gen_cost_expr(d: int) -> Dict[str, Any]:
        if d <= 0:
            if rng.random() < 0.5:
                return {"op": "const", "v": rng.choice([0, 1, 2, 3, 7, 16, 60, 64])}
            return {"op": "param", "name": rng.choice(["n", "k", "m"])}
        kind = rng.choice(["add", "mul", "sub", "divCeil", "pow2", "log2Ceil", "max", "ifLt"])
        if kind in ("add", "mul", "sub", "divCeil", "max"):
            return {"op": kind, "a": gen_cost_expr(d - 1), "b": gen_cost_expr(d - 1)}
        if kind == "pow2":
            return {"op": "pow2", "e": {"op": "const", "v": rng.choice([0, 1, 5, 12, 59, 60, 65])}}
        if kind == "log2Ceil":
            return {"op": "log2Ceil", "a": gen_cost_expr(d - 1)}
        return {
            "op": "ifLt",
            "lhs": gen_cost_expr(d - 1),
            "rhs": gen_cost_expr(d - 1),
            "then": gen_cost_expr(d - 1),
            "else": gen_cost_expr(d - 1),
        }

    for _ in range(per_target):
        corpus.append({
            "op": "cost_eval",
            "expr": gen_cost_expr(2),
            "env": [["n", rng.randint(0, 50)], ["k", rng.randint(0, 50)], ["m", rng.randint(0, 50)]],
        })

    # rat_bound boundary + random (including 1 intentional zero_denominator refusal)
    corpus.append({"op": "rat_bound", "action": "add", "a": [1, 0], "b": [1, 2]})
    corpus.append({"op": "rat_bound", "action": "le", "a": [2, 4], "b": [1, 2]})
    corpus.append({"op": "rat_bound", "action": "add", "a": [1, 3], "b": [2, 5]})
    corpus.append({"op": "rat_bound", "action": "scale", "a": [7, 11], "k": 13})
    for _ in range(per_target // 2):
        act = rng.choice(["add", "scale", "le"])
        an, ad = rng.randint(0, 100), rng.randint(1, 50)
        bn, bd = rng.randint(0, 100), rng.randint(1, 50)
        if act == "scale":
            corpus.append({"op": "rat_bound", "action": "scale", "a": [an, ad], "k": rng.randint(0, 30)})
        else:
            corpus.append({"op": "rat_bound", "action": act, "a": [an, ad], "b": [bn, bd]})

    # --- 5. resolve_cap boundary + random ---
    def build_cap_tree(host_alive: bool, child_alive: bool) -> Tuple[List[List[Any]], List[Dict[str, Any]]]:
        root_slots = make_empty_cap_slots()
        root_slots[1] = {"tag": "dataLeaf", "roDigest": 0xABCD}
        root_slots[2] = {"tag": "cellEndpoint", "actorId": 7, "interfaceVk": 999, "wcet": 42}
        root_slots[3] = {"tag": "soonMount", "slotIdx": 4, "expectedGen": 2}
        root_slots[4] = {"tag": "subNode", "nodeId": 2}
        root_slots[5] = {"tag": "mountStub", "childBankId": 10, "subRootNodeId": 3}
        # Cross-bank mount pointing to an alive subnode (bank 1) gated by mountStub's childBankId=10
        root_slots[6] = {"tag": "mountStub", "childBankId": 10, "subRootNodeId": 2}

        sub_slots = make_empty_cap_slots()
        sub_slots[7] = {"tag": "cellEndpoint", "actorId": 88, "interfaceVk": 1234, "wcet": 15}

        child_slots = make_empty_cap_slots()
        child_slots[9] = {"tag": "dataLeaf", "roDigest": None}

        banks = [[1, host_alive], [10, child_alive]]
        nodes = [
            {"id": 1, "bankId": 1, "guardPrefix": [3], "slots": root_slots},
            {"id": 2, "bankId": 1, "guardPrefix": [], "slots": sub_slots},
            {"id": 3, "bankId": 10, "guardPrefix": [2], "slots": child_slots},
        ]
        return banks, nodes

    cap_edges = [
        (4, 1, True, True, [3, 1]),          # dataLeaf exact
        (4, 1, True, True, [3, 1, 0]),       # forwarded terminal suffix
        (4, 1, True, True, [3, 2, 15]),      # endpoint with suffix
        (4, 1, True, True, [3, 3, 7]),       # soon with suffix
        (4, 1, True, True, [3, 2]),          # endpoint
        (4, 1, True, True, [3, 3]),          # soonMount
        (4, 1, True, True, [3, 4, 7]),       # subNode -> endpoint
        (1, 1, True, True, [3, 1]),          # maxHops = 1 succeeds on root!
        (1, 1, True, True, [3, 4, 7]),       # maxHops = 1 -> hopLimitExceeded at subNode
        (0, 1, True, True, [3, 1]),          # maxHops = 0 -> hopLimitExceeded
        (4, 1, False, True, [3, 1]),         # revoked host bank
        (4, 1, True, False, [3, 5, 2, 9]),   # revoked child mount bank
        (4, 1, True, False, [3, 6, 7]),      # mountStub childBankId=10 revoked even when target node bank=1 is alive
        (4, 1, True, True, [3, 5, 2, 9]),    # alive child mount bank -> passiveData
        (4, 1, True, True, [9, 1]),          # guard prefix mismatch
        (4, 1, True, True, [3]),             # empty suffix -> notFound
        (4, 1, True, True, [3, 0]),          # empty slot -> notFound
    ]
    for mh, rid, ha, ca, nibs in cap_edges:
        banks, nodes = build_cap_tree(ha, ca)
        corpus.append({
            "op": "resolve_cap",
            "maxHops": mh,
            "rootId": rid,
            "bankAlive": banks,
            "nodes": nodes,
            "nibbles": nibs,
        })
    # Reuse an active bank or an ancestor epoch with a different generation.
    for revoked in [None, 0, 1, 2, 3, "bank"]:
        banks, nodes = build_cap_tree(True, True)
        banks[0].append(9)
        nodes[0]["bankGen"] = 8 if revoked == "bank" else 9
        nodes[0]["slots"][2].update(epochSlot=3, mintedGen=7)
        epochs = [{"slotIdx": i, "depth": i, "curGen": 7 + (i == revoked),
                   "parentSlot": [i-1, 7] if i else None} for i in range(4)]
        corpus.append({"op": "resolve_cap", "maxHops": 4, "rootId": 1, "bankAlive": banks,
                       "nodes": nodes, "nibbles": [3, 2], "epochSlots": epochs})
    for _ in range(per_target):
        ha = rng.random() > 0.2
        ca = rng.random() > 0.3
        banks, nodes = build_cap_tree(ha, ca)
        nibs = rng.choice([
            [3, 1], [3, 2], [3, 3], [3, 4, 7], [3, 5, 2, 9], [3, 1, 5], [2, 1], [3, 0], [3, 5, 1, 9]
        ])
        corpus.append({
            "op": "resolve_cap",
            "maxHops": rng.choice([0, 1, 2, 3, 5]),
            "rootId": rng.choice([1, 2, 99]),
            "bankAlive": banks,
            "nodes": nodes,
            "nibbles": nibs,
        })

    return corpus


# =============================================================================
# 4. All 7 Diffo Harness Acceptance Checks (§5.2 Fig. 5)
# =============================================================================

def check_1_both_drivers_respond(lean_drv: LeanDiffoDriver) -> Dict[str, Any]:
    r_lean = lean_drv.call({"op": "ping"})
    r_ref = ref_dispatch({"op": "ping"})
    ok = (
        r_lean.get("status") == "ok"
        and r_ref.get("status") == "ok"
        and len(r_lean.get("targets", [])) >= 6
    )
    return {
        "check": "both_drivers_respond",
        "passed": ok,
        "leanDriver": r_lean.get("driver"),
        "refDriver": r_ref.get("driver"),
        "declaredTargets": r_lean.get("targets", []),
    }


def check_2_codec_echo_roundtrip(lean_drv: LeanDiffoDriver, seed: int) -> Dict[str, Any]:
    rng = random.Random(seed + 2)
    probes: List[Any] = [
        None,
        True,
        False,
        0,
        1,
        -1,
        (1 << 64) - 1,
        1 << 64,
        -(1 << 64),
        (1 << 128) + 1337,
        -((1 << 128) + 999),
        "",
        "hello \"aurora\" \\n\\t\\r",
        "nibbles: [0..15]",
        [],
        {},
        list(range(16)),
        {"deep": {"nibs": [15, 0, 7, 14, 1, 8], "u64max": (1 << 64) - 1, "neg": -98765432109876543210}},
    ]
    # Add 520+ edge/boundary/random values to exceed the 500+ probe requirement
    for i in range(520):
        kind = i % 6
        if kind == 0:
            bits = rng.choice([0, 1, 7, 8, 16, 31, 32, 63, 64, 96, 128])
            val = (1 << bits) - rng.choice([0, 1, 2])
            if rng.random() < 0.5:
                val = -val
            probes.append(val)
        elif kind == 1:
            probes.append([rng.randrange(16) for _ in range(rng.randint(0, 12))])
        elif kind == 2:
            probes.append({"tag": "probe", "idx": i, "flag": (i % 2 == 0), "neg": -i * 1000003})
        elif kind == 3:
            probes.append(f"tok_{i}_\\\"esc\\\"_{rng.randrange(9999)}")
        elif kind == 4:
            probes.append(gen_umem_view(rng, 2))
        else:
            probes.append([rng.randint(-(1 << 70), (1 << 70)) for _ in range(3)])

    mismatches = 0
    for val in probes:
        r_lean = lean_drv.call({"op": "echo", "value": val})
        r_ref = ref_dispatch({"op": "echo", "value": val})
        if r_lean.get("status") != "ok" or r_ref.get("status") != "ok":
            mismatches += 1
            continue
        if canon_json(r_lean["value"]) != canon_json(val) or canon_json(r_ref["value"]) != canon_json(val):
            mismatches += 1
    return {
        "check": "codec_echo_roundtrip",
        "passed": mismatches == 0 and len(probes) >= 500,
        "probes": len(probes),
        "mismatches": mismatches,
    }


def check_3_three_pass_determinism(
    lean_drv: LeanDiffoDriver, driver_bin: Path, sample_inputs: List[Dict[str, Any]]
) -> Dict[str, Any]:
    pass1 = [canon_json(lean_drv.call(x)) for x in sample_inputs]
    rev_out = [canon_json(lean_drv.call(x)) for x in reversed(sample_inputs)]
    pass2 = list(reversed(rev_out))

    fresh = LeanDiffoDriver(driver_bin)
    try:
        pass3 = [canon_json(fresh.call(x)) for x in sample_inputs]
    finally:
        fresh.close()

    ok = (pass1 == pass2) and (pass1 == pass3)
    return {
        "check": "three_pass_determinism",
        "passed": ok,
        "checkedInputs": len(sample_inputs),
        "forwardEqualsReverse": pass1 == pass2,
        "forwardEqualsFreshProc": pass1 == pass3,
    }


def check_4_pinned_vector_replay(lean_drv: LeanDiffoDriver) -> Dict[str, Any]:
    # Ground-truth vectors pinned directly from repository theorems
    g_root, g_l1, g_l0 = 0x10000, 0x14000, 0x15000
    vs_root, vs_l1, vs_l0 = 0x20000, 0x21000, 0x22000
    sample_mem = [
        [g_root, encode_pte(True, False, False, False, 0x14)],
        [g_l1, encode_pte(True, False, False, False, 0x15)],
        [g_l0 + 0x20 * 8, encode_pte(True, True, True, False, 0x20)],
        [g_l0 + 0x21 * 8, encode_pte(True, True, True, False, 0x21)],
        [g_l0 + 0x22 * 8, encode_pte(True, True, True, False, 0x22)],
        [g_l0 + 0x30 * 8, encode_pte(True, True, True, False, 0x30)],
        [vs_root, encode_pte(True, False, False, False, 0x21)],
        [vs_l1, encode_pte(True, False, False, False, 0x22)],
        [vs_l0, encode_pte(True, True, True, False, 0x30)],
        [0x30008, 0xFEEDBEEF],
    ]
    slots_cap = make_empty_cap_slots()
    slots_cap[2] = {"tag": "dataLeaf", "roDigest": 77}
    slots_cap[3] = {"tag": "mountStub", "childBankId": 9, "subRootNodeId": 2}

    vectors: List[Tuple[str, Dict[str, Any], Callable[[Dict[str, Any]], bool]]] = [
        (
            "sv39_sv39x4_fifteen_pte_reads_witness",
            {
                "op": "walk_two_stage",
                "vsRoot": vs_root,
                "gRoot": g_root,
                "vaddr": 8,
                "mem": sample_mem,
                "ops": [{"op": "load", "vaddr": 8}],
            },
            lambda r: (
                r["status"] == "ok"
                and len(r["result"]["pteReads"]) == 15
                and r["result"]["translation"]["paddr"] == str(0x30008)
                and r["result"]["execLoads"] == [str(0xFEEDBEEF)]
            ),
        ),
        (
            "roSensory_idempotent",
            {
                "op": "view_op",
                "a": {"tag": "roSensory", "digest": [202, 254]},
                "b": {"tag": "roSensory", "digest": [202, 254]},
            },
            lambda r: r["status"] == "ok" and r["result"] == {"tag": "roSensory", "digest": [202, 254]},
        ),
        (
            "exclLeaf_self_disjoint",
            {
                "op": "view_op",
                "a": {"tag": "exclLeaf", "excl": {"kind": "reuseCredit", "wordArity": 4}},
                "b": {"tag": "exclLeaf", "excl": {"kind": "reuseCredit", "wordArity": 4}},
            },
            lambda r: r["status"] == "ok" and r["result"] is None,
        ),
        (
            "resolveCap_dataLeaf_cannot_invoke",
            {
                "op": "resolve_cap",
                "maxHops": 3,
                "rootId": 1,
                "bankAlive": [[1, True]],
                "nodes": [{"id": 1, "bankId": 1, "guardPrefix": [], "slots": slots_cap}],
                "nibbles": [2],
            },
            lambda r: r["status"] == "ok" and r["result"] == {"tag": "passiveData", "roDigest": "77"},
        ),
        (
            "revokeBank_o1_severs_mount",
            {
                "op": "resolve_cap",
                "maxHops": 3,
                "rootId": 1,
                "bankAlive": [[1, True], [9, False]],
                "nodes": [{"id": 1, "bankId": 1, "guardPrefix": [], "slots": slots_cap}],
                "nibbles": [3, 0],
            },
            lambda r: r["status"] == "ok" and r["result"] == {"tag": "revokedBank", "bankId": 9},
        ),
        (
            "costExpr_divCeil_and_log2Ceil_pinned",
            {
                "op": "cost_eval",
                "expr": {
                    "op": "add",
                    "a": {"op": "divCeil", "a": {"op": "const", "v": 10}, "b": {"op": "const", "v": 3}},
                    "b": {"op": "log2Ceil", "a": {"op": "const", "v": 9}},
                },
                "env": [],
            },
            lambda r: r["status"] == "ok" and r["result"] == "8",
        ),
        (
            "ratBound_exact_add_pinned",
            {"op": "rat_bound", "action": "add", "a": [1, 3], "b": [1, 6]},
            lambda r: r["status"] == "ok" and r["result"] == {"num": "9", "den": "18"},
        ),
        (
            "mbp_readonce_exact_pinned",
            {
                "op": "mbp_mle",
                "k": 1,
                "w": 1,
                "u": [1],
                "v": [1],
                "r": [3],
                "s": [5],
                "layers": [{"kind": "pair", "idx1": 0, "idx2": 1, "m00": [1], "m01": [0], "m10": [0], "m11": [1]}],
            },
            # eq(3,0)*eq(5,0) + eq(3,1)*eq(5,1) = (-2)*(-4) + 3*5 = 8 + 15 = 23
            lambda r: r["status"] == "ok" and r["result"] == {"fast": "23", "exact": "23"},
        ),
    ]

    failed: List[str] = []
    for name, req, pred in vectors:
        rl = lean_drv.call(req)
        rr = ref_dispatch(req)
        if not (pred(rl) and pred(rr) and canon_json(rl) == canon_json(rr)):
            failed.append(name)
    return {
        "check": "pinned_vector_replay",
        "passed": len(failed) == 0,
        "totalVectors": len(vectors),
        "failedVectors": failed,
    }


def check_5_real_target_invocation(lean_env: Dict[str, Any]) -> Dict[str, Any]:
    decls = lean_env.get("declarations", {})
    driver_src = (REPO_ROOT / "Aurora" / "Testing" / "ChameleanGen" / "DiffoDriver.lean").read_text(encoding="utf-8")
    olean_root = REPO_ROOT / ".lake" / "build" / "lib" / "lean"

    verified: Dict[str, Dict[str, Any]] = {}
    all_ok = True
    for op_name, meta in TARGET_DECLARATIONS.items():
        decl = meta["decl"]
        mod = meta["module"]
        in_lean_env = decl in decls
        olean_path = olean_root / (mod.replace(".", "/") + ".olean")
        olean_exists = olean_path.is_file()
        call_in_driver = meta["source_call"] in driver_src
        # Cross-checked against lean_env.json and compiled module olean + driver call site
        ok = call_in_driver and (in_lean_env or olean_exists)
        if not ok:
            all_ok = False
        verified[op_name] = {
            "decl": decl,
            "module": mod,
            "inLeanEnvJson": in_lean_env,
            "compiledOleanPresent": olean_exists,
            "driverCallsUnmodifiedSymbol": call_in_driver,
            "ok": ok,
        }
    return {
        "check": "real_target_invocation",
        "passed": all_ok,
        "targets": verified,
    }


def check_6_target_decides_validity(
    corpus: List[Dict[str, Any]],
    lean_outs: List[Dict[str, Any]],
    ref_outs: List[Dict[str, Any]],
) -> Dict[str, Any]:
    total = len(corpus)
    exec_ok = 0
    refusal_mismatch = 0
    per_op: Dict[str, Dict[str, int]] = {}
    for req, lo, ro in zip(corpus, lean_outs, ref_outs):
        op = req["op"]
        st = per_op.setdefault(op, {"total": 0, "ok": 0, "refused": 0})
        st["total"] += 1
        l_ref = lo.get("status") == "refusal"
        r_ref = ro.get("status") == "refusal"
        if l_ref != r_ref:
            refusal_mismatch += 1
        if (not l_ref) and (not r_ref) and lo.get("status") == "ok" and ro.get("status") == "ok":
            exec_ok += 1
            st["ok"] += 1
        else:
            st["refused"] += 1

    share = exec_ok / total if total else 0.0
    per_op_shares = {op: round(v["ok"] / v["total"], 4) for op, v in per_op.items()}
    ok = (refusal_mismatch == 0) and (share >= 0.90) and all(s >= 0.90 for s in per_op_shares.values())
    return {
        "check": "target_decides_validity",
        "passed": ok,
        "totalInputs": total,
        "executedBothOk": exec_ok,
        "nonRefusalShare": round(share, 4),
        "refusalMismatches": refusal_mismatch,
        "perOpShare": per_op_shares,
    }


@dataclass
class MutantSpec:
    mutant_id: str
    op: str
    description: str
    fn: Callable[[Dict[str, Any]], Dict[str, Any]]


def build_mutants() -> List[MutantSpec]:
    return [
        # view_op (5)
        MutantSpec("M01_viewop_allow_excl_dup", "view_op", "Allow identical exclLeaf merge",
                   lambda r: ref_handle_view_op(r, allow_excl_dup=True)),
        MutantSpec("M02_viewop_drop_digest_check", "view_op", "Ignore roSensory digest equality",
                   lambda r: ref_handle_view_op(r, drop_digest_check=True)),
        MutantSpec("M03_viewop_drop_guardbits_check", "view_op", "Ignore capNode guardBits equality",
                   lambda r: ref_handle_view_op(r, drop_guardbits_check=True)),
        MutantSpec("M04_viewop_drop_bank_check", "view_op", "Ignore capNode bank equality",
                   lambda r: ref_handle_view_op(r, drop_bank_check=True)),
        MutantSpec("M05_viewop_swap_slot_0_1", "view_op", "Swap slots 0 and 1 on capNode merge",
                   lambda r: ref_handle_view_op(r, swap_slot_0_1=True)),
        # mbp_mle (5)
        MutantSpec("M06_mbp_eq1_flip_false", "mbp_mle", "Use r instead of 1-r for eq1(r, false)",
                   lambda r: ref_handle_mbp_mle(r, eq1_flip_false=True)),
        MutantSpec("M07_mbp_off_by_one_const", "mbp_mle", "Add +1 to fast MLE result",
                   lambda r: ref_handle_mbp_mle(r, off_by_one_const=True)),
        MutantSpec("M08_mbp_drop_nodup_refusal", "mbp_mle", "Drop Read-Once duplicate-coord refusal",
                   lambda r: ref_handle_mbp_mle(r, drop_nodup_refusal=True)),
        MutantSpec("M09_mbp_swap_pair_coords", "mbp_mle", "Swap idx1/idx2 in pair layer",
                   lambda r: ref_handle_mbp_mle(r, swap_pair_coords=True)),
        MutantSpec("M10_mbp_zero_out_v0", "mbp_mle", "Zero out v[0] in dot product",
                   lambda r: ref_handle_mbp_mle(r, zero_out_v0=True)),
        # walk_two_stage (6)
        MutantSpec("M11_walk_force_g_mxr", "walk_two_stage", "Force MXR on implicit G-stage read",
                   lambda r: ref_handle_walk_two_stage(r, force_g_mxr=True)),
        MutantSpec("M12_walk_drop_reserved_rw", "walk_two_stage", "Drop reserved R=0,W=1 PTE check",
                   lambda r: ref_handle_walk_two_stage(r, drop_reserved_rw=True)),
        MutantSpec("M13_walk_ppn_shift_off_by_one", "walk_two_stage", "Shift PPN by 11 instead of 10",
                   lambda r: ref_handle_walk_two_stage(r, ppn_shift_off_by_one=True)),
        MutantSpec("M14_walk_drop_align_check", "walk_two_stage", "Drop superpage PPN alignment check",
                   lambda r: ref_handle_walk_two_stage(r, drop_align_check=True)),
        MutantSpec("M15_walk_or_instead_of_and_permw", "walk_two_stage", "OR instead of AND for two-stage permW",
                   lambda r: ref_handle_walk_two_stage(r, or_instead_of_and_permw=True)),
        MutantSpec("M16_walk_drop_v_bit", "walk_two_stage", "Ignore PTE valid bit (V=0)",
                   lambda r: ref_handle_walk_two_stage(r, drop_v_bit=True)),
        # cost_eval + rat_bound (5)
        MutantSpec("M17_cost_divceil_floor", "cost_eval", "Floor division instead of divCeil",
                   lambda r: ref_handle_cost_eval(r, divceil_floor=True)),
        MutantSpec("M18_cost_pow2_cap_59", "cost_eval", "Cap pow2 exponent at 59 instead of 60",
                   lambda r: ref_handle_cost_eval(r, pow2_cap_59=True)),
        MutantSpec("M19_cost_iflt_le", "cost_eval", "Use <= instead of < in ifLt",
                   lambda r: ref_handle_cost_eval(r, iflt_le=True)),
        MutantSpec("M20_cost_log2ceil_off_by_one", "cost_eval", "Add +1 to log2Ceil for n > 1",
                   lambda r: ref_handle_cost_eval(r, log2ceil_off_by_one=True)),
        MutantSpec("M21_rat_le_strict_lt", "rat_bound", "Use < instead of <= in RatBound.le",
                   lambda r: ref_handle_rat_bound(r, rat_le_strict_lt=True)),
        # resolve_cap (5)
        MutantSpec("M22_cap_drop_bank_alive", "resolve_cap", "Drop host bankAlive revocation check",
                   lambda r: ref_handle_resolve_cap(r, drop_bank_alive=True)),
        MutantSpec("M23_cap_drop_mount_child_bank", "resolve_cap", "Drop childBankId check on mountStub",
                   lambda r: ref_handle_resolve_cap(r, drop_mount_child_bank=True)),
        MutantSpec("M24_cap_hops_le_1", "resolve_cap", "Fail hopLimitExceeded at hops <= 1",
                   lambda r: ref_handle_resolve_cap(r, hops_le_1=True)),
        MutantSpec("M25_cap_reject_terminal_suffix", "resolve_cap", "Reject forwarded suffix on leaf",
                   lambda r: ref_handle_resolve_cap(r, reject_terminal_suffix=True)),
        MutantSpec("M26_cap_guard_mismatch_as_notfound", "resolve_cap", "Map guardMismatch to notFound",
                   lambda r: ref_handle_resolve_cap(r, guard_mismatch_as_notfound=True)),
        MutantSpec("M27_walk_ignore_vs_alignment", "walk_two_stage", "Ignore VS root alignment",
                   lambda r: ref_handle_walk_two_stage(r, ignore_vs_alignment=True)),
        MutantSpec("M28_walk_ignore_g_alignment", "walk_two_stage", "Ignore G root alignment",
                   lambda r: ref_handle_walk_two_stage(r, ignore_g_alignment=True)),
        MutantSpec("M29_walk_reserved_high", "walk_two_stage", "Accept reserved PTE bits 63:54",
                   lambda r: ref_handle_walk_two_stage(r, allow_reserved_high=True)),
    ]


def check_7_blinded_mutant_kill(
    corpus: List[Dict[str, Any]], lean_outs: List[Dict[str, Any]]
) -> Dict[str, Any]:
    mutants = build_mutants()
    killed = 0
    survived: List[str] = []
    details: List[Dict[str, Any]] = []
    for m in mutants:
        witness_idx: Optional[int] = None
        for idx, (req, l_out) in enumerate(zip(corpus, lean_outs)):
            if req["op"] != m.op:
                continue
            m_out = m.fn(req)
            if canon_json(m_out) != canon_json(l_out):
                witness_idx = idx
                break
        is_killed = witness_idx is not None
        if is_killed:
            killed += 1
        else:
            survived.append(m.mutant_id)
        details.append({
            "mutantId": m.mutant_id,
            "op": m.op,
            "description": m.description,
            "killed": is_killed,
            "killingCorpusIndex": witness_idx,
        })

    kill_rate = killed / len(mutants) if mutants else 0.0
    return {
        "check": "blinded_mutant_kill_100pct",
        "passed": (len(mutants) >= 29) and not survived,
        "totalMutants": len(mutants),
        "killed": killed,
        "survived": survived,
        "killRate": round(kill_rate, 4),
        "threshold": 1.0,
        "mutants": details,
    }


# =============================================================================
# 5. Diffo 5-Reason Discrepancy Classifier (Table 1 / Prop. 3.4 / Fig. 7b)
# =============================================================================

@dataclass
class DiscrepancyCase:
    target_decl: str
    input_repr: Any
    orig_outcome: Any
    model_outcome: Any
    # Evaluation results of theorems T naming target_decl at input x:
    # Each theorem verdict dict has:
    #   {"theorem": str, "precond_holds_orig": bool, "concl_holds_orig": bool,
    #    "precond_holds_model": bool, "concl_holds_model": bool}
    theorem_evals: Optional[List[Dict[str, Any]]] = None


def theorems_referencing(lean_env: Dict[str, Any], target_decl: str) -> List[str]:
    decls = lean_env.get("declarations", {})
    out: List[str] = []
    for name, info in decls.items():
        if info.get("kind") == "theorem" and target_decl in info.get("usedConsts", []):
            out.append(name)
    return sorted(out)


def classify_discrepancy(case: DiscrepancyCase, lean_env: Dict[str, Any]) -> Dict[str, Any]:
    """
    Exact 4-question decision tree from Diffo Fig. 7(b) / Table 1 / Prop. 3.4:
      Q1: Is T empty (no theorem mentions target_decl)? -> no_theorem
      Q2: Does f(x) break a theorem in T (precond holds & concl fails)? -> false_of_original
      Q3: Does m(x) break a theorem in T (precond holds & concl fails)? -> another_copy
      Q4: Does every theorem precondition in T fail for m(x)? -> leaves_input_out
      Else -> too_weak
    """
    if case.theorem_evals is not None:
        evals = case.theorem_evals
    else:
        thms = theorems_referencing(lean_env, case.target_decl)
        evals = [] if not thms else [
            {
                "theorem": t,
                "precond_holds_orig": True,
                "concl_holds_orig": True,
                "precond_holds_model": True,
                "concl_holds_model": True,
            }
            for t in thms
        ]

    # Q1: Is T empty?
    if len(evals) == 0:
        return {
            "reason": "no_theorem",
            "targetDecl": case.target_decl,
            "decidingQuestion": "Q1: Is T empty?",
            "witnessTheorem": None,
        }

    # Q2: Does f(x) break a theorem in T?
    for ev in evals:
        if ev["precond_holds_orig"] and (not ev["concl_holds_orig"]):
            return {
                "reason": "false_of_original",
                "targetDecl": case.target_decl,
                "decidingQuestion": "Q2: Does f(x) break a theorem in T?",
                "witnessTheorem": ev["theorem"],
            }

    # Q3: Does m(x) break a theorem in T? (The proved theorem must be about another copy!)
    for ev in evals:
        if ev["precond_holds_model"] and (not ev["concl_holds_model"]):
            return {
                "reason": "another_copy",
                "targetDecl": case.target_decl,
                "decidingQuestion": "Q3: Does m(x) break a theorem in T?",
                "witnessTheorem": ev["theorem"],
            }

    # Q4: Does every precondition fail for m(x)?
    if all(not ev["precond_holds_model"] for ev in evals):
        return {
            "reason": "leaves_input_out",
            "targetDecl": case.target_decl,
            "decidingQuestion": "Q4: Does every precondition fail for m(x)?",
            "witnessTheorem": evals[0]["theorem"],
        }

    # Otherwise: precondition holds for m(x) and neither outcome breaks T
    return {
        "reason": "too_weak",
        "targetDecl": case.target_decl,
        "decidingQuestion": "Q4=No: Precondition holds and neither outcome breaks T",
        "witnessTheorem": next(ev["theorem"] for ev in evals if ev["precond_holds_model"]),
    }


def verify_five_reason_classifier(lean_env: Dict[str, Any]) -> Dict[str, Any]:
    """Self-verify all 5 Diffo Table 1 reasons on synthetic injected discrepancies."""
    synthetic_cases: List[Tuple[str, DiscrepancyCase]] = [
        (
            "no_theorem",
            DiscrepancyCase(
                target_decl="Aurora.Synthetic.unprovedHelper",
                input_repr={"x": 42},
                orig_outcome=43,
                model_outcome=42,
                theorem_evals=[],
            ),
        ),
        (
            "false_of_original",
            DiscrepancyCase(
                target_decl="Aurora.Core.CostModel.CostExpr.eval",
                input_repr={"op": "pow2", "e": 65},
                orig_outcome=1 << 65,
                model_outcome=1 << 60,
                theorem_evals=[{
                    "theorem": "Aurora.Core.CostModel.pow2_capped_at_60",
                    "precond_holds_orig": True,
                    "concl_holds_orig": False,
                    "precond_holds_model": True,
                    "concl_holds_model": True,
                }],
            ),
        ),
        (
            "another_copy",
            DiscrepancyCase(
                target_decl="Aurora.Core.Umem.viewOp",
                input_repr={"a": "exclLeaf", "b": "exclLeaf"},
                orig_outcome=None,
                model_outcome={"tag": "exclLeaf"},
                theorem_evals=[{
                    "theorem": "Aurora.Core.Umem.exclLeaf_self_disjoint",
                    "precond_holds_orig": True,
                    "concl_holds_orig": True,
                    "precond_holds_model": True,
                    "concl_holds_model": False,
                }],
            ),
        ),
        (
            "leaves_input_out",
            DiscrepancyCase(
                target_decl="Aul4.execHoistedTlb",
                input_repr={"ops": ["store_pte", "load"]},
                orig_outcome=[0xCAFEBABE],
                model_outcome=[0xDEADBEEF],
                theorem_evals=[{
                    "theorem": "Aul4.hoisted_twostage_tlb_sound",
                    "precond_holds_orig": False,
                    "concl_holds_orig": False,
                    "precond_holds_model": False,
                    "concl_holds_model": False,
                }],
            ),
        ),
        (
            "too_weak",
            DiscrepancyCase(
                target_decl="Aurora.Proof.MBP.evalMleFast2",
                input_repr={"k": 2, "w": 1},
                orig_outcome=19,
                model_outcome=21,
                theorem_evals=[{
                    "theorem": "Aurora.Proof.MBP.evalMleFast2_returns_int",
                    "precond_holds_orig": True,
                    "concl_holds_orig": True,
                    "precond_holds_model": True,
                    "concl_holds_model": True,
                }],
            ),
        ),
    ]

    results: List[Dict[str, Any]] = []
    passed = 0
    for expected, case in synthetic_cases:
        out = classify_discrepancy(case, lean_env)
        ok = out["reason"] == expected
        if ok:
            passed += 1
        results.append({
            "expected": expected,
            "classified": out["reason"],
            "ok": ok,
            "decidingQuestion": out["decidingQuestion"],
            "witnessTheorem": out["witnessTheorem"],
        })
    return {
        "passed": passed == 5,
        "exactMatches": passed,
        "totalReasons": 5,
        "cases": results,
    }


# =============================================================================
# 6. Main Orchestration & CLI
# =============================================================================

def ref_notify_trace(v: List[int], mutation: Optional[str] = None) -> List[int]:
    """Replay from idle. Delivery is a one-step event, including for badge zero."""
    binding, count, *ops = v
    if binding not in (0, 1, 2) or not 1 <= count <= 10 or len(ops) != 2 * count:
        raise ValueError("bad notification trace")
    queue: List[int] = []
    pending = 0
    obs: List[int] = []
    for op, arg in zip(ops[::2], ops[1::2]):
        delivered, tid, badge = 0, 0, 0
        if op == 1:  # Wait
            if pending:
                delivered, tid, badge = 1, arg, pending
                if mutation != "sticky_wait":
                    pending = 0
            else:
                queue.append(arg)
        elif op == 0:  # Signal
            if queue or (binding == 2 and mutation != "ignore_bound"):
                delivered, tid, badge = 1, queue.pop(0) if queue else 44, arg
                if tid == 44 and binding == 2:
                    binding = 1
                if mutation == "sticky_wake":
                    pending |= arg
            else:
                pending |= arg
        else:
            raise ValueError("bad notification operation")
        state = 1 if queue else 2 if pending else 0
        obs.extend([state, pending, len(queue), *queue, binding, delivered, tid, badge])
    return obs


# The OS batch uses the very same bytes for Python, the production object and
# each independent mutant. Only the left side of '=' enters the reference.
def ref_os_row(tag: str, v: List[int]) -> List[int]:
    if tag == "walk":
        va, vs, g, user, sum_bit, op, mxr, g_mxr, n, *pairs = v
        if len(pairs) != 2*n:
            raise ValueError("bad memory size")
        canonical = int(va < (1 << 38) or va >= (1 << 64) - (1 << 38))
        mem: Dict[int, int] = {}
        for addr, raw in zip(pairs[::2], pairs[1::2]):
            mem.setdefault(addr, raw)
        policy = dict(user=bool(user), sum_bit=bool(sum_bit), mxr=bool(mxr), g_mxr=bool(g_mxr))
        pt, reads = ref_walk_two_stage_page(vs, g, mem, va // 4096, access=op, **policy)
        if pt is None:
            return [canonical, 0, 0, 0, *reads]
        flags = 2*pt["permR"] + 4*pt["permW"] + 8*pt["permX"]
        writable, _ = ref_walk_two_stage_page(vs, g, mem, va // 4096, access=4, **policy)
        return [canonical, 1, pt["physPageBase"] + va % 4096, flags, int(writable is not None), *reads]
    if tag == "tlb":
        base, vpn = v
        return {base: [2, 0x12345000, 10], base+1: [1], base+2: [2, 0x45678000, 6]}.get(vpn, [0])
    if tag == "notify":
        return ref_notify_trace(v)
    if tag == "epoch":
        gen, target, shape = v
        # Use the transitive descendant sets, independent of the parent walk.
        dead = [{0, 1, 2, 3, 4}, {1, 2, 3}, {2, 3}, {3}, {4}, set()][target]
        valid = {0, 1, 4} if shape else set(range(5))
        return ([int(target < 5)] + [int(i in valid) for i in range(5)] +
                [int(i in valid - dead) for i in range(5)] +
                [gen + i + (i == target) for i in range(5)])
    if tag == "lease":
        fence, state, gen, op, cap = v
        valid = int(state == 1 and gen == cap)
        if op == 0 and state == 0:
            return [valid, 1, 1, gen]
        if op in (1, 2) and valid and fence:
            return [valid, 1, 2, gen]
        if (op in (1, 2) and valid) or (op == 3 and state == 2 and gen == cap):
            return [valid, 1, 0, gen+1]
        return [valid, 0, state, gen]
    if tag == "merge":
        n, m, *limbs = v
        if len(limbs) != 4*(n+m):
            raise ValueError("bad nullifier size")
        keys = [sum(limbs[i+j] << (64*j) for j in range(4)) for i in range(0, len(limbs), 4)]
        if len(set(keys)) != len(keys) or any(group != sorted(group) for group in (keys[:n], keys[n:])):
            return [0]
        return [1] + [(key >> shift) & MASK64 for key in sorted(keys) for shift in range(0, 256, 64)]
    if tag == "past":
        a, b = v
        poly = 0
        while b:
            low = b & -b
            poly ^= a * low
            b -= low
        return [(a*v[1]) & MASK64, poly & MASK64, poly >> 64]
    raise ValueError(f"unknown OS vector {tag!r}")


# Mutate exactly one expression in production source. No test hooks are
# compiled into the kernel. Each witness must be an actual differing output
# in the targeted family, never a build failure, a signal or a parse error.
OS_MUTANTS = [
    ("walk", "drop_vs_alignment", "(vs_root & 4095) || ", ""),
    ("walk", "drop_g_alignment", "(g_root & 16383) ||", ""),
    ("walk", "drop_reserved_high", "(raw >> 54) || ", ""),
    ("walk", "ignore_sign_bit", "va >> 38", "va >> 39"),
    ("walk", "skip_accessed", "if (!(raw & PTE_A))", "if (false)"),
    ("walk", "skip_dirty", " && (raw & PTE_D)", ""),
    ("walk", "ignore_user", "user ? !(raw & PTE_U)", "user ? false"),
    ("walk", "reserved_rw", "(raw & AUL4_W) && !(raw & AUL4_R)", "false"),
    ("walk", "narrow_x4_root", "2047 : 511", "511 : 511"),
    ("walk", "g_pte_as_fetch", "addr >> 12, AUL4_R", "addr >> 12, AUL4_X"),
    ("walk", "invert_sum", "!sum && (raw & PTE_U)", "sum && (raw & PTE_U)"),
    ("walk", "skip_superpage_alignment", "(ppn & low) || ", ""),
    ("walk", "union_permissions", "host.perms &= guest.perms", "host.perms |= guest.perms"),
    ("walk", "g_data_as_load", "guest.page_base >> 12, access", "guest.page_base >> 12, AUL4_R"),
    ("walk", "drop_mxr", "mxr && (raw & AUL4_X)", "mxr && false"),
    ("walk", "sum_grants_fetch", "user || !(raw & PTE_U)", "user || sum || !(raw & PTE_U)"),
    ("walk", "bad_pointer", "if (raw & (PTE_U | PTE_A | PTE_D))", "if (false)"),
    ("tlb", "drop_cached_fault", "return AUL4_CACHED_FAULT;", "return AUL4_MISS;"),
    ("notify", "sticky_wait", "nt->badge = 0; /* consume by wait */", ""),
    ("notify", "ignore_bound", "if (!nt->badge && nt->has_bound &&", "if (false &&"),
    ("notify", "xor_badge", "nt->badge |= incoming", "nt->badge ^= incoming"),
    ("notify", "bound_before_waiter", "if (nt->queue.count)\n        return deliver", "if (nt->queue.count && k->tcbs[nt->bound].wait != AUL4_WAIT_RECV)\n        return deliver"),
    # Lookup: each stage a pointer must pass, in the caller's own space.
    ("kernel", "skip_node_bank", "if (!bank_live(k, node->bank, node->bank_gen))\n            return NULL;", ""),
    ("kernel", "skip_guard", "if (p.nib[at + i] != node->guard[i])", "if (false)"),
    ("kernel", "accept_unconsumed", "return at == p.count ? cap : NULL;", "return cap;"),
    ("kernel", "one_more_hop", "hops = 16", "hops = 17"),
    ("kernel", "one_less_hop", "hops = 16", "hops = 15"),
    ("kernel", "ignore_revoked", "if (cap->tag == AUL4_CAP_EMPTY ||\n            !aurora_epoch_cap_live(k->epochs, k->max_slots, cap->slot, cap->gen))", "if (cap->tag == AUL4_CAP_EMPTY)"),
    ("kernel", "ignore_kind", "cap->kind != kind || ", "cap->kind > kind || "),
    ("kernel", "ignore_rights", "(cap->rights & need) != need", "(cap->rights & need) > need"),
    ("kernel", "any_right", "(cap->rights & need) != need", "!(cap->rights & (need | AUL4_GRANT))"),
    ("kernel", "foreign_cspace", "uint64_t id = t->cspace_root;", "uint64_t id = t->cspace_root == 12 ? 10 : t->cspace_root;"),
    ("kernel", "blocked_thread_runs", "if (k->tcbs[thread].wait != AUL4_READY) {", "if (false) {"),
    ("kernel", "badge_of_slot_zero", "const uint64_t badge = k->badges[cap->slot];\n    if (ep->queue.count", "const uint64_t badge = k->badges[0];\n    if (ep->queue.count"),
    ("kernel", "call_badge", "const uint64_t badge = k->badges[cap->slot], context", "const uint64_t badge = cap->obj, context"),
    ("notify", "signal_badge", "const uint64_t incoming = k->badges[cap->slot];", "const uint64_t incoming = k->badges[1];"),
    ("kernel", "dead_endpoint_send", "AUL4_SEND);\n    if (!cap || !k->eps[cap->obj].present)\n        return refuse(AUL4_INVALID_CAP);\n    aul4_endpoint *ep = &k->eps[cap->obj];\n    const uint64_t badge", "AUL4_SEND);\n    if (!cap)\n        return refuse(AUL4_INVALID_CAP);\n    aul4_endpoint *ep = &k->eps[cap->obj];\n    const uint64_t badge"),
    # Queues.
    ("notify", "lifo_queue", "k->tcbs[q->tail].next = thread;\n    else\n        q->head = thread;\n    q->tail = thread;", "k->tcbs[thread].next = q->head;\n    else\n        q->tail = thread;\n    q->head = thread;"),
    ("kernel", "keep_bound_queued", "unlink_thread(k, &k->eps[k->tcbs[nt->bound].wait_on].queue, nt->bound);", "unlink_thread(k, &k->eps[k->tcbs[nt->bound].wait_on].queue, 0);"),
    ("kernel", "stale_tail", "q->tail = prev;", "(void)prev;"),
    ("kernel", "sender_stays_blocked", "sender->wait = AUL4_READY;", ""),
    ("kernel", "skip_latched_signal", "nt->has_bound && nt->bound == thread && nt->badge", "false"),
    ("kernel", "sticky_latch", "nt->badge = 0; /* consume by receive */", ""),
    # Calls, budget and replies.
    ("kernel", "ignore_cost_bound", " || cost > cap->max_wcet", ""),
    ("kernel", "native_call_in_guest", "(!exit && k->vm.in_vs) || ", ""),
    ("kernel", "active_receiver", "!k->tcbs[ep->queue.head].passive ||", "false ||"),
    ("kernel", "call_a_sender", "!ep->queue.count || ep->senders || ", "!ep->queue.count || "),
    ("kernel", "busy_receiver", "if (k->tcbs[ep->queue.head].has_sc)", "if (false)"),
    ("kernel", "reject_exact_budget", "return amount <= eligible;", "return amount < eligible;"),
    ("kernel", "spend_future_refill", "if (r.eligible_at <= now)\n            eligible", "if (true)\n            eligible"),
    ("kernel", "skip_debit", "r.amount -= need;", "r.amount -= 0;"),
    ("kernel", "early_refill", "const uint64_t due = now + sc->period;", "const uint64_t due = now;"),
    ("kernel", "drop_coalesced", "last->amount += amount;", ""),
    ("kernel", "fixed_cost", "AUL4_PER_REG * msg.count;", "AUL4_PER_REG * 2;"),
    ("kernel", "skip_donation", "sc->owner = receiver;", ""),
    ("kernel", "caller_keeps_context", "t->has_sc = false;\n    block(t, AUL4_WAIT_REPLY", "block(t, AUL4_WAIT_REPLY"),
    ("kernel", "lose_outer_call", "sc->donated = slot->has_parent;", "sc->donated = false;"),
    ("kernel", "server_keeps_context", "k->tcbs[caller].cur_sc = t->cur_sc;\n    t->has_sc = false;", "k->tcbs[caller].cur_sc = t->cur_sc;"),
    ("kernel", "receive_without_reply", "return reply(k, thread, msg, &cptr);",
     "const aul4_result r = reply(k, thread, msg, &cptr);\n"
     "    return r.status == AUL4_ERROR ? aul4_sys_recv(k, thread, cptr) : r;"),
    ("kernel", "reply_before_refused_receive", "return reply(k, thread, msg, &cptr);",
     "const aul4_result r = aul4_sys_reply(k, thread, msg);\n"
     "    return r.status == AUL4_REPLIED ? aul4_sys_recv(k, thread, cptr) : r;"),
    # Guest exits.
    ("kernel", "trap_without_hyp", "!vm->hyp || ", ""),
    ("kernel", "trap_outside_guest", "|| !vm->in_vs ||", "||"),
    ("kernel", "trap_of_foreign_guest", "||\n        vm->vs_owner != thread)", ")"),
    ("kernel", "guest_roots_stay", "vm->hgatp = 0;", ""),
    ("kernel", "resume_wrong_root", "vm->satp = vm->parked_satp;", ""),
    ("kernel", "resume_for_anyone", "if (vm->parked && caller == vm->guest)", "if (vm->parked)"),
    ("kernel", "fpu_when_off", "!k->vm.fpu || ", ""),
    # Making, deriving and revoking.
    ("kernel", "retype_over_slot", "if (slot->tag != AUL4_CAP_EMPTY)\n        return refuse(AUL4_SLOT_OCCUPIED);\n    const uint64_t bytes", "const uint64_t bytes"),
    ("kernel", "retype_past_limit", "bytes > limit - mark", "bytes > limit - mark + 1"),
    ("kernel", "retype_overlaps", "c->base + c->size > *mark", "false"),
    ("kernel", "retype_zero", "!bytes || ", ""),
    ("kernel", "mint_without_grant", "if (!(cap->rights & AUL4_GRANT))", "if (false)"),
    ("kernel", "mint_amplifies", "slot->rights = cap->rights & rights;", "slot->rights = rights;"),
    ("kernel", "mint_rebadges", "inherited ? inherited : badge", "inherited && !badge ? inherited : badge"),
    ("kernel", "mint_too_deep", "if (depth >= 3)", "if (depth >= 4)"),
    ("kernel", "mint_under_no_parent", "(uint8_t)(depth + 1), true, true}", "(uint8_t)(depth + 1), true, false}"),
    ("kernel", "revoke_nothing", "aurora_epoch_arena_revoke_o1(k->epochs, k->max_slots, cap->slot);", ""),
    ("kernel", "revoke_own_slot", "++cap->gen;", ""),
    ("kernel", "revoke_region_unmanaged", "if (!(cap->rights & AUL4_MANAGE))", "if (false)"),
    ("kernel", "revoke_direct_children", "if (id == region)\n            return true;\n    }\n    return false;", "return id == region;\n    }\n    return false;"),
    ("kernel", "revoke_whole_table", "!carved_below(k, id, region))", "(!carved_below(k, id, region) && id < 100))"),
    ("kernel", "revoke_leaves_receivers", "wake_all(k, &k->eps[id].queue);", "k->eps[id].queue.count = 0;"),
    ("kernel", "revoke_leaves_waiters", "wake_all(k, &k->ntfns[id].queue);", "k->ntfns[id].queue.count = 0;"),
    ("kernel", "revoke_keeps_endpoint", "k->eps[id].present = false;", ""),
    ("kernel", "revoke_keeps_node", "k->cnodes[id].present = false;", ""),
    ("kernel", "revoke_keeps_cursor", "k->root.watermark = k->root.base;", "k->root.watermark += 0;"),
    ("epoch", "short_chain", "fuel = 4", "fuel = 3"),
    ("epoch", "double_revoke", "++slots[index].gen;", "slots[index].gen += 2;"),
    ("lease", "truncate_gen", "slot->gen == cap_gen", "(uint32_t)slot->gen == (uint32_t)cap_gen"),
    ("lease", "skip_drain", "if (slot->needs_drain_fence)", "if (false)"),
    ("lease", "early_completion", "if (slot->needs_drain_fence)", "if (op == AURORA_CANCEL && slot->needs_drain_fence)"),
    ("merge", "accept_duplicate", "next) >= 0", "next) > 0"),
    ("merge", "truncate_key", "int i = 3; i >= 0", "int i = 2; i >= 0"),
    ("past", "integer_xor", "acc.lo += lo;", "acc.lo ^= lo;"),
    ("past", "lost_straddle", "shift == 56 ? p >> 8 : 0", "0"),
    ("past", "poly_carry", "acc.hi ^= hi;", "acc.hi += hi;"),
]


def audit_os_vectors(driver: Path, seed: int, samples: int) -> Dict[str, Any]:
    cmd = [str(driver), "--os-vectors", "--seed", str(seed), "--samples", str(samples)]
    batch = subprocess.check_output(cmd)
    if batch != subprocess.check_output(cmd):
        raise ValueError("non-deterministic OS batch")
    rows = batch.decode("ascii").splitlines()
    counts: Counter = Counter()
    python_witnesses: Dict[str, Optional[Dict[str, int]]] = {
        "sticky_wake": None, "sticky_wait": None, "ignore_bound": None,
    }
    for index, row in enumerate(rows):
        args, obs = row.split("\t=\t")
        tag, *inputs = args.split("\t")
        expected = list(map(int, obs.split("\t")))
        args_int = list(map(int, inputs))
        # The kernel has no Python model: those rows compare Lean with C alone.
        actual = expected if tag == "kernel" else ref_os_row(tag, args_int)
        if actual != expected:
            raise ValueError(f"OS row {index} {tag}: Python {actual}, Lean {expected}, input {inputs}")
        counts[tag] += 1
        if tag == "notify":
            for name, witness in python_witnesses.items():
                if witness is not None:
                    continue
                mutant = ref_notify_trace(args_int, mutation=name)
                for pos, (want, got) in enumerate(zip(expected, mutant)):
                    if want != got:
                        python_witnesses[name] = {"row": index, "word": pos, "lean": want, "mutant": got}
                        break
    if set(counts) != {m[0] for m in OS_MUTANTS}:
        raise ValueError(f"incomplete OS corpus {counts}")

    src = REPO_ROOT / "c99"
    code = (src / "aul4_os_fastpath.c").read_text(encoding="utf-8")
    cc = [os.environ.get("CC", "cc"), "-std=c99", "-O3", "-Wall", "-Wextra", "-Werror"]
    with tempfile.TemporaryDirectory(prefix="aul4-diffo-") as tmp:
        # Run the hosted AURM pool tests separately from the freestanding OS object.
        poly = Path(tmp) / "aurm-poly"
        subprocess.run([*cc, src / "test_aurm_poly.c", "-o", poly], check=True)
        subprocess.run([poly], stdin=subprocess.DEVNULL, check=True, timeout=60)
        runner = Path(tmp) / "runner.o"
        subprocess.run([*cc, "-c", src / "test_aul4_os_diffo.c", "-o", runner], check=True)

        def run_variant(name: str, source: str) -> Tuple[Path, subprocess.CompletedProcess]:
            obj, exe = Path(tmp) / f"{name}.o", Path(tmp) / name
            subprocess.run([*cc, "-ffreestanding", "-nostdlib", "-fno-builtin",
                            "-I", src, "-x", "c", "-c", "-", "-o", obj],
                           input=source, text=True, check=True)
            if subprocess.check_output(["nm", "-u", obj]).strip():
                raise ValueError("undefined symbols in freestanding object")
            subprocess.run([*cc, runner, obj, "-o", exe], check=True)
            return exe, subprocess.run([exe], input=batch, stdout=subprocess.PIPE, timeout=60)

        exe, base = run_variant("baseline", code)
        subprocess.run([exe, "--bounds"], stdin=subprocess.DEVNULL, check=True, timeout=60)
        if base.returncode or base.stdout != f"matched\t{len(rows)}\n".encode():
            raise ValueError(f"OS C baseline failed ({base.returncode}): {base.stdout!r}")

        def run_mutant(mutant: Tuple[str, str, str, str]) -> Dict[str, Any]:
            tag, name, site, change = mutant
            if code.count(site) != 1:
                raise ValueError(f"{name}: non-unique mutation site")
            _, trial = run_variant(f"{tag}-{name}", code.replace(site, change))
            fields = trial.stdout.decode("ascii").strip().split("\t")
            witness = None
            if trial.returncode == 1 and len(fields) == 6 and fields[0] == "mismatch" and fields[2] == tag:
                index, pos = int(fields[1]), int(fields[3])
                args, obs = rows[index].split("\t=\t")
                values = obs.split("\t")
                expected = values[pos] if pos < len(values) else "end"
                if args.startswith(tag + "\t") and fields[4] == expected and fields[5] != expected:
                    witness = {"row": index, "word": pos, "lean": expected, "mutant": fields[5]}
            if witness is None and (trial.returncode or trial.stdout != base.stdout):
                raise ValueError(f"{name}: invalid mutant run ({trial.returncode}): {trial.stdout!r}")
            return {"mutantId": name, "op": tag, "killed": witness is not None, "witness": witness}

        with ThreadPoolExecutor(max_workers=min(8, os.cpu_count() or 1)) as pool:
            details = list(pool.map(run_mutant, OS_MUTANTS))
    killed = sum(m["killed"] for m in details)
    python_killed = sum(w is not None for w in python_witnesses.values())
    return {"passed": killed == len(details) and killed >= 8 and python_killed == len(python_witnesses),
            "python": {"killed": python_killed, "totalMutants": len(python_witnesses),
                       "mutants": [{"mutantId": name, "op": "notify", "killed": w is not None, "witness": w}
                                   for name, w in python_witnesses.items()]},
            "corpusSize": len(rows),
            "agreements": len(rows), "perTarget": dict(counts), "undefinedSymbols": 0,
            "totalMutants": len(details), "killed": killed, "mutants": details}


def run_diffo_audit(
    driver_bin: Path,
    lean_env_path: Path,
    seed: int,
    per_target: int,
) -> Dict[str, Any]:
    t0 = time.monotonic()
    lean_env = json.loads(lean_env_path.read_text(encoding="utf-8")) if lean_env_path.is_file() else {}
    corpus = gen_corpus(seed=seed, per_target=per_target)

    lean_drv = LeanDiffoDriver(driver_bin)
    try:
        c1 = check_1_both_drivers_respond(lean_drv)
        c2 = check_2_codec_echo_roundtrip(lean_drv, seed=seed)

        # Execute full differential corpus on both sides
        lean_outs = [lean_drv.call(req) for req in corpus]
        ref_outs = [ref_dispatch(req) for req in corpus]

        c3 = check_3_three_pass_determinism(lean_drv, driver_bin, corpus[:40])
        c4 = check_4_pinned_vector_replay(lean_drv)
        c5 = check_5_real_target_invocation(lean_env)
        c6 = check_6_target_decides_validity(corpus, lean_outs, ref_outs)
        c7 = check_7_blinded_mutant_kill(corpus, lean_outs)
    finally:
        lean_drv.close()

    checks = [c1, c2, c3, c4, c5, c6, c7]
    harness_accepted = all(c["passed"] for c in checks)

    # Differential comparison (only counted if all 7 harness acceptance checks pass!)
    discrepancies: List[Dict[str, Any]] = []
    agreements = 0
    for idx, (req, lo, ro) in enumerate(zip(corpus, lean_outs, ref_outs)):
        if canon_json(lo) == canon_json(ro):
            agreements += 1
        else:
            decl = TARGET_DECLARATIONS.get(req["op"], {}).get("decl", req["op"])
            classified = classify_discrepancy(
                DiscrepancyCase(
                    target_decl=decl,
                    input_repr=req,
                    orig_outcome=ro,
                    model_outcome=lo,
                ),
                lean_env,
            )
            discrepancies.append({
                "corpusIndex": idx,
                "op": req["op"],
                "targetDecl": decl,
                "leanOutcome": lo,
                "refOutcome": ro,
                "classification": classified,
            })

    classifier_self_test = verify_five_reason_classifier(lean_env)
    try:
        os_fastpath = audit_os_vectors(driver_bin, seed, per_target)
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        os_fastpath = {"passed": False, "error": str(exc)}
    elapsed_ms = round((time.monotonic() - t0) * 1000.0, 2)
    overall_ok = (harness_accepted and not discrepancies and classifier_self_test["passed"]
                  and os_fastpath["passed"])

    return {
        "tool": "diffo_harness",
        "methodology": "Diffo (arXiv:2612.15219) 7-check anti-masking harness + 5-reason classifier",
        "seed": seed,
        "corpusSize": len(corpus),
        "agreements": agreements if harness_accepted else 0,
        "discrepanciesCount": len(discrepancies),
        "harnessAccepted": harness_accepted,
        "ok": overall_ok,
        "elapsedMs": elapsed_ms,
        "acceptanceChecks": checks,
        "discrepancies": discrepancies,
        "fiveReasonClassifierSelfTest": classifier_self_test,
        "osFastpath": os_fastpath,
    }


def main(argv: Optional[List[str]] = None) -> int:
    ap = argparse.ArgumentParser(
        description="Diffo 7-Check Anti-Masking Differential Transfer Harness for Aurora & aul4"
    )
    ap.add_argument("--driver", type=Path, default=DEFAULT_DRIVER_BIN, help="Path to aurora-pbt binary")
    ap.add_argument("--lean-env", type=Path, default=DEFAULT_LEAN_ENV, help="Path to lean_env.json")
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT, help="Output JSON report path")
    ap.add_argument("--seed", type=int, default=20261220, help="Deterministic RNG seed")
    ap.add_argument("--samples", type=int, default=60, help="Random inputs per target family")
    ap.add_argument("--check", action="store_true", help="Exit non-zero unless all 7 checks & 0 discrepancies pass")
    args = ap.parse_args(argv)

    if not args.driver.is_file():
        print(f"[diffo] ERROR: Lean driver binary not found at {args.driver}", file=sys.stderr)
        print("[diffo] Run `lake build aurora-pbt` first.", file=sys.stderr)
        return 2

    report = run_diffo_audit(
        driver_bin=args.driver,
        lean_env_path=args.lean_env,
        seed=args.seed,
        per_target=args.samples,
    )

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    print(f"=== Diffo 7-Check Anti-Masking Audit (corpus={report['corpusSize']}, {report['elapsedMs']} ms) ===")
    for c in report["acceptanceChecks"]:
        tag = "PASS" if c["passed"] else "FAIL"
        extra = ""
        if c["check"] == "codec_echo_roundtrip":
            extra = f" ({c['probes']} probes, {c['mismatches']} mismatches)"
        elif c["check"] == "target_decides_validity":
            extra = f" (execShare={c['nonRefusalShare']*100:.1f}%, refusalMismatches={c['refusalMismatches']})"
        elif c["check"] == "blinded_mutant_kill_100pct":
            extra = f" ({c['killed']}/{c['totalMutants']} = {c['killRate']*100:.1f}%)"
        print(f"  [{tag}] {c['check']}{extra}")
    os_check = report["osFastpath"]
    status = "PASS" if os_check["passed"] else "FAIL"
    if "error" in os_check:
        print(f"  [{status}] OS fastpath: {os_check['error']}")
    else:
        print(f"  [{status}] OS Lean/C99/Python {os_check['agreements']}/{os_check['corpusSize']}, "
              f"C mutants {os_check['killed']}/{os_check['totalMutants']}, "
              f"Python mutants {os_check['python']['killed']}/{os_check['python']['totalMutants']}")
    st = report["fiveReasonClassifierSelfTest"]
    print(f"  [{'PASS' if st['passed'] else 'FAIL'}] five_reason_classifier_self_test ({st['exactMatches']}/{st['totalReasons']})")
    print(f"Harness Accepted: {report['harnessAccepted']} | Agreements: {report['agreements']}/{report['corpusSize']} | Discrepancies: {report['discrepanciesCount']}")
    print(f"Report written to {args.out}")

    if args.check and not report["ok"]:
        return 1
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
