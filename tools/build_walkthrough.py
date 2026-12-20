#!/usr/bin/env python3
"""
Deterministic Deep Architectural Walkthrough & Decision-Ledger Builder for `dwwn`.

Reads live Lean 4.37.1 modules (`Aurora/`, `Aul4/`) and Markdown specifications in the
repository and emits `docs/map/walkthrough.html` — a self-contained, zero-network,
keyboard-navigable (`1`..`6`, `/`, `←`/`→`, dark/light theme) interactive walkthrough covering:
  1. How the Proof & Compiler System Is Reimagined (8 collapse transformations)
  2. Trailblazed vs. Cartographed vs. Needs Permission (30+ items + 12 explicit decision forks)
  3. Master Equivalence, Commuting-Square & Soundness Atlas (14 formal proof squares + SVG)
  4. Deterministic Cost, Static Audit & Complexity Ledger (exact algebraic & static formulas)
  5. Constellation Interactions & ML/Systems Co-Design (zkEVM/Solana, Bushel, aul4, MoE/RLM, PAST)
  6. Four-General Metatheory Execution Roadmap & Public Release Checklist

Usage:
  python3 tools/build_walkthrough.py          # write docs/map/walkthrough.html
  python3 tools/build_walkthrough.py --check  # verify docs/map/walkthrough.html is up to date
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT_HTML = ROOT / "docs" / "map" / "walkthrough.html"


def scan_live_repo_metrics() -> dict:
    lean_files = sorted(
        p for p in list((ROOT / "Aurora").rglob("*.lean")) + list((ROOT / "Aul4").rglob("*.lean"))
        + [ROOT / "Aurora.lean", ROOT / "Aul4.lean"]
        if p.is_file()
    )
    md_files = sorted(
        p for p in ROOT.rglob("*.md")
        if ".lake" not in p.parts and ".git" not in p.parts
    )
    total_lean_loc = 0
    total_theorems = 0
    total_defs = 0
    total_gates = 0
    lean_modules = []

    for lf in lean_files:
        txt = lf.read_text(encoding="utf-8")
        lines = txt.splitlines()
        loc = len(lines)
        total_lean_loc += loc
        thms = len(re.findall(r"^\s*(?:public\s+|private\s+)?theorem\s+([A-Za-z0-9_'.]+)", txt, flags=re.M))
        defs = len(re.findall(r"^\s*(?:@\[expose\]\s+)?(?:public\s+|private\s+)?(?:def|structure|inductive|abbrev)\s+([A-Za-z0-9_'.]+)", txt, flags=re.M))
        gates = 0
        for m in re.finditer(r"^#verify_constructive\s+((?:[A-Za-z0-9_'.]+\s*)+)", txt, flags=re.M):
            names = [tok for tok in m.group(1).split() if tok and not tok.startswith(("--", "/-", "#"))]
            gates += len(names)
        total_theorems += thms
        total_defs += defs
        total_gates += gates
        lean_modules.append({
            "path": lf.relative_to(ROOT).as_posix(),
            "loc": loc,
            "theorems": thms,
            "defs": defs,
            "gates": gates,
        })

    total_md_loc = sum(len(p.read_text(encoding="utf-8").splitlines()) for p in md_files)
    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip() if (ROOT / "lean-toolchain").is_file() else "leanprover/lean4:v4.37.1"

    return {
        "toolchain": toolchain,
        "leanModuleCount": len(lean_files),
        "leanLoc": total_lean_loc,
        "theoremCount": total_theorems,
        "defCount": total_defs,
        "gateCount": total_gates,
        "mdCount": len(md_files),
        "mdLoc": total_md_loc,
        "leanModules": lean_modules,
    }


WALKTHROUGH_DATA = {
    "reimagined": [
        {
            "id": "R1",
            "title": "1. From Unproved 5-Way Syntactic Normalization to Semantics-First Checked Derivations",
            "legacy": "Syntax-first ambition asked one combined calculus (SkewRig + classical K + impredicative Prop_G +Controlled Unfolding + large code elimination) to normalize before trusting anything — hitting Abel-Coquand (2020) on impredicative definitionally-irrelevant Prop_G and risking stranding 1.7M lines of existing Lean 4 proofs.",
            "aurora": "Lean 4.37.1 defines ground operational, resource, probabilistic, and hardware meanings. Aurora judgments are semantic predicates over computations (PRL / Amal Ahmed verified-linking style); Aurora proofs and rewrites are explicit first-class derivation DAGs (`checkDeriv d = .ok -> Meaning`). The polarized adjoint surface (`(L <-> K) < M_0 < G`) is the elaborator emitting checked derivations — so open normalization becomes an elaborator completeness/usability accelerator, `G` denotes host Lean `Prop` directly, and existing Lean 4 theorems + `PanZk/ZkLean` enter with `.leanKernel` trust labels.",
            "files": ["Aurora/Core/ModesAndGrades.lean", "Aurora/Core/ABTAndCAM.lean", "foundations/01-polarized-adjoint-core.md", "archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md"],
            "status": "trailblazed"
        },
        {
            "id": "R2",
            "title": "2. From 7 Fragmented First-Order IRs to One Free gs-Monoidal RVSDG Region Core",
            "legacy": "Seven incompatible first-order IRs (`RvLift.Sem`, `Trjitt.LcnfFun`, `WRegion`, `RvsdgRegion`, `Obend.LExpr`, `TransparentRun.VOp`, `Arx.Prog`) forced separate symbolic evaluators, e-graph replayers, and completeness schedulers (`SlabRun`'s 11-kind scheduler).",
            "aurora": "One signature-parametric RVSDG-shaped `Aurora.Region` IR with simultaneous parallel multi-writes (for ISA step tables), `let` carrying the 4 binder kinds (`let_cell`, `let_virt`, `let_share`, `join`) + unified `commit(phase, holder)`, `gamma` mux branches, bounded `theta` loops (`for i < N carry s`), and a marked algebraic `VOp` sublanguage. Initiality is Corradini-Gadducci's free gs-monoidal category (telescopes up to independent-`let` commutation): copying/sharing is explicit structure (unsharing is NOT an equation), making deterministic cost folds mathematically canonical.",
            "files": ["Aurora/Core/ABTAndCAM.lean", "proof-machine/01-aff-programs-and-index-mbps.md", "machines-and-silicon/01-isa-lifting-and-binary-tv.md"],
            "status": "cartographed"
        },
        {
            "id": "R3",
            "title": "3. From 4 Handwritten Verifier Stacks & Per-Program `receive_hom` to `Aurora.Choreo` + Once-Proved `stage_sound`",
            "legacy": "Every protocol maintained 4 verifier twins: `*C` tagless-final C exports (~300-line manual `receive_hom` per module + unverified Rust statement encoders), `TransparentVm` monadic child verifiers, `Sheetpan` recursion templates, and hand-authored `EvmDsl` / Rust `dsig-solana-sbf` on-chain verifiers (`FlatCSound` had 0 inhabited end-to-end instances).",
            "aurora": "Protocols are authored once in mode-indexed `Aurora.Choreo` (prover private state as type index `P -> Q`, messages and challenges as lexical binders). `C.toPublic` projects the computable receiver into `Aurora.Region` (hash/control shell + marked `VOp` algebraic core); closed-boundary `Aurora.Meta.stage` normalizes higher-order abstractions with ONE `stage_sound` theorem; and canonical `GIDesc` `encodeWords` closes the absorbed-bytes vs. evaluated-words gap by `rfl`.",
            "files": ["Aurora/Proof/PresSquares.lean", "proof-machine/02-oracle-algebra-and-hiding.md", "proof-machine/04-receivers-recursion-and-chains.md", "archaeology/13-choreographic-epp-and-late2026-zk-frontier.md"],
            "status": "trailblazed"
        },
        {
            "id": "R4",
            "title": "4. From 12 Layout Evaluators & GPU Unswizzle Passes to Ordered Read-Once `MBP`s = `TensorLayout`",
            "legacy": "12 separate layout/weight evaluators (`WiringCSound` 1,105 lines per idiom), Rust-only placement (`hplan` unproved), and GPU/systolic kernels forced to unswizzle/transpose SRAM tensors back to flat row-major arrays before proving.",
            "aurora": "Ordered-unary and paired Read-Once Matrix Branching Programs (`evalUnaryMleFast_eq_mleUnary`, `mbp_evalMleFast_eq_mle2` mechanized in Lean 4.37.1) unify PIOP wiring weights, jagged contiguous placement (`w = 2..3` in 1 term/segment), Triton `F_2` Linear Layouts, and NVIDIA CuTe swizzles (`det_F2(P_bank M_swiz^-1 A_thr) = 1` proves 1-cycle zero SRAM bank conflicts AND preserves `Codeword-IS-Storage` LCH subspaces at `w = 1` paired / `w <= 8` flat). One compiled `UInt64`-scratch generic evaluator retires per-idiom kernel proofs.",
            "files": ["Aurora/Proof/MBP.lean", "Aurora/Proof/PresSquares.lean", "proof-machine/01-aff-programs-and-index-mbps.md", "archaeology/15-formal-hw-codesign-and-sub15x-moe-zkml.md"],
            "status": "trailblazed"
        },
        {
            "id": "R5",
            "title": "5. From Monolithic Batch Proofs (`74%` Bank Wall & `>= 2.0x` MoE HBM Wall) to Ground-Zero `Aurora.Fold`",
            "legacy": "Treating folding as an outer wrapper hit two walls: (a) `fp-pcs.md` spent 74% (24.65M / 33.17M words) inside recursion on `mergeBankWeights` (17.33M) + duplex coin replay (7.32M); (b) backward GKR (`Layer 39 -> 0`) on `Qwen4-35B-A3B` evicted 50-128 MB GPU L2 16x-360x over, forcing a 2nd full HBM weight read (`>= 2.05x-2.14x` floor).",
            "aurora": "Open Proof-Folding `(Stmt, FoldAcc) -> (Stmt', FoldAcc')` sits at Ground Zero: (a) Forward In-SRAM Per-Layer MoE Folding commits tiny `4-262 KB` sublayer boundaries `h_l`, squeezes forward challenges while `17.8 MB` 32-expert `MXFP4` slabs are 100% resident in GPU L2 (`0` 2nd HBM weight read!), contracting 7-bucket 0-mul Horner + `[RRR16]` checksums on idle INT64 ALUs (`1.20x-1.36x` bit-exact `2^-128` QROM!); (b) internal `DagPcd` folds either run transparently behind boundary VEIL hiding or accumulate Frigo-Shelat 1-square hiding-bank claims; (c) `<P | B | Q>` unifies local fusion, 2-party `BlindedPortZk`, and offline DA `CoReceipt`s.",
            "files": ["proof-machine/04-receivers-recursion-and-chains.md", "semantic-os/03-open-world-soonvars-and-portals.md", "archaeology/15-formal-hw-codesign-and-sub15x-moe-zkml.md"],
            "status": "cartographed"
        },
        {
            "id": "R6",
            "title": "6. From Ad-Hoc Rewriters Conflating Validity & Cost to the 3-Reading Optimizing Verifying Rewriter",
            "legacy": "Earlier e-graph passes lacked binders/slots (blowing up on loops), while early `dwwn` drafts baked `guiraudHeat tgt < guiraudHeat src` inside certificate validity (blocking cost-neutral normalizations) and labelled product-virtualization `Delta_eps = 0` when degree growth shifts sumcheck error.",
            "aurora": "`Aurora.Rewrite` (`SlottedEgglog x turchin` `scTotal` + `symRun_subst` loop-to-`theta` folding) keeps `Type`-valued `RewriteCert src tgt` (carrying computable `pushWit`/`pullWit`) and strictly separates three readings: (1) semantic equivalence validity (`< 2 ms` replay), (2) RBR soundness-error delta `Delta_eps` (`+Delta_deg / |F|`), and (3) cone-propagated deterministic `CostVector` bounded below by spectral mean-width routing floors — driving generated `SBPFv3` (`< 250k` CU via `sol_keccak256`) and `Jaune` EVM (`< 24 KB`) verifiers to hand-tuned tightness with zero handwritten code.",
            "files": ["foundations/03-staging-nbe-and-supercompile.md", "foundations/04-arrows-refinement-and-judges.md", "archaeology/14-lithium-dimsum-egglog-systems-automation.md"],
            "status": "cartographed"
        },
        {
            "id": "R7",
            "title": "7. From 6 Separate Resource Calculi to One Spatio-Temporal Context `(Phi ; Delta)`",
            "legacy": "Separate formalisms for `SkewRig` in-place memory, `UmemPcm` spatial capabilities, `Lithium` `Gamma;Delta` framing, `Fin n` eager random-tape splitting (`56k` LoC `finProdJoin`), causal sponge ordering, and hardware pipeline hazard tracking.",
            "aurora": "One parametric two-zone context `(Phi ; Delta)` (persistent core `core(Phi) = Phi` beside non-duplicable radix-keyed `Delta` graded by `FIPGrade x EventWindow(G) x ClockExpr`): `BunchedUmem.splitView_of_support` splits 16-ary capability views in deterministic `O(|S|)` (`O(1)` untouched-subtree bypass, mechanized in `BunchedUmem.lean`); `Anvil` register loan-time is literally spatial `loan(r, [e_s, S_e))` checked by `CertCut(R_farkas)`; and `AuroraProb` lazy `Alloc` presheaves handle unequal coin counts `|D_1| != |D_2|` and order-`d` CMOS glitch-cone independence.",
            "files": ["Aurora/Core/ModesAndGrades.lean", "Aurora/Core/BunchedUmem.lean", "foundations/02-skewrig-fip-and-memory.md", "archaeology/12-probabilistic-bunched-logic-and-owl-crypto.md"],
            "status": "trailblazed"
        },
        {
            "id": "R8",
            "title": "8. From Per-Feature Kernel Forks (`l4v` `ARM_HYP`) & Unproved Assembly to `aul4` `Orn_0` + Semantic Linking `[[tau]]`",
            "legacy": "Monomorphic HOL datatypes forced `l4v` to fork ~250k-LoC trees for `HYP`, re-prove 4 page-table stacks, and leave `traps.S` + CSR/TLB fences (`hfence.gvma`) outside C verification; 3 separate ISA lifters (`rvlift`, `solana-lift`, `Dreggference/Evm`) duplicated symbolic execution.",
            "aurora": "`aul4` indexes kernel objects by `KernelFeatures` (`Orn_0` erases disabled `VCPU` branches/fields to `0` physical words, matching 0-diff C builds — mechanized in `Aul4/KernelSpec.lean`), frames generic IPC across optional banks for all 32 feature profiles at once, hoists 15-read `Sv39 x Sv39x4` 2-stage walks (`hoisted_twostage_tlb_sound`), and links compiled `L_SkewRig` code, `traps_rv64.S` assembly, and `dwwn-accel` SIMD slice kernels as inhabitants of ONE semantic target-code predicate `[[Gamma |- tau]]` over generic `Machine`/`Table` tables.",
            "files": ["Aul4/KernelSpec.lean", "machines-and-silicon/01-isa-lifting-and-binary-tv.md", "machines-and-silicon/04-aul4-cross-arch-microkernel.md", "machines-and-silicon/05-capability-tcu-and-systolic-codesign.md"],
            "status": "trailblazed"
        }
    ],
    "ledger": [
        {
            "id": "T-01",
            "cat": "trailblazed",
            "area": "Core & Gates",
            "title": "Compile-Time Constructivity & Anti-Vacuity Firewall (`Aurora.Gate.NoScar`)",
            "detail": "Live in `Aurora/Gate/NoScar.lean` (268 LoC). Walks both `Lean.collectAxioms` and local `setExporting false` module declarations to enforce `axioms <= {propext, Quot.sound}`, rejecting `sorryAx`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`, custom axioms, `True` conclusions, `False`/`Empty` premises, and `P -> P` binder projections. Currently enforces 104/104 `#verify_constructive` gates across `Aurora` and `Aul4`.",
            "refs": ["Aurora/Gate/NoScar.lean", "Aurora/AuditMain.lean"]
        },
        {
            "id": "T-02",
            "cat": "trailblazed",
            "area": "Core & Grades",
            "title": "6-Point `SkewRig` (`linExact` Included), 4-Mode `(L <-> K) < M0 < G`, `CAL` Polarity & `Orn_0` Erasure",
            "detail": "Live in `Aurora/Core/ModesAndGrades.lean` (483 LoC) & `GIDesc.lean` (196 LoC). Proves `uniqueness_linearity_opposite`, `linExact_neither_droppable_nor_duplicable`, `closure_lock`, `exact_closure_lock`, `mul_not_assoc` (`(omega * uniq) * omega = bot` vs `omega * (uniq * omega) = omega`), `ghost_no_downward_flow`, and `orn0_runtimeWords_invariance`.",
            "refs": ["Aurora/Core/ModesAndGrades.lean", "Aurora/Core/GIDesc.lean"]
        },
        {
            "id": "T-03",
            "cat": "trailblazed",
            "area": "Core & Caching",
            "title": "15-Tag `ABT(KernelOp)` Fusion, 64-Bit `CamSummary64` Fast-Filters, Arena Identity & `trace_sound_exact`",
            "detail": "Live in `Aurora/Core/ABTAndCAM.lean` (1,139 LoC) & `Aurora/Proof/PresSquares.lean`. Proves all 4 rename/subst fusion laws once, 1-cycle `closed_subst_bypass` & `open_cutoff_substAt_bypass`, `ne_of_summary_hash36_ne` (36b hash strictly as disequality filter) paired with `arena_handle_eq_iff_abt_eq` (1-cycle collision-resolved handle equality), and `trace_sound_exact` / `convUnder_trace_sound_exact` (recorded-read Controlled-Unfolding cache invariance).",
            "refs": ["Aurora/Core/ABTAndCAM.lean", "Aurora/Proof/PresSquares.lean"]
        },
        {
            "id": "T-04",
            "cat": "trailblazed",
            "area": "Memory & Contexts",
            "title": "16-Ary `BunchedUmem` PCM, `pcmCore`, and Deterministic `O(|S|)` Support Splitting",
            "detail": "Live in `Aurora/Core/BunchedUmem.lean` (970 LoC). Proves `viewOp_comm`, `viewOp_assoc`, `roSensory_idempotent`, `exclLeaf_self_disjoint`, `pcmCore_idem`, and `BunchedCtx.splitBySupport_valid` (`O(1)` short-circuit on untouched subtrees, resolving open-pattern context splitting in `DeLaM` / `SlottedEgglog`).",
            "refs": ["Aurora/Core/BunchedUmem.lean"]
        },
        {
            "id": "T-05",
            "cat": "trailblazed",
            "area": "Proof Machine",
            "title": "Non-Lockstep Scheduled & Ordered-Unary Read-Once `MBP` MLE Theorems + Width-1/2 Idioms",
            "detail": "Live in `Aurora/Proof/MBP.lean` (2,025 LoC) & `PresSquares.lean` (579 LoC), corroborated by `Mbp.lean` & `Ranks.lean` probes. Proves `mbp_evalMleFast_eq_mle2` and `evalUnaryMleFast_eq_mleUnary` constructively over any `CommRingModel R` (including Galois rings with zero divisors), plus `prefixLtMbp` (`w=2`), non-lockstep `powerOfTwoShiftMbp` (`w=1`), `xorDisplaceMbp` (`w=1`), `fullBitStagedTranspose_sound` (`w=1`), and reversed-order `bitPairEqUnary_exact` (`w=2`).",
            "refs": ["Aurora/Proof/MBP.lean", "Aurora/Proof/PresSquares.lean"]
        },
        {
            "id": "T-06",
            "cat": "trailblazed",
            "area": "Proof Machine",
            "title": "Prefix-Causal `Recv` + `RbrGhost` With `pullWit` Extraction, `Pres` Re-Indexing Squares & `Hvzk` Composition",
            "detail": "Live in `Aurora/Proof/PresSquares.lean`. Separates computable `Recv` from prefix-causal `RbrGhost`, proves `pullWit_comp`, `RbrGhost.reindex_sound`, `reindex_grade_eq` (`rfl`), `no_vertical_weak_terminal` (distinguishing vertical terminal impossibility from horizontally trivial `I_top`), and `hvzk_comp_defect_add` (`PadsDisjoint`).",
            "refs": ["Aurora/Proof/PresSquares.lean"]
        },
        {
            "id": "T-07",
            "cat": "trailblazed",
            "area": "Microkernel (`aul4`)",
            "title": "`aul4` Feature-Parametric TCB `Orn_0` Erasure, 32-Profile IPC Framing & Hoisted 2-Stage `Sv39 x Sv39x4` TLBs",
            "detail": "Live in `Aul4/KernelSpec.lean` (1,320 LoC). Proves `tcb_hyp_off_zero_extra_words`, `vcpuCap_uninhabited_when_hyp_off`, `generic_ipc_frames_across_optional_banks` (inhabited across all 32 feature configs), `hoisted_twostage_tlb_sound` (collapsing 15 PTE reads/access when `stores(R) _|_ pteFootprint`), and sharpness counterexample `self_modifying_pte_store_diverges_without_rewalk`.",
            "refs": ["Aul4/KernelSpec.lean", "machines-and-silicon/04-aul4-cross-arch-microkernel.md"]
        },
        {
            "id": "T-08",
            "cat": "trailblazed",
            "area": "Sibling Donor Foundations",
            "title": "Proven Sibling Engines Ready for Monorepo Port (`ArkLib-pr` Choreo, `turchin` `scTotal`, `lean-audit-kit`, `trjitt`, `ar-lean-svm`, `jaune`)",
            "detail": "Verified at primary source: (1) `ArkLib-pr` `Interactive/Choreo` + `RBRSoundnessTree` + computable `CompPoly` `Sumcheck` (Lean 4.36 `module` syntax); (2) `turchin` 30-module `0-sorry` Kruskal-WQO total positive supercompiler `scTotal` + 7-rule self-applied compiler generation (`Onion.lean`); (3) `lean-audit-kit` polynomial call-degree, LCNF `ir.sharing`, kernel-heartbeat profiler & cross-repo twin detector; (4) `trjitt` `ReflectDef` + verified `SBPFv3`/x64/Arm64 codegen; (5) `SailBridge/Derive.lean` 49-form RISC-V Stage-1 reflection + `Dreggference/Evm` block 26,651,203 lifter.",
            "refs": ["foundations/06-oplss-hypermechanization-and-lean-monorepo.md", "README.md"]
        },
        {
            "id": "C-01",
            "cat": "cartographed",
            "area": "General 1 (`aurora-core`)",
            "title": "Unified RVSDG `Aurora.Region` IR (Marked `VOp` Core + Free gs-Monoidal Commutation) & Once-Proved `Aurora.Meta.stage_sound`",
            "detail": "Replaces 7 first-order IRs with one signature-parametric RVSDG region type (`let_{cell,virt,share}`, `join`, `commit(phase, holder)`, `gamma`, `theta`, parallel multi-write, marked `VOp`), independent-`let` commutation theorem for evaluation/witness/cost folds, closed-boundary `stage` with let-insertion (`stage_sound` proved once), `Aurora.Deriv` checker, and `DataRefinement` `UInt64` word-slice arenas.",
            "refs": ["foundations/01-polarized-adjoint-core.md", "foundations/03-staging-nbe-and-supercompile.md"]
        },
        {
            "id": "C-02",
            "cat": "cartographed",
            "area": "General 2 (`rewriter-opt`)",
            "title": "3-Reading Optimizing Verifying Rewriter (`SlottedEgglog x turchin`), Jagged `MBP`/`TensorLayout` Kernel & Verified `SBPFv3`/`Jaune` Codegen",
            "detail": "`Type`-valued `RewriteCert` strictly separating semantic validity, `Delta_eps` RBR degree/error shift, and cone-propagated `CostVector` + spectral mean-width routing floors; `symRun_subst` loop-to-`theta` folding; `det_F2 = 1` zero-bank-conflict SRAM swizzle gate; one compiled `UInt64`-scratch generic `MBP` evaluator; `eq(p, rho)` hoisting + `sol_keccak256` span coalescing; verified lowering to `< 250k`-CU Solana `SBPFv3` and `< 24 KB` `Jaune` EVM.",
            "refs": ["foundations/04-arrows-refinement-and-judges.md", "proof-machine/01-aff-programs-and-index-mbps.md", "proof-machine/04-receivers-recursion-and-chains.md"]
        },
        {
            "id": "C-03",
            "cat": "cartographed",
            "area": "General 3 (`proof-fold`)",
            "title": "Mode-Indexed `Aurora.Choreo`, Multi-Algebra `Backend` Signature, Ground-Zero `Aurora.Fold` & 3 `OpeningFs` QROM Welds",
            "detail": "Ports `Choreo` (`C.toPublic -> Aurora.Region`) without `ENNReal` choice contagion; formalizes one `Backend` signature across `A_Bin`, `A_Prime`, `A_Cyclo(kappa >= 2)`, `A_GR`; builds `(Stmt, FoldAcc) -> (Stmt', FoldAcc')` across `[CWYZ26]` `JointOpening`, `DagPcd` + `GigacircuitSparseRam` + `Hotwire`, forward-in-SRAM MoE layer folding (`1.20x-1.36x`), `<P | B | Q>` cut lowerings, and the 3 word-duplex QROM Fiat-Shamir theorems.",
            "refs": ["proof-machine/02-oracle-algebra-and-hiding.md", "proof-machine/03-multi-algebra-backends.md", "archaeology/13-choreographic-epp-and-late2026-zk-frontier.md"]
        },
        {
            "id": "C-04",
            "cat": "cartographed",
            "area": "General 4 (`machines-link`)",
            "title": "Semantic Linking `compile e in [[Gamma |- tau]]`, Generic `Machine`/`Table` 4-Reading Lifters, `Sail` RV64-H Traps & Bidirectional `MetaBushel`",
            "detail": "Unifies compiler correctness, `traps_rv64.S` microkernel assembly, `dwwn-accel` SIMD loops, and `KnoxIPR` hardware pin refinement as inhabitants of `[[Gamma |- tau]]`; extends `Sail` reflection to `encdec` + `step` + RV64 `H` CSRs/traps/`Sv39xSv39x4`; unifies `Svm` & `Jaune` tables; and builds two-way (`Refines` + `PreservesDefined`) + existential `FloorLive` + circuit-cost-derived `MetaBushel` ratchets.",
            "refs": ["machines-and-silicon/01-isa-lifting-and-binary-tv.md", "machines-and-silicon/04-aul4-cross-arch-microkernel.md", "semantic-os/01-panzk-semvm-and-zklean.md"]
        },
        {
            "id": "C-05",
            "cat": "cartographed",
            "area": "Hardware & Silicon (`L3e`)",
            "title": "Region-Scoped `PERM_STORE_CAP` `TCU`s (`0` HBM Tag Tax, `O(1)` `EPVT` Retraction) & Tri-Modal `PAST` (`II = 1`) Systolic Silicon",
            "detail": "Keeps `> 99.5%` of HBM/ZNS (`DataLeaf` weights/codewords) 100% tag-free while confining 3-bit `FIPGrade` + `12b BankHue x 20b AllocColor` (`128 KiB` `EPVT` bitmap + `SpecCapGate` upstream of OoO AGU) to registers, 64-endpoint `TCU`s (`cancel_never_releases`), and `< 0.5%` `CapNode` SRAM; shares `> 82%` `¬mode_gf2` CSA silicon across `MXFP4`, `GF(2^192)`, and `Fp61`/`RNS30` with an on-tile `< 1.12x` `FoldAcc` tap.",
            "refs": ["machines-and-silicon/05-capability-tcu-and-systolic-codesign.md", "archaeology/15-formal-hw-codesign-and-sub15x-moe-zkml.md"]
        },
        {
            "id": "P-01",
            "cat": "permission",
            "area": "Storage & PCS Seam (`proof-fold`)",
            "title": "PERMISSION P-01: Digest Width (`50 B Digest50` vs. Unified `48 B Digest48`) & Pre-Butterfly Stage-0 `Codeword-IS-Storage` Leaf",
            "detail": "Earlier decision kept application `Umem` digests at `50 B` (`PrefixUmem.lean`) while the proof spine moved to `48 B` (6 x u64), and today `OpeningShipped` mixes Stage-0 coset rows `(T0 + a*s, T1 + a*s)` whereas `TensorZoda` hashes plain pre-butterfly columns `(T0, T1)`. Making `rt_Umem = rt_Zoda_Y = rt_BinPcs_0` hold literally requires BOTH moving `Umem` to `Digest48` AND redesigning Stage-0 to commit pre-butterfly columns (receiver applies the `2^f0` butterfly on opened leaves). OPTIONS: (A) Approve unified `Digest48` + pre-butterfly Stage-0 leaf redesign across `Umem`/`Zoda`/`BinPcs`; (B) Keep application `Digest50` separate and share `Digest48` pre-butterfly roots strictly on `!roShoutPage` public DA/weight blobs.",
            "refs": ["semantic-os/02-umem-sel4rt-and-resumptions.md", "archaeology/07-qsag-silicon-and-gigabrain-proof-wiring.md", "archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md"]
        },
        {
            "id": "P-02",
            "cat": "permission",
            "area": "Capability Memory (`aurora-core` / `proof-fold`)",
            "title": "PERMISSION P-02: `Umem` Merkle Arity — Logical 16-Ary `CapNode` With 4-Level Binary Merkle Spine vs. Flat 16-Ary Hashing",
            "detail": "Audit arithmetic check (`TurboSHAKE` `136 B` rate): a flat 16-ary node hashes `16 x 48 = 768 B` (`6` permutations) and opens `15` siblings (`720 B`/level -> `3,600 B` & `30` perms at `2^20` keys). Keeping 16-ary `CapNode` slots in RAM/types (`BunchedUmem.lean`) while hashing each node via an internal 4-level binary Merkle tree opens `4 x 48 = 192 B`/node (`960 B` & `20` perms at `2^20` keys — `3.75x` smaller Merkle proofs!). OPTIONS: (A, Recommended) Logical 16-ary `CapNode` + 4-level binary intra-node Merkle hashing; (B) Pure path-compressed binary radix tree everywhere; (C) Flat 16-ary sponge hashing.",
            "refs": ["Aurora/Core/BunchedUmem.lean", "semantic-os/02-umem-sel4rt-and-resumptions.md"]
        },
        {
            "id": "P-03",
            "cat": "permission",
            "area": "Recursion & Privacy (`proof-fold`)",
            "title": "PERMISSION P-03: Breaking the `74%` (`24.65M`-Word) Recursion Wall — Transparent Internal Folds vs. In-Step Hiding-Bank Folding",
            "detail": "In `fp-pcs.md`, `17.33M / 33.17M` words are `mergeBankWeights` inside the algebraic receiver (not Merkle hashes!). OPTIONS: (A) Same-principal internal `DagPcd` tree folds run transparently (`Plain`, `0` mask-bank words!) and apply VEIL hiding only at external principal/L1 boundaries; (B) Cross-principal `CoReceipt` / stranger merges fold `SealC` / Frigo-Shelat Hilbert-90 1-square hiding-bank linear claims across fold steps; (C, Recommended) Support both modes indexed by `commit(phase, holder)` on `<P | B | Q>` cuts (`Plain` within one prover's cone, deferred bank-fold across principal cuts)!",
            "refs": ["proof-machine/04-receivers-recursion-and-chains.md", "semantic-os/03-open-world-soonvars-and-portals.md"]
        },
        {
            "id": "P-04",
            "cat": "permission",
            "area": "Foundational Policy (`aurora-core` / `proof-fold`)",
            "title": "PERMISSION P-04: Axiom & `Mathlib` Firewall — Strict `0 Classical.choice` Repo-Wide vs. Computable-Cone Gate + Classical `G` Allowed",
            "detail": "Today `Aurora/Gate/NoScar.lean` enforces `axioms <= {propext, Quot.sound}` (`0 Classical.choice`, `0` Mathlib) on 100% of `Aurora` & `Aul4` (`104/104` theorems). Meanwhile `ArkLib-pr` / `DsigProximity.cwyz26_thm4_10` use `Classical.choice` + `Mathlib` in ghost soundness theorems while keeping `Recv` 100% computable. OPTIONS: (A, Recommended) Require `#verify_constructive` (`computable && 0 ghost && 0 choice`) on all `L / K / M_0` executable & `ZkAurora`-exported cones, while allowing `{propext, Classical.choice, Quot.sound}` (and optional isolated `lean-proximity` bridges) inside pure Ghost-mode `G` security reductions; (B) Enforce `0 Classical.choice` and `0` Mathlib across `G` as well.",
            "refs": ["Aurora/Gate/NoScar.lean", "foundations/06-oplss-hypermechanization-and-lean-monorepo.md"]
        },
        {
            "id": "P-05",
            "cat": "permission",
            "area": "Toolchain & Open-Source (`aurora-core`)",
            "title": "PERMISSION P-05: Upstream `leanprover/lean4:v4.37.1` Compatibility vs. Mandatory `emberian/lean4` Compiler/Kernel Fork",
            "detail": "Staying compatible with stock `leanprover/lean4:v4.37.1` lets external collaborators (e.g. MIT CSAIL / ICML-NeurIPS peers) run `lake build` in 9 seconds with zero custom compiler compilation, using `lean-c-link` + `DataRefinement` `UInt64` arenas + `lean-audit-kit` `--kernel` profiling. An `emberian/lean4` fork adds 50 ms intra-module unfolding-budget traps and native multi-word unboxed `@[runtime_free]` `EmitC` structs. OPTIONS: (A, Recommended) Keep `dwwn` 100% buildable on stock `leanprover/lean4:v4.37.1`, treating `emberian/lean4` strictly as an optional drop-in CI/codegen accelerator; (B) Require `emberian/lean4` as the `lean-toolchain` pin.",
            "refs": ["lean-toolchain", "foundations/06-oplss-hypermechanization-and-lean-monorepo.md"]
        },
        {
            "id": "P-06",
            "cat": "permission",
            "area": "Ethereum L1 Settlement (`proof-fold` / `rewriter-opt`)",
            "title": "PERMISSION P-06: Cancun EVM Outer Bridge — `251`-Bit Prime Commitment-Free `VOp` GKR Sidecar vs. `2.80M`-Gas `WhirKeccak` (`zk=true`)",
            "detail": "Source review caught that under `t*eps + 4t^2/2^d` at `t = 2^64`, a 136-bit prime gives ~70b security (needing a ~251-bit prime `p_251`, same 8-gas `MULMOD`, 32 B scalars, ~41 queries, plus explicit `xor` layers below Karatsuba `AND`s). Meanwhile our measured `WhirKeccakVerifier.bin` (`zk=true`, `n16_johnson106_zk`) already runs at `2.80M` L1 gas (`$0.51`). OPTIONS: (A, Recommended) Run the 1-equation `VOp` byte/gas costing at `p_251` first — adopt `VOp` GKR sidecar only if it beats `2.0M` gas at full `t = 2^64` accounting, else ship `WhirKeccak` `zk=true` today + native `GF(2^192)` `MULFIELD` readiness; (B) Prioritize `WhirKeccak` exclusively on Cancun.",
            "refs": ["proof-machine/03-multi-algebra-backends.md", "proof-machine/04-receivers-recursion-and-chains.md"]
        },
        {
            "id": "P-07",
            "cat": "permission",
            "area": "Self-Upgrading Contracts (`machines-link` / `aurora-core`)",
            "title": "PERMISSION P-07: In-Circuit Proof Kernel Sequence — Upgrade `PanZk/ZkLean` (`LeanExport` + `Nat`/`UInt64` Literals) First vs. Direct `12`-Region `ZkAurora`",
            "detail": "`PanZk/ZkLean`'s 24-region `SemVmBook` already supports `admitStdAxiom` (`propext`, `Classical.choice`, `Quot.sound`); only `LeanExport.lean:139` refused them, and adding `Nat`/`UInt64` literal regions avoids unary `Nat` overhead while exporting all existing Lean 4 theorems immediately. OPTIONS: (A, Recommended) Register upgraded `ZkLean` (`LeanExport` fix + literal regions) as Judge #1 so existing Lean 4 theorems export now, and compile the 12-region `ZkAurora` derivation checker once `Aurora.Deriv` stabilizes; (B) Build `ZkAurora` directly and skip `ZkLean` exporter fixes.",
            "refs": ["semantic-os/01-panzk-semvm-and-zklean.md", "archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md"]
        },
        {
            "id": "P-08",
            "cat": "permission",
            "area": "Native Acceleration (`machines-link`)",
            "title": "PERMISSION P-08: Verified Slice Kernels — `trjitt` Direct x86-64/Arm64 Codegen + `SydTv` ASM SIMD vs. Post-`rustc -O3` Binary TV",
            "detail": "`SydTv` currently certifies 5 hand-written `global_asm!` SIMD loops (20-204 B); `rustc -O3` adds unrolling, vectorization epilogues, and panic/frame paths. OPTIONS: (A, Recommended Three-Way Split in `[[tau]]`) Emit scalar/SWAR slice helpers directly from Lean via `trjitt`/`lean-svm-jit`, certify hand-written `GFNI`/`VPCLMUL`/`PMULL` SIMD hot loops via `SydTv`/`AuroraIslaris`, AND run a 1-day `portable.rs` `rustc -O3` pilot to measure compiler-TV cost before committing to full post-`rustc` validation; (B) Commit to full post-`rustc` binary TV for all `dwwn-accel` functions.",
            "refs": ["machines-and-silicon/01-isa-lifting-and-binary-tv.md"]
        },
        {
            "id": "P-09",
            "cat": "permission",
            "area": "Lattice & Ring Parameters (`proof-fold`)",
            "title": "PERMISSION P-09: Prime & Cyclotomic Consolidation (`p_61 = 2^61 - 2^54 + 1` Everywhere + Module Rank `kappa >= 2` Over Smooth Conductors)",
            "detail": "Anti-collage audit caught `Phi71LnpLiteZk` using Mersenne `M_61 = 2^61 - 1` while `OuterLabSound`/`DRGWIBE1` used 2-adic Solinas `p_61 = 2^61 - 2^54 + 1`, plus Kim's Dec 2026 quantum RLWE filtration attack (`ePrint 2026/3208`) hitting rank-1 degree-inflated smooth conductors (`phi(71)=70`, `phi(127)=126`). OPTIONS: (A, Recommended) Standardize 61-bit prime arithmetic on `p_61 = 2^61 - 2^54 + 1` (2-add Solinas + 2^54 2-adic NTT!) and mandate module rank `kappa >= 2` over bounded-degree cyclotomics / Galois rings; (B) Retain dual `M_61` and `p_61` backends.",
            "refs": ["proof-machine/03-multi-algebra-backends.md", "archaeology/10-anti-collage-and-generalization-audit.md"]
        },
        {
            "id": "P-10",
            "cat": "permission",
            "area": "First Vertical Convergence",
            "title": "PERMISSION P-10: Which Flagship Workload Pulls the First End-to-End 4-General Integration Once Step 1-2 Metatheory Locks?",
            "detail": "All 4 Generals are currently nailing the metatheory & formal machinery first. When you steer them into the first full vertical pull, pick the lead target: (A) Solana-Settled Cancun zkEVM L2 interoperable with `DreggFi` (`Jaune` block lift + `DagPcd` + `rewriter-opt`-generated `< 250k`-CU `SBPFv3` rollup verifier); (B) Forward-In-L2 `< 1.5x` `Qwen4-35B-A3B` `MXFP4` MoE sublayer proof-folding + `SBPFv3`/WASM receipt; (C) `aul4` RV64-HYP trap-entry + hoisted `Sv39 x Sv39x4` binary proof over `Sail`; (D) Hiding RISC-V secret-seed generative-art proof.",
            "refs": ["protocols-and-roadmap/03-bootstrap-and-oracle-answers.md", "archaeology/15-formal-hw-codesign-and-sub15x-moe-zkml.md"]
        },
        {
            "id": "P-11",
            "cat": "permission",
            "area": "Public GitHub & MIT CSAIL Outreach",
            "title": "PERMISSION P-11: Create & Push `github.com/emberian/dwwn` (`GNU AGPL-3.0`) + Outreach Angle for Alex L. Zhang (`@AlexZhangJuice`, MIT CSAIL)",
            "detail": "`dwwn` has `0` hygiene leaks across all tracked files and commit messages, builds in `< 9 s` on stock Lean `4.37.1`, and sits 10 minutes from MIT CSAIL. Two killer ICML / NeurIPS 2027 co-design angles match `@AlexZhangJuice`'s exact portfolio (`MXFP4 MoE / MLA` GPU speedruns, `KernelBench`, `Recursive Language Models`, `Harness as a Language`): (Angle 1) Verified LLM GPU Kernel Synthesis + `Accelerator-Layout-IS-Proof-Layout` (`det_F2 = 1` zero-bank-conflict swizzles + `< 1.3x` in-L2 forward-folded verifiable `MXFP4` MoE); (Angle 2) Co-designing Recursive Language Model (`RLM`) runtimes with `Soonvar<T>` monotone futures, radix-shared `Umem` KV/context trees, and deterministic context folding (`cv distill --bricks`).",
            "refs": ["README.md", "archaeology/15-formal-hw-codesign-and-sub15x-moe-zkml.md"]
        },
        {
            "id": "A-01",
            "cat": "catch",
            "area": "Audit Catch (Fixed / Guarded)",
            "title": "CATCH A-01: Probability-1 Forgery Bug in Legacy `TuAndSos.checkSosAtPoint` (`denom = p61`)",
            "detail": "Legacy `Dsig/Logic/TuAndSos.lean:580-583` checked `0 < cert.denom` in `Int` and `denom * target(r) = sum` mod `p61` without checking `cert.denom % p61 != 0` — allowing `denom := p61, terms := []` to prove `0 = 0` for `target = -1` with probability 1! `Aurora`'s `R_farkas` / `R_sos` `JudgeSpec` enforces `0 < denom && denom % p != 0` + `planted_bad` anti-vacuity refusal.",
            "refs": ["proof-machine/03-multi-algebra-backends.md", "archaeology/10-anti-collage-and-generalization-audit.md"]
        },
        {
            "id": "A-02",
            "cat": "catch",
            "area": "Audit Catch (Fixed in `PresSquares.lean`)",
            "title": "CATCH A-02: 2LTT `quote`/`splice` Is a Term Bijection (Not Unit/Counit!), `SuperOpt4` `Prop`-Truncation & Guiraud Current Shift",
            "detail": "Reconciled in `archaeology/16` & `PresSquares.lean`: (1) non-existence of `Ty_{M0} -> Ty_L` is what guarantees meta closures/monads vanish; (2) 4-cells without computational witness data truncate to `Prop` (`Blueprint.lean`); (3) virtualizing a product gate changes forward degree `1 -> d1+d2`, shifting sumcheck RBR error `Delta_eps != 0` and requiring cone cost propagation rather than local `O(1)` Guiraud comparison.",
            "refs": ["Aurora/Proof/PresSquares.lean", "archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md"]
        }
    ],
    "equivalences": [
        {
            "id": "EQ-01",
            "owner": "Gen 1 (`aurora-core`)",
            "state": "Cartographed -> Step 1",
            "name": "Free gs-Monoidal Telescope Commutation across All 4 Readings",
            "statement": "indep(let b1, let b2) -> fold_R (let b1; let b2; k) == fold_R (let b2; let b1; k)  for R in {Eval, Witness, AffLower, CostVector}",
            "why": "Corradini-Gadducci (1999): ensures DAG sharing is first-class (unsharing is NOT an identity, so `CostVector` is well-defined) while topological schedules of independent bindings yield identical meanings, witnesses, circuits, and costs."
        },
        {
            "id": "EQ-02",
            "owner": "Gen 1 (`aurora-core`)",
            "state": "Cartographed -> Step 2",
            "name": "Closed-Boundary `Aurora.Meta` Staging Soundness (Retiring Per-Receiver `receive_hom`)",
            "statement": "forall (t : MTerm [] (Code A)),  evalRegion (stageWithLetInsertion t) == evalMeta t  /\\  spatialSupport(Code A) = emp_*",
            "why": "Proved ONCE by logical relation over the meta language instead of writing 300-line manual `[RecvOps]` homomorphism proofs per verifier module."
        },
        {
            "id": "EQ-03",
            "owner": "Landed (`Aurora.Proof.PresSquares`)",
            "state": "PROVED (`#verify_constructive`)",
            "name": "Recorded-Read Controlled-Unfolding Invariance & Arena Handle Identity",
            "statement": "(forall id in recordedReads E1 U fuel t, E2 id = E1 id) -> evalControlled E2 U fuel t = evalControlled E1 U fuel t  /\\  (h1 = h2 <-> A.nodeAt h1 = A.nodeAt h2)",
            "why": "Guarantees lock-free incremental caching (`trace_sound_exact`): editing sealed bodies or unqueried globals invalidates zero cached proofs, while 1-cycle handle comparison in `CamArena` decides structural equality without 36-bit hash collision risks."
        },
        {
            "id": "EQ-04",
            "owner": "Landed (`MBP.lean` & `PresSquares.lean`)",
            "state": "PROVED (`#verify_constructive`)",
            "name": "Scheduled & Ordered-Unary Read-Once Matrix Branching Program MLE Contraction",
            "statement": "z.length = Ls.length -> evalUnaryMleFast C v Ls u z = mleUnary C z (runUnaryBool C v Ls u)  (over any CommRingModel R)",
            "why": "Collapses exponential `2^k` hypercube summation to `O(k * w^2)` (`~3w` on sparse 0/1 transitions) matrix-vector products for prefixes (`w=2`), jagged intervals (`w=2..3`), `2^s` shifts (`w=1`), XOR-butterflies (`w=1`), and reversed-order bit-reversal (`w=2`)."
        },
        {
            "id": "EQ-05",
            "owner": "Gen 2 (`rewriter-opt`)",
            "state": "Cartographed -> Step 1",
            "name": "Three-Part Accelerator-Layout-IS-Proof-Layout Correspondence (`TensorLayout -> MBP`)",
            "statement": "mle(T_phys)(r) = mle(T_log)(P_pi^T r^(c))  /\\  (ZeroBankConflict <-> ker(P_bank M^-1 A_thr) <= ker(P_seg M^-1 A_thr))  /\\  LCH(M_swiz D) = M_swiz'(LCH(D))",
            "why": "Proves physical GPU TensorCore / `PAST` XOR-swizzled SRAM tiles need ZERO unswizzle or transpose before multilinear sumcheck or `Codeword-IS-Storage` LCH opening."
        },
        {
            "id": "EQ-06",
            "owner": "Gen 2 (`rewriter-opt`)",
            "state": "Cartographed -> Step 1",
            "name": "3-Reading Verified Rewrite Certificate & `symRun_subst` Loop-to-`theta` Folding",
            "statement": "checkRewriteCert src tgt cert = true -> RegionEquiv src tgt (with pushWit/pullWit)  /\\  symRun (G.subst sigma) = (symRun G).map (.subst sigma)",
            "why": "Keeps untrusted `SlottedEgglog`, MCTS, and Kruskal homeomorphic-embedding whistles 100% outside the TCB while replaying loop folding, `eq(p,rho)` hoisting, and `sol_keccak256` span coalescing in `< 2 ms`."
        },
        {
            "id": "EQ-07",
            "owner": "Proved in `ArkLib-pr` -> Gen 3 Port",
            "state": "PROVED IN ANCESTOR -> Porting",
            "name": "Mode-Indexed Choreographic Endpoint Projection & Definitional Plain Erasure",
            "statement": "Choreo.reduction_run_eq_jointRun  /\\  (Choreo.oracleVerifier s).toPlain = Choreo.verifier (Choreo.erase s)",
            "why": "Eliminates separate prover, verifier, and oracle-reduction specs: lexical challenge scoping enforces prefix causality by typing, and `C.toPublic` emits the single receiver term."
        },
        {
            "id": "EQ-08",
            "owner": "Landed (`Aurora.Proof.PresSquares`)",
            "state": "PROVED (`#verify_constructive`)",
            "name": "Prefix-Causal `RbrGhost` Fibration Re-Indexing Square & Witness Extraction Composition",
            "statement": "RbrGhost.reindex_sound : RbrGhost P Q r -> VerticalArrow P' P -> ... -> RbrGhost P' Q' (r.reindex f g)  (with grade preserved by rfl & pullWit_comp)",
            "why": "Transfers round-by-round soundness and backward witness extractors across vertical statement lowerings with zero grade loss, ending at horizontally trivial `I_top` (`no_vertical_weak_terminal`)."
        },
        {
            "id": "EQ-09",
            "owner": "Gen 3 (`proof-fold`)",
            "state": "Skeleton Proved -> Concrete Layout Next",
            "name": "Compositional `Hvzk` Simulation Defect Additivity & `AuroraProb -> RefinementContract` UC Weld",
            "statement": "Hvzk rho1 pubA pubB d1 -> Hvzk rho2 pubB pubC d2 -> PadsDisjoint rho1 rho2 -> Hvzk (rho1.comp rho2) pubA pubC (d1 + d2)",
            "why": "Composes zero-knowledge simulation defects across hidden intermediate claims via explicit public projections `pubB` and linear pad non-reuse, instantiating `Bushel.RefinementContract` carriers from lazy-coin `ProbPkg` bounds."
        },
        {
            "id": "EQ-10",
            "owner": "Gen 3 (`proof-fold`)",
            "state": "Open Formal Bridge (3 Theorems)",
            "name": "The Three `OpeningFs` Word-Duplex QROM Fiat-Shamir Bridges",
            "statement": "(1) StateRestoration -> OracleSqueezedFS  /\\  (2) WordDuplex64 <-> IdealSponge Indiff  /\\  (3) PreChallengeMerkleExtract under OracleSqueezedCoins",
            "why": "Closes the exact remaining gap between `Qsag/Oracle` (abstract uniform coins & plain sponge) and `Dsig/Spine/OpeningFs.RbrFiatShamir` over the shipped word-duplex transcript."
        },
        {
            "id": "EQ-11",
            "owner": "Gen 3 (`proof-fold`)",
            "state": "Cartographed -> Step 2",
            "name": "Ground-Zero `Aurora.Fold` Split-Accumulation & Unified `<P | B | Q>` Cut Lowering",
            "statement": "FoldStep (Stmt_i, Acc_i) -> (Stmt_{i+1}, Acc_{i+1})  /\\  LowerCut_{Local | Blinded2P | OfflineDA} <P | B | Q>  ==>  exists y, RelA x y /\\ RelB y z (or collision)",
            "why": "Proves local `OpenPiop` fusion, 2-party `BlindedPortZk`, and offline-Alice DA `CoReceipt`s discharge the exact same relational cut, while accumulating `[CWYZ26]` evaluation + hiding-bank claims without per-step PCS openings."
        },
        {
            "id": "EQ-12",
            "owner": "Gen 4 (`machines-link`)",
            "state": "49 RV64 Forms + `Aul4` TLB Proved -> Extending",
            "name": "Generic 2-Stage `Machine`/`Table` Lifting (`residualize_sound`) & Hoisted 2-Stage TLB Equivalence",
            "statement": "Table.sound (enc <$> M.step s = (sem op).run (enc s))  ==>  residualize_sound  /\\  (stores(R) _|_ pteFootprint -> execHoistedTlb = execFullTwoStageWalk)",
            "why": "Shares ONE symbolic driver, WP logic (`AuroraIslaris`), `SydTv` equivalence checker, and `StepObs` CT checker across `Sail` RV64+H, `Svm` sBPF, and `Jaune` Cancun EVM."
        },
        {
            "id": "EQ-13",
            "owner": "Gen 4 (`machines-link`) & Gen 2 (`rewriter-opt`)",
            "state": "Cartographed -> Step 2",
            "name": "Semantic Target-Code Linking (`compile e in [[Gamma |- tau]]`) & `KnoxIPR` Polytime Pin Refinement",
            "statement": "(Gamma |- e : tau  ==>  compile_target e in [[Gamma |- tau]]_Table)  /\\  Switch(Driver, M_RTL) <=_BiCTree Switch(id, [[E_poly]] (+) S_spec)",
            "why": "Links compiled `Aurora.Region` verifiers/kernels, hand-written `traps_rv64.S`, `dwwn-accel` SIMD loops, and `TCU`/`PAST` RTL modules compositionally without whole-program re-verification or unproved assembly/pin gaps."
        },
        {
            "id": "EQ-14",
            "owner": "Gen 4 (`machines-link`)",
            "state": "Cartographed -> Step 3",
            "name": "Non-Vacuous Two-Way + Positive-Liveness `MetaBushel` Ratchet & Linear `SoonSlot` Frame Migration",
            "statement": "Refines new floor  /\\  PreservesDefined old new  /\\  FloorLive new  /\\  Cost(Hvk(new)) + Delta <= Cost(Hvk(old))  /\\  (Gamma_y^old (x) P_held -o Gamma_y'^new (x) P_held')",
            "why": "Closes `TabFloorInstance`'s constant-0 vacuity and simulation's safety-only limitation: permissionless upgrades strictly reduce circuit-derived `CostVector`, preserve all defined old behaviors, guarantee existential progress, and never strand parked continuations."
        }
    ],
    "costs": [
        {
            "layer": "Host Lean & LCNF (`lean-audit-kit`)",
            "metric": "Polynomial Call-Path Degree (`--only algo`), LCNF RC/Alloc (`--only ir --compiled`, `#audit_fbip`), & Kernel Heartbeats (`--only proofs --kernel`)",
            "formula": "deg(call_DAG) in O(N^1) on hot paths; 0 `ir.sharing` / `ir.deforest` inside tight loops; deterministic kernel replay heartbeats per theorem head",
            "anchor": "Replaces noisy wall-clock timing loops on shared build boxes (`aurora-audit` baseline on isolated Zen 5 core: exact `5,986,712 instructions:u`)."
        },
        {
            "layer": "Index & Layout Algebra (`MBP` / `TensorLayout`)",
            "metric": "Carlyle-Paz / Fliess Hankel Matrix Rank `w` & `F_2` Bank-Conflict Determinant",
            "formula": "MLE cost = sum_{t=0}^{k-1} nnz(L_t) <= 3*k*w muls (sparse 0/1) or k*w^2 (dense); 0 SRAM bank conflicts iff det_F2(P_bank M_swiz^-1 A_thr) = 1",
            "anchor": "Verified in `Ranks.lean` & `MBP.lean`: `2^s` shift `w=1` (non-lockstep) vs `2^s` (lockstep bug!); XOR-swizzle `w=1` (paired) / `2^{b_swiz} <= 8` (flat); jagged segment `w=2..3` (1 term vs `popcount(live)`); 6b in-word shift `w=2..4`."
        },
        {
            "layer": "3-Cell Rewrites (`Aurora.Rewrite`)",
            "metric": "Cone-Propagated `CostVector` + Soundness Shift `Delta_eps` + Spectral Mean-Width Floor",
            "formula": "CostVector = (committedBits, sumcheckMuls, hashPerms, sbpfCu, evmGas, sramBytes); spectral floor >= (1/2) sum_{(u,v,w)} (d_uv + d_vw + d_wu)",
            "anchor": "Virtualizing `u * v` (`let_cell -> let_virt`) saves 1 committed cell, adds `+Delta_d / |F|` RBR error (`Delta_eps != 0`), and propagates degree current along its consumer cone; spectral triangle-perimeter bounds `Tag(h,h)` / `PointerLink` routing where 1D advice entropy is 0."
        },
        {
            "layer": "Capability State (`BunchedUmem`)",
            "metric": "Intra-Node Merkle Permutations & Sibling Opening Bytes (`TurboSHAKE` `136 B` rate)",
            "formula": "4-level binary spine inside 16-ary CapNode: 4 perms & 4 * 48 B = 192 B/hop (960 B @ 2^20 keys) vs flat 16-ary: 6 perms & 15 * 48 B = 720 B/hop (3,600 B @ 2^20 keys)",
            "anchor": "`3.75x` proof-byte reduction while keeping 16-ary nibble indexing & `O(|S|)` deterministic `splitView_of_support` in RAM."
        },
        {
            "layer": "Recursion & Folding (`Aurora.Fold`)",
            "metric": "In-Step Receiver Words & Hiding-Bank `WordClaim` Overhead (`fp-pcs.md` Ground Truth)",
            "formula": "Full-open step = 33.17M words (17.33M mask-bank + 7.32M duplex + 8.52M rest); Split-Accum + transparent-internal / Hilbert-90 1-square bank fold -> < 2,000 Ext muls/step",
            "anchor": "Eliminates the 74% (`24.65M`-word) hiding-bank & duplex dominance across internal `DagPcd` and `CycleSound` tree edges."
        },
        {
            "layer": "Solana `SBPFv3` & Cancun / EIP-8288 EVM Receivers",
            "metric": "Deterministic sBPF Compute Units (`ar-lean-svm`) & EVM Calldata + Opcode Gas (`Jaune`)",
            "formula": "sBPF: ~85 CU per coalesced `sol_keccak256` span + hoisted `eq(p,rho)` & generic `UInt64` MBP (< 250k CU target); EVM Cancun: 16/40 gas/B (EIP-7623) + 30+6w `KECCAK256` + 8-gas `MULMOD` (`WhirKeccak zk=true` measured 2.80M gas = $0.51; future `MULFIELD` ~32k-63k gas)",
            "anchor": "Static arena sizing via `MergedFrame.sharp`: `maxSiblings(h, q, k) = 2^k - q + (h - k)*q` (`0` dynamic allocator bumps)."
        },
        {
            "layer": "`Qwen4-35B-A3B` Sparse MoE `zkML` (RTX PRO 6000 / `PAST`)",
            "metric": "HBM Weight Reads, L2 Slab Residency, & INT64 Horner Ops / Weight",
            "formula": "35.15B total (18.88 GB MXFP4), 3.44B active/tok (2.03 GB @ B=1, AI=3.39 FLOP/B = 0.40% TC util; 16.36 GB @ B=64, 223.4/257 experts, 3.21% TC util); 32-expert double-buffered slab = 35.6 MB << 50-128 MB L2 -> 1.00x HBM weight read + 4.97 u64 ops/weight (7-bucket 0-mul Horner)",
            "anchor": "Regime I (B=1 stream): Gear 1 `1.04x`, Gear 2 `1.20x`, Gear 3 `1.27x`. Regime II (B=64 saturated 7,009 tok/s): Gear 1 `1.05x`, Gear 2 `1.28x`, Gear 3 `1.36x` (and `< 1.12x` on `PAST` ASIC tap) — vs `>= 2.05x-2.14x` naive 2-pass backward GKR and `41x-708x` `Sable`/`zk-Sable`."
        }
    ],
    "interactions": [
        {
            "system": "Interoperable Cancun zkEVM L2 Settled on Solana + `DreggFi` (`fi-demo`)",
            "donors": "`Dreggference/Evm` (87,390/87,403 mainnet witnesses), `DreggFiVault`/`DreggFiYieldAdapter` (Aave V3 shares), `ar-lean-svm`, `trjitt`, `fi-demo` (WebAuthn PRF + Pool5 + Sepolia UI)",
            "how": "Lifts Cancun EVM blocks through Gen 4's `Jaune` `Machine`/`Table` over `BunchedUmem`, folds tx trees via Gen 3's `Aurora.Fold` + `GigacircuitSparseRam` trie cancellation, and compiles the folded receiver via Gen 2's Optimizing Verifying Rewriter directly into a `< 250k`-CU Solana `SBPFv3` rollup & `Pool5`/`CoReceipt` bridge program (zero handwritten Rust!)."
        },
        {
            "system": "MIT CSAIL Collaboration (`@AlexZhangJuice`) — ICML / NeurIPS 2027 Model-System Co-Design",
            "donors": "`Aurora/Proof/MBP.lean`, `archaeology/15` (`TensorLayout = MBP` + Forward In-SRAM `FoldAcc`), `SlottedEgglog x Teal`, `Soonvar<T>` + `cv distill --bricks`",
            "how": "Two direct bridges to Alex L. Zhang's research (`KernelBench`, `$200K+` AMD `MXFP4 MoE / MLA` kernel speedruns, `Recursive Language Models` NeurIPS '26, `Harness as a Language` ICLR '27): (1) Verified LLM GPU Kernel Synthesis (`< 2 ms` `det_F2 = 1` bank-conflict + functional/quantized equivalence certificates closing `KernelBench`'s silent-bug gap) + `< 1.3x` in-L2 verifiable `MXFP4` MoE co-design; (2) Capability-metered `RLM` runtime co-design with radix-shared `Umem` context trees, `Soonvar` monotone futures, and prompt-cache-preserving dyadic context bricks."
        },
        {
            "system": "Dynamic Mainnet Solana Light Clients (`Svm` + `AccountsLT` + `Alpenglow` / `Quantumglow`)",
            "donors": "`PanZk/Solana/{LatticeSlab,BankOpen}`, `Solana/{Votor,AlpenglowBlock,QAx}`, `SolanaLift`, `ar-lean-svm`",
            "how": "Shares 88% (`11.4k / 14.4k` LoC) of the exact same `Aurora` spine as MoE `zkML`: `BankOpen` dirty-chunk BLAKE3 grafting (`6.26x` fewer compressions) + SWAR `1024 x u16` `AccountsLT` lattice deltas + `Hotwire` block-pointer CPI dispatch + `Votor` 80%-fast / 60%+60%-slow stake-quorum certificates, compiling to `< 10 ms` browser WASM and Ethereum L1 (`Jaune`) light clients."
        },
        {
            "system": "`aul4` Cross-Architecture Microkernel & Hypervisor (`emberian/seL4` `riscv-hyp`)",
            "donors": "`Aul4/KernelSpec.lean`, `emberian/seL4` (`2a6b1cc8a` 0-diff H), `emberian/sail-riscv-lean`, `AuroraLithium`",
            "how": "Eliminates `l4v`'s per-feature session forks (`ARM_HYP` deprecation problem) via `Orn_0` 0-word disabled-feature erasure, `(Phi ; Delta)` framing across optional `VCPU`/`FPU` banks, one parametric 1-/2-stage `RadixWalkSpec` (`hoisted_twostage_tlb_sound`), and binary-level `traps_rv64.S in [[TrapInterface]]` verification above `Sail`."
        },
        {
            "system": "Confidential & Verifiable AI Fleet (`dreggference`, `hfhss`, `dragons-breath`, `panzk`, `keygate`)",
            "donors": "Live Solana Devnet `DRGCHN01` (`28k CU`) & `qsag` (`84.9k CU`), `StreamReinsPIRe` + `C127` RNS, `DRGBRTH1` `M31` droplets, WebAuthn PRF passkeys, `pqtlsn`",
            "how": "Unifies 3-gear `MXFP4` inference (`1.04x` PIR probe / `1.20x-1.28x` auditor `FoldAcc` / `1.27x-1.36x` weightless `RegEnc`), `vCKKS`-checked rank-scaled (`kappa >= 2`) 30-bit RNS LoRA adapters, `(t, N)` VeriFSS DORAM key-shredding, and `CommonsMind` DA-coupled operatorless agents inside one off-chain `PayWord`/`CoReceipt` fabric."
        },
        {
            "system": "Sovereign Silicon & `(t, N)` Rack Blades (`PAST` + `TCU` + `Caliptra 2.0 / Darjeeling`)",
            "donors": "`machines-and-silicon/02,03,05`, `qsag-chip` `SiliconEquiv`, `spice-smt-bench`, `dragons-net` `Io.Lifecycle`",
            "how": "Lowers spatio-temporally graded `L` (`q @[e_s, S_e) on ck`, checked by `CertCut(R_farkas)`) to `MLIR CIRCT` + Yosys/Bitwuzla LEC + `fabulous-readback@1` cones, driving tag-free HBM `DataLeaf` bursts, 64-endpoint `TCU` linear DMA leases (`cancel_never_releases`), `SpecCapGate` OoO capability cores, and `II = 1` shared-compressor `PAST` systolic tiles."
        }
    ],
    "generals": [
        {
            "pane": "Pane 1 · Upper-Left",
            "lane": "aurora-core",
            "node": "Local Apple Silicon + `lean-audit-kit`",
            "focus": "Semantics-First `Aurora.Core`, Unified RVSDG `Aurora.Region` IR (Marked `VOp` + Free gs-Monoidal Commutation), Closed-Boundary `Aurora.Meta.stage_sound`, `(Phi ; Delta)` + `DataRefinement` `UInt64` Arenas, `Aurora.Deriv` + Full `JudgeSpec`, and `lean-audit-kit` on `v4.37.1`.",
            "step1": "Lock `Aurora/Region/Syntax.lean` + `Aurora/Core/JudgeSpec.lean` with all 4 panes and run baseline deterministic `lean-audit` (`--only algo`, `--only ir --compiled`, `--only proofs --kernel`)."
        },
        {
            "pane": "Pane 2 · Upper-Right",
            "lane": "rewriter-opt",
            "node": "Dedicated Zen 5 Deterministic Node (`perf stat -e instructions:u`)",
            "focus": "Optimizing Verifying Rewriter (`SlottedEgglog x turchin` `scTotal` + `symRun_subst` loop folding + `Type`-valued `RewriteCert` separating validity, `Delta_eps`, and cone-propagated `CostVector` + spectral floors), `TensorLayout -> MBP` (`det_F2 = 1`) + Jagged Placement + Compiled `UInt64` `MBP` Kernel, and Verified `SBPFv3` / `Jaune` EVM / C99 / WASM Codegen.",
            "step1": "Lock `Aurora/Rewrite/Cert.lean` + `Aurora/Proof/JaggedLayout.lean` + compiled `UInt64` `MBP` evaluator signature against `Aurora.Region`."
        },
        {
            "pane": "Pane 3 · Lower-Left",
            "lane": "proof-fold",
            "node": "24-Thread Linux Build Server (Slot #1)",
            "focus": "Mode-Indexed `Aurora.Choreo` EPP (`C.toPublic -> Aurora.Region`, `pullWit` extractors), Single Multi-Algebra `Backend` Signature (`A_Bin`, `A_Prime`, `A_Cyclo`, `A_GR`), Ground-Zero `Aurora.Fold` Open Accumulator (`[CWYZ26]` `JointOpening`, `DagPcd` + `GigacircuitSparseRam` + `Hotwire`, forward-in-SRAM folding, `<P | B | Q>` cuts, hiding-bank deferral), 3 `OpeningFs` QROM Duplex Welds, `Hvzk` Composition, and `AuroraProb -> RefinementContract` UC Weld.",
            "step1": "Lock `Aurora/Choreo/Core.lean` + `Aurora/Fold/Accumulator.lean` + `Backend` signature and confirm `C.toPublic` output matches `rewriter-opt`."
        },
        {
            "pane": "Pane 4 · Lower-Right",
            "lane": "machines-link",
            "node": "24-Thread Linux Build Server (Slot #2)",
            "focus": "Semantic Target-Code Linking (`compile e in [[Gamma |- tau]]` + `BiCTree` + `KnoxIPR`), Generic 2-Stage `Machine`/`Table` 4-Reading Engine (`residualize_sound`, `AuroraIslaris` WP, `SydTv`, `StepObs` CT) across `Sail` RV64+H (`encdec`+`step`+CSRs/traps/`Sv39xSv39x4`), `Svm` sBPF, and `Jaune` Cancun EVM, plus Non-Vacuous Two-Way + `FloorLive` `MetaBushel` Ratchets.",
            "step1": "Lock `Aurora/Lift/MachineTable.lean` + `Aurora/Link/SemanticType.lean` + `Aurora/Evolution/RatchetGate.lean` over `Aurora.Region`'s parallel-write step datum."
        }
    ]
}


HTML_TEMPLATE = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>dwwn — Deep Architectural Walkthrough, Equivalences, Costs &amp; Decision Ledger</title>
<style>
  :root {
    --bg: #0b0e14; --bg-elev: #121722; --bg-card: #161c28; --bg-subtle: #1c2434; --bg-code: #0e121a;
    --fg: #e8edf6; --fg-soft: #bac4d6; --muted: #808ea8; --line: #273247; --line-strong: #3a4a69;
    --accent: #6aa9ff; --accent-soft: rgba(106,169,255,0.14);
    --teal: #3ad1b6; --teal-soft: rgba(58,209,182,0.14);
    --violet: #b08cff; --violet-soft: rgba(176,140,255,0.14);
    --amber: #f5b74c; --amber-soft: rgba(245,183,76,0.15);
    --rose: #ff7a90; --rose-soft: rgba(255,122,144,0.15);
    --emerald: #4fd685; --emerald-soft: rgba(79,214,133,0.14);
    --sky: #56ccf2; --sky-soft: rgba(86,204,242,0.14);
    --shadow: 0 14px 40px rgba(0,0,0,0.45);
    --font-sans: ui-sans-serif, -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
    --font-mono: ui-monospace, "SF Mono", Menlo, Monaco, Consolas, monospace;
  }
  [data-theme="light"] {
    --bg: #f6f8fb; --bg-elev: #ffffff; --bg-card: #ffffff; --bg-subtle: #eef2f7; --bg-code: #f1f5fa;
    --fg: #131923; --fg-soft: #2d374a; --muted: #5a667c; --line: #d4dce8; --line-strong: #aebcd1;
    --accent: #1c62d4; --accent-soft: rgba(28,98,212,0.10);
    --teal: #0b8c76; --teal-soft: rgba(11,140,118,0.10);
    --violet: #683dd6; --violet-soft: rgba(104,61,214,0.10);
    --amber: #b36806; --amber-soft: rgba(179,104,6,0.12);
    --rose: #c72946; --rose-soft: rgba(199,41,70,0.11);
    --emerald: #168646; --emerald-soft: rgba(22,134,70,0.11);
    --sky: #0c78a1; --sky-soft: rgba(12,120,161,0.10);
    --shadow: 0 12px 32px rgba(18,28,45,0.12);
  }
  * { box-sizing: border-box; }
  html, body { margin: 0; padding: 0; background: var(--bg); color: var(--fg); font-family: var(--font-sans); font-size: 14px; line-height: 1.56; }
  a { color: var(--accent); text-decoration: none; }
  a:hover { text-decoration: underline; }
  code { font-family: var(--font-mono); font-size: 0.87em; background: var(--bg-subtle); padding: 1.5px 5px; border-radius: 4px; border: 1px solid var(--line); overflow-wrap: anywhere; }
  pre { font-family: var(--font-mono); font-size: 12.2px; line-height: 1.48; background: var(--bg-code); border: 1px solid var(--line); border-radius: 8px; padding: 11px 13px; overflow-x: auto; margin: 8px 0 0; color: var(--fg-soft); }

  header.topbar { position: sticky; top: 0; z-index: 50; background: var(--bg-elev); border-bottom: 1px solid var(--line); padding: 9px 18px; display: flex; flex-wrap: wrap; align-items: center; gap: 10px 14px; }
  .brand h1 { margin: 0; font-size: 15.5px; font-weight: 700; display: flex; align-items: center; gap: 8px; }
  .brand .sub { font-size: 11.2px; color: var(--muted); }
  .pill-meta { font-size: 10.5px; font-weight: 600; padding: 2px 7px; border-radius: 999px; background: var(--emerald-soft); color: var(--emerald); border: 1px solid var(--emerald); font-family: var(--font-mono); }

  nav.tabs { display: flex; flex-wrap: wrap; gap: 4px; flex: 1; justify-content: center; }
  nav.tabs button { appearance: none; background: transparent; color: var(--fg-soft); border: 1px solid transparent; padding: 6px 10px; border-radius: 7px; cursor: pointer; font-size: 12.2px; font-weight: 600; display: inline-flex; align-items: center; gap: 5px; white-space: nowrap; }
  nav.tabs button:hover { background: var(--bg-subtle); color: var(--fg); }
  nav.tabs button[aria-selected="true"] { background: var(--accent-soft); color: var(--accent); border-color: var(--accent); }
  .kbd { font-family: var(--font-mono); font-size: 10px; padding: 1px 5px; border-radius: 4px; background: var(--bg-subtle); color: var(--muted); border: 1px solid var(--line); }

  .controls { display: flex; align-items: center; gap: 8px; }
  .search-wrap { position: relative; }
  .search-wrap input { width: 245px; padding: 6px 10px; border-radius: 7px; border: 1px solid var(--line); background: var(--bg); color: var(--fg); font-size: 12.5px; outline: none; }
  .search-wrap input:focus { border-color: var(--accent); }
  .search-dropdown { position: absolute; top: calc(100% + 6px); right: 0; width: 470px; max-width: 92vw; max-height: 460px; overflow-y: auto; background: var(--bg-elev); border: 1px solid var(--line-strong); border-radius: 10px; box-shadow: var(--shadow); display: none; z-index: 70; padding: 6px; }
  .search-dropdown.open { display: block; }
  .search-hit { padding: 7px 10px; border-radius: 6px; cursor: pointer; display: block; border: 1px solid transparent; color: var(--fg); }
  .search-hit:hover { background: var(--bg-subtle); border-color: var(--line); }
  .search-hit .sh-top { display: flex; justify-content: space-between; gap: 8px; font-size: 12.4px; font-weight: 600; }
  .search-hit .sh-sub { font-size: 11px; color: var(--muted); margin-top: 2px; }
  .btn { appearance: none; background: var(--bg-subtle); color: var(--fg); border: 1px solid var(--line); padding: 6px 10px; border-radius: 7px; cursor: pointer; font-size: 12px; font-weight: 600; }
  .btn:hover { border-color: var(--accent); }
  .btn.active { background: var(--accent-soft); color: var(--accent); border-color: var(--accent); }

  .metrics-strip { background: var(--bg-code); border-bottom: 1px solid var(--line); padding: 7px 20px; display: flex; flex-wrap: wrap; gap: 10px 20px; font-size: 11.8px; color: var(--fg-soft); justify-content: center; }
  .metrics-strip b { color: var(--fg); font-family: var(--font-mono); }

  main { max-width: 1360px; margin: 0 auto; padding: 22px 22px 72px; }
  section.tab-panel { display: none; }
  section.tab-panel.active { display: block; }
  h2 { margin: 0 0 6px; font-size: 21px; letter-spacing: -0.015em; }
  h3 { font-size: 15.5px; margin: 24px 0 10px; }
  .lede { color: var(--fg-soft); max-width: 98ch; margin: 0 0 16px; }

  .badge { display: inline-flex; align-items: center; font-family: var(--font-mono); font-size: 10.5px; font-weight: 700; padding: 2px 7px; border-radius: 5px; border: 1px solid transparent; white-space: nowrap; }
  .b-trailblazed { background: var(--emerald-soft); color: var(--emerald); border-color: var(--emerald); }
  .b-cartographed { background: var(--sky-soft); color: var(--sky); border-color: var(--sky); }
  .b-permission { background: var(--amber-soft); color: var(--amber); border-color: var(--amber); }
  .b-catch { background: var(--rose-soft); color: var(--rose); border-color: var(--rose); }
  .b-violet { background: var(--violet-soft); color: var(--violet); border-color: var(--violet); }

  .card { background: var(--bg-card); border: 1px solid var(--line); border-radius: 10px; padding: 14px 16px; margin-bottom: 13px; }
  .card.highlight { outline: 2px solid var(--amber); outline-offset: 1px; }
  .card-hdr { display: flex; justify-content: space-between; align-items: flex-start; gap: 12px; margin-bottom: 7px; flex-wrap: wrap; }
  .card-title { font-weight: 700; font-size: 14.5px; color: var(--fg); }

  .ba-grid { display: grid; grid-template-columns: 1fr 1.25fr; gap: 12px; margin-top: 8px; }
  @media (max-width: 920px) { .ba-grid { grid-template-columns: 1fr; } }
  .ba-box { padding: 10px 12px; border-radius: 8px; border: 1px solid var(--line); font-size: 13px; }
  .ba-old { background: rgba(255,122,144,0.05); border-left: 3px solid var(--rose); color: var(--fg-soft); }
  .ba-new { background: rgba(79,214,133,0.05); border-left: 3px solid var(--emerald); color: var(--fg); }
  .ba-lbl { font-family: var(--font-mono); font-size: 10.5px; font-weight: 700; text-transform: uppercase; letter-spacing: 0.04em; margin-bottom: 4px; display: block; }

  .filter-bar { display: flex; flex-wrap: wrap; gap: 7px; margin-bottom: 15px; align-items: center; }
  .refs-row { display: flex; flex-wrap: wrap; gap: 6px; margin-top: 9px; }
  .ref-chip { font-family: var(--font-mono); font-size: 11px; padding: 2px 7px; border-radius: 5px; background: var(--bg-subtle); border: 1px solid var(--line); color: var(--accent); }

  table.data-tbl { width: 100%; border-collapse: collapse; font-size: 13px; background: var(--bg-card); border: 1px solid var(--line); border-radius: 10px; overflow: hidden; }
  table.data-tbl th, table.data-tbl td { padding: 10px 12px; border-bottom: 1px solid var(--line); text-align: left; vertical-align: top; }
  table.data-tbl th { background: var(--bg-subtle); font-size: 11.5px; text-transform: uppercase; letter-spacing: 0.04em; color: var(--muted); }
  table.data-tbl tr:last-child td { border-bottom: none; }

  .svg-box { background: var(--bg-elev); border: 1px solid var(--line); border-radius: 10px; padding: 14px; margin-bottom: 16px; overflow-x: auto; }
  .gen-grid { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 14px; }
  @media (max-width: 900px) { .gen-grid { grid-template-columns: 1fr; } }
</style>
</head>
<body>
<header class="topbar">
  <div class="brand">
    <h1>Aurora &amp; dwwn Walkthrough <span class="pill-meta" id="hdr-metrics-pill">Lean 4.37.1</span></h1>
    <div class="sub">Reimagined Proof System · Trailblazed vs. Cartographed vs. Needs Permission · Equivalences &amp; Deterministic Costs</div>
  </div>
  <nav class="tabs" id="main-tabs" role="tablist">
    <button type="button" role="tab" data-tab="reimagined" aria-selected="true"><span class="kbd">1</span> Reimagined System</button>
    <button type="button" role="tab" data-tab="ledger" aria-selected="false"><span class="kbd">2</span> Trailblazed &amp; Permissions</button>
    <button type="button" role="tab" data-tab="equivalences" aria-selected="false"><span class="kbd">3</span> Equivalences &amp; Squares</button>
    <button type="button" role="tab" data-tab="costs" aria-selected="false"><span class="kbd">4</span> Deterministic Costs</button>
    <button type="button" role="tab" data-tab="interactions" aria-selected="false"><span class="kbd">5</span> Constellation &amp; Co-Design</button>
    <button type="button" role="tab" data-tab="generals" aria-selected="false"><span class="kbd">6</span> 4 Generals &amp; Release</button>
  </nav>
  <div class="controls">
    <div class="search-wrap">
      <input type="search" id="global-search" placeholder="Search theorems, forks, costs... (/)" autocomplete="off">
      <div class="search-dropdown" id="search-results"></div>
    </div>
    <button type="button" class="btn" id="theme-toggle" title="Toggle light/dark theme">Theme</button>
  </div>
</header>

<div class="metrics-strip" id="metrics-strip"></div>

<main>
  <!-- TAB 1: REIMAGINED PROOF & COMPILER SYSTEM -->
  <section class="tab-panel active" id="panel-reimagined">
    <h2>How the Entire Proof, Supercompilation &amp; Verification Stack Is Reimagined</h2>
    <p class="lede">
      In <code>dregg-winter-workshop</code> (1.7M lines of Lean across 20 Lake projects + 112 Rust crates), every vertical built its own mini-IR, symbolic stepper, layout evaluator, and verifier twin.
      In <code>dwwn</code>, thirty-five bibliography papers and twenty workspaces melt down into <strong>Aurora</strong>: one semantics-first Lean 4.37.1 core where programs, choreographies, hardware tiles, <em>and checked proofs/rewrites</em> inhabit one semantic arena, and every target verifier, cost vector, and map is a verified projection.
    </p>

    <div class="svg-box">
      <svg viewBox="0 0 1180 265" style="display:block; width:100%; height:auto; font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 11.5px;" xmlns="http://www.w3.org/2000/svg">
        <defs>
          <marker id="arr" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
            <path d="M 0 1 L 10 5 L 0 9 z" fill="#6aa9ff"/>
          </marker>
        </defs>
        <rect x="12" y="18" width="255" height="228" rx="9" fill="rgba(106,169,255,0.09)" stroke="#6aa9ff"/>
        <text x="26" y="42" fill="#6aa9ff" font-weight="700">1. SURFACE &amp; INPUT SEMANTICS</text>
        <text x="26" y="66" fill="#bac4d6">• Polarized Adjoint (L ⇄ K) &lt; M₀ &lt; G</text>
        <text x="26" y="88" fill="#bac4d6">• Aurora.Choreo (P→Q idx, lex coins)</text>
        <text x="26" y="110" fill="#bac4d6">• Sail RV64+H · Svm sBPF · Jaune EVM</text>
        <text x="26" y="132" fill="#bac4d6">• Existing 1.7M-LoC Lean + ZkLean</text>
        <text x="26" y="162" fill="#4fd685">stage_sound (1x) + Table.sound</text>
        <text x="26" y="182" fill="#4fd685">checkDeriv d = .ok → Meaning</text>
        <text x="26" y="204" fill="#808ea8">trace_sound_exact recorded reads</text>

        <line x1="267" y1="132" x2="313" y2="132" stroke="#6aa9ff" stroke-width="2" marker-end="url(#arr)"/>

        <rect x="315" y="18" width="285" height="228" rx="9" fill="rgba(58,209,182,0.09)" stroke="#3ad1b6"/>
        <text x="329" y="42" fill="#3ad1b6" font-weight="700">2. FREE gs-MONOIDAL REGION &amp; (Φ;Δ)</text>
        <text x="329" y="66" fill="#bac4d6">• 1 RVSDG Aurora.Region + VOp core</text>
        <text x="329" y="88" fill="#bac4d6">• let_{cell,virt,share} · join · γ · θ</text>
        <text x="329" y="110" fill="#bac4d6">• commit(phase, holder) [&lt;P|B|Q&gt;]</text>
        <text x="329" y="132" fill="#bac4d6">• (Φ ; Δ) SkewRig × EventWin × Clock</text>
        <text x="329" y="154" fill="#bac4d6">• 16-ary BunchedUmem (4L bin Merkle)</text>
        <text x="329" y="182" fill="#4fd685">Ordered Read-Once MBP ≅ TensorLayout</text>
        <text x="329" y="204" fill="#808ea8">det_F2 = 1 zero SRAM bank conflicts</text>

        <line x1="600" y1="132" x2="646" y2="132" stroke="#6aa9ff" stroke-width="2" marker-end="url(#arr)"/>

        <rect x="648" y="18" width="265" height="228" rx="9" fill="rgba(245,183,76,0.09)" stroke="#f5b74c"/>
        <text x="662" y="42" fill="#f5b74c" font-weight="700">3. 3-READING OPTIMIZING REWRITER</text>
        <text x="662" y="66" fill="#bac4d6">• turchin scTotal + symRun_subst</text>
        <text x="662" y="88" fill="#bac4d6">• SlottedEgglog → Type RewriteCert</text>
        <text x="662" y="114" fill="#4fd685">Reading A: RegionEquiv (&lt;2ms replay)</text>
        <text x="662" y="136" fill="#f5b74c">Reading B: Δε RBR degree/error shift</text>
        <text x="662" y="158" fill="#56ccf2">Reading C: Cone CostVector + Spectral</text>
        <text x="662" y="186" fill="#bac4d6">• eq(p,ρ) hoist · tower CSE</text>
        <text x="662" y="206" fill="#bac4d6">• sol_keccak256 / MergedFrame spans</text>

        <line x1="913" y1="132" x2="957" y2="132" stroke="#6aa9ff" stroke-width="2" marker-end="url(#arr)"/>

        <rect x="959" y="18" width="208" height="228" rx="9" fill="rgba(176,140,255,0.09)" stroke="#b08cff"/>
        <text x="972" y="42" fill="#b08cff" font-weight="700">4. FOLD &amp; LINK TARGETS</text>
        <text x="972" y="66" fill="#bac4d6">• Ground-Zero Aurora.Fold</text>
        <text x="972" y="86" fill="#bac4d6">  (Stmt,Acc) → (Stmt',Acc')</text>
        <text x="972" y="110" fill="#4fd685">• compile e ∈ ⟦Γ ⊢ τ⟧:</text>
        <text x="972" y="130" fill="#bac4d6">  - trjitt Solana SBPFv3</text>
        <text x="972" y="150" fill="#bac4d6">  - Jaune Cancun / 8288 EVM</text>
        <text x="972" y="170" fill="#bac4d6">  - Zero-GC C99 &amp; SIMD WASM</text>
        <text x="972" y="190" fill="#bac4d6">  - aul4 RV64-H + traps.S</text>
        <text x="972" y="210" fill="#bac4d6">  - CIRCT PAST/TCU Silicon</text>
      </svg>
    </div>

    <div id="reimagined-list"></div>
  </section>

  <!-- TAB 2: TRAILBLAZED vs CARTOGRAPHED vs NEEDS PERMISSION -->
  <section class="tab-panel" id="panel-ledger">
    <h2>Trailblazed · Cartographed · Drastically In Need of Your Permission</h2>
    <p class="lede">
      Every subsystem and architectural fork separated honestly: <span class="badge b-trailblazed">TRAILBLAZED</span> = compiling Lean 4.37.1 code or verified donor theorems checked at source;
      <span class="badge b-cartographed">CARTOGRAPHED</span> = reconciled mathematical design assigned to Generals 1–4;
      <span class="badge b-permission">NEEDS PERMISSION</span> = real design/parameter trade-offs awaiting your call (zero silent assumptions!);
      <span class="badge b-catch">AUDIT CATCH</span> = bugs or header mirages caught and corrected at primary source.
    </p>
    <div class="filter-bar" id="ledger-filters">
      <button type="button" class="btn active" data-filter="all">All</button>
      <button type="button" class="btn" data-filter="permission">Needs Your Permission (11)</button>
      <button type="button" class="btn" data-filter="trailblazed">Trailblazed in Lean (8)</button>
      <button type="button" class="btn" data-filter="cartographed">Cartographed Next (5)</button>
      <button type="button" class="btn" data-filter="catch">Primary-Source Catches (2)</button>
    </div>
    <div id="ledger-list"></div>

    <h3>Live Lean 4.37.1 Modules Currently Compiled in This Monorepo</h3>
    <div id="live-lean-table"></div>
  </section>

  <!-- TAB 3: EQUIVALENCES & COMMUTING SQUARES -->
  <section class="tab-panel" id="panel-equivalences">
    <h2>The Master Equivalence, Commuting-Square &amp; Soundness Atlas</h2>
    <p class="lede">
      To avoid disconnected proof islands, every vertical lowering, horizontal public-coin reduction, 3-cell rewrite, and target codegen step must close an explicit commuting square with backward witness extraction (<code>pullWit</code>), explicit soundness error accounting (<code>Δε</code>), and compositional zero-knowledge simulation defect (<code>δ₁ + δ₂</code> under <code>PadsDisjoint</code>).
    </p>

    <div class="svg-box">
      <svg viewBox="0 0 1120 230" style="display:block; width:100%; height:auto; font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 11.5px;" xmlns="http://www.w3.org/2000/svg">
        <defs>
          <marker id="arr2" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
            <path d="M 0 1 L 10 5 L 0 9 z" fill="#3ad1b6"/>
          </marker>
          <marker id="arrV" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
            <path d="M 0 1 L 10 5 L 0 9 z" fill="#f5b74c"/>
          </marker>
        </defs>
        <!-- Left Square: Pres Reindexing -->
        <text x="20" y="24" fill="#6aa9ff" font-weight="700">A. Fibration Square (Proved in PresSquares.lean)</text>
        <rect x="30" y="42" width="150" height="44" rx="6" fill="rgba(106,169,255,0.1)" stroke="#6aa9ff"/>
        <text x="52" y="68" fill="#e8edf6">High Spec P'</text>
        <rect x="320" y="42" width="170" height="44" rx="6" fill="rgba(106,169,255,0.1)" stroke="#6aa9ff"/>
        <text x="336" y="68" fill="#e8edf6">Folded Claim Q'</text>

        <rect x="30" y="155" width="150" height="44" rx="6" fill="rgba(58,209,182,0.1)" stroke="#3ad1b6"/>
        <text x="45" y="181" fill="#e8edf6">Region/MBP P</text>
        <rect x="320" y="155" width="170" height="44" rx="6" fill="rgba(58,209,182,0.1)" stroke="#3ad1b6"/>
        <text x="334" y="181" fill="#e8edf6">Target Claim Q / ℐ_⊤</text>

        <line x1="180" y1="64" x2="318" y2="64" stroke="#3ad1b6" stroke-width="2" marker-end="url(#arr2)"/>
        <text x="195" y="55" fill="#3ad1b6">r.reindex f g (same N, badCard!)</text>
        <line x1="180" y1="177" x2="318" y2="177" stroke="#3ad1b6" stroke-width="2" marker-end="url(#arr2)"/>
        <text x="192" y="196" fill="#3ad1b6">Recv r + RbrGhost + pullWit</text>

        <line x1="105" y1="86" x2="105" y2="153" stroke="#f5b74c" stroke-width="2" marker-end="url(#arrV)"/>
        <text x="114" y="124" fill="#f5b74c">mapStmt f / pullWit↑</text>
        <line x1="405" y1="155" x2="405" y2="88" stroke="#f5b74c" stroke-width="2" marker-end="url(#arrV)"/>
        <text x="414" y="124" fill="#f5b74c">mapOut g / outSound</text>

        <!-- Right Square: Choreo -> Rewrite -> Target Linking -->
        <text x="575" y="24" fill="#b08cff" font-weight="700">B. Choreo → Optimizing Rewriter → Verified Target (⟦Γ ⊢ τ⟧)</text>
        <rect x="575" y="42" width="165" height="44" rx="6" fill="rgba(176,140,255,0.1)" stroke="#b08cff"/>
        <text x="588" y="68" fill="#e8edf6">Choreo C.toPublic</text>
        <rect x="895" y="42" width="195" height="44" rx="6" fill="rgba(176,140,255,0.1)" stroke="#b08cff"/>
        <text x="908" y="68" fill="#e8edf6">Region R₀ (Shell + VOp)</text>

        <rect x="575" y="155" width="165" height="44" rx="6" fill="rgba(79,214,133,0.1)" stroke="#4fd685"/>
        <text x="587" y="181" fill="#e8edf6">SBPFv3 / Jaune / C99</text>
        <rect x="895" y="155" width="195" height="44" rx="6" fill="rgba(245,183,76,0.1)" stroke="#f5b74c"/>
        <text x="908" y="181" fill="#e8edf6">Optimized Region R_opt</text>

        <line x1="740" y1="64" x2="893" y2="64" stroke="#3ad1b6" stroke-width="2" marker-end="url(#arr2)"/>
        <text x="756" y="55" fill="#3ad1b6">Meta.stage_sound (1x)</text>
        <line x1="992" y1="86" x2="992" y2="153" stroke="#f5b74c" stroke-width="2" marker-end="url(#arrV)"/>
        <text x="1000" y="124" fill="#f5b74c">RewriteCert (&lt;2ms)</text>
        <line x1="895" y1="177" x2="742" y2="177" stroke="#3ad1b6" stroke-width="2" marker-end="url(#arr2)"/>
        <text x="754" y="196" fill="#4fd685">compile R_opt ∈ ⟦Stmt,Pf ⊢ Bool⟧</text>
      </svg>
    </div>

    <div id="equivalences-list"></div>
  </section>

  <!-- TAB 4: DETERMINISTIC COST & AUDIT LEDGER -->
  <section class="tab-panel" id="panel-costs">
    <h2>Deterministic Cost, Static Audit (<code>lean-audit-kit</code>) &amp; Complexity Ledger</h2>
    <p class="lede">
      Because shared workstations and build servers experience variable background load, <code>dwwn</code> bans noisy empirical wall-clock tuning loops during proof/compiler iteration. Every layer is governed by <strong>deterministic, reproducible algebraic and static metrics</strong>: <code>lean-audit-kit</code> polynomial call-path degrees, LCNF reference/allocation counts, kernel replay heartbeats, Carlyle–Paz Hankel matrix ranks, field multiplication counts, sBPF/EVM static instruction budgets, and isolated-core user-space hardware instruction counters (<code>instructions:u</code>).
    </p>
    <div id="costs-table"></div>
  </section>

  <!-- TAB 5: CONSTELLATION INTERACTIONS & CO-DESIGN -->
  <section class="tab-panel" id="panel-interactions">
    <h2>How Aurora Interacts With Our Wider Constellation &amp; 2027 ML–System Co-Design</h2>
    <p class="lede">
      Once the 4 Generals lock Aurora's metatheory and optimizing rewriter solid, every active thread across our wider workshop — from live Solana Devnet inference channels and <code>DreggFi</code> interchain swaps to <code>aul4</code> hypervisor verification, <code>&lt; 1.5x</code> <code>Qwen4-35B-A3B</code> sparse MoE proofs, <code>PAST</code> systolic silicon, and MIT CSAIL / ICML–NeurIPS 2027 LLM inference co-design — instantiates the exact same 4 organs without new compiler twins.
    </p>
    <div id="interactions-list"></div>
  </section>

  <!-- TAB 6: 4 GENERALS & PUBLIC PUSH READINESS -->
  <section class="tab-panel" id="panel-generals">
    <h2>The Four Foundational Generals &amp; Public GitHub Release Checklist</h2>
    <p class="lede">
      All four Generals work in-place on the single warm Lean 4.37.1 monorepo, human-scheduled step-by-step so cross-cutting representations (<code>Aurora.Region</code>, <code>MBP</code>/<code>TensorLayout</code>, <code>Aurora.Fold</code>, and <code>⟦Γ ⊢ τ⟧</code> semantic linking) lock cleanly before vertical consumer fan-out.
    </p>
    <div class="gen-grid" id="generals-grid"></div>

    <h3>Public <code>emberian/dwwn</code> Release &amp; Collaboration Readiness</h3>
    <div class="card">
      <div class="card-hdr">
        <span class="card-title">Clean GNU AGPL-3.0 Monorepo Gate</span>
        <span class="badge b-trailblazed">READY ON YOUR NOD</span>
      </div>
      <ul style="margin:6px 0 0 18px; color:var(--fg-soft);">
        <li><strong>License &amp; Git History:</strong> Pure <code>GNU AGPL-3.0</code> (<a href="../../LICENSE">LICENSE</a>) across the entire commit graph (zero MIT/Apache history artifacts).</li>
        <li><strong>Zero-Dependency Stock Lean 4.37.1 Build:</strong> Cold build of all 40 jobs (<code>Aurora</code>, <code>Aul4</code>, <code>aurora-audit</code>) finishes in <code>&lt; 9 s</code> with <code>0 sorry</code>, <code>0 Classical.choice</code>, and <code>104</code> <code>#verify_constructive</code> gates.</li>
        <li><strong>Public Hygiene Audit:</strong> Automated regex sweep across 100% of tracked files and commit messages verified <code>0</code> private paths, hostnames, or internal coordination tokens.</li>
        <li><strong>Self-Verifying Documentation:</strong> Both <code>python3 tools/build_atlas.py --check</code> (<a href="../../atlas/index.html">atlas/index.html</a>) and <code>python3 tools/build_walkthrough.py --check</code> (this walkthrough) verify deterministically in CI.</li>
      </ul>
    </div>
  </section>
</main>

<script id="walkthrough-data" type="application/json">__JSON_PAYLOAD__</script>
<script>
(function() {
  const DATA = JSON.parse(document.getElementById("walkthrough-data").textContent);
  const M = DATA.metrics;

  function esc(s) {
    return String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");
  }

  function badgeHtml(cat) {
    if (cat === "trailblazed") return '<span class="badge b-trailblazed">TRAILBLAZED</span>';
    if (cat === "cartographed") return '<span class="badge b-cartographed">CARTOGRAPHED</span>';
    if (cat === "permission") return '<span class="badge b-permission">NEEDS PERMISSION</span>';
    if (cat === "catch") return '<span class="badge b-catch">AUDIT CATCH</span>';
    return '<span class="badge b-violet">' + esc(cat) + '</span>';
  }

  // Metrics header
  document.getElementById("hdr-metrics-pill").textContent =
    M.toolchain.replace("leanprover/lean4:", "") + " · " + M.leanLoc.toLocaleString() + " LoC";
  document.getElementById("metrics-strip").innerHTML = [
    `<span>Lean Modules: <b>${M.leanModuleCount}</b> (<b>${M.leanLoc.toLocaleString()}</b> LoC)</span>`,
    `<span>Mechanized Theorems: <b>${M.theoremCount}</b> · Defs/Types: <b>${M.defCount}</b></span>`,
    `<span><code>#verify_constructive</code> Gates: <b>${M.gateCount}</b> (<code>0 sorry</code>)</span>`,
    `<span>Normative &amp; Archaeology Chapters: <b>${M.mdCount}</b> (<b>${M.mdLoc.toLocaleString()}</b> lines)</span>`,
    `<span>Decision Forks Awaiting Permission: <b>${DATA.ledger.filter(x => x.cat === "permission").length}</b></span>`
  ].join("");

  // Tab 1: Reimagined
  document.getElementById("reimagined-list").innerHTML = DATA.reimagined.map(item => `
    <div class="card" id="item-${esc(item.id)}">
      <div class="card-hdr">
        <span class="card-title">${esc(item.title)}</span>
        ${badgeHtml(item.status)}
      </div>
      <div class="ba-grid">
        <div class="ba-box ba-old"><span class="ba-lbl" style="color:var(--rose)">Before (Workshop Sprawl / Naive Draft)</span>${esc(item.legacy)}</div>
        <div class="ba-box ba-new"><span class="ba-lbl" style="color:var(--emerald)">Reimagined in Aurora (dwwn)</span>${esc(item.aurora)}</div>
      </div>
      <div class="refs-row">${item.files.map(f => `<a class="ref-chip" href="../../${esc(f)}">${esc(f)}</a>`).join("")}</div>
    </div>
  `).join("");

  // Tab 2: Ledger
  let currentFilter = "all";
  function renderLedger() {
    const items = DATA.ledger.filter(x => currentFilter === "all" || x.cat === currentFilter);
    document.getElementById("ledger-list").innerHTML = items.map(item => `
      <div class="card" id="item-${esc(item.id)}">
        <div class="card-hdr">
          <div>
            <span class="badge b-violet" style="margin-right:7px">${esc(item.id)} · ${esc(item.area)}</span>
            <span class="card-title">${esc(item.title)}</span>
          </div>
          ${badgeHtml(item.cat)}
        </div>
        <div style="color:var(--fg-soft); font-size:13.3px;">${esc(item.detail)}</div>
        <div class="refs-row">${item.refs.map(f => `<a class="ref-chip" href="../../${esc(f)}">${esc(f)}</a>`).join("")}</div>
      </div>
    `).join("");
  }
  renderLedger();

  document.getElementById("ledger-filters").addEventListener("click", (e) => {
    const btn = e.target.closest("button[data-filter]");
    if (!btn) return;
    currentFilter = btn.dataset.filter;
    document.querySelectorAll("#ledger-filters button").forEach(b => b.classList.toggle("active", b === btn));
    renderLedger();
  });

  document.getElementById("live-lean-table").innerHTML = `
    <table class="data-tbl">
      <thead><tr><th>Live Lean 4.37.1 Module</th><th>Lines</th><th>Theorems</th><th>Defs / Structs</th><th><code>#verify_constructive</code></th></tr></thead>
      <tbody>
        ${M.leanModules.map(m => `
          <tr>
            <td><a href="../../${esc(m.path)}"><code>${esc(m.path)}</code></a></td>
            <td><code>${m.loc}</code></td>
            <td><code>${m.theorems}</code></td>
            <td><code>${m.defs}</code></td>
            <td><code>${m.gates}</code></td>
          </tr>
        `).join("")}
      </tbody>
    </table>
  `;

  // Tab 3: Equivalences
  document.getElementById("equivalences-list").innerHTML = DATA.equivalences.map(eq => {
    const isProved = eq.state.includes("PROVED");
    return `
      <div class="card" id="item-${esc(eq.id)}">
        <div class="card-hdr">
          <div>
            <span class="badge b-violet" style="margin-right:7px">${esc(eq.id)} · ${esc(eq.owner)}</span>
            <span class="card-title">${esc(eq.name)}</span>
          </div>
          <span class="badge ${isProved ? 'b-trailblazed' : 'b-cartographed'}">${esc(eq.state)}</span>
        </div>
        <pre>${esc(eq.statement)}</pre>
        <div style="color:var(--fg-soft); font-size:13.1px; margin-top:8px;">${esc(eq.why)}</div>
      </div>
    `;
  }).join("");

  // Tab 4: Deterministic Costs
  document.getElementById("costs-table").innerHTML = `
    <table class="data-tbl">
      <thead><tr><th style="width:19%">Stratum</th><th style="width:24%">Deterministic Metric &amp; Gate</th><th style="width:29%">Exact Algebraic / Audit Formula</th><th style="width:28%">Verified Baseline &amp; Consequence</th></tr></thead>
      <tbody>
        ${DATA.costs.map((c, i) => `
          <tr id="item-COST-${i+1}">
            <td><strong>${esc(c.layer)}</strong></td>
            <td>${esc(c.metric)}</td>
            <td><code>${esc(c.formula)}</code></td>
            <td style="color:var(--fg-soft)">${esc(c.anchor)}</td>
          </tr>
        `).join("")}
      </tbody>
    </table>
  `;

  // Tab 5: Constellation Interactions
  document.getElementById("interactions-list").innerHTML = DATA.interactions.map((it, idx) => `
    <div class="card" id="item-INT-${idx+1}">
      <div class="card-hdr">
        <span class="card-title">${esc(it.system)}</span>
        <span class="badge b-violet">Donor Lineage &amp; Target</span>
      </div>
      <div style="font-size:12.3px; color:var(--muted); margin-bottom:6px;"><strong>Draws from:</strong> ${esc(it.donors)}</div>
      <div style="color:var(--fg-soft); font-size:13.3px;">${esc(it.how)}</div>
    </div>
  `).join("");

  // Tab 6: Generals
  document.getElementById("generals-grid").innerHTML = DATA.generals.map((g, idx) => `
    <div class="card" id="item-GEN-${idx+1}">
      <div class="card-hdr">
        <span class="card-title">${esc(g.pane)} — <code>${esc(g.lane)}</code></span>
        <span class="badge b-cartographed">${esc(g.node)}</span>
      </div>
      <div style="color:var(--fg-soft); font-size:13.1px; margin-bottom:8px;">${esc(g.focus)}</div>
      <div style="font-size:12.3px; background:var(--bg-subtle); padding:8px 10px; border-radius:7px; border:1px solid var(--line);">
        <strong>Step-1 Lockstep Deliverable:</strong> ${esc(g.step1)}
      </div>
    </div>
  `).join("");

  // Tab switching
  const tabOrder = ["reimagined", "ledger", "equivalences", "costs", "interactions", "generals"];
  let activeTab = "reimagined";
  function selectTab(tabId) {
    if (!tabOrder.includes(tabId)) return;
    activeTab = tabId;
    document.querySelectorAll("#main-tabs button").forEach(b => {
      b.setAttribute("aria-selected", b.dataset.tab === tabId ? "true" : "false");
    });
    document.querySelectorAll("section.tab-panel").forEach(p => {
      p.classList.toggle("active", p.id === "panel-" + tabId);
    });
  }

  document.getElementById("main-tabs").addEventListener("click", (e) => {
    const btn = e.target.closest("button[data-tab]");
    if (btn) selectTab(btn.dataset.tab);
  });

  // Theme toggle
  const themeBtn = document.getElementById("theme-toggle");
  themeBtn.addEventListener("click", () => {
    const cur = document.documentElement.getAttribute("data-theme");
    document.documentElement.setAttribute("data-theme", cur === "light" ? "dark" : "light");
  });

  // Global search index
  const searchIndex = [];
  DATA.reimagined.forEach(x => searchIndex.push({ tab: "reimagined", id: "item-" + x.id, badge: "Reimagined", title: x.title, text: x.legacy + " " + x.aurora }));
  DATA.ledger.forEach(x => searchIndex.push({ tab: "ledger", id: "item-" + x.id, badge: x.cat.toUpperCase(), title: x.id + " · " + x.title, text: x.detail + " " + x.area, cat: x.cat }));
  DATA.equivalences.forEach(x => searchIndex.push({ tab: "equivalences", id: "item-" + x.id, badge: x.id, title: x.name, text: x.statement + " " + x.why }));
  DATA.costs.forEach((x, i) => searchIndex.push({ tab: "costs", id: "item-COST-" + (i+1), badge: "Cost", title: x.layer, text: x.metric + " " + x.formula + " " + x.anchor }));
  DATA.interactions.forEach((x, i) => searchIndex.push({ tab: "interactions", id: "item-INT-" + (i+1), badge: "System", title: x.system, text: x.donors + " " + x.how }));
  DATA.generals.forEach((x, i) => searchIndex.push({ tab: "generals", id: "item-GEN-" + (i+1), badge: "General", title: x.lane, text: x.focus + " " + x.step1 }));

  const searchInput = document.getElementById("global-search");
  const searchBox = document.getElementById("search-results");

  searchInput.addEventListener("input", () => {
    const q = searchInput.value.trim().toLowerCase();
    if (!q) { searchBox.classList.remove("open"); searchBox.innerHTML = ""; return; }
    const hits = searchIndex.filter(it => (it.title + " " + it.text).toLowerCase().includes(q)).slice(0, 14);
    if (!hits.length) {
      searchBox.innerHTML = '<div class="search-hit"><div class="sh-sub">No matching items.</div></div>';
      searchBox.classList.add("open");
      return;
    }
    searchBox.innerHTML = hits.map((h, idx) => `
      <div class="search-hit" data-idx="${idx}">
        <div class="sh-top"><span>${esc(h.title)}</span><span class="kbd">${esc(h.badge)}</span></div>
        <div class="sh-sub">${esc(h.text.slice(0, 130))}...</div>
      </div>
    `).join("");
    searchBox.classList.add("open");
    searchBox.querySelectorAll(".search-hit").forEach(el => {
      el.addEventListener("click", () => {
        const h = hits[Number(el.dataset.idx)];
        if (h.tab === "ledger" && currentFilter !== "all") {
          currentFilter = "all";
          document.querySelectorAll("#ledger-filters button").forEach(b => b.classList.toggle("active", b.dataset.filter === "all"));
          renderLedger();
        }
        selectTab(h.tab);
        searchBox.classList.remove("open");
        const target = document.getElementById(h.id);
        if (target) {
          document.querySelectorAll(".highlight").forEach(n => n.classList.remove("highlight"));
          target.classList.add("highlight");
          target.scrollIntoView({ behavior: "smooth", block: "center" });
        }
      });
    });
  });

  document.addEventListener("keydown", (e) => {
    if (e.target === searchInput) {
      if (e.key === "Escape") { searchBox.classList.remove("open"); searchInput.blur(); }
      return;
    }
    if (e.key === "/") { e.preventDefault(); searchInput.focus(); return; }
    if (e.key >= "1" && e.key <= "6") { selectTab(tabOrder[Number(e.key) - 1]); return; }
    if (e.key === "ArrowRight") { selectTab(tabOrder[(tabOrder.indexOf(activeTab) + 1) % tabOrder.length]); }
    if (e.key === "ArrowLeft") { selectTab(tabOrder[(tabOrder.indexOf(activeTab) + tabOrder.length - 1) % tabOrder.length]); }
  });
})();
</script>
</body>
</html>
"""


def build_html() -> str:
    payload = dict(WALKTHROUGH_DATA)
    payload["metrics"] = scan_live_repo_metrics()
    encoded = json.dumps(payload, ensure_ascii=False, sort_keys=True).replace("</", "<\\/")
    return HTML_TEMPLATE.replace("__JSON_PAYLOAD__", encoded)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true", help="Verify docs/map/walkthrough.html matches current sources")
    args = ap.parse_args()

    rendered = build_html()
    digest = hashlib.sha256(rendered.encode("utf-8")).hexdigest()[:12]

    if args.check:
        if not OUT_HTML.is_file():
            print(f"build_walkthrough --check: MISSING {OUT_HTML}", file=sys.stderr)
            return 1
        existing = OUT_HTML.read_text(encoding="utf-8")
        if existing != rendered:
            print(f"build_walkthrough --check: DRIFT in {OUT_HTML} (expected sha256:{digest})", file=sys.stderr)
            return 1
        print(f"build_walkthrough --check: OK (sha256:{digest}, {len(rendered):,} bytes)")
        return 0

    OUT_HTML.parent.mkdir(parents=True, exist_ok=True)
    OUT_HTML.write_text(rendered, encoding="utf-8")
    print(f"build_walkthrough: wrote {OUT_HTML} ({len(rendered):,} bytes, sha256:{digest})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
