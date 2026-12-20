module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.ABTAndCAM
public import Aurora.Core.BunchedUmem
public import Aurora.Core.Syntax
public import Aul4.KernelSpec

/-!
# `Aurora.Lift.MachineTable` — One Table, Four Readings & RVSDG Parallel-Write Step Datum

Unifies Stage-1 ISA reflection and Stage-2 symbolic/program-logic/translation-validation readings
across privileged RISC-V (`Sail` RV64+H + `Aul4` `Sv39 × Sv39x4`), `Svm` sBPF, `Jaune` EVM,
`IsaCt` x86-64/Arm64, and `RtlCycle` substrates, welded directly onto `Aurora.Core.Syntax`,
`Aurora.Core.BunchedUmem`, and `Aul4.KernelSpec` (`0` parallel IR twins, `0 Classical.choice`,
linear reverse-accumulator memory-span collection):

1. **RVSDG Parallel-Write + Active-Arm `γ`-Mux Step Datum (`MachineSig`, `StepTerm`, `StepRegion`)**:
   - Evaluates all RHS expressions and store operands against the **pre-step entry snapshot** before
     applying simultaneous parallel multi-writes (`updateRegs_preserves_unwritten`,
     `parallel_commit_reads_entry_snapshot`);
   - Supports `SysDPolarity`-graded `letVal`/`letLoad` bindings, upstream `specCapCheck` capability
     gates (`specCapGate_no_transient_mem_probe`), and active-arm `gammaMux` trees whose dead branches
     emit zero loads, stores, meter charges, or `StepObs` probes (`gammaMux_dead_arm_silent`).

2. **One `Table M Sig`, Four Shared Readings**:
   - **Reading (a) — Stage-2 Residualizer (`residualize_sound` & `aul4_hoisted_tlb_region_weld`)**:
     lifts static code blocks under explicit `CodeImmutableAlong` and welds directly to
     `Aul4.hoisted_twostage_tlb_sound`;
   - **Reading (b) — `AuroraIslaris` Weakest Precondition (`wpStep_sound_on_machine`, `wpStep_bunched_frame`)**:
     frames step specifications over 16-ary `Aurora.Core.Umem.SplitView` contexts `(Φ ; Δ)`;
   - **Reading (c) — `SydTv` Cut-Point Equivalence (`stepTerm_subst_commutes`, `table_sydtv_refines_all_n`)**:
     certifies both `n = 0` entry-wrapper early returns and `n > 0` counted loops + scratch wipes;
   - **Reading (d) — `StepObs` Constant-Time & `SpecCapGate` Noninterference (`table_three_way_ct_noninterference`)**:
     proves secret-independent PC/address traces across `@Hid` witnesses, paired with sharpness
     falsifier `secret_branch_violates_stepObs_ct`, RV64-H 8-write `VS → HS` trap-entry pilot
     `aul4_rv64h_trap_entry_verified`, and direct `Aurora.Core.Syntax.Term` lowering (`rv64hTrapCoreTerm`).
-/

public section

namespace Aurora.Lift

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Umem
open Aurora.Core.Syntax
open Aul4

/-- Structural 64-bit bitwise combiner (`0 Classical.choice`). -/
@[expose] def u64BitwiseAux (op : Bool → Bool → Bool) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b =>
    let bit := if op (decide (a % 2 = 1)) (decide (b % 2 = 1)) then 1 else 0
    bit + 2 * u64BitwiseAux op k (a / 2) (b / 2)

/-- Constructive 64-bit bitwise OR (`0 Classical.choice`). -/
@[expose] def u64Or (a b : UInt64) : UInt64 :=
  UInt64.ofNat (u64BitwiseAux or 64 a.toNat b.toNat)

/-- Constructive 64-bit bitwise XOR (`0 Classical.choice`). -/
@[expose] def u64Xor (a b : UInt64) : UInt64 :=
  UInt64.ofNat (u64BitwiseAux xor 64 a.toNat b.toNat)

/-- Constructive 64-bit logical right shift by 2 bits (`w >> 2`, `0 Classical.choice`). -/
@[expose] def u64Shr2 (w : UInt64) : UInt64 :=
  UInt64.ofNat (w.toNat / 4)

/-- Constructive 64-bit unsigned division (`0 Classical.choice`). -/
@[expose] def u64Div (a b : UInt64) : UInt64 :=
  if b.toNat = 0 then 0 else UInt64.ofNat (a.toNat / b.toNat)

/-- Constructive structural list lookup with fallback (`0 Classical.choice`). -/
@[expose] def listGetD {α : Type} : List α → Nat → α → α
  | [], _, fallback => fallback
  | x :: _, 0, _ => x
  | _ :: xs, idx + 1, fallback => listGetD xs idx fallback

/-- Linear reverse-prepend (`O(|xs|)`), avoiding quadratic `acc ++ xs` loops. -/
@[expose] def prependRev {α : Type} : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => prependRev xs (x :: acc)

/-! ## 1. Microarchitectural Leakage & Capability Observation (`StepObs`) -/

/-- Per-step microarchitectural leakage and capability-gate observation:
records instruction `pc`, `(addr, byteWidth)` memory probes, hardware DOIT/`PSTATE.DIT` safety,
and `SpecCapGate` upstream capability validity. -/
structure StepObs (Addr : Type) where
  pc          : Addr
  memAccesses : List (Addr × Nat)
  isDoitSafe  : Bool
  specCapSafe : Bool
  deriving DecidableEq, Repr

namespace StepObs

/-- Silent constant-time, capability-valid observation at `pc`. -/
@[expose] def silent {Addr : Type} (pc : Addr) : StepObs Addr where
  pc          := pc
  memAccesses := []
  isDoitSafe  := true
  specCapSafe := true

/-- True iff an observation is both DOIT-safe and `SpecCapGate`-valid. -/
@[expose] def isClean {Addr : Type} (o : StepObs Addr) : Bool :=
  o.isDoitSafe && o.specCapSafe

end StepObs

/-- True iff every observation in `tr` satisfies both DOIT constant-time and `SpecCapGate` safety. -/
@[expose] def AllObsClean {Addr : Type} (tr : List (StepObs Addr)) : Bool :=
  tr.all StepObs.isClean

/-! ## 2. Parametric Machine Signature (`MachineSig`) & Simultaneous Parallel Register Updates -/

/-- Fault tags emitted by `StepRegion` evaluation. -/
@[expose] def faultSpecCap    : Nat := 1
@[expose] def faultMemAccess  : Nat := 2
@[expose] def faultOutOfMeter : Nat := 3

/-- First-order machine state and operator signature `Sig`:
abstracts structured world/region memories (`Svm` regions, `Jaune` tries/warmth, `Aul4` physical RAM),
linear or nonlinear per-access metering, and DOIT constant-time operator classifications. -/
structure MachineSig where
  Reg        : Type
  Word       : Type
  Addr       : Type
  Mem        : Type
  Op1        : Type
  Op2        : Type
  PredOp     : Type
  LoadOp     : Type
  StoreOp    : Type
  regEq      : Reg → Reg → Bool
  regEq_iff  : ∀ a b : Reg, regEq a b = true ↔ a = b
  addrEq     : Addr → Addr → Bool
  addrEq_iff : ∀ a b : Addr, addrEq a b = true ↔ a = b
  zeroWord   : Word
  addrOfWord : Word → Addr
  wordOfAddr : Addr → Word
  evalOp1    : Op1 → Word → Word
  evalOp2    : Op2 → Word → Word → Word
  doitOp1    : Op1 → Bool
  doitOp2    : Op2 → Bool
  evalPred   : PredOp → Word → Word → Bool
  doitPred   : PredOp → Bool
  /-- `evalLoad lop mem addr = some (loadedWord, accessedSpans, meterCost)` or `none` on fault. -/
  evalLoad   : LoadOp → Mem → Addr → Option (Word × List (Addr × Nat) × Nat)
  /-- `evalStore sop mem addr val = some (nextMem, writtenSpans, meterCost)` or `none` on fault. -/
  evalStore  : StoreOp → Mem → Addr → Word → Option (Mem × List (Addr × Nat) × Nat)

/-- Projected machine valuation `Sig.Val`: PC, register/CSR bank, structured memory, and remaining meter. -/
structure MachineSig.Val (Sig : MachineSig) where
  pc    : Sig.Addr
  regs  : Sig.Reg → Sig.Word
  mem   : Sig.Mem
  meter : Nat

/-- Apply a batch of pre-evaluated `(reg, word)` pairs simultaneously over `base`
(earlier entries in `writes` win on duplicate destination registers). -/
@[expose] def updateRegs (Sig : MachineSig) (base : Sig.Reg → Sig.Word) :
    List (Sig.Reg × Sig.Word) → (Sig.Reg → Sig.Word)
  | [] => base
  | (r, w) :: rest =>
    fun q => if Sig.regEq q r then w else updateRegs Sig base rest q

theorem updateRegs_preserves_unwritten (Sig : MachineSig) (base : Sig.Reg → Sig.Word) (q : Sig.Reg) :
    (writes : List (Sig.Reg × Sig.Word)) →
    (∀ p, p ∈ writes → q ≠ p.1) →
    updateRegs Sig base writes q = base q
  | [], _ => rfl
  | (r, w) :: rest, hDisj => by
    have hNeHead : q ≠ r := hDisj (r, w) (.head _)
    have hTail := updateRegs_preserves_unwritten Sig base q rest
      (fun p hp => hDisj p (.tail _ hp))
    have hFalse : Sig.regEq q r = false := by
      cases hB : Sig.regEq q r with
      | false => rfl
      | true => exact absurd ((Sig.regEq_iff q r).mp hB) hNeHead
    dsimp only [updateRegs]
    rw [hFalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hTail

theorem updateRegs_head_eq (Sig : MachineSig) (base : Sig.Reg → Sig.Word)
    (r : Sig.Reg) (w : Sig.Word) (rest : List (Sig.Reg × Sig.Word)) :
    updateRegs Sig base ((r, w) :: rest) r = w := by
  have hTrue : Sig.regEq r r = true := (Sig.regEq_iff r r).mpr rfl
  dsimp only [updateRegs]
  rw [hTrue]
  simp only [↓reduceIte]

/-! ## 3. RVSDG Parallel-Write + Active-Arm `γ`-Mux Step Datum (`StepTerm`, `StepPred`, `StepRegion`) -/

/-- Pure entry-snapshot term language over `Sig` (de Bruijn `bvar`s index `SysDPolarity` `let` bindings). -/
inductive StepTerm (Sig : MachineSig) where
  | reg    (r : Sig.Reg)
  | pc
  | const  (w : Sig.Word)
  | bvar   (idx : Nat)
  | un     (op : Sig.Op1) (a : StepTerm Sig)
  | bin    (op : Sig.Op2) (a b : StepTerm Sig)
  | select (op : Sig.PredOp) (c₁ c₂ tThen tElse : StepTerm Sig)

/-- Boolean guard predicates for `specCapCheck` and `gammaMux` conditional trees. -/
inductive StepPred (Sig : MachineSig) where
  | litBool (b : Bool)
  | cmp     (op : Sig.PredOp) (a b : StepTerm Sig)
  | pnot    (p : StepPred Sig)
  | pand    (p q : StepPred Sig)
  | por     (p q : StepPred Sig)

/-- Control or environment continuation committed at the end of a 1-step `StepRegion`. -/
inductive NextCtrl (Sig : MachineSig) (EnvReq : Type) where
  | jump    (target : StepTerm Sig)
  | envCall (req : EnvReq) (retPc : StepTerm Sig)
  | halt    (code : Nat)
  | fault   (code : Nat)

/-- RVSDG-shaped 1-step machine region unifying sequential `SysDPolarity` `let`/load bindings,
combinatorial `SpecCapGate` squashing, active-arm `γ`-mux privilege/CSR trees, and simultaneous
parallel multi-write + multi-store `.commit` leaves. -/
inductive StepRegion (Sig : MachineSig) (EnvReq : Type) where
  | letVal       (pol : SysDPolarity) (rhs : StepTerm Sig) (body : StepRegion Sig EnvReq)
  | letLoad      (pol : SysDPolarity) (lop : Sig.LoadOp) (addr : StepTerm Sig) (body : StepRegion Sig EnvReq)
  | specCapCheck (guard : StepPred Sig) (body : StepRegion Sig EnvReq)
  | gammaMux     (guard : StepPred Sig) (onTrue onFalse : StepRegion Sig EnvReq)
  | commit       (writes : List (Sig.Reg × StepTerm Sig))
                 (stores : List (Sig.StoreOp × StepTerm Sig × StepTerm Sig))
                 (baseCost : Nat)
                 (next : NextCtrl Sig EnvReq)

/-- Evaluate `StepTerm` against entry snapshot `v` and bound-value environment `env`. -/
@[expose] def evalTerm {Sig : MachineSig} (v : Sig.Val) (env : List Sig.Word) : StepTerm Sig → Sig.Word
  | .reg r => v.regs r
  | .pc => Sig.wordOfAddr v.pc
  | .const w => w
  | .bvar idx => listGetD env idx Sig.zeroWord
  | .un op a => Sig.evalOp1 op (evalTerm v env a)
  | .bin op a b => Sig.evalOp2 op (evalTerm v env a) (evalTerm v env b)
  | .select op c₁ c₂ t₁ t₂ =>
    if Sig.evalPred op (evalTerm v env c₁) (evalTerm v env c₂) then
      evalTerm v env t₁
    else
      evalTerm v env t₂

/-- Syntactic DOIT / `PSTATE.DIT` constant-time safety of a `StepTerm`. -/
@[expose] def termDoitSafe {Sig : MachineSig} : StepTerm Sig → Bool
  | .reg _ | .pc | .const _ | .bvar _ => true
  | .un op a => Sig.doitOp1 op && termDoitSafe a
  | .bin op a b => Sig.doitOp2 op && termDoitSafe a && termDoitSafe b
  | .select op c₁ c₂ t₁ t₂ =>
    Sig.doitPred op && termDoitSafe c₁ && termDoitSafe c₂ && termDoitSafe t₁ && termDoitSafe t₂

/-- Evaluate `StepPred` against `(v, env)`. -/
@[expose] def evalPred {Sig : MachineSig} (v : Sig.Val) (env : List Sig.Word) : StepPred Sig → Bool
  | .litBool b => b
  | .cmp op a b => Sig.evalPred op (evalTerm v env a) (evalTerm v env b)
  | .pnot p => !(evalPred v env p)
  | .pand p q => evalPred v env p && evalPred v env q
  | .por p q => evalPred v env p || evalPred v env q

/-- Syntactic DOIT safety of a `StepPred`. -/
@[expose] def predDoitSafe {Sig : MachineSig} : StepPred Sig → Bool
  | .litBool _ => true
  | .cmp op a b => Sig.doitPred op && termDoitSafe a && termDoitSafe b
  | .pnot p => predDoitSafe p
  | .pand p q | .por p q => predDoitSafe p && predDoitSafe q

/-! ### 3.1 `symRun_subst` Commutation (`stepTerm_subst_commutes`) -/

/-- Simultaneous substitution of de Bruijn `.bvar`s in a `StepTerm`. -/
@[expose] def substTerm {Sig : MachineSig} (σ : Nat → StepTerm Sig) : StepTerm Sig → StepTerm Sig
  | .reg r => .reg r
  | .pc => .pc
  | .const w => .const w
  | .bvar idx => σ idx
  | .un op a => .un op (substTerm σ a)
  | .bin op a b => .bin op (substTerm σ a) (substTerm σ b)
  | .select op c₁ c₂ t₁ t₂ =>
    .select op (substTerm σ c₁) (substTerm σ c₂) (substTerm σ t₁) (substTerm σ t₂)

/-- **Symbolic Evaluation Substitution Lemma (`stepTerm_subst_commutes`):**
Evaluating a substituted `StepTerm` `substTerm σ t` in environment `env'` agrees identically with
evaluating `t` in any environment `env` whose bound slots equal `evalTerm v env' (σ idx)`. -/
theorem stepTerm_subst_commutes {Sig : MachineSig} (v : Sig.Val)
    (env env' : List Sig.Word) (σ : Nat → StepTerm Sig)
    (hσ : ∀ idx : Nat, evalTerm v env' (σ idx) = listGetD env idx Sig.zeroWord) :
    (t : StepTerm Sig) → evalTerm v env' (substTerm σ t) = evalTerm v env t
  | .reg _ => rfl
  | .pc => rfl
  | .const _ => rfl
  | .bvar idx => hσ idx
  | .un op a => congrArg (Sig.evalOp1 op) (stepTerm_subst_commutes v env env' σ hσ a)
  | .bin op a b => by
    simp only [substTerm, evalTerm,
      stepTerm_subst_commutes v env env' σ hσ a,
      stepTerm_subst_commutes v env env' σ hσ b]
  | .select op c₁ c₂ t₁ t₂ => by
    simp only [substTerm, evalTerm,
      stepTerm_subst_commutes v env env' σ hσ c₁,
      stepTerm_subst_commutes v env env' σ hσ c₂,
      stepTerm_subst_commutes v env env' σ hσ t₁,
      stepTerm_subst_commutes v env env' σ hσ t₂]

/-! ### 3.2 `StepRegion` Operational Interpreter & Active-Arm / `SpecCapGate` Theorems -/

/-- Outcome of one architectural machine step. -/
inductive StepOutcome (State EnvReq : Type) where
  | next    (s : State)
  | envCall (req : EnvReq) (resumeState : State)
  | halted  (finalState : State) (exitCode : Nat)
  | fault   (code : Nat)
  deriving DecidableEq, Repr

namespace StepOutcome

/-- Functorial state projection (`enc <$> outcome`). -/
@[expose] def mapState {S₁ S₂ E : Type} (f : S₁ → S₂) :
    StepOutcome S₁ E → StepOutcome S₂ E
  | .next s        => .next (f s)
  | .envCall req s => .envCall req (f s)
  | .halted s code => .halted (f s) code
  | .fault code    => .fault code

end StepOutcome

/-- Evaluate store batch where every address/value `StepTerm` reads the **entry snapshot** `(v, env)`. -/
@[expose] def evalCommitStores {Sig : MachineSig} (v : Sig.Val) (env : List Sig.Word) (curMem : Sig.Mem) :
    List (Sig.StoreOp × StepTerm Sig × StepTerm Sig) →
      Option (Sig.Mem × List (Sig.Addr × Nat) × Nat × Bool)
  | [] => some (curMem, [], 0, true)
  | (sop, addrT, valT) :: rest =>
    let a := Sig.addrOfWord (evalTerm v env addrT)
    let w := evalTerm v env valT
    let dOk := termDoitSafe addrT && termDoitSafe valT
    match Sig.evalStore sop curMem a w with
    | none => none
    | some (mem₁, spans₁, cost₁) =>
      match evalCommitStores v env mem₁ rest with
      | none => none
      | some (mem₂, spans₂, cost₂, dRest) =>
        some (mem₂, spans₁ ++ spans₂, cost₁ + cost₂, dOk && dRest)

/-- Evaluate a `StepRegion` accumulating `env`, reversed memory accesses `revSpans` in $O(1)$ amortized
per span (avoiding quadratic `accSpans ++ spans`), meter cost, and DOIT status. -/
@[expose] def evalStepRegionAux {Sig : MachineSig} {EnvReq : Type}
    (v : Sig.Val) (env : List Sig.Word)
    (revSpans : List (Sig.Addr × Nat)) (accCost : Nat) (accDoit : Bool) :
    StepRegion Sig EnvReq → StepOutcome Sig.Val EnvReq × StepObs Sig.Addr
  | .letVal _ rhs body =>
    let val := evalTerm v env rhs
    evalStepRegionAux v (val :: env) revSpans accCost (accDoit && termDoitSafe rhs) body
  | .letLoad _ lop addrT body =>
    let a := Sig.addrOfWord (evalTerm v env addrT)
    let dAddr := accDoit && termDoitSafe addrT
    match Sig.evalLoad lop v.mem a with
    | none =>
      (.fault faultMemAccess,
        { pc := v.pc, memAccesses := revSpans.reverse, isDoitSafe := dAddr, specCapSafe := true })
    | some (loaded, spans, lCost) =>
      evalStepRegionAux v (loaded :: env) (prependRev spans revSpans) (accCost + lCost) dAddr body
  | .specCapCheck guard body =>
    let dGuard := accDoit && predDoitSafe guard
    if evalPred v env guard then
      evalStepRegionAux v env revSpans accCost dGuard body
    else
      (.fault faultSpecCap,
        { pc := v.pc, memAccesses := revSpans.reverse, isDoitSafe := dGuard, specCapSafe := false })
  | .gammaMux guard onTrue onFalse =>
    let dGuard := accDoit && predDoitSafe guard
    if evalPred v env guard then
      evalStepRegionAux v env revSpans accCost dGuard onTrue
    else
      evalStepRegionAux v env revSpans accCost dGuard onFalse
  | .commit writes stores baseCost next =>
    let evaledWrites : List (Sig.Reg × Sig.Word) :=
      writes.map fun p => (p.1, evalTerm v env p.2)
    let writesDoit : Bool := writes.all fun p => termDoitSafe p.2
    match evalCommitStores v env v.mem stores with
    | none =>
      (.fault faultMemAccess,
        { pc := v.pc, memAccesses := revSpans.reverse, isDoitSafe := accDoit && writesDoit, specCapSafe := true })
    | some (mem', storeSpans, storeCost, storesDoit) =>
      let totalCost := accCost + baseCost + storeCost
      let allSpans := (prependRev storeSpans revSpans).reverse
      let dCommit := accDoit && writesDoit && storesDoit
      if decide (totalCost ≤ v.meter) then
        let regs' := updateRegs Sig v.regs evaledWrites
        let meter' := v.meter - totalCost
        match next with
        | .jump target =>
          let pc' := Sig.addrOfWord (evalTerm v env target)
          let v' : Sig.Val := { pc := pc', regs := regs', mem := mem', meter := meter' }
          (.next v',
            { pc := v.pc, memAccesses := allSpans,
              isDoitSafe := dCommit && termDoitSafe target, specCapSafe := true })
        | .envCall req retPc =>
          let pc' := Sig.addrOfWord (evalTerm v env retPc)
          let v' : Sig.Val := { pc := pc', regs := regs', mem := mem', meter := meter' }
          (.envCall req v',
            { pc := v.pc, memAccesses := allSpans,
              isDoitSafe := dCommit && termDoitSafe retPc, specCapSafe := true })
        | .halt code =>
          let v' : Sig.Val := { pc := v.pc, regs := regs', mem := mem', meter := meter' }
          (.halted v' code,
            { pc := v.pc, memAccesses := allSpans, isDoitSafe := dCommit, specCapSafe := true })
        | .fault code =>
          (.fault code,
            { pc := v.pc, memAccesses := allSpans, isDoitSafe := dCommit, specCapSafe := true })
      else
        (.fault faultOutOfMeter,
          { pc := v.pc, memAccesses := allSpans, isDoitSafe := dCommit, specCapSafe := true })

/-- Top-level 1-step interpreter of an RVSDG `StepRegion`. -/
@[expose] def evalStepRegion {Sig : MachineSig} {EnvReq : Type}
    (reg : StepRegion Sig EnvReq) (v : Sig.Val) :
    StepOutcome Sig.Val EnvReq × StepObs Sig.Addr :=
  evalStepRegionAux v [] [] 0 true reg

/-- **`SpecCapGate` Upstream Squash Theorem (`specCapGate_no_transient_mem_probe`):**
When an entry `specCapCheck` fails (`evalPred v [] guard = false`), the step squashes immediately
to `.fault faultSpecCap` with **zero memory/cache/NoC accesses** (`obs.memAccesses = []`) regardless
of what `letLoad` or store nodes sit inside `body`. -/
theorem specCapGate_no_transient_mem_probe {Sig : MachineSig} {EnvReq : Type}
    (guard : StepPred Sig) (body : StepRegion Sig EnvReq) (v : Sig.Val)
    (hFail : evalPred v [] guard = false) :
    let out := evalStepRegion (.specCapCheck guard body) v
    out.1 = .fault faultSpecCap ∧
    out.2.memAccesses = [] ∧
    out.2.specCapSafe = false := by
  dsimp only [evalStepRegion, evalStepRegionAux]
  rw [hFail]
  simp only [Bool.false_eq_true, ↓reduceIte, List.reverse_nil, and_self]

/-- **Active-Arm `γ`-Mux Isolation (`gammaMux_dead_arm_silent`):**
When `evalPred v [] guard = true`, `gammaMux guard onTrue onFalse` depends **exclusively** on `onTrue`:
arbitrary unaligned page walks, faults, or LUT lookups in the dead `onFalse` arm never fire. -/
theorem gammaMux_dead_arm_silent {Sig : MachineSig} {EnvReq : Type}
    (guard : StepPred Sig) (onTrue dead₁ dead₂ : StepRegion Sig EnvReq) (v : Sig.Val)
    (hTrue : evalPred v [] guard = true) :
    evalStepRegion (.gammaMux guard onTrue dead₁) v =
      evalStepRegion (.gammaMux guard onTrue dead₂) v := by
  dsimp only [evalStepRegion, evalStepRegionAux]
  rw [hTrue]
  simp only [↓reduceIte]

/-- **Simultaneous Entry-Snapshot Multi-Write Theorem (`parallel_commit_reads_entry_snapshot`):**
In a `.commit` writing `(r₁ := .reg r₂, r₂ := .reg r₁)` (`r₁ ≠ r₂`), both RHS expressions read the
entry snapshot `v.regs`, swapping `r₁` and `r₂` cleanly in 1 step without sequential clobbering. -/
theorem parallel_commit_reads_entry_snapshot {Sig : MachineSig} {EnvReq : Type}
    (r₁ r₂ : Sig.Reg) (hNe : r₁ ≠ r₂) (v : Sig.Val) :
    match (evalStepRegion (EnvReq := EnvReq)
      (.commit [(r₁, .reg r₂), (r₂, .reg r₁)] [] 0 (.jump .pc)) v).1 with
    | .next v' => v'.regs r₁ = v.regs r₂ ∧ v'.regs r₂ = v.regs r₁
    | .envCall _ _ | .halted _ _ | .fault _ => False := by
  have hLe : decide (0 ≤ v.meter) = true := decide_eq_true (Nat.zero_le v.meter)
  dsimp only [evalStepRegion, evalStepRegionAux, evalCommitStores, List.map]
  rw [hLe]
  simp only [↓reduceIte]
  constructor
  · exact updateRegs_head_eq Sig v.regs r₁ (v.regs r₂) [(r₂, v.regs r₁)]
  · have hFalse : Sig.regEq r₂ r₁ = false := by
      cases hB : Sig.regEq r₂ r₁ with
      | false => rfl
      | true => exact absurd ((Sig.regEq_iff r₂ r₁).mp hB).symm hNe
    have hSelf : Sig.regEq r₂ r₂ = true := (Sig.regEq_iff r₂ r₂).mpr rfl
    dsimp only [updateRegs, evalTerm]
    rw [hFalse, hSelf]
    simp only [Bool.false_eq_true, ↓reduceIte]

/-! ## 4. `Machine` & `Table M Sig` + Reading (a): Stage-2 Residualizer & `Aul4` TLB Weld -/

/-- Reference operational machine interface (`Sail` step, `Svm.step`, `Jaune` frame, `IsaCt` step, RTL). -/
structure Machine where
  State   : Type
  Op      : Type
  EnvReq  : Type
  fetch   : State → Option Op
  step    : State → StepOutcome State EnvReq

/-- Kernel-checked Stage-1 ISA Table tying `M.step` to RVSDG `StepRegion` evaluation. -/
structure Table (M : Machine) (Sig : MachineSig) where
  enc   : M.State → Sig.Val
  sem   : M.Op → StepRegion Sig M.EnvReq
  sound : ∀ (s : M.State) (op : M.Op),
    M.fetch s = some op →
    (M.step s).mapState enc = (evalStepRegion (sem op) (enc s)).1

/-- Static code segment mapping instruction addresses to decoded operations. -/
structure StaticImage (Addr Op : Type) where
  lookup : Addr → Option Op

/-- Residualized multi-instruction straight-line / branch-guarded region block. -/
structure ResidualBlock (Sig : MachineSig) (EnvReq : Type) where
  steps : List (Sig.Addr × StepRegion Sig EnvReq)

/-- Stage-2 residualizer: fetches each planned PC from `img` and emits its `Table` `StepRegion`. -/
@[expose] def residualize {M : Machine} {Sig : MachineSig}
    (T : Table M Sig) (img : StaticImage Sig.Addr M.Op) :
    List Sig.Addr → Option (ResidualBlock Sig M.EnvReq)
  | [] => some { steps := [] }
  | pc :: rest =>
    match img.lookup pc with
    | none => none
    | some op =>
      match residualize T img rest with
      | none => none
      | some tail => some { steps := (pc, T.sem op) :: tail.steps }

/-- Evaluate a `ResidualBlock` over `Sig.Val`, checking PC continuity at every step and collecting `StepObs`. -/
@[expose] def evalResidualSteps {Sig : MachineSig} {EnvReq : Type} :
    List (Sig.Addr × StepRegion Sig EnvReq) → Sig.Val → Option (Sig.Val × List (StepObs Sig.Addr))
  | [], v => some (v, [])
  | (expectedPc, reg) :: rest, v =>
    if Sig.addrEq v.pc expectedPc then
      let outObs := evalStepRegion reg v
      match outObs.1 with
      | .next v' =>
        match evalResidualSteps rest v' with
        | none => none
        | some (vFinal, trTail) => some (vFinal, outObs.2 :: trTail)
      | .envCall _ _ | .halted _ _ | .fault _ => none
    else
      none

/-- Run the reference machine `M` for `n` pure steps (`next` transitions). -/
@[expose] def runMachineSteps (M : Machine) : Nat → M.State → Option M.State
  | 0, s => some s
  | n + 1, s =>
    match M.step s with
    | .next s' => runMachineSteps M n s'
    | .envCall _ _ | .halted _ _ | .fault _ => none

/-- `CodeImmutableAlong`: along `n` steps from `s₀`, `M.fetch` agrees with static image `img`
(discharged by `W^X` / PMP / `StoresDisjointFromCode` on von Neumann ISAs, free on Harvard EVM/sBPF). -/
@[expose] def CodeImmutableAlong {M : Machine} {Sig : MachineSig}
    (T : Table M Sig) (img : StaticImage Sig.Addr M.Op) : Nat → M.State → Prop
  | 0, _ => True
  | n + 1, s =>
    M.fetch s = img.lookup (T.enc s).pc ∧
    ∀ s', M.step s = .next s' → CodeImmutableAlong T img n s'

/-- Disjointness predicate certifying that zero memory accesses in `tr` touch `protectedAddr`
(e.g. `Aul4.pteFootprint` or self-modifying code frames). -/
@[expose] def AccessesDisjointFrom {Addr : Type}
    (protectedAddr : Addr → Prop) (tr : List (StepObs Addr)) : Prop :=
  ∀ obs, obs ∈ tr → ∀ span, span ∈ obs.memAccesses → ¬ protectedAddr span.1

private theorem residualize_steps_sound {M : Machine} {Sig : MachineSig}
    (T : Table M Sig) (img : StaticImage Sig.Addr M.Op) :
    (pcs : List Sig.Addr) →
    (steps : List (Sig.Addr × StepRegion Sig M.EnvReq)) →
    residualize T img pcs = some { steps := steps } →
    ∀ (s₀ : M.State) (vFinal : Sig.Val) (tr : List (StepObs Sig.Addr)),
      CodeImmutableAlong T img pcs.length s₀ →
      evalResidualSteps steps (T.enc s₀) = some (vFinal, tr) →
      ∃ sFinal : M.State,
        runMachineSteps M pcs.length s₀ = some sFinal ∧
        T.enc sFinal = vFinal ∧
        tr.length = pcs.length
  | [], steps, hRes, s₀, vFinal, tr, _, hEval => by
    injection hRes with hBlk
    injection hBlk with hSteps
    subst hSteps
    injection hEval with hPair
    injection hPair with hv htr
    subst hv; subst htr
    exact ⟨s₀, rfl, rfl, rfl⟩
  | pc :: rest, steps, hRes, s₀, vFinal, tr, hImm, hEval => by
    unfold residualize at hRes
    cases hLook : img.lookup pc with
    | none => rw [hLook] at hRes; cases hRes
    | some op =>
      rw [hLook] at hRes
      dsimp only at hRes
      cases hTail : residualize T img rest with
      | none => rw [hTail] at hRes; cases hRes
      | some tailBlk =>
        rw [hTail] at hRes
        injection hRes with hBlk
        injection hBlk with hSteps
        subst hSteps
        unfold evalResidualSteps at hEval
        cases hPcB : Sig.addrEq (T.enc s₀).pc pc with
        | false =>
          rw [hPcB] at hEval
          simp only [Bool.false_eq_true, ↓reduceIte] at hEval
          cases hEval
        | true =>
          rw [hPcB] at hEval
          simp only [↓reduceIte] at hEval
          have hPcEq : (T.enc s₀).pc = pc := (Sig.addrEq_iff _ _).mp hPcB
          obtain ⟨hFetchEq, hNextImm⟩ := hImm
          rw [hPcEq, hLook] at hFetchEq
          have hStepSound := T.sound s₀ op hFetchEq
          cases hOut : (evalStepRegion (T.sem op) (T.enc s₀)).1 with
          | envCall _ _ | halted _ _ | fault _ =>
            rw [hOut] at hEval; cases hEval
          | next v₁ =>
            rw [hOut] at hEval hStepSound
            dsimp only at hEval
            cases hM : M.step s₀ with
            | envCall _ _ | halted _ _ | fault _ =>
              rw [hM] at hStepSound; cases hStepSound
            | next s₁ =>
              rw [hM] at hStepSound
              injection hStepSound with hEnc₁
              rw [← hEnc₁] at hEval
              cases hRestEval : evalResidualSteps tailBlk.steps (T.enc s₁) with
              | none => rw [hRestEval] at hEval; cases hEval
              | some tailPair =>
                rw [hRestEval] at hEval
                rcases tailPair with ⟨vTail, trTail⟩
                injection hEval with hOutPair
                injection hOutPair with hvF htrF
                subst hvF; subst htrF
                obtain ⟨sFinal, hRunTail, hEncF, hLenTail⟩ :=
                  residualize_steps_sound T img rest tailBlk.steps
                    (by rw [hTail]) s₁ vTail trTail
                    (hNextImm s₁ hM) hRestEval
                refine ⟨sFinal, ?_, hEncF, ?_⟩
                · change runMachineSteps M (rest.length + 1) s₀ = some sFinal
                  unfold runMachineSteps
                  rw [hM]
                  exact hRunTail
                · simp only [List.length_cons, hLenTail]

/-- **Reading (a) — Stage-2 Generic Residualizer Soundness (`residualize_sound`):**
For any `Table M Sig` and `residualize T img pcs = some R`, if `s₀` satisfies `CodeImmutableAlong`
and `evalResidualSteps R.steps (T.enc s₀) = some (vFinal, tr)`, then `M` executes `pcs.length`
reference steps to `sFinal` with `T.enc sFinal = vFinal`. -/
theorem residualize_sound {M : Machine} {Sig : MachineSig}
    (T : Table M Sig) (img : StaticImage Sig.Addr M.Op)
    (pcs : List Sig.Addr) (R : ResidualBlock Sig M.EnvReq)
    (hRes : residualize T img pcs = some R)
    (s₀ : M.State) (vFinal : Sig.Val) (tr : List (StepObs Sig.Addr))
    (hImm : CodeImmutableAlong T img pcs.length s₀)
    (hEval : evalResidualSteps R.steps (T.enc s₀) = some (vFinal, tr)) :
    ∃ sFinal : M.State,
      runMachineSteps M pcs.length s₀ = some sFinal ∧
      T.enc sFinal = vFinal ∧
      tr.length = pcs.length :=
  residualize_steps_sound T img pcs R.steps hRes s₀ vFinal tr hImm hEval

/-- Context bundling `Aul4` two-stage page-table roots and physical memory for lifted regions. -/
structure Aul4TlbContext where
  vsSpec : RadixWalkSpec
  gSpec  : RadixWalkSpec
  vsRoot : Nat
  gRoot  : Nat
  mem₀   : PhysMem

/-- **Privileged Two-Stage TLB Hoisting Weld (`aul4_hoisted_tlb_region_weld`):**
Connects Stage-2 region lifting directly to `Aul4.KernelSpec.hoisted_twostage_tlb_sound`:
for any fence-free privileged/guest region `ops` whose resolved physical stores miss
`Aul4.pteFootprint`, lifting `ops` against the hoisted region-entry TLB lookup table yields
the exact same physical memory and loaded words as executing the 15-read `VS ∘ G` walker. -/
theorem aul4_hoisted_tlb_region_weld
    (ctx : Aul4TlbContext) (ops : List RegionOp)
    (hNoFence : NoFenceIn ops)
    (hDisjoint : StoresDisjointFromPtes ctx.vsSpec ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀ ops) :
    execHoistedTlb ctx.vsSpec
      (buildHoistedTlbLut ctx.vsSpec ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀ ops) ctx.mem₀ [] ops =
    execFullTwoStageWalk ctx.vsSpec ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀ [] ops :=
  hoisted_twostage_tlb_sound ctx.vsSpec ctx.gSpec ctx.vsRoot ctx.gRoot ctx.mem₀ ops hNoFence hDisjoint

/-! ## 5. Reading (b): `AuroraIslaris` Weakest Precondition Over Bunched `(Φ ; Δ)` -/

/-- `AuroraIslaris` 1-step weakest precondition over `Table M Sig`. -/
@[expose] def wpStep {M : Machine} {Sig : MachineSig}
    (T : Table M Sig) (op : M.Op) (Post : Sig.Val → StepObs Sig.Addr → Prop) (v : Sig.Val) : Prop :=
  ∃ v' obs,
    evalStepRegion (T.sem op) v = (.next v', obs) ∧
    obs.specCapSafe = true ∧
    Post v' obs

/-- **Reading (b1) — `AuroraIslaris` Machine Soundness (`wpStep_sound_on_machine`):**
Any `wpStep` established over `T.sem op` transfers immediately via `T.sound` to `M.step`. -/
theorem wpStep_sound_on_machine {M : Machine} {Sig : MachineSig}
    (T : Table M Sig) (s : M.State) (op : M.Op)
    (Post : Sig.Val → StepObs Sig.Addr → Prop)
    (hFetch : M.fetch s = some op)
    (hWp : wpStep T op Post (T.enc s)) :
    ∃ s' obs,
      M.step s = .next s' ∧
      evalStepRegion (T.sem op) (T.enc s) = (.next (T.enc s'), obs) ∧
      obs.specCapSafe = true ∧
      Post (T.enc s') obs := by
  obtain ⟨v', obs, hEval, hCap, hPost⟩ := hWp
  have hSound := T.sound s op hFetch
  have hEval1 : (evalStepRegion (T.sem op) (T.enc s)).1 = .next v' := congrArg Prod.fst hEval
  rw [hEval1] at hSound
  cases hM : M.step s with
  | envCall _ _ | halted _ _ | fault _ =>
    rw [hM] at hSound; cases hSound
  | next s' =>
    rw [hM] at hSound
    injection hSound with hEncEq
    subst hEncEq
    exact ⟨s', obs, rfl, hEval, hCap, hPost⟩

/-- **Reading (b2) — Bunched `(Φ ; Δ)` Spatial Frame Rule (`wpStep_bunched_frame`):**
Over 16-ary `Aurora.Core.Umem.SplitView Δ Δ_act Δ_frame`, any step transforming `Δ_act ↦ Δ_act'`
while preserving `Interp Δ_frame` frames automatically across `Δ_frame`. -/
theorem wpStep_bunched_frame {M : Machine} {Sig : MachineSig}
    (T : Table M Sig) (op : M.Op)
    (Interp : UmemView → Sig.Val → Prop)
    (Φ : Prop) (Δ Δ_act Δ_act' Δ_frame Δ' : UmemView) (v : Sig.Val)
    (hΦ : Φ)
    (hSplitIn : SplitView Δ Δ_act Δ_frame)
    (hSplitOut : SplitView Δ' Δ_act' Δ_frame)
    (hAct : Interp Δ_act v)
    (hFrame : Interp Δ_frame v)
    (hLocal : Φ → Interp Δ_act v →
      wpStep T op (fun v' _ => Interp Δ_act' v') v)
    (hPresFrame : ∀ v' obs,
      evalStepRegion (T.sem op) v = (.next v', obs) →
      Interp Δ_frame v → Interp Δ_frame v') :
    SplitView Δ Δ_act Δ_frame ∧
    wpStep T op
      (fun v' _ => SplitView Δ' Δ_act' Δ_frame ∧ Interp Δ_act' v' ∧ Interp Δ_frame v')
      v := by
  obtain ⟨v', obs, hEval, hCap, hAct'⟩ := hLocal hΦ hAct
  exact ⟨hSplitIn, v', obs, hEval, hCap, hSplitOut, hAct', hPresFrame v' obs hEval hFrame⟩

/-! ## 6. Readings (c) & (d): `SydTv` Cut-Point Equivalence (`n = 0` & `n > 0`) & `StepObs` CT -/

/-- Iterate `specStep` `n` times from `m₀`. -/
@[expose] def iterSpec {SpecState : Type} (specStep : SpecState → SpecState) :
    Nat → SpecState → SpecState
  | 0, m => m
  | n + 1, m => specStep (iterSpec specStep n m)

private theorem iterSpec_shift {SpecState : Type} (specStep : SpecState → SpecState) :
    (rem : Nat) → (m : SpecState) →
    iterSpec specStep rem (specStep m) = specStep (iterSpec specStep rem m)
  | 0, _ => rfl
  | rem + 1, m => congrArg specStep (iterSpec_shift specStep rem m)

/-- Execute `k` basic-block / loop-body cuts over `Table`-encoded observations. -/
@[expose] def runTableCuts {State Addr : Type}
    (cutStep : State → Option (State × List (StepObs Addr))) :
    Nat → State → Option (State × List (StepObs Addr))
  | 0, s => some (s, [])
  | k + 1, s =>
    match cutStep s with
    | none => none
    | some (s₁, tr₁) =>
      match runTableCuts cutStep k s₁ with
      | none => none
      | some (s₂, tr₂) => some (s₂, tr₁ ++ tr₂)

/-- Concatenate public `StepObs` schedule across `remaining` loop iterations starting at `idx`. -/
@[expose] def loopObsSchedule {Addr : Type} (sched : Nat → List (StepObs Addr)) :
    Nat → Nat → List (StepObs Addr)
  | 0, _ => []
  | k + 1, idx => sched idx ++ loopObsSchedule sched k (idx + 1)

/-- Full public `StepObs` trace schedule covering **both** `n = 0` (wrapper early return) and `n > 0`. -/
@[expose] def fullLoopSchedule {Addr : Type}
    (zeroSched entrySched : List (StepObs Addr))
    (bodySched : Nat → List (StepObs Addr))
    (exitSched : List (StepObs Addr)) : Nat → List (StepObs Addr)
  | 0 => zeroSched
  | k + 1 => entrySched ++ loopObsSchedule bodySched (k + 1) 0 ++ exitSched

/-- Unrestricted `SydTv` cut-point certificate over decoded machine cuts (`n = 0` and `n > 0`). -/
structure TableLoopCert (State SpecState Addr : Type)
    (fullExec : Nat → State → Option (State × List (StepObs Addr)))
    (bodyCut  : State → Option (State × List (StepObs Addr)))
    (specStep : SpecState → SpecState)
    (Post     : Nat → State → SpecState → Prop) where
  zeroSched   : List (StepObs Addr)
  entrySched  : List (StepObs Addr)
  bodySched   : Nat → List (StepObs Addr)
  exitSched   : List (StepObs Addr)
  zeroClean   : AllObsClean zeroSched = true
  entryClean  : AllObsClean entrySched = true
  bodyClean   : ∀ i : Nat, AllObsClean (bodySched i) = true
  exitClean   : AllObsClean exitSched = true
  LoopRel     : Nat → Nat → State → SpecState → Prop
  zero_cut    : ∀ s₀ m₀, LoopRel 0 0 s₀ m₀ →
    ∃ sF, fullExec 0 s₀ = some (sF, zeroSched) ∧ Post 0 sF m₀
  pos_entry   : ∀ k s₀ m₀, LoopRel (k + 1) 0 s₀ m₀ →
    ∃ sHead, LoopRel (k + 1) 0 sHead m₀ ∧
      (∀ sLoopEnd trLoop,
        runTableCuts bodyCut (k + 1) sHead = some (sLoopEnd, trLoop) →
        LoopRel (k + 1) (k + 1) sLoopEnd (iterSpec specStep (k + 1) m₀) →
        ∃ sF,
          fullExec (k + 1) s₀ = some (sF, entrySched ++ trLoop ++ exitSched) ∧
          Post (k + 1) sF (iterSpec specStep (k + 1) m₀))
  pos_body    : ∀ bound i s m, i < bound → LoopRel bound i s m →
    ∃ s', bodyCut s = some (s', bodySched i) ∧ LoopRel bound (i + 1) s' (specStep m)

private theorem runTableCuts_loop_sound {State SpecState Addr : Type}
    {fullExec : Nat → State → Option (State × List (StepObs Addr))}
    {bodyCut  : State → Option (State × List (StepObs Addr))}
    {specStep : SpecState → SpecState}
    {Post     : Nat → State → SpecState → Prop}
    (C : TableLoopCert State SpecState Addr fullExec bodyCut specStep Post)
    (bound : Nat) :
    (rem : Nat) → (idx : Nat) → (s : State) → (m : SpecState) →
    idx + rem = bound →
    C.LoopRel bound idx s m →
    ∃ sEnd,
      runTableCuts bodyCut rem s = some (sEnd, loopObsSchedule C.bodySched rem idx) ∧
      C.LoopRel bound bound sEnd (iterSpec specStep rem m)
  | 0, idx, s, m, hSum, hRel => by
    rw [Nat.add_zero] at hSum
    subst hSum
    exact ⟨s, rfl, hRel⟩
  | rem + 1, idx, s, m, hSum, hRel => by
    have hLt : idx < bound := by
      rw [← hSum]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self idx)
        (by rw [Nat.add_succ]; exact Nat.succ_le_succ (Nat.le_add_right idx rem))
    have hShiftSum : (idx + 1) + rem = bound := by
      rw [Nat.add_assoc, Nat.add_comm 1 rem, ← Nat.add_assoc]
      exact hSum
    obtain ⟨s₁, hBody, hRel₁⟩ := C.pos_body bound idx s m hLt hRel
    obtain ⟨sEnd, hTail, hRelEnd⟩ :=
      runTableCuts_loop_sound C bound rem (idx + 1) s₁ (specStep m) hShiftSum hRel₁
    rw [iterSpec_shift] at hRelEnd
    refine ⟨sEnd, ?_, hRelEnd⟩
    unfold runTableCuts loopObsSchedule
    rw [hBody]
    dsimp only
    rw [hTail]

private theorem allObsClean_append {Addr : Type} (xs ys : List (StepObs Addr)) :
    AllObsClean xs = true → AllObsClean ys = true → AllObsClean (xs ++ ys) = true := by
  unfold AllObsClean
  rw [List.all_append, Bool.and_eq_true]
  exact fun hx hy => ⟨hx, hy⟩

private theorem allObsClean_loopSchedule {Addr : Type}
    (sched : Nat → List (StepObs Addr))
    (hAll : ∀ i : Nat, AllObsClean (sched i) = true) :
    (rem : Nat) → (idx : Nat) → AllObsClean (loopObsSchedule sched rem idx) = true
  | 0, _ => rfl
  | rem + 1, idx =>
    allObsClean_append (sched idx) (loopObsSchedule sched rem (idx + 1))
      (hAll idx) (allObsClean_loopSchedule sched hAll rem (idx + 1))

/-- **Reading (c) — Unrestricted `SydTv` Cut-Point Refinement (`table_sydtv_refines_all_n`).** -/
theorem table_sydtv_refines_all_n {State SpecState Addr : Type}
    {fullExec : Nat → State → Option (State × List (StepObs Addr))}
    {bodyCut  : State → Option (State × List (StepObs Addr))}
    {specStep : SpecState → SpecState}
    {Post     : Nat → State → SpecState → Prop}
    (C : TableLoopCert State SpecState Addr fullExec bodyCut specStep Post)
    (n : Nat) (s₀ : State) (m₀ : SpecState)
    (hInit : C.LoopRel n 0 s₀ m₀) :
    let sched := fullLoopSchedule C.zeroSched C.entrySched C.bodySched C.exitSched n
    ∃ sF,
      fullExec n s₀ = some (sF, sched) ∧
      Post n sF (iterSpec specStep n m₀) ∧
      AllObsClean sched = true := by
  cases n with
  | zero =>
    obtain ⟨sF, hZero, hPost⟩ := C.zero_cut s₀ m₀ hInit
    exact ⟨sF, hZero, hPost, C.zeroClean⟩
  | succ k =>
    obtain ⟨sHead, hHeadRel, hWrap⟩ := C.pos_entry k s₀ m₀ hInit
    obtain ⟨sLoopEnd, hLoopRun, hLoopRel⟩ :=
      runTableCuts_loop_sound C (k + 1) (k + 1) 0 sHead m₀ (Nat.zero_add (k + 1)) hHeadRel
    obtain ⟨sF, hFull, hPost⟩ :=
      hWrap sLoopEnd (loopObsSchedule C.bodySched (k + 1) 0) hLoopRun hLoopRel
    have hClean : AllObsClean
        (C.entrySched ++ loopObsSchedule C.bodySched (k + 1) 0 ++ C.exitSched) = true :=
      allObsClean_append _ C.exitSched
        (allObsClean_append C.entrySched _ C.entryClean
          (allObsClean_loopSchedule C.bodySched C.bodyClean (k + 1) 0))
        C.exitClean
    exact ⟨sF, hFull, hPost, hClean⟩

/-- **Reading (d) — 3-Way `StepObs` Constant-Time & `SpecCapGate` Noninterference
(`table_three_way_ct_noninterference`).** -/
theorem table_three_way_ct_noninterference {State SpecState Addr : Type}
    {fullExec : Nat → State → Option (State × List (StepObs Addr))}
    {bodyCut  : State → Option (State × List (StepObs Addr))}
    {specStep : SpecState → SpecState}
    {Post     : Nat → State → SpecState → Prop}
    (C : TableLoopCert State SpecState Addr fullExec bodyCut specStep Post)
    (n : Nat) (s₁ s₂ : State) (m₁ m₂ : SpecState)
    (hInit₁ : C.LoopRel n 0 s₁ m₁)
    (hInit₂ : C.LoopRel n 0 s₂ m₂) :
    ∃ sF₁ sF₂ tr,
      fullExec n s₁ = some (sF₁, tr) ∧
      fullExec n s₂ = some (sF₂, tr) ∧
      AllObsClean tr = true ∧
      Post n sF₁ (iterSpec specStep n m₁) ∧
      Post n sF₂ (iterSpec specStep n m₂) := by
  obtain ⟨sF₁, hRun₁, hPost₁, hClean⟩ := table_sydtv_refines_all_n C n s₁ m₁ hInit₁
  obtain ⟨sF₂, hRun₂, hPost₂, _⟩ := table_sydtv_refines_all_n C n s₂ m₂ hInit₂
  exact ⟨sF₁, sF₂, fullLoopSchedule C.zeroSched C.entrySched C.bodySched C.exitSched n,
    hRun₁, hRun₂, hClean, hPost₁, hPost₂⟩

/-! ## 7. Concrete Pilots: `aul4` RV64-H 8-Write Trap Entry, `Aurora.Core.Syntax` Weld, & CT Falsifier -/

/-- Architectural register + RV64-H hypervisor CSR bank for the `aul4` trap-entry pilot. -/
inductive Rv64hReg where
  | a0 | a1
  | priv      -- 0 = U/VU, 1 = S/HS
  | vBit      -- 1 = guest virtualized (VS/VU), 0 = host (HS/M)
  | sstatus
  | stvec
  | sepc
  | scause
  | stval
  | htval
  | vstvec
  | vsepc
  deriving DecidableEq, Repr

/-- Canonical numeric register ID mapping `Rv64hReg` into `Aurora.Core.Syntax.MachineState.regs`. -/
@[expose] def rv64hRegId : Rv64hReg → Nat
  | .a0      => 10
  | .a1      => 11
  | .priv    => 100
  | .vBit    => 101
  | .sstatus => 102
  | .stvec   => 103
  | .sepc    => 104
  | .scause  => 105
  | .stval   => 106
  | .htval   => 107
  | .vstvec  => 108
  | .vsepc   => 109

/-- Arithmetic/bitwise unary operators on 64-bit words for RV64-H. -/
inductive Rv64hOp1 where
  | shr2
  | add4
  | setSppBit
  deriving DecidableEq, Repr

/-- Binary operators on 64-bit words (including non-DOIT `udivVarTime`). -/
inductive Rv64hOp2 where
  | add
  | bitXor
  | udivVarTime
  deriving DecidableEq, Repr

/-- Comparison predicates on 64-bit words. -/
inductive Rv64hPred where
  | eqWord
  | neWord
  deriving DecidableEq, Repr

/-- Concrete `MachineSig` for RV64-H with word-addressed physical memory and 1-unit base metering. -/
abbrev rv64hSig : MachineSig where
  Reg        := Rv64hReg
  Word       := UInt64
  Addr       := Nat
  Mem        := Nat → UInt64
  Op1        := Rv64hOp1
  Op2        := Rv64hOp2
  PredOp     := Rv64hPred
  LoadOp     := Unit
  StoreOp    := Unit
  regEq      := fun a b => decide (a = b)
  regEq_iff  := fun _ _ => decide_eq_true_iff
  addrEq     := fun a b => decide (a = b)
  addrEq_iff := fun _ _ => decide_eq_true_iff
  zeroWord   := 0
  addrOfWord := UInt64.toNat
  wordOfAddr := UInt64.ofNat
  evalOp1    := fun op w =>
    match op with
    | .shr2      => u64Shr2 w
    | .add4      => w + 4
    | .setSppBit => u64Or w 0x100
  evalOp2    := fun op a b =>
    match op with
    | .add         => a + b
    | .bitXor      => u64Xor a b
    | .udivVarTime => u64Div a b
  doitOp1    := fun _ => true
  doitOp2    := fun op =>
    match op with
    | .add | .bitXor => true
    | .udivVarTime   => false
  evalPred   := fun op a b =>
    match op with
    | .eqWord => decide (a.toNat = b.toNat)
    | .neWord => decide (a.toNat ≠ b.toNat)
  doitPred   := fun _ => true
  evalLoad   := fun _ mem addr => some (mem addr, [(addr, 8)], 1)
  evalStore  := fun _ mem addr val =>
    some ((fun q => if q = addr then val else mem q), [(addr, 8)], 1)

/-- Decoded RV64-H pilot instruction set. -/
inductive Rv64hOp where
  | guestPageFaultTrap (cause faultVa faultGpa : UInt64)
  | secretBranch       (targetZero targetNonZero : UInt64)
  deriving DecidableEq, Repr

/-- Reference RV64-H concrete machine state. -/
structure Rv64hState where
  val  : rv64hSig.Val
  code : Nat → Option Rv64hOp

/-- Authoritative reference `step` for the RV64-H trap-entry & branch pilot. -/
@[expose] def rv64hRefStep (s : Rv64hState) : StepOutcome Rv64hState Unit :=
  match s.code s.val.pc with
  | none => .fault 99
  | some (.guestPageFaultTrap cause faultVa faultGpa) =>
    if decide (1 ≤ s.val.meter) then
      if decide ((s.val.regs .vBit).toNat = 1) then
        let writes : List (Rv64hReg × UInt64) :=
          [ (.sepc,    UInt64.ofNat s.val.pc),
            (.scause,  cause),
            (.stval,   faultVa),
            (.htval,   u64Shr2 faultGpa),
            (.sstatus, u64Or (s.val.regs .sstatus) 0x100),
            (.priv,    1),
            (.vBit,    0) ]
        let v' : rv64hSig.Val :=
          { pc    := (s.val.regs .stvec).toNat
            regs  := updateRegs rv64hSig s.val.regs writes
            mem   := s.val.mem
            meter := s.val.meter - 1 }
        .next { s with val := v' }
      else
        let writes : List (Rv64hReg × UInt64) :=
          [ (.sepc,   UInt64.ofNat s.val.pc),
            (.scause, cause),
            (.stval,  faultVa),
            (.priv,   1) ]
        let v' : rv64hSig.Val :=
          { pc    := (s.val.regs .stvec).toNat
            regs  := updateRegs rv64hSig s.val.regs writes
            mem   := s.val.mem
            meter := s.val.meter - 1 }
        .next { s with val := v' }
    else
      .fault faultOutOfMeter
  | some (.secretBranch tgtZero tgtNonZero) =>
    if decide (1 ≤ s.val.meter) then
      let nextPc := if decide ((s.val.regs .a0).toNat = 0) then tgtZero.toNat else tgtNonZero.toNat
      .next { s with val := { s.val with pc := nextPc, meter := s.val.meter - 1 } }
    else
      .fault faultOutOfMeter

/-- Reference `Machine` instance for the RV64-H trap-entry pilot. -/
abbrev rv64hMachine : Machine where
  State  := Rv64hState
  Op     := Rv64hOp
  EnvReq := Unit
  fetch  := fun s => s.code s.val.pc
  step   := rv64hRefStep

/-- Reflected RVSDG `StepRegion` for each `Rv64hOp` using `gammaMux` + simultaneous multi-writes. -/
@[expose] def rv64hSem : Rv64hOp → StepRegion rv64hSig Unit
  | .guestPageFaultTrap cause faultVa faultGpa =>
    .gammaMux (.cmp .eqWord (.reg .vBit) (.const 1))
      (.commit
        [ (.sepc,    .pc),
          (.scause,  .const cause),
          (.stval,   .const faultVa),
          (.htval,   .un .shr2 (.const faultGpa)),
          (.sstatus, .un .setSppBit (.reg .sstatus)),
          (.priv,    .const 1),
          (.vBit,    .const 0) ]
        [] 1 (.jump (.reg .stvec)))
      (.commit
        [ (.sepc,   .pc),
          (.scause, .const cause),
          (.stval,  .const faultVa),
          (.priv,   .const 1) ]
        [] 1 (.jump (.reg .stvec)))
  | .secretBranch tgtZero tgtNonZero =>
    .gammaMux (.cmp .eqWord (.reg .a0) (.const 0))
      (.commit [] [] 1 (.jump (.const tgtZero)))
      (.commit [] [] 1 (.jump (.const tgtNonZero)))

/-- Direct lowering of a guest-to-hypervisor RV64-H trap commit into an `Aurora.Core.Syntax.Term`
(`parCommit` over `stdAlgSig`, zero duplicate IR twins). -/
@[expose] def rv64hTrapCoreTerm (guestPc handlerPc : BitVec 64)
    (cause faultVa faultGpa : UInt64) :
    Term stdAlgSig [] [] 0 0 .unit .pub :=
  let writes : RegWriteBatch stdAlgSig [] [] :=
    .cons (sec := .pub) (rv64hRegId .sepc) .nil (.litWord guestPc .nil) <|
      .cons (sec := .pub) (rv64hRegId .scause) .nil (.litWord (BitVec.ofNat 64 cause.toNat) .nil) <|
        .cons (sec := .pub) (rv64hRegId .stval) .nil (.litWord (BitVec.ofNat 64 faultVa.toNat) .nil) <|
          .cons (sec := .pub) (rv64hRegId .htval) .nil (.litWord (BitVec.ofNat 64 (u64Shr2 faultGpa).toNat) .nil) <|
            .cons (sec := .pub) (rv64hRegId .priv) .nil (.litWord (BitVec.ofNat 64 1) .nil) <|
              .cons (sec := .pub) (rv64hRegId .vBit) .nil (.litWord (BitVec.ofNat 64 0) .nil) <|
                .nil .nil
  .parCommit .nil .nil writes (some (.litAddr handlerPc .nil)) (by intro h; cases h)
    (.ret (Nat.le_refl 0) (.litUnit .nil))

/-- Verify that `rv64hTrapCoreTerm` commits duplicate-free CSR updates and transitions `pc := handlerPc`
directly inside `Aurora.Core.Syntax.evalSem`. -/
theorem rv64hTrapCoreTerm_eval_sound (guestPc handlerPc : BitVec 64)
    (cause faultVa faultGpa : UInt64) (st : Aurora.Core.Syntax.MachineState) :
    match (evalSem .nil .nil st (rv64hTrapCoreTerm guestPc handlerPc cause faultVa faultGpa)).1 with
    | .ok () st' =>
      st'.pc = handlerPc ∧
      st'.regs (rv64hRegId .priv) = BitVec.ofNat 64 1 ∧
      st'.regs (rv64hRegId .vBit) = BitVec.ofNat 64 0 ∧
      st'.regs (rv64hRegId .sepc) = guestPc
    | .trapped _ _ => False := by
  dsimp only [rv64hTrapCoreTerm, evalSem, listNodupNat, regWriteIds, evalRegWriteBatch,
    splitDeltaEnv, evalExpr, applyRegUpdates, rv64hRegId]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Certified Stage-1 `Table` for `rv64hMachine` (`sound` proved without custom axioms!). -/
@[expose] def rv64hTable : Table rv64hMachine rv64hSig where
  enc := fun s => s.val
  sem := rv64hSem
  sound := by
    intro s op hFetch
    change s.code s.val.pc = some op at hFetch
    change (rv64hRefStep s).mapState (fun st => st.val) = (evalStepRegion (rv64hSem op) s.val).1
    unfold rv64hRefStep
    rw [hFetch]
    cases op with
    | guestPageFaultTrap cause faultVa faultGpa =>
      unfold rv64hSem evalStepRegion evalStepRegionAux
      change _ =
        (if decide ((s.val.regs .vBit).toNat = 1) = true then
          evalStepRegionAux s.val [] [] 0 _ _
        else
          evalStepRegionAux s.val [] [] 0 _ _).1
      cases hV : decide ((s.val.regs .vBit).toNat = 1) <;>
        cases hM : decide (1 ≤ s.val.meter)
      · simp only [hM, Bool.false_eq_true, ↓reduceIte, StepOutcome.mapState,
          evalStepRegionAux, evalCommitStores, Nat.zero_add]
      · simp only [hM, Bool.false_eq_true, ↓reduceIte, StepOutcome.mapState,
          evalStepRegionAux, evalCommitStores, Nat.zero_add, evalTerm, rv64hSig, List.map]
      · simp only [hM, Bool.false_eq_true, ↓reduceIte, StepOutcome.mapState,
          evalStepRegionAux, evalCommitStores, Nat.zero_add]
      · simp only [hM, ↓reduceIte, StepOutcome.mapState,
          evalStepRegionAux, evalCommitStores, Nat.zero_add, evalTerm, rv64hSig, List.map]
    | secretBranch tgtZero tgtNonZero =>
      unfold rv64hSem evalStepRegion evalStepRegionAux
      change _ =
        (if decide ((s.val.regs .a0).toNat = 0) = true then
          evalStepRegionAux s.val [] [] 0 _ _
        else
          evalStepRegionAux s.val [] [] 0 _ _).1
      cases hZ : decide ((s.val.regs .a0).toNat = 0) <;>
        cases hM : decide (1 ≤ s.val.meter)
      · simp only [hM, Bool.false_eq_true, ↓reduceIte, StepOutcome.mapState,
          evalStepRegionAux, evalCommitStores, Nat.zero_add]
      · simp only [hM, Bool.false_eq_true, ↓reduceIte, StepOutcome.mapState,
          evalStepRegionAux, evalCommitStores, Nat.zero_add, evalTerm, rv64hSig, List.map, updateRegs]
      · simp only [hM, Bool.false_eq_true, ↓reduceIte, StepOutcome.mapState,
          evalStepRegionAux, evalCommitStores, Nat.zero_add]
      · simp only [hM, ↓reduceIte, StepOutcome.mapState,
          evalStepRegionAux, evalCommitStores, Nat.zero_add, evalTerm, rv64hSig, List.map, updateRegs]

/-- **`aul4` RV64-H Guest-to-Hypervisor Trap-Entry Theorem (`aul4_rv64h_trap_entry_verified`).** -/
theorem aul4_rv64h_trap_entry_verified
    (s : Rv64hState) (cause faultVa faultGpa : UInt64)
    (hFetch : s.code s.val.pc = some (.guestPageFaultTrap cause faultVa faultGpa))
    (hGuest : s.val.regs .vBit = 1)
    (hMeter : 1 ≤ s.val.meter) :
    ∃ (s' : Rv64hState) (obs : StepObs Nat),
      rv64hMachine.step s = .next s' ∧
      StepObs.isClean obs = true ∧
      s'.val.pc = (s.val.regs .stvec).toNat ∧
      s'.val.regs .priv = 1 ∧
      s'.val.regs .vBit = 0 ∧
      s'.val.regs .sepc = UInt64.ofNat s.val.pc ∧
      s'.val.regs .scause = cause ∧
      s'.val.regs .stval = faultVa ∧
      s'.val.regs .htval = u64Shr2 faultGpa ∧
      s'.val.regs .vsepc = s.val.regs .vsepc ∧
      s'.val.regs .a0 = s.val.regs .a0 := by
  have hWp : wpStep rv64hTable (.guestPageFaultTrap cause faultVa faultGpa)
      (fun (v' : rv64hSig.Val) (obs : StepObs Nat) =>
        StepObs.isClean obs = true ∧
        v'.pc = (s.val.regs .stvec).toNat ∧
        v'.regs .priv = 1 ∧
        v'.regs .vBit = 0 ∧
        v'.regs .sepc = UInt64.ofNat s.val.pc ∧
        v'.regs .scause = cause ∧
        v'.regs .stval = faultVa ∧
        v'.regs .htval = u64Shr2 faultGpa ∧
        v'.regs .vsepc = s.val.regs .vsepc ∧
        v'.regs .a0 = s.val.regs .a0)
      (rv64hTable.enc s) := by
    have hV : decide ((s.val.regs .vBit).toNat = 1) = true := by rw [hGuest]; rfl
    have hM : decide (1 ≤ s.val.meter) = true := decide_eq_true hMeter
    have hEval :
        evalStepRegion (rv64hTable.sem (.guestPageFaultTrap cause faultVa faultGpa))
          (rv64hTable.enc s) =
        (.next
          { pc := (s.val.regs .stvec).toNat
            regs := updateRegs rv64hSig s.val.regs
              [ (.sepc,    UInt64.ofNat s.val.pc),
                (.scause,  cause),
                (.stval,   faultVa),
                (.htval,   u64Shr2 faultGpa),
                (.sstatus, u64Or (s.val.regs .sstatus) 0x100),
                (.priv,    1),
                (.vBit,    0) ]
            mem := s.val.mem
            meter := s.val.meter - 1 },
          { pc := s.val.pc, memAccesses := [], isDoitSafe := true, specCapSafe := true }) := by
      change evalStepRegionAux s.val [] [] 0 true
        (rv64hSem (.guestPageFaultTrap cause faultVa faultGpa)) = _
      unfold rv64hSem evalStepRegionAux
      change (if decide ((s.val.regs .vBit).toNat = 1) = true then _ else _) = _
      rw [hV]
      simp only [↓reduceIte, evalStepRegionAux, evalCommitStores, Nat.zero_add,
        hM, evalTerm, predDoitSafe, termDoitSafe, rv64hSig, List.map, List.all,
        prependRev, List.reverse_nil, Bool.and_self]
    refine ⟨_, _, hEval, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
  obtain ⟨s', obs, hStep, _, _, hPost⟩ :=
    wpStep_sound_on_machine rv64hTable s (.guestPageFaultTrap cause faultVa faultGpa) _ hFetch hWp
  exact ⟨s', obs, hStep, hPost⟩

/-- Concrete helper evaluating whether `[0, nextPc]` runs cleanly on `rv64hTable` for `secret`. -/
@[expose] def runSecretBranchProbe (secret : UInt64) (nextPc : Nat) : Bool :=
  let codeMap : Nat → Option Rv64hOp := fun pc =>
    if pc = 0 then some (.secretBranch 0x100 0x200)
    else some (.guestPageFaultTrap 0 0 0)
  let img : StaticImage Nat Rv64hOp := { lookup := codeMap }
  let st : Rv64hState :=
    { val := { pc := 0
               regs := fun r => if decide (r = .a0) then secret else 0
               mem := fun _ => 0
               meter := 4 }
      code := codeMap }
  match residualize rv64hTable img [0, nextPc] with
  | none => false
  | some R => (evalResidualSteps R.steps st.val).isSome

/-- **Sharpness Falsifier (`secret_branch_violates_stepObs_ct`):**
Two runs agreeing on initial PC and code (`secretBranch 0x100 0x200`) but differing on secret
register `a0` (`0` vs `1`) produce divergent 2-step `StepObs` PC traces. -/
theorem secret_branch_violates_stepObs_ct :
    runSecretBranchProbe 0 0x100 = true ∧
    runSecretBranchProbe 1 0x100 = false ∧
    runSecretBranchProbe 1 0x200 = true := by
  decide

@[expose] def witnessRv64hVal : rv64hSig.Val where
  pc    := 0
  regs  := fun r => if r = .vBit then 1 else 0
  mem   := fun _ => 0
  meter := 1

@[expose] def witnessRv64hState : Rv64hState where
  val  := witnessRv64hVal
  code := fun _ => some (.guestPageFaultTrap 0 0 0)

/-- Closed inhabitedness witness for `CodeImmutableAlong` and `wpStep`. -/
theorem lift_predicates_witnessed :
    CodeImmutableAlong rv64hTable { lookup := witnessRv64hState.code } 0 witnessRv64hState ∧
    wpStep rv64hTable (.secretBranch 0 0) (fun v' _ => v'.pc = 0) witnessRv64hVal :=
  ⟨trivial,
   ⟨{ witnessRv64hVal with pc := 0, meter := 0 },
    { pc := 0, memAccesses := [], isDoitSafe := true, specCapSafe := true },
    rfl, rfl, rfl⟩⟩

end Aurora.Lift

end
