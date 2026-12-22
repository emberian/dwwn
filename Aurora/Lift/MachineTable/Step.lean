module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.ABTAndCAM
public import Aurora.Core.BunchedUmem
public import Aurora.Core.Syntax

/-!
# MachineTable step language and operational semantics

The staging and ISA readers share this carrier. Concrete instruction tables
and architecture-specific lowerings live in the parent module.
-/

public section
namespace Aurora.Lift

open Aurora.Core Aurora.Core.ABT Aurora.Core.Umem

/-- Constructive structural list lookup with fallback. -/
@[expose] def listGetD {α : Type} : List α → Nat → α → α
  | [], _, fallback => fallback
  | x :: _, 0, _ => x
  | _ :: xs, idx + 1, fallback => listGetD xs idx fallback

/-- Linear reverse-prepend (`O(|xs|)`), avoiding quadratic `acc ++ xs` loops. -/
@[expose] def prependRev {α : Type} : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => prependRev xs (x :: acc)

/-! ## 1. Microarchitectural Leakage & Capability Observation (`IsaStepObs`) -/

/-- Per-step microarchitectural leakage, capability-gate, and `SysDPolarity` commitment observation:
records instruction `pc`, `(addr, byteWidth)` memory probes, hardware DOIT/`PSTATE.DIT` safety,
`SpecCapGate` upstream capability validity, and positive committed trace cells. -/
structure IsaStepObs (Addr : Type) where
  pc             : Addr
  memAccesses    : List (Addr × Nat)
  isDoitSafe     : Bool
  specCapSafe    : Bool
  committedCells : Nat := 0
  stepCycles     : Nat := 1
  /-- Commit stores form the final segment, after all loads. -/
  writeCount     : Nat := 0
  /-- Ordered physical addresses of implicit PTE reads, including repeated probes.
  Kept separate so the write suffix indexes only explicit data accesses. -/
  pteReads       : List Addr := []
  deriving DecidableEq, Repr

namespace IsaStepObs

/-- Silent constant-time, capability-valid observation at `pc`. -/
@[expose] def silent {Addr : Type} (pc : Addr) : IsaStepObs Addr where
  pc             := pc
  memAccesses    := []
  isDoitSafe     := true
  specCapSafe    := true
  committedCells := 0

/-- True iff an observation is both DOIT-safe and `SpecCapGate`-valid. -/
@[expose] def isClean {Addr : Type} (o : IsaStepObs Addr) : Bool :=
  o.isDoitSafe && o.specCapSafe

@[expose] def isWrite {Addr : Type} (o : IsaStepObs Addr) (i : Nat) : Bool :=
  decide (o.memAccesses.length - o.writeCount ≤ i ∧ i < o.memAccesses.length)

/-- Erasing only translation reads preserves the entire architectural observation. -/
@[expose] def dataObs {Addr : Type} (o : IsaStepObs Addr) : IsaStepObs Addr :=
  { o with pteReads := [] }

@[expose] def probeCount {Addr : Type} (o : IsaStepObs Addr) : Nat :=
  o.pteReads.length + o.memAccesses.length

/-- Access projection from a parametric ISA step observation `IsaStepObs Addr` into the
canonical `Aurora.Core.Syntax.StepObs` carrier, given an address encoder `addrToBv`. -/
@[expose] def toCoreStepObs {Addr : Type} (o : IsaStepObs Addr)
    (addrToBv : Addr → BitVec 64) : Aurora.Core.Syntax.StepObs where
  memAccesses     := o.pteReads.map (fun a =>
    { space := 0, addr := addrToBv a, byteCount := 8, isWrite := false }) ++
    o.memAccesses.zipIdx.map (fun ((a, w), i) =>
    { space := 0, addr := addrToBv a, byteCount := w, isWrite := o.isWrite i })
  pcTrace         := [addrToBv o.pc]
  transcriptCount := o.committedCells
  secretDepBranch := !(o.isDoitSafe && o.specCapSafe)

theorem toCoreStepObs_isDoitSafe {Addr : Type} (o : IsaStepObs Addr)
    (addrToBv : Addr → BitVec 64) :
    (o.toCoreStepObs addrToBv).isDoitSafe = o.isClean := by
  simp only [toCoreStepObs, Aurora.Prelude.StepObs.isDoitSafe, isClean, Bool.not_not]

theorem toCoreStepObs_preserves_pc_and_commits {Addr : Type} (o : IsaStepObs Addr)
    (addrToBv : Addr → BitVec 64) :
    (o.toCoreStepObs addrToBv).pcTrace = [addrToBv o.pc] ∧
    (o.toCoreStepObs addrToBv).transcriptCount = o.committedCells :=
  ⟨rfl, rfl⟩

end IsaStepObs

/-- True iff every observation in `tr` satisfies both DOIT constant-time and `SpecCapGate` safety. -/
@[expose] def AllObsClean {Addr : Type} (tr : List (IsaStepObs Addr)) : Bool :=
  tr.all IsaStepObs.isClean

/-- Positive trace-cell commitment charge of a `SysDPolarity` binder (`pos` = 1, others = 0). -/
@[expose] def polarityCommitCost : SysDPolarity → Nat
  | .pos    => 1
  | .neg    => 0
  | .need   => 0
  | .coneed => 0

/-! ## 2. Parametric Machine Signature (`MachineSig`) & Simultaneous Parallel Register Updates -/

/-- Fault tags emitted by `StepRegion` evaluation. -/
@[expose] def faultSpecCap        : Nat := 1
@[expose] def faultMemAccess      : Nat := 2
@[expose] def faultOutOfMeter     : Nat := 3
@[expose] def faultCallDepth      : Nat := 4
@[expose] def faultStackOverflow  : Nat := 5
@[expose] def faultUnknownSyscall : Nat := 6

/-- First-order machine state and operator signature `Sig`:
abstracts structured world/region memories (`Svm` regions, `Jaune` tries/aligned memory,
`Aul4` two-stage physical RAM), metering, and DOIT constant-time operator classifications. -/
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

  /-- Implicit 8-byte page-table reads incurred even by failed translations. -/
  loadPtes  : LoadOp → Mem → Addr → List Addr := fun _ _ _ => []
  storePtes : Option (StoreOp → Mem → Addr → List Addr) := none
  /-- A multi-argument load can bind extra operands from the entry snapshot.
  Contextual loads are conservatively excluded from DOIT-clean traces. -/
  bindLoad : LoadOp → Option ((Reg → Word) → Nat → LoadOp) := fun _ => none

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

/-! ## 3. RVSDG Parallel-Write + Polarized `SysDPolarity` + Active-Arm `γ`-Mux Step Datum -/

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
  /-- Compute an exit code from the entry snapshot using the ISA's unsigned word projection. -/
  | haltWord (code : StepTerm Sig) (toNat : Sig.Word → Nat)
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

/-! ### 3.1 `SysDPolarity`-Aware Static WCET & Commitment Cost Reading (`StepRegionMetrics`) -/

/-- Static WCET and `SysDPolarity`-graded sharing/commitment metrics derived from one `StepRegion`. -/
structure StepRegionMetrics where
  committedCells : Nat
  virtualWires   : Nat
  sharedNodes    : Nat
  controlJoins   : Nat
  loadOps        : Nat
  storeOps       : Nat
  maxWcet        : Nat
  deriving DecidableEq, Repr, Inhabited

namespace StepRegionMetrics

@[expose] def zero : StepRegionMetrics := ⟨0, 0, 0, 0, 0, 0, 0⟩

@[expose] def addPolarity (pol : SysDPolarity) (m : StepRegionMetrics) : StepRegionMetrics :=
  match pol with
  | .pos    => { m with committedCells := m.committedCells + 1, maxWcet := m.maxWcet + 2 }
  | .neg    => { m with virtualWires   := m.virtualWires + 1 }
  | .need   => { m with sharedNodes    := m.sharedNodes + 1,    maxWcet := m.maxWcet + 1 }
  | .coneed => { m with controlJoins   := m.controlJoins + 1,   maxWcet := m.maxWcet + 1 }

@[expose] def mergeMux (a b : StepRegionMetrics) : StepRegionMetrics where
  committedCells := a.committedCells + b.committedCells
  virtualWires   := a.virtualWires + b.virtualWires
  sharedNodes    := a.sharedNodes + b.sharedNodes
  controlJoins   := a.controlJoins + b.controlJoins + 1
  loadOps        := Nat.max a.loadOps b.loadOps
  storeOps       := Nat.max a.storeOps b.storeOps
  maxWcet        := 1 + Nat.max a.maxWcet b.maxWcet

end StepRegionMetrics

/-- Reading (WCET/Polarity): compute worst-case cycle and `SysDPolarity` commitment profile
directly from any `StepRegion` without duplicating the ISA table. -/
@[expose] def stepRegionMetrics {Sig : MachineSig} {EnvReq : Type} :
    StepRegion Sig EnvReq → StepRegionMetrics
  | .letVal pol _ body =>
    StepRegionMetrics.addPolarity pol (stepRegionMetrics body)
  | .letLoad pol _ _ body =>
    let b := StepRegionMetrics.addPolarity pol (stepRegionMetrics body)
    { b with loadOps := b.loadOps + 1, maxWcet := b.maxWcet + 4 }
  | .specCapCheck _ body =>
    let b := stepRegionMetrics body
    { b with maxWcet := b.maxWcet + 1 }
  | .gammaMux _ onTrue onFalse =>
    StepRegionMetrics.mergeMux (stepRegionMetrics onTrue) (stepRegionMetrics onFalse)
  | .commit writes stores baseCost _ =>
    { committedCells := 0
      virtualWires   := 0
      sharedNodes    := 0
      controlJoins   := 0
      loadOps        := 0
      storeOps       := stores.length
      maxWcet        := baseCost + writes.length + stores.length * 4 }

/-! ### 3.2 `symRun_subst` Commutation (`stepTerm_subst_commutes`) -/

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

/-! ### 3.3 `StepRegion` Operational Interpreter & Active-Arm / `SpecCapGate` / Polarity Theorems -/

/-- Outcome of one architectural machine step. -/
inductive IsaStepOutcome (State EnvReq : Type) where
  | next    (s : State)
  | envCall (req : EnvReq) (resumeState : State)
  | halted  (finalState : State) (exitCode : Nat)
  | fault   (code : Nat)
  deriving DecidableEq, Repr

namespace IsaStepOutcome

/-- Functorial state projection (`enc <$> outcome`). -/
@[expose] def mapState {S₁ S₂ E : Type} (f : S₁ → S₂) :
    IsaStepOutcome S₁ E → IsaStepOutcome S₂ E
  | .next s        => .next (f s)
  | .envCall req s => .envCall req (f s)
  | .halted s code => .halted (f s) code
  | .fault code    => .fault code

/-- Map an architectural ISA fault code into the canonical `Aurora.Core.Syntax.TrapReason`. -/
@[expose] def faultCodeToTrapReason (code : Nat) : Aurora.Core.Syntax.TrapReason :=
  if code == faultOutOfMeter then .outOfMeter
  else if code == faultCallDepth then .outOfFuel
  else .capFault

/-- Access projection from an architectural `IsaStepOutcome State EnvReq` into the canonical
`Aurora.Core.Syntax.StepOutcome` carrier given a state encoder `projState` and fallback pre-state
`fallbackSt` for fault outcomes. -/
@[expose] def toCoreStepOutcome {State EnvReq : Type}
    (out : IsaStepOutcome State EnvReq)
    (projState : State → Aurora.Core.Syntax.MachineState)
    (fallbackSt : Aurora.Core.Syntax.MachineState) :
    Aurora.Core.Syntax.StepOutcome (Sum (Option EnvReq) Nat) :=
  match out with
  | .next s        => .ok (.inl none) (projState s)
  | .envCall req s => .ok (.inl (some req)) (projState s)
  | .halted s code => .ok (.inr code) (projState s)
  | .fault code    => .trapped (faultCodeToTrapReason code) fallbackSt

theorem toCoreStepOutcome_next {State EnvReq : Type} (s : State)
    (projState : State → Aurora.Core.Syntax.MachineState)
    (fallbackSt : Aurora.Core.Syntax.MachineState) :
    (IsaStepOutcome.next (EnvReq := EnvReq) s).toCoreStepOutcome projState fallbackSt =
      .ok (.inl none) (projState s) := rfl

theorem toCoreStepOutcome_fault {State EnvReq : Type} (code : Nat)
    (projState : State → Aurora.Core.Syntax.MachineState)
    (fallbackSt : Aurora.Core.Syntax.MachineState) :
    (IsaStepOutcome.fault (State := State) (EnvReq := EnvReq) code).toCoreStepOutcome
        projState fallbackSt =
      .trapped (faultCodeToTrapReason code) fallbackSt := rfl

end IsaStepOutcome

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

/-- A later store sees the preceding store's memory. Stop at the first fault.
The final store needs no replay. Signatures without page tables skip this traversal. -/
@[expose] def storeWalks {Sig : MachineSig} (probe : Sig.StoreOp → Sig.Mem → Sig.Addr → List Sig.Addr)
    (v : Sig.Val) (env : List Sig.Word) (mem : Sig.Mem) :
    List (Sig.StoreOp × StepTerm Sig × StepTerm Sig) → List Sig.Addr
  | [] => []
  | (op, addr, rhs) :: rest =>
    let a := Sig.addrOfWord (evalTerm v env addr)
    let reads := probe op mem a
    if rest.isEmpty then reads else
      match Sig.evalStore op mem a (evalTerm v env rhs) with
      | none => reads
      | some (m, _, _) => reads ++ storeWalks probe v env m rest

@[expose] def commitPtes {Sig : MachineSig} (v : Sig.Val) (env : List Sig.Word)
    (stores : List (Sig.StoreOp × StepTerm Sig × StepTerm Sig)) : List Sig.Addr :=
  match Sig.storePtes with
  | none => []
  | some probe => storeWalks probe v env v.mem stores

/-- Evaluate a `StepRegion` accumulating `env`, reversed memory accesses `revSpans` in $O(1)$ amortized
per span, meter cost, DOIT status, and `SysDPolarity`-charged committed trace cells. -/
@[expose] def evalStepRegionAux {Sig : MachineSig} {EnvReq : Type}
    (v : Sig.Val) (env : List Sig.Word)
    (revSpans : List (Sig.Addr × Nat)) (accCost accCommits : Nat) (accDoit : Bool) :
    StepRegion Sig EnvReq → optParam (List Sig.Addr) [] → IsaStepOutcome Sig.Val EnvReq × IsaStepObs Sig.Addr
  | .letVal pol rhs body, revPtes =>
    let val := evalTerm v env rhs
    evalStepRegionAux v (val :: env) revSpans accCost
      (accCommits + polarityCommitCost pol) (accDoit && termDoitSafe rhs) body revPtes
  | .letLoad pol lop addrT body, revPtes =>
    let a := Sig.addrOfWord (evalTerm v env addrT)
    let ctx := Sig.bindLoad lop
    let dAddr := if ctx.isSome then false else accDoit && termDoitSafe addrT
    let lop := match ctx with
      | none => lop
      | some bindArgs => bindArgs v.regs v.meter
    let cNext := accCommits + polarityCommitCost pol
    let ptes := prependRev (Sig.loadPtes lop v.mem a) revPtes
    match Sig.evalLoad lop v.mem a with
    | none =>
      (.fault faultMemAccess,
        { pc := v.pc, memAccesses := revSpans.reverse, stepCycles := accCost,
          isDoitSafe := dAddr, specCapSafe := true, committedCells := cNext, pteReads := ptes.reverse })
    | some (loaded, spans, lCost) =>
      evalStepRegionAux v (loaded :: env) (prependRev spans revSpans)
        (accCost + lCost) cNext dAddr body ptes
  | .specCapCheck guard body, revPtes =>
    let dGuard := accDoit && predDoitSafe guard
    if evalPred v env guard then
      evalStepRegionAux v env revSpans accCost accCommits dGuard body revPtes
    else
      (.fault faultSpecCap,
        { pc := v.pc, memAccesses := revSpans.reverse, stepCycles := accCost,
          isDoitSafe := dGuard, specCapSafe := false, committedCells := accCommits, pteReads := revPtes.reverse })
  | .gammaMux guard onTrue onFalse, revPtes =>
    let dGuard := accDoit && predDoitSafe guard
    if evalPred v env guard then
      evalStepRegionAux v env revSpans accCost accCommits dGuard onTrue revPtes
    else
      evalStepRegionAux v env revSpans accCost accCommits dGuard onFalse revPtes
  | .commit writes stores baseCost next, revPtes =>
    let evaledWrites : List (Sig.Reg × Sig.Word) :=
      writes.map fun p => (p.1, evalTerm v env p.2)
    let writesDoit : Bool := writes.all fun p => termDoitSafe p.2
    let reads := revPtes.reverse ++ commitPtes v env stores
    match evalCommitStores v env v.mem stores with
    | none =>
      (.fault faultMemAccess,
        { pc := v.pc, memAccesses := revSpans.reverse, stepCycles := accCost,
          isDoitSafe := accDoit && writesDoit, specCapSafe := true, committedCells := accCommits, pteReads := reads })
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
            { pc := v.pc, memAccesses := allSpans, stepCycles := totalCost, writeCount := storeSpans.length,
              isDoitSafe := dCommit && termDoitSafe target,
              specCapSafe := true, committedCells := accCommits, pteReads := reads })
        | .envCall req retPc =>
          let pc' := Sig.addrOfWord (evalTerm v env retPc)
          let v' : Sig.Val := { pc := pc', regs := regs', mem := mem', meter := meter' }
          (.envCall req v',
            { pc := v.pc, memAccesses := allSpans, stepCycles := totalCost, writeCount := storeSpans.length,
              isDoitSafe := dCommit && termDoitSafe retPc,
              specCapSafe := true, committedCells := accCommits, pteReads := reads })
        | .halt code =>
          let v' : Sig.Val := { pc := v.pc, regs := regs', mem := mem', meter := meter' }
          (.halted v' code,
            { pc := v.pc, memAccesses := allSpans, stepCycles := totalCost, writeCount := storeSpans.length,
              isDoitSafe := dCommit, specCapSafe := true, committedCells := accCommits, pteReads := reads })
        | .haltWord code toNat =>
          let v' : Sig.Val := { pc := v.pc, regs := regs', mem := mem', meter := meter' }
          (.halted v' (toNat (evalTerm v env code)),
            { pc := v.pc, memAccesses := allSpans, stepCycles := totalCost, writeCount := storeSpans.length,
              isDoitSafe := dCommit && termDoitSafe code, specCapSafe := true,
              committedCells := accCommits, pteReads := reads })
        | .fault code =>
          (.fault code,
            { pc := v.pc, memAccesses := allSpans, stepCycles := totalCost, writeCount := storeSpans.length,
              isDoitSafe := dCommit, specCapSafe := true, committedCells := accCommits, pteReads := reads })
      else
        (.fault faultOutOfMeter,
          { pc := v.pc, memAccesses := allSpans, stepCycles := totalCost, writeCount := storeSpans.length,
            isDoitSafe := dCommit, specCapSafe := true, committedCells := accCommits, pteReads := reads })

/-- Top-level 1-step interpreter of an RVSDG `StepRegion`. -/
@[expose] def evalStepRegion {Sig : MachineSig} {EnvReq : Type}
    (reg : StepRegion Sig EnvReq) (v : Sig.Val) :
    IsaStepOutcome Sig.Val EnvReq × IsaStepObs Sig.Addr :=
  evalStepRegionAux v [] [] 0 0 true reg

/-- **`SysDPolarity` Positive vs. Negative Commitment Theorem (`sysDPolarity_pos_commits_neg_zero`):**
Binding an expression at `.pos` commits exactly `1` trace cell in both `stepRegionMetrics` and
`IsaStepObs`, whereas binding the identical expression at `.neg` commits `0` trace cells and records
`1` virtual wire. -/
theorem sysDPolarity_pos_commits_neg_zero {Sig : MachineSig} {EnvReq : Type}
    (rhs : StepTerm Sig) (v : Sig.Val) :
    let posReg : StepRegion Sig EnvReq := .letVal .pos rhs (.commit [] [] 0 (.jump .pc))
    let negReg : StepRegion Sig EnvReq := .letVal .neg rhs (.commit [] [] 0 (.jump .pc))
    (stepRegionMetrics posReg).committedCells = 1 ∧
    (stepRegionMetrics negReg).committedCells = 0 ∧
    (stepRegionMetrics negReg).virtualWires = 1 ∧
    (evalStepRegion posReg v).2.committedCells = 1 ∧
    (evalStepRegion negReg v).2.committedCells = 0 := by
  have hLe : decide (0 ≤ v.meter) = true := decide_eq_true (Nat.zero_le v.meter)
  dsimp only [stepRegionMetrics, StepRegionMetrics.addPolarity, evalStepRegion,
    evalStepRegionAux, evalCommitStores, polarityCommitCost, Nat.zero_add]
  rw [hLe]
  simp only [↓reduceIte, and_self]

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

/-! ## 4. `Machine` & `Table M Sig` + Reading (a): Stage-2 Residualizer -/

/-- Reference operational machine interface (`Sail` step, `Svm.step`, `Jaune` frame, `IsaCt` step). -/
structure Machine where
  State   : Type
  Op      : Type
  EnvReq  : Type
  fetch   : State → Option Op
  step    : State → IsaStepOutcome State EnvReq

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

/-- Evaluate a `ResidualBlock` over `Sig.Val`, checking PC continuity at every step and collecting `IsaStepObs`. -/
@[expose] def evalResidualSteps {Sig : MachineSig} {EnvReq : Type} :
    List (Sig.Addr × StepRegion Sig EnvReq) → Sig.Val → Option (Sig.Val × List (IsaStepObs Sig.Addr))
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

/-- Disjointness of explicit data accesses in `tr` from `protectedSpan`, independent of implicit PTE reads
(e.g. `Aul4.pteSpanFootprint` or self-modifying code frames). -/
@[expose] def AccessesDisjointFrom {Addr : Type}
    (protectedSpan : Addr → Nat → Prop) (tr : List (IsaStepObs Addr)) : Prop :=
  ∀ obs, obs ∈ tr → ∀ span, span ∈ obs.memAccesses → ¬ protectedSpan span.1 span.2

theorem overlapping_store_is_not_disjoint :
    ¬ AccessesDisjointFrom (fun a n => a < 0x22008 ∧ 0x22000 < a+n)
      [{ IsaStepObs.silent 0 with memAccesses := [(0x21ffc, 8)], writeCount := 1 }] ∧
    ¬ AccessesDisjointFrom (fun a n => a < 0x22008 ∧ 0x22000 < a+n)
      [{ IsaStepObs.silent 0 with memAccesses := [(0x22004, 8)], writeCount := 1 }] := by
  constructor <;> intro h <;> exact h _ (.head _) _ (.head _) (by decide)

private theorem residualize_steps_sound {M : Machine} {Sig : MachineSig}
    (T : Table M Sig) (img : StaticImage Sig.Addr M.Op) :
    (pcs : List Sig.Addr) →
    (steps : List (Sig.Addr × StepRegion Sig M.EnvReq)) →
    residualize T img pcs = some { steps := steps } →
    ∀ (s₀ : M.State) (vFinal : Sig.Val) (tr : List (IsaStepObs Sig.Addr)),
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
    (s₀ : M.State) (vFinal : Sig.Val) (tr : List (IsaStepObs Sig.Addr))
    (hImm : CodeImmutableAlong T img pcs.length s₀)
    (hEval : evalResidualSteps R.steps (T.enc s₀) = some (vFinal, tr)) :
    ∃ sFinal : M.State,
      runMachineSteps M pcs.length s₀ = some sFinal ∧
      T.enc sFinal = vFinal ∧
      tr.length = pcs.length :=
  residualize_steps_sound T img pcs R.steps hRes s₀ vFinal tr hImm hEval

open Aurora.Core.Syntax (stdAlgSig BindEntry UnusedCtx SplitCtx DeltaVar)

/-- Canonical persistent `.omega`-graded 64-bit word context entry in `Aurora.Core.Syntax`. -/
abbrev omegaWordEntry : BindEntry stdAlgSig :=
  ⟨.word 64, .omega, .pub⟩

/-- Length-`n` `.omega`-graded 64-bit word context for straight-line lowered `StepRegion`s. -/
abbrev omegaCtx : Nat → List (BindEntry stdAlgSig)
  | 0 => []
  | n + 1 => omegaWordEntry :: omegaCtx n

/-- Canonical weakening witness dropping all `.omega`-graded slots. -/
@[expose] def unusedOmegaCtx : (n : Nat) → UnusedCtx (omegaCtx n)
  | 0 => .nil
  | n + 1 => .cons rfl (unusedOmegaCtx n)

/-- Canonical duplicating split `omegaCtx n ↝ omegaCtx n ⋈ omegaCtx n`. -/
@[expose] def splitOmegaCtx : (n : Nat) → SplitCtx (omegaCtx n) (omegaCtx n) (omegaCtx n)
  | 0 => .nil
  | n + 1 => .cons (by decide) (by decide) (splitOmegaCtx n)

/-- Look up de Bruijn index `idx < n` inside `omegaCtx n`. -/
@[expose] def deltaVarOmega : (n idx : Nat) → idx < n → DeltaVar (omegaCtx n) (.word 64) .pub
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => .here rfl rfl (unusedOmegaCtx _)
  | n + 1, idx + 1, h => .there rfl (deltaVarOmega n idx (Nat.lt_of_succ_lt_succ h))

/-- The duplicating split hands the whole environment to both sides. -/
theorem splitOmegaCtx_env :
    (n : Nat) → (δ : Aurora.Core.Syntax.DeltaEnv (omegaCtx n)) →
    Aurora.Core.Syntax.splitDeltaEnv (splitOmegaCtx n) δ = (δ, δ)
  | 0, .nil => rfl
  | n + 1, .cons v rest => by
    have ih := splitOmegaCtx_env n rest
    change (let (v₁, v₂) :=
              @Aurora.Core.Syntax.splitEntryVal stdAlgSig (.word 64) .omega .omega .omega .pub
                (by decide) (by decide) v
            let (e₁, e₂) := Aurora.Core.Syntax.splitDeltaEnv (splitOmegaCtx n) rest
            (Aurora.Core.Syntax.DeltaEnv.cons v₁ e₁, Aurora.Core.Syntax.DeltaEnv.cons v₂ e₂)) =
      (Aurora.Core.Syntax.DeltaEnv.cons v rest, Aurora.Core.Syntax.DeltaEnv.cons v rest)
    rw [ih]
    rfl

/-- Project the low 192 bits of a 256-bit EVM word into `Aurora.Core.Syntax.GF2_192`. -/
@[expose] def word256ToGf192 (w : BitVec 256) : Aurora.Core.Syntax.GF2_192 where
  c0 := ⟨w.extractLsb' 0 64⟩
  c1 := ⟨w.extractLsb' 64 64⟩
  c2 := ⟨w.extractLsb' 128 64⟩

/-- Embed an `Aurora.Core.Syntax.GF2_192` element into the low 192 bits of a `BitVec 256`. -/
@[expose] def gf192ToWord256 (x : Aurora.Core.Syntax.GF2_192) : BitVec 256 :=
  BitVec.ofNat 256
    (x.c0.val.toNat + x.c1.val.toNat * (2 ^ 64) + x.c2.val.toNat * (2 ^ 128))

end Aurora.Lift
end
