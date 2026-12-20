module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Kernel.SoonSlot
public import Aurora.OS.Kernel.BeltAndDigest
public import Aurora.Core.JudgeSpec

public section
namespace Aurora.OS

open Aurora.Core
open Aurora.Core.Umem
open Aurora.Core.Syntax
open Aurora.Core.Judge

/-! ### Observable State Projection (`ObsProj`), `FloorLiveCert`, `ParetoRatchetCert`, & Generalized `ratchetCostJudgeSpec` -/

/-- Observable machine state projection (`pc`, `regs`, `mem`, `transcript`), deliberately
excluding internal execution meter counters so cost-reducing optimizations inhabit ratchet certs
while still preventing register/memory/transcript spoofing. -/
structure ObsState where
  pc         : BitVec 64
  regs       : Nat → BitVec 64
  mem        : Nat → BitVec 64 → BitVec 64
  transcript : List UInt64

/-- Project `MachineState` onto its observable `ObsState` footprint (`ObsProj`). -/
@[expose] def obsProj (st : MachineState) : ObsState :=
  { pc := st.pc, regs := st.regs, mem := st.mem, transcript := st.transcript }

/-- Fully parameterized unspoofable `UpgradeBundle` over `(Sig, Φ, Δ, pIn, pOut, retTy, sec)`:
operational execution (`bundleExec`), dynamic/static cost (`dynamicCostProfile`, `bundleMeasure`),
and structural 256-bit digest (`termStructuralDigest`) all fold over the **exact same term**. -/
structure UpgradeBundle (Sig : AlgSig) (Φ : List (Ty Sig × SecrecyLabel))
    (Δ : List (BindEntry Sig)) (pIn pOut : Nat) (retTy : Ty Sig) (sec : SecrecyLabel) where
  codeDigest : Digest256
  term       : Term Sig Φ Δ pIn pOut retTy sec

/-- Operational transition semantics of an `UpgradeBundle` IS `evalSem` of `bundle.term`. -/
@[expose] def bundleExec {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    (b : UpgradeBundle Sig Φ Δ pIn pOut retTy sec)
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) :
    StepOutcome retTy.denote × StepObs :=
  evalSem φ δ st b.term

/-- Composite resource measure of an `UpgradeBundle` computed directly from `bundle.term`. -/
@[expose] def bundleMeasure {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    (w : CostWeights) (b : UpgradeBundle Sig Φ Δ pIn pOut retTy sec) : Nat :=
  let dp := dynamicCostProfile b.term
  let cm := costStaticCircuit b.term
  w.wWcet * dp.wcetSteps +
  w.wCells * cm.committedCells +
  w.wDegree * cm.maxDegree +
  w.wLookups * cm.lookupPorts +
  w.wBridgeCuts * cm.bridgeCuts

/-- **Genesis Unilateral-Exit Floor Liveness Certificate (`FloorLiveCert`):**
Certifies that `b` both preserves `FloorInv` on every terminating execution AND keeps the
genesis unilateral exit action `(exitPhi, exitDelta, exitState)` callable and value-preserving
(returning `exitValue` with observable post-state `exitObs`). -/
structure FloorLiveCert {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    (FloorInv : retTy.denote → ObsState → Prop)
    (b : UpgradeBundle Sig Φ Δ pIn pOut retTy sec) where
  exitPhi         : PhiEnv Φ
  exitDelta       : DeltaEnv Δ
  exitState       : MachineState
  exitValue       : retTy.denote
  exitObs         : ObsState
  floor_preserved : ∀ φ δ st v st' obs,
                      bundleExec b φ δ st = (.ok v st', obs) →
                      FloorInv v (obsProj st')
  exit_callable   : ∃ stExit' obsExit,
                      bundleExec b exitPhi exitDelta exitState = (.ok exitValue stExit', obsExit) ∧
                      obsProj stExit' = exitObs

/-- **Pareto Real-Time Bidirectional Ratchet Certificate (`ParetoRatchetCert`):**
Upgrades `oldB ↝ newB` strictly when:
1. Composite cost strictly drops (`0 < requiredDrop`, `bundleMeasure newB + requiredDrop ≤ bundleMeasure oldB`);
2. Real-time Pareto safety holds (`wcetSteps` and `memAccesses` NEVER increase);
3. Bidirectional simulation matches return value AND observable projection `obsProj st'`
   (excluding internal meter counters so genuine optimizations inhabit the cert!). -/
structure ParetoRatchetCert {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    (FloorInv : retTy.denote → ObsState → Prop)
    (oldB newB : UpgradeBundle Sig Φ Δ pIn pOut retTy sec) where
  requiredDrop  : Nat
  drop_pos      : 0 < requiredDrop
  cost_strict   : bundleMeasure canonicalCostWeights newB + requiredDrop ≤
                    bundleMeasure canonicalCostWeights oldB
  wcet_noninc   : (dynamicCostProfile newB.term).wcetSteps ≤
                    (dynamicCostProfile oldB.term).wcetSteps
  mem_noninc    : (dynamicCostProfile newB.term).memAccesses ≤
                    (dynamicCostProfile oldB.term).memAccesses
  forward_sim   : ∀ φ δ st v stNew obsNew,
                    bundleExec newB φ δ st = (.ok v stNew, obsNew) →
                    ∃ stOld obsOld, bundleExec oldB φ δ st = (.ok v stOld, obsOld) ∧
                      obsProj stNew = obsProj stOld
  backward_live : ∀ φ δ st v stOld obsOld,
                    bundleExec oldB φ δ st = (.ok v stOld, obsOld) →
                    ∃ stNew obsNew, bundleExec newB φ δ st = (.ok v stNew, obsNew) ∧
                      obsProj stNew = obsProj stOld
  floor_sound   : ∀ φ δ st v stOld obsOld,
                    bundleExec oldB φ δ st = (.ok v stOld, obsOld) →
                    FloorInv v (obsProj stOld)

/-- Transport a genesis `FloorLiveCert` across any `ParetoRatchetCert`, preserving the exact
unilateral exit input, return value, observable post-state, and `FloorInv`. -/
@[expose] def transportFloorLiveCert {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    {FloorInv : retTy.denote → ObsState → Prop}
    {oldB newB : UpgradeBundle Sig Φ Δ pIn pOut retTy sec}
    (cert : ParetoRatchetCert FloorInv oldB newB)
    (fl : FloorLiveCert FloorInv oldB) : FloorLiveCert FloorInv newB where
  exitPhi         := fl.exitPhi
  exitDelta       := fl.exitDelta
  exitState       := fl.exitState
  exitValue       := fl.exitValue
  exitObs         := fl.exitObs
  floor_preserved := by
    intro φ δ st v stNew obsNew hNew
    obtain ⟨stOld, obsOld, hOld, hObs⟩ := cert.forward_sim φ δ st v stNew obsNew hNew
    rw [hObs]
    exact cert.floor_sound φ δ st v stOld obsOld hOld
  exit_callable   := by
    obtain ⟨stExitOld, obsExitOld, hOld, hObsOld⟩ := fl.exit_callable
    obtain ⟨stExitNew, obsExitNew, hNew, hObsNew⟩ :=
      cert.backward_live fl.exitPhi fl.exitDelta fl.exitState fl.exitValue stExitOld obsExitOld hOld
    exact ⟨stExitNew, obsExitNew, hNew, hObsNew.trans hObsOld⟩

/-- **Pareto Ratchet Semantic Sandwich (`pareto_ratchet_sandwiches_semantics`):**
Every `ParetoRatchetCert` strictly lowers `bundleMeasure`, never increases `wcetSteps` or
`memAccesses`, preserves bidirectional `obsProj` reachability, and preserves `FloorInv`. -/
theorem pareto_ratchet_sandwiches_semantics
    {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    {FloorInv : retTy.denote → ObsState → Prop}
    {oldB newB : UpgradeBundle Sig Φ Δ pIn pOut retTy sec}
    (cert : ParetoRatchetCert FloorInv oldB newB)
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) :
    bundleMeasure canonicalCostWeights newB < bundleMeasure canonicalCostWeights oldB ∧
    (dynamicCostProfile newB.term).wcetSteps ≤ (dynamicCostProfile oldB.term).wcetSteps ∧
    (dynamicCostProfile newB.term).memAccesses ≤ (dynamicCostProfile oldB.term).memAccesses ∧
    (∀ v obsSt,
      (∃ stNew obsNew, bundleExec newB φ δ st = (.ok v stNew, obsNew) ∧ obsProj stNew = obsSt) ↔
      (∃ stOld obsOld, bundleExec oldB φ δ st = (.ok v stOld, obsOld) ∧ obsProj stOld = obsSt)) ∧
    (∀ v stNew obsNew, bundleExec newB φ δ st = (.ok v stNew, obsNew) → FloorInv v (obsProj stNew)) := by
  refine ⟨by have := cert.drop_pos; have := cert.cost_strict; omega,
    cert.wcet_noninc, cert.mem_noninc, ?_, ?_⟩
  · intro v obsSt
    constructor
    · rintro ⟨stNew, obsNew, hNew, hEq⟩
      obtain ⟨stOld, obsOld, hOld, hSim⟩ := cert.forward_sim φ δ st v stNew obsNew hNew
      exact ⟨stOld, obsOld, hOld, hSim.symm.trans hEq⟩
    · rintro ⟨stOld, obsOld, hOld, hEq⟩
      obtain ⟨stNew, obsNew, hNew, hSim⟩ := cert.backward_live φ δ st v stOld obsOld hOld
      exact ⟨stNew, obsNew, hNew, hSim.trans hEq⟩
  · intro v stNew obsNew hNew
    obtain ⟨stOld, obsOld, hOld, hSim⟩ := cert.forward_sim φ δ st v stNew obsNew hNew
    rw [hSim]
    exact cert.floor_sound φ δ st v stOld obsOld hOld

/-- **Empty-Bundle Cost-Spoofing Refutation (`empty_bundle_spoof_refused`):**
Because `obsProj` preserves register/memory/transcript effects and `bundleExec` IS `evalSem`,
replacing a stateful bundle `oldB` that writes register `0 ← 42` with a cheap constant `.ret`
bundle `spoofB` makes `ParetoRatchetCert` literally uninhabited (`False`). -/
theorem empty_bundle_spoof_refused :
    let d0 : Digest256 := ⟨1, 0, 0, 0⟩
    let d1 : Digest256 := ⟨2, 0, 0, 0⟩
    let oldTerm : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
      .parCommit .nil .nil
        (.cons 0 .nil (.litWord (42 : BitVec 64) .nil) (.nil .nil))
        none (fun _ => .nil)
        (.readReg 0 .lin ⟨by decide, by decide⟩
          (.ret (Nat.le_refl 0) (.deltaVar (.here rfl rfl .nil))))
    let spoofTerm : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
      .ret (Nat.le_refl 0) (.litWord (42 : BitVec 64) .nil)
    let oldB : UpgradeBundle stdAlgSig [] [] 0 0 (.word 64) .pub := ⟨d0, oldTerm⟩
    let spoofB : UpgradeBundle stdAlgSig [] [] 0 0 (.word 64) .pub := ⟨d1, spoofTerm⟩
    (ParetoRatchetCert (fun _ _ => True) oldB spoofB) → False := by
  intro d0 d1 oldTerm spoofTerm oldB spoofB cert
  let st0 : MachineState :=
    { pc := 0, regs := fun _ => 0, mem := fun _ _ => 0,
      transcript := [], sponge := defaultSponge, squeezeCursor := 0, meter := 8 }
  have hSpoof : bundleExec spoofB .nil .nil st0 = (.ok (42 : BitVec 64) st0, StepObs.empty) := rfl
  obtain ⟨stOld, obsOld, hOld, hObs⟩ :=
    cert.forward_sim .nil .nil st0 (42 : BitVec 64) st0 StepObs.empty hSpoof
  have hOldActual : (match (bundleExec oldB .nil .nil st0).1 with
      | .ok _ stAfter => stAfter.regs 0
      | .trapped _ _ => 0) = (42 : BitVec 64) := rfl
  rw [hOld] at hOldActual
  dsimp only at hOldActual
  have hRegEq : st0.regs 0 = stOld.regs 0 := congrArg (fun o => o.regs 0) hObs
  rw [hOldActual] at hRegEq
  dsimp [st0] at hRegEq
  have hNe : (0 : BitVec 64) ≠ (42 : BitVec 64) := by decide
  exact hNe hRegEq

/-- Multi-step Pareto ratchet upgrade chain `RatchetChain FloorInv b₀ bₖ`. -/
inductive RatchetChain {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    (FloorInv : retTy.denote → ObsState → Prop) :
    UpgradeBundle Sig Φ Δ pIn pOut retTy sec → UpgradeBundle Sig Φ Δ pIn pOut retTy sec → Type where
  | refl (b : UpgradeBundle Sig Φ Δ pIn pOut retTy sec) : RatchetChain FloorInv b b
  | step {b₀ b₁ b₂ : UpgradeBundle Sig Φ Δ pIn pOut retTy sec}
      (prev : RatchetChain FloorInv b₀ b₁)
      (cert : ParetoRatchetCert FloorInv b₁ b₂) :
      RatchetChain FloorInv b₀ b₂

@[expose] def totalChainDrop {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    {FloorInv : retTy.denote → ObsState → Prop}
    {b₀ bₖ : UpgradeBundle Sig Φ Δ pIn pOut retTy sec} :
    RatchetChain FloorInv b₀ bₖ → Nat
  | .refl _ => 0
  | .step prev cert => totalChainDrop prev + cert.requiredDrop

/-- Transport `FloorLiveCert` inductively across an entire `RatchetChain`. -/
@[expose] def transportChainFloorLive {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    {FloorInv : retTy.denote → ObsState → Prop}
    {b₀ bₖ : UpgradeBundle Sig Φ Δ pIn pOut retTy sec}
    (chain : RatchetChain FloorInv b₀ bₖ) (fl₀ : FloorLiveCert FloorInv b₀) :
    FloorLiveCert FloorInv bₖ :=
  match chain with
  | .refl _ => fl₀
  | .step prev cert => transportFloorLiveCert cert (transportChainFloorLive prev fl₀)

/-- **Multi-Turn Ratchet Trace Soundness & Genesis Floor Liveness
(`ratchet_chain_preserves_floor_and_drops_cost`):**
Across any sequence of live Pareto `RatchetGate` upgrades `b₀ ↝* bₖ`:
1. Cumulative composite cost drops by at least `totalChainDrop chain`;
2. Real-time Pareto WCET and memory-access bounds never increase (`bₖ ≤ b₀`);
3. Observable input-output semantics (`obsProj`) remain bidirectionally equivalent to `b₀`;
4. Any genesis `FloorLiveCert` unilateral exit action on `b₀` remains callable, value-preserving,
   and `FloorInv`-sound on `bₖ`. -/
theorem ratchet_chain_preserves_floor_and_drops_cost
    {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    {FloorInv : retTy.denote → ObsState → Prop}
    {b₀ bₖ : UpgradeBundle Sig Φ Δ pIn pOut retTy sec}
    (chain : RatchetChain FloorInv b₀ bₖ)
    (fl₀ : FloorLiveCert FloorInv b₀) :
    bundleMeasure canonicalCostWeights bₖ + totalChainDrop chain ≤
      bundleMeasure canonicalCostWeights b₀ ∧
    (dynamicCostProfile bₖ.term).wcetSteps ≤ (dynamicCostProfile b₀.term).wcetSteps ∧
    (dynamicCostProfile bₖ.term).memAccesses ≤ (dynamicCostProfile b₀.term).memAccesses ∧
    (∀ φ δ st v obsSt,
      (∃ stK obsK, bundleExec bₖ φ δ st = (.ok v stK, obsK) ∧ obsProj stK = obsSt) ↔
      (∃ st0 obs0, bundleExec b₀ φ δ st = (.ok v st0, obs0) ∧ obsProj st0 = obsSt)) ∧
    (∃ stExitK obsExitK,
      bundleExec bₖ fl₀.exitPhi fl₀.exitDelta fl₀.exitState = (.ok fl₀.exitValue stExitK, obsExitK) ∧
      obsProj stExitK = fl₀.exitObs) := by
  induction chain with
  | refl =>
    exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
      fun _ _ _ _ _ => Iff.rfl, fl₀.exit_callable⟩
  | step prev cert ih =>
    obtain ⟨hCostPrev, hWcetPrev, hMemPrev, hSimPrev, hExitPrev⟩ := ih
    refine ⟨?_, Nat.le_trans cert.wcet_noninc hWcetPrev, Nat.le_trans cert.mem_noninc hMemPrev, ?_, ?_⟩
    · simp only [totalChainDrop]
      have hStep := cert.cost_strict
      omega
    · intro φ δ st v obsSt
      have hStepSim := (pareto_ratchet_sandwiches_semantics cert φ δ st).2.2.2.1 v obsSt
      exact Iff.trans hStepSim (hSimPrev φ δ st v obsSt)
    · obtain ⟨stMid, obsMid, hMid, hObsMid⟩ := hExitPrev
      obtain ⟨stNew, obsNew, hNew, hObsNew⟩ :=
        cert.backward_live fl₀.exitPhi fl₀.exitDelta fl₀.exitState fl₀.exitValue stMid obsMid hMid
      exact ⟨stNew, obsNew, hNew, hObsNew.trans hObsMid⟩

/-- **Explicit Non-`refl` Inhabited `ParetoRatchetCert` & `FloorLiveCert` Witness
(`paretoRatchetCert_nontrivial_witness`):**
Demonstrates a real constant-folding & dead-binding elimination upgrade (`oldTerm` binds `x := 40`
via `letPhi` and computes `x + 2`, `bundleMeasure = 6`, `wcetSteps = 2` ↝ `newTerm` returns `42`
directly, `bundleMeasure = 1`, `wcetSteps = 1`), strictly lowering cost by `5` while preserving
observable semantics and genesis unilateral exit liveness! -/
@[expose] def witnessOldTerm : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
  .letPhi .nil (.ret (Nat.le_refl 0) (.litWord (40 : BitVec 64) .nil))
    (.ret (Nat.le_refl 0)
      (.bvBin .add .nil (.phiVar (.here rfl) .nil) (.litWord (2 : BitVec 64) .nil)))

@[expose] def witnessNewTerm : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
  .ret (Nat.le_refl 0) (.litWord (42 : BitVec 64) .nil)

@[expose] def witnessOldBundle : UpgradeBundle stdAlgSig [] [] 0 0 (.word 64) .pub :=
  ⟨termStructuralDigest witnessOldTerm, witnessOldTerm⟩

@[expose] def witnessNewBundle : UpgradeBundle stdAlgSig [] [] 0 0 (.word 64) .pub :=
  ⟨termStructuralDigest witnessNewTerm, witnessNewTerm⟩

@[expose] def witnessFloorInv (v : (Ty.word (Sig := stdAlgSig) 64).denote) (_ : ObsState) : Prop :=
  v = (42 : BitVec 64)

/-- Closed non-vacuous witness establishing `witnessFloorInv`. -/
theorem witnessFloorInv_closed_witness :
    witnessFloorInv (42 : BitVec 64) ⟨0, fun _ => 0, fun _ _ => 0, []⟩ := rfl

@[expose] def paretoRatchetCert_nontrivial_witness :
    ParetoRatchetCert witnessFloorInv witnessOldBundle witnessNewBundle where
  requiredDrop  := 5
  drop_pos      := by decide
  cost_strict   := by decide
  wcet_noninc   := by decide
  mem_noninc    := by decide
  forward_sim   := by
    intro φ δ st v stNew obsNew hNew
    cases φ; cases δ
    have hNewEq : bundleExec witnessNewBundle .nil .nil st = (.ok (42 : BitVec 64) st, StepObs.empty) := rfl
    rw [hNewEq] at hNew
    injection hNew with hOut _
    injection hOut with hV hSt
    subst hV; subst hSt
    exact ⟨st, StepObs.empty, rfl, rfl⟩
  backward_live := by
    intro φ δ st v stOld obsOld hOld
    cases φ; cases δ
    have hOldEq : bundleExec witnessOldBundle .nil .nil st = (.ok (42 : BitVec 64) st, StepObs.empty) := rfl
    rw [hOldEq] at hOld
    injection hOld with hOut _
    injection hOut with hV hSt
    subst hV; subst hSt
    exact ⟨st, StepObs.empty, rfl, rfl⟩
  floor_sound   := by
    intro φ δ st v stOld obsOld hOld
    cases φ; cases δ
    have hOldEq : bundleExec witnessOldBundle .nil .nil st = (.ok (42 : BitVec 64) st, StepObs.empty) := rfl
    rw [hOldEq] at hOld
    injection hOld with hOut _
    injection hOut with hV _
    exact hV.symm

@[expose] def witnessGenesisFloorLive :
    FloorLiveCert witnessFloorInv witnessOldBundle where
  exitPhi         := .nil
  exitDelta       := .nil
  exitState       := { pc := 0, regs := fun _ => 0, mem := fun _ _ => 0,
                       transcript := [], sponge := defaultSponge, squeezeCursor := 0, meter := 8 }
  exitValue       := (42 : BitVec 64)
  exitObs         := { pc := 0, regs := fun _ => 0, mem := fun _ _ => 0, transcript := [] }
  floor_preserved := by
    intro φ δ st v st' obs hExec
    cases φ; cases δ
    have hEq : bundleExec witnessOldBundle .nil .nil st = (.ok (42 : BitVec 64) st, StepObs.empty) := rfl
    rw [hEq] at hExec
    injection hExec with hOut _
    injection hOut with hV _
    exact hV.symm
  exit_callable   :=
    ⟨{ pc := 0, regs := fun _ => 0, mem := fun _ _ => 0,
       transcript := [], sponge := defaultSponge, squeezeCursor := 0, meter := 8 },
     StepObs.empty, rfl, rfl⟩

/-- Non-`refl` 1-step `RatchetChain` verifying strict cost drop (`6 → 1`) and genesis floor liveness. -/
theorem paretoRatchet_nontrivial_chain_sound :
    let ch : RatchetChain witnessFloorInv witnessOldBundle witnessNewBundle :=
      .step (.refl witnessOldBundle) paretoRatchetCert_nontrivial_witness
    totalChainDrop ch = 5 ∧
    bundleMeasure canonicalCostWeights witnessNewBundle <
      bundleMeasure canonicalCostWeights witnessOldBundle ∧
    (∃ stExitK obsExitK,
      bundleExec witnessNewBundle witnessGenesisFloorLive.exitPhi witnessGenesisFloorLive.exitDelta
        witnessGenesisFloorLive.exitState =
        (.ok witnessGenesisFloorLive.exitValue stExitK, obsExitK) ∧
      obsProj stExitK = witnessGenesisFloorLive.exitObs) := by
  let ch : RatchetChain witnessFloorInv witnessOldBundle witnessNewBundle :=
    .step (.refl witnessOldBundle) paretoRatchetCert_nontrivial_witness
  have hChain := ratchet_chain_preserves_floor_and_drops_cost ch witnessGenesisFloorLive
  exact ⟨rfl, by decide, hChain.2.2.2.2⟩

/-- Claim checked by `ratchetCostJudgeSpec`: `(oldCost, requiredDrop, maxAstNodes, claimedDigest)`. -/
structure RatchetCostClaim where
  oldCost       : Nat
  requiredDrop  : Nat
  maxAstNodes   : Nat
  claimedDigest : Digest256
  deriving DecidableEq, Repr

/-- Diagnostic refusal errors returned by `checkRatchetBundleCost`. -/
inductive RatchetJudgeErr where
  | insufficientBudget
  | astTooLarge
  | forgedCodeDigest
  | claimDigestMismatch
  | baselineMismatch
  | missingCertificate
  | costDropUnmet
  deriving DecidableEq, Repr

private theorem uint64_ne_add_one (x : UInt64) : x ≠ x + 1 := by
  intro hEq
  have hNat := congrArg UInt64.toNat hEq
  rw [UInt64.toNat_add] at hNat
  have hLt : x.toNat < UInt64.size := x.toBitVec.isLt
  have hSize : UInt64.size = 18446744073709551616 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [h1] at hNat
  omega

/-- A submission may arrive without evidence. In that case the gate
returns a diagnostic. Evidence is indexed by both actual bundles. -/
structure RatchetSubmission {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    (FloorInv : retTy.denote → ObsState → Prop)
    (old : UpgradeBundle Sig Φ Δ pIn pOut retTy sec) where
  candidate : UpgradeBundle Sig Φ Δ pIn pOut retTy sec
  evidence : Option (ParetoRatchetCert FloorInv old candidate)

section
variable {Sig : AlgSig} [DigestRegime Sig] {Φ : List (Ty Sig × SecrecyLabel)}
  {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
  {FloorInv : retTy.denote → ObsState → Prop}
  (old : UpgradeBundle Sig Φ Δ pIn pOut retTy sec)

/-- The old bundle and floor policy come from the host. Check the claimed
baseline, candidate code, and certified strict drop at the submission boundary. -/
@[expose] def checkRatchetBundleCost (_ : ExecModel) (budget : Nat)
    (claim : RatchetCostClaim) (sub : RatchetSubmission FloorInv old) :
    JudgeVerdict RatchetJudgeErr :=
  let cand := sub.candidate
  if budget < termNodeCount cand.term then .refused .insufficientBudget
  else if claim.maxAstNodes < termNodeCount cand.term then .refused .astTooLarge
  else if claim.oldCost ≠ bundleMeasure canonicalCostWeights old then .refused .baselineMismatch
  else if digest256Eq cand.codeDigest (termStructuralDigest cand.term) ≠ true then .refused .forgedCodeDigest
  else if digest256Eq cand.codeDigest claim.claimedDigest ≠ true then .refused .claimDigestMismatch
  else match sub.evidence with
    | none => .refused .missingCertificate
    | some cert =>
      if cert.requiredDrop = claim.requiredDrop &&
          decide (bundleMeasure canonicalCostWeights cand + claim.requiredDrop ≤ claim.oldCost)
      then .ok else .refused .costDropUnmet

theorem checkRatchetBundleCost_sound (m : ExecModel) (b : Nat) (cl : RatchetCostClaim)
    (sub : RatchetSubmission FloorInv old) (h : checkRatchetBundleCost old m b cl sub = .ok) :
    cl.oldCost = bundleMeasure canonicalCostWeights old ∧
    termNodeCount sub.candidate.term ≤ cl.maxAstNodes ∧
    sub.candidate.codeDigest = termStructuralDigest sub.candidate.term ∧
    sub.candidate.codeDigest = cl.claimedDigest ∧
    ∃ cert : ParetoRatchetCert FloorInv old sub.candidate,
      sub.evidence = some cert ∧ cert.requiredDrop = cl.requiredDrop ∧
      0 < cl.requiredDrop ∧
      bundleMeasure canonicalCostWeights sub.candidate + cl.requiredDrop ≤
        bundleMeasure canonicalCostWeights old := by
  unfold checkRatchetBundleCost at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hn
  split at h
  · cases h
  rename_i hb
  split at h
  · cases h
  rename_i hd
  split at h
  · cases h
  rename_i hc
  split at h
  · cases h
  rename_i cert he
  split at h
  · rename_i cost
    have drop : cert.requiredDrop = cl.requiredDrop := by simpa using (Bool.and_eq_true_iff.mp cost).1
    refine ⟨Decidable.not_not.mp hb, Nat.le_of_not_lt hn,
      (digest256Eq_eq_true_iff _ _).mp (by simpa using hd),
      (digest256Eq_eq_true_iff _ _).mp (by simpa using hc), cert, he, drop, ?_, ?_⟩
    · rw [← drop]; exact cert.drop_pos
    · rw [← drop]; exact cert.cost_strict
  · cases h

/-- Registration requires an actual certified upgrade, supplying the live
acceptance case required by JudgeSpec for this particular baseline. -/
@[expose] def ratchetCostJudgeSpec
    (good : UpgradeBundle Sig Φ Δ pIn pOut retTy sec)
    (cert : ParetoRatchetCert FloorInv old good)
    (canonical : good.codeDigest = termStructuralDigest good.term) :
    JudgeSpec RatchetCostClaim (RatchetSubmission FloorInv old) RatchetJudgeErr :=
  let nodes := termNodeCount good.term
  let cost := bundleMeasure canonicalCostWeights old
  let cl : RatchetCostClaim := ⟨cost, cert.requiredDrop, nodes, good.codeDigest⟩
  let sub : RatchetSubmission FloorInv old := ⟨good, some cert⟩
  have ok : checkRatchetBundleCost old .kernelOnly nodes cl sub = .ok := by
    simp [checkRatchetBundleCost, cl, sub, nodes, cost, digest256Eq_eq_true_iff,
      canonical, cert.cost_strict]
  { check := checkRatchetBundleCost old
    Meaning := fun c =>
      c.oldCost = bundleMeasure canonicalCostWeights old ∧
      ∃ cand : UpgradeBundle Sig Φ Δ pIn pOut retTy sec,
        termNodeCount cand.term ≤ c.maxAstNodes ∧
        cand.codeDigest = termStructuralDigest cand.term ∧ cand.codeDigest = c.claimedDigest ∧
        ∃ proof : ParetoRatchetCert FloorInv old cand, proof.requiredDrop = c.requiredDrop ∧
          0 < c.requiredDrop ∧ bundleMeasure canonicalCostWeights cand + c.requiredDrop ≤ c.oldCost
    sound := by
      intro m b c s h
      obtain ⟨ho, hn, hd, hc, pr, _, he, hp, hcost⟩ := checkRatchetBundleCost_sound old m b c s h
      exact ⟨ho, s.candidate, hn, hd, hc, pr, he, hp, ho.symm ▸ hcost⟩
    mono_budget := by
      intro m b₁ b₂ c s hle h
      unfold checkRatchetBundleCost at h ⊢
      dsimp only at h ⊢
      split at h
      · cases h
      · exact (ite_eq_right (show ¬ b₂ < termNodeCount s.candidate.term by omega)).trans h
    mono_trust := fun _ _ _ _ _ _ h => h
    bindsClaim := by
      let bad := { cl with oldCost := cost + 1 }
      refine ⟨cl, bad, sub, ?_, ⟨.kernelOnly, nodes, ok⟩, ?_⟩
      · intro e
        exact Nat.ne_of_lt (Nat.lt_succ_self cost) (congrArg RatchetCostClaim.oldCost e)
      · intro m b h
        exact Nat.succ_ne_self cost (checkRatchetBundleCost_sound old m b bad sub h).1
    inhabited_good := ⟨.kernelOnly, nodes, cl, sub, ok⟩
    planted_bad := by
      refine ⟨.kernelOnly, 0, cl, sub, .insufficientBudget, ?_⟩
      have hPos : 0 < termNodeCount good.term := termNodeCount_pos good.term
      simp only [checkRatchetBundleCost, sub, hPos, ↓reduceIte] }

end

theorem ratchetCostJudge_rejects_inflated_baseline :
    checkRatchetBundleCost witnessOldBundle .kernelOnly 10
      ⟨1000000000, 5, 10, witnessNewBundle.codeDigest⟩
      (FloorInv := witnessFloorInv) ⟨witnessNewBundle, none⟩ = .refused .baselineMismatch := rfl

theorem ratchetCostJudge_rejects_uncertified :
    checkRatchetBundleCost witnessOldBundle .kernelOnly 10
      ⟨bundleMeasure canonicalCostWeights witnessOldBundle, 5, 10, witnessNewBundle.codeDigest⟩
      (FloorInv := witnessFloorInv) ⟨witnessNewBundle, none⟩ = .refused .missingCertificate := by
  have hn : ¬10 < termNodeCount witnessNewTerm := by decide
  simp [checkRatchetBundleCost, hn, digest256Eq_eq_true_iff, witnessNewBundle]

theorem ratchetCostJudge_accepts_certified :
    checkRatchetBundleCost witnessOldBundle .kernelOnly 10
      ⟨bundleMeasure canonicalCostWeights witnessOldBundle, 5, 10, witnessNewBundle.codeDigest⟩
      ⟨witnessNewBundle, some paretoRatchetCert_nontrivial_witness⟩ = .ok := by
  have hn : ¬10 < termNodeCount witnessNewTerm := by decide
  have hc : bundleMeasure canonicalCostWeights witnessNewBundle + 5 ≤ bundleMeasure canonicalCostWeights witnessOldBundle := paretoRatchetCert_nontrivial_witness.cost_strict
  have hd : witnessNewBundle.codeDigest = termStructuralDigest witnessNewBundle.term := rfl
  have he : paretoRatchetCert_nontrivial_witness.requiredDrop = 5 := rfl
  change ¬10 < termNodeCount witnessNewBundle.term at hn
  simp [checkRatchetBundleCost, hn, hd, digest256Eq_eq_true_iff, he, hc]

/-- **Forged-Digest Refusal Witness (`ratchetCostJudge_rejects_forged_digest`):**
A bundle whose declared `codeDigest` does not match the computed `termStructuralDigest cand.term`
is unconditionally refused with `.refused .forgedCodeDigest`. -/
theorem ratchetCostJudge_rejects_forged_digest :
    let t := witnessNewTerm
    let actualDig := termStructuralDigest t
    let forgedDig : Digest256 := { actualDig with w0 := actualDig.w0 + 1 }
    let cand : UpgradeBundle stdAlgSig [] [] 0 0 (.word 64) .pub := ⟨forgedDig, t⟩
    let claim : RatchetCostClaim := ⟨bundleMeasure canonicalCostWeights witnessOldBundle, 5, 10, forgedDig⟩
    checkRatchetBundleCost witnessOldBundle .kernelOnly 10 claim
      (FloorInv := witnessFloorInv) ⟨cand, none⟩ = .refused .forgedCodeDigest := by
  intro t actualDig forgedDig cand claim
  have bump (d : Digest256) : digest256Eq { d with w0 := d.w0 + 1 } d = false := by
    cases h : digest256Eq { d with w0 := d.w0 + 1 } d with
    | false => rfl
    | true =>
      have he := (digest256Eq_eq_true_iff _ _).mp h
      have hw : d.w0 = d.w0 + 1 := congrArg Aurora.Prelude.Hash256.w0 he.symm
      exact absurd hw (uint64_ne_add_one d.w0)
  have hDiff : digest256Eq forgedDig (termStructuralDigest t) = false := bump actualDig
  have hBudget : ¬ 10 < termNodeCount t := by decide
  simp only [checkRatchetBundleCost, claim, cand, hBudget, hDiff, ne_eq, not_true_eq_false, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]

end Aurora.OS
end
