module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Kernel.SoonSlot
public import Aurora.OS.Kernel.BeltAndDigest
public import Aurora.Core.JudgeSpec
public import Aurora.Core.ArenaDecoder
public import Aurora.Surface.WordProjection
public import Aurora.Rewrite.AurmCertEmit.Core
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ABTAndCAM.Operators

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
The constructor is private to this module. Outside it, a certificate exists only
as the output of `wordUpgradeCert`, that is, after `checkWordUpgrade` has accepted
offered code and certificate bytes against the installed code. No caller can
supply the simulation fields.
Upgrades `oldB ↝ newB` strictly when:
1. Composite cost strictly drops (`0 < requiredDrop`, `bundleMeasure newB + requiredDrop ≤ bundleMeasure oldB`);
2. Real-time Pareto safety holds (`wcetSteps` and `memAccesses` NEVER increase);
3. Bidirectional simulation matches return value AND observable projection `obsProj st'`
   (excluding internal meter counters so genuine optimizations inhabit the cert!). -/
structure ParetoRatchetCert {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    (FloorInv : retTy.denote → ObsState → Prop)
    (oldB newB : UpgradeBundle Sig Φ Δ pIn pOut retTy sec) where
  private mk ::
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

/-- Every successful run of the installed witness program returns `42`. -/
theorem witnessFloor_holds :
    ∀ φ δ st v stOld obsOld,
      bundleExec witnessOldBundle φ δ st = (.ok v stOld, obsOld) →
      witnessFloorInv v (obsProj stOld) := by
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

/-! ## Byte-checked upgrades of pure word code

The ratchet holds the installed code. A submission is two byte strings: the
offered code and a conversion certificate. The ratchet decodes the offered
code at the scope of the installed code, computes the word image of both
programs itself, and replays the certificate against exactly those two images
(`verifyAurmGoal` reads both endpoints back from the certificate's own arena).
Acceptance yields equal outcomes on every input and state; the proof goes
through the word model of the conversion relation.

The judged fragment is pure word code: `ret`, `letNeed`, `letPhi` and
capability checks against literal capabilities, over 64-bit word inputs, with
no memory operation, commitment, register write, branch or loop. Outside it
`wordImage` is `none` and every submission is refused. -/

section WordUpgrade

open Aurora.Core.ABT
open Aurora.Surface.Core (projectWordTerm projectWordTerm_sound evalWordABT phiEnvWords isWordInput)
open Aurora.Rewrite.AurmCertEmit (verifyAurmGoal verifyAurmGoal_sound certifyRewriteToAurm)
open Aurora.MicroKernel.AuroracMicro (decodeArena? encodeArena?)

/-- Programs that neither read nor change machine state. -/
@[expose] def stateSilent :
    {Φ : List (Ty stdAlgSig × SecrecyLabel)} → {Δ : List (BindEntry stdAlgSig)} →
    {p q : Nat} → {a : Ty stdAlgSig} → {s : SecrecyLabel} →
    Term stdAlgSig Φ Δ p q a s → Bool
  | _, _, _, _, _, _, .ret _ _ => true
  | _, _, _, _, _, _, .letNeed _ _ _ _ body => stateSilent body
  | _, _, _, _, _, _, .letPhi _ rhs body => stateSilent rhs && stateSilent body
  | _, _, _, _, _, _, .specCapCheck _ _ _ _ body => stateSilent body
  | _, _, _, _, _, _, _ => false
termination_by structural _ _ _ _ _ _ t => t

/-- A successful run of a state-silent program returns the state it started in. -/
theorem stateSilent_sound {Φ : List (Ty stdAlgSig × SecrecyLabel)}
    {Δ : List (BindEntry stdAlgSig)} {p q : Nat} {a : Ty stdAlgSig} {s : SecrecyLabel}
    (t : Term stdAlgSig Φ Δ p q a s) :
    stateSilent t = true → ∀ (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)
      (v : a.denote) (st' : MachineState), (evalSem φ δ st t).1 = .ok v st' → st' = st := by
  induction t with
  | ret _ e =>
    intro _ φ δ st v st' h
    simp only [evalSem] at h
    cases h
    rfl
  | letNeed _ _ sp _ _ ih =>
    intro hq φ δ st v st' h
    rw [evalSem] at h
    exact ih hq _ _ _ _ _ h
  | letPhi sp rhs body ihr ihb =>
    intro hq φ δ st v st' h
    have hq' := Bool.and_eq_true_iff.mp (show (stateSilent rhs && stateSilent body) = true from hq)
    cases hr : (evalSem φ (splitDeltaEnv sp δ).1 st rhs).1 with
    | trapped reason stTr =>
      simp only [evalSem, hr] at h
      cases h
    | ok v1 st1 =>
      have e1 : st1 = st := ihr hq'.1 φ _ st v1 st1 hr
      subst e1
      simp only [evalSem, hr] at h
      exact ihb hq'.2 _ _ _ _ _ h
  | specCapCheck _ _ sp c _ ih =>
    intro hq φ δ st v st' h
    simp only [evalSem] at h
    split at h
    · exact ih hq _ _ _ _ _ h
    · cases h
  | _ =>
    intro hq
    cases hq

/-- A state-silent program emits no observation, whether it returns or traps. -/
theorem stateSilent_obs {Φ : List (Ty stdAlgSig × SecrecyLabel)}
    {Δ : List (BindEntry stdAlgSig)} {p q : Nat} {a : Ty stdAlgSig} {s : SecrecyLabel}
    (t : Term stdAlgSig Φ Δ p q a s) :
    stateSilent t = true → ∀ (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState),
      (evalSem φ δ st t).2 = StepObs.empty := by
  induction t with
  | ret _ e =>
    intro _ φ δ st
    simp only [evalSem]
  | letNeed _ _ sp _ _ ih =>
    intro hq φ δ st
    rw [evalSem]
    exact ih hq _ _ _
  | letPhi sp rhs body ihr ihb =>
    intro hq φ δ st
    have hq' := Bool.and_eq_true_iff.mp (show (stateSilent rhs && stateSilent body) = true from hq)
    have o1 := ihr hq'.1 φ (splitDeltaEnv sp δ).1 st
    cases hr : (evalSem φ (splitDeltaEnv sp δ).1 st rhs).1 with
    | trapped reason stTr => simp only [evalSem, hr, o1]
    | ok v1 st1 =>
      (simp only [evalSem, hr, o1, ihb hq'.2]) <;> rfl
  | specCapCheck _ _ sp c _ ih =>
    intro hq φ δ st
    simp only [evalSem]
    split
    · exact ih hq _ _ _
    · rfl
  | _ =>
    intro hq
    cases hq

variable {Φ : List (Ty stdAlgSig × SecrecyLabel)}

/-- Closed-context word code over the inputs `Φ`. -/
abbrev WordCode (Φ : List (Ty stdAlgSig × SecrecyLabel)) :=
  Term stdAlgSig Φ [] 0 0 (.word 64) .pub

/-- The decoding scope of word code over `Φ`. -/
abbrev wordScope (Φ : List (Ty stdAlgSig × SecrecyLabel)) :
    ArenaDecoder.Scope stdAlgSig := ⟨Φ, [], 0, 0, .word 64, .pub⟩

/-- The host-side record of installed word code. -/
@[expose] def wordBundle (t : WordCode Φ) : UpgradeBundle stdAlgSig Φ [] 0 0 (.word 64) .pub :=
  ⟨termStructuralDigest t, t⟩

/-- The kernel tree whose word, under the input tape, is the value the program
returns. Computed by the ratchet from the program; `none` outside the fragment. -/
@[expose] def wordImage (t : WordCode Φ) : Option ABT :=
  if Φ.all isWordInput && stateSilent t then
    (projectWordTerm ((List.range Φ.length).map ABT.bvar) [] { meter := 0 } t).map (·.1)
  else none

/-- A program with a word image runs to completion from every state, returns
the word of its image and leaves the state unchanged. -/
theorem wordImage_run {t : WordCode Φ} {r : ABT} (h : wordImage t = some r)
    (φ : PhiEnv Φ) (st : MachineState) :
    (evalSem φ .nil st t).1 = .ok (evalWordABT (phiEnvWords φ) r).toBitVec st := by
  unfold wordImage at h
  split at h
  · rename_i ok
    have ok' := Bool.and_eq_true_iff.mp ok
    obtain ⟨⟨r', mid⟩, hp, hr⟩ := Option.map_eq_some_iff.mp h
    cases hr
    obtain ⟨st', he⟩ := projectWordTerm_sound ok'.1 hp φ st (Nat.zero_le _)
    have hs := stateSilent_sound t ok'.2 φ .nil st _ st' he
    rw [hs] at he
    exact he
  · cases h

/-- Read the tree rooted at the last node of an encoded node list. No
summary or digest is consulted. -/
@[expose] def wordCodeTree? (bytes : ByteArray) : Option UnfoldedNode24 :=
  (decodeArena? bytes).bind fun ns =>
    ({ nodes := ns, summaries := #[], digests := #[] } : HomoiconicArena).unfoldNode24
      ns.size (ns.size - 1)

/-- Read offered code from bytes: an arena node list whose last node is the
root of the canonical quotation of a program at the scope of `Φ`. The reader
accepts only the exact quotation of an admitted program. -/
@[expose] def decodeWordCode (Φ : List (Ty stdAlgSig × SecrecyLabel)) (bytes : ByteArray) :
    Option (WordCode Φ) :=
  (wordCodeTree? bytes).bind (ArenaDecoder.readTree (wordScope Φ))

/-- Decide whether bytes decode to a given program, without comparing programs. -/
@[expose] def decodesTo (bytes : ByteArray) (t : WordCode Φ) : Bool :=
  match wordCodeTree? bytes with
  | some x => ArenaDecoder.sameTree x (ArenaDecoder.quoteTree (wordScope Φ) t).val &&
      ArenaDecoder.checkAdmit (wordScope Φ) t
  | none => false

theorem decodesTo_sound {bytes : ByteArray} {t : WordCode Φ} (h : decodesTo bytes t = true) :
    decodeWordCode Φ bytes = some t := by
  unfold decodesTo at h
  unfold decodeWordCode
  cases hx : wordCodeTree? bytes with
  | none =>
    rw [hx] at h
    cases h
  | some x =>
    rw [hx] at h
    have both := Bool.and_eq_true_iff.mp h
    exact (ArenaDecoder.readTree_iff x).mpr
      ⟨(ArenaDecoder.sameTree_iff _ _).mp both.1, (ArenaDecoder.checkAdmit_iff _ _).mp both.2⟩

/-- The producer side of `decodeWordCode`. -/
@[expose] def encodeWordCode (t : WordCode Φ) : Option ByteArray :=
  (ArenaDecoder.quoteBody (wordScope Φ) t .empty).bind fun r =>
    if r.2 + 1 = r.1.nodes.size then encodeArena? r.1 else none

/-- Everything a submitter sends. Neither field is interpreted before the
checks below; there is no digest, cost claim or proof term. -/
structure UpgradeBytes where
  code : ByteArray
  cert : ByteArray

/-- The upgrade judgment. It returns the decoded candidate on acceptance. The
cost comparison is computed from the two programs. -/
@[expose] def checkWordUpgrade (old : WordCode Φ) (sub : UpgradeBytes) : Option (WordCode Φ) :=
  (decodeWordCode Φ sub.code).bind fun new =>
    match wordImage old, wordImage new with
    | some l, some r =>
      if (decide (l = r) || verifyAurmGoal l r sub.cert) &&
          decide (bundleMeasure canonicalCostWeights (wordBundle new) <
            bundleMeasure canonicalCostWeights (wordBundle old)) &&
          decide ((dynamicCostProfile new).wcetSteps ≤ (dynamicCostProfile old).wcetSteps) &&
          decide ((dynamicCostProfile new).memAccesses ≤ (dynamicCostProfile old).memAccesses)
      then some new else none
    | _, _ => none

/-- **Soundness of the byte judgment.** If the check accepts, the offered code
bytes decode to the returned program, and on every input and every machine
state the installed and the new program both run to completion with the same
word and leave the state unchanged. The hypothesis says nothing about the
certificate beyond "the check returned this program". -/
theorem checkWordUpgrade_sound {old new : WordCode Φ} {sub : UpgradeBytes}
    (h : checkWordUpgrade old sub = some new) :
    decodeWordCode Φ sub.code = some new ∧
    (∀ (φ : PhiEnv Φ) (st : MachineState), ∃ v,
      (evalSem φ .nil st old).1 = .ok v st ∧ (evalSem φ .nil st new).1 = .ok v st) ∧
    bundleMeasure canonicalCostWeights (wordBundle new) <
      bundleMeasure canonicalCostWeights (wordBundle old) ∧
    (dynamicCostProfile new).wcetSteps ≤ (dynamicCostProfile old).wcetSteps ∧
    (dynamicCostProfile new).memAccesses ≤ (dynamicCostProfile old).memAccesses := by
  unfold checkWordUpgrade at h
  cases hdec : decodeWordCode Φ sub.code with
  | none =>
    rw [hdec] at h
    cases h
  | some cand =>
    rw [hdec] at h
    simp only [Option.bind_some] at h
    cases hl : wordImage old with
    | none =>
      simp only [hl] at h
      cases h
    | some l =>
      cases hr : wordImage cand with
      | none =>
        simp only [hl, hr] at h
        cases h
      | some r =>
        simp only [hl, hr] at h
        split at h
        · rename_i cond
          cases h
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at cond
          obtain ⟨⟨⟨conv, cost⟩, wcet⟩, mem⟩ := cond
          refine ⟨rfl, ?_, cost, wcet, mem⟩
          intro φ st
          have same : evalWordABT (phiEnvWords φ) l = evalWordABT (phiEnvWords φ) r := by
            rcases conv with eq | ok
            · rw [eq]
            · unfold evalWordABT
              exact ConvRelIn.den_eq WordModel.zero
                (WordModel.zero.satisfies_of_undefined _ (fun _ => rfl))
                (verifyAurmGoal_sound ok).2.1 _
          refine ⟨(evalWordABT (phiEnvWords φ) l).toBitVec, wordImage_run hl φ st, ?_⟩
          rw [same]
          exact wordImage_run hr φ st
        · cases h

/-- Both programs of an accepted submission have a word image. -/
theorem checkWordUpgrade_images {old new : WordCode Φ} {sub : UpgradeBytes}
    (h : checkWordUpgrade old sub = some new) :
    ∃ l r, wordImage old = some l ∧ wordImage new = some r := by
  unfold checkWordUpgrade at h
  cases hdec : decodeWordCode Φ sub.code with
  | none =>
    rw [hdec] at h
    cases h
  | some cand =>
    rw [hdec] at h
    simp only [Option.bind_some] at h
    cases hl : wordImage old with
    | none =>
      simp only [hl] at h
      cases h
    | some l =>
      cases hr : wordImage cand with
      | none =>
        simp only [hl, hr] at h
        cases h
      | some r =>
        simp only [hl, hr] at h
        split at h
        · cases h
          exact ⟨l, r, rfl, hr⟩
        · cases h

/-- A program with a word image emits no observation. -/
theorem wordImage_obs {t : WordCode Φ} {r : ABT} (h : wordImage t = some r)
    (φ : PhiEnv Φ) (st : MachineState) : (evalSem φ .nil st t).2 = StepObs.empty := by
  unfold wordImage at h
  split at h
  · rename_i ok
    exact stateSilent_obs t (Bool.and_eq_true_iff.mp ok).2 φ .nil st
  · cases h

/-- **Outcome and observation.** After an accepted submission the two
programs are indistinguishable through `evalSem`: same value, same state and
same (empty) observation record, on every input and state. -/
theorem checkWordUpgrade_same_run {old new : WordCode Φ} {sub : UpgradeBytes}
    (h : checkWordUpgrade old sub = some new) (φ : PhiEnv Φ) (st : MachineState) :
    evalSem φ .nil st new = evalSem φ .nil st old ∧
    (evalSem φ .nil st old).2 = StepObs.empty := by
  obtain ⟨l, r, hl, hr⟩ := checkWordUpgrade_images h
  obtain ⟨v, hOld, hNew⟩ := (checkWordUpgrade_sound h).2.1 φ st
  exact ⟨Prod.ext (hNew.trans hOld.symm) ((wordImage_obs hr φ st).trans (wordImage_obs hl φ st).symm),
    wordImage_obs hl φ st⟩

/-- The certificate type is inhabited from an accepted byte submission and a
floor invariant of the installed code. This is the only way to obtain one
outside this module. -/
def wordUpgradeCert {FloorInv : (Ty.word (Sig := stdAlgSig) 64).denote → ObsState → Prop}
    {old new : WordCode Φ} {sub : UpgradeBytes} (h : checkWordUpgrade old sub = some new)
    (floor : ∀ φ δ st v stOld obsOld,
      bundleExec (wordBundle old) φ δ st = (.ok v stOld, obsOld) → FloorInv v (obsProj stOld)) :
    ParetoRatchetCert FloorInv (wordBundle old) (wordBundle new) where
  requiredDrop := bundleMeasure canonicalCostWeights (wordBundle old) -
    bundleMeasure canonicalCostWeights (wordBundle new)
  drop_pos := Nat.sub_pos_of_lt (checkWordUpgrade_sound h).2.2.1
  cost_strict := by
    have lt := (checkWordUpgrade_sound h).2.2.1
    omega
  wcet_noninc := (checkWordUpgrade_sound h).2.2.2.1
  mem_noninc := (checkWordUpgrade_sound h).2.2.2.2
  forward_sim := by
    intro φ δ st v stNew obsNew run
    cases δ
    obtain ⟨w, hOld, hNew⟩ := (checkWordUpgrade_sound h).2.1 φ st
    have fst : (evalSem φ .nil st new).1 = .ok v stNew := congrArg Prod.fst run
    rw [hNew] at fst
    cases fst
    exact ⟨st, (evalSem φ .nil st old).2, Prod.ext hOld rfl, rfl⟩
  backward_live := by
    intro φ δ st v stOld obsOld run
    cases δ
    obtain ⟨w, hOld, hNew⟩ := (checkWordUpgrade_sound h).2.1 φ st
    have fst : (evalSem φ .nil st old).1 = .ok v stOld := congrArg Prod.fst run
    rw [hOld] at fst
    cases fst
    exact ⟨st, (evalSem φ .nil st new).2, Prod.ext hNew rfl, rfl⟩
  floor_sound := floor

/-- Admit a byte submission against installed word code. The result is the
only kind of `RatchetSubmission` with evidence that other modules can obtain. -/
def admitWordUpgrade {FloorInv : (Ty.word (Sig := stdAlgSig) 64).denote → ObsState → Prop}
    (old : WordCode Φ)
    (floor : ∀ φ δ st v stOld obsOld,
      bundleExec (wordBundle old) φ δ st = (.ok v stOld, obsOld) → FloorInv v (obsProj stOld))
    (sub : UpgradeBytes) : Option (RatchetSubmission FloorInv (wordBundle old)) :=
  match h : checkWordUpgrade old sub with
  | some new => some ⟨wordBundle new, some (wordUpgradeCert h floor)⟩
  | none => none

theorem admitWordUpgrade_some
    {FloorInv : (Ty.word (Sig := stdAlgSig) 64).denote → ObsState → Prop} {old : WordCode Φ}
    {floor : ∀ φ δ st v stOld obsOld,
      bundleExec (wordBundle old) φ δ st = (.ok v stOld, obsOld) → FloorInv v (obsProj stOld)}
    {sub : UpgradeBytes} {s : RatchetSubmission FloorInv (wordBundle old)}
    (ok : admitWordUpgrade old floor sub = some s) :
    ∃ new, checkWordUpgrade old sub = some new ∧ s.candidate = wordBundle new ∧
      s.evidence.isSome = true := by
  unfold admitWordUpgrade at ok
  split at ok
  · rename_i new h
    cases ok
    exact ⟨new, h, rfl, rfl⟩
  · cases ok

/-- Replay a byte log from the genesis code. Each entry is checked against
the code the previous entries produced. -/
@[expose] def replayUpgradeLog (genesis : WordCode Φ) : List UpgradeBytes → Option (WordCode Φ)
  | [] => some genesis
  | sub :: rest => (checkWordUpgrade genesis sub).bind fun next => replayUpgradeLog next rest

/-- **Replay.** For every accepted log, the current code has the same outcome
as the genesis code on every input and state, and the composite cost has
dropped by at least the length of the log. -/
theorem replayUpgradeLog_sound {log : List UpgradeBytes} {genesis current : WordCode Φ}
    (h : replayUpgradeLog genesis log = some current) :
    (∀ (φ : PhiEnv Φ) (st : MachineState),
      (evalSem φ .nil st current).1 = (evalSem φ .nil st genesis).1) ∧
    bundleMeasure canonicalCostWeights (wordBundle current) + log.length ≤
      bundleMeasure canonicalCostWeights (wordBundle genesis) := by
  induction log generalizing genesis with
  | nil =>
    cases h
    exact ⟨fun _ _ => rfl, Nat.le_refl _⟩
  | cons sub rest ih =>
    obtain ⟨next, step, tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, same, cost, _, _⟩ := checkWordUpgrade_sound step
    obtain ⟨later, drop⟩ := ih tail
    refine ⟨fun φ st => ?_, ?_⟩
    · obtain ⟨v, hOld, hNew⟩ := same φ st
      rw [later φ st, hNew, hOld]
    · simp only [List.length_cons]
      omega

/-- The 384-bit arena digest of the canonical quotation of word code. -/
@[expose] def wordCodeDigest? (t : WordCode Φ) : Option Digest384 :=
  (HomoiconicArena.empty.internAnnotatedNode (ArenaDecoder.quoteTree (wordScope Φ) t).val).bind
    fun r => r.1.digests[r.2.toNat]?

/-- **Digest binding.** Two programs with the same digest are the same
program, or the two interning runs contain an explicit pair of distinct
compression inputs with equal output. -/
theorem wordCodeDigest?_binding {t u : WordCode Φ} {d : Digest384}
    (ht : wordCodeDigest? t = some d) (hu : wordCodeDigest? u = some d) :
    t = u ∨ ∃ (A B : HomoiconicArena) (a b : CamHandle),
      HomoiconicArena.empty.internAnnotatedNode (ArenaDecoder.quoteTree (wordScope Φ) t).val =
        some (A, a) ∧
      HomoiconicArena.empty.internAnnotatedNode (ArenaDecoder.quoteTree (wordScope Φ) u).val =
        some (B, b) ∧
      Aurora.Prelude.CollisionBetween defaultCompress384
        (A.rootInputs defaultCompress384 A.nodes.size a.toNat)
        (B.rootInputs defaultCompress384 B.nodes.size b.toNat) := by
  obtain ⟨⟨A, a⟩, hs, hd⟩ := Option.bind_eq_some_iff.mp ht
  obtain ⟨⟨B, b⟩, hs', hd'⟩ := Option.bind_eq_some_iff.mp hu
  rcases HomoiconicArena.internAnnotatedNode_binding HomoiconicArena.empty_valid
      HomoiconicArena.empty_valid _ _ a b hs hs' (hd.trans hd'.symm) with eq | col
  · left
    have rt := ArenaDecoder.candidate_quoteTree (wordScope Φ) t
    have ru := ArenaDecoder.candidate_quoteTree (wordScope Φ) u
    rw [eq] at rt
    exact Option.some.inj (rt.symm.trans ru)
  · exact .inr ⟨A, B, a, b, hs, hs', col⟩

/-- The digest a replayer reports for the current code of a log. -/
@[expose] def replayUpgradeHead (genesis : WordCode Φ) (log : List UpgradeBytes) :
    Option Digest384 :=
  (replayUpgradeLog genesis log).bind wordCodeDigest?

/-- Two replayers that start from the same genesis code and report the same
head for their logs hold the same current code, or an explicit collision. -/
theorem replayUpgradeHead_binding {genesis : WordCode Φ} {log₁ log₂ : List UpgradeBytes}
    {d : Digest384} (h₁ : replayUpgradeHead genesis log₁ = some d)
    (h₂ : replayUpgradeHead genesis log₂ = some d) :
    ∃ c₁ c₂, replayUpgradeLog genesis log₁ = some c₁ ∧ replayUpgradeLog genesis log₂ = some c₂ ∧
      (c₁ = c₂ ∨ ∃ (A B : HomoiconicArena) (a b : CamHandle),
        HomoiconicArena.empty.internAnnotatedNode
          (ArenaDecoder.quoteTree (wordScope Φ) c₁).val = some (A, a) ∧
        HomoiconicArena.empty.internAnnotatedNode
          (ArenaDecoder.quoteTree (wordScope Φ) c₂).val = some (B, b) ∧
        Aurora.Prelude.CollisionBetween defaultCompress384
          (A.rootInputs defaultCompress384 A.nodes.size a.toNat)
          (B.rootInputs defaultCompress384 B.nodes.size b.toNat)) := by
  obtain ⟨c₁, r₁, d₁⟩ := Option.bind_eq_some_iff.mp h₁
  obtain ⟨c₂, r₂, d₂⟩ := Option.bind_eq_some_iff.mp h₂
  exact ⟨c₁, c₂, r₁, r₂, wordCodeDigest?_binding d₁ d₂⟩

/-! ### The witness upgrade, from bytes

`witnessUpgradeBytes` is what a producer sends for `40 + 2 ↝ 42`: the arena
encoding of the new program (`encodeWordCode`) and the certificate the emitter
returns for the two word images (`certifyRewriteToAurm`). The kernel replays
the whole judgment on these literals. -/

@[expose] def witnessUpgradeBytes : UpgradeBytes where
  code := ⟨#[
    13, 0, 3, 0, 4, 1, 0, 1, 0, 0, 3, 0, 5, 4, 0, 1, 0, 0, 3, 0, 4, 0, 0, 1, 0, 0, 3, 0, 4, 64, 0,
    1, 0, 0, 3, 0, 5, 22, 1, 1, 0, 1, 0, 3, 0, 3, 0, 5, 1, 2, 1, 0, 2, 0, 4, 0, 0, 2, 0, 3, 0, 5,
    1, 2, 1, 0, 2, 0, 2, 0, 0, 5, 0, 3, 0, 5, 1, 2, 1, 0, 2, 0, 2, 0, 0, 6, 0, 3, 0, 5, 1, 2, 1, 0,
    2, 0, 1, 0, 0, 7, 0, 3, 0, 5, 1, 2, 1, 0, 2, 0, 1, 0, 0, 8, 0, 3, 0, 14, 1, 42, 1, 0, 0, 3, 0,
    5, 100, 1, 1, 0, 1, 0, 10, 0, 3, 0, 5, 120, 3, 1, 0, 3, 0, 0, 0, 0, 9, 0, 0, 11, 0]⟩
  cert := ⟨#[
    65, 85, 82, 77, 2, 0, 0, 0, 255, 87, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 3, 0, 14, 1, 40, 1, 0,
    0, 3, 0, 14, 1, 2, 1, 0, 0, 3, 0, 14, 2, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 3, 0, 14, 1, 42, 1, 0,
    0, 0, 0, 1, 0, 2, 0, 3, 0, 7, 2, 0, 3, 0, 4, 0, 3, 0, 2, 0, 0, 0, 0, 3, 0, 0, 0, 0, 101, 0, 0,
    0, 2, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 101, 0, 0, 0, 2, 1, 2, 0, 0, 0, 0, 1, 3, 0,
    0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 101, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 1, 101, 0, 0, 0, 2, 0,
    1, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0]⟩

theorem witnessUpgrade_accepted :
    (checkWordUpgrade witnessOldTerm witnessUpgradeBytes).isSome = true := by
  decide +kernel

theorem witnessUpgrade_decodes :
    decodesTo witnessUpgradeBytes.code witnessNewTerm = true := by
  decide +kernel

/-- The byte judgment accepts the witness bytes and returns exactly the new program. -/
theorem witnessUpgrade_checked :
    checkWordUpgrade witnessOldTerm witnessUpgradeBytes = some witnessNewTerm := by
  obtain ⟨new, h⟩ := Option.isSome_iff_exists.mp witnessUpgrade_accepted
  have d₁ := (checkWordUpgrade_sound h).1
  have d₂ := decodesTo_sound witnessUpgrade_decodes
  rw [h, Option.some.inj (d₁.symm.trans d₂)]

/-- A certificate for another pair, one changed byte in the code, and a
truncated certificate are each refused. -/
theorem witnessUpgrade_tamper_refused :
    checkWordUpgrade witnessOldTerm
      ⟨witnessUpgradeBytes.code, witnessUpgradeBytes.cert.extract 0 165⟩ = none ∧
    checkWordUpgrade witnessOldTerm
      ⟨witnessUpgradeBytes.code.set! 119 43, witnessUpgradeBytes.cert⟩ = none ∧
    checkWordUpgrade witnessOldTerm ⟨witnessUpgradeBytes.code, ByteArray.empty⟩ = none := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact Option.isNone_iff_eq_none.mp (by decide +kernel)

/-- The certificate of the witness upgrade, derived from the accepted bytes. -/
def paretoRatchetCert_nontrivial_witness :
    ParetoRatchetCert witnessFloorInv witnessOldBundle witnessNewBundle :=
  wordUpgradeCert witnessUpgrade_checked witnessFloor_holds

theorem paretoRatchetCert_nontrivial_witness_drop :
    paretoRatchetCert_nontrivial_witness.requiredDrop = 5 := by decide +kernel

/-- The witness submission is the one `admitWordUpgrade` returns for the bytes. -/
theorem witnessUpgrade_admitted :
    admitWordUpgrade witnessOldTerm witnessFloor_holds witnessUpgradeBytes =
      some ⟨witnessNewBundle, some paretoRatchetCert_nontrivial_witness⟩ := by
  unfold admitWordUpgrade
  split
  · rename_i new h
    cases Option.some.inj (h.symm.trans witnessUpgrade_checked)
    rfl
  · rename_i h
    rw [witnessUpgrade_checked] at h
    cases h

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


/-! ### An upgrade over an input, run by the audit binary

`inputOldTerm` binds `40`, adds `2` and then adds the input; `inputNewTerm`
adds `42` to the input. The images differ and are joined by the emitter's ring
normalisation. `ratchetByteSelfTest` emits the code and certificate bytes,
checks acceptance and replay, and offers five tampered submissions. -/

@[expose] def inputOldTerm : WordCode [(.word 64, .pub)] :=
  .letPhi .nil (.ret (Nat.le_refl 0) (.litWord (40 : BitVec 64) .nil))
    (.ret (Nat.le_refl 0)
      (.bvBin .add .nil
        (.bvBin .add .nil (.phiVar (.here rfl) .nil) (.litWord (2 : BitVec 64) .nil))
        (.phiVar (.there (.here rfl)) .nil)))

@[expose] def inputNewTerm : WordCode [(.word 64, .pub)] :=
  .ret (Nat.le_refl 0)
    (.bvBin .add .nil (.phiVar (.here rfl) .nil) (.litWord (42 : BitVec 64) .nil))

/-- Same shape as `inputNewTerm` with one operator changed. -/
@[expose] def inputBadTerm : WordCode [(.word 64, .pub)] :=
  .ret (Nat.le_refl 0)
    (.bvBin .mul .nil (.phiVar (.here rfl) .nil) (.litWord (42 : BitVec 64) .nil))

/-- What an honest producer sends for `old ↝ new`. -/
@[expose] def emitWordUpgrade (old new : WordCode Φ) : Option UpgradeBytes :=
  match encodeWordCode new, wordImage old, wordImage new with
  | some code, some l, some r => (certifyRewriteToAurm l r).map fun cert => ⟨code, cert⟩
  | _, _, _ => none

/-- Named run-time checks; each should be `true`. -/
@[expose] def ratchetByteSelfChecks : List (String × Bool) :=
  match emitWordUpgrade inputOldTerm inputNewTerm, encodeWordCode inputBadTerm with
  | some sub, some bad =>
    let accepted := checkWordUpgrade inputOldTerm sub
    [("honest submission accepted", accepted.isSome),
     ("accepted code re-encodes to the submitted bytes",
        (accepted.bind encodeWordCode).map (·.data) == some sub.code.data),
     ("certificate of another pair refused",
        (checkWordUpgrade inputOldTerm ⟨sub.code, witnessUpgradeBytes.cert⟩).isNone),
     ("code with one operator changed refused",
        (checkWordUpgrade inputOldTerm ⟨bad, sub.cert⟩).isNone),
     ("truncated certificate refused",
        (checkWordUpgrade inputOldTerm ⟨sub.code, sub.cert.extract 0 (sub.cert.size - 1)⟩).isNone),
     ("truncated code refused",
        (checkWordUpgrade inputOldTerm ⟨sub.code.extract 0 (sub.code.size - 1), sub.cert⟩).isNone),
     ("empty submission refused",
        (checkWordUpgrade inputOldTerm ⟨ByteArray.empty, ByteArray.empty⟩).isNone),
     ("log of one entry replays", (replayUpgradeLog inputOldTerm [sub]).isSome),
     ("replaying the same entry twice refused (no cost drop)",
        (replayUpgradeLog inputOldTerm [sub, sub]).isNone),
     ("replay head equals the digest of the new program",
        replayUpgradeHead inputOldTerm [sub] == wordCodeDigest? inputNewTerm &&
        (wordCodeDigest? inputNewTerm).isSome)]
  | _, _ => [("emitter produced a submission", false)]

@[expose] def ratchetByteSelfTest : Bool :=
  ratchetByteSelfChecks.all (·.2)

end WordUpgrade


/-! ## The install gate

The gate runs the byte judgment on the installed program and the submitted
bytes. On success it names the decoded code, the parameter image to install
and the next generation. It carries no governance vote: the caller decides who
may submit. There is no claim to check, since every quantity is computed. -/

section Gate

open Aurora.Prelude

variable {Φ : List (Ty stdAlgSig × SecrecyLabel)}
  {FloorInv : (Ty.word (Sig := stdAlgSig) 64).denote → ObsState → Prop}

structure GovernanceInstall where
  code : Hash256
  parameters : Hash256
  generation : Nat
  deriving DecidableEq

/-- An accepted upgrade has the outcome of the installed code, for every
input, binding environment and state. -/
theorem checkWordUpgrade_same_outcome {old new : WordCode Φ} {sub : UpgradeBytes}
    (h : checkWordUpgrade old sub = some new) (φ : PhiEnv Φ)
    (δ : DeltaEnv ([] : List (BindEntry stdAlgSig))) (st : MachineState) :
    (bundleExec (wordBundle new) φ δ st).1 = (bundleExec (wordBundle old) φ δ st).1 := by
  cases δ
  obtain ⟨v, hOld, hNew⟩ := (checkWordUpgrade_sound h).2.1 φ st
  exact hNew.trans hOld.symm

/-- The floor and the genesis exit of the installed code move to the code an
accepted byte submission decodes to. -/
@[expose] def wordUpgradeFloorLive {old new : WordCode Φ} {sub : UpgradeBytes}
    (h : checkWordUpgrade old sub = some new)
    (live : FloorLiveCert FloorInv (wordBundle old)) : FloorLiveCert FloorInv (wordBundle new) :=
  transportFloorLiveCert (wordUpgradeCert h live.floor_preserved) live

@[expose] def RatchetGate (old : WordCode Φ) (sub : UpgradeBytes) (generation : Nat)
    (parameters : Hash256) : Option (WordCode Φ × GovernanceInstall) :=
  (checkWordUpgrade old sub).map fun new =>
    (new, ⟨termStructuralDigest new, parameters, generation + 1⟩)

theorem RatchetGate_sound {old new : WordCode Φ} {sub : UpgradeBytes} {generation : Nat}
    {parameters : Hash256} {out : GovernanceInstall}
    (ok : RatchetGate old sub generation parameters = some (new, out)) :
    checkWordUpgrade old sub = some new ∧
    out = ⟨termStructuralDigest new, parameters, generation + 1⟩ := by
  obtain ⟨cand, h, pair⟩ := Option.map_eq_some_iff.mp ok
  cases pair
  exact ⟨h, rfl⟩

/-- Transport the actual genesis exit across an installation. -/
theorem RatchetGate_exit {old new : WordCode Φ} {sub : UpgradeBytes} {generation : Nat}
    {parameters : Hash256} {out : GovernanceInstall}
    (live : FloorLiveCert FloorInv (wordBundle old))
    (ok : RatchetGate old sub generation parameters = some (new, out)) :
    (∀ φ δ st value st' obs, bundleExec (wordBundle new) φ δ st = (.ok value st', obs) →
      FloorInv value (obsProj st')) ∧
    ∃ st' obs, bundleExec (wordBundle new) live.exitPhi live.exitDelta live.exitState =
      (.ok live.exitValue st', obs) ∧ obsProj st' = live.exitObs :=
  let moved := wordUpgradeFloorLive (RatchetGate_sound ok).1 live
  ⟨moved.floor_preserved, moved.exit_callable⟩

/-- The installed edge appends the derived certificate to the actual chain,
without resetting its accumulated savings. -/
theorem RatchetGate_chain {old new : WordCode Φ} {sub : UpgradeBytes} {generation : Nat}
    {parameters : Hash256} {out : GovernanceInstall}
    (live : FloorLiveCert FloorInv (wordBundle old))
    (ok : RatchetGate old sub generation parameters = some (new, out))
    {genesis : UpgradeBundle stdAlgSig Φ [] 0 0 (.word 64) .pub}
    (prev : RatchetChain FloorInv genesis (wordBundle old)) :
    ∃ chain : RatchetChain FloorInv genesis (wordBundle new),
      totalChainDrop prev < totalChainDrop chain :=
  let cert := wordUpgradeCert (RatchetGate_sound ok).1 live.floor_preserved
  ⟨.step prev cert, Nat.lt_add_of_pos_right cert.drop_pos⟩

end Gate

end Aurora.OS
end
