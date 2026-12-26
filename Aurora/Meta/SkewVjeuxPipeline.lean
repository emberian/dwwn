module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.SkewTower.Base
public import Aurora.Meta.SkewTower.Compose
public import Aurora.Lithium.ProgRefine
public import Aurora.Rewrite.Cert
public import Aurora.Rewrite.SlottedEGraph
public import Aurora.Rewrite.SupercompileDrive
public import Aurora.Target.UnboxedArena
public import Aurora.Proof.ExecFieldRefinement
import all Aurora.Core.ExactBindings
import all Aurora.Surface.ExprElab
import all Aurora.Surface.TermElab
import all Aurora.Meta.SkewTower.Base
import all Aurora.Meta.SkewTower.Compose
import all Aurora.Core.GIDesc.CreditZipper
import all Aurora.Target.UnboxedArena
import all Aurora.Rewrite.Supercompile
import all Aurora.Rewrite.SupercompileStep
import all Aurora.Rewrite.SupercompileDrive
import all Aurora.Rewrite.SlottedEGraph
import all Aurora.Target.TwoStratumReceiver
import all Aurora.Exec.FieldsSoA.SoAKernels

/-!
# `Aurora.Meta.SkewVjeuxPipeline` — End-to-End Invariant-Preserving Skew Optimization Pipeline

Mechanizes the Vjeux / Aurora compilation thesis (*"Proof + Invariants In, Arbitrary Data Structures
& Non-Lockstep Optimizations Out"*) directly over `Aurora.Core.Syntax.Term` (`evalSem`),
`Aurora.Lithium.ProgHoare`, `Aurora.Meta.SkewTower` (`(B₁ × B₂) ↓ Δ_M`), `Aurora.Rewrite.Cert`
(`RewriteCert`, `priceCoreTermForBackend`), `Aurora.Rewrite.Slotted` (`slotted_thetaLoop_hoist_rewriteCert`),
`Aurora.Rewrite.Drive` (`readTerm_sound`, `drive`, `checkRoot_sound`), `Aurora.Target.NativeWasm.UnboxedArena`
(`CreditZipper` stackless pointer reversal), and `Aurora.Proof.ExecFieldRefinement` (`SoA3GF192`):

1. **Generic `ProgHoare` Transport to Concrete Post-States (`ProgHoare_transportSkew` /
   `Aurora.Lithium.ProgHoare.transportSkew`)**:
   - Factored 2-stage simulation `SkewStackSim U L body` across `U : SkewImpl A M` and
     `L : SkewImpl M C` (`observabilityCompose` on `U.stack L`) with **zero stashed initial states**:
     proves `MachineSat (sim.cRetWords cObs) own' post`, `concreteUmemHeapModel.realizes (sim.cMach cObs) total'`,
     `concreteUmemHeapModel.intact frame sInit (sim.cMach cObs)`, and `sInit.meter ≤ (sim.cMach cObs).meter + meter`
     **directly on the concrete target post-state `cObs : C.State`**, for every trip that accounts
     for a completed run of the body (`execA`) and whose observation is aligned
     (`SkewStackSim.Aligned`: the middle recovery moves neither the machine nor the returned words);
   - Alignment is a consequence when the upper stage needs no middle recovery
     (`ProgHoare_transportSkew_of_silent_middle`). It is not a consequence of a bound on the run.

2. **Flagship Skew Instance A — Supercompiled 2-Tile `thetaLoop` ($U$) × Pointer-Reversing
   `UnboxedArena` `CreditZipper` Machine ($L$)**:
   - Connects `evalSem` of `thetaBankAccumBody 8 2 12` to the 2-iteration unrolled residual tile
     `vjeuxUnrolled2TileStep` via `Drive.readTerm_sound` + `Drive.checkRoot_sound`;
   - Runs a live concrete pointer-reversing machine `zipperMachineStep` / `zipperMachineRun` where
     every tick executes `Zipper.step BinaryCheck.digest` on `vjeuxReadySlab` and every completed
     7-step root exit physically writes `oldCell + zNext.acc.toBitVec` into `mach.mem 1 24#64`
     and debits `mach.meter`;
   - Proves universal non-`StoreTyped` at mid-reversal `m = 2` (`vjeuxMidZipper2_not_storeTyped_any`),
     exhibits explicit out-of-phase `(B₁ × B₂) ↓ Δ_M` states, proves `5`-step minimal (`25 = 9 * 3 - 2`
     uniform `traverse`) recovery slack preserving frame word `8` (`777`), and transports
     `thetaBankAccum_hoare_witness`'s `ProgHoare` triple directly onto `cObs.mach`;
   - Decides which runs transport: a trip is aligned exactly when its middle recovery is empty
     (`vjeuxTrip_aligned_iff`), both premises hold exactly for `8` to `14` ticks
     (`vjeuxTrip_transports_iff`) and those runs transport (`vjeux_transport_aligned_window`),
     and runs of `1` to `7` ticks are not aligned and return `#[1]` where the body returns
     `#[2]` (`vjeuxTrip_window`).

3. **Flagship Skew Instance B — Hoisted Algebraic `GF2_192` Batch ($U$) × Purely Unboxed 3-Lane
   `SoA3GF192` Streaming Kernel ($L$)**:
   - `soa3StreamCat.State := SoA3StreamState` holds purely unboxed `GF192Word` registers and
     `SoA3GF192` (`Array UInt64`) lane buffers (`0` boxed `GF2_192` fields!), executing real
     unboxed lane pushes across stages `0 → 1 → 2 → 3` (`¬ bufA.wf ∧ ¬ bufB.wf` at stage `2`)
     and `soa3Mul` + `gf192AddExec` + hoisted `gf192MulExec` at stage `3 → 4`, decoding via
     `ofExecSoA3` / `toSyntaxGF192` + `soa3Mul_exact` to match `evalSem` of `unhoistedGF192Batch2Term`;
   - On a sum of `N` products, hoisting a variable factor saves exactly `N - 1` field
     multiplications (`Term.hoist_sum_mul_count`). This batch uses `4` nodes against `3`
     (`gf192Batch2Hoist_strict_mul_drop`, counted by `Term.ringMulNodes`), while the cost vector
     `(1, 0, 10)` and the `LiftWHIR` price `25` are the same for both terms
     (`gf192Batch2Hoist_cost_nonincrease`).
-/

public section

set_option autoImplicit false
set_option backward.match.sparseCases false

namespace Aurora.Meta.SkewVjeux

open Aurora.Prelude
open Aurora.Core
open Aurora.Core.GIDesc.GIBranch
open Aurora.Core.Umem
open Aurora.Core.Syntax
open Aurora.Core.Spatial
open Aurora.Core.GIDesc
open Aurora.Surface.Core
open Aurora.Lithium
open Aurora.Rewrite
open Aurora.Rewrite.Slotted
open Aurora.Rewrite.Drive
open Aurora.Target.NativeWasm
open Aurora.Proof.FoldCore
open Aurora.Exec.FieldsSoA
open Aurora.Proof.ExecFieldRefinement
open Aurora.Meta.SkewTower

/-! ## 1. Generic `ProgHoare` Transport Directly onto `C`'s Concrete Post-State -/

/-- Factored 2-stage operational simulation across `U : SkewImpl A M` and `L : SkewImpl M C`
for a closed surface program `body`:
- `aMach` / `aRetWords` project the live `MachineState` and return words of `A.State`;
- `execA fA` selects source transitions in `A`, and `execA_sem` says that every selected
  transition is a completed `evalSem` run of `body` stepping `aMach a₀` to `aMach a₁` and
  producing `aRetWords a₁`. It is a sufficient condition and not a characterization: a
  simulation may select nothing, and `ProgHoare_transportSkew` asks for `execA` of the trip
  it is applied to;
- `upperObsEq` certifies `U`'s optimization bridge at every `oU : U.ObservationPoint`;
- `lowerObsEq` certifies `L`'s data-refinement bridge at every `oL : L.ObservationPoint`,
  decoding `cMach` and `cRetWords` directly from `L.oConcreteState oL : C.State`. -/
structure SkewStackSim {A M C : CompCat}
    (U : SkewImpl A M) (L : SkewImpl M C) (body : SurfTerm) where
  aMach      : A.State → MachineState
  aRetWords  : A.State → Array UInt64
  mMach      : M.State → MachineState
  mRetWords  : M.State → Array UInt64
  cMach      : C.State → MachineState
  cRetWords  : C.State → Array UInt64
  execA      : ∀ {a₀ a₁ : A.State}, A.Hom a₀ a₁ → Prop
  execA_sem  : ∀ {a₀ a₁ : A.State} (fA : A.Hom a₀ a₁), execA fA →
    ∀ (e : ElaboratedTerm []), elabSurfTerm [] body = .ok e →
    ∃ (v : e.ty.toCore.denote),
      (evalSem .nil .nil (aMach a₀) e.term).1 = .ok v (aMach a₁) ∧
      aRetWords a₁ = (e.ty.toCore.encodeWords v).toArray
  upperObsEq : ∀ (oU : U.ObservationPoint),
    aMach (U.oAbstractState oU) = mMach (U.oConcreteState oU) ∧
    aRetWords (U.oAbstractState oU) = mRetWords (U.oConcreteState oU)
  lowerObsEq : ∀ (oL : L.ObservationPoint),
    mMach (L.oAbstractState oL) = cMach (L.oConcreteState oL) ∧
    mRetWords (L.oAbstractState oL) = cRetWords (L.oConcreteState oL)

/-- The composite observation `o` is aligned: its middle recovery `o.slack`, which carries the
lower observation up to the upper observation in `M`, moves neither the machine nor the
returned words. At an aligned observation the lower stage reports what the upper stage
reports. -/
@[expose] def SkewStackSim.Aligned {A M C : CompCat} {U : SkewImpl A M} {L : SkewImpl M C}
    {body : SurfTerm} (sim : SkewStackSim U L body) {toObs : Test M}
    (o : StackObservationPoint U L toObs) : Prop :=
  sim.mMach (L.oAbstractState o.lowerPt) = sim.mMach (U.oConcreteState o.upperPt) ∧
  sim.mRetWords (L.oAbstractState o.lowerPt) = sim.mRetWords (U.oConcreteState o.upperPt)

/-- Middle transitions of cost zero are invisible to the simulation. -/
@[expose] def SkewStackSim.SilentAtZero {A M C : CompCat} {U : SkewImpl A M} {L : SkewImpl M C}
    {body : SurfTerm} (sim : SkewStackSim U L body)
    (costM : ∀ {x y : M.State}, M.Hom x y → Nat) : Prop :=
  ∀ {x y : M.State} (k : M.Hom x y), costM k = 0 →
    sim.mMach x = sim.mMach y ∧ sim.mRetWords x = sim.mRetWords y

/-- A composite observation whose middle recovery costs nothing is aligned. -/
theorem SkewStackSim.aligned_of_zero_cost {A M C : CompCat} {U : SkewImpl A M}
    {L : SkewImpl M C} {body : SurfTerm} (sim : SkewStackSim U L body)
    {costM : ∀ {x y : M.State}, M.Hom x y → Nat} (hSilent : sim.SilentAtZero costM)
    {toObs : Test M} (o : StackObservationPoint U L toObs) (h0 : costM o.slack = 0) :
    sim.Aligned o :=
  hSilent o.slack h0

/-- **Generic `ProgHoare` Transport to Concrete Post-States (`ProgHoare_transportSkew`):**
Given `ProgHoare meter body pre post`, a factored 2-stage simulation `sim : SkewStackSim U L body`
and a concrete run `f` in `C` from `r : tower.RealizationPoint`, let `trip` be the recovery that
`observabilityCompose` chooses for `f`. The theorem has two premises about that trip:
- `hExecA`: the source transition that `trip.bridgeRun` accounts for is one that `sim.execA`
  selects, that is, a completed run of `body`;
- `hAlignedM`: the composite observation `trip.target` is aligned (`SkewStackSim.Aligned`),
  that is, its middle recovery moves neither the machine nor the returned words.

Under them the concrete post-state `cObs := tower.oConcreteState trip.target : C.State` satisfies
`MachineSat (sim.cRetWords cObs) own' post`, `concreteUmemHeapModel.realizes (sim.cMach cObs) total'`,
`concreteUmemHeapModel.intact frame sInit (sim.cMach cObs)` and
`sInit.meter ≤ (sim.cMach cObs).meter + meter`, within concrete recovery slack
`costC trip.slack ≤ k_L` and middle slack `≤ k_U`.

Neither premise holds for every bounded run. In the flagship tower below, a run of 1 to 7
ticks is recovered to one completed fold on the lower stage and to a two-fold tile on the upper
stage, and the returned words are `#[1]` against `#[2]` (`vjeuxTrip_window`). When the upper
stage needs no middle recovery, alignment holds for every run
(`ProgHoare_transportSkew_of_silent_middle`). -/
theorem ProgHoare_transportSkew
    {A M C : CompCat} {meter : Nat} {body : SurfTerm} {pre post : LiAssertion}
    (hHoare : ProgHoare meter body pre post)
    (U : SkewImpl A M) (L : SkewImpl M C)
    (sim : SkewStackSim U L body)
    (costM : ∀ {x y : M.State}, M.Hom x y → Nat)
    (costC : ∀ {x y : C.State}, C.Hom x y → Nat)
    (subaddC : ∀ {x y z : C.State} (p : C.Hom x y) (q : C.Hom y z),
      costC (C.comp p q) ≤ costC p + costC q)
    {k_U k_R k_L runBudget : Nat}
    (obsU : U.Observability (within costM k_U))
    (obsL : L.Observability (within costC k_L))
    (r : (U.stack L (within costM k_U) (within costM k_R)).RealizationPoint)
    {cMid : C.State}
    (f : C.Hom ((U.stack L (within costM k_U) (within costM k_R)).rConcreteState r) cMid)
    (hRunCost : costC f ≤ runBudget)
    (hExecA :
      let tower := U.stack L (within costM k_U) (within costM k_R)
      let trip := observabilityCompose U L (within costM k_U) (within costM k_R) obsU obsL r f
      sim.execA (tower.bridge.abstractHom trip.bridgeRun))
    (hAlignedM : sim.Aligned
      (observabilityCompose U L (within costM k_U) (within costM k_R) obsU obsL r f).target)
    (own frame total : UmemView)
    (hPre :
      let tower := U.stack L (within costM k_U) (within costM k_R)
      MachineSat #[] own pre ∧
      meter ≤ (sim.aMach (tower.rAbstractState r)).meter ∧
      viewOp own frame = some total ∧
      concreteUmemHeapModel.realizes (sim.aMach (tower.rAbstractState r)) total) :
    let tower := U.stack L (within costM k_U) (within costM k_R)
    let trip  := observabilityCompose U L (within costM k_U) (within costM k_R) obsU obsL r f
    let sInit := sim.aMach (tower.rAbstractState r)
    let cObs  := tower.oConcreteState trip.target
    costC trip.slack ≤ k_L ∧
    costM trip.target.slack ≤ k_U ∧
    costC (tower.bridge.concreteHom trip.bridgeRun) ≤ runBudget + k_L ∧
    ∃ (own' total' : UmemView),
      viewOp own' frame = some total' ∧
      concreteUmemHeapModel.realizes (sim.cMach cObs) total' ∧
      concreteUmemHeapModel.intact frame sInit (sim.cMach cObs) ∧
      sInit.meter ≤ (sim.cMach cObs).meter + meter ∧
      MachineSat (sim.cRetWords cObs) own' post := by
  intro tower trip sInit cObs
  obtain ⟨e, hElab, hTriple⟩ := hHoare
  obtain ⟨hSatPre, hMeter, hSplit, hReal⟩ := hPre
  obtain ⟨hAlMach, hAlWords⟩ := hAlignedM
  obtain ⟨v₀, s₀', own', total', hEval₀, hSplit', hReal', hIntact, hMeter', hSatPost⟩ :=
    hTriple sInit own frame total hSatPre hMeter hSplit hReal
  obtain ⟨v₁, hEval₁, hWords₁⟩ :=
    sim.execA_sem (tower.bridge.abstractHom trip.bridgeRun) hExecA e hElab
  change (evalSem .nil .nil sInit e.term).1 = .ok v₁ (sim.aMach (U.oAbstractState trip.target.upperPt))
    at hEval₁
  rw [hEval₀] at hEval₁
  injection hEval₁ with hvEq hsEq
  subst hvEq
  have hUpper := sim.upperObsEq trip.target.upperPt
  have hLower := sim.lowerObsEq trip.target.lowerPt
  have hMachEq : s₀' = sim.cMach cObs :=
    hsEq.trans (hUpper.1.trans (hAlMach.symm.trans hLower.1))
  have hWordsEq : sim.cRetWords cObs = (e.ty.toCore.encodeWords v₀).toArray :=
    (hLower.2.symm.trans (hAlWords.trans (hUpper.2.symm.trans hWords₁)))
  rw [← hMachEq, hWordsEq]
  have hSlackL : costC trip.slack ≤ k_L := trip.slackOk.down
  have hSlackU : costM trip.target.slack ≤ k_U := trip.target.ok.down
  have hTotalC : costC (tower.bridge.concreteHom trip.bridgeRun) ≤ runBudget + k_L := by
    rw [trip.accountsEq]
    exact Nat.le_trans (subaddC f trip.slack) (Nat.add_le_add hRunCost hSlackL)
  exact ⟨hSlackL, hSlackU, hTotalC, own', total', hSplit', hReal', hIntact, hMeter', hSatPost⟩

/-- **Transport with alignment derived.** When the upper stage observes with no middle
recovery (`obsU` within cost `0`) and middle transitions of cost zero are silent for `sim`,
the recovery that `observabilityCompose` chooses is aligned for every run `f`. The alignment
premise of `ProgHoare_transportSkew` is then a consequence, and what remains to supply is that
the trip accounts for a completed run of `body`. -/
theorem ProgHoare_transportSkew_of_silent_middle
    {A M C : CompCat} {meter : Nat} {body : SurfTerm} {pre post : LiAssertion}
    (hHoare : ProgHoare meter body pre post)
    (U : SkewImpl A M) (L : SkewImpl M C)
    (sim : SkewStackSim U L body)
    (costM : ∀ {x y : M.State}, M.Hom x y → Nat)
    (costC : ∀ {x y : C.State}, C.Hom x y → Nat)
    (subaddC : ∀ {x y z : C.State} (p : C.Hom x y) (q : C.Hom y z),
      costC (C.comp p q) ≤ costC p + costC q)
    (hSilent : sim.SilentAtZero costM)
    {k_R k_L runBudget : Nat}
    (obsU : U.Observability (within costM 0))
    (obsL : L.Observability (within costC k_L))
    (r : (U.stack L (within costM 0) (within costM k_R)).RealizationPoint)
    {cMid : C.State}
    (f : C.Hom ((U.stack L (within costM 0) (within costM k_R)).rConcreteState r) cMid)
    (hRunCost : costC f ≤ runBudget)
    (hExecA :
      let tower := U.stack L (within costM 0) (within costM k_R)
      let trip := observabilityCompose U L (within costM 0) (within costM k_R) obsU obsL r f
      sim.execA (tower.bridge.abstractHom trip.bridgeRun))
    (own frame total : UmemView)
    (hPre :
      let tower := U.stack L (within costM 0) (within costM k_R)
      MachineSat #[] own pre ∧
      meter ≤ (sim.aMach (tower.rAbstractState r)).meter ∧
      viewOp own frame = some total ∧
      concreteUmemHeapModel.realizes (sim.aMach (tower.rAbstractState r)) total) :
    let tower := U.stack L (within costM 0) (within costM k_R)
    let trip  := observabilityCompose U L (within costM 0) (within costM k_R) obsU obsL r f
    let sInit := sim.aMach (tower.rAbstractState r)
    let cObs  := tower.oConcreteState trip.target
    sim.Aligned trip.target ∧
    costC trip.slack ≤ k_L ∧
    costC (tower.bridge.concreteHom trip.bridgeRun) ≤ runBudget + k_L ∧
    ∃ (own' total' : UmemView),
      viewOp own' frame = some total' ∧
      concreteUmemHeapModel.realizes (sim.cMach cObs) total' ∧
      concreteUmemHeapModel.intact frame sInit (sim.cMach cObs) ∧
      sInit.meter ≤ (sim.cMach cObs).meter + meter ∧
      MachineSat (sim.cRetWords cObs) own' post := by
  intro tower trip sInit cObs
  have hAligned : sim.Aligned trip.target :=
    sim.aligned_of_zero_cost hSilent trip.target (Nat.eq_zero_of_le_zero trip.target.ok.down)
  have hTrans := ProgHoare_transportSkew hHoare U L sim costM costC subaddC obsU obsL r f
    hRunCost hExecA hAligned own frame total hPre
  exact ⟨hAligned, hTrans.1, hTrans.2.2.1, hTrans.2.2.2⟩

end Aurora.Meta.SkewVjeux

namespace Aurora.Lithium.ProgHoare

/-- Dot-notation alias `hHoare.transportSkew` on `Aurora.Lithium.ProgHoare` landing directly
on the concrete post-state `cObs : C.State`. -/
theorem transportSkew
    {A M C : Aurora.Meta.SkewTower.CompCat} {meter : Nat}
    {body : Aurora.Surface.Core.SurfTerm} {pre post : LiAssertion}
    (hHoare : ProgHoare meter body pre post)
    (U : Aurora.Meta.SkewTower.SkewImpl A M) (L : Aurora.Meta.SkewTower.SkewImpl M C)
    (sim : Aurora.Meta.SkewVjeux.SkewStackSim U L body)
    (costM : ∀ {x y : M.State}, M.Hom x y → Nat)
    (costC : ∀ {x y : C.State}, C.Hom x y → Nat)
    (subaddC : ∀ {x y z : C.State} (p : C.Hom x y) (q : C.Hom y z),
      costC (C.comp p q) ≤ costC p + costC q)
    {k_U k_R k_L runBudget : Nat}
    (obsU : U.Observability (Aurora.Meta.SkewTower.within costM k_U))
    (obsL : L.Observability (Aurora.Meta.SkewTower.within costC k_L))
    (r : (U.stack L (Aurora.Meta.SkewTower.within costM k_U)
           (Aurora.Meta.SkewTower.within costM k_R)).RealizationPoint)
    {cMid : C.State}
    (f : C.Hom ((U.stack L (Aurora.Meta.SkewTower.within costM k_U)
           (Aurora.Meta.SkewTower.within costM k_R)).rConcreteState r) cMid)
    (hRunCost : costC f ≤ runBudget)
    (hExecA :
      let tower := U.stack L (Aurora.Meta.SkewTower.within costM k_U)
        (Aurora.Meta.SkewTower.within costM k_R)
      let trip := Aurora.Meta.SkewTower.observabilityCompose U L
        (Aurora.Meta.SkewTower.within costM k_U)
        (Aurora.Meta.SkewTower.within costM k_R) obsU obsL r f
      sim.execA (tower.bridge.abstractHom trip.bridgeRun))
    (hAlignedM : Aurora.Meta.SkewVjeux.SkewStackSim.Aligned sim
      (Aurora.Meta.SkewTower.observabilityCompose U L
        (Aurora.Meta.SkewTower.within costM k_U)
        (Aurora.Meta.SkewTower.within costM k_R) obsU obsL r f).target)
    (own frame total : Aurora.Core.Umem.UmemView)
    (hPre :
      let tower := U.stack L (Aurora.Meta.SkewTower.within costM k_U)
        (Aurora.Meta.SkewTower.within costM k_R)
      MachineSat #[] own pre ∧
      meter ≤ (sim.aMach (tower.rAbstractState r)).meter ∧
      Aurora.Core.Umem.viewOp own frame = some total ∧
      Aurora.Core.Spatial.concreteUmemHeapModel.realizes
        (sim.aMach (tower.rAbstractState r)) total) :
    let tower := U.stack L (Aurora.Meta.SkewTower.within costM k_U)
      (Aurora.Meta.SkewTower.within costM k_R)
    let trip  := Aurora.Meta.SkewTower.observabilityCompose U L
      (Aurora.Meta.SkewTower.within costM k_U)
      (Aurora.Meta.SkewTower.within costM k_R) obsU obsL r f
    let sInit := sim.aMach (tower.rAbstractState r)
    let cObs  := tower.oConcreteState trip.target
    costC trip.slack ≤ k_L ∧
    costM trip.target.slack ≤ k_U ∧
    costC (tower.bridge.concreteHom trip.bridgeRun) ≤ runBudget + k_L ∧
    ∃ (own' total' : Aurora.Core.Umem.UmemView),
      Aurora.Core.Umem.viewOp own' frame = some total' ∧
      Aurora.Core.Spatial.concreteUmemHeapModel.realizes (sim.cMach cObs) total' ∧
      Aurora.Core.Spatial.concreteUmemHeapModel.intact frame sInit (sim.cMach cObs) ∧
      sInit.meter ≤ (sim.cMach cObs).meter + meter ∧
      MachineSat (sim.cRetWords cObs) own' post :=
  Aurora.Meta.SkewVjeux.ProgHoare_transportSkew
    hHoare U L sim costM costC subaddC obsU obsL r f hRunCost hExecA hAlignedM own frame total hPre

end Aurora.Lithium.ProgHoare

namespace Aurora.Core.Syntax

/-! ### Ring multiplications of a term

`evalExpr` multiplies in the ring `Sig.ring r` at four constructors: `algScale`,
`algBin .mul`, `virtPullbackLin` and `virtMul`. The functions below count those nodes. For a
term `.ret e` the count is the number of ring multiplications one evaluation performs. For a
term with branches or a loop each node is counted once, which is the number of multipliers of
a circuit that instantiates every arm and one copy of the loop body. Machine-word arithmetic
(`bvBin`) is not counted. None of the cost folds `costDynamicWcet`, `costStaticCircuit` and
`termCostVector3` sees this number: they read the degree of an expression and not its size. -/

/-- Number of nodes of an expression at which `evalExpr` multiplies in the ring. -/
@[expose] def Expr.ringMulNodes {Sig : AlgSig} {Φ Δ a s} : Expr Sig Φ Δ a s → Nat
  | .algScale _ x | .virtPullbackLin _ x => x.ringMulNodes + 1
  | .algBin .mul _ x y | .virtMul _ x y => x.ringMulNodes + y.ringMulNodes + 1
  | .algBin .add _ x y | .algBin .sub _ x y | .bvBin _ _ x y | .bvUlt _ x y | .pair _ x y
  | .virtAdd _ x y => x.ringMulNodes + y.ringMulNodes
  | .weakenSec _ x | .wordToAddr x | .addrOffset _ x | .algNeg x | .inl x | .inr x
  | .readCommitted x | .virtLift _ x | .forceVirt x => x.ringMulNodes
  | .litUnit .. | .litBool .. | .litWord .. | .litAddr .. | .litCap ..
  | .litAlg .. | .phiVar .. | .deltaVar .. => 0

@[expose] def RegWriteBatch.ringMulNodes {Sig : AlgSig} {Φ Δ} :
    RegWriteBatch Sig Φ Δ → Nat
  | .nil _ => 0
  | .cons _ _ x rest => x.ringMulNodes + rest.ringMulNodes

/-- Number of ring-multiplication nodes of a term, each arm and each loop body counted once. -/
@[expose] def Term.ringMulNodes {Sig : AlgSig} {Φ Δ p q a s} :
    Term Sig Φ Δ p q a s → Nat
  | .ret _ x | .parkCut _ _ _ _ _ _ _ x => x.ringMulNodes
  | .letNeed _ _ _ x k | .letPair _ _ _ _ _ x k | .shiftCommit _ _ _ _ _ x k
  | .memLoad _ _ _ _ _ x k | .specCapCheck _ _ _ x k | .bridgeCut _ _ _ _ _ _ _ x k =>
    x.ringMulNodes + k.ringMulNodes
  | .letPhi _ x k => x.ringMulNodes + k.ringMulNodes
  | .squeezeChallenge _ _ _ k => k.ringMulNodes
  | .readReg _ _ _ k | .readPc _ _ k => k.ringMulNodes
  | .memStore _ _ _ _ x y k | .fillCut _ _ _ _ _ _ x y k =>
    x.ringMulNodes + y.ringMulNodes + k.ringMulNodes
  | .parCommit _ _ w pc _ k =>
    w.ringMulNodes + (pc.map (fun x => x.ringMulNodes)).getD 0 + k.ringMulNodes
  | .gammaMux _ c l r | .caseSum _ _ _ _ _ c l r =>
    c.ringMulNodes + l.ringMulNodes + r.ringMulNodes
  | .thetaLoop _ _ x step k => x.ringMulNodes + step.ringMulNodes + k.ringMulNodes

/-- What factoring saves, for every factor and every pair of operands: the distributed form
`c * p + c' * q` has one multiplication node more than the factored form `c * (p + q)`, and
the nodes of the second copy `c'` of the factor on top of that. -/
theorem Expr.ringMulNodes_distributed {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δc Δp Δcp Δc' Δq Δcq Δ Δpq Δ' : List (BindEntry Sig)} {r : Sig.Regime} {s : SecrecyLabel}
    (spL : SplitCtx Δc Δp Δcp) (spR : SplitCtx Δc' Δq Δcq) (spAdd : SplitCtx Δcp Δcq Δ)
    (spSum : SplitCtx Δp Δq Δpq) (spMul : SplitCtx Δc Δpq Δ')
    (c : Expr Sig Φ Δc (.alg r) s) (c' : Expr Sig Φ Δc' (.alg r) s)
    (p : Expr Sig Φ Δp (.alg r) s) (q : Expr Sig Φ Δq (.alg r) s) :
    (Expr.algBin .add spAdd (.algBin .mul spL c p) (.algBin .mul spR c' q)).ringMulNodes =
      (Expr.algBin .mul spMul c (.algBin .add spSum p q)).ringMulNodes +
        c'.ringMulNodes + 1 := by
  show (c.ringMulNodes + p.ringMulNodes + 1) + (c'.ringMulNodes + q.ringMulNodes + 1) =
    (c.ringMulNodes + (p.ringMulNodes + q.ringMulNodes) + 1) + c'.ringMulNodes + 1
  omega

/-- Right-associated sum over a nonempty batch of expressions in the persistent context.
The same fold builds both sides of a hoist by varying `f`. -/
@[expose] def Expr.sumAlgMap {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {r : Sig.Regime} {s : SecrecyLabel}
    (f : Expr Sig Φ [] (.alg r) s → Expr Sig Φ [] (.alg r) s) :
    Expr Sig Φ [] (.alg r) s → List (Expr Sig Φ [] (.alg r) s) → Expr Sig Φ [] (.alg r) s
  | x, [] => f x
  | x, y :: ys => .algBin .add .nil (f x) (sumAlgMap f y ys)

/-- Hoisting `c` out of a sum of `N = xs.length + 1` summands preserves the entire
evaluation. Each summand after the first saves one multiplication plus the cost of
evaluating another copy of `c`. For these straight-line returns the multiplication
count decreases if and only if `2 ≤ N`. -/
theorem Term.hoist_sum_mul_count {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {r : Sig.Regime} {s : SecrecyLabel}
    (c x : Expr Sig Φ [] (.alg r) s) (xs : List (Expr Sig Φ [] (.alg r) s)) :
    let src := Term.ret (Nat.le_refl 0) (Expr.sumAlgMap (Expr.algBin .mul .nil c) x xs)
    let dst := Term.ret (Nat.le_refl 0) (Expr.algBin .mul .nil c (Expr.sumAlgMap id x xs))
    (∀ (φ : PhiEnv Φ) (st : MachineState), evalSem φ .nil st src = evalSem φ .nil st dst) ∧
    src.ringMulNodes = dst.ringMulNodes + xs.length * (c.ringMulNodes + 1) ∧
    (dst.ringMulNodes < src.ringMulNodes ↔ 2 ≤ xs.length + 1) := by
  have sem (φ : PhiEnv Φ) :
      evalExpr φ .nil (Expr.sumAlgMap (Expr.algBin .mul .nil c) x xs) =
      evalExpr φ .nil (Expr.algBin .mul .nil c (Expr.sumAlgMap id x xs)) := by
    induction xs generalizing x with
    | nil => rfl
    | cons y ys ih =>
      exact (congrArg ((Sig.ring r).add ((Sig.ring r).mul (evalExpr φ .nil c)
        (evalExpr φ .nil x))) (ih y)).trans
        ((Sig.ring r).left_distrib (evalExpr φ .nil c) (evalExpr φ .nil x)
          (evalExpr φ .nil (Expr.sumAlgMap id y ys))).symm
  have count :
      (Expr.sumAlgMap (Expr.algBin .mul .nil c) x xs).ringMulNodes =
        (Expr.algBin .mul .nil c (Expr.sumAlgMap id x xs)).ringMulNodes +
          xs.length * (c.ringMulNodes + 1) := by
    clear sem
    induction xs generalizing x with
    | nil => simp only [Expr.sumAlgMap, id_eq, List.length_nil, Nat.zero_mul, Nat.add_zero]
    | cons y ys ih =>
      have h := ih y
      simp only [Expr.sumAlgMap, id_eq, Expr.ringMulNodes, List.length_cons,
        Nat.add_mul, Nat.one_mul] at h ⊢
      omega
  intro src dst
  have exactCount : src.ringMulNodes = dst.ringMulNodes + xs.length * (c.ringMulNodes + 1) := count
  refine ⟨fun φ st => congrArg
    (fun v => (Aurora.Prelude.StepOutcome.ok v st, StepObs.empty)) (sem φ), exactCount, ?_⟩
  rw [exactCount]
  cases xs <;> simp only [List.length_nil, List.length_cons, Nat.zero_mul, Nat.add_mul,
    Nat.one_mul] <;> omega

end Aurora.Core.Syntax

namespace Aurora.Meta.SkewVjeux

open Aurora.Prelude
open Aurora.Core
open Aurora.Core.GIDesc.GIBranch
open Aurora.Core.Umem
open Aurora.Core.Syntax
open Aurora.Core.Spatial
open Aurora.Core.GIDesc
open Aurora.Surface.Core
open Aurora.Lithium
open Aurora.Rewrite
open Aurora.Rewrite.Slotted
open Aurora.Rewrite.Drive
open Aurora.Target.NativeWasm
open Aurora.Proof.FoldCore
open Aurora.Exec.FieldsSoA
open Aurora.Proof.ExecFieldRefinement
open Aurora.Meta.SkewTower

/-! ## 2. Flagship Skew Instance A: Supercompiled 2-Tile `thetaLoop` × Pointer-Reversing `CreditZipper` -/

/-- Concrete initial `MachineState` with bank `1` byte address `24` initialized to `40` and
`64` meter units, realizing `thetaBankAccumPre` (`ownsBankAnchor 1 [3] 40`). -/
@[expose] def vjeuxWitnessMachState : MachineState where
  pc            := 0#64
  regs          := fun _ => 0#64
  mem           := fun spc adr =>
    if spc == 1 && decide (adr.toNat = 24) then 40#64 else 0#64
  transcript    := []
  squeezeCursor := 0
  meter         := 64

/-- Concrete 9-word `UnboxedArena` backing slab for `BinaryCheck.fork` (`area = [0..7]`) with
disjoint frame word `8 = 777` (matching `Zipper.BinaryCheck.check`). -/
@[expose] def vjeuxReadySlab : CreditStore :=
  #[Zipper.pair 4 2, 4, 6, 2, Zipper.pair 2 0, 0, Zipper.pair 2 0, 1, 777]

/-- `UnboxedArena` giving exclusive `.uniq` authority to words `0..7` and shared `.omega` authority
to frame word `8` (`777`). -/
@[expose] def vjeuxReadyArena : UnboxedArena :=
  UnboxedArena.ofSlab vjeuxReadySlab (fun j => if j < 8 then .uniq else .omega)

private theorem represents_congr_on_region {I : Type} {D : GIDesc I} {L : D.Layout}
    {s₁ s₂ : CreditStore} :
    {idx : I} → {t : MuGIDesc D idx} → {p : Nat} → {R : List Nat} →
    Zipper.Represents L s₁ t p R →
    (∀ w ∈ R, s₂[w]? = s₁[w]?) →
    Zipper.Represents L s₂ t p R
  | _, _, _, _, .node a shape kids p ptr areas addr width hdr slots tag fields children eq, hSame => by
    subst eq
    let b := D.branch a
    let d := b.positions.length
    let ws := payload b (L a) ⟨⟩ shape.val (tagWords a.val)
    let k := cellWords a.val b (L a) ⟨⟩ shape.val
    have hInReg : ∀ j < k, p + j ∈ Zipper.region p k ++ b.positions.flatMap areas :=
      fun _ hj => List.mem_append_left _ (Zipper.in_region p hj)
    have hKd : d + 1 < k := by
      change d + 1 < 1 + d + ws.size
      rw [Nat.add_comm d 1]
      exact Nat.lt_add_of_pos_right tag
    have hPos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hKd
    refine .node a shape kids p ptr areas addr width ?_ ?_ tag ?_ ?_ rfl
    · rw [← hdr]
      simpa only [Nat.add_zero] using hSame (p + 0) (hInReg 0 hPos)
    · intro j hj
      have hjK : j + 1 < k := Nat.lt_trans (Nat.succ_lt_succ hj) hKd
      rw [← slots j hj]
      exact hSame (p + (j + 1)) (hInReg (j + 1) hjK)
    · intro j hj
      have hjK : d + 1 + j < k := by
        change d + 1 + j < 1 + d + ws.size
        rw [Nat.add_comm 1 d]
        exact Nat.add_lt_add_left hj (d + 1)
      rw [← fields j hj]
      exact hSame (p + (d + 1 + j)) (hInReg (d + 1 + j) hjK)
    · intro q
      have hqMem := b.positions_complete q
      exact represents_congr_on_region (children q) (fun w hw =>
        hSame w (List.mem_append_right _ (List.mem_flatMap_of_mem hqMem hw)))

/-- `vjeuxReadySlab` is a valid `StoreTyped` encoding of `Zipper.BinaryCheck.fork` at root `0`
over footprint `area = [0, 1, 2, 3, 4, 5, 6, 7]`. -/
theorem vjeuxReadySlab_storeTyped :
    Zipper.StoreTyped Zipper.BinaryCheck.layout vjeuxReadySlab
      Zipper.BinaryCheck.fork 0 Zipper.BinaryCheck.area := by
  have hSameB : Zipper.BinaryCheck.area.all
      (fun w => decide (vjeuxReadySlab[w]? = Zipper.BinaryCheck.slab[w]?)) = true := by
    decide
  have hSame : ∀ w ∈ Zipper.BinaryCheck.area, vjeuxReadySlab[w]? = Zipper.BinaryCheck.slab[w]? :=
    fun w hw => of_decide_eq_true (List.all_eq_true.mp hSameB w hw)
  have hBoundB : Zipper.BinaryCheck.area.all (fun w => decide (w < vjeuxReadySlab.size)) = true := by
    decide
  have hBound : Zipper.BinaryCheck.area ⊆ List.range vjeuxReadySlab.size :=
    fun w hw => List.mem_range.mpr (of_decide_eq_true (List.all_eq_true.mp hBoundB w hw))
  exact ⟨represents_congr_on_region Zipper.BinaryCheck.binary_store.tree hSame,
    Zipper.BinaryCheck.binary_store.unique, hBound⟩

/-- Concrete mid-traversal pointer-reversed zipper state at step `m = 2` on `vjeuxReadySlab`. -/
@[expose] def vjeuxMidZipper2 : Zipper.State :=
  Zipper.run Zipper.BinaryCheck.digest 2 (Zipper.enter vjeuxReadySlab 0 0 0 0)

theorem vjeuxMidZipper2_fields :
    vjeuxMidZipper2.addr = 4 ∧
    vjeuxMidZipper2.link = Zipper.pair 1 0 ∧
    vjeuxMidZipper2.returning = true ∧
    vjeuxMidZipper2.acc = 0 ∧
    vjeuxMidZipper2.store[0]? = some (Zipper.pair 4 2) ∧
    vjeuxMidZipper2.store[1]? = some 0 ∧
    vjeuxMidZipper2.store[8]? = some 777 := by
  decide

private theorem root_in_represents_region {I : Type} {D : GIDesc I} {L : D.Layout}
    {s : CreditStore} {idx : I} {t : MuGIDesc D idx} {p : Nat} {R : List Nat}
    (hRep : Zipper.Represents L s t p R) : p ∈ R := by
  cases hRep with
  | node a shape _ p _ areas _ _ _ _ tag _ _ eq =>
    subst eq
    let b := D.branch a
    let ws := payload b (L a) ⟨⟩ shape.val (tagWords a.val)
    let k := cellWords a.val b (L a) ⟨⟩ shape.val
    have hPos : 0 < k := by
      change 0 < 1 + b.positions.length + ws.size
      omega
    simpa only [Nat.add_zero] using List.mem_append_left _ (Zipper.in_region p hPos)

/-- **Universal Mid-Pointer-Reversal Non-`StoreTyped` Theorem (`vjeuxMidZipper2_not_storeTyped_any`):**
At step `m = 2` of `CreditZipper.run` on `vjeuxReadySlab`, word `1` holds the reversed parent link
`0` instead of child address `4`, creating a physical pointer cycle `0 → 0` at the degree-2 root
header `pair 4 2`. Consequently, **no** inductive tree `t : MuGIDesc BinaryCheck.desc ()` and **no**
footprint `R : List Nat` can satisfy `StoreTyped BinaryCheck.layout vjeuxMidZipper2.store t 0 R`! -/
theorem vjeuxMidZipper2_not_storeTyped_any
    (t : MuGIDesc Zipper.BinaryCheck.desc ()) (R : List Nat) :
    ¬ Zipper.StoreTyped Zipper.BinaryCheck.layout vjeuxMidZipper2.store t 0 R := by
  intro hTyped
  rcases hTyped with ⟨hRep, hNodup, _⟩
  cases hRep with
  | node a shape kids _ ptr areas _ width hdr slots _ _ children eq =>
    subst eq
    have hHdr0 : vjeuxMidZipper2.store[0]? = some (Zipper.pair 4 2) :=
      vjeuxMidZipper2_fields.2.2.2.2.1
    rw [hHdr0] at hdr
    have hPairEq : Zipper.pair 4 2 =
        Zipper.pair (cellWords a.val (Zipper.BinaryCheck.desc.branch a)
          (Zipper.BinaryCheck.layout a) ⟨⟩ shape.val)
          (Zipper.BinaryCheck.desc.branch a).positions.length :=
      Option.some.inj hdr
    have hSmall : (Zipper.BinaryCheck.desc.branch a).positions.length < Zipper.radix := by
      have hLe : (Zipper.BinaryCheck.desc.branch a).positions.length ≤
          cellWords a.val (Zipper.BinaryCheck.desc.branch a)
            (Zipper.BinaryCheck.layout a) ⟨⟩ shape.val := by
        change (Zipper.BinaryCheck.desc.branch a).positions.length ≤
          1 + (Zipper.BinaryCheck.desc.branch a).positions.length + _
        omega
      exact Nat.lt_of_le_of_lt hLe width
    have hDegEq : 2 = (Zipper.BinaryCheck.desc.branch a).positions.length := by
      have h1 : Zipper.low (Zipper.pair 4 2) = 2 := by decide
      have h2 : Zipper.low
          (Zipper.pair (cellWords a.val (Zipper.BinaryCheck.desc.branch a)
            (Zipper.BinaryCheck.layout a) ⟨⟩ shape.val)
            (Zipper.BinaryCheck.desc.branch a).positions.length) =
          (Zipper.BinaryCheck.desc.branch a).positions.length :=
        (Zipper.unpack width hSmall).2
      rw [← h1, hPairEq, h2]
    have hPos0 : 0 < (Zipper.BinaryCheck.desc.branch a).positions.length := by omega
    have hSlot1 := slots 0 hPos0
    have hStore1 : vjeuxMidZipper2.store[1]? = some 0 :=
      vjeuxMidZipper2_fields.2.2.2.2.2.1
    rw [Nat.zero_add, hStore1] at hSlot1
    have hPtr0 : ptr (Zipper.BinaryCheck.desc.branch a).positions[0] = 0 :=
      (Option.some.inj hSlot1).symm
    let q0 := (Zipper.BinaryCheck.desc.branch a).positions[0]
    have hChildRep : Zipper.Represents Zipper.BinaryCheck.layout vjeuxMidZipper2.store
        (kids q0) 0 (areas q0) := by
      have hc := children q0
      rwa [hPtr0] at hc
    have hZeroInChild : 0 ∈ (Zipper.BinaryCheck.desc.branch a).positions.flatMap areas :=
      List.mem_flatMap_of_mem ((Zipper.BinaryCheck.desc.branch a).positions_complete q0)
        (root_in_represents_region hChildRep)
    have hZeroInRoot : 0 ∈ Zipper.region 0
        (cellWords a.val (Zipper.BinaryCheck.desc.branch a)
          (Zipper.BinaryCheck.layout a) ⟨⟩ shape.val) := by
      have hKPos : 0 < cellWords a.val (Zipper.BinaryCheck.desc.branch a)
          (Zipper.BinaryCheck.layout a) ⟨⟩ shape.val := by
        change 0 < 1 + (Zipper.BinaryCheck.desc.branch a).positions.length + _
        omega
      simpa only [Nat.zero_add] using Zipper.in_region 0 hKPos
    exact (List.nodup_append.mp hNodup).2.2 0 hZeroInRoot 0 hZeroInChild rfl

private theorem zipper_state_eq {x y : Zipper.State}
    (h1 : x.store = y.store) (h2 : x.addr = y.addr) (h3 : x.link = y.link)
    (h4 : x.next = y.next) (h5 : x.acc = y.acc) (h6 : x.returning = y.returning) :
    x = y := by
  cases x; cases y
  dsimp only at h1 h2 h3 h4 h5 h6
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
  rfl

theorem fork_spec_eq_12 :
    Zipper.spec Zipper.BinaryCheck.layout Zipper.BinaryCheck.digest
      Zipper.BinaryCheck.fork 0 = 12 := by
  have hTravAcc : (Zipper.traverse Zipper.BinaryCheck.digest vjeuxReadySlab 0 0).acc = 12 := by
    decide
  have hTravSpec :=
    (zipper_traverse_fip_total_and_zero_alloc Zipper.BinaryCheck.digest 0 vjeuxReadySlab_storeTyped).1
  exact (congrArg Zipper.State.acc hTravSpec).symm.trans hTravAcc

/-- **Exact 5-Step Minimal & 25-Step Uniform Recovery Slack + Disjoint Frame Preservation
(`vjeuxMidZipper2_recovery_and_frame`):**
From `m = 2`, `5` active zipper steps (and `9 * 3 - 2 = 25` uniform `traverse`-budget steps) restore
`vjeuxReadySlab` (`StoreTyped`!) and produce `acc = 12 = Zipper.spec layout digest fork 0`, while
frame word `8` (`777`) stays untouched at every intermediate step `m : Nat`. Five is the first
such step count: `Zipper.transition` is stationary exactly at a returning state whose link has
high half `0`, and no state `k < 5` steps after `m = 2` is one. -/
theorem vjeuxMidZipper2_recovery_and_frame :
    Zipper.run Zipper.BinaryCheck.digest 5 vjeuxMidZipper2 =
      Zipper.leave vjeuxReadySlab 0 0
        (Zipper.spec Zipper.BinaryCheck.layout Zipper.BinaryCheck.digest
          Zipper.BinaryCheck.fork 0) ∧
    Zipper.run Zipper.BinaryCheck.digest (vjeuxReadySlab.size * 3 - 2) vjeuxMidZipper2 =
      Zipper.leave vjeuxReadySlab 0 0
        (Zipper.spec Zipper.BinaryCheck.layout Zipper.BinaryCheck.digest
          Zipper.BinaryCheck.fork 0) ∧
    Zipper.StoreTyped Zipper.BinaryCheck.layout
      (Zipper.run Zipper.BinaryCheck.digest 5 vjeuxMidZipper2).store
      Zipper.BinaryCheck.fork 0 Zipper.BinaryCheck.area ∧
    (∀ m : Nat,
      (Zipper.run Zipper.BinaryCheck.digest m (Zipper.enter vjeuxReadySlab 0 0 0 0)).store[8]? =
        some 777) ∧
    (∀ k : Nat, k < 5 →
      ¬ ((Zipper.run Zipper.BinaryCheck.digest k vjeuxMidZipper2).returning = true ∧
         Zipper.high (Zipper.run Zipper.BinaryCheck.digest k vjeuxMidZipper2).link = 0)) := by
  have h5 : Zipper.run Zipper.BinaryCheck.digest 5 vjeuxMidZipper2 =
      Zipper.leave vjeuxReadySlab 0 0 12 :=
    zipper_state_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hEarly : ∀ k : Nat, k < 5 →
      ((Zipper.run Zipper.BinaryCheck.digest k vjeuxMidZipper2).returning &&
        decide (Zipper.high (Zipper.run Zipper.BinaryCheck.digest k vjeuxMidZipper2).link = 0)) =
        false := by
    decide
  have hSpec12 := fork_spec_eq_12
  have h25 : Zipper.run Zipper.BinaryCheck.digest (vjeuxReadySlab.size * 3 - 2) vjeuxMidZipper2 =
      Zipper.leave vjeuxReadySlab 0 0 12 := by
    change Zipper.run Zipper.BinaryCheck.digest (5 + 20) vjeuxMidZipper2 = _
    rw [Zipper.run_add, h5, Zipper.at_root]
  have hOwnedB : Zipper.BinaryCheck.area.all
      (fun j => decide ((j, FIPGrade.uniq) ∈ vjeuxReadyArena.live)) = true := by
    decide
  have hOwned : ∀ j ∈ Zipper.BinaryCheck.area, (j, FIPGrade.uniq) ∈ vjeuxReadyArena.live :=
    fun j hj => of_decide_eq_true (List.all_eq_true.mp hOwnedB j hj)
  have hNotUniq8 : (8, FIPGrade.uniq) ∉ vjeuxReadyArena.live := by
    decide
  have hTypedArena : Zipper.StoreTyped Zipper.BinaryCheck.layout vjeuxReadyArena.slab
      Zipper.BinaryCheck.fork 0 Zipper.BinaryCheck.area :=
    vjeuxReadySlab_storeTyped
  have hFrame := (arena_traverse_frame vjeuxReadyArena hTypedArena hOwned
    Zipper.BinaryCheck.digest 0).2
  refine ⟨hSpec12.symm ▸ h5, hSpec12.symm ▸ h25, ?_, fun m => ?_, fun k hk hDone => ?_⟩
  · rw [h5]
    exact vjeuxReadySlab_storeTyped
  · have hm8 := hFrame m 8 (.inl hNotUniq8)
    exact hm8.trans (by decide)
  · have hB := hEarly k hk
    rw [hDone.1, decide_eq_true hDone.2] at hB
    exact Bool.noConfusion hB

/-- The exit state of the walk is first reached `5` steps after `m = 2`: no earlier state
equals it. -/
theorem vjeuxMidZipper2_exit_first_at_5 (k : Nat) (hk : k < 5) :
    Zipper.run Zipper.BinaryCheck.digest k vjeuxMidZipper2 ≠
      Zipper.leave vjeuxReadySlab 0 0
        (Zipper.spec Zipper.BinaryCheck.layout Zipper.BinaryCheck.digest
          Zipper.BinaryCheck.fork 0) := by
  intro hEq
  refine vjeuxMidZipper2_recovery_and_frame.2.2.2.2 k hk ?_
  rw [hEq]
  exact ⟨rfl, by decide⟩

/-! ### 2.1 Non-Lockstep Loop Optimization Certificates & `evalSem` ↔ `Drive` Simulation -/

@[expose] def vjeuxHoistEGraph : AppliedId × SlottedEGraph :=
  let (c6, eg1) := SlottedEGraph.empty.addENode ⟨.Prim64 (.lit 6), []⟩
  let (c2, eg2) := eg1.addENode ⟨.Prim64 (.lit 2), []⟩
  eg2.addENode ⟨.Prim64 (.bin .mul), [.appId c6, .appId c2]⟩

@[expose] def vjeuxHoistCheck :
    Option (ThetaWord (Sig := stdAlgSig) [] 0 (mkSlottedBin .mul (mkSlottedLit 6) (mkSlottedLit 2))) :=
  vjeuxHoistEGraph.2.checkThetaHoist? (fun _ => none) 0 1 vjeuxHoistEGraph.1
    (mkSlottedBin .mul (mkSlottedLit 6) (mkSlottedLit 2))

theorem vjeuxHoistCheck_some_outer :
    vjeuxHoistCheck.isSome = true ∧
    ∀ w, vjeuxHoistCheck = some w →
      w.outer = .bvBin .mul .nil (.litWord 6#64 .nil) (.litWord 2#64 .nil) := by
  refine ⟨by decide, fun w hw => ?_⟩
  have hDef : (vjeuxHoistCheck.map (fun x => x.outer)) =
      some (Expr.bvBin (Sig := stdAlgSig) .mul .nil (.litWord 6#64 .nil) (.litWord 2#64 .nil)) := by
    rfl
  rw [hw] at hDef
  exact Option.some.inj hDef

/-- Verified `SlottedEGraph` loop-invariant hoisting witness for `6 * 2 = 12` (`BinaryCheck.fork`
digest stride) on `Aurora.Core.Syntax.Term`, establishing `CostLe` and strict `costDynamicWcet` reduction. -/
theorem vjeux_slotted_hoist_12_witness :
    ∃ w, vjeuxHoistCheck = some w ∧
      CostLe (termCostVector3 (hoistedThetaLoopTerm 8 40#64 64#64 w.outer))
             (termCostVector3 (unhoistedThetaLoopTerm 8 40#64 64#64 w.inner)) ∧
      costDynamicWcet (hoistedThetaLoopTerm 8 40#64 64#64 w.outer) <
        costDynamicWcet (unhoistedThetaLoopTerm 8 40#64 64#64 w.inner) ∧
      ∀ st : MachineState,
        (evalSem .nil .nil st (hoistedThetaLoopTerm 8 40#64 64#64 w.outer)).1 = .ok 64#64 st ∧
        (coreTermValObj stdAlgSig [] [] 0 0 (.word 64) .pub).eval
          (unhoistedThetaLoopTerm 8 40#64 64#64 w.inner) (.nil, .nil, st) =
        (coreTermValObj stdAlgSig [] [] 0 0 (.word 64) .pub).eval
          (hoistedThetaLoopTerm 8 40#64 64#64 w.outer) (.nil, .nil, st) := by
  obtain ⟨w, hOk⟩ := Option.isSome_iff_exists.mp vjeuxHoistCheck_some_outer.1
  let cert := slotted_thetaLoop_hoist_rewriteCert (Sig := stdAlgSig) hOk 8 (by decide) 40#64 64#64
  refine ⟨w, hOk, cert.costDom,
    (slotted_thetaLoop_hoist_coreTerm_sound hOk 8 40#64 64#64 .nil vjeuxWitnessMachState).2 (by decide),
    fun st => ⟨?_, cert.sem_eq (.nil, .nil, st)⟩⟩
  rw [vjeuxHoistCheck_some_outer.2 w hOk]
  rfl

/-- Source `SupercompileDrive.Step` for `thetaBankAccumBody 8 2 12`: checks capability `(3, 1, 1/3)`,
loads bank `1` address `24`, adds `12`, stores back, and increments `i : var 0` while `i < 2`. -/
@[expose] def vjeuxAccumDriveStep : Drive.Step :=
  .ite (.ult (.var 0) (.const 2))
    (.capCheck ⟨3, 1, 1, 0, 0⟩ 1 0x01
      (.load 1 1 .b8 (.const 24)
        (.capCheck ⟨3, 1, 3, 0, 0⟩ 1 0x03
          (.store 1 .b8 (.const 24) (.add (.var 1) (.const 12))
            (.ret (.inl (.word (.add (.var 0) (.const 1)))))))))
    (.ret (.inr (.word (.const 2))))

/-- Supercompiled 2-iteration unrolled residual `Step` produced by `Drive.drive`. -/
@[expose] def vjeuxUnrolled2TileStep : Drive.Step :=
  Drive.drive 0 1 vjeuxAccumDriveStep (.word (.const 0)) 8

set_option maxRecDepth 16384 in
theorem vjeuxUnrolled2Tile_checked :
    Drive.checkRoot 0 1 vjeuxAccumDriveStep (.word (.const 0)) 8 vjeuxUnrolled2TileStep = true ∧
    vjeuxUnrolled2TileStep.depth = 2 := by
  decide

/-- Soundness of the supercompiled 2-iteration unrolled tile against the source loop for every
machine state `st` and environment `ρ`. -/
theorem vjeuxUnrolled2Tile_sound (ρ : Nat → UInt64) (st : MachineState) :
    vjeuxUnrolled2TileStep.run 0 ρ st =
      Drive.loopRun (Drive.srcStep 0 vjeuxAccumDriveStep ρ) Drive.UVal.inr 8 (.word 0) st :=
  Drive.checkRoot_sound 0 1 vjeuxAccumDriveStep ρ (.word (.const 0)) 8 vjeuxUnrolled2TileStep
    vjeuxUnrolled2Tile_checked.1 ρ st (fun _ h => False.elim (Nat.not_lt_zero _ h))

/-- Physical 1-fold `MachineState` transition writing `oldCell + accWord.toBitVec` into bank `1`
byte address `24#64` and debiting `2` memory-operation meter units (`load` + `store`). -/
@[expose] def bankAccumFoldStep (st : MachineState) (accWord : UInt64) : MachineState :=
  let loaded := ByteWidth.b8.maskWord64 (st.mem 1 24#64)
  let wVal := ByteWidth.b8.maskWord64 (loaded + accWord.toBitVec)
  let mem' : Nat → BitVec 64 → BitVec 64 :=
    fun spc adr =>
      if spc == 1 && decide (adr.toNat = BitVec.toNat 24#64) then wVal
      else st.mem spc adr
  { st with mem := mem', meter := (st.meter - 1) - 1 }

/-- Iterate `bankAccumFoldStep` for `n` folds of constant word `stride`. -/
@[expose] def bankAccumIterSteps (stride : UInt64) : Nat → MachineState → MachineState
  | 0, st => st
  | n + 1, st => bankAccumIterSteps stride n (bankAccumFoldStep st stride)

private theorem bankAccumIterSteps_add (stride : UInt64) :
    (a b : Nat) → (st : MachineState) →
    bankAccumIterSteps stride (a + b) st =
      bankAccumIterSteps stride b (bankAccumIterSteps stride a st)
  | 0, b, st => by rw [Nat.zero_add]; rfl
  | a + 1, b, st => by
    rw [Nat.succ_add]
    exact bankAccumIterSteps_add stride a b (bankAccumFoldStep st stride)

private theorem vjeuxAccumDriveStep_iter (ρ : Nat → UInt64) (i : UInt64) (st : MachineState)
    (hLt : i.toBitVec.ult (2 : UInt64).toBitVec = true)
    (hm0 : (st.meter == 0) = false) (hm1 : (st.meter - 1 == 0) = false) :
    ∃ obs,
      Drive.srcStep 0 vjeuxAccumDriveStep ρ (.word i) st =
        (.ok (.inl (.word (i + 1))) (bankAccumFoldStep st 12), obs) := by
  have hCond : (Drive.Cond.ult (.var 0) (.const 2)).eval (Drive.envOf 0 ρ (.word i)) = true :=
    hLt
  have hCapR : ((1 : Nat) == 1 && decide (u8And 1 0x01 = 0x01)) = true := by decide
  have hCapW : ((1 : Nat) == 1 && decide (u8And 3 0x03 = 0x03)) = true := by decide
  dsimp only [Drive.srcStep, vjeuxAccumDriveStep, Drive.Step.run]
  rw [hCond]
  simp only [hCapR, hCapW, hm0, hm1, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl⟩

private theorem vjeuxAccumDriveStep_done (ρ : Nat → UInt64) (st : MachineState) :
    ∃ obs,
      Drive.srcStep 0 vjeuxAccumDriveStep ρ (.word 2) st =
        (.ok (.inr (.word 2)) st, obs) := by
  have hCond : (Drive.Cond.ult (.var 0) (.const 2)).eval (Drive.envOf 0 ρ (.word 2)) = false := by
    show (2 : UInt64).toBitVec.ult (2 : UInt64).toBitVec = false
    decide
  dsimp only [Drive.srcStep, vjeuxAccumDriveStep, Drive.Step.run]
  rw [hCond]
  exact ⟨_, rfl⟩

/-- Executing the supercompiled 2-iteration unrolled tile `vjeuxUnrolled2TileStep` on any `st`
with `4 ≤ st.meter` produces `.ok (.inr (.word 2)) (bankAccumIterSteps 12 2 st)`. -/
theorem vjeuxUnrolled2Tile_exec_eq (ρ : Nat → UInt64) (st : MachineState)
    (hMeter : 4 ≤ st.meter) :
    (vjeuxUnrolled2TileStep.run 0 ρ st).1 =
      .ok (.inr (.word 2)) (bankAccumIterSteps 12 2 st) := by
  rw [vjeuxUnrolled2Tile_sound ρ st]
  have hm0 : (st.meter == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hm1 : (st.meter - 1 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hm2 : ((bankAccumFoldStep st 12).meter == 0) = false :=
    beq_eq_false_iff_ne.mpr (by dsimp only [bankAccumFoldStep]; omega)
  have hm3 : ((bankAccumFoldStep st 12).meter - 1 == 0) = false :=
    beq_eq_false_iff_ne.mpr (by dsimp only [bankAccumFoldStep]; omega)
  obtain ⟨o0, h0⟩ := vjeuxAccumDriveStep_iter ρ 0 st (by decide) hm0 hm1
  obtain ⟨o1, h1⟩ := vjeuxAccumDriveStep_iter ρ 1 (bankAccumFoldStep st 12) (by decide) hm2 hm3
  obtain ⟨o2, h2⟩ := vjeuxAccumDriveStep_done ρ (bankAccumFoldStep (bankAccumFoldStep st 12) 12)
  change (Drive.loopRun (Drive.srcStep 0 vjeuxAccumDriveStep ρ) Drive.UVal.inr (7 + 1) (.word 0) st).1 = _
  dsimp only [Drive.loopRun]
  rw [h0]
  dsimp only
  change (Drive.loopRun (Drive.srcStep 0 vjeuxAccumDriveStep ρ) Drive.UVal.inr (6 + 1) (.word 1)
    (bankAccumFoldStep st 12)).1 = _
  dsimp only [Drive.loopRun]
  rw [h1]
  dsimp only
  change (Drive.loopRun (Drive.srcStep 0 vjeuxAccumDriveStep ρ) Drive.UVal.inr (5 + 1) (.word 2)
    (bankAccumFoldStep (bankAccumFoldStep st 12) 12)).1 = _
  dsimp only [Drive.loopRun]
  rw [h2]
  rfl

/-- The outcome of a word-valued `thetaLoop` read as the outcome of the residual loop that
exits through `inr`: a returned word `v` is `.inr (.word v)`, and a trap is the same trap. -/
@[expose] def wordLoopOutcome :
    Aurora.Core.Syntax.StepOutcome (BitVec 64) → Aurora.Core.Syntax.StepOutcome Drive.UVal
  | .ok v s => .ok (.inr (.word (UInt64.ofBitVec v))) s
  | .trapped r s => .trapped r s

private theorem wordLoopOutcome_ok_inv {out : Aurora.Core.Syntax.StepOutcome (BitVec 64)}
    {w : UInt64} {s : MachineState}
    (h : Aurora.Prelude.StepOutcome.ok (Drive.UVal.inr (Drive.UVal.word w)) s =
      wordLoopOutcome out) :
    out = .ok w.toBitVec s := by
  cases out with
  | ok v t =>
    have h' : Aurora.Prelude.StepOutcome.ok (Drive.UVal.inr (Drive.UVal.word w)) s =
        Aurora.Prelude.StepOutcome.ok
          (Drive.UVal.inr (Drive.UVal.word (UInt64.ofBitVec v))) t := h
    injection h' with hv hs
    have hw : w = UInt64.ofBitVec v := Drive.UVal.word.inj (Drive.UVal.inr.inj hv)
    subst hw
    subst hs
    rfl
  | trapped r t =>
    have h' : Aurora.Prelude.StepOutcome.ok (Drive.UVal.inr (Drive.UVal.word w)) s =
        (Aurora.Prelude.StepOutcome.trapped r t :
          Aurora.Prelude.StepOutcome Drive.UVal MachineState) := h
    cases h'

/-- Reading a word-state loop body as a `Drive.Step` commutes with running the loop, on
every outcome. The residual loop returns `.inr (.word v)` in state `s` exactly when the
`thetaLoop` returns `v` in `s`, and it traps exactly when the `thetaLoop` traps, with the
same reason and state. Running out of fuel is one of the traps. -/
private theorem driveLoopRun_fst_eq_runThetaLoop
    (step : Term stdAlgSig [] [⟨.word 64, .lin, .pub⟩] 0 0 (.sum (.word 64) (.word 64)) .pub)
    {cont : Term stdAlgSig [] [⟨.word 64, .lin, .pub⟩] 0 0 (.word 64) .pub}
    (hCont : ∀ (v : BitVec 64) (sDone : MachineState),
      (evalSem .nil (.cons (mkEntryVal (ty := .word 64) (sec := .pub) .lin v) .nil) sDone cont).1 =
        .ok v sDone)
    (S : Drive.Step)
    (hRead : Drive.readTerm [] [some (.word (.var 0))] 1 step = some S) :
    (fuel : Nat) → (acc : BitVec 64) → (st : MachineState) →
    (Drive.loopRun (Drive.srcStep 0 S (fun _ => 0)) Drive.UVal.inr fuel
      (.word (UInt64.ofBitVec acc)) st).1 =
    wordLoopOutcome (runThetaLoop
      (fun a curSt =>
        evalSem .nil (.cons (mkEntryVal (ty := .word 64) (sec := .pub) .lin a) .nil) curSt step)
      (fun doneVal sDone =>
        evalSem .nil (.cons (mkEntryVal (ty := .word 64) (sec := .pub) .lin doneVal) .nil) sDone cont)
      fuel acc st).1
  | 0, _, _ => rfl
  | k + 1, acc, st => by
    have hStepEq :=
      Drive.readTerm_sound 0 step [] [some (.word (.var 0))] 1 S
        (Drive.envOf 0 (fun _ => 0) (.word (UInt64.ofBitVec acc)))
        .nil (.cons (mkEntryVal (ty := .word 64) (sec := .pub) .lin acc) .nil) st hRead
        (fun ρ' ag => by
          refine ⟨trivial, fun s x hs hx => ?_, trivial⟩
          obtain rfl : s = .word (.var 0) := (Option.some.inj hs).symm
          have hxEq : x = acc :=
            Drive.entryVal?_mk (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .lin acc x hx
          rw [hxEq, Drive.enc_word64 (Sig := stdAlgSig) acc]
          show Drive.UVal.word (UInt64.ofBitVec acc) = Drive.UVal.word (ρ' 0)
          rw [← ag 0 Nat.zero_lt_one]
          rfl)
    have hStepFst :
        (Drive.encOut (.sum (.word 64) (.word 64))
          (evalSem .nil (.cons (mkEntryVal (ty := .word 64) (sec := .pub) .lin acc) .nil)
            st step)).1 =
        (Drive.srcStep 0 S (fun _ => 0) (.word (UInt64.ofBitVec acc)) st).1 :=
      congrArg Prod.fst hStepEq
    dsimp only [runThetaLoop, Drive.loopRun]
    cases hEv : evalSem .nil (.cons (mkEntryVal (ty := .word 64) (sec := .pub) .lin acc) .nil) st step with
    | mk stepOut stepObs =>
      rw [hEv] at hStepFst
      cases stepOut with
      | trapped reason sTr =>
        dsimp only [Drive.encOut] at hStepFst
        cases hSrc : Drive.srcStep 0 S (fun _ => 0) (.word (UInt64.ofBitVec acc)) st with
        | mk srcOut srcObs =>
          rw [hSrc] at hStepFst
          dsimp only at hStepFst
          subst hStepFst
          rfl
      | ok sumVal sNext =>
        cases sumVal with
        | inl nextAcc =>
          dsimp only [Drive.encOut, Drive.enc] at hStepFst
          rw [Drive.ofNat_toNat64 nextAcc] at hStepFst
          cases hSrc : Drive.srcStep 0 S (fun _ => 0) (.word (UInt64.ofBitVec acc)) st with
          | mk srcOut srcObs =>
            rw [hSrc] at hStepFst
            dsimp only at hStepFst
            subst hStepFst
            exact driveLoopRun_fst_eq_runThetaLoop step hCont S hRead k nextAcc sNext
        | inr doneVal =>
          dsimp only [Drive.encOut, Drive.enc] at hStepFst
          rw [Drive.ofNat_toNat64 doneVal] at hStepFst
          cases hSrc : Drive.srcStep 0 S (fun _ => 0) (.word (UInt64.ofBitVec acc)) st with
          | mk srcOut srcObs =>
            rw [hSrc] at hStepFst
            dsimp only at hStepFst
            subst hStepFst
            exact (congrArg wordLoopOutcome (hCont doneVal sNext)).symm

/-- The direction the loop reader uses: a residual loop that returns `.inr (.word outW)`
is a `thetaLoop` that returns `outW`. It is the success case of
`driveLoopRun_fst_eq_runThetaLoop`. -/
private theorem runThetaLoop_ok_of_driveLoopRun_ok
    (step : Term stdAlgSig [] [⟨.word 64, .lin, .pub⟩] 0 0 (.sum (.word 64) (.word 64)) .pub)
    {cont : Term stdAlgSig [] [⟨.word 64, .lin, .pub⟩] 0 0 (.word 64) .pub}
    (hCont : ∀ (v : BitVec 64) (sDone : MachineState),
      (evalSem .nil (.cons (mkEntryVal (ty := .word 64) (sec := .pub) .lin v) .nil) sDone cont).1 =
        .ok v sDone)
    (S : Drive.Step)
    (hRead : Drive.readTerm [] [some (.word (.var 0))] 1 step = some S)
    (fuel : Nat) (acc : BitVec 64) (st : MachineState)
    {outW : UInt64} {st' : MachineState}
    (hLoop : (Drive.loopRun (Drive.srcStep 0 S (fun _ => 0)) Drive.UVal.inr fuel
      (.word (UInt64.ofBitVec acc)) st).1 = .ok (.inr (.word outW)) st') :
    (runThetaLoop
      (fun a curSt =>
        evalSem .nil (.cons (mkEntryVal (ty := .word 64) (sec := .pub) .lin a) .nil) curSt step)
      (fun doneVal sDone =>
        evalSem .nil (.cons (mkEntryVal (ty := .word 64) (sec := .pub) .lin doneVal) .nil) sDone cont)
      fuel acc st).1 = .ok outW.toBitVec st' :=
  wordLoopOutcome_ok_inv
    (hLoop.symm.trans (driveLoopRun_fst_eq_runThetaLoop step hCont S hRead fuel acc st))

@[expose] def readIdWordCont {b : Ty stdAlgSig} {p : Nat} :
    (cont : Term stdAlgSig [] [⟨b, .lin, .pub⟩] p 0 (.word 64) .pub) →
    Option { hb : b = .word 64 //
      ∀ (v : (Ty.word (Sig := stdAlgSig) 64).denote) (sDone : MachineState),
        (evalSem .nil (.cons (mkEntryVal (ty := b) (sec := .pub) .lin (cast (congrArg Ty.denote hb.symm) v)) .nil)
          sDone cont).1 = .ok v sDone }
  | .ret _ (.deltaVar (.here _ _ .nil)) => some ⟨rfl, fun _ _ => rfl⟩
  | _ => none

@[expose] def readLitWord64Init {Δ₁ : List (BindEntry stdAlgSig)} {a : Ty stdAlgSig} :
    (init : Expr stdAlgSig [] Δ₁ a .pub) →
    Option (PSigma fun (ha : a = .word 64) =>
      { w : UInt64 // ∀ (δ : DeltaEnv Δ₁), cast (congrArg Ty.denote ha) (evalExpr .nil δ init) = w.toBitVec })
  | .litWord (w := 64) bv .nil => some ⟨rfl, ⟨UInt64.ofBitVec bv, fun _ => rfl⟩⟩
  | _ => none

@[expose] def readWordThetaTerm :
    (tm : Term stdAlgSig [] [] 0 0 (.word 64) .pub) →
    Option { cfg : Drive.Step × Nat × UInt64 //
      ∀ (st : MachineState) (outW : UInt64) (st' : MachineState),
        (Drive.loopRun (Drive.srcStep 0 cfg.1 (fun _ => 0)) Drive.UVal.inr cfg.2.1
          (.word cfg.2.2) st).1 = .ok (.inr (.word outW)) st' →
        (evalSem .nil .nil st tm).1 = .ok outW.toBitVec st' }
  | .thetaLoop (phaseStride := 0) fuel .nil init step cont =>
    match readLitWord64Init init, readIdWordCont cont with
    | some ⟨ha, ⟨initW, hInit⟩⟩, some ⟨hb, hCont⟩ => by
      subst ha; subst hb
      exact (Drive.readTerm [] [some (.word (.var 0))] 1 step).attach.map fun ⟨S, hRead⟩ =>
        ⟨(S, fuel, initW), fun st outW st' hLoop => by
          dsimp only [evalSem, splitDeltaEnv, runStridedThetaLoop]
          have hInitEq : evalExpr .nil .nil init = initW.toBitVec := hInit .nil
          rw [hInitEq]
          exact runThetaLoop_ok_of_driveLoopRun_ok step hCont S hRead fuel initW.toBitVec st hLoop⟩
    | _, _ => none
  | _ => none

/-- Proof-carrying `Drive` loop reader on `ElaboratedTerm []`. -/
@[expose] def readElabWordTheta (e : ElaboratedTerm []) :
    Option { cfg : Drive.Step × Nat × UInt64 //
      ∀ (st : MachineState) (outW : UInt64) (st' : MachineState),
        (Drive.loopRun (Drive.srcStep 0 cfg.1 (fun _ => 0)) Drive.UVal.inr cfg.2.1
          (.word cfg.2.2) st).1 = .ok (.inr (.word outW)) st' →
        ∃ (v : e.ty.toCore.denote),
          (evalSem .nil .nil st e.term).1 = .ok v st' ∧
          (e.ty.toCore.encodeWords v).toArray =
            ((Ty.word (Sig := stdAlgSig) 64).encodeWords outW.toBitVec).toArray } :=
  match e with
  | ⟨.word64, .pub, 0, 0, _, tm⟩ =>
    (readWordThetaTerm tm).map fun ⟨cfg, hPf⟩ =>
      ⟨cfg, fun st outW st' hLoop => ⟨outW.toBitVec, hPf st outW st' hLoop, rfl⟩⟩
  | _ => none

private theorem thetaBankAccum_readWordTheta0 :
    (match elabSurfTerm [] (thetaBankAccumBody 8 2 12) with
     | .ok e => (readElabWordTheta e).map Subtype.val
     | .error _ => none) = some (vjeuxAccumDriveStep, 8, 0) :=
  rfl

/-- **Bridge Theorem (`thetaBankAccum_evalSem_eq_unrolled2Tile`):**
Through `Drive.readTerm_sound` and `Drive.checkRoot_sound` (`vjeuxUnrolled2Tile_sound`),
evaluating `thetaBankAccumBody 8 2 12` via `evalSem` on any `st` with `4 ≤ st.meter` produces the
**exact same** `MachineState` `bankAccumIterSteps 12 2 st` and return word `#[2]` as the
supercompiled 2-iteration unrolled tile `vjeuxUnrolled2TileStep`! -/
theorem thetaBankAccum_evalSem_eq_unrolled2Tile
    (st : MachineState) (hMeter : 4 ≤ st.meter)
    (e : ElaboratedTerm [])
    (hElab : elabSurfTerm [] (thetaBankAccumBody 8 2 12) = .ok e) :
    ∃ (v : e.ty.toCore.denote),
      (evalSem .nil .nil st e.term).1 = .ok v (bankAccumIterSteps 12 2 st) ∧
      (e.ty.toCore.encodeWords v).toArray = #[2] ∧
      (vjeuxUnrolled2TileStep.run 0 (fun _ => 0) st).1 =
        .ok (.inr (.word 2)) (bankAccumIterSteps 12 2 st) := by
  have hRd := thetaBankAccum_readWordTheta0
  rw [hElab] at hRd
  dsimp only at hRd
  obtain ⟨⟨cfg, hSound⟩, _, hCfgEq⟩ := Option.map_eq_some_iff.mp hRd
  subst hCfgEq
  have hTile := vjeuxUnrolled2Tile_exec_eq (fun _ => 0) st hMeter
  have hLoop :=
    (congrArg Prod.fst (vjeuxUnrolled2Tile_sound (fun _ => 0) st)).symm.trans hTile
  obtain ⟨v, hEv, hWords⟩ := hSound st 2 (bankAccumIterSteps 12 2 st) hLoop
  have hEnc2 : ((Ty.word (Sig := stdAlgSig) 64).encodeWords (2 : UInt64).toBitVec).toArray = #[2] := by
    decide
  exact ⟨v, hEv, hWords.trans hEnc2, hTile⟩

/-! ### 2.2 Explicit 3-Level Skew Tower `A_loop ← U_tile → M_tree ← L_zipper → C_arena` -/

/-- Live source states in `A_loop`: holds the current `MachineState` and loop iteration count. -/
structure LoopAbsState where
  mach : MachineState
  iter : Nat

@[expose] def loopRetWords (s : LoopAbsState) : Array UInt64 :=
  if s.iter == 0 then #[] else #[UInt64.ofNat s.iter]

/-- Live transition in `A_loop`: advances `iter` by `delta` and physically steps `mach` by
`bankAccumIterSteps 12 delta` (`load` + `+ 12` + `store` + `- 2` meter per iteration). -/
structure LoopAbsHom (s₁ s₂ : LoopAbsState) : Type where
  delta  : Nat
  iterEq : s₂.iter = s₁.iter + delta
  machEq : s₂.mach = bankAccumIterSteps 12 delta s₁.mach

theorem loopAbsHom_ext {s₁ s₂ : LoopAbsState} {f g : LoopAbsHom s₁ s₂}
    (h : f.delta = g.delta) : f = g := by
  cases f; cases g
  dsimp only at h
  subst h
  rfl

@[expose] def loopAbstractCat : CompCat where
  State := LoopAbsState
  Hom   := LoopAbsHom
  id s  := ⟨0, (Nat.add_zero s.iter).symm, rfl⟩
  comp f g := ⟨f.delta + g.delta,
    by rw [g.iterEq, f.iterEq, Nat.add_assoc],
    by rw [bankAccumIterSteps_add, ← f.machEq, ← g.machEq]⟩
  id_comp f := loopAbsHom_ext (Nat.zero_add f.delta)
  comp_id f := loopAbsHom_ext (Nat.add_zero f.delta)
  assoc f g h := loopAbsHom_ext (Nat.add_assoc f.delta g.delta h.delta)

/-- Intermediate states in `M_tree`: live `MachineState` paired with completed fold index and
logical inductive tree `MuGIDesc BinaryCheck.desc ()`. -/
structure TreeMidState where
  mach : MachineState
  iter : Nat
  tree : MuGIDesc Zipper.BinaryCheck.desc ()

@[expose] def treeDigestWord (t : MuGIDesc Zipper.BinaryCheck.desc ()) : UInt64 :=
  Zipper.spec Zipper.BinaryCheck.layout Zipper.BinaryCheck.digest t 0

@[expose] def treeRetWords (m : TreeMidState) : Array UInt64 :=
  if m.iter == 0 then #[] else #[UInt64.ofNat m.iter]

structure TreeMidHom (m₁ m₂ : TreeMidState) : Type where
  folds    : Nat
  sameTree : m₂.tree = m₁.tree
  iterEq   : m₂.iter = m₁.iter + folds
  machEq   : m₂.mach = bankAccumIterSteps (treeDigestWord m₁.tree) folds m₁.mach

theorem treeMidHom_ext {m₁ m₂ : TreeMidState} {f g : TreeMidHom m₁ m₂}
    (h : f.folds = g.folds) : f = g := by
  cases f; cases g
  dsimp only at h
  subst h
  rfl

@[expose] def treeMiddleCat : CompCat where
  State := TreeMidState
  Hom   := TreeMidHom
  id m  := ⟨0, rfl, (Nat.add_zero m.iter).symm, rfl⟩
  comp f g := ⟨f.folds + g.folds, g.sameTree.trans f.sameTree,
    by rw [g.iterEq, f.iterEq, Nat.add_assoc],
    by rw [bankAccumIterSteps_add, ← f.machEq, ← f.sameTree, ← g.machEq]⟩
  id_comp f := treeMidHom_ext (Nat.zero_add f.folds)
  comp_id f := treeMidHom_ext (Nat.add_zero f.folds)
  assoc f g h := treeMidHom_ext (Nat.add_assoc f.folds g.folds h.folds)

@[expose] def treeMiddleCost {x y : treeMiddleCat.State} (f : treeMiddleCat.Hom x y) : Nat :=
  f.folds

theorem fork_digestWord_eq_12 : treeDigestWord Zipper.BinaryCheck.fork = 12 :=
  fork_spec_eq_12

/-- Upper skew implementation `U_tile : SkewImpl loopAbstractCat treeMiddleCat`:
2-iteration unrolled/hoisted tile stage (`vjeuxUnrolled2TileStep` / `slotted_thetaLoop_hoist_rewriteCert`)
whose crossing points exist **only at even 2-iteration tile boundaries** (`iter % 2 = 0`). -/
@[expose] def upperTileBridge : Bridge loopAbstractCat treeMiddleCat where
  B := loopAbstractCat
  abstractLeg := CompFunctor.id loopAbstractCat
  concreteLeg := {
    mapState s := ⟨s.mach, s.iter, Zipper.BinaryCheck.fork⟩
    mapHom f := ⟨f.delta, rfl, f.iterEq, by
      dsimp only
      rw [fork_digestWord_eq_12]
      exact f.machEq⟩
    map_id _ := rfl
    map_comp _ _ := rfl
  }

/-- Structural parity remainder (`0` or `1`, avoiding `WellFounded.fix` in `Nat.mod` during WHNF). -/
@[expose] def mod2 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => mod2 n

private theorem mod2_le_one : (n : Nat) → mod2 n ≤ 1
  | 0 => Nat.zero_le 1
  | 1 => Nat.le_refl 1
  | n + 2 => mod2_le_one n

private theorem mod2_add_self : (n : Nat) → mod2 (n + mod2 n) = 0
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have hEq : (n + 2) + mod2 (n + 2) = (n + mod2 n) + 2 := by
      dsimp only [mod2]
      omega
    rw [hEq]
    exact mod2_add_self n

theorem treeMod2_le_one (z : TreeMidState) : mod2 z.iter ≤ 1 :=
  mod2_le_one z.iter

theorem treeMod2_even {folds : Nat} (r : LoopAbsState) (z : TreeMidState)
    (hIter : z.iter = r.iter + folds) :
    mod2 (r.iter + (folds + mod2 z.iter)) = 0 := by
  rw [← Nat.add_assoc, ← hIter]
  exact mod2_add_self z.iter

@[expose] def upperTileSkew : SkewImpl loopAbstractCat treeMiddleCat where
  bridge           := upperTileBridge
  RealizationPoint := { s : LoopAbsState // mod2 s.iter = 0 }
  ObservationPoint := { s : LoopAbsState // mod2 s.iter = 0 }
  realizeAt r      := r.val
  observeAt o      := o.val

/-- `upperTileSkew` has bounded observability within `1` fold step in `M_tree`: even states need
`0` slack, and odd mid-tile states (`mod2 iter = 1`) advance `z.mach` by `1` fold to close the tile. -/
@[expose] def upperTileObservability :
    upperTileSkew.Observability (within treeMiddleCost 1) :=
  fun r {z} f =>
    let rem := mod2 z.iter
    have hRemLe : rem ≤ 1 := treeMod2_le_one z
    have hIterZ : z.iter = r.val.iter + f.folds := f.iterEq
    have hEven : mod2 (r.val.iter + (f.folds + rem)) = 0 :=
      treeMod2_even r.val z hIterZ
    let targetState : LoopAbsState :=
      ⟨bankAccumIterSteps 12 (f.folds + rem) r.val.mach,
       r.val.iter + (f.folds + rem)⟩
    have hTreeFork : z.tree = Zipper.BinaryCheck.fork := f.sameTree
    have hMachZ : z.mach = bankAccumIterSteps 12 f.folds r.val.mach := by
      have hm := f.machEq
      dsimp only [upperTileSkew, upperTileBridge, Bridge.concreteState] at hm
      rwa [fork_digestWord_eq_12] at hm
    { target     := ⟨targetState, hEven⟩
      bridgeRun  := LoopAbsHom.mk (f.folds + rem) rfl rfl
      slack      := TreeMidHom.mk rem hTreeFork.symm
        (by
          show r.val.iter + (f.folds + rem) = z.iter + rem
          have hz : z.iter = r.val.iter + f.folds := f.iterEq
          omega)
        (by
          show bankAccumIterSteps 12 (f.folds + rem) r.val.mach =
            bankAccumIterSteps (treeDigestWord z.tree) rem z.mach
          rw [hTreeFork, fork_digestWord_eq_12, hMachZ, ← bankAccumIterSteps_add])
      slackOk    := ⟨hRemLe⟩
      accountsEq := treeMidHom_ext rfl }

/-- Concrete pointer-reversing `CreditZipper` machine state in `C_arena`:
holds the live `MachineState` (whose bank `1` cell `24#64` and `meter` are physically updated upon
each completed 7-step pointer-reversing root exit), the live `Zipper.State` (`Array UInt64` slab),
`completedFolds`, and `zipperStep`. -/
structure ZipperConcState where
  mach           : MachineState
  zipper         : Zipper.State
  completedFolds : Nat
  zipperStep     : Nat

@[expose] def zipperConcRetWords (c : ZipperConcState) : Array UInt64 :=
  if c.completedFolds == 0 then #[] else #[UInt64.ofNat c.completedFolds]

/-- Single executable concrete tick of the pointer-reversing `CreditZipper` machine:
- Steps `c.zipper` via `Zipper.step BinaryCheck.digest`;
- For `c.zipperStep + 1 < 7`, mutates child pointers in `c.zipper.store` while leaving `c.mach` untouched;
- At the 7th step (`c.zipperStep + 1 == 7`), writes `oldCell + zNext.acc.toBitVec` into
  `c.mach.mem 1 24#64` (`bankAccumFoldStep c.mach zNext.acc`), increments `completedFolds`, and
  re-enters at root `0` on the physically restored `zNext.store`! -/
@[expose] def zipperMachineStep (c : ZipperConcState) : ZipperConcState :=
  let zNext := Zipper.step Zipper.BinaryCheck.digest c.zipper
  if c.zipperStep + 1 < 7 then
    { mach           := c.mach
      zipper         := zNext
      completedFolds := c.completedFolds
      zipperStep     := c.zipperStep + 1 }
  else
    { mach           := bankAccumFoldStep c.mach zNext.acc
      zipper         := Zipper.enter zNext.store 0 0 0 0
      completedFolds := c.completedFolds + 1
      zipperStep     := 0 }

/-- Iterate `zipperMachineStep` for `ticks` concrete machine ticks. -/
@[expose] def zipperMachineRun : Nat → ZipperConcState → ZipperConcState
  | 0, c => c
  | n + 1, c => zipperMachineRun n (zipperMachineStep c)

private theorem zipperMachineRun_add :
    (a b : Nat) → (c : ZipperConcState) →
    zipperMachineRun (a + b) c = zipperMachineRun b (zipperMachineRun a c)
  | 0, b, c => by rw [Nat.zero_add]; rfl
  | a + 1, b, c => by
    rw [Nat.succ_add]
    exact zipperMachineRun_add a b (zipperMachineStep c)

/-- Concrete transition in `C_arena`: constrained by actual execution `c₂ = zipperMachineRun ticks c₁`. -/
structure ZipperConcHom (c₁ c₂ : ZipperConcState) : Type where
  ticks : Nat
  runEq : c₂ = zipperMachineRun ticks c₁

theorem zipperConcHom_ext {c₁ c₂ : ZipperConcState} {f g : ZipperConcHom c₁ c₂}
    (h : f.ticks = g.ticks) : f = g := by
  cases f; cases g
  dsimp only at h
  subst h
  rfl

@[expose] def zipperConcreteCat : CompCat where
  State := ZipperConcState
  Hom   := ZipperConcHom
  id c  := ⟨0, rfl⟩
  comp f g := ⟨f.ticks + g.ticks, by rw [zipperMachineRun_add, ← f.runEq, ← g.runEq]⟩
  id_comp f := zipperConcHom_ext (Nat.zero_add f.ticks)
  comp_id f := zipperConcHom_ext (Nat.add_zero f.ticks)
  assoc f g h := zipperConcHom_ext (Nat.add_assoc f.ticks g.ticks h.ticks)

@[expose] def zipperConcreteCost {x y : zipperConcreteCat.State}
    (f : zipperConcreteCat.Hom x y) : Nat :=
  f.ticks

/-- Bridge state of `L_zipper`: holds live `mach : MachineState`,
`completedFolds`, and in-flight pointer-reversal step `zipperStep < 7`. -/
structure ZipperBridgeState where
  mach           : MachineState
  completedFolds : Nat
  zipperStep     : Nat
  stepLt7        : zipperStep < 7

@[expose] def concOfBridge (b : ZipperBridgeState) : ZipperConcState where
  mach           := b.mach
  zipper         := Zipper.run Zipper.BinaryCheck.digest b.zipperStep
                      (Zipper.enter vjeuxReadySlab 0 0 0 0)
  completedFolds := b.completedFolds
  zipperStep     := b.zipperStep

@[expose] def advanceZipperBridgeStep : ZipperBridgeState → ZipperBridgeState
  | ⟨mach, folds, step, _⟩ =>
    if h : step + 1 < 7 then
      ⟨mach, folds, step + 1, h⟩
    else
      ⟨bankAccumFoldStep mach (treeDigestWord Zipper.BinaryCheck.fork),
       folds + 1, 0, by decide⟩

@[expose] def advanceZipperBridge : Nat → ZipperBridgeState → ZipperBridgeState
  | 0, b => b
  | n + 1, b => advanceZipperBridge n (advanceZipperBridgeStep b)

@[expose] def bridgeFoldCount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, s =>
    if s + 1 < 7 then bridgeFoldCount n (s + 1)
    else bridgeFoldCount n 0 + 1

@[expose] def remToSeven : Nat → Nat
  | 0 => 0
  | k + 1 => 7 - (k + 1)

theorem advanceZipperBridge_add :
    (a b : Nat) → (s : ZipperBridgeState) →
    advanceZipperBridge (a + b) s = advanceZipperBridge b (advanceZipperBridge a s)
  | 0, b, s => by rw [Nat.zero_add]; rfl
  | a + 1, b, s => by
    rw [Nat.succ_add]
    exact advanceZipperBridge_add a b (advanceZipperBridgeStep s)

theorem bridgeFoldCount_add :
    (a b : Nat) → (s : ZipperBridgeState) →
    bridgeFoldCount (a + b) s.zipperStep =
      bridgeFoldCount a s.zipperStep +
        bridgeFoldCount b (advanceZipperBridge a s).zipperStep
  | 0, b, s => by rw [Nat.zero_add, bridgeFoldCount, Nat.zero_add]; rfl
  | a + 1, b, ⟨mach, folds, step, _⟩ => by
    rw [Nat.succ_add]
    dsimp only [bridgeFoldCount, advanceZipperBridge, advanceZipperBridgeStep]
    by_cases hLt : step + 1 < 7
    · simp only [hLt, ↓reduceIte, ↓reduceDIte]
      exact bridgeFoldCount_add a b ⟨mach, folds, step + 1, hLt⟩
    · simp only [hLt, ↓reduceIte, ↓reduceDIte]
      have ih :=
        bridgeFoldCount_add a b
          ⟨bankAccumFoldStep mach (treeDigestWord Zipper.BinaryCheck.fork),
           folds + 1, 0, by decide⟩
      dsimp only at ih
      omega

theorem advanceZipperBridge_spec :
    (ticks : Nat) → (b : ZipperBridgeState) →
    (advanceZipperBridge ticks b).completedFolds =
      b.completedFolds + bridgeFoldCount ticks b.zipperStep ∧
    (advanceZipperBridge ticks b).mach =
      bankAccumIterSteps (treeDigestWord Zipper.BinaryCheck.fork)
        (bridgeFoldCount ticks b.zipperStep) b.mach
  | 0, b => ⟨(Nat.add_zero b.completedFolds).symm, rfl⟩
  | n + 1, ⟨mach, folds, step, _⟩ => by
    dsimp only [advanceZipperBridge, bridgeFoldCount, advanceZipperBridgeStep]
    by_cases hLt : step + 1 < 7
    · simp only [hLt, ↓reduceIte, ↓reduceDIte]
      exact advanceZipperBridge_spec n ⟨mach, folds, step + 1, hLt⟩
    · simp only [hLt, ↓reduceIte, ↓reduceDIte]
      obtain ⟨hF, hM⟩ :=
        advanceZipperBridge_spec n
          ⟨bankAccumFoldStep mach (treeDigestWord Zipper.BinaryCheck.fork),
           folds + 1, 0, by decide⟩
      dsimp only at hF hM
      exact ⟨by omega, hM⟩

/-- Key data-refinement step: `zipperMachineStep` on `concOfBridge b` agrees with
`advanceZipperBridgeStep b` **because** the 7th pointer-reversing step exits at
`Zipper.leave vjeuxReadySlab 0 0 (Zipper.spec layout digest fork 0)` (restoring `vjeuxReadySlab`
and producing `zNext.acc = treeDigestWord fork`)! -/
private theorem concOfBridge_step : (b : ZipperBridgeState) →
    zipperMachineStep (concOfBridge b) = concOfBridge (advanceZipperBridgeStep b)
  | ⟨_mach, _folds, step, _hLt7⟩ => by
    unfold zipperMachineStep concOfBridge advanceZipperBridgeStep
    dsimp only
    have hStepRun :
        Zipper.step Zipper.BinaryCheck.digest
          (Zipper.run Zipper.BinaryCheck.digest step
            (Zipper.enter vjeuxReadySlab 0 0 0 0)) =
        Zipper.run Zipper.BinaryCheck.digest (step + 1)
          (Zipper.enter vjeuxReadySlab 0 0 0 0) :=
      (Zipper.run_add Zipper.BinaryCheck.digest step 1
        (Zipper.enter vjeuxReadySlab 0 0 0 0)).symm
    by_cases hLt : step + 1 < 7
    · rw [ite_eq_left hLt, dite_eq_left hLt, hStepRun]
    · rw [ite_eq_right hLt, dite_eq_right hLt, hStepRun]
      have h6 : step = 6 := by omega
      rw [h6]
      have hRun7 :
          Zipper.run Zipper.BinaryCheck.digest 7 (Zipper.enter vjeuxReadySlab 0 0 0 0) =
            Zipper.leave vjeuxReadySlab 0 0 (treeDigestWord Zipper.BinaryCheck.fork) := by
        change Zipper.run Zipper.BinaryCheck.digest (2 + 5) (Zipper.enter vjeuxReadySlab 0 0 0 0) = _
        rw [Zipper.run_add]
        exact vjeuxMidZipper2_recovery_and_frame.1
      rw [hRun7]
      rfl

theorem concOfBridge_run :
    (ticks : Nat) → (b : ZipperBridgeState) →
    zipperMachineRun ticks (concOfBridge b) = concOfBridge (advanceZipperBridge ticks b)
  | 0, _ => rfl
  | n + 1, b => by
    dsimp only [zipperMachineRun, advanceZipperBridge]
    rw [concOfBridge_step b]
    exact concOfBridge_run n (advanceZipperBridgeStep b)

theorem advanceZipperBridge_rem_zero (b : ZipperBridgeState) :
    (advanceZipperBridge (remToSeven b.zipperStep) b).zipperStep = 0 := by
  rcases b with ⟨mach, folds, step, hLt⟩
  match step, hLt with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl

structure ZipperBridgeHom (b₁ b₂ : ZipperBridgeState) : Type where
  ticks : Nat
  advEq : b₂ = advanceZipperBridge ticks b₁

theorem zipperBridgeHom_ext {b₁ b₂ : ZipperBridgeState} {f g : ZipperBridgeHom b₁ b₂}
    (ht : f.ticks = g.ticks) : f = g := by
  cases f; cases g
  dsimp only at ht
  subst ht
  rfl

@[expose] def zipperBridgeCat : CompCat where
  State := ZipperBridgeState
  Hom   := ZipperBridgeHom
  id _  := ⟨0, rfl⟩
  comp f g := ⟨f.ticks + g.ticks, by rw [advanceZipperBridge_add, ← f.advEq, ← g.advEq]⟩
  id_comp f := zipperBridgeHom_ext (Nat.zero_add f.ticks)
  comp_id f := zipperBridgeHom_ext (Nat.add_zero f.ticks)
  assoc f g h := zipperBridgeHom_ext (Nat.add_assoc f.ticks g.ticks h.ticks)

@[expose] def lowerZipperBridge : Bridge treeMiddleCat zipperConcreteCat where
  B := zipperBridgeCat
  abstractLeg := {
    mapState b := ⟨b.mach, b.completedFolds, Zipper.BinaryCheck.fork⟩
    mapHom {b₁ b₂} f :=
      let q := bridgeFoldCount f.ticks b₁.zipperStep
      have hSpec := advanceZipperBridge_spec f.ticks b₁
      ⟨q, rfl,
       by rcases f with ⟨t, rfl⟩; exact hSpec.1,
       by rcases f with ⟨t, rfl⟩; exact hSpec.2⟩
    map_id _ := treeMidHom_ext rfl
    map_comp {b₁ _ _} f g :=
      treeMidHom_ext (by
        rcases f with ⟨tf, rfl⟩
        exact bridgeFoldCount_add tf g.ticks b₁)
  }
  concreteLeg := {
    mapState := concOfBridge
    mapHom {b₁ _} f := ⟨f.ticks, by
      rcases f with ⟨t, rfl⟩
      exact (concOfBridge_run t b₁).symm⟩
    map_id _ := rfl
    map_comp _ _ := rfl
  }

/-- Lower skew implementation `L_zipper : SkewImpl treeMiddleCat zipperConcreteCat`:
`RealizationPoint` and `ObservationPoint` require `zipperStep = 0` (where `StoreTyped` holds on
`vjeuxReadySlab`), whereas intermediate steps `0 < m < 7` reverse child pointers in place! -/
@[expose] def lowerZipperSkew : SkewImpl treeMiddleCat zipperConcreteCat where
  bridge           := lowerZipperBridge
  RealizationPoint := { b : ZipperBridgeState // b.zipperStep = 0 }
  ObservationPoint := { b : ZipperBridgeState // b.zipperStep = 0 }
  realizeAt r      := r.val
  observeAt o      := o.val

/-- `lowerZipperSkew` observes any in-flight pointer-reversed concrete state within `≤ 6`
zipper steps of recovery slack (for `m = 2`, `slack = 5` steps!). -/
@[expose] def lowerZipperObservability :
    lowerZipperSkew.Observability (within zipperConcreteCost 6) :=
  fun r {z} f =>
    let bMid := advanceZipperBridge f.ticks r.val
    let remTicks := remToSeven bMid.zipperStep
    have hRemLe6 : remTicks ≤ 6 := by
      dsimp only [remTicks]
      cases bMid.zipperStep with
      | zero => exact Nat.zero_le 6
      | succ k => dsimp only [remToSeven]; omega
    let oState := advanceZipperBridge remTicks bMid
    have hZero : oState.zipperStep = 0 := advanceZipperBridge_rem_zero bMid
    have hZEq : z = concOfBridge bMid :=
      f.runEq.trans (concOfBridge_run f.ticks r.val)
    { target     := ⟨oState, hZero⟩
      bridgeRun  := ZipperBridgeHom.mk (f.ticks + remTicks)
        (advanceZipperBridge_add f.ticks remTicks r.val).symm
      slack      := ZipperConcHom.mk remTicks (by
        show concOfBridge oState = zipperMachineRun remTicks z
        rw [hZEq, concOfBridge_run])
      slackOk    := ⟨hRemLe6⟩
      accountsEq := zipperConcHom_ext rfl }

/-- Stacked 2-stage Vjeux skew tower `(B₁ × B₂) ↓ Δ_M`:
`upperTileSkew` (2-iteration unrolled/hoisted loop tiles) stacked over `lowerZipperSkew`
(stackless pointer-reversing `UnboxedArena` `CreditZipper` machine). -/
@[expose] def vjeuxZipperTower : SkewImpl loopAbstractCat zipperConcreteCat :=
  upperTileSkew.stack lowerZipperSkew (within treeMiddleCost 1) (within treeMiddleCost 1)

@[expose] def vjeuxZipperTowerObservability :
    vjeuxZipperTower.Observability (within zipperConcreteCost 6) :=
  observabilityCompose upperTileSkew lowerZipperSkew
    (within treeMiddleCost 1) (within treeMiddleCost 1)
    upperTileObservability lowerZipperObservability

/-- Factored 2-stage simulation `SkewStackSim` for `vjeuxZipperTower` over `thetaBankAccumBody 8 2 12`:
`cMach c := c.mach` and `cRetWords c := zipperConcRetWords c` project the live concrete post-state. -/
@[expose] def vjeuxZipperStackSim :
    SkewStackSim upperTileSkew lowerZipperSkew (thetaBankAccumBody 8 2 12) where
  aMach      := LoopAbsState.mach
  aRetWords  := loopRetWords
  mMach      := TreeMidState.mach
  mRetWords  := treeRetWords
  cMach      := ZipperConcState.mach
  cRetWords  := zipperConcRetWords
  execA {a₀ a₁} f :=
    a₀.iter = 0 ∧ a₁.iter = 2 ∧ f.delta = 2 ∧ 4 ≤ a₀.mach.meter
  execA_sem {a₀ a₁} f hEx e hElab := by
    rcases hEx with ⟨_, hIter2, hDelta2, hMeter4⟩
    obtain ⟨v, hEv, hWords, _⟩ :=
      thetaBankAccum_evalSem_eq_unrolled2Tile a₀.mach hMeter4 e hElab
    refine ⟨v, ?_, ?_⟩
    · rw [f.machEq, hDelta2]
      exact hEv
    · unfold loopRetWords
      rw [hIter2]
      exact hWords.symm
  upperObsEq _ := ⟨rfl, rfl⟩
  lowerObsEq _ := ⟨rfl, rfl⟩

/-- Explicit in-flight out-of-phase `(B₁ × B₂) ↓ Δ_M` state (`st₀ : MachineState`):
- Upper stage `U_tile` is halfway through its 2-iteration unrolled tile
  (`iter = 1, mach = bankAccumFoldStep st₀ 12`);
- Lower stage `L_zipper` is at step `m = 2` of `CreditZipper.run` on traversal #1
  (`completedFolds = 0, mach = st₀`, physical state `vjeuxMidZipper2` where `store[1] = 0` is reversed!);
- Note `U.concreteState ≠ L.abstractState` (`1 ≠ 0`), yet `(B₁ × B₂) ↓ Δ_M` joins both cleanly at
  common future `{ mach := bankAccumIterSteps 12 2 st₀, iter := 2, tree := BinaryCheck.fork }`! -/
@[expose] def vjeuxOutOfPhaseInFlight (st₀ : MachineState) :
    vjeuxZipperTower.bridge.B.State :=
  have hLeftMach :
      bankAccumIterSteps 12 2 st₀ =
        bankAccumIterSteps (treeDigestWord Zipper.BinaryCheck.fork) 1
          (bankAccumFoldStep st₀ 12) := by
    rw [fork_digestWord_eq_12]; rfl
  have hRightMach :
      bankAccumIterSteps 12 2 st₀ =
        bankAccumIterSteps (treeDigestWord Zipper.BinaryCheck.fork) 2 st₀ := by
    rw [fork_digestWord_eq_12]
  { upper  := ⟨bankAccumFoldStep st₀ 12, 1⟩
    lower  := ⟨st₀, 0, 2, by decide⟩
    cospan := {
      vertex := ⟨bankAccumIterSteps 12 2 st₀, 2, Zipper.BinaryCheck.fork⟩
      left   := TreeMidHom.mk 1 rfl rfl hLeftMach
      right  := TreeMidHom.mk 2 rfl rfl hRightMach
    } }

/-- Second explicit in-flight `(B₁ × B₂) ↓ Δ_M` state after `9` physical zipper ticks (`1` completed
fold + `m = 2` of fold #2): both `U_tile` (`iter = 1`, mid-tile) and `L_zipper` (`m = 2`, reversed
pointer `store[1] = 0`) are outside their `ObservationPoint`s, and `5` concrete `zipperMachineStep`
ticks restore `StoreTyped` AND update `cObs.mach` to `bankAccumIterSteps 12 2 st₀`! -/
@[expose] def vjeuxMidTileSecondWalkInFlight (st₀ : MachineState) :
    vjeuxZipperTower.bridge.B.State :=
  have hMach1 :
      bankAccumIterSteps 12 2 st₀ =
        bankAccumIterSteps (treeDigestWord Zipper.BinaryCheck.fork) 1
          (bankAccumFoldStep st₀ 12) := by
    rw [fork_digestWord_eq_12]; rfl
  { upper  := ⟨bankAccumFoldStep st₀ 12, 1⟩
    lower  := ⟨bankAccumFoldStep st₀ 12, 1, 2, by decide⟩
    cospan := {
      vertex := ⟨bankAccumIterSteps 12 2 st₀, 2, Zipper.BinaryCheck.fork⟩
      left   := TreeMidHom.mk 1 rfl rfl hMach1
      right  := TreeMidHom.mk 1 rfl rfl hMach1
    } }

/-! ### 2.3 Which runs of the flagship tower are aligned

`ProgHoare_transportSkew` asks that the trip account for a completed run of the body and that
its observation be aligned. For the flagship tower both are decided by the number of concrete
ticks. The lower stage recovers to the next multiple of seven ticks, that is, to a whole number
`q` of folds. The upper stage then closes its two-fold tile, by one more fold exactly when `q`
is odd. That extra fold is the middle recovery, and the observation is aligned exactly when it
is absent. -/

/-- Zero folds in `M_tree` move neither the machine nor the returned words. -/
theorem vjeuxZipperStackSim_silentAtZero :
    vjeuxZipperStackSim.SilentAtZero treeMiddleCost := by
  intro x y k h0
  have hFolds : k.folds = 0 := h0
  have hIter : y.iter = x.iter := by
    have h := k.iterEq
    rw [hFolds] at h
    exact h
  have hMach : y.mach = x.mach := by
    have h := k.machEq
    rw [hFolds] at h
    exact h
  refine ⟨hMach.symm, ?_⟩
  show treeRetWords x = treeRetWords y
  unfold treeRetWords
  rw [hIter]

/-- One fold changes the returned words: the count of completed folds becomes another word. -/
private theorem treeRetWords_ne_of_one_fold {x y : TreeMidState} (k : TreeMidHom x y)
    (h1 : k.folds = 1) : treeRetWords x ≠ treeRetWords y := by
  rcases x with ⟨xm, xi, xt⟩
  rcases y with ⟨ym, yi, yt⟩
  have hi : yi = xi + 1 := by
    have h := k.iterEq
    rw [h1] at h
    exact h
  subst hi
  intro hEq
  cases xi with
  | zero =>
    have hSize : (0 : Nat) = 1 := congrArg Array.size hEq
    omega
  | succ n =>
    have hL : [UInt64.ofNat (n + 1)] = [UInt64.ofNat (n + 1 + 1)] := congrArg Array.toList hEq
    have hNat := congrArg UInt64.toNat (List.cons.inj hL).1
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat'] at hNat
    omega

/-- The realization point of the flagship tower at a source machine `s`: both stages at
entry, no fold completed and no middle slack. -/
@[expose] def vjeuxEntryPoint (s : MachineState) : vjeuxZipperTower.RealizationPoint :=
  ⟨⟨⟨s, 0, 0, by decide⟩, rfl⟩, ⟨⟨s, 0⟩, rfl⟩,
    treeMiddleCat.id (⟨s, 0, Zipper.BinaryCheck.fork⟩ : TreeMidState), ⟨Nat.zero_le 1⟩⟩

/-- The recovery that the flagship tower chooses after `ticks` concrete zipper ticks from
entry. -/
@[expose] def vjeuxTrip (s : MachineState) (ticks : Nat) :=
  vjeuxZipperTowerObservability (vjeuxEntryPoint s)
    (⟨ticks, rfl⟩ : zipperConcreteCat.Hom
      (vjeuxZipperTower.rConcreteState (vjeuxEntryPoint s))
      (zipperMachineRun ticks (vjeuxZipperTower.rConcreteState (vjeuxEntryPoint s))))

/-- The middle recovery of a trip is the parity of the folds the lower stage has completed at
its observation. -/
theorem vjeuxTrip_middle_cost (s : MachineState) (ticks : Nat) :
    treeMiddleCost (vjeuxTrip s ticks).target.slack =
      mod2 (vjeuxTrip s ticks).target.lowerPt.val.completedFolds :=
  rfl

/-- **Exact alignment invariant of the flagship tower.** For every source machine and every
number of ticks, the composite observation is aligned exactly when its middle recovery is
empty. -/
theorem vjeuxTrip_aligned_iff (s : MachineState) (ticks : Nat) :
    vjeuxZipperStackSim.Aligned (vjeuxTrip s ticks).target ↔
      treeMiddleCost (vjeuxTrip s ticks).target.slack = 0 := by
  constructor
  · intro hAl
    obtain ⟨_, hWords⟩ := hAl
    have hLe : treeMiddleCost (vjeuxTrip s ticks).target.slack ≤ 1 :=
      (vjeuxTrip s ticks).target.ok.down
    rcases Nat.eq_zero_or_pos (treeMiddleCost (vjeuxTrip s ticks).target.slack) with h0 | hPos
    · exact h0
    · have h1 : (vjeuxTrip s ticks).target.slack.folds = 1 :=
        Nat.le_antisymm hLe hPos
      exact absurd hWords (treeRetWords_ne_of_one_fold (vjeuxTrip s ticks).target.slack h1)
  · exact vjeuxZipperStackSim.aligned_of_zero_cost vjeuxZipperStackSim_silentAtZero _

private theorem forall_seven {P : Nat → Prop} (lo : Nat)
    (p0 : P lo) (p1 : P (lo + 1)) (p2 : P (lo + 2)) (p3 : P (lo + 3)) (p4 : P (lo + 4))
    (p5 : P (lo + 5)) (p6 : P (lo + 6)) : ∀ t, lo ≤ t → t ≤ lo + 6 → P t := by
  intro t hLo hHi
  obtain ⟨d, rfl⟩ : ∃ d, t = lo + d := ⟨t - lo, by omega⟩
  have hd : d ≤ 6 := by omega
  match d, hd with
  | 0, _ => exact p0
  | 1, _ => exact p1
  | 2, _ => exact p2
  | 3, _ => exact p3
  | 4, _ => exact p4
  | 5, _ => exact p5
  | 6, _ => exact p6
  | n + 7, h => exact absurd h (by omega)

/-- **Which runs of the flagship tower transport.** From entry on a machine with at least four
units of meter:
- after `8` to `14` ticks the lower stage observes after two folds, the upper stage needs no
  middle recovery, and the trip accounts for the two-iteration run of the body. Both premises
  of `ProgHoare_transportSkew` hold;
- after `1` to `7` ticks the trip accounts for the same two-iteration run on the upper stage,
  while the lower stage observes after one fold. The observation is not aligned, its middle
  recovery is one fold, and the concrete machine returns `#[1]` where the body returns `#[2]`.

So the alignment premise is not implied by the bound on the run, and `8` is the least tick
count at which this tower transports the triple. -/
theorem vjeuxTrip_window (s : MachineState) (hMeter : 4 ≤ s.meter) :
    (∀ ticks, 8 ≤ ticks → ticks ≤ 14 →
      vjeuxZipperStackSim.execA
        (vjeuxZipperTower.bridge.abstractHom (vjeuxTrip s ticks).bridgeRun) ∧
      vjeuxZipperStackSim.Aligned (vjeuxTrip s ticks).target) ∧
    (∀ ticks, 1 ≤ ticks → ticks ≤ 7 →
      vjeuxZipperStackSim.execA
        (vjeuxZipperTower.bridge.abstractHom (vjeuxTrip s ticks).bridgeRun) ∧
      ¬ vjeuxZipperStackSim.Aligned (vjeuxTrip s ticks).target ∧
      treeMiddleCost (vjeuxTrip s ticks).target.slack = 1 ∧
      zipperConcRetWords (vjeuxZipperTower.oConcreteState (vjeuxTrip s ticks).target) =
        #[1]) := by
  refine ⟨forall_seven 8 ?_ ?_ ?_ ?_ ?_ ?_ ?_, forall_seven 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  iterate 7
    exact ⟨⟨rfl, rfl, rfl, hMeter⟩, (vjeuxTrip_aligned_iff s _).mpr rfl⟩
  iterate 7
    exact ⟨⟨rfl, rfl, rfl, hMeter⟩,
      fun hAl => by
        have h10 : (1 : Nat) = 0 := (vjeuxTrip_aligned_iff s _).mp hAl
        omega,
      rfl, rfl⟩

private theorem remToSeven_spec : (k : Nat) → k < 7 →
    (remToSeven k = 0 ∧ k = 0) ∨ (remToSeven k + k = 7 ∧ 0 < k)
  | 0, _ => .inl ⟨rfl, rfl⟩
  | k + 1, h => .inr (by
      show 7 - (k + 1) + (k + 1) = 7 ∧ 0 < k + 1
      omega)

/-- Ticks are conserved: a tick advances the zipper step by one, and a fold takes seven. -/
theorem advanceZipperBridge_ticks :
    (n : Nat) → (b : ZipperBridgeState) →
    (advanceZipperBridge n b).zipperStep + 7 * bridgeFoldCount n b.zipperStep =
      b.zipperStep + n
  | 0, _ => rfl
  | n + 1, ⟨mach, folds, step, hLt7⟩ => by
    dsimp only [advanceZipperBridge, bridgeFoldCount, advanceZipperBridgeStep]
    by_cases hLt : step + 1 < 7
    · simp only [hLt, ↓reduceIte, ↓reduceDIte]
      have ih := advanceZipperBridge_ticks n ⟨mach, folds, step + 1, hLt⟩
      dsimp only at ih
      omega
    · simp only [hLt, ↓reduceIte, ↓reduceDIte]
      have ih := advanceZipperBridge_ticks n
        ⟨bankAccumFoldStep mach (treeDigestWord Zipper.BinaryCheck.fork),
         folds + 1, 0, by decide⟩
      dsimp only at ih
      omega

/-- The lower stage observes after `⌈ticks / 7⌉` completed folds. -/
theorem vjeuxTrip_lower_folds (s : MachineState) (ticks : Nat) :
    (vjeuxTrip s ticks).target.lowerPt.val.completedFolds = (ticks + 6) / 7 := by
  obtain ⟨bMid, hbMid⟩ : ∃ b : ZipperBridgeState,
      b = advanceZipperBridge ticks ⟨s, 0, 0, by decide⟩ := ⟨_, rfl⟩
  have hEq : (vjeuxTrip s ticks).target.lowerPt.val =
      advanceZipperBridge (remToSeven bMid.zipperStep) bMid := by
    rw [hbMid]
    rfl
  have hS1 : bMid.completedFolds = 0 + bridgeFoldCount ticks 0 := by
    rw [hbMid]
    exact (advanceZipperBridge_spec ticks ⟨s, 0, 0, by decide⟩).1
  have hT1 : bMid.zipperStep + 7 * bridgeFoldCount ticks 0 = 0 + ticks := by
    rw [hbMid]
    exact advanceZipperBridge_ticks ticks ⟨s, 0, 0, by decide⟩
  have hS2 := (advanceZipperBridge_spec (remToSeven bMid.zipperStep) bMid).1
  have hT2 := advanceZipperBridge_ticks (remToSeven bMid.zipperStep) bMid
  have hZ := advanceZipperBridge_rem_zero bMid
  have hRem := remToSeven_spec bMid.zipperStep bMid.stepLt7
  have hFolds : (advanceZipperBridge (remToSeven bMid.zipperStep) bMid).completedFolds =
      (ticks + 6) / 7 := by
    omega
  exact (congrArg ZipperBridgeState.completedFolds hEq).trans hFolds

/-- The upper stage observes after the lower fold count rounded up to a whole tile. -/
theorem vjeuxTrip_upper_iter (s : MachineState) (ticks : Nat) :
    (upperTileSkew.oConcreteState (vjeuxTrip s ticks).target.upperPt).iter =
      (ticks + 6) / 7 + mod2 ((ticks + 6) / 7) := by
  have h : (upperTileSkew.oConcreteState (vjeuxTrip s ticks).target.upperPt).iter =
      (vjeuxTrip s ticks).target.lowerPt.val.completedFolds +
        treeMiddleCost (vjeuxTrip s ticks).target.slack :=
    (vjeuxTrip s ticks).target.slack.iterEq
  rw [h, vjeuxTrip_middle_cost s ticks, vjeuxTrip_lower_folds s ticks]

/-- **Exact characterization of the runs that transport.** On a machine with at least four
units of meter, the trip after `ticks` concrete ticks accounts for a completed run of the body
and is aligned exactly for `8 ≤ ticks ≤ 14`: the lower stage has then completed
`⌈ticks / 7⌉ = 2` folds, an even count that fills one tile. -/
theorem vjeuxTrip_transports_iff (s : MachineState) (hMeter : 4 ≤ s.meter) (ticks : Nat) :
    (vjeuxZipperStackSim.execA
        (vjeuxZipperTower.bridge.abstractHom (vjeuxTrip s ticks).bridgeRun) ∧
      vjeuxZipperStackSim.Aligned (vjeuxTrip s ticks).target) ↔
    (8 ≤ ticks ∧ ticks ≤ 14) := by
  constructor
  · rintro ⟨hEx, hAl⟩
    obtain ⟨_, hIter, _, _⟩ := hEx
    have hIter2 : (upperTileSkew.oConcreteState (vjeuxTrip s ticks).target.upperPt).iter = 2 :=
      hIter
    have hUp := vjeuxTrip_upper_iter s ticks
    have hMid : treeMiddleCost (vjeuxTrip s ticks).target.slack = mod2 ((ticks + 6) / 7) :=
      (vjeuxTrip_middle_cost s ticks).trans (congrArg mod2 (vjeuxTrip_lower_folds s ticks))
    have h0 := (vjeuxTrip_aligned_iff s ticks).mp hAl
    omega
  · rintro ⟨h8, h14⟩
    exact (vjeuxTrip_window s hMeter).1 ticks h8 h14

/-- **Transport for every aligned run of the flagship tower.** For every tick count from `8`
to `14`, the recovery that `vjeuxZipperTowerObservability` chooses ends on a concrete machine
state that satisfies the transported postcondition of `thetaBankAccum_hoare_witness`, with the
frame intact and within the meter. The two premises of `ProgHoare_transportSkew` about the
trip come from `vjeuxTrip_window`. They are not assumptions of this theorem. -/
theorem vjeux_transport_aligned_window
    (s : MachineState) (own frame total : UmemView)
    (hSatPre : MachineSat #[] own thetaBankAccumPre)
    (hMeter : 64 ≤ s.meter)
    (hSplit : viewOp own frame = some total)
    (hReal : concreteUmemHeapModel.realizes s total)
    (ticks : Nat) (h8 : 8 ≤ ticks) (h14 : ticks ≤ 14) :
    let trip := vjeuxTrip s ticks
    let cObs := vjeuxZipperTower.oConcreteState trip.target
    zipperConcreteCost trip.slack ≤ 6 ∧
    treeMiddleCost trip.target.slack = 0 ∧
    ∃ (own' total' : UmemView),
      viewOp own' frame = some total' ∧
      concreteUmemHeapModel.realizes cObs.mach total' ∧
      concreteUmemHeapModel.intact frame s cObs.mach ∧
      s.meter ≤ cObs.mach.meter + 64 ∧
      MachineSat (zipperConcRetWords cObs) own' thetaBankAccumPost := by
  intro trip cObs
  obtain ⟨hEx, hAl⟩ :=
    (vjeuxTrip_window s (Nat.le_trans (by decide : 4 ≤ 64) hMeter)).1 ticks h8 h14
  have hTrans := thetaBankAccum_hoare_witness.2.transportSkew upperTileSkew lowerZipperSkew
    vjeuxZipperStackSim treeMiddleCost zipperConcreteCost (fun _ _ => Nat.le_refl _)
    upperTileObservability lowerZipperObservability (vjeuxEntryPoint s)
    (⟨ticks, rfl⟩ : zipperConcreteCat.Hom
      (vjeuxZipperTower.rConcreteState (vjeuxEntryPoint s))
      (zipperMachineRun ticks (vjeuxZipperTower.rConcreteState (vjeuxEntryPoint s))))
    (Nat.le_refl ticks) hEx hAl own frame total ⟨hSatPre, hMeter, hSplit, hReal⟩
  exact ⟨hTrans.1, (vjeuxTrip_aligned_iff s ticks).mp hAl, hTrans.2.2.2⟩

/-- **Flagship End-to-End Theorem A (`flagship_vjeux_creditZipper_end_to_end`):**
Connects loop-verified `ProgHoare` (`thetaBankAccum_hoare_witness`), `Drive`
2-iteration unrolling (`thetaBankAccum_evalSem_eq_unrolled2Tile`), pointer-reversing `UnboxedArena`
`CreditZipper` execution (`zipperMachineRun`), and `ProgHoare.transportSkew`:
1. Neither `upper` (`iter = 1`, mid-tile) nor `lower` (`m = 2`, reversed pointer `store[1] = 0`)
   is at a safe `ObservationPoint`, and `vjeuxOutOfPhaseInFlight` has `U.concreteState ≠ L.abstractState`
   while recording exact common future `{ mach := bankAccumIterSteps 12 2 s, iter := 2, tree := fork }`;
2. Running `9` real concrete `zipperMachineStep` ticks from `r₀` reaches `cMid9` at `completedFolds = 1,
   zipperStep = 2, zipper = vjeuxMidZipper2`, whose slab violates `StoreTyped` for **every** `t, R`;
3. `vjeuxZipperTowerObservability` supplies **exact concrete recovery slack `5` ticks**, advancing
   `cMid9` via `zipperMachineRun 5` to concrete post-state `cObs := vjeuxZipperTower.oConcreteState trip.target`
   where `cObs.zipper.store = vjeuxReadySlab` (`StoreTyped` restored, word `8 = 777` untouched);
4. `ProgHoare.transportSkew` establishes `MachineSat (zipperConcRetWords cObs) own' thetaBankAccumPost`,
   `concreteUmemHeapModel.realizes cObs.mach total'`, and `concreteUmemHeapModel.intact frame s cObs.mach`
   **directly on the concrete machine post-state `cObs.mach`**! -/
theorem flagship_vjeux_creditZipper_end_to_end
    (s : MachineState) (own frame total : UmemView)
    (hSatPre : MachineSat #[] own thetaBankAccumPre)
    (hMeter : 64 ≤ s.meter)
    (hSplit : viewOp own frame = some total)
    (hReal : concreteUmemHeapModel.realizes s total) :
    let inFlightA := vjeuxOutOfPhaseInFlight s
    let inFlightB := vjeuxMidTileSecondWalkInFlight s
    let m0 : TreeMidState := ⟨s, 0, Zipper.BinaryCheck.fork⟩
    let idM0 : treeMiddleCat.Hom m0 m0 := treeMiddleCat.id m0
    let r₀ : vjeuxZipperTower.RealizationPoint :=
      ⟨⟨⟨s, 0, 0, by decide⟩, rfl⟩, ⟨⟨s, 0⟩, rfl⟩, idM0, ⟨Nat.zero_le 1⟩⟩
    let cMid9 := zipperMachineRun 9 (vjeuxZipperTower.rConcreteState r₀)
    let f9 : zipperConcreteCat.Hom (vjeuxZipperTower.rConcreteState r₀) cMid9 := ⟨9, rfl⟩
    let trip := vjeuxZipperTowerObservability r₀ f9
    let cObs := vjeuxZipperTower.oConcreteState trip.target
    -- (1) Out-of-phase non-coincidence & common future in M:
    (upperTileBridge.concreteState inFlightA.upper ≠ lowerZipperBridge.abstractState inFlightA.lower) ∧
    (∀ oU : upperTileSkew.ObservationPoint, upperTileSkew.observeAt oU ≠ inFlightB.upper) ∧
    (∀ oL : lowerZipperSkew.ObservationPoint, lowerZipperSkew.observeAt oL ≠ inFlightB.lower) ∧
    (inFlightA.cospan.vertex = ⟨bankAccumIterSteps 12 2 s, 2, Zipper.BinaryCheck.fork⟩) ∧
    (inFlightB.cospan.vertex = ⟨bankAccumIterSteps 12 2 s, 2, Zipper.BinaryCheck.fork⟩) ∧
    -- (2) Mid-reversal concrete state cMid9 is at (folds = 1, step = 2, vjeuxMidZipper2) and NOT StoreTyped:
    (cMid9.completedFolds = 1 ∧ cMid9.zipperStep = 2 ∧ cMid9.zipper = vjeuxMidZipper2) ∧
    (∀ (t : MuGIDesc Zipper.BinaryCheck.desc ()) (R : List Nat),
      ¬ Zipper.StoreTyped Zipper.BinaryCheck.layout cMid9.zipper.store t 0 R) ∧
    -- (3) Exact 5-step minimal concrete recovery slack restoring StoreTyped on cObs + word 8 = 777 frame:
    (zipperConcreteCost trip.slack = 5) ∧
    (Zipper.StoreTyped Zipper.BinaryCheck.layout cObs.zipper.store
      Zipper.BinaryCheck.fork 0 Zipper.BinaryCheck.area) ∧
    (∀ m : Nat,
      (Zipper.run Zipper.BinaryCheck.digest m (Zipper.enter vjeuxReadySlab 0 0 0 0)).store[8]? =
        some 777) ∧
    -- (4) Transported ProgHoare postcondition & UmemView frame preservation DIRECTLY ON cObs.mach:
    (∃ (own' total' : UmemView),
      viewOp own' frame = some total' ∧
      concreteUmemHeapModel.realizes cObs.mach total' ∧
      concreteUmemHeapModel.intact frame s cObs.mach ∧
      s.meter ≤ cObs.mach.meter + 64 ∧
      MachineSat (zipperConcRetWords cObs) own' thetaBankAccumPost) := by
  intro inFlightA inFlightB m0 idM0 r₀ cMid9 f9 trip cObs
  have hHoare := thetaBankAccum_hoare_witness.2
  have hMid9Eq : cMid9 = concOfBridge (advanceZipperBridge 9 ⟨s, 0, 0, by decide⟩) :=
    concOfBridge_run 9 ⟨s, 0, 0, by decide⟩
  have hMid9Fields : cMid9.completedFolds = 1 ∧ cMid9.zipperStep = 2 ∧ cMid9.zipper = vjeuxMidZipper2 := by
    rw [hMid9Eq]
    exact ⟨rfl, rfl, rfl⟩
  have hSlackEq5 : zipperConcreteCost trip.slack = 5 := rfl
  have hExecA : vjeuxZipperStackSim.execA (vjeuxZipperTower.bridge.abstractHom trip.bridgeRun) :=
    ⟨rfl, rfl, rfl, Nat.le_trans (by decide : 4 ≤ 64) hMeter⟩
  have hAlignedM :
      vjeuxZipperStackSim.mMach (lowerZipperSkew.oAbstractState trip.target.lowerPt) =
        vjeuxZipperStackSim.mMach (upperTileSkew.oConcreteState trip.target.upperPt) ∧
      vjeuxZipperStackSim.mRetWords (lowerZipperSkew.oAbstractState trip.target.lowerPt) =
        vjeuxZipperStackSim.mRetWords (upperTileSkew.oConcreteState trip.target.upperPt) := by
    refine ⟨?_, rfl⟩
    show bankAccumFoldStep (bankAccumFoldStep s (treeDigestWord Zipper.BinaryCheck.fork))
        (treeDigestWord Zipper.BinaryCheck.fork) =
      bankAccumIterSteps 12 2 s
    rw [fork_digestWord_eq_12]
    rfl
  have hTrans := hHoare.transportSkew upperTileSkew lowerZipperSkew vjeuxZipperStackSim
    treeMiddleCost zipperConcreteCost (fun _ _ => Nat.le_refl _)
    upperTileObservability lowerZipperObservability r₀ f9 (Nat.le_refl 9)
    hExecA hAlignedM own frame total ⟨hSatPre, hMeter, hSplit, hReal⟩
  have hObsZipper :
      cObs.zipper =
        Zipper.run Zipper.BinaryCheck.digest trip.target.lowerPt.val.zipperStep
          (Zipper.enter vjeuxReadySlab 0 0 0 0) := rfl
  have hObsStore : cObs.zipper.store = vjeuxReadySlab := by
    rw [congrArg Zipper.State.store hObsZipper, trip.target.lowerPt.property]
    decide
  have hObsTyped :
      Zipper.StoreTyped Zipper.BinaryCheck.layout cObs.zipper.store
        Zipper.BinaryCheck.fork 0 Zipper.BinaryCheck.area := by
    rw [hObsStore]
    exact vjeuxReadySlab_storeTyped
  refine ⟨?_, ?_, ?_, rfl, rfl, hMid9Fields, ?_, hSlackEq5,
    hObsTyped, vjeuxMidZipper2_recovery_and_frame.2.2.2.1, hTrans.2.2.2⟩
  · intro hEq
    have hIter := congrArg TreeMidState.iter hEq
    cases hIter
  · intro oU hEq
    have hMod := oU.property
    have hIter : oU.val.iter = 1 := congrArg LoopAbsState.iter hEq
    rw [hIter] at hMod
    cases hMod
  · intro oL hEq
    have hStep := oL.property
    have hStep2 : oL.val.zipperStep = 2 := congrArg ZipperBridgeState.zipperStep hEq
    rw [hStep2] at hStep
    cases hStep
  · rw [hMid9Fields.2.2]
    exact vjeuxMidZipper2_not_storeTyped_any

/-! ## 3. Flagship Skew Instance B: Hoisted Algebraic `GF2_192` Batch × Unboxed 3-Lane `SoA3GF192` -/

/-- Ambient `Φ` context holding `(c, a₀, b₀, a₁, b₁) ∈ GF(2^192)^5` on `Aurora.Core.Syntax.Term`. -/
abbrev GF192Batch2Ctx : List (Ty stdAlgSig × SecrecyLabel) :=
  [(.alg .gf2_192, .pub), (.alg .gf2_192, .pub), (.alg .gf2_192, .pub),
   (.alg .gf2_192, .pub), (.alg .gf2_192, .pub)]

@[expose] def gf192Batch2Scale : Expr stdAlgSig GF192Batch2Ctx [] (.alg .gf2_192) .pub :=
  .phiVar (.here rfl) .nil

@[expose] def gf192Batch2Product0 : Expr stdAlgSig GF192Batch2Ctx [] (.alg .gf2_192) .pub :=
  .algBin .mul .nil (.phiVar (.there (.here rfl)) .nil)
    (.phiVar (.there (.there (.here rfl))) .nil)

@[expose] def gf192Batch2Product1 : Expr stdAlgSig GF192Batch2Ctx [] (.alg .gf2_192) .pub :=
  .algBin .mul .nil (.phiVar (.there (.there (.there (.here rfl)))) .nil)
    (.phiVar (.there (.there (.there (.there (.here rfl))))) .nil)

/-- Unhoisted batch `c * (a₀ * b₀) + c * (a₁ * b₁)`. -/
@[expose] def unhoistedGF192Batch2Term :
    Term stdAlgSig GF192Batch2Ctx [] 0 0 (.alg .gf2_192) .pub :=
  .ret (Nat.le_refl 0) (Expr.sumAlgMap (Expr.algBin .mul .nil gf192Batch2Scale)
    gf192Batch2Product0 [gf192Batch2Product1])

/-- Hoisted batch `c * ((a₀ * b₀) + (a₁ * b₁))`. -/
@[expose] def hoistedGF192Batch2Term :
    Term stdAlgSig GF192Batch2Ctx [] 0 0 (.alg .gf2_192) .pub :=
  .ret (Nat.le_refl 0) (.algBin .mul .nil gf192Batch2Scale
    (Expr.sumAlgMap id gf192Batch2Product0 [gf192Batch2Product1]))

/-- Verified 3-reading `RewriteCert` on `Aurora.Core.Syntax.Term` for `GF2_192` batch factor hoisting. -/
@[expose] def gf192Batch2Hoist_rewriteCert :
    RewriteCert (coreTermValObj stdAlgSig GF192Batch2Ctx [] 0 0 (.alg .gf2_192) .pub)
      unhoistedGF192Batch2Term hoistedGF192Batch2Term where
  sem_eq := fun ⟨φ, δ, st⟩ => by
    cases δ
    exact congrArg (fun r => outcomeVal r.1)
      ((Term.hoist_sum_mul_count gf192Batch2Scale gf192Batch2Product0 [gf192Batch2Product1]).1 φ st)
  pushWit       := id
  pullWit       := id
  pushWit_valid := fun _ h => h
  pullWit_valid := fun _ h => h
  rbrDelta      := Aurora.Choreo.RatBound.zero
  degOut        := 3
  costDom       := (costLe_iff_le_true _ _).mp (by decide)

/-- Hoisting the common factor removes one field multiplication. The unhoisted batch
`c * (a₀ * b₀) + c * (a₁ * b₁)` has four multiplication nodes and the hoisted batch
`c * (a₀ * b₀ + a₁ * b₁)` has three. The factor `c` is a variable, so this is the whole
saving of `Expr.ringMulNodes_distributed`. -/
theorem gf192Batch2Hoist_strict_mul_drop :
    unhoistedGF192Batch2Term.ringMulNodes = 4 ∧
    hoistedGF192Batch2Term.ringMulNodes = 3 ∧
    hoistedGF192Batch2Term.ringMulNodes < unhoistedGF192Batch2Term.ringMulNodes :=
  ⟨by decide, by decide,
    (Term.hoist_sum_mul_count gf192Batch2Scale gf192Batch2Product0 [gf192Batch2Product1]).2.2.mpr
      (by decide)⟩

/-- The measured costs do not move under this hoist. Both terms are a single `ret` of degree
three, so the three-tier vector is `(1, 0, 10)` for each and the `LiftWHIR` backend price is
`25` for each. Hoisting is cost-nonincreasing in all three measures, with equality: the saved
multiplication of `gf192Batch2Hoist_strict_mul_drop` is outside what these measures count. -/
theorem gf192Batch2Hoist_cost_nonincrease :
    let whirSpec : ProofBackendSpec :=
      { family := .hashCodewordBcs .whirLiftWhir
        assumption := .hashRomQrom 256
        extractor := .straightLineQrom
        challengeBits := 128
        tierRbrBits := 128 }
    (termCostVector3 hoistedGF192Batch2Term).implCycles ≤
      (termCostVector3 unhoistedGF192Batch2Term).implCycles ∧
    CostLe (termCostVector3 hoistedGF192Batch2Term) (termCostVector3 unhoistedGF192Batch2Term) ∧
    priceCoreTermForBackend whirSpec hoistedGF192Batch2Term ≤
      priceCoreTermForBackend whirSpec unhoistedGF192Batch2Term ∧
    termCostVector3 hoistedGF192Batch2Term = ⟨1, 0, 10⟩ ∧
    termCostVector3 unhoistedGF192Batch2Term = ⟨1, 0, 10⟩ ∧
    priceCoreTermForBackend whirSpec hoistedGF192Batch2Term = 25 ∧
    priceCoreTermForBackend whirSpec unhoistedGF192Batch2Term = 25 :=
  ⟨gf192Batch2Hoist_rewriteCert.costDom.2.2,
   gf192Batch2Hoist_rewriteCert.costDom,
   by decide, rfl, rfl, by decide, by decide⟩

/-- Purely unboxed 3-lane `SoA3GF192` concrete streaming state in `C_soa3` (`soa3StreamCat.State`):
holds **zero** boxed `GF2_192` structs — only unboxed `GF192Word` (`3 × UInt64`) register words,
3-lane `SoA3GF192` (`Array UInt64` lanes `l0, l1, l2`) buffers `bufA, bufB`, unboxed `outWord`,
and concrete stage index `stage ∈ 0..4`. -/
structure SoA3StreamState where
  scaleWord : GF192Word
  inA0      : GF192Word
  inB0      : GF192Word
  inA1      : GF192Word
  inB1      : GF192Word
  bufA      : SoA3GF192
  bufB      : SoA3GF192
  outWord   : GF192Word
  stage     : Nat

/-- Initial concrete unboxed `SoA3StreamState` at `stage = 0` with empty `SoA3GF192` lane buffers. -/
@[expose] def soa3StreamInit (cw a0w b0w a1w b1w : GF192Word) : SoA3StreamState where
  scaleWord := cw
  inA0      := a0w
  inB0      := b0w
  inA1      := a1w
  inB1      := b1w
  bufA      := soa3Empty
  bufB      := soa3Empty
  outWord   := gf192Zero
  stage     := 0

/-- Single concrete unboxed pipeline stage transition on `SoA3StreamState`:
- `0 → 1`: pushes `inA0, inB0` across all 3 `Array UInt64` lanes of `bufA, bufB`;
- `1 → 2`: pushes `inA1, inB1` lanes `w0, w1` into `l0, l1` while `l2` is still pending
  (`l0.size = 2, l1.size = 2, l2.size = 1`, so **`¬ bufA.wf ∧ ¬ bufB.wf`**!);
- `2 → 3`: flushes `inA1.w2, inB1.w2` into lane `l2` (restoring `bufA.wf ∧ bufB.wf`);
- `3 → 4`: executes the unboxed 3-lane `soa3Mul s.bufA s.bufB` + `gf192AddExec` + hoisted
  `gf192MulExec s.scaleWord` into `outWord`! -/
@[expose] def soa3StreamStep (s : SoA3StreamState) : SoA3StreamState :=
  match s.stage with
  | 0 =>
    { s with
      bufA  := ⟨s.bufA.l0.push s.inA0.w0, s.bufA.l1.push s.inA0.w1, s.bufA.l2.push s.inA0.w2⟩
      bufB  := ⟨s.bufB.l0.push s.inB0.w0, s.bufB.l1.push s.inB0.w1, s.bufB.l2.push s.inB0.w2⟩
      stage := 1 }
  | 1 =>
    { s with
      bufA  := ⟨s.bufA.l0.push s.inA1.w0, s.bufA.l1.push s.inA1.w1, s.bufA.l2⟩
      bufB  := ⟨s.bufB.l0.push s.inB1.w0, s.bufB.l1.push s.inB1.w1, s.bufB.l2⟩
      stage := 2 }
  | 2 =>
    { s with
      bufA  := ⟨s.bufA.l0, s.bufA.l1, s.bufA.l2.push s.inA1.w2⟩
      bufB  := ⟨s.bufB.l0, s.bufB.l1, s.bufB.l2.push s.inB1.w2⟩
      stage := 3 }
  | 3 =>
    let prods := soa3Mul s.bufA s.bufB
    let sum01 := gf192AddExec (Aurora.Exec.FieldsSoA.soa3Get prods 0)
                              (Aurora.Exec.FieldsSoA.soa3Get prods 1)
    { s with
      outWord := gf192MulExec s.scaleWord sum01
      stage   := 4 }
  | _ + 4 => s

/-- Iterate `soa3StreamStep` for `steps` unboxed concrete stage ticks. -/
@[expose] def soa3StreamRun : Nat → SoA3StreamState → SoA3StreamState
  | 0, s => s
  | n + 1, s => soa3StreamRun n (soa3StreamStep s)

private theorem soa3StreamRun_add :
    (a b : Nat) → (s : SoA3StreamState) →
    soa3StreamRun (a + b) s = soa3StreamRun b (soa3StreamRun a s)
  | 0, b, s => by rw [Nat.zero_add]; rfl
  | a + 1, b, s => by
    rw [Nat.succ_add]
    exact soa3StreamRun_add a b (soa3StreamStep s)

private theorem soa3StreamRun_quiescent :
    (k : Nat) → (s : SoA3StreamState) → 4 ≤ s.stage → soa3StreamRun k s = s
  | 0, _, _ => rfl
  | k + 1, s, h4 => by
    have hStep : soa3StreamStep s = s := by
      rcases s with ⟨cw, a0, b0, a1, b1, bA, bB, outW, stg⟩
      dsimp only at h4
      obtain ⟨m, rfl⟩ : ∃ m, stg = m + 4 := ⟨stg - 4, by omega⟩
      rfl
    dsimp only [soa3StreamRun]
    rw [hStep]
    exact soa3StreamRun_quiescent k s h4

private theorem soa3StreamRun_init_eq_four (cw a0w b0w a1w b1w : GF192Word)
    {k : Nat} (hk : 4 ≤ k) :
    soa3StreamRun k (soa3StreamInit cw a0w b0w a1w b1w) =
      soa3StreamRun 4 (soa3StreamInit cw a0w b0w a1w b1w) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = 4 + d := ⟨k - 4, by omega⟩
  rw [soa3StreamRun_add]
  exact soa3StreamRun_quiescent d _ (Nat.le_refl 4)

/-- At mid-lane concrete stage `2`, `SoA3GF192.wf` fails on both `bufA` and `bufB`
(`l1.size = 2 ≠ 1 = l2.size`), whereas from stage `3` onward `bufA.wf ∧ bufB.wf` holds! -/
theorem soa3Stream_midLane_not_wf (cw a0w b0w a1w b1w : GF192Word) :
    let s0 := soa3StreamInit cw a0w b0w a1w b1w
    ¬ (soa3StreamRun 2 s0).bufA.wf ∧
    ¬ (soa3StreamRun 2 s0).bufB.wf ∧
    ∀ k, 3 ≤ k → (soa3StreamRun k s0).bufA.wf ∧ (soa3StreamRun k s0).bufB.wf := by
  intro s0
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · intro hWf
    have h12 : (2 : Nat) = 1 := hWf.2
    cases h12
  · intro hWf
    have h12 : (2 : Nat) = 1 := hWf.2
    cases h12
  · by_cases h3 : k = 3
    · subst h3
      exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · have h4 : 4 ≤ k := by omega
      rw [soa3StreamRun_init_eq_four cw a0w b0w a1w b1w h4]
      exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- **Unboxed `SoA3GF192` Stage-4 Refinement (`soa3Stream_stage4_refines`):**
At concrete flush stage `4`, `ofExecSoA3 s4.bufA` and `ofExecSoA3 s4.bufB` recover the exact
2-element AoS vectors, and `toSyntaxGF192 s4.outWord` equals `c * ((a0 * b0) + (a1 * b1))`
via `soa3Mul_exact`! -/
theorem soa3Stream_stage4_refines (cw a0w b0w a1w b1w : GF192Word) :
    let s4 := soa3StreamRun 4 (soa3StreamInit cw a0w b0w a1w b1w)
    s4.stage = 4 ∧
    s4.bufA.wf ∧
    s4.bufB.wf ∧
    Aurora.Proof.FoldCore.soa3Get (ofExecSoA3 s4.bufA) 0 = toSyntaxGF192 a0w ∧
    Aurora.Proof.FoldCore.soa3Get (ofExecSoA3 s4.bufB) 0 = toSyntaxGF192 b0w ∧
    Aurora.Proof.FoldCore.soa3Get (ofExecSoA3 s4.bufA) 1 = toSyntaxGF192 a1w ∧
    Aurora.Proof.FoldCore.soa3Get (ofExecSoA3 s4.bufB) 1 = toSyntaxGF192 b1w ∧
    toSyntaxGF192 s4.outWord =
      GF2_192.mul (toSyntaxGF192 cw)
        (GF2_192.add
          (GF2_192.mul (Aurora.Proof.FoldCore.soa3Get (ofExecSoA3 s4.bufA) 0)
                       (Aurora.Proof.FoldCore.soa3Get (ofExecSoA3 s4.bufB) 0))
          (GF2_192.mul (Aurora.Proof.FoldCore.soa3Get (ofExecSoA3 s4.bufA) 1)
                       (Aurora.Proof.FoldCore.soa3Get (ofExecSoA3 s4.bufB) 1))) := by
  intro s4
  have hExact := (soa3Mul_exact s4.bufA s4.bufB).2.2.2
  have hSzA : soa3Size s4.bufA = 2 := rfl
  have hSzB : soa3Size s4.bufB = 2 := rfl
  have hBound0 : 0 < Nat.min (soa3Size s4.bufA) (soa3Size s4.bufB) := by
    rw [hSzA, hSzB]; decide
  have hBound1 : 1 < Nat.min (soa3Size s4.bufA) (soa3Size s4.bufB) := by
    rw [hSzA, hSzB]; decide
  have hMul0 := (hExact 0 hBound0).trans (soa3MulAt_eq_gf2_192_mul (ofExecSoA3 s4.bufA) (ofExecSoA3 s4.bufB) 0)
  have hMul1 := (hExact 1 hBound1).trans (soa3MulAt_eq_gf2_192_mul (ofExecSoA3 s4.bufA) (ofExecSoA3 s4.bufB) 1)
  have hA0 : Aurora.Proof.FoldCore.soa3Get (ofExecSoA3 s4.bufA) 0 = toSyntaxGF192 a0w :=
    (soa3Get_refines s4.bufA 0).symm.trans (by cases a0w; rfl)
  have hB0 : Aurora.Proof.FoldCore.soa3Get (ofExecSoA3 s4.bufB) 0 = toSyntaxGF192 b0w :=
    (soa3Get_refines s4.bufB 0).symm.trans (by cases b0w; rfl)
  have hA1 : Aurora.Proof.FoldCore.soa3Get (ofExecSoA3 s4.bufA) 1 = toSyntaxGF192 a1w :=
    (soa3Get_refines s4.bufA 1).symm.trans (by cases a1w; rfl)
  have hB1 : Aurora.Proof.FoldCore.soa3Get (ofExecSoA3 s4.bufB) 1 = toSyntaxGF192 b1w :=
    (soa3Get_refines s4.bufB 1).symm.trans (by cases b1w; rfl)
  refine ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hA0, hB0, hA1, hB1, ?_⟩
  change toSyntaxGF192
    (gf192MulExec cw
      (gf192AddExec
        (Aurora.Exec.FieldsSoA.soa3Get (soa3Mul s4.bufA s4.bufB) 0)
        (Aurora.Exec.FieldsSoA.soa3Get (soa3Mul s4.bufA s4.bufB) 1))) = _
  rw [gf192MulExec_eq_syntax, gf192AddExec_eq_syntax, hMul0, hMul1]

/-- Concrete transition in `soa3StreamCat`: real unboxed stage execution `s₂ = soa3StreamRun steps s₁`. -/
structure SoA3StreamHom (s₁ s₂ : SoA3StreamState) : Type where
  steps : Nat
  runEq : s₂ = soa3StreamRun steps s₁

theorem soa3StreamHom_ext {s₁ s₂ : SoA3StreamState} {f g : SoA3StreamHom s₁ s₂}
    (h : f.steps = g.steps) : f = g := by
  cases f; cases g
  dsimp only at h
  subst h
  rfl

/-- Concrete unboxed 3-lane category `C_soa3` (`State := SoA3StreamState`, zero boxed `GF2_192`!). -/
@[expose] def soa3StreamCat : CompCat where
  State := SoA3StreamState
  Hom   := SoA3StreamHom
  id _  := ⟨0, rfl⟩
  comp f g := ⟨f.steps + g.steps, by rw [soa3StreamRun_add, ← f.runEq, ← g.runEq]⟩
  id_comp f := soa3StreamHom_ext (Nat.zero_add f.steps)
  comp_id f := soa3StreamHom_ext (Nat.add_zero f.steps)
  assoc f g h := soa3StreamHom_ext (Nat.add_assoc f.steps g.steps h.steps)

@[expose] def soa3StageCost {x y : soa3StreamCat.State} (f : soa3StreamCat.Hom x y) : Nat :=
  f.steps

/-- AoS algebraic `GF2_192` batch state in `M_gf192`, carrying `outVal : GF2_192`, `phase`, and
its hoisted algebraic evaluation invariant `outOk` whenever `2 ≤ phase`. -/
structure GF192MidState where
  c      : GF2_192
  a0     : GF2_192
  b0     : GF2_192
  a1     : GF2_192
  b1     : GF2_192
  outVal : GF2_192
  phase  : Nat
  outOk  : 2 ≤ phase →
    outVal = GF2_192.mul c (GF2_192.add (GF2_192.mul a0 b0) (GF2_192.mul a1 b1))

@[expose] def gf192MidCat : CompCat where
  State := GF192MidState
  Hom s₁ s₂ := PLift (
    s₂.c = s₁.c ∧ s₂.a0 = s₁.a0 ∧ s₂.b0 = s₁.b0 ∧
    s₂.a1 = s₁.a1 ∧ s₂.b1 = s₁.b1 ∧ s₁.phase ≤ s₂.phase)
  id _ := ⟨⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩⟩
  comp f g := ⟨⟨g.down.1.trans f.down.1, g.down.2.1.trans f.down.2.1,
    g.down.2.2.1.trans f.down.2.2.1, g.down.2.2.2.1.trans f.down.2.2.2.1,
    g.down.2.2.2.2.1.trans f.down.2.2.2.2.1, Nat.le_trans f.down.2.2.2.2.2 g.down.2.2.2.2.2⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[expose] def gf192PhaseCost {x y : gf192MidCat.State} (_ : gf192MidCat.Hom x y) : Nat :=
  y.phase - x.phase

/-- Upper skew implementation `U_gf192Hoist : SkewImpl gf192MidCat gf192MidCat`:
crossing points occur only at batch entry (`phase = 0`) and completed hoisted batch boundaries
(`2 ≤ phase`), never at intermediate per-element `phase = 1`. -/
@[expose] def upperGF192HoistSkew : SkewImpl gf192MidCat gf192MidCat where
  bridge           := Bridge.idBridge gf192MidCat
  RealizationPoint := { s : GF192MidState // s.phase = 0 }
  ObservationPoint := { s : GF192MidState // 2 ≤ s.phase }
  realizeAt r      := r.val
  observeAt o      := o.val

@[expose] def upperGF192HoistObservability :
    upperGF192HoistSkew.Observability (within gf192PhaseCost 2) :=
  fun r {z} f =>
    let outTarget :=
      GF2_192.mul r.val.c (GF2_192.add (GF2_192.mul r.val.a0 r.val.b0) (GF2_192.mul r.val.a1 r.val.b1))
    let targetState : GF192MidState :=
      ⟨r.val.c, r.val.a0, r.val.b0, r.val.a1, r.val.b1, outTarget, Nat.max z.phase 2,
       fun _ => rfl⟩
    { target     := ⟨targetState, Nat.le_max_right z.phase 2⟩
      bridgeRun  := ⟨⟨rfl, rfl, rfl, rfl, rfl,
        Nat.le_trans f.down.2.2.2.2.2 (Nat.le_max_left z.phase 2)⟩⟩
      slack      := ⟨⟨f.down.1.symm, f.down.2.1.symm, f.down.2.2.1.symm,
        f.down.2.2.2.1.symm, f.down.2.2.2.2.1.symm, Nat.le_max_left z.phase 2⟩⟩
      slackOk    := ⟨by
        change Nat.max z.phase 2 - z.phase ≤ 2
        simp only [Nat.max_def]
        split <;> omega⟩
      accountsEq := rfl }

/-- Purely unboxed bridge state of `L_soa3Packed` (`0` boxed `GF2_192` fields!):
records the unboxed `GF192Word` register inputs and executed concrete stage ticks `ticks`. -/
structure SoA3BridgeState where
  scaleWord : GF192Word
  inA0      : GF192Word
  inB0      : GF192Word
  inA1      : GF192Word
  inB1      : GF192Word
  ticks     : Nat

@[expose] def soa3ConcOfBridge (b : SoA3BridgeState) : SoA3StreamState :=
  soa3StreamRun b.ticks (soa3StreamInit b.scaleWord b.inA0 b.inB0 b.inA1 b.inB1)

theorem soa3ConcOfBridge_stage (b : SoA3BridgeState) :
    (soa3ConcOfBridge b).stage = Nat.min b.ticks 4 ∧
    (soa3ConcOfBridge b).scaleWord = b.scaleWord ∧
    (soa3ConcOfBridge b).inA0 = b.inA0 ∧
    (soa3ConcOfBridge b).inB0 = b.inB0 ∧
    (soa3ConcOfBridge b).inA1 = b.inA1 ∧
    (soa3ConcOfBridge b).inB1 = b.inB1 := by
  rcases b with ⟨cw, a0w, b0w, a1w, b1w, t⟩
  match t with
  | 0 => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 1 => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 2 => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 3 => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | t + 4 =>
    have hEq := soa3StreamRun_init_eq_four cw a0w b0w a1w b1w (by show 4 ≤ t + 4; omega)
    dsimp only [soa3ConcOfBridge]
    rw [hEq]
    have hMin : Nat.min (t + 4) 4 = 4 := by
      simp only [Nat.min_def]; split <;> omega
    rw [hMin]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Structural half-stage index (`⌊n / 2⌋`, avoiding `WellFounded.fix` in `Nat.div` during WHNF). -/
@[expose] def halfStage : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => halfStage n + 1

private theorem halfStage_mono : {a b : Nat} → a ≤ b → halfStage a ≤ halfStage b
  | 0, _, _ => Nat.zero_le _
  | 1, 0, h => False.elim (Nat.not_succ_le_zero 0 h)
  | 1, _ + 1, _ => Nat.zero_le _
  | a + 2, 0, h => False.elim (Nat.not_succ_le_zero (a + 1) h)
  | a + 2, 1, h => False.elim (Nat.not_succ_le_zero a (Nat.le_of_succ_le_succ h))
  | _ + 2, _ + 2, h =>
    Nat.succ_le_succ (halfStage_mono (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))

theorem soa3Bridge_halfStage_mono (b₁ b₂ : SoA3BridgeState)
    (h : Nat.min b₁.ticks 4 ≤ Nat.min b₂.ticks 4) :
    halfStage (Nat.min b₁.ticks 4) ≤ halfStage (Nat.min b₂.ticks 4) :=
  halfStage_mono h

theorem decodeSoA3Bridge_outOk (b : SoA3BridgeState) :
    2 ≤ halfStage (soa3ConcOfBridge b).stage →
      toSyntaxGF192 (soa3ConcOfBridge b).outWord =
        GF2_192.mul (toSyntaxGF192 (soa3ConcOfBridge b).scaleWord)
          (GF2_192.add
            (GF2_192.mul
              (cond (Nat.ble 3 (soa3ConcOfBridge b).stage)
                (Aurora.Proof.FoldCore.soa3Get (ofExecSoA3 (soa3ConcOfBridge b).bufA) 0)
                (toSyntaxGF192 (soa3ConcOfBridge b).inA0))
              (cond (Nat.ble 3 (soa3ConcOfBridge b).stage)
                (Aurora.Proof.FoldCore.soa3Get (ofExecSoA3 (soa3ConcOfBridge b).bufB) 0)
                (toSyntaxGF192 (soa3ConcOfBridge b).inB0)))
            (GF2_192.mul
              (cond (Nat.ble 3 (soa3ConcOfBridge b).stage)
                (Aurora.Proof.FoldCore.soa3Get (ofExecSoA3 (soa3ConcOfBridge b).bufA) 1)
                (toSyntaxGF192 (soa3ConcOfBridge b).inA1))
              (cond (Nat.ble 3 (soa3ConcOfBridge b).stage)
                (Aurora.Proof.FoldCore.soa3Get (ofExecSoA3 (soa3ConcOfBridge b).bufB) 1)
                (toSyntaxGF192 (soa3ConcOfBridge b).inB1)))) := by
  rcases b with ⟨cw, a0w, b0w, a1w, b1w, t⟩
  match t with
  | 0 =>
    intro hPh
    change 2 ≤ 0 at hPh
    omega
  | 1 =>
    intro hPh
    change 2 ≤ 0 at hPh
    omega
  | 2 =>
    intro hPh
    change 2 ≤ 1 at hPh
    omega
  | 3 =>
    intro hPh
    change 2 ≤ 1 at hPh
    omega
  | t + 4 =>
    intro _
    dsimp only [soa3ConcOfBridge]
    rw [soa3StreamRun_init_eq_four cw a0w b0w a1w b1w (by show 4 ≤ t + 4; omega)]
    exact (soa3Stream_stage4_refines cw a0w b0w a1w b1w).2.2.2.2.2.2.2

/-- Decode `SoA3BridgeState` to `GF192MidState`: once `3 ≤ s.stage` (`Nat.ble 3 s.stage = true`,
in particular at every `ObservationPoint` `s.stage = 4`), decodes the AoS operands via
`ofExecSoA3 s.bufA` and `ofExecSoA3 s.bufB` and decodes `outVal` via `toSyntaxGF192 s.outWord`,
proving `outOk` via `soa3Stream_stage4_refines` (`soa3Mul_exact`)! -/
@[expose] def decodeSoA3Bridge (b : SoA3BridgeState) : GF192MidState :=
  let s := soa3ConcOfBridge b
  let a0Dec := cond (Nat.ble 3 s.stage) (Aurora.Proof.FoldCore.soa3Get (ofExecSoA3 s.bufA) 0) (toSyntaxGF192 s.inA0)
  let b0Dec := cond (Nat.ble 3 s.stage) (Aurora.Proof.FoldCore.soa3Get (ofExecSoA3 s.bufB) 0) (toSyntaxGF192 s.inB0)
  let a1Dec := cond (Nat.ble 3 s.stage) (Aurora.Proof.FoldCore.soa3Get (ofExecSoA3 s.bufA) 1) (toSyntaxGF192 s.inA1)
  let b1Dec := cond (Nat.ble 3 s.stage) (Aurora.Proof.FoldCore.soa3Get (ofExecSoA3 s.bufB) 1) (toSyntaxGF192 s.inB1)
  { c      := toSyntaxGF192 s.scaleWord
    a0     := a0Dec
    b0     := b0Dec
    a1     := a1Dec
    b1     := b1Dec
    outVal := toSyntaxGF192 s.outWord
    phase  := halfStage s.stage
    outOk  := decodeSoA3Bridge_outOk b }

theorem decodeSoA3Bridge_operands (b : SoA3BridgeState) :
    (decodeSoA3Bridge b).c = toSyntaxGF192 b.scaleWord ∧
    (decodeSoA3Bridge b).a0 = toSyntaxGF192 b.inA0 ∧
    (decodeSoA3Bridge b).b0 = toSyntaxGF192 b.inB0 ∧
    (decodeSoA3Bridge b).a1 = toSyntaxGF192 b.inA1 ∧
    (decodeSoA3Bridge b).b1 = toSyntaxGF192 b.inB1 ∧
    (decodeSoA3Bridge b).phase = halfStage (Nat.min b.ticks 4) := by
  rcases b with ⟨cw, a0w, b0w, a1w, b1w, t⟩
  match t with
  | 0 => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 1 => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 2 => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 3 =>
    let s3 := soa3StreamRun 3 (soa3StreamInit cw a0w b0w a1w b1w)
    exact ⟨rfl,
      (soa3Get_refines s3.bufA 0).symm.trans (by cases a0w; rfl),
      (soa3Get_refines s3.bufB 0).symm.trans (by cases b0w; rfl),
      (soa3Get_refines s3.bufA 1).symm.trans (by cases a1w; rfl),
      (soa3Get_refines s3.bufB 1).symm.trans (by cases b1w; rfl),
      rfl⟩
  | t + 4 =>
    have hEq := soa3StreamRun_init_eq_four cw a0w b0w a1w b1w (by show 4 ≤ t + 4; omega)
    have hMin : Nat.min (t + 4) 4 = 4 := by
      simp only [Nat.min_def]; split <;> omega
    have hRef := soa3Stream_stage4_refines cw a0w b0w a1w b1w
    unfold decodeSoA3Bridge soa3ConcOfBridge
    dsimp only
    simp only [hEq, hMin]
    exact ⟨rfl, hRef.2.2.2.1, hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.1, rfl⟩

structure SoA3BridgeHom (b₁ b₂ : SoA3BridgeState) : Type where
  steps   : Nat
  sameCw  : b₂.scaleWord = b₁.scaleWord
  sameA0  : b₂.inA0 = b₁.inA0
  sameB0  : b₂.inB0 = b₁.inB0
  sameA1  : b₂.inA1 = b₁.inA1
  sameB1  : b₂.inB1 = b₁.inB1
  ticksEq : b₂.ticks = b₁.ticks + steps

theorem soa3BridgeHom_ext {b₁ b₂ : SoA3BridgeState} {f g : SoA3BridgeHom b₁ b₂}
    (h : f.steps = g.steps) : f = g := by
  cases f; cases g
  dsimp only at h
  subst h
  rfl

@[expose] def soa3BridgeCat : CompCat where
  State := SoA3BridgeState
  Hom   := SoA3BridgeHom
  id b  := ⟨0, rfl, rfl, rfl, rfl, rfl, (Nat.add_zero b.ticks).symm⟩
  comp f g := ⟨f.steps + g.steps,
    g.sameCw.trans f.sameCw, g.sameA0.trans f.sameA0, g.sameB0.trans f.sameB0,
    g.sameA1.trans f.sameA1, g.sameB1.trans f.sameB1,
    by rw [g.ticksEq, f.ticksEq, Nat.add_assoc]⟩
  id_comp f := soa3BridgeHom_ext (Nat.zero_add f.steps)
  comp_id f := soa3BridgeHom_ext (Nat.add_zero f.steps)
  assoc f g h := soa3BridgeHom_ext (Nat.add_assoc f.steps g.steps h.steps)

@[expose] def lowerSoA3PackedBridge : Bridge gf192MidCat soa3StreamCat where
  B := soa3BridgeCat
  abstractLeg := {
    mapState := decodeSoA3Bridge
    mapHom {b₁ b₂} f := by
      have d1 := decodeSoA3Bridge_operands b₁
      have d2 := decodeSoA3Bridge_operands b₂
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · rw [d2.1, d1.1, f.sameCw]
      · rw [d2.2.1, d1.2.1, f.sameA0]
      · rw [d2.2.2.1, d1.2.2.1, f.sameB0]
      · rw [d2.2.2.2.1, d1.2.2.2.1, f.sameA1]
      · rw [d2.2.2.2.2.1, d1.2.2.2.2.1, f.sameB1]
      · rw [d1.2.2.2.2.2, d2.2.2.2.2.2]
        apply soa3Bridge_halfStage_mono b₁ b₂
        rw [f.ticksEq]
        simp only [Nat.min_def]
        split <;> split <;> omega
    map_id _ := rfl
    map_comp _ _ := rfl
  }
  concreteLeg := {
    mapState := soa3ConcOfBridge
    mapHom {b₁ b₂} f := ⟨f.steps, by
      show soa3ConcOfBridge b₂ = soa3StreamRun f.steps (soa3ConcOfBridge b₁)
      dsimp only [soa3ConcOfBridge]
      rw [f.sameCw, f.sameA0, f.sameB0, f.sameA1, f.sameB1, f.ticksEq, soa3StreamRun_add]⟩
    map_id _ := rfl
    map_comp _ _ := rfl
  }

/-- Lower skew implementation `L_soa3Packed : SkewImpl gf192MidCat soa3StreamCat`:
`ObservationPoint` is the subset of states whose concrete `SoA3StreamState` is at flush
`stage = 4` with well-formed 3-lane buffers `bufA.wf ∧ bufB.wf`! -/
@[expose] def lowerSoA3PackedSkew : SkewImpl gf192MidCat soa3StreamCat where
  bridge := lowerSoA3PackedBridge
  RealizationPoint :=
    { b : SoA3BridgeState // (soa3ConcOfBridge b).stage = 0 }
  ObservationPoint :=
    { b : SoA3BridgeState //
      let s := soa3ConcOfBridge b
      s.stage = 4 ∧ s.bufA.wf ∧ s.bufB.wf }
  realizeAt r := r.val
  observeAt o := o.val

@[expose] def lowerSoA3PackedObservability :
    lowerSoA3PackedSkew.Observability (within soa3StageCost 4) :=
  fun r {z} f =>
    let curTicks := r.val.ticks + f.steps
    let remSteps := 4 - Nat.min curTicks 4
    have hRemLe4 : remSteps ≤ 4 := Nat.sub_le _ _
    let oState : SoA3BridgeState :=
      ⟨r.val.scaleWord, r.val.inA0, r.val.inB0, r.val.inA1, r.val.inB1, curTicks + remSteps⟩
    have hTicksGe4 : 4 ≤ oState.ticks := by
      dsimp only [oState, remSteps]
      simp only [Nat.min_def]
      split <;> omega
    have hObsOk :
        let s := soa3ConcOfBridge oState
        s.stage = 4 ∧ s.bufA.wf ∧ s.bufB.wf := by
      dsimp only [soa3ConcOfBridge]
      rw [soa3StreamRun_init_eq_four _ _ _ _ _ hTicksGe4]
      have hRef := soa3Stream_stage4_refines r.val.scaleWord r.val.inA0 r.val.inB0 r.val.inA1 r.val.inB1
      exact ⟨hRef.1, hRef.2.1, hRef.2.2.1⟩
    { target     := ⟨oState, hObsOk⟩
      bridgeRun  := SoA3BridgeHom.mk (f.steps + remSteps) rfl rfl rfl rfl rfl
        (by show curTicks + remSteps = r.val.ticks + (f.steps + remSteps); dsimp only [curTicks]; omega)
      slack      := SoA3StreamHom.mk remSteps (by
        show soa3ConcOfBridge oState = soa3StreamRun remSteps z
        rw [f.runEq]
        dsimp only [lowerSoA3PackedSkew, lowerSoA3PackedBridge, Bridge.concreteState,
          soa3ConcOfBridge, oState, curTicks]
        rw [← soa3StreamRun_add, ← soa3StreamRun_add, Nat.add_assoc])
      slackOk    := ⟨hRemLe4⟩
      accountsEq := soa3StreamHom_ext rfl }

/-- Stacked 2-stage `GF2_192` × `SoA3GF192` skew tower `(B₁ × B₂) ↓ Δ_M`. -/
@[expose] def vjeuxSoA3Tower : SkewImpl gf192MidCat soa3StreamCat :=
  upperGF192HoistSkew.stack lowerSoA3PackedSkew
    (within gf192PhaseCost 2) (within gf192PhaseCost 2)

@[expose] def vjeuxSoA3TowerObservability :
    vjeuxSoA3Tower.Observability (within soa3StageCost 4) :=
  observabilityCompose upperGF192HoistSkew lowerSoA3PackedSkew
    (within gf192PhaseCost 2) (within gf192PhaseCost 2)
    upperGF192HoistObservability lowerSoA3PackedObservability

/-- **Flagship End-to-End Theorem B (`flagship_vjeux_soa3GF192_end_to_end`):**
For every `c, a0, b0, a1, b1 : GF2_192` and `st : MachineState`:
1. `soa3StreamCat.State` (`SoA3StreamState`) is purely unboxed (`GF192Word` + `SoA3GF192`);
   running `2` real unboxed lane-push stages (`fMid`) reaches `cMid : SoA3StreamState` at `stage = 2`
   with uneven 3-lane lengths (`¬ cMid.bufA.wf ∧ ¬ cMid.bufB.wf`, so `cMid` is NOT an
   `ObservationPoint` of `lowerSoA3PackedSkew`);
2. Advancing via `vjeuxSoA3TowerObservability` (`soa3StageCost trip.slack = 2` concrete stage steps
   `2 → 3 → 4`, `0` intermediate AoS re-boxing!) flushes `l2` and runs `soa3Mul` + `gf192AddExec` +
   hoisted `gf192MulExec`, reaching `cObs := vjeuxSoA3Tower.oConcreteState trip.target : SoA3StreamState`
   with `cObs.stage = 4 ∧ cObs.bufA.wf ∧ cObs.bufB.wf`;
3. Decoding `ofExecSoA3 cObs.bufA`, `ofExecSoA3 cObs.bufB`, and `toSyntaxGF192 cObs.outWord` via
   `soa3Mul_exact` + `Term.hoist_sum_mul_count` matches the **exact** `evalSem` return value of
   both `hoistedGF192Batch2Term` and `unhoistedGF192Batch2Term` (`CostLe` certified)! -/
theorem flagship_vjeux_soa3GF192_end_to_end
    (c a0 b0 a1 b1 : GF2_192) (st : MachineState) :
    let φ : PhiEnv GF192Batch2Ctx :=
      .cons c (.cons a0 (.cons b0 (.cons a1 (.cons b1 .nil))))
    let cw  := ofSyntaxGF192 c
    let a0w := ofSyntaxGF192 a0
    let b0w := ofSyntaxGF192 b0
    let a1w := ofSyntaxGF192 a1
    let b1w := ofSyntaxGF192 b1
    let bInit : SoA3BridgeState := ⟨cw, a0w, b0w, a1w, b1w, 0⟩
    let s0 : GF192MidState := decodeSoA3Bridge bInit
    let id0 : gf192MidCat.Hom (upperGF192HoistSkew.rConcreteState ⟨s0, rfl⟩)
                              (lowerSoA3PackedSkew.rAbstractState ⟨bInit, rfl⟩) :=
      gf192MidCat.id s0
    let r₀ : vjeuxSoA3Tower.RealizationPoint :=
      ⟨(⟨bInit, rfl⟩ : lowerSoA3PackedSkew.RealizationPoint),
       (⟨s0, rfl⟩ : upperGF192HoistSkew.RealizationPoint),
       id0,
       (⟨Nat.zero_le 2⟩ : PLift (gf192PhaseCost id0 ≤ 2))⟩
    let cMid : SoA3StreamState := soa3StreamRun 2 (vjeuxSoA3Tower.rConcreteState r₀)
    let fMid : soa3StreamCat.Hom (vjeuxSoA3Tower.rConcreteState r₀) cMid := ⟨2, rfl⟩
    let trip := vjeuxSoA3TowerObservability r₀ fMid
    let cObs : SoA3StreamState := vjeuxSoA3Tower.oConcreteState trip.target
    (¬ cMid.bufA.wf ∧ ¬ cMid.bufB.wf) ∧
    (cObs.stage = 4 ∧ cObs.bufA.wf ∧ cObs.bufB.wf) ∧
    soa3StageCost trip.slack = 2 ∧
    Aurora.Proof.FoldCore.soa3Get (ofExecSoA3 cObs.bufA) 0 = a0 ∧
    Aurora.Proof.FoldCore.soa3Get (ofExecSoA3 cObs.bufA) 1 = a1 ∧
    CostLe (termCostVector3 hoistedGF192Batch2Term) (termCostVector3 unhoistedGF192Batch2Term) ∧
    (evalSem φ .nil st hoistedGF192Batch2Term).1 = .ok (toSyntaxGF192 cObs.outWord) st ∧
    (evalSem φ .nil st unhoistedGF192Batch2Term).1 = .ok (toSyntaxGF192 cObs.outWord) st := by
  intro φ cw a0w b0w a1w b1w bInit s0 id0 r₀ cMid fMid trip cObs
  have hMidNotWf := soa3Stream_midLane_not_wf cw a0w b0w a1w b1w
  have hObsProp := trip.target.lowerPt.property
  have hRef4 := soa3Stream_stage4_refines cw a0w b0w a1w b1w
  have hCObsEq : cObs = soa3StreamRun 4 (soa3StreamInit cw a0w b0w a1w b1w) := rfl
  have hGetA0 : Aurora.Proof.FoldCore.soa3Get (ofExecSoA3 cObs.bufA) 0 = a0 := by
    rw [hCObsEq, hRef4.2.2.2.1]
    exact toSyntaxGF192_ofSyntaxGF192 a0
  have hGetA1 : Aurora.Proof.FoldCore.soa3Get (ofExecSoA3 cObs.bufA) 1 = a1 := by
    rw [hCObsEq, hRef4.2.2.2.2.2.1]
    exact toSyntaxGF192_ofSyntaxGF192 a1
  have hOutEq :
      toSyntaxGF192 cObs.outWord =
        GF2_192.mul c (GF2_192.add (GF2_192.mul a0 b0) (GF2_192.mul a1 b1)) := by
    rw [hCObsEq, hRef4.2.2.2.2.2.2.2,
      hRef4.2.2.2.1, hRef4.2.2.2.2.1, hRef4.2.2.2.2.2.1, hRef4.2.2.2.2.2.2.1,
      toSyntaxGF192_ofSyntaxGF192, toSyntaxGF192_ofSyntaxGF192,
      toSyntaxGF192_ofSyntaxGF192, toSyntaxGF192_ofSyntaxGF192,
      toSyntaxGF192_ofSyntaxGF192]
  have hHoistEv :
      (evalSem φ .nil st hoistedGF192Batch2Term).1 = .ok (toSyntaxGF192 cObs.outWord) st := by
    rw [hOutEq]
    rfl
  have hUnhoistEv :
      (evalSem φ .nil st unhoistedGF192Batch2Term).1 = .ok (toSyntaxGF192 cObs.outWord) st := by
    have hoist : evalSem φ .nil st unhoistedGF192Batch2Term =
        evalSem φ .nil st hoistedGF192Batch2Term :=
      (Term.hoist_sum_mul_count gf192Batch2Scale gf192Batch2Product0 [gf192Batch2Product1]).1 φ st
    rw [hoist]
    exact hHoistEv
  exact ⟨⟨hMidNotWf.1, hMidNotWf.2.1⟩, hObsProp, rfl, hGetA0, hGetA1,
    gf192Batch2Hoist_rewriteCert.costDom, hHoistEv, hUnhoistEv⟩

/-! ## 4. Closed 0-Binder Inhabitedness Witnesses -/

@[expose] def vjeuxWitnessCell : Cell :=
  ⟨1, wordAt [3], (40 : UInt64).toBitVec⟩

theorem vjeux_predicates_witnessed :
    (∃ own total : UmemView,
      MachineSat #[] own thetaBankAccumPre ∧
      64 ≤ vjeuxWitnessMachState.meter ∧
      viewOp own .hole = some total ∧
      concreteUmemHeapModel.realizes vjeuxWitnessMachState total) ∧
    ProgHoare 64 (thetaBankAccumBody 8 2 12) thetaBankAccumPre thetaBankAccumPost ∧
    ((vjeuxUnrolled2TileStep.run 0 (fun _ => 0) vjeuxWitnessMachState).1 =
      .ok (.inr (.word 2)) (bankAccumIterSteps 12 2 vjeuxWitnessMachState)) ∧
    vjeuxZipperStackSim.execA
      ({ delta := 2, iterEq := rfl, machEq := rfl } :
        loopAbstractCat.Hom
          ⟨vjeuxWitnessMachState, 0⟩
          ⟨bankAccumIterSteps 12 2 vjeuxWitnessMachState, 2⟩) ∧
    Zipper.StoreTyped Zipper.BinaryCheck.layout vjeuxReadySlab
      Zipper.BinaryCheck.fork 0 Zipper.BinaryCheck.area ∧
    (soa3StreamRun 4 (soa3StreamInit gf192One gf192One gf192One gf192Zero gf192Zero)).bufA.wf ∧
    vjeuxZipperStackSim.SilentAtZero treeMiddleCost ∧
    vjeuxZipperStackSim.Aligned (vjeuxTrip vjeuxWitnessMachState 9).target ∧
    vjeuxZipperStackSim.execA
      (vjeuxZipperTower.bridge.abstractHom (vjeuxTrip vjeuxWitnessMachState 9).bridgeRun) := by
  have hHoare := thetaBankAccum_hoare_witness.2
  have hWin := (vjeuxTrip_window vjeuxWitnessMachState (by decide)).1 9 (by decide) (by decide)
  have hAligned : List.all [Atom.word vjeuxWitnessCell] Atom.aligned = true := by decide
  have hJoinSome : (joinAtoms [Atom.word vjeuxWitnessCell]).isSome = true := by decide
  obtain ⟨own, hJoin⟩ := Option.isSome_iff_exists.mp hJoinSome
  have hOwns : CellsSat [vjeuxWitnessCell] own := Owns.of_join hAligned hJoin
  have hSatPre : MachineSat #[] own thetaBankAccumPre := ⟨by decide, hOwns⟩
  have hSplit : viewOp own .hole = some own := viewOp_hole_right own
  have hMemCell : vjeuxWitnessMachState.mem vjeuxWitnessCell.space vjeuxWitnessCell.addr =
      vjeuxWitnessCell.val := by decide
  have hReal : concreteUmemHeapModel.realizes vjeuxWitnessMachState own :=
    CellsSat.realized hOwns (fun c hc => by
      obtain rfl := List.mem_singleton.mp hc
      exact hMemCell)
  have _hEndToEnd :=
    flagship_vjeux_creditZipper_end_to_end vjeuxWitnessMachState own .hole own
      hSatPre (Nat.le_refl 64) hSplit hReal
  exact ⟨⟨own, own, hSatPre, Nat.le_refl 64, hSplit, hReal⟩,
    hHoare,
    vjeuxUnrolled2Tile_exec_eq (fun _ => 0) vjeuxWitnessMachState (by decide),
    show (0 : Nat) = 0 ∧ 2 = 2 ∧ 2 = 2 ∧ 4 ≤ vjeuxWitnessMachState.meter from
      ⟨rfl, rfl, rfl, by decide⟩,
    vjeuxReadySlab_storeTyped,
    ((soa3Stream_midLane_not_wf gf192One gf192One gf192One gf192Zero gf192Zero).2.2 4
      (by decide)).1,
    vjeuxZipperStackSim_silentAtZero, hWin.2, hWin.1⟩

end Aurora.Meta.SkewVjeux

end
