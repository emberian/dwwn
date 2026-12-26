module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.SkewTower.Compose
public import Aurora.Proof.PresSquares
public import Aurora.Proof.PresSquares.Knowledge
public import Aurora.Proof.FoldCore.RamAndAccumulator
public import Aurora.Core.PadCoupling

/-!
# `Aurora.Proof.SkewPresBridge` — Witness-Carrying Skew Towers, `FoldAcc`-Backed Verifying Deferred Accumulation, & Straightline `RbrKnowledgeGhost.extract` `pullWit`

Connects `Aurora.Meta.SkewTower.Compose` (`CompCat`, `SkewImpl`, `Observability`, `Realizability`,
`observabilityCompose`, `realizabilityCompose`, `stackSplitInterpretability`) directly to
`Aurora.Proof.PresSquares` (`PresObj`, `Realizes`, `Pulls`, `RbrKnowledgeGhost.extract`),
`Aurora.Proof.FoldCore.RamAndAccumulator` (`FoldAcc`, `foldAccStep`), and
`Aurora.Core.PadCoupling` (`evalSem_pad_bijection`):

1. **Witness-Carrying Skew Bridges (`WitnessFiber`, `SkewWitnessBridge`)**:
   - Equips `CompCat` states with typed witness fibers (`Wit`, `Valid`, `stepWit`) isomorphic to
     `PresObj` + `Realizes`;
   - `pushWit` pushes valid abstract witnesses forward into concrete runs via `Realizability`;
   - `pullWit` flushes any in-flight concrete state via `Observability` recovery slack to an
     `ObservationPoint` and extracts a valid abstract witness (plus interpreted abstract run via
     `SplitInterpretability`);
   - `SkewWitnessBridge.stack` composes witness bridges across `(B₁ × B₂) ↓ Δ_M` using the
     canonical `Aurora.Meta.SkewTower.Compose` combinators **without materializing intermediate
     `M`-witnesses at non-coinciding concrete steps**.

2. **$K$-Step `FoldAcc`-Backed Deferred Accumulation with Equation-Verifying Root Decider**:
   - Anchors concrete accumulator states on `Aurora.Proof.FoldCore.FoldAcc` (`foldAccStep` merging
     sorted sparse RAM boundaries, combining Hilbert-90 square claims at arbitrary per-step
     challenges `γ : R`, and accumulating RBR soundness charges with **`0` decider openings**);
   - `.decideRoot` **verifies** the folded algebraic evaluation & GBF structure equations
     (`foldedWitEval = foldedEvalTarget ∧ foldedWitStruct = foldedStructTarget`) plus the folded
     Hilbert-90 square invariant (`sq = r * r`), promoting `pending` into `decided` strictly when
     all checks pass and rejecting invalid folded claims (`decideRoot_rejects_invalid_folded_claim`);
   - `deferredAcc_realizability_from_flushed` is parameterized over an arbitrary challenge schedule
     `chal : OuterAccClaim R → R` (never hardcoded to `1`).

3. **Straightline $\mathbb{F}_5$ $\gamma$-Folding `RbrKnowledgeGhost` Wired Directly Into `SkewWitnessBridge`**:
   - Proves `twoClaimFold_rbr_sound` (`badCard 0 = 1`, `1/5` adaptive knowledge error over $\mathbb{F}_5$)
     and `at_least_four_good_f5_challenges`;
   - Wires `twoClaimFoldKnowledgeGhost.extract` directly into `twoClaimF5SkewWitnessBridge.observeWit`,
     lifting 1-equation folded decider acceptance (`foldedDeciderF5Realizes`) across the 1-shot
     root-decider flush to valid 2-equation pre-fold abstract witnesses (`twoClaimF5Realizes`).
-/

public section

set_option autoImplicit false
set_option backward.match.sparseCases false

namespace Aurora.Proof.SkewPresBridge

open Aurora.Prelude
open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Meta.SkewTower
open Aurora.Proof.PresSquares
open Aurora.Proof.FoldCore
  (FoldAcc FoldStepPayload RamSlotVal StrictlySortedRamSlots mergeSparseRamSlots
   combineHilbertSquare foldAccStep)
open Aurora.Proof.Soundcalc (ExactRat)

/-! ## 1. Witness-Carrying Skew Bridges (`WitnessFiber`, `SkewWitnessBridge`, `pushWit`, `pullWit`, & `stack`) -/

/-- Typed witness fiber over states of a computation category `C`, equipped with forward witness
evolution along transitions of `C` (bridging `CompCat` directly to `PresObj` & `Realizes`). -/
structure WitnessFiber (C : CompCat) where
  Wit           : C.State → Type
  Valid         : ∀ (x : C.State), Wit x → Prop
  stepWit       : ∀ {x y : C.State}, C.Hom x y → Wit x → Wit y
  stepWit_valid : ∀ {x y : C.State} (f : C.Hom x y) (w : Wit x),
                    Valid x w → Valid y (stepWit f w)

namespace WitnessFiber

variable {C : CompCat} (W : WitnessFiber C)

/-- Canonical `PresObj` associated to a `WitnessFiber`. -/
@[expose] def toPresObj : PresObj where
  Stmt    := C.State
  Meaning := fun x => ∃ w : W.Wit x, W.Valid x w
  Wit     := W.Wit

/-- Canonical `Realizes` certificate tying `toPresObj.Meaning` to `W.Valid`. -/
@[expose] def toRealizes : Realizes W.toPresObj where
  valid        := W.Valid
  exactMeaning := fun _ => Iff.rfl

/-- Trivial unit witness fiber for witness-free computational layers. -/
@[expose] def unitFiber (D : CompCat) (Inv : D.State → Prop)
    (hStep : ∀ {x y : D.State}, D.Hom x y → Inv x → Inv y) : WitnessFiber D where
  Wit _ := PUnit
  Valid x _ := Inv x
  stepWit _ _ := PUnit.unit
  stepWit_valid f _ h := hStep f h

end WitnessFiber

/-- Witness-carrying skew bridge between `(A, WA)` and `(C, WC)` over `I : SkewImpl A C`:
- `realizeWit` constructively synthesizes a concrete witness at any `RealizationPoint`;
- `observeWit` pulls a concrete witness at any `ObservationPoint` back to a valid abstract witness
  (typed via `Aurora.Proof.PresSquares.Pulls`, accommodating both total extractors and RBR
  transcript-conditioned `RbrKnowledgeGhost.extract` extractors). -/
structure SkewWitnessBridge {A C : CompCat} (I : SkewImpl A C)
    (WA : WitnessFiber A) (WC : WitnessFiber C) where
  realizeWit       : ∀ (r : I.RealizationPoint),
                       WA.Wit (I.rAbstractState r) → WC.Wit (I.rConcreteState r)
  realizeWit_valid : ∀ (r : I.RealizationPoint) (wa : WA.Wit (I.rAbstractState r)),
                       WA.Valid (I.rAbstractState r) wa →
                       WC.Valid (I.rConcreteState r) (realizeWit r wa)
  observeWit       : ∀ (o : I.ObservationPoint),
                       WC.Wit (I.oConcreteState o) → Option (WA.Wit (I.oAbstractState o))
  observeWit_pulls : ∀ (o : I.ObservationPoint),
                       Pulls WA.toRealizes WC.toRealizes
                         (I.oAbstractState o) (I.oConcreteState o) (observeWit o)

namespace SkewWitnessBridge

/-- Build a `SkewWitnessBridge` when backward observation extraction is total. -/
@[expose] def ofTotal {A C : CompCat} {I : SkewImpl A C}
    {WA : WitnessFiber A} {WC : WitnessFiber C}
    (rWit : ∀ (r : I.RealizationPoint), WA.Wit (I.rAbstractState r) → WC.Wit (I.rConcreteState r))
    (rVal : ∀ (r : I.RealizationPoint) (wa : WA.Wit (I.rAbstractState r)),
              WA.Valid (I.rAbstractState r) wa → WC.Valid (I.rConcreteState r) (rWit r wa))
    (oWit : ∀ (o : I.ObservationPoint), WC.Wit (I.oConcreteState o) → WA.Wit (I.oAbstractState o))
    (oVal : ∀ (o : I.ObservationPoint) (wc : WC.Wit (I.oConcreteState o)),
              WC.Valid (I.oConcreteState o) wc → WA.Valid (I.oAbstractState o) (oWit o wc)) :
    SkewWitnessBridge I WA WC where
  realizeWit       := rWit
  realizeWit_valid := rVal
  observeWit o wc  := some (oWit o wc)
  observeWit_pulls := fun o wc hVal => ⟨oWit o wc, rfl, oVal o wc hVal⟩

/-- Result of pushing an abstract transition and valid abstract witness into concrete `C`. -/
structure PushedRun {A C : CompCat} (I : SkewImpl A C) (S : Test A)
    (WC : WitnessFiber C) (o : I.ObservationPoint) {a' : A.State}
    (_f : A.Hom (I.oAbstractState o) a') : Type where
  target      : I.RealizationPoint
  overshoot   : A.Hom a' (I.rAbstractState target)
  overshootOk : S overshoot
  concreteRun : C.Hom (I.oConcreteState o) (I.rConcreteState target)
  concreteWit : WC.Wit (I.rConcreteState target)

/-- **Forward Witness Realization (`pushWit`):**
Realizes any abstract transition `f` from `o` in `C` via `I.Realizability S` and pushes `wa`
across `f ≫ overshoot` into a concrete witness at the resulting `RealizationPoint`. -/
@[expose] def pushWit {A C : CompCat} {I : SkewImpl A C}
    {WA : WitnessFiber A} {WC : WitnessFiber C}
    (wb : SkewWitnessBridge I WA WC) {S : Test A} (real : I.Realizability S)
    (o : I.ObservationPoint) {a' : A.State} (f : A.Hom (I.oAbstractState o) a')
    (wa : WA.Wit (I.oAbstractState o)) :
    PushedRun I S WC o f :=
  let t := real o f
  let waTarget : WA.Wit (I.rAbstractState t.target) :=
    WA.stepWit (I.bridge.abstractHom t.bridgeRun) wa
  { target      := t.target
    overshoot   := t.slack
    overshootOk := t.slackOk
    concreteRun := I.bridge.concreteHom t.bridgeRun
    concreteWit := wb.realizeWit t.target waTarget }

theorem pushWit_valid {A C : CompCat} {I : SkewImpl A C}
    {WA : WitnessFiber A} {WC : WitnessFiber C}
    (wb : SkewWitnessBridge I WA WC) {S : Test A} (real : I.Realizability S)
    (o : I.ObservationPoint) {a' : A.State} (f : A.Hom (I.oAbstractState o) a')
    (wa : WA.Wit (I.oAbstractState o)) (hVal : WA.Valid (I.oAbstractState o) wa) :
    let res := wb.pushWit real o f wa
    WC.Valid (I.rConcreteState res.target) res.concreteWit := by
  intro res
  apply wb.realizeWit_valid
  exact WA.stepWit_valid _ wa hVal

/-- Result of flushing an in-flight concrete state `c` via `Observability` and extracting
both its abstract transition meaning (`SplitInterpretability`) and abstract witness (`pullWit`). -/
structure PulledObs {A C : CompCat} (I : SkewImpl A C) (S : Test C)
    (WA : WitnessFiber A) (r : I.RealizationPoint) (c : C.State) : Type where
  target       : I.ObservationPoint
  recovery     : C.Hom c (I.oConcreteState target)
  recoveryOk   : S recovery
  abstractRun  : A.Hom (I.rAbstractState r) (I.oAbstractState target)
  extractedWit : Option (WA.Wit (I.oAbstractState target))

/-- **Backward Witness Extraction From Any In-Flight Concrete State (`pullWit`):**
Given `obs : I.Observability S` and `si : I.SplitInterpretability`, flushes `c` along `S`-bounded
recovery slack `k` to an `ObservationPoint`, interprets `f ≫ k` in `A`, and extracts an abstract
witness from `WC.stepWit k wc`. -/
@[expose] def pullWit {A C : CompCat} {I : SkewImpl A C}
    {WA : WitnessFiber A} {WC : WitnessFiber C}
    (wb : SkewWitnessBridge I WA WC) {S : Test C}
    (obs : I.Observability S) (si : I.SplitInterpretability)
    (r : I.RealizationPoint) {c : C.State} (f : C.Hom (I.rConcreteState r) c)
    (wc : WC.Wit c) :
    PulledObs I S WA r c :=
  let t := obs r f
  { target       := t.target
    recovery     := t.slack
    recoveryOk   := t.slackOk
    abstractRun  := I.interpret si r t.target (C.comp f t.slack)
    extractedWit := wb.observeWit t.target (WC.stepWit t.slack wc) }

theorem pullWit_sound {A C : CompCat} {I : SkewImpl A C}
    {WA : WitnessFiber A} {WC : WitnessFiber C}
    (wb : SkewWitnessBridge I WA WC) {S : Test C}
    (obs : I.Observability S) (si : I.SplitInterpretability)
    (r : I.RealizationPoint) {c : C.State} (f : C.Hom (I.rConcreteState r) c)
    (wc : WC.Wit c) (hVal : WC.Valid c wc) :
    let res := wb.pullWit obs si r f wc
    ∃ wa : WA.Wit (I.oAbstractState res.target),
      res.extractedWit = some wa ∧ WA.Valid (I.oAbstractState res.target) wa := by
  intro res
  let t := obs r f
  have hStep : WC.Valid (I.oConcreteState t.target) (WC.stepWit t.slack wc) :=
    WC.stepWit_valid t.slack wc hVal
  exact wb.observeWit_pulls t.target (WC.stepWit t.slack wc) hStep

/-- Pull a concrete in-flight witness all the way back to the origin abstract state `I.rAbstractState r`
when abstract transitions carry a backward witness extractor `pullHomA` (such as `Recv` / `RbrGhost`). -/
@[expose] def pullWitToOrigin {A C : CompCat} {I : SkewImpl A C}
    {WA : WitnessFiber A} {WC : WitnessFiber C}
    (wb : SkewWitnessBridge I WA WC) {S : Test C}
    (obs : I.Observability S) (si : I.SplitInterpretability)
    (pullHomA : ∀ {x y : A.State}, A.Hom x y → WA.Wit y → Option (WA.Wit x))
    (r : I.RealizationPoint) {c : C.State} (f : C.Hom (I.rConcreteState r) c)
    (wc : WC.Wit c) : Option (WA.Wit (I.rAbstractState r)) :=
  let res := wb.pullWit obs si r f wc
  res.extractedWit.bind (pullHomA res.abstractRun)

theorem pullWitToOrigin_sound {A C : CompCat} {I : SkewImpl A C}
    {WA : WitnessFiber A} {WC : WitnessFiber C}
    (wb : SkewWitnessBridge I WA WC) {S : Test C}
    (obs : I.Observability S) (si : I.SplitInterpretability)
    (pullHomA : ∀ {x y : A.State}, A.Hom x y → WA.Wit y → Option (WA.Wit x))
    (hPullA : ∀ {x y : A.State} (g : A.Hom x y),
      Pulls WA.toRealizes WA.toRealizes x y (pullHomA g))
    (r : I.RealizationPoint) {c : C.State} (f : C.Hom (I.rConcreteState r) c)
    (wc : WC.Wit c) (hVal : WC.Valid c wc) :
    ∃ wa₀ : WA.Wit (I.rAbstractState r),
      wb.pullWitToOrigin obs si pullHomA r f wc = some wa₀ ∧
      WA.Valid (I.rAbstractState r) wa₀ := by
  obtain ⟨wa, hExt, hValA⟩ := wb.pullWit_sound obs si r f wc hVal
  let res := wb.pullWit obs si r f wc
  obtain ⟨wa₀, hOrig, hVal₀⟩ := hPullA res.abstractRun wa hValA
  refine ⟨wa₀, ?_, hVal₀⟩
  unfold pullWitToOrigin
  change res.extractedWit.bind (pullHomA res.abstractRun) = some wa₀
  rw [hExt]
  exact hOrig

/-- **Comma-Cospan Witness Bridge Composition (`SkewWitnessBridge.stack`):**
Composes `wbU : SkewWitnessBridge U WA WM` and `wbL : SkewWitnessBridge L WM WC` across
`U.stack L toObs toReal` (`(B₁ × B₂) ↓ Δ_M`) **without materializing intermediate `WM`-witnesses
during in-flight concrete steps**:
- At `StackRealizationPoint` `r`, Niefield's companion slack `r.slack : U.rConcreteState → L.rAbstractState`
  transports `wbU.realizeWit` forward via `WM.stepWit r.slack` into `wbL.realizeWit`;
- At `StackObservationPoint` `o`, Niefield's conjoint slack `o.slack : L.oAbstractState → U.oConcreteState`
  transports `wbL.observeWit` forward via `WM.stepWit o.slack` into `wbU.observeWit`! -/
@[expose] def stack {A M C : CompCat}
    {U : SkewImpl A M} {L : SkewImpl M C}
    {WA : WitnessFiber A} {WM : WitnessFiber M} {WC : WitnessFiber C}
    (wbU : SkewWitnessBridge U WA WM) (wbL : SkewWitnessBridge L WM WC)
    (toObs toReal : Test M) :
    SkewWitnessBridge (U.stack L toObs toReal) WA WC where
  realizeWit r wa :=
    wbL.realizeWit r.lowerPt (WM.stepWit r.slack (wbU.realizeWit r.upperPt wa))
  realizeWit_valid r wa hVal :=
    wbL.realizeWit_valid r.lowerPt _
      (WM.stepWit_valid r.slack _ (wbU.realizeWit_valid r.upperPt wa hVal))
  observeWit o wc :=
    (wbL.observeWit o.lowerPt wc).bind fun wm =>
      wbU.observeWit o.upperPt (WM.stepWit o.slack wm)
  observeWit_pulls o wc hVal := by
    obtain ⟨wm, hL, hValM⟩ := wbL.observeWit_pulls o.lowerPt wc hVal
    have hStepM : WM.Valid (U.oConcreteState o.upperPt) (WM.stepWit o.slack wm) :=
      WM.stepWit_valid o.slack wm hValM
    obtain ⟨wa, hU, hValA⟩ := wbU.observeWit_pulls o.upperPt (WM.stepWit o.slack wm) hStepM
    refine ⟨wa, ?_, hValA⟩
    dsimp only
    rw [hL]
    exact hU

/-- End-to-end stacked `pullWit` across `(B₁ × B₂) ↓ Δ_M` wired directly onto
`Aurora.Meta.SkewTower.observabilityCompose` and `Aurora.Meta.SkewTower.stackSplitInterpretability`. -/
theorem stack_pullWit_sound {A M C : CompCat}
    {U : SkewImpl A M} {L : SkewImpl M C}
    {WA : WitnessFiber A} {WM : WitnessFiber M} {WC : WitnessFiber C}
    (wbU : SkewWitnessBridge U WA WM) (wbL : SkewWitnessBridge L WM WC)
    (toObs toReal : Test M) {S : Test C}
    (obsU : U.Observability toObs) (obsL : L.Observability S)
    (siU : U.SplitInterpretability) (siL : L.SplitInterpretability)
    (r : (U.stack L toObs toReal).RealizationPoint)
    {c : C.State} (f : C.Hom ((U.stack L toObs toReal).rConcreteState r) c)
    (wc : WC.Wit c) (hVal : WC.Valid c wc) :
    let stackedWb := wbU.stack wbL toObs toReal
    let stackedObs := observabilityCompose U L toObs toReal obsU obsL
    let stackedSi := stackSplitInterpretability U L toObs toReal siU siL
    let res := stackedWb.pullWit stackedObs stackedSi r f wc
    ∃ wa : WA.Wit ((U.stack L toObs toReal).oAbstractState res.target),
      res.extractedWit = some wa ∧
      WA.Valid ((U.stack L toObs toReal).oAbstractState res.target) wa :=
  (wbU.stack wbL toObs toReal).pullWit_sound
    (observabilityCompose U L toObs toReal obsU obsL)
    (stackSplitInterpretability U L toObs toReal siU siL) r f wc hVal

end SkewWitnessBridge

/-! ## 2. $K$-Step `FoldAcc`-Backed Deferred Accumulation with Equation-Verifying Root Decider -/

/-- One link's outer claim in Selvage (`WARP` fixed-rate codeword evaluation claim +
`2026/538` commitment-free GBF structure evaluation claim + additive RBR charge). -/
structure OuterAccClaim (R : Type) where
  wordRoot        : Hash256
  evalTarget      : R
  gbfStructTarget : R
  stepRbrCharge   : Nat
  deriving DecidableEq, Repr

/-- Convert an outer claim + arbitrary folding challenge `γ` + optional sparse RAM delta &
Hilbert-90 square claim into a `FoldStepPayload R` for `Aurora.Proof.FoldCore.foldAccStep`. -/
@[expose] def OuterAccClaim.toFoldPayload {R : Type} (C : CommRingModel R)
    (γ : R) (cl : OuterAccClaim R)
    (ramDelta : List RamSlotVal) (hilbertSq : Option (R × R)) : FoldStepPayload R where
  cwyzChallenge   := (γ, C.zero)
  ramDelta        := ramDelta
  rbrStepNum      := cl.stepRbrCharge
  stepDigestWords := [cl.wordRoot.w0, cl.wordRoot.w1, cl.wordRoot.w2, cl.wordRoot.w3]
  blindedClaims   := []
  hilbertSquare   := hilbertSq
  daStage0Root    := []
  newQueries      := 0

/-- Initial empty `FoldAcc R` (`0` phases, empty sorted RAM boundary, `none` Hilbert claim). -/
@[expose] def emptyFoldAcc {R : Type} : FoldAcc R where
  cwyzPhases         := []
  phaseCount         := 0
  deferredWordClaims := []
  hilbertSquareClaim := none
  ramBoundary        := []
  rbrNum             := 0
  transcriptDigest   := []
  veiledQueriesUsed  := 0
  padBits            := 0

/-- Verify optional Hilbert-90 square invariant `sq = r * r` over `CommRingModel R`. -/
@[expose] def checkHilbertSquareOpt {R : Type} [DecidableEq R] (C : CommRingModel R) :
    Option (R × R) → Bool
  | none => true
  | some (r, sq) => decide (sq = C.mul r r)

/-- Abstract computation category of settled outer claims: transitions append verified claim batches. -/
abbrev SettledClaimsCat (R : Type) : CompCat where
  State := List (OuterAccClaim R)
  Hom xs ys := { suffix : List (OuterAccClaim R) // ys = xs ++ suffix }
  id xs := ⟨[], (List.append_nil xs).symm⟩
  comp {x _ _} f g :=
    ⟨f.1 ++ g.1, g.2.trans ((congrArg (· ++ g.1) f.2).trans (List.append_assoc x f.1 g.1))⟩
  id_comp f := Subtype.ext (List.nil_append f.1)
  comp_id f := Subtype.ext (List.append_nil f.1)
  assoc f g h := Subtype.ext (List.append_assoc f.1 g.1 h.1)

/-- Concrete accumulator machine state anchored directly on `Aurora.Proof.FoldCore.FoldAcc R`:
- `foldAcc`: open `[CWYZ26]` / sparse-RAM / Hilbert-90 / RBR folding accumulator updated via `foldAccStep`;
- `decided`: outer claims that have **passed** root-decider verification;
- `pending`: unopened `(γ_i, claim_i)` pairs folded since the last root decider;
- `foldedWitEval` / `foldedEvalTarget`: $\sum_i \gamma_i u_i$ vs $\sum_i \gamma_i \mu_i$;
- `foldedWitStruct` / `foldedStructTarget`: $\sum_i \gamma_i v_i$ vs $\sum_i \gamma_i \sigma_i$;
- `lastDeciderVerdict` & `rejectedBatches`: explicit verification audit trail of `.decideRoot`. -/
structure DeferredAccState (R : Type) where
  foldAcc            : FoldAcc R
  decided            : List (OuterAccClaim R)
  pending            : List (R × OuterAccClaim R)
  foldedWitEval      : R
  foldedEvalTarget   : R
  foldedWitStruct    : R
  foldedStructTarget : R
  lastDeciderVerdict : Option Bool := none
  rejectedBatches    : Nat := 0
  deriving DecidableEq, Repr

/-- Decider verification predicate checked by `.decideRoot`:
verifies BOTH the $\gamma$-folded outer codeword evaluation equation (`foldedWitEval = foldedEvalTarget`),
the $\gamma$-folded GBF structure equation (`foldedWitStruct = foldedStructTarget`), AND the
accumulated Hilbert-90 square invariant (`checkHilbertSquareOpt C s.foldAcc.hilbertSquareClaim`). -/
@[expose] def deciderChecksPass {R : Type} [DecidableEq R] (C : CommRingModel R)
    (s : DeferredAccState R) : Bool :=
  decide (s.foldedWitEval = s.foldedEvalTarget ∧ s.foldedWitStruct = s.foldedStructTarget) &&
  checkHilbertSquareOpt C s.foldAcc.hilbertSquareClaim

/-- Elementary concrete accumulator operations:
- `fold γ claim evalWit structWit ramDelta hilbertSq`: runs `foldAccStep C .localProver` and folds
  `(evalWit, structWit)` against `(claim.evalTarget, claim.gbfStructTarget)` at challenge `γ` with
  **`0` decider openings**;
- `decideRoot`: runs the **one-shot verifying root Decider** (`deciderChecksPass C s`), promoting
  `pending` to `decided` strictly when the folded algebraic equations and Hilbert-90 claim hold! -/
inductive AccOp (R : Type) where
  | fold (gamma : R) (claim : OuterAccClaim R) (evalWit : R) (structWit : R)
      (ramDelta : List RamSlotVal) (hilbertSq : Option (R × R))
  | decideRoot
  deriving DecidableEq, Repr

/-- Execute one concrete accumulator operation over `CommRingModel R`. -/
@[expose] def stepAccOp {R : Type} [DecidableEq R] (C : CommRingModel R)
    (s : DeferredAccState R) : AccOp R → DeferredAccState R
  | .fold γ cl u v ramDelta hilbertSq =>
    match foldAccStep C .localProver s.foldAcc (cl.toFoldPayload C γ ramDelta hilbertSq) with
    | none => s
    | some nextFoldAcc =>
      { s with
        foldAcc            := nextFoldAcc
        pending            := s.pending ++ [(γ, cl)]
        foldedWitEval      := C.add s.foldedWitEval (C.mul γ u)
        foldedEvalTarget   := C.add s.foldedEvalTarget (C.mul γ cl.evalTarget)
        foldedWitStruct    := C.add s.foldedWitStruct (C.mul γ v)
        foldedStructTarget := C.add s.foldedStructTarget (C.mul γ cl.gbfStructTarget) }
  | .decideRoot =>
    let cleanFoldAcc : FoldAcc R := { s.foldAcc with hilbertSquareClaim := none }
    if deciderChecksPass C s then
      { foldAcc            := cleanFoldAcc
        decided            := s.decided ++ s.pending.map Prod.snd
        pending            := []
        foldedWitEval      := C.zero
        foldedEvalTarget   := C.zero
        foldedWitStruct    := C.zero
        foldedStructTarget := C.zero
        lastDeciderVerdict := some true
        rejectedBatches    := s.rejectedBatches }
    else
      { foldAcc            := cleanFoldAcc
        decided            := s.decided
        pending            := []
        foldedWitEval      := C.zero
        foldedEvalTarget   := C.zero
        foldedWitStruct    := C.zero
        foldedStructTarget := C.zero
        lastDeciderVerdict := some false
        rejectedBatches    := s.rejectedBatches + 1 }

/-- **Invalid Folded Claims Are Rejected by `.decideRoot` (`decideRoot_rejects_invalid_folded_claim`):**
Whenever `s.foldedWitEval ≠ s.foldedEvalTarget`, `s.foldedWitStruct ≠ s.foldedStructTarget`, or
`s.foldAcc.hilbertSquareClaim` fails `sq = r * r`, `.decideRoot` records `lastDeciderVerdict = some false`,
increments `rejectedBatches`, and promotes **zero** false claims into `decided`! -/
theorem decideRoot_rejects_invalid_folded_claim {R : Type} [DecidableEq R]
    (C : CommRingModel R) (s : DeferredAccState R)
    (hInvalid : deciderChecksPass C s = false) :
    let s' := stepAccOp C s .decideRoot
    s'.lastDeciderVerdict = some false ∧
    s'.rejectedBatches = s.rejectedBatches + 1 ∧
    s'.decided = s.decided ∧
    s'.pending = [] := by
  intro s'
  dsimp only [s', stepAccOp]
  rw [hInvalid]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Execute a sequence of concrete accumulator operations. -/
@[expose] def runAccOps {R : Type} [DecidableEq R] (C : CommRingModel R) :
    DeferredAccState R → List (AccOp R) → DeferredAccState R
  | s, [] => s
  | s, op :: ops => runAccOps C (stepAccOp C s op) ops

theorem runAccOps_append {R : Type} [DecidableEq R] (C : CommRingModel R)
    (s : DeferredAccState R) (ops₁ ops₂ : List (AccOp R)) :
    runAccOps C s (ops₁ ++ ops₂) = runAccOps C (runAccOps C s ops₁) ops₂ := by
  induction ops₁ generalizing s with
  | nil => rfl
  | cons op rest ih => exact ih (stepAccOp C s op)

/-- Verified claims promoted into `decided` by one concrete step (`[]` on internal folds and
on rejected decider batches; `s.pending.map Prod.snd` strictly when `deciderChecksPass C s = true`). -/
@[expose] def promotedByStep {R : Type} [DecidableEq R] (C : CommRingModel R)
    (s : DeferredAccState R) : AccOp R → List (OuterAccClaim R)
  | .fold _ _ _ _ _ _ => []
  | .decideRoot => if deciderChecksPass C s then s.pending.map Prod.snd else []

theorem decided_stepAccOp {R : Type} [DecidableEq R] (C : CommRingModel R)
    (s : DeferredAccState R) (op : AccOp R) :
    (stepAccOp C s op).decided = s.decided ++ promotedByStep C s op := by
  cases op with
  | fold γ cl u v ram hs =>
    dsimp only [stepAccOp, promotedByStep]
    rw [List.append_nil]
    cases foldAccStep C .localProver s.foldAcc (cl.toFoldPayload C γ ram hs) <;> rfl
  | decideRoot =>
    dsimp only [stepAccOp, promotedByStep]
    cases deciderChecksPass C s with
    | true => rfl
    | false => exact (List.append_nil s.decided).symm

/-- Verified claims promoted into `decided` across a sequence of concrete operations. -/
@[expose] def promotedByOps {R : Type} [DecidableEq R] (C : CommRingModel R) :
    DeferredAccState R → List (AccOp R) → List (OuterAccClaim R)
  | _, [] => []
  | s, op :: rest => promotedByStep C s op ++ promotedByOps C (stepAccOp C s op) rest

theorem promotedByOps_append {R : Type} [DecidableEq R] (C : CommRingModel R)
    (s : DeferredAccState R) (ops₁ ops₂ : List (AccOp R)) :
    promotedByOps C s (ops₁ ++ ops₂) =
      promotedByOps C s ops₁ ++ promotedByOps C (runAccOps C s ops₁) ops₂ := by
  induction ops₁ generalizing s with
  | nil => exact (List.nil_append _).symm
  | cons op rest ih =>
    simp only [List.cons_append, promotedByOps, runAccOps, ih (stepAccOp C s op), List.append_assoc]

theorem decided_runAccOps {R : Type} [DecidableEq R] (C : CommRingModel R) :
    (ops : List (AccOp R)) → (s : DeferredAccState R) →
    (runAccOps C s ops).decided = s.decided ++ promotedByOps C s ops
  | [], s => (List.append_nil s.decided).symm
  | op :: rest, s => by
    simp only [runAccOps, promotedByOps]
    rw [decided_runAccOps C rest (stepAccOp C s op), decided_stepAccOp C s op, List.append_assoc]

/-- Count the number of heavy root-decider openings executed along `ops`. -/
@[expose] def countDeciderOps {R : Type} : List (AccOp R) → Nat
  | [] => 0
  | .fold _ _ _ _ _ _ :: rest => countDeciderOps rest
  | .decideRoot :: rest => 1 + countDeciderOps rest

theorem countDeciderOps_append {R : Type} (ops₁ ops₂ : List (AccOp R)) :
    countDeciderOps (ops₁ ++ ops₂) = countDeciderOps ops₁ + countDeciderOps ops₂ := by
  induction ops₁ with
  | nil => exact (Nat.zero_add _).symm
  | cons op rest ih =>
    cases op with
    | fold _ _ _ _ _ _ => exact ih
    | decideRoot =>
      simp only [List.cons_append, countDeciderOps, ih, Nat.add_assoc]

/-- Concrete computation category of $K$-step `FoldAcc`-backed deferred accumulation. -/
abbrev DeferredAccCat {R : Type} [DecidableEq R] (C : CommRingModel R) : CompCat where
  State := DeferredAccState R
  Hom s t := { ops : List (AccOp R) // runAccOps C s ops = t }
  id _ := ⟨[], rfl⟩
  comp {_ _ _} f g :=
    ⟨f.1 ++ g.1, (runAccOps_append C _ f.1 g.1).trans ((congrArg (runAccOps C · g.1) f.2).trans g.2)⟩
  id_comp f := Subtype.ext (List.nil_append f.1)
  comp_id f := Subtype.ext (List.append_nil f.1)
  assoc f g h := Subtype.ext (List.append_assoc f.1 g.1 h.1)

/-- Decider-opening cost functional on transitions of `DeferredAccCat C`. -/
@[expose] def deciderCost {R : Type} [DecidableEq R] (C : CommRingModel R)
    {x y : (DeferredAccCat C).State} (f : (DeferredAccCat C).Hom x y) : Nat :=
  countDeciderOps f.1

/-- Bridge `SettledClaimsCat R ← DeferredAccCat C → DeferredAccCat C`:
projects `s.decided` (the verified settled outer claims), so unverified or false in-flight claims
never enter `SettledClaimsCat R` unless `.decideRoot` passes `deciderChecksPass C`. -/
abbrev deferredAccBridge {R : Type} [DecidableEq R] (C : CommRingModel R) :
    Bridge (SettledClaimsCat R) (DeferredAccCat C) where
  B := DeferredAccCat C
  abstractLeg := {
    mapState s := s.decided
    mapHom {x _} f := ⟨promotedByOps C x f.1,
      (congrArg DeferredAccState.decided f.2.symm).trans (decided_runAccOps C f.1 x)⟩
    map_id _ := Subtype.ext rfl
    map_comp {x _ _} f g := Subtype.ext (by
      have hApp := promotedByOps_append C x f.1 g.1
      rw [f.2] at hApp
      exact hApp)
  }
  concreteLeg := CompFunctor.id (DeferredAccCat C)

/-- Flushed accumulator invariant characterizing `RealizationPoint`s and `ObservationPoint`s:
`pending = []`, zeroed folded accumulators, cleared `hilbertSquareClaim = none`, and sorted RAM. -/
@[expose] def IsFlushedAccState {R : Type} (C : CommRingModel R) (s : DeferredAccState R) : Prop :=
  s.pending = [] ∧
  s.foldedWitEval = C.zero ∧
  s.foldedEvalTarget = C.zero ∧
  s.foldedWitStruct = C.zero ∧
  s.foldedStructTarget = C.zero ∧
  s.foldAcc.hilbertSquareClaim = none ∧
  StrictlySortedRamSlots s.foldAcc.ramBoundary = true

/-- **`DeferredAccSkew`:**
- `RealizationPoint`: flushed `FoldAcc`-backed accumulator state (`IsFlushedAccState C s`) ready
  to fold a new $K$-step batch;
- `ObservationPoint`: decided accumulator state (`s.pending = []`) produced by `.decideRoot`. -/
abbrev deferredAccSkew {R : Type} [DecidableEq R] (C : CommRingModel R) :
    SkewImpl (SettledClaimsCat R) (DeferredAccCat C) where
  bridge := deferredAccBridge C
  RealizationPoint := { s : DeferredAccState R // IsFlushedAccState C s }
  ObservationPoint := { s : DeferredAccState R // IsFlushedAccState C s }
  realizeAt r := r.1
  observeAt o := o.1

/-- Canonical initial `RealizationPoint` for any already-settled claim list `xs`. -/
@[expose] def mkInitialAccRealizationPoint {R : Type} [DecidableEq R] (C : CommRingModel R)
    (xs : List (OuterAccClaim R)) : (deferredAccSkew C).RealizationPoint :=
  ⟨{ foldAcc            := emptyFoldAcc
     decided            := xs
     pending            := []
     foldedWitEval      := C.zero
     foldedEvalTarget   := C.zero
     foldedWitStruct    := C.zero
     foldedStructTarget := C.zero },
   ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Closed Gate-4 witness establishing `IsFlushedAccState`. -/
theorem isFlushedAccState_empty_witness :
    IsFlushedAccState GF2_64.ringModel (mkInitialAccRealizationPoint GF2_64.ringModel []).1 :=
  (mkInitialAccRealizationPoint GF2_64.ringModel []).2

/-- Build an honest $K$-step internal folding run using per-claim challenges `(γ_i, claim_i)`. -/
@[expose] def buildBatchFoldOps {R : Type} (batch : List (R × OuterAccClaim R)) :
    List (AccOp R) :=
  batch.map fun p => AccOp.fold p.1 p.2 p.2.evalTarget p.2.gbfStructTarget [] none

@[expose] def sumBatchRbr {R : Type} : List (R × OuterAccClaim R) → Nat
  | [] => 0
  | (_, cl) :: rest => cl.stepRbrCharge + sumBatchRbr rest

/-- **$K$-Step Internal Folding Uses Zero Decider Openings & Advances `FoldAcc`
(`batchFoldOps_zero_deciderCost`):**
For any $K$ and arbitrary per-step challenges $\gamma_i \in R$, folding `batch` from any sorted-RAM
state `s` incurs `0` decider openings, advances `foldAcc.phaseCount` by `batch.length` and
`foldAcc.rbrNum` by `sumBatchRbr batch`, and maintains exact witness-target equality. -/
theorem batchFoldOps_zero_deciderCost {R : Type} [DecidableEq R] (C : CommRingModel R)
    (batch : List (R × OuterAccClaim R)) (s : DeferredAccState R)
    (hSort : StrictlySortedRamSlots s.foldAcc.ramBoundary = true)
    (hEvalEq : s.foldedWitEval = s.foldedEvalTarget)
    (hStructEq : s.foldedWitStruct = s.foldedStructTarget) :
    let sEnd := runAccOps C s (buildBatchFoldOps batch)
    countDeciderOps (buildBatchFoldOps batch) = 0 ∧
    sEnd.decided = s.decided ∧
    sEnd.pending = s.pending ++ batch ∧
    sEnd.foldAcc.phaseCount = s.foldAcc.phaseCount + batch.length ∧
    sEnd.foldAcc.rbrNum = s.foldAcc.rbrNum + sumBatchRbr batch ∧
    sEnd.foldAcc.hilbertSquareClaim = s.foldAcc.hilbertSquareClaim ∧
    StrictlySortedRamSlots sEnd.foldAcc.ramBoundary = true ∧
    sEnd.foldedWitEval = sEnd.foldedEvalTarget ∧
    sEnd.foldedWitStruct = sEnd.foldedStructTarget := by
  induction batch generalizing s with
  | nil =>
    exact ⟨rfl, rfl, (List.append_nil s.pending).symm,
      (Nat.add_zero _).symm, (Nat.add_zero _).symm, rfl, hSort, hEvalEq, hStructEq⟩
  | cons hd tl ih =>
    rcases hd with ⟨γ, cl⟩
    have hMergeNil : mergeSparseRamSlots s.foldAcc.ramBoundary [] = some s.foldAcc.ramBoundary := by
      induction s.foldAcc.ramBoundary with
      | nil => rfl
      | cons _ _ _ => rfl
    have hCombNone :
        combineHilbertSquare C γ s.foldAcc.hilbertSquareClaim none = s.foldAcc.hilbertSquareClaim :=
      Aurora.Proof.FoldCore.combineHilbertSquare_none C γ s.foldAcc.hilbertSquareClaim
    have hFoldStep :
        foldAccStep C .localProver s.foldAcc (cl.toFoldPayload C γ [] none) =
        some { cwyzPhases         := (γ, C.zero) :: s.foldAcc.cwyzPhases
               phaseCount         := s.foldAcc.phaseCount + 1
               deferredWordClaims := s.foldAcc.deferredWordClaims
               hilbertSquareClaim := s.foldAcc.hilbertSquareClaim
               ramBoundary        := s.foldAcc.ramBoundary
               rbrNum             := s.foldAcc.rbrNum + cl.stepRbrCharge
               transcriptDigest   := s.foldAcc.transcriptDigest ++
                 [cl.wordRoot.w0, cl.wordRoot.w1, cl.wordRoot.w2, cl.wordRoot.w3]
               veiledQueriesUsed  := s.foldAcc.veiledQueriesUsed
               padBits            := s.foldAcc.padBits } := by
      unfold foldAccStep OuterAccClaim.toFoldPayload
      have hBothSort : (StrictlySortedRamSlots s.foldAcc.ramBoundary && StrictlySortedRamSlots []) = true := by
        rw [hSort]; rfl
      rw [hBothSort]
      dsimp only [↓reduceIte]
      rw [hMergeNil, hCombNone]
      rfl
    let s₁ := stepAccOp C s (.fold γ cl cl.evalTarget cl.gbfStructTarget [] none)
    have hs₁ : s₁ =
        { s with
          foldAcc := { cwyzPhases         := (γ, C.zero) :: s.foldAcc.cwyzPhases
                       phaseCount         := s.foldAcc.phaseCount + 1
                       deferredWordClaims := s.foldAcc.deferredWordClaims
                       hilbertSquareClaim := s.foldAcc.hilbertSquareClaim
                       ramBoundary        := s.foldAcc.ramBoundary
                       rbrNum             := s.foldAcc.rbrNum + cl.stepRbrCharge
                       transcriptDigest   := s.foldAcc.transcriptDigest ++
                         [cl.wordRoot.w0, cl.wordRoot.w1, cl.wordRoot.w2, cl.wordRoot.w3]
                       veiledQueriesUsed  := s.foldAcc.veiledQueriesUsed
                       padBits            := s.foldAcc.padBits }
          pending := s.pending ++ [(γ, cl)]
          foldedWitEval := C.add s.foldedWitEval (C.mul γ cl.evalTarget)
          foldedEvalTarget := C.add s.foldedEvalTarget (C.mul γ cl.evalTarget)
          foldedWitStruct := C.add s.foldedWitStruct (C.mul γ cl.gbfStructTarget)
          foldedStructTarget := C.add s.foldedStructTarget (C.mul γ cl.gbfStructTarget) } := by
      dsimp only [s₁, stepAccOp]
      rw [hFoldStep]
    have hSort₁ : StrictlySortedRamSlots s₁.foldAcc.ramBoundary = true := by
      rw [hs₁]; exact hSort
    have hEval₁ : s₁.foldedWitEval = s₁.foldedEvalTarget := by
      rw [hs₁]; dsimp only; rw [hEvalEq]
    have hStruct₁ : s₁.foldedWitStruct = s₁.foldedStructTarget := by
      rw [hs₁]; dsimp only; rw [hStructEq]
    have hRec := ih s₁ hSort₁ hEval₁ hStruct₁
    simp only [s₁, buildBatchFoldOps, List.map_cons, runAccOps, countDeciderOps, sumBatchRbr, List.length_cons] at hRec hs₁ ⊢
    rcases hRec with ⟨hC, hDec, hPend, hPh, hRbr, hHilb, hSRam, hEvEnd, hStEnd⟩
    refine ⟨hC, ?_, ?_, ?_, ?_, ?_, hSRam, hEvEnd, hStEnd⟩
    · rw [hDec, hs₁]
    · rw [hPend, hs₁]; simp only [List.append_assoc, List.singleton_append]
    · rw [hPh, hs₁]; dsimp only; omega
    · rw [hRbr, hs₁]; dsimp only; omega
    · rw [hHilb, hs₁]

private theorem stepAccOp_preserves_sorted_ram {R : Type} [DecidableEq R] (C : CommRingModel R)
    (s : DeferredAccState R) (op : AccOp R)
    (hSort : StrictlySortedRamSlots s.foldAcc.ramBoundary = true) :
    StrictlySortedRamSlots (stepAccOp C s op).foldAcc.ramBoundary = true := by
  cases op with
  | fold γ cl u v ram hs =>
    dsimp only [stepAccOp]
    cases hStep : foldAccStep C .localProver s.foldAcc (cl.toFoldPayload C γ ram hs) with
    | none => exact hSort
    | some nextAcc =>
      exact Aurora.Proof.FoldCore.foldAccStep_preserves_strictSort C .localProver
        s.foldAcc nextAcc _ hStep
  | decideRoot =>
    dsimp only [stepAccOp]
    cases deciderChecksPass C s <;> exact hSort

private theorem runAccOps_preserves_sorted_ram {R : Type} [DecidableEq R] (C : CommRingModel R) :
    (ops : List (AccOp R)) → (s : DeferredAccState R) →
    StrictlySortedRamSlots s.foldAcc.ramBoundary = true →
    StrictlySortedRamSlots (runAccOps C s ops).foldAcc.ramBoundary = true
  | [], _, h => h
  | op :: rest, s, h =>
    runAccOps_preserves_sorted_ram C rest (stepAccOp C s op)
      (stepAccOp_preserves_sorted_ram C s op h)

/-- **One-Shot Verifying Root Decider Recovery (`deferredAcc_observability_one_decider`):**
From any state `z` reachable from a `RealizationPoint` `r`, running `.decideRoot` preserves sorted
RAM, verifies `deciderChecksPass C z`, and reaches a flushed `ObservationPoint` in cost `1`
(`within (deciderCost C) 1`)! -/
@[expose] def deferredAcc_observability_one_decider {R : Type} [DecidableEq R] (C : CommRingModel R) :
    (deferredAccSkew C).Observability (within (deciderCost C) 1) :=
  fun r {z} f =>
    let zDec := stepAccOp C z .decideRoot
    have hSortZ : StrictlySortedRamSlots z.foldAcc.ramBoundary = true := by
      rw [← f.2]
      exact runAccOps_preserves_sorted_ram C f.1 r.1 r.2.2.2.2.2.2.2
    have hFlushed : IsFlushedAccState C zDec := by
      dsimp only [zDec, stepAccOp, IsFlushedAccState]
      cases deciderChecksPass C z <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hSortZ⟩
    let kDecide : (DeferredAccCat C).Hom z zDec := ⟨[.decideRoot], rfl⟩
    { target     := ⟨zDec, hFlushed⟩
      bridgeRun  := (DeferredAccCat C).comp f kDecide
      slack      := kDecide
      slackOk    := ⟨Nat.le_refl 1⟩
      accountsEq := rfl }

/-- `deferredAccSkew C` enjoys `FaithfulInterpretability` (hence `SplitInterpretability`). -/
@[expose] def deferredAcc_faithfulInterpretability {R : Type} [DecidableEq R] (C : CommRingModel R) :
    (deferredAccSkew C).FaithfulInterpretability where
  lift _ _ f := ⟨f, rfl⟩
  unique l := by
    rcases l with ⟨g, hEq⟩
    dsimp only [deferredAccSkew, Bridge.concreteHom, deferredAccBridge, CompFunctor.id] at hEq
    subst hEq
    rfl

@[expose] def deferredAcc_splitInterpretability {R : Type} [DecidableEq R] (C : CommRingModel R) :
    (deferredAccSkew C).SplitInterpretability :=
  (deferredAcc_faithfulInterpretability C).toSplit

@[expose] def settledNoSlackAppendNil {R : Type} (xs : List (OuterAccClaim R)) :
    NoSlack (SettledClaimsCat R) (⟨[], rfl⟩ : (SettledClaimsCat R).Hom xs (xs ++ [])) :=
  let aux : ∀ (ys : List (OuterAccClaim R)) (_h : xs = ys) (p : ys = xs ++ []),
      NoSlack (SettledClaimsCat R) (⟨[], p⟩ : (SettledClaimsCat R).Hom xs ys) := by
    intro ys h _
    subst h
    exact ⟨rfl, rfl⟩
  aux (xs ++ []) (List.append_nil xs).symm rfl

private theorem map_snd_pairWith {α β : Type} (g : β → α) :
    (xs : List β) → (xs.map fun x => (g x, x)).map Prod.snd = xs
  | [] => rfl
  | x :: rest => congrArg (x :: ·) (map_snd_pairWith g rest)

/-- **Challenge-Parameterized Forward `Realizability` (`deferredAcc_realizability`):**
Parameterized over **any** per-claim folding challenge function `chal : OuterAccClaim R → R`
(never hardcoded to `1`!): folds `f.1` at challenges `chal cl` via `foldAccStep` and runs
`.decideRoot`, **proving `deciderChecksPass C = true`** and settling every claim with `noSlack`! -/
@[expose] def deferredAcc_realizability {R : Type} [DecidableEq R]
    (C : CommRingModel R) (chal : OuterAccClaim R → R) :
    (deferredAccSkew C).Realizability (noSlack (SettledClaimsCat R)) :=
  fun o {z} f =>
    let s₀ := o.1
    let hFlushed := o.2
    let batch : List (R × OuterAccClaim R) := f.1.map fun cl => (chal cl, cl)
    let foldOps := buildBatchFoldOps batch
    let sMid := runAccOps C s₀ foldOps
    let allOps := foldOps ++ [.decideRoot]
    let sEnd := runAccOps C s₀ allOps
    have hMidProps := batchFoldOps_zero_deciderCost C batch s₀ hFlushed.2.2.2.2.2.2
      (hFlushed.2.1.trans hFlushed.2.2.1.symm)
      (hFlushed.2.2.2.1.trans hFlushed.2.2.2.2.1.symm)
    have hPass : deciderChecksPass C sMid = true := by
      unfold deciderChecksPass
      have hHilbNone : sMid.foldAcc.hilbertSquareClaim = none :=
        hMidProps.2.2.2.2.2.1.trans hFlushed.2.2.2.2.2.1
      rw [hHilbNone]
      have hDec : decide (sMid.foldedWitEval = sMid.foldedEvalTarget ∧
          sMid.foldedWitStruct = sMid.foldedStructTarget) = true :=
        decide_eq_true ⟨hMidProps.2.2.2.2.2.2.2.1, hMidProps.2.2.2.2.2.2.2.2⟩
      rw [hDec]
      rfl
    have hsEndEq : sEnd = stepAccOp C sMid .decideRoot :=
      runAccOps_append C s₀ foldOps [.decideRoot]
    have hFlushedEnd : IsFlushedAccState C sEnd := by
      unfold IsFlushedAccState
      rw [hsEndEq]
      dsimp only [stepAccOp]
      rw [hPass]
      simp only [↓reduceIte]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, hMidProps.2.2.2.2.2.2.1⟩
    have hDecidedEnd : sEnd.decided = z := by
      rw [hsEndEq]
      dsimp only [stepAccOp]
      rw [hPass]
      simp only [↓reduceIte]
      rw [hMidProps.2.1, hMidProps.2.2.1, hFlushed.1, List.nil_append]
      dsimp only [batch]
      rw [map_snd_pairWith chal f.1]
      exact f.2.symm
    let rTarget : (deferredAccSkew C).RealizationPoint := ⟨sEnd, hFlushedEnd⟩
    let slackCast : (SettledClaimsCat R).Hom z sEnd.decided :=
      Eq.rec (motive := fun x _ => (SettledClaimsCat R).Hom z x)
        (⟨[], (List.append_nil z).symm⟩ : (SettledClaimsCat R).Hom z z) hDecidedEnd.symm
    have hNoSlackCast : NoSlack (SettledClaimsCat R) slackCast := by
      have aux : ∀ (x : List (OuterAccClaim R)) (p : z = x),
          NoSlack (SettledClaimsCat R)
            (Eq.rec (motive := fun y _ => (SettledClaimsCat R).Hom z y)
              (⟨[], (List.append_nil z).symm⟩ : (SettledClaimsCat R).Hom z z) p) := by
        intro x p; subst p; exact ⟨rfl, rfl⟩
      exact aux sEnd.decided hDecidedEnd.symm
    { target     := rTarget
      bridgeRun  := (⟨allOps, rfl⟩ : (DeferredAccCat C).Hom s₀ sEnd)
      slack      := slackCast
      slackOk    := hNoSlackCast
      accountsEq := by
        apply Subtype.ext
        have h1 := decided_runAccOps C allOps s₀
        change sEnd.decided = s₀.decided ++ promotedByOps C s₀ allOps at h1
        have hSlackVal : slackCast.1 = [] := by
          have aux : ∀ (x : List (OuterAccClaim R)) (p : z = x),
              (Eq.rec (motive := fun y _ => (SettledClaimsCat R).Hom z y)
                (⟨[], (List.append_nil z).symm⟩ : (SettledClaimsCat R).Hom z z) p).1 = [] := by
            intro x p; subst p; rfl
          exact aux sEnd.decided hDecidedEnd.symm
        change promotedByOps C s₀ allOps = f.1 ++ slackCast.1
        rw [hSlackVal, List.append_nil]
        have h2 : s₀.decided ++ promotedByOps C s₀ allOps = s₀.decided ++ f.1 := by
          rw [← h1, hDecidedEnd]
          exact f.2
        exact List.append_cancel_left h2 }

/-! ## 3. Prime-Field $\mathbb{F}_5$ $\gamma$-Folding `RbrKnowledgeGhost` & Non-Identity `extract` `SkewWitnessBridge` -/

abbrev F5 := Fin 5

@[expose] def f5Add (x y : F5) : F5 :=
  ⟨(x.val + y.val) % 5, Nat.mod_lt _ (by decide)⟩

@[expose] def f5Sub (x y : F5) : F5 :=
  ⟨(x.val + 5 - y.val) % 5, Nat.mod_lt _ (by decide)⟩

@[expose] def f5Mul (x y : F5) : F5 :=
  ⟨(x.val * y.val) % 5, Nat.mod_lt _ (by decide)⟩

private theorem fin5_cases (x : F5) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | _ + 5 => omega

private theorem f5Sub_eq_zero_iff (x y : F5) : f5Sub x y = 0 ↔ x = y := by
  rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases y with rfl | rfl | rfl | rfl | rfl <;>
    decide

private theorem f5Mul_eq_zero (x y : F5) (h : f5Mul x y = 0) : x = 0 ∨ y = 0 := by
  rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases y with rfl | rfl | rfl | rfl | rfl <;>
    revert h <;> decide

private theorem f5Sub_add_same_left (u x y : F5) :
    f5Sub (f5Add u x) (f5Add u y) = f5Sub x y := by
  rcases fin5_cases u with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases y with rfl | rfl | rfl | rfl | rfl <;>
    decide

private theorem f5Sub_mul_right (a b u : F5) :
    f5Sub (f5Mul a u) (f5Mul b u) = f5Mul (f5Sub a b) u := by
  rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases u with rfl | rfl | rfl | rfl | rfl <;>
    decide

private theorem f5Sub_mul_left (c x y : F5) :
    f5Sub (f5Mul c x) (f5Mul c y) = f5Mul c (f5Sub x y) := by
  rcases fin5_cases c with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases y with rfl | rfl | rfl | rfl | rfl <;>
    decide

private theorem f5Add_cancel_right (a b c : F5) (h : f5Add a c = f5Add b c) : a = b := by
  rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases c with rfl | rfl | rfl | rfl | rfl <;>
    revert h <;> decide

/-- Two distinct folding challenges $\gamma \neq \delta$ in $\mathbb{F}_5$ cannot both collide on
an invalid pair $(u_0, u_1) \neq (\mu_0, \mu_1)$: at most `1` challenge out of `5` is bad! -/
theorem f5_fold_unique_bad_challenge (u₀ u₁ μ₀ μ₁ γ δ : F5)
    (hγ : f5Add u₀ (f5Mul γ u₁) = f5Add μ₀ (f5Mul γ μ₁))
    (hδ : f5Add u₀ (f5Mul δ u₁) = f5Add μ₀ (f5Mul δ μ₁))
    (hNe : γ ≠ δ) : u₀ = μ₀ ∧ u₁ = μ₁ := by
  have hDiff :
      f5Sub (f5Add u₀ (f5Mul γ u₁)) (f5Add u₀ (f5Mul δ u₁)) =
      f5Sub (f5Add μ₀ (f5Mul γ μ₁)) (f5Add μ₀ (f5Mul δ μ₁)) := by
    rw [hγ, hδ]
  rw [f5Sub_add_same_left, f5Sub_add_same_left, f5Sub_mul_right, f5Sub_mul_right] at hDiff
  have hZero : f5Mul (f5Sub γ δ) (f5Sub u₁ μ₁) = 0 := by
    rw [← f5Sub_mul_left]
    exact (f5Sub_eq_zero_iff _ _).mpr hDiff
  have hγδNe : f5Sub γ δ ≠ 0 := fun h0 => hNe ((f5Sub_eq_zero_iff γ δ).mp h0)
  have hu₁ : u₁ = μ₁ := by
    cases f5Mul_eq_zero _ _ hZero with
    | inl hBad => exact absurd hBad hγδNe
    | inr hOk => exact (f5Sub_eq_zero_iff u₁ μ₁).mp hOk
  subst hu₁
  exact ⟨f5Add_cancel_right u₀ μ₀ (f5Mul γ u₁) hγ, rfl⟩

/-- Two-claim outer accumulation presentation over $\mathbb{F}_5$:
statement `(u₀, u₁, μ₀, μ₁)` binds committed evaluations `(u₀, u₁)` against public targets `(μ₀, μ₁)`. -/
abbrev twoClaimF5Pres : PresObj where
  Stmt    := F5 × F5 × F5 × F5
  Meaning := fun s => ∃ w : F5 × F5, w.1 = s.1 ∧ w.2 = s.2.1 ∧ w.1 = s.2.2.1 ∧ w.2 = s.2.2.2
  Wit     := fun _ => F5 × F5

@[expose] def twoClaimF5Realizes : Realizes twoClaimF5Pres where
  valid s w := w.1 = s.1 ∧ w.2 = s.2.1 ∧ w.1 = s.2.2.1 ∧ w.2 = s.2.2.2
  exactMeaning _ := Iff.rfl

/-- Decider output presentation over $\mathbb{F}_5$: single folded check `foldedDiff == 0`. -/
abbrev foldedDeciderF5Pres : PresObj where
  Stmt    := (F5 × F5) × Bool
  Meaning := fun b => ∃ w : F5 × F5, w = b.1 ∧ b.2 = true
  Wit     := fun _ => F5 × F5

@[expose] def foldedDeciderF5Realizes : Realizes foldedDeciderF5Pres where
  valid b w := w = b.1 ∧ b.2 = true
  exactMeaning _ := Iff.rfl

/-- 1-round $\gamma$-folding + 1-shot root-decider receiver over $\mathbb{F}_5$:
checks only the single $\gamma$-folded equation $u_0 + \gamma u_1 = \mu_0 + \gamma \mu_1$. -/
@[expose] def twoClaimFoldRecv :
    Recv F5 Unit (F5 × F5 × F5 × F5) ((F5 × F5) × Bool) where
  N := 1
  run s tr :=
    match tr with
    | [(_, γ)] =>
      let (u₀, u₁, μ₀, μ₁) := s
      if f5Add u₀ (f5Mul γ u₁) == f5Add μ₀ (f5Mul γ μ₁) then
        some ((u₀, u₁), true)
      else
        none
    | _ => none

/-- Straightline `RbrKnowledgeGhost` for 2-claim deferred $\gamma$-folding + 1-shot root Decider
over $\mathbb{F}_5$ (`badCard 0 = 1`, `sumBadCard = 1`, zero rewinding!). -/
@[expose] def twoClaimFoldKnowledgeGhost :
    RbrKnowledgeGhost twoClaimF5Realizes foldedDeciderF5Realizes twoClaimFoldRecv where
  Witness _ _ := F5 × F5
  state s pref w :=
    match pref with
    | [] => w.1 = s.1 ∧ w.2 = s.2.1 ∧ w.1 = s.2.2.1 ∧ w.2 = s.2.2.2
    | [(_, γ)] =>
      w.1 = s.1 ∧ w.2 = s.2.1 ∧
        f5Add s.1 (f5Mul γ s.2.1) = f5Add s.2.2.1 (f5Mul γ s.2.2.2)
    | _ => False
  extractRoot _ w := some w
  extractRev _ _ _ _ w := w
  extractLeaf _ _ _ _ w := w
  emptyTranscript _ w hSt := ⟨w, rfl, hSt⟩
  fullTranscript s tr b hRun w hLen hVal := by
    rcases tr with _ | ⟨⟨_, γ⟩, _ | _⟩
    · cases hLen
    · unfold twoClaimFoldRecv at hRun
      dsimp only at hRun
      cases hEq : (f5Add s.1 (f5Mul γ s.2.1) == f5Add s.2.2.1 (f5Mul γ s.2.2.2)) with
      | false => rw [hEq] at hRun; cases hRun
      | true =>
        rw [hEq] at hRun
        simp only [↓reduceIte] at hRun
        injection hRun with hbEq
        subst hbEq
        rcases hVal with ⟨hwEq, _⟩
        rw [hwEq]
        exact ⟨rfl, rfl, beq_iff_eq.mp hEq⟩
    · cases hLen
  badCard
    | 0 => 1
    | _ => 0
  flip_bound_rev := by
    intro s rev m hLt L hNd hFlip
    rw [List.length_reverse] at hLt ⊢
    cases rev with
    | cons _ _ =>
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hLt))
    | nil =>
      cases L with
      | nil => exact Nat.zero_le 1
      | cons γ rest =>
        cases rest with
        | nil => exact Nat.le_refl 1
        | cons δ _ =>
          exfalso
          have hNe : γ ≠ δ := fun hEq => hNd.1 (hEq ▸ .head _)
          apply hFlip γ (.head _)
          rintro ⟨_, hNotPreγ, hPostγ⟩
          apply hFlip δ (.tail _ (.head _))
          rintro ⟨_, _, hPostδ⟩
          dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append] at hNotPreγ hPostγ hPostδ
          obtain ⟨hw1, hw2, hFoldγ⟩ := hPostγ
          obtain ⟨_, _, hFoldδ⟩ := hPostδ
          obtain ⟨h0, h1⟩ := f5_fold_unique_bad_challenge s.1 s.2.1 s.2.2.1 s.2.2.2 γ δ
            hFoldγ hFoldδ hNe
          exact hNotPreγ ⟨hw1, hw2, hw1.trans h0, hw2.trans h1⟩

/-- Check whether `tr` triggers a false decider acceptance without valid witness extraction. -/
@[expose] def twoClaimFoldBadEvent (stmt : F5 × F5 × F5 × F5) (tr : List (Unit × F5)) : Bool :=
  match hRun : twoClaimFoldRecv.run stmt tr with
  | none => false
  | some b =>
    match twoClaimFoldKnowledgeGhost.extract stmt tr b hRun b.1 with
    | none => true
    | some u =>
      !(decide (u.1 = stmt.1 ∧ u.2 = stmt.2.1 ∧ u.1 = stmt.2.2.1 ∧ u.2 = stmt.2.2.2))

/-- **Straightline Knowledge Extraction Bound for Deferred $\gamma$-Folding (`twoClaimFold_rbr_sound`):**
On any adaptive prover `send`, the probability over uniform $\gamma \in \mathbb{F}_5$ that the
1-shot root Decider accepts while `twoClaimFoldKnowledgeGhost.extract` fails to return valid
witnesses for **both** accumulated outer claims is bounded by `1 / 5` (`sumBadCard = 1`). -/
theorem twoClaimFold_rbr_sound (stmt : F5 × F5 × F5 × F5)
    (send : List (Unit × F5) → Unit) :
    let coins : List F5 := [0, 1, 2, 3, 4]
    let pos : 0 < coins.length := by decide
    ((samplePlay send coins pos twoClaimFoldRecv.N).probOf (twoClaimFoldBadEvent stmt)).le
      (ExactRat.mkPos 1 5 (by decide)) := by
  intro coins pos
  have nd : ListNodup coins := by
    refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil] <;> decide
  refine twoClaimFoldKnowledgeGhost.adaptive_knowledge_probability stmt send coins nd pos
    (twoClaimFoldBadEvent stmt) ?_
  intro tr hLen hBad
  unfold twoClaimFoldBadEvent at hBad
  split at hBad
  · cases hBad
  · rename_i b hRun
    have hbTrue : b.2 = true := by
      rcases tr with _ | ⟨⟨_, γ⟩, _ | _⟩
      · cases hLen
      · unfold twoClaimFoldRecv at hRun
        dsimp only at hRun
        split at hRun
        · injection hRun with hEq; rw [← hEq]
        · cases hRun
      · cases hLen
    refine ⟨b, hRun, b.1, ⟨rfl, hbTrue⟩, ?_⟩
    rintro ⟨u, hExt, hVal⟩
    rw [hExt] at hBad
    dsimp only at hBad
    have hDec : decide (u.1 = stmt.1 ∧ u.2 = stmt.2.1 ∧ u.1 = stmt.2.2.1 ∧ u.2 = stmt.2.2.2) = true :=
      decide_eq_true hVal
    rw [hDec] at hBad
    cases hBad

/-! ### 3.1 Non-Identity `SkewWitnessBridge` Calling `twoClaimFoldKnowledgeGhost.extract` -/

/-- Non-colliding Fiat–Shamir folding challenge condition (`≥ 4` of `5` challenges in $\mathbb{F}_5$
satisfy `GoodFoldChal stmt γ` for *every* `stmt`!). -/
@[expose] def GoodFoldChal (stmt : F5 × F5 × F5 × F5) (γ : F5) : Prop :=
  f5Add stmt.1 (f5Mul γ stmt.2.1) = f5Add stmt.2.2.1 (f5Mul γ stmt.2.2.2) →
    stmt.1 = stmt.2.2.1 ∧ stmt.2.1 = stmt.2.2.2

instance (stmt : F5 × F5 × F5 × F5) (γ : F5) : Decidable (GoodFoldChal stmt γ) := by
  unfold GoodFoldChal
  infer_instance

/-- Closed Gate-4 witness establishing `GoodFoldChal` on a non-trivial false statement `(1, 2, 0, 0)`. -/
theorem goodFoldChal_nontrivial_witness : GoodFoldChal (1, 2, 0, 0) 1 := by
  decide

/-- For *every* 2-claim statement `stmt`, at least `4` out of the `5` challenges in $\mathbb{F}_5$
satisfy `GoodFoldChal stmt γ`. -/
theorem at_least_four_good_f5_challenges (stmt : F5 × F5 × F5 × F5) :
    4 ≤ ([0, 1, 2, 3, 4] : List F5).countP (fun γ => decide (GoodFoldChal stmt γ)) := by
  by_cases hValid : stmt.1 = stmt.2.2.1 ∧ stmt.2.1 = stmt.2.2.2
  · have hAll : ∀ γ : F5, decide (GoodFoldChal stmt γ) = true :=
      fun _ => decide_eq_true (fun _ => hValid)
    simp only [List.countP_cons, List.countP_nil, hAll, ↓reduceIte]
    decide
  · have hAtMostOneBad :
        ∀ γ δ : F5, γ ≠ δ →
          decide (GoodFoldChal stmt γ) = false →
          decide (GoodFoldChal stmt δ) = false → False := by
      intro γ δ hNe hBadγ hBadδ
      have hNotγ : ¬ GoodFoldChal stmt γ := of_decide_eq_false hBadγ
      have hNotδ : ¬ GoodFoldChal stmt δ := of_decide_eq_false hBadδ
      have hColγ : f5Add stmt.1 (f5Mul γ stmt.2.1) = f5Add stmt.2.2.1 (f5Mul γ stmt.2.2.2) := by
        cases hEq : decide (f5Add stmt.1 (f5Mul γ stmt.2.1) = f5Add stmt.2.2.1 (f5Mul γ stmt.2.2.2)) with
        | true => exact of_decide_eq_true hEq
        | false =>
          exfalso
          exact hNotγ (fun h => absurd h (of_decide_eq_false hEq))
      have hColδ : f5Add stmt.1 (f5Mul δ stmt.2.1) = f5Add stmt.2.2.1 (f5Mul δ stmt.2.2.2) := by
        cases hEq : decide (f5Add stmt.1 (f5Mul δ stmt.2.1) = f5Add stmt.2.2.1 (f5Mul δ stmt.2.2.2)) with
        | true => exact of_decide_eq_true hEq
        | false =>
          exfalso
          exact hNotδ (fun h => absurd h (of_decide_eq_false hEq))
      exact hValid (f5_fold_unique_bad_challenge stmt.1 stmt.2.1 stmt.2.2.1 stmt.2.2.2 γ δ hColγ hColδ hNe)
    cases b0 : decide (GoodFoldChal stmt 0) <;>
      cases b1 : decide (GoodFoldChal stmt 1) <;>
      cases b2 : decide (GoodFoldChal stmt 2) <;>
      cases b3 : decide (GoodFoldChal stmt 3) <;>
      cases b4 : decide (GoodFoldChal stmt 4) <;>
      simp only [List.countP_cons, List.countP_nil, b0, b1, b2, b3, b4]
    all_goals
      first
      | decide
      | exact False.elim (hAtMostOneBad 0 1 (by decide) b0 b1)
      | exact False.elim (hAtMostOneBad 0 2 (by decide) b0 b2)
      | exact False.elim (hAtMostOneBad 0 3 (by decide) b0 b3)
      | exact False.elim (hAtMostOneBad 0 4 (by decide) b0 b4)
      | exact False.elim (hAtMostOneBad 1 2 (by decide) b1 b2)
      | exact False.elim (hAtMostOneBad 1 3 (by decide) b1 b3)
      | exact False.elim (hAtMostOneBad 1 4 (by decide) b1 b4)
      | exact False.elim (hAtMostOneBad 2 3 (by decide) b2 b3)
      | exact False.elim (hAtMostOneBad 2 4 (by decide) b2 b4)
      | exact False.elim (hAtMostOneBad 3 4 (by decide) b3 b4)

/-- Abstract 2-claim statement category over $\mathbb{F}_5$ (`Hom s₁ s₂ := PLift (s₁ = s₂)`). -/
abbrev TwoClaimF5StmtCat : CompCat where
  State := F5 × F5 × F5 × F5
  Hom s₁ s₂ := PLift (s₁ = s₂)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Concrete 2-claim folded machine state conditioned on a non-colliding challenge `gamma : F5`. -/
structure TwoClaimF5AccState where
  stmt         : F5 × F5 × F5 × F5
  gamma        : F5
  goodChal     : GoodFoldChal stmt gamma
  deciderOut   : Option ((F5 × F5) × Bool)
  deciderCalls : Nat

/-- Execute one 1-shot root-decider verification step via `twoClaimFoldRecv.run`. -/
@[expose] def stepTwoClaimF5Decider (s : TwoClaimF5AccState) : TwoClaimF5AccState :=
  { s with
    deciderOut   := twoClaimFoldRecv.run s.stmt [((), s.gamma)]
    deciderCalls := s.deciderCalls + 1 }

@[expose] def runTwoClaimF5Steps : Nat → TwoClaimF5AccState → TwoClaimF5AccState
  | 0, s => s
  | k + 1, s => runTwoClaimF5Steps k (stepTwoClaimF5Decider s)

theorem runTwoClaimF5Steps_add (k₁ k₂ : Nat) (s : TwoClaimF5AccState) :
    runTwoClaimF5Steps (k₁ + k₂) s = runTwoClaimF5Steps k₂ (runTwoClaimF5Steps k₁ s) := by
  induction k₁ generalizing s with
  | zero => simp only [Nat.zero_add, runTwoClaimF5Steps]
  | succ k ih =>
    simp only [Nat.succ_add, runTwoClaimF5Steps]
    exact ih (stepTwoClaimF5Decider s)

theorem runTwoClaimF5Steps_stmt_gamma :
    (k : Nat) → (s : TwoClaimF5AccState) →
    (runTwoClaimF5Steps k s).stmt = s.stmt ∧ (runTwoClaimF5Steps k s).gamma = s.gamma
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, s => runTwoClaimF5Steps_stmt_gamma k (stepTwoClaimF5Decider s)

abbrev TwoClaimF5AccCat : CompCat where
  State := TwoClaimF5AccState
  Hom s t := { k : Nat // runTwoClaimF5Steps k s = t }
  id _ := ⟨0, rfl⟩
  comp {_ _ _} f g :=
    ⟨f.1 + g.1,
     (runTwoClaimF5Steps_add f.1 g.1 _).trans ((congrArg (runTwoClaimF5Steps g.1) f.2).trans g.2)⟩
  id_comp f := Subtype.ext (Nat.zero_add f.1)
  comp_id f := Subtype.ext (Nat.add_zero f.1)
  assoc f g h := Subtype.ext (Nat.add_assoc f.1 g.1 h.1)

@[expose] def twoClaimDeciderCost {x y : TwoClaimF5AccCat.State}
    (f : TwoClaimF5AccCat.Hom x y) : Nat := f.1

abbrev twoClaimF5Bridge : Bridge TwoClaimF5StmtCat TwoClaimF5AccCat where
  B := TwoClaimF5AccCat
  abstractLeg := {
    mapState s := s.stmt
    mapHom {x _} f :=
      ⟨((congrArg TwoClaimF5AccState.stmt f.2.symm).trans
        (runTwoClaimF5Steps_stmt_gamma f.1 x).1).symm⟩
    map_id _ := rfl
    map_comp _ _ := rfl
  }
  concreteLeg := CompFunctor.id TwoClaimF5AccCat

/-- Input point for `twoClaimF5Skew`: unopened folded 2-claim run `(stmt, γ, goodChal)`. -/
structure TwoClaimF5Seed where
  stmt     : F5 × F5 × F5 × F5
  gamma    : F5
  goodChal : GoodFoldChal stmt gamma

/-- `SkewImpl` for 2-claim $\mathbb{F}_5$ deferred folding:
- `RealizationPoint`: unopened folded state (`deciderOut = none`, `deciderCalls = 0`);
- `ObservationPoint`: root-decider-evaluated state (`deciderOut = twoClaimFoldRecv.run ...`). -/
abbrev twoClaimF5Skew : SkewImpl TwoClaimF5StmtCat TwoClaimF5AccCat where
  bridge := twoClaimF5Bridge
  RealizationPoint := TwoClaimF5Seed
  ObservationPoint := TwoClaimF5Seed × Nat
  realizeAt r := ⟨r.stmt, r.gamma, r.goodChal, none, 0⟩
  observeAt o :=
    ⟨o.1.stmt, o.1.gamma, o.1.goodChal,
     twoClaimFoldRecv.run o.1.stmt [((), o.1.gamma)], o.2⟩

@[expose] def twoClaimF5_observability_one_decider :
    twoClaimF5Skew.Observability (within twoClaimDeciderCost 1) :=
  fun _ {z} f =>
    let k1 : TwoClaimF5AccCat.Hom z (stepTwoClaimF5Decider z) := ⟨1, rfl⟩
    { target     := (⟨z.stmt, z.gamma, z.goodChal⟩, z.deciderCalls + 1)
      bridgeRun  := TwoClaimF5AccCat.comp f k1
      slack      := k1
      slackOk    := ⟨Nat.le_refl 1⟩
      accountsEq := rfl }

@[expose] def twoClaimF5_splitInterpretability : twoClaimF5Skew.SplitInterpretability :=
  ({ lift := fun _ _ f => ⟨f, rfl⟩
     unique := fun l => by
       rcases l with ⟨g, hEq⟩
       dsimp only [twoClaimF5Skew, Bridge.concreteHom, twoClaimF5Bridge, CompFunctor.id] at hEq
       subst hEq
       rfl } : twoClaimF5Skew.FaithfulInterpretability).toSplit

/-- Abstract witness fiber requiring **both** pre-fold evaluations (`twoClaimF5Realizes.valid`). -/
abbrev twoClaimStmtWitFiber : WitnessFiber TwoClaimF5StmtCat where
  Wit _ := F5 × F5
  Valid stmt w := twoClaimF5Realizes.valid stmt w
  stepWit _ w := w
  stepWit_valid {_ _} f _ h := f.down ▸ h

/-- Concrete witness validity on `TwoClaimF5AccState`:
- While in-flight (`deciderOut = none`), holds ONLY the 1-equation $\gamma$-folded accumulator
  relation `w = (u₀, u₁) ∧ u₀ + γ u₁ = μ₀ + γ μ₁` (NOT individual pre-fold equalities!);
- Once `.decideRoot` has run (`deciderOut = some b`), holds ONLY `twoClaimFoldRecv.run = some b`
  and `foldedDeciderF5Realizes.valid b w`! -/
@[expose] def twoClaimAccValid (s : TwoClaimF5AccState) (wc : F5 × F5) : Prop :=
  match s.deciderOut with
  | none =>
    wc = (s.stmt.1, s.stmt.2.1) ∧
    f5Add wc.1 (f5Mul s.gamma wc.2) = f5Add s.stmt.2.2.1 (f5Mul s.gamma s.stmt.2.2.2)
  | some b =>
    twoClaimFoldRecv.run s.stmt [((), s.gamma)] = some b ∧
    foldedDeciderF5Realizes.valid b wc

private theorem twoClaimAccValid_step (s : TwoClaimF5AccState) (wc : F5 × F5)
    (h : twoClaimAccValid s wc) : twoClaimAccValid (stepTwoClaimF5Decider s) wc := by
  unfold twoClaimAccValid at h ⊢
  cases hOut : s.deciderOut with
  | none =>
    rw [hOut] at h
    rcases h with ⟨hwEq, hFold⟩
    rw [hwEq] at hFold
    have hBeq : (f5Add s.stmt.1 (f5Mul s.gamma s.stmt.2.1) ==
        f5Add s.stmt.2.2.1 (f5Mul s.gamma s.stmt.2.2.2)) = true :=
      beq_iff_eq.mpr hFold
    have hRecv : twoClaimFoldRecv.run s.stmt [((), s.gamma)] = some ((s.stmt.1, s.stmt.2.1), true) := by
      unfold twoClaimFoldRecv
      dsimp only
      rw [hBeq]
      rfl
    dsimp only [stepTwoClaimF5Decider]
    rw [hRecv]
    exact ⟨rfl, hwEq, rfl⟩
  | some b =>
    rw [hOut] at h
    rcases h with ⟨hRecv, hFoldVal⟩
    dsimp only [stepTwoClaimF5Decider]
    rw [hRecv]
    exact ⟨rfl, hFoldVal⟩

theorem twoClaimAccValid_steps :
    (k : Nat) → (s : TwoClaimF5AccState) → (wc : F5 × F5) →
    twoClaimAccValid s wc → twoClaimAccValid (runTwoClaimF5Steps k s) wc
  | 0, _, _, h => h
  | k + 1, s, wc, h =>
    twoClaimAccValid_steps k (stepTwoClaimF5Decider s) wc (twoClaimAccValid_step s wc h)

abbrev twoClaimAccWitFiber : WitnessFiber TwoClaimF5AccCat where
  Wit _ := F5 × F5
  Valid := twoClaimAccValid
  stepWit _ wc := wc
  stepWit_valid {x _} f wc h := f.2 ▸ twoClaimAccValid_steps f.1 x wc h

/-- Helper dispatching an evaluated `twoClaimFoldRecv.run` outcome directly into
`twoClaimFoldKnowledgeGhost.extract`. -/
@[expose] def extractTwoClaimFromRun (stmt : F5 × F5 × F5 × F5) (γ : F5)
    (wc : F5 × F5) :
    (out : Option ((F5 × F5) × Bool)) →
    (twoClaimFoldRecv.run stmt [((), γ)] = out) →
    Option (F5 × F5)
  | none, _ => none
  | some b, hRun => twoClaimFoldKnowledgeGhost.extract stmt [((), γ)] b hRun wc

theorem extractTwoClaimFromRun_pulls (stmt : F5 × F5 × F5 × F5) (γ : F5)
    (hGood : GoodFoldChal stmt γ) (calls : Nat) (wc : F5 × F5)
    (out : Option ((F5 × F5) × Bool))
    (hRun : twoClaimFoldRecv.run stmt [((), γ)] = out)
    (hVal : twoClaimAccValid ⟨stmt, γ, hGood, out, calls⟩ wc) :
    ∃ u, extractTwoClaimFromRun stmt γ wc out hRun = some u ∧
      twoClaimF5Realizes.valid stmt u := by
  unfold twoClaimAccValid at hVal
  cases out with
  | none =>
    dsimp only at hVal
    rcases hVal with ⟨h1, h2⟩
    rw [h1] at h2
    have hBeq : (f5Add stmt.1 (f5Mul γ stmt.2.1) ==
        f5Add stmt.2.2.1 (f5Mul γ stmt.2.2.2)) = true :=
      beq_iff_eq.mpr h2
    unfold twoClaimFoldRecv at hRun
    dsimp only at hRun
    rw [hBeq] at hRun
    cases hRun
  | some b =>
    dsimp only [extractTwoClaimFromRun] at hVal ⊢
    have hFull := twoClaimFoldKnowledgeGhost.fullTranscript stmt [((), γ)] b hRun wc rfl hVal.2
    obtain ⟨hw1, hw2, hFoldEq⟩ := hFull
    obtain ⟨hEq0, hEq1⟩ := hGood hFoldEq
    exact ⟨wc, rfl, hw1, hw2, hw1.trans hEq0, hw2.trans hEq1⟩

/-- **Non-Identity `RbrKnowledgeGhost.extract`-Backed `SkewWitnessBridge`
(`twoClaimF5SkewWitnessBridge`):**
- `realizeWit` forwards `wa` and proves algebraic completeness (`u₀ = μ₀ ∧ u₁ = μ₁ ⟹ u₀ + γ u₁ = μ₀ + γ μ₁`);
- `observeWit` **directly invokes `twoClaimFoldKnowledgeGhost.extract`** on the accepted
  `twoClaimFoldRecv.run` transcript (returning `none` whenever `twoClaimFoldRecv.run` rejects),
  never reading `evalTarget` off the public statement! -/
@[expose] def twoClaimF5SkewWitnessBridge :
    SkewWitnessBridge twoClaimF5Skew twoClaimStmtWitFiber twoClaimAccWitFiber where
  realizeWit _ wa := wa
  realizeWit_valid r wa hVal := by
    rcases hVal with ⟨hw1, hw2, hm1, hm2⟩
    have hPair : wa = (r.stmt.1, r.stmt.2.1) := Prod.ext hw1 hw2
    dsimp only [SkewImpl.rConcreteState, twoClaimF5Skew, Bridge.concreteState,
      twoClaimF5Bridge, CompFunctor.id, twoClaimAccWitFiber, twoClaimAccValid]
    refine ⟨hPair, ?_⟩
    change f5Add wa.1 (f5Mul r.gamma wa.2) = f5Add r.stmt.2.2.1 (f5Mul r.gamma r.stmt.2.2.2)
    rw [hm1, hm2]
    rfl
  observeWit o wc :=
    extractTwoClaimFromRun o.1.stmt o.1.gamma wc
      (twoClaimFoldRecv.run o.1.stmt [((), o.1.gamma)]) rfl
  observeWit_pulls o wc hVal :=
    extractTwoClaimFromRun_pulls o.1.stmt o.1.gamma o.1.goodChal o.2 wc
      (twoClaimFoldRecv.run o.1.stmt [((), o.1.gamma)]) rfl hVal

/-! ### 3.2 Pad-Coupled Blinded Accumulation Hiding (`deferredAcc_pad_coupled_hiding`) -/

/-- **Straightline Pad-Coupled Blinded Accumulation Hiding (`deferredAcc_pad_coupled_hiding`):**
Any `isPadSafe Ty.stdFixedWidth` accumulation link `e` (committing hidden witness/randomizer cells
under `.blindedTwoParty` or `.offlineDA` and squeezing Fiat–Shamir fold challenges `γ` via
`squeezeChallenge`) induces an exact whole-tape triangular bijection `e.padMap` / `e.padUnmap`
preserving every public transcript, challenge, and accumulator output predicate between any two
publicly equal environments `(φ₁, δ₁)` and `(φ₂, δ₂)` (`0` Gaussian elimination, `0` retries). -/
theorem deferredAcc_pad_coupled_hiding
    {Φ : List (Ty stdAlgSig × SecrecyLabel)} {Δ : List (BindEntry stdAlgSig)}
    {pIn pOut : Nat} {retTy : Ty stdAlgSig}
    (e : Term stdAlgSig Φ Δ pIn pOut retTy .pub)
    (he : e.isPadSafe Ty.stdFixedWidth = true)
    (φ₁ φ₂ : PhiEnv Φ) (hp : PhiPubEq φ₁ φ₂)
    (δ₁ δ₂ : DeltaEnv Δ) (hd : DeltaPubEq δ₁ δ₂)
    (st : MachineState) (hb : st.blindCommit = defaultBlindCommit)
    (Q : StepOutcome retTy.denote × StepObs → Prop) (T : PadTape) :
    e.padUnmap φ₁ φ₂ δ₁ δ₂ st (e.padMap φ₁ φ₂ δ₁ δ₂ st T) = T ∧
    e.padMap φ₁ φ₂ δ₁ δ₂ st (e.padUnmap φ₁ φ₂ δ₁ δ₂ st T) = T ∧
    (Q (eraseTapeOut (evalSem φ₂ δ₂ (retape (e.padMap φ₁ φ₂ δ₁ δ₂ st T) st) e)) ↔
     Q (eraseTapeOut (evalSem φ₁ δ₁ (retape T st) e))) := by
  have hBij := evalSem_pad_bijection Ty.stdFixedWidth_length e he φ₁ φ₂ hp δ₁ δ₂ hd st hb
  exact ⟨hBij.1 T, hBij.2.1 T,
    evalSem_pad_public_events Ty.stdFixedWidth_length e he φ₁ φ₂ hp δ₁ δ₂ hd st hb Q T⟩

/-! ## 4. Closed Concrete Witnesses (`FoldAcc` + Verifying `.decideRoot` + Stacked `RbrKnowledgeGhost.extract` `pullWit`) -/

/-- Closed witness exercising:
1. 3-step `FoldAcc`-backed deferred accumulation over `GF2_64` at distinct challenges `2, 4, 8`
   (`0` decider openings in-flight, `phaseCount = 3`, `rbrNum = 9`), followed by equation-verifying
   `.decideRoot` (`lastDeciderVerdict = some true`, all 3 claims promoted into `decided`);
2. Explicit rejection of a false witness by `.decideRoot` (`lastDeciderVerdict = some false`,
   `rejectedBatches = 1`, `decided = []`);
3. Non-identity `twoClaimF5SkewWitnessBridge.pullWit` (and 2-layer `(B₁ × B₂) ↓ Δ_M`
   `SkewWitnessBridge.stack` via `Aurora.Meta.SkewTower.observabilityCompose` and
   `stackSplitInterpretability`) flushing an unopened $\mathbb{F}_5$ 2-claim accumulator through
   `twoClaimFoldRecv.run` (`deciderCost = 1`) and extracting `some (1, 2)` via
   `twoClaimFoldKnowledgeGhost.extract`! -/
theorem skewPresBridge_end_to_end_witness :
    let C := GF2_64.ringModel
    let root0 : Hash256 := ⟨0x10, 0x20, 0x30, 0x40⟩
    let cl₁ : OuterAccClaim GF2_64 := ⟨root0, ⟨3#64⟩, ⟨5#64⟩, 2⟩
    let cl₂ : OuterAccClaim GF2_64 := ⟨root0, ⟨7#64⟩, ⟨9#64⟩, 3⟩
    let cl₃ : OuterAccClaim GF2_64 := ⟨root0, ⟨11#64⟩, ⟨13#64⟩, 4⟩
    let batch : List (GF2_64 × OuterAccClaim GF2_64) :=
      [(⟨2#64⟩, cl₁), (⟨4#64⟩, cl₂), (⟨8#64⟩, cl₃)]
    let I := deferredAccSkew C
    let r₀ := mkInitialAccRealizationPoint C []
    let ops := buildBatchFoldOps batch
    let inFlight := runAccOps C (I.rConcreteState r₀) ops
    let fInFlight : (DeferredAccCat C).Hom (I.rConcreteState r₀) inFlight := ⟨ops, rfl⟩
    let obsTrip := deferredAcc_observability_one_decider C r₀ fInFlight
    let dishonest := stepAccOp C (I.rConcreteState r₀)
      (.fold C.one cl₁ ⟨99#64⟩ ⟨5#64⟩ [] none)
    let dishonestDecided := stepAccOp C dishonest .decideRoot
    let seedF5 : TwoClaimF5Seed := ⟨(1, 2, 1, 2), 3, by decide⟩
    let fF5Id := TwoClaimF5AccCat.id (twoClaimF5Skew.rConcreteState seedF5)
    let pulledF5 := twoClaimF5SkewWitnessBridge.pullWit
      twoClaimF5_observability_one_decider twoClaimF5_splitInterpretability
      seedF5 fF5Id (1, 2)
    let idSkew := SkewImpl.fromStraight (Bridge.idBridge TwoClaimF5StmtCat)
    let idWb : SkewWitnessBridge idSkew twoClaimStmtWitFiber twoClaimStmtWitFiber :=
      SkewWitnessBridge.ofTotal (fun _ w => w) (fun _ _ h => h) (fun _ w => w) (fun _ _ h => h)
    let stackedWb := idWb.stack twoClaimF5SkewWitnessBridge
      (anySlack TwoClaimF5StmtCat) (anySlack TwoClaimF5StmtCat)
    deciderCost C fInFlight = 0 ∧
    inFlight.pending.length = 3 ∧
    inFlight.foldAcc.phaseCount = 3 ∧
    inFlight.foldAcc.rbrNum = 9 ∧
    deciderCost C obsTrip.slack = 1 ∧
    obsTrip.target.1.lastDeciderVerdict = some true ∧
    obsTrip.target.1.decided = [cl₁, cl₂, cl₃] ∧
    dishonestDecided.lastDeciderVerdict = some false ∧
    dishonestDecided.rejectedBatches = 1 ∧
    dishonestDecided.decided = [] ∧
    twoClaimDeciderCost pulledF5.recovery = 1 ∧
    pulledF5.extractedWit = some (1, 2) ∧
    (∃ wa, pulledF5.extractedWit = some wa ∧
      twoClaimStmtWitFiber.Valid (twoClaimF5Skew.oAbstractState pulledF5.target) wa) ∧
    (let rStack : (idSkew.stack twoClaimF5Skew (anySlack _) (anySlack _)).RealizationPoint :=
       ⟨seedF5, (1, 2, 1, 2), TwoClaimF5StmtCat.id (1, 2, 1, 2), PUnit.unit⟩
     let obsId : idSkew.Observability (anySlack TwoClaimF5StmtCat) :=
       fun _ {z} g => ⟨z, g, TwoClaimF5StmtCat.id z, PUnit.unit, (TwoClaimF5StmtCat.comp_id g).symm⟩
     let siId : idSkew.SplitInterpretability :=
       { lift := fun _ _ g => ⟨g, rfl⟩, agree := fun _ _ h => h }
     let resS := stackedWb.pullWit
       (observabilityCompose idSkew twoClaimF5Skew (anySlack _) (anySlack _) obsId
         twoClaimF5_observability_one_decider)
       (stackSplitInterpretability idSkew twoClaimF5Skew (anySlack _) (anySlack _) siId
         twoClaimF5_splitInterpretability)
       rStack fF5Id (1, 2)
     resS.extractedWit = some (1, 2)) ∧
    twoClaimFoldRecv.run (1, 2, 1, 2) [((), 3)] = some ((1, 2), true) ∧
    twoClaimFoldRecv.run (1, 2, 0, 0) [((), 2)] = some ((1, 2), true) ∧
    twoClaimFoldRecv.run (1, 2, 0, 0) [((), 1)] = none := by
  intro C root0 cl₁ cl₂ cl₃ batch I r₀ ops inFlight fInFlight obsTrip dishonest dishonestDecided
    seedF5 fF5Id pulledF5 idSkew idWb stackedWb
  have hValF5 : twoClaimAccWitFiber.Valid (twoClaimF5Skew.rConcreteState seedF5) (1, 2) :=
    ⟨rfl, rfl⟩
  have hPulledSound := twoClaimF5SkewWitnessBridge.pullWit_sound
    twoClaimF5_observability_one_decider twoClaimF5_splitInterpretability
    seedF5 fF5Id (1, 2) hValF5
  have hPulledEq : pulledF5.extractedWit = some (1, 2) := by
    obtain ⟨wa, hExt, hVal⟩ := hPulledSound
    have hWaEq : wa = (1, 2) := Prod.ext hVal.1 hVal.2.1
    rw [hExt, hWaEq]
  have hStackEq :
      (let rStack : (idSkew.stack twoClaimF5Skew (anySlack _) (anySlack _)).RealizationPoint :=
         ⟨seedF5, (1, 2, 1, 2), TwoClaimF5StmtCat.id (1, 2, 1, 2), PUnit.unit⟩
       let obsId : idSkew.Observability (anySlack TwoClaimF5StmtCat) :=
         fun _ {z} g => ⟨z, g, TwoClaimF5StmtCat.id z, PUnit.unit, (TwoClaimF5StmtCat.comp_id g).symm⟩
       let siId : idSkew.SplitInterpretability :=
         { lift := fun _ _ g => ⟨g, rfl⟩, agree := fun _ _ h => h }
       let resS := stackedWb.pullWit
         (observabilityCompose idSkew twoClaimF5Skew (anySlack _) (anySlack _) obsId
           twoClaimF5_observability_one_decider)
         (stackSplitInterpretability idSkew twoClaimF5Skew (anySlack _) (anySlack _) siId
           twoClaimF5_splitInterpretability)
         rStack fF5Id (1, 2)
       resS.extractedWit = some (1, 2)) := by
    intro rStack obsId siId resS
    obtain ⟨wa, hExt, hVal⟩ := SkewWitnessBridge.stack_pullWit_sound
      idWb twoClaimF5SkewWitnessBridge (anySlack _) (anySlack _)
      obsId twoClaimF5_observability_one_decider
      siId twoClaimF5_splitInterpretability
      rStack fF5Id (1, 2) hValF5
    have hWaEq : wa = (1, 2) := Prod.ext hVal.1 hVal.2.1
    exact hExt.trans (congrArg some hWaEq)
  have hBatch := batchFoldOps_zero_deciderCost C batch (I.rConcreteState r₀) rfl rfl rfl
  have hPassIn : deciderChecksPass C inFlight = true := by
    unfold deciderChecksPass
    have hH : inFlight.foldAcc.hilbertSquareClaim = none := hBatch.2.2.2.2.2.1
    rw [hH, decide_eq_true ⟨hBatch.2.2.2.2.2.2.2.1, hBatch.2.2.2.2.2.2.2.2⟩]
    rfl
  have hObsVerd : obsTrip.target.1.lastDeciderVerdict = some true := by
    change (stepAccOp C inFlight .decideRoot).lastDeciderVerdict = some true
    dsimp only [stepAccOp]
    rw [hPassIn]
    rfl
  have hObsDec : obsTrip.target.1.decided = [cl₁, cl₂, cl₃] := by
    change (stepAccOp C inFlight .decideRoot).decided = [cl₁, cl₂, cl₃]
    dsimp only [stepAccOp]
    rw [hPassIn]
    simp only [↓reduceIte]
    rfl
  have hFailDis : deciderChecksPass C dishonest = false := by
    unfold deciderChecksPass
    have hNotEq : ¬ (dishonest.foldedWitEval = dishonest.foldedEvalTarget ∧
        dishonest.foldedWitStruct = dishonest.foldedStructTarget) := by
      intro hBoth
      have h1 : C.add C.zero (C.mul C.one ⟨99#64⟩) = C.add C.zero (C.mul C.one ⟨3#64⟩) := hBoth.1
      rw [C.zero_add, C.zero_add, C.one_mul, C.one_mul] at h1
      exact absurd (congrArg GF2_64.val h1) (by decide)
    rw [decide_eq_false hNotEq]
    rfl
  have hRej := decideRoot_rejects_invalid_folded_claim C dishonest hFailDis
  exact ⟨rfl, rfl, rfl, rfl, rfl, hObsVerd, hObsDec,
    hRej.1, hRej.2.1, hRej.2.2.1, rfl,
    hPulledEq, hPulledSound, hStackEq, rfl, rfl, rfl⟩

/-- Closed non-schematic witness establishing `twoClaimAccValid` both pre-flush (`deciderOut = none`)
and post-decider (`deciderOut = some ((1, 2), true)`) on `stmt = (1, 2, 1, 2)` and `γ = 3`. -/
theorem twoClaimAccValid_flushed_witness :
    twoClaimAccValid (twoClaimF5Skew.rConcreteState ⟨(1, 2, 1, 2), 3, by decide⟩) (1, 2) ∧
    twoClaimAccValid
      (stepTwoClaimF5Decider (twoClaimF5Skew.rConcreteState ⟨(1, 2, 1, 2), 3, by decide⟩)) (1, 2) :=
  ⟨⟨rfl, rfl⟩,
   twoClaimAccValid_step (twoClaimF5Skew.rConcreteState ⟨(1, 2, 1, 2), 3, by decide⟩) (1, 2) ⟨rfl, rfl⟩⟩

end Aurora.Proof.SkewPresBridge

end
