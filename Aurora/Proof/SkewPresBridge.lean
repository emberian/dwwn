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
public import Aurora.Proof.MosaicHolography

/-!
# `Aurora.Proof.SkewPresBridge` — Witness-Carrying Skew Towers, `FoldAcc`-Backed Verifying Deferred Accumulation, & Straightline `RbrKnowledgeGhost.extract` `pullWit`

Connects `Aurora.Meta.SkewTower.Compose` (`CompCat`, `SkewImpl`, `Observability`, `Realizability`,
`observabilityCompose`, `realizabilityCompose`, `stackSplitInterpretability`) directly to
`Aurora.Proof.PresSquares` (`PresObj`, `Realizes`, `Pulls`, `RbrKnowledgeGhost.extract`),
`Aurora.Proof.FoldCore.RamAndAccumulator` (`FoldAcc`, `foldAccStep`), and
`Aurora.Core.PadCoupling` (`evalSem_pad_bijection`, `evalSem_pad_uniform`, applied to the one-link
term `accLinkTerm` in `deferredAcc_pad_coupled_hiding`):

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
   - Proves `twoClaimFold_rbr_sound` (`badCard 0 = 1`, knowledge error `1/5` over $\mathbb{F}_5$; the
     receiver has one round and `Unit` messages, so this is the one-round case of the adaptive bound)
     and `at_least_four_good_f5_challenges`. The finite count and the guarantee on
     accepted runs outside the excluded set are combined in `extractTwoClaimFromRun_pulls_except_one`;
   - Wires `twoClaimFoldKnowledgeGhost.extract` directly into `twoClaimF5SkewWitnessBridge.observeWit`,
     lifting 1-equation folded decider acceptance (`foldedDeciderF5Realizes`) across the 1-shot
     root-decider flush at a good challenge to valid 2-equation pre-fold abstract witnesses (`twoClaimF5Realizes`).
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
- `pending`: unopened `(γ_i, claim_i)` pairs folded since the last root decider (stored reverse-chronologically
  via $O(1)$ `::` cons on each fold and reversed once in $O(K)$ at `.decideRoot`!);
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
  **`0` decider openings** ($O(1)$ cons onto `pending`);
- `decideRoot`: runs the **one-shot verifying root Decider** (`deciderChecksPass C s`), promoting
  `pending.reverse.map Prod.snd` to `decided` strictly when the folded algebraic equations and
  Hilbert-90 claim hold! -/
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
        pending            := (γ, cl) :: s.pending
        foldedWitEval      := C.add s.foldedWitEval (C.mul γ u)
        foldedEvalTarget   := C.add s.foldedEvalTarget (C.mul γ cl.evalTarget)
        foldedWitStruct    := C.add s.foldedWitStruct (C.mul γ v)
        foldedStructTarget := C.add s.foldedStructTarget (C.mul γ cl.gbfStructTarget) }
  | .decideRoot =>
    let cleanFoldAcc : FoldAcc R := { s.foldAcc with hilbertSquareClaim := none }
    if deciderChecksPass C s then
      { foldAcc            := cleanFoldAcc
        decided            := s.decided ++ s.pending.reverse.map Prod.snd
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
on rejected decider batches; `s.pending.reverse.map Prod.snd` strictly when `deciderChecksPass C s = true`). -/
@[expose] def promotedByStep {R : Type} [DecidableEq R] (C : CommRingModel R)
    (s : DeferredAccState R) : AccOp R → List (OuterAccClaim R)
  | .fold _ _ _ _ _ _ => []
  | .decideRoot => if deciderChecksPass C s then s.pending.reverse.map Prod.snd else []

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

private theorem add_same_iff {R : Type} (C : CommRingModel R) (x y z : R) :
    C.add x z = C.add y z ↔ x = y := by
  constructor
  · intro eq
    have cancel := congrArg (fun a => C.add a (C.neg z)) eq
    simpa only [C.add_assoc, C.add_right_neg, C.add_zero] using cancel
  · intro eq
    rw [eq]

/-- A sorted RAM boundary suffices for batch progress, even from inconsistent
folded sums. The builder copies each target as its witness, so each equality
holds after the batch exactly when it held before. -/
theorem batchFoldOps_progress {R : Type} [DecidableEq R] (C : CommRingModel R)
    (batch : List (R × OuterAccClaim R)) (s : DeferredAccState R)
    (hSort : StrictlySortedRamSlots s.foldAcc.ramBoundary = true) :
    let sEnd := runAccOps C s (buildBatchFoldOps batch)
    countDeciderOps (buildBatchFoldOps batch) = 0 ∧
    sEnd.decided = s.decided ∧
    sEnd.pending = batch.reverse ++ s.pending ∧
    sEnd.foldAcc.phaseCount = s.foldAcc.phaseCount + batch.length ∧
    sEnd.foldAcc.rbrNum = s.foldAcc.rbrNum + sumBatchRbr batch ∧
    sEnd.foldAcc.hilbertSquareClaim = s.foldAcc.hilbertSquareClaim ∧
    StrictlySortedRamSlots sEnd.foldAcc.ramBoundary = true ∧
    (sEnd.foldedWitEval = sEnd.foldedEvalTarget ↔ s.foldedWitEval = s.foldedEvalTarget) ∧
    (sEnd.foldedWitStruct = sEnd.foldedStructTarget ↔ s.foldedWitStruct = s.foldedStructTarget) := by
  induction batch generalizing s with
  | nil =>
    exact ⟨rfl, rfl, rfl,
      (Nat.add_zero _).symm, (Nat.add_zero _).symm, rfl, hSort, Iff.rfl, Iff.rfl⟩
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
          pending := (γ, cl) :: s.pending
          foldedWitEval := C.add s.foldedWitEval (C.mul γ cl.evalTarget)
          foldedEvalTarget := C.add s.foldedEvalTarget (C.mul γ cl.evalTarget)
          foldedWitStruct := C.add s.foldedWitStruct (C.mul γ cl.gbfStructTarget)
          foldedStructTarget := C.add s.foldedStructTarget (C.mul γ cl.gbfStructTarget) } := by
      dsimp only [s₁, stepAccOp]
      rw [hFoldStep]
    have hSort₁ : StrictlySortedRamSlots s₁.foldAcc.ramBoundary = true := by
      rw [hs₁]; exact hSort
    have hRec := ih s₁ hSort₁
    simp only [s₁, buildBatchFoldOps, List.map_cons, runAccOps, countDeciderOps, sumBatchRbr, List.length_cons] at hRec hs₁ ⊢
    rcases hRec with ⟨hC, hDec, hPend, hPh, hRbr, hHilb, hSRam, hEvEnd, hStEnd⟩
    refine ⟨hC, ?_, ?_, ?_, ?_, ?_, hSRam, ?_, ?_⟩
    · rw [hDec, hs₁]
    · rw [hPend, hs₁]; simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    · rw [hPh, hs₁]; dsimp only; omega
    · rw [hRbr, hs₁]; dsimp only; omega
    · rw [hHilb, hs₁]
    · rw [hEvEnd, hs₁]
      exact add_same_iff C _ _ _
    · rw [hStEnd, hs₁]
      exact add_same_iff C _ _ _

/-- Starting with both folded equalities, the batch preserves them and
advances the phase and charge counters without calling the decider. -/
theorem batchFoldOps_zero_deciderCost {R : Type} [DecidableEq R] (C : CommRingModel R)
    (batch : List (R × OuterAccClaim R)) (s : DeferredAccState R)
    (hSort : StrictlySortedRamSlots s.foldAcc.ramBoundary = true)
    (hEvalEq : s.foldedWitEval = s.foldedEvalTarget)
    (hStructEq : s.foldedWitStruct = s.foldedStructTarget) :
    let sEnd := runAccOps C s (buildBatchFoldOps batch)
    countDeciderOps (buildBatchFoldOps batch) = 0 ∧
    sEnd.decided = s.decided ∧
    sEnd.pending = batch.reverse ++ s.pending ∧
    sEnd.foldAcc.phaseCount = s.foldAcc.phaseCount + batch.length ∧
    sEnd.foldAcc.rbrNum = s.foldAcc.rbrNum + sumBatchRbr batch ∧
    sEnd.foldAcc.hilbertSquareClaim = s.foldAcc.hilbertSquareClaim ∧
    StrictlySortedRamSlots sEnd.foldAcc.ramBoundary = true ∧
    sEnd.foldedWitEval = sEnd.foldedEvalTarget ∧
    sEnd.foldedWitStruct = sEnd.foldedStructTarget := by
  obtain ⟨cost, settled, pending, phases, charge, square, sorted, ev, st⟩ :=
    batchFoldOps_progress C batch s hSort
  exact ⟨cost, settled, pending, phases, charge, square, sorted, ev.mpr hEvalEq, st.mpr hStructEq⟩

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
      rw [hMidProps.2.1, hMidProps.2.2.1, hFlushed.1, List.append_nil, List.reverse_reverse]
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
For every statement, the probability over uniform $\gamma \in \mathbb{F}_5$ that the 1-shot root
Decider accepts while `twoClaimFoldKnowledgeGhost.extract` fails to return valid witnesses for
**both** accumulated outer claims is bounded by `1 / 5` (`sumBadCard = 1`). The receiver has a
single round and its messages have type `Unit`, so `send` is called once on the empty prefix and
has nothing to choose: this is the one-round specialization of the adaptive bound, and its content
is the quantification over all statements. -/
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

/-- Extraction at a good challenge. Given `GoodFoldChal stmt γ` (the hypothesis `hGood`, which is
also a field of the accumulator state), a valid accumulator witness is pulled back to a valid pair
for the two-claim statement. Without `hGood` this fails at the one colliding challenge; see
`twoClaimFoldBadEvent_not_goodFoldChal` for how the sampled bound accounts for it. -/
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

/-- The pointwise condition and the sampled bound, connected. `extractTwoClaimFromRun_pulls` extracts
only at a challenge satisfying `GoodFoldChal`; acceptance alone is not enough. The bad event whose
probability `twoClaimFold_rbr_sound` bounds by `1/5` (the decider accepts and extraction fails) can
only happen at a challenge that is not good, and `at_least_four_good_f5_challenges` says at most
one of the five challenges is not good, for every statement. -/
theorem twoClaimFoldBadEvent_not_goodFoldChal (stmt : F5 × F5 × F5 × F5) (γ : F5)
    (hBad : twoClaimFoldBadEvent stmt [((), γ)] = true) : ¬ GoodFoldChal stmt γ := by
  intro hGood
  unfold twoClaimFoldBadEvent at hBad
  split at hBad
  · cases hBad
  · rename_i b hRun
    have hbTrue : b.2 = true := by
      unfold twoClaimFoldRecv at hRun
      dsimp only at hRun
      split at hRun
      · injection hRun with hEq; rw [← hEq]
      · cases hRun
    obtain ⟨u, hExt, hVal⟩ := extractTwoClaimFromRun_pulls stmt γ hGood 0 b.1 (some b) hRun
      ⟨hRun, rfl, hbTrue⟩
    change twoClaimFoldKnowledgeGhost.extract stmt [((), γ)] b hRun b.1 = some u at hExt
    rw [hExt] at hBad
    dsimp only at hBad
    have hDec : decide (u.1 = stmt.1 ∧ u.2 = stmt.2.1 ∧ u.1 = stmt.2.2.1 ∧ u.2 = stmt.2.2.2) = true :=
      decide_eq_true hVal
    rw [hDec] at hBad
    cases hBad

/-- At most one of the five challenges has to be excluded for a given
statement. Every accepted run outside that set yields a valid pair. This
also bounds the number of actual acceptances with failed extraction. -/
theorem extractTwoClaimFromRun_pulls_except_one (stmt : F5 × F5 × F5 × F5) :
    let coins : List F5 := [0, 1, 2, 3, 4]
    let excluded := fun γ => !decide (GoodFoldChal stmt γ)
    coins.countP excluded ≤ 1 ∧
    coins.countP (fun γ => twoClaimFoldBadEvent stmt [((), γ)]) ≤ 1 ∧
    ∀ γ : F5, excluded γ = false → ∀ w : F5 × F5,
      ∀ hRun : twoClaimFoldRecv.run stmt [((), γ)] = some (w, true),
        ∃ u, extractTwoClaimFromRun stmt γ w (some (w, true)) hRun = some u ∧
          twoClaimF5Realizes.valid stmt u := by
  intro coins excluded
  have partition (xs : List F5) :
      xs.countP excluded + xs.countP (fun γ => decide (GoodFoldChal stmt γ)) = xs.length := by
    induction xs with
    | nil => rfl
    | cons γ xs ih =>
      rw [List.countP_cons, List.countP_cons, List.length_cons]
      cases h : decide (GoodFoldChal stmt γ) <;>
        simp only [excluded, h, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at ih ⊢ <;>
        omega
  have bound : coins.countP excluded ≤ 1 := by
    have enough : 4 ≤ coins.countP (fun γ => decide (GoodFoldChal stmt γ)) :=
      at_least_four_good_f5_challenges stmt
    have size : coins.length = 5 := rfl
    have both := partition coins
    omega
  refine ⟨bound, Nat.le_trans (List.countP_mono_left ?_) bound, ?_⟩
  · intro γ _ bad
    have ng := decide_eq_false (twoClaimFoldBadEvent_not_goodFoldChal stmt γ bad)
    simp only [excluded, ng, Bool.not_false]
  · intro γ ok w hRun
    have good : GoodFoldChal stmt γ := by
      by_cases h : GoodFoldChal stmt γ
      · exact h
      · simp only [excluded, decide_eq_false h, Bool.not_false, Bool.true_eq_false] at ok
    exact extractTwoClaimFromRun_pulls stmt γ good 1 w (some (w, true)) hRun ⟨hRun, rfl, rfl⟩

/-- The finite bound is attained. A different statement has an accepting
run at challenge 3 from which the theorem recovers both nonzero entries. -/
theorem extractTwoClaimFromRun_count_witness :
    ([0, 1, 2, 3, 4] : List F5).countP
      (fun γ => twoClaimFoldBadEvent (1, 2, 0, 0) [((), γ)]) = 1 ∧
    ∃ u, extractTwoClaimFromRun (1, 2, 1, 2) 3 (1, 2) (some ((1, 2), true)) rfl = some u ∧
      twoClaimF5Realizes.valid (1, 2, 1, 2) u :=
  ⟨by decide, (extractTwoClaimFromRun_pulls_except_one (1, 2, 1, 2)).2.2 3
    (by decide) (1, 2) rfl⟩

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

/-- A true two-claim statement survives the whole deferred path, for every seed and every run.
If the seed's two evaluations equal their targets, then at every concrete state reachable from the
seed they are a valid accumulator witness, and flushing with the root decider extracts exactly
them as a valid witness of the abstract statement. -/
theorem twoClaimF5_true_statement_roundtrip (r : TwoClaimF5Seed)
    (h₀ : r.stmt.1 = r.stmt.2.2.1) (h₁ : r.stmt.2.1 = r.stmt.2.2.2)
    {c : TwoClaimF5AccCat.State}
    (f : TwoClaimF5AccCat.Hom (twoClaimF5Skew.rConcreteState r) c) :
    let w : F5 × F5 := (r.stmt.1, r.stmt.2.1)
    let res := twoClaimF5SkewWitnessBridge.pullWit
      twoClaimF5_observability_one_decider twoClaimF5_splitInterpretability r f w
    twoClaimAccWitFiber.Valid c w ∧
    res.extractedWit = some w ∧
    twoClaimStmtWitFiber.Valid (twoClaimF5Skew.oAbstractState res.target) w := by
  intro w res
  have hA : twoClaimStmtWitFiber.Valid (twoClaimF5Skew.rAbstractState r) w := ⟨rfl, rfl, h₀, h₁⟩
  have hC₀ : twoClaimAccWitFiber.Valid (twoClaimF5Skew.rConcreteState r) w :=
    twoClaimF5SkewWitnessBridge.realizeWit_valid r w hA
  have hC : twoClaimAccWitFiber.Valid c w := twoClaimAccWitFiber.stepWit_valid f w hC₀
  obtain ⟨wa, hExt, hVal⟩ := twoClaimF5SkewWitnessBridge.pullWit_sound
    twoClaimF5_observability_one_decider twoClaimF5_splitInterpretability r f w hC
  have hcs : c.stmt = r.stmt :=
    (congrArg TwoClaimF5AccState.stmt f.2.symm).trans (runTwoClaimF5Steps_stmt_gamma f.1 _).1
  have hw1 : wa.1 = c.stmt.1 := hVal.1
  have hw2 : wa.2 = c.stmt.2.1 := hVal.2.1
  have hWa : wa = w := Prod.ext (hw1.trans (congrArg (·.1) hcs)) (hw2.trans (congrArg (·.2.1) hcs))
  rw [hWa] at hExt hVal
  exact ⟨hC, hExt, hVal⟩

/-! ### 3.2 One accumulation link as a pad-safe term (`accLinkTerm`) -/

/-- The accumulator state with the two folded witness sums blanked. The remaining fields (the
`FoldAcc`, `decided`, `pending`, the two folded targets, the verdict and the rejection count) are
what a party without the witnesses can compute from the claims and the challenges. -/
@[expose] def DeferredAccState.eraseWit {R : Type} (C : CommRingModel R)
    (s : DeferredAccState R) : DeferredAccState R :=
  { s with foldedWitEval := C.zero, foldedWitStruct := C.zero }

/-- A fold changes the witness-erased state in a way that does not depend on the witnesses. -/
theorem stepAccOp_fold_eraseWit {R : Type} [DecidableEq R] (C : CommRingModel R)
    (s s' : DeferredAccState R) (hs : s.eraseWit C = s'.eraseWit C)
    (γ : R) (cl : OuterAccClaim R) (u v u' v' : R)
    (rd : List RamSlotVal) (hq : Option (R × R)) :
    (stepAccOp C s (.fold γ cl u v rd hq)).eraseWit C =
      (stepAccOp C s' (.fold γ cl u' v' rd hq)).eraseWit C := by
  cases s; cases s'
  simp only [DeferredAccState.eraseWit, DeferredAccState.mk.injEq] at hs
  obtain ⟨hFold, hDec, hPend, -, hET, -, hST, hVer, hRej⟩ := hs
  subst hFold hDec hPend hET hST hVer hRej
  dsimp only [stepAccOp]
  split <;> rfl

/-- The same for any run of folds at given challenges: two runs over the same claims and
challenges, with arbitrary and different witnesses, leave the same witness-erased state. A
`.decideRoot` is excluded on purpose: its verdict is one bit about the witnesses. -/
theorem runAccOps_links_eraseWit {R : Type} [DecidableEq R] (C : CommRingModel R) :
    (links : List (R × OuterAccClaim R × (R × R) × (R × R))) →
    (s s' : DeferredAccState R) → s.eraseWit C = s'.eraseWit C →
    (runAccOps C s (links.map fun l => AccOp.fold l.1 l.2.1 l.2.2.1.1 l.2.2.1.2 [] none)).eraseWit C =
      (runAccOps C s' (links.map fun l => AccOp.fold l.1 l.2.1 l.2.2.2.1 l.2.2.2.2 [] none)).eraseWit C
  | [], _, _, h => h
  | l :: rest, s, s', h =>
    runAccOps_links_eraseWit C rest _ _
      (stepAccOp_fold_eraseWit C s s' h l.1 l.2.1 l.2.2.1.1 l.2.2.1.2 l.2.2.2.1 l.2.2.2.2 [] none)

/-- Inputs of one link over `GF2_64`: the two witnesses (hidden), then the claim's two targets and
the accumulator's two folded targets (public). -/
abbrev AccLinkCtx : List (Ty stdAlgSig × SecrecyLabel) :=
  [(.alg .gf2_64, .hid), (.alg .gf2_64, .hid),
   (.alg .gf2_64, .pub), (.alg .gf2_64, .pub), (.alg .gf2_64, .pub), (.alg .gf2_64, .pub)]

/-- Result of one link: the challenge and the two updated folded targets. -/
abbrev AccLinkOut : Type :=
  Ty.denote (Sig := stdAlgSig) (.prod (.alg .gf2_64) (.prod (.alg .gf2_64) (.alg .gf2_64)))

/-- One accumulation link as a term. It commits the evaluation witness and the structure witness
under fresh pads (`.blindedTwoParty`, one nonce each), squeezes the fold challenge `γ` from the
transcript that now contains both commitments, and returns `(γ, tE + γ·μ, tS + γ·σ)`. The public
claim is not absorbed here: the term models the prover's side of a link whose claim the verifier
already holds. -/
@[expose] def accLinkTerm :
    Term stdAlgSig AccLinkCtx [] 0 1
      (.prod (.alg .gf2_64) (.prod (.alg .gf2_64) (.alg .gf2_64))) .pub :=
  .shiftCommit .blindedTwoParty 0xACC1 .omega ⟨by decide, by decide⟩ .nil
    (.phiVar (sec := .hid) (.here rfl) .nil)
    (.shiftCommit .blindedTwoParty 0xACC2 .omega ⟨by decide, by decide⟩
      (.cons (g₁ := .zero) (g₂ := .omega) (by decide) (by decide) .nil)
      (.phiVar (sec := .hid) (.there (.here rfl)) (.cons rfl .nil))
      (.squeezeChallenge .gf2_64 (by decide) ⟨.gf2_64, rfl⟩
        (.ret (Nat.le_refl 1)
          (.pair
            (.cons (g₁ := .zero) (g₂ := .omega) (by decide) (by decide)
              (.cons (g₁ := .zero) (g₂ := .omega) (by decide) (by decide) .nil))
            (.phiVar (sec := .pub) (.here rfl) (.cons rfl (.cons rfl .nil)))
            (.pair
              (.cons (g₁ := .zero) (g₂ := .omega) (by decide) (by decide)
                (.cons (g₁ := .zero) (g₂ := .omega) (by decide) (by decide) .nil))
              (.algBin .add
                (.cons (g₁ := .zero) (g₂ := .zero) (by decide) (by decide)
                  (.cons (g₁ := .zero) (g₂ := .zero) (by decide) (by decide) .nil))
                (.phiVar (sec := .pub) (.there (.there (.there (.there (.there (.here rfl))))))
                  (.cons rfl (.cons rfl .nil)))
                (.algBin .mul
                  (.cons (g₁ := .zero) (g₂ := .zero) (by decide) (by decide)
                    (.cons (g₁ := .zero) (g₂ := .zero) (by decide) (by decide) .nil))
                  (.phiVar (sec := .pub) (.here rfl) (.cons rfl (.cons rfl .nil)))
                  (.phiVar (sec := .pub) (.there (.there (.there (.here rfl))))
                    (.cons rfl (.cons rfl .nil)))))
              (.algBin .add
                (.cons (g₁ := .zero) (g₂ := .omega) (by decide) (by decide)
                  (.cons (g₁ := .zero) (g₂ := .omega) (by decide) (by decide) .nil))
                (.phiVar (sec := .pub)
                  (.there (.there (.there (.there (.there (.there (.here rfl)))))))
                  (.cons rfl (.cons rfl .nil)))
                (.algBin .mul
                  (.cons (g₁ := .zero) (g₂ := .omega) (by decide) (by decide)
                    (.cons (g₁ := .zero) (g₂ := .omega) (by decide) (by decide) .nil))
                  (.phiVar (sec := .pub) (.here rfl) (.cons rfl (.cons rfl .nil)))
                  (.phiVar (sec := .pub) (.there (.there (.there (.there (.here rfl)))))
                    (.cons rfl (.cons rfl .nil))))))))))

@[expose] def accLinkEnv (u v μ σ tE tS : GF2_64) : PhiEnv AccLinkCtx :=
  .cons u (.cons v (.cons μ (.cons σ (.cons tE (.cons tS .nil)))))

theorem accLinkEnv_pubEq (u v u' v' μ σ tE tS : GF2_64) :
    PhiPubEq (accLinkEnv u v μ σ tE tS) (accLinkEnv u' v' μ σ tE tS) :=
  ⟨rfl, rfl, rfl, rfl, trivial⟩

theorem accLinkTerm_padSafe : accLinkTerm.isPadSafe (Ty.stdFixedWidthLe 1) = true := by decide

theorem accLinkTerm_padNonceBound : accLinkTerm.padNonceBound = 2 := by decide

/-- The link never traps, and its second and third outputs are the folded targets at the
challenge it returns. -/
theorem accLinkTerm_output (u v μ σ tE tS : GF2_64) (st : MachineState) :
    ∃ (γ : GF2_64) (st' : MachineState) (obs : StepObs),
      evalSem (accLinkEnv u v μ σ tE tS) .nil st accLinkTerm =
        (.ok (γ, GF2_64.ringModel.add tE (GF2_64.ringModel.mul γ μ),
                 GF2_64.ringModel.add tS (GF2_64.ringModel.mul γ σ)) st', obs) :=
  ⟨_, _, _, rfl⟩

/-- Advance the accumulator by one link: fold the claim at the challenge the term returned. -/
@[expose] def stepAccLink (s : DeferredAccState GF2_64) (cl : OuterAccClaim GF2_64)
    (u v : GF2_64) (r : StepOutcome AccLinkOut × StepObs) : DeferredAccState GF2_64 :=
  match r.1 with
  | .ok out _ => stepAccOp GF2_64.ringModel s (.fold out.1 cl u v [] none)
  | .trapped _ _ => s

theorem stepAccLink_eraseWit (s : DeferredAccState GF2_64) (cl : OuterAccClaim GF2_64)
    (u v u' v' : GF2_64) (r : StepOutcome AccLinkOut × StepObs) :
    (stepAccLink s cl u v r).eraseWit GF2_64.ringModel =
      (stepAccLink s cl u' v' r).eraseWit GF2_64.ringModel := by
  unfold stepAccLink
  cases r.1 with
  | ok out _ => exact stepAccOp_fold_eraseWit GF2_64.ringModel s s rfl out.1 cl u v u' v' [] none
  | trapped _ _ => rfl

private theorem foldAccStep_plain_some {R : Type} [DecidableEq R] (C : CommRingModel R)
    (acc : FoldAcc R) (cl : OuterAccClaim R) (γ : R)
    (hSort : StrictlySortedRamSlots acc.ramBoundary = true) :
    ∃ next, foldAccStep C .localProver acc (cl.toFoldPayload C γ [] none) = some next := by
  cases hStep : foldAccStep C .localProver acc (cl.toFoldPayload C γ [] none) with
  | some next => exact ⟨next, rfl⟩
  | none =>
    have hMerge : mergeSparseRamSlots acc.ramBoundary [] = some acc.ramBoundary := by
      cases acc.ramBoundary <;> rfl
    have hBoth : (StrictlySortedRamSlots acc.ramBoundary && StrictlySortedRamSlots []) = true := by
      rw [hSort]; rfl
    unfold foldAccStep OuterAccClaim.toFoldPayload at hStep
    rw [ite_eq_left hBoth, hMerge] at hStep
    cases hStep

/-- The link term implements one `.fold` of the accumulator. Run on the claim's targets and the
accumulator's folded targets, from a state with a sorted RAM boundary, it returns a challenge `γ`
and two field elements; the accumulator advanced by `stepAccLink` is `stepAccOp … (.fold γ cl u v)`,
its newest pending entry is `(γ, cl)`, and its two folded targets are the term's two outputs. -/
theorem stepAccLink_implements_fold (s : DeferredAccState GF2_64) (cl : OuterAccClaim GF2_64)
    (u v : GF2_64) (st : MachineState)
    (hSort : StrictlySortedRamSlots s.foldAcc.ramBoundary = true) :
    let r := evalSem
      (accLinkEnv u v cl.evalTarget cl.gbfStructTarget s.foldedEvalTarget s.foldedStructTarget)
      .nil st accLinkTerm
    ∃ (γ tE' tS' : GF2_64) (st' : MachineState),
      r.1 = .ok (γ, tE', tS') st' ∧
      stepAccLink s cl u v r = stepAccOp GF2_64.ringModel s (.fold γ cl u v [] none) ∧
      (stepAccLink s cl u v r).pending = (γ, cl) :: s.pending ∧
      (stepAccLink s cl u v r).foldedEvalTarget = tE' ∧
      (stepAccLink s cl u v r).foldedStructTarget = tS' := by
  intro r
  obtain ⟨γ, st', obs, hRun⟩ := accLinkTerm_output u v cl.evalTarget cl.gbfStructTarget
    s.foldedEvalTarget s.foldedStructTarget st
  obtain ⟨next, hNext⟩ := foldAccStep_plain_some GF2_64.ringModel s.foldAcc cl γ hSort
  have hr : r.1 = .ok (γ, GF2_64.ringModel.add s.foldedEvalTarget (GF2_64.ringModel.mul γ cl.evalTarget),
      GF2_64.ringModel.add s.foldedStructTarget (GF2_64.ringModel.mul γ cl.gbfStructTarget)) st' :=
    congrArg Prod.fst hRun
  have hStep : stepAccLink s cl u v r =
      stepAccOp GF2_64.ringModel s (.fold γ cl u v [] none) := by
    unfold stepAccLink
    rw [hr]
  refine ⟨γ, _, _, st', hr, hStep, ?_, ?_, ?_⟩ <;>
    · rw [hStep]
      dsimp only [stepAccOp]
      rw [hNext]

/-- Hiding of the witnesses in one accumulation link. Fix the claim, the accumulator state and the
machine state (default blinder), and take any two witness pairs `(u, v)` and `(u', v')`. The view is
the link's outcome with the pad tape erased (return value, every observation, the whole final
machine state including the transcript with both commitments) together with the witness-erased
accumulator after the fold.
1. The tape map `accLinkTerm.padMap` turns the first run's view into the second's, exactly.
2. Over all pad tapes that differ from a base tape only in the first word of the two streams the
   link consumes (and of any further streams up to `N`), every Boolean test of the view accepts
   equally many tapes in the two runs. So over uniform pads the view has the same distribution for
   both witness pairs.
3. With a sorted RAM boundary, both views contain the actual `stepAccOp` fold
   at the returned challenge. Its pending list grows by that challenge and claim.
This is one link. Chaining links through a root decider is not covered: the verdict of
`.decideRoot` depends on the witnesses, and `runAccOps_links_eraseWit` is the statement for a run
of folds at given challenges. -/
theorem deferredAcc_pad_coupled_hiding
    (s : DeferredAccState GF2_64) (cl : OuterAccClaim GF2_64)
    (u v u' v' : GF2_64) (st : MachineState) (hb : st.blindCommit = defaultBlindCommit) :
    let φ := accLinkEnv u v cl.evalTarget cl.gbfStructTarget s.foldedEvalTarget s.foldedStructTarget
    let ψ := accLinkEnv u' v' cl.evalTarget cl.gbfStructTarget s.foldedEvalTarget s.foldedStructTarget
    let view := fun (w₁ w₂ : GF2_64) (χ : PhiEnv AccLinkCtx) (T : PadTape) =>
      let r := eraseTapeOut (evalSem χ .nil (retape T st) accLinkTerm)
      (r, (stepAccLink s cl w₁ w₂ r).eraseWit GF2_64.ringModel)
    (∀ T : PadTape, view u' v' ψ (accLinkTerm.padMap φ ψ .nil .nil st T) = view u v φ T) ∧
    (∀ (B : PadTape) (N : Nat), st.blindNonce + 2 ≤ N →
      (∀ n, n < N → ∃ pads, B n = some pads) →
      ∀ Q : (StepOutcome AccLinkOut × StepObs) × DeferredAccState GF2_64 → Bool,
        ((padBox B N 1).filter fun T => Q (view u' v' ψ T)).length =
          ((padBox B N 1).filter fun T => Q (view u v φ T)).length) ∧
    (StrictlySortedRamSlots s.foldAcc.ramBoundary = true → ∀ T : PadTape,
      let left := view u v φ T
      let right := view u' v' ψ (accLinkTerm.padMap φ ψ .nil .nil st T)
      let C := GF2_64.ringModel
      ∃ (γ : GF2_64) (post : MachineState),
        left.1.1 = .ok (γ, left.2.foldedEvalTarget, left.2.foldedStructTarget) post ∧
        right.1 = left.1 ∧
        left.2 = (stepAccOp C s (.fold γ cl u v [] none)).eraseWit C ∧
        right.2 = (stepAccOp C s (.fold γ cl u' v' [] none)).eraseWit C ∧
        right.2.pending = (γ, cl) :: s.pending) := by
  intro φ ψ view
  have hp : PhiPubEq φ ψ := accLinkEnv_pubEq u v u' v' _ _ _ _
  have coupled (T : PadTape) :
      view u' v' ψ (accLinkTerm.padMap φ ψ .nil .nil st T) = view u v φ T := by
    have hRun := (evalSem_pad_bijection (Ty.stdFixedWidthLe_length 1) accLinkTerm
      accLinkTerm_padSafe φ ψ hp .nil .nil trivial st hb).2.2 T
    have hErase : eraseTapeOut (evalSem ψ .nil (retape (accLinkTerm.padMap φ ψ .nil .nil st T) st)
        accLinkTerm) = eraseTapeOut (evalSem φ .nil (retape T st) accLinkTerm) := by
      rw [hRun, eraseTapeOut_retapeOut]
    dsimp only [view]
    rw [hErase, stepAccLink_eraseWit s cl u' v' u v]
  refine ⟨coupled, fun B N hN hProv Q => ?_, ?_⟩
  · have hCount := evalSem_pad_uniform (Ty.stdFixedWidthLe_length 1) (Ty.stdFixedWidthLe_le 1)
      accLinkTerm accLinkTerm_padSafe φ ψ hp .nil .nil trivial st hb B N
      (by rw [accLinkTerm_padNonceBound]; exact hN) hProv
      (fun r => Q (r, (stepAccLink s cl u v r).eraseWit GF2_64.ringModel))
    have hSame : (fun T => Q (view u' v' ψ T)) =
        (fun T => Q (eraseTapeOut (evalSem ψ .nil (retape T st) accLinkTerm),
          (stepAccLink s cl u v (eraseTapeOut (evalSem ψ .nil (retape T st) accLinkTerm))).eraseWit
            GF2_64.ringModel)) := by
      funext T
      dsimp only [view]
      rw [stepAccLink_eraseWit s cl u' v' u v]
    rw [hSame]
    exact hCount
  · intro sorted T left right C
    let r := evalSem φ .nil (retape T st) accLinkTerm
    obtain ⟨γ, tE, tS, st', out, step, pending, evalEq, structEq⟩ :=
      stepAccLink_implements_fold s cl u v (retape T st) sorted
    have run : r.1 = .ok (γ, tE, tS) st' := out
    have erased : (eraseTapeOut r).1 = .ok (γ, tE, tS) (retape (fun _ => none) st') := by
      have pair : r = (.ok (γ, tE, tS) st', r.2) := congrArg (fun x => (x, r.2)) run
      rw [pair]
      rfl
    have fold : left.2 = (stepAccLink s cl u v r).eraseWit C := by
      change (stepAccLink s cl u v (eraseTapeOut r)).eraseWit C = _
      unfold stepAccLink
      rw [erased, run]
    have eq : right = left := coupled T
    have actual : left.2 = (stepAccOp C s (.fold γ cl u v [] none)).eraseWit C :=
      fold.trans (congrArg (DeferredAccState.eraseWit C) step)
    refine ⟨γ, retape (fun _ => none) st', ?_, congrArg Prod.fst eq, actual, ?_, ?_⟩
    · rw [fold]
      change (eraseTapeOut r).1 = .ok (γ, (stepAccLink s cl u v r).foldedEvalTarget,
        (stepAccLink s cl u v r).foldedStructTarget) _
      change (stepAccLink s cl u v r).foldedEvalTarget = tE at evalEq
      change (stepAccLink s cl u v r).foldedStructTarget = tS at structEq
      rw [evalEq, structEq]
      exact erased
    · exact (congrArg Prod.snd eq).trans (actual.trans
        (stepAccOp_fold_eraseWit C s s rfl γ cl u v u' v' [] none))
    · rw [eq, fold]
      exact pending

/-- Two distinct hidden input pairs on fully provisioned streams. The
second run uses the coupled tape. Both public results agree and the fold
actually adds the claim, with the challenge returned by the term. -/
theorem deferredAcc_pad_coupled_witness :
    let C := GF2_64.ringModel
    let s := (mkInitialAccRealizationPoint C []).1
    let cl : OuterAccClaim GF2_64 := ⟨⟨1, 2, 3, 4⟩, ⟨3#64⟩, ⟨5#64⟩, 2⟩
    let T : PadTape := fun _ => some (fun _ => 0xCAFE)
    let st : MachineState :=
      { pc := 0, regs := fun _ => 0, mem := fun _ _ => 0,
        transcript := [], squeezeCursor := 0, meter := 16, padTape := T }
    let φ := accLinkEnv ⟨3#64⟩ ⟨5#64⟩ cl.evalTarget cl.gbfStructTarget C.zero C.zero
    let ψ := accLinkEnv ⟨7#64⟩ ⟨9#64⟩ cl.evalTarget cl.gbfStructTarget C.zero C.zero
    let T' := accLinkTerm.padMap φ ψ .nil .nil st T
    let l := eraseTapeOut (evalSem φ .nil st accLinkTerm)
    let r := eraseTapeOut (evalSem ψ .nil (retape T' st) accLinkTerm)
    r = l ∧ ∃ (γ tE tS : GF2_64) (post : MachineState),
      l.1 = .ok (γ, tE, tS) post ∧
      (stepAccOp C s (.fold γ cl ⟨7#64⟩ ⟨9#64⟩ [] none)).pending = [(γ, cl)] := by
  intro C s cl T st φ ψ T' l r
  obtain ⟨γ, post, out, eq, _, right, pending⟩ :=
    (deferredAcc_pad_coupled_hiding s cl ⟨3#64⟩ ⟨5#64⟩ ⟨7#64⟩ ⟨9#64⟩ st rfl).2.2 rfl T
  rw [right] at pending
  exact ⟨eq, γ, _, _, post, out, pending⟩

/-! ## 4. Closed Concrete Witnesses (`FoldAcc` + Verifying `.decideRoot` + Stacked `RbrKnowledgeGhost.extract` `pullWit`) -/

/-- Closed witness exercising:
1. 3-step `FoldAcc`-backed deferred accumulation over `GF2_64` at distinct challenges `2, 4, 8`
   (`0` decider openings in-flight, `phaseCount = 3`, `rbrNum = 9`), followed by equation-verifying
   `.decideRoot` (`lastDeciderVerdict = some true`, all 3 claims promoted into `decided`);
2. Explicit rejection of a false witness by `.decideRoot` (`lastDeciderVerdict = some false`,
   `rejectedBatches = 1`, `decided = []`). Applying the honest batch to the
   inconsistent state instead advances its counters but preserves the mismatch.
3. A separate test on a different carrier ($\mathbb{F}_5$, not the `GF2_64` batch of items 1 and 2):
   `twoClaimF5SkewWitnessBridge.pullWit` flushes an unopened 2-claim accumulator through
   `twoClaimFoldRecv.run` (`deciderCost = 1`) and `twoClaimFoldKnowledgeGhost.extract`. The pull is
   conditional: the recovery really runs the decider and extraction returns `none` when it
   rejects; on this seed it accepts and returns the input pair `some (1, 2)`. The 2-layer
   `SkewWitnessBridge.stack` instance (via `observabilityCompose` and `stackSplitInterpretability`)
   puts an identity layer on top, so it tests the composition plumbing and returns the same pair. -/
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
    (runAccOps C dishonest ops).foldAcc.phaseCount = 4 ∧
    (runAccOps C dishonest ops).foldedWitEval ≠ (runAccOps C dishonest ops).foldedEvalTarget ∧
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
  have mismatch : dishonest.foldedWitEval ≠ dishonest.foldedEvalTarget := by
    intro eq
    have h1 : C.add C.zero (C.mul C.one ⟨99#64⟩) = C.add C.zero (C.mul C.one ⟨3#64⟩) := eq
    rw [C.zero_add, C.zero_add, C.one_mul, C.one_mul] at h1
    exact absurd (congrArg GF2_64.val h1) (by decide)
  obtain ⟨_, _, _, phases, _, _, _, evalIff, _⟩ := batchFoldOps_progress C batch dishonest rfl
  have hFailDis : deciderChecksPass C dishonest = false := by
    unfold deciderChecksPass
    have hNotEq : ¬ (dishonest.foldedWitEval = dishonest.foldedEvalTarget ∧
        dishonest.foldedWitStruct = dishonest.foldedStructTarget) := fun h => mismatch h.1
    rw [decide_eq_false hNotEq]
    rfl
  have hRej := decideRoot_rejects_invalid_folded_claim C dishonest hFailDis
  exact ⟨rfl, rfl, rfl, rfl, rfl, hObsVerd, hObsDec,
    hRej.1, hRej.2.1, hRej.2.2.1, phases, (fun h => mismatch (evalIff.mp h)), rfl,
    hPulledEq, hPulledSound, hStackEq, rfl, rfl, rfl⟩

/-- Closed non-schematic witness establishing `twoClaimAccValid` both pre-flush (`deciderOut = none`)
and post-decider (`deciderOut = some ((1, 2), true)`) on `stmt = (1, 2, 1, 2)` and `γ = 3`. -/
theorem twoClaimAccValid_flushed_witness :
    twoClaimAccValid (twoClaimF5Skew.rConcreteState ⟨(1, 2, 1, 2), 3, by decide⟩) (1, 2) ∧
    twoClaimAccValid
      (stepTwoClaimF5Decider (twoClaimF5Skew.rConcreteState ⟨(1, 2, 1, 2), 3, by decide⟩)) (1, 2) :=
  ⟨⟨rfl, rfl⟩,
   twoClaimAccValid_step (twoClaimF5Skew.rConcreteState ⟨(1, 2, 1, 2), 3, by decide⟩) (1, 2) ⟨rfl, rfl⟩⟩

/-! ## 5. Multi-`vk` $\Pi_{\text{GBF2}}$ Holographic Structure Accumulation Welded Into `SkewPresBridge` (`HoloAccEntry`) -/

section HoloSkewAcc

open Aurora.Proof.MBP (mle2)
open Aurora.Proof.JaggedRound
  (Cancel Transcript bindFirst decoded honest honest_next honestRound point productSum residual
   claim)
open Aurora.Proof.MosaicHolography
  (HoloStructureClaim FoldedHoloClaim foldHoloStructureClaims foldHoloStructureClaims_spec
   foldHoloStructureClaims_converse_sound GoodHoloRho NoRbrRoundFlip
   noRbrRoundFlip_nil noRbrRoundFlip_snoc noRbrRoundFlip_of_boolScan
   gf192EqB gf192EqB_eq_true_iff
   flattenHoloMatrix holoBatchEqWeight holoBatchEqFast holoBatchEqFast_eq_mle
   holoBatchTarget holoBatchTarget_eq_productSum mle_flattenHoloMatrix
   splitHoloAlpha splitHoloBeta gf192_ne_zero_of_w0 gf256_ne_zero_of_w0
   holoFold_rbrGhost gf256_cancel hash256EqB hash256EqB_eq_true_iff)
open Aurora.Exec.FieldsSoA (GF192Word GF256Word gf192RingModel gf256RingModel)

/-- Verifier-owned Fiat–Shamir / public-coin challenge oracle (`HoloFsOracle R nu`) for welded
WARP + $\Pi_{\text{GBF2}}$ holographic accumulation:
derives the outer folding coin `outerChal`, the $\Pi_{\text{GBF2}}$ linear combiner `holoRho`, and
each sequential sumcheck round challenge `roundChal` deterministically from the public claims and
round messages — **never** trusting prover-supplied `rho` or `mc.2` coins! -/
structure HoloFsOracle (R : Type) (nu : Nat) where
  outerChal : Nat → OuterAccClaim R → HoloStructureClaim R nu → R
  holoRho   : HoloStructureClaim R nu → HoloStructureClaim R nu → R
  roundChal : HoloStructureClaim R nu → HoloStructureClaim R nu → R → Transcript R → R × R → R

/-- Reconstruct a verifier-authenticated `Transcript R` from prover round messages `msgs` by
deriving every round challenge sequentially through `fs.roundChal`. -/
@[expose] def buildFsTranscript {R : Type} {nu : Nat}
    (fs : HoloFsOracle R nu)
    (active incoming : HoloStructureClaim R nu) (rho : R) :
    Transcript R → List (R × R) → Transcript R
  | pref, [] => pref
  | pref, msg :: rest =>
    let c := fs.roundChal active incoming rho pref msg
    buildFsTranscript fs active incoming rho (pref ++ [(msg, c)]) rest

/-- Run an arbitrary prover strategy `send : Transcript R → R × R` for `k` rounds against
`fs.roundChal`, returning the wire message list `List (R × R)`. -/
@[expose] def playFsMsgs {R : Type} {nu : Nat}
    (fs : HoloFsOracle R nu)
    (active incoming : HoloStructureClaim R nu) (rho : R)
    (send : Transcript R → R × R) :
    Nat → Transcript R → List (R × R)
  | 0, _ => []
  | k + 1, pref =>
    let msg := send pref
    let c := fs.roundChal active incoming rho pref msg
    msg :: playFsMsgs fs active incoming rho send k (pref ++ [(msg, c)])

private theorem buildFsTranscript_playFsMsgs_length {R : Type} {nu : Nat}
    (fs : HoloFsOracle R nu)
    (active incoming : HoloStructureClaim R nu) (rho : R)
    (send : Transcript R → R × R) :
    (k : Nat) → (pref : Transcript R) →
    (buildFsTranscript fs active incoming rho pref
      (playFsMsgs fs active incoming rho send k pref)).length = pref.length + k
  | 0, pref => (Nat.add_zero pref.length).symm
  | k + 1, pref => by
    dsimp only [playFsMsgs, buildFsTranscript]
    rw [buildFsTranscript_playFsMsgs_length fs active incoming rho send k
        (pref ++ [(send pref, fs.roundChal active incoming rho pref (send pref))]),
        List.length_append, List.length_singleton]
    omega

private theorem buildFsTranscript_honest_residual {R : Type} {nu : Nat}
    (C : CommRingModel R) (fs : HoloFsOracle R nu)
    (active incoming : HoloStructureClaim R nu) (rho : R)
    {m : Nat} (f g : Aurora.Proof.JaggedRound.Table R m) (s₀ : R) :
    (k : Nat) → (pref : Transcript R) →
    (hLen : pref.length + k = m) →
    (hInv : residual C f g pref = claim C s₀ pref) →
    let msgs := playFsMsgs fs active incoming rho (honest C f g) k pref
    let tr := buildFsTranscript fs active incoming rho pref msgs
    tr.length = m ∧ residual C f g tr = claim C s₀ tr
  | 0, pref, hLen, hInv => ⟨(Nat.add_zero pref.length).symm.trans hLen, hInv⟩
  | k + 1, pref, hLen, hInv => by
    dsimp only [playFsMsgs, buildFsTranscript]
    let msg := honest C f g pref
    let c := fs.roundChal active incoming rho pref msg
    have hLt : pref.length < m := by omega
    have hNextLen : (pref ++ [(msg, c)]).length + k = m := by
      rw [List.length_append, List.length_singleton]
      omega
    have hNextInv : residual C f g (pref ++ [(msg, c)]) = claim C s₀ (pref ++ [(msg, c)]) := by
      rw [Aurora.Proof.JaggedRound.claim_append, ← hInv]
      exact (honest_next C f g pref hLt c).symm
    exact buildFsTranscript_honest_residual C fs active incoming rho f g s₀ k
      (pref ++ [(msg, c)]) hNextLen hNextInv

private theorem buildFsTranscript_honest_noRbrRoundFlip {R : Type} {nu : Nat}
    (C : CommRingModel R) (fs : HoloFsOracle R nu)
    (active incoming : HoloStructureClaim R nu) (rho : R)
    {m : Nat} (f g : Aurora.Proof.JaggedRound.Table R m) (s₀ : R) :
    (k : Nat) → (pref : Transcript R) →
    pref.length + k ≤ m →
    residual C f g pref = claim C s₀ pref →
    NoRbrRoundFlip (fun q => residual C f g q = claim C s₀ q) pref →
    NoRbrRoundFlip (fun q => residual C f g q = claim C s₀ q)
      (buildFsTranscript fs active incoming rho pref
        (playFsMsgs fs active incoming rho (honest C f g) k pref))
  | 0, _, _, _, hNo => hNo
  | k + 1, pref, hLen, hInv, hNo => by
    dsimp only [playFsMsgs, buildFsTranscript]
    let msg := honest C f g pref
    let c := fs.roundChal active incoming rho pref msg
    have hLt : pref.length < m := by omega
    have hNextInv : residual C f g (pref ++ [(msg, c)]) = claim C s₀ (pref ++ [(msg, c)]) := by
      rw [Aurora.Proof.JaggedRound.claim_append, ← hInv]
      exact (honest_next C f g pref hLt c).symm
    exact buildFsTranscript_honest_noRbrRoundFlip C fs active incoming rho f g s₀ k
      (pref ++ [(msg, c)])
      (by rw [List.length_append, List.length_singleton]; omega) hNextInv
      (noRbrRoundFlip_snoc _ pref _ hNo (fun _ => hInv))

/-- Honest Fiat–Shamir prover for 2-claim $\Pi_{\text{GBF2}}$ holographic folding under `fs`:
emits **only** the `2 * nu` round messages `List (R × R)` and terminal evaluation `gamma' : R`
(zero prover-chosen coins!). -/
@[expose] def proveHoloFoldFs {R : Type} {nu : Nat}
    (C : CommRingModel R) (fs : HoloFsOracle R nu)
    (vk : Hash256) (M : (Fin nu → Bool) → (Fin nu → Bool) → R)
    (active incoming : HoloStructureClaim R nu) : List (R × R) × R :=
  let rho := fs.holoRho active incoming
  let claims := [(C.one, active), (rho, incoming)]
  let send := honest C (flattenHoloMatrix M) (holoBatchEqWeight C vk claims)
  let msgs := playFsMsgs fs active incoming rho send (nu + nu) []
  let tr := buildFsTranscript fs active incoming rho [] msgs
  let z := point C (m := nu + nu) tr
  (msgs, mle2 C M (splitHoloAlpha z) (splitHoloBeta z))

/-- Completeness of `proveHoloFoldFs` under any Fiat–Shamir challenge schedule `fs` whenever the
derived terminal point `z` avoids the zero locus of `holoBatchEqFast`. -/
theorem proveHoloFoldFs_complete {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (fs : HoloFsOracle R nu)
    (vk : Hash256) (M : (Fin nu → Bool) → (Fin nu → Bool) → R)
    (active incoming : HoloStructureClaim R nu)
    (_hVkA : active.vk = vk) (_hVkI : incoming.vk = vk)
    (hAct : active.Holds C M) (hInc : incoming.Holds C M)
    (hWNe :
      let rho := fs.holoRho active incoming
      let tr := buildFsTranscript fs active incoming rho []
        (proveHoloFoldFs C fs vk M active incoming).1
      holoBatchEqFast C vk [(C.one, active), (rho, incoming)]
        (point C (m := nu + nu) tr) ≠ C.zero) :
    let rho := fs.holoRho active incoming
    let (msgs, gamma') := proveHoloFoldFs C fs vk M active incoming
    let tr := buildFsTranscript fs active incoming rho [] msgs
    ∃ out : FoldedHoloClaim R nu,
      foldHoloStructureClaims C vk [(C.one, active), (rho, incoming)] tr gamma' = some out ∧
      out.claim.vk = vk ∧
      out.eqWeight ≠ C.zero ∧
      out.claim.Holds C M := by
  dsimp only [proveHoloFoldFs] at hWNe ⊢
  let rho := fs.holoRho active incoming
  let claims := [(C.one, active), (rho, incoming)]
  let f := flattenHoloMatrix M
  let g := holoBatchEqWeight C vk claims
  let msgs := playFsMsgs fs active incoming rho (honest C f g) (nu + nu) []
  let tr := buildFsTranscript fs active incoming rho [] msgs
  let z := point C (m := nu + nu) tr
  have hValid : ∀ rcl ∈ claims, rcl.2.vk = vk → rcl.2.Holds C M := by
    intro rcl hm _
    rcases List.mem_cons.mp hm with rfl | h1
    · exact hAct
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact hInc
      · cases h2
  have hTargetEq : productSum C f g = holoBatchTarget C vk claims :=
    holoBatchTarget_eq_productSum C vk M claims hValid
  obtain ⟨hLen, hResEq⟩ := buildFsTranscript_honest_residual C fs active incoming rho f g
    (holoBatchTarget C vk claims) (nu + nu) [] (Nat.zero_add (nu + nu))
    (by rw [residual]; exact hTargetEq)
  rw [Aurora.Proof.JaggedRound.residual_final C f g tr hLen,
      ← holoBatchEqFast_eq_mle C vk claims z, mle_flattenHoloMatrix C M z] at hResEq
  have hWNeB : (holoBatchEqFast C vk claims z != C.zero) = true := bne_iff_ne.mpr hWNe
  have hBeq : (C.mul (mle2 C M (splitHoloAlpha z) (splitHoloBeta z))
      (holoBatchEqFast C vk claims z) ==
      claim C (holoBatchTarget C vk claims) tr) = true := beq_iff_eq.mpr hResEq
  refine ⟨{ claim := { vk := vk, alpha := splitHoloAlpha z, beta := splitHoloBeta z,
                       gamma := mle2 C M (splitHoloAlpha z) (splitHoloBeta z) }
            eqWeight := holoBatchEqFast C vk claims z
            terminalEq := claim C (holoBatchTarget C vk claims) tr },
          ?_, rfl, hWNe, rfl⟩
  unfold foldHoloStructureClaims Aurora.Proof.JaggedRound.productReceiver
  dsimp only
  rw [ite_eq_left hLen]
  dsimp only
  rw [hWNeB, hBeq]
  rfl

/-- Per-`vk` holographic structure accumulator slot (`HoloAccEntry R nu`):
holds **at most one** active Commitment-Free $\Pi_{\text{GBF2}}$ claim `(vk, α, β, γ)` per distinct
circuit structure key `vk`, together with the count `foldedCount` of incoming claims merged into
this slot in $O(\nu)$ field operations with **0 intermediate commitments** and **0 matrix openings**! -/
structure HoloAccEntry (R : Type) (nu : Nat) where
  vk          : Hash256
  activeClaim : HoloStructureClaim R nu
  foldedCount : Nat

/-- Insert a fresh `HoloStructureClaim` or fold it in-place against the existing matching-`vk`
`HoloAccEntry` via `foldHoloStructureClaims` using **verifier-derived Fiat–Shamir challenges**
`fs : HoloFsOracle R nu` ($O(\nu)$ verifier field ops, 0 matrix evaluations, 0 prover-chosen coins!):
- If `vk` is not yet present in `bank`, requires `roundMsgs.isEmpty && gamma' == incoming.gamma`
  and appends a 1-claim `HoloAccEntry`;
- If `vk` matches an existing `entry`, derives `rho := fs.holoRho entry.activeClaim incoming` and
  `tr := buildFsTranscript fs entry.activeClaim incoming rho [] roundMsgs`, then runs
  `foldHoloStructureClaims` on `[(1, entry.activeClaim), (rho, incoming)]`! -/
@[expose] def upsertHoloAccBank {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (fs : HoloFsOracle R nu)
    (incoming : HoloStructureClaim R nu)
    (roundMsgs : List (R × R)) (gamma' : R) :
    List (HoloAccEntry R nu) → Option (List (HoloAccEntry R nu))
  | [] =>
    if roundMsgs.isEmpty && decide (gamma' = incoming.gamma) then
      some [{ vk := incoming.vk, activeClaim := incoming, foldedCount := 1 }]
    else
      none
  | entry :: rest =>
    if hash256EqB entry.vk incoming.vk then
      let rho := fs.holoRho entry.activeClaim incoming
      let tr := buildFsTranscript fs entry.activeClaim incoming rho [] roundMsgs
      match foldHoloStructureClaims C entry.vk
          [(C.one, entry.activeClaim), (rho, incoming)] tr gamma' with
      | none => none
      | some folded =>
        some ({ vk          := entry.vk
                activeClaim := folded.claim
                foldedCount := entry.foldedCount + 1 } :: rest)
    else
      (upsertHoloAccBank C fs incoming roundMsgs gamma' rest).map (entry :: ·)

/-- Duplicate-free `vk` invariant across the active holographic structure bank:
guarantees `.decideRoot` opens each distinct `vk` **at most once** regardless of batch length $K$! -/
@[expose] def DistinctHoloVks {R : Type} {nu : Nat} : List (HoloAccEntry R nu) → Prop
  | [] => True
  | e :: rest => (∀ x ∈ rest, x.vk ≠ e.vk) ∧ DistinctHoloVks rest

@[expose] def checkDistinctHoloVks {R : Type} {nu : Nat} : List (HoloAccEntry R nu) → Bool
  | [] => true
  | e :: rest =>
    rest.all (fun x => !hash256EqB x.vk e.vk) && checkDistinctHoloVks rest

private theorem distinctHoloVks_of_check {R : Type} {nu : Nat} :
    (bank : List (HoloAccEntry R nu)) →
    checkDistinctHoloVks bank = true → DistinctHoloVks bank
  | [], _ => trivial
  | e :: rest, h => by
    simp only [checkDistinctHoloVks, Bool.and_eq_true] at h
    refine ⟨fun x hx hEq => ?_, distinctHoloVks_of_check rest h.2⟩
    have hNot := List.all_eq_true.mp h.1 x hx
    rw [(hash256EqB_eq_true_iff x.vk e.vk).mpr hEq] at hNot
    cases hNot

private theorem checkDistinctHoloVks_upsert {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (fs : HoloFsOracle R nu)
    (incoming : HoloStructureClaim R nu)
    (roundMsgs : List (R × R)) (gamma' : R) :
    (bank bank' : List (HoloAccEntry R nu)) →
    checkDistinctHoloVks bank = true →
    (∀ e ∈ bank, e.activeClaim.vk = e.vk) →
    upsertHoloAccBank C fs incoming roundMsgs gamma' bank = some bank' →
    checkDistinctHoloVks bank' = true ∧
    (∀ e ∈ bank', e.activeClaim.vk = e.vk) ∧
    (∀ e ∈ bank', e.vk = incoming.vk ∨ ∃ e₀ ∈ bank, e.vk = e₀.vk)
  | [], bank', _, _, hUp => by
    dsimp only [upsertHoloAccBank] at hUp
    split at hUp
    · injection hUp with hEq
      subst hEq
      refine ⟨rfl, ?_, ?_⟩
      · intro e he; rcases List.mem_singleton.mp he with rfl; rfl
      · intro e he; rcases List.mem_singleton.mp he with rfl; exact Or.inl rfl
    · cases hUp
  | entry :: rest, bank', hDist, hVkInv, hUp => by
    simp only [checkDistinctHoloVks, Bool.and_eq_true] at hDist
    dsimp only [upsertHoloAccBank] at hUp
    cases hMatch : hash256EqB entry.vk incoming.vk with
    | true =>
      rw [hMatch] at hUp
      simp only [↓reduceIte] at hUp
      let rho := fs.holoRho entry.activeClaim incoming
      let tr := buildFsTranscript fs entry.activeClaim incoming rho [] roundMsgs
      cases hFold : foldHoloStructureClaims C entry.vk
          [(C.one, entry.activeClaim), (rho, incoming)] tr gamma' with
      | none => rw [hFold] at hUp; cases hUp
      | some folded =>
        rw [hFold] at hUp
        injection hUp with hEq
        subst hEq
        have hFoldVk : folded.claim.vk = entry.vk := by
          have hSpec := foldHoloStructureClaims_spec C entry.vk
            [(C.one, entry.activeClaim), (rho, incoming)] tr gamma' folded hFold
          rw [hSpec.2.1]
        refine ⟨by simp only [checkDistinctHoloVks, Bool.and_eq_true]; exact hDist, ?_, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | hTl
          · exact hFoldVk
          · exact hVkInv e (.tail _ hTl)
        · intro e he
          rcases List.mem_cons.mp he with rfl | hTl
          · exact Or.inl ((hash256EqB_eq_true_iff _ _).mp hMatch)
          · exact Or.inr ⟨e, .tail _ hTl, rfl⟩
    | false =>
      rw [hMatch] at hUp
      simp only [Bool.false_eq_true, ↓reduceIte] at hUp
      obtain ⟨rest', hRecUp, hBankEq⟩ := Option.map_eq_some_iff.mp hUp
      subst hBankEq
      obtain ⟨hRestDist, hRestInv, hRestVks⟩ :=
        checkDistinctHoloVks_upsert C fs incoming roundMsgs gamma' rest rest'
          hDist.2 (fun e he => hVkInv e (.tail _ he)) hRecUp
      have hHeadAll : rest'.all (fun x => !hash256EqB x.vk entry.vk) = true := by
        apply List.all_eq_true.mpr
        intro x hx
        rcases hRestVks x hx with hInc | ⟨e₀, he₀, hEq0⟩
        · rw [hInc]
          cases hSym : hash256EqB incoming.vk entry.vk with
          | false => rfl
          | true =>
            have hEq := ((hash256EqB_eq_true_iff _ _).mp hSym).symm
            rw [(hash256EqB_eq_true_iff _ _).mpr hEq] at hMatch
            cases hMatch
        · rw [hEq0]
          exact List.all_eq_true.mp hDist.1 e₀ he₀
      refine ⟨by simp only [checkDistinctHoloVks, Bool.and_eq_true, hHeadAll, hRestDist, and_self],
              ?_, ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | hTl
        · exact hVkInv e (.head _)
        · exact hRestInv e hTl
      · intro e he
        rcases List.mem_cons.mp he with rfl | hTl
        · exact Or.inr ⟨e, .head _, rfl⟩
        · rcases hRestVks e hTl with hInc | ⟨e₀, he₀, hEq0⟩
          · exact Or.inl hInc
          · exact Or.inr ⟨e₀, .tail _ he₀, hEq0⟩

/-- Concrete holographic + `FoldAcc` state welding `DeferredAccState R` with `holoBank : List (HoloAccEntry R nu)`:
- Internal `.foldHolo` steps verify `outer.wordRoot == holo.vk`, `outer.gbfStructTarget == holo.gamma`,
  and `structWit == holo.gamma`, derive all folding & sumcheck challenges from `fs : HoloFsOracle R nu`,
  fold witness claims via `foldAccStep` (`0` decider openings), and fold matching-`vk`
  `HoloStructureClaim`s in-place via `upsertHoloAccBank` ($O(\nu)$ field ops, `0` matrix openings);
- `.decideRoot` opens each distinct `vk` in `holoBank` **once** against the public structure registry
  `registry : Hash256 → (Fin nu → Bool) → (Fin nu → Bool) → R` (`mle2 C (registry e.vk) e.activeClaim.alpha e.activeClaim.beta == e.activeClaim.gamma`),
  alongside `deciderChecksPass C s.base`! -/
structure HoloDeferredAccState (R : Type) (nu : Nat) where
  base               : DeferredAccState R
  holoBank           : List (HoloAccEntry R nu)
  pendingHolo        : List (HoloStructureClaim R nu)
  decidedHolo        : List (HoloStructureClaim R nu)
  holoMatrixOpenings : Nat := 0

/-- One-shot root-decider check on `holoBank`: evaluates each distinct `vk`'s single merged
`HoloStructureClaim` **once** against `registry`! -/
@[expose] def verifyHoloBankAtRoot {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R)
    (registry : Hash256 → (Fin nu → Bool) → (Fin nu → Bool) → R)
    (bank : List (HoloAccEntry R nu)) : Bool :=
  bank.all fun e =>
    decide (mle2 C (registry e.vk) e.activeClaim.alpha e.activeClaim.beta = e.activeClaim.gamma)

/-- Welded holographic accumulation operation (`HoloAccOp R nu`):
carries **only** the public claims `(outer, holo)`, witness values `(evalWit, structWit)`, prover
sumcheck round polynomials `roundMsgs : List (R × R)`, and terminal evaluation `gamma' : R` —
**zero prover-chosen challenges (`gamma`, `rho`, `mc.2`)**! -/
inductive HoloAccOp (R : Type) (nu : Nat) where
  | foldHolo (outer : OuterAccClaim R) (evalWit structWit : R)
      (holo : HoloStructureClaim R nu) (roundMsgs : List (R × R)) (gamma' : R)
  | decideRoot

/-- Cross-claim binding predicate checked before admitting any `.foldHolo` step:
enforces `outer.wordRoot = holo.vk`, `outer.gbfStructTarget = holo.gamma`, and
`structWit = holo.gamma`. -/
@[expose] def checkHoloClaimLinked {R : Type} [DecidableEq R] {nu : Nat}
    (outer : OuterAccClaim R) (structWit : R) (holo : HoloStructureClaim R nu) : Bool :=
  hash256EqB outer.wordRoot holo.vk &&
  decide (outer.gbfStructTarget = holo.gamma) &&
  decide (structWit = holo.gamma)

/-- Execute one welded WARP + $\Pi_{\text{GBF2}}$ holographic accumulation operation under
verifier Fiat–Shamir oracle `fs : HoloFsOracle R nu`:
- `.foldHolo`: enforces `checkHoloClaimLinked outer v holo`, derives `γ` and all holographic
  folding coins from `fs`, and atomically updates `base`, `holoBank`, and `pendingHolo` with
  `0` matrix openings (`holoMatrixOpenings` unchanged!);
- `.decideRoot`: opens `s.holoBank.length` distinct `vk`s **once** (`holoMatrixOpenings + s.holoBank.length`)
  and promotes `s.pendingHolo.reverse` to `decidedHolo` strictly when both `deciderChecksPass` and
  `verifyHoloBankAtRoot` pass! -/
@[expose] def stepHoloAccOp {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (fs : HoloFsOracle R nu)
    (registry : Hash256 → (Fin nu → Bool) → (Fin nu → Bool) → R)
    (s : HoloDeferredAccState R nu) : HoloAccOp R nu → HoloDeferredAccState R nu
  | .foldHolo outer u v holo roundMsgs gamma' =>
    if checkHoloClaimLinked outer v holo then
      let γ := fs.outerChal s.base.foldAcc.phaseCount outer holo
      match foldAccStep C .localProver s.base.foldAcc (outer.toFoldPayload C γ [] none),
            upsertHoloAccBank C fs holo roundMsgs gamma' s.holoBank with
      | some nextFoldAcc, some nextBank =>
        { s with
          base :=
            { s.base with
              foldAcc            := nextFoldAcc
              pending            := (γ, outer) :: s.base.pending
              foldedWitEval      := C.add s.base.foldedWitEval (C.mul γ u)
              foldedEvalTarget   := C.add s.base.foldedEvalTarget (C.mul γ outer.evalTarget)
              foldedWitStruct    := C.add s.base.foldedWitStruct (C.mul γ v)
              foldedStructTarget := C.add s.base.foldedStructTarget (C.mul γ outer.gbfStructTarget) }
          holoBank    := nextBank
          pendingHolo := holo :: s.pendingHolo }
      | _, _ => s
    else
      s
  | .decideRoot =>
    let holoOk := verifyHoloBankAtRoot C registry s.holoBank
    let baseOk := deciderChecksPass C s.base
    let nextBase := stepAccOp C s.base .decideRoot
    if baseOk && holoOk then
      { base               := nextBase
        holoBank           := []
        pendingHolo        := []
        decidedHolo        := s.decidedHolo ++ s.pendingHolo.reverse
        holoMatrixOpenings := s.holoMatrixOpenings + s.holoBank.length }
    else
      { base               := { nextBase with
                                decided := s.base.decided
                                lastDeciderVerdict := some false
                                rejectedBatches := s.base.rejectedBatches + 1 }
        holoBank           := []
        pendingHolo        := []
        decidedHolo        := s.decidedHolo
        holoMatrixOpenings := s.holoMatrixOpenings + s.holoBank.length }

@[expose] def runHoloAccOps {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (fs : HoloFsOracle R nu)
    (registry : Hash256 → (Fin nu → Bool) → (Fin nu → Bool) → R) :
    HoloDeferredAccState R nu → List (HoloAccOp R nu) → HoloDeferredAccState R nu
  | s, [] => s
  | s, op :: ops => runHoloAccOps C fs registry (stepHoloAccOp C fs registry s op) ops

private theorem checkHoloClaimLinked_iff {R : Type} [DecidableEq R] {nu : Nat}
    (outer : OuterAccClaim R) (v : R) (holo : HoloStructureClaim R nu) :
    checkHoloClaimLinked outer v holo = true ↔
      (outer.wordRoot = holo.vk ∧ outer.gbfStructTarget = holo.gamma) ∧ v = holo.gamma := by
  simp only [checkHoloClaimLinked, Bool.and_eq_true, hash256EqB_eq_true_iff, decide_eq_true_eq]

/-- **Unconditional Refusal of Mismatched `wordRoot ≠ vk` (`stepHoloAccOp_mismatched_vk_refused`):**
Any `.foldHolo` attempting to pair an `outer : OuterAccClaim R` with a `holo : HoloStructureClaim R nu`
on a different circuit key (`outer.wordRoot ≠ holo.vk`) is unconditionally rejected (`= s`). -/
theorem stepHoloAccOp_mismatched_vk_refused {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (fs : HoloFsOracle R nu)
    (registry : Hash256 → (Fin nu → Bool) → (Fin nu → Bool) → R)
    (s : HoloDeferredAccState R nu)
    (outer : OuterAccClaim R) (u v : R)
    (holo : HoloStructureClaim R nu) (roundMsgs : List (R × R)) (gamma' : R)
    (hMismatch : outer.wordRoot ≠ holo.vk) :
    stepHoloAccOp C fs registry s (.foldHolo outer u v holo roundMsgs gamma') = s := by
  have hNo : ¬ checkHoloClaimLinked outer v holo = true :=
    fun h => hMismatch ((checkHoloClaimLinked_iff _ _ _).mp h).1.1
  rw [stepHoloAccOp, ite_eq_right hNo]

/-- **Unconditional Refusal of Unlinked Structure Target / Witness (`stepHoloAccOp_unlinked_struct_refused`):**
Any `.foldHolo` with `outer.gbfStructTarget ≠ holo.gamma` or `structWit ≠ holo.gamma` is
unconditionally rejected (`= s`). -/
theorem stepHoloAccOp_unlinked_struct_refused {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (fs : HoloFsOracle R nu)
    (registry : Hash256 → (Fin nu → Bool) → (Fin nu → Bool) → R)
    (s : HoloDeferredAccState R nu)
    (outer : OuterAccClaim R) (u v : R)
    (holo : HoloStructureClaim R nu) (roundMsgs : List (R × R)) (gamma' : R)
    (hUnlinked : outer.gbfStructTarget ≠ holo.gamma ∨ v ≠ holo.gamma) :
    stepHoloAccOp C fs registry s (.foldHolo outer u v holo roundMsgs gamma') = s := by
  have hNo : ¬ checkHoloClaimLinked outer v holo = true := by
    intro h
    obtain ⟨⟨_, ht⟩, hv⟩ := (checkHoloClaimLinked_iff _ _ _).mp h
    exact hUnlinked.elim (· ht) (· hv)
  rw [stepHoloAccOp, ite_eq_right hNo]

/-- Pointwise alignment of two equally long lists. Keep the Batteries relation
scoped to this bridge so the executable layer remains dependency-free. -/
inductive List.Forall₂ {α β : Type} (r : α → β → Prop) : List α → List β → Prop where
  | nil : List.Forall₂ r [] []
  | cons {a b xs ys} : r a b → List.Forall₂ r xs ys → List.Forall₂ r (a :: xs) (b :: ys)

/-- **$K$-Step Welded Holographic Folding Preserves Distinct `vk`s, Cross-Claim Linkage, &
Performs Zero Matrix Openings (`holoAcc_internal_folds_zero_openings`):** -/
theorem holoAcc_internal_folds_zero_openings {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (fs : HoloFsOracle R nu)
    (registry : Hash256 → (Fin nu → Bool) → (Fin nu → Bool) → R) :
    (ops : List (HoloAccOp R nu)) →
    (hInternal : ∀ op ∈ ops, match op with | .foldHolo .. => True | .decideRoot => False) →
    (s : HoloDeferredAccState R nu) →
    checkDistinctHoloVks s.holoBank = true →
    (∀ e ∈ s.holoBank, e.activeClaim.vk = e.vk) →
    List.Forall₂ (fun oc hc => oc.wordRoot = hc.vk ∧ oc.gbfStructTarget = hc.gamma)
      (s.base.pending.map Prod.snd) s.pendingHolo →
    let sEnd := runHoloAccOps C fs registry s ops
    sEnd.holoMatrixOpenings = s.holoMatrixOpenings ∧
    checkDistinctHoloVks sEnd.holoBank = true ∧
    DistinctHoloVks sEnd.holoBank ∧
    List.Forall₂ (fun oc hc => oc.wordRoot = hc.vk ∧ oc.gbfStructTarget = hc.gamma)
      (sEnd.base.pending.map Prod.snd) sEnd.pendingHolo
  | [], _, s, hDist, _, hLinked =>
    ⟨rfl, hDist, distinctHoloVks_of_check s.holoBank hDist, hLinked⟩
  | .decideRoot :: _, hInt, _, _, _, _ => False.elim (hInt .decideRoot (.head _))
  | .foldHolo outer u v holo roundMsgs gamma' :: rest, hInt, s, hDist, hInv, hLinked => by
    dsimp only [runHoloAccOps, stepHoloAccOp]
    cases hLinkB : checkHoloClaimLinked outer v holo with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact holoAcc_internal_folds_zero_openings C fs registry rest
        (fun op hop => hInt op (.tail _ hop)) s hDist hInv hLinked
    | true =>
      simp only [↓reduceIte]
      let γ := fs.outerChal s.base.foldAcc.phaseCount outer holo
      cases hBaseStep : foldAccStep C .localProver s.base.foldAcc (outer.toFoldPayload C γ [] none) with
      | none =>
        exact holoAcc_internal_folds_zero_openings C fs registry rest
          (fun op hop => hInt op (.tail _ hop)) s hDist hInv hLinked
      | some nextFoldAcc =>
        cases hUp : upsertHoloAccBank C fs holo roundMsgs gamma' s.holoBank with
        | none =>
          exact holoAcc_internal_folds_zero_openings C fs registry rest
            (fun op hop => hInt op (.tail _ hop)) s hDist hInv hLinked
        | some nextBank =>
          obtain ⟨hNextDist, hNextInv, _⟩ :=
            checkDistinctHoloVks_upsert C fs holo roundMsgs gamma' s.holoBank nextBank hDist hInv hUp
          have hLinkedHead := ((checkHoloClaimLinked_iff _ _ _).mp hLinkB).1
          refine holoAcc_internal_folds_zero_openings C fs registry rest
            (fun op hop => hInt op (.tail _ hop)) _ ?_ ?_ ?_
          · exact hNextDist
          · exact hNextInv
          · exact List.Forall₂.cons hLinkedHead hLinked

/-- The clean event of one `upsertHoloAccBank` step, for the challenges the oracle `fs` derives:
against each bank entry on the incoming key, the derived transcript has no dead-to-live flip and
the derived combiner is good. It refers to the registry's matrices, so it is a condition of the
analysis and not something the verifier checks. With verifier-drawn coins in place of `fs` it fails
on at most `(4 * nu + 1) / |coins|` of the tapes (`holoFold_rbrFlip_tapes_le`,
`holoTwoClaim_notGoodRho_le_one`, and for the fold as a whole
`holoTwoClaim_fold_soundness_tapes_le`). For a fixed oracle no such count is proved here: that
step is the Fiat–Shamir transform of the fold and is an assumption on `fs`. -/
@[expose] def UpsertFsCoinsGood {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (dom : Cancel C) (fs : HoloFsOracle R nu)
    (registry : Hash256 → (Fin nu → Bool) → (Fin nu → Bool) → R)
    (incoming : HoloStructureClaim R nu) (roundMsgs : List (R × R))
    (bank : List (HoloAccEntry R nu)) : Prop :=
  ∀ e ∈ bank, e.vk = incoming.vk →
    let rho := fs.holoRho e.activeClaim incoming
    let claims := [(C.one, e.activeClaim), (rho, incoming)]
    let tr := buildFsTranscript fs e.activeClaim incoming rho [] roundMsgs
    let M := registry e.vk
    NoRbrRoundFlip ((holoFold_rbrGhost C dom e.vk M claims).Live (holoBatchTarget C e.vk claims)) tr ∧
    GoodHoloRho C M e.activeClaim incoming rho

/-- The honest prover meets `UpsertFsCoinsGood` under every oracle: if the incoming claim and the
bank entries on its key hold of the registry, and the round messages are the ones
`proveHoloFoldFs` emits, the derived transcript is live at every prefix. -/
theorem upsertFsCoinsGood_of_honest {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (dom : Cancel C) (fs : HoloFsOracle R nu)
    (registry : Hash256 → (Fin nu → Bool) → (Fin nu → Bool) → R)
    (incoming : HoloStructureClaim R nu) (roundMsgs : List (R × R))
    (bank : List (HoloAccEntry R nu))
    (hInc : incoming.Holds C (registry incoming.vk))
    (hBank : ∀ e ∈ bank, e.vk = incoming.vk →
      e.activeClaim.Holds C (registry e.vk) ∧
      roundMsgs = (proveHoloFoldFs C fs e.vk (registry e.vk) e.activeClaim incoming).1) :
    UpsertFsCoinsGood C dom fs registry incoming roundMsgs bank := by
  intro e he hVk
  obtain ⟨hAct, hMsgs⟩ := hBank e he hVk
  have hInc' : incoming.Holds C (registry e.vk) := by rw [hVk]; exact hInc
  dsimp only
  refine ⟨?_, fun _ => ⟨hAct, hInc'⟩⟩
  rw [hMsgs]
  have hValid : ∀ rcl ∈ [(C.one, e.activeClaim), (fs.holoRho e.activeClaim incoming, incoming)],
      rcl.2.vk = e.vk → rcl.2.Holds C (registry e.vk) := by
    intro rcl hm _
    rcases List.mem_cons.mp hm with rfl | h1
    · exact hAct
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact hInc'
      · cases h2
  exact buildFsTranscript_honest_noRbrRoundFlip C fs e.activeClaim incoming
    (fs.holoRho e.activeClaim incoming) (flattenHoloMatrix (registry e.vk))
    (holoBatchEqWeight C e.vk [(C.one, e.activeClaim), (fs.holoRho e.activeClaim incoming, incoming)])
    (holoBatchTarget C e.vk [(C.one, e.activeClaim), (fs.holoRho e.activeClaim incoming, incoming)])
    (nu + nu) [] (by rw [List.length_nil, Nat.zero_add]; exact Nat.le_refl _)
    (by rw [residual]; exact holoBatchTarget_eq_productSum C e.vk (registry e.vk) _ hValid)
    (noRbrRoundFlip_nil _)

private theorem upsertHoloAccBank_converse_sound {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (dom : Cancel C) (fs : HoloFsOracle R nu)
    (registry : Hash256 → (Fin nu → Bool) → (Fin nu → Bool) → R)
    (incoming : HoloStructureClaim R nu) (roundMsgs : List (R × R)) (gamma' : R) :
    (bank bank' : List (HoloAccEntry R nu)) →
    (∀ e ∈ bank, e.activeClaim.vk = e.vk) →
    upsertHoloAccBank C fs incoming roundMsgs gamma' bank = some bank' →
    UpsertFsCoinsGood C dom fs registry incoming roundMsgs bank →
    (∀ e' ∈ bank', e'.activeClaim.Holds C (registry e'.vk)) →
    (∀ e ∈ bank, e.activeClaim.Holds C (registry e.vk)) ∧
    incoming.Holds C (registry incoming.vk)
  | [], bank', _, hUp, _, hPost => by
    dsimp only [upsertHoloAccBank] at hUp
    split at hUp
    · injection hUp with hEq
      subst hEq
      exact ⟨(fun _ h => by cases h), hPost _ (.head _)⟩
    · cases hUp
  | entry :: rest, bank', hVkInv, hUp, hGood, hPost => by
    dsimp only [upsertHoloAccBank] at hUp
    cases hMatch : hash256EqB entry.vk incoming.vk with
    | true =>
      rw [hMatch] at hUp
      simp only [↓reduceIte] at hUp
      have hEqVk : entry.vk = incoming.vk := (hash256EqB_eq_true_iff _ _).mp hMatch
      let rho := fs.holoRho entry.activeClaim incoming
      let tr := buildFsTranscript fs entry.activeClaim incoming rho [] roundMsgs
      cases hFold : foldHoloStructureClaims C entry.vk
          [(C.one, entry.activeClaim), (rho, incoming)] tr gamma' with
      | none => rw [hFold] at hUp; cases hUp
      | some folded =>
        rw [hFold] at hUp
        injection hUp with hEq
        subst hEq
        have hOutHolds : folded.claim.Holds C (registry entry.vk) := hPost _ (.head _)
        obtain ⟨hNoFlip, hGoodRho⟩ := hGood entry (.head _) hEqVk
        have hConv := foldHoloStructureClaims_converse_sound C dom entry.vk (registry entry.vk)
          [(C.one, entry.activeClaim), (rho, incoming)] tr gamma' folded hFold hOutHolds
        obtain ⟨hEntryHolds, hIncHolds⟩ :=
          hConv.2.2.2.2 entry.activeClaim incoming rho rfl
            (hVkInv entry (.head _)) hEqVk.symm hNoFlip hGoodRho
        refine ⟨?_, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | hTl
          · exact hEntryHolds
          · exact hPost e (.tail _ hTl)
        · rw [← hEqVk]
          exact hIncHolds
    | false =>
      rw [hMatch] at hUp
      simp only [Bool.false_eq_true, ↓reduceIte] at hUp
      obtain ⟨rest', hRecUp, hBankEq⟩ := Option.map_eq_some_iff.mp hUp
      subst hBankEq
      obtain ⟨hRestHolds, hIncHolds⟩ :=
        upsertHoloAccBank_converse_sound C dom fs registry incoming roundMsgs gamma' rest rest'
          (fun e he => hVkInv e (.tail _ he)) hRecUp
          (fun e he => hGood e (.tail _ he))
          (fun e' he' => hPost e' (.tail _ he'))
      refine ⟨?_, hIncHolds⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | hTl
      · exact hPost _ (.head _)
      · exact hRestHolds e hTl

/-- **Converse Soundness of `stepHoloAccOp` + Root Decider (`stepHoloAccOp_converse_sound`):**
Whenever a `.foldHolo` step from a valid bank `s` advances `s` to `s'` (was not rejected!) and
`verifyHoloBankAtRoot C registry s'.holoBank = true` passes at `.decideRoot`:
1. `outer.wordRoot = holo.vk`, `outer.gbfStructTarget = holo.gamma`, and `structWit = holo.gamma`
   (unlinked claims can **never** enter `pendingHolo` or `decidedHolo`!);
2. Provided the verifier's Fiat–Shamir oracle challenges avoid the bounded RBR bad-coin sets
   (`UpsertFsCoinsGood`: `≤ 4 * nu` sumcheck coins + `≤ 1` `rho` coin), **every prior active claim in
   `s.holoBank` AND the newly folded `holo` satisfy `Holds C (registry holo.vk)`** (and therefore
   `mle2 C (registry outer.wordRoot) holo.alpha holo.beta = outer.gbfStructTarget`)! -/
theorem stepHoloAccOp_converse_sound {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (dom : Cancel C) (fs : HoloFsOracle R nu)
    (registry : Hash256 → (Fin nu → Bool) → (Fin nu → Bool) → R)
    (s : HoloDeferredAccState R nu)
    (outer : OuterAccClaim R) (u v : R)
    (holo : HoloStructureClaim R nu) (roundMsgs : List (R × R)) (gamma' : R)
    (hVkInv : ∀ e ∈ s.holoBank, e.activeClaim.vk = e.vk)
    (hAccepted :
      (stepHoloAccOp C fs registry s (.foldHolo outer u v holo roundMsgs gamma')).pendingHolo ≠
        s.pendingHolo)
    (hDecideOk :
      verifyHoloBankAtRoot C registry
        (stepHoloAccOp C fs registry s (.foldHolo outer u v holo roundMsgs gamma')).holoBank = true)
    (hFsGood : UpsertFsCoinsGood C dom fs registry holo roundMsgs s.holoBank) :
    outer.wordRoot = holo.vk ∧
    outer.gbfStructTarget = holo.gamma ∧
    v = holo.gamma ∧
    (∀ e ∈ s.holoBank, e.activeClaim.Holds C (registry e.vk)) ∧
    holo.Holds C (registry holo.vk) ∧
    mle2 C (registry outer.wordRoot) holo.alpha holo.beta = outer.gbfStructTarget := by
  dsimp only [stepHoloAccOp] at hAccepted hDecideOk
  cases hLink : checkHoloClaimLinked outer v holo with
  | false =>
    rw [hLink] at hAccepted
    exact False.elim (hAccepted rfl)
  | true =>
    rw [ite_eq_left hLink] at hAccepted hDecideOk
    let γ := fs.outerChal s.base.foldAcc.phaseCount outer holo
    cases hBase : foldAccStep C .localProver s.base.foldAcc (outer.toFoldPayload C γ [] none) with
    | none =>
      rw [hBase] at hAccepted
      exact False.elim (hAccepted rfl)
    | some nextFoldAcc =>
      rw [hBase] at hAccepted hDecideOk
      cases hUp : upsertHoloAccBank C fs holo roundMsgs gamma' s.holoBank with
      | none =>
        rw [hUp] at hAccepted
        exact False.elim (hAccepted rfl)
      | some nextBank =>
        rw [hUp] at hDecideOk
        dsimp only at hDecideOk
        have hPostHolds : ∀ e' ∈ nextBank, e'.activeClaim.Holds C (registry e'.vk) := by
          intro e' he'
          exact of_decide_eq_true (List.all_eq_true.mp hDecideOk e' he')
        obtain ⟨hBankHolds, hHoloHolds⟩ :=
          upsertHoloAccBank_converse_sound C dom fs registry holo roundMsgs gamma'
            s.holoBank nextBank hVkInv hUp hFsGood hPostHolds
        obtain ⟨⟨hVkEq, hTargetEq⟩, hStruct⟩ := (checkHoloClaimLinked_iff _ _ _).mp hLink
        refine ⟨hVkEq, hTargetEq, hStruct, hBankHolds, hHoloHolds, ?_⟩
        rw [hVkEq, hTargetEq]
        exact hHoloHolds

/-- What the root decider does with a false claim. If a `.foldHolo` step was accepted on a clean
transcript and either the incoming claim or some claim already in the bank is false of the
registry, then the bank it leaves fails `verifyHoloBankAtRoot`. -/
theorem stepHoloAccOp_false_claim_rejected_at_root {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (dom : Cancel C) (fs : HoloFsOracle R nu)
    (registry : Hash256 → (Fin nu → Bool) → (Fin nu → Bool) → R)
    (s : HoloDeferredAccState R nu)
    (outer : OuterAccClaim R) (u v : R)
    (holo : HoloStructureClaim R nu) (roundMsgs : List (R × R)) (gamma' : R)
    (hVkInv : ∀ e ∈ s.holoBank, e.activeClaim.vk = e.vk)
    (hAccepted :
      (stepHoloAccOp C fs registry s (.foldHolo outer u v holo roundMsgs gamma')).pendingHolo ≠
        s.pendingHolo)
    (hFsGood : UpsertFsCoinsGood C dom fs registry holo roundMsgs s.holoBank)
    (hFalse : ¬ holo.Holds C (registry holo.vk) ∨
      ∃ e ∈ s.holoBank, ¬ e.activeClaim.Holds C (registry e.vk)) :
    verifyHoloBankAtRoot C registry
      (stepHoloAccOp C fs registry s (.foldHolo outer u v holo roundMsgs gamma')).holoBank = false := by
  cases hV : verifyHoloBankAtRoot C registry
      (stepHoloAccOp C fs registry s (.foldHolo outer u v holo roundMsgs gamma')).holoBank with
  | false => rfl
  | true =>
    have hConv := stepHoloAccOp_converse_sound C dom fs registry s outer u v holo roundMsgs gamma'
      hVkInv hAccepted hV hFsGood
    rcases hFalse with hHolo | ⟨e, he, hE⟩
    · exact absurd hConv.2.2.2.2.1 hHolo
    · exact absurd (hConv.2.2.2.1 e he) hE

private theorem stepHoloAccOp_decideRoot_accept {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (fs : HoloFsOracle R nu)
    (registry : Hash256 → (Fin nu → Bool) → (Fin nu → Bool) → R)
    (s : HoloDeferredAccState R nu)
    (hBaseOk : deciderChecksPass C s.base = true)
    (hHoloOk : verifyHoloBankAtRoot C registry s.holoBank = true) :
    let sEnd := stepHoloAccOp C fs registry s .decideRoot
    sEnd.holoMatrixOpenings = s.holoMatrixOpenings + s.holoBank.length ∧
    sEnd.decidedHolo = s.decidedHolo ++ s.pendingHolo.reverse ∧
    sEnd.base.decided = s.base.decided ++ s.base.pending.reverse.map Prod.snd := by
  dsimp only [stepHoloAccOp]
  rw [hBaseOk, hHoloOk]
  dsimp only [Bool.and_self, ↓reduceIte, stepAccOp]
  rw [hBaseOk]
  exact ⟨rfl, rfl, rfl⟩

/-- A successful bank update and a linked claim advance the base by the very
same transparent fold. Prove the transition before specializing the oracle. -/
private theorem stepHoloAccOp_of_upsert {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (fs : HoloFsOracle R nu)
    (registry : Hash256 → (Fin nu → Bool) → (Fin nu → Bool) → R)
    (s : HoloDeferredAccState R nu) (oc : OuterAccClaim R) (hc : HoloStructureClaim R nu)
    (msgs : List (R × R)) (gamma' : R) (bank : List (HoloAccEntry R nu))
    (hVk : oc.wordRoot = hc.vk) (hTarget : oc.gbfStructTarget = hc.gamma)
    (hSort : StrictlySortedRamSlots s.base.foldAcc.ramBoundary = true)
    (hUp : upsertHoloAccBank C fs hc msgs gamma' s.holoBank = some bank) :
    stepHoloAccOp C fs registry s
      (.foldHolo oc oc.evalTarget oc.gbfStructTarget hc msgs gamma') =
    { s with
      base := stepAccOp C s.base
        (.fold (fs.outerChal s.base.foldAcc.phaseCount oc hc) oc oc.evalTarget oc.gbfStructTarget [] none)
      holoBank := bank
      pendingHolo := hc :: s.pendingHolo } := by
  have hLink := (checkHoloClaimLinked_iff oc oc.gbfStructTarget hc).mpr ⟨⟨hVk, hTarget⟩, hTarget⟩
  simp only [stepHoloAccOp, hLink, ↓reduceIte, hUp, stepAccOp]
  cases hStep : foldAccStep C .localProver s.base.foldAcc
      (oc.toFoldPayload C (fs.outerChal s.base.foldAcc.phaseCount oc hc) [] none) with
  | some _ => rfl
  | none =>
    have hMerge : mergeSparseRamSlots s.base.foldAcc.ramBoundary [] =
        some s.base.foldAcc.ramBoundary := by cases s.base.foldAcc.ramBoundary <;> rfl
    have hBoth : (StrictlySortedRamSlots s.base.foldAcc.ramBoundary &&
        StrictlySortedRamSlots []) = true := by rw [hSort]; rfl
    unfold foldAccStep OuterAccClaim.toFoldPayload at hStep
    rw [ite_eq_left hBoth, hMerge] at hStep
    cases hStep

private theorem upsertHoloAccBank_fresh {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (fs : HoloFsOracle R nu) (hc : HoloStructureClaim R nu) :
    upsertHoloAccBank C fs hc [] hc.gamma [] = some [⟨hc.vk, hc, 1⟩] := by
  rw [upsertHoloAccBank, decide_eq_true (rfl : hc.gamma = hc.gamma)]
  rfl

private theorem upsertHoloAccBank_pair {R : Type} [DecidableEq R] {nu : Nat}
    (C : CommRingModel R) (fs : HoloFsOracle R nu) (a b : HoloStructureClaim R nu)
    (msgs : List (R × R)) (gamma' : R) (out : FoldedHoloClaim R nu) (hVk : a.vk = b.vk)
    (hFold : foldHoloStructureClaims C a.vk [(C.one, a), (fs.holoRho a b, b)]
      (buildFsTranscript fs a b (fs.holoRho a b) [] msgs) gamma' = some out) :
    upsertHoloAccBank C fs b msgs gamma' [⟨a.vk, a, 1⟩] = some [⟨a.vk, out.claim, 2⟩] := by
  simp only [upsertHoloAccBank, (hash256EqB_eq_true_iff _ _).mpr hVk, ↓reduceIte, hFold]

private theorem deciderChecksPass_initial_batch {R : Type} [DecidableEq R]
    (C : CommRingModel R) (batch : List (R × OuterAccClaim R)) :
    deciderChecksPass C (runAccOps C (mkInitialAccRealizationPoint C []).1
      (buildBatchFoldOps batch)) = true := by
  have h := batchFoldOps_zero_deciderCost C batch (mkInitialAccRealizationPoint C []).1 rfl rfl rfl
  unfold deciderChecksPass
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true h.2.2.2.2.2.2.2, ?_⟩
  rw [h.2.2.2.2.2.1]
  rfl

/-- Domain-separated Keccak-f[1600] (`defaultCompress256`) Fiat–Shamir oracle on `GF192Word`:
absorbs circuit `vk`, claim evaluations, and prover round messages `(c₀, c₂)` with zero
prover-controlled challenge degrees of freedom. -/
@[expose] def gf192KeccakHoloFsOracle {nu : Nat} : HoloFsOracle GF192Word nu where
  outerChal phaseIdx outer holo :=
    let h := defaultCompress256 outer.wordRoot
      ⟨UInt64.ofNat phaseIdx ^^^ outer.evalTarget.w0, outer.evalTarget.w1,
       outer.evalTarget.w2, holo.gamma.w0⟩
    ⟨h.w0 ||| 1, h.w1, h.w2⟩
  holoRho active incoming :=
    let h := defaultCompress256 active.vk
      ⟨active.gamma.w0 ^^^ incoming.gamma.w0,
       active.gamma.w1 ^^^ incoming.gamma.w1,
       active.gamma.w2 ^^^ incoming.gamma.w2,
       0x484f4c4f5f52484f⟩
    ⟨h.w0 ||| 2, h.w1 ^^^ 1, h.w2⟩
  roundChal active incoming rho pref msg :=
    let h₁ := defaultCompress256 active.vk
      ⟨rho.w0 ^^^ UInt64.ofNat pref.length, rho.w1, rho.w2, incoming.gamma.w0⟩
    let h₂ := defaultCompress256 h₁
      ⟨msg.1.w0 ^^^ msg.2.w0, msg.1.w1 ^^^ msg.2.w1, msg.1.w2 ^^^ msg.2.w2, msg.2.w0⟩
    ⟨h₂.w0 ||| 1, h₂.w1, h₂.w2⟩

/-- Domain-separated Keccak-f[1600] (`defaultCompress256`) Fiat–Shamir oracle on `GF256Word`. -/
@[expose] def gf256KeccakHoloFsOracle {nu : Nat} : HoloFsOracle GF256Word nu where
  outerChal phaseIdx outer holo :=
    let h := defaultCompress256 outer.wordRoot
      ⟨UInt64.ofNat phaseIdx ^^^ outer.evalTarget.w0, outer.evalTarget.w1,
       outer.evalTarget.w2, outer.evalTarget.w3 ^^^ holo.gamma.w0⟩
    ⟨h.w0 ||| 1, h.w1, h.w2, h.w3⟩
  holoRho active incoming :=
    let h := defaultCompress256 active.vk
      ⟨active.gamma.w0 ^^^ incoming.gamma.w0,
       active.gamma.w1 ^^^ incoming.gamma.w1,
       active.gamma.w2 ^^^ incoming.gamma.w2,
       active.gamma.w3 ^^^ incoming.gamma.w3 ^^^ 0x484f4c4f5f52484f⟩
    ⟨h.w0 ||| 2, h.w1 ^^^ 1, h.w2, h.w3⟩
  roundChal active incoming rho pref msg :=
    let h₁ := defaultCompress256 active.vk
      ⟨rho.w0 ^^^ UInt64.ofNat pref.length, rho.w1, rho.w2, rho.w3 ^^^ incoming.gamma.w0⟩
    let h₂ := defaultCompress256 h₁
      ⟨msg.1.w0 ^^^ msg.2.w0, msg.1.w1 ^^^ msg.2.w1,
       msg.1.w2 ^^^ msg.2.w2, msg.1.w3 ^^^ msg.2.w3⟩
    ⟨h₂.w0 ||| 1, h₂.w1, h₂.w2, h₂.w3⟩

/-- Closed Gate-4 witness on **`GF192Word`** under `gf192KeccakHoloFsOracle`:
folds $K = 3$ holographic structure claims across 2 distinct circuit keys `vk₁, vk₂` using
Keccak-derived Fiat–Shamir challenges (`0` prover-supplied coins, `holoMatrixOpenings = 0` during
all 3 internal folds, `holoBank.length = 2 < 3`), refuses mismatched-`vk` and unlinked-`gamma`
forgeries, and opens `vk₁` and `vk₂` **once each** (`holoMatrixOpenings = 2`) at `.decideRoot`! -/
theorem holoSkewAcc_gf192_three_step_two_vk_witness :
    let C := gf192RingModel
    let fs : HoloFsOracle GF192Word 1 := gf192KeccakHoloFsOracle
    let vk₁ : Hash256 := ⟨0x101, 0x202, 0x303, 0x404⟩
    let vk₂ : Hash256 := ⟨0x505, 0x606, 0x707, 0x808⟩
    let M₁ : (Fin 1 → Bool) → (Fin 1 → Bool) → GF192Word :=
      fun x y => if x ⟨0, Nat.zero_lt_one⟩ && y ⟨0, Nat.zero_lt_one⟩ then ⟨13, 2, 1⟩ else ⟨3, 0, 0⟩
    let M₂ : (Fin 1 → Bool) → (Fin 1 → Bool) → GF192Word :=
      fun x y => if x ⟨0, Nat.zero_lt_one⟩ || y ⟨0, Nat.zero_lt_one⟩ then ⟨19, 5, 0⟩ else ⟨7, 1, 0⟩
    let reg : Hash256 → (Fin 1 → Bool) → (Fin 1 → Bool) → GF192Word :=
      fun vk => if hash256EqB vk vk₁ then M₁ else M₂
    let pA : Fin 1 → GF192Word := fun _ => ⟨2, 1, 0⟩
    let qA : Fin 1 → GF192Word := fun _ => ⟨5, 0, 1⟩
    let pB : Fin 1 → GF192Word := fun _ => ⟨9, 3, 0⟩
    let qB : Fin 1 → GF192Word := fun _ => ⟨4, 1, 2⟩
    let pC : Fin 1 → GF192Word := fun _ => ⟨6, 0, 1⟩
    let qC : Fin 1 → GF192Word := fun _ => ⟨11, 2, 0⟩
    let hc₁ : HoloStructureClaim GF192Word 1 := ⟨vk₁, pA, qA, mle2 C M₁ pA qA⟩
    let hc₂ : HoloStructureClaim GF192Word 1 := ⟨vk₁, pB, qB, mle2 C M₁ pB qB⟩
    let hc₃ : HoloStructureClaim GF192Word 1 := ⟨vk₂, pC, qC, mle2 C M₂ pC qC⟩
    let (msgs₁₂, g₁₂) := proveHoloFoldFs C fs vk₁ M₁ hc₁ hc₂
    let oc₁ : OuterAccClaim GF192Word := ⟨vk₁, ⟨3, 0, 0⟩, hc₁.gamma, 2⟩
    let oc₂ : OuterAccClaim GF192Word := ⟨vk₁, ⟨5, 1, 0⟩, hc₂.gamma, 2⟩
    let oc₃ : OuterAccClaim GF192Word := ⟨vk₂, ⟨9, 0, 1⟩, hc₃.gamma, 2⟩
    let s₀ : HoloDeferredAccState GF192Word 1 :=
      ⟨(mkInitialAccRealizationPoint C []).1, [], [], [], 0⟩
    let opsFold : List (HoloAccOp GF192Word 1) :=
      [ .foldHolo oc₁ oc₁.evalTarget oc₁.gbfStructTarget hc₁ [] hc₁.gamma,
        .foldHolo oc₂ oc₂.evalTarget oc₂.gbfStructTarget hc₂ msgs₁₂ g₁₂,
        .foldHolo oc₃ oc₃.evalTarget oc₃.gbfStructTarget hc₃ [] hc₃.gamma ]
    let sMid := runHoloAccOps C fs reg s₀ opsFold
    let sEnd := stepHoloAccOp C fs reg sMid .decideRoot
    let badVkOp : HoloAccOp GF192Word 1 :=
      .foldHolo oc₃ oc₃.evalTarget hc₁.gamma hc₁ [] hc₁.gamma
    let badStructOp : HoloAccOp GF192Word 1 :=
      .foldHolo oc₁ oc₁.evalTarget ⟨999, 0, 0⟩ hc₁ [] hc₁.gamma
    stepHoloAccOp C fs reg s₀ badVkOp = s₀ ∧
    stepHoloAccOp C fs reg s₀ badStructOp = s₀ ∧
    sMid.holoMatrixOpenings = 0 ∧
    sMid.holoBank.length = 2 ∧
    DistinctHoloVks sMid.holoBank ∧
    sEnd.holoMatrixOpenings = 2 ∧
    sEnd.decidedHolo = [hc₁, hc₂, hc₃] ∧
    sEnd.base.decided = [oc₁, oc₂, oc₃] ∧
    (holoFold_rbrGhost C Aurora.Exec.Circuit384.gf192_cancel vk₁ M₁
      [(C.one, hc₁), (fs.holoRho hc₁ hc₂, hc₂)]).badCard 0 = 2 := by
  intro C fs vk₁ vk₂ M₁ M₂ reg pA qA pB qB pC qC hc₁ hc₂ hc₃
  let rho₂ := fs.holoRho hc₁ hc₂
  obtain ⟨out12, hEq12, _, _, hHolds12⟩ := proveHoloFoldFs_complete
    C fs vk₁ M₁ hc₁ hc₂ rfl rfl rfl rfl (gf192_ne_zero_of_w0 (by decide +kernel))
  change mle2 C M₁ out12.claim.alpha out12.claim.beta = out12.claim.gamma at hHolds12
  let s₀ : HoloDeferredAccState GF192Word 1 :=
    ⟨(mkInitialAccRealizationPoint C []).1, [], [], [], 0⟩
  let msgs₁₂ := (proveHoloFoldFs C fs vk₁ M₁ hc₁ hc₂).1
  let g₁₂ := (proveHoloFoldFs C fs vk₁ M₁ hc₁ hc₂).2
  let tr₁₂ := buildFsTranscript fs hc₁ hc₂ rho₂ [] msgs₁₂
  change foldHoloStructureClaims C vk₁ [(C.one, hc₁), (rho₂, hc₂)] tr₁₂ g₁₂ = some out12 at hEq12
  let oc₁ : OuterAccClaim GF192Word := ⟨vk₁, ⟨3, 0, 0⟩, hc₁.gamma, 2⟩
  let oc₂ : OuterAccClaim GF192Word := ⟨vk₁, ⟨5, 1, 0⟩, hc₂.gamma, 2⟩
  let oc₃ : OuterAccClaim GF192Word := ⟨vk₂, ⟨9, 0, 1⟩, hc₃.gamma, 2⟩
  let op₁ : HoloAccOp GF192Word 1 := .foldHolo oc₁ oc₁.evalTarget oc₁.gbfStructTarget hc₁ [] hc₁.gamma
  let op₂ : HoloAccOp GF192Word 1 := .foldHolo oc₂ oc₂.evalTarget oc₂.gbfStructTarget hc₂ msgs₁₂ g₁₂
  let op₃ : HoloAccOp GF192Word 1 := .foldHolo oc₃ oc₃.evalTarget oc₃.gbfStructTarget hc₃ [] hc₃.gamma
  let opsFold : List (HoloAccOp GF192Word 1) := [op₁, op₂, op₃]
  have hBadVk := stepHoloAccOp_mismatched_vk_refused C fs reg s₀ oc₃ oc₃.evalTarget hc₁.gamma hc₁ [] hc₁.gamma
    (by intro h; exact absurd (congrArg Hash256.w0 h) (by decide))
  have hBadStruct := stepHoloAccOp_unlinked_struct_refused C fs reg s₀ oc₁ oc₁.evalTarget ⟨999, 0, 0⟩ hc₁ [] hc₁.gamma
    (Or.inr (by intro h; exact absurd (congrArg GF192Word.w0 h) (by decide)))
  have hZeroOpen := holoAcc_internal_folds_zero_openings C fs reg opsFold
    (fun op hm => by
      rcases List.mem_cons.mp hm with rfl | h1
      · trivial
      · rcases List.mem_cons.mp h1 with rfl | h2
        · trivial
        · rcases List.mem_cons.mp h2 with rfl | h3
          · trivial
          · cases h3)
    s₀ rfl (fun _ h => by cases h) List.Forall₂.nil
  have hVk1Self : hash256EqB vk₁ vk₁ = true := (hash256EqB_eq_true_iff _ _).mpr rfl
  have hVk12Ne : hash256EqB vk₁ vk₂ = false := by decide
  let γ₁ := fs.outerChal 0 oc₁ hc₁
  let b₁ := stepAccOp C s₀.base (.fold γ₁ oc₁ oc₁.evalTarget oc₁.gbfStructTarget [] none)
  let s₁ := stepHoloAccOp C fs reg s₀ op₁
  have hs₁ : s₁ = ⟨b₁, [⟨vk₁, hc₁, 1⟩], [hc₁], [], 0⟩ := by
    exact stepHoloAccOp_of_upsert C fs reg s₀ oc₁ hc₁ [] hc₁.gamma
      [⟨vk₁, hc₁, 1⟩] rfl rfl rfl (upsertHoloAccBank_fresh C fs hc₁)
  let γ₂ := fs.outerChal 1 oc₂ hc₂
  let b₂ := stepAccOp C b₁ (.fold γ₂ oc₂ oc₂.evalTarget oc₂.gbfStructTarget [] none)
  let s₂ := stepHoloAccOp C fs reg s₁ op₂
  have hs₂ : s₂ = ⟨b₂, [⟨vk₁, out12.claim, 2⟩], [hc₂, hc₁], [], 0⟩ := by
    change stepHoloAccOp C fs reg s₁ op₂ = _
    rw [hs₁]
    exact stepHoloAccOp_of_upsert C fs reg ⟨b₁, [⟨vk₁, hc₁, 1⟩], [hc₁], [], 0⟩
      oc₂ hc₂ msgs₁₂ g₁₂ [⟨vk₁, out12.claim, 2⟩] rfl rfl rfl
      (upsertHoloAccBank_pair C fs hc₁ hc₂ msgs₁₂ g₁₂ out12 rfl hEq12)
  let γ₃ := fs.outerChal 2 oc₃ hc₃
  let b₃ := stepAccOp C b₂ (.fold γ₃ oc₃ oc₃.evalTarget oc₃.gbfStructTarget [] none)
  let sMid := runHoloAccOps C fs reg s₀ opsFold
  have hsMid : sMid = ⟨b₃, [⟨vk₁, out12.claim, 2⟩, ⟨vk₂, hc₃, 1⟩], [hc₃, hc₂, hc₁], [], 0⟩ := by
    change stepHoloAccOp C fs reg s₂ op₃ = _
    rw [hs₂]
    refine stepHoloAccOp_of_upsert C fs reg ⟨b₂, [⟨vk₁, out12.claim, 2⟩], [hc₂, hc₁], [], 0⟩
      oc₃ hc₃ [] hc₃.gamma [⟨vk₁, out12.claim, 2⟩, ⟨vk₂, hc₃, 1⟩] rfl rfl rfl ?_
    change upsertHoloAccBank C fs hc₃ [] hc₃.gamma [⟨vk₁, out12.claim, 2⟩] = _
    have hDiff : hash256EqB vk₁ hc₃.vk = false := hVk12Ne
    rw [upsertHoloAccBank, ite_eq_right (Bool.eq_false_iff.mp hDiff),
      upsertHoloAccBank_fresh]
    rfl
  have hBaseOk : deciderChecksPass C sMid.base = true := by
    rw [hsMid]
    exact deciderChecksPass_initial_batch C [(γ₁, oc₁), (γ₂, oc₂), (γ₃, oc₃)]
  have hHoloOk : verifyHoloBankAtRoot C reg sMid.holoBank = true := by
    rw [hsMid]
    unfold verifyHoloBankAtRoot
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    have hReg1 : reg vk₁ = M₁ := by dsimp only [reg]; rw [hVk1Self]; rfl
    have hVk21 : hash256EqB vk₂ vk₁ = false := by decide
    have hReg2 : reg vk₂ = M₂ := by dsimp only [reg]; rw [hVk21]; rfl
    rw [hReg1, hReg2, decide_eq_true hHolds12, decide_eq_true (rfl : mle2 C M₂ pC qC = hc₃.gamma)]
    rfl
  have hAcc := stepHoloAccOp_decideRoot_accept C fs reg sMid hBaseOk hHoloOk
  change stepHoloAccOp C fs reg s₀ _ = s₀ ∧ stepHoloAccOp C fs reg s₀ _ = s₀ ∧
    sMid.holoMatrixOpenings = 0 ∧ sMid.holoBank.length = 2 ∧ DistinctHoloVks sMid.holoBank ∧
    (stepHoloAccOp C fs reg sMid .decideRoot).holoMatrixOpenings = 2 ∧
    (stepHoloAccOp C fs reg sMid .decideRoot).decidedHolo = [hc₁, hc₂, hc₃] ∧
    (stepHoloAccOp C fs reg sMid .decideRoot).base.decided = [oc₁, oc₂, oc₃] ∧ _
  refine ⟨hBadVk, hBadStruct, hZeroOpen.1, by rw [hsMid]; rfl, hZeroOpen.2.2.1, ?_, ?_, ?_, rfl⟩
  · rw [hAcc.1, hsMid]; rfl
  · rw [hAcc.2.1, hsMid]; rfl
  · rw [hAcc.2.2, hsMid]; rfl

/-- Closed Gate-4 witness on **`GF256Word`** under `gf256KeccakHoloFsOracle`:
folds 2 holographic structure claims on `vk` via `upsertHoloAccBank` (`0` matrix openings,
`0` prover-chosen challenges) and verifies `verifyHoloBankAtRoot` at `.decideRoot` with `1`
matrix opening! -/
theorem holoSkewAcc_gf256_witness :
    let C := gf256RingModel
    let fs : HoloFsOracle GF256Word 1 := gf256KeccakHoloFsOracle
    let vk : Hash256 := ⟨0x909, 0xa0a, 0xb0b, 0xc0c⟩
    let M : (Fin 1 → Bool) → (Fin 1 → Bool) → GF256Word :=
      fun x y => if x ⟨0, Nat.zero_lt_one⟩ && y ⟨0, Nat.zero_lt_one⟩ then ⟨21, 4, 2, 1⟩ else ⟨5, 0, 0, 1⟩
    let reg : Hash256 → (Fin 1 → Bool) → (Fin 1 → Bool) → GF256Word := fun _ => M
    let pA : Fin 1 → GF256Word := fun _ => ⟨3, 1, 0, 2⟩
    let qA : Fin 1 → GF256Word := fun _ => ⟨7, 0, 2, 1⟩
    let pB : Fin 1 → GF256Word := fun _ => ⟨11, 2, 1, 0⟩
    let qB : Fin 1 → GF256Word := fun _ => ⟨13, 1, 0, 4⟩
    let hc₁ : HoloStructureClaim GF256Word 1 := ⟨vk, pA, qA, mle2 C M pA qA⟩
    let hc₂ : HoloStructureClaim GF256Word 1 := ⟨vk, pB, qB, mle2 C M pB qB⟩
    let (msgs, g') := proveHoloFoldFs C fs vk M hc₁ hc₂
    let oc₁ : OuterAccClaim GF256Word := ⟨vk, ⟨3, 0, 0, 0⟩, hc₁.gamma, 2⟩
    let oc₂ : OuterAccClaim GF256Word := ⟨vk, ⟨5, 1, 0, 0⟩, hc₂.gamma, 2⟩
    let s₀ : HoloDeferredAccState GF256Word 1 :=
      ⟨(mkInitialAccRealizationPoint C []).1, [], [], [], 0⟩
    let sMid := runHoloAccOps C fs reg s₀
      [ .foldHolo oc₁ oc₁.evalTarget oc₁.gbfStructTarget hc₁ [] hc₁.gamma,
        .foldHolo oc₂ oc₂.evalTarget oc₂.gbfStructTarget hc₂ msgs g' ]
    let sEnd := stepHoloAccOp C fs reg sMid .decideRoot
    sMid.holoMatrixOpenings = 0 ∧
    sMid.holoBank.length = 1 ∧
    sEnd.holoMatrixOpenings = 1 ∧
    sEnd.decidedHolo = [hc₁, hc₂] ∧
    (holoFold_rbrGhost C gf256_cancel vk M [(C.one, hc₁), (fs.holoRho hc₁ hc₂, hc₂)]).badCard 0 = 2 := by
  intro C fs vk M reg pA qA pB qB hc₁ hc₂
  let rho := fs.holoRho hc₁ hc₂
  obtain ⟨out, hEq, _, _, hHolds⟩ := proveHoloFoldFs_complete
    C fs vk M hc₁ hc₂ rfl rfl rfl rfl (gf256_ne_zero_of_w0 (by decide +kernel))
  change mle2 C M out.claim.alpha out.claim.beta = out.claim.gamma at hHolds
  let msgs := (proveHoloFoldFs C fs vk M hc₁ hc₂).1
  let g' := (proveHoloFoldFs C fs vk M hc₁ hc₂).2
  let tr := buildFsTranscript fs hc₁ hc₂ rho [] msgs
  change foldHoloStructureClaims C vk [(C.one, hc₁), (rho, hc₂)] tr g' = some out at hEq
  let oc₁ : OuterAccClaim GF256Word := ⟨vk, ⟨3, 0, 0, 0⟩, hc₁.gamma, 2⟩
  let oc₂ : OuterAccClaim GF256Word := ⟨vk, ⟨5, 1, 0, 0⟩, hc₂.gamma, 2⟩
  let s₀ : HoloDeferredAccState GF256Word 1 :=
    ⟨(mkInitialAccRealizationPoint C []).1, [], [], [], 0⟩
  let op₁ : HoloAccOp GF256Word 1 := .foldHolo oc₁ oc₁.evalTarget oc₁.gbfStructTarget hc₁ [] hc₁.gamma
  let op₂ : HoloAccOp GF256Word 1 := .foldHolo oc₂ oc₂.evalTarget oc₂.gbfStructTarget hc₂ msgs g'
  let γ₁ := fs.outerChal 0 oc₁ hc₁
  let b₁ := stepAccOp C s₀.base (.fold γ₁ oc₁ oc₁.evalTarget oc₁.gbfStructTarget [] none)
  let s₁ := stepHoloAccOp C fs reg s₀ op₁
  have hs₁ : s₁ = ⟨b₁, [⟨vk, hc₁, 1⟩], [hc₁], [], 0⟩ := by
    exact stepHoloAccOp_of_upsert C fs reg s₀ oc₁ hc₁ [] hc₁.gamma
      [⟨vk, hc₁, 1⟩] rfl rfl rfl (upsertHoloAccBank_fresh C fs hc₁)
  let γ₂ := fs.outerChal 1 oc₂ hc₂
  let b₂ := stepAccOp C b₁ (.fold γ₂ oc₂ oc₂.evalTarget oc₂.gbfStructTarget [] none)
  let sMid := runHoloAccOps C fs reg s₀ [op₁, op₂]
  have hsMid : sMid = ⟨b₂, [⟨vk, out.claim, 2⟩], [hc₂, hc₁], [], 0⟩ := by
    change stepHoloAccOp C fs reg s₁ op₂ = _
    rw [hs₁]
    exact stepHoloAccOp_of_upsert C fs reg ⟨b₁, [⟨vk, hc₁, 1⟩], [hc₁], [], 0⟩
      oc₂ hc₂ msgs g' [⟨vk, out.claim, 2⟩] rfl rfl rfl
      (upsertHoloAccBank_pair C fs hc₁ hc₂ msgs g' out rfl hEq)
  have hBaseOk : deciderChecksPass C sMid.base = true := by
    rw [hsMid]
    exact deciderChecksPass_initial_batch C [(γ₁, oc₁), (γ₂, oc₂)]
  have hHoloOk : verifyHoloBankAtRoot C reg sMid.holoBank = true := by
    rw [hsMid]
    unfold verifyHoloBankAtRoot
    simp only [List.all_cons, List.all_nil, Bool.and_true, reg]
    exact decide_eq_true hHolds
  have hAcc := stepHoloAccOp_decideRoot_accept C fs reg sMid hBaseOk hHoloOk
  change sMid.holoMatrixOpenings = 0 ∧ sMid.holoBank.length = 1 ∧
    (stepHoloAccOp C fs reg sMid .decideRoot).holoMatrixOpenings = 1 ∧
    (stepHoloAccOp C fs reg sMid .decideRoot).decidedHolo = [hc₁, hc₂] ∧ _
  refine ⟨by rw [hsMid], by rw [hsMid]; rfl, ?_, ?_, rfl⟩
  · rw [hAcc.1, hsMid]; rfl
  · rw [hAcc.2.1, hsMid]; rfl

/-- A forged incoming claim on `GF192Word` under `gf192KeccakHoloFsOracle`, attacked by sending
the honest prover's round messages for the true matrix against the false batched target. The
Keccak-derived transcript is clean (`UpsertFsCoinsGood` holds with the incoming claim false), so
from any state holding this bank, whatever outer claim, witnesses and terminal evaluation accompany
the step, an accepted step leaves a bank that fails the root check. -/
theorem holoSkewAcc_gf192_forged_claim_rejected_witness :
    let C := gf192RingModel
    let fs : HoloFsOracle GF192Word 1 := gf192KeccakHoloFsOracle
    let vk₁ : Hash256 := ⟨0x101, 0x202, 0x303, 0x404⟩
    let M₁ : (Fin 1 → Bool) → (Fin 1 → Bool) → GF192Word :=
      fun x y => if x ⟨0, Nat.zero_lt_one⟩ && y ⟨0, Nat.zero_lt_one⟩ then ⟨13, 2, 1⟩ else ⟨3, 0, 0⟩
    let reg : Hash256 → (Fin 1 → Bool) → (Fin 1 → Bool) → GF192Word := fun _ => M₁
    let pA : Fin 1 → GF192Word := fun _ => ⟨2, 1, 0⟩
    let qA : Fin 1 → GF192Word := fun _ => ⟨5, 0, 1⟩
    let pB : Fin 1 → GF192Word := fun _ => ⟨9, 3, 0⟩
    let qB : Fin 1 → GF192Word := fun _ => ⟨4, 1, 2⟩
    let hc₁ : HoloStructureClaim GF192Word 1 := ⟨vk₁, pA, qA, mle2 C M₁ pA qA⟩
    let forged : HoloStructureClaim GF192Word 1 := ⟨vk₁, pB, qB, ⟨999, 0, 0⟩⟩
    let bank : List (HoloAccEntry GF192Word 1) := [⟨vk₁, hc₁, 1⟩]
    let msgs := (proveHoloFoldFs C fs vk₁ M₁ hc₁ forged).1
    ¬ forged.Holds C (reg forged.vk) ∧
    UpsertFsCoinsGood C Aurora.Exec.Circuit384.gf192_cancel fs reg forged msgs bank ∧
    ∀ (s : HoloDeferredAccState GF192Word 1) (outer : OuterAccClaim GF192Word)
      (u v gamma' : GF192Word),
      s.holoBank = bank →
      (stepHoloAccOp C fs reg s (.foldHolo outer u v forged msgs gamma')).pendingHolo ≠
        s.pendingHolo →
      verifyHoloBankAtRoot C reg
        (stepHoloAccOp C fs reg s (.foldHolo outer u v forged msgs gamma')).holoBank = false := by
  intro C fs vk₁ M₁ reg pA qA pB qB hc₁ forged bank msgs
  have hFalse : ¬ forged.Holds C (reg forged.vk) := fun h =>
    absurd ((gf192EqB_eq_true_iff _ _).mpr h) (by decide +kernel)
  have hGood : UpsertFsCoinsGood C Aurora.Exec.Circuit384.gf192_cancel fs reg forged msgs bank := by
    intro e he _
    rcases List.mem_singleton.mp he with rfl
    refine ⟨?_, fun hEq => absurd ((gf192EqB_eq_true_iff _ _).mpr hEq) (by decide +kernel)⟩
    exact noRbrRoundFlip_of_boolScan _
      (fun p => gf192EqB
        (residual C (flattenHoloMatrix M₁)
          (holoBatchEqWeight C vk₁ [(C.one, hc₁), (fs.holoRho hc₁ forged, forged)]) p)
        (claim C (holoBatchTarget C vk₁ [(C.one, hc₁), (fs.holoRho hc₁ forged, forged)]) p))
      (fun _ => gf192EqB_eq_true_iff _ _) _ (by decide +kernel)
  refine ⟨hFalse, hGood, ?_⟩
  intro s outer u v gamma' hBank hAcc
  exact stepHoloAccOp_false_claim_rejected_at_root C Aurora.Exec.Circuit384.gf192_cancel fs reg s
    outer u v forged msgs gamma'
    (by rw [hBank]; intro e he; rcases List.mem_singleton.mp he with rfl; rfl)
    hAcc (by rw [hBank]; exact hGood) (Or.inl hFalse)

end HoloSkewAcc

end Aurora.Proof.SkewPresBridge

end
