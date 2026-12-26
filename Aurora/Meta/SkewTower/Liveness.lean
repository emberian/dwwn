module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.SkewTower.Compose

/-!
# `Aurora.Meta.SkewTower.Liveness` — Bounded/Uniform Liveness, Running Preservation, Halted Soundness, & Zero-Rollback Partial-Implementation Stitching (`stitchSkew`)

Constructive liveness, progress preservation, halting soundness, and partial-implementation
continuation handover on top of `Aurora.Meta.SkewTower.Compose`:

1. **Bounded, Uniform, & Productive Liveness (`Towers.Liveness.Bounds` & `Towers.Skew.Liveness`)**:
   - `BoundedLiveness` and `UniformLiveness` compose across `U.stack L up down` without any extra
     slack hypotheses (`stackBoundedLiveness`, `stackUniformLiveness`), alongside productive
     `Liveness` (`stackBoundedOverLive`, `stackUniformOverLive`, `stepBoundToLive`).
2. **Running Preservation & Halted Soundness (`Towers.Skew.Progress`)**:
   - `RunningPreservationWhen` and `RunningPreservation` compose via `runningPreservationCompose`
     using `L.Observability`, `L.Realizability`, and `companionCompanion`;
   - `HaltedSoundness`, `haltedSound`, and `progressRealizability_to_haltedSoundness` prove that
     even when concrete execution halts between crossing points, observation recovery slack can
     only stutter and implies an abstract halt.
3. **Monotonic Partial-Implementation Stitching (`stitchSkew` & `stitchPartialSkewImpl`)**:
   - The baseline resumes at the recovered abstract state. The handover is an identity
     even if its additional admissibility test permits other transitions. For bounded
     observers the two recovery costs add. An additive reference observation measures
     the complete execution, including any effects during baseline recovery.
   - `stitchPartialSkewImpl` unites a partial fast tier `I_fast` (lacking global `Realizability`)
     with a complete baseline tier `I_base` into one `SkewImpl` enjoying both global
     `Observability` and global `Realizability`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.match.sparseCases false

namespace Aurora.Meta.SkewTower

/-! ## 1. Productive, Bounded, & Uniform Liveness (`Towers.Liveness`) -/

/-- A family of acceptable finite prefixes starting from `x : C.State`. -/
abbrev AcceptablePrefixes (C : CompCat) (x : C.State) : Type 1 :=
  ∀ {y : C.State}, C.Hom x y → Type

/-- Prefix closure: `g` extends via slack `e` to a member `f = g ≫ e` of `T`. -/
structure PrefixOf (C : CompCat) {x : C.State} (T : AcceptablePrefixes C x)
    {y : C.State} (g : C.Hom x y) : Type where
  boundEnd : C.State
  fullRun  : C.Hom x boundEnd
  remSlack : C.Hom y boundEnd
  inFamily : T fullRun
  factorEq : fullRun = C.comp g remSlack

/-- Productivity of `T`: every prefix in `T` admits a further `step`-satisfying extension in `T`. -/
def Productive (C : CompCat) {x : C.State} (step : Test C)
    (T : AcceptablePrefixes C x) : Type :=
  ∀ {y : C.State} (f : C.Hom x y), T f →
    Σ (z : C.State) (g : C.Hom y z), step g × T (C.comp f g)

/-- Constructive accomplishment of an abstract progress predicate `P` from bridge state `x`. -/
structure Accomplishment {A C : CompCat} (B : Bridge A C) (P : Progress A)
    (x : B.B.State) (T : AcceptablePrefixes C (B.concreteState x)) : Type where
  endpoint   : B.B.State
  bridgeRun  : B.B.Hom x endpoint
  inFamily   : T (B.concreteHom bridgeRun)
  progressed : P.isProgress (B.abstractHom bridgeRun)

/-- Constructive liveness of `I : SkewImpl A C`: every productive `Q`-family from a realization
point contains a prefix accomplishing `P`. -/
def Liveness {A C : CompCat} (I : SkewImpl A C) (P : Progress A) (Q : Progress C) : Type 1 :=
  ∀ (r : I.RealizationPoint) (T : AcceptablePrefixes C (I.rConcreteState r)),
    T (C.id (I.rConcreteState r)) →
    Productive C (fun g => PLift (Q.isProgress g)) T →
    Accomplishment I.bridge P (I.realizeAt r) (PrefixOf C T)

/-- Constructive bounded accomplishment: once a concrete run `f` from `realizeAt r` makes
`Q`-progress, a bridge run `bridgeRun` accounts for a prefix of `f` (`f = concreteHom bridgeRun ≫ remSlack`)
and makes `P`-progress in `A`. -/
structure BoundedAccomplishment {A C : CompCat} (I : SkewImpl A C) (P : Progress A)
    (r : I.RealizationPoint) {z : C.State} (f : C.Hom (I.rConcreteState r) z) : Type where
  endpoint   : I.bridge.B.State
  bridgeRun  : I.bridge.B.Hom (I.realizeAt r) endpoint
  remSlack   : C.Hom (I.bridge.concreteState endpoint) z
  factorEq   : f = C.comp (I.bridge.concreteHom bridgeRun) remSlack
  progressed : P.isProgress (I.bridge.abstractHom bridgeRun)

/-- Bounded liveness: every `Q`-progressing concrete run from a realization point accomplishes `P`. -/
def BoundedLiveness {A C : CompCat} (I : SkewImpl A C)
    (P : Progress A) (Q : Progress C) : Type :=
  ∀ (r : I.RealizationPoint) {z : C.State} (f : C.Hom (I.rConcreteState r) z),
    Q.isProgress f → BoundedAccomplishment I P r f

/-- Uniform liveness: for each indexed abstract progress goal `F n`, supplies a concrete threshold
index `m` such that `G m` suffices for `F n`. -/
def UniformLiveness {A C : CompCat} (I : SkewImpl A C)
    (F : Nat → Progress A) (G : Nat → Progress C) : Type :=
  ∀ (n : Nat), Σ (m : Nat), BoundedLiveness I (F n) (G m)

/-- Single-step bounded liveness implies productive `Liveness` (`Towers.Liveness.Bounds.stepBound→live`). -/
def stepBoundToLive {A C : CompCat} {I : SkewImpl A C}
    {P : Progress A} {Q : Progress C} (live : BoundedLiveness I P Q) :
    Liveness I P Q :=
  fun r T root more =>
    let ⟨z, f, ⟨qf⟩, tfId⟩ := more (C.id (I.rConcreteState r)) root
    have tf : T f := (C.id_comp f) ▸ tfId
    let acc := live r f qf
    { endpoint := acc.endpoint
      bridgeRun := acc.bridgeRun
      inFamily := ⟨z, f, acc.remSlack, tf, acc.factorEq⟩
      progressed := acc.progressed }

section StackLiveness

variable {A M C : CompCat} (U : SkewImpl A M) (L : SkewImpl M C) (up down : Test M)

/-- Lift a lower accomplishment of `Q` across an upper `BoundedLiveness U P Q` bound via
`companionCompanion`, preserving the concrete prefix membership `T` (`Skew/Liveness.agda`: `applyBound`). -/
def applyUpperBound {P : Progress A} {Q : Progress M}
    (hi : BoundedLiveness U P Q)
    (r : (U.stack L up down).RealizationPoint)
    (T : AcceptablePrefixes C ((U.stack L up down).rConcreteState r))
    (loAcc : Accomplishment L.bridge Q (L.realizeAt r.lowerPt) T) :
    Accomplishment (U.stack L up down).bridge P ((U.stack L up down).realizeAt r) T :=
  let midRun := M.comp r.slack (L.bridge.abstractHom loAcc.bridgeRun)
  have midProg : Q.isProgress midRun :=
    Q.trans_left r.slack (L.bridge.abstractHom loAcc.bridgeRun) loAcc.progressed
  let hiAcc := hi r.upperPt midRun midProg
  let cell :=
    (companionCompanion r.slack hiAcc.remSlack
      (U.bridge.concreteHom hiAcc.bridgeRun)
      (L.bridge.abstractHom loAcc.bridgeRun)).ofEq hiAcc.factorEq
  { endpoint := ⟨hiAcc.endpoint, loAcc.endpoint, companion hiAcc.remSlack⟩
    bridgeRun := ⟨hiAcc.bridgeRun, loAcc.bridgeRun, cell⟩
    inFamily := loAcc.inFamily
    progressed := hiAcc.progressed }

/-- `BoundedLiveness` composes across `U.stack L up down` with no extra hypotheses. -/
def stackBoundedLiveness (P : Progress A) (Q : Progress M) (R : Progress C)
    (hi : BoundedLiveness U P Q) (lo : BoundedLiveness L Q R) :
    BoundedLiveness (U.stack L up down) P R :=
  fun r {z} f rf =>
    let loAcc := lo r.lowerPt f rf
    let T : AcceptablePrefixes C ((U.stack L up down).rConcreteState r) :=
      fun {y} k => Σ (s : C.Hom y z), PLift (f = C.comp k s)
    let lifted := applyUpperBound U L up down hi r T
      { endpoint := loAcc.endpoint
        bridgeRun := loAcc.bridgeRun
        inFamily := ⟨loAcc.remSlack, ⟨loAcc.factorEq⟩⟩
        progressed := loAcc.progressed }
    { endpoint := lifted.endpoint
      bridgeRun := lifted.bridgeRun
      remSlack := lifted.inFamily.1
      factorEq := lifted.inFamily.2.down
      progressed := lifted.progressed }

/-- `UniformLiveness` composes across `U.stack L up down` with no extra hypotheses. -/
def stackUniformLiveness
    (F : Nat → Progress A) (G : Nat → Progress M) (H : Nat → Progress C)
    (hi : UniformLiveness U F G) (lo : UniformLiveness L G H) :
    UniformLiveness (U.stack L up down) F H :=
  fun n =>
    let ⟨m, u⟩ := hi n
    let ⟨k, l⟩ := lo m
    ⟨k, stackBoundedLiveness U L up down (F n) (G m) (H k) u l⟩

/-- Upper `BoundedLiveness` over lower productive `Liveness` yields productive `Liveness` of the stack. -/
def stackBoundedOverLive (P : Progress A) (Q : Progress M) (R : Progress C)
    (hi : BoundedLiveness U P Q) (lo : Liveness L Q R) :
    Liveness (U.stack L up down) P R :=
  fun r T root more =>
    applyUpperBound U L up down hi r (PrefixOf C T) (lo r.lowerPt T root more)

/-- Upper `UniformLiveness` over lower family of `Liveness` yields `Liveness` for each abstract goal `F n`. -/
def stackUniformOverLive
    (F : Nat → Progress A) (G : Nat → Progress M) (R : Progress C)
    (hi : UniformLiveness U F G) (lo : ∀ (m : Nat), Liveness L (G m) R) :
    ∀ (n : Nat), Liveness (U.stack L up down) (F n) R :=
  fun n =>
    let ⟨m, bound⟩ := hi n
    stackBoundedOverLive U L up down (F n) (G m) R bound (lo m)

end StackLiveness

/-! ## 2. Running Preservation & Halted Soundness (`Towers.Liveness.Progress` & `Towers.Skew.Progress`) -/

namespace Progress

variable {A : CompCat} (P : Progress A)

/-- If `A` can make progress after `f : x → y`, it was already `Running` at `x`. -/
def runningBefore {x y : A.State} (f : A.Hom x y) (run : P.Running y) : P.Running x :=
  ⟨run.1, A.comp f run.2.1, ⟨P.trans_left f run.2.1 run.2.2.down⟩⟩

/-- Any transition `f : x → y` from a halted state `x` leaves `y` halted. -/
theorem haltedAfter {x y : A.State} (f : A.Hom x y) (stop : P.Halted x) : P.Halted y :=
  fun run => stop (P.runningBefore f run)

end Progress

/-- Every bridge morphism making abstract progress also makes concrete progress. -/
def ProgressPreservation {A C : CompCat} (B : Bridge A C)
    (DA : Progress A) (DC : Progress C) : Prop :=
  ∀ {x y : B.B.State} (u : B.B.Hom x y),
    DA.isProgress (B.abstractHom u) → DC.isProgress (B.concreteHom u)

/-- Any remaining abstract work at bridge state `x` can be realized by an advancing bridge run. -/
def ProgressRealizability {A C : CompCat} (B : Bridge A C) (DA : Progress A) : Type :=
  ∀ (x : B.B.State), DA.Running (B.abstractState x) →
    Σ (y : B.B.State) (u : B.B.Hom x y), PLift (DA.isProgress (B.abstractHom u))

/-- Bridge progress preservation + progress realizability imply concrete halts reflect to abstract halts. -/
theorem haltedAt {A C : CompCat} (B : Bridge A C) (DA : Progress A) (DC : Progress C)
    (preserve : ProgressPreservation B DA DC)
    (advance : ProgressRealizability B DA)
    (x : B.B.State) (stop : DC.Halted (B.concreteState x)) :
    DA.Halted (B.abstractState x) :=
  fun run =>
    let ⟨y, u, ⟨pu⟩⟩ := advance x run
    stop ⟨B.concreteState y, B.concreteHom u, ⟨preserve u pu⟩⟩

/-- Output of `RunningPreservationWhen`: extends a concrete run `f` to a bridge run accomplishing
`D`-progress, and returns a realization point whenever `resume` holds at the abstract endpoint. -/
structure RunningPreservationResult {A C : CompCat} (I : SkewImpl A C) (D : Progress A)
    (resume : A.State → Type) (r : I.RealizationPoint) {z : C.State}
    (f : C.Hom (I.rConcreteState r) z) : Type where
  trip       : Trip I.bridge (fun y => y) (anySlack C) (I.realizeAt r) f
  progressed : D.isProgress (I.bridge.abstractHom trip.bridgeRun)
  canResume  : resume (I.bridge.abstractState trip.target) →
                 Σ (r' : I.RealizationPoint), PLift (I.realizeAt r' = trip.target)

/-- Conditional running preservation (`Towers.Skew.Progress.RunningPreservationWhen`). -/
def RunningPreservationWhen {A C : CompCat} (I : SkewImpl A C) (D : Progress A)
    (resume : A.State → Type) : Type :=
  ∀ (r : I.RealizationPoint), D.Running (I.rAbstractState r) →
    ∀ {z : C.State} (f : C.Hom (I.rConcreteState r) z),
      RunningPreservationResult I D resume r f

/-- Standard running preservation: supplies a realization point whenever further abstract work exists. -/
def RunningPreservation {A C : CompCat} (I : SkewImpl A C) (D : Progress A) : Type :=
  RunningPreservationWhen I D D.Running

/-- Unconditionally returning to `I.realizeAt` satisfies `RunningPreservationWhen` for any `resume`. -/
def returnToRealization {A C : CompCat} {I : SkewImpl A C} {D : Progress A}
    {resume : A.State → Type}
    (keep : ∀ (r : I.RealizationPoint), D.Running (I.rAbstractState r) →
      ∀ {z : C.State} (f : C.Hom (I.rConcreteState r) z),
        Σ (t : Trip I.bridge I.realizeAt (anySlack C) (I.realizeAt r) f),
          PLift (D.isProgress (I.bridge.abstractHom t.bridgeRun))) :
    RunningPreservationWhen I D resume :=
  fun r running {_z} f =>
    let ⟨t, ⟨prog⟩⟩ := keep r running f
    { trip := {
        target := I.realizeAt t.target
        bridgeRun := t.bridgeRun
        slack := t.slack
        slackOk := PUnit.unit
        accountsEq := t.accountsEq
      }
      progressed := prog
      canResume := fun _ => ⟨t.target, ⟨rfl⟩⟩ }

def liftStackRealization {A M C : CompCat}
    (U : SkewImpl A M) (L : SkewImpl M C) (up down : Test M)
    (rL' : L.RealizationPoint) (rU' : U.RealizationPoint)
    {w : U.bridge.B.State} (pEq : U.realizeAt rU' = w)
    (over : M.Hom (U.bridge.concreteState w) (L.rAbstractState rL'))
    (ok : down over) :
    Σ (r' : (U.stack L up down).RealizationPoint),
      PLift ((U.stack L up down).realizeAt r' = ⟨w, L.realizeAt rL', companion over⟩) := by
  subst pEq
  exact ⟨⟨rL', rU', over, ok⟩, ⟨rfl⟩⟩

/-- `RunningPreservationWhen` composes across `U.stack L up down` whenever `L` supports
`Observability` and `Realizability` (`Towers.Skew.Progress.runningPreservationCompose`). -/
def runningPreservationCompose {A M C : CompCat}
    (U : SkewImpl A M) (L : SkewImpl M C) (up down : Test M) (D : Progress A)
    {S : Test C} {resume : A.State → Type}
    (keep : RunningPreservationWhen U D resume)
    (obs : L.Observability S)
    (run : L.Realizability down) :
    RunningPreservationWhen (U.stack L up down) D resume :=
  fun ⟨rL, rU, ul, _⟩ running {_z} f =>
    let tObs := obs rL f
    let resU := keep rU running (M.comp ul (L.bridge.abstractHom tObs.bridgeRun))
    let tReal := run tObs.target resU.trip.slack
    let llComp := L.bridge.B.comp tObs.bridgeRun tReal.bridgeRun
    have h1 : M.comp ul (L.bridge.abstractHom llComp) =
        M.comp ul (M.comp (L.bridge.abstractHom tObs.bridgeRun)
          (M.comp resU.trip.slack tReal.slack)) :=
      congrArg (M.comp ul)
        ((L.bridge.abstractHom_comp tObs.bridgeRun tReal.bridgeRun).trans
          (congrArg (M.comp (L.bridge.abstractHom tObs.bridgeRun)) tReal.accountsEq))
    have h2 : M.comp ul (M.comp (L.bridge.abstractHom tObs.bridgeRun)
          (M.comp resU.trip.slack tReal.slack)) =
        M.comp (M.comp (M.comp ul (L.bridge.abstractHom tObs.bridgeRun)) resU.trip.slack)
          tReal.slack :=
      ((congrArg (M.comp ul)
          (M.assoc (L.bridge.abstractHom tObs.bridgeRun) resU.trip.slack tReal.slack).symm).trans
        (M.assoc ul (M.comp (L.bridge.abstractHom tObs.bridgeRun) resU.trip.slack) tReal.slack).symm).trans
        (congrArg (fun x => M.comp x tReal.slack)
          (M.assoc ul (L.bridge.abstractHom tObs.bridgeRun) resU.trip.slack).symm)
    have hSquare : M.comp ul (L.bridge.abstractHom llComp) =
        M.comp (U.bridge.concreteHom resU.trip.bridgeRun) tReal.slack :=
      h1.trans (h2.trans (congrArg (fun x => M.comp x tReal.slack) resU.trip.accountsEq.symm))
    let cell :=
      (companionCompanion ul tReal.slack
        (U.bridge.concreteHom resU.trip.bridgeRun)
        (L.bridge.abstractHom llComp)).ofEq hSquare
    let endpoint : CommaCospanState U.bridge L.bridge :=
      ⟨resU.trip.target, L.realizeAt tReal.target, companion tReal.slack⟩
    { trip := {
        target := endpoint
        bridgeRun := ⟨resU.trip.bridgeRun, llComp, cell⟩
        slack := C.comp tObs.slack (L.bridge.concreteHom tReal.bridgeRun)
        slackOk := PUnit.unit
        accountsEq :=
          (L.bridge.concreteHom_comp tObs.bridgeRun tReal.bridgeRun).trans
            ((congrArg (fun x => C.comp x (L.bridge.concreteHom tReal.bridgeRun)) tObs.accountsEq).trans
              (C.assoc f tObs.slack (L.bridge.concreteHom tReal.bridgeRun)))
      }
      progressed := resU.progressed
      canResume := fun work =>
        let ⟨rU', ⟨pEq⟩⟩ := resU.canResume work
        liftStackRealization U L up down tReal.target rU' pEq tReal.slack tReal.slackOk }

/-- Soundness witness for an observed concrete halt (`Towers.Skew.Progress.HaltedSoundness`). -/
structure HaltedObservation {A C : CompCat} (I : SkewImpl A C)
    (DA : Progress A) (DC : Progress C) (S : Test C)
    (r : I.RealizationPoint) {z : C.State} (f : C.Hom (I.rConcreteState r) z) : Type where
  trip          : Trip I.bridge I.observeAt S (I.realizeAt r) f
  slackStutters : DC.isStuttering trip.slack
  abstractHalt  : DA.Halted (I.oAbstractState trip.target)

/-- Even when `C` halts between crossing points, `I` reaches an observation point via stuttering
recovery slack and certifies that `A` has halted at that observation point. -/
def HaltedSoundness {A C : CompCat} (I : SkewImpl A C)
    (DA : Progress A) (DC : Progress C) (S : Test C) : Type :=
  ∀ (r : I.RealizationPoint) {z : C.State} (f : C.Hom (I.rConcreteState r) z),
    DC.Halted z → HaltedObservation I DA DC S r f

/-- `Observability` + halting reflection at observation points yield full `HaltedSoundness`. -/
def haltedSound {A C : CompCat} (I : SkewImpl A C)
    (DA : Progress A) (DC : Progress C) {S : Test C}
    (obs : I.Observability S)
    (agree : ∀ (o : I.ObservationPoint), DC.Halted (I.oConcreteState o) → DA.Halted (I.oAbstractState o)) :
    HaltedSoundness I DA DC S :=
  fun r {_z} f stop =>
    let t := obs r f
    { trip := t
      slackStutters := fun hp => stop ⟨I.oConcreteState t.target, t.slack, ⟨hp⟩⟩
      abstractHalt := agree t.target (DC.haltedAfter t.slack stop) }

/-- `Observability` + bridge `ProgressPreservation` + `ProgressRealizability` yield `HaltedSoundness`. -/
def progressRealizability_to_haltedSoundness {A C : CompCat} (I : SkewImpl A C)
    (DA : Progress A) (DC : Progress C) {S : Test C}
    (obs : I.Observability S)
    (preserve : ProgressPreservation I.bridge DA DC)
    (advance : ProgressRealizability I.bridge DA) :
    HaltedSoundness I DA DC S :=
  haltedSound I DA DC obs (fun o => haltedAt I.bridge DA DC preserve advance (I.observeAt o))

/-! ## 3. Monotonic Partial-Implementation Stitching (`stitchSkew` — Zero-Rollback Continuation Handover) -/

/-- A fast observation followed by a baseline execution. The handover must satisfy
both its policy and `NoSlack`. State equality alone would still allow a nontrivial
loop recording extra effects. The total run uses only the prefix and the suffix. -/
structure StitchedRun {A C_fast C_base : CompCat}
    (I_fast : SkewImpl A C_fast) (I_base : SkewImpl A C_base)
    (S_flush : Test C_fast) (S_handover : Test A) (S_base : Test C_base)
    (r_fast : I_fast.RealizationPoint)
    {z_fast : C_fast.State} (f_fast : C_fast.Hom (I_fast.rConcreteState r_fast) z_fast) : Type where
  fastTrip      : Trip I_fast.bridge I_fast.observeAt S_flush (I_fast.realizeAt r_fast) f_fast
  baseAnchor    : Departure I_base.bridge I_base.realizeAt S_handover
                    (I_fast.oAbstractState fastTrip.target)
  anchorExact   : NoSlack A baseAnchor.step
  baseEnd       : C_base.State
  baseRun       : C_base.Hom (I_base.rConcreteState baseAnchor.point) baseEnd
  baseTrip      : Trip I_base.bridge I_base.observeAt S_base
                    (I_base.realizeAt baseAnchor.point) baseRun
  totalAbstract : A.Hom (I_fast.rAbstractState r_fast) (I_base.oAbstractState baseTrip.target)
  totalEq       : totalAbstract =
                    A.comp (I_fast.bridge.abstractHom fastTrip.bridgeRun)
                      (Bridge.transportHom A anchorExact.stateEq.symm rfl
                        (I_base.bridge.abstractHom baseTrip.bridgeRun))

/-- Anchor `a_mid` in `I_base` via `I_base.Realizability S_handover` from an observation point `o_base`. -/
def anchorOfRealizability {A C_base : CompCat}
    (I_base : SkewImpl A C_base) {S_handover : Test A}
    (real_base : I_base.Realizability S_handover)
    (o_base : I_base.ObservationPoint) {a_mid : A.State}
    (req : A.Hom (I_base.oAbstractState o_base) a_mid) :
    Departure I_base.bridge I_base.realizeAt S_handover a_mid :=
  (I_base.realizabilityToReachability real_base) o_base req

def noSlack_eqToHom (A : CompCat) {x y : A.State} (p : x = y) :
    NoSlack A (eqToHom A p) := by
  subst p
  exact ⟨rfl, rfl⟩

/-- Anchor `a_mid` directly at a realization point `r_base` of `I_base` with `noSlack A`. -/
def exactAnchor {A C_base : CompCat}
    (I_base : SkewImpl A C_base) {a_mid : A.State}
    (r_base : I_base.RealizationPoint)
    (hEq : a_mid = I_base.rAbstractState r_base) :
    Departure I_base.bridge I_base.realizeAt (noSlack A) a_mid where
  point := r_base
  step := eqToHom A hEq
  ok := noSlack_eqToHom A hEq

/-- Hand over at the exact observation. A policy admitting overshoot is usable
when the chosen departures still certify that they are identity transitions. -/
def stitchSkew {A C_fast C_base : CompCat}
    (I_fast : SkewImpl A C_fast) (I_base : SkewImpl A C_base)
    {S_flush : Test C_fast} {S_handover : Test A} {S_base : Test C_base}
    (r_fast : I_fast.RealizationPoint)
    {z_fast : C_fast.State} (f_fast : C_fast.Hom (I_fast.rConcreteState r_fast) z_fast)
    (flushFast : ReturnabilityFrom I_fast.bridge I_fast.observeAt S_flush
      (I_fast.realizeAt r_fast))
    (anchorFn : ∀ (o_fast : I_fast.ObservationPoint),
      Departure I_base.bridge I_base.realizeAt S_handover (I_fast.oAbstractState o_fast))
    (anchorExact : ∀ o, NoSlack A (anchorFn o).step)
    (runBaseFn : ∀ (r_base : I_base.RealizationPoint),
      Σ (z_base : C_base.State), C_base.Hom (I_base.rConcreteState r_base) z_base)
    (obsBase : I_base.Observability S_base) :
    StitchedRun I_fast I_base S_flush S_handover S_base r_fast f_fast :=
  let tFast := flushFast f_fast
  let anchor := anchorFn tFast.target
  let ⟨zBase, fBase⟩ := runBaseFn anchor.point
  let tBase := obsBase anchor.point fBase
  let hPrefix := I_fast.bridge.abstractHom tFast.bridgeRun
  let hSuffix := Bridge.transportHom A (anchorExact tFast.target).stateEq.symm rfl
    (I_base.bridge.abstractHom tBase.bridgeRun)
  { fastTrip := tFast
    baseAnchor := anchor
    anchorExact := anchorExact tFast.target
    baseEnd := zBase
    baseRun := fBase
    baseTrip := tBase
    totalAbstract := A.comp hPrefix hSuffix
    totalEq := rfl }

/-- The baseline starts at the recovered abstract state. Transporting its
suffix along `anchorEq` introduces no extra transition. -/
structure DirectStitchedRun {A C_fast C_base : CompCat}
    (I_fast : SkewImpl A C_fast) (I_base : SkewImpl A C_base)
    (S_flush : Test C_fast) (S_base : Test C_base)
    (r_fast : I_fast.RealizationPoint)
    {z_fast : C_fast.State} (f_fast : C_fast.Hom (I_fast.rConcreteState r_fast) z_fast) : Type where
  fastTrip      : Trip I_fast.bridge I_fast.observeAt S_flush (I_fast.realizeAt r_fast) f_fast
  baseStart     : I_base.RealizationPoint
  anchorEq      : I_fast.oAbstractState fastTrip.target = I_base.rAbstractState baseStart
  baseEnd       : C_base.State
  baseRun       : C_base.Hom (I_base.rConcreteState baseStart) baseEnd
  baseTrip      : Trip I_base.bridge I_base.observeAt S_base (I_base.realizeAt baseStart) baseRun
  totalAbstract : A.Hom (I_fast.rAbstractState r_fast) (I_base.oAbstractState baseTrip.target)
  totalEq       : totalAbstract =
                    A.comp (I_fast.bridge.abstractHom fastTrip.bridgeRun)
                      (Bridge.transportHom A anchorEq.symm rfl
                        (I_base.bridge.abstractHom baseTrip.bridgeRun))

theorem comp_eqToHom_eq_transportHom (A : CompCat) {x y z : A.State}
    (p : x = y) (g : A.Hom y z) :
    A.comp (eqToHom A p) g = Bridge.transportHom A p.symm rfl g := by
  subst p
  exact A.id_comp g

namespace StitchedRun

variable {A C_fast C_base : CompCat}
  {I_fast : SkewImpl A C_fast} {I_base : SkewImpl A C_base}
  {S_flush : Test C_fast} {S_handover : Test A} {S_base : Test C_base}
  {r_fast : I_fast.RealizationPoint} {z_fast : C_fast.State}
  {f_fast : C_fast.Hom (I_fast.rConcreteState r_fast) z_fast}
  (res : StitchedRun I_fast I_base S_flush S_handover S_base r_fast f_fast)

/-- Even an unrestricted policy cannot insert a restart when the prefix has
changed the abstract state. -/
theorem no_restart
    (changed : I_fast.oAbstractState res.fastTrip.target ≠ I_fast.rAbstractState r_fast) :
    I_base.rAbstractState res.baseAnchor.point ≠ I_fast.rAbstractState r_fast :=
  fun restart => changed (res.anchorExact.stateEq.trans restart)

/-- Including the recorded departure in the composition cannot change the run,
even in a category with nontrivial endomorphisms. -/
theorem total_with_anchor :
    res.totalAbstract = A.comp (I_fast.bridge.abstractHom res.fastTrip.bridgeRun)
      (A.comp res.baseAnchor.step (I_base.bridge.abstractHom res.baseTrip.bridgeRun)) := by
  have h : eqToHom A res.anchorExact.stateEq = res.baseAnchor.step :=
    res.anchorExact.homEq
  refine res.totalEq.trans (congrArg (A.comp (I_fast.bridge.abstractHom res.fastTrip.bridgeRun)) ?_)
  exact (comp_eqToHom_eq_transportHom A res.anchorExact.stateEq
    (I_base.bridge.abstractHom res.baseTrip.bridgeRun)).symm.trans
      (congrArg (fun k => A.comp k (I_base.bridge.abstractHom res.baseTrip.bridgeRun)) h)

/-- Forget the policy test while preserving both trips and the very same total run. -/
def toDirect : DirectStitchedRun I_fast I_base S_flush S_base r_fast f_fast where
  fastTrip := res.fastTrip
  baseStart := res.baseAnchor.point
  anchorEq := res.anchorExact.stateEq
  baseEnd := res.baseEnd
  baseRun := res.baseRun
  baseTrip := res.baseTrip
  totalAbstract := res.totalAbstract
  totalEq := res.totalEq

end StitchedRun

/-- Stitch at a chosen equal baseline state with the identity departure. -/
def stitchSkewExact {A C_fast C_base : CompCat}
    (I_fast : SkewImpl A C_fast) (I_base : SkewImpl A C_base)
    {S_flush : Test C_fast} {S_base : Test C_base}
    (r_fast : I_fast.RealizationPoint)
    {z_fast : C_fast.State} (f_fast : C_fast.Hom (I_fast.rConcreteState r_fast) z_fast)
    (flushFast : ReturnabilityFrom I_fast.bridge I_fast.observeAt S_flush
      (I_fast.realizeAt r_fast))
    (pickBase : ∀ (o_fast : I_fast.ObservationPoint),
      Σ (r_base : I_base.RealizationPoint),
        PLift (I_fast.oAbstractState o_fast = I_base.rAbstractState r_base))
    (runBaseFn : ∀ (r_base : I_base.RealizationPoint),
      Σ (z_base : C_base.State), C_base.Hom (I_base.rConcreteState r_base) z_base)
    (obsBase : I_base.Observability S_base) :
    DirectStitchedRun I_fast I_base S_flush S_base r_fast f_fast :=
  let anchor (o : I_fast.ObservationPoint) :=
    exactAnchor I_base (pickBase o).1 (pickBase o).2.down
  (stitchSkew I_fast I_base r_fast f_fast flushFast anchor
    (fun o => (anchor o).ok) runBaseFn obsBase).toDirect

/-- Measure the actual total abstract run. A compositional measurement may
record ordered events, including multiple occurrences of the same event. -/
theorem DirectStitchedRun.measure_total {A C_fast C_base : CompCat} {E : Type}
    {I_fast : SkewImpl A C_fast} {I_base : SkewImpl A C_base}
    {S_flush : Test C_fast} {S_base : Test C_base}
    {r_fast : I_fast.RealizationPoint} {z_fast : C_fast.State}
    {f_fast : C_fast.Hom (I_fast.rConcreteState r_fast) z_fast}
    (res : DirectStitchedRun I_fast I_base S_flush S_base r_fast f_fast)
    (measure : ∀ {x y : A.State}, A.Hom x y → E) (join : E → E → E)
    (measure_comp : ∀ {x y z : A.State} (f : A.Hom x y) (g : A.Hom y z),
      measure (A.comp f g) = join (measure f) (measure g)) :
    measure res.totalAbstract =
      join (measure (I_fast.bridge.abstractHom res.fastTrip.bridgeRun))
        (measure (I_base.bridge.abstractHom res.baseTrip.bridgeRun)) := by
  have transport {x x' y : A.State} (h : x = x') (g : A.Hom x y) :
      measure (Bridge.transportHom A h rfl g) = measure g := by
    subst h
    rfl
  refine (congrArg measure res.totalEq).trans ?_
  exact (measure_comp _ _).trans
    (congrArg (join _) (transport res.anchorEq.symm (I_base.bridge.abstractHom res.baseTrip.bridgeRun)))

/-- Quantitative budget theorem for `stitchSkewExact`: when `I_fast` flushes within `B_fast` and
`I_base` observes within `B_base`, total recovery slack across both tiers is bounded by `B_fast + B_base`. -/
theorem stitchSkewExact_budget_sound {A C_fast C_base : CompCat}
    (I_fast : SkewImpl A C_fast) (I_base : SkewImpl A C_base)
    (costFast : ∀ {x y : C_fast.State}, C_fast.Hom x y → Nat)
    (costBase : ∀ {x y : C_base.State}, C_base.Hom x y → Nat)
    (bFast bBase : Nat)
    (r_fast : I_fast.RealizationPoint)
    {z_fast : C_fast.State} (f_fast : C_fast.Hom (I_fast.rConcreteState r_fast) z_fast)
    (res : DirectStitchedRun I_fast I_base (within costFast bFast) (within costBase bBase) r_fast f_fast) :
    costFast res.fastTrip.slack + costBase res.baseTrip.slack ≤ bFast + bBase ∧
    I_fast.bridge.concreteHom res.fastTrip.bridgeRun = C_fast.comp f_fast res.fastTrip.slack ∧
    I_base.bridge.concreteHom res.baseTrip.bridgeRun = C_base.comp res.baseRun res.baseTrip.slack :=
  ⟨Nat.add_le_add res.fastTrip.slackOk.down res.baseTrip.slackOk.down,
   res.fastTrip.accountsEq, res.baseTrip.accountsEq⟩

/-! ### 3.0b `StepObs`-Silent Deterministic Flush Slack (`Towers/TODO.md:38-48`) -/

theorem stepObs_empty_append (o : Aurora.Prelude.StepObs) :
    Aurora.Prelude.StepObs.append Aurora.Prelude.StepObs.empty o = o := by
  cases o
  simp only [Aurora.Prelude.StepObs.append, Aurora.Prelude.StepObs.empty,
    List.nil_append, Nat.zero_add, Bool.false_or]

theorem stepObs_append_empty (o : Aurora.Prelude.StepObs) :
    Aurora.Prelude.StepObs.append o Aurora.Prelude.StepObs.empty = o := by
  cases o
  simp only [Aurora.Prelude.StepObs.append, Aurora.Prelude.StepObs.empty,
    List.append_nil, Nat.add_zero, Bool.or_false]

theorem stepObs_append_assoc (o₁ o₂ o₃ : Aurora.Prelude.StepObs) :
    Aurora.Prelude.StepObs.append (Aurora.Prelude.StepObs.append o₁ o₂) o₃ =
      Aurora.Prelude.StepObs.append o₁ (Aurora.Prelude.StepObs.append o₂ o₃) := by
  cases o₁
  cases o₂
  cases o₃
  simp only [Aurora.Prelude.StepObs.append, List.append_assoc, Nat.add_assoc, Bool.or_assoc]

/-- `StepObs`-silent flush test (`Towers/TODO.md:38-48`): recovery slack `k` may materialize
in-flight register updates or return unspent meter credit, but must emit `StepObs.empty`
(zero memory accesses, zero PC trace steps, zero transcript commits, and zero secret-dependent
branch observations). -/
def SilentFlushTest {C : CompCat}
    (eff : ∀ {x y : C.State}, C.Hom x y → Aurora.Prelude.StepObs) : Test C :=
  fun k => PLift (eff k = Aurora.Prelude.StepObs.empty)

/-- `SilentFlushTest` is closed under composition for any monoidal `StepObs` effect homomorphism. -/
def silentFlushCompose {C : CompCat}
    (eff : ∀ {x y : C.State}, C.Hom x y → Aurora.Prelude.StepObs)
    (eff_comp : ∀ {x y z : C.State} (f : C.Hom x y) (k : C.Hom y z),
      eff (C.comp f k) = Aurora.Prelude.StepObs.append (eff f) (eff k)) :
    ClosureUnderComposition (SilentFlushTest eff) :=
  fun s t hs ht =>
    ⟨(eff_comp s t).trans
      ((congrArg (fun a => Aurora.Prelude.StepObs.append a (eff t)) hs.down).trans
        ((congrArg (Aurora.Prelude.StepObs.append Aurora.Prelude.StepObs.empty) ht.down).trans
          (stepObs_empty_append Aurora.Prelude.StepObs.empty)))⟩

open Aurora.Prelude (StepObs)

/-- Silent recovery preserves the concrete fast trace, independently of how the
baseline machine reports its observations. -/
theorem stitchSkewExact_silent_prefix {A C_fast C_base : CompCat}
    (I_fast : SkewImpl A C_fast) (I_base : SkewImpl A C_base)
    (effFast : ∀ {x y : C_fast.State}, C_fast.Hom x y → StepObs)
    (effFast_comp : ∀ {x y z : C_fast.State} (f : C_fast.Hom x y) (k : C_fast.Hom y z),
      effFast (C_fast.comp f k) = StepObs.append (effFast f) (effFast k))
    {S_base : Test C_base}
    (r_fast : I_fast.RealizationPoint)
    {z_fast : C_fast.State} (f_fast : C_fast.Hom (I_fast.rConcreteState r_fast) z_fast)
    (res : DirectStitchedRun I_fast I_base (SilentFlushTest effFast) S_base r_fast f_fast) :
    effFast res.fastTrip.slack = StepObs.empty ∧
    effFast (I_fast.bridge.concreteHom res.fastTrip.bridgeRun) = effFast f_fast := by
  have hFlush : effFast res.fastTrip.slack = StepObs.empty := res.fastTrip.slackOk.down
  exact ⟨hFlush, (congrArg effFast res.fastTrip.accountsEq).trans
    ((effFast_comp f_fast res.fastTrip.slack).trans
      ((congrArg (StepObs.append (effFast f_fast)) hFlush).trans (stepObs_append_empty _)))⟩

/-- Measure both tiers against one reference semantics. Agreement is required on
every bridge arrow. The measured baseline projection includes both the run
and its recovery. A silent baseline recovery leaves just the run's effects. -/
theorem stitchSkewExact_silent_flush_preserves_stepObs {A C_fast C_base : CompCat}
    (I_fast : SkewImpl A C_fast) (I_base : SkewImpl A C_base)
    (effFast : ∀ {x y : C_fast.State}, C_fast.Hom x y → StepObs)
    (effFast_comp : ∀ {x y z : C_fast.State} (f : C_fast.Hom x y) (k : C_fast.Hom y z),
      effFast (C_fast.comp f k) = StepObs.append (effFast f) (effFast k))
    (effBase : ∀ {x y : C_base.State}, C_base.Hom x y → StepObs)
    (effBase_comp : ∀ {x y z : C_base.State} (f : C_base.Hom x y) (k : C_base.Hom y z),
      effBase (C_base.comp f k) = StepObs.append (effBase f) (effBase k))
    (effA : ∀ {x y : A.State}, A.Hom x y → StepObs)
    (effA_comp : ∀ {x y z : A.State} (f : A.Hom x y) (k : A.Hom y z),
      effA (A.comp f k) = StepObs.append (effA f) (effA k))
    (fast_sound : ∀ {x y} (g : I_fast.bridge.B.Hom x y),
      effA (I_fast.bridge.abstractHom g) = effFast (I_fast.bridge.concreteHom g))
    (base_sound : ∀ {x y} (g : I_base.bridge.B.Hom x y),
      effA (I_base.bridge.abstractHom g) = effBase (I_base.bridge.concreteHom g))
    {S_base : Test C_base}
    (r_fast : I_fast.RealizationPoint)
    {z_fast : C_fast.State} (f_fast : C_fast.Hom (I_fast.rConcreteState r_fast) z_fast)
    (res : DirectStitchedRun I_fast I_base (SilentFlushTest effFast) S_base r_fast f_fast) :
    effFast res.fastTrip.slack = StepObs.empty ∧
    effFast (I_fast.bridge.concreteHom res.fastTrip.bridgeRun) = effFast f_fast ∧
    effA res.totalAbstract =
      (effFast f_fast).append ((effBase res.baseRun).append (effBase res.baseTrip.slack)) ∧
    effA res.totalAbstract =
      (effFast f_fast).append (effBase (I_base.bridge.concreteHom res.baseTrip.bridgeRun)) ∧
    (effBase res.baseTrip.slack = StepObs.empty →
      effA res.totalAbstract = (effFast f_fast).append (effBase res.baseRun)) := by
  obtain ⟨silent, same⟩ :=
    stitchSkewExact_silent_prefix I_fast I_base effFast effFast_comp r_fast f_fast res
  have total := res.measure_total effA StepObs.append effA_comp
  have suffix := (congrArg effBase res.baseTrip.accountsEq).trans
    (effBase_comp res.baseRun res.baseTrip.slack)
  rw [fast_sound, same, base_sound] at total
  have expanded := total.trans (congrArg (StepObs.append (effFast f_fast)) suffix)
  exact ⟨silent, same, expanded, total, fun h => by rw [expanded, h, stepObs_append_empty]⟩

/-! ### 3.1 Combined Partial + Baseline `SkewImpl` (`Towers/TODO.md`: Partial-Implementation Union) -/

/-- Disjoint union of concrete machine states `C_fast.State ⊕ C_base.State` where runs may stay in
`C_fast`, stay in `C_base`, or cross once from `C_fast` to `C_base` via an observation-to-realization
handover certificate (`o_fast` anchored to `r_base` at the same abstract state). -/
inductive HandoverHom {A C_fast C_base : CompCat}
    (I_fast : SkewImpl A C_fast) (I_base : SkewImpl A C_base) :
    Sum C_fast.State C_base.State → Sum C_fast.State C_base.State → Type where
  | fast {x y : C_fast.State} (f : C_fast.Hom x y) :
      HandoverHom I_fast I_base (.inl x) (.inl y)
  | base {x y : C_base.State} (g : C_base.Hom x y) :
      HandoverHom I_fast I_base (.inr x) (.inr y)
  | handover {x : C_fast.State} {y : C_base.State}
      (o : I_fast.ObservationPoint) (r : I_base.RealizationPoint)
      (f : C_fast.Hom x (I_fast.oConcreteState o))
      (sync : I_fast.oAbstractState o = I_base.rAbstractState r)
      (g : C_base.Hom (I_base.rConcreteState r) y) :
      HandoverHom I_fast I_base (.inl x) (.inr y)

namespace HandoverHom

def id {A C_fast C_base : CompCat}
    (I_fast : SkewImpl A C_fast) (I_base : SkewImpl A C_base) :
    ∀ (s : Sum C_fast.State C_base.State), HandoverHom I_fast I_base s s
  | .inl x => .fast (C_fast.id x)
  | .inr y => .base (C_base.id y)

def comp {A C_fast C_base : CompCat}
    {I_fast : SkewImpl A C_fast} {I_base : SkewImpl A C_base}
    {s₁ s₂ s₃ : Sum C_fast.State C_base.State} :
    HandoverHom I_fast I_base s₁ s₂ → HandoverHom I_fast I_base s₂ s₃ →
      HandoverHom I_fast I_base s₁ s₃
  | .fast f₁, .fast f₂ => .fast (C_fast.comp f₁ f₂)
  | .fast f₁, .handover o r f₂ sync g => .handover o r (C_fast.comp f₁ f₂) sync g
  | .handover o r f sync g₁, .base g₂ => .handover o r f sync (C_base.comp g₁ g₂)
  | .base g₁, .base g₂ => .base (C_base.comp g₁ g₂)

end HandoverHom

/-- Concrete handover computation category uniting fast tier `C_fast` and fallback tier `C_base`. -/
def handoverCompCat {A C_fast C_base : CompCat}
    (I_fast : SkewImpl A C_fast) (I_base : SkewImpl A C_base) : CompCat where
  State := Sum C_fast.State C_base.State
  Hom := HandoverHom I_fast I_base
  id := HandoverHom.id I_fast I_base
  comp := HandoverHom.comp
  id_comp f := by
    cases f with
    | fast f => exact congrArg HandoverHom.fast (C_fast.id_comp f)
    | base g => exact congrArg HandoverHom.base (C_base.id_comp g)
    | handover o r f sync g =>
      exact congrArg (fun k => HandoverHom.handover o r k sync g) (C_fast.id_comp f)
  comp_id f := by
    cases f with
    | fast f => exact congrArg HandoverHom.fast (C_fast.comp_id f)
    | base g => exact congrArg HandoverHom.base (C_base.comp_id g)
    | handover o r f sync g =>
      exact congrArg (HandoverHom.handover o r f sync) (C_base.comp_id g)
  assoc f g h := by
    cases f with
    | fast f =>
      cases g with
      | fast g =>
        cases h with
        | fast h => exact congrArg HandoverHom.fast (C_fast.assoc f g h)
        | handover o r h sync k =>
          exact congrArg (fun m => HandoverHom.handover o r m sync k) (C_fast.assoc f g h)
      | handover o r g sync k =>
        cases h with
        | base h => rfl
    | handover o r f sync g₁ =>
      cases g with
      | base g₂ =>
        cases h with
        | base h₃ =>
          exact congrArg (HandoverHom.handover o r f sync) (C_base.assoc g₁ g₂ h₃)
    | base f =>
      cases g with
      | base g =>
        cases h with
        | base h => exact congrArg HandoverHom.base (C_base.assoc f g h)

/-- Bridge morphisms for `stitchPartialSkewImpl`: either a fast bridge run, a base bridge run,
or a stitched fast-to-base bridge run preserving `A.comp h_prefix h_suffix`. -/
inductive HandoverBridgeHom {A C_fast C_base : CompCat}
    (I_fast : SkewImpl A C_fast) (I_base : SkewImpl A C_base) :
    Sum I_fast.bridge.B.State I_base.bridge.B.State →
    Sum I_fast.bridge.B.State I_base.bridge.B.State → Type where
  | fast {x y : I_fast.bridge.B.State} (u : I_fast.bridge.B.Hom x y) :
      HandoverBridgeHom I_fast I_base (.inl x) (.inl y)
  | base {x y : I_base.bridge.B.State} (v : I_base.bridge.B.Hom x y) :
      HandoverBridgeHom I_fast I_base (.inr x) (.inr y)
  | handover {x : I_fast.bridge.B.State} {y : I_base.bridge.B.State}
      (o : I_fast.ObservationPoint) (r : I_base.RealizationPoint)
      (u : I_fast.bridge.B.Hom x (I_fast.observeAt o))
      (sync : I_fast.oAbstractState o = I_base.rAbstractState r)
      (v : I_base.bridge.B.Hom (I_base.realizeAt r) y) :
      HandoverBridgeHom I_fast I_base (.inl x) (.inr y)

namespace HandoverBridgeHom

def id {A C_fast C_base : CompCat}
    (I_fast : SkewImpl A C_fast) (I_base : SkewImpl A C_base) :
    ∀ (s : Sum I_fast.bridge.B.State I_base.bridge.B.State), HandoverBridgeHom I_fast I_base s s
  | .inl x => .fast (I_fast.bridge.B.id x)
  | .inr y => .base (I_base.bridge.B.id y)

def comp {A C_fast C_base : CompCat}
    {I_fast : SkewImpl A C_fast} {I_base : SkewImpl A C_base}
    {s₁ s₂ s₃ : Sum I_fast.bridge.B.State I_base.bridge.B.State} :
    HandoverBridgeHom I_fast I_base s₁ s₂ → HandoverBridgeHom I_fast I_base s₂ s₃ →
      HandoverBridgeHom I_fast I_base s₁ s₃
  | .fast u₁, .fast u₂ => .fast (I_fast.bridge.B.comp u₁ u₂)
  | .fast u₁, .handover o r u₂ sync v => .handover o r (I_fast.bridge.B.comp u₁ u₂) sync v
  | .handover o r u sync v₁, .base v₂ => .handover o r u sync (I_base.bridge.B.comp v₁ v₂)
  | .base v₁, .base v₂ => .base (I_base.bridge.B.comp v₁ v₂)

def abstractState {A C_fast C_base : CompCat}
    (I_fast : SkewImpl A C_fast) (I_base : SkewImpl A C_base) :
    Sum I_fast.bridge.B.State I_base.bridge.B.State → A.State
  | .inl x => I_fast.bridge.abstractState x
  | .inr y => I_base.bridge.abstractState y

def abstractHom {A C_fast C_base : CompCat}
    (I_fast : SkewImpl A C_fast) (I_base : SkewImpl A C_base)
    {s₁ s₂ : Sum I_fast.bridge.B.State I_base.bridge.B.State} :
    HandoverBridgeHom I_fast I_base s₁ s₂ →
      A.Hom (abstractState I_fast I_base s₁) (abstractState I_fast I_base s₂)
  | .fast u => I_fast.bridge.abstractHom u
  | .base v => I_base.bridge.abstractHom v
  | .handover _ _ u sync v =>
    A.comp (I_fast.bridge.abstractHom u)
      (Bridge.transportHom A sync.symm rfl (I_base.bridge.abstractHom v))

def concreteState {A C_fast C_base : CompCat}
    (I_fast : SkewImpl A C_fast) (I_base : SkewImpl A C_base) :
    Sum I_fast.bridge.B.State I_base.bridge.B.State → (handoverCompCat I_fast I_base).State
  | .inl x => .inl (I_fast.bridge.concreteState x)
  | .inr y => .inr (I_base.bridge.concreteState y)

def concreteHom {A C_fast C_base : CompCat}
    (I_fast : SkewImpl A C_fast) (I_base : SkewImpl A C_base)
    {s₁ s₂ : Sum I_fast.bridge.B.State I_base.bridge.B.State} :
    HandoverBridgeHom I_fast I_base s₁ s₂ →
      (handoverCompCat I_fast I_base).Hom
        (concreteState I_fast I_base s₁) (concreteState I_fast I_base s₂)
  | .fast u => .fast (I_fast.bridge.concreteHom u)
  | .base v => .base (I_base.bridge.concreteHom v)
  | .handover o r u sync v =>
    .handover o r (I_fast.bridge.concreteHom u) sync (I_base.bridge.concreteHom v)

end HandoverBridgeHom

theorem transportHom_comp_right (A : CompCat) {a b c d : A.State}
    (p : a = b) (f : A.Hom a c) (g : A.Hom c d) :
    Bridge.transportHom A p rfl (A.comp f g) =
      A.comp (Bridge.transportHom A p rfl f) g := by
  subst p
  rfl

theorem transportHom_symm_comp (A : CompCat) {a b c d : A.State}
    (p : a = b) (u : A.Hom b d) (req : A.Hom a c) (k : A.Hom c d)
    (h : u = A.comp (Bridge.transportHom A p rfl req) k) :
    Bridge.transportHom A p.symm rfl u = A.comp req k := by
  subst p
  exact h

/-- Stitch a partial fast implementation `I_fast` and a baseline implementation `I_base` into
one composite `SkewImpl A (handoverCompCat I_fast I_base)`. -/
def stitchPartialSkewImpl {A C_fast C_base : CompCat}
    (I_fast : SkewImpl A C_fast) (I_base : SkewImpl A C_base) :
    SkewImpl A (handoverCompCat I_fast I_base) where
  bridge := {
    B := {
      State := Sum I_fast.bridge.B.State I_base.bridge.B.State
      Hom := HandoverBridgeHom I_fast I_base
      id := HandoverBridgeHom.id I_fast I_base
      comp := HandoverBridgeHom.comp
      id_comp f := by
        cases f with
        | fast u => exact congrArg HandoverBridgeHom.fast (I_fast.bridge.B.id_comp u)
        | base v => exact congrArg HandoverBridgeHom.base (I_base.bridge.B.id_comp v)
        | handover o r u sync v =>
          exact congrArg (fun k => HandoverBridgeHom.handover o r k sync v) (I_fast.bridge.B.id_comp u)
      comp_id f := by
        cases f with
        | fast u => exact congrArg HandoverBridgeHom.fast (I_fast.bridge.B.comp_id u)
        | base v => exact congrArg HandoverBridgeHom.base (I_base.bridge.B.comp_id v)
        | handover o r u sync v =>
          exact congrArg (HandoverBridgeHom.handover o r u sync) (I_base.bridge.B.comp_id v)
      assoc f g h := by
        cases f with
        | fast u =>
          cases g with
          | fast v =>
            cases h with
            | fast w => exact congrArg HandoverBridgeHom.fast (I_fast.bridge.B.assoc u v w)
            | handover o r w sync k =>
              exact congrArg (fun m => HandoverBridgeHom.handover o r m sync k)
                (I_fast.bridge.B.assoc u v w)
          | handover o r v sync k =>
            cases h with
            | base w => rfl
        | handover o r u sync v =>
          cases g with
          | base w =>
            cases h with
            | base k =>
              exact congrArg (HandoverBridgeHom.handover o r u sync) (I_base.bridge.B.assoc v w k)
        | base u =>
          cases g with
          | base v =>
            cases h with
            | base w => exact congrArg HandoverBridgeHom.base (I_base.bridge.B.assoc u v w)
    }
    abstractLeg := {
      mapState := HandoverBridgeHom.abstractState I_fast I_base
      mapHom := HandoverBridgeHom.abstractHom I_fast I_base
      map_id s := by
        cases s with
        | inl x => exact I_fast.bridge.abstractHom_id x
        | inr y => exact I_base.bridge.abstractHom_id y
      map_comp f g := by
        cases f with
        | fast u₁ =>
          cases g with
          | fast u₂ => exact I_fast.bridge.abstractHom_comp u₁ u₂
          | handover o r u₂ sync v =>
            exact
              (congrArg
                (fun x => A.comp x (Bridge.transportHom A sync.symm rfl (I_base.bridge.abstractHom v)))
                (I_fast.bridge.abstractHom_comp u₁ u₂)).trans
              (A.assoc (I_fast.bridge.abstractHom u₁) (I_fast.bridge.abstractHom u₂)
                (Bridge.transportHom A sync.symm rfl (I_base.bridge.abstractHom v)))
        | handover o r u sync v₁ =>
          cases g with
          | base v₂ =>
            exact
              (congrArg (A.comp (I_fast.bridge.abstractHom u))
                ((congrArg (Bridge.transportHom A sync.symm rfl)
                    (I_base.bridge.abstractHom_comp v₁ v₂)).trans
                  (transportHom_comp_right A sync.symm (I_base.bridge.abstractHom v₁)
                    (I_base.bridge.abstractHom v₂)))).trans
              (A.assoc (I_fast.bridge.abstractHom u)
                (Bridge.transportHom A sync.symm rfl (I_base.bridge.abstractHom v₁))
                (I_base.bridge.abstractHom v₂)).symm
        | base v₁ =>
          cases g with
          | base v₂ => exact I_base.bridge.abstractHom_comp v₁ v₂
    }
    concreteLeg := {
      mapState := HandoverBridgeHom.concreteState I_fast I_base
      mapHom := HandoverBridgeHom.concreteHom I_fast I_base
      map_id s := by
        cases s with
        | inl x => exact congrArg HandoverHom.fast (I_fast.bridge.concreteHom_id x)
        | inr y => exact congrArg HandoverHom.base (I_base.bridge.concreteHom_id y)
      map_comp f g := by
        cases f with
        | fast u₁ =>
          cases g with
          | fast u₂ =>
            exact congrArg HandoverHom.fast (I_fast.bridge.concreteHom_comp u₁ u₂)
          | handover o r u₂ sync v =>
            exact congrArg (fun k => HandoverHom.handover o r k sync (I_base.bridge.concreteHom v))
              (I_fast.bridge.concreteHom_comp u₁ u₂)
        | handover o r u sync v₁ =>
          cases g with
          | base v₂ =>
            exact congrArg (HandoverHom.handover o r (I_fast.bridge.concreteHom u) sync)
              (I_base.bridge.concreteHom_comp v₁ v₂)
        | base v₁ =>
          cases g with
          | base v₂ =>
            exact congrArg HandoverHom.base (I_base.bridge.concreteHom_comp v₁ v₂)
    }
  }
  RealizationPoint := Sum I_fast.RealizationPoint I_base.RealizationPoint
  ObservationPoint := Sum I_fast.ObservationPoint I_base.ObservationPoint
  realizeAt
    | .inl r => .inl (I_fast.realizeAt r)
    | .inr r => .inr (I_base.realizeAt r)
  observeAt
    | .inl o => .inl (I_fast.observeAt o)
    | .inr o => .inr (I_base.observeAt o)

/-- Slack test on `handoverCompCat` restricting purely-fast recovery slack by `S_fast`,
purely-base recovery slack by `S_base`, and forbidding involuntary cross-tier slack jumps during
flush. -/
def handoverTest {A C_fast C_base : CompCat}
    (I_fast : SkewImpl A C_fast) (I_base : SkewImpl A C_base)
    (S_fast : Test C_fast) (S_base : Test C_base) :
    Test (handoverCompCat I_fast I_base)
  | _, _, .fast f => S_fast f
  | _, _, .base g => S_base g
  | _, _, .handover _ _ _ _ _ => PEmpty

/-- When `I_fast` has `SplitWeakInterpretability` (to interpret the pre-handover fast prefix
`r_fast → o_fast`) and `Observability S_fast`, and `I_base` has `Observability S_base`, the
stitched implementation observes **every** fast, base, and handed-over concrete run! -/
def stitchedObservability {A C_fast C_base : CompCat}
    (I_fast : SkewImpl A C_fast) (I_base : SkewImpl A C_base)
    {S_fast : Test C_fast} {S_base : Test C_base}
    (liftFast : I_fast.SplitWeakInterpretability)
    (obsFast : I_fast.Observability S_fast)
    (obsBase : I_base.Observability S_base) :
    (stitchPartialSkewImpl I_fast I_base).Observability
      (handoverTest I_fast I_base S_fast S_base) :=
  fun r {_z} f =>
    match r, f with
    | .inl rF, .fast fF =>
      let t := obsFast rF fF
      { target := .inl t.target
        bridgeRun := .fast t.bridgeRun
        slack := .fast t.slack
        slackOk := t.slackOk
        accountsEq := congrArg HandoverHom.fast t.accountsEq }
    | .inr rB, .base gB =>
      let t := obsBase rB gB
      { target := .inr t.target
        bridgeRun := .base t.bridgeRun
        slack := .base t.slack
        slackOk := t.slackOk
        accountsEq := congrArg HandoverHom.base t.accountsEq }
    | .inl rF, .handover oF rB fF sync gB =>
      let lF := liftFast rF oF fF
      let tB := obsBase rB gB
      { target := .inr tB.target
        bridgeRun := .handover oF rB lF.bridgeRun sync tB.bridgeRun
        slack := .base tB.slack
        slackOk := tB.slackOk
        accountsEq :=
          (congrArg
              (fun x => HandoverHom.handover oF rB x sync (I_base.bridge.concreteHom tB.bridgeRun))
              lF.concreteEq).trans
            (congrArg (HandoverHom.handover oF rB fF sync) tB.accountsEq) }

/-- Even when `I_fast` lacks global `Realizability` (disconnected islands / uncompilable code!),
if `I_base` has `Realizability S_A` and every fast observation point `o_fast` can hand over to a
base realization point at the same abstract state, `stitchPartialSkewImpl I_fast I_base` enjoys
**global `Realizability S_A`**! -/
def stitchedRealizability {A C_fast C_base : CompCat}
    (I_fast : SkewImpl A C_fast) (I_base : SkewImpl A C_base)
    {S_A : Test A}
    (realBaseFromFast : ∀ (o : I_fast.ObservationPoint) {z : A.State}
      (req : A.Hom (I_fast.oAbstractState o) z),
      Σ (rB : I_base.RealizationPoint) (sync : PLift (I_fast.oAbstractState o = I_base.rAbstractState rB)),
        Trip I_base.bridge.converse I_base.realizeAt S_A (I_base.realizeAt rB)
          (Bridge.transportHom A sync.down rfl req))
    (realBase : I_base.Realizability S_A) :
    (stitchPartialSkewImpl I_fast I_base).Realizability S_A :=
  fun o {_z} req =>
    match o with
    | .inr oB =>
      let t := realBase oB req
      { target := .inr t.target
        bridgeRun := .base t.bridgeRun
        slack := t.slack
        slackOk := t.slackOk
        accountsEq := t.accountsEq }
    | .inl oF =>
      let ⟨rB, ⟨sync⟩, t⟩ := realBaseFromFast oF req
      { target := .inr t.target
        bridgeRun := .handover oF rB (I_fast.bridge.B.id (I_fast.observeAt oF)) sync t.bridgeRun
        slack := t.slack
        slackOk := t.slackOk
        accountsEq :=
          ((congrArg
              (fun x => A.comp x (Bridge.transportHom A sync.symm rfl (I_base.bridge.abstractHom t.bridgeRun)))
              (I_fast.bridge.abstractHom_id (I_fast.observeAt oF))).trans
            (A.id_comp (Bridge.transportHom A sync.symm rfl (I_base.bridge.abstractHom t.bridgeRun)))).trans
            (transportHom_symm_comp A sync (I_base.bridge.abstractHom t.bridgeRun) req t.slack t.accountsEq) }

/-! ## 4. Closed Non-Vacuous Liveness, Halting, & Partial-Stitching Witnesses -/

/-- Interpret the unindexed counter as a transcript cursor. Each transition
records how many entries it appended. -/
def counterTranscript {x y : counterUnindexedComp.toCompCat.State}
    (f : counterUnindexedComp.toCompCat.Hom x y) : StepObs :=
  { StepObs.empty with transcriptCount := f.val.2 }

theorem counterTranscript_comp {x y z : counterUnindexedComp.toCompCat.State}
    (f : counterUnindexedComp.toCompCat.Hom x y) (g : counterUnindexedComp.toCompCat.Hom y z) :
    counterTranscript (counterUnindexedComp.toCompCat.comp f g) =
      (counterTranscript f).append (counterTranscript g) := rfl

/-- The handover policy accepts every step. The exact anchor still preserves
the cursor, and even visible baseline recovery contributes to the total.
Dropping a nonempty baseline suffix or just its positive recovery changes the count. -/
theorem counter_stitch_witness (start m n k : Nat) :
    let C := counterUnindexedComp.toCompCat
    let I := SkewImpl.fromStraight (Bridge.idBridge C)
    let first := counterUnindexedComp.liftStep (start, m)
    ∃ res : StitchedRun I I (SilentFlushTest counterTranscript) (anySlack C)
        (anySlack C) start (z_fast := start + m) first,
      res.baseAnchor.point = start + m ∧
      (0 < m → res.baseAnchor.point ≠ start) ∧
      res.baseTrip.target = start + m + n + k ∧
      (counterTranscript res.baseRun).transcriptCount = n ∧
      (counterTranscript res.baseTrip.slack).transcriptCount = k ∧
      (counterTranscript res.totalAbstract).transcriptCount = m + (n + k) ∧
      (0 < n → counterTranscript res.totalAbstract ≠ counterTranscript first) ∧
      (0 < k → counterTranscript res.totalAbstract ≠
        (counterTranscript first).append (counterTranscript res.baseRun)) := by
  intro C I first
  let flush : I.Observability (SilentFlushTest counterTranscript) :=
    fun _ {z} f => ⟨z, f, C.id z, ⟨rfl⟩, (C.comp_id f).symm⟩
  let observe : I.Observability (anySlack C) :=
    fun _ {z} f =>
      let slack := counterUnindexedComp.liftStep (z, k)
      ⟨Nat.add z k, C.comp f slack, slack, PUnit.unit, rfl⟩
  let res := stitchSkew I I (S_handover := anySlack C) start (z_fast := start + m) first
    (flush start) (fun o => ⟨o, C.id o, PUnit.unit⟩) (fun _ => ⟨rfl, rfl⟩)
    (fun r => ⟨Nat.add r n, counterUnindexedComp.liftStep (r, n)⟩) observe
  have joined := (stitchSkewExact_silent_flush_preserves_stepObs I I
    counterTranscript counterTranscript_comp counterTranscript counterTranscript_comp
    counterTranscript counterTranscript_comp (fun _ => rfl) (fun _ => rfl)
    start first res.toDirect).2.2.1
  have count : (counterTranscript res.totalAbstract).transcriptCount = m + (n + k) :=
    congrArg StepObs.transcriptCount joined
  refine ⟨res, rfl, ?_, rfl, rfl, rfl, count, ?_, ?_⟩
  · intro positive
    apply res.no_restart
    exact Nat.ne_of_gt (Nat.lt_add_of_pos_right positive)
  · intro positive dropped
    have wrong : m + (n + k) = m := count.symm.trans (congrArg StepObs.transcriptCount dropped)
    omega
  · intro positive dropped
    have wrong : m + (n + k) = m + n := count.symm.trans (congrArg StepObs.transcriptCount dropped)
    omega

/-- Monotone progress measure on `twoFlagCat`: a transition makes progress iff at least one flag
advances from `false` to `true`. -/
def twoFlagProgress : Progress twoFlagCat where
  isProgress {s t} _ := (s.1 = false ∧ t.1 = true) ∨ (s.2 = false ∧ t.2 = true)
  id_not_progress x h := by
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Bool.false_ne_true (h0.symm.trans h1)
    · exact Bool.false_ne_true (h0.symm.trans h1)
  trans_left {x y z} f g hg := by
    rcases hg with ⟨hy, hz⟩ | ⟨hy, hz⟩
    · left
      refine ⟨?_, hz⟩
      cases hx : x.1 with
      | false => rfl
      | true => exact False.elim (Bool.false_ne_true (hy.symm.trans (f.down.1 hx)))
    · right
      refine ⟨?_, hz⟩
      cases hx : x.2 with
      | false => rfl
      | true => exact False.elim (Bool.false_ne_true (hy.symm.trans (f.down.2 hx)))
  trans_right {x y z} f g hf := by
    rcases hf with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · left
      exact ⟨hx, g.down.1 hy⟩
    · right
      exact ⟨hx, g.down.2 hy⟩

/-- Recover an abstract halt from any halted run of the two-flag identity bridge. -/
def twoFlagHaltedSoundness :
    HaltedSoundness (SkewImpl.fromStraight (Bridge.idBridge twoFlagCat))
      twoFlagProgress twoFlagProgress (noSlack twoFlagCat) :=
  let idS := SkewImpl.fromStraight (Bridge.idBridge twoFlagCat)
  let obs : idS.Observability (noSlack twoFlagCat) :=
    fun _ {z} f => ⟨z, f, twoFlagCat.id z, ⟨rfl, rfl⟩, (twoFlagCat.comp_id f).symm⟩
  progressRealizability_to_haltedSoundness idS twoFlagProgress twoFlagProgress obs
    (fun _ hp => hp) (fun _ ⟨y, u, pu⟩ => ⟨y, u, pu⟩)

/-- Closed witness for `BoundedLiveness`, `UniformLiveness`, `ProgressPreservation`,
`HaltedSoundness`, and `progressRealizability_to_haltedSoundness` on `twoFlagCat`. -/
theorem twoFlag_liveness_and_halting_witness :
    let idS := SkewImpl.fromStraight (Bridge.idBridge twoFlagCat)
    let stacked := composeSkew idS idS
    let setFirst : twoFlagCat.Hom (false, false) (true, false) :=
      PLift.up ⟨fun h => False.elim (Bool.false_ne_true h), fun h => h⟩
    let finishU : twoFlagCat.Hom (true, false) (true, true) :=
      PLift.up ⟨fun _ => rfl, fun _ => rfl⟩
    twoFlagProgress.isProgress setFirst ∧
    twoFlagProgress.Halted (true, true) ∧
    ProgressPreservation idS.bridge twoFlagProgress twoFlagProgress ∧
    Nonempty (BoundedLiveness stacked twoFlagProgress twoFlagProgress) ∧
    Nonempty (UniformLiveness stacked (fun _ => twoFlagProgress) (fun _ => twoFlagProgress)) ∧
    Nonempty (HaltedSoundness idS twoFlagProgress twoFlagProgress (noSlack twoFlagCat)) ∧
    Nonempty (HaltedObservation idS twoFlagProgress twoFlagProgress (noSlack twoFlagCat)
      (true, false) finishU) := by
  intro idS stacked setFirst finishU
  have hProg : twoFlagProgress.isProgress setFirst := Or.inl ⟨rfl, rfl⟩
  have hHalt : twoFlagProgress.Halted (true, true) := by
    intro ⟨y, f, ⟨hp⟩⟩
    rcases hp with ⟨h0, _⟩ | ⟨h0, _⟩ <;> exact Bool.false_ne_true h0.symm
  have hPres : ProgressPreservation idS.bridge twoFlagProgress twoFlagProgress :=
    fun _ hp => hp
  let bLiveId : BoundedLiveness idS twoFlagProgress twoFlagProgress :=
    fun r {z} f hf => ⟨z, f, twoFlagCat.id z, (twoFlagCat.comp_id f).symm, hf⟩
  let bLiveStack : BoundedLiveness stacked twoFlagProgress twoFlagProgress :=
    stackBoundedLiveness idS idS (anySlack twoFlagCat) (anySlack twoFlagCat)
      twoFlagProgress twoFlagProgress twoFlagProgress bLiveId bLiveId
  let uLiveId : UniformLiveness idS (fun _ => twoFlagProgress) (fun _ => twoFlagProgress) :=
    fun n => ⟨n, bLiveId⟩
  let uLiveStack :=
    stackUniformLiveness idS idS (anySlack twoFlagCat) (anySlack twoFlagCat)
      (fun _ => twoFlagProgress) (fun _ => twoFlagProgress) (fun _ => twoFlagProgress)
      uLiveId uLiveId
  exact ⟨hProg, hHalt, hPres, ⟨bLiveStack⟩, ⟨uLiveStack⟩, ⟨twoFlagHaltedSoundness⟩,
    ⟨twoFlagHaltedSoundness (true, false) finishU hHalt⟩⟩

/-- Closed witness exhibiting a **genuinely partial** fast tier `I_fast` on `twoFlagCat`
(whose only `RealizationPoint` is `(false, false)` so `I_fast.Realizability (anySlack twoFlagCat) → False`!)
stitched via `stitchSkewExact` and `stitchPartialSkewImpl` with `I_base` to execute
`(false, false) → (true, false) → (true, true)` with zero rollback and global `Realizability`. -/
theorem twoFlag_partial_stitch_witness :
    let idB := Bridge.idBridge twoFlagCat
    let iFast : SkewImpl twoFlagCat twoFlagCat := {
      bridge := idB
      RealizationPoint := PUnit
      ObservationPoint := twoFlagCat.State
      realizeAt := fun _ => (false, false)
      observeAt := fun s => s
    }
    let iBase := SkewImpl.fromStraight idB
    let setFirst : twoFlagCat.Hom (false, false) (true, false) :=
      PLift.up ⟨fun h => False.elim (Bool.false_ne_true h), fun h => h⟩
    let setSecond : twoFlagCat.Hom (true, false) (true, true) :=
      PLift.up ⟨fun _ => rfl, fun _ => rfl⟩
    (iFast.Realizability (anySlack twoFlagCat) → False) ∧
    (∃ (res : DirectStitchedRun iFast iBase (noSlack twoFlagCat) (noSlack twoFlagCat) PUnit.unit setFirst)
       (hEnd : iBase.oAbstractState res.baseTrip.target = (true, true)),
      res.baseStart = (true, false) ∧
      res.totalAbstract =
        Bridge.transportHom twoFlagCat rfl hEnd.symm (twoFlagCat.comp setFirst setSecond)) ∧
    Nonempty ((stitchPartialSkewImpl iFast iBase).Observability
      (handoverTest iFast iBase (noSlack twoFlagCat) (noSlack twoFlagCat))) ∧
    Nonempty ((stitchPartialSkewImpl iFast iBase).Realizability (noSlack twoFlagCat)) := by
  intro idB iFast iBase setFirst setSecond
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hReal
    let t := hReal (true, false) (twoFlagCat.id (true, false))
    have hBack : twoFlagCat.Hom (true, false) (false, false) := t.slack
    exact Bool.false_ne_true (hBack.down.1 rfl)
  · let flushFast : ReturnabilityFrom iFast.bridge iFast.observeAt (noSlack twoFlagCat)
        (iFast.realizeAt PUnit.unit) :=
      fun {z} f => ⟨z, f, twoFlagCat.id z, ⟨rfl, rfl⟩, (twoFlagCat.comp_id f).symm⟩
    let obsBase : iBase.Observability (noSlack twoFlagCat) :=
      fun x {z} f => ⟨z, f, twoFlagCat.id z, ⟨rfl, rfl⟩, (twoFlagCat.comp_id f).symm⟩
    let res := stitchSkewExact iFast iBase PUnit.unit setFirst flushFast
      (fun o => ⟨o, ⟨rfl⟩⟩)
      (fun r =>
        match r with
        | (true, false) => ⟨(true, true), setSecond⟩
        | r => ⟨r, twoFlagCat.id r⟩)
      obsBase
    refine ⟨res, rfl, rfl, rfl⟩
  · let liftFast : iFast.SplitWeakInterpretability := fun _ _ f => ⟨f, rfl⟩
    let obsFast : iFast.Observability (noSlack twoFlagCat) :=
      fun _ {z} f => ⟨z, f, twoFlagCat.id z, ⟨rfl, rfl⟩, (twoFlagCat.comp_id f).symm⟩
    let obsBase : iBase.Observability (noSlack twoFlagCat) :=
      fun _ {z} f => ⟨z, f, twoFlagCat.id z, ⟨rfl, rfl⟩, (twoFlagCat.comp_id f).symm⟩
    exact ⟨stitchedObservability iFast iBase liftFast obsFast obsBase⟩
  · let realBase : iBase.Realizability (noSlack twoFlagCat) :=
      fun _ {z} f => ⟨z, f, twoFlagCat.id z, ⟨rfl, rfl⟩, (twoFlagCat.comp_id f).symm⟩
    exact ⟨stitchedRealizability iFast iBase
      (fun o {z} req => ⟨o, ⟨rfl⟩, ⟨z, req, twoFlagCat.id z, ⟨rfl, rfl⟩, (twoFlagCat.comp_id req).symm⟩⟩)
      realBase⟩

theorem twoFlag_halted_witness :
    twoFlagProgress.Halted (true, true) := by
  intro ⟨_, _, ⟨hp⟩⟩
  rcases hp with ⟨h0, _⟩ | ⟨h0, _⟩ <;> exact Bool.false_ne_true h0.symm

def twoFlagSwapBridge : Bridge twoFlagCat twoFlagCat where
  B := twoFlagCat
  abstractLeg := CompFunctor.id twoFlagCat
  concreteLeg := {
    mapState s := (s.2, s.1)
    mapHom f := PLift.up ⟨f.down.2, f.down.1⟩
    map_id _ := rfl
    map_comp _ _ := rfl
  }

theorem twoFlag_progressPreservation_witness :
    ProgressPreservation twoFlagSwapBridge twoFlagProgress twoFlagProgress :=
  fun _ hp => Or.elim hp Or.inr Or.inl

end Aurora.Meta.SkewTower

end