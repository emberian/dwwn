module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic

/-!
# `Aurora.Meta.SkewTower.Base` — Constructive `Type`-Valued Skew Implementations & `(B₁ × B₂) ↓ Δ_M` Bridges

Foundational `Type`-valued categorical spine for **Skew Towers of Implementations** in Lean 4.37.1
(`0` Mathlib, `0 Classical.choice`, `0` HIT/univalence axioms):

1. **Computation Categories (`CompCat`), Functors (`CompFunctor`), & Span Bridges (`Bridge`, `Journey`)**:
   - Objects are computation states; morphisms (`Hom : State → State → Type`) carry constructive
     transition receipts (step traces, meter/journal deltas, `StepObs`, or `Recv` transcripts).
   - Equality on `Hom x y : Type` is `Prop`-valued in Lean 4, giving hom-set coherence (`isSetHom`)
     without Cubical path algebra while keeping every witness, realizer, observer, and state
     migrator directly executable in `Type`.

2. **Admissible Slack Tests (`Test`) & `Observe ↔ Realize` Trip Duality (`Trip`, `Returnability`)**:
   - `Test C` assigns `Type`-valued evidence to allowed computational slack (`anySlack`, `noSlack`,
     `undoable` with `undoRestoresRun`, `within cost n` with `withinCompose`).
   - `SkewImpl A C` separates `RealizationPoint` (`R`) from `ObservationPoint` (`O`) inside a
     single coherent bridge `A ← B → C`, deriving `Observability` (`R → O` roundtrips from `A`
     through `C` and back) and `Realizability` (`O → R` roundtrips from `C` through `A` and back)
     as exact duals via `Bridge.converse`.

3. **Comma-Cospan Composition `(B₁ × B₂) ↓ Δ_M` (`composeViaCospan`, `SkewImpl.stack`)**:
   - Composes `U : SkewImpl A M` and `L : SkewImpl M C` without requiring synchronized safe points
     or requiring either layer to lead: each composite bridge state records a **common future**
     `vertex : M.State` with forward slack morphisms `U.concreteState u → vertex ← L.abstractState l`,
     using Niefield `companion` at realization and `conjoint` at observation.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.match.sparseCases false

namespace Aurora.Meta.SkewTower

/-! ## 1. Computation Categories & Span Bridges -/

/-- A computation modeled as a small `Type`-valued category of states and constructive transitions. -/
structure CompCat where
  State   : Type
  Hom     : State → State → Type
  id      : ∀ (x : State), Hom x x
  comp    : ∀ {x y z : State}, Hom x y → Hom y z → Hom x z
  id_comp : ∀ {x y : State} (f : Hom x y), comp (id x) f = f
  comp_id : ∀ {x y : State} (f : Hom x y), comp f (id y) = f
  assoc   : ∀ {w x y z : State} (f : Hom w x) (g : Hom x y) (h : Hom y z),
              comp (comp f g) h = comp f (comp g h)

/-- Functor between computation categories preserving identity and sequential composition. -/
structure CompFunctor (C D : CompCat) where
  mapState : C.State → D.State
  mapHom   : ∀ {x y : C.State}, C.Hom x y → D.Hom (mapState x) (mapState y)
  map_id   : ∀ (x : C.State), mapHom (C.id x) = D.id (mapState x)
  map_comp : ∀ {x y z : C.State} (f : C.Hom x y) (g : C.Hom y z),
               mapHom (C.comp f g) = D.comp (mapHom f) (mapHom g)

namespace CompFunctor

def id (C : CompCat) : CompFunctor C C where
  mapState x := x
  mapHom f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def comp {C D E : CompCat} (F : CompFunctor C D) (G : CompFunctor D E) :
    CompFunctor C E where
  mapState x := G.mapState (F.mapState x)
  mapHom f := G.mapHom (F.mapHom f)
  map_id x := (congrArg G.mapHom (F.map_id x)).trans (G.map_id (F.mapState x))
  map_comp f g := (congrArg G.mapHom (F.map_comp f g)).trans (G.map_comp (F.mapHom f) (F.mapHom g))

end CompFunctor

/-- A bridge (or symmetric `Journey Home Away`) between abstract computation `A` and concrete
computation `C` is a span of functors `A ← B → C`. -/
structure Bridge (A C : CompCat) where
  B           : CompCat
  abstractLeg : CompFunctor B A
  concreteLeg : CompFunctor B C

abbrev Journey (Home Away : CompCat) := Bridge Home Away

namespace Bridge

variable {A M C : CompCat}

def abstractState (I : Bridge A C) (b : I.B.State) : A.State :=
  I.abstractLeg.mapState b

def concreteState (I : Bridge A C) (b : I.B.State) : C.State :=
  I.concreteLeg.mapState b

def abstractHom (I : Bridge A C) {x y : I.B.State} (g : I.B.Hom x y) :
    A.Hom (I.abstractState x) (I.abstractState y) :=
  I.abstractLeg.mapHom g

def concreteHom (I : Bridge A C) {x y : I.B.State} (g : I.B.Hom x y) :
    C.Hom (I.concreteState x) (I.concreteState y) :=
  I.concreteLeg.mapHom g

theorem abstractHom_id (I : Bridge A C) (x : I.B.State) :
    I.abstractHom (I.B.id x) = A.id (I.abstractState x) :=
  I.abstractLeg.map_id x

theorem concreteHom_id (I : Bridge A C) (x : I.B.State) :
    I.concreteHom (I.B.id x) = C.id (I.concreteState x) :=
  I.concreteLeg.map_id x

theorem abstractHom_comp (I : Bridge A C) {x y z : I.B.State}
    (f : I.B.Hom x y) (g : I.B.Hom y z) :
    I.abstractHom (I.B.comp f g) = A.comp (I.abstractHom f) (I.abstractHom g) :=
  I.abstractLeg.map_comp f g

theorem concreteHom_comp (I : Bridge A C) {x y z : I.B.State}
    (f : I.B.Hom x y) (g : I.B.Hom y z) :
    I.concreteHom (I.B.comp f g) = C.comp (I.concreteHom f) (I.concreteHom g) :=
  I.concreteLeg.map_comp f g

/-- Exchange `Home` (`abstractLeg`) and `Away` (`concreteLeg`). -/
def converse (I : Bridge A C) : Bridge C A where
  B := I.B
  abstractLeg := I.concreteLeg
  concreteLeg := I.abstractLeg

/-- Identity bridge `A ← A → A`. -/
def idBridge (A : CompCat) : Bridge A A where
  B := A
  abstractLeg := CompFunctor.id A
  concreteLeg := CompFunctor.id A

/-- Transport a morphism in `M` along endpoint equalities. -/
def transportHom (M : CompCat) {x x' y y' : M.State}
    (px : x = x') (py : y = y') (f : M.Hom x y) : M.Hom x' y' :=
  py ▸ px ▸ f

theorem transportHom_id (M : CompCat) {x x' : M.State} (p : x = x') :
    transportHom M p p (M.id x) = M.id x' := by
  subst p
  rfl

theorem transportHom_comp (M : CompCat) {x x' y y' z z' : M.State}
    (px : x = x') (py : y = y') (pz : z = z')
    (f : M.Hom x y) (g : M.Hom y z) :
    transportHom M px pz (M.comp f g) =
      M.comp (transportHom M px py f) (transportHom M py pz g) := by
  subst px; subst py; subst pz
  rfl

/-- Synchronous pullback composition of straight bridges `A ← B₁ → M ← B₂ → C`:
requires exact intermediate state equality `U.concreteState u = L.abstractState l` at every
bridge state and exact intermediate transition agreement on every bridge morphism. -/
structure PullbackState (U : Bridge A M) (L : Bridge M C) where
  upper : U.B.State
  lower : L.B.State
  sync  : U.concreteState upper = L.abstractState lower

structure PullbackHom {U : Bridge A M} {L : Bridge M C}
    (s t : PullbackState U L) where
  upperHom : U.B.Hom s.upper t.upper
  lowerHom : L.B.Hom s.lower t.lower
  syncHom  : transportHom M s.sync t.sync (U.concreteHom upperHom) = L.abstractHom lowerHom

namespace PullbackHom

def id {U : Bridge A M} {L : Bridge M C} (s : PullbackState U L) : PullbackHom s s where
  upperHom := U.B.id s.upper
  lowerHom := L.B.id s.lower
  syncHom := by
    rw [U.concreteHom_id, L.abstractHom_id, transportHom_id]

def comp {U : Bridge A M} {L : Bridge M C}
    {x y z : PullbackState U L} (f : PullbackHom x y) (g : PullbackHom y z) : PullbackHom x z where
  upperHom := U.B.comp f.upperHom g.upperHom
  lowerHom := L.B.comp f.lowerHom g.lowerHom
  syncHom := by
    rw [U.concreteHom_comp, L.abstractHom_comp,
        transportHom_comp M x.sync y.sync z.sync, f.syncHom, g.syncHom]

theorem ext {U : Bridge A M} {L : Bridge M C} {s t : PullbackState U L}
    {f g : PullbackHom s t} (hu : f.upperHom = g.upperHom) (hl : f.lowerHom = g.lowerHom) :
    f = g := by
  cases f; cases g
  dsimp only at hu hl
  subst hu; subst hl
  rfl

end PullbackHom

def pullbackBridge (U : Bridge A M) (L : Bridge M C) : Bridge A C where
  B := {
    State := PullbackState U L
    Hom := PullbackHom
    id := PullbackHom.id
    comp := PullbackHom.comp
    id_comp f := PullbackHom.ext (U.B.id_comp f.upperHom) (L.B.id_comp f.lowerHom)
    comp_id f := PullbackHom.ext (U.B.comp_id f.upperHom) (L.B.comp_id f.lowerHom)
    assoc f g h := PullbackHom.ext (U.B.assoc f.upperHom g.upperHom h.upperHom)
      (L.B.assoc f.lowerHom g.lowerHom h.lowerHom)
  }
  abstractLeg := {
    mapState s := U.abstractState s.upper
    mapHom f := U.abstractHom f.upperHom
    map_id s := U.abstractHom_id s.upper
    map_comp f g := U.abstractHom_comp f.upperHom g.upperHom
  }
  concreteLeg := {
    mapState s := L.concreteState s.lower
    mapHom f := L.concreteHom f.lowerHom
    map_id s := L.concreteHom_id s.lower
    map_comp f g := L.concreteHom_comp f.lowerHom g.lowerHom
  }

end Bridge

/-! ## 2. Admissible Slack Tests (`Test`) -/

/-- A `Type`-valued simplicity/budget test on transitions of `C`. -/
abbrev Test (C : CompCat) : Type 1 :=
  ∀ {x y : C.State}, C.Hom x y → Type

/-- Impose no restriction on slack transitions. -/
def anySlack (C : CompCat) : Test C :=
  fun _ => PUnit

/-- Zero slack: only the identity transition is permitted (`Type`-valued witness). -/
structure NoSlack (C : CompCat) {x y : C.State} (f : C.Hom x y) : Type where
  stateEq : x = y
  homEq   : stateEq ▸ C.id x = f

def noSlack (C : CompCat) : Test C :=
  fun f => NoSlack C f

/-- Undoable slack: `f` admits a right inverse `g` restoring the exact run (`f ≫ g = id`). -/
structure Undoable (C : CompCat) {x y : C.State} (f : C.Hom x y) : Type where
  undo     : C.Hom y x
  restores : C.comp f undo = C.id x

def undoable (C : CompCat) : Test C :=
  fun f => Undoable C f

def noSlackToUndoable (C : CompCat) {x y : C.State} (f : C.Hom x y)
    (h : NoSlack C f) : Undoable C f := by
  rcases h with ⟨rfl, rfl⟩
  exact ⟨C.id x, C.id_comp (C.id x)⟩

theorem undoRestoresRun (C : CompCat) {x y z : C.State}
    (p : C.Hom x y) (f : C.Hom y z) (u : Undoable C f) :
    C.comp (C.comp p f) u.undo = p := by
  rw [C.assoc, u.restores, C.comp_id]

/-- Quantitative slack bound `cost f ≤ budget`. -/
def within {C : CompCat} (cost : ∀ {x y : C.State}, C.Hom x y → Nat) (n : Nat) : Test C :=
  fun f => PLift (cost f ≤ n)

/-- Sequencing law combining two slack tests `P` and `Q` into `R`. -/
def ComposableTests {C : CompCat} (P Q R : Test C) : Type :=
  ∀ {x y z : C.State} (s : C.Hom x y) (t : C.Hom y z), P s → Q t → R (C.comp s t)

def ClosureUnderComposition {C : CompCat} (S : Test C) : Type :=
  ComposableTests S S S

def withinCompose {C : CompCat} (cost : ∀ {x y : C.State}, C.Hom x y → Nat)
    (subadd : ∀ {x y z : C.State} (s : C.Hom x y) (t : C.Hom y z),
      cost (C.comp s t) ≤ cost s + cost t)
    (m n : Nat) : ComposableTests (within cost m) (within cost n) (within cost (m + n)) :=
  fun s t ps qt => ⟨Nat.le_trans (subadd s t) (Nat.add_le_add ps.down qt.down)⟩

def undoableCompose (C : CompCat) : ClosureUnderComposition (undoable C) :=
  fun s t us ut =>
    { undo := C.comp ut.undo us.undo
      restores := by
        rw [← C.assoc (C.comp s t) ut.undo us.undo, undoRestoresRun C s t ut, us.restores] }

def MiddleCompatible {M : CompCat} (upperTest lowerTest : Test M) : Type :=
  ∀ {x y : M.State} (u : M.Hom x y), upperTest u → lowerTest u

/-- A computation equipped with a composition-closed notion of simple/silent slack. -/
structure SimpleComp where
  base          : CompCat
  simple        : Test base
  idSimple      : ∀ (x : base.State), simple (base.id x)
  composeSimple : ClosureUnderComposition simple

/-! ## 3. Crossings, Trips, & Returnability (`Towers.Crossability` & `Towers.Return`) -/

/-- Departure witness from `a` to a designated bridge state `depart d` within slack `S`. -/
structure Departure {Home Away : CompCat} (I : Journey Home Away)
    {D : Type} (depart : D → I.B.State) (S : Test Home) (a : Home.State) : Type where
  point : D
  step  : Home.Hom a (I.abstractState (depart point))
  ok    : S step

/-- Crossing witness carrying out a `Home` transition `f` via a bridge morphism `g` whose
`Away` projection passes `Q`. -/
structure Crossing {Home Away : CompCat} (I : Journey Home Away)
    {R : Type} (arrive : R → I.B.State) (Q : Test Away)
    (x : I.B.State) {z : Home.State} (f : Home.Hom (I.abstractState x) z) : Type where
  target    : R
  bridgeRun : I.B.Hom x (arrive target)
  awayOk    : Q (I.concreteHom bridgeRun)
  stateEq   : I.abstractState (arrive target) = z
  homEq     : stateEq ▸ I.abstractHom bridgeRun = f

/-- Reachability of an `arrive` crossing point after any `Home` transition from `depart x`. -/
def CrossingPointReachability {Home Away : CompCat} (I : Journey Home Away)
    {D R : Type} (depart : D → I.B.State) (arrive : R → I.B.State) (S : Test Home) : Type :=
  ∀ (x : D) {z : Home.State},
    Home.Hom (I.abstractState (depart x)) z → Departure I arrive S z

/-- Return trip from an `Away` run `f` starting at `x`: chooses an arrival point `y : R`,
a recovery slack continuation `k` passing `S`, and a bridge run `g` accounting for `f ≫ k`
(whose `Home` projection `I.abstractHom g` reports the exact meaning at `Home`). -/
structure Trip {Home Away : CompCat} (I : Journey Home Away)
    {R : Type} (arrive : R → I.B.State) (S : Test Away)
    (x : I.B.State) {z : Away.State} (f : Away.Hom (I.concreteState x) z) : Type where
  target     : R
  bridgeRun  : I.B.Hom x (arrive target)
  slack      : Away.Hom z (I.concreteState (arrive target))
  slackOk    : S slack
  accountsEq : I.concreteHom bridgeRun = Away.comp f slack

def ReturnabilityFrom {Home Away : CompCat} (I : Journey Home Away)
    {R : Type} (arrive : R → I.B.State) (S : Test Away) (x : I.B.State) : Type :=
  ∀ {z : Away.State} (f : Away.Hom (I.concreteState x) z), Trip I arrive S x f

def Returnability {Home Away : CompCat} (I : Journey Home Away)
    {D R : Type} (depart : D → I.B.State) (arrive : R → I.B.State) (S : Test Away) : Type :=
  ∀ (x : D), ReturnabilityFrom I arrive S (depart x)

def BudgetedReturnability {Home Away : CompCat} (I : Journey Home Away)
    {D R : Type} (depart : D → I.B.State) (arrive : R → I.B.State)
    (S budget : Test Away) : Type :=
  Returnability I depart arrive (fun k => S k × budget k)

def BoundedReturnability {Home Away : CompCat} (I : Journey Home Away)
    {D R : Type} (depart : D → I.B.State) (arrive : R → I.B.State)
    (S : Test Away) (cost : ∀ {x y : Away.State}, Away.Hom x y → Nat) : Type :=
  Σ (n : Nat), BudgetedReturnability I depart arrive S (within cost n)

def returnabilityToReachability {Home Away : CompCat} {I : Journey Home Away}
    {D R : Type} {depart : D → I.B.State} {arrive : R → I.B.State} {S : Test Away}
    (ret : Returnability I depart arrive S) :
    CrossingPointReachability I.converse depart arrive S :=
  fun x {_z} f =>
    let t := ret x f
    ⟨t.target, t.slack, t.slackOk⟩

/-! ## 4. Skew Implementations (`Towers.Skew.Base`) -/

/-- A skew implementation of abstract computation `A` by concrete computation `C` separates
`RealizationPoint` (where concrete runs start) and `ObservationPoint` (where concrete runs
are reported back to `A`), kept coherent by living inside one shared `bridge : Bridge A C`. -/
structure SkewImpl (A C : CompCat) where
  bridge           : Bridge A C
  RealizationPoint : Type
  ObservationPoint : Type
  realizeAt        : RealizationPoint → bridge.B.State
  observeAt        : ObservationPoint → bridge.B.State

namespace SkewImpl

variable {A C : CompCat} (I : SkewImpl A C)

def rAbstractState (r : I.RealizationPoint) : A.State :=
  I.bridge.abstractState (I.realizeAt r)

def rConcreteState (r : I.RealizationPoint) : C.State :=
  I.bridge.concreteState (I.realizeAt r)

def oAbstractState (o : I.ObservationPoint) : A.State :=
  I.bridge.abstractState (I.observeAt o)

def oConcreteState (o : I.ObservationPoint) : C.State :=
  I.bridge.concreteState (I.observeAt o)

/-- Observability: after any concrete transition `f` from `realizeAt r`, advance `C` by `S`-bounded
recovery slack `k` to an `ObservationPoint` `o` and return the bridge run explaining `f ≫ k`. -/
def Observability (S : Test C) : Type :=
  Returnability I.bridge I.realizeAt I.observeAt S

/-- Realizability: after any abstract request `f` from `observeAt o`, advance `A` by `S`-bounded
overshoot slack `k` to a `RealizationPoint` `r` and return the bridge run realizing `f ≫ k` in `C`. -/
def Realizability (S : Test A) : Type :=
  Returnability I.bridge.converse I.observeAt I.realizeAt S

def ObservationReachability (S : Test C) : Type :=
  CrossingPointReachability I.bridge.converse I.realizeAt I.observeAt S

def RealizationReachability (S : Test A) : Type :=
  CrossingPointReachability I.bridge I.observeAt I.realizeAt S

def observabilityToReachability {S : Test C} (obs : I.Observability S) :
    I.ObservationReachability S :=
  returnabilityToReachability obs

def realizabilityToReachability {S : Test A} (real : I.Realizability S) :
    I.RealizationReachability S :=
  returnabilityToReachability real

/-- Embed any synchronous `StraightImplementation` (`Bridge A C`) as a `SkewImpl A C`
where every bridge state serves as both a realization point and an observation point. -/
def fromStraight (B : Bridge A C) : SkewImpl A C where
  bridge := B
  RealizationPoint := B.B.State
  ObservationPoint := B.B.State
  realizeAt x := x
  observeAt x := x

end SkewImpl

/-! ## 5. Comma-Cospan Composition `(B₁ × B₂) ↓ Δ_M` (`Cospan.agda` & `Skew/Composition.agda`) -/

/-- A cospan `a → vertex ← x` in intermediate computation `M` recording a common future `vertex`. -/
structure Cospan (M : CompCat) (a x : M.State) : Type where
  vertex : M.State
  left   : M.Hom a vertex
  right  : M.Hom x vertex

/-- Niefield companion of `d : M.Hom a x`: `x` is already the common future (`a → x ← x`). -/
def companion {M : CompCat} {a x : M.State} (d : M.Hom a x) : Cospan M a x :=
  ⟨x, d, M.id x⟩

/-- Niefield conjoint of `u : M.Hom x a`: `a` is already the common future (`a → a ← x`). -/
def conjoint {M : CompCat} {a x : M.State} (u : M.Hom x a) : Cospan M a x :=
  ⟨a, M.id a, u⟩

/-- Morphism of cospans over foot transitions `p : a → b` and `q : x → y`: a forward advance
`advance : c₁.vertex → c₂.vertex` of the common future making both slack squares commute. -/
structure Cell {M : CompCat} {a b x y : M.State}
    (c₁ : Cospan M a x) (c₂ : Cospan M b y) (p : M.Hom a b) (q : M.Hom x y) : Type where
  advance : M.Hom c₁.vertex c₂.vertex
  leftSq  : M.comp c₁.left advance = M.comp p c₂.left
  rightSq : M.comp c₁.right advance = M.comp q c₂.right

/-- Objects of the comma category `(U.concreteLeg × L.abstractLeg) ↓ Δ_M`. -/
structure CommaCospanState {A M C : CompCat} (U : Bridge A M) (L : Bridge M C) : Type where
  upper  : U.B.State
  lower  : L.B.State
  cospan : Cospan M (U.concreteState upper) (L.abstractState lower)

/-- Morphisms of `(U.concreteLeg × L.abstractLeg) ↓ Δ_M`. -/
structure CommaCospanHom {A M C : CompCat} {U : Bridge A M} {L : Bridge M C}
    (s t : CommaCospanState U L) : Type where
  upperHom : U.B.Hom s.upper t.upper
  lowerHom : L.B.Hom s.lower t.lower
  cell     : Cell s.cospan t.cospan (U.concreteHom upperHom) (L.abstractHom lowerHom)

namespace CommaCospanHom

def id {A M C : CompCat} {U : Bridge A M} {L : Bridge M C}
    (s : CommaCospanState U L) : CommaCospanHom s s where
  upperHom := U.B.id s.upper
  lowerHom := L.B.id s.lower
  cell := {
    advance := M.id s.cospan.vertex
    leftSq := by
      rw [M.comp_id, U.concreteHom_id, M.id_comp]
    rightSq := by
      rw [M.comp_id, L.abstractHom_id, M.id_comp]
  }

def comp {A M C : CompCat} {U : Bridge A M} {L : Bridge M C}
    {x y z : CommaCospanState U L} (f : CommaCospanHom x y) (g : CommaCospanHom y z) :
    CommaCospanHom x z where
  upperHom := U.B.comp f.upperHom g.upperHom
  lowerHom := L.B.comp f.lowerHom g.lowerHom
  cell := {
    advance := M.comp f.cell.advance g.cell.advance
    leftSq := by
      rw [← M.assoc, f.cell.leftSq, M.assoc, g.cell.leftSq, ← M.assoc, U.concreteHom_comp]
    rightSq := by
      rw [← M.assoc, f.cell.rightSq, M.assoc, g.cell.rightSq, ← M.assoc, L.abstractHom_comp]
  }

theorem ext {A M C : CompCat} {U : Bridge A M} {L : Bridge M C}
    {s t : CommaCospanState U L} {f g : CommaCospanHom s t}
    (hu : f.upperHom = g.upperHom) (hl : f.lowerHom = g.lowerHom)
    (ha : f.cell.advance = g.cell.advance) : f = g := by
  rcases f with ⟨fu, fl, ⟨fa, _, _⟩⟩
  rcases g with ⟨gu, gl, ⟨ga, _, _⟩⟩
  dsimp only at hu hl ha
  subst hu; subst hl; subst ha
  rfl

end CommaCospanHom

/-- Compose `U : Bridge A M` and `L : Bridge M C` via `(U.concreteLeg × L.abstractLeg) ↓ Δ_M`. -/
def composeViaCospan {A M C : CompCat} (U : Bridge A M) (L : Bridge M C) : Bridge A C where
  B := {
    State := CommaCospanState U L
    Hom := CommaCospanHom
    id := CommaCospanHom.id
    comp := CommaCospanHom.comp
    id_comp f := CommaCospanHom.ext (U.B.id_comp f.upperHom) (L.B.id_comp f.lowerHom)
      (M.id_comp f.cell.advance)
    comp_id f := CommaCospanHom.ext (U.B.comp_id f.upperHom) (L.B.comp_id f.lowerHom)
      (M.comp_id f.cell.advance)
    assoc f g h := CommaCospanHom.ext (U.B.assoc f.upperHom g.upperHom h.upperHom)
      (L.B.assoc f.lowerHom g.lowerHom h.lowerHom)
      (M.assoc f.cell.advance g.cell.advance h.cell.advance)
  }
  abstractLeg := {
    mapState s := U.abstractState s.upper
    mapHom f := U.abstractHom f.upperHom
    map_id s := U.abstractHom_id s.upper
    map_comp f g := U.abstractHom_comp f.upperHom g.upperHom
  }
  concreteLeg := {
    mapState s := L.concreteState s.lower
    mapHom f := L.concreteHom f.lowerHom
    map_id s := L.concreteHom_id s.lower
    map_comp f g := L.concreteHom_comp f.lowerHom g.lowerHom
  }

/-- Composite realization point of `U : SkewImpl A M` stacked over `L : SkewImpl M C`:
at realization `L` is at the common future and `U` advances via `ul` passing `toRealization`. -/
structure StackRealizationPoint {A M C : CompCat}
    (U : SkewImpl A M) (L : SkewImpl M C) (toRealization : Test M) : Type where
  lowerPt : L.RealizationPoint
  upperPt : U.RealizationPoint
  slack   : M.Hom (U.rConcreteState upperPt) (L.rAbstractState lowerPt)
  ok      : toRealization slack

/-- Composite observation point of `U : SkewImpl A M` stacked over `L : SkewImpl M C`:
at observation `U` is at the common future and `L` advances via `lu` passing `toObservation`. -/
structure StackObservationPoint {A M C : CompCat}
    (U : SkewImpl A M) (L : SkewImpl M C) (toObservation : Test M) : Type where
  lowerPt : L.ObservationPoint
  upperPt : U.ObservationPoint
  slack   : M.Hom (L.oAbstractState lowerPt) (U.oConcreteState upperPt)
  ok      : toObservation slack

/-- Stack two skew implementations `U : SkewImpl A M` and `L : SkewImpl M C` via `(B₁ × B₂) ↓ Δ_M`. -/
def SkewImpl.stack {A M C : CompCat}
    (U : SkewImpl A M) (L : SkewImpl M C)
    (toObservation toRealization : Test M) : SkewImpl A C where
  bridge := composeViaCospan U.bridge L.bridge
  RealizationPoint := StackRealizationPoint U L toRealization
  ObservationPoint := StackObservationPoint U L toObservation
  realizeAt r := CommaCospanState.mk (U.realizeAt r.upperPt) (L.realizeAt r.lowerPt) (companion r.slack)
  observeAt o := CommaCospanState.mk (U.observeAt o.upperPt) (L.observeAt o.lowerPt) (conjoint o.slack)

/-- Stack two skew implementations with unrestricted intermediate slack. -/
def composeSkew {A M C : CompCat}
    (U : SkewImpl A M) (L : SkewImpl M C) : SkewImpl A C :=
  U.stack L (anySlack M) (anySlack M)

/-! ## 6. Constructive Interpretability & Progress Signatures (`Skew/Interpretability` & `Progress`) -/

namespace SkewImpl

variable {A C : CompCat} (I : SkewImpl A C)

/-- Computable lift of a concrete roundtrip `f` between fixed crossing points `r` and `o`. -/
structure ConcreteLift (r : I.RealizationPoint) (o : I.ObservationPoint)
    (f : C.Hom (I.rConcreteState r) (I.oConcreteState o)) : Type where
  bridgeRun  : I.bridge.B.Hom (I.realizeAt r) (I.observeAt o)
  concreteEq : I.bridge.concreteHom bridgeRun = f

/-- Chosen bridge lift for every concrete roundtrip from `R` to `O`. -/
def SplitWeakInterpretability : Type :=
  ∀ (r : I.RealizationPoint) (o : I.ObservationPoint)
    (f : C.Hom (I.rConcreteState r) (I.oConcreteState o)),
    I.ConcreteLift r o f

/-- Any two bridge lifts of the same concrete roundtrip agree on their abstract transition. -/
def Agreement : Prop :=
  ∀ {r : I.RealizationPoint} {o : I.ObservationPoint}
    (g k : I.bridge.B.Hom (I.realizeAt r) (I.observeAt o)),
    I.bridge.concreteHom g = I.bridge.concreteHom k →
    I.bridge.abstractHom g = I.bridge.abstractHom k

/-- Constructive interpretability: computable lift + abstract agreement. -/
structure SplitInterpretability : Type where
  lift  : I.SplitWeakInterpretability
  agree : I.Agreement

/-- Extract the abstract meaning of a concrete roundtrip `R → O` directly in `Type`. -/
def interpret (si : I.SplitInterpretability)
    (r : I.RealizationPoint) (o : I.ObservationPoint)
    (f : C.Hom (I.rConcreteState r) (I.oConcreteState o)) :
    A.Hom (I.rAbstractState r) (I.oAbstractState o) :=
  I.bridge.abstractHom (si.lift r o f).bridgeRun

/-- Faithful interpretability: every concrete roundtrip `R → O` has a unique bridge lift. -/
structure FaithfulInterpretability : Type where
  lift   : I.SplitWeakInterpretability
  unique : ∀ {r : I.RealizationPoint} {o : I.ObservationPoint}
             {f : C.Hom (I.rConcreteState r) (I.oConcreteState o)}
             (l : I.ConcreteLift r o f),
             l = lift r o f

def FaithfulInterpretability.toSplit (fi : I.FaithfulInterpretability) :
    I.SplitInterpretability where
  lift := fi.lift
  agree {r} {o} g k hEq := by
    let lg : I.ConcreteLift r o (I.bridge.concreteHom k) := ⟨g, hEq⟩
    let lk : I.ConcreteLift r o (I.bridge.concreteHom k) := ⟨k, rfl⟩
    have hSame : lg = lk := (fi.unique lg).trans (fi.unique lk).symm
    exact congrArg (fun x => I.bridge.abstractHom x.bridgeRun) hSame

/-- Next admissible observation from concrete state `c` under slack test `up`. -/
def NextObservation (up : Test C) (c : C.State) : Type :=
  Departure I.bridge.converse I.observeAt up c

def UniqueNextObservation (up : Test C) : Prop :=
  ∀ (c : C.State) (x y : I.NextObservation up c), x = y

structure StrongInterpretability (up : Test C) : Type where
  uniqueNext : I.UniqueNextObservation up
  faithful   : I.FaithfulInterpretability

end SkewImpl

/-- Progress specification on a computation category `A` (`Towers.Liveness.Progress`). -/
structure Progress (A : CompCat) where
  isProgress      : ∀ {x y : A.State}, A.Hom x y → Prop
  id_not_progress : ∀ (x : A.State), ¬ isProgress (A.id x)
  trans_left      : ∀ {x y z : A.State} (f : A.Hom x y) (g : A.Hom y z),
                      isProgress g → isProgress (A.comp f g)
  trans_right     : ∀ {x y z : A.State} (f : A.Hom x y) (g : A.Hom y z),
                      isProgress f → isProgress (A.comp f g)

namespace Progress

variable {A : CompCat} (P : Progress A)

def isStuttering {x y : A.State} (f : A.Hom x y) : Prop :=
  ¬ P.isProgress f

def Running (x : A.State) : Type :=
  Σ (y : A.State) (f : A.Hom x y), PLift (P.isProgress f)

def Halted (x : A.State) : Prop :=
  P.Running x → False

theorem undoable_stutters {x y : A.State} (f : A.Hom x y) (u : Undoable A f) :
    P.isStuttering f :=
  fun hp => P.id_not_progress x (u.restores ▸ P.trans_right f u.undo hp)

end Progress

/-! ## 7. Non-Vacuous Parallel Two-Flag Witness (`DisjointCrossingPoints.ParallelTasks`) -/

/-- Monotone two-flag computation `(Bool × Bool)` where flags can be set (`false → true`)
and never cleared: `(true, false)` and `(false, true)` cannot reach each other, yet both
reach common future `(true, true)` in `(B₁ × B₂) ↓ Δ_M`. -/
def twoFlagCat : CompCat where
  State := Bool × Bool
  Hom s t := PLift ((s.1 = true → t.1 = true) ∧ (s.2 = true → t.2 = true))
  id _ := PLift.up ⟨fun h => h, fun h => h⟩
  comp f g := PLift.up ⟨fun h => g.down.1 (f.down.1 h), fun h => g.down.2 (f.down.2 h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Closed witness exhibiting an in-flight `(B₁ × B₂) ↓ Δ_M` state whose upper layer is at
`(true, false)` and lower layer is at `(false, true)`: neither layer is ahead of the other
(no morphism exists in either direction!), yet both join cleanly at `(true, true)` and advance
from `(false, false)` to `(true, true)`. -/
theorem twoFlag_parallel_skew_witness :
    let idSkew := SkewImpl.fromStraight (Bridge.idBridge twoFlagCat)
    let stacked := composeSkew idSkew idSkew
    let midU : twoFlagCat.State := (true, false)
    let midL : twoFlagCat.State := (false, true)
    (twoFlagCat.Hom midU midL → False) ∧
    (twoFlagCat.Hom midL midU → False) ∧
    ∃ (inFlight : stacked.bridge.B.State)
      (r0 : stacked.RealizationPoint)
      (o1 : stacked.ObservationPoint),
      stacked.rAbstractState r0 = (false, false) ∧
      stacked.rConcreteState r0 = (false, false) ∧
      inFlight.upper = midU ∧ inFlight.lower = midL ∧
      inFlight.cospan.vertex = (true, true) ∧
      stacked.oAbstractState o1 = (true, true) ∧
      stacked.oConcreteState o1 = (true, true) ∧
      Nonempty (stacked.bridge.B.Hom (stacked.realizeAt r0) inFlight) ∧
      Nonempty (stacked.bridge.B.Hom inFlight (stacked.observeAt o1)) := by
  intro idSkew stacked midU midL
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hf : false = true := h.down.1 rfl
    cases hf
  · intro h
    have hf : false = true := h.down.2 rfl
    cases hf
  · let setFirst : twoFlagCat.Hom (false, false) (true, false) :=
      PLift.up ⟨fun h => False.elim (Bool.false_ne_true h), fun h => h⟩
    let setSecond : twoFlagCat.Hom (false, false) (false, true) :=
      PLift.up ⟨fun h => h, fun h => False.elim (Bool.false_ne_true h)⟩
    let finishU : twoFlagCat.Hom (true, false) (true, true) :=
      PLift.up ⟨fun _ => rfl, fun _ => rfl⟩
    let finishL : twoFlagCat.Hom (false, true) (true, true) :=
      PLift.up ⟨fun _ => rfl, fun _ => rfl⟩
    let setBoth : twoFlagCat.Hom (false, false) (true, true) :=
      PLift.up ⟨fun _ => rfl, fun _ => rfl⟩
    let inFlight : CommaCospanState idSkew.bridge idSkew.bridge :=
      CommaCospanState.mk midU midL ⟨(true, true), finishU, finishL⟩
    let r0 : StackRealizationPoint idSkew idSkew (anySlack twoFlagCat) :=
      ⟨(false, false), (false, false), twoFlagCat.id (false, false), PUnit.unit⟩
    let o1 : StackObservationPoint idSkew idSkew (anySlack twoFlagCat) :=
      ⟨(true, true), (true, true), twoFlagCat.id (true, true), PUnit.unit⟩
    refine ⟨inFlight, r0, o1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact ⟨CommaCospanHom.mk setFirst setSecond {
        advance := setBoth
        leftSq := rfl
        rightSq := rfl
      }⟩
    · exact ⟨CommaCospanHom.mk finishU finishL {
        advance := twoFlagCat.id (true, true)
        leftSq := rfl
        rightSq := rfl
      }⟩

/-- `SkewImpl.fromStraight (Bridge.idBridge twoFlagCat)` satisfies both abstract `Agreement`
and `UniqueNextObservation` under `noSlack twoFlagCat`. -/
theorem twoFlag_strong_interpretability_witness :
    (SkewImpl.fromStraight (Bridge.idBridge twoFlagCat)).Agreement ∧
    (SkewImpl.fromStraight (Bridge.idBridge twoFlagCat)).UniqueNextObservation (noSlack twoFlagCat) := by
  refine ⟨fun _ _ h => h, fun c x y => ?_⟩
  rcases x with ⟨px, sx, hOx⟩
  rcases y with ⟨py, sy, hOy⟩
  rcases hOx with ⟨hEqX, hHomX⟩
  rcases hOy with ⟨hEqY, hHomY⟩
  dsimp only [SkewImpl.fromStraight, Bridge.idBridge, Bridge.converse, Bridge.abstractState,
    CompFunctor.id] at hEqX hEqY hHomX hHomY
  cases hEqX
  cases hEqY
  cases hHomX
  cases hHomY
  rfl

end Aurora.Meta.SkewTower

end
