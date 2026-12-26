module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.SkewTower.Base

/-!
# `Aurora.Meta.SkewTower.Compose` — Niefield Roundtrip Cell Equivalences, Stack Composition, Interpretability, Pullback-to-Cospan Inclusion, & 3-Layer Associativity

Constructive `Type`-valued composition theory for `SkewImpl` on top of `Aurora.Meta.SkewTower.Base`:

1. **Niefield Roundtrip Cell Equivalences**:
   - `companionCompanion`, `companionConjoint` (`abstractRoundtripViaConcrete`),
     `conjointCompanion` (`concreteRoundtripViaAbstract`), and `conjointConjoint`, each with
     computable `toEq` and `ofEq` inverses (the identity cospan leg uniquely forces the common-future
     vertex advance in `Type` without inspecting the `Prop` commutation proof) plus `Residual`
     cospan completion (`residualFromCells`).
2. **Stack Composition & Constructive Interpretability**:
   - `observabilityCompose` and `realizabilityCompose` over `(B₁ × B₂) ↓ Δ_M`;
   - `stackSplitWeakInterpretability`, `stackAgreement`, `stackSplitInterpretability`,
     `stackFaithfulInterpretability`, `uniqueNextObservationCompose`, `stackStrongInterpretability`,
     and `strongInterpretabilityId`.
3. **Pullback-to-Cospan Comparison & Straight Completion**:
   - Fully faithful inclusion functor `pullbackInclusion` (`pullbackHomIso`) from
     `Bridge.pullbackBridge U L` into `composeViaCospan U L`, identifying skew runs between exact
     synchronized endpoints with straight pullback runs, together with `completeObservation`
     discharging final observation slack via `StrongRealizability`.
4. **3-Layer Associativity**:
   - Mutual-inverse functors `regroup` and `undo` between `((U.stack V).stack L)` and
     `(U.stack (V.stack L))`, crossing-point isomorphisms `realizationAssoc` and `observationAssoc`,
     and exact roundtrip agreement theorems `observationsAgree` and `realizationsAgree`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.match.sparseCases false

namespace Aurora.Meta.SkewTower

/-! ## 1. Constructive `Type` Isomorphisms & Extensionality Helpers -/

/-- Constructive isomorphism between two `Type` carriers with explicit two-sided inverses. -/
structure TypeIso (α β : Type) : Type where
  toFun    : α → β
  invFun   : β → α
  rightInv : ∀ (b : β), toFun (invFun b) = b
  leftInv  : ∀ (a : α), invFun (toFun a) = a

namespace TypeIso

def refl (α : Type) : TypeIso α α where
  toFun x := x
  invFun x := x
  rightInv _ := rfl
  leftInv _ := rfl

def symm {α β : Type} (e : TypeIso α β) : TypeIso β α where
  toFun := e.invFun
  invFun := e.toFun
  rightInv := e.leftInv
  leftInv := e.rightInv

def trans {α β γ : Type} (e₁ : TypeIso α β) (e₂ : TypeIso β γ) : TypeIso α γ where
  toFun x := e₂.toFun (e₁.toFun x)
  invFun z := e₁.invFun (e₂.invFun z)
  rightInv z := (congrArg e₂.toFun (e₁.rightInv (e₂.invFun z))).trans (e₂.rightInv z)
  leftInv x := (congrArg e₁.invFun (e₂.leftInv (e₁.toFun x))).trans (e₁.leftInv x)

end TypeIso

/-- Constructive bijection in `Type` between a `Type` cell witness `α` (whose underlying advance
morphism is forced uniquely by structure) and a characterizing `Prop` equation `P`. -/
structure CellEqIso (α : Type) (P : Prop) : Type where
  toEq      : α → P
  ofEq      : P → α
  toEq_ofEq : ∀ (h : P), toEq (ofEq h) = h
  ofEq_toEq : ∀ (c : α), ofEq (toEq c) = c

def CellEqIso.toTypeIso {α : Type} {P : Prop} (iso : CellEqIso α P) :
    TypeIso α (PLift P) where
  toFun c := PLift.up (iso.toEq c)
  invFun h := iso.ofEq h.down
  rightInv h := by
    cases h
    rfl
  leftInv c := iso.ofEq_toEq c

theorem Cell.ext {M : CompCat} {a b x y : M.State}
    {c₁ : Cospan M a x} {c₂ : Cospan M b y} {p : M.Hom a b} {q : M.Hom x y}
    {m₁ m₂ : Cell c₁ c₂ p q} (h : m₁.advance = m₂.advance) : m₁ = m₂ := by
  cases m₁
  cases m₂
  dsimp only at h
  subst h
  rfl

theorem SkewImpl.ConcreteLift.ext {A C : CompCat} {I : SkewImpl A C}
    {r : I.RealizationPoint} {o : I.ObservationPoint}
    {f : C.Hom (I.rConcreteState r) (I.oConcreteState o)}
    {l₁ l₂ : I.ConcreteLift r o f} (h : l₁.bridgeRun = l₂.bridgeRun) : l₁ = l₂ := by
  cases l₁
  cases l₂
  dsimp only at h
  subst h
  rfl

/-! ## 2. Niefield Companion/Conjoint Cell Equivalences & Residual Completion -/

/-- `Cell (companion d) (companion e) p q ↔ d ≫ q = p ≫ e` (`Cospan.agda`: `companionCompanion`). -/
def companionCompanion {M : CompCat} {a b x y : M.State}
    (d : M.Hom a x) (e : M.Hom b y) (p : M.Hom a b) (q : M.Hom x y) :
    CellEqIso (Cell (companion d) (companion e) p q) (M.comp d q = M.comp p e) where
  toEq c :=
    have hAdv : c.advance = q :=
      (M.id_comp c.advance).symm.trans (c.rightSq.trans (M.comp_id q))
    (congrArg (M.comp d) hAdv.symm).trans c.leftSq
  ofEq h := {
    advance := q
    leftSq := h
    rightSq := (M.id_comp q).trans (M.comp_id q).symm
  }
  toEq_ofEq _ := rfl
  ofEq_toEq c :=
    Cell.ext ((M.id_comp c.advance).symm.trans (c.rightSq.trans (M.comp_id q))).symm

/-- `Cell (companion ul) (conjoint l'u') p q ↔ (ul ≫ q) ≫ l'u' = p` (`companionConjoint`). -/
def companionConjoint {M : CompCat} {a b x y : M.State}
    (ul : M.Hom a x) (l'u' : M.Hom y b) (p : M.Hom a b) (q : M.Hom x y) :
    CellEqIso (Cell (companion ul) (conjoint l'u') p q) (M.comp (M.comp ul q) l'u' = p) where
  toEq c :=
    have hAdv : c.advance = M.comp q l'u' :=
      (M.id_comp c.advance).symm.trans c.rightSq
    (M.assoc ul q l'u').trans ((congrArg (M.comp ul) hAdv.symm).trans (c.leftSq.trans (M.comp_id p)))
  ofEq h := {
    advance := M.comp q l'u'
    leftSq := (M.assoc ul q l'u').symm.trans (h.trans (M.comp_id p).symm)
    rightSq := M.id_comp (M.comp q l'u')
  }
  toEq_ofEq _ := rfl
  ofEq_toEq c :=
    Cell.ext ((M.id_comp c.advance).symm.trans c.rightSq).symm

/-- `Cell (conjoint lu) (companion u'l') p q ↔ (lu ≫ p) ≫ u'l' = q` (`conjointCompanion`). -/
def conjointCompanion {M : CompCat} {a b x y : M.State}
    (lu : M.Hom x a) (u'l' : M.Hom b y) (p : M.Hom a b) (q : M.Hom x y) :
    CellEqIso (Cell (conjoint lu) (companion u'l') p q) (M.comp (M.comp lu p) u'l' = q) where
  toEq c :=
    have hAdv : c.advance = M.comp p u'l' :=
      (M.id_comp c.advance).symm.trans c.leftSq
    (M.assoc lu p u'l').trans ((congrArg (M.comp lu) hAdv.symm).trans (c.rightSq.trans (M.comp_id q)))
  ofEq h := {
    advance := M.comp p u'l'
    leftSq := M.id_comp (M.comp p u'l')
    rightSq := (M.assoc lu p u'l').symm.trans (h.trans (M.comp_id q).symm)
  }
  toEq_ofEq _ := rfl
  ofEq_toEq c :=
    Cell.ext ((M.id_comp c.advance).symm.trans c.leftSq).symm

/-- `Cell (conjoint u) (conjoint v) p q ↔ u ≫ p = q ≫ v` (`conjointConjoint`). -/
def conjointConjoint {M : CompCat} {a b x y : M.State}
    (u : M.Hom x a) (v : M.Hom y b) (p : M.Hom a b) (q : M.Hom x y) :
    CellEqIso (Cell (conjoint u) (conjoint v) p q) (M.comp u p = M.comp q v) where
  toEq c :=
    have hAdv : c.advance = p :=
      (M.id_comp c.advance).symm.trans (c.leftSq.trans (M.comp_id p))
    (congrArg (M.comp u) hAdv.symm).trans c.rightSq
  ofEq h := {
    advance := p
    leftSq := (M.id_comp p).trans (M.comp_id p).symm
    rightSq := h
  }
  toEq_ofEq _ := rfl
  ofEq_toEq c :=
    Cell.ext ((M.id_comp c.advance).symm.trans (c.leftSq.trans (M.comp_id p))).symm

/-- Chosen cospan completion of a diverging span `x ← a → b` with `Q`-admissible right leg. -/
structure Residual {M : CompCat} (Q : Test M) {a x b : M.State}
    (p : M.Hom a x) (f : M.Hom a b) : Type where
  vertex : M.State
  left   : M.Hom x vertex
  right  : M.Hom b vertex
  ok     : Q right
  comm   : M.comp p left = M.comp f right

/-- Companion-cell presentation of `Residual Q p f`. -/
structure ResidualCell {M : CompCat} (Q : Test M) {a x b : M.State}
    (p : M.Hom a x) (f : M.Hom a b) : Type where
  vertex : M.State
  left   : M.Hom x vertex
  right  : M.Hom b vertex
  ok     : Q right
  cell   : Cell (companion p) (companion right) f left

def residualId {M : CompCat} (Q : Test M)
    (ids : ∀ (u : M.State), Q (M.id u)) {a b : M.State} (f : M.Hom a b) :
    Residual Q (M.id a) f where
  vertex := b
  left := f
  right := M.id b
  ok := ids b
  comm := (M.id_comp f).trans (M.comp_id f).symm

def residualFromCells {M : CompCat} (Q : Test M) {a x b : M.State}
    (p : M.Hom a x) (f : M.Hom a b) :
    TypeIso (ResidualCell Q p f) (Residual Q p f) where
  toFun rc := ⟨rc.vertex, rc.left, rc.right, rc.ok, (companionCompanion p rc.right f rc.left).toEq rc.cell⟩
  invFun r := ⟨r.vertex, r.left, r.right, r.ok, (companionCompanion p r.right f r.left).ofEq r.comm⟩
  rightInv r := by
    cases r
    rfl
  leftInv rc := by
    rcases rc with ⟨v, l, r, ok, cell⟩
    dsimp only
    exact congrArg (ResidualCell.mk v l r ok) ((companionCompanion p r f l).ofEq_toEq cell)

/-! ## 3. Stack Roundtrips & Composition of `Observability` and `Realizability` -/

section StackComposition

variable {A M C : CompCat} (U : SkewImpl A M) (L : SkewImpl M C)

/-- Roundtrip from `A` through `C` and back (`R → O` cell characterization). -/
def abstractRoundtripViaConcrete {u u' : U.bridge.B.State} {l l' : L.bridge.B.State}
    (ul : M.Hom (U.bridge.concreteState u) (L.bridge.abstractState l))
    (l'u' : M.Hom (L.bridge.abstractState l') (U.bridge.concreteState u'))
    (uu' : U.bridge.B.Hom u u') (ll' : L.bridge.B.Hom l l') :
    CellEqIso
      (Cell (companion ul) (conjoint l'u') (U.bridge.concreteHom uu') (L.bridge.abstractHom ll'))
      (M.comp (M.comp ul (L.bridge.abstractHom ll')) l'u' = U.bridge.concreteHom uu') :=
  companionConjoint ul l'u' (U.bridge.concreteHom uu') (L.bridge.abstractHom ll')

/-- Build a composite `(B₁ × B₂) ↓ Δ_M` morphism from `companion ul` to `conjoint l'u'`. -/
def buildAbstractRoundtripViaConcrete {u u' : U.bridge.B.State} {l l' : L.bridge.B.State}
    (ul : M.Hom (U.bridge.concreteState u) (L.bridge.abstractState l))
    (l'u' : M.Hom (L.bridge.abstractState l') (U.bridge.concreteState u'))
    (uu' : U.bridge.B.Hom u u') (ll' : L.bridge.B.Hom l l')
    (eq : U.bridge.concreteHom uu' = M.comp (M.comp ul (L.bridge.abstractHom ll')) l'u') :
    CommaCospanHom
      (CommaCospanState.mk u l (companion ul))
      (CommaCospanState.mk u' l' (conjoint l'u')) where
  upperHom := uu'
  lowerHom := ll'
  cell := (abstractRoundtripViaConcrete U L ul l'u' uu' ll').ofEq eq.symm

/-- Roundtrip from `C` through `A` and back (`O → R` cell characterization). -/
def concreteRoundtripViaAbstract {u u' : U.bridge.B.State} {l l' : L.bridge.B.State}
    (lu : M.Hom (L.bridge.abstractState l) (U.bridge.concreteState u))
    (u'l' : M.Hom (U.bridge.concreteState u') (L.bridge.abstractState l'))
    (uu' : U.bridge.B.Hom u u') (ll' : L.bridge.B.Hom l l') :
    CellEqIso
      (Cell (conjoint lu) (companion u'l') (U.bridge.concreteHom uu') (L.bridge.abstractHom ll'))
      (M.comp (M.comp lu (U.bridge.concreteHom uu')) u'l' = L.bridge.abstractHom ll') :=
  conjointCompanion lu u'l' (U.bridge.concreteHom uu') (L.bridge.abstractHom ll')

/-- Build a composite `(B₁ × B₂) ↓ Δ_M` morphism from `conjoint lu` to `companion u'l'`. -/
def buildConcreteRoundtripViaAbstract {u u' : U.bridge.B.State} {l l' : L.bridge.B.State}
    (lu : M.Hom (L.bridge.abstractState l) (U.bridge.concreteState u))
    (u'l' : M.Hom (U.bridge.concreteState u') (L.bridge.abstractState l'))
    (uu' : U.bridge.B.Hom u u') (ll' : L.bridge.B.Hom l l')
    (eq : L.bridge.abstractHom ll' = M.comp (M.comp lu (U.bridge.concreteHom uu')) u'l') :
    CommaCospanHom
      (CommaCospanState.mk u l (conjoint lu))
      (CommaCospanState.mk u' l' (companion u'l')) where
  upperHom := uu'
  lowerHom := ll'
  cell := (concreteRoundtripViaAbstract U L lu u'l' uu' ll').ofEq eq.symm

/-- `Observability` composes across `U.stack L toObs toReal` within `L`'s concrete budget `S`. -/
def observabilityCompose (toObs toReal : Test M) {S : Test C}
    (hi : U.Observability toObs) (lo : L.Observability S) :
    (U.stack L toObs toReal).Observability S :=
  fun r {_z} f =>
    let tL := lo r.lowerPt f
    let tU := hi r.upperPt (M.comp r.slack (L.bridge.abstractHom tL.bridgeRun))
    { target := ⟨tL.target, tU.target, tU.slack, tU.slackOk⟩
      bridgeRun := buildAbstractRoundtripViaConcrete U L r.slack tU.slack
        tU.bridgeRun tL.bridgeRun tU.accountsEq
      slack := tL.slack
      slackOk := tL.slackOk
      accountsEq := tL.accountsEq }

/-- `Realizability` composes across `U.stack L toObs toReal` within `U`'s abstract budget `S`. -/
def realizabilityCompose (toObs toReal : Test M) {S : Test A}
    (hi : U.Realizability S) (lo : L.Realizability toReal) :
    (U.stack L toObs toReal).Realizability S :=
  fun o {_z} f =>
    let tU := hi o.upperPt f
    let tL := lo o.lowerPt (M.comp o.slack (U.bridge.concreteHom tU.bridgeRun))
    { target := ⟨tL.target, tU.target, tL.slack, tL.slackOk⟩
      bridgeRun := buildConcreteRoundtripViaAbstract U L o.slack tL.slack
        tU.bridgeRun tL.bridgeRun tL.accountsEq
      slack := tU.slack
      slackOk := tU.slackOk
      accountsEq := tU.accountsEq }

/-! ## 4. Constructive Interpretability Composition -/

/-- `SplitWeakInterpretability` composes across `U.stack L up down`. -/
def stackSplitWeakInterpretability (up down : Test M)
    (hi : U.SplitWeakInterpretability) (lo : L.SplitWeakInterpretability) :
    (U.stack L up down).SplitWeakInterpretability :=
  fun r o f =>
    let lL := lo r.lowerPt o.lowerPt f
    let lU := hi r.upperPt o.upperPt
      (M.comp (M.comp r.slack (L.bridge.abstractHom lL.bridgeRun)) o.slack)
    { bridgeRun := buildAbstractRoundtripViaConcrete U L r.slack o.slack
        lU.bridgeRun lL.bridgeRun lU.concreteEq
      concreteEq := lL.concreteEq }

/-- `Agreement` composes across `U.stack L up down`. -/
theorem stackAgreement (up down : Test M)
    (aU : U.Agreement) (aL : L.Agreement) :
    (U.stack L up down).Agreement := by
  intro r o g k hEq
  have hMid : L.bridge.abstractHom g.lowerHom = L.bridge.abstractHom k.lowerHom :=
    aL g.lowerHom k.lowerHom hEq
  have hEqG : M.comp (M.comp r.slack (L.bridge.abstractHom g.lowerHom)) o.slack =
      U.bridge.concreteHom g.upperHom :=
    (abstractRoundtripViaConcrete U L r.slack o.slack g.upperHom g.lowerHom).toEq g.cell
  have hEqK : M.comp (M.comp r.slack (L.bridge.abstractHom k.lowerHom)) o.slack =
      U.bridge.concreteHom k.upperHom :=
    (abstractRoundtripViaConcrete U L r.slack o.slack k.upperHom k.lowerHom).toEq k.cell
  have hCongr :
      M.comp (M.comp r.slack (L.bridge.abstractHom g.lowerHom)) o.slack =
      M.comp (M.comp r.slack (L.bridge.abstractHom k.lowerHom)) o.slack :=
    congrArg (fun n => M.comp (M.comp r.slack n) o.slack) hMid
  have hUpperConcrete : U.bridge.concreteHom g.upperHom = U.bridge.concreteHom k.upperHom :=
    hEqG.symm.trans (hCongr.trans hEqK)
  exact aU g.upperHom k.upperHom hUpperConcrete

/-- `SplitInterpretability` composes across `U.stack L up down`. -/
def stackSplitInterpretability (up down : Test M)
    (hi : U.SplitInterpretability) (lo : L.SplitInterpretability) :
    (U.stack L up down).SplitInterpretability where
  lift := stackSplitWeakInterpretability U L up down hi.lift lo.lift
  agree := stackAgreement U L up down hi.agree lo.agree

/-- `FaithfulInterpretability` composes across `U.stack L up down`. -/
def stackFaithfulInterpretability (up down : Test M)
    (hi : U.FaithfulInterpretability) (lo : L.FaithfulInterpretability) :
    (U.stack L up down).FaithfulInterpretability where
  lift := stackSplitWeakInterpretability U L up down hi.lift lo.lift
  unique {r} {o} {f} l := by
    rcases l with ⟨g, pf⟩
    have hL : (⟨g.lowerHom, pf⟩ : L.ConcreteLift r.lowerPt o.lowerPt f) =
        lo.lift r.lowerPt o.lowerPt f :=
      lo.unique ⟨g.lowerHom, pf⟩
    have hLower : g.lowerHom = (lo.lift r.lowerPt o.lowerPt f).bridgeRun :=
      congrArg SkewImpl.ConcreteLift.bridgeRun hL
    have hRound : U.bridge.concreteHom g.upperHom =
        M.comp (M.comp r.slack (L.bridge.abstractHom (lo.lift r.lowerPt o.lowerPt f).bridgeRun)) o.slack := by
      rw [← hLower]
      exact ((abstractRoundtripViaConcrete U L r.slack o.slack g.upperHom g.lowerHom).toEq g.cell).symm
    let targetM := M.comp (M.comp r.slack (L.bridge.abstractHom (lo.lift r.lowerPt o.lowerPt f).bridgeRun)) o.slack
    have hU : (⟨g.upperHom, hRound⟩ : U.ConcreteLift r.upperPt o.upperPt targetM) =
        hi.lift r.upperPt o.upperPt targetM :=
      hi.unique ⟨g.upperHom, hRound⟩
    have hUpper : g.upperHom = (hi.lift r.upperPt o.upperPt targetM).bridgeRun :=
      congrArg SkewImpl.ConcreteLift.bridgeRun hU
    apply SkewImpl.ConcreteLift.ext
    refine CommaCospanHom.ext hUpper hLower ?_
    have hCellAdv : g.cell.advance = M.comp (L.bridge.abstractHom g.lowerHom) o.slack :=
      (M.id_comp g.cell.advance).symm.trans g.cell.rightSq
    rw [hCellAdv, hLower]
    rfl

/-- `UniqueNextObservation` composes across `U.stack L up down`. -/
theorem uniqueNextObservationCompose (up down : Test M) (outerUp : Test C)
    (hi : U.UniqueNextObservation up) (lo : L.UniqueNextObservation outerUp) :
    (U.stack L up down).UniqueNextObservation outerUp := by
  intro c x y
  rcases x with ⟨⟨oLx, oUx, sMx, okMx⟩, stepCx, okCx⟩
  rcases y with ⟨⟨oLy, oUy, sMy, okMy⟩, stepCy, okCy⟩
  have hLo : (⟨oLx, stepCx, okCx⟩ : L.NextObservation outerUp c) = ⟨oLy, stepCy, okCy⟩ :=
    lo c ⟨oLx, stepCx, okCx⟩ ⟨oLy, stepCy, okCy⟩
  cases hLo
  have hHi : (⟨oUx, sMx, okMx⟩ : U.NextObservation up (L.oAbstractState oLx)) = ⟨oUy, sMy, okMy⟩ :=
    hi (L.oAbstractState oLx) ⟨oUx, sMx, okMx⟩ ⟨oUy, sMy, okMy⟩
  cases hHi
  rfl

/-- `StrongInterpretability` composes across `U.stack L up down`. -/
def stackStrongInterpretability (up down : Test M) (outerUp : Test C)
    (hi : U.StrongInterpretability up) (lo : L.StrongInterpretability outerUp) :
    (U.stack L up down).StrongInterpretability outerUp where
  uniqueNext := uniqueNextObservationCompose U L up down outerUp hi.uniqueNext lo.uniqueNext
  faithful := stackFaithfulInterpretability U L up down hi.faithful lo.faithful

end StackComposition

/-- Identity straight implementation satisfies `StrongInterpretability` under `noSlack`. -/
def strongInterpretabilityId (C : CompCat) :
    (SkewImpl.fromStraight (Bridge.idBridge C)).StrongInterpretability (noSlack C) where
  uniqueNext := by
    intro c x y
    rcases x with ⟨px, sx, ⟨hPx, hSx⟩⟩
    rcases y with ⟨py, sy, ⟨hPy, hSy⟩⟩
    dsimp only [SkewImpl.fromStraight, Bridge.idBridge, Bridge.converse,
      Bridge.abstractState, CompFunctor.id] at px py sx sy hPx hSx hPy hSy
    subst hPx
    subst hSx
    subst hPy
    subst hSy
    rfl
  faithful := {
    lift := fun _ _ f => ⟨f, rfl⟩
    unique := fun l => by
      rcases l with ⟨g, hEq⟩
      dsimp only [SkewImpl.fromStraight, Bridge.idBridge, Bridge.concreteHom, CompFunctor.id] at hEq
      subst hEq
      rfl
  }

/-! ## 5. Pullback-to-Cospan Inclusion & `completeObservation` (`Cospan.agda` & `SkewComparison.agda`) -/

/-- Convert a state equality `a = b` in `M` into a forward morphism `M.Hom a b`. -/
def eqToHom (M : CompCat) {a b : M.State} (p : a = b) : M.Hom a b :=
  Bridge.transportHom M rfl p (M.id a)

theorem eqToHom_refl (M : CompCat) (a : M.State) : eqToHom M (rfl : a = a) = M.id a :=
  rfl

theorem transportHom_eq_iff_square (M : CompCat) {a₁ a₂ x₁ x₂ : M.State}
    (p₁ : a₁ = x₁) (p₂ : a₂ = x₂) (u : M.Hom a₁ a₂) (v : M.Hom x₁ x₂) :
    Bridge.transportHom M p₁ p₂ u = v ↔
      M.comp (eqToHom M p₁) v = M.comp u (eqToHom M p₂) := by
  subst p₁
  subst p₂
  dsimp only [Bridge.transportHom, eqToHom]
  rw [M.id_comp, M.comp_id]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

section PullbackToCospan

variable {A M C : CompCat} (U : Bridge A M) (L : Bridge M C)

/-- Embed an exact synchronized pullback state `⟨u, l, sync⟩` into `(U × L) ↓ Δ_M`. -/
def pullbackPoint (s : Bridge.PullbackState U L) : CommaCospanState U L :=
  ⟨s.upper, s.lower, companion (eqToHom M s.sync)⟩

/-- Embed a straight pullback morphism into `(U × L) ↓ Δ_M`. -/
def sendPullbackHom {s t : Bridge.PullbackState U L}
    (f : Bridge.PullbackHom s t) :
    CommaCospanHom (pullbackPoint U L s) (pullbackPoint U L t) where
  upperHom := f.upperHom
  lowerHom := f.lowerHom
  cell :=
    (companionCompanion (eqToHom M s.sync) (eqToHom M t.sync)
      (U.concreteHom f.upperHom) (L.abstractHom f.lowerHom)).ofEq
      ((transportHom_eq_iff_square M s.sync t.sync
        (U.concreteHom f.upperHom) (L.abstractHom f.lowerHom)).mp f.syncHom)

/-- Restrict any `(U × L) ↓ Δ_M` morphism between exact synchronized endpoints back to the pullback. -/
def restrictPullbackHom {s t : Bridge.PullbackState U L}
    (g : CommaCospanHom (pullbackPoint U L s) (pullbackPoint U L t)) :
    Bridge.PullbackHom s t where
  upperHom := g.upperHom
  lowerHom := g.lowerHom
  syncHom :=
    (transportHom_eq_iff_square M s.sync t.sync
      (U.concreteHom g.upperHom) (L.abstractHom g.lowerHom)).mpr
      ((companionCompanion (eqToHom M s.sync) (eqToHom M t.sync)
        (U.concreteHom g.upperHom) (L.abstractHom g.lowerHom)).toEq g.cell)

/-- Inclusion functor from `Bridge.pullbackBridge U L` into `composeViaCospan U L`. -/
def pullbackInclusion :
    CompFunctor (Bridge.pullbackBridge U L).B (composeViaCospan U L).B where
  mapState := pullbackPoint U L
  mapHom := sendPullbackHom U L
  map_id s := CommaCospanHom.ext rfl rfl (L.abstractHom_id s.lower)
  map_comp f g := CommaCospanHom.ext rfl rfl (L.abstractHom_comp f.lowerHom g.lowerHom)

/-- Full faithfulness of `pullbackInclusion`: morphisms between exact endpoints in `(U × L) ↓ Δ_M`
are in constructive `Type` bijection with straight pullback morphisms. -/
def pullbackHomIso (s t : Bridge.PullbackState U L) :
    TypeIso (Bridge.PullbackHom s t)
      (CommaCospanHom (pullbackPoint U L s) (pullbackPoint U L t)) where
  toFun := sendPullbackHom U L
  invFun := restrictPullbackHom U L
  rightInv g := by
    refine CommaCospanHom.ext rfl rfl ?_
    have hAdv : g.cell.advance = L.abstractHom g.lowerHom :=
      (M.id_comp g.cell.advance).symm.trans (g.cell.rightSq.trans (M.comp_id _))
    exact hAdv.symm
  leftInv f := Bridge.PullbackHom.ext rfl rfl

theorem pullbackInclusion_preserves_legs {s t : Bridge.PullbackState U L}
    (f : Bridge.PullbackHom s t) :
    (composeViaCospan U L).abstractHom ((pullbackInclusion U L).mapHom f) =
      (Bridge.pullbackBridge U L).abstractHom f ∧
    (composeViaCospan U L).concreteHom ((pullbackInclusion U L).mapHom f) =
      (Bridge.pullbackBridge U L).concreteHom f :=
  ⟨rfl, rfl⟩

/-- Exact strong realizability on a straight bridge `L : Bridge M C` (`Towers.Straight.Realizability`). -/
def StrongRealizability (L : Bridge M C) (P : Test M) (Q : Test C) : Type :=
  ∀ (y : L.B.State) {z : M.State} (t : M.Hom (L.abstractState y) z),
    P t → Crossing L (fun v => v) Q y t

/-- Exact synchronized realization point of `composeSkew (fromStraight U) (fromStraight L)`. -/
def exactStart (x : Bridge.PullbackState U L) :
    (composeSkew (SkewImpl.fromStraight U) (SkewImpl.fromStraight L)).RealizationPoint :=
  ⟨x.lower, x.upper, eqToHom M x.sync, PUnit.unit⟩

theorem crossing_hom_comp_eqToHom_symm (D : CompCat) {a b c : D.State}
    (k : D.Hom a b) (t : D.Hom a c) (p : b = c) (hp : p ▸ k = t) :
    k = D.comp t (eqToHom D p.symm) := by
  subst p
  subst hp
  exact (D.comp_id k).symm

/-- Result of discharging trailing observation slack in `composeSkew (fromStraight U) (fromStraight L)`
to recover an exact straight pullback run (`SkewComparison.agda`: `completeObservation`). -/
structure CompletedObservation (Q : Test C)
    (x : Bridge.PullbackState U L)
    (o : (composeSkew (SkewImpl.fromStraight U) (SkewImpl.fromStraight L)).ObservationPoint)
    (g : (composeSkew (SkewImpl.fromStraight U) (SkewImpl.fromStraight L)).bridge.B.Hom
          ((composeSkew (SkewImpl.fromStraight U) (SkewImpl.fromStraight L)).realizeAt (exactStart U L x))
          ((composeSkew (SkewImpl.fromStraight U) (SkewImpl.fromStraight L)).observeAt o)) : Type where
  lowerEnd      : L.B.State
  syncEnd       : U.concreteState o.upperPt = L.abstractState lowerEnd
  straightRun   : (Bridge.pullbackBridge U L).B.Hom x ⟨o.upperPt, lowerEnd, syncEnd⟩
  concreteSlack : C.Hom (L.concreteState o.lowerPt) (L.concreteState lowerEnd)
  slackOk       : Q concreteSlack
  abstractEq    : (Bridge.pullbackBridge U L).abstractHom straightRun =
                    (composeSkew (SkewImpl.fromStraight U) (SkewImpl.fromStraight L)).bridge.abstractHom g
  concreteEq    : (Bridge.pullbackBridge U L).concreteHom straightRun =
                    C.comp ((composeSkew (SkewImpl.fromStraight U) (SkewImpl.fromStraight L)).bridge.concreteHom g)
                      concreteSlack

/-- Given a skew run `g` from exact synchronized start `x` to observation point `o`, executing
`o.slack` on `L` via `StrongRealizability L P Q` yields a straight pullback run with identical
abstract effect and `Q`-bounded concrete finishing slack. -/
def completeObservation {P : Test M} {Q : Test C}
    (liftSlack : StrongRealizability L P Q)
    (x : Bridge.PullbackState U L)
    (o : (composeSkew (SkewImpl.fromStraight U) (SkewImpl.fromStraight L)).ObservationPoint)
    (ok : P o.slack)
    (g : (composeSkew (SkewImpl.fromStraight U) (SkewImpl.fromStraight L)).bridge.B.Hom
          ((composeSkew (SkewImpl.fromStraight U) (SkewImpl.fromStraight L)).realizeAt (exactStart U L x))
          ((composeSkew (SkewImpl.fromStraight U) (SkewImpl.fromStraight L)).observeAt o)) :
    CompletedObservation U L Q x o g :=
  let cr := liftSlack o.lowerPt o.slack ok
  let y : Bridge.PullbackState U L := ⟨o.upperPt, cr.target, cr.stateEq.symm⟩
  have hIdSlack : M.comp o.slack (U.concreteHom (U.B.id o.upperPt)) = o.slack :=
    (congrArg (M.comp o.slack) (U.concreteHom_id o.upperPt)).trans (M.comp_id o.slack)
  have hFinishEq : L.abstractHom cr.bridgeRun =
      M.comp (M.comp o.slack (U.concreteHom (U.B.id o.upperPt))) (eqToHom M cr.stateEq.symm) :=
    (crossing_hom_comp_eqToHom_symm M (L.abstractHom cr.bridgeRun) o.slack cr.stateEq cr.homEq).trans
      (congrArg (fun t => M.comp t (eqToHom M cr.stateEq.symm)) hIdSlack.symm)
  let kFinish : CommaCospanHom
      ((composeSkew (SkewImpl.fromStraight U) (SkewImpl.fromStraight L)).observeAt o)
      (pullbackPoint U L y) :=
    buildConcreteRoundtripViaAbstract (SkewImpl.fromStraight U) (SkewImpl.fromStraight L)
      o.slack (eqToHom M cr.stateEq.symm) (U.B.id o.upperPt) cr.bridgeRun hFinishEq
  let combined : CommaCospanHom (pullbackPoint U L x) (pullbackPoint U L y) :=
    CommaCospanHom.comp g kFinish
  let hStraight : Bridge.PullbackHom x y := restrictPullbackHom U L combined
  { lowerEnd := cr.target
    syncEnd := cr.stateEq.symm
    straightRun := hStraight
    concreteSlack := L.concreteHom cr.bridgeRun
    slackOk := cr.awayOk
    abstractEq := congrArg U.abstractHom (U.B.comp_id g.upperHom)
    concreteEq := L.concreteHom_comp g.lowerHom cr.bridgeRun }

end PullbackToCospan

/-! ## 6. Associativity of 3-Layer Skew Stacks (`CospanAssoc` & `Skew/Associativity.agda`) -/

section Associativity

/-- Regroup left-associated cospan bridge composition `((B₁ ∘ B₂) ∘ B₃)` into `(B₁ ∘ (B₂ ∘ B₃))`. -/
def regroupBridge {A M N C : CompCat}
    (B₁ : Bridge A M) (B₂ : Bridge M N) (B₃ : Bridge N C) :
    CompFunctor
      (composeViaCospan (composeViaCospan B₁ B₂) B₃).B
      (composeViaCospan B₁ (composeViaCospan B₂ B₃)).B where
  mapState s := ⟨s.upper.upper, ⟨s.upper.lower, s.lower, s.cospan⟩, s.upper.cospan⟩
  mapHom f := ⟨f.upperHom.upperHom, ⟨f.upperHom.lowerHom, f.lowerHom, f.cell⟩, f.upperHom.cell⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Undo right-associated cospan bridge composition `(B₁ ∘ (B₂ ∘ B₃))` into `((B₁ ∘ B₂) ∘ B₃)`. -/
def undoBridge {A M N C : CompCat}
    (B₁ : Bridge A M) (B₂ : Bridge M N) (B₃ : Bridge N C) :
    CompFunctor
      (composeViaCospan B₁ (composeViaCospan B₂ B₃)).B
      (composeViaCospan (composeViaCospan B₁ B₂) B₃).B where
  mapState s := ⟨⟨s.upper, s.lower.upper, s.cospan⟩, s.lower.lower, s.lower.cospan⟩
  mapHom f := ⟨⟨f.upperHom, f.lowerHom.upperHom, f.cell⟩, f.lowerHom.lowerHom, f.lowerHom.cell⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem regroupBridge_undoBridge {A M N C : CompCat}
    (B₁ : Bridge A M) (B₂ : Bridge M N) (B₃ : Bridge N C) :
    CompFunctor.comp (regroupBridge B₁ B₂ B₃) (undoBridge B₁ B₂ B₃) =
      CompFunctor.id (composeViaCospan (composeViaCospan B₁ B₂) B₃).B ∧
    CompFunctor.comp (undoBridge B₁ B₂ B₃) (regroupBridge B₁ B₂ B₃) =
      CompFunctor.id (composeViaCospan B₁ (composeViaCospan B₂ B₃)).B :=
  ⟨rfl, rfl⟩

variable {A M N C : CompCat}
  (U : SkewImpl A M) (V : SkewImpl M N) (L : SkewImpl N C)
  (upM downM : Test M) (upN downN : Test N)

/-- Isomorphism of 3-layer `RealizationPoint`s between `((U.stack V).stack L)` and `(U.stack (V.stack L))`. -/
def realizationAssoc :
    TypeIso
      (((U.stack V upM downM).stack L upN downN).RealizationPoint)
      ((U.stack (V.stack L upN downN) upM downM).RealizationPoint) where
  toFun r := ⟨⟨r.lowerPt, r.upperPt.lowerPt, r.slack, r.ok⟩, r.upperPt.upperPt, r.upperPt.slack, r.upperPt.ok⟩
  invFun r := ⟨r.lowerPt.lowerPt, ⟨r.lowerPt.upperPt, r.upperPt, r.slack, r.ok⟩, r.lowerPt.slack, r.lowerPt.ok⟩
  rightInv r := by
    rcases r with ⟨⟨_, _, _, _⟩, _, _, _⟩
    rfl
  leftInv r := by
    rcases r with ⟨_, ⟨_, _, _, _⟩, _, _⟩
    rfl

/-- Isomorphism of 3-layer `ObservationPoint`s between `((U.stack V).stack L)` and `(U.stack (V.stack L))`. -/
def observationAssoc :
    TypeIso
      (((U.stack V upM downM).stack L upN downN).ObservationPoint)
      ((U.stack (V.stack L upN downN) upM downM).ObservationPoint) where
  toFun o := ⟨⟨o.lowerPt, o.upperPt.lowerPt, o.slack, o.ok⟩, o.upperPt.upperPt, o.upperPt.slack, o.upperPt.ok⟩
  invFun o := ⟨o.lowerPt.lowerPt, ⟨o.lowerPt.upperPt, o.upperPt, o.slack, o.ok⟩, o.lowerPt.slack, o.lowerPt.ok⟩
  rightInv o := by
    rcases o with ⟨⟨_, _, _, _⟩, _, _, _⟩
    rfl
  leftInv o := by
    rcases o with ⟨_, ⟨_, _, _, _⟩, _, _⟩
    rfl

theorem realizeAtAssoc (r : ((U.stack V upM downM).stack L upN downN).RealizationPoint) :
    (regroupBridge U.bridge V.bridge L.bridge).mapState
      (((U.stack V upM downM).stack L upN downN).realizeAt r) =
    (U.stack (V.stack L upN downN) upM downM).realizeAt
      ((realizationAssoc U V L upM downM upN downN).toFun r) :=
  rfl

theorem observeAtAssoc (o : ((U.stack V upM downM).stack L upN downN).ObservationPoint) :
    (regroupBridge U.bridge V.bridge L.bridge).mapState
      (((U.stack V upM downM).stack L upN downN).observeAt o) =
    (U.stack (V.stack L upN downN) upM downM).observeAt
      ((observationAssoc U V L upM downM upN downN).toFun o) :=
  rfl

/-- Transport an observation trip from left-grouped `((U.stack V).stack L)` to right-grouped `(U.stack (V.stack L))`. -/
def regroupObservation {S : Test C}
    (r : ((U.stack V upM downM).stack L upN downN).RealizationPoint) {z : C.State}
    (f : C.Hom (((U.stack V upM downM).stack L upN downN).rConcreteState r) z)
    (t : Trip ((U.stack V upM downM).stack L upN downN).bridge
          ((U.stack V upM downM).stack L upN downN).observeAt S
          (((U.stack V upM downM).stack L upN downN).realizeAt r) f) :
    Trip (U.stack (V.stack L upN downN) upM downM).bridge
      (U.stack (V.stack L upN downN) upM downM).observeAt S
      ((U.stack (V.stack L upN downN) upM downM).realizeAt
        ((realizationAssoc U V L upM downM upN downN).toFun r)) f where
  target := (observationAssoc U V L upM downM upN downN).toFun t.target
  bridgeRun := (regroupBridge U.bridge V.bridge L.bridge).mapHom t.bridgeRun
  slack := t.slack
  slackOk := t.slackOk
  accountsEq := t.accountsEq

/-- Composing three observers in either grouping returns the exact same observation trip. -/
theorem observationsAgree {S : Test C}
    (hi : U.Observability upM) (mid : V.Observability upN) (lo : L.Observability S)
    (r : ((U.stack V upM downM).stack L upN downN).RealizationPoint) {z : C.State}
    (f : C.Hom (((U.stack V upM downM).stack L upN downN).rConcreteState r) z) :
    regroupObservation U V L upM downM upN downN r f
      (observabilityCompose (U.stack V upM downM) L upN downN
        (observabilityCompose U V upM downM hi mid) lo r f) =
    observabilityCompose U (V.stack L upN downN) upM downM
      hi (observabilityCompose V L upN downN mid lo)
      ((realizationAssoc U V L upM downM upN downN).toFun r) f := by
  rcases r with ⟨rL, ⟨rV, rU, dM, okM⟩, dN, okN⟩
  rfl

/-- Transport a realization trip from left-grouped `((U.stack V).stack L)` to right-grouped `(U.stack (V.stack L))`. -/
def regroupRealization {S : Test A}
    (o : ((U.stack V upM downM).stack L upN downN).ObservationPoint) {z : A.State}
    (f : A.Hom (((U.stack V upM downM).stack L upN downN).oAbstractState o) z)
    (t : Trip ((U.stack V upM downM).stack L upN downN).bridge.converse
          ((U.stack V upM downM).stack L upN downN).realizeAt S
          (((U.stack V upM downM).stack L upN downN).observeAt o) f) :
    Trip (U.stack (V.stack L upN downN) upM downM).bridge.converse
      (U.stack (V.stack L upN downN) upM downM).realizeAt S
      ((U.stack (V.stack L upN downN) upM downM).observeAt
        ((observationAssoc U V L upM downM upN downN).toFun o)) f where
  target := (realizationAssoc U V L upM downM upN downN).toFun t.target
  bridgeRun := (regroupBridge U.bridge V.bridge L.bridge).mapHom t.bridgeRun
  slack := t.slack
  slackOk := t.slackOk
  accountsEq := t.accountsEq

/-- Composing three realizers in either grouping returns the exact same realization trip. -/
theorem realizationsAgree {S : Test A}
    (hi : U.Realizability S) (mid : V.Realizability downM) (lo : L.Realizability downN)
    (o : ((U.stack V upM downM).stack L upN downN).ObservationPoint) {z : A.State}
    (f : A.Hom (((U.stack V upM downM).stack L upN downN).oAbstractState o) z) :
    regroupRealization U V L upM downM upN downN o f
      (realizabilityCompose (U.stack V upM downM) L upN downN
        (realizabilityCompose U V upM downM hi mid) lo o f) =
    realizabilityCompose U (V.stack L upN downN) upM downM
      hi (realizabilityCompose V L upN downN mid lo)
      ((observationAssoc U V L upM downM upN downN).toFun o) f := by
  rcases o with ⟨oL, ⟨oV, oU, dM, okM⟩, dN, okN⟩
  rfl

end Associativity

/-! ## 7. Closed Witness Exercising Composition, Interpretability, Pullback Inclusion, & Associativity -/

/-- Closed witness on `twoFlagCat` establishing `Agreement`, `UniqueNextObservation`,
`stackAgreement`, `uniqueNextObservationCompose`, `completeObservation`, `observationsAgree`,
and `realizationsAgree`. The pullback starts with both flags clear. Its lower
leg first sets one flag, then must set the other to match the upper leg. -/
theorem twoFlag_compose_interpretability_witness :
    let idB := Bridge.idBridge twoFlagCat
    let idS := SkewImpl.fromStraight idB
    let noS : Test twoFlagCat := noSlack twoFlagCat
    let stacked := idS.stack idS noS noS
    let z0 : twoFlagCat.State := (false, false)
    let id0 : twoFlagCat.Hom z0 z0 := twoFlagCat.id z0
    let r2 : stacked.RealizationPoint := ⟨z0, z0, id0, ⟨rfl, rfl⟩⟩
    let r3 : (stacked.stack idS noS noS).RealizationPoint := ⟨z0, r2, id0, ⟨rfl, rfl⟩⟩
    let o2 : stacked.ObservationPoint := ⟨z0, z0, id0, ⟨rfl, rfl⟩⟩
    let o3 : (stacked.stack idS noS noS).ObservationPoint := ⟨z0, o2, id0, ⟨rfl, rfl⟩⟩
    let step : twoFlagCat.Hom (false, false) (true, false) :=
      PLift.up ⟨fun h => False.elim (Bool.false_ne_true h), fun h => h⟩
    let finish : twoFlagCat.Hom (true, false) (true, true) :=
      PLift.up ⟨fun _ => rfl, fun _ => rfl⟩
    let skew := composeSkew idS idS
    let src : Bridge.PullbackState idB idB := ⟨z0, z0, rfl⟩
    let dst : skew.ObservationPoint := ⟨(true, false), (true, true), finish, PUnit.unit⟩
    let advances : Test twoFlagCat := fun {x y} _ => PLift (x ≠ y)
    idS.Agreement ∧
    idS.UniqueNextObservation noS ∧
    stacked.Agreement ∧
    stacked.UniqueNextObservation noS ∧
    (∃ (obs : idS.Observability noS) (real : idS.Realizability noS),
      regroupObservation idS idS idS noS noS noS noS r3 step
        (observabilityCompose (idS.stack idS noS noS) idS noS noS
          (observabilityCompose idS idS noS noS obs obs) obs r3 step) =
      observabilityCompose idS (idS.stack idS noS noS) noS noS
        obs (observabilityCompose idS idS noS noS obs obs)
        ((realizationAssoc idS idS idS noS noS noS noS).toFun r3) step ∧
      regroupRealization idS idS idS noS noS noS noS o3 step
        (realizabilityCompose (idS.stack idS noS noS) idS noS noS
          (realizabilityCompose idS idS noS noS real real) real o3 step) =
      realizabilityCompose idS (idS.stack idS noS noS) noS noS
        real (realizabilityCompose idS idS noS noS real real)
        ((observationAssoc idS idS idS noS noS noS noS).toFun o3) step) ∧
    ∃ (g : skew.bridge.B.Hom (skew.realizeAt (exactStart idB idB src)) (skew.observeAt dst))
      (completed : CompletedObservation idB idB advances src dst g),
      skew.bridge.concreteHom g = step ∧
      completed.lowerEnd = (true, true) ∧
      (true, false) ≠ completed.lowerEnd ∧
      (Bridge.pullbackBridge idB idB).abstractHom completed.straightRun =
        twoFlagCat.comp step finish ∧
      (Bridge.pullbackBridge idB idB).concreteHom completed.straightRun =
        twoFlagCat.comp step completed.concreteSlack := by
  intro idB idS noS stacked z0 id0 r2 r3 o2 o3 step finish skew src dst advances
  let si := strongInterpretabilityId twoFlagCat
  have hAgree : idS.Agreement := si.faithful.toSplit.agree
  have hUnique : idS.UniqueNextObservation noS := si.uniqueNext
  refine ⟨hAgree, hUnique,
    stackAgreement idS idS noS noS hAgree hAgree,
    uniqueNextObservationCompose idS idS noS noS noS hUnique hUnique, ?_, ?_⟩
  · let obs : idS.Observability noS := fun x {z} f =>
      ⟨z, f, twoFlagCat.id z, ⟨rfl, rfl⟩, (twoFlagCat.comp_id f).symm⟩
    let real : idS.Realizability noS := fun x {z} f =>
      ⟨z, f, twoFlagCat.id z, ⟨rfl, rfl⟩, (twoFlagCat.comp_id f).symm⟩
    exact ⟨obs, real,
      observationsAgree idS idS idS noS noS noS noS obs obs obs r3 step,
      realizationsAgree idS idS idS noS noS noS noS real real real o3 step⟩
  · let liftSlack : StrongRealizability idB advances advances :=
      fun _ {z} f ok => ⟨z, f, ok, rfl, rfl⟩
    let g : skew.bridge.B.Hom (skew.realizeAt (exactStart idB idB src)) (skew.observeAt dst) :=
      buildAbstractRoundtripViaConcrete idS idS (exactStart idB idB src).slack dst.slack
        (twoFlagCat.comp step finish) step rfl
    have moves : advances dst.slack := ⟨fun eq => Bool.false_ne_true (congrArg Prod.snd eq)⟩
    let completed := completeObservation idB idB liftSlack src dst moves g
    exact ⟨g, completed, rfl, completed.syncEnd.symm, completed.slackOk.down,
      completed.abstractEq, completed.concreteEq⟩

/-! ## 8. Unindexed Transition-Record Adapter (`UnindexedComp.toCompCat`) -/

/-- Unindexed presentation of a computation category: operational transitions live in one flat
record carrier `Step` with `src, dst : Step → State` endpoint projections and partial composition
whenever `dst f = src g`, lifting into `CompCat` with zero dependent hom-indexing boilerplate. -/
structure UnindexedComp where
  State    : Type
  Step     : Type
  src      : Step → State
  dst      : Step → State
  idStep   : State → Step
  compStep : Step → Step → Step
  src_id   : ∀ (x : State), src (idStep x) = x
  dst_id   : ∀ (x : State), dst (idStep x) = x
  src_comp : ∀ (f g : Step), dst f = src g → src (compStep f g) = src f
  dst_comp : ∀ (f g : Step), dst f = src g → dst (compStep f g) = dst g
  id_comp  : ∀ (f : Step), compStep (idStep (src f)) f = f
  comp_id  : ∀ (f : Step), compStep f (idStep (dst f)) = f
  assoc    : ∀ (f g h : Step), dst f = src g → dst g = src h →
               compStep (compStep f g) h = compStep f (compStep g h)

namespace UnindexedComp

def Hom (U : UnindexedComp) (x y : U.State) : Type :=
  { s : U.Step // U.src s = x ∧ U.dst s = y }

theorem hom_ext {U : UnindexedComp} {x y : U.State}
    {f g : U.Hom x y} (h : f.val = g.val) : f = g := by
  rcases f with ⟨fv, _⟩
  rcases g with ⟨gv, _⟩
  dsimp only at h
  subst h
  rfl

def homId (U : UnindexedComp) (x : U.State) : U.Hom x x :=
  ⟨U.idStep x, ⟨U.src_id x, U.dst_id x⟩⟩

def homComp (U : UnindexedComp) {x y z : U.State}
    (f : U.Hom x y) (g : U.Hom y z) : U.Hom x z :=
  let hJoin : U.dst f.val = U.src g.val := f.property.2.trans g.property.1.symm
  ⟨U.compStep f.val g.val,
    ⟨(U.src_comp f.val g.val hJoin).trans f.property.1,
     (U.dst_comp f.val g.val hJoin).trans g.property.2⟩⟩

theorem hom_id_comp (U : UnindexedComp) {x y : U.State} (f : U.Hom x y) :
    U.homComp (U.homId x) f = f :=
  hom_ext ((congrArg (fun s => U.compStep (U.idStep s) f.val) f.property.1.symm).trans
    (U.id_comp f.val))

theorem hom_comp_id (U : UnindexedComp) {x y : U.State} (f : U.Hom x y) :
    U.homComp f (U.homId y) = f :=
  hom_ext ((congrArg (fun s => U.compStep f.val (U.idStep s)) f.property.2.symm).trans
    (U.comp_id f.val))

theorem hom_assoc (U : UnindexedComp) {w x y z : U.State}
    (f : U.Hom w x) (g : U.Hom x y) (h : U.Hom y z) :
    U.homComp (U.homComp f g) h = U.homComp f (U.homComp g h) :=
  hom_ext (U.assoc f.val g.val h.val
    (f.property.2.trans g.property.1.symm)
    (g.property.2.trans h.property.1.symm))

/-- Lift an unindexed transition-record machine `U : UnindexedComp` into a `CompCat` via
`Hom x y := { s : U.Step // U.src s = x ∧ U.dst s = y }`. -/
def toCompCat (U : UnindexedComp) : CompCat where
  State := U.State
  Hom := U.Hom
  id := U.homId
  comp := U.homComp
  id_comp := U.hom_id_comp
  comp_id := U.hom_comp_id
  assoc := U.hom_assoc

/-- Lift an unindexed step record `s : U.Step` directly into `(U.toCompCat).Hom (U.src s) (U.dst s)`. -/
def liftStep (U : UnindexedComp) (s : U.Step) : U.toCompCat.Hom (U.src s) (U.dst s) :=
  ⟨s, ⟨rfl, rfl⟩⟩

end UnindexedComp

/-- Unindexed counter step machine `(src, delta)` lifting via `UnindexedComp.toCompCat` into
`SkewImpl` and `StrongInterpretability`. -/
def counterUnindexedComp : UnindexedComp where
  State := Nat
  Step := Nat × Nat
  src s := s.1
  dst s := s.1 + s.2
  idStep x := (x, 0)
  compStep f g := (f.1, f.2 + g.2)
  src_id _ := rfl
  dst_id x := Nat.add_zero x
  src_comp _ _ _ := rfl
  dst_comp f g h := by
    dsimp only at h ⊢
    omega
  id_comp f := by
    cases f
    dsimp only
    rw [Nat.zero_add]
  comp_id f := by
    cases f
    dsimp only
    rw [Nat.add_zero]
  assoc f g h _ _ := by
    dsimp only
    rw [Nat.add_assoc]

theorem skewImpl_uniqueNextObservation_witness :
    (SkewImpl.fromStraight (Bridge.idBridge twoFlagCat)).UniqueNextObservation
      (noSlack twoFlagCat) :=
  (strongInterpretabilityId twoFlagCat).uniqueNext

theorem unindexedComp_toCompCat_witness :
    let cat := counterUnindexedComp.toCompCat
    let impl := SkewImpl.fromStraight (Bridge.idBridge cat)
    let s1 := counterUnindexedComp.liftStep (3, 4)
    let s2 := counterUnindexedComp.liftStep (7, 5)
    (cat.comp s1 s2).val = (3, 9) ∧
    Nonempty (impl.StrongInterpretability (noSlack cat)) :=
  ⟨rfl, ⟨strongInterpretabilityId counterUnindexedComp.toCompCat⟩⟩

/-! ## 9. Agreement for ordered event projections -/

/-- Extend each transition by an ordered event log. Composition sequences both the
underlying computation and its events. -/
def CompCat.withEvents (S : CompCat) (E : Type) : CompCat where
  State := S.State
  Hom x y := S.Hom x y × List E
  id x := (S.id x, [])
  comp f g := (S.comp f.1 g.1, f.2 ++ g.2)
  id_comp f := Prod.ext (S.id_comp f.1) rfl
  comp_id f := Prod.ext (S.comp_id f.1) (List.append_nil f.2)
  assoc f g h := Prod.ext (S.assoc f.1 g.1 h.1) (List.append_assoc f.2 g.2 h.2)

def CompCat.mapEvents (S : CompCat) {E F : Type} (read : E → F) :
    CompFunctor (S.withEvents E) (S.withEvents F) where
  mapState x := x
  mapHom f := (f.1, f.2.map read)
  map_id _ := rfl
  map_comp _ _ := Prod.ext rfl (List.map_append ..)

/-- Each leg sees its own projection of the same events. -/
def eventImpl (S : CompCat) {E A C : Type} (abstractEvent : E → A) (concreteEvent : E → C) :
    SkewImpl (S.withEvents A) (S.withEvents C) :=
  SkewImpl.fromStraight ⟨S.withEvents E, S.mapEvents abstractEvent, S.mapEvents concreteEvent⟩

/-- If the abstract event is computable from the concrete one, equality of
concrete runs determines the entire ordered abstract log. -/
theorem eventImpl_agreement (S : CompCat) {E A C : Type} (read : C → A) (record : E → C) :
    (eventImpl S (read ∘ record) record).Agreement := by
  intro r o g k h
  change (g.1, g.2.map record) = (k.1, k.2.map record) at h
  change (g.1, g.2.map (read ∘ record)) = (k.1, k.2.map (read ∘ record))
  rw [← List.map_map, ← List.map_map]
  exact congrArg (fun p : S.Hom r o × List C => (p.1, p.2.map read)) h

open Aurora.Prelude in
/-- The stack exposes accesses concretely, space/address pairs in the middle,
and addresses abstractly. Different PCs can explain the very same access.
Reporting the forgotten PC at the lower abstraction would break agreement. -/
theorem skewImpl_agreement_witness :
    let location := fun a : MemAccess => (a.space, a.addr)
    let access := fun e : BitVec 64 × MemAccess => e.2
    let upper := eventImpl twoFlagCat MemAccess.addr location
    let lower := eventImpl twoFlagCat (location ∘ access) access
    let stacked := composeSkew upper lower
    let z : twoFlagCat.State := (false, false)
    let t : twoFlagCat.State := (true, true)
    let r : stacked.RealizationPoint := ⟨z, z, (twoFlagCat.id z, []), PUnit.unit⟩
    let o : stacked.ObservationPoint := ⟨t, t, (twoFlagCat.id t, []), PUnit.unit⟩
    stacked.Agreement ∧
    (∀ a : MemAccess, ∃ g k : stacked.bridge.B.Hom (stacked.realizeAt r) (stacked.observeAt o),
      g ≠ k ∧ stacked.bridge.concreteHom g = stacked.bridge.concreteHom k ∧
      (stacked.bridge.concreteHom g).2 = [a] ∧
      (stacked.bridge.abstractHom g).2 = [a.addr] ∧
      stacked.bridge.abstractHom g = stacked.bridge.abstractHom k) ∧
    ¬ (eventImpl twoFlagCat Prod.fst access).Agreement := by
  intro location access upper lower stacked z t r o
  have hUpper : upper.Agreement :=
    eventImpl_agreement twoFlagCat Prod.snd location
  have hLower : lower.Agreement :=
    eventImpl_agreement twoFlagCat location access
  have hStack : stacked.Agreement := stackAgreement upper lower _ _ hUpper hLower
  let step : twoFlagCat.Hom z t := PLift.up ⟨fun _ => rfl, fun _ => rfl⟩
  refine ⟨hStack, ?_, ?_⟩
  · intro a
    let run (pc : BitVec 64) : stacked.bridge.B.Hom (stacked.realizeAt r) (stacked.observeAt o) :=
      buildAbstractRoundtripViaConcrete upper lower r.slack o.slack
        (step, [a]) (step, [(pc, a)]) rfl
    refine ⟨run 0, run 4, ?_, rfl, rfl, rfl, hStack (run 0) (run 4) rfl⟩
    intro eq
    have bad : (0 : BitVec 64) = 4 :=
      congrArg (fun g => (g.lowerHom.2.head?.map Prod.fst).getD 0) eq
    exact (by decide : (0 : BitVec 64) ≠ 4) bad
  · intro h
    let a : MemAccess := ⟨0, 8, 8, true⟩
    have bad := h (r := z) (o := t) (step, [(0, a)]) (step, [(4, a)]) rfl
    have eq : (0 : BitVec 64) = 4 := congrArg (fun g => g.2.head?.getD 0) bad
    exact (by decide : (0 : BitVec 64) ≠ 4) eq

end Aurora.Meta.SkewTower

end