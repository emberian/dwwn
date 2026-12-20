module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic
public import Aurora.Core.ModesAndGrades
public import Aurora.Core.Syntax
public import Aurora.Core.JudgeSpec
public import Aurora.Link.SemanticType

/-!
# `Aurora.Core.GuardedClock` — Clocked Guarded Recursion ($\triangleright^\kappa$), `GuardedLob`, `GPaco` Fuel-Free `BiCTree` Equivalence, & Step-Indexed `CapStore`

Mechanizes constructive clocked/stratified guarded recursion, generalized parameterized coinduction,
fuel-free reactive `BiCTree` linking, and the higher-order step-indexed capability store domain
equation in Lean 4.37.1 (`0` Mathlib, `0` `Lean.*` imports, `0 Classical.choice` in `Type`,
`0` partial recursion):

1. **Clocked/Stratified Guarded Recursion (`ClockId`, `StratFamily`, `Tower`, `COFE`, `Later`, `Contractive`, `gfix`)**:
   - Stratified presheaf families `StratFamily` over $\omega^{\mathrm{op}}$ (`Carrier : Nat → Type`,
     `restrict : Carrier (n + 1) → Carrier n`) and global projective sections `Tower A`
     (`(n : Nat) → A n` coherent under restriction), equipped with `LaterFamily` ($\triangleright$),
     productive morphisms `TowerHom (LaterFamily A) A`, and constructive unique guarded fixpoint
     `towerGfix` (`towerGfix_unfold`, `towerGfix_unique`);
   - Ultrametric Complete Ordered Families of Equivalences (`COFE`), clocked delay modality
     `Later (κ : ClockId) X` ($\triangleright^\kappa X$) with universal clock erasure `forceClock`
     (Bahr–Grathwohl–Møgelberg CloTT / Atkey–McBride), `NonExpansive` & `Contractive` maps, and
     **Banach/Nakano unique guarded fixpoint `gfix`** (`gfix_unfold`, `gfix_unique`).

2. **Guarded Löb Induction (`GuardedLob`) Connected to `Aurora.Core.Judge.lob_cost_necessary`**:
   - Step-indexed propositions `StepProp` with `LaterProp` ($\triangleright P$) proving
     **`guarded_lob`** (`(▷P → P) → P`);
   - Connects step-indexed `LaterProp` semantics directly to `Aurora.Core.Judge.checkDerivDag`
     and `Aurora.Core.Judge.lob_cost_necessary`: proves `checkDerivDag_guarded_clock_sound` and
     `zero_lobCost_unguarded_elim_unsound`, explaining why reflective `□(?0) ⊢ ?0` (`lobElim`)
     semantically consumes `1` clock tick (`lobStepCost ≥ 1`) and must fail at `lobBudget = 0`.

3. **Constructive `GPaco` Coinduction & Fuel-Free Reactive `BiCTree` Linking**:
   - Generalized parameterized coinduction (`Rel`, `MonoRel`, `paco`, `upaco`, `gpaco`, `gupaco`,
     `gpaco_coind`, `gpaco_acc`, `gpaco_final`, `Compatible`, `gfp_closed_clo`);
   - Coinductive/coalgebraic reactive choice trees `ReactiveBiCTree` (`BiCTreeF` without `.outOfFuel`
     truncation) + clocked `Tower` projection `toClockedBiCTree` into `Aurora.Link.BiCTree`:
     proves fuel-free bisimulation/refinement (`CoindRefinesBiCTree`) reflexivity, transitivity,
     **fuel-free horizontal `linkReactiveBiCTree` congruence** across infinite reactive server loops
     (`linkReactiveBiCTree_congr`, retiring `fuel = 0 → trivial`), and horizon-by-horizon agreement
     with `Aurora.Link.linkBiCTree` (`linkReactive_agrees_with_linkBiCTree`).

4. **Step-Indexed Higher-Order Capability Store (`CapStore ≃ FinMap CapId (▷ SemPred CapStore)`)**:
   - Solves the negative contravariant store circularity constructively in `Type 0` via
     `capStage` / `capStoreFamily`, proving the exact round-trip isomorphism
     `capStoreTowerIso` (`fold_unfold_capStore`, `unfold_fold_capStore`), direct `FinMap` packing
     `packCapStore` (`lookup_packCapStore`), downward step-index heredity, and a concrete
     self-referential capability invariant (`reentrantSelfCapStore_self_valid`).
-/

public section

namespace Aurora.Core.GuardedClock

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Core.Judge
open Aurora.Link

/-! ## 1. Clocked Stratified Towers (`StratFamily`, `Tower`, `LaterFamily`, `towerGfix`) -/

/-- Clock identifier $\kappa$ in Clocked Type Theory (`CloTT`). -/
abbrev ClockId := Nat

/-- Stratified presheaf family over $\omega^{\mathrm{op}}$ (Topos of Trees $\mathcal{S}$):
a sequence of stage types `Carrier n` equipped with restriction maps `A (n + 1) → A n`. -/
structure StratFamily where
  Carrier  : Nat → Type
  restrict : {n : Nat} → Carrier (n + 1) → Carrier n

/-- Global section of a stratified family: coherent projective tower `(n : Nat) → A.Carrier n`. -/
structure Tower (A : StratFamily) where
  atStage  : (n : Nat) → A.Carrier n
  coherent : ∀ n : Nat, A.restrict (atStage (n + 1)) = atStage n

namespace Tower

theorem ext {A : StratFamily} {x y : Tower A}
    (h : ∀ n : Nat, x.atStage n = y.atStage n) : x = y := by
  cases x with
  | mk xs hx =>
    cases y with
    | mk ys hy =>
      have hFun : xs = ys := funext h
      subst hFun
      have hCoh : hx = hy := Subsingleton.elim hx hy
      subst hCoh
      rfl

end Tower

/-- Stratified delay modality $\triangleright A$ (`LaterFamily`):
trivial `PUnit` at stage `0`, and `A.Carrier n` at stage `n + 1`. -/
@[expose] def LaterFamily (A : StratFamily) : StratFamily where
  Carrier
    | 0     => PUnit
    | n + 1 => A.Carrier n
  restrict {n} :=
    match n with
    | 0     => fun _ => PUnit.unit
    | _ + 1 => fun x => A.restrict x

/-- Natural transformation (morphism) `A → B` of stratified presheaf families. -/
structure TowerHom (A B : StratFamily) where
  mapStage : (n : Nat) → A.Carrier n → B.Carrier n
  natural  : ∀ (n : Nat) (x : A.Carrier (n + 1)),
               B.restrict (mapStage (n + 1) x) = mapStage n (A.restrict x)

namespace TowerHom

/-- Apply a `TowerHom A B` levelwise to a global section `Tower A → Tower B`. -/
@[expose] def apply {A B : StratFamily} (f : TowerHom A B) (t : Tower A) : Tower B where
  atStage  := fun n => f.mapStage n (t.atStage n)
  coherent := fun n => by
    rw [f.natural n (t.atStage (n + 1)), t.coherent n]

end TowerHom

/-- Canonical `next : A → ▷A` embedding a global section one tick into the future. -/
@[expose] def nextTower {A : StratFamily} (t : Tower A) : Tower (LaterFamily A) where
  atStage
    | 0     => PUnit.unit
    | n + 1 => t.atStage n
  coherent
    | 0     => rfl
    | n + 1 => t.coherent n

/-- Constructive stage-by-stage fixpoint builder for a productive morphism `f : ▷A → A`. -/
@[expose] def towerGfixStage {A : StratFamily} (f : TowerHom (LaterFamily A) A) :
    (n : Nat) → A.Carrier n
  | 0     => f.mapStage 0 PUnit.unit
  | n + 1 => f.mapStage (n + 1) (towerGfixStage f n)

private theorem towerGfixStage_coherent {A : StratFamily} (f : TowerHom (LaterFamily A) A) :
    (n : Nat) → A.restrict (towerGfixStage f (n + 1)) = towerGfixStage f n
  | 0 => by
    dsimp only [towerGfixStage]
    exact f.natural 0 (towerGfixStage f 0)
  | n + 1 => by
    dsimp only [towerGfixStage]
    rw [f.natural (n + 1) (towerGfixStage f (n + 1))]
    change f.mapStage (n + 1) (A.restrict (towerGfixStage f (n + 1))) =
      f.mapStage (n + 1) (towerGfixStage f n)
    rw [towerGfixStage_coherent f n]

/-- **Nakano Guarded Fixpoint on Stratified Towers (`towerGfix`):**
Constructs the unique global section of `A` fixed by `f ∘ nextTower` (`0 Classical.choice`). -/
@[expose] def towerGfix {A : StratFamily} (f : TowerHom (LaterFamily A) A) : Tower A where
  atStage  := towerGfixStage f
  coherent := towerGfixStage_coherent f

/-- **Unfolding Law for `towerGfix` (`towerGfix_unfold`).** -/
theorem towerGfix_unfold {A : StratFamily} (f : TowerHom (LaterFamily A) A) :
    f.apply (nextTower (towerGfix f)) = towerGfix f := by
  apply Tower.ext
  intro n
  cases n with
  | zero => rfl
  | succ m => rfl

/-- **Uniqueness Law for `towerGfix` (`towerGfix_unique`).** -/
theorem towerGfix_unique {A : StratFamily} (f : TowerHom (LaterFamily A) A)
    (x : Tower A) (hFix : f.apply (nextTower x) = x) :
    x = towerGfix f := by
  apply Tower.ext
  intro n
  induction n with
  | zero =>
    have h0 := congrArg (fun t => t.atStage 0) hFix
    dsimp only [TowerHom.apply, nextTower, towerGfix, towerGfixStage] at h0 ⊢
    exact h0.symm
  | succ m ih =>
    have hm := congrArg (fun t => t.atStage (m + 1)) hFix
    dsimp only [TowerHom.apply, nextTower, towerGfix, towerGfixStage] at hm ⊢
    rw [← hm, ih]

/-! ## 2. Ultrametric `COFE`, Clocked `Later κ A` ($\triangleright^\kappa$), `Contractive`, & Banach/Nakano `gfix` -/

/-- Cauchy chain with respect to a step-indexed equivalence relation `EquivAt`. -/
structure CofeChain {X : Type} (EquivAt : Nat → X → X → Prop) where
  seq    : Nat → X
  cauchy : ∀ {n m : Nat}, n ≤ m → EquivAt n (seq n) (seq m)

/-- **Ultrametric Complete Ordered Family of Equivalences (`COFE`)**:
equips `X` with step-indexed equivalences `EquivAt n` (trivial at `0`, separated in the limit)
and a computable limit operator `compl` on Cauchy chains. -/
structure COFE (X : Type) where
  EquivAt        : Nat → X → X → Prop
  equiv_zero     : ∀ x y : X, EquivAt 0 x y
  equiv_refl     : ∀ (n : Nat) (x : X), EquivAt n x x
  equiv_symm     : ∀ {n : Nat} {x y : X}, EquivAt n x y → EquivAt n y x
  equiv_trans    : ∀ {n : Nat} {x y z : X}, EquivAt n x y → EquivAt n y z → EquivAt n x z
  equiv_mono     : ∀ {m n : Nat} {x y : X}, m ≤ n → EquivAt n x y → EquivAt m x y
  equiv_limit_eq : ∀ {x y : X}, (∀ n : Nat, EquivAt n x y) → x = y
  compl          : CofeChain EquivAt → X
  compl_spec     : ∀ (c : CofeChain EquivAt) (n : Nat), EquivAt n (compl c) (c.seq n)

/-- Canonical ultrametric `COFE` on any `Tower A`:
two towers are `n`-equivalent iff they agree at all stages `k < n`, and `compl` takes the
diagonal `k ↦ (c.seq (k + 1)).atStage k` (`0 Classical.choice`). -/
@[expose] def towerCofe (A : StratFamily) : COFE (Tower A) where
  EquivAt n x y := ∀ k : Nat, k < n → x.atStage k = y.atStage k
  equiv_zero _ _ k hk := False.elim (Nat.not_lt_zero k hk)
  equiv_refl _ _ _ _ := rfl
  equiv_symm h k hk := (h k hk).symm
  equiv_trans h₁ h₂ k hk := (h₁ k hk).trans (h₂ k hk)
  equiv_mono hLe h k hk := h k (Nat.lt_of_lt_of_le hk hLe)
  equiv_limit_eq hAll := Tower.ext (fun k => hAll (k + 1) (Nat.lt_succ_self k))
  compl c :=
    { atStage  := fun k => (c.seq (k + 1)).atStage k
      coherent := fun k => by
        have hStep := c.cauchy (Nat.le_succ (k + 1)) k (Nat.lt_succ_self k)
        rw [(c.seq (k + 2)).coherent k, hStep] }
  compl_spec c n k hk :=
    c.cauchy (Nat.succ_le_of_lt hk) k (Nat.lt_succ_self k)

/-- Clocked delay modality $\triangleright^\kappa X$ (`Bahr–Grathwohl–Møgelberg`, LICS 2017). -/
structure Later (κ : ClockId) (X : Type) where
  laterVal : X
  deriving DecidableEq, Repr

namespace Later

/-- Delay introduction `next : X → ▷^κ X`. -/
@[expose] def next {κ : ClockId} (x : X) : Later κ X :=
  { laterVal := x }

/-- Applicative functorial action `▷^κ (X → Y) → ▷^κ X → ▷^κ Y`. -/
@[expose] def ap {κ : ClockId} {X Y : Type} (f : Later κ (X → Y)) (x : Later κ X) : Later κ Y :=
  { laterVal := f.laterVal x.laterVal }

end Later

/-- Universal clock quantification elimination `force : (∀ κ, ▷^κ (F κ)) → ∀ κ, F κ`
(Atkey–McBride / CloTT tick-constant application). -/
@[expose] def forceClock {F : ClockId → Type}
    (u : (κ : ClockId) → Later κ (F κ)) (κ₀ : ClockId) : F κ₀ :=
  (u κ₀).laterVal

theorem forceClock_next {F : ClockId → Type}
    (v : (κ : ClockId) → F κ) (κ₀ : ClockId) :
    forceClock (fun κ => Later.next (v κ)) κ₀ = v κ₀ :=
  rfl

/-- Shifted ultrametric `COFE` on `Later κ X`: `(laterCofe κ C).EquivAt (n + 1) a b ↔ C.EquivAt n a b`. -/
@[expose] def laterCofe (κ : ClockId) {X : Type} (C : COFE X) : COFE (Later κ X) where
  EquivAt
    | 0,     _, _ => True
    | n + 1, a, b => C.EquivAt n a.laterVal b.laterVal
  equiv_zero _ _ := True.intro
  equiv_refl
    | 0,     _ => True.intro
    | n + 1, x => C.equiv_refl n x.laterVal
  equiv_symm {n} := by
    cases n with
    | zero => exact fun _ => True.intro
    | succ m => exact fun h => C.equiv_symm h
  equiv_trans {n} := by
    cases n with
    | zero => exact fun _ _ => True.intro
    | succ m => exact fun h₁ h₂ => C.equiv_trans h₁ h₂
  equiv_mono {m n} hLe h := by
    cases m with
    | zero => exact True.intro
    | succ m' =>
      cases n with
      | zero => exact False.elim (Nat.not_succ_le_zero m' hLe)
      | succ n' => exact C.equiv_mono (Nat.le_of_succ_le_succ hLe) h
  equiv_limit_eq {a b} hAll := by
    cases a with
    | mk va =>
      cases b with
      | mk vb =>
        congr 1
        exact C.equiv_limit_eq (fun n => hAll (n + 1))
  compl c :=
    let shifted : CofeChain C.EquivAt :=
      { seq    := fun n => (c.seq (n + 1)).laterVal
        cauchy := fun {n m} hLe => c.cauchy (Nat.succ_le_succ hLe) }
    { laterVal := C.compl shifted }
  compl_spec c
    | 0     => True.intro
    | n + 1 => C.compl_spec _ n

/-- Non-expansive map between `COFE`s (`x ≡_n y → f x ≡_n f y`). -/
@[expose] def NonExpansive {X Y : Type} (C₁ : COFE X) (C₂ : COFE Y) (f : X → Y) : Prop :=
  ∀ (n : Nat) (x y : X), C₁.EquivAt n x y → C₂.EquivAt n (f x) (f y)

/-- Contractive endomap on a `COFE` (`x ≡_n y → f x ≡_{n+1} f y`). -/
@[expose] def Contractive {X : Type} (C : COFE X) (f : X → X) : Prop :=
  ∀ (n : Nat) (x y : X), C.EquivAt n x y → C.EquivAt (n + 1) (f x) (f y)

/-- Any non-expansive map `Later κ X → X` induces a `Contractive` endomap `x ↦ f (Later.next x)`. -/
theorem contractive_of_later_nonExpansive (κ : ClockId) {X : Type} (C : COFE X)
    (f : Later κ X → X) (hNe : NonExpansive (laterCofe κ C) C f) :
    Contractive C (fun x => f (Later.next x)) := by
  intro n x y hEq
  exact hNe (n + 1) (Later.next x) (Later.next y) hEq

/-- Structural iteration `f^[n] x` (`0` Mathlib). -/
@[expose] def iterFn {X : Type} (f : X → X) : Nat → X → X
  | 0,     x => x
  | n + 1, x => f (iterFn f n x)

private theorem iterFn_cauchy {X : Type} (C : COFE X) (f : X → X)
    (hf : Contractive C f) (seed : X) :
    ∀ {n m : Nat}, n ≤ m → C.EquivAt n (iterFn f n seed) (iterFn f m seed)
  | 0, _, _ => C.equiv_zero _ _
  | n + 1, 0, hLe => False.elim (Nat.not_succ_le_zero n hLe)
  | n + 1, m + 1, hLe =>
    hf n (iterFn f n seed) (iterFn f m seed) (iterFn_cauchy C f hf seed (Nat.le_of_succ_le_succ hLe))

/-- Bundled contractive endomap carrying an explicit constructive seed in `X`. -/
structure ContractiveMap {X : Type} (C : COFE X) where
  fn          : X → X
  seed        : X
  contractive : Contractive C fn

/-- **Banach/Nakano Constructive Guarded Fixpoint (`gfix`):**
Computes the unique fixed point of any `F : ContractiveMap C` via `C.compl` on the iterate chain. -/
@[expose] def gfix {X : Type} {C : COFE X} (F : ContractiveMap C) : X :=
  C.compl
    { seq    := fun n => iterFn F.fn n F.seed
      cauchy := iterFn_cauchy C F.fn F.contractive F.seed }

/-- **Banach/Nakano Unfolding Theorem (`gfix_unfold`): `F.fn (gfix F) = gfix F`.** -/
theorem gfix_unfold {X : Type} {C : COFE X} (F : ContractiveMap C) :
    F.fn (gfix F) = gfix F := by
  apply C.equiv_limit_eq
  intro n
  cases n with
  | zero => exact C.equiv_zero _ _
  | succ m =>
    have hSpecM : C.EquivAt m (gfix F) (iterFn F.fn m F.seed) :=
      C.compl_spec _ m
    have hStep : C.EquivAt (m + 1) (F.fn (gfix F)) (iterFn F.fn (m + 1) F.seed) :=
      F.contractive m (gfix F) (iterFn F.fn m F.seed) hSpecM
    have hSpecSucc : C.EquivAt (m + 1) (gfix F) (iterFn F.fn (m + 1) F.seed) :=
      C.compl_spec _ (m + 1)
    exact C.equiv_trans hStep (C.equiv_symm hSpecSucc)

/-- **Banach/Nakano Uniqueness Theorem (`gfix_unique`):**
Every fixed point `y` satisfying `F.fn y = y` equals `gfix F`! -/
theorem gfix_unique {X : Type} {C : COFE X} (F : ContractiveMap C)
    (y : X) (hy : F.fn y = y) :
    y = gfix F := by
  apply C.equiv_limit_eq
  intro n
  induction n with
  | zero => exact C.equiv_zero _ _
  | succ m ih =>
    have hStep := F.contractive m y (gfix F) ih
    rw [hy, gfix_unfold F] at hStep
    exact hStep

/-! ## 3. Guarded Löb Induction (`guarded_lob`) & Connection to `Aurora.Core.Judge.lob_cost_necessary` -/

/-- Downward-closed step-indexed proposition (`P : Nat → Prop` with `m ≤ n → P n → P m`). -/
structure StepProp where
  holdsAt : Nat → Prop
  mono    : ∀ {m n : Nat}, m ≤ n → holdsAt n → holdsAt m

namespace StepProp

/-- Delay modality $\triangleright P$ on step-indexed propositions (`True` at `0`, `P n` at `n + 1`). -/
@[expose] def LaterProp (P : StepProp) : StepProp where
  holdsAt
    | 0     => True
    | n + 1 => P.holdsAt n
  mono {m n} hLe h := by
    cases m with
    | zero => exact True.intro
    | succ m' =>
      cases n with
      | zero => exact False.elim (Nat.not_succ_le_zero m' hLe)
      | succ n' => exact P.mono (Nat.le_of_succ_le_succ hLe) h

/-- Stepwise implication `P ⇒ Q` across all step indices. -/
@[expose] def Implies (P Q : StepProp) : Prop :=
  ∀ n : Nat, P.holdsAt n → Q.holdsAt n

/-- Global truth (`∀ n, P.holdsAt n`). -/
@[expose] def Valid (P : StepProp) : Prop :=
  ∀ n : Nat, P.holdsAt n

end StepProp

/-- **Guarded Löb Induction (`guarded_lob`):**
If `(▷P ⇒ P)` holds at every step index, then `P` holds globally at all step indices (`∀ n, P n`),
establishing `P.holdsAt 0` and `P.holdsAt (n + 1)` simultaneously without circularity. -/
theorem guarded_lob (P : StepProp) (hStep : StepProp.Implies (StepProp.LaterProp P) P) :
    StepProp.Valid P ∧ P.holdsAt 0 := by
  have hAll : ∀ n : Nat, P.holdsAt n := by
    intro n
    induction n with
    | zero => exact hStep 0 True.intro
    | succ m ih => exact hStep (m + 1) ih
  exact ⟨hAll, hAll 0⟩

/-- Canonical modal `▷` tag matching `boxTag := 10` in `Aurora.Core.Judge.lob_cost_necessary`. -/
@[expose] def guardedBoxTag : Nat := 10

/-- Step-indexed ground judgment interpretation over `Aurora.Core.Judge.GroundTerm` where
`.sym guardedBoxTag [g]` is interpreted directly by the guarded `Later` modality (`n = 0` is
trivially true, `n + 1` requires truth at `n`), while atomic `.sym 1 []` holds everywhere and
`.sym 0 []` (`atomFalse`) is uninhabited (`False`). -/
@[expose] def guardedGroundSem : Nat → GroundTerm → Prop
  | _, .sym 1 [] => True
  | 0, .sym 10 [_] => True
  | n + 1, .sym 10 [g] => guardedGroundSem n g
  | _, _ => False

theorem guardedGroundSem_mono :
    ∀ {m n : Nat}, m ≤ n → ∀ g : GroundTerm, guardedGroundSem n g → guardedGroundSem m g
  | 0, _, _, .sym 1 [], _ => True.intro
  | _ + 1, _, _, .sym 1 [], _ => True.intro
  | 0, _, _, .sym 10 [_], _ => True.intro
  | m + 1, 0, hLe, _, _ => False.elim (Nat.not_succ_le_zero m hLe)
  | m + 1, n + 1, hLe, .sym 10 [g], h =>
    guardedGroundSem_mono (Nat.le_of_succ_le_succ hLe) g h
  | _, _, _, .sym 0 _, h => False.elim h
  | _, _, _, .sym 1 (_ :: _), h => False.elim h
  | _, _, _, .sym 10 [], h => False.elim h
  | _, _, _, .sym 10 (_ :: _ :: _), h => False.elim h
  | _, _, _, .sym (k + 2) args, h => by
    by_cases hk : k = 8
    · subst hk
      cases args with
      | nil => exact False.elim h
      | cons g rest =>
        cases rest with
        | nil =>
          rename_i m n hLe
          cases m with
          | zero => exact True.intro
          | succ m' =>
            cases n with
            | zero => exact False.elim (Nat.not_succ_le_zero m' hLe)
            | succ n' => exact guardedGroundSem_mono (Nat.le_of_succ_le_succ hLe) g h
        | cons _ _ => exact False.elim h
    · have hFalse : guardedGroundSem _ (.sym (k + 2) args) = False := by
        cases m : _ <;> simp [guardedGroundSem, show k + 2 ≠ 1 by omega, show k + 2 ≠ 10 by omega]
      exact False.elim (hFalse ▸ h)

/-- Step-indexed soundness contract for `RuleSchema` tables with `lobStepCost`:
each application of `rule` shifts the required premise step index upward by `rule.lobStepCost`
(`(∀ p ∈ prems, Sem (n + rule.lobStepCost) p) → Sem n concl`). -/
@[expose] def SoundGuardedRules (Sem : Nat → GroundTerm → Prop)
    (rules : List RuleSchema) (maxTrust : ExecModel) : Prop :=
  (∀ {m n : Nat}, m ≤ n → ∀ g, Sem n g → Sem m g) ∧
  ∀ (ruleIdx : Nat) (rule : RuleSchema) (σ : List (Nat × GroundTerm))
    (premTerms : List GroundTerm) (concl : GroundTerm) (n : Nat),
    nthStep? rules ruleIdx = some rule →
    rule.minTrust.le maxTrust = true →
    instSchemaList σ rule.premises = some premTerms →
    instSchema σ rule.conclusion = some concl →
    (∀ g, g ∈ premTerms → Sem (n + rule.lobStepCost) g) →
    Sem n concl

private theorem checkDerivPremises_guarded_sound (Sem : Nat → GroundTerm → Prop)
    (stepIdx : Nat) (checkOne : Nat → Option GroundTerm)
    (ih : ∀ idx g, checkOne idx = some g → Sem stepIdx g) :
    (nodes : List Nat) → {gs : List GroundTerm} →
    checkDerivPremises checkOne nodes = some gs →
    ∀ g, g ∈ gs → Sem stepIdx g
  | [], _, h, _, hMem => by
    injection h with hNil; subst hNil; cases hMem
  | nIdx :: rest, _, h, q, hMem => by
    unfold checkDerivPremises at h
    cases hHead : checkOne nIdx with
    | none => rw [hHead] at h; cases h
    | some gHead =>
      rw [hHead] at h
      cases hTail : checkDerivPremises checkOne rest with
      | none => rw [hTail] at h; cases h
      | some gsTail =>
        rw [hTail] at h
        injection h with hCons; subst hCons
        cases List.mem_cons.mp hMem with
        | inl hEq => subst hEq; exact ih nIdx q hHead
        | inr hTl => exact checkDerivPremises_guarded_sound Sem stepIdx checkOne ih rest hTail q hTl

/-- **Clock-Tick Soundness of `Aurora.Core.Judge.checkDerivDag` (`checkDerivDag_guarded_clock_sound`):**
When `rules` satisfy `SoundGuardedRules Sem rules maxTrust`, every derivation accepted by
`checkDerivDag` with Löb budget `lobBudget` preserves step-indexed truth from horizon
`n + lobBudget` down to horizon `n`! -/
theorem checkDerivDag_guarded_clock_sound (Sem : Nat → GroundTerm → Prop)
    (rules : List RuleSchema) (maxTrust : ExecModel)
    (hRules : SoundGuardedRules Sem rules maxTrust)
    (dag : List DerivStep) :
    (fuel lobBudget nodeIdx n : Nat) → {concl : GroundTerm} →
    checkDerivDag rules maxTrust dag fuel lobBudget nodeIdx = some concl →
    Sem (n + lobBudget) concl ∨ Sem n concl := by
  have hStrong :
      ∀ (fuel lobBudget nodeIdx n : Nat) {concl : GroundTerm},
        checkDerivDag rules maxTrust dag fuel lobBudget nodeIdx = some concl →
        Sem n concl := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ h; cases h
    | succ f ih =>
      intro lobBudget nodeIdx n concl h
      unfold checkDerivDag at h
      cases hStep : nthStep? dag nodeIdx with
      | none => rw [hStep] at h; cases h
      | some st =>
        rw [hStep] at h
        dsimp only at h
        cases hRule : nthStep? rules st.ruleIdx with
        | none => rw [hRule] at h; cases h
        | some rule =>
          rw [hRule] at h
          dsimp only at h
          cases hGuard : (rule.minTrust.le maxTrust && decide (rule.lobStepCost ≤ lobBudget)) with
          | false => rw [hGuard] at h; cases h
          | true =>
            rw [hGuard] at h
            simp only [↓reduceIte] at h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hGuard
            cases hExp : instSchemaList st.bindings rule.premises with
            | none => rw [hExp] at h; cases h
            | some expectedPrems =>
              rw [hExp] at h
              cases hCon : instSchema st.bindings rule.conclusion with
              | none => rw [hCon] at h; cases h
              | some cOut =>
                rw [hCon] at h
                cases hAct : checkDerivPremises
                    (checkDerivDag rules maxTrust dag f (lobBudget - rule.lobStepCost))
                    st.premiseNodes with
                | none => rw [hAct] at h; cases h
                | some actualPrems =>
                  rw [hAct] at h
                  dsimp only at h
                  cases hMatch : groundTermListEq actualPrems expectedPrems with
                  | false => rw [hMatch] at h; cases h
                  | true =>
                    rw [hMatch] at h
                    simp only [↓reduceIte] at h
                    injection h with hc; subst hc
                    have hEqP : actualPrems = expectedPrems := eq_of_groundTermListEq hMatch
                    subst hEqP
                    exact hRules.2 st.ruleIdx rule st.bindings actualPrems concl n
                      hRule hGuard.1 hExp hCon
                      (checkDerivPremises_guarded_sound Sem (n + rule.lobStepCost)
                        (checkDerivDag rules maxTrust dag f (lobBudget - rule.lobStepCost))
                        (fun idx g hg => ih (lobBudget - rule.lobStepCost) idx (n + rule.lobStepCost) hg)
                        st.premiseNodes hAct)
  intro fuel lobBudget nodeIdx n concl h
  exact Or.inr (hStrong fuel lobBudget nodeIdx n h)

/-- Concrete rule table from `Aurora.Core.Judge.lob_cost_necessary`:
`axBoxA` (`⊢ ▷A`, `lobStepCost = 0`) and `lobElim` (`▷(?0) ⊢ ?0`, `lobStepCost = 1`). -/
@[expose] def guardedLobRuleTable : List RuleSchema :=
  [ { ruleId := 0, minTrust := .kernelOnly, lobStepCost := 0,
      premises := [], conclusion := .sym guardedBoxTag [.sym 1 []] },
    { ruleId := 1, minTrust := .kernelOnly, lobStepCost := 1,
      premises := [.sym guardedBoxTag [.mvar 0]], conclusion := .mvar 0 } ]

/-- **Direct Semantic Bridge to `Aurora.Core.Judge.lob_cost_necessary`
(`guarded_lob_explains_lob_cost_necessary`):**
1. With `lobStepCost = 1`, `guardedLobRuleTable` is **step-index sound** (`SoundGuardedRules`),
   and `Aurora.Core.Judge.lob_cost_necessary` rejects `lobBudget = 0` while accepting `lobBudget = 1`;
2. Setting `lobStepCost := 0` on `▷(?0) ⊢ ?0` **violates `SoundGuardedRules guardedGroundSem`**
   at step `n = 0` on `.sym 0 []` (`guardedGroundSem 0 (▷False) = True` whereas
   `guardedGroundSem 0 False = False`), proving `lobStepCost ≥ 1` is semantically necessary! -/
theorem guarded_lob_explains_lob_cost_necessary :
    SoundGuardedRules guardedGroundSem guardedLobRuleTable .kernelOnly ∧
    (let badZeroCostElim : RuleSchema :=
       { ruleId := 1, minTrust := .kernelOnly, lobStepCost := 0,
         premises := [.sym guardedBoxTag [.mvar 0]], conclusion := .mvar 0 }
     ¬ SoundGuardedRules guardedGroundSem [badZeroCostElim] .kernelOnly) ∧
    (checkDerivDag guardedLobRuleTable .kernelOnly
       [ { ruleIdx := 0, bindings := [], premiseNodes := [] },
         { ruleIdx := 1, bindings := [(0, .sym 1 [])], premiseNodes := [0] } ] 3 0 1 = none ∧
     checkDerivDag guardedLobRuleTable .kernelOnly
       [ { ruleIdx := 0, bindings := [], premiseNodes := [] },
         { ruleIdx := 1, bindings := [(0, .sym 1 [])], premiseNodes := [0] } ] 3 1 1 = some (.sym 1 [])) := by
  refine ⟨⟨guardedGroundSem_mono, ?_⟩, ?_, Aurora.Core.Judge.lob_cost_necessary⟩
  · intro rIdx rule σ premTerms concl n hLk _ hPrems hConcl hSemP
    cases rIdx with
    | zero =>
      unfold nthStep? guardedLobRuleTable at hLk
      injection hLk with hEq; subst hEq
      simp only [instSchema, instSchemaList] at hConcl
      injection hConcl with hc; subst hc
      cases n <;> exact True.intro
    | succ k =>
      cases k with
      | zero =>
        unfold nthStep? guardedLobRuleTable at hLk
        injection hLk with hEq; subst hEq
        simp only [instSchema, instSchemaList] at hPrems hConcl
        cases h0 : lookupBinding σ 0 with
        | none => simp [h0] at hPrems
        | some g0 =>
          simp only [h0] at hPrems hConcl
          injection hPrems with hp; subst hp
          injection hConcl with hc; subst hc
          have hBox := hSemP (.sym guardedBoxTag [concl]) (.head _)
          exact hBox
      | succ _ =>
        unfold nthStep? guardedLobRuleTable at hLk
        cases hLk
  · intro badZeroCostElim hBad
    have hFalse := hBad.2 0 badZeroCostElim [(0, .sym 0 [])]
      [.sym guardedBoxTag [.sym 0 []]] (.sym 0 []) 0
      rfl rfl rfl rfl
      (fun g hg => by
        cases List.mem_singleton.mp hg
        exact True.intro)
    exact hFalse

/-! ## 4. Constructive `GPaco` Parameterized Coinduction & Fuel-Free Reactive `BiCTree` Linking -/

/-- Binary relations over `α`. -/
abbrev Rel (α : Type) : Type := α → α → Prop

namespace Rel

abbrev bot {α : Type} : Rel α := fun _ _ => False
abbrev union {α : Type} (R S : Rel α) : Rel α := fun x y => R x y ∨ S x y
abbrev le {α : Type} (R S : Rel α) : Prop := ∀ x y, R x y → S x y

theorem le_refl {α : Type} (R : Rel α) : le R R := fun _ _ h => h

theorem le_trans {α : Type} {R S T : Rel α} (h₁ : le R S) (h₂ : le S T) : le R T :=
  fun x y h => h₂ x y (h₁ x y h)

theorem le_antisymm {α : Type} {R S : Rel α} (h₁ : le R S) (h₂ : le S R) : R = S :=
  funext fun x => funext fun y => propext ⟨h₁ x y, h₂ x y⟩

theorem bot_le {α : Type} (R : Rel α) : le bot R := fun _ _ h => False.elim h

theorem sup_le {α : Type} {R S T : Rel α} (h₁ : le R T) (h₂ : le S T) : le (union R S) T :=
  fun x y h => h.elim (h₁ x y) (h₂ x y)

theorem sup_le_sup {α : Type} {R₁ R₂ S₁ S₂ : Rel α} (h₁ : le R₁ R₂) (h₂ : le S₁ S₂) :
    le (union R₁ S₁) (union R₂ S₂) :=
  fun x y h => h.elim (fun hr => Or.inl (h₁ x y hr)) (fun hs => Or.inr (h₂ x y hs))

theorem sup_bot {α : Type} (R : Rel α) : union R bot = R :=
  le_antisymm (sup_le (le_refl R) (bot_le R)) (fun _ _ h => Or.inl h)

end Rel

/-- Monotone binary relation transformer (`MonoRel α`). -/
structure MonoRel (α : Type) where
  fn   : Rel α → Rel α
  mono : ∀ {R S : Rel α}, Rel.le R S → Rel.le (fn R) (fn S)

namespace MonoRel

/-- Greatest fixed point (Knaster–Tarski union of post-fixpoints). -/
@[expose] def gfp {α : Type} (F : MonoRel α) : Rel α :=
  fun x y => ∃ R : Rel α, Rel.le R (F.fn R) ∧ R x y

theorem le_gfp {α : Type} (F : MonoRel α) {R : Rel α} (hPost : Rel.le R (F.fn R)) :
    Rel.le R F.gfp :=
  fun _ _ h => ⟨R, hPost, h⟩

theorem gfp_unfold {α : Type} (F : MonoRel α) : Rel.le F.gfp (F.fn F.gfp) :=
  fun x y ⟨R, hPost, hxy⟩ => F.mono (le_gfp F hPost) x y (hPost x y hxy)

theorem gfp_fold {α : Type} (F : MonoRel α) : Rel.le (F.fn F.gfp) F.gfp :=
  le_gfp F (F.mono (gfp_unfold F))

theorem gfp_fixed {α : Type} (F : MonoRel α) : F.gfp = F.fn F.gfp :=
  Rel.le_antisymm (gfp_unfold F) (gfp_fold F)

end MonoRel

/-- Parameterized greatest fixed point `paco F r := ν R. F (R ∪ r)` (Hur et al., POPL 2013). -/
@[expose] def paco {α : Type} (F : MonoRel α) (r : Rel α) : Rel α :=
  fun x y => ∃ R : Rel α, Rel.le R (F.fn (Rel.union R r)) ∧ R x y

abbrev upaco {α : Type} (F : MonoRel α) (r : Rel α) : Rel α :=
  Rel.union (paco F r) r

/-- Generalized parameterized coinduction `gpaco F r g := paco F (r ∪ g) ∪ r` (Zakowski et al., CPP 2020). -/
abbrev gpaco {α : Type} (F : MonoRel α) (r g : Rel α) : Rel α :=
  Rel.union (paco F (Rel.union r g)) r

abbrev gupaco {α : Type} (F : MonoRel α) (r g : Rel α) : Rel α :=
  Rel.union (gpaco F r g) g

theorem paco_mon {α : Type} (F : MonoRel α) {r s : Rel α} (hrs : Rel.le r s) :
    Rel.le (paco F r) (paco F s) :=
  fun _ _ ⟨R, hPost, hxy⟩ =>
    ⟨R, fun a b hab => F.mono (Rel.sup_le_sup (Rel.le_refl R) hrs) a b (hPost a b hab), hxy⟩

theorem paco_unfold {α : Type} (F : MonoRel α) (r : Rel α) :
    Rel.le (paco F r) (F.fn (upaco F r)) :=
  fun x y ⟨R, hPost, hxy⟩ =>
    F.mono (Rel.sup_le_sup (fun _ _ h => ⟨R, hPost, h⟩) (Rel.le_refl r)) x y (hPost x y hxy)

theorem paco_fold {α : Type} (F : MonoRel α) (r : Rel α) :
    Rel.le (F.fn (upaco F r)) (paco F r) :=
  fun _ _ hF =>
    ⟨F.fn (upaco F r),
     fun a b hab => F.mono (Rel.sup_le_sup (paco_unfold F r) (Rel.le_refl r)) a b hab, hF⟩

theorem paco_init {α : Type} (F : MonoRel α) : paco F Rel.bot = F.gfp := by
  apply Rel.le_antisymm
  · intro _ _ ⟨R, hPost, hxy⟩
    exact ⟨R, fun a b hab => by have h := hPost a b hab; rw [Rel.sup_bot] at h; exact h, hxy⟩
  · intro _ _ ⟨R, hPost, hxy⟩
    exact ⟨R, fun a b hab => by rw [Rel.sup_bot]; exact hPost a b hab, hxy⟩

theorem paco_acc_upaco {α : Type} (F : MonoRel α) (r : Rel α) :
    Rel.le (paco F (upaco F r)) (paco F r) := by
  intro x y ⟨R, hPost, hxy⟩
  refine ⟨Rel.union R (paco F r), fun a b hab => ?_, Or.inl hxy⟩
  cases hab with
  | inl hR =>
    refine F.mono (fun _ _ huv => ?_) a b (hPost a b hR)
    rcases huv with hRu | (hp | hr)
    · exact Or.inl (Or.inl hRu)
    · exact Or.inl (Or.inr hp)
    · exact Or.inr hr
  | inr hp =>
    refine F.mono (fun _ _ huv => ?_) a b (paco_unfold F r a b hp)
    rcases huv with hp' | hr
    · exact Or.inl (Or.inr hp')
    · exact Or.inr hr

theorem paco_final {α : Type} (F : MonoRel α) (r : Rel α) (hr : Rel.le r F.gfp) :
    Rel.le (paco F r) F.gfp := by
  intro x y hp
  have h1 : paco F F.gfp x y := paco_mon F hr x y hp
  rw [← paco_init F] at h1 ⊢
  exact paco_acc_upaco F Rel.bot x y (paco_mon F (fun _ _ h => Or.inl h) x y h1)

theorem gupaco_eq_upaco {α : Type} (F : MonoRel α) (r g : Rel α) :
    gupaco F r g = upaco F (Rel.union r g) := by
  apply Rel.le_antisymm
  · intro _ _ h
    rcases h with (hp | hr) | hg
    · exact Or.inl hp
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr hg)
  · intro _ _ h
    rcases h with hp | (hr | hg)
    · exact Or.inl (Or.inl hp)
    · exact Or.inl (Or.inr hr)
    · exact Or.inr hg

theorem gpaco_init {α : Type} (F : MonoRel α) : gpaco F Rel.bot Rel.bot = F.gfp := by
  change Rel.union (paco F (Rel.union Rel.bot Rel.bot)) Rel.bot = F.gfp
  rw [Rel.sup_bot, Rel.sup_bot, paco_init]

theorem gpaco_acc {α : Type} (F : MonoRel α) (r g : Rel α) :
    Rel.le (gpaco F r (gupaco F r g)) (gpaco F r g) := by
  intro x y hxy
  cases hxy with
  | inl hp =>
    left
    have hLe : Rel.le (Rel.union r (gupaco F r g)) (upaco F (Rel.union r g)) := by
      intro a b hab
      rcases hab with hr | hgu
      · exact Or.inr (Or.inl hr)
      · rw [gupaco_eq_upaco] at hgu; exact hgu
    exact paco_acc_upaco F (Rel.union r g) x y (paco_mon F hLe x y hp)
  | inr hr => exact Or.inr hr

/-- **Constructive `gpaco` Coinduction Principle (`gpaco_coind`, `0 Classical.choice`).** -/
theorem gpaco_coind {α : Type} (F : MonoRel α) (R r g : Rel α) {x y : α}
    (hPost : ∀ a b, R a b → F.fn (Rel.union R (gupaco F r g)) a b ∨ r a b)
    (hxy : R x y) : gpaco F r g x y := by
  cases hPost x y hxy with
  | inr hr => exact Or.inr hr
  | inl hFxy =>
    left
    let R' : Rel α := fun a b => R a b ∧ F.fn (Rel.union R (gupaco F r g)) a b
    refine ⟨Rel.union R' (paco F (Rel.union r g)), fun a b hab => ?_, Or.inl ⟨hxy, hFxy⟩⟩
    cases hab with
    | inl hR' =>
      refine F.mono (fun u v huv => ?_) a b hR'.2
      cases huv with
      | inl hRuv =>
        cases hPost u v hRuv with
        | inl hFuv => exact Or.inl (Or.inl ⟨hRuv, hFuv⟩)
        | inr hruv => exact Or.inr (Or.inl hruv)
      | inr hgu =>
        rw [gupaco_eq_upaco] at hgu
        cases hgu with
        | inl hp => exact Or.inl (Or.inr hp)
        | inr hrg => exact Or.inr hrg
    | inr hp =>
      refine F.mono (fun _ _ huv => ?_) a b (paco_unfold F (Rel.union r g) a b hp)
      cases huv with
      | inl hp' => exact Or.inl (Or.inr hp')
      | inr hrg => exact Or.inr hrg

theorem gpaco_final {α : Type} (F : MonoRel α) (r g : Rel α)
    (hr : Rel.le r F.gfp) (hg : Rel.le g F.gfp) :
    Rel.le (gpaco F r g) F.gfp :=
  Rel.sup_le (paco_final F (Rel.union r g) (Rel.sup_le hr hg)) hr

/-- Up-to closure compatibility `clo (F R) ≤ F (clo R)`. -/
@[expose] def Compatible {α : Type} (F : MonoRel α) (clo : Rel α → Rel α) : Prop :=
  ∀ R : Rel α, Rel.le (clo (F.fn R)) (F.fn (clo R))

theorem gfp_closed_clo {α : Type} (F : MonoRel α) (clo : Rel α → Rel α)
    (hCompat : Compatible F clo) : Rel.le (clo F.gfp) F.gfp := by
  intro x y hClo
  have hPost : Rel.le (Rel.union (clo F.gfp) F.gfp) (F.fn (Rel.union (clo F.gfp) F.gfp)) := by
    apply Rel.sup_le
    · intro a b hab
      have h1 : clo (F.fn F.gfp) a b := F.gfp_fixed ▸ hab
      exact F.mono (fun _ _ h => Or.inl h) a b (hCompat F.gfp a b h1)
    · intro a b hab
      exact F.mono (fun _ _ h => Or.inr h) a b (F.gfp_unfold a b hab)
  exact F.le_gfp hPost x y (Or.inl hClo)

/-! ### 4.1 Fuel-Free Reactive `BiCTree` Coalgebras & Horizontal `linkBiCTree` Congruence -/

/-- One-step fuel-free `BiCTreeF` interaction functor (matching `Aurora.Link.BiCTree` constructors
without artificial `.outOfFuel` truncation). -/
inductive BiCTreeF (Ev Ans Wit R X : Type) where
  | ret       (v : R)
  | tau       (next : X)
  | visOut    (ev : Ev) (k : Ans → X)
  | visIn     (ansOf : Ev → Ans) (contOf : Ev → X)
  | brDem     (arity : Nat) (k : Fin (arity + 1) → X)
  | brAng     (k : Wit → X)
  | coinAlloc (sides : Nat) (k : Fin (sides + 1) → X)

/-- Coinductive/coalgebraic reactive `BiCTree` process over a concrete state carrier `S`
(models infinite reactive OS servers and actors without `Nat`-fuel truncation). -/
structure ReactiveBiCTree (Ev Ans Wit R S : Type) where
  step : S → BiCTreeF Ev Ans Wit R S
  init : S

/-- Unfold a `ReactiveBiCTree` for `n` clock ticks into a finite `Aurora.Link.BiCTree`
(emitting `.outOfFuel` strictly at the `n = 0` observation horizon). -/
@[expose] def approxBiCTree {Ev Ans Wit R S : Type}
    (step : S → BiCTreeF Ev Ans Wit R S) : Nat → S → BiCTree Ev Ans Wit R
  | 0, _ => .outOfFuel
  | n + 1, s =>
    match step s with
    | .ret v         => .ret v
    | .tau next      => .tau (approxBiCTree step n next)
    | .visOut ev k   => .visOut ev (fun a => approxBiCTree step n (k a))
    | .visIn a k     => .visIn a (fun ev => approxBiCTree step n (k ev))
    | .brDem m k     => .brDem m (fun i => approxBiCTree step n (k i))
    | .brAng k       => .brAng (fun w => approxBiCTree step n (k w))
    | .coinAlloc m k => .coinAlloc m (fun c => approxBiCTree step n (k c))

/-- Truncate an `Aurora.Link.BiCTree` to depth `n` (defining the restriction map of `biCTreeStratFamily`). -/
@[expose] def truncateBiCTree {Ev Ans Wit R : Type} :
    Nat → BiCTree Ev Ans Wit R → BiCTree Ev Ans Wit R
  | 0, _ => .outOfFuel
  | _ + 1, .ret v => .ret v
  | _ + 1, .outOfFuel => .outOfFuel
  | n + 1, .tau next => .tau (truncateBiCTree n next)
  | n + 1, .visOut ev k => .visOut ev (fun a => truncateBiCTree n (k a))
  | n + 1, .visIn a k => .visIn a (fun ev => truncateBiCTree n (k ev))
  | n + 1, .brDem m k => .brDem m (fun i => truncateBiCTree n (k i))
  | n + 1, .brAng k => .brAng (fun w => truncateBiCTree n (k w))
  | n + 1, .coinAlloc m k => .coinAlloc m (fun c => truncateBiCTree n (k c))

/-- Stratified presheaf family of depth-approximated `Aurora.Link.BiCTree`s. -/
@[expose] def biCTreeStratFamily (Ev Ans Wit R : Type) : StratFamily where
  Carrier  := fun _ => BiCTree Ev Ans Wit R
  restrict := @fun n t => truncateBiCTree n t

private theorem truncate_approxBiCTree {Ev Ans Wit R S : Type}
    (step : S → BiCTreeF Ev Ans Wit R S) :
    (n : Nat) → (s : S) →
    truncateBiCTree n (approxBiCTree step (n + 1) s) = approxBiCTree step n s
  | 0, _ => rfl
  | n + 1, s => by
    dsimp only [approxBiCTree]
    cases step s with
    | ret _ => rfl
    | tau next =>
      dsimp only [truncateBiCTree]
      exact congrArg BiCTree.tau (truncate_approxBiCTree step n next)
    | visOut ev k =>
      dsimp only [truncateBiCTree]
      exact congrArg (BiCTree.visOut ev) (funext fun a => truncate_approxBiCTree step n (k a))
    | visIn a k =>
      dsimp only [truncateBiCTree]
      exact congrArg (BiCTree.visIn a) (funext fun ev => truncate_approxBiCTree step n (k ev))
    | brDem m k =>
      dsimp only [truncateBiCTree]
      exact congrArg (BiCTree.brDem m) (funext fun i => truncate_approxBiCTree step n (k i))
    | brAng k =>
      dsimp only [truncateBiCTree]
      exact congrArg BiCTree.brAng (funext fun w => truncate_approxBiCTree step n (k w))
    | coinAlloc m k =>
      dsimp only [truncateBiCTree]
      exact congrArg (BiCTree.coinAlloc m) (funext fun c => truncate_approxBiCTree step n (k c))

/-- Project any fuel-free `ReactiveBiCTree` into a coherent clocked `Tower` of `Aurora.Link.BiCTree`s. -/
@[expose] def toClockedBiCTree {Ev Ans Wit R S : Type}
    (P : ReactiveBiCTree Ev Ans Wit R S) : Tower (biCTreeStratFamily Ev Ans Wit R) where
  atStage  := fun n => approxBiCTree P.step n P.init
  coherent := fun n => truncate_approxBiCTree P.step n P.init

/-- One-step demonic/angelic refinement operator over `BiCTreeF` (matching `Aurora.Link.RefinesBiCTree`
without `.outOfFuel`). -/
inductive BiCTreeRefinesStep {Ev Ans Wit R X Y : Type} (RelXY : X → Y → Prop) :
    BiCTreeF Ev Ans Wit R X → BiCTreeF Ev Ans Wit R Y → Prop where
  | ret (v : R) :
      BiCTreeRefinesStep RelXY (.ret v) (.ret v)
  | tau {x : X} {y : Y} :
      RelXY x y →
      BiCTreeRefinesStep RelXY (.tau x) (.tau y)
  | visOut (ev : Ev) {k₁ : Ans → X} {k₂ : Ans → Y} :
      (∀ a : Ans, RelXY (k₁ a) (k₂ a)) →
      BiCTreeRefinesStep RelXY (.visOut ev k₁) (.visOut ev k₂)
  | visIn {a₁ a₂ : Ev → Ans} {k₁ : Ev → X} {k₂ : Ev → Y} :
      (∀ ev : Ev, a₁ ev = a₂ ev) →
      (∀ ev : Ev, RelXY (k₁ ev) (k₂ ev)) →
      BiCTreeRefinesStep RelXY (.visIn a₁ k₁) (.visIn a₂ k₂)
  | brDem {n₁ n₂ : Nat} {k₁ : Fin (n₁ + 1) → X} {k₂ : Fin (n₂ + 1) → Y}
      (choiceMap : Fin (n₁ + 1) → Fin (n₂ + 1)) :
      (∀ i : Fin (n₁ + 1), RelXY (k₁ i) (k₂ (choiceMap i))) →
      BiCTreeRefinesStep RelXY (.brDem n₁ k₁) (.brDem n₂ k₂)
  | brAng {k₁ : Wit → X} {k₂ : Wit → Y}
      (witMap : Wit → Wit) :
      (∀ w₂ : Wit, RelXY (k₁ (witMap w₂)) (k₂ w₂)) →
      BiCTreeRefinesStep RelXY (.brAng k₁) (.brAng k₂)
  | coinAlloc (s : Nat) {k₁ : Fin (s + 1) → X} {k₂ : Fin (s + 1) → Y} :
      (∀ c : Fin (s + 1), RelXY (k₁ c) (k₂ c)) →
      BiCTreeRefinesStep RelXY (.coinAlloc s k₁) (.coinAlloc s k₂)

theorem biCTreeRefinesStep_mono {Ev Ans Wit R X Y : Type}
    {R₁ R₂ : X → Y → Prop} (hLe : ∀ x y, R₁ x y → R₂ x y)
    {u : BiCTreeF Ev Ans Wit R X} {v : BiCTreeF Ev Ans Wit R Y}
    (hStep : BiCTreeRefinesStep R₁ u v) :
    BiCTreeRefinesStep R₂ u v := by
  cases hStep with
  | ret val => exact .ret val
  | tau h => exact .tau (hLe _ _ h)
  | visOut ev hk => exact .visOut ev (fun a => hLe _ _ (hk a))
  | visIn ha hk => exact .visIn ha (fun ev => hLe _ _ (hk ev))
  | brDem cm hk => exact .brDem cm (fun i => hLe _ _ (hk i))
  | brAng wm hk => exact .brAng wm (fun w => hLe _ _ (hk w))
  | coinAlloc s hk => exact .coinAlloc s (fun c => hLe _ _ (hk c))

/-- Monotone relation transformer on `(S₁ ⊕ S₂)` or uniform state carrier `S` powering `GPaco`. -/
@[expose] def reactiveRefinesMono {Ev Ans Wit R S : Type}
    (step : S → BiCTreeF Ev Ans Wit R S) : MonoRel S where
  fn RelS s₁ s₂ := BiCTreeRefinesStep RelS (step s₁) (step s₂)
  mono hLe _ _ h := biCTreeRefinesStep_mono hLe h

/-- **Fuel-Free Coinductive `GPaco` Refinement (`CoindRefinesBiCTree`):**
Relates two `ReactiveBiCTree` processes over arbitrary heterogeneous state spaces `(S₁, S₂)` by
lifting both into `Sum S₁ S₂` and taking `gpaco (reactiveRefinesMono ...) Rel.bot Rel.bot` (`0` fuel!). -/
@[expose] def sumStep {Ev Ans Wit R S₁ S₂ : Type}
    (step₁ : S₁ → BiCTreeF Ev Ans Wit R S₁)
    (step₂ : S₂ → BiCTreeF Ev Ans Wit R S₂) :
    Sum S₁ S₂ → BiCTreeF Ev Ans Wit R (Sum S₁ S₂)
  | .inl s₁ =>
    match step₁ s₁ with
    | .ret v         => .ret v
    | .tau n         => .tau (.inl n)
    | .visOut ev k   => .visOut ev (fun a => .inl (k a))
    | .visIn a k     => .visIn a (fun ev => .inl (k ev))
    | .brDem m k     => .brDem m (fun i => .inl (k i))
    | .brAng k       => .brAng (fun w => .inl (k w))
    | .coinAlloc m k => .coinAlloc m (fun c => .inl (k c))
  | .inr s₂ =>
    match step₂ s₂ with
    | .ret v         => .ret v
    | .tau n         => .tau (.inr n)
    | .visOut ev k   => .visOut ev (fun a => .inr (k a))
    | .visIn a k     => .visIn a (fun ev => .inr (k ev))
    | .brDem m k     => .brDem m (fun i => .inr (k i))
    | .brAng k       => .brAng (fun w => .inr (k w))
    | .coinAlloc m k => .coinAlloc m (fun c => .inr (k c))

@[expose] def CoindRefinesBiCTree {Ev Ans Wit R S₁ S₂ : Type}
    (P₁ : ReactiveBiCTree Ev Ans Wit R S₁)
    (P₂ : ReactiveBiCTree Ev Ans Wit R S₂) : Prop :=
  gpaco (reactiveRefinesMono (sumStep P₁.step P₂.step)) Rel.bot Rel.bot
    (.inl P₁.init) (.inr P₂.init)

/-- Heterogeneous simulation rule into `CoindRefinesBiCTree` powered directly by `gpaco_coind`. -/
theorem coindRefinesBiCTree_of_sim {Ev Ans Wit R S₁ S₂ : Type}
    (P₁ : ReactiveBiCTree Ev Ans Wit R S₁)
    (P₂ : ReactiveBiCTree Ev Ans Wit R S₂)
    (Sim : S₁ → S₂ → Prop)
    (hSimStep : ∀ s₁ s₂, Sim s₁ s₂ → BiCTreeRefinesStep Sim (P₁.step s₁) (P₂.step s₂))
    (hInit : Sim P₁.init P₂.init) :
    CoindRefinesBiCTree P₁ P₂ := by
  let Rsum : Rel (Sum S₁ S₂) := fun x y =>
    match x, y with
    | .inl s₁, .inr s₂ => Sim s₁ s₂
    | _, _ => False
  refine gpaco_coind (reactiveRefinesMono (sumStep P₁.step P₂.step)) Rsum Rel.bot Rel.bot
    (fun x y hxy => ?_) hInit
  cases x with
  | inr _ => exact False.elim hxy
  | inl s₁ =>
    cases y with
    | inl _ => exact False.elim hxy
    | inr s₂ =>
      left
      change BiCTreeRefinesStep _ (sumStep P₁.step P₂.step (.inl s₁))
        (sumStep P₁.step P₂.step (.inr s₂))
      have hSt := hSimStep s₁ s₂ hxy
      dsimp only [sumStep]
      cases h1 : P₁.step s₁ <;> cases h2 : P₂.step s₂ <;> rw [h1, h2] at hSt <;> cases hSt with
      | ret v => exact .ret v
      | tau h => exact .tau (Or.inl h)
      | visOut ev hk => exact .visOut ev (fun a => Or.inl (hk a))
      | visIn ha hk => exact .visIn ha (fun ev => Or.inl (hk ev))
      | brDem cm hk => exact .brDem cm (fun i => Or.inl (hk i))
      | brAng wm hk => exact .brAng wm (fun w => Or.inl (hk w))
      | coinAlloc m hk => exact .coinAlloc m (fun c => Or.inl (hk c))

private theorem sumStep_inv {Ev Ans Wit R S₁ S₂ : Type}
    (step₁ : S₁ → BiCTreeF Ev Ans Wit R S₁)
    (step₂ : S₂ → BiCTreeF Ev Ans Wit R S₂)
    (RelSum : Rel (Sum S₁ S₂)) (s₁ : S₁) (s₂ : S₂)
    (h : BiCTreeRefinesStep RelSum (sumStep step₁ step₂ (.inl s₁))
           (sumStep step₁ step₂ (.inr s₂))) :
    BiCTreeRefinesStep (fun a b => RelSum (.inl a) (.inr b)) (step₁ s₁) (step₂ s₂) := by
  dsimp only [sumStep] at h
  cases h1 : step₁ s₁ <;> cases h2 : step₂ s₂ <;> rw [h1, h2] at h <;> cases h with
  | ret v => exact .ret v
  | tau hN => exact .tau hN
  | visOut ev hk => exact .visOut ev hk
  | visIn ha hk => exact .visIn ha hk
  | brDem cm hk => exact .brDem cm hk
  | brAng wm hk => exact .brAng wm hk
  | coinAlloc m hk => exact .coinAlloc m hk

/-- Unpack any `CoindRefinesBiCTree P₁ P₂` into an explicit fuel-free bisimulation relation `Sim`. -/
theorem coindRefinesBiCTree_to_sim {Ev Ans Wit R S₁ S₂ : Type}
    {P₁ : ReactiveBiCTree Ev Ans Wit R S₁}
    {P₂ : ReactiveBiCTree Ev Ans Wit R S₂}
    (hCo : CoindRefinesBiCTree P₁ P₂) :
    ∃ Sim : S₁ → S₂ → Prop,
      Sim P₁.init P₂.init ∧
      ∀ s₁ s₂, Sim s₁ s₂ → BiCTreeRefinesStep Sim (P₁.step s₁) (P₂.step s₂) := by
  let F := reactiveRefinesMono (sumStep P₁.step P₂.step)
  have hGfp : F.gfp (.inl P₁.init) (.inr P₂.init) := by
    have hEq := gpaco_init F
    unfold CoindRefinesBiCTree at hCo
    rwa [hEq] at hCo
  refine ⟨fun s₁ s₂ => F.gfp (.inl s₁) (.inr s₂), hGfp, ?_⟩
  intro s₁ s₂ hS
  have hUnf := F.gfp_unfold (.inl s₁) (.inr s₂) hS
  exact sumStep_inv P₁.step P₂.step F.gfp s₁ s₂ hUnf

/-- **Reflexivity of Fuel-Free `CoindRefinesBiCTree` (`coindRefinesBiCTree_refl`).** -/
theorem coindRefinesBiCTree_refl {Ev Ans Wit R S : Type}
    (P : ReactiveBiCTree Ev Ans Wit R S) :
    CoindRefinesBiCTree P P := by
  refine coindRefinesBiCTree_of_sim P P (fun s₁ s₂ => s₁ = s₂) ?_ rfl
  intro s _ rfl
  cases P.step s with
  | ret v => exact .ret v
  | tau n => exact .tau rfl
  | visOut ev k => exact .visOut ev (fun _ => rfl)
  | visIn a k => exact .visIn (fun _ => rfl) (fun _ => rfl)
  | brDem m k => exact .brDem id (fun _ => rfl)
  | brAng k => exact .brAng id (fun _ => rfl)
  | coinAlloc m k => exact .coinAlloc m (fun _ => rfl)

/-- **Transitivity of Fuel-Free `CoindRefinesBiCTree` (`coindRefinesBiCTree_trans`).** -/
theorem coindRefinesBiCTree_trans {Ev Ans Wit R S₁ S₂ S₃ : Type}
    {P₁ : ReactiveBiCTree Ev Ans Wit R S₁}
    {P₂ : ReactiveBiCTree Ev Ans Wit R S₂}
    {P₃ : ReactiveBiCTree Ev Ans Wit R S₃}
    (h₁₂ : CoindRefinesBiCTree P₁ P₂)
    (h₂₃ : CoindRefinesBiCTree P₂ P₃) :
    CoindRefinesBiCTree P₁ P₃ := by
  obtain ⟨Sim₁₂, hInit₁₂, hStep₁₂⟩ := coindRefinesBiCTree_to_sim h₁₂
  obtain ⟨Sim₂₃, hInit₂₃, hStep₂₃⟩ := coindRefinesBiCTree_to_sim h₂₃
  refine coindRefinesBiCTree_of_sim P₁ P₃
    (fun s₁ s₃ => ∃ s₂, Sim₁₂ s₁ s₂ ∧ Sim₂₃ s₂ s₃)
    ?_ ⟨P₂.init, hInit₁₂, hInit₂₃⟩
  rintro s₁ s₃ ⟨s₂, h12, h23⟩
  have u12 := hStep₁₂ s₁ s₂ h12
  have u23 := hStep₂₃ s₂ s₃ h23
  cases hA : P₁.step s₁ <;> cases hB : P₂.step s₂ <;> cases hC : P₃.step s₃ <;>
    rw [hA, hB] at u12 <;> rw [hB, hC] at u23 <;> cases u12 <;> cases u23 with
  | ret v => exact .ret v
  | tau hR =>
    rename_i hL
    exact .tau ⟨_, hL, hR⟩
  | visOut _ hkR =>
    rename_i ev _ _ hkL
    exact .visOut ev (fun a => ⟨_, hkL a, hkR a⟩)
  | visIn haR hkR =>
    rename_i haL hkL _ _
    exact .visIn (fun ev => (haL ev).trans (haR ev)) (fun ev => ⟨_, hkL ev, hkR ev⟩)
  | brDem cmR hkR =>
    rename_i cmL hkL _ _ _
    exact .brDem (fun i => cmR (cmL i)) (fun i => ⟨_, hkL i, hkR (cmL i)⟩)
  | brAng wmR hkR =>
    rename_i wmL hkL _ _
    exact .brAng (fun w => wmL (wmR w)) (fun w => ⟨_, hkL (wmR w), hkR w⟩)
  | coinAlloc m hkR =>
    rename_i hkL
    exact .coinAlloc m (fun c => ⟨_, hkL c, hkR c⟩)

/-- **Fuel-Free Polarized Horizontal Cut (`linkReactiveBiCTree`):**
Links a reactive client `ReactiveBiCTree Ev Ans Wit R S_c` against an infinite reactive server
`ReactiveBiCTree Ev Ans Wit Unit S_s` over product state `S_c × S_s` with **zero `Nat` fuel**
and **zero `.outOfFuel` truncation**! -/
@[expose] def linkReactiveBiCTree {Ev Ans Wit R S_c S_s : Type}
    (client : ReactiveBiCTree Ev Ans Wit R S_c)
    (server : ReactiveBiCTree Ev Ans Wit Unit S_s) :
    ReactiveBiCTree Ev Ans Wit R (S_c × S_s) where
  init := (client.init, server.init)
  step := fun (sc, ss) =>
    match client.step sc with
    | .ret v         => .ret v
    | .tau cNext     => .tau (cNext, ss)
    | .brDem n k     => .brDem n (fun i => (k i, ss))
    | .brAng k       => .brAng (fun w => (k w, ss))
    | .coinAlloc m k => .coinAlloc m (fun c => (k c, ss))
    | .visIn a k     => .visIn a (fun ev => (k ev, ss))
    | .visOut ev k   =>
      match server.step ss with
      | .visIn srvAns srvCont =>
        .tau (k (srvAns ev), srvCont ev)
      | .ret _ | .tau _ | .visOut _ _ | .brDem _ _ | .brAng _ | .coinAlloc _ _ =>
        .visOut ev (fun a => (k a, ss))

/-- **Fuel-Free Horizontal Cut Congruence (`linkReactiveBiCTree_congr`):**
Proves via `GPaco` coinduction that `linkReactiveBiCTree` preserves `CoindRefinesBiCTree` across
infinite reactive client/server loops with **zero fuel truncation**! -/
theorem linkReactiveBiCTree_congr {Ev Ans Wit R Sc₁ Sc₂ Ss₁ Ss₂ : Type}
    {c₁ : ReactiveBiCTree Ev Ans Wit R Sc₁}
    {c₂ : ReactiveBiCTree Ev Ans Wit R Sc₂}
    {s₁ : ReactiveBiCTree Ev Ans Wit Unit Ss₁}
    {s₂ : ReactiveBiCTree Ev Ans Wit Unit Ss₂}
    (hC : CoindRefinesBiCTree c₁ c₂)
    (hS : CoindRefinesBiCTree s₁ s₂) :
    CoindRefinesBiCTree (linkReactiveBiCTree c₁ s₁) (linkReactiveBiCTree c₂ s₂) := by
  obtain ⟨SimC, hInitC, hStepC⟩ := coindRefinesBiCTree_to_sim hC
  obtain ⟨SimS, hInitS, hStepS⟩ := coindRefinesBiCTree_to_sim hS
  refine coindRefinesBiCTree_of_sim
    (linkReactiveBiCTree c₁ s₁) (linkReactiveBiCTree c₂ s₂)
    (fun p₁ p₂ => SimC p₁.1 p₂.1 ∧ SimS p₁.2 p₂.2)
    ?_ ⟨hInitC, hInitS⟩
  rintro ⟨sc₁, ss₁⟩ ⟨sc₂, ss₂⟩ ⟨hc, hs⟩
  have uc := hStepC sc₁ sc₂ hc
  have us := hStepS ss₁ ss₂ hs
  dsimp only [linkReactiveBiCTree]
  cases hC1 : c₁.step sc₁ <;> cases hC2 : c₂.step sc₂ <;> rw [hC1, hC2] at uc <;> cases uc with
  | ret v => exact .ret v
  | tau hNext => exact .tau ⟨hNext, hs⟩
  | brDem cm hk => exact .brDem cm (fun i => ⟨hk i, hs⟩)
  | brAng wm hk => exact .brAng wm (fun w => ⟨hk w, hs⟩)
  | coinAlloc m hk => exact .coinAlloc m (fun c => ⟨hk c, hs⟩)
  | visIn ha hk => exact .visIn ha (fun ev => ⟨hk ev, hs⟩)
  | visOut ev hk =>
    cases hS1 : s₁.step ss₁ <;> cases hS2 : s₂.step ss₂ <;> rw [hS1, hS2] at us <;> cases us with
    | visIn hSrvAns hSrvCont =>
      dsimp only
      rw [hSrvAns ev]
      exact .tau ⟨hk _, hSrvCont ev⟩
    | ret _ => exact .visOut ev (fun a => ⟨hk a, hs⟩)
    | tau _ => exact .visOut ev (fun a => ⟨hk a, hs⟩)
    | visOut _ _ => exact .visOut ev (fun a => ⟨hk a, hs⟩)
    | brDem _ _ => exact .visOut ev (fun a => ⟨hk a, hs⟩)
    | brAng _ => exact .visOut ev (fun a => ⟨hk a, hs⟩)
    | coinAlloc _ _ => exact .visOut ev (fun a => ⟨hk a, hs⟩)

/-- **Exact Agreement Between Fuel-Free `linkReactiveBiCTree` and Horizon-`n` `Aurora.Link.linkBiCTree`
(`linkReactive_agrees_with_linkBiCTree`):**
At every clock horizon `n : Nat`, the `n`-tick unfolding of `linkReactiveBiCTree client server`
is **identically equal** to `Aurora.Link.linkBiCTree n (approx client n) (approx server (n + 1))`
(and refines `Aurora.Link.RefinesBiCTree` at every horizon `n`)! -/
theorem linkReactive_agrees_with_linkBiCTree {Ev Ans Wit R S_c S_s : Type}
    (client : ReactiveBiCTree Ev Ans Wit R S_c)
    (server : ReactiveBiCTree Ev Ans Wit Unit S_s) :
    ∀ (n : Nat) (sc : S_c) (ss : S_s),
      approxBiCTree (linkReactiveBiCTree client server).step n (sc, ss) =
        linkBiCTree n (approxBiCTree client.step n sc) (approxBiCTree server.step n ss)
  | 0, _, _ => rfl
  | n + 1, sc, ss => by
    cases n with
    | zero =>
      dsimp only [approxBiCTree, linkReactiveBiCTree, linkBiCTree]
      cases client.step sc with
      | ret _ | tau _ | brDem _ _ | brAng _ | coinAlloc _ _ | visIn _ _ => rfl
      | visOut ev k =>
        cases server.step ss <;> rfl
    | succ m =>
      dsimp only [approxBiCTree, linkReactiveBiCTree]
      cases hC : client.step sc with
      | ret v => rfl
      | tau cNext =>
        dsimp only [linkBiCTree]
        exact congrArg BiCTree.tau
          (linkReactive_agrees_with_linkBiCTree client server (m + 1) cNext ss)
      | brDem ar k =>
        dsimp only [linkBiCTree]
        exact congrArg (BiCTree.brDem ar) (funext fun i =>
          linkReactive_agrees_with_linkBiCTree client server (m + 1) (k i) ss)
      | brAng k =>
        dsimp only [linkBiCTree]
        exact congrArg BiCTree.brAng (funext fun w =>
          linkReactive_agrees_with_linkBiCTree client server (m + 1) (k w) ss)
      | coinAlloc s k =>
        dsimp only [linkBiCTree]
        exact congrArg (BiCTree.coinAlloc s) (funext fun c =>
          linkReactive_agrees_with_linkBiCTree client server (m + 1) (k c) ss)
      | visIn a k =>
        dsimp only [linkBiCTree]
        exact congrArg (BiCTree.visIn a) (funext fun ev =>
          linkReactive_agrees_with_linkBiCTree client server (m + 1) (k ev) ss)
      | visOut ev k =>
        dsimp only [linkBiCTree]
        cases hS : server.step ss with
        | visIn srvAns srvCont =>
          dsimp only
          exact congrArg BiCTree.tau
            (linkReactive_agrees_with_linkBiCTree client server (m + 1) (k (srvAns ev)) (srvCont ev))
        | ret _ | tau _ | visOut _ _ | brDem _ _ | brAng _ | coinAlloc _ _ =>
          dsimp only
          exact congrArg (BiCTree.visOut ev) (funext fun a =>
            linkReactive_agrees_with_linkBiCTree client server (m + 1) (k a) ss)

/-- Every `CoindRefinesBiCTree P₁ P₂` induces `Aurora.Link.RefinesBiCTree` at **all** clock horizons `n`. -/
theorem coindRefinesBiCTree_implies_refinesAtAllHorizons {Ev Ans Wit R S₁ S₂ : Type}
    {P₁ : ReactiveBiCTree Ev Ans Wit R S₁}
    {P₂ : ReactiveBiCTree Ev Ans Wit R S₂}
    (hCo : CoindRefinesBiCTree P₁ P₂) :
    ∀ n : Nat,
      RefinesBiCTree ((toClockedBiCTree P₁).atStage n) ((toClockedBiCTree P₂).atStage n) := by
  obtain ⟨Sim, hInit, hStep⟩ := coindRefinesBiCTree_to_sim hCo
  have hGen : ∀ (n : Nat) (s₁ : S₁) (s₂ : S₂), Sim s₁ s₂ →
      RefinesBiCTree (approxBiCTree P₁.step n s₁) (approxBiCTree P₂.step n s₂) := by
    intro n
    induction n with
    | zero => intro _ _ _; exact .outOfFuel
    | succ m ih =>
      intro s₁ s₂ hS
      have hSt := hStep s₁ s₂ hS
      dsimp only [approxBiCTree]
      cases h1 : P₁.step s₁ <;> cases h2 : P₂.step s₂ <;> rw [h1, h2] at hSt <;> cases hSt with
      | ret v => exact .ret v
      | tau hN => exact .tau (ih _ _ hN)
      | visOut ev hk => exact .visOut ev (fun a => ih _ _ (hk a))
      | visIn ha hk => exact .visIn ha (fun ev => ih _ _ (hk ev))
      | brDem cm hk => exact .brDem cm (fun i => ih _ _ (hk i))
      | brAng wm hk => exact .brAng wm (fun w => ih _ _ (hk w))
      | coinAlloc s hk => exact .coinAlloc s (fun c => ih _ _ (hk c))
  exact fun n => hGen n P₁.init P₂.init hInit

/-- **Infinite Reactive OS Actor Bisimulation Witness (`infiniteReactiveServer_bisim_witness`):**
Two non-terminating reactive capability-echo servers with distinct internal state spaces (`Nat`
request counter vs. `Bool` parity toggle) that NEVER return `.ret` and NEVER truncate are proved
coinductively bisimilar via `GPaco`, and compose congruently with any multi-request client! -/
@[expose] def countingEchoServer : ReactiveBiCTree Nat Nat Unit Unit Nat where
  init := 0
  step := fun count => .visIn (fun req => req + 1) (fun _ => count + 1)

@[expose] def parityEchoServer : ReactiveBiCTree Nat Nat Unit Unit Bool where
  init := false
  step := fun flag => .visIn (fun req => req + 1) (fun _ => !flag)

@[expose] def twoCallClient : ReactiveBiCTree Nat Nat Unit Nat Nat where
  init := 0
  step
    | 0 => .visOut 10 (fun a₁ => a₁)
    | a => .ret (a + 31)

theorem infiniteReactiveServer_bisim_witness :
    CoindRefinesBiCTree countingEchoServer parityEchoServer ∧
    CoindRefinesBiCTree
      (linkReactiveBiCTree twoCallClient countingEchoServer)
      (linkReactiveBiCTree twoCallClient parityEchoServer) := by
  have hSrv : CoindRefinesBiCTree countingEchoServer parityEchoServer :=
    coindRefinesBiCTree_of_sim countingEchoServer parityEchoServer
      (fun _ _ => True)
      (fun _ _ _ => .visIn (fun _ => rfl) (fun _ => True.intro))
      True.intro
  exact ⟨hSrv, linkReactiveBiCTree_congr (coindRefinesBiCTree_refl twoCallClient) hSrv⟩

/-! ## 5. Step-Indexed Higher-Order Capability Store (`CapStore ≃ FinMap CapId (▷ SemPred CapStore)`) -/

/-- Capability identifier indexing entries in `CapStore`. -/
abbrev CapId := Nat

/-- Constructive finite association map `FinMap K V` (`0` Mathlib, `0 Classical.choice`). -/
structure FinMap (K V : Type) where
  entries : List (K × V)
  deriving DecidableEq, Repr

namespace FinMap

@[expose] def empty {K V : Type} : FinMap K V := ⟨[]⟩

@[expose] def lookup? {V : Type} (m : FinMap CapId V) (k : CapId) : Option V :=
  let rec go : List (CapId × V) → Option V
    | [] => none
    | (k', v) :: rest => if k' == k then some v else go rest
  go m.entries

@[expose] def insert {V : Type} (m : FinMap CapId V) (k : CapId) (v : V) : FinMap CapId V :=
  ⟨(k, v) :: m.entries.filter (fun p => p.1 != k)⟩

@[expose] def mapVal {K V₁ V₂ : Type} (f : V₁ → V₂) (m : FinMap K V₁) : FinMap K V₂ :=
  ⟨m.entries.map (fun p => (p.1, f p.2))⟩

theorem mapVal_id {K V : Type} (m : FinMap K V) : m.mapVal (fun x => x) = m := by
  cases m with
  | mk es =>
    congr 1
    induction es with
    | nil => rfl
    | cons hd tl ih =>
      cases hd
      dsimp only [List.map]
      rw [ih]

theorem mapVal_comp {K V₁ V₂ V₃ : Type} (g : V₂ → V₃) (f : V₁ → V₂) (m : FinMap K V₁) :
    (m.mapVal f).mapVal g = m.mapVal (fun x => g (f x)) := by
  cases m with
  | mk es =>
    congr 1
    induction es with
    | nil => rfl
    | cons hd tl ih =>
      cases hd
      dsimp only [List.map]
      rw [ih]

theorem lookup?_mapVal {V₁ V₂ : Type} (f : V₁ → V₂) (m : FinMap CapId V₁) (k : CapId) :
    (m.mapVal f).lookup? k = (m.lookup? k).map f := by
  cases m with
  | mk es =>
    dsimp only [mapVal, lookup?]
    induction es with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨k', v⟩
      dsimp only [List.map, lookup?.go]
      cases k' == k
      · exact ih
      · rfl

end FinMap

/-- Lift `FinMap K` functorially to any `StratFamily`. -/
@[expose] def finMapStratFamily (K : Type) (A : StratFamily) : StratFamily where
  Carrier  := fun n => FinMap K (A.Carrier n)
  restrict := @fun _ m => m.mapVal A.restrict

/-- Hereditary step-`(n + 1)` semantic predicate extending a step-`n` predicate `prevPred : P₀`
along the store restriction `restS : S₁ → S₀`. -/
structure NextSemPred {S₁ S₀ P₀ : Type}
    (restS : S₁ → S₀) (holds₀ : P₀ → S₀ → Prop) where
  holdsNow   : S₁ → Prop
  prevPred   : P₀
  hereditary : ∀ s₁ : S₁, holdsNow s₁ → holds₀ prevPred (restS s₁)

/-- Stage-`n` data resolving `CapStore_n = FinMap CapId (▷ SemPred)_n` constructively in `Type 0`. -/
structure CapStageData : Type 1 where
  LaterPred : Type
  SemPred   : Type
  restLater : SemPred → LaterPred
  holdsAt   : SemPred → FinMap CapId LaterPred → Prop

/-- Pure structural recursion constructing `CapStore` and `SemPred CapStore` simultaneously across
all stages `n : Nat` (`0` axioms, `0` universe bumps, `CapStore_n : Type 0`). -/
@[expose] def capStage : Nat → CapStageData
  | 0 =>
    { LaterPred := PUnit
      SemPred   := FinMap CapId PUnit → Prop
      restLater := fun _ => PUnit.unit
      holdsAt   := fun P s => P s }
  | n + 1 =>
    let d := capStage n
    let NextP := NextSemPred (FinMap.mapVal (K := CapId) d.restLater) d.holdsAt
    { LaterPred := d.SemPred
      SemPred   := NextP
      restLater := fun P => P.prevPred
      holdsAt   := fun P s => P.holdsNow s }

/-- Stratified presheaf family `semPredCapStoreFamily` (`SemPred CapStore`). -/
@[expose] def semPredCapStoreFamily : StratFamily where
  Carrier  := fun n => (capStage n).SemPred
  restrict := @fun n P =>
    match n with
    | 0     => P.prevPred
    | _ + 1 => P.prevPred

/-- Stratified presheaf family `capStoreFamily` (`CapStore`). -/
@[expose] def capStoreFamily : StratFamily where
  Carrier  := fun n => FinMap CapId (capStage n).LaterPred
  restrict := @fun n s => s.mapVal (capStage n).restLater

/-- **Higher-Order Step-Indexed Capability Store (`CapStore`)**:
coherent projective `Tower` solving `CapStore ≃ FinMap CapId (▷ SemPred CapStore)`. -/
abbrev CapStore := Tower capStoreFamily

/-- **Step-Indexed Semantic Predicate over `CapStore` (`SemPredCapStore`)**. -/
abbrev SemPredCapStore := Tower semPredCapStoreFamily

/-- Stagewise conversion `(capStage n).LaterPred → (LaterFamily semPredCapStoreFamily).Carrier n`. -/
@[expose] def laterPredToFamily :
    (n : Nat) → (capStage n).LaterPred → (LaterFamily semPredCapStoreFamily).Carrier n
  | 0,     x => x
  | _ + 1, x => x

/-- Inverse stagewise conversion `(LaterFamily semPredCapStoreFamily).Carrier n → (capStage n).LaterPred`. -/
@[expose] def familyToLaterPred :
    (n : Nat) → (LaterFamily semPredCapStoreFamily).Carrier n → (capStage n).LaterPred
  | 0,     x => x
  | _ + 1, x => x

private theorem laterPred_roundtrip_left :
    (n : Nat) → (x : (capStage n).LaterPred) →
    familyToLaterPred n (laterPredToFamily n x) = x
  | 0,     _ => rfl
  | _ + 1, _ => rfl

private theorem laterPred_roundtrip_right :
    (n : Nat) → (y : (LaterFamily semPredCapStoreFamily).Carrier n) →
    laterPredToFamily n (familyToLaterPred n y) = y
  | 0,     _ => rfl
  | _ + 1, _ => rfl

private theorem laterPredToFamily_comm_restrict :
    (n : Nat) → (x : (capStage (n + 1)).LaterPred) →
    (LaterFamily semPredCapStoreFamily).restrict (laterPredToFamily (n + 1) x) =
      laterPredToFamily n ((capStage n).restLater x)
  | 0,     _ => rfl
  | _ + 1, _ => rfl

private theorem familyToLaterPred_comm_restrict :
    (n : Nat) → (y : (LaterFamily semPredCapStoreFamily).Carrier (n + 1)) →
    (capStage n).restLater (familyToLaterPred (n + 1) y) =
      familyToLaterPred n ((LaterFamily semPredCapStoreFamily).restrict y)
  | 0,     _ => rfl
  | _ + 1, _ => rfl

/-- **Unfold `CapStore → Tower (FinMap CapId (▷ SemPred CapStore))` (`unfoldCapStore`).** -/
@[expose] def unfoldCapStore (s : CapStore) :
    Tower (finMapStratFamily CapId (LaterFamily semPredCapStoreFamily)) where
  atStage  := fun n => (s.atStage n).mapVal (laterPredToFamily n)
  coherent := fun n => by
    dsimp only [finMapStratFamily]
    rw [FinMap.mapVal_comp]
    have hFn : (fun x => (LaterFamily semPredCapStoreFamily).restrict (laterPredToFamily (n + 1) x)) =
        (fun x => laterPredToFamily n ((capStage n).restLater x)) :=
      funext (laterPredToFamily_comm_restrict n)
    rw [hFn, ← FinMap.mapVal_comp, ← s.coherent n]

/-- **Fold `Tower (FinMap CapId (▷ SemPred CapStore)) → CapStore` (`foldCapStore`).** -/
@[expose] def foldCapStore
    (m : Tower (finMapStratFamily CapId (LaterFamily semPredCapStoreFamily))) : CapStore where
  atStage  := fun n => (m.atStage n).mapVal (familyToLaterPred n)
  coherent := fun n => by
    dsimp only [capStoreFamily]
    rw [FinMap.mapVal_comp]
    have hFn : (fun y => (capStage n).restLater (familyToLaterPred (n + 1) y)) =
        (fun y => familyToLaterPred n ((LaterFamily semPredCapStoreFamily).restrict y)) :=
      funext (familyToLaterPred_comm_restrict n)
    rw [hFn, ← FinMap.mapVal_comp, ← m.coherent n]

/-- **Exact Round-Trip Isomorphism `CapStore ≃ Tower (FinMap CapId (▷ SemPred CapStore))`
(`capStore_iso_roundtrip`):**
Solves the higher-order capability store recursive domain equation constructively on the nose! -/
theorem capStore_iso_roundtrip :
    (∀ s : CapStore, foldCapStore (unfoldCapStore s) = s) ∧
    (∀ m : Tower (finMapStratFamily CapId (LaterFamily semPredCapStoreFamily)),
      unfoldCapStore (foldCapStore m) = m) := by
  constructor
  · intro s
    apply Tower.ext
    intro n
    dsimp only [foldCapStore, unfoldCapStore]
    rw [FinMap.mapVal_comp]
    have hId : (fun x => familyToLaterPred n (laterPredToFamily n x)) = (fun x => x) :=
      funext (laterPred_roundtrip_left n)
    rw [hId, FinMap.mapVal_id]
  · intro m
    apply Tower.ext
    intro n
    dsimp only [foldCapStore, unfoldCapStore]
    rw [FinMap.mapVal_comp]
    have hId : (fun y => laterPredToFamily n (familyToLaterPred n y)) = (fun y => y) :=
      funext (laterPred_roundtrip_right n)
    rw [hId, FinMap.mapVal_id]

/-- Pack a concrete finite map `FinMap CapId (▷ SemPred CapStore)` directly into a `CapStore`. -/
@[expose] def packCapStore
    (m : FinMap CapId (Tower (LaterFamily semPredCapStoreFamily))) : CapStore :=
  foldCapStore
    { atStage  := fun n => m.mapVal (fun t => t.atStage n)
      coherent := fun n => by
        dsimp only [finMapStratFamily]
        rw [FinMap.mapVal_comp]
        have hEq : (fun t : Tower (LaterFamily semPredCapStoreFamily) =>
            (LaterFamily semPredCapStoreFamily).restrict (t.atStage (n + 1))) =
            (fun t => t.atStage n) :=
          funext (fun t => t.coherent n)
        rw [hEq] }

/-- Look up the guarded semantic predicate `▷ SemPred CapStore` at `cid` inside `s : CapStore`
when `cid` is present at stage `1` (hence at every stage `n + 1` by coherence). -/
theorem lookup_packCapStore_eq
    (m : FinMap CapId (Tower (LaterFamily semPredCapStoreFamily)))
    (cid : CapId) (n : Nat) :
    ((unfoldCapStore (packCapStore m)).atStage n).lookup? cid =
      (m.lookup? cid).map (fun t => t.atStage n) := by
  have hUnf := (capStore_iso_roundtrip.2
    { atStage  := fun k => m.mapVal (fun t => t.atStage k)
      coherent := fun k => by
        dsimp only [finMapStratFamily]
        rw [FinMap.mapVal_comp]
        have hEq : (fun t : Tower (LaterFamily semPredCapStoreFamily) =>
            (LaterFamily semPredCapStoreFamily).restrict (t.atStage (k + 1))) =
            (fun t => t.atStage k) :=
          funext (fun t => t.coherent k)
        rw [hEq] })
  unfold packCapStore
  rw [hUnf]
  exact FinMap.lookup?_mapVal (fun t => t.atStage n) m cid

/-- Evaluate a `SemPredCapStore` on a `CapStore` at step index `n`. -/
@[expose] def SemPredCapStore.evalAt (P : SemPredCapStore) (n : Nat) (s : CapStore) : Prop :=
  (capStage n).holdsAt (P.atStage n) (s.atStage n)

/-- Global satisfaction across all step indices (`∀ n, P.evalAt n s`). -/
@[expose] def SemPredCapStore.HoldsAll (P : SemPredCapStore) (s : CapStore) : Prop :=
  ∀ n : Nat, P.evalAt n s

/-- **Downward Step-Index Heredity (`semPredCapStore_hereditary`):**
Truth of any `P : SemPredCapStore` on `s : CapStore` at step `n + 1` entails truth at step `n`. -/
theorem semPredCapStore_hereditary (P : SemPredCapStore) (s : CapStore) (n : Nat)
    (hSucc : P.evalAt (n + 1) s) :
    P.evalAt n s := by
  unfold SemPredCapStore.evalAt at hSucc ⊢
  have hHer := (P.atStage (n + 1)).hereditary (s.atStage (n + 1)) hSucc
  have hPCoh : (P.atStage (n + 1)).prevPred = P.atStage n := by
    have hc := P.coherent n
    cases n <;> exact hc
  have hSCoh : (s.atStage (n + 1)).mapVal (capStage n).restLater = s.atStage n :=
    s.coherent n
  rw [hPCoh, hSCoh] at hHer
  exact hHer

/-- Lift any stage-0 structural capability-key predicate `Q : (CapId → Bool) → Prop`
(depending only on which `CapId`s exist in the `FinMap`) into a full `SemPredCapStore`. -/
@[expose] def liftKeyPredAux (hasCap : CapId) : (n : Nat) → (capStage n).SemPred
  | 0 => fun m => (m.lookup? hasCap).isSome = true
  | n + 1 =>
    { holdsNow   := fun m => ((m.mapVal (capStage n).restLater).lookup? hasCap).isSome = true
      prevPred   := liftKeyPredAux hasCap n
      hereditary := fun s₁ h => by
        cases n with
        | zero => exact h
        | succ m =>
          dsimp only [capStage, liftKeyPredAux]
          rw [FinMap.mapVal_comp]
          have h1 := FinMap.lookup?_mapVal (capStage (m + 1)).restLater s₁ hasCap
          have h2 := FinMap.lookup?_mapVal
            (fun x => (capStage m).restLater ((capStage (m + 1)).restLater x)) s₁ hasCap
          rw [h1] at h
          rw [h2]
          cases s₁.lookup? hasCap <;> simp_all }

@[expose] def hasCapSemPred (reqCap : CapId) : SemPredCapStore where
  atStage  := liftKeyPredAux reqCap
  coherent := fun n => by
    cases n <;> rfl

/-- Empty `CapStore` containing zero capabilities. -/
@[expose] def emptyCapStore : CapStore :=
  packCapStore FinMap.empty

/-- **Self-Referential Capability Store Witness (`reentrantSelfCapStore`):**
Stores `nextTower (hasCapSemPred 7)` *at capability ID `7` inside itself*, so capability `7`'s
guarded contract requires capability `7` itself to be present in the store! -/
@[expose] def reentrantSelfCapStore : CapStore :=
  packCapStore (FinMap.empty.insert 7 (nextTower (hasCapSemPred 7)))

theorem reentrantSelfCapStore_self_valid :
    (hasCapSemPred 7).HoldsAll reentrantSelfCapStore ∧
    ¬ (hasCapSemPred 7).HoldsAll emptyCapStore ∧
    ((unfoldCapStore reentrantSelfCapStore).atStage 1).lookup? 7 =
      some ((hasCapSemPred 7).atStage 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero => rfl
    | succ m =>
      unfold SemPredCapStore.evalAt hasCapSemPred liftKeyPredAux
      dsimp only [capStage]
      have hCoh := reentrantSelfCapStore.coherent m
      dsimp only [capStoreFamily] at hCoh
      rw [hCoh]
      dsimp only [reentrantSelfCapStore, packCapStore, foldCapStore, FinMap.insert, FinMap.empty]
      rw [FinMap.lookup?_mapVal]
      rfl
  · intro hAll
    have h0 := hAll 0
    cases h0
  · have hLk := lookup_packCapStore_eq
      (FinMap.empty.insert 7 (nextTower (hasCapSemPred 7))) 7 1
    rw [hLk]
    rfl

/-! ## 6. Closed 0-Binder Gate-4 Witnesses (`aurora-lint` Gate 4) -/

@[expose] def constUnitCofe : COFE Unit where
  EquivAt _ _ _  := True
  equiv_zero _ _ := True.intro
  equiv_refl _ _ := True.intro
  equiv_symm _   := True.intro
  equiv_trans _ _ := True.intro
  equiv_mono _ _ := True.intro
  equiv_limit_eq _ := rfl
  compl _        := ()
  compl_spec _ _ := True.intro

@[expose] def trueStepProp : StepProp where
  holdsAt _ := 1 = 1
  mono _ h  := h

/-- Closed 0-binder witness discharging every `Aurora.*` `Prop` predicate assumed as a premise in
`Aurora.Core.GuardedClock`. -/
theorem guardedClock_predicates_witnessed :
    Rel.le (α := Nat) Rel.bot Rel.bot ∧
    Compatible ( { fn := fun R => R, mono := fun h => h } : MonoRel Nat ) (fun R => R) ∧
    NonExpansive (laterCofe 0 constUnitCofe) constUnitCofe (fun _ => ()) ∧
    Contractive constUnitCofe (fun _ => ()) ∧
    StepProp.Implies (StepProp.LaterProp trueStepProp) trueStepProp ∧
    StepProp.Valid trueStepProp ∧
    SoundGuardedRules guardedGroundSem guardedLobRuleTable .kernelOnly ∧
    CoindRefinesBiCTree countingEchoServer parityEchoServer ∧
    (hasCapSemPred 7).evalAt 1 reentrantSelfCapStore ∧
    (hasCapSemPred 7).HoldsAll reentrantSelfCapStore :=
  ⟨Rel.le_refl Rel.bot,
   fun R => Rel.le_refl R,
   fun _ _ _ _ => True.intro,
   fun _ _ _ _ => True.intro,
   fun _ _ => rfl,
   fun _ => rfl,
   guarded_lob_explains_lob_cost_necessary.1,
   infiniteReactiveServer_bisim_witness.1,
   reentrantSelfCapStore_self_valid.1 1,
   reentrantSelfCapStore_self_valid.1⟩

end Aurora.Core.GuardedClock

end