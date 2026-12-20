module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.GuardedClock.Stratified

public section

namespace Aurora.Core.GuardedClock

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
  equiv_limit_eq hAll := Tower.ext (fun k => hAll (k + 1) k (Nat.lt_succ_self k))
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
@[expose] def next {κ : ClockId} {X : Type} (x : X) : Later κ X :=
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
  equiv_mono {m n _ _} hLe h := by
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

theorem iterFn_cauchy {X : Type} (C : COFE X) (f : X → X)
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

end Aurora.Core.GuardedClock

end
