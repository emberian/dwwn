module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.GuardedClock.Stratified

public section

namespace Aurora.Core.GuardedClock

/-! ## 2. Ultrametric `COFE`, `ClockLater κ F` ($\triangleright^\kappa$), `Contractive`, & Banach/Nakano `gfix` -/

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

/-- Each clock has its own remaining number of ticks. -/
abbrev ClockEnv := ClockId → Nat

namespace ClockEnv

abbrev Le (e d : ClockEnv) := ∀ i, e i ≤ d i

@[expose] def predAt (e : ClockEnv) (κ : ClockId) : ClockEnv :=
  fun i => if i = κ then e i - 1 else e i

@[expose] def succAt (e : ClockEnv) (κ : ClockId) : ClockEnv :=
  fun i => if i = κ then e i + 1 else e i

theorem pred_mono {e d : ClockEnv} (κ : ClockId) (h : e.Le d) :
    (e.predAt κ).Le (d.predAt κ) := by
  intro i
  by_cases hi : i = κ
  · exact (by simpa only [predAt, hi, ↓reduceIte] using Nat.sub_le_sub_right (h κ) 1)
  · simpa only [predAt, hi, ↓reduceIte] using h i

theorem succ_mono {e d : ClockEnv} (κ : ClockId) (h : e.Le d) :
    (e.succAt κ).Le (d.succAt κ) := by
  intro i
  by_cases hi : i = κ
  · simpa only [succAt, hi, ↓reduceIte] using Nat.succ_le_succ (h κ)
  · simpa only [succAt, hi, ↓reduceIte] using h i

theorem pred_le (e : ClockEnv) (κ : ClockId) : (e.predAt κ).Le e := by
  intro i
  unfold predAt
  split
  · exact Nat.sub_le _ _
  · exact Nat.le_refl _

theorem pred_succ (e : ClockEnv) (κ : ClockId) : (e.succAt κ).predAt κ = e := by
  funext i
  by_cases h : i = κ <;> simp [predAt, succAt, h]

theorem le_pred_succ (e : ClockEnv) (κ : ClockId) : e.Le ((e.succAt κ).predAt κ) := by
  rw [pred_succ]
  exact fun _ => Nat.le_refl _

end ClockEnv

structure ClockedFamily where
  At : ClockEnv → Type
  restr : {e d : ClockEnv} → e.Le d → At d → At e
  restr_id : ∀ {e} (x : At e), restr (fun _ => Nat.le_refl _) x = x
  restr_comp : ∀ {e d c : ClockEnv} (h : e.Le d) (k : d.Le c) (x : At c),
    restr h (restr k x) = restr (fun i => Nat.le_trans (h i) (k i)) x

structure ClockSection (F : ClockedFamily) where
  atEnv : (e : ClockEnv) → F.At e
  coherent : ∀ {e d : ClockEnv} (h : e.Le d), F.restr h (atEnv d) = atEnv e

theorem ClockSection.ext {F : ClockedFamily} {x y : ClockSection F}
    (h : ∀ e, x.atEnv e = y.atEnv e) : x = y := by
  cases x
  cases y
  cases funext h
  rfl

/-- At a zero tick the delayed fibre contains no observation. -/
@[expose] def ClockFiber (X : Type) : Nat → Type
  | 0 => PUnit
  | _ + 1 => X

namespace ClockFiber

variable {X Y : Type}

@[expose] def get : {n : Nat} → 0 < n → ClockFiber X n → X
  | 0, h, _ => False.elim (Nat.not_lt_zero _ h)
  | _ + 1, _, x => x

@[expose] def put : (n : Nat) → X → ClockFiber X n
  | 0, _ => PUnit.unit
  | _ + 1, x => x

@[expose] def lower (f : X → Y) : {n m : Nat} → n ≤ m → ClockFiber X m → ClockFiber Y n
  | 0, _, _, _ => PUnit.unit
  | n + 1, _, h, x => f (get (Nat.lt_of_lt_of_le (Nat.zero_lt_succ n) h) x)

theorem lower_id (f : X → X) (hf : ∀ x, f x = x) {n : Nat} (x : ClockFiber X n) :
    lower f (Nat.le_refl n) x = x := by
  cases n with
  | zero => cases x; rfl
  | succ n => exact hf x

theorem lower_comp {Z : Type} (f : Y → Z) (g : X → Y) (fg : X → Z)
    (eq : ∀ x, f (g x) = fg x) {l n m : Nat} (h : l ≤ n) (k : n ≤ m) (x : ClockFiber X m) :
    lower f h (lower g k x) = lower fg (Nat.le_trans h k) x := by
  cases l with
  | zero => rfl
  | succ l =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n => exact eq (get (Nat.lt_of_lt_of_le (Nat.zero_lt_succ n) k) x)

theorem lower_put (f : X → Y) {n m : Nat} (h : n ≤ m) (x : X) :
    lower f h (put m x) = put n (f x) := by
  cases n with
  | zero => rfl
  | succ n =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ m => rfl

end ClockFiber

@[expose] def ClockLater (κ : ClockId) (F : ClockedFamily) : ClockedFamily where
  At e := ClockFiber (F.At (e.predAt κ)) (e κ)
  restr h := ClockFiber.lower (F.restr (ClockEnv.pred_mono κ h)) (h κ)
  restr_id x := ClockFiber.lower_id _ F.restr_id x
  restr_comp h k x := ClockFiber.lower_comp _ _ _ (F.restr_comp _ _) (h κ) (k κ) x

theorem no_fixed_projection (κ : ClockId) (F : ClockedFamily) (e : ClockEnv)
    (zero : e κ = 0) (empty : F.At e = Empty) :
    ¬ Nonempty ((ClockLater κ F).At e → F.At e) := by
  rintro ⟨f⟩
  have unit : (ClockLater κ F).At e := by
    change ClockFiber _ (e κ)
    rw [zero]
    exact PUnit.unit
  have x := f unit
  rw [empty] at x
  exact nomatch x

@[expose] def nextClock (κ : ClockId) {F : ClockedFamily} (v : ClockSection F) :
    ClockSection (ClockLater κ F) where
  atEnv e := ClockFiber.put (e κ) (v.atEnv (e.predAt κ))
  coherent h := (ClockFiber.lower_put _ (h κ) _).trans
    (congrArg (ClockFiber.put _) (v.coherent (ClockEnv.pred_mono κ h)))

/-- A section supplies the extra tick at the selected coordinate. Restrict
along the equality of environments to return to the requested fibre. -/
@[expose] def forceClock {F : ClockId → ClockedFamily}
    (u : (κ : ClockId) → ClockSection (ClockLater κ (F κ))) (κ : ClockId) :
    ClockSection (F κ) where
  atEnv e := (F κ).restr (e.le_pred_succ κ)
    (ClockFiber.get (show 0 < e.succAt κ κ by simp [ClockEnv.succAt])
      ((u κ).atEnv (e.succAt κ)))
  coherent {e d} h := by
    have pos (a : ClockEnv) : 0 < a.succAt κ κ := by simp [ClockEnv.succAt]
    have get_lower {X Y : Type} (f : X → Y) {n m : Nat} (le : n ≤ m)
        (hn : 0 < n) (hm : 0 < m) (x : ClockFiber X m) :
        ClockFiber.get hn (ClockFiber.lower f le x) = f (ClockFiber.get hm x) := by
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero _ hn)
      | succ n => rfl
    have coh := congrArg (ClockFiber.get (X := (F κ).At ((e.succAt κ).predAt κ)) (pos e))
      ((u κ).coherent (ClockEnv.succ_mono κ h))
    dsimp only [ClockLater] at coh
    rw [get_lower _ _ _ (pos d)] at coh
    rw [← coh, (F κ).restr_comp, (F κ).restr_comp]

theorem forceClock_next {F : ClockId → ClockedFamily}
    (v : (κ : ClockId) → ClockSection (F κ)) (κ : ClockId) :
    forceClock (F := F) (fun i => nextClock i (v i)) κ = v κ := by
  apply ClockSection.ext
  intro e
  have inv {X : Type} {n : Nat} (h : 0 < n) (x : X) :
      ClockFiber.get h (ClockFiber.put n x) = x := by
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ n => rfl
  dsimp only [forceClock, nextClock]
  rw [inv, (v κ).coherent]

/-- Even when `F.At e` is inhabited with two distinct sections, a zero tick on `κ`
collapses `nextClock κ` to `PUnit.unit`, so no single-environment map can invert it. -/
theorem no_fixed_section_retract (κ : ClockId) (F : ClockedFamily) (e : ClockEnv)
    (zero : e κ = 0) (u v : ClockSection F) (ne : u.atEnv e ≠ v.atEnv e) :
    ¬ ∃ f : (ClockLater κ F).At e → F.At e,
        f ((nextClock κ u).atEnv e) = u.atEnv e ∧
        f ((nextClock κ v).atEnv e) = v.atEnv e := by
  rintro ⟨f, hu, hv⟩
  have hSame : (nextClock κ u).atEnv e = (nextClock κ v).atEnv e := by
    change ClockFiber.put (e κ) _ = ClockFiber.put (e κ) _
    generalize e κ = n at zero
    subst zero
    rfl
  rw [hSame] at hu
  exact ne (hu.symm.trans hv)

/-- A carrier for a shifted metric. Its value is available at all times. -/
structure Shifted (X : Type) where
  val : X
  deriving DecidableEq, Repr

@[expose] def Shifted.next {X : Type} (x : X) : Shifted X := ⟨x⟩

/-- Shifted ultrametric `COFE` on `Shifted X`: `(shiftedCofe C).EquivAt (n + 1) a b ↔ C.EquivAt n a b`. -/
@[expose] def shiftedCofe {X : Type} (C : COFE X) : COFE (Shifted X) where
  EquivAt
    | 0,     _, _ => True
    | n + 1, a, b => C.EquivAt n a.val b.val
  equiv_zero _ _ := True.intro
  equiv_refl
    | 0,     _ => True.intro
    | n + 1, x => C.equiv_refl n x.val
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
      { seq    := fun n => (c.seq (n + 1)).val
        cauchy := fun {n m} hLe => c.cauchy (Nat.succ_le_succ hLe) }
    { val := C.compl shifted }
  compl_spec c
    | 0     => True.intro
    | n + 1 => C.compl_spec _ n

/-- Non-expansive map between `COFE`s (`x ≡_n y → f x ≡_n f y`). -/
@[expose] def NonExpansive {X Y : Type} (C₁ : COFE X) (C₂ : COFE Y) (f : X → Y) : Prop :=
  ∀ (n : Nat) (x y : X), C₁.EquivAt n x y → C₂.EquivAt n (f x) (f y)

/-- Contractive endomap on a `COFE` (`x ≡_n y → f x ≡_{n+1} f y`). -/
@[expose] def Contractive {X : Type} (C : COFE X) (f : X → X) : Prop :=
  ∀ (n : Nat) (x y : X), C.EquivAt n x y → C.EquivAt (n + 1) (f x) (f y)

/-- Any non-expansive map `Shifted X → X` induces a `Contractive` endomap `x ↦ f (Shifted.next x)`. -/
theorem contractive_of_shifted_nonExpansive {X : Type} (C : COFE X)
    (f : Shifted X → X) (hNe : NonExpansive (shiftedCofe C) C f) :
    Contractive C (fun x => f (Shifted.next x)) := by
  intro n x y hEq
  exact hNe (n + 1) (Shifted.next x) (Shifted.next y) hEq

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
