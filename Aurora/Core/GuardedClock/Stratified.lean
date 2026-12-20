module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public section

namespace Aurora.Core.GuardedClock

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

theorem towerGfixStage_coherent {A : StratFamily} (f : TowerHom (LaterFamily A) A) :
    (n : Nat) → A.restrict (towerGfixStage f (n + 1)) = towerGfixStage f n
  | 0 => by
    dsimp only [towerGfixStage]
    exact f.natural 0 (towerGfixStage f 0)
  | n + 1 => by
    change A.restrict (f.mapStage (n + 2) (towerGfixStage f (n + 1))) =
      f.mapStage (n + 1) (towerGfixStage f n)
    rw [f.natural (n + 1) (towerGfixStage f (n + 1))]
    exact congrArg (f.mapStage (n + 1)) (towerGfixStage_coherent f n)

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
    rfl

end Aurora.Core.GuardedClock

end
