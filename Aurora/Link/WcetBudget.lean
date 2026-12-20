module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public section

namespace Aurora.Link

/-- Deterministic multi-dimensional TigerStyle resource & WCET budget (`0` empirical wall-clock loops). -/
structure WcetBudget where
  maxSteps       : Nat
  maxMemAccesses : Nat
  maxCoins       : Nat
  deriving DecidableEq, Repr, Inhabited

namespace WcetBudget

@[expose] def zero : WcetBudget :=
  { maxSteps := 0, maxMemAccesses := 0, maxCoins := 0 }

@[expose] def add (a b : WcetBudget) : WcetBudget where
  maxSteps       := a.maxSteps + b.maxSteps
  maxMemAccesses := a.maxMemAccesses + b.maxMemAccesses
  maxCoins       := a.maxCoins + b.maxCoins

@[expose] def le (a b : WcetBudget) : Prop :=
  a.maxSteps ≤ b.maxSteps ∧
  a.maxMemAccesses ≤ b.maxMemAccesses ∧
  a.maxCoins ≤ b.maxCoins

@[expose] def leB (a b : WcetBudget) : Bool :=
  decide (a.maxSteps ≤ b.maxSteps) &&
  decide (a.maxMemAccesses ≤ b.maxMemAccesses) &&
  decide (a.maxCoins ≤ b.maxCoins)

theorem leB_iff_le (a b : WcetBudget) : leB a b = true ↔ le a b := by
  unfold leB le
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem le_refl (b : WcetBudget) : le b b :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem le_trans {a b c : WcetBudget} (h₁ : le a b) (h₂ : le b c) : le a c :=
  ⟨Nat.le_trans h₁.1 h₂.1, Nat.le_trans h₁.2.1 h₂.2.1, Nat.le_trans h₁.2.2 h₂.2.2⟩

theorem add_mono {a₁ a₂ b₁ b₂ : WcetBudget} (ha : le a₁ b₁) (hb : le a₂ b₂) :
    le (add a₁ a₂) (add b₁ b₂) :=
  ⟨Nat.add_le_add ha.1 hb.1,
   Nat.add_le_add ha.2.1 hb.2.1,
   Nat.add_le_add ha.2.2 hb.2.2⟩

@[expose] def times (b : WcetBudget) (n : Nat) : WcetBudget :=
  ⟨n * b.maxSteps, n * b.maxMemAccesses, n * b.maxCoins⟩

theorem times_mono {a b : WcetBudget} (h : le a b) (n : Nat) : le (times a n) (times b n) :=
  ⟨Nat.mul_le_mul_left n h.1, Nat.mul_le_mul_left n h.2.1, Nat.mul_le_mul_left n h.2.2⟩

end WcetBudget

end Aurora.Link

end
