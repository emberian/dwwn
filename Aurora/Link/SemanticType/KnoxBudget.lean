module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Link.WcetBudget
public import Aurora.Link.BiCTree

public section

namespace Aurora.Link

/-! ## 4. Structural `TreeWithinBudget` & Constructive Polytime + TRNG `KnoxIPR` -/

/-- Structural worst-case cost predicate bounding steps (`maxSteps`), wire/memory interactions
(`maxMemAccesses`), and TRNG `coinAlloc` draws (`maxCoins`) along **every** branch of `t`. -/
inductive TreeWithinBudget {Ev Ans Wit R : Type} :
    BiCTree Ev Ans Wit R → WcetBudget → Prop where
  | ret (v : R) (b : WcetBudget) :
      TreeWithinBudget (.ret v) b
  | outOfFuel (b : WcetBudget) :
      TreeWithinBudget .outOfFuel b
  | tau {next : BiCTree Ev Ans Wit R} {s m c : Nat} :
      TreeWithinBudget next ⟨s, m, c⟩ →
      TreeWithinBudget (.tau next) ⟨s + 1, m, c⟩
  | visOut {ev : Ev} {k : Ans → BiCTree Ev Ans Wit R} {s m c : Nat} :
      (∀ a, TreeWithinBudget (k a) ⟨s, m, c⟩) →
      TreeWithinBudget (.visOut ev k) ⟨s + 1, m + 1, c⟩
  | visIn {a : Ev → Ans} {k : Ev → BiCTree Ev Ans Wit R} {s m c : Nat} :
      (∀ ev, TreeWithinBudget (k ev) ⟨s, m, c⟩) →
      TreeWithinBudget (.visIn a k) ⟨s + 1, m + 1, c⟩
  | brDem {n : Nat} {k : Fin (n + 1) → BiCTree Ev Ans Wit R} {s m c : Nat} :
      (∀ i, TreeWithinBudget (k i) ⟨s, m, c⟩) →
      TreeWithinBudget (.brDem n k) ⟨s + 1, m, c⟩
  | brAng {k : Wit → BiCTree Ev Ans Wit R} {s m c : Nat} :
      (∀ w, TreeWithinBudget (k w) ⟨s, m, c⟩) →
      TreeWithinBudget (.brAng k) ⟨s + 1, m, c⟩
  | coinAlloc {sides : Nat} {k : Fin (sides + 1) → BiCTree Ev Ans Wit R} {s m c : Nat} :
      (∀ r, TreeWithinBudget (k r) ⟨s, m, c⟩) →
      TreeWithinBudget (.coinAlloc sides k) ⟨s + 1, m, c + 1⟩
  | weaken {t : BiCTree Ev Ans Wit R} {b₁ b₂ : WcetBudget} :
      WcetBudget.le b₁ b₂ →
      TreeWithinBudget t b₁ →
      TreeWithinBudget t b₂

/-- Certified polynomial-WCET wire emulator (`L_SkewRig` + `coinAlloc` TRNG support):
`withinBudget` binds the actual `BiCTree` structure to `wcet`, preventing unbounded trees from
posing as polynomial emulators. -/
structure PolyEmulator (Ev Ans Wit R : Type) (polyBound : WcetBudget) where
  tree         : BiCTree Ev Ans Wit R
  wcet         : WcetBudget
  withinBudget : TreeWithinBudget tree wcet
  withinPoly   : WcetBudget.le wcet polyBound

/-- Constructive Information-Preserving Refinement (`KnoxIPR`). -/
structure KnoxIPR {Secret Ev Ans Wit R : Type}
    (fuel : Nat) (rtlTree : Secret → BiCTree Ev Ans Wit R)
    (idealSpecTree : Secret → BiCTree Ev Ans Wit Unit) (polyBound : WcetBudget) where
  emulator : PolyEmulator Ev Ans Wit R polyBound
  uniform  : RefinesBiCTreeFam rtlTree (fun s => linkBiCTree fuel emulator.tree (idealSpecTree s))

/-- Ordinary refinement remains available to links after fixing a secret. -/
theorem KnoxIPR.ipr_sim {Secret Ev Ans Wit R : Type} {fuel : Nat}
    {rtlTree : Secret → BiCTree Ev Ans Wit R} {idealSpecTree : Secret → BiCTree Ev Ans Wit Unit}
    {polyBound : WcetBudget} (K : KnoxIPR fuel rtlTree idealSpecTree polyBound) (s : Secret) :
    RefinesBiCTree (rtlTree s) (linkBiCTree fuel K.emulator.tree (idealSpecTree s)) := by
  obtain ⟨_, h⟩ := K.uniform
  exact (h s).forget

/-- **`KnoxIPR` Wire-Indistinguishability & Budget Composition (`knoxIpr_preserves_wire_indistinguishability`):**
Composes driver and emulator WCET budgets, witnesses that `K.emulator.tree` structurally fits
within `polyBound` (steps, wire accesses, and TRNG coins), and preserves wire indistinguishability. -/
theorem knoxIpr_preserves_wire_indistinguishability {Secret Ev Ans Wit R : Type}
    (fuel : Nat) (rtlTree : Secret → BiCTree Ev Ans Wit R)
    (idealSpecTree : Secret → BiCTree Ev Ans Wit Unit)
    (driverActual driverBound polyBound : WcetBudget)
    (hDrvLe : WcetBudget.le driverActual driverBound)
    (K : KnoxIPR fuel rtlTree idealSpecTree polyBound) :
    WcetBudget.le (WcetBudget.add driverActual K.emulator.wcet)
      (WcetBudget.add driverBound polyBound) ∧
    TreeWithinBudget K.emulator.tree polyBound ∧
    ∀ s, RefinesBiCTree (rtlTree s) (linkBiCTree fuel K.emulator.tree (idealSpecTree s)) :=
  ⟨WcetBudget.add_mono hDrvLe K.emulator.withinPoly,
   .weaken K.emulator.withinPoly K.emulator.withinBudget,
   K.ipr_sim⟩

private theorem clash (t : BiCTree Bool Unit Unit Unit)
    (hf : RefinesBiCTree (.visOut false (fun _ => .ret ())) t)
    (ht : RefinesBiCTree (.visOut true (fun _ => .ret ())) t) : False := by
  cases hf
  cases ht

theorem knoxIPR_key_printing_impossible_plain (fuel : Nat) (bound : WcetBudget)
    (K : KnoxIPR (Ans := Unit) (Wit := Unit) fuel
      (fun key : Bool => .visOut key (fun _ => .ret ())) (fun _ => .ret ()) bound) : False :=
  clash _ (K.ipr_sim false) (K.ipr_sim true)

private theorem commonBranch {m n : Nat} {p : BiCPolicy Bool Unit Unit}
    {k : Fin (m + 1) → BiCTree Bool Unit Unit Unit}
    {l : Fin (n + 1) → BiCTree Bool Unit Unit Unit}
    {t : BiCTree Bool Unit Unit Unit}
    (hf : RefinesBiCTreeBy p [] (.brDem m k) t)
    (ht : RefinesBiCTreeBy p [] (.brDem n l) t) (raw : Nat) :
    ∃ u, RefinesBiCTree (k (BiCTree.seedIndex m raw)) u ∧
      RefinesBiCTree (l (BiCTree.seedIndex n raw)) u := by
  cases hf with
  | brDem hf =>
    cases ht with
    | brDem ht => exact ⟨_, (hf raw).forget, (ht raw).forget⟩

/-- Even when a demonic step precedes the leak, a common strategy
must select the same specification branch at seed zero for both keys. -/
theorem knoxIPR_key_printing_impossible (fuel : Nat) (bound : WcetBudget)
    (K : KnoxIPR (Ans := Unit) (Wit := Unit) fuel
      (fun key : Bool => .brDem 0 (fun _ => .visOut key (fun _ => .ret ())))
      (fun _ => .ret ()) bound) : False := by
  obtain ⟨_, h⟩ := K.uniform
  obtain ⟨t, hf, ht⟩ := commonBranch (h false) (h true) 0
  exact clash t hf ht

/-- At tape seed 1 the local branch indices are 0 and 1. A policy
allowed to inspect these reduced indices could reveal the secret even
when both branch bodies are identical. -/
theorem knoxIPR_arity_leak_impossible (fuel : Nat) (bound : WcetBudget)
    (K : KnoxIPR (Ans := Unit) (Wit := Unit) fuel
      (fun key : Bool => .brDem (if key then 1 else 0)
        (fun i => .visOut (i.val == 1) (fun _ => .ret ())))
      (fun _ => .ret ()) bound) : False := by
  obtain ⟨_, h⟩ := K.uniform
  obtain ⟨t, hf, ht⟩ := commonBranch (h false) (h true) 1
  exact clash t hf ht

/-- A strict separation from the old pointwise condition. The simulator
can guess a bit only if it chooses its branch after seeing the key. -/
theorem knox_pointwise_allows_printing :
    ∀ key : Bool, RefinesBiCTree (Ans := Unit) (Wit := Unit)
      (.brDem 0 (fun _ => .visOut key (fun _ => .ret ())))
      (.brDem 1 (fun i => .visOut (i.val == 1) (fun _ => .ret ()))) := by
  intro key
  cases key with
  | false => exact .brDem (fun _ => 0) (fun _ => .visOut false (fun _ => .ret ()))
  | true => exact .brDem (fun _ => 1) (fun _ => .visOut true (fun _ => .ret ()))

/-- A constant message under demonic choice is accepted with one policy. -/
@[expose] def knox_constant_message :
    KnoxIPR (Ans := Unit) (Wit := Unit) 3
      (fun _ : Bool => .brDem 0 (fun _ => .visOut false (fun _ => .ret ())))
      (fun _ => .ret ()) ⟨2, 1, 0⟩ where
  emulator :=
    { tree := .brDem 1 (fun i => .visOut (i.val == 1) (fun _ => .ret ()))
      wcet := ⟨2, 1, 0⟩
      withinBudget := .brDem (fun _ => .visOut (fun _ => .ret () WcetBudget.zero))
      withinPoly := WcetBudget.le_refl _ }
  uniform := ⟨⟨fun _ _ => 0, fun _ => id⟩, fun _ =>
    .brDem (fun _ => .visOut false (fun _ => .ret ()))⟩

theorem knox_constant_message_budget :
    WcetBudget.le knox_constant_message.emulator.wcet ⟨2, 1, 0⟩ ∧
    TreeWithinBudget knox_constant_message.emulator.tree ⟨2, 1, 0⟩ :=
  ⟨knox_constant_message.emulator.withinPoly, knox_constant_message.emulator.withinBudget⟩

/-- **General Polynomial-Bound Enforcement (`emulator_exceeding_bound_rejected`):**
Any candidate emulator whose step count exceeds `polyBound.maxSteps` is statically rejected by
`WcetBudget.leB` and cannot satisfy `PolyEmulator.withinPoly`. -/
theorem emulator_exceeding_bound_rejected (actual polyBound : WcetBudget)
    (hExceeds : polyBound.maxSteps < actual.maxSteps) :
    WcetBudget.leB actual polyBound = false ∧ ¬ WcetBudget.le actual polyBound := by
  have hNotLe : ¬ (actual.maxSteps ≤ polyBound.maxSteps) := Nat.not_le_of_gt hExceeds
  refine ⟨?_, fun h => hNotLe h.1⟩
  unfold WcetBudget.leB
  rw [decide_eq_false hNotLe, Bool.false_and, Bool.false_and]

/-- Construct a `BiCTree` executing `k` internal `.tau` steps before returning `r`. -/
@[expose] def tauChain {Ev Ans Wit R : Type} (r : R) : Nat → BiCTree Ev Ans Wit R
  | 0 => .ret r
  | k + 1 => .tau (tauChain r k)

/-- Construct a `BiCTree` drawing `k` TRNG `.coinAlloc` coins before returning `r`. -/
@[expose] def coinChain {Ev Ans Wit R : Type} (r : R) : Nat → BiCTree Ev Ans Wit R
  | 0 => .ret r
  | k + 1 => .coinAlloc 1 (fun _ => coinChain r k)

private theorem treeWithinBudget_tau_inv {Ev Ans Wit R : Type}
    {t : BiCTree Ev Ans Wit R} {b : WcetBudget}
    (h : TreeWithinBudget t b) :
    ∀ next, t = .tau next →
      1 ≤ b.maxSteps ∧
      TreeWithinBudget next { b with maxSteps := b.maxSteps - 1 } := by
  induction h with
  | ret _ _ => intro _ hEq; cases hEq
  | outOfFuel _ => intro _ hEq; cases hEq
  | tau hNext =>
    intro next hEq
    injection hEq with hN
    subst hN
    exact ⟨Nat.succ_le_succ (Nat.zero_le _), hNext⟩
  | visOut _ => intro _ hEq; cases hEq
  | visIn _ => intro _ hEq; cases hEq
  | brDem _ => intro _ hEq; cases hEq
  | brAng _ => intro _ hEq; cases hEq
  | coinAlloc _ => intro _ hEq; cases hEq
  | weaken hLe _ ih =>
    intro next hEq
    obtain ⟨hPos, hSub⟩ := ih next hEq
    refine ⟨Nat.le_trans hPos hLe.1, .weaken ?_ hSub⟩
    exact ⟨Nat.sub_le_sub_right hLe.1 1, hLe.2.1, hLe.2.2⟩

private theorem treeWithinBudget_coin_inv {Ev Ans Wit R : Type}
    {t : BiCTree Ev Ans Wit R} {b : WcetBudget}
    (h : TreeWithinBudget t b) :
    ∀ s k, t = .coinAlloc s k →
      1 ≤ b.maxSteps ∧ 1 ≤ b.maxCoins ∧
      ∀ c, TreeWithinBudget (k c) { b with maxSteps := b.maxSteps - 1, maxCoins := b.maxCoins - 1 } := by
  induction h with
  | ret _ _ => intro _ _ hEq; cases hEq
  | outOfFuel _ => intro _ _ hEq; cases hEq
  | tau _ => intro _ _ hEq; cases hEq
  | visOut _ => intro _ _ hEq; cases hEq
  | visIn _ => intro _ _ hEq; cases hEq
  | brDem _ => intro _ _ hEq; cases hEq
  | brAng _ => intro _ _ hEq; cases hEq
  | coinAlloc hK =>
    intro s k hEq
    cases hEq
    exact ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ (Nat.zero_le _), hK⟩
  | weaken hLe _ ih =>
    intro s k hEq
    obtain ⟨hS, hC, hSub⟩ := ih s k hEq
    refine ⟨Nat.le_trans hS hLe.1, Nat.le_trans hC hLe.2.2, fun c => .weaken ?_ (hSub c)⟩
    exact ⟨Nat.sub_le_sub_right hLe.1 1, hLe.2.1, Nat.sub_le_sub_right hLe.2.2 1⟩

private theorem tauChain_withinBudget_ge {Ev Ans Wit R : Type} (r : R) :
    (k : Nat) → (b : WcetBudget) →
    TreeWithinBudget (tauChain (Ev := Ev) (Ans := Ans) (Wit := Wit) r k) b →
    k ≤ b.maxSteps
  | 0, _, _ => Nat.zero_le _
  | k + 1, b, h => by
    obtain ⟨hPos, hSub⟩ := treeWithinBudget_tau_inv h (tauChain r k) rfl
    have ih := tauChain_withinBudget_ge r k { b with maxSteps := b.maxSteps - 1 } hSub
    dsimp only at ih
    omega

private theorem coinChain_withinBudget_ge {Ev Ans Wit R : Type} (r : R) :
    (k : Nat) → (b : WcetBudget) →
    TreeWithinBudget (coinChain (Ev := Ev) (Ans := Ans) (Wit := Wit) r k) b →
    k ≤ b.maxCoins
  | 0, _, _ => Nat.zero_le _
  | k + 1, b, h => by
    obtain ⟨_, hPosC, hSub⟩ := treeWithinBudget_coin_inv h 1 (fun _ => coinChain r k) rfl
    have ih := coinChain_withinBudget_ge r k
      { b with maxSteps := b.maxSteps - 1, maxCoins := b.maxCoins - 1 }
      (hSub ⟨0, Nat.zero_lt_succ 1⟩)
    dsimp only at ih
    omega

/-- **Over-Budget Timing & Coin-Leak Rejection (`knoxIpr_rejects_over_budget_leak`):**
A timing-leaking `BiCTree` (`tauChain k`) whose step count exceeds `polyBound.maxSteps` — or a
TRNG-leaking `BiCTree` (`coinChain c`) whose coin draws exceed `polyBound.maxCoins` — CANNOT
satisfy `TreeWithinBudget _ polyBound` and CANNOT inhabit `PolyEmulator` at `polyBound`! -/
theorem knoxIpr_rejects_over_budget_leak {Ev Ans Wit R : Type}
    (r : R) (steps coins : Nat) (polyBound : WcetBudget)
    (hOverSteps : polyBound.maxSteps < steps)
    (hOverCoins : polyBound.maxCoins < coins) :
    (∀ E : PolyEmulator Ev Ans Wit R polyBound,
      E.tree ≠ tauChain (Ev := Ev) (Ans := Ans) (Wit := Wit) r steps) ∧
    (∀ E : PolyEmulator Ev Ans Wit R polyBound,
      E.tree ≠ coinChain (Ev := Ev) (Ans := Ans) (Wit := Wit) r coins) := by
  constructor
  · intro E hEq
    have hInPoly : TreeWithinBudget E.tree polyBound := .weaken E.withinPoly E.withinBudget
    rw [hEq] at hInPoly
    have hLe := tauChain_withinBudget_ge r steps polyBound hInPoly
    omega
  · intro E hEq
    have hInPoly : TreeWithinBudget E.tree polyBound := .weaken E.withinPoly E.withinBudget
    rw [hEq] at hInPoly
    have hLe := coinChain_withinBudget_ge r coins polyBound hInPoly
    omega

end Aurora.Link

end
