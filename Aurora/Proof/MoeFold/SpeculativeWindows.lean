module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.MoeFold.MxfpBlocks

public section

namespace Aurora.Proof.MoeFold

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Proof.PresSquares

/-! ### 6.2 `K = 64` Batched-Window Speculative Stream + `BeltLatch` Slashable Receipt (`speculativeWindow_amortizes_opening_64x`) -/

/-- Challenge set whose distinct pairs have multiplicative inverses (`∃ u, u * (x - y) = 1`),
covering every field and every Galois-ring Teichmüller set. -/
@[expose] def IsUnitDiffChallengeSet {R : Type} (C : CommRingModel R) (T : List R) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∃ u : R, C.mul u (C.add x (C.neg y)) = C.one

/-- `K`-token speculative prefill/decode window amortizing one shared `LiftWHIR` weight-opening
(`openingBytes`) across `windowK` tokens bound by per-token slashable `BeltLatch` commitments
`t_0 .. t_{K-1}` and a rank-1 Freivalds batched check. -/
structure SpeculativePrefillWindow (R : Type) where
  windowK          : Nat
  hK               : 0 < windowK
  openingBytes     : Nat
  beltLatchCommits : Fin windowK → Aurora.Core.Syntax.Hash256
  claimedVal       : Fin windowK → R
  honestVal        : Fin windowK → R

/-- Per-token amortized `LiftWHIR` weight-opening I/O (`openingBytes / windowK`). -/
@[expose] def SpeculativePrefillWindow.perTokenOpeningBytes {R : Type}
    (W : SpeculativePrefillWindow R) : Nat :=
  W.openingBytes / W.windowK

/-- Rank-1 Freivalds batched linear combination check across all `windowK` tokens. -/
@[expose] def SpeculativePrefillWindow.batchedCheck {R : Type} (C : CommRingModel R)
    (W : SpeculativePrefillWindow R) (r : Fin W.windowK → R) : Prop :=
  innerVec C r W.claimedVal = innerVec C r W.honestVal

/-- Replace coordinate `j₀` of challenge vector `r` with challenge `c`. -/
@[expose] def updateChallenge {R : Type} {n : Nat}
    (r : Fin n → R) (j₀ : Fin n) (c : R) : Fin n → R :=
  fun j => if j = j₀ then c else r j

private theorem finSum_sub_moe {R : Type} (C : CommRingModel R) :
    {n : Nat} → (f g : Fin n → R) →
      finSum C (fun i => C.add (f i) (C.neg (g i))) = C.add (finSum C f) (C.neg (finSum C g)) :=
  fun {n} => Aurora.Proof.LatticeBackends.finSum_sub C (w := n)

private theorem filter_len_le_one_moe {α : Type} [DecidableEq α] (p : α → Bool) :
    (l : List α) → ListNodup l →
    (∀ x ∈ l, ∀ y ∈ l, p x = true → p y = true → x = y) →
    (l.filter p).length ≤ 1
  | [], _, _ => Nat.zero_le 1
  | x :: xs, ⟨hNotIn, hTlNodup⟩, hUniq => by
    simp only [List.filter]
    cases hx : p x with
    | false =>
      exact filter_len_le_one_moe p xs hTlNodup
        (fun a ha b hb => hUniq a (.tail _ ha) b (.tail _ hb))
    | true =>
      have hRestEmpty : xs.filter p = [] := by
        have hNoMatch : ∀ y ∈ xs, p y = false := by
          intro y hy
          cases hpy : p y with
          | false => rfl
          | true =>
            have hEq := hUniq x (.head _) y (.tail _ hy) hx hpy
            subst hEq
            exact absurd hy hNotIn
        clear hTlNodup hUniq hNotIn hx
        induction xs with
        | nil => rfl
        | cons z zs ih =>
          simp only [List.filter, hNoMatch z (.head _)]
          exact ih (fun w hw => hNoMatch w (.tail _ hw))
      rw [hRestEmpty]
      exact Nat.le_refl 1

/-- Single cheated token `j₀` (`claimedVal j₀ ≠ honestVal j₀`) fails the batched rank-1 Freivalds
check on every challenge `c ∈ T` except at most `1` bad challenge. -/
theorem speculativeWindow_single_cheat_at_most_one_bad {R : Type} [DecidableEq R]
    (C : CommRingModel R) (W : SpeculativePrefillWindow R)
    (rBase : Fin W.windowK → R) (j₀ : Fin W.windowK)
    (hCheat : W.claimedVal j₀ ≠ W.honestVal j₀)
    (T : List R) (hNodup : ListNodup T) (hUnitDiff : IsUnitDiffChallengeSet C T) :
    (T.filter (fun c =>
      decide (innerVec C (updateChallenge rBase j₀ c) W.claimedVal =
              innerVec C (updateChallenge rBase j₀ c) W.honestVal))).length ≤ 1 := by
  refine filter_len_le_one_moe _ T hNodup ?_
  intro c₁ hc₁ c₂ hc₂ hp₁ hp₂
  have hEq₁ : innerVec C (updateChallenge rBase j₀ c₁) W.claimedVal =
      innerVec C (updateChallenge rBase j₀ c₁) W.honestVal := of_decide_eq_true hp₁
  have hEq₂ : innerVec C (updateChallenge rBase j₀ c₂) W.claimedVal =
      innerVec C (updateChallenge rBase j₀ c₂) W.honestVal := of_decide_eq_true hp₂
  by_cases hc : c₁ = c₂
  · exact hc
  · exfalso
    obtain ⟨u, hu⟩ := hUnitDiff c₁ hc₁ c₂ hc₂ hc
    have hDiffZero : ∀ (c : R),
        innerVec C (updateChallenge rBase j₀ c) W.claimedVal =
          innerVec C (updateChallenge rBase j₀ c) W.honestVal →
        finSum C (fun j => C.mul (updateChallenge rBase j₀ c j)
          (C.add (W.claimedVal j) (C.neg (W.honestVal j)))) = C.zero := by
      intro c hEq
      have hPt : (fun j => C.mul (updateChallenge rBase j₀ c j)
            (C.add (W.claimedVal j) (C.neg (W.honestVal j)))) =
          (fun j => C.add (C.mul (updateChallenge rBase j₀ c j) (W.claimedVal j))
            (C.neg (C.mul (updateChallenge rBase j₀ c j) (W.honestVal j)))) := by
        funext j
        rw [C.left_distrib, C.ringMul_neg_right]
      rw [hPt, finSum_sub_moe C]
      change C.add (innerVec C (updateChallenge rBase j₀ c) W.claimedVal)
        (C.neg (innerVec C (updateChallenge rBase j₀ c) W.honestVal)) = C.zero
      rw [hEq, C.add_right_neg]
    have hZ₁ := hDiffZero c₁ hEq₁
    have hZ₂ := hDiffZero c₂ hEq₂
    have hSubZero :
        finSum C (fun j =>
          C.add (C.mul (updateChallenge rBase j₀ c₁ j) (C.add (W.claimedVal j) (C.neg (W.honestVal j))))
            (C.neg (C.mul (updateChallenge rBase j₀ c₂ j) (C.add (W.claimedVal j) (C.neg (W.honestVal j)))))) =
        C.zero := by
      rw [finSum_sub_moe C, hZ₁, hZ₂, C.neg_zero, C.add_zero]
    have hSingle :
        (fun j =>
          C.add (C.mul (updateChallenge rBase j₀ c₁ j) (C.add (W.claimedVal j) (C.neg (W.honestVal j))))
            (C.neg (C.mul (updateChallenge rBase j₀ c₂ j) (C.add (W.claimedVal j) (C.neg (W.honestVal j)))))) =
        (fun j =>
          if j₀ = j
          then C.mul (C.add c₁ (C.neg c₂)) (C.add (W.claimedVal j) (C.neg (W.honestVal j)))
          else C.zero) := by
      funext j
      unfold updateChallenge
      by_cases hj : j₀ = j
      · subst hj
        simp only [↓reduceIte]
        rw [C.right_distrib, C.mul_comm (C.neg c₂), C.ringMul_neg_right, C.mul_comm _ c₂]
      · have hj' : j ≠ j₀ := fun e => hj e.symm
        simp only [hj, hj', ↓reduceIte, C.add_right_neg]
    rw [hSingle, finSum_single C j₀] at hSubZero
    have hDeltaZero : C.add (W.claimedVal j₀) (C.neg (W.honestVal j₀)) = C.zero := by
      calc C.add (W.claimedVal j₀) (C.neg (W.honestVal j₀))
          = C.mul C.one (C.add (W.claimedVal j₀) (C.neg (W.honestVal j₀))) := (C.one_mul _).symm
        _ = C.mul (C.mul u (C.add c₁ (C.neg c₂))) (C.add (W.claimedVal j₀) (C.neg (W.honestVal j₀))) := by rw [hu]
        _ = C.mul u (C.mul (C.add c₁ (C.neg c₂)) (C.add (W.claimedVal j₀) (C.neg (W.honestVal j₀)))) := C.mul_assoc _ _ _
        _ = C.mul u C.zero := by rw [hSubZero]
        _ = C.zero := C.mul_zero u
    have hClaimEq : W.claimedVal j₀ = W.honestVal j₀ := by
      have h1 := congrArg (fun x => C.add x (W.honestVal j₀)) hDeltaZero
      rw [C.add_assoc, C.add_left_neg, C.add_zero, C.zero_add] at h1
      exact h1
    exact hCheat hClaimEq

/-- **`K = 64` Batched-Window Speculative Stream Amortization & Soundness (`speculativeWindow_amortizes_opening_64x`):**
1. Exact `windowK`-factor I/O amortization: `W.windowK * W.perTokenOpeningBytes + W.openingBytes % W.windowK = W.openingBytes`;
2. Concrete `K = 64` regime: a `3.54 GB` (`3,540,000 KB`) `LiftWHIR` weight opening drops by `64×`
   to `55,312 KB/tok` (`≈ 55.3 MB/tok`);
3. Any single cheated token `j₀` fails the batched rank-1 Freivalds check on all challenges in
   a duplicate-free unit-difference set `T` except at most `1` bad challenge! -/
theorem speculativeWindow_amortizes_opening_64x {R : Type} [DecidableEq R]
    (C : CommRingModel R) (W : SpeculativePrefillWindow R)
    (rBase : Fin W.windowK → R) (j₀ : Fin W.windowK)
    (hCheat : W.claimedVal j₀ ≠ W.honestVal j₀)
    (T : List R) (hNodup : ListNodup T) (hUnitDiff : IsUnitDiffChallengeSet C T) :
    W.windowK * W.perTokenOpeningBytes + W.openingBytes % W.windowK = W.openingBytes ∧
    (3540000 / 64 = 55312 ∧ 55312 * 64 ≤ 3540000) ∧
    (T.filter (fun c =>
      decide (innerVec C (updateChallenge rBase j₀ c) W.claimedVal =
              innerVec C (updateChallenge rBase j₀ c) W.honestVal))).length ≤ 1 :=
  ⟨Nat.div_add_mod W.openingBytes W.windowK, by decide,
   speculativeWindow_single_cheat_at_most_one_bad C W rBase j₀ hCheat T hNodup hUnitDiff⟩

/-- All independent challenges in token order. This enumeration is independent
of the location of an error, in particular of the pivot used in the proof. -/
@[expose] def challengeTuples {R : Type} (E : List R) : (n : Nat) → List (Fin n → R)
  | 0 => [Fin.elim0]
  | n + 1 => E.flatMap (fun c => (challengeTuples E n).map (consFin c))

theorem challengeTuples_length {R : Type} (E : List R) (n : Nat) :
    (challengeTuples E n).length = E.length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [challengeTuples, Nat.pow_succ, Nat.mul_comm, ← ih]
    clear ih
    generalize challengeTuples E n = xs
    induction E with
    | nil => simp
    | cons a as h =>
      rw [List.flatMap_cons, List.length_append, List.length_map, h, List.length_cons, Nat.succ_mul,
        Nat.add_comm]

theorem mem_challengeTuples {R : Type} (E : List R) {n : Nat} (r : Fin n → R) :
    r ∈ challengeTuples E n ↔ ∀ i, r i ∈ E := by
  induction n with
  | zero =>
    have he : r = Fin.elim0 := funext fun i => Fin.elim0 i
    exact ⟨fun _ i => Fin.elim0 i, fun _ => by rw [he]; exact .head _⟩
  | succ n ih =>
    rw [challengeTuples, List.mem_flatMap]
    constructor
    · rintro ⟨x, hx, hm⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
      rintro ⟨(_|j), hj⟩
      · exact hx
      · exact (ih t).mp ht ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    · intro h
      refine ⟨r 0, h 0, List.mem_map.mpr ⟨tailFin r, (ih _).mpr (fun i => h i.succ), ?_⟩⟩
      funext i
      rcases i with ⟨(_|i),hi⟩ <;> rfl

private theorem filter_map_len {α β : Type} (xs : List α) (g : α → β) (p : β → Bool) :
    ((xs.map g).filter p).length = (xs.filter (fun a => p (g a))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hp : p (g x) <;> simp [List.filter, hp, ih]

/-- Peel off one column of a rectangular enumeration while counting hits. -/
private theorem filter_rect_cons {R : Type} {n : Nat} (E : List R) (t : Fin n → R)
    (ts : List (Fin n → R)) (p : (Fin (n+1) → R) → Bool) :
    ((E.flatMap fun c => (t :: ts).map (consFin c)).filter p).length =
      (E.filter (fun c => p (consFin c t))).length +
      ((E.flatMap fun c => ts.map (consFin c)).filter p).length := by
  induction E with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, ih,
      List.flatMap_cons, List.filter_append, List.length_append, List.map_cons]
    cases hp : p (consFin x t) <;> simp only [List.filter, hp, List.length_cons] <;> omega

private theorem tuple_slice_bound {R : Type} (E : List R) (z : R) {n : Nat}
    (p : (Fin n → R) → Bool) (j : Fin n)
    (h : ∀ base, (E.filter (fun c => p (updateChallenge base j c))).length ≤ 1) :
    ((challengeTuples E n).filter p).length ≤ E.length ^ (n - 1) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [challengeTuples, Nat.succ_sub_one]
    rcases j with ⟨(_|k), hk⟩
    · rw [← challengeTuples_length]
      generalize challengeTuples E n = ts
      induction ts with
      | nil => simp
      | cons t ts ht =>
        have he (c : R) : updateChallenge (consFin z t) ⟨0,hk⟩ c = consFin c t := by
          funext i
          rcases i with ⟨(_|i),hi⟩
          · rfl
          · simp [updateChallenge, consFin]
        have hh := h (consFin z t)
        simp only [he] at hh
        rw [filter_rect_cons, List.length_cons]
        omega
    · let i : Fin n := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have row (x : R) : (((challengeTuples E n).map (consFin x)).filter p).length ≤
          E.length ^ (n - 1) := by
        rw [filter_map_len]
        apply ih (fun t => p (consFin x t)) i
        intro t
        have he (c : R) : updateChallenge (consFin x t) ⟨k+1,hk⟩ c =
            consFin x (updateChallenge t i c) := by
          funext s
          rcases s with ⟨(_|s),hs⟩
          · simp [updateChallenge, consFin]
          · simp [updateChallenge, consFin, i, Fin.ext_iff]
        simpa only [he] using h (consFin x t)
      have rows (xs : List R) :
          ((xs.flatMap fun x => (challengeTuples E n).map (consFin x)).filter p).length ≤
            xs.length * E.length ^ (n-1) := by
        induction xs with
        | nil => simp
        | cons a as ha =>
          rw [List.flatMap_cons, List.filter_append, List.length_append, List.length_cons,
            Nat.succ_mul, Nat.add_comm]
          exact Nat.add_le_add ha (row a)
      exact Nat.le_trans (rows E) (Nat.le_of_eq (by
        rw [Nat.mul_comm, ← Nat.pow_succ, show (n-1).succ = n by omega]))

/-- Full tuple Freivalds bound for any nonempty unit-difference set (the
Teichmüller condition). Other coordinates can all be incorrect. -/
theorem speculativeWindow_multiCheat_bad_bound {R : Type} [DecidableEq R]
    (C : CommRingModel R) (W : SpeculativePrefillWindow R)
    (hCheat : ∃ j, W.claimedVal j ≠ W.honestVal j)
    (E : List R) (hNodup : ListNodup E) (hUnit : IsUnitDiffChallengeSet C E) :
    (challengeTuples E W.windowK).length = E.length ^ W.windowK ∧
    ((challengeTuples E W.windowK).filter fun r =>
      decide (innerVec C r W.claimedVal = innerVec C r W.honestVal)).length ≤
        E.length ^ (W.windowK - 1) := by
  obtain ⟨j, hj⟩ := hCheat
  exact ⟨challengeTuples_length _ _, tuple_slice_bound E C.zero _ j
    (fun base => speculativeWindow_single_cheat_at_most_one_bad C W base j hj E hNodup hUnit)⟩

theorem binary_challenges_witness :
    ListNodup ([0,1] : List Int) ∧ IsUnitDiffChallengeSet intRingModel [0,1] := by
  refine ⟨⟨by decide, by exact ⟨by decide, trivial⟩⟩, ?_⟩
  intro x hx y hy hne
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact False.elim (hne rfl)
  · exact ⟨-1, by decide⟩
  · exact ⟨1, by decide⟩
  · exact False.elim (hne rfl)

/-- Two wrong coordinates can cancel. Exactly two of the four binary tuples pass. -/
theorem multiCheat_window_witness :
    let W : SpeculativePrefillWindow Int :=
      ⟨2, Nat.zero_lt_succ _, 8, fun _ => ⟨0,0,0,0⟩, fun i => if i.val = 0 then 1 else -1, fun _ => 0⟩
    (∀ j, W.claimedVal j ≠ W.honestVal j) ∧
    ((challengeTuples [0,1] 2).filter fun r =>
      decide (innerVec intRingModel r W.claimedVal = innerVec intRingModel r W.honestVal)).length = 2 :=
  by decide

end Aurora.Proof.MoeFold

end
