module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.JaggedRound

/-!
# Padding and random row separation

The prover fixes the entire residual table before the verifier draws τ. A bad prefix
makes the partially evaluated table identically zero. From any good prefix, a nonzero
entry picks a single affine slice, so at most one next coordinate can be bad. Counting
whole tapes matters here since different prefixes can have different bad coordinates.
-/

set_option autoImplicit false

public section

namespace Aurora.Proof.ProvableCircuit

open Aurora.Proof.MBP Aurora.Proof.JaggedLayout Aurora.Proof.JaggedRound
open Aurora.Proof.PresSquares Aurora.Proof.BridgeCut

/-- Use the same low-bit-first layout as the other multilinear oracles. -/
abbrev cubeIndex {m : Nat} (y : Fin m → Bool) := toNatBits y

theorem cubeIndex_surjective {m : Nat} (i : Nat) (hi : i < 2 ^ m) :
    ∃ y : Fin m → Bool, cubeIndex y = i := by
  induction m generalizing i with
  | zero => exact ⟨emptyFinVec, (Nat.lt_one_iff.mp hi).symm⟩
  | succ m ih =>
    rw [Nat.pow_succ] at hi
    obtain ⟨ys, hys⟩ := ih (i / 2) ((Nat.div_lt_iff_lt_mul Nat.zero_lt_two).mpr hi)
    have h := Nat.mod_add_div i 2
    rw [← hys] at h
    rcases Nat.mod_two_eq_zero_or_one i with low | low
    · rw [low] at h
      exact ⟨consFin false ys, h⟩
    · rw [low] at h
      exact ⟨consFin true ys, h⟩

/-- The smallest cube containing n rows. Empty and singleton circuits need no draws. -/
@[expose] def circuitDepth : Nat → Nat
  | 0 | 1 => 0
  | k + 2 => Nat.log2 (k + 1) + 1

theorem circuitDepth_fits : (n : Nat) → n ≤ 2 ^ circuitDepth n
  | 0 => Nat.zero_le _
  | 1 => Nat.le_refl _
  | k + 2 => Nat.succ_le_of_lt (Nat.lt_log2_self (n := k + 1))

theorem circuitDepth_minimal {n m : Nat} (fit : n ≤ 2 ^ m) : circuitDepth n ≤ m := by
  match n with
  | 0 | 1 => exact Nat.zero_le _
  | k + 2 => exact Nat.succ_le_of_lt ((Nat.log2_lt (Nat.succ_ne_zero k)).mpr
      (Nat.lt_of_succ_le fit))

variable {R : Type} (C : CommRingModel R) {m : Nat}

/-- Read a challenge tape in chronological order. The counting theorem uses full tapes. -/
@[expose] def tauPoint : {m : Nat} → List R → Fin m → R
  | 0, _ => emptyFinVec
  | _ + 1, [] => fun _ => C.zero
  | _ + 1, x :: cs => consFin x (tauPoint cs)

private def zeroAfter : {n : Nat} → Table R n → List R → Prop
  | _, f, [] => ∀ y, f y = C.zero
  | 0, f, _ :: _ => ∀ y, f y = C.zero
  | _ + 1, f, x :: cs => zeroAfter (bindFirst C f x) cs

/-- A zero first coordinate kills this nonzero table at every remaining row. -/
private theorem zeroAfter_witness :
    zeroAfter gf2RingModel (fun y : Fin 2 → Bool => headFin y) [false] := by
  rw [zeroAfter, zeroAfter]
  intro y
  rfl

private theorem final_zero (f : Table R m) (cs : List R) (len : cs.length = m)
    (h : mle C f (tauPoint C cs) = C.zero) : zeroAfter C f cs := by
  induction m generalizing cs with
  | zero =>
    have e : cs = [] := List.length_eq_zero_iff.mp len
    rw [e, zeroAfter]
    intro y
    have ey : y = emptyFinVec := funext fun i => Fin.elim0 i
    rw [ey]
    rw [mle_eq_cubeSum1, cubeSum1, eqBasis, C.one_mul] at h
    exact h
  | succ m ih =>
    cases cs with
    | nil => cases len
    | cons x cs =>
      rw [tauPoint, ← mle_bindFirst] at h
      rw [zeroAfter]
      exact ih _ _ (Nat.succ.inj len) h

private theorem slice_degree (f : Table R (m + 1)) (y : Fin m → Bool) :
    DegreeAtMost C 1 (fun x => bindFirst C f x y) := by
  refine ⟨f (consFin false y), fun _ => slope C f y, fun _ _ => rfl, ?_⟩
  intro x
  exact affine C f x y

private theorem slice_nonzero (f : Table R (m + 1)) (y : Fin (m + 1) → Bool)
    (nz : f y ≠ C.zero) : (fun x => bindFirst C f x (tailFin y)) ≠ fun _ => C.zero := by
  intro e
  apply nz
  have point := consFin_eta y
  cases hb : headFin y with
  | false =>
    rw [hb] at point
    have h := congrFun e C.zero
    simp only [bind_zero, point] at h
    exact h
  | true =>
    rw [hb] at point
    have h := congrFun e C.one
    simp only [bind_one, point] at h
    exact h

private theorem bad_coordinate [DecidableEq R] (dom : Cancel C)
    (f : Table R m) (p : List R) (lt : p.length < m) (live : ¬ zeroAfter C f p)
    (xs : List R) (nd : xs.Nodup) (bad : ∀ x ∈ xs, ¬¬ zeroAfter C f (p ++ [x])) :
    xs.length ≤ 1 := by
  induction m generalizing p with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ m ih =>
    cases p with
    | cons c p =>
      rw [zeroAfter] at live
      simp only [List.cons_append, zeroAfter] at bad
      exact ih _ p (Nat.lt_of_succ_lt_succ lt) live bad
    | nil =>
      rw [zeroAfter] at live
      simp only [List.nil_append, zeroAfter] at bad
      refine Decidable.of_not_not (fun many => live (fun y => Decidable.of_not_not (fun nz =>
        many (agreement_le C dom (slice_degree C f (tailFin y)) ?_ (slice_nonzero C f y nz)
          xs nd ?_))))
      · exact ⟨C.zero, fun _ => C.zero, fun _ _ => rfl, fun x => by
          rw [C.zero_mul, C.zero_add]⟩
      · intro x hx
        exact Decidable.of_not_not fun ne => bad x hx fun hz => ne (hz (tailFin y))

private theorem erase_messages (p : List (Unit × R)) (cs : List R) :
    (playFrom (fun _ => ()) p cs).map Prod.snd = p.map Prod.snd ++ cs := by
  exact playFrom_coins _ _ _

private theorem one_per_coordinate (m : Nat) : sumBadCard (fun _ => 1) m = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumBadCard, ih]

/-- For a fixed nonzero residual table, the fraction of independent uniform
challenge tapes on which its multilinear extension vanishes is at most m / |S|.
The statement also covers zero rounds and empty challenge alphabets. -/
theorem tau_separation_bound [DecidableEq R] (dom : Cancel C) (f : Table R m)
    (nz : ∃ y, f y ≠ C.zero) (coins : List R) (nd : coins.Nodup) :
    ((coinDraws coins m).filter (fun cs => decide (mle C f (tauPoint C cs) = C.zero))).length *
      coins.length ≤ m * (coinDraws coins m).length := by
  let failed := fun p : List (Unit × R) => zeroAfter C f (p.map Prod.snd)
  let test := fun p : List (Unit × R) => decide (mle C f (tauPoint C (p.map Prod.snd)) = C.zero)
  have bound := adaptive_tape_bound m (fun _ => 1) failed (fun _ => ()) coins test
    (fun p len h => final_zero C f _ ((List.length_map _).trans len) (of_decide_eq_true h))
    (by
      intro p lt live check good
      apply bad_coordinate C dom f (p.map Prod.snd) (by rwa [List.length_map]) live _
        (nd.filter check)
      intro c hc
      have h := good c (List.mem_filter.mp hc).2
      unfold failed at h
      rw [List.map_append] at h
      exact h)
    m [] (Nat.zero_add _) (by
      obtain ⟨y, ne⟩ := nz
      intro h
      unfold failed at h
      rw [List.map_nil, zeroAfter] at h
      exact ne (h y))
  simp only [test, erase_messages, List.map_nil, List.nil_append, one_per_coordinate] at bound
  exact bound

/-- Number of accepting ordered draws. The second test can depend on
the first draw, with every second coordinate available in each row. -/
@[expose] def countPairs {α β : Type} (ns : List α) (cs : List β) (accept : α → β → Bool) : Nat :=
  (ns.flatMap (fun x => cs.filter (accept x))).length

theorem conditional_count_rows {α β : Type} (ns : List α) (cs : List β)
    (bad : α → Bool) (accept : α → β → Bool) (k a b : Nat)
    (first : (ns.filter bad).length * k ≤ a * ns.length)
    (next : ∀ x ∈ ns, bad x = false → (cs.filter (accept x)).length * k ≤ b * cs.length) :
    countPairs ns cs accept * k ≤ (a + b) * (ns.length * cs.length) := by
  have split (xs : List α)
      (h : ∀ x ∈ xs, bad x = false → (cs.filter (accept x)).length * k ≤ b * cs.length) :
      (xs.flatMap (fun x => cs.filter (accept x))).length * k ≤
        (xs.filter bad).length * (cs.length * k) + xs.length * (b * cs.length) := by
    induction xs with
    | nil => simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul, Nat.zero_le]
    | cons x xs ih =>
      have tail := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      rw [List.flatMap_cons, List.length_append, Nat.add_mul, Nat.add_comm (_ * k),
        List.length_cons, Nat.succ_mul]
      cases hx : bad x with
      | false =>
        rw [List.filter_cons_of_neg (Bool.not_eq_true _ |>.mpr hx), ← Nat.add_assoc]
        exact Nat.add_le_add tail (h x List.mem_cons_self hx)
      | true =>
        rw [List.filter_cons_of_pos hx, List.length_cons, Nat.succ_mul, Nat.add_add_add_comm]
        exact Nat.add_le_add tail (Nat.le_add_right_of_le
          (Nat.mul_le_mul_right k (List.length_filter_le (accept x) cs)))
  apply Nat.le_trans (split ns next)
  rw [Nat.add_mul, ← Nat.mul_assoc a, Nat.mul_left_comm b,
    Nat.mul_comm cs.length k, ← Nat.mul_assoc _ k]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ first) (Nat.le_refl _)

/-- Count accepting pairs of independent tapes. The second strategy may inspect
the entire first tape. The clean bound is only needed when the first draw separates. -/
theorem conditional_count_bound {α : Type} (coins : List α) (m : Nat)
    (bad : List α → Bool) (accept : List α → List α → Bool) (a b : Nat)
    (first : ((coinDraws coins m).filter bad).length * coins.length ≤
      a * (coinDraws coins m).length)
    (next : ∀ x ∈ coinDraws coins m, bad x = false →
      ((coinDraws coins m).filter (accept x)).length * coins.length ≤
      b * (coinDraws coins m).length) :
    ((coinDraws coins m).flatMap (fun x => (coinDraws coins m).filter (accept x))).length *
      coins.length ≤ (a + b) * ((coinDraws coins m).length * (coinDraws coins m).length) :=
  conditional_count_rows _ _ bad accept coins.length a b first next

/-- Three real gates leave one padding row. A two-coordinate residual with a
single nonzero high row is missed on three of four binary tapes. -/
theorem separation_witness :
    circuitDepth 3 = 2 ∧
    let f : Table Bool 2 := fun y => decide (cubeIndex y = 2)
    (∃ y, f y ≠ gf2RingModel.zero) ∧
    ((coinDraws [false,true] 2).filter (fun cs =>
      decide (mle gf2RingModel f (tauPoint gf2RingModel cs) = gf2RingModel.zero))).length = 3 := by
  exact ⟨by decide, ⟨consFin false (consFin true emptyFinVec), by decide⟩, by decide⟩

/-- Address the padding row of the smallest cube for three gates. -/
theorem padding_witness :
    circuitDepth 3 ≤ 2 ∧ ∃ y : Fin (circuitDepth 3) → Bool, cubeIndex y = 3 :=
  ⟨circuitDepth_minimal (by decide), cubeIndex_surjective 3 (by decide)⟩

/-- The residual (0,1) vanishes exactly at zero. Drawing two independent
coordinates from {0,1,2} gives five accepting pairs for the union, while
the two successive degree-one bounds allow six. -/
theorem conditional_count_witness :
    let coins : List Int := [0, 1, 2]
    let f : Table Int 1 := fun y => if headFin y then 1 else 0
    let zero := fun cs => decide (mle intRingModel f (tauPoint intRingModel cs) = intRingModel.zero)
    let tapes := coinDraws coins 1
    let count := (tapes.flatMap (fun ts => tapes.filter (fun cs => zero ts || zero cs))).length
    count = 5 ∧ count * coins.length ≤ (1 + 1) * (tapes.length * tapes.length) := by
  intro coins f zero tapes count
  have h : (tapes.filter zero).length * coins.length ≤ 1 * tapes.length :=
    tau_separation_bound intRingModel cancel_int f ⟨consFin true emptyFinVec, by decide⟩
      coins (by decide)
  refine ⟨by decide, conditional_count_bound coins 1 zero (fun ts cs => zero ts || zero cs)
    1 1 h ?_⟩
  intro ts _ ok
  simp only [ok, Bool.false_or]
  exact h

end Aurora.Proof.ProvableCircuit

end
