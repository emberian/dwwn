module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.Soundcalc.ArithmeticAndBaseFold

/-!
# Measuring transfer from observed transcripts to a reference experiment

The observed samples and reference draws may have different cardinalities.
A sample can project to a draw, miss the reference grid, or fail to parse.
Only failures require coverage. A repeated draw retains its multiplicity.
The excess depends on the projection alone, independently of the bad event.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.Circuit384

open Aurora.Proof.Soundcalc (ExactRat)

variable {X Y : Type}

@[expose] def empirical (xs : List X) (pos : 0 < xs.length) (bad : X → Bool) : ExactRat :=
  ⟨(xs.filter bad).length, xs.length, pos⟩

variable [DecidableEq Y]

/-- Positive part of the observed mass above k times the reference
mass, summed over the grid. A repeated reference point can overcharge
this bound. The usual challenge grid enumerates each point once. -/
@[expose] def excess (xs : List X) (px : 0 < xs.length) (ys : List Y) (py : 0 < ys.length)
    (f : X → Option Y) (k : Nat) : ExactRat :=
  let fee := fun y => xs.countP (fun x => decide (f x = some y)) * ys.length - k * xs.length
  ⟨(ys.map fee).sum, xs.length * ys.length, Nat.mul_pos px py⟩

private theorem count_union (xs : List X) (left right : X → Bool) :
    xs.countP (fun x => left x || right x) ≤ xs.countP left + xs.countP right := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons, Nat.add_add_add_comm]
    exact Nat.add_le_add ih (by cases left x <;> cases right x <;> decide)

private theorem charge (n budget : Nat) : n ≤ budget + (n - budget) := by
  cases Nat.le_total budget n with
  | inl le => exact Nat.le_of_eq (Nat.add_sub_of_le le).symm
  | inr le => exact Nat.le_trans le (Nat.le_add_right _ _)

/-- Induct over the grid with a fixed scale. Move each covered fiber
into the fallback event before applying the induction hypothesis. -/
private theorem transfer_count (xs : List X) (ys : List Y) (f : X → Option Y)
    (scale budget : Nat) (fail miss : X → Bool) (bad : Y → Bool)
    (cover : ∀ x, fail x = true → miss x = true ∨ ∃ y ∈ ys, f x = some y ∧ bad y = true) :
    let fee := fun y => xs.countP (fun x => decide (f x = some y)) * scale - budget
    xs.countP fail * scale ≤ ys.countP bad * budget +
      ((ys.map fee).sum + xs.countP miss * scale) := by
  intro fee
  induction ys generalizing miss with
  | nil =>
    rw [List.countP_nil, Nat.zero_mul, List.map_nil, List.sum_nil, Nat.zero_add, Nat.zero_add]
    apply Nat.mul_le_mul_right
    apply List.countP_mono_left
    intro x _ hx
    exact (cover x hx).elim id (fun ⟨_,absent,_⟩ => nomatch absent)
  | cons y ys ih =>
    rw [List.map_cons, List.sum_cons]
    cases hb : bad y with
    | false =>
      rw [List.countP_cons_of_neg (by rw [hb]; exact Bool.false_ne_true)]
      refine Nat.le_trans (ih miss ?_) (Nat.add_le_add_left
        (Nat.add_le_add_right (Nat.le_add_left _ _) _) _)
      intro x hx
      rcases cover x hx with h | ⟨z,hz,e,b⟩
      · exact .inl h
      rcases List.mem_cons.mp hz with rfl | h
      · exact False.elim (Bool.false_ne_true (hb.symm.trans b))
      exact .inr ⟨z,h,e,b⟩
    | true =>
      let hit := fun x => decide (f x = some y)
      have h := ih (fun x => hit x || miss x) (by
        intro x hx
        rcases cover x hx with m | ⟨z,hz,e,b⟩
        · exact .inl (Bool.or_eq_true_iff.mpr (.inr m))
        rcases List.mem_cons.mp hz with rfl | h
        · exact .inl (Bool.or_eq_true_iff.mpr (.inl (decide_eq_true e)))
        exact .inr ⟨z,h,e,b⟩)
      refine Nat.le_trans h ?_
      rw [List.countP_cons_of_pos hb, Nat.succ_mul, Nat.add_assoc (ys.countP bad * budget)]
      apply Nat.add_le_add_left
      have cnt := Nat.mul_le_mul_right scale (count_union xs hit miss)
      rw [Nat.add_mul] at cnt
      have bound : xs.countP hit * scale ≤ budget + fee y := charge _ _
      refine Nat.le_trans (Nat.add_le_add_left
        (Nat.le_trans cnt (Nat.add_le_add_right bound _)) _) ?_
      rw [Nat.add_left_comm _ (budget + fee y), Nat.add_assoc budget, Nat.add_assoc (fee y)]
      exact Nat.le_refl _

private theorem common_denominator (n m k a b e c : Nat)
    (h : a*m ≤ b*(k*n) + (e+c*m)) :
    a * (m * 1 * (n * m * n)) ≤ (b*k * (n*m*n) + (e*n+c*(n*m))*(m*1)) * n := by
  have t := Nat.mul_le_mul_right (n*m*n) h
  simp only [Nat.mul_one, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm] at t ⊢
  exact t

/-- A finite transfer with no uniformity premise on the observed coins.
For k = 1, a uniform projection with no misses pays only the reference
event probability. Larger k trades a larger reference charge for a smaller
measured excess. -/
theorem transport_le (xs : List X) (px : 0 < xs.length) (ys : List Y) (py : 0 < ys.length)
    (f : X → Option Y) (k : Nat) (fail miss : X → Bool) (bad : Y → Bool)
    (cover : ∀ x, fail x = true → miss x = true ∨ ∃ y ∈ ys, f x = some y ∧ bad y = true) :
    (empirical xs px fail).le (((empirical ys py bad).mul (ExactRat.ofNat k)).add
      ((excess xs px ys py f k).add (empirical xs px miss))) := by
  simp only [empirical, excess, ExactRat.le, ExactRat.mul, ExactRat.add, ExactRat.ofNat,
    ← List.countP_eq_length_filter]
  exact common_denominator _ _ _ _ _ _ _ (transfer_count xs ys f _ _ fail miss bad cover)

/-- A biased projection with an erasure: four preimages of the bad
point, one of the good point and a single miss. All three terms contribute
and the bound at k = 1 is attained. -/
theorem transport_skew_witness :
    let xs : List (Option Bool) := [some false, some false, some false, some false, some true, none]
    let ys := [false,true]
    let fail := fun x : Option Bool => !(x.getD false)
    let rhs := ((empirical ys (by decide) Bool.not).mul (ExactRat.ofNat 1)).add
      ((excess xs (by decide) ys (by decide) id 1).add (empirical xs (by decide) Option.isNone))
    (empirical xs (by decide) fail).le rhs ∧ rhs.eq (ExactRat.mkPos 5 6) ∧
      (excess xs (by decide) ys (by decide) id 1).eq (ExactRat.mkPos 1 6) ∧
      (excess xs (by decide) ys (by decide) id 2).num = 0 := by
  intro xs ys fail rhs
  refine ⟨transport_le [some false, some false, some false, some false, some true, none]
    (by decide) [false,true] (by decide) id 1 (fun x => !(x.getD false)) Option.isNone Bool.not ?_,
    by decide, by decide, by decide⟩
  intro x h
  cases x with
  | none => exact Or.inl rfl
  | some b => exact Or.inr ⟨b,by cases b <;> decide,rfl,h⟩

end Aurora.Exec.Circuit384
end
