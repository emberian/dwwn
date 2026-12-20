module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Prelude.Basic
public import Init.Data.Rat.Lemmas

/-! Closed signed intervals. The nonnegative exact parameters come from the shared
prelude. Signed offsets, derivatives and residuals use normalized rational arithmetic.
A reversed interval is empty. Operations enclose every pair of represented points. -/
public section
namespace Aurora.Hardware.Physics

structure QInterval where
  lo : Rat
  hi : Rat
  deriving DecidableEq, Repr, Inhabited

namespace QInterval

@[expose] def point (x : Rat) : QInterval := ⟨x, x⟩

@[expose] def ofExact (x : Aurora.Prelude.ExactRat) : QInterval :=
  point ((x.num : Rat) / (x.den : Rat))

/-- Normalization preserves and reflects the prelude's cross-product order,
even for noncanonical ExactRat inputs. -/
theorem ofExact_le_iff (a b : Aurora.Prelude.ExactRat) :
    (ofExact a).hi ≤ (ofExact b).lo ↔ a.le b := by
  change (a.num : Rat) / (a.den : Rat) ≤ (b.num : Rat) / (b.den : Rat) ↔
    a.num * b.den ≤ b.num * a.den
  rw [← Rat.not_lt, Rat.lt_div_iff (Rat.natCast_pos.mpr a.denPos),
    Rat.mul_comm, Rat.div_def, ← Rat.mul_assoc, ← Rat.div_def,
    Rat.div_lt_iff (Rat.natCast_pos.mpr b.denPos),
    Rat.mul_comm (a.den : Rat), ← Rat.natCast_mul, ← Rat.natCast_mul,
    Rat.natCast_lt_natCast, Nat.not_lt]

@[expose] def Contains (i : QInterval) (x : Rat) : Prop := i.lo ≤ x ∧ x ≤ i.hi

instance (i : QInterval) (x : Rat) : Decidable (i.Contains x) :=
  inferInstanceAs (Decidable (i.lo ≤ x ∧ x ≤ i.hi))

theorem contains_point (x : Rat) : (point x).Contains x := ⟨Rat.le_refl, Rat.le_refl⟩

@[expose] def add (i j : QInterval) : QInterval := ⟨i.lo + j.lo, i.hi + j.hi⟩
@[expose] def neg (i : QInterval) : QInterval := ⟨-i.hi, -i.lo⟩
@[expose] def sub (i j : QInterval) : QInterval := i.add j.neg

@[expose] def hull (i j : QInterval) : QInterval :=
  ⟨if i.lo ≤ j.lo then i.lo else j.lo, if i.hi ≤ j.hi then j.hi else i.hi⟩

@[expose] def scale (i : QInterval) (k : Rat) : QInterval :=
  hull (point (i.lo * k)) (point (i.hi * k))

@[expose] def mul (i j : QInterval) : QInterval := hull (i.scale j.lo) (i.scale j.hi)

instance : Add QInterval := ⟨add⟩
instance : Neg QInterval := ⟨neg⟩
instance : Sub QInterval := ⟨sub⟩
instance : Mul QInterval := ⟨mul⟩

variable {i j : QInterval} {x y : Rat}

theorem Contains.add (hx : i.Contains x) (hy : j.Contains y) : (i + j).Contains (x + y) :=
  ⟨Rat.le_trans (Rat.add_le_add_right.mpr hx.1) (Rat.add_le_add_left.mpr hy.1),
   Rat.le_trans (Rat.add_le_add_right.mpr hx.2) (Rat.add_le_add_left.mpr hy.2)⟩

theorem Contains.neg (hx : i.Contains x) : (-i).Contains (-x) :=
  ⟨Rat.neg_le_neg hx.2, Rat.neg_le_neg hx.1⟩

theorem Contains.sub (hx : i.Contains x) (hy : j.Contains y) : (i - j).Contains (x - y) := by
  rw [Rat.sub_eq_add_neg]
  exact hx.add hy.neg

theorem Contains.hull_left (hx : i.Contains x) (j : QInterval) : (i.hull j).Contains x := by
  constructor
  · change (if i.lo ≤ j.lo then i.lo else j.lo) ≤ x
    split
    · exact hx.1
    · rename_i h
      exact Rat.le_trans (Rat.le_of_lt (Rat.not_le.mp h)) hx.1
  · change x ≤ (if i.hi ≤ j.hi then j.hi else i.hi)
    split
    · exact Rat.le_trans hx.2 (by assumption)
    · exact hx.2

theorem Contains.hull_right (hx : i.Contains x) (j : QInterval) : (j.hull i).Contains x := by
  constructor
  · change (if j.lo ≤ i.lo then j.lo else i.lo) ≤ x
    split
    · exact Rat.le_trans (by assumption) hx.1
    · exact hx.1
  · change x ≤ (if j.hi ≤ i.hi then i.hi else j.hi)
    split
    · exact hx.2
    · rename_i h
      exact Rat.le_trans hx.2 (Rat.le_of_lt (Rat.not_le.mp h))

private theorem between {k : Rat} (hx : i.Contains x)
    (hl : j.Contains (i.lo * k)) (hh : j.Contains (i.hi * k)) : j.Contains (x * k) := by
  rcases Rat.le_total (a := 0) (b := k) with h | h
  · exact ⟨Rat.le_trans hl.1 (Rat.mul_le_mul_of_nonneg_right hx.1 h),
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hx.2 h) hh.2⟩
  · have hn : 0 ≤ -k := Rat.neg_le_neg h
    have flip : ∀ {a b : Rat}, a ≤ b → b * k ≤ a * k := by
      intro a b hab
      have hmul := Rat.mul_le_mul_of_nonneg_right hab hn
      rwa [Rat.mul_neg, Rat.mul_neg, Rat.neg_le_neg_iff] at hmul
    exact ⟨Rat.le_trans hh.1 (flip hx.2), Rat.le_trans (flip hx.1) hl.2⟩

theorem Contains.scale (hx : i.Contains x) (k : Rat) : (i.scale k).Contains (x * k) :=
  between hx ((contains_point _).hull_left _) ((contains_point _).hull_right _)

theorem Contains.mul (hx : i.Contains x) (hy : j.Contains y) : (i * j).Contains (x * y) := by
  rw [Rat.mul_comm]
  apply between hy
  · rw [Rat.mul_comm]
    exact (hx.scale j.lo).hull_left _
  · rw [Rat.mul_comm]
    exact (hx.scale j.hi).hull_right _

/-- Quantize outwards to multiples of the reciprocal grid density. -/
@[expose] def outward (i : QInterval) (density : Rat) : QInterval :=
  if 0 < density then
    ⟨((i.lo * density).floor : Rat) / density, ((i.hi * density).ceil : Rat) / density⟩
  else i

theorem Contains.outward (hx : i.Contains x) (density : Rat) :
    (i.outward density).Contains x := by
  unfold QInterval.outward
  split
  · rename_i h
    constructor
    · apply Rat.le_of_mul_le_mul_right _ h
      rw [Rat.div_mul_cancel (Rat.ne_of_gt h)]
      exact Rat.le_trans (Rat.floor_le _) (Rat.mul_le_mul_of_nonneg_right hx.1 (Rat.le_of_lt h))
    · apply Rat.le_of_mul_le_mul_right _ h
      rw [Rat.div_mul_cancel (Rat.ne_of_gt h)]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hx.2 (Rat.le_of_lt h)) Rat.le_ceil
  · exact hx

/-- Signed product regression. The second operand contains both images of the
first interval's endpoints under a negative scale, and overlaps its interior. -/
theorem signed_product_witness :
    (⟨-2, 3⟩ : QInterval).Contains 1 ∧
    (⟨-6, 4⟩ : QInterval).Contains ((⟨-2, 3⟩ : QInterval).lo * (-2)) ∧
    (⟨-6, 4⟩ : QInterval).Contains ((⟨-2, 3⟩ : QInterval).hi * (-2)) ∧
    (⟨-6, 4⟩ : QInterval).Contains 1 ∧
    ((⟨-2, 3⟩ : QInterval) * ⟨-6, 4⟩) = (⟨-18, 12⟩ : QInterval) := by
  decide +kernel

end QInterval

/-- Dense low-degree-first coefficients shared by Taylor enclosures and polynomial identities. -/
@[expose] def horner (cs : List Rat) (x : Rat) : Rat :=
  match cs with
  | [] => 0
  | c :: tail => c + x * horner tail x

@[expose] def forwardDeriv (cs : List Rat) (x : Rat) : Rat :=
  match cs with
  | [] => 0
  | _ :: tail => horner tail x + x * forwardDeriv tail x

end Aurora.Hardware.Physics
