module

public import Aurora.Exec.WhirInverse384
import all Aurora.Prelude.ArrayInduction
public import Aurora.Exec.ReedSolomon
public import Aurora.Exec.Clmul4
import all Aurora.Exec.FieldsSoA.GF64AndGF192

/-!
# Error correction on the shifted additive coset

The bounded-distance fallback is used when every contiguous interpolation block
contains a discrepancy.  It synthesizes locators on the three base-field lanes,
interpolates from common good positions, and checks the candidate against all
received extension symbols.  The acceptance and uniqueness proofs are independent
of the locator heuristic.  This routine is quadratic time with linear space and
runs only during extraction.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false

public section
namespace Aurora.Exec.Scaled384
open Aurora.Exec.FieldsSoA Aurora.Exec.Scaled

namespace Repair

/-- The upper half of the binary span has basis indices N through 2N-1. -/
@[inline, expose] def point (len i : Nat) := UInt64.ofNat (len + i)

@[inline, expose] def product (x y : UInt64) : UInt64 :=
  let p := clmul64Fast x y
  reduce128_0x1b p.1 p.2

theorem product_eq (x y : UInt64) : product x y = gf64MulExec x y := by
  rw [product, clmul64Fast_eq_clmul64]; rfl

/-- Multipliers that are known public abscissae have only a few significant bits. -/
@[inline, expose] def scaleAt (x y : UInt64) : UInt64 :=
  reducedProductLoop true 64 x y 0 0 0

theorem scaleAt_eq (x y : UInt64) : scaleAt x y = gf64MulExec x y := by
  rw [scaleAt, reducedProductLoop_correct]; rfl

/-- Traverse offsets starting at i. The iteration count decreases even for
malformed syndromes. -/
@[specialize, expose] def sweep {α : Type} (f : Nat → α → α) : Nat → Nat → α → α
  | 0, _, z => z
  | n+1, i, z => sweep f n (i+1) (f i z)

@[expose] def addMoments (x : UInt64) : Nat → Nat → UInt64 → Array UInt64 → Array UInt64
  | 0, _, _, out => out
  | n+1, j, y, out =>
    addMoments x n (j+1) (scaleAt x y)
      (out.setIfInBounds j (gf64RingModel.add (out.getD j 0) y))

/-- An additive coset has constant nonzero vanishing-polynomial derivative.
Consequently every dual weight is the same, so the syndromes use raw moments. -/
@[expose] def moments (k : Nat) (ys : Array UInt64) : Array UInt64 :=
  let count := ys.size - k
  sweep (fun i out =>
    let y := ys.getD i 0
    if y = 0 then out else addMoments (point ys.size i) count 0 y out)
    ys.size 0 (Array.replicate count 0)

/-- Berlekamp–Massey with constant-term-first feedback coefficients.
Reinterpreted high-degree-first, these coefficients form a monic polynomial
whose roots are the abscissae of the discrepant positions. -/
@[expose] def locateFrom (synd : Array UInt64) :
    Nat → Nat → Array UInt64 → Array UInt64 → UInt64 → Nat → Array UInt64
  | 0, _, poly, _, _, _ => poly
  | n+1, i, poly, backup, inv, gap =>
    let degree := poly.size - 1
    let delta := sweep (fun j d => gf64RingModel.add d
      (product (poly.getD j 0) (synd.getD (i-j) 0))) degree 1 (synd.getD i 0)
    if delta = 0 then locateFrom synd n (i+1) poly backup inv (gap+1)
    else
      let factor := product delta inv
      let expanded := if 2*degree ≤ i then poly ++ Array.replicate (i+2-degree-poly.size) 0
        else poly
      let updated := sweep (fun j (a : Array UInt64) =>
        let h := j + gap
        a.setIfInBounds h (gf64RingModel.add (a.getD h 0) (product factor (backup.getD j 0))))
        backup.size 0 expanded
      if 2*degree ≤ i then locateFrom synd n (i+1) updated poly (gf64InvExec delta) 1
      else locateFrom synd n (i+1) updated backup inv (gap+1)

@[expose] def locator (synd : Array UInt64) : Array UInt64 :=
  locateFrom synd synd.size 0 #[1] #[1] 1 1

@[expose] def evalLocator (p : Array UInt64) (x : UInt64) : UInt64 :=
  p.foldl (fun v c => gf64RingModel.add (scaleAt x v) c) 0

/-- A common set of interpolation samples for all three coordinates. -/
@[expose] def samples (k : Nat) (ys : Array W) : Array Nat :=
  let l0 := locator (moments k (ys.map GF192Word.w0))
  let l1 := locator (moments k (ys.map GF192Word.w1))
  let l2 := locator (moments k (ys.map GF192Word.w2))
  sweep (fun i (good : Array Nat) =>
    if good.size = k then good else
    let x := point ys.size i
    if evalLocator l0 x ≠ 0 ∧ evalLocator l1 x ≠ 0 ∧ evalLocator l2 x ≠ 0 then good.push i
    else good) ys.size 0 (Array.emptyWithCapacity k)

@[inline, expose] def scale (x : UInt64) (v : W) : W :=
  ⟨product x v.w0, product x v.w1, product x v.w2⟩

theorem scale_eq (x : UInt64) (v : W) : scale x v = gf192ScaleGF64Exec x v := by
  simp only [scale, product_eq, gf192ScaleGF64Exec]

/-- Newton divided differences followed by in-place conversion to ascending
monomial coefficients. The denominator is an XOR of distinct row indices.
All such values are below the coset size, so one inverse table suffices. -/
@[expose] def interpolate (ys : Array W) (is : Array Nat) : List W :=
  let k := is.size
  let xs := is.map (point ys.size)
  let inv := Array.ofFn fun i : Fin ys.size => gf64InvExec i.val.toUInt64
  let diff := is.map (fun i => ys.getD i gf192Zero)
  let newton := sweep (fun r a =>
    sweep (fun v (d : Array W) =>
      let j := k-1-v
      let denom := gf64RingModel.add (xs.getD j 0) (xs.getD (j-r) 0)
      let num := gf192AddExec (d.getD j gf192Zero) (d.getD (j-1) gf192Zero)
      d.setIfInBounds j (scale (inv.getD denom.toNat 0) num)) (k-r) 0 a) (k-1) 1 diff
  let coef := sweep (fun v a =>
    let i := k-1-v
    let x := xs.getD i 0
    sweep (fun j (d : Array W) =>
      let c := scale x (d.getD (j+1) gf192Zero)
      d.setIfInBounds j (gf192AddExec (d.getD j gf192Zero) c)) v i a) (k-1) 1 newton
  coef.toList

/-- Recheck every extension symbol. There is a single error count for
the union of bad positions on all three lanes. -/
@[expose] def differs (ys : Array W) (p : List W) (i : Nat) : Bool :=
  decide (rsEval p (point ys.size i) ≠ ys.getD i gf192Zero)

@[expose] def near (ys : Array W) (k : Nat) (p : List W) : Bool :=
  decide (p.length = k ∧ 2 * ((List.range ys.size).filter (differs ys p)).length + k ≤ ys.size)

/-- The first k corrected *evaluations*, still on the shifted coset. -/
@[expose] def block (len k : Nat) (p : List W) : Array W :=
  Array.ofFn fun i : Fin k => rsEval p (point len i.val)

private theorem block_at (len k : Nat) (p : List W) (j : Nat) (hj : j < k) :
    (block len k p).getD j gf192Zero = rsEval p (point len j) := by
  rw [block, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact hj),
    Option.getD_some, Aurora.Prelude.arrayGetOfFn]

end Repair

/-- Return no samples on a bad shape or failed candidate. Callers must
still check agreement of the complete interleaved word with the log. -/
@[expose] def repairCoset (n rate : Nat) (ys : Array W) : Array W :=
  if n+rate ≤ 63 ∧ ys.size = 2^(n+rate) then
    let k := 2^n
    let p := Repair.interpolate ys (Repair.samples k ys)
    if Repair.near ys k p then Repair.block ys.size k p else #[]
  else #[]

namespace Repair

/-- Two candidate words each charge a bad position at most once. On their
common clean positions they must agree. The estimate permits unequal
numbers of bad positions, including errors in different lanes. -/
private theorem common_count {α : Type} (xs : List α) (a b : α → Bool) (k : Nat)
    (ha : 2 * (xs.filter a).length + k ≤ xs.length)
    (hb : 2 * (xs.filter b).length + k ≤ xs.length) :
    k ≤ (xs.filter (fun i => !(a i || b i))).length := by
  have cover (l : List α) :
      l.length ≤ (l.filter a).length + (l.filter b).length +
        (l.filter (fun i => !(a i || b i))).length := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons i l ih =>
      cases h₁ : a i <;> cases h₂ : b i <;>
        simp only [List.filter_cons, h₁, h₂, Bool.false_or, Bool.true_or, Bool.not_false,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.succ_add, Nat.add_succ]
      · exact Nat.succ_le_succ ih
      · exact Nat.succ_le_succ ih
      · exact Nat.succ_le_succ ih
      · exact Nat.succ_le_succ (Nat.le_succ_of_le ih)
  have cap : (xs.filter a).length + (xs.filter b).length + k ≤ xs.length := by
    rw [Nat.two_mul] at ha hb
    cases Nat.le_total (xs.filter a).length (xs.filter b).length with
    | inl le => exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right le _) _) hb
    | inr le => exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left le _) _) ha
  exact Nat.le_of_add_le_add_left (Nat.le_trans cap (cover xs))

private theorem positions (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.range_succ]
    refine List.nodup_append.mpr ⟨ih, List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton.mp hy]
    exact Nat.ne_of_lt (List.mem_range.mp hx)

/-- Up to and including a 2^63-symbol coset, the upper shift never wraps. -/
private theorem point_injective (len i j : Nat) (cap : len ≤ 2^63)
    (hi : i < len) (hj : j < len) (eq : point len i = point len j) : i = j := by
  have bound (a : Nat) (h : a < len) : len + a < UInt64.size :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left h _) (Nat.add_le_add cap cap)
  have e := congrArg UInt64.toNat eq
  rw [point, point, UInt64.toNat_ofNat_of_lt' (bound i hi), UInt64.toNat_ofNat_of_lt' (bound j hj)] at e
  exact Nat.add_left_cancel e

/-- Uniqueness under the exact checked degree and agreement test. No
assumption about the output of the locator or interpolation is used. -/
theorem near_unique (ys : Array W) (k : Nat) (p q : List W)
    (cap : ys.size ≤ 2^63) (hp : near ys k p = true) (hq : near ys k q = true) : p = q := by
  obtain ⟨lp,ep⟩ := of_decide_eq_true hp
  obtain ⟨lq,eq⟩ := of_decide_eq_true hq
  let good := fun i => !(differs ys p i || differs ys q i)
  let is := ((List.range ys.size).filter good).take k
  have enough : k ≤ ((List.range ys.size).filter good).length := by
    apply common_count _ (differs ys p) (differs ys q)
    · rw [List.length_range]; exact ep
    · rw [List.length_range]; exact eq
  have len : (is.map (point ys.size)).length = k :=
    (List.length_map _).trans (List.length_take_of_le enough)
  have inside (i : Nat) (hi : i ∈ is) : i < ys.size ∧ good i = true :=
    let h := List.mem_filter.mp (List.mem_of_mem_take hi)
    ⟨List.mem_range.mp h.1, h.2⟩
  apply rsEval_agreement (is.map (point ys.size)) _ _ (lp.trans len.symm) (lq.trans len.symm)
  · have nodup : is.Nodup :=
      List.Pairwise.take (List.Pairwise.filter good (positions ys.size))
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ nodup
    intro i j hi hj neq he
    exact neq (point_injective _ _ _ cap (inside i hi).1 (inside j hj).1 he)
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have clean := (inside i hi).2
    simp only [good, Bool.not_eq_true', Bool.or_eq_false_iff] at clean
    exact (Decidable.of_not_not (of_decide_eq_false clean.1)).trans
      (Decidable.of_not_not (of_decide_eq_false clean.2)).symm

end Repair

/-- Any nonempty result contains exactly the first 2^n corrected symbols
from the unique polynomial passing the degree and discrepancy check. -/
theorem repairCoset_sound (n rate : Nat) (ys : Array W)
    (ok : 0 < (repairCoset n rate ys).size) :
    n+rate ≤ 63 ∧ ys.size = 2^(n+rate) ∧ (repairCoset n rate ys).size = 2^n ∧
    ∃ p, Repair.near ys (2^n) p = true ∧
      repairCoset n rate ys = Repair.block ys.size (2^n) p ∧
      ∀ q, Repair.near ys (2^n) q = true → q = p := by
  let p := Repair.interpolate ys (Repair.samples (2^n) ys)
  have shape : n+rate ≤ 63 ∧ ys.size = 2^(n+rate) := by
    unfold repairCoset at ok
    split at ok
    · assumption
    · exact False.elim (Nat.not_lt_zero 0 ok)
  have out : repairCoset n rate ys =
      if Repair.near ys (2^n) p then Repair.block ys.size (2^n) p else #[] :=
    ite_eq_left shape
  have hp : Repair.near ys (2^n) p = true := by
    rw [out] at ok
    split at ok
    · assumption
    · exact False.elim (Nat.not_lt_zero 0 ok)
  have repaired := out.trans (ite_eq_left hp)
  have cap : ys.size ≤ 2^63 := shape.2 ▸ Nat.pow_le_pow_right (by decide) shape.1
  exact ⟨shape.1,shape.2,(congrArg Array.size repaired).trans Array.size_ofFn,p,hp,repaired,
    fun q hq => Repair.near_unique ys _ _ _ cap hq hp⟩

theorem repairCoset_exact (n rate : Nat) (ys : Array W) (p : List W)
    (ok : 0 < (repairCoset n rate ys).size) (hp : Repair.near ys (2^n) p = true) :
    repairCoset n rate ys = Repair.block ys.size (2^n) p := by
  obtain ⟨_,_,_,_,_,out,uniq⟩ := repairCoset_sound n rate ys ok
  exact out.trans (congrArg (Repair.block ys.size (2^n)) (uniq p hp).symm)

/-- Recover the original Boolean table of a nearby polynomial. It suffices
to know the MLE interpretation on the first block. Elsewhere agreement
is counted against the observed symbols, including discrepancies inside
this first block. -/
theorem repairCoset_inverse_exact (n rate : Nat) (ys : Array W) (p : List W) (f : Tab)
    (ok : 0 < (repairCoset n rate ys).size) (hp : Repair.near ys (2^n) p = true)
    (interpret : ∀ j < 2^n, rsEval p (Repair.point ys.size j) = mle (cosetPoint n rate j) f)
    (i : Nat) (hi : i < 2^n) :
    inverseCoset n rate 0 (fun j => (repairCoset n rate ys).getD j gf192Zero) i = f i := by
  apply inverseCoset_of_agreement _ _ _ _ _ _ i hi
  intro j hj
  rw [Nat.mul_zero, Nat.add_zero]
  exact (congrArg (fun arr : Array W => arr.getD j gf192Zero) (repairCoset_exact n rate ys p ok hp)).trans
    ((Repair.block_at _ _ _ _ hj).trans (interpret j hj))

namespace Repair

private def damaged : Array W := #[gf192Zero,gf192One,gf192One,gf192One]

private theorem constant_near : near damaged 1 [gf192One] = true := by decide +kernel

private theorem accepted : 0 < (repairCoset 0 2 damaged).size := by decide +kernel

private theorem constant_interpret :
    ∀ j < 2^0, rsEval [gf192One] (point damaged.size j) =
      mle (cosetPoint 0 2 j) (fun _ => gf192One) := by
  intro j hj
  have eq : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
  subst j
  change rsEval [gf192One] 4 = gf192One
  decide +kernel

private theorem synthesized_near : near damaged 1 (interpolate damaged (samples 1 damaged)) = true := by
  have h := accepted
  rw [repairCoset, ite_eq_left (by decide : 0 + 2 ≤ 63 ∧ damaged.size = 2^(0+2))] at h
  dsimp only at h
  split at h
  · assumption
  · exact False.elim (Nat.not_lt_zero 0 h)

end Repair

/-- The monomial synthesized by the locator fallback agrees with the
unique nearby candidate on a damaged coset. -/
theorem synthesized_constant :
    let ys := #[gf192Zero,gf192One,gf192One,gf192One]
    Repair.interpolate ys (Repair.samples 1 ys) = [gf192One] :=
  Repair.near_unique Repair.damaged 1 _ _ (by decide) Repair.synthesized_near Repair.constant_near

/-- The first block is erroneous. Three later evaluations determine the
constant nonzero polynomial and repair exactly the input to the inverse. -/
theorem repaired_constant :
    let ys := #[gf192Zero,gf192One,gf192One,gf192One]
    repairCoset 0 2 ys = #[gf192One] ∧
    inverseCoset 0 2 0 (fun j => (repairCoset 0 2 ys).getD j gf192Zero) 0 = gf192One ∧
    ∀ q, Repair.near ys 1 q = true → q = [gf192One] := by
  refine ⟨(repairCoset_exact 0 2 Repair.damaged _ Repair.accepted Repair.constant_near).trans ?_,
    repairCoset_inverse_exact 0 2 Repair.damaged _ _ Repair.accepted Repair.constant_near
      Repair.constant_interpret 0 (by decide),?_⟩
  · decide +kernel
  · obtain ⟨_,_,_,p,_,_,uniq⟩ := repairCoset_sound 0 2 Repair.damaged Repair.accepted
    intro q hq
    exact (uniq q hq).trans (uniq _ Repair.constant_near).symm

end Aurora.Exec.Scaled384
end
