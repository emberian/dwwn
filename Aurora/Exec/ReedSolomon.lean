module

public import Aurora.Exec.FieldBridge

set_option autoImplicit false

public section

namespace Aurora.Exec.FieldsSoA

open Aurora.Prelude (CommRingModel)

section
variable {R : Type} (C : CommRingModel R)

/-- Monomial coefficients in ascending degree order. -/
@[expose] def horner (x : R) : List R → R
  | [] => C.zero
  | a :: tail => C.add a (C.mul x (horner x tail))

/-- Synthetic quotient at r. The argument omits the constant coefficient. -/
@[expose] def quotient (r : R) : List R → List R
  | [] => []
  | a :: tail => horner C r (a :: tail) :: quotient r tail

private theorem quotient_length (r : R) (xs : List R) :
    (quotient C r xs).length = xs.length := by
  induction xs <;> simp_all only [quotient, List.length_cons, List.length_nil]

private theorem factor (r x : R) (a : R) (xs : List R) :
    horner C x (a :: xs) =
    C.add (horner C r (a :: xs)) (C.mul (C.ringSub x r) (horner C x (quotient C r xs))) := by
  induction xs generalizing a with
  | nil => simp only [horner, quotient, C.mul_zero, C.add_zero]
  | cons b bs ih =>
    let v := horner C r (b :: bs)
    let w := horner C x (quotient C r bs)
    let d := C.ringSub x r
    have cross : C.mul x (C.mul d w) = C.mul d (C.mul x w) := by
      rw [← C.mul_assoc, C.mul_comm x d, C.mul_assoc]
    have expand : C.add (C.mul r v) (C.mul d v) = C.mul x v := by
      rw [← C.right_distrib]
      have e : C.add r d = x := by
        unfold d CommRingModel.ringSub
        rw [C.add_comm, C.add_assoc, C.add_left_neg, C.add_zero]
      rw [e]
    rw [horner, ih b]
    change C.add a (C.mul x (C.add v (C.mul d w))) =
      C.add (C.add a (C.mul r v)) (C.mul d (C.add v (C.mul x w)))
    rw [C.left_distrib, C.left_distrib d, cross, C.add_assoc a (C.mul r v),
        ← C.add_assoc (C.mul r v), expand]

private theorem cancel_add (x y z : R) (e : C.add x z = C.add y z) : x = y := by
  have h := congrArg (fun t => C.add t (C.neg z)) e
  simpa only [C.add_assoc, C.add_right_neg, C.add_zero] using h

private theorem recover (r : R) (xs ys : List R) (e : quotient C r xs = quotient C r ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => cases e
  | cons x xs ih =>
    cases ys with
    | nil => cases e
    | cons y ys =>
      obtain ⟨hd, tl⟩ := List.cons.inj e
      have h := ih ys tl
      subst ys
      exact congrArg (· :: xs) (cancel_add C x y (C.mul r (horner C r xs)) hd)

/-- Agreement on k pairwise unit-separated positions determines all k coefficients.
This ring version only requires inverses of domain differences. -/
theorem horner_agreement (points xs ys : List R)
    (hx : xs.length = points.length) (hy : ys.length = points.length)
    (sep : points.Pairwise (fun r x => ∃ u, C.mul u (C.ringSub x r) = C.one))
    (agree : ∀ x ∈ points, horner C x xs = horner C x ys) : xs = ys := by
  induction points generalizing xs ys with
  | nil => simp only [List.length_nil, List.length_eq_zero_iff] at hx hy; rw [hx, hy]
  | cons r rs ih =>
    cases xs with
    | nil => cases hx
    | cons a xs =>
      cases ys with
      | nil => cases hy
      | cons b ys =>
        have er := agree r (.head _)
        obtain ⟨hs, ht⟩ := List.pairwise_cons.mp sep
        have q : quotient C r xs = quotient C r ys := by
          apply ih _ _ (by rw [quotient_length]; exact Nat.succ.inj hx)
            (by rw [quotient_length]; exact Nat.succ.inj hy) ht
          intro x mem
          obtain ⟨u, hu⟩ := hs x mem
          have ex := agree x (.tail _ mem)
          rw [factor C r x a, factor C r x b, er, C.add_comm, C.add_comm (horner C r (b :: ys))] at ex
          have e := congrArg (C.mul u) (cancel_add C _ _ _ ex)
          simpa only [← C.mul_assoc, hu, C.one_mul] using e
        have he := recover C r xs ys q
        subst ys
        exact congrArg (· :: xs) (cancel_add C a b (C.mul r (horner C r xs)) er)
end

@[inline, expose] def rsPoint (i : Nat) : GF192Word := ⟨UInt64.ofNat i, 0, 0⟩

theorem rsPoint_injective (i j : Nat) (hi : i < 2^64) (hj : j < 2^64)
    (h : rsPoint i = rsPoint j) : i = j := by
  have he := congrArg (fun x => x.w0.toNat) h
  simpa only [rsPoint, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using he

@[expose] def rsCoefficients (a : SoA3GF192) : List GF192Word :=
  (List.range (soa3Size a)).map (soa3Get a)

/-- Evaluate exactly 2k points, including non-power-of-two k. The separate
LCH transform accepts novel-basis coefficients on a full binary subspace. -/
@[expose] def soa3EncodeRsMonomial (a : SoA3GF192) : SoA3GF192 :=
  let xs := rsCoefficients a
  let words := Array.ofFn (fun i : Fin (2 * soa3Size a) => horner gf192RingModel (rsPoint i.val) xs)
  ⟨words.map GF192Word.w0, words.map GF192Word.w1, words.map GF192Word.w2⟩

theorem soa3EncodeRsMonomial_size (a : SoA3GF192) :
    soa3Size (soa3EncodeRsMonomial a) = 2 * soa3Size a := by
  simp [soa3Size, soa3EncodeRsMonomial]

theorem soa3EncodeRsMonomial_get (a : SoA3GF192) (i : Nat) (hi : i < 2 * soa3Size a) :
    soa3Get (soa3EncodeRsMonomial a) i = horner gf192RingModel (rsPoint i) (rsCoefficients a) := by
  simp [soa3Get, soa3EncodeRsMonomial, Array.getD, hi]

theorem rsAgreement (a b : SoA3GF192) (indices : List Nat)
    (ha : soa3Size a = indices.length) (hb : soa3Size b = indices.length)
    (range : ∀ i ∈ indices, i < 2 * indices.length)
    (units : (indices.map rsPoint).Pairwise (fun r x => ∃ u,
      gf192MulExec u (gf192AddExec x r) = gf192One))
    (eq : ∀ i ∈ indices, soa3Get (soa3EncodeRsMonomial a) i =
      soa3Get (soa3EncodeRsMonomial b) i) :
    rsCoefficients a = rsCoefficients b := by
  apply horner_agreement gf192RingModel (indices.map rsPoint) _ _
    (by simp [rsCoefficients, ha]) (by simp [rsCoefficients, hb]) units
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have hh := eq i hi
  rw [soa3EncodeRsMonomial_get _ _ (by rw [ha]; exact range i hi),
      soa3EncodeRsMonomial_get _ _ (by rw [hb]; exact range i hi)] at hh
  exact hh

end Aurora.Exec.FieldsSoA

end
