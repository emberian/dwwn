module

public import Aurora.Prelude.Basic

set_option autoImplicit false
set_option maxRecDepth 8192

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

/-- Equality on k points with cancellable differences determines all k coefficients. -/
theorem horner_agreement_cancel (points xs ys : List R)
    (hx : xs.length = points.length) (hy : ys.length = points.length)
    (sep : points.Pairwise (fun r x => ∀ a b,
      C.mul (C.ringSub x r) a = C.mul (C.ringSub x r) b → a = b))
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
          have ex := agree x (.tail _ mem)
          rw [factor C r x a, factor C r x b, er, C.add_comm, C.add_comm (horner C r (b :: ys))] at ex
          exact hs x mem _ _ (cancel_add C _ _ _ ex)
        have he := recover C r xs ys q
        subst ys
        exact congrArg (· :: xs) (cancel_add C a b (C.mul r (horner C r xs)) er)

/-- Agreement on k pairwise unit-separated positions determines all k coefficients.
This ring version only requires inverses of domain differences. -/
theorem horner_agreement (points xs ys : List R)
    (hx : xs.length = points.length) (hy : ys.length = points.length)
    (sep : points.Pairwise (fun r x => ∃ u, C.mul u (C.ringSub x r) = C.one))
    (agree : ∀ x ∈ points, horner C x xs = horner C x ys) : xs = ys := by
  refine horner_agreement_cancel C points xs ys hx hy (sep.imp ?_) agree
  intro r x h a b hab
  obtain ⟨u,hu⟩ := h
  have e := congrArg (C.mul u) hab
  simpa only [← C.mul_assoc, hu, C.one_mul] using e

end
end Aurora.Exec.FieldsSoA
end
