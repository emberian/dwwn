module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.CircuitLinear

set_option autoImplicit false

public section
namespace Aurora.Exec.Circuit384

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.Scaled
open Aurora.Proof.ProvableCircuit
open Aurora.Proof.FoldCore (evalCubic reconstructG1)

/-- The pad bank follows the n private wires, in cubic message order.
The terminal triple is immediately before the four product masks. -/
@[expose] def pads (n d : Nat) (f : Tab) : Pads W :=
  let triple := fun i => (f (n+3*i), f (n+3*i+1), f (n+3*i+2))
  ⟨triple, triple d⟩

private theorem collect_high {R : Type} (C : CommRingModel R)
    (b c x y z : R) :
    C.add (C.mul (C.add b c) x) (C.add (C.mul b y) (C.mul c z)) =
      C.add (C.mul (C.add x y) b) (C.mul (C.add x z) c) := by
  rw [C.right_distrib, C.add_four_interchange, ← C.left_distrib b,
    ← C.left_distrib c, C.mul_comm b, C.mul_comm c]

/-- The coefficient of the previous claim is x. The other three coefficients
apply to the constant, quadratic and cubic pad words in order. -/
private theorem decode_binary {R : Type} (C : CommRingModel R)
    (neg : ∀ y, C.neg y = y) (s a b c x : R) :
    decode C s (a,b,c) x =
      C.add (C.mul x s) (C.add a
        (C.add (C.mul (C.add x (C.mul x x)) b)
               (C.mul (C.add x (C.mul (C.mul x x) x)) c))) := by
  have h : C.add a a = C.zero := (congrArg (C.add a) (neg a).symm).trans (C.add_right_neg a)
  dsimp only [decode, reconstructG1, evalCubic]
  rw [h, C.zero_add, neg, C.right_distrib, C.add_assoc (C.mul s x),
    collect_high, C.mul_comm s, ← C.add_assoc, C.add_comm a, C.add_assoc]

private theorem cells_fit (m n i d : Nat) (h : i < d) (fit : n + 3*d + 7 ≤ 2^m) :
    n+3*i+2 < 2^m := by
  have hi : n + 3 * (i+1) ≤ n + 3*d := Nat.add_le_add_left (Nat.mul_le_mul_left 3 h) n
  rw [Nat.mul_succ, ← Nat.add_assoc] at hi
  exact Nat.le_trans hi (Nat.le_trans (Nat.le_add_right _ 7) fit)

/-- One cubic pad contribution, expressed solely in public coefficients
and addresses in the committed table. -/
@[expose] def padBlock (m base : Nat) (x : W) : Lin :=
  let x2 := gf192MulExec x x
  Lin.add (Lin.cell m base)
    (Lin.add (Lin.scale (gf192AddExec x x2) (Lin.cell m (base+1)))
      (Lin.scale (gf192AddExec x (gf192MulExec x2 x)) (Lin.cell m (base+2))))

/-- Traverse challenges in reverse, carrying the product of later challenges.
The new terms are prepended to a shared tail, so each pad is scaled just once. -/
@[expose] def padFoldRev (m n : Nat) : Nat → List W → W → Lin → Lin
  | _, [], _, acc => acc
  | count, x :: xs, k, acc =>
    let i := count - 1
    let part := Lin.scale k (padBlock m (n+3*i) x)
    padFoldRev m n i xs (gf192MulExec k x) (part.add acc)

/-- WHIR linear form for the zerocheck's running mask claim. -/
@[expose] def linearPadClaim (m n : Nat) (xs : List W) : Lin :=
  padFoldRev m n xs.length xs.reverse gf192One (.const gf192Zero)

theorem linearPadClaim_fits (m n : Nat) (xs : List W) :
    (linearPadClaim m n xs).Fits m := by
  have h (ys : List W) (count : Nat) (k : W) (acc : Lin) (ha : acc.Fits m) :
      (padFoldRev m n count ys k acc).Fits m := by
    induction ys generalizing count k acc with
    | nil => exact ha
    | cons x ys ih =>
      rw [padFoldRev]
      exact ih _ _ _ (Lin.Fits.add (Lin.Fits.scale _ (Lin.Fits.add (Lin.Fits.cell _ _)
        (Lin.Fits.add (Lin.Fits.scale _ (Lin.Fits.cell _ _))
          (Lin.Fits.scale _ (Lin.Fits.cell _ _))))) ha)
  exact h _ _ _ _ (Lin.Fits.const _ m)

private theorem block_eval (m n i d : Nat) (f : Tab) (s x : W) (lt : i < d)
    (fit : n+3*d+7 ≤ 2^m) :
    decode gf192RingModel s ((pads n d f).round i) x =
      gf192AddExec (gf192MulExec x s) ((padBlock m (n+3*i) x).eval f) := by
  have h₂ := cells_fit m n i d lt fit
  have h₁ := Nat.lt_of_succ_lt h₂
  have h₀ := Nat.lt_of_succ_lt h₁
  simp only [padBlock, Lin.eval_add, Lin.eval_scale, Lin.eval_cell _ _ _ h₀,
    Lin.eval_cell _ _ _ h₁, Lin.eval_cell _ _ _ h₂]
  exact decode_binary gf192RingModel (fun _ => rfl) s _ _ _ x

private theorem foldRev_eval (m n d : Nat) (f : Tab) (fit : n+3*d+7 ≤ 2^m)
    (xs : List W) (k : W) (acc : Lin) (len : xs.length ≤ d) :
    (padFoldRev m n xs.length xs k acc).eval f =
      gf192AddExec (gf192MulExec k (padClaim gf192RingModel (pads n d f) xs.reverse))
        (acc.eval f) := by
  induction xs generalizing k acc with
  | nil =>
    let C := gf192RingModel
    change acc.eval f = C.add (C.mul k C.zero) (acc.eval f)
    rw [C.mul_zero, C.zero_add]
  | cons x xs ih =>
    have lt : xs.length < d := len
    rw [List.length_cons, padFoldRev, Nat.add_sub_cancel, List.reverse_cons,
      pad_next, List.length_reverse, block_eval m n xs.length d f _ x lt fit]
    dsimp only
    rw [ih _ _ (Nat.le_of_lt lt), Lin.eval_add, Lin.eval_scale]
    let C := gf192RingModel
    let s := padClaim C (pads n d f) xs.reverse
    let u := (padBlock m (n+3*xs.length) x).eval f
    let v := acc.eval f
    change C.add (C.mul (C.mul k x) s) (C.add (C.mul k u) v) =
      C.add (C.mul k (C.add (C.mul x s) u)) v
    rw [C.left_distrib, C.add_assoc, C.mul_assoc]

theorem linearPadClaim_eval (m n d : Nat) (f : Tab) (xs : List W)
    (hlen : xs.length = d) (fit : n+3*d+7 ≤ 2^m) :
    (linearPadClaim m n xs).eval f = padClaim gf192RingModel (pads n d f) xs := by
  have h := foldRev_eval m n d f fit xs.reverse gf192One (.const gf192Zero)
    (Nat.le_of_eq (List.length_reverse.trans hlen))
  rw [List.length_reverse, List.reverse_reverse, Lin.eval_const] at h
  exact h.trans ((gf192RingModel.add_zero _).trans (gf192RingModel.one_mul _))

/-- One weighted evaluation per pad word. No prefix is re-encoded as a
separate polynomial. -/
theorem linearPadClaim_size (m n : Nat) (xs : List W) :
    (linearPadClaim m n xs).terms.length = 3*xs.length := by
  have h (ys : List W) (count : Nat) (k : W) (acc : Lin) :
      (padFoldRev m n count ys k acc).terms.length = 3*ys.length + acc.terms.length := by
    induction ys generalizing count k acc with
    | nil => simp only [padFoldRev, List.length_nil, Nat.mul_zero, Nat.zero_add]
    | cons x ys ih =>
      rw [padFoldRev]
      dsimp only
      rw [ih, Lin.add, List.length_append, List.length_cons, Nat.mul_succ, Nat.add_assoc]
      rfl
  rw [linearPadClaim, h, List.length_reverse]
  rfl

/-- At x = 0 only the constant word survives. At the next challenge x = 1
the claim is shifted by that round's constant word. This reaches the exact
table capacity including the terminal and product masks. -/
theorem linearPadClaim_two_rounds (f : Tab) :
    (linearPadClaim 4 3 [gf192Zero,gf192One]).eval f = gf192AddExec (f 3) (f 6) := by
  have endpoints {R : Type} (C : CommRingModel R) (neg : ∀ y, C.neg y = y)
      (a b : Words R) :
      decode C (decode C C.zero a C.zero) b C.one = C.add a.1 b.1 := by
    have zero (s : R) (u : Words R) : decode C s u C.zero = u.1 :=
      Aurora.Proof.FoldCore.evalCubic_zero C _ _ _ _
    have sum := decode_sum C a.1 b
    rw [zero] at sum
    have cancel := (congrArg (C.add b.1) (neg b.1).symm).trans (C.add_right_neg _)
    rw [zero, C.add_comm a.1]
    exact ((congrArg (C.add b.1) sum.symm).trans
      ((C.add_assoc _ _ _).symm.trans
        ((congrArg (fun t => C.add t _) cancel).trans (C.zero_add _)))).symm
  rw [linearPadClaim_eval 4 3 2 f _ rfl (by decide)]
  exact endpoints gf192RingModel (fun _ => rfl) ((pads 3 2 f).round 0) ((pads 3 2 f).round 1)

end Aurora.Exec.Circuit384

end
