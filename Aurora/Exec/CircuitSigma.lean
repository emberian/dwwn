module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.CircuitLinear

/-!
# Linear opening constraints for the masked product

The table already contains the terminal pad triple followed by four fresh
field elements u, v, n₀, n₁. Before drawing e the prover sends two masked
coefficients. After e it sends two masked line evaluations. The verifier then
samples β and reduces all six equations to a single linear claim on the table.
The transcript exposes neither the terminal pads nor the unblinded factors.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section
namespace Aurora.Exec.Circuit384

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.Scaled
open Aurora.Proof.ProvableCircuit

structure Response where
  k0 : W
  k1 : W
  ra : W
  rb : W
  deriving DecidableEq, Inhabited, Repr

@[expose] def preResponse (w a b u v n0 n1 : W) : W × W :=
  (gf192AddExec (gf192MulExec w (gf192MulExec u v)) n0,
   gf192AddExec (gf192MulExec w (gf192AddExec (gf192MulExec u b) (gf192MulExec v a))) n1)

@[expose] def respond (w a b u v n0 n1 e : W) : Response :=
  let k := preResponse w a b u v n0 n1
  ⟨k.1,k.2,gf192AddExec u (gf192MulExec e a),gf192AddExec v (gf192MulExec e b)⟩

/-- Three blinded columns, two line responses and the weighted quadratic.
The final constant term includes the same readSeal used by the zerocheck. -/
@[expose] def residuals (m base : Nat) (a b c mask : Lin)
    (w e : W) (o : Opening W) (z : Response) : List Lin :=
  let pad := fun i => Lin.cell m (base+i)
  let q := gf192AddExec z.k0 (gf192MulExec e (gf192AddExec z.k1
    (gf192MulExec e (readSeal gf192RingModel w o))))
  let pub := gf192AddExec (gf192MulExec w (gf192MulExec z.ra z.rb)) q
  let hidden := (pad 5).add (Lin.scale e ((pad 6).add (Lin.scale e ((Lin.scale w c).add mask))))
  [ (a.add (pad 0)).add (.const o.hats.1),
    (b.add (pad 1)).add (.const o.hats.2.1),
    (c.add (pad 2)).add (.const o.hats.2.2),
    ((pad 3).add (Lin.scale e a)).add (.const z.ra),
    ((pad 4).add (Lin.scale e b)).add (.const z.rb),
    hidden.add (.const pub) ]

/-- The first residual has coefficient one. -/
@[expose] def combine (beta : W) : List Lin → Lin
  | [] => .const gf192Zero
  | x :: xs => x.add (Lin.scale beta (combine beta xs))

@[expose] def batch (m base : Nat) (a b c mask : Lin) (w e beta : W)
    (o : Opening W) (z : Response) : Lin :=
  combine beta (residuals m base a b c mask w e o z)

theorem batch_fits (m base : Nat) (a b c mask : Lin) (w e beta : W)
    (o : Opening W) (z : Response) (ha : a.Fits m) (hb : b.Fits m)
    (hc : c.Fits m) (hp : mask.Fits m) : (batch m base a b c mask w e beta o z).Fits m := by
  have fold (xs : List Lin) (hx : ∀ x ∈ xs, x.Fits m) : (combine beta xs).Fits m := by
    induction xs with
    | nil => exact Lin.Fits.const _ m
    | cons x xs ih =>
      exact (hx x (.head _)).add (Lin.Fits.scale _ (ih (fun y hy => hx y (.tail _ hy))))
  apply fold
  simp only [residuals, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  have pad (i : Nat) := Lin.Fits.cell m (base+i)
  have u (x : W) := Lin.Fits.const x m
  exact ⟨(ha.add (pad 0)).add (u _), (hb.add (pad 1)).add (u _), (hc.add (pad 2)).add (u _),
    ((pad 3).add (ha.scale e)).add (u _), ((pad 4).add (hb.scale e)).add (u _),
    ((pad 5).add (((pad 6).add (((hc.scale w).add hp).scale e)).scale e)).add (u _)⟩

section
variable {R : Type} (C : CommRingModel R)

/-- The weighted product of the two line evaluations has prescribed constant,
linear, and quadratic coefficients. -/
private theorem weighted_lines (w a b u v e : R) :
    C.mul w (C.mul (C.add u (C.mul e a)) (C.add v (C.mul e b))) =
    C.add (C.mul w (C.mul u v)) (C.mul e (C.add
      (C.mul w (C.add (C.mul u b) (C.mul v a))) (C.mul e (C.mul w (C.mul a b))))) := by
  have swap (p q x : R) : C.mul p (C.mul q x) = C.mul q (C.mul p x) := by
    rw [← C.mul_assoc, C.mul_comm p q, C.mul_assoc]
  rw [C.right_distrib, C.left_distrib u, C.left_distrib (C.mul e a),
    swap u e, C.mul_comm (C.mul e a) v, swap v e, C.mul_four_interchange e a e b,
    C.add_assoc (C.mul u v), C.mul_assoc e e, ← C.left_distrib e, ← C.left_distrib e,
    ← C.add_assoc (C.mul u b), C.left_distrib w, swap w e, C.left_distrib w, swap w e]

private theorem product_mask (w a b c mask u v n0 n1 e : R) :
    C.add (C.add n0 (C.mul e (C.add n1 (C.mul e (C.add (C.mul w c) mask)))))
      (C.mul w (C.mul (C.add u (C.mul e a)) (C.add v (C.mul e b)))) =
    C.add (C.add (C.mul w (C.mul u v)) n0)
      (C.mul e (C.add (C.add (C.mul w (C.add (C.mul u b) (C.mul v a))) n1)
        (C.mul e (C.add (C.mul w (C.add (C.mul a b) c)) mask)))) := by
  rw [weighted_lines, C.add_comm, C.add_four_interchange, ← C.left_distrib,
    C.add_four_interchange, ← C.left_distrib, ← C.add_assoc (C.mul w (C.mul a b)),
    ← C.left_distrib]
end

/-- Equation before any sampling assumption. With the two line responses
fixed, the sixth residual compares evaluations of two quadratics in e. -/
theorem product_eq (w a b c mask u v n0 n1 e : W) (p : Words W) :
    let k := preResponse w a b u v n0 n1
    let z := respond w a b u v n0 n1 e
    let expected := sealOpening gf192RingModel w mask (a,b,c) p
    gf192AddExec (gf192AddExec n0 (gf192MulExec e (gf192AddExec n1
      (gf192MulExec e (gf192AddExec (gf192MulExec w c) mask)))))
      (gf192MulExec w (gf192MulExec z.ra z.rb)) =
      gf192AddExec k.1 (gf192MulExec e (gf192AddExec k.2
        (gf192MulExec e (readSeal gf192RingModel w expected)))) := by
  dsimp only
  rw [seal_exact]
  exact product_mask gf192RingModel w a b c mask u v n0 n1 e

theorem batch_eval (m base : Nat) (a b c mask : Lin) (w e beta : W)
    (f : Tab) (fit : base+7 ≤ 2^m) :
    (batch m base a b c mask w e beta
      (sealOpening gf192RingModel w (mask.eval f) (a.eval f,b.eval f,c.eval f)
        (f base,f (base+1),f (base+2)))
      (respond w (a.eval f) (b.eval f) (f (base+3)) (f (base+4)) (f (base+5)) (f (base+6)) e)
    ).eval f = gf192Zero := by
  have hr (i : Nat) (h : i < 7) := Lin.eval_cell m (base+i) f
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left h base) fit)
  have hrange : base < 2^m := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 7)) fit
  have hz (x : W) : gf192AddExec x x = gf192Zero := gf192RingModel.add_left_neg x
  have z (x : W) : gf192MulExec x gf192Zero = gf192Zero := gf192RingModel.mul_zero x
  have right (x : W) : gf192AddExec x gf192Zero = x := gf192RingModel.add_zero x
  have proj (x : Words W) (y : W) (p : Words W) :
      (sealOpening gf192RingModel w y x p).hats =
      (gf192AddExec x.1 p.1, gf192AddExec x.2.1 p.2.1, gf192AddExec x.2.2 p.2.2) := rfl
  have ha (x y u v n0 n1 : W) : (respond w x y u v n0 n1 e).ra =
      gf192AddExec u (gf192MulExec e x) := rfl
  have hb (x y u v n0 n1 : W) : (respond w x y u v n0 n1 e).rb =
      gf192AddExec v (gf192MulExec e y) := rfl
  simp only [batch, residuals, combine, Lin.eval_add, Lin.eval_const, Lin.eval_scale,
    Lin.eval_cell m base f hrange, hr 1 (by decide), hr 2 (by decide), hr 3 (by decide),
    hr 4 (by decide), hr 5 (by decide), hr 6 (by decide), Nat.add_zero, proj, ha, hb,
    hz, z, right]
  have core := product_eq w (a.eval f) (b.eval f) (c.eval f) (mask.eval f)
    (f (base+3)) (f (base+4)) (f (base+5)) (f (base+6)) e (f base,f (base+1),f (base+2))
  dsimp only [respond] at core ⊢
  have assoc (x y z : W) : gf192AddExec x (gf192AddExec y z) =
      gf192AddExec (gf192AddExec x y) z := (gf192RingModel.add_assoc x y z).symm
  rw [assoc (gf192AddExec (f (base+5)) _), core]
  simp only [hz, z]

end Aurora.Exec.Circuit384
end
