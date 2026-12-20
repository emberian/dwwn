module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.CircuitSigma
public import Aurora.Exec.Horner
public import Aurora.Proof.Soundcalc

/-!
# Error of the two public draws in the masked opening reduction

Fix the table, opening, and masked coefficients before the line challenge.
The two responses may depend on that challenge but must be fixed before the
batching scalar. The two errors are charged for the same checked affine
form used by WHIR. The assumption on the committed table is deliberately
separate from any probability of a failed PCS opening.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section
namespace Aurora.Exec.Circuit384

open Aurora.Prelude (CommRingModel)
open Aurora.Exec.FieldsSoA Aurora.Exec.Scaled
open Aurora.Proof.ProvableCircuit
open Aurora.Proof.JaggedRound (Cancel)
open Aurora.Proof.Soundcalc (ExactRat)

private theorem horner_many {R : Type} (C : CommRingModel R) (dom : Cancel C)
    (xs ys : List R) (n : Nat) (lx : xs.length = n+1) (ly : ys.length = n+1)
    (points : List R) (nd : points.Nodup) (many : n < points.length)
    (agree : ∀ x ∈ points, horner C x xs = horner C x ys) : xs = ys := by
  have count : (points.take (n+1)).length = n+1 := by
    rw [List.length_take, Nat.min_eq_left many]
  refine horner_agreement_cancel C (points.take (n+1)) xs ys
    (lx.trans count.symm) (ly.trans count.symm)
    ((List.Pairwise.take (List.nodup_iff_pairwise_ne.mp nd)).imp ?_)
    (fun x h => agree x (List.mem_of_mem_take h))
  intro r x ne a b he
  have nz : C.ringSub x r ≠ C.zero :=
    fun h => ne ((C.neg_unique h).trans (C.neg_neg r)).symm
  exact dom _ _ _ nz ((C.mul_comm a _).trans (he.trans (C.mul_comm _ b)))

@[expose] def expectedSeal (base : Nat) (a b c mask : Lin) (w : W) (f : Tab) :=
  sealOpening gf192RingModel w (mask.eval f) (a.eval f,b.eval f,c.eval f)
    (f base,f (base+1),f (base+2))

@[expose] def residualValues (m base : Nat) (a b c mask : Lin) (w e : W)
    (o : Opening W) (z : Response) (f : Tab) : List W :=
  (residuals m base a b c mask w e o z).map (fun l => l.eval f)

@[expose] def allSix (m base : Nat) (a b c mask : Lin) (w e : W)
    (o : Opening W) (z : Response) (f : Tab) : Bool :=
  decide (residualValues m base a b c mask w e o z f = List.replicate 6 gf192Zero)

theorem batch_horner (m base : Nat) (a b c mask : Lin) (w e beta : W)
    (o : Opening W) (z : Response) (f : Tab) :
    (batch m base a b c mask w e beta o z).eval f =
      horner gf192RingModel beta (residualValues m base a b c mask w e o z f) := by
  have general (ls : List Lin) :
      (combine beta ls).eval f = horner gf192RingModel beta (ls.map fun l => l.eval f) := by
    induction ls with
    | nil => exact Lin.eval_const _ f
    | cons h t ih =>
      rw [combine, Lin.eval_add, Lin.eval_scale, ih, List.map_cons, horner]
      rfl
  exact general _

private theorem horner_zeros {R : Type} (C : CommRingModel R) (x : R) (n : Nat) :
    horner C x (List.replicate n C.zero) = C.zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, horner, ih, C.mul_zero, C.zero_add]

/-- The partial assignment, masked opening and both responses may be chosen
arbitrarily before β. This bound does not depend on the challenge e. -/
theorem batch_false_le (dom : Cancel gf192RingModel) (m base : Nat) (a b c mask : Lin)
    (w e : W) (o : Opening W) (z : Response) (f : Tab) (coins : List W) (nd : coins.Nodup) :
    (coins.filter fun beta => !(allSix m base a b c mask w e o z f) &&
      decide ((batch m base a b c mask w e beta o z).eval f = gf192Zero)).length ≤ 5 := by
  let test := fun beta => !(allSix m base a b c mask w e o z f) &&
    decide ((batch m base a b c mask w e beta o z).eval f = gf192Zero)
  have checks (x : W) (h : x ∈ coins.filter test) :=
    Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2
  apply Nat.le_of_not_lt
  intro many
  have eq := horner_many gf192RingModel dom (residualValues m base a b c mask w e o z f)
    (List.replicate 6 gf192Zero) 5 rfl rfl _ (nd.filter test) many (fun x h =>
      (batch_horner m base a b c mask w e x o z f).symm.trans
        ((of_decide_eq_true (checks x h).2).trans (horner_zeros gf192RingModel x 6).symm))
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (Nat.lt_trans (by decide : 0 < 5) many))
  exact (Bool.not_eq_true _ |>.mpr ((Bool.not_eq_true' _).mp (checks x hx).1)) (decide_eq_true eq)

private theorem add_zero_eq (x y : W) (h : gf192AddExec x y = gf192Zero) : x = y :=
  gf192RingModel.neg_unique h

private theorem horner_three (x a b c : W) :
    horner gf192RingModel x [a,b,c] =
      gf192AddExec a (gf192MulExec x (gf192AddExec b (gf192MulExec x c))) := by
  rw [horner, horner, horner, horner, gf192RingModel.mul_zero, gf192RingModel.add_zero]
  rfl

/-- If all six equations hold, the claimed hats are the actual masked
columns and the line response pins a point of the committed quadratic. -/
theorem allSix_sound (m base : Nat) (a b c mask : Lin) (w e : W) (o : Opening W)
    (z : Response) (f : Tab) (fit : base + 7 ≤ 2^m)
    (pass : allSix m base a b c mask w e o z f = true) :
    let expected := expectedSeal base a b c mask w f
    let k := preResponse w (a.eval f) (b.eval f) (f (base+3)) (f (base+4)) (f (base+5)) (f (base+6))
    o.hats = expected.hats ∧
      horner gf192RingModel e [z.k0,z.k1,readSeal gf192RingModel w o] =
        horner gf192RingModel e [k.1,k.2,readSeal gf192RingModel w expected] := by
  have hr (i : Nat) (h : i < 7) := Lin.eval_cell m (base+i) f
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left h base) fit)
  have rows := of_decide_eq_true pass
  simp only [residualValues, residuals, List.map_cons, List.map_nil,
    List.replicate_succ, List.replicate_zero, List.cons.injEq, and_true,
    Lin.eval_add, Lin.eval_scale, Lin.eval_const, hr 0 (by decide), hr 1 (by decide),
    hr 2 (by decide), hr 3 (by decide), hr 4 (by decide), hr 5 (by decide), hr 6 (by decide)] at rows
  obtain ⟨ha,hb,hc,hu,hv,hp⟩ := rows
  intro expected k
  constructor
  · exact Prod.ext (add_zero_eq _ _ ha).symm (Prod.ext (add_zero_eq _ _ hb).symm
      (add_zero_eq _ _ hc).symm)
  · have assoc (x y z : W) : gf192AddExec x (gf192AddExec y z) =
      gf192AddExec (gf192AddExec x y) z := (gf192RingModel.add_assoc x y z).symm
    rw [← add_zero_eq _ _ hu, ← add_zero_eq _ _ hv, assoc] at hp
    rw [horner_three, horner_three]
    exact (add_zero_eq _ _ hp).symm.trans
      (product_eq w (a.eval f) (b.eval f) (c.eval f) (mask.eval f)
        (f (base+3)) (f (base+4)) (f (base+5)) (f (base+6)) e (f base, f (base+1), f (base+2)))

/-- Responses are allowed to depend on e. Both masked coefficients,
including the one multiplying e, are fixed beforehand. -/
@[expose] def answered (k0 k1 : W) (answer : W → W × W) (e : W) : Response :=
  let r := answer e
  ⟨k0, k1, r.1, r.2⟩

theorem response_false_le (dom : Cancel gf192RingModel) (m base : Nat)
    (a b c mask : Lin) (w : W) (o : Opening W) (k0 k1 : W) (answer : W → W × W)
    (f : Tab) (fit : base + 7 ≤ 2^m) (coins : List W) (nd : coins.Nodup) :
    (coins.filter fun e => decide (o ≠ expectedSeal base a b c mask w f) &&
      allSix m base a b c mask w e o (answered k0 k1 answer e) f).length ≤ 2 := by
  let expected := expectedSeal base a b c mask w f
  let k := preResponse w (a.eval f) (b.eval f) (f (base+3)) (f (base+4)) (f (base+5)) (f (base+6))
  let test := fun e => decide (o ≠ expected) &&
    allSix m base a b c mask w e o (answered k0 k1 answer e) f
  have checks (x : W) (h : x ∈ coins.filter test) :=
    Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2
  have holds (x : W) (h : x ∈ coins.filter test) :=
    allSix_sound m base a b c mask w x o (answered k0 k1 answer x) f fit (checks x h).2
  apply Nat.le_of_not_lt
  intro many
  have eq := horner_many gf192RingModel dom [k0,k1,readSeal gf192RingModel w o]
    [k.1,k.2,readSeal gf192RingModel w expected] 2 rfl rfl _ (nd.filter test)
    many (fun x h => (holds x h).2)
  have read := (List.cons.inj (List.cons.inj (List.cons.inj eq).2).2).1
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _
    (List.ne_nil_of_length_pos (Nat.lt_trans (by decide : 0 < 2) many))
  exact (of_decide_eq_true (checks x hx).1)
    (readSeal_injective gf192RingModel w _ _ (holds x hx).1 read)

/-- Uniform, independent draws from any duplicate-free finite alphabet.
At most 7/|coins| of pairs open a false terminal claim even for an adaptive
response. No hypothesis on the honestly computed messages is used. -/
theorem sigma_false_le (dom : Cancel gf192RingModel) (m base : Nat)
    (a b c mask : Lin) (w : W) (o : Opening W) (k0 k1 : W) (answer : W → W × W)
    (f : Tab) (fit : base + 7 ≤ 2^m) (coins : List W) (nd : coins.Nodup) :
    (coins.flatMap fun e => coins.filter fun beta =>
      decide (o ≠ expectedSeal base a b c mask w f) &&
      decide ((batch m base a b c mask w e beta o (answered k0 k1 answer e)).eval f = gf192Zero)
    ).length * coins.length ≤ 7 * (coins.length * coins.length) := by
  let wrong := decide (o ≠ expectedSeal base a b c mask w f)
  let bad := fun e => wrong && allSix m base a b c mask w e o (answered k0 k1 answer e) f
  refine conditional_count_rows coins coins bad _ _ 2 5
    (Nat.mul_le_mul_right _ (response_false_le dom m base a b c mask w o k0 k1 answer f fit coins nd)) ?_
  intro e _ clean
  apply Nat.mul_le_mul_right
  refine Nat.le_trans ?_ (batch_false_le dom m base a b c mask w e o (answered k0 k1 answer e) f coins nd)
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro beta _ ok
  obtain ⟨wrongNow,passes⟩ := Bool.and_eq_true_iff.mp ok
  change wrong = true at wrongNow
  dsimp only [bad] at clean
  rw [wrongNow, Bool.true_and] at clean
  exact Bool.and_eq_true_iff.mpr ⟨(Bool.not_eq_true' _).mpr clean,passes⟩

/-- Exact two-draw mass on the Cartesian square of the challenge alphabet.
The event observes the first coordinate before the second. -/
@[expose] def sigmaMass (coins : List W) (pos : 0 < coins.length)
    (event : W → W → Bool) : ExactRat :=
  ⟨countPairs coins coins event,
    coins.length * coins.length, Nat.mul_pos pos pos⟩

/-- The line and batching error charged at the terminal reduction, expressed
in the same probability units as the circuit and opening budgets. -/
theorem sigma_false_probability (dom : Cancel gf192RingModel) (m base : Nat)
    (a b c mask : Lin) (w : W) (o : Opening W) (k0 k1 : W) (answer : W → W × W)
    (f : Tab) (fit : base + 7 ≤ 2^m) (coins : List W) (nd : coins.Nodup)
    (pos : 0 < coins.length) :
    (sigmaMass coins pos fun e beta =>
      decide (o ≠ expectedSeal base a b c mask w f) &&
      decide ((batch m base a b c mask w e beta o (answered k0 k1 answer e)).eval f = gf192Zero)
    ).le (ExactRat.mkPos 7 coins.length pos) :=
  sigma_false_le dom m base a b c mask w o k0 k1 answer f fit coins nd

end Aurora.Exec.Circuit384
end
