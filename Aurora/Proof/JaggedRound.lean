module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.FoldCore
public import Aurora.Proof.JaggedLayout
public import Aurora.Proof.PresSquares.Adaptive

/-!
# Jagged product sumcheck

Hemo et al., ePrint 2025/917, Lemma 2.3 and Theorem 1.4. A round message
contains the constant and quadratic coefficients. The receiver recovers the
linear coefficient from its current claim, including in characteristic two.
The error bound counts whole challenge tapes for an adaptive sender.
-/

public section

namespace Aurora.Proof.JaggedRound

open Aurora.Proof.MBP Aurora.Proof.FoldCore Aurora.Proof.JaggedLayout
open Aurora.Proof.PresSquares Aurora.Proof.BridgeCut

universe u

variable {R : Type} (C : CommRingModel R)

/-- The only extra algebraic law needed for the root bound. -/
@[expose] def Cancel : Prop :=
  ∀ a b c : R, c ≠ C.zero → C.mul a c = C.mul b c → a = b

theorem cancel_int : Cancel intRingModel :=
  fun _ _ _ h e => Int.eq_of_mul_eq_mul_right h e

theorem cancel_gf2 : Cancel gf2RingModel := by
  intro a b c hc h
  cases c
  · exact False.elim (hc rfl)
  · exact (gf2RingModel.mul_one a).symm.trans (h.trans (gf2RingModel.mul_one b))

/-- Polynomial functions in Horner form. Allows leading zeros and every
coefficient in the ring, with no division or monicity requirement. -/
@[expose] def DegreeAtMost : Nat → (R → R) → Prop
  | 0, p => ∀ x y, p x = p y
  | d + 1, p => ∃ a : R, ∃ q : R → R, DegreeAtMost d q ∧
      ∀ x, p x = C.add a (C.mul (q x) x)

theorem degree_zero_witness : DegreeAtMost gf2RingModel 0 (fun _ => true) :=
  fun _ _ => rfl

private theorem shift (a x y : R) :
    C.mul a x = C.add (C.mul a y) (C.mul a (C.ringSub x y)) := by
  rw [← C.left_distrib, Aurora.Prelude.CommRingModel.ringSub, C.add_comm x,
      ← C.add_assoc, C.add_right_neg, C.zero_add]

/-- Synthetic division by a monic linear polynomial at an arbitrary point. -/
private theorem recenter {d : Nat} {p : R → R}
    (hp : DegreeAtMost C (d + 1) p) (y : R) :
    ∃ q : R → R, DegreeAtMost C d q ∧
      ∀ x, p x = C.add (p y) (C.mul (q x) (C.ringSub x y)) := by
  induction d generalizing p with
  | zero =>
    obtain ⟨a, q, hq, h⟩ := hp
    refine ⟨q, hq, ?_⟩
    intro x
    rw [h x, h y, C.add_assoc, ← hq x y, shift C (q x) x y]
  | succ d ih =>
    obtain ⟨a, q, hq, h⟩ := hp
    obtain ⟨t, ht, htq⟩ := ih hq
    refine ⟨fun x => C.add (q y) (C.mul (t x) x), ⟨q y, t, ht, fun _ => rfl⟩, ?_⟩
    intro x
    dsimp only
    rw [h x, h y, C.add_assoc, htq x, C.right_distrib, C.right_distrib,
        ← C.add_assoc (C.mul (q y) y), ← shift, C.mul_assoc, C.mul_assoc,
        C.mul_comm (C.ringSub x y) x]

private theorem sub_ne {x y : R} (ne : x ≠ y) : C.ringSub x y ≠ C.zero := by
  intro h
  exact ne ((C.neg_unique h).trans (C.neg_neg y))

private theorem cancel_add {a b c : R} (h : C.add a b = C.add a c) : b = c := by
  have eq := congrArg (C.add (C.neg a)) h
  rwa [← C.add_assoc, ← C.add_assoc, C.add_left_neg, C.zero_add, C.zero_add] at eq

/-- Distinct polynomial functions of degree at most d agree on at most d
distinct points. The induction removes one agreement by synthetic division. -/
theorem agreement_le (dom : Cancel C) {d : Nat} {p q : R → R}
    (hp : DegreeAtMost C d p) (hq : DegreeAtMost C d q) (ne : p ≠ q)
    (xs : List R) (nd : xs.Nodup) (agree : ∀ x ∈ xs, p x = q x) :
    xs.length ≤ d := by
  induction d generalizing p q xs with
  | zero =>
    cases xs with
    | nil => exact Nat.le_refl _
    | cons x xs =>
      exact False.elim (ne (funext fun y =>
        (hp y x).trans ((agree x List.mem_cons_self).trans (hq x y))))
  | succ d ih =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons x xs =>
      have hx := agree x List.mem_cons_self
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
      obtain ⟨a, ha, pa⟩ := recenter C hp x
      obtain ⟨b, hb, qb⟩ := recenter C hq x
      refine Nat.succ_le_succ (ih ha hb ?_ xs tail ?_)
      · intro e
        apply ne
        funext y
        rw [pa y, qb y, hx, e]
      · intro y hy
        have eq := agree y (List.mem_cons_of_mem _ hy)
        rw [pa y, qb y, hx] at eq
        exact dom _ _ _ (sub_ne C (fun e : y = x => fresh (e ▸ hy))) (cancel_add C eq)

theorem deg_three (a b c d : R) :
    DegreeAtMost C 3 (evalCubic C a b c d) := by
  refine ⟨a, fun x => C.add b (C.mul (C.add c (C.mul d x)) x),
    ⟨b, fun x => C.add c (C.mul d x), ⟨c, fun _ => d, fun _ _ => rfl,
      fun _ => rfl⟩, fun _ => rfl⟩, ?_⟩
  intro x
  simp only [evalCubic, C.right_distrib, C.mul_assoc]

private theorem deg_two (a b c : R) :
    DegreeAtMost C 2 (evalCubic C a b c C.zero) := by
  refine ⟨a, fun x => C.add b (C.mul c x), ⟨b, fun _ => c, fun _ _ => rfl,
    fun _ => rfl⟩, ?_⟩
  intro x
  simp only [evalCubic, C.right_distrib, C.mul_assoc, C.zero_mul, C.add_zero]

private theorem decoded_agreement_le (dom : Cancel C) {d : Nat}
    (s a c e : R) {q : R → R}
    (hp : DegreeAtMost C d (evalCubic C a (reconstructG1 C s a c e) c e))
    (hq : DegreeAtMost C d q) (wrong : C.add (q C.zero) (q C.one) ≠ s)
    (xs : List R) (nd : xs.Nodup)
    (agree : ∀ x ∈ xs, evalCubic C a (reconstructG1 C s a c e) c e x = q x) :
    xs.length ≤ d := by
  apply agreement_le C dom hp hq _ xs nd agree
  intro eq
  apply wrong
  rw [← eq]
  exact gruen_omit_g1_reconstruct_exact C s a c e

/-- Any Gruen-coded cubic and any true cubic with a different Boolean sum. -/
theorem cubic_false_step [DecidableEq R] (dom : Cancel C) (s a c e : R)
    (q : R → R) (hq : DegreeAtMost C 3 q)
    (wrong : C.add (q C.zero) (q C.one) ≠ s)
    (coins : List R) (nd : coins.Nodup) :
    (coins.filter fun x =>
      decide (evalCubic C a (reconstructG1 C s a c e) c e x = q x)).length ≤ 3 :=
  decoded_agreement_le C dom s a c e (deg_three C a _ c e) hq wrong _
    (nd.filter _) (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)


/-! ## Actual round on two multilinear tables -/

abbrev Table (R : Type) (m : Nat) := (Fin m → Bool) → R
abbrev Transcript (R : Type) := List ((R × R) × R)

variable {m : Nat}

/-- Bind the low bit by interpolation on {0,1}. -/
@[expose] def bindFirst (f : Table R (m + 1)) (x : R) : Table R m :=
  fun y => C.add (C.mul (C.eq1 x false) (f (consFin false y)))
    (C.mul (C.eq1 x true) (f (consFin true y)))

theorem bind_zero (f : Table R (m + 1)) :
    bindFirst C f C.zero = fun y => f (consFin false y) := by
  funext y
  simp only [bindFirst, Aurora.Prelude.CommRingModel.eq1, C.neg_zero, C.add_zero,
    C.one_mul, C.zero_mul]

theorem bind_one (f : Table R (m + 1)) :
    bindFirst C f C.one = fun y => f (consFin true y) := by
  funext y
  simp only [bindFirst, Aurora.Prelude.CommRingModel.eq1, C.add_right_neg, C.one_mul,
    C.zero_mul, C.zero_add]

theorem cube_add {F : Type u} (C : CommRingModel F) (f g : (Fin m → Bool) → F) :
    cubeSum1 C (fun y => C.add (f y) (g y)) = C.add (cubeSum1 C f) (cubeSum1 C g) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [cubeSum1, ih]
    exact C.add_four_interchange _ _ _ _

theorem cube_mul (f : Table R m) (a : R) :
    cubeSum1 C (fun y => C.mul (f y) a) = C.mul (cubeSum1 C f) a := by
  rw [C.mul_comm (cubeSum1 C f), mul_cubeSum1]
  exact congrArg (cubeSum1 C) (funext fun _ => C.mul_comm _ _)

theorem mle_bindFirst (f : Table R (m + 1)) (x : R) (r : Fin m → R) :
    mle C (bindFirst C f x) r = mle C f (consFin x r) := by
  rw [mle_eq_cubeSum1, mle_eq_cubeSum1, cubeSum1]
  simp only [bindFirst, C.left_distrib, cube_add, eqBasis, headFin, consFin]
  congr 1 <;> apply congrArg (cubeSum1 C) <;> funext y <;>
    rw [← C.mul_assoc, C.mul_comm (eqBasis C r y)] <;> rfl

/-- The product on the current cube and the product after one partial evaluation. -/
@[expose] def productSum (f g : Table R m) : R :=
  cubeSum1 C (fun y => C.mul (f y) (g y))

@[expose] def trueRound (f g : Table R (m + 1)) (x : R) : R :=
  productSum C (bindFirst C f x) (bindFirst C g x)

theorem trueRound_sum (f g : Table R (m + 1)) :
    C.add (trueRound C f g C.zero) (trueRound C f g C.one) = productSum C f g := by
  rw [trueRound, trueRound, bind_zero, bind_zero, bind_one, bind_one]
  rfl

@[expose] def slope (f : Table R (m + 1)) : Table R m :=
  fun y => C.ringSub (f (consFin true y)) (f (consFin false y))

theorem affine_pair {F : Type u} (C : CommRingModel F) (lo hi x : F) :
    C.add (C.mul (C.eq1 x false) lo) (C.mul (C.eq1 x true) hi) =
      C.add lo (C.mul (C.ringSub hi lo) x) := by
  dsimp only [Aurora.Prelude.CommRingModel.eq1, Aurora.Prelude.CommRingModel.ringSub]
  rw [C.right_distrib, C.one_mul, C.ringMul_neg_left, C.add_assoc,
    C.right_distrib, C.ringMul_neg_left, C.mul_comm x, C.mul_comm x, C.add_comm (C.neg _)]

theorem affine (f : Table R (m + 1)) (x : R) (y : Fin m → Bool) :
    bindFirst C f x y = C.add (f (consFin false y)) (C.mul (slope C f y) x) :=
  affine_pair C _ _ _

/-- Bind the low bit in adjacent pairs. The caller selects the output length,
so a live prefix can omit trailing zero pairs and end with an unpaired row. -/
@[expose] def bindPairs {F : Type u} (C : CommRingModel F) (n : Nat) (a : Array F) (x : F) :
    Array F :=
  Array.ofFn fun i : Fin n =>
    let lo := a.getD (2*i.val) C.zero
    C.add lo (C.mul (C.ringSub (a.getD (2*i.val+1) C.zero) lo) x)

theorem bindPairs_get {F : Type u} (C : CommRingModel F) (n : Nat) (a : Array F)
    (x : F) (i : Nat) (hi : i < n) :
    (bindPairs C n a x).getD i C.zero =
      C.add (a.getD (2*i) C.zero)
        (C.mul (C.ringSub (a.getD (2*i+1) C.zero) (a.getD (2*i) C.zero)) x) := by
  simp only [bindPairs, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hi,
    ↓reduceDIte, Option.getD_some]

theorem product_affine (a b c d x : R) :
    C.mul (C.add a (C.mul b x)) (C.add c (C.mul d x)) =
      C.add (C.mul a c) (C.add (C.mul (C.add (C.mul a d) (C.mul b c)) x)
        (C.mul (C.mul b d) (C.mul x x))) := by
  rw [C.right_distrib, C.left_distrib, C.left_distrib, C.mul_four_interchange b x d x,
    ← C.mul_assoc a d, C.mul_assoc b x, C.mul_comm x c, ← C.mul_assoc b c,
    C.right_distrib, C.add_assoc, C.add_assoc]

/-- The honest prover needs only the constant and leading coefficients. -/
@[expose] def honestRound (f g : Table R (m + 1)) : R × R :=
  (trueRound C f g C.zero, productSum C (slope C f) (slope C g))

private theorem trueRound_coeffs (f g : Table R (m + 1)) :
    ∃ b, trueRound C f g = evalCubic C (honestRound C f g).1 b
      (honestRound C f g).2 C.zero := by
  refine ⟨cubeSum1 C (fun y => C.add (C.mul (f (consFin false y)) (slope C g y))
    (C.mul (slope C f y) (g (consFin false y)))), ?_⟩
  funext x
  dsimp only [honestRound, trueRound, productSum, evalCubic]
  rw [bind_zero, bind_zero]
  simp only [affine, product_affine, cube_add, cube_mul, C.zero_mul, C.add_zero]

/-- Receiver for the two-word message. Its Boolean sum equals s by construction. -/
@[expose] def decoded (s : R) (msg : R × R) : R → R :=
  evalCubic C msg.1 (reconstructG1 C s msg.1 msg.2 C.zero) msg.2 C.zero

theorem decoded_honest (f g : Table R (m + 1)) :
    decoded C (productSum C f g) (honestRound C f g) = trueRound C f g := by
  obtain ⟨b, eq⟩ := trueRound_coeffs C f g
  have h := trueRound_sum C f g
  rw [eq] at h
  rw [decoded, gruen_reconstructG1_unique C _ _ b _ _ h, eq]

private theorem bad_round (dom : Cancel C) (s : R) (msg : R × R)
    (f g : Table R (m + 1)) (wrong : productSum C f g ≠ s)
    (xs : List R) (nd : xs.Nodup)
    (agree : ∀ x ∈ xs, decoded C s msg x = trueRound C f g x) :
    xs.length ≤ 2 := by
  apply decoded_agreement_le C dom s msg.1 msg.2 C.zero (deg_two C _ _ _) _ _ xs nd agree
  · obtain ⟨b, eq⟩ := trueRound_coeffs C f g
    rw [eq]
    exact deg_two C _ _ _
  · rw [trueRound_sum]
    exact wrong

/-- False product claim at any stage of the jagged sumcheck. -/
theorem jaggedPcs_round_bad_challenges_le [DecidableEq R] (dom : Cancel C)
    (s : R) (msg : R × R) (f g : Table R (m + 1)) (wrong : productSum C f g ≠ s)
    (coins : List R) (nd : coins.Nodup) :
    (coins.filter fun x => decide (decoded C s msg x = trueRound C f g x)).length ≤ 2 :=
  bad_round C dom s msg f g wrong _ (nd.filter _)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

/-! ## Prefix semantics and adaptive challenge tapes -/

/-- The receiver has no access to the packed table. -/
@[expose] def claim (s : R) (p : Transcript R) : R :=
  p.foldl (fun v mc => decoded C v mc.1 mc.2) s

@[expose] def point (p : Transcript R) : Fin m → R :=
  let rounds := p.toArray
  fun i => (rounds[i.val]?.getD ((C.zero, C.zero), C.zero)).2

/-- Test a proposed packed-table evaluation against the public weight evaluator. -/
@[expose] def checkProduct [DecidableEq R] (s : R) (fast : (Fin m → R) → R)
    (p : Transcript R) (a : R) : Bool :=
  decide (p.length = m ∧ C.mul a (fast (point C p)) = claim C s p)

/-- Ground truth after a prefix, computed independently of all sender messages. -/
@[expose] def residual : {n : Nat} → Table R n → Table R n → Transcript R → R
  | _, f, g, [] => productSum C f g
  | 0, f, g, _ :: _ => productSum C f g
  | _ + 1, f, g, mc :: p => residual (bindFirst C f mc.2) (bindFirst C g mc.2) p

theorem residual_final (f g : Table R m) (p : Transcript R) (len : p.length = m) :
    residual C f g p = C.mul (mle C f (point C p)) (mle C g (point C p)) := by
  induction m generalizing p with
  | zero =>
    have hp : p = [] := List.length_eq_zero_iff.mp len
    rw [hp, residual, mle_eq_cubeSum1, mle_eq_cubeSum1, productSum, cubeSum1,
      cubeSum1, cubeSum1, eqBasis, C.one_mul, C.one_mul]
  | succ n ih =>
    cases p with
    | nil => cases len
    | cons mc p =>
      have hp : point C (m := n + 1) (mc :: p) = consFin mc.2 (point C p) := by
        funext ⟨i, _⟩
        simp only [point, List.getElem?_toArray]
        cases i <;> rfl
      rw [residual, ih _ _ p (Nat.succ.inj len), hp, mle_bindFirst, mle_bindFirst]

theorem claim_append (s : R) (p : Transcript R) (msg : R × R) (x : R) :
    claim C s (p ++ [(msg, x)]) = decoded C (claim C s p) msg x := by
  rw [claim, claim, List.foldl_append]
  rfl

private theorem bad_prefix (dom : Cancel C) (s : R) (msg : R × R)
    (f g : Table R m) (p : Transcript R) (lt : p.length < m)
    (wrong : residual C f g p ≠ s) (xs : List R) (nd : xs.Nodup)
    (agree : ∀ x ∈ xs, decoded C s msg x = residual C f g (p ++ [(msg, x)])) :
    xs.length ≤ 2 := by
  induction m generalizing p with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    cases p with
    | nil =>
      rw [residual] at wrong
      simp only [List.nil_append, residual] at agree
      exact bad_round C dom s msg f g wrong xs nd agree
    | cons mc p =>
      rw [residual] at wrong
      simp only [List.cons_append, residual] at agree
      exact ih _ _ p (Nat.lt_of_succ_lt_succ lt) wrong agree

/-! ## Composition in the public-coin receiver library -/

theorem nodup_iff [DecidableEq R] (xs : List R) : ListNodup xs ↔ xs.Nodup := by
  induction xs with
  | nil => exact ⟨fun _ => List.nodup_nil, fun _ => trivial⟩
  | cons x xs ih => rw [ListNodup, List.nodup_cons, ih]

/-- The packed table is fixed at commitment time and preserved as a witness. -/
abbrev productStatement (f g : Table R m) : PresObj where
  Stmt := R
  Meaning s := productSum C f g = s
  Wit _ := { w : Table R m // w = f }

/-- Retain the scalar weight alongside the evaluation claim. This keeps the
reduction valid even if the weight vanishes at the final challenge. -/
abbrev weightedEvaluation (f : Table R m) : PresObj where
  Stmt := (Fin m → R) × R × R
  Meaning out := C.mul (mle C f out.1) out.2.1 = out.2.2
  Wit _ := { w : Table R m // w = f }

/-- Return the point, public weight, and claimed product. No tables are inputs. -/
@[expose] def productReceiver (fast : (Fin m → R) → R) :
    Recv R (R × R) R ((Fin m → R) × R × R) where
  N := m
  run s p :=
    if p.length = m then some (point C p, fast (point C p), claim C s p)
    else none

/-- The same per-prefix argument supplies the standard composable soundness
object, so bounded-fiber challenges can use FoldCore.mapped_rbrGhost_scale. -/
@[expose] def productGhost [DecidableEq R] (dom : Cancel C)
    (f g : Table R m) (fast : (Fin m → R) → R) (hfast : ∀ r, fast r = mle C g r) :
    RbrGhost (productStatement C f g) (weightedEvaluation C f) (productReceiver C fast) where
  Live s p := residual C f g p = claim C s p
  badCard _ := 2
  doomed_init s wrong := by
    rw [residual]
    exact wrong
  accept_live s p b len ran ok := by
    change p.length = m at len
    change (if p.length = m then some (point C p, fast (point C p), claim C s p)
      else none) = some b at ran
    rw [ite_eq_left len] at ran
    cases ran
    rw [residual_final C f g p len, ← hfast]
    exact ok
  flip_bound s p msg lt dead xs nd good := by
    refine bad_prefix C dom (claim C s p) msg f g p lt dead xs ((nodup_iff xs).mp nd) ?_
    intro x hx
    have eq := Decidable.of_not_not (good x hx)
    exact (claim_append C s p msg x).symm.trans eq.symm
  pullWit _ _ _ _ witness := witness

private theorem two_per_round (n : Nat) : sumBadCard (fun _ => 2) n = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumBadCard, ih, Nat.mul_succ]

/-- Count the tapes on which a false initial sum is reduced to a *true*
packed evaluation accepted by the receiver. Uniform independent draws
from any nonempty duplicate-free S give probability at most 2m / |S|.
Only the public weight evaluator must agree with the multilinear extension. -/
theorem jaggedPcs_sumcheck_sound [DecidableEq R] (dom : Cancel C) {m : Nat}
    (f g : Table R m) (fast : (Fin m → R) → R) (hfast : ∀ r, fast r = mle C g r)
    (s : R) (wrong : cubeSum1 C (fun y => C.mul (f y) (g y)) ≠ s)
    (send : Transcript R → R × R) (coins : List R) (nd : coins.Nodup) :
    ((coinDraws coins m).filter (fun cs =>
      checkProduct C s fast (play send cs) (mle C f (point C (play send cs))))).length *
      coins.length ≤ 2 * m * (coinDraws coins m).length := by
  rw [← two_per_round]
  let ghost := productGhost C dom f g fast hfast
  refine adaptive_tape_bound m (fun _ => 2)
    (ghost.Live s) send coins (fun p => checkProduct C s fast p (mle C f (point C p)))
    ?_ ?_ m [] (Nat.zero_add m) (ghost.doomed_init s wrong)
  · intro p len ok
    apply ghost.accept_live s p (point C p, fast (point C p), claim C s p) len
    · exact ite_eq_left len
    · exact (of_decide_eq_true ok).2
  · intro p lt dead test good
    exact ghost.flip_bound s p (send p) lt dead (coins.filter test)
      ((nodup_iff _).mpr (nd.filter _)) (fun x hx => good x (List.mem_filter.mp hx).2)

/-- Honest prover. The message is determined by completed challenge coordinates. -/
@[expose] def honest : {n : Nat} → Table R n → Table R n → Transcript R → R × R
  | 0, _, _, _ => (C.zero, C.zero)
  | _ + 1, f, g, [] => honestRound C f g
  | _ + 1, f, g, mc :: p => honest (bindFirst C f mc.2) (bindFirst C g mc.2) p

/-- One honest round moves the ground-truth residual exactly as the receiver decodes it. -/
theorem honest_next (f g : Table R m) (p : Transcript R) (lt : p.length < m)
    (x : R) :
    decoded C (residual C f g p) (honest C f g p) x =
      residual C f g (p ++ [(honest C f g p, x)]) := by
  induction m generalizing p with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    cases p with
    | nil =>
      rw [residual, honest, decoded_honest, List.nil_append, residual, residual]
      rfl
    | cons mc p =>
      rw [residual, honest, List.cons_append, residual]
      exact ih _ _ p (Nat.lt_of_succ_lt_succ lt)

private theorem honest_run (f g : Table R m) (cs : List R) (p : Transcript R)
    (len : p.length + cs.length = m)
    (init : residual C f g p = claim C (productSum C f g) p) :
    let result := playFrom (honest C f g) p cs
    result.length = m ∧ residual C f g result = claim C (productSum C f g) result := by
  induction cs generalizing p with
  | nil => rw [playFrom_nil]; exact ⟨len, init⟩
  | cons x cs ih =>
    rw [playFrom_cons]
    refine ih (p ++ [(honest C f g p, x)]) ?_ ?_
    · rw [List.length_append, List.length_singleton, Nat.add_right_comm p.length 1]
      exact len
    · have lt : p.length < m := len ▸ Nat.lt_add_of_pos_right (Nat.zero_lt_succ cs.length)
      rw [← honest_next C f g p lt, init, claim_append]

/-- Perfect completeness of the product reduction over every commutative ring. -/
theorem jaggedPcs_sumcheck_complete [DecidableEq R] (f g : Table R m)
    (fast : (Fin m → R) → R) (hfast : ∀ r, fast r = mle C g r)
    (cs : List R) (len : cs.length = m) :
    let p := play (honest C f g) cs
    checkProduct C (productSum C f g) fast p (mle C f (point C p)) = true := by
  intro p
  obtain ⟨size, eq⟩ := honest_run C f g cs [] ((Nat.zero_add _).trans len)
    (by rw [residual]; rfl)
  apply decide_eq_true
  refine ⟨size, ?_⟩
  rw [hfast, ← residual_final C f g p size]
  exact eq

/-- Sharpness on a domain larger than either degree. Against the zero tables,
the two polynomials are x(x-2) and x(x-2)(x-3). Each has a false Boolean sum. -/
theorem jaggedPcs_sharp_witness :
    let C := intRingModel
    let f : Table Int 1 := fun _ => 0
    let coins : List Int := [0, 1, 2, 3, 4]
    coins.Nodup ∧ productSum C f f ≠ -1 ∧ productSum C f f ≠ 2 ∧
      (coins.filter fun x => decide (decoded C (-1) (0, 1) x = trueRound C f f x)) = [0, 2] ∧
      (coins.filter fun x => decide (evalCubic C 0 (reconstructG1 C 2 0 (-5) 1)
        (-5) 1 x = trueRound C f f x)) = [0, 2, 3] := by
  decide

end Aurora.Proof.JaggedRound
end
