module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Hardware.Physics.QInterval

/-!
# Exact rational Putinar certificates for scalar current loops

A Gram matrix is transmitted factored as Aᵀ D A. Rows can have different lengths,
with implicit zero padding. The checker reconstructs the target coefficients, including
all off-diagonal terms, and checks the sign of every diagonal weight. No numerical
eigendecomposition, solver verdict, or sampling is used.

The control obligations are algebraic Lyapunov and barrier inequalities. The plant
is an averaged single-axis RL loop with a polynomial command and a measured voltage
loss per unit of PWM dead time. No continuous-time existence or integration theorem
is assumed by these rational certificates.
-/

public section
namespace Aurora.Hardware.Physics

namespace Sos

/-- Coefficients in increasing order, shared with Taylor's Horner evaluator. -/
abbrev Poly := List Rat

@[expose] def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

@[expose] def scale (c : Rat) (p : Poly) : Poly := p.map (c * ·)

@[expose] def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)

@[expose] def deriv : Poly → Poly
  | [] => []
  | _ :: p => add p (0 :: deriv p)

private theorem shuffle (a b c d : Rat) :
    a + b + (c + d) = a + c + (b + d) := by
  rw [Rat.add_assoc, Rat.add_left_comm b c, Rat.add_assoc]

theorem eval_add (p q : Poly) (x : Rat) :
    horner (add p q) x = horner p x + horner q x := by
  induction p generalizing q with
  | nil => simp only [add, horner, Rat.zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp only [add, horner, Rat.add_zero]
    | cons b q => rw [add, horner, ih, Rat.mul_add, horner, horner, shuffle]

theorem eval_scale (c : Rat) (p : Poly) (x : Rat) :
    horner (scale c p) x = c * horner p x := by
  induction p with
  | nil => simp only [scale, List.map_nil, horner, Rat.mul_zero]
  | cons a p ih =>
    change horner ((c * a) :: scale c p) x = _
    rw [horner, ih, horner, Rat.mul_add, ← Rat.mul_assoc x c, Rat.mul_comm x c,
      Rat.mul_assoc]

theorem eval_mul (p q : Poly) (x : Rat) :
    horner (mul p q) x = horner p x * horner q x := by
  induction p with
  | nil => rw [mul, horner, Rat.zero_mul]
  | cons a p ih =>
    rw [mul, eval_add, eval_scale, horner, Rat.zero_add, ih, horner, Rat.add_mul,
      Rat.mul_assoc]

theorem eval_deriv (p : Poly) (x : Rat) :
    horner (deriv p) x = forwardDeriv p x := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [deriv, eval_add, horner, Rat.zero_add, ih, forwardDeriv]

/-- Equality modulo zero padding. -/
@[expose] def same (p q : Poly) : Bool :=
  (add p (scale (-1) q)).all (fun c => decide (c = 0))

theorem same_sound {p q : Poly} (h : same p q = true) (x : Rat) :
    horner p x = horner q x := by
  have hz (r : Poly) (hr : r.all (fun c => decide (c = 0)) = true) : horner r x = 0 := by
    induction r with
    | nil => rfl
    | cons a r ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hr
      rw [horner, hr.1, ih hr.2, Rat.mul_zero, Rat.zero_add]
  have he := hz _ h
  rw [eval_add, eval_scale, Rat.neg_mul, Rat.one_mul] at he
  exact Rat.add_right_cancel (-horner q x) (he.trans (Rat.add_neg_cancel _).symm)

/-- D diagonal and corresponding rows of A. -/
abbrev Gram := List (Rat × Poly)

@[expose] def dot : Poly → (Nat → Rat) → Rat
  | [], _ => 0
  | a :: p, z => a * z 0 + dot p (fun i => z (i + 1))

theorem dot_add (p q : Poly) (z : Nat → Rat) :
    dot (add p q) z = dot p z + dot q z := by
  induction p generalizing q z with
  | nil => simp only [add, dot, Rat.zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp only [add, dot, Rat.add_zero]
    | cons b q => rw [add, dot, ih, Rat.add_mul, dot, dot, shuffle]

theorem dot_scale (c : Rat) (p : Poly) (z : Nat → Rat) :
    dot (scale c p) z = c * dot p z := by
  induction p generalizing z with
  | nil => simp only [scale, List.map_nil, dot, Rat.mul_zero]
  | cons a p ih =>
    change dot ((c * a) :: scale c p) z = _
    rw [dot, ih, dot, Rat.mul_add, Rat.mul_assoc]

theorem dot_powers (p : Poly) (x : Rat) :
    dot p (fun i => x ^ i) = horner p x := by
  have aux (r : Poly) (c : Rat) :
      dot r (fun i => x ^ i * c) = horner r x * c := by
    induction r generalizing c with
    | nil => rw [dot, horner, Rat.zero_mul]
    | cons a r ih =>
      rw [dot, horner, Rat.add_mul, Rat.pow_zero, Rat.one_mul]
      simp only [Rat.pow_succ, Rat.mul_assoc]
      rw [ih, ← Rat.mul_assoc, Rat.mul_comm (horner r x) x, Rat.mul_assoc]
  simpa only [Rat.mul_one] using aux p 1

/-- Action on an arbitrary vector z, computed by weighted outer products. -/
@[expose] def gramMul : Gram → (Nat → Rat) → Poly
  | [], _ => []
  | (d, a) :: rows, z => add (scale (d * dot a z) a) (gramMul rows z)

@[expose] def psd (g : Gram) : Bool := g.all (fun row => decide (0 ≤ row.1))

theorem psd_sound (g : Gram) (h : psd g = true) (z : Nat → Rat) :
    0 ≤ dot (gramMul g z) z := by
  induction g with
  | nil => exact Rat.le_refl
  | cons row g ih =>
    obtain ⟨d, a⟩ := row
    simp only [psd, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [gramMul, dot_add, dot_scale, Rat.mul_assoc]
    apply Rat.add_nonneg _ (ih h.2)
    apply Rat.mul_nonneg h.1
    rcases Rat.nonneg_total (dot a z) with hp | hn
    · exact Rat.mul_nonneg hp hp
    · have hs := Rat.mul_nonneg hn hn
      rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hs

@[expose] def expand : Gram → Poly
  | [] => []
  | (d, a) :: rows => add (scale d (mul a a)) (expand rows)

theorem eval_expand (g : Gram) (x : Rat) :
    horner (expand g) x = dot (gramMul g (fun i => x ^ i)) (fun i => x ^ i) := by
  induction g with
  | nil => rfl
  | cons row g ih =>
    obtain ⟨d, a⟩ := row
    rw [expand, eval_add, eval_scale, eval_mul, ih, gramMul, dot_add, dot_scale,
      dot_powers a, Rat.mul_assoc]

/-- The free SOS term and one SOS multiplier for each domain inequality, in order. -/
structure Certificate where
  free : Gram
  weights : List Gram

@[expose] def weighted : List Poly → List Gram → Poly
  | g :: gs, s :: ss => add (mul g (expand s)) (weighted gs ss)
  | _, _ => []

def InDomain (gs : List Poly) (x : Rat) : Prop := ∀ g ∈ gs, 0 ≤ horner g x

theorem weighted_nonneg (gs : List Poly) (ss : List Gram)
    (h : ss.all psd = true) (x : Rat) (hx : InDomain gs x) :
    0 ≤ horner (weighted gs ss) x := by
  induction gs generalizing ss with
  | nil => cases ss <;> exact Rat.le_refl
  | cons g gs ih =>
    cases ss with
    | nil => exact Rat.le_refl
    | cons s ss =>
      rw [List.all_cons, Bool.and_eq_true] at h
      rw [weighted, eval_add, eval_mul, eval_expand]
      exact Rat.add_nonneg
        (Rat.mul_nonneg (hx g (List.mem_cons_self ..)) (psd_sound s h.1 _))
        (ih ss h.2 (fun q hq => hx q (List.mem_cons_of_mem _ hq)))

end Sos

open Sos

/-- Check the exact coefficient identity p = σ₀ + ∑ gᵢ σᵢ on the caller's domain. -/
@[expose] def checkSosGram (p : Poly) (gs : List Poly) (c : Certificate) : Bool :=
  decide (gs.length = c.weights.length) && psd c.free && c.weights.all psd &&
    same p (add (expand c.free) (weighted gs c.weights))

theorem checkSosGram_sound (p : Poly) (gs : List Poly) (c : Certificate)
    (h : checkSosGram p gs c = true) (x : Rat) (hx : InDomain gs x) :
    0 ≤ horner p x := by
  simp only [checkSosGram, Bool.and_eq_true] at h
  rw [same_sound h.2 x, eval_add, eval_expand]
  exact Rat.add_nonneg (psd_sound _ h.1.1.2 _) (weighted_nonneg _ _ h.1.2 x hx)

namespace Sos

@[expose] def sub (p q : Poly) : Poly := add p (scale (-1) q)

theorem eval_sub (p q : Poly) (x : Rat) :
    horner (sub p q) x = horner p x - horner q x := by
  rw [sub, eval_add, eval_scale, Rat.neg_mul, Rat.one_mul, Rat.sub_eq_add_neg]

/-- Command and the signed per-time voltage loss are polynomials in loop current. -/
structure Feedback where
  command : Poly
  loss : Poly

@[expose] def field (L R dt : Rat) (f : Feedback) : Poly :=
  scale (1 / L) (sub (sub f.command (scale dt f.loss)) [0, R])

/-- The actual current derivative used in the Lie inequalities. -/
@[expose] def slope (L R dt : Rat) (f : Feedback) (x : Rat) : Rat :=
  (1 / L) * (horner f.command x - dt * horner f.loss x - R * x)

theorem slope_balance (L R dt : Rat) (f : Feedback) (x : Rat) (hL : 0 < L) :
    L * slope L R dt f x = horner f.command x - dt * horner f.loss x - R * x := by
  rw [slope, ← Rat.mul_assoc, Rat.mul_comm L, Rat.div_mul_cancel (Rat.ne_of_lt hL).symm,
    Rat.one_mul]

theorem eval_field (L R dt : Rat) (f : Feedback) (x : Rat) :
    horner (field L R dt f) x = slope L R dt f x := by
  rw [field, eval_scale, eval_sub, eval_sub, eval_scale, slope, Rat.mul_comm R x]
  simp only [horner, Rat.zero_add, Rat.mul_zero, Rat.add_zero]

@[expose] def lie (L R dt : Rat) (f : Feedback) (v : Poly) : Poly :=
  mul (deriv v) (field L R dt f)

theorem eval_lie (L R dt : Rat) (f : Feedback) (v : Poly) (x : Rat) :
    horner (lie L R dt f v) x = forwardDeriv v x * slope L R dt f x := by
  rw [lie, eval_mul, eval_deriv, eval_field]

@[expose] def physical (L R dt : Rat) : Bool :=
  decide (0 < L ∧ 0 ≤ R ∧ 0 ≤ dt)

structure Shield where
  shape : Certificate
  flow : Certificate

end Sos

/-- A positive radial floor and strict exponential decay rate on a caller-chosen
semialgebraic neighbourhood of the equilibrium. Require strict feasibility at zero. -/
@[expose] def checkSosLyapunov (L R dt : Rat) (f : Feedback)
    (v : Poly) (gs : List Poly) (ε γ : Rat) (w : Shield) : Bool :=
  physical L R dt &&
  decide (0 < ε ∧ 0 < γ ∧ horner v 0 = 0 ∧ slope L R dt f 0 = 0) &&
  gs.all (fun g => decide (0 < horner g 0)) &&
  checkSosGram (Sos.sub v [0, 0, ε]) gs w.shape &&
  checkSosGram (Sos.sub (scale (-1) (lie L R dt f v)) (scale γ v)) gs w.flow

theorem checkSosLyapunov_sound (L R dt : Rat) (f : Feedback)
    (v : Poly) (gs : List Poly) (ε γ : Rat) (w : Shield)
    (h : checkSosLyapunov L R dt f v gs ε γ w = true) :
    (0 < L ∧ 0 ≤ R ∧ 0 ≤ dt) ∧ (0 < ε ∧ 0 < γ ∧ horner v 0 = 0 ∧ slope L R dt f 0 = 0) ∧
    (∀ g ∈ gs, 0 < horner g 0) ∧
    ∀ x, InDomain gs x →
      ε * (x * x) ≤ horner v x ∧
      forwardDeriv v x * slope L R dt f x ≤ -(γ * horner v x) := by
  simp only [checkSosLyapunov, physical, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  refine ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, ?_⟩
  intro x hx
  have hv := checkSosGram_sound _ _ _ h.1.2 x hx
  have hd := checkSosGram_sound _ _ _ h.2 x hx
  rw [eval_sub] at hv
  have hs : horner [0, 0, ε] x = ε * (x * x) := by
    simp only [horner, Rat.zero_add, Rat.mul_zero, Rat.add_zero]
    rw [← Rat.mul_assoc, Rat.mul_comm]
  rw [hs, ← Rat.le_iff_sub_nonneg] at hv
  rw [eval_sub, eval_scale, eval_lie, eval_scale, Rat.neg_mul, Rat.one_mul,
    ← Rat.le_iff_sub_nonneg] at hd
  exact ⟨hv, Rat.le_neg_iff.mp hd⟩

/-- Protect the hard current envelope x² ≤ limit². The first certificate proves
containment on B ≥ 0. The second checks the differential inequality globally,
including both sides of the boundary. The barrier must contain the origin strictly. -/
@[expose] def checkSosCbf (L R dt : Rat) (f : Feedback)
    (b : Poly) (limit α : Rat) (w : Shield) : Bool :=
  physical L R dt && decide (0 < limit ∧ 0 < α ∧ 0 < horner b 0) &&
  checkSosGram [limit * limit, 0, -1] [b] w.shape &&
  checkSosGram (add (lie L R dt f b) (scale α b)) [] w.flow

theorem checkSosCbf_sound (L R dt : Rat) (f : Feedback)
    (b : Poly) (limit α : Rat) (w : Shield)
    (h : checkSosCbf L R dt f b limit α w = true) :
    (0 < L ∧ 0 ≤ R ∧ 0 ≤ dt) ∧ (0 < limit ∧ 0 < α ∧ 0 < horner b 0) ∧
    ∀ x, (0 ≤ horner b x → x * x ≤ limit * limit) ∧
      0 ≤ forwardDeriv b x * slope L R dt f x + α * horner b x ∧
      (horner b x = 0 → 0 ≤ forwardDeriv b x * slope L R dt f x) := by
  simp only [checkSosCbf, physical, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1.1, h.1.1.2, ?_⟩
  intro x
  have hd := checkSosGram_sound _ _ _ h.2 x (fun g hg => False.elim (List.not_mem_nil hg))
  rw [eval_add, eval_lie, eval_scale] at hd
  refine ⟨?_, hd, ?_⟩
  · intro hx
    have hs := checkSosGram_sound _ _ _ h.1.2 x (by
      intro g hg
      rw [List.mem_singleton.mp hg]
      exact hx)
    simp only [horner, Rat.zero_add, Rat.mul_zero, Rat.add_zero, Rat.mul_neg,
      Rat.mul_one] at hs
    rwa [Rat.le_iff_sub_nonneg, Rat.sub_eq_add_neg]
  · intro he
    rwa [he, Rat.mul_zero, Rat.add_zero] at hd

/-- Bind both certificates to one controller, plant and barrier. The Lyapunov
certificate only needs to cover the barrier's superlevel set. -/
@[expose] def checkLoopShield (L R dt : Rat) (f : Feedback)
    (v b : Poly) (limit ε γ α : Rat) (energy barrier : Shield) : Bool :=
  checkSosLyapunov L R dt f v [b] ε γ energy && checkSosCbf L R dt f b limit α barrier

theorem checkLoopShield_sound (L R dt : Rat) (f : Feedback)
    (v b : Poly) (limit ε γ α : Rat) (energy barrier : Shield)
    (h : checkLoopShield L R dt f v b limit ε γ α energy barrier = true) :
    0 < horner b 0 ∧ horner v 0 = 0 ∧ slope L R dt f 0 = 0 ∧
    ∀ x, 0 ≤ horner b x →
      x * x ≤ limit * limit ∧
      (horner b x = 0 → 0 ≤ forwardDeriv b x * slope L R dt f x) ∧
      (x ≠ 0 → 0 < horner v x ∧ forwardDeriv v x * slope L R dt f x < 0) := by
  obtain ⟨hv, hb⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_, ⟨he, hg, hv₀, hf₀⟩, _, hdec⟩ := checkSosLyapunov_sound _ _ _ _ _ _ _ _ _ hv
  obtain ⟨_, ⟨_, _, hb₀⟩, hbar⟩ := checkSosCbf_sound _ _ _ _ _ _ _ _ hb
  refine ⟨hb₀, hv₀, hf₀, ?_⟩
  intro x hx
  refine ⟨(hbar x).1 hx, (hbar x).2.2, ?_⟩
  intro hn
  obtain ⟨hr, hd⟩ := hdec x (by
    intro g hmem
    rw [List.mem_singleton.mp hmem]
    exact hx)
  have hsq : 0 < x * x := by
    apply Rat.lt_of_le_of_ne
    · rcases Rat.nonneg_total x with hx | hx
      · exact Rat.mul_nonneg hx hx
      · have hp := Rat.mul_nonneg hx hx
        rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hp
    · intro hzero
      exact (Rat.mul_eq_zero.mp hzero.symm).elim hn hn
  have hp : 0 < horner v x :=
    Rat.not_le.mp (fun hz => Rat.not_le.mpr (Rat.mul_pos he hsq) (Rat.le_trans hr hz))
  have hneg := Rat.neg_lt_neg (Rat.mul_pos hg hp)
  rw [Rat.neg_zero] at hneg
  exact ⟨hp, Rat.not_le.mp (fun hz => Rat.not_le.mpr hneg (Rat.le_trans hz hd))⟩

/-- Scaling an off-diagonal Gram example preserves the cross coefficient.
Its sign-flipped pivot is refused independently of the queried polynomial. -/
theorem gram_cross_term_and_bad_pivot (a : Rat) (ha : 0 < a) :
    checkSosGram [a, a + a, a] [] ⟨[(a, [1, 1])], []⟩ = true ∧
    ∀ p, checkSosGram p [] ⟨[(-a, [1, 1])], []⟩ = false := by
  have hn : ¬ 0 ≤ -a := by
    intro h
    exact (Rat.lt_iff_le_and_not_ge.mp ha).2 (by simpa only [Rat.neg_zero] using Rat.le_neg_iff.mp h)
  have h₀ := Rat.le_of_lt ha
  simp [checkSosGram, psd, same, add, scale, mul, expand, weighted, h₀, hn,
    Rat.mul_add, Rat.neg_mul, Rat.add_zero, Rat.add_neg_cancel]

theorem unit_barrier_domain (x : Rat) (hx : x * x ≤ 1) :
    InDomain [[1, 0, -1]] x := by
  intro g hg
  rw [List.mem_singleton.mp hg]
  simp only [horner, Rat.zero_add, Rat.mul_zero, Rat.add_zero, Rat.mul_neg, Rat.mul_one]
  rwa [← Rat.sub_eq_add_neg, ← Rat.le_iff_sub_nonneg]

theorem unit_barrier_boundary :
    InDomain [[1, 0, -1]] 1 ∧ horner [1, 0, -1] 1 = 0 := by
  exact ⟨unit_barrier_domain _ (by rw [Rat.mul_one]; exact Rat.le_refl),
    by simp only [horner, Rat.one_mul, Rat.zero_add, Rat.add_zero, Rat.add_neg_cancel]⟩

namespace Sos

/-- Passive linear dissipation with unit loss coefficient per unit of dead time. -/
@[expose] def passive : Feedback := ⟨[], [0, 1]⟩

@[expose] def rate (L R dt : Rat) : Rat := (1 / L) * (dt + R)

theorem passive_field (L R dt : Rat) : field L R dt passive = [0, -rate L R dt] := by
  simp [field, passive, sub, scale, add, rate, Rat.neg_mul, ← Rat.neg_add, Rat.mul_neg,
    Rat.add_zero]

@[expose] def energyShield (k : Rat) : Shield :=
  ⟨⟨[], [[]]⟩, ⟨[(k, [0, 1])], [[]]⟩⟩

@[expose] def currentShield (k : Rat) : Shield :=
  ⟨⟨[], [[(1, [1])]]⟩, ⟨[(k, [1]), (k, [0, 1])], []⟩⟩

end Sos

theorem passive_shields (L R dt : Rat) (hL : 0 < L) (hR : 0 ≤ R) (ht : 0 ≤ dt)
    (hk : 0 < rate L R dt) :
    checkLoopShield L R dt passive [0, 0, 1] [1, 0, -1] 1 1
      (rate L R dt) (rate L R dt) (energyShield (rate L R dt))
      (currentShield (rate L R dt)) = true := by
  have h₀ := Rat.le_of_lt hk
  have hs : slope L R dt passive 0 = 0 := by
    rw [← eval_field, passive_field]
    simp only [horner, Rat.mul_zero, Rat.zero_add, Rat.zero_mul]
  have h1 : (0 : Rat) < 1 := by decide
  have h2 := Rat.le_of_lt h1
  simp [checkLoopShield, checkSosLyapunov, checkSosCbf, physical, hL, hR, ht, hk, hs, h1, h2, h₀, horner,
    lie, passive_field, energyShield, currentShield, checkSosGram, psd, same, add, scale, mul,
    deriv, Sos.sub, expand, weighted, Rat.neg_add, Rat.add_assoc, Rat.add_mul, Rat.neg_mul, Rat.mul_neg,
    Rat.neg_neg, Rat.zero_add, Rat.add_zero, Rat.add_neg_cancel, Rat.neg_add_cancel]

/-- Replaying a certificate after a dead-time change fails even if the recalibrated
plant would still be safe. The flow equality binds the actual coefficients. -/
theorem stale_dead_time_refused (L R dt dt' : Rat) (hne : dt ≠ dt') :
    checkSosCbf L R dt' passive [1, 0, -1] 1 (rate L R dt)
      (currentShield (rate L R dt)) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hL := (checkSosCbf_sound _ _ _ _ _ _ _ _ h).1.1
  simp only [checkSosCbf, Bool.and_eq_true] at h
  have hd := h.2
  simp [checkSosGram, lie, passive_field, currentShield, psd, same, add, scale, mul,
    deriv, expand, weighted, Rat.add_mul, Rat.neg_mul, Rat.mul_neg,
    Rat.neg_neg, Rat.zero_add, Rat.add_zero] at hd

  have eq := hd.2.2
  rw [Rat.add_assoc (_ + _), ← Rat.neg_add] at eq
  have hdbl := Rat.add_right_cancel _ (eq.trans (Rat.add_neg_cancel _).symm)
  have hm (x : Rat) : x + x = x * (1 + 1) := by rw [Rat.mul_add, Rat.mul_one]
  rw [hm (rate L R dt'), hm (rate L R dt)] at hdbl
  have hr := congrArg (fun y : Rat => y / (1 + 1)) hdbl
  have h2 : (1 : Rat) + 1 ≠ 0 := by
    intro hz
    have hp : (0 : Rat) < 1 := by decide
    have hi : (1 : Rat) + 0 < 1 + 1 := Rat.add_lt_add_left.mpr hp
    rw [Rat.add_zero, hz] at hi
    exact (Rat.not_lt.mpr (Rat.le_of_lt hp)) hi
  simp only [Rat.mul_div_cancel h2] at hr
  have he := congrArg (fun y => y * L) hr
  simp only [rate, Rat.mul_comm (1 / L) (_ + _), Rat.mul_assoc, Rat.div_mul_cancel
    (Rat.ne_of_lt hL).symm, Rat.mul_one] at he
  exact hne (Rat.add_right_cancel R he.symm)

end Aurora.Hardware.Physics
