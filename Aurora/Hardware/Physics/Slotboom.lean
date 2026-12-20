module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Core.JudgeSpec.Contract
public import Aurora.Hardware.Physics.QInterval

/-!
# devsim-dd1d@2 — a residual certificate on a nonuniform one-dimensional mesh

The claim fixes the contacts (Dirichlet data in Slotboom coordinates), doping, physical
parameters, prescribed net recombination, absolute tolerances and terminal current band.
The certificate supplies only the interior potential and two scaled carrier fields.
Each edge has Δ = (ψ_left − ψ_right)/Vt and B = Δ/(exp Δ − 1), with B(0) = 1.
For n = u exp(ψ/Vt), p = v exp(−ψ/Vt), the Scharfetter–Gummel currents factor
through differences of u and v. The checker takes these differences *before*
multiplication by large density or mobility factors.

The executable theorem ranges over all rational tables in the enclosures, including
every Taylor truncation of order at least twelve. Passage to the real analytic limit
is outside this executable layer. This checks discrete
residuals, not convergence, uniqueness or a bound on the continuum solution error.
-/

@[expose] public section
namespace Aurora.Hardware.Physics
open Aurora.Core.Judge

namespace Slotboom

structure Node where
  psi : Rat
  u : Rat
  v : Rat
  deriving DecidableEq, Repr

structure Cell where
  doping : Rat
  recombination : Rat
  deriving DecidableEq, Repr

structure Claim where
  eps : Rat
  q : Rat
  vt : Rat
  muN : Rat
  muP : Rat
  meshDx : List Rat
  cells : List Cell
  left : Node
  right : Node
  poissonTol : Rat
  continuityTol : Rat
  currentDensity : QInterval
  deriving DecidableEq, Repr

abbrev Certificate := List Node

def node (c : Claim) (s : Certificate) (i : Nat) : Node :=
  (c.left :: s).getD i c.right

def dx (c : Claim) (e : Nat) : Rat := c.meshDx.getD e 0

def delta (c : Claim) (s : Certificate) (e : Nat) : Rat :=
  ((node c s e).psi - (node c s (e + 1)).psi) / c.vt

def Small (x : Rat) : Prop := -(1/2) ≤ x ∧ x ≤ 1/2
instance (x : Rat) : Decidable (Small x) :=
  inferInstanceAs (Decidable (-(1/2) ≤ x ∧ x ≤ 1/2))

def edgeDomain (c : Claim) (s : Certificate) (e : Nat) : Prop :=
  Small ((node c s e).psi / c.vt) ∧ Small ((node c s (e+1)).psi / c.vt) ∧
    -(1/8) ≤ delta c s e ∧ delta c s e ≤ 1/8

instance (c : Claim) (s : Certificate) (e : Nat) : Decidable (edgeDomain c s e) := by
  unfold edgeDomain
  infer_instance

def admissible (c : Claim) (s : Certificate) : Bool :=
  decide (0 < c.eps ∧ 0 < c.q ∧ 0 < c.vt ∧ 0 < c.muN ∧ 0 < c.muP ∧
    0 ≤ c.poissonTol ∧ 0 ≤ c.continuityTol ∧ c.currentDensity.lo ≤ c.currentDensity.hi ∧
    0 < c.cells.length ∧ s.length = c.cells.length) &&
  c.meshDx.all (fun h => decide (0 < h)) &&
  (c.left :: c.right :: s).all (fun a =>
    decide (0 < a.u ∧ 0 < a.v)) &&
  decide (c.meshDx.length = c.cells.length + 1) &&
  (List.range c.meshDx.length).all (fun e => decide (edgeDomain c s e))

/-- Exp at k=1. At k=2 this is the regular extension of (exp x − 1)/x. -/
def expHorner (x : Rat) (k : Nat) : Nat → Rat
  | 0 => 1
  | d + 1 => 1 + x / (k : Rat) * expHorner x (k + 1) d

/-- Every remaining Horner tail is in [0,2] for |x| ≤ 1/2. -/
def hornerBox (x : Rat) (k : Nat) : Nat → QInterval
  | 0 => ⟨0, 2⟩
  | d + 1 => .point 1 + QInterval.point (x / (k : Rat)) * hornerBox x (k + 1) d

theorem small_zero : Small 0 := by unfold Small; decide +kernel

private theorem ratio_small {x : Rat} (hx : Small x) {k : Nat} (hk : 1 ≤ k) :
    Small (x / (k : Rat)) := by
  have hp : 0 < (k : Rat) := Rat.natCast_pos.mpr hk
  have hone : 1 ≤ (k : Rat) := Rat.natCast_le_natCast.mpr hk
  obtain ⟨hl, hu⟩ := hx
  constructor
  · apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)]
    grind
  · apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)]
    grind

private theorem tail_bound {x : Rat} (hx : Small x) {k : Nat} (hk : 1 ≤ k) (d : Nat) :
    0 ≤ expHorner x k d ∧ expHorner x k d ≤ 2 := by
  induction d generalizing k with
  | zero => rw [expHorner]; decide +kernel
  | succ d ih =>
    have h := ih (k := k+1) (by omega)
    obtain ⟨hl, hu⟩ := ratio_small hx hk
    have h₁ := Rat.mul_le_mul_of_nonneg_right hl h.1
    have h₂ := Rat.mul_le_mul_of_nonneg_right hu h.1
    rw [expHorner]
    grind

open QInterval (contains_point)

theorem hornerBox_sound {x : Rat} (hx : Small x) {k : Nat} (hk : 1 ≤ k) (d extra : Nat) :
    (hornerBox x k d).Contains (expHorner x k (extra + d)) := by
  induction d generalizing k with
  | zero => exact tail_bound hx hk extra
  | succ d ih =>
    rw [hornerBox, ← Nat.add_assoc, expHorner]
    exact (contains_point _).add ((contains_point _).mul (ih (k := k+1) (by omega)))

private theorem exprel_lower {x : Rat} (hx : Small x) (d : Nat) :
    1/2 ≤ expHorner x 2 d := by
  cases d with
  | zero => rw [expHorner]; decide +kernel
  | succ d =>
    have h := tail_bound hx (k := 3) (by decide) d
    obtain ⟨hl, hu⟩ := hx
    have h₁ := Rat.mul_le_mul_of_nonneg_right hl h.1
    rw [expHorner]
    change 1/2 ≤ 1 + x / 2 * expHorner x 3 d
    grind

private theorem inv_antitone {a b : Rat} (ha : 0 < a) (h : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := by grind
  apply Rat.le_of_mul_le_mul_left _ ha
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt ha)]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hb)))
    (by rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt hb)]; exact Rat.le_refl)

/-- Tighten the denominator interval using exprel ≥ 1/2 before reciprocal. -/
def reciprocalBox (i : QInterval) : QInterval :=
  ⟨i.hi⁻¹, (if 1/2 ≤ i.lo then i.lo else 1/2)⁻¹⟩

private theorem reciprocal_sound {i : QInterval} {x : Rat} (hi : i.Contains x)
    (hx : 1/2 ≤ x) : (reciprocalBox i).Contains x⁻¹ := by
  refine ⟨inv_antitone (by grind) hi.2, ?_⟩
  unfold reciprocalBox
  split
  · exact inv_antitone (by grind) hi.1
  · exact inv_antitone (by decide +kernel) hx

def expBox (x : Rat) : QInterval :=
  if x = 0 then .point 1 else hornerBox x 1 12

def bernoulliBox (x : Rat) : QInterval :=
  if x = 0 then .point 1 else reciprocalBox (hornerBox x 2 12)

structure Table where
  exp : Rat → Rat
  bern : Rat → Rat

structure Enclosed (t : Table) : Prop where
  exp : ∀ x, Small x → (expBox x).Contains (t.exp x)
  bern : ∀ x, Small x → (bernoulliBox x).Contains (t.bern x)

/-- Higher-order reference tables. The x=0 values use the analytic extension. -/
def truncations (extra : Nat) : Table :=
  ⟨fun x => if x = 0 then 1 else expHorner x 1 (extra + 12),
   fun x => if x = 0 then 1 else (expHorner x 2 (extra + 12))⁻¹⟩

theorem truncations_enclosed (extra : Nat) : Enclosed (truncations extra) := by
  constructor
  · intro x hx
    dsimp only [truncations, expBox]
    split
    · exact contains_point _
    · exact hornerBox_sound hx (by decide) _ _
  · intro x hx
    dsimp only [truncations, bernoulliBox]
    split
    · exact contains_point _
    · exact reciprocal_sound (hornerBox_sound hx (by decide) _ _) (exprel_lower hx _)

theorem truncations_witness : Enclosed (truncations 1) := truncations_enclosed 1

/-- Interpret the same stencil at points and over boxes. -/
structure Eval (α : Type) where
  lit : Rat → α
  exp : Rat → α
  bern : Rat → α

def points (t : Table) : Eval Rat := ⟨id, t.exp, t.bern⟩
def boxes : Eval QInterval := ⟨QInterval.point, expBox, bernoulliBox⟩

def jn {α : Type} [Mul α] (a : Eval α) (c : Claim) (s : Certificate) (e : Nat) : α :=
  let l := node c s e
  let r := node c s (e+1)
  a.lit (c.q * c.muN * c.vt / dx c e * (r.u - l.u)) *
    (a.exp (l.psi / c.vt) * a.bern (delta c s e))

def jp {α : Type} [Mul α] (a : Eval α) (c : Claim) (s : Certificate) (e : Nat) : α :=
  let l := node c s e
  let r := node c s (e+1)
  a.lit (c.q * c.muP * c.vt / dx c e * (l.v - r.v)) *
    (a.exp (-(r.psi / c.vt)) * a.bern (delta c s e))

/-- One local detailed balance equation per carrier. -/
structure Balance (c : Claim) (s : Certificate) (t : Table) (e : Nat) : Prop where
  n : t.exp ((node c s (e+1)).psi / c.vt) * (t.bern (delta c s e) + delta c s e) =
    t.exp ((node c s e).psi / c.vt) * t.bern (delta c s e)
  p : t.exp (-((node c s e).psi / c.vt)) * (t.bern (delta c s e) + delta c s e) =
    t.exp (-((node c s (e+1)).psi / c.vt)) * t.bern (delta c s e)

/-- With B(−Δ) = B(Δ) + Δ and detailed balance, both factored fluxes agree with
the density form, including the reversed sign for holes. -/
theorem slotboom_eq_scharfetter_gummel (c : Claim) (s : Certificate) (t : Table) (e : Nat)
    (h : Balance c s t e) :
    let l := node c s e
    let r := node c s (e+1)
    let b := t.bern (delta c s e)
    let bm := b + delta c s e
    jn (points t) c s e = c.q * c.muN * c.vt / dx c e *
      (r.u * t.exp (r.psi/c.vt) * bm - l.u * t.exp (l.psi/c.vt) * b) ∧
    jp (points t) c s e = c.q * c.muP * c.vt / dx c e *
      (l.v * t.exp (-(l.psi/c.vt)) * bm - r.v * t.exp (-(r.psi/c.vt)) * b) := by
  dsimp only [jn, jp, points, id]
  constructor
  · rw [Rat.mul_assoc _ (t.exp _) (_ + _), h.n, Rat.mul_assoc _ (t.exp _) (t.bern _),
      Rat.mul_assoc, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, Rat.sub_eq_add_neg]
  · rw [Rat.mul_assoc _ (t.exp _) (_ + _), h.p, Rat.mul_assoc _ (t.exp _) (t.bern _),
      Rat.mul_assoc, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, Rat.sub_eq_add_neg]

def displacement (c : Claim) (s : Certificate) (e : Nat) : Rat :=
  c.eps * ((node c s e).psi - (node c s (e+1)).psi) / dx c e

def volumeCharge (c : Claim) (i : Nat) : Rat :=
  c.q * ((dx c i + dx c (i+1)) / 2)

def cell (c : Claim) (i : Nat) : Cell := c.cells.getD i ⟨0, 0⟩

/-- Index i denotes the interior volume around node i+1 between edges i and i+1. -/
def poisson {α : Type} [Mul α] [Sub α] [Add α] (a : Eval α)
    (c : Claim) (s : Certificate) (i : Nat) : α :=
  let m := node c s (i+1)
  a.lit (displacement c s (i+1) - displacement c s i) -
    a.lit (volumeCharge c i) * (a.lit m.v * a.exp (-(m.psi/c.vt)) -
      a.lit m.u * a.exp (m.psi/c.vt) + a.lit (cell c i).doping)

def electrons {α : Type} [Mul α] [Sub α] (a : Eval α)
    (c : Claim) (s : Certificate) (i : Nat) : α :=
  jn a c s (i+1) - jn a c s i - a.lit (volumeCharge c i * (cell c i).recombination)

def holes {α : Type} [Mul α] [Sub α] [Add α] (a : Eval α)
    (c : Claim) (s : Certificate) (i : Nat) : α :=
  jp a c s (i+1) - jp a c s i + a.lit (volumeCharge c i * (cell c i).recombination)

def current {α : Type} [Mul α] [Add α] (a : Eval α)
    (c : Claim) (s : Certificate) (e : Nat) : α :=
  jn a c s e + jp a c s e

theorem residual_sum (c : Claim) (s : Certificate) (t : Table) (i : Nat) :
    electrons (points t) c s i + holes (points t) c s i =
      current (points t) c s (i+1) - current (points t) c s i := by
  unfold electrons holes current
  grind

def within (i j : QInterval) : Bool := decide (j.lo ≤ i.lo ∧ i.hi ≤ j.hi)
def tol (x : Rat) : QInterval := ⟨-x, x⟩

def residuals (c : Claim) (s : Certificate) : Bool :=
  (List.range c.cells.length).all fun i =>
    within (poisson boxes c s i) (tol c.poissonTol) &&
    within (electrons boxes c s i) (tol c.continuityTol) &&
    within (holes boxes c s i) (tol c.continuityTol)

def terminal (c : Claim) (s : Certificate) : Bool :=
  (List.range c.meshDx.length).all fun e => within (current boxes c s e) c.currentDensity

structure Realizes (c : Claim) (s : Certificate) : Prop where
  valid : admissible c s = true
  interior : ∀ t, Enclosed t → ∀ i, i < c.cells.length →
    (tol c.poissonTol).Contains (poisson (points t) c s i) ∧
    (tol c.continuityTol).Contains (electrons (points t) c s i) ∧
    (tol c.continuityTol).Contains (holes (points t) c s i)
  currentBound : ∀ t, Enclosed t → ∀ e, e < c.meshDx.length →
    c.currentDensity.Contains (current (points t) c s e)

inductive Error where
  | budget | domain | residual | current
  deriving DecidableEq, Repr

def check (_ : ExecModel) (budget : Nat) (c : Claim) (s : Certificate) : JudgeVerdict Error :=
  if c.meshDx.length ≤ budget then
    if admissible c s then
      if residuals c s then
        if terminal c s then .ok else .refused .current
      else .refused .residual
    else .refused .domain
  else .refused .budget

private theorem check_iff (m : ExecModel) (b : Nat) (c : Claim) (s : Certificate) :
    check m b c s = .ok ↔ c.meshDx.length ≤ b ∧ admissible c s = true ∧
      residuals c s = true ∧ terminal c s = true := by
  unfold check
  grind

private theorem narrow {i j : QInterval} {x : Rat} (h : within i j = true)
    (hx : i.Contains x) : j.Contains x :=
  let ok : j.lo ≤ i.lo ∧ i.hi ≤ j.hi := of_decide_eq_true h
  ⟨Rat.le_trans ok.1 hx.1, Rat.le_trans hx.2 ok.2⟩


/-- Both carriers share this single rational edge coefficient. -/
theorem edgeBernoulli_enclosed {t : Table} (ht : Enclosed t) {c : Claim} {s : Certificate}
    {e : Nat} (h : edgeDomain c s e) :
    (boxes.bern (delta c s e)).Contains ((points t).bern (delta c s e)) := by
  obtain ⟨_, _, hlo, hhi⟩ := h
  exact ht.bern _ (by unfold Small; grind)

private theorem flux_mem {t : Table} (ht : Enclosed t) {c : Claim} {s : Certificate}
    {e : Nat} (h : edgeDomain c s e) :
    (jn boxes c s e).Contains (jn (points t) c s e) ∧
    (jp boxes c s e).Contains (jp (points t) c s e) := by
  have hb := edgeBernoulli_enclosed ht h
  obtain ⟨hl, hr, _, _⟩ := h
  have hp := ht.exp (-((node c s (e+1)).psi / c.vt)) (by unfold Small at *; grind)
  exact ⟨(contains_point _).mul ((ht.exp _ hl).mul hb), (contains_point _).mul (hp.mul hb)⟩

theorem check_sound {m : ExecModel} {b : Nat} {c : Claim} {s : Certificate}
    (h : check m b c s = .ok) : Realizes c s := by
  obtain ⟨_, ha, hr, hj⟩ := (check_iff m b c s).mp h
  have hm := Bool.and_eq_true_iff.mp ha
  have hlen : c.meshDx.length = c.cells.length + 1 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hm.1).2
  have hd : ∀ e, e < c.meshDx.length → edgeDomain c s e := fun e he =>
    of_decide_eq_true (List.all_eq_true.mp hm.2 e (List.mem_range.mpr he))
  refine ⟨ha, ?_, ?_⟩
  · intro t ht i hi
    have hi' := List.all_eq_true.mp hr i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true] at hi'
    have hl := hd i (by omega)
    have hn := hl.2.1
    have hp := ht.exp (-((node c s (i+1)).psi / c.vt)) (by unfold Small at hn ⊢; grind)
    obtain ⟨nl, pl⟩ := flux_mem ht hl
    obtain ⟨nr, pr⟩ := flux_mem ht (hd (i+1) (by omega))
    refine ⟨narrow hi'.1.1 ?_, narrow hi'.1.2 ?_, narrow hi'.2 ?_⟩
    · exact (contains_point _).sub ((contains_point _).mul
        ((((contains_point _).mul hp).sub
          ((contains_point _).mul (ht.exp _ hn))).add (contains_point _)))
    · exact (nr.sub nl).sub (contains_point _)
    · exact (pr.sub pl).add (contains_point _)
  · intro t ht e he
    obtain ⟨hn, hp⟩ := flux_mem ht (hd e he)
    exact narrow (List.all_eq_true.mp hj e (List.mem_range.mpr he)) (hn.add hp)

/-- All three interior balances hold simultaneously for the identical
approximation order, mesh, carrier fields and contact values. -/
theorem residuals_of_truncations {m : ExecModel} {b : Nat} {c : Claim} {s : Certificate}
    (h : check m b c s = .ok) (extra i : Nat) (hi : i < c.cells.length) :
    let t := points (truncations extra)
    admissible c s = true ∧
      (tol c.poissonTol).Contains (poisson t c s i) ∧
      (tol c.continuityTol).Contains (electrons t c s i) ∧
      (tol c.continuityTol).Contains (holes t c s i) :=
  ⟨(check_sound h).valid, (check_sound h).interior _ (truncations_enclosed extra) i hi⟩

/-- Every certified edge lies within the requested current band, uniformly in
the number of extra Taylor terms evaluated. -/
theorem current_of_truncations {m : ExecModel} {b : Nat} {c : Claim} {s : Certificate}
    (h : check m b c s = .ok) (extra e : Nat) (he : e < c.meshDx.length) :
    c.currentDensity.Contains (current (points (truncations extra)) c s e) :=
  (check_sound h).currentBound _ (truncations_enclosed extra) e he

/-! Closed witnesses only. The linear electron profile carries unit current at zero
field. Doping compensates the interior excess of electrons. -/
def slab : Claim :=
  ⟨1, 1, 1, 1, 1, [1, 1], [⟨1, 0⟩], ⟨0, 1, 1⟩, ⟨0, 3, 1⟩, 0, 0, .point 1⟩

def profile : Certificate := [⟨0, 2, 1⟩]

def changedDose : Claim := { slab with cells := [⟨2, 0⟩] }

theorem slab_domain : edgeDomain slab profile 0 := by decide +kernel

theorem slab_balance : Balance slab profile ⟨fun _ => 1, fun _ => 1⟩ 0 := by
  constructor <;> decide +kernel

theorem slab_ok : check .kernelOnly 2 slab profile = .ok := by
  apply (check_iff ..).mpr
  exact ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem dose_rejected : check .kernelOnly 2 changedDose profile = .refused .residual := by
  have h : admissible changedDose profile = true := by decide +kernel
  have hr : residuals changedDose profile = false := by decide +kernel
  rw [check, ite_eq_left (by decide), h, ite_eq_left rfl, hr, ite_eq_right (by decide)]

def wrongCurrent : Claim := { slab with currentDensity := .point 0 }

theorem wrong_current_rejected :
    check .kernelOnly 2 wrongCurrent profile = .refused .current := by
  obtain ⟨hb, ha, hr, _⟩ := (check_iff ..).mp slab_ok
  have h : admissible wrongCurrent profile = true := by decide +kernel
  have hfalse : terminal wrongCurrent profile = false := by decide +kernel
  have hres : residuals wrongCurrent profile = true := hr
  rw [check, ite_eq_left (by decide), h, ite_eq_left rfl, hres, ite_eq_left rfl, hfalse, ite_eq_right (by decide)]

end Slotboom

open Slotboom

def devsimDd1dKey : String := "devsim-dd1d@2"

def devsimDd1dJudgeSpec : JudgeSpec Claim Certificate Error where
  check := Slotboom.check
  Meaning c := ∃ s, Realizes c s
  sound := fun _ _ _ s h => ⟨s, check_sound h⟩
  mono_budget := by
    intro m b d c s hle h
    obtain ⟨hb, hs⟩ := (check_iff m b c s).mp h
    exact (check_iff m d c s).mpr ⟨Nat.le_trans hb hle, hs⟩
  mono_trust := fun _ _ _ _ _ _ h => h
  bindsClaim := by
    refine ⟨slab, changedDose, profile, ?_, ⟨.kernelOnly, 2, slab_ok⟩, ?_⟩
    · intro he
      have h := congrArg Claim.cells he
      exact (by decide : slab.cells ≠ changedDose.cells) h
    · intro m b h
      have hr := ((check_iff m b changedDose profile).mp h).2
      have ha := (check_iff .kernelOnly 2 changedDose profile).mpr ⟨by decide, hr⟩
      rw [dose_rejected] at ha
      contradiction
  inhabited_good := ⟨.kernelOnly, 2, slab, profile, slab_ok⟩
  planted_bad := ⟨.kernelOnly, 2, changedDose, profile, .residual, dose_rejected⟩

end Aurora.Hardware.Physics
