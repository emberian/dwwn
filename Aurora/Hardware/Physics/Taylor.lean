module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Hardware.Physics.Sos

/-!
# Centered polynomial models with certified value and derivative remainders

The forward sweep carries the dual number at each Horner step. The reverse sweep
stores the input to every multiply, propagates the scalar output adjoint and adds
all contributions to the shared variable. Each pass costs linear work. Interval
extensions need not agree as sets, since multiplication distributes over addition
only subdistributively for intervals. Their intersection encloses the same slope.

A general model needs separate bounds for its value and derivative errors. The
truncation constructor derives both for every finite polynomial and degree.
-/
@[expose] public section
namespace Aurora.Hardware.Physics

open QInterval (point contains_point)

/-- Return primal value and tangent with seed one. -/
def forwardAd {α : Type} [Mul α] [Add α] (lift : Rat → α) (x : α) :
    List Rat → α × α
  | [] => (lift 0, lift 0)
  | c :: cs =>
    let (v, dv) := forwardAd lift x cs
    (lift c + x * v, v + x * dv)

/-- Tape in pullback order, recording the right operand of each Horner product. -/
def hornerTape {α : Type} [Mul α] [Add α] (lift : Rat → α) (x : α) :
    List Rat → α × List α
  | [] => (lift 0, [])
  | c :: cs =>
    let (v, t) := hornerTape lift x cs
    (lift c + x * v, v :: t)

def pullback {α : Type} [Mul α] [Add α] (zero x : α) : α → List α → α
  | _, [] => zero
  | z, v :: t => z * v + pullback zero x (z * x) t

def reverseAd {α : Type} [Mul α] [Add α] (lift : Rat → α) (x : α) (cs : List Rat) : α :=
  pullback (lift 0) x (lift 1) (hornerTape lift x cs).2

theorem forwardAd_correct (cs : List Rat) (x : Rat) :
    forwardAd id x cs = (horner cs x, forwardDeriv cs x) := by
  induction cs with
  | nil => rfl
  | cons _ _ ih => rw [forwardAd, ih, horner, forwardDeriv]; rfl

theorem pullback_correct (cs : List Rat) (x : Rat) :
    (hornerTape id x cs).1 = horner cs x ∧
    ∀ z, pullback 0 x z (hornerTape id x cs).2 = z * forwardDeriv cs x := by
  induction cs with
  | nil => exact ⟨rfl, fun z => (Rat.mul_zero z).symm⟩
  | cons c cs ih =>
    constructor
    · simp only [hornerTape, id_eq, ih.1, horner]
    · intro z
      simp only [hornerTape, pullback, ih.1, ih.2, forwardDeriv, Rat.mul_add, Rat.mul_assoc]

theorem reverseAd_agrees_with_forwardDeriv (cs : List Rat) (x : Rat) :
    reverseAd id x cs = forwardDeriv cs x := by
  simpa only [reverseAd, id_eq, Rat.one_mul] using (pullback_correct cs x).2 1

variable {i : QInterval} {x : Rat}

theorem forwardAd_encloses (cs : List Rat) (hx : i.Contains x) :
    (forwardAd point i cs).1.Contains (horner cs x) ∧
    (forwardAd point i cs).2.Contains (forwardDeriv cs x) := by
  induction cs with
  | nil => exact ⟨contains_point 0, contains_point 0⟩
  | cons c cs ih =>
    rw [forwardAd, horner, forwardDeriv]
    exact ⟨(contains_point c).add (hx.mul ih.1), ih.1.add (hx.mul ih.2)⟩

theorem pullback_encloses (cs : List Rat) (hx : i.Contains x) :
    (hornerTape point i cs).1.Contains (horner cs x) ∧
    ∀ {j : QInterval} {z : Rat}, j.Contains z →
      (pullback (point 0) i j (hornerTape point i cs).2).Contains (z * forwardDeriv cs x) := by
  induction cs with
  | nil =>
    refine ⟨contains_point 0, ?_⟩
    intro j z _
    rw [forwardDeriv, Rat.mul_zero]
    exact contains_point 0
  | cons c cs ih =>
    rw [hornerTape, horner, forwardDeriv]
    refine ⟨(contains_point c).add (hx.mul ih.1), ?_⟩
    intro j z hz
    rw [Rat.mul_add, ← Rat.mul_assoc]
    exact (hz.mul ih.1).add (ih.2 (hz.mul hx))

theorem reverseAd_encloses (cs : List Rat) (hx : i.Contains x) :
    (reverseAd point i cs).Contains (forwardDeriv cs x) := by
  simpa only [reverseAd, Rat.one_mul] using (pullback_encloses cs hx).2 (contains_point 1)

/-- Keep the better endpoint of each independently propagated bound. -/
def QInterval.inter (a b : QInterval) : QInterval :=
  ⟨if a.lo ≤ b.lo then b.lo else a.lo, if a.hi ≤ b.hi then a.hi else b.hi⟩

theorem QInterval.Contains.inter {j : QInterval} (hx : i.Contains x) (hy : j.Contains x) :
    (i.inter j).Contains x := by
  simp only [Contains, QInterval.inter]
  constructor
  · split
    · exact hy.1
    · exact hx.1
  · split
    · exact hx.2
    · exact hy.2

structure TaylorModel (d : Nat) where
  coeffs : List Rat
  degreeBound : coeffs.length ≤ d + 1
  center : Rat
  domain : QInterval
  rem : QInterval
  derivRem : QInterval
  deriving Repr

variable {d : Nat}

/-- An enclosure for the function and its supplied slope. Analytic error bounds for
nonpolynomial functions must be justified separately by the caller. -/
def TaylorModel.Models (m : TaylorModel d) (f df : Rat → Rat) : Prop :=
  ∀ x, m.domain.Contains x →
    m.rem.Contains (f x - horner m.coeffs (x - m.center)) ∧
    m.derivRem.Contains (df x - forwardDeriv m.coeffs (x - m.center))

def evalTaylorAd (m : TaylorModel d) : QInterval × QInterval :=
  let dx := m.domain - point m.center
  let (v, dv) := forwardAd point dx m.coeffs
  (v + m.rem, dv.inter (reverseAd point dx m.coeffs) + m.derivRem)

def evalTaylorModelRange (m : TaylorModel d) : QInterval :=
  (forwardAd point (m.domain - point m.center) m.coeffs).1 + m.rem

theorem evalTaylorModelRange_encloses {m : TaylorModel d} {f df : Rat → Rat}
    (hm : m.Models f df) (hx : m.domain.Contains x) :
    (evalTaylorModelRange m).Contains (f x) := by
  have hv := (forwardAd_encloses m.coeffs (hx.sub (contains_point m.center))).1
  have h := hv.add (hm x hx).1
  rw [Rat.add_comm, Rat.sub_add_cancel] at h
  exact h

theorem evalTaylorAd_encloses {m : TaylorModel d} {f df : Rat → Rat}
    (hm : m.Models f df) (hx : m.domain.Contains x) :
    (evalTaylorAd m).1.Contains (f x) ∧ (evalTaylorAd m).2.Contains (df x) := by
  have hdx := hx.sub (contains_point m.center)
  have hf := (forwardAd_encloses m.coeffs hdx).2
  have hr := reverseAd_encloses m.coeffs hdx
  have h := (hf.inter hr).add (hm x hx).2
  rw [Rat.add_comm, Rat.sub_add_cancel] at h
  exact ⟨evalTaylorModelRange_encloses hm hx, h⟩

/-- After keeping n coefficients, propagate the discarded tail through each
remaining Horner multiplication, tracking its derivative by the product rule. -/
def discarded (i : QInterval) : Nat → List Rat → QInterval × QInterval
  | 0, cs => forwardAd point i cs
  | _ + 1, [] => (point 0, point 0)
  | n + 1, _ :: cs =>
    let (v, dv) := discarded i n cs
    (i * v, v + i * dv)

private theorem subZero (x : Rat) : x - 0 = x := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

theorem discarded_encloses (hx : i.Contains x) (n : Nat) (cs : List Rat) :
    (discarded i n cs).1.Contains (horner cs x - horner (cs.take n) x) ∧
    (discarded i n cs).2.Contains (forwardDeriv cs x - forwardDeriv (cs.take n) x) := by
  induction n generalizing cs with
  | zero =>
    simp only [List.take_zero, horner, forwardDeriv, subZero, discarded]
    exact forwardAd_encloses cs hx
  | succ n ih =>
    cases cs with
    | nil =>
      simp only [List.take_nil, horner, forwardDeriv, subZero]
      exact ⟨contains_point 0, contains_point 0⟩
    | cons c cs =>
      have h := ih cs
      rw [List.take_succ_cons, horner, horner, forwardDeriv, forwardDeriv]
      have distribute (a b u v : Rat) :
          (a + x * u) - (b + x * v) = (a - b) + x * (u - v) := by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.mul_add, Rat.mul_neg,
          Rat.add_assoc]
        rw [Rat.add_left_comm (x * u)]
      rw [distribute c c, Rat.sub_self, Rat.zero_add, distribute]
      exact ⟨hx.mul h.1, h.1.add (hx.mul h.2)⟩

def truncatePolynomial (cs : List Rat) (center : Rat) (domain : QInterval) (d : Nat) :
    TaylorModel d :=
  let r := discarded (domain - point center) (d + 1) cs
  ⟨cs.take (d + 1), List.length_take_le _ _, center, domain, r.1, r.2⟩

theorem truncatePolynomial_models (cs : List Rat) (center : Rat) (domain : QInterval) (d : Nat) :
    (truncatePolynomial cs center domain d).Models
      (fun x => horner cs (x - center)) (fun x => forwardDeriv cs (x - center)) := by
  intro x hx
  exact discarded_encloses (hx.sub (contains_point center)) (d + 1) cs

/-- Evaluate a control certificate polynomial and bound its symbolic slope.
The supplied grid density is used only for outward endpoint rounding. -/
def encloseSosPolynomial (p : Sos.Poly) (domain : QInterval) (d : Nat) (density : Rat) :
    QInterval × QInterval :=
  let (v, dv) := evalTaylorAd (truncatePolynomial p 0 domain d)
  (v.outward density, dv.outward density)

theorem encloseSosPolynomial_sound (p : Sos.Poly) (d : Nat) (density : Rat)
    (hx : i.Contains x) :
    (encloseSosPolynomial p i d density).1.Contains (horner p x) ∧
    (encloseSosPolynomial p i d density).2.Contains (horner (Sos.deriv p) x) := by
  have h := evalTaylorAd_encloses (truncatePolynomial_models p 0 i d) hx
  simp only [subZero] at h
  rw [Sos.eval_deriv]
  exact ⟨h.1.outward density, h.2.outward density⟩

/-- Upper bound on the magnitude of the controller gain throughout a nonempty
operating interval. Reject malformed intervals and nonpositive grid densities. -/
def checkTaylorGain (p : Sos.Poly) (domain : QInterval) (d : Nat)
    (density : Rat) (limit : Aurora.Prelude.ExactRat) : Bool :=
  let dv := (encloseSosPolynomial p domain d density).2
  let bound := (QInterval.ofExact limit).hi
  decide (domain.lo ≤ domain.hi ∧ 0 < density ∧ -bound ≤ dv.lo ∧ dv.hi ≤ bound)

theorem checkTaylorGain_mono (p : Sos.Poly) (i : QInterval) (d : Nat) (density : Rat)
    {a b : Aurora.Prelude.ExactRat} (hab : a.le b)
    (ok : checkTaylorGain p i d density a = true) :
    checkTaylorGain p i d density b = true := by
  have he : (QInterval.ofExact a).hi ≤ (QInterval.ofExact b).hi :=
    (QInterval.ofExact_le_iff a b).mpr hab
  unfold checkTaylorGain at ok ⊢
  have h := of_decide_eq_true ok
  exact decide_eq_true ⟨h.1, h.2.1, Rat.le_trans (Rat.neg_le_neg he) h.2.2.1,
    Rat.le_trans h.2.2.2 he⟩

theorem checkTaylorGain_sound (p : Sos.Poly) (d : Nat) (density : Rat)
    (limit : Aurora.Prelude.ExactRat) (ok : checkTaylorGain p i d density limit = true)
    (hx : i.Contains x) :
    -((limit.num : Rat) / (limit.den : Rat)) ≤ horner (Sos.deriv p) x ∧
    horner (Sos.deriv p) x ≤ (limit.num : Rat) / (limit.den : Rat) := by
  unfold checkTaylorGain at ok
  have h := of_decide_eq_true ok
  have hd := (encloseSosPolynomial_sound p d density hx).2
  exact ⟨Rat.le_trans h.2.2.1 hd.1, Rat.le_trans hd.2 h.2.2.2⟩

/-- Tightening the gain below even one observed slope forces rejection, including
when the offending term lies entirely in the discarded Taylor tail. -/
theorem taylor_gain_undersized_rejected (p : Sos.Poly) (d : Nat) (density : Rat)
    (limit : Aurora.Prelude.ExactRat) (hx : i.Contains x)
    (h : (limit.num : Rat) / (limit.den : Rat) < horner (Sos.deriv p) x) :
    checkTaylorGain p i d density limit = false := by
  cases ok : checkTaylorGain p i d density limit with
  | false => rfl
  | true =>
    exact False.elim (Rat.not_le.mpr h (checkTaylorGain_sound p d density limit ok hx).2)

private theorem square_le_upper {x r : Rat} (hr : 0 < r) (h : x * x ≤ r * r) : x ≤ r := by
  apply Rat.not_lt.mp
  intro hx
  have hx0 := Rat.le_trans (Rat.le_of_lt hr) (Rat.le_of_lt hx)
  have le := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hx) hx0
  exact Rat.not_le.mpr hx (Rat.le_of_mul_le_mul_left (Rat.le_trans le h) hr)

/-- Bind the Taylor gain check to the exact command polynomial from the SOS
feedback loop. The barrier's certified current envelope determines the entire
interval for the derivative check, so no narrower domain can be substituted. -/
def checkGainLimitedLoop (L R dt : Rat) (f : Sos.Feedback)
    (v b : Sos.Poly) (limit ε γ α : Rat) (energy barrier : Sos.Shield)
    (degree : Nat) (density : Rat) (gain : Aurora.Prelude.ExactRat) : Bool :=
  checkLoopShield L R dt f v b limit ε γ α energy barrier &&
  checkTaylorGain f.command ⟨-limit, limit⟩ degree density gain

theorem checkGainLimitedLoop_sound (L R dt : Rat) (f : Sos.Feedback)
    (v b : Sos.Poly) (limit ε γ α : Rat) (energy barrier : Sos.Shield)
    (degree : Nat) (density : Rat) (gain : Aurora.Prelude.ExactRat)
    (ok : checkGainLimitedLoop L R dt f v b limit ε γ α energy barrier degree density gain = true) :
    0 < horner b 0 ∧
    ∀ x, 0 ≤ horner b x →
      ((⟨-limit, limit⟩ : QInterval).Contains x ∧
        -(QInterval.ofExact gain).hi ≤ forwardDeriv f.command x ∧
        forwardDeriv f.command x ≤ (QInterval.ofExact gain).hi) ∧
      (horner b x = 0 → 0 ≤ forwardDeriv b x * Sos.slope L R dt f x) ∧
      (x ≠ 0 → 0 < horner v x ∧ forwardDeriv v x * Sos.slope L R dt f x < 0) := by
  obtain ⟨loop, adjoint⟩ := Bool.and_eq_true_iff.mp ok
  have hr := (checkSosCbf_sound _ _ _ _ _ _ _ _ (Bool.and_eq_true_iff.mp loop).2).2.1.1
  obtain ⟨h0, _, _, safe⟩ := checkLoopShield_sound _ _ _ _ _ _ _ _ _ _ _ _ loop
  refine ⟨h0, ?_⟩
  intro x hx
  obtain ⟨hsq, hflow⟩ := safe x hx
  have hneg : -x * -x ≤ limit * limit := by
    rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
  have hb : (⟨-limit, limit⟩ : QInterval).Contains x :=
    ⟨Rat.neg_le_iff.mpr (square_le_upper hr hneg), square_le_upper hr hsq⟩
  have hgain := checkTaylorGain_sound _ _ _ _ adjoint hb
  rw [Sos.eval_deriv] at hgain
  exact ⟨⟨hb, hgain⟩, hflow⟩

/-- A zero-degree truncation retains the whole quadratic in the remainder.
At the right endpoint the derivative is four, so a bound of three must fail. -/
theorem quadratic_tail_witness :
    (truncatePolynomial [0, 0, 1] 0 ⟨1, 2⟩ 0).Models
      (fun x => horner [0, 0, 1] (x - 0)) (fun x => forwardDeriv [0, 0, 1] (x - 0)) ∧
    (truncatePolynomial [0, 0, 1] 0 ⟨1, 2⟩ 0).domain.Contains 2 ∧
    checkTaylorGain [0, 0, 1] ⟨1, 2⟩ 0 8 ⟨4, 1, by decide⟩ = true ∧
    checkTaylorGain [0, 0, 1] ⟨1, 2⟩ 0 8 ⟨3, 1, by decide⟩ = false := by
  refine ⟨truncatePolynomial_models _ _ _ _, ?_⟩
  decide +kernel

end Aurora.Hardware.Physics
