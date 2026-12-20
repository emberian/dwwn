module
/- Released under the GNU Affero General Public License v3.0. -/

public import AuroraSoundness.ConcreteFields
public import AuroraSoundness.LatticeAndProbGhost
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Primality

/-! # Mirror testing, DEEP selection and statistical hiding on finite spaces -/

public section
noncomputable section
namespace AuroraSoundness
open Finset
open scoped NNRat

section Mirror
open MvPolynomial
variable {F : Type} [CommRing F] {w : ℕ}

theorem mvPolynomial_schwartz_zippel_card_le [IsDomain F] [DecidableEq F]
    {D : ℕ} (P : MvPolynomial (Fin w) F) (hp : P ≠ 0) (hD : P.totalDegree ≤ D)
    (S : Finset F) :
    ((Fintype.piFinset fun _ : Fin w => S).filter fun r => eval r P = 0).card ≤
      D * S.card^(w-1) := by
  have h := schwartz_zippel_totalDegree hp S
  cases w with
  | zero =>
    have he : (Fintype.piFinset fun _ : Fin 0 => S).filter (fun r => eval r P = 0) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      apply hp
      have hC : ∀ Q : MvPolynomial (Fin 0) F, C (eval x Q) = Q := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C => simp
        | add _ _ ih ig => simp [ih, ig]
        | mul_X _ i => exact Fin.elim0 i
      rw [← hC P, (mem_filter.mp hx).2, map_zero]
    rw [he, card_empty]; exact Nat.zero_le _
  | succ w =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · have he : (Fintype.piFinset fun _ : Fin (w+1) => (∅ : Finset F)) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        exact notMem_empty _ ((Fintype.mem_piFinset.mp hx) 0)
      simp [he]
    have pos : (0 : ℚ≥0) < S.card := Nat.cast_pos.mpr hs.card_pos
    rw [div_le_div_iff₀ (pow_pos pos _) pos, pow_succ, ← mul_assoc] at h
    have hn := le_of_mul_le_mul_right h pos
    simp only [Nat.add_sub_cancel]
    refine le_trans ?_ (Nat.mul_le_mul_right _ hD)
    exact_mod_cast hn

/-- Boolean Lagrange interpolation. The second argument allows simultaneous substitution. -/
def hotwireMLE (e : (Fin w → Bool) → F) (x : Fin w → MvPolynomial (Fin w) F) :=
  ∑ v, C (e v) * ∏ i, if v i then x i else 1 - x i

def mirrorProduct (x : Fin w → F) : F := ∏ i, x i * (1 - x i)

private theorem mle_vertex (e : (Fin w → Bool) → F) (v : Fin w → Bool)
    (p : Fin w → MvPolynomial (Fin w) F) (r : Fin w → F)
    (h : ∀ i, eval r (p i) = if v i then 1 else 0) :
    eval r (hotwireMLE e p) = e v := by
  simp only [hotwireMLE, map_sum, map_mul, map_prod, apply_ite (eval r), map_sub, map_one,
    eval_C, h]
  rw [sum_eq_single v]
  · rw [prod_eq_one (fun i _ => by cases v i <;> simp), mul_one]
  · intro u _ hu
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    rw [prod_eq_zero (mem_univ i) (by cases h₁ : u i <;> cases h₂ : v i <;> simp_all), mul_zero]
  · simp

private theorem mirror_ne_zero [IsDomain F] :
    mirrorProduct (X : Fin w → MvPolynomial (Fin w) F) ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (X_ne_zero i) ?_
  intro h
  have e := congrArg (eval (fun _ => (0 : F))) h
  simp at e

/-- Restrict one coordinate to zero in the polynomial ring. One factor vanishes
identically on this face, killing either this face or its opposite in the table. -/
private theorem support_side [IsDomain F] (e : (Fin w → Bool) → F)
    (h : hotwireMLE e X * hotwireMLE e (fun i => 1 - X i) = mirrorProduct X)
    (i : Fin w) : ∃ b : Bool, ∀ v, e v ≠ 0 → v i = b := by
  let p : Fin w → MvPolynomial (Fin w) F := fun j => if j = i then 0 else X j
  have hz : mirrorProduct p = 0 :=
    prod_eq_zero (mem_univ i) (by simp [p])
  have h' := congrArg (eval₂Hom C p) h
  simp only [hotwireMLE, mirrorProduct, map_mul, map_sum, map_prod, map_sub, map_one,
    apply_ite (eval₂Hom C p), eval₂Hom_C, eval₂Hom_X'] at h'
  change hotwireMLE e p * hotwireMLE e (fun j => 1 - p j) = mirrorProduct p at h'
  rw [hz, mul_eq_zero] at h'
  rcases h' with h₀|h₁
  · refine ⟨true, fun v hv => ?_⟩
    cases hi : v i with
    | true => rfl
    | false =>
      apply False.elim
      apply hv
      let r := fun j => if v j then (1 : F) else 0
      rw [← mle_vertex e v p r (by
        intro j; by_cases hj : j = i
        · subst j; simp [p, hi]
        · simp [p, hj, r]), h₀, map_zero]
  · refine ⟨false, fun v hv => ?_⟩
    cases hi : v i with
    | false => rfl
    | true =>
      apply False.elim
      apply hv
      let r := fun j => if v j then (0 : F) else 1
      rw [← mle_vertex e v (fun j => 1 - p j) r (by
        intro j; by_cases hj : j = i
        · subst j; simp [p, hi]
        · cases hvj : v j <;> simp [p, hj, r, hvj]), h₁, map_zero]

private theorem signed_product (y : Fin w → Bool) (s : F) :
    let e := fun v => if v = y then s else 0
    hotwireMLE e X * hotwireMLE e (fun i => 1 - X i) =
      C (s^2) * mirrorProduct X := by
  intro e
  have he (x : Fin w → MvPolynomial (Fin w) F) :
      hotwireMLE e x = C s * ∏ i, if y i then x i else 1 - x i := by
    unfold hotwireMLE
    rw [sum_eq_single y]
    · simp [e]
    · intro v _ hv; simp [e, hv]
    · simp
  rw [he, he, mul_mul_mul_comm, ← prod_mul_distrib, map_pow, sq]
  congr 1
  exact prod_congr rfl fun i _ => by cases y i <;> simp [mul_comm]

/-- Hotwire Lemma 4.1 as a formal polynomial identity, including width zero. -/
theorem hotwire_mirror_iff_signed_unit_basis [IsDomain F] (e : (Fin w → Bool) → F) :
    hotwireMLE e X * hotwireMLE e (fun i => 1 - X i) = mirrorProduct X ↔
    ∃ y : Fin w → Bool, ∃ s : F, s^2 = 1 ∧ e = fun v => if v = y then s else 0 := by
  constructor
  · intro h
    choose y hy using support_side e h
    have he : e = fun v => if v = y then e y else 0 := by
      funext v
      split
      · exact congrArg e ‹v = y›
      · by_contra hn
        exact ‹v ≠ y› (funext fun i => hy i v hn)
    refine ⟨y, e y, ?_, he⟩
    have hh := signed_product y (e y)
    dsimp only at hh
    rw [← he, h] at hh
    apply (C_injective (σ := Fin w))
    rw [map_one]
    exact mul_right_cancel₀ mirror_ne_zero (hh.symm.trans (one_mul _).symm)
  · rintro ⟨y,s,hs,rfl⟩
    exact (signed_product y s).trans (by rw [hs, map_one, one_mul])

theorem hotwire_char_two [IsDomain F] [CharP F 2] (e : (Fin w → Bool) → F)
    (h : hotwireMLE e X * hotwireMLE e (fun i => 1 - X i) = mirrorProduct X) :
    ∃ y : Fin w → Bool, e = fun v => if v = y then 1 else 0 := by
  obtain ⟨y,s,hs,he⟩ := (hotwire_mirror_iff_signed_unit_basis e).mp h
  have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  have heq : s = 1 := by
    rcases sq_eq_one_iff.mp hs with h1 | h1
    · exact h1
    · exact h1.trans (neg_eq_iff_add_eq_zero.mpr (by rw [one_add_one_eq_two, h2]))
  exact ⟨y, heq ▸ he⟩

theorem hotwire_weight_one [IsDomain F] (e : (Fin w → Bool) → F)
    (h : hotwireMLE e X * hotwireMLE e (fun i => 1 - X i) = mirrorProduct X)
    (hsum : ∑ v, e v = 1) :
    ∃ y : Fin w → Bool, e = fun v => if v = y then 1 else 0 := by
  obtain ⟨y,s,_,rfl⟩ := (hotwire_mirror_iff_signed_unit_basis e).mp h
  have hs : s = 1 := by simpa using hsum
  exact ⟨y, by rw [hs]⟩

open Aurora.Core.Syntax Aurora.Proof.FoldCore

theorem hotwire_one_hot_gf2_64 (e : (Fin w → Bool) → GF2_64)
    (h : hotwireMLE e X * hotwireMLE e (fun i => 1 - X i) = mirrorProduct X) :
    ∃ y : Fin w → Bool, e = fun v => if v = y then 1 else 0 :=
  hotwire_char_two e h

theorem hotwire_one_hot_gf2_192 (e : (Fin w → Bool) → GF2_192)
    (h : hotwireMLE e X * hotwireMLE e (fun i => 1 - X i) = mirrorProduct X) :
    ∃ y : Fin w → Bool, e = fun v => if v = y then 1 else 0 :=
  hotwire_char_two e h

theorem hotwire_one_hot_gf2_256 (e : (Fin w → Bool) → GF2_256)
    (h : hotwireMLE e X * hotwireMLE e (fun i => 1 - X i) = mirrorProduct X) :
    ∃ y : Fin w → Bool, e = fun v => if v = y then 1 else 0 :=
  hotwire_char_two e h

theorem hotwire_one_hot_fp61 (e : (Fin w → Bool) → Fp61)
    (h : hotwireMLE e X * hotwireMLE e (fun i => 1 - X i) = mirrorProduct X)
    (hsum : ∑ v, e v = 1) :
    ∃ y : Fin w → Bool, e = fun v => if v = y then 1 else 0 :=
  hotwire_weight_one e h hsum

private theorem mle_degree [IsDomain F] (e : (Fin w → Bool) → F)
    (p : Fin w → MvPolynomial (Fin w) F) (hp : ∀ i, (p i).totalDegree ≤ 1) :
    (hotwireMLE e p).totalDegree ≤ w := by
  refine totalDegree_finsetSum_le fun v _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (b := ∑ _ : Fin w, (1 : ℕ)) ?_ (by simp))
  refine sum_le_sum fun i _ => ?_
  split
  · exact hp i
  · exact (totalDegree_sub _ _).trans (max_le (by simp) (hp i))

theorem hotwire_mirror_probability [IsDomain F] [Fintype F] [DecidableEq F]
    (e : (Fin w → Bool) → F)
    (h : ¬ ∃ y : Fin w → Bool, ∃ s : F, s^2 = 1 ∧ e = fun v => if v = y then s else 0) :
    ((univ.filter fun r : Fin w → F => eval r (hotwireMLE e X) *
        eval (fun i => 1 - r i) (hotwireMLE e X) = mirrorProduct r).card : ℚ) /
        Fintype.card (Fin w → F) ≤ (2 * w : ℚ) / Fintype.card F := by
  let P := hotwireMLE e X * hotwireMLE e (fun i => 1 - X i) - mirrorProduct X
  have hn : P ≠ 0 := sub_ne_zero.mpr (mt (hotwire_mirror_iff_signed_unit_basis e).mp h)
  have hx (i : Fin w) : (X i : MvPolynomial (Fin w) F).totalDegree ≤ 1 := (totalDegree_X i).le
  have hy (i : Fin w) : (1 - X i : MvPolynomial (Fin w) F).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (by simp) (hx i))
  have hd : P.totalDegree ≤ 2*w := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [two_mul]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add (mle_degree e X hx) (mle_degree e _ hy))
    · refine (totalDegree_finsetProd _ _).trans ?_
      exact (sum_le_sum (s := univ) fun i _ =>
        (totalDegree_mul _ _).trans (Nat.add_le_add (hx i) (hy i))).trans (by simp [mul_comm])
  have hz := schwartz_zippel_totalDegree hn univ
  rw [Fintype.piFinset_univ, card_univ] at hz
  have hp : (0 : ℚ≥0) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_div_iff₀ (pow_pos hp _) hp] at hz
  have hnat : (univ.filter fun r => eval r P = 0).card * Fintype.card F ≤
      2 * w * Fintype.card F ^ w := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ hd)
    exact_mod_cast hz
  have he (r : Fin w → F) : eval r P = 0 ↔ eval r (hotwireMLE e X) *
      eval (fun i => 1 - r i) (hotwireMLE e X) = mirrorProduct r := by
    simp only [P, hotwireMLE, mirrorProduct, map_sum, map_mul, map_prod, map_sub, map_one,
      eval_C, eval_X, apply_ite (eval r), apply_ite (eval (fun i => 1 - r i)), sub_eq_zero]
  simp_rw [he] at hnat
  rw [div_le_div_iff₀ (by positivity) (by positivity), Fintype.card_fun, Fintype.card_fin]
  exact_mod_cast hnat

/-- LSB-first table addresses follow the same even/odd recursion as FoldCore. -/
@[expose] def hotwireIndex : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n+1, v => 2 * hotwireIndex (n := n) (fun i => v i.succ) + (v 0).toNat

private theorem mle_eval_sum (e : (Fin w → Bool) → F) (r : Fin w → F) :
    eval r (hotwireMLE e X) =
      ∑ v, e v * ∏ i, if v i then r i else 1 - r i := by
  simp only [hotwireMLE, map_sum, map_mul, map_prod, eval_C, apply_ite (eval r),
    map_sub, map_one, eval_X]

/-- The executable recurrence computes the evaluation appearing in the mirror test. -/
theorem hotwire_mleTable_eval {R : Type} (A : Aurora.Proof.MBP.CommRingModel R) :
    let _ : CommRing R := commRingOfModel A
    ∀ {n : ℕ} (f : ℕ → R) (r : Fin n → R),
    mleTable A n f (List.ofFn r) = eval r (hotwireMLE (fun v => f (hotwireIndex v)) X) := by
  intro _ n
  induction n with
  | zero =>
    intro f r
    rw [mle_eval_sum, Fintype.sum_unique]
    simp [hotwireIndex, mleTable]
  | succ n ih =>
    intro f r
    rw [List.ofFn_succ, mleTable, ih, ih, mle_eval_sum, mle_eval_sum, mle_eval_sum]
    change (1 - r 0) * _ + r 0 * _ = _
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)), Fintype.sum_prod_type,
      Fintype.sum_bool, add_comm, mul_sum, mul_sum]
    congr 1 <;> refine sum_congr rfl fun v _ => ?_ <;>
      simp only [Fin.consEquiv_apply, hotwireIndex, Fin.cons_zero, Fin.cons_succ,
        Fin.prod_univ_succ, Bool.toNat_false, Bool.toNat_true, Nat.add_zero,
        Bool.false_eq_true, ite_false, ite_true] <;> ring

theorem hotwire_mirror_rhs_eval {R : Type} (A : Aurora.Proof.MBP.CommRingModel R) :
    let _ : CommRing R := commRingOfModel A
    ∀ {n : ℕ} (r : Fin n → R), hotwireMirrorRhs A (List.ofFn r) = mirrorProduct r := by
  intro _ n r
  have aux : ∀ {k : ℕ} (v : Fin k → R) (a : R),
      (List.ofFn v).foldl (fun acc x => acc * (x * (1 - x))) a = a * mirrorProduct v := by
    intro k
    induction k with
    | zero => intro v a; simp [mirrorProduct]
    | succ k ih =>
      intro v a
      rw [List.ofFn_succ, List.foldl_cons, ih]
      simp only [mirrorProduct, Fin.prod_univ_succ, mul_assoc]
  exact (aux r 1).trans (one_mul _)

end Mirror

section Selection
open Polynomial
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {B m k : ℕ}

/-- For each point the prover can choose a new claim before the row weights are drawn. -/
def rowFailures (d : Fin B → Fin m → F) : Finset (Fin m → F) :=
  univ.filter fun g => ∃ i, d i ≠ 0 ∧ ∑ j, g j * d i j = 0

private theorem row_bound (d : Fin B → Fin m → F) :
    ((rowFailures d).card : ℚ) / Fintype.card (Fin m → F) ≤ (B : ℚ) / Fintype.card F := by
  let E := fun i => univ.filter fun g : Fin m → F => d i ≠ 0 ∧ ∑ j, g j * d i j = 0
  have h : rowFailures d = univ.biUnion E := by ext; simp [rowFailures, E]
  rw [h]
  calc
    _ ≤ ((∑ i, (E i).card : ℕ) : ℚ) / Fintype.card (Fin m → F) :=
      div_le_div_of_nonneg_right (by exact_mod_cast card_biUnion_le) (by positivity)
    _ ≤ ∑ _ : Fin B, 1 / (Fintype.card F : ℚ) := by
      rw [Nat.cast_sum, div_eq_mul_inv, sum_mul]
      refine sum_le_sum fun i _ => ?_
      by_cases hi : d i = 0
      · simp [E, hi]
      · simpa [E, hi, div_eq_mul_inv] using (innerProduct_hash_collision_prob_eq_inv_card (d i) hi 0).le
    _ = _ := by simp [div_eq_mul_inv]

def pinFailures (L : Fin B → Fin m → F[X]) (S : Finset F) :=
  S.filter fun a => ∃ i j : Fin B, i < j ∧
    (fun r => (L i r).eval a) = (fun r => (L j r).eval a)

/-- Joint bad probability, written by conditioning on the first draw. -/
def selectionError (L : Fin B → Fin m → F[X]) (claim : F → Fin m → F) (S : Finset F) : ℚ :=
  (∑ a ∈ S, if a ∈ pinFailures L S then 1 else
    ((rowFailures (fun i j => (L i j).eval a - claim a j)).card : ℚ) /
      Fintype.card (Fin m → F)) / S.card

theorem liftWhir_lemmaA7_ood_bound (L : Fin B → Fin m → F[X])
    (hinj : Function.Injective L) (hd : ∀ i j, (L i j).natDegree < k)
    (claim : F → Fin m → F) (S : Finset F) (hs : S.Nonempty) :
    selectionError L claim S ≤
      (((B.choose 2 * (k-1) : ℕ) : ℚ) / S.card + (B : ℚ) / Fintype.card F) := by
  have hp : (pinFailures L S).card ≤ B.choose 2 * (k-1) := by
    rw [Nat.choose_two_right]
    exact deep_ood_list_pinning_union_bound L hinj hd S
  have hpos : (0 : ℚ) < S.card := Nat.cast_pos.mpr hs.card_pos
  unfold selectionError
  calc
    _ ≤ (∑ a ∈ S, ((if a ∈ pinFailures L S then (1 : ℚ) else 0) +
        (B : ℚ) / Fintype.card F)) / S.card := by
      refine div_le_div_of_nonneg_right (sum_le_sum fun a _ => ?_) hpos.le
      split
      · exact le_add_of_nonneg_right (by positivity)
      · rw [zero_add]; exact row_bound _
    _ = ((pinFailures L S).card : ℚ) / S.card + (B : ℚ) / Fintype.card F := by
      have he : S.filter (· ∈ pinFailures L S) = pinFailures L S := by
        ext; simp [pinFailures]
      rw [sum_add_distrib, sum_boole, he, sum_const, nsmul_eq_mul, add_div,
        mul_div_cancel_left₀ _ hpos.ne']
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right (by exact_mod_cast hp) hpos.le) le_rfl

theorem liftWhir_lemmaA7_combined_bound (L : Fin B → Fin m → F[X])
    (hinj : Function.Injective L) (hd : ∀ i j, (L i j).natDegree < k)
    (claim : F → Fin m → F) :
    selectionError L claim univ ≤
      (((B.choose 2 * (k-1) + B : ℕ) : ℚ) / Fintype.card F) := by
  rw [Nat.cast_add, add_div]
  simpa using liftWhir_lemmaA7_ood_bound L hinj hd claim univ univ_nonempty
/-- The actual out-of-domain sampler has denominator q minus the domain size. -/
theorem liftWhir_lemmaA7_outside_domain (L : Fin B → Fin m → F[X])
    (hinj : Function.Injective L) (hd : ∀ i j, (L i j).natDegree < k)
    (claim : F → Fin m → F) (D : Finset F) (hD : D.card < Fintype.card F) :
    selectionError L claim Dᶜ ≤
      ((B.choose 2 * (k-1) : ℕ) : ℚ) / (Fintype.card F - D.card : ℕ) +
        (B : ℚ) / Fintype.card F := by
  rw [← card_compl]
  exact liftWhir_lemmaA7_ood_bound L hinj hd claim _ (card_pos.mp (by
    rw [card_compl]; exact Nat.sub_pos_of_lt hD))

open Aurora.Proof.MoeFold in
/-- The linear bad event is precisely the folded DEEP equation on pre-lift rows. -/
theorem liftWhir_row_equation {R : Type} (A : Aurora.Proof.MBP.CommRingModel R)
    (U : LiftWhirPreLift R m k) (g c : Fin m → R) :
    let _ : CommRing R := commRingOfModel A
    innerVec A (U.onlineFoldRow A g) U.dAlpha = innerVec A g c ↔
      ∑ i, g i * (U.oodVec A i - c i) = 0 := by
  intro _
  rw [moeFold_innerVec_eq_univ_sum, moeFold_innerVec_eq_univ_sum]
  simp only [LiftWhirPreLift.onlineFoldRow, LiftWhirPreLift.oodVec, matVec,
    moeFold_innerVec_eq_univ_sum, mbp_finSum_eq_univ_sum, mul_sub, sum_sub_distrib, sub_eq_zero]
  simp only [← commRingOfModel_mul, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

end Selection

section Hash
variable {R H Y : Type} [Fintype R] [Fintype H] [Fintype Y] [DecidableEq Y]
  [Nonempty H] [Nonempty Y]

/-- Average over uniform keys of the TV distance from uniform output. -/
def hashTV (P : R → ℚ) (hash : H → R → Y) : ℚ :=
  (∑ h, ∑ y, |(∑ r with hash h r = y, P r) - (Fintype.card Y : ℚ)⁻¹|) /
    (2 * Fintype.card H)

private def centered (a y : Y) : ℚ :=
  (if a = y then 1 else 0) - (Fintype.card Y : ℚ)⁻¹

private theorem centered_inner (a b : Y) :
    ∑ y, centered a y * centered b y =
      (if a = b then 1 else 0) - (Fintype.card Y : ℚ)⁻¹ := by
  have hc : (Fintype.card Y : ℚ) ≠ 0 := by positivity
  unfold centered
  simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, ← mul_sum]
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  simp [hc, eq_comm]

omit [Nonempty Y] in
private theorem centered_expand (P : R → ℚ) (hp : ∑ r, P r = 1) (f : R → Y) (y : Y) :
    (∑ r with f r = y, P r) - (Fintype.card Y : ℚ)⁻¹ =
      ∑ r, P r * centered (f r) y := by
  simp only [centered, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, ← sum_mul,
    hp, one_mul, sum_filter]

omit [Nonempty H] in
/-- Collision terms cancel for distinct support points, leaving only the diagonal. -/
private theorem centered_energy (P : R → ℚ) (hash : H → R → Y)
    (hu : ∀ r t, P r ≠ 0 → P t ≠ 0 → r ≠ t →
      ((univ.filter fun h => hash h r = hash h t).card : ℚ) =
        Fintype.card H * (Fintype.card Y : ℚ)⁻¹) :
    (∑ z : H × Y, (∑ r, P r * centered (hash z.1 r) z.2)^2) =
      (∑ r, P r^2) * (Fintype.card H * (1 - (Fintype.card Y : ℚ)⁻¹)) := by
  classical
  simp only [sq, sum_mul_sum]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm, sum_eq_single r]
  · rw [Fintype.sum_prod_type]
    simp only [mul_mul_mul_comm (P r) _ (P r), ← mul_sum, centered_inner, ite_true, sum_const,
      card_univ, nsmul_eq_mul]
  · intro t _ ht
    by_cases hr : P r = 0
    · simp [hr]
    by_cases h0 : P t = 0
    · simp [h0]
    rw [Fintype.sum_prod_type]
    simp only [mul_mul_mul_comm (P r) _ (P t), ← mul_sum, centered_inner, sum_sub_distrib,
      sum_boole, sum_const, card_univ, nsmul_eq_mul, hu r t hr h0 (Ne.symm ht), sub_self, mul_zero]
  · simp

private theorem universal_tv (P : R → ℚ) (hash : H → R → Y)
    (hp : ∑ r, P r = 1) {γ : ℚ} (hg : ∑ r, P r^2 ≤ γ)
    (hu : ∀ r t, P r ≠ 0 → P t ≠ 0 → r ≠ t →
      ((univ.filter fun h => hash h r = hash h t).card : ℚ) =
        Fintype.card H * (Fintype.card Y : ℚ)⁻¹) :
    hashTV P hash ^ 2 ≤ ((Fintype.card Y : ℚ) - 1) * γ / 4 := by
  let Z := fun z : H × Y => ∑ r, P r * centered (hash z.1 r) z.2
  have he : hashTV P hash = (∑ z, |Z z|) / (2 * Fintype.card H) := by
    rw [hashTV, Fintype.sum_prod_type]
    simp only [Z, centered_expand P hp]
  have hs := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun z => |Z z|)
  simp only [sq_abs, card_univ, Fintype.card_prod, Nat.cast_mul, Z, centered_energy P hash hu] at hs
  have hy : (1 : ℚ) ≤ Fintype.card Y := by exact_mod_cast Fintype.card_pos (α := Y)
  rw [he, div_pow]
  refine (div_le_div_of_nonneg_right hs (by positivity)).trans ?_
  calc
    _ = ((Fintype.card Y : ℚ) - 1) * (∑ r, P r^2) / 4 := by
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hy)) (by norm_num)
end Hash

/-- Matches the executable folded salt operation for every ring dictionary. -/
theorem foldSaltRings_eq_sum {R : Type} (C : Aurora.Proof.MBP.CommRingModel R)
    {m : ℕ} (h r : Fin m → R) :
    let _ : CommRing R := commRingOfModel C
    Aurora.Proof.LatticeBackends.foldSaltRings C h r = ∑ j, h j * r j :=
  mbp_finSum_eq_univ_sum C (fun j => C.mul (h j) (r j))

def saltHash {R : Type} [CommRing R] {m : ℕ} (h r : Fin m → R) : R := ∑ j, h j * r j

private theorem salt_collision {R : Type} [CommRing R] {m : ℕ} (h r t : Fin m → R) :
    saltHash h r = saltHash h t ↔ saltHash h (r-t) = 0 := by
  simp only [saltHash, Pi.sub_apply, mul_sub, sum_sub_distrib, sub_eq_zero]

/-- Strong leftover hash bound. The subtracted term is the input collision
probability, since equal inputs collide for every key. -/
theorem leftover_hash_tv_bound_cauchy_schwarz
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (P : (Fin m → F) → ℚ) (_hn : ∀ r, 0 ≤ P r) (hp : ∑ r, P r = 1)
    {γ : ℚ} (hg : ∑ r, P r^2 ≤ γ) :
    hashTV P saltHash ^ 2 ≤ ((Fintype.card F : ℚ) - 1) * γ / 4 ∧
    ((Fintype.card F : ℚ) - 1) * γ / 4 ≤ Fintype.card F * γ / 4 := by
  constructor
  · refine universal_tv P saltHash hp hg fun r t _ _ hrt => ?_
    simp_rw [salt_collision]
    have hf := innerProduct_hash_collision_prob_eq_inv_card (r-t) (sub_ne_zero.mpr hrt) 0
    exact (div_eq_iff (by positivity : (Fintype.card (Fin m → F) : ℚ) ≠ 0)).mp hf |>.trans
      (mul_comm _ _)
  · have hγ : 0 ≤ γ := (sum_nonneg fun r _ => sq_nonneg (P r)).trans hg
    linarith

abbrev CrtRing (s : ℕ) (E : Type) := Fin s → E

private theorem uniform_of_surjective {R : Type} [CommRing R] [Fintype R] [DecidableEq R]
    {n : ℕ} (d : Fin n → R) (hsurj : Function.Surjective (fun h => saltHash h d)) :
    ((univ.filter fun h => saltHash h d = 0).card : ℚ) =
      Fintype.card (Fin n → R) * (Fintype.card R : ℚ)⁻¹ := by
  let f : (Fin n → R) →+ R :=
    { toFun := fun h => saltHash h d
      map_zero' := by simp [saltHash]
      map_add' := fun h k => by simp [saltHash, add_mul, sum_add_distrib] }
  have hs : Function.Surjective f := hsurj
  have h := AddSubgroup.card_ker_mul_card_of_surjective hs
  have hk : Fintype.card ↥f.ker = (univ.filter fun h => saltHash h d = 0).card := by
    change Fintype.card {x // f x = 0} = _
    rw [Fintype.card_subtype]; rfl
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hk] at h
  rw [← div_eq_mul_inv, eq_div_iff (by positivity)]
  exact_mod_cast h

section CRT
variable {s m : ℕ} {E : Type} [Field E] [Fintype E] [DecidableEq E]

/-- The pivot may differ by slot. No single difference coordinate need be a unit. -/
private theorem crt_uniform (d : Fin m → CrtRing s E)
    (hd : ∀ i, ∃ j, d j i ≠ 0) :
    ((univ.filter fun h => saltHash h d = 0).card : ℚ) =
      Fintype.card (Fin m → CrtRing s E) * (Fintype.card (CrtRing s E) : ℚ)⁻¹ := by
  apply uniform_of_surjective
  choose j hj using hd
  intro y
  refine ⟨fun k i => if j i = k then y i / d k i else 0, ?_⟩
  funext i
  change (∑ k, (fun a => if j a = k then y a / d k a else 0) * d k) i = _
  let ev := Pi.evalRingHom (fun _ : Fin s => E) i
  change ev (∑ k, (fun a => if j a = k then y a / d k a else 0) * d k) = _
  rw [map_sum]
  simp [ev, ite_mul, hj]

def SlotSeparated (P : (Fin m → CrtRing s E) → ℚ) : Prop :=
  ∀ r t, P r ≠ 0 → P t ≠ 0 → r ≠ t → ∀ i, ∃ j, r j i ≠ t j i

theorem crt_cyclotomic_whiteout_lhl_tv_bound (P : (Fin m → CrtRing s E) → ℚ)
    (_hn : ∀ r, 0 ≤ P r) (hp : ∑ r, P r = 1) (hsep : SlotSeparated P)
    {γ : ℚ} (hg : ∑ r, P r^2 ≤ γ) :
    hashTV P saltHash ^ 2 ≤ ((Fintype.card (CrtRing s E) : ℚ) - 1) * γ / 4 := by
  refine universal_tv P saltHash hp hg fun r t hr ht hrt => ?_
  simp_rw [salt_collision]
  exact crt_uniform (r-t) fun i => by
    obtain ⟨j,hj⟩ := hsep r t hr ht hrt i
    exact ⟨j, sub_ne_zero.mpr hj⟩

set_option exponentiation.threshold 600 in
/-- A 256-bit output budget and 512 bits of collision entropy suffice.
Ring count alone does not imply entropy or separation. -/
theorem whiteout_88ring_tv_lt (P : (Fin 88 → CrtRing s E) → ℚ)
    (hn : ∀ r, 0 ≤ P r) (hp : ∑ r, P r = 1) (hsep : SlotSeparated P)
    (hc : Fintype.card (CrtRing s E) ≤ 2^256)
    (he : ∑ r, P r^2 ≤ 1 / 2^512) :
    hashTV P saltHash < 1 / 2^128 := by
  have h := crt_cyclotomic_whiteout_lhl_tv_bound P hn hp hsep he
  have hc' : (Fintype.card (CrtRing s E) : ℚ) ≤ 2^256 := by exact_mod_cast hc
  have hs : hashTV P saltHash ^ 2 < (1 / (2:ℚ)^128)^2 := by
    refine h.trans_lt ?_
    calc
      _ ≤ (2^256 : ℚ) * (1 / 2^512) / 4 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith only [hc']) (by positivity)) (by norm_num)
      _ < _ := by norm_num
  exact lt_of_not_ge fun hle => (not_le.mpr hs) (pow_le_pow_left₀ (by positivity) hle 2)
end CRT

open Aurora.Core.Syntax

set_option exponentiation.threshold 600 in
/-- One explicit source with no entropy or separation premises. Each of 88 independent
uniform Fp61 salts is copied to four CRT slots, with independent key coordinates.
The salt alphabet has fewer than 61 bits of entropy per element. -/
theorem whiteout_88ring_fp61 :
    hashTV (fun _ : Fin 88 → Fp61 => (Fintype.card (Fin 88 → Fp61) : ℚ)⁻¹)
      (fun (h : Fin 88 → CrtRing 4 Fp61) r => saltHash h (fun j _ => r j)) < 1 / 2^128 := by
  let P := fun _ : Fin 88 → Fp61 => (Fintype.card (Fin 88 → Fp61) : ℚ)⁻¹
  let H := fun (h : Fin 88 → CrtRing 4 Fp61) (r : Fin 88 → Fp61) => saltHash h (fun j _ => r j)
  have hp : ∑ r, P r = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have hg : ∑ r, P r^2 ≤ 1 / 2^512 := by
    simp only [P, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, card_fp61]
    norm_num
  have ht : hashTV P H ^ 2 ≤ ((Fintype.card (CrtRing 4 Fp61) : ℚ) - 1) * (1 / 2^512) / 4 := by
    refine universal_tv P H hp hg fun r t _ _ hrt => ?_
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hrt
    unfold H
    simp_rw [salt_collision]
    exact crt_uniform _ fun _ => ⟨j, sub_ne_zero.mpr hj⟩
  have hs : hashTV P H ^ 2 < (1 / (2:ℚ)^128)^2 := by
    refine ht.trans_lt ?_
    rw [Fintype.card_fun, Fintype.card_fin, card_fp61]
    norm_num
  exact lt_of_not_ge fun hle => (not_le.mpr hs) (pow_le_pow_left₀ (by positivity) hle 2)

section Cyclotomic
open Aurora.Proof.LatticeBackends

attribute [local instance] commRingCycloModQ
local instance : Fact (Nat.Prime 65537) := ⟨by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2] }])⟩

def zqOf (x : ZMod 65537) : Zq := ⟨x.val, ZMod.val_lt x⟩

def zqEquiv : ZMod 65537 ≃ Zq where
  toFun := zqOf
  invFun a := ↑a.val
  left_inv x := ZMod.natCast_zmod_val x
  right_inv a := ModRing.mk_eq (by
    change (a.val : ZMod 65537).val = a.val
    rw [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt a.lt)

def cycloEquiv : CycloModQ ≃ Zq × Zq × Zq × Zq :=
  ⟨fun x => (x.c0,x.c1,x.c2,x.c3), fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩,
    fun _ => rfl, fun _ => rfl⟩
noncomputable instance : Fintype Zq := by
  let _ : Finite Zq := Finite.of_equiv _ zqEquiv
  exact Fintype.ofFinite _
noncomputable instance : Fintype CycloModQ := by
  let _ : Finite CycloModQ := Finite.of_equiv _ cycloEquiv.symm
  exact Fintype.ofFinite _

def constantSalt : ZMod 65537 →+* CycloModQ where
  toFun x := ⟨zqOf x, ModRing.zero, ModRing.zero, ModRing.zero⟩
  map_zero' := by
    have e : zqOf 0 = ModRing.zero :=
      ModRing.mk_eq (show (0 : ZMod 65537).val = 0 from ZMod.val_zero)
    rw [e]; rfl
  map_one' := by
    have e : zqOf 1 = ModRing.one := ModRing.mk_eq (ZMod.val_one 65537)
    rw [e]; rfl
  map_add' x y := by
    have e : zqOf (x+y) = ModRing.add (zqOf x) (zqOf y) := ModRing.mk_eq (ZMod.val_add x y)
    rw [e]
    change _ = CycloModQ.add _ _
    simp only [CycloModQ.add, ModRing.zero_add]
  map_mul' x y := by
    have e : zqOf (x*y) = ModRing.mul (zqOf x) (zqOf y) := ModRing.mk_eq (ZMod.val_mul x y)
    rw [e]
    change _ = CycloModQ.mul _ _
    simp only [CycloModQ.mul, ModRing.mul_zero, ModRing.zero_mul, ModRing.neg_zero, ModRing.add_zero]

set_option exponentiation.threshold 600 in
/-- The same argument on the shipped negacyclic ring. Uniform constant coefficients
give a unit in any differing coordinate, even though the ambient ring has zero divisors. -/
theorem whiteout_88ring_cycloModQ :
    hashTV (fun _ : Fin 88 → ZMod 65537 => (Fintype.card (Fin 88 → ZMod 65537) : ℚ)⁻¹)
      (fun (h : Fin 88 → CycloModQ) r =>
        foldSaltRings CycloModQ.ringModel h (fun j => constantSalt (r j))) < 1 / 2^128 := by
  let P := fun _ : Fin 88 → ZMod 65537 => (Fintype.card (Fin 88 → ZMod 65537) : ℚ)⁻¹
  let H := fun (h : Fin 88 → CycloModQ) (r : Fin 88 → ZMod 65537) =>
    foldSaltRings CycloModQ.ringModel h (fun j => constantSalt (r j))
  have hp : ∑ r, P r = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have hg : ∑ r, P r^2 ≤ 1 / 2^512 := by
    simp only [P, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num
  have ht : hashTV P H ^ 2 ≤ ((Fintype.card CycloModQ : ℚ) - 1) * (1 / 2^512) / 4 := by
    refine universal_tv P H hp hg fun r t _ _ hrt => ?_
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hrt
    have he (h : Fin 88 → CycloModQ) (a : Fin 88 → ZMod 65537) :
        H h a = saltHash h (fun i => constantSalt (a i)) :=
      foldSaltRings_eq_sum CycloModQ.ringModel _ _
    simp_rw [he, salt_collision]
    apply uniform_of_surjective
    intro y
    refine ⟨fun i => if i = j then y * constantSalt ((r j - t j)⁻¹) else 0, ?_⟩
    simp only [saltHash, Pi.sub_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [mul_assoc, ← map_sub, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hj), map_one, mul_one]
  have hs : hashTV P H ^ 2 < (1 / (2:ℚ)^128)^2 := by
    refine ht.trans_lt ?_
    rw [Fintype.card_congr cycloEquiv, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      ← Fintype.card_congr zqEquiv, ZMod.card]
    norm_num
  exact lt_of_not_ge fun hle => (not_le.mpr hs) (pow_le_pow_left₀ (by positivity) hle 2)
end Cyclotomic

end AuroraSoundness
