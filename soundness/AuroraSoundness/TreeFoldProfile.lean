module
/- Released under the GNU Affero General Public License v3.0. -/

public import Aurora.Proof.Soundcalc
public import AuroraSoundness.ConcreteFields
import all AuroraSoundness.MutualCorrelatedAgreement

/-!
# Eight-row scalar tree, from prefix exceptions to a uniform-tape bound

The layer exception set depends on earlier scalars. Exchanging the current scalar
with an extra independent draw leaves its prefix fixed and counts all suffixes.
The resulting mass is the MCA term in `UdrTreeParams.m8McaErr`.

The independent row sampler in LiftWHIR A.6 instead uses the full line
theorem. Its normalized error is `UdrTreeParams.rowErr`.
-/

public section

namespace AuroraSoundness

open Aurora.Proof.Soundcalc Aurora.Core.Syntax Polynomial Finset

private theorem prefix_exception_count {F : Type} [Fintype F] [DecidableEq F] {r : ℕ}
    (t : Fin r) (E : (Fin t.val → F) → Finset F) (bound : ℕ)
    (h : ∀ pre, (E pre).card ≤ bound) :
    (univ.filter (fun γ : Fin r → F =>
      γ t ∈ E (fun i => γ ⟨i.val, lt_trans i.isLt t.isLt⟩))).card * Fintype.card F ≤
      Fintype.card (Fin r → F) * bound := by
  let pre (γ : Fin r → F) := fun i : Fin t.val => γ ⟨i.val, lt_trans i.isLt t.isLt⟩
  let bad := univ.filter fun γ : Fin r → F => γ t ∈ E (pre γ)
  let exchange := fun z : (Fin r → F) × F => (Function.update z.1 t z.2, z.1 t)
  have inv : Function.Involutive exchange := by
    rintro ⟨γ, x⟩
    simp [exchange]
  let fiber := fun γ : Fin r → F => (E (pre γ)).image (fun x => (γ, x))
  have cover : ((bad ×ˢ (univ : Finset F)).image exchange) ⊆ univ.biUnion fiber := by
    intro z hz
    obtain ⟨⟨γ,x⟩, hx, rfl⟩ := mem_image.mp hz
    have same : pre (Function.update γ t x) = pre γ := by
      funext i
      have hne : (⟨i.val, lt_trans i.isLt t.isLt⟩ : Fin r) ≠ t := Fin.ne_of_lt i.isLt
      exact Function.update_of_ne hne x γ
    have mem : γ t ∈ E (pre γ) := (mem_filter.mp (mem_product.mp hx).1).2
    exact mem_biUnion.mpr ⟨Function.update γ t x, mem_univ _,
      mem_image.mpr ⟨γ t, same.symm ▸ mem, rfl⟩⟩
  calc
    bad.card * Fintype.card F = ((bad ×ˢ (univ : Finset F)).image exchange).card := by
      rw [card_image_of_injective _ inv.injective, card_product, card_univ]
    _ ≤ (univ.biUnion fiber).card := card_le_card cover
    _ ≤ ∑ γ, (fiber γ).card := card_biUnion_le
    _ ≤ ∑ _γ : Fin r → F, bound :=
      sum_le_sum fun γ _ => card_image_le.trans (h (pre γ))
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]

/-- A single event in the uniform three-scalar experiment. The cross product
compares its probability to the calculator's exact MCA error. -/
def TreeM8Agreement (p : UdrTreeParams) {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (bits : ℕ) (dom : Fin p.n ↪ F) (f : Fin 8 → Fin p.n → F) : Prop :=
  ∃ bad : Finset (Fin 3 → F),
    bad.card * (p.m8McaErr bits).den ≤ Fintype.card (Fin 3 → F) * (p.m8McaErr bits).num ∧
    ∀ γ ∉ bad,
      (∃ P : F[X], P.natDegree < p.k ∧
        p.agreement ≤ (rsWordAgreeSet dom (foldWordTree 3 γ f) P).card) →
      ∃ (U : Fin 8 → F[X]) (S : Finset (Fin p.n)),
        (∀ j, (U j).natDegree < p.k) ∧ p.agreement ≤ S.card ∧
        ∀ i ∈ S, ∀ j, (U j).eval (dom i) = f j i

/-- Every admitted profile discharges the domain and radius premises of the
tree theorem. A fresh uniform scalar per layer charges four, two and one pairs. -/
theorem treeM8_mca (p : UdrTreeParams) {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {bits : ℕ} (hF : Fintype.card F = 2 ^ bits) (dom : Fin p.n ↪ F)
    (f : Fin 8 → Fin p.n → F) : TreeM8Agreement p bits dom f := by
  have mca := reedSolomon_multiword_fold_udr_mca (e := p.n - p.agreement) dom.injective
    p.dimPos (by simpa only [Fintype.card_fin] using p.dimFits)
    (by simpa only [Fintype.card_fin] using p.radius) 3 f
  simp only [Fintype.card_fin, Nat.sub_sub_self p.fits] at mca
  obtain ⟨E, hE, close⟩ := mca
  let hit := fun t : Fin 3 => univ.filter fun γ : Fin 3 → F =>
    γ t ∈ E t (fun i => γ ⟨i.val, lt_trans i.isLt t.isLt⟩)
  let bad := univ.biUnion hit
  refine ⟨bad, ?_, ?_⟩
  · change bad.card * 2 ^ bits ≤ Fintype.card (Fin 3 → F) * (7 * p.pairExBound)
    rw [← hF]
    calc
      bad.card * Fintype.card F ≤ (∑ t, (hit t).card) * Fintype.card F :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ t, (hit t).card * Fintype.card F := sum_mul _ _ _
      _ ≤ ∑ t : Fin 3, Fintype.card (Fin 3 → F) * (2 ^ (3 - 1 - t.val) * p.pairExBound) :=
        sum_le_sum fun t _ => prefix_exception_count t (E t) _ (hE t)
      _ = _ := by
        rw [← mul_sum, ← sum_mul]
        have seven : (∑ t : Fin 3, (2 : ℕ) ^ (3 - 1 - t.val)) = 7 := by
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
          rfl
        rw [seven]
  · intro γ good
    exact close γ (fun t h => good (mem_biUnion.mpr
      ⟨t, mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩))

/-- The advertised field has enough points. Any injection of the domain works,
for every eight-row input, including a non-codeword. -/
theorem udrTreeM8_gf192 :
    Nonempty (Fin udrTreeM8.n ↪ GF2_192) ∧
    ∀ (dom : Fin udrTreeM8.n ↪ GF2_192) (f : Fin 8 → Fin udrTreeM8.n → GF2_192),
      TreeM8Agreement udrTreeM8 192 dom f := by
  refine ⟨Function.Embedding.nonempty_of_card_le ?_, treeM8_mca udrTreeM8 card_gf2_192⟩
  rw [Fintype.card_fin, card_gf2_192]
  decide

namespace LineToAffine

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
variable (p : UdrTreeParams) (dom : Fin p.n ↪ F) (f : Fin m → Fin p.n → F)

/-- A uniform, independent scalar for every row, as in LiftWHIR Lemma A.6. -/
def fold (r : Fin m → F) (i : Fin p.n) : F := ∑ j, r j * f j i

def Close (w : Fin p.n → F) (P : F[X]) : Prop :=
  P.natDegree < p.k ∧ p.agreement ≤ (rsWordAgreeSet dom w P).card

def Joint (U : Fin m → F[X]) : Prop :=
  (∀ j, (U j).natDegree < p.k) ∧ p.agreement ≤ (rsInterleavedAgreeSet dom f U).card

omit [Fintype F] in
private theorem unique {w : Fin p.n → F} {P Q : F[X]}
    (hp : Close p dom w P) (hq : Close p dom w Q) : P = Q := by
  by_contra ne
  let s := rsWordAgreeSet dom w P
  let t := rsWordAgreeSet dom w Q
  have h : (s ∩ t).card ≤ p.k - 1 := by
    rw [← card_image_of_injective _ dom.injective]
    refine le_trans (card_le_card ?_) (reedSolomon_agree_le P Q _ ne hp.1 hq.1 (univ.image dom))
    rintro _ hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨hs,ht⟩ := mem_inter.mp hi
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),
      (mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm⟩
  have hu : (s ∪ t).card ≤ p.n := by simpa using card_le_univ (s ∪ t)
  have ha : p.agreement ≤ s.card := hp.2
  have hb : p.agreement ≤ t.card := hq.2
  have := card_union_add_card_inter s t
  have := p.radius
  omega

omit [Fintype F] in
private theorem fold_close {U : Fin m → F[X]} (h : Joint p dom f U) (r : Fin m → F) :
    Close p dom (fold p f r) (∑ j, C (r j) * U j) := by
  constructor
  · refine lt_of_le_of_lt (b := p.k - 1) (natDegree_sum_le_of_forall_le _ _ ?_)
      (Nat.sub_lt p.dimPos (by decide))
    exact fun j _ => (natDegree_C_mul_le _ _).trans (Nat.le_sub_one_of_lt (h.1 j))
  · refine h.2.trans (card_le_card ?_)
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [eval_finsetSum, eval_mul, eval_C, (mem_filter.mp hi).2, fold]

omit [Fintype F] in
private theorem line (r v : Fin m → F) :
    ∃ E : Finset F, E.card ≤ p.pairExBound ∧ ∀ t ∉ E, ∀ P,
      Close p dom (fold p f (r + t • v)) P →
      ∃ G H : F[X], Close p dom (fold p f r) G ∧ Close p dom (fold p f v) H ∧
        rsWordAgreeSet dom (fold p f (r + t • v)) P =
          rsWordAgreeSet dom (fold p f r) G ∩ rsWordAgreeSet dom (fold p f v) H := by
  have h := reedSolomon_full_udr_mca (e := p.n - p.agreement) dom.injective
    p.dimPos (by simpa using p.dimFits) (by simpa using p.radius) (fold p f r) (fold p f v)
  simp only [Fintype.card_fin, Nat.sub_sub_self p.fits] at h
  obtain ⟨G,H,E,hG,hH,hE,hline⟩ := h
  refine ⟨E,hE,?_⟩
  intro t ht P hp
  have heq : fold p f (r + t • v) = fun i => fold p f r i + t * fold p f v i := by
    funext i
    simp only [fold, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  rw [heq] at hp ⊢
  have hw := (hline t ht P hp.1 hp.2).2
  have hset := hp.2
  rw [hw] at hset ⊢
  refine ⟨G,H,⟨hG, hset.trans (card_le_card ?_)⟩,⟨hH, hset.trans (card_le_card ?_)⟩,?_⟩
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.2⟩
  · ext i
    simp [rsWordAgreeSet]

/-- If every direction decodes, take one with fewest matches. Intersecting it
with each coordinate direction along a good line cannot lose a match. -/
private theorem joint_of_all (small : p.pairExBound < Fintype.card F)
    (h : ∀ r, ∃ P, Close p dom (fold p f r) P) : ∃ U, Joint p dom f U := by
  choose P hP using h
  let S (r : Fin m → F) := rsWordAgreeSet dom (fold p f r) (P r)
  obtain ⟨r,_,hr⟩ := exists_min_image univ (fun r => (S r).card) univ_nonempty
  let e (i : Fin m) : Fin m → F := Pi.single i 1
  have he (i : Fin m) : fold p f (e i) = f i := by
    funext x
    simp [fold, e, Pi.single_apply]
  refine ⟨fun i => P (e i), fun i => (hP _).1, (hP r).2.trans (card_le_card ?_)⟩
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro i
  obtain ⟨E,hE,hline⟩ := line p dom f r (e i)
  obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card
    (show E.card < (univ : Finset F).card by rw [card_univ]; exact hE.trans_lt small)
  obtain ⟨G,H,hG,hH,hs⟩ := hline t ht _ (hP _)
  rw [unique p dom hG (hP _), unique p dom hH (hP _)] at hs
  have hm : (S r).card ≤ (S r ∩ S (e i)).card := by
    have hh := hr (r + t • e i) (mem_univ _)
    unfold S at *
    rwa [← hs]
  have hsub : S r ∩ S (e i) = S r := eq_of_subset_of_card_le inter_subset_left hm
  have hy : x ∈ S r ∩ S (e i) := hsub.symm ▸ (show x ∈ S r from hx)
  have hz := (mem_filter.mp (mem_inter.mp hy).2).2
  rwa [he] at hz

/-- If a direction never decodes, every parallel line has at most B good
points. Count the incidence pairs by translating each probe back to its base. -/
private theorem sparse {v : Fin m → F} (far : ¬ ∃ P, Close p dom (fold p f v) P)
    (s : Finset (Fin m → F)) (hs : ∀ r ∈ s, ∃ P, Close p dom (fold p f r) P) :
    s.card * Fintype.card F ≤ Fintype.card (Fin m → F) * p.pairExBound := by
  choose E size outside using fun r => line p dom f r v
  let shift := fun x : (Fin m → F) × F => (x.1 - x.2 • v, x.2)
  have inj : Function.Injective shift := by
    rintro ⟨r,t⟩ ⟨r',t'⟩ h
    simpa [shift] using congrArg (fun z : (Fin m → F) × F => (z.1 + z.2 • v, z.2)) h
  let fiber := fun r => (E r).image (fun t => (r, t))
  have sub : ((s ×ˢ (univ : Finset F)).image shift) ⊆ univ.biUnion fiber := by
    intro z hz
    obtain ⟨⟨r,t⟩, hx, rfl⟩ := mem_image.mp hz
    refine mem_biUnion.mpr ⟨r - t • v, mem_univ _, mem_image.mpr ⟨t,?_,rfl⟩⟩
    by_contra h
    obtain ⟨P,hP⟩ := hs r (mem_product.mp hx).1
    obtain ⟨_,H,_,hH,_⟩ := outside _ t h P (by simpa using hP)
    exact far ⟨H,hH⟩
  calc
    s.card * Fintype.card F = ((s ×ˢ (univ : Finset F)).image shift).card := by
      rw [card_image_of_injective _ inj, card_product, card_univ]
    _ ≤ (univ.biUnion fiber).card := card_le_card sub
    _ ≤ ∑ r, (fiber r).card := card_biUnion_le
    _ ≤ ∑ _r : Fin m → F, p.pairExBound := sum_le_sum fun r _ => card_image_le.trans (size r)
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]

/-- Dense scalar row combinations force a common pre-challenge list.
In the sparse case every folded list outside the exception is empty.
Either way we obtain the *full* list equality for every candidate polynomial. -/
theorem line_to_rows :
    ∃ bad : Finset (Fin m → F),
      (∀ r ∈ bad, ∀ a : F, a • r ∈ bad) ∧
      bad.card * Fintype.card F ≤ Fintype.card (Fin m → F) * p.pairExBound ∧
      ∀ r ∉ bad, ∀ P, Close p dom (fold p f r) P ↔
        ∃ U, Joint p dom f U ∧ P = ∑ j, C (r j) * U j := by
  classical
  by_cases small : p.pairExBound < Fintype.card F
  · by_cases hall : ∀ r, ∃ P, Close p dom (fold p f r) P
    · obtain ⟨U,hU⟩ := joint_of_all p dom f small hall
      refine ⟨∅, by simp, by simp, fun r _ P => ⟨fun hP => ⟨U,hU,unique p dom hP
        (fold_close p dom f hU r)⟩, ?_⟩⟩
      rintro ⟨V,hV,rfl⟩
      exact fold_close p dom f hV r
    · obtain ⟨v,hv⟩ := not_forall.mp hall
      let bad := univ.filter fun r => ∃ P, Close p dom (fold p f r) P
      refine ⟨bad, ?_, sparse p dom f hv bad (fun _ hr => (mem_filter.mp hr).2), ?_⟩
      · intro r hr a
        obtain ⟨P,hP⟩ := (mem_filter.mp hr).2
        refine mem_filter.mpr ⟨mem_univ _, C a * P,
          (natDegree_C_mul_le _ _).trans_lt hP.1, hP.2.trans (card_le_card ?_)⟩
        intro i hi
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [eval_mul, eval_C, (mem_filter.mp hi).2]
        simp only [fold, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
      intro r hr P
      refine ⟨fun hp => (hr (mem_filter.mpr ⟨mem_univ _, P, hp⟩)).elim, ?_⟩
      rintro ⟨U,hU,rfl⟩
      exact fold_close p dom f hU r
  · exact ⟨univ, by simp, by rw [card_univ]; exact Nat.mul_le_mul_left _ (le_of_not_gt small),
      fun r hr => (hr (mem_univ _)).elim⟩

/-- Normalize r = a(1,x). For every nonzero a the normalized affine
seed is unique. Charge all vectors with a = 0, independently of row count. -/
theorem normalize_row_exception (E : Finset (Fin m → F)) (fail : Finset (Fin (m+1) → F))
    (cover : ∀ r ∈ fail, r 0 ≠ 0 → (fun j => r j.succ / r 0) ∈ E) :
    fail.card ≤ Fintype.card F ^ m + (Fintype.card F - 1) * E.card := by
  let zero := (univ : Finset (Fin m → F)).image (fun x => Fin.cons (α := fun _ : Fin (m+1) => F) (0 : F) x)
  let lift := fun z : F × (Fin m → F) => Fin.cons (α := fun _ : Fin (m+1) => F) z.1 (fun j => z.1 * z.2 j)
  let nz := ((univ.erase (0 : F)) ×ˢ E).image lift
  have sub : fail ⊆ zero ∪ nz := by
    intro r hr
    by_cases h : r 0 = 0
    · refine mem_union_left _ (mem_image.mpr ⟨fun j => r j.succ, mem_univ _, ?_⟩)
      funext j
      cases j using Fin.cases <;> simp [h]
    · refine mem_union_right _ (mem_image.mpr ⟨(r 0, fun j => r j.succ / r 0),
        mem_product.mpr ⟨mem_erase.mpr ⟨h,mem_univ _⟩, cover r hr h⟩, ?_⟩)
      funext j
      cases j using Fin.cases <;> simp [lift]
      rw [mul_comm, div_mul_cancel₀ _ h]
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · exact card_image_le.trans (by simp)
  · exact card_image_le.trans (by rw [card_product,card_erase_of_mem (mem_univ _),card_univ])

/-- LineToAffine's affine exceptional density B/(q−1) gives (1+B)/q for
independent row weights, in exact cross-multiplied form. -/
theorem normalize_row_bound (E : Finset (Fin m → F)) (fail : Finset (Fin (m+1) → F))
    (cover : ∀ r ∈ fail, r 0 ≠ 0 → (fun j => r j.succ / r 0) ∈ E)
    (density : (Fintype.card F - 1) * E.card ≤ Fintype.card F ^ m * p.pairExBound) :
    fail.card * Fintype.card F ≤ Fintype.card (Fin (m+1) → F) * (1 + p.pairExBound) := by
  rw [Fintype.card_fun, Fintype.card_fin, pow_succ, mul_right_comm _ (Fintype.card F)]
  apply Nat.mul_le_mul_right
  rw [mul_add, mul_one]
  exact (normalize_row_exception E fail cover).trans (Nat.add_le_add_left density _)

/-- The affine section of a homogeneous exception set. Every bad x has
exactly q−1 distinct lifts (a,ax) with nonzero a. -/
private theorem density {bad : Finset (Fin (m+1) → F)}
    (stable : ∀ r ∈ bad, ∀ a : F, a • r ∈ bad)
    (h : bad.card * Fintype.card F ≤ Fintype.card (Fin (m+1) → F) * p.pairExBound) :
    let E := univ.filter (fun x : Fin m → F => Fin.cons (α := fun _ : Fin (m+1) => F) (1 : F) x ∈ bad)
    (Fintype.card F - 1) * E.card ≤ Fintype.card F ^ m * p.pairExBound := by
  intro E
  let lift := fun z : F × (Fin m → F) => z.1 • (Fin.cons (α := fun _ : Fin (m+1) => F) (1 : F) z.2 : Fin (m+1) → F)
  have sub : (((univ.erase (0 : F)) ×ˢ E).image lift) ⊆ bad := by
    intro z hz
    obtain ⟨⟨a,x⟩,hx,rfl⟩ := mem_image.mp hz
    exact stable _ (mem_filter.mp (mem_product.mp hx).2).2 _
  have inj : Set.InjOn lift (↑((univ.erase (0 : F)) ×ˢ E)) := by
    rintro ⟨a,x⟩ hx ⟨b,y⟩ _ hxy
    have ha : a ≠ 0 := (mem_erase.mp (mem_product.mp hx).1).1
    have hab : a = b := by simpa [lift] using congrFun hxy 0
    subst b
    have : x = y := by
      funext j
      exact mul_left_cancel₀ ha (by simpa [lift] using congrFun hxy j.succ)
    rw [this]
  have count := card_le_card sub
  rw [card_image_of_injOn inj, card_product, card_erase_of_mem (mem_univ _), card_univ] at count
  rw [Fintype.card_fun, Fintype.card_fin, pow_succ, mul_right_comm _ (Fintype.card F)] at h
  exact count.trans (Nat.le_of_mul_le_mul_right h Fintype.card_pos)

/-- Identity generator, uniform on the entire row vector. The affine
normalization includes every zero-leading vector in the charged event.
The joint list is fixed before sampling r, and equality is pointwise for
*all* degree-bounded candidates, in both directions. -/
theorem row_normalization (words : Fin (m+1) → Fin p.n → F)
    {bits : ℕ} (hF : Fintype.card F = 2 ^ bits) :
    ∃ fail : Finset (Fin (m+1) → F),
      fail.card * (p.rowErr bits).den ≤ Fintype.card (Fin (m+1) → F) * (p.rowErr bits).num ∧
      ∀ r ∉ fail, r 0 ≠ 0 ∧ ∀ P, Close p dom (fold p words r) P ↔
        ∃ U, Joint p dom words U ∧ P = ∑ j, C (r j) * U j := by
  obtain ⟨bad,stable,count,good⟩ := line_to_rows p dom words
  let E := univ.filter (fun x : Fin m → F => Fin.cons (α := fun _ : Fin (m+1) => F) (1 : F) x ∈ bad)
  let fail := bad ∪ univ.filter (fun r : Fin (m+1) → F => r 0 = 0)
  refine ⟨fail, ?_, ?_⟩
  · change fail.card * 2 ^ bits ≤ Fintype.card (Fin (m+1) → F) * (1 + p.pairExBound)
    rw [← hF]
    refine normalize_row_bound p E fail ?_ (density p stable count)
    intro r hr hn
    have hb := (mem_union.mp hr).resolve_right fun h => hn (mem_filter.mp h).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hnorm : (Fin.cons (α := fun _ : Fin (m+1) => F) (1 : F) (fun j : Fin m => r j.succ / r 0) : Fin (m+1) → F) =
        (r 0)⁻¹ • r := by
      funext i
      cases i using Fin.cases <;> simp [hn, div_eq_mul_inv,mul_comm]
    rw [hnorm]
    exact stable _ hb _
  · intro r hr
    exact ⟨fun h => hr (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)),
      good r (fun h => hr (mem_union_left _ h))⟩

/-- The 192-bit LiftWHIR profile uses the eight-coordinate A.6 sampler.
Its row budget is independent of the three-scalar tree experiment. -/
theorem liftWhir_m8_row_bound (d : Fin udrTreeM8.n ↪ GF2_192)
    (w : Fin 8 → Fin udrTreeM8.n → GF2_192) :
    ∃ fail : Finset (Fin 8 → GF2_192),
      fail.card * liftWhirM8Gf192.rowErr.den ≤
        Fintype.card (Fin 8 → GF2_192) * liftWhirM8Gf192.rowErr.num ∧
      ∀ r ∉ fail, r 0 ≠ 0 ∧ ∀ P, Close udrTreeM8 d (fold udrTreeM8 w r) P ↔
        ∃ U, Joint udrTreeM8 d w U ∧ P = ∑ j, C (r j) * U j :=
  row_normalization udrTreeM8 d w card_gf2_192

end LineToAffine
end AuroraSoundness
end
