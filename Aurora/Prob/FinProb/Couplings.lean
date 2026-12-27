module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prob.FinProb.Sampling

public section

namespace Aurora.Prob.FinProb

open Aurora.Proof.MBP

/-! ## Couplings of finite samplers

All equalities of probabilities are cross-multiplied. A coupling may use a different
number of coins from either marginal. -/

@[expose] def ApproxCoupling {α β : Type} [DecidableEq α] [DecidableEq β]
    (d : SampleDist α) (e : SampleDist β) (R : α → β → Bool) (ε : QProb) : Prop :=
  ∃ μ : SampleDist (α × β),
    (SampleDist.tv (μ.map Prod.fst) d).num = 0 ∧
    (SampleDist.tv (μ.map Prod.snd) e).num = 0 ∧
    QProb.le (μ.probOf fun p => !(R p.1 p.2)) ε

private theorem coupling_mismatch {α : Type} [DecidableEq α] (μ : SampleDist (α × α)) :
    QProb.le (SampleDist.tv (μ.map Prod.fst) (μ.map Prod.snd))
      (μ.probOf fun p => !(p.1 == p.2)) := by
  let l := finRange μ.card
  let a := fun i => (μ.sample i).1
  let b := fun i => (μ.sample i).2
  let s := dedupList (l.map a ++ l.map b)
  let ind := fun (v x : α) => if v = x then 1 else 0
  have h : listSumNat (s.map fun x => absDiff (countIn x (l.map a)) (countIn x (l.map b))) ≤
      (l.filter fun i => !(a i == b i)).length * 2 := by
    simp only [countIn_map_eq_listSumNat]
    refine Nat.le_trans (listSumNat_map_le s _
      (fun x => listSumNat (l.map fun i => absDiff (ind (a i) x) (ind (b i) x)))
      (fun x _ => absDiff_sum_le l (fun i => ind (a i) x) (fun i => ind (b i) x))) ?_
    rw [listSumNat_map_swap s l (fun x i => absDiff (ind (a i) x) (ind (b i) x)),
      filter_length_eq_sum, ← listSumNat_map_mul_right]
    apply listSumNat_map_le
    intro i hi
    by_cases he : a i = b i
    · simp only [he, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_mul]
      apply Nat.le_of_eq
      apply listSumNat_map_eq_zero
      intro x _
      rw [absDiff, Nat.sub_self]
    · have ha : a i ∈ s := (mem_dedupList_iff _ _).mpr
        (List.mem_append_left _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
      have hb : b i ∈ s := (mem_dedupList_iff _ _).mpr
        (List.mem_append_right _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
      refine Nat.le_trans (listSumNat_map_le s _ (fun x => ind (a i) x + ind (b i) x)
        (fun x _ => by unfold absDiff; omega)) ?_
      rw [listSumNat_map_add, listSumNat_map_single s (nodup_dedupList _) _ ha 1,
        listSumNat_map_single s (nodup_dedupList _) _ hb 1]
      simp [he]
  change listSumNat (s.map fun x =>
    absDiff (countIn x (l.map a) * μ.card) (countIn x (l.map b) * μ.card)) * μ.card ≤
    (l.filter fun i => !(a i == b i)).length * (2 * μ.card * μ.card)
  simp only [absDiff_mul_right, listSumNat_map_mul_right, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

/-- Each mismatched joint sample contributes at most two units of L1 mass. -/
theorem approxCoupling_eq_tv_le {α : Type} [DecidableEq α] {d e : SampleDist α} {ε : QProb}
    (h : ApproxCoupling d e (· == ·) ε) : QProb.le (SampleDist.tv d e) ε := by
  obtain ⟨μ, hl, hr, hb⟩ := h
  exact sampleDist_tv_le_of_zero_left (sampleDist_tv_zero_symm hl)
    (sampleDist_tv_le_of_zero_right hr (QProb.le_trans (coupling_mismatch μ) hb))

/-- Sum of an observable over the whole sample space, before normalization. -/
@[expose] def SampleDist.mass {α : Type} (d : SampleDist α) (f : α → Nat) : Nat :=
  listSumNat (d.vals.map f)

/-- Allocation-free `O(1)`-space observable sum over `Fin d.card`. -/
@[expose] def SampleDist.massFast {α : Type} (d : SampleDist α) (f : α → Nat) : Nat :=
  SampleDist.sumFinLoop d.card (fun i => f (d.sample i)) d.card (Nat.le_refl _) 0

@[csimp] theorem SampleDist.mass_csimp : @SampleDist.mass = @SampleDist.massFast := by
  funext α d f
  unfold SampleDist.mass SampleDist.massFast SampleDist.vals
  rw [SampleDist.sumFinLoop_full, List.map_map, Function.comp_def]

private theorem mass_mul {α : Type} (d : SampleDist α) (f : α → Nat) (c : Nat) :
    d.mass (fun x => f x * c) = d.mass f * c := listSumNat_map_mul_right _ _ _

private theorem mass_map {α β : Type} (d : SampleDist α) (g : α → β) (f : β → Nat) :
    (d.map g).mass f = d.mass (fun x => f (g x)) := by
  simp only [SampleDist.mass, SampleDist.vals, SampleDist.map, List.map_map, Function.comp_def]

private theorem mass_count {α : Type} [DecidableEq α] (d : SampleDist α) (x : α) :
    d.mass (fun y => if y = x then 1 else 0) = countIn x d.vals := by
  rw [SampleDist.mass, SampleDist.vals, List.map_map, countIn_map_eq_listSumNat]
  rfl

private theorem mass_transfer {α : Type} [DecidableEq α] {d e : SampleDist α}
    (h : (SampleDist.tv d e).num = 0) (f : α → Nat) :
    d.mass f * e.card = e.mass f * d.card := by
  let s := dedupList (d.vals ++ e.vals)
  have expand : ∀ xs : List α, (∀ x ∈ xs, x ∈ s) →
      listSumNat (xs.map f) = listSumNat (s.map fun x => f x * countIn x xs) := by
    intro xs
    induction xs with
    | nil =>
      intro _
      simp [countIn, listSumNat_map_const, listSumNat]
    | cons a xs ih =>
      intro cov
      have ha := cov a (.head _)
      have eq : (fun x => f x * (if a = x then 1 else 0)) =
          (fun x => if a = x then f a else 0) := by
        funext x
        by_cases he : a = x <;> simp [he]
      simp only [List.map_cons, listSumNat, countIn, Nat.mul_add, listSumNat_map_add]
      rw [eq, listSumNat_map_single s (nodup_dedupList _) _ ha,
        ih (fun x hx => cov x (.tail _ hx))]
  unfold SampleDist.mass
  rw [expand d.vals (fun x hx => (mem_dedupList_iff _ _).mpr (List.mem_append_left _ hx)),
      expand e.vals (fun x hx => (mem_dedupList_iff _ _).mpr (List.mem_append_right _ hx)),
      ← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
  simp only [Nat.mul_assoc, tv_zero_counts h]

/-- Tail-recursive `O(1)`-stack, zero-allocation LCM accumulator over `Fin n`. -/
@[expose] def lcmFinLoop (n : Nat) (f : Fin n → Nat) : (rem : Nat) → rem ≤ n → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, h, acc =>
    let idx : Fin n := ⟨n - (rem + 1), Nat.sub_lt_of_pos_le (Nat.succ_pos rem) h⟩
    lcmFinLoop n f rem (Nat.le_of_succ_le h) (Nat.lcm acc (f idx))

private theorem lcmFinLoop_eq (n : Nat) (f : Fin n → Nat) :
    (rem : Nat) → (h : rem ≤ n) → (acc : Nat) →
    lcmFinLoop n f rem h acc =
      Nat.lcm acc (listLcmNat ((finRange rem).map fun j =>
        f ⟨n - rem + j.val,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (n - rem))
            (Nat.le_of_eq (Nat.sub_add_cancel h))⟩))
  | 0, _, acc => by simp [lcmFinLoop, finRange, listLcmNat, Nat.lcm_one_right]
  | rem + 1, h, acc => by
    have hle : rem ≤ n := Nat.le_of_succ_le h
    rw [lcmFinLoop, lcmFinLoop_eq n f rem hle]
    simp only [finRange, List.map_cons, List.map_map, listLcmNat]
    have hHead : (⟨n - (rem + 1), Nat.sub_lt_of_pos_le (Nat.succ_pos rem) h⟩ : Fin n) =
        ⟨n - (rem + 1) + 0,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.zero_lt_succ rem) _)
            (Nat.le_of_eq (Nat.sub_add_cancel h))⟩ := by
      apply Fin.ext; simp
    have hTail :
        ((finRange rem).map (fun j : Fin rem =>
          f ⟨n - rem + j.val,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (n - rem))
              (Nat.le_of_eq (Nat.sub_add_cancel hle))⟩)) =
        ((finRange rem).map ((fun j : Fin (rem + 1) =>
          f ⟨n - (rem + 1) + j.val,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (n - (rem + 1)))
              (Nat.le_of_eq (Nat.sub_add_cancel h))⟩) ∘
          (fun j : Fin rem => ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))) := by
      apply List.map_congr_left
      intro j _
      dsimp only [Function.comp]
      congr 1
      apply Fin.ext
      dsimp only
      omega
    rw [hHead, hTail, Nat.lcm_assoc]

/-- Use a common coin space for a dependent continuation. Multiplicity, including
duplicate outer values, disappears on normalization. Kept un-exposed so WHNF does
not unfold `Nat.lcm`/`Nat.gcd` on open symbolic distributions; rewrite via `SampleDist.period_def`. -/
def SampleDist.period {α β : Type} (d : SampleDist α) (k : α → SampleDist β) : Nat :=
  listLcmNat (d.vals.map fun x => (k x).card)

/-- Allocation-free `O(1)`-space common period computation over `Fin d.card`. -/
def SampleDist.periodFast {α β : Type} (d : SampleDist α) (k : α → SampleDist β) : Nat :=
  lcmFinLoop d.card (fun i => (k (d.sample i)).card) d.card (Nat.le_refl _) 1

@[csimp] theorem SampleDist.period_csimp :
    @SampleDist.period = @SampleDist.periodFast := by
  funext α β d k
  unfold SampleDist.period SampleDist.periodFast SampleDist.vals
  rw [lcmFinLoop_eq d.card _ d.card (Nat.le_refl _) 1, Nat.lcm_one_left, List.map_map]
  apply congrArg listLcmNat
  apply List.map_congr_left
  intro j _
  dsimp only [Function.comp]
  congr 2
  exact congrArg d.sample (Fin.ext (by simp))

theorem SampleDist.period_def {α β : Type} (d : SampleDist α) (k : α → SampleDist β) :
    d.period k = listLcmNat (d.vals.map fun x => (k x).card) := by
  rfl

theorem period_pos {α β : Type} (d : SampleDist α) (k : α → SampleDist β) :
    0 < d.period k := by
  apply listLcmNat_pos
  intro n hn
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hn
  exact (k x).cardPos

theorem period_dvd {α β : Type} {d : SampleDist α} {k : α → SampleDist β}
    {x : α} (hx : x ∈ d.vals) : (k x).card ∣ d.period k :=
  dvd_listLcmNat _ _ (List.mem_map.mpr ⟨x, hx, rfl⟩)

@[expose] def SampleDist.draw {α : Type} (d : SampleDist α) (n : Nat) (i : Fin n) : α :=
  d.sample ⟨i.val % d.card, Nat.mod_lt _ d.cardPos⟩

@[expose] def SampleDist.bind {α β : Type} (d : SampleDist α) (k : α → SampleDist β) :
    SampleDist β :=
  (seqStep d (d.period k) (period_pos d k) (fun x => (k x).draw _)).map Prod.snd

theorem SampleDist.bind_def {α β : Type} (d : SampleDist α) (k : α → SampleDist β) :
    d.bind k =
      (seqStep d (listLcmNat (d.vals.map fun x => (k x).card))
        (listLcmNat_pos _ (fun _ hn => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hn
          exact (k x).cardPos))
        (fun x => (k x).draw _)).map Prod.snd := by
  rfl

private theorem draw_mass {α : Type} (d : SampleDist α) (n : Nat) (hd : d.card ∣ n)
    (f : α → Nat) :
    listSumNat ((finRange n).map fun i => f (d.draw n i)) = d.mass f * (n / d.card) := by
  obtain ⟨q, hq⟩ := hd
  rw [Nat.mul_comm] at hq
  subst n
  unfold SampleDist.draw
  rw [finRange_prod_sum q d.card d.cardPos (fun _ j => f (d.sample j)),
      listSumNat_map_const, length_finRange_eq, Nat.mul_div_cancel _ d.cardPos, Nat.mul_comm]
  simp only [SampleDist.mass, SampleDist.vals, List.map_map, Function.comp_def]

private theorem bind_mass {α β : Type} (d : SampleDist α) (k : α → SampleDist β) (f : β → Nat) :
    (d.bind k).mass f =
    d.mass (fun x => (k x).mass f * (d.period k / (k x).card)) := by
  rw [SampleDist.bind, mass_map]
  simp only [SampleDist.mass, SampleDist.vals, List.map_map, Function.comp_def, seqStep]
  rw [finRange_prod_sum d.card (d.period k) (period_pos d k)
    (fun i j => f ((k (d.sample i)).draw _ j))]
  apply congrArg listSumNat
  apply List.map_congr_left
  intro i hi
  simpa only [SampleDist.mass, SampleDist.vals, List.map_map, Function.comp_def] using
    draw_mass (k (d.sample i)) (d.period k)
      (period_dvd (d := d) (k := k) (List.mem_map.mpr ⟨i, hi, rfl⟩)) f

private theorem projection_mem {α β : Type} [DecidableEq β] {d : SampleDist α}
    {e : SampleDist β} {g : α → β} (h : (SampleDist.tv (d.map g) e).num = 0)
    {x : α} (hx : x ∈ d.vals) : g x ∈ e.vals := by
  have hm : g x ∈ (d.map g).vals := by
    rw [show (d.map g).vals = d.vals.map g by
      simp only [SampleDist.map, SampleDist.vals, List.map_map, Function.comp_def]]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  have pos : ∀ xs : List β, g x ∈ xs → 0 < countIn (g x) xs := by
    intro xs
    induction xs with
    | nil => simp
    | cons y ys ih =>
      rw [countIn]
      rintro hmem
      rcases List.mem_cons.mp hmem with he | ht
      · simp [he]; omega
      · have := ih ht
        omega
  by_cases he : g x ∈ e.vals
  · exact he
  · have eq := tv_zero_counts h (g x)
    rw [countIn_eq_zero_of_not_mem _ he, Nat.zero_mul] at eq
    exact False.elim ((Nat.ne_of_gt (Nat.mul_pos (pos _ hm) e.cardPos)) eq)

private theorem bind_projection {α β γ δ : Type} [DecidableEq β] [DecidableEq δ]
    (d : SampleDist α) (e : SampleDist β) (g : α → β) (proj : γ → δ)
    (k : α → SampleDist γ) (l : β → SampleDist δ)
    (h : (SampleDist.tv (d.map g) e).num = 0)
    (hk : ∀ x, (SampleDist.tv ((k x).map proj) (l (g x))).num = 0) :
    (SampleDist.tv ((d.bind k).map proj) (e.bind l)).num = 0 := by
  apply counts_tv_zero
  intro y
  let f := fun z => if z = y then 1 else 0
  let a := fun x => (k x).mass (fun z => f (proj z)) * (d.period k / (k x).card)
  let b := fun z => (l z).mass f * (e.period l / (l z).card)
  have row : ∀ x ∈ d.vals, a x * e.period l = b (g x) * d.period k := by
    intro x hx
    have eq := mass_transfer (hk x) f
    rw [mass_map] at eq
    let u := k x
    let v := l (g x)
    change u.mass (fun z => f (proj z)) * v.card = v.mass f * u.card at eq
    have hp : u.card * (d.period k / u.card) = d.period k :=
      Nat.mul_div_cancel' (period_dvd hx)
    have hq : v.card * (e.period l / v.card) = e.period l :=
      Nat.mul_div_cancel' (period_dvd (projection_mem h hx))
    calc a x * e.period l
        = a x * (v.card * (e.period l / v.card)) := congrArg _ hq.symm
      _ = (u.mass (fun z => f (proj z)) * v.card) *
          ((d.period k / u.card) * (e.period l / v.card)) := by unfold a u v; ac_rfl
      _ = b (g x) * (u.card * (d.period k / u.card)) := by rw [eq]; unfold b u v; ac_rfl
      _ = _ := by rw [hp]
  have hm : d.mass a * e.period l = (d.map g).mass b * d.period k := by
    rw [mass_map, ← mass_mul, ← mass_mul]
    exact congrArg listSumNat (List.map_congr_left row)
  rw [← mass_count, ← mass_count, mass_map, bind_mass, bind_mass]
  change d.mass a * (e.card * e.period l) = e.mass b * (d.card * d.period k)
  have he := mass_transfer h b
  change (d.map g).mass b * e.card = e.mass b * d.card at he
  calc _ = d.mass a * e.period l * e.card := by ac_rfl
       _ = (d.map g).mass b * e.card * d.period k := by rw [hm]; ac_rfl
       _ = _ := by rw [he, Nat.mul_assoc]

/-- Independent product, retaining the original coin spaces. -/
@[expose] def SampleDist.product {α β : Type} (d : SampleDist α) (e : SampleDist β) :
    SampleDist (α × β) := seqStep d e.card e.cardPos (fun _ => e.sample)

private theorem product_mass {α β : Type} (d : SampleDist α) (e : SampleDist β)
    (f : α × β → Nat) :
    (d.product e).mass f = d.mass (fun x => e.mass (fun y => f (x,y))) := by
  simp only [SampleDist.mass, SampleDist.product, SampleDist.vals, seqStep,
    List.map_map, Function.comp_def]
  exact finRange_prod_sum d.card e.card e.cardPos (fun i j => f (d.sample i, e.sample j))

private theorem mass_const {α : Type} (d : SampleDist α) (c : Nat) :
    d.mass (fun _ => c) = d.card * c := by
  rw [SampleDist.mass, listSumNat_map_const, SampleDist.vals, List.length_map, length_finRange_eq]

private theorem product_marginals {α β : Type} [DecidableEq α] [DecidableEq β]
    (d : SampleDist α) (e : SampleDist β) :
    (SampleDist.tv ((d.product e).map Prod.fst) d).num = 0 ∧
    (SampleDist.tv ((d.product e).map Prod.snd) e).num = 0 := by
  constructor
  · apply counts_tv_zero
    intro x
    rw [← mass_count, ← mass_count, mass_map, product_mass]
    dsimp only
    have hi (z : α) : e.mass (fun _ => if z = x then 1 else 0) =
        (if z = x then 1 else 0) * e.card :=
      (mass_const e _).trans (Nat.mul_comm _ _)
    simp only [hi, mass_mul]
    change _ = _ * (d.card * e.card)
    ac_rfl
  · apply counts_tv_zero
    intro y
    rw [← mass_count, ← mass_count, mass_map, product_mass]
    dsimp only
    rw [mass_const d (e.mass fun z => if z = y then 1 else 0)]
    change _ = _ * (d.card * e.card)
    ac_rfl

private theorem prob_mass {α : Type} (d : SampleDist α) (p : α → Bool) :
    (d.probOf p).num = d.mass (fun x => if p x then 1 else 0) := by
  simp only [SampleDist.probOf, filter_length_eq_sum, SampleDist.mass, SampleDist.vals,
    List.map_map, Function.comp_def]

private theorem bind_budget {α β : Type} (d : SampleDist α) (k : α → SampleDist β)
    (bad : α → Bool) (fail : β → Bool) (ε δ : QProb)
    (h : QProb.le (d.probOf bad) ε)
    (hk : ∀ x ∈ d.vals, bad x = false → QProb.le ((k x).probOf fail) δ) :
    QProb.le ((d.bind k).probOf fail) (QProb.add ε δ) := by
  let P := d.period k
  let b := fun x => if bad x then 1 else 0
  let f := fun y => if fail y then 1 else 0
  have row : ∀ x ∈ d.vals, (k x).mass f * (P / (k x).card) * δ.den ≤
      b x * (P * δ.den) + δ.num * P := by
    intro x hx
    have he : (k x).card * (P / (k x).card) = P := Nat.mul_div_cancel' (period_dvd hx)
    cases hb : bad x with
    | false =>
      have hi := hk x hx hb
      change ((k x).probOf fail).num * δ.den ≤ δ.num * (k x).card at hi
      rw [prob_mass] at hi
      calc _ = ((k x).mass f * δ.den) * (P / (k x).card) := Nat.mul_right_comm _ _ _
           _ ≤ (δ.num * (k x).card) * (P / (k x).card) := Nat.mul_le_mul_right _ hi
           _ ≤ _ := by rw [Nat.mul_assoc, he]; exact Nat.le_add_left _ _
    | true =>
      have hi : (k x).mass f ≤ (k x).card := by
        rw [show (k x).mass f = ((k x).probOf fail).num from (prob_mass _ _).symm]
        exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (length_finRange_eq _))
      have le := Nat.mul_le_mul_right δ.den (Nat.mul_le_mul_right (P / (k x).card) hi)
      rw [he] at le
      simpa only [b, hb, ↓reduceIte, Nat.one_mul] using
        Nat.le_trans le (Nat.le_add_right _ (δ.num * P))
  have total : (d.bind k).mass f * δ.den ≤ d.mass b * (P * δ.den) + d.card * (δ.num * P) := by
    rw [bind_mass, ← mass_mul, ← mass_mul, ← mass_const d (δ.num * P)]
    unfold SampleDist.mass
    rw [← listSumNat_map_add]
    exact listSumNat_map_le _ _ _ row
  change (d.probOf bad).num * ε.den ≤ ε.num * d.card at h
  rw [prob_mass] at h
  change ((d.bind k).probOf fail).num * (ε.den * δ.den) ≤
    (ε.num * δ.den + δ.num * ε.den) * (d.card * P)
  rw [prob_mass, Nat.add_mul]
  calc _ = (d.bind k).mass f * δ.den * ε.den := by rw [Nat.mul_assoc, Nat.mul_comm δ.den ε.den]
       _ ≤ (d.mass b * (P * δ.den) + d.card * (δ.num * P)) * ε.den := Nat.mul_le_mul_right _ total
       _ = d.mass b * ε.den * (P * δ.den) + δ.num * ε.den * (d.card * P) := by
          rw [Nat.add_mul, Nat.mul_right_comm (d.mass b),
              Nat.mul_comm d.card (δ.num * P), Nat.mul_assoc δ.num P d.card,
              Nat.mul_comm P d.card, Nat.mul_right_comm δ.num]
       _ ≤ _ := Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_right _ h)
         (Nat.le_of_eq (by
           rw [Nat.mul_comm P δ.den, Nat.mul_mul_mul_comm]))) (Nat.le_refl _)

/-- A fixed event on the sample space has probability one if every draw satisfies it. -/
theorem SampleDist.probOf_eq_one {X : Type} (d : SampleDist X) (p : X → Bool)
    (h : ∀ i, p (d.sample i) = true) :
    (d.probOf p).eq QProb.one := by
  change ((finRange d.card).filter fun i => p (d.sample i)).length * 1 = 1 * d.card
  rw [List.filter_eq_self.mpr (fun i _ => h i), length_finRange_eq, Nat.mul_one, Nat.one_mul]

/-- Event inclusion on a common sampler, with repeated outcomes counted at their multiplicity. -/
theorem SampleDist.probOf_mono {X : Type} (d : SampleDist X) {p q : X → Bool}
    (h : ∀ x, p x = true → q x = true) :
    (d.probOf p).le (d.probOf q) := by
  change (d.probOf p).num * d.card ≤ (d.probOf q).num * d.card
  apply Nat.mul_le_mul_right
  rw [prob_mass, prob_mass]
  apply listSumNat_map_le
  intro x _
  cases hp : p x with
  | false => exact Nat.zero_le _
  | true => rw [h x hp]; exact Nat.le_refl _

/-- Charge a prefix event and then only the conditional failure on surviving branches.
Each continuation has its own nonempty sample space. The common period in `bind`
weights each branch by its probability, even for repeated outer values. -/
theorem adaptive_union {X Y : Type} (d : SampleDist X) (k : X → SampleDist Y)
    (bad : X → Bool) (later : X → Y → Bool) (a b : Aurora.Proof.Soundcalc.ExactRat)
    (h₁ : (d.probOf bad).le a)
    (h₂ : ∀ x, bad x = false → ((k x).probOf (later x)).le b) :
    ((d.bind fun x => (k x).map fun y => bad x || later x y).probOf id).le (a.add b) := by
  refine bind_budget d _ bad id a b h₁ ?_
  intro x _ hx
  change ((k x).probOf fun y => bad x || later x y).le b
  rw [hx]
  exact h₂ x hx

/-- A continuation coupling is needed only for related outcomes. On the other
rows independent coins preserve both marginals and the first budget pays for failure. -/
theorem approxCoupling_bind {α β γ δ : Type}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    {d : SampleDist α} {e : SampleDist β} {R : α → β → Bool} {S : γ → δ → Bool}
    {ε η : QProb} (k : α → SampleDist γ) (l : β → SampleDist δ)
    (h : ApproxCoupling d e R ε)
    (hk : ∀ x y, R x y = true → ApproxCoupling (k x) (l y) S η) :
    ApproxCoupling (d.bind k) (e.bind l) S (QProb.add ε η) := by
  obtain ⟨μ, h₁, h₂, hb⟩ := h
  have select : ∀ xs : List (α × β), ∃ j : α × β → SampleDist (γ × δ),
      (∀ p, (SampleDist.tv ((j p).map Prod.fst) (k p.1)).num = 0 ∧
            (SampleDist.tv ((j p).map Prod.snd) (l p.2)).num = 0) ∧
      ∀ p ∈ xs, R p.1 p.2 = true → QProb.le ((j p).probOf fun z => !(S z.1 z.2)) η := by
    intro xs
    induction xs with
    | nil => exact ⟨fun p => (k p.1).product (l p.2), fun _ => product_marginals _ _, by simp⟩
    | cons p ps ih =>
      obtain ⟨j, hj, hjb⟩ := ih
      by_cases hr : R p.1 p.2 = true
      · obtain ⟨ν, hl, hr', he⟩ := hk _ _ hr
        refine ⟨fun q => if q = p then ν else j q, ?_, ?_⟩
        · intro q
          dsimp only
          split
          · subst q; exact ⟨hl, hr'⟩
          · exact hj q
        · intro q hq hrel
          dsimp only
          split
          · exact he
          · next hn => exact hjb q ((List.mem_cons.mp hq).resolve_left hn) hrel
      · refine ⟨j, hj, ?_⟩
        intro q hq hrel
        exact hjb q ((List.mem_cons.mp hq).resolve_left (fun eq => hr (eq ▸ hrel))) hrel
  obtain ⟨j, hj, hjb⟩ := select μ.vals
  refine ⟨μ.bind j, bind_projection μ d Prod.fst Prod.fst j k h₁ (fun p => (hj p).1),
    bind_projection μ e Prod.snd Prod.snd j l h₂ (fun p => (hj p).2),
    bind_budget μ j (fun p => !(R p.1 p.2)) _ ε η hb ?_⟩
  intro p hp hp'
  exact hjb p hp (by simpa using hp')

/-- Finite one-time pad. Each bit has its own fresh uniform coin. -/
@[expose] def otpBit (b : Bool) : SampleDist Bool :=
  ⟨2, by decide, fun i => xor b (i.val == 1)⟩

theorem otp_bit_coupling (a b : Bool) : ApproxCoupling (otpBit a) (otpBit b) (· == ·) QProb.zero := by
  refine ⟨(otpBit a).map (fun x => (x,x)), sampleDist_tv_self _, ?_, ?_⟩
  · cases a <;> cases b <;> decide
  · change _ * 1 ≤ 0 * 2
    cases a <;> decide

theorem approxCoupling_otp_witness :
    ApproxCoupling (otpBit false) (otpBit true) (· == ·) QProb.zero :=
  otp_bit_coupling false true

/-- Enumeration of the bit tape, with the same ordering as tapeSatCount. -/
@[expose] def uniformTape (n : Nat) : SampleDist (RandomTape n) :=
  ⟨(allTapes n).length, by rw [allTapes_length]; exact Nat.pow_pos (by decide), (allTapes n).get⟩

private theorem uniformTape_vals (n : Nat) : (uniformTape n).vals = allTapes n := by
  have get : ∀ xs : List (RandomTape n), (finRange xs.length).map xs.get = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.length_cons, finRange, List.map_cons, List.map_map]
      exact congrArg (a :: ·) ih
  exact get _

/-- A single tape projected to disjoint footprints couples exactly with two
independent tapes, for arbitrary finite-valued observations on each side. -/
theorem bluebell_disjoint_footprint_product_coupling {n : Nat} {α β : Type}
    [DecidableEq α] [DecidableEq β] (F G : TapeFootprint n)
    (X : RandomTape n → α) (Y : RandomTape n → β)
    (hd : FootprintsDisjoint F G) (hx : TapeDependsOnlyOn F X) (hy : TapeDependsOnlyOn G Y) :
    ApproxCoupling ((uniformTape n).map fun t => (X t, Y t))
      (((uniformTape n).map X).product ((uniformTape n).map Y)) (· == ·) QProb.zero := by
  let u := uniformTape n
  let d := u.map fun t => (X t, Y t)
  refine ⟨d.map (fun x => (x,x)), sampleDist_tv_self _, ?_, ?_⟩
  · change (SampleDist.tv d ((u.map X).product (u.map Y))).num = 0
    apply counts_tv_zero
    rintro ⟨a,b⟩
    let f := fun t => if X t = a then 1 else 0
    let g := fun t => if Y t = b then 1 else 0
    have ind : u.mass (fun t => f t * g t) * u.card = u.mass f * u.mass g := by
      have h := bunched_indep_expectation_mul F G f g hd
        (fun t s he => by unfold f; rw [hx t s he])
        (fun t s he => by unfold g; rw [hy t s he])
      simp only [u, SampleDist.mass, uniformTape_vals]
      rw [show (uniformTape n).card = 2 ^ n from allTapes_length n]
      exact h
    have pair : (fun p : α × β => if p = (a,b) then 1 else 0) =
        (fun p => (if p.1 = a then 1 else 0) * (if p.2 = b then 1 else 0)) := by
      funext p
      obtain ⟨x,y⟩ := p
      by_cases ha : x = a <;> by_cases hb : y = b <;> simp [ha,hb]
    have prod : ((u.map X).product (u.map Y)).mass (fun p => if p = (a,b) then 1 else 0) =
        u.mass f * u.mass g := by
      rw [pair, product_mass, mass_map]
      simp only [mass_map]
      change u.mass (fun x => u.mass (fun y => f x * g y)) = _
      have inner (x : RandomTape n) : u.mass (fun y => f x * g y) = f x * u.mass g := by
        simp only [Nat.mul_comm (f x), mass_mul]
      simp only [inner, mass_mul]
    rw [← mass_count, ← mass_count, prod, pair]
    unfold d
    rw [mass_map]
    change u.mass (fun t => f t * g t) * (u.card * u.card) = u.mass f * u.mass g * u.card
    rw [← Nat.mul_assoc, ind]
  · change ((d.map (fun x => (x,x))).probOf _).num * 1 ≤ 0 * _
    rw [prob_mass, mass_map]
    simp [mass_const]

@[expose] def andEvent {n : Nat} (a b : RandomTape n → Bool) : RandomTape n → Bool :=
  fun t => a t && b t

/-- Cross-multiplication also covers null conditioning events, without dividing by zero. -/
theorem cond_disjoint_footprints_independent {n : Nat} (F G : TapeFootprint n)
    (E₁ E₂ C₁ C₂ : RandomTape n → Bool) (hd : FootprintsDisjoint F G)
    (he : TapeDependsOnlyOn F E₁) (hf : TapeDependsOnlyOn G E₂)
    (hc : TapeDependsOnlyOn F C₁) (hk : TapeDependsOnlyOn G C₂) :
    tapeSatCount (andEvent (andEvent E₁ E₂) (andEvent C₁ C₂)) * tapeSatCount (andEvent C₁ C₂) =
      tapeSatCount (andEvent E₁ (andEvent C₁ C₂)) * tapeSatCount (andEvent E₂ (andEvent C₁ C₂)) := by
  have hx : TapeDependsOnlyOn F (andEvent E₁ C₁) := fun t s h => by
    unfold andEvent; rw [he t s h, hc t s h]
  have hy : TapeDependsOnlyOn G (andEvent E₂ C₂) := fun t s h => by
    unfold andEvent; rw [hf t s h, hk t s h]
  have factor (a b : RandomTape n → Bool) (ha : TapeDependsOnlyOn F a)
      (hb : TapeDependsOnlyOn G b) :
      tapeSatCount (andEvent a b) * 2^n = tapeSatCount a * tapeSatCount b :=
    disjoint_footprints_event_independent F G a b hd ha hb
  have shuffle : andEvent (andEvent E₁ E₂) (andEvent C₁ C₂) =
      andEvent (andEvent E₁ C₁) (andEvent E₂ C₂) := by
    funext t; unfold andEvent; ac_rfl
  have swap : andEvent E₂ (andEvent C₁ C₂) = andEvent C₁ (andEvent E₂ C₂) := by
    funext t; unfold andEvent; ac_rfl
  have assoc : andEvent E₁ (andEvent C₁ C₂) = andEvent (andEvent E₁ C₁) C₂ := by
    funext t; exact (Bool.and_assoc _ _ _).symm
  rw [shuffle, swap, assoc]
  have pos : 0 < 2^n := Nat.pow_pos (by decide)
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos pos pos)
  have regroup (a b c : Nat) : a * b * (c * c) = a * c * (b * c) := by ac_rfl
  rw [regroup, regroup (tapeSatCount (andEvent (andEvent E₁ C₁) C₂)) _ (2^n),
      factor _ _ hx hy, factor _ _ hc hk, factor _ _ hx hk, factor _ _ hc hy]
  ac_rfl

/-- Fresh independent XOR pads. Recursive products keep the sample space at
exactly two choices per bit even for repeated plaintext bits. -/
@[expose] def otpBuffer : List Bool → SampleDist (List Bool)
  | [] => SampleDist.pure []
  | b :: bs => ((otpBit b).product (otpBuffer bs)).map (fun p => p.1 :: p.2)

theorem otpBuffer_card (bs : List Bool) : (otpBuffer bs).card = 2 ^ bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change 2 * (otpBuffer bs).card = 2 ^ (bs.length + 1)
    rw [ih, Nat.pow_succ, Nat.mul_comm]

private theorem otpBuffer_mass {xs ys : List Bool} (he : xs.length = ys.length)
    (f : List Bool → Nat) : (otpBuffer xs).mass f = (otpBuffer ys).mass f := by
  induction xs generalizing ys f with
  | nil => cases ys with
    | nil => rfl
    | cons => cases he
  | cons x xs ih =>
    cases ys with
    | nil => cases he
    | cons y ys =>
      have eq := ih (ys := ys) (Nat.succ.inj he)
      rw [otpBuffer, otpBuffer, mass_map, mass_map, product_mass, product_mass]
      simp only [eq]
      have coin (g : Bool → Nat) : (otpBit x).mass g = (otpBit y).mass g := by
        have sum (b : Bool) : (otpBit b).mass g = g false + g true := by
          cases b with
          | false => rfl
          | true => exact Nat.add_comm _ _
        exact (sum x).trans (sum y).symm
      exact coin _

/-- Every observed output has identical mass under an arbitrary deterministic
view of the ciphertext. The result includes noninjective observation maps. -/
theorem otpBuffer_map_tv_zero {α : Type} [DecidableEq α] (view : List Bool → α)
    (xs ys : List Bool) (he : xs.length = ys.length) :
    (SampleDist.tv ((otpBuffer xs).map view) ((otpBuffer ys).map view)).num = 0 := by
  apply counts_tv_zero
  intro z
  rw [← mass_count, ← mass_count, mass_map, mass_map, otpBuffer_mass he]
  simp only [SampleDist.map, otpBuffer_card, he]

theorem otpBuffer_tv_zero (xs ys : List Bool) (he : xs.length = ys.length) :
    (SampleDist.tv (otpBuffer xs) (otpBuffer ys)).num = 0 :=
  otpBuffer_map_tv_zero id xs ys he

theorem tv_zero_exact {α : Type} [DecidableEq α] {d e : SampleDist α}
    (h : (SampleDist.tv d e).num = 0) : QProb.eq (SampleDist.tv d e) QProb.zero := by
  change _ * 1 = 0 * _
  rw [h, Nat.zero_mul, Nat.zero_mul]

/-- Exact law of total probability for `SampleDist.bind`:
`Pr_{b ← (d.bind k)}[p b]` has numerator equal to the LCM-weighted branch sum over `d` and
denominator `d.card * d.period k`. -/
theorem SampleDist.probOf_bind_exact {α β : Type} (d : SampleDist α) (k : α → SampleDist β)
    (p : β → Bool) :
    ((d.bind k).probOf p).num =
      d.mass (fun x => ((k x).probOf p).num * (d.period k / (k x).card)) ∧
    ((d.bind k).probOf p).den = d.card * d.period k := by
  refine ⟨?_, rfl⟩
  rw [prob_mass, bind_mass]
  unfold SampleDist.mass
  apply congrArg listSumNat
  apply List.map_congr_left
  intro x _
  rw [prob_mass]
  rfl

/-- Multi-branch non-vacuity witness for `SampleDist.probOf_bind_exact` with heterogeneous
continuation sample spaces (`card = 2` vs `card = 3`, `period = lcm 2 3 = 6`):
drawing a fair bit `b` then `1/2` if `b = false` else `1/3` if `b = true` yields exact probability
`5 / 12` (`(3 + 2) / (2 * 6)`). -/
theorem sampleDist_probOf_bind_witness :
    let d := otpBit false
    let k : Bool → SampleDist Bool := fun b =>
      if b then ⟨3, by decide, fun i => i.val == 0⟩
      else otpBit false
    d.period k = 6 ∧
    ((d.bind k).probOf id).num = 5 ∧
    ((d.bind k).probOf id).den = 12 ∧
    QProb.eq ((d.bind k).probOf id) (Aurora.Proof.Soundcalc.ExactRat.mkPos 5 12 (by decide)) := by
  dsimp only [SampleDist.period, SampleDist.bind]
  exact ⟨by decide, by decide, by decide, by unfold QProb.eq; decide⟩

end Aurora.Prob.FinProb

end
