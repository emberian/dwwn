module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prob.FinProb.Distributions

public section

namespace Aurora.Prob.FinProb

open Aurora.Proof.MBP

theorem countIn_map_eq_listSumNat {α β : Type} [DecidableEq α]
    (x : α) (s : β → α) (l : List β) :
    countIn x (l.map s) = listSumNat (l.map fun i => if s i = x then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, countIn, listSumNat, ih]

private theorem vecNodup_map_inj {α β : Type} (f : α → β)
    (hInj : ∀ a b, f a = f b → a = b) :
    {l : List α} → VecNodup l → VecNodup (l.map f)
  | [], .nil => .nil
  | _ :: _, .cons hNot hTl =>
    .cons (fun hIn => by
      obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hIn
      exact hNot (hInj y _ hyEq ▸ hy)) (vecNodup_map_inj f hInj hTl)

/-- **Bijection Invariance of `SampleDist` Counts (`sampleDist_countIn_eq_of_bijection`):**
If `f : Fin d₁.card → Fin d₂.card` and `g : Fin d₂.card → Fin d₁.card` form a bijection preserving
`sample`, then `d₁` and `d₂` have identical outcome multiplicities for every `x : α`. -/
theorem sampleDist_countIn_eq_of_bijection {α : Type} [DecidableEq α]
    (d₁ d₂ : SampleDist α)
    (f : Fin d₁.card → Fin d₂.card) (g : Fin d₂.card → Fin d₁.card)
    (hgf : ∀ i, g (f i) = i) (hfg : ∀ j, f (g j) = j)
    (hSample : ∀ i, d₂.sample (f i) = d₁.sample i) (x : α) :
    countIn x d₁.vals = countIn x d₂.vals := by
  unfold SampleDist.vals
  rw [countIn_map_eq_listSumNat, countIn_map_eq_listSumNat]
  have hMapEq :
      (finRange d₁.card).map (fun i => if d₁.sample i = x then 1 else 0) =
      ((finRange d₁.card).map f).map (fun j => if d₂.sample j = x then 1 else 0) := by
    rw [List.map_map]
    refine congrArg (fun fn => List.map fn (finRange d₁.card)) ?_
    funext i
    dsimp only [Function.comp]
    rw [hSample i]
  rw [hMapEq]
  have hInj : ∀ a b : Fin d₁.card, f a = f b → a = b := by
    intro a b hEq
    have := congrArg g hEq
    rwa [hgf a, hgf b] at this
  apply listSumNat_map_eq_of_support _ ((finRange d₁.card).map f) (finRange d₂.card)
    (vecNodup_map_inj f hInj (nodup_finRange d₁.card)) (nodup_finRange d₂.card)
  intro j _
  constructor
  · intro _; exact mem_finRange j
  · intro _; exact List.mem_map.mpr ⟨g j, mem_finRange (g j), hfg j⟩

/-- **Bijection Invariance of `SampleDist.tv` (`sampleDist_tv_zero_of_bijection`):**
Two `SampleDist`s of equal cardinality related by a sample-preserving bijection have exact `0`
total-variation distance (`(SampleDist.tv d₁ d₂).num = 0`). -/
theorem sampleDist_tv_zero_of_bijection {α : Type} [DecidableEq α]
    (d₁ d₂ : SampleDist α) (hCard : d₁.card = d₂.card)
    (f : Fin d₁.card → Fin d₂.card) (g : Fin d₂.card → Fin d₁.card)
    (hgf : ∀ i, g (f i) = i) (hfg : ∀ j, f (g j) = j)
    (hSample : ∀ i, d₂.sample (f i) = d₁.sample i) :
    (SampleDist.tv d₁ d₂).num = 0 := by
  unfold SampleDist.tv
  dsimp only
  apply listSumNat_map_eq_zero
  intro x _
  rw [sampleDist_countIn_eq_of_bijection d₁ d₂ f g hgf hfg hSample x, hCard,
      absDiff, Nat.sub_self]

/-- Any `0`-TV pair satisfies `QProb.le (SampleDist.tv d₁ d₂) ε` for every `ε : QProb`. -/
theorem sampleDist_tv_zero_le {α : Type} [DecidableEq α]
    {d₁ d₂ : SampleDist α} {ε : QProb}
    (hZero : (SampleDist.tv d₁ d₂).num = 0) :
    QProb.le (SampleDist.tv d₁ d₂) ε := by
  unfold QProb.le Aurora.Proof.Soundcalc.ExactRat.le
  rw [hZero, Nat.zero_mul]
  exact Nat.zero_le _

/-- Left-transfer of a TV bound across a `0`-TV equivalence (`sampleDist_tv_le_of_zero_left`). -/
theorem sampleDist_tv_le_of_zero_left {α : Type} [DecidableEq α]
    {d₁ d₂ d₃ : SampleDist α} {ε : QProb}
    (hZero : (SampleDist.tv d₁ d₂).num = 0)
    (hLe : QProb.le (SampleDist.tv d₂ d₃) ε) :
    QProb.le (SampleDist.tv d₁ d₃) ε := by
  have hTri := sampleDistTv_triangle d₁ d₂ d₃
  have hAddZero : QProb.le (QProb.add (SampleDist.tv d₁ d₂) (SampleDist.tv d₂ d₃))
      (SampleDist.tv d₂ d₃) := by
    unfold QProb.le QProb.add Aurora.Proof.Soundcalc.ExactRat.le Aurora.Proof.Soundcalc.ExactRat.add
    dsimp only
    rw [hZero, Nat.zero_mul, Nat.zero_add, Nat.mul_assoc,
        Nat.mul_comm (SampleDist.tv d₁ d₂).den (SampleDist.tv d₂ d₃).den, ← Nat.mul_assoc]
    exact Nat.le_refl _
  exact QProb.le_trans hTri (QProb.le_trans hAddZero hLe)

/-- Right-transfer of a TV bound across a `0`-TV equivalence (`sampleDist_tv_le_of_zero_right`). -/
theorem sampleDist_tv_le_of_zero_right {α : Type} [DecidableEq α]
    {d₁ d₂ d₃ : SampleDist α} {ε : QProb}
    (hZero : (SampleDist.tv d₂ d₃).num = 0)
    (hLe : QProb.le (SampleDist.tv d₁ d₂) ε) :
    QProb.le (SampleDist.tv d₁ d₃) ε := by
  have hTri := sampleDistTv_triangle d₁ d₂ d₃
  have hAddZero : QProb.le (QProb.add (SampleDist.tv d₁ d₂) (SampleDist.tv d₂ d₃))
      (SampleDist.tv d₁ d₂) := by
    unfold QProb.le QProb.add Aurora.Proof.Soundcalc.ExactRat.le Aurora.Proof.Soundcalc.ExactRat.add
    dsimp only
    rw [hZero, Nat.zero_mul, Nat.add_zero, Nat.mul_assoc,
        Nat.mul_comm (SampleDist.tv d₂ d₃).den (SampleDist.tv d₁ d₂).den, ← Nat.mul_assoc]
    exact Nat.le_refl _
  exact QProb.le_trans hTri (QProb.le_trans hAddZero hLe)

/-- Sequential two-step uniform sampling: draw `a ← d₁`, then draw `b ← k a` over `Fin n₂`. -/
@[expose] def seqStep {α β : Type} (d₁ : SampleDist α) (n₂ : Nat) (hn₂ : 0 < n₂)
    (k : α → Fin n₂ → β) : SampleDist (α × β) where
  card    := d₁.card * n₂
  cardPos := Nat.mul_pos d₁.cardPos hn₂
  sample  := fun idx =>
    let i : Fin d₁.card := ⟨idx.val / n₂, (Nat.div_lt_iff_lt_mul hn₂).mpr idx.isLt⟩
    let j : Fin n₂ := ⟨idx.val % n₂, Nat.mod_lt idx.val hn₂⟩
    (d₁.sample i, k (d₁.sample i) j)

theorem length_finRange_eq : (n : Nat) → (finRange n).length = n
  | 0 => rfl
  | n + 1 => by simp only [finRange, List.length_cons, List.length_map, length_finRange_eq n]

theorem filter_length_eq_sum {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = listSumNat (l.map fun x => if p x then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter, List.map_cons, listSumNat]
    cases p a <;> simp [ih, Nat.add_comm]

theorem finRange_prod_sum (n₁ n₂ : Nat) (hn₂ : 0 < n₂)
    (f : Fin n₁ → Fin n₂ → Nat) :
    listSumNat ((finRange (n₁ * n₂)).map fun idx =>
      f ⟨idx.val / n₂, (Nat.div_lt_iff_lt_mul hn₂).mpr idx.isLt⟩
        ⟨idx.val % n₂, Nat.mod_lt idx.val hn₂⟩) =
    listSumNat ((finRange n₁).map fun i => listSumNat ((finRange n₂).map fun j => f i j)) := by
  let pairOf : Fin (n₁ * n₂) → Fin n₁ × Fin n₂ := fun idx =>
    (⟨idx.val / n₂, (Nat.div_lt_iff_lt_mul hn₂).mpr idx.isLt⟩,
     ⟨idx.val % n₂, Nat.mod_lt idx.val hn₂⟩)
  let prodList : List (Fin n₁ × Fin n₂) :=
    (finRange n₁).flatMap fun i => (finRange n₂).map fun j => (i, j)
  have hFlatSum :
      listSumNat ((finRange n₁).map fun i => listSumNat ((finRange n₂).map fun j => f i j)) =
      listSumNat (prodList.map fun p => f p.1 p.2) := by
    have hAppend : ∀ a b : List Nat, listSumNat (a ++ b) = listSumNat a + listSumNat b := by
      intro a b; induction a with
      | nil => simp [listSumNat]
      | cons x xs ih => simp [listSumNat, ih, Nat.add_assoc]
    have aux : ∀ (l₁ : List (Fin n₁)),
        listSumNat (l₁.map fun i => listSumNat ((finRange n₂).map fun j => f i j)) =
        listSumNat ((l₁.flatMap fun i => (finRange n₂).map fun j => (i, j)).map fun p => f p.1 p.2) := by
      intro l₁
      induction l₁ with
      | nil => rfl
      | cons i rest ih =>
        simp only [List.map_cons, List.flatMap_cons, List.map_append, listSumNat, hAppend, ih,
          List.map_map]
        rfl
    exact aux (finRange n₁)
  rw [hFlatSum]
  have hMapEq :
      listSumNat ((finRange (n₁ * n₂)).map fun idx => f (pairOf idx).1 (pairOf idx).2) =
      listSumNat (((finRange (n₁ * n₂)).map pairOf).map fun p => f p.1 p.2) := by
    rw [List.map_map]; rfl
  rw [hMapEq]
  have hNodupLeft : VecNodup ((finRange (n₁ * n₂)).map pairOf) := by
    have hInj : ∀ a b : Fin (n₁ * n₂), pairOf a = pairOf b → a = b := by
      intro a b hEq
      have hDiv : a.val / n₂ = b.val / n₂ := congrArg (fun p => p.1.val) hEq
      have hMod : a.val % n₂ = b.val % n₂ := congrArg (fun p => p.2.val) hEq
      apply Fin.ext
      have ha := Nat.div_add_mod a.val n₂
      have hb := Nat.div_add_mod b.val n₂
      rw [← ha, ← hb, hDiv, hMod]
    have aux : ∀ l : List (Fin (n₁ * n₂)), VecNodup l → VecNodup (l.map pairOf) := by
      intro l hl
      induction hl with
      | nil => exact .nil
      | @cons x xs hNot _ ih =>
        refine .cons ?_ ih
        intro hIn
        obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hIn
        exact hNot (hInj y x hyEq ▸ hy)
    exact aux (finRange (n₁ * n₂)) (nodup_finRange (n₁ * n₂))
  have hNodupRight : VecNodup prodList := by
    have hApp : ∀ {α : Type} (l₁ l₂ : List α), VecNodup l₁ → VecNodup l₂ →
        (∀ x ∈ l₁, x ∉ l₂) → VecNodup (l₁ ++ l₂) := by
      intro α l₁ l₂ h1 h2 hDisj
      induction h1 with
      | nil => exact h2
      | @cons x xs hNot _ ih =>
        refine .cons ?_ (ih (fun z hz => hDisj z (.tail _ hz)))
        intro hMem
        cases List.mem_append.mp hMem with
        | inl hInXs => exact hNot hInXs
        | inr hInL2 => exact hDisj x (.head _) hInL2
    have aux : ∀ (l₁ : List (Fin n₁)), VecNodup l₁ →
        VecNodup (l₁.flatMap fun i => (finRange n₂).map fun j => (i, j)) := by
      intro l₁ hl₁
      induction hl₁ with
      | nil => exact .nil
      | @cons i rest hNot _ ih =>
        simp only [List.flatMap_cons]
        apply hApp
        · have hRow : ∀ l₂ : List (Fin n₂), VecNodup l₂ → VecNodup (l₂.map fun j => (i, j)) := by
            intro l₂ hl₂
            induction hl₂ with
            | nil => exact .nil
            | @cons j js hnj _ ihr =>
              refine .cons ?_ ihr
              intro hIn
              obtain ⟨j', hj', hjEq⟩ := List.mem_map.mp hIn
              have : j' = j := Prod.mk.inj hjEq |>.2
              exact hnj (this ▸ hj')
          exact hRow (finRange n₂) (nodup_finRange n₂)
        · exact ih
        · intro p hp hInRest
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
          obtain ⟨i', hi', hp'⟩ := List.mem_flatMap.mp hInRest
          obtain ⟨j', _, hPairEq⟩ := List.mem_map.mp hp'
          have : i' = i := Prod.mk.inj hPairEq |>.1
          exact hNot (this ▸ hi')
    exact aux (finRange n₁) (nodup_finRange n₁)
  apply listSumNat_map_eq_of_support _ _ prodList hNodupLeft hNodupRight
  intro p _
  constructor
  · intro _
    exact List.mem_flatMap.mpr ⟨p.1, mem_finRange p.1,
      List.mem_map.mpr ⟨p.2, mem_finRange p.2, rfl⟩⟩
  · intro _
    have hLt : p.1.val * n₂ + p.2.val < n₁ * n₂ := by
      have h1 : p.1.val + 1 ≤ n₁ := p.1.isLt
      have hMul : (p.1.val + 1) * n₂ ≤ n₁ * n₂ := Nat.mul_le_mul_right n₂ h1
      have h2 : p.2.val < n₂ := p.2.isLt
      rw [Nat.add_mul, Nat.one_mul] at hMul
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h2 _) hMul
    let idx : Fin (n₁ * n₂) := ⟨p.1.val * n₂ + p.2.val, hLt⟩
    refine List.mem_map.mpr ⟨idx, mem_finRange idx, ?_⟩
    apply Prod.ext
    · apply Fin.ext
      dsimp only [pairOf, idx]
      have hDiv : (p.2.val + p.1.val * n₂) / n₂ = p.2.val / n₂ + p.1.val :=
        Nat.add_mul_div_right p.2.val p.1.val hn₂
      have hZero : p.2.val / n₂ = 0 := Nat.div_eq_of_lt p.2.isLt
      rw [Nat.add_comm (p.1.val * n₂) p.2.val, hDiv, hZero, Nat.zero_add]
    · apply Fin.ext
      dsimp only [pairOf, idx]
      rw [Nat.add_comm (p.1.val * n₂) p.2.val, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt p.2.isLt]

/-- **Eris Error-Credit Split (`eris_credit_split_sound`):**
Across an adaptive two-step probabilistic execution `seqStep d₁ n₂ hn₂ k`, if step 1 satisfies
error-credit bound `ε₁` on `bad₁` and step 2 satisfies error-credit bound `ε₂` on `bad₂ a` for every
intermediate value `a`, then the joint failure event `bad₁ a || bad₂ a b` is bounded by `ε₁ + ε₂`. -/
theorem eris_credit_split_sound {α β : Type}
    (d₁ : SampleDist α) (n₂ : Nat) (hn₂ : 0 < n₂) (k : α → Fin n₂ → β)
    (bad₁ : α → Bool) (bad₂ : α → β → Bool) (ε₁ ε₂ : QProb)
    (h₁ : QProb.le (d₁.probOf bad₁) ε₁)
    (h₂ : ∀ a : α, QProb.le (({ card := n₂, cardPos := hn₂, sample := k a } : SampleDist β).probOf (bad₂ a)) ε₂) :
    QProb.le ((seqStep d₁ n₂ hn₂ k).probOf (fun p => bad₁ p.1 || bad₂ p.1 p.2)) (QProb.add ε₁ ε₂) := by
  unfold SampleDist.probOf QProb.le Aurora.Proof.Soundcalc.ExactRat.le at h₁ h₂ ⊢
  unfold seqStep QProb.add Aurora.Proof.Soundcalc.ExactRat.add
  dsimp only at h₁ h₂ ⊢
  rw [filter_length_eq_sum]
  rw [finRange_prod_sum d₁.card n₂ hn₂ (fun i j =>
    if (bad₁ (d₁.sample i) || bad₂ (d₁.sample i) (k (d₁.sample i) j)) then 1 else 0)]
  have hPointwise :
      listSumNat ((finRange d₁.card).map fun i =>
        listSumNat ((finRange n₂).map fun j =>
          if (bad₁ (d₁.sample i) || bad₂ (d₁.sample i) (k (d₁.sample i) j)) then 1 else 0)) ≤
      listSumNat ((finRange d₁.card).map fun i =>
        (if bad₁ (d₁.sample i) then 1 else 0) * n₂ +
        listSumNat ((finRange n₂).map fun j =>
          if bad₂ (d₁.sample i) (k (d₁.sample i) j) then 1 else 0)) := by
    apply listSumNat_map_le
    intro i _
    have hInner :
        listSumNat ((finRange n₂).map fun j =>
          if (bad₁ (d₁.sample i) || bad₂ (d₁.sample i) (k (d₁.sample i) j)) then 1 else 0) ≤
        listSumNat ((finRange n₂).map fun j =>
          (if bad₁ (d₁.sample i) then 1 else 0) +
          (if bad₂ (d₁.sample i) (k (d₁.sample i) j) then 1 else 0)) := by
      apply listSumNat_map_le
      intro j _
      cases bad₁ (d₁.sample i) <;> cases bad₂ (d₁.sample i) (k (d₁.sample i) j) <;> decide
    refine Nat.le_trans hInner ?_
    rw [listSumNat_map_add, listSumNat_map_const, length_finRange_eq n₂, Nat.mul_comm]
    exact Nat.le_refl _
  rw [listSumNat_map_add, listSumNat_map_mul_right] at hPointwise
  have hMul := Nat.mul_le_mul_right (ε₁.den * ε₂.den) hPointwise
  rw [Nat.add_mul] at hMul
  have hStep1 :
      listSumNat ((finRange d₁.card).map fun i => if bad₁ (d₁.sample i) then 1 else 0) * n₂ *
        (ε₁.den * ε₂.den) ≤
      ε₁.num * ε₂.den * (d₁.card * n₂) := by
    rw [← filter_length_eq_sum (finRange d₁.card) (fun i => bad₁ (d₁.sample i))]
    have hScaled := Nat.mul_le_mul_right (n₂ * ε₂.den) h₁
    have hL :
        ((finRange d₁.card).filter fun i => bad₁ (d₁.sample i)).length * ε₁.den * (n₂ * ε₂.den) =
        ((finRange d₁.card).filter fun i => bad₁ (d₁.sample i)).length * n₂ * (ε₁.den * ε₂.den) := by
      simp only [Nat.mul_assoc]
      exact congrArg (((finRange d₁.card).filter fun i => bad₁ (d₁.sample i)).length * ·)
        (by rw [← Nat.mul_assoc ε₁.den n₂ ε₂.den, Nat.mul_comm ε₁.den n₂, Nat.mul_assoc])
    have hR :
        ε₁.num * d₁.card * (n₂ * ε₂.den) = ε₁.num * ε₂.den * (d₁.card * n₂) := by
      simp only [Nat.mul_assoc]
      exact congrArg (ε₁.num * ·)
        (by rw [← Nat.mul_assoc d₁.card n₂ ε₂.den, Nat.mul_comm (d₁.card * n₂) ε₂.den])
    rwa [hL, hR] at hScaled
  have hStep2 :
      listSumNat ((finRange d₁.card).map fun i =>
        listSumNat ((finRange n₂).map fun j =>
          if bad₂ (d₁.sample i) (k (d₁.sample i) j) then 1 else 0)) * (ε₁.den * ε₂.den) ≤
      ε₂.num * ε₁.den * (d₁.card * n₂) := by
    rw [← listSumNat_map_mul_right]
    have hEach :
        listSumNat ((finRange d₁.card).map fun i =>
          listSumNat ((finRange n₂).map fun j =>
            if bad₂ (d₁.sample i) (k (d₁.sample i) j) then 1 else 0) * (ε₁.den * ε₂.den)) ≤
        listSumNat ((finRange d₁.card).map fun _ => ε₂.num * n₂ * ε₁.den) := by
      apply listSumNat_map_le
      intro i _
      have hi := h₂ (d₁.sample i)
      rw [filter_length_eq_sum] at hi
      have hSc := Nat.mul_le_mul_right ε₁.den hi
      have hSwap :
          listSumNat ((finRange n₂).map fun j =>
            if bad₂ (d₁.sample i) (k (d₁.sample i) j) then 1 else 0) * (ε₁.den * ε₂.den) =
          listSumNat ((finRange n₂).map fun j =>
            if bad₂ (d₁.sample i) (k (d₁.sample i) j) then 1 else 0) * ε₂.den * ε₁.den := by
        rw [Nat.mul_comm ε₁.den ε₂.den, ← Nat.mul_assoc]
      rwa [hSwap]
    refine Nat.le_trans hEach ?_
    rw [listSumNat_map_const, length_finRange_eq d₁.card]
    have hEq : d₁.card * (ε₂.num * n₂ * ε₁.den) = ε₂.num * ε₁.den * (d₁.card * n₂) := by
      simp only [Nat.mul_assoc]
      calc d₁.card * (ε₂.num * (n₂ * ε₁.den))
          = ε₂.num * (d₁.card * (n₂ * ε₁.den)) := by
              rw [← Nat.mul_assoc d₁.card ε₂.num, Nat.mul_comm d₁.card ε₂.num, Nat.mul_assoc]
        _ = ε₂.num * (d₁.card * (ε₁.den * n₂)) := by rw [Nat.mul_comm n₂ ε₁.den]
        _ = ε₂.num * (ε₁.den * (d₁.card * n₂)) := by
              rw [← Nat.mul_assoc d₁.card ε₁.den, Nat.mul_comm d₁.card ε₁.den, Nat.mul_assoc]
    exact Nat.le_of_eq hEq
  refine Nat.le_trans hMul ?_
  rw [Nat.add_mul]
  exact Nat.add_le_add hStep1 hStep2

/-! ## 3. Bunched `*`-Independence Over Disjoint Tape Footprints (`RandomTape`, `TapeFootprint`) -/

/-- `n`-bit uniform random tape `Fin n → Bool`. -/
abbrev RandomTape (n : Nat) := Fin n → Bool

/-- Spatial bit-index footprint on an `n`-bit random tape. -/
abbrev TapeFootprint (n : Nat) := List (Fin n)

/-- Prepend bit `b` at coordinate `0` of an `n`-bit tape. -/
@[expose] def consTape {n : Nat} (b : Bool) (t : RandomTape n) : RandomTape (n + 1) :=
  fun ⟨i, hi⟩ =>
    match i with
    | 0 => b
    | k + 1 => t ⟨k, Nat.lt_of_succ_lt_succ hi⟩

/-- Exhaustive enumeration of all `2^n` Boolean assignments on `RandomTape n`. -/
@[expose] def allTapes : (n : Nat) → List (RandomTape n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (allTapes n).map (consTape false) ++ (allTapes n).map (consTape true)

/-- Exact count of `n`-bit tapes satisfying event `E`. -/
@[expose] def tapeSatCount {n : Nat} (E : RandomTape n → Bool) : Nat :=
  ((allTapes n).filter E).length

/-- Exact sum of a `Nat`-valued observable `X` over all `2^n` tapes. -/
@[expose] def tapeObsSum {n : Nat} (X : RandomTape n → Nat) : Nat :=
  listSumNat ((allTapes n).map X)

/-- Footprint locality for any observable `f : RandomTape n → α`. -/
@[expose] def TapeDependsOnlyOn {n : Nat} {α : Type}
    (F : TapeFootprint n) (f : RandomTape n → α) : Prop :=
  ∀ t₁ t₂ : RandomTape n, (∀ i ∈ F, t₁ i = t₂ i) → f t₁ = f t₂

/-- Spatial disjointness `F₁ ⊥ F₂` (bunched separating conjunction `*` footprint separation). -/
@[expose] def FootprintsDisjoint {n : Nat} (F₁ F₂ : TapeFootprint n) : Prop :=
  ∀ i : Fin n, i ∈ F₁ → i ∉ F₂

/-- Shift a footprint on `Fin (n + 1)` down to `Fin n` by dropping index `0` and decrementing indices `> 0`. -/
@[expose] def tailFootprint {n : Nat} : TapeFootprint (n + 1) → TapeFootprint n
  | [] => []
  | ⟨0, _⟩ :: rest => tailFootprint rest
  | ⟨k + 1, hk⟩ :: rest => ⟨k, Nat.lt_of_succ_lt_succ hk⟩ :: tailFootprint rest

private theorem mem_tailFootprint_iff {n : Nat} (j : Fin n) :
    (F : TapeFootprint (n + 1)) →
      (j ∈ tailFootprint F ↔ (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1)) ∈ F)
  | [] => by simp [tailFootprint]
  | ⟨0, _⟩ :: rest => by
    unfold tailFootprint
    rw [mem_tailFootprint_iff j rest, List.mem_cons]
    constructor
    · intro h; exact Or.inr h
    · rintro (hEq | hTl)
      · have hv : j.val + 1 = 0 := congrArg Fin.val hEq
        cases hv
      · exact hTl
  | ⟨k + 1, hk⟩ :: rest => by
    unfold tailFootprint
    rw [List.mem_cons, List.mem_cons, mem_tailFootprint_iff j rest]
    constructor
    · rintro (hEq | hTl)
      · left; exact Fin.ext (congrArg (· + 1) (congrArg Fin.val hEq))
      · exact Or.inr hTl
    · rintro (hEq | hTl)
      · left; exact Fin.ext (Nat.succ.inj (congrArg Fin.val hEq))
      · exact Or.inr hTl

private theorem tailFootprint_disjoint {n : Nat} {F₁ F₂ : TapeFootprint (n + 1)}
    (hDisj : FootprintsDisjoint F₁ F₂) :
    FootprintsDisjoint (tailFootprint F₁) (tailFootprint F₂) := by
  intro j hj₁ hj₂
  exact hDisj ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    ((mem_tailFootprint_iff j F₁).mp hj₁) ((mem_tailFootprint_iff j F₂).mp hj₂)

private theorem consTape_depends_tail {n : Nat} {α : Type}
    {F : TapeFootprint (n + 1)} {f : RandomTape (n + 1) → α}
    (hDep : TapeDependsOnlyOn F f) (b : Bool) :
    TapeDependsOnlyOn (tailFootprint F) (fun t => f (consTape b t)) := by
  intro t₁ t₂ hEq
  apply hDep
  intro ⟨i, hi⟩ hIn
  cases i with
  | zero => rfl
  | succ k =>
    exact hEq ⟨k, Nat.lt_of_succ_lt_succ hi⟩
      ((mem_tailFootprint_iff ⟨k, Nat.lt_of_succ_lt_succ hi⟩ F).mpr hIn)

private theorem consTape_indep_of_zero_not_mem {n : Nat} {α : Type}
    {F : TapeFootprint (n + 1)} {f : RandomTape (n + 1) → α}
    (hDep : TapeDependsOnlyOn F f)
    (hNot0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ∉ F)
    (t : RandomTape n) :
    f (consTape true t) = f (consTape false t) := by
  apply hDep
  intro ⟨i, hi⟩ hIn
  cases i with
  | zero => exact absurd hIn hNot0
  | succ k => rfl

theorem allTapes_length (n : Nat) : (allTapes n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [allTapes, List.length_append, List.length_map, ih, Nat.pow_succ, Nat.mul_two]

private theorem listSumNat_append_local (a b : List Nat) :
    listSumNat (a ++ b) = listSumNat a + listSumNat b := by
  induction a with
  | nil => simp [listSumNat]
  | cons x xs ih => simp [listSumNat, ih, Nat.add_assoc]

/-- **Bunched `*`-Independence Expectation Factorization (`bunched_indep_expectation_mul`):**
For any two `Nat`-valued observables `X₁, X₂` depending only on disjoint bit footprints
`F₁ ⊥ F₂` of an `n`-bit uniform tape, the sum of their product over all `2^n` tapes factors
**exactly**: $\bigl(\sum_t X_1(t) X_2(t)\bigr) \cdot 2^n = \bigl(\sum_t X_1(t)\bigr)\bigl(\sum_t X_2(t)\bigr)$. -/
theorem bunched_indep_expectation_mul :
    {n : Nat} → (F₁ F₂ : TapeFootprint n) → (X₁ X₂ : RandomTape n → Nat) →
    FootprintsDisjoint F₁ F₂ →
    TapeDependsOnlyOn F₁ X₁ →
    TapeDependsOnlyOn F₂ X₂ →
    tapeObsSum (fun t => X₁ t * X₂ t) * (2 ^ n) = tapeObsSum X₁ * tapeObsSum X₂
  | 0, _, _, X₁, X₂, _, _, _ => by
    simp [tapeObsSum, allTapes, listSumNat]
  | n + 1, F₁, F₂, X₁, X₂, hDisj, h₁, h₂ => by
    have hUnfold : ∀ G : RandomTape (n + 1) → Nat,
        tapeObsSum G = tapeObsSum (fun t => G (consTape false t)) +
                       tapeObsSum (fun t => G (consTape true t)) := by
      intro G
      unfold tapeObsSum
      rw [allTapes, List.map_append, listSumNat_append_local, List.map_map, List.map_map]
      rfl
    let z0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    have hDisjT := tailFootprint_disjoint hDisj
    by_cases hz1 : z0 ∈ F₁
    · have hz2 : z0 ∉ F₂ := hDisj z0 hz1
      have hX2Eq : ∀ t : RandomTape n, X₂ (consTape true t) = X₂ (consTape false t) :=
        consTape_indep_of_zero_not_mem h₂ hz2
      have hIHF := bunched_indep_expectation_mul (tailFootprint F₁) (tailFootprint F₂)
        (fun t => X₁ (consTape false t)) (fun t => X₂ (consTape false t))
        hDisjT (consTape_depends_tail h₁ false) (consTape_depends_tail h₂ false)
      have hIHT := bunched_indep_expectation_mul (tailFootprint F₁) (tailFootprint F₂)
        (fun t => X₁ (consTape true t)) (fun t => X₂ (consTape false t))
        hDisjT (consTape_depends_tail h₁ true) (consTape_depends_tail h₂ false)
      rw [hUnfold (fun t => X₁ t * X₂ t), hUnfold X₁, hUnfold X₂]
      have hT1 : (fun t => X₁ (consTape true t) * X₂ (consTape true t)) =
          (fun t => X₁ (consTape true t) * X₂ (consTape false t)) := by
        funext t; rw [hX2Eq t]
      have hT2 : (fun t => X₂ (consTape true t)) = (fun t => X₂ (consTape false t)) := by
        funext t; exact hX2Eq t
      rw [hT1, hT2, Nat.pow_succ]
      have hLHS :
          (tapeObsSum (fun t => X₁ (consTape false t) * X₂ (consTape false t)) +
           tapeObsSum (fun t => X₁ (consTape true t) * X₂ (consTape false t))) * (2 ^ n * 2) =
          (tapeObsSum (fun t => X₁ (consTape false t) * X₂ (consTape false t)) * 2 ^ n +
           tapeObsSum (fun t => X₁ (consTape true t) * X₂ (consTape false t)) * 2 ^ n) * 2 := by
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
      rw [hLHS, hIHF, hIHT]
      -- `(a * c + b * c) * 2 = (a + b) * (c + c)`
      rw [← Nat.add_mul, Nat.mul_assoc, Nat.mul_two]
    · have hX1Eq : ∀ t : RandomTape n, X₁ (consTape true t) = X₁ (consTape false t) :=
        consTape_indep_of_zero_not_mem h₁ hz1
      have hIHF := bunched_indep_expectation_mul (tailFootprint F₁) (tailFootprint F₂)
        (fun t => X₁ (consTape false t)) (fun t => X₂ (consTape false t))
        hDisjT (consTape_depends_tail h₁ false) (consTape_depends_tail h₂ false)
      have hIHT := bunched_indep_expectation_mul (tailFootprint F₁) (tailFootprint F₂)
        (fun t => X₁ (consTape false t)) (fun t => X₂ (consTape true t))
        hDisjT (consTape_depends_tail h₁ false) (consTape_depends_tail h₂ true)
      rw [hUnfold (fun t => X₁ t * X₂ t), hUnfold X₁, hUnfold X₂]
      have hT1 : (fun t => X₁ (consTape true t) * X₂ (consTape true t)) =
          (fun t => X₁ (consTape false t) * X₂ (consTape true t)) := by
        funext t; rw [hX1Eq t]
      have hT2 : (fun t => X₁ (consTape true t)) = (fun t => X₁ (consTape false t)) := by
        funext t; exact hX1Eq t
      rw [hT1, hT2, Nat.pow_succ]
      have hLHS :
          (tapeObsSum (fun t => X₁ (consTape false t) * X₂ (consTape false t)) +
           tapeObsSum (fun t => X₁ (consTape false t) * X₂ (consTape true t))) * (2 ^ n * 2) =
          (tapeObsSum (fun t => X₁ (consTape false t) * X₂ (consTape false t)) * 2 ^ n +
           tapeObsSum (fun t => X₁ (consTape false t) * X₂ (consTape true t)) * 2 ^ n) * 2 := by
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
      rw [hLHS, hIHF, hIHT]
      -- `(c * a + c * b) * 2 = (c + c) * (a + b)`
      rw [← Nat.mul_add, Nat.mul_comm _ 2, ← Nat.mul_assoc, Nat.two_mul]

/-- **Separating Conjunction `*` = Probabilistic Independence (`disjoint_footprints_event_independent`):**
Any two Boolean events `E₁, E₂` on `RandomTape n` depending on disjoint bit footprints `F₁ ⊥ F₂`
satisfy exact factorization `tapeSatCount (E₁ && E₂) * 2^n = tapeSatCount E₁ * tapeSatCount E₂`. -/
theorem disjoint_footprints_event_independent {n : Nat}
    (F₁ F₂ : TapeFootprint n) (E₁ E₂ : RandomTape n → Bool)
    (hDisj : FootprintsDisjoint F₁ F₂)
    (h₁ : TapeDependsOnlyOn F₁ E₁)
    (h₂ : TapeDependsOnlyOn F₂ E₂) :
    tapeSatCount (fun t => E₁ t && E₂ t) * (2 ^ n) = tapeSatCount E₁ * tapeSatCount E₂ := by
  have hCountEq : ∀ E : RandomTape n → Bool,
      tapeSatCount E = tapeObsSum (fun t => if E t then 1 else 0) := by
    intro E
    unfold tapeSatCount tapeObsSum
    exact filter_length_eq_sum (allTapes n) E
  rw [hCountEq, hCountEq, hCountEq]
  have hProdInd : (fun t => if (E₁ t && E₂ t) then 1 else 0) =
      (fun t => (if E₁ t then 1 else 0) * (if E₂ t then 1 else 0)) := by
    funext t
    cases E₁ t <;> cases E₂ t <;> rfl
  rw [hProdInd]
  exact bunched_indep_expectation_mul F₁ F₂
    (fun t => if E₁ t then 1 else 0) (fun t => if E₂ t then 1 else 0)
    hDisj
    (fun t₁ t₂ hEq => congrArg (fun b => if b then 1 else 0) (h₁ t₁ t₂ hEq))
    (fun t₁ t₂ hEq => congrArg (fun b => if b then 1 else 0) (h₂ t₁ t₂ hEq))

/-- Exact `QProb` probability of an event `E` on the uniform `n`-bit tape. -/
@[expose] def tapeEventProb {n : Nat} (E : RandomTape n → Bool) : QProb where
  num    := tapeSatCount E
  den    := 2 ^ n
  denPos := Nat.pow_pos (by decide : 0 < 2)

/-- Exact `QProb` independence corollary: `Pr[E₁ ∧ E₂] = Pr[E₁] * Pr[E₂]` under `F₁ ⊥ F₂`. -/
theorem disjoint_footprints_qprob_mul {n : Nat}
    (F₁ F₂ : TapeFootprint n) (E₁ E₂ : RandomTape n → Bool)
    (hDisj : FootprintsDisjoint F₁ F₂)
    (h₁ : TapeDependsOnlyOn F₁ E₁)
    (h₂ : TapeDependsOnlyOn F₂ E₂) :
    QProb.eq (tapeEventProb (fun t => E₁ t && E₂ t))
             (QProb.mul (tapeEventProb E₁) (tapeEventProb E₂)) := by
  unfold QProb.eq QProb.mul Aurora.Proof.Soundcalc.ExactRat.mul tapeEventProb
  dsimp only
  have hInd := disjoint_footprints_event_independent F₁ F₂ E₁ E₂ hDisj h₁ h₂
  rw [← Nat.mul_assoc, hInd]

/-- Closed witness establishing `FootprintsDisjoint` and `TapeDependsOnlyOn` on a 2-bit tape. -/
theorem tape_disjoint_footprints_witness :
    FootprintsDisjoint ([⟨0, by decide⟩] : TapeFootprint 2) ([⟨1, by decide⟩] : TapeFootprint 2) ∧
    TapeDependsOnlyOn ([⟨0, by decide⟩] : TapeFootprint 2) (fun t => t ⟨0, by decide⟩) ∧
    TapeDependsOnlyOn ([⟨1, by decide⟩] : TapeFootprint 2) (fun t => t ⟨1, by decide⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi₁ hi₂
    cases List.mem_cons.mp hi₁ with
    | inl h0 =>
      subst h0
      cases List.mem_cons.mp hi₂ with
      | inl h01 => exact absurd h01 (by decide)
      | inr hNil => cases hNil
    | inr hNil => cases hNil
  · intro t₁ t₂ hEq; exact hEq ⟨0, by decide⟩ (.head _)
  · intro t₁ t₂ hEq; exact hEq ⟨1, by decide⟩ (.head _)

end Aurora.Prob.FinProb

end
