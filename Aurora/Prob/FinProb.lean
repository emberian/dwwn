module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.MBP
public import Aurora.Proof.Soundcalc

/-!
# `Aurora.Prob.FinProb` — Constructive Finite Rational Probability, Bunched `*`-Independence, & Glitch-Extended Hardware Probing

Mechanizes `AuroraProb` with **zero Mathlib**, **zero `ENNReal`**, and **zero `Classical.choice`**
on all computational definitions:

1. **Exact Rational Finite Distributions (`QProb := ExactRat`, `FinDist`, `SampleDist`) & Scaled Total Variation**:
   - `QProb := Aurora.Proof.Soundcalc.ExactRat` (`num : Nat`, `den : Nat`, `denPos : 0 < den`) with
     exact ordering `QProb.le`, equivalence `QProb.eq`, addition, and multiplication (`0` duplicate
     rational twins);
   - `FinDist α` (weighted discrete distribution with `pure`, `map`, `bind`, `probOf`) and
     `SampleDist α` (uniform finite sample space `Fin card → α` with `0 < card`);
   - Exact total-variation distance `sampleDistTv` over common denominator `2 * d₁.card * d₂.card`,
     proving **`sampleDistTv_triangle`**, **`sampleDist_tv_map_le`** (Data-Processing Inequality:
     deterministic post-processing never increases TV distance), **`sampleDist_tv_zero_of_bijection`**
     (bijection invariance of TV), and **`eris_credit_split_sound`** (sequential Eris error-credit
     union bound `ε ≤ ε₁ + ε₂` across adaptive two-step executions).

2. **Bunched `*`-Independence Over Disjoint Tape Footprints (`RandomTape`, `TapeFootprint`)**:
   - Models `RandomTape n := Fin n → Bool` with spatial bit-index footprints `TapeFootprint n`;
   - Proves **`disjoint_footprints_event_independent`**: for any two Boolean events depending on
     disjoint footprints `F₁ ⊥ F₂`, satisfying-assignment counts factor exactly
     (`tapeSatCount (E₁ && E₂) * 2^n = tapeSatCount E₁ * tapeSatCount E₂`), plus
     **`bunched_indep_expectation_mul`** for arbitrary `Nat`-valued observables and `QProb` events.

3. **Order-`d` `DOM` Glitch-Extended Hardware Probing (`DomGlitchWire`, `glitchCone`)**:
   - Models combinational XOR/AND wire cones alongside clocked `@[t, t+1)` register barriers
     (`CompReg`) that terminate glitch propagation;
   - Proves **`dom_latched_and_correct`** and **`dom_latched_cross_domain_glitch_secure`**
     (every internal and output wire of the 2-share latched DOM-indep `AND` gate has exact `0`-TV
     glitch-extended distribution independence from secret `(a, b)`), paired with
     **`unlatched_glitch_xor_leaks_secret`** demonstrating that omitting the register barrier lets
     a single glitch-extended probe recover secret bit `b`.
-/

public section

namespace Aurora.Prob.FinProb

open Aurora.Proof.MBP

/-! ## 1. Exact Constructive Rational Probabilities (`QProb := ExactRat`) -/

/-- Exact non-negative rational number `num / den` with positive denominator, unified directly
with `Aurora.Proof.Soundcalc.ExactRat` (`0` Mathlib, `0` duplicate rational twins). -/
abbrev QProb := Aurora.Proof.Soundcalc.ExactRat

namespace QProb

abbrev zero : QProb := Aurora.Proof.Soundcalc.ExactRat.zero
abbrev one  : QProb := Aurora.Proof.Soundcalc.ExactRat.one

/-- Cross-multiplied exact rational inequality `p ≤ q`. -/
abbrev le (p q : QProb) : Prop :=
  Aurora.Proof.Soundcalc.ExactRat.le p q

/-- Cross-multiplied exact rational equality `p = q`. -/
@[expose] def eq (p q : QProb) : Prop :=
  p.num * q.den = q.num * p.den

/-- Exact rational addition `p + q`. -/
abbrev add (p q : QProb) : QProb :=
  Aurora.Proof.Soundcalc.ExactRat.add p q

/-- Exact rational multiplication `p * q`. -/
abbrev mul (p q : QProb) : QProb :=
  Aurora.Proof.Soundcalc.ExactRat.mul p q

theorem le_refl (p : QProb) : QProb.le p p :=
  Aurora.Proof.Soundcalc.ExactRat.le_refl p

theorem le_trans {p q r : QProb} (hpq : QProb.le p q) (hqr : QProb.le q r) : QProb.le p r :=
  Aurora.Proof.Soundcalc.ExactRat.le_trans hpq hqr

theorem le_of_eq {p q : QProb} (h : QProb.eq p q) : QProb.le p q :=
  Nat.le_of_eq h

theorem add_le_add {p₁ p₂ q₁ q₂ : QProb}
    (hp : QProb.le p₁ p₂) (hq : QProb.le q₁ q₂) :
    QProb.le (QProb.add p₁ q₁) (QProb.add p₂ q₂) := by
  unfold QProb.le Aurora.Proof.Soundcalc.ExactRat.le at hp hq ⊢
  unfold QProb.add Aurora.Proof.Soundcalc.ExactRat.add
  dsimp only
  have h1 : p₁.num * q₁.den * (p₂.den * q₂.den) ≤ p₂.num * q₂.den * (p₁.den * q₁.den) := by
    have hMul := Nat.mul_le_mul_right (q₁.den * q₂.den) hp
    have hL : p₁.num * p₂.den * (q₁.den * q₂.den) = p₁.num * q₁.den * (p₂.den * q₂.den) := by
      simp only [Nat.mul_assoc]
      exact congrArg (p₁.num * ·) (by rw [← Nat.mul_assoc p₂.den q₁.den q₂.den,
        Nat.mul_comm p₂.den q₁.den, Nat.mul_assoc])
    have hR : p₂.num * p₁.den * (q₁.den * q₂.den) = p₂.num * q₂.den * (p₁.den * q₁.den) := by
      simp only [Nat.mul_assoc]
      exact congrArg (p₂.num * ·) (by rw [← Nat.mul_assoc p₁.den q₁.den q₂.den,
        Nat.mul_comm (p₁.den * q₁.den) q₂.den])
    rwa [hL, hR] at hMul
  have h2 : q₁.num * p₁.den * (p₂.den * q₂.den) ≤ q₂.num * p₂.den * (p₁.den * q₁.den) := by
    have hMul := Nat.mul_le_mul_right (p₁.den * p₂.den) hq
    have hL : q₁.num * q₂.den * (p₁.den * p₂.den) = q₁.num * p₁.den * (p₂.den * q₂.den) := by
      simp only [Nat.mul_assoc]
      exact congrArg (q₁.num * ·) (by rw [← Nat.mul_assoc q₂.den p₁.den p₂.den,
        Nat.mul_comm q₂.den p₁.den, Nat.mul_assoc p₁.den q₂.den p₂.den,
        Nat.mul_comm q₂.den p₂.den])
    have hR : q₂.num * q₁.den * (p₁.den * p₂.den) = q₂.num * p₂.den * (p₁.den * q₁.den) := by
      simp only [Nat.mul_assoc]
      exact congrArg (q₂.num * ·) (by rw [← Nat.mul_assoc q₁.den p₁.den p₂.den,
        Nat.mul_comm (q₁.den * p₁.den) p₂.den, Nat.mul_comm q₁.den p₁.den])
    rwa [hL, hR] at hMul
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add h1 h2

/-- Closed concrete witness establishing `QProb.le` and `QProb.eq`. -/
theorem qprob_le_eq_witness : QProb.le QProb.zero QProb.one ∧ QProb.eq QProb.one QProb.one :=
  ⟨Nat.zero_le _, rfl⟩

end QProb

/-! ## 2. Discrete Rational Distributions (`FinDist`, `SampleDist`) & L1/TV Infrastructure -/

/-- Sum of natural numbers in a list. -/
@[expose] def listSumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSumNat xs

/-- Product of natural numbers in a list. -/
@[expose] def listProdNat : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProdNat xs

/-- Symmetric natural-number absolute difference `|a - b|`. -/
@[expose] def absDiff (a b : Nat) : Nat :=
  (a - b) + (b - a)

/-- Multiplicity of `x` in list `xs`. -/
@[expose] def countIn {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => (if y = x then 1 else 0) + countIn x ys

/-- Constructive duplicate elimination preserving support membership. -/
@[expose] def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if memBool x xs then dedupList xs else x :: dedupList xs

/-- Total weight of a weighted discrete distribution list. -/
@[expose] def totalWeight {α : Type} : List (α × Nat) → Nat
  | [] => 0
  | (_, w) :: rest => w + totalWeight rest

/-- Weight assigned to outcomes satisfying Boolean predicate `p`. -/
@[expose] def eventWeight {α : Type} (p : α → Bool) : List (α × Nat) → Nat
  | [] => 0
  | (a, w) :: rest => (if p a then w else 0) + eventWeight p rest

/-- Computable exact finite rational distribution backed by positive-total integer weights. -/
structure FinDist (α : Type) where
  weights        : List (α × Nat)
  totalWeightPos : 0 < totalWeight weights

namespace FinDist

/-- Dirac point-mass distribution on `a`. -/
@[expose] def pure {α : Type} (a : α) : FinDist α where
  weights        := [(a, 1)]
  totalWeightPos := Nat.zero_lt_one

private theorem totalWeight_map_fst {α β : Type} (f : α → β) (ws : List (α × Nat)) :
    totalWeight (ws.map fun p => (f p.1, p.2)) = totalWeight ws := by
  induction ws with
  | nil => rfl
  | cons p rest ih => simp only [List.map_cons, totalWeight, ih]

/-- Deterministic pushforward `f <$> d` of a `FinDist`. -/
@[expose] def map {α β : Type} (f : α → β) (d : FinDist α) : FinDist β where
  weights        := d.weights.map fun p => (f p.1, p.2)
  totalWeightPos := by rw [totalWeight_map_fst]; exact d.totalWeightPos

/-- Exact event probability `Pr_{a ← d}[p a = true]` as a `QProb`. -/
@[expose] def probOf {α : Type} (d : FinDist α) (p : α → Bool) : QProb where
  num    := eventWeight p d.weights
  den    := totalWeight d.weights
  denPos := d.totalWeightPos

private theorem totalWeight_scale {α : Type} (c : Nat) (ws : List (α × Nat)) :
    totalWeight (ws.map fun p => (p.1, c * p.2)) = c * totalWeight ws := by
  induction ws with
  | nil => simp [totalWeight]
  | cons p rest ih =>
    simp only [List.map_cons, totalWeight, ih, Nat.mul_add]

private theorem totalWeight_append {α : Type} (ws₁ ws₂ : List (α × Nat)) :
    totalWeight (ws₁ ++ ws₂) = totalWeight ws₁ + totalWeight ws₂ := by
  induction ws₁ with
  | nil => simp [totalWeight]
  | cons p rest ih => simp only [List.cons_append, totalWeight, ih, Nat.add_assoc]

private theorem listProdNat_pos : (l : List Nat) → (∀ n ∈ l, 0 < n) → 0 < listProdNat l
  | [], _ => Nat.zero_lt_one
  | x :: xs, h =>
    Nat.mul_pos (h x (.head _)) (listProdNat_pos xs (fun y hy => h y (.tail _ hy)))

private theorem dvd_listProdNat : (l : List Nat) → (x : Nat) → x ∈ l → x ∣ listProdNat l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    cases List.mem_cons.mp h with
    | inl hEq =>
      subst hEq
      exact ⟨listProdNat ys, rfl⟩
    | inr hTl =>
      obtain ⟨q, hq⟩ := dvd_listProdNat ys x hTl
      refine ⟨y * q, ?_⟩
      simp only [listProdNat, hq]
      rw [← Nat.mul_assoc, Nat.mul_comm y x, Nat.mul_assoc]

private theorem totalWeight_bindWeights {α β : Type} (k : α → FinDist β) (scaleP : Nat)
    (ws : List (α × Nat))
    (hDvd : ∀ p ∈ ws, totalWeight (k p.1).weights ∣ scaleP) :
    totalWeight (ws.flatMap fun p =>
      let mult := p.2 * (scaleP / totalWeight (k p.1).weights)
      (k p.1).weights.map fun q => (q.1, mult * q.2)) =
      totalWeight ws * scaleP := by
  induction ws with
  | nil => simp [totalWeight]
  | cons p rest ih =>
    simp only [List.flatMap_cons, totalWeight_append, totalWeight_scale, totalWeight]
    have hpDvd : totalWeight (k p.1).weights ∣ scaleP := hDvd p (.head _)
    have hCancel : scaleP / totalWeight (k p.1).weights * totalWeight (k p.1).weights = scaleP :=
      Nat.div_mul_cancel hpDvd
    have hHead : p.2 * (scaleP / totalWeight (k p.1).weights) * totalWeight (k p.1).weights =
        p.2 * scaleP := by
      rw [Nat.mul_assoc, hCancel]
    rw [hHead, ih (fun q hq => hDvd q (.tail _ hq)), Nat.add_mul]

/-- Exact monadic bind `d >>= k` over arbitrary finite rational distributions (`0` Mathlib). -/
@[expose] def bind {α β : Type} (d : FinDist α) (k : α → FinDist β) : FinDist β :=
  let denList := d.weights.map fun p => totalWeight (k p.1).weights
  let scaleP := listProdNat denList
  { weights := d.weights.flatMap fun p =>
      let mult := p.2 * (scaleP / totalWeight (k p.1).weights)
      (k p.1).weights.map fun q => (q.1, mult * q.2)
    totalWeightPos := by
      have hDvd : ∀ p ∈ d.weights, totalWeight (k p.1).weights ∣ scaleP := by
        intro p hp
        exact dvd_listProdNat denList _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      rw [totalWeight_bindWeights k scaleP d.weights hDvd]
      have hPosP : 0 < scaleP := by
        apply listProdNat_pos denList
        intro n hn
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hn
        exact (k p.1).totalWeightPos
      exact Nat.mul_pos d.totalWeightPos hPosP }

/-- Exact pushforward probability law `Pr_{f <$> d}[p] = Pr_d[p ∘ f]`. -/
theorem probOf_map {α β : Type} (f : α → β) (d : FinDist α) (p : β → Bool) :
    (d.map f).probOf p = d.probOf (fun a => p (f a)) := by
  unfold probOf map
  have hEv : ∀ ws : List (α × Nat),
      eventWeight p (ws.map fun q => (f q.1, q.2)) = eventWeight (fun a => p (f a)) ws := by
    intro ws
    induction ws with
    | nil => rfl
    | cons q rest ih => simp only [List.map_cons, eventWeight, ih]
  have hTw := totalWeight_map_fst f d.weights
  cases d with
  | mk ws hPos =>
    dsimp only at hTw ⊢
    congr 1
    exact hEv ws

end FinDist

/-- Uniform finite sample-space distribution `Fin card → α` (`0 < card`, 100% computable). -/
structure SampleDist (α : Type) where
  card    : Nat
  cardPos : 0 < card
  sample  : Fin card → α

namespace SampleDist

/-- Enumerate all `d.card` sample realizations of `d`. -/
@[expose] def vals {α : Type} (d : SampleDist α) : List α :=
  (finRange d.card).map d.sample

/-- Deterministic point-mass `SampleDist`. -/
@[expose] def pure {α : Type} (a : α) : SampleDist α where
  card    := 1
  cardPos := Nat.zero_lt_one
  sample  := fun _ => a

/-- Deterministic pushforward `f <$> d` preserving sample-space cardinality. -/
@[expose] def map {α β : Type} (f : α → β) (d : SampleDist α) : SampleDist β where
  card    := d.card
  cardPos := d.cardPos
  sample  := fun i => f (d.sample i)

/-- Exact event probability `Pr_{i ← Fin d.card}[p (d.sample i)]` as a `QProb`. -/
@[expose] def probOf {α : Type} (d : SampleDist α) (p : α → Bool) : QProb where
  num    := ((finRange d.card).filter fun i => p (d.sample i)).length
  den    := d.card
  denPos := d.cardPos

/-- Embed a uniform `SampleDist` into `FinDist` with unit weights. -/
@[expose] def toFinDist {α : Type} (d : SampleDist α) : FinDist α where
  weights := d.vals.map fun a => (a, 1)
  totalWeightPos := by
    have hTw : ∀ l : List α, totalWeight (l.map fun a => (a, 1)) = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons a rest ih => simp only [List.map_cons, List.length_cons, totalWeight, ih]; omega
    have hLen : (finRange d.card).length = d.card := by
      have aux : ∀ n : Nat, (finRange n).length = n := by
        intro n
        induction n with
        | zero => rfl
        | succ k ih => simp only [finRange, List.length_cons, List.length_map, ih]
      exact aux d.card
    rw [hTw, vals, List.length_map, hLen]
    exact d.cardPos

/-- Exact total-variation distance
$\mathrm{TV}(d_1, d_2) = \frac{1}{2 |d_1| |d_2|} \sum_x \bigl|\mathrm{cnt}_{d_1}(x)|d_2| - \mathrm{cnt}_{d_2}(x)|d_1|\bigr|$
returned as a constructive `QProb`. -/
@[expose] def tv {α : Type} [DecidableEq α] (d₁ d₂ : SampleDist α) : QProb where
  num := listSumNat ((dedupList (d₁.vals ++ d₂.vals)).map fun x =>
    absDiff (countIn x d₁.vals * d₂.card) (countIn x d₂.vals * d₁.card))
  den := 2 * d₁.card * d₂.card
  denPos := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) d₁.cardPos) d₂.cardPos

end SampleDist

/-! ### 2.1 Auxiliary Finite-Sum, Support, & Scaled-L1 Lemmas (`0` Mathlib) -/

private theorem listSumNat_map_add {α : Type} (l : List α) (f g : α → Nat) :
    listSumNat (l.map fun x => f x + g x) = listSumNat (l.map f) + listSumNat (l.map g) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, listSumNat, ih]; omega

private theorem listSumNat_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : listSumNat (l.map f) ≤ listSumNat (l.map g) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    simp only [List.map_cons, listSumNat]
    exact Nat.add_le_add (h a (.head _)) (ih (fun y hy => h y (.tail _ hy)))

private theorem listSumNat_map_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    listSumNat (l.map fun x => f x * c) = listSumNat (l.map f) * c := by
  induction l with
  | nil => simp [listSumNat]
  | cons a as ih => simp only [List.map_cons, listSumNat, ih, Nat.add_mul]

private theorem listSumNat_map_const {α : Type} (l : List α) (c : Nat) :
    listSumNat (l.map fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [listSumNat]
  | cons _ as ih => simp only [List.map_cons, List.length_cons, listSumNat, ih, Nat.succ_mul]; omega

private theorem listSumNat_map_swap {α β : Type} (as : List α) (bs : List β) (f : α → β → Nat) :
    listSumNat (as.map fun a => listSumNat (bs.map fun b => f a b)) =
      listSumNat (bs.map fun b => listSumNat (as.map fun a => f a b)) := by
  induction as with
  | nil =>
    simp only [List.map_nil, listSumNat]
    rw [listSumNat_map_const, Nat.mul_zero]
  | cons a rest ih =>
    simp only [List.map_cons, listSumNat, ih]
    rw [← listSumNat_map_add]

private theorem listSumNat_map_eq_zero {α : Type} (l : List α) (f : α → Nat)
    (h : ∀ x ∈ l, f x = 0) : listSumNat (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, listSumNat, h a (.head _), ih (fun y hy => h y (.tail _ hy))]

private theorem listSumNat_map_single {α : Type} [DecidableEq α] (l : List α)
    (hNodup : VecNodup l) (a : α) (ha : a ∈ l) (c : Nat) :
    listSumNat (l.map fun x => if a = x then c else 0) = c := by
  induction hNodup with
  | nil => cases ha
  | @cons x xs hNot _ ih =>
    simp only [List.map_cons, listSumNat]
    cases List.mem_cons.mp ha with
    | inl hEq =>
      subst hEq
      have hRest : listSumNat (xs.map fun y => if a = y then c else 0) = 0 :=
        listSumNat_map_eq_zero xs _ (fun y hy => by
          have hne : a ≠ y := fun e => hNot (e ▸ hy)
          simp [hne])
      simp [hRest]
    | inr hTl =>
      have hne : a ≠ x := fun e => hNot (e ▸ hTl)
      simp [hne, ih hTl]

private theorem mem_dedupList_iff {α : Type} [DecidableEq α] (y : α) :
    (l : List α) → (y ∈ dedupList l ↔ y ∈ l)
  | [] => Iff.rfl
  | x :: xs => by
    unfold dedupList
    cases hMem : memBool x xs with
    | true =>
      simp only [↓reduceIte, mem_dedupList_iff y xs]
      have hxIn : x ∈ xs := (memBool_eq_true_iff x xs).mp hMem
      constructor
      · intro h; exact .tail _ h
      · intro h
        cases List.mem_cons.mp h with
        | inl heq => subst heq; exact hxIn
        | inr htl => exact htl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_dedupList_iff y xs]

private theorem nodup_dedupList {α : Type} [DecidableEq α] : (l : List α) → VecNodup (dedupList l)
  | [] => .nil
  | x :: xs => by
    unfold dedupList
    cases hMem : memBool x xs with
    | true =>
      simp only [↓reduceIte]
      exact nodup_dedupList xs
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hxNot : x ∉ xs := (memBool_eq_false_iff x xs).mp hMem
      exact .cons (fun hIn => hxNot ((mem_dedupList_iff x xs).mp hIn)) (nodup_dedupList xs)

private theorem eraseOne_nodup_local {α : Type} [DecidableEq α] (a : α) :
    {l : List α} → VecNodup l → VecNodup (eraseOne a l)
  | [], .nil => .nil
  | x :: xs, .cons hNot hTl => by
    unfold eraseOne
    if hxa : x = a then
      simp only [hxa, ↓reduceIte]; exact hTl
    else
      simp only [hxa, ↓reduceIte]
      refine .cons ?_ (eraseOne_nodup_local a hTl)
      intro hIn
      have hSub : ∀ {m : List α} {z : α}, z ∈ eraseOne a m → z ∈ m := by
        intro m
        induction m with
        | nil => intro _ h; cases h
        | cons u us ih =>
          intro z hz
          unfold eraseOne at hz
          if hua : u = a then
            simp only [hua, ↓reduceIte] at hz; exact .tail _ hz
          else
            simp only [hua, ↓reduceIte] at hz
            cases List.mem_cons.mp hz with
            | inl he => subst he; exact .head _
            | inr ht => exact .tail _ (ih ht)
      exact hNot (hSub hIn)

private theorem mem_eraseOne_iff_local {α : Type} [DecidableEq α] {a y : α} :
    {l : List α} → VecNodup l → (y ∈ eraseOne a l ↔ y ∈ l ∧ y ≠ a)
  | [], .nil => ⟨(fun h => by cases h), (fun h => by cases h.1)⟩
  | x :: xs, .cons hNot hTl => by
    unfold eraseOne
    if hxa : x = a then
      subst hxa
      simp only [↓reduceIte]
      constructor
      · intro hy; exact ⟨.tail _ hy, fun hEq => hNot (hEq ▸ hy)⟩
      · rintro ⟨hy, hne⟩
        cases List.mem_cons.mp hy with
        | inl hEq => exact absurd hEq hne
        | inr htl => exact htl
    else
      simp only [hxa, ↓reduceIte, List.mem_cons, mem_eraseOne_iff_local hTl]
      constructor
      · rintro (rfl | ⟨hy, hne⟩)
        · exact ⟨Or.inl rfl, hxa⟩
        · exact ⟨Or.inr hy, hne⟩
      · rintro ⟨rfl | hy, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hy, hne⟩

private theorem listSumNat_map_eraseOne {α : Type} [DecidableEq α] (f : α → Nat) (a : α) :
    {l : List α} → a ∈ l → listSumNat (l.map f) = f a + listSumNat ((eraseOne a l).map f)
  | [], h => by cases h
  | x :: xs, h => by
    unfold eraseOne
    if hxa : x = a then
      subst hxa; simp only [↓reduceIte, List.map_cons, listSumNat]
    else
      simp only [hxa, ↓reduceIte, List.map_cons, listSumNat]
      cases List.mem_cons.mp h with
      | inl hax => exact absurd hax.symm hxa
      | inr htl => rw [listSumNat_map_eraseOne f a htl]; omega

private theorem listSumNat_map_eq_of_support {α : Type} [DecidableEq α] (f : α → Nat) :
    (s₁ s₂ : List α) → VecNodup s₁ → VecNodup s₂ →
    (∀ x, f x ≠ 0 → (x ∈ s₁ ↔ x ∈ s₂)) →
    listSumNat (s₁.map f) = listSumNat (s₂.map f)
  | [], s₂, _, _, hSupp => by
    simp only [List.map_nil, listSumNat]
    symm
    exact listSumNat_map_eq_zero s₂ f (fun x hx => by
      by_cases h0 : f x = 0
      · exact h0
      · exact False.elim (by cases (hSupp x h0).mpr hx))
  | a :: as, s₂, .cons hNotInAs hAsNodup, hS2Nodup, hSupp => by
    simp only [List.map_cons, listSumNat]
    by_cases hfa : f a = 0
    · rw [hfa, Nat.zero_add]
      apply listSumNat_map_eq_of_support f as s₂ hAsNodup hS2Nodup
      intro x hfx
      have hne : x ≠ a := fun hEq => hfx (hEq ▸ hfa)
      constructor
      · intro hx; exact (hSupp x hfx).mp (.tail _ hx)
      · intro hx
        cases List.mem_cons.mp ((hSupp x hfx).mpr hx) with
        | inl hEq => exact absurd hEq hne
        | inr htl => exact htl
    · have haIn2 : a ∈ s₂ := (hSupp a hfa).mp (.head _)
      rw [listSumNat_map_eraseOne f a haIn2]
      refine congrArg (f a + ·) ?_
      apply listSumNat_map_eq_of_support f as (eraseOne a s₂) hAsNodup (eraseOne_nodup_local a hS2Nodup)
      intro x hfx
      rw [mem_eraseOne_iff_local hS2Nodup]
      constructor
      · intro hx
        have hne : x ≠ a := fun e => hNotInAs (e ▸ hx)
        exact ⟨(hSupp x hfx).mp (.tail _ hx), hne⟩
      · rintro ⟨hx2, hne⟩
        cases List.mem_cons.mp ((hSupp x hfx).mpr hx2) with
        | inl hEq => exact absurd hEq hne
        | inr htl => exact htl

private theorem countIn_eq_zero_of_not_mem {α : Type} [DecidableEq α] (x : α) :
    {xs : List α} → x ∉ xs → countIn x xs = 0
  | [], _ => rfl
  | a :: as, hNot => by
    have hne : a ≠ x := fun e => hNot (e ▸ .head _)
    have hTl : x ∉ as := fun h => hNot (.tail _ h)
    simp [countIn, hne, countIn_eq_zero_of_not_mem x hTl]

private theorem countIn_map_eq_sum {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (y : β) (supp : List α) (hNodup : VecNodup supp) (xs : List α)
    (hCover : ∀ x ∈ xs, x ∈ supp) :
    countIn y (xs.map f) = listSumNat (supp.map fun x => if f x = y then countIn x xs else 0) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, countIn]
    symm
    exact listSumNat_map_eq_zero supp _ (fun x _ => by split <;> rfl)
  | cons a as ih =>
    have ha : a ∈ supp := hCover a (.head _)
    have hAs : ∀ x ∈ as, x ∈ supp := fun x hx => hCover x (.tail _ hx)
    simp only [List.map_cons, countIn, ih hAs]
    have hSplit :
        (fun x => if f x = y then (if a = x then 1 else 0) + countIn x as else 0) =
        (fun x => (if a = x then (if f a = y then 1 else 0) else 0) +
                  (if f x = y then countIn x as else 0)) := by
      funext x
      by_cases hax : a = x
      · subst hax; by_cases hfy : f a = y <;> simp [hfy]
      · by_cases hfy : f x = y <;> simp [hax, hfy]
    rw [hSplit, listSumNat_map_add, listSumNat_map_single supp hNodup a ha]

private theorem absDiff_triangle (a b c : Nat) :
    absDiff a c ≤ absDiff a b + absDiff b c := by
  unfold absDiff; omega

private theorem absDiff_add_le (a₁ a₂ b₁ b₂ : Nat) :
    absDiff (a₁ + a₂) (b₁ + b₂) ≤ absDiff a₁ b₁ + absDiff a₂ b₂ := by
  unfold absDiff; omega

private theorem absDiff_mul_right (a b c : Nat) :
    absDiff (a * c) (b * c) = absDiff a b * c := by
  unfold absDiff
  rw [← Nat.sub_mul, ← Nat.sub_mul, ← Nat.add_mul]

private theorem absDiff_sum_le {α : Type} (l : List α) (f g : α → Nat) :
    absDiff (listSumNat (l.map f)) (listSumNat (l.map g)) ≤
      listSumNat (l.map fun x => absDiff (f x) (g x)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    simp only [List.map_cons, listSumNat]
    exact Nat.le_trans (absDiff_add_le _ _ _ _) (Nat.add_le_add_left ih _)

private theorem tvNum_over_supp {α : Type} [DecidableEq α] (d₁ d₂ : SampleDist α)
    (supp : List α) (hNodup : VecNodup supp)
    (h1 : ∀ x ∈ d₁.vals, x ∈ supp) (h2 : ∀ x ∈ d₂.vals, x ∈ supp) :
    listSumNat (supp.map fun x =>
      absDiff (countIn x d₁.vals * d₂.card) (countIn x d₂.vals * d₁.card)) =
      (SampleDist.tv d₁ d₂).num := by
  unfold SampleDist.tv
  dsimp only
  apply listSumNat_map_eq_of_support _ supp (dedupList (d₁.vals ++ d₂.vals)) hNodup (nodup_dedupList _)
  intro x hne
  have hIn : x ∈ d₁.vals ∨ x ∈ d₂.vals := by
    by_cases ha : x ∈ d₁.vals
    · exact Or.inl ha
    · by_cases hb : x ∈ d₂.vals
      · exact Or.inr hb
      · exfalso
        rw [countIn_eq_zero_of_not_mem x ha, countIn_eq_zero_of_not_mem x hb] at hne
        simp [absDiff] at hne
  rcases hIn with hx | hy
  · exact ⟨fun _ => (mem_dedupList_iff x _).mpr (List.mem_append_left _ hx), fun _ => h1 x hx⟩
  · exact ⟨fun _ => (mem_dedupList_iff x _).mpr (List.mem_append_right _ hy), fun _ => h2 x hy⟩

/-- **Data-Processing Inequality (`sampleDist_tv_map_le`):**
Applying any deterministic post-processing `f : α → β` never increases total-variation distance. -/
theorem sampleDist_tv_map_le {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (d₁ d₂ : SampleDist α) :
    QProb.le (SampleDist.tv (d₁.map f) (d₂.map f)) (SampleDist.tv d₁ d₂) := by
  unfold QProb.le Aurora.Proof.Soundcalc.ExactRat.le
  have hDenEq : (SampleDist.tv (d₁.map f) (d₂.map f)).den = (SampleDist.tv d₁ d₂).den := rfl
  rw [hDenEq]
  apply Nat.mul_le_mul_right
  let suppA := dedupList (d₁.vals ++ d₂.vals)
  have hNodupA : VecNodup suppA := nodup_dedupList _
  have hCov1 : ∀ x ∈ d₁.vals, x ∈ suppA := fun x hx =>
    (mem_dedupList_iff x _).mpr (List.mem_append_left _ hx)
  have hCov2 : ∀ x ∈ d₂.vals, x ∈ suppA := fun x hx =>
    (mem_dedupList_iff x _).mpr (List.mem_append_right _ hx)
  let suppB := dedupList (suppA.map f)
  have hNodupB : VecNodup suppB := nodup_dedupList _
  have hMapVals1 : (d₁.map f).vals = d₁.vals.map f := by
    unfold SampleDist.vals SampleDist.map
    rw [List.map_map]; rfl
  have hMapVals2 : (d₂.map f).vals = d₂.vals.map f := by
    unfold SampleDist.vals SampleDist.map
    rw [List.map_map]; rfl
  have hCovB1 : ∀ y ∈ (d₁.map f).vals, y ∈ suppB := by
    intro y hy
    rw [hMapVals1] at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (mem_dedupList_iff (f x) _).mpr (List.mem_map.mpr ⟨x, hCov1 x hx, rfl⟩)
  have hCovB2 : ∀ y ∈ (d₂.map f).vals, y ∈ suppB := by
    intro y hy
    rw [hMapVals2] at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (mem_dedupList_iff (f x) _).mpr (List.mem_map.mpr ⟨x, hCov2 x hx, rfl⟩)
  rw [← tvNum_over_supp (d₁.map f) (d₂.map f) suppB hNodupB hCovB1 hCovB2]
  have hCard1 : (d₁.map f).card = d₁.card := rfl
  have hCard2 : (d₂.map f).card = d₂.card := rfl
  rw [hCard1, hCard2, hMapVals1, hMapVals2]
  have hStep :
      listSumNat (suppB.map fun y =>
        absDiff (countIn y (d₁.vals.map f) * d₂.card) (countIn y (d₂.vals.map f) * d₁.card)) ≤
      listSumNat (suppB.map fun y =>
        listSumNat (suppA.map fun x =>
          if f x = y then absDiff (countIn x d₁.vals * d₂.card) (countIn x d₂.vals * d₁.card) else 0)) := by
    apply listSumNat_map_le
    intro y _
    rw [countIn_map_eq_sum f y suppA hNodupA d₁.vals hCov1,
        countIn_map_eq_sum f y suppA hNodupA d₂.vals hCov2,
        ← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
    refine Nat.le_trans (absDiff_sum_le suppA _ _) (listSumNat_map_le suppA _ _ fun x _ => ?_)
    by_cases hfy : f x = y
    · simp [hfy]
    · simp [hfy, absDiff]
  refine Nat.le_trans hStep ?_
  rw [listSumNat_map_swap]
  have hEq :
      listSumNat (suppA.map fun x =>
        listSumNat (suppB.map fun y =>
          if f x = y then absDiff (countIn x d₁.vals * d₂.card) (countIn x d₂.vals * d₁.card) else 0)) =
      (SampleDist.tv d₁ d₂).num := by
    unfold SampleDist.tv
    dsimp only
    refine congrArg listSumNat ?_
    have hMap : ∀ l : List α, (∀ x ∈ l, x ∈ suppA) →
        l.map (fun x => listSumNat (suppB.map fun y =>
          if f x = y then absDiff (countIn x d₁.vals * d₂.card) (countIn x d₂.vals * d₁.card) else 0)) =
        l.map (fun x => absDiff (countIn x d₁.vals * d₂.card) (countIn x d₂.vals * d₁.card)) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a as ih =>
        simp only [List.map_cons]
        have haInB : f a ∈ suppB :=
          (mem_dedupList_iff (f a) _).mpr (List.mem_map.mpr ⟨a, hl a (.head _), rfl⟩)
        rw [listSumNat_map_single suppB hNodupB (f a) haInB, ih (fun z hz => hl z (.tail _ hz))]
    exact hMap suppA (fun _ hx => hx)
  exact Nat.le_of_eq hEq

/-- **Total-Variation Triangle Inequality (`sampleDistTv_triangle`):**
For any three finite sample distributions `d₁, d₂, d₃`, `TV(d₁, d₃) ≤ TV(d₁, d₂) + TV(d₂, d₃)`. -/
theorem sampleDistTv_triangle {α : Type} [DecidableEq α]
    (d₁ d₂ d₃ : SampleDist α) :
    QProb.le (SampleDist.tv d₁ d₃) (QProb.add (SampleDist.tv d₁ d₂) (SampleDist.tv d₂ d₃)) := by
  let supp := dedupList ((d₁.vals ++ d₂.vals) ++ d₃.vals)
  have hNodup : VecNodup supp := nodup_dedupList _
  have h1 : ∀ x ∈ d₁.vals, x ∈ supp := fun x hx =>
    (mem_dedupList_iff x _).mpr (List.mem_append_left _ (List.mem_append_left _ hx))
  have h2 : ∀ x ∈ d₂.vals, x ∈ supp := fun x hx =>
    (mem_dedupList_iff x _).mpr (List.mem_append_left _ (List.mem_append_right _ hx))
  have h3 : ∀ x ∈ d₃.vals, x ∈ supp := fun x hx =>
    (mem_dedupList_iff x _).mpr (List.mem_append_right _ hx)
  have hNum13 := tvNum_over_supp d₁ d₃ supp hNodup h1 h3
  have hNum12 := tvNum_over_supp d₁ d₂ supp hNodup h1 h2
  have hNum23 := tvNum_over_supp d₂ d₃ supp hNodup h2 h3
  -- Prove scaled numerator inequality: `tv(1,3).num * d₂.card ≤ tv(1,2).num * d₃.card + tv(2,3).num * d₁.card`.
  have hCore :
      (SampleDist.tv d₁ d₃).num * d₂.card ≤
        (SampleDist.tv d₁ d₂).num * d₃.card + (SampleDist.tv d₂ d₃).num * d₁.card := by
    rw [← hNum13, ← hNum12, ← hNum23,
        ← listSumNat_map_mul_right, ← listSumNat_map_mul_right, ← listSumNat_map_mul_right,
        ← listSumNat_map_add]
    apply listSumNat_map_le
    intro x _
    rw [← absDiff_mul_right, ← absDiff_mul_right, ← absDiff_mul_right]
    have hA : countIn x d₁.vals * d₃.card * d₂.card = countIn x d₁.vals * d₂.card * d₃.card := by
      rw [Nat.mul_assoc, Nat.mul_comm d₃.card d₂.card, ← Nat.mul_assoc]
    have hB : countIn x d₂.vals * d₁.card * d₃.card = countIn x d₂.vals * d₃.card * d₁.card := by
      rw [Nat.mul_assoc, Nat.mul_comm d₁.card d₃.card, ← Nat.mul_assoc]
    have hC : countIn x d₃.vals * d₁.card * d₂.card = countIn x d₃.vals * d₂.card * d₁.card := by
      rw [Nat.mul_assoc, Nat.mul_comm d₁.card d₂.card, ← Nat.mul_assoc]
    rw [hA, hC]
    exact hB ▸ absDiff_triangle
      (countIn x d₁.vals * d₂.card * d₃.card)
      (countIn x d₂.vals * d₁.card * d₃.card)
      (countIn x d₃.vals * d₂.card * d₁.card)
  -- Scale `hCore` by `4 * d₁.card * d₂.card * d₃.card` to match `QProb.le`.
  unfold QProb.le QProb.add Aurora.Proof.Soundcalc.ExactRat.le Aurora.Proof.Soundcalc.ExactRat.add
  dsimp only
  have hDen12 : (SampleDist.tv d₁ d₂).den = 2 * d₁.card * d₂.card := rfl
  have hDen23 : (SampleDist.tv d₂ d₃).den = 2 * d₂.card * d₃.card := rfl
  have hDen13 : (SampleDist.tv d₁ d₃).den = 2 * d₁.card * d₃.card := rfl
  rw [hDen12, hDen23, hDen13]
  have hScaled := Nat.mul_le_mul_right (4 * d₁.card * d₂.card * d₃.card) hCore
  have hL :
      (SampleDist.tv d₁ d₃).num * (2 * d₁.card * d₂.card * (2 * d₂.card * d₃.card)) =
      (SampleDist.tv d₁ d₃).num * d₂.card * (4 * d₁.card * d₂.card * d₃.card) := by
    have h4 : 2 * d₁.card * d₂.card * (2 * d₂.card * d₃.card) =
        d₂.card * (4 * d₁.card * d₂.card * d₃.card) := by
      simp only [Nat.mul_assoc]
      have : 2 * (d₁.card * (d₂.card * (2 * (d₂.card * d₃.card)))) =
          d₂.card * (4 * (d₁.card * (d₂.card * d₃.card))) := by
        -- Pure commutative-associative rearrangement
        have h22 : (2 : Nat) * 2 = 4 := rfl
        calc 2 * (d₁.card * (d₂.card * (2 * (d₂.card * d₃.card))))
            = 2 * (d₁.card * (2 * (d₂.card * (d₂.card * d₃.card)))) := by
                rw [← Nat.mul_assoc d₂.card 2, Nat.mul_comm d₂.card 2, Nat.mul_assoc]
          _ = 2 * (2 * (d₁.card * (d₂.card * (d₂.card * d₃.card)))) := by
                rw [← Nat.mul_assoc d₁.card 2, Nat.mul_comm d₁.card 2, Nat.mul_assoc]
          _ = 4 * (d₁.card * (d₂.card * (d₂.card * d₃.card))) := by
                rw [← Nat.mul_assoc, h22]
          _ = 4 * (d₂.card * (d₁.card * (d₂.card * d₃.card))) := by
                rw [← Nat.mul_assoc d₁.card d₂.card, Nat.mul_comm d₁.card d₂.card, Nat.mul_assoc]
          _ = d₂.card * (4 * (d₁.card * (d₂.card * d₃.card))) := by
                rw [← Nat.mul_assoc 4 d₂.card, Nat.mul_comm 4 d₂.card, Nat.mul_assoc]
      exact this
    rw [h4, ← Nat.mul_assoc]
  have hR :
      ((SampleDist.tv d₁ d₂).num * (2 * d₂.card * d₃.card) +
       (SampleDist.tv d₂ d₃).num * (2 * d₁.card * d₂.card)) * (2 * d₁.card * d₃.card) =
      ((SampleDist.tv d₁ d₂).num * d₃.card + (SampleDist.tv d₂ d₃).num * d₁.card) *
        (4 * d₁.card * d₂.card * d₃.card) := by
    rw [Nat.add_mul, Nat.add_mul]
    congr 1
    · have h1 : (2 * d₂.card * d₃.card) * (2 * d₁.card * d₃.card) =
          d₃.card * (4 * d₁.card * d₂.card * d₃.card) := by
        simp only [Nat.mul_assoc]
        have h22 : (2 : Nat) * 2 = 4 := rfl
        calc 2 * (d₂.card * (d₃.card * (2 * (d₁.card * d₃.card))))
            = 2 * (d₂.card * (2 * (d₃.card * (d₁.card * d₃.card)))) := by
                rw [← Nat.mul_assoc d₃.card 2, Nat.mul_comm d₃.card 2, Nat.mul_assoc]
          _ = 2 * (2 * (d₂.card * (d₃.card * (d₁.card * d₃.card)))) := by
                rw [← Nat.mul_assoc d₂.card 2, Nat.mul_comm d₂.card 2, Nat.mul_assoc]
          _ = 4 * (d₂.card * (d₃.card * (d₁.card * d₃.card))) := by
                rw [← Nat.mul_assoc, h22]
          _ = 4 * (d₃.card * (d₂.card * (d₁.card * d₃.card))) := by
                rw [← Nat.mul_assoc d₂.card d₃.card, Nat.mul_comm d₂.card d₃.card, Nat.mul_assoc]
          _ = d₃.card * (4 * (d₂.card * (d₁.card * d₃.card))) := by
                rw [← Nat.mul_assoc 4 d₃.card, Nat.mul_comm 4 d₃.card, Nat.mul_assoc]
          _ = d₃.card * (4 * (d₁.card * (d₂.card * d₃.card))) := by
                rw [← Nat.mul_assoc d₂.card d₁.card, Nat.mul_comm d₂.card d₁.card, Nat.mul_assoc]
      rw [Nat.mul_assoc, h1, ← Nat.mul_assoc]
    · have h2 : (2 * d₁.card * d₂.card) * (2 * d₁.card * d₃.card) =
          d₁.card * (4 * d₁.card * d₂.card * d₃.card) := by
        simp only [Nat.mul_assoc]
        have h22 : (2 : Nat) * 2 = 4 := rfl
        calc 2 * (d₁.card * (d₂.card * (2 * (d₁.card * d₃.card))))
            = 2 * (d₁.card * (2 * (d₂.card * (d₁.card * d₃.card)))) := by
                rw [← Nat.mul_assoc d₂.card 2, Nat.mul_comm d₂.card 2, Nat.mul_assoc]
          _ = 2 * (2 * (d₁.card * (d₂.card * (d₁.card * d₃.card)))) := by
                rw [← Nat.mul_assoc d₁.card 2, Nat.mul_comm d₁.card 2, Nat.mul_assoc]
          _ = 4 * (d₁.card * (d₂.card * (d₁.card * d₃.card))) := by
                rw [← Nat.mul_assoc, h22]
          _ = d₁.card * (4 * (d₂.card * (d₁.card * d₃.card))) := by
                rw [← Nat.mul_assoc 4 d₁.card, Nat.mul_comm 4 d₁.card, Nat.mul_assoc]
          _ = d₁.card * (4 * (d₁.card * (d₂.card * d₃.card))) := by
                rw [← Nat.mul_assoc d₂.card d₁.card, Nat.mul_comm d₂.card d₁.card, Nat.mul_assoc]
      rw [Nat.mul_assoc, h2, ← Nat.mul_assoc]
  rw [hL, hR]
  exact hScaled

private theorem countIn_map_eq_listSumNat {α β : Type} [DecidableEq α]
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
    let i : Fin d₁.card := ⟨idx.val / n₂, Nat.div_lt_of_lt_mul (Nat.mul_comm d₁.card n₂ ▸ idx.isLt)⟩
    let j : Fin n₂ := ⟨idx.val % n₂, Nat.mod_lt idx.val hn₂⟩
    (d₁.sample i, k (d₁.sample i) j)

private theorem length_finRange_eq : (n : Nat) → (finRange n).length = n
  | 0 => rfl
  | n + 1 => by simp only [finRange, List.length_cons, List.length_map, length_finRange_eq n]

private theorem filter_length_eq_sum {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = listSumNat (l.map fun x => if p x then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter, List.map_cons, listSumNat]
    cases p a <;> simp [ih, Nat.add_comm]

private theorem finRange_prod_sum (n₁ n₂ : Nat) (hn₂ : 0 < n₂)
    (f : Fin n₁ → Fin n₂ → Nat) :
    listSumNat ((finRange (n₁ * n₂)).map fun idx =>
      f ⟨idx.val / n₂, Nat.div_lt_of_lt_mul (Nat.mul_comm n₁ n₂ ▸ idx.isLt)⟩
        ⟨idx.val % n₂, Nat.mod_lt idx.val hn₂⟩) =
    listSumNat ((finRange n₁).map fun i => listSumNat ((finRange n₂).map fun j => f i j)) := by
  let pairOf : Fin (n₁ * n₂) → Fin n₁ × Fin n₂ := fun idx =>
    (⟨idx.val / n₂, Nat.div_lt_of_lt_mul (Nat.mul_comm n₁ n₂ ▸ idx.isLt)⟩,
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
      omega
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
    simp only [allTapes, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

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

/-! ## 4. Order-`d` `DOM` Glitch-Extended Hardware Probing (`DomGlitchWire`, `CompReg`) -/

/-- Masked hardware circuit wire with combinational XOR/AND gates and clocked `@[t, t+1)`
register barriers (`compReg`) that halt combinational glitch propagation (de-twinned from
`Aurora.Hardware.TimelineSilicon.MaskedWire`). -/
inductive DomGlitchWire (Inp : Type) where
  | input   (x : Inp)
  | const   (b : Bool)
  | xorG    (l r : DomGlitchWire Inp)
  | andG    (l r : DomGlitchWire Inp)
  | compReg (w : DomGlitchWire Inp)
  deriving DecidableEq, Repr

/-- Steady-state Boolean wire evaluation (`compReg` delays by 1 cycle, preserving Boolean value). -/
@[expose] def evalWire {Inp : Type} (env : Inp → Bool) : DomGlitchWire Inp → Bool
  | .input x   => env x
  | .const b   => b
  | .xorG l r  => xor (evalWire env l) (evalWire env r)
  | .andG l r  => evalWire env l && evalWire env r
  | .compReg w => evalWire env w

/-- **Glitch-extended probe cone (`RegCone`):**
A glitch-extended probe on a combinational gate observes the union of its combinational fan-in
cones up to the nearest clocked `compReg` barrier; at `compReg w`, glitch propagation stops and
only the stable latched register value `[evalWire env w]` is observed. -/
@[expose] def glitchCone {Inp : Type} (env : Inp → Bool) : DomGlitchWire Inp → List Bool
  | .input x   => [env x]
  | .const b   => [b]
  | .xorG l r  => glitchCone env l ++ glitchCone env r
  | .andG l r  => glitchCone env l ++ glitchCone env r
  | .compReg w => [evalWire env w]

/-- Input wires of a 2-share Boolean DOM-indep `AND` gate (`a = a₀ ⊕ a₁`, `b = b₀ ⊕ b₁`, fresh mask `r`). -/
inductive DomInp where
  | a0
  | a1
  | b0
  | b1
  | r
  deriving DecidableEq, Repr

/-- Concrete 2-share masking environment for secret `(a, b)` under 3 uniform mask bits `(ma, mb, r)`. -/
@[expose] def domEnv (a b ma mb r : Bool) : DomInp → Bool
  | .a0 => ma
  | .a1 => xor a ma
  | .b0 => mb
  | .b1 => xor b mb
  | .r  => r

/-- Latched 2-share DOM-indep `AND` gate: cross-domain terms `a₀b₁` and `a₁b₀` are refreshed by
fresh mask `r` behind clocked `@[t, t+1)` `compReg` register barriers. -/
@[expose] def domReg00 : DomGlitchWire DomInp := .compReg (.andG (.input .a0) (.input .b0))
@[expose] def domReg01 : DomGlitchWire DomInp := .compReg (.xorG (.andG (.input .a0) (.input .b1)) (.input .r))
@[expose] def domReg10 : DomGlitchWire DomInp := .compReg (.xorG (.andG (.input .a1) (.input .b0)) (.input .r))
@[expose] def domReg11 : DomGlitchWire DomInp := .compReg (.andG (.input .a1) (.input .b1))

@[expose] def domLatchedOut0 : DomGlitchWire DomInp := .xorG domReg00 domReg01
@[expose] def domLatchedOut1 : DomGlitchWire DomInp := .xorG domReg10 domReg11

/-- Unlatched 2-share `AND` output share 0 (omitting the `compReg` barrier between `a₀b₀` and `a₀b₁ ⊕ r`). -/
@[expose] def domUnlatchedOut0 : DomGlitchWire DomInp :=
  .xorG (.andG (.input .a0) (.input .b0)) (.xorG (.andG (.input .a0) (.input .b1)) (.input .r))

/-- **Functional Correctness of Latched 2-Share DOM `AND` (`dom_latched_and_correct`):**
Recombining the two output shares recovers `a && b` for every secret `(a, b)` and every mask triple. -/
theorem dom_latched_and_correct (a b ma mb r : Bool) :
    xor (evalWire (domEnv a b ma mb r) domLatchedOut0)
        (evalWire (domEnv a b ma mb r) domLatchedOut1) = (a && b) := by
  cases a <;> cases b <;> cases ma <;> cases mb <;> cases r <;> rfl

/-- Uniform distribution over all `8` mask triples `(ma, mb, r) ∈ Bool³` observing `glitchCone` at wire `w`. -/
@[expose] def domGlitchDist (w : DomGlitchWire DomInp) (a b : Bool) : SampleDist (List Bool) where
  card    := 8
  cardPos := by decide
  sample  := fun idx =>
    let ma := idx.val % 2 == 1
    let mb := (idx.val / 2) % 2 == 1
    let r  := (idx.val / 4) % 2 == 1
    glitchCone (domEnv a b ma mb r) w

/-- **1-Probe Glitch-Extended Security Predicate (`GlitchProbeIndependent`):**
The full glitch-extended wire-cone distribution has **exact `0` total-variation distance** across
all pairs of secret inputs `(a₁, b₁)` and `(a₂, b₂)`. -/
@[expose] def GlitchProbeIndependent (w : DomGlitchWire DomInp) : Prop :=
  ∀ (a₁ b₁ a₂ b₂ : Bool), (SampleDist.tv (domGlitchDist w a₁ b₁) (domGlitchDist w a₂ b₂)).num = 0

/-- **Latched DOM Cross-Domain Glitch Security (`dom_latched_cross_domain_glitch_secure`):**
Every latched register (`domReg00`, `domReg01`, `domReg10`, `domReg11`), pre-register refreshed
cross-domain wire, and output share (`domLatchedOut0`, `domLatchedOut1`) of the 2-share DOM-indep
`AND` gate has **exact `0`-TV glitch-extended probe independence** from secret `(a, b)`. -/
theorem dom_latched_cross_domain_glitch_secure :
    GlitchProbeIndependent domReg00 ∧
    GlitchProbeIndependent domReg01 ∧
    GlitchProbeIndependent domReg10 ∧
    GlitchProbeIndependent domReg11 ∧
    GlitchProbeIndependent (.xorG (.andG (.input .a0) (.input .b1)) (.input .r)) ∧
    GlitchProbeIndependent (.xorG (.andG (.input .a1) (.input .b0)) (.input .r)) ∧
    GlitchProbeIndependent domLatchedOut0 ∧
    GlitchProbeIndependent domLatchedOut1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro a₁ b₁ a₂ b₂; cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> decide)

/-- **Unlatched Glitch Leakage (`unlatched_glitch_xor_leaks_secret`):**
Omitting the clocked register barrier lets a single glitch-extended probe on `domUnlatchedOut0`
simultaneously witness `a₀ && b₀` and `a₀ && b₁` (whose XOR equals `a₀ && b`, directly revealing
secret `b` whenever `a₀ = true`) and yields strictly positive TV distinguishing advantage
(`¬ GlitchProbeIndependent domUnlatchedOut0`). -/
theorem unlatched_glitch_xor_leaks_secret :
    (∀ a b ma mb : Bool,
      xor (domEnv a b ma mb false .a0 && domEnv a b ma mb false .b0)
          (domEnv a b ma mb false .a0 && domEnv a b ma mb false .b1) =
        (domEnv a b ma mb false .a0 && b)) ∧
    (0 < (SampleDist.tv (domGlitchDist domUnlatchedOut0 false false)
                        (domGlitchDist domUnlatchedOut0 false true)).num) ∧
    ¬ GlitchProbeIndependent domUnlatchedOut0 := by
  refine ⟨?_, by decide, ?_⟩
  · intro a b ma mb
    cases a <;> cases b <;> cases ma <;> cases mb <;> rfl
  · intro hInd
    have h0 := hInd false false false true
    have hPos : 0 < (SampleDist.tv (domGlitchDist domUnlatchedOut0 false false)
                                   (domGlitchDist domUnlatchedOut0 false true)).num := by decide
    rw [h0] at hPos
    exact Nat.lt_irrefl 0 hPos

/-! ## Couplings of finite samplers

All equalities of probabilities are cross-multiplied. A coupling may use a different
number of coins from either marginal. -/

@[expose] def ApproxCoupling {α β : Type} [DecidableEq α] [DecidableEq β]
    (d : SampleDist α) (e : SampleDist β) (R : α → β → Bool) (ε : QProb) : Prop :=
  ∃ μ : SampleDist (α × β),
    (SampleDist.tv (μ.map Prod.fst) d).num = 0 ∧
    (SampleDist.tv (μ.map Prod.snd) e).num = 0 ∧
    QProb.le (μ.probOf fun p => !(R p.1 p.2)) ε

private theorem tv_zero_counts {α : Type} [DecidableEq α] {d e : SampleDist α}
    (h : (SampleDist.tv d e).num = 0) (x : α) :
    countIn x d.vals * e.card = countIn x e.vals * d.card := by
  have term : ∀ {l : List α} {f : α → Nat}, listSumNat (l.map f) = 0 → x ∈ l → f x = 0 := by
    intro l f
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, listSumNat, List.mem_cons]
      rintro hz (rfl | hm)
      · omega
      · exact ih (by omega) hm
  by_cases hx : x ∈ d.vals ++ e.vals
  · have ht := term (l := dedupList (d.vals ++ e.vals))
      (f := fun y => absDiff (countIn y d.vals * e.card) (countIn y e.vals * d.card))
      h ((mem_dedupList_iff _ _).mpr hx)
    unfold absDiff at ht
    omega
  · rw [countIn_eq_zero_of_not_mem x (fun hm => hx (List.mem_append_left _ hm)),
        countIn_eq_zero_of_not_mem x (fun hm => hx (List.mem_append_right _ hm)),
        Nat.zero_mul, Nat.zero_mul]

private theorem counts_tv_zero {α : Type} [DecidableEq α] {d e : SampleDist α}
    (h : ∀ x, countIn x d.vals * e.card = countIn x e.vals * d.card) :
    (SampleDist.tv d e).num = 0 := by
  unfold SampleDist.tv
  dsimp only
  apply listSumNat_map_eq_zero
  intro x _
  rw [h, absDiff, Nat.sub_self]

theorem sampleDist_tv_zero_symm {α : Type} [DecidableEq α] {d e : SampleDist α}
    (h : (SampleDist.tv d e).num = 0) : (SampleDist.tv e d).num = 0 :=
  counts_tv_zero fun x => (tv_zero_counts h x).symm

theorem sampleDist_tv_self {α : Type} [DecidableEq α] (d : SampleDist α) :
    (SampleDist.tv d d).num = 0 := counts_tv_zero fun _ => rfl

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

/-- Use a common coin space for a dependent continuation. Multiplicity, including
duplicate outer values, disappears on normalization. -/
@[expose] def SampleDist.period {α β : Type} (d : SampleDist α) (k : α → SampleDist β) : Nat :=
  listProdNat (d.vals.map fun x => (k x).card)

theorem period_pos {α β : Type} (d : SampleDist α) (k : α → SampleDist β) :
    0 < d.period k := by
  apply FinDist.listProdNat_pos
  intro n hn
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hn
  exact (k x).cardPos

private theorem period_dvd {α β : Type} {d : SampleDist α} {k : α → SampleDist β}
    {x : α} (hx : x ∈ d.vals) : (k x).card ∣ d.period k :=
  FinDist.dvd_listProdNat _ _ (List.mem_map.mpr ⟨x, hx, rfl⟩)

@[expose] def SampleDist.draw {α : Type} (d : SampleDist α) (n : Nat) (i : Fin n) : α :=
  d.sample ⟨i.val % d.card, Nat.mod_lt _ d.cardPos⟩

@[expose] def SampleDist.bind {α β : Type} (d : SampleDist α) (k : α → SampleDist β) :
    SampleDist β :=
  (seqStep d (d.period k) (period_pos d k) (fun x => (k x).draw _)).map Prod.snd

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
      calc _ = ((k x).mass f * δ.den) * (P / (k x).card) := by ac_rfl
           _ ≤ (δ.num * (k x).card) * (P / (k x).card) := Nat.mul_le_mul_right _ hi
           _ ≤ _ := by rw [Nat.mul_assoc, he]; omega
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
  calc _ = (d.bind k).mass f * δ.den * ε.den := by unfold f; ac_rfl
       _ ≤ (d.mass b * (P * δ.den) + d.card * (δ.num * P)) * ε.den := Nat.mul_le_mul_right _ total
       _ = d.mass b * ε.den * (P * δ.den) + δ.num * ε.den * (d.card * P) := by
          rw [Nat.add_mul]; ac_rfl
       _ ≤ _ := Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_right _ h)
         (Nat.le_of_eq (by ac_rfl))) (Nat.le_refl _)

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

/-- All probes in the list see the same mask triple. -/
@[expose] def domProbeDist (ws : List (DomGlitchWire DomInp)) (a b : Bool) : SampleDist (List Bool) :=
  ⟨8, by decide, fun i =>
    ws.flatMap (glitchCone (domEnv a b (i.val % 2 == 1) (i.val / 2 % 2 == 1)
      (i.val / 4 % 2 == 1)))⟩

@[expose] def DomProbeSetIndependent (d : Nat) (ws : List (DomGlitchWire DomInp)) : Prop :=
  ws.length ≤ d ∧ ∀ a b c e, (SampleDist.tv (domProbeDist ws a b) (domProbeDist ws c e)).num = 0

@[expose] def domLatchedWires : List (DomGlitchWire DomInp) :=
  [.input .a0, .input .a1, .input .b0, .input .b1, .input .r,
   .andG (.input .a0) (.input .b0), .andG (.input .a0) (.input .b1),
   .andG (.input .a1) (.input .b0), .andG (.input .a1) (.input .b1),
   .xorG (.andG (.input .a0) (.input .b1)) (.input .r),
   .xorG (.andG (.input .a1) (.input .b0)) (.input .r),
   domReg00, domReg01, domReg10, domReg11, domLatchedOut0, domLatchedOut1]

theorem dom_order1_all_single_wires_secure (ws : List (DomGlitchWire DomInp))
    (hw : ∀ w ∈ ws, w ∈ domLatchedWires) (hl : ws.length ≤ 1) :
    DomProbeSetIndependent 1 ws := by
  refine ⟨hl, ?_⟩
  cases ws with
  | nil => exact fun _ _ _ _ => sampleDist_tv_self _
  | cons w ws =>
    have h := hw w (.head _)
    have hnil : ws = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
    subst ws
    have single (a b : Bool) : domProbeDist [w] a b = domGlitchDist w a b := by
      simp [domProbeDist, domGlitchDist]
    simp only [single]
    change GlitchProbeIndependent w
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := dom_latched_cross_domain_glitch_secure
    simp only [domLatchedWires, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro a b c e; cases a <;> cases b <;> cases c <;> cases e <;> decide
    · intro a b c e; cases a <;> cases b <;> cases c <;> cases e <;> decide
    · intro a b c e; cases a <;> cases b <;> cases c <;> cases e <;> decide
    · intro a b c e; cases a <;> cases b <;> cases c <;> cases e <;> decide
    · intro a b c e; cases a <;> cases b <;> cases c <;> cases e <;> decide
    · intro a b c e; cases a <;> cases b <;> cases c <;> cases e <;> decide
    · intro a b c e; cases a <;> cases b <;> cases c <;> cases e <;> decide
    · intro a b c e; cases a <;> cases b <;> cases c <;> cases e <;> decide
    · intro a b c e; cases a <;> cases b <;> cases c <;> cases e <;> decide
    · exact h₄
    · exact h₅
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₆
    · exact h₇

theorem dom_probe_set_witness : DomProbeSetIndependent 1 [domLatchedOut0] :=
  dom_order1_all_single_wires_secure _ (by simp [domLatchedWires]) (by decide)

@[expose] def decodeDomPair : List Bool → Bool
  | [s,t,u,v] => xor (xor s t) (xor u v)
  | _ => false

theorem dom_order2_two_latched_shares_recover_secret :
    (∀ a b i, decodeDomPair ((domProbeDist [domLatchedOut0,domLatchedOut1] a b).sample i) = (a && b)) ∧
    ¬DomProbeSetIndependent 2 [domLatchedOut0,domLatchedOut1] := by
  refine ⟨fun a b i => dom_latched_and_correct a b (i.val % 2 == 1)
      (i.val / 2 % 2 == 1) (i.val / 4 % 2 == 1), ?_⟩
  intro h
  have he := h.2 false false true true
  exact absurd he (by decide)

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
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => cases he
    | cons y ys =>
      have eq := ih (ys := ys) (Nat.succ.inj he)
      rw [otpBuffer, otpBuffer, mass_map, mass_map, product_mass, product_mass]
      simp only [eq]
      have coin (g : Bool → Nat) : (otpBit x).mass g = (otpBit y).mass g := by
        cases x <;> cases y <;> simp [SampleDist.mass, SampleDist.vals, otpBit, finRange,
          listSumNat, Nat.add_comm, Fin.val_zero]
      exact coin _

theorem otpBuffer_tv_zero (xs ys : List Bool) (he : xs.length = ys.length) :
    (SampleDist.tv (otpBuffer xs) (otpBuffer ys)).num = 0 := by
  apply counts_tv_zero
  intro z
  rw [← mass_count, ← mass_count, otpBuffer_mass he, otpBuffer_card, otpBuffer_card, he]

theorem tv_zero_exact {α : Type} [DecidableEq α] {d e : SampleDist α}
    (h : (SampleDist.tv d e).num = 0) : QProb.eq (SampleDist.tv d e) QProb.zero := by
  change _ * 1 = 0 * _
  rw [h, Nat.zero_mul, Nat.zero_mul]

end Aurora.Prob.FinProb

end
