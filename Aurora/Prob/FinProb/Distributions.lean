module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.MBP
public import Aurora.Proof.Soundcalc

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

/-- Least common multiple of a list of natural numbers (`0` Mathlib, prevents hyper-exponential
`listProdNat` denominator blowup across nested `FinDist.bind` and `SampleDist.bind` chains). -/
@[expose] def listLcmNat : List Nat → Nat
  | [] => 1
  | n :: ns => Nat.lcm n (listLcmNat ns)

theorem listLcmNat_pos : (l : List Nat) → (∀ n ∈ l, 0 < n) → 0 < listLcmNat l
  | [], _ => Nat.zero_lt_one
  | n :: ns, h => by
    have hn : 0 < n := h n (.head _)
    have hns : 0 < listLcmNat ns := listLcmNat_pos ns (fun m hm => h m (.tail _ hm))
    simp only [listLcmNat, Nat.lcm]
    have hDvd : Nat.gcd n (listLcmNat ns) ∣ n * listLcmNat ns :=
      Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_right n _)
    cases hQ : (n * listLcmNat ns) / Nat.gcd n (listLcmNat ns) with
    | zero =>
      have hMul0 := Nat.mul_div_cancel' hDvd
      rw [hQ, Nat.mul_zero] at hMul0
      exact False.elim (Nat.ne_of_gt (Nat.mul_pos hn hns) hMul0.symm)
    | succ k => exact Nat.succ_pos k

theorem dvd_listLcmNat : (l : List Nat) → (x : Nat) → x ∈ l → x ∣ listLcmNat l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    simp only [listLcmNat]
    rcases List.mem_cons.mp h with rfl | htl
    · exact Nat.dvd_lcm_left x (listLcmNat ys)
    · exact Nat.dvd_trans (dvd_listLcmNat ys x htl) (Nat.dvd_lcm_right y (listLcmNat ys))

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

theorem listProdNat_pos : (l : List Nat) → (∀ n ∈ l, 0 < n) → 0 < listProdNat l
  | [], _ => Nat.zero_lt_one
  | x :: xs, h =>
    Nat.mul_pos (h x (.head _)) (listProdNat_pos xs (fun y hy => h y (.tail _ hy)))

theorem dvd_listProdNat : (l : List Nat) → (x : Nat) → x ∈ l → x ∣ listProdNat l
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

private theorem eventWeight_scale {α : Type} (p : α → Bool) (c : Nat) (ws : List (α × Nat)) :
    eventWeight p (ws.map fun q => (q.1, c * q.2)) = c * eventWeight p ws := by
  induction ws with
  | nil => simp [eventWeight]
  | cons q rest ih =>
    simp only [List.map_cons, eventWeight, ih]
    cases p q.1 <;> simp [Nat.mul_add]

private theorem eventWeight_append {α : Type} (p : α → Bool) (ws₁ ws₂ : List (α × Nat)) :
    eventWeight p (ws₁ ++ ws₂) = eventWeight p ws₁ + eventWeight p ws₂ := by
  induction ws₁ with
  | nil => simp [eventWeight]
  | cons q rest ih => simp only [List.cons_append, eventWeight, ih, Nat.add_assoc]

private theorem eventWeight_bindWeights {α β : Type} (p : β → Bool) (k : α → FinDist β)
    (scaleP : Nat) (ws : List (α × Nat)) :
    eventWeight p (ws.flatMap fun r =>
      let mult := r.2 * (scaleP / totalWeight (k r.1).weights)
      (k r.1).weights.map fun q => (q.1, mult * q.2)) =
    listSumNat (ws.map fun r =>
      r.2 * (scaleP / totalWeight (k r.1).weights) * eventWeight p (k r.1).weights) := by
  induction ws with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.flatMap_cons, List.map_cons, eventWeight_append, eventWeight_scale,
      listSumNat, ih]

/-- Exact monadic bind `d >>= k` over arbitrary finite rational distributions (`0` Mathlib).
Uses `listLcmNat` rather than `listProdNat` so `k`-step uniform/dyadic chains keep linear
denominator scale instead of `2^(2^k)` blowup. -/
@[expose] def bind {α β : Type} (d : FinDist α) (k : α → FinDist β) : FinDist β :=
  let denList := d.weights.map fun p => totalWeight (k p.1).weights
  let scaleP := listLcmNat denList
  { weights := d.weights.flatMap fun p =>
      let mult := p.2 * (scaleP / totalWeight (k p.1).weights)
      (k p.1).weights.map fun q => (q.1, mult * q.2)
    totalWeightPos := by
      have hDvd : ∀ p ∈ d.weights, totalWeight (k p.1).weights ∣ scaleP := by
        intro p hp
        exact dvd_listLcmNat denList _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      rw [totalWeight_bindWeights k scaleP d.weights hDvd]
      have hPosP : 0 < scaleP := by
        apply listLcmNat_pos denList
        intro n hn
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hn
        exact (k p.1).totalWeightPos
      exact Nat.mul_pos d.totalWeightPos hPosP }

/-- Exact law of total probability for `FinDist.bind` (`Pr_{b ← (d >>= k)}[p b]` equals the
LCM-normalized weighted sum of branch event weights over `totalWeight d * scaleP`). -/
theorem probOf_bind_exact {α β : Type} (d : FinDist α) (k : α → FinDist β) (p : β → Bool) :
    let scaleP := listLcmNat (d.weights.map fun r => totalWeight (k r.1).weights)
    ((d.bind k).probOf p).num =
      listSumNat (d.weights.map fun r =>
        r.2 * (scaleP / totalWeight (k r.1).weights) * eventWeight p (k r.1).weights) ∧
    ((d.bind k).probOf p).den = totalWeight d.weights * scaleP := by
  intro scaleP
  have hDvd : ∀ r ∈ d.weights, totalWeight (k r.1).weights ∣ scaleP := fun r hr =>
    dvd_listLcmNat _ _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
  exact ⟨eventWeight_bindWeights p k scaleP d.weights,
    totalWeight_bindWeights k scaleP d.weights hDvd⟩

/-- Uniform branch probability upper bound across `FinDist.bind`:
if every continuation in the support of `d` satisfies `Pr_{k a}[p] ≤ ε`, then `Pr_{d >>= k}[p] ≤ ε`. -/
theorem probOf_bind_le {α β : Type} (d : FinDist α) (k : α → FinDist β)
    (p : β → Bool) (ε : QProb)
    (hk : ∀ r ∈ d.weights, QProb.le ((k r.1).probOf p) ε) :
    QProb.le ((d.bind k).probOf p) ε := by
  let scaleP := listLcmNat (d.weights.map fun r => totalWeight (k r.1).weights)
  obtain ⟨hNum, hDen⟩ := probOf_bind_exact d k p
  unfold QProb.le Aurora.Proof.Soundcalc.ExactRat.le
  rw [hNum, hDen]
  have hSumMul :
      (listSumNat (d.weights.map fun r =>
        r.2 * (scaleP / totalWeight (k r.1).weights) * eventWeight p (k r.1).weights)) * ε.den ≤
      ε.num * (totalWeight d.weights * scaleP) := by
    have hAux : ∀ (ws : List (α × Nat)),
        (∀ r ∈ ws, totalWeight (k r.1).weights ∣ scaleP) →
        (∀ r ∈ ws, QProb.le ((k r.1).probOf p) ε) →
        (listSumNat (ws.map fun r =>
          r.2 * (scaleP / totalWeight (k r.1).weights) * eventWeight p (k r.1).weights)) * ε.den ≤
        ε.num * (totalWeight ws * scaleP) := by
      intro ws
      induction ws with
      | nil => intros; simp [listSumNat, totalWeight]
      | cons r rest ih =>
        intro hDvd hBound
        simp only [List.map_cons, listSumNat, totalWeight, Nat.add_mul]
        have hrDvd : totalWeight (k r.1).weights ∣ scaleP := hDvd r (.head _)
        have hrBound : eventWeight p (k r.1).weights * ε.den ≤
            ε.num * totalWeight (k r.1).weights := hBound r (.head _)
        have hCancel : (scaleP / totalWeight (k r.1).weights) * totalWeight (k r.1).weights = scaleP :=
          Nat.div_mul_cancel hrDvd
        have hHead :
            r.2 * (scaleP / totalWeight (k r.1).weights) * eventWeight p (k r.1).weights * ε.den ≤
            ε.num * (r.2 * scaleP) := by
          calc r.2 * (scaleP / totalWeight (k r.1).weights) * eventWeight p (k r.1).weights * ε.den
              = r.2 * (scaleP / totalWeight (k r.1).weights) *
                  (eventWeight p (k r.1).weights * ε.den) := by rw [Nat.mul_assoc]
            _ ≤ r.2 * (scaleP / totalWeight (k r.1).weights) *
                  (ε.num * totalWeight (k r.1).weights) :=
                  Nat.mul_le_mul_left _ hrBound
            _ = ε.num * (r.2 * ((scaleP / totalWeight (k r.1).weights) *
                  totalWeight (k r.1).weights)) := by ac_rfl
            _ = ε.num * (r.2 * scaleP) := by rw [hCancel]
        have hTail := ih (fun q hq => hDvd q (.tail _ hq)) (fun q hq => hBound q (.tail _ hq))
        rw [Nat.mul_add]
        exact Nat.add_le_add hHead hTail
    exact hAux d.weights
      (fun r hr => dvd_listLcmNat _ _ (List.mem_map.mpr ⟨r, hr, rfl⟩)) hk
  exact hSumMul

/-- Non-vacuity witness for LCM-normalized `FinDist.bind`: binding two branches of total weights
`6` and `4` uses denominator `totalWeight d * 12 = 36` (`lcm 6 4 = 12 < 6 * 4 = 24`) and computes
exact rational event mass `(1 * (12/6) * 3 + 2 * (12/4) * 1) / 36 = 12 / 36 = 1 / 3`. -/
theorem finDist_bind_lcm_witness :
    let d : FinDist Bool := ⟨[(false, 1), (true, 2)], by decide⟩
    let k : Bool → FinDist Bool := fun b =>
      if b then ⟨[(true, 1), (false, 3)], by decide⟩
      else ⟨[(true, 3), (false, 3)], by decide⟩
    ((d.bind k).probOf id).num = 12 ∧
    ((d.bind k).probOf id).den = 36 ∧
    QProb.eq ((d.bind k).probOf id) (Aurora.Proof.Soundcalc.ExactRat.mkPos 1 3 (by decide)) := by
  dsimp only
  exact ⟨rfl, rfl, rfl⟩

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

/-- Tail-recursive `O(1)`-stack, zero-allocation sum over `Fin n` (`0 .. n - 1`). -/
@[expose] def sumFinLoop (n : Nat) (f : Fin n → Nat) : (rem : Nat) → rem ≤ n → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, h, acc =>
    let idx : Fin n := ⟨n - (rem + 1), Nat.sub_lt_of_pos_le (Nat.succ_pos rem) h⟩
    sumFinLoop n f rem (Nat.le_of_succ_le h) (acc + f idx)

theorem sumFinLoop_eq (n : Nat) (f : Fin n → Nat) :
    (rem : Nat) → (h : rem ≤ n) → (acc : Nat) →
    sumFinLoop n f rem h acc =
      acc + listSumNat ((finRange rem).map fun j =>
        f ⟨n - rem + j.val,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (n - rem))
            (Nat.le_of_eq (Nat.sub_add_cancel h))⟩)
  | 0, _, acc => by simp [sumFinLoop, finRange, listSumNat]
  | rem + 1, h, acc => by
    have hle : rem ≤ n := Nat.le_of_succ_le h
    rw [sumFinLoop, sumFinLoop_eq n f rem hle]
    simp only [finRange, List.map_cons, List.map_map, listSumNat]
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
    rw [hHead, hTail, Nat.add_assoc]

theorem sumFinLoop_full (n : Nat) (f : Fin n → Nat) :
    sumFinLoop n f n (Nat.le_refl n) 0 = listSumNat ((finRange n).map f) := by
  rw [sumFinLoop_eq n f n (Nat.le_refl n) 0, Nat.zero_add]
  apply congrArg listSumNat
  apply List.map_congr_left
  intro j _
  congr 1
  apply Fin.ext
  simp

/-- Exact event probability `Pr_{i ← Fin d.card}[p (d.sample i)]` as a `QProb`. -/
@[expose] def probOf {α : Type} (d : SampleDist α) (p : α → Bool) : QProb where
  num    := ((finRange d.card).filter fun i => p (d.sample i)).length
  den    := d.card
  denPos := d.cardPos

/-- Allocation-free `O(1)`-space event probability evaluator over `Fin d.card`. -/
@[expose] def probOfFast {α : Type} (d : SampleDist α) (p : α → Bool) : QProb where
  num    := sumFinLoop d.card (fun i => if p (d.sample i) then 1 else 0) d.card (Nat.le_refl _) 0
  den    := d.card
  denPos := d.cardPos

@[csimp] theorem probOf_csimp : @probOf = @probOfFast := by
  funext α d p
  unfold probOf probOfFast
  congr 1
  rw [sumFinLoop_full]
  have hFilt : ∀ (l : List (Fin d.card)),
      (l.filter fun i => p (d.sample i)).length =
      listSumNat (l.map fun i => if p (d.sample i) then 1 else 0) := by
    intro l
    induction l with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.filter, List.map_cons, listSumNat]
      cases p (d.sample i) <;> simp [ih, Nat.add_comm]
  exact hFilt (finRange d.card)

/-- Embed a uniform `SampleDist` into `FinDist` with unit weights. -/
@[expose] def toFinDist {α : Type} (d : SampleDist α) : FinDist α where
  weights := d.vals.map fun a => (a, 1)
  totalWeightPos := by
    have hTw : ∀ l : List α, totalWeight (l.map fun a => (a, 1)) = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons a rest ih => simp only [List.map_cons, List.length_cons, totalWeight, ih]; exact Nat.add_comm 1 _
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

theorem listSumNat_map_add {α : Type} (l : List α) (f g : α → Nat) :
    listSumNat (l.map fun x => f x + g x) = listSumNat (l.map f) + listSumNat (l.map g) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, listSumNat, ih]
    exact Nat.add_add_add_comm _ _ _ _

theorem listSumNat_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : listSumNat (l.map f) ≤ listSumNat (l.map g) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    simp only [List.map_cons, listSumNat]
    exact Nat.add_le_add (h a (.head _)) (ih (fun y hy => h y (.tail _ hy)))

theorem listSumNat_map_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    listSumNat (l.map fun x => f x * c) = listSumNat (l.map f) * c := by
  induction l with
  | nil => simp [listSumNat]
  | cons a as ih => simp only [List.map_cons, listSumNat, ih, Nat.add_mul]

theorem listSumNat_map_const {α : Type} (l : List α) (c : Nat) :
    listSumNat (l.map fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [listSumNat]
  | cons _ as ih =>
    simp only [List.map_cons, List.length_cons, listSumNat, ih, Nat.succ_mul]
    exact Nat.add_comm _ _

theorem listSumNat_map_swap {α β : Type} (as : List α) (bs : List β) (f : α → β → Nat) :
    listSumNat (as.map fun a => listSumNat (bs.map fun b => f a b)) =
      listSumNat (bs.map fun b => listSumNat (as.map fun a => f a b)) := by
  induction as with
  | nil =>
    simp only [List.map_nil, listSumNat]
    rw [listSumNat_map_const, Nat.mul_zero]
  | cons a rest ih =>
    simp only [List.map_cons, listSumNat, ih]
    rw [← listSumNat_map_add]

theorem listSumNat_map_eq_zero {α : Type} (l : List α) (f : α → Nat)
    (h : ∀ x ∈ l, f x = 0) : listSumNat (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    change f a + listSumNat (as.map f) = 0
    rw [h a (.head _), ih (fun y hy => h y (.tail _ hy))]

theorem listSumNat_map_single {α : Type} [DecidableEq α] (l : List α)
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

theorem mem_dedupList_iff {α : Type} [DecidableEq α] (y : α) :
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

theorem nodup_dedupList {α : Type} [DecidableEq α] : (l : List α) → VecNodup (dedupList l)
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
      | inr htl => rw [listSumNat_map_eraseOne f a htl, Nat.add_left_comm]

theorem listSumNat_map_eq_of_support {α : Type} [DecidableEq α] (f : α → Nat) :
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

theorem countIn_eq_zero_of_not_mem {α : Type} [DecidableEq α] (x : α) :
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

theorem absDiff_mul_right (a b c : Nat) :
    absDiff (a * c) (b * c) = absDiff a b * c := by
  unfold absDiff
  rw [← Nat.sub_mul, ← Nat.sub_mul, ← Nat.add_mul]

theorem absDiff_sum_le {α : Type} (l : List α) (f g : α → Nat) :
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

theorem tv_zero_counts {α : Type} [DecidableEq α] {d e : SampleDist α}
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

theorem counts_tv_zero {α : Type} [DecidableEq α] {d e : SampleDist α}
    (h : ∀ x, countIn x d.vals * e.card = countIn x e.vals * d.card) :
    (SampleDist.tv d e).num = 0 := by
  refine listSumNat_map_eq_zero (dedupList (d.vals ++ e.vals))
    (fun y => absDiff (countIn y d.vals * e.card) (countIn y e.vals * d.card)) ?_
  intro x _
  change absDiff (countIn x d.vals * e.card) (countIn x e.vals * d.card) = 0
  rw [h, absDiff, Nat.sub_self]

theorem sampleDist_tv_zero_symm {α : Type} [DecidableEq α] {d e : SampleDist α}
    (h : (SampleDist.tv d e).num = 0) : (SampleDist.tv e d).num = 0 :=
  counts_tv_zero fun x => (tv_zero_counts h x).symm

theorem sampleDist_tv_self {α : Type} [DecidableEq α] (d : SampleDist α) :
    (SampleDist.tv d d).num = 0 := counts_tv_zero fun _ => rfl

end Aurora.Prob.FinProb

end
