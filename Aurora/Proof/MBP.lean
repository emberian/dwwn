module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic

/-!
# `Aurora.Proof.MBP` — Read-Once Scheduled Matrix Branching Programs, 4-Line MLE Theorem, & Width-1 Layouts

Mechanizes the index-relation and layout weight engine (`L2a`) of the unified proof machine with
**zero Mathlib dependencies** and **no `Classical.choice` in executable, Type-valued definitions**.
Proofs in `Prop` may use classical reasoning.

1. **`CommRingModel R` (Re-Exported from `Aurora.Prelude.Basic`) & Concrete Ring Instances (`intRingModel`, `gf2RingModel`)**:
   Single canonical constructive commutative ring specification instantiated for `Int` and `Bool` (`GF(2)`).

2. **Read-Once Scheduled Matrix Branching Programs (`Layer`, `MBP R n w`, `IsReadOnce`)**:
   Rather than forcing lockstep `(r_t, s_t)` coordinate pairing (which would force `y = x · 2^s` to
   buffer `s` bits and blow width up from `1` to `2^s`!), each `Layer R n w` reads a chosen
   coordinate (`Layer.unary idx`) or coordinate pair (`Layer.pair idx₁ idx₂`) along an arbitrary
   read-once schedule (`VecNodup (layersVars M.layers)`):
   - `evalBool` / `evalBool2`: Boolean evaluation along the scheduled matrix chain;
   - `mle` / `mle2`: multilinear extension over $\{0,1\}^n$ and $\{0,1\}^k \times \{0,1\}^k$
     (proved equivalent to hypercube `eqBasis` summation in `mle_eq_cubeSum` and `mle_agrees_on_bool`);
   - `evalMleFast` / `evalMleFast2`: $O(|L| \cdot w^2)$ interpolated matrix-chain contraction;
   - **`mbp_evalMleFast_eq_mle`** & **`mbp_evalMleFast_eq_mle2`**: proves that for every read-once
     scheduled `M` (`M.IsReadOnce`), `evalMleFast` equals the exact multilinear extension over
     **any** commutative ring `R` (including Galois rings with zero divisors!).

3. **Canonical Minimal-Width Scheduled MBPs & Exact Boolean Characterizations**:
   - `prefixLtMbp` at width **$w = 2$** (`k` unary layers on `x` only; `evalBool2 = 1 ↔ toNatBits x < toNatBits N`);
   - `powerOfTwoShiftMbp` (`y = x · 2^s`) at width **$w = 1$** (scheduling `y_0..y_{s-1} = 0` before
     pairing `(x_t, y_{t+s})` and zeroing overflow `x_{k-s}..x_{k-1}`, `0` carry/buffer state!);
   - `xorDisplaceMbp` (`y = x ⊕ μ`) at width **$w = 1$** (`0` carry state, `1` mul/bit);
   - `bitSwapTransposeMbp` at width **$w = 1$** per butterfly bit-stage (`butterflyStageSwap_swaps_bit`
     & `fullBitStagedTranspose_sound`), plus `fullMatrixTransposeMbp` realizing the full $2^m \times 2^m$
     matrix transpose `(row, col) ↦ (col, row)` in **one single width-$1$ read-once MBP**!
-/

public section

namespace Aurora.Proof.MBP

open Aurora.Prelude

universe u

/-! ## 1. Canonical Zero-Mathlib Commutative Ring Model (`CommRingModel`, Re-Exported from `Aurora.Prelude.Basic`) -/

open Aurora.Prelude

export Aurora.Prelude
  (CommRingModel ringSub ringNeg_add_distrib ringMul_neg_right ringSub_self)

/-- Concrete `CommRingModel` over signed arbitrary-precision integers `Int`. -/
@[expose] def intRingModel : CommRingModel Int where
  zero          := 0
  one           := 1
  add           := (· + ·)
  mul           := (· * ·)
  neg           := (- ·)
  add_assoc     := Int.add_assoc
  add_comm      := Int.add_comm
  zero_add      := Int.zero_add
  add_zero      := Int.add_zero
  add_left_neg  := Int.add_left_neg
  mul_assoc     := Int.mul_assoc
  mul_comm      := Int.mul_comm
  one_mul       := Int.one_mul
  mul_one       := Int.mul_one
  zero_mul      := Int.zero_mul
  mul_zero      := Int.mul_zero
  left_distrib  := Int.mul_add
  right_distrib := Int.add_mul

/-- Concrete `CommRingModel` over the binary field `GF(2)` (`Bool` with XOR and AND). -/
@[expose] def gf2RingModel : CommRingModel Bool where
  zero          := false
  one           := true
  add           := xor
  mul           := and
  neg           := fun b => b
  add_assoc     := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_comm      := fun a b => by cases a <;> cases b <;> rfl
  zero_add      := fun a => by cases a <;> rfl
  add_zero      := fun a => by cases a <;> rfl
  add_left_neg  := fun a => by cases a <;> rfl
  mul_assoc     := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  mul_comm      := fun a b => by cases a <;> cases b <;> rfl
  one_mul       := fun a => by cases a <;> rfl
  mul_one       := fun a => by cases a <;> rfl
  zero_mul      := fun a => by cases a <;> rfl
  mul_zero      := fun a => by cases a <;> rfl
  left_distrib  := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  right_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl

/-! ## 2. Finite `Fin` Vectors, `finRange`, Permutations, & Matrix-Vector Contraction -/

/-- Empty `Fin 0` vector. -/
@[expose] def emptyFinVec {α : Type u} : Fin 0 → α :=
  fun i => Fin.elim0 i

/-- Extract element `0` of a `Fin (n + 1)` vector. -/
@[expose] def headFin {α : Type u} {n : Nat} (v : Fin (n + 1) → α) : α :=
  v ⟨0, Nat.zero_lt_succ n⟩

/-- Extract elements `1..n` of a `Fin (n + 1)` vector. -/
@[expose] def tailFin {α : Type u} {n : Nat} (v : Fin (n + 1) → α) : Fin n → α :=
  fun j => v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

/-- Prepend `hd` at index `0` of `tl : Fin n → α`. -/
@[expose] def consFin {α : Type u} {n : Nat} (hd : α) (tl : Fin n → α) : Fin (n + 1) → α :=
  fun ⟨i, hi⟩ =>
    match i with
    | 0 => hd
    | i' + 1 => tl ⟨i', Nat.lt_of_succ_lt_succ hi⟩

theorem consFin_eta {α : Type u} {n : Nat} (v : Fin (n + 1) → α) :
    consFin (headFin v) (tailFin v) = v := by
  funext ⟨i, _⟩
  cases i <;> rfl

/-- Update coordinate `i : Fin n` of `z : Fin n → α` to `val`. -/
@[expose] def setFin {α : Type u} {n : Nat} (z : Fin n → α) (i : Fin n) (val : α) : Fin n → α :=
  fun j => if j = i then val else z j

@[simp] theorem setFin_self {α : Type u} {n : Nat} (z : Fin n → α) (i : Fin n) (val : α) :
    setFin z i val i = val := by
  simp only [setFin, ↓reduceIte]

theorem setFin_ne {α : Type u} {n : Nat} (z : Fin n → α) {i j : Fin n} (val : α) (h : j ≠ i) :
    setFin z i val j = z j := by
  simp only [setFin, h, ↓reduceIte]

theorem setFin_comm {α : Type u} {n : Nat} (z : Fin n → α) {i j : Fin n}
    (v₁ v₂ : α) (hij : i ≠ j) :
    setFin (setFin z i v₁) j v₂ = setFin (setFin z j v₂) i v₁ := by
  funext q
  unfold setFin
  if hqi : q = i then
    subst hqi
    simp only [hij, ↓reduceIte]
  else if hqj : q = j then
    subst hqj
    simp only [hqi, ↓reduceIte]
  else
    simp only [hqi, hqj, ↓reduceIte]

/-- Pack two `k`-coordinate vectors `(x, y)` into one `(k + k)`-coordinate vector (`x` at `0..k-1`, `y` at `k..2k-1`). -/
@[expose] def packPairVec {α : Type u} {k : Nat} (x y : Fin k → α) : Fin (k + k) → α :=
  fun ⟨i, hi⟩ =>
    if hlt : i < k then
      x ⟨i, hlt⟩
    else
      have hge : k ≤ i := Nat.le_of_not_lt hlt
      have hSub : i - k < k := Nat.sub_lt_left_of_lt_add hge hi
      y ⟨i - k, hSub⟩

/-- Left coordinate injection `t ↦ t` into `Fin (k + k)`. -/
@[expose] def leftCoord {k : Nat} (t : Fin k) : Fin (k + k) :=
  ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right k k)⟩

/-- Right coordinate injection `t ↦ k + t` into `Fin (k + k)`. -/
@[expose] def rightCoord {k : Nat} (t : Fin k) : Fin (k + k) :=
  ⟨k + t.val, Nat.add_lt_add_left t.isLt k⟩

@[simp] theorem packPairVec_left {α : Type u} {k : Nat} (x y : Fin k → α) (t : Fin k) :
    packPairVec x y (leftCoord t) = x t := by
  unfold packPairVec leftCoord
  simp only [t.isLt, ↓reduceDIte]

@[simp] theorem packPairVec_right {α : Type u} {k : Nat} (x y : Fin k → α) (t : Fin k) :
    packPairVec x y (rightCoord t) = y t := by
  unfold packPairVec rightCoord
  have hNotLt : ¬ (k + t.val < k) := Nat.not_lt.mpr (Nat.le_add_right k t.val)
  simp only [hNotLt, ↓reduceDIte]
  have hSub : (k + t.val) - k = t.val := by
    rw [Nat.add_comm k t.val]
    exact Nat.add_sub_cancel t.val k
  exact congrArg y (Fin.ext hSub)

theorem leftCoord_inj {k : Nat} (a b : Fin k) (h : leftCoord a = leftCoord b) : a = b :=
  Fin.ext (show (leftCoord a).val = (leftCoord b).val from congrArg Fin.val h)

theorem rightCoord_inj {k : Nat} (a b : Fin k) (h : rightCoord a = rightCoord b) : a = b := by
  have hv : k + a.val = k + b.val := congrArg Fin.val h
  exact Fin.ext (Nat.add_left_cancel hv)

theorem leftCoord_ne_rightCoord {k : Nat} (a b : Fin k) : leftCoord a ≠ rightCoord b := by
  intro h
  have hv : a.val = k + b.val := congrArg Fin.val h
  have hlt : a.val < k := a.isLt
  rw [hv] at hlt
  exact Nat.not_lt.mpr (Nat.le_add_right k b.val) hlt

/-- Constructive `Bool` membership check avoiding classical `LawfulBEq` search. -/
@[expose] def memBool {α : Type} [DecidableEq α] (x : α) : List α → Bool
  | [] => false
  | y :: ys => if x = y then true else memBool x ys

theorem memBool_eq_true_iff {α : Type} [DecidableEq α] (x : α) :
    (l : List α) → (memBool x l = true ↔ x ∈ l)
  | [] => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | y :: ys => by
    dsimp only [memBool]
    if hxy : x = y then
      subst hxy
      simp only [↓reduceIte]
      exact ⟨fun _ => .head _, fun _ => trivial⟩
    else
      simp only [hxy, ↓reduceIte]
      rw [memBool_eq_true_iff x ys]
      constructor
      · intro htl; exact .tail _ htl
      · intro hMem
        cases List.mem_cons.mp hMem with
        | inl hEq => exact absurd hEq hxy
        | inr hTl => exact hTl

theorem memBool_eq_false_iff {α : Type} [DecidableEq α] (x : α) (l : List α) :
    memBool x l = false ↔ x ∉ l := by
  cases h : memBool x l with
  | false =>
    refine ⟨?_, fun _ => rfl⟩
    intro _ hIn
    have hT := (memBool_eq_true_iff x l).mpr hIn
    rw [h] at hT
    cases hT
  | true =>
    exact ⟨(fun hF => by cases hF), fun hNot => absurd ((memBool_eq_true_iff x l).mp h) hNot⟩

/-- Constructive duplicate-free list predicate (`0 Classical.choice`). -/
inductive VecNodup {α : Type} : List α → Prop where
  | nil  : VecNodup []
  | cons {x : α} {xs : List α} (hNotMem : x ∉ xs) (hTail : VecNodup xs) : VecNodup (x :: xs)

/-- Constructive decidable duplicate-free check (`vecNodupB l = true → VecNodup l`). -/
@[expose] def vecNodupB {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => (!memBool x xs) && vecNodupB xs

theorem vecNodup_of_vecNodupB {α : Type} [DecidableEq α] :
    {l : List α} → vecNodupB l = true → VecNodup l
  | [], _ => .nil
  | x :: xs, h => by
    simp only [vecNodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact .cons ((memBool_eq_false_iff x xs).mp h.1) (vecNodup_of_vecNodupB h.2)

/-- Ordered list `[0, 1, ..., n - 1]` of all indices in `Fin n`. -/
@[expose] def finRange : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 =>
    ⟨0, Nat.zero_lt_succ n⟩ ::
      (finRange n).map (fun j => ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

/-- Enumerate the original indices once instead of mapping successor over every suffix. -/
@[expose, inline] def finRangeFast (n : Nat) : List (Fin n) := List.finRange n

@[csimp] theorem finRange_csimp : @finRange = @finRangeFast := by
  funext n
  unfold finRangeFast
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finRange, ih, List.finRange_succ]
    rfl

theorem mem_finRange : {n : Nat} → (i : Fin n) → i ∈ finRange n
  | 0, i => Fin.elim0 i
  | n + 1, ⟨0, _⟩ => .head _
  | n + 1, ⟨k + 1, hk⟩ => by
    unfold finRange
    apply List.Mem.tail
    exact List.mem_map.mpr ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩,
      mem_finRange ⟨k, Nat.lt_of_succ_lt_succ hk⟩, rfl⟩

private theorem mapSucc_nodup {n : Nat} :
    (l : List (Fin n)) → VecNodup l →
      VecNodup (l.map (fun j : Fin n => (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1))))
  | [], .nil => .nil
  | x :: xs, .cons hNot hTl => by
    refine .cons ?_ (mapSucc_nodup xs hTl)
    intro hIn
    obtain ⟨y, hyIn, hyEq⟩ := List.mem_map.mp hIn
    have hxy : y = x := Fin.ext (Nat.succ.inj (congrArg Fin.val hyEq))
    subst hxy
    exact hNot hyIn

theorem nodup_finRange : (n : Nat) → VecNodup (finRange n)
  | 0 => .nil
  | n + 1 => by
    unfold finRange
    refine .cons ?_ (mapSucc_nodup (finRange n) (nodup_finRange n))
    intro hMem
    obtain ⟨j, _, hjEq⟩ := List.mem_map.mp hMem
    have hv : j.val + 1 = 0 := congrArg Fin.val hjEq
    cases hv

/-- Constructive list permutation generated by adjacent transpositions (`0 Classical.choice`). -/
inductive ListPerm {α : Type} : List α → List α → Prop where
  | nil : ListPerm [] []
  | cons (x : α) {l₁ l₂ : List α} (h : ListPerm l₁ l₂) : ListPerm (x :: l₁) (x :: l₂)
  | swap (x y : α) (l : List α) : ListPerm (x :: y :: l) (y :: x :: l)
  | trans {l₁ l₂ l₃ : List α} (h₁ : ListPerm l₁ l₂) (h₂ : ListPerm l₂ l₃) : ListPerm l₁ l₃

namespace ListPerm

theorem refl {α : Type} : (l : List α) → ListPerm l l
  | [] => .nil
  | x :: xs => .cons x (refl xs)

theorem mem_iff {α : Type} {l₁ l₂ : List α} (hp : ListPerm l₁ l₂) (z : α) :
    z ∈ l₁ ↔ z ∈ l₂ := by
  induction hp with
  | nil => exact Iff.rfl
  | cons x _ ih =>
    simp only [List.mem_cons, ih]
  | swap x y l =>
    constructor <;> intro h
    · cases List.mem_cons.mp h with
      | inl hx => subst hx; exact .tail _ (.head _)
      | inr h2 =>
        cases List.mem_cons.mp h2 with
        | inl hy => subst hy; exact .head _
        | inr hl => exact .tail _ (.tail _ hl)
    · cases List.mem_cons.mp h with
      | inl hy => subst hy; exact .tail _ (.head _)
      | inr h2 =>
        cases List.mem_cons.mp h2 with
        | inl hx => subst hx; exact .head _
        | inr hl => exact .tail _ (.tail _ hl)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem nodup {α : Type} {l₁ l₂ : List α} (hp : ListPerm l₁ l₂) :
    VecNodup l₁ → VecNodup l₂ := by
  induction hp with
  | nil => exact fun h => h
  | cons x h ih =>
    intro h1
    cases h1 with
    | cons hNot hTl =>
      exact .cons (fun hm => hNot ((h.mem_iff x).mpr hm)) (ih hTl)
  | swap x y l =>
    intro h1
    cases h1 with
    | cons hNotX hYL =>
      cases hYL with
      | cons hNotY hL =>
        have hxy : y ≠ x := fun e => hNotX (e ▸ .head _)
        refine .cons ?_ (.cons (fun hm => hNotX (.tail _ hm)) hL)
        intro hm
        cases List.mem_cons.mp hm with
        | inl hyx => exact hxy hyx
        | inr hyl => exact hNotY hyl
  | trans _ _ ih₁ ih₂ => exact fun h => ih₂ (ih₁ h)

end ListPerm

/-- Remove the first occurrence of `a` from `l`. -/
@[expose] def eraseOne {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseOne a xs

private theorem mem_eraseOne_of_ne {α : Type} [DecidableEq α] {a y : α} (hne : y ≠ a) :
    {l : List α} → y ∈ l → y ∈ eraseOne a l
  | [], h => by cases h
  | x :: xs, h => by
    unfold eraseOne
    if hxa : x = a then
      subst hxa
      simp only [↓reduceIte]
      cases List.mem_cons.mp h with
      | inl hyx => exact absurd hyx hne
      | inr htl => exact htl
    else
      simp only [hxa, ↓reduceIte]
      cases List.mem_cons.mp h with
      | inl hyx => subst hyx; exact .head _
      | inr htl => exact .tail _ (mem_eraseOne_of_ne hne htl)

private theorem perm_extract_one {α : Type} [DecidableEq α] (a : α) :
    (l : List α) → a ∈ l → ListPerm l (a :: eraseOne a l)
  | [], h => by cases h
  | x :: xs, h => by
    unfold eraseOne
    if hxa : x = a then
      subst hxa
      simp only [↓reduceIte]
      exact ListPerm.refl (x :: xs)
    else
      simp only [hxa, ↓reduceIte]
      cases List.mem_cons.mp h with
      | inl hax => exact absurd hax.symm hxa
      | inr htl =>
        exact .trans (.cons x (perm_extract_one a xs htl)) (.swap x a (eraseOne a xs))

private theorem filter_same_on_ne {α : Type} [DecidableEq α] (x : α) (us : List α) :
    (l : List α) → (∀ y, y ∈ l → y ≠ x) →
      l.filter (fun y => !memBool y us) =
        l.filter (fun y => !memBool y (x :: us))
  | [], _ => rfl
  | y :: ys, hNe => by
    have hyx : y ≠ x := hNe y (.head _)
    have hEqMem : memBool y (x :: us) = memBool y us := by
      dsimp only [memBool]
      simp only [hyx, ↓reduceIte]
    simp only [List.filter, hEqMem]
    cases (!memBool y us) with
    | false => exact filter_same_on_ne x us ys (fun z hz => hNe z (.tail _ hz))
    | true => exact congrArg (y :: ·) (filter_same_on_ne x us ys (fun z hz => hNe z (.tail _ hz)))

private theorem filter_eraseOne_not_mem {α : Type} [DecidableEq α]
    (a : α) (us : List α) :
    (pool : List α) → VecNodup pool →
      (eraseOne a pool).filter (fun x => !memBool x us) =
        pool.filter (fun x => !memBool x (a :: us))
  | [], _ => rfl
  | x :: xs, .cons hNotX hXs => by
    unfold eraseOne
    if hxa : x = a then
      subst hxa
      simp only [↓reduceIte]
      have hSelf : memBool x (x :: us) = true := by
        unfold memBool; simp only [↓reduceIte]
      simp only [List.filter, hSelf, Bool.not_true]
      exact filter_same_on_ne x us xs (fun y hy hEq => hNotX (hEq ▸ hy))
    else
      simp only [hxa, ↓reduceIte]
      have hStepMem : memBool x (a :: us) = memBool x us := by
        dsimp only [memBool]
        simp only [hxa, ↓reduceIte]
      simp only [List.filter, hStepMem]
      cases (!memBool x us) with
      | false => exact filter_eraseOne_not_mem a us xs hXs
      | true => exact congrArg (x :: ·) (filter_eraseOne_not_mem a us xs hXs)

private theorem filter_true_eq_self {α : Type} : (l : List α) → l.filter (fun _ => true) = l
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (filter_true_eq_self xs)

/-- Any duplicate-free `used` sublist of a duplicate-free `pool` extends constructively to a
permutation `ListPerm pool (used ++ complement)`. -/
private theorem perm_used_append_complement {α : Type} [DecidableEq α] :
    (used pool : List α) →
    VecNodup used →
    VecNodup pool →
    (∀ x, x ∈ used → x ∈ pool) →
    ListPerm pool (used ++ pool.filter (fun x => !memBool x used))
  | [], pool, _, _, _ => by
    rw [List.nil_append]
    have hEq : pool.filter (fun x => !memBool x ([] : List α)) = pool :=
      filter_true_eq_self pool
    rw [hEq]
    exact ListPerm.refl pool
  | a :: us, pool, .cons hNotInUs hUsNodup, hPoolNodup, hSub => by
    have haInPool : a ∈ pool := hSub a (.head _)
    have hStep1 : ListPerm pool (a :: eraseOne a pool) := perm_extract_one a pool haInPool
    have hEraseNodup : VecNodup (eraseOne a pool) := by
      have hBoth : VecNodup (a :: eraseOne a pool) := hStep1.nodup hPoolNodup
      cases hBoth with
      | cons _ hTl => exact hTl
    have hSubRest : ∀ x, x ∈ us → x ∈ eraseOne a pool := by
      intro x hxUs
      have hxa : x ≠ a := fun e => hNotInUs (e ▸ hxUs)
      exact mem_eraseOne_of_ne hxa (hSub x (.tail _ hxUs))
    have hStep2 : ListPerm (eraseOne a pool)
        (us ++ (eraseOne a pool).filter (fun x => !memBool x us)) :=
      perm_used_append_complement us (eraseOne a pool) hUsNodup hEraseNodup hSubRest
    rw [filter_eraseOne_not_mem a us pool hPoolNodup] at hStep2
    exact .trans hStep1 (.cons a hStep2)

/-- Finite sum $\sum_{i \in \mathrm{Fin}\;w} f(i)$ over `CommRingModel R`. -/
@[expose] def finSum {R : Type u} (C : CommRingModel R) : {w : Nat} → (Fin w → R) → R
  | 0, _ => C.zero
  | _ + 1, f => C.add (headFin f) (finSum C (tailFin f))

/-- Use the original callback at each index, retaining the right-associated sum. -/
@[expose, inline] def finSumFast {R : Type u} (C : CommRingModel R) {w : Nat} (f : Fin w → R) : R :=
  Fin.foldr w (fun i acc => C.add (f i) acc) C.zero

@[csimp] theorem finSum_csimp : @finSum = @finSumFast := by
  funext R C w f
  unfold finSumFast
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [finSum, Fin.foldr_succ]
    exact congrArg (C.add (headFin f)) (ih (tailFin f))

theorem finSum_add {R : Type u} (C : CommRingModel R) :
    {w : Nat} → (f g : Fin w → R) →
      finSum C (fun i => C.add (f i) (g i)) = C.add (finSum C f) (finSum C g)
  | 0, _, _ => (C.add_zero C.zero).symm
  | _ + 1, f, g => by
    unfold finSum
    have hTail : tailFin (fun i => C.add (f i) (g i)) =
        fun j => C.add (tailFin f j) (tailFin g j) := rfl
    rw [hTail, finSum_add C (tailFin f) (tailFin g)]
    exact C.add_four_interchange _ _ _ _

theorem mul_finSum {R : Type u} (C : CommRingModel R) (c : R) :
    {w : Nat} → (f : Fin w → R) →
      C.mul c (finSum C f) = finSum C (fun i => C.mul c (f i))
  | 0, _ => C.mul_zero c
  | _ + 1, f => by
    unfold finSum
    rw [C.left_distrib, mul_finSum C c (tailFin f)]
    rfl

/-- Dot product $u^\top v$ of width-`w` vectors. -/
@[expose] def vecDot {R : Type u} {w : Nat} (C : CommRingModel R) (u v : Fin w → R) : R :=
  finSum C (fun i => C.mul (u i) (v i))

/-- Row-vector times $w \times w$ matrix multiplication $(u^\top A)_j = \sum_i u_i A_{i,j}$. -/
@[expose] def vecMat {R : Type u} {w : Nat} (C : CommRingModel R)
    (u : Fin w → R) (A : Fin w → Fin w → R) : Fin w → R :=
  fun j => finSum C (fun i => C.mul (u i) (A i j))

theorem vecDot_add_left {R : Type u} {w : Nat} (C : CommRingModel R) (u₁ u₂ v : Fin w → R) :
    vecDot C (fun i => C.add (u₁ i) (u₂ i)) v = C.add (vecDot C u₁ v) (vecDot C u₂ v) := by
  unfold vecDot
  have h : (fun i => C.mul (C.add (u₁ i) (u₂ i)) (v i)) =
      (fun i => C.add (C.mul (u₁ i) (v i)) (C.mul (u₂ i) (v i))) := by
    funext i
    exact C.right_distrib (u₁ i) (u₂ i) (v i)
  rw [h]
  exact finSum_add C _ _

theorem vecDot_scale_left {R : Type u} {w : Nat} (C : CommRingModel R)
    (c : R) (u v : Fin w → R) :
    vecDot C (fun i => C.mul c (u i)) v = C.mul c (vecDot C u v) := by
  unfold vecDot
  rw [mul_finSum C c]
  refine congrArg (finSum C) ?_
  funext i
  exact C.mul_assoc c (u i) (v i)

theorem vecMat_add_left {R : Type u} {w : Nat} (C : CommRingModel R)
    (u₁ u₂ : Fin w → R) (A : Fin w → Fin w → R) :
    vecMat C (fun i => C.add (u₁ i) (u₂ i)) A =
      fun j => C.add (vecMat C u₁ A j) (vecMat C u₂ A j) := by
  funext j
  unfold vecMat
  have h : (fun i => C.mul (C.add (u₁ i) (u₂ i)) (A i j)) =
      (fun i => C.add (C.mul (u₁ i) (A i j)) (C.mul (u₂ i) (A i j))) := by
    funext i
    exact C.right_distrib (u₁ i) (u₂ i) (A i j)
  rw [h]
  exact finSum_add C _ _

theorem vecMat_scale_left {R : Type u} {w : Nat} (C : CommRingModel R)
    (c : R) (u : Fin w → R) (A : Fin w → Fin w → R) :
    vecMat C (fun i => C.mul c (u i)) A = fun j => C.mul c (vecMat C u A j) := by
  funext j
  unfold vecMat
  rw [mul_finSum C c]
  refine congrArg (finSum C) ?_
  funext i
  exact C.mul_assoc c (u i) (A i j)

/-! ## 3. Read-Once Scheduled `MBP`s & The General Multilinear Extension Theorem -/

/-- One scheduled matrix layer of a width-`w` Read-Once MBP over `n` Boolean coordinates:
- `unary idx mat`: reads single variable `z[idx]` (`1` coordinate);
- `pair idx₁ idx₂ mat`: reads chosen pair `(z[idx₁], z[idx₂])` (`2` coordinates, e.g. pairing
  `(x_t, y_{t+s})` in a shifted stride without buffering `s` bits in state!). -/
inductive Layer (R : Type u) (n w : Nat) where
  | unary (idx : Fin n) (mat : Bool → Fin w → Fin w → R)
  | pair  (idx₁ idx₂ : Fin n) (mat : Bool → Bool → Fin w → Fin w → R)

namespace Layer

/-- Coordinates read by a single layer. -/
@[expose] def vars {R : Type u} {n w : Nat} : Layer R n w → List (Fin n)
  | .unary idx _      => [idx]
  | .pair idx₁ idx₂ _ => [idx₁, idx₂]

end Layer

/-- Flatten the ordered variable schedule read across a list of `Layer`s. -/
@[expose] def layersVars {R : Type u} {n w : Nat} : List (Layer R n w) → List (Fin n)
  | [] => []
  | l :: ls => l.vars ++ layersVars ls

/-- Width-`w` Read-Once Scheduled Matrix Branching Program over `n` Boolean variables (`Fin n → Bool`). -/
structure MBP (R : Type u) (n w : Nat) where
  u      : Fin w → R
  layers : List (Layer R n w)
  v      : Fin w → R

namespace MBP

/-- Read-once well-formedness: every input coordinate `i : Fin n` is read **at most once** across
all layers (`VecNodup (layersVars M.layers)`). -/
@[expose] def IsReadOnce {R : Type u} {n w : Nat} (M : MBP R n w) : Prop :=
  VecNodup (layersVars M.layers)

end MBP

/-- Left-to-right Boolean row-vector evolution along a scheduled `Layer` list. -/
@[expose] def evalLayersBool {R : Type u} {n w : Nat} (C : CommRingModel R)
    (u : Fin w → R) : List (Layer R n w) → (Fin n → Bool) → Fin w → R
  | [], _ => u
  | .unary idx mat :: rest, x =>
    evalLayersBool C (vecMat C u (mat (x idx))) rest x
  | .pair idx₁ idx₂ mat :: rest, x =>
    evalLayersBool C (vecMat C u (mat (x idx₁) (x idx₂))) rest x

/-- Boolean evaluation $f_M(x) = u^\top (\prod_{\ell \in M.\text{layers}} M_\ell(x)) v$ over `Fin n → Bool`. -/
@[expose] def evalBool {R : Type u} {n w : Nat} (C : CommRingModel R)
    (M : MBP R n w) (x : Fin n → Bool) : R :=
  vecDot C (evalLayersBool C M.u M.layers x) M.v

/-- Binary relation Boolean evaluation on $k$-bit index pairs `(x, y)` (`n = k + k`). -/
@[expose] def evalBool2 {R : Type u} {k w : Nat} (C : CommRingModel R)
    (M : MBP R (k + k) w) (x y : Fin k → Bool) : R :=
  evalBool C M (packPairVec x y)

/-- Interpolated unary $w \times w$ transition matrix $\sum_{\alpha \in \{0,1\}} \mathrm{eq}_1(z_i, \alpha) M^{(\alpha)}$. -/
@[expose] def interpUnaryMat {R : Type u} {w : Nat} (C : CommRingModel R)
    (mat : Bool → Fin w → Fin w → R) (zi : R) : Fin w → Fin w → R :=
  fun r c =>
    C.add (C.mul (C.eq1 zi false) (mat false r c))
          (C.mul (C.eq1 zi true) (mat true r c))

/-- Interpolated binary $w \times w$ transition matrix
$\sum_{\alpha, \beta \in \{0,1\}} \mathrm{eq}_1(z_i, \alpha)\,\mathrm{eq}_1(z_j, \beta)\,M^{(\alpha, \beta)}$. -/
@[expose] def interpPairMat {R : Type u} {w : Nat} (C : CommRingModel R)
    (mat : Bool → Bool → Fin w → Fin w → R) (zi zj : R) : Fin w → Fin w → R :=
  fun r c =>
    C.sumBool2 fun α β =>
      C.mul (C.mul (C.eq1 zi α) (C.eq1 zj β)) (mat α β r c)

/-- Fast $O(|L| \cdot w^2)$ interpolated row-vector contraction along a scheduled `Layer` list. -/
@[expose] def evalLayersMleFast {R : Type u} {n w : Nat} (C : CommRingModel R)
    (u : Fin w → R) : List (Layer R n w) → (Fin n → R) → Fin w → R
  | [], _ => u
  | .unary idx mat :: rest, z =>
    evalLayersMleFast C (vecMat C u (interpUnaryMat C mat (z idx))) rest z
  | .pair idx₁ idx₂ mat :: rest, z =>
    evalLayersMleFast C (vecMat C u (interpPairMat C mat (z idx₁) (z idx₂))) rest z

/-- Fast $O(|L| \cdot w^2)$ matrix-chain MLE evaluator for Read-Once Scheduled MBPs. -/
@[expose] def evalMleFast {R : Type u} {n w : Nat} (C : CommRingModel R)
    (M : MBP R n w) (z : Fin n → R) : R :=
  vecDot C (evalLayersMleFast C M.u M.layers z) M.v

section ArrayKernel
variable {R : Type u} {n w : Nat} (C : CommRingModel R)

/-- One multiplication per linear interpolation over any commutative ring. -/
@[inline, expose] def blend (t x y : R) : R :=
  C.add x (C.mul t (C.ringSub y x))

private theorem blend_eq (t x y : R) :
    blend C t x y = C.add (C.mul (C.eq1 t false) x) (C.mul (C.eq1 t true) y) := by
  simp only [blend, Aurora.Prelude.CommRingModel.ringSub, Aurora.Prelude.CommRingModel.eq1, C.left_distrib,
    C.right_distrib, C.one_mul, C.ringMul_neg_left, C.ringMul_neg_right, C.add_assoc]
  rw [C.add_comm (C.mul t y)]

/-- A pair takes three blends per matrix entry. Pass the matrix to a
continuation so Lean does not eta-expand this definition and repeat the
challenge lookups and layer dispatch inside each dot product. -/
@[inline, expose] def withLayerMatrix {α : Type u} (z : Fin n → R)
    (l : Layer R n w) (use : (Fin w → Fin w → R) → α) : α :=
  match l with
  | .unary i m =>
    let t := z i
    use fun a b => blend C t (m false a b) (m true a b)
  | .pair i j m =>
    let t := z i
    let s := z j
    use fun a b => blend C t (blend C s (m false false a b) (m false true a b))
      (blend C s (m true false a b) (m true true a b))

@[expose] def layerMatrix (z : Fin n → R) (l : Layer R n w) : Fin w → Fin w → R :=
  withLayerMatrix C z l id

theorem withLayerMatrix_eq {α : Type u} (z : Fin n → R)
    (l : Layer R n w) (use : (Fin w → Fin w → R) → α) :
    withLayerMatrix C z l use = use (layerMatrix C z l) := by
  cases l <;> rfl

private theorem unary_eq (z : Fin n → R) (i : Fin n) (m : Bool → Fin w → Fin w → R) :
    layerMatrix C z (.unary i m) = interpUnaryMat C m (z i) := by
  funext a b
  exact blend_eq C _ _ _

private theorem pair_eq (z : Fin n → R) (i j : Fin n)
    (m : Bool → Bool → Fin w → Fin w → R) :
    layerMatrix C z (.pair i j m) = interpPairMat C m (z i) (z j) := by
  funext a b
  simp only [layerMatrix, withLayerMatrix, id, blend_eq, interpPairMat, Aurora.Prelude.CommRingModel.sumBool2,
    C.left_distrib, C.mul_assoc]

/-- Fold one column. The diagnostic evaluator changes the accumulator to
record products as they are consumed. The fast path stores only the sum. -/
@[inline, expose] def dotFold {α : Type u} (u v : Fin w → R) (push : R → α → α) (acc : α) : α :=
  Fin.foldr w (fun i s => push (C.mul (u i) (v i)) s) acc

@[inline, expose] def scratchDot (u v : Fin w → R) : R :=
  dotFold C u v C.add C.zero

theorem scratchDot_eq (u v : Fin w → R) : scratchDot C u v = vecDot C u v := by
  induction w with
  | zero => rfl
  | succ w ih =>
    unfold scratchDot dotFold
    rw [Fin.foldr_succ]
    exact congrArg (C.add (C.mul (headFin u) (headFin v))) (ih (tailFin u) (tailFin v))

@[inline, expose] def arrayRow (u : Array R) (i : Fin w) : R := u.getD i.val C.zero

theorem arrayRow_ofFn (u : Fin w → R) : (arrayRow C (Array.ofFn u) : Fin w → R) = u := by
  funext i
  simp [arrayRow, Array.getD]

/-- Dense contraction with a rectangular matrix. The input row is zero extended
if short. In an MBP the row length is always exactly the input width. -/
@[inline, expose] def vecMatArray {w₁ w₂ : Nat} (v : Array R)
    (M : Fin w₁ → Fin w₂ → R) : Array R :=
  Array.ofFn fun j => scratchDot C (arrayRow C v) (fun i => M i j)

theorem vecMatArray_eq_vecMat (u : Fin w → R) (M : Fin w → Fin w → R) :
    vecMatArray C (Array.ofFn u) M = Array.ofFn (vecMat C u M) := by
  unfold vecMatArray
  rw [arrayRow_ofFn]
  exact congrArg Array.ofFn (funext fun j => scratchDot_eq C u (fun i => M i j))

@[expose] def evalLayersMleArray (z : Fin n → R) :
    List (Layer R n w) → Array R → Array R
  | [], u => u
  | l :: ls, u => evalLayersMleArray z ls (withLayerMatrix C z l (vecMatArray C u))

theorem evalLayersMleArray_eq (z : Fin n → R) (ls : List (Layer R n w)) (u : Fin w → R) :
    evalLayersMleArray C z ls (Array.ofFn u) = Array.ofFn (evalLayersMleFast C u ls z) := by
  induction ls generalizing u with
  | nil => rfl
  | cons l ls ih =>
    rw [evalLayersMleArray, withLayerMatrix_eq, vecMatArray_eq_vecMat, ih]
    cases l with
    | unary i m => rw [unary_eq, evalLayersMleFast]
    | pair i j m => rw [pair_eq, evalLayersMleFast]

@[expose] def evalMleFastArray (M : MBP R n w) (z : Fin n → R) : R :=
  let row := evalLayersMleArray C z M.layers (Array.ofFn M.u)
  scratchDot C (arrayRow C row) M.v

/-- The implementation refines the interpolation semantics even on repeated indices. -/
theorem evalMleFastArray_eq_evalMleFast (M : MBP R n w) (z : Fin n → R) :
    evalMleFastArray C M z = evalMleFast C M z := by
  simp only [evalMleFastArray, evalLayersMleArray_eq, arrayRow_ofFn, scratchDot_eq, evalMleFast]

end ArrayKernel

/-- Register before compiling the binary entry point so direct imports of
this module and all downstream callers use materialized contraction. -/
@[csimp] theorem evalMleFast_csimp : @evalMleFast = @evalMleFastArray := by
  funext R n w C M z
  exact (evalMleFastArray_eq_evalMleFast C M z).symm

/-- Fast $O(|L| \cdot w^2)$ binary MLE evaluator on `(r, s) : (Fin k → R) × (Fin k → R)`. -/
@[expose] def evalMleFast2 {R : Type u} {k w : Nat} (C : CommRingModel R)
    (M : MBP R (k + k) w) (r s : Fin k → R) : R :=
  evalMleFast C M (packPairVec r s)

/-- Sub-cube multilinear sum over an ordered list of active coordinates `vars : List (Fin n)`. -/
@[expose] def subCubeMle {R : Type u} {n : Nat} (C : CommRingModel R) :
    List (Fin n) → ((Fin n → Bool) → R) → (Fin n → R) → (Fin n → Bool) → R
  | [], f, _, base => f base
  | i :: rest, f, z, base =>
    C.add
      (C.mul (C.eq1 (z i) false) (subCubeMle C rest f z (setFin base i false)))
      (C.mul (C.eq1 (z i) true) (subCubeMle C rest f z (setFin base i true)))

/-- Multilinear extension $\widetilde{f}(z) = \sum_{x \in \{0,1\}^n} \mathrm{eq}(z, x)\,f(x)$ over `Fin n → R`. -/
@[expose] def mle {R : Type u} {n : Nat} (C : CommRingModel R)
    (f : (Fin n → Bool) → R) (z : Fin n → R) : R :=
  subCubeMle C (finRange n) f z (fun _ => false)

/-- Multilinear equality basis $\mathrm{eq}(r, x) = \prod_{t=0}^{k-1} \mathrm{eq}_1(r_t, x_t)$ for explicit hypercube check. -/
@[expose] def eqBasis {R : Type u} (C : CommRingModel R) :
    {n : Nat} → (Fin n → R) → (Fin n → Bool) → R
  | 0, _, _ => C.one
  | _ + 1, r, x => C.mul (C.eq1 (headFin r) (headFin x)) (eqBasis C (tailFin r) (tailFin x))

/-- Exhaustive sum $\sum_{x, y \in \{0,1\}^k} g(x, y)$ over `{0,1}^{2k}`. -/
@[expose] def cubeSum2 {R : Type u} (C : CommRingModel R) :
    {k : Nat} → ((Fin k → Bool) → (Fin k → Bool) → R) → R
  | 0, g => g emptyFinVec emptyFinVec
  | _ + 1, g =>
    C.sumBool2 fun α β =>
      cubeSum2 C fun xTail yTail => g (consFin α xTail) (consFin β yTail)

/-- Binary multilinear extension $\widetilde{f}(r, s)$ over `(Fin k → R) × (Fin k → R)`. -/
@[expose] def mle2 {R : Type u} {k : Nat} (C : CommRingModel R)
    (f : (Fin k → Bool) → (Fin k → Bool) → R) (r s : Fin k → R) : R :=
  mle C (fun xy : Fin (k + k) → Bool => f (fun t => xy (leftCoord t)) (fun t => xy (rightCoord t)))
    (packPairVec r s)

/-! ### 3.1 Algebraic Properties of `subCubeMle` & `mle` -/

private theorem subCubeMle_congr_outside {R : Type u} {n : Nat} (C : CommRingModel R) :
    (vars : List (Fin n)) → (f : (Fin n → Bool) → R) → (z : Fin n → R) →
    (b₁ b₂ : Fin n → Bool) →
    (∀ j : Fin n, j ∉ vars → b₁ j = b₂ j) →
    subCubeMle C vars f z b₁ = subCubeMle C vars f z b₂
  | [], f, _, b₁, b₂, hOut => by
    have hEq : b₁ = b₂ := by
      funext j
      exact hOut j (fun hm => by cases hm)
    rw [hEq]
  | i :: rest, f, z, b₁, b₂, hOut => by
    dsimp only [subCubeMle]
    have hRec : ∀ α : Bool,
        subCubeMle C rest f z (setFin b₁ i α) = subCubeMle C rest f z (setFin b₂ i α) := by
      intro α
      apply subCubeMle_congr_outside C rest f z
      intro j hjNot
      unfold setFin
      if hji : j = i then
        simp only [hji, ↓reduceIte]
      else
        simp only [hji, ↓reduceIte]
        exact hOut j (fun hMem => by
          cases List.mem_cons.mp hMem with
          | inl hEq => exact hji hEq
          | inr hTl => exact hjNot hTl)
    rw [hRec false, hRec true]

private theorem subCubeMle_on_bool {R : Type u} {n : Nat} (C : CommRingModel R) :
    (vars : List (Fin n)) → (f : (Fin n → Bool) → R) → (x base : Fin n → Bool) →
    (∀ j : Fin n, j ∉ vars → base j = x j) →
    subCubeMle C vars f (C.ofBoolVec x) base = f x
  | [], f, x, base, hAgree => by
    have hEq : base = x := by
      funext j
      exact hAgree j (fun hm => by cases hm)
    rw [hEq]
    rfl
  | i :: rest, f, x, base, hAgree => by
    dsimp only [subCubeMle, CommRingModel.ofBoolVec]
    rw [C.eq1_ofBool (x i) false, C.eq1_ofBool (x i) true]
    cases hxi : x i with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, C.one_mul, C.zero_mul, C.add_zero]
      apply subCubeMle_on_bool C rest f x (setFin base i false)
      intro j hjNot
      unfold setFin
      if hji : j = i then
        subst hji
        simp only [↓reduceIte, hxi]
      else
        simp only [hji, ↓reduceIte]
        exact hAgree j (fun hm => by
          cases List.mem_cons.mp hm with
          | inl hEq => exact hji hEq
          | inr hTl => exact hjNot hTl)
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte, C.one_mul, C.zero_mul, C.zero_add]
      apply subCubeMle_on_bool C rest f x (setFin base i true)
      intro j hjNot
      unfold setFin
      if hji : j = i then
        subst hji
        simp only [↓reduceIte, hxi]
      else
        simp only [hji, ↓reduceIte]
        exact hAgree j (fun hm => by
          cases List.mem_cons.mp hm with
          | inl hEq => exact hji hEq
          | inr hTl => exact hjNot hTl)

/-- `mle C f` agrees identically with `f` at every Boolean vertex `x ∈ {0,1}^n`. -/
theorem mle_agrees_on_bool {R : Type u} {n : Nat} (C : CommRingModel R)
    (f : (Fin n → Bool) → R) (x : Fin n → Bool) :
    mle C f (C.ofBoolVec x) = f x :=
  subCubeMle_on_bool C (finRange n) f x (fun _ => false)
    (fun j hNot => absurd (mem_finRange j) hNot)

/-- `mle2 C f` agrees identically with `f` at every Boolean vertex pair `(x, y) ∈ {0,1}^k × {0,1}^k`. -/
theorem mle2_agrees_on_bool {R : Type u} {k : Nat} (C : CommRingModel R)
    (f : (Fin k → Bool) → (Fin k → Bool) → R) (x y : Fin k → Bool) :
    mle2 C f (C.ofBoolVec x) (C.ofBoolVec y) = f x y := by
  unfold mle2
  have hPack : packPairVec (C.ofBoolVec x) (C.ofBoolVec y) = C.ofBoolVec (packPairVec x y) := by
    funext ⟨i, hi⟩
    unfold packPairVec CommRingModel.ofBoolVec
    if hlt : i < k then
      simp only [hlt, ↓reduceDIte]
    else
      simp only [hlt, ↓reduceDIte]
  rw [hPack, mle_agrees_on_bool]
  have hx : (fun t => packPairVec x y (leftCoord t)) = x := by
    funext t; exact packPairVec_left x y t
  have hy : (fun t => packPairVec x y (rightCoord t)) = y := by
    funext t; exact packPairVec_right x y t
  rw [hx, hy]

private theorem subCubeMle_add {R : Type u} {n : Nat} (C : CommRingModel R) :
    (vars : List (Fin n)) → (f₁ f₂ : (Fin n → Bool) → R) →
    (z : Fin n → R) → (base : Fin n → Bool) →
      subCubeMle C vars (fun x => C.add (f₁ x) (f₂ x)) z base =
        C.add (subCubeMle C vars f₁ z base) (subCubeMle C vars f₂ z base)
  | [], _, _, _, _ => rfl
  | i :: rest, f₁, f₂, z, base => by
    dsimp only [subCubeMle]
    rw [subCubeMle_add C rest f₁ f₂ z (setFin base i false),
        subCubeMle_add C rest f₁ f₂ z (setFin base i true),
        C.left_distrib, C.left_distrib]
    exact C.add_four_interchange _ _ _ _

private theorem subCubeMle_scale {R : Type u} {n : Nat} (C : CommRingModel R) (c : R) :
    (vars : List (Fin n)) → (f : (Fin n → Bool) → R) →
    (z : Fin n → R) → (base : Fin n → Bool) →
      subCubeMle C vars (fun x => C.mul c (f x)) z base =
        C.mul c (subCubeMle C vars f z base)
  | [], _, _, _ => rfl
  | i :: rest, f, z, base => by
    dsimp only [subCubeMle]
    rw [subCubeMle_scale C c rest f z (setFin base i false),
        subCubeMle_scale C c rest f z (setFin base i true),
        C.left_distrib]
    have hSwap : ∀ w s : R, C.mul w (C.mul c s) = C.mul c (C.mul w s) := by
      intro w s
      rw [← C.mul_assoc w c s, C.mul_comm w c, C.mul_assoc c w s]
    rw [hSwap (C.eq1 (z i) false), hSwap (C.eq1 (z i) true)]

private theorem subCubeMle_append {R : Type u} {n : Nat} (C : CommRingModel R) :
    (l₁ l₂ : List (Fin n)) → (f : (Fin n → Bool) → R) →
    (z : Fin n → R) → (base : Fin n → Bool) →
      subCubeMle C (l₁ ++ l₂) f z base =
        subCubeMle C l₁ (fun b => subCubeMle C l₂ f z b) z base
  | [], _, _, _, _ => rfl
  | i :: rest, l₂, f, z, base => by
    dsimp only [List.cons_append, subCubeMle]
    rw [subCubeMle_append C rest l₂ f z (setFin base i false),
        subCubeMle_append C rest l₂ f z (setFin base i true)]

private theorem subCubeMle_swap {R : Type u} {n : Nat} (C : CommRingModel R)
    {i j : Fin n} (hij : i ≠ j) (rest : List (Fin n))
    (f : (Fin n → Bool) → R) (z : Fin n → R) (base : Fin n → Bool) :
    subCubeMle C (i :: j :: rest) f z base =
      subCubeMle C (j :: i :: rest) f z base := by
  dsimp only [subCubeMle]
  rw [C.left_distrib, C.left_distrib, C.left_distrib, C.left_distrib]
  rw [setFin_comm base false false hij,
      setFin_comm base false true hij,
      setFin_comm base true false hij,
      setFin_comm base true true hij]
  have hMul : ∀ (α β : Bool) (s : R),
      C.mul (C.eq1 (z i) α) (C.mul (C.eq1 (z j) β) s) =
        C.mul (C.eq1 (z j) β) (C.mul (C.eq1 (z i) α) s) := by
    intro α β s
    rw [← C.mul_assoc, C.mul_comm (C.eq1 (z i) α) (C.eq1 (z j) β), C.mul_assoc]
  rw [hMul false false, hMul false true, hMul true false, hMul true true]
  exact C.add_four_interchange _ _ _ _

private theorem subCubeMle_perm {R : Type u} {n : Nat} (C : CommRingModel R)
    {l₁ l₂ : List (Fin n)} (hp : ListPerm l₁ l₂) (hNodup : VecNodup l₁)
    (f : (Fin n → Bool) → R) (z : Fin n → R) (base : Fin n → Bool) :
    subCubeMle C l₁ f z base = subCubeMle C l₂ f z base := by
  induction hp generalizing base with
  | nil => rfl
  | cons i _ ih =>
    cases hNodup with
    | cons _ hTl =>
      dsimp only [subCubeMle]
      rw [ih hTl (setFin base i false), ih hTl (setFin base i true)]
  | swap i j rest =>
    cases hNodup with
    | cons hNotI _ =>
      have hij : i ≠ j := fun e => hNotI (e ▸ .head _)
      exact subCubeMle_swap C hij rest f z base
  | trans h₁ _ ih₁ ih₂ =>
    exact (ih₁ hNodup base).trans (ih₂ (h₁.nodup hNodup) base)

private theorem subCubeMle_unused {R : Type u} {n : Nat} (C : CommRingModel R)
    (used : List (Fin n)) (f : (Fin n → Bool) → R)
    (hDep : ∀ x₁ x₂ : Fin n → Bool, (∀ q, q ∈ used → x₁ q = x₂ q) → f x₁ = f x₂) :
    (unused : List (Fin n)) →
    (∀ u, u ∈ unused → u ∉ used) →
    (z : Fin n → R) → (base : Fin n → Bool) →
      subCubeMle C unused f z base = f base
  | [], _, _, base => rfl
  | u :: us, hDisj, z, base => by
    have huNotUsed : u ∉ used := hDisj u (.head _)
    have hUsDisj : ∀ w, w ∈ us → w ∉ used := fun w hw => hDisj w (.tail _ hw)
    dsimp only [subCubeMle]
    rw [subCubeMle_unused C used f hDep us hUsDisj z (setFin base u false),
        subCubeMle_unused C used f hDep us hUsDisj z (setFin base u true)]
    have hF0 : f (setFin base u false) = f base :=
      hDep _ _ (fun q hq => setFin_ne base false (fun e => huNotUsed (e ▸ hq)))
    have hF1 : f (setFin base u true) = f base :=
      hDep _ _ (fun q hq => setFin_ne base true (fun e => huNotUsed (e ▸ hq)))
    rw [hF0, hF1, ← C.right_distrib, C.eq1_sum_bool (z u), C.one_mul]

/-! ### 3.2 Proof of the Scheduled Read-Once MBP MLE Theorem (`mbp_evalMleFast_eq_mle`) -/

private theorem evalLayersBool_dependsOnlyOn {R : Type u} {n w : Nat} (C : CommRingModel R) :
    (layers : List (Layer R n w)) → (u : Fin w → R) → (x₁ x₂ : Fin n → Bool) →
    (∀ q, q ∈ layersVars layers → x₁ q = x₂ q) →
      evalLayersBool C u layers x₁ = evalLayersBool C u layers x₂
  | [], _, _, _, _ => rfl
  | .unary idx mat :: rest, u, x₁, x₂, hAgree => by
    dsimp only [evalLayersBool]
    have hIdx : x₁ idx = x₂ idx := hAgree idx (.head _)
    rw [hIdx]
    exact evalLayersBool_dependsOnlyOn C rest _ x₁ x₂
      (fun q hq => hAgree q (.tail _ hq))
  | .pair idx₁ idx₂ mat :: rest, u, x₁, x₂, hAgree => by
    dsimp only [evalLayersBool]
    have h1 : x₁ idx₁ = x₂ idx₁ := hAgree idx₁ (.head _)
    have h2 : x₁ idx₂ = x₂ idx₂ := hAgree idx₂ (.tail _ (.head _))
    rw [h1, h2]
    exact evalLayersBool_dependsOnlyOn C rest _ x₁ x₂
      (fun q hq => hAgree q (.tail _ (.tail _ hq)))

private theorem evalLayersBool_add_u {R : Type u} {n w : Nat} (C : CommRingModel R) :
    (layers : List (Layer R n w)) → (u₁ u₂ : Fin w → R) → (v : Fin w → R) → (x : Fin n → Bool) →
      vecDot C (evalLayersBool C (fun i => C.add (u₁ i) (u₂ i)) layers x) v =
        C.add (vecDot C (evalLayersBool C u₁ layers x) v)
              (vecDot C (evalLayersBool C u₂ layers x) v)
  | [], u₁, u₂, v, _ => vecDot_add_left C u₁ u₂ v
  | .unary idx mat :: rest, u₁, u₂, v, x => by
    dsimp only [evalLayersBool]
    rw [vecMat_add_left C u₁ u₂]
    exact evalLayersBool_add_u C rest _ _ v x
  | .pair idx₁ idx₂ mat :: rest, u₁, u₂, v, x => by
    dsimp only [evalLayersBool]
    rw [vecMat_add_left C u₁ u₂]
    exact evalLayersBool_add_u C rest _ _ v x

private theorem evalLayersBool_scale_u {R : Type u} {n w : Nat} (C : CommRingModel R) (c : R) :
    (layers : List (Layer R n w)) → (u : Fin w → R) → (v : Fin w → R) → (x : Fin n → Bool) →
      vecDot C (evalLayersBool C (fun i => C.mul c (u i)) layers x) v =
        C.mul c (vecDot C (evalLayersBool C u layers x) v)
  | [], u, v, _ => vecDot_scale_left C c u v
  | .unary idx mat :: rest, u, v, x => by
    dsimp only [evalLayersBool]
    rw [vecMat_scale_left C c u]
    exact evalLayersBool_scale_u C c rest _ v x
  | .pair idx₁ idx₂ mat :: rest, u, v, x => by
    dsimp only [evalLayersBool]
    rw [vecMat_scale_left C c u]
    exact evalLayersBool_scale_u C c rest _ v x

private theorem vecMat_interpUnaryMat {R : Type u} {w : Nat} (C : CommRingModel R)
    (u : Fin w → R) (mat : Bool → Fin w → Fin w → R) (zi : R) :
    vecMat C u (interpUnaryMat C mat zi) =
      fun j => C.add (C.mul (C.eq1 zi false) (vecMat C u (mat false) j))
                     (C.mul (C.eq1 zi true) (vecMat C u (mat true) j)) := by
  funext j
  unfold vecMat interpUnaryMat
  have h : (fun i => C.mul (u i) (C.add (C.mul (C.eq1 zi false) (mat false i j))
                                        (C.mul (C.eq1 zi true) (mat true i j)))) =
      (fun i => C.add (C.mul (C.eq1 zi false) (C.mul (u i) (mat false i j)))
                      (C.mul (C.eq1 zi true) (C.mul (u i) (mat true i j)))) := by
    funext i
    rw [C.left_distrib,
        ← C.mul_assoc (u i) (C.eq1 zi false), C.mul_comm (u i) (C.eq1 zi false), C.mul_assoc,
        ← C.mul_assoc (u i) (C.eq1 zi true), C.mul_comm (u i) (C.eq1 zi true), C.mul_assoc]
  rw [h, finSum_add C, ← mul_finSum C, ← mul_finSum C]

private theorem vecMat_interpPairMat {R : Type u} {w : Nat} (C : CommRingModel R)
    (u : Fin w → R) (mat : Bool → Bool → Fin w → Fin w → R) (zi zj : R) :
    vecMat C u (interpPairMat C mat zi zj) =
      fun c => C.sumBool2 fun α β =>
        C.mul (C.mul (C.eq1 zi α) (C.eq1 zj β)) (vecMat C u (mat α β) c) := by
  funext c
  unfold vecMat interpPairMat
  have hDist :
      (fun r => C.mul (u r) (C.sumBool2 fun α β =>
        C.mul (C.mul (C.eq1 zi α) (C.eq1 zj β)) (mat α β r c))) =
      (fun r => C.sumBool2 fun α β =>
        C.mul (C.mul (C.eq1 zi α) (C.eq1 zj β)) (C.mul (u r) (mat α β r c))) := by
    funext r
    rw [C.mul_sumBool2 (u r)]
    refine congrArg C.sumBool2 ?_
    funext α β
    rw [← C.mul_assoc (u r), C.mul_comm (u r), C.mul_assoc]
  rw [hDist]
  dsimp only [CommRingModel.sumBool2]
  rw [finSum_add C, finSum_add C, finSum_add C,
      ← mul_finSum C, ← mul_finSum C, ← mul_finSum C, ← mul_finSum C]

private theorem subCubeMle_congr_fn_preserving_fixed {R : Type u} {n : Nat} (C : CommRingModel R) :
    (vars : List (Fin n)) → (fixed : List (Fin n)) →
    (∀ q, q ∈ fixed → q ∉ vars) →
    (g₁ g₂ : (Fin n → Bool) → R) →
    (z : Fin n → R) → (base : Fin n → Bool) →
    (∀ x : Fin n → Bool, (∀ q, q ∈ fixed → x q = base q) → g₁ x = g₂ x) →
      subCubeMle C vars g₁ z base = subCubeMle C vars g₂ z base
  | [], _, _, g₁, g₂, _, base, hEq =>
    hEq base (fun _ _ => rfl)
  | i :: rest, fixed, hDisj, g₁, g₂, z, base, hEq => by
    dsimp only [subCubeMle]
    have hRestDisj : ∀ q, q ∈ fixed → q ∉ rest :=
      fun q hq hIn => hDisj q hq (.tail _ hIn)
    have hBranch : ∀ α : Bool,
        subCubeMle C rest g₁ z (setFin base i α) =
          subCubeMle C rest g₂ z (setFin base i α) := by
      intro α
      apply subCubeMle_congr_fn_preserving_fixed C rest fixed hRestDisj g₁ g₂ z (setFin base i α)
      intro x hx
      apply hEq x
      intro q hq
      have hqi : q ≠ i := fun e => hDisj q hq (e ▸ .head _)
      exact (hx q hq).trans (setFin_ne base α hqi)
    rw [hBranch false, hBranch true]

private theorem subCubeMle_base_indep_aux {R : Type u} {n : Nat} (C : CommRingModel R)
    (support : List (Fin n)) (g : (Fin n → Bool) → R)
    (hDep : ∀ x₁ x₂ : Fin n → Bool, (∀ q, q ∈ support → x₁ q = x₂ q) → g x₁ = g x₂) :
    (vars : List (Fin n)) → (fixed : List (Fin n)) →
    (∀ q, q ∈ support → q ∈ fixed ∨ q ∈ vars) →
    (z : Fin n → R) → (b₁ b₂ : Fin n → Bool) →
    (∀ q, q ∈ fixed → b₁ q = b₂ q) →
      subCubeMle C vars g z b₁ = subCubeMle C vars g z b₂
  | [], fixed, hCov, _, b₁, b₂, hFix =>
    hDep b₁ b₂ (fun q hq =>
      match hCov q hq with
      | .inl hInF => hFix q hInF
      | .inr hInNil => by cases hInNil)
  | i :: rest, fixed, hCov, z, b₁, b₂, hFix => by
    dsimp only [subCubeMle]
    have hCov' : ∀ q, q ∈ support → q ∈ (i :: fixed) ∨ q ∈ rest := by
      intro q hq
      cases hCov q hq with
      | inl hF => exact .inl (.tail _ hF)
      | inr hV =>
        cases List.mem_cons.mp hV with
        | inl hqi => subst hqi; exact .inl (.head _)
        | inr hR  => exact .inr hR
    have hFix' : ∀ (α : Bool) (q : Fin n), q ∈ (i :: fixed) →
        setFin b₁ i α q = setFin b₂ i α q := by
      intro α q hq
      unfold setFin
      if hqi : q = i then
        simp only [hqi, ↓reduceIte]
      else
        simp only [hqi, ↓reduceIte]
        cases List.mem_cons.mp hq with
        | inl hEq => exact absurd hEq hqi
        | inr hInF => exact hFix q hInF
    rw [subCubeMle_base_indep_aux C support g hDep rest (i :: fixed) hCov' z
          (setFin b₁ i false) (setFin b₂ i false) (hFix' false),
        subCubeMle_base_indep_aux C support g hDep rest (i :: fixed) hCov' z
          (setFin b₁ i true) (setFin b₂ i true) (hFix' true)]

private theorem subCubeMle_base_indep {R : Type u} {n : Nat} (C : CommRingModel R)
    (vars : List (Fin n)) (g : (Fin n → Bool) → R)
    (hDep : ∀ x₁ x₂ : Fin n → Bool, (∀ q, q ∈ vars → x₁ q = x₂ q) → g x₁ = g x₂)
    (z : Fin n → R) (b₁ b₂ : Fin n → Bool) :
    subCubeMle C vars g z b₁ = subCubeMle C vars g z b₂ :=
  subCubeMle_base_indep_aux C vars g hDep vars []
    (fun _ hq => .inr hq) z b₁ b₂ (fun _ h => by cases h)

private theorem evalLayersMleFast_eq_subCubeMle {R : Type u} {n w : Nat} (C : CommRingModel R) :
    (layers : List (Layer R n w)) →
    VecNodup (layersVars layers) →
    (u v : Fin w → R) → (z : Fin n → R) → (base : Fin n → Bool) →
      vecDot C (evalLayersMleFast C u layers z) v =
        subCubeMle C (layersVars layers)
          (fun x => vecDot C (evalLayersBool C u layers x) v) z base
  | [], _, u, v, _, _ => rfl
  | .unary idx mat :: rest, hNodup, u, v, z, base => by
    cases hNodup with
    | cons hIdxNotRest hRestNodup =>
      dsimp only [evalLayersMleFast, layersVars, Layer.vars, List.singleton_append, subCubeMle]
      rw [evalLayersMleFast_eq_subCubeMle C rest hRestNodup
            (vecMat C u (interpUnaryMat C mat (z idx))) v z base]
      have hExpand : ∀ x : Fin n → Bool,
          vecDot C (evalLayersBool C (vecMat C u (interpUnaryMat C mat (z idx))) rest x) v =
            C.add
              (C.mul (C.eq1 (z idx) false) (vecDot C (evalLayersBool C (vecMat C u (mat false)) rest x) v))
              (C.mul (C.eq1 (z idx) true) (vecDot C (evalLayersBool C (vecMat C u (mat true)) rest x) v)) := by
        intro x
        rw [vecMat_interpUnaryMat C u mat (z idx),
            evalLayersBool_add_u C rest,
            evalLayersBool_scale_u C _ rest,
            evalLayersBool_scale_u C _ rest]
      rw [show (fun x => vecDot C (evalLayersBool C (vecMat C u (interpUnaryMat C mat (z idx))) rest x) v) =
            (fun x => C.add
              (C.mul (C.eq1 (z idx) false) (vecDot C (evalLayersBool C (vecMat C u (mat false)) rest x) v))
              (C.mul (C.eq1 (z idx) true) (vecDot C (evalLayersBool C (vecMat C u (mat true)) rest x) v)))
          from funext hExpand,
          subCubeMle_add C, subCubeMle_scale C, subCubeMle_scale C]
      have hSubBranch : ∀ α : Bool,
          subCubeMle C (layersVars rest)
            (fun x => vecDot C (evalLayersBool C (vecMat C u (mat α)) rest x) v) z base =
          subCubeMle C (layersVars rest)
            (fun x => vecDot C (evalLayersBool C u (.unary idx mat :: rest) x) v) z
            (setFin base idx α) := by
        intro α
        rw [subCubeMle_base_indep C (layersVars rest)
              (fun x => vecDot C (evalLayersBool C (vecMat C u (mat α)) rest x) v)
              (fun x₁ x₂ hAg => congrArg (fun r => vecDot C r v)
                (evalLayersBool_dependsOnlyOn C rest _ x₁ x₂ hAg))
              z base (setFin base idx α)]
        apply subCubeMle_congr_fn_preserving_fixed C (layersVars rest) [idx]
          (fun q hq => by
            cases List.mem_cons.mp hq with
            | inl hEq => subst hEq; exact hIdxNotRest
            | inr hNil => cases hNil)
        intro x hx
        have hxIdx : x idx = α := (hx idx (.head _)).trans (setFin_self base idx α)
        dsimp only [evalLayersBool]
        rw [hxIdx]
      rw [hSubBranch false, hSubBranch true]
  | .pair idx₁ idx₂ mat :: rest, hNodup, u, v, z, base => by
    dsimp only [layersVars, Layer.vars, List.cons_append, List.nil_append] at hNodup
    cases hNodup with
    | cons h1Not h2Nodup =>
      cases h2Nodup with
      | cons h2NotRest hRestNodup =>
        have h12 : idx₁ ≠ idx₂ := fun e => h1Not (e ▸ .head _)
        have h1NotRest : idx₁ ∉ layersVars rest := fun hm => h1Not (.tail _ hm)
        dsimp only [evalLayersMleFast, layersVars, Layer.vars, List.cons_append,
          List.nil_append, subCubeMle]
        rw [evalLayersMleFast_eq_subCubeMle C rest hRestNodup
              (vecMat C u (interpPairMat C mat (z idx₁) (z idx₂))) v z base]
        have hExpand : ∀ x : Fin n → Bool,
            vecDot C (evalLayersBool C (vecMat C u (interpPairMat C mat (z idx₁) (z idx₂))) rest x) v =
              C.sumBool2 fun α β =>
                C.mul (C.mul (C.eq1 (z idx₁) α) (C.eq1 (z idx₂) β))
                  (vecDot C (evalLayersBool C (vecMat C u (mat α β)) rest x) v) := by
          intro x
          rw [vecMat_interpPairMat C u mat (z idx₁) (z idx₂)]
          dsimp only [CommRingModel.sumBool2]
          rw [evalLayersBool_add_u C rest, evalLayersBool_add_u C rest, evalLayersBool_add_u C rest,
              evalLayersBool_scale_u C _ rest, evalLayersBool_scale_u C _ rest,
              evalLayersBool_scale_u C _ rest, evalLayersBool_scale_u C _ rest]
        rw [show (fun x => vecDot C (evalLayersBool C
                (vecMat C u (interpPairMat C mat (z idx₁) (z idx₂))) rest x) v) =
              (fun x => C.sumBool2 fun α β =>
                C.mul (C.mul (C.eq1 (z idx₁) α) (C.eq1 (z idx₂) β))
                  (vecDot C (evalLayersBool C (vecMat C u (mat α β)) rest x) v))
            from funext hExpand]
        dsimp only [CommRingModel.sumBool2]
        rw [subCubeMle_add C, subCubeMle_add C, subCubeMle_add C,
            subCubeMle_scale C, subCubeMle_scale C, subCubeMle_scale C, subCubeMle_scale C]
        have hSubBranch : ∀ α β : Bool,
            subCubeMle C (layersVars rest)
              (fun x => vecDot C (evalLayersBool C (vecMat C u (mat α β)) rest x) v) z base =
            subCubeMle C (layersVars rest)
              (fun x => vecDot C (evalLayersBool C u (.pair idx₁ idx₂ mat :: rest) x) v) z
              (setFin (setFin base idx₁ α) idx₂ β) := by
          intro α β
          rw [subCubeMle_base_indep C (layersVars rest)
                (fun x => vecDot C (evalLayersBool C (vecMat C u (mat α β)) rest x) v)
                (fun x₁ x₂ hAg => congrArg (fun r => vecDot C r v)
                  (evalLayersBool_dependsOnlyOn C rest _ x₁ x₂ hAg))
                z base (setFin (setFin base idx₁ α) idx₂ β)]
          apply subCubeMle_congr_fn_preserving_fixed C (layersVars rest) [idx₁, idx₂]
            (fun q hq => by
              cases List.mem_cons.mp hq with
              | inl hEq => subst hEq; exact h1NotRest
              | inr hTl =>
                cases List.mem_cons.mp hTl with
                | inl hEq => subst hEq; exact h2NotRest
                | inr hNil => cases hNil)
          intro x hx
          have hx1 : x idx₁ = α := by
            have h := hx idx₁ (.head _)
            rw [setFin_ne (setFin base idx₁ α) β h12, setFin_self] at h
            exact h
          have hx2 : x idx₂ = β :=
            (hx idx₂ (.tail _ (.head _))).trans (setFin_self _ idx₂ β)
          dsimp only [evalLayersBool]
          rw [hx1, hx2]
        rw [hSubBranch false false, hSubBranch false true,
            hSubBranch true false, hSubBranch true true]
        rw [C.mul_assoc (C.eq1 (z idx₁) false) (C.eq1 (z idx₂) false),
            C.mul_assoc (C.eq1 (z idx₁) false) (C.eq1 (z idx₂) true),
            C.mul_assoc (C.eq1 (z idx₁) true) (C.eq1 (z idx₂) false),
            C.mul_assoc (C.eq1 (z idx₁) true) (C.eq1 (z idx₂) true),
            ← C.left_distrib (C.eq1 (z idx₁) false),
            ← C.left_distrib (C.eq1 (z idx₁) true)]

/-- **The Read-Once Scheduled MBP Multilinear Extension Theorem (`mbp_evalMleFast_eq_mle`):**
For every commutative ring `R`, every width-`w` Scheduled MBP `M : MBP R n w` satisfying
`M.IsReadOnce`, and every evaluation point `z : Fin n → R`, the $O(|L| \cdot w^2)$ matrix-chain
contraction `evalMleFast C M z` equals the exact multilinear extension `mle C (evalBool C M) z`. -/
theorem mbp_evalMleFast_eq_mle {R : Type u} {n w : Nat} (C : CommRingModel R)
    (M : MBP R n w) (hRO : M.IsReadOnce) (z : Fin n → R) :
    evalMleFast C M z = mle C (evalBool C M) z := by
  let used := layersVars M.layers
  let unused := (finRange n).filter (fun q => !memBool q used)
  have hPerm : ListPerm (finRange n) (used ++ unused) :=
    perm_used_append_complement used (finRange n) hRO (nodup_finRange n)
      (fun q _ => mem_finRange q)
  unfold mle evalMleFast evalBool
  rw [subCubeMle_perm C hPerm (nodup_finRange n),
      subCubeMle_append C used unused]
  have hDropUnused :
      (fun b => subCubeMle C unused
        (fun x => vecDot C (evalLayersBool C M.u M.layers x) M.v) z b) =
      (fun b => vecDot C (evalLayersBool C M.u M.layers b) M.v) := by
    funext b
    apply subCubeMle_unused C used
      (fun x => vecDot C (evalLayersBool C M.u M.layers x) M.v)
      (fun x₁ x₂ hAg => congrArg (fun r => vecDot C r M.v)
        (evalLayersBool_dependsOnlyOn C M.layers M.u x₁ x₂ hAg))
      unused
    intro u hu
    have hF := (List.mem_filter.mp hu).2
    simp only [Bool.not_eq_true'] at hF
    exact (memBool_eq_false_iff u used).mp hF
  rw [hDropUnused]
  exact evalLayersMleFast_eq_subCubeMle C M.layers hRO M.u M.v z (fun _ => false)

/-- **Binary Index-Relation Corollary (`mbp_evalMleFast_eq_mle2`):**
For every read-once scheduled binary MBP `M : MBP R (k + k) w` and points `(r, s) ∈ R^k × R^k`,
`evalMleFast2 C M r s = mle2 C (evalBool2 C M) r s`. -/
theorem mbp_evalMleFast_eq_mle2 {R : Type u} {k w : Nat} (C : CommRingModel R)
    (M : MBP R (k + k) w) (hRO : M.IsReadOnce) (r s : Fin k → R) :
    evalMleFast2 C M r s = mle2 C (evalBool2 C M) r s := by
  unfold evalMleFast2 mle2 evalBool2
  rw [mbp_evalMleFast_eq_mle C M hRO (packPairVec r s)]
  refine congrArg (fun fn => mle C fn (packPairVec r s)) ?_
  funext xy
  refine congrArg (evalBool C M) ?_
  funext ⟨i, hi⟩
  unfold packPairVec leftCoord rightCoord
  if hlt : i < k then
    simp only [hlt, ↓reduceDIte]
  else
    simp only [hlt, ↓reduceDIte]
    have hge : k ≤ i := Nat.le_of_not_lt hlt
    have hAdd : k + (i - k) = i := by
      rw [Nat.add_comm]
      exact Nat.sub_add_cancel hge
    exact congrArg xy (Fin.ext hAdd.symm)

/-! ## 4. Canonical Minimal-Width Read-Once Scheduled MBPs -/

/-- LSB-first binary valuation $\mathrm{toNatBits}(x) = \sum_{t=0}^{k-1} x_t \cdot 2^t$. -/
@[expose] def toNatBits : {k : Nat} → (Fin k → Bool) → Nat
  | 0, _ => 0
  | _ + 1, x => (if headFin x then 1 else 0) + 2 * toNatBits (tailFin x)

private theorem nodup_map_inj {α β : Type} {f : α → β}
    (hf : ∀ a b : α, f a = f b → a = b) :
    {l : List α} → VecNodup l → VecNodup (l.map f)
  | [], .nil => .nil
  | x :: xs, .cons hNot hTl => by
    refine .cons ?_ (nodup_map_inj hf hTl)
    intro hIn
    obtain ⟨y, hyIn, hyEq⟩ := List.mem_map.mp hIn
    exact hNot (hf y x hyEq ▸ hyIn)

private theorem layersVars_map_unary {R : Type u} {α : Type} {n w : Nat}
    (idxFn : α → Fin n) (matFn : α → Bool → Fin w → Fin w → R) :
    (l : List α) →
      layersVars (l.map (fun a => Layer.unary (idxFn a) (matFn a))) = l.map idxFn
  | [] => rfl
  | a :: as => congrArg (idxFn a :: ·) (layersVars_map_unary idxFn matFn as)

/-- Flatten interleaved coordinate pairs `[f₁ a₀, f₂ a₀, f₁ a₁, f₂ a₁, ...]`. -/
@[expose] def pairCollect {α β : Type} (f₁ f₂ : α → β) : List α → List β
  | [] => []
  | a :: as => f₁ a :: f₂ a :: pairCollect f₁ f₂ as

private theorem mem_pairCollect {α β : Type} (f₁ f₂ : α → β) :
    {l : List α} → {z : β} → z ∈ pairCollect f₁ f₂ l → ∃ y, y ∈ l ∧ (z = f₁ y ∨ z = f₂ y)
  | [], _, h => by cases h
  | a :: as, z, hz => by
    cases List.mem_cons.mp hz with
    | inl h1 => exact ⟨a, .head _, .inl h1⟩
    | inr h2 =>
      cases List.mem_cons.mp h2 with
      | inl h2' => exact ⟨a, .head _, .inr h2'⟩
      | inr h3 =>
        obtain ⟨y, hy, hEq⟩ := mem_pairCollect f₁ f₂ h3
        exact ⟨y, .tail _ hy, hEq⟩

private theorem nodup_pairCollect {α β : Type} (f₁ f₂ : α → β)
    (hf₁ : ∀ a b, f₁ a = f₁ b → a = b)
    (hf₂ : ∀ a b, f₂ a = f₂ b → a = b)
    (hDisj : ∀ a b, f₁ a ≠ f₂ b) :
    {l : List α} → VecNodup l → VecNodup (pairCollect f₁ f₂ l)
  | [], .nil => .nil
  | x :: xs, .cons hNot hTl => by
    refine .cons ?_ (.cons ?_ (nodup_pairCollect f₁ f₂ hf₁ hf₂ hDisj hTl))
    · intro hm
      cases List.mem_cons.mp hm with
      | inl h12 => exact hDisj x x h12
      | inr hRest =>
        obtain ⟨y, hyIn, hOr⟩ := mem_pairCollect f₁ f₂ hRest
        cases hOr with
        | inl hEq => exact hNot (hf₁ x y hEq ▸ hyIn)
        | inr hEq => exact hDisj x y hEq
    · intro hRest
      obtain ⟨y, hyIn, hOr⟩ := mem_pairCollect f₁ f₂ hRest
      cases hOr with
      | inl hEq => exact hDisj y x hEq.symm
      | inr hEq => exact hNot (hf₂ x y hEq ▸ hyIn)

/-! ### 4.1 Width-2 LSB-First Strict Prefix Bound `prefixLtMbp` (`x < N`) -/

/-- Row state `[ofBool tie, 1]` of the width-2 LSB-first comparator. -/
@[expose] def cmpVec2 {R : Type u} (C : CommRingModel R) (tie : Bool) : Fin 2 → R :=
  fun i =>
    match i.val with
    | 0 => C.ofBool tie
    | _ + 1 => C.one

/-- 1-bit LSB-first tie-breaking comparison step. -/
@[expose] def nextTieBit (tie α nt : Bool) : Bool :=
  match α with
  | false => match nt with | false => tie | true => true
  | true  => match nt with | false => false | true => tie

/-- Width-2 transition matrix for bit `α` against bound bit `nt`. -/
@[expose] def prefixStepMat {R : Type u} (C : CommRingModel R) (α nt : Bool) :
    Fin 2 → Fin 2 → R :=
  fun i j =>
    match α with
    | false =>
      match nt with
      | false =>
        match i.val with
        | 0 => match j.val with | 0 => C.one | _ + 1 => C.zero
        | _ + 1 => match j.val with | 0 => C.zero | _ + 1 => C.one
      | true =>
        match i.val with
        | 0 => C.zero
        | _ + 1 => C.one
    | true =>
      match nt with
      | false =>
        match i.val with
        | 0 => C.zero
        | _ + 1 => match j.val with | 0 => C.zero | _ + 1 => C.one
      | true =>
        match i.val with
        | 0 => match j.val with | 0 => C.one | _ + 1 => C.zero
        | _ + 1 => match j.val with | 0 => C.zero | _ + 1 => C.one

/-- Width-2 (`w = 2`) scheduled unary MBP checking `toNatBits x < toNatBits N`
(`k` unary layers reading `x_0..x_{k-1}`, `0` layers touching `y`!). -/
@[expose] def prefixLtMbp {R : Type u} (C : CommRingModel R) {k : Nat}
    (N : Fin k → Bool) : MBP R (k + k) 2 where
  u      := cmpVec2 C false
  layers := (finRange k).map fun t => Layer.unary (leftCoord t) (fun α => prefixStepMat C α (N t))
  v      := fun i => match i.val with | 0 => C.one | _ + 1 => C.zero

theorem prefixLtMbp_isReadOnce {R : Type u} (C : CommRingModel R) {k : Nat}
    (N : Fin k → Bool) : (prefixLtMbp C N).IsReadOnce := by
  unfold MBP.IsReadOnce prefixLtMbp
  dsimp only
  rw [layersVars_map_unary leftCoord (fun t α => prefixStepMat C α (N t)) (finRange k)]
  exact nodup_map_inj leftCoord_inj (nodup_finRange k)

private theorem vecMat_cmpVec2_prefixStepMat {R : Type u} (C : CommRingModel R)
    (tie α nt : Bool) :
    vecMat C (cmpVec2 C tie) (prefixStepMat C α nt) = cmpVec2 C (nextTieBit tie α nt) := by
  funext ⟨j, hj⟩
  cases j with
  | zero =>
    dsimp only [vecMat, finSum, headFin, tailFin, cmpVec2, prefixStepMat, nextTieBit]
    cases α <;> cases nt <;>
      simp only [Bool.false_eq_true, ↓reduceIte,
        C.mul_one, C.mul_zero, C.add_zero, C.zero_add, CommRingModel.ofBool]
  | succ j' =>
    have hj0 : j' = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hj))
    subst hj0
    dsimp only [vecMat, finSum, headFin, tailFin, cmpVec2, prefixStepMat, nextTieBit]
    cases α <;> cases nt <;>
      simp only [C.mul_one, C.mul_zero, C.add_zero, C.zero_add]

private theorem bit_step_lt_of_tail_lt {b₀ n₀ xT nT : Nat}
    (hb : b₀ ≤ 1) (hn : n₀ ≤ 1) (hlt : xT < nT) :
    b₀ + 2 * xT < n₀ + 2 * nT := by
  have _ := hn
  have h1 : b₀ + 2 * xT < 2 + 2 * xT :=
    Nat.add_lt_add_right (Nat.lt_succ_of_le hb) (2 * xT)
  have h2 : 2 + 2 * xT ≤ 2 * nT := by
    have hm : 2 * (xT + 1) ≤ 2 * nT := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (2 * xT) 2] at hm
    exact hm
  have h3 : 2 * nT ≤ n₀ + 2 * nT := Nat.le_add_left (2 * nT) n₀
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3)

@[expose] def cmpWithTie {k : Nat} (tie : Bool) (x N : Fin k → Bool) : Bool :=
  if toNatBits x < toNatBits N then
    true
  else if toNatBits x = toNatBits N then
    tie
  else
    false

private theorem cmpWithTie_step {k : Nat} (tie : Bool) (x N : Fin (k + 1) → Bool) :
    cmpWithTie (nextTieBit tie (headFin x) (headFin N)) (tailFin x) (tailFin N) =
      cmpWithTie tie x N := by
  have hb₀ : (if headFin x then 1 else 0) ≤ 1 := by cases headFin x <;> decide
  have hn₀ : (if headFin N then 1 else 0) ≤ 1 := by cases headFin N <;> decide
  have hX : toNatBits x = (if headFin x then 1 else 0) + 2 * toNatBits (tailFin x) := rfl
  have hN : toNatBits N = (if headFin N then 1 else 0) + 2 * toNatBits (tailFin N) := rfl
  unfold cmpWithTie
  rw [hX, hN]
  if hlt : toNatBits (tailFin x) < toNatBits (tailFin N) then
    have hBig : (if headFin x then 1 else 0) + 2 * toNatBits (tailFin x) <
                (if headFin N then 1 else 0) + 2 * toNatBits (tailFin N) :=
      bit_step_lt_of_tail_lt hb₀ hn₀ hlt
    simp only [hlt, hBig, ↓reduceIte]
  else if heq : toNatBits (tailFin x) = toNatBits (tailFin N) then
    rw [heq]
    have hIrrefl : ¬ (toNatBits (tailFin N) < toNatBits (tailFin N)) := Nat.lt_irrefl _
    simp only [hIrrefl, ↓reduceIte]
    cases headFin x <;> cases headFin N <;>
      simp only [Bool.false_eq_true, ↓reduceIte, nextTieBit]
    · have h1 : ¬ (0 + 2 * toNatBits (tailFin N) < 0 + 2 * toNatBits (tailFin N)) := Nat.lt_irrefl _
      simp only [h1, ↓reduceIte]
    · have h1 : 0 + 2 * toNatBits (tailFin N) < 1 + 2 * toNatBits (tailFin N) :=
        Nat.add_lt_add_right Nat.zero_lt_one _
      simp only [h1, ↓reduceIte]
    · have hgt : 0 + 2 * toNatBits (tailFin N) < 1 + 2 * toNatBits (tailFin N) :=
        Nat.add_lt_add_right Nat.zero_lt_one _
      have h1 : ¬ (1 + 2 * toNatBits (tailFin N) < 0 + 2 * toNatBits (tailFin N)) :=
        Nat.not_lt.mpr (Nat.le_of_lt hgt)
      have h2 : 1 + 2 * toNatBits (tailFin N) ≠ 0 + 2 * toNatBits (tailFin N) :=
        Ne.symm (Nat.ne_of_lt hgt)
      simp only [h1, h2, ↓reduceIte]
    · have h1 : ¬ (1 + 2 * toNatBits (tailFin N) < 1 + 2 * toNatBits (tailFin N)) := Nat.lt_irrefl _
      simp only [h1, ↓reduceIte]
  else
    have hgt : toNatBits (tailFin N) < toNatBits (tailFin x) :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
    have hBigGt : (if headFin N then 1 else 0) + 2 * toNatBits (tailFin N) <
                  (if headFin x then 1 else 0) + 2 * toNatBits (tailFin x) :=
      bit_step_lt_of_tail_lt hn₀ hb₀ hgt
    have hNotLt : ¬ ((if headFin x then 1 else 0) + 2 * toNatBits (tailFin x) <
                     (if headFin N then 1 else 0) + 2 * toNatBits (tailFin N)) :=
      Nat.not_lt.mpr (Nat.le_of_lt hBigGt)
    have hNeq : (if headFin x then 1 else 0) + 2 * toNatBits (tailFin x) ≠
                (if headFin N then 1 else 0) + 2 * toNatBits (tailFin N) :=
      Ne.symm (Nat.ne_of_lt hBigGt)
    simp only [hlt, heq, hNotLt, hNeq, ↓reduceIte]

private theorem evalLayersBool_map_unary {R : Type u} {α : Type} {n w : Nat}
    (C : CommRingModel R) (idxFn : α → Fin n) (matFn : α → Bool → Fin w → Fin w → R) :
    (l : List α) → (u : Fin w → R) → (z : Fin n → Bool) →
      evalLayersBool C u (l.map (fun a => Layer.unary (idxFn a) (matFn a))) z =
        l.foldl (fun cur a => vecMat C cur (matFn a (z (idxFn a)))) u
  | [], _, _ => rfl
  | _ :: as, _, z => evalLayersBool_map_unary C idxFn matFn as _ z

private theorem foldl_finRange_prefixLt {R : Type u} (C : CommRingModel R) :
    {k : Nat} → (tie : Bool) → (x N : Fin k → Bool) →
      (finRange k).foldl (fun cur t => vecMat C cur (prefixStepMat C (x t) (N t))) (cmpVec2 C tie) =
        cmpVec2 C (cmpWithTie tie x N)
  | 0, tie, _, _ => by
    unfold finRange cmpWithTie toNatBits
    simp only [List.foldl, Nat.lt_irrefl, ↓reduceIte]
  | k + 1, tie, x, N => by
    unfold finRange
    dsimp only [List.foldl]
    rw [List.foldl_map]
    change (finRange k).foldl
      (fun cur t => vecMat C cur (prefixStepMat C (tailFin x t) (tailFin N t)))
      (vecMat C (cmpVec2 C tie) (prefixStepMat C (headFin x) (headFin N))) = _
    rw [vecMat_cmpVec2_prefixStepMat C tie (headFin x) (headFin N),
        foldl_finRange_prefixLt C (nextTieBit tie (headFin x) (headFin N)) (tailFin x) (tailFin N),
        cmpWithTie_step tie x N]

theorem prefixLtMbp_evalBool {R : Type u} (C : CommRingModel R) {k : Nat}
    (N x y : Fin k → Bool) :
    evalBool2 C (prefixLtMbp C N) x y =
      (if toNatBits x < toNatBits N then C.one else C.zero) := by
  unfold evalBool2 evalBool prefixLtMbp
  dsimp only
  rw [evalLayersBool_map_unary C leftCoord (fun t α => prefixStepMat C α (N t)) (finRange k)]
  have hPack : (fun cur t => vecMat C cur (prefixStepMat C (packPairVec x y (leftCoord t)) (N t))) =
      (fun cur t => vecMat C cur (prefixStepMat C (x t) (N t))) := by
    funext cur t
    rw [packPairVec_left]
  rw [hPack, foldl_finRange_prefixLt C false x N]
  dsimp only [vecDot, finSum, headFin, tailFin, cmpVec2]
  rw [C.mul_one, C.mul_zero, C.add_zero, C.add_zero]
  unfold cmpWithTie CommRingModel.ofBool
  if hlt : toNatBits x < toNatBits N then
    simp only [hlt, ↓reduceIte]
  else
    simp only [hlt, ↓reduceIte]
    if heq : toNatBits x = toNatBits N then
      simp only [heq, Bool.false_eq_true, ↓reduceIte]
    else
      simp only [heq, Bool.false_eq_true, ↓reduceIte]

/-- **Exact Boolean Characterization of Width-2 `prefixLtMbp` (`prefixLtMbp_evalBool_eq_one_iff`).** -/
theorem prefixLtMbp_evalBool_eq_one_iff {R : Type u} (C : CommRingModel R)
    (hNonTriv : C.one ≠ C.zero) {k : Nat} (N x y : Fin k → Bool) :
    evalBool2 C (prefixLtMbp C N) x y = C.one ↔ toNatBits x < toNatBits N := by
  rw [prefixLtMbp_evalBool C N x y]
  if hlt : toNatBits x < toNatBits N then
    simp only [hlt, ↓reduceIte]
  else
    simp only [hlt, ↓reduceIte]
    exact ⟨fun h => absurd h.symm hNonTriv, False.elim⟩

/-! ### 4.2 Generic Width-1 Boolean Layer Engine (`0` Carry State) -/

/-- Width-1 (`1 × 1`) scalar Boolean check matrix. -/
@[expose] def boolMat1 {R : Type u} (C : CommRingModel R) (ok : Bool) :
    Fin 1 → Fin 1 → R :=
  fun _ _ => C.ofBool ok

/-- First-order Boolean read-once clause over `Fin n`. -/
inductive PredClause (n : Nat) where
  | unary (idx : Fin n) (pred : Bool → Bool)
  | pair  (idx₁ idx₂ : Fin n) (pred : Bool → Bool → Bool)

/-- Boolean evaluation of a `PredClause` on `z : Fin n → Bool`. -/
@[expose] def evalLayerPred {n : Nat} (z : Fin n → Bool) : PredClause n → Bool
  | .unary idx p1    => p1 (z idx)
  | .pair i₁ i₂ p2   => p2 (z i₁) (z i₂)

/-- Compile a `PredClause n` into a width-1 `Layer R n 1`. -/
@[expose] def compilePredLayer {R : Type u} {n : Nat} (C : CommRingModel R) :
    PredClause n → Layer R n 1
  | .unary idx p1    => .unary idx (fun α => boolMat1 C (p1 α))
  | .pair i₁ i₂ p2   => .pair i₁ i₂ (fun α β => boolMat1 C (p2 α β))

private theorem vecMat_boolMat1 {R : Type u} (C : CommRingModel R) (acc ok : Bool) :
    vecMat C (fun _ : Fin 1 => C.ofBool acc) (boolMat1 C ok) =
      (fun _ : Fin 1 => C.ofBool (acc && ok)) := by
  funext _
  dsimp only [vecMat, finSum, headFin, tailFin, boolMat1, CommRingModel.ofBool]
  rw [C.add_zero]
  cases acc <;> cases ok <;>
    simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      C.one_mul, C.zero_mul]

private theorem evalLayersBool_compilePredLayers {R : Type u} {n : Nat} (C : CommRingModel R) :
    (clauses : List (PredClause n)) →
    (acc : Bool) → (z : Fin n → Bool) →
      evalLayersBool C (fun _ : Fin 1 => C.ofBool acc)
        (clauses.map (compilePredLayer C)) z =
      (fun _ : Fin 1 => C.ofBool (acc && clauses.all (evalLayerPred z)))
  | [], acc, _ => by
    simp only [List.map, evalLayersBool, List.all, Bool.and_true]
  | cl :: rest, acc, z => by
    cases cl with
    | unary idx p1 =>
      dsimp only [List.map, compilePredLayer, evalLayersBool, List.all, evalLayerPred]
      rw [vecMat_boolMat1 C acc (p1 (z idx)),
          evalLayersBool_compilePredLayers C rest (acc && p1 (z idx)) z,
          Bool.and_assoc]
    | pair i₁ i₂ p2 =>
      dsimp only [List.map, compilePredLayer, evalLayersBool, List.all, evalLayerPred]
      rw [vecMat_boolMat1 C acc (p2 (z i₁) (z i₂)),
          evalLayersBool_compilePredLayers C rest (acc && p2 (z i₁) (z i₂)) z,
          Bool.and_assoc]

private theorem list_all_eq_true_iff {α : Type} (p : α → Bool) :
    (l : List α) → (l.all p = true ↔ ∀ a, a ∈ l → p a = true)
  | [] => ⟨(fun _ _ h => by cases h), fun _ => rfl⟩
  | x :: xs => by
    simp only [List.all, Bool.and_eq_true, list_all_eq_true_iff p xs]
    constructor
    · rintro ⟨hx, hxs⟩ a ha
      cases List.mem_cons.mp ha with
      | inl heq => subst heq; exact hx
      | inr htl => exact hxs a htl
    · intro hall
      exact ⟨hall x (.head _), fun a ha => hall a (.tail _ ha)⟩

private theorem layersVars_compile_pair {R : Type u} {α : Type} {n : Nat}
    (C : CommRingModel R) (f₁ f₂ : α → Fin n) (predFn : α → Bool → Bool → Bool) :
    (l : List α) →
      layersVars ((l.map (fun a => PredClause.pair (f₁ a) (f₂ a) (predFn a))).map
        (compilePredLayer C)) =
      pairCollect f₁ f₂ l
  | [] => rfl
  | a :: as => by
    dsimp only [List.map, compilePredLayer, layersVars, Layer.vars,
      List.cons_append, List.nil_append, pairCollect]
    rw [layersVars_compile_pair C f₁ f₂ predFn as]

private theorem layersVars_append {R : Type u} {n w : Nat} :
    (l₁ l₂ : List (Layer R n w)) → layersVars (l₁ ++ l₂) = layersVars l₁ ++ layersVars l₂
  | [], _ => rfl
  | hd :: tl, l₂ => by
    dsimp only [List.cons_append, layersVars]
    rw [layersVars_append tl l₂, List.append_assoc]

private theorem vecNodup_append {α : Type} :
    {a b : List α} → VecNodup a → VecNodup b → (∀ x, x ∈ a → x ∉ b) → VecNodup (a ++ b)
  | _, _, .nil, hb, _ => hb
  | _, _, .cons hNot haTl, hb, hDisj =>
    .cons
      (fun hIn => match List.mem_append.mp hIn with
        | .inl h1 => hNot h1
        | .inr h2 => hDisj _ (.head _) h2)
      (vecNodup_append haTl hb (fun z hz => hDisj z (.tail _ hz)))

/-! ### 4.3 Width-1 Power-of-Two Shift `powerOfTwoShiftMbp` (`y = x · 2^s` Without State Blowup!) -/

@[expose] def shiftLowYClauses (k s : Nat) (hs : s ≤ k) : List (PredClause (k + k)) :=
  (finRange s).map fun (j : Fin s) =>
    PredClause.unary (rightCoord ⟨j.val, Nat.lt_of_lt_of_le j.isLt hs⟩) (fun β => !β)

@[expose] def shiftPairClauses (k s : Nat) (hs : s ≤ k) : List (PredClause (k + k)) :=
  (finRange (k - s)).map fun (t : Fin (k - s)) =>
    have htX : t.val < k := Nat.lt_of_lt_of_le t.isLt (Nat.sub_le k s)
    have htY : t.val + s < k := by
      have h1 : t.val + s < (k - s) + s := Nat.add_lt_add_right t.isLt s
      rwa [Nat.sub_add_cancel hs] at h1
    PredClause.pair (leftCoord ⟨t.val, htX⟩) (rightCoord ⟨t.val + s, htY⟩) (fun α β => β == α)

@[expose] def shiftHighXClauses (k s : Nat) (hs : s ≤ k) : List (PredClause (k + k)) :=
  (finRange s).map fun (j : Fin s) =>
    have hjX : (k - s) + j.val < k := by
      have h1 : (k - s) + j.val < (k - s) + s := Nat.add_lt_add_left j.isLt (k - s)
      rwa [Nat.sub_add_cancel hs] at h1
    PredClause.unary (leftCoord ⟨(k - s) + j.val, hjX⟩) (fun α => !α)

/-- Predicate clauses for `y = x · 2^s` on `k`-bit `(x, y)` scheduled in non-lockstep read-once order:
1. Low `s` bits of `y` (`y_0 .. y_{s-1}`): unary zero checks `y_j == false`;
2. Shifted `k - s` pairs (`(x_t, y_{t+s})` for `t < k - s`): paired equality `y_{t+s} == x_t`;
3. High `s` bits of `x` (`x_{k-s} .. x_{k-1}`): unary zero checks `x_t == false` (no overflow). -/
@[expose] def shiftClauses (k s : Nat) (hs : s ≤ k) : List (PredClause (k + k)) :=
  shiftLowYClauses k s hs ++ shiftPairClauses k s hs ++ shiftHighXClauses k s hs

/-- **Width-1 (`w = 1`) Power-of-Two Shift MBP (`powerOfTwoShiftMbp`):**
Checks `y = x · 2^s` on `k`-bit `(x, y)` in **width `1`** (`0` buffered bits for arbitrary `s ≤ k`!)
by exploiting the non-lockstep read-once layer schedule (`y_0..y_{s-1}` first, then `(x_t, y_{t+s})`). -/
@[expose] def powerOfTwoShiftMbp {R : Type u} (C : CommRingModel R) {k : Nat}
    (s : Nat) (hs : s ≤ k) : MBP R (k + k) 1 where
  u      := fun _ => C.one
  layers := (shiftClauses k s hs).map (compilePredLayer C)
  v      := fun _ => C.one

/-- **`powerOfTwoShiftMbp` is Read-Once (`powerOfTwoShiftMbp_isReadOnce`), so `mbp_evalMleFast_eq_mle2`
evaluates its MLE in $O(k)$ scalar operations at width $w = 1$!** -/
theorem powerOfTwoShiftMbp_isReadOnce {R : Type u} (C : CommRingModel R) {k : Nat}
    (s : Nat) (hs : s ≤ k) : (powerOfTwoShiftMbp C s hs).IsReadOnce := by
  unfold MBP.IsReadOnce powerOfTwoShiftMbp shiftClauses
  dsimp only
  rw [List.map_append, List.map_append, layersVars_append, layersVars_append]
  have hLowVars : ∀ l : List (Fin s),
      layersVars ((l.map fun (j : Fin s) =>
        PredClause.unary (rightCoord ⟨j.val, Nat.lt_of_lt_of_le j.isLt hs⟩) (fun β => !β)).map
        (compilePredLayer C)) =
      l.map (fun (j : Fin s) => rightCoord ⟨j.val, Nat.lt_of_lt_of_le j.isLt hs⟩) := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih => exact congrArg _ ih
  have hHighVars : ∀ l : List (Fin s),
      layersVars ((l.map fun (j : Fin s) =>
        PredClause.unary (leftCoord ⟨(k - s) + j.val, by
          have h1 : (k - s) + j.val < (k - s) + s := Nat.add_lt_add_left j.isLt (k - s)
          rwa [Nat.sub_add_cancel hs] at h1⟩) (fun α => !α)).map
        (compilePredLayer C)) =
      l.map (fun (j : Fin s) => leftCoord ⟨(k - s) + j.val, by
        have h1 : (k - s) + j.val < (k - s) + s := Nat.add_lt_add_left j.isLt (k - s)
        rwa [Nat.sub_add_cancel hs] at h1⟩) := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih => exact congrArg _ ih
  let f1 : Fin (k - s) → Fin (k + k) := fun t =>
    leftCoord ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le k s)⟩
  let f2 : Fin (k - s) → Fin (k + k) := fun t =>
    rightCoord ⟨t.val + s, by
      have h1 : t.val + s < (k - s) + s := Nat.add_lt_add_right t.isLt s
      rwa [Nat.sub_add_cancel hs] at h1⟩
  unfold shiftLowYClauses shiftPairClauses shiftHighXClauses
  rw [hLowVars (finRange s), hHighVars (finRange s),
      layersVars_compile_pair C f1 f2 (fun _ α β => β == α) (finRange (k - s))]
  have hLowNodup : VecNodup ((finRange s).map fun (j : Fin s) =>
      rightCoord ⟨j.val, Nat.lt_of_lt_of_le j.isLt hs⟩) :=
    nodup_map_inj (fun (a b : Fin s) h => by
      have hv : k + a.val = k + b.val :=
        show (rightCoord (k := k) ⟨a.val, _⟩).val = (rightCoord (k := k) ⟨b.val, _⟩).val
        from congrArg Fin.val h
      exact Fin.ext (Nat.add_left_cancel hv)) (nodup_finRange s)
  have hHighNodup : VecNodup ((finRange s).map fun (j : Fin s) =>
      leftCoord ⟨(k - s) + j.val, by
        have h1 : (k - s) + j.val < (k - s) + s := Nat.add_lt_add_left j.isLt (k - s)
        rwa [Nat.sub_add_cancel hs] at h1⟩) :=
    nodup_map_inj (fun (a b : Fin s) h => by
      have hv : (k - s) + a.val = (k - s) + b.val :=
        show (leftCoord (k := k) ⟨(k - s) + a.val, _⟩).val = (leftCoord (k := k) ⟨(k - s) + b.val, _⟩).val
        from congrArg Fin.val h
      exact Fin.ext (Nat.add_left_cancel hv)) (nodup_finRange s)
  have hPairsNodup : VecNodup (pairCollect f1 f2 (finRange (k - s))) :=
    nodup_pairCollect f1 f2
      (fun a b h => by
        have hv : a.val = b.val :=
          show (f1 a).val = (f1 b).val from congrArg Fin.val h
        exact Fin.ext hv)
      (fun a b h => by
        have hv : k + (a.val + s) = k + (b.val + s) :=
          show (f2 a).val = (f2 b).val from congrArg Fin.val h
        exact Fin.ext (Nat.add_right_cancel (Nat.add_left_cancel hv)))
      (fun _ _ => leftCoord_ne_rightCoord _ _)
      (nodup_finRange (k - s))
  have hLP : VecNodup (((finRange s).map fun (j : Fin s) =>
        rightCoord ⟨j.val, Nat.lt_of_lt_of_le j.isLt hs⟩) ++
        pairCollect f1 f2 (finRange (k - s))) := by
    refine vecNodup_append hLowNodup hPairsNodup (fun q hqLow hqPairs => ?_)
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hqLow
    obtain ⟨t, _, hOr⟩ := mem_pairCollect f1 f2 hqPairs
    cases hOr with
    | inl hEq => exact leftCoord_ne_rightCoord _ _ hEq.symm
    | inr hEq =>
      have hv : k + j.val = k + (t.val + s) :=
        show (rightCoord (k := k) ⟨j.val, _⟩).val = (f2 t).val from congrArg Fin.val hEq
      have hjEq : j.val = t.val + s := Nat.add_left_cancel hv
      have hjLt : j.val < s := j.isLt
      rw [hjEq] at hjLt
      exact Nat.not_lt.mpr (Nat.le_add_left s t.val) hjLt
  refine vecNodup_append hLP hHighNodup (fun q hqLP hqHigh => ?_)
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hqHigh
  cases List.mem_append.mp hqLP with
  | inl hqLow =>
    obtain ⟨_, _, hEq⟩ := List.mem_map.mp hqLow
    exact leftCoord_ne_rightCoord _ _ hEq.symm
  | inr hqPairs =>
    obtain ⟨t, _, hOr⟩ := mem_pairCollect f1 f2 hqPairs
    cases hOr with
    | inl hEq =>
      have hv : (k - s) + j.val = t.val :=
        show (leftCoord (k := k) ⟨(k - s) + j.val, _⟩).val = (f1 t).val from congrArg Fin.val hEq
      have htLt : t.val < k - s := t.isLt
      rw [← hv] at htLt
      exact Nat.not_lt.mpr (Nat.le_add_right (k - s) j.val) htLt
    | inr hEq => exact leftCoord_ne_rightCoord _ _ hEq

/-- **Exact Boolean Characterization of Width-1 `powerOfTwoShiftMbp` (`powerOfTwoShiftMbp_evalBool_eq_one_iff`).** -/
theorem powerOfTwoShiftMbp_evalBool_eq_one_iff {R : Type u} (C : CommRingModel R)
    (hNonTriv : C.one ≠ C.zero) {k : Nat} (s : Nat) (hs : s ≤ k)
    (x y : Fin k → Bool) :
    evalBool2 C (powerOfTwoShiftMbp C s hs) x y = C.one ↔
      (∀ cl, cl ∈ shiftClauses k s hs → evalLayerPred (packPairVec x y) cl = true) := by
  unfold evalBool2 evalBool powerOfTwoShiftMbp
  dsimp only
  change vecDot C
    (evalLayersBool C (fun _ : Fin 1 => C.ofBool true)
      ((shiftClauses k s hs).map (compilePredLayer C)) (packPairVec x y))
    (fun _ : Fin 1 => C.one) = C.one ↔ _
  rw [evalLayersBool_compilePredLayers C (shiftClauses k s hs) true (packPairVec x y)]
  dsimp only [vecDot, finSum, headFin, tailFin]
  rw [Bool.true_and, C.mul_one, C.add_zero]
  cases hAll : (shiftClauses k s hs).all (evalLayerPred (packPairVec x y)) with
  | true =>
    dsimp only [CommRingModel.ofBool, ↓reduceIte]
    exact ⟨fun _ => (list_all_eq_true_iff _ _).mp hAll, fun _ => rfl⟩
  | false =>
    dsimp only [CommRingModel.ofBool, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h => absurd h.symm hNonTriv,
      fun hFn => by
        have hT := (list_all_eq_true_iff _ _).mpr hFn
        rw [hAll] at hT
        cases hT⟩

private theorem two_pow_pos_local : (n : Nat) → 0 < 2 ^ n
  | 0 => Nat.zero_lt_one
  | n + 1 => by
    rw [Nat.pow_succ]
    exact Nat.mul_pos (two_pow_pos_local n) (by decide)

private theorem toNatBits_lt_two_pow_local : {k : Nat} → (x : Fin k → Bool) → toNatBits x < 2 ^ k
  | 0, _ => Nat.zero_lt_one
  | k + 1, x => by
    unfold toNatBits
    have ih := toNatBits_lt_two_pow_local (tailFin x)
    have hb : (if headFin x then 1 else 0) < 2 := by cases headFin x <;> decide
    have hPow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    omega

private theorem bit_twice_inj_local {b₁ b₂ : Bool} {a₁ a₂ : Nat}
    (h : (if b₁ then 1 else 0) + 2 * a₁ = (if b₂ then 1 else 0) + 2 * a₂) :
    b₁ = b₂ ∧ a₁ = a₂ := by
  cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · exact ⟨rfl, by omega⟩
  · omega
  · omega
  · exact ⟨rfl, by omega⟩

private theorem toNatBits_inj_local : {k : Nat} → {x y : Fin k → Bool} →
    toNatBits x = toNatBits y → x = y
  | 0, _, _, _ => by
    funext i
    exact Fin.elim0 i
  | _ + 1, x, y, h => by
    unfold toNatBits at h
    obtain ⟨hHead, hTailNat⟩ := bit_twice_inj_local h
    have hTail : tailFin x = tailFin y := toNatBits_inj_local hTailNat
    rw [← consFin_eta x, ← consFin_eta y, hHead, hTail]

private def initFin {α : Type u} {k : Nat} (v : Fin (k + 1) → α) : Fin k → α :=
  fun t => v ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩

private theorem toNatBits_init : {k : Nat} → (x : Fin (k + 1) → Bool) →
    toNatBits x = toNatBits (initFin x) + (if x ⟨k, Nat.lt_succ_self k⟩ then 2 ^ k else 0)
  | 0, x => by
    unfold toNatBits headFin tailFin
    change (if x ⟨0, Nat.zero_lt_succ 0⟩ then 1 else 0) + 2 * 0 =
      0 + (if x ⟨0, Nat.zero_lt_succ 0⟩ then 1 else 0)
    omega
  | k + 1, x => by
    change (if headFin x then 1 else 0) + 2 * toNatBits (tailFin x) =
      ((if headFin (initFin x) then 1 else 0) + 2 * toNatBits (tailFin (initFin x))) +
        (if x ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ then 2 ^ (k + 1) else 0)
    have hHead : headFin (initFin x) = headFin x := rfl
    have hTail : tailFin (initFin x) = initFin (tailFin x) := rfl
    have hLast : (tailFin x) ⟨k, Nat.lt_succ_self k⟩ = x ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := rfl
    rw [toNatBits_init (tailFin x), hHead, hTail, hLast, Nat.pow_succ]
    cases x ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private def shiftBitPred {k : Nat} (s : Nat) (x y : Fin k → Bool) : Prop :=
  (∀ j : Fin k, j.val < s → y j = false) ∧
  (∀ t : Fin k, ∀ ht : t.val + s < k, y ⟨t.val + s, ht⟩ = x t) ∧
  (∀ t : Fin k, k - s ≤ t.val → x t = false)

private theorem shiftClauses_iff_shiftBitPred {k : Nat} (s : Nat) (hs : s ≤ k)
    (x y : Fin k → Bool) :
    (∀ cl, cl ∈ shiftClauses k s hs → evalLayerPred (packPairVec x y) cl = true) ↔
      shiftBitPred s x y := by
  constructor
  · intro hAll
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      let jFin : Fin s := ⟨j.val, hj⟩
      have hMem : PredClause.unary (rightCoord ⟨jFin.val, Nat.lt_of_lt_of_le jFin.isLt hs⟩)
          (fun β => !β) ∈ shiftClauses k s hs := by
        unfold shiftClauses shiftLowYClauses
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨jFin, mem_finRange jFin, rfl⟩))
      have hEval := hAll _ hMem
      dsimp only [evalLayerPred] at hEval
      rw [packPairVec_right] at hEval
      have hEqJ : (⟨jFin.val, Nat.lt_of_lt_of_le jFin.isLt hs⟩ : Fin k) = j := Fin.ext rfl
      rw [hEqJ] at hEval
      cases hyj : y j <;> simp_all
    · intro t ht
      have htSub : t.val < k - s := by omega
      let tFin : Fin (k - s) := ⟨t.val, htSub⟩
      have hMem : PredClause.pair
          (leftCoord ⟨tFin.val, Nat.lt_of_lt_of_le tFin.isLt (Nat.sub_le k s)⟩)
          (rightCoord ⟨tFin.val + s, by
            have h1 : tFin.val + s < (k - s) + s := Nat.add_lt_add_right tFin.isLt s
            rwa [Nat.sub_add_cancel hs] at h1⟩)
          (fun α β => β == α) ∈ shiftClauses k s hs := by
        unfold shiftClauses shiftPairClauses
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨tFin, mem_finRange tFin, rfl⟩))
      have hEval := hAll _ hMem
      dsimp only [evalLayerPred] at hEval
      rw [packPairVec_left, packPairVec_right] at hEval
      have hEq1 : (⟨tFin.val, Nat.lt_of_lt_of_le tFin.isLt (Nat.sub_le k s)⟩ : Fin k) = t :=
        Fin.ext rfl
      have hEq2 : (⟨tFin.val + s, by
          have h1 : tFin.val + s < (k - s) + s := Nat.add_lt_add_right tFin.isLt s
          rwa [Nat.sub_add_cancel hs] at h1⟩ : Fin k) = ⟨t.val + s, ht⟩ := Fin.ext rfl
      rw [hEq1, hEq2] at hEval
      exact beq_iff_eq.mp hEval
    · intro t ht
      have hjLt : t.val - (k - s) < s := by omega
      let jFin : Fin s := ⟨t.val - (k - s), hjLt⟩
      have hMem : PredClause.unary
          (leftCoord ⟨(k - s) + jFin.val, by
            have h1 : (k - s) + jFin.val < (k - s) + s := Nat.add_lt_add_left jFin.isLt (k - s)
            rwa [Nat.sub_add_cancel hs] at h1⟩)
          (fun α => !α) ∈ shiftClauses k s hs := by
        unfold shiftClauses shiftHighXClauses
        exact List.mem_append_right _ (List.mem_map.mpr ⟨jFin, mem_finRange jFin, rfl⟩)
      have hEval := hAll _ hMem
      dsimp only [evalLayerPred] at hEval
      rw [packPairVec_left] at hEval
      have hEqT : (⟨(k - s) + jFin.val, by
          have h1 : (k - s) + jFin.val < (k - s) + s := Nat.add_lt_add_left jFin.isLt (k - s)
          rwa [Nat.sub_add_cancel hs] at h1⟩ : Fin k) = t := Fin.ext (by dsimp [jFin]; omega)
      rw [hEqT] at hEval
      cases hxt : x t <;> simp_all
  · rintro ⟨hLow, hPair, hHigh⟩ cl hMem
    unfold shiftClauses at hMem
    rcases List.mem_append.mp hMem with hLP | hH
    · rcases List.mem_append.mp hLP with hL | hP
      · unfold shiftLowYClauses at hL
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hL
        dsimp only [evalLayerPred]
        rw [packPairVec_right, hLow ⟨j.val, Nat.lt_of_lt_of_le j.isLt hs⟩ j.isLt]
        rfl
      · unfold shiftPairClauses at hP
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hP
        dsimp only [evalLayerPred]
        rw [packPairVec_left, packPairVec_right]
        have htY : t.val + s < k := by omega
        have hEq := hPair ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le k s)⟩ htY
        rw [hEq]
        cases x ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le k s)⟩ <;> rfl
    · unfold shiftHighXClauses at hH
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hH
      dsimp only [evalLayerPred]
      rw [packPairVec_left]
      have hGe : k - s ≤ (k - s) + j.val := Nat.le_add_right (k - s) j.val
      rw [hHigh ⟨(k - s) + j.val, by omega⟩ hGe]
      rfl

private theorem shiftBitPred_iff_bitValue :
    (s : Nat) → {k : Nat} → (hs : s ≤ k) → (x y : Fin k → Bool) →
      shiftBitPred s x y ↔ (toNatBits y = toNatBits x * (2 ^ s) ∧ toNatBits x * (2 ^ s) < 2 ^ k)
  | 0, k, _, x, y => by
    simp only [Nat.pow_zero, Nat.mul_one]
    constructor
    · rintro ⟨_, hPair, _⟩
      have hyx : y = x := by
        funext t
        have h := hPair t (by omega)
        exact (congrArg y (Fin.ext (Nat.add_zero t.val))).symm.trans h
      subst hyx
      exact ⟨rfl, toNatBits_lt_two_pow_local y⟩
    · rintro ⟨hNat, _⟩
      have hyx : y = x := toNatBits_inj_local hNat
      subst hyx
      refine ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun t ht => ?_, fun t ht => ?_⟩
      · exact congrArg y (Fin.ext (Nat.add_zero t.val))
      · exact absurd ht (Nat.not_le.mpr (by rw [Nat.sub_zero]; exact t.isLt))
  | s + 1, 0, hs, _, _ => absurd hs (Nat.not_succ_le_zero s)
  | s + 1, k' + 1, hs, x, y => by
    have hs' : s ≤ k' := Nat.le_of_succ_le_succ hs
    let xInit : Fin k' → Bool := initFin x
    let yTail : Fin k' → Bool := tailFin y
    have hStepPred :
        shiftBitPred (s + 1) x y ↔
          (headFin y = false ∧ x ⟨k', Nat.lt_succ_self k'⟩ = false ∧ shiftBitPred s xInit yTail) := by
      constructor
      · rintro ⟨hLow, hPair, hHigh⟩
        refine ⟨hLow ⟨0, Nat.zero_lt_succ k'⟩ (Nat.zero_lt_succ s),
                hHigh ⟨k', Nat.lt_succ_self k'⟩ (by dsimp only; omega),
                ?_, ?_, ?_⟩
        · intro j hj
          exact hLow ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Nat.succ_lt_succ hj)
        · intro t ht
          have h := hPair ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ (by dsimp only; omega)
          exact (congrArg y (Fin.ext (by dsimp only; omega))).trans h
        · intro t ht
          exact hHigh ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ (by dsimp only; omega)
      · rintro ⟨hy0, hxk, hLow', hPair', hHigh'⟩
        refine ⟨?_, ?_, ?_⟩
        · intro ⟨jv, hjLt⟩ hjS
          cases jv with
          | zero => exact hy0
          | succ j' => exact hLow' ⟨j', Nat.lt_of_succ_lt_succ hjLt⟩ (Nat.lt_of_succ_lt_succ hjS)
        · intro t ht
          have htLt : t.val < k' := by omega
          have htS : t.val + s < k' := by omega
          have h := hPair' ⟨t.val, htLt⟩ htS
          exact (congrArg y (Fin.ext (by dsimp only; omega))).trans h
        · intro ⟨tv, htv⟩ hGe
          if hEqK : tv = k' then
            subst hEqK; exact hxk
          else
            have htLt : tv < k' := by omega
            exact hHigh' ⟨tv, htLt⟩ (by dsimp only at hGe ⊢; omega)
    rw [hStepPred, shiftBitPred_iff_bitValue s hs' xInit yTail]
    have hY : toNatBits y = (if headFin y then 1 else 0) + 2 * toNatBits yTail := rfl
    have hX : toNatBits x = toNatBits xInit + (if x ⟨k', Nat.lt_succ_self k'⟩ then 2 ^ k' else 0) :=
      toNatBits_init x
    have hPowS : 2 ^ (s + 1) = 2 ^ s * 2 := Nat.pow_succ 2 s
    have hPowK : 2 ^ (k' + 1) = 2 ^ k' * 2 := Nat.pow_succ 2 k'
    have hPosS : 0 < 2 ^ s := two_pow_pos_local s
    constructor
    · rintro ⟨hy0, hxk, hNat', hLt'⟩
      rw [hY, hy0, hX, hxk, hPowS, hPowK]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero]
      constructor
      · rw [hNat', Nat.mul_comm 2 (toNatBits xInit * 2 ^ s), Nat.mul_assoc]
      · rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hLt' (by decide)
    · rintro ⟨hEq, hLt⟩
      rw [hY] at hEq
      rw [hX, hPowS] at hEq hLt
      rw [hPowK] at hLt
      have hMulLt : (toNatBits xInit + (if x ⟨k', Nat.lt_succ_self k'⟩ then 2 ^ k' else 0)) * 2 ^ s <
          2 ^ k' := by
        have h1 : (toNatBits xInit + (if x ⟨k', Nat.lt_succ_self k'⟩ then 2 ^ k' else 0)) * 2 ^ s * 2 <
            2 ^ k' * 2 := by
          rwa [Nat.mul_assoc]
        omega
      have hxk : x ⟨k', Nat.lt_succ_self k'⟩ = false := by
        cases hBit : x ⟨k', Nat.lt_succ_self k'⟩ with
        | false => rfl
        | true =>
          rw [hBit] at hMulLt
          simp only [↓reduceIte] at hMulLt
          have hGe1 : 1 ≤ 2 ^ s := hPosS
          have hGe2 : 2 ^ k' ≤ (toNatBits xInit + 2 ^ k') * 2 ^ s :=
            Nat.le_trans (Nat.le_add_left (2 ^ k') (toNatBits xInit))
              (Nat.le_mul_of_pos_right _ hPosS)
          exact absurd hMulLt (Nat.not_lt.mpr hGe2)
      rw [hxk] at hEq hMulLt
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hEq hMulLt
      have hEq' : (if headFin y then 1 else 0) + 2 * toNatBits yTail =
          (if false then 1 else 0) + 2 * (toNatBits xInit * 2 ^ s) := by
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        rw [hEq, ← Nat.mul_assoc, Nat.mul_comm (toNatBits xInit * 2 ^ s) 2]
      obtain ⟨hy0, hTailEq⟩ := bit_twice_inj_local hEq'
      exact ⟨hy0, hxk, hTailEq, hMulLt⟩

/-- **Arithmetic Equivalence of Width-1 `powerOfTwoShiftMbp` (`powerOfTwoShiftMbp_bitValue_iff`):**
Over any non-trivial commutative ring `R`, `powerOfTwoShiftMbp C s hs` evaluates to `C.one` on
Boolean vectors `(x, y)` iff `toNatBits y = toNatBits x * 2^s` without `k`-bit overflow. -/
theorem powerOfTwoShiftMbp_bitValue_iff {R : Type u} (C : CommRingModel R)
    (hNonTriv : C.one ≠ C.zero) {k : Nat} (s : Nat) (hs : s ≤ k)
    (x y : Fin k → Bool) :
    evalBool2 C (powerOfTwoShiftMbp C s hs) x y = C.one ↔
      (toNatBits y = toNatBits x * (2 ^ s) ∧ toNatBits x * (2 ^ s) < 2 ^ k) :=
  (powerOfTwoShiftMbp_evalBool_eq_one_iff C hNonTriv s hs x y).trans
    ((shiftClauses_iff_shiftBitPred s hs x y).trans (shiftBitPred_iff_bitValue s hs x y))

/-! ### 4.4 Width-1 XOR-Displacement Bundle `xorDisplaceMbp` (`y == x ⊕ μ`) -/

/-- Read each matched pair in one layer. The output bit at i must equal input bit σ i.
For σ = id this tests equality. For σ = Fin.rev it tests bit reversal. -/
@[expose] def bitPermuteMbp {R : Type u} (C : CommRingModel R) {k : Nat}
    (σ : Fin k → Fin k) : MBP R (k + k) 1 where
  u := fun _ => C.one
  layers := ((finRange k).map fun t =>
    PredClause.pair (leftCoord (σ t)) (rightCoord t) (fun a b => a == b)).map
      (compilePredLayer C)
  v := fun _ => C.one

theorem bitPermuteMbp_isReadOnce {R : Type u} (C : CommRingModel R) {k : Nat}
    (σ : Fin k → Fin k) (hσ : ∀ i j, σ i = σ j → i = j) :
    (bitPermuteMbp C σ).IsReadOnce := by
  unfold MBP.IsReadOnce bitPermuteMbp
  dsimp only
  rw [layersVars_compile_pair C (fun i => leftCoord (σ i)) rightCoord
    (fun _ a b => a == b) (finRange k)]
  exact nodup_pairCollect _ _ (fun i j h => hσ i j (leftCoord_inj _ _ h))
    rightCoord_inj (fun i j => leftCoord_ne_rightCoord (σ i) j) (nodup_finRange k)

theorem bitPermuteMbp_evalBool {R : Type u} (C : CommRingModel R) {k : Nat}
    (σ : Fin k → Fin k) (x y : Fin k → Bool) :
    evalBool2 C (bitPermuteMbp C σ) x y =
      C.ofBool ((finRange k).all fun i => x (σ i) == y i) := by
  unfold evalBool2 evalBool bitPermuteMbp
  dsimp only
  change vecDot C
    (evalLayersBool C (fun _ : Fin 1 => C.ofBool true) _ (packPairVec x y))
    (fun _ : Fin 1 => C.one) = _
  rw [evalLayersBool_compilePredLayers C _ true (packPairVec x y)]
  dsimp only [vecDot, finSum, headFin, tailFin]
  rw [Bool.true_and, C.mul_one, C.add_zero]
  apply congrArg C.ofBool
  simp only [List.all_map, Function.comp_def, evalLayerPred, packPairVec_left, packPairVec_right]

theorem bitPermuteMbp_reversal_witness :
    (bitPermuteMbp intRingModel (Fin.rev : Fin 3 → Fin 3)).IsReadOnce :=
  bitPermuteMbp_isReadOnce _ _ (fun i j h => by
    have hv := congrArg Fin.val h
    simp only [Fin.rev] at hv
    exact Fin.ext (by omega))


/-- Width-1 (`w = 1`) scheduled XOR-displacement MBP checking `∀ t : Fin k, y t = xor (x t) (μ t)`:
`0` carry state, `1` multiplication per bit! -/
@[expose] def xorDisplaceMbp {R : Type u} (C : CommRingModel R) {k : Nat}
    (μ : Fin k → Bool) : MBP R (k + k) 1 where
  u      := fun _ => C.one
  layers := ((finRange k).map fun t =>
              PredClause.pair (leftCoord t) (rightCoord t) (fun α β => β == xor α (μ t))).map
              (compilePredLayer C)
  v      := fun _ => C.one

theorem xorDisplaceMbp_isReadOnce {R : Type u} (C : CommRingModel R) {k : Nat}
    (μ : Fin k → Bool) : (xorDisplaceMbp C μ).IsReadOnce := by
  unfold MBP.IsReadOnce xorDisplaceMbp
  dsimp only
  rw [layersVars_compile_pair C leftCoord rightCoord (fun t α β => β == xor α (μ t)) (finRange k)]
  exact nodup_pairCollect leftCoord rightCoord leftCoord_inj rightCoord_inj
    leftCoord_ne_rightCoord (nodup_finRange k)

/-- Closed-form Boolean evaluation of width-1 `xorDisplaceMbp`. -/
theorem xorDisplaceMbp_evalBool {R : Type u} (C : CommRingModel R) {k : Nat}
    (μ x y : Fin k → Bool) :
    evalBool2 C (xorDisplaceMbp C μ) x y =
      C.ofBool ((finRange k).all fun t => y t == xor (x t) (μ t)) := by
  unfold evalBool2 evalBool xorDisplaceMbp
  dsimp only
  change vecDot C
    (evalLayersBool C (fun _ : Fin 1 => C.ofBool true) _ (packPairVec x y))
    (fun _ : Fin 1 => C.one) = _
  rw [evalLayersBool_compilePredLayers C _ true (packPairVec x y)]
  dsimp only [vecDot, finSum, headFin, tailFin]
  rw [Bool.true_and, C.mul_one, C.add_zero]
  refine congrArg C.ofBool ?_
  have hAllMap : ∀ l : List (Fin k),
      (l.map fun t =>
        PredClause.pair (leftCoord t) (rightCoord t) (fun α β => β == xor α (μ t))).all
        (evalLayerPred (packPairVec x y)) =
      l.all (fun t => y t == xor (x t) (μ t)) := by
    intro l
    induction l with
    | nil => rfl
    | cons t ts ih =>
      dsimp only [List.map, List.all, evalLayerPred]
      rw [packPairVec_left, packPairVec_right, ih]
  exact hAllMap (finRange k)

/-- **Exact Boolean Characterization of Width-1 `xorDisplaceMbp` (`xorDisplaceMbp_evalBool_eq_one_iff`).** -/
theorem xorDisplaceMbp_evalBool_eq_one_iff {R : Type u} (C : CommRingModel R)
    (hNonTriv : C.one ≠ C.zero) {k : Nat} (μ x y : Fin k → Bool) :
    evalBool2 C (xorDisplaceMbp C μ) x y = C.one ↔
      ∀ t : Fin k, y t = xor (x t) (μ t) := by
  rw [xorDisplaceMbp_evalBool C μ x y]
  cases hAll : (finRange k).all (fun t => y t == xor (x t) (μ t)) with
  | true =>
    dsimp only [CommRingModel.ofBool, ↓reduceIte]
    have hBits := (list_all_eq_true_iff (fun t => y t == xor (x t) (μ t)) (finRange k)).mp hAll
    refine ⟨fun _ t => ?_, fun _ => rfl⟩
    have ht := hBits t (mem_finRange t)
    cases hy : y t <;> cases hx : xor (x t) (μ t) <;>
      first | rfl | (rw [hy, hx] at ht; cases ht)
  | false =>
    dsimp only [CommRingModel.ofBool, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun h => absurd h.symm hNonTriv, fun hEq => ?_⟩
    have hTrue : (finRange k).all (fun t => y t == xor (x t) (μ t)) = true := by
      apply (list_all_eq_true_iff _ _).mpr
      intro t _
      rw [hEq t]
      cases xor (x t) (μ t) <;> rfl
    rw [hAll] at hTrue
    cases hTrue

/-! ### 4.5 Width-1 Bit-Staged Butterfly Transpose & Width-1 Full Scheduled Matrix Transpose -/

/-- Basis mask $e_{\text{stage}} \cdot \text{offDiag}$ selecting bit `stage` on off-diagonal butterfly slices. -/
@[expose] def stageBasisMask {k : Nat} (stage : Fin k) (offDiag : Bool) : Fin k → Bool :=
  fun t => offDiag && decide (t = stage)

/-- **Width-1 (`w = 1`) Bit-Staged Matrix-Transpose Step (`bitSwapTransposeMbp`).** -/
@[expose] def bitSwapTransposeMbp {R : Type u} (C : CommRingModel R) {k : Nat}
    (stage : Fin k) (offDiag : Bool) : MBP R (k + k) 1 :=
  xorDisplaceMbp C (stageBasisMask stage offDiag)

theorem bitSwapTransposeMbp_isReadOnce {R : Type u} (C : CommRingModel R) {k : Nat}
    (stage : Fin k) (offDiag : Bool) : (bitSwapTransposeMbp C stage offDiag).IsReadOnce :=
  xorDisplaceMbp_isReadOnce C (stageBasisMask stage offDiag)

/-- **Exact Boolean Characterization of Width-1 `bitSwapTransposeMbp`.** -/
theorem bitSwapTransposeMbp_evalBool_eq_one_iff {R : Type u} (C : CommRingModel R)
    (hNonTriv : C.one ≠ C.zero) {k : Nat} (stage : Fin k) (offDiag : Bool)
    (x y : Fin k → Bool) :
    evalBool2 C (bitSwapTransposeMbp C stage offDiag) x y = C.one ↔
      ∀ t : Fin k, y t = xor (x t) (offDiag && decide (t = stage)) :=
  xorDisplaceMbp_evalBool_eq_one_iff C hNonTriv (stageBasisMask stage offDiag) x y

/-- Execute one width-1 butterfly bit-swap stage on `(row, col)` at coordinate `stage`. -/
@[expose] def butterflyStageSwap {k : Nat} (stage : Fin k)
    (row col : Fin k → Bool) : (Fin k → Bool) × (Fin k → Bool) :=
  let offDiag := xor (row stage) (col stage)
  let mask    := stageBasisMask stage offDiag
  (fun t => xor (row t) (mask t), fun t => xor (col t) (mask t))

theorem butterflyStageSwap_swaps_bit {R : Type u} (C : CommRingModel R) {k : Nat}
    (stage : Fin k) (row col : Fin k → Bool) :
    let offDiag := xor (row stage) (col stage)
    let (row', col') := butterflyStageSwap stage row col
    evalBool2 C (bitSwapTransposeMbp C stage offDiag) row row' = C.one ∧
    evalBool2 C (bitSwapTransposeMbp C stage offDiag) col col' = C.one ∧
    row' stage = col stage ∧
    col' stage = row stage ∧
    (∀ t : Fin k, t ≠ stage → row' t = row t ∧ col' t = col t) := by
  dsimp only [butterflyStageSwap, bitSwapTransposeMbp]
  have hAccept : ∀ v : Fin k → Bool,
      evalBool2 C (xorDisplaceMbp C (stageBasisMask stage (xor (row stage) (col stage))))
        v (fun t => xor (v t) (stageBasisMask stage (xor (row stage) (col stage)) t)) = C.one := by
    intro v
    rw [xorDisplaceMbp_evalBool]
    have hAll : ((finRange k).all fun t =>
        xor (v t) (stageBasisMask stage (xor (row stage) (col stage)) t) ==
        xor (v t) (stageBasisMask stage (xor (row stage) (col stage)) t)) = true := by
      apply (list_all_eq_true_iff _ _).mpr
      intro t _
      cases xor (v t) (stageBasisMask stage (xor (row stage) (col stage)) t) <;> rfl
    rw [hAll]
    rfl
  refine ⟨hAccept row, hAccept col, ?_, ?_, ?_⟩
  · dsimp only [stageBasisMask]
    simp only [decide_true, Bool.and_true]
    cases row stage <;> cases col stage <;> rfl
  · dsimp only [stageBasisMask]
    simp only [decide_true, Bool.and_true]
    cases row stage <;> cases col stage <;> rfl
  · intro t hNe
    dsimp only [stageBasisMask]
    simp only [hNe, decide_false, Bool.and_false]
    cases row t <;> cases col t <;> exact ⟨rfl, rfl⟩

/-- Run `n` butterfly bit-swap stages (`0 .. n-1`) for `n ≤ k`. -/
@[expose] def runTransposeStages {k : Nat} :
    (n : Nat) → (hn : n ≤ k) → (Fin k → Bool) → (Fin k → Bool) →
      (Fin k → Bool) × (Fin k → Bool)
  | 0, _, row, col => (row, col)
  | n + 1, hn, row, col =>
    let (rPrev, cPrev) := runTransposeStages n (Nat.le_of_succ_le hn) row col
    butterflyStageSwap ⟨n, hn⟩ rPrev cPrev

private theorem runTransposeStages_prefix {k : Nat} :
    (n : Nat) → (hn : n ≤ k) → (row col : Fin k → Bool) →
    ∀ t : Fin k,
      (t.val < n →
        (runTransposeStages n hn row col).1 t = col t ∧
        (runTransposeStages n hn row col).2 t = row t) ∧
      (n ≤ t.val →
        (runTransposeStages n hn row col).1 t = row t ∧
        (runTransposeStages n hn row col).2 t = col t)
  | 0, _, _, _, t =>
    ⟨fun h => absurd h (Nat.not_lt_zero t.val), fun _ => ⟨rfl, rfl⟩⟩
  | n + 1, hn, row, col, t => by
    let prev := runTransposeStages n (Nat.le_of_succ_le hn) row col
    have ih := runTransposeStages_prefix n (Nat.le_of_succ_le hn) row col
    have hSwap := butterflyStageSwap_swaps_bit intRingModel ⟨n, hn⟩ prev.1 prev.2
    dsimp only [runTransposeStages]
    constructor
    · intro hlt
      if hEq : t.val = n then
        have hFinEq : t = ⟨n, hn⟩ := Fin.ext hEq
        subst hFinEq
        obtain ⟨hPrevR, hPrevC⟩ := (ih ⟨n, hn⟩).2 (Nat.le_refl n)
        exact ⟨hSwap.2.2.1.trans hPrevC, hSwap.2.2.2.1.trans hPrevR⟩
      else
        have hLtN : t.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hEq
        have hFinNe : t ≠ ⟨n, hn⟩ := fun e => hEq (congrArg Fin.val e)
        obtain ⟨hKeepR, hKeepC⟩ := hSwap.2.2.2.2 t hFinNe
        obtain ⟨hPrevR, hPrevC⟩ := (ih t).1 hLtN
        exact ⟨hKeepR.trans hPrevR, hKeepC.trans hPrevC⟩
    · intro hge
      have hGtN : n < t.val := hge
      have hFinNe : t ≠ ⟨n, hn⟩ := fun e => Nat.ne_of_gt hGtN (congrArg Fin.val e)
      obtain ⟨hKeepR, hKeepC⟩ := hSwap.2.2.2.2 t hFinNe
      obtain ⟨hPrevR, hPrevC⟩ := (ih t).2 (Nat.le_of_lt hGtN)
      exact ⟨hKeepR.trans hPrevR, hKeepC.trans hPrevC⟩

/-- **Full $k$-Stage Width-1 Butterfly Matrix Transpose (`fullBitStagedTranspose_sound`).** -/
theorem fullBitStagedTranspose_sound {k : Nat} (row col : Fin k → Bool) :
    runTransposeStages k (Nat.le_refl k) row col = (col, row) := by
  have hAll := runTransposeStages_prefix k (Nat.le_refl k) row col
  apply Prod.ext
  · funext t; exact ((hAll t).1 t.isLt).1
  · funext t; exact ((hAll t).1 t.isLt).2

/-- Constructive `Bool` equality predicate on `Fin m → Bool` (`0 Classical.choice`). -/
@[expose] def boolVecEqB {m : Nat} (a b : Fin m → Bool) : Bool :=
  (finRange m).all fun i => a i == b i

private theorem boolVecEqB_eq_true_iff {m : Nat} (a b : Fin m → Bool) :
    boolVecEqB a b = true ↔ a = b := by
  unfold boolVecEqB
  rw [list_all_eq_true_iff]
  constructor
  · intro hAll
    funext i
    exact beq_iff_eq.mp (hAll i (mem_finRange i))
  · intro hEq i _
    rw [hEq]
    cases b i <;> rfl

private theorem packPairVec_eta {α : Type u} {k : Nat} (xy : Fin (k + k) → α) :
    packPairVec (fun t => xy (leftCoord t)) (fun t => xy (rightCoord t)) = xy := by
  funext ⟨i, hi⟩
  unfold packPairVec leftCoord rightCoord
  if hlt : i < k then
    simp only [hlt, ↓reduceDIte]
  else
    simp only [hlt, ↓reduceDIte]
    have hge : k ≤ i := Nat.le_of_not_lt hlt
    have hAdd : k + (i - k) = i := by
      rw [Nat.add_comm]
      exact Nat.sub_add_cancel hge
    exact congrArg xy (Fin.ext hAdd)

/-- Read-once paired clauses for the full $2^m \times 2^m$ matrix transpose
`(row, col) ↦ (row', col') = (col, row)` over `4m = (m + m) + (m + m)` coordinates:
first `m` pairs check `col'_i == row_i`, next `m` pairs check `row'_i == col_i`. -/
@[expose] def transposeRowColClauses (m : Nat) : List (PredClause ((m + m) + (m + m))) :=
  ((finRange m).map fun i =>
    PredClause.pair (leftCoord (leftCoord i)) (rightCoord (rightCoord i)) (fun α β => β == α)) ++
  ((finRange m).map fun i =>
    PredClause.pair (leftCoord (rightCoord i)) (rightCoord (leftCoord i)) (fun α β => β == α))

/-- **Single Width-1 (`w = 1`) Paired Full Matrix Transpose MBP (`fullMatrixTransposeMbp`):**
Realizes the full $2^m \times 2^m$ matrix transpose `(row, col) ↦ (row', col') = (col, row)` in
**one single width-1 read-once MBP** using `2m` paired equality layers (`0` carry/buffer state!). -/
@[expose] def fullMatrixTransposeMbp {R : Type u} (C : CommRingModel R) (m : Nat) :
    MBP R ((m + m) + (m + m)) 1 where
  u      := fun _ => C.one
  layers := (transposeRowColClauses m).map (compilePredLayer C)
  v      := fun _ => C.one

/-- `fullMatrixTransposeMbp` is Read-Once (`VecNodup (layersVars ...)`). -/
theorem fullMatrixTransposeMbp_isReadOnce {R : Type u} (C : CommRingModel R) (m : Nat) :
    (fullMatrixTransposeMbp C m).IsReadOnce := by
  unfold MBP.IsReadOnce fullMatrixTransposeMbp transposeRowColClauses
  dsimp only
  let ll : Fin m → Fin ((m + m) + (m + m)) := fun i => leftCoord (leftCoord i)
  let rr : Fin m → Fin ((m + m) + (m + m)) := fun i => rightCoord (rightCoord i)
  let lr : Fin m → Fin ((m + m) + (m + m)) := fun i => leftCoord (rightCoord i)
  let rl : Fin m → Fin ((m + m) + (m + m)) := fun i => rightCoord (leftCoord i)
  rw [List.map_append, layersVars_append,
      layersVars_compile_pair C ll rr (fun _ α β => β == α) (finRange m),
      layersVars_compile_pair C lr rl (fun _ α β => β == α) (finRange m)]
  have h1 : VecNodup (pairCollect ll rr (finRange m)) :=
    nodup_pairCollect ll rr
      (fun a b h => leftCoord_inj a b (leftCoord_inj _ _ h))
      (fun a b h => rightCoord_inj a b (rightCoord_inj _ _ h))
      (fun a b => leftCoord_ne_rightCoord _ _)
      (nodup_finRange m)
  have h2 : VecNodup (pairCollect lr rl (finRange m)) :=
    nodup_pairCollect lr rl
      (fun a b h => rightCoord_inj a b (leftCoord_inj _ _ h))
      (fun a b h => leftCoord_inj a b (rightCoord_inj _ _ h))
      (fun a b => leftCoord_ne_rightCoord _ _)
      (nodup_finRange m)
  refine vecNodup_append h1 h2 (fun q hq1 hq2 => ?_)
  obtain ⟨a, _, ha⟩ := mem_pairCollect ll rr hq1
  obtain ⟨b, _, hb⟩ := mem_pairCollect lr rl hq2
  rcases ha with rfl | rfl <;> rcases hb with hEq | hEq
  · exact leftCoord_ne_rightCoord a b (leftCoord_inj _ _ hEq)
  · exact leftCoord_ne_rightCoord _ _ hEq
  · exact leftCoord_ne_rightCoord _ _ hEq.symm
  · exact leftCoord_ne_rightCoord b a (rightCoord_inj _ _ hEq).symm

/-- Closed-form Boolean evaluation of width-1 `fullMatrixTransposeMbp` on packed `(row, col)` and `(row', col')`. -/
theorem fullMatrixTransposeMbp_evalBool {R : Type u} (C : CommRingModel R) (m : Nat)
    (xy xy' : Fin (m + m) → Bool) :
    evalBool2 C (fullMatrixTransposeMbp C m) xy xy' =
      C.ofBool (boolVecEqB (fun i => xy' (rightCoord i)) (fun i => xy (leftCoord i)) &&
                boolVecEqB (fun i => xy' (leftCoord i)) (fun i => xy (rightCoord i))) := by
  unfold evalBool2 evalBool fullMatrixTransposeMbp transposeRowColClauses
  dsimp only
  change vecDot C
    (evalLayersBool C (fun _ : Fin 1 => C.ofBool true) _ (packPairVec xy xy'))
    (fun _ : Fin 1 => C.one) = _
  rw [evalLayersBool_compilePredLayers C _ true (packPairVec xy xy')]
  dsimp only [vecDot, finSum, headFin, tailFin]
  rw [Bool.true_and, C.mul_one, C.add_zero]
  refine congrArg C.ofBool ?_
  rw [List.all_append]
  have hAllMap : ∀ (f₁ f₂ : Fin m → Fin ((m + m) + (m + m))) (l : List (Fin m)),
      (l.map fun i => PredClause.pair (f₁ i) (f₂ i) (fun α β => β == α)).all
        (evalLayerPred (packPairVec xy xy')) =
      l.all (fun i => packPairVec xy xy' (f₂ i) == packPairVec xy xy' (f₁ i)) := by
    intro f₁ f₂ l
    induction l with
    | nil => rfl
    | cons i is ih =>
      dsimp only [List.map, List.all, evalLayerPred]
      rw [ih]
  rw [hAllMap _ _ (finRange m), hAllMap _ _ (finRange m)]
  unfold boolVecEqB
  congr 1
  · refine congrArg (fun p => (finRange m).all p) ?_
    funext i
    rw [packPairVec_left, packPairVec_right]
  · refine congrArg (fun p => (finRange m).all p) ?_
    funext i
    rw [packPairVec_left, packPairVec_right]

/-- **Exact Boolean Characterization of Width-1 `fullMatrixTransposeMbp` (`fullMatrixTransposeMbp_evalBool_eq_one_iff`):**
Evaluates to `C.one` iff `row' = col ∧ col' = row` (and `C.zero` otherwise). -/
theorem fullMatrixTransposeMbp_evalBool_eq_one_iff {R : Type u} (C : CommRingModel R)
    (hNonTriv : C.one ≠ C.zero) (m : Nat) (row col row' col' : Fin m → Bool) :
    evalBool2 C (fullMatrixTransposeMbp C m) (packPairVec row col) (packPairVec row' col') = C.one ↔
      (row' = col ∧ col' = row) := by
  rw [fullMatrixTransposeMbp_evalBool C m (packPairVec row col) (packPairVec row' col')]
  have h1 : (fun i => packPairVec row' col' (rightCoord i)) = col' := by
    funext i; exact packPairVec_right row' col' i
  have h2 : (fun i => packPairVec row col (leftCoord i)) = row := by
    funext i; exact packPairVec_left row col i
  have h3 : (fun i => packPairVec row' col' (leftCoord i)) = row' := by
    funext i; exact packPairVec_left row' col' i
  have h4 : (fun i => packPairVec row col (rightCoord i)) = col := by
    funext i; exact packPairVec_right row col i
  rw [h1, h2, h3, h4]
  cases hB : (boolVecEqB col' row && boolVecEqB row' col) with
  | true =>
    dsimp only [CommRingModel.ofBool, ↓reduceIte]
    have ⟨hCR, hRC⟩ := Bool.and_eq_true _ _ |>.mp hB
    exact ⟨fun _ => ⟨(boolVecEqB_eq_true_iff row' col).mp hRC,
                     (boolVecEqB_eq_true_iff col' row).mp hCR⟩, fun _ => rfl⟩
  | false =>
    dsimp only [CommRingModel.ofBool, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun h => absurd h.symm hNonTriv, fun ⟨hRC, hCR⟩ => ?_⟩
    have hT : (boolVecEqB col' row && boolVecEqB row' col) = true := by
      rw [(boolVecEqB_eq_true_iff col' row).mpr hCR,
          (boolVecEqB_eq_true_iff row' col).mpr hRC]
      rfl
    rw [hB] at hT
    cases hT

/-- Complement characterization: `fullMatrixTransposeMbp` evaluates to `C.zero` off the transpose graph. -/
theorem fullMatrixTransposeMbp_evalBool_eq_zero_of_ne {R : Type u} (C : CommRingModel R)
    (m : Nat) (row col row' col' : Fin m → Bool)
    (hNe : ¬ (row' = col ∧ col' = row)) :
    evalBool2 C (fullMatrixTransposeMbp C m) (packPairVec row col) (packPairVec row' col') = C.zero := by
  rw [fullMatrixTransposeMbp_evalBool C m (packPairVec row col) (packPairVec row' col')]
  have h1 : (fun i => packPairVec row' col' (rightCoord i)) = col' := by
    funext i; exact packPairVec_right row' col' i
  have h2 : (fun i => packPairVec row col (leftCoord i)) = row := by
    funext i; exact packPairVec_left row col i
  have h3 : (fun i => packPairVec row' col' (leftCoord i)) = row' := by
    funext i; exact packPairVec_left row' col' i
  have h4 : (fun i => packPairVec row col (rightCoord i)) = col := by
    funext i; exact packPairVec_right row col i
  rw [h1, h2, h3, h4]
  cases hB : (boolVecEqB col' row && boolVecEqB row' col) with
  | false => rfl
  | true =>
    have ⟨hCR, hRC⟩ := Bool.and_eq_true _ _ |>.mp hB
    exact False.elim (hNe ⟨(boolVecEqB_eq_true_iff row' col).mp hRC,
                           (boolVecEqB_eq_true_iff col' row).mp hCR⟩)

/-- **Exact $O(m)$ Fast-MLE Contraction for Width-1 `fullMatrixTransposeMbp` (`fullMatrixTransposeMbp_evalMleFast2_eq_mle2`):**
Via `mbp_evalMleFast_eq_mle2`, evaluates the exact multilinear extension of the $2^m \times 2^m$
matrix transpose indicator in `2m` scalar width-1 steps over any `CommRingModel R`. -/
theorem fullMatrixTransposeMbp_evalMleFast2_eq_mle2 {R : Type u} (C : CommRingModel R)
    (m : Nat) (r s : Fin (m + m) → R) :
    evalMleFast2 C (fullMatrixTransposeMbp C m) r s =
      mle2 C (fun xy xy' =>
        C.ofBool (boolVecEqB (fun i => xy' (rightCoord i)) (fun i => xy (leftCoord i)) &&
                  boolVecEqB (fun i => xy' (leftCoord i)) (fun i => xy (rightCoord i)))) r s := by
  rw [mbp_evalMleFast_eq_mle2 C (fullMatrixTransposeMbp C m) (fullMatrixTransposeMbp_isReadOnce C m) r s]
  refine congrArg (fun fn => mle2 C fn r s) ?_
  funext xy xy'
  exact fullMatrixTransposeMbp_evalBool C m xy xy'

/-- Closed concrete witness establishing `MBP.IsReadOnce` on width-1 `fullMatrixTransposeMbp` (`m = 2`). -/
theorem fullMatrixTransposeMbp_isReadOnce_witness :
    (fullMatrixTransposeMbp intRingModel 2).IsReadOnce :=
  fullMatrixTransposeMbp_isReadOnce intRingModel 2

/-- Closed concrete witness establishing `MBP.IsReadOnce` on a 2-bit `prefixLtMbp`. -/
theorem prefixLtMbp_isReadOnce_witness :
    (prefixLtMbp intRingModel (fun _ : Fin 2 => true)).IsReadOnce :=
  prefixLtMbp_isReadOnce intRingModel (fun _ : Fin 2 => true)

end Aurora.Proof.MBP

end
