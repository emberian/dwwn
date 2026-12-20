module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.MBP
public import Aurora.Proof.PresSquares
import all Aurora.Prelude.ArrayInduction

/-!
# `Aurora.Proof.JaggedLayout` — Width-3 Jagged Placement, `hplan` Planner, `TensorLayout ↪ MBP`, & Compiled `UInt64`-Scratch MBP Kernel

Extends `Aurora.Proof.MBP` and `Aurora.Proof.PresSquares` (`0` Mathlib, `aurora-lint`-gated) with the four load-bearing layout and evaluation engines of the
Unified Proof Machine. Type-valued definitions avoid `Classical.choice`. Proofs in `Prop` may use classical reasoning.

1. **Exact Width-3 Jagged Contiguous Interval Placement (`jaggedIntervalMbp`)**:
   Realizes `[toNatBits x < live ∧ toNatBits y = off + toNatBits x]` in **1 Read-Once Scheduled MBP
   of exact state width `w = 3`** per segment (instead of `popcount(live)` binary-digit pieces!).
   Exploits the 1D 2-threshold partition law on `x_low ∈ [0, 2^t)`: carry `c_t` (`x_low + off_low ≥ 2^t`)
   and prefix-lt `lt_t` (`x_low < live_low`) partition `[0, 2^t)` into at most **3** intervals,
   allowing `(c = false, lt = false)` and `(c = true, lt = true)` to share state `0` via the
   compile-time bit predicate `strictGtCut off live t`.

2. **Pure-Lean Deterministic Jagged Placement Planner (`planJaggedSegments`, Discharging `hplan`)**:
   Packs ragged segments with power-of-two alignments into `[0, 2^k)` in pure constructive Lean,
   proving `planJaggedSegments_inBounds`, `planJaggedSegments_aligned`,
   **`planJaggedSegments_pairwise_disjoint`** (`FlatCSound`'s `hplan` hypothesis), and
   `planJaggedSegments_mbp_mutual_exclusion`.

3. **`TensorLayout ↪ MBP` (*Accelerator-Layout-IS-Proof-Layout*) & OBDD Order Compatibility**:
   - Constructive $O(b^3)$ $\mathbb{F}_2$ Gauss-Jordan solver `f2Factorize` returning either a
     certified left-inverse `{Minv // Minv * B = I}` (`detF2 B = true`) or a certified non-zero
     kernel vector `{v // v ≠ 0 ∧ B v = 0}` (`detF2 B = false`), proving
     **`checkZeroBankConflict_iff_injective`** and extracting concrete colliding warp threads when
     `detF2 = false`.
   - **`distributedLayout_mle_pullback`**: proves $\widetilde{T \circ \mathcal{L}}(r) = \widetilde{T}(P_\pi^\top r^{(c)})$
     for every bijective distributed register/thread/warp layout over any `CommRingModel R`, plus
     `xorSwizzle2BitMbp` for XOR SRAM bank swizzles.
   - **OBDD Variable-Order Compatibility (`ordersCompatible`, `hadamardStutteredMbp`)**: proves
     Kronecker/Hadamard closure of Read-Once MBPs with skipped coordinates and aligned pairs, and refutes
     incompatible schedules (`incompatible_orders_rejected`).

4. **One Generic Compiled `UInt64`-Scratch `MBP` Kernel (`MbpScratchOps`, `evalCompiledMbp_eq_mle`)**:
   Evaluates any sparse deterministic `0/1` scheduled MBP over an append-only `UInt64`-indexed
   scratch arena in `≤ w` muls/layer (unary) and `≤ 1 + 3w` muls/layer (pair, `≤ 1 + 2w` when
   functional in $y$) via a 1-mul 4-weight bilinear basis and `isZero`-skip `mulzH`, proved sound
   **once** against `mle` (`evalCompiledMbp_eq_mle`).
-/

public section

namespace Aurora.Proof.JaggedLayout

open Aurora.Prelude
open Aurora.Proof.MBP

universe u

/-! ## 1. Constructive Binary Valuation Bounds & Prefix Decomposition Helpers (`0 Classical.choice`) -/

private theorem two_pow_pos : (n : Nat) → 0 < 2 ^ n
  | 0 => Nat.zero_lt_one
  | n + 1 => by
    rw [Nat.pow_succ]
    exact Nat.mul_pos (two_pow_pos n) (by decide)

theorem toNatBits_lt_two_pow : {k : Nat} → (x : Fin k → Bool) → toNatBits x < 2 ^ k
  | 0, _ => Nat.zero_lt_one
  | k + 1, x => by
    unfold toNatBits
    have ih := toNatBits_lt_two_pow (tailFin x)
    have hb : (if headFin x then 1 else 0) < 2 := by cases headFin x <;> decide
    have h1 : (if headFin x then 1 else 0) + 2 * toNatBits (tailFin x) <
        2 + 2 * toNatBits (tailFin x) :=
      Nat.add_lt_add_right hb _
    have hm : 2 * (toNatBits (tailFin x) + 1) ≤ 2 * 2 ^ k :=
      Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt ih)
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (2 * _) 2,
        Nat.mul_comm 2 (2 ^ k), ← Nat.pow_succ] at hm
    exact Nat.lt_of_lt_of_le h1 hm

private theorem bit_twice_inj {b₁ b₂ : Bool} {a₁ a₂ : Nat}
    (h : (if b₁ then 1 else 0) + 2 * a₁ = (if b₂ then 1 else 0) + 2 * a₂) :
    b₁ = b₂ ∧ a₁ = a₂ := by
  have hMod : ((if b₁ then 1 else 0) + a₁ * 2) % 2 = ((if b₂ then 1 else 0) + a₂ * 2) % 2 := by
    rw [Nat.mul_comm a₁ 2, Nat.mul_comm a₂ 2, h]
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hMod
  have hb : b₁ = b₂ := by
    cases b₁ <;> cases b₂ <;> first | rfl | cases hMod
  subst hb
  have hCancel := Nat.add_left_cancel h
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hCancel⟩

theorem toNatBits_inj : {k : Nat} → {x y : Fin k → Bool} → toNatBits x = toNatBits y → x = y
  | 0, _, _, _ => by
    funext i
    exact Fin.elim0 i
  | _ + 1, x, y, h => by
    unfold toNatBits at h
    obtain ⟨hHead, hTailNat⟩ := bit_twice_inj h
    have hTail : tailFin x = tailFin y := toNatBits_inj hTailNat
    rw [← consFin_eta x, ← consFin_eta y, hHead, hTail]

private theorem ite_pos {α : Sort _} {c : Prop} [inst : Decidable c] (h : c) (t e : α) :
    (if c then t else e) = t := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem ite_neg {α : Sort _} {c : Prop} [inst : Decidable c] (h : ¬ c) (t e : α) :
    (if c then t else e) = e := by
  cases inst with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

private theorem nat_beq_refl : (a : Nat) → Nat.beq a a = true
  | 0 => rfl
  | a + 1 => nat_beq_refl a

private theorem nat_beq_of_ne : {a b : Nat} → a ≠ b → Nat.beq a b = false
  | 0, 0, h => False.elim (h rfl)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => @nat_beq_of_ne a b (fun he => h (congrArg Nat.succ he))

@[expose] def optFinEq {w : Nat} : Option (Fin w) → Option (Fin w) → Bool
  | none => fun b => match b with
    | none => true
    | some _ => false
  | some x => fun b => match b with
    | none => false
    | some y => Nat.beq x.val y.val

private theorem optFin_beq_of_eq {w : Nat} {a b : Option (Fin w)} (h : a = b) :
    optFinEq a b = true := by
  subst h
  cases a with
  | none => rfl
  | some x => exact nat_beq_refl x.val

private theorem optFin_beq_of_ne {w : Nat} {a b : Option (Fin w)} (h : a ≠ b) :
    optFinEq a b = false := by
  cases a with
  | none =>
    cases b with
    | none => exact False.elim (h rfl)
    | some _ => rfl
  | some x =>
    cases b with
    | none => rfl
    | some y =>
      exact nat_beq_of_ne (fun hv => h (congrArg some (Fin.ext hv)))

/-- Extract bit `t` of natural number `n`. -/
@[expose] def testBitNat (n t : Nat) : Bool :=
  decide ((n / 2 ^ t) % 2 = 1)

theorem mod_two_pow_succ (n t : Nat) :
    n % 2 ^ (t + 1) = n % 2 ^ t + (if testBitNat n t then 2 ^ t else 0) := by
  unfold testBitNat
  let P := 2 ^ t
  have hPow : 2 ^ (t + 1) = P * 2 := Nat.pow_succ 2 t
  have hPos : 0 < P := two_pow_pos t
  have hRemLt : n % P < P := Nat.mod_lt n hPos
  have hDivMod : P * (n / P) + n % P = n := Nat.div_add_mod n P
  let q := n / P
  have hq : 2 * (q / 2) + q % 2 = q := Nat.div_add_mod q 2
  have hqLt : q % 2 < 2 := Nat.mod_lt q (by decide)
  rw [hPow]
  change n % (P * 2) = n % P + (if decide (q % 2 = 1) then P else 0)
  match hqRem : q % 2 with
  | 0 =>
    rw [hqRem] at hq
    simp only [Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hn : n = n % P + (q / 2) * (P * 2) := by
      calc n = P * q + n % P := hDivMod.symm
         _ = P * (2 * (q / 2) + 0) + n % P := congrArg (fun z => P * z + n % P) hq.symm
         _ = n % P + (q / 2) * (P * 2) := by
            rw [Nat.add_zero, Nat.add_comm, ← Nat.mul_assoc P 2 (q / 2),
                Nat.mul_comm (P * 2) (q / 2)]
    have hLt2 : n % P < P * 2 :=
      Nat.lt_of_lt_of_le hRemLt (Nat.le_mul_of_pos_right P (by decide))
    conv => lhs; rw [hn]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hLt2]
  | 1 =>
    rw [hqRem] at hq
    simp only [decide_true, ↓reduceIte]
    have hn : n = (n % P + P) + (q / 2) * (P * 2) := by
      calc n = P * q + n % P := hDivMod.symm
         _ = P * (2 * (q / 2) + 1) + n % P := congrArg (fun z => P * z + n % P) hq.symm
         _ = (n % P + P) + (q / 2) * (P * 2) := by
            rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc P 2 (q / 2),
                Nat.mul_comm (P * 2) (q / 2), Nat.add_assoc ((q / 2) * (P * 2)) P (n % P),
                Nat.add_comm P (n % P), Nat.add_comm ((q / 2) * (P * 2)) (n % P + P)]
    have hLt2 : n % P + P < P * 2 := by
      rw [Nat.mul_two]
      exact Nat.add_lt_add_right hRemLt P
    conv => lhs; rw [hn]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hLt2]
  | m + 2 =>
    rw [hqRem] at hqLt
    exact absurd hqLt (Nat.not_lt.mpr (Nat.le_add_left 2 m))

/-- Ordered prefix `[0, 1, ..., t - 1]` of `Fin k` for `t ≤ k`. -/
@[expose] def finPrefix (k : Nat) : (t : Nat) → t ≤ k → List (Fin k)
  | 0, _ => []
  | t + 1, ht => finPrefix k t (Nat.le_of_succ_le ht) ++ [⟨t, ht⟩]

theorem mem_finPrefix_lt {k : Nat} :
    (t : Nat) → (ht : t ≤ k) → ∀ j ∈ finPrefix k t ht, j.val < t
  | 0, _, _, h => by cases h
  | t + 1, ht, j, h => by
    unfold finPrefix at h
    rcases List.mem_append.mp h with hPre | hLast
    · exact Nat.lt_trans (mem_finPrefix_lt t (Nat.le_of_succ_le ht) j hPre) (Nat.lt_succ_self t)
    · rcases List.mem_singleton.mp hLast with rfl
      exact Nat.lt_succ_self t

private theorem vecNodup_append_singleton {α : Type} {l : List α} {x : α}
    (hl : VecNodup l) (hNot : x ∉ l) : VecNodup (l ++ [x]) := by
  induction hl with
  | nil => exact .cons (fun h => by cases h) .nil
  | @cons y ys hyNot _ ih =>
    refine .cons ?_ (ih (fun hx => hNot (.tail _ hx)))
    intro hIn
    rcases List.mem_append.mp hIn with hYs | hSing
    · exact hyNot hYs
    · rcases List.mem_singleton.mp hSing with rfl
      exact hNot (.head _)

theorem nodup_finPrefix (k : Nat) : (t : Nat) → (ht : t ≤ k) → VecNodup (finPrefix k t ht)
  | 0, _ => .nil
  | t + 1, ht =>
    vecNodup_append_singleton (nodup_finPrefix k t (Nat.le_of_succ_le ht)) (fun hIn =>
      Nat.lt_irrefl t (mem_finPrefix_lt t (Nat.le_of_succ_le ht) ⟨t, ht⟩ hIn))

/-- Low-`t`-bit integer valuation $\sum_{j < t} x_j \cdot 2^j$ for `t ≤ k`. -/
@[expose] def prefixBitsNat {k : Nat} (x : Fin k → Bool) : (t : Nat) → t ≤ k → Nat
  | 0, _ => 0
  | t + 1, ht =>
    prefixBitsNat x t (Nat.le_of_succ_le ht) + (if x ⟨t, ht⟩ then 2 ^ t else 0)

theorem prefixBitsNat_lt_two_pow {k : Nat} (x : Fin k → Bool) :
    (t : Nat) → (ht : t ≤ k) → prefixBitsNat x t ht < 2 ^ t
  | 0, _ => Nat.zero_lt_one
  | t + 1, ht => by
    unfold prefixBitsNat
    have ih := prefixBitsNat_lt_two_pow x t (Nat.le_of_succ_le ht)
    rw [Nat.pow_succ, Nat.mul_two]
    cases x ⟨t, ht⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)
    · simp only [↓reduceIte]
      exact Nat.add_lt_add_right ih (2 ^ t)

private theorem prefixBitsNat_cons {k : Nat} (b : Bool) (tl : Fin k → Bool) :
    (t : Nat) → (ht : t ≤ k) →
      prefixBitsNat (consFin b tl) (t + 1) (Nat.succ_le_succ ht) =
        (if b then 1 else 0) + 2 * prefixBitsNat tl t ht
  | 0, _ => by
    change 0 + (if b then 1 else 0) = (if b then 1 else 0) + 2 * 0
    rw [Nat.zero_add, Nat.mul_zero, Nat.add_zero]
  | t + 1, ht => by
    change prefixBitsNat (consFin b tl) (t + 1) (Nat.succ_le_succ (Nat.le_of_succ_le ht)) +
        (if consFin b tl ⟨t + 1, Nat.succ_le_succ ht⟩ then 2 ^ (t + 1) else 0) =
      (if b then 1 else 0) + 2 * (prefixBitsNat tl t (Nat.le_of_succ_le ht) +
        (if tl ⟨t, ht⟩ then 2 ^ t else 0))
    rw [prefixBitsNat_cons b tl t (Nat.le_of_succ_le ht)]
    have hAt : consFin b tl ⟨t + 1, Nat.succ_le_succ ht⟩ = tl ⟨t, ht⟩ := rfl
    rw [hAt, Nat.mul_add, Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, Nat.add_assoc]
    cases tl ⟨t, ht⟩ <;> simp

theorem prefixBitsNat_full : {k : Nat} → (x : Fin k → Bool) →
    prefixBitsNat x k (Nat.le_refl k) = toNatBits x
  | 0, _ => rfl
  | k + 1, x => by
    have hEta := consFin_eta x
    conv => lhs; rw [← hEta]
    rw [prefixBitsNat_cons (headFin x) (tailFin x) k (Nat.le_refl k),
        prefixBitsNat_full (tailFin x)]
    rfl

/-! ## 2. Exact Width-3 Jagged Contiguous Interval Placement (`jaggedIntervalMbp`) -/

/-- Static cut predicate indicating whether `off_low + live_low > 2^t`. -/
@[expose] def strictGtCut (off live t : Nat) : Bool :=
  decide (2 ^ t < off % 2 ^ t + live % 2 ^ t)

/-- Decode a width-3 state `q : Fin 3` into `(carry, lt) : Bool × Bool` at cut `sGt`. -/
@[expose] def decodeJaggedState (sGt : Bool) (q : Fin 3) : Bool × Bool :=
  match q.val with
  | 0 => if sGt then (true, true) else (false, false)
  | 1 => (false, true)
  | _ => (true, false)

/-- Encode `(carry, lt)` into `Option (Fin 3)` at cut `sGt`. -/
@[expose] def encodeJaggedState (sGt c lt : Bool) : Option (Fin 3) :=
  match c, lt with
  | false, true  => some ⟨1, by decide⟩
  | true,  false => some ⟨2, by decide⟩
  | false, false => if sGt then none else some ⟨0, by decide⟩
  | true,  true  => if sGt then some ⟨0, by decide⟩ else none

private theorem encode_decode_jagged (sGt c lt : Bool)
    (hFF : c = false → lt = false → sGt = false)
    (hTT : c = true → lt = true → sGt = true) :
    ∃ q : Fin 3, encodeJaggedState sGt c lt = some q ∧ decodeJaggedState sGt q = (c, lt) := by
  cases c <;> cases lt <;> cases sGt
  · exact ⟨⟨0, by decide⟩, rfl, rfl⟩
  · cases hFF rfl rfl
  · exact ⟨⟨1, by decide⟩, rfl, rfl⟩
  · exact ⟨⟨1, by decide⟩, rfl, rfl⟩
  · exact ⟨⟨2, by decide⟩, rfl, rfl⟩
  · exact ⟨⟨2, by decide⟩, rfl, rfl⟩
  · cases hTT rfl rfl
  · exact ⟨⟨0, by decide⟩, rfl, rfl⟩

/-- Deterministic width-3 bit-pair transition for `[x < live ∧ y = off + x]` at bit `t`. -/
@[expose] def jaggedStepDelta (off live t : Nat) (q : Fin 3) (α β : Bool) : Option (Fin 3) :=
  let (c, lt) := decodeJaggedState (strictGtCut off live t) q
  let sum := (if c then 1 else 0) + (if α then 1 else 0) + (if testBitNat off t then 1 else 0)
  if decide (sum % 2 = 1) == β then
    let c' := decide (2 ≤ sum)
    let lt' := nextTieBit lt α (testBitNat live t)
    encodeJaggedState (strictGtCut off live (t + 1)) c' lt'
  else
    none

/-- Convert a partial deterministic transition `Fin w → Option (Fin w)` into a `0/1` matrix. -/
@[expose] def deltaToMat {R : Type u} {w : Nat} (C : CommRingModel R)
    (d : Fin w → Option (Fin w)) : Fin w → Fin w → R :=
  fun i j => if d i = some j then C.one else C.zero

/-- Basis row vector `e_q` (or the zero vector when `opt = none`). -/
@[expose] def optBasisVec {R : Type u} {w : Nat} (C : CommRingModel R)
    (opt : Option (Fin w)) : Fin w → R :=
  fun i => if opt = some i then C.one else C.zero

private theorem finSum_const_zero {R : Type u} (C : CommRingModel R) :
    {w : Nat} → finSum C (fun _ : Fin w => C.zero) = C.zero
  | 0 => rfl
  | _ + 1 => by
    unfold finSum headFin tailFin
    rw [finSum_const_zero C, C.add_zero]

private theorem finSum_single_hit {R : Type u} (C : CommRingModel R) :
    {w : Nat} → (q : Fin w) → (g : Fin w → R) →
      finSum C (fun i => if i = q then g i else C.zero) = g q
  | 0, q, _ => Fin.elim0 q
  | w + 1, ⟨0, h0⟩, g => by
    unfold finSum headFin tailFin
    simp only [↓reduceIte]
    have hZero : (fun j : Fin w => if (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (w + 1)) = ⟨0, h0⟩
        then g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ else C.zero) = fun _ => C.zero := by
      funext j
      have hNe : (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (w + 1)) ≠ ⟨0, h0⟩ :=
        fun he => by cases congrArg Fin.val he
      simp only [hNe, ↓reduceIte]
    rw [hZero, finSum_const_zero C, C.add_zero]
  | w + 1, ⟨q' + 1, hq⟩, g => by
    unfold finSum headFin tailFin
    have hNe0 : (⟨0, Nat.zero_lt_succ w⟩ : Fin (w + 1)) ≠ ⟨q' + 1, hq⟩ :=
      fun he => by cases congrArg Fin.val he
    simp only [hNe0, ↓reduceIte]
    rw [C.zero_add]
    have hEqFn : (fun j : Fin w =>
        if (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (w + 1)) = ⟨q' + 1, hq⟩
        then g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ else C.zero) =
      (fun j : Fin w =>
        if j = ⟨q', Nat.lt_of_succ_lt_succ hq⟩
        then g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ else C.zero) := by
      funext j
      by_cases hj : j = ⟨q', Nat.lt_of_succ_lt_succ hq⟩
      · subst hj; simp
      · have hNot : ¬ ((⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (w + 1)) = ⟨q' + 1, hq⟩) :=
          fun he => hj (Fin.ext (Nat.succ.inj (congrArg Fin.val he)))
        simp [hNot, hj]
    rw [hEqFn, finSum_single_hit C ⟨q', Nat.lt_of_succ_lt_succ hq⟩]

private theorem vecMat_optBasisVec_delta {R : Type u} {w : Nat} (C : CommRingModel R)
    (opt : Option (Fin w)) (d : Fin w → Option (Fin w)) :
    vecMat C (optBasisVec C opt) (deltaToMat C d) = optBasisVec C (opt.bind d) := by
  funext j
  unfold vecMat optBasisVec deltaToMat
  cases opt with
  | none =>
    simp only [reduceCtorEq, ↓reduceIte, C.zero_mul, Option.bind]
    exact finSum_const_zero C
  | some q =>
    simp only [Option.bind]
    have hFn : (fun i : Fin w =>
        C.mul (if (some q : Option (Fin w)) = some i then C.one else C.zero)
              (if d i = some j then C.one else C.zero)) =
      (fun i : Fin w => if i = q then (if d i = some j then C.one else C.zero) else C.zero) := by
      funext i
      if hiq : i = q then
        subst hiq
        simp only [↓reduceIte, C.one_mul]
      else
        have hNe : (some q : Option (Fin w)) ≠ some i := fun h => hiq (Option.some.inj h).symm
        simp only [hNe, hiq, ↓reduceIte, C.zero_mul]
    rw [hFn, finSum_single_hit C q]

private theorem vecDot_optBasisVec {R : Type u} {w : Nat} (C : CommRingModel R)
    (opt : Option (Fin w)) (target : Fin w) :
    vecDot C (optBasisVec C opt) (optBasisVec C (some target)) =
      (if opt = some target then C.one else C.zero) := by
  unfold vecDot optBasisVec
  cases opt with
  | none =>
    simp only [reduceCtorEq, ↓reduceIte, C.zero_mul]
    exact finSum_const_zero C
  | some q =>
    have hFn : (fun i : Fin w =>
        C.mul (if (some q : Option (Fin w)) = some i then C.one else C.zero)
              (if (some target : Option (Fin w)) = some i then C.one else C.zero)) =
      (fun i : Fin w => if i = q then (if (some i : Option (Fin w)) = some target then C.one else C.zero) else C.zero) := by
      funext i
      if hiq : i = q then
        rw [hiq]
        by_cases hqt : q = target
        · rw [hqt]; simp only [↓reduceIte, C.one_mul]
        · have h1 : (some target : Option (Fin w)) ≠ some q := fun h => hqt (Option.some.inj h).symm
          have h2 : (some q : Option (Fin w)) ≠ some target := Ne.symm h1
          simp only [h1, h2, ↓reduceIte, C.mul_zero]
      else
        have hNe : (some q : Option (Fin w)) ≠ some i := fun h => hiq (Option.some.inj h).symm
        simp only [hNe, hiq, ↓reduceIte, C.zero_mul]
    rw [hFn, finSum_single_hit C q]

/-- Equality pair transition on state `0` inside width `3` (used when `live = 2^k` and `off = 0`). -/
@[expose] def eqState0Delta (q : Fin 3) (α β : Bool) : Option (Fin 3) :=
  if q.val = 0 && α == β then some ⟨0, by decide⟩ else none

/-- **Exact Width-3 (`w = 3`) Jagged Contiguous Interval Placement MBP (`jaggedIntervalMbp`):**
Recognizes `[toNatBits x < live ∧ toNatBits y = off + toNatBits x]` on `k`-bit `(x, y)` for any
`off + live ≤ 2 ^ k` in **one single width-3 Read-Once Scheduled MBP** (`1` term per segment!). -/
@[expose] def jaggedIntervalMbp {R : Type u} (C : CommRingModel R) {k : Nat}
    (off live : Nat) (_hFit : off + live ≤ 2 ^ k) : MBP R (k + k) 3 :=
  if live = 0 then
    { u := fun _ => C.zero
      layers := (finPrefix k k (Nat.le_refl k)).map fun t =>
        Layer.pair (leftCoord t) (rightCoord t) (fun _ _ _ _ => C.zero)
      v := optBasisVec C (some ⟨1, by decide⟩) }
  else if live = 2 ^ k then
    { u := optBasisVec C (some ⟨0, by decide⟩)
      layers := (finPrefix k k (Nat.le_refl k)).map fun t =>
        Layer.pair (leftCoord t) (rightCoord t) (fun α β => deltaToMat C (fun q => eqState0Delta q α β))
      v := optBasisVec C (some ⟨0, by decide⟩) }
  else
    { u := optBasisVec C (some ⟨0, by decide⟩)
      layers := (finPrefix k k (Nat.le_refl k)).map fun t =>
        Layer.pair (leftCoord t) (rightCoord t)
          (fun α β => deltaToMat C (fun q => jaggedStepDelta off live t.val q α β))
      v := optBasisVec C (some ⟨1, by decide⟩) }

private theorem layersVars_map_pair {R : Type u} {k w : Nat}
    (matFn : Fin k → Bool → Bool → Fin w → Fin w → R) :
    (l : List (Fin k)) →
      layersVars (l.map fun t => Layer.pair (leftCoord t) (rightCoord t) (matFn t)) =
      pairCollect leftCoord rightCoord l
  | [] => rfl
  | t :: ts => by
    dsimp only [List.map, layersVars, Layer.vars, List.cons_append, List.nil_append, pairCollect]
    rw [layersVars_map_pair matFn ts]

private theorem mem_pairCollect_lr {k : Nat} :
    {l : List (Fin k)} → {z : Fin (k + k)} →
      z ∈ pairCollect leftCoord rightCoord l →
      ∃ t ∈ l, z = leftCoord t ∨ z = rightCoord t
  | [], _, h => by cases h
  | a :: as, z, hz => by
    rcases List.mem_cons.mp hz with rfl | h2
    · exact ⟨a, .head _, .inl rfl⟩
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact ⟨a, .head _, .inr rfl⟩
      · obtain ⟨t, ht, hor⟩ := mem_pairCollect_lr h3
        exact ⟨t, .tail _ ht, hor⟩

private theorem nodup_pairCollect_lr {k : Nat} :
    {l : List (Fin k)} → VecNodup l → VecNodup (pairCollect leftCoord rightCoord l)
  | [], .nil => .nil
  | x :: xs, .cons hNot hTl => by
    refine .cons ?_ (.cons ?_ (nodup_pairCollect_lr hTl))
    · intro hm
      rcases List.mem_cons.mp hm with h12 | hRest
      · exact leftCoord_ne_rightCoord x x h12
      · obtain ⟨y, hyIn, hOr⟩ := mem_pairCollect_lr hRest
        rcases hOr with hEq | hEq
        · exact hNot (leftCoord_inj x y hEq ▸ hyIn)
        · exact leftCoord_ne_rightCoord x y hEq
    · intro hRest
      obtain ⟨y, hyIn, hOr⟩ := mem_pairCollect_lr hRest
      rcases hOr with hEq | hEq
      · exact leftCoord_ne_rightCoord y x hEq.symm
      · exact hNot (rightCoord_inj x y hEq ▸ hyIn)

theorem jaggedIntervalMbp_isReadOnce {R : Type u} (C : CommRingModel R) {k : Nat}
    (off live : Nat) (hFit : off + live ≤ 2 ^ k) :
    (jaggedIntervalMbp C off live hFit).IsReadOnce := by
  unfold MBP.IsReadOnce jaggedIntervalMbp
  split
  · dsimp only
    rw [layersVars_map_pair]
    exact nodup_pairCollect_lr (nodup_finPrefix k k (Nat.le_refl k))
  · split
    · dsimp only
      rw [layersVars_map_pair]
      exact nodup_pairCollect_lr (nodup_finPrefix k k (Nat.le_refl k))
    · dsimp only
      rw [layersVars_map_pair]
      exact nodup_pairCollect_lr (nodup_finPrefix k k (Nat.le_refl k))

private theorem evalLayersBool_append_one {R : Type u} {n w : Nat} (C : CommRingModel R)
    (ls : List (Layer R n w)) (last : Layer R n w) (u : Fin w → R) (z : Fin n → Bool) :
    evalLayersBool C u (ls ++ [last]) z =
      evalLayersBool C (evalLayersBool C u ls z) [last] z := by
  induction ls generalizing u with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | unary idx mat => exact ih _
    | pair i₁ i₂ mat => exact ih _

private theorem nextTieBit_lt_prefix {xp lp : Nat} (t : Nat)
    (hxp : xp < 2 ^ t) (hlp : lp < 2 ^ t) (α lb : Bool) :
    nextTieBit (decide (xp < lp)) α lb =
      decide (xp + (if α then 2 ^ t else 0) < lp + (if lb then 2 ^ t else 0)) := by
  cases α <;> cases lb <;> simp only [nextTieBit, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  · symm
    exact decide_eq_true (Nat.lt_of_lt_of_le hxp (Nat.le_add_left (2 ^ t) lp))
  · symm
    exact decide_eq_false (Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_lt hlp) (Nat.le_add_left (2 ^ t) xp)))
  · by_cases h : xp < lp
    · rw [decide_eq_true h, decide_eq_true (Nat.add_lt_add_right h (2 ^ t))]
    · rw [decide_eq_false h, decide_eq_false (fun hAdd => h (Nat.lt_of_add_lt_add_right hAdd))]

/-- Exact prefix state reached after `t` bits of `jaggedIntervalMbp`. -/
@[expose] def expectedJaggedOpt {k : Nat} (off live : Nat) (x y : Fin k → Bool)
    (t : Nat) (ht : t ≤ k) : Option (Fin 3) :=
  let xp := prefixBitsNat x t ht
  let yp := prefixBitsNat y t ht
  let op := off % 2 ^ t
  if yp = (xp + op) % 2 ^ t then
    encodeJaggedState (strictGtCut off live t) (decide (2 ^ t ≤ xp + op)) (decide (xp < live % 2 ^ t))
  else
    none

private theorem expectedJaggedOpt_valid_state {k : Nat} (off live : Nat) (x y : Fin k → Bool)
    (t : Nat) (ht : t ≤ k)
    (hMatch : prefixBitsNat y t ht = (prefixBitsNat x t ht + off % 2 ^ t) % 2 ^ t) :
    ∃ q : Fin 3,
      expectedJaggedOpt off live x y t ht = some q ∧
      decodeJaggedState (strictGtCut off live t) q =
        (decide (2 ^ t ≤ prefixBitsNat x t ht + off % 2 ^ t),
         decide (prefixBitsNat x t ht < live % 2 ^ t)) := by
  unfold expectedJaggedOpt
  dsimp only
  simp only [hMatch, ↓reduceIte]
  apply encode_decode_jagged
  · intro hcF hltF
    unfold strictGtCut
    have h1 : prefixBitsNat x t ht + off % 2 ^ t < 2 ^ t :=
      Nat.lt_of_not_le (of_decide_eq_false hcF)
    have h2 : live % 2 ^ t ≤ prefixBitsNat x t ht :=
      Nat.le_of_not_lt (of_decide_eq_false hltF)
    have hSumLe : off % 2 ^ t + live % 2 ^ t ≤ 2 ^ t := by
      have h3 : live % 2 ^ t + off % 2 ^ t ≤ prefixBitsNat x t ht + off % 2 ^ t :=
        Nat.add_le_add_right h2 _
      rw [Nat.add_comm] at h3
      exact Nat.le_of_lt (Nat.lt_of_le_of_lt h3 h1)
    exact decide_eq_false (Nat.not_lt.mpr hSumLe)
  · intro hcT hltT
    unfold strictGtCut
    have h1 : 2 ^ t ≤ prefixBitsNat x t ht + off % 2 ^ t := of_decide_eq_true hcT
    have h2 : prefixBitsNat x t ht < live % 2 ^ t := of_decide_eq_true hltT
    have hSumGt : 2 ^ t < off % 2 ^ t + live % 2 ^ t := by
      have h3 : prefixBitsNat x t ht + off % 2 ^ t < live % 2 ^ t + off % 2 ^ t :=
        Nat.add_lt_add_right h2 _
      rw [Nat.add_comm (live % 2 ^ t)] at h3
      exact Nat.lt_of_le_of_lt h1 h3
    exact decide_eq_true hSumGt

private theorem jaggedStepDelta_preserves_expected {k : Nat} (off live : Nat)
    (x y : Fin k → Bool) (t : Nat) (ht : t + 1 ≤ k) :
    (expectedJaggedOpt off live x y t (Nat.le_of_succ_le ht)).bind
      (fun q => jaggedStepDelta off live t q (x ⟨t, ht⟩) (y ⟨t, ht⟩)) =
    expectedJaggedOpt off live x y (t + 1) ht := by
  let ht0 := Nat.le_of_succ_le ht
  let xp := prefixBitsNat x t ht0
  let yp := prefixBitsNat y t ht0
  let op := off % 2 ^ t
  let lp := live % 2 ^ t
  let P := 2 ^ t
  have hPosP : 0 < P := two_pow_pos t
  have hxpLt : xp < P := prefixBitsNat_lt_two_pow x t ht0
  have hypLt : yp < P := prefixBitsNat_lt_two_pow y t ht0
  have hopLt : op < P := Nat.mod_lt off hPosP
  have hlpLt : lp < P := Nat.mod_lt live hPosP
  by_cases hMatch : yp = (xp + op) % P
  · obtain ⟨q, hOptQ, hDecQ⟩ := expectedJaggedOpt_valid_state off live x y t ht0 hMatch
    rw [hOptQ]
    simp only [Option.bind, jaggedStepDelta, hDecQ]
    let c := decide (P ≤ xp + op)
    let sum := (if c then 1 else 0) + (if x ⟨t, ht⟩ then 1 else 0) + (if testBitNat off t then 1 else 0)
    have hBounds : xp + op < P + P := Nat.add_lt_add hxpLt hopLt
    have hXpOp : xp + op = yp + (if c then P else 0) := by
      by_cases hc : P ≤ xp + op
      · have hcT : c = true := decide_eq_true hc
        have hSubLt : (xp + op) - P < P := Nat.sub_lt_left_of_lt_add hc hBounds
        have hDecomp : xp + op = ((xp + op) - P) + 1 * P := by
          rw [Nat.one_mul, Nat.sub_add_cancel hc]
        have hMod : (xp + op) % P = (xp + op) - P := by
          conv => lhs; rw [hDecomp]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hSubLt]
        rw [hcT, hMatch, hMod]
        simp only [↓reduceIte]
        exact (Nat.sub_add_cancel hc).symm
      · have hcF : c = false := decide_eq_false hc
        have hLtP : xp + op < P := Nat.lt_of_not_le hc
        have hMod : (xp + op) % P = xp + op := Nat.mod_eq_of_lt hLtP
        rw [hcF, hMatch, hMod]
        simp
    have hNextSum :
        prefixBitsNat x (t + 1) ht + off % 2 ^ (t + 1) = yp + sum * P := by
      change (xp + (if x ⟨t, ht⟩ then P else 0)) + off % 2 ^ (t + 1) = yp + sum * P
      rw [mod_two_pow_succ off t]
      change (xp + (if x ⟨t, ht⟩ then P else 0)) + (op + (if testBitNat off t then P else 0)) =
        yp + sum * P
      have hSumExpand : sum * P =
          (if c then P else 0) + (if x ⟨t, ht⟩ then P else 0) +
          (if testBitNat off t then P else 0) := by
        dsimp only [sum]
        rw [Nat.add_mul, Nat.add_mul]
        cases c <;> cases x ⟨t, ht⟩ <;> cases testBitNat off t <;> simp
      rw [hSumExpand]
      calc (xp + (if x ⟨t, ht⟩ then P else 0)) + (op + (if testBitNat off t then P else 0))
         = (xp + op) + (if x ⟨t, ht⟩ then P else 0) + (if testBitNat off t then P else 0) := by
            rw [Nat.add_assoc xp _ (op + _), ← Nat.add_assoc _ op _,
                Nat.add_comm (if x ⟨t, ht⟩ then P else 0) op,
                Nat.add_assoc op _ _, ← Nat.add_assoc xp op _, ← Nat.add_assoc (xp + op) _ _]
       _ = (yp + (if c then P else 0)) + (if x ⟨t, ht⟩ then P else 0) + (if testBitNat off t then P else 0) := by
          rw [hXpOp]
       _ = yp + ((if c then P else 0) + (if x ⟨t, ht⟩ then P else 0) + (if testBitNat off t then P else 0)) := by
          rw [Nat.add_assoc (yp + _) _ _, Nat.add_assoc yp _ _, ← Nat.add_assoc (if c then P else 0) _ _]
    have hPowSucc : 2 ^ (t + 1) = P * 2 := Nat.pow_succ 2 t
    have hSumDiv : 2 * (sum / 2) + sum % 2 = sum := Nat.div_add_mod sum 2
    have hRem2Lt : sum % 2 < 2 := Nat.mod_lt sum (by decide)
    have hYpRemLt : yp + (sum % 2) * P < P * 2 := by
      have h1 : (sum % 2) * P ≤ 1 * P :=
        Nat.mul_le_mul_right P (Nat.le_of_lt_succ hRem2Lt)
      rw [Nat.one_mul] at h1
      rw [Nat.mul_two]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hypLt _) (Nat.add_le_add_left h1 P)
    have hModNext :
        (prefixBitsNat x (t + 1) ht + off % 2 ^ (t + 1)) % 2 ^ (t + 1) =
          yp + (sum % 2) * P := by
      rw [hNextSum, hPowSucc]
      have hDecomp : yp + sum * P = (yp + (sum % 2) * P) + (sum / 2) * (P * 2) := by
        calc yp + sum * P
           = yp + (2 * (sum / 2) + sum % 2) * P :=
              congrArg (fun z => yp + z * P) hSumDiv.symm
         _ = (yp + (sum % 2) * P) + (sum / 2) * (P * 2) := by
            rw [Nat.add_mul]
            have hm : 2 * (sum / 2) * P = (sum / 2) * (P * 2) := by
              rw [Nat.mul_comm 2 (sum / 2), Nat.mul_assoc (sum / 2) 2 P, Nat.mul_comm 2 P]
            rw [hm, Nat.add_comm ((sum / 2) * (P * 2)) ((sum % 2) * P), ← Nat.add_assoc]
      rw [hDecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hYpRemLt]
    have hCarryNext :
        decide (2 ^ (t + 1) ≤ prefixBitsNat x (t + 1) ht + off % 2 ^ (t + 1)) =
          decide (2 ≤ sum) := by
      rw [hNextSum, hPowSucc]
      by_cases hs2 : 2 ≤ sum
      · rw [decide_eq_true hs2]
        refine decide_eq_true ?_
        have hM : 2 * P ≤ sum * P := Nat.mul_le_mul_right P hs2
        rw [Nat.mul_comm P 2]
        exact Nat.le_trans hM (Nat.le_add_left (sum * P) yp)
      · rw [decide_eq_false hs2]
        have hs1 : sum ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_le hs2)
        have hM : sum * P ≤ 1 * P := Nat.mul_le_mul_right P hs1
        rw [Nat.one_mul] at hM
        have hLt2 : yp + sum * P < P * 2 := by
          rw [Nat.mul_two]
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hypLt _) (Nat.add_le_add_left hM P)
        exact decide_eq_false (Nat.not_le.mpr hLt2)
    have hLtNext :
        nextTieBit (decide (xp < lp)) (x ⟨t, ht⟩) (testBitNat live t) =
          decide (prefixBitsNat x (t + 1) ht < live % 2 ^ (t + 1)) := by
      change nextTieBit (decide (xp < lp)) (x ⟨t, ht⟩) (testBitNat live t) =
        decide (xp + (if x ⟨t, ht⟩ then 2 ^ t else 0) < live % 2 ^ (t + 1))
      rw [mod_two_pow_succ live t]
      exact nextTieBit_lt_prefix t hxpLt hlpLt (x ⟨t, ht⟩) (testBitNat live t)
    unfold expectedJaggedOpt
    dsimp only
    rw [hModNext]
    have hYpNext : prefixBitsNat y (t + 1) ht = yp + (if y ⟨t, ht⟩ then 1 else 0) * P := by
      change yp + (if y ⟨t, ht⟩ then P else 0) = yp + (if y ⟨t, ht⟩ then 1 else 0) * P
      cases y ⟨t, ht⟩ <;> simp
    rw [hYpNext]
    by_cases hBit : (decide (sum % 2 = 1) == y ⟨t, ht⟩) = true
    · rw [ite_pos hBit]
      have hBitEq : (if y ⟨t, ht⟩ then 1 else 0) = sum % 2 := by
        match hm : sum % 2, hy : y ⟨t, ht⟩ with
        | 0, false => rfl
        | 1, true => rfl
        | 0, true => rw [hm, hy] at hBit; cases hBit
        | 1, false => rw [hm, hy] at hBit; cases hBit
        | m + 2, _ =>
          rw [hm] at hRem2Lt
          exact absurd hRem2Lt (Nat.not_lt.mpr (Nat.le_add_left 2 m))
      have hEqY : yp + (if y ⟨t, ht⟩ then 1 else 0) * P = yp + (sum % 2) * P := by
        rw [hBitEq]
      rw [ite_pos hEqY, hCarryNext, hLtNext]
    · rw [ite_neg hBit]
      have hBitNe : (if y ⟨t, ht⟩ then 1 else 0) ≠ sum % 2 := by
        match hm : sum % 2, hy : y ⟨t, ht⟩ with
        | 0, false => rw [hm, hy] at hBit; exact absurd rfl hBit
        | 1, true => rw [hm, hy] at hBit; exact absurd rfl hBit
        | 0, true => decide
        | 1, false => decide
        | m + 2, _ =>
          rw [hm] at hRem2Lt
          exact absurd hRem2Lt (Nat.not_lt.mpr (Nat.le_add_left 2 m))
      have hNeY : yp + (if y ⟨t, ht⟩ then 1 else 0) * P ≠ yp + (sum % 2) * P := by
        intro hEq
        exact hBitNe (Nat.eq_of_mul_eq_mul_right hPosP (Nat.add_left_cancel hEq))
      exact (ite_neg hNeY _ _).symm
  · have hNone : expectedJaggedOpt off live x y t ht0 = none := by
      unfold expectedJaggedOpt
      dsimp only
      exact ite_neg hMatch _ _
    rw [hNone]
    simp only [Option.bind]
    unfold expectedJaggedOpt
    dsimp only
    have hStillMismatch :
        prefixBitsNat y (t + 1) ht ≠
          (prefixBitsNat x (t + 1) ht + off % 2 ^ (t + 1)) % 2 ^ (t + 1) := by
      intro hEqNext
      have hMod2t :
          (prefixBitsNat y (t + 1) ht) % P =
            ((prefixBitsNat x (t + 1) ht + off % 2 ^ (t + 1)) % 2 ^ (t + 1)) % P :=
        congrArg (· % P) hEqNext
      have hPowDvd : P ∣ 2 ^ (t + 1) := ⟨2, Nat.pow_succ 2 t⟩
      rw [Nat.mod_mod_of_dvd _ hPowDvd] at hMod2t
      have hYMod : (prefixBitsNat y (t + 1) ht) % P = yp := by
        change (yp + (if y ⟨t, ht⟩ then P else 0)) % P = yp
        cases y ⟨t, ht⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact Nat.mod_eq_of_lt hypLt
        · simp only [↓reduceIte]
          have h1P : yp + P = yp + 1 * P := by rw [Nat.one_mul]
          rw [h1P, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hypLt]
      have hXOMod : (prefixBitsNat x (t + 1) ht + off % 2 ^ (t + 1)) % P = (xp + op) % P := by
        change ((xp + (if x ⟨t, ht⟩ then P else 0)) + off % 2 ^ (t + 1)) % P = (xp + op) % P
        rw [mod_two_pow_succ off t]
        change ((xp + (if x ⟨t, ht⟩ then P else 0)) + (op + (if testBitNat off t then P else 0))) % P =
          (xp + op) % P
        let kMult := (if x ⟨t, ht⟩ then 1 else 0) + (if testBitNat off t then 1 else 0)
        have hRearr :
            (xp + (if x ⟨t, ht⟩ then P else 0)) + (op + (if testBitNat off t then P else 0)) =
              (xp + op) + kMult * P := by
          have hkM : kMult * P = (if x ⟨t, ht⟩ then P else 0) + (if testBitNat off t then P else 0) := by
            dsimp only [kMult]
            rw [Nat.add_mul]
            cases x ⟨t, ht⟩ <;> cases testBitNat off t <;> simp
          rw [hkM, Nat.add_assoc xp _ (op + _), ← Nat.add_assoc _ op _,
              Nat.add_comm (if x ⟨t, ht⟩ then P else 0) op,
              Nat.add_assoc op _ _, ← Nat.add_assoc xp op _]
        rw [hRearr, Nat.add_mul_mod_self_right]
      rw [hYMod, hXOMod] at hMod2t
      exact hMatch hMod2t
    exact (ite_neg hStillMismatch _ _).symm

private theorem evalLayersBool_jaggedPrefix {R : Type u} (C : CommRingModel R) {k : Nat}
    (off live : Nat) (x y : Fin k → Bool) :
    (t : Nat) → (ht : t ≤ k) →
      evalLayersBool C (optBasisVec C (some ⟨0, by decide⟩))
        ((finPrefix k t ht).map fun j =>
          Layer.pair (leftCoord j) (rightCoord j)
            (fun α β => deltaToMat C (fun q => jaggedStepDelta off live j.val q α β)))
        (packPairVec x y) =
      optBasisVec C (expectedJaggedOpt off live x y t ht)
  | 0, _ => by
    unfold finPrefix expectedJaggedOpt prefixBitsNat strictGtCut encodeJaggedState
    dsimp only [List.map, evalLayersBool, Nat.pow_zero]
    simp only [Nat.mod_one]
    rfl
  | t + 1, ht => by
    unfold finPrefix
    rw [List.map_append]
    dsimp only [List.map]
    rw [evalLayersBool_append_one,
        evalLayersBool_jaggedPrefix C off live x y t (Nat.le_of_succ_le ht)]
    dsimp only [evalLayersBool]
    rw [packPairVec_left, packPairVec_right,
        vecMat_optBasisVec_delta C, jaggedStepDelta_preserves_expected off live x y t ht]

private theorem evalLayersBool_eqState0Prefix {R : Type u} (C : CommRingModel R) {k : Nat}
    (x y : Fin k → Bool) :
    (t : Nat) → (ht : t ≤ k) →
      evalLayersBool C (optBasisVec C (some ⟨0, by decide⟩))
        ((finPrefix k t ht).map fun j =>
          Layer.pair (leftCoord j) (rightCoord j)
            (fun α β => deltaToMat C (fun q => eqState0Delta q α β)))
        (packPairVec x y) =
      optBasisVec C (if prefixBitsNat x t ht = prefixBitsNat y t ht then some ⟨0, by decide⟩ else none)
  | 0, _ => by
    unfold finPrefix prefixBitsNat
    rfl
  | t + 1, ht => by
    unfold finPrefix
    rw [List.map_append]
    dsimp only [List.map]
    rw [evalLayersBool_append_one,
        evalLayersBool_eqState0Prefix C x y t (Nat.le_of_succ_le ht)]
    dsimp only [evalLayersBool]
    rw [packPairVec_left, packPairVec_right, vecMat_optBasisVec_delta C]
    refine congrArg (optBasisVec C) ?_
    let ht0 := Nat.le_of_succ_le ht
    have hxp : prefixBitsNat x t ht0 < 2 ^ t := prefixBitsNat_lt_two_pow x t ht0
    have hyp : prefixBitsNat y t ht0 < 2 ^ t := prefixBitsNat_lt_two_pow y t ht0
    by_cases hPre : prefixBitsNat x t ht0 = prefixBitsNat y t ht0
    · rw [ite_pos hPre]
      dsimp only [Option.bind, eqState0Delta]
      change (if (true && x ⟨t, ht⟩ == y ⟨t, ht⟩) = true then some (⟨0, by decide⟩ : Fin 3) else none) =
        (if prefixBitsNat x t ht0 + (if x ⟨t, ht⟩ then 2 ^ t else 0) =
            prefixBitsNat y t ht0 + (if y ⟨t, ht⟩ then 2 ^ t else 0)
         then some (⟨0, by decide⟩ : Fin 3) else none)
      rw [hPre]
      cases hx : x ⟨t, ht⟩ <;> cases hy : y ⟨t, ht⟩
      · change some (⟨0, by decide⟩ : Fin 3) =
          if prefixBitsNat y t ht0 + 0 = prefixBitsNat y t ht0 + 0 then some ⟨0, by decide⟩ else none
        exact (ite_pos rfl _ _).symm
      · change (none : Option (Fin 3)) =
          if prefixBitsNat y t ht0 + 0 = prefixBitsNat y t ht0 + 2 ^ t then some ⟨0, by decide⟩ else none
        have hNe : prefixBitsNat y t ht0 + 0 ≠ prefixBitsNat y t ht0 + 2 ^ t := by
          rw [Nat.add_zero]
          exact Nat.ne_of_lt (Nat.lt_add_of_pos_right (two_pow_pos t))
        exact (ite_neg hNe _ _).symm
      · change (none : Option (Fin 3)) =
          if prefixBitsNat y t ht0 + 2 ^ t = prefixBitsNat y t ht0 + 0 then some ⟨0, by decide⟩ else none
        have hNe : prefixBitsNat y t ht0 + 2 ^ t ≠ prefixBitsNat y t ht0 + 0 := by
          rw [Nat.add_zero]
          exact Ne.symm (Nat.ne_of_lt (Nat.lt_add_of_pos_right (two_pow_pos t)))
        exact (ite_neg hNe _ _).symm
      · change some (⟨0, by decide⟩ : Fin 3) =
          if prefixBitsNat y t ht0 + 2 ^ t = prefixBitsNat y t ht0 + 2 ^ t then some ⟨0, by decide⟩ else none
        exact (ite_pos rfl _ _).symm
    · rw [ite_neg hPre]
      dsimp only [Option.bind]
      change (none : Option (Fin 3)) =
        (if prefixBitsNat x t ht0 + (if x ⟨t, ht⟩ then 2 ^ t else 0) =
            prefixBitsNat y t ht0 + (if y ⟨t, ht⟩ then 2 ^ t else 0)
         then some (⟨0, by decide⟩ : Fin 3) else none)
      have hNeNext :
          prefixBitsNat x t ht0 + (if x ⟨t, ht⟩ then 2 ^ t else 0) ≠
          prefixBitsNat y t ht0 + (if y ⟨t, ht⟩ then 2 ^ t else 0) := by
        cases x ⟨t, ht⟩ <;> cases y ⟨t, ht⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact hPre
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hxp (Nat.le_add_left (2 ^ t) _))
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact Ne.symm (Nat.ne_of_lt (Nat.lt_of_lt_of_le hyp (Nat.le_add_left (2 ^ t) _)))
        · simp only [↓reduceIte]
          intro hEq; exact hPre (Nat.add_right_cancel hEq)
      exact (ite_neg hNeNext _ _).symm

/-- Closed-form Boolean evaluation of width-3 `jaggedIntervalMbp`. -/
theorem jaggedIntervalMbp_evalBool {R : Type u} (C : CommRingModel R) {k : Nat}
    (off live : Nat) (hFit : off + live ≤ 2 ^ k) (x y : Fin k → Bool) :
    evalBool2 C (jaggedIntervalMbp C off live hFit) x y =
      (if toNatBits x < live ∧ toNatBits y = off + toNatBits x then C.one else C.zero) := by
  unfold evalBool2 evalBool jaggedIntervalMbp
  by_cases hL0 : live = 0
  · simp only [hL0, ↓reduceIte, Nat.not_lt_zero, false_and]
    have hZeroLayers : ∀ (ls : List (Layer R (k + k) 3)),
        evalLayersBool C (fun _ => C.zero) ls (packPairVec x y) = (fun _ => C.zero) := by
      intro ls
      induction ls with
      | nil => rfl
      | cons hd tl ih =>
        cases hd with
        | unary idx mat =>
          dsimp only [evalLayersBool]
          have hVM : vecMat C (fun _ => C.zero) (mat (packPairVec x y idx)) = fun _ => C.zero := by
            funext j; unfold vecMat; simp only [C.zero_mul]; exact finSum_const_zero C
          rw [hVM]; exact ih
        | pair i₁ i₂ mat =>
          dsimp only [evalLayersBool]
          have hVM : vecMat C (fun _ => C.zero) (mat (packPairVec x y i₁) (packPairVec x y i₂)) = fun _ => C.zero := by
            funext j; unfold vecMat; simp only [C.zero_mul]; exact finSum_const_zero C
          rw [hVM]; exact ih
    rw [hZeroLayers]
    unfold vecDot
    simp only [C.zero_mul]
    exact finSum_const_zero C
  · simp only [hL0, ↓reduceIte]
    by_cases hLFull : live = 2 ^ k
    · simp only [hLFull, ↓reduceIte]
      have hOff0 : off = 0 := by
        rw [hLFull] at hFit
        exact Nat.eq_zero_of_le_zero
          (Nat.le_of_add_le_add_right (by rw [Nat.zero_add]; exact hFit))
      subst hOff0
      rw [evalLayersBool_eqState0Prefix C x y k (Nat.le_refl k),
          vecDot_optBasisVec C _ ⟨0, by decide⟩,
          prefixBitsNat_full x, prefixBitsNat_full y]
      have hxLt : toNatBits x < 2 ^ k := toNatBits_lt_two_pow x
      simp only [hxLt, true_and, Nat.zero_add]
      by_cases hxy : toNatBits x = toNatBits y
      · simp [hxy]
      · have hNeSymm : toNatBits y ≠ toNatBits x := fun h => hxy h.symm
        simp [hxy, hNeSymm]
    · simp only [hLFull, ↓reduceIte]
      have hLivePos : 0 < live := Nat.pos_of_ne_zero hL0
      have hLiveLe : live ≤ 2 ^ k := Nat.le_trans (Nat.le_add_left live off) hFit
      have hLiveLt : live < 2 ^ k := Nat.lt_of_le_of_ne hLiveLe hLFull
      have hOffLt : off < 2 ^ k :=
        Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hLivePos) hFit
      rw [evalLayersBool_jaggedPrefix C off live x y k (Nat.le_refl k),
          vecDot_optBasisVec C _ ⟨1, by decide⟩]
      by_cases hGoal : toNatBits x < live ∧ toNatBits y = off + toNatBits x
      · rcases hGoal with ⟨hxLive, hyEq⟩
        have hNoWrap : toNatBits x + off < 2 ^ k := by
          rw [Nat.add_comm]
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hxLive off) hFit
        have hModEq : toNatBits y = (toNatBits x + off) % 2 ^ k := by
          rw [Nat.mod_eq_of_lt hNoWrap, Nat.add_comm]
          exact hyEq
        have hcF : decide (2 ^ k ≤ toNatBits x + off) = false :=
          decide_eq_false (Nat.not_le.mpr hNoWrap)
        have hltT : decide (toNatBits x < live) = true := decide_eq_true hxLive
        have hExp : expectedJaggedOpt off live x y k (Nat.le_refl k) = some ⟨1, by decide⟩ := by
          unfold expectedJaggedOpt
          dsimp only
          rw [prefixBitsNat_full x, prefixBitsNat_full y,
              Nat.mod_eq_of_lt hOffLt, Nat.mod_eq_of_lt hLiveLt,
              ite_pos hModEq, hcF, hltT]
          rfl
        rw [hExp, ite_pos rfl, ite_pos ⟨hxLive, hyEq⟩]
      · rw [ite_neg hGoal]
        have hExpNe : expectedJaggedOpt off live x y k (Nat.le_refl k) ≠ some ⟨1, by decide⟩ := by
          unfold expectedJaggedOpt
          dsimp only
          rw [prefixBitsNat_full x, prefixBitsNat_full y,
              Nat.mod_eq_of_lt hOffLt, Nat.mod_eq_of_lt hLiveLt]
          by_cases hModEq : toNatBits y = (toNatBits x + off) % 2 ^ k
          · rw [ite_pos hModEq]
            by_cases hc : 2 ^ k ≤ toNatBits x + off
            · rw [decide_eq_true hc]
              cases decide (toNatBits x < live) <;> cases strictGtCut off live k <;>
                (unfold encodeJaggedState; intro h; cases h)
            · rw [decide_eq_false hc]
              have hNotLt : ¬ (toNatBits x < live) := by
                intro hxL
                apply hGoal
                refine ⟨hxL, ?_⟩
                rw [hModEq, Nat.mod_eq_of_lt (Nat.lt_of_not_le hc), Nat.add_comm]
              rw [decide_eq_false hNotLt]
              cases strictGtCut off live k <;>
                (unfold encodeJaggedState; intro h; cases h)
          · rw [ite_neg hModEq]
            intro h; cases h
        exact ite_neg hExpNe _ _

/-- **Exact Boolean Characterization of Width-3 `jaggedIntervalMbp` (`jaggedIntervalMbp_evalBool_eq_one_iff`).** -/
theorem jaggedIntervalMbp_evalBool_eq_one_iff {R : Type u} (C : CommRingModel R)
    (hNonTriv : C.one ≠ C.zero) {k : Nat} (off live : Nat) (hFit : off + live ≤ 2 ^ k)
    (x y : Fin k → Bool) :
    evalBool2 C (jaggedIntervalMbp C off live hFit) x y = C.one ↔
      (toNatBits x < live ∧ toNatBits y = off + toNatBits x) := by
  rw [jaggedIntervalMbp_evalBool C off live hFit x y]
  by_cases h : toNatBits x < live ∧ toNatBits y = off + toNatBits x
  · simp [h]
  · simp only [h, ↓reduceIte]
    exact ⟨fun hEq => absurd hEq.symm hNonTriv, False.elim⟩

/-- **Exact Fast-MLE Contraction for Width-3 Jagged Contiguous Interval Placement.** -/
theorem jaggedIntervalMbp_evalMleFast2_eq_mle2 {R : Type u} (C : CommRingModel R) {k : Nat}
    (off live : Nat) (hFit : off + live ≤ 2 ^ k) (r s : Fin k → R) :
    evalMleFast2 C (jaggedIntervalMbp C off live hFit) r s =
      mle2 C (fun x y => if toNatBits x < live ∧ toNatBits y = off + toNatBits x then C.one else C.zero) r s := by
  rw [mbp_evalMleFast_eq_mle2 C (jaggedIntervalMbp C off live hFit)
        (jaggedIntervalMbp_isReadOnce C off live hFit) r s]
  refine congrArg (fun fn => mle2 C fn r s) ?_
  funext x y
  exact jaggedIntervalMbp_evalBool C off live hFit x y

/-! ## 3. Pure-Lean Deterministic Jagged Placement Planner (`planJaggedSegments` & `hplan`) -/

/-- Specification of a logical segment to place in a committed table. -/
structure JaggedSegmentSpec where
  segId      : Nat
  live       : Nat
  alignShift : Nat := 0
  deriving DecidableEq, Repr

/-- Placed physical segment inside `[0, 2^tableLog2)`. -/
structure PlacedSegment where
  segId : Nat
  off   : Nat
  live  : Nat
  deriving DecidableEq, Repr

/-- Round `cursor` up to the next multiple of `align` (`align > 0`). -/
@[expose] def alignUp (cursor align : Nat) : Nat :=
  let rem := cursor % align
  if rem = 0 then cursor else cursor + (align - rem)

theorem le_alignUp (cursor align : Nat) : cursor ≤ alignUp cursor align := by
  unfold alignUp
  dsimp only
  split
  · exact Nat.le_refl cursor
  · exact Nat.le_add_right cursor _

theorem alignUp_mod_eq_zero (cursor align : Nat) (hPos : 0 < align) :
    (alignUp cursor align) % align = 0 := by
  unfold alignUp
  dsimp only
  split
  · next h0 => exact h0
  · have hRemLt : cursor % align < align := Nat.mod_lt cursor hPos
    have hDivMod : align * (cursor / align) + cursor % align = cursor := Nat.div_add_mod cursor align
    have hSum : cursor + (align - cursor % align) = (cursor / align + 1) * align := by
      calc cursor + (align - cursor % align)
         = (align * (cursor / align) + cursor % align) + (align - cursor % align) := by
            conv => lhs; arg 1; rw [← hDivMod]
       _ = align * (cursor / align) + (cursor % align + (align - cursor % align)) :=
            Nat.add_assoc _ _ _
       _ = align * (cursor / align) + align := by
            rw [Nat.add_sub_of_le (Nat.le_of_lt hRemLt)]
       _ = (cursor / align + 1) * align := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm align]
    rw [hSum, Nat.mul_mod_left]

@[expose] def planJaggedAux (cursor cap : Nat) :
    List JaggedSegmentSpec → Option (List PlacedSegment)
  | [] => if cursor ≤ cap then some [] else none
  | s :: rest =>
    let off := alignUp cursor (2 ^ s.alignShift)
    if off + s.live ≤ cap then
      (planJaggedAux (off + s.live) cap rest).map
        ({ segId := s.segId, off := off, live := s.live } :: ·)
    else
      none

/-- Pure-Lean deterministic jagged placement planner retiring Rust `build_plan_in` drift. -/
@[expose] def planJaggedSegments (tableLog2 : Nat) (segs : List JaggedSegmentSpec) :
    Option (List PlacedSegment) :=
  planJaggedAux 0 (2 ^ tableLog2) segs

/-- Monotone interval-ordering invariant `cursor ≤ p₀.off`, `p₀.off + p₀.live ≤ p₁.off`, ..., `≤ cap`. -/
inductive OrderedPlacements (cap : Nat) : Nat → List PlacedSegment → Prop where
  | nil {cursor : Nat} (hLe : cursor ≤ cap) : OrderedPlacements cap cursor []
  | cons {cursor : Nat} {p : PlacedSegment} {ps : List PlacedSegment}
      (hStart : cursor ≤ p.off)
      (hFit : p.off + p.live ≤ cap)
      (hRest : OrderedPlacements cap (p.off + p.live) ps) :
      OrderedPlacements cap cursor (p :: ps)

/-- Closed concrete witness establishing `OrderedPlacements` for two 4-row jagged segments in `[0, 16)`. -/
theorem orderedPlacements_witness :
    OrderedPlacements 16 0
      [{ segId := 0, off := 0, live := 4 }, { segId := 1, off := 4, live := 4 }] :=
  .cons (by decide) (by decide) (.cons (by decide) (by decide) (.nil (by decide)))

private theorem planJaggedAux_ordered (cap : Nat) :
    (segs : List JaggedSegmentSpec) → (cursor : Nat) → (placed : List PlacedSegment) →
    planJaggedAux cursor cap segs = some placed →
      OrderedPlacements cap cursor placed
  | [], cursor, placed, h => by
    unfold planJaggedAux at h
    by_cases hLe : cursor ≤ cap
    · simp only [hLe, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact .nil hLe
    · simp [hLe] at h
  | s :: rest, cursor, placed, h => by
    unfold planJaggedAux at h
    dsimp only at h
    let off := alignUp cursor (2 ^ s.alignShift)
    by_cases hFit : off + s.live ≤ cap
    · simp only [off, hFit, ↓reduceIte] at h
      cases hRec : planJaggedAux (off + s.live) cap rest with
      | none => rw [hRec] at h; cases h
      | some ps =>
        rw [hRec] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        exact .cons (le_alignUp cursor (2 ^ s.alignShift)) hFit
          (planJaggedAux_ordered cap rest (off + s.live) ps hRec)
    · simp [off, hFit] at h

private theorem orderedPlacements_inBounds {cap cursor : Nat} {ps : List PlacedSegment}
    (hOrd : OrderedPlacements cap cursor ps) :
    ∀ p ∈ ps, p.off + p.live ≤ cap := by
  induction hOrd with
  | nil _ => intro _ h; cases h
  | cons _ hFit _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hTl
    · exact hFit
    · exact ih q hTl

private theorem orderedPlacements_ge_cursor {cap cursor : Nat} {ps : List PlacedSegment}
    (hOrd : OrderedPlacements cap cursor ps) :
    ∀ p ∈ ps, cursor ≤ p.off := by
  induction hOrd with
  | nil _ => intro _ h; cases h
  | cons hStart _ _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hTl
    · exact hStart
    · exact Nat.le_trans hStart (Nat.le_trans (Nat.le_add_right _ _) (ih q hTl))

/-- Every segment placed by `planJaggedSegments` fits inside `[0, 2^tableLog2)`. -/
theorem planJaggedSegments_inBounds {tableLog2 : Nat} {segs : List JaggedSegmentSpec}
    {placed : List PlacedSegment}
    (hPlan : planJaggedSegments tableLog2 segs = some placed) :
    ∀ p ∈ placed, p.off + p.live ≤ 2 ^ tableLog2 :=
  orderedPlacements_inBounds (planJaggedAux_ordered (2 ^ tableLog2) segs 0 placed hPlan)

private theorem planJaggedAux_aligned (cap : Nat) :
    (segs : List JaggedSegmentSpec) → (cursor : Nat) → (placed : List PlacedSegment) →
    planJaggedAux cursor cap segs = some placed →
      placed.length = segs.length ∧
      ∀ (i : Nat) (hp : i < placed.length) (hs : i < segs.length),
        (placed[i]'hp).off % (2 ^ (segs[i]'hs).alignShift) = 0 ∧
        (placed[i]'hp).live = (segs[i]'hs).live
  | [], cursor, placed, h => by
    unfold planJaggedAux at h
    split at h <;> simp at h
    subst h
    exact ⟨rfl, fun _ hp => by cases hp⟩
  | s :: rest, cursor, placed, h => by
    unfold planJaggedAux at h
    dsimp only at h
    split at h
    · cases hRec : planJaggedAux (alignUp cursor (2 ^ s.alignShift) + s.live) cap rest with
      | none => rw [hRec] at h; cases h
      | some ps =>
        rw [hRec] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨hLen, hIdx⟩ := planJaggedAux_aligned cap rest _ ps hRec
        refine ⟨congrArg Nat.succ hLen, ?_⟩
        intro i hp hs
        cases i with
        | zero =>
          exact ⟨alignUp_mod_eq_zero cursor (2 ^ s.alignShift) (two_pow_pos s.alignShift), rfl⟩
        | succ i' =>
          exact hIdx i' (Nat.lt_of_succ_lt_succ hp) (Nat.lt_of_succ_lt_succ hs)
    · cases h

/-- Every placed segment honors its requested power-of-two alignment and exact live extent. -/
theorem planJaggedSegments_aligned {tableLog2 : Nat} {segs : List JaggedSegmentSpec}
    {placed : List PlacedSegment}
    (hPlan : planJaggedSegments tableLog2 segs = some placed) :
    placed.length = segs.length ∧
    ∀ (i : Nat) (hp : i < placed.length) (hs : i < segs.length),
      (placed[i]'hp).off % (2 ^ (segs[i]'hs).alignShift) = 0 ∧
      (placed[i]'hp).live = (segs[i]'hs).live :=
  planJaggedAux_aligned (2 ^ tableLog2) segs 0 placed hPlan

private theorem orderedPlacements_lt_disjoint {cap cursor : Nat} {ps : List PlacedSegment}
    (hOrd : OrderedPlacements cap cursor ps) :
    ∀ (i j : Nat) (hi : i < ps.length) (hj : j < ps.length),
      i < j → (ps[i]'hi).off + (ps[i]'hi).live ≤ (ps[j]'hj).off := by
  induction hOrd with
  | nil _ => intro _ _ hi; cases hi
  | @cons _ _ rest _ _ hRest ih =>
    intro i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => cases hij
      | succ j' =>
        have hMem : rest[j']'(Nat.lt_of_succ_lt_succ hj) ∈ rest := List.getElem_mem _
        exact orderedPlacements_ge_cursor hRest _ hMem
    | succ i' =>
      cases j with
      | zero => cases hij
      | succ j' =>
        exact ih i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
          (Nat.lt_of_succ_lt_succ hij)

/-- **Discharging `FlatCSound`'s `hplan` Hypothesis (`planJaggedSegments_pairwise_disjoint`):**
Any two distinct segments placed by `planJaggedSegments` occupy strictly disjoint physical
table addresses (`p_i.off + x_i ≠ p_j.off + x_j` for all `x_i < p_i.live, x_j < p_j.live`). -/
theorem planJaggedSegments_pairwise_disjoint {tableLog2 : Nat}
    {segs : List JaggedSegmentSpec} {placed : List PlacedSegment}
    (hPlan : planJaggedSegments tableLog2 segs = some placed)
    (i j : Fin placed.length) (hij : i ≠ j)
    {x₁ x₂ : Nat} (hx₁ : x₁ < (placed[i.val]'i.isLt).live)
    (hx₂ : x₂ < (placed[j.val]'j.isLt).live) :
    (placed[i.val]'i.isLt).off + x₁ ≠ (placed[j.val]'j.isLt).off + x₂ := by
  have hOrd := planJaggedAux_ordered (2 ^ tableLog2) segs 0 placed hPlan
  have hNeVal : i.val ≠ j.val := fun h => hij (Fin.ext h)
  if hLt : i.val < j.val then
    have hBound := orderedPlacements_lt_disjoint hOrd i.val j.val i.isLt j.isLt hLt
    have h1 : (placed[i.val]'i.isLt).off + x₁ < (placed[i.val]'i.isLt).off + (placed[i.val]'i.isLt).live :=
      Nat.add_lt_add_left hx₁ _
    have h2 : (placed[i.val]'i.isLt).off + x₁ < (placed[j.val]'j.isLt).off + x₂ :=
      Nat.lt_of_lt_of_le h1 (Nat.le_trans hBound (Nat.le_add_right _ x₂))
    exact Nat.ne_of_lt h2
  else
    have hGt : j.val < i.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hLt) (Ne.symm hNeVal)
    have hBound := orderedPlacements_lt_disjoint hOrd j.val i.val j.isLt i.isLt hGt
    have h1 : (placed[j.val]'j.isLt).off + x₂ < (placed[j.val]'j.isLt).off + (placed[j.val]'j.isLt).live :=
      Nat.add_lt_add_left hx₂ _
    have h2 : (placed[j.val]'j.isLt).off + x₂ < (placed[i.val]'i.isLt).off + x₁ :=
      Nat.lt_of_lt_of_le h1 (Nat.le_trans hBound (Nat.le_add_right _ x₁))
    exact Ne.symm (Nat.ne_of_lt h2)

/-- **MBP Mutual Exclusion Across Placed Segments (`planJaggedSegments_mbp_mutual_exclusion`):**
At any physical table coordinate `y`, at most one placed segment's `jaggedIntervalMbp` accepts. -/
theorem planJaggedSegments_mbp_mutual_exclusion {R : Type u} (C : CommRingModel R)
    (hNonTriv : C.one ≠ C.zero) {k : Nat}
    {segs : List JaggedSegmentSpec} {placed : List PlacedSegment}
    (hPlan : planJaggedSegments k segs = some placed)
    (i j : Fin placed.length) (hij : i ≠ j)
    (x₁ x₂ y : Fin k → Bool) :
    let pi := placed[i.val]'i.isLt
    let pj := placed[j.val]'j.isLt
    have hFitI : pi.off + pi.live ≤ 2 ^ k :=
      planJaggedSegments_inBounds hPlan pi (List.getElem_mem i.isLt)
    have hFitJ : pj.off + pj.live ≤ 2 ^ k :=
      planJaggedSegments_inBounds hPlan pj (List.getElem_mem j.isLt)
    ¬ (evalBool2 C (jaggedIntervalMbp C pi.off pi.live hFitI) x₁ y = C.one ∧
       evalBool2 C (jaggedIntervalMbp C pj.off pj.live hFitJ) x₂ y = C.one) := by
  dsimp only
  rintro ⟨h1, h2⟩
  have hFitI := planJaggedSegments_inBounds hPlan (placed[i.val]'i.isLt) (List.getElem_mem i.isLt)
  have hFitJ := planJaggedSegments_inBounds hPlan (placed[j.val]'j.isLt) (List.getElem_mem j.isLt)
  obtain ⟨hx₁, hy₁⟩ := (jaggedIntervalMbp_evalBool_eq_one_iff C hNonTriv _ _ hFitI x₁ y).mp h1
  obtain ⟨hx₂, hy₂⟩ := (jaggedIntervalMbp_evalBool_eq_one_iff C hNonTriv _ _ hFitJ x₂ y).mp h2
  exact planJaggedSegments_pairwise_disjoint hPlan i j hij hx₁ hx₂ (hy₁.symm.trans hy₂)

/-! ## 4. `TensorLayout ↪ MBP` (*Accelerator-Layout-IS-Proof-Layout*) & $\mathbb{F}_2$ Zero-Bank-Conflict Gate -/

/-- Matrix over $\mathbb{F}_2$ (`m` rows by `n` columns). -/
abbrev F2Mat (m n : Nat) : Type := Fin m → Fin n → Bool

/-- Identity matrix $I_n \in \mathbb{F}_2^{n \times n}$. -/
@[expose] def f2Identity (n : Nat) : F2Mat n n :=
  fun r c => decide (r = c)

/-- Matrix-vector product over $\mathbb{F}_2$. -/
@[expose] def f2MatVec {m n : Nat} (A : F2Mat m n) (v : Fin n → Bool) : Fin m → Bool :=
  fun r => finSum gf2RingModel (fun c => A r c && v c)

/-- Matrix-matrix product over $\mathbb{F}_2$. -/
@[expose] def f2MatMul {m p n : Nat} (A : F2Mat m p) (B : F2Mat p n) : F2Mat m n :=
  fun r c => finSum gf2RingModel (fun k => A r k && B k c)

private theorem finSum_gf2_zero : {n : Nat} → finSum gf2RingModel (fun _ : Fin n => false) = false
  | 0 => rfl
  | _ + 1 => by
    unfold finSum headFin tailFin
    rw [finSum_gf2_zero]
    rfl

theorem f2MatVec_zero {m n : Nat} (A : F2Mat m n) :
    f2MatVec A (fun _ => false) = (fun _ => false) := by
  funext r
  unfold f2MatVec
  simp only [Bool.and_false]
  exact finSum_gf2_zero

theorem f2MatVec_xor {m n : Nat} (A : F2Mat m n) (u v : Fin n → Bool) :
    f2MatVec A (fun i => xor (u i) (v i)) = fun r => xor (f2MatVec A u r) (f2MatVec A v r) := by
  funext r
  unfold f2MatVec
  have hDist : (fun c => A r c && xor (u c) (v c)) =
      (fun c => gf2RingModel.add (A r c && u c) (A r c && v c)) := by
    funext c
    exact gf2RingModel.left_distrib (A r c) (u c) (v c)
  rw [hDist]
  exact finSum_add gf2RingModel _ _

theorem f2MatVec_id {n : Nat} (v : Fin n → Bool) :
    f2MatVec (f2Identity n) v = v := by
  funext r
  unfold f2MatVec f2Identity
  have hFn : (fun c : Fin n => decide (r = c) && v c) =
      (fun c : Fin n => if c = r then v c else gf2RingModel.zero) := by
    funext c
    if hcr : c = r then
      subst hcr; simp
    else
      have hrc : r ≠ c := fun h => hcr h.symm
      simp [hcr, hrc, gf2RingModel]
  rw [hFn]
  exact finSum_single_hit gf2RingModel r v

private theorem finSum_comm {R : Type u} (C : CommRingModel R) :
    {p q : Nat} → (f : Fin p → Fin q → R) →
      finSum C (fun i => finSum C (fun j => f i j)) =
        finSum C (fun j => finSum C (fun i => f i j))
  | 0, _, _ => (finSum_const_zero C).symm
  | p + 1, q, f => by
    change C.add (finSum C (fun j => f ⟨0, Nat.zero_lt_succ p⟩ j))
        (finSum C (fun (i : Fin p) => finSum C (fun j => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j))) =
      finSum C (fun j => finSum C (fun i => f i j))
    rw [finSum_comm C (fun (i : Fin p) (j : Fin q) => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j),
        ← finSum_add C]
    rfl

theorem f2MatVec_mul {m p n : Nat} (A : F2Mat m p) (B : F2Mat p n) (v : Fin n → Bool) :
    f2MatVec (f2MatMul A B) v = f2MatVec A (f2MatVec B v) := by
  funext r
  unfold f2MatVec f2MatMul
  have hL : (fun c : Fin n => finSum gf2RingModel (fun k => A r k && B k c) && v c) =
      (fun c : Fin n => finSum gf2RingModel (fun k => (A r k && B k c) && v c)) := by
    funext c
    change gf2RingModel.mul (finSum gf2RingModel (fun k => A r k && B k c)) (v c) = _
    rw [gf2RingModel.mul_comm _ (v c), mul_finSum gf2RingModel (v c)]
    refine congrArg (finSum gf2RingModel) ?_
    funext k
    exact gf2RingModel.mul_comm (v c) _
  have hR : (fun k : Fin p => A r k && finSum gf2RingModel (fun c => B k c && v c)) =
      (fun k : Fin p => finSum gf2RingModel (fun c => (A r k && B k c) && v c)) := by
    funext k
    change gf2RingModel.mul (A r k) (finSum gf2RingModel (fun c => B k c && v c)) = _
    rw [mul_finSum gf2RingModel (A r k)]
    refine congrArg (finSum gf2RingModel) ?_
    funext c
    exact (gf2RingModel.mul_assoc (A r k) (B k c) (v c)).symm
  rw [hL, hR, finSum_comm gf2RingModel]

theorem f2MatMul_assoc {m p q n : Nat} (A : F2Mat m p) (B : F2Mat p q) (D : F2Mat q n) :
    f2MatMul (f2MatMul A B) D = f2MatMul A (f2MatMul B D) := by
  funext r c
  change f2MatVec (f2MatMul A B) (fun j => D j c) r =
    f2MatVec A (fun k => f2MatVec B (fun j => D j c) k) r
  rw [f2MatVec_mul]

theorem f2MatMul_id_left {m n : Nat} (A : F2Mat m n) :
    f2MatMul (f2Identity m) A = A := by
  funext r c
  exact congrFun (f2MatVec_id (fun i => A i c)) r

theorem f2MatMul_id_right {m n : Nat} (A : F2Mat m n) :
    f2MatMul A (f2Identity n) = A := by
  funext r c
  unfold f2MatMul f2Identity
  have hFn : (fun k : Fin n => A r k && decide (k = c)) =
      (fun k : Fin n => if k = c then A r k else gf2RingModel.zero) := by
    funext k
    by_cases hkc : k = c <;> simp [hkc, gf2RingModel]
  rw [hFn]
  exact finSum_single_hit gf2RingModel c (fun k => A r k)

private theorem decide_eq_symm {α : Type} [DecidableEq α] (x y : α) :
    decide (x = y) = decide (y = x) := by
  by_cases h : x = y
  · subst h; rfl
  · have hSym : y ≠ x := Ne.symm h
    simp [h, hSym]

/-- Self-inverse row-swap matrix $P_{a, b} \in \mathrm{GL}_n(\mathbb{F}_2)$. -/
@[expose] def f2SwapMat {n : Nat} (a b : Fin n) : F2Mat n n :=
  fun r c =>
    if r = a then decide (c = b)
    else if r = b then decide (c = a)
    else decide (r = c)

private theorem f2SwapMat_mul_left {n : Nat} (a b : Fin n) (M : F2Mat n n) (r c : Fin n) :
    f2MatMul (f2SwapMat a b) M r c =
      (if r = a then M b c else if r = b then M a c else M r c) := by
  unfold f2MatMul f2SwapMat
  by_cases hra : r = a
  · simp only [hra, ↓reduceIte]
    have hFn : (fun k : Fin n => decide (k = b) && M k c) =
        (fun k : Fin n => if k = b then M k c else gf2RingModel.zero) := by
      funext k; by_cases hk : k = b <;> simp [hk, gf2RingModel]
    rw [hFn]; exact finSum_single_hit gf2RingModel b (fun k => M k c)
  · simp only [hra, ↓reduceIte]
    by_cases hrb : r = b
    · simp only [hrb, ↓reduceIte]
      have hFn : (fun k : Fin n => decide (k = a) && M k c) =
          (fun k : Fin n => if k = a then M k c else gf2RingModel.zero) := by
        funext k; by_cases hk : k = a <;> simp [hk, gf2RingModel]
      rw [hFn]; exact finSum_single_hit gf2RingModel a (fun k => M k c)
    · simp only [hrb, ↓reduceIte]
      have hFn : (fun k : Fin n => decide (r = k) && M k c) =
          (fun k : Fin n => if k = r then M k c else gf2RingModel.zero) := by
        funext k
        if hkr : k = r then subst hkr; simp
        else have hrk : r ≠ k := fun h => hkr h.symm; simp [hkr, hrk, gf2RingModel]
      rw [hFn]; exact finSum_single_hit gf2RingModel r (fun k => M k c)

private theorem f2SwapMat_self_inv {n : Nat} (a b : Fin n) :
    f2MatMul (f2SwapMat a b) (f2SwapMat a b) = f2Identity n := by
  funext r c
  rw [f2SwapMat_mul_left]
  unfold f2SwapMat f2Identity
  by_cases hra : r = a
  · simp only [hra, ↓reduceIte]
    by_cases hba : b = a
    · simp [hba, decide_eq_symm c a]
    · simp [hba, decide_eq_symm c a]
  · simp only [hra, ↓reduceIte]
    by_cases hrb : r = b
    · simp [hrb, decide_eq_symm c b]
    · simp [hrb]

/-- Self-inverse column-elimination shear matrix $S_{\text{piv}, \text{mask}} \in \mathrm{GL}_n(\mathbb{F}_2)$
    requiring `mask piv = false`. -/
@[expose] def f2ShearMat {n : Nat} (piv : Fin n) (mask : Fin n → Bool) : F2Mat n n :=
  fun r c => xor (decide (r = c)) (mask r && decide (c = piv))

private theorem f2ShearMat_mul_left {n : Nat} (piv : Fin n) (mask : Fin n → Bool)
    (M : F2Mat n n) (r c : Fin n) :
    f2MatMul (f2ShearMat piv mask) M r c = xor (M r c) (mask r && M piv c) := by
  unfold f2MatMul f2ShearMat
  have hDist : (fun k : Fin n => xor (decide (r = k)) (mask r && decide (k = piv)) && M k c) =
      (fun k : Fin n => gf2RingModel.add (decide (r = k) && M k c)
                                         ((mask r && decide (k = piv)) && M k c)) := by
    funext k
    exact gf2RingModel.right_distrib _ _ (M k c)
  rw [hDist, finSum_add gf2RingModel]
  have h1 : finSum gf2RingModel (fun k : Fin n => decide (r = k) && M k c) = M r c :=
    congrFun (f2MatVec_id (fun k => M k c)) r
  have h2Fn : (fun k : Fin n => (mask r && decide (k = piv)) && M k c) =
      (fun k : Fin n => if k = piv then (mask r && M k c) else gf2RingModel.zero) := by
    funext k
    by_cases hk : k = piv <;> simp [hk, gf2RingModel]
  rw [h1, h2Fn, finSum_single_hit gf2RingModel piv]
  rfl

private theorem f2ShearMat_self_inv {n : Nat} (piv : Fin n) (mask : Fin n → Bool)
    (hMaskPiv : mask piv = false) :
    f2MatMul (f2ShearMat piv mask) (f2ShearMat piv mask) = f2Identity n := by
  funext r c
  rw [f2ShearMat_mul_left]
  unfold f2ShearMat f2Identity
  rw [hMaskPiv, Bool.false_and, Bool.xor_false, decide_eq_symm piv c]
  cases decide (r = c) <;> cases (mask r && decide (c = piv)) <;> rfl

/-- Find a pivot row `piv` (`c.val ≤ piv.val`) with `M piv c = true`. -/
@[expose] def findF2Pivot {b : Nat} (M : F2Mat b b) (c : Fin b) :
    Option { piv : Fin b // c.val ≤ piv.val ∧ M piv c = true } :=
  let rec go : List (Fin b) → Option { piv : Fin b // c.val ≤ piv.val ∧ M piv c = true }
    | [] => none
    | r :: rs =>
      if hGe : c.val ≤ r.val then
        if hOne : M r c = true then
          some ⟨r, hGe, hOne⟩
        else
          go rs
      else
        go rs
  go (finRange b)

private theorem findF2Pivot_none_all_false {b : Nat} (M : F2Mat b b) (c : Fin b)
    (hNone : findF2Pivot M c = none) :
    ∀ r : Fin b, c.val ≤ r.val → M r c = false := by
  have hGo : ∀ (l : List (Fin b)),
      findF2Pivot.go M c l = none → ∀ r ∈ l, c.val ≤ r.val → M r c = false := by
    intro l
    induction l with
    | nil => intro _ _ hm; cases hm
    | cons hd tl ih =>
      intro h r hr hGeR
      unfold findF2Pivot.go at h
      rcases List.mem_cons.mp hr with rfl | hTl
      · simp only [hGeR, ↓reduceDIte] at h
        cases hVal : M r c
        · rfl
        · simp [hVal] at h
      · by_cases h1 : c.val ≤ hd.val
        · simp only [h1, ↓reduceDIte] at h
          by_cases h2 : M hd c = true
          · simp [h2] at h
          · simp only [h2] at h
            exact ih h r hTl hGeR
        · simp only [h1, ↓reduceDIte] at h
          exact ih h r hTl hGeR
  intro r hGe
  exact hGo (finRange b) hNone r (mem_finRange r) hGe

private theorem finSum_gf2_two_hits {b : Nat} (i₁ i₂ : Fin b) (hNe : i₁ ≠ i₂)
    (g : Fin b → Bool)
    (hZeroOutside : ∀ k : Fin b, k ≠ i₁ → k ≠ i₂ → g k = false) :
    finSum gf2RingModel g = xor (g i₁) (g i₂) := by
  have hSplit : g = fun k =>
      gf2RingModel.add (if k = i₁ then g k else gf2RingModel.zero)
                       (if k = i₂ then g k else gf2RingModel.zero) := by
    funext k
    if hk1 : k = i₁ then
      subst hk1
      simp [hNe, gf2RingModel]
    else if hk2 : k = i₂ then
      subst hk2
      simp [hk1, gf2RingModel]
    else
      simp [hk1, hk2, hZeroOutside k hk1 hk2, gf2RingModel]
  have hAdd := finSum_add gf2RingModel
    (fun k => if k = i₁ then g k else gf2RingModel.zero)
    (fun k => if k = i₂ then g k else gf2RingModel.zero)
  rw [← hSplit] at hAdd
  rw [hAdd, finSum_single_hit gf2RingModel i₁, finSum_single_hit gf2RingModel i₂]
  rfl

/-- A swap costs one entry lookup, including when the pivot stays in place. -/
@[expose] def f2SwapRows {n : Nat} (a b : Fin n) (M : F2Mat n n) : F2Mat n n :=
  fun r c => if r = a then M b c else if r = b then M a c else M r c

theorem f2SwapRows_eq {n : Nat} (a b : Fin n) (M : F2Mat n n) :
    f2SwapRows a b M = f2MatMul (f2SwapMat a b) M := by
  funext r c
  exact (f2SwapMat_mul_left a b M r c).symm

/-- Materialize each elimination step once. Keeping a function that recursively
reads the previous step would duplicate the entire pivot history at every lookup. -/
@[expose] def f2EliminateRows {n : Nat} (p : Fin n) (mask : Fin n → Bool)
    (M : F2Mat n n) : Vector (Vector Bool n) n :=
  Vector.ofFn fun r : Fin n =>
    Vector.ofFn fun c : Fin n => xor (M r c) (mask r && M p c)

/-- Keep the materialized table as an explicit argument, so partially applying
the matrix view cannot defer elimination until each individual entry read. -/
@[expose] def f2ReadRows {n : Nat} (rows : Vector (Vector Bool n) n) : F2Mat n n :=
  fun r c => (rows.get r).get c

theorem f2EliminateRows_eq {n : Nat} (p : Fin n) (mask : Fin n → Bool)
    (M : F2Mat n n) :
    f2ReadRows (f2EliminateRows p mask M) = f2MatMul (f2ShearMat p mask) M := by
  funext r c
  rw [f2ShearMat_mul_left]
  have get {α : Type} (f : Fin n → α) (i : Fin n) : (Vector.ofFn f).get i = f i :=
    Aurora.Prelude.arrayGetOfFn (f := f) (j := i.val) ((Array.size_ofFn (f := f)).symm ▸ i.isLt)
  simp only [f2ReadRows, f2EliminateRows, get]

/-- Constructive $O(b^3)$ $\mathbb{F}_2$ Gauss-Jordan dichotomy returning a certified two-sided
inverse (`Minv * B = I_b ∧ B * Minv = I_b`) or a certified non-zero kernel vector (`v ≠ 0 ∧ B v = 0`). -/
@[expose] def f2FactorizeTwoSided {b : Nat} (B : F2Mat b b) :
    PSum { Minv : F2Mat b b // f2MatMul Minv B = f2Identity b ∧ f2MatMul B Minv = f2Identity b }
         { v : Fin b → Bool // (∃ i : Fin b, v i = true) ∧ f2MatVec B v = fun _ => false } :=
  let rec step (col : Nat) (hCol : col ≤ b)
      (curB curR curRInv : F2Mat b b)
      (hMul : f2MatMul curR B = curB)
      (hInv : f2MatMul curRInv curR = f2Identity b)
      (hEch : ∀ (r j : Fin b), j.val < col → curB r j = decide (r.val = j.val)) :
      PSum { Minv : F2Mat b b // f2MatMul Minv B = f2Identity b ∧ f2MatMul B Minv = f2Identity b }
           { v : Fin b → Bool // (∃ i : Fin b, v i = true) ∧ f2MatVec B v = fun _ => false } :=
    if hLt : col < b then
      let c : Fin b := ⟨col, hLt⟩
      match hPiv : findF2Pivot curB c with
      | none =>
        let v : Fin b → Bool := fun j =>
          if j.val < col then curB j c else decide (j.val = col)
        have hvC : v c = true := by
          dsimp only [v, c]
          simp [Nat.lt_irrefl]
        have hCurBv : f2MatVec curB v = fun _ => false := by
          funext r
          unfold f2MatVec
          if hRLt : r.val < col then
            have hTwo : finSum gf2RingModel (fun j => curB r j && v j) =
                xor (curB r r && v r) (curB r c && v c) := by
              apply finSum_gf2_two_hits r c (fun hEq => Nat.ne_of_lt hRLt (congrArg Fin.val hEq))
              intro k hkr hkc
              if hkLt : k.val < col then
                have hE := hEch r k hkLt
                have hNeVal : r.val ≠ k.val := fun hv => hkr (Fin.ext hv).symm
                simp [hE, hNeVal]
              else
                have hkNeCol : k.val ≠ col := fun hv => hkc (Fin.ext hv)
                dsimp only [v]
                simp [hkLt, hkNeCol]
            rw [hTwo, hEch r r hRLt, hvC]
            have hvR : v r = curB r c := by dsimp only [v]; simp [hRLt]
            rw [hvR]
            simp
          else
            have hAllZero : (fun j : Fin b => curB r j && v j) = fun _ => false := by
              funext j
              if hjLt : j.val < col then
                have hE := hEch r j hjLt
                have hNeVal : r.val ≠ j.val :=
                  Ne.symm (Nat.ne_of_lt (Nat.lt_of_lt_of_le hjLt (Nat.le_of_not_lt hRLt)))
                simp [hE, hNeVal]
              else if hjEq : j.val = col then
                have hjC : j = c := Fin.ext hjEq
                subst hjC
                have hFalse := findF2Pivot_none_all_false curB c hPiv r (Nat.le_of_not_lt hRLt)
                simp [hFalse]
              else
                dsimp only [v]
                simp [hjLt, hjEq]
            rw [hAllZero]
            exact finSum_gf2_zero
        have hBv : f2MatVec B v = fun _ => false := by
          calc f2MatVec B v = f2MatVec (f2MatMul (f2Identity b) B) v := by rw [f2MatMul_id_left]
             _ = f2MatVec (f2MatMul (f2MatMul curRInv curR) B) v := by rw [hInv]
             _ = f2MatVec (f2MatMul curRInv curB) v := by rw [f2MatMul_assoc, hMul]
             _ = f2MatVec curRInv (f2MatVec curB v) := f2MatVec_mul curRInv curB v
             _ = f2MatVec curRInv (fun _ => false) := by rw [hCurBv]
             _ = fun _ => false := f2MatVec_zero curRInv
        .inr ⟨v, ⟨c, hvC⟩, hBv⟩
      | some ⟨piv, hPivGe, hPivOne⟩ =>
        let P := f2SwapMat c piv
        let B₁ := f2SwapRows c piv curB
        have hB₁ : B₁ = f2MatMul P curB := f2SwapRows_eq c piv curB
        let mask : Fin b → Bool := fun r => decide (r ≠ c) && B₁ r c
        have hMaskC : mask c = false := by dsimp only [mask]; simp
        let S := f2ShearMat c mask
        let nextB := f2ReadRows (f2EliminateRows c mask B₁)
        let nextR := f2ReadRows (f2EliminateRows c mask (f2SwapRows c piv curR))
        have hNextB : nextB = f2MatMul S B₁ := f2EliminateRows_eq c mask B₁
        have hNextR : nextR = f2MatMul S (f2MatMul P curR) := by
          unfold nextR
          rw [f2EliminateRows_eq, f2SwapRows_eq]
        -- This inverse is only used in proofs and is erased at runtime.
        let nextRInv := f2MatMul (f2MatMul curRInv P) S
        have hMulNext : f2MatMul nextR B = nextB := by
          rw [hNextR, hNextB, hB₁]
          rw [f2MatMul_assoc S (f2MatMul P curR) B, f2MatMul_assoc P curR B, hMul]
        have hInvNext : f2MatMul nextRInv nextR = f2Identity b := by
          rw [hNextR]
          dsimp only [nextRInv]
          rw [f2MatMul_assoc (f2MatMul curRInv P) S (f2MatMul S (f2MatMul P curR)),
              ← f2MatMul_assoc S S (f2MatMul P curR),
              f2ShearMat_self_inv c mask hMaskC,
              f2MatMul_id_left,
              f2MatMul_assoc curRInv P (f2MatMul P curR),
              ← f2MatMul_assoc P P curR,
              f2SwapMat_self_inv c piv,
              f2MatMul_id_left,
              hInv]
        have hB1_cc : B₁ c c = true := by
          dsimp only [B₁, f2SwapRows]
          simp [hPivOne]
        have hB1_prev : ∀ (r j : Fin b), j.val < col → B₁ r j = decide (r.val = j.val) := by
          intro r j hjLt
          dsimp only [B₁, f2SwapRows]
          have hPivGtJ : j.val < piv.val := Nat.lt_of_lt_of_le hjLt hPivGe
          have h1 : piv.val ≠ j.val := Ne.symm (Nat.ne_of_lt hPivGtJ)
          have h2 : c.val ≠ j.val := Ne.symm (Nat.ne_of_lt hjLt)
          by_cases hrc : r = c
          · subst hrc
            rw [hEch piv j hjLt]
            simp [h1, h2]
          · simp only [hrc, ↓reduceIte]
            by_cases hrp : r = piv
            · subst hrp
              rw [hEch c j hjLt]
              simp [h1, h2]
            · simp only [hrp, ↓reduceIte]
              exact hEch r j hjLt
        have hEchNext : ∀ (r j : Fin b), j.val < col + 1 → nextB r j = decide (r.val = j.val) := by
          intro r j hjLt1
          rw [hNextB, f2ShearMat_mul_left]
          if hjLt : j.val < col then
            rw [hB1_prev r j hjLt, hB1_prev c j hjLt]
            have hcj : c.val ≠ j.val := Ne.symm (Nat.ne_of_lt hjLt)
            simp [hcj]
          else
            have hjEqCol : j.val = col :=
              Nat.le_antisymm (Nat.le_of_lt_succ hjLt1) (Nat.le_of_not_lt hjLt)
            have hjC : j = c := Fin.ext hjEqCol
            subst hjC
            dsimp only [mask]
            rw [hB1_cc]
            by_cases hrc : r = c
            · subst hrc; simp [hB1_cc]
            · have hrcVal : r.val ≠ c.val := fun hv => hrc (Fin.ext hv)
              simp [hrc, hrcVal]
        have _ : b - (col + 1) < b - col := Nat.sub_succ_lt_self b col hLt
        step (col + 1) (Nat.succ_le_of_lt hLt) nextB nextR nextRInv hMulNext hInvNext hEchNext
    else
      have hColEq : col = b := Nat.le_antisymm hCol (Nat.le_of_not_lt hLt)
      have hCurBId : curB = f2Identity b := by
        funext r j
        rw [hEch r j (hColEq ▸ j.isLt)]
        unfold f2Identity
        by_cases hrj : r = j
        · subst hrj; simp
        · have hNeVal : r.val ≠ j.val := fun hv => hrj (Fin.ext hv)
          simp [hrj, hNeVal]
      have hL : f2MatMul curR B = f2Identity b := hCurBId ▸ hMul
      have hEqB : curRInv = B := by
        calc curRInv = f2MatMul curRInv (f2Identity b) := (f2MatMul_id_right curRInv).symm
           _ = f2MatMul curRInv (f2MatMul curR B) := by rw [hL]
           _ = f2MatMul (f2MatMul curRInv curR) B := (f2MatMul_assoc curRInv curR B).symm
           _ = f2MatMul (f2Identity b) B := by rw [hInv]
           _ = B := f2MatMul_id_left B
      .inl ⟨curR, hL, hEqB ▸ hInv⟩
  termination_by b - col
  step 0 (Nat.zero_le b) B (f2Identity b) (f2Identity b)
    (f2MatMul_id_left B) (f2MatMul_id_left (f2Identity b))
    (fun _ _ h => absurd h (Nat.not_lt_zero _))

/-- Constructive $O(b^3)$ $\mathbb{F}_2$ Gauss-Jordan dichotomy (`0 Classical.choice`):
either returns a certified left-inverse `Minv` (`Minv * B = I_b`), or returns a certified
non-zero kernel vector `v` (`v ≠ 0 ∧ B v = 0`). -/
@[expose] def f2Factorize {b : Nat} (B : F2Mat b b) :
    PSum { Minv : F2Mat b b // f2MatMul Minv B = f2Identity b }
         { v : Fin b → Bool // (∃ i : Fin b, v i = true) ∧ f2MatVec B v = fun _ => false } :=
  match f2FactorizeTwoSided B with
  | .inl ⟨Minv, hL, _⟩ => .inl ⟨Minv, hL⟩
  | .inr ker => .inr ker

/-- Over $\mathbb{F}_2$, every square left-inverse is automatically a right-inverse. -/
theorem f2MatMul_right_inv_of_left_inv {b : Nat} {A B : F2Mat b b}
    (hL : f2MatMul A B = f2Identity b) : f2MatMul B A = f2Identity b := by
  cases hFac : f2FactorizeTwoSided B with
  | inl hInv =>
    rcases hInv with ⟨Minv, _, hR⟩
    have hEq : A = Minv := by
      calc A = f2MatMul A (f2Identity b) := (f2MatMul_id_right A).symm
         _ = f2MatMul A (f2MatMul B Minv) := by rw [hR]
         _ = f2MatMul (f2MatMul A B) Minv := (f2MatMul_assoc A B Minv).symm
         _ = f2MatMul (f2Identity b) Minv := by rw [hL]
         _ = Minv := f2MatMul_id_left Minv
    rw [hEq]
    exact hR
  | inr hKer =>
    rcases hKer with ⟨v, ⟨i, hvi⟩, hBv⟩
    have hvZero : v = fun _ => false := by
      calc v = f2MatVec (f2Identity b) v := (f2MatVec_id v).symm
         _ = f2MatVec (f2MatMul A B) v := by rw [hL]
         _ = f2MatVec A (f2MatVec B v) := f2MatVec_mul A B v
         _ = f2MatVec A (fun _ => false) := by rw [hBv]
         _ = fun _ => false := f2MatVec_zero A
    have hF : v i = false := congrFun hvZero i
    rw [hvi] at hF
    cases hF

/-- Decidable $O(b^3)$ $\mathbb{F}_2$ determinant / invertibility gate. -/
@[expose] def detF2 {b : Nat} (B : F2Mat b b) : Bool :=
  match f2Factorize B with
  | .inl _ => true
  | .inr _ => false

/-- A transform with a left inverse has trivial kernel. -/
theorem detF2_of_left_inverse {k : Nat} (N M : F2Mat k k)
    (h : f2MatMul N M = f2Identity k) : detF2 M = true := by
  unfold detF2
  cases f2Factorize M with
  | inl _ => rfl
  | inr bad =>
    obtain ⟨x, ⟨i, hx⟩, hz⟩ := bad
    have hzero : x = fun _ => false := by
      calc
        x = f2MatVec (f2Identity k) x := (f2MatVec_id x).symm
        _ = f2MatVec (f2MatMul N M) x := by rw [h]
        _ = fun _ => false := by rw [f2MatVec_mul, hz, f2MatVec_zero]
    rw [hzero] at hx
    cases hx

/-- An address transform that is its own inverse has trivial kernel. -/
theorem detF2_of_involution {k : Nat} (M : F2Mat k k)
    (h : f2MatMul M M = f2Identity k) : detF2 M = true :=
  detF2_of_left_inverse M M h

/-- Physical SRAM bank index `P_bank * M_swiz_inv * A_thr * thr` accessed by warp lane `thr`. -/
@[expose] def sramBankOf {k b : Nat} (P_bank : F2Mat b k) (M_swiz_inv : F2Mat k k)
    (A_thr : F2Mat k b) (thr : Fin b → Bool) : Fin b → Bool :=
  f2MatVec (f2MatMul P_bank (f2MatMul M_swiz_inv A_thr)) thr

/-- Decidable compile-time 1-cycle zero-bank-conflict gate (`det_F2(P_bank M_swiz^{-1} A_thr) = 1`). -/
@[expose] def checkZeroBankConflict {k b : Nat} (P_bank : F2Mat b k) (M_swiz_inv : F2Mat k k)
    (A_thr : F2Mat k b) : Bool :=
  detF2 (f2MatMul P_bank (f2MatMul M_swiz_inv A_thr))

/-- **Zero-Bank-Conflict Completeness & Soundness (`checkZeroBankConflict_iff_injective`):**
A $2^b$-lane warp transaction maps distinct threads to strictly distinct SRAM banks iff
`checkZeroBankConflict P_bank M_swiz_inv A_thr = true`. -/
theorem checkZeroBankConflict_iff_injective {k b : Nat}
    (P_bank : F2Mat b k) (M_swiz_inv : F2Mat k k) (A_thr : F2Mat k b) :
    checkZeroBankConflict P_bank M_swiz_inv A_thr = true ↔
      ∀ t₁ t₂ : Fin b → Bool,
        sramBankOf P_bank M_swiz_inv A_thr t₁ = sramBankOf P_bank M_swiz_inv A_thr t₂ → t₁ = t₂ := by
  unfold checkZeroBankConflict detF2 sramBankOf
  let B := f2MatMul P_bank (f2MatMul M_swiz_inv A_thr)
  change (match f2Factorize B with | .inl _ => true | .inr _ => false) = true ↔
    ∀ t₁ t₂, f2MatVec B t₁ = f2MatVec B t₂ → t₁ = t₂
  cases f2Factorize B with
  | inl hInv =>
    rcases hInv with ⟨Minv, hMinvB⟩
    simp only [true_iff]
    intro t₁ t₂ hEq
    calc t₁ = f2MatVec (f2Identity b) t₁ := (f2MatVec_id t₁).symm
       _ = f2MatVec (f2MatMul Minv B) t₁ := by rw [hMinvB]
       _ = f2MatVec Minv (f2MatVec B t₁) := f2MatVec_mul Minv B t₁
       _ = f2MatVec Minv (f2MatVec B t₂) := by rw [hEq]
       _ = f2MatVec (f2MatMul Minv B) t₂ := (f2MatVec_mul Minv B t₂).symm
       _ = f2MatVec (f2Identity b) t₂ := by rw [hMinvB]
       _ = t₂ := f2MatVec_id t₂
  | inr hKer =>
    rcases hKer with ⟨v, ⟨i, hvi⟩, hBv⟩
    simp only [Bool.false_eq_true, false_iff]
    intro hInj
    have hSame : f2MatVec B v = f2MatVec B (fun _ => false) := by
      rw [hBv, f2MatVec_zero]
    have hvZero := hInj v (fun _ => false) hSame
    have hFalse : v i = false := congrFun hvZero i
    rw [hvi] at hFalse
    cases hFalse

/-- **Constructive Bank-Conflict Counterexample Extractor (`extractBankConflictPair`):**
Whenever `checkZeroBankConflict = false`, constructively returns two distinct warp threads that
collide on bank `0`. -/
@[expose] def extractBankConflictPair {k b : Nat}
    (P_bank : F2Mat b k) (M_swiz_inv : F2Mat k k) (A_thr : F2Mat k b) :
    Option ((Fin b → Bool) × (Fin b → Bool)) :=
  match f2Factorize (f2MatMul P_bank (f2MatMul M_swiz_inv A_thr)) with
  | .inl _ => none
  | .inr ⟨v, _, _⟩ => some (fun _ => false, v)

theorem extractBankConflictPair_sound {k b : Nat}
    (P_bank : F2Mat b k) (M_swiz_inv : F2Mat k k) (A_thr : F2Mat k b)
    (hFail : checkZeroBankConflict P_bank M_swiz_inv A_thr = false) :
    ∃ t₁ t₂ : Fin b → Bool,
      extractBankConflictPair P_bank M_swiz_inv A_thr = some (t₁, t₂) ∧
      t₁ ≠ t₂ ∧
      sramBankOf P_bank M_swiz_inv A_thr t₁ = sramBankOf P_bank M_swiz_inv A_thr t₂ := by
  unfold checkZeroBankConflict detF2 at hFail
  unfold extractBankConflictPair sramBankOf
  cases hFac : f2Factorize (f2MatMul P_bank (f2MatMul M_swiz_inv A_thr)) with
  | inl _ => rw [hFac] at hFail; cases hFail
  | inr hKer =>
    rcases hKer with ⟨v, ⟨i, hvi⟩, hBv⟩
    refine ⟨fun _ => false, v, rfl, ?_, ?_⟩
    · intro hEq
      have : (fun _ : Fin b => false) i = v i := congrFun hEq i
      rw [hvi] at this
      cases this
    · rw [f2MatVec_zero, hBv]

/-! ### 4.1 Theorem 2.1 Part I & II: Distributed Layout MLE Pullback & Paired Swizzle MBP -/

/-- Bijective bit-coordinate permutation $\pi : \mathrm{Fin}\;k \xrightarrow{\sim} \mathrm{Fin}\;k$. -/
structure BijectiveBitPerm (k : Nat) where
  fwd       : Fin k → Fin k
  inv       : Fin k → Fin k
  left_inv  : ∀ i : Fin k, inv (fwd i) = i
  right_inv : ∀ j : Fin k, fwd (inv j) = j

/-- Distributed register/thread/warp layout $y_j = a_{\pi^{-1}(j)} \oplus c_j$. -/
structure DistributedTileLayout (k : Nat) where
  perm     : BijectiveBitPerm k
  xorShift : Fin k → Bool

/-- Physical-to-logical coordinate map $a \mapsto P_\pi a \oplus c$. -/
@[expose] def applyDistLayout {k : Nat} (L : DistributedTileLayout k)
    (a : Fin k → Bool) : Fin k → Bool :=
  fun j => xor (a (L.perm.inv j)) (L.xorShift j)

/-- Dual challenge pullback $r \mapsto P_\pi^\top r^{(c)}$ over `CommRingModel R`. -/
@[expose] def pullbackChallenge {R : Type u} {k : Nat} (C : CommRingModel R)
    (L : DistributedTileLayout k) (r : Fin k → R) : Fin k → R :=
  fun j =>
    let rSrc := r (L.perm.inv j)
    if L.xorShift j then C.add C.one (C.neg rSrc) else rSrc

private theorem eq1_neg_shift {R : Type u} (C : CommRingModel R) (r : R) (c α : Bool) :
    C.eq1 (if c then C.add C.one (C.neg r) else r) (xor α c) = C.eq1 r α := by
  cases c
  · simp
  · simp only [↓reduceIte, Bool.xor_true]
    cases α
    · dsimp only [CommRingModel.eq1]; simp
    · dsimp only [CommRingModel.eq1]
      have hInv : ∀ x : R, C.add C.one (C.neg (C.add C.one (C.neg x))) = x := by
        intro x
        have hSum : C.add (C.add C.one (C.neg x)) x = C.one := by
          rw [C.add_assoc, C.add_left_neg, C.add_zero]
        have h2 : C.add (C.neg (C.add C.one (C.neg x))) C.one = x := by
          calc C.add (C.neg (C.add C.one (C.neg x))) C.one
             = C.add (C.neg (C.add C.one (C.neg x))) (C.add (C.add C.one (C.neg x)) x) :=
                congrArg (C.add (C.neg (C.add C.one (C.neg x)))) hSum.symm
           _ = C.add (C.add (C.neg (C.add C.one (C.neg x))) (C.add C.one (C.neg x))) x := by
                rw [← C.add_assoc]
           _ = x := by rw [C.add_left_neg, C.zero_add]
        rw [C.add_comm C.one _]
        exact h2
      exact hInv r

/-- **Width-1 (`w = 1`) Scheduled MBP for Any Distributed Register/Thread/Warp Layout.** -/
@[expose] def distLayoutMbp {R : Type u} (C : CommRingModel R) {k : Nat}
    (L : DistributedTileLayout k) : MBP R (k + k) 1 where
  u      := fun _ => C.one
  layers := ((finRange k).map fun j =>
    PredClause.pair (leftCoord (L.perm.inv j)) (rightCoord j)
      (fun α β => β == xor α (L.xorShift j))).map (compilePredLayer C)
  v      := fun _ => C.one

theorem distLayoutMbp_isReadOnce {R : Type u} (C : CommRingModel R) {k : Nat}
    (L : DistributedTileLayout k) : (distLayoutMbp C L).IsReadOnce := by
  unfold MBP.IsReadOnce distLayoutMbp
  dsimp only
  have hVars : ∀ l : List (Fin k),
      layersVars ((l.map fun j =>
        PredClause.pair (leftCoord (L.perm.inv j)) (rightCoord j)
          (fun α β => β == xor α (L.xorShift j))).map (compilePredLayer C)) =
      pairCollect (fun j => leftCoord (L.perm.inv j)) rightCoord l := by
    intro l
    induction l with
    | nil => rfl
    | cons _ js ih =>
      dsimp only [List.map, compilePredLayer, layersVars, Layer.vars,
        List.cons_append, List.nil_append, pairCollect]
      rw [ih]
  rw [hVars]
  have hInvInj : ∀ a b : Fin k, leftCoord (L.perm.inv a) = leftCoord (L.perm.inv b) → a = b := by
    intro a b h
    have h1 := leftCoord_inj _ _ h
    calc a = L.perm.fwd (L.perm.inv a) := (L.perm.right_inv a).symm
       _ = L.perm.fwd (L.perm.inv b) := by rw [h1]
       _ = b := L.perm.right_inv b
  have hMem : ∀ {m : List (Fin k)} {z},
      z ∈ pairCollect (fun j => leftCoord (L.perm.inv j)) rightCoord m →
      ∃ y ∈ m, z = leftCoord (L.perm.inv y) ∨ z = rightCoord y := by
    intro m
    induction m with
    | nil => intro _ h; cases h
    | cons a as ihm =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h2
      · exact ⟨a, .head _, .inl rfl⟩
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact ⟨a, .head _, .inr rfl⟩
        · obtain ⟨y, hy, ho⟩ := ihm h3; exact ⟨y, .tail _ hy, ho⟩
  have hAux : ∀ {l : List (Fin k)}, VecNodup l →
      VecNodup (pairCollect (fun j => leftCoord (L.perm.inv j)) rightCoord l) := by
    intro l hl
    induction hl with
    | nil => exact .nil
    | @cons x _ hNot _ ih =>
      refine .cons ?_ (.cons ?_ ih)
      · intro hm
        rcases List.mem_cons.mp hm with h12 | hRest
        · exact leftCoord_ne_rightCoord _ _ h12
        · obtain ⟨y, hyIn, hOr⟩ := hMem hRest
          rcases hOr with hEq | hEq
          · exact hNot (hInvInj x y hEq ▸ hyIn)
          · exact leftCoord_ne_rightCoord _ _ hEq
      · intro hRest
        obtain ⟨y, hyIn, hOr⟩ := hMem hRest
        rcases hOr with hEq | hEq
        · exact leftCoord_ne_rightCoord _ _ hEq.symm
        · exact hNot (rightCoord_inj x y hEq ▸ hyIn)
  exact hAux (nodup_finRange k)

private theorem subCubeMle_pullback_aux {R : Type u} {k : Nat} (C : CommRingModel R)
    (L : DistributedTileLayout k) (T_log : (Fin k → Bool) → R) (r : Fin k → R) :
    (vars : List (Fin k)) → VecNodup vars →
    (baseA baseY : Fin k → Bool) →
    (∀ j : Fin k, j ∉ vars → baseY j = xor (baseA (L.perm.inv j)) (L.xorShift j)) →
      subCubeMle C (vars.map L.perm.inv) (fun a => T_log (applyDistLayout L a)) r baseA =
        subCubeMle C vars T_log (pullbackChallenge C L r) baseY
  | [], _, baseA, baseY, hAgree => by
    dsimp only [List.map, subCubeMle]
    refine congrArg T_log ?_
    funext j
    exact (hAgree j (fun h => by cases h)).symm
  | j :: js, .cons _ hJs, baseA, baseY, hAgree => by
    dsimp only [List.map, subCubeMle]
    have hRec : ∀ α : Bool,
        subCubeMle C (js.map L.perm.inv) (fun a => T_log (applyDistLayout L a)) r
          (setFin baseA (L.perm.inv j) α) =
        subCubeMle C js T_log (pullbackChallenge C L r)
          (setFin baseY j (xor α (L.xorShift j))) := by
      intro α
      apply subCubeMle_pullback_aux C L T_log r js hJs
      intro q hqNot
      unfold setFin
      if hqj : q = j then
        subst hqj
        simp
      else
        have hInvNe : L.perm.inv q ≠ L.perm.inv j := fun h => by
          apply hqj
          calc q = L.perm.fwd (L.perm.inv q) := (L.perm.right_inv q).symm
             _ = L.perm.fwd (L.perm.inv j) := by rw [h]
             _ = j := L.perm.right_inv j
        simp only [hqj, hInvNe, ↓reduceIte]
        exact hAgree q (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hTl
          · exact hqj rfl
          · exact hqNot hTl)
    rw [hRec false, hRec true]
    dsimp only [pullbackChallenge]
    cases hc : L.xorShift j
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
    · simp only [↓reduceIte]
      have h0 := eq1_neg_shift C (r (L.perm.inv j)) true false
      have h1 := eq1_neg_shift C (r (L.perm.inv j)) true true
      simp only [↓reduceIte, Bool.xor_true, Bool.not_false, Bool.not_true] at h0 h1 ⊢
      rw [h0, h1, C.add_comm]

private theorem perm_finRange_map_inv {k : Nat} (L : DistributedTileLayout k) :
    ListPerm (finRange k) ((finRange k).map L.perm.inv) := by
  have hInvInj : ∀ a b : Fin k, L.perm.inv a = L.perm.inv b → a = b := by
    intro a b h
    calc a = L.perm.fwd (L.perm.inv a) := (L.perm.right_inv a).symm
       _ = L.perm.fwd (L.perm.inv b) := by rw [h]
       _ = b := L.perm.right_inv b
  have hMapNodup : VecNodup ((finRange k).map L.perm.inv) := by
    have hAux : ∀ {l : List (Fin k)}, VecNodup l → VecNodup (l.map L.perm.inv) := by
      intro l hl
      induction hl with
      | nil => exact .nil
      | @cons x _ hNot _ ih =>
        refine .cons ?_ ih
        intro hIn
        obtain ⟨y, hyIn, hyEq⟩ := List.mem_map.mp hIn
        exact hNot (hInvInj y x hyEq ▸ hyIn)
    exact hAux (nodup_finRange k)
  have hEveryIn : ∀ i : Fin k, i ∈ (finRange k).map L.perm.inv := by
    intro i
    exact List.mem_map.mpr ⟨L.perm.fwd i, mem_finRange (L.perm.fwd i), L.perm.left_inv i⟩
  have hExtract : ∀ (src tgt : List (Fin k)),
      VecNodup src → VecNodup tgt →
      (∀ x, x ∈ src ↔ x ∈ tgt) → ListPerm src tgt := by
    intro src
    induction src with
    | nil =>
      intro tgt _ _ hIff
      cases tgt with
      | nil => exact .nil
      | cons y _ => cases (hIff y).mpr (.head _)
    | cons x xs ih =>
      intro tgt hSrcN hTgtN hIff
      cases hSrcN with
      | cons hxNot hXsN =>
        have hxInTgt : x ∈ tgt := (hIff x).mp (.head _)
        have hPullPerm : ∀ (l : List (Fin k)), x ∈ l → ListPerm (x :: eraseOne x l) l := by
          intro l hl
          induction l with
          | nil => cases hl
          | cons y ys ihl =>
            unfold eraseOne
            if hyx : y = x then
              subst hyx; simp only [↓reduceIte]; exact ListPerm.refl _
            else
              simp only [hyx, ↓reduceIte]
              rcases List.mem_cons.mp hl with rfl | hTl
              · exact absurd rfl hyx
              · exact .trans (.swap x y (eraseOne x ys)) (.cons y (ihl hTl))
        have hP2 : ListPerm (x :: eraseOne x tgt) tgt := hPullPerm tgt hxInTgt
        have hSym : ∀ {a b : List (Fin k)}, ListPerm a b → ListPerm b a := by
          intro a b hp
          induction hp with
          | nil => exact .nil
          | cons z _ ihp => exact .cons z ihp
          | swap u v l => exact .swap v u l
          | trans _ _ ih1 ih2 => exact .trans ih2 ih1
        have hEraseNodup : VecNodup (eraseOne x tgt) := by
          have hBoth := (hSym hP2).nodup hTgtN
          cases hBoth with
          | cons _ hTl => exact hTl
        have hSubIff : ∀ z, z ∈ xs ↔ z ∈ eraseOne x tgt := by
          intro z
          constructor
          · intro hzXs
            have hzx : z ≠ x := fun he => hxNot (he ▸ hzXs)
            have hzTgt : z ∈ tgt := (hIff z).mp (.tail _ hzXs)
            have hBothMem := ((hSym hP2).mem_iff z).mp hzTgt
            rcases List.mem_cons.mp hBothMem with hEq | hInE
            · exact absurd hEq hzx
            · exact hInE
          · intro hzE
            have hInTgt : z ∈ tgt := (hP2.mem_iff z).mp (.tail _ hzE)
            rcases List.mem_cons.mp ((hIff z).mpr hInTgt) with rfl | hInXs
            · have hBoth := (hSym hP2).nodup hTgtN
              cases hBoth with
              | cons hxNotE _ => exact absurd hzE hxNotE
            · exact hInXs
        exact .trans (.cons x (ih (eraseOne x tgt) hXsN hEraseNodup hSubIff)) hP2
  exact hExtract (finRange k) ((finRange k).map L.perm.inv)
    (nodup_finRange k) hMapNodup (fun i => ⟨fun _ => hEveryIn i, fun _ => mem_finRange i⟩)

private theorem subCubeMle_perm_local {R : Type u} {n : Nat} (C : CommRingModel R)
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
      dsimp only [subCubeMle]
      rw [C.left_distrib, C.left_distrib, C.left_distrib, C.left_distrib,
          setFin_comm base false false hij,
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
  | trans h₁ _ ih₁ ih₂ =>
    exact (ih₁ hNodup base).trans (ih₂ (h₁.nodup hNodup) base)

/-- **Theorem 2.1 Part I (*Accelerator-Layout-IS-Proof-Layout* — Distributed MLE Point Pullback):**
For every commutative ring `R`, every logical tensor `T_log : (Fin k → Bool) → R`, every
bijective distributed register/thread/warp layout `L`, and every evaluation point `r : Fin k → R`,
the physical tensor's MLE equals `T_log`'s MLE at the zero-cost pulled-back point `pullbackChallenge C L r`. -/
theorem distributedLayout_mle_pullback {R : Type u} {k : Nat} (C : CommRingModel R)
    (L : DistributedTileLayout k) (T_log : (Fin k → Bool) → R) (r : Fin k → R) :
    mle C (fun a => T_log (applyDistLayout L a)) r =
      mle C T_log (pullbackChallenge C L r) := by
  unfold mle
  rw [subCubeMle_perm_local C (perm_finRange_map_inv L) (nodup_finRange k)]
  exact subCubeMle_pullback_aux C L T_log r (finRange k) (nodup_finRange k)
    (fun _ => false) (fun _ => false) (fun j hNot => absurd (mem_finRange j) hNot)

/-- **Constant-Width Paired XOR Bank-Swizzle MBP (`xorSwizzle2BitMbp`):**
On a swizzled `(colBankBit, rowPhaseBit)` pair `(a_col, a_row) ↦ (a_col ⊕ a_row, a_row)`,
scheduling `(a_row, y_row)` then `(a_col, y_col)` realizes the 2-bit XOR swizzle in constant width `2`! -/
@[expose] def xorSwizzle2BitMbp {R : Type u} (C : CommRingModel R) : MBP R 4 2 where
  u := optBasisVec C (some ⟨0, by decide⟩)
  layers :=
    [ Layer.pair ⟨1, by decide⟩ ⟨3, by decide⟩ (fun aRow yRow =>
        deltaToMat C (fun _ =>
          if aRow == yRow then
            some (if aRow then ⟨1, by decide⟩ else ⟨0, by decide⟩)
          else none)),
      Layer.pair ⟨0, by decide⟩ ⟨2, by decide⟩ (fun aCol yCol =>
        deltaToMat C (fun q =>
          let phase := decide (q.val = 1)
          if yCol == xor aCol phase then some ⟨0, by decide⟩ else none)) ]
  v := optBasisVec C (some ⟨0, by decide⟩)

theorem xorSwizzle2BitMbp_isReadOnce {R : Type u} (C : CommRingModel R) :
    (xorSwizzle2BitMbp C).IsReadOnce := by
  apply vecNodup_of_vecNodupB
  have hVars : layersVars (xorSwizzle2BitMbp C).layers =
      [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩] := rfl
  rw [hVars]
  decide

theorem xorSwizzle2BitMbp_exact (aCol aRow yCol yRow : Bool) :
    evalBool gf2RingModel (xorSwizzle2BitMbp gf2RingModel)
      (fun i => match i.val with | 0 => aCol | 1 => aRow | 2 => yCol | _ => yRow) =
    ((yRow == aRow) && (yCol == xor aCol aRow)) := by
  cases aCol <;> cases aRow <;> cases yCol <;> cases yRow <;> decide

/-- General Boolean evaluation of width-2 `xorSwizzle2BitMbp` over **any** `CommRingModel R`. -/
theorem xorSwizzle2BitMbp_evalBool {R : Type u} (C : CommRingModel R) (x : Fin 4 → Bool) :
    evalBool C (xorSwizzle2BitMbp C) x =
      C.ofBool ((x ⟨3, by decide⟩ == x ⟨1, by decide⟩) &&
                (x ⟨2, by decide⟩ == xor (x ⟨0, by decide⟩) (x ⟨1, by decide⟩))) := by
  unfold evalBool xorSwizzle2BitMbp evalLayersBool
  dsimp only
  rw [vecMat_optBasisVec_delta C]
  dsimp only [evalLayersBool]
  rw [vecMat_optBasisVec_delta C, vecDot_optBasisVec C]
  cases h0 : x ⟨0, by decide⟩ <;> cases h1 : x ⟨1, by decide⟩ <;>
    cases h2 : x ⟨2, by decide⟩ <;> cases h3 : x ⟨3, by decide⟩ <;>
    rfl

/-- Exact Boolean characterization of width-2 `xorSwizzle2BitMbp` over any non-trivial `CommRingModel R`. -/
theorem xorSwizzle2BitMbp_evalBool_eq_one_iff {R : Type u} (C : CommRingModel R)
    (hNonTriv : C.one ≠ C.zero) (aCol aRow yCol yRow : Bool) :
    evalBool C (xorSwizzle2BitMbp C)
      (fun i => match i.val with | 0 => aCol | 1 => aRow | 2 => yCol | _ => yRow) = C.one ↔
      (yRow = aRow ∧ yCol = xor aCol aRow) := by
  rw [xorSwizzle2BitMbp_evalBool C]
  cases aCol <;> cases aRow <;> cases yCol <;> cases yRow <;>
    simp only [CommRingModel.ofBool, Bool.false_eq_true, Bool.true_eq_false,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      beq_self_eq_true, Bool.and_true, ↓reduceIte,
      and_self, and_false, false_and, iff_false] <;>
    first | rfl | exact Ne.symm hNonTriv

/-- **Exact Fast-MLE Contraction for Width-2 Upper-Triangular XOR Bank-Swizzle MBP
(`xorSwizzle2BitMbp_evalMleFast_eq_mle`):**
Over any `CommRingModel R`, `evalMleFast C (xorSwizzle2BitMbp C) z` computes the exact multilinear
extension of the 2-bit XOR bank-swizzle indicator in 2 constant-width (`w = 2`) layers. -/
theorem xorSwizzle2BitMbp_evalMleFast_eq_mle {R : Type u} (C : CommRingModel R)
    (z : Fin 4 → R) :
    evalMleFast C (xorSwizzle2BitMbp C) z =
      mle C (fun x =>
        C.ofBool ((x ⟨3, by decide⟩ == x ⟨1, by decide⟩) &&
                  (x ⟨2, by decide⟩ == xor (x ⟨0, by decide⟩) (x ⟨1, by decide⟩)))) z := by
  rw [mbp_evalMleFast_eq_mle C (xorSwizzle2BitMbp C) (xorSwizzle2BitMbp_isReadOnce C) z]
  refine congrArg (fun fn => mle C fn z) ?_
  funext x
  exact xorSwizzle2BitMbp_evalBool C x

/-! ### 4.1b General $k$-Bit $\mathbb{F}_2$ Linear Layouts (`CuTe`/`Teal`) & Segment-Aware Sub-Warp Bank Conflicts -/

/-- General $k$-bit $\mathbb{F}_2$ linear layout mapping physical resource bits
(lane / register / bank coordinates) to logical tensor bit coordinates via `mat : F2Mat k k`. -/
structure F2LinearLayout (k : Nat) where
  mat : F2Mat k k

/-- Certified bijective $\mathbb{F}_2$-linear permutation of the $k$-bit hypercube `{0,1}^k`. -/
structure F2HypercubePerm (k : Nat) where
  fwdMat    : F2Mat k k
  invMat    : F2Mat k k
  left_inv  : ∀ v : Fin k → Bool, f2MatVec invMat (f2MatVec fwdMat v) = v
  right_inv : ∀ u : Fin k → Bool, f2MatVec fwdMat (f2MatVec invMat u) = u

/-- Compile an arbitrary $k$-bit `F2LinearLayout` into a certified `F2HypercubePerm k`
using `f2Factorize` whenever `detF2 L.mat = true`. -/
@[expose] def compileF2LinearLayoutToPerm {k : Nat} (L : F2LinearLayout k) :
    Option (F2HypercubePerm k) :=
  match f2Factorize L.mat with
  | .inl ⟨inv, hL⟩ =>
    have hR : f2MatMul L.mat inv = f2Identity k := f2MatMul_right_inv_of_left_inv hL
    some {
      fwdMat    := L.mat
      invMat    := inv
      left_inv  := fun v => by rw [← f2MatVec_mul, hL, f2MatVec_id]
      right_inv := fun u => by rw [← f2MatVec_mul, hR, f2MatVec_id]
    }
  | .inr _ => none

/-- Exhaustive sum $\sum_{x \in \{0,1\}^k} g(x)$ over the $k$-bit Boolean hypercube. -/
@[expose] def cubeSum1 {R : Type u} (C : CommRingModel R) :
    {k : Nat} → ((Fin k → Bool) → R) → R
  | 0, g => g emptyFinVec
  | _ + 1, g =>
    C.add (cubeSum1 C (fun tl => g (consFin false tl)))
          (cubeSum1 C (fun tl => g (consFin true tl)))

/-- Pullback evaluation of an arbitrary invertible $k$-bit $\mathbb{F}_2$ linear layout over any
`CommRingModel R`: $\sum_{y \in \{0,1\}^k} \mathrm{eq}(r, M^{-1} y)\,T_{\mathrm{log}}(y)$. -/
@[expose] def f2LinearLayoutMlePullback {R : Type u} {k : Nat} (C : CommRingModel R)
    (L : F2LinearLayout k) (T_log : (Fin k → Bool) → R) (r : Fin k → R) : Option R :=
  (compileF2LinearLayoutToPerm L).map fun P =>
    cubeSum1 C (fun y => C.mul (eqBasis C r (f2MatVec P.invMat y)) (T_log y))

/-- **Bijectivity of Arbitrary $k$-Bit `F2LinearLayout` (`f2LinearLayout_bijective_of_detF2`):**
Whenever `detF2 L.mat = true`, `compileF2LinearLayoutToPerm L` produces a two-sided inverse matrix
satisfying `inv * (mat * v) = v` and `mat * (inv * u) = u` for all `v, u ∈ F2^k`. -/
theorem f2LinearLayout_bijective_of_detF2 {k : Nat} (L : F2LinearLayout k)
    (hDet : detF2 L.mat = true) :
    ∃ P : F2HypercubePerm k,
      compileF2LinearLayoutToPerm L = some P ∧
      P.fwdMat = L.mat ∧
      (∀ v : Fin k → Bool, f2MatVec P.invMat (f2MatVec L.mat v) = v) ∧
      (∀ u : Fin k → Bool, f2MatVec L.mat (f2MatVec P.invMat u) = u) := by
  unfold detF2 at hDet
  unfold compileF2LinearLayoutToPerm
  cases hFac : f2Factorize L.mat with
  | inr _ => rw [hFac] at hDet; cases hDet
  | inl hInv =>
    rcases hInv with ⟨inv, hL⟩
    have hR : f2MatMul L.mat inv = f2Identity k := f2MatMul_right_inv_of_left_inv hL
    refine ⟨{
      fwdMat    := L.mat
      invMat    := inv
      left_inv  := fun v => by rw [← f2MatVec_mul, hL, f2MatVec_id]
      right_inv := fun u => by rw [← f2MatVec_mul, hR, f2MatVec_id]
    }, rfl, rfl, ?_, ?_⟩
    · intro v; rw [← f2MatVec_mul, hL, f2MatVec_id]
    · intro u; rw [← f2MatVec_mul, hR, f2MatVec_id]

theorem mul_cubeSum1 {R : Type u} (C : CommRingModel R) (c : R) :
    {k : Nat} → (g : (Fin k → Bool) → R) →
      C.mul c (cubeSum1 C g) = cubeSum1 C (fun x => C.mul c (g x))
  | 0, _ => rfl
  | _ + 1, g => by
    unfold cubeSum1
    rw [C.left_distrib, mul_cubeSum1 C c, mul_cubeSum1 C c]

private theorem setFin_consFin_succ {α : Type u} {k : Nat}
    (b₀ : α) (base : Fin k → α) (i : Fin k) (val : α) :
    setFin (consFin b₀ base) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ val =
      consFin b₀ (setFin base i val) := by
  funext ⟨q, hq⟩
  cases q with
  | zero =>
    unfold setFin consFin
    have hNe : (⟨0, hq⟩ : Fin (k + 1)) ≠ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ :=
      fun h => by cases congrArg Fin.val h
    simp only [hNe, ↓reduceIte]
  | succ q' =>
    unfold setFin consFin
    by_cases hEq : (⟨q', Nat.lt_of_succ_lt_succ hq⟩ : Fin k) = i
    · have hEq' : (⟨q' + 1, hq⟩ : Fin (k + 1)) = ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ :=
        Fin.ext (congrArg (fun x => x.val + 1) hEq)
      simp only [hEq, hEq', ↓reduceIte]
    · have hNe' : (⟨q' + 1, hq⟩ : Fin (k + 1)) ≠ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ :=
        fun h => hEq (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
      simp only [hEq, hNe', ↓reduceIte]

private theorem subCubeMle_map_succ {R : Type u} {k : Nat} (C : CommRingModel R)
    (f : (Fin (k + 1) → Bool) → R) (r : Fin (k + 1) → R) (b₀ : Bool) :
    (vars : List (Fin k)) → (base : Fin k → Bool) →
      subCubeMle C (vars.map fun j => (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (k + 1)))
        f r (consFin b₀ base) =
      subCubeMle C vars (fun tl => f (consFin b₀ tl)) (tailFin r) base
  | [], _ => rfl
  | i :: rest, base => by
    dsimp only [List.map, subCubeMle]
    rw [setFin_consFin_succ b₀ base i false,
        setFin_consFin_succ b₀ base i true,
        subCubeMle_map_succ C f r b₀ rest (setFin base i false),
        subCubeMle_map_succ C f r b₀ rest (setFin base i true)]
    rfl

theorem mle_eq_cubeSum1 {R : Type u} (C : CommRingModel R) :
    {k : Nat} → (f : (Fin k → Bool) → R) → (r : Fin k → R) →
      mle C f r = cubeSum1 C (fun a => C.mul (eqBasis C r a) (f a))
  | 0, f, r => by
    dsimp only [mle, finRange, subCubeMle, cubeSum1, eqBasis]
    rw [C.one_mul]
    refine congrArg f ?_
    funext i
    exact Fin.elim0 i
  | k + 1, f, r => by
    unfold mle finRange
    dsimp only [subCubeMle]
    have hSet : ∀ α : Bool,
        setFin (fun _ : Fin (k + 1) => false) ⟨0, Nat.zero_lt_succ k⟩ α =
          consFin α (fun _ : Fin k => false) := by
      intro α
      funext ⟨q, hq⟩
      cases q with
      | zero => rfl
      | succ q' =>
        unfold setFin consFin
        have hNe : (⟨q' + 1, hq⟩ : Fin (k + 1)) ≠ ⟨0, Nat.zero_lt_succ k⟩ :=
          fun h => by cases congrArg Fin.val h
        simp only [hNe, ↓reduceIte]
    rw [hSet false, hSet true,
        subCubeMle_map_succ C f r false (finRange k) (fun _ => false),
        subCubeMle_map_succ C f r true (finRange k) (fun _ => false)]
    change C.add
      (C.mul (C.eq1 (headFin r) false) (mle C (fun tl => f (consFin false tl)) (tailFin r)))
      (C.mul (C.eq1 (headFin r) true) (mle C (fun tl => f (consFin true tl)) (tailFin r))) =
      C.add
        (cubeSum1 C (fun tl => C.mul (eqBasis C r (consFin false tl)) (f (consFin false tl))))
        (cubeSum1 C (fun tl => C.mul (eqBasis C r (consFin true tl)) (f (consFin true tl))))
    rw [mle_eq_cubeSum1 C (fun tl => f (consFin false tl)) (tailFin r),
        mle_eq_cubeSum1 C (fun tl => f (consFin true tl)) (tailFin r),
        mul_cubeSum1 C (C.eq1 (headFin r) false),
        mul_cubeSum1 C (C.eq1 (headFin r) true)]
    congr 1
    · refine congrArg (cubeSum1 C) ?_
      funext tl
      dsimp only [eqBasis, headFin, tailFin]
      rw [← C.mul_assoc]
      rfl
    · refine congrArg (cubeSum1 C) ?_
      funext tl
      dsimp only [eqBasis, headFin, tailFin]
      rw [← C.mul_assoc]
      rfl

private def decEqBoolVec (k : Nat) (a b : Fin k → Bool) : Decidable (a = b) :=
  if h : boolVecEqB a b = true then
    isTrue (by
      funext i
      unfold boolVecEqB at h
      have hAll : ∀ (l : List (Fin k)), l.all (fun x => a x == b x) = true →
          ∀ x ∈ l, (a x == b x) = true := by
        intro l
        induction l with
        | nil => intro _ _ hm; cases hm
        | cons hd tl ih =>
          intro hA x hx
          simp only [List.all, Bool.and_eq_true] at hA
          rcases List.mem_cons.mp hx with rfl | hTl
          · exact hA.1
          · exact ih hA.2 x hTl
      exact beq_iff_eq.mp (hAll (finRange k) h i (mem_finRange i)))
  else
    isFalse (fun hEq => by
      apply h
      subst hEq
      unfold boolVecEqB
      have hRefl : ∀ (l : List (Fin k)), l.all (fun x => a x == a x) = true := by
        intro l
        induction l with
        | nil => rfl
        | cons hd tl ih =>
          simp only [List.all, Bool.and_eq_true]
          exact ⟨by cases a hd <;> rfl, ih⟩
      exact hRefl (finRange k))

private def listSum {R : Type u} (C : CommRingModel R) : List R → R
  | [] => C.zero
  | x :: xs => C.add x (listSum C xs)

private theorem listSum_append {R : Type u} (C : CommRingModel R) :
    (l₁ l₂ : List R) → listSum C (l₁ ++ l₂) = C.add (listSum C l₁) (listSum C l₂)
  | [], l₂ => (C.zero_add (listSum C l₂)).symm
  | x :: xs, l₂ => by
    dsimp only [List.cons_append, listSum]
    rw [listSum_append C xs l₂, C.add_assoc]

private theorem listSum_perm {α : Type} {R : Type u} (C : CommRingModel R)
    {l₁ l₂ : List α} (hp : ListPerm l₁ l₂) (g : α → R) :
    listSum C (l₁.map g) = listSum C (l₂.map g) := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    dsimp only [List.map, listSum]
    rw [ih]
  | swap x y rest =>
    dsimp only [List.map, listSum]
    rw [← C.add_assoc, C.add_comm (g x) (g y), C.add_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def allBoolVecs : (k : Nat) → List (Fin k → Bool)
  | 0 => [emptyFinVec]
  | k + 1 => (allBoolVecs k).map (consFin false) ++ (allBoolVecs k).map (consFin true)

private theorem cubeSum1_eq_listSum {R : Type u} (C : CommRingModel R) :
    {k : Nat} → (g : (Fin k → Bool) → R) →
      cubeSum1 C g = listSum C ((allBoolVecs k).map g)
  | 0, g => by
    dsimp only [cubeSum1, allBoolVecs, List.map, listSum]
    exact (C.add_zero (g emptyFinVec)).symm
  | k + 1, g => by
    dsimp only [cubeSum1, allBoolVecs]
    rw [List.map_append, listSum_append, List.map_map, List.map_map,
        cubeSum1_eq_listSum C (fun tl => g (consFin false tl)),
        cubeSum1_eq_listSum C (fun tl => g (consFin true tl))]
    rfl

private theorem mem_allBoolVecs : {k : Nat} → (v : Fin k → Bool) → v ∈ allBoolVecs k
  | 0, v => by
    have hEq : v = emptyFinVec := by funext i; exact Fin.elim0 i
    subst hEq
    exact .head _
  | k + 1, v => by
    unfold allBoolVecs
    rw [← consFin_eta v]
    cases headFin v with
    | false =>
      exact List.mem_append_left _ (List.mem_map.mpr ⟨tailFin v, mem_allBoolVecs (tailFin v), rfl⟩)
    | true =>
      exact List.mem_append_right _ (List.mem_map.mpr ⟨tailFin v, mem_allBoolVecs (tailFin v), rfl⟩)

private theorem consFin_inj {k : Nat} (b : Bool) {a₁ a₂ : Fin k → Bool}
    (h : consFin b a₁ = consFin b a₂) : a₁ = a₂ := by
  funext i
  exact congrFun h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

private theorem vecNodup_map_inj_local {α β : Type} {f : α → β}
    (hf : ∀ a b : α, f a = f b → a = b) :
    {l : List α} → VecNodup l → VecNodup (l.map f)
  | [], .nil => .nil
  | x :: xs, .cons hNot hTl => by
    refine .cons ?_ (vecNodup_map_inj_local hf hTl)
    intro hIn
    obtain ⟨y, hyIn, hyEq⟩ := List.mem_map.mp hIn
    exact hNot (hf y x hyEq ▸ hyIn)

private theorem vecNodup_append_local {α : Type} :
    {a b : List α} → VecNodup a → VecNodup b → (∀ x, x ∈ a → x ∉ b) → VecNodup (a ++ b)
  | _, _, .nil, hb, _ => hb
  | _, _, .cons hNot haTl, hb, hDisj =>
    .cons
      (fun hIn => match List.mem_append.mp hIn with
        | .inl h1 => hNot h1
        | .inr h2 => hDisj _ (.head _) h2)
      (vecNodup_append_local haTl hb (fun z hz => hDisj z (.tail _ hz)))

private theorem nodup_allBoolVecs : (k : Nat) → VecNodup (allBoolVecs k)
  | 0 => .cons (fun h => by cases h) .nil
  | k + 1 => by
    unfold allBoolVecs
    refine vecNodup_append_local
      (vecNodup_map_inj_local (fun _ _ h => consFin_inj false h) (nodup_allBoolVecs k))
      (vecNodup_map_inj_local (fun _ _ h => consFin_inj true h) (nodup_allBoolVecs k)) ?_
    intro x hx0 hx1
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx0
    obtain ⟨b, _, hEq⟩ := List.mem_map.mp hx1
    have h0 := congrFun hEq ⟨0, Nat.zero_lt_succ k⟩
    cases h0

private theorem listPerm_of_nodup_mem_iff {α : Type} [DecidableEq α] :
    (src tgt : List α) → VecNodup src → VecNodup tgt →
    (∀ x, x ∈ src ↔ x ∈ tgt) → ListPerm src tgt
  | [], [], _, _, _ => .nil
  | [], y :: _, _, _, hIff => by cases (hIff y).mpr (.head _)
  | x :: xs, tgt, .cons hxNot hXsN, hTgtN, hIff => by
    have hxInTgt : x ∈ tgt := (hIff x).mp (.head _)
    have hPullPerm : ∀ (l : List α), x ∈ l → ListPerm (x :: eraseOne x l) l := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons y ys ihl =>
        unfold eraseOne
        if hyx : y = x then
          subst hyx; simp only [↓reduceIte]; exact ListPerm.refl _
        else
          simp only [hyx, ↓reduceIte]
          rcases List.mem_cons.mp hl with rfl | hTl
          · exact absurd rfl hyx
          · exact .trans (.swap x y (eraseOne x ys)) (.cons y (ihl hTl))
    have hP2 : ListPerm (x :: eraseOne x tgt) tgt := hPullPerm tgt hxInTgt
    have hSym : ∀ {a b : List α}, ListPerm a b → ListPerm b a := by
      intro a b hp
      induction hp with
      | nil => exact .nil
      | cons z _ ihp => exact .cons z ihp
      | swap u v l => exact .swap v u l
      | trans _ _ ih1 ih2 => exact .trans ih2 ih1
    have hEraseNodup : VecNodup (eraseOne x tgt) := by
      have hBoth := (hSym hP2).nodup hTgtN
      cases hBoth with
      | cons _ hTl => exact hTl
    have hSubIff : ∀ z, z ∈ xs ↔ z ∈ eraseOne x tgt := by
      intro z
      constructor
      · intro hzXs
        have hzx : z ≠ x := fun he => hxNot (he ▸ hzXs)
        have hzTgt : z ∈ tgt := (hIff z).mp (.tail _ hzXs)
        have hBothMem := ((hSym hP2).mem_iff z).mp hzTgt
        rcases List.mem_cons.mp hBothMem with hEq | hInE
        · exact absurd hEq hzx
        · exact hInE
      · intro hzE
        have hInTgt : z ∈ tgt := (hP2.mem_iff z).mp (.tail _ hzE)
        rcases List.mem_cons.mp ((hIff z).mpr hInTgt) with rfl | hInXs
        · have hBoth := (hSym hP2).nodup hTgtN
          cases hBoth with
          | cons hxNotE _ => exact absurd hzE hxNotE
        · exact hInXs
    exact .trans (.cons x (listPerm_of_nodup_mem_iff xs (eraseOne x tgt) hXsN hEraseNodup hSubIff)) hP2

private theorem cubeSum1_bijection {R : Type u} {k : Nat} (C : CommRingModel R)
    (fwd inv : (Fin k → Bool) → (Fin k → Bool))
    (hLeft : ∀ a, inv (fwd a) = a)
    (hRight : ∀ y, fwd (inv y) = y)
    (g : (Fin k → Bool) → R) :
    cubeSum1 C (fun a => g (fwd a)) = cubeSum1 C g := by
  letI : DecidableEq (Fin k → Bool) := decEqBoolVec k
  have hInj : ∀ a b, fwd a = fwd b → a = b := fun a b h => by
    rw [← hLeft a, ← hLeft b, h]
  have hMapNodup : VecNodup ((allBoolVecs k).map fwd) :=
    vecNodup_map_inj_local hInj (nodup_allBoolVecs k)
  have hMemIff : ∀ y, y ∈ allBoolVecs k ↔ y ∈ (allBoolVecs k).map fwd := fun y =>
    ⟨fun _ => List.mem_map.mpr ⟨inv y, mem_allBoolVecs (inv y), hRight y⟩,
     fun _ => mem_allBoolVecs y⟩
  have hPerm : ListPerm (allBoolVecs k) ((allBoolVecs k).map fwd) :=
    listPerm_of_nodup_mem_iff (allBoolVecs k) ((allBoolVecs k).map fwd)
      (nodup_allBoolVecs k) hMapNodup hMemIff
  rw [cubeSum1_eq_listSum C (fun a => g (fwd a)),
      cubeSum1_eq_listSum C g,
      listSum_perm C hPerm g,
      List.map_map]
  rfl

/-- **Exact MLE Pullback for Arbitrary $k$-Bit `F2LinearLayout` (`f2LinearLayout_mle_pullback_exact`):**
Over any `CommRingModel R`, for every invertible $k$-bit `F2LinearLayout L` (`detF2 L.mat = true`),
every logical tensor `T_log : (Fin k → Bool) → R`, and every challenge point `r : Fin k → R`,
`f2LinearLayoutMlePullback C L T_log r` equals `some (mle C (fun a => T_log (f2MatVec L.mat a)) r)`. -/
theorem f2LinearLayout_mle_pullback_exact {R : Type u} {k : Nat} (C : CommRingModel R)
    (L : F2LinearLayout k) (hDet : detF2 L.mat = true)
    (T_log : (Fin k → Bool) → R) (r : Fin k → R) :
    f2LinearLayoutMlePullback C L T_log r =
      some (mle C (fun a => T_log (f2MatVec L.mat a)) r) := by
  obtain ⟨P, hComp, hFwd, hLeft, hRight⟩ := f2LinearLayout_bijective_of_detF2 L hDet
  unfold f2LinearLayoutMlePullback
  rw [hComp]
  simp only [Option.map_some, Option.some.injEq]
  rw [mle_eq_cubeSum1 C (fun a => T_log (f2MatVec L.mat a)) r]
  have hReindex := cubeSum1_bijection C (f2MatVec L.mat) (f2MatVec P.invMat) hLeft hRight
    (fun y => C.mul (eqBasis C r (f2MatVec P.invMat y)) (T_log y))
  rw [← hReindex]
  refine congrArg (cubeSum1 C) ?_
  funext a
  rw [hLeft a]

/-- Boolean-vertex specialization of `f2LinearLayout_mle_pullback_exact`. -/
theorem f2LinearLayout_mle_pullback_on_bool {R : Type u} {k : Nat} (C : CommRingModel R)
    (L : F2LinearLayout k) (hDet : detF2 L.mat = true)
    (T_log : (Fin k → Bool) → R) (a : Fin k → Bool) :
    f2LinearLayoutMlePullback C L T_log (C.ofBoolVec a) =
      some (T_log (f2MatVec L.mat a)) := by
  rw [f2LinearLayout_mle_pullback_exact C L hDet T_log (C.ofBoolVec a),
      mle_agrees_on_bool C (fun x => T_log (f2MatVec L.mat x)) a]

/-- $\mathbb{F}_2$ dot product of a Boolean projection row against the binary bits of `t : Nat`. -/
@[expose] def f2RowDotNat (row : List Bool) (t : Nat) : Bool :=
  let rec go (j : Nat) : List Bool → Bool
    | [] => false
    | c :: cs => xor (c && testBitNat t j) (go (j + 1) cs)
  go 0 row

/-- Apply an $\mathbb{F}_2$ projection matrix `M : List (List Bool)` to thread index `t : Nat`. -/
@[expose] def f2ListMatApply (M : List (List Bool)) (t : Nat) : List Bool :=
  M.map (fun row => f2RowDotNat row t)

/-- Constructive check that every bit in a Boolean vector is `false`. -/
@[expose] def allFalseList : List Bool → Bool
  | [] => true
  | b :: bs => (!b) && allFalseList bs

/-- **Segment-Aware `Teal`/`CuTe` Sub-Warp Bank-Conflict Checker (`checkSegmentFreeBankConflict`):**
Checks over `Fin (2 ^ tBits)` that no two distinct intra-warp threads `t₁ ≠ t₂` collide on the
same SRAM bank (`bankProj · t₁ = bankProj · t₂`) while addressing **different** SRAM segments/words
(`segProj · t₁ ≠ segProj · t₂`), allowing conflict-free broadcast within the same word! -/
@[expose] def checkSegmentFreeBankConflict (tBits : Nat)
    (bankProj segProj : List (List Bool)) : Bool :=
  (finRange (2 ^ tBits)).all fun δ =>
    if allFalseList (f2ListMatApply bankProj δ.val) then
      allFalseList (f2ListMatApply segProj δ.val)
    else
      true

/-- Constructive extractor returning a colliding pair `(0, δ)` whenever
`checkSegmentFreeBankConflict` detects a segment-aware SRAM bank conflict. -/
@[expose] def extractSegmentBankConflictPair (tBits : Nat)
    (bankProj segProj : List (List Bool)) : Option (Fin (2 ^ tBits) × Fin (2 ^ tBits)) :=
  let rec go : List (Fin (2 ^ tBits)) → Option (Fin (2 ^ tBits) × Fin (2 ^ tBits))
    | [] => none
    | δ :: rest =>
      if allFalseList (f2ListMatApply bankProj δ.val) &&
         !allFalseList (f2ListMatApply segProj δ.val) then
        some (⟨0, Nat.pow_pos (by decide : 0 < 2)⟩, δ)
      else
        go rest
  go (finRange (2 ^ tBits))

private theorem testBitNat_zero (j : Nat) : testBitNat 0 j = false := by
  unfold testBitNat
  simp

private theorem testBitNat_of_lt_two_pow {t j : Nat} (h : t < 2 ^ j) :
    testBitNat t j = false := by
  unfold testBitNat
  rw [Nat.div_eq_of_lt h]
  rfl

theorem testBitNat_toNatBits :
    {k : Nat} → (v : Fin k → Bool) → (j : Nat) →
      testBitNat (toNatBits v) j = (if hj : j < k then v ⟨j, hj⟩ else false)
  | 0, _, j => by
    unfold toNatBits
    rw [testBitNat_zero]
    simp
  | k + 1, v, 0 => by
    unfold toNatBits testBitNat
    simp only [Nat.pow_zero, Nat.div_one, Nat.zero_lt_succ, ↓reduceDIte]
    cases hv : headFin v with
    | false =>
      have h0 : v ⟨0, Nat.zero_lt_succ k⟩ = false := hv
      rw [h0]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hMod : (2 * toNatBits (tailFin v)) % 2 = 0 := by omega
      rw [hMod]; rfl
    | true =>
      have h0 : v ⟨0, Nat.zero_lt_succ k⟩ = true := hv
      rw [h0]
      simp only [↓reduceIte]
      have hMod : (1 + 2 * toNatBits (tailFin v)) % 2 = 1 := by omega
      rw [hMod]; rfl
  | k + 1, v, j + 1 => by
    unfold toNatBits testBitNat
    have hPow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hPow, ← Nat.div_div_eq_div_mul]
    have hDiv2 : ((if headFin v then 1 else 0) + 2 * toNatBits (tailFin v)) / 2 =
        toNatBits (tailFin v) := by
      cases headFin v <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    rw [hDiv2]
    have ih := testBitNat_toNatBits (tailFin v) j
    unfold testBitNat at ih
    rw [ih]
    by_cases hj : j < k
    · have hj1 : j + 1 < k + 1 := Nat.succ_lt_succ hj
      simp only [hj, hj1, ↓reduceDIte]
      rfl
    · have hj1 : ¬ (j + 1 < k + 1) := fun h => hj (Nat.lt_of_succ_lt_succ h)
      simp only [hj, hj1, ↓reduceDIte]

private def xorFinPow2 {tBits : Nat} (t₁ t₂ : Fin (2 ^ tBits)) : Fin (2 ^ tBits) :=
  ⟨toNatBits (fun j : Fin tBits => xor (testBitNat t₁.val j.val) (testBitNat t₂.val j.val)),
   toNatBits_lt_two_pow _⟩

private theorem testBitNat_xorFinPow2 {tBits : Nat} (t₁ t₂ : Fin (2 ^ tBits)) (j : Nat) :
    testBitNat (xorFinPow2 t₁ t₂).val j = xor (testBitNat t₁.val j) (testBitNat t₂.val j) := by
  unfold xorFinPow2
  dsimp only
  rw [testBitNat_toNatBits]
  if hj : j < tBits then
    simp only [hj, ↓reduceDIte]
  else
    simp only [hj, ↓reduceDIte]
    have hLe : 2 ^ tBits ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj)
    rw [testBitNat_of_lt_two_pow (Nat.lt_of_lt_of_le t₁.isLt hLe),
        testBitNat_of_lt_two_pow (Nat.lt_of_lt_of_le t₂.isLt hLe)]
    rfl

private theorem f2RowDotNat_go_xor {tBits : Nat} (t₁ t₂ : Fin (2 ^ tBits)) :
    (j : Nat) → (row : List Bool) →
      f2RowDotNat.go (xorFinPow2 t₁ t₂).val j row =
        xor (f2RowDotNat.go t₁.val j row) (f2RowDotNat.go t₂.val j row)
  | _, [] => rfl
  | j, c :: cs => by
    unfold f2RowDotNat.go
    rw [testBitNat_xorFinPow2 t₁ t₂ j, f2RowDotNat_go_xor t₁ t₂ (j + 1) cs]
    cases c <;> cases testBitNat t₁.val j <;> cases testBitNat t₂.val j <;>
      cases f2RowDotNat.go t₁.val (j + 1) cs <;> cases f2RowDotNat.go t₂.val (j + 1) cs <;> rfl

private theorem f2RowDotNat_go_zero : (j : Nat) → (row : List Bool) → f2RowDotNat.go 0 j row = false
  | _, [] => rfl
  | j, c :: cs => by
    unfold f2RowDotNat.go
    rw [testBitNat_zero, Bool.and_false, f2RowDotNat_go_zero (j + 1) cs]
    rfl

private theorem allFalseList_f2ListMatApply_xor_iff {tBits : Nat}
    (M : List (List Bool)) (t₁ t₂ : Fin (2 ^ tBits)) :
    allFalseList (f2ListMatApply M (xorFinPow2 t₁ t₂).val) = true ↔
      f2ListMatApply M t₁.val = f2ListMatApply M t₂.val := by
  induction M with
  | nil => simp [f2ListMatApply, allFalseList]
  | cons row rest ih =>
    unfold f2ListMatApply allFalseList
    simp only [List.map, Bool.and_eq_true, List.cons.injEq]
    change ((!f2RowDotNat.go (xorFinPow2 t₁ t₂).val 0 row = true) ∧
            allFalseList (f2ListMatApply rest (xorFinPow2 t₁ t₂).val) = true) ↔
           (f2RowDotNat.go t₁.val 0 row = f2RowDotNat.go t₂.val 0 row ∧
            f2ListMatApply rest t₁.val = f2ListMatApply rest t₂.val)
    rw [f2RowDotNat_go_xor t₁ t₂ 0 row, ih]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩
    · cases a : f2RowDotNat.go t₁.val 0 row <;> cases b : f2RowDotNat.go t₂.val 0 row <;>
        simp_all
    · rw [h1]; cases f2RowDotNat.go t₂.val 0 row <;> rfl

private theorem allFalseList_f2ListMatApply_zero :
    (M : List (List Bool)) → allFalseList (f2ListMatApply M 0) = true
  | [] => rfl
  | row :: rest => by
    unfold f2ListMatApply allFalseList
    simp only [List.map, Bool.and_eq_true]
    exact ⟨by unfold f2RowDotNat; rw [f2RowDotNat_go_zero]; rfl,
           allFalseList_f2ListMatApply_zero rest⟩

private theorem allFalseList_f2ListMatApply_eq_zero_iff (M : List (List Bool)) (t : Nat) :
    allFalseList (f2ListMatApply M t) = true ↔ f2ListMatApply M t = f2ListMatApply M 0 := by
  induction M with
  | nil => simp [f2ListMatApply, allFalseList]
  | cons row rest ih =>
    unfold f2ListMatApply allFalseList
    simp only [List.map, Bool.and_eq_true, List.cons.injEq]
    change ((!f2RowDotNat.go t 0 row = true) ∧ allFalseList (f2ListMatApply rest t) = true) ↔
           (f2RowDotNat.go t 0 row = f2RowDotNat.go 0 0 row ∧
            f2ListMatApply rest t = f2ListMatApply rest 0)
    rw [f2RowDotNat_go_zero, ih]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩
    · cases h : f2RowDotNat.go t 0 row <;> simp_all
    · rw [h1]; rfl

private theorem list_all_eq_true_iff_local {α : Type} (p : α → Bool) :
    (l : List α) → (l.all p = true ↔ ∀ a ∈ l, p a = true)
  | [] => ⟨(fun _ _ h => by cases h), (fun _ => rfl)⟩
  | x :: xs => by
    simp only [List.all, Bool.and_eq_true, list_all_eq_true_iff_local p xs]
    constructor
    · rintro ⟨hx, hxs⟩ a ha
      rcases List.mem_cons.mp ha with rfl | hTl
      · exact hx
      · exact hxs a hTl
    · intro hAll
      exact ⟨hAll x (.head _), fun a ha => hAll a (.tail _ ha)⟩

/-- **Segment-Aware Bank-Conflict Soundness & Completeness (`checkSegmentFreeBankConflict_iff_no_conflict`):**
Constructively over `Fin (2 ^ tBits)`, `checkSegmentFreeBankConflict tBits bankProj segProj = true`
iff every two distinct intra-warp threads `t₁ ≠ t₂` landing in the same SRAM bank also address the
same projected segment. Broadcast safety requires these labels to identify the entire word. -/
theorem checkSegmentFreeBankConflict_iff_no_conflict (tBits : Nat)
    (bankProj segProj : List (List Bool)) :
    checkSegmentFreeBankConflict tBits bankProj segProj = true ↔
      ∀ t₁ t₂ : Fin (2 ^ tBits),
        t₁ ≠ t₂ →
        f2ListMatApply bankProj t₁.val = f2ListMatApply bankProj t₂.val →
        f2ListMatApply segProj t₁.val = f2ListMatApply segProj t₂.val := by
  unfold checkSegmentFreeBankConflict
  rw [list_all_eq_true_iff_local]
  constructor
  · intro hAll t₁ t₂ _ hSameBank
    let δ := xorFinPow2 t₁ t₂
    have hBankZero : allFalseList (f2ListMatApply bankProj δ.val) = true :=
      (allFalseList_f2ListMatApply_xor_iff bankProj t₁ t₂).mpr hSameBank
    have hStep := hAll δ (mem_finRange δ)
    simp only [hBankZero, ↓reduceIte] at hStep
    exact (allFalseList_f2ListMatApply_xor_iff segProj t₁ t₂).mp hStep
  · intro hNoConf δ _
    cases hB : allFalseList (f2ListMatApply bankProj δ.val) with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      let z : Fin (2 ^ tBits) := ⟨0, two_pow_pos tBits⟩
      if hEqZ : δ = z then
        subst hEqZ
        exact allFalseList_f2ListMatApply_zero segProj
      else
        have hSameB : f2ListMatApply bankProj δ.val = f2ListMatApply bankProj z.val :=
          (allFalseList_f2ListMatApply_eq_zero_iff bankProj δ.val).mp hB
        have hSameS := hNoConf δ z hEqZ hSameB
        exact (allFalseList_f2ListMatApply_eq_zero_iff segProj δ.val).mpr hSameS

/-- Whenever `checkSegmentFreeBankConflict` fails, `extractSegmentBankConflictPair` constructively
returns two distinct threads hitting the same bank on different SRAM segments. -/
theorem extractSegmentBankConflictPair_sound (tBits : Nat)
    (bankProj segProj : List (List Bool))
    (hFail : checkSegmentFreeBankConflict tBits bankProj segProj = false) :
    ∃ t₁ t₂ : Fin (2 ^ tBits),
      extractSegmentBankConflictPair tBits bankProj segProj = some (t₁, t₂) ∧
      t₁ ≠ t₂ ∧
      f2ListMatApply bankProj t₁.val = f2ListMatApply bankProj t₂.val ∧
      f2ListMatApply segProj t₁.val ≠ f2ListMatApply segProj t₂.val := by
  have hGo : ∀ (l : List (Fin (2 ^ tBits))),
      (∃ δ ∈ l, allFalseList (f2ListMatApply bankProj δ.val) = true ∧
                allFalseList (f2ListMatApply segProj δ.val) = false) →
      ∃ t₁ t₂ : Fin (2 ^ tBits),
        extractSegmentBankConflictPair.go tBits bankProj segProj l = some (t₁, t₂) ∧
        t₁ ≠ t₂ ∧
        f2ListMatApply bankProj t₁.val = f2ListMatApply bankProj t₂.val ∧
        f2ListMatApply segProj t₁.val ≠ f2ListMatApply segProj t₂.val := by
    intro l
    induction l with
    | nil => rintro ⟨_, h, _⟩; cases h
    | cons d ds ih =>
      intro hEx
      unfold extractSegmentBankConflictPair.go
      cases hB : allFalseList (f2ListMatApply bankProj d.val) with
      | true =>
        cases hS : allFalseList (f2ListMatApply segProj d.val) with
        | false =>
          simp only [Bool.not_false, Bool.and_true, ↓reduceIte]
          let z : Fin (2 ^ tBits) := ⟨0, two_pow_pos tBits⟩
          refine ⟨z, d, rfl, ?_, ?_, ?_⟩
          · intro hEq
            have hZeroS := allFalseList_f2ListMatApply_zero segProj
            have hVal : d.val = 0 := congrArg Fin.val hEq.symm
            rw [hVal, hZeroS] at hS
            cases hS
          · exact ((allFalseList_f2ListMatApply_eq_zero_iff bankProj d.val).mp hB).symm
          · intro hSameS
            have hT := (allFalseList_f2ListMatApply_eq_zero_iff segProj d.val).mpr hSameS.symm
            rw [hS] at hT
            cases hT
        | true =>
          simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          apply ih
          obtain ⟨δ, hMem, hδB, hδS⟩ := hEx
          rcases List.mem_cons.mp hMem with rfl | hTl
          · rw [hS] at hδS; cases hδS
          · exact ⟨δ, hTl, hδB, hδS⟩
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        apply ih
        obtain ⟨δ, hMem, hδB, hδS⟩ := hEx
        rcases List.mem_cons.mp hMem with rfl | hTl
        · rw [hB] at hδB; cases hδB
        · exact ⟨δ, hTl, hδB, hδS⟩
  have hEx : ∃ δ ∈ finRange (2 ^ tBits),
      allFalseList (f2ListMatApply bankProj δ.val) = true ∧
      allFalseList (f2ListMatApply segProj δ.val) = false := by
    have hAux : ∀ (l : List (Fin (2 ^ tBits))),
        l.all (fun δ =>
          if allFalseList (f2ListMatApply bankProj δ.val) then
            allFalseList (f2ListMatApply segProj δ.val)
          else true) = false →
        ∃ δ ∈ l, allFalseList (f2ListMatApply bankProj δ.val) = true ∧
                 allFalseList (f2ListMatApply segProj δ.val) = false := by
      intro l
      induction l with
      | nil => intro h; cases h
      | cons d ds ih =>
        intro h
        simp only [List.all, Bool.and_eq_false_iff] at h
        cases h with
        | inl hd =>
          cases hB : allFalseList (f2ListMatApply bankProj d.val) with
          | false => simp [hB] at hd
          | true =>
            simp only [hB, ↓reduceIte] at hd
            exact ⟨d, .head _, hB, hd⟩
        | inr hds =>
          obtain ⟨δ, hMem, h1, h2⟩ := ih hds
          exact ⟨δ, .tail _ hMem, h1, h2⟩
    exact hAux (finRange (2 ^ tBits)) hFail
  exact hGo (finRange (2 ^ tBits)) hEx

/-! ### 4.1c Exact Phase-Vectorized $\mathbb{F}_2$ Rank-Equality Bank-Conflict Gate (`O((b+s)·m²)`) -/

/-- Rectangular matrix over $\mathbb{F}_2$ (`r` rows by `c` columns). -/
abbrev F2Rect (r c : Nat) : Type := F2Mat r c

/-- Vertical concatenation $\begin{bmatrix} U \\ V \end{bmatrix} \in \mathbb{F}_2^{(b+s)\times m}$. -/
@[expose] def f2RectVStack {b s m : Nat} (U : F2Rect b m) (V : F2Rect s m) : F2Rect (b + s) m :=
  fun i j =>
    if h : i.val < b then
      U ⟨i.val, h⟩ j
    else
      V ⟨i.val - b, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.isLt⟩ j

/-- Materialize an `F2Rect r c` into a row-major `List (List Bool)`. -/
@[expose] def f2RectToList {r c : Nat} (M : F2Rect r c) : List (List Bool) :=
  (finRange r).map fun i => (finRange c).map fun j => M i j

/-- Total `0 Classical.choice` Boolean indexing into a row (`false` out of bounds). -/
@[expose] def listGetBool : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, j + 1 => listGetBool bs j

/-- Normalize a row to exact length `cols` (truncating or zero-padding with `false`). -/
@[expose] def normBoolRow : Nat → List Bool → List Bool
  | 0, _ => []
  | c + 1, [] => false :: normBoolRow c []
  | c + 1, b :: bs => b :: normBoolRow c bs

/-- Bitwise XOR of two Boolean rows (zero-extended if lengths differ). -/
@[expose] def xorBoolList : List Bool → List Bool → List Bool
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => xor x y :: xorBoolList xs ys

/-- Index of the leftmost `true` bit in a Boolean row starting from offset `idx`. -/
@[expose] def firstTrueIdxAux (idx : Nat) : List Bool → Option Nat
  | [] => none
  | true :: _ => some idx
  | false :: rest => firstTrueIdxAux (idx + 1) rest

/-- Index of the leftmost `true` bit in a Boolean row (`none` iff identically zero). -/
@[expose] def firstTrueIdx (r : List Bool) : Option Nat :=
  firstTrueIdxAux 0 r

/-- Reduce a row against a sorted row-echelon basis `(pivotCol, pivotRow)`. -/
@[expose] def f2ReduceRow (basis : List (Nat × List Bool)) (row : List Bool) : List Bool :=
  basis.foldl (fun cur pr => if listGetBool cur pr.1 then xorBoolList cur pr.2 else cur) row

/-- Insert `(q, row)` into a pivot-sorted row-echelon basis while preserving ascending pivot order. -/
@[expose] def f2InsertPivotSorted (q : Nat) (row : List Bool) :
    List (Nat × List Bool) → List (Nat × List Bool)
  | [] => [(q, row)]
  | (p, r) :: rest =>
    if q < p then (q, row) :: (p, r) :: rest
    else (p, r) :: f2InsertPivotSorted q row rest

/-- Insert one row (normalized to `cols` bits) into a sorted $\mathbb{F}_2$ row-echelon basis. -/
@[expose] def f2InsertRow (cols : Nat) (basis : List (Nat × List Bool))
    (row : List Bool) : List (Nat × List Bool) :=
  let reduced := f2ReduceRow basis (normBoolRow cols row)
  match firstTrueIdx reduced with
  | none => basis
  | some q => f2InsertPivotSorted q reduced basis

/-- Build a sorted $\mathbb{F}_2$ row-echelon basis incrementally over a list of rows. -/
@[expose] def f2InsertRows (cols : Nat) (basis : List (Nat × List Bool))
    (rows : List (List Bool)) : List (Nat × List Bool) :=
  rows.foldl (f2InsertRow cols) basis

/-- **Computable Rectangular $\mathbb{F}_2$ Gaussian-Elimination Rank (`f2MatRank`):**
Runs structural $O(\text{rows} \cdot \text{cols}^2)$ incremental row-echelon elimination over
`M.take rows` (`0 Classical.choice`, `0 WellFounded.fix`, `0` exponential enumeration!). -/
@[expose] def f2MatRank (rows cols : Nat) (M : List (List Bool)) : Nat :=
  (f2InsertRows cols [] (M.take rows)).length

/-- Dot product over $\mathbb{F}_2$ of a `List Bool` row against `x : Fin m → Bool`. -/
@[expose] def f2RowDotFin {m : Nat} (row : List Bool) (x : Fin m → Bool) : Bool :=
  finSum gf2RingModel (fun j : Fin m => listGetBool row j.val && x j)

/-- Constructive back-substitution solving `B · x = 0` from initial non-pivot assignment `x0`. -/
@[expose] def f2BackSubst {m : Nat} (B : List (Nat × List Bool))
    (x0 : Fin m → Bool) : Fin m → Bool :=
  B.reverse.foldl (fun x pr =>
    if hp : pr.1 < m then
      if f2RowDotFin pr.2 x then setFin x ⟨pr.1, hp⟩ (!(x ⟨pr.1, hp⟩)) else x
    else x) x0

/-- **Exact Phase-Vectorized $\mathbb{F}_2$ Rank-Equality Bank-Conflict Gate
(`checkPhaseVectorizedBankConflict`):**
Given bank projection `bankProj : F2Rect b k`, SRAM segment/word projection `segProj : F2Rect s k`,
inverse swizzle `swizInv : F2Rect k k`, and intra-phase `(thread, vecLane)` map
`vecPhase : F2Rect k m`, checks in $O((b + s) \cdot m^2)$ time whether
$\mathrm{rank}_{\mathbb{F}_2}(U) = \mathrm{rank}_{\mathbb{F}_2}(W)$ where
$U = P_{\text{bank}} M_{\text{swiz}}^{-1} A_{\text{vec\_phase}}$ and
$W = \begin{bmatrix} P_{\text{bank}} \\ P_{\text{seg}} \end{bmatrix} M_{\text{swiz}}^{-1} A_{\text{vec\_phase}}$. -/
@[expose] def checkPhaseVectorizedBankConflict {b s k m : Nat}
    (bankProj : F2Rect b k) (segProj : F2Rect s k)
    (swizInv : F2Rect k k) (vecPhase : F2Rect k m) : Bool :=
  let phys := f2MatMul swizInv vecPhase
  let U := f2MatMul bankProj phys
  let W := f2MatMul (f2RectVStack bankProj segProj) phys
  f2MatRank b m (f2RectToList U) == f2MatRank (b + s) m (f2RectToList W)

/-- Constructive $O((b + s) \cdot m^2)$ intra-phase colliding `(thread, vecLane)` pair extractor:
whenever `checkPhaseVectorizedBankConflict = false`, back-substitutes on the bank echelon basis
to return two distinct intra-phase bitvectors `(0, x)` hitting the same bank on different words. -/
@[expose] def extractPhaseConflictPair {b s k m : Nat}
    (bankProj : F2Rect b k) (segProj : F2Rect s k)
    (swizInv : F2Rect k k) (vecPhase : F2Rect k m) :
    Option ((Fin m → Bool) × (Fin m → Bool)) :=
  let phys := f2MatMul swizInv vecPhase
  let U := f2MatMul bankProj phys
  let V := f2MatMul segProj phys
  let basisU := f2InsertRows m [] (f2RectToList U)
  let rec findBad : List (List Bool) → Option ((Fin m → Bool) × (Fin m → Bool))
    | [] => none
    | row :: rest =>
      let reduced := f2ReduceRow basisU (normBoolRow m row)
      match firstTrueIdx reduced with
      | none => findBad rest
      | some q =>
        let x0 : Fin m → Bool := fun j => decide (j.val = q)
        some (fun _ => false, f2BackSubst basisU x0)
  findBad (f2RectToList V)

private theorem length_normBoolRow : (cols : Nat) → (r : List Bool) →
    (normBoolRow cols r).length = cols
  | 0, _ => rfl
  | c + 1, [] => congrArg Nat.succ (length_normBoolRow c [])
  | c + 1, _ :: bs => congrArg Nat.succ (length_normBoolRow c bs)

private theorem listGetBool_normBoolRow : (cols : Nat) → (r : List Bool) → (j : Nat) →
    listGetBool (normBoolRow cols r) j = if j < cols then listGetBool r j else false
  | 0, _, j => by
    simp only [normBoolRow, listGetBool, Nat.not_lt_zero, ↓reduceIte]
  | c + 1, [], 0 => by
    simp only [normBoolRow, listGetBool, Nat.zero_lt_succ, ↓reduceIte]
  | c + 1, [], j + 1 => by
    dsimp only [normBoolRow, listGetBool]
    rw [listGetBool_normBoolRow c [] j]
    by_cases hj : j < c
    · have hj1 : j + 1 < c + 1 := Nat.succ_lt_succ hj
      simp only [hj, hj1, ↓reduceIte, listGetBool]
    · have hj1 : ¬ (j + 1 < c + 1) := fun h => hj (Nat.lt_of_succ_lt_succ h)
      simp only [hj, hj1, ↓reduceIte]
  | c + 1, _ :: _, 0 => by
    simp only [normBoolRow, listGetBool, Nat.zero_lt_succ, ↓reduceIte]
  | c + 1, _ :: bs, j + 1 => by
    dsimp only [normBoolRow, listGetBool]
    rw [listGetBool_normBoolRow c bs j]
    by_cases hj : j < c
    · have hj1 : j + 1 < c + 1 := Nat.succ_lt_succ hj
      simp only [hj, hj1, ↓reduceIte]
    · have hj1 : ¬ (j + 1 < c + 1) := fun h => hj (Nat.lt_of_succ_lt_succ h)
      simp only [hj, hj1, ↓reduceIte]

private theorem length_xorBoolList : (a b : List Bool) → a.length = b.length →
    (xorBoolList a b).length = a.length
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: xs, _ :: ys, h => congrArg Nat.succ (length_xorBoolList xs ys (Nat.succ.inj h))

private theorem listGetBool_xorBoolList : (a b : List Bool) → (j : Nat) →
    listGetBool (xorBoolList a b) j = xor (listGetBool a j) (listGetBool b j)
  | [], ys, j => by simp only [xorBoolList, listGetBool, Bool.false_xor]
  | x :: xs, [], j => by simp only [xorBoolList, listGetBool, Bool.xor_false]
  | x :: xs, y :: ys, 0 => rfl
  | _ :: xs, _ :: ys, j + 1 => listGetBool_xorBoolList xs ys j

private theorem firstTrueIdxAux_none : (idx : Nat) → (r : List Bool) →
    firstTrueIdxAux idx r = none → ∀ j : Nat, listGetBool r j = false
  | _, [], _, _ => rfl
  | idx, true :: _, h, _ => by cases h
  | idx, false :: rest, h, 0 => rfl
  | idx, false :: rest, h, j + 1 => firstTrueIdxAux_none (idx + 1) rest h j

private theorem firstTrueIdxAux_some : (idx : Nat) → (r : List Bool) → (q : Nat) →
    firstTrueIdxAux idx r = some q →
      idx ≤ q ∧ q < idx + r.length ∧
      listGetBool r (q - idx) = true ∧
      ∀ j < q - idx, listGetBool r j = false
  | _, [], _, h => by cases h
  | idx, true :: rest, q, h => by
    simp only [firstTrueIdxAux, Option.some.injEq] at h
    subst h
    refine ⟨Nat.le_refl idx, by simp only [List.length_cons]; omega, ?_, ?_⟩
    · rw [Nat.sub_self]; rfl
    · intro j hj; rw [Nat.sub_self] at hj; cases hj
  | idx, false :: rest, q, h => by
    obtain ⟨hGe, hLt, hAt, hBefore⟩ := firstTrueIdxAux_some (idx + 1) rest q h
    have hPos : 0 < q - idx := by omega
    have hSub : q - idx = (q - (idx + 1)) + 1 := by omega
    refine ⟨by omega, by simp only [List.length_cons]; omega, ?_, ?_⟩
    · rw [hSub]; exact hAt
    · intro j hj
      cases j with
      | zero => rfl
      | succ j' => exact hBefore j' (by omega)

private theorem firstTrueIdx_none (r : List Bool) (h : firstTrueIdx r = none) (j : Nat) :
    listGetBool r j = false :=
  firstTrueIdxAux_none 0 r h j

private theorem firstTrueIdx_some (r : List Bool) (q : Nat) (h : firstTrueIdx r = some q) :
    q < r.length ∧ listGetBool r q = true ∧ ∀ j < q, listGetBool r j = false := by
  obtain ⟨_, hLt, hAt, hBefore⟩ := firstTrueIdxAux_some 0 r q h
  simp only [Nat.zero_add, Nat.sub_zero] at hLt hAt hBefore
  exact ⟨hLt, hAt, hBefore⟩

private inductive PivotsSortedAbove : Nat → List (Nat × List Bool) → Prop where
  | nil (lb : Nat) : PivotsSortedAbove lb []
  | cons {lb p : Nat} {r : List Bool} {rest : List (Nat × List Bool)}
      (hLe : lb ≤ p) (hRest : PivotsSortedAbove (p + 1) rest) :
      PivotsSortedAbove lb ((p, r) :: rest)

private def IsEchelonRow (cols p : Nat) (r : List Bool) : Prop :=
  p < cols ∧ r.length = cols ∧ listGetBool r p = true ∧ ∀ j < p, listGetBool r j = false

private def IsEchelonBasis (cols : Nat) (B : List (Nat × List Bool)) : Prop :=
  PivotsSortedAbove 0 B ∧ ∀ pr ∈ B, IsEchelonRow cols pr.1 pr.2

private theorem pivotsSortedAbove_witness : PivotsSortedAbove 0 [] := .nil 0

private theorem isEchelonRow_witness : IsEchelonRow 1 0 [true] :=
  ⟨by decide, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

private theorem isEchelonBasis_witness : IsEchelonBasis 1 [] :=
  ⟨.nil 0, fun _ h => by cases h⟩

private theorem pivotsSortedAbove_all_ge : {lb : Nat} → {B : List (Nat × List Bool)} →
    PivotsSortedAbove lb B → ∀ pr ∈ B, lb ≤ pr.1
  | _, _, .nil _, _, h => by cases h
  | _, _, .cons hLe hRest, pr, hMem => by
    rcases List.mem_cons.mp hMem with rfl | hTl
    · exact hLe
    · exact Nat.le_trans hLe (Nat.le_trans (Nat.le_succ _) (pivotsSortedAbove_all_ge hRest pr hTl))

private theorem f2ReduceRow_length (cols : Nat) :
    (B : List (Nat × List Bool)) → (∀ pr ∈ B, pr.2.length = cols) →
    (row : List Bool) → row.length = cols →
      (f2ReduceRow B row).length = cols
  | [], _, _, hLen => hLen
  | pr :: rest, hB, row, hLen => by
    unfold f2ReduceRow
    dsimp only [List.foldl]
    apply f2ReduceRow_length cols rest (fun q hq => hB q (.tail _ hq))
    cases hBit : listGetBool row pr.1 with
    | false => exact hLen
    | true =>
      simp only [↓reduceIte]
      rw [length_xorBoolList row pr.2 (hLen.trans (hB pr (.head _)).symm), hLen]

private theorem f2ReduceRow_preserves_bit (j : Nat) :
    (B : List (Nat × List Bool)) → (∀ pr ∈ B, listGetBool pr.2 j = false) →
    (row : List Bool) →
      listGetBool (f2ReduceRow B row) j = listGetBool row j
  | [], _, _ => rfl
  | pr :: rest, hZero, row => by
    unfold f2ReduceRow
    dsimp only [List.foldl]
    change listGetBool (f2ReduceRow rest (if listGetBool row pr.1 then xorBoolList row pr.2 else row)) j =
      listGetBool row j
    rw [f2ReduceRow_preserves_bit j rest (fun q hq => hZero q (.tail _ hq))]
    cases listGetBool row pr.1 with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [listGetBool_xorBoolList, hZero pr (.head _), Bool.xor_false]

private theorem f2ReduceRow_zero_at_pivots (cols : Nat) :
    {lb : Nat} → (B : List (Nat × List Bool)) →
    PivotsSortedAbove lb B → (∀ pr ∈ B, IsEchelonRow cols pr.1 pr.2) →
    (row : List Bool) →
      ∀ pr ∈ B, listGetBool (f2ReduceRow B row) pr.1 = false
  | _, [], _, _, _, _, h => by cases h
  | _, (p, brow) :: rest, .cons _ hRestSorted, hEch, row, pr, hMem => by
    have hHeadEch : IsEchelonRow cols p brow := hEch (p, brow) (.head _)
    have hRestEch : ∀ q ∈ rest, IsEchelonRow cols q.1 q.2 := fun q hq => hEch q (.tail _ hq)
    let row1 := if listGetBool row p then xorBoolList row brow else row
    change listGetBool (f2ReduceRow rest row1) pr.1 = false
    rcases List.mem_cons.mp hMem with rfl | hTl
    · have hRow1P : listGetBool row1 p = false := by
        dsimp only [row1]
        cases hrp : listGetBool row p with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hrp
        | true =>
          simp only [↓reduceIte]
          rw [listGetBool_xorBoolList, hrp, hHeadEch.2.2.1]; rfl
      have hRestZeroP : ∀ q ∈ rest, listGetBool q.2 p = false := fun q hq =>
        (hRestEch q hq).2.2.2 p (pivotsSortedAbove_all_ge hRestSorted q hq)
      rw [f2ReduceRow_preserves_bit p rest hRestZeroP row1, hRow1P]
    · exact f2ReduceRow_zero_at_pivots cols rest hRestSorted hRestEch row1 pr hTl

private theorem f2InsertPivotSorted_mem (q : Nat) (row : List Bool) :
    (B : List (Nat × List Bool)) → (pr : Nat × List Bool) →
      (pr ∈ f2InsertPivotSorted q row B ↔ pr = (q, row) ∨ pr ∈ B)
  | [], pr => by simp [f2InsertPivotSorted]
  | (p, r) :: rest, pr => by
    unfold f2InsertPivotSorted
    by_cases hqp : q < p
    · simp only [hqp, ↓reduceIte, List.mem_cons]
    · simp only [hqp, ↓reduceIte, List.mem_cons, f2InsertPivotSorted_mem q row rest pr]
      constructor
      · rintro (rfl | rfl | hIn)
        · exact .inr (.inl rfl)
        · exact .inl rfl
        · exact .inr (.inr hIn)
      · rintro (rfl | rfl | hIn)
        · exact .inr (.inl rfl)
        · exact .inl rfl
        · exact .inr (.inr hIn)

theorem f2InsertPivotSorted_length (q : Nat) (row : List Bool) :
    (B : List (Nat × List Bool)) → (f2InsertPivotSorted q row B).length = B.length + 1
  | [] => rfl
  | (p, r) :: rest => by
    unfold f2InsertPivotSorted
    by_cases hqp : q < p
    · simp [hqp]
    · simp [hqp, f2InsertPivotSorted_length q row rest]

private theorem f2InsertPivotSorted_sorted (q : Nat) (row : List Bool) :
    {lb : Nat} → (B : List (Nat × List Bool)) →
    PivotsSortedAbove lb B → lb ≤ q → (∀ pr ∈ B, pr.1 ≠ q) →
      PivotsSortedAbove lb (f2InsertPivotSorted q row B)
  | lb, [], .nil _, hLe, _ => .cons hLe (.nil _)
  | lb, (p, r) :: rest, .cons hLbP hRest, hLe, hNe => by
    unfold f2InsertPivotSorted
    by_cases hqp : q < p
    · simp only [hqp, ↓reduceIte]
      exact .cons hLe (.cons (Nat.succ_le_of_lt hqp) hRest)
    · simp only [hqp, ↓reduceIte]
      have hpNeq : p ≠ q := hNe (p, r) (.head _)
      have hpLtQ : p + 1 ≤ q := by omega
      exact .cons hLbP (f2InsertPivotSorted_sorted q row rest hRest hpLtQ
        (fun pr hpr => hNe pr (.tail _ hpr)))

private theorem f2InsertRow_echelon (cols : Nat) (B : List (Nat × List Bool))
    (hB : IsEchelonBasis cols B) (row : List Bool) :
    IsEchelonBasis cols (f2InsertRow cols B row) := by
  unfold f2InsertRow
  dsimp only
  let reduced := f2ReduceRow B (normBoolRow cols row)
  have hRedLen : reduced.length = cols :=
    f2ReduceRow_length cols B (fun pr hpr => (hB.2 pr hpr).2.1)
      (normBoolRow cols row) (length_normBoolRow cols row)
  cases hIdx : firstTrueIdx reduced with
  | none => exact hB
  | some q =>
    obtain ⟨hqLt, hqTrue, hqBefore⟩ := firstTrueIdx_some reduced q hIdx
    rw [hRedLen] at hqLt
    have hNe : ∀ pr ∈ B, pr.1 ≠ q := by
      intro pr hpr hEq
      have hZero := f2ReduceRow_zero_at_pivots cols B hB.1 hB.2 (normBoolRow cols row) pr hpr
      change listGetBool reduced pr.1 = false at hZero
      rw [hEq, hqTrue] at hZero
      cases hZero
    refine ⟨f2InsertPivotSorted_sorted q reduced B hB.1 (Nat.zero_le q) hNe, ?_⟩
    intro pr hMem
    rcases (f2InsertPivotSorted_mem q reduced B pr).mp hMem with rfl | hInB
    · exact ⟨hqLt, hRedLen, hqTrue, hqBefore⟩
    · exact hB.2 pr hInB

private theorem f2InsertRows_echelon (cols : Nat) :
    (rows : List (List Bool)) → (B : List (Nat × List Bool)) →
    IsEchelonBasis cols B → IsEchelonBasis cols (f2InsertRows cols B rows)
  | [], _, hB => hB
  | r :: rs, B, hB => f2InsertRows_echelon cols rs (f2InsertRow cols B r) (f2InsertRow_echelon cols B hB r)

private theorem f2RowDotFin_xor {m : Nat} (a b : List Bool) (x : Fin m → Bool) :
    f2RowDotFin (xorBoolList a b) x = xor (f2RowDotFin a x) (f2RowDotFin b x) := by
  unfold f2RowDotFin
  have hFn : (fun j : Fin m => listGetBool (xorBoolList a b) j.val && x j) =
      (fun j : Fin m => gf2RingModel.add (listGetBool a j.val && x j) (listGetBool b j.val && x j)) := by
    funext j
    rw [listGetBool_xorBoolList]
    exact gf2RingModel.right_distrib (listGetBool a j.val) (listGetBool b j.val) (x j)
  rw [hFn]
  exact finSum_add gf2RingModel _ _

private theorem f2RowDotFin_norm {m : Nat} (row : List Bool) (x : Fin m → Bool) :
    f2RowDotFin (normBoolRow m row) x = f2RowDotFin row x := by
  unfold f2RowDotFin
  refine congrArg (finSum gf2RingModel) ?_
  funext j
  rw [listGetBool_normBoolRow m row j.val]
  simp only [j.isLt, ↓reduceIte]

private theorem f2RowDotFin_all_false {m : Nat} (row : List Bool)
    (hZero : ∀ j : Nat, listGetBool row j = false) (x : Fin m → Bool) :
    f2RowDotFin row x = false := by
  unfold f2RowDotFin
  have hFn : (fun j : Fin m => listGetBool row j.val && x j) = fun _ => false := by
    funext j; rw [hZero j.val, Bool.false_and]
  rw [hFn]
  exact finSum_gf2_zero

private theorem f2ReduceRow_dot_eq {m : Nat} (x : Fin m → Bool) :
    (B : List (Nat × List Bool)) → (∀ pr ∈ B, f2RowDotFin pr.2 x = false) →
    (row : List Bool) → f2RowDotFin (f2ReduceRow B row) x = f2RowDotFin row x
  | [], _, _ => rfl
  | pr :: rest, hB, row => by
    unfold f2ReduceRow
    dsimp only [List.foldl]
    change f2RowDotFin (f2ReduceRow rest (if listGetBool row pr.1 then xorBoolList row pr.2 else row)) x =
      f2RowDotFin row x
    rw [f2ReduceRow_dot_eq x rest (fun q hq => hB q (.tail _ hq))]
    cases listGetBool row pr.1 with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [f2RowDotFin_xor, hB pr (.head _), Bool.xor_false]

private theorem f2InsertRow_ker_iff {m : Nat} (B : List (Nat × List Bool))
    (row : List Bool) (x : Fin m → Bool) :
    (∀ pr ∈ f2InsertRow m B row, f2RowDotFin pr.2 x = false) ↔
      (f2RowDotFin row x = false ∧ ∀ pr ∈ B, f2RowDotFin pr.2 x = false) := by
  unfold f2InsertRow
  dsimp only
  let reduced := f2ReduceRow B (normBoolRow m row)
  cases hIdx : firstTrueIdx reduced with
  | none =>
    constructor
    · intro hB
      refine ⟨?_, hB⟩
      have hRed0 : f2RowDotFin reduced x = false :=
        f2RowDotFin_all_false reduced (firstTrueIdx_none reduced hIdx) x
      rw [← f2RowDotFin_norm row x, ← f2ReduceRow_dot_eq x B hB (normBoolRow m row)]
      exact hRed0
    · exact fun h => h.2
  | some q =>
    constructor
    · intro hIns
      have hB : ∀ pr ∈ B, f2RowDotFin pr.2 x = false := fun pr hpr =>
        hIns pr ((f2InsertPivotSorted_mem q reduced B pr).mpr (.inr hpr))
      have hRed0 : f2RowDotFin reduced x = false :=
        hIns (q, reduced) ((f2InsertPivotSorted_mem q reduced B (q, reduced)).mpr (.inl rfl))
      rw [← f2RowDotFin_norm row x, ← f2ReduceRow_dot_eq x B hB (normBoolRow m row)]
      exact ⟨hRed0, hB⟩
    · rintro ⟨hRow0, hB⟩ pr hMem
      rcases (f2InsertPivotSorted_mem q reduced B pr).mp hMem with rfl | hInB
      · rw [f2ReduceRow_dot_eq x B hB (normBoolRow m row), f2RowDotFin_norm row x]
        exact hRow0
      · exact hB pr hInB

private theorem f2InsertRows_ker_iff {m : Nat} :
    (rows : List (List Bool)) → (B : List (Nat × List Bool)) → (x : Fin m → Bool) →
      ((∀ pr ∈ f2InsertRows m B rows, f2RowDotFin pr.2 x = false) ↔
       ((∀ r ∈ rows, f2RowDotFin r x = false) ∧ ∀ pr ∈ B, f2RowDotFin pr.2 x = false))
  | [], B, x => by
    unfold f2InsertRows
    simp only [List.foldl, List.not_mem_nil, false_implies, implies_true, true_and]
  | r :: rs, B, x => by
    unfold f2InsertRows
    dsimp only [List.foldl]
    change (∀ pr ∈ f2InsertRows m (f2InsertRow m B r) rs, f2RowDotFin pr.2 x = false) ↔ _
    rw [f2InsertRows_ker_iff rs (f2InsertRow m B r) x, f2InsertRow_ker_iff B r x]
    constructor
    · rintro ⟨hRs, hR, hB⟩
      refine ⟨fun w hw => ?_, hB⟩
      rcases List.mem_cons.mp hw with rfl | hTl
      · exact hR
      · exact hRs w hTl
    · rintro ⟨hAll, hB⟩
      exact ⟨fun w hw => hAll w (.tail _ hw), hAll r (.head _), hB⟩

private theorem f2InsertRow_length_ge (cols : Nat) (B : List (Nat × List Bool)) (row : List Bool) :
    B.length ≤ (f2InsertRow cols B row).length := by
  unfold f2InsertRow
  dsimp only
  cases firstTrueIdx (f2ReduceRow B (normBoolRow cols row)) with
  | none => exact Nat.le_refl B.length
  | some q =>
    rw [f2InsertPivotSorted_length]
    exact Nat.le_succ B.length

private theorem f2InsertRows_length_ge (cols : Nat) :
    (rows : List (List Bool)) → (B : List (Nat × List Bool)) →
      B.length ≤ (f2InsertRows cols B rows).length
  | [], B => Nat.le_refl B.length
  | r :: rs, B =>
    Nat.le_trans (f2InsertRow_length_ge cols B r)
      (f2InsertRows_length_ge cols rs (f2InsertRow cols B r))

private theorem f2InsertRows_length_eq_iff (cols : Nat) :
    (rows : List (List Bool)) → (B : List (Nat × List Bool)) →
      ((f2InsertRows cols B rows).length = B.length ↔
        ∀ r ∈ rows, firstTrueIdx (f2ReduceRow B (normBoolRow cols r)) = none)
  | [], B => by
    unfold f2InsertRows
    simp only [List.foldl, List.not_mem_nil, false_implies, implies_true]
  | r :: rs, B => by
    unfold f2InsertRows
    dsimp only [List.foldl]
    change (f2InsertRows cols (f2InsertRow cols B r) rs).length = B.length ↔ _
    cases hIdx : firstTrueIdx (f2ReduceRow B (normBoolRow cols r)) with
    | none =>
      have hSame : f2InsertRow cols B r = B := by
        unfold f2InsertRow; dsimp only; rw [hIdx]
      rw [hSame, f2InsertRows_length_eq_iff cols rs B]
      constructor
      · intro hRs w hw
        rcases List.mem_cons.mp hw with rfl | hTl
        · exact hIdx
        · exact hRs w hTl
      · intro hAll w hw
        exact hAll w (.tail _ hw)
    | some q =>
      have hInc : (f2InsertRow cols B r).length = B.length + 1 := by
        unfold f2InsertRow; dsimp only; rw [hIdx]
        exact f2InsertPivotSorted_length q _ B
      have hGe : B.length + 1 ≤ (f2InsertRows cols (f2InsertRow cols B r) rs).length :=
        hInc ▸ f2InsertRows_length_ge cols rs (f2InsertRow cols B r)
      constructor
      · intro hEq; omega
      · intro hAll
        have hNone := hAll r (.head _)
        rw [hIdx] at hNone
        cases hNone

private theorem f2RowDotFin_flip {m : Nat} (row : List Bool) (x : Fin m → Bool) (p : Fin m) :
    f2RowDotFin row (setFin x p (!x p)) = xor (f2RowDotFin row x) (listGetBool row p.val) := by
  unfold f2RowDotFin
  have hDiff :
      (fun j : Fin m => listGetBool row j.val && setFin x p (!x p) j) =
      (fun j : Fin m =>
        gf2RingModel.add (listGetBool row j.val && x j)
                         (if j = p then listGetBool row j.val else gf2RingModel.zero)) := by
    funext j
    if hjp : j = p then
      subst hjp
      simp only [setFin_self, ↓reduceIte, gf2RingModel]
      cases listGetBool row j.val <;> cases x j <;> rfl
    else
      simp only [setFin_ne x (!x p) hjp, hjp, ↓reduceIte, gf2RingModel, Bool.xor_false]
  rw [hDiff, finSum_add gf2RingModel, finSum_single_hit gf2RingModel p]
  rfl

private theorem f2RowDotFin_unitVec {m : Nat} (row : List Bool) (q : Nat) (hq : q < m) :
    f2RowDotFin row (fun j : Fin m => decide (j.val = q)) = listGetBool row q := by
  unfold f2RowDotFin
  let qFin : Fin m := ⟨q, hq⟩
  have hFn : (fun j : Fin m => listGetBool row j.val && decide (j.val = q)) =
      (fun j : Fin m => if j = qFin then listGetBool row j.val else gf2RingModel.zero) := by
    funext j
    if hjq : j = qFin then
      subst hjq; simp [qFin]
    else
      have hNeVal : j.val ≠ q := fun hv => hjq (Fin.ext hv)
      simp [hjq, hNeVal, gf2RingModel]
  rw [hFn]
  exact finSum_single_hit gf2RingModel qFin (fun j => listGetBool row j.val)

private theorem f2BackSubstStep_preserves_zero {m : Nat} (r : List Bool) :
    (L : List (Nat × List Bool)) → (∀ pr ∈ L, listGetBool r pr.1 = false) →
    (x : Fin m → Bool) →
      f2RowDotFin r (L.foldl (fun cur pr =>
        if hp : pr.1 < m then
          if f2RowDotFin pr.2 cur then setFin cur ⟨pr.1, hp⟩ (!(cur ⟨pr.1, hp⟩)) else cur
        else cur) x) = f2RowDotFin r x
  | [], _, _ => rfl
  | pr :: rest, hZero, x => by
    dsimp only [List.foldl]
    rw [f2BackSubstStep_preserves_zero r rest (fun q hq => hZero q (.tail _ hq))]
    by_cases hp : pr.1 < m
    · simp only [hp, ↓reduceDIte]
      cases f2RowDotFin pr.2 x with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        rw [f2RowDotFin_flip r x ⟨pr.1, hp⟩, hZero pr (.head _), Bool.xor_false]
    · simp only [hp, ↓reduceDIte]

private theorem f2BackSubst_zeros_basis {m : Nat} :
    {lb : Nat} → (B : List (Nat × List Bool)) →
    PivotsSortedAbove lb B → (∀ pr ∈ B, IsEchelonRow m pr.1 pr.2) →
    (x0 : Fin m → Bool) →
      ∀ pr ∈ B, f2RowDotFin pr.2 (f2BackSubst B x0) = false
  | _, [], _, _, _, _, h => by cases h
  | _, (p, brow) :: rest, .cons _ hRestSorted, hEch, x0, pr, hMem => by
    have hHeadEch : IsEchelonRow m p brow := hEch (p, brow) (.head _)
    have hRestEch : ∀ q ∈ rest, IsEchelonRow m q.1 q.2 := fun q hq => hEch q (.tail _ hq)
    unfold f2BackSubst
    rw [List.reverse_cons, List.foldl_append]
    dsimp only [List.foldl]
    let x1 := f2BackSubst rest x0
    change f2RowDotFin pr.2
      (if hp : p < m then
         if f2RowDotFin brow x1 then setFin x1 ⟨p, hp⟩ (!(x1 ⟨p, hp⟩)) else x1
       else x1) = false
    have hpLt : p < m := hHeadEch.1
    simp only [hpLt, ↓reduceDIte]
    rcases List.mem_cons.mp hMem with rfl | hTl
    · cases hd : f2RowDotFin brow x1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hd
      | true =>
        simp only [↓reduceIte]
        rw [f2RowDotFin_flip brow x1 ⟨p, hpLt⟩, hd, hHeadEch.2.2.1]; rfl
    · have hRestDot : f2RowDotFin pr.2 x1 = false :=
        f2BackSubst_zeros_basis rest hRestSorted hRestEch x0 pr hTl
      have hPrZeroP : listGetBool pr.2 p = false :=
        (hRestEch pr hTl).2.2.2 p (pivotsSortedAbove_all_ge hRestSorted pr hTl)
      cases f2RowDotFin brow x1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hRestDot
      | true =>
        simp only [↓reduceIte]
        rw [f2RowDotFin_flip pr.2 x1 ⟨p, hpLt⟩, hRestDot, hPrZeroP]; rfl

private theorem listGetBool_map_finRange_aux :
    {c : Nat} → (f : Fin c → Bool) → (j : Fin c) →
      listGetBool ((finRange c).map f) j.val = f j
  | 0, _, j => Fin.elim0 j
  | _ + 1, _, ⟨0, _⟩ => rfl
  | c + 1, f, ⟨j' + 1, hj⟩ => by
    unfold finRange
    dsimp only [List.map, listGetBool]
    rw [List.map_map]
    exact listGetBool_map_finRange_aux
      (fun (t : Fin c) => f ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩)
      ⟨j', Nat.lt_of_succ_lt_succ hj⟩

private theorem f2RowDotFin_f2RectRow {r c : Nat} (M : F2Rect r c) (i : Fin r) (x : Fin c → Bool) :
    f2RowDotFin ((finRange c).map fun j => M i j) x = f2MatVec M x i := by
  unfold f2RowDotFin f2MatVec
  refine congrArg (finSum gf2RingModel) ?_
  funext j
  rw [listGetBool_map_finRange_aux (fun t => M i t) j]

private theorem f2RectToList_ker_iff {r c : Nat} (M : F2Rect r c) (x : Fin c → Bool) :
    (∀ row ∈ f2RectToList M, f2RowDotFin row x = false) ↔ f2MatVec M x = fun _ => false := by
  unfold f2RectToList
  constructor
  · intro hAll
    funext i
    have hMem : ((finRange c).map fun j => M i j) ∈
        (finRange r).map (fun i => (finRange c).map fun j => M i j) :=
      List.mem_map.mpr ⟨i, mem_finRange i, rfl⟩
    rw [← f2RowDotFin_f2RectRow M i x]
    exact hAll _ hMem
  · intro hZero row hMem
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hMem
    rw [f2RowDotFin_f2RectRow M i x]
    exact congrFun hZero i

private theorem finRange_length_local : (n : Nat) → (finRange n).length = n
  | 0 => rfl
  | n + 1 => by
    unfold finRange
    simp only [List.length_cons, List.length_map, finRange_length_local n]

theorem f2RectToList_length {r c : Nat} (M : F2Rect r c) :
    (f2RectToList M).length = r := by
  unfold f2RectToList
  rw [List.length_map, finRange_length_local r]

private theorem finRange_add_split (b : Nat) :
    (s : Nat) →
      finRange (b + s) =
        (finRange b).map (fun i : Fin b => (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right b s)⟩ : Fin (b + s))) ++
        (finRange s).map (fun j : Fin s => (⟨b + j.val, Nat.add_lt_add_left j.isLt b⟩ : Fin (b + s))) := by
  induction b with
  | zero =>
    intro s
    have h0 : 0 + s = s := Nat.zero_add s
    simp only [finRange, List.map_nil, List.nil_append]
    have hMapId : ∀ (l : List (Fin s)),
        l.map (fun j : Fin s => (⟨0 + j.val, Nat.add_lt_add_left j.isLt 0⟩ : Fin (0 + s))) =
        l.map (fun j : Fin s => (⟨j.val, by omega⟩ : Fin (0 + s))) := by
      intro l
      refine List.map_congr_left ?_
      intro j _
      exact Fin.ext (Nat.zero_add j.val)
    rw [hMapId]
    clear hMapId
    have hGen : ∀ (n : Nat) (h : n = s),
        finRange n = (finRange s).map (fun j : Fin s => (⟨j.val, h ▸ j.isLt⟩ : Fin n)) := by
      intro n h; subst h
      have hId : (fun j : Fin n => (⟨j.val, j.isLt⟩ : Fin n)) = id := by funext j; rfl
      rw [hId, List.map_id]
    exact hGen (0 + s) h0
  | succ b' ih =>
    intro s
    have hSuccAdd : (b' + 1) + s = (b' + s) + 1 := Nat.succ_add b' s
    have hStep : ∀ (n : Nat) (hn : n = (b' + s) + 1),
        finRange n =
          (⟨0, by omega⟩ : Fin n) ::
            (finRange (b' + s)).map (fun t : Fin (b' + s) => (⟨t.val + 1, by omega⟩ : Fin n)) := by
      intro n hn; subst hn; rfl
    rw [hStep ((b' + 1) + s) hSuccAdd, ih s, List.map_append, List.map_map, List.map_map]
    change (⟨0, _⟩ : Fin ((b' + 1) + s)) :: _ =
      ((⟨0, Nat.zero_lt_succ b'⟩ : Fin (b' + 1)) ::
        (finRange b').map (fun j => (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (b' + 1)))).map _ ++ _
    simp only [List.map_cons, List.cons_append, List.map_map]
    congr 1
    congr 1
    refine List.map_congr_left ?_
    intro j _
    exact Fin.ext (by dsimp only [Function.comp]; omega)

theorem f2RectToList_vstack {b s m : Nat} (U : F2Rect b m) (V : F2Rect s m) :
    f2RectToList (f2RectVStack U V) = f2RectToList U ++ f2RectToList V := by
  unfold f2RectToList
  rw [finRange_add_split b s, List.map_append, List.map_map, List.map_map]
  congr 1
  · refine List.map_congr_left ?_
    intro i _
    dsimp only [Function.comp, f2RectVStack]
    refine List.map_congr_left ?_
    intro j _
    simp only [i.isLt, ↓reduceDIte]
  · refine List.map_congr_left ?_
    intro i _
    dsimp only [Function.comp, f2RectVStack]
    refine List.map_congr_left ?_
    intro j _
    have hNotLt : ¬ (b + i.val < b) := Nat.not_lt.mpr (Nat.le_add_right b i.val)
    simp only [hNotLt, ↓reduceDIte]
    have hSub : (b + i.val) - b = i.val := by rw [Nat.add_comm]; exact Nat.add_sub_cancel i.val b
    exact congrArg (fun r => V r j) (Fin.ext hSub)

theorem f2MatMul_vstack_left {b s k m : Nat}
    (P₁ : F2Rect b k) (P₂ : F2Rect s k) (A : F2Rect k m) :
    f2MatMul (f2RectVStack P₁ P₂) A = f2RectVStack (f2MatMul P₁ A) (f2MatMul P₂ A) := by
  funext i j
  unfold f2MatMul f2RectVStack
  by_cases h : i.val < b
  · simp only [h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte]

private theorem f2MatVec_vstack_zero_iff {b s m : Nat}
    (U : F2Rect b m) (V : F2Rect s m) (x : Fin m → Bool) :
    f2MatVec (f2RectVStack U V) x = (fun _ => false) ↔
      (f2MatVec U x = (fun _ => false) ∧ f2MatVec V x = (fun _ => false)) := by
  rw [← f2RectToList_ker_iff (f2RectVStack U V) x,
      ← f2RectToList_ker_iff U x,
      ← f2RectToList_ker_iff V x,
      f2RectToList_vstack U V]
  constructor
  · intro hAll
    exact ⟨fun r hr => hAll r (List.mem_append_left _ hr),
           fun r hr => hAll r (List.mem_append_right _ hr)⟩
  · rintro ⟨hU, hV⟩ r hr
    rcases List.mem_append.mp hr with hInU | hInV
    · exact hU r hInU
    · exact hV r hInV

/-- Appending rows preserves all existing pivots. Both word-address checking
and the wavefront model use this layout rank law. -/
theorem _root_.Aurora.Proof.TealLayout.f2MatRank_le_vstack {b s m : Nat} (U : F2Rect b m) (V : F2Rect s m) :
    f2MatRank b m (f2RectToList U) ≤
      f2MatRank (b + s) m (f2RectToList (f2RectVStack U V)) := by
  unfold f2MatRank
  rw [List.take_of_length_le (Nat.le_of_eq (f2RectToList_length U)),
      List.take_of_length_le (Nat.le_of_eq (f2RectToList_length (f2RectVStack U V))),
      f2RectToList_vstack]
  unfold f2InsertRows
  rw [List.foldl_append]
  exact f2InsertRows_length_ge m (f2RectToList V) _

/-- Echelon pivots are strictly increasing and each is below the column count. -/
theorem f2MatRank_le_cols (rows cols : Nat) (M : List (List Bool)) :
    f2MatRank rows cols M ≤ cols := by
  have bound : ∀ {lo : Nat} {B : List (Nat × List Bool)},
      PivotsSortedAbove lo B → lo ≤ cols →
      (∀ pr ∈ B, IsEchelonRow cols pr.1 pr.2) → lo + B.length ≤ cols := by
    intro lo B hs
    induction hs with
    | nil => exact fun h _ => h
    | @cons lo p r rest hp _ ih =>
      intro _ hrows
      have hlt : p < cols := (hrows (p, r) (.head _)).1
      have ht := ih hlt (fun pr h => hrows pr (.tail _ h))
      rw [List.length_cons]
      omega
  have h := f2InsertRows_echelon cols (M.take rows) [] ⟨.nil 0, fun _ h => by cases h⟩
  have hlen := bound h.1 (Nat.zero_le _) h.2
  rw [Nat.zero_add] at hlen
  exact hlen

/-- **Exact Rectangular $\mathbb{F}_2$ Rank-Equality Characterization (`f2MatRank_vstack_eq_iff_kernel_sub`):**
Over $\mathbb{F}_2^m$, $\mathrm{rank}(U) = \mathrm{rank}\!\begin{bmatrix} U \\ V \end{bmatrix}$
iff $\ker(U) \subseteq \ker(V)$ (`∀ x, U x = 0 → V x = 0`). -/
theorem f2MatRank_vstack_eq_iff_kernel_sub {b s m : Nat} (U : F2Rect b m) (V : F2Rect s m) :
    f2MatRank b m (f2RectToList U) =
      f2MatRank (b + s) m (f2RectToList (f2RectVStack U V)) ↔
      ∀ x : Fin m → Bool, f2MatVec U x = (fun _ => false) → f2MatVec V x = (fun _ => false) := by
  unfold f2MatRank
  rw [f2RectToList_vstack U V]
  have hTakeU : (f2RectToList U).take b = f2RectToList U := by
    rw [List.take_of_length_le (Nat.le_of_eq (f2RectToList_length U))]
  have hTakeW : (f2RectToList U ++ f2RectToList V).take (b + s) = f2RectToList U ++ f2RectToList V := by
    apply List.take_of_length_le
    rw [List.length_append, f2RectToList_length U, f2RectToList_length V]
    exact Nat.le_refl _
  rw [hTakeU, hTakeW]
  have hAppend : f2InsertRows m [] (f2RectToList U ++ f2RectToList V) =
      f2InsertRows m (f2InsertRows m [] (f2RectToList U)) (f2RectToList V) :=
    List.foldl_append
  rw [hAppend, Eq.comm, f2InsertRows_length_eq_iff m (f2RectToList V) (f2InsertRows m [] (f2RectToList U))]
  let basisU := f2InsertRows m [] (f2RectToList U)
  have hEchU : IsEchelonBasis m basisU :=
    f2InsertRows_echelon m (f2RectToList U) [] ⟨.nil 0, fun _ h => by cases h⟩
  constructor
  · intro hAllNone x hUx
    have hBasisZero : ∀ pr ∈ basisU, f2RowDotFin pr.2 x = false :=
      (f2InsertRows_ker_iff (f2RectToList U) [] x).mpr
        ⟨(f2RectToList_ker_iff U x).mpr hUx, fun _ h => by cases h⟩
    apply (f2RectToList_ker_iff V x).mp
    intro row hRowV
    have hRedNone := hAllNone row hRowV
    have hRedDot : f2RowDotFin (f2ReduceRow basisU (normBoolRow m row)) x = false :=
      f2RowDotFin_all_false _ (firstTrueIdx_none _ hRedNone) x
    rw [← f2RowDotFin_norm row x, ← f2ReduceRow_dot_eq x basisU hBasisZero (normBoolRow m row)]
    exact hRedDot
  · intro hKerSub row hRowV
    let reduced := f2ReduceRow basisU (normBoolRow m row)
    cases hIdx : firstTrueIdx reduced with
    | none => rfl
    | some q =>
      have hRedLen : reduced.length = m :=
        f2ReduceRow_length m basisU (fun pr hpr => (hEchU.2 pr hpr).2.1)
          (normBoolRow m row) (length_normBoolRow m row)
      obtain ⟨hqLt, hqTrue, _⟩ := firstTrueIdx_some reduced q hIdx
      rw [hRedLen] at hqLt
      let x0 : Fin m → Bool := fun j => decide (j.val = q)
      let x := f2BackSubst basisU x0
      have hBasisZero : ∀ pr ∈ basisU, f2RowDotFin pr.2 x = false :=
        f2BackSubst_zeros_basis basisU hEchU.1 hEchU.2 x0
      have hUx : f2MatVec U x = fun _ => false :=
        (f2RectToList_ker_iff U x).mp
          ((f2InsertRows_ker_iff (f2RectToList U) [] x).mp hBasisZero).1
      have hVx : f2MatVec V x = fun _ => false := hKerSub x hUx
      have hRowZero : f2RowDotFin row x = false :=
        (f2RectToList_ker_iff V x).mpr hVx row hRowV
      have hRedZero : f2RowDotFin reduced x = false := by
        rw [f2ReduceRow_dot_eq x basisU hBasisZero (normBoolRow m row), f2RowDotFin_norm row x]
        exact hRowZero
      have hZeroAtPivs : ∀ pr ∈ basisU.reverse, listGetBool reduced pr.1 = false := fun pr hpr =>
        f2ReduceRow_zero_at_pivots m basisU hEchU.1 hEchU.2 (normBoolRow m row) pr
          (List.mem_reverse.mp hpr)
      have hRedOne : f2RowDotFin reduced x = true := by
        unfold x f2BackSubst
        rw [f2BackSubstStep_preserves_zero reduced basisU.reverse hZeroAtPivs x0,
            f2RowDotFin_unitVec reduced q hqLt, hqTrue]
      rw [hRedOne] at hRedZero
      cases hRedZero

/-- **Exact Phase-Vectorized Bank-Conflict Kernel-Equality Theorem
(`checkPhaseVectorizedBankConflict_iff_kernel_eq`):**
`checkPhaseVectorizedBankConflict bankProj segProj swizInv vecPhase = true` iff
$\ker(U) = \ker(W)$ over $\mathbb{F}_2^m$. -/
theorem checkPhaseVectorizedBankConflict_iff_kernel_eq {b s k m : Nat}
    (bankProj : F2Rect b k) (segProj : F2Rect s k)
    (swizInv : F2Rect k k) (vecPhase : F2Rect k m) :
    let phys := f2MatMul swizInv vecPhase
    let U := f2MatMul bankProj phys
    let W := f2MatMul (f2RectVStack bankProj segProj) phys
    checkPhaseVectorizedBankConflict bankProj segProj swizInv vecPhase = true ↔
      ∀ x : Fin m → Bool, f2MatVec U x = (fun _ => false) ↔ f2MatVec W x = (fun _ => false) := by
  dsimp only
  unfold checkPhaseVectorizedBankConflict
  dsimp only
  rw [beq_iff_eq, f2MatMul_vstack_left bankProj segProj (f2MatMul swizInv vecPhase),
      f2MatRank_vstack_eq_iff_kernel_sub]
  constructor
  · intro hSub x
    rw [f2MatVec_vstack_zero_iff]
    exact ⟨fun hU => ⟨hU, hSub x hU⟩, fun h => h.1⟩
  · intro hIff x hU
    exact ((f2MatVec_vstack_zero_iff _ _ x).mp ((hIff x).mp hU)).2

/-- **Exact Phase-Vectorized Bank-Conflict Soundness & Completeness
(`checkPhaseVectorizedBankConflict_iff_no_phase_conflict`):**
Over $\mathbb{F}_2^m$, `checkPhaseVectorizedBankConflict bankProj segProj swizInv vecPhase = true`
iff for all intra-phase `(thread, vecLane)` bitvectors `x₁, x₂ : Fin m → Bool`,
landing in the same bank (`U x₁ = U x₂`) implies equal projected segments (`V x₁ = V x₂`).
Use `checkSafeSwizzledBankConflict` to require that these labels identify the entire word
and that the swizzle itself preserves distinct addresses. -/
theorem checkPhaseVectorizedBankConflict_iff_no_phase_conflict {b s k m : Nat}
    (bankProj : F2Rect b k) (segProj : F2Rect s k)
    (swizInv : F2Rect k k) (vecPhase : F2Rect k m) :
    let phys := f2MatMul swizInv vecPhase
    let U := f2MatMul bankProj phys
    let V := f2MatMul segProj phys
    checkPhaseVectorizedBankConflict bankProj segProj swizInv vecPhase = true ↔
      ∀ x₁ x₂ : Fin m → Bool,
        f2MatVec U x₁ = f2MatVec U x₂ → f2MatVec V x₁ = f2MatVec V x₂ := by
  dsimp only
  unfold checkPhaseVectorizedBankConflict
  dsimp only
  rw [beq_iff_eq, f2MatMul_vstack_left bankProj segProj (f2MatMul swizInv vecPhase),
      f2MatRank_vstack_eq_iff_kernel_sub]
  let U := f2MatMul bankProj (f2MatMul swizInv vecPhase)
  let V := f2MatMul segProj (f2MatMul swizInv vecPhase)
  constructor
  · intro hSub x₁ x₂ hSameU
    let δ : Fin m → Bool := fun j => xor (x₁ j) (x₂ j)
    have hUδ : f2MatVec U δ = fun _ => false := by
      rw [f2MatVec_xor U x₁ x₂, hSameU]
      funext i; cases f2MatVec U x₂ i <;> rfl
    have hVδ : f2MatVec V δ = fun _ => false := hSub δ hUδ
    funext i
    have hi : xor (f2MatVec V x₁ i) (f2MatVec V x₂ i) = false := by
      have h := congrFun hVδ i
      rw [f2MatVec_xor V x₁ x₂] at h
      exact h
    cases a : f2MatVec V x₁ i <;> cases b : f2MatVec V x₂ i <;> simp_all
  · intro hNoConf x hUx
    have hSameU : f2MatVec U x = f2MatVec U (fun _ => false) := by
      rw [hUx, f2MatVec_zero]
    have hSameV := hNoConf x (fun _ => false) hSameU
    rw [f2MatVec_zero] at hSameV
    exact hSameV

/-- A full column rank projection loses no physical address bit. Stacking
the identity cannot add a pivot, hence its kernel contains the original kernel. -/
theorem f2MatVec_zero_of_full_rank {r k : Nat} (A : F2Rect r k)
    (h : f2MatRank r k (f2RectToList A) = k) (x : Fin k → Bool)
    (hx : f2MatVec A x = fun _ => false) : x = fun _ => false := by
  have eq := Nat.le_antisymm (TealLayout.f2MatRank_le_vstack A (f2Identity k))
    (Nat.le_trans (f2MatRank_le_cols (r + k) k (f2RectToList (f2RectVStack A (f2Identity k))))
      (Nat.le_of_eq h.symm))
  exact (f2MatVec_id x).symm.trans
    ((f2MatRank_vstack_eq_iff_kernel_sub A (f2Identity k)).mp eq x hx)

/-- Check a complete word-address layout and an intra-phase access pattern.
Require full *column* rank on the physical projection, allowing redundant rows.
The phase map may repeat a word, as in a sub-warp broadcast. -/
@[expose] def checkSafeSwizzledBankConflict {b s k m : Nat}
    (bankProj : F2Rect b k) (segProj : F2Rect s k)
    (swizInv : F2Rect k k) (vecPhase : F2Rect k m) : Bool :=
  detF2 swizInv &&
    (f2MatRank (b + s) k (f2RectToList (f2RectVStack bankProj segProj)) == k) &&
    checkPhaseVectorizedBankConflict bankProj segProj swizInv vecPhase

theorem checkSafeSwizzledBankConflict_iff {b s k m : Nat}
    (bankProj : F2Rect b k) (segProj : F2Rect s k)
    (swizInv : F2Rect k k) (vecPhase : F2Rect k m) :
    checkSafeSwizzledBankConflict bankProj segProj swizInv vecPhase = true ↔
      detF2 swizInv = true ∧
      f2MatRank (b + s) k (f2RectToList (f2RectVStack bankProj segProj)) = k ∧
      checkPhaseVectorizedBankConflict bankProj segProj swizInv vecPhase = true := by
  simp only [checkSafeSwizzledBankConflict, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- Successful checking produces a two-sided permutation. Within the phase,
two accesses to the same bank must coincide on the entire physical word address. -/
theorem checkSafeSwizzledBankConflict_sound {b s k m : Nat}
    (bankProj : F2Rect b k) (segProj : F2Rect s k)
    (swizInv : F2Rect k k) (vecPhase : F2Rect k m)
    (h : checkSafeSwizzledBankConflict bankProj segProj swizInv vecPhase = true) :
    let phys := f2MatMul swizInv vecPhase
    ∃ P : F2HypercubePerm k, compileF2LinearLayoutToPerm ⟨swizInv⟩ = some P ∧
      P.fwdMat = swizInv ∧ ∀ x y : Fin m → Bool,
      f2MatVec (f2MatMul bankProj phys) x = f2MatVec (f2MatMul bankProj phys) y →
      f2MatVec phys x = f2MatVec phys y := by
  obtain ⟨hd, hr, hp⟩ := (checkSafeSwizzledBankConflict_iff _ _ _ _).mp h
  obtain ⟨P, hc, hf, _⟩ := f2LinearLayout_bijective_of_detF2 ⟨swizInv⟩ hd
  refine ⟨P, hc, hf, ?_⟩
  intro x y hxy
  let phys := f2MatMul swizInv vecPhase
  let δ := fun i => xor (x i) (y i)
  have hu : f2MatVec (f2MatMul bankProj phys) δ = fun _ => false := by
    rw [f2MatVec_xor _ x y, hxy]
    funext i
    cases f2MatVec (f2MatMul bankProj phys) y i <;> rfl
  have hw := ((checkPhaseVectorizedBankConflict_iff_kernel_eq _ _ _ _).mp hp δ).mp hu
  rw [f2MatVec_mul] at hw
  have hz := f2MatVec_zero_of_full_rank _ hr _ hw
  rw [f2MatVec_xor phys x y] at hz
  funext i
  have hi : xor (f2MatVec phys x i) (f2MatVec phys y i) = false := congrFun hz i
  change f2MatVec phys x i = f2MatVec phys y i
  cases a : f2MatVec phys x i <;> cases b : f2MatVec phys y i <;> simp [a, b] at hi ⊢

/-- Collapsing every address to zero fools the bare phase test for *any*
phase and projections. The guarded checker rejects at every positive width. -/
theorem checkSafeSwizzledBankConflict_zero {b s k m : Nat}
    (bankProj : F2Rect b (k+1)) (segProj : F2Rect s (k+1))
    (vecPhase : F2Rect (k+1) m) :
    let Z : F2Rect (k+1) (k+1) := fun _ _ => false
    checkPhaseVectorizedBankConflict bankProj segProj Z vecPhase = true ∧
    checkSafeSwizzledBankConflict bankProj segProj Z vecPhase = false := by
  let Z : F2Rect (k+1) (k+1) := fun _ _ => false
  have zero (x : Fin (k+1) → Bool) : f2MatVec Z x = fun _ => false := by
    funext i
    simp only [f2MatVec, Z, Bool.false_and]
    exact finSum_gf2_zero
  constructor
  · apply (checkPhaseVectorizedBankConflict_iff_no_phase_conflict _ _ _ _).mpr
    intro x y _
    simp only [f2MatVec_mul]
    rw [zero (f2MatVec vecPhase x), zero (f2MatVec vecPhase y)]
  · cases ok : checkSafeSwizzledBankConflict bankProj segProj Z vecPhase with
    | false => rfl
    | true =>
      obtain ⟨hd, _⟩ := (checkSafeSwizzledBankConflict_iff _ _ _ _).mp ok
      obtain ⟨_, _, _, hl, _⟩ := f2LinearLayout_bijective_of_detF2 ⟨Z⟩ hd
      have h := hl (fun _ => true)
      simp only [zero, f2MatVec_zero] at h
      exact Bool.false_ne_true (congrFun h 0) |>.elim

/-- With identity swizzle, hiding the high bit of a two-bit word makes
distinct words in a bank look identical. Only the word-span guard fails. -/
theorem checkSafeSwizzledBankConflict_hidden_bit :
    let bank : F2Rect 1 2 := fun _ j => decide (j.val = 0)
    let seg : F2Rect 1 2 := fun _ _ => false
    detF2 (f2Identity 2) = true ∧
    checkPhaseVectorizedBankConflict bank seg (f2Identity 2) (f2Identity 2) = true ∧
    checkSafeSwizzledBankConflict bank seg (f2Identity 2) (f2Identity 2) = false := by
  have hd := detF2_of_involution (f2Identity 2) (f2MatMul_id_left _)
  refine ⟨hd, by decide, ?_⟩
  unfold checkSafeSwizzledBankConflict
  rw [hd]
  decide

/-- Whenever `checkPhaseVectorizedBankConflict` rejects, `extractPhaseConflictPair` constructively
returns two distinct intra-phase `(thread, vecLane)` vectors hitting the same bank on different words. -/
theorem extractPhaseConflictPair_sound {b s k m : Nat}
    (bankProj : F2Rect b k) (segProj : F2Rect s k)
    (swizInv : F2Rect k k) (vecPhase : F2Rect k m)
    (hFail : checkPhaseVectorizedBankConflict bankProj segProj swizInv vecPhase = false) :
    let phys := f2MatMul swizInv vecPhase
    let U := f2MatMul bankProj phys
    let V := f2MatMul segProj phys
    ∃ x₁ x₂ : Fin m → Bool,
      extractPhaseConflictPair bankProj segProj swizInv vecPhase = some (x₁, x₂) ∧
      x₁ ≠ x₂ ∧
      f2MatVec U x₁ = f2MatVec U x₂ ∧
      f2MatVec V x₁ ≠ f2MatVec V x₂ := by
  dsimp only
  let phys := f2MatMul swizInv vecPhase
  let U := f2MatMul bankProj phys
  let V := f2MatMul segProj phys
  let basisU := f2InsertRows m [] (f2RectToList U)
  have hEchU : IsEchelonBasis m basisU :=
    f2InsertRows_echelon m (f2RectToList U) [] ⟨.nil 0, fun _ h => by cases h⟩
  have hExBad : ∃ row ∈ f2RectToList V, firstTrueIdx (f2ReduceRow basisU (normBoolRow m row)) ≠ none := by
    have hNotEq : ¬ (f2MatRank b m (f2RectToList U) =
        f2MatRank (b + s) m (f2RectToList (f2RectVStack U V))) := by
      intro hEq
      have hTrue : checkPhaseVectorizedBankConflict bankProj segProj swizInv vecPhase = true := by
        unfold checkPhaseVectorizedBankConflict
        dsimp only
        rw [beq_iff_eq, f2MatMul_vstack_left]
        exact hEq
      rw [hTrue] at hFail
      cases hFail
    have hNotAllNone : ¬ (∀ row ∈ f2RectToList V,
        firstTrueIdx (f2ReduceRow basisU (normBoolRow m row)) = none) := by
      intro hAll
      apply hNotEq
      unfold f2MatRank
      rw [f2RectToList_vstack U V]
      have hTakeU : (f2RectToList U).take b = f2RectToList U :=
        List.take_of_length_le (Nat.le_of_eq (f2RectToList_length U))
      have hTakeW : (f2RectToList U ++ f2RectToList V).take (b + s) = f2RectToList U ++ f2RectToList V := by
        apply List.take_of_length_le
        rw [List.length_append, f2RectToList_length U, f2RectToList_length V]
        exact Nat.le_refl _
      rw [hTakeU, hTakeW]
      have hAppend : f2InsertRows m [] (f2RectToList U ++ f2RectToList V) =
          f2InsertRows m basisU (f2RectToList V) := List.foldl_append
      rw [hAppend]
      exact ((f2InsertRows_length_eq_iff m (f2RectToList V) basisU).mpr hAll).symm
    have hFind : ∀ (l : List (List Bool)),
        (¬ ∀ row ∈ l, firstTrueIdx (f2ReduceRow basisU (normBoolRow m row)) = none) →
        ∃ row ∈ l, firstTrueIdx (f2ReduceRow basisU (normBoolRow m row)) ≠ none := by
      intro l
      induction l with
      | nil => intro h; exact False.elim (h (fun _ hm => by cases hm))
      | cons r rs ih =>
        intro hNot
        cases hR : firstTrueIdx (f2ReduceRow basisU (normBoolRow m r)) with
        | some q => exact ⟨r, .head _, by rw [hR]; intro hc; cases hc⟩
        | none =>
          obtain ⟨w, hw, hne⟩ := ih (fun hAll => hNot (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hTl
            · exact hR
            · exact hAll z hTl))
          exact ⟨w, .tail _ hw, hne⟩
    exact hFind (f2RectToList V) hNotAllNone
  have hGo : ∀ (l : List (List Bool)),
      (∀ r ∈ l, r ∈ f2RectToList V) →
      (∃ row ∈ l, firstTrueIdx (f2ReduceRow basisU (normBoolRow m row)) ≠ none) →
      ∃ x₁ x₂ : Fin m → Bool,
        extractPhaseConflictPair.findBad (m := m) basisU l = some (x₁, x₂) ∧
        x₁ ≠ x₂ ∧
        f2MatVec U x₁ = f2MatVec U x₂ ∧
        f2MatVec V x₁ ≠ f2MatVec V x₂ := by
    intro l
    induction l with
    | nil => intro _ hEx; obtain ⟨_, hm, _⟩ := hEx; cases hm
    | cons r rs ih =>
      intro hSub hEx
      unfold extractPhaseConflictPair.findBad
      dsimp only
      let reduced := f2ReduceRow basisU (normBoolRow m r)
      cases hIdx : firstTrueIdx reduced with
      | none =>
        apply ih (fun z hz => hSub z (.tail _ hz))
        obtain ⟨w, hw, hne⟩ := hEx
        rcases List.mem_cons.mp hw with rfl | hTl
        · exact absurd hIdx hne
        · exact ⟨w, hTl, hne⟩
      | some q =>
        have hRedLen : reduced.length = m :=
          f2ReduceRow_length m basisU (fun pr hpr => (hEchU.2 pr hpr).2.1)
            (normBoolRow m r) (length_normBoolRow m r)
        obtain ⟨hqLt, hqTrue, _⟩ := firstTrueIdx_some reduced q hIdx
        rw [hRedLen] at hqLt
        let x0 : Fin m → Bool := fun j => decide (j.val = q)
        let x := f2BackSubst basisU x0
        have hBasisZero : ∀ pr ∈ basisU, f2RowDotFin pr.2 x = false :=
          f2BackSubst_zeros_basis basisU hEchU.1 hEchU.2 x0
        have hUx : f2MatVec U x = fun _ => false :=
          (f2RectToList_ker_iff U x).mp
            ((f2InsertRows_ker_iff (f2RectToList U) [] x).mp hBasisZero).1
        have hZeroAtPivs : ∀ pr ∈ basisU.reverse, listGetBool reduced pr.1 = false := fun pr hpr =>
          f2ReduceRow_zero_at_pivots m basisU hEchU.1 hEchU.2 (normBoolRow m r) pr
            (List.mem_reverse.mp hpr)
        have hRedOne : f2RowDotFin reduced x = true := by
          unfold x f2BackSubst
          rw [f2BackSubstStep_preserves_zero reduced basisU.reverse hZeroAtPivs x0,
              f2RowDotFin_unitVec reduced q hqLt, hqTrue]
        have hRowOne : f2RowDotFin r x = true := by
          rw [← f2RowDotFin_norm r x, ← f2ReduceRow_dot_eq x basisU hBasisZero (normBoolRow m r)]
          exact hRedOne
        have hVxNe : f2MatVec V (fun _ => false) ≠ f2MatVec V x := by
          intro hEq
          rw [f2MatVec_zero] at hEq
          have hZeroR := (f2RectToList_ker_iff V x).mpr hEq.symm r (hSub r (.head _))
          rw [hRowOne] at hZeroR
          cases hZeroR
        refine ⟨fun _ => false, x, rfl, ?_, ?_, hVxNe⟩
        · intro hEq
          apply hVxNe
          rw [hEq]
        · rw [f2MatVec_zero, hUx]
  exact hGo (f2RectToList V) (fun _ h => h) hExBad

/-! ### 4.1d Three Concrete GPU Hardware Sharpness Theorems -/

/-- 32-bank SRAM bank projection (`b = 5` low bits out of `k = 8` physical 4B-word address bits). -/
@[expose] def gpu32BankProj : F2Rect 5 8 :=
  fun r c => decide (c.val = r.val)

/-- 8-segment SRAM word-offset projection (`s = 3` high bits `5..7` out of `k = 8` physical bits). -/
@[expose] def gpu8SegProj : F2Rect 3 8 :=
  fun r c => decide (c.val = 5 + r.val)

/-- 1-cycle 4-way sub-warp broadcast (`m = 5` thread bits, only `t_0..t_2` vary, `t_3, t_4` broadcast). -/
@[expose] def gpuSubwarpBroadcastPhase : F2Rect 8 5 :=
  fun r c => decide (r.val < 3 ∧ c.val = r.val)

/-- **GPU Sharpness Theorem 1 (`phaseVec_subwarp_broadcast_accepted`):**
A 1-cycle 32-thread sub-warp broadcast (`m = 5, b = 5`) has `rank = 3 < 5` (so square `detF2`
falsely rejects it with `detF2 = false`), yet `checkPhaseVectorizedBankConflict` accepts it (`true`)
because all colliding lanes address the exact same SRAM word! -/
theorem phaseVec_subwarp_broadcast_accepted :
    let U := f2MatMul gpu32BankProj (f2MatMul (f2Identity 8) gpuSubwarpBroadcastPhase)
    checkPhaseVectorizedBankConflict gpu32BankProj gpu8SegProj (f2Identity 8) gpuSubwarpBroadcastPhase = true ∧
    f2MatRank 5 5 (f2RectToList U) = 3 ∧
    detF2 U = false := by
  dsimp only
  refine ⟨by decide, by decide, ?_⟩
  let U := f2MatMul gpu32BankProj (f2MatMul (f2Identity 8) gpuSubwarpBroadcastPhase)
  unfold detF2
  cases hFac : f2Factorize U with
  | inr _ => rfl
  | inl hInv =>
    rcases hInv with ⟨Minv, hMinvU⟩
    let v : Fin 5 → Bool := fun j => decide (j.val = 3)
    have hUv : f2MatVec U v = fun _ => false := by
      funext ⟨r, hr⟩
      match r, hr with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
      | 4, _ => rfl
    have hv0 : v = fun _ => false := by
      calc v = f2MatVec (f2Identity 5) v := (f2MatVec_id v).symm
         _ = f2MatVec (f2MatMul Minv U) v := by rw [hMinvU]
         _ = f2MatVec Minv (f2MatVec U v) := f2MatVec_mul Minv U v
         _ = f2MatVec Minv (fun _ => false) := by rw [hUv]
         _ = fun _ => false := f2MatVec_zero Minv
    have h3 := congrFun hv0 ⟨3, by decide⟩
    cases h3

/-- Scalar 8-thread strided tile access (`m = 3`: `t_0 → {bit 1, bit 5}`, `t_1 → {bit 2, bit 6}`,
`t_2 → {bit 3, bit 7}`): scalar 4B reads hit strictly distinct banks (0 scalar conflict). -/
@[expose] def gpuLds128ScalarPhase : F2Rect 8 3 :=
  fun r c =>
    decide ((c.val = 0 ∧ (r.val = 1 ∨ r.val = 5)) ∨
            (c.val = 1 ∧ (r.val = 2 ∨ r.val = 6)) ∨
            (c.val = 2 ∧ (r.val = 3 ∨ r.val = 7)))

/-- 4-way vectorized `16B` (`lds.128` / `ld.shared.v4.b32`) unswizzled expansion of
`gpuLds128ScalarPhase` (`m = 5 = 3 thread bits + 2 vector-lane bits v_0→bit 0, v_1→bit 1`):
vector lane `v_1` collides with thread bit `t_0` on bank bit `1` across different segments (`bit 5`)! -/
@[expose] def gpuLds128VecPhase : F2Rect 8 5 :=
  fun r c =>
    decide ((c.val = 0 ∧ (r.val = 1 ∨ r.val = 5)) ∨
            (c.val = 1 ∧ (r.val = 2 ∨ r.val = 6)) ∨
            (c.val = 2 ∧ (r.val = 3 ∨ r.val = 7)) ∨
            (c.val = 3 ∧ r.val = 0) ∨
            (c.val = 4 ∧ r.val = 1))

/-- **GPU Sharpness Theorem 2 (`phaseVec_lds128_unswizzled_rejected`):**
Scalar 4B thread access passes (`true`), yet expanding to 4-way vectorized `16B` (`lds.128`)
unswizzled access fails `checkPhaseVectorizedBankConflict = false` (catching the exact intra-phase
vector-lane bank conflict that scalar thread checks miss: `rank(U) = 4 < 5 = rank(W)`!). -/
theorem phaseVec_lds128_unswizzled_rejected :
    checkPhaseVectorizedBankConflict gpu32BankProj gpu8SegProj (f2Identity 8) gpuLds128ScalarPhase = true ∧
    checkPhaseVectorizedBankConflict gpu32BankProj gpu8SegProj (f2Identity 8) gpuLds128VecPhase = false := by
  exact ⟨by decide, by decide⟩

/-- Upper-triangular 8-bit XOR SRAM bank swizzle (`phys[0..2] = log[0..2] ⊕ log[5..7]`,
self-inverse in $\mathrm{GL}_8(\mathbb{F}_2)$). -/
@[expose] def gpuUpperTriSwiz8 : F2Rect 8 8 :=
  fun r c =>
    decide (r.val = c.val ∨
            (r.val = 0 ∧ c.val = 5) ∨
            (r.val = 1 ∧ c.val = 6) ∨
            (r.val = 2 ∧ c.val = 7))

/-- Rectangular AMD `wave64` (`m = 6` thread bits `→ b = 5` bank bits) transposed column-read phase:
`t_0..t_2 → rows (bits 5..7)`, `t_3..t_4 → cols (bits 3..4)`, `t_5` 2-way wave64 broadcast. -/
@[expose] def gpuWave64TransposedPhase : F2Rect 8 6 :=
  fun r c =>
    decide ((c.val = 0 ∧ r.val = 5) ∨
            (c.val = 1 ∧ r.val = 6) ∨
            (c.val = 2 ∧ r.val = 7) ∨
            (c.val = 3 ∧ r.val = 3) ∨
            (c.val = 4 ∧ r.val = 4))

/-- **GPU Sharpness Theorem 3 (`phaseVec_wave64_xorSwizzled_accepted`):**
On a rectangular AMD `wave64` (`6 → 5` bank phase) transposed column read:
1. Unswizzled access suffers an 8-way bank conflict (`checkPhaseVectorizedBankConflict = false`);
2. Applying the upper-triangular XOR swizzle `gpuUpperTriSwiz8` reduces this phase to one modeled wavefront
   (`checkPhaseVectorizedBankConflict = true`, `rank(U) = rank(W) = 5`) with certified `detF2 = true`! -/
theorem phaseVec_wave64_xorSwizzled_accepted :
    checkPhaseVectorizedBankConflict gpu32BankProj gpu8SegProj (f2Identity 8) gpuWave64TransposedPhase = false ∧
    checkPhaseVectorizedBankConflict gpu32BankProj gpu8SegProj gpuUpperTriSwiz8 gpuWave64TransposedPhase = true ∧
    detF2 gpuUpperTriSwiz8 = true := by
  refine ⟨by decide, by decide, ?_⟩
  apply detF2_of_involution
  suffices h : ∀ i j, f2MatMul gpuUpperTriSwiz8 gpuUpperTriSwiz8 i j = f2Identity 8 i j from
    funext fun i => funext (h i)
  decide

/-! ### 4.2 OBDD Variable-Order Compatibility Gate & Hadamard Product MBP -/

/-- Constructive `0 Classical.choice` equality check on `List (Fin n)` via `Nat.beq`
(`0` multi-column wildcard `_sparseCasesOn` / `Nat.hasNotBit`). -/
@[expose] def finListEq {n : Nat} : List (Fin n) → List (Fin n) → Bool
  | [] => fun l₂ => match l₂ with
    | [] => true
    | _ :: _ => false
  | x :: xs => fun l₂ => match l₂ with
    | [] => false
    | y :: ys => Nat.beq x.val y.val && finListEq xs ys

/-- Decidable OBDD variable-order compatibility check on two duplicate-free variable orders:
every variable shared by `o₁` and `o₂` must appear in the exact same relative order. -/
@[expose] def ordersCompatible {n : Nat} (o₁ o₂ : List (Fin n)) : Bool :=
  vecNodupB o₁ && vecNodupB o₂ &&
  finListEq (o₁.filter (fun x => memBool x o₂)) (o₂.filter (fun x => memBool x o₁))

/-- Tooth witness: reversed variable schedules `[0, 1]` and `[1, 0]` are rejected by `ordersCompatible`. -/
theorem incompatible_orders_rejected :
    ordersCompatible ([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 2))
                     ([⟨1, by decide⟩, ⟨0, by decide⟩] : List (Fin 2)) = false := by
  decide

/-- Split `k : Fin (w₁ * w₂)` into `(k / w₂, k % w₂)`. -/
@[expose] def unkronIdx {w₁ w₂ : Nat} (hw₂ : 0 < w₂) (k : Fin (w₁ * w₂)) : Fin w₁ × Fin w₂ :=
  (⟨k.val / w₂, (Nat.div_lt_iff_lt_mul hw₂).mpr k.isLt⟩,
   ⟨k.val % w₂, Nat.mod_lt k.val hw₂⟩)

/-- The same tensor of matrices is used at unary reads and at two-bit reads. -/
@[expose] def kronMat {R : Type u} {w₁ w₂ : Nat} (C : CommRingModel R) (hw₂ : 0 < w₂)
    (a : Fin w₁ → Fin w₁ → R) (b : Fin w₂ → Fin w₂ → R)
    (i j : Fin (w₁ * w₂)) : R :=
  let (r₁, r₂) := unkronIdx hw₂ i
  let (c₁, c₂) := unkronIdx hw₂ j
  C.mul (a r₁ c₁) (b r₂ c₂)

/-- Tensor aligned unary and pair layers. A pair is one atomic matrix lookup. -/
@[expose] def kronAlignedLayers {R : Type u} {n w₁ w₂ : Nat} (C : CommRingModel R)
    (hw₂ : 0 < w₂) :
    List (Layer R n w₁) → List (Layer R n w₂) → Option (List (Layer R n (w₁ * w₂)))
  | [] => fun l₂ => match l₂ with
    | [] => some []
    | _ :: _ => none
  | l₁ :: r₁ => fun l₂ => match l₁ with
    | .unary i a => match l₂ with
      | .unary k b :: r₂ =>
        if i = k then
          (kronAlignedLayers C hw₂ r₁ r₂).map fun tail =>
            Layer.unary i (fun x => kronMat C hw₂ (a x) (b x)) :: tail
        else none
      | [] => none
      | .pair .. :: _ => none
    | .pair i j a => match l₂ with
      | .pair k l b :: r₂ =>
        if i = k ∧ j = l then
          (kronAlignedLayers C hw₂ r₁ r₂).map fun tail =>
            Layer.pair i j (fun x y => kronMat C hw₂ (a x y) (b x y)) :: tail
        else none
      | [] => none
      | .unary .. :: _ => none

/-- Construct the aligned Hadamard/Kronecker product of scheduled MBPs (`w = w₁ * w₂`). -/
@[expose] def hadamardAlignedMbp {R : Type u} {n w₁ w₂ : Nat} (C : CommRingModel R)
    (hw₂ : 0 < w₂) (M₁ : MBP R n w₁) (M₂ : MBP R n w₂) : Option (MBP R n (w₁ * w₂)) :=
  (kronAlignedLayers C hw₂ M₁.layers M₂.layers).map fun ls =>
    { u := fun k => let (a, b) := unkronIdx hw₂ k; C.mul (M₁.u a) (M₂.u b)
      layers := ls
      v := fun k => let (a, b) := unkronIdx hw₂ k; C.mul (M₁.v a) (M₂.v b) }

private theorem kronAlignedLayers_vars {R : Type u} {n w₁ w₂ : Nat} (C : CommRingModel R)
    (hw₂ : 0 < w₂) :
    (l₁ : List (Layer R n w₁)) → (l₂ : List (Layer R n w₂)) →
    (out : List (Layer R n (w₁ * w₂))) →
    kronAlignedLayers C hw₂ l₁ l₂ = some out →
      layersVars out = layersVars l₁
  | [], [], out, h => by simp [kronAlignedLayers] at h; subst h; rfl
  | [], _ :: _, _, h => by simp [kronAlignedLayers] at h
  | hd :: _, [], _, h => by unfold kronAlignedLayers at h; cases hd <;> cases h
  | .pair _ _ _ :: _, .unary _ _ :: _, _, h => by simp [kronAlignedLayers] at h
  | .pair i j _ :: r₁, .pair k l _ :: r₂, out, h => by
    simp only [kronAlignedLayers] at h
    split at h
    · obtain ⟨tail, hRec, rfl⟩ := Option.map_eq_some_iff.mp h
      exact congrArg ([i, j] ++ ·) (kronAlignedLayers_vars C hw₂ r₁ r₂ tail hRec)
    · cases h
  | .unary _ _ :: _, .pair _ _ _ :: _, _, h => by simp [kronAlignedLayers] at h
  | .unary i _ :: r₁, .unary k _ :: r₂, out, h => by
    simp only [kronAlignedLayers] at h
    split at h
    · obtain ⟨tail, hRec, rfl⟩ := Option.map_eq_some_iff.mp h
      exact congrArg (i :: ·) (kronAlignedLayers_vars C hw₂ r₁ r₂ tail hRec)
    · cases h

/-- Aligned Hadamard product preserves `IsReadOnce`. -/
theorem hadamardAlignedMbp_isReadOnce {R : Type u} {n w₁ w₂ : Nat} (C : CommRingModel R)
    (hw₂ : 0 < w₂) {M₁ : MBP R n w₁} {M₂ : MBP R n w₂} {M : MBP R n (w₁ * w₂)}
    (hRO₁ : M₁.IsReadOnce) (hHad : hadamardAlignedMbp C hw₂ M₁ M₂ = some M) :
    M.IsReadOnce := by
  unfold hadamardAlignedMbp at hHad
  cases hKron : kronAlignedLayers C hw₂ M₁.layers M₂.layers with
  | none => rw [hKron] at hHad; cases hHad
  | some ls =>
    rw [hKron] at hHad
    simp only [Option.map_some, Option.some.injEq] at hHad
    subst hHad
    unfold MBP.IsReadOnce at hRO₁ ⊢
    dsimp only
    rw [kronAlignedLayers_vars C hw₂ M₁.layers M₂.layers ls hKron]
    exact hRO₁

@[expose] def sumRange {R : Type u} (C : CommRingModel R) (f : Nat → R) : Nat → R
  | 0 => C.zero
  | n + 1 => C.add (sumRange C f n) (f n)

theorem sumRange_congr {R : Type u} (C : CommRingModel R)
    (f g : Nat → R) : (n : Nat) → (∀ i < n, f i = g i) →
      sumRange C f n = sumRange C g n
  | 0, _ => rfl
  | n + 1, hEq => by
    unfold sumRange
    rw [sumRange_congr C f g n (fun i hi => hEq i (Nat.lt_succ_of_lt hi)),
        hEq n (Nat.lt_succ_self n)]

theorem sumRange_add_split {R : Type u} (C : CommRingModel R) (f : Nat → R) (a : Nat) :
    (b : Nat) → sumRange C f (a + b) = C.add (sumRange C f a) (sumRange C (fun j => f (a + j)) b)
  | 0 => (C.add_zero (sumRange C f a)).symm
  | b + 1 => by
    change C.add (sumRange C f (a + b)) (f (a + b)) =
      C.add (sumRange C f a) (C.add (sumRange C (fun j => f (a + j)) b) (f (a + b)))
    rw [sumRange_add_split C f a b, C.add_assoc]

private theorem sumRange_succ_front {R : Type u} (C : CommRingModel R) (f : Nat → R) :
    (n : Nat) → sumRange C f (n + 1) = C.add (f 0) (sumRange C (fun j => f (j + 1)) n)
  | 0 => by
    dsimp only [sumRange]
    rw [C.zero_add, C.add_zero]
  | n + 1 => by
    change C.add (sumRange C f (n + 1)) (f (n + 1)) =
      C.add (f 0) (C.add (sumRange C (fun j => f (j + 1)) n) (f (n + 1)))
    rw [sumRange_succ_front C f n, C.add_assoc]

/-- Convert the finite sum to its flat index form for streaming kernels. -/
theorem finSum_eq_sumRange {R : Type u} (C : CommRingModel R) :
    {w : Nat} → (f : Fin w → R) →
      finSum C f = sumRange C (fun i => if hi : i < w then f ⟨i, hi⟩ else C.zero) w
  | 0, _ => rfl
  | w + 1, f => by
    unfold finSum
    rw [sumRange_succ_front C]
    simp only [Nat.zero_lt_succ, ↓reduceDIte]
    refine congrArg (C.add (headFin f)) ?_
    rw [finSum_eq_sumRange C (tailFin f)]
    apply sumRange_congr C
    intro j hj
    have hj1 : j + 1 < w + 1 := Nat.succ_lt_succ hj
    simp only [hj, hj1, ↓reduceDIte]
    rfl

private theorem finSum_kron {R : Type u} (C : CommRingModel R)
    {w₁ w₂ : Nat} (hw₂ : 0 < w₂) (f : Fin w₁ → Fin w₂ → R) :
    finSum C (fun k : Fin (w₁ * w₂) => let (a, b) := unkronIdx hw₂ k; f a b) =
      finSum C (fun a : Fin w₁ => finSum C (fun b : Fin w₂ => f a b)) := by
  rw [finSum_eq_sumRange C (fun k : Fin (w₁ * w₂) => let (a, b) := unkronIdx hw₂ k; f a b),
      finSum_eq_sumRange C (fun a : Fin w₁ => finSum C (fun b : Fin w₂ => f a b))]
  have hStep : ∀ (m : Nat) (hm : m ≤ w₁),
      sumRange C (fun i => if hi : i < w₁ * w₂ then
          let (a, b) := unkronIdx hw₂ ⟨i, hi⟩; f a b else C.zero) (m * w₂) =
      sumRange C (fun a => if ha : a < w₁ then
          finSum C (fun b : Fin w₂ => f ⟨a, ha⟩ b) else C.zero) m := by
    intro m
    induction m with
    | zero => intro _; simp [sumRange]
    | succ m' ih =>
      intro hm
      have hm' : m' ≤ w₁ := Nat.le_of_succ_le hm
      rw [Nat.succ_mul, sumRange_add_split C, ih hm']
      change C.add
        (sumRange C (fun a => if ha : a < w₁ then finSum C (fun b : Fin w₂ => f ⟨a, ha⟩ b) else C.zero) m')
        (sumRange C (fun j => if hi : m' * w₂ + j < w₁ * w₂ then
          let (a, b) := unkronIdx hw₂ ⟨m' * w₂ + j, hi⟩; f a b else C.zero) w₂) =
        C.add
          (sumRange C (fun a => if ha : a < w₁ then finSum C (fun b : Fin w₂ => f ⟨a, ha⟩ b) else C.zero) m')
          (if ha : m' < w₁ then finSum C (fun b : Fin w₂ => f ⟨m', ha⟩ b) else C.zero)
      refine congrArg (C.add _) ?_
      have hmLt : m' < w₁ := hm
      simp only [hmLt, ↓reduceDIte]
      rw [finSum_eq_sumRange C (fun b : Fin w₂ => f ⟨m', hmLt⟩ b)]
      apply sumRange_congr C
      intro j hj
      have hMulLt : m' * w₂ + j < w₁ * w₂ := by
        have h1 : m' * w₂ + j < m' * w₂ + w₂ := Nat.add_lt_add_left hj (m' * w₂)
        have h2 : m' * w₂ + w₂ ≤ w₁ * w₂ := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right w₂ hm
        exact Nat.lt_of_lt_of_le h1 h2
      simp only [hj, hMulLt, ↓reduceDIte]
      unfold unkronIdx
      dsimp only
      have hDiv : (m' * w₂ + j) / w₂ = m' := by
        rw [Nat.add_comm, Nat.add_mul_div_right j m' hw₂, Nat.div_eq_of_lt hj, Nat.zero_add]
      have hMod : (m' * w₂ + j) % w₂ = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      have hA : (⟨(m' * w₂ + j) / w₂,
          (Nat.div_lt_iff_lt_mul hw₂).mpr hMulLt⟩ : Fin w₁) = ⟨m', hm⟩ :=
        Fin.ext hDiv
      have hB : (⟨(m' * w₂ + j) % w₂, Nat.mod_lt (m' * w₂ + j) hw₂⟩ : Fin w₂) = ⟨j, hj⟩ :=
        Fin.ext hMod
      rw [hA, hB]
  exact hStep w₁ (Nat.le_refl w₁)

private theorem finSum_kron_mul {R : Type u} (C : CommRingModel R)
    {w₁ w₂ : Nat} (hw₂ : 0 < w₂) (f : Fin w₁ → R) (g : Fin w₂ → R) :
    finSum C (fun k : Fin (w₁ * w₂) => let (a, b) := unkronIdx hw₂ k; C.mul (f a) (g b)) =
      C.mul (finSum C f) (finSum C g) := by
  rw [finSum_kron C hw₂ (fun a b => C.mul (f a) (g b))]
  have hIn : (fun a : Fin w₁ => finSum C (fun b : Fin w₂ => C.mul (f a) (g b))) =
      (fun a : Fin w₁ => C.mul (finSum C g) (f a)) := by
    funext a
    rw [← mul_finSum C (f a) g, C.mul_comm]
  rw [hIn, ← mul_finSum C (finSum C g) f, C.mul_comm]

private def kronVec {R : Type u} {w₁ w₂ : Nat} (C : CommRingModel R) (hw₂ : 0 < w₂)
    (u₁ : Fin w₁ → R) (u₂ : Fin w₂ → R) : Fin (w₁ * w₂) → R :=
  fun k => let (a, b) := unkronIdx hw₂ k; C.mul (u₁ a) (u₂ b)

private theorem vecDot_kronVec {R : Type u} {w₁ w₂ : Nat} (C : CommRingModel R) (hw₂ : 0 < w₂)
    (u₁ v₁ : Fin w₁ → R) (u₂ v₂ : Fin w₂ → R) :
    vecDot C (kronVec C hw₂ u₁ u₂) (kronVec C hw₂ v₁ v₂) =
      C.mul (vecDot C u₁ v₁) (vecDot C u₂ v₂) := by
  unfold vecDot kronVec
  have hSwap :
      (fun k : Fin (w₁ * w₂) =>
        C.mul (let (a, b) := unkronIdx hw₂ k; C.mul (u₁ a) (u₂ b))
              (let (a, b) := unkronIdx hw₂ k; C.mul (v₁ a) (v₂ b))) =
      (fun k : Fin (w₁ * w₂) =>
        let (a, b) := unkronIdx hw₂ k; C.mul (C.mul (u₁ a) (v₁ a)) (C.mul (u₂ b) (v₂ b))) := by
    funext k
    exact C.mul_four_interchange _ _ _ _
  rw [hSwap]
  exact finSum_kron_mul C hw₂ (fun a => C.mul (u₁ a) (v₁ a)) (fun b => C.mul (u₂ b) (v₂ b))

private theorem vecMat_kronVec {R : Type u} {w₁ w₂ : Nat} (C : CommRingModel R) (hw₂ : 0 < w₂)
    (u₁ : Fin w₁ → R) (u₂ : Fin w₂ → R)
    (A₁ : Fin w₁ → Fin w₁ → R) (A₂ : Fin w₂ → Fin w₂ → R) :
    vecMat C (kronVec C hw₂ u₁ u₂) (kronMat C hw₂ A₁ A₂) =
      kronVec C hw₂ (vecMat C u₁ A₁) (vecMat C u₂ A₂) := by
  funext c
  unfold vecMat kronVec kronMat
  have hSwap :
      (fun r : Fin (w₁ * w₂) =>
        C.mul (let (rA, rB) := unkronIdx hw₂ r; C.mul (u₁ rA) (u₂ rB))
              (let (rA, rB) := unkronIdx hw₂ r
               let (cA, cB) := unkronIdx hw₂ c
               C.mul (A₁ rA cA) (A₂ rB cB))) =
      (fun r : Fin (w₁ * w₂) =>
        let (rA, rB) := unkronIdx hw₂ r
        C.mul (C.mul (u₁ rA) (A₁ rA (unkronIdx hw₂ c).1))
              (C.mul (u₂ rB) (A₂ rB (unkronIdx hw₂ c).2))) := by
    funext r
    exact C.mul_four_interchange _ _ _ _
  rw [hSwap]
  exact finSum_kron_mul C hw₂
    (fun rA => C.mul (u₁ rA) (A₁ rA (unkronIdx hw₂ c).1))
    (fun rB => C.mul (u₂ rB) (A₂ rB (unkronIdx hw₂ c).2))

private theorem evalLayersBool_kronAlignedLayers {R : Type u} {n w₁ w₂ : Nat}
    (C : CommRingModel R) (hw₂ : 0 < w₂) :
    (l₁ : List (Layer R n w₁)) → (l₂ : List (Layer R n w₂)) →
    (ls : List (Layer R n (w₁ * w₂))) →
    kronAlignedLayers C hw₂ l₁ l₂ = some ls →
    (u₁ : Fin w₁ → R) → (u₂ : Fin w₂ → R) → (x : Fin n → Bool) →
      evalLayersBool C (kronVec C hw₂ u₁ u₂) ls x =
        kronVec C hw₂ (evalLayersBool C u₁ l₁ x) (evalLayersBool C u₂ l₂ x)
  | [], [], ls, h, _, _, _ => by
    simp [kronAlignedLayers] at h; subst h; rfl
  | [], _ :: _, _, h, _, _, _ => by simp [kronAlignedLayers] at h
  | hd :: _, [], _, h, _, _, _ => by unfold kronAlignedLayers at h; cases hd <;> cases h
  | .pair _ _ _ :: _, .unary _ _ :: _, _, h, _, _, _ => by simp [kronAlignedLayers] at h
  | .pair i j a :: r₁, .pair k l b :: r₂, ls, h, u₁, u₂, x => by
    simp only [kronAlignedLayers] at h
    split at h
    · rename_i heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨tail, hRec, rfl⟩ := Option.map_eq_some_iff.mp h
      dsimp only [evalLayersBool]
      rw [vecMat_kronVec C hw₂ u₁ u₂ (a (x i) (x j)) (b (x i) (x j))]
      exact evalLayersBool_kronAlignedLayers C hw₂ r₁ r₂ tail hRec _ _ x
    · cases h
  | .unary _ _ :: _, .pair _ _ _ :: _, _, h, _, _, _ => by simp [kronAlignedLayers] at h
  | .unary i a :: r₁, .unary k b :: r₂, ls, h, u₁, u₂, x => by
    simp only [kronAlignedLayers] at h
    split at h
    · subst k
      obtain ⟨tail, hRec, rfl⟩ := Option.map_eq_some_iff.mp h
      dsimp only [evalLayersBool]
      rw [vecMat_kronVec C hw₂ u₁ u₂ (a (x i)) (b (x i))]
      exact evalLayersBool_kronAlignedLayers C hw₂ r₁ r₂ tail hRec _ _ x
    · cases h

/-- **Semantic Hadamard/Pointwise-Product Soundness (`hadamardAlignedMbp_evalBool_eq_mul`):**
Over any `CommRingModel R`, whenever `hadamardAlignedMbp C hw₂ M₁ M₂ = some M`, for every
Boolean input `x : Fin n → Bool`, `evalBool C M x = C.mul (evalBool C M₁ x) (evalBool C M₂ x)`. -/
theorem hadamardAlignedMbp_evalBool_eq_mul {R : Type u} {n w₁ w₂ : Nat} (C : CommRingModel R)
    (hw₂ : 0 < w₂) {M₁ : MBP R n w₁} {M₂ : MBP R n w₂} {M : MBP R n (w₁ * w₂)}
    (hHad : hadamardAlignedMbp C hw₂ M₁ M₂ = some M) (x : Fin n → Bool) :
    evalBool C M x = C.mul (evalBool C M₁ x) (evalBool C M₂ x) := by
  unfold hadamardAlignedMbp at hHad
  cases hKron : kronAlignedLayers C hw₂ M₁.layers M₂.layers with
  | none => rw [hKron] at hHad; cases hHad
  | some ls =>
    rw [hKron] at hHad
    simp only [Option.map_some, Option.some.injEq] at hHad
    subst hHad
    unfold evalBool
    dsimp only
    change vecDot C (evalLayersBool C (kronVec C hw₂ M₁.u M₂.u) ls x)
      (kronVec C hw₂ M₁.v M₂.v) = _
    rw [evalLayersBool_kronAlignedLayers C hw₂ M₁.layers M₂.layers ls hKron M₁.u M₂.u x,
        vecDot_kronVec C hw₂]

/-- The multilinear extension of `hadamardAlignedMbp` agrees with the MLE of the pointwise product table. -/
theorem hadamardAlignedMbp_mle_eq_pointwise_mul {R : Type u} {n w₁ w₂ : Nat} (C : CommRingModel R)
    (hw₂ : 0 < w₂) {M₁ : MBP R n w₁} {M₂ : MBP R n w₂} {M : MBP R n (w₁ * w₂)}
    (hHad : hadamardAlignedMbp C hw₂ M₁ M₂ = some M) (z : Fin n → R) :
    mle C (evalBool C M) z =
      mle C (fun x => C.mul (evalBool C M₁ x) (evalBool C M₂ x)) z := by
  refine congrArg (fun fn => mle C fn z) ?_
  funext x
  exact hadamardAlignedMbp_evalBool_eq_mul C hw₂ hHad x

/-- Binary-relation `mle2` of `hadamardAlignedMbp` agrees with the pointwise product table over `{0,1}^k × {0,1}^k`. -/
theorem hadamardAlignedMbp_mle2_eq_pointwise_mul {R : Type u} {k w₁ w₂ : Nat} (C : CommRingModel R)
    (hw₂ : 0 < w₂) {M₁ : MBP R (k + k) w₁} {M₂ : MBP R (k + k) w₂} {M : MBP R (k + k) (w₁ * w₂)}
    (hHad : hadamardAlignedMbp C hw₂ M₁ M₂ = some M) (r s : Fin k → R) :
    mle2 C (evalBool2 C M) r s =
      mle2 C (fun x y => C.mul (evalBool2 C M₁ x y) (evalBool2 C M₂ x y)) r s := by
  refine congrArg (fun fn => mle2 C fn r s) ?_
  funext x y
  exact hadamardAlignedMbp_evalBool_eq_mul C hw₂ hHad (packPairVec x y)

/-- Fast contraction `evalMleFast` on a read-once `hadamardAlignedMbp` computes the exact MLE of
the pointwise product table in $O(|L| \cdot (w_1 w_2)^2)$ ring operations. -/
theorem hadamardAlignedMbp_evalMleFast_eq_pointwise_mul {R : Type u} {n w₁ w₂ : Nat}
    (C : CommRingModel R) (hw₂ : 0 < w₂)
    {M₁ : MBP R n w₁} {M₂ : MBP R n w₂} {M : MBP R n (w₁ * w₂)}
    (hRO₁ : M₁.IsReadOnce) (hHad : hadamardAlignedMbp C hw₂ M₁ M₂ = some M) (z : Fin n → R) :
    evalMleFast C M z =
      mle C (fun x => C.mul (evalBool C M₁ x) (evalBool C M₂ x)) z := by
  rw [mbp_evalMleFast_eq_mle C M (hadamardAlignedMbp_isReadOnce C hw₂ hRO₁ hHad) z,
      hadamardAlignedMbp_mle_eq_pointwise_mul C hw₂ hHad z]

/-! ### 4.3 Stuttering along a common read order -/

section Stutter

variable {R : Type u} {n w₁ w₂ : Nat} (C : CommRingModel R)

/-- A skipped read leaves the entire state vector unchanged, for either arity. -/
@[expose] def stutterLayer : Layer R n w₁ → Layer R n w₂
  | .unary i _ => .unary i fun _ r c => if r = c then C.one else C.zero
  | .pair i j _ => .pair i j fun _ _ r c => if r = c then C.one else C.zero

private theorem eval_stutterLayer (a : Layer R n w₁) (rest : List (Layer R n w₂))
    (u : Fin w₂ → R) (x : Fin n → Bool) :
    evalLayersBool C u (stutterLayer C a :: rest) x = evalLayersBool C u rest x := by
  have hi : vecMat C u (fun i j => if i = j then C.one else C.zero) = u := by
    funext j
    refine Eq.trans ?_ (finSum_single_hit C j u)
    apply congrArg (finSum C)
    funext i
    by_cases h : i = j <;> simp [h, C.mul_one, C.mul_zero]
  cases a <;> simp only [stutterLayer, evalLayersBool, hi]

/-- Consume private reads first, padding the opposite program by identities. If both
heads have shared coordinates, the aligned tensor checks the complete block. In
particular flat order compatibility does not let us split a pair into two unary reads
at the same width. Each step consumes at least one of the original layers. -/
@[expose] def padSchedules (C : CommRingModel R) : Nat → List (Layer R n w₁) → List (Layer R n w₂) →
    List (Layer R n w₁) × List (Layer R n w₂)
  | 0 => fun as bs => (as, bs)
  | fuel+1 => fun as bs => match as with
    | [] => (bs.map (stutterLayer C), bs)
    | a :: ar => match bs with
      | [] => (as, as.map (stutterLayer C))
      | b :: br =>
        if !(a.vars.any fun i => memBool i (layersVars bs)) then
          let p := padSchedules C fuel ar bs
          (a :: p.1, stutterLayer C a :: p.2)
        else if !(b.vars.any fun i => memBool i (layersVars as)) then
          let p := padSchedules C fuel as br
          (stutterLayer C b :: p.1, b :: p.2)
        else
          let p := padSchedules C fuel ar br
          (a :: p.1, b :: p.2)

private theorem eval_stutterList (as : List (Layer R n w₁)) (u : Fin w₂ → R)
    (x : Fin n → Bool) :
    evalLayersBool C u (as.map (stutterLayer C)) x = u := by
  induction as with
  | nil => rfl
  | cons a ar ih => rw [List.map_cons, eval_stutterLayer, ih]

private theorem eval_cons_layer (a : Layer R n w₁) (ar : List (Layer R n w₁))
    (u : Fin w₁ → R) (x : Fin n → Bool) :
    evalLayersBool C u (a :: ar) x =
      evalLayersBool C (evalLayersBool C u [a] x) ar x := by
  cases a <;> rfl

private theorem eval_padSchedules (fuel : Nat) (as : List (Layer R n w₁))
    (bs : List (Layer R n w₂)) (x : Fin n → Bool) :
    (∀ u, evalLayersBool C u (padSchedules C fuel as bs).1 x = evalLayersBool C u as x) ∧
    (∀ u, evalLayersBool C u (padSchedules C fuel as bs).2 x = evalLayersBool C u bs x) := by
  induction fuel generalizing as bs with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    cases as with
    | nil => exact ⟨fun u => eval_stutterList C bs u x, fun _ => rfl⟩
    | cons a ar =>
      cases bs with
      | nil => exact ⟨fun _ => rfl, fun u => eval_stutterList C (a :: ar) u x⟩
      | cons b br =>
        simp only [padSchedules]
        split
        · constructor
          · intro u
            rw [eval_cons_layer, eval_cons_layer C a ar]
            exact (ih ar (b :: br)).1 _
          · intro u
            rw [eval_stutterLayer]
            exact (ih ar (b :: br)).2 _
        · split
          · constructor
            · intro u
              rw [eval_stutterLayer]
              exact (ih (a :: ar) br).1 _
            · intro u
              rw [eval_cons_layer, eval_cons_layer C b br]
              exact (ih (a :: ar) br).2 _
          · constructor
            · intro u
              rw [eval_cons_layer, eval_cons_layer C a ar]
              exact (ih ar br).1 _
            · intro u
              rw [eval_cons_layer, eval_cons_layer C b br]
              exact (ih ar br).2 _

/-- Pointwise product of read-once MBPs with matching shared blocks. Check the
merged schedule before constructing any product matrices. -/
@[expose] def hadamardStutteredMbp (hw₂ : 0 < w₂) (A : MBP R n w₁) (B : MBP R n w₂) :
    Option (MBP R n (w₁ * w₂)) :=
  if ordersCompatible (layersVars A.layers) (layersVars B.layers) then
    let p := padSchedules C (A.layers.length + B.layers.length) A.layers B.layers
    if vecNodupB (layersVars p.1) then
      hadamardAlignedMbp C hw₂ {A with layers := p.1} {B with layers := p.2}
    else none
  else none

variable (hw₂ : 0 < w₂) {A : MBP R n w₁} {B : MBP R n w₂} {M : MBP R n (w₁ * w₂)}

theorem hadamardStutteredMbp_isReadOnce
    (h : hadamardStutteredMbp C hw₂ A B = some M) : M.IsReadOnce := by
  unfold hadamardStutteredMbp at h
  split at h
  case isFalse => cases h
  dsimp only at h
  split at h
  · rename_i hRO
    exact hadamardAlignedMbp_isReadOnce C hw₂ (vecNodup_of_vecNodupB hRO) h
  · cases h

theorem hadamardStutteredMbp_evalBool_eq_mul
    (h : hadamardStutteredMbp C hw₂ A B = some M) (x : Fin n → Bool) :
    evalBool C M x = C.mul (evalBool C A x) (evalBool C B x) := by
  unfold hadamardStutteredMbp at h
  split at h
  case isFalse => cases h
  dsimp only at h
  split at h
  · have hp := eval_padSchedules C (A.layers.length + B.layers.length) A.layers B.layers x
    rw [hadamardAlignedMbp_evalBool_eq_mul C hw₂ h x]
    simp only [evalBool, hp.1, hp.2]
  · cases h

/-- Contracting the product directly computes the MLE of the pointwise product
table, even when the factors share coordinates. -/
theorem hadamardStutteredMbp_evalMleFast_eq_pointwise_mul
    (h : hadamardStutteredMbp C hw₂ A B = some M) (z : Fin n → R) :
    evalMleFast C M z =
      mle C (fun x => C.mul (evalBool C A x) (evalBool C B x)) z := by
  rw [mbp_evalMleFast_eq_mle C M (hadamardStutteredMbp_isReadOnce C hw₂ h) z]
  exact congrArg (fun f => mle C f z) (funext (hadamardStutteredMbp_evalBool_eq_mul C hw₂ h))

/-- Private unary reads on both sides, a shared two-coordinate comparison, and
a private pair after the first program has terminated. The product reads all six
coordinates once and computes the exact pointwise MLE at arbitrary points. -/
theorem hadamardStutteredMbp_witness :
    let step := prefixStepMat intRingModel
    let seed := prefixLtMbp intRingModel (fun _ : Fin 3 => true)
    let a : MBP Int 6 2 := { seed with layers := [.unary 0 (fun x => step x true), .pair 2 3 step] }
    let b : MBP Int 6 2 := { seed with layers := [.unary 1 (fun x => step x false), .pair 2 3 step, .pair 4 5 step] }
    ∃ m, hadamardStutteredMbp intRingModel (by decide : 0 < 2) a b = some m ∧
      layersVars m.layers = [0, 1, 2, 3, 4, 5] ∧ m.IsReadOnce ∧
      ∀ z, evalMleFast intRingModel m z =
        mle intRingModel (fun x => (evalBool intRingModel a x) * (evalBool intRingModel b x)) z := by
  intro step seed a b
  have ok : (hadamardStutteredMbp intRingModel (by decide : 0 < 2) a b).isSome = true := rfl
  cases h : hadamardStutteredMbp intRingModel (by decide : 0 < 2) a b with
  | none => rw [h] at ok; cases ok
  | some m =>
    refine ⟨m, rfl, ?_, hadamardStutteredMbp_isReadOnce intRingModel (by decide) h,
      hadamardStutteredMbp_evalMleFast_eq_pointwise_mul intRingModel (by decide) h⟩
    have order : (hadamardStutteredMbp intRingModel (by decide : 0 < 2) a b).map
        (fun out => layersVars out.layers) = some [0, 1, 2, 3, 4, 5] := rfl
    rw [h] at order
    exact Option.some.inj order

end Stutter

/-! ## 5. One Generic Compiled `UInt64`-Scratch `MBP` Kernel (`MbpScratchOps`, `evalCompiledMbp_eq_mle`) -/

/-- Zero-runtime scalar handle & append-only scratch-token interface (matching `WiringC.Ops`). -/
class MbpScratchOps (H : Type) (T : outParam Type) where
  zero   : H
  one    : H
  add    : H → H → H
  neg    : H → H
  mul    : H → H → H
  isZero : H → Bool
  coord  : UInt64 → H
  push   : T → H → T
  get    : T → UInt64 → H
  len    : T → UInt64

private theorem u64_sub_succ_lt {i n : UInt64} (h : i.toNat < n.toNat) :
    n.toNat - (i + 1).toNat < n.toNat - i.toNat := by
  have hSuccLe : i.toNat + 1 ≤ n.toNat := Nat.succ_le_of_lt h
  have hAddLt : i.toNat + 1 < UInt64.size := Nat.lt_of_le_of_lt hSuccLe n.toNat_lt
  have hi : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]
    change (i.toNat + 1) % UInt64.size = i.toNat + 1
    exact Nat.mod_eq_of_lt hAddLt
  rw [hi]
  have hDiff : n.toNat - (i.toNat + 1) + 1 = n.toNat - i.toNat := by
    rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt h)]
  rw [← hDiff]
  exact Nat.lt_succ_self _

/-- Tail-recursive `UInt64` loop (`lean -c` / `SBPFv3` zero-allocation loop primitive). -/
@[expose] def u64Loop {α : Type} (n : UInt64) (f : α → UInt64 → α) (i : UInt64) (acc : α) : α :=
  if h : i.toNat < n.toNat then u64Loop n f (i + 1) (f acc i) else acc
termination_by n.toNat - i.toNat
decreasing_by exact u64_sub_succ_lt h

theorem u64Loop_from {α : Type} (n : UInt64) (f : α → UInt64 → α) (i : UInt64) (acc : α) :
    u64Loop n f i acc =
      (List.range' i.toNat (n.toNat - i.toNat)).foldl (fun a k => f a (UInt64.ofNat k)) acc := by
  if h : i.toNat < n.toNat then
    rw [u64Loop]
    simp only [h, ↓reduceDIte]
    have hSuccLe : i.toNat + 1 ≤ n.toNat := Nat.succ_le_of_lt h
    have hAddLt : i.toNat + 1 < UInt64.size := Nat.lt_of_le_of_lt hSuccLe n.toNat_lt
    have hi : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]
      change (i.toNat + 1) % UInt64.size = i.toNat + 1
      exact Nat.mod_eq_of_lt hAddLt
    have hDiff : n.toNat - i.toNat = (n.toNat - (i.toNat + 1)) + 1 := by
      rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt h)]
    rw [u64Loop_from n f (i + 1) (f acc i), hi, hDiff, List.range'_succ]
    simp [UInt64.ofNat_toNat]
  else
    rw [u64Loop]
    simp only [h, ↓reduceDIte]
    have hge : n.toNat ≤ i.toNat := Nat.le_of_not_lt h
    rw [Nat.sub_eq_zero_of_le hge]
    rfl
termination_by n.toNat - i.toNat
decreasing_by exact u64_sub_succ_lt h

theorem u64Loop_eq {α : Type} (n : UInt64) (f : α → UInt64 → α) (acc : α) :
    u64Loop n f 0 acc = (List.range n.toNat).foldl (fun a k => f a (UInt64.ofNat k)) acc := by
  rw [u64Loop_from]
  simp [List.range_eq_range']

@[expose] def subH {H T : Type} [MbpScratchOps H T] (a b : H) : H :=
  MbpScratchOps.add a (MbpScratchOps.neg b)

/-- Zero-skipping field product (sound for both zero-skipping native runs and `isZero = false` recorders). -/
@[expose] def mulzH {H T : Type} [MbpScratchOps H T] (a b : H) : H :=
  if MbpScratchOps.isZero a then MbpScratchOps.zero else MbpScratchOps.mul a b

/-- Last pushed handle on the scratch arena. -/
@[expose] def topScratch (H : Type) {T : Type} [MbpScratchOps H T] (t : T) : H :=
  MbpScratchOps.get t (MbpScratchOps.len (H := H) t - 1)

/-- Constructive `0 Classical.choice` minimum on `Nat` (`0` `Std.LinearOrderPackage`). -/
@[expose] def natMin (a b : Nat) : Nat :=
  if a ≤ b then a else b

private theorem natMin_le_left (a b : Nat) : natMin a b ≤ a := by
  unfold natMin
  by_cases h : a ≤ b
  · rw [ite_pos h]; exact Nat.le_refl a
  · rw [ite_neg h]; exact Nat.le_of_not_le h

/-- Sparse deterministic `0/1` scheduled layer for the generic compiled `UInt64`-scratch evaluator. -/
inductive SparseMbpLayer (n w : Nat) where
  | unary (idx : Fin n) (d0 d1 : Fin w → Option (Fin w))
  | pair  (idx₁ idx₂ : Fin n) (d : Fin w → Bool → Bool → Option (Fin w))

namespace SparseMbpLayer

/-- Exact upper bound on field multiplications executed by one `SparseMbpLayer` in `evalCompiledMbp`. -/
@[expose] def maxFieldMuls {n w : Nat} : SparseMbpLayer n w → Nat
  | .unary _ d0 d1 =>
    (finRange w).foldl (fun acc q => acc + (if optFinEq (d0 q) (d1 q) then 0 else 1)) 0
  | .pair _ _ d =>
    1 + (finRange w).foldl (fun acc q =>
      let liveCount :=
        (if (d q false false).isSome then 1 else 0) +
        (if (d q false true).isSome then 1 else 0) +
        (if (d q true false).isSome then 1 else 0) +
        (if (d q true true).isSome then 1 else 0)
      acc + natMin 3 liveCount) 0

/-- Lower a `SparseMbpLayer n w` to its mathematical `Aurora.Proof.MBP.Layer R n w`. -/
@[expose] def toLayer {R : Type u} {n w : Nat} (C : CommRingModel R) :
    SparseMbpLayer n w → Layer R n w
  | .unary idx d0 d1 =>
    .unary idx (fun α => deltaToMat C (if α then d1 else d0))
  | .pair idx₁ idx₂ d =>
    .pair idx₁ idx₂ (fun α β => deltaToMat C (fun q => d q α β))

end SparseMbpLayer

private theorem foldl_inc_le {α : Type} (c : Nat) :
    (l : List α) → (init : Nat) → (step : α → Nat) → (∀ a ∈ l, step a ≤ c) →
      l.foldl (fun acc a => acc + step a) init ≤ init + c * l.length
  | [], init, _, _ => by
    dsimp only [List.foldl, List.length]
    rw [Nat.mul_zero, Nat.add_zero]
    exact Nat.le_refl init
  | x :: xs, init, step, hB => by
    simp only [List.foldl, List.length_cons]
    have hx : step x ≤ c := hB x (.head _)
    have ih := foldl_inc_le c xs (init + step x) step (fun a ha => hB a (.tail _ ha))
    rw [Nat.mul_succ, Nat.add_comm (c * xs.length) c, ← Nat.add_assoc]
    exact Nat.le_trans ih (Nat.add_le_add_right (Nat.add_le_add_left hx init) _)

private theorem finRange_length : (w : Nat) → (finRange w).length = w
  | 0 => rfl
  | w + 1 => by
    unfold finRange
    simp [finRange_length w]

/-- Every unary sparse `0/1` layer executes **at most `w` field multiplications** (`0` $w^2$ blowup!). -/
theorem unary_sparse_layer_muls_le_w {n w : Nat} (idx : Fin n)
    (d0 d1 : Fin w → Option (Fin w)) :
    (SparseMbpLayer.unary idx d0 d1).maxFieldMuls ≤ w := by
  dsimp only [SparseMbpLayer.maxFieldMuls]
  have hLe := foldl_inc_le 1 (finRange w) 0 (fun q => if optFinEq (d0 q) (d1 q) then 0 else 1)
    (fun q _ => by cases optFinEq (d0 q) (d1 q) <;> decide)
  rw [finRange_length w, Nat.one_mul, Nat.zero_add] at hLe
  exact hLe

/-- Every pair sparse `0/1` layer executes **at most `1 + 3w` field multiplications**
(and at most `1 + 2w` when at most 2 branches per state are active). -/
theorem pair_sparse_layer_muls_le_three_w {n w : Nat} (idx₁ idx₂ : Fin n)
    (d : Fin w → Bool → Bool → Option (Fin w)) :
    (SparseMbpLayer.pair idx₁ idx₂ d).maxFieldMuls ≤ 1 + 3 * w := by
  dsimp only [SparseMbpLayer.maxFieldMuls]
  have hLe := foldl_inc_le 3 (finRange w) 0
    (fun q => natMin 3 ((if (d q false false).isSome then 1 else 0) +
                        (if (d q false true).isSome then 1 else 0) +
                        (if (d q true false).isSome then 1 else 0) +
                        (if (d q true true).isSome then 1 else 0)))
    (fun _ _ => natMin_le_left 3 _)
  rw [finRange_length w, Nat.zero_add] at hLe
  exact Nat.add_le_add_left hLe 1

/-- Sparse `0/1` scheduled MBP program compiled into the generic `UInt64`-scratch evaluator. -/
structure SparseMbpProg (n w : Nat) where
  startState : Fin w
  layers     : List (SparseMbpLayer n w)
  acceptMask : Fin w → Bool

namespace SparseMbpProg

/-- Lower a `SparseMbpProg n w` to its mathematical `Aurora.Proof.MBP R n w`. -/
@[expose] def toMBP {R : Type u} {n w : Nat} (C : CommRingModel R)
    (P : SparseMbpProg n w) : MBP R n w where
  u      := optBasisVec C (some P.startState)
  layers := P.layers.map (SparseMbpLayer.toLayer C)
  v      := fun i => if P.acceptMask i then C.one else C.zero

end SparseMbpProg

/-- Execute one unary `0/1` layer on `UInt64` scratch in `≤ w` multiplications. -/
@[expose] def stepSparseUnary (H : Type) {T : Type} [MbpScratchOps H T] {n w : Nat}
    (t : T) (row : UInt64) (idx : Fin n) (d0 d1 : Fin w → Option (Fin w)) : T :=
  let wU := UInt64.ofNat w
  let r : H := MbpScratchOps.coord (UInt64.ofNat idx.val)
  let pRow := MbpScratchOps.len (H := H) t
  let t1 := u64Loop wU (fun t' qU =>
    if hq : qU.toNat < w then
      let q : Fin w := ⟨qU.toNat, hq⟩
      let uq : H := MbpScratchOps.get t' (row + qU)
      let p1 : H := if optFinEq (d0 q) (d1 q) then MbpScratchOps.zero else mulzH uq r
      MbpScratchOps.push t' p1
    else
      MbpScratchOps.push t' (MbpScratchOps.zero : H)) 0 t
  u64Loop wU (fun t' jU =>
    if hj : jU.toNat < w then
      let j : Fin w := ⟨jU.toNat, hj⟩
      let cellVal : H := u64Loop wU (fun (acc : H) qU =>
        if hq : qU.toNat < w then
          let q : Fin w := ⟨qU.toNat, hq⟩
          let uq : H := MbpScratchOps.get t' (row + qU)
          let pq : H := MbpScratchOps.get t' (pRow + qU)
          let contrib : H :=
            if optFinEq (d0 q) (some j) && optFinEq (d1 q) (some j) then uq
            else if optFinEq (d0 q) (some j) then subH uq pq
            else if optFinEq (d1 q) (some j) then pq
            else MbpScratchOps.zero
          MbpScratchOps.add acc contrib
        else acc) 0 (MbpScratchOps.zero : H)
      MbpScratchOps.push t' cellVal
    else
      MbpScratchOps.push t' (MbpScratchOps.zero : H)) 0 t1

/-- Execute one pair `0/1` layer on `UInt64` scratch in `≤ 1 + 3w` (or `≤ 1 + 2w`) multiplications. -/
@[expose] def stepSparsePair (H : Type) {T : Type} [MbpScratchOps H T] {n w : Nat}
    (t : T) (row : UInt64) (idx₁ idx₂ : Fin n)
    (d : Fin w → Bool → Bool → Option (Fin w)) : T :=
  let wU := UInt64.ofNat w
  let r : H := MbpScratchOps.coord (UInt64.ofNat idx₁.val)
  let s : H := MbpScratchOps.coord (UInt64.ofNat idx₂.val)
  let rs : H := MbpScratchOps.mul r s
  let w11 : H := rs
  let w10 : H := subH r rs
  let w01 : H := subH s rs
  let w00 : H := subH (subH (MbpScratchOps.one : H) r) w01
  let pRow := MbpScratchOps.len (H := H) t
  let t1 := u64Loop wU (fun t' qU =>
    if hq : qU.toNat < w then
      let q : Fin w := ⟨qU.toNat, hq⟩
      let uq : H := MbpScratchOps.get t' (row + qU)
      let allFour := (d q false false).isSome && (d q false true).isSome &&
                     (d q true false).isSome && (d q true true).isSome
      let (p00, p01, p10, p11) : H × H × H × H :=
        if allFour then
          let b01 := mulzH uq w01
          let b10 := mulzH uq w10
          let b11 := mulzH uq w11
          let b00 := subH (subH (subH uq b01) b10) b11
          (b00, b01, b10, b11)
        else
          (if (d q false false).isSome then mulzH uq w00 else MbpScratchOps.zero,
           if (d q false true).isSome  then mulzH uq w01 else MbpScratchOps.zero,
           if (d q true false).isSome  then mulzH uq w10 else MbpScratchOps.zero,
           if (d q true true).isSome   then mulzH uq w11 else MbpScratchOps.zero)
      let t'' := MbpScratchOps.push t' p00
      let t'' := MbpScratchOps.push t'' p01
      let t'' := MbpScratchOps.push t'' p10
      MbpScratchOps.push t'' p11
    else
      let z : H := MbpScratchOps.zero
      MbpScratchOps.push (MbpScratchOps.push (MbpScratchOps.push (MbpScratchOps.push t' z) z) z) z) 0 t
  u64Loop wU (fun t' jU =>
    if hj : jU.toNat < w then
      let j : Fin w := ⟨jU.toNat, hj⟩
      let cellVal : H := u64Loop wU (fun (acc : H) qU =>
        if hq : qU.toNat < w then
          let q : Fin w := ⟨qU.toNat, hq⟩
          let base := pRow + 4 * qU
          let c00 : H := if optFinEq (d q false false) (some j) then MbpScratchOps.get t' base else MbpScratchOps.zero
          let c01 : H := if optFinEq (d q false true)  (some j) then MbpScratchOps.get t' (base + 1) else MbpScratchOps.zero
          let c10 : H := if optFinEq (d q true false)  (some j) then MbpScratchOps.get t' (base + 2) else MbpScratchOps.zero
          let c11 : H := if optFinEq (d q true true)   (some j) then MbpScratchOps.get t' (base + 3) else MbpScratchOps.zero
          MbpScratchOps.add acc
            (MbpScratchOps.add (MbpScratchOps.add c00 c01) (MbpScratchOps.add c10 c11))
        else acc) 0 (MbpScratchOps.zero : H)
      MbpScratchOps.push t' cellVal
    else
      MbpScratchOps.push t' (MbpScratchOps.zero : H)) 0 t1

/-- Run a list of `SparseMbpLayer n w` layers over the `UInt64` scratch arena. -/
@[expose] def runSparseLayers (H : Type) {T : Type} [MbpScratchOps H T] {n w : Nat}
    (t : T) : List (SparseMbpLayer n w) → T
  | [] => t
  | l :: ls =>
    let row := MbpScratchOps.len (H := H) t - UInt64.ofNat w
    let tNext :=
      match l with
      | .unary idx d0 d1 => stepSparseUnary H t row idx d0 d1
      | .pair idx₁ idx₂ d => stepSparsePair H t row idx₁ idx₂ d
    runSparseLayers H tNext ls

/-- **One Generic Compiled `UInt64`-Scratch `MBP` Kernel (`evalCompiledMbp`):**
Pushes the initial `e_{startState}` row, runs all scheduled unary/pair layers in `UInt64` loops,
and pushes the final dot product against `acceptMask` at `topScratch`. -/
@[expose] def evalCompiledMbp (H : Type) {T : Type} [MbpScratchOps H T] {n w : Nat}
    (P : SparseMbpProg n w) (t : T) : T :=
  let wU := UInt64.ofNat w
  let t0 := u64Loop wU (fun t' qU =>
    MbpScratchOps.push t'
      (if Nat.beq qU.toNat P.startState.val then (MbpScratchOps.one : H) else (MbpScratchOps.zero : H))) 0 t
  let tEnd := runSparseLayers H t0 P.layers
  let finalRow := MbpScratchOps.len (H := H) tEnd - wU
  let total : H := u64Loop wU (fun (acc : H) qU =>
    if hq : qU.toNat < w then
      if P.acceptMask ⟨qU.toNat, hq⟩ then
        MbpScratchOps.add acc (MbpScratchOps.get tEnd (finalRow + qU))
      else acc
    else acc) 0 (MbpScratchOps.zero : H)
  MbpScratchOps.push tEnd total

/-! ### 5.1 Pure-Model Instance & One-Time Soundness Proof (`evalCompiledMbp_eq_mle`) -/

/-- Pure evaluation environment for `MbpScratchOps` over any `CommRingModel F` (`0 Classical.choice`). -/
structure ScratchModelEnv (F : Type u) (n : Nat) (C : CommRingModel F) where
  point  : Fin n → F
  isZ    : F → Bool
  isZ_ok : ∀ v : F, isZ v = true → v = C.zero

/-- Wrapper type equipping `F` with `MbpScratchOps` against an append-only `List F` scratch arena. -/
structure ModelHandle {F : Type u} {n : Nat} {C : CommRingModel F}
    (_env : ScratchModelEnv F n C) where
  val : F

/-- Constructive `0 Classical.choice` total list lookup (`0` `List.getD` / `getElem?` classical leak). -/
@[expose] def listGetD {α : Type} : List α → Nat → α → α
  | [] => fun _ d => d
  | x :: xs => fun i d => match i with
    | 0 => x
    | j + 1 => listGetD xs j d

@[simp] private theorem listGetD_cons_zero {α : Type} (x : α) (xs : List α) (d : α) :
    listGetD (x :: xs) 0 d = x := rfl

@[simp] private theorem listGetD_cons_succ {α : Type} (x : α) (xs : List α) (j : Nat) (d : α) :
    listGetD (x :: xs) (j + 1) d = listGetD xs j d := rfl

instance instMbpScratchModel {F : Type} {n : Nat} {C : CommRingModel F}
    (env : ScratchModelEnv F n C) : MbpScratchOps (ModelHandle env) (List F) where
  zero     := ⟨C.zero⟩
  one      := ⟨C.one⟩
  add a b  := ⟨C.add a.val b.val⟩
  neg a    := ⟨C.neg a.val⟩
  mul a b  := ⟨C.mul a.val b.val⟩
  isZero a := env.isZ a.val
  coord i  := ⟨if hi : i.toNat < n then env.point ⟨i.toNat, hi⟩ else C.zero⟩
  push t a := t ++ [a.val]
  get t i  := ⟨listGetD t i.toNat C.zero⟩
  len t    := UInt64.ofNat t.length

@[simp] private theorem modelHandle_ite_val {F : Type} {n : Nat} {C : CommRingModel F}
    {env : ScratchModelEnv F n C} (p : Prop) [Decidable p] (a b : ModelHandle env) :
    (if p then a else b).val = if p then a.val else b.val := by
  by_cases hp : p
  · rw [ite_pos hp, ite_pos hp]
  · rw [ite_neg hp, ite_neg hp]

private theorem mulzH_model_val {F : Type} {n : Nat} {C : CommRingModel F}
    (env : ScratchModelEnv F n C) (a b : ModelHandle env) :
    (mulzH (T := List F) a b).val = C.mul a.val b.val := by
  unfold mulzH
  dsimp only [MbpScratchOps.isZero, MbpScratchOps.zero, MbpScratchOps.mul, instMbpScratchModel]
  by_cases hZ : env.isZ a.val = true
  · rw [ite_pos hZ, env.isZ_ok a.val hZ, C.zero_mul]
  · rw [ite_neg hZ]

/-- The 1-multiplication 4-weight bilinear identity over ANY `CommRingModel F`! -/
theorem bilinear_four_weights_one_mul {F : Type u} (C : CommRingModel F) (r s : F) :
    let rs := C.mul r s
    let w11 := rs
    let w10 := C.add r (C.neg rs)
    let w01 := C.add s (C.neg rs)
    let w00 := C.add (C.add C.one (C.neg r)) (C.neg w01)
    w00 = C.mul (C.eq1 r false) (C.eq1 s false) ∧
    w01 = C.mul (C.eq1 r false) (C.eq1 s true) ∧
    w10 = C.mul (C.eq1 r true) (C.eq1 s false) ∧
    w11 = C.mul (C.eq1 r true) (C.eq1 s true) ∧
    C.add (C.add w00 w01) (C.add w10 w11) = C.one := by
  dsimp only [CommRingModel.eq1]
  have hNegMulL : ∀ a b : F, C.mul (C.neg a) b = C.neg (C.mul a b) := by
    intro a b
    have h0 : C.add (C.mul (C.neg a) b) (C.mul a b) = C.zero := by
      rw [← C.right_distrib, C.add_left_neg, C.zero_mul]
    calc C.mul (C.neg a) b
       = C.add (C.mul (C.neg a) b) (C.add (C.mul a b) (C.neg (C.mul a b))) := by
          rw [C.add_right_neg, C.add_zero]
     _ = C.neg (C.mul a b) := by
          rw [← C.add_assoc, h0, C.zero_add]
  have hNegMulR : ∀ a b : F, C.mul a (C.neg b) = C.neg (C.mul a b) := by
    intro a b
    rw [C.mul_comm a (C.neg b), hNegMulL, C.mul_comm b a]
  have hw10 : C.add r (C.neg (C.mul r s)) = C.mul r (C.add C.one (C.neg s)) := by
    rw [C.left_distrib, C.mul_one, hNegMulR]
  have hw01 : C.add s (C.neg (C.mul r s)) = C.mul (C.add C.one (C.neg r)) s := by
    rw [C.right_distrib, C.one_mul, hNegMulL]
  have hw00 : C.add (C.add C.one (C.neg r)) (C.neg (C.add s (C.neg (C.mul r s)))) =
      C.mul (C.add C.one (C.neg r)) (C.add C.one (C.neg s)) := by
    rw [hw01, C.left_distrib, C.mul_one, hNegMulR]
  refine ⟨hw00, hw01, hw10, rfl, ?_⟩
  rw [hw00, hw01, hw10,
      ← C.left_distrib (C.add C.one (C.neg r)),
      ← C.left_distrib r]
  have hSumS : C.add (C.add C.one (C.neg s)) s = C.one := by
    rw [C.add_assoc, C.add_left_neg, C.add_zero]
  rw [hSumS, C.mul_one, C.mul_one, C.add_assoc, C.add_left_neg, C.add_zero]

private theorem lt_u64_size_of_lt_62 {a : Nat} (h : a < 2 ^ 62) : a < UInt64.size :=
  Nat.lt_trans h (by decide : 2 ^ 62 < UInt64.size)

private theorem u64_ofNat_lt_62 {a : Nat} (h : a < 2 ^ 62) : (UInt64.ofNat a).toNat = a :=
  UInt64.toNat_ofNat_of_lt' (lt_u64_size_of_lt_62 h)

private theorem u64_sub_no_wrap_62 {a b : Nat} (haLt : a < 2 ^ 62) (hLe : b ≤ a) :
    (UInt64.ofNat a - UInt64.ofNat b).toNat = a - b := by
  have haSize : a < UInt64.size := lt_u64_size_of_lt_62 haLt
  have hbSize : b < UInt64.size := Nat.lt_of_le_of_lt hLe haSize
  have ha : (UInt64.ofNat a).toNat = a := u64_ofNat_lt_62 haLt
  have hb : (UInt64.ofNat b).toNat = b := u64_ofNat_lt_62 (Nat.lt_of_le_of_lt hLe haLt)
  change ((UInt64.size - (UInt64.ofNat b).toNat) + (UInt64.ofNat a).toNat) % UInt64.size = a - b
  rw [ha, hb]
  have hRearr : (UInt64.size - b) + a = (a - b) + 1 * UInt64.size := by
    calc (UInt64.size - b) + a
       = (UInt64.size - b) + (b + (a - b)) :=
          congrArg ((UInt64.size - b) + ·) (Nat.add_sub_of_le hLe).symm
     _ = ((UInt64.size - b) + b) + (a - b) := (Nat.add_assoc _ _ _).symm
     _ = UInt64.size + (a - b) := by rw [Nat.sub_add_cancel (Nat.le_of_lt hbSize)]
     _ = (a - b) + 1 * UInt64.size := by rw [Nat.one_mul, Nat.add_comm]
  rw [hRearr, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le a b) haSize)

private theorem u64Loop_push_list {F : Type} (w : Nat) (hw : w < 2 ^ 62)
    (g : Nat → F) (t : List F) :
    u64Loop (UInt64.ofNat w) (fun (t' : List F) qU => t' ++ [g qU.toNat]) 0 t =
      t ++ (List.range w).map g := by
  rw [u64Loop_eq, u64_ofNat_lt_62 hw]
  have hFold : ∀ (m : Nat), m ≤ w →
      (List.range m).foldl (fun (t' : List F) k => t' ++ [g (UInt64.ofNat k).toNat]) t =
        t ++ (List.range m).map g := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hmLtW : m < w := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
      rw [List.range_succ, List.foldl_append, ih (Nat.le_of_lt hmLtW)]
      have hk : (UInt64.ofNat m).toNat = m := u64_ofNat_lt_62 (Nat.lt_trans hmLtW hw)
      simp only [List.foldl_cons, List.foldl_nil, hk, List.map_append, List.map_cons,
        List.map_nil, List.append_assoc]
  exact hFold w (Nat.le_refl w)

private theorem foldl_range_eq_finSum {F : Type} (C : CommRingModel F) :
    {w : Nat} → (hw : w < 2 ^ 62) → (f : Fin w → F) →
      (List.range w).foldl
        (fun (acc : F) k =>
          if hk : (UInt64.ofNat k).toNat < w then
            C.add acc (f ⟨(UInt64.ofNat k).toNat, hk⟩)
          else acc)
        C.zero =
      finSum C f
  | 0, _, _ => rfl
  | w + 1, hw, f => by
    unfold finSum headFin tailFin
    have hSplit : List.range (w + 1) = 0 :: (List.range w).map Nat.succ := List.range_succ_eq_map
    rw [hSplit]
    simp only [List.foldl_cons, List.foldl_map]
    have h0 : (UInt64.ofNat 0).toNat = 0 := rfl
    simp only [h0, Nat.zero_lt_succ, ↓reduceDIte, C.zero_add]
    have hShift : ∀ (l : List Nat) (acc : F),
        (∀ k ∈ l, k < w) →
        l.foldl (fun (a : F) k =>
          if hk : (UInt64.ofNat (Nat.succ k)).toNat < w + 1 then
            C.add a (f ⟨(UInt64.ofNat (Nat.succ k)).toNat, hk⟩)
          else a) acc =
        C.add acc (l.foldl (fun (a : F) k =>
          if hk : (UInt64.ofNat k).toNat < w then
            C.add a (f ⟨(UInt64.ofNat k).toNat + 1, Nat.succ_lt_succ hk⟩)
          else a) C.zero) := by
      intro l
      induction l with
      | nil => intro acc _; simp [C.add_zero]
      | cons x xs ih =>
        intro acc hIn
        have hxW : x < w := hIn x (.head _)
        have hx1 : (UInt64.ofNat (Nat.succ x)).toNat = x + 1 :=
          u64_ofNat_lt_62 (Nat.lt_trans (Nat.succ_lt_succ hxW) hw)
        have hx0 : (UInt64.ofNat x).toNat = x :=
          u64_ofNat_lt_62 (Nat.lt_trans (Nat.lt_succ_of_lt hxW) hw)
        simp only [List.foldl_cons, hx1, hx0, Nat.succ_lt_succ hxW, hxW, ↓reduceDIte]
        have hTailIn : ∀ k ∈ xs, k < w := fun k hk => hIn k (.tail _ hk)
        have ih1 := ih (C.add acc (f ⟨x + 1, Nat.succ_lt_succ hxW⟩)) hTailIn
        have hShift0 : ∀ (m : List Nat) (base : F),
            m.foldl (fun (a : F) k =>
              if hk : (UInt64.ofNat k).toNat < w then
                C.add a (f ⟨(UInt64.ofNat k).toNat + 1, Nat.succ_lt_succ hk⟩)
              else a) base =
            C.add base (m.foldl (fun (a : F) k =>
              if hk : (UInt64.ofNat k).toNat < w then
                C.add a (f ⟨(UInt64.ofNat k).toNat + 1, Nat.succ_lt_succ hk⟩)
              else a) C.zero) := by
          intro m
          induction m with
          | nil => intro base; simp [C.add_zero]
          | cons y ys ihy =>
            intro base
            simp only [List.foldl_cons]
            by_cases hy : (UInt64.ofNat y).toNat < w
            · simp only [hy, ↓reduceDIte]
              rw [ihy (C.add base _), ihy (C.add C.zero _), C.zero_add, C.add_assoc]
            · simp only [hy, ↓reduceDIte]
              exact ihy base
        rw [ih1, hShift0 xs (C.add C.zero (f ⟨x + 1, Nat.succ_lt_succ hxW⟩)),
            C.zero_add, C.add_assoc]
    rw [hShift (List.range w) (f ⟨0, Nat.zero_lt_succ w⟩) (fun k hk => List.mem_range.mp hk),
        foldl_range_eq_finSum C (Nat.lt_trans (Nat.lt_succ_self w) hw)
          (fun j : Fin w => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)]

/-- Active row predicate: the last `w` entries of `t` equal `u : Fin w → F`. -/
@[expose] def TailRowIs {F : Type} {w : Nat} (C : CommRingModel F)
    (t : List F) (u : Fin w → F) : Prop :=
  w ≤ t.length ∧ ∀ q : Fin w, listGetD t ((t.length - w) + q.val) C.zero = u q

/-- Closed concrete witness establishing `TailRowIs` on a 2-element integer scratch tape. -/
theorem tailRowIs_witness :
    TailRowIs intRingModel [1, 2] (fun q : Fin 2 => if q.val = 0 then (1 : Int) else 2) := by
  refine ⟨by decide, fun q => ?_⟩
  match q with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

private theorem getD_append_prefix {F : Type} (z : F) :
    (a b : List F) → {idx : Nat} → idx < a.length →
      listGetD (a ++ b) idx z = listGetD a idx z
  | [], _, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, b, _ + 1, h => getD_append_prefix z xs b (Nat.lt_of_succ_lt_succ h)

private theorem getD_append_suffix {F : Type} (z : F) :
    (a b : List F) → (idx : Nat) →
      listGetD (a ++ b) (a.length + idx) z = listGetD b idx z
  | [], b, idx => by
    rw [List.nil_append, List.length_nil, Nat.zero_add]
  | _ :: xs, b, idx => by
    dsimp only [List.cons_append, List.length_cons]
    rw [Nat.succ_add]
    exact getD_append_suffix z xs b idx

private theorem listGetD_map_range {F : Type} (z : F) (f : Nat → F) :
    (w idx : Nat) → idx < w → listGetD ((List.range w).map f) idx z = f idx
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | w + 1, idx, h => by
    rw [List.range_succ, List.map_append]
    have hLen : ((List.range w).map f).length = w := by
      rw [List.length_map, List.length_range]
    if hLt : idx < w then
      have hIdxLen : idx < ((List.range w).map f).length := by rw [hLen]; exact hLt
      rw [getD_append_prefix z _ _ hIdxLen]
      exact listGetD_map_range z f w idx hLt
    else
      have hEq : idx = w := Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.le_of_not_lt hLt)
      subst hEq
      have hIdxEq : idx = ((List.range idx).map f).length + 0 := by
        rw [hLen, Nat.add_zero]
      conv => lhs; arg 2; rw [hIdxEq]
      rw [getD_append_suffix z ((List.range idx).map f) (List.map f [idx]) 0]
      rfl

private theorem stepSparseUnary_preserves_row {F : Type} {n w : Nat} {C : CommRingModel F}
    (env : ScratchModelEnv F n C) (hn : n < 2 ^ 60) (hw : w < 2 ^ 30)
    (t : List F) (htLen : t.length + 2 * w < 2 ^ 62)
    (u : Fin w → F) (hRow : TailRowIs C t u)
    (idx : Fin n) (d0 d1 : Fin w → Option (Fin w)) :
    let rowU := UInt64.ofNat t.length - UInt64.ofNat w
    let tOut := stepSparseUnary (ModelHandle env) t rowU idx d0 d1
    tOut.length = t.length + 2 * w ∧
    TailRowIs C tOut
      (vecMat C u (interpUnaryMat C (fun α => deltaToMat C (if α then d1 else d0)) (env.point idx))) := by
  dsimp only [stepSparseUnary, MbpScratchOps.zero, MbpScratchOps.one, MbpScratchOps.add,
    MbpScratchOps.neg, MbpScratchOps.mul, MbpScratchOps.isZero, MbpScratchOps.coord,
    MbpScratchOps.push, MbpScratchOps.get, MbpScratchOps.len, instMbpScratchModel]
  have hw62 : w < 2 ^ 62 := Nat.lt_trans hw (by decide)
  have ht62 : t.length < 2 ^ 62 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) htLen
  have hwU : (UInt64.ofNat w).toNat = w := u64_ofNat_lt_62 hw62
  have hRowNat : (UInt64.ofNat t.length - UInt64.ofNat w).toNat = t.length - w :=
    u64_sub_no_wrap_62 ht62 hRow.1
  have hIdxNat : (UInt64.ofNat idx.val).toNat = idx.val :=
    u64_ofNat_lt_62 (Nat.lt_trans idx.isLt (Nat.lt_trans hn (by decide)))
  let r := env.point idx
  let pVal : Nat → F := fun qNat =>
    if hq : qNat < w then
      let q : Fin w := ⟨qNat, hq⟩
      if optFinEq (d0 q) (d1 q) then C.zero else C.mul (u q) r
    else C.zero
  let t1Expected := t ++ (List.range w).map pVal
  have ht1Eq :
      u64Loop (UInt64.ofNat w) (fun (t' : List F) qU =>
        if hq : qU.toNat < w then
          let q : Fin w := ⟨qU.toNat, hq⟩
          let uq : ModelHandle env := ⟨listGetD t' (UInt64.ofNat t.length - UInt64.ofNat w + qU).toNat C.zero⟩
          let p1 : ModelHandle env :=
            if optFinEq (d0 q) (d1 q) then ⟨C.zero⟩
            else mulzH (T := List F) uq
              ⟨if hi : (UInt64.ofNat idx.val).toNat < n then env.point ⟨(UInt64.ofNat idx.val).toNat, hi⟩ else C.zero⟩
          t' ++ [p1.val]
        else t' ++ [C.zero]) 0 t = t1Expected := by
    rw [u64Loop_eq, hwU]
    have hFold : ∀ m : Nat, m ≤ w →
        (List.range m).foldl (fun (t' : List F) k =>
          if hq : (UInt64.ofNat k).toNat < w then
            let q : Fin w := ⟨(UInt64.ofNat k).toNat, hq⟩
            let uq : ModelHandle env := ⟨listGetD t' (UInt64.ofNat t.length - UInt64.ofNat w + UInt64.ofNat k).toNat C.zero⟩
            let p1 : ModelHandle env :=
              if optFinEq (d0 q) (d1 q) then ⟨C.zero⟩
              else mulzH (T := List F) uq
                ⟨if hi : (UInt64.ofNat idx.val).toNat < n then env.point ⟨(UInt64.ofNat idx.val).toNat, hi⟩ else C.zero⟩
            t' ++ [p1.val]
          else t' ++ [C.zero]) t = t ++ (List.range m).map pVal := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hmLt : m < w := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
        rw [List.range_succ, List.foldl_append, ih (Nat.le_of_lt hmLt)]
        have hmNat : (UInt64.ofNat m).toNat = m := u64_ofNat_lt_62 (Nat.lt_trans hmLt hw62)
        simp only [List.foldl_cons, List.foldl_nil, hmNat, hmLt, ↓reduceDIte]
        have hSubAddLt : (t.length - w) + m < t.length := by
          have h1 : (t.length - w) + m < (t.length - w) + w := Nat.add_lt_add_left hmLt _
          rwa [Nat.sub_add_cancel hRow.1] at h1
        have hOff : (UInt64.ofNat t.length - UInt64.ofNat w + UInt64.ofNat m).toNat = (t.length - w) + m := by
          rw [UInt64.toNat_add, hRowNat, hmNat]
          exact Nat.mod_eq_of_lt (lt_u64_size_of_lt_62 (Nat.lt_trans hSubAddLt ht62))
        have hGetU : listGetD (t ++ (List.range m).map pVal) ((t.length - w) + m) C.zero = u ⟨m, hmLt⟩ := by
          rw [getD_append_prefix C.zero t _ hSubAddLt]
          exact hRow.2 ⟨m, hmLt⟩
        rw [hOff, hGetU]
        have hCoordEq :
            (if hi : (UInt64.ofNat idx.val).toNat < n then env.point ⟨(UInt64.ofNat idx.val).toNat, hi⟩ else C.zero) = r := by
          simp [hIdxNat, idx.isLt, r]
        rw [hCoordEq]
        dsimp only [pVal]
        simp only [hmLt, ↓reduceDIte, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
        congr 2
        by_cases hSame : optFinEq (d0 ⟨m, hmLt⟩) (d1 ⟨m, hmLt⟩) = true
        · simp [hSame]
        · simp [hSame, mulzH_model_val]
    exact hFold w (Nat.le_refl w)
  rw [ht1Eq]
  let nextVal : Nat → F := fun jNat =>
    if hj : jNat < w then
      vecMat C u (interpUnaryMat C (fun α => deltaToMat C (if α then d1 else d0)) r) ⟨jNat, hj⟩
    else C.zero
  have ht2Eq :
      u64Loop (UInt64.ofNat w) (fun (t' : List F) jU =>
        if hj : jU.toNat < w then
          let j : Fin w := ⟨jU.toNat, hj⟩
          let cellVal := u64Loop (UInt64.ofNat w) (fun (acc : ModelHandle env) qU =>
            if hq : qU.toNat < w then
              let q : Fin w := ⟨qU.toNat, hq⟩
              let uq : ModelHandle env := ⟨listGetD t' (UInt64.ofNat t.length - UInt64.ofNat w + qU).toNat C.zero⟩
              let pq : ModelHandle env := ⟨listGetD t' (UInt64.ofNat t.length + qU).toNat C.zero⟩
              let contrib : ModelHandle env :=
                if optFinEq (d0 q) (some j) && optFinEq (d1 q) (some j) then uq
                else if optFinEq (d0 q) (some j) then subH (T := List F) uq pq
                else if optFinEq (d1 q) (some j) then pq
                else ⟨C.zero⟩
              ⟨C.add acc.val contrib.val⟩
            else acc) 0 ⟨C.zero⟩
          t' ++ [cellVal.val]
        else t' ++ [C.zero]) 0 t1Expected = t1Expected ++ (List.range w).map nextVal := by
    rw [u64Loop_eq, hwU]
    have hFold2 : ∀ m : Nat, m ≤ w →
        (List.range m).foldl (fun (t' : List F) k =>
          if hj : (UInt64.ofNat k).toNat < w then
            let j : Fin w := ⟨(UInt64.ofNat k).toNat, hj⟩
            let cellVal := u64Loop (UInt64.ofNat w) (fun (acc : ModelHandle env) qU =>
              if hq : qU.toNat < w then
                let q : Fin w := ⟨qU.toNat, hq⟩
                let uq : ModelHandle env := ⟨listGetD t' (UInt64.ofNat t.length - UInt64.ofNat w + qU).toNat C.zero⟩
                let pq : ModelHandle env := ⟨listGetD t' (UInt64.ofNat t.length + qU).toNat C.zero⟩
                let contrib : ModelHandle env :=
                  if optFinEq (d0 q) (some j) && optFinEq (d1 q) (some j) then uq
                  else if optFinEq (d0 q) (some j) then subH (T := List F) uq pq
                  else if optFinEq (d1 q) (some j) then pq
                  else ⟨C.zero⟩
                ⟨C.add acc.val contrib.val⟩
              else acc) 0 ⟨C.zero⟩
            t' ++ [cellVal.val]
          else t' ++ [C.zero]) t1Expected = t1Expected ++ (List.range m).map nextVal := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hmLt : m < w := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
        rw [List.range_succ, List.foldl_append, ih (Nat.le_of_lt hmLt)]
        have hmNat : (UInt64.ofNat m).toNat = m := u64_ofNat_lt_62 (Nat.lt_trans hmLt hw62)
        simp only [List.foldl_cons, List.foldl_nil, hmNat, hmLt, ↓reduceDIte,
          List.map_append, List.map_cons, List.map_nil, List.append_assoc]
        congr 2
        let j : Fin w := ⟨m, hmLt⟩
        dsimp only [nextVal]
        simp only [hmLt, ↓reduceDIte]
        rw [u64Loop_eq, hwU]
        let curList := t1Expected ++ (List.range m).map nextVal
        have hValFold : ∀ (l : List Nat) (acc : ModelHandle env),
            (l.foldl (fun (a : ModelHandle env) qk =>
              if hq : (UInt64.ofNat qk).toNat < w then
                let q : Fin w := ⟨(UInt64.ofNat qk).toNat, hq⟩
                let uq : ModelHandle env := ⟨listGetD curList (UInt64.ofNat t.length - UInt64.ofNat w + UInt64.ofNat qk).toNat C.zero⟩
                let pq : ModelHandle env := ⟨listGetD curList (UInt64.ofNat t.length + UInt64.ofNat qk).toNat C.zero⟩
                let contrib : ModelHandle env :=
                  if optFinEq (d0 q) (some j) && optFinEq (d1 q) (some j) then uq
                  else if optFinEq (d0 q) (some j) then subH (T := List F) uq pq
                  else if optFinEq (d1 q) (some j) then pq
                  else ⟨C.zero⟩
                ⟨C.add a.val contrib.val⟩
              else a) acc).val =
            l.foldl (fun (a : F) qk =>
              if hq : (UInt64.ofNat qk).toNat < w then
                let q : Fin w := ⟨(UInt64.ofNat qk).toNat, hq⟩
                C.add a (C.mul (u q) (interpUnaryMat C (fun α => deltaToMat C (if α then d1 else d0)) r q j))
              else a) acc.val := by
          intro l
          induction l with
          | nil => intro acc; rfl
          | cons qk qs ihq =>
            intro acc
            simp only [List.foldl_cons]
            by_cases hq : (UInt64.ofNat qk).toNat < w
            · simp only [hq, ↓reduceDIte]
              rw [ihq]
              dsimp only
              refine congrArg (fun x => List.foldl _ (C.add acc.val x) qs) ?_
              let q : Fin w := ⟨(UInt64.ofNat qk).toNat, hq⟩
              have hqkEq : q.val = (UInt64.ofNat qk).toNat := rfl
              have hSubAddLt : (t.length - w) + q.val < t.length := by
                have h1 : (t.length - w) + q.val < (t.length - w) + w := Nat.add_lt_add_left q.isLt _
                rwa [Nat.sub_add_cancel hRow.1] at h1
              have hAddLt62 : t.length + q.val < 2 ^ 62 := by
                have h2w : q.val < 2 * w := Nat.lt_of_lt_of_le q.isLt (Nat.le_mul_of_pos_left w (by decide))
                exact Nat.lt_trans (Nat.add_lt_add_left h2w t.length) htLen
              have hOffU : (UInt64.ofNat t.length - UInt64.ofNat w + UInt64.ofNat qk).toNat = (t.length - w) + q.val := by
                rw [UInt64.toNat_add, hRowNat, ← hqkEq]
                exact Nat.mod_eq_of_lt (lt_u64_size_of_lt_62 (Nat.lt_trans hSubAddLt ht62))
              have hOffP : (UInt64.ofNat t.length + UInt64.ofNat qk).toNat = t.length + q.val := by
                rw [UInt64.toNat_add, u64_ofNat_lt_62 ht62, ← hqkEq]
                exact Nat.mod_eq_of_lt (lt_u64_size_of_lt_62 hAddLt62)
              have hReadU : listGetD curList ((t.length - w) + q.val) C.zero = u q := by
                dsimp only [curList, t1Expected]
                rw [List.append_assoc, getD_append_prefix C.zero t _ hSubAddLt]
                exact hRow.2 q
              have hReadP : listGetD curList (t.length + q.val) C.zero = pVal q.val := by
                dsimp only [curList, t1Expected]
                have hLenRange : q.val < ((List.range w).map pVal).length := by
                  rw [List.length_map, List.length_range]; exact q.isLt
                rw [List.append_assoc, getD_append_suffix C.zero t _,
                    getD_append_prefix C.zero ((List.range w).map pVal) _ hLenRange,
                    listGetD_map_range C.zero pVal w q.val q.isLt]
              rw [hOffU, hOffP, hReadU, hReadP]
              dsimp only [pVal, subH, MbpScratchOps.add, MbpScratchOps.neg, instMbpScratchModel,
                interpUnaryMat, deltaToMat, CommRingModel.eq1]
              simp only [q.isLt, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, modelHandle_ite_val]
              dsimp only [q]
              by_cases h0 : d0 ⟨(UInt64.ofNat qk).toNat, hq⟩ = some j <;>
                by_cases h1 : d1 ⟨(UInt64.ofNat qk).toNat, hq⟩ = some j
              · have hSame : optFinEq (d0 ⟨(UInt64.ofNat qk).toNat, hq⟩) (d1 ⟨(UInt64.ofNat qk).toNat, hq⟩) = true :=
                  optFin_beq_of_eq (h0.trans h1.symm)
                have hB0 : optFinEq (d0 ⟨(UInt64.ofNat qk).toNat, hq⟩) (some j) = true := optFin_beq_of_eq h0
                have hB1 : optFinEq (d1 ⟨(UInt64.ofNat qk).toNat, hq⟩) (some j) = true := optFin_beq_of_eq h1
                rw [hB0, hB1, hSame, ite_pos h0, ite_pos h1]
                simp only [Bool.and_self, ↓reduceIte, C.mul_one]
                rw [C.add_assoc, C.add_left_neg, C.add_zero, C.mul_one]
              · have hDiff : optFinEq (d0 ⟨(UInt64.ofNat qk).toNat, hq⟩) (d1 ⟨(UInt64.ofNat qk).toNat, hq⟩) = false :=
                  optFin_beq_of_ne (fun he => h1 (he.symm.trans h0))
                have hB0 : optFinEq (d0 ⟨(UInt64.ofNat qk).toNat, hq⟩) (some j) = true := optFin_beq_of_eq h0
                have hB1 : optFinEq (d1 ⟨(UInt64.ofNat qk).toNat, hq⟩) (some j) = false := optFin_beq_of_ne h1
                rw [hB0, hB1, hDiff, ite_pos h0, ite_neg h1]
                simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                  C.mul_one, C.mul_zero, C.add_zero]
                have hNegR : C.mul (u ⟨(UInt64.ofNat qk).toNat, hq⟩) (C.neg r) =
                    C.neg (C.mul (u ⟨(UInt64.ofNat qk).toNat, hq⟩) r) := by
                  have hZ : C.add (C.mul (u ⟨(UInt64.ofNat qk).toNat, hq⟩) (C.neg r))
                      (C.mul (u ⟨(UInt64.ofNat qk).toNat, hq⟩) r) = C.zero := by
                    rw [← C.left_distrib, C.add_left_neg, C.mul_zero]
                  calc C.mul (u ⟨(UInt64.ofNat qk).toNat, hq⟩) (C.neg r)
                     = C.add (C.mul (u ⟨(UInt64.ofNat qk).toNat, hq⟩) (C.neg r))
                        (C.add (C.mul (u ⟨(UInt64.ofNat qk).toNat, hq⟩) r)
                          (C.neg (C.mul (u ⟨(UInt64.ofNat qk).toNat, hq⟩) r))) := by
                        rw [C.add_right_neg, C.add_zero]
                   _ = C.neg (C.mul (u ⟨(UInt64.ofNat qk).toNat, hq⟩) r) := by
                        rw [← C.add_assoc, hZ, C.zero_add]
                rw [C.left_distrib, C.mul_one, hNegR]
              · have hDiff : optFinEq (d0 ⟨(UInt64.ofNat qk).toNat, hq⟩) (d1 ⟨(UInt64.ofNat qk).toNat, hq⟩) = false :=
                  optFin_beq_of_ne (fun he => h0 (he.trans h1))
                have hB0 : optFinEq (d0 ⟨(UInt64.ofNat qk).toNat, hq⟩) (some j) = false := optFin_beq_of_ne h0
                have hB1 : optFinEq (d1 ⟨(UInt64.ofNat qk).toNat, hq⟩) (some j) = true := optFin_beq_of_eq h1
                rw [hB0, hB1, hDiff, ite_neg h0, ite_pos h1]
                simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                  C.mul_zero, C.mul_one, C.zero_add]
              · have hB0 : optFinEq (d0 ⟨(UInt64.ofNat qk).toNat, hq⟩) (some j) = false := optFin_beq_of_ne h0
                have hB1 : optFinEq (d1 ⟨(UInt64.ofNat qk).toNat, hq⟩) (some j) = false := optFin_beq_of_ne h1
                rw [hB0, hB1, ite_neg h0, ite_neg h1]
                simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                  C.mul_zero, C.add_zero]
            · simp only [hq, ↓reduceDIte]
              exact ihq acc
        rw [hValFold (List.range w) ⟨C.zero⟩]
        dsimp only
        rw [foldl_range_eq_finSum C hw62
          (fun q : Fin w => C.mul (u q) (interpUnaryMat C (fun α => deltaToMat C (if α then d1 else d0)) r q j))]
        rfl
    exact hFold2 w (Nat.le_refl w)
  rw [ht2Eq]
  have hLenOut : (t1Expected ++ (List.range w).map nextVal).length = t.length + 2 * w := by
    dsimp only [t1Expected]
    simp [Nat.two_mul]
  refine ⟨hLenOut, ?_, ?_⟩
  · rw [hLenOut, Nat.two_mul, ← Nat.add_assoc]
    exact Nat.le_add_left w _
  · intro q
    have hStart : (t1Expected ++ (List.range w).map nextVal).length - w = t1Expected.length := by
      rw [List.length_append, List.length_map, List.length_range, Nat.add_sub_cancel]
    rw [hStart, getD_append_suffix C.zero t1Expected _ q.val,
        listGetD_map_range C.zero nextVal w q.val q.isLt]
    dsimp only [nextVal]
    simp only [q.isLt, ↓reduceDIte]
    rfl

private theorem stepSparsePair_preserves_row {F : Type} {n w : Nat} {C : CommRingModel F}
    (env : ScratchModelEnv F n C) (hn : n < 2 ^ 60) (hw : w < 2 ^ 30)
    (t : List F) (htLen : t.length + 5 * w < 2 ^ 62)
    (u : Fin w → F) (hRow : TailRowIs C t u)
    (idx₁ idx₂ : Fin n) (d : Fin w → Bool → Bool → Option (Fin w)) :
    let rowU := UInt64.ofNat t.length - UInt64.ofNat w
    let tOut := stepSparsePair (ModelHandle env) t rowU idx₁ idx₂ d
    tOut.length = t.length + 5 * w ∧
    TailRowIs C tOut
      (vecMat C u (interpPairMat C (fun α β => deltaToMat C (fun q => d q α β))
        (env.point idx₁) (env.point idx₂))) := by
  dsimp only [stepSparsePair, MbpScratchOps.zero, MbpScratchOps.one, MbpScratchOps.add,
    MbpScratchOps.neg, MbpScratchOps.mul, MbpScratchOps.isZero, MbpScratchOps.coord,
    MbpScratchOps.push, MbpScratchOps.get, MbpScratchOps.len, instMbpScratchModel]
  have hw62 : w < 2 ^ 62 := Nat.lt_trans hw (by decide)
  have ht62 : t.length < 2 ^ 62 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) htLen
  have hwU : (UInt64.ofNat w).toNat = w := u64_ofNat_lt_62 hw62
  have hRowNat : (UInt64.ofNat t.length - UInt64.ofNat w).toNat = t.length - w :=
    u64_sub_no_wrap_62 ht62 hRow.1
  have hIdx1 : (UInt64.ofNat idx₁.val).toNat = idx₁.val :=
    u64_ofNat_lt_62 (Nat.lt_trans idx₁.isLt (Nat.lt_trans hn (by decide)))
  have hIdx2 : (UInt64.ofNat idx₂.val).toNat = idx₂.val :=
    u64_ofNat_lt_62 (Nat.lt_trans idx₂.isLt (Nat.lt_trans hn (by decide)))
  simp only [hIdx1, idx₁.isLt, hIdx2, idx₂.isLt, ↓reduceDIte]
  let r := env.point idx₁
  let s := env.point idx₂
  obtain ⟨hw00, hw01, hw10, hw11, hSum1⟩ := bilinear_four_weights_one_mul C r s
  let w00 := C.mul (C.eq1 r false) (C.eq1 s false)
  let w01 := C.mul (C.eq1 r false) (C.eq1 s true)
  let w10 := C.mul (C.eq1 r true) (C.eq1 s false)
  let w11 := C.mul (C.eq1 r true) (C.eq1 s true)
  let quadOf : Nat → List F := fun qNat =>
    if hq : qNat < w then
      let q : Fin w := ⟨qNat, hq⟩
      let uq := u q
      [ if (d q false false).isSome then C.mul uq w00 else C.zero,
        if (d q false true).isSome  then C.mul uq w01 else C.zero,
        if (d q true false).isSome  then C.mul uq w10 else C.zero,
        if (d q true true).isSome   then C.mul uq w11 else C.zero ]
    else [C.zero, C.zero, C.zero, C.zero]
  let quads : Nat → List F := fun m => (List.range m).flatMap quadOf
  have hQuadOfLen : ∀ qNat, (quadOf qNat).length = 4 := by
    intro qNat; dsimp only [quadOf]; split <;> rfl
  have hQuadsLen : ∀ m, (quads m).length = 4 * m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      dsimp only [quads]
      rw [List.range_succ, List.flatMap_append, List.length_append, ih,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, hQuadOfLen, Nat.mul_succ]
  have hQuadsGet : ∀ (q : Fin w) (off : Nat), off < 4 →
      listGetD (quads w) (4 * q.val + off) C.zero = listGetD (quadOf q.val) off C.zero := by
    intro q off hOff
    let rem := w - (q.val + 1)
    have hSplit : List.range w =
        List.range q.val ++ (q.val :: (List.range rem).map (fun x => q.val + (x + 1))) := by
      have h1 : w = q.val + (rem + 1) := by
        have h2 : w - q.val = rem + 1 := by
          dsimp only [rem]
          rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt q.isLt)]
        rw [← h2]
        exact (Nat.add_sub_of_le (Nat.le_of_lt q.isLt)).symm
      conv => lhs; rw [h1]
      rw [List.range_add, List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
      rfl
    dsimp only [quads]
    rw [hSplit, List.flatMap_append, List.flatMap_cons]
    have hPreLen : ((List.range q.val).flatMap quadOf).length = 4 * q.val := hQuadsLen q.val
    rw [← hPreLen, getD_append_suffix C.zero ((List.range q.val).flatMap quadOf) _,
        getD_append_prefix C.zero (quadOf q.val) _ (by rw [hQuadOfLen]; exact hOff)]
  let t1Expected := t ++ quads w
  have ht1Eq :
      u64Loop (UInt64.ofNat w) (fun (t' : List F) qU =>
        if hq : qU.toNat < w then
          let q : Fin w := ⟨qU.toNat, hq⟩
          let uq : ModelHandle env := ⟨listGetD t' (UInt64.ofNat t.length - UInt64.ofNat w + qU).toNat C.zero⟩
          let allFour := (d q false false).isSome && (d q false true).isSome &&
                         (d q true false).isSome && (d q true true).isSome
          let rsH : ModelHandle env := ⟨C.mul r s⟩
          let w11H := rsH
          let w10H := subH (T := List F) ⟨r⟩ rsH
          let w01H := subH (T := List F) ⟨s⟩ rsH
          let w00H := subH (T := List F) (subH (T := List F) ⟨C.one⟩ ⟨r⟩) w01H
          let (p00, p01, p10, p11) :=
            if allFour then
              let b01 := mulzH (T := List F) uq w01H
              let b10 := mulzH (T := List F) uq w10H
              let b11 := mulzH (T := List F) uq w11H
              let b00 := subH (T := List F) (subH (T := List F) (subH (T := List F) uq b01) b10) b11
              (b00, b01, b10, b11)
            else
              (if (d q false false).isSome then mulzH (T := List F) uq w00H else ⟨C.zero⟩,
               if (d q false true).isSome  then mulzH (T := List F) uq w01H else ⟨C.zero⟩,
               if (d q true false).isSome  then mulzH (T := List F) uq w10H else ⟨C.zero⟩,
               if (d q true true).isSome   then mulzH (T := List F) uq w11H else ⟨C.zero⟩)
          (((t' ++ [p00.val]) ++ [p01.val]) ++ [p10.val]) ++ [p11.val]
        else
          (((t' ++ [C.zero]) ++ [C.zero]) ++ [C.zero]) ++ [C.zero]) 0 t = t1Expected := by
    rw [u64Loop_eq, hwU]
    have hFold : ∀ m : Nat, m ≤ w →
        (List.range m).foldl (fun (t' : List F) k =>
          if hq : (UInt64.ofNat k).toNat < w then
            let q : Fin w := ⟨(UInt64.ofNat k).toNat, hq⟩
            let uq : ModelHandle env := ⟨listGetD t' (UInt64.ofNat t.length - UInt64.ofNat w + UInt64.ofNat k).toNat C.zero⟩
            let allFour := (d q false false).isSome && (d q false true).isSome &&
                           (d q true false).isSome && (d q true true).isSome
            let rsH : ModelHandle env := ⟨C.mul r s⟩
            let w11H := rsH
            let w10H := subH (T := List F) ⟨r⟩ rsH
            let w01H := subH (T := List F) ⟨s⟩ rsH
            let w00H := subH (T := List F) (subH (T := List F) ⟨C.one⟩ ⟨r⟩) w01H
            let (p00, p01, p10, p11) :=
              if allFour then
                let b01 := mulzH (T := List F) uq w01H
                let b10 := mulzH (T := List F) uq w10H
                let b11 := mulzH (T := List F) uq w11H
                let b00 := subH (T := List F) (subH (T := List F) (subH (T := List F) uq b01) b10) b11
                (b00, b01, b10, b11)
              else
                (if (d q false false).isSome then mulzH (T := List F) uq w00H else ⟨C.zero⟩,
                 if (d q false true).isSome  then mulzH (T := List F) uq w01H else ⟨C.zero⟩,
                 if (d q true false).isSome  then mulzH (T := List F) uq w10H else ⟨C.zero⟩,
                 if (d q true true).isSome   then mulzH (T := List F) uq w11H else ⟨C.zero⟩)
            (((t' ++ [p00.val]) ++ [p01.val]) ++ [p10.val]) ++ [p11.val]
          else
            (((t' ++ [C.zero]) ++ [C.zero]) ++ [C.zero]) ++ [C.zero]) t = t ++ quads m := by
      intro m
      induction m with
      | zero => intro _; simp [quads]
      | succ m ih =>
        intro hm
        have hmLt : m < w := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
        rw [List.range_succ, List.foldl_append, ih (Nat.le_of_lt hmLt)]
        have hmNat : (UInt64.ofNat m).toNat = m := u64_ofNat_lt_62 (Nat.lt_trans hmLt hw62)
        simp only [List.foldl_cons, List.foldl_nil, hmNat, hmLt, ↓reduceDIte]
        have hSubAddLt : (t.length - w) + m < t.length := by
          have h1 : (t.length - w) + m < (t.length - w) + w := Nat.add_lt_add_left hmLt _
          rwa [Nat.sub_add_cancel hRow.1] at h1
        have hOff : (UInt64.ofNat t.length - UInt64.ofNat w + UInt64.ofNat m).toNat = (t.length - w) + m := by
          rw [UInt64.toNat_add, hRowNat, hmNat]
          exact Nat.mod_eq_of_lt (lt_u64_size_of_lt_62 (Nat.lt_trans hSubAddLt ht62))
        have hReadU : listGetD (t ++ quads m) ((t.length - w) + m) C.zero = u ⟨m, hmLt⟩ := by
          rw [getD_append_prefix C.zero t _ hSubAddLt]
          exact hRow.2 ⟨m, hmLt⟩
        rw [hOff, hReadU]
        dsimp only [quads, quadOf]
        rw [List.range_succ, List.flatMap_append]
        dsimp only [List.flatMap, List.map, List.flatten]
        simp only [hmLt, ↓reduceDIte, List.append_assoc]
        congr 2
        have hw00V : (subH (T := List F) (subH (T := List F) (⟨C.one⟩ : ModelHandle env) ⟨r⟩)
            (subH (T := List F) ⟨s⟩ ⟨C.mul r s⟩)).val = w00 := hw00
        have hw01V : (subH (T := List F) (⟨s⟩ : ModelHandle env) ⟨C.mul r s⟩).val = w01 := hw01
        have hw10V : (subH (T := List F) (⟨r⟩ : ModelHandle env) ⟨C.mul r s⟩).val = w10 := hw10
        by_cases hAll : ((d ⟨m, hmLt⟩ false false).isSome && (d ⟨m, hmLt⟩ false true).isSome &&
                         (d ⟨m, hmLt⟩ true false).isSome && (d ⟨m, hmLt⟩ true true).isSome) = true
        · simp only [hAll, ↓reduceIte]
          simp only [Bool.and_eq_true] at hAll
          rcases hAll with ⟨⟨⟨hs00, hs01⟩, hs10⟩, hs11⟩
          simp only [hs00, hs01, hs10, hs11, ↓reduceIte]
          dsimp only [subH, MbpScratchOps.add, MbpScratchOps.neg, instMbpScratchModel]
          rw [mulzH_model_val, mulzH_model_val, mulzH_model_val]
          dsimp only
          rw [hw01, hw10, hw11]
          have hPart : C.add (C.add (C.add (u ⟨m, hmLt⟩) (C.neg (C.mul (u ⟨m, hmLt⟩) w01)))
              (C.neg (C.mul (u ⟨m, hmLt⟩) w10))) (C.neg (C.mul (u ⟨m, hmLt⟩) w11)) =
              C.mul (u ⟨m, hmLt⟩) w00 := by
            have hTotal : C.add (C.add (C.mul (u ⟨m, hmLt⟩) w00) (C.mul (u ⟨m, hmLt⟩) w01))
                (C.add (C.mul (u ⟨m, hmLt⟩) w10) (C.mul (u ⟨m, hmLt⟩) w11)) = u ⟨m, hmLt⟩ := by
              rw [← C.left_distrib (u ⟨m, hmLt⟩) w00 w01,
                  ← C.left_distrib (u ⟨m, hmLt⟩) w10 w11,
                  ← C.left_distrib (u ⟨m, hmLt⟩) (C.add w00 w01) (C.add w10 w11)]
              have hS : C.add (C.add w00 w01) (C.add w10 w11) = C.one := by
                dsimp only [w00, w01, w10, w11]
                rw [← hw00, ← hw01, ← hw10, ← hw11]
                exact hSum1
              rw [hS, C.mul_one]
            have hCancel : ∀ a b1 b2 b3 : F,
                C.add (C.add (C.add (C.add (C.add a b1) (C.add b2 b3)) (C.neg b1)) (C.neg b2)) (C.neg b3) = a := by
              intro a b1 b2 b3
              have hStep3 : C.add (C.add (C.add a b1) (C.add b2 b3)) (C.neg b1) =
                  C.add (C.add a b2) b3 := by
                rw [C.add_assoc (C.add a b1) (C.add b2 b3) (C.neg b1),
                    C.add_comm (C.add b2 b3) (C.neg b1),
                    ← C.add_assoc (C.add a b1) (C.neg b1) (C.add b2 b3),
                    C.add_assoc a b1 (C.neg b1), C.add_right_neg, C.add_zero,
                    ← C.add_assoc a b2 b3]
              rw [hStep3, C.add_assoc (C.add a b2) b3 (C.neg b2),
                  C.add_comm b3 (C.neg b2), ← C.add_assoc (C.add a b2) (C.neg b2) b3,
                  C.add_assoc a b2 (C.neg b2), C.add_right_neg, C.add_zero,
                  C.add_assoc a b3 (C.neg b3), C.add_right_neg, C.add_zero]
            have hC := hCancel (C.mul (u ⟨m, hmLt⟩) w00) (C.mul (u ⟨m, hmLt⟩) w01)
              (C.mul (u ⟨m, hmLt⟩) w10) (C.mul (u ⟨m, hmLt⟩) w11)
            rwa [hTotal] at hC
          change [C.add (C.add (C.add (u ⟨m, hmLt⟩) (C.neg (C.mul (u ⟨m, hmLt⟩) w01)))
              (C.neg (C.mul (u ⟨m, hmLt⟩) w10))) (C.neg (C.mul (u ⟨m, hmLt⟩) w11)),
              C.mul (u ⟨m, hmLt⟩) w01, C.mul (u ⟨m, hmLt⟩) w10, C.mul (u ⟨m, hmLt⟩) w11] =
            [C.mul (u ⟨m, hmLt⟩) w00, C.mul (u ⟨m, hmLt⟩) w01,
              C.mul (u ⟨m, hmLt⟩) w10, C.mul (u ⟨m, hmLt⟩) w11]
          rw [hPart]
        · simp only [hAll, Bool.false_eq_true, ↓reduceIte, modelHandle_ite_val]
          let uqH : ModelHandle env := ⟨u ⟨m, hmLt⟩⟩
          let oneH : ModelHandle env := ⟨C.one⟩
          let rH : ModelHandle env := ⟨r⟩
          let sH : ModelHandle env := ⟨s⟩
          let rsH : ModelHandle env := ⟨C.mul r s⟩
          have hP00 :
              (if (d ⟨m, hmLt⟩ false false).isSome = true then
                (mulzH (T := List F) uqH (subH (T := List F) (subH (T := List F) oneH rH)
                  (subH (T := List F) sH rsH))).val
               else C.zero) =
              (if (d ⟨m, hmLt⟩ false false).isSome = true then C.mul (u ⟨m, hmLt⟩) w00 else C.zero) := by
            cases (d ⟨m, hmLt⟩ false false).isSome
            · rfl
            · rw [ite_pos rfl, ite_pos rfl, mulzH_model_val, hw00V]
          have hP01 :
              (if (d ⟨m, hmLt⟩ false true).isSome = true then
                (mulzH (T := List F) uqH (subH (T := List F) sH rsH)).val
               else C.zero) =
              (if (d ⟨m, hmLt⟩ false true).isSome = true then C.mul (u ⟨m, hmLt⟩) w01 else C.zero) := by
            cases (d ⟨m, hmLt⟩ false true).isSome
            · rfl
            · rw [ite_pos rfl, ite_pos rfl, mulzH_model_val, hw01V]
          have hP10 :
              (if (d ⟨m, hmLt⟩ true false).isSome = true then
                (mulzH (T := List F) uqH (subH (T := List F) rH rsH)).val
               else C.zero) =
              (if (d ⟨m, hmLt⟩ true false).isSome = true then C.mul (u ⟨m, hmLt⟩) w10 else C.zero) := by
            cases (d ⟨m, hmLt⟩ true false).isSome
            · rfl
            · rw [ite_pos rfl, ite_pos rfl, mulzH_model_val, hw10V]
          have hP11 :
              (if (d ⟨m, hmLt⟩ true true).isSome = true then
                (mulzH (T := List F) uqH rsH).val
               else C.zero) =
              (if (d ⟨m, hmLt⟩ true true).isSome = true then C.mul (u ⟨m, hmLt⟩) w11 else C.zero) := by
            cases (d ⟨m, hmLt⟩ true true).isSome
            · rfl
            · rw [ite_pos rfl, ite_pos rfl, mulzH_model_val]; dsimp only [uqH, rsH, w11]; rw [hw11]
          rw [hP00, hP01, hP10, hP11]
          rfl
    exact hFold w (Nat.le_refl w)
  rw [ht1Eq]
  let nextVal : Nat → F := fun jNat =>
    if hj : jNat < w then
      vecMat C u (interpPairMat C (fun α β => deltaToMat C (fun q => d q α β)) r s) ⟨jNat, hj⟩
    else C.zero
  have ht2Eq :
      u64Loop (UInt64.ofNat w) (fun (t' : List F) jU =>
        if hj : jU.toNat < w then
          let j : Fin w := ⟨jU.toNat, hj⟩
          let cellVal := u64Loop (UInt64.ofNat w) (fun (acc : ModelHandle env) qU =>
            if hq : qU.toNat < w then
              let q : Fin w := ⟨qU.toNat, hq⟩
              let base := UInt64.ofNat t.length + 4 * qU
              let c00 : ModelHandle env := if optFinEq (d q false false) (some j) then ⟨listGetD t' base.toNat C.zero⟩ else ⟨C.zero⟩
              let c01 : ModelHandle env := if optFinEq (d q false true)  (some j) then ⟨listGetD t' (base + 1).toNat C.zero⟩ else ⟨C.zero⟩
              let c10 : ModelHandle env := if optFinEq (d q true false)  (some j) then ⟨listGetD t' (base + 2).toNat C.zero⟩ else ⟨C.zero⟩
              let c11 : ModelHandle env := if optFinEq (d q true true)   (some j) then ⟨listGetD t' (base + 3).toNat C.zero⟩ else ⟨C.zero⟩
              ⟨C.add acc.val (C.add (C.add c00.val c01.val) (C.add c10.val c11.val))⟩
            else acc) 0 ⟨C.zero⟩
          t' ++ [cellVal.val]
        else t' ++ [C.zero]) 0 t1Expected = t1Expected ++ (List.range w).map nextVal := by
    rw [u64Loop_eq, hwU]
    have hFold2 : ∀ m : Nat, m ≤ w →
        (List.range m).foldl (fun (t' : List F) k =>
          if hj : (UInt64.ofNat k).toNat < w then
            let j : Fin w := ⟨(UInt64.ofNat k).toNat, hj⟩
            let cellVal := u64Loop (UInt64.ofNat w) (fun (acc : ModelHandle env) qU =>
              if hq : qU.toNat < w then
                let q : Fin w := ⟨qU.toNat, hq⟩
                let base := UInt64.ofNat t.length + 4 * qU
                let c00 : ModelHandle env := if optFinEq (d q false false) (some j) then ⟨listGetD t' base.toNat C.zero⟩ else ⟨C.zero⟩
                let c01 : ModelHandle env := if optFinEq (d q false true)  (some j) then ⟨listGetD t' (base + 1).toNat C.zero⟩ else ⟨C.zero⟩
                let c10 : ModelHandle env := if optFinEq (d q true false)  (some j) then ⟨listGetD t' (base + 2).toNat C.zero⟩ else ⟨C.zero⟩
                let c11 : ModelHandle env := if optFinEq (d q true true)   (some j) then ⟨listGetD t' (base + 3).toNat C.zero⟩ else ⟨C.zero⟩
                ⟨C.add acc.val (C.add (C.add c00.val c01.val) (C.add c10.val c11.val))⟩
              else acc) 0 ⟨C.zero⟩
            t' ++ [cellVal.val]
          else t' ++ [C.zero]) t1Expected = t1Expected ++ (List.range m).map nextVal := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hmLt : m < w := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
        rw [List.range_succ, List.foldl_append, ih (Nat.le_of_lt hmLt)]
        have hmNat : (UInt64.ofNat m).toNat = m := u64_ofNat_lt_62 (Nat.lt_trans hmLt hw62)
        simp only [List.foldl_cons, List.foldl_nil, hmNat, hmLt, ↓reduceDIte,
          List.map_append, List.map_cons, List.map_nil, List.append_assoc]
        congr 2
        let j : Fin w := ⟨m, hmLt⟩
        dsimp only [nextVal]
        simp only [hmLt, ↓reduceDIte]
        rw [u64Loop_eq, hwU]
        let curList := t1Expected ++ (List.range m).map nextVal
        have hValFold : ∀ (l : List Nat) (acc : ModelHandle env),
            (l.foldl (fun (a : ModelHandle env) qk =>
              if hq : (UInt64.ofNat qk).toNat < w then
                let q : Fin w := ⟨(UInt64.ofNat qk).toNat, hq⟩
                let base := UInt64.ofNat t.length + 4 * UInt64.ofNat qk
                let c00 : ModelHandle env := if optFinEq (d q false false) (some j) then ⟨listGetD curList base.toNat C.zero⟩ else ⟨C.zero⟩
                let c01 : ModelHandle env := if optFinEq (d q false true)  (some j) then ⟨listGetD curList (base + 1).toNat C.zero⟩ else ⟨C.zero⟩
                let c10 : ModelHandle env := if optFinEq (d q true false)  (some j) then ⟨listGetD curList (base + 2).toNat C.zero⟩ else ⟨C.zero⟩
                let c11 : ModelHandle env := if optFinEq (d q true true)   (some j) then ⟨listGetD curList (base + 3).toNat C.zero⟩ else ⟨C.zero⟩
                ⟨C.add a.val (C.add (C.add c00.val c01.val) (C.add c10.val c11.val))⟩
              else a) acc).val =
            l.foldl (fun (a : F) qk =>
              if hq : (UInt64.ofNat qk).toNat < w then
                let q : Fin w := ⟨(UInt64.ofNat qk).toNat, hq⟩
                C.add a (C.mul (u q)
                  (interpPairMat C (fun α β => deltaToMat C (fun q' => d q' α β)) r s q j))
              else a) acc.val := by
          intro l
          induction l with
          | nil => intro acc; rfl
          | cons qk qs ihq =>
            intro acc
            simp only [List.foldl_cons]
            by_cases hq : (UInt64.ofNat qk).toNat < w
            · simp only [hq, ↓reduceDIte]
              rw [ihq]
              dsimp only
              refine congrArg (fun x => List.foldl _ (C.add acc.val x) qs) ?_
              let q : Fin w := ⟨(UInt64.ofNat qk).toNat, hq⟩
              have h4qLt : 4 * q.val + 4 ≤ 4 * w := by
                have h1 : 4 * (q.val + 1) ≤ 4 * w := Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt q.isLt)
                rwa [Nat.mul_add, Nat.mul_one] at h1
              have h4wLe5w : 4 * w ≤ 5 * w := Nat.mul_le_mul_right w (by decide)
              have h4q62 : 4 * q.val < 2 ^ 62 :=
                Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4))
                  (Nat.le_trans h4qLt (Nat.le_trans h4wLe5w (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) htLen))))
              have h4 : (4 * UInt64.ofNat qk).toNat = 4 * q.val := by
                have h4Lit : (4 : UInt64).toNat = 4 := rfl
                rw [UInt64.toNat_mul, h4Lit]
                change (4 * q.val) % UInt64.size = 4 * q.val
                exact Nat.mod_eq_of_lt (lt_u64_size_of_lt_62 h4q62)
              have hBaseOff62 : ∀ off : Nat, off < 4 → t.length + (4 * q.val + off) < 2 ^ 62 := by
                intro off hOff
                have h1 : t.length + (4 * q.val + off) < t.length + (4 * q.val + 4) :=
                  Nat.add_lt_add_left (Nat.add_lt_add_left hOff _) _
                have h2 : t.length + (4 * q.val + 4) ≤ t.length + 5 * w :=
                  Nat.add_le_add_left (Nat.le_trans h4qLt h4wLe5w) _
                exact Nat.lt_trans (Nat.lt_of_lt_of_le h1 h2) htLen
              have hBase0 : (UInt64.ofNat t.length + 4 * UInt64.ofNat qk).toNat = t.length + (4 * q.val + 0) := by
                rw [UInt64.toNat_add, u64_ofNat_lt_62 ht62, h4, Nat.add_zero]
                exact Nat.mod_eq_of_lt (lt_u64_size_of_lt_62 (by
                  have := hBaseOff62 0 (by decide); rwa [Nat.add_zero] at this))
              have hBaseOff : ∀ off : Nat, off < 4 →
                  (UInt64.ofNat t.length + 4 * UInt64.ofNat qk + UInt64.ofNat off).toNat =
                    t.length + (4 * q.val + off) := by
                intro off hOff
                rw [UInt64.toNat_add, hBase0, u64_ofNat_lt_62 (Nat.lt_trans hOff (by decide)),
                    Nat.add_zero, Nat.add_assoc]
                exact Nat.mod_eq_of_lt (lt_u64_size_of_lt_62 (hBaseOff62 off hOff))
              have hReadOff : ∀ off : Nat, off < 4 →
                  listGetD curList (t.length + (4 * q.val + off)) C.zero = listGetD (quadOf q.val) off C.zero := by
                intro off hOff
                dsimp only [curList, t1Expected]
                have hInQuads : 4 * q.val + off < (quads w).length := by
                  rw [hQuadsLen]
                  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hOff _) h4qLt
                rw [List.append_assoc, getD_append_suffix C.zero t _,
                    getD_append_prefix C.zero (quads w) _ hInQuads,
                    hQuadsGet q off hOff]
              have hB1 : ((1 : UInt64)) = UInt64.ofNat 1 := rfl
              have hB2 : ((2 : UInt64)) = UInt64.ofNat 2 := rfl
              have hB3 : ((3 : UInt64)) = UInt64.ofNat 3 := rfl
              rw [hB1, hB2, hB3,
                  hBase0, hBaseOff 1 (by decide), hBaseOff 2 (by decide), hBaseOff 3 (by decide),
                  hReadOff 0 (by decide), hReadOff 1 (by decide), hReadOff 2 (by decide), hReadOff 3 (by decide)]
              dsimp only [quadOf, interpPairMat, CommRingModel.sumBool2, deltaToMat]
              simp only [q.isLt, ↓reduceDIte, listGetD_cons_zero, listGetD_cons_succ,
                modelHandle_ite_val]
              dsimp only [q]
              rw [C.left_distrib, C.left_distrib, C.left_distrib]
              have hTerm : ∀ (opt : Option (Fin w)) (wt : F),
                  (if optFinEq opt (some j) then (if opt.isSome then C.mul (u ⟨(UInt64.ofNat qk).toNat, hq⟩) wt else C.zero) else C.zero) =
                    C.mul (u ⟨(UInt64.ofNat qk).toNat, hq⟩) (C.mul wt (if opt = some j then C.one else C.zero)) := by
                intro opt wt
                by_cases hHit : opt = some j
                · rw [optFin_beq_of_eq hHit, ite_pos hHit, hHit]
                  dsimp only [Option.isSome]
                  simp only [↓reduceIte, C.mul_one]
                · rw [optFin_beq_of_ne hHit, ite_neg hHit]
                  simp only [Bool.false_eq_true, ↓reduceIte, C.mul_zero]
              rw [hTerm (d ⟨(UInt64.ofNat qk).toNat, hq⟩ false false) w00,
                  hTerm (d ⟨(UInt64.ofNat qk).toNat, hq⟩ false true) w01,
                  hTerm (d ⟨(UInt64.ofNat qk).toNat, hq⟩ true false) w10,
                  hTerm (d ⟨(UInt64.ofNat qk).toNat, hq⟩ true true) w11]
            · simp only [hq, ↓reduceDIte]
              exact ihq acc
        rw [hValFold (List.range w) ⟨C.zero⟩]
        dsimp only
        rw [foldl_range_eq_finSum C hw62
          (fun q : Fin w => C.mul (u q) (interpPairMat C (fun α β => deltaToMat C (fun q' => d q' α β)) r s q j))]
        rfl
    exact hFold2 w (Nat.le_refl w)
  rw [ht2Eq]
  have hLenOut : (t1Expected ++ (List.range w).map nextVal).length = t.length + 5 * w := by
    dsimp only [t1Expected]
    rw [List.length_append, List.length_append, hQuadsLen, List.length_map, List.length_range,
        Nat.add_assoc]
    have h41 : 4 * w + w = 5 * w := by
      have : 4 * w + 1 * w = 5 * w := (Nat.add_mul 4 1 w).symm
      rwa [Nat.one_mul] at this
    rw [h41]
  refine ⟨hLenOut, ?_, ?_⟩
  · rw [hLenOut]
    exact Nat.le_trans (Nat.le_mul_of_pos_left w (by decide : 0 < 5)) (Nat.le_add_left _ _)
  · intro q
    have hStart : (t1Expected ++ (List.range w).map nextVal).length - w = t1Expected.length := by
      rw [List.length_append, List.length_map, List.length_range, Nat.add_sub_cancel]
    rw [hStart, getD_append_suffix C.zero t1Expected _ q.val,
        listGetD_map_range C.zero nextVal w q.val q.isLt]
    dsimp only [nextVal]
    simp only [q.isLt, ↓reduceDIte]
    rfl

private theorem runSparseLayers_preserves_row {F : Type} {n w : Nat} {C : CommRingModel F}
    (env : ScratchModelEnv F n C) (hn : n < 2 ^ 60) (hw : w < 2 ^ 30) :
    (ls : List (SparseMbpLayer n w)) → (t : List F) →
    t.length + 5 * w * ls.length < 2 ^ 62 →
    (u : Fin w → F) → TailRowIs C t u →
      let tOut := runSparseLayers (ModelHandle env) t ls
      tOut.length ≤ t.length + 5 * w * ls.length ∧
      TailRowIs C tOut
        (evalLayersMleFast C u (ls.map (SparseMbpLayer.toLayer C)) env.point)
  | [], t, _, _, hRow => by
    dsimp only [runSparseLayers, List.length, Nat.mul_zero, Nat.add_zero, List.map, evalLayersMleFast]
    exact ⟨Nat.le_refl t.length, hRow⟩
  | l :: rest, t, hBound, u, hRow => by
    have hMult : 5 * w * (l :: rest).length = 5 * w + 5 * w * rest.length := by
      dsimp only [List.length]
      rw [Nat.mul_succ, Nat.add_comm]
    rw [hMult, ← Nat.add_assoc] at hBound
    cases l with
    | unary idx d0 d1 =>
      unfold runSparseLayers
      dsimp only [List.map, SparseMbpLayer.toLayer, evalLayersMleFast]
      have h2Le5 : t.length + 2 * w ≤ t.length + 5 * w :=
        Nat.add_le_add_left (Nat.mul_le_mul_right w (by decide)) _
      have ht2 : t.length + 2 * w < 2 ^ 62 :=
        Nat.lt_of_le_of_lt h2Le5 (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hBound)
      obtain ⟨hLen1, hRow1⟩ := stepSparseUnary_preserves_row env hn hw t ht2 u hRow idx d0 d1
      have hRestCap : (stepSparseUnary (ModelHandle env) t
          (MbpScratchOps.len (H := ModelHandle env) t - UInt64.ofNat w) idx d0 d1).length +
          5 * w * rest.length < 2 ^ 62 := by
        dsimp only [MbpScratchOps.len, instMbpScratchModel]
        rw [hLen1]
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h2Le5 _) hBound
      obtain ⟨hLenRest, hRowRest⟩ := runSparseLayers_preserves_row env hn hw rest _ hRestCap _ hRow1
      refine ⟨?_, hRowRest⟩
      rw [hMult, ← Nat.add_assoc]
      exact Nat.le_trans hLenRest (by
        dsimp only [MbpScratchOps.len, instMbpScratchModel]
        rw [hLen1]
        exact Nat.add_le_add_right h2Le5 _)
    | pair idx₁ idx₂ d =>
      unfold runSparseLayers
      dsimp only [List.map, SparseMbpLayer.toLayer, evalLayersMleFast]
      have ht5 : t.length + 5 * w < 2 ^ 62 :=
        Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hBound
      obtain ⟨hLen1, hRow1⟩ := stepSparsePair_preserves_row env hn hw t ht5 u hRow idx₁ idx₂ d
      have hRestCap : (stepSparsePair (ModelHandle env) t
          (MbpScratchOps.len (H := ModelHandle env) t - UInt64.ofNat w) idx₁ idx₂ d).length +
          5 * w * rest.length < 2 ^ 62 := by
        dsimp only [MbpScratchOps.len, instMbpScratchModel]
        rw [hLen1]
        exact hBound
      obtain ⟨hLenRest, hRowRest⟩ := runSparseLayers_preserves_row env hn hw rest _ hRestCap _ hRow1
      refine ⟨?_, hRowRest⟩
      rw [hMult, ← Nat.add_assoc]
      exact Nat.le_trans hLenRest (by
        dsimp only [MbpScratchOps.len, instMbpScratchModel]
        rw [hLen1]
        exact Nat.le_refl _)

/-- **Generic Compiled `UInt64`-Scratch `MBP` Kernel Soundness (`evalCompiledMbp_eq_evalMleFast`):**
For every `CommRingModel F`, every evaluation point and sound zero-test `env`, and every sparse
`0/1` scheduled MBP `P` within 62-bit scratch capacity, `evalCompiledMbp` writes `evalMleFast`
of `P.toMBP C` to `topScratch` (proved once for all layout idioms, with classical reasoning permitted in proofs). -/
theorem evalCompiledMbp_eq_evalMleFast {F : Type} {n w : Nat} {C : CommRingModel F}
    (env : ScratchModelEnv F n C) (hn : n < 2 ^ 60) (hw : w < 2 ^ 30)
    (P : SparseMbpProg n w) (t : List F)
    (hCap : t.length + w + 5 * w * P.layers.length + 1 < 2 ^ 62) :
    (topScratch (ModelHandle env) (evalCompiledMbp (ModelHandle env) P t)).val =
    evalMleFast C (P.toMBP C) env.point := by
  unfold evalCompiledMbp
  dsimp only
  have hw62 : w < 2 ^ 62 := Nat.lt_trans hw (by decide)
  have hwU : (UInt64.ofNat w).toNat = w := u64_ofNat_lt_62 hw62
  let initFn : Nat → F := fun qNat => if Nat.beq qNat P.startState.val then C.one else C.zero
  have ht0 :
      u64Loop (UInt64.ofNat w) (fun (t' : List F) qU =>
        MbpScratchOps.push t'
          (if Nat.beq qU.toNat P.startState.val then (MbpScratchOps.one : ModelHandle env)
           else (MbpScratchOps.zero : ModelHandle env))) 0 t = t ++ (List.range w).map initFn := by
    have hFnEq : (fun (t' : List F) (qU : UInt64) =>
        MbpScratchOps.push t'
          (if Nat.beq qU.toNat P.startState.val then (MbpScratchOps.one : ModelHandle env)
           else (MbpScratchOps.zero : ModelHandle env))) =
      (fun (t' : List F) (qU : UInt64) => t' ++ [initFn qU.toNat]) := by
      funext t' qU
      dsimp only [MbpScratchOps.push, MbpScratchOps.one, MbpScratchOps.zero, instMbpScratchModel, initFn]
      split <;> rfl
    rw [hFnEq]
    exact u64Loop_push_list w hw62 initFn t
  rw [ht0]
  let t0 := t ++ (List.range w).map initFn
  have hRow0 : TailRowIs C t0 (optBasisVec C (some P.startState)) := by
    refine ⟨by dsimp only [t0]; rw [List.length_append, List.length_map, List.length_range]; exact Nat.le_add_left w t.length, ?_⟩
    intro q
    have hSub : t0.length - w = t.length := by
      dsimp only [t0]
      rw [List.length_append, List.length_map, List.length_range, Nat.add_sub_cancel]
    rw [hSub, getD_append_suffix C.zero t _ q.val,
        listGetD_map_range C.zero initFn w q.val q.isLt]
    dsimp only [initFn, optBasisVec]
    by_cases hEq : q.val = P.startState.val
    · have hFin : (some P.startState : Option (Fin w)) = some q :=
        congrArg some (Fin.ext hEq.symm)
      have hB : Nat.beq q.val P.startState.val = true := hEq ▸ nat_beq_refl q.val
      rw [hB, ite_pos hFin]
      rfl
    · have hFin : (some P.startState : Option (Fin w)) ≠ some q :=
        fun h => hEq (congrArg Fin.val (Option.some.inj h)).symm
      have hB : Nat.beq q.val P.startState.val = false := nat_beq_of_ne hEq
      rw [hB, ite_neg hFin]
      rfl
  have hCap0 : t0.length + 5 * w * P.layers.length < 2 ^ 62 := by
    have ht0Len : t0.length = t.length + w := by dsimp only [t0]; simp
    rw [ht0Len]
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ 1) hCap
  obtain ⟨hEndLen, hEndRow⟩ :=
    runSparseLayers_preserves_row env hn hw P.layers t0 hCap0 _ hRow0
  let tEnd := runSparseLayers (ModelHandle env) t0 P.layers
  let uFinal := evalLayersMleFast C (optBasisVec C (some P.startState))
      (P.layers.map (SparseMbpLayer.toLayer C)) env.point
  have hTopPush : ∀ (l : List F) (v : F), l.length + 1 < 2 ^ 62 →
      (topScratch (ModelHandle env) (MbpScratchOps.push l (⟨v⟩ : ModelHandle env))).val = v := by
    intro l v hl
    unfold topScratch
    dsimp only [MbpScratchOps.get, MbpScratchOps.len, MbpScratchOps.push, instMbpScratchModel]
    have h1 : (1 : UInt64) = UInt64.ofNat 1 := rfl
    rw [List.length_append, List.length_singleton, h1,
        u64_sub_no_wrap_62 hl (Nat.le_add_left 1 l.length),
        Nat.add_sub_cancel]
    have hZeroOff : l.length = l.length + 0 := (Nat.add_zero l.length).symm
    conv => lhs; arg 2; rw [hZeroOff]
    rw [getD_append_suffix C.zero l [v] 0]
    rfl
  have hEndPlus1 : tEnd.length + 1 < 2 ^ 62 := by
    have ht0Len : t0.length = t.length + w := by dsimp only [t0]; simp
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (ht0Len ▸ hEndLen) 1) hCap
  have htEnd62 : tEnd.length < 2 ^ 62 := Nat.lt_of_le_of_lt (Nat.le_add_right _ 1) hEndPlus1
  dsimp only [MbpScratchOps.add, MbpScratchOps.get, MbpScratchOps.len, MbpScratchOps.zero,
    instMbpScratchModel]
  change (topScratch (ModelHandle env)
    (MbpScratchOps.push tEnd (⟨_⟩ : ModelHandle env))).val = _
  rw [hTopPush tEnd _ hEndPlus1, u64Loop_eq, hwU]
  have hFinalRowNat : (UInt64.ofNat tEnd.length - UInt64.ofNat w).toNat = tEnd.length - w :=
    u64_sub_no_wrap_62 htEnd62 hEndRow.1
  have hDotFold : ∀ (l : List Nat) (acc : ModelHandle env),
      (l.foldl (fun (a : ModelHandle env) qk =>
        if hq : (UInt64.ofNat qk).toNat < w then
          if P.acceptMask ⟨(UInt64.ofNat qk).toNat, hq⟩ then
            ⟨C.add a.val (listGetD tEnd (UInt64.ofNat tEnd.length - UInt64.ofNat w + UInt64.ofNat qk).toNat C.zero)⟩
          else a
        else a) acc).val =
      l.foldl (fun (a : F) qk =>
        if hq : (UInt64.ofNat qk).toNat < w then
          C.add a (C.mul (uFinal ⟨(UInt64.ofNat qk).toNat, hq⟩)
            (if P.acceptMask ⟨(UInt64.ofNat qk).toNat, hq⟩ then C.one else C.zero))
        else a) acc.val := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons qk qs ihq =>
      intro acc
      simp only [List.foldl_cons]
      by_cases hq : (UInt64.ofNat qk).toNat < w
      · simp only [hq, ↓reduceDIte]
        let q : Fin w := ⟨(UInt64.ofNat qk).toNat, hq⟩
        have hSubAddLt : (tEnd.length - w) + q.val < tEnd.length := by
          have h1 : (tEnd.length - w) + q.val < (tEnd.length - w) + w := Nat.add_lt_add_left q.isLt _
          rwa [Nat.sub_add_cancel hEndRow.1] at h1
        have hOff : (UInt64.ofNat tEnd.length - UInt64.ofNat w + UInt64.ofNat qk).toNat =
            (tEnd.length - w) + q.val := by
          rw [UInt64.toNat_add, hFinalRowNat]
          change ((tEnd.length - w) + q.val) % UInt64.size = (tEnd.length - w) + q.val
          exact Nat.mod_eq_of_lt (lt_u64_size_of_lt_62 (Nat.lt_trans hSubAddLt htEnd62))
        have hCell : listGetD tEnd ((tEnd.length - w) + q.val) C.zero = uFinal q := hEndRow.2 q
        by_cases hMask : P.acceptMask q = true
        · simp only [q] at hMask
          simp only [hMask, ↓reduceIte, C.mul_one]
          rw [ihq, hOff, hCell]
        · simp only [q] at hMask
          simp only [hMask, Bool.false_eq_true, ↓reduceIte, C.mul_zero, C.add_zero]
          exact ihq acc
      · simp only [hq, ↓reduceDIte]
        exact ihq acc
  rw [hDotFold (List.range w) ⟨C.zero⟩]
  dsimp only
  rw [foldl_range_eq_finSum C hw62
    (fun q : Fin w => C.mul (uFinal q) (if P.acceptMask q then C.one else C.zero))]
  rfl

/-- **End-to-End Compiled `UInt64`-Scratch `MBP` Multilinear Extension Theorem (`evalCompiledMbp_eq_mle`):**
For every read-once `SparseMbpProg n w`, the compiled `UInt64`-scratch kernel computes the exact
multilinear extension `mle C (evalBool C (P.toMBP C)) env.point`. -/
theorem evalCompiledMbp_eq_mle {F : Type} {n w : Nat} {C : CommRingModel F}
    (env : ScratchModelEnv F n C) (hn : n < 2 ^ 60) (hw : w < 2 ^ 30)
    (P : SparseMbpProg n w) (hRO : (P.toMBP C).IsReadOnce) (t : List F)
    (hCap : t.length + w + 5 * w * P.layers.length + 1 < 2 ^ 62) :
    (topScratch (ModelHandle env) (evalCompiledMbp (ModelHandle env) P t)).val =
    mle C (evalBool C (P.toMBP C)) env.point := by
  rw [evalCompiledMbp_eq_evalMleFast env hn hw P t hCap]
  exact mbp_evalMleFast_eq_mle C (P.toMBP C) hRO env.point

/-- Package width-3 jagged contiguous placement (`0 < live < 2^k`, `off + live ≤ 2^k`) directly
as data for the generic compiled `UInt64`-scratch evaluator (`0` per-idiom scratch proofs!). -/
@[expose] def compiledJaggedProg {k : Nat} (off live : Nat) : SparseMbpProg (k + k) 3 where
  startState := ⟨0, by decide⟩
  layers := (finPrefix k k (Nat.le_refl k)).map fun t =>
    SparseMbpLayer.pair (leftCoord t) (rightCoord t)
      (fun q α β => jaggedStepDelta off live t.val q α β)
  acceptMask := fun q => decide (q.val = 1)

theorem compiledJaggedProg_toMBP_eq {R : Type u} (C : CommRingModel R) {k : Nat}
    (off live : Nat) (hPos : 0 < live) (hLt : live < 2 ^ k) (hFit : off + live ≤ 2 ^ k) :
    (compiledJaggedProg (k := k) off live).toMBP C = jaggedIntervalMbp C off live hFit := by
  unfold compiledJaggedProg SparseMbpProg.toMBP jaggedIntervalMbp
  have hL0 : live ≠ 0 := Nat.ne_of_gt hPos
  have hLFull : live ≠ 2 ^ k := Nat.ne_of_lt hLt
  simp only [hL0, hLFull, ↓reduceIte]
  congr 1
  · simp [List.map_map, SparseMbpLayer.toLayer]
  · funext i
    unfold optBasisVec
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl

/-- **Total Boundary-Complete Compiled Jagged Program (`compiledJaggedProgTotal`):**
Covers **all** `live ≤ 2^k` with `off + live ≤ 2^k`, including the boundary cases `live = 0`
(identically zero `MBP` with empty accept mask) and `live = 2^k` (full-cube identity `MBP` at offset zero).
Out-of-bounds requests fail closed with no layers and no accepting state. -/
@[expose] def compiledJaggedProgTotal {k : Nat} (off live : Nat) : SparseMbpProg (k + k) 3 :=
  if off + live > 2 ^ k then
    { startState := ⟨0, by decide⟩, layers := [], acceptMask := fun _ => false }
  else if live = 0 then
    { startState := ⟨0, by decide⟩
      layers := (finPrefix k k (Nat.le_refl k)).map fun t =>
        SparseMbpLayer.pair (leftCoord t) (rightCoord t) (fun _ _ _ => none)
      acceptMask := fun _ => false }
  else if off = 0 ∧ live = 2 ^ k then
    { startState := ⟨0, by decide⟩
      layers := (finPrefix k k (Nat.le_refl k)).map fun t =>
        SparseMbpLayer.pair (leftCoord t) (rightCoord t) eqState0Delta
      acceptMask := fun q => decide (q.val = 0) }
  else
    compiledJaggedProg off live

theorem compiledJaggedProgTotal_overflow {R : Type u} (C : CommRingModel R) {k : Nat}
    (off live : Nat) (h : 2 ^ k < off + live) (x y : Fin k → Bool) :
    evalBool2 C ((compiledJaggedProgTotal (k := k) off live).toMBP C) x y = C.zero := by
  unfold evalBool2 evalBool compiledJaggedProgTotal SparseMbpProg.toMBP vecDot
  simp only [ite_eq_left h, Bool.false_eq_true, ↓reduceIte, C.mul_zero]
  exact finSum_const_zero C

/-- `compiledJaggedProgTotal` lowers to a read-once MBP for **all** `off, live : Nat`. -/
theorem compiledJaggedProgTotal_isReadOnce {R : Type u} (C : CommRingModel R) {k : Nat}
    (off live : Nat) :
    ((compiledJaggedProgTotal (k := k) off live).toMBP C).IsReadOnce := by
  unfold MBP.IsReadOnce compiledJaggedProgTotal SparseMbpProg.toMBP
  split
  · exact VecNodup.nil
  by_cases h0 : live = 0
  · simp only [h0, ↓reduceIte, List.map_map]
    change VecNodup (layersVars ((finPrefix k k (Nat.le_refl k)).map fun t =>
      Layer.pair (leftCoord t) (rightCoord t) (fun _ _ => deltaToMat C (fun _ => none))))
    rw [layersVars_map_pair]
    exact nodup_pairCollect_lr (nodup_finPrefix k k (Nat.le_refl k))
  · simp only [h0, ↓reduceIte]
    by_cases hFull : off = 0 ∧ live = 2 ^ k
    · simp only [ite_eq_left hFull, List.map_map]
      change VecNodup (layersVars ((finPrefix k k (Nat.le_refl k)).map fun t =>
        Layer.pair (leftCoord t) (rightCoord t)
          (fun α β => deltaToMat C (fun q => eqState0Delta q α β))))
      rw [layersVars_map_pair]
      exact nodup_pairCollect_lr (nodup_finPrefix k k (Nat.le_refl k))
    · simp only [hFull, ↓reduceIte, compiledJaggedProg, List.map_map]
      change VecNodup (layersVars ((finPrefix k k (Nat.le_refl k)).map fun t =>
        Layer.pair (leftCoord t) (rightCoord t)
          (fun α β => deltaToMat C (fun q => jaggedStepDelta off live t.val q α β))))
      rw [layersVars_map_pair]
      exact nodup_pairCollect_lr (nodup_finPrefix k k (Nat.le_refl k))

/-- Exact Boolean equivalence of `compiledJaggedProgTotal` with `jaggedIntervalMbp` across
**all** `live ≤ 2^k` with `off + live ≤ 2^k` (`live = 0`, `0 < live < 2^k`, and `live = 2^k`). -/
theorem compiledJaggedProgTotal_evalBool_eq {R : Type u} (C : CommRingModel R) {k : Nat}
    (off live : Nat) (hFit : off + live ≤ 2 ^ k) (x y : Fin k → Bool) :
    evalBool2 C ((compiledJaggedProgTotal (k := k) off live).toMBP C) x y =
      evalBool2 C (jaggedIntervalMbp C off live hFit) x y := by
  have ok : ¬ off + live > 2 ^ k := Nat.not_lt.mpr hFit
  by_cases h0 : live = 0
  · subst h0
    rw [jaggedIntervalMbp_evalBool C off 0 hFit x y]
    simp only [Nat.not_lt_zero, false_and, ↓reduceIte]
    unfold evalBool2 evalBool compiledJaggedProgTotal SparseMbpProg.toMBP vecDot
    simp only [ok, ↓reduceIte, Bool.false_eq_true, C.mul_zero]
    exact finSum_const_zero C
  · by_cases hFull : live = 2 ^ k
    · have hEqMbp :
          (compiledJaggedProgTotal (k := k) off live).toMBP C =
            jaggedIntervalMbp C off live hFit := by
        unfold compiledJaggedProgTotal SparseMbpProg.toMBP jaggedIntervalMbp
        rw [ite_neg ok, ite_neg h0, ite_pos (And.intro (show off = 0 by omega) hFull),
          ite_neg h0, ite_pos hFull]
        congr 1
        · simp [List.map_map, SparseMbpLayer.toLayer]
        · funext i
          unfold optBasisVec
          match i with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => rfl
          | ⟨2, _⟩ => rfl
      rw [hEqMbp]
    · have hPos : 0 < live := Nat.pos_of_ne_zero h0
      have hLt : live < 2 ^ k := Nat.lt_of_le_of_ne (Nat.le_trans (Nat.le_add_left live off) hFit) hFull
      have hEqMbp :
          (compiledJaggedProgTotal (k := k) off live).toMBP C =
            jaggedIntervalMbp C off live hFit := by
        unfold compiledJaggedProgTotal
        simp only [ok, h0, hFull, and_false, ↓reduceIte]
        exact compiledJaggedProg_toMBP_eq C off live hPos hLt hFit
      rw [hEqMbp]

/-- Closed-form Boolean characterization of `compiledJaggedProgTotal` for all `off + live ≤ 2^k`. -/
theorem compiledJaggedProgTotal_evalBool_eq_if {R : Type u} (C : CommRingModel R) {k : Nat}
    (off live : Nat) (hFit : off + live ≤ 2 ^ k) (x y : Fin k → Bool) :
    evalBool2 C ((compiledJaggedProgTotal (k := k) off live).toMBP C) x y =
      (if toNatBits x < live ∧ toNatBits y = off + toNatBits x then C.one else C.zero) := by
  rw [compiledJaggedProgTotal_evalBool_eq C off live hFit x y,
      jaggedIntervalMbp_evalBool C off live hFit x y]

/-- Exact MLE agreement between `compiledJaggedProgTotal` and `jaggedIntervalMbp` for all `off + live ≤ 2^k`. -/
theorem compiledJaggedProgTotal_mle_eq {R : Type u} (C : CommRingModel R) {k : Nat}
    (off live : Nat) (hFit : off + live ≤ 2 ^ k) (z : Fin (k + k) → R) :
    mle C (evalBool C ((compiledJaggedProgTotal (k := k) off live).toMBP C)) z =
      mle C (evalBool C (jaggedIntervalMbp C off live hFit)) z := by
  refine congrArg (fun fn => mle C fn z) ?_
  funext xy
  have hEta : packPairVec (fun t => xy (leftCoord t)) (fun t => xy (rightCoord t)) = xy := by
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
  rw [← hEta]
  exact compiledJaggedProgTotal_evalBool_eq C off live hFit
    (fun t => xy (leftCoord t)) (fun t => xy (rightCoord t))

/-- **Total End-to-End Compiled `UInt64`-Scratch Jagged MLE Theorem:**
Across all `off + live ≤ 2^k` (including `live = 0` and `live = 2^k`), `evalCompiledMbp` on
`compiledJaggedProgTotal` computes the exact multilinear extension of `jaggedIntervalMbp`. -/
theorem compiledJaggedProgTotal_evalCompiledMbp_eq_jaggedMle {F : Type} {k : Nat}
    {C : CommRingModel F} (env : ScratchModelEnv F (k + k) C) (hk : k + k < 2 ^ 60)
    (off live : Nat) (hFit : off + live ≤ 2 ^ k) (t : List F)
    (hCap : t.length + 3 + 5 * 3 * (compiledJaggedProgTotal (k := k) off live).layers.length + 1 < 2 ^ 62) :
    (topScratch (ModelHandle env)
      (evalCompiledMbp (ModelHandle env) (compiledJaggedProgTotal (k := k) off live) t)).val =
      mle C (evalBool C (jaggedIntervalMbp C off live hFit)) env.point := by
  rw [evalCompiledMbp_eq_mle env hk (by decide) (compiledJaggedProgTotal (k := k) off live)
        (compiledJaggedProgTotal_isReadOnce C off live) t hCap,
      compiledJaggedProgTotal_mle_eq C off live hFit env.point]

/-! ## 6. Closed 0-Argument Premise & Regression Witnesses -/

/-- Closed concrete witness: 3-bit XOR-swizzle `F2LinearLayout` (`detF2 = true`, invertible). -/
theorem f2LinearLayout_swizzle3_det_witness :
    detF2 (b := 3) (fun r c =>
      match r.val, c.val with
      | 0, 0 => true | 0, 2 => true
      | 1, 1 => true | 1, 2 => true
      | 2, 2 => true
      | _, _ => false) = true := by
  let M : F2Mat 3 3 := fun r c =>
    match r.val, c.val with
    | 0, 0 => true | 0, 2 => true
    | 1, 1 => true | 1, 2 => true
    | 2, 2 => true
    | _, _ => false
  apply detF2_of_involution M
  suffices h : ∀ i j, f2MatMul M M i j = f2Identity 3 i j from funext fun i => funext (h i)
  unfold M
  decide

/-- Closed concrete witness: broadcast within the same SRAM word (`segProj = bankProj`) is conflict-free. -/
theorem segmentFreeBankConflict_broadcast_witness :
    checkSegmentFreeBankConflict 2 [[true, false]] [[true, false]] = true := by
  decide

/-- Closed concrete witness: same SRAM bank with distinct words (`segProj ≠ bankProj`) is rejected. -/
theorem segmentFreeBankConflict_conflict_witness :
    checkSegmentFreeBankConflict 2 [[true, false]] [[false, true]] = false := by
  decide

/-- Closed concrete witness establishing `MBP.IsReadOnce` on `compiledJaggedProgTotal` at `live = 0`. -/
theorem compiledJaggedProgTotal_zero_isReadOnce_witness :
    ((compiledJaggedProgTotal (k := 2) 0 0).toMBP intRingModel).IsReadOnce :=
  compiledJaggedProgTotal_isReadOnce intRingModel 0 0

/-- Closed concrete witness establishing `MBP.IsReadOnce` on `compiledJaggedProgTotal` at `live = 2^k`. -/
theorem compiledJaggedProgTotal_full_isReadOnce_witness :
    ((compiledJaggedProgTotal (k := 2) 0 4).toMBP intRingModel).IsReadOnce :=
  compiledJaggedProgTotal_isReadOnce intRingModel 0 4

/-- Closed concrete witness establishing `MBP.IsReadOnce` on `hadamardAlignedMbp` of two 2-bit `prefixLtMbp`s. -/
theorem hadamardAlignedMbp_isReadOnce_witness :
    ∃ M : MBP Int (2 + 2) (2 * 2),
      hadamardAlignedMbp intRingModel (by decide : 0 < 2)
        (prefixLtMbp intRingModel (fun _ : Fin 2 => true))
        (prefixLtMbp intRingModel (fun i : Fin 2 => decide (i.val = 1))) = some M ∧
      M.IsReadOnce := by
  let M₁ := prefixLtMbp intRingModel (fun _ : Fin 2 => true)
  let M₂ := prefixLtMbp intRingModel (fun i : Fin 2 => decide (i.val = 1))
  cases h : hadamardAlignedMbp intRingModel (by decide : 0 < 2) M₁ M₂ with
  | none =>
    have hSome : (hadamardAlignedMbp intRingModel (by decide : 0 < 2) M₁ M₂).isSome = true := by
      decide
    rw [h] at hSome
    cases hSome
  | some M =>
    exact ⟨M, rfl, hadamardAlignedMbp_isReadOnce intRingModel (by decide)
      (prefixLtMbp_isReadOnce intRingModel _) h⟩

end Aurora.Proof.JaggedLayout

end