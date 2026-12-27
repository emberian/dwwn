module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic
public import Aurora.Exec.KeccakBytes

/-!
# Dealerless 3-Party Zero-Leak 48-Order Flow Clearing

Mechanizes the three-party `(1, 3)` replicated secret sharing (RSS) preprocessing and
48-order clamped zero-depth-leak clearing step whose wire bytes (`FlowClear`,
`ZeroLeakOutcome`, and `ZLSTK001` `ZeroLeakSeatStock`) match Solana²'s `flow_zero_leak`
protocol byte-for-byte.

1. **Exact Constants & Rings**: `Q0 = 2^61 - 2^54 + 1`, `Q1 = 2^61 - 139263`,
   `THETA = 1,056,832`, `HALF_Q1 = (Q1 - 1) / 2`, `GF(2^128)` polynomial multiplication
   modulo `X^128 + X^7 + X^2 + X + 1` (`0x87`), `gf2RingModel`, and `fpQ1RingModel`.
2. **Zero-Dealer `(1, 3)` RSS Algebra & Constructive Secrecy (`TrioRss`)**:
   - `trioLocalMul_sum_eq`: local 3-party RSS multiplication with zero-sum pairwise pads
     reconstructs exact products over any `CommRingModel` (specialized to `GF(2)`, `GF(2^128)`,
     and `𝔽_{Q1}`), while every party's local function accepts ONLY its own two-share view.
   - `trio_single_party_share_bijection`: constructive bijection showing any single party's
     2-share view is consistent with a unique completion to ANY target secret.
   - `trioRerandAdditive_sum_eq` & `trioRerandAdditive_other_bijection`: zero-communication
     zero-sum additive re-randomization hides every other party's final additive share.
3. **Dealerless `DaBitShare`, `< Q1` `BitMask61Share`, & SPDZ Active Integrity**:
   - `dabit_xor_lift_q1_exact`: two-step arithmetic XOR (`x + y - 2xy mod Q1`) lifts a
     `(1, 3)` RSS bit into `𝔽_{Q1}` with exact `GF(2^128)` and `𝔽_{Q1}^2` SPDZ MAC shares.
   - `bitMask61_from_dabits_exact`: 61 verified daBits passing `ltConstBits ... Q1` sum
     locally across 3 seats mod `Q1` to the exact integer `∑ 2^k b_k < Q1` with zero wraparound.
   - `spdz_gf128_tamper_detected` & `spdz_q1_tick_tamper_detected`: any corrupted bit or
     tick opening fails the SPDZ MAC check for every nonzero MAC key.
4. **48-Order Zero-Leak Clearing Soundness & Off-Tick Whale Blindness**:
   - `inSignInterval_exact_48_orders` & `riesel61Extract_exact_48_orders`: exact sign testing
     and 65-bit Riesel-61 integer recovery across `|m| ≤ 48 * 2^30`, noise `|e| < 2^80`,
     and quorum size `≤ 1024` without mod-`Q0` carry MPC.
   - `walrasianClearingTick_optimal` & `clear48Orders_matches_walrasian`: 3-party masked
     clearing recovers the exact volume-maximizing Walrasian tick, matched lots, search bits,
     and clamped grain allocations.
   - `trio_masked_gaps_zero_leak_bijection`: explicit involutive retargeting of the 127 gap masks
     between any two share families.
   - `trio_masked_transcript_zero_leak_bijection`: for any two valid books with the same `p*` and
     terminal sums at `p*`, each with its own Hint-MLWE projections and noise, an explicit
     bijection on (gap masks, terminal masks) under which the second book opens the same 127
     masked gaps, the same 4 (or 5) masked terminals, and clears to the same outcome.
5. **Exact Wire Encodings (`FlowClear`, `ZeroLeakOutcome`, `ZLSTK001`)**:
   - `FlowClear.fromBytes_toBytes` and `ZeroLeakOutcome.fromBytes_toBytes`.
6. **Isolated Trio Engine**:
   - Three seats, each built from ONLY its own `(seedRight, seedLeft)` and fed only its left
     neighbour's two reshares; pairwise streams are domain-separated by pair, roster, slot,
     reserve flag and triple budget; mask candidates are filtered to `< Q1` by the public range
     vote, with `EXTRA_MASK_CANDIDATES` spares.
   - `runTrioPreprocessing_sound`: for every session and EVERY three pairwise seeds, the three
     emitted preps satisfy `TrioPrepSound` (every mask, daBit and triple, with its MACs).
-/

set_option autoImplicit false
set_option maxRecDepth 4096

public section

namespace Aurora.Protocol.Markets.DealerlessTrioFlowClearing

open Aurora.Prelude
open Aurora.Exec.KeccakDuplexMerkle

/-! ## 1. Exact Workshop Constants & Ring Algebra -/

/-- First 61-bit CRT prime: Riesel-61 `2^61 - 2^54 + 1`. -/
@[expose] def Q0 : Nat := 0x1fc0000000000001

/-- Second 61-bit CRT prime: `2^61 - 139263`. -/
@[expose] def Q1 : Nat := 0x1ffffffffffde001

/-- Multiplicative inverse `Q0^{-1} mod Q1`. -/
@[expose] def Q0_INV_MOD_Q1 : Nat := 0x109a74f86e8c0721

/-- Composite 122-bit Hint-MLWE modulus `Q = Q0 * Q1`. -/
@[expose] def MODULUS_Q : Nat := Q0 * Q1

/-- Message scaling factor `Δ = 2^82`. -/
@[expose] def FLOW_DELTA : Nat := 2 ^ 82

/-- Rounding offset `⌊(Δ / 2) / Q0⌋ = 1,056,832`. -/
@[expose] def THETA : Nat := 1056832

/-- Positive half `(Q1 - 1) / 2 = 1,152,921,504,606,777,344`. -/
@[expose] def HALF_Q1 : Nat := (Q1 - 1) / 2

/-- Number of price ticks per side (`0..127`). -/
@[expose] def FLOW_TICKS : Nat := 128

/-- Number of adjacent inter-tick gaps (`0..126`). -/
@[expose] def GAP_COUNT : Nat := 127

/-- Grains per lot. -/
@[expose] def GRAINS : Nat := 256

/-- Maximum admitted orders in one zero-leak batch. -/
@[expose] def MAX_BATCH_ORDERS : Nat := 48

/-- Maximum lot quantity per single order in the 48-order bound (`2^30`). -/
@[expose] def MAX_ORDER_LOTS : Nat := 2 ^ 30

/-- Maximum aggregate lot volume across 48 orders (`48 * 2^30`). -/
@[expose] def MAX_BATCH_LOTS : Nat := MAX_BATCH_ORDERS * MAX_ORDER_LOTS

/-- Phase-1 AND-gate budget, `flow_zero_leak::MAX_PHASE1_AND_GATES`. -/
@[expose] def MAX_PHASE1_AND_GATES : Nat := 34000

/-- Phase-2 AND-gate budget, `flow_zero_leak::MAX_PHASE2_AND_GATES`. -/
@[expose] def MAX_PHASE2_AND_GATES : Nat := 42000

/-- Exact 8-byte magic prefix `b"ZLSTK001"` for `ZeroLeakSeatStock`. -/
@[expose] def STOCK_MAGIC : ByteArray :=
  ByteArray.mk #[0x5a, 0x4c, 0x53, 0x54, 0x4b, 0x30, 0x30, 0x31]

/-- Exact 8-byte magic prefix `b"ZLCLR001"` for `ZeroLeakClearingCert`. -/
@[expose] def CERT_MAGIC : ByteArray :=
  ByteArray.mk #[0x5a, 0x4c, 0x43, 0x4c, 0x52, 0x30, 0x30, 0x31]

theorem q0_exact : Q0 = 2 ^ 61 - 2 ^ 54 + 1 := by decide
theorem q1_exact : Q1 = 2 ^ 61 - 139263 := by decide
theorem q0_lt_q1 : Q0 < Q1 := by decide
theorem q0_pos : 0 < Q0 := by decide
theorem q1_pos : 0 < Q1 := by decide
theorem q1_eq_two_half_add_one : Q1 = 2 * HALF_Q1 + 1 := by decide
theorem theta_eq_floor : THETA = (FLOW_DELTA / 2) / Q0 := by decide
theorem q0_mul_inv_mod_q1 : (Q0 * Q0_INV_MOD_Q1) % Q1 = 1 := by decide
theorem theta_mul_q0_bounds :
    FLOW_DELTA / 2 - Q0 < Q0 * THETA ∧ Q0 * THETA ≤ FLOW_DELTA / 2 := by decide

/-! ### `GF(2^128)` Polynomial Multiplication (`X^128 + X^7 + X^2 + X + 1`, `0x87`) -/

/-- One multiply-by-`X` reduction step in `GF(2)[X] / (X^128 + X^7 + X^2 + X + 1)`. -/
@[inline, expose] def gf128Step (a : BitVec 128) : BitVec 128 :=
  let shifted := a <<< 1
  if a.msb then shifted ^^^ (0x87#128) else shifted

@[expose] def gf128MulLoop : Nat → BitVec 128 → BitVec 128 → BitVec 128 → BitVec 128
  | 0, _, _, acc => acc
  | n + 1, a, b, acc =>
    let acc' := if b.getLsbD 0 then acc ^^^ a else acc
    gf128MulLoop n (gf128Step a) (b >>> 1) acc'

/-- `GF(2^128)` multiplication bit-identical to `flow_zero_leak::gf128_mul`. -/
@[expose] def gf128Mul (a b : BitVec 128) : BitVec 128 :=
  gf128MulLoop 128 a b 0#128

/-- Embed a `Bool` into `{0, 1} ⊆ GF(2^128)`. -/
@[inline, expose] def boolToBv128 (b : Bool) : BitVec 128 :=
  if b then 1#128 else 0#128

private theorem gf128Step_zero : gf128Step 0#128 = 0#128 := by decide

private theorem gf128Step_xor (x y : BitVec 128) :
    gf128Step (x ^^^ y) = gf128Step x ^^^ gf128Step y := by
  unfold gf128Step
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.msb_xor, BitVec.getLsbD_xor]
  cases x.msb <;> cases y.msb <;>
    simp only [Bool.xor_false, Bool.xor_true,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and] <;>
    by_cases hlt : i < 1 <;>
    simp only [hlt, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.false_and, Bool.true_and] <;>
    cases (x.getLsbD (i - 1)) <;> cases (y.getLsbD (i - 1)) <;>
    cases ((0x87#128).getLsbD i) <;> rfl

private theorem gf128MulLoop_acc (n : Nat) (a b acc : BitVec 128) :
    gf128MulLoop n a b acc = acc ^^^ gf128MulLoop n a b 0#128 := by
  induction n generalizing a b acc with
  | zero => simp [gf128MulLoop]
  | succ n ih =>
    simp only [gf128MulLoop]
    rw [ih (gf128Step a) (b >>> 1) (if b.getLsbD 0 then acc ^^^ a else acc)]
    rw [ih (gf128Step a) (b >>> 1) (if b.getLsbD 0 then 0#128 ^^^ a else 0#128)]
    cases b.getLsbD 0 <;> simp [BitVec.xor_assoc]

private theorem gf128MulLoop_zero_right (n : Nat) (a : BitVec 128) :
    gf128MulLoop n a 0#128 0#128 = 0#128 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [gf128MulLoop]
    have h0 : (0#128 : BitVec 128).getLsbD 0 = false := rfl
    have hs : (0#128 : BitVec 128) >>> 1 = 0#128 := rfl
    rw [h0, hs]
    exact ih (gf128Step a)

private theorem gf128MulLoop_xor_left (n : Nat) (a₁ a₂ b : BitVec 128) :
    gf128MulLoop n (a₁ ^^^ a₂) b 0#128 =
      gf128MulLoop n a₁ b 0#128 ^^^ gf128MulLoop n a₂ b 0#128 := by
  induction n generalizing a₁ a₂ b with
  | zero => simp [gf128MulLoop]
  | succ n ih =>
    simp only [gf128MulLoop, BitVec.zero_xor]
    rw [gf128Step_xor]
    cases b.getLsbD 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (gf128Step a₁) (gf128Step a₂) (b >>> 1)
    · simp only [↓reduceIte]
      rw [gf128MulLoop_acc, gf128MulLoop_acc n (gf128Step a₁), gf128MulLoop_acc n (gf128Step a₂)]
      rw [ih (gf128Step a₁) (gf128Step a₂) (b >>> 1)]
      ac_rfl

private theorem gf128MulLoop_xor_right (n : Nat) (a b₁ b₂ : BitVec 128) :
    gf128MulLoop n a (b₁ ^^^ b₂) 0#128 =
      gf128MulLoop n a b₁ 0#128 ^^^ gf128MulLoop n a b₂ 0#128 := by
  induction n generalizing a b₁ b₂ with
  | zero => simp [gf128MulLoop]
  | succ n ih =>
    simp only [gf128MulLoop, BitVec.zero_xor, BitVec.getLsbD_xor]
    have hshr : (b₁ ^^^ b₂) >>> 1 = (b₁ >>> 1) ^^^ (b₂ >>> 1) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
    rw [hshr]
    cases b₁.getLsbD 0 <;> cases b₂.getLsbD 0 <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
    · exact ih (gf128Step a) (b₁ >>> 1) (b₂ >>> 1)
    · rw [gf128MulLoop_acc, gf128MulLoop_acc n (gf128Step a) (b₂ >>> 1) a, ih]
      ac_rfl
    · rw [gf128MulLoop_acc, gf128MulLoop_acc n (gf128Step a) (b₁ >>> 1) a, ih]
      ac_rfl
    · rw [gf128MulLoop_acc n (gf128Step a) (b₁ >>> 1) a,
          gf128MulLoop_acc n (gf128Step a) (b₂ >>> 1) a, ih]
      have hself : a ^^^ gf128MulLoop n (gf128Step a) (b₁ >>> 1) 0#128 ^^^
          (a ^^^ gf128MulLoop n (gf128Step a) (b₂ >>> 1) 0#128) =
          (a ^^^ a) ^^^ (gf128MulLoop n (gf128Step a) (b₁ >>> 1) 0#128 ^^^
            gf128MulLoop n (gf128Step a) (b₂ >>> 1) 0#128) := by ac_rfl
      rw [hself, BitVec.xor_self, BitVec.zero_xor]

theorem gf128Mul_zero_right (a : BitVec 128) : gf128Mul a 0#128 = 0#128 :=
  gf128MulLoop_zero_right 128 a

theorem gf128Mul_one_right (a : BitVec 128) : gf128Mul a 1#128 = a := by
  unfold gf128Mul gf128MulLoop
  have h0 : (1#128 : BitVec 128).getLsbD 0 = true := rfl
  have hs : (1#128 : BitVec 128) >>> 1 = 0#128 := rfl
  rw [h0, hs]
  simp only [↓reduceIte, BitVec.zero_xor]
  rw [gf128MulLoop_acc, gf128MulLoop_zero_right, BitVec.xor_zero]

theorem gf128Mul_bool (a : BitVec 128) (b : Bool) :
    gf128Mul a (boolToBv128 b) = if b then a else 0#128 := by
  cases b
  · exact gf128Mul_zero_right a
  · exact gf128Mul_one_right a

theorem gf128Mul_xor_left (a₁ a₂ b : BitVec 128) :
    gf128Mul (a₁ ^^^ a₂) b = gf128Mul a₁ b ^^^ gf128Mul a₂ b :=
  gf128MulLoop_xor_left 128 a₁ a₂ b

theorem gf128Mul_xor_right (a b₁ b₂ : BitVec 128) :
    gf128Mul a (b₁ ^^^ b₂) = gf128Mul a b₁ ^^^ gf128Mul a b₂ :=
  gf128MulLoop_xor_right 128 a b₁ b₂

/-! ### Constructive `CommRingModel` Instances for `GF(2)` and `𝔽_{Q1}` -/

/-- `GF(2)` as a constructive `CommRingModel Bool`. -/
@[expose] def gf2RingModel : CommRingModel Bool where
  zero := false
  one := true
  add := xor
  mul := and
  neg := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_zero := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_one := by decide
  zero_mul := by decide
  mul_zero := by decide
  left_distrib := by decide
  right_distrib := by decide

/-- Addition in `𝔽_{Q1}`. -/
@[inline, expose] def addQ1 (a b : Nat) : Nat := (a + b) % Q1

/-- Subtraction in `𝔽_{Q1}` for canonical `a, b < Q1` (safe for any `a, b`). -/
@[inline, expose] def subQ1 (a b : Nat) : Nat := (a % Q1 + Q1 - b % Q1) % Q1

/-- Multiplication in `𝔽_{Q1}`. -/
@[inline, expose] def mulQ1 (a b : Nat) : Nat := (a * b) % Q1

instance : Inhabited (Fin Q1) := ⟨⟨0, q1_pos⟩⟩

/-- `𝔽_{Q1}` as a constructive `CommRingModel (Fin Q1)`. -/
@[expose] def fpQ1RingModel : CommRingModel (Fin Q1) where
  zero := ⟨0, q1_pos⟩
  one := ⟨1, by decide⟩
  add a b := ⟨(a.val + b.val) % Q1, Nat.mod_lt _ q1_pos⟩
  mul a b := ⟨(a.val * b.val) % Q1, Nat.mod_lt _ q1_pos⟩
  neg a := ⟨(Q1 - a.val) % Q1, Nat.mod_lt _ q1_pos⟩
  add_assoc a b c := by
    apply Fin.ext; dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    conv => rhs; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  add_comm a b := by apply Fin.ext; dsimp only; rw [Nat.add_comm]
  zero_add a := by apply Fin.ext; dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_zero a := by apply Fin.ext; dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
  add_left_neg a := by
    apply Fin.ext; dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]
  mul_assoc a b c := by
    apply Fin.ext; dsimp only
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
    conv => rhs; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  mul_comm a b := by apply Fin.ext; dsimp only; rw [Nat.mul_comm]
  one_mul a := by apply Fin.ext; dsimp only; rw [Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
  mul_one a := by apply Fin.ext; dsimp only; rw [Nat.mul_one, Nat.mod_eq_of_lt a.isLt]
  zero_mul a := by apply Fin.ext; dsimp only; rw [Nat.zero_mul, Nat.zero_mod]
  mul_zero a := by apply Fin.ext; dsimp only; rw [Nat.mul_zero, Nat.zero_mod]
  left_distrib a b c := by
    apply Fin.ext; dsimp only
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.left_distrib, Nat.add_mod]
  right_distrib a b c := by
    apply Fin.ext; dsimp only
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.right_distrib, Nat.add_mod]

/-! ## 2. Zero-Dealer 3-Party `(1, 3)` Replicated Secret Sharing (`TrioRss`) -/

/-- A `(1, 3)` replicated secret sharing `x = s01 + s12 + s20`:
- Party `0` holds ONLY `(s01, s20)` (never sees `s12`),
- Party `1` holds ONLY `(s12, s01)` (never sees `s20`),
- Party `2` holds ONLY `(s20, s12)` (never sees `s01`). -/
structure TrioRss (R : Type) where
  s01 : R
  s12 : R
  s20 : R
  deriving DecidableEq, Repr

/-- Exact 2-share `(right, left)` view visible to party `p : Fin 3`. -/
@[expose] def TrioRss.view {R : Type} (s : TrioRss R) (p : Fin 3) : R × R :=
  match p.val with
  | 0 => (s.s01, s.s20)
  | 1 => (s.s12, s.s01)
  | _ => (s.s20, s.s12)

/-- Reconstructed secret `s01 + s12 + s20` in ring `C`. -/
@[expose] def TrioRss.reconstruct {R : Type} (C : CommRingModel R) (s : TrioRss R) : R :=
  C.add (C.add s.s01 s.s12) s.s20

/-- Local RSS multiplication executed by ONE isolated party holding ONLY its 2-share views
`(uRight, uLeft)`, `(vRight, vLeft)`, and zero-sum pad view `(padRight, padLeft)`. -/
@[expose] def trioLocalMulParty {R : Type} (C : CommRingModel R)
    (uView vView padView : R × R) : R :=
  let prod := C.add (C.add (C.mul uView.1 vView.1) (C.mul uView.1 vView.2)) (C.mul uView.2 vView.1)
  C.add prod (C.ringSub padView.1 padView.2)

/-- Zero-sum additive re-randomization executed by ONE isolated party holding ONLY
`(xRight, xLeft)` and `(padRight, padLeft)`: produces an additive share `(xRight + padRight - padLeft)`
that is completely hidden from both other parties while preserving the sum. -/
@[expose] def trioRerandAdditiveParty {R : Type} (C : CommRingModel R)
    (xView padView : R × R) : R :=
  C.add xView.1 (C.ringSub padView.1 padView.2)

private theorem zeroSumPad_cancel {R : Type} (C : CommRingModel R) (p01 p12 p20 : R) :
    C.add (C.add (C.ringSub p01 p20) (C.ringSub p12 p01)) (C.ringSub p20 p12) = C.zero := by
  unfold CommRingModel.ringSub
  calc C.add (C.add (C.add p01 (C.neg p20)) (C.add p12 (C.neg p01))) (C.add p20 (C.neg p12))
      = C.add (C.add (C.add p01 (C.neg p01)) (C.add (C.neg p20) p12)) (C.add p20 (C.neg p12)) := by
          congr 1
          calc C.add (C.add p01 (C.neg p20)) (C.add p12 (C.neg p01))
              = C.add (C.add p01 (C.neg p20)) (C.add (C.neg p01) p12) := by rw [C.add_comm p12]
            _ = C.add (C.add p01 (C.neg p01)) (C.add (C.neg p20) p12) := C.add_four_interchange _ _ _ _
    _ = C.add (C.add (C.neg p20) p12) (C.add p20 (C.neg p12)) := by
          rw [C.add_right_neg, C.zero_add]
    _ = C.add (C.add (C.neg p20) p20) (C.add p12 (C.neg p12)) := C.add_four_interchange _ _ _ _
    _ = C.zero := by rw [C.add_left_neg, C.add_right_neg, C.zero_add]

/-- **3-Party RSS Local Multiplication Exactness**: summing the three isolated parties'
local products (with zero-sum pairwise pads) equals `(u01 + u12 + u20) * (v01 + v12 + v20)`
over any `CommRingModel R`. -/
theorem trioLocalMul_sum_eq {R : Type} (C : CommRingModel R) (u v pad : TrioRss R) :
    C.add (C.add
      (trioLocalMulParty C (u.view ⟨0, by decide⟩) (v.view ⟨0, by decide⟩) (pad.view ⟨0, by decide⟩))
      (trioLocalMulParty C (u.view ⟨1, by decide⟩) (v.view ⟨1, by decide⟩) (pad.view ⟨1, by decide⟩)))
      (trioLocalMulParty C (u.view ⟨2, by decide⟩) (v.view ⟨2, by decide⟩) (pad.view ⟨2, by decide⟩))
    = C.mul (u.reconstruct C) (v.reconstruct C) := by
  simp only [trioLocalMulParty, TrioRss.view, TrioRss.reconstruct]
  let m0 := C.add (C.add (C.mul u.s01 v.s01) (C.mul u.s01 v.s20)) (C.mul u.s20 v.s01)
  let m1 := C.add (C.add (C.mul u.s12 v.s12) (C.mul u.s12 v.s01)) (C.mul u.s01 v.s12)
  let m2 := C.add (C.add (C.mul u.s20 v.s20) (C.mul u.s20 v.s12)) (C.mul u.s12 v.s20)
  let z0 := C.ringSub pad.s01 pad.s20
  let z1 := C.ringSub pad.s12 pad.s01
  let z2 := C.ringSub pad.s20 pad.s12
  change C.add (C.add (C.add m0 z0) (C.add m1 z1)) (C.add m2 z2) = _
  have hpad : C.add (C.add (C.add m0 z0) (C.add m1 z1)) (C.add m2 z2) =
      C.add (C.add m0 m1) m2 := by
    calc C.add (C.add (C.add m0 z0) (C.add m1 z1)) (C.add m2 z2)
        = C.add (C.add (C.add m0 m1) (C.add z0 z1)) (C.add m2 z2) := by
            congr 1; exact C.add_four_interchange m0 m1 z0 z1
      _ = C.add (C.add (C.add m0 m1) m2) (C.add (C.add z0 z1) z2) :=
            C.add_four_interchange _ _ _ _
      _ = C.add (C.add m0 m1) m2 := by
            rw [zeroSumPad_cancel C pad.s01 pad.s12 pad.s20, C.add_zero]
  rw [hpad]
  have hmul : C.mul (C.add (C.add u.s01 u.s12) u.s20) (C.add (C.add v.s01 v.s12) v.s20) =
      C.add
        (C.add (C.add (C.add (C.mul u.s01 v.s01) (C.mul u.s01 v.s12)) (C.mul u.s01 v.s20))
               (C.add (C.add (C.mul u.s12 v.s01) (C.mul u.s12 v.s12)) (C.mul u.s12 v.s20)))
        (C.add (C.add (C.mul u.s20 v.s01) (C.mul u.s20 v.s12)) (C.mul u.s20 v.s20)) := by
    rw [C.right_distrib, C.right_distrib, C.left_distrib, C.left_distrib, C.left_distrib,
        C.left_distrib, C.left_distrib, C.left_distrib]
  rw [hmul]
  let t00 := C.mul u.s01 v.s01; let t01 := C.mul u.s01 v.s12; let t02 := C.mul u.s01 v.s20
  let t10 := C.mul u.s12 v.s01; let t11 := C.mul u.s12 v.s12; let t12 := C.mul u.s12 v.s20
  let t20 := C.mul u.s20 v.s01; let t21 := C.mul u.s20 v.s12; let t22 := C.mul u.s20 v.s20
  have h01 : C.add (C.add (C.add t00 t02) t20) (C.add (C.add t11 t10) t01) =
      C.add (C.add (C.add t00 t01) t02) (C.add (C.add t10 t11) t20) := by
    calc C.add (C.add (C.add t00 t02) t20) (C.add (C.add t11 t10) t01)
        = C.add (C.add (C.add t00 t02) (C.add t11 t10)) (C.add t20 t01) := C.add_four_interchange _ _ _ _
      _ = C.add (C.add (C.add t00 t02) (C.add t10 t11)) (C.add t01 t20) := by
            rw [C.add_comm t11 t10, C.add_comm t20 t01]
      _ = C.add (C.add (C.add t00 t02) t01) (C.add (C.add t10 t11) t20) := C.add_four_interchange _ _ _ _
      _ = C.add (C.add (C.add t00 t01) t02) (C.add (C.add t10 t11) t20) := by
            congr 1; rw [C.add_assoc t00 t02 t01, C.add_comm t02 t01, ← C.add_assoc]
  have hfinal : C.add (C.add (C.add (C.add t00 t01) t02) (C.add (C.add t10 t11) t20))
      (C.add (C.add t22 t21) t12) =
      C.add (C.add (C.add (C.add t00 t01) t02) (C.add (C.add t10 t11) t12))
        (C.add (C.add t20 t21) t22) := by
    rw [C.add_assoc (C.add (C.add t00 t01) t02)]
    rw [C.add_assoc (C.add (C.add t00 t01) t02)]
    congr 1
    calc C.add (C.add (C.add t10 t11) t20) (C.add (C.add t22 t21) t12)
        = C.add (C.add (C.add t10 t11) t20) (C.add t12 (C.add t21 t22)) := by
            rw [C.add_comm (C.add t22 t21) t12, C.add_comm t22 t21]
      _ = C.add (C.add (C.add t10 t11) t12) (C.add t20 (C.add t21 t22)) :=
            C.add_four_interchange _ _ _ _
      _ = C.add (C.add (C.add t10 t11) t12) (C.add (C.add t20 t21) t22) := by
            rw [C.add_assoc t20 t21 t22]
  exact (congrArg (fun x => C.add x m2) h01).trans hfinal

/-- Specialized `GF(2)` 3-party RSS local multiplication exactness. -/
theorem trioLocalMul_gf2_sum_eq (u v pad : TrioRss Bool) :
    xor (xor
      (trioLocalMulParty gf2RingModel (u.view ⟨0, by decide⟩) (v.view ⟨0, by decide⟩) (pad.view ⟨0, by decide⟩))
      (trioLocalMulParty gf2RingModel (u.view ⟨1, by decide⟩) (v.view ⟨1, by decide⟩) (pad.view ⟨1, by decide⟩)))
      (trioLocalMulParty gf2RingModel (u.view ⟨2, by decide⟩) (v.view ⟨2, by decide⟩) (pad.view ⟨2, by decide⟩))
    = ((xor (xor u.s01 u.s12) u.s20) && (xor (xor v.s01 v.s12) v.s20)) :=
  trioLocalMul_sum_eq gf2RingModel u v pad

/-- Specialized `𝔽_{Q1}` 3-party RSS local multiplication exactness. -/
theorem trioLocalMul_q1_sum_eq (u v pad : TrioRss (Fin Q1)) :
    fpQ1RingModel.add (fpQ1RingModel.add
      (trioLocalMulParty fpQ1RingModel (u.view ⟨0, by decide⟩) (v.view ⟨0, by decide⟩) (pad.view ⟨0, by decide⟩))
      (trioLocalMulParty fpQ1RingModel (u.view ⟨1, by decide⟩) (v.view ⟨1, by decide⟩) (pad.view ⟨1, by decide⟩)))
      (trioLocalMulParty fpQ1RingModel (u.view ⟨2, by decide⟩) (v.view ⟨2, by decide⟩) (pad.view ⟨2, by decide⟩))
    = fpQ1RingModel.mul (u.reconstruct fpQ1RingModel) (v.reconstruct fpQ1RingModel) :=
  trioLocalMul_sum_eq fpQ1RingModel u v pad

/-- Local `GF(2^128)` RSS multiplication for one isolated party (uses only its 2-share views). -/
@[expose] def trioLocalMulGf128Party (uView vView padView : BitVec 128 × BitVec 128) : BitVec 128 :=
  gf128Mul uView.1 vView.1 ^^^ gf128Mul uView.1 vView.2 ^^^ gf128Mul uView.2 vView.1 ^^^
    padView.1 ^^^ padView.2

/-- Specialized `GF(2^128)` 3-party RSS local multiplication exactness (for SPDZ MAC generation). -/
theorem trioLocalMul_gf128_sum_eq (u v pad : TrioRss (BitVec 128)) :
    trioLocalMulGf128Party (u.view ⟨0, by decide⟩) (v.view ⟨0, by decide⟩) (pad.view ⟨0, by decide⟩) ^^^
    trioLocalMulGf128Party (u.view ⟨1, by decide⟩) (v.view ⟨1, by decide⟩) (pad.view ⟨1, by decide⟩) ^^^
    trioLocalMulGf128Party (u.view ⟨2, by decide⟩) (v.view ⟨2, by decide⟩) (pad.view ⟨2, by decide⟩)
    = gf128Mul (u.s01 ^^^ u.s12 ^^^ u.s20) (v.s01 ^^^ v.s12 ^^^ v.s20) := by
  simp only [trioLocalMulGf128Party, TrioRss.view, gf128Mul_xor_left, gf128Mul_xor_right]
  have hpad : ∀ x y z a b c : BitVec 128,
      (a ^^^ x ^^^ z) ^^^ (b ^^^ y ^^^ x) ^^^ (c ^^^ z ^^^ y) = a ^^^ b ^^^ c := by
    intro x y z a b c
    calc (a ^^^ x ^^^ z) ^^^ (b ^^^ y ^^^ x) ^^^ (c ^^^ z ^^^ y)
        = (a ^^^ b ^^^ c) ^^^ ((x ^^^ x) ^^^ (y ^^^ y) ^^^ (z ^^^ z)) := by ac_rfl
      _ = a ^^^ b ^^^ c := by simp [BitVec.xor_self]
  rw [hpad pad.s01 pad.s12 pad.s20]
  ac_rfl

/-- Zero-sum additive re-randomization preserves the reconstructed secret exactly. -/
theorem trioRerandAdditive_sum_eq {R : Type} (C : CommRingModel R) (x pad : TrioRss R) :
    C.add (C.add
      (trioRerandAdditiveParty C (x.view ⟨0, by decide⟩) (pad.view ⟨0, by decide⟩))
      (trioRerandAdditiveParty C (x.view ⟨1, by decide⟩) (pad.view ⟨1, by decide⟩)))
      (trioRerandAdditiveParty C (x.view ⟨2, by decide⟩) (pad.view ⟨2, by decide⟩))
    = x.reconstruct C := by
  simp only [trioRerandAdditiveParty, TrioRss.view, TrioRss.reconstruct]
  calc C.add (C.add (C.add x.s01 (C.ringSub pad.s01 pad.s20))
                    (C.add x.s12 (C.ringSub pad.s12 pad.s01)))
             (C.add x.s20 (C.ringSub pad.s20 pad.s12))
      = C.add (C.add (C.add x.s01 x.s12)
                     (C.add (C.ringSub pad.s01 pad.s20) (C.ringSub pad.s12 pad.s01)))
              (C.add x.s20 (C.ringSub pad.s20 pad.s12)) := by
          congr 1; exact C.add_four_interchange x.s01 x.s12 _ _
    _ = C.add (C.add (C.add x.s01 x.s12) x.s20)
              (C.add (C.add (C.ringSub pad.s01 pad.s20) (C.ringSub pad.s12 pad.s01))
                     (C.ringSub pad.s20 pad.s12)) := C.add_four_interchange _ _ _ _
    _ = C.add (C.add x.s01 x.s12) x.s20 := by
          rw [zeroSumPad_cancel C pad.s01 pad.s12 pad.s20, C.add_zero]

/-- Constructive unique completion of a single party's 2-share view `v = (right, left)`
to ANY target secret `target` in `C`. -/
@[expose] def TrioRss.complete {R : Type} (C : CommRingModel R) (p : Fin 3)
    (v : R × R) (target : R) : TrioRss R :=
  let missing := C.ringSub (C.ringSub target v.1) v.2
  match p.val with
  | 0 => ⟨v.1, missing, v.2⟩
  | 1 => ⟨v.2, v.1, missing⟩
  | _ => ⟨missing, v.2, v.1⟩

private theorem ringSub_add_cancel {R : Type} (C : CommRingModel R) (a b : R) :
    C.add (C.ringSub a b) b = a := by
  unfold CommRingModel.ringSub
  rw [C.add_assoc, C.add_left_neg, C.add_zero]

private theorem add_ringSub_cancel {R : Type} (C : CommRingModel R) (a b : R) :
    C.ringSub (C.add a b) b = a := by
  unfold CommRingModel.ringSub
  rw [C.add_assoc, C.add_right_neg, C.add_zero]

/-- **1-Party View Independence / Constructive Share Bijection**:
Fix any single party `p : Fin 3` and its two known pairwise shares `v`.
For any target secret `target`, `TrioRss.complete C p v target` is the UNIQUE `(1, 3)`
sharing matching party `p`'s view and reconstructing to `target`, with explicit two-sided
inverse `s ↦ (s.view p, s.reconstruct C)`. -/
theorem trio_single_party_share_bijection {R : Type} (C : CommRingModel R) (p : Fin 3) :
    (∀ (v : R × R) (target : R),
      (TrioRss.complete C p v target).view p = v ∧
      (TrioRss.complete C p v target).reconstruct C = target) ∧
    (∀ (s : TrioRss R),
      TrioRss.complete C p (s.view p) (s.reconstruct C) = s) ∧
    (∀ (v : R × R) (target : R) (s : TrioRss R),
      s.view p = v → s.reconstruct C = target → s = TrioRss.complete C p v target) := by
  have h1 : ∀ (v : R × R) (target : R),
      (TrioRss.complete C p v target).view p = v ∧
      (TrioRss.complete C p v target).reconstruct C = target := by
    intro v target
    rcases p with ⟨pv, hp⟩
    match pv with
    | 0 =>
      refine ⟨rfl, ?_⟩
      simp only [TrioRss.complete, TrioRss.reconstruct]
      rw [C.add_comm v.1, C.add_assoc, C.add_comm v.1 v.2, ← C.add_assoc,
          ringSub_add_cancel C, ringSub_add_cancel C]
    | 1 =>
      refine ⟨rfl, ?_⟩
      simp only [TrioRss.complete, TrioRss.reconstruct]
      rw [C.add_comm (C.add v.2 v.1), ← C.add_assoc, ringSub_add_cancel C, ringSub_add_cancel C]
    | 2 =>
      refine ⟨rfl, ?_⟩
      simp only [TrioRss.complete, TrioRss.reconstruct]
      rw [ringSub_add_cancel C, ringSub_add_cancel C]
    | pv + 3 => omega
  have h2 : ∀ (s : TrioRss R), TrioRss.complete C p (s.view p) (s.reconstruct C) = s := by
    intro s
    rcases p with ⟨pv, hp⟩
    match pv with
    | 0 =>
      simp only [TrioRss.complete, TrioRss.view, TrioRss.reconstruct]
      congr 1
      calc C.ringSub (C.ringSub (C.add (C.add s.s01 s.s12) s.s20) s.s01) s.s20
          = C.ringSub (C.ringSub (C.add (C.add s.s12 s.s20) s.s01) s.s01) s.s20 := by
              congr 2; rw [C.add_comm s.s01 s.s12, C.add_assoc, C.add_comm s.s01 s.s20, ← C.add_assoc]
        _ = C.ringSub (C.add s.s12 s.s20) s.s20 := by rw [add_ringSub_cancel C]
        _ = s.s12 := add_ringSub_cancel C _ _
    | 1 =>
      simp only [TrioRss.complete, TrioRss.view, TrioRss.reconstruct]
      congr 1
      calc C.ringSub (C.ringSub (C.add (C.add s.s01 s.s12) s.s20) s.s12) s.s01
          = C.ringSub (C.ringSub (C.add (C.add s.s20 s.s01) s.s12) s.s12) s.s01 := by
              congr 2; rw [C.add_comm (C.add s.s01 s.s12) s.s20, ← C.add_assoc]
        _ = C.ringSub (C.add s.s20 s.s01) s.s01 := by rw [add_ringSub_cancel C]
        _ = s.s20 := add_ringSub_cancel C _ _
    | 2 =>
      simp only [TrioRss.complete, TrioRss.view, TrioRss.reconstruct]
      congr 1
      rw [add_ringSub_cancel C, add_ringSub_cancel C]
    | pv + 3 => omega
  refine ⟨h1, h2, ?_⟩
  intro v target s hv hr
  rw [← hv, ← hr]
  exact (h2 s).symm

/-- Zero-sum re-randomization hides the left neighbour's final additive share from party `p`.
Party `p` holds `xView = (x_p, x_{p-1})` and pads `padView = (pad_{p,p+1}, pad_{p-1,p})`; the
left neighbour `p - 1` ends with `x_{p-1} + pad_{p-1,p} - pad_{p+1,p-1}`, whose last pad is the
one stream `p` does not hold. Every target value of that share is reached by exactly one value
of the missing pad, so `p`'s whole view is independent of it. (The right neighbour's share is
then fixed by the sum, `trioRerandAdditive_sum_eq`.) -/
theorem trioRerandAdditive_left_share_bijection {R : Type} (C : CommRingModel R)
    (xView padView : R × R) (targetShare : R) :
    let missingPad := C.ringSub (C.add xView.2 padView.2) targetShare
    C.add xView.2 (C.ringSub padView.2 missingPad) = targetShare ∧
    (∀ q : R, C.add xView.2 (C.ringSub padView.2 q) = targetShare → q = missingPad) := by
  intro missingPad
  have hsolve : ∀ q : R, C.add xView.2 (C.ringSub padView.2 q) = C.ringSub (C.add xView.2 padView.2) q := by
    intro q
    unfold CommRingModel.ringSub
    rw [C.add_assoc]
  refine ⟨?_, ?_⟩
  · rw [hsolve]
    unfold missingPad CommRingModel.ringSub
    rw [C.ringNeg_add_distrib, C.neg_neg, ← C.add_assoc, C.add_right_neg, C.zero_add]
  · intro q hq
    rw [hsolve] at hq
    have h1 : C.add (C.add xView.2 padView.2) (C.neg q) = targetShare := hq
    unfold missingPad CommRingModel.ringSub
    rw [← h1, C.ringNeg_add_distrib, C.neg_neg, ← C.add_assoc, C.add_right_neg, C.zero_add]

/-! ## 3. Dealerless Preprocessing (`DaBitShare`, `BitMask61Share`, `BeaverTripleShare`) & SPDZ MACs -/

/-- One GF(2) wire authenticated by a 128-bit SPDZ MAC share. -/
structure AuthBit where
  share : Bool
  mac : BitVec 128
  deriving DecidableEq, Repr, Inhabited

/-- Authenticated GF(2) Beaver triple share `([a], [b], [c = a ∧ b])`. -/
structure BeaverTripleShare where
  a : AuthBit
  b : AuthBit
  c : AuthBit
  deriving DecidableEq, Repr, Inhabited

/-- Authenticated uniform 61-bit mask `R ∈ [0, Q1)` shared in `𝔽_{Q1}` and as 61 GF(2) bits. -/
structure BitMask61Share where
  valueQ1 : Nat
  bits : Array AuthBit
  deriving DecidableEq, Repr, Inhabited

/-- Authenticated daBit share shared simultaneously in `GF(2)` and `𝔽_{Q1}` with 2-limb MAC. -/
structure DaBitShare where
  bit : AuthBit
  q1Share : Nat
  q1Mac0 : Nat
  q1Mac1 : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Single-use authenticated MPC preprocessing held exclusively by one seat for one batch. -/
structure ZeroLeakSeatPrep where
  seat : Nat
  isLead : Bool
  deltaMac : BitVec 128
  alphaQ1_0 : Nat
  alphaQ1_1 : Nat
  gapMasks : Array BitMask61Share
  daBits : Array DaBitShare
  termMasks : Array BitMask61Share
  phase1Triples : Array BeaverTripleShare
  phase2Triples : Array BeaverTripleShare
  deriving DecidableEq, Inhabited

/-- One `Explicit` (`tag = 1`) stock entry in `ZeroLeakSeatStock`. -/
structure ZeroLeakStockEntry where
  roster : Array Nat
  slotIdx : Nat
  prep : ZeroLeakSeatPrep
  deriving DecidableEq, Inhabited

/-- Wire-compatible `ZLSTK001` per-seat preprocessing stock. -/
structure ZeroLeakSeatStock where
  seat : Nat
  reserve : Bool
  nAndP1 : Nat
  nAndP2 : Nat
  entries : Array ZeroLeakStockEntry
  deriving DecidableEq, Inhabited

/-- Embed a Boolean into `Fin Q1`. -/
@[inline, expose] def boolToFinQ1 (b : Bool) : Fin Q1 :=
  ⟨b.toNat, by cases b <;> decide⟩

/-- Exact arithmetic XOR in `𝔽_{Q1}`: `x + y - 2 * x * y mod Q1`. -/
@[expose] def q1ArithXor (x y : Fin Q1) : Fin Q1 :=
  let F := fpQ1RingModel
  let p := F.mul x y
  F.ringSub (F.add x y) (F.add p p)

private theorem q1ArithXor_bool (a b : Bool) :
    q1ArithXor (boolToFinQ1 a) (boolToFinQ1 b) = boolToFinQ1 (xor a b) := by
  cases a <;> cases b <;> decide

/-- Step 1 of 3-party RSS daBit arithmetic XOR in `𝔽_{Q1}`: `X1 = B0 + B1 - 2 · (B0 · B1)`. -/
@[expose] def dabitStep1Rss (b : TrioRss Bool) (padP1 : TrioRss (Fin Q1)) : TrioRss (Fin Q1) :=
  let F := fpQ1RingModel
  let B0 : TrioRss (Fin Q1) := ⟨boolToFinQ1 b.s01, F.zero, F.zero⟩
  let B1 : TrioRss (Fin Q1) := ⟨F.zero, boolToFinQ1 b.s12, F.zero⟩
  let p1_0 := trioLocalMulParty F (B0.view ⟨0, by decide⟩) (B1.view ⟨0, by decide⟩) (padP1.view ⟨0, by decide⟩)
  let p1_1 := trioLocalMulParty F (B0.view ⟨1, by decide⟩) (B1.view ⟨1, by decide⟩) (padP1.view ⟨1, by decide⟩)
  let p1_2 := trioLocalMulParty F (B0.view ⟨2, by decide⟩) (B1.view ⟨2, by decide⟩) (padP1.view ⟨2, by decide⟩)
  ⟨F.ringSub (F.add B0.s01 B1.s01) (F.add p1_0 p1_0),
   F.ringSub (F.add B0.s12 B1.s12) (F.add p1_1 p1_1),
   F.ringSub (F.add B0.s20 B1.s20) (F.add p1_2 p1_2)⟩

/-- Step 2 of 3-party RSS daBit arithmetic XOR in `𝔽_{Q1}`: `Bq1 = X1 + B2 - 2 · (X1 · B2)`. -/
@[expose] def dabitStep2Rss (b : TrioRss Bool) (padP1 padP2 : TrioRss (Fin Q1)) : TrioRss (Fin Q1) :=
  let F := fpQ1RingModel
  let X1 := dabitStep1Rss b padP1
  let B2 : TrioRss (Fin Q1) := ⟨F.zero, F.zero, boolToFinQ1 b.s20⟩
  let p2_0 := trioLocalMulParty F (X1.view ⟨0, by decide⟩) (B2.view ⟨0, by decide⟩) (padP2.view ⟨0, by decide⟩)
  let p2_1 := trioLocalMulParty F (X1.view ⟨1, by decide⟩) (B2.view ⟨1, by decide⟩) (padP2.view ⟨1, by decide⟩)
  let p2_2 := trioLocalMulParty F (X1.view ⟨2, by decide⟩) (B2.view ⟨2, by decide⟩) (padP2.view ⟨2, by decide⟩)
  ⟨F.ringSub (F.add X1.s01 B2.s01) (F.add p2_0 p2_0),
   F.ringSub (F.add X1.s12 B2.s12) (F.add p2_1 p2_1),
   F.ringSub (F.add X1.s20 B2.s20) (F.add p2_2 p2_2)⟩

/-- Construct 3-party dealerless `DaBitShare`s via exact 2-step RSS arithmetic XOR in `𝔽_{Q1}`
followed by local RSS multiplication with `delta` (in `GF(2^128)`) and `alpha0, alpha1` (in `𝔽_{Q1}`).
Every intermediate product is computed solely by isolated `trioLocalMulParty` calls. -/
@[expose] def mkDealerlessDaBitTrio
    (b : TrioRss Bool) (delta : TrioRss (BitVec 128))
    (alpha0 alpha1 : TrioRss (Fin Q1))
    (padP1 padP2 padQ1Share padMac0 padMac1 : TrioRss (Fin Q1))
    (padBit : TrioRss Bool) (padBitMac : TrioRss (BitVec 128)) :
    DaBitShare × DaBitShare × DaBitShare :=
  let F := fpQ1RingModel
  let Bq1 := dabitStep2Rss b padP1 padP2
  let bBv : TrioRss (BitVec 128) := ⟨boolToBv128 b.s01, boolToBv128 b.s12, boolToBv128 b.s20⟩
  let mkSeat (p : Fin 3) : DaBitShare :=
    let bitShare := trioRerandAdditiveParty gf2RingModel (b.view p) (padBit.view p)
    let bitMac := trioLocalMulGf128Party (delta.view p) (bBv.view p) (padBitMac.view p)
    let qShare := trioRerandAdditiveParty F (Bq1.view p) (padQ1Share.view p)
    let qMac0 := trioLocalMulParty F (Bq1.view p) (alpha0.view p) (padMac0.view p)
    let qMac1 := trioLocalMulParty F (Bq1.view p) (alpha1.view p) (padMac1.view p)
    ⟨⟨bitShare, bitMac⟩, qShare.val, qMac0.val, qMac1.val⟩
  (mkSeat ⟨0, by decide⟩, mkSeat ⟨1, by decide⟩, mkSeat ⟨2, by decide⟩)

private theorem trioRss_reconstruct_lin_xor {R : Type} (C : CommRingModel R)
    (u v p : TrioRss R) :
    let w : TrioRss R :=
      ⟨C.ringSub (C.add u.s01 v.s01) (C.add p.s01 p.s01),
       C.ringSub (C.add u.s12 v.s12) (C.add p.s12 p.s12),
       C.ringSub (C.add u.s20 v.s20) (C.add p.s20 p.s20)⟩
    w.reconstruct C =
      C.ringSub (C.add (u.reconstruct C) (v.reconstruct C))
        (C.add (p.reconstruct C) (p.reconstruct C)) := by
  intro w
  simp only [w, TrioRss.reconstruct, CommRingModel.ringSub, C.ringNeg_add_distrib]
  have h1 : ∀ a b c d e f g h i : R,
      C.add (C.add (C.add (C.add a d) g) (C.add (C.add b e) h)) (C.add (C.add c f) i) =
      C.add (C.add (C.add (C.add a b) c) (C.add (C.add d e) f)) (C.add (C.add g h) i) := by
    intro a b c d e f g h i
    calc C.add (C.add (C.add (C.add a d) g) (C.add (C.add b e) h)) (C.add (C.add c f) i)
        = C.add (C.add (C.add (C.add a d) (C.add b e)) (C.add g h)) (C.add (C.add c f) i) := by
            congr 1; exact C.add_four_interchange (C.add a d) (C.add b e) g h
      _ = C.add (C.add (C.add (C.add a b) (C.add d e)) (C.add g h)) (C.add (C.add c f) i) := by
            congr 1; congr 1; exact C.add_four_interchange a b d e
      _ = C.add (C.add (C.add (C.add a b) (C.add d e)) (C.add c f)) (C.add (C.add g h) i) :=
            C.add_four_interchange _ _ _ _
      _ = C.add (C.add (C.add (C.add a b) c) (C.add (C.add d e) f)) (C.add (C.add g h) i) := by
            congr 1; exact C.add_four_interchange (C.add a b) c (C.add d e) f
  rw [h1]
  congr 1
  calc C.add (C.add (C.add (C.neg p.s01) (C.neg p.s01)) (C.add (C.neg p.s12) (C.neg p.s12)))
             (C.add (C.neg p.s20) (C.neg p.s20))
      = C.add (C.add (C.add (C.neg p.s01) (C.neg p.s12)) (C.add (C.neg p.s01) (C.neg p.s12)))
              (C.add (C.neg p.s20) (C.neg p.s20)) := by
          congr 1; exact C.add_four_interchange (C.neg p.s01) (C.neg p.s12) (C.neg p.s01) (C.neg p.s12)
    _ = C.add (C.add (C.add (C.neg p.s01) (C.neg p.s12)) (C.neg p.s20))
              (C.add (C.add (C.neg p.s01) (C.neg p.s12)) (C.neg p.s20)) :=
          C.add_four_interchange _ _ _ _

private theorem boolToBv128_xor (a b : Bool) :
    boolToBv128 a ^^^ boolToBv128 b = boolToBv128 (xor a b) := by
  cases a <;> cases b <;> decide

private theorem finQ1_add3_val (a b c : Fin Q1) :
    (fpQ1RingModel.add (fpQ1RingModel.add a b) c).val = (a.val + b.val + c.val) % Q1 := by
  simp only [fpQ1RingModel]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem dabitStep1Rss_reconstruct (b : TrioRss Bool) (padP1 : TrioRss (Fin Q1)) :
    (dabitStep1Rss b padP1).reconstruct fpQ1RingModel = boolToFinQ1 (xor b.s01 b.s12) := by
  let F := fpQ1RingModel
  let B0 : TrioRss (Fin Q1) := ⟨boolToFinQ1 b.s01, F.zero, F.zero⟩
  let B1 : TrioRss (Fin Q1) := ⟨F.zero, boolToFinQ1 b.s12, F.zero⟩
  let P1 : TrioRss (Fin Q1) :=
    ⟨trioLocalMulParty F (B0.view ⟨0, by decide⟩) (B1.view ⟨0, by decide⟩) (padP1.view ⟨0, by decide⟩),
     trioLocalMulParty F (B0.view ⟨1, by decide⟩) (B1.view ⟨1, by decide⟩) (padP1.view ⟨1, by decide⟩),
     trioLocalMulParty F (B0.view ⟨2, by decide⟩) (B1.view ⟨2, by decide⟩) (padP1.view ⟨2, by decide⟩)⟩
  have hB0 : B0.reconstruct F = boolToFinQ1 b.s01 := by
    simp only [B0, TrioRss.reconstruct, F.add_zero]
  have hB1 : B1.reconstruct F = boolToFinQ1 b.s12 := by
    simp only [B1, TrioRss.reconstruct, F.zero_add, F.add_zero]
  have hP1 : P1.reconstruct F = F.mul (boolToFinQ1 b.s01) (boolToFinQ1 b.s12) := by
    change F.add (F.add P1.s01 P1.s12) P1.s20 = _
    rw [trioLocalMul_sum_eq F B0 B1 padP1, hB0, hB1]
  change (⟨F.ringSub (F.add B0.s01 B1.s01) (F.add P1.s01 P1.s01),
           F.ringSub (F.add B0.s12 B1.s12) (F.add P1.s12 P1.s12),
           F.ringSub (F.add B0.s20 B1.s20) (F.add P1.s20 P1.s20)⟩ : TrioRss (Fin Q1)).reconstruct F = _
  rw [trioRss_reconstruct_lin_xor F B0 B1 P1, hB0, hB1, hP1]
  exact q1ArithXor_bool b.s01 b.s12

private theorem dabitStep2Rss_reconstruct (b : TrioRss Bool) (padP1 padP2 : TrioRss (Fin Q1)) :
    (dabitStep2Rss b padP1 padP2).reconstruct fpQ1RingModel =
      boolToFinQ1 (xor (xor b.s01 b.s12) b.s20) := by
  let F := fpQ1RingModel
  let X1 := dabitStep1Rss b padP1
  let B2 : TrioRss (Fin Q1) := ⟨F.zero, F.zero, boolToFinQ1 b.s20⟩
  let P2 : TrioRss (Fin Q1) :=
    ⟨trioLocalMulParty F (X1.view ⟨0, by decide⟩) (B2.view ⟨0, by decide⟩) (padP2.view ⟨0, by decide⟩),
     trioLocalMulParty F (X1.view ⟨1, by decide⟩) (B2.view ⟨1, by decide⟩) (padP2.view ⟨1, by decide⟩),
     trioLocalMulParty F (X1.view ⟨2, by decide⟩) (B2.view ⟨2, by decide⟩) (padP2.view ⟨2, by decide⟩)⟩
  have hX1 : X1.reconstruct F = boolToFinQ1 (xor b.s01 b.s12) := dabitStep1Rss_reconstruct b padP1
  have hB2 : B2.reconstruct F = boolToFinQ1 b.s20 := by
    simp only [B2, TrioRss.reconstruct, F.zero_add]
  have hP2 : P2.reconstruct F = F.mul (boolToFinQ1 (xor b.s01 b.s12)) (boolToFinQ1 b.s20) := by
    change F.add (F.add P2.s01 P2.s12) P2.s20 = _
    rw [trioLocalMul_sum_eq F X1 B2 padP2, hX1, hB2]
  change (⟨F.ringSub (F.add X1.s01 B2.s01) (F.add P2.s01 P2.s01),
           F.ringSub (F.add X1.s12 B2.s12) (F.add P2.s12 P2.s12),
           F.ringSub (F.add X1.s20 B2.s20) (F.add P2.s20 P2.s20)⟩ : TrioRss (Fin Q1)).reconstruct F = _
  rw [trioRss_reconstruct_lin_xor F X1 B2 P2, hX1, hB2, hP2]
  exact q1ArithXor_bool (xor b.s01 b.s12) b.s20

/-- **Dealerless `DaBitShare` Exactness**: for all `(b01, b12, b20) : Bool`, the 2-step RSS
arithmetic XOR in `𝔽_{Q1}` lifts `b = b01 ⊕ b12 ⊕ b20` to `b.toNat`, and all 3 seats'
`DaBitShare`s satisfy exact `GF(2)`, `𝔽_{Q1}`, `GF(2^128)` MAC, and `𝔽_{Q1}^2` MAC invariants. -/
theorem dabit_xor_lift_q1_exact
    (b : TrioRss Bool) (delta : TrioRss (BitVec 128))
    (alpha0 alpha1 : TrioRss (Fin Q1))
    (padP1 padP2 padQ1Share padMac0 padMac1 : TrioRss (Fin Q1))
    (padBit : TrioRss Bool) (padBitMac : TrioRss (BitVec 128)) :
    let (d0, d1, d2) :=
      mkDealerlessDaBitTrio b delta alpha0 alpha1 padP1 padP2 padQ1Share padMac0 padMac1 padBit padBitMac
    let bit := xor (xor b.s01 b.s12) b.s20
    let deltaAll := delta.s01 ^^^ delta.s12 ^^^ delta.s20
    xor (xor d0.bit.share d1.bit.share) d2.bit.share = bit ∧
    (d0.q1Share + d1.q1Share + d2.q1Share) % Q1 = bit.toNat ∧
    d0.bit.mac ^^^ d1.bit.mac ^^^ d2.bit.mac = gf128Mul deltaAll (boolToBv128 bit) ∧
    (d0.q1Mac0 + d1.q1Mac0 + d2.q1Mac0) % Q1 = (bit.toNat * (alpha0.reconstruct fpQ1RingModel).val) % Q1 ∧
    (d0.q1Mac1 + d1.q1Mac1 + d2.q1Mac1) % Q1 = (bit.toNat * (alpha1.reconstruct fpQ1RingModel).val) % Q1 := by
  let F := fpQ1RingModel
  let Bq1 := dabitStep2Rss b padP1 padP2
  have hBq1 : Bq1.reconstruct F = boolToFinQ1 (xor (xor b.s01 b.s12) b.s20) :=
    dabitStep2Rss_reconstruct b padP1 padP2
  dsimp only [mkDealerlessDaBitTrio]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact trioRerandAdditive_sum_eq gf2RingModel b padBit
  · have hsum := trioRerandAdditive_sum_eq F Bq1 padQ1Share
    have hval := congrArg Fin.val hsum
    rw [finQ1_add3_val, hBq1] at hval
    exact hval
  · let bBv : TrioRss (BitVec 128) := ⟨boolToBv128 b.s01, boolToBv128 b.s12, boolToBv128 b.s20⟩
    have hmac := trioLocalMul_gf128_sum_eq delta bBv padBitMac
    have hbv : bBv.s01 ^^^ bBv.s12 ^^^ bBv.s20 = boolToBv128 (xor (xor b.s01 b.s12) b.s20) := by
      simp only [bBv, boolToBv128_xor]
    rwa [hbv] at hmac
  · have hm := trioLocalMul_sum_eq F Bq1 alpha0 padMac0
    have hval := congrArg Fin.val hm
    rw [finQ1_add3_val, hBq1] at hval
    exact hval
  · have hm := trioLocalMul_sum_eq F Bq1 alpha1 padMac1
    have hval := congrArg Fin.val hm
    rw [finQ1_add3_val, hBq1] at hval
    exact hval

/-! ### Exact `< Q1` Bitwise Comparator & `BitMask61Share` Assembly -/

/-- Value of an `n`-bit LSB-first boolean vector `∑_{k < n} (if bs k then 2^k else 0)`. -/
@[expose] def bitsToNat : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, bs => bitsToNat n bs + (if bs n then 2 ^ n else 0)

/-- Value of a 61-bit mask vector `Fin 61 → Bool`. -/
@[expose] def bitsToNat61 (bs : Fin 61 → Bool) : Nat :=
  bitsToNat 61 (fun k => if h : k < 61 then bs ⟨k, h⟩ else false)

/-- Exact `(lt, eq)` bitwise comparator testing `bitsToNat n bs < bound` (MSB-first tree). -/
@[expose] def ltEqConstBits : Nat → (Nat → Bool) → Nat → Bool × Bool
  | 0, _, _ => (false, true)
  | n + 1, bs, bound =>
    let bk := bound.testBit n
    let rk := bs n
    let ltHi := bk && !rk
    let eqHi := (bk == rk)
    let (ltLo, eqLo) := ltEqConstBits n bs bound
    (ltHi || (eqHi && ltLo), eqHi && eqLo)

/-- Boolean `< bound` comparator on `n` secret-shared bits (`lt_const`). -/
@[expose] def ltConstBits (n : Nat) (bs : Nat → Bool) (bound : Nat) : Bool :=
  (ltEqConstBits n bs bound).1

private theorem bitsToNat_lt_pow (n : Nat) (bs : Nat → Bool) :
    bitsToNat n bs < 2 ^ n := by
  induction n with
  | zero => simp [bitsToNat]
  | succ n ih =>
    simp only [bitsToNat, Nat.pow_succ]
    cases bs n <;> simp <;> omega

private theorem ltEqConstBits_spec (n : Nat) (bs : Nat → Bool) (bound : Nat) :
    ltEqConstBits n bs bound =
      (decide (bitsToNat n bs < bound % 2 ^ n), decide (bitsToNat n bs = bound % 2 ^ n)) := by
  induction n with
  | zero => simp [ltEqConstBits, bitsToNat, Nat.mod_one]
  | succ n ih =>
    simp only [ltEqConstBits, ih]
    have hsplit : bound % 2 ^ (n + 1) = bound % 2 ^ n + (if bound.testBit n then 2 ^ n else 0) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      let p := 2 ^ n
      have hdiv1 : (p * 2) * (bound / (p * 2)) + bound % (p * 2) = bound := by
        simpa [p, Nat.pow_succ] using Nat.div_add_mod bound (2 ^ (n + 1))
      have hdiv2 : p * (bound / p) + bound % p = bound := Nat.div_add_mod bound p
      have hdiv3 : 2 * ((bound / p) / 2) + (bound / p) % 2 = bound / p := Nat.div_add_mod (bound / p) 2
      have hq : bound / (p * 2) = (bound / p) / 2 := by rw [Nat.div_div_eq_div_mul]
      have hmul : p * (bound / p) = (p * 2) * ((bound / p) / 2) + p * ((bound / p) % 2) := by
        conv => lhs; rw [← hdiv3]
        rw [Nat.mul_add, Nat.mul_assoc]
      have hlt2 : (bound / p) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hbase : bound % (p * 2) = bound % p + p * ((bound / p) % 2) := by
        rw [hq] at hdiv1
        omega
      change bound % (p * 2) = bound % p + (if decide ((bound / p) % 2 = 1) then p else 0)
      rw [hbase]
      by_cases h1 : (bound / p) % 2 = 1
      · simp [h1]
      · have h0 : (bound / p) % 2 = 0 := by omega
        simp [h0]
    have hlo_lt : bitsToNat n bs < 2 ^ n := bitsToNat_lt_pow n bs
    have hbmod_lt : bound % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
    simp only [bitsToNat, hsplit]
    cases hb : bound.testBit n <;> cases hbn : bs n <;>
      apply Prod.ext <;> simp <;> omega

/-- `ltConstBits n bs bound` decides `bitsToNat n bs < bound` exactly for every `bound < 2^n`. -/
theorem ltConstBits_eq_decide (n : Nat) (bs : Nat → Bool) (bound : Nat) (hb : bound < 2 ^ n) :
    ltConstBits n bs bound = decide (bitsToNat n bs < bound) := by
  unfold ltConstBits
  rw [ltEqConstBits_spec, Nat.mod_eq_of_lt hb]

/-- Seat-local weighted sum `(∑_{k < n} 2^k * q1Share k) mod Q1`. -/
@[expose] def weightedQ1Sum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => (weightedQ1Sum n f + (2 ^ n * f n) % Q1) % Q1

/-- Seat-local `BitMask61Share.valueQ1` computed from 61 verified `DaBitShare`s. -/
@[expose] def mkSeatBitMask61ValueQ1 (q1Shares : Fin 61 → Nat) : Nat :=
  weightedQ1Sum 61 (fun k => if h : k < 61 then q1Shares ⟨k, h⟩ else 0)

private theorem weightedQ1Sum_three_seats (n : Nat) (f0 f1 f2 : Nat → Nat) (bs : Nat → Bool)
    (h : ∀ k < n, (f0 k + f1 k + f2 k) % Q1 = (bs k).toNat) :
    (weightedQ1Sum n f0 + weightedQ1Sum n f1 + weightedQ1Sum n f2) % Q1 = bitsToNat n bs % Q1 := by
  induction n with
  | zero => simp [weightedQ1Sum, bitsToNat]
  | succ n ih =>
    have hprev := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have hcur := h n (Nat.lt_succ_self n)
    simp only [weightedQ1Sum, bitsToNat]
    have hstep :
        (((weightedQ1Sum n f0 + 2 ^ n * f0 n % Q1) % Q1 +
          (weightedQ1Sum n f1 + 2 ^ n * f1 n % Q1) % Q1) +
          (weightedQ1Sum n f2 + 2 ^ n * f2 n % Q1) % Q1) % Q1 =
        (((weightedQ1Sum n f0 + weightedQ1Sum n f1 + weightedQ1Sum n f2) % Q1) +
          (2 ^ n * ((f0 n + f1 n + f2 n) % Q1)) % Q1) % Q1 := by
      have h1 : ∀ a b c : Nat, (a % Q1 + b % Q1 + c % Q1) % Q1 = (a + b + c) % Q1 := by
        intro a b c
        rw [Nat.add_mod (a % Q1 + b % Q1) (c % Q1), Nat.add_mod (a % Q1) (b % Q1),
            Nat.mod_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod a b, ← Nat.add_mod (a + b) c]
      rw [h1]
      have hre : (weightedQ1Sum n f0 + 2 ^ n * f0 n % Q1) +
          (weightedQ1Sum n f1 + 2 ^ n * f1 n % Q1) +
          (weightedQ1Sum n f2 + 2 ^ n * f2 n % Q1) =
          (weightedQ1Sum n f0 + weightedQ1Sum n f1 + weightedQ1Sum n f2) +
          (2 ^ n * f0 n % Q1 + 2 ^ n * f1 n % Q1 + 2 ^ n * f2 n % Q1) := by omega
      rw [hre, Nat.add_mod, h1]
      have hmul : (2 ^ n * f0 n + 2 ^ n * f1 n + 2 ^ n * f2 n) % Q1 =
          (2 ^ n * ((f0 n + f1 n + f2 n) % Q1)) % Q1 := by
        rw [← Nat.left_distrib, ← Nat.left_distrib]
        conv => rhs; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [hmul, ← Nat.add_mod]
    rw [hstep, hprev, hcur]
    have hbit : 2 ^ n * (bs n).toNat = if bs n then 2 ^ n else 0 := by
      cases bs n <;> simp
    rw [hbit, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]

/-- **Exact Uniform `< Q1` `BitMask61Share` from 61 Dealerless DaBits**:
When `ltConstBits 61 bits Q1 = true`, the integer `R = ∑_{k<61} 2^k b_k` lies strictly in
`[0, Q1)` (zero modular wraparound) and the 3 seats' local weighted sums reconstruct `R`
modulo `Q1` identically. -/
theorem bitMask61_from_dabits_exact
    (bits : Fin 61 → Bool) (s0 s1 s2 : Fin 61 → DaBitShare)
    (hsum : ∀ k : Fin 61, ((s0 k).q1Share + (s1 k).q1Share + (s2 k).q1Share) % Q1 = (bits k).toNat)
    (hRange : ltConstBits 61 (fun k => if h : k < 61 then bits ⟨k, h⟩ else false) Q1 = true) :
    bitsToNat61 bits < Q1 ∧
    (mkSeatBitMask61ValueQ1 (fun k => (s0 k).q1Share) +
     mkSeatBitMask61ValueQ1 (fun k => (s1 k).q1Share) +
     mkSeatBitMask61ValueQ1 (fun k => (s2 k).q1Share)) % Q1 = bitsToNat61 bits := by
  have hQ1lt : Q1 < 2 ^ 61 := by decide
  rw [ltConstBits_eq_decide 61 _ Q1 hQ1lt, decide_eq_true_eq] at hRange
  have hR : bitsToNat61 bits < Q1 := hRange
  refine ⟨hR, ?_⟩
  unfold mkSeatBitMask61ValueQ1 bitsToNat61
  have hw := weightedQ1Sum_three_seats 61
    (fun k => if h : k < 61 then (s0 ⟨k, h⟩).q1Share else 0)
    (fun k => if h : k < 61 then (s1 ⟨k, h⟩).q1Share else 0)
    (fun k => if h : k < 61 then (s2 ⟨k, h⟩).q1Share else 0)
    (fun k => if h : k < 61 then bits ⟨k, h⟩ else false)
    (fun k hk => by simp only [hk, ↓reduceDIte]; exact hsum ⟨k, hk⟩)
  rw [hw]
  exact Nat.mod_eq_of_lt hR

/-! ### SPDZ Active Integrity (`GF(2^128)` & `𝔽_{Q1}`) -/

/-- One seat's GF(2^128) SPDZ MAC check share for an opened bit `opened`. -/
@[inline, expose] def spdzGf128CheckShare (macShare deltaShare : BitVec 128) (opened : Bool) :
    BitVec 128 :=
  macShare ^^^ (if opened then deltaShare else 0#128)

/-- **SPDZ `GF(2^128)` Active Tamper Detection**:
If authentic 3-seat MAC shares satisfy `mac0 ⊕ mac1 ⊕ mac2 = gf128Mul Δ v`, then presenting ANY
corrupted opened bit `v' ≠ v` makes the combined check sum equal `Δ`, rejecting whenever
`Δ ≠ 0#128` (`2^128 - 1` of `2^128` keys). -/
theorem spdz_gf128_tamper_detected
    (mac0 mac1 mac2 d0 d1 d2 : BitVec 128) (v v' : Bool)
    (hAuth : mac0 ^^^ mac1 ^^^ mac2 = gf128Mul (d0 ^^^ d1 ^^^ d2) (boolToBv128 v))
    (hTamper : v' ≠ v) :
    spdzGf128CheckShare mac0 d0 v' ^^^ spdzGf128CheckShare mac1 d1 v' ^^^
      spdzGf128CheckShare mac2 d2 v' = d0 ^^^ d1 ^^^ d2 ∧
    (d0 ^^^ d1 ^^^ d2 ≠ 0#128 →
      spdzGf128CheckShare mac0 d0 v' ^^^ spdzGf128CheckShare mac1 d1 v' ^^^
        spdzGf128CheckShare mac2 d2 v' ≠ 0#128) := by
  have heq : spdzGf128CheckShare mac0 d0 v' ^^^ spdzGf128CheckShare mac1 d1 v' ^^^
      spdzGf128CheckShare mac2 d2 v' = d0 ^^^ d1 ^^^ d2 := by
    unfold spdzGf128CheckShare
    rw [gf128Mul_bool] at hAuth
    cases v <;> cases v'
    · exact absurd rfl hTamper
    · simp only [Bool.false_eq_true, ↓reduceIte] at hAuth ⊢
      calc (mac0 ^^^ d0) ^^^ (mac1 ^^^ d1) ^^^ (mac2 ^^^ d2)
          = (mac0 ^^^ mac1 ^^^ mac2) ^^^ (d0 ^^^ d1 ^^^ d2) := by ac_rfl
        _ = d0 ^^^ d1 ^^^ d2 := by rw [hAuth, BitVec.zero_xor]
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero] at hAuth ⊢
      exact hAuth
    · exact absurd rfl hTamper
  exact ⟨heq, fun hne => by rw [heq]; exact hne⟩

/-- One seat's `𝔽_{Q1}` SPDZ MAC check share for an opened tick `v'`. -/
@[inline, expose] def spdzQ1CheckShare (macShare alphaShare v' : Nat) : Nat :=
  subQ1 macShare (mulQ1 v' alphaShare)

private theorem q1_coprime_lt_128 : ∀ d : Fin 128, 1 ≤ d.val → Nat.gcd d.val Q1 = 1 := by
  decide

/-- **SPDZ `𝔽_{Q1}` Tick Tamper Detection**:
If authentic 3-seat `𝔽_{Q1}` MAC shares authenticate `v < 128` under nonzero key `alpha < Q1`,
then opening any corrupted tick `v' < 128` (`v' ≠ v`) produces a nonzero check sum mod `Q1`. -/
theorem spdz_q1_tick_tamper_detected
    (m0 m1 m2 a0 a1 a2 v v' alpha : Nat)
    (hAlpha : (a0 + a1 + a2) % Q1 = alpha) (hAlphaLt : alpha < Q1) (hAlphaNz : alpha ≠ 0)
    (hAuth : (m0 + m1 + m2) % Q1 = (v * alpha) % Q1)
    (hv : v < FLOW_TICKS) (hv' : v' < FLOW_TICKS) (hTamper : v' ≠ v) :
    (spdzQ1CheckShare m0 a0 v' + spdzQ1CheckShare m1 a1 v' + spdzQ1CheckShare m2 a2 v') % Q1 ≠ 0 := by
  intro hZero
  -- Convert the mod-Q1 equation to `Int` so subtraction wraps cleanly.
  have hsumI : (((m0 : Int) + (m1 : Int) + (m2 : Int)) -
      ((v' : Int) * ((a0 : Int) + (a1 : Int) + (a2 : Int)))) % (Q1 : Int) = 0 := by
    have hpart : ∀ m a : Nat,
        ((spdzQ1CheckShare m a v' : Int) - ((m : Int) - (v' : Int) * (a : Int))) % (Q1 : Int) = 0 := by
      intro m a
      unfold spdzQ1CheckShare subQ1 mulQ1
      rw [Nat.mod_mod]
      have hlt : (v' * a) % Q1 < Q1 := Nat.mod_lt _ q1_pos
      have hsub : ((m % Q1 + Q1 - (v' * a) % Q1 : Nat) : Int) =
          ((m : Int) % (Q1 : Int)) + (Q1 : Int) - (((v' : Int) * (a : Int)) % (Q1 : Int)) := by
        have h1 : ((m % Q1 + Q1 - (v' * a) % Q1 : Nat) : Int) =
            ((m % Q1 : Nat) : Int) + (Q1 : Int) - (((v' * a) % Q1 : Nat) : Int) := by omega
        rw [h1]; push_cast; rfl
      rw [Int.natCast_emod, hsub]
      rw [Int.sub_emod (((m : Int) % (Q1 : Int)) + (Q1 : Int)), Int.add_emod_right,
          Int.emod_emod, Int.emod_emod, ← Int.sub_emod]
      rw [Int.sub_emod, Int.emod_emod, Int.sub_self, Int.zero_emod]
    have h0 := hpart m0 a0
    have h1 := hpart m1 a1
    have h2 := hpart m2 a2
    have hzI : ((spdzQ1CheckShare m0 a0 v' : Int) + (spdzQ1CheckShare m1 a1 v' : Int) +
        (spdzQ1CheckShare m2 a2 v' : Int)) % (Q1 : Int) = 0 := by
      have : ((spdzQ1CheckShare m0 a0 v' + spdzQ1CheckShare m1 a1 v' +
          spdzQ1CheckShare m2 a2 v' : Nat) % Q1 : Nat) = 0 := hZero
      exact_mod_cast this
    have hcomb :
        (((spdzQ1CheckShare m0 a0 v' : Int) + (spdzQ1CheckShare m1 a1 v' : Int) +
          (spdzQ1CheckShare m2 a2 v' : Int)) -
         (((spdzQ1CheckShare m0 a0 v' : Int) - ((m0 : Int) - (v' : Int) * (a0 : Int))) +
          ((spdzQ1CheckShare m1 a1 v' : Int) - ((m1 : Int) - (v' : Int) * (a1 : Int))) +
          ((spdzQ1CheckShare m2 a2 v' : Int) - ((m2 : Int) - (v' : Int) * (a2 : Int))))) =
        ((m0 : Int) + (m1 : Int) + (m2 : Int)) -
          ((v' : Int) * ((a0 : Int) + (a1 : Int) + (a2 : Int))) := by
      rw [Int.mul_add, Int.mul_add]; omega
    have hsum0 :
        (((spdzQ1CheckShare m0 a0 v' : Int) - ((m0 : Int) - (v' : Int) * (a0 : Int))) +
         ((spdzQ1CheckShare m1 a1 v' : Int) - ((m1 : Int) - (v' : Int) * (a1 : Int))) +
         ((spdzQ1CheckShare m2 a2 v' : Int) - ((m2 : Int) - (v' : Int) * (a2 : Int)))) % (Q1 : Int) = 0 := by
      rw [Int.add_emod _ ((spdzQ1CheckShare m2 a2 v' : Int) - _), h2, Int.add_zero, Int.emod_emod,
          Int.add_emod, h0, h1]; simp
    rw [← hcomb, Int.sub_emod, hzI, hsum0]; simp
  have hmI : ((m0 : Int) + (m1 : Int) + (m2 : Int)) % (Q1 : Int) =
      ((v : Int) * (alpha : Int)) % (Q1 : Int) := by
    have : (((m0 + m1 + m2) % Q1 : Nat) : Int) = (((v * alpha) % Q1 : Nat) : Int) :=
      congrArg Nat.cast hAuth
    push_cast at this
    exact this
  have haI : ((a0 : Int) + (a1 : Int) + (a2 : Int)) % (Q1 : Int) = (alpha : Int) % (Q1 : Int) := by
    have : (((a0 + a1 + a2) % Q1 : Nat) : Int) = (alpha : Int) := congrArg Nat.cast hAlpha
    push_cast at this
    rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
  have hdiffI : (((v : Int) - (v' : Int)) * (alpha : Int)) % (Q1 : Int) = 0 := by
    rw [Int.sub_mul, Int.sub_emod, ← hmI, Int.mul_emod (v' : Int), ← haI, ← Int.mul_emod,
        ← Int.sub_emod]
    exact hsumI
  have hdvd : Q1 ∣ (if v' < v then v - v' else v' - v) * alpha := by
    by_cases hlt : v' < v
    · simp only [hlt, ↓reduceIte]
      have hpos : (((v - v') * alpha : Nat) : Int) = ((v : Int) - (v' : Int)) * (alpha : Int) := by
        rw [Int.natCast_mul, Int.ofNat_sub (Nat.le_of_lt hlt)]
      have hm0 : ((v - v') * alpha) % Q1 = 0 := by
        have : ((((v - v') * alpha) % Q1 : Nat) : Int) = 0 := by
          rw [Int.natCast_emod, hpos, hdiffI]
        exact_mod_cast this
      exact Nat.dvd_of_mod_eq_zero hm0
    · simp only [hlt, ↓reduceIte]
      have hneg : (((v' - v) * alpha : Nat) : Int) = -(((v : Int) - (v' : Int)) * (alpha : Int)) := by
        rw [Int.natCast_mul, Int.ofNat_sub (by omega), Int.sub_mul, Int.sub_mul]; omega
      have hneg0 : (-(((v : Int) - (v' : Int)) * (alpha : Int))) % (Q1 : Int) = 0 := by
        rw [← Int.zero_sub, Int.sub_emod, Int.zero_emod, hdiffI, Int.sub_self, Int.zero_emod]
      have hm0 : ((v' - v) * alpha) % Q1 = 0 := by
        have : ((((v' - v) * alpha) % Q1 : Nat) : Int) = 0 := by
          rw [Int.natCast_emod, hneg, hneg0]
        exact_mod_cast this
      exact Nat.dvd_of_mod_eq_zero hm0
  let d := if v' < v then v - v' else v' - v
  have hd_pos : 1 ≤ d := by unfold d; split <;> omega
  have hd_lt : d < 128 := by unfold d; unfold FLOW_TICKS at hv hv'; split <;> omega
  have hcop : Nat.Coprime Q1 d := by
    rw [Nat.coprime_comm]
    exact q1_coprime_lt_128 ⟨d, hd_lt⟩ hd_pos
  have hQ1_dvd_alpha : Q1 ∣ alpha := hcop.dvd_of_dvd_mul_left hdvd
  have hZeroAlpha : alpha = 0 := Nat.eq_zero_of_dvd_of_lt hQ1_dvd_alpha hAlphaLt
  exact hAlphaNz hZeroAlpha

/-! ## 4. 48-Order Zero-Leak Clearing Step Soundness & Whale-Wall Bijection -/

/-- Side of a single-limit flow order (`0 = Buy`, `1 = Sell`). -/
inductive FlowSide where
  | buy
  | sell
  deriving DecidableEq, Repr

/-- Single-tick limit order matching `flow_curve::FlowOrderSpec`. -/
structure FlowOrderSpec where
  side : FlowSide
  lotQty : Nat
  limitTick : Nat
  deriving DecidableEq, Repr

/-- Venue price ladder matching `flow_keeper::FlowLadder`. -/
structure FlowLadder where
  base : Nat
  step : Nat
  size : Nat
  deriving DecidableEq, Repr

@[expose] def FlowLadder.price? (l : FlowLadder) (tick : Nat) : Option Nat :=
  let p := l.base + l.step * tick
  if tick < FLOW_TICKS && p ≠ 0 && p < 2 ^ 64 && l.size ≠ 0 && l.size < 2 ^ 64 then some p else none

/-- Clearing rule matching `flow_keeper::FlowClear` (33 bytes on wire). -/
structure FlowClear where
  tick : Nat
  price : Nat
  size : Nat
  kBuy : Nat
  kSell : Nat
  deriving DecidableEq, Repr

@[expose] def FlowClear.wellFormed (c : FlowClear) : Bool :=
  decide (c.tick < FLOW_TICKS) && decide (c.price ≠ 0) && decide (c.price < 2 ^ 64) &&
  decide (c.size ≠ 0) && decide (c.size < 2 ^ 64) &&
  decide (c.kBuy ≤ GRAINS) && decide (c.kSell ≤ GRAINS)

@[expose] def FlowClear.mk? (l : FlowLadder) (tick kBuy kSell : Nat) : Option FlowClear :=
  match l.price? tick with
  | none => none
  | some p =>
    let c : FlowClear := ⟨tick, p, l.size, kBuy, kSell⟩
    if c.wellFormed then some c else none

/-- Clamped clearing candidate matching `flow_zero_leak::ZeroLeakCandidate`. -/
structure ZeroLeakCandidate where
  clear : FlowClear
  boughtGrains : Nat
  soldGrains : Nat
  deriving DecidableEq, Repr

/-- Complete public clearing outcome matching `flow_zero_leak::ZeroLeakOutcome`. -/
structure ZeroLeakOutcome where
  tick : Nat
  matchedLots : Nat
  candidates : List ZeroLeakCandidate
  feeLots : Option Nat
  deriving DecidableEq, Repr

/-- Aggregate buy demand at tick `t` (buyers with `limitTick ≥ t`). -/
@[expose] def buyDemandAt (orders : List FlowOrderSpec) (t : Nat) : Nat :=
  (orders.map fun o => if o.side == .buy && t ≤ o.limitTick then o.lotQty else 0).sum

/-- Aggregate sell supply at tick `t` (sellers with `limitTick ≤ t`). -/
@[expose] def sellSupplyAt (orders : List FlowOrderSpec) (t : Nat) : Nat :=
  (orders.map fun o => if o.side == .sell && o.limitTick ≤ t then o.lotQty else 0).sum

/-- Inter-tick excess demand gap `G(m) = D(m + 1) - S(m)`. -/
@[expose] def gapAt (orders : List FlowOrderSpec) (m : Nat) : Int :=
  (buyDemandAt orders (m + 1) : Int) - (sellSupplyAt orders m : Int)

/-- Aggregate bought grains under a `FlowClear`. -/
@[expose] def flowClearBought (orders : List FlowOrderSpec) (c : FlowClear) : Nat :=
  let d := buyDemandAt orders c.tick
  let dp := buyDemandAt orders (c.tick + 1)
  GRAINS * dp + c.kBuy * (d - dp)

/-- Aggregate sold grains under a `FlowClear`. -/
@[expose] def flowClearSold (orders : List FlowOrderSpec) (c : FlowClear) : Nat :=
  let s := sellSupplyAt orders c.tick
  let sp := if c.tick = 0 then 0 else sellSupplyAt orders (c.tick - 1)
  GRAINS * sp + c.kSell * (s - sp)

/-- Exact validity predicate for a batch of at most 48 orders. -/
@[expose] def ValidOrderBatch48 (orders : List FlowOrderSpec) : Prop :=
  orders.length ≤ MAX_BATCH_ORDERS ∧
  ∀ o ∈ orders, o.limitTick < FLOW_TICKS ∧ o.lotQty ≤ MAX_ORDER_LOTS

/-- Exact validity predicate for a venue `FlowLadder`. -/
@[expose] def ValidFlowLadder (l : FlowLadder) : Prop :=
  0 < l.base ∧ 0 < l.size ∧ l.size < 2 ^ 64 ∧ l.base + l.step * (FLOW_TICKS - 1) < 2 ^ 64

private theorem buyDemandAt_anti (orders : List FlowOrderSpec) {t₁ t₂ : Nat} (h : t₁ ≤ t₂) :
    buyDemandAt orders t₂ ≤ buyDemandAt orders t₁ := by
  induction orders with
  | nil => simp [buyDemandAt]
  | cons o os ih =>
    change (if (o.side == .buy && decide (t₂ ≤ o.limitTick)) = true then o.lotQty else 0) +
        buyDemandAt os t₂ ≤
      (if (o.side == .buy && decide (t₁ ≤ o.limitTick)) = true then o.lotQty else 0) +
        buyDemandAt os t₁
    cases hs : o.side
    · by_cases h2 : t₂ ≤ o.limitTick
      · have h1 : t₁ ≤ o.limitTick := Nat.le_trans h h2
        simp only [beq_self_eq_true, Bool.true_and, h1, h2, decide_true, ↓reduceIte]
        exact Nat.add_le_add_left ih _
      · simp only [beq_self_eq_true, Bool.true_and, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : t₁ ≤ o.limitTick
        · simp only [h1, decide_true, ↓reduceIte]; omega
        · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    · have hne : (FlowSide.sell == FlowSide.buy) = false := rfl
      simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega

private theorem sellSupplyAt_mono (orders : List FlowOrderSpec) {t₁ t₂ : Nat} (h : t₁ ≤ t₂) :
    sellSupplyAt orders t₁ ≤ sellSupplyAt orders t₂ := by
  induction orders with
  | nil => simp [sellSupplyAt]
  | cons o os ih =>
    change (if (o.side == .sell && decide (o.limitTick ≤ t₁)) = true then o.lotQty else 0) +
        sellSupplyAt os t₁ ≤
      (if (o.side == .sell && decide (o.limitTick ≤ t₂)) = true then o.lotQty else 0) +
        sellSupplyAt os t₂
    cases hs : o.side
    · have hne : (FlowSide.buy == FlowSide.sell) = false := rfl
      simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
    · by_cases h1 : o.limitTick ≤ t₁
      · have h2 : o.limitTick ≤ t₂ := Nat.le_trans h1 h
        simp only [beq_self_eq_true, Bool.true_and, h1, h2, decide_true, ↓reduceIte]
        exact Nat.add_le_add_left ih _
      · simp only [beq_self_eq_true, Bool.true_and, h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : o.limitTick ≤ t₂
        · simp only [h2, decide_true, ↓reduceIte]; omega
        · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private theorem buyDemandAt_top_zero (orders : List FlowOrderSpec)
    (h : ∀ o ∈ orders, o.limitTick < FLOW_TICKS) :
    buyDemandAt orders FLOW_TICKS = 0 := by
  induction orders with
  | nil => rfl
  | cons o os ih =>
    have ho := h o List.mem_cons_self
    have hos := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    unfold buyDemandAt at hos ⊢
    simp only [List.map_cons, List.sum_cons, hos, Nat.add_zero]
    have hnot : ¬ (FLOW_TICKS ≤ o.limitTick) := by omega
    simp [hnot]

private theorem buyDemandAt_le_bound (orders : List FlowOrderSpec) (t : Nat)
    (hq : ∀ o ∈ orders, o.lotQty ≤ MAX_ORDER_LOTS) :
    buyDemandAt orders t ≤ orders.length * MAX_ORDER_LOTS := by
  induction orders with
  | nil => simp [buyDemandAt]
  | cons o os ih =>
    have ho := hq o List.mem_cons_self
    have hos := ih fun x hx => hq x (List.mem_cons_of_mem _ hx)
    simp only [buyDemandAt, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at hos ⊢
    split <;> omega

private theorem sellSupplyAt_le_bound (orders : List FlowOrderSpec) (t : Nat)
    (hq : ∀ o ∈ orders, o.lotQty ≤ MAX_ORDER_LOTS) :
    sellSupplyAt orders t ≤ orders.length * MAX_ORDER_LOTS := by
  induction orders with
  | nil => simp [sellSupplyAt]
  | cons o os ih =>
    have ho := hq o List.mem_cons_self
    have hos := ih fun x hx => hq x (List.mem_cons_of_mem _ hx)
    simp only [sellSupplyAt, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at hos ⊢
    split <;> omega

private theorem gapAt_anti (orders : List FlowOrderSpec) {m₁ m₂ : Nat} (h : m₁ ≤ m₂) :
    gapAt orders m₂ ≤ gapAt orders m₁ := by
  unfold gapAt
  have hd := buyDemandAt_anti orders (Nat.add_le_add_right h 1)
  have hs := sellSupplyAt_mono orders h
  omega

/-- Single-prime `𝔽_{Q1}` share from CRT pair `(x0 mod Q0, x1 mod Q1)` matching `single_prime_share`. -/
@[expose] def singlePrimeShare (x0 x1 : Nat) : Nat :=
  (((x1 % Q1) + Q1 - (x0 % Q0)) % Q1 * Q0_INV_MOD_Q1) % Q1

/-- Sum of active quorum seats' single-prime shares in `𝔽_{Q1}`. -/
@[expose] def sumSinglePrime (shares : List (Nat × Nat)) : Nat :=
  (shares.map fun p => singlePrimeShare p.1 p.2).sum % Q1

/-- Canonical centered lift of `y ∈ [0, Q1)` into `(-Q1/2, Q1/2]`. -/
@[expose] def centerQ1 (y : Nat) : Int :=
  if y ≤ HALF_Q1 then (y : Int) else (y : Int) - (Q1 : Int)

/-- Cyclic-interval sign test `inSignInterval(c, r)` matching `flow_zero_leak::in_sign_interval`. -/
@[expose] def inSignInterval (c r : Nat) : Bool :=
  if c = 0 then decide (Q1 - HALF_Q1 ≤ r)
  else if c ≤ HALF_Q1 then decide (r < c ∨ c + Q1 - HALF_Q1 ≤ r)
  else decide (c - HALF_Q1 ≤ r ∧ r < c)

/-- Exact 65-bit Riesel-61 shift-subtract integer extraction matching `riesel61_extract`. -/
@[expose] def riesel61Extract (yPos : Nat) : Nat :=
  (((yPos <<< 7) + (yPos >>> 54)) - yPos) >>> 28

/-- Deterministic 7-step binary search path bits matching `flow_zero_leak::tick_search_bits`. -/
@[expose] def tickSearchBitsAux : Nat → Nat → Nat → Nat → List (Nat × Bool)
  | 0, _, _, _ => []
  | k + 1, lo, hi, tick =>
    let m := lo + (hi - lo) / 2
    let goRight := decide (m < tick)
    (m, goRight) ::
      if goRight then tickSearchBitsAux k (m + 1) hi tick
      else tickSearchBitsAux k lo m tick

@[expose] def tickSearchBits (tick : Nat) : List (Nat × Bool) :=
  tickSearchBitsAux 7 0 (FLOW_TICKS - 1) tick

@[expose] def verifySearchBits (tick : Nat) (bits : List (Nat × Bool)) : Bool :=
  decide (tick < FLOW_TICKS) && (bits == tickSearchBits tick)

/-- `inSignInterval ((y' + r) % Q1) r` decides `0 < y' ∧ y' ≤ HALF_Q1` for every `y', r < Q1`. -/
theorem inSignInterval_iff (y' r : Nat) (hy : y' < Q1) (hr : r < Q1) :
    inSignInterval ((y' + r) % Q1) r = decide (0 < y' ∧ y' ≤ HALF_Q1) := by
  have hq : Q1 = 2 * HALF_Q1 + 1 := q1_eq_two_half_add_one
  unfold inSignInterval
  by_cases hwrap : y' + r < Q1
  · rw [Nat.mod_eq_of_lt hwrap]
    split
    · simp only [decide_eq_decide]; omega
    · split
      · simp only [decide_eq_decide]; constructor
        · intro h; rcases h with h | h <;> omega
        · intro h; exact Or.inl (by omega)
      · simp only [decide_eq_decide]; omega
  · have hmod : (y' + r) % Q1 = y' + r - Q1 := by
      have hsplit : y' + r = (y' + r - Q1) + Q1 := by omega
      conv => lhs; rw [hsplit]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    split
    · simp only [decide_eq_decide]; omega
    · split
      · simp only [decide_eq_decide]; constructor
        · intro h; rcases h with h | h <;> omega
        · intro h; exact Or.inr (by omega)
      · simp only [decide_eq_decide]; omega

private theorem crt_reconstruct_unique (z : Nat) (hz : z < MODULUS_Q) :
    let r0 := z % Q0
    let r1 := z % Q1
    let u := ((r1 + Q1 - r0) % Q1 * Q0_INV_MOD_Q1) % Q1
    z = r0 + Q0 * u := by
  intro r0 r1 u
  have hq0pos : 0 < Q0 := q0_pos
  have hq1pos : 0 < Q1 := q1_pos
  have hr0 : r0 < Q0 := Nat.mod_lt z hq0pos
  have hq0lt : Q0 < Q1 := q0_lt_q1
  have hzdiv : z = r0 + Q0 * (z / Q0) := by
    have h := Nat.div_add_mod z Q0
    omega
  have hqlt : z / Q0 < Q1 := by
    unfold MODULUS_Q at hz
    exact Nat.div_lt_of_lt_mul hz
  have hrem : (z / Q0) = u := by
    have hinv : ((Q0 : Int) * (Q0_INV_MOD_Q1 : Int)) % (Q1 : Int) = 1 := by decide
    have hzI : (r1 : Int) % (Q1 : Int) = ((r0 : Int) + (Q0 : Int) * ((z / Q0 : Nat) : Int)) % (Q1 : Int) := by
      have h1 : (z : Int) = (r0 : Int) + (Q0 : Int) * ((z / Q0 : Nat) : Int) := by exact_mod_cast hzdiv
      have h2 : (r1 : Int) % (Q1 : Int) = (z : Int) % (Q1 : Int) := by
        change ((z % Q1 : Nat) : Int) % (Q1 : Int) = (z : Int) % (Q1 : Int)
        push_cast; rw [Int.emod_emod]
      rw [h2, h1]
    have hsub : ((r1 : Int) - (r0 : Int)) % (Q1 : Int) =
        ((Q0 : Int) * ((z / Q0 : Nat) : Int)) % (Q1 : Int) := by
      rw [Int.sub_emod, hzI, ← Int.sub_emod]
      congr 1; omega
    have huI : (u : Int) = (((r1 : Int) - (r0 : Int)) * (Q0_INV_MOD_Q1 : Int)) % (Q1 : Int) := by
      unfold u
      have hult : ((r1 + Q1 - r0) % Q1 * Q0_INV_MOD_Q1) % Q1 < Q1 := Nat.mod_lt _ hq1pos
      have hs : ((r1 + Q1 - r0 : Nat) : Int) = ((r1 : Int) - (r0 : Int)) + (Q1 : Int) := by omega
      push_cast
      rw [Int.mul_emod, Int.emod_emod, hs, Int.add_emod_right, ← Int.mul_emod]
    have hmul : (((r1 : Int) - (r0 : Int)) * (Q0_INV_MOD_Q1 : Int)) % (Q1 : Int) = ((z / Q0 : Nat) : Int) := by
      rw [Int.mul_emod, hsub, ← Int.mul_emod]
      have hre : (Q0 : Int) * ((z / Q0 : Nat) : Int) * (Q0_INV_MOD_Q1 : Int) =
          ((z / Q0 : Nat) : Int) * ((Q0 : Int) * (Q0_INV_MOD_Q1 : Int)) := by
        rw [Int.mul_comm (Q0 : Int), Int.mul_assoc]
      rw [hre, Int.mul_emod, hinv, Int.mul_one, Int.emod_emod,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hqlt)]
    have heqI : ((z / Q0 : Nat) : Int) = (u : Int) := (hmul.symm.trans huI.symm)
    exact_mod_cast heqI
  rw [← hrem]; exact hzdiv

private theorem sum_fst_le_mul (shares : List (Nat × Nat))
    (h0 : ∀ p ∈ shares, p.1 < Q0) :
    (shares.map Prod.fst).sum ≤ shares.length * Q0 := by
  induction shares with
  | nil => simp
  | cons p ps ih =>
    have hp := h0 p List.mem_cons_self
    have hps := ih fun q hq => h0 q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem sumSinglePrime_int_mod (shares : List (Nat × Nat))
    (h0 : ∀ p ∈ shares, p.1 < Q0) (h1 : ∀ p ∈ shares, p.2 < Q1) :
    ((sumSinglePrime shares : Int) -
      (((shares.map Prod.snd).sum : Int) - ((shares.map Prod.fst).sum : Int)) *
        (Q0_INV_MOD_Q1 : Int)) % (Q1 : Int) = 0 := by
  have hq0lt : Q0 < Q1 := q0_lt_q1
  have hfold : ∀ l : List (Nat × Nat), (∀ p ∈ l, p.1 < Q0) → (∀ p ∈ l, p.2 < Q1) →
      (((l.map fun p => singlePrimeShare p.1 p.2).sum : Int) -
        (((l.map Prod.snd).sum : Int) - ((l.map Prod.fst).sum : Int)) *
          (Q0_INV_MOD_Q1 : Int)) % (Q1 : Int) = 0 := by
    intro l
    induction l with
    | nil => intros; simp
    | cons p ps ih =>
      intro ha hb
      have hp0 : p.1 < Q0 := ha p List.mem_cons_self
      have hp1 : p.2 < Q1 := hb p List.mem_cons_self
      have hrest := ih (fun q hq => ha q (List.mem_cons_of_mem _ hq))
        (fun q hq => hb q (List.mem_cons_of_mem _ hq))
      have hterm : ((singlePrimeShare p.1 p.2 : Int) -
          ((p.2 : Int) - (p.1 : Int)) * (Q0_INV_MOD_Q1 : Int)) % (Q1 : Int) = 0 := by
        rw [Int.sub_emod]
        have heq : (singlePrimeShare p.1 p.2 : Int) % (Q1 : Int) =
            (((p.2 : Int) - (p.1 : Int)) * (Q0_INV_MOD_Q1 : Int)) % (Q1 : Int) := by
          unfold singlePrimeShare
          rw [Nat.mod_eq_of_lt hp0, Nat.mod_eq_of_lt hp1]
          have hsub : ((p.2 + Q1 - p.1 : Nat) : Int) = ((p.2 : Int) - (p.1 : Int)) + (Q1 : Int) := by omega
          push_cast
          rw [Int.emod_emod, Int.mul_emod, Int.emod_emod, hsub, Int.add_emod_right, ← Int.mul_emod]
        rw [heq, Int.sub_self, Int.zero_emod]
      simp only [List.map_cons, List.sum_cons]
      push_cast
      have hrew : ((singlePrimeShare p.1 p.2 : Int) +
            ((ps.map fun p => singlePrimeShare p.1 p.2).sum : Int) -
            ((p.2 : Int) + ((ps.map Prod.snd).sum : Int) -
              ((p.1 : Int) + ((ps.map Prod.fst).sum : Int))) * (Q0_INV_MOD_Q1 : Int)) =
          ((singlePrimeShare p.1 p.2 : Int) - ((p.2 : Int) - (p.1 : Int)) * (Q0_INV_MOD_Q1 : Int)) +
          (((ps.map fun p => singlePrimeShare p.1 p.2).sum : Int) -
            (((ps.map Prod.snd).sum : Int) - ((ps.map Prod.fst).sum : Int)) * (Q0_INV_MOD_Q1 : Int)) := by
        have hm := Int.add_mul ((p.2 : Int) - (p.1 : Int))
          (((ps.map Prod.snd).sum : Int) - ((ps.map Prod.fst).sum : Int)) (Q0_INV_MOD_Q1 : Int)
        have ha1 : (p.2 : Int) + ((ps.map Prod.snd).sum : Int) -
            ((p.1 : Int) + ((ps.map Prod.fst).sum : Int)) =
            ((p.2 : Int) - (p.1 : Int)) +
            (((ps.map Prod.snd).sum : Int) - ((ps.map Prod.fst).sum : Int)) := by omega
        rw [ha1, hm]; omega
      rw [hrew, Int.add_emod, hterm, hrest]; simp
  unfold sumSinglePrime
  have h := hfold shares h0 h1
  push_cast
  rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
  exact h

private theorem int_mod_eq_of_sub_zero {a b m : Int} (hm : 0 < m) (h : (a - b) % m = 0) :
    a % m = b % m := by
  have h1 : (a % m - b % m) % m = 0 := by rwa [← Int.sub_emod]
  have ha0 : 0 ≤ a % m := Int.emod_nonneg a (by omega)
  have ha1 : a % m < m := Int.emod_lt_of_pos a hm
  have hb0 : 0 ≤ b % m := Int.emod_nonneg b (by omega)
  have hb1 : b % m < m := Int.emod_lt_of_pos b hm
  by_cases hge : b % m ≤ a % m
  · rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1; omega
  · have h2 : (a % m - b % m + m) % m = 0 := by rwa [Int.add_emod_right]
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2; omega

private theorem sumSinglePrime_centered_eq (m : Int) (e : Int) (shares : List (Nat × Nat))
    (h0 : ∀ p ∈ shares, p.1 < Q0) (h1 : ∀ p ∈ shares, p.2 < Q1)
    (hlen : shares.length ≤ 1024)
    (hm : m.natAbs ≤ MAX_BATCH_LOTS) (he : e.natAbs < 2 ^ 80)
    (hz0 : ((shares.map Prod.fst).sum : Int) % (Q0 : Int) = ((FLOW_DELTA : Int) * m + e) % (Q0 : Int))
    (hz1 : ((shares.map Prod.snd).sum : Int) % (Q1 : Int) = ((FLOW_DELTA : Int) * m + e) % (Q1 : Int)) :
    let r0 := (shares.map Prod.fst).sum % Q0
    let c0 := (shares.map Prod.fst).sum / Q0
    let Y := sumSinglePrime shares
    c0 ≤ 1024 ∧ r0 < Q0 ∧
    (Q0 : Int) * centerQ1 Y = (FLOW_DELTA : Int) * m + e - (r0 : Int) - (c0 : Int) * (Q0 : Int) := by
  intro r0 c0 Y
  have hq0pos : 0 < Q0 := q0_pos
  have hq1pos : 0 < Q1 := q1_pos
  have hq0lt : Q0 < Q1 := q0_lt_q1
  have hc0_len : c0 ≤ shares.length :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact sum_fst_le_mul shares h0)
  have hc0 : c0 ≤ 1024 := Nat.le_trans hc0_len hlen
  have hr0 : r0 < Q0 := Nat.mod_lt _ hq0pos
  refine ⟨hc0, hr0, ?_⟩
  let S0 := (shares.map Prod.fst).sum
  let S1 := (shares.map Prod.snd).sum
  let r1 := S1 % Q1
  let u := ((r1 + Q1 - r0) % Q1 * Q0_INV_MOD_Q1) % Q1
  have hYeq : Y = (u + Q1 - c0 % Q1) % Q1 := by
    have hsum := sumSinglePrime_int_mod shares h0 h1
    have hinv : ((Q0 : Int) * (Q0_INV_MOD_Q1 : Int)) % (Q1 : Int) = 1 := by decide
    have hS0_nat : S0 = r0 + c0 * Q0 := by
      have hdm := Nat.div_add_mod S0 Q0
      change Q0 * c0 + r0 = S0 at hdm
      rw [Nat.add_comm, Nat.mul_comm]; exact hdm.symm
    have hS0 : (S0 : Int) = (r0 : Int) + (c0 : Int) * (Q0 : Int) := by exact_mod_cast hS0_nat
    have hS1 : (S1 : Int) % (Q1 : Int) = (r1 : Int) := by
      change (S1 : Int) % (Q1 : Int) = ((S1 % Q1 : Nat) : Int); push_cast; rfl
    have hu : (u : Int) % (Q1 : Int) = (((r1 : Int) - (r0 : Int)) * (Q0_INV_MOD_Q1 : Int)) % (Q1 : Int) := by
      unfold u; push_cast
      have hsub : ((r1 + Q1 - r0 : Nat) : Int) = ((r1 : Int) - (r0 : Int)) + (Q1 : Int) := by
        have := Nat.mod_lt S1 hq1pos; omega
      rw [Int.emod_emod, Int.mul_emod, Int.emod_emod, hsub, Int.add_emod_right, ← Int.mul_emod]
    have hsub_s : ((S1 : Int) - (S0 : Int)) % (Q1 : Int) =
        (((r1 : Int) - (r0 : Int)) - (c0 : Int) * (Q0 : Int)) % (Q1 : Int) := by
      have hr1lt : r1 < Q1 := Nat.mod_lt S1 hq1pos
      have hr1mod : (r1 : Int) % (Q1 : Int) = (r1 : Int) := Int.emod_eq_of_lt (by omega) (by omega)
      rw [Int.sub_emod, hS1, hS0, ← hr1mod, ← Int.sub_emod]; congr 1; omega
    have hrhs : ((((S1 : Int) - (S0 : Int)) * (Q0_INV_MOD_Q1 : Int)) % (Q1 : Int)) =
        (((u : Int) - (c0 : Int)) % (Q1 : Int)) := by
      rw [Int.mul_emod, hsub_s, ← Int.mul_emod, Int.sub_mul, Int.mul_assoc,
          Int.sub_emod, ← hu, Int.mul_emod (c0 : Int), hinv, Int.mul_one, Int.emod_emod, ← Int.sub_emod]
    have htarget : (((u + Q1 - c0 % Q1) % Q1 : Nat) : Int) = ((u : Int) - (c0 : Int)) % (Q1 : Int) := by
      have hcmod : c0 % Q1 < Q1 := Nat.mod_lt c0 hq1pos
      have hsub : ((u + Q1 - c0 % Q1 : Nat) : Int) = (u : Int) + (Q1 : Int) - ((c0 % Q1 : Nat) : Int) := by omega
      rw [Int.natCast_emod, hsub, Int.sub_emod ((u : Int) + (Q1 : Int)), Int.add_emod_right,
          Int.natCast_emod c0 Q1, Int.emod_emod, ← Int.sub_emod]
    have hmod_eq : (Y : Int) % (Q1 : Int) =
        ((((S1 : Int) - (S0 : Int)) * (Q0_INV_MOD_Q1 : Int)) % (Q1 : Int)) :=
      int_mod_eq_of_sub_zero (by omega) hsum
    have hYlt : Y < Q1 := Nat.mod_lt _ hq1pos
    have heq : (Y : Int) = (((u + Q1 - c0 % Q1) % Q1 : Nat) : Int) := by
      rw [htarget, ← hrhs, ← hmod_eq, Int.emod_eq_of_lt (by omega) (by omega)]
    exact_mod_cast heq
  let z : Int := (FLOW_DELTA : Int) * m + e
  have hz_abs : z.natAbs < 2 ^ 118 := by
    unfold z FLOW_DELTA MAX_BATCH_LOTS MAX_BATCH_ORDERS MAX_ORDER_LOTS at *
    omega
  let zMod : Nat := (z % (MODULUS_Q : Int)).toNat
  have hzMod_lt : zMod < MODULUS_Q := by
    have hlt : z % (MODULUS_Q : Int) < (MODULUS_Q : Int) := Int.emod_lt_of_pos z (by decide)
    have hge : 0 ≤ z % (MODULUS_Q : Int) := Int.emod_nonneg z (by decide)
    omega
  have hzMod_eq : (zMod : Int) = z % (MODULUS_Q : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg z (by decide))
  have hzMod_q0 : zMod % Q0 = r0 := by
    have hdvd : (Q0 : Int) ∣ (MODULUS_Q : Int) := ⟨(Q1 : Int), by unfold MODULUS_Q; push_cast; rfl⟩
    have h1' : (zMod : Int) % (Q0 : Int) = z % (Q0 : Int) := by
      rw [hzMod_eq]; exact Int.emod_emod_of_dvd z hdvd
    have h4' : ((zMod % Q0 : Nat) : Int) = (r0 : Int) := by
      have : (r0 : Int) = (S0 : Int) % (Q0 : Int) := by change ((S0 % Q0 : Nat) : Int) = _; push_cast; rfl
      rw [Int.natCast_emod, h1', this, hz0]
    exact_mod_cast h4'
  have hzMod_q1 : zMod % Q1 = r1 := by
    have hdvd : (Q1 : Int) ∣ (MODULUS_Q : Int) := ⟨(Q0 : Int), by unfold MODULUS_Q; push_cast; rw [Int.mul_comm]⟩
    have h1' : (zMod : Int) % (Q1 : Int) = z % (Q1 : Int) := by
      rw [hzMod_eq]; exact Int.emod_emod_of_dvd z hdvd
    have h4' : ((zMod % Q1 : Nat) : Int) = (r1 : Int) := by
      have : (r1 : Int) = (S1 : Int) % (Q1 : Int) := by change ((S1 % Q1 : Nat) : Int) = _; push_cast; rfl
      rw [Int.natCast_emod, h1', this, hz1]
    exact_mod_cast h4'
  have hcrt : zMod = r0 + Q0 * u := by
    have h := crt_reconstruct_unique zMod hzMod_lt
    dsimp only at h
    rw [hzMod_q0, hzMod_q1] at h
    exact h
  have hcrtI : (zMod : Int) = (r0 : Int) + (Q0 : Int) * (u : Int) := by exact_mod_cast hcrt
  have hc0_mod : c0 % Q1 = c0 := Nat.mod_eq_of_lt (by unfold Q1; omega)
  have hu_lt : u < Q1 := Nat.mod_lt _ hq1pos
  by_cases hzn : 0 ≤ z
  · have hzMod_pos : (zMod : Int) = z := by
      rw [hzMod_eq, Int.emod_eq_of_lt hzn (by unfold MODULUS_Q Q0 Q1 at *; omega)]
    have hu_small : u < 2 ^ 58 := by
      have hq0_big : 2 ^ 60 < Q0 := by decide
      have hz_lt : z < ((2 ^ 118 : Nat) : Int) := by
        have habs : ((z.natAbs : Nat) : Int) = z := Int.natAbs_of_nonneg hzn
        rw [← habs]; exact Int.ofNat_lt.mpr hz_abs
      have hle_z : ((Q0 * u : Nat) : Int) ≤ z := by
        rw [Int.natCast_mul]
        have hr0_nn : (0 : Int) ≤ (r0 : Int) := Int.natCast_nonneg r0
        have heq : (r0 : Int) + (Q0 : Int) * (u : Int) = z := hcrtI.symm.trans hzMod_pos
        omega
      have hltI : ((Q0 * u : Nat) : Int) < ((2 ^ 118 : Nat) : Int) := Int.lt_of_le_of_lt hle_z hz_lt
      have hltN : Q0 * u < 2 ^ 118 := by exact_mod_cast hltI
      have h2 : 2 ^ 60 * u < 2 ^ 60 * 2 ^ 58 := by
        have hpow : 2 ^ 60 * 2 ^ 58 = 2 ^ 118 := by rw [← Nat.pow_add]
        rw [hpow]
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right u (Nat.le_of_lt hq0_big)) hltN
      exact Nat.lt_of_mul_lt_mul_left h2
    by_cases huc : c0 ≤ u
    · have hY_val : Y = u - c0 := by
        rw [hYeq, hc0_mod, show u + Q1 - c0 = (u - c0) + Q1 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
      have hY_le : Y ≤ HALF_Q1 := by rw [hY_val]; unfold HALF_Q1 Q1; omega
      unfold centerQ1
      rw [ite_eq_left hY_le, hY_val]
      have hsub : ((u - c0 : Nat) : Int) = (u : Int) - (c0 : Int) := by omega
      rw [hsub, Int.mul_sub]
      have hqu : (Q0 : Int) * (u : Int) = z - (r0 : Int) := by omega
      rw [hqu, Int.mul_comm (c0 : Int) (Q0 : Int)]
    · have hY_val : Y = u + Q1 - c0 := by
        rw [hYeq, hc0_mod, Nat.mod_eq_of_lt (by omega)]
      have hY_gt : ¬ Y ≤ HALF_Q1 := by rw [hY_val]; unfold HALF_Q1 Q1; omega
      unfold centerQ1
      rw [ite_eq_right hY_gt, hY_val]
      have hsub : ((u + Q1 - c0 : Nat) : Int) - (Q1 : Int) = (u : Int) - (c0 : Int) := by omega
      rw [hsub, Int.mul_sub]
      have hqu : (Q0 : Int) * (u : Int) = z - (r0 : Int) := by omega
      rw [hqu, Int.mul_comm (c0 : Int) (Q0 : Int)]
  · have hz_neg : z < 0 := by omega
    have hzMod_neg : (zMod : Int) = (MODULUS_Q : Int) + z := by
      rw [hzMod_eq, ← Int.add_emod_right z (MODULUS_Q : Int),
          Int.emod_eq_of_lt (by unfold MODULUS_Q Q0 Q1 at *; omega) (by unfold MODULUS_Q Q0 Q1 at *; omega)]
      omega
    have hqu : (Q0 : Int) * ((Q1 : Int) - (u : Int)) = (r0 : Int) - z := by
      have hmQ : (MODULUS_Q : Int) = (Q0 : Int) * (Q1 : Int) := by unfold MODULUS_Q; push_cast; rfl
      rw [Int.mul_sub]; omega
    have hu_close : Q1 - u < 2 ^ 58 := by
      have hq0_big : 2 ^ 60 + 2 ^ 59 < Q0 := by decide
      have hq0_lt : Q0 < 2 ^ 61 := by decide
      have hltN : Q0 * (Q1 - u) < 2 ^ 118 + Q0 := by
        have hcast : ((Q0 * (Q1 - u) : Nat) : Int) = (Q0 : Int) * ((Q1 : Int) - (u : Int)) := by
          rw [Int.natCast_mul, Int.ofNat_sub (Nat.le_of_lt hu_lt)]
        have hltI : ((Q0 * (Q1 - u) : Nat) : Int) < ((2 ^ 118 + Q0 : Nat) : Int) := by
          rw [hcast, hqu, Int.natCast_add]
          have hrz : (r0 : Int) < (Q0 : Int) := Int.ofNat_lt.mpr (Nat.mod_lt _ q0_pos)
          have hzn1 : -z < ((2 ^ 118 : Nat) : Int) := by
            have habs : ((z.natAbs : Nat) : Int) = -z := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hz_neg)
            rw [← habs]; exact Int.ofNat_lt.mpr hz_abs
          have hsub_eq : (r0 : Int) - z = -z + (r0 : Int) := by rw [Int.sub_eq_add_neg, Int.add_comm]
          rw [hsub_eq]
          exact Int.add_lt_add hzn1 hrz
        exact_mod_cast hltI
      have h2 : (2 ^ 60 + 2 ^ 59) * (Q1 - u) < 2 ^ 118 + 2 ^ 61 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hq0_big))
          (Nat.lt_trans hltN (Nat.add_lt_add_left hq0_lt _))
      have h3 : 2 ^ 118 + 2 ^ 61 < (2 ^ 60 + 2 ^ 59) * 2 ^ 58 := by
        rw [Nat.add_mul, ← Nat.pow_add, ← Nat.pow_add]
        have hltp : 2 ^ 61 < 2 ^ 117 := Nat.pow_lt_pow_right (by decide) (by decide)
        exact Nat.add_lt_add_left hltp _
      exact Nat.lt_of_mul_lt_mul_left (Nat.lt_trans h2 h3)
    have hY_val : Y = u - c0 := by
      have hu_ge_c0 : c0 ≤ u := by unfold Q1 at *; omega
      rw [hYeq, hc0_mod, show u + Q1 - c0 = (u - c0) + Q1 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    have hY_gt : ¬ Y ≤ HALF_Q1 := by rw [hY_val]; unfold HALF_Q1 Q1 at *; omega
    unfold centerQ1
    rw [ite_eq_right hY_gt, hY_val]
    have hsub : ((u - c0 : Nat) : Int) - (Q1 : Int) = -((Q1 : Int) - (u : Int)) - (c0 : Int) := by
      have : c0 ≤ u := by unfold Q1 at *; omega
      omega
    rw [hsub, Int.mul_sub, Int.mul_neg, hqu, Int.mul_comm (c0 : Int) (Q0 : Int)]
    omega

private theorem int_mul_pos_cancel {a x : Int} (ha : 0 < a) (h : 0 < a * x) : 0 < x := by
  rcases Int.lt_trichotomy 0 x with hlt | heq | hgt
  · exact hlt
  · subst heq; rw [Int.mul_zero] at h; omega
  · have : a * x ≤ a * 0 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_zero] at this; omega

private theorem int_mul_le_cancel {a x y : Int} (ha : 0 < a) (h : a * x ≤ a * y) : x ≤ y := by
  rcases Int.lt_trichotomy y x with hlt | _ | _
  · have hpos : 0 < a * (x - y) := Int.mul_pos ha (by omega)
    rw [Int.mul_sub] at hpos; omega
  · omega
  · omega

private theorem int_mul_lt_cancel {a x y : Int} (ha : 0 < a) (h : a * x < a * y) : x < y := by
  rcases Int.lt_trichotomy x y with hlt | heq | _
  · exact hlt
  · subst heq; omega
  · have hnn : 0 ≤ a * (x - y) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub] at hnn; omega

/-- **48-Order Masked Cyclic-Interval Sign Exactness**:
For every integer gap `g` within the 48-order bound (`|g| ≤ 48 * 2^30`), every Hint-MLWE
noise `|e| < 2^80`, every active quorum share list (`len ≤ 1024`) reconstructing
`FLOW_DELTA * g + e` mod `Q0` and `Q1`, and every uniform mask `r < Q1`,
`inSignInterval ((Y - THETA + r) mod Q1) r = decide (0 < g)`. -/
theorem inSignInterval_exact_48_orders (g : Int) (e : Int) (shares : List (Nat × Nat)) (r : Nat)
    (h0 : ∀ p ∈ shares, p.1 < Q0) (h1 : ∀ p ∈ shares, p.2 < Q1)
    (hlen : shares.length ≤ 1024)
    (hg : g.natAbs ≤ MAX_BATCH_LOTS) (he : e.natAbs < 2 ^ 80) (hr : r < Q1)
    (hz0 : ((shares.map Prod.fst).sum : Int) % (Q0 : Int) = ((FLOW_DELTA : Int) * g + e) % (Q0 : Int))
    (hz1 : ((shares.map Prod.snd).sum : Int) % (Q1 : Int) = ((FLOW_DELTA : Int) * g + e) % (Q1 : Int)) :
    let Y := sumSinglePrime shares
    let Y' := (Y + Q1 - THETA) % Q1
    inSignInterval ((Y' + r) % Q1) r = decide (0 < g) := by
  intro Y Y'
  have hY'lt : Y' < Q1 := Nat.mod_lt _ q1_pos
  rw [inSignInterval_iff Y' r hY'lt hr]
  obtain ⟨hc0, hr0, hcent⟩ := sumSinglePrime_centered_eq g e shares h0 h1 hlen hg he hz0 hz1
  have htheta := theta_mul_q0_bounds
  have hdiff : (Q0 : Int) * (centerQ1 Y - (THETA : Int)) =
      (FLOW_DELTA : Int) * g + e - ((shares.map Prod.fst).sum % Q0 : Nat) -
      ((shares.map Prod.fst).sum / Q0 : Nat) * (Q0 : Int) - (Q0 : Int) * (THETA : Int) := by
    rw [Int.mul_sub, hcent]
  have hYlt : Y < Q1 := Nat.mod_lt _ q1_pos
  have hY'_eq : (Y' : Int) = (centerQ1 Y - (THETA : Int)) % (Q1 : Int) := by
    unfold Y' centerQ1
    have hq1v : Q1 = 2305843009213554689 := rfl
    have hhv : HALF_Q1 = 1152921504606777344 := rfl
    have hthv : THETA = 1056832 := rfl
    split
    · next hle =>
      by_cases hgt : THETA ≤ Y
      · rw [show Y + Q1 - THETA = (Y - THETA) + Q1 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), Int.emod_eq_of_lt (by omega) (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega), ← Int.add_emod_right ((Y : Int) - (THETA : Int)) (Q1 : Int),
            Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · next hgt =>
      rw [show Y + Q1 - THETA = (Y - THETA) + Q1 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega),
          ← Int.add_emod_right ((Y : Int) - (Q1 : Int) - (THETA : Int)) (Q1 : Int),
          Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have hq0_val : Q0 = 2287828610704211969 := rfl
  have hq1_val : Q1 = 2305843009213554689 := rfl
  have hhalf_val : HALF_Q1 = 1152921504606777344 := rfl
  have hth_val : THETA = 1056832 := rfl
  have hdelta_val : FLOW_DELTA = 2 ^ 82 := rfl
  have hmax_val : MAX_BATCH_LOTS = 48 * 2 ^ 30 := rfl
  have hq0_posI : (0 : Int) < (Q0 : Int) := by rw [hq0_val]; omega
  have hdelta_posI : (0 : Int) ≤ (FLOW_DELTA : Int) := by rw [hdelta_val]; omega
  have hc0_q0_le : ((shares.map Prod.fst).sum / Q0 : Nat) * (Q0 : Int) ≤ 1024 * (Q0 : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by rw [hq0_val]; omega)
  have htheta_loI : ((FLOW_DELTA / 2 : Nat) : Int) - (Q0 : Int) < (Q0 : Int) * (THETA : Int) := by
    have h1' : ((FLOW_DELTA / 2 - Q0 : Nat) : Int) < ((Q0 * THETA : Nat) : Int) := by
      exact_mod_cast htheta.1
    rw [Int.ofNat_sub (by decide), Int.natCast_mul] at h1'; exact h1'
  have htheta_hiI : (Q0 : Int) * (THETA : Int) ≤ ((FLOW_DELTA / 2 : Nat) : Int) := by
    have h1' : ((Q0 * THETA : Nat) : Int) ≤ ((FLOW_DELTA / 2 : Nat) : Int) := by
      exact_mod_cast htheta.2
    rwa [Int.natCast_mul] at h1'
  have hq0_half : (Q0 : Int) * (HALF_Q1 : Int) = 2287828610704211969 * 1152921504606777344 := rfl
  by_cases hpos : 0 < g
  · have hm_lo : (FLOW_DELTA : Int) ≤ (FLOW_DELTA : Int) * g := by
      have h1' := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ g) hdelta_posI
      rwa [Int.mul_one] at h1'
    have hm_hi : (FLOW_DELTA : Int) * g ≤ (2 ^ 82 : Int) * (48 * 2 ^ 30 : Int) := by
      have h1' := Int.mul_le_mul_of_nonneg_left (by rw [hmax_val] at hg; omega : g ≤ 48 * 2 ^ 30) hdelta_posI
      rwa [hdelta_val] at h1'
    have hlow : 0 < centerQ1 Y - (THETA : Int) :=
      int_mul_pos_cancel hq0_posI (by
        rw [hdiff]; simp only [hq0_val, hdelta_val, hth_val] at hm_lo hc0_q0_le htheta_hiI hr0 ⊢; omega)
    have hhigh : centerQ1 Y - (THETA : Int) ≤ (HALF_Q1 : Int) :=
      int_mul_le_cancel hq0_posI (by
        rw [hdiff, hq0_half]; simp only [hq0_val, hdelta_val, hth_val] at hm_hi htheta_loI ⊢; omega)
    have hY'val : (Y' : Int) = centerQ1 Y - (THETA : Int) := by
      rw [hY'_eq, Int.emod_eq_of_lt (by omega) (by rw [hq1_val, hhalf_val] at *; omega)]
    rw [decide_eq_true hpos, decide_eq_true (by omega)]
  · have hm_hi : (FLOW_DELTA : Int) * g ≤ 0 := by
      have h1' := Int.mul_le_mul_of_nonneg_left (by omega : g ≤ 0) hdelta_posI
      rwa [Int.mul_zero] at h1'
    have hm_lo : -((2 ^ 82 : Int) * (48 * 2 ^ 30 : Int)) ≤ (FLOW_DELTA : Int) * g := by
      have h1' := Int.mul_le_mul_of_nonneg_left (by rw [hmax_val] at hg; omega : -(48 * 2 ^ 30 : Int) ≤ g) hdelta_posI
      rw [Int.mul_neg, hdelta_val] at h1'; exact h1'
    have hhigh : centerQ1 Y - (THETA : Int) < 0 :=
      int_mul_lt_cancel hq0_posI (by
        rw [hdiff, Int.mul_zero]; simp only [hq0_val, hdelta_val, hth_val] at hm_hi htheta_loI ⊢; omega)
    have hlow : -(HALF_Q1 : Int) ≤ centerQ1 Y - (THETA : Int) :=
      int_mul_le_cancel hq0_posI (by
        rw [hdiff, Int.mul_neg, hq0_half]
        simp only [hq0_val, hdelta_val, hth_val] at hm_lo hc0_q0_le htheta_hiI hr0 ⊢; omega)
    have hY'val : (Y' : Int) = centerQ1 Y - (THETA : Int) + (Q1 : Int) := by
      rw [hY'_eq, ← Int.add_emod_right _ (Q1 : Int),
          Int.emod_eq_of_lt (by rw [hq1_val, hhalf_val] at *; omega) (by omega)]
    rw [decide_eq_false hpos, decide_eq_false (by rw [hq1_val, hhalf_val] at *; omega)]

/-- **48-Order Exact Riesel-61 65-Bit Shift-Subtract Integer Extraction**:
For any non-negative terminal volume `m ≤ 48 * 2^30` and Hint-MLWE noise `|e| < 2^80`,
shifting `Y = sumSinglePrime shares` by `+THETA mod Q1` yields a 58-bit `Ypos` whose exact
integer `m` is recovered by `riesel61Extract Ypos`. -/
theorem riesel61Extract_exact_48_orders (m : Nat) (e : Int) (shares : List (Nat × Nat))
    (h0 : ∀ p ∈ shares, p.1 < Q0) (h1 : ∀ p ∈ shares, p.2 < Q1)
    (hlen : shares.length ≤ 1024)
    (hm : m ≤ MAX_BATCH_LOTS) (he : e.natAbs < 2 ^ 80)
    (hz0 : ((shares.map Prod.fst).sum : Int) % (Q0 : Int) = ((FLOW_DELTA : Int) * (m : Int) + e) % (Q0 : Int))
    (hz1 : ((shares.map Prod.snd).sum : Int) % (Q1 : Int) = ((FLOW_DELTA : Int) * (m : Int) + e) % (Q1 : Int)) :
    let Ypos := (sumSinglePrime shares + THETA) % Q1
    Ypos < 2 ^ 58 ∧ riesel61Extract Ypos = m := by
  intro Ypos
  let Y := sumSinglePrime shares
  obtain ⟨hc0, hr0, hcent⟩ := sumSinglePrime_centered_eq (m : Int) e shares h0 h1 hlen (by omega) he hz0 hz1
  have htheta := theta_mul_q0_bounds
  have hq0_val : Q0 = 2287828610704211969 := rfl
  have hq1_val : Q1 = 2305843009213554689 := rfl
  have hth_val : THETA = 1056832 := rfl
  have hdelta_val : FLOW_DELTA = 2 ^ 82 := rfl
  have hmax_val : MAX_BATCH_LOTS = 48 * 2 ^ 30 := rfl
  have hprod : (Q0 : Int) * (centerQ1 Y + (THETA : Int)) =
      (FLOW_DELTA : Int) * (m : Int) +
        (e - ((shares.map Prod.fst).sum % Q0 : Nat) -
          ((shares.map Prod.fst).sum / Q0 : Nat) * (Q0 : Int) + (Q0 : Int) * (THETA : Int)) := by
    rw [Int.mul_add, hcent]; omega
  have hq0_posI : (0 : Int) < (Q0 : Int) := by rw [hq0_val]; omega
  have hdelta_posI : (0 : Int) ≤ (FLOW_DELTA : Int) := by rw [hdelta_val]; omega
  have hc0_q0_le : ((shares.map Prod.fst).sum / Q0 : Nat) * (Q0 : Int) ≤ 1024 * (Q0 : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by rw [hq0_val]; omega)
  have htheta_loI : ((FLOW_DELTA / 2 : Nat) : Int) - (Q0 : Int) < (Q0 : Int) * (THETA : Int) := by
    have h1' : ((FLOW_DELTA / 2 - Q0 : Nat) : Int) < ((Q0 * THETA : Nat) : Int) := by
      exact_mod_cast htheta.1
    rw [Int.ofNat_sub (by decide), Int.natCast_mul] at h1'; exact h1'
  have htheta_hiI : (Q0 : Int) * (THETA : Int) ≤ ((FLOW_DELTA / 2 : Nat) : Int) := by
    have h1' : ((Q0 * THETA : Nat) : Int) ≤ ((FLOW_DELTA / 2 : Nat) : Int) := by
      exact_mod_cast htheta.2
    rwa [Int.natCast_mul] at h1'
  have hm_lo : (0 : Int) ≤ (FLOW_DELTA : Int) * (m : Int) := Int.mul_nonneg hdelta_posI (by omega)
  have hm_hi : (FLOW_DELTA : Int) * (m : Int) ≤ (2 ^ 82 : Int) * (48 * 2 ^ 30 : Int) := by
    have h1' := Int.mul_le_mul_of_nonneg_left (by rw [hmax_val] at hm; omega : (m : Int) ≤ 48 * 2 ^ 30) hdelta_posI
    rwa [hdelta_val] at h1'
  have hq0_pow58 : (Q0 : Int) * (2 ^ 58 : Int) = 2287828610704211969 * (2 ^ 58 : Int) := rfl
  have hpos_int : 0 < centerQ1 Y + (THETA : Int) :=
    int_mul_pos_cancel hq0_posI (by
      rw [hprod]; simp only [hq0_val, hdelta_val, hth_val] at hm_lo hc0_q0_le htheta_loI hr0 ⊢; omega)
  have hlt_58_int : centerQ1 Y + (THETA : Int) < (2 ^ 58 : Int) :=
    int_mul_lt_cancel hq0_posI (by
      rw [hprod, hq0_pow58]; simp only [hq0_val, hdelta_val, hth_val] at hm_hi htheta_hiI ⊢; omega)
  have hYpos_eq : (Ypos : Int) = centerQ1 Y + (THETA : Int) := by
    have hmod : (Ypos : Int) = (centerQ1 Y + (THETA : Int)) % (Q1 : Int) := by
      unfold Ypos centerQ1
      split
      · rw [Int.natCast_emod, Int.natCast_add]
      · rw [← Int.add_emod_right _ (Q1 : Int)]
        have heq : (Y : Int) - (Q1 : Int) + (THETA : Int) + (Q1 : Int) = ((Y + THETA : Nat) : Int) := by
          rw [Int.natCast_add]; omega
        rw [heq, Int.natCast_emod]
    rw [hmod, Int.emod_eq_of_lt (by omega) (by rw [hq1_val]; omega)]
  have hYpos_lt : Ypos < 2 ^ 58 := by omega
  have hrem_bounds : (FLOW_DELTA : Int) * (m : Int) ≤ (Q0 : Int) * (Ypos : Int) ∧
      (Q0 : Int) * (Ypos : Int) < (FLOW_DELTA : Int) * ((m : Int) + 1) := by
    rw [hYpos_eq, hprod, Int.mul_add, Int.mul_one]
    simp only [hq0_val, hdelta_val, hth_val] at hc0_q0_le htheta_loI htheta_hiI hr0 ⊢; omega
  have hdiv : (Q0 * Ypos) / FLOW_DELTA = m := by
    have hlo : m * FLOW_DELTA ≤ Q0 * Ypos := by
      have : ((m * FLOW_DELTA : Nat) : Int) ≤ ((Q0 * Ypos : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_mul, Int.mul_comm]; exact hrem_bounds.1
      exact_mod_cast this
    have hhi : Q0 * Ypos < (m + 1) * FLOW_DELTA := by
      have : ((Q0 * Ypos : Nat) : Int) < (((m + 1) * FLOW_DELTA : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_add]
        change (Q0 : Int) * (Ypos : Int) < ((m : Int) + 1) * (FLOW_DELTA : Int)
        rw [Int.mul_comm ((m : Int) + 1)]; exact hrem_bounds.2
      exact_mod_cast this
    have hdpos : 0 < FLOW_DELTA := by decide
    have h1 := (Nat.le_div_iff_mul_le hdpos).mpr hlo
    have h2 := (Nat.div_lt_iff_lt_mul hdpos).mpr hhi
    omega
  have hriesel : riesel61Extract Ypos = (Q0 * Ypos) / FLOW_DELTA := by
    unfold riesel61Extract
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hq0_split : Q0 = 2 ^ 54 * 127 + 1 := by decide
    have hdecomp : 2 ^ 54 * (Ypos / 2 ^ 54) + Ypos % 2 ^ 54 = Ypos := Nat.div_add_mod Ypos (2 ^ 54)
    have hmod_lt : Ypos % 2 ^ 54 < 2 ^ 54 := Nat.mod_lt Ypos (by decide)
    have hmul : Q0 * Ypos = 2 ^ 54 * (Ypos * 2 ^ 7 + Ypos / 2 ^ 54 - Ypos) + Ypos % 2 ^ 54 := by
      have hrew : Ypos * 2 ^ 7 + Ypos / 2 ^ 54 - Ypos = 127 * Ypos + Ypos / 2 ^ 54 := by omega
      rw [hrew, hq0_split, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_assoc,
          Nat.add_assoc, hdecomp]
    have hflow : FLOW_DELTA = 2 ^ 54 * 2 ^ 28 := by decide
    rw [hmul, hflow, ← Nat.div_div_eq_div_mul,
        Nat.mul_add_div (by decide : 0 < 2 ^ 54), Nat.div_eq_of_lt hmod_lt, Nat.add_zero]
  exact ⟨hYpos_lt, hriesel.trans hdiv⟩

/-! ### Walrasian Clearing & Clamped 48-Order Masked Clearing Step -/

/-- Popcount of `true` flags in a boolean list. -/
@[expose] def popcount (bs : List Bool) : Nat := (bs.filter id).length

/-- First tick `t ∈ [0..127]` where `D(t + 1) ≤ S(t)` (Walrasian clearing tick). -/
@[expose] def walrasianClearingTick (orders : List FlowOrderSpec) : Nat :=
  popcount ((List.range GAP_COUNT).map fun m => decide (0 < gapAt orders m))

private theorem popcount_lt_prefix (n k : Nat) (hk : k ≤ n) :
    popcount ((List.range n).map fun m => decide (m < k)) = k := by
  induction n generalizing k with
  | zero => simp [popcount]; omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    unfold popcount
    rw [List.filter_append, List.length_append]
    by_cases h : n < k
    · have hk' : k = n + 1 := by omega
      subst hk'
      have hprev : ((List.range n).map fun m => decide (m < n + 1)) =
          ((List.range n).map fun m => decide (m < n)) :=
        List.map_congr_left fun m hm => by
          have := List.mem_range.mp hm
          simp [decide_eq_true (by omega : m < n + 1), decide_eq_true this]
      rw [hprev]
      have hih := ih n (Nat.le_refl n)
      unfold popcount at hih
      simp [hih]
    · have hih := ih k (by omega)
      unfold popcount at hih
      simp [hih, h]

private theorem exists_first_nonpos_gap (orders : List FlowOrderSpec)
    (ht : ∀ o ∈ orders, o.limitTick < FLOW_TICKS) :
    ∃ p < FLOW_TICKS, gapAt orders p ≤ 0 ∧ (∀ m < p, 0 < gapAt orders m) := by
  suffices h : ∀ k ≤ FLOW_TICKS, (∃ p < k, gapAt orders p ≤ 0) ∨ (∀ m < k, 0 < gapAt orders m) by
    rcases h FLOW_TICKS (Nat.le_refl _) with ⟨p, hp, hgp⟩ | hall
    · -- Find the smallest such `p` by strong induction
      suffices hmin : ∀ bound, (∃ p ≤ bound, p < FLOW_TICKS ∧ gapAt orders p ≤ 0) →
          ∃ p < FLOW_TICKS, gapAt orders p ≤ 0 ∧ (∀ m < p, 0 < gapAt orders m) by
        exact hmin p ⟨p, Nat.le_refl p, hp, hgp⟩
      intro bound
      induction bound with
      | zero =>
        rintro ⟨p, hp0, hpf, hgp⟩
        have : p = 0 := by omega
        subst this
        exact ⟨0, hpf, hgp, fun m hm => by omega⟩
      | succ b ih =>
        rintro ⟨p, hpb, hpf, hgp⟩
        by_cases hex : ∃ q ≤ b, q < FLOW_TICKS ∧ gapAt orders q ≤ 0
        · exact ih hex
        · have hp_eq : p = b + 1 := by
            by_cases hlt : p ≤ b
            · exact False.elim (hex ⟨p, hlt, hpf, hgp⟩)
            · omega
          subst hp_eq
          refine ⟨b + 1, hpf, hgp, fun m hm => ?_⟩
          by_cases hpos : 0 < gapAt orders m
          · exact hpos
          · exact False.elim (hex ⟨m, by omega, by omega, by omega⟩)
    · have htop : gapAt orders 127 ≤ 0 := by
        unfold gapAt
        have h0 := buyDemandAt_top_zero orders ht
        change (buyDemandAt orders FLOW_TICKS : Int) - (sellSupplyAt orders 127 : Int) ≤ 0
        rw [h0]; omega
      have hpos := hall 127 (by decide)
      omega
  intro k hk
  induction k with
  | zero => exact Or.inr fun m hm => by omega
  | succ k ih =>
    rcases ih (by omega) with ⟨p, hp, hgp⟩ | hall
    · exact Or.inl ⟨p, by omega, hgp⟩
    · by_cases hg : gapAt orders k ≤ 0
      · exact Or.inl ⟨k, by omega, hg⟩
      · exact Or.inr fun m hm => by
          by_cases hmk : m < k
          · exact hall m hmk
          · have : m = k := by omega
            subst this; omega

/-- **Walrasian Clearing Tick Optimality**:
For any valid order batch (`limitTick < 128`), `p* = walrasianClearingTick orders`:
1. lies in `[0, 127]`,
2. satisfies `0 < gapAt orders m ↔ m < p*` for every `m < 127` and `gapAt orders p* ≤ 0`,
3. **maximizes clearable volume** across all 128 ticks: `∀ t < 128, min D(t) S(t) ≤ min D(p*) S(p*)`. -/
theorem walrasianClearingTick_optimal (orders : List FlowOrderSpec)
    (ht : ∀ o ∈ orders, o.limitTick < FLOW_TICKS) :
    let p := walrasianClearingTick orders
    p < FLOW_TICKS ∧
    gapAt orders p ≤ 0 ∧
    (∀ m < GAP_COUNT, 0 < gapAt orders m ↔ m < p) ∧
    (∀ t < FLOW_TICKS,
      min (buyDemandAt orders t) (sellSupplyAt orders t) ≤
        min (buyDemandAt orders p) (sellSupplyAt orders p)) := by
  obtain ⟨p0, hp0lt, hgp0, hprev⟩ := exists_first_nonpos_gap orders ht
  have hsigns : ((List.range GAP_COUNT).map fun m => decide (0 < gapAt orders m)) =
      ((List.range GAP_COUNT).map fun m => decide (m < p0)) := by
    refine List.map_congr_left fun m hm => ?_
    have hmlt : m < GAP_COUNT := List.mem_range.mp hm
    by_cases h : m < p0
    · rw [decide_eq_true (hprev m h), decide_eq_true h]
    · have hle : gapAt orders m ≤ gapAt orders p0 := gapAt_anti orders (by omega)
      rw [decide_eq_false (by omega), decide_eq_false h]
  have hp_eq : walrasianClearingTick orders = p0 := by
    unfold walrasianClearingTick
    rw [hsigns]
    exact popcount_lt_prefix GAP_COUNT p0 (by unfold GAP_COUNT FLOW_TICKS at *; omega)
  dsimp only
  rw [hp_eq]
  refine ⟨hp0lt, hgp0, ?_, ?_⟩
  · intro m hmlt
    by_cases h : m < p0
    · exact ⟨fun _ => h, fun _ => hprev m h⟩
    · have hle : gapAt orders m ≤ gapAt orders p0 := gapAt_anti orders (by omega)
      exact ⟨fun hg => by omega, fun hm => absurd hm h⟩
  · intro t htlt
    by_cases hle : t ≤ p0
    · by_cases heq : t = p0
      · subst heq; exact Nat.le_refl _
      · -- `t < p0`: `S(t) ≤ S(p0)` and `S(t) < D(t+1) ≤ D(p0)?` Actually `gapAt orders (p0-1) > 0` gives `S(p0-1) < D(p0)`, and `S(t) ≤ S(p0-1)`!
        have hts : t ≤ p0 - 1 := by omega
        have hs_le_prev : sellSupplyAt orders t ≤ sellSupplyAt orders (p0 - 1) :=
          sellSupplyAt_mono orders hts
        have hprev_pos : 0 < gapAt orders (p0 - 1) := hprev (p0 - 1) (by omega)
        unfold gapAt at hprev_pos
        have hp0_eq : p0 - 1 + 1 = p0 := by omega
        rw [hp0_eq] at hprev_pos
        have hs_le_p0 : sellSupplyAt orders t ≤ sellSupplyAt orders p0 :=
          sellSupplyAt_mono orders hle
        omega
    · -- `p0 < t`: `D(t) ≤ D(p0+1) ≤ S(p0)` and `D(t) ≤ D(p0)`!
      have hd_le_next : buyDemandAt orders t ≤ buyDemandAt orders (p0 + 1) :=
        buyDemandAt_anti orders (by omega)
      have hd_le_p0 : buyDemandAt orders t ≤ buyDemandAt orders p0 :=
        buyDemandAt_anti orders (by omega)
      unfold gapAt at hgp0
      omega

/-- Clamped clearing from the 4 (or 5 if `reserve`) extracted terminal sums at `tick`,
matching `flow_keeper::FlowClear::candidates` / `flow_zero_leak::ZeroLeakOutcome::from_phase2_bits`. -/
@[expose] def clampedOutcomeFromTerminals (ladder : FlowLadder) (tick : Nat) (reserve : Bool)
    (dAt sAt dPast sPast : Nat) (feeLots : Option Nat) : ZeroLeakOutcome :=
  let buysLong := decide (sAt ≤ dAt)
  let long := if buysLong then dAt else sAt
  let past := if buysLong then dPast else sPast
  let short := if buysLong then sAt else dAt
  let dMarg := dAt - dPast
  let sMarg := sAt - sPast
  let den := long - past
  if short = 0 then
    let cands :=
      if reserve then
        match FlowClear.mk? ladder tick 0 0 with
        | some c => [⟨c, 0, 0⟩]
        | none => []
      else []
    ⟨tick, 0, cands, feeLots⟩
  else
    let deltaShort := short - past
    let someNum := GRAINS * deltaShort
    let kLo := if den = 0 then GRAINS else someNum / den
    let hasHi := decide (den ≠ 0 ∧ someNum % den ≠ 0 ∧ kLo < GRAINS)
    let mkCand (k : Nat) : Option ZeroLeakCandidate :=
      let kBuy := if buysLong then k else GRAINS
      let kSell := if buysLong then GRAINS else k
      (FlowClear.mk? ladder tick kBuy kSell).map fun c =>
        ⟨c, GRAINS * dPast + kBuy * dMarg, GRAINS * sPast + kSell * sMarg⟩
    let c0 := (mkCand kLo).toList
    let c1 := if hasHi then (mkCand (kLo + 1)).toList else []
    ⟨tick, short, c0 ++ c1, feeLots⟩

/-- Reference cleartext clearing of an order batch (matching `flow_keeper.rs`). -/
@[expose] def referenceFlowClearing (orders : List FlowOrderSpec) (ladder : FlowLadder)
    (reserve : Bool) : ZeroLeakOutcome :=
  let tick := walrasianClearingTick orders
  let dAt := buyDemandAt orders tick
  let sAt := sellSupplyAt orders tick
  let dPast := if tick = FLOW_TICKS - 1 then 0 else buyDemandAt orders (tick + 1)
  let sPast := if tick = 0 then 0 else sellSupplyAt orders (tick - 1)
  let feeLots := if reserve then some (buyDemandAt orders 0) else none
  clampedOutcomeFromTerminals ladder tick reserve dAt sAt dPast sPast feeLots

/-- Canonical 3-seat CRT sharing of `z = FLOW_DELTA * v + e` (each seat's residue `< Q0` and `< Q1`),
representing the Hint-MLWE local projections of 3 active seats. -/
structure TrioCrtProjection (v : Int) (e : Int) where
  shares : List (Nat × Nat)
  len_eq : shares.length = 3
  lt_q0 : ∀ p ∈ shares, p.1 < Q0
  lt_q1 : ∀ p ∈ shares, p.2 < Q1
  sum_q0 : ((shares.map Prod.fst).sum : Int) % (Q0 : Int) = ((FLOW_DELTA : Int) * v + e) % (Q0 : Int)
  sum_q1 : ((shares.map Prod.snd).sum : Int) % (Q1 : Int) = ((FLOW_DELTA : Int) * v + e) % (Q1 : Int)

/-- Deterministic canonical 3-seat CRT split of `FLOW_DELTA * v + e` (used for concrete execution
and constructive witnesses). -/
@[expose] def canonicalCrtProjection (v : Int) (e : Int) : TrioCrtProjection v e :=
  let z : Int := (FLOW_DELTA : Int) * v + e
  let r0 : Nat := (z % (Q0 : Int)).toNat
  let r1 : Nat := (z % (Q1 : Int)).toNat
  have hr0_lt : r0 < Q0 := by
    have h1 := Int.emod_lt_of_pos z (by decide : (0 : Int) < (Q0 : Int))
    have h2 := Int.emod_nonneg z (by decide : (Q0 : Int) ≠ 0)
    omega
  have hr1_lt : r1 < Q1 := by
    have h1 := Int.emod_lt_of_pos z (by decide : (0 : Int) < (Q1 : Int))
    have h2 := Int.emod_nonneg z (by decide : (Q1 : Int) ≠ 0)
    omega
  { shares := [(r0, r1), (0, 0), (0, 0)]
    len_eq := rfl
    lt_q0 := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact hr0_lt
      · exact q0_pos
      · exact q0_pos
    lt_q1 := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact hr1_lt
      · exact q1_pos
      · exact q1_pos
    sum_q0 := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have : (r0 : Int) = z % (Q0 : Int) := Int.toNat_of_nonneg (Int.emod_nonneg z (by decide))
      rw [this, Int.emod_emod]
    sum_q1 := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have : (r1 : Int) = z % (Q1 : Int) := Int.toNat_of_nonneg (Int.emod_nonneg z (by decide))
      rw [this, Int.emod_emod] }

/-- Masked gap opened on the wire at index `m < 127`: `c_m = ((Y_m - THETA) + R_m) mod Q1`. -/
@[expose] def maskedGapValue (shares : List (Nat × Nat)) (mask : Fin Q1) : Nat :=
  let Y := sumSinglePrime shares
  let Y' := (Y + Q1 - THETA) % Q1
  (Y' + mask.val) % Q1

/-- Masked terminal sum opened on the wire: `c_k = ((Y_k + THETA) + R_k) mod Q1`. -/
@[expose] def maskedTermValue (shares : List (Nat × Nat)) (mask : Fin Q1) : Nat :=
  let Y := sumSinglePrime shares
  let Ypos := (Y + THETA) % Q1
  (Ypos + mask.val) % Q1

/-- **3-Party Masked 48-Order Zero-Leak Clearing Step**:
1. Masks all 127 gap shares by `gapMasks`, computes 127 sign bits via `inSignInterval`,
   and sums them to obtain `p*`.
2. At `p*`, masks the 4 (or 5 if `reserve`) terminal shares by `termMasks`, unmasks mod `Q1`,
   extracts exact integers via `riesel61Extract`, and computes the clamped `ZeroLeakOutcome`. -/
@[expose] def clear48OrdersMasked (orders : List FlowOrderSpec) (ladder : FlowLadder)
    (reserve : Bool)
    (gapNoise : Fin GAP_COUNT → Int)
    (gapProj : (m : Fin GAP_COUNT) → TrioCrtProjection (gapAt orders m.val) (gapNoise m))
    (gapMasks : Fin GAP_COUNT → Fin Q1)
    (termNoise : Fin 5 → Int)
    (dProj : (t : Nat) → TrioCrtProjection (buyDemandAt orders t : Int) (termNoise ⟨0, by decide⟩))
    (sProj : (t : Nat) → TrioCrtProjection (sellSupplyAt orders t : Int) (termNoise ⟨1, by decide⟩))
    (dpProj : (t : Nat) → TrioCrtProjection (buyDemandAt orders (t + 1) : Int) (termNoise ⟨2, by decide⟩))
    (spProj : (t : Nat) → TrioCrtProjection (sellSupplyAt orders (t - 1) : Int) (termNoise ⟨3, by decide⟩))
    (feeProj : TrioCrtProjection (buyDemandAt orders 0 : Int) (termNoise ⟨4, by decide⟩))
    (termMasks : Fin 5 → Fin Q1) : ZeroLeakOutcome :=
  -- Phase 1: 127 parallel masked cyclic-interval sign tests + popcount
  let signs := (List.finRange GAP_COUNT).map fun m =>
    let c := maskedGapValue (gapProj m).shares (gapMasks m)
    inSignInterval c (gapMasks m).val
  let tick := popcount signs
  -- Phase 2: mask, unmask mod Q1, and Riesel-61 extract the 4 (or 5) terminal sums at `tick`
  let extract (shares : List (Nat × Nat)) (mask : Fin Q1) : Nat :=
    let c := maskedTermValue shares mask
    let yPos := subQ1 c mask.val
    riesel61Extract yPos
  let dAt := extract (dProj tick).shares (termMasks ⟨0, by decide⟩)
  let sAt := extract (sProj tick).shares (termMasks ⟨1, by decide⟩)
  let dPast := if tick = FLOW_TICKS - 1 then 0 else extract (dpProj tick).shares (termMasks ⟨2, by decide⟩)
  let sPast := if tick = 0 then 0 else extract (spProj tick).shares (termMasks ⟨3, by decide⟩)
  let feeLots := if reserve then some (extract feeProj.shares (termMasks ⟨4, by decide⟩)) else none
  clampedOutcomeFromTerminals ladder tick reserve dAt sAt dPast sPast feeLots

private theorem subQ1_addQ1_cancel (y r : Nat) (hy : y < Q1) (hr : r < Q1) :
    subQ1 ((y + r) % Q1) r = y := by
  unfold subQ1
  rw [Nat.mod_mod, Nat.mod_eq_of_lt hr]
  by_cases h : y + r < Q1
  · rw [Nat.mod_eq_of_lt h, show y + r + Q1 - r = y + Q1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  · have hmod : (y + r) % Q1 = y + r - Q1 := by
      have hs : y + r = (y + r - Q1) + Q1 := by omega
      conv => lhs; rw [hs]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show y + r - Q1 + Q1 - r = y by omega, Nat.mod_eq_of_lt hy]

private theorem finRange_map_eq_range_map {α : Type} (n : Nat) (f : Nat → α) :
    (List.finRange n).map (fun i => f i.val) = (List.range n).map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

private theorem clampedOutcomeFromTerminals_tick (l : FlowLadder) (tick : Nat) (res : Bool)
    (d s dp sp : Nat) (fl : Option Nat) :
    (clampedOutcomeFromTerminals l tick res d s dp sp fl).tick = tick := by
  unfold clampedOutcomeFromTerminals; dsimp only; split <;> split <;> rfl

private theorem clampedOutcomeFromTerminals_matchedLots (l : FlowLadder) (tick : Nat) (res : Bool)
    (d s dp sp : Nat) (fl : Option Nat) :
    (clampedOutcomeFromTerminals l tick res d s dp sp fl).matchedLots = min d s := by
  unfold clampedOutcomeFromTerminals; dsimp only
  by_cases hbl : s ≤ d
  · simp only [hbl, decide_true, ↓reduceIte]
    by_cases hs0 : s = 0 <;> simp only [hs0, ↓reduceIte, Nat.min_def] <;> split <;> omega
  · simp only [hbl, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hd0 : d = 0 <;> simp only [hd0, ↓reduceIte, Nat.min_def] <;> split <;> omega

private theorem clampedOutcomeFromTerminals_candidates_mem
    (l : FlowLadder) (p : Nat) (res : Bool) (d s dp sp : Nat) (fl : Option Nat)
    (cand : ZeroLeakCandidate)
    (hmem : cand ∈ (clampedOutcomeFromTerminals l p res d s dp sp fl).candidates) :
    cand.clear.wellFormed = true ∧ cand.clear.tick = p ∧
    ((min d s = 0 ∧ cand.clear.kBuy = 0 ∧ cand.clear.kSell = 0 ∧
        cand.boughtGrains = 0 ∧ cand.soldGrains = 0) ∨
      (cand.boughtGrains = GRAINS * dp + cand.clear.kBuy * (d - dp) ∧
       cand.soldGrains = GRAINS * sp + cand.clear.kSell * (s - sp))) := by
  have hmk : ∀ kb ks c, FlowClear.mk? l p kb ks = some c →
      c.wellFormed = true ∧ c.tick = p ∧ c.kBuy = kb ∧ c.kSell = ks := by
    intro kb ks c h
    unfold FlowClear.mk? at h
    cases hp : l.price? p with
    | none => rw [hp] at h; cases h
    | some pr =>
      rw [hp] at h; dsimp only at h
      split at h
      · rename_i hwf; injection h with hc; subst hc; exact ⟨hwf, rfl, rfl, rfl⟩
      · cases h
  have hcand : ∀ kb ks, cand ∈ ((FlowClear.mk? l p kb ks).map fun c =>
      ZeroLeakCandidate.mk c (GRAINS * dp + kb * (d - dp)) (GRAINS * sp + ks * (s - sp))).toList →
      cand.clear.wellFormed = true ∧ cand.clear.tick = p ∧
      cand.boughtGrains = GRAINS * dp + cand.clear.kBuy * (d - dp) ∧
      cand.soldGrains = GRAINS * sp + cand.clear.kSell * (s - sp) := by
    intro kb ks hc
    cases hmc : FlowClear.mk? l p kb ks with
    | none => rw [hmc] at hc; cases hc
    | some c =>
      rw [hmc] at hc
      simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hc
      subst hc
      obtain ⟨hwf, hct, hkb, hks⟩ := hmk kb ks c hmc
      exact ⟨hwf, hct, by rw [hkb], by rw [hks]⟩
  unfold clampedOutcomeFromTerminals at hmem
  dsimp only at hmem
  have hite : ∀ (P : Prop) [Decidable P] (xs : List ZeroLeakCandidate),
      cand ∈ (if P then xs else []) → cand ∈ xs := by
    intro P _ xs h
    by_cases hP : P
    · simpa [hP] using h
    · simp [hP] at h
  by_cases hle : s ≤ d
  · simp only [hle, decide_true, ↓reduceIte] at hmem
    by_cases hs0 : s = 0
    · simp only [hs0, ↓reduceIte] at hmem
      have hmin0 : min d s = 0 := by rw [Nat.min_eq_right hle, hs0]
      by_cases hres : res
      · simp only [hres, ↓reduceIte] at hmem
        cases hmc : FlowClear.mk? l p 0 0 with
        | none => rw [hmc] at hmem; cases hmem
        | some c =>
          rw [hmc] at hmem
          simp only [List.mem_singleton] at hmem
          subst hmem
          obtain ⟨hwf, hct, hkb, hks⟩ := hmk 0 0 c hmc
          exact ⟨hwf, hct, Or.inl ⟨hmin0, hkb, hks, rfl, rfl⟩⟩
      · simp only [hres, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hmem
    · simp only [hs0, ↓reduceIte, List.mem_append] at hmem
      rcases hmem with h0 | h1
      · obtain ⟨hwf, hct, hbg, hsg⟩ := hcand _ _ h0
        exact ⟨hwf, hct, Or.inr ⟨hbg, hsg⟩⟩
      · obtain ⟨hwf, hct, hbg, hsg⟩ := hcand _ _ (hite _ _ h1)
        exact ⟨hwf, hct, Or.inr ⟨hbg, hsg⟩⟩
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte] at hmem
    by_cases hd0 : d = 0
    · simp only [hd0, ↓reduceIte] at hmem
      have hmin0 : min d s = 0 := by rw [Nat.min_eq_left (by omega), hd0]
      by_cases hres : res
      · simp only [hres, ↓reduceIte] at hmem
        cases hmc : FlowClear.mk? l p 0 0 with
        | none => rw [hmc] at hmem; cases hmem
        | some c =>
          rw [hmc] at hmem
          simp only [List.mem_singleton] at hmem
          subst hmem
          obtain ⟨hwf, hct, hkb, hks⟩ := hmk 0 0 c hmc
          exact ⟨hwf, hct, Or.inl ⟨hmin0, hkb, hks, rfl, rfl⟩⟩
      · simp only [hres, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hmem
    · simp only [hd0, ↓reduceIte, List.mem_append] at hmem
      rcases hmem with h0 | h1
      · obtain ⟨hwf, hct, hbg, hsg⟩ := hcand _ _ h0
        exact ⟨hwf, hct, Or.inr ⟨hbg, hsg⟩⟩
      · obtain ⟨hwf, hct, hbg, hsg⟩ := hcand _ _ (hite _ _ h1)
        exact ⟨hwf, hct, Or.inr ⟨hbg, hsg⟩⟩

private theorem flowLadder_price_valid (ladder : FlowLadder) (hLadder : ValidFlowLadder ladder)
    (t : Nat) (ht : t < FLOW_TICKS) :
    ∃ pr, ladder.price? t = some pr ∧ 0 < pr ∧ pr < 2 ^ 64 := by
  have hpr_pos : 0 < ladder.base + ladder.step * t :=
    Nat.lt_of_lt_of_le hLadder.1 (Nat.le_add_right _ _)
  have hmul : ladder.step * t ≤ ladder.step * (FLOW_TICKS - 1) :=
    Nat.mul_le_mul_left ladder.step (by unfold FLOW_TICKS at *; omega)
  have hpr_lt : ladder.base + ladder.step * t < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hmul ladder.base) hLadder.2.2.2
  refine ⟨ladder.base + ladder.step * t, ?_, hpr_pos, hpr_lt⟩
  unfold FlowLadder.price?
  have hne : ladder.base + ladder.step * t ≠ 0 := Nat.ne_of_gt hpr_pos
  have hsne : ladder.size ≠ 0 := Nat.ne_of_gt hLadder.2.1
  have hslt : ladder.size < 2 ^ 64 := hLadder.2.2.1
  simp only [decide_eq_true ht, decide_eq_true hne, decide_eq_true hpr_lt,
    decide_eq_true hsne, decide_eq_true hslt, Bool.and_self, ↓reduceIte]

private theorem referenceFlowClearing_candidates_spec
    (orders : List FlowOrderSpec) (ladder : FlowLadder) (reserve : Bool)
    (hTicks : ∀ o ∈ orders, o.limitTick < FLOW_TICKS)
    (cand : ZeroLeakCandidate)
    (hmem : cand ∈ (referenceFlowClearing orders ladder reserve).candidates) :
    cand.clear.wellFormed = true ∧
    cand.clear.tick = walrasianClearingTick orders ∧
    cand.boughtGrains = flowClearBought orders cand.clear ∧
    cand.soldGrains = flowClearSold orders cand.clear := by
  have hOpt := walrasianClearingTick_optimal orders hTicks
  let p := walrasianClearingTick orders
  have hdp_eq : (if p = FLOW_TICKS - 1 then 0 else buyDemandAt orders (p + 1)) =
      buyDemandAt orders (p + 1) := by
    split
    · next htop =>
      have : p + 1 = FLOW_TICKS := by unfold FLOW_TICKS at *; omega
      rw [this, buyDemandAt_top_zero orders hTicks]
    · rfl
  obtain ⟨hwf, hct, hcases⟩ :=
    clampedOutcomeFromTerminals_candidates_mem ladder p reserve
      (buyDemandAt orders p) (sellSupplyAt orders p)
      (if p = FLOW_TICKS - 1 then 0 else buyDemandAt orders (p + 1))
      (if p = 0 then 0 else sellSupplyAt orders (p - 1))
      (if reserve then some (buyDemandAt orders 0) else none) cand hmem
  refine ⟨hwf, hct, ?_, ?_⟩
  · rcases hcases with ⟨hmin0, hkb, _, hbg, _⟩ | ⟨hbg, _⟩
    · have hmin_or : buyDemandAt orders p = 0 ∨ sellSupplyAt orders p = 0 := by
        rcases Nat.le_total (buyDemandAt orders p) (sellSupplyAt orders p) with hle' | hle'
        · rw [Nat.min_eq_left hle'] at hmin0; exact Or.inl hmin0
        · rw [Nat.min_eq_right hle'] at hmin0; exact Or.inr hmin0
      have hd_past_zero : buyDemandAt orders (p + 1) = 0 := by
        rcases hmin_or with hd0 | hs0
        · exact Nat.eq_zero_of_le_zero (hd0 ▸ buyDemandAt_anti orders (Nat.le_succ p))
        · have hgp : gapAt orders p ≤ 0 := hOpt.2.1
          unfold gapAt at hgp
          rw [hs0] at hgp
          omega
      unfold flowClearBought; rw [hct, hkb, hd_past_zero, hbg]; simp
    · unfold flowClearBought; rw [hct, ← hdp_eq]; exact hbg
  · rcases hcases with ⟨hmin0, _, hks, _, hsg⟩ | ⟨_, hsg⟩
    · have hmin_or : buyDemandAt orders p = 0 ∨ sellSupplyAt orders p = 0 := by
        rcases Nat.le_total (buyDemandAt orders p) (sellSupplyAt orders p) with hle' | hle'
        · rw [Nat.min_eq_left hle'] at hmin0; exact Or.inl hmin0
        · rw [Nat.min_eq_right hle'] at hmin0; exact Or.inr hmin0
      have hs_past_zero : (if p = 0 then 0 else sellSupplyAt orders (p - 1)) = 0 := by
        rcases hmin_or with hd0 | hs0
        · by_cases hp0 : p = 0
          · simp [hp0]
          · have hprev := (hOpt.2.2.1 (p - 1) (by unfold GAP_COUNT FLOW_TICKS at *; omega)).mpr (by omega)
            unfold gapAt at hprev
            have hp1 : p - 1 + 1 = p := by omega
            rw [hp1, hd0] at hprev
            simp [hp0]; omega
        · have hsle : (if p = 0 then 0 else sellSupplyAt orders (p - 1)) ≤ sellSupplyAt orders p := by
            split
            · exact Nat.zero_le _
            · exact sellSupplyAt_mono orders (Nat.sub_le p 1)
          omega
      unfold flowClearSold; rw [hct, hks, hs_past_zero, hsg]; simp
    · unfold flowClearSold; rw [hct]; exact hsg

/-- **48-Order Masked Zero-Leak Clearing Soundness**:
On any valid batch of `n ≤ 48` orders, any valid `FlowLadder`, any `< Q1` masks, and any
Hint-MLWE noise `|e| < 2^80`, the 3-party masked clearing step recovers:
1. the exact volume-maximizing Walrasian clearing tick `p*`,
2. exact `matchedLots = min (buyDemandAt orders p*) (sellSupplyAt orders p*)`,
3. `verifySearchBits p* (tickSearchBits p*) = true`,
4. well-formed `FlowClear` candidates with exact grain allocations matching `flowClearBought` /
   `flowClearSold`, and
5. exact equality with cleartext `referenceFlowClearing`. -/
theorem clear48Orders_matches_walrasian
    (orders : List FlowOrderSpec) (ladder : FlowLadder) (reserve : Bool)
    (hBatch : ValidOrderBatch48 orders) (hLadder : ValidFlowLadder ladder)
    (gapNoise : Fin GAP_COUNT → Int) (hGapNoise : ∀ m, (gapNoise m).natAbs < 2 ^ 80)
    (gapProj : (m : Fin GAP_COUNT) → TrioCrtProjection (gapAt orders m.val) (gapNoise m))
    (gapMasks : Fin GAP_COUNT → Fin Q1)
    (termNoise : Fin 5 → Int) (hTermNoise : ∀ k, (termNoise k).natAbs < 2 ^ 80)
    (dProj : (t : Nat) → TrioCrtProjection (buyDemandAt orders t : Int) (termNoise ⟨0, by decide⟩))
    (sProj : (t : Nat) → TrioCrtProjection (sellSupplyAt orders t : Int) (termNoise ⟨1, by decide⟩))
    (dpProj : (t : Nat) → TrioCrtProjection (buyDemandAt orders (t + 1) : Int) (termNoise ⟨2, by decide⟩))
    (spProj : (t : Nat) → TrioCrtProjection (sellSupplyAt orders (t - 1) : Int) (termNoise ⟨3, by decide⟩))
    (feeProj : TrioCrtProjection (buyDemandAt orders 0 : Int) (termNoise ⟨4, by decide⟩))
    (termMasks : Fin 5 → Fin Q1) :
    let out := clear48OrdersMasked orders ladder reserve gapNoise gapProj gapMasks
      termNoise dProj sProj dpProj spProj feeProj termMasks
    out = referenceFlowClearing orders ladder reserve ∧
    out.tick = walrasianClearingTick orders ∧
    out.matchedLots = min (buyDemandAt orders out.tick) (sellSupplyAt orders out.tick) ∧
    verifySearchBits out.tick (tickSearchBits out.tick) = true ∧
    (∃ pr, ladder.price? out.tick = some pr ∧ 0 < pr ∧ pr < 2 ^ 64) ∧
    (∀ cand ∈ out.candidates,
      cand.clear.wellFormed = true ∧
      cand.clear.tick = out.tick ∧
      cand.boughtGrains = flowClearBought orders cand.clear ∧
      cand.soldGrains = flowClearSold orders cand.clear) := by
  intro out
  have hLen := hBatch.1
  have hTicks : ∀ o ∈ orders, o.limitTick < FLOW_TICKS := fun o ho => (hBatch.2 o ho).1
  have hLots : ∀ o ∈ orders, o.lotQty ≤ MAX_ORDER_LOTS := fun o ho => (hBatch.2 o ho).2
  have hBoundD : ∀ t, buyDemandAt orders t ≤ MAX_BATCH_LOTS := fun t =>
    Nat.le_trans (buyDemandAt_le_bound orders t hLots) (Nat.mul_le_mul_right _ hLen)
  have hBoundS : ∀ t, sellSupplyAt orders t ≤ MAX_BATCH_LOTS := fun t =>
    Nat.le_trans (sellSupplyAt_le_bound orders t hLots) (Nat.mul_le_mul_right _ hLen)
  have hBoundGap : ∀ m, (gapAt orders m).natAbs ≤ MAX_BATCH_LOTS := fun m => by
    unfold gapAt
    have hd := hBoundD (m + 1)
    have hs := hBoundS m
    omega
  -- Phase 1 sign bits match exact cleartext signs for every `m < 127`
  have hSigns :
      ((List.finRange GAP_COUNT).map fun m =>
        inSignInterval (maskedGapValue (gapProj m).shares (gapMasks m)) (gapMasks m).val) =
      ((List.range GAP_COUNT).map fun m => decide (0 < gapAt orders m)) := by
    have hpoint : ∀ m : Fin GAP_COUNT,
        inSignInterval (maskedGapValue (gapProj m).shares (gapMasks m)) (gapMasks m).val =
          decide (0 < gapAt orders m.val) := fun m => by
      let p := gapProj m
      unfold maskedGapValue
      exact inSignInterval_exact_48_orders (gapAt orders m.val) (gapNoise m) p.shares
        (gapMasks m).val p.lt_q0 p.lt_q1 (by rw [p.len_eq]; decide)
        (hBoundGap m.val) (hGapNoise m) (gapMasks m).isLt p.sum_q0 p.sum_q1
    calc ((List.finRange GAP_COUNT).map fun m =>
            inSignInterval (maskedGapValue (gapProj m).shares (gapMasks m)) (gapMasks m).val)
        = (List.finRange GAP_COUNT).map (fun m => decide (0 < gapAt orders m.val)) :=
            List.map_congr_left fun m _ => hpoint m
      _ = (List.range GAP_COUNT).map (fun m => decide (0 < gapAt orders m)) :=
            finRange_map_eq_range_map GAP_COUNT (fun m => decide (0 < gapAt orders m))
  have hTick : popcount ((List.finRange GAP_COUNT).map fun m =>
      inSignInterval (maskedGapValue (gapProj m).shares (gapMasks m)) (gapMasks m).val) =
      walrasianClearingTick orders := by
    unfold walrasianClearingTick; rw [hSigns]
  -- Phase 2 Riesel-61 extraction helper
  have hExt : ∀ (v : Nat) (e : Int) (p : TrioCrtProjection (v : Int) e) (mask : Fin Q1),
      v ≤ MAX_BATCH_LOTS → e.natAbs < 2 ^ 80 →
      riesel61Extract (subQ1 (maskedTermValue p.shares mask) mask.val) = v := by
    intro v e p mask hv he
    unfold maskedTermValue
    rw [subQ1_addQ1_cancel _ _ (Nat.mod_lt _ q1_pos) mask.isLt]
    exact (riesel61Extract_exact_48_orders v e p.shares p.lt_q0 p.lt_q1
      (by rw [p.len_eq]; decide) hv he p.sum_q0 p.sum_q1).2
  have hOutEq : out = referenceFlowClearing orders ladder reserve := by
    unfold out clear48OrdersMasked referenceFlowClearing
    dsimp only
    rw [hTick]
    let p := walrasianClearingTick orders
    rw [hExt _ _ (dProj p) _ (hBoundD p) (hTermNoise ⟨0, by decide⟩),
        hExt _ _ (sProj p) _ (hBoundS p) (hTermNoise ⟨1, by decide⟩),
        hExt _ _ (dpProj p) _ (hBoundD (p + 1)) (hTermNoise ⟨2, by decide⟩),
        hExt _ _ (spProj p) _ (hBoundS (p - 1)) (hTermNoise ⟨3, by decide⟩),
        hExt _ _ feeProj _ (hBoundD 0) (hTermNoise ⟨4, by decide⟩)]
  have hOpt := walrasianClearingTick_optimal orders hTicks
  have hpLt : walrasianClearingTick orders < FLOW_TICKS := hOpt.1
  have htick_eq : out.tick = walrasianClearingTick orders := by
    rw [hOutEq]; exact clampedOutcomeFromTerminals_tick _ _ _ _ _ _ _ _
  refine ⟨hOutEq, htick_eq, ?_, ?_, ?_, ?_⟩
  · rw [htick_eq, hOutEq]
    exact clampedOutcomeFromTerminals_matchedLots _ _ _ _ _ _ _ _
  · rw [htick_eq]
    unfold verifySearchBits
    simp [hpLt]
  · rw [htick_eq]
    exact flowLadder_price_valid ladder hLadder _ hpLt
  · intro cand hmem
    rw [hOutEq] at hmem
    rw [htick_eq]
    exact referenceFlowClearing_candidates_spec orders ladder reserve hTicks cand hmem

/-! ### Off-Tick Whale-Wall Zero-Leak Bijection -/

/-- Explicit constructive mask bijection mapping any 127-gap mask vector `R` for `bookA` to the
unique mask vector `R'` for `bookB` that makes ALL 127 opened masked gaps identical regardless
of arbitrarily large off-tick whale orders. -/
@[expose] def retargetGapMasks
    (sharesA sharesB : Fin GAP_COUNT → List (Nat × Nat))
    (R : Fin GAP_COUNT → Fin Q1) : Fin GAP_COUNT → Fin Q1 := fun m =>
  let yA := (sumSinglePrime (sharesA m) + Q1 - THETA) % Q1
  let yB := (sumSinglePrime (sharesB m) + Q1 - THETA) % Q1
  ⟨subQ1 ((yA + (R m).val) % Q1) yB, Nat.mod_lt _ q1_pos⟩

/-- **Zero-Leak Masked-Gap Bijection Across Books With Arbitrary Off-Tick Whale Walls**:
Given ANY two 48-order books `bookA, bookB` with identical clearing tick `p*` and terminal sums
at `p*`:
1. `retargetGapMasks sharesA sharesB` is a **two-sided bijection** on `Fin 127 → Fin Q1`
   with explicit inverse `retargetGapMasks sharesB sharesA`,
2. EVERY ONE of the 127 opened masked gaps `c_m = (Y'_m + R_m) mod Q1` is **bit-for-bit identical**
   between `bookA` (under `R`) and `bookB` (under `R' = retargetGapMasks sharesA sharesB R`),
3. Both books produce identical `referenceFlowClearing` outcomes. -/
theorem trio_masked_gaps_zero_leak_bijection
    (bookA bookB : List FlowOrderSpec) (ladder : FlowLadder) (reserve : Bool)
    (sharesA sharesB : Fin GAP_COUNT → List (Nat × Nat))
    (hSameTick : walrasianClearingTick bookA = walrasianClearingTick bookB)
    (hSameD : buyDemandAt bookA (walrasianClearingTick bookA) =
              buyDemandAt bookB (walrasianClearingTick bookB))
    (hSameS : sellSupplyAt bookA (walrasianClearingTick bookA) =
              sellSupplyAt bookB (walrasianClearingTick bookB))
    (hSameDp : buyDemandAt bookA (walrasianClearingTick bookA + 1) =
               buyDemandAt bookB (walrasianClearingTick bookB + 1))
    (hSameSp : sellSupplyAt bookA (walrasianClearingTick bookA - 1) =
               sellSupplyAt bookB (walrasianClearingTick bookB - 1))
    (hSameFee : reserve = true → buyDemandAt bookA 0 = buyDemandAt bookB 0) :
    (∀ R : Fin GAP_COUNT → Fin Q1,
      retargetGapMasks sharesB sharesA (retargetGapMasks sharesA sharesB R) = R) ∧
    (∀ R : Fin GAP_COUNT → Fin Q1, ∀ m : Fin GAP_COUNT,
      maskedGapValue (sharesB m) (retargetGapMasks sharesA sharesB R m) =
        maskedGapValue (sharesA m) (R m)) ∧
    referenceFlowClearing bookA ladder reserve = referenceFlowClearing bookB ladder reserve := by
  have hadd_sub : ∀ (a b : Nat), a < Q1 → b < Q1 → (b + subQ1 a b) % Q1 = a := by
    intro a b ha hb
    unfold subQ1
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hre : b + (a + Q1 - b) = a + Q1 := by omega
    rw [hre, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  refine ⟨?_, ?_, ?_⟩
  · intro R
    funext m
    apply Fin.ext
    unfold retargetGapMasks
    dsimp only
    have hyA : (sumSinglePrime (sharesA m) + Q1 - THETA) % Q1 < Q1 := Nat.mod_lt _ q1_pos
    have hyB : (sumSinglePrime (sharesB m) + Q1 - THETA) % Q1 < Q1 := Nat.mod_lt _ q1_pos
    have hcA : ((sumSinglePrime (sharesA m) + Q1 - THETA) % Q1 + (R m).val) % Q1 < Q1 :=
      Nat.mod_lt _ q1_pos
    rw [hadd_sub _ _ hcA hyB]
    rw [Nat.add_comm ((sumSinglePrime (sharesA m) + Q1 - THETA) % Q1) (R m).val]
    exact subQ1_addQ1_cancel (R m).val _ (R m).isLt hyA
  · intro R m
    unfold maskedGapValue retargetGapMasks
    dsimp only
    exact hadd_sub _ _ (Nat.mod_lt _ q1_pos) (Nat.mod_lt _ q1_pos)
  · unfold referenceFlowClearing
    dsimp only
    rw [hSameTick] at hSameD hSameS hSameDp hSameSp ⊢
    rw [hSameD, hSameS, hSameDp, hSameSp]
    cases reserve
    · rfl
    · simp only [↓reduceIte, hSameFee rfl]

/-! ### The Whole Opened Transcript: 127 Masked Gaps and 4 (or 5) Masked Terminals

`trio_masked_gaps_zero_leak_bijection` retargets masks between two arbitrary share families; it
does not tie them to the books. Here the shares are the books' own Hint-MLWE projections (with
independent noise on each side), and the transcript is everything the masked step opens: the 127
masked gaps and, at the tick Phase 1 found, every masked terminal sum. -/

/-- Unmasked base of the opened gap `c_m = (Y_m - THETA + R_m) mod Q1`. -/
@[expose] def gapOpenBase (shares : List (Nat × Nat)) : Nat :=
  (sumSinglePrime shares + Q1 - THETA) % Q1

/-- Unmasked base of the opened terminal `c_k = (Y_k + THETA + R_k) mod Q1`. -/
@[expose] def termOpenBase (shares : List (Nat × Nat)) : Nat :=
  (sumSinglePrime shares + THETA) % Q1

/-- The unique mask `R'` that opens to the same value over base `yB` as `R` does over base `yA`. -/
@[expose] def retargetMask (yA yB : Nat) (r : Fin Q1) : Fin Q1 :=
  ⟨subQ1 ((yA + r.val) % Q1) yB, Nat.mod_lt _ q1_pos⟩

private theorem add_subQ1_cancel (a b : Nat) (ha : a < Q1) (hb : b < Q1) :
    (b + subQ1 a b) % Q1 = a := by
  unfold subQ1
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hre : b + (a + Q1 - b) = a + Q1 := by omega
  rw [hre, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

theorem retargetMask_opens_equal (yA yB : Nat) (hB : yB < Q1) (r : Fin Q1) :
    (yB + (retargetMask yA yB r).val) % Q1 = (yA + r.val) % Q1 :=
  add_subQ1_cancel _ _ (Nat.mod_lt _ q1_pos) hB

theorem retargetMask_inverse (yA yB : Nat) (hA : yA < Q1) (hB : yB < Q1) (r : Fin Q1) :
    retargetMask yB yA (retargetMask yA yB r) = r := by
  apply Fin.ext
  change subQ1 ((yB + subQ1 ((yA + r.val) % Q1) yB) % Q1) yA = r.val
  rw [add_subQ1_cancel _ _ (Nat.mod_lt _ q1_pos) hB, Nat.add_comm yA r.val]
  exact subQ1_addQ1_cancel r.val yA r.isLt hA

/-- Bases of the five terminal openings `D(p*), S(p*), D(p*+1), S(p*-1)` and the fee sum `D(0)`. -/
@[expose] def termBases (dP sP dpP spP feeP : List (Nat × Nat)) : Fin 5 → Nat := fun k =>
  termOpenBase (match k.val with
    | 0 => dP
    | 1 => sP
    | 2 => dpP
    | 3 => spP
    | _ => feeP)

@[expose] def retargetTermMasks (basesA basesB : Fin 5 → Nat) (T : Fin 5 → Fin Q1) : Fin 5 → Fin Q1 :=
  fun k => retargetMask (basesA k) (basesB k) (T k)

/-- Everything the masked clearing step opens on the wire, in `flow_zero_leak::ZeroLeakTranscript`
order: the 127 masked gaps, then all 4 (or 5 with `reserve`) masked terminal sums at the tick
Phase 1 found. -/
@[expose] def clear48OpenedValues (orders : List FlowOrderSpec) (reserve : Bool)
    (gapNoise : Fin GAP_COUNT → Int)
    (gapProj : (m : Fin GAP_COUNT) → TrioCrtProjection (gapAt orders m.val) (gapNoise m))
    (gapMasks : Fin GAP_COUNT → Fin Q1)
    (termNoise : Fin 5 → Int)
    (dProj : (t : Nat) → TrioCrtProjection (buyDemandAt orders t : Int) (termNoise ⟨0, by decide⟩))
    (sProj : (t : Nat) → TrioCrtProjection (sellSupplyAt orders t : Int) (termNoise ⟨1, by decide⟩))
    (dpProj : (t : Nat) → TrioCrtProjection (buyDemandAt orders (t + 1) : Int) (termNoise ⟨2, by decide⟩))
    (spProj : (t : Nat) → TrioCrtProjection (sellSupplyAt orders (t - 1) : Int) (termNoise ⟨3, by decide⟩))
    (feeProj : TrioCrtProjection (buyDemandAt orders 0 : Int) (termNoise ⟨4, by decide⟩))
    (termMasks : Fin 5 → Fin Q1) : List Nat × List Nat :=
  let tick := popcount ((List.finRange GAP_COUNT).map fun m =>
    inSignInterval (maskedGapValue (gapProj m).shares (gapMasks m)) (gapMasks m).val)
  ((List.finRange GAP_COUNT).map fun m => maskedGapValue (gapProj m).shares (gapMasks m),
   [maskedTermValue (dProj tick).shares (termMasks ⟨0, by decide⟩),
    maskedTermValue (sProj tick).shares (termMasks ⟨1, by decide⟩),
    maskedTermValue (dpProj tick).shares (termMasks ⟨2, by decide⟩),
    maskedTermValue (spProj tick).shares (termMasks ⟨3, by decide⟩)] ++
   (if reserve then [maskedTermValue feeProj.shares (termMasks ⟨4, by decide⟩)] else []))

/-- Phase 1 of the masked step finds the Walrasian tick under every mask and every admissible noise. -/
theorem clear48_phase1_tick (orders : List FlowOrderSpec) (hBatch : ValidOrderBatch48 orders)
    (gapNoise : Fin GAP_COUNT → Int) (hGapNoise : ∀ m, (gapNoise m).natAbs < 2 ^ 80)
    (gapProj : (m : Fin GAP_COUNT) → TrioCrtProjection (gapAt orders m.val) (gapNoise m))
    (gapMasks : Fin GAP_COUNT → Fin Q1) :
    popcount ((List.finRange GAP_COUNT).map fun m =>
      inSignInterval (maskedGapValue (gapProj m).shares (gapMasks m)) (gapMasks m).val) =
      walrasianClearingTick orders := by
  have hLots : ∀ o ∈ orders, o.lotQty ≤ MAX_ORDER_LOTS := fun o ho => (hBatch.2 o ho).2
  have hBoundGap : ∀ m, (gapAt orders m).natAbs ≤ MAX_BATCH_LOTS := fun m => by
    unfold gapAt
    have hd : buyDemandAt orders (m + 1) ≤ MAX_BATCH_LOTS :=
      Nat.le_trans (buyDemandAt_le_bound orders (m + 1) hLots) (Nat.mul_le_mul_right _ hBatch.1)
    have hs : sellSupplyAt orders m ≤ MAX_BATCH_LOTS :=
      Nat.le_trans (sellSupplyAt_le_bound orders m hLots) (Nat.mul_le_mul_right _ hBatch.1)
    omega
  have hpoint : ∀ m : Fin GAP_COUNT,
      inSignInterval (maskedGapValue (gapProj m).shares (gapMasks m)) (gapMasks m).val =
        decide (0 < gapAt orders m.val) := fun m => by
    let p := gapProj m
    unfold maskedGapValue
    exact inSignInterval_exact_48_orders (gapAt orders m.val) (gapNoise m) p.shares
      (gapMasks m).val p.lt_q0 p.lt_q1 (by rw [p.len_eq]; decide)
      (hBoundGap m.val) (hGapNoise m) (gapMasks m).isLt p.sum_q0 p.sum_q1
  unfold walrasianClearingTick
  rw [List.map_congr_left fun m _ => hpoint m]
  exact congrArg popcount (finRange_map_eq_range_map GAP_COUNT (fun m => decide (0 < gapAt orders m)))

/-- **Zero-Leak Transcript Bijection for the Whole Masked Step**:
take ANY two valid 48-order books with the same clearing tick `p*` and the same terminal sums at
`p*` (their off-tick orders may differ arbitrarily, e.g. whale walls against tiny decoys), each with
its own Hint-MLWE projections and its own noise below `2^80`. The explicit pair of retargetings
`(retargetGapMasks, retargetTermMasks)` built from the two books' projections is a bijection on
`(Fin 127 → Fin Q1) × (Fin 5 → Fin Q1)` with explicit inverse, and under it book `B` opens exactly
the same 127 masked gaps and the same 4 (or 5) masked terminals as book `A`, and clears to the same
outcome. Since the masks are uniform, the opened transcript and the outcome have the same
distribution for both books: nothing about off-tick orders or decryption noise is opened. -/
theorem trio_masked_transcript_zero_leak_bijection
    (bookA bookB : List FlowOrderSpec) (ladder : FlowLadder) (reserve : Bool)
    (hBatchA : ValidOrderBatch48 bookA) (hBatchB : ValidOrderBatch48 bookB)
    (hLadder : ValidFlowLadder ladder)
    (hSameTick : walrasianClearingTick bookA = walrasianClearingTick bookB)
    (hSameD : buyDemandAt bookA (walrasianClearingTick bookA) =
              buyDemandAt bookB (walrasianClearingTick bookB))
    (hSameS : sellSupplyAt bookA (walrasianClearingTick bookA) =
              sellSupplyAt bookB (walrasianClearingTick bookB))
    (hSameDp : buyDemandAt bookA (walrasianClearingTick bookA + 1) =
               buyDemandAt bookB (walrasianClearingTick bookB + 1))
    (hSameSp : sellSupplyAt bookA (walrasianClearingTick bookA - 1) =
               sellSupplyAt bookB (walrasianClearingTick bookB - 1))
    (hSameFee : reserve = true → buyDemandAt bookA 0 = buyDemandAt bookB 0)
    (gapNoiseA : Fin GAP_COUNT → Int) (hGapNoiseA : ∀ m, (gapNoiseA m).natAbs < 2 ^ 80)
    (gapProjA : (m : Fin GAP_COUNT) → TrioCrtProjection (gapAt bookA m.val) (gapNoiseA m))
    (termNoiseA : Fin 5 → Int) (hTermNoiseA : ∀ k, (termNoiseA k).natAbs < 2 ^ 80)
    (dProjA : (t : Nat) → TrioCrtProjection (buyDemandAt bookA t : Int) (termNoiseA ⟨0, by decide⟩))
    (sProjA : (t : Nat) → TrioCrtProjection (sellSupplyAt bookA t : Int) (termNoiseA ⟨1, by decide⟩))
    (dpProjA : (t : Nat) → TrioCrtProjection (buyDemandAt bookA (t + 1) : Int) (termNoiseA ⟨2, by decide⟩))
    (spProjA : (t : Nat) → TrioCrtProjection (sellSupplyAt bookA (t - 1) : Int) (termNoiseA ⟨3, by decide⟩))
    (feeProjA : TrioCrtProjection (buyDemandAt bookA 0 : Int) (termNoiseA ⟨4, by decide⟩))
    (gapNoiseB : Fin GAP_COUNT → Int) (hGapNoiseB : ∀ m, (gapNoiseB m).natAbs < 2 ^ 80)
    (gapProjB : (m : Fin GAP_COUNT) → TrioCrtProjection (gapAt bookB m.val) (gapNoiseB m))
    (termNoiseB : Fin 5 → Int) (hTermNoiseB : ∀ k, (termNoiseB k).natAbs < 2 ^ 80)
    (dProjB : (t : Nat) → TrioCrtProjection (buyDemandAt bookB t : Int) (termNoiseB ⟨0, by decide⟩))
    (sProjB : (t : Nat) → TrioCrtProjection (sellSupplyAt bookB t : Int) (termNoiseB ⟨1, by decide⟩))
    (dpProjB : (t : Nat) → TrioCrtProjection (buyDemandAt bookB (t + 1) : Int) (termNoiseB ⟨2, by decide⟩))
    (spProjB : (t : Nat) → TrioCrtProjection (sellSupplyAt bookB (t - 1) : Int) (termNoiseB ⟨3, by decide⟩))
    (feeProjB : TrioCrtProjection (buyDemandAt bookB 0 : Int) (termNoiseB ⟨4, by decide⟩)) :
    let t := walrasianClearingTick bookA
    let gA : Fin GAP_COUNT → List (Nat × Nat) := fun m => (gapProjA m).shares
    let gB : Fin GAP_COUNT → List (Nat × Nat) := fun m => (gapProjB m).shares
    let tA := termBases (dProjA t).shares (sProjA t).shares (dpProjA t).shares (spProjA t).shares feeProjA.shares
    let tB := termBases (dProjB t).shares (sProjB t).shares (dpProjB t).shares (spProjB t).shares feeProjB.shares
    (∀ R : Fin GAP_COUNT → Fin Q1, retargetGapMasks gB gA (retargetGapMasks gA gB R) = R) ∧
    (∀ T : Fin 5 → Fin Q1, retargetTermMasks tB tA (retargetTermMasks tA tB T) = T) ∧
    (∀ (R : Fin GAP_COUNT → Fin Q1) (T : Fin 5 → Fin Q1),
      clear48OpenedValues bookB reserve gapNoiseB gapProjB (retargetGapMasks gA gB R)
          termNoiseB dProjB sProjB dpProjB spProjB feeProjB (retargetTermMasks tA tB T) =
        clear48OpenedValues bookA reserve gapNoiseA gapProjA R
          termNoiseA dProjA sProjA dpProjA spProjA feeProjA T ∧
      clear48OrdersMasked bookB ladder reserve gapNoiseB gapProjB (retargetGapMasks gA gB R)
          termNoiseB dProjB sProjB dpProjB spProjB feeProjB (retargetTermMasks tA tB T) =
        clear48OrdersMasked bookA ladder reserve gapNoiseA gapProjA R
          termNoiseA dProjA sProjA dpProjA spProjA feeProjA T) := by
  dsimp only
  obtain ⟨hGapInv, hGapOpen, hRef⟩ := trio_masked_gaps_zero_leak_bijection bookA bookB ladder reserve
    (fun m => (gapProjA m).shares) (fun m => (gapProjB m).shares)
    hSameTick hSameD hSameS hSameDp hSameSp hSameFee
  have hTermOpen : ∀ (sA sB : List (Nat × Nat)) (r : Fin Q1),
      maskedTermValue sB (retargetMask (termOpenBase sA) (termOpenBase sB) r) = maskedTermValue sA r :=
    fun sA sB r => retargetMask_opens_equal _ _ (Nat.mod_lt _ q1_pos) r
  refine ⟨hGapInv, ?_, ?_⟩
  · intro T
    funext k
    exact retargetMask_inverse _ _ (Nat.mod_lt _ q1_pos) (Nat.mod_lt _ q1_pos) (T k)
  · intro R T
    have hTickA := clear48_phase1_tick bookA hBatchA gapNoiseA hGapNoiseA gapProjA R
    have hTickB := clear48_phase1_tick bookB hBatchB gapNoiseB hGapNoiseB gapProjB
      (retargetGapMasks (fun m => (gapProjA m).shares) (fun m => (gapProjB m).shares) R)
    refine ⟨?_, ?_⟩
    · unfold clear48OpenedValues
      dsimp only
      rw [hTickA, hTickB, ← hSameTick]
      refine Prod.ext ?_ ?_
      · exact List.map_congr_left fun m _ => hGapOpen R m
      · simp only [retargetTermMasks, termBases, hTermOpen]
    · have hOutA := (clear48Orders_matches_walrasian bookA ladder reserve hBatchA hLadder
        gapNoiseA hGapNoiseA gapProjA R termNoiseA hTermNoiseA dProjA sProjA dpProjA spProjA
        feeProjA T).1
      have hOutB := (clear48Orders_matches_walrasian bookB ladder reserve hBatchB hLadder
        gapNoiseB hGapNoiseB gapProjB
        (retargetGapMasks (fun m => (gapProjA m).shares) (fun m => (gapProjB m).shares) R)
        termNoiseB hTermNoiseB dProjB sProjB dpProjB spProjB feeProjB
        (retargetTermMasks
          (termBases (dProjA (walrasianClearingTick bookA)).shares (sProjA (walrasianClearingTick bookA)).shares
            (dpProjA (walrasianClearingTick bookA)).shares (spProjA (walrasianClearingTick bookA)).shares
            feeProjA.shares)
          (termBases (dProjB (walrasianClearingTick bookA)).shares (sProjB (walrasianClearingTick bookA)).shares
            (dpProjB (walrasianClearingTick bookA)).shares (spProjB (walrasianClearingTick bookA)).shares
            feeProjB.shares) T)).1
      rw [hOutA, hOutB, hRef]

/-! ## 5. Exact Workshop Wire Encoding (`FlowClear`, `ZeroLeakOutcome`, `ZLSTK001`) -/

@[inline, expose] def pushU8 (bs : ByteArray) (v : Nat) : ByteArray :=
  bs.push (UInt8.ofNat v)

@[inline, expose] def pushU16LE (bs : ByteArray) (v : Nat) : ByteArray :=
  bs.push (UInt8.ofNat v) |>.push (UInt8.ofNat (v >>> 8))

@[inline, expose] def pushU32LE (bs : ByteArray) (v : Nat) : ByteArray :=
  pushU16LE (pushU16LE bs v) (v >>> 16)

@[inline, expose] def pushU64LE (bs : ByteArray) (v : Nat) : ByteArray :=
  pushU32LE (pushU32LE bs v) (v >>> 32)

@[inline, expose] def pushU128LE (bs : ByteArray) (v : Nat) : ByteArray :=
  pushU64LE (pushU64LE bs v) (v >>> 64)

@[expose] def readU8? (bs : ByteArray) (off : Nat) : Option (Nat × Nat) :=
  match bs[off]? with
  | some b => some (b.toNat, off + 1)
  | none => none

@[expose] def readU16LE? (bs : ByteArray) (off : Nat) : Option (Nat × Nat) :=
  match readU8? bs off with
  | none => none
  | some (b0, off1) =>
    match readU8? bs off1 with
    | none => none
    | some (b1, off2) => some (b0 + b1 * 256, off2)

@[expose] def readU32LE? (bs : ByteArray) (off : Nat) : Option (Nat × Nat) :=
  match readU16LE? bs off with
  | none => none
  | some (lo, off1) =>
    match readU16LE? bs off1 with
    | none => none
    | some (hi, off2) => some (lo + hi * 65536, off2)

@[expose] def readU64LE? (bs : ByteArray) (off : Nat) : Option (Nat × Nat) :=
  match readU32LE? bs off with
  | none => none
  | some (lo, off1) =>
    match readU32LE? bs off1 with
    | none => none
    | some (hi, off2) => some (lo + hi * 2 ^ 32, off2)

@[expose] def readU128LE? (bs : ByteArray) (off : Nat) : Option (Nat × Nat) :=
  match readU64LE? bs off with
  | none => none
  | some (lo, off1) =>
    match readU64LE? bs off1 with
    | none => none
    | some (hi, off2) => some (lo + hi * 2 ^ 64, off2)

/-- Exact 33-byte encoding matching `flow_keeper::FlowClear::to_bytes`. -/
@[expose] def FlowClear.encodeTo (bs : ByteArray) (c : FlowClear) : ByteArray :=
  pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU8 bs c.tick) c.price) c.size) c.kBuy) c.kSell

@[expose] def FlowClear.toBytes (c : FlowClear) : ByteArray :=
  c.encodeTo (ByteArray.emptyWithCapacity 33)

/-- Exact 33-byte decoder matching `flow_keeper::FlowClear::from_bytes`. -/
@[expose] def FlowClear.decodeAt? (bs : ByteArray) (off : Nat) : Option (FlowClear × Nat) := do
  let (tick, off) ← readU8? bs off
  let (price, off) ← readU64LE? bs off
  let (size, off) ← readU64LE? bs off
  let (kBuy, off) ← readU64LE? bs off
  let (kSell, off) ← readU64LE? bs off
  let c : FlowClear := ⟨tick, price, size, kBuy, kSell⟩
  if c.wellFormed then some (c, off) else none

@[expose] def FlowClear.fromBytes? (bs : ByteArray) : Option FlowClear :=
  if bs.size = 33 then
    match FlowClear.decodeAt? bs 0 with
    | some (c, 33) => some c
    | _ => none
  else none

/-- Exact `ZeroLeakCandidate` wire encoder (`33 + 16 + 16 = 65` bytes). -/
@[expose] def ZeroLeakCandidate.encodeTo (bs : ByteArray) (c : ZeroLeakCandidate) : ByteArray :=
  pushU128LE (pushU128LE (c.clear.encodeTo bs) c.boughtGrains) c.soldGrains

@[expose] def ZeroLeakCandidate.decodeAt? (expectedTick : Nat) (bs : ByteArray) (off : Nat) :
    Option (ZeroLeakCandidate × Nat) := do
  let (clear, off) ← FlowClear.decodeAt? bs off
  if clear.tick ≠ expectedTick then none
  let (boughtGrains, off) ← readU128LE? bs off
  let (soldGrains, off) ← readU128LE? bs off
  some (⟨clear, boughtGrains, soldGrains⟩, off)

/-- Exact wire encoding matching `flow_zero_leak::ZeroLeakOutcome::to_bytes`. -/
@[expose] def ZeroLeakOutcome.toBytes (o : ZeroLeakOutcome) : ByteArray :=
  let b0 := pushU64LE (pushU8 (ByteArray.emptyWithCapacity 144) o.tick) o.matchedLots
  let b1 := match o.feeLots with
    | none => pushU8 b0 0
    | some f => pushU64LE (pushU8 b0 1) f
  let b2 := pushU8 b1 o.candidates.length
  o.candidates.foldl ZeroLeakCandidate.encodeTo b2

@[expose] def decodeCandidatesLoop (expectedTick : Nat) :
    Nat → ByteArray → Nat → List ZeroLeakCandidate → Option (List ZeroLeakCandidate × Nat)
  | 0, _, off, acc => some (acc.reverse, off)
  | n + 1, bs, off, acc =>
    match ZeroLeakCandidate.decodeAt? expectedTick bs off with
    | none => none
    | some (c, off') => decodeCandidatesLoop expectedTick n bs off' (c :: acc)

/-- Exact wire decoder matching `flow_zero_leak::ZeroLeakOutcome::from_bytes`. -/
@[expose] def ZeroLeakOutcome.fromBytes? (bs : ByteArray) : Option ZeroLeakOutcome := do
  let (tick, off) ← readU8? bs 0
  if tick ≥ FLOW_TICKS then none
  let (matchedLots, off) ← readU64LE? bs off
  let (hasFee, off) ← readU8? bs off
  let (feeLots, off) ← match hasFee with
    | 0 => some (none, off)
    | 1 =>
      match readU64LE? bs off with
      | some (f, off') => some (some f, off')
      | none => none
    | _ => none
  let (nCand, off) ← readU8? bs off
  if nCand > 2 then none
  let (cands, off) ← decodeCandidatesLoop tick nCand bs off []
  if off = bs.size then some ⟨tick, matchedLots, cands, feeLots⟩ else none

/-- Well-formedness predicate for wire round-trip of `ZeroLeakOutcome`. -/
@[expose] def ZeroLeakOutcome.wireValid (o : ZeroLeakOutcome) : Prop :=
  o.tick < FLOW_TICKS ∧
  o.matchedLots < 2 ^ 64 ∧
  (∀ f, o.feeLots = some f → f < 2 ^ 64) ∧
  o.candidates.length ≤ 2 ∧
  ∀ c ∈ o.candidates,
    c.clear.wellFormed = true ∧ c.clear.tick = o.tick ∧
    c.boughtGrains < 2 ^ 128 ∧ c.soldGrains < 2 ^ 128

/-! ### Wire Round-Trip Proofs (`BytePrefix` Framework) -/

private def BytePrefix (a b : ByteArray) : Prop :=
  ∀ i, i < a.size → b[i]? = a[i]?

private theorem bytePrefix_refl (a : ByteArray) : BytePrefix a a :=
  fun _ _ => rfl

private theorem bytePrefix_push {a b : ByteArray} {x : UInt8}
    (h : BytePrefix (a.push x) b) : BytePrefix a b ∧ b[a.size]? = some x := by
  constructor
  · intro i hi
    rw [h i (by rw [ByteArray.size_push]; omega)]
    change (a.data.push x)[i]? = a.data[i]?
    rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]
  · rw [h a.size (by rw [ByteArray.size_push]; omega)]
    change (a.data.push x)[a.data.size]? = some x
    exact Array.getElem?_push_size

private theorem u8_mod_eq (x y : Nat) (h : x % 256 = y % 256) :
    UInt8.ofNat x = UInt8.ofNat y :=
  UInt8.toNat_inj.mp (by simpa [UInt8.toNat_ofNat] using h)

private theorem u8_shift_mod_pow (v k s : Nat) (h : s + 8 ≤ k) :
    UInt8.ofNat (v >>> s) = UInt8.ofNat ((v % 2 ^ k) >>> s) := by
  apply u8_mod_eq
  simp only [Nat.shiftRight_eq_div_pow]
  have hdiv : 2 ^ k = 2 ^ s * 2 ^ (k - s) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have hpow : 256 ∣ 2 ^ (k - s) := by
    have : 256 = 2 ^ 8 := by decide
    rw [this]; exact Nat.pow_dvd_pow 2 (by omega)
  have h1 : (v % 2 ^ k) / 2 ^ s = (v / 2 ^ s) % 2 ^ (k - s) := by
    rw [hdiv, Nat.mod_mul_right_div_self]
  rw [h1]
  exact (Nat.mod_mod_of_dvd (v / 2 ^ s) hpow).symm

private theorem readU8_of_prefix {a b : ByteArray} {v : Nat}
    (h : BytePrefix (pushU8 a v) b) (hv : v < 256) :
    BytePrefix a b ∧ readU8? b a.size = some (v, (pushU8 a v).size) := by
  unfold pushU8 at h ⊢
  obtain ⟨ha, hget⟩ := bytePrefix_push h
  refine ⟨ha, ?_⟩
  simp only [readU8?, hget, ByteArray.size_push, UInt8.toNat_ofNat_of_lt' hv]

private theorem readU16LE_of_prefix {a b : ByteArray} {v : Nat}
    (h : BytePrefix (pushU16LE a v) b) (hv : v < 2 ^ 16) :
    BytePrefix a b ∧ readU16LE? b a.size = some (v, (pushU16LE a v).size) := by
  unfold pushU16LE at h ⊢
  obtain ⟨hmid, hb1⟩ := bytePrefix_push h
  obtain ⟨ha, hb0⟩ := bytePrefix_push hmid
  refine ⟨ha, ?_⟩
  have h0 : (UInt8.ofNat v).toNat = v % 256 := by simp
  have h1 : (UInt8.ofNat (v >>> 8)).toNat = v / 256 := by
    rw [Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat_of_lt' (by show v / 2 ^ 8 < 256; omega)]
  have hrecon : v % 256 + v / 256 * 256 = v := by
    have := Nat.div_add_mod v 256; omega
  simp only [readU16LE?, readU8?, hb0, ByteArray.size_push] at hb1 ⊢
  rw [hb1]
  simp only [h0, h1, hrecon]

private theorem readU32LE_of_prefix {a b : ByteArray} {v : Nat}
    (h : BytePrefix (pushU32LE a v) b) (hv : v < 2 ^ 32) :
    BytePrefix a b ∧ readU32LE? b a.size = some (v, (pushU32LE a v).size) := by
  unfold pushU32LE at h ⊢
  have hhi_lt : v >>> 16 < 2 ^ 16 := by rw [Nat.shiftRight_eq_div_pow]; omega
  obtain ⟨hmid, rhi⟩ := readU16LE_of_prefix h hhi_lt
  have hlo_eq : pushU16LE a v = pushU16LE a (v % 2 ^ 16) := by
    unfold pushU16LE
    have h0 : UInt8.ofNat v = UInt8.ofNat (v % 2 ^ 16) := by
      have := u8_shift_mod_pow v 16 0 (by decide); simpa using this
    rw [h0, u8_shift_mod_pow v 16 8 (by decide)]
  rw [hlo_eq] at hmid rhi
  obtain ⟨hpre, rlo⟩ := readU16LE_of_prefix hmid (Nat.mod_lt v (by decide))
  refine ⟨hpre, ?_⟩
  have hrecon : v % 2 ^ 16 + (v >>> 16) * 65536 = v := by
    rw [Nat.shiftRight_eq_div_pow]; have := Nat.div_add_mod v 65536; omega
  unfold readU32LE?
  rw [rlo]; dsimp only
  rw [rhi]; dsimp only
  rw [hrecon, ← hlo_eq]

private theorem readU64LE_of_prefix {a b : ByteArray} {v : Nat}
    (h : BytePrefix (pushU64LE a v) b) (hv : v < 2 ^ 64) :
    BytePrefix a b ∧ readU64LE? b a.size = some (v, (pushU64LE a v).size) := by
  unfold pushU64LE at h ⊢
  have hhi_lt : v >>> 32 < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow]; omega
  obtain ⟨hmid, rhi⟩ := readU32LE_of_prefix h hhi_lt
  have hlo_eq : pushU32LE a v = pushU32LE a (v % 2 ^ 32) := by
    have hs : ∀ (x a1 b1 : Nat), (x >>> a1) >>> b1 = x >>> (a1 + b1) := fun x a1 b1 => by
      simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_add]
    simp only [pushU32LE, pushU16LE, hs]
    have h0 : UInt8.ofNat v = UInt8.ofNat (v % 2 ^ 32) := by
      have := u8_shift_mod_pow v 32 0 (by decide); simpa using this
    rw [h0, u8_shift_mod_pow v 32 8 (by decide), u8_shift_mod_pow v 32 16 (by decide),
        u8_shift_mod_pow v 32 24 (by decide)]
  rw [hlo_eq] at hmid rhi
  obtain ⟨hpre, rlo⟩ := readU32LE_of_prefix hmid (Nat.mod_lt v (by decide))
  refine ⟨hpre, ?_⟩
  have hrecon : v % 2 ^ 32 + (v >>> 32) * 2 ^ 32 = v := by
    rw [Nat.shiftRight_eq_div_pow]; have := Nat.div_add_mod v (2 ^ 32); omega
  unfold readU64LE?
  rw [rlo]; dsimp only
  rw [rhi]; dsimp only
  rw [hrecon, ← hlo_eq]

private theorem readU128LE_of_prefix {a b : ByteArray} {v : Nat}
    (h : BytePrefix (pushU128LE a v) b) (hv : v < 2 ^ 128) :
    BytePrefix a b ∧ readU128LE? b a.size = some (v, (pushU128LE a v).size) := by
  unfold pushU128LE at h ⊢
  have hhi_lt : v >>> 64 < 2 ^ 64 := by rw [Nat.shiftRight_eq_div_pow]; omega
  obtain ⟨hmid, rhi⟩ := readU64LE_of_prefix h hhi_lt
  have hlo_eq : pushU64LE a v = pushU64LE a (v % 2 ^ 64) := by
    have hs : ∀ (x a1 b1 : Nat), (x >>> a1) >>> b1 = x >>> (a1 + b1) := fun x a1 b1 => by
      simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_add]
    simp only [pushU64LE, pushU32LE, pushU16LE, hs]
    have h0 : UInt8.ofNat v = UInt8.ofNat (v % 2 ^ 64) := by
      have := u8_shift_mod_pow v 64 0 (by decide); simpa using this
    rw [h0, u8_shift_mod_pow v 64 8 (by decide), u8_shift_mod_pow v 64 16 (by decide),
        u8_shift_mod_pow v 64 24 (by decide), u8_shift_mod_pow v 64 32 (by decide),
        u8_shift_mod_pow v 64 40 (by decide), u8_shift_mod_pow v 64 48 (by decide),
        u8_shift_mod_pow v 64 56 (by decide)]
  rw [hlo_eq] at hmid rhi
  obtain ⟨hpre, rlo⟩ := readU64LE_of_prefix hmid (Nat.mod_lt v (by decide))
  refine ⟨hpre, ?_⟩
  have hrecon : v % 2 ^ 64 + (v >>> 64) * 2 ^ 64 = v := by
    rw [Nat.shiftRight_eq_div_pow]; have := Nat.div_add_mod v (2 ^ 64); omega
  unfold readU128LE?
  rw [rlo]; dsimp only
  rw [rhi]; dsimp only
  rw [hrecon, ← hlo_eq]

private theorem flowClear_encodeTo_size (bs : ByteArray) (c : FlowClear) :
    (c.encodeTo bs).size = bs.size + 33 := by
  simp only [FlowClear.encodeTo, pushU64LE, pushU32LE, pushU16LE, pushU8, ByteArray.size_push]

private theorem flowClear_decodeAt_of_prefix {a b : ByteArray} {c : FlowClear}
    (h : BytePrefix (c.encodeTo a) b) (hwf : c.wellFormed = true) :
    BytePrefix a b ∧ FlowClear.decodeAt? b a.size = some (c, (c.encodeTo a).size) := by
  have hbounds : c.tick < 256 ∧ c.price < 2 ^ 64 ∧ c.size < 2 ^ 64 ∧
      c.kBuy < 2 ^ 64 ∧ c.kSell < 2 ^ 64 := by
    unfold FlowClear.wellFormed FLOW_TICKS GRAINS at hwf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    omega
  unfold FlowClear.encodeTo at h ⊢
  obtain ⟨h4, r4⟩ := readU64LE_of_prefix h hbounds.2.2.2.2
  obtain ⟨h3, r3⟩ := readU64LE_of_prefix h4 hbounds.2.2.2.1
  obtain ⟨h2, r2⟩ := readU64LE_of_prefix h3 hbounds.2.2.1
  obtain ⟨h1, r1⟩ := readU64LE_of_prefix h2 hbounds.2.1
  obtain ⟨h0, r0⟩ := readU8_of_prefix h1 hbounds.1
  refine ⟨h0, ?_⟩
  unfold FlowClear.decodeAt?
  simp only [bind, Option.bind, r0, r1, r2, r3, r4, hwf, ↓reduceIte]

/-- `FlowClear.toBytes` always produces exactly 33 bytes. -/
theorem FlowClear.toBytes_size (c : FlowClear) : c.toBytes.size = 33 := by
  unfold FlowClear.toBytes
  rw [flowClear_encodeTo_size]
  rfl

/-- **Exact `FlowClear` Wire Round-Trip**: decoding the 33-byte wire encoding recovers `c`. -/
theorem FlowClear.fromBytes_toBytes (c : FlowClear) (hwf : c.wellFormed = true) :
    FlowClear.fromBytes? c.toBytes = some c := by
  unfold FlowClear.fromBytes?
  have hsz := FlowClear.toBytes_size c
  rw [ite_eq_left hsz]
  have hdec := (flowClear_decodeAt_of_prefix (bytePrefix_refl c.toBytes) hwf).2
  change FlowClear.decodeAt? c.toBytes 0 = some (c, c.toBytes.size) at hdec
  rw [hsz] at hdec
  rw [hdec]
  rfl

private theorem cand_decodeAt_of_prefix {a b : ByteArray} {tick : Nat} {c : ZeroLeakCandidate}
    (h : BytePrefix (c.encodeTo a) b) (hwf : c.clear.wellFormed = true) (htick : c.clear.tick = tick)
    (hbg : c.boughtGrains < 2 ^ 128) (hsg : c.soldGrains < 2 ^ 128) :
    BytePrefix a b ∧ ZeroLeakCandidate.decodeAt? tick b a.size = some (c, (c.encodeTo a).size) := by
  unfold ZeroLeakCandidate.encodeTo at h ⊢
  obtain ⟨h2, r2⟩ := readU128LE_of_prefix h hsg
  obtain ⟨h1, r1⟩ := readU128LE_of_prefix h2 hbg
  obtain ⟨h0, r0⟩ := flowClear_decodeAt_of_prefix h1 hwf
  refine ⟨h0, ?_⟩
  unfold ZeroLeakCandidate.decodeAt?
  simp only [bind, Option.bind, r0, htick, ne_eq, not_true_eq_false, ↓reduceIte, r1, r2]

private theorem decodeCandidatesLoop_of_prefix {tick : Nat} {cs : List ZeroLeakCandidate}
    {a b : ByteArray} (acc : List ZeroLeakCandidate)
    (h : BytePrefix (cs.foldl ZeroLeakCandidate.encodeTo a) b)
    (hok : ∀ c ∈ cs, c.clear.wellFormed = true ∧ c.clear.tick = tick ∧
      c.boughtGrains < 2 ^ 128 ∧ c.soldGrains < 2 ^ 128) :
    BytePrefix a b ∧
    decodeCandidatesLoop tick cs.length b a.size acc =
      some (acc.reverse ++ cs, (cs.foldl ZeroLeakCandidate.encodeTo a).size) := by
  induction cs generalizing a acc with
  | nil =>
    exact ⟨h, by simp only [List.foldl_nil, List.length_nil, decodeCandidatesLoop, List.append_nil]⟩
  | cons c cs ih =>
    simp only [List.foldl_cons, List.length_cons, decodeCandidatesLoop] at h ⊢
    have hrest := ih (c :: acc) h (fun x hx => hok x (List.mem_cons_of_mem _ hx))
    have hc := hok c List.mem_cons_self
    obtain ⟨hpre, rc⟩ := cand_decodeAt_of_prefix hrest.1 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
    exact ⟨hpre, by simp only [rc, hrest.2, List.reverse_cons, List.append_assoc, List.singleton_append]⟩

/-- **Exact `ZeroLeakOutcome` Wire Round-Trip**: decoding `ZeroLeakOutcome.toBytes` recovers `o`
byte-for-byte (matching `flow_zero_leak::ZeroLeakOutcome::from_bytes`). -/
theorem ZeroLeakOutcome.fromBytes_toBytes (o : ZeroLeakOutcome) (hv : o.wireValid) :
    ZeroLeakOutcome.fromBytes? o.toBytes = some o := by
  obtain ⟨htick, hml, hfee, hlen, hcands⟩ := hv
  let b0 := pushU64LE (pushU8 (ByteArray.emptyWithCapacity 144) o.tick) o.matchedLots
  let b1 := match o.feeLots with | none => pushU8 b0 0 | some f => pushU64LE (pushU8 b0 1) f
  let b2 := pushU8 b1 o.candidates.length
  have hb : BytePrefix (o.candidates.foldl ZeroLeakCandidate.encodeTo b2) o.toBytes :=
    bytePrefix_refl o.toBytes
  obtain ⟨hb2, rCands⟩ := decodeCandidatesLoop_of_prefix [] hb hcands
  obtain ⟨hb1, rNCand⟩ := readU8_of_prefix hb2 (by omega)
  have hFeeStep : BytePrefix b0 o.toBytes ∧
      (do
        let (hasFee, off) ← readU8? o.toBytes b0.size
        match hasFee with
        | 0 => some (none, off)
        | 1 => match readU64LE? o.toBytes off with
               | some (f, off') => some (some f, off')
               | none => none
        | _ => none) = some (o.feeLots, b1.size) := by
    cases hfl : o.feeLots with
    | none =>
      have hb1' : b1 = pushU8 b0 0 := by simp [b1, hfl]
      rw [hb1'] at hb1 ⊢
      obtain ⟨hb0, r0⟩ := readU8_of_prefix hb1 (by decide)
      exact ⟨hb0, by simp [bind, Option.bind, r0]⟩
    | some f =>
      have hb1' : b1 = pushU64LE (pushU8 b0 1) f := by simp [b1, hfl]
      rw [hb1'] at hb1 ⊢
      obtain ⟨hmid, rf⟩ := readU64LE_of_prefix hb1 (hfee f hfl)
      obtain ⟨hb0, r1⟩ := readU8_of_prefix hmid (by decide)
      exact ⟨hb0, by simp [bind, Option.bind, r1, rf]⟩
  obtain ⟨hb0, rFee⟩ := hFeeStep
  obtain ⟨hmid0, rMl⟩ := readU64LE_of_prefix hb0 hml
  obtain ⟨_, rTick⟩ := readU8_of_prefix hmid0 (by unfold FLOW_TICKS at htick; omega)
  have hEmptySz : (ByteArray.emptyWithCapacity 144).size = 0 := rfl
  rw [hEmptySz] at rTick
  unfold ZeroLeakOutcome.fromBytes?
  have hnotge : ¬ o.tick ≥ FLOW_TICKS := by omega
  have hnotgt : ¬ o.candidates.length > 2 := by omega
  simp only [bind, Option.bind]
  rw [rTick]
  simp only [hnotge, ↓reduceIte]
  rw [rMl]
  dsimp only
  have hb0sz : (pushU64LE (pushU8 (ByteArray.emptyWithCapacity 144) o.tick) o.matchedLots).size = b0.size := rfl
  rw [hb0sz]
  simp only [bind, Option.bind] at rFee
  cases hrf : readU8? o.toBytes b0.size with
  | none => rw [hrf] at rFee; cases rFee
  | some p =>
    rw [hrf] at rFee
    dsimp only at rFee ⊢
    cases hfl : o.feeLots with
    | none =>
      rw [hfl] at rFee
      cases hp0 : p.1 with
      | zero =>
        rw [hp0] at rFee; injection rFee with hpair
        have hszp : p.2 = b1.size := congrArg Prod.snd hpair
        rw [hszp, rNCand]; dsimp only
        simp only [hnotgt, ↓reduceIte]
        rw [rCands]; dsimp only
        simp only [List.reverse_nil, List.nil_append]
        have hfin : (o.candidates.foldl ZeroLeakCandidate.encodeTo b2).size = o.toBytes.size := rfl
        rw [hfin, ite_eq_left rfl, ← hfl]
      | succ n =>
        cases n with
        | zero =>
          rw [hp0] at rFee
          cases h64 : readU64LE? o.toBytes p.2 with
          | none => rw [h64] at rFee; cases rFee
          | some q => rw [h64] at rFee; cases rFee
        | succ _ => rw [hp0] at rFee; cases rFee
    | some f =>
      rw [hfl] at rFee
      cases hp0 : p.1 with
      | zero => rw [hp0] at rFee; cases rFee
      | succ n =>
        cases n with
        | zero =>
          rw [hp0] at rFee
          cases h64 : readU64LE? o.toBytes p.2 with
          | none => rw [h64] at rFee; cases rFee
          | some q =>
            rw [h64] at rFee; injection rFee with hpair
            have hfq : q.1 = f := by
              have := congrArg Prod.fst hpair; injection this
            have hszq : q.2 = b1.size := congrArg Prod.snd hpair
            dsimp only
            rw [hszq, rNCand]; dsimp only
            simp only [hnotgt, ↓reduceIte]
            rw [rCands]; dsimp only
            simp only [List.reverse_nil, List.nil_append, hfq]
            have hfin : (o.candidates.foldl ZeroLeakCandidate.encodeTo b2).size = o.toBytes.size := rfl
            rw [hfin, ite_eq_left rfl, ← hfl]
        | succ _ => rw [hp0] at rFee; cases rFee

/-! ### `ZLSTK001` (`ZeroLeakSeatStock`) Compact Wire Codec (Tag `1 = Explicit`) -/

/-- Pack LSB-first bits into `ceil(bits.size / 8)` bytes matching `flow_zero_leak::pack_bits`. -/
@[expose] def packBits (bits : Array Bool) : ByteArray := Id.run do
  let nBytes := (bits.size + 7) / 8
  let mut out := Array.replicate nBytes (0 : UInt8)
  for h : i in [0:bits.size] do
    if bits[i] then
      let idx := i / 8
      let shift := UInt8.ofNat (i % 8)
      out := out.set! idx (out[idx]! ||| ((1 : UInt8) <<< shift))
  ByteArray.mk out

/-- Unpack `count` LSB-first bits from `bs` at `off`, returning `(bits, off')`. -/
@[expose] def unpackBitsAt? (bs : ByteArray) (off count : Nat) : Option (Array Bool × Nat) :=
  let nBytes := (count + 7) / 8
  if off + nBytes ≤ bs.size then Id.run do
    let mut out := Array.mkEmpty count
    for i in [0:count] do
      let b := bs[off + i / 8]!
      out := out.push (((b >>> UInt8.ofNat (i % 8)) &&& 1) == 1)
    some (out, off + nBytes)
  else none

/-- Encode `ZeroLeakSeatPrep` matching `flow_zero_leak::encode_prep_compact` byte-for-byte. -/
@[expose] def encodePrepCompact (bs : ByteArray) (prep : ZeroLeakSeatPrep) : ByteArray := Id.run do
  let mut out := pushU8 bs (if prep.isLead then 1 else 0)
  out := pushU128LE out prep.deltaMac.toNat
  out := pushU64LE out prep.alphaQ1_0
  out := pushU64LE out prep.alphaQ1_1
  let encodeMask (dst : ByteArray) (m : BitMask61Share) : ByteArray := Id.run do
    let mut d := pushU64LE dst m.valueQ1
    let mut bitpack : Nat := 0
    for k in [0:61] do
      if (m.bits[k]?.map (·.share)).getD false then
        bitpack := bitpack ||| (1 <<< k)
    d := pushU64LE d bitpack
    for k in [0:61] do
      d := pushU128LE d ((m.bits[k]?.map (·.mac.toNat)).getD 0)
    d
  for m in prep.gapMasks do
    out := encodeMask out m
  let daShareBits := prep.daBits.map (·.bit.share)
  out := out ++ packBits daShareBits
  for d in prep.daBits do
    out := pushU128LE out d.bit.mac.toNat
    out := pushU64LE out d.q1Share
    out := pushU64LE out d.q1Mac0
    out := pushU64LE out d.q1Mac1
  for m in prep.termMasks do
    out := encodeMask out m
  let encodeTriples (dst : ByteArray) (ts : Array BeaverTripleShare) : ByteArray := Id.run do
    let mut bits := Array.mkEmpty (ts.size * 3)
    for t in ts do
      bits := bits.push t.a.share |>.push t.b.share |>.push t.c.share
    let mut d := dst ++ packBits bits
    for t in ts do
      d := pushU128LE d t.a.mac.toNat
      d := pushU128LE d t.b.mac.toNat
      d := pushU128LE d t.c.mac.toNat
    d
  out := encodeTriples out prep.phase1Triples
  out := encodeTriples out prep.phase2Triples
  out

/-- Decode `ZeroLeakSeatPrep` matching `flow_zero_leak::decode_prep_compact` byte-for-byte. -/
@[expose] def decodePrepCompactAt? (bs : ByteArray) (off seat : Nat) (reserve : Bool)
    (nAndP1 nAndP2 : Nat) : Option (ZeroLeakSeatPrep × Nat) := do
  let (leadB, off) ← readU8? bs off
  if leadB > 1 then none
  let (dm, off) ← readU128LE? bs off
  let (a0, off) ← readU64LE? bs off
  let (a1, off) ← readU64LE? bs off
  if a0 ≥ Q1 || a1 ≥ Q1 then none
  let decodeMask (cur : Nat) : Option (BitMask61Share × Nat) := do
    let (vq, cur) ← readU64LE? bs cur
    if vq ≥ Q1 then none
    let (bp, cur) ← readU64LE? bs cur
    let mut c := cur
    let mut bits := Array.mkEmpty 61
    for k in [0:61] do
      let (m, c') ← readU128LE? bs c
      c := c'
      bits := bits.push ⟨((bp >>> k) &&& 1) == 1, BitVec.ofNat 128 m⟩
    some (⟨vq, bits⟩, c)
  let mut cur := off
  let mut gapMasks := Array.mkEmpty GAP_COUNT
  for _ in [0:GAP_COUNT] do
    let (m, cur') ← decodeMask cur
    gapMasks := gapMasks.push m
    cur := cur'
  let (daShareBits, cur') ← unpackBitsAt? bs cur GAP_COUNT
  cur := cur'
  let mut daBits := Array.mkEmpty GAP_COUNT
  for i in [0:GAP_COUNT] do
    let (mb, cur1) ← readU128LE? bs cur
    let (qs, cur2) ← readU64LE? bs cur1
    let (m0, cur3) ← readU64LE? bs cur2
    let (m1, cur4) ← readU64LE? bs cur3
    if qs ≥ Q1 || m0 ≥ Q1 || m1 ≥ Q1 then none
    daBits := daBits.push ⟨⟨daShareBits[i]!, BitVec.ofNat 128 mb⟩, qs, m0, m1⟩
    cur := cur4
  let termCount := if reserve then 5 else 4
  let mut termMasks := Array.mkEmpty termCount
  for _ in [0:termCount] do
    let (m, cur') ← decodeMask cur
    termMasks := termMasks.push m
    cur := cur'
  let decodeTriples (start count : Nat) : Option (Array BeaverTripleShare × Nat) := do
    let (bits, c0) ← unpackBitsAt? bs start (count * 3)
    let mut c := c0
    let mut out := Array.mkEmpty count
    for i in [0:count] do
      let (ma, c1) ← readU128LE? bs c
      let (mb, c2) ← readU128LE? bs c1
      let (mc, c3) ← readU128LE? bs c2
      out := out.push
        ⟨⟨bits[3 * i]!, BitVec.ofNat 128 ma⟩,
         ⟨bits[3 * i + 1]!, BitVec.ofNat 128 mb⟩,
         ⟨bits[3 * i + 2]!, BitVec.ofNat 128 mc⟩⟩
      c := c3
    some (out, c)
  let (p1, cur1) ← decodeTriples cur nAndP1
  let (p2, cur2) ← decodeTriples cur1 nAndP2
  some (⟨seat, leadB == 1, BitVec.ofNat 128 dm, a0, a1, gapMasks, daBits, termMasks, p1, p2⟩, cur2)

/-- Exact `ZLSTK001` wire serialization matching `flow_zero_leak::ZeroLeakSeatStock::to_bytes`
with `tag = 1` (`Explicit`). -/
@[expose] def ZeroLeakSeatStock.toBytes (st : ZeroLeakSeatStock) : ByteArray := Id.run do
  let mut out := STOCK_MAGIC
  out := pushU16LE out st.seat
  out := pushU8 out (if st.reserve then 1 else 0)
  out := pushU32LE out st.nAndP1
  out := pushU32LE out st.nAndP2
  out := pushU32LE out st.entries.size
  for e in st.entries do
    out := pushU16LE out e.roster.size
    for s in e.roster do
      out := pushU16LE out s
    out := pushU32LE out e.slotIdx
    out := pushU8 out 1
    out := encodePrepCompact out e.prep
  out

/-- Exact `ZLSTK001` wire decoder matching `flow_zero_leak::ZeroLeakSeatStock::from_bytes`
for `tag = 1` (`Explicit`) stocks: it rejects what that decoder rejects (a triple budget over twice
the maximum, a roster that is not strictly increasing, a repeated `(roster, slot)` entry). -/
@[expose] def ZeroLeakSeatStock.fromBytes? (bs : ByteArray) : Option ZeroLeakSeatStock := do
  if bs.size < 23 then none
  for i in [0:8] do
    if bs[i]! != STOCK_MAGIC[i]! then none
  let (seat, off) ← readU16LE? bs 8
  let (resB, off) ← readU8? bs off
  if resB > 1 then none
  let reserve := resB == 1
  let (nAndP1, off) ← readU32LE? bs off
  let (nAndP2, off) ← readU32LE? bs off
  if nAndP1 > 2 * MAX_PHASE1_AND_GATES || nAndP2 > 2 * MAX_PHASE2_AND_GATES then none
  let (nEntries, off) ← readU32LE? bs off
  let mut cur := off
  let mut entries := Array.mkEmpty nEntries
  for _ in [0:nEntries] do
    let (rlen, c0) ← readU16LE? bs cur
    if rlen < 2 || rlen > 1024 then none
    let mut c := c0
    let mut roster := Array.mkEmpty rlen
    for _ in [0:rlen] do
      let (s, c') ← readU16LE? bs c
      roster := roster.push s
      c := c'
    for j in [1:rlen] do
      if roster[j - 1]! ≥ roster[j]! then none
    let (slotIdx, c1) ← readU32LE? bs c
    let (tag, c2) ← readU8? bs c1
    if tag != 1 then none
    if entries.any (fun e => e.roster == roster && e.slotIdx == slotIdx) then none
    let (prep, c3) ← decodePrepCompactAt? bs c2 seat reserve nAndP1 nAndP2
    entries := entries.push ⟨roster, slotIdx, prep⟩
    cur := c3
  if cur = bs.size then some ⟨seat, reserve, nAndP1, nAndP2, entries⟩ else none

/-! ## 6. Isolated 3-Party Dealerless Execution Engine & Canonical 48-Order Batch

Each seat runs as its own state machine that reads ONLY its two pairwise seeds and the two
reshare messages of its left neighbour. Every output is defined index by index, so the soundness
theorem `runTrioPreprocessing_sound` speaks about every triple, daBit and mask the three seats
emit, for arbitrary seeds. -/

/-- Mask candidates drawn beyond the `127 + termCount` needed, as in
`aurora_dealerless_trio::EXTRA_MASK_CANDIDATES`. A candidate whose 61 bits encode a value in
`[Q1, 2^61)` is rejected (probability `139263 / 2^61` each), so running out needs five rejections
among `135` candidates. -/
@[expose] def EXTRA_MASK_CANDIDATES : Nat := 4

@[expose] def trioTermCount (reserve : Bool) : Nat := if reserve then 5 else 4
@[expose] def trioMaskCount (reserve : Bool) : Nat := GAP_COUNT + trioTermCount reserve
@[expose] def trioCandCount (reserve : Bool) : Nat := trioMaskCount reserve + EXTRA_MASK_CANDIDATES
/-- `127` daBits shipped in the stock, then `61` daBits per mask candidate. -/
@[expose] def trioDaBitCount (reserve : Bool) : Nat := GAP_COUNT + trioCandCount reserve * 61

/-- Public parameters of one single-use preprocessing run, shared by the three seats. -/
structure TrioSession where
  roster : Array Nat
  slotIdx : Nat
  reserve : Bool
  nP1 : Nat
  nP2 : Nat

/-- Header of the pairwise stream shared by the seats at roster positions `a` and `b`. It binds the
pair, the roster, the slot, the reserve flag and the triple budget, so one pairwise seed never
yields the same stream for two slots, rosters or budgets (a reused stream would reuse every mask). -/
@[expose, irreducible] def trioPairCtx (a b : Nat) (sess : TrioSession) : ByteArray :=
  let hdr := pushU16LE (pushU16LE "aurora/trio/pair/v1".toUTF8 a) b
  let hdr := sess.roster.foldl pushU16LE (pushU16LE hdr sess.roster.size)
  pushU32LE (pushU32LE (pushU8 (pushU32LE hdr sess.slotIdx) (if sess.reserve then 1 else 0)) sess.nP1)
    sess.nP2

/-- One block of a pairwise stream: Keccak-256 of the pair header, ONE pairwise seed, a domain tag
and a counter. -/
@[expose, irreducible] def pairwiseHash (ctx seed : ByteArray) (tag ctr : Nat) : Hash256 :=
  keccak256Bytes (pushU64LE (pushU64LE (ctx ++ seed) tag) ctr)

@[expose, irreducible] def hashToU128 (h : Hash256) : BitVec 128 :=
  BitVec.ofNat 128 (h.w0.toNat + h.w1.toNat * 2 ^ 64)

@[expose, irreducible] def hashToBool (h : Hash256) : Bool :=
  (h.w0.toNat &&& 1) == 1

@[expose, irreducible] def hashToFinQ1 (h : Hash256) : Fin Q1 :=
  let mask61 := (1 <<< 61) - 1
  let c0 := h.w0.toNat &&& mask61
  if hc0 : c0 < Q1 then ⟨c0, hc0⟩
  else
    let c1 := h.w1.toNat &&& mask61
    if hc1 : c1 < Q1 then ⟨c1, hc1⟩
    else
      let c2 := h.w2.toNat &&& mask61
      if hc2 : c2 < Q1 then ⟨c2, hc2⟩
      else ⟨h.w3.toNat % Q1, Nat.mod_lt _ q1_pos⟩

/-- Isolated seat initialization: its roster position, the public session, and ONLY its own two
pairwise seeds `(seedRight, seedLeft)` shared with seats `p + 1` and `p - 1`. -/
structure TrioPartyInit where
  partyIdx : Fin 3
  session : TrioSession
  seedRight : ByteArray
  seedLeft : ByteArray

/-- Header of the stream the seat shares with its right neighbour: pair `(p, p + 1)`. -/
@[expose] def TrioPartyInit.ctxRight (i : TrioPartyInit) : ByteArray :=
  match i.partyIdx.val with
  | 0 => trioPairCtx 0 1 i.session
  | 1 => trioPairCtx 1 2 i.session
  | _ => trioPairCtx 2 0 i.session

/-- Header of the stream the seat shares with its left neighbour: pair `(p - 1, p)`. -/
@[expose] def TrioPartyInit.ctxLeft (i : TrioPartyInit) : ByteArray :=
  match i.partyIdx.val with
  | 0 => trioPairCtx 2 0 i.session
  | 1 => trioPairCtx 0 1 i.session
  | _ => trioPairCtx 1 2 i.session

/-- The seat's two stream blocks `(right, left)` at `(tag, ctr)`, read through `g`: its view of an
RSS value whose three components are the three pairwise streams. -/
@[expose] def TrioPartyInit.pair {α : Type} (i : TrioPartyInit) (g : Hash256 → α) (tag ctr : Nat) :
    α × α :=
  (g (pairwiseHash i.ctxRight i.seedRight tag ctr), g (pairwiseHash i.ctxLeft i.seedLeft tag ctr))

@[expose] def TrioPartyInit.nBeaver (i : TrioPartyInit) : Nat := i.session.nP1 + i.session.nP2

/-- Seat `p`'s view of `B0 = ⟨b01, 0, 0⟩`, the first daBit component lifted to `𝔽_{Q1}`. -/
@[expose] def daB0Of (p : Nat) (bV : Bool × Bool) : Fin Q1 × Fin Q1 :=
  match p with
  | 0 => (boolToFinQ1 bV.1, fpQ1RingModel.zero)
  | 1 => (fpQ1RingModel.zero, boolToFinQ1 bV.2)
  | _ => (fpQ1RingModel.zero, fpQ1RingModel.zero)

/-- Seat `p`'s view of `B1 = ⟨0, b12, 0⟩`. -/
@[expose] def daB1Of (p : Nat) (bV : Bool × Bool) : Fin Q1 × Fin Q1 :=
  match p with
  | 0 => (fpQ1RingModel.zero, fpQ1RingModel.zero)
  | 1 => (boolToFinQ1 bV.1, fpQ1RingModel.zero)
  | _ => (fpQ1RingModel.zero, boolToFinQ1 bV.2)

/-- Seat `p`'s view of `B2 = ⟨0, 0, b20⟩`. -/
@[expose] def daB2Of (p : Nat) (bV : Bool × Bool) : Fin Q1 × Fin Q1 :=
  match p with
  | 0 => (fpQ1RingModel.zero, boolToFinQ1 bV.2)
  | 1 => (fpQ1RingModel.zero, fpQ1RingModel.zero)
  | _ => (boolToFinQ1 bV.1, fpQ1RingModel.zero)

/-- `X1 = B0 + B1 - 2 P1` from the seat's own `P1` part and the one received from its left. -/
@[expose] def daX1Of (p : Nat) (bV : Bool × Bool) (p1R p1L : Fin Q1) : Fin Q1 × Fin Q1 :=
  let F := fpQ1RingModel
  let b0V := daB0Of p bV
  let b1V := daB1Of p bV
  (F.ringSub (F.add b0V.1 b1V.1) (F.add p1R p1R), F.ringSub (F.add b0V.2 b1V.2) (F.add p1L p1L))

/-- `Bq1 = X1 + B2 - 2 P2` from the seat's own `P2` part and the one received from its left. -/
@[expose] def daBq1Of (p : Nat) (bV : Bool × Bool) (x1V : Fin Q1 × Fin Q1) (p2R p2L : Fin Q1) :
    Fin Q1 × Fin Q1 :=
  let F := fpQ1RingModel
  let b2V := daB2Of p bV
  (F.ringSub (F.add x1V.1 b2V.1) (F.add p2R p2R), F.ringSub (F.add x1V.2 b2V.2) (F.add p2L p2L))

@[expose] def trioDeltaView (i : TrioPartyInit) : BitVec 128 × BitVec 128 := i.pair hashToU128 1 0
@[expose] def trioAlpha0View (i : TrioPartyInit) : Fin Q1 × Fin Q1 := i.pair hashToFinQ1 2 0
@[expose] def trioAlpha1View (i : TrioPartyInit) : Fin Q1 × Fin Q1 := i.pair hashToFinQ1 3 0

/-- The seat's additive part of `c_k = a_k ∧ b_k` (local RSS product plus its zero-sum pad). -/
@[expose] def trioBeaverCPart (i : TrioPartyInit) (k : Nat) : Bool :=
  trioLocalMulParty gf2RingModel (i.pair hashToBool 10 k) (i.pair hashToBool 11 k) (i.pair hashToBool 12 k)

/-- The seat's additive part of `P1 = B0 · B1` for daBit `k`. -/
@[expose] def trioDaP1Part (i : TrioPartyInit) (k : Nat) : Fin Q1 :=
  let bV := i.pair hashToBool 20 k
  trioLocalMulParty fpQ1RingModel (daB0Of i.partyIdx.val bV) (daB1Of i.partyIdx.val bV)
    (i.pair hashToFinQ1 21 k)

/-- Round-1 reshare sent from seat `p` to seat `p + 1` ONLY (it completes `p + 1`'s RSS views; a
copy reaching `p - 1` would hand it all three components). -/
structure TrioRound1Msg where
  beaverC : Array Bool
  dabitP1 : Array (Fin Q1)

@[expose] def trioPartyRound1 (i : TrioPartyInit) : TrioRound1Msg :=
  ⟨Array.ofFn (n := i.nBeaver) fun k => trioBeaverCPart i k.val,
   Array.ofFn (n := trioDaBitCount i.session.reserve) fun k => trioDaP1Part i k.val⟩

/-- The seat's RSS view of `X1` for daBit `k`, completed by its left neighbour's Round-1 reshare. -/
@[expose] def trioDaX1View (i : TrioPartyInit) (r1L : TrioRound1Msg) (k : Nat) : Fin Q1 × Fin Q1 :=
  daX1Of i.partyIdx.val (i.pair hashToBool 20 k) (trioDaP1Part i k) r1L.dabitP1[k]!

/-- The seat's additive part of `P2 = X1 · B2` for daBit `k`. -/
@[expose] def trioDaP2Part (i : TrioPartyInit) (r1L : TrioRound1Msg) (k : Nat) : Fin Q1 :=
  trioLocalMulParty fpQ1RingModel (trioDaX1View i r1L k)
    (daB2Of i.partyIdx.val (i.pair hashToBool 20 k)) (i.pair hashToFinQ1 22 k)

/-- Round-2 reshare sent from seat `p` to seat `p + 1` ONLY. -/
structure TrioRound2Msg where
  dabitP2 : Array (Fin Q1)

@[expose] def trioPartyRound2 (i : TrioPartyInit) (r1L : TrioRound1Msg) : TrioRound2Msg :=
  ⟨Array.ofFn (n := trioDaBitCount i.session.reserve) fun k => trioDaP2Part i r1L k.val⟩

/-- The seat's RSS view of the daBit's `𝔽_{Q1}` lift `Bq1`, completed by both left reshares. -/
@[expose] def trioDaBq1View (i : TrioPartyInit) (r1L : TrioRound1Msg) (r2L : TrioRound2Msg) (k : Nat) :
    Fin Q1 × Fin Q1 :=
  let bV := i.pair hashToBool 20 k
  let x1V := trioDaX1View i r1L k
  let p2R := trioLocalMulParty fpQ1RingModel x1V (daB2Of i.partyIdx.val bV) (i.pair hashToFinQ1 22 k)
  daBq1Of i.partyIdx.val bV x1V p2R r2L.dabitP2[k]!

/-- One seat's authenticated daBit from its RSS views (zero-sum re-randomized shares, local MACs). -/
@[expose] def dabitSeat (bV : Bool × Bool) (bq1V : Fin Q1 × Fin Q1) (deltaV : BitVec 128 × BitVec 128)
    (alpha0V alpha1V : Fin Q1 × Fin Q1) (padBit : Bool × Bool) (padBitMac : BitVec 128 × BitVec 128)
    (padQ1 padMac0 padMac1 : Fin Q1 × Fin Q1) : DaBitShare :=
  let F := fpQ1RingModel
  ⟨⟨trioRerandAdditiveParty gf2RingModel bV padBit,
    trioLocalMulGf128Party deltaV (boolToBv128 bV.1, boolToBv128 bV.2) padBitMac⟩,
   (trioRerandAdditiveParty F bq1V padQ1).val,
   (trioLocalMulParty F bq1V alpha0V padMac0).val,
   (trioLocalMulParty F bq1V alpha1V padMac1).val⟩

@[expose] def trioPartyDaBit (i : TrioPartyInit) (r1L : TrioRound1Msg) (r2L : TrioRound2Msg) (k : Nat) :
    DaBitShare :=
  dabitSeat (i.pair hashToBool 20 k) (trioDaBq1View i r1L r2L k) (trioDeltaView i)
    (trioAlpha0View i) (trioAlpha1View i) (i.pair hashToBool 40 k) (i.pair hashToU128 41 k)
    (i.pair hashToFinQ1 42 k) (i.pair hashToFinQ1 43 k) (i.pair hashToFinQ1 44 k)

@[expose] def trioPartyDaBits (i : TrioPartyInit) (r1L : TrioRound1Msg) (r2L : TrioRound2Msg) :
    Array DaBitShare :=
  Array.ofFn (n := trioDaBitCount i.session.reserve) fun k => trioPartyDaBit i r1L r2L k.val

/-- Mask candidate `c` from 61 consecutive daBits: the weighted `𝔽_{Q1}` share and the 61 bits. -/
@[expose] def trioMaskFromDaBits (ds : Array DaBitShare) (c : Nat) : BitMask61Share :=
  ⟨weightedQ1Sum 61 (fun k => (ds[GAP_COUNT + c * 61 + k]!).q1Share),
   Array.ofFn (n := 61) fun k => (ds[GAP_COUNT + c * 61 + k.val]!).bit⟩

/-- Bit `k` of the mask the three seats' shares reconstruct. -/
@[expose] def trioMaskBits (m0 m1 m2 : BitMask61Share) (k : Nat) : Bool :=
  xor (xor (m0.bits[k]!.share) (m1.bits[k]!.share)) (m2.bits[k]!.share)

/-- Round-3 public vote: one `< Q1` flag per mask candidate, never the mask bits. -/
structure TrioRangeVote where
  inRangeBits : Array Bool

/-- What the authenticated `lt_const(·, Q1)` comparison opens (the circuit
`aurora_dealerless_trio::LtQ1Circuit` evaluates on MAC'd shares): the single flag per candidate. -/
@[expose] def trioRangeVote (d0 d1 d2 : Array DaBitShare) (nCand : Nat) : TrioRangeVote :=
  ⟨Array.ofFn (n := nCand) fun c =>
    ltConstBits 61 (trioMaskBits (trioMaskFromDaBits d0 c.val) (trioMaskFromDaBits d1 c.val)
      (trioMaskFromDaBits d2 c.val)) Q1⟩

/-- The first `need` candidates voted in range, or `none` when fewer exist (the seats abort). -/
@[expose] def trioAcceptedCandidates (vote : TrioRangeVote) (need : Nat) : Option (Array Nat) :=
  let acc := ((List.range vote.inRangeBits.size).filter fun c => vote.inRangeBits[c]!).take need
  if acc.length = need then some acc.toArray else none

/-- One seat's authenticated Beaver triple from its RSS views. -/
@[expose] def tripleSeat (aV bV cV : Bool × Bool) (deltaV : BitVec 128 × BitVec 128)
    (padA padB padC : Bool × Bool) (padMA padMB padMC : BitVec 128 × BitVec 128) : BeaverTripleShare :=
  ⟨⟨trioRerandAdditiveParty gf2RingModel aV padA,
    trioLocalMulGf128Party deltaV (boolToBv128 aV.1, boolToBv128 aV.2) padMA⟩,
   ⟨trioRerandAdditiveParty gf2RingModel bV padB,
    trioLocalMulGf128Party deltaV (boolToBv128 bV.1, boolToBv128 bV.2) padMB⟩,
   ⟨trioRerandAdditiveParty gf2RingModel cV padC,
    trioLocalMulGf128Party deltaV (boolToBv128 cV.1, boolToBv128 cV.2) padMC⟩⟩

@[expose] def trioPartyTriple (i : TrioPartyInit) (r1L : TrioRound1Msg) (k : Nat) : BeaverTripleShare :=
  tripleSeat (i.pair hashToBool 10 k) (i.pair hashToBool 11 k) (trioBeaverCPart i k, r1L.beaverC[k]!)
    (trioDeltaView i) (i.pair hashToBool 50 k) (i.pair hashToBool 51 k) (i.pair hashToBool 52 k)
    (i.pair hashToU128 53 k) (i.pair hashToU128 54 k) (i.pair hashToU128 55 k)

@[expose] def trioDeltaAdditive (i : TrioPartyInit) : BitVec 128 :=
  let pad := i.pair hashToU128 30 0
  (trioDeltaView i).1 ^^^ pad.1 ^^^ pad.2

@[expose] def trioAlpha0Additive (i : TrioPartyInit) : Nat :=
  (trioRerandAdditiveParty fpQ1RingModel (trioAlpha0View i) (i.pair hashToFinQ1 31 0)).val

@[expose] def trioAlpha1Additive (i : TrioPartyInit) : Nat :=
  (trioRerandAdditiveParty fpQ1RingModel (trioAlpha1View i) (i.pair hashToFinQ1 32 0)).val

/-- The seat's single-use preprocessing: MAC key shares, the 127 gap masks and the 4 (or 5) terminal
masks from the accepted candidates, the first 127 daBits, and both triple pools. -/
@[expose] def trioPartyPrep (i : TrioPartyInit) (r1L : TrioRound1Msg) (ds : Array DaBitShare)
    (acc : Array Nat) : ZeroLeakSeatPrep :=
  { seat := i.session.roster[i.partyIdx.val]!
    isLead := i.partyIdx.val == 0
    deltaMac := trioDeltaAdditive i
    alphaQ1_0 := trioAlpha0Additive i
    alphaQ1_1 := trioAlpha1Additive i
    gapMasks := Array.ofFn (n := GAP_COUNT) fun m => trioMaskFromDaBits ds acc[m.val]!
    daBits := Array.ofFn (n := GAP_COUNT) fun k => ds[k.val]!
    termMasks := Array.ofFn (n := trioTermCount i.session.reserve) fun t =>
      trioMaskFromDaBits ds acc[GAP_COUNT + t.val]!
    phase1Triples := Array.ofFn (n := i.session.nP1) fun k => trioPartyTriple i r1L k.val
    phase2Triples := Array.ofFn (n := i.session.nP2) fun k => trioPartyTriple i r1L (i.session.nP1 + k.val) }

/-- The seat's `ZLSTK001` stock holding its one explicit entry. -/
@[expose] def trioPartyAssemble (i : TrioPartyInit) (r1L : TrioRound1Msg) (ds : Array DaBitShare)
    (acc : Array Nat) : ZeroLeakSeatStock :=
  ⟨i.session.roster[i.partyIdx.val]!, i.session.reserve, i.session.nP1, i.session.nP2,
   #[⟨i.session.roster, i.session.slotIdx, trioPartyPrep i r1L ds acc⟩]⟩

@[expose] def trioParty0 (sess : TrioSession) (s01 _s12 s20 : ByteArray) : TrioPartyInit :=
  ⟨⟨0, by decide⟩, sess, s01, s20⟩
@[expose] def trioParty1 (sess : TrioSession) (s01 s12 _s20 : ByteArray) : TrioPartyInit :=
  ⟨⟨1, by decide⟩, sess, s12, s01⟩
@[expose] def trioParty2 (sess : TrioSession) (_s01 s12 s20 : ByteArray) : TrioPartyInit :=
  ⟨⟨2, by decide⟩, sess, s20, s12⟩

/-- Run the three isolated seats. Seat `p` is built from its own two seeds only and reads only the
Round-1 and Round-2 reshares of seat `p - 1`; the one joint step is the public range vote. -/
@[expose] def runTrioPreprocessing (sess : TrioSession) (s01 s12 s20 : ByteArray) :
    Option (ZeroLeakSeatStock × ZeroLeakSeatStock × ZeroLeakSeatStock) :=
  let i0 := trioParty0 sess s01 s12 s20
  let i1 := trioParty1 sess s01 s12 s20
  let i2 := trioParty2 sess s01 s12 s20
  let m0 := trioPartyRound1 i0
  let m1 := trioPartyRound1 i1
  let m2 := trioPartyRound1 i2
  let r0 := trioPartyRound2 i0 m2
  let r1 := trioPartyRound2 i1 m0
  let r2 := trioPartyRound2 i2 m1
  let d0 := trioPartyDaBits i0 m2 r2
  let d1 := trioPartyDaBits i1 m0 r0
  let d2 := trioPartyDaBits i2 m1 r1
  match trioAcceptedCandidates (trioRangeVote d0 d1 d2 (trioCandCount sess.reserve))
      (trioMaskCount sess.reserve) with
  | none => none
  | some acc => some (trioPartyAssemble i0 m2 d0 acc, trioPartyAssemble i1 m0 d1 acc,
      trioPartyAssemble i2 m1 d2 acc)

/-! ### Soundness of the Three Seats' Outputs for Arbitrary Seeds -/

/-- Three seats' shares of one authenticated bit satisfy `∑ mac = Δ · ∑ share`. -/
@[expose] def TrioAuthOk (delta : BitVec 128) (a0 a1 a2 : AuthBit) : Prop :=
  a0.mac ^^^ a1.mac ^^^ a2.mac = gf128Mul delta (boolToBv128 (xor (xor a0.share a1.share) a2.share))

@[expose] def TrioTripleOk (delta : BitVec 128) (t0 t1 t2 : BeaverTripleShare) : Prop :=
  TrioAuthOk delta t0.a t1.a t2.a ∧ TrioAuthOk delta t0.b t1.b t2.b ∧ TrioAuthOk delta t0.c t1.c t2.c ∧
  xor (xor t0.c.share t1.c.share) t2.c.share =
    (xor (xor t0.a.share t1.a.share) t2.a.share && xor (xor t0.b.share t1.b.share) t2.b.share)

@[expose] def TrioDaBitOk (delta : BitVec 128) (alpha0 alpha1 : Nat) (d0 d1 d2 : DaBitShare) : Prop :=
  TrioAuthOk delta d0.bit d1.bit d2.bit ∧
  (d0.q1Share + d1.q1Share + d2.q1Share) % Q1 = (xor (xor d0.bit.share d1.bit.share) d2.bit.share).toNat ∧
  (d0.q1Mac0 + d1.q1Mac0 + d2.q1Mac0) % Q1 =
    ((xor (xor d0.bit.share d1.bit.share) d2.bit.share).toNat * alpha0) % Q1 ∧
  (d0.q1Mac1 + d1.q1Mac1 + d2.q1Mac1) % Q1 =
    ((xor (xor d0.bit.share d1.bit.share) d2.bit.share).toNat * alpha1) % Q1

/-- Three seats' shares of one mask: 61 authenticated bits encoding `R < Q1`, and `𝔽_{Q1}` shares
summing to that same `R` (no wraparound). -/
@[expose] def TrioMaskOk (delta : BitVec 128) (m0 m1 m2 : BitMask61Share) : Prop :=
  m0.bits.size = 61 ∧ m1.bits.size = 61 ∧ m2.bits.size = 61 ∧
  (∀ k < 61, TrioAuthOk delta m0.bits[k]! m1.bits[k]! m2.bits[k]!) ∧
  bitsToNat 61 (trioMaskBits m0 m1 m2) < Q1 ∧
  (m0.valueQ1 + m1.valueQ1 + m2.valueQ1) % Q1 = bitsToNat 61 (trioMaskBits m0 m1 m2)

/-- Everything the clearing consumes from three seats' preprocessing, under the MAC keys the seats'
own key shares reconstruct. -/
@[expose] def TrioPrepSound (p0 p1 p2 : ZeroLeakSeatPrep) (termCount nP1 nP2 : Nat) : Prop :=
  let delta := p0.deltaMac ^^^ p1.deltaMac ^^^ p2.deltaMac
  let alpha0 := (p0.alphaQ1_0 + p1.alphaQ1_0 + p2.alphaQ1_0) % Q1
  let alpha1 := (p0.alphaQ1_1 + p1.alphaQ1_1 + p2.alphaQ1_1) % Q1
  (p0.gapMasks.size = GAP_COUNT ∧ p1.gapMasks.size = GAP_COUNT ∧ p2.gapMasks.size = GAP_COUNT) ∧
  (p0.termMasks.size = termCount ∧ p1.termMasks.size = termCount ∧ p2.termMasks.size = termCount) ∧
  (p0.daBits.size = GAP_COUNT ∧ p1.daBits.size = GAP_COUNT ∧ p2.daBits.size = GAP_COUNT) ∧
  (p0.phase1Triples.size = nP1 ∧ p1.phase1Triples.size = nP1 ∧ p2.phase1Triples.size = nP1) ∧
  (p0.phase2Triples.size = nP2 ∧ p1.phase2Triples.size = nP2 ∧ p2.phase2Triples.size = nP2) ∧
  (∀ m < GAP_COUNT, TrioMaskOk delta p0.gapMasks[m]! p1.gapMasks[m]! p2.gapMasks[m]!) ∧
  (∀ t < termCount, TrioMaskOk delta p0.termMasks[t]! p1.termMasks[t]! p2.termMasks[t]!) ∧
  (∀ k < GAP_COUNT, TrioDaBitOk delta alpha0 alpha1 p0.daBits[k]! p1.daBits[k]! p2.daBits[k]!) ∧
  (∀ k < nP1, TrioTripleOk delta p0.phase1Triples[k]! p1.phase1Triples[k]! p2.phase1Triples[k]!) ∧
  (∀ k < nP2, TrioTripleOk delta p0.phase2Triples[k]! p1.phase2Triples[k]! p2.phase2Triples[k]!)

/-- RSS value whose three components are the three pairwise streams' blocks at `(tag, ctr)`. -/
@[expose] def trioStreamRss {α : Type} (g : Hash256 → α) (sess : TrioSession) (s01 s12 s20 : ByteArray)
    (tag ctr : Nat) : TrioRss α :=
  ⟨g (pairwiseHash (trioPairCtx 0 1 sess) s01 tag ctr), g (pairwiseHash (trioPairCtx 1 2 sess) s12 tag ctr),
   g (pairwiseHash (trioPairCtx 2 0 sess) s20 tag ctr)⟩

private theorem ofFn_getElem! {α : Type} [Inhabited α] {n : Nat} (f : Fin n → α) (k : Nat) (h : k < n) :
    (Array.ofFn f)[k]! = f ⟨k, h⟩ := by
  simp [h]

private theorem round1_beaverC (i : TrioPartyInit) (k : Nat) (hk : k < i.nBeaver) :
    (trioPartyRound1 i).beaverC[k]! = trioBeaverCPart i k :=
  ofFn_getElem! (fun (k : Fin i.nBeaver) => trioBeaverCPart i k.val) k hk

private theorem round1_dabitP1 (i : TrioPartyInit) (k : Nat) (hk : k < trioDaBitCount i.session.reserve) :
    (trioPartyRound1 i).dabitP1[k]! = trioDaP1Part i k :=
  ofFn_getElem! (fun (k : Fin (trioDaBitCount i.session.reserve)) => trioDaP1Part i k.val) k hk

private theorem round2_dabitP2 (i : TrioPartyInit) (r1L : TrioRound1Msg) (k : Nat)
    (hk : k < trioDaBitCount i.session.reserve) :
    (trioPartyRound2 i r1L).dabitP2[k]! = trioDaP2Part i r1L k :=
  ofFn_getElem! (fun (k : Fin (trioDaBitCount i.session.reserve)) => trioDaP2Part i r1L k.val) k hk

private theorem daBits_getElem! (i : TrioPartyInit) (r1L : TrioRound1Msg) (r2L : TrioRound2Msg) (k : Nat)
    (hk : k < trioDaBitCount i.session.reserve) :
    (trioPartyDaBits i r1L r2L)[k]! = trioPartyDaBit i r1L r2L k :=
  ofFn_getElem! (fun (k : Fin (trioDaBitCount i.session.reserve)) => trioPartyDaBit i r1L r2L k.val) k hk

private theorem xor3_pad_cancel (x y z a b c : BitVec 128) :
    (a ^^^ x ^^^ z) ^^^ (b ^^^ y ^^^ x) ^^^ (c ^^^ z ^^^ y) = a ^^^ b ^^^ c := by
  calc (a ^^^ x ^^^ z) ^^^ (b ^^^ y ^^^ x) ^^^ (c ^^^ z ^^^ y)
      = (a ^^^ b ^^^ c) ^^^ ((x ^^^ x) ^^^ (y ^^^ y) ^^^ (z ^^^ z)) := by ac_rfl
    _ = a ^^^ b ^^^ c := by simp [BitVec.xor_self]

/-- Three seats' triples built from RSS views are authenticated triples under `Δ = Δ01 ⊕ Δ12 ⊕ Δ20`. -/
theorem tripleSeat_trio_ok (a b padC padA padB padCs : TrioRss Bool)
    (delta padMA padMB padMC : TrioRss (BitVec 128)) :
    let c : TrioRss Bool :=
      ⟨trioLocalMulParty gf2RingModel (a.view ⟨0, by decide⟩) (b.view ⟨0, by decide⟩) (padC.view ⟨0, by decide⟩),
       trioLocalMulParty gf2RingModel (a.view ⟨1, by decide⟩) (b.view ⟨1, by decide⟩) (padC.view ⟨1, by decide⟩),
       trioLocalMulParty gf2RingModel (a.view ⟨2, by decide⟩) (b.view ⟨2, by decide⟩) (padC.view ⟨2, by decide⟩)⟩
    let t (p : Fin 3) := tripleSeat (a.view p) (b.view p) (c.view p) (delta.view p) (padA.view p)
      (padB.view p) (padCs.view p) (padMA.view p) (padMB.view p) (padMC.view p)
    TrioTripleOk (delta.s01 ^^^ delta.s12 ^^^ delta.s20) (t ⟨0, by decide⟩) (t ⟨1, by decide⟩) (t ⟨2, by decide⟩) := by
  intro c t
  have hShare : ∀ (x pad : TrioRss Bool),
      xor (xor (trioRerandAdditiveParty gf2RingModel (x.view ⟨0, by decide⟩) (pad.view ⟨0, by decide⟩))
        (trioRerandAdditiveParty gf2RingModel (x.view ⟨1, by decide⟩) (pad.view ⟨1, by decide⟩)))
        (trioRerandAdditiveParty gf2RingModel (x.view ⟨2, by decide⟩) (pad.view ⟨2, by decide⟩)) =
      xor (xor x.s01 x.s12) x.s20 :=
    fun x pad => trioRerandAdditive_sum_eq gf2RingModel x pad
  have hMac : ∀ (x : TrioRss Bool) (padM : TrioRss (BitVec 128)) (pad : TrioRss Bool),
      TrioAuthOk (delta.s01 ^^^ delta.s12 ^^^ delta.s20)
        ⟨trioRerandAdditiveParty gf2RingModel (x.view ⟨0, by decide⟩) (pad.view ⟨0, by decide⟩),
          trioLocalMulGf128Party (delta.view ⟨0, by decide⟩)
            (boolToBv128 (x.view ⟨0, by decide⟩).1, boolToBv128 (x.view ⟨0, by decide⟩).2) (padM.view ⟨0, by decide⟩)⟩
        ⟨trioRerandAdditiveParty gf2RingModel (x.view ⟨1, by decide⟩) (pad.view ⟨1, by decide⟩),
          trioLocalMulGf128Party (delta.view ⟨1, by decide⟩)
            (boolToBv128 (x.view ⟨1, by decide⟩).1, boolToBv128 (x.view ⟨1, by decide⟩).2) (padM.view ⟨1, by decide⟩)⟩
        ⟨trioRerandAdditiveParty gf2RingModel (x.view ⟨2, by decide⟩) (pad.view ⟨2, by decide⟩),
          trioLocalMulGf128Party (delta.view ⟨2, by decide⟩)
            (boolToBv128 (x.view ⟨2, by decide⟩).1, boolToBv128 (x.view ⟨2, by decide⟩).2) (padM.view ⟨2, by decide⟩)⟩ := by
    intro x padM pad
    unfold TrioAuthOk
    dsimp only
    rw [hShare x pad]
    have h := trioLocalMul_gf128_sum_eq delta ⟨boolToBv128 x.s01, boolToBv128 x.s12, boolToBv128 x.s20⟩ padM
    rw [boolToBv128_xor, boolToBv128_xor] at h
    exact h
  refine ⟨hMac a padMA padA, hMac b padMB padB, hMac c padMC padCs, ?_⟩
  change xor (xor (trioRerandAdditiveParty gf2RingModel (c.view ⟨0, by decide⟩) (padCs.view ⟨0, by decide⟩))
      (trioRerandAdditiveParty gf2RingModel (c.view ⟨1, by decide⟩) (padCs.view ⟨1, by decide⟩)))
      (trioRerandAdditiveParty gf2RingModel (c.view ⟨2, by decide⟩) (padCs.view ⟨2, by decide⟩)) =
    (xor (xor (trioRerandAdditiveParty gf2RingModel (a.view ⟨0, by decide⟩) (padA.view ⟨0, by decide⟩))
      (trioRerandAdditiveParty gf2RingModel (a.view ⟨1, by decide⟩) (padA.view ⟨1, by decide⟩)))
      (trioRerandAdditiveParty gf2RingModel (a.view ⟨2, by decide⟩) (padA.view ⟨2, by decide⟩)) &&
     xor (xor (trioRerandAdditiveParty gf2RingModel (b.view ⟨0, by decide⟩) (padB.view ⟨0, by decide⟩))
      (trioRerandAdditiveParty gf2RingModel (b.view ⟨1, by decide⟩) (padB.view ⟨1, by decide⟩)))
      (trioRerandAdditiveParty gf2RingModel (b.view ⟨2, by decide⟩) (padB.view ⟨2, by decide⟩)))
  rw [hShare c padCs, hShare a padA, hShare b padB]
  exact trioLocalMul_gf2_sum_eq a b padC

/-- Three seats' daBits built from RSS views satisfy every daBit invariant. -/
theorem dabitSeat_trio_ok
    (b : TrioRss Bool) (delta : TrioRss (BitVec 128))
    (alpha0 alpha1 : TrioRss (Fin Q1))
    (padP1 padP2 padQ1Share padMac0 padMac1 : TrioRss (Fin Q1))
    (padBit : TrioRss Bool) (padBitMac : TrioRss (BitVec 128)) :
    let Bq1 := dabitStep2Rss b padP1 padP2
    let d (p : Fin 3) := dabitSeat (b.view p) (Bq1.view p) (delta.view p) (alpha0.view p) (alpha1.view p)
      (padBit.view p) (padBitMac.view p) (padQ1Share.view p) (padMac0.view p) (padMac1.view p)
    TrioDaBitOk (delta.s01 ^^^ delta.s12 ^^^ delta.s20) (alpha0.reconstruct fpQ1RingModel).val
      (alpha1.reconstruct fpQ1RingModel).val (d ⟨0, by decide⟩) (d ⟨1, by decide⟩) (d ⟨2, by decide⟩) := by
  intro Bq1 d
  have h := dabit_xor_lift_q1_exact b delta alpha0 alpha1 padP1 padP2 padQ1Share padMac0 padMac1 padBit padBitMac
  dsimp only [mkDealerlessDaBitTrio] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold TrioAuthOk
    change _ = gf128Mul _ (boolToBv128 (xor (xor
      (trioRerandAdditiveParty gf2RingModel (b.view ⟨0, by decide⟩) (padBit.view ⟨0, by decide⟩))
      (trioRerandAdditiveParty gf2RingModel (b.view ⟨1, by decide⟩) (padBit.view ⟨1, by decide⟩)))
      (trioRerandAdditiveParty gf2RingModel (b.view ⟨2, by decide⟩) (padBit.view ⟨2, by decide⟩))))
    rw [h1]
    exact h3
  · change _ = (xor (xor
      (trioRerandAdditiveParty gf2RingModel (b.view ⟨0, by decide⟩) (padBit.view ⟨0, by decide⟩))
      (trioRerandAdditiveParty gf2RingModel (b.view ⟨1, by decide⟩) (padBit.view ⟨1, by decide⟩)))
      (trioRerandAdditiveParty gf2RingModel (b.view ⟨2, by decide⟩) (padBit.view ⟨2, by decide⟩))).toNat
    rw [h1]
    exact h2
  · change _ = ((xor (xor
      (trioRerandAdditiveParty gf2RingModel (b.view ⟨0, by decide⟩) (padBit.view ⟨0, by decide⟩))
      (trioRerandAdditiveParty gf2RingModel (b.view ⟨1, by decide⟩) (padBit.view ⟨1, by decide⟩)))
      (trioRerandAdditiveParty gf2RingModel (b.view ⟨2, by decide⟩) (padBit.view ⟨2, by decide⟩))).toNat * _) % Q1
    rw [h1]
    exact h4
  · change _ = ((xor (xor
      (trioRerandAdditiveParty gf2RingModel (b.view ⟨0, by decide⟩) (padBit.view ⟨0, by decide⟩))
      (trioRerandAdditiveParty gf2RingModel (b.view ⟨1, by decide⟩) (padBit.view ⟨1, by decide⟩)))
      (trioRerandAdditiveParty gf2RingModel (b.view ⟨2, by decide⟩) (padBit.view ⟨2, by decide⟩))).toNat * _) % Q1
    rw [h1]
    exact h5

/-- `Δ` as the three pairwise streams reconstruct it. -/
@[expose] def trioStreamDelta (sess : TrioSession) (s01 s12 s20 : ByteArray) : BitVec 128 :=
  let d := trioStreamRss hashToU128 sess s01 s12 s20 1 0
  d.s01 ^^^ d.s12 ^^^ d.s20

/-- Seat `0`'s daBits: built from `(s01, s20)` and seat `2`'s two reshares. -/
@[expose] def trioSeatDaBits0 (sess : TrioSession) (s01 s12 s20 : ByteArray) : Array DaBitShare :=
  trioPartyDaBits (trioParty0 sess s01 s12 s20) (trioPartyRound1 (trioParty2 sess s01 s12 s20))
    (trioPartyRound2 (trioParty2 sess s01 s12 s20) (trioPartyRound1 (trioParty1 sess s01 s12 s20)))

/-- Seat `1`'s daBits: built from `(s12, s01)` and seat `0`'s two reshares. -/
@[expose] def trioSeatDaBits1 (sess : TrioSession) (s01 s12 s20 : ByteArray) : Array DaBitShare :=
  trioPartyDaBits (trioParty1 sess s01 s12 s20) (trioPartyRound1 (trioParty0 sess s01 s12 s20))
    (trioPartyRound2 (trioParty0 sess s01 s12 s20) (trioPartyRound1 (trioParty2 sess s01 s12 s20)))

/-- Seat `2`'s daBits: built from `(s20, s12)` and seat `1`'s two reshares. -/
@[expose] def trioSeatDaBits2 (sess : TrioSession) (s01 s12 s20 : ByteArray) : Array DaBitShare :=
  trioPartyDaBits (trioParty2 sess s01 s12 s20) (trioPartyRound1 (trioParty1 sess s01 s12 s20))
    (trioPartyRound2 (trioParty1 sess s01 s12 s20) (trioPartyRound1 (trioParty0 sess s01 s12 s20)))

private theorem runTrioPreprocessing_eq (sess : TrioSession) (s01 s12 s20 : ByteArray) :
    runTrioPreprocessing sess s01 s12 s20 =
      match trioAcceptedCandidates
          (trioRangeVote (trioSeatDaBits0 sess s01 s12 s20) (trioSeatDaBits1 sess s01 s12 s20)
            (trioSeatDaBits2 sess s01 s12 s20) (trioCandCount sess.reserve)) (trioMaskCount sess.reserve) with
      | none => none
      | some acc => some
          (trioPartyAssemble (trioParty0 sess s01 s12 s20) (trioPartyRound1 (trioParty2 sess s01 s12 s20))
              (trioSeatDaBits0 sess s01 s12 s20) acc,
           trioPartyAssemble (trioParty1 sess s01 s12 s20) (trioPartyRound1 (trioParty0 sess s01 s12 s20))
              (trioSeatDaBits1 sess s01 s12 s20) acc,
           trioPartyAssemble (trioParty2 sess s01 s12 s20) (trioPartyRound1 (trioParty1 sess s01 s12 s20))
              (trioSeatDaBits2 sess s01 s12 s20) acc) :=
  rfl

private theorem assemble_prep (i : TrioPartyInit) (r1L : TrioRound1Msg) (ds : Array DaBitShare)
    (acc : Array Nat) : (trioPartyAssemble i r1L ds acc).entries[0]!.prep = trioPartyPrep i r1L ds acc :=
  rfl

private theorem prep_gapMasks (i : TrioPartyInit) (r1L : TrioRound1Msg) (ds : Array DaBitShare)
    (acc : Array Nat) (m : Nat) (hm : m < GAP_COUNT) :
    (trioPartyPrep i r1L ds acc).gapMasks[m]! = trioMaskFromDaBits ds acc[m]! :=
  ofFn_getElem! (fun (m : Fin GAP_COUNT) => trioMaskFromDaBits ds acc[m.val]!) m hm

private theorem prep_termMasks (i : TrioPartyInit) (r1L : TrioRound1Msg) (ds : Array DaBitShare)
    (acc : Array Nat) (t : Nat) (ht : t < trioTermCount i.session.reserve) :
    (trioPartyPrep i r1L ds acc).termMasks[t]! = trioMaskFromDaBits ds acc[GAP_COUNT + t]! :=
  ofFn_getElem! (fun (t : Fin (trioTermCount i.session.reserve)) => trioMaskFromDaBits ds acc[GAP_COUNT + t.val]!)
    t ht

private theorem prep_daBits (i : TrioPartyInit) (r1L : TrioRound1Msg) (ds : Array DaBitShare)
    (acc : Array Nat) (k : Nat) (hk : k < GAP_COUNT) :
    (trioPartyPrep i r1L ds acc).daBits[k]! = ds[k]! :=
  ofFn_getElem! (fun (k : Fin GAP_COUNT) => ds[k.val]!) k hk

private theorem prep_phase1 (i : TrioPartyInit) (r1L : TrioRound1Msg) (ds : Array DaBitShare)
    (acc : Array Nat) (k : Nat) (hk : k < i.session.nP1) :
    (trioPartyPrep i r1L ds acc).phase1Triples[k]! = trioPartyTriple i r1L k :=
  ofFn_getElem! (fun (k : Fin i.session.nP1) => trioPartyTriple i r1L k.val) k hk

private theorem prep_phase2 (i : TrioPartyInit) (r1L : TrioRound1Msg) (ds : Array DaBitShare)
    (acc : Array Nat) (k : Nat) (hk : k < i.session.nP2) :
    (trioPartyPrep i r1L ds acc).phase2Triples[k]! = trioPartyTriple i r1L (i.session.nP1 + k) :=
  ofFn_getElem! (fun (k : Fin i.session.nP2) => trioPartyTriple i r1L (i.session.nP1 + k.val)) k hk

private theorem prep_deltaMac (i : TrioPartyInit) (r1L : TrioRound1Msg) (ds : Array DaBitShare)
    (acc : Array Nat) : (trioPartyPrep i r1L ds acc).deltaMac = trioDeltaAdditive i := rfl

private theorem prep_alpha0 (i : TrioPartyInit) (r1L : TrioRound1Msg) (ds : Array DaBitShare)
    (acc : Array Nat) : (trioPartyPrep i r1L ds acc).alphaQ1_0 = trioAlpha0Additive i := rfl

private theorem prep_alpha1 (i : TrioPartyInit) (r1L : TrioRound1Msg) (ds : Array DaBitShare)
    (acc : Array Nat) : (trioPartyPrep i r1L ds acc).alphaQ1_1 = trioAlpha1Additive i := rfl

private theorem trioAcceptedCandidates_spec (vote : TrioRangeVote) (need : Nat) (acc : Array Nat)
    (h : trioAcceptedCandidates vote need = some acc) :
    acc.size = need ∧
    ∀ j < acc.size, acc[j]! < vote.inRangeBits.size ∧ vote.inRangeBits[acc[j]!]! = true := by
  unfold trioAcceptedCandidates at h
  dsimp only at h
  split at h
  · rename_i hlen
    injection h with h
    subst h
    refine ⟨by simpa using hlen, ?_⟩
    intro j hj
    have hj' : j < (((List.range vote.inRangeBits.size).filter fun c => vote.inRangeBits[c]!).take need).length := by
      simpa using hj
    have hget : (((List.range vote.inRangeBits.size).filter fun c => vote.inRangeBits[c]!).take need).toArray[j]! =
        (((List.range vote.inRangeBits.size).filter fun c => vote.inRangeBits[c]!).take need)[j] := by
      simp [List.getElem?_eq_getElem hj']
    rw [hget]
    have hmem := List.mem_of_mem_take (List.getElem_mem hj')
    rw [List.mem_filter, List.mem_range] at hmem
    exact hmem
  · cases h

section Seats
variable (sess : TrioSession) (s01 s12 s20 : ByteArray)

private theorem trio_delta_sum :
    trioDeltaAdditive (trioParty0 sess s01 s12 s20) ^^^ trioDeltaAdditive (trioParty1 sess s01 s12 s20) ^^^
      trioDeltaAdditive (trioParty2 sess s01 s12 s20) = trioStreamDelta sess s01 s12 s20 := by
  have h := xor3_pad_cancel (trioStreamRss hashToU128 sess s01 s12 s20 30 0).s01
    (trioStreamRss hashToU128 sess s01 s12 s20 30 0).s12 (trioStreamRss hashToU128 sess s01 s12 s20 30 0).s20
    (trioStreamRss hashToU128 sess s01 s12 s20 1 0).s01 (trioStreamRss hashToU128 sess s01 s12 s20 1 0).s12
    (trioStreamRss hashToU128 sess s01 s12 s20 1 0).s20
  unfold trioDeltaAdditive trioStreamDelta
  dsimp only
  exact h

private theorem trio_alpha0_sum :
    (trioAlpha0Additive (trioParty0 sess s01 s12 s20) + trioAlpha0Additive (trioParty1 sess s01 s12 s20) +
      trioAlpha0Additive (trioParty2 sess s01 s12 s20)) % Q1 =
      ((trioStreamRss hashToFinQ1 sess s01 s12 s20 2 0).reconstruct fpQ1RingModel).val := by
  have h := congrArg Fin.val (trioRerandAdditive_sum_eq fpQ1RingModel
    (trioStreamRss hashToFinQ1 sess s01 s12 s20 2 0) (trioStreamRss hashToFinQ1 sess s01 s12 s20 31 0))
  rw [finQ1_add3_val] at h
  exact h

private theorem trio_alpha1_sum :
    (trioAlpha1Additive (trioParty0 sess s01 s12 s20) + trioAlpha1Additive (trioParty1 sess s01 s12 s20) +
      trioAlpha1Additive (trioParty2 sess s01 s12 s20)) % Q1 =
      ((trioStreamRss hashToFinQ1 sess s01 s12 s20 3 0).reconstruct fpQ1RingModel).val := by
  have h := congrArg Fin.val (trioRerandAdditive_sum_eq fpQ1RingModel
    (trioStreamRss hashToFinQ1 sess s01 s12 s20 3 0) (trioStreamRss hashToFinQ1 sess s01 s12 s20 32 0))
  rw [finQ1_add3_val] at h
  exact h

private theorem trio_party_triples_ok (k : Nat) (hk : k < sess.nP1 + sess.nP2) :
    TrioTripleOk (trioStreamDelta sess s01 s12 s20)
      (trioPartyTriple (trioParty0 sess s01 s12 s20) (trioPartyRound1 (trioParty2 sess s01 s12 s20)) k)
      (trioPartyTriple (trioParty1 sess s01 s12 s20) (trioPartyRound1 (trioParty0 sess s01 s12 s20)) k)
      (trioPartyTriple (trioParty2 sess s01 s12 s20) (trioPartyRound1 (trioParty1 sess s01 s12 s20)) k) := by
  unfold trioPartyTriple
  rw [round1_beaverC (trioParty0 sess s01 s12 s20) k hk, round1_beaverC (trioParty1 sess s01 s12 s20) k hk,
    round1_beaverC (trioParty2 sess s01 s12 s20) k hk]
  exact tripleSeat_trio_ok (trioStreamRss hashToBool sess s01 s12 s20 10 k)
    (trioStreamRss hashToBool sess s01 s12 s20 11 k) (trioStreamRss hashToBool sess s01 s12 s20 12 k)
    (trioStreamRss hashToBool sess s01 s12 s20 50 k) (trioStreamRss hashToBool sess s01 s12 s20 51 k)
    (trioStreamRss hashToBool sess s01 s12 s20 52 k) (trioStreamRss hashToU128 sess s01 s12 s20 1 0)
    (trioStreamRss hashToU128 sess s01 s12 s20 53 k) (trioStreamRss hashToU128 sess s01 s12 s20 54 k)
    (trioStreamRss hashToU128 sess s01 s12 s20 55 k)

private theorem trio_party_dabits_ok (k : Nat) (hk : k < trioDaBitCount sess.reserve) :
    TrioDaBitOk (trioStreamDelta sess s01 s12 s20)
      ((trioStreamRss hashToFinQ1 sess s01 s12 s20 2 0).reconstruct fpQ1RingModel).val
      ((trioStreamRss hashToFinQ1 sess s01 s12 s20 3 0).reconstruct fpQ1RingModel).val
      (trioSeatDaBits0 sess s01 s12 s20)[k]! (trioSeatDaBits1 sess s01 s12 s20)[k]!
      (trioSeatDaBits2 sess s01 s12 s20)[k]! := by
  unfold trioSeatDaBits0 trioSeatDaBits1 trioSeatDaBits2
  rw [daBits_getElem! (trioParty0 sess s01 s12 s20) _ _ k hk, daBits_getElem! (trioParty1 sess s01 s12 s20) _ _ k hk,
    daBits_getElem! (trioParty2 sess s01 s12 s20) _ _ k hk]
  unfold trioPartyDaBit trioDaBq1View
  rw [round2_dabitP2 (trioParty2 sess s01 s12 s20) _ k hk, round2_dabitP2 (trioParty0 sess s01 s12 s20) _ k hk,
    round2_dabitP2 (trioParty1 sess s01 s12 s20) _ k hk]
  unfold trioDaP2Part trioDaX1View
  rw [round1_dabitP1 (trioParty0 sess s01 s12 s20) k hk, round1_dabitP1 (trioParty1 sess s01 s12 s20) k hk,
    round1_dabitP1 (trioParty2 sess s01 s12 s20) k hk]
  exact dabitSeat_trio_ok (trioStreamRss hashToBool sess s01 s12 s20 20 k)
    (trioStreamRss hashToU128 sess s01 s12 s20 1 0) (trioStreamRss hashToFinQ1 sess s01 s12 s20 2 0)
    (trioStreamRss hashToFinQ1 sess s01 s12 s20 3 0) (trioStreamRss hashToFinQ1 sess s01 s12 s20 21 k)
    (trioStreamRss hashToFinQ1 sess s01 s12 s20 22 k) (trioStreamRss hashToFinQ1 sess s01 s12 s20 42 k)
    (trioStreamRss hashToFinQ1 sess s01 s12 s20 43 k) (trioStreamRss hashToFinQ1 sess s01 s12 s20 44 k)
    (trioStreamRss hashToBool sess s01 s12 s20 40 k) (trioStreamRss hashToU128 sess s01 s12 s20 41 k)

private theorem trio_party_mask_ok (c : Nat) (hc : c < trioCandCount sess.reserve)
    (hVote : (trioRangeVote (trioSeatDaBits0 sess s01 s12 s20) (trioSeatDaBits1 sess s01 s12 s20)
      (trioSeatDaBits2 sess s01 s12 s20) (trioCandCount sess.reserve)).inRangeBits[c]! = true) :
    TrioMaskOk (trioStreamDelta sess s01 s12 s20)
      (trioMaskFromDaBits (trioSeatDaBits0 sess s01 s12 s20) c)
      (trioMaskFromDaBits (trioSeatDaBits1 sess s01 s12 s20) c)
      (trioMaskFromDaBits (trioSeatDaBits2 sess s01 s12 s20) c) := by
  have hbase : ∀ k < 61, GAP_COUNT + c * 61 + k < trioDaBitCount sess.reserve := by
    intro k hk
    unfold trioDaBitCount
    have : c * 61 + 61 ≤ trioCandCount sess.reserve * 61 := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 61 hc
    omega
  have hD := fun k (hk : k < 61) => trio_party_dabits_ok sess s01 s12 s20 (GAP_COUNT + c * 61 + k) (hbase k hk)
  have hbits : ∀ (ds : Array DaBitShare) (k : Nat), k < 61 →
      (trioMaskFromDaBits ds c).bits[k]! = (ds[GAP_COUNT + c * 61 + k]!).bit :=
    fun ds k hk => ofFn_getElem! (fun (k : Fin 61) => (ds[GAP_COUNT + c * 61 + k.val]!).bit) k hk
  have hmb : ∀ k < 61,
      trioMaskBits (trioMaskFromDaBits (trioSeatDaBits0 sess s01 s12 s20) c)
        (trioMaskFromDaBits (trioSeatDaBits1 sess s01 s12 s20) c)
        (trioMaskFromDaBits (trioSeatDaBits2 sess s01 s12 s20) c) k =
      xor (xor ((trioSeatDaBits0 sess s01 s12 s20)[GAP_COUNT + c * 61 + k]!).bit.share
        ((trioSeatDaBits1 sess s01 s12 s20)[GAP_COUNT + c * 61 + k]!).bit.share)
        ((trioSeatDaBits2 sess s01 s12 s20)[GAP_COUNT + c * 61 + k]!).bit.share := by
    intro k hk
    unfold trioMaskBits
    rw [hbits _ k hk, hbits _ k hk, hbits _ k hk]
  have hlt : bitsToNat 61 (trioMaskBits (trioMaskFromDaBits (trioSeatDaBits0 sess s01 s12 s20) c)
      (trioMaskFromDaBits (trioSeatDaBits1 sess s01 s12 s20) c)
      (trioMaskFromDaBits (trioSeatDaBits2 sess s01 s12 s20) c)) < Q1 := by
    have hv := hVote
    unfold trioRangeVote at hv
    dsimp only at hv
    rw [ofFn_getElem! (fun (c : Fin (trioCandCount sess.reserve)) =>
      ltConstBits 61 (trioMaskBits (trioMaskFromDaBits (trioSeatDaBits0 sess s01 s12 s20) c.val)
        (trioMaskFromDaBits (trioSeatDaBits1 sess s01 s12 s20) c.val)
        (trioMaskFromDaBits (trioSeatDaBits2 sess s01 s12 s20) c.val)) Q1) c hc,
      ltConstBits_eq_decide 61 _ Q1 (by decide)] at hv
    exact of_decide_eq_true hv
  refine ⟨Array.size_ofFn, Array.size_ofFn, Array.size_ofFn, ?_, hlt, ?_⟩
  · intro k hk
    rw [hbits _ k hk, hbits _ k hk, hbits _ k hk]
    exact (hD k hk).1
  · have hw := weightedQ1Sum_three_seats 61
      (fun k => ((trioSeatDaBits0 sess s01 s12 s20)[GAP_COUNT + c * 61 + k]!).q1Share)
      (fun k => ((trioSeatDaBits1 sess s01 s12 s20)[GAP_COUNT + c * 61 + k]!).q1Share)
      (fun k => ((trioSeatDaBits2 sess s01 s12 s20)[GAP_COUNT + c * 61 + k]!).q1Share)
      (trioMaskBits (trioMaskFromDaBits (trioSeatDaBits0 sess s01 s12 s20) c)
        (trioMaskFromDaBits (trioSeatDaBits1 sess s01 s12 s20) c)
        (trioMaskFromDaBits (trioSeatDaBits2 sess s01 s12 s20) c))
      (fun k hk => by rw [hmb k hk]; exact (hD k hk).2.1)
    rw [← Nat.mod_eq_of_lt hlt]
    exact hw

end Seats

/-- **Soundness of the Three Isolated Seats for Arbitrary Seeds**: for EVERY session and EVERY
three pairwise seeds `(s01, s12, s20)`, if the seats finish (at least `127 + termCount` of the
`131 + termCount` candidates are voted `< Q1`; otherwise they abort), the three emitted preps
satisfy `TrioPrepSound`: every gap and terminal mask is 61 MAC'd bits encoding `R < Q1` whose
`𝔽_{Q1}` shares sum to exactly `R`, every shipped daBit is MAC'd in `GF(2^128)` and lifted to
`𝔽_{Q1}` with both `𝔽_{Q1}` MACs, and every phase-1 and phase-2 triple is a MAC'd `c = a ∧ b`, all
under the keys the seats' own `Δ`, `α0`, `α1` shares reconstruct. -/
theorem runTrioPreprocessing_sound (sess : TrioSession) (s01 s12 s20 : ByteArray) :
    match runTrioPreprocessing sess s01 s12 s20 with
    | some (st0, st1, st2) =>
      TrioPrepSound st0.entries[0]!.prep st1.entries[0]!.prep st2.entries[0]!.prep
        (trioTermCount sess.reserve) sess.nP1 sess.nP2
    | none => True := by
  rw [runTrioPreprocessing_eq]
  cases hacc : trioAcceptedCandidates
      (trioRangeVote (trioSeatDaBits0 sess s01 s12 s20) (trioSeatDaBits1 sess s01 s12 s20)
        (trioSeatDaBits2 sess s01 s12 s20) (trioCandCount sess.reserve)) (trioMaskCount sess.reserve) with
  | none => trivial
  | some acc =>
    dsimp only
    obtain ⟨hsize, hacc'⟩ := trioAcceptedCandidates_spec _ _ acc hacc
    have hvsize : (trioRangeVote (trioSeatDaBits0 sess s01 s12 s20) (trioSeatDaBits1 sess s01 s12 s20)
        (trioSeatDaBits2 sess s01 s12 s20) (trioCandCount sess.reserve)).inRangeBits.size =
        trioCandCount sess.reserve := Array.size_ofFn
    have hmask : ∀ j < trioMaskCount sess.reserve,
        TrioMaskOk (trioStreamDelta sess s01 s12 s20)
          (trioMaskFromDaBits (trioSeatDaBits0 sess s01 s12 s20) acc[j]!)
          (trioMaskFromDaBits (trioSeatDaBits1 sess s01 s12 s20) acc[j]!)
          (trioMaskFromDaBits (trioSeatDaBits2 sess s01 s12 s20) acc[j]!) := by
      intro j hj
      obtain ⟨hlt, hv⟩ := hacc' j (by omega)
      exact trio_party_mask_ok sess s01 s12 s20 acc[j]! (by omega) hv
    rw [assemble_prep, assemble_prep, assemble_prep]
    unfold TrioPrepSound
    simp only [prep_deltaMac, prep_alpha0, prep_alpha1]
    rw [trio_delta_sum, trio_alpha0_sum, trio_alpha1_sum]
    refine ⟨⟨Array.size_ofFn, Array.size_ofFn, Array.size_ofFn⟩, ⟨Array.size_ofFn, Array.size_ofFn, Array.size_ofFn⟩,
      ⟨Array.size_ofFn, Array.size_ofFn, Array.size_ofFn⟩, ⟨Array.size_ofFn, Array.size_ofFn, Array.size_ofFn⟩,
      ⟨Array.size_ofFn, Array.size_ofFn, Array.size_ofFn⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro m hm
      rw [prep_gapMasks _ _ _ _ m hm, prep_gapMasks _ _ _ _ m hm, prep_gapMasks _ _ _ _ m hm]
      exact hmask m (by unfold trioMaskCount; omega)
    · intro t ht
      rw [prep_termMasks (trioParty0 sess s01 s12 s20) _ _ _ t ht,
        prep_termMasks (trioParty1 sess s01 s12 s20) _ _ _ t ht,
        prep_termMasks (trioParty2 sess s01 s12 s20) _ _ _ t ht]
      exact hmask (GAP_COUNT + t) (by unfold trioMaskCount; omega)
    · intro k hk
      rw [prep_daBits _ _ _ _ k hk, prep_daBits _ _ _ _ k hk, prep_daBits _ _ _ _ k hk]
      exact trio_party_dabits_ok sess s01 s12 s20 k (by unfold trioDaBitCount; omega)
    · intro k hk
      rw [prep_phase1 (trioParty0 sess s01 s12 s20) _ _ _ k hk,
        prep_phase1 (trioParty1 sess s01 s12 s20) _ _ _ k hk,
        prep_phase1 (trioParty2 sess s01 s12 s20) _ _ _ k hk]
      exact trio_party_triples_ok sess s01 s12 s20 k (by omega)
    · intro k hk
      rw [prep_phase2 (trioParty0 sess s01 s12 s20) _ _ _ k hk,
        prep_phase2 (trioParty1 sess s01 s12 s20) _ _ _ k hk,
        prep_phase2 (trioParty2 sess s01 s12 s20) _ _ _ k hk]
      exact trio_party_triples_ok sess s01 s12 s20 (sess.nP1 + k) (by omega)


/-- Canonical nontrivial 48-order batch (24 buys + 24 sells across diverse ticks, including
massive off-tick buy whales below `p* = 60` and sell whales above `p* = 60`, with fractional
rationing `k_buy ∈ {133, 134}` at `p* = 60`). -/
@[expose] def demo48Orders : List FlowOrderSpec :=
  [ -- 6 off-tick buy whales below p* = 60 (385,000 lots total, must stay invisible!)
    ⟨.buy, 120000, 5⟩, ⟨.buy, 100000, 10⟩, ⟨.buy, 85000, 18⟩,
    ⟨.buy, 40000, 27⟩, ⟨.buy, 25000, 39⟩, ⟨.buy, 15000, 52⟩,
    -- 6 marginal buys at p* = 60 (173 lots total, prime denominator -> 2 clamped candidates)
    ⟨.buy, 19, 60⟩, ⟨.buy, 23, 60⟩, ⟨.buy, 29, 60⟩,
    ⟨.buy, 31, 60⟩, ⟨.buy, 34, 60⟩, ⟨.buy, 37, 60⟩,
    -- 12 in-the-money buys above p* = 60 (410 lots total)
    ⟨.buy, 18, 61⟩, ⟨.buy, 22, 64⟩, ⟨.buy, 27, 68⟩, ⟨.buy, 31, 72⟩,
    ⟨.buy, 35, 77⟩, ⟨.buy, 38, 83⟩, ⟨.buy, 41, 89⟩, ⟨.buy, 44, 95⟩,
    ⟨.buy, 39, 102⟩, ⟨.buy, 36, 110⟩, ⟨.buy, 42, 118⟩, ⟨.buy, 37, 126⟩,
    -- 12 in-the-money sells below p* = 60 (350 lots total)
    ⟨.sell, 21, 2⟩, ⟨.sell, 24, 7⟩, ⟨.sell, 26, 14⟩, ⟨.sell, 29, 21⟩,
    ⟨.sell, 32, 28⟩, ⟨.sell, 28, 33⟩, ⟨.sell, 31, 38⟩, ⟨.sell, 33, 44⟩,
    ⟨.sell, 35, 49⟩, ⟨.sell, 30, 53⟩, ⟨.sell, 29, 56⟩, ⟨.sell, 32, 59⟩,
    -- 6 marginal sells at p* = 60 (150 lots total; S(60) = 500 < D(60) = 583)
    ⟨.sell, 15, 60⟩, ⟨.sell, 20, 60⟩, ⟨.sell, 25, 60⟩,
    ⟨.sell, 28, 60⟩, ⟨.sell, 30, 60⟩, ⟨.sell, 32, 60⟩,
    -- 6 off-tick sell whales above p* = 60 (853,000 lots total, must stay invisible!)
    ⟨.sell, 18000, 65⟩, ⟨.sell, 45000, 79⟩, ⟨.sell, 90000, 92⟩,
    ⟨.sell, 140000, 105⟩, ⟨.sell, 250000, 115⟩, ⟨.sell, 310000, 124⟩ ]

/-- Canonical venue price ladder (`base = 10, step = 2, size = 8`; price at tick 60 is `130`). -/
@[expose] def demoLadder : FlowLadder := ⟨10, 2, 8⟩

/-- Joint closed witness establishing `ValidOrderBatch48`, `ValidFlowLadder`, and
`ZeroLeakOutcome.wireValid` on the canonical 48-order batch with off-tick whale walls. -/
theorem demo48Orders_joint_witness :
    ValidOrderBatch48 demo48Orders ∧
    ValidFlowLadder demoLadder ∧
    (referenceFlowClearing demo48Orders demoLadder false).wireValid := by
  have hBatch : ValidOrderBatch48 demo48Orders := by
    refine ⟨by decide, ?_⟩
    intro o ho
    simp only [demo48Orders, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide⟩
  refine ⟨hBatch, ⟨by decide, by decide, by decide, by decide⟩, ?_⟩
  have hTick : walrasianClearingTick demo48Orders = 60 := by
    have hOpt := (walrasianClearingTick_optimal demo48Orders (fun o ho => (hBatch.2 o ho).1)).2.2.1
    have h59 : 0 < gapAt demo48Orders 59 := by decide
    have h60 : ¬ (0 < gapAt demo48Orders 60) := by decide
    have hgt : 59 < walrasianClearingTick demo48Orders := (hOpt 59 (by decide)).mp h59
    have hle : ¬ (60 < walrasianClearingTick demo48Orders) := fun h =>
      h60 ((hOpt 60 (by decide)).mpr h)
    omega
  have hd60 : buyDemandAt demo48Orders 60 = 583 := by decide
  have hs60 : sellSupplyAt demo48Orders 60 = 500 := by decide
  have hd61 : buyDemandAt demo48Orders 61 = 410 := by decide
  have hs59 : sellSupplyAt demo48Orders 59 = 350 := by decide
  have hEq : referenceFlowClearing demo48Orders demoLadder false =
      ⟨60, 500,
        [⟨⟨60, 130, 8, 133, 256⟩, 127969, 128000⟩,
         ⟨⟨60, 130, 8, 134, 256⟩, 128142, 128000⟩],
        none⟩ := by
    unfold referenceFlowClearing
    simp only [hTick, hd60, hs60, hd61, hs59]
    decide
  rw [hEq]
  refine ⟨by decide, by decide, (fun _ h => by cases h), by decide, ?_⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨by decide, rfl, by decide, by decide⟩

/-- Verify that 3-seat `ZeroLeakSeatPrep` stocks reconstruct valid `delta_mac`, `alpha_q1`,
all 127 `< Q1` `gapMasks`, all 127 `daBits`, all `termMasks`, and all `phase1`/`phase2` triples
with exact SPDZ `GF(2^128)` and `𝔽_{Q1}^2` MACs (used in `AuditMain` and `aurora-flow-clear`). -/
@[expose] def verifyTrioStockConsistency (p0 p1 p2 : ZeroLeakSeatPrep) : Bool := Id.run do
  let delta := p0.deltaMac ^^^ p1.deltaMac ^^^ p2.deltaMac
  let alpha0 := (p0.alphaQ1_0 + p1.alphaQ1_0 + p2.alphaQ1_0) % Q1
  let alpha1 := (p0.alphaQ1_1 + p1.alphaQ1_1 + p2.alphaQ1_1) % Q1
  if delta == 0#128 || alpha0 == 0 || alpha1 == 0 then return false
  let checkAuth (a0 a1 a2 : AuthBit) : Bool × Bool :=
    let b := xor (xor a0.share a1.share) a2.share
    let m := a0.mac ^^^ a1.mac ^^^ a2.mac
    (b, m == gf128Mul delta (boolToBv128 b))
  let checkMask (m0 m1 m2 : BitMask61Share) : Bool := Id.run do
    if m0.bits.size != 61 || m1.bits.size != 61 || m2.bits.size != 61 then return false
    let mut rFromBits : Nat := 0
    for k in [0:61] do
      let (bk, ok) := checkAuth m0.bits[k]! m1.bits[k]! m2.bits[k]!
      if !ok then return false
      if bk then rFromBits := rFromBits + (1 <<< k)
    let rFromQ1 := (m0.valueQ1 + m1.valueQ1 + m2.valueQ1) % Q1
    rFromBits < Q1 && rFromQ1 == rFromBits
  if p0.gapMasks.size != GAP_COUNT || p1.gapMasks.size != GAP_COUNT || p2.gapMasks.size != GAP_COUNT then
    return false
  for m in [0:GAP_COUNT] do
    if !checkMask p0.gapMasks[m]! p1.gapMasks[m]! p2.gapMasks[m]! then return false
  if p0.daBits.size != GAP_COUNT || p1.daBits.size != GAP_COUNT || p2.daBits.size != GAP_COUNT then
    return false
  for i in [0:GAP_COUNT] do
    let d0 := p0.daBits[i]!; let d1 := p1.daBits[i]!; let d2 := p2.daBits[i]!
    let (b, okBit) := checkAuth d0.bit d1.bit d2.bit
    if !okBit then return false
    let q := (d0.q1Share + d1.q1Share + d2.q1Share) % Q1
    let m0 := (d0.q1Mac0 + d1.q1Mac0 + d2.q1Mac0) % Q1
    let m1 := (d0.q1Mac1 + d1.q1Mac1 + d2.q1Mac1) % Q1
    if q != b.toNat || m0 != (b.toNat * alpha0) % Q1 || m1 != (b.toNat * alpha1) % Q1 then
      return false
  if p0.termMasks.size != p1.termMasks.size || p1.termMasks.size != p2.termMasks.size then
    return false
  for i in [0:p0.termMasks.size] do
    if !checkMask p0.termMasks[i]! p1.termMasks[i]! p2.termMasks[i]! then return false
  let checkTriples (ts0 ts1 ts2 : Array BeaverTripleShare) : Bool := Id.run do
    if ts0.size != ts1.size || ts1.size != ts2.size then return false
    for i in [0:ts0.size] do
      let t0 := ts0[i]!; let t1 := ts1[i]!; let t2 := ts2[i]!
      let (a, oka) := checkAuth t0.a t1.a t2.a
      let (b, okb) := checkAuth t0.b t1.b t2.b
      let (c, okc) := checkAuth t0.c t1.c t2.c
      if !oka || !okb || !okc || c != (a && b) then return false
    true
  checkTriples p0.phase1Triples p1.phase1Triples p2.phase1Triples &&
    checkTriples p0.phase2Triples p1.phase2Triples p2.phase2Triples

/-- Build a 32-byte deterministic pairwise test seed from a single label byte (strictly per-pair). -/
@[expose] def mkPairSeed (tag : UInt8) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 32) fun i => UInt8.ofNat ((tag.toNat * 37 + i.val * 13 + 7) % 256))

/-- Run the three isolated seats on the canonical fixture seeds (session: roster `[0, 1, 2]`, slot
`0`, no reserve, `nP1 + nP2` triples) and clear the canonical 48-order batch under the masks
their stocks reconstruct. `none` when the seats abort on too few in-range candidates. -/
@[expose] def runDealerlessTrio48OrderDemo (nP1 nP2 : Nat) :
    Option (ZeroLeakSeatStock × ZeroLeakSeatStock × ZeroLeakSeatStock × ZeroLeakOutcome) :=
  match runTrioPreprocessing ⟨#[0, 1, 2], 0, false, nP1, nP2⟩
      (mkPairSeed 0x11) (mkPairSeed 0x22) (mkPairSeed 0x33) with
  | none => none
  | some (stock0, stock1, stock2) =>
    let p0 := stock0.entries[0]!.prep
    let p1 := stock1.entries[0]!.prep
    let p2 := stock2.entries[0]!.prep
    let gapMasks : Fin GAP_COUNT → Fin Q1 := fun m =>
      let r := (p0.gapMasks[m.val]!.valueQ1 + p1.gapMasks[m.val]!.valueQ1 + p2.gapMasks[m.val]!.valueQ1) % Q1
      ⟨r, Nat.mod_lt _ q1_pos⟩
    let termMasks : Fin 5 → Fin Q1 := fun k =>
      if k.val < 4 then
        let r := (p0.termMasks[k.val]!.valueQ1 + p1.termMasks[k.val]!.valueQ1 +
          p2.termMasks[k.val]!.valueQ1) % Q1
        ⟨r, Nat.mod_lt _ q1_pos⟩
      else ⟨0, q1_pos⟩
    let outcome := clear48OrdersMasked demo48Orders demoLadder false
      (fun _ => 0) (fun m => canonicalCrtProjection (gapAt demo48Orders m.val) 0) gapMasks
      (fun _ => 0)
      (fun t => canonicalCrtProjection (buyDemandAt demo48Orders t : Int) 0)
      (fun t => canonicalCrtProjection (sellSupplyAt demo48Orders t : Int) 0)
      (fun t => canonicalCrtProjection (buyDemandAt demo48Orders (t + 1) : Int) 0)
      (fun t => canonicalCrtProjection (sellSupplyAt demo48Orders (t - 1) : Int) 0)
      (canonicalCrtProjection (buyDemandAt demo48Orders 0 : Int) 0)
      termMasks
    some (stock0, stock1, stock2, outcome)

/-- Executable audit hook invoked by `aurora-audit`: verifies dealerless 3-party stock consistency,
`ZLSTK001` wire round-trip on all 3 seats, exact 48-order clearing outcome (`p* = 60, matched = 500`,
2 fractional candidates), `ZeroLeakOutcome` wire round-trip, and SPDZ MAC rejection on tamper. -/
@[expose] def dealerless48OrderAuditCheck : Bool :=
  match runDealerlessTrio48OrderDemo 2 2 with
  | none => false
  | some (st0, st1, st2, out) =>
    let p0 := st0.entries[0]!.prep
    let p1 := st1.entries[0]!.prep
    let p2 := st2.entries[0]!.prep
    let consistent := verifyTrioStockConsistency p0 p1 p2
    let stockRt :=
      ZeroLeakSeatStock.fromBytes? st0.toBytes == some st0 &&
      ZeroLeakSeatStock.fromBytes? st1.toBytes == some st1 &&
      ZeroLeakSeatStock.fromBytes? st2.toBytes == some st2
    let outBytes := out.toBytes
    let outRt := ZeroLeakOutcome.fromBytes? outBytes == some out
    let expectedOk :=
      out.tick == 60 && out.matchedLots == 500 && out.feeLots == none &&
      out.candidates.length == 2 && outBytes.size == 141 &&
      verifySearchBits out.tick (tickSearchBits out.tick)
    -- Active SPDZ tamper check: flipping seat 2's opened daBit makes the MAC check sum `Δ`.
    let d0 := p0.daBits[0]!
    let d1 := p1.daBits[0]!
    let d2 := p2.daBits[0]!
    let trueBit := xor (xor d0.bit.share d1.bit.share) d2.bit.share
    let goodCheck :=
      spdzGf128CheckShare d0.bit.mac p0.deltaMac trueBit ^^^
      spdzGf128CheckShare d1.bit.mac p1.deltaMac trueBit ^^^
      spdzGf128CheckShare d2.bit.mac p2.deltaMac trueBit
    let badCheck :=
      spdzGf128CheckShare d0.bit.mac p0.deltaMac (!trueBit) ^^^
      spdzGf128CheckShare d1.bit.mac p1.deltaMac (!trueBit) ^^^
      spdzGf128CheckShare d2.bit.mac p2.deltaMac (!trueBit)
    let delta := p0.deltaMac ^^^ p1.deltaMac ^^^ p2.deltaMac
    consistent && stockRt && outRt && expectedOk && goodCheck == 0#128 && badCheck == delta &&
      delta != 0#128

end Aurora.Protocol.Markets.DealerlessTrioFlowClearing
