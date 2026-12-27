module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Markets.DealerlessTrioFlowClearing
public import Aurora.Exec.Horner
public import Aurora.Proof.JaggedRound
public import Aurora.Exec.CircuitField

/-!
# Active 1-Malicious Soundness & Point-to-Point `recipientView` Privacy for Dealerless 3-Party Clearing

Closes the active-security and point-to-point transport layer on top of
`Aurora.Protocol.Markets.DealerlessTrioFlowClearing` (`0 sorry`, `0` custom axioms):

1. **`GF(2^128)` & `𝔽_{Q1}` Field Cancellation and Horner Root Bounds**:
   - `gf128RingModel : CommRingModel (BitVec 128)` for `GF(2)[X] / (X^128 + X^7 + X^2 + X + 1)`
     (`0x87`), with `gf128_cancel : Cancel gf128RingModel` proved constructively via a 127-step
     Artin–Schreier Jordan chain (`D(x) = x^2 + x`, `D^127(X^121) = 1`) and `Frobenius.cancel`.
   - `fpQ1_cancel : Cancel fpQ1RingModel` proved constructively via the order-`2^13 · 1019 · 4871`
     witness `w = 857262795366234387` modulo `Q1 = 2^61 - 139263`.
   - `horner_nonzero_roots_le` (via `horner_agreement_cancel`) and its specializations
     `horner_gf128_nonzero_roots_le` and `horner_fpQ1_nonzero_roots_le`: any nonzero defect vector
     `es` vanishes on at most `es.length - 1` challenges in any `Nodup` pool.
2. **Active 1-Malicious Compare-View MAC Aggregation, Quadratic Beaver Sacrifice, & `𝔽_{Q1}` daBit Check**:
   - `compareView_horner_sound`: against 1 corrupted rushing party injecting any additive reshare
     error `δ_reshare` or MAC defect `δ_mac` across `n` authenticated `GF(2)` wires (plus arbitrary
     challenge-dependent Round-4/5 Compare-View lies), the Compare-View Horner check rejects outside
     at most `n` challenges in any `Nodup` pool.
   - `beaver_sacrifice_sound`, `beaver_sacrifice_rss_sound`, and
     `beaver_sacrifice_commit_reveal_malicious_bound`: any multiplicative triple error `c_i ≠ a_i ∧ b_i`
     is caught outside `< n` root challenges `ψ`, and on every non-root `ψ`, any committed Round-4
     offset `δ_T` succeeds for at most `1` value of the hidden MAC key share `Δ_missing`
     (total cheating bound `≤ n / 2^128`).
   - `dabit_q1_batch_check_sound` & `dabit_q1_sacrifice_step_sound`: any `𝔽_{Q1}` daBit lift
     mismatch `(d0.q1Share + d1.q1Share + d2.q1Share) % Q1 ≠ bit.toNat` (or Step-1/Step-2 product
     defect) is caught outside `≤ m` challenges `θ ∈ pool` whenever `alpha ≠ 0`.
3. **Point-to-Point `recipientView` Necessity & Secrecy**:
   - `TrioWireEnvelope` and `TrioWireEnvelope.recipientView` deliver Round-1/Round-2 reshares
     strictly to `(sender + 1) mod 3` and redact them for `(sender + 2) mod 3`.
   - `broadcast_reshares_leaks_secret_product_and_mac`: explicit extractor `extractFromBroadcast`
     proving constructively that delivering `p`'s raw Round-1 reshare to `(p + 2) mod 3` exposes
     the exact unmasked `c_k = a_k && b_k` and `gf128Mul Δ (boolToBv128 a_k)` (hence `Δ` whenever
     `a_k = true`).
   - `recipientView_preserves_trio_secrecy_bijection`: fixing party `to`'s `TrioRecipientView` (its
     share views, `prevSeat to`'s Round-1 and Round-2 reshares, coin commitments) leaves an exact
     two-sided bijection onto arbitrary target global MAC keys `(Δ, α0, α1)`. The view stops at
     Round 2; what it leaves out is listed at `TrioRecipientView`.
4. **A corrupted seat's Round-1 reshare, against the engine's seats and the view bijection**:
   - `trio_round1_substitution_authenticated_wrong_triple` / `trio_round1_substitution_triple_ok_iff`:
     for every seed triple, a seat that delivers any `TrioRound1Msg` in place of its own leaves the
     honest seats' `trioPartyTriple` outputs MAC-consistent but with `c = a ∧ b ⊕ e`, so `TrioTripleOk`
     holds iff the reshare was honest; only the sacrifice can catch it.
   - `trioActiveRssWorld_round1From_engine`: a world built on the pairwise streams reshares exactly
     the engine's Round-1 parts.
   - `trio_sacrifice_substitution_one_world`: after such a substitution, at most `n - 1` roots `ψ`,
     and on every other `ψ`, whatever `T` the seat reveals from its own view, at most one of the
     worlds it cannot tell apart (`retargetTrioWorld bad w Δ'`) accepts;
     `trio_substituted_sacrifice_honest_accepts` is the honest run.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace Aurora.Protocol.Markets.DealerlessTrioActiveSoundness

open Aurora.Prelude
open Aurora.Exec.FieldsSoA
open Aurora.Proof.JaggedRound
open Aurora.Exec.Circuit384
open Aurora.Protocol.Markets.DealerlessTrioFlowClearing

/-! ## 1. `GF(2^128)` `CommRingModel` & Constructive Frobenius Cancellation -/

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

private theorem gf128MulLoop_zero_left (n : Nat) (b : BitVec 128) :
    gf128MulLoop n 0#128 b 0#128 = 0#128 := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    simp only [gf128MulLoop, gf128Step_zero, BitVec.xor_zero, ite_self]
    exact ih (b >>> 1)

private theorem gf128MulLoop_xor_left' (n : Nat) (a₁ a₂ b : BitVec 128) :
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

private theorem gf128MulLoop_step_left (n : Nat) (a b : BitVec 128) :
    gf128MulLoop n (gf128Step a) b 0#128 = gf128Step (gf128MulLoop n a b 0#128) := by
  induction n generalizing a b with
  | zero => exact gf128Step_zero.symm
  | succ n ih =>
    simp only [gf128MulLoop, BitVec.zero_xor]
    cases b.getLsbD 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (gf128Step a) (b >>> 1)
    · simp only [↓reduceIte]
      rw [gf128MulLoop_acc, gf128MulLoop_acc n (gf128Step a), gf128Step_xor, ih (gf128Step a) (b >>> 1)]

private theorem gf128MulLoop_commute (m k : Nat) (a b c : BitVec 128) :
    gf128MulLoop m (gf128MulLoop k a b 0#128) c 0#128 =
      gf128MulLoop k (gf128MulLoop m a c 0#128) b 0#128 := by
  induction k generalizing a b with
  | zero =>
    simp only [gf128MulLoop]
    exact gf128MulLoop_zero_left m c
  | succ k ih =>
    simp only [gf128MulLoop, BitVec.zero_xor]
    cases b.getLsbD 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (gf128Step a) (b >>> 1), gf128MulLoop_step_left]
    · simp only [↓reduceIte]
      rw [gf128MulLoop_acc k (gf128Step a), gf128MulLoop_xor_left', ih (gf128Step a) (b >>> 1),
        gf128MulLoop_step_left, ← gf128MulLoop_acc]

private theorem bitvec128_shr1_msb (x : BitVec 128) : (x >>> 1).msb = false := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ushiftRight, BitVec.getLsbD,
    Nat.testBit_eq_decide_div_mod_eq, show 1 + (128 - 1) = 128 by rfl, Nat.div_eq_of_lt x.isLt]
  rfl

private theorem bitvec128_restore (x : BitVec 128) :
    (if x.getLsbD 0 then 1#128 else 0#128) ^^^ gf128Step (x >>> 1) = x := by
  unfold gf128Step
  rw [bitvec128_shr1_msb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i with
  | zero =>
    cases h0 : x.getLsbD 0 <;> simp
  | succ i =>
    cases h0 : x.getLsbD 0 <;> simp [hi, Nat.add_comm]

private theorem gf128MulLoop_one_left (n : Nat) (b : BitVec 128) (hb : b.toNat < 2 ^ n) :
    gf128MulLoop n 1#128 b 0#128 = b := by
  induction n generalizing b with
  | zero =>
    apply BitVec.eq_of_toNat_eq
    have h0 : b.toNat = 0 := by omega
    simpa [gf128MulLoop] using h0.symm
  | succ n ih =>
    have hshr : (b >>> 1).toNat < 2 ^ n := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      have : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
      omega
    simp only [gf128MulLoop, BitVec.zero_xor]
    cases hb0 : b.getLsbD 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [gf128MulLoop_step_left, ih (b >>> 1) hshr]
      have hr := bitvec128_restore b
      rw [hb0] at hr
      simpa [BitVec.zero_xor] using hr
    · simp only [↓reduceIte]
      rw [gf128MulLoop_acc, gf128MulLoop_step_left, ih (b >>> 1) hshr]
      have hr := bitvec128_restore b
      rw [hb0] at hr
      simpa using hr

theorem gf128Mul_zero_left (b : BitVec 128) : gf128Mul 0#128 b = 0#128 :=
  gf128MulLoop_zero_left 128 b

theorem gf128Mul_one_left (b : BitVec 128) : gf128Mul 1#128 b = b :=
  gf128MulLoop_one_left 128 b b.isLt

theorem gf128Mul_comm (a b : BitVec 128) : gf128Mul a b = gf128Mul b a := by
  unfold gf128Mul
  have h := gf128MulLoop_commute 128 128 1#128 a b
  rw [gf128MulLoop_one_left 128 a a.isLt, gf128MulLoop_one_left 128 b b.isLt] at h
  exact h

theorem gf128Mul_assoc (a b c : BitVec 128) :
    gf128Mul (gf128Mul a b) c = gf128Mul a (gf128Mul b c) := by
  rw [gf128Mul_comm a b]
  unfold gf128Mul
  rw [gf128MulLoop_commute 128 128 b a c]
  exact gf128Mul_comm (gf128Mul b c) a

/-- Constructive `CommRingModel (BitVec 128)` for `GF(2^128) = GF(2)[X] / (X^128 + X^7 + X^2 + X + 1)`. -/
@[expose] def gf128RingModel : CommRingModel (BitVec 128) where
  zero := 0#128
  one := 1#128
  add := (· ^^^ ·)
  mul := gf128Mul
  neg := id
  add_assoc := fun a b c => BitVec.xor_assoc a b c
  add_comm := fun a b => BitVec.xor_comm a b
  zero_add := fun a => by simp [BitVec.zero_xor]
  add_zero := fun a => by simp [BitVec.xor_zero]
  add_left_neg := fun a => by simp [BitVec.xor_self]
  mul_assoc := gf128Mul_assoc
  mul_comm := gf128Mul_comm
  one_mul := gf128Mul_one_left
  mul_one := gf128Mul_one_right
  zero_mul := gf128Mul_zero_left
  mul_zero := gf128Mul_zero_right
  left_distrib := gf128Mul_xor_right
  right_distrib := gf128Mul_xor_left

/-! ### Fast Kernel Squaring & 127-Step Jordan Chain Cancellation (`gf128_cancel`) -/

private theorem bitvec128_ofNat_toNat (x : BitVec 128) : BitVec.ofNat 128 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

/-- Pure-`Nat` multiply-by-`X` mod `X^128 + X^7 + X^2 + X + 1` (`0x87 = 135`), built only from
`Nat` operations the kernel evaluates natively (`*`, `%`, `≤`, `^^^`), so `D^127(X^121) = 1` checks
quickly. -/
@[expose] def gf128StepNat (x : Nat) : Nat :=
  let d := (2 * x) % 2 ^ 128
  if 2 ^ 127 ≤ x then d ^^^ 135 else d

/-- Pure-`Nat` radix-4 squaring in `GF(2^128)` (`sqAux` over `Nat`). -/
@[expose] def gf128SqNat : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, a =>
    let x := gf128StepNat (gf128StepNat (gf128SqNat n (a / 2)))
    if a % 2 = 1 then (if x % 2 = 0 then x + 1 else x - 1) else x

/-- Pure-`Nat` iteration of the Artin–Schreier operator `D(x) = x^2 + x` in `GF(2^128)`. -/
@[expose] def gf128IterDNat : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x =>
    let y := gf128IterDNat n x
    gf128SqNat 128 y ^^^ y

/-- Fast `BitVec 128` squaring matching `gf128Mul a a`. -/
@[expose] def gf128Sq (a : BitVec 128) : BitVec 128 :=
  BitVec.ofNat 128 (gf128SqNat 128 a.toNat)

/-- Artin–Schreier iteration `D^n(x)` on `BitVec 128`. -/
@[expose] def gf128IterD : Nat → BitVec 128 → BitVec 128
  | 0, x => x
  | n + 1, x =>
    let y := gf128IterD n x
    gf128Sq y ^^^ y

private theorem ofNat_xor_128 (a b : BitVec 128) :
    BitVec.ofNat 128 (a.toNat ^^^ b.toNat) = a ^^^ b := by
  rw [← BitVec.toNat_xor]
  exact bitvec128_ofNat_toNat _

private theorem ofNat_xor_0x87 (d : Nat) :
    BitVec.ofNat 128 (d ^^^ 135) = BitVec.ofNat 128 d ^^^ 0x87#128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_ofNat, BitVec.getLsbD_xor, Nat.testBit_xor, hi]

private theorem gf128StepNat_lt (x : Nat) : gf128StepNat x < 2 ^ 128 := by
  unfold gf128StepNat
  dsimp only
  split
  · exact Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (by decide)
  · exact Nat.mod_lt _ (by decide)

private theorem gf128SqNat_lt (n a : Nat) : gf128SqNat n a < 2 ^ 128 := by
  induction n generalizing a with
  | zero => simp [gf128SqNat]
  | succ n ih =>
    simp only [gf128SqNat]
    have hx := gf128StepNat_lt (gf128StepNat (gf128SqNat n (a / 2)))
    split
    · split <;> omega
    · exact hx

private theorem gf128IterDNat_lt (n x : Nat) (hx : x < 2 ^ 128) : gf128IterDNat n x < 2 ^ 128 := by
  induction n with
  | zero => exact hx
  | succ n ih => exact Nat.xor_lt_two_pow (gf128SqNat_lt 128 _) ih

private theorem ofNat_gf128StepNat (x : BitVec 128) :
    BitVec.ofNat 128 (gf128StepNat x.toNat) = gf128Step x := by
  unfold gf128StepNat gf128Step
  have hmsb : x.msb = decide (2 ^ 127 ≤ x.toNat) := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem (by decide : 128 - 1 < 128),
      BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    have hlt := x.isLt
    change decide (x.toNat / 2 ^ 127 % 2 = 1) = decide (2 ^ 127 ≤ x.toNat)
    by_cases h : 2 ^ 127 ≤ x.toNat
    · have hq : x.toNat / 2 ^ 127 = 1 := by omega
      simp [h, hq]
    · have hq : x.toNat / 2 ^ 127 = 0 := by omega
      simp [h, hq]
  have hd : BitVec.ofNat 128 ((2 * x.toNat) % 2 ^ 128) = x <<< 1 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.mod_mod, Nat.shiftLeft_eq, Nat.pow_one,
      Nat.mul_comm]
  by_cases h : 2 ^ 127 ≤ x.toNat
  · have hm : x.msb = true := by rw [hmsb]; exact decide_eq_true h
    simp only [h, hm, ↓reduceIte]
    rw [ofNat_xor_0x87, hd]
  · have hm : x.msb = false := by rw [hmsb]; exact decide_eq_false h
    simp only [h, hm, Bool.false_eq_true, ↓reduceIte]
    exact hd

private theorem ofNat_flipLsb (x : BitVec 128) :
    BitVec.ofNat 128 (if x.toNat % 2 = 0 then x.toNat + 1 else x.toNat - 1) = x ^^^ 1#128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_xor]
  simp only [hi, decide_true, Bool.true_and]
  have hx1 : (1#128 : BitVec 128).getLsbD i = decide (i = 0) := by
    rw [BitVec.getLsbD_one]; simp
  rw [hx1, BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero, decide_true, Bool.xor_true]
    rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h <;> simp [h] <;> omega
  | succ i =>
    simp only [Nat.succ_ne_zero, decide_false, Bool.xor_false, Nat.testBit_succ]
    rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h
    · simp only [h, ↓reduceIte]
      have : (x.toNat + 1) / 2 = x.toNat / 2 := by omega
      rw [this]
    · simp only [h, Nat.one_ne_zero, ↓reduceIte]
      have : (x.toNat - 1) / 2 = x.toNat / 2 := by omega
      rw [this]

private theorem gf128SqNat_eq (n : Nat) (a : BitVec 128) (ha : a.toNat < 2 ^ n) :
    BitVec.ofNat 128 (gf128SqNat n a.toNat) = gf128Mul a a := by
  induction n generalizing a with
  | zero =>
    have h0n : a.toNat = 0 := by omega
    have h0 : a = 0#128 := BitVec.eq_of_toNat_eq (by simpa using h0n)
    rw [h0, gf128Mul_zero_right]; rfl
  | succ n ih =>
    have hshr : (a >>> 1).toNat < 2 ^ n := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      have : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
      omega
    have hto : (a >>> 1).toNat = a.toNat / 2 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have hih := ih (a >>> 1) hshr
    rw [hto] at hih
    have hStepSq : ∀ z : BitVec 128, gf128Mul (gf128Step z) (gf128Step z) =
        gf128Step (gf128Step (gf128Mul z z)) := by
      intro z
      unfold gf128Mul
      rw [gf128MulLoop_step_left]
      have hcomm : gf128MulLoop 128 z (gf128Step z) 0#128 = gf128MulLoop 128 (gf128Step z) z 0#128 :=
        gf128Mul_comm z (gf128Step z)
      rw [hcomm, gf128MulLoop_step_left]
    have hCancel : ∀ z : BitVec 128, gf128Mul (1#128 ^^^ z) (1#128 ^^^ z) = gf128Mul z z ^^^ 1#128 := by
      intro z
      rw [gf128Mul_xor_left, gf128Mul_xor_right, gf128Mul_xor_right, gf128Mul_one_left,
        gf128Mul_one_right, gf128Mul_one_left]
      calc (1#128 ^^^ z) ^^^ (z ^^^ gf128Mul z z)
          = gf128Mul z z ^^^ 1#128 ^^^ (z ^^^ z) := by ac_rfl
        _ = gf128Mul z z ^^^ 1#128 := by rw [BitVec.xor_self, BitVec.xor_zero]
    have hStep1 : BitVec.ofNat 128 (gf128StepNat (gf128SqNat n (a.toNat / 2))) =
        gf128Step (BitVec.ofNat 128 (gf128SqNat n (a.toNat / 2))) := by
      have hlt := gf128SqNat_lt n (a.toNat / 2)
      have htn : (BitVec.ofNat 128 (gf128SqNat n (a.toNat / 2))).toNat = gf128SqNat n (a.toNat / 2) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      conv => lhs; rw [← htn]
      exact ofNat_gf128StepNat _
    have hStep2 : BitVec.ofNat 128 (gf128StepNat (gf128StepNat (gf128SqNat n (a.toNat / 2)))) =
        gf128Step (gf128Step (gf128Mul (a >>> 1) (a >>> 1))) := by
      have hlt := gf128StepNat_lt (gf128SqNat n (a.toNat / 2))
      have htn : (BitVec.ofNat 128 (gf128StepNat (gf128SqNat n (a.toNat / 2)))).toNat =
          gf128StepNat (gf128SqNat n (a.toNat / 2)) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      conv => lhs; rw [← htn]
      rw [ofNat_gf128StepNat, hStep1, hih]
    have hr := bitvec128_restore a
    have hlsb : a.getLsbD 0 = decide (a.toNat % 2 = 1) := by
      rw [BitVec.getLsbD_eq_getElem (by decide : 0 < 128), BitVec.getElem_eq_testBit_toNat,
        Nat.testBit_zero]
    simp only [gf128SqNat]
    by_cases hodd : a.toNat % 2 = 1
    · have hl : a.getLsbD 0 = true := by rw [hlsb]; exact decide_eq_true hodd
      rw [hl] at hr
      simp only [hodd, ↓reduceIte] at hr ⊢
      let xNat := gf128StepNat (gf128StepNat (gf128SqNat n (a.toNat / 2)))
      have hxlt : xNat < 2 ^ 128 := gf128StepNat_lt _
      have hxtn : (BitVec.ofNat 128 xNat).toNat = xNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxlt]
      change BitVec.ofNat 128 (if xNat % 2 = 0 then xNat + 1 else xNat - 1) = gf128Mul a a
      conv => lhs; rw [← hxtn]
      rw [ofNat_flipLsb, hStep2, ← hStepSq, ← hCancel, hr]
    · have hl : a.getLsbD 0 = false := by rw [hlsb]; exact decide_eq_false hodd
      rw [hl] at hr
      simp only [hodd, Bool.false_eq_true, ↓reduceIte, BitVec.zero_xor] at hr ⊢
      rw [hStep2, ← hStepSq, hr]

theorem gf128Sq_eq (a : BitVec 128) : gf128Sq a = gf128Mul a a :=
  gf128SqNat_eq 128 a a.isLt

private theorem ofNat_gf128IterDNat (n : Nat) (x : BitVec 128) :
    BitVec.ofNat 128 (gf128IterDNat n x.toNat) = gf128IterD n x := by
  induction n with
  | zero => exact bitvec128_ofNat_toNat x
  | succ n ih =>
    simp only [gf128IterDNat, gf128IterD]
    have hlt := gf128IterDNat_lt n x.toNat x.isLt
    have htn : (BitVec.ofNat 128 (gf128IterDNat n x.toNat)).toNat = gf128IterDNat n x.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hsqlt := gf128SqNat_lt 128 (gf128IterDNat n x.toNat)
    have hsqtn : (BitVec.ofNat 128 (gf128SqNat 128 (gf128IterDNat n x.toNat))).toNat =
        gf128SqNat 128 (gf128IterDNat n x.toNat) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsqlt]
    rw [← hsqtn, ← htn, ofNat_xor_128, ih]
    unfold gf128Sq
    rw [← ih, htn]

/-- Generator `X^121` in `GF(2^128)` satisfies `Tr(X^121) = D^127(X^121) = 1`. -/
@[expose] def gf128GenNat : Nat := 2 ^ 121

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem gf128_gen_nat_cert : gf128IterDNat 127 gf128GenNat = 1 := by
  decide +kernel

private theorem gf128_gen_cert : gf128IterD 127 (BitVec.ofNat 128 gf128GenNat) = 1#128 := by
  have htn : (BitVec.ofNat 128 gf128GenNat).toNat = gf128GenNat := by decide
  rw [← ofNat_gf128IterDNat 127 (BitVec.ofNat 128 gf128GenNat), htn, gf128_gen_nat_cert]

private theorem gf128_nodup_subset_bound {α : Type} {xs ys : List α}
    (nd : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨absent, rest⟩ := List.nodup_cons.mp nd
    obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp (sub (.head _))
    have smaller : xs ⊆ l ++ r := by
      intro y hy
      apply List.mem_append.mpr
      rcases List.mem_append.mp (sub (.tail _ hy)) with h | h
      · exact .inl h
      rcases List.mem_cons.mp h with eq | hr
      · exact False.elim (absent (eq ▸ hy))
      exact .inr hr
    have le := ih rest smaller
    rw [List.length_append] at le
    rw [List.length_cons, List.length_append, List.length_cons, ← Nat.add_assoc]
    exact Nat.succ_le_succ le

private theorem gf128_exhausted (xs : List (BitVec 128)) (nd : xs.Nodup)
    (len : xs.length = 2 ^ 128) (x : BitVec 128) : x ∈ xs := by
  by_cases h : x ∈ xs
  · exact h
  · have sub : x :: xs ⊆ (List.range (2 ^ 128)).map (BitVec.ofNat 128) := by
      intro y _
      exact List.mem_map.mpr ⟨y.toNat, List.mem_range.mpr y.isLt, bitvec128_ofNat_toNat y⟩
    have bad := gf128_nodup_subset_bound (List.nodup_cons.mpr ⟨h, nd⟩) sub
    rw [List.length_cons, len, List.length_map, List.length_range] at bad
    exact False.elim (Nat.not_succ_le_self _ bad)

private theorem gf128Sq_xor (x y : BitVec 128) : gf128Sq (x ^^^ y) = gf128Sq x ^^^ gf128Sq y := by
  simp only [gf128Sq_eq, gf128Mul_xor_left, gf128Mul_xor_right]
  rw [gf128Mul_comm y x]
  calc (gf128Mul x x ^^^ gf128Mul x y) ^^^ (gf128Mul x y ^^^ gf128Mul y y)
      = (gf128Mul x x ^^^ gf128Mul y y) ^^^ (gf128Mul x y ^^^ gf128Mul x y) := by ac_rfl
    _ = gf128Mul x x ^^^ gf128Mul y y := by rw [BitVec.xor_self, BitVec.xor_zero]

private theorem gf128Sq_mul (x y : BitVec 128) :
    gf128Sq (gf128Mul x y) = gf128Mul (gf128Sq x) (gf128Sq y) := by
  simp only [gf128Sq_eq]
  exact gf128RingModel.mul_four_interchange x y x y

private theorem gf128IterD_add (m n : Nat) (x : BitVec 128) :
    gf128IterD (m + n) x = gf128IterD n (gf128IterD m x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, gf128IterD, gf128IterD, ih]

private theorem gf128IterD_xor (n : Nat) (x y : BitVec 128) :
    gf128IterD n (x ^^^ y) = gf128IterD n x ^^^ gf128IterD n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gf128IterD, ih, gf128Sq_xor]
    ac_rfl

private theorem gf128IterD_next_zero {x : BitVec 128} {n : Nat}
    (h : gf128IterD n x = 0#128 ∨ gf128IterD n x = 1#128) :
    gf128IterD (n + 1) x = 0#128 := by
  rw [gf128IterD]
  dsimp only
  rcases h with h | h
  · rw [h, gf128Sq_eq, gf128Mul_zero_right, BitVec.xor_self]
  · rw [h, gf128Sq_eq, gf128Mul_one_right, BitVec.xor_self]

private theorem gf128_jordan_span (n : Nat) (c : BitVec 128) (hc : gf128IterD n c = 1#128) :
    ∃ xs : List (BitVec 128), xs.Nodup ∧ xs.length = 2 ^ (n + 1) ∧
      ∀ x ∈ xs, gf128IterD n x = 0#128 ∨ gf128IterD n x = 1#128 := by
  induction n generalizing c with
  | zero =>
    refine ⟨[0#128, 1#128], by decide, rfl, ?_⟩
    intro x hx
    simpa only [gf128IterD, List.mem_cons, List.not_mem_nil, or_false] using hx
  | succ n ih =>
    have h : gf128IterD n (gf128IterD 1 c) = 1#128 := by
      rw [← gf128IterD_add, Nat.add_comm]
      exact hc
    obtain ⟨xs, nd, len, last⟩ := ih _ h
    have left (x : BitVec 128) (hx : x ∈ xs) : gf128IterD (n + 1) x = 0#128 :=
      gf128IterD_next_zero (last x hx)
    let t := fun x : BitVec 128 => x ^^^ c
    have right (x : BitVec 128) (hx : x ∈ xs.map t) : gf128IterD (n + 1) x = 1#128 := by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rw [show t y = y ^^^ c from rfl, gf128IterD_xor, left _ hy, hc, BitVec.zero_xor]
    refine ⟨xs ++ xs.map t, List.nodup_append.mpr ⟨nd, ?_, ?_⟩, ?_, ?_⟩
    · apply List.Pairwise.map t _ nd
      intro a b ne e
      apply ne
      have h' := congrArg t e
      simpa only [t, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using h'
    · intro a ha b hb eq
      subst b
      exact (show (0#128 : BitVec 128) ≠ 1#128 by decide) ((left a ha).symm.trans (right a hb))
    · rw [List.length_append, List.length_map, len, Nat.pow_succ 2 (n + 1), Nat.mul_two]
    · intro x hx
      exact (List.mem_append.mp hx).imp (left x) (right x)

private theorem gf128_trace_range (x : BitVec 128) :
    gf128IterD 127 x = 0#128 ∨ gf128IterD 127 x = 1#128 := by
  obtain ⟨xs, nd, len, last⟩ := gf128_jordan_span 127 _ gf128_gen_cert
  exact last _ (gf128_exhausted xs nd len x)

private theorem gf128_iterate_sq_add (m n : Nat) (x : BitVec 128) :
    Frobenius.iterate gf128Sq (m + n) x =
      Frobenius.iterate gf128Sq m (Frobenius.iterate gf128Sq n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, Frobenius.iterate, ih, Frobenius.iterate]

private theorem gf128IterD_pow (k : Nat) (x : BitVec 128) :
    gf128IterD (2 ^ k) x = Frobenius.iterate gf128Sq (2 ^ k) x ^^^ x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two, gf128IterD_add, ih x, gf128IterD_xor,
      ih (Frobenius.iterate gf128Sq (2 ^ k) x), ih x]
    rw [← gf128_iterate_sq_add]
    calc (Frobenius.iterate gf128Sq (2 ^ k + 2 ^ k) x ^^^ Frobenius.iterate gf128Sq (2 ^ k) x) ^^^
          (Frobenius.iterate gf128Sq (2 ^ k) x ^^^ x)
        = (Frobenius.iterate gf128Sq (2 ^ k + 2 ^ k) x ^^^ x) ^^^
          (Frobenius.iterate gf128Sq (2 ^ k) x ^^^ Frobenius.iterate gf128Sq (2 ^ k) x) := by ac_rfl
      _ = Frobenius.iterate gf128Sq (2 ^ k + 2 ^ k) x ^^^ x := by
          rw [BitVec.xor_self, BitVec.xor_zero]

/-- Frobenius period in `GF(2^128)`: `x^(2^128) = x` for every `x : BitVec 128`. -/
theorem gf128_period (x : BitVec 128) : Frobenius.iterate gf128Sq 128 x = x := by
  have h : gf128IterD 128 x = 0#128 := gf128IterD_next_zero (gf128_trace_range x)
  have d : Frobenius.iterate gf128Sq 128 x ^^^ x = 0#128 :=
    (gf128IterD_pow 7 x).symm.trans h
  have e := congrArg (fun y => y ^^^ x) d
  simpa only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] using e

/-- Only `0` and `1` are idempotents in `GF(2^128)`. -/
theorem gf128_fixed (x : BitVec 128) (hx : gf128Sq x = x) :
    x = 0#128 ∨ x = 1#128 := by
  have commute (n : Nat) (y : BitVec 128) :
      gf128IterD n (gf128Mul x y) = gf128Mul x (gf128IterD n y) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [gf128IterD, ih, gf128Sq_mul, hx, gf128Mul_xor_right]
  have h := gf128_trace_range (gf128Mul x (BitVec.ofNat 128 gf128GenNat))
  rw [commute, gf128_gen_cert, gf128Mul_one_right] at h
  exact h

/-- **`GF(2^128)` Field Cancellation**: `a · c = b · c → c ≠ 0 → a = b` over `gf128RingModel`. -/
theorem gf128_cancel : Cancel gf128RingModel :=
  Frobenius.cancel gf128RingModel gf128Sq gf128Sq_eq 127 gf128_period gf128_fixed

/-- **`GF(2^128)` Integral-Domain Zero-Product Law**: `gf128Mul a b = 0 → a = 0 ∨ b = 0`. -/
theorem gf128Mul_eq_zero (a b : BitVec 128) (h : gf128Mul a b = 0#128) :
    a = 0#128 ∨ b = 0#128 := by
  by_cases hb : b = 0#128
  · exact .inr hb
  · exact .inl (gf128_cancel a 0#128 b hb (by change gf128Mul a b = gf128Mul 0#128 b; rw [h, gf128Mul_zero_left]))

/-! ## 2. Constructive Primality & Cancellation for `𝔽_{Q1}` (`Q1 = 2^61 - 139263`) -/

/-- Binary modular exponentiation modulo `Q1`, structurally recursive on bit fuel. -/
@[expose] def powModQ1Fuel : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc % Q1
  | fuel + 1, base, exp, acc =>
    if exp = 0 then acc % Q1
    else
      let acc' := if exp % 2 = 1 then (acc * base) % Q1 else acc
      powModQ1Fuel fuel ((base * base) % Q1) (exp / 2) acc'

@[expose] def powModQ1 (base exp : Nat) : Nat :=
  powModQ1Fuel 64 (base % Q1) exp 1

private theorem powModQ1Fuel_spec (fuel base exp acc : Nat) (hExp : exp < 2 ^ fuel) :
    powModQ1Fuel fuel base exp acc = (acc * base ^ exp) % Q1 := by
  induction fuel generalizing base exp acc with
  | zero =>
    have he : exp = 0 := by omega
    subst he
    simp [powModQ1Fuel]
  | succ fuel ih =>
    simp only [powModQ1Fuel]
    by_cases h0 : exp = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte]
      have hhalf : exp / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := Nat.pow_succ 2 fuel
        omega
      rw [ih _ _ _ hhalf]
      have hsq : ((base * base) % Q1) ^ (exp / 2) % Q1 = base ^ (2 * (exp / 2)) % Q1 := by
        calc ((base * base) % Q1) ^ (exp / 2) % Q1
            = (base * base) ^ (exp / 2) % Q1 := by rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
          _ = (base ^ 2) ^ (exp / 2) % Q1 := by rw [Nat.pow_two]
          _ = base ^ (2 * (exp / 2)) % Q1 := by rw [← Nat.pow_mul]
      by_cases hodd : exp % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hexp : (2 * (exp / 2)).succ = exp := by omega
        rw [Nat.mul_mod, Nat.mod_mod, hsq, ← Nat.mul_mod, Nat.mul_assoc,
          Nat.mul_comm base (base ^ (2 * (exp / 2))), ← Nat.pow_succ, hexp]
      · simp only [hodd, ↓reduceIte]
        have hexp : exp = 2 * (exp / 2) := by omega
        rw [Nat.mul_mod, hsq, ← Nat.mul_mod, ← hexp]

private theorem powModQ1_spec (base exp : Nat) (hExp : exp < 2 ^ 64) :
    powModQ1 base exp = base ^ exp % Q1 := by
  unfold powModQ1
  rw [powModQ1Fuel_spec 64 (base % Q1) exp 1 hExp, Nat.one_mul]
  rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]

/-- Order-`M` witness modulo `Q1`: `M = 2^13 · 1019 · 4871` satisfies `M^2 > Q1` and `M ∣ (Q1 - 1)`. -/
@[expose] def q1OrderM : Nat := 2 ^ 13 * 1019 * 4871
@[expose] def q1WitnessW : Nat := 857262795366234387

private theorem q1Witness_full : powModQ1 q1WitnessW q1OrderM = 1 := by decide
private theorem q1Witness_half2_gcd : Nat.gcd (powModQ1 q1WitnessW (q1OrderM / 2) - 1) Q1 = 1 := by decide
private theorem q1Witness_half2_pos : 1 ≤ powModQ1 q1WitnessW (q1OrderM / 2) := by decide
private theorem q1Witness_half1019_gcd :
    Nat.gcd (powModQ1 q1WitnessW (q1OrderM / 1019) - 1) Q1 = 1 := by decide
private theorem q1Witness_half1019_pos : 1 ≤ powModQ1 q1WitnessW (q1OrderM / 1019) := by decide
private theorem q1Witness_half4871_gcd :
    Nat.gcd (powModQ1 q1WitnessW (q1OrderM / 4871) - 1) Q1 = 1 := by decide
private theorem q1Witness_half4871_pos : 1 ≤ powModQ1 q1WitnessW (q1OrderM / 4871) := by decide

private theorem pow_mod_gcd (w d a b : Nat) (hd : 1 < d)
    (ha : w ^ a % d = 1) (hb : w ^ b % d = 1) : w ^ Nat.gcd a b % d = 1 := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    cases a with
    | zero => simpa [Nat.gcd_zero_left] using hb
    | succ a' =>
      have ha_pos : 0 < a' + 1 := Nat.succ_pos a'
      have hrem : w ^ (b % (a' + 1)) % d = 1 := by
        have hsplit : b = (a' + 1) * (b / (a' + 1)) + b % (a' + 1) := (Nat.div_add_mod b (a' + 1)).symm
        have h1 : w ^ b % d = (w ^ (a' + 1)) ^ (b / (a' + 1)) % d * (w ^ (b % (a' + 1)) % d) % d := by
          conv => lhs; rw [hsplit, Nat.pow_add, Nat.pow_mul]
          exact Nat.mul_mod _ _ _
        have h2 : (w ^ (a' + 1)) ^ (b / (a' + 1)) % d = 1 := by
          rw [Nat.pow_mod, ha, Nat.one_pow, Nat.mod_eq_of_lt hd]
        rw [h2, Nat.one_mul, Nat.mod_mod] at h1
        exact h1.symm.trans hb
      rw [Nat.gcd_rec]
      exact ih (b % (a' + 1)) (Nat.mod_lt b ha_pos) (a' + 1) hrem ha

private theorem prime_trial_1019 (k : Nat) (hk : k ∣ 1019) : k = 1 ∨ k = 1019 := by
  have hcheck : ∀ j : Fin 32, 2 ≤ j.val → 1019 % j.val ≠ 0 := by decide
  by_cases h1 : k ≤ 1
  · have hpos : 0 < k := Nat.pos_of_dvd_of_pos hk (by decide)
    exact .inl (by omega)
  · by_cases hlt : k < 32
    · exact False.elim (hcheck ⟨k, hlt⟩ (by dsimp; omega) (Nat.mod_eq_zero_of_dvd hk))
    · obtain ⟨q, hq⟩ := hk
      by_cases hq0 : q = 0
      · rw [hq0, Nat.mul_zero] at hq; omega
      · by_cases hq1 : q = 1
        · rw [hq1, Nat.mul_one] at hq; exact .inr hq.symm
        · by_cases hqlt : q < 32
          · have hqdvd : q ∣ 1019 := ⟨k, by rw [Nat.mul_comm]; exact hq⟩
            exact False.elim (hcheck ⟨q, hqlt⟩ (by dsimp; omega) (Nat.mod_eq_zero_of_dvd hqdvd))
          · have hmul := Nat.mul_le_mul (show 32 ≤ k by omega) (show 32 ≤ q by omega)
            omega

private theorem prime_trial_4871 (k : Nat) (hk : k ∣ 4871) : k = 1 ∨ k = 4871 := by
  have hcheck : ∀ j : Fin 70, 2 ≤ j.val → 4871 % j.val ≠ 0 := by decide
  by_cases h1 : k ≤ 1
  · have hpos : 0 < k := Nat.pos_of_dvd_of_pos hk (by decide)
    exact .inl (by omega)
  · by_cases hlt : k < 70
    · exact False.elim (hcheck ⟨k, hlt⟩ (by dsimp; omega) (Nat.mod_eq_zero_of_dvd hk))
    · obtain ⟨q, hq⟩ := hk
      by_cases hq0 : q = 0
      · rw [hq0, Nat.mul_zero] at hq; omega
      · by_cases hq1 : q = 1
        · rw [hq1, Nat.mul_one] at hq; exact .inr hq.symm
        · by_cases hqlt : q < 70
          · have hqdvd : q ∣ 4871 := ⟨k, by rw [Nat.mul_comm]; exact hq⟩
            exact False.elim (hcheck ⟨q, hqlt⟩ (by dsimp; omega) (Nat.mod_eq_zero_of_dvd hqdvd))
          · have hmul := Nat.mul_le_mul (show 70 ≤ k by omega) (show 70 ≤ q by omega)
            omega

private theorem dvd_two_pow_even (n q : Nat) (hq : 1 < q) (hd : q ∣ 2 ^ n) : 2 ∣ q := by
  induction n generalizing q with
  | zero =>
    have : q ≤ 1 := Nat.le_of_dvd (by decide) hd
    omega
  | succ n ih =>
    by_cases h2 : 2 ∣ q
    · exact h2
    · have hcop : Nat.Coprime q 2 := by
        unfold Nat.Coprime
        have hg : Nat.gcd q 2 ∣ 2 := Nat.gcd_dvd_right q 2
        have hg' : Nat.gcd q 2 ∣ q := Nat.gcd_dvd_left q 2
        have hle : Nat.gcd q 2 ≤ 2 := Nat.le_of_dvd (by decide) hg
        have hpos : 0 < Nat.gcd q 2 := Nat.gcd_pos_of_pos_right q (by decide)
        by_cases he : Nat.gcd q 2 = 2
        · rw [he] at hg'; exact False.elim (h2 hg')
        · omega
      rw [Nat.pow_succ] at hd
      exact ih q hq (hcop.dvd_of_dvd_mul_right hd)

private theorem q1OrderM_proper_factor (q : Nat) (hq : 1 < q) (hd : q ∣ q1OrderM) :
    2 ∣ q ∨ 1019 ∣ q ∨ 4871 ∣ q := by
  by_cases h4871 : 4871 ∣ q
  · exact .inr (.inr h4871)
  · have hcop4871 : Nat.Coprime q 4871 := by
      unfold Nat.Coprime
      rcases prime_trial_4871 (Nat.gcd q 4871) (Nat.gcd_dvd_right q 4871) with h | h
      · exact h
      · have := Nat.gcd_dvd_left q 4871; rw [h] at this; exact False.elim (h4871 this)
    have hd1 : q ∣ 2 ^ 13 * 1019 := hcop4871.dvd_of_dvd_mul_right hd
    by_cases h1019 : 1019 ∣ q
    · exact .inr (.inl h1019)
    · have hcop1019 : Nat.Coprime q 1019 := by
        unfold Nat.Coprime
        rcases prime_trial_1019 (Nat.gcd q 1019) (Nat.gcd_dvd_right q 1019) with h | h
        · exact h
        · have := Nat.gcd_dvd_left q 1019; rw [h] at this; exact False.elim (h1019 this)
      exact .inl (dvd_two_pow_even 13 q hq (hcop1019.dvd_of_dvd_mul_right hd1))

private theorem q1Witness_not_one_of_gcd (e d : Nat) (hd : 1 < d) (dv : d ∣ Q1)
    (he : e < 2 ^ 64) (hpos : 1 ≤ powModQ1 q1WitnessW e)
    (hgcd : Nat.gcd (powModQ1 q1WitnessW e - 1) Q1 = 1) :
    q1WitnessW ^ e % d ≠ 1 := by
  intro h1
  have hmod : powModQ1 q1WitnessW e % d = 1 := by
    rw [powModQ1_spec q1WitnessW e he, Nat.mod_mod_of_dvd _ dv]
    exact h1
  have hdvdSub : d ∣ powModQ1 q1WitnessW e - 1 := by
    apply Nat.dvd_of_mod_eq_zero
    have hdm := Nat.div_add_mod (powModQ1 q1WitnessW e) d
    rw [hmod] at hdm
    have hsub : powModQ1 q1WitnessW e - 1 = d * (powModQ1 q1WitnessW e / d) := by omega
    rw [hsub, Nat.mul_mod_right]
  have hd1 : d ∣ 1 := by
    rw [← hgcd]
    exact Nat.dvd_gcd hdvdSub dv
  have : d ≤ 1 := Nat.le_of_dvd (by decide) hd1
  omega

private theorem q1_large_divisor (d : Nat) (hd : 1 < d) (dv : d ∣ Q1) : q1OrderM ≤ d := by
  have hfull : q1WitnessW ^ q1OrderM % d = 1 := by
    rw [← Nat.mod_mod_of_dvd _ dv, ← powModQ1_spec q1WitnessW q1OrderM (by decide),
      q1Witness_full, Nat.mod_eq_of_lt hd]
  have hmin : ∀ i : Nat, 0 < i → q1WitnessW ^ i % d = 1 → q1OrderM ≤ i := by
    intro i hi hwi
    let g := Nat.gcd i q1OrderM
    have hwg : q1WitnessW ^ g % d = 1 := pow_mod_gcd q1WitnessW d i q1OrderM hd hwi hfull
    have hgdvdM : g ∣ q1OrderM := Nat.gcd_dvd_right i q1OrderM
    have hgdvdi : g ∣ i := Nat.gcd_dvd_left i q1OrderM
    obtain ⟨q, hq⟩ := hgdvdM
    by_cases hq0 : q = 0
    · rw [hq0, Nat.mul_zero] at hq
      exact False.elim ((show q1OrderM ≠ 0 by decide) hq)
    · by_cases hq1 : q = 1
      · rw [hq1, Nat.mul_one] at hq
        rw [← hq] at hgdvdi
        exact Nat.le_of_dvd hi hgdvdi
      · have hqgt : 1 < q := by omega
        have hqdvd : q ∣ q1OrderM := ⟨g, by rw [Nat.mul_comm]; exact hq⟩
        have hcontra : ∀ p : Nat, 0 < p → p ∣ q →
            q1WitnessW ^ (q1OrderM / p) % d = 1 := by
          intro p hp hpq
          obtain ⟨r, hr⟩ := hpq
          have hdiv : q1OrderM / p = g * r := by
            have : q1OrderM = p * (g * r) := by rw [hq, hr]; ac_rfl
            rw [this, Nat.mul_div_cancel_left _ hp]
          rw [hdiv, Nat.pow_mul, Nat.pow_mod, hwg, Nat.one_pow, Nat.mod_eq_of_lt hd]
        rcases q1OrderM_proper_factor q hqgt hqdvd with h2 | h1019 | h4871
        · exact False.elim (q1Witness_not_one_of_gcd (q1OrderM / 2) d hd dv (by decide)
            q1Witness_half2_pos q1Witness_half2_gcd (hcontra 2 (by decide) h2))
        · exact False.elim (q1Witness_not_one_of_gcd (q1OrderM / 1019) d hd dv (by decide)
            q1Witness_half1019_pos q1Witness_half1019_gcd (hcontra 1019 (by decide) h1019))
        · exact False.elim (q1Witness_not_one_of_gcd (q1OrderM / 4871) d hd dv (by decide)
            q1Witness_half4871_pos q1Witness_half4871_gcd (hcontra 4871 (by decide) h4871))
  let powers := (List.range q1OrderM).map (fun i => q1WitnessW ^ i % d)
  have sub : powers ⊆ List.range d := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact List.mem_range.mpr (Nat.mod_lt _ (by omega))
  have nd : powers.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simp only [powers, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range] at hi hj ⊢
    intro eq
    have period : q1WitnessW ^ (j - i) % d = 1 := by
      have e : q1WitnessW ^ (q1OrderM - i + i) % d = q1WitnessW ^ (q1OrderM - i + j) % d := by
        rw [Nat.pow_add, Nat.pow_add, Nat.mul_mod, Nat.mul_mod (q1WitnessW ^ (q1OrderM - i)), eq]
      rw [Nat.sub_add_cancel (Nat.le_of_lt hi), show q1OrderM - i + j = q1OrderM + (j - i) by omega,
        Nat.pow_add, Nat.mul_mod, hfull, Nat.one_mul, Nat.mod_mod] at e
      exact e.symm
    have h := hmin (j - i) (by omega) period
    omega
  simpa only [powers, List.length_map, List.length_range] using nd.length_le_of_subset sub

/-- Primality of `Q1 = 2^61 - 139263`. -/
theorem q1_prime (d : Nat) (hd : d ∣ Q1) : d = 1 ∨ d = Q1 := by
  by_cases h1 : d ≤ 1
  · have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd q1_pos
    exact .inl (by omega)
  · obtain ⟨e, he⟩ := hd
    by_cases he0 : e = 0
    · rw [he0, Nat.mul_zero] at he; exact False.elim ((show Q1 ≠ 0 by decide) he)
    · by_cases he1 : e = 1
      · rw [he1, Nat.mul_one] at he; exact .inr he.symm
      · have hle := Nat.mul_le_mul
          (q1_large_divisor d (by omega) ⟨e, he⟩)
          (q1_large_divisor e (by omega) ⟨d, by rw [Nat.mul_comm]; exact he⟩)
        rw [← he] at hle
        exact False.elim ((show ¬ q1OrderM * q1OrderM ≤ Q1 by decide) hle)

theorem fpQ1_mul_ne_zero {a b : Fin Q1}
    (ha : a ≠ fpQ1RingModel.zero) (hb : b ≠ fpQ1RingModel.zero) :
    fpQ1RingModel.mul a b ≠ fpQ1RingModel.zero := by
  intro h
  have hdvd : Q1 ∣ a.val * b.val := Nat.dvd_of_mod_eq_zero (congrArg Fin.val h)
  obtain ⟨d, e, da, eb, de⟩ := Nat.dvd_mul.mp hdvd
  have ha0 : a.val ≠ 0 := fun h0 => ha (Fin.ext h0)
  have hb0 : b.val ≠ 0 := fun h0 => hb (Fin.ext h0)
  have hdlt : d < Q1 := Nat.lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) da) a.isLt
  have helt : e < Q1 := Nat.lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) eb) b.isLt
  rcases q1_prime d ⟨e, de.symm⟩ with rfl | rfl
  · rw [Nat.one_mul] at de; omega
  · omega

/-- **`𝔽_{Q1}` Field Cancellation**: `a · c = b · c → c ≠ 0 → a = b` over `fpQ1RingModel`. -/
theorem fpQ1_cancel : Cancel fpQ1RingModel := by
  intro a b c hc h
  by_cases eq : fpQ1RingModel.add a (fpQ1RingModel.neg b) = fpQ1RingModel.zero
  · exact (fpQ1RingModel.neg_unique eq).trans (fpQ1RingModel.neg_neg b)
  · apply False.elim (fpQ1_mul_ne_zero eq hc _)
    rw [fpQ1RingModel.right_distrib, fpQ1RingModel.ringMul_neg_left, h, fpQ1RingModel.add_right_neg]

/-! ## 3. Generic & Specialized Horner Root Bounds (`horner_gf128_nonzero_roots_le`) -/

section HornerBounds
variable {R : Type} (C : CommRingModel R)

theorem horner_replicate_zero (x : R) (n : Nat) :
    horner C x (List.replicate n C.zero) = C.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, horner, ih, C.mul_zero, C.add_zero]

theorem horner_add (x : R) :
    ∀ (xs ys : List R), xs.length = ys.length →
      horner C x (List.zipWith C.add xs ys) = C.add (horner C x xs) (horner C x ys)
  | [], [], _ => (C.add_zero C.zero).symm
  | a :: xs, b :: ys, hlen => by
    simp only [List.zipWith_cons_cons, horner]
    rw [horner_add x xs ys (Nat.succ.inj hlen), C.left_distrib]
    exact C.add_four_interchange _ _ _ _

theorem horner_mul_const (x c : R) (xs : List R) :
    horner C x (xs.map (C.mul c)) = C.mul c (horner C x xs) := by
  induction xs with
  | nil => exact (C.mul_zero c).symm
  | cons a xs ih =>
    simp only [List.map_cons, horner, ih, C.left_distrib]
    congr 1
    rw [← C.mul_assoc, C.mul_comm x c, C.mul_assoc]

theorem horner_sub (x : R) :
    ∀ (xs ys : List R), xs.length = ys.length →
      horner C x (List.zipWith C.ringSub xs ys) = C.ringSub (horner C x xs) (horner C x ys)
  | [], [], _ => by simp [horner, CommRingModel.ringSub, C.neg_zero, C.add_zero]
  | a :: xs, b :: ys, hlen => by
    simp only [List.zipWith_cons_cons, horner]
    rw [horner_sub x xs ys (Nat.succ.inj hlen)]
    unfold CommRingModel.ringSub
    rw [C.left_distrib, C.ringMul_neg_right, C.ringNeg_add_distrib]
    exact C.add_four_interchange _ _ _ _

private theorem horner_sub_ne_cancel (dom : Cancel C) {r x : R} (hne : r ≠ x) :
    ∀ a b : R, C.mul (C.ringSub x r) a = C.mul (C.ringSub x r) b → a = b := by
  intro a b hab
  have hsub : C.ringSub x r ≠ C.zero := by
    intro hz
    exact hne ((C.neg_unique hz).trans (C.neg_neg r)).symm
  rw [C.mul_comm (C.ringSub x r) a, C.mul_comm (C.ringSub x r) b] at hab
  exact dom a b (C.ringSub x r) hsub hab

/-- **Generic Horner Root Bound over Any Cancellative Ring**:
If `es : List R` contains at least one nonzero coefficient, then across any duplicate-free
challenge pool `pool : List R`, strictly fewer than `es.length` challenges (`≤ es.length - 1`)
annihilate `horner C χ es`. -/
theorem horner_nonzero_roots_le [DecidableEq R] (dom : Cancel C)
    (es : List R) (hNz : ∃ e ∈ es, e ≠ C.zero)
    (pool : List R) (hNd : pool.Nodup) :
    (pool.filter (fun χ => decide (horner C χ es = C.zero))).length < es.length ∧
    (pool.filter (fun χ => decide (horner C χ es = C.zero))).length ≤ es.length - 1 := by
  have hpos : 0 < es.length := by
    obtain ⟨e, he, _⟩ := hNz
    cases es with
    | nil => cases he
    | cons _ _ => exact Nat.succ_pos _
  have hlt : (pool.filter (fun χ => decide (horner C χ es = C.zero))).length < es.length := by
    refine Nat.lt_of_not_le fun hle => ?_
    let bad := pool.filter (fun χ => decide (horner C χ es = C.zero))
    let pts := bad.take es.length
    have hlen : pts.length = es.length := by
      simp [pts, bad, Nat.min_eq_left hle]
    have hndPts : pts.Nodup := (hNd.filter _).sublist (List.take_sublist es.length bad)
    have hsep : pts.Pairwise (fun r x => ∀ a b,
        C.mul (C.ringSub x r) a = C.mul (C.ringSub x r) b → a = b) :=
      hndPts.imp (fun hne => horner_sub_ne_cancel C dom hne)
    let zs := List.replicate es.length C.zero
    have hagree : ∀ χ ∈ pts, horner C χ es = horner C χ zs := by
      intro χ hχ
      have hm : χ ∈ bad := List.mem_of_mem_take hχ
      have heq := of_decide_eq_true (List.mem_filter.mp hm).2
      rw [heq, horner_replicate_zero]
    have heqList : es = zs :=
      horner_agreement_cancel C pts es zs hlen.symm (by rw [List.length_replicate, hlen]) hsep hagree
    obtain ⟨e, he, hne⟩ := hNz
    rw [heqList] at he
    exact hne (List.eq_of_mem_replicate he)
  exact ⟨hlt, by omega⟩

end HornerBounds

/-- **`GF(2^128)` Horner Root Bound**: for any list of `GF(2^128)` defect coefficients `es` with
at least one nonzero entry and any `Nodup` challenge pool `pool`, strictly fewer than `es.length`
(`≤ es.length - 1`) challenges satisfy `horner gf128RingModel χ es = 0#128`. -/
theorem horner_gf128_nonzero_roots_le
    (es : List (BitVec 128)) (hNz : ∃ e ∈ es, e ≠ 0#128)
    (pool : List (BitVec 128)) (hNd : pool.Nodup) :
    (pool.filter (fun χ => decide (horner gf128RingModel χ es = 0#128))).length < es.length ∧
    (pool.filter (fun χ => decide (horner gf128RingModel χ es = 0#128))).length ≤ es.length - 1 :=
  horner_nonzero_roots_le gf128RingModel gf128_cancel es hNz pool hNd

/-- **`𝔽_{Q1}` Horner Root Bound**: for any list of `𝔽_{Q1}` defect coefficients `es` with at least
one nonzero entry and any `Nodup` challenge pool `pool`, strictly fewer than `es.length`
(`≤ es.length - 1`) challenges satisfy `horner fpQ1RingModel χ es = fpQ1RingModel.zero`. -/
theorem horner_fpQ1_nonzero_roots_le
    (es : List (Fin Q1)) (hNz : ∃ e ∈ es, e ≠ fpQ1RingModel.zero)
    (pool : List (Fin Q1)) (hNd : pool.Nodup) :
    (pool.filter (fun θ => decide (horner fpQ1RingModel θ es = fpQ1RingModel.zero))).length < es.length ∧
    (pool.filter (fun θ => decide (horner fpQ1RingModel θ es = fpQ1RingModel.zero))).length ≤ es.length - 1 :=
  horner_nonzero_roots_le fpQ1RingModel fpQ1_cancel es hNz pool hNd

/-! ## 4. Active 1-Malicious Compare-View MAC Aggregation, Beaver Sacrifice & `𝔽_{Q1}` daBit Checks -/

/-- Cyclic right neighbour `(p + 1) mod 3`. -/
@[inline, expose] def nextSeat (p : Fin 3) : Fin 3 :=
  match p.val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨2, by decide⟩
  | _ => ⟨0, by decide⟩

/-- Cyclic left neighbour `(p + 2) mod 3`. -/
@[inline, expose] def prevSeat (p : Fin 3) : Fin 3 :=
  match p.val with
  | 0 => ⟨2, by decide⟩
  | 1 => ⟨0, by decide⟩
  | _ => ⟨1, by decide⟩

/-- RSS Compare-View opening in `GF(2^128)`, matching `aurora_dealerless_trio::verify_rss_open_u128`.
Because the two honest parties together hold all three components `(s01, s12, s20)`, any single
corrupted party that deviates from its honest `(right, left)` pair causes immediate rejection. -/
@[expose] def verifyRssOpenU128 (rl0 rl1 rl2 : BitVec 128 × BitVec 128) : Option (BitVec 128) :=
  if rl0.1 == rl1.2 && rl1.1 == rl2.2 && rl2.1 == rl0.2 then
    some (rl0.1 ^^^ rl1.1 ^^^ rl2.1)
  else none

/-- One seat's Round-4 Compare-View linear mask view `(v_right, v_left)` over `n` `GF(2)` wires
plus a blinding mask `r` placed at degree `0` (`horner χ (r :: a)`), so no error on a wire can
cancel against the mask error at the same monomial degree. -/
@[expose] def trioCompareViewSeatV (χ : BitVec 128)
    (aViews : List (Bool × Bool)) (rView : BitVec 128 × BitVec 128) : BitVec 128 × BitVec 128 :=
  (horner gf128RingModel χ (rView.1 :: aViews.map (fun v => boolToBv128 v.1)),
   horner gf128RingModel χ (rView.2 :: aViews.map (fun v => boolToBv128 v.2)))

/-- One seat's Round-5 Compare-View MAC check view `(z_right, z_left) = M_agg ⊕ v · Δ`. -/
@[expose] def trioCompareViewSeatZ (χ vOpen : BitVec 128)
    (mViews : List (BitVec 128 × BitVec 128)) (mrView deltaView : BitVec 128 × BitVec 128) :
    BitVec 128 × BitVec 128 :=
  (horner gf128RingModel χ (mrView.1 :: mViews.map Prod.fst) ^^^ gf128Mul vOpen deltaView.1,
   horner gf128RingModel χ (mrView.2 :: mViews.map Prod.snd) ^^^ gf128Mul vOpen deltaView.2)

/-- Replace one seat's RSS component with an additive reshare error `δ` injected by corrupt party
`bad : Fin 3` into the Round-1 reshare sent from `bad` to `nextSeat bad`. -/
@[expose] def injectReshareErrGf128 (bad : Fin 3) (x : TrioRss (BitVec 128)) (δ : BitVec 128) :
    TrioRss (BitVec 128) :=
  match bad.val with
  | 0 => ⟨x.s01 ^^^ δ, x.s12, x.s20⟩
  | 1 => ⟨x.s01, x.s12 ^^^ δ, x.s20⟩
  | _ => ⟨x.s01, x.s12, x.s20 ^^^ δ⟩

private theorem injectReshareErrGf128_reconstruct (bad : Fin 3) (x : TrioRss (BitVec 128))
    (δ : BitVec 128) :
    (injectReshareErrGf128 bad x δ).reconstruct gf128RingModel =
      x.reconstruct gf128RingModel ^^^ δ := by
  rcases bad with ⟨bv, hbv⟩
  match bv with
  | 0 => simp [injectReshareErrGf128, TrioRss.reconstruct, gf128RingModel]; ac_rfl
  | 1 => simp [injectReshareErrGf128, TrioRss.reconstruct, gf128RingModel]; ac_rfl
  | 2 => simp [injectReshareErrGf128, TrioRss.reconstruct, gf128RingModel, BitVec.xor_assoc]
  | bv + 3 => omega

/-- Executable 3-party Compare-View Horner check under 1 malicious rushing seat `bad : Fin 3`.
Corrupt party `bad`:
- injects additive Round-1 reshare errors `δReshare` (wire MACs) and `δMr` (mask MAC) sent to `nextSeat bad`;
- sends arbitrary challenge-dependent Round-4/Round-5 Compare-View messages `advV χ` and `advZ χ vOpen`.
Both honest seats run `trioCompareViewSeatV` and `trioCompareViewSeatZ` verbatim. -/
@[expose] def trioCompareViewActiveRun (bad : Fin 3) (χ : BitVec 128)
    (a : List (TrioRss Bool)) (m : List (TrioRss (BitVec 128)))
    (r mr delta : TrioRss (BitVec 128))
    (δReshare : List (BitVec 128)) (δMr : BitVec 128)
    (advV : BitVec 128 → BitVec 128 × BitVec 128)
    (advZ : BitVec 128 → BitVec 128 → BitVec 128 × BitVec 128) : Bool :=
  let m' := List.zipWith (injectReshareErrGf128 bad) m δReshare
  let mr' := injectReshareErrGf128 bad mr δMr
  let vOf (p : Fin 3) :=
    if p = bad then advV χ
    else trioCompareViewSeatV χ (a.map (·.view p)) (r.view p)
  match verifyRssOpenU128 (vOf ⟨0, by decide⟩) (vOf ⟨1, by decide⟩) (vOf ⟨2, by decide⟩) with
  | none => false
  | some vOpen =>
    let zOf (p : Fin 3) :=
      if p = bad then advZ χ vOpen
      else trioCompareViewSeatZ χ vOpen (m'.map (·.view p)) (mr'.view p) (delta.view p)
    match verifyRssOpenU128 (zOf ⟨0, by decide⟩) (zOf ⟨1, by decide⟩) (zOf ⟨2, by decide⟩) with
    | none => false
    | some zOpen => zOpen == 0#128

private theorem verifyRssOpenU128_honest (x : TrioRss (BitVec 128)) :
    verifyRssOpenU128 (x.view ⟨0, by decide⟩) (x.view ⟨1, by decide⟩) (x.view ⟨2, by decide⟩) =
      some (x.reconstruct gf128RingModel) := by
  simp [verifyRssOpenU128, TrioRss.view, TrioRss.reconstruct, gf128RingModel]

private theorem verifyRssOpenU128_one_corrupt (bad : Fin 3) (x : TrioRss (BitVec 128))
    (adv : BitVec 128 × BitVec 128) (out : BitVec 128)
    (h : verifyRssOpenU128
      (if (⟨0, by decide⟩ : Fin 3) = bad then adv else x.view ⟨0, by decide⟩)
      (if (⟨1, by decide⟩ : Fin 3) = bad then adv else x.view ⟨1, by decide⟩)
      (if (⟨2, by decide⟩ : Fin 3) = bad then adv else x.view ⟨2, by decide⟩) = some out) :
    out = x.reconstruct gf128RingModel := by
  rcases bad with ⟨bv, hbv⟩
  match bv with
  | 0 =>
    have h0 : (⟨0, by decide⟩ : Fin 3) = ⟨0, hbv⟩ := rfl
    have h1 : (⟨1, by decide⟩ : Fin 3) ≠ ⟨0, hbv⟩ := fun hc => by cases hc
    have h2 : (⟨2, by decide⟩ : Fin 3) ≠ ⟨0, hbv⟩ := fun hc => by cases hc
    simp only [h0, h1, h2, ↓reduceIte, verifyRssOpenU128, TrioRss.view] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      injection h with h
      subst h
      simp only [TrioRss.reconstruct, gf128RingModel, hcond.1.1]
    · cases h
  | 1 =>
    have h0 : (⟨0, by decide⟩ : Fin 3) ≠ ⟨1, hbv⟩ := fun hc => by cases hc
    have h1 : (⟨1, by decide⟩ : Fin 3) = ⟨1, hbv⟩ := rfl
    have h2 : (⟨2, by decide⟩ : Fin 3) ≠ ⟨1, hbv⟩ := fun hc => by cases hc
    simp only [h0, h1, h2, ↓reduceIte, verifyRssOpenU128, TrioRss.view] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      injection h with h
      subst h
      simp only [TrioRss.reconstruct, gf128RingModel, hcond.1.2]
    · cases h
  | 2 =>
    have h0 : (⟨0, by decide⟩ : Fin 3) ≠ ⟨2, hbv⟩ := fun hc => by cases hc
    have h1 : (⟨1, by decide⟩ : Fin 3) ≠ ⟨2, hbv⟩ := fun hc => by cases hc
    have h2 : (⟨2, by decide⟩ : Fin 3) = ⟨2, hbv⟩ := rfl
    simp only [h0, h1, h2, ↓reduceIte, verifyRssOpenU128, TrioRss.view] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      injection h with h
      subst h
      simp only [TrioRss.reconstruct, gf128RingModel, hcond.2]
    · cases h
  | bv + 3 => omega

private theorem horner_trioRss_reconstruct (χ : BitVec 128) (xs : List (TrioRss (BitVec 128))) :
    horner gf128RingModel χ (xs.map (·.s01)) ^^^
    horner gf128RingModel χ (xs.map (·.s12)) ^^^
    horner gf128RingModel χ (xs.map (·.s20)) =
      horner gf128RingModel χ (xs.map (·.reconstruct gf128RingModel)) := by
  induction xs with
  | nil => simp [horner, gf128RingModel]
  | cons x xs ih =>
    simp only [List.map_cons, horner, gf128RingModel, TrioRss.reconstruct] at ih ⊢
    rw [← ih, gf128Mul_xor_right, gf128Mul_xor_right]
    ac_rfl

private theorem boolToBv128_xor' (a b : Bool) :
    boolToBv128 a ^^^ boolToBv128 b = boolToBv128 (xor a b) := by
  cases a <;> cases b <;> decide

private theorem compareViewSeatV_eq_view (χ : BitVec 128)
    (a : List (TrioRss Bool)) (r : TrioRss (BitVec 128)) (p : Fin 3) :
    let aBv : List (TrioRss (BitVec 128)) :=
      a.map (fun x => ⟨boolToBv128 x.s01, boolToBv128 x.s12, boolToBv128 x.s20⟩)
    let V : TrioRss (BitVec 128) :=
      ⟨horner gf128RingModel χ ((r :: aBv).map (·.s01)),
       horner gf128RingModel χ ((r :: aBv).map (·.s12)),
       horner gf128RingModel χ ((r :: aBv).map (·.s20))⟩
    trioCompareViewSeatV χ (a.map (·.view p)) (r.view p) = V.view p := by
  rcases p with ⟨pv, hpv⟩
  match pv with
  | 0 => simp [trioCompareViewSeatV, TrioRss.view, List.map_map]; exact ⟨rfl, rfl⟩
  | 1 => simp [trioCompareViewSeatV, TrioRss.view, List.map_map]; exact ⟨rfl, rfl⟩
  | 2 => simp [trioCompareViewSeatV, TrioRss.view, List.map_map]; exact ⟨rfl, rfl⟩
  | pv + 3 => omega

private theorem compareViewSeatZ_eq_view (χ vOpen : BitVec 128)
    (m : List (TrioRss (BitVec 128))) (mr delta : TrioRss (BitVec 128)) (p : Fin 3) :
    let Z : TrioRss (BitVec 128) :=
      ⟨horner gf128RingModel χ ((mr :: m).map (·.s01)) ^^^ gf128Mul vOpen delta.s01,
       horner gf128RingModel χ ((mr :: m).map (·.s12)) ^^^ gf128Mul vOpen delta.s12,
       horner gf128RingModel χ ((mr :: m).map (·.s20)) ^^^ gf128Mul vOpen delta.s20⟩
    trioCompareViewSeatZ χ vOpen (m.map (·.view p)) (mr.view p) (delta.view p) = Z.view p := by
  rcases p with ⟨pv, hpv⟩
  match pv with
  | 0 => simp [trioCompareViewSeatZ, TrioRss.view, List.map_map]; exact ⟨rfl, rfl⟩
  | 1 => simp [trioCompareViewSeatZ, TrioRss.view, List.map_map]; exact ⟨rfl, rfl⟩
  | 2 => simp [trioCompareViewSeatZ, TrioRss.view, List.map_map]; exact ⟨rfl, rfl⟩
  | pv + 3 => omega

/-- Per-wire `GF(2^128)` MAC defect `M_i ⊕ Δ · a_i`. -/
@[expose] def wireMacDefect (delta : BitVec 128) (a : TrioRss Bool) (m : TrioRss (BitVec 128)) :
    BitVec 128 :=
  m.reconstruct gf128RingModel ^^^ gf128Mul delta (boolToBv128 (a.reconstruct gf2RingModel))

/-- **Honest Compare-View Completeness**: when every wire and the blinding mask are honestly
authenticated and all 3 seats execute `trioCompareViewSeatV`/`trioCompareViewSeatZ`, Compare-View
accepts for EVERY challenge `χ : BitVec 128`. -/
theorem compareView_horner_honest_accepts (χ : BitVec 128)
    (a : List (TrioRss Bool)) (m : List (TrioRss (BitVec 128)))
    (r mr delta : TrioRss (BitVec 128))
    (hLen : m.length = a.length)
    (hMrAuth : mr.reconstruct gf128RingModel =
      gf128Mul (delta.reconstruct gf128RingModel) (r.reconstruct gf128RingModel))
    (hAuth : ∀ i (hi : i < a.length),
      wireMacDefect (delta.reconstruct gf128RingModel) a[i] (m[i]'(by omega)) = 0#128) :
    trioCompareViewActiveRun ⟨0, by decide⟩ χ a m r mr delta (List.replicate a.length 0#128) 0#128
      (fun χ' => trioCompareViewSeatV χ' (a.map (·.view ⟨0, by decide⟩)) (r.view ⟨0, by decide⟩))
      (fun χ' v => trioCompareViewSeatZ χ' v (m.map (·.view ⟨0, by decide⟩))
        (mr.view ⟨0, by decide⟩) (delta.view ⟨0, by decide⟩)) = true := by
  let aBv : List (TrioRss (BitVec 128)) :=
    a.map (fun x => ⟨boolToBv128 x.s01, boolToBv128 x.s12, boolToBv128 x.s20⟩)
  have hm' : List.zipWith (injectReshareErrGf128 ⟨0, by decide⟩) m (List.replicate a.length 0#128) = m := by
    apply List.ext_getElem
    · simp [hLen]
    · intro i hi1 hi2
      simp [injectReshareErrGf128, BitVec.xor_zero]
  have hmr' : injectReshareErrGf128 ⟨0, by decide⟩ mr 0#128 = mr := by
    simp [injectReshareErrGf128, BitVec.xor_zero]
  have h10 : (⟨1, by decide⟩ : Fin 3) ≠ ⟨0, by decide⟩ := by decide
  have h20 : (⟨2, by decide⟩ : Fin 3) ≠ ⟨0, by decide⟩ := by decide
  unfold trioCompareViewActiveRun
  rw [hm', hmr']
  simp only [↓reduceIte, h10, h20]
  rw [compareViewSeatV_eq_view χ a r ⟨0, by decide⟩,
    compareViewSeatV_eq_view χ a r ⟨1, by decide⟩,
    compareViewSeatV_eq_view χ a r ⟨2, by decide⟩,
    verifyRssOpenU128_honest]
  dsimp only
  let V : TrioRss (BitVec 128) :=
    ⟨horner gf128RingModel χ ((r :: aBv).map (·.s01)),
     horner gf128RingModel χ ((r :: aBv).map (·.s12)),
     horner gf128RingModel χ ((r :: aBv).map (·.s20))⟩
  let vOpen := V.reconstruct gf128RingModel
  rw [compareViewSeatZ_eq_view χ vOpen m mr delta ⟨0, by decide⟩,
    compareViewSeatZ_eq_view χ vOpen m mr delta ⟨1, by decide⟩,
    compareViewSeatZ_eq_view χ vOpen m mr delta ⟨2, by decide⟩,
    verifyRssOpenU128_honest]
  dsimp only
  rw [beq_iff_eq]
  let Z : TrioRss (BitVec 128) :=
    ⟨horner gf128RingModel χ ((mr :: m).map (·.s01)) ^^^ gf128Mul vOpen delta.s01,
     horner gf128RingModel χ ((mr :: m).map (·.s12)) ^^^ gf128Mul vOpen delta.s12,
     horner gf128RingModel χ ((mr :: m).map (·.s20)) ^^^ gf128Mul vOpen delta.s20⟩
  have hZrec : Z.reconstruct gf128RingModel =
      gf128RingModel.add
        (horner gf128RingModel χ ((mr :: m).map (·.reconstruct gf128RingModel)))
        (gf128RingModel.mul (delta.reconstruct gf128RingModel)
          (horner gf128RingModel χ ((r :: aBv).map (·.reconstruct gf128RingModel)))) := by
    change (horner gf128RingModel χ ((mr :: m).map (·.s01)) ^^^ gf128Mul vOpen delta.s01) ^^^
        (horner gf128RingModel χ ((mr :: m).map (·.s12)) ^^^ gf128Mul vOpen delta.s12) ^^^
        (horner gf128RingModel χ ((mr :: m).map (·.s20)) ^^^ gf128Mul vOpen delta.s20) =
      horner gf128RingModel χ ((mr :: m).map (·.reconstruct gf128RingModel)) ^^^
        gf128Mul (delta.s01 ^^^ delta.s12 ^^^ delta.s20)
          (horner gf128RingModel χ ((r :: aBv).map (·.reconstruct gf128RingModel)))
    have h1 : (horner gf128RingModel χ ((mr :: m).map (·.s01)) ^^^ gf128Mul vOpen delta.s01) ^^^
        (horner gf128RingModel χ ((mr :: m).map (·.s12)) ^^^ gf128Mul vOpen delta.s12) ^^^
        (horner gf128RingModel χ ((mr :: m).map (·.s20)) ^^^ gf128Mul vOpen delta.s20) =
        (horner gf128RingModel χ ((mr :: m).map (·.s01)) ^^^
         horner gf128RingModel χ ((mr :: m).map (·.s12)) ^^^
         horner gf128RingModel χ ((mr :: m).map (·.s20))) ^^^
        gf128Mul (delta.s01 ^^^ delta.s12 ^^^ delta.s20) vOpen := by
      rw [gf128Mul_comm (delta.s01 ^^^ delta.s12 ^^^ delta.s20) vOpen,
        gf128Mul_xor_right, gf128Mul_xor_right]
      ac_rfl
    rw [h1, horner_trioRss_reconstruct χ (mr :: m)]
    congr 2
    exact horner_trioRss_reconstruct χ (r :: aBv)
  change Z.reconstruct gf128RingModel = 0#128
  rw [hZrec, ← horner_mul_const gf128RingModel χ (delta.reconstruct gf128RingModel)]
  have hlenEq : ((mr :: m).map (·.reconstruct gf128RingModel)).length =
      (((r :: aBv).map (·.reconstruct gf128RingModel)).map
        (gf128RingModel.mul (delta.reconstruct gf128RingModel))).length := by
    simp [aBv, hLen]
  rw [← horner_add gf128RingModel χ _ _ hlenEq]
  have hzipZero : List.zipWith gf128RingModel.add
      ((mr :: m).map (·.reconstruct gf128RingModel))
      (((r :: aBv).map (·.reconstruct gf128RingModel)).map
        (gf128RingModel.mul (delta.reconstruct gf128RingModel))) =
      List.replicate (a.length + 1) gf128RingModel.zero := by
    apply List.ext_getElem
    · simp [aBv, hLen]
    · intro i hi1 hi2
      simp only [List.getElem_zipWith, List.getElem_map, List.getElem_replicate]
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        change mr.reconstruct gf128RingModel ^^^
          gf128Mul (delta.reconstruct gf128RingModel) (r.reconstruct gf128RingModel) = 0#128
        rw [hMrAuth, BitVec.xor_self]
      | succ i =>
        simp only [List.getElem_cons_succ, aBv, List.getElem_map]
        have hi : i < a.length := by simp at hi2; omega
        have haBv : (⟨boolToBv128 a[i].s01, boolToBv128 a[i].s12, boolToBv128 a[i].s20⟩ :
            TrioRss (BitVec 128)).reconstruct gf128RingModel =
            boolToBv128 (a[i].reconstruct gf2RingModel) := by
          simp [TrioRss.reconstruct, gf128RingModel, gf2RingModel, boolToBv128_xor']
        change (m[i]'(by omega)).reconstruct gf128RingModel ^^^
          gf128Mul (delta.reconstruct gf128RingModel)
            ((⟨boolToBv128 a[i].s01, boolToBv128 a[i].s12, boolToBv128 a[i].s20⟩ :
              TrioRss (BitVec 128)).reconstruct gf128RingModel) = 0#128
        rw [haBv]
        exact hAuth i hi
  rw [hzipZero, horner_replicate_zero gf128RingModel]
  rfl

/-- **Theorem A (`compareView_horner_sound`)**:
Against 1 corrupted rushing seat `bad : Fin 3` injecting additive reshare errors `δReshare`
and/or pre-existing MAC defects `δ_mac` across `n = a.length` authenticated `GF(2)` wires (plus
mask error `δMr` and arbitrary challenge-dependent Round-4/Round-5 Compare-View strategies `advV, advZ`):
whenever at least one combined defect in `(mrDefect ⊕ δMr) :: (wireMacDefect ⊕ δReshare)` is nonzero,
the Compare-View Horner check accepts on AT MOST `n` challenges in any `Nodup` pool `pool`. -/
theorem compareView_horner_sound (bad : Fin 3)
    (a : List (TrioRss Bool)) (m : List (TrioRss (BitVec 128)))
    (r mr delta : TrioRss (BitVec 128))
    (δReshare : List (BitVec 128)) (δMr : BitVec 128)
    (advV : BitVec 128 → BitVec 128 × BitVec 128)
    (advZ : BitVec 128 → BitVec 128 → BitVec 128 × BitVec 128)
    (hLenM : m.length = a.length) (hLenD : δReshare.length = a.length)
    (hDefect :
      let mrDef := mr.reconstruct gf128RingModel ^^^ δMr ^^^
        gf128Mul (delta.reconstruct gf128RingModel) (r.reconstruct gf128RingModel)
      let wireDefs := List.zipWith (· ^^^ ·)
        (List.zipWith (wireMacDefect (delta.reconstruct gf128RingModel)) a m) δReshare
      ∃ e ∈ (mrDef :: wireDefs), e ≠ 0#128)
    (pool : List (BitVec 128)) (hNd : pool.Nodup) :
    (pool.filter (fun χ =>
      trioCompareViewActiveRun bad χ a m r mr delta δReshare δMr advV advZ)).length ≤ a.length := by
  let aBv : List (TrioRss (BitVec 128)) :=
    a.map (fun x => ⟨boolToBv128 x.s01, boolToBv128 x.s12, boolToBv128 x.s20⟩)
  let m' := List.zipWith (injectReshareErrGf128 bad) m δReshare
  let mr' := injectReshareErrGf128 bad mr δMr
  let mrDef := mr.reconstruct gf128RingModel ^^^ δMr ^^^
    gf128Mul (delta.reconstruct gf128RingModel) (r.reconstruct gf128RingModel)
  let wireDefs := List.zipWith (· ^^^ ·)
    (List.zipWith (wireMacDefect (delta.reconstruct gf128RingModel)) a m) δReshare
  let defs := mrDef :: wireDefs
  have hDefsLen : defs.length = a.length + 1 := by
    simp [defs, wireDefs, hLenM, hLenD]
  have hAcceptImpRoot : ∀ χ : BitVec 128,
      trioCompareViewActiveRun bad χ a m r mr delta δReshare δMr advV advZ = true →
      horner gf128RingModel χ defs = 0#128 := by
    intro χ hAcc
    unfold trioCompareViewActiveRun at hAcc
    dsimp only at hAcc
    let V : TrioRss (BitVec 128) :=
      ⟨horner gf128RingModel χ ((r :: aBv).map (·.s01)),
       horner gf128RingModel χ ((r :: aBv).map (·.s12)),
       horner gf128RingModel χ ((r :: aBv).map (·.s20))⟩
    rw [compareViewSeatV_eq_view χ a r ⟨0, by decide⟩,
      compareViewSeatV_eq_view χ a r ⟨1, by decide⟩,
      compareViewSeatV_eq_view χ a r ⟨2, by decide⟩] at hAcc
    cases hv : verifyRssOpenU128
        (if (⟨0, by decide⟩ : Fin 3) = bad then advV χ else V.view ⟨0, by decide⟩)
        (if (⟨1, by decide⟩ : Fin 3) = bad then advV χ else V.view ⟨1, by decide⟩)
        (if (⟨2, by decide⟩ : Fin 3) = bad then advV χ else V.view ⟨2, by decide⟩) with
    | none => rw [hv] at hAcc; cases hAcc
    | some vOpen =>
      rw [hv] at hAcc
      dsimp only at hAcc
      have hvVal : vOpen = V.reconstruct gf128RingModel :=
        verifyRssOpenU128_one_corrupt bad V (advV χ) vOpen hv
      let Z : TrioRss (BitVec 128) :=
        ⟨horner gf128RingModel χ ((mr' :: m').map (·.s01)) ^^^ gf128Mul vOpen delta.s01,
         horner gf128RingModel χ ((mr' :: m').map (·.s12)) ^^^ gf128Mul vOpen delta.s12,
         horner gf128RingModel χ ((mr' :: m').map (·.s20)) ^^^ gf128Mul vOpen delta.s20⟩
      rw [compareViewSeatZ_eq_view χ vOpen m' mr' delta ⟨0, by decide⟩,
        compareViewSeatZ_eq_view χ vOpen m' mr' delta ⟨1, by decide⟩,
        compareViewSeatZ_eq_view χ vOpen m' mr' delta ⟨2, by decide⟩] at hAcc
      cases hz : verifyRssOpenU128
          (if (⟨0, by decide⟩ : Fin 3) = bad then advZ χ vOpen else Z.view ⟨0, by decide⟩)
          (if (⟨1, by decide⟩ : Fin 3) = bad then advZ χ vOpen else Z.view ⟨1, by decide⟩)
          (if (⟨2, by decide⟩ : Fin 3) = bad then advZ χ vOpen else Z.view ⟨2, by decide⟩) with
      | none => rw [hz] at hAcc; cases hAcc
      | some zOpen =>
        rw [hz] at hAcc
        dsimp only at hAcc
        have hzZero : zOpen = 0#128 := beq_iff_eq.mp hAcc
        have hzVal : zOpen = Z.reconstruct gf128RingModel :=
          verifyRssOpenU128_one_corrupt bad Z (advZ χ vOpen) zOpen hz
        have hZrec : Z.reconstruct gf128RingModel = horner gf128RingModel χ defs := by
          have h1 : Z.reconstruct gf128RingModel =
              gf128RingModel.add
                (horner gf128RingModel χ ((mr' :: m').map (·.reconstruct gf128RingModel)))
                (gf128RingModel.mul (delta.reconstruct gf128RingModel)
                  (horner gf128RingModel χ ((r :: aBv).map (·.reconstruct gf128RingModel)))) := by
            change (horner gf128RingModel χ ((mr' :: m').map (·.s01)) ^^^ gf128Mul vOpen delta.s01) ^^^
                (horner gf128RingModel χ ((mr' :: m').map (·.s12)) ^^^ gf128Mul vOpen delta.s12) ^^^
                (horner gf128RingModel χ ((mr' :: m').map (·.s20)) ^^^ gf128Mul vOpen delta.s20) =
              horner gf128RingModel χ ((mr' :: m').map (·.reconstruct gf128RingModel)) ^^^
                gf128Mul (delta.s01 ^^^ delta.s12 ^^^ delta.s20)
                  (horner gf128RingModel χ ((r :: aBv).map (·.reconstruct gf128RingModel)))
            have hre : (horner gf128RingModel χ ((mr' :: m').map (·.s01)) ^^^ gf128Mul vOpen delta.s01) ^^^
                (horner gf128RingModel χ ((mr' :: m').map (·.s12)) ^^^ gf128Mul vOpen delta.s12) ^^^
                (horner gf128RingModel χ ((mr' :: m').map (·.s20)) ^^^ gf128Mul vOpen delta.s20) =
                (horner gf128RingModel χ ((mr' :: m').map (·.s01)) ^^^
                 horner gf128RingModel χ ((mr' :: m').map (·.s12)) ^^^
                 horner gf128RingModel χ ((mr' :: m').map (·.s20))) ^^^
                gf128Mul (delta.s01 ^^^ delta.s12 ^^^ delta.s20) vOpen := by
              rw [gf128Mul_comm (delta.s01 ^^^ delta.s12 ^^^ delta.s20) vOpen,
                gf128Mul_xor_right, gf128Mul_xor_right]
              ac_rfl
            rw [hre, horner_trioRss_reconstruct χ (mr' :: m'), hvVal]
            congr 2
            exact horner_trioRss_reconstruct χ (r :: aBv)
          rw [h1, ← horner_mul_const gf128RingModel χ (delta.reconstruct gf128RingModel)]
          have hlenEq : ((mr' :: m').map (·.reconstruct gf128RingModel)).length =
              (((r :: aBv).map (·.reconstruct gf128RingModel)).map
                (gf128RingModel.mul (delta.reconstruct gf128RingModel))).length := by
            simp [m', aBv, hLenM, hLenD]
          rw [← horner_add gf128RingModel χ _ _ hlenEq]
          congr 1
          apply List.ext_getElem
          · simp [defs, wireDefs, m', aBv, hLenM, hLenD]
          · intro i hi1 hi2
            simp only [List.getElem_zipWith, List.getElem_map]
            cases i with
            | zero =>
              simp only [List.getElem_cons_zero, defs, mr', mrDef]
              change (injectReshareErrGf128 bad mr δMr).reconstruct gf128RingModel ^^^
                gf128Mul (delta.reconstruct gf128RingModel) (r.reconstruct gf128RingModel) = _
              rw [injectReshareErrGf128_reconstruct]
            | succ i =>
              simp only [List.getElem_cons_succ, defs, wireDefs, m', aBv, List.getElem_zipWith,
                List.getElem_map]
              change (injectReshareErrGf128 bad (m[i]'(by omega)) (δReshare[i]'(by omega))).reconstruct gf128RingModel ^^^
                gf128Mul (delta.reconstruct gf128RingModel)
                  ((⟨boolToBv128 a[i].s01, boolToBv128 a[i].s12, boolToBv128 a[i].s20⟩ :
                    TrioRss (BitVec 128)).reconstruct gf128RingModel) = _
              rw [injectReshareErrGf128_reconstruct]
              have haBv : (⟨boolToBv128 a[i].s01, boolToBv128 a[i].s12, boolToBv128 a[i].s20⟩ :
                  TrioRss (BitVec 128)).reconstruct gf128RingModel =
                  boolToBv128 (a[i].reconstruct gf2RingModel) := by
                simp [TrioRss.reconstruct, gf128RingModel, gf2RingModel, boolToBv128_xor']
              rw [haBv]
              unfold wireMacDefect
              ac_rfl
        rw [← hZrec, ← hzVal, hzZero]
  have hSub : pool.filter (fun χ =>
      trioCompareViewActiveRun bad χ a m r mr delta δReshare δMr advV advZ) ⊆
      pool.filter (fun χ => decide (horner gf128RingModel χ defs = 0#128)) := by
    intro χ hχ
    rw [List.mem_filter] at hχ ⊢
    exact ⟨hχ.1, decide_eq_true (hAcceptImpRoot χ hχ.2)⟩
  have hLe := gf128_nodup_subset_bound (hNd.filter _) hSub
  have hRoot := (horner_gf128_nonzero_roots_le defs hDefect pool hNd).2
  rw [hDefsLen] at hRoot
  omega

/-! ### Quadratic Beaver Sacrifice Check (`beaver_sacrifice_rss_sound`) -/

/-- One seat's local quadratic sacrifice term for one RSS triple:
`t_p = localMul(m_a, b) ⊕ localMul(Δ, c)` (matching `aurora_dealerless_trio.rs` Round 4). -/
@[expose] def trioSacrificeTripleTerm (maView deltaView : BitVec 128 × BitVec 128)
    (bView cView : Bool × Bool) : BitVec 128 :=
  trioLocalMulGf128Party maView (boolToBv128 bView.1, boolToBv128 bView.2) (0#128, 0#128) ^^^
  trioLocalMulGf128Party deltaView (boolToBv128 cView.1, boolToBv128 cView.2) (0#128, 0#128)

/-- One seat's batched Round-4 sacrifice share `T_p(ψ)` with zero-sum pairwise pad `padView`. -/
@[expose] def trioSacrificeSeatShare (ψ : BitVec 128)
    (maViews : List (BitVec 128 × BitVec 128)) (bViews cViews : List (Bool × Bool))
    (deltaView padView : BitVec 128 × BitVec 128) : BitVec 128 :=
  let terms := List.zipWith (fun ma bc => trioSacrificeTripleTerm ma deltaView bc.1 bc.2)
    maViews (List.zip bViews cViews)
  horner gf128RingModel ψ terms ^^^ padView.1 ^^^ padView.2

/-- Executable Round-5 sacrifice verifier: accepts iff `T_0 ⊕ T_1 ⊕ T_2 = 0`. -/
@[inline, expose] def trioSacrificeVerify (t0 t1 t2 : BitVec 128) : Bool :=
  (t0 ^^^ t1 ^^^ t2) == 0#128

private theorem trioSacrificeTripleTerm_sum
    (a b c : TrioRss Bool) (ma delta : TrioRss (BitVec 128))
    (hMa : ma.reconstruct gf128RingModel =
      gf128Mul (delta.reconstruct gf128RingModel) (boolToBv128 (a.reconstruct gf2RingModel))) :
    trioSacrificeTripleTerm (ma.view ⟨0, by decide⟩) (delta.view ⟨0, by decide⟩)
      (b.view ⟨0, by decide⟩) (c.view ⟨0, by decide⟩) ^^^
    trioSacrificeTripleTerm (ma.view ⟨1, by decide⟩) (delta.view ⟨1, by decide⟩)
      (b.view ⟨1, by decide⟩) (c.view ⟨1, by decide⟩) ^^^
    trioSacrificeTripleTerm (ma.view ⟨2, by decide⟩) (delta.view ⟨2, by decide⟩)
      (b.view ⟨2, by decide⟩) (c.view ⟨2, by decide⟩) =
    gf128Mul (delta.reconstruct gf128RingModel)
      (boolToBv128 (xor (a.reconstruct gf2RingModel && b.reconstruct gf2RingModel)
        (c.reconstruct gf2RingModel))) := by
  let bBv : TrioRss (BitVec 128) := ⟨boolToBv128 b.s01, boolToBv128 b.s12, boolToBv128 b.s20⟩
  let cBv : TrioRss (BitVec 128) := ⟨boolToBv128 c.s01, boolToBv128 c.s12, boolToBv128 c.s20⟩
  let z0 : TrioRss (BitVec 128) := ⟨0#128, 0#128, 0#128⟩
  have h1 := trioLocalMul_gf128_sum_eq ma bBv z0
  have h2 := trioLocalMul_gf128_sum_eq delta cBv z0
  have hb : bBv.s01 ^^^ bBv.s12 ^^^ bBv.s20 = boolToBv128 (b.reconstruct gf2RingModel) := by
    simp [bBv, TrioRss.reconstruct, gf2RingModel, boolToBv128_xor']
  have hc : cBv.s01 ^^^ cBv.s12 ^^^ cBv.s20 = boolToBv128 (c.reconstruct gf2RingModel) := by
    simp [cBv, TrioRss.reconstruct, gf2RingModel, boolToBv128_xor']
  rw [hb] at h1
  rw [hc] at h2
  have hre :
      trioSacrificeTripleTerm (ma.view ⟨0, by decide⟩) (delta.view ⟨0, by decide⟩)
        (b.view ⟨0, by decide⟩) (c.view ⟨0, by decide⟩) ^^^
      trioSacrificeTripleTerm (ma.view ⟨1, by decide⟩) (delta.view ⟨1, by decide⟩)
        (b.view ⟨1, by decide⟩) (c.view ⟨1, by decide⟩) ^^^
      trioSacrificeTripleTerm (ma.view ⟨2, by decide⟩) (delta.view ⟨2, by decide⟩)
        (b.view ⟨2, by decide⟩) (c.view ⟨2, by decide⟩) =
      (trioLocalMulGf128Party (ma.view ⟨0, by decide⟩) (bBv.view ⟨0, by decide⟩) (z0.view ⟨0, by decide⟩) ^^^
       trioLocalMulGf128Party (ma.view ⟨1, by decide⟩) (bBv.view ⟨1, by decide⟩) (z0.view ⟨1, by decide⟩) ^^^
       trioLocalMulGf128Party (ma.view ⟨2, by decide⟩) (bBv.view ⟨2, by decide⟩) (z0.view ⟨2, by decide⟩)) ^^^
      (trioLocalMulGf128Party (delta.view ⟨0, by decide⟩) (cBv.view ⟨0, by decide⟩) (z0.view ⟨0, by decide⟩) ^^^
       trioLocalMulGf128Party (delta.view ⟨1, by decide⟩) (cBv.view ⟨1, by decide⟩) (z0.view ⟨1, by decide⟩) ^^^
       trioLocalMulGf128Party (delta.view ⟨2, by decide⟩) (cBv.view ⟨2, by decide⟩) (z0.view ⟨2, by decide⟩)) := by
    simp only [trioSacrificeTripleTerm, bBv, cBv, z0, TrioRss.view]
    ac_rfl
  rw [hre, h1, h2]
  have hMa' : ma.s01 ^^^ ma.s12 ^^^ ma.s20 =
      gf128Mul (delta.reconstruct gf128RingModel) (boolToBv128 (a.reconstruct gf2RingModel)) := hMa
  have hDel : delta.s01 ^^^ delta.s12 ^^^ delta.s20 = delta.reconstruct gf128RingModel := rfl
  rw [hMa', hDel, gf128Mul_assoc]
  have hab : gf128Mul (boolToBv128 (a.reconstruct gf2RingModel))
      (boolToBv128 (b.reconstruct gf2RingModel)) =
      boolToBv128 (a.reconstruct gf2RingModel && b.reconstruct gf2RingModel) := by
    cases a.reconstruct gf2RingModel <;> cases b.reconstruct gf2RingModel <;> decide
  rw [hab, ← gf128Mul_xor_right, boolToBv128_xor']

private theorem trioSacrificeSeatShare_sum (ψ : BitVec 128)
    (a b c : List (TrioRss Bool)) (ma : List (TrioRss (BitVec 128)))
    (delta padT : TrioRss (BitVec 128))
    (hLb : b.length = a.length) (hLc : c.length = a.length) (hLm : ma.length = a.length)
    (hMa : ∀ i (hi : i < a.length),
      (ma[i]'(by omega)).reconstruct gf128RingModel =
        gf128Mul (delta.reconstruct gf128RingModel) (boolToBv128 (a[i].reconstruct gf2RingModel))) :
    trioSacrificeSeatShare ψ (ma.map (·.view ⟨0, by decide⟩)) (b.map (·.view ⟨0, by decide⟩))
      (c.map (·.view ⟨0, by decide⟩)) (delta.view ⟨0, by decide⟩) (padT.view ⟨0, by decide⟩) ^^^
    trioSacrificeSeatShare ψ (ma.map (·.view ⟨1, by decide⟩)) (b.map (·.view ⟨1, by decide⟩))
      (c.map (·.view ⟨1, by decide⟩)) (delta.view ⟨1, by decide⟩) (padT.view ⟨1, by decide⟩) ^^^
    trioSacrificeSeatShare ψ (ma.map (·.view ⟨2, by decide⟩)) (b.map (·.view ⟨2, by decide⟩))
      (c.map (·.view ⟨2, by decide⟩)) (delta.view ⟨2, by decide⟩) (padT.view ⟨2, by decide⟩) =
    gf128Mul (delta.reconstruct gf128RingModel)
      (horner gf128RingModel ψ
        (List.zipWith (fun ab ci => boolToBv128 (xor (ab.1.reconstruct gf2RingModel &&
          ab.2.reconstruct gf2RingModel) (ci.reconstruct gf2RingModel))) (List.zip a b) c)) := by
  let tOf (p : Fin 3) := List.zipWith (fun mv bc => trioSacrificeTripleTerm mv (delta.view p) bc.1 bc.2)
    (ma.map (·.view p)) (List.zip (b.map (·.view p)) (c.map (·.view p)))
  have hpad : ∀ x y z p0 p1 p2 : BitVec 128,
      (x ^^^ p0 ^^^ p2) ^^^ (y ^^^ p1 ^^^ p0) ^^^ (z ^^^ p2 ^^^ p1) = x ^^^ y ^^^ z := by
    intro x y z p0 p1 p2
    calc (x ^^^ p0 ^^^ p2) ^^^ (y ^^^ p1 ^^^ p0) ^^^ (z ^^^ p2 ^^^ p1)
        = (x ^^^ y ^^^ z) ^^^ ((p0 ^^^ p0) ^^^ (p1 ^^^ p1) ^^^ (p2 ^^^ p2)) := by ac_rfl
      _ = x ^^^ y ^^^ z := by simp [BitVec.xor_self]
  change (horner gf128RingModel ψ (tOf ⟨0, by decide⟩) ^^^ padT.s01 ^^^ padT.s20) ^^^
    (horner gf128RingModel ψ (tOf ⟨1, by decide⟩) ^^^ padT.s12 ^^^ padT.s01) ^^^
    (horner gf128RingModel ψ (tOf ⟨2, by decide⟩) ^^^ padT.s20 ^^^ padT.s12) = _
  rw [hpad]
  have hlen01 : (tOf ⟨0, by decide⟩).length = (tOf ⟨1, by decide⟩).length := by simp [tOf]
  have hlen012 : (List.zipWith gf128RingModel.add (tOf ⟨0, by decide⟩) (tOf ⟨1, by decide⟩)).length =
      (tOf ⟨2, by decide⟩).length := by simp [tOf]
  change gf128RingModel.add
    (gf128RingModel.add (horner gf128RingModel ψ (tOf ⟨0, by decide⟩))
      (horner gf128RingModel ψ (tOf ⟨1, by decide⟩)))
    (horner gf128RingModel ψ (tOf ⟨2, by decide⟩)) =
    gf128RingModel.mul (delta.reconstruct gf128RingModel) _
  rw [← horner_add gf128RingModel ψ _ _ hlen01, ← horner_add gf128RingModel ψ _ _ hlen012,
    ← horner_mul_const gf128RingModel ψ (delta.reconstruct gf128RingModel)]
  congr 1
  apply List.ext_getElem
  · simp [tOf, hLb, hLc, hLm]
  · intro i hi1 hi2
    have hi : i < a.length := by simp [hLb, hLc] at hi2; omega
    simp only [tOf, List.getElem_zipWith, List.getElem_zip, List.getElem_map, gf128RingModel]
    exact trioSacrificeTripleTerm_sum a[i] (b[i]'(by omega)) (c[i]'(by omega))
      (ma[i]'(by omega)) delta (hMa i hi)

/-- **Honest RSS Beaver Sacrifice Completeness**: valid triples pass for every `ψ`. -/
theorem beaver_sacrifice_honest_accepts (ψ : BitVec 128)
    (a b c : List (TrioRss Bool)) (ma : List (TrioRss (BitVec 128)))
    (delta padT : TrioRss (BitVec 128))
    (hLb : b.length = a.length) (hLc : c.length = a.length) (hLm : ma.length = a.length)
    (hMa : ∀ i (hi : i < a.length),
      (ma[i]'(by omega)).reconstruct gf128RingModel =
        gf128Mul (delta.reconstruct gf128RingModel) (boolToBv128 (a[i].reconstruct gf2RingModel)))
    (hProd : ∀ i (hi : i < a.length),
      (c[i]'(by omega)).reconstruct gf2RingModel =
        (a[i].reconstruct gf2RingModel && (b[i]'(by omega)).reconstruct gf2RingModel)) :
    trioSacrificeVerify
      (trioSacrificeSeatShare ψ (ma.map (·.view ⟨0, by decide⟩)) (b.map (·.view ⟨0, by decide⟩))
        (c.map (·.view ⟨0, by decide⟩)) (delta.view ⟨0, by decide⟩) (padT.view ⟨0, by decide⟩))
      (trioSacrificeSeatShare ψ (ma.map (·.view ⟨1, by decide⟩)) (b.map (·.view ⟨1, by decide⟩))
        (c.map (·.view ⟨1, by decide⟩)) (delta.view ⟨1, by decide⟩) (padT.view ⟨1, by decide⟩))
      (trioSacrificeSeatShare ψ (ma.map (·.view ⟨2, by decide⟩)) (b.map (·.view ⟨2, by decide⟩))
        (c.map (·.view ⟨2, by decide⟩)) (delta.view ⟨2, by decide⟩) (padT.view ⟨2, by decide⟩)) = true := by
  unfold trioSacrificeVerify
  rw [beq_iff_eq, trioSacrificeSeatShare_sum ψ a b c ma delta padT hLb hLc hLm hMa]
  have hzero : List.zipWith (fun ab ci => boolToBv128 (xor (ab.1.reconstruct gf2RingModel &&
      ab.2.reconstruct gf2RingModel) (ci.reconstruct gf2RingModel))) (List.zip a b) c =
      List.replicate a.length gf128RingModel.zero := by
    apply List.ext_getElem
    · simp [hLb, hLc]
    · intro i hi1 hi2
      have hi : i < a.length := by simpa using hi2
      simp only [List.getElem_zipWith, List.getElem_zip, List.getElem_replicate]
      rw [hProd i hi, Bool.xor_self]; rfl
  rw [hzero, horner_replicate_zero gf128RingModel]
  exact gf128Mul_zero_right _

/-- **RSS Quadratic Beaver Sacrifice Soundness**:
If `Δ ≠ 0#128`, every `ma_i` is MAC-consistent with `a_i`, and at least one triple has
`c_i ≠ (a_i && b_i)`, the RSS sacrifice check accepts on at most `n - 1` (`≤ n`) challenges `ψ ∈ pool`. -/
theorem beaver_sacrifice_rss_sound
    (a b c : List (TrioRss Bool)) (ma : List (TrioRss (BitVec 128)))
    (delta padT : TrioRss (BitVec 128))
    (hLb : b.length = a.length) (hLc : c.length = a.length) (hLm : ma.length = a.length)
    (hDeltaNz : delta.reconstruct gf128RingModel ≠ 0#128)
    (hMa : ∀ i (hi : i < a.length),
      (ma[i]'(by omega)).reconstruct gf128RingModel =
        gf128Mul (delta.reconstruct gf128RingModel) (boolToBv128 (a[i].reconstruct gf2RingModel)))
    (hBad : ∃ i, ∃ hi : i < a.length,
      (c[i]'(by omega)).reconstruct gf2RingModel ≠
        (a[i].reconstruct gf2RingModel && (b[i]'(by omega)).reconstruct gf2RingModel))
    (pool : List (BitVec 128)) (hNd : pool.Nodup) :
    (pool.filter (fun ψ =>
      trioSacrificeVerify
        (trioSacrificeSeatShare ψ (ma.map (·.view ⟨0, by decide⟩)) (b.map (·.view ⟨0, by decide⟩))
          (c.map (·.view ⟨0, by decide⟩)) (delta.view ⟨0, by decide⟩) (padT.view ⟨0, by decide⟩))
        (trioSacrificeSeatShare ψ (ma.map (·.view ⟨1, by decide⟩)) (b.map (·.view ⟨1, by decide⟩))
          (c.map (·.view ⟨1, by decide⟩)) (delta.view ⟨1, by decide⟩) (padT.view ⟨1, by decide⟩))
        (trioSacrificeSeatShare ψ (ma.map (·.view ⟨2, by decide⟩)) (b.map (·.view ⟨2, by decide⟩))
          (c.map (·.view ⟨2, by decide⟩)) (delta.view ⟨2, by decide⟩) (padT.view ⟨2, by decide⟩)))).length
      ≤ a.length - 1 := by
  let errs := List.zipWith (fun ab ci => boolToBv128 (xor (ab.1.reconstruct gf2RingModel &&
    ab.2.reconstruct gf2RingModel) (ci.reconstruct gf2RingModel))) (List.zip a b) c
  have hErrsLen : errs.length = a.length := by simp [errs, hLb, hLc]
  have hNz : ∃ e ∈ errs, e ≠ 0#128 := by
    obtain ⟨i, hi, hne⟩ := hBad
    refine ⟨errs[i]'(by omega), List.getElem_mem (by omega), ?_⟩
    simp only [errs, List.getElem_zipWith, List.getElem_zip]
    cases hab : (a[i].reconstruct gf2RingModel && (b[i]'(by omega)).reconstruct gf2RingModel) <;>
    cases hc : (c[i]'(by omega)).reconstruct gf2RingModel
    · exact False.elim (hne (by rw [hab, hc]))
    · decide
    · decide
    · exact False.elim (hne (by rw [hab, hc]))
  have hSub : pool.filter (fun ψ =>
      trioSacrificeVerify
        (trioSacrificeSeatShare ψ (ma.map (·.view ⟨0, by decide⟩)) (b.map (·.view ⟨0, by decide⟩))
          (c.map (·.view ⟨0, by decide⟩)) (delta.view ⟨0, by decide⟩) (padT.view ⟨0, by decide⟩))
        (trioSacrificeSeatShare ψ (ma.map (·.view ⟨1, by decide⟩)) (b.map (·.view ⟨1, by decide⟩))
          (c.map (·.view ⟨1, by decide⟩)) (delta.view ⟨1, by decide⟩) (padT.view ⟨1, by decide⟩))
        (trioSacrificeSeatShare ψ (ma.map (·.view ⟨2, by decide⟩)) (b.map (·.view ⟨2, by decide⟩))
          (c.map (·.view ⟨2, by decide⟩)) (delta.view ⟨2, by decide⟩) (padT.view ⟨2, by decide⟩))) ⊆
      pool.filter (fun ψ => decide (horner gf128RingModel ψ errs = 0#128)) := by
    intro ψ hψ
    rw [List.mem_filter] at hψ ⊢
    refine ⟨hψ.1, decide_eq_true ?_⟩
    unfold trioSacrificeVerify at hψ
    have hz := beq_iff_eq.mp hψ.2
    rw [trioSacrificeSeatShare_sum ψ a b c ma delta padT hLb hLc hLm hMa] at hz
    rcases gf128Mul_eq_zero _ _ hz with h0 | h0
    · exact False.elim (hDeltaNz h0)
    · exact h0
  have hLe := gf128_nodup_subset_bound (hNd.filter _) hSub
  have hRoot := (horner_gf128_nonzero_roots_le errs hNz pool hNd).2
  rw [hErrsLen] at hRoot
  omega

/-- Construct a 3-party RSS sharing from party `bad`'s known 2-share view `known = (right, left)`
and the single unknown 3rd component `miss` hidden from `bad`. -/
@[expose] def TrioRss.withMissing {R : Type} (bad : Fin 3) (known : R × R) (miss : R) : TrioRss R :=
  match bad.val with
  | 0 => ⟨known.1, miss, known.2⟩
  | 1 => ⟨known.2, known.1, miss⟩
  | _ => ⟨miss, known.2, known.1⟩

theorem TrioRss.withMissing_view {R : Type} (bad : Fin 3) (known : R × R) (miss : R) :
    (TrioRss.withMissing bad known miss).view bad = known := by
  rcases bad with ⟨bv, hbv⟩
  match bv with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | bv + 3 => omega

/-- **Commit-Before-Reveal Malicious `T`-Offset Bound (`≤ 1 / 2^128` on every non-root `ψ`)**:
Even when a corrupted seat `bad : Fin 3` commits an arbitrary Round-4 offset `δT` to its sacrifice
share `T_bad` (independent of the missing `Δ` share hidden from `bad`), for ANY challenge `ψ` that
is not one of the `≤ n - 1` roots of the defect polynomial `P(ψ)`, AT MOST **1** value of the
missing `Δ` share in any `Nodup` pool `deltaPool` lets the tampered sacrifice pass
(`(n - 1)/2^128 + 1/2^128 = n/2^128`). -/
theorem beaver_sacrifice_commit_reveal_malicious_bound
    (bad : Fin 3) (deltaKnown : BitVec 128 × BitVec 128) (δT polyVal : BitVec 128)
    (hPolyNz : polyVal ≠ 0#128)
    (deltaPool : List (BitVec 128)) (hNd : deltaPool.Nodup) :
    (deltaPool.filter (fun dMiss =>
      let deltaAll := (TrioRss.withMissing bad deltaKnown dMiss).reconstruct gf128RingModel
      decide (gf128Mul deltaAll polyVal ^^^ δT = 0#128))).length ≤ 1 := by
  have hRec : ∀ dMiss : BitVec 128,
      (TrioRss.withMissing bad deltaKnown dMiss).reconstruct gf128RingModel =
        deltaKnown.1 ^^^ deltaKnown.2 ^^^ dMiss := by
    intro dMiss
    rcases bad with ⟨bv, hbv⟩
    match bv with
    | 0 => simp [TrioRss.withMissing, TrioRss.reconstruct, gf128RingModel]; ac_rfl
    | 1 => simp [TrioRss.withMissing, TrioRss.reconstruct, gf128RingModel]; ac_rfl
    | 2 => simp [TrioRss.withMissing, TrioRss.reconstruct, gf128RingModel]; ac_rfl
    | bv + 3 => omega
  let hits := deltaPool.filter (fun dMiss =>
    decide (gf128Mul ((TrioRss.withMissing bad deltaKnown dMiss).reconstruct gf128RingModel) polyVal ^^^ δT = 0#128))
  have hHitsNd : hits.Nodup := hNd.filter _
  change hits.length ≤ 1
  cases h : hits with
  | nil => exact Nat.zero_le 1
  | cons d1 rest =>
    cases rest with
    | nil => exact Nat.le_refl 1
    | cons d2 tail =>
      have hne : d1 ≠ d2 := by
        rw [h] at hHitsNd
        exact fun heq => (List.nodup_cons.mp hHitsNd).1 (by rw [heq]; exact .head _)
      have hm1 : d1 ∈ hits := by rw [h]; exact .head _
      have hm2 : d2 ∈ hits := by rw [h]; exact .tail _ (.head _)
      have e1 := of_decide_eq_true (List.mem_filter.mp hm1).2
      have e2 := of_decide_eq_true (List.mem_filter.mp hm2).2
      rw [hRec d1] at e1
      rw [hRec d2] at e2
      have hmulEq : gf128Mul (deltaKnown.1 ^^^ deltaKnown.2 ^^^ d1) polyVal =
          gf128Mul (deltaKnown.1 ^^^ deltaKnown.2 ^^^ d2) polyVal := by
        have hx := congrArg (· ^^^ δT) (e1.trans e2.symm)
        simpa only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using hx
      have hsumEq := gf128_cancel _ _ polyVal hPolyNz hmulEq
      have hdEq : d1 = d2 := by
        have hx := congrArg ((deltaKnown.1 ^^^ deltaKnown.2) ^^^ ·) hsumEq
        simpa only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using hx
      exact False.elim (hne hdEq)

/-- One seat's share of a linear check on stored additive triple shares, given `b` OPENED:
`t.a.mac · b ⊕ t.c.mac`. Opening `b` makes the triple public in `b` and so consumes it (a Beaver
multiplication that used it would open its input). `aurora_dealerless_trio.rs` does not run this
check: its Round-4/5 sacrifice is the quadratic one on RSS views (`trioSacrificeSeatShare`), which
opens nothing but the padded `T` sums. This check is an after-the-fact audit of a stock whose
triples are then discarded. -/
@[inline, expose] def beaverTripleSeatSacrificeShare (t : BeaverTripleShare) (bOpen : Bool) :
    BitVec 128 :=
  gf128Mul t.a.mac (boolToBv128 bOpen) ^^^ t.c.mac

/-- Residual of the `b`-opening audit over one triple `(t0, t1, t2)`: `b` is reconstructed in the
clear from the three shares, then each seat's `beaverTripleSeatSacrificeShare` is XORed
(`Δ · (a ∧ b ⊕ c)` under valid MACs). -/
@[expose] def beaverTripleSacrificeResidual (t0 t1 t2 : BeaverTripleShare) : BitVec 128 :=
  let b := xor (xor t0.b.share t1.b.share) t2.b.share
  beaverTripleSeatSacrificeShare t0 b ^^^
  beaverTripleSeatSacrificeShare t1 b ^^^
  beaverTripleSeatSacrificeShare t2 b

/-- Batched `b`-opening audit of stored `BeaverTripleShare` lists at challenge `ψ ∈ GF(2^128)`.
It is computed jointly from all three seats' shares (no corrupted seat is modelled) and it
consumes every triple it checks. -/
@[expose] def beaverSacrificeBatchCheck (ψ : BitVec 128)
    (ts0 ts1 ts2 : List BeaverTripleShare) : Bool :=
  let res := List.zipWith (fun t01 t2 => beaverTripleSacrificeResidual t01.1 t01.2 t2)
    (List.zip ts0 ts1) ts2
  horner gf128RingModel ψ res == 0#128

/-- **Theorem B (`beaver_sacrifice_sound`), the `b`-opening stock audit**:
Given `n` stored `BeaverTripleShare` triples `(ts0, ts1, ts2)` whose `a` and `c` MACs hold under
`Δ = d0 ⊕ d1 ⊕ d2 ≠ 0#128`, if one triple has `c_i ≠ a_i ∧ b_i`, the audit
`beaverSacrificeBatchCheck` accepts on fewer than `n` challenges in any `Nodup` pool. The audit
opens every `b_i`, so the triples it passes are spent; the check that keeps triples secret, and
the one the Rust engine runs, is `beaver_sacrifice_rss_sound` (with
`trio_sacrifice_substitution_one_world` for a corrupted seat). -/
theorem beaver_sacrifice_sound (d0 d1 d2 : BitVec 128)
    (ts0 ts1 ts2 : List BeaverTripleShare)
    (hL1 : ts1.length = ts0.length) (hL2 : ts2.length = ts0.length)
    (hDeltaNz : d0 ^^^ d1 ^^^ d2 ≠ 0#128)
    (hAuth : ∀ i (hi : i < ts0.length),
      TrioAuthOk (d0 ^^^ d1 ^^^ d2) ts0[i].a (ts1[i]'(by omega)).a (ts2[i]'(by omega)).a ∧
      TrioAuthOk (d0 ^^^ d1 ^^^ d2) ts0[i].c (ts1[i]'(by omega)).c (ts2[i]'(by omega)).c)
    (hBad : ∃ i, ∃ hi : i < ts0.length,
      xor (xor ts0[i].c.share (ts1[i]'(by omega)).c.share) (ts2[i]'(by omega)).c.share ≠
        (xor (xor ts0[i].a.share (ts1[i]'(by omega)).a.share) (ts2[i]'(by omega)).a.share &&
         xor (xor ts0[i].b.share (ts1[i]'(by omega)).b.share) (ts2[i]'(by omega)).b.share))
    (pool : List (BitVec 128)) (hNd : pool.Nodup) :
    (pool.filter (fun ψ => beaverSacrificeBatchCheck ψ ts0 ts1 ts2)).length ≤ ts0.length ∧
    (pool.filter (fun ψ => beaverSacrificeBatchCheck ψ ts0 ts1 ts2)).length < ts0.length := by
  let res := List.zipWith (fun t01 t2 => beaverTripleSacrificeResidual t01.1 t01.2 t2)
    (List.zip ts0 ts1) ts2
  have hResLen : res.length = ts0.length := by simp [res, hL1, hL2]
  have hNz : ∃ e ∈ res, e ≠ 0#128 := by
    obtain ⟨i, hi, hne⟩ := hBad
    refine ⟨res[i]'(by omega), List.getElem_mem (by omega), ?_⟩
    simp only [res, List.getElem_zipWith, List.getElem_zip, beaverTripleSacrificeResidual,
      beaverTripleSeatSacrificeShare]
    obtain ⟨hMa, hMc⟩ := hAuth i hi
    unfold TrioAuthOk at hMa hMc
    have hre : ∀ (m0 m1 m2 c0 c1 c2 b : BitVec 128),
        (gf128Mul m0 b ^^^ c0) ^^^ (gf128Mul m1 b ^^^ c1) ^^^ (gf128Mul m2 b ^^^ c2) =
        gf128Mul (m0 ^^^ m1 ^^^ m2) b ^^^ (c0 ^^^ c1 ^^^ c2) := by
      intro m0 m1 m2 c0 c1 c2 b
      rw [gf128Mul_xor_left, gf128Mul_xor_left]
      ac_rfl
    rw [hre, hMa, hMc, gf128Mul_assoc]
    have hab : gf128Mul (boolToBv128 (xor (xor ts0[i].a.share (ts1[i]'(by omega)).a.share)
        (ts2[i]'(by omega)).a.share))
        (boolToBv128 (xor (xor ts0[i].b.share (ts1[i]'(by omega)).b.share)
        (ts2[i]'(by omega)).b.share)) =
        boolToBv128 (xor (xor ts0[i].a.share (ts1[i]'(by omega)).a.share) (ts2[i]'(by omega)).a.share &&
          xor (xor ts0[i].b.share (ts1[i]'(by omega)).b.share) (ts2[i]'(by omega)).b.share) := by
      cases xor (xor ts0[i].a.share (ts1[i]'(by omega)).a.share) (ts2[i]'(by omega)).a.share <;>
      cases xor (xor ts0[i].b.share (ts1[i]'(by omega)).b.share) (ts2[i]'(by omega)).b.share <;>
      decide
    rw [hab, ← gf128Mul_xor_right, boolToBv128_xor']
    intro hz
    rcases gf128Mul_eq_zero _ _ hz with h0 | h0
    · exact hDeltaNz h0
    · cases h1 : (xor (xor ts0[i].a.share (ts1[i]'(by omega)).a.share) (ts2[i]'(by omega)).a.share &&
          xor (xor ts0[i].b.share (ts1[i]'(by omega)).b.share) (ts2[i]'(by omega)).b.share) <;>
      cases h2 : (xor (xor ts0[i].c.share (ts1[i]'(by omega)).c.share) (ts2[i]'(by omega)).c.share)
      · exact hne (by rw [h1, h2])
      · rw [h1, h2] at h0; exact (show (1#128 : BitVec 128) ≠ 0#128 by decide) h0
      · rw [h1, h2] at h0; exact (show (1#128 : BitVec 128) ≠ 0#128 by decide) h0
      · exact hne (by rw [h1, h2])
  have hFilt : pool.filter (fun ψ => beaverSacrificeBatchCheck ψ ts0 ts1 ts2) =
      pool.filter (fun ψ => decide (horner gf128RingModel ψ res = 0#128)) := rfl
  rw [hFilt]
  have hlt := (horner_gf128_nonzero_roots_le res hNz pool hNd).1
  rw [hResLen] at hlt
  exact ⟨Nat.le_of_lt hlt, hlt⟩

/-! ### `𝔽_{Q1}` daBit Batch Consistency Check (`dabit_q1_batch_check_sound`) -/

private theorem ring_sub3_rearr {R : Type} (C : CommRingModel R)
    (x0 x1 x2 y0 y1 y2 : R) :
    C.add (C.add (C.ringSub x0 y0) (C.ringSub x1 y1)) (C.ringSub x2 y2) =
    C.ringSub (C.add (C.add x0 x1) x2) (C.add (C.add y0 y1) y2) := by
  unfold CommRingModel.ringSub
  rw [C.ringNeg_add_distrib, C.ringNeg_add_distrib]
  calc C.add (C.add (C.add x0 (C.neg y0)) (C.add x1 (C.neg y1))) (C.add x2 (C.neg y2))
      = C.add (C.add (C.add x0 x1) (C.add (C.neg y0) (C.neg y1))) (C.add x2 (C.neg y2)) := by
          congr 1; exact C.add_four_interchange x0 x1 (C.neg y0) (C.neg y1)
    _ = C.add (C.add (C.add x0 x1) x2) (C.add (C.add (C.neg y0) (C.neg y1)) (C.neg y2)) :=
          C.add_four_interchange _ _ _ _

private theorem ring_drop_zero_sum_pad {R : Type} (C : CommRingModel R)
    (a0 a1 a2 : R) (padT : TrioRss R) :
    C.add (C.add (C.add a0 (C.ringSub padT.s01 padT.s20))
                 (C.add a1 (C.ringSub padT.s12 padT.s01)))
          (C.add a2 (C.ringSub padT.s20 padT.s12)) =
    C.add (C.add a0 a1) a2 := by
  have hPadZero : C.add (C.add (C.ringSub padT.s01 padT.s20) (C.ringSub padT.s12 padT.s01))
      (C.ringSub padT.s20 padT.s12) = C.zero := by
    have h := trioRerandAdditive_sum_eq C ⟨C.zero, C.zero, C.zero⟩ padT
    simpa [trioRerandAdditiveParty, TrioRss.view, TrioRss.reconstruct, C.zero_add, C.add_zero] using h
  calc C.add (C.add (C.add a0 (C.ringSub padT.s01 padT.s20))
                    (C.add a1 (C.ringSub padT.s12 padT.s01)))
             (C.add a2 (C.ringSub padT.s20 padT.s12))
      = C.add (C.add (C.add a0 a1)
                     (C.add (C.ringSub padT.s01 padT.s20) (C.ringSub padT.s12 padT.s01)))
              (C.add a2 (C.ringSub padT.s20 padT.s12)) := by
          congr 1; exact C.add_four_interchange _ _ _ _
    _ = C.add (C.add (C.add a0 a1) a2)
              (C.add (C.add (C.ringSub padT.s01 padT.s20) (C.ringSub padT.s12 padT.s01))
                     (C.ringSub padT.s20 padT.s12)) :=
          C.add_four_interchange _ _ _ _
    _ = C.add (C.add a0 a1) a2 := by rw [hPadZero, C.add_zero]

/-- One seat's `𝔽_{Q1}` linear-combination SPDZ check share comparing its `q1Mac0` shares against
the opened daBit bits `bs` at Horner challenge `θ : Fin Q1`. -/
@[expose] def dabitQ1SeatCheckShare (θ : Fin Q1) (ds : List DaBitShare)
    (bs : List Bool) (alphaShare : Nat) : Fin Q1 :=
  let mAgg := horner fpQ1RingModel θ (ds.map (fun d => ⟨d.q1Mac0 % Q1, Nat.mod_lt _ q1_pos⟩))
  let bAgg := horner fpQ1RingModel θ (bs.map boolToFinQ1)
  let aFin : Fin Q1 := ⟨alphaShare % Q1, Nat.mod_lt _ q1_pos⟩
  fpQ1RingModel.ringSub mAgg (fpQ1RingModel.mul bAgg aFin)

/-- Executable 3-seat `𝔽_{Q1}` linear-combination daBit consistency check at challenge `θ : Fin Q1`. -/
@[expose] def dabitQ1BatchCheck (θ : Fin Q1) (ds0 ds1 ds2 : List DaBitShare)
    (alpha0 alpha1 alpha2 : Nat) : Bool :=
  let bs := List.zipWith (fun d01 d2 => xor (xor d01.1.bit.share d01.2.bit.share) d2.bit.share)
    (List.zip ds0 ds1) ds2
  let s0 := dabitQ1SeatCheckShare θ ds0 bs alpha0
  let s1 := dabitQ1SeatCheckShare θ ds1 bs alpha1
  let s2 := dabitQ1SeatCheckShare θ ds2 bs alpha2
  fpQ1RingModel.add (fpQ1RingModel.add s0 s1) s2 == fpQ1RingModel.zero

private theorem fpQ1_add3_val (x y z : Fin Q1) :
    (fpQ1RingModel.add (fpQ1RingModel.add x y) z).val = (x.val + y.val + z.val) % Q1 := by
  simp only [fpQ1RingModel]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem dabitQ1BatchCheck_sum (θ : Fin Q1) (ds0 ds1 ds2 : List DaBitShare)
    (alpha0 alpha1 alpha2 : Nat) (alpha : Fin Q1)
    (hL1 : ds1.length = ds0.length) (hL2 : ds2.length = ds0.length)
    (hAlpha : (alpha0 + alpha1 + alpha2) % Q1 = alpha.val)
    (hMacAuth : ∀ i (hi : i < ds0.length),
      (ds0[i].q1Mac0 + (ds1[i]'(by omega)).q1Mac0 + (ds2[i]'(by omega)).q1Mac0) % Q1 =
        (((ds0[i].q1Share + (ds1[i]'(by omega)).q1Share + (ds2[i]'(by omega)).q1Share) % Q1) *
          alpha.val) % Q1) :
    let bs := List.zipWith (fun d01 d2 => xor (xor d01.1.bit.share d01.2.bit.share) d2.bit.share)
      (List.zip ds0 ds1) ds2
    fpQ1RingModel.add
      (fpQ1RingModel.add (dabitQ1SeatCheckShare θ ds0 bs alpha0)
        (dabitQ1SeatCheckShare θ ds1 bs alpha1))
      (dabitQ1SeatCheckShare θ ds2 bs alpha2) =
    fpQ1RingModel.mul alpha
      (horner fpQ1RingModel θ
        (List.zipWith (fun d01 d2 =>
          let q : Fin Q1 := ⟨(d01.1.q1Share + d01.2.q1Share + d2.q1Share) % Q1, Nat.mod_lt _ q1_pos⟩
          let b : Fin Q1 := boolToFinQ1 (xor (xor d01.1.bit.share d01.2.bit.share) d2.bit.share)
          fpQ1RingModel.ringSub q b) (List.zip ds0 ds1) ds2)) := by
  intro bs
  let F := fpQ1RingModel
  let m0 := ds0.map (fun d => (⟨d.q1Mac0 % Q1, Nat.mod_lt _ q1_pos⟩ : Fin Q1))
  let m1 := ds1.map (fun d => (⟨d.q1Mac0 % Q1, Nat.mod_lt _ q1_pos⟩ : Fin Q1))
  let m2 := ds2.map (fun d => (⟨d.q1Mac0 % Q1, Nat.mod_lt _ q1_pos⟩ : Fin Q1))
  let bAgg := horner F θ (bs.map boolToFinQ1)
  let a0 : Fin Q1 := ⟨alpha0 % Q1, Nat.mod_lt _ q1_pos⟩
  let a1 : Fin Q1 := ⟨alpha1 % Q1, Nat.mod_lt _ q1_pos⟩
  let a2 : Fin Q1 := ⟨alpha2 % Q1, Nat.mod_lt _ q1_pos⟩
  have hAlphaEq : F.add (F.add a0 a1) a2 = alpha := by
    apply Fin.ext
    rw [fpQ1_add3_val]
    have hmod : (alpha0 % Q1 + alpha1 % Q1 + alpha2 % Q1) % Q1 = (alpha0 + alpha1 + alpha2) % Q1 := by
      rw [Nat.add_mod (alpha0 % Q1 + alpha1 % Q1), Nat.add_mod (alpha0 % Q1), Nat.mod_mod,
        Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod alpha0 alpha1, ← Nat.add_mod (alpha0 + alpha1) alpha2]
    exact hmod.trans hAlpha
  dsimp only [dabitQ1SeatCheckShare]
  rw [ring_sub3_rearr F]
  have hBsum : F.add (F.add (F.mul bAgg a0) (F.mul bAgg a1)) (F.mul bAgg a2) =
      F.mul alpha bAgg := by
    rw [← F.left_distrib, ← F.left_distrib, hAlphaEq, F.mul_comm]
  rw [hBsum]
  have hlen01 : m0.length = m1.length := by simp [m0, m1, hL1]
  have hlen012 : (List.zipWith F.add m0 m1).length = m2.length := by simp [m0, m1, m2, hL1, hL2]
  rw [← horner_add F θ m0 m1 hlen01, ← horner_add F θ _ m2 hlen012,
    ← horner_mul_const F θ alpha (bs.map boolToFinQ1)]
  have hlenSub : (List.zipWith F.add (List.zipWith F.add m0 m1) m2).length =
      ((bs.map boolToFinQ1).map (F.mul alpha)).length := by
    simp [m0, m1, m2, bs, hL1, hL2]
  rw [← horner_sub F θ _ _ hlenSub, ← horner_mul_const F θ alpha]
  congr 1
  apply List.ext_getElem
  · simp [m0, m1, m2, bs, hL1, hL2]
  · intro i hi1 hi2
    have hi : i < ds0.length := by simp [hL1, hL2] at hi2; omega
    simp only [m0, m1, m2, bs, List.getElem_zipWith, List.getElem_zip, List.getElem_map]
    have hMsum : F.add (F.add ⟨ds0[i].q1Mac0 % Q1, Nat.mod_lt _ q1_pos⟩
        ⟨(ds1[i]'(by omega)).q1Mac0 % Q1, Nat.mod_lt _ q1_pos⟩)
        ⟨(ds2[i]'(by omega)).q1Mac0 % Q1, Nat.mod_lt _ q1_pos⟩ =
        F.mul alpha ⟨(ds0[i].q1Share + (ds1[i]'(by omega)).q1Share +
          (ds2[i]'(by omega)).q1Share) % Q1, Nat.mod_lt _ q1_pos⟩ := by
      apply Fin.ext
      rw [fpQ1_add3_val]
      have hmod : (ds0[i].q1Mac0 % Q1 + (ds1[i]'(by omega)).q1Mac0 % Q1 +
          (ds2[i]'(by omega)).q1Mac0 % Q1) % Q1 =
          (ds0[i].q1Mac0 + (ds1[i]'(by omega)).q1Mac0 + (ds2[i]'(by omega)).q1Mac0) % Q1 := by
        rw [Nat.add_mod (_ % Q1 + _ % Q1), Nat.add_mod (_ % Q1), Nat.mod_mod, Nat.mod_mod,
          Nat.mod_mod, ← Nat.add_mod ds0[i].q1Mac0, ← Nat.add_mod]
      rw [hmod, hMacAuth i hi]
      simp only [F, fpQ1RingModel]
      rw [Nat.mul_comm]
    rw [hMsum]
    unfold CommRingModel.ringSub
    rw [F.left_distrib, F.ringMul_neg_right]

/-- **Honest `𝔽_{Q1}` daBit Batch Check Completeness**: valid daBits pass for every `θ : Fin Q1`. -/
theorem dabit_q1_batch_check_honest_accepts (θ : Fin Q1)
    (ds0 ds1 ds2 : List DaBitShare) (alpha0 alpha1 alpha2 : Nat)
    (delta : BitVec 128) (alpha1Key : Nat) (alpha : Fin Q1)
    (hL1 : ds1.length = ds0.length) (hL2 : ds2.length = ds0.length)
    (hAlpha : (alpha0 + alpha1 + alpha2) % Q1 = alpha.val)
    (hOk : ∀ i (hi : i < ds0.length),
      TrioDaBitOk delta alpha.val alpha1Key ds0[i] (ds1[i]'(by omega)) (ds2[i]'(by omega))) :
    dabitQ1BatchCheck θ ds0 ds1 ds2 alpha0 alpha1 alpha2 = true := by
  unfold dabitQ1BatchCheck
  rw [beq_iff_eq]
  have hMacAuth : ∀ i (hi : i < ds0.length),
      (ds0[i].q1Mac0 + (ds1[i]'(by omega)).q1Mac0 + (ds2[i]'(by omega)).q1Mac0) % Q1 =
        (((ds0[i].q1Share + (ds1[i]'(by omega)).q1Share + (ds2[i]'(by omega)).q1Share) % Q1) *
          alpha.val) % Q1 := by
    intro i hi
    have h := hOk i hi
    rw [h.2.1, h.2.2.1]
  rw [dabitQ1BatchCheck_sum θ ds0 ds1 ds2 alpha0 alpha1 alpha2 alpha hL1 hL2 hAlpha hMacAuth]
  have hzero : List.zipWith (fun d01 d2 =>
      let q : Fin Q1 := ⟨(d01.1.q1Share + d01.2.q1Share + d2.q1Share) % Q1, Nat.mod_lt _ q1_pos⟩
      let b : Fin Q1 := boolToFinQ1 (xor (xor d01.1.bit.share d01.2.bit.share) d2.bit.share)
      fpQ1RingModel.ringSub q b) (List.zip ds0 ds1) ds2 =
      List.replicate ds0.length fpQ1RingModel.zero := by
    apply List.ext_getElem
    · simp [hL1, hL2]
    · intro i hi1 hi2
      have hi : i < ds0.length := by simpa using hi2
      simp only [List.getElem_zipWith, List.getElem_zip, List.getElem_replicate]
      have hq : (⟨(ds0[i].q1Share + (ds1[i]'(by omega)).q1Share + (ds2[i]'(by omega)).q1Share) % Q1,
          Nat.mod_lt _ q1_pos⟩ : Fin Q1) =
          boolToFinQ1 (xor (xor ds0[i].bit.share (ds1[i]'(by omega)).bit.share)
            (ds2[i]'(by omega)).bit.share) := by
        apply Fin.ext
        exact (hOk i hi).2.1
      rw [hq, fpQ1RingModel.ringSub_self]
  rw [hzero, horner_replicate_zero, fpQ1RingModel.mul_zero]

/-- **Theorem C (`dabit_q1_batch_check_sound`)**:
Given `m = ds0.length` candidate `DaBitShare`s whose `𝔽_{Q1}` MACs authenticate their `q1Share`s
under `alpha ≠ 0`, if at least one candidate has
`(d0.q1Share + d1.q1Share + d2.q1Share) % Q1 ≠ (d0.bit.share ^^ d1.bit.share ^^ d2.bit.share).toNat`,
the linear-combination `𝔽_{Q1}` check rejects on all challenges `θ ∈ pool` (`pool : List (Fin Q1)`,
`pool.Nodup`) outside at most `m` (strictly `< m`) bad challenges! -/
theorem dabit_q1_batch_check_sound
    (ds0 ds1 ds2 : List DaBitShare) (alpha0 alpha1 alpha2 : Nat) (alpha : Fin Q1)
    (hL1 : ds1.length = ds0.length) (hL2 : ds2.length = ds0.length)
    (hAlpha : (alpha0 + alpha1 + alpha2) % Q1 = alpha.val)
    (hAlphaNz : alpha ≠ fpQ1RingModel.zero)
    (hMacAuth : ∀ i (hi : i < ds0.length),
      (ds0[i].q1Mac0 + (ds1[i]'(by omega)).q1Mac0 + (ds2[i]'(by omega)).q1Mac0) % Q1 =
        (((ds0[i].q1Share + (ds1[i]'(by omega)).q1Share + (ds2[i]'(by omega)).q1Share) % Q1) *
          alpha.val) % Q1)
    (hBad : ∃ i, ∃ hi : i < ds0.length,
      (ds0[i].q1Share + (ds1[i]'(by omega)).q1Share + (ds2[i]'(by omega)).q1Share) % Q1 ≠
        (xor (xor ds0[i].bit.share (ds1[i]'(by omega)).bit.share)
          (ds2[i]'(by omega)).bit.share).toNat)
    (pool : List (Fin Q1)) (hNd : pool.Nodup) :
    (pool.filter (fun θ => dabitQ1BatchCheck θ ds0 ds1 ds2 alpha0 alpha1 alpha2)).length ≤ ds0.length ∧
    (pool.filter (fun θ => dabitQ1BatchCheck θ ds0 ds1 ds2 alpha0 alpha1 alpha2)).length < ds0.length := by
  let errs := List.zipWith (fun d01 d2 =>
    let q : Fin Q1 := ⟨(d01.1.q1Share + d01.2.q1Share + d2.q1Share) % Q1, Nat.mod_lt _ q1_pos⟩
    let b : Fin Q1 := boolToFinQ1 (xor (xor d01.1.bit.share d01.2.bit.share) d2.bit.share)
    fpQ1RingModel.ringSub q b) (List.zip ds0 ds1) ds2
  have hErrsLen : errs.length = ds0.length := by simp [errs, hL1, hL2]
  have hNz : ∃ e ∈ errs, e ≠ fpQ1RingModel.zero := by
    obtain ⟨i, hi, hne⟩ := hBad
    refine ⟨errs[i]'(by omega), List.getElem_mem (by omega), ?_⟩
    simp only [errs, List.getElem_zipWith, List.getElem_zip]
    intro hz
    have heq := (fpQ1RingModel.neg_unique hz).trans (fpQ1RingModel.neg_neg _)
    exact hne (congrArg Fin.val heq)
  have hSub : pool.filter (fun θ => dabitQ1BatchCheck θ ds0 ds1 ds2 alpha0 alpha1 alpha2) ⊆
      pool.filter (fun θ => decide (horner fpQ1RingModel θ errs = fpQ1RingModel.zero)) := by
    intro θ hθ
    rw [List.mem_filter] at hθ ⊢
    refine ⟨hθ.1, decide_eq_true ?_⟩
    unfold dabitQ1BatchCheck at hθ
    have hz := beq_iff_eq.mp hθ.2
    rw [dabitQ1BatchCheck_sum θ ds0 ds1 ds2 alpha0 alpha1 alpha2 alpha hL1 hL2 hAlpha hMacAuth] at hz
    by_cases h0 : horner fpQ1RingModel θ errs = fpQ1RingModel.zero
    · exact h0
    · exact False.elim (fpQ1_mul_ne_zero hAlphaNz h0 hz)
  have hLe := gf128_nodup_subset_bound (hNd.filter _) hSub
  have hlt := (horner_fpQ1_nonzero_roots_le errs hNz pool hNd).1
  rw [hErrsLen] at hlt
  exact ⟨by omega, by omega⟩

/-- Generic bilinear RSS sacrifice term `localMul(mx, y) - localMul(α, p)` over ANY `CommRingModel R`. -/
@[expose] def rssBilinearSacrificeTerm {R : Type} (C : CommRingModel R)
    (mxView alphaView yView pView : R × R) : R :=
  C.ringSub
    (trioLocalMulParty C mxView yView (C.zero, C.zero))
    (trioLocalMulParty C alphaView pView (C.zero, C.zero))

/-- Generic seat-local bilinear RSS sacrifice share with zero-sum pad over ANY `CommRingModel R`. -/
@[expose] def rssBilinearSacrificeSeatShare {R : Type} (C : CommRingModel R) (θ : R)
    (mxViews yViews pViews : List (R × R)) (alphaView padView : R × R) : R :=
  let terms := List.zipWith (fun mx yp => rssBilinearSacrificeTerm C mx alphaView yp.1 yp.2)
    mxViews (List.zip yViews pViews)
  C.add (horner C θ terms) (C.ringSub padView.1 padView.2)

private theorem rssBilinearSacrifice_sum {R : Type} (C : CommRingModel R) (θ : R)
    (x y p mx : List (TrioRss R)) (alpha padT : TrioRss R)
    (hLy : y.length = x.length) (hLp : p.length = x.length) (hLmx : mx.length = x.length)
    (hMxAuth : ∀ i (hi : i < x.length),
      (mx[i]'(by omega)).reconstruct C = C.mul (alpha.reconstruct C) (x[i].reconstruct C)) :
    C.add (C.add
      (rssBilinearSacrificeSeatShare C θ (mx.map (·.view ⟨0, by decide⟩))
        (y.map (·.view ⟨0, by decide⟩)) (p.map (·.view ⟨0, by decide⟩))
        (alpha.view ⟨0, by decide⟩) (padT.view ⟨0, by decide⟩))
      (rssBilinearSacrificeSeatShare C θ (mx.map (·.view ⟨1, by decide⟩))
        (y.map (·.view ⟨1, by decide⟩)) (p.map (·.view ⟨1, by decide⟩))
        (alpha.view ⟨1, by decide⟩) (padT.view ⟨1, by decide⟩)))
      (rssBilinearSacrificeSeatShare C θ (mx.map (·.view ⟨2, by decide⟩))
        (y.map (·.view ⟨2, by decide⟩)) (p.map (·.view ⟨2, by decide⟩))
        (alpha.view ⟨2, by decide⟩) (padT.view ⟨2, by decide⟩)) =
    C.mul (alpha.reconstruct C)
      (horner C θ (List.zipWith (fun xy pi =>
        C.ringSub (C.mul (xy.1.reconstruct C) (xy.2.reconstruct C)) (pi.reconstruct C))
        (List.zip x y) p)) := by
  let tOf (q : Fin 3) := List.zipWith (fun mv yp => rssBilinearSacrificeTerm C mv (alpha.view q) yp.1 yp.2)
    (mx.map (·.view q)) (List.zip (y.map (·.view q)) (p.map (·.view q)))
  change C.add (C.add (C.add (horner C θ (tOf ⟨0, by decide⟩)) (C.ringSub padT.s01 padT.s20))
                      (C.add (horner C θ (tOf ⟨1, by decide⟩)) (C.ringSub padT.s12 padT.s01)))
               (C.add (horner C θ (tOf ⟨2, by decide⟩)) (C.ringSub padT.s20 padT.s12)) = _
  rw [ring_drop_zero_sum_pad C]
  have hlen01 : (tOf ⟨0, by decide⟩).length = (tOf ⟨1, by decide⟩).length := by simp [tOf]
  have hlen012 : (List.zipWith C.add (tOf ⟨0, by decide⟩) (tOf ⟨1, by decide⟩)).length =
      (tOf ⟨2, by decide⟩).length := by simp [tOf]
  rw [← horner_add C θ _ _ hlen01, ← horner_add C θ _ _ hlen012, ← horner_mul_const C θ]
  congr 1
  apply List.ext_getElem
  · simp [tOf, hLy, hLp, hLmx]
  · intro i hi1 hi2
    have hi : i < x.length := by simp [hLy, hLp] at hi2; omega
    simp only [tOf, List.getElem_zipWith, List.getElem_zip, List.getElem_map, rssBilinearSacrificeTerm]
    rw [ring_sub3_rearr C]
    let z0 : TrioRss R := ⟨C.zero, C.zero, C.zero⟩
    have hm1 := trioLocalMul_sum_eq C (mx[i]'(by omega)) (y[i]'(by omega)) z0
    have hm2 := trioLocalMul_sum_eq C alpha (p[i]'(by omega)) z0
    change C.ringSub
      (C.add (C.add
        (trioLocalMulParty C ((mx[i]'(by omega)).view ⟨0, by decide⟩)
          ((y[i]'(by omega)).view ⟨0, by decide⟩) (z0.view ⟨0, by decide⟩))
        (trioLocalMulParty C ((mx[i]'(by omega)).view ⟨1, by decide⟩)
          ((y[i]'(by omega)).view ⟨1, by decide⟩) (z0.view ⟨1, by decide⟩)))
        (trioLocalMulParty C ((mx[i]'(by omega)).view ⟨2, by decide⟩)
          ((y[i]'(by omega)).view ⟨2, by decide⟩) (z0.view ⟨2, by decide⟩)))
      (C.add (C.add
        (trioLocalMulParty C (alpha.view ⟨0, by decide⟩)
          ((p[i]'(by omega)).view ⟨0, by decide⟩) (z0.view ⟨0, by decide⟩))
        (trioLocalMulParty C (alpha.view ⟨1, by decide⟩)
          ((p[i]'(by omega)).view ⟨1, by decide⟩) (z0.view ⟨1, by decide⟩)))
        (trioLocalMulParty C (alpha.view ⟨2, by decide⟩)
          ((p[i]'(by omega)).view ⟨2, by decide⟩) (z0.view ⟨2, by decide⟩))) = _
    rw [hm1, hm2, hMxAuth i hi, C.mul_assoc]
    unfold CommRingModel.ringSub
    rw [C.left_distrib, C.ringMul_neg_right]

/-- **Rust-Exact `𝔽_{Q1}` daBit Step-1 / Step-2 Quadratic Sacrifice Soundness**:
Models `aurora_dealerless_trio.rs`'s Round-4/5 bilinear check `t = ∑ θ^i (M_X · Y - α · P)`
for `P = X · Y` in `𝔽_{Q1}` (covering both `P1 = B0 · B1` and `P2 = X1 · B2`). -/
theorem dabit_q1_sacrifice_step_sound
    (x y p mx : List (TrioRss (Fin Q1))) (alpha padT : TrioRss (Fin Q1))
    (hLy : y.length = x.length) (hLp : p.length = x.length) (hLmx : mx.length = x.length)
    (hAlphaNz : alpha.reconstruct fpQ1RingModel ≠ fpQ1RingModel.zero)
    (hMxAuth : ∀ i (hi : i < x.length),
      (mx[i]'(by omega)).reconstruct fpQ1RingModel =
        fpQ1RingModel.mul (alpha.reconstruct fpQ1RingModel) (x[i].reconstruct fpQ1RingModel))
    (hBad : ∃ i, ∃ hi : i < x.length,
      (p[i]'(by omega)).reconstruct fpQ1RingModel ≠
        fpQ1RingModel.mul (x[i].reconstruct fpQ1RingModel) ((y[i]'(by omega)).reconstruct fpQ1RingModel))
    (pool : List (Fin Q1)) (hNd : pool.Nodup) :
    (pool.filter (fun θ =>
      let s0 := rssBilinearSacrificeSeatShare fpQ1RingModel θ (mx.map (·.view ⟨0, by decide⟩))
        (y.map (·.view ⟨0, by decide⟩)) (p.map (·.view ⟨0, by decide⟩))
        (alpha.view ⟨0, by decide⟩) (padT.view ⟨0, by decide⟩)
      let s1 := rssBilinearSacrificeSeatShare fpQ1RingModel θ (mx.map (·.view ⟨1, by decide⟩))
        (y.map (·.view ⟨1, by decide⟩)) (p.map (·.view ⟨1, by decide⟩))
        (alpha.view ⟨1, by decide⟩) (padT.view ⟨1, by decide⟩)
      let s2 := rssBilinearSacrificeSeatShare fpQ1RingModel θ (mx.map (·.view ⟨2, by decide⟩))
        (y.map (·.view ⟨2, by decide⟩)) (p.map (·.view ⟨2, by decide⟩))
        (alpha.view ⟨2, by decide⟩) (padT.view ⟨2, by decide⟩)
      fpQ1RingModel.add (fpQ1RingModel.add s0 s1) s2 == fpQ1RingModel.zero)).length < x.length := by
  let errs := List.zipWith (fun xy pi =>
    fpQ1RingModel.ringSub (fpQ1RingModel.mul (xy.1.reconstruct fpQ1RingModel)
      (xy.2.reconstruct fpQ1RingModel)) (pi.reconstruct fpQ1RingModel)) (List.zip x y) p
  have hErrsLen : errs.length = x.length := by simp [errs, hLy, hLp]
  have hNz : ∃ e ∈ errs, e ≠ fpQ1RingModel.zero := by
    obtain ⟨i, hi, hne⟩ := hBad
    refine ⟨errs[i]'(by omega), List.getElem_mem (by omega), ?_⟩
    simp only [errs, List.getElem_zipWith, List.getElem_zip]
    intro hz
    have heq := (fpQ1RingModel.neg_unique hz).trans (fpQ1RingModel.neg_neg _)
    exact hne heq.symm
  have hSub : pool.filter (fun θ =>
      let s0 := rssBilinearSacrificeSeatShare fpQ1RingModel θ (mx.map (·.view ⟨0, by decide⟩))
        (y.map (·.view ⟨0, by decide⟩)) (p.map (·.view ⟨0, by decide⟩))
        (alpha.view ⟨0, by decide⟩) (padT.view ⟨0, by decide⟩)
      let s1 := rssBilinearSacrificeSeatShare fpQ1RingModel θ (mx.map (·.view ⟨1, by decide⟩))
        (y.map (·.view ⟨1, by decide⟩)) (p.map (·.view ⟨1, by decide⟩))
        (alpha.view ⟨1, by decide⟩) (padT.view ⟨1, by decide⟩)
      let s2 := rssBilinearSacrificeSeatShare fpQ1RingModel θ (mx.map (·.view ⟨2, by decide⟩))
        (y.map (·.view ⟨2, by decide⟩)) (p.map (·.view ⟨2, by decide⟩))
        (alpha.view ⟨2, by decide⟩) (padT.view ⟨2, by decide⟩)
      fpQ1RingModel.add (fpQ1RingModel.add s0 s1) s2 == fpQ1RingModel.zero) ⊆
      pool.filter (fun θ => decide (horner fpQ1RingModel θ errs = fpQ1RingModel.zero)) := by
    intro θ hθ
    rw [List.mem_filter] at hθ ⊢
    refine ⟨hθ.1, decide_eq_true ?_⟩
    have hz := beq_iff_eq.mp hθ.2
    rw [rssBilinearSacrifice_sum fpQ1RingModel θ x y p mx alpha padT hLy hLp hLmx hMxAuth] at hz
    by_cases h0 : horner fpQ1RingModel θ errs = fpQ1RingModel.zero
    · exact h0
    · exact False.elim (fpQ1_mul_ne_zero hAlphaNz h0 hz)
  have hLe := gf128_nodup_subset_bound (hNd.filter _) hSub
  have hlt := (horner_fpQ1_nonzero_roots_le errs hNz pool hNd).1
  rw [hErrsLen] at hlt
  omega

/-! ## 5. Point-to-Point `recipientView` Necessity & Secrecy Bijection -/

/-- Seat `i`'s local additive part of `m_{a, k} = Δ · a_k` (tag `53`, matching `trioPartyTriple`). -/
@[expose] def trioBeaverMaPart (i : TrioPartyInit) (k : Nat) : BitVec 128 :=
  let aV := i.pair hashToBool 10 k
  trioLocalMulGf128Party (trioDeltaView i) (boolToBv128 aV.1, boolToBv128 aV.2)
    (i.pair hashToU128 53 k)

/-- Active Round-1 reshare emitted by seat `p` to `nextSeat p` (mirroring
`aurora_dealerless_trio::TrioRound1Msg`): carries `c_k`, `m_{a, k}`, and `P_{1, d}`. -/
structure TrioActiveRound1Msg where
  fromPos : Fin 3
  toPos : Fin 3
  beaverC : Array Bool
  beaverMa : Array (BitVec 128)
  dabitP1 : Array (Fin Q1)
  deriving DecidableEq

/-- Build seat `i`'s Round-1 reshare message directly from `DealerlessTrioFlowClearing` seat functions. -/
@[expose] def trioPartyActiveRound1 (i : TrioPartyInit) : TrioActiveRound1Msg :=
  ⟨i.partyIdx, nextSeat i.partyIdx,
   Array.ofFn (n := i.nBeaver) fun k => trioBeaverCPart i k.val,
   Array.ofFn (n := i.nBeaver) fun k => trioBeaverMaPart i k.val,
   Array.ofFn (n := trioDaBitCount i.session.reserve) fun k => trioDaP1Part i k.val⟩

/-- Typed wire envelope exchanged by the 3 isolated seats (mirroring `aurora_dealerless_trio::TrioMsg`). -/
inductive TrioWireEnvelope where
  | round1 (msg : TrioActiveRound1Msg)
  | round2 (fromPos toPos : Fin 3) (dabitP2 : Option (Array (Fin Q1))) (coinCommit : Hash256)
  | broadcast (fromPos : Fin 3) (tag : Nat) (payload : ByteArray)
  deriving DecidableEq

/-- **Point-to-Point Transport Filter (`TrioWireEnvelope.recipientView`)**:
Matches `aurora_dealerless_trio::TrioMsg::recipient_view`:
- Round-1 reshares are delivered strictly to `toPos = (sender + 1) mod 3` and redacted to `none`
  for `(sender + 2) mod 3` (and `sender`).
- Round-2 reshares deliver `dabitP2` strictly to `toPos = (sender + 1) mod 3` and redact
  `dabitP2 := none` (leaving only the public `coinCommit`) for `(sender + 2) mod 3` (and `sender`).
- Broadcast envelopes are delivered to every seat. -/
@[expose] def TrioWireEnvelope.recipientView (env : TrioWireEnvelope) (to : Fin 3) :
    Option TrioWireEnvelope :=
  match env with
  | .round1 msg =>
    if msg.toPos = to then some (.round1 msg) else none
  | .round2 fromPos toPos dp2 cc =>
    if toPos = to then some (.round2 fromPos toPos dp2 cc)
    else some (.round2 fromPos toPos none cc)
  | .broadcast fromPos tag payload =>
    some (.broadcast fromPos tag payload)

/-- Helper selecting seat `p`'s `TrioPartyInit` from the 3 pairwise seeds. -/
@[expose] def trioPartyOf (sess : TrioSession) (s01 s12 s20 : ByteArray) (p : Fin 3) :
    TrioPartyInit :=
  match p.val with
  | 0 => trioParty0 sess s01 s12 s20
  | 1 => trioParty1 sess s01 s12 s20
  | _ => trioParty2 sess s01 s12 s20

/-- **Constructive Broadcast-Channel Exploit (`extractFromBroadcast`)**:
Given ONLY party `q = (p + 2) mod 3`'s own `TrioPartyInit`, its legitimate left Round-1 reshare
from `(q + 2) mod 3`, and the leaked raw Round-1 reshare from `p = (q + 1) mod 3`, recovers the
exact unmasked secret triple product `c_k = a_k && b_k` and `m_{a, k} = gf128Mul Δ (boolToBv128 a_k)`. -/
@[expose] def extractFromBroadcast (iq : TrioPartyInit)
    (legitLeftMsg leakedRightMsg : TrioActiveRound1Msg) (k : Nat) : Bool × BitVec 128 :=
  (xor (xor (trioBeaverCPart iq k) legitLeftMsg.beaverC[k]!) leakedRightMsg.beaverC[k]!,
   trioBeaverMaPart iq k ^^^ legitLeftMsg.beaverMa[k]! ^^^ leakedRightMsg.beaverMa[k]!)

private theorem activeRound1_beaverC (i : TrioPartyInit) (k : Nat) (hk : k < i.nBeaver) :
    (trioPartyActiveRound1 i).beaverC[k]! = trioBeaverCPart i k := by
  simp [trioPartyActiveRound1, hk]

private theorem activeRound1_beaverMa (i : TrioPartyInit) (k : Nat) (hk : k < i.nBeaver) :
    (trioPartyActiveRound1 i).beaverMa[k]! = trioBeaverMaPart i k := by
  simp [trioPartyActiveRound1, hk]

/-- **Negative Theorem (`broadcast_reshares_leaks_secret_product_and_mac`)**:
For EVERY session `sess`, EVERY three pairwise seeds `(s01, s12, s20)`, EVERY sender `p : Fin 3`
(with observer `q = prevSeat p = (p + 2) mod 3`), and EVERY triple index `k < sess.nP1 + sess.nP2`:
if `q` receives `p`'s raw Round-1 reshare message alongside its own two pairwise seeds and its
legitimate left reshare, `extractFromBroadcast` deterministically recovers:
1. the exact unmasked secret product `c_k = a_k && b_k`,
2. the exact unmasked MAC `gf128Mul Δ (boolToBv128 a_k)`,
3. the exact global MAC key `Δ` whenever `a_k = true` (and whenever the extracted MAC is nonzero)! -/
theorem broadcast_reshares_leaks_secret_product_and_mac
    (sess : TrioSession) (s01 s12 s20 : ByteArray) (p : Fin 3)
    (k : Nat) (hk : k < sess.nP1 + sess.nP2) :
    let q := prevSeat p
    let iq := trioPartyOf sess s01 s12 s20 q
    let legitLeft := trioPartyActiveRound1 (trioPartyOf sess s01 s12 s20 (prevSeat q))
    let leakedRight := trioPartyActiveRound1 (trioPartyOf sess s01 s12 s20 p)
    let aRss := trioStreamRss hashToBool sess s01 s12 s20 10 k
    let bRss := trioStreamRss hashToBool sess s01 s12 s20 11 k
    let aBit := aRss.reconstruct gf2RingModel
    let bBit := bRss.reconstruct gf2RingModel
    let delta := trioStreamDelta sess s01 s12 s20
    let extracted := extractFromBroadcast iq legitLeft leakedRight k
    extracted.1 = (aBit && bBit) ∧
    extracted.2 = gf128Mul delta (boolToBv128 aBit) ∧
    (aBit = true → extracted.2 = delta) ∧
    (extracted.2 ≠ 0#128 → extracted.2 = delta) := by
  let aRss := trioStreamRss hashToBool sess s01 s12 s20 10 k
  let bRss := trioStreamRss hashToBool sess s01 s12 s20 11 k
  let padC := trioStreamRss hashToBool sess s01 s12 s20 12 k
  let dRss := trioStreamRss hashToU128 sess s01 s12 s20 1 0
  let padMa := trioStreamRss hashToU128 sess s01 s12 s20 53 k
  let aBv : TrioRss (BitVec 128) :=
    ⟨boolToBv128 aRss.s01, boolToBv128 aRss.s12, boolToBv128 aRss.s20⟩
  have hC : xor (xor (trioBeaverCPart (trioParty0 sess s01 s12 s20) k)
        (trioBeaverCPart (trioParty1 sess s01 s12 s20) k))
        (trioBeaverCPart (trioParty2 sess s01 s12 s20) k) =
      (aRss.reconstruct gf2RingModel && bRss.reconstruct gf2RingModel) :=
    trioLocalMul_gf2_sum_eq aRss bRss padC
  have hMa : trioBeaverMaPart (trioParty0 sess s01 s12 s20) k ^^^
      trioBeaverMaPart (trioParty1 sess s01 s12 s20) k ^^^
      trioBeaverMaPart (trioParty2 sess s01 s12 s20) k =
      gf128Mul (trioStreamDelta sess s01 s12 s20) (boolToBv128 (aRss.reconstruct gf2RingModel)) := by
    have h := trioLocalMul_gf128_sum_eq dRss aBv padMa
    have ha : aBv.s01 ^^^ aBv.s12 ^^^ aBv.s20 = boolToBv128 (aRss.reconstruct gf2RingModel) := by
      simp [aBv, TrioRss.reconstruct, gf2RingModel, boolToBv128_xor']
    rw [ha] at h
    exact h
  have hBoth : ∀ (c1 c2 c3 : Bool) (m1 m2 m3 : BitVec 128),
      xor (xor c1 c2) c3 = (aRss.reconstruct gf2RingModel && bRss.reconstruct gf2RingModel) →
      m1 ^^^ m2 ^^^ m3 =
        gf128Mul (trioStreamDelta sess s01 s12 s20) (boolToBv128 (aRss.reconstruct gf2RingModel)) →
      xor (xor c1 c2) c3 = (aRss.reconstruct gf2RingModel && bRss.reconstruct gf2RingModel) ∧
      m1 ^^^ m2 ^^^ m3 =
        gf128Mul (trioStreamDelta sess s01 s12 s20) (boolToBv128 (aRss.reconstruct gf2RingModel)) ∧
      (aRss.reconstruct gf2RingModel = true → m1 ^^^ m2 ^^^ m3 = trioStreamDelta sess s01 s12 s20) ∧
      (m1 ^^^ m2 ^^^ m3 ≠ 0#128 → m1 ^^^ m2 ^^^ m3 = trioStreamDelta sess s01 s12 s20) := by
    intro c1 c2 c3 m1 m2 m3 hc hm
    refine ⟨hc, hm, ?_, ?_⟩
    · intro ht; rw [hm, ht, gf128Mul_bool]; rfl
    · intro hnz
      rw [hm, gf128Mul_bool] at hnz ⊢
      cases ha : aRss.reconstruct gf2RingModel
      · rw [ha] at hnz; exact False.elim (hnz rfl)
      · rfl
  rcases p with ⟨pv, hpv⟩
  match pv with
  | 0 =>
    have h1 : prevSeat ⟨0, hpv⟩ = ⟨2, by decide⟩ := rfl
    have h2 : prevSeat ⟨2, by decide⟩ = ⟨1, by decide⟩ := rfl
    dsimp only
    rw [h1, h2]
    simp only [trioPartyOf, extractFromBroadcast,
      activeRound1_beaverC (trioParty1 sess s01 s12 s20) k hk,
      activeRound1_beaverC (trioParty0 sess s01 s12 s20) k hk,
      activeRound1_beaverMa (trioParty1 sess s01 s12 s20) k hk,
      activeRound1_beaverMa (trioParty0 sess s01 s12 s20) k hk]
    apply hBoth
    · rw [← hC]; cases trioBeaverCPart (trioParty0 sess s01 s12 s20) k <;>
        cases trioBeaverCPart (trioParty1 sess s01 s12 s20) k <;>
        cases trioBeaverCPart (trioParty2 sess s01 s12 s20) k <;> rfl
    · rw [← hMa]; ac_rfl
  | 1 =>
    have h1 : prevSeat ⟨1, hpv⟩ = ⟨0, by decide⟩ := rfl
    have h2 : prevSeat ⟨0, by decide⟩ = ⟨2, by decide⟩ := rfl
    dsimp only
    rw [h1, h2]
    simp only [trioPartyOf, extractFromBroadcast,
      activeRound1_beaverC (trioParty2 sess s01 s12 s20) k hk,
      activeRound1_beaverC (trioParty1 sess s01 s12 s20) k hk,
      activeRound1_beaverMa (trioParty2 sess s01 s12 s20) k hk,
      activeRound1_beaverMa (trioParty1 sess s01 s12 s20) k hk]
    apply hBoth
    · rw [← hC]; cases trioBeaverCPart (trioParty0 sess s01 s12 s20) k <;>
        cases trioBeaverCPart (trioParty1 sess s01 s12 s20) k <;>
        cases trioBeaverCPart (trioParty2 sess s01 s12 s20) k <;> rfl
    · rw [← hMa]; ac_rfl
  | 2 =>
    have h1 : prevSeat ⟨2, hpv⟩ = ⟨1, by decide⟩ := rfl
    have h2 : prevSeat ⟨1, by decide⟩ = ⟨0, by decide⟩ := rfl
    dsimp only
    rw [h1, h2]
    simp only [trioPartyOf, extractFromBroadcast,
      activeRound1_beaverC (trioParty0 sess s01 s12 s20) k hk,
      activeRound1_beaverC (trioParty2 sess s01 s12 s20) k hk,
      activeRound1_beaverMa (trioParty0 sess s01 s12 s20) k hk,
      activeRound1_beaverMa (trioParty2 sess s01 s12 s20) k hk]
    apply hBoth
    · rw [← hC]; cases trioBeaverCPart (trioParty0 sess s01 s12 s20) k <;>
        cases trioBeaverCPart (trioParty1 sess s01 s12 s20) k <;>
        cases trioBeaverCPart (trioParty2 sess s01 s12 s20) k <;> rfl
    · rw [← hMa]; ac_rfl
  | pv + 3 => omega

/-- Under `recipientView to`, Round-1 delivers ONLY `prevSeat to`'s reshare (length 1) and
Round-2 delivers `dabitP2` ONLY from `prevSeat to` while redacting the other two to `none`. -/
theorem recipientView_routing_exact (sess : TrioSession) (s01 s12 s20 : ByteArray)
    (c0 c1 c2 : Hash256) (to : Fin 3) :
    let i0 := trioParty0 sess s01 s12 s20
    let i1 := trioParty1 sess s01 s12 s20
    let i2 := trioParty2 sess s01 s12 s20
    let m0 := trioPartyActiveRound1 i0
    let m1 := trioPartyActiveRound1 i1
    let m2 := trioPartyActiveRound1 i2
    let r1Envs : List TrioWireEnvelope := [.round1 m0, .round1 m1, .round1 m2]
    let r2_0 := (trioPartyRound2 i0 (trioPartyRound1 i2)).dabitP2
    let r2_1 := (trioPartyRound2 i1 (trioPartyRound1 i0)).dabitP2
    let r2_2 := (trioPartyRound2 i2 (trioPartyRound1 i1)).dabitP2
    let r2Envs : List TrioWireEnvelope :=
      [.round2 ⟨0, by decide⟩ ⟨1, by decide⟩ (some r2_0) c0,
       .round2 ⟨1, by decide⟩ ⟨2, by decide⟩ (some r2_1) c1,
       .round2 ⟨2, by decide⟩ ⟨0, by decide⟩ (some r2_2) c2]
    r1Envs.filterMap (·.recipientView to) =
      [.round1 (trioPartyActiveRound1 (trioPartyOf sess s01 s12 s20 (prevSeat to)))] ∧
    r2Envs.filterMap (·.recipientView to) =
      match to.val with
      | 0 => [.round2 ⟨0, by decide⟩ ⟨1, by decide⟩ none c0,
              .round2 ⟨1, by decide⟩ ⟨2, by decide⟩ none c1,
              .round2 ⟨2, by decide⟩ ⟨0, by decide⟩ (some r2_2) c2]
      | 1 => [.round2 ⟨0, by decide⟩ ⟨1, by decide⟩ (some r2_0) c0,
              .round2 ⟨1, by decide⟩ ⟨2, by decide⟩ none c1,
              .round2 ⟨2, by decide⟩ ⟨0, by decide⟩ none c2]
      | _ => [.round2 ⟨0, by decide⟩ ⟨1, by decide⟩ none c0,
              .round2 ⟨1, by decide⟩ ⟨2, by decide⟩ (some r2_1) c1,
              .round2 ⟨2, by decide⟩ ⟨0, by decide⟩ none c2] := by
  have hm0 : (trioPartyActiveRound1 (trioParty0 sess s01 s12 s20)).toPos = ⟨1, by decide⟩ := rfl
  have hm1 : (trioPartyActiveRound1 (trioParty1 sess s01 s12 s20)).toPos = ⟨2, by decide⟩ := rfl
  have hm2 : (trioPartyActiveRound1 (trioParty2 sess s01 s12 s20)).toPos = ⟨0, by decide⟩ := rfl
  rcases to with ⟨tv, htv⟩
  match tv with
  | 0 =>
    simp only [List.filterMap_cons, List.filterMap_nil, TrioWireEnvelope.recipientView,
      hm0, hm1, hm2, prevSeat, trioPartyOf]
    exact ⟨rfl, rfl⟩
  | 1 =>
    simp only [List.filterMap_cons, List.filterMap_nil, TrioWireEnvelope.recipientView,
      hm0, hm1, hm2, prevSeat, trioPartyOf]
    exact ⟨rfl, rfl⟩
  | 2 =>
    simp only [List.filterMap_cons, List.filterMap_nil, TrioWireEnvelope.recipientView,
      hm0, hm1, hm2, prevSeat, trioPartyOf]
    exact ⟨rfl, rfl⟩
  | tv + 3 => omega

/-! ### Full View-Preserving Secrecy Bijection under `recipientView to` -/

/-- Complete 3-party RSS state for `n` Beaver triples and `d` daBits under global MAC keys
`(delta, alpha0, alpha1)` and pairwise zero-sum pads. -/
structure TrioActiveRssWorld (n d : Nat) where
  delta : TrioRss (BitVec 128)
  alpha0 : TrioRss (Fin Q1)
  alpha1 : TrioRss (Fin Q1)
  beaverA : Fin n → TrioRss Bool
  beaverB : Fin n → TrioRss Bool
  padC : Fin n → TrioRss Bool
  padMa : Fin n → TrioRss (BitVec 128)
  dabitBit : Fin d → TrioRss Bool
  padP1 : Fin d → TrioRss (Fin Q1)
  padP2 : Fin d → TrioRss (Fin Q1)
  padMb0_0 : Fin d → TrioRss (Fin Q1)
  padMb0_1 : Fin d → TrioRss (Fin Q1)
  coinCommits : Fin 3 → Hash256

/-- Seat `p`'s local Round-1 reshare emitted in `TrioActiveRssWorld` (`beaverC`, `beaverMa`,
`dabitP1`, `dabitMb0_0`, `dabitMb0_1`). -/
@[expose] def TrioActiveRssWorld.round1From {n d : Nat} (w : TrioActiveRssWorld n d) (p : Fin 3) :
    (Fin n → Bool) × (Fin n → BitVec 128) × (Fin d → Fin Q1) × (Fin d → Fin Q1) × (Fin d → Fin Q1) :=
  (fun k => trioLocalMulParty gf2RingModel ((w.beaverA k).view p) ((w.beaverB k).view p) ((w.padC k).view p),
   fun k => trioLocalMulGf128Party (w.delta.view p)
     (boolToBv128 ((w.beaverA k).view p).1, boolToBv128 ((w.beaverA k).view p).2) ((w.padMa k).view p),
   fun k => trioLocalMulParty fpQ1RingModel
     (daB0Of p.val ((w.dabitBit k).view p)) (daB1Of p.val ((w.dabitBit k).view p)) ((w.padP1 k).view p),
   fun k => trioLocalMulParty fpQ1RingModel (w.alpha0.view p)
     (daB0Of p.val ((w.dabitBit k).view p)) ((w.padMb0_0 k).view p),
   fun k => trioLocalMulParty fpQ1RingModel (w.alpha1.view p)
     (daB0Of p.val ((w.dabitBit k).view p)) ((w.padMb0_1 k).view p))

/-- Seat `p`'s local Round-2 `dabitP2` reshare emitted in `TrioActiveRssWorld`. -/
@[expose] def TrioActiveRssWorld.round2P2From {n d : Nat} (w : TrioActiveRssWorld n d) (p : Fin 3) :
    Fin d → Fin Q1 :=
  fun k =>
    let bV := (w.dabitBit k).view p
    let p1R := (w.round1From p).2.2.1 k
    let p1L := (w.round1From (prevSeat p)).2.2.1 k
    let x1V := daX1Of p.val bV p1R p1L
    trioLocalMulParty fpQ1RingModel x1V (daB2Of p.val bV) ((w.padP2 k).view p)

/-- Party `to`'s view through Round 2 under `recipientView to`, for the values this world carries:
its own two pairwise share views of the keys, triple and daBit inputs and pads, the single Round-1
reshare from `prevSeat to`, the single Round-2 `dabitP2` reshare from `prevSeat to`, and the three
coin commitments. It leaves out what `aurora_dealerless_trio.rs` also sends: the Round-1 mask MACs
`mr_gf2` and `mr1_q1`, the Round-2 `dabit_mx1` and `mr2_q1`, the Round-3 coins, the Round-4 `v` and
Round-5 `z` Compare-View openings, the revealed `T` sums, and the range-check layers. The Rust wire
masking of reshares (`reshare_mask`) is not modelled: it hides reshares from carriers, while
`recipientView` already says which party receives each one. -/
structure TrioRecipientView (n d : Nat) where
  deltaView : BitVec 128 × BitVec 128
  alpha0View : Fin Q1 × Fin Q1
  alpha1View : Fin Q1 × Fin Q1
  beaverAView : Fin n → Bool × Bool
  beaverBView : Fin n → Bool × Bool
  padCView : Fin n → Bool × Bool
  padMaView : Fin n → BitVec 128 × BitVec 128
  dabitBitView : Fin d → Bool × Bool
  padP1View : Fin d → Fin Q1 × Fin Q1
  padP2View : Fin d → Fin Q1 × Fin Q1
  padMb0_0View : Fin d → Fin Q1 × Fin Q1
  padMb0_1View : Fin d → Fin Q1 × Fin Q1
  r1FromLeft : (Fin n → Bool) × (Fin n → BitVec 128) × (Fin d → Fin Q1) × (Fin d → Fin Q1) × (Fin d → Fin Q1)
  r2P2FromLeft : Fin d → Fin Q1
  coinCommits : Fin 3 → Hash256

@[expose] def TrioActiveRssWorld.viewOf {n d : Nat} (w : TrioActiveRssWorld n d) (to : Fin 3) :
    TrioRecipientView n d :=
  { deltaView := w.delta.view to
    alpha0View := w.alpha0.view to
    alpha1View := w.alpha1.view to
    beaverAView := fun k => (w.beaverA k).view to
    beaverBView := fun k => (w.beaverB k).view to
    padCView := fun k => (w.padC k).view to
    padMaView := fun k => (w.padMa k).view to
    dabitBitView := fun k => (w.dabitBit k).view to
    padP1View := fun k => (w.padP1 k).view to
    padP2View := fun k => (w.padP2 k).view to
    padMb0_0View := fun k => (w.padMb0_0 k).view to
    padMb0_1View := fun k => (w.padMb0_1 k).view to
    r1FromLeft := w.round1From (prevSeat to)
    r2P2FromLeft := w.round2P2From (prevSeat to)
    coinCommits := w.coinCommits }

/-- Shift ONLY the single RSS component missing from party `to` (`s12` for `to=0`, `s20` for `to=1`,
`s01` for `to=2`) by `+ shift` in ring `C`. -/
@[expose] def shiftMissingComp {R : Type} (C : CommRingModel R) (to : Fin 3)
    (x : TrioRss R) (shift : R) : TrioRss R :=
  match to.val with
  | 0 => ⟨x.s01, C.add x.s12 shift, x.s20⟩
  | 1 => ⟨x.s01, x.s12, C.add x.s20 shift⟩
  | _ => ⟨C.add x.s01 shift, x.s12, x.s20⟩

private theorem shiftMissingComp_view_eq {R : Type} (C : CommRingModel R) (to : Fin 3)
    (x : TrioRss R) (shift : R) :
    (shiftMissingComp C to x shift).view to = x.view to := by
  rcases to with ⟨tv, htv⟩
  match tv with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | tv + 3 => omega

private theorem shiftMissingComp_add {R : Type} (C : CommRingModel R) (to : Fin 3)
    (x : TrioRss R) (s1 s2 : R) :
    shiftMissingComp C to (shiftMissingComp C to x s1) s2 =
      shiftMissingComp C to x (C.add s1 s2) := by
  rcases to with ⟨tv, htv⟩
  match tv with
  | 0 => simp [shiftMissingComp, C.add_assoc]
  | 1 => simp [shiftMissingComp, C.add_assoc]
  | 2 => simp [shiftMissingComp, C.add_assoc]
  | tv + 3 => omega

private theorem shiftMissingComp_zero {R : Type} (C : CommRingModel R) (to : Fin 3)
    (x : TrioRss R) : shiftMissingComp C to x C.zero = x := by
  rcases to with ⟨tv, htv⟩
  match tv with
  | 0 => simp [shiftMissingComp, C.add_zero]
  | 1 => simp [shiftMissingComp, C.add_zero]
  | 2 => simp [shiftMissingComp, C.add_zero]
  | tv + 3 => omega

/-- Explicit view-preserving retargeting of `w : TrioActiveRssWorld n d` to ANY target global MAC
keys `(Δ', α0', α1')` while holding party `to`'s ENTIRE view (all 2-share views + every reshare
delivered by `recipientView to`) bit-for-bit invariant! -/
@[expose] def retargetTrioWorld {n d : Nat} (to : Fin 3) (w : TrioActiveRssWorld n d)
    (deltaTarget : BitVec 128) (alpha0Target alpha1Target : Fin Q1) :
    TrioActiveRssWorld n d :=
  let F := fpQ1RingModel
  let dDiff := deltaTarget ^^^ w.delta.reconstruct gf128RingModel
  let a0Diff := F.ringSub alpha0Target (w.alpha0.reconstruct F)
  let a1Diff := F.ringSub alpha1Target (w.alpha1.reconstruct F)
  { w with
    delta := TrioRss.complete gf128RingModel to (w.delta.view to) deltaTarget
    alpha0 := TrioRss.complete F to (w.alpha0.view to) alpha0Target
    alpha1 := TrioRss.complete F to (w.alpha1.view to) alpha1Target
    padMa := fun k =>
      let aLeftRight := ((w.beaverA k).view (prevSeat to)).1
      shiftMissingComp gf128RingModel to (w.padMa k) (gf128Mul dDiff (boolToBv128 aLeftRight))
    padMb0_0 := fun k =>
      let b0LeftRight := (daB0Of (prevSeat to).val ((w.dabitBit k).view (prevSeat to))).1
      shiftMissingComp F to (w.padMb0_0 k) (F.mul a0Diff b0LeftRight)
    padMb0_1 := fun k =>
      let b0LeftRight := (daB0Of (prevSeat to).val ((w.dabitBit k).view (prevSeat to))).1
      shiftMissingComp F to (w.padMb0_1 k) (F.mul a1Diff b0LeftRight) }

private theorem complete_eq_shiftMissing {R : Type} (C : CommRingModel R) (to : Fin 3)
    (x : TrioRss R) (target : R) :
    TrioRss.complete C to (x.view to) target =
      shiftMissingComp C to x (C.ringSub target (x.reconstruct C)) := by
  have hdiff : ∀ a b c : R,
      C.ringSub (C.ringSub target a) b = C.add c (C.ringSub target (C.add (C.add a c) b)) := by
    intro a b c
    unfold CommRingModel.ringSub
    rw [C.ringNeg_add_distrib, C.ringNeg_add_distrib]
    calc C.add (C.add target (C.neg a)) (C.neg b)
        = C.add (C.add (C.add target (C.neg a)) (C.neg b)) (C.add c (C.neg c)) := by
            rw [C.add_right_neg, C.add_zero]
      _ = C.add c (C.add target (C.add (C.add (C.neg a) (C.neg c)) (C.neg b))) := by
            rw [C.add_comm (C.add _ _), C.add_assoc c, C.add_comm (C.neg c)]
            congr 1
            calc C.add (C.add (C.add target (C.neg a)) (C.neg b)) (C.neg c)
                = C.add (C.add target (C.neg a)) (C.add (C.neg b) (C.neg c)) := C.add_assoc _ _ _
              _ = C.add target (C.add (C.neg a) (C.add (C.neg b) (C.neg c))) := C.add_assoc _ _ _
              _ = C.add target (C.add (C.add (C.neg a) (C.neg c)) (C.neg b)) := by
                    congr 1; rw [C.add_comm (C.neg b) (C.neg c), ← C.add_assoc]
  rcases to with ⟨tv, htv⟩
  match tv with
  | 0 =>
    simp only [TrioRss.complete, TrioRss.view, TrioRss.reconstruct, shiftMissingComp]
    congr 1
    exact hdiff x.s01 x.s20 x.s12
  | 1 =>
    simp only [TrioRss.complete, TrioRss.view, TrioRss.reconstruct, shiftMissingComp]
    congr 1
    have h1 := hdiff x.s12 x.s01 x.s20
    have hcomm : C.add (C.add x.s12 x.s20) x.s01 = C.add (C.add x.s01 x.s12) x.s20 := by
      rw [C.add_comm (C.add x.s12 x.s20), ← C.add_assoc]
    rwa [hcomm] at h1
  | 2 =>
    simp only [TrioRss.complete, TrioRss.view, TrioRss.reconstruct, shiftMissingComp]
    congr 1
    have h1 := hdiff x.s20 x.s12 x.s01
    have hcomm : C.add (C.add x.s20 x.s01) x.s12 = C.add (C.add x.s01 x.s12) x.s20 := by
      rw [C.add_comm x.s20 x.s01, C.add_assoc, C.add_comm x.s20 x.s12, ← C.add_assoc]
    rwa [hcomm] at h1
  | tv + 3 => omega

private theorem prevSeat_localMulGf128_invar (to : Fin 3)
    (delta pad : TrioRss (BitVec 128)) (vView : BitVec 128 × BitVec 128) (dDiff : BitVec 128) :
    trioLocalMulGf128Party
      ((shiftMissingComp gf128RingModel to delta dDiff).view (prevSeat to))
      vView
      ((shiftMissingComp gf128RingModel to pad (gf128Mul dDiff vView.1)).view (prevSeat to)) =
    trioLocalMulGf128Party (delta.view (prevSeat to)) vView (pad.view (prevSeat to)) := by
  rcases to with ⟨tv, htv⟩
  match tv with
  | 0 =>
    simp only [prevSeat, shiftMissingComp, TrioRss.view, trioLocalMulGf128Party, gf128RingModel,
      gf128Mul_xor_left]
    calc gf128Mul delta.s20 vView.1 ^^^ gf128Mul delta.s20 vView.2 ^^^
          (gf128Mul delta.s12 vView.1 ^^^ gf128Mul dDiff vView.1) ^^^
          pad.s20 ^^^ (pad.s12 ^^^ gf128Mul dDiff vView.1)
        = (gf128Mul delta.s20 vView.1 ^^^ gf128Mul delta.s20 vView.2 ^^^
           gf128Mul delta.s12 vView.1 ^^^ pad.s20 ^^^ pad.s12) ^^^
          (gf128Mul dDiff vView.1 ^^^ gf128Mul dDiff vView.1) := by ac_rfl
      _ = _ := by rw [BitVec.xor_self, BitVec.xor_zero]
  | 1 =>
    simp only [prevSeat, shiftMissingComp, TrioRss.view, trioLocalMulGf128Party, gf128RingModel,
      gf128Mul_xor_left]
    calc gf128Mul delta.s01 vView.1 ^^^ gf128Mul delta.s01 vView.2 ^^^
          (gf128Mul delta.s20 vView.1 ^^^ gf128Mul dDiff vView.1) ^^^
          pad.s01 ^^^ (pad.s20 ^^^ gf128Mul dDiff vView.1)
        = (gf128Mul delta.s01 vView.1 ^^^ gf128Mul delta.s01 vView.2 ^^^
           gf128Mul delta.s20 vView.1 ^^^ pad.s01 ^^^ pad.s20) ^^^
          (gf128Mul dDiff vView.1 ^^^ gf128Mul dDiff vView.1) := by ac_rfl
      _ = _ := by rw [BitVec.xor_self, BitVec.xor_zero]
  | 2 =>
    simp only [prevSeat, shiftMissingComp, TrioRss.view, trioLocalMulGf128Party, gf128RingModel,
      gf128Mul_xor_left]
    calc gf128Mul delta.s12 vView.1 ^^^ gf128Mul delta.s12 vView.2 ^^^
          (gf128Mul delta.s01 vView.1 ^^^ gf128Mul dDiff vView.1) ^^^
          pad.s12 ^^^ (pad.s01 ^^^ gf128Mul dDiff vView.1)
        = (gf128Mul delta.s12 vView.1 ^^^ gf128Mul delta.s12 vView.2 ^^^
           gf128Mul delta.s01 vView.1 ^^^ pad.s12 ^^^ pad.s01) ^^^
          (gf128Mul dDiff vView.1 ^^^ gf128Mul dDiff vView.1) := by ac_rfl
      _ = _ := by rw [BitVec.xor_self, BitVec.xor_zero]
  | tv + 3 => omega

private theorem prevSeat_localMulQ1_invar {R : Type} (C : CommRingModel R) (to : Fin 3)
    (alpha pad : TrioRss R) (vView : R × R) (aDiff : R) :
    trioLocalMulParty C
      ((shiftMissingComp C to alpha aDiff).view (prevSeat to))
      vView
      ((shiftMissingComp C to pad (C.mul aDiff vView.1)).view (prevSeat to)) =
    trioLocalMulParty C (alpha.view (prevSeat to)) vView (pad.view (prevSeat to)) := by
  have hcancel : ∀ a0 a1 p0 p1 : R,
      C.add (C.add (C.add (C.mul a0 vView.1) (C.mul a0 vView.2)) (C.mul (C.add a1 aDiff) vView.1))
        (C.ringSub p0 (C.add p1 (C.mul aDiff vView.1))) =
      C.add (C.add (C.add (C.mul a0 vView.1) (C.mul a0 vView.2)) (C.mul a1 vView.1))
        (C.ringSub p0 p1) := by
    intro a0 a1 p0 p1
    let base := C.add (C.mul a0 vView.1) (C.mul a0 vView.2)
    let x := C.mul a1 vView.1
    let d := C.mul aDiff vView.1
    change C.add (C.add base (C.mul (C.add a1 aDiff) vView.1)) (C.ringSub p0 (C.add p1 d)) =
      C.add (C.add base x) (C.ringSub p0 p1)
    rw [C.right_distrib]
    change C.add (C.add base (C.add x d)) (C.ringSub p0 (C.add p1 d)) = _
    unfold CommRingModel.ringSub
    rw [C.ringNeg_add_distrib]
    calc C.add (C.add base (C.add x d)) (C.add p0 (C.add (C.neg p1) (C.neg d)))
        = C.add (C.add (C.add base x) d) (C.add (C.add p0 (C.neg p1)) (C.neg d)) := by
            rw [C.add_assoc base x d, C.add_assoc p0 (C.neg p1) (C.neg d)]
      _ = C.add (C.add (C.add base x) (C.add p0 (C.neg p1))) (C.add d (C.neg d)) :=
            C.add_four_interchange _ _ _ _
      _ = C.add (C.add base x) (C.add p0 (C.neg p1)) := by
            rw [C.add_right_neg, C.add_zero]
  rcases to with ⟨tv, htv⟩
  match tv with
  | 0 =>
    simp only [prevSeat, shiftMissingComp, TrioRss.view, trioLocalMulParty]
    exact hcancel alpha.s20 alpha.s12 pad.s20 pad.s12
  | 1 =>
    simp only [prevSeat, shiftMissingComp, TrioRss.view, trioLocalMulParty]
    exact hcancel alpha.s01 alpha.s20 pad.s01 pad.s20
  | 2 =>
    simp only [prevSeat, shiftMissingComp, TrioRss.view, trioLocalMulParty]
    exact hcancel alpha.s12 alpha.s01 pad.s12 pad.s01
  | tv + 3 => omega

/-- **Positive Theorem (`recipientView_preserves_trio_secrecy_bijection`)**:
Fix ANY party `to : Fin 3` and ANY 3-party RSS world `w : TrioActiveRssWorld n d`.
For EVERY target global MAC key triple `(Δ', α0', α1')`:
1. `retargetTrioWorld to w Δ' α0' α1'` leaves party `to`'s `TrioRecipientView` (all 2-share views,
   `prevSeat to`'s Round-1 and Round-2 reshares, coin commitments) identical (`viewOf to = w.viewOf to`),
2. Reconstructs the global MAC keys to `(Δ', α0', α1')`,
3. Has an explicit two-sided inverse (retargeting back to `w`'s original keys recovers `w` exactly),
   establishing an exact bijection onto `(Δ, α0, α1)` conditioned on `to`'s entire view! -/
theorem recipientView_preserves_trio_secrecy_bijection {n d : Nat}
    (to : Fin 3) (w : TrioActiveRssWorld n d)
    (deltaTarget : BitVec 128) (alpha0Target alpha1Target : Fin Q1) :
    let w' := retargetTrioWorld to w deltaTarget alpha0Target alpha1Target
    w'.viewOf to = w.viewOf to ∧
    w'.delta.reconstruct gf128RingModel = deltaTarget ∧
    w'.alpha0.reconstruct fpQ1RingModel = alpha0Target ∧
    w'.alpha1.reconstruct fpQ1RingModel = alpha1Target ∧
    retargetTrioWorld to w'
      (w.delta.reconstruct gf128RingModel)
      (w.alpha0.reconstruct fpQ1RingModel)
      (w.alpha1.reconstruct fpQ1RingModel) = w := by
  intro w'
  let F := fpQ1RingModel
  have hD := (trio_single_party_share_bijection gf128RingModel to).1 (w.delta.view to) deltaTarget
  have hA0 := (trio_single_party_share_bijection F to).1 (w.alpha0.view to) alpha0Target
  have hA1 := (trio_single_party_share_bijection F to).1 (w.alpha1.view to) alpha1Target
  have hR1 : w'.round1From (prevSeat to) = w.round1From (prevSeat to) := by
    simp only [w', retargetTrioWorld, TrioActiveRssWorld.round1From]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ ?_)))
    · funext k
      rw [complete_eq_shiftMissing gf128RingModel to w.delta deltaTarget]
      exact prevSeat_localMulGf128_invar to w.delta (w.padMa k)
        (boolToBv128 ((w.beaverA k).view (prevSeat to)).1,
         boolToBv128 ((w.beaverA k).view (prevSeat to)).2)
        (deltaTarget ^^^ w.delta.reconstruct gf128RingModel)
    · funext k
      rw [complete_eq_shiftMissing F to w.alpha0 alpha0Target]
      exact prevSeat_localMulQ1_invar F to w.alpha0 (w.padMb0_0 k)
        (daB0Of (prevSeat to).val ((w.dabitBit k).view (prevSeat to))) _
    · funext k
      rw [complete_eq_shiftMissing F to w.alpha1 alpha1Target]
      exact prevSeat_localMulQ1_invar F to w.alpha1 (w.padMb0_1 k)
        (daB0Of (prevSeat to).val ((w.dabitBit k).view (prevSeat to))) _
  have hView : w'.viewOf to = w.viewOf to := by
    have hMaV : (fun k => (w'.padMa k).view to) = (fun k => (w.padMa k).view to) :=
      funext fun k => shiftMissingComp_view_eq gf128RingModel to (w.padMa k) _
    have hM0V : (fun k => (w'.padMb0_0 k).view to) = (fun k => (w.padMb0_0 k).view to) :=
      funext fun k => shiftMissingComp_view_eq F to (w.padMb0_0 k) _
    have hM1V : (fun k => (w'.padMb0_1 k).view to) = (fun k => (w.padMb0_1 k).view to) :=
      funext fun k => shiftMissingComp_view_eq F to (w.padMb0_1 k) _
    have hR2 : w'.round2P2From (prevSeat to) = w.round2P2From (prevSeat to) := rfl
    unfold TrioActiveRssWorld.viewOf
    have hVmk : ∀ v1 v2 : TrioRecipientView n d,
        v1.deltaView = v2.deltaView → v1.alpha0View = v2.alpha0View → v1.alpha1View = v2.alpha1View →
        v1.beaverAView = v2.beaverAView → v1.beaverBView = v2.beaverBView →
        v1.padCView = v2.padCView → v1.padMaView = v2.padMaView →
        v1.dabitBitView = v2.dabitBitView → v1.padP1View = v2.padP1View →
        v1.padP2View = v2.padP2View → v1.padMb0_0View = v2.padMb0_0View →
        v1.padMb0_1View = v2.padMb0_1View → v1.r1FromLeft = v2.r1FromLeft →
        v1.r2P2FromLeft = v2.r2P2FromLeft → v1.coinCommits = v2.coinCommits → v1 = v2 := by
      intro v1 v2; cases v1; cases v2; simp_all
    exact hVmk _ _ hD.1 hA0.1 hA1.1 rfl rfl rfl hMaV rfl rfl rfl hM0V hM1V hR1 hR2 rfl
  have hInv : retargetTrioWorld to w'
      (w.delta.reconstruct gf128RingModel)
      (w.alpha0.reconstruct F)
      (w.alpha1.reconstruct F) = w := by
    have hDinv : TrioRss.complete gf128RingModel to (w'.delta.view to)
        (w.delta.reconstruct gf128RingModel) = w.delta := by
      rw [show w'.delta.view to = w.delta.view to from hD.1]
      exact (trio_single_party_share_bijection gf128RingModel to).2.1 w.delta
    have hA0inv : TrioRss.complete F to (w'.alpha0.view to) (w.alpha0.reconstruct F) = w.alpha0 := by
      rw [show w'.alpha0.view to = w.alpha0.view to from hA0.1]
      exact (trio_single_party_share_bijection F to).2.1 w.alpha0
    have hA1inv : TrioRss.complete F to (w'.alpha1.view to) (w.alpha1.reconstruct F) = w.alpha1 := by
      rw [show w'.alpha1.view to = w.alpha1.view to from hA1.1]
      exact (trio_single_party_share_bijection F to).2.1 w.alpha1
    have hPadMaInv : (fun k =>
        shiftMissingComp gf128RingModel to (w'.padMa k)
          (gf128Mul (w.delta.reconstruct gf128RingModel ^^^ w'.delta.reconstruct gf128RingModel)
            (boolToBv128 ((w'.beaverA k).view (prevSeat to)).1))) = w.padMa := by
      funext k
      simp only [w', retargetTrioWorld, hD.2]
      rw [shiftMissingComp_add gf128RingModel]
      have hzero : gf128RingModel.add
          (gf128Mul (deltaTarget ^^^ w.delta.reconstruct gf128RingModel)
            (boolToBv128 ((w.beaverA k).view (prevSeat to)).1))
          (gf128Mul (w.delta.reconstruct gf128RingModel ^^^ deltaTarget)
            (boolToBv128 ((w.beaverA k).view (prevSeat to)).1)) = gf128RingModel.zero := by
        change gf128Mul (deltaTarget ^^^ w.delta.reconstruct gf128RingModel)
            (boolToBv128 ((w.beaverA k).view (prevSeat to)).1) ^^^
          gf128Mul (w.delta.reconstruct gf128RingModel ^^^ deltaTarget)
            (boolToBv128 ((w.beaverA k).view (prevSeat to)).1) = 0#128
        rw [BitVec.xor_comm (w.delta.reconstruct gf128RingModel) deltaTarget, BitVec.xor_self]
      rw [hzero, shiftMissingComp_zero]
    have hPadQ1Inv : ∀ (p : Fin d → TrioRss (Fin Q1)) (a : TrioRss (Fin Q1)) (t : Fin Q1),
        (fun k =>
          shiftMissingComp F to
            (shiftMissingComp F to (p k)
              (F.mul (F.ringSub t (a.reconstruct F))
                (daB0Of (prevSeat to).val ((w.dabitBit k).view (prevSeat to))).1))
            (F.mul (F.ringSub (a.reconstruct F) t)
              (daB0Of (prevSeat to).val ((w.dabitBit k).view (prevSeat to))).1)) = p := by
      intro p a t
      funext k
      rw [shiftMissingComp_add F]
      have hzero : F.add
          (F.mul (F.ringSub t (a.reconstruct F))
            (daB0Of (prevSeat to).val ((w.dabitBit k).view (prevSeat to))).1)
          (F.mul (F.ringSub (a.reconstruct F) t)
            (daB0Of (prevSeat to).val ((w.dabitBit k).view (prevSeat to))).1) = F.zero := by
        rw [← F.right_distrib]
        have hsub0 : F.add (F.ringSub t (a.reconstruct F)) (F.ringSub (a.reconstruct F) t) = F.zero := by
          unfold CommRingModel.ringSub
          calc F.add (F.add t (F.neg (a.reconstruct F))) (F.add (a.reconstruct F) (F.neg t))
              = F.add (F.add t (F.neg t)) (F.add (F.neg (a.reconstruct F)) (a.reconstruct F)) := by
                  rw [F.add_comm (a.reconstruct F) (F.neg t)]
                  exact F.add_four_interchange _ _ _ _
            _ = F.zero := by rw [F.add_right_neg, F.add_left_neg, F.zero_add]
        rw [hsub0, F.zero_mul]
      rw [hzero, shiftMissingComp_zero]
    have hMb0Inv : (fun k =>
        shiftMissingComp F to (w'.padMb0_0 k)
          (F.mul (F.ringSub (w.alpha0.reconstruct F) (w'.alpha0.reconstruct F))
            (daB0Of (prevSeat to).val ((w'.dabitBit k).view (prevSeat to))).1)) = w.padMb0_0 := by
      change (fun k => shiftMissingComp F to (w'.padMb0_0 k)
        (F.mul (F.ringSub (w.alpha0.reconstruct F) (w'.alpha0.reconstruct F))
          (daB0Of (prevSeat to).val ((w.dabitBit k).view (prevSeat to))).1)) = w.padMb0_0
      rw [show w'.alpha0.reconstruct F = alpha0Target from hA0.2]
      exact hPadQ1Inv w.padMb0_0 w.alpha0 alpha0Target
    have hMb1Inv : (fun k =>
        shiftMissingComp F to (w'.padMb0_1 k)
          (F.mul (F.ringSub (w.alpha1.reconstruct F) (w'.alpha1.reconstruct F))
            (daB0Of (prevSeat to).val ((w'.dabitBit k).view (prevSeat to))).1)) = w.padMb0_1 := by
      change (fun k => shiftMissingComp F to (w'.padMb0_1 k)
        (F.mul (F.ringSub (w.alpha1.reconstruct F) (w'.alpha1.reconstruct F))
          (daB0Of (prevSeat to).val ((w.dabitBit k).view (prevSeat to))).1)) = w.padMb0_1
      rw [show w'.alpha1.reconstruct F = alpha1Target from hA1.2]
      exact hPadQ1Inv w.padMb0_1 w.alpha1 alpha1Target
    have hWmk : ∀ w1 w2 : TrioActiveRssWorld n d,
        w1.delta = w2.delta → w1.alpha0 = w2.alpha0 → w1.alpha1 = w2.alpha1 →
        w1.beaverA = w2.beaverA → w1.beaverB = w2.beaverB → w1.padC = w2.padC →
        w1.padMa = w2.padMa → w1.dabitBit = w2.dabitBit → w1.padP1 = w2.padP1 →
        w1.padP2 = w2.padP2 → w1.padMb0_0 = w2.padMb0_0 → w1.padMb0_1 = w2.padMb0_1 →
        w1.coinCommits = w2.coinCommits → w1 = w2 := by
      intro w1 w2; cases w1; cases w2; simp_all
    exact hWmk _ w hDinv hA0inv hA1inv rfl rfl rfl hPadMaInv rfl rfl rfl hMb0Inv hMb1Inv rfl
  exact ⟨hView, hD.2, hA0.2, hA1.2, hInv⟩

/-! ## 6. A Corrupted Seat's Round-1 Reshare, Against the Engine's Seats and the View Bijection

Sections 4 and 5 state their checks over arbitrary RSS values. This section ties them to the seats
of `DealerlessTrioFlowClearing` and to each other.

- `trio_round1_substitution_authenticated_wrong_triple`: when seat `bad` delivers ANY Round-1
  message `adv : TrioRound1Msg` in place of its own, the honest seats' `trioPartyTriple` outputs,
  completed by the one share consistent with what `bad` sent, are MAC-consistent in `a`, `b` and
  `c` under the seats' `Δ`, and `c` is off by exactly the substitution. MACs cannot catch it; only a
  sacrifice can (`trio_round1_substitution_triple_ok_iff`).
- `trioActiveRssWorld_round1From_engine`: a `TrioActiveRssWorld` whose keys, triple inputs and pads
  are the pairwise streams of seeds `(s01, s12, s20)` reshares exactly the engine's Round-1 parts.
- `trio_sacrifice_substitution_one_world`: in any `TrioActiveRssWorld`, if `bad` substituted a `c`
  part, at most `n - 1` challenges `ψ` of any pool are roots of the defect polynomial, and on every
  other `ψ`, whatever `T` seat `bad` reveals as a function of its own view, at most ONE world of the
  family `retargetTrioWorld bad w Δ'` (one per `Δ'`, all giving `bad` the same view) accepts. With
  `ψ` and the missing `Δ` component uniform on `GF(2^128)` that is `(n - 1)/2^128 + 1/2^128`.
- `trio_substituted_sacrifice_honest_accepts`: with no substitution and an honest `T`, the run
  accepts for every `ψ`. -/

/-- Replace the component seat `p` reshares in Round 1 (its right component: `s01`, `s12`, `s20`
for `p = 0, 1, 2`) by `v`. -/
@[expose] def TrioRss.setRight {R : Type} (p : Fin 3) (x : TrioRss R) (v : R) : TrioRss R :=
  match p.val with
  | 0 => ⟨v, x.s12, x.s20⟩
  | 1 => ⟨x.s01, v, x.s20⟩
  | _ => ⟨x.s01, x.s12, v⟩

theorem TrioRss.setRight_reconstruct_gf2 (p : Fin 3) (x : TrioRss Bool) (v : Bool) :
    (TrioRss.setRight p x v).reconstruct gf2RingModel =
      xor (x.reconstruct gf2RingModel) (xor v (x.view p).1) := by
  rcases x with ⟨x0, x1, x2⟩
  rcases p with ⟨pv, hpv⟩
  match pv with
  | 0 => cases v <;> cases x0 <;> cases x1 <;> cases x2 <;> rfl
  | 1 => cases v <;> cases x0 <;> cases x1 <;> cases x2 <;> rfl
  | 2 => cases v <;> cases x0 <;> cases x1 <;> cases x2 <;> rfl
  | pv + 3 => omega

private theorem prevSeat_ne (p : Fin 3) : prevSeat p ≠ p := by
  rcases p with ⟨pv, hpv⟩
  match pv with
  | 0 => exact fun h => by cases h
  | 1 => exact fun h => by cases h
  | 2 => exact fun h => by cases h
  | pv + 3 => omega

/-- Three seats' `tripleSeat`s built from the views of ANY three RSS bits `a`, `b`, `c` (no product
relation assumed): each of `a`, `b`, `c` is MAC-consistent under `Δ = Δ01 ⊕ Δ12 ⊕ Δ20`, and the
additive shares reconstruct the RSS values. -/
theorem tripleSeat_rss_auth (a b c padA padB padC : TrioRss Bool)
    (delta padMA padMB padMC : TrioRss (BitVec 128)) (t : Fin 3 → BeaverTripleShare)
    (ht : ∀ p, t p = tripleSeat (a.view p) (b.view p) (c.view p) (delta.view p) (padA.view p)
      (padB.view p) (padC.view p) (padMA.view p) (padMB.view p) (padMC.view p)) :
    TrioAuthOk (delta.s01 ^^^ delta.s12 ^^^ delta.s20)
      (t ⟨0, by decide⟩).a (t ⟨1, by decide⟩).a (t ⟨2, by decide⟩).a ∧
    TrioAuthOk (delta.s01 ^^^ delta.s12 ^^^ delta.s20)
      (t ⟨0, by decide⟩).b (t ⟨1, by decide⟩).b (t ⟨2, by decide⟩).b ∧
    TrioAuthOk (delta.s01 ^^^ delta.s12 ^^^ delta.s20)
      (t ⟨0, by decide⟩).c (t ⟨1, by decide⟩).c (t ⟨2, by decide⟩).c ∧
    xor (xor (t ⟨0, by decide⟩).a.share (t ⟨1, by decide⟩).a.share) (t ⟨2, by decide⟩).a.share =
      a.reconstruct gf2RingModel ∧
    xor (xor (t ⟨0, by decide⟩).b.share (t ⟨1, by decide⟩).b.share) (t ⟨2, by decide⟩).b.share =
      b.reconstruct gf2RingModel ∧
    xor (xor (t ⟨0, by decide⟩).c.share (t ⟨1, by decide⟩).c.share) (t ⟨2, by decide⟩).c.share =
      c.reconstruct gf2RingModel := by
  simp only [ht]
  have hShare : ∀ (x pad : TrioRss Bool),
      xor (xor (trioRerandAdditiveParty gf2RingModel (x.view ⟨0, by decide⟩) (pad.view ⟨0, by decide⟩))
        (trioRerandAdditiveParty gf2RingModel (x.view ⟨1, by decide⟩) (pad.view ⟨1, by decide⟩)))
        (trioRerandAdditiveParty gf2RingModel (x.view ⟨2, by decide⟩) (pad.view ⟨2, by decide⟩)) =
      x.reconstruct gf2RingModel :=
    fun x pad => trioRerandAdditive_sum_eq gf2RingModel x pad
  have hMac : ∀ (x : TrioRss Bool) (padM : TrioRss (BitVec 128)) (pad : TrioRss Bool),
      TrioAuthOk (delta.s01 ^^^ delta.s12 ^^^ delta.s20)
        ⟨trioRerandAdditiveParty gf2RingModel (x.view ⟨0, by decide⟩) (pad.view ⟨0, by decide⟩),
          trioLocalMulGf128Party (delta.view ⟨0, by decide⟩)
            (boolToBv128 (x.view ⟨0, by decide⟩).1, boolToBv128 (x.view ⟨0, by decide⟩).2)
            (padM.view ⟨0, by decide⟩)⟩
        ⟨trioRerandAdditiveParty gf2RingModel (x.view ⟨1, by decide⟩) (pad.view ⟨1, by decide⟩),
          trioLocalMulGf128Party (delta.view ⟨1, by decide⟩)
            (boolToBv128 (x.view ⟨1, by decide⟩).1, boolToBv128 (x.view ⟨1, by decide⟩).2)
            (padM.view ⟨1, by decide⟩)⟩
        ⟨trioRerandAdditiveParty gf2RingModel (x.view ⟨2, by decide⟩) (pad.view ⟨2, by decide⟩),
          trioLocalMulGf128Party (delta.view ⟨2, by decide⟩)
            (boolToBv128 (x.view ⟨2, by decide⟩).1, boolToBv128 (x.view ⟨2, by decide⟩).2)
            (padM.view ⟨2, by decide⟩)⟩ := by
    intro x padM pad
    unfold TrioAuthOk
    dsimp only
    rw [hShare x pad]
    have h := trioLocalMul_gf128_sum_eq delta
      ⟨boolToBv128 x.s01, boolToBv128 x.s12, boolToBv128 x.s20⟩ padM
    rw [boolToBv128_xor', boolToBv128_xor'] at h
    exact h
  exact ⟨hMac a padMA padA, hMac b padMB padB, hMac c padMC padC, hShare a padA, hShare b padB,
    hShare c padC⟩

/-! ### Against the engine: `trioPartyTriple` under a substituted Round-1 message -/

/-- The RSS of `c_k` whose three components are the three seats' additive parts `trioBeaverCPart`. -/
@[expose] def trioCPartsRss (sess : TrioSession) (s01 s12 s20 : ByteArray) (k : Nat) : TrioRss Bool :=
  ⟨trioBeaverCPart (trioParty0 sess s01 s12 s20) k, trioBeaverCPart (trioParty1 sess s01 s12 s20) k,
   trioBeaverCPart (trioParty2 sess s01 s12 s20) k⟩

/-- Seat `p`'s Beaver triple `k` when seat `bad` delivered `adv` in place of its Round-1 message.
An honest seat runs `trioPartyTriple` verbatim on the message it received from `prevSeat p`; the
entry of seat `bad` is the one share consistent with what it sent (`tripleSeat` on its own views,
with its sent part as its right `c` component). -/
@[expose] def trioSubstitutedTriple (sess : TrioSession) (s01 s12 s20 : ByteArray) (bad : Fin 3)
    (adv : TrioRound1Msg) (k : Nat) (p : Fin 3) : BeaverTripleShare :=
  let i := trioPartyOf sess s01 s12 s20 p
  let rcv := if prevSeat p = bad then adv
    else trioPartyRound1 (trioPartyOf sess s01 s12 s20 (prevSeat p))
  if p = bad then
    tripleSeat (i.pair hashToBool 10 k) (i.pair hashToBool 11 k) (adv.beaverC[k]!, rcv.beaverC[k]!)
      (trioDeltaView i) (i.pair hashToBool 50 k) (i.pair hashToBool 51 k) (i.pair hashToBool 52 k)
      (i.pair hashToU128 53 k) (i.pair hashToU128 54 k) (i.pair hashToU128 55 k)
  else trioPartyTriple i rcv k

private theorem trioPartyOf_pair {α : Type} (sess : TrioSession) (s01 s12 s20 : ByteArray)
    (p : Fin 3) (g : Hash256 → α) (tag ctr : Nat) :
    (trioPartyOf sess s01 s12 s20 p).pair g tag ctr = (trioStreamRss g sess s01 s12 s20 tag ctr).view p := by
  rcases p with ⟨pv, hpv⟩
  match pv with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | pv + 3 => omega

private theorem substituted_c_view (sess : TrioSession) (s01 s12 s20 : ByteArray) (bad : Fin 3)
    (adv : TrioRound1Msg) (k : Nat) (hk : k < sess.nP1 + sess.nP2) (p : Fin 3) :
    (if p = bad then adv.beaverC[k]! else trioBeaverCPart (trioPartyOf sess s01 s12 s20 p) k,
     (if prevSeat p = bad then adv
      else trioPartyRound1 (trioPartyOf sess s01 s12 s20 (prevSeat p))).beaverC[k]!) =
    (TrioRss.setRight bad (trioCPartsRss sess s01 s12 s20 k) adv.beaverC[k]!).view p := by
  have h0 : (trioPartyRound1 (trioParty0 sess s01 s12 s20)).beaverC[k]! =
      trioBeaverCPart (trioParty0 sess s01 s12 s20) k := by
    have hk' : k < (trioParty0 sess s01 s12 s20).nBeaver := hk
    simp [trioPartyRound1, hk']
  have h1 : (trioPartyRound1 (trioParty1 sess s01 s12 s20)).beaverC[k]! =
      trioBeaverCPart (trioParty1 sess s01 s12 s20) k := by
    have hk' : k < (trioParty1 sess s01 s12 s20).nBeaver := hk
    simp [trioPartyRound1, hk']
  have h2 : (trioPartyRound1 (trioParty2 sess s01 s12 s20)).beaverC[k]! =
      trioBeaverCPart (trioParty2 sess s01 s12 s20) k := by
    have hk' : k < (trioParty2 sess s01 s12 s20).nBeaver := hk
    simp [trioPartyRound1, hk']
  rcases bad with ⟨bv, hbv⟩
  rcases p with ⟨pv, hpv⟩
  match bv, pv with
  | 0, 0 => (simp +decide only [prevSeat, trioPartyOf, TrioRss.setRight, TrioRss.view, trioCPartsRss, h0, h1, h2,
      Fin.mk.injEq, ↓reduceIte]) <;> rfl
  | 0, 1 => (simp +decide only [prevSeat, trioPartyOf, TrioRss.setRight, TrioRss.view, trioCPartsRss, h0, h1, h2,
      Fin.mk.injEq, ↓reduceIte]) <;> rfl
  | 0, 2 => (simp +decide only [prevSeat, trioPartyOf, TrioRss.setRight, TrioRss.view, trioCPartsRss, h0, h1, h2,
      Fin.mk.injEq, ↓reduceIte]) <;> rfl
  | 1, 0 => (simp +decide only [prevSeat, trioPartyOf, TrioRss.setRight, TrioRss.view, trioCPartsRss, h0, h1, h2,
      Fin.mk.injEq, ↓reduceIte]) <;> rfl
  | 1, 1 => (simp +decide only [prevSeat, trioPartyOf, TrioRss.setRight, TrioRss.view, trioCPartsRss, h0, h1, h2,
      Fin.mk.injEq, ↓reduceIte]) <;> rfl
  | 1, 2 => (simp +decide only [prevSeat, trioPartyOf, TrioRss.setRight, TrioRss.view, trioCPartsRss, h0, h1, h2,
      Fin.mk.injEq, ↓reduceIte]) <;> rfl
  | 2, 0 => (simp +decide only [prevSeat, trioPartyOf, TrioRss.setRight, TrioRss.view, trioCPartsRss, h0, h1, h2,
      Fin.mk.injEq, ↓reduceIte]) <;> rfl
  | 2, 1 => (simp +decide only [prevSeat, trioPartyOf, TrioRss.setRight, TrioRss.view, trioCPartsRss, h0, h1, h2,
      Fin.mk.injEq, ↓reduceIte]) <;> rfl
  | 2, 2 => (simp +decide only [prevSeat, trioPartyOf, TrioRss.setRight, TrioRss.view, trioCPartsRss, h0, h1, h2,
      Fin.mk.injEq, ↓reduceIte]) <;> rfl
  | bv + 3, _ => omega
  | _, pv + 3 => omega

/-- **A substituted Round-1 reshare yields an authenticated wrong triple**: for EVERY session, EVERY
seeds `(s01, s12, s20)`, EVERY corrupted seat `bad` and EVERY message `adv : TrioRound1Msg` it delivers
in place of its own, the triples the two honest seats build with `trioPartyTriple`, completed by the
share consistent with what `bad` sent, have `a`, `b` and `c` MAC-consistent under the seats' `Δ`, and
`c = a ∧ b ⊕ (sent part ⊕ honest part)`. -/
theorem trio_round1_substitution_authenticated_wrong_triple (sess : TrioSession)
    (s01 s12 s20 : ByteArray) (bad : Fin 3) (adv : TrioRound1Msg) (k : Nat)
    (hk : k < sess.nP1 + sess.nP2) :
    let t := trioSubstitutedTriple sess s01 s12 s20 bad adv k
    let Δ := trioStreamDelta sess s01 s12 s20
    TrioAuthOk Δ (t ⟨0, by decide⟩).a (t ⟨1, by decide⟩).a (t ⟨2, by decide⟩).a ∧
    TrioAuthOk Δ (t ⟨0, by decide⟩).b (t ⟨1, by decide⟩).b (t ⟨2, by decide⟩).b ∧
    TrioAuthOk Δ (t ⟨0, by decide⟩).c (t ⟨1, by decide⟩).c (t ⟨2, by decide⟩).c ∧
    xor (xor (t ⟨0, by decide⟩).c.share (t ⟨1, by decide⟩).c.share) (t ⟨2, by decide⟩).c.share =
      xor (xor (xor (t ⟨0, by decide⟩).a.share (t ⟨1, by decide⟩).a.share) (t ⟨2, by decide⟩).a.share &&
           xor (xor (t ⟨0, by decide⟩).b.share (t ⟨1, by decide⟩).b.share) (t ⟨2, by decide⟩).b.share)
        (xor adv.beaverC[k]! (trioBeaverCPart (trioPartyOf sess s01 s12 s20 bad) k)) := by
  intro t Δ
  have ht : ∀ p, t p = tripleSeat ((trioStreamRss hashToBool sess s01 s12 s20 10 k).view p)
      ((trioStreamRss hashToBool sess s01 s12 s20 11 k).view p)
      ((TrioRss.setRight bad (trioCPartsRss sess s01 s12 s20 k) adv.beaverC[k]!).view p)
      ((trioStreamRss hashToU128 sess s01 s12 s20 1 0).view p)
      ((trioStreamRss hashToBool sess s01 s12 s20 50 k).view p)
      ((trioStreamRss hashToBool sess s01 s12 s20 51 k).view p)
      ((trioStreamRss hashToBool sess s01 s12 s20 52 k).view p)
      ((trioStreamRss hashToU128 sess s01 s12 s20 53 k).view p)
      ((trioStreamRss hashToU128 sess s01 s12 s20 54 k).view p)
      ((trioStreamRss hashToU128 sess s01 s12 s20 55 k).view p) := by
    intro p
    show trioSubstitutedTriple sess s01 s12 s20 bad adv k p = _
    rw [← substituted_c_view sess s01 s12 s20 bad adv k hk p]
    unfold trioSubstitutedTriple trioPartyTriple
    simp only [trioDeltaView, trioPartyOf_pair]
    by_cases hpb : p = bad
    · (simp only [if_pos hpb]) <;> rfl
    · (simp only [if_neg hpb]) <;> rfl
  obtain ⟨hA, hB, hC, hsa, hsb, hsc⟩ := tripleSeat_rss_auth
    (trioStreamRss hashToBool sess s01 s12 s20 10 k) (trioStreamRss hashToBool sess s01 s12 s20 11 k)
    (TrioRss.setRight bad (trioCPartsRss sess s01 s12 s20 k) adv.beaverC[k]!)
    (trioStreamRss hashToBool sess s01 s12 s20 50 k) (trioStreamRss hashToBool sess s01 s12 s20 51 k)
    (trioStreamRss hashToBool sess s01 s12 s20 52 k) (trioStreamRss hashToU128 sess s01 s12 s20 1 0)
    (trioStreamRss hashToU128 sess s01 s12 s20 53 k) (trioStreamRss hashToU128 sess s01 s12 s20 54 k)
    (trioStreamRss hashToU128 sess s01 s12 s20 55 k) t ht
  refine ⟨hA, hB, hC, ?_⟩
  rw [hsa, hsb, hsc, TrioRss.setRight_reconstruct_gf2]
  have hparts : (trioCPartsRss sess s01 s12 s20 k).reconstruct gf2RingModel =
      ((trioStreamRss hashToBool sess s01 s12 s20 10 k).reconstruct gf2RingModel &&
        (trioStreamRss hashToBool sess s01 s12 s20 11 k).reconstruct gf2RingModel) :=
    trioLocalMul_gf2_sum_eq (trioStreamRss hashToBool sess s01 s12 s20 10 k)
      (trioStreamRss hashToBool sess s01 s12 s20 11 k) (trioStreamRss hashToBool sess s01 s12 s20 12 k)
  have hbadPart : ((trioCPartsRss sess s01 s12 s20 k).view bad).1 =
      trioBeaverCPart (trioPartyOf sess s01 s12 s20 bad) k := by
    rcases bad with ⟨bv, hbv⟩
    match bv with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | bv + 3 => omega
  rw [hparts, hbadPart]

/-- The stored triple is sound exactly when the reshare was honest: `TrioTripleOk` holds for the
substituted seats iff `bad` sent its own part. -/
theorem trio_round1_substitution_triple_ok_iff (sess : TrioSession) (s01 s12 s20 : ByteArray)
    (bad : Fin 3) (adv : TrioRound1Msg) (k : Nat) (hk : k < sess.nP1 + sess.nP2) :
    TrioTripleOk (trioStreamDelta sess s01 s12 s20)
        (trioSubstitutedTriple sess s01 s12 s20 bad adv k ⟨0, by decide⟩)
        (trioSubstitutedTriple sess s01 s12 s20 bad adv k ⟨1, by decide⟩)
        (trioSubstitutedTriple sess s01 s12 s20 bad adv k ⟨2, by decide⟩) ↔
      adv.beaverC[k]! = trioBeaverCPart (trioPartyOf sess s01 s12 s20 bad) k := by
  obtain ⟨hA, hB, hC, hprod⟩ := trio_round1_substitution_authenticated_wrong_triple sess s01 s12 s20
    bad adv k hk
  have key : ∀ x y z : Bool, (xor x (xor y z) = x ↔ y = z) := by decide
  constructor
  · rintro ⟨-, -, -, h⟩
    rw [hprod] at h
    exact (key _ _ _).mp h
  · intro he
    refine ⟨hA, hB, hC, ?_⟩
    rw [hprod]
    exact (key _ _ _).mpr he

/-! ### Against the view bijection: the sacrifice under a substituted reshare -/

/-- A seat's own additive part of `c_k` (what it reshares in Round 1), read from its view. -/
@[expose] def TrioRecipientView.ownC {n d : Nat} (v : TrioRecipientView n d) (k : Fin n) : Bool :=
  trioLocalMulParty gf2RingModel (v.beaverAView k) (v.beaverBView k) (v.padCView k)

/-- A seat's own additive part of `m_{a, k} = Δ · a_k`, read from its view. -/
@[expose] def TrioRecipientView.ownMa {n d : Nat} (v : TrioRecipientView n d) (k : Fin n) :
    BitVec 128 :=
  trioLocalMulGf128Party v.deltaView
    (boolToBv128 (v.beaverAView k).1, boolToBv128 (v.beaverAView k).2) (v.padMaView k)

/-- The Round-4 sacrifice share a seat computes from its view (`trioSacrificeSeatShare`, as
`aurora_dealerless_trio.rs` does), with `c` view `(cRight k, cLeft k)`. -/
@[expose] def TrioRecipientView.sacrificeShare {n d : Nat} (v : TrioRecipientView n d)
    (ψ : BitVec 128) (cRight cLeft : Fin n → Bool) (padView : BitVec 128 × BitVec 128) : BitVec 128 :=
  trioSacrificeSeatShare ψ (List.ofFn fun k => (v.ownMa k, v.r1FromLeft.2.1 k))
    (List.ofFn v.beaverBView) (List.ofFn fun k => (cRight k, cLeft k)) v.deltaView padView

/-- The RSS of `m_{a, k}` whose components are the three seats' Round-1 parts. -/
@[expose] def TrioActiveRssWorld.maRss {n d : Nat} (w : TrioActiveRssWorld n d) (k : Fin n) :
    TrioRss (BitVec 128) :=
  ⟨(w.round1From ⟨0, by decide⟩).2.1 k, (w.round1From ⟨1, by decide⟩).2.1 k,
   (w.round1From ⟨2, by decide⟩).2.1 k⟩

/-- The RSS of `c_k` the two honest seats hold when seat `bad` resent `sent` as its Round-1 parts. -/
@[expose] def TrioActiveRssWorld.cSubRss {n d : Nat} (w : TrioActiveRssWorld n d) (bad : Fin 3)
    (sent : Fin n → Bool) (k : Fin n) : TrioRss Bool :=
  TrioRss.setRight bad ⟨(w.round1From ⟨0, by decide⟩).1 k, (w.round1From ⟨1, by decide⟩).1 k,
    (w.round1From ⟨2, by decide⟩).1 k⟩ (sent k)

/-- Seat `p`'s Round-4 share computed from its view when seat `bad` resent `sent`: for `p = bad` it
is the share consistent with what `bad` sent; the honest seat right of `bad` takes `sent` as its
left `c` component. -/
@[expose] def TrioActiveRssWorld.substitutedSeatT {n d : Nat} (w : TrioActiveRssWorld n d)
    (bad : Fin 3) (sent : Fin n → Bool) (padT : TrioRss (BitVec 128)) (ψ : BitVec 128)
    (p : Fin 3) : BitVec 128 :=
  (w.viewOf p).sacrificeShare ψ (fun k => if p = bad then sent k else (w.viewOf p).ownC k)
    (fun k => if prevSeat p = bad then sent k else (w.viewOf p).r1FromLeft.1 k) (padT.view p)

/-- The Round-5 verdict when seat `bad` resent `sent`: the honest seats reveal `substitutedSeatT`,
and seat `bad` reveals `advT` of its own view. -/
@[expose] def TrioActiveRssWorld.substitutedSacrificeRun {n d : Nat} (w : TrioActiveRssWorld n d)
    (bad : Fin 3) (sent : Fin n → Bool) (padT : TrioRss (BitVec 128)) (ψ : BitVec 128)
    (advT : TrioRecipientView n d → BitVec 128) : Bool :=
  let T (p : Fin 3) := if p = bad then advT (w.viewOf p) else w.substitutedSeatT bad sent padT ψ p
  trioSacrificeVerify (T ⟨0, by decide⟩) (T ⟨1, by decide⟩) (T ⟨2, by decide⟩)

/-- Defect coefficients `a_k ∧ b_k ⊕ c_k` of the RSS values the two honest seats hold. -/
@[expose] def TrioActiveRssWorld.substitutionDefects {n d : Nat} (w : TrioActiveRssWorld n d)
    (bad : Fin 3) (sent : Fin n → Bool) : List (BitVec 128) :=
  List.zipWith (fun ab ci => boolToBv128 (xor (ab.1.reconstruct gf2RingModel &&
    ab.2.reconstruct gf2RingModel) (ci.reconstruct gf2RingModel)))
    (List.zip (List.ofFn w.beaverA) (List.ofFn w.beaverB)) (List.ofFn (w.cSubRss bad sent))

/-- **The world's Round-1 parts are the engine's**: in any `TrioActiveRssWorld` whose `Δ`, triple
inputs and pads are the pairwise streams of `(s01, s12, s20)`, seat `p` reshares exactly the
engine's `trioBeaverCPart` and `trioBeaverMaPart` (the `beaverC` and `beaverMa` of
`trioPartyRound1` / `trioPartyActiveRound1`). -/
theorem trioActiveRssWorld_round1From_engine {n d : Nat} (sess : TrioSession) (s01 s12 s20 : ByteArray)
    (w : TrioActiveRssWorld n d)
    (hDelta : w.delta = trioStreamRss hashToU128 sess s01 s12 s20 1 0)
    (hA : ∀ k, w.beaverA k = trioStreamRss hashToBool sess s01 s12 s20 10 k.val)
    (hB : ∀ k, w.beaverB k = trioStreamRss hashToBool sess s01 s12 s20 11 k.val)
    (hC : ∀ k, w.padC k = trioStreamRss hashToBool sess s01 s12 s20 12 k.val)
    (hMa : ∀ k, w.padMa k = trioStreamRss hashToU128 sess s01 s12 s20 53 k.val)
    (p : Fin 3) (k : Fin n) :
    (w.round1From p).1 k = trioBeaverCPart (trioPartyOf sess s01 s12 s20 p) k.val ∧
    (w.round1From p).2.1 k = trioBeaverMaPart (trioPartyOf sess s01 s12 s20 p) k.val := by
  constructor
  · simp only [TrioActiveRssWorld.round1From, hA, hB, hC, trioBeaverCPart, trioPartyOf_pair]
  · simp only [TrioActiveRssWorld.round1From, hDelta, hA, hMa, trioBeaverMaPart, trioDeltaView,
      trioPartyOf_pair]

private theorem maRss_view {n d : Nat} (w : TrioActiveRssWorld n d) (p : Fin 3) (k : Fin n) :
    (w.maRss k).view p = ((w.viewOf p).ownMa k, (w.viewOf p).r1FromLeft.2.1 k) := by
  rcases p with ⟨pv, hpv⟩
  match pv with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | pv + 3 => omega

private theorem cSubRss_view {n d : Nat} (w : TrioActiveRssWorld n d) (bad : Fin 3)
    (sent : Fin n → Bool) (p : Fin 3) (k : Fin n) :
    (w.cSubRss bad sent k).view p =
      (if p = bad then sent k else (w.viewOf p).ownC k,
       if prevSeat p = bad then sent k else (w.viewOf p).r1FromLeft.1 k) := by
  rcases bad with ⟨bv, hbv⟩
  rcases p with ⟨pv, hpv⟩
  match bv, pv with
  | 0, 0 => (simp +decide only [TrioActiveRssWorld.cSubRss, TrioRss.setRight, TrioRss.view, prevSeat,
      Fin.mk.injEq, ↓reduceIte]) <;> rfl
  | 0, 1 => (simp +decide only [TrioActiveRssWorld.cSubRss, TrioRss.setRight, TrioRss.view, prevSeat,
      Fin.mk.injEq, ↓reduceIte]) <;> rfl
  | 0, 2 => (simp +decide only [TrioActiveRssWorld.cSubRss, TrioRss.setRight, TrioRss.view, prevSeat,
      Fin.mk.injEq, ↓reduceIte]) <;> rfl
  | 1, 0 => (simp +decide only [TrioActiveRssWorld.cSubRss, TrioRss.setRight, TrioRss.view, prevSeat,
      Fin.mk.injEq, ↓reduceIte]) <;> rfl
  | 1, 1 => (simp +decide only [TrioActiveRssWorld.cSubRss, TrioRss.setRight, TrioRss.view, prevSeat,
      Fin.mk.injEq, ↓reduceIte]) <;> rfl
  | 1, 2 => (simp +decide only [TrioActiveRssWorld.cSubRss, TrioRss.setRight, TrioRss.view, prevSeat,
      Fin.mk.injEq, ↓reduceIte]) <;> rfl
  | 2, 0 => (simp +decide only [TrioActiveRssWorld.cSubRss, TrioRss.setRight, TrioRss.view, prevSeat,
      Fin.mk.injEq, ↓reduceIte]) <;> rfl
  | 2, 1 => (simp +decide only [TrioActiveRssWorld.cSubRss, TrioRss.setRight, TrioRss.view, prevSeat,
      Fin.mk.injEq, ↓reduceIte]) <;> rfl
  | 2, 2 => (simp +decide only [TrioActiveRssWorld.cSubRss, TrioRss.setRight, TrioRss.view, prevSeat,
      Fin.mk.injEq, ↓reduceIte]) <;> rfl
  | bv + 3, _ => omega
  | _, pv + 3 => omega

private theorem substitutedSeatT_eq {n d : Nat} (w : TrioActiveRssWorld n d) (bad : Fin 3)
    (sent : Fin n → Bool) (padT : TrioRss (BitVec 128)) (ψ : BitVec 128) (p : Fin 3) :
    w.substitutedSeatT bad sent padT ψ p =
      trioSacrificeSeatShare ψ ((List.ofFn w.maRss).map (·.view p))
        ((List.ofFn w.beaverB).map (·.view p)) ((List.ofFn (w.cSubRss bad sent)).map (·.view p))
        (w.delta.view p) (padT.view p) := by
  simp only [List.map_ofFn, Function.comp_def, maRss_view, cSubRss_view]
  rfl

private theorem maRss_reconstruct {n d : Nat} (w : TrioActiveRssWorld n d) (k : Fin n) :
    (w.maRss k).reconstruct gf128RingModel =
      gf128Mul (w.delta.reconstruct gf128RingModel) (boolToBv128 ((w.beaverA k).reconstruct gf2RingModel)) := by
  let aBv : TrioRss (BitVec 128) :=
    ⟨boolToBv128 (w.beaverA k).s01, boolToBv128 (w.beaverA k).s12, boolToBv128 (w.beaverA k).s20⟩
  have h := trioLocalMul_gf128_sum_eq w.delta aBv (w.padMa k)
  have ha : aBv.s01 ^^^ aBv.s12 ^^^ aBv.s20 = boolToBv128 ((w.beaverA k).reconstruct gf2RingModel) := by
    simp [aBv, TrioRss.reconstruct, gf2RingModel, boolToBv128_xor']
  rw [ha] at h
  exact h

/-- The three honest-defined Round-4 shares sum to `Δ · P(ψ)` for the defect polynomial `P`. -/
private theorem substitutedSeatT_sum {n d : Nat} (w : TrioActiveRssWorld n d) (bad : Fin 3)
    (sent : Fin n → Bool) (padT : TrioRss (BitVec 128)) (ψ : BitVec 128) :
    w.substitutedSeatT bad sent padT ψ ⟨0, by decide⟩ ^^^
      w.substitutedSeatT bad sent padT ψ ⟨1, by decide⟩ ^^^
      w.substitutedSeatT bad sent padT ψ ⟨2, by decide⟩ =
    gf128Mul (w.delta.reconstruct gf128RingModel)
      (horner gf128RingModel ψ (w.substitutionDefects bad sent)) := by
  rw [substitutedSeatT_eq, substitutedSeatT_eq, substitutedSeatT_eq]
  exact trioSacrificeSeatShare_sum ψ (List.ofFn w.beaverA) (List.ofFn w.beaverB)
    (List.ofFn (w.cSubRss bad sent)) (List.ofFn w.maRss) w.delta padT (by simp) (by simp) (by simp)
    (fun i hi => by
      simp only [List.getElem_ofFn]
      exact maRss_reconstruct w ⟨i, by simpa using hi⟩)

private theorem xor_slot0 (a b c x : BitVec 128) : x ^^^ b ^^^ c = (a ^^^ b ^^^ c) ^^^ (a ^^^ x) := by
  calc x ^^^ b ^^^ c = (a ^^^ a) ^^^ (x ^^^ b ^^^ c) := by rw [BitVec.xor_self, BitVec.zero_xor]
    _ = (a ^^^ b ^^^ c) ^^^ (a ^^^ x) := by ac_rfl

private theorem xor_slot1 (a b c x : BitVec 128) : a ^^^ x ^^^ c = (a ^^^ b ^^^ c) ^^^ (b ^^^ x) := by
  calc a ^^^ x ^^^ c = (b ^^^ b) ^^^ (a ^^^ x ^^^ c) := by rw [BitVec.xor_self, BitVec.zero_xor]
    _ = (a ^^^ b ^^^ c) ^^^ (b ^^^ x) := by ac_rfl

private theorem xor_slot2 (a b c x : BitVec 128) : a ^^^ b ^^^ x = (a ^^^ b ^^^ c) ^^^ (c ^^^ x) := by
  calc a ^^^ b ^^^ x = (c ^^^ c) ^^^ (a ^^^ b ^^^ x) := by rw [BitVec.xor_self, BitVec.zero_xor]
    _ = (a ^^^ b ^^^ c) ^^^ (c ^^^ x) := by ac_rfl

private theorem xor_eq_zero_imp (x y : BitVec 128) (h : x ^^^ y = 0#128) : x = y := by
  have hx := congrArg (· ^^^ y) h
  simpa only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] using hx

/-- The verdict is the honest-defined sum plus `bad`'s deviation from its honest-defined share. -/
private theorem substitutedSacrificeRun_eq {n d : Nat} (w : TrioActiveRssWorld n d) (bad : Fin 3)
    (sent : Fin n → Bool) (padT : TrioRss (BitVec 128)) (ψ : BitVec 128)
    (advT : TrioRecipientView n d → BitVec 128) :
    w.substitutedSacrificeRun bad sent padT ψ advT =
      (((w.substitutedSeatT bad sent padT ψ ⟨0, by decide⟩ ^^^
          w.substitutedSeatT bad sent padT ψ ⟨1, by decide⟩ ^^^
          w.substitutedSeatT bad sent padT ψ ⟨2, by decide⟩) ^^^
        (w.substitutedSeatT bad sent padT ψ bad ^^^ advT (w.viewOf bad))) == 0#128) := by
  unfold TrioActiveRssWorld.substitutedSacrificeRun trioSacrificeVerify
  rcases bad with ⟨bv, hbv⟩
  match bv with
  | 0 =>
    have e0 : (⟨0, by decide⟩ : Fin 3) = ⟨0, hbv⟩ := rfl
    have e1 : (⟨1, by decide⟩ : Fin 3) ≠ ⟨0, hbv⟩ := fun h => by cases h
    have e2 : (⟨2, by decide⟩ : Fin 3) ≠ ⟨0, hbv⟩ := fun h => by cases h
    simp only [e0, e1, e2, ↓reduceIte]
    congr 1
    exact xor_slot0 _ _ _ _
  | 1 =>
    have e0 : (⟨0, by decide⟩ : Fin 3) ≠ ⟨1, hbv⟩ := fun h => by cases h
    have e1 : (⟨1, by decide⟩ : Fin 3) = ⟨1, hbv⟩ := rfl
    have e2 : (⟨2, by decide⟩ : Fin 3) ≠ ⟨1, hbv⟩ := fun h => by cases h
    simp only [e0, e1, e2, ↓reduceIte]
    congr 1
    exact xor_slot1 _ _ _ _
  | 2 =>
    have e0 : (⟨0, by decide⟩ : Fin 3) ≠ ⟨2, hbv⟩ := fun h => by cases h
    have e1 : (⟨1, by decide⟩ : Fin 3) ≠ ⟨2, hbv⟩ := fun h => by cases h
    have e2 : (⟨2, by decide⟩ : Fin 3) = ⟨2, hbv⟩ := rfl
    simp only [e0, e1, e2, ↓reduceIte]
    congr 1
    exact xor_slot2 _ _ _ _
  | bv + 3 => omega

/-- **Sacrifice soundness against a corrupted seat that substitutes its Round-1 `c` parts**
(`trio_sacrifice_substitution_one_world`): fix ANY world `w`, corrupted seat `bad`, reshared `c`
parts `sent` differing from `bad`'s honest parts `(w.round1From bad).1` at some index, and pads `padT`.
1. At most `n - 1` challenges of any `Nodup` pool are roots of the defect polynomial.
2. For every other `ψ` and every `T` that `bad` reveals as a function `advT` of its own view, among
   the worlds `retargetTrioWorld bad w Δ'` (which by `recipientView_preserves_trio_secrecy_bijection`
   all give `bad` the view it has in `w`, and reconstruct `Δ'`), at most ONE `Δ'` of any `Nodup`
   pool makes the sacrifice accept. -/
theorem trio_sacrifice_substitution_one_world {n d : Nat} (bad : Fin 3) (w : TrioActiveRssWorld n d)
    (sent : Fin n → Bool) (padT : TrioRss (BitVec 128))
    (hSub : ∃ k, sent k ≠ (w.round1From bad).1 k) :
    (∀ (psiPool : List (BitVec 128)), psiPool.Nodup →
      (psiPool.filter fun ψ =>
        decide (horner gf128RingModel ψ (w.substitutionDefects bad sent) = 0#128)).length ≤ n - 1) ∧
    (∀ ψ : BitVec 128, horner gf128RingModel ψ (w.substitutionDefects bad sent) ≠ 0#128 →
      ∀ (advT : TrioRecipientView n d → BitVec 128) (deltaPool : List (BitVec 128)),
        deltaPool.Nodup →
        (deltaPool.filter fun Δ' =>
          (retargetTrioWorld bad w Δ' (w.alpha0.reconstruct fpQ1RingModel)
            (w.alpha1.reconstruct fpQ1RingModel)).substitutedSacrificeRun bad sent padT ψ advT).length
          ≤ 1) := by
  have hLen : (w.substitutionDefects bad sent).length = n := by
    simp [TrioActiveRssWorld.substitutionDefects]
  have hpartsRec : ∀ k : Fin n,
      (⟨(w.round1From ⟨0, by decide⟩).1 k, (w.round1From ⟨1, by decide⟩).1 k,
        (w.round1From ⟨2, by decide⟩).1 k⟩ : TrioRss Bool).reconstruct gf2RingModel =
      ((w.beaverA k).reconstruct gf2RingModel && (w.beaverB k).reconstruct gf2RingModel) :=
    fun k => trioLocalMul_gf2_sum_eq (w.beaverA k) (w.beaverB k) (w.padC k)
  have hbadPart : ∀ k : Fin n,
      ((⟨(w.round1From ⟨0, by decide⟩).1 k, (w.round1From ⟨1, by decide⟩).1 k,
        (w.round1From ⟨2, by decide⟩).1 k⟩ : TrioRss Bool).view bad).1 = (w.round1From bad).1 k := by
    intro k
    rcases bad with ⟨bv, hbv⟩
    match bv with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | bv + 3 => omega
  have hNz : ∃ e ∈ w.substitutionDefects bad sent, e ≠ 0#128 := by
    obtain ⟨k, hk⟩ := hSub
    refine ⟨(w.substitutionDefects bad sent)[k.val]'(by rw [hLen]; exact k.isLt),
      List.getElem_mem _, ?_⟩
    simp only [TrioActiveRssWorld.substitutionDefects, List.getElem_zipWith, List.getElem_zip,
      List.getElem_ofFn, Fin.eta, TrioActiveRssWorld.cSubRss]
    rw [TrioRss.setRight_reconstruct_gf2, hpartsRec, hbadPart]
    have he : xor (sent k) ((w.round1From bad).1 k) = true := by
      revert hk; cases sent k <;> cases (w.round1From bad).1 k <;> decide
    rw [he]
    cases ((w.beaverA k).reconstruct gf2RingModel && (w.beaverB k).reconstruct gf2RingModel) <;> decide
  refine ⟨fun psiPool hNd => ?_, fun ψ hP advT deltaPool hNd => ?_⟩
  · have h := (horner_gf128_nonzero_roots_le _ hNz psiPool hNd).2
    rw [hLen] at h
    exact h
  · let P := horner gf128RingModel ψ (w.substitutionDefects bad sent)
    let K := w.substitutedSeatT bad sent padT ψ bad ^^^ advT (w.viewOf bad)
    have hSubset : deltaPool.filter (fun Δ' =>
        (retargetTrioWorld bad w Δ' (w.alpha0.reconstruct fpQ1RingModel)
          (w.alpha1.reconstruct fpQ1RingModel)).substitutedSacrificeRun bad sent padT ψ advT) ⊆
        deltaPool.filter (fun Δ' => decide (gf128Mul Δ' P = K)) := by
      intro Δ' hΔ
      rw [List.mem_filter] at hΔ ⊢
      refine ⟨hΔ.1, decide_eq_true ?_⟩
      have hbij := recipientView_preserves_trio_secrecy_bijection bad w Δ'
        (w.alpha0.reconstruct fpQ1RingModel) (w.alpha1.reconstruct fpQ1RingModel)
      obtain ⟨hView, hDelta, -, -, -⟩ := hbij
      have hDefs : (retargetTrioWorld bad w Δ' (w.alpha0.reconstruct fpQ1RingModel)
          (w.alpha1.reconstruct fpQ1RingModel)).substitutionDefects bad sent =
          w.substitutionDefects bad sent := rfl
      have hTbad : (retargetTrioWorld bad w Δ' (w.alpha0.reconstruct fpQ1RingModel)
          (w.alpha1.reconstruct fpQ1RingModel)).substitutedSeatT bad sent padT ψ bad =
          w.substitutedSeatT bad sent padT ψ bad := by
        unfold TrioActiveRssWorld.substitutedSeatT
        rw [hView]
      have h : (retargetTrioWorld bad w Δ' (w.alpha0.reconstruct fpQ1RingModel)
          (w.alpha1.reconstruct fpQ1RingModel)).substitutedSacrificeRun bad sent padT ψ advT = true :=
        hΔ.2
      rw [substitutedSacrificeRun_eq, substitutedSeatT_sum, hDelta, hDefs, hTbad, hView] at h
      exact xor_eq_zero_imp _ _ (beq_iff_eq.mp h)
    have hAff : (deltaPool.filter (fun Δ' => decide (gf128Mul Δ' P = K))).length ≤ 1 := by
      have hHitsNd := hNd.filter (fun Δ' => decide (gf128Mul Δ' P = K))
      cases hh : deltaPool.filter (fun Δ' => decide (gf128Mul Δ' P = K)) with
      | nil => exact Nat.zero_le 1
      | cons d1 rest =>
        cases rest with
        | nil => exact Nat.le_refl 1
        | cons d2 tail =>
          rw [hh] at hHitsNd
          have hne : d1 ≠ d2 := fun heq => (List.nodup_cons.mp hHitsNd).1 (by rw [heq]; exact .head _)
          have hm1 : d1 ∈ deltaPool.filter (fun Δ' => decide (gf128Mul Δ' P = K)) := by
            rw [hh]; exact .head _
          have hm2 : d2 ∈ deltaPool.filter (fun Δ' => decide (gf128Mul Δ' P = K)) := by
            rw [hh]; exact .tail _ (.head _)
          have e1 := of_decide_eq_true (List.mem_filter.mp hm1).2
          have e2 := of_decide_eq_true (List.mem_filter.mp hm2).2
          exact False.elim (hne (gf128_cancel d1 d2 P hP (e1.trans e2.symm)))
    exact Nat.le_trans (gf128_nodup_subset_bound (hNd.filter _) hSubset) hAff

/-- **Honest completeness of the substituted run**: with `sent` the honest parts and `bad`
revealing the share its view determines, the sacrifice accepts for EVERY `ψ`. -/
theorem trio_substituted_sacrifice_honest_accepts {n d : Nat} (bad : Fin 3)
    (w : TrioActiveRssWorld n d) (padT : TrioRss (BitVec 128)) (ψ : BitVec 128) :
    w.substitutedSacrificeRun bad (fun k => (w.round1From bad).1 k) padT ψ
      (fun v => v.sacrificeShare ψ v.ownC v.r1FromLeft.1 (padT.view bad)) = true := by
  have hpartsRec : ∀ k : Fin n,
      (⟨(w.round1From ⟨0, by decide⟩).1 k, (w.round1From ⟨1, by decide⟩).1 k,
        (w.round1From ⟨2, by decide⟩).1 k⟩ : TrioRss Bool).reconstruct gf2RingModel =
      ((w.beaverA k).reconstruct gf2RingModel && (w.beaverB k).reconstruct gf2RingModel) :=
    fun k => trioLocalMul_gf2_sum_eq (w.beaverA k) (w.beaverB k) (w.padC k)
  have hbadPart : ∀ k : Fin n,
      ((⟨(w.round1From ⟨0, by decide⟩).1 k, (w.round1From ⟨1, by decide⟩).1 k,
        (w.round1From ⟨2, by decide⟩).1 k⟩ : TrioRss Bool).view bad).1 = (w.round1From bad).1 k := by
    intro k
    rcases bad with ⟨bv, hbv⟩
    match bv with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | bv + 3 => omega
  have hZero : w.substitutionDefects bad (fun k => (w.round1From bad).1 k) =
      List.replicate n gf128RingModel.zero := by
    apply List.ext_getElem
    · simp [TrioActiveRssWorld.substitutionDefects]
    · intro i hi1 hi2
      simp only [TrioActiveRssWorld.substitutionDefects, List.getElem_zipWith, List.getElem_zip,
        List.getElem_ofFn, TrioActiveRssWorld.cSubRss, List.getElem_replicate]
      rw [TrioRss.setRight_reconstruct_gf2, hpartsRec, hbadPart]
      simp only [Bool.xor_self, Bool.xor_false]
      rfl
  have hTbad : w.substitutedSeatT bad (fun k => (w.round1From bad).1 k) padT ψ bad =
      (w.viewOf bad).sacrificeShare ψ (w.viewOf bad).ownC (w.viewOf bad).r1FromLeft.1 (padT.view bad) := by
    unfold TrioActiveRssWorld.substitutedSeatT
    congr 1
    · funext k
      exact if_pos rfl
    · funext k
      exact if_neg (prevSeat_ne bad)
  rw [substitutedSacrificeRun_eq, substitutedSeatT_sum, hZero, horner_replicate_zero, hTbad]
  simp only [BitVec.xor_self, BitVec.xor_zero]
  exact beq_iff_eq.mpr (gf128Mul_zero_right _)

/-! ## 7. Executable Active-Soundness & `recipientView` Audit Check (`aurora-audit` / `aurora-flow-clear`) -/

/-- Executable end-to-end audit exercising:
1. `GF(2^128)` ring & fast squaring agreement + `𝔽_{Q1}` primality witness;
2. Compare-View Horner check: honest acceptance + rejection on (a) Round-1 `δ_reshare` injection,
   (b) MAC defect `δ_mac`, and (c) Round-4 Compare-View lie;
3. Quadratic Beaver sacrifice check (both RSS and `BeaverTripleShare`): honest acceptance on the
   live 48-order dealerless demo stocks + rejection on a flipped triple `c` share;
4. `𝔽_{Q1}` daBit batch check: honest acceptance on the live 127 demo daBits + rejection on a
   corrupted `q1Share` mismatching `bit.share`;
5. Constructive broadcast exploit `extractFromBroadcast` recovering exact `c_k = a_k && b_k` and
   global `Δ` on the live trio seats, contrasted with `TrioWireEnvelope.recipientView` redacting
   non-addressee Round-1 reshares to `none` and Round-2 reshares to `dabitP2 := none`. -/
@[expose] def dealerlessActiveSoundnessAuditCheck : Bool :=
  let sess : TrioSession := ⟨#[0, 1, 2], 0, false, 4, 4⟩
  let s01 := mkPairSeed 0x11
  let s12 := mkPairSeed 0x22
  let s20 := mkPairSeed 0x33
  -- 1. GF(2^128) squaring + ring spot checks
  let xTest : BitVec 128 := 0x0123456789abcdeffedcba9876543210#128
  let yTest : BitVec 128 := 0x80000000000000000000000000000087#128
  let gfOk :=
    gf128Sq xTest == gf128Mul xTest xTest &&
    gf128Mul xTest yTest == gf128Mul yTest xTest &&
    gf128Mul (gf128Mul xTest yTest) 0x55#128 == gf128Mul xTest (gf128Mul yTest 0x55#128) &&
    powModQ1 q1WitnessW q1OrderM == 1
  -- 2. Compare-View Horner check on 4 RSS wires from the live pairwise streams
  let deltaRss := trioStreamRss hashToU128 sess s01 s12 s20 1 0
  let rRss := trioStreamRss hashToU128 sess s01 s12 s20 60 0
  let padMr := trioStreamRss hashToU128 sess s01 s12 s20 61 0
  let mrRss : TrioRss (BitVec 128) :=
    ⟨trioLocalMulGf128Party (deltaRss.view ⟨0, by decide⟩) (rRss.view ⟨0, by decide⟩) (padMr.view ⟨0, by decide⟩),
     trioLocalMulGf128Party (deltaRss.view ⟨1, by decide⟩) (rRss.view ⟨1, by decide⟩) (padMr.view ⟨1, by decide⟩),
     trioLocalMulGf128Party (deltaRss.view ⟨2, by decide⟩) (rRss.view ⟨2, by decide⟩) (padMr.view ⟨2, by decide⟩)⟩
  let aList := (List.range 4).map fun k => trioStreamRss hashToBool sess s01 s12 s20 10 k
  let bList := (List.range 4).map fun k => trioStreamRss hashToBool sess s01 s12 s20 11 k
  let cList := (List.range 4).map fun k =>
    let a := trioStreamRss hashToBool sess s01 s12 s20 10 k
    let b := trioStreamRss hashToBool sess s01 s12 s20 11 k
    let pc := trioStreamRss hashToBool sess s01 s12 s20 12 k
    (⟨trioLocalMulParty gf2RingModel (a.view ⟨0, by decide⟩) (b.view ⟨0, by decide⟩) (pc.view ⟨0, by decide⟩),
      trioLocalMulParty gf2RingModel (a.view ⟨1, by decide⟩) (b.view ⟨1, by decide⟩) (pc.view ⟨1, by decide⟩),
      trioLocalMulParty gf2RingModel (a.view ⟨2, by decide⟩) (b.view ⟨2, by decide⟩) (pc.view ⟨2, by decide⟩)⟩ : TrioRss Bool)
  let maList := (List.range 4).map fun k =>
    let a := trioStreamRss hashToBool sess s01 s12 s20 10 k
    let aBv : TrioRss (BitVec 128) := ⟨boolToBv128 a.s01, boolToBv128 a.s12, boolToBv128 a.s20⟩
    let pm := trioStreamRss hashToU128 sess s01 s12 s20 53 k
    (⟨trioLocalMulGf128Party (deltaRss.view ⟨0, by decide⟩) (aBv.view ⟨0, by decide⟩) (pm.view ⟨0, by decide⟩),
      trioLocalMulGf128Party (deltaRss.view ⟨1, by decide⟩) (aBv.view ⟨1, by decide⟩) (pm.view ⟨1, by decide⟩),
      trioLocalMulGf128Party (deltaRss.view ⟨2, by decide⟩) (aBv.view ⟨2, by decide⟩) (pm.view ⟨2, by decide⟩)⟩ : TrioRss (BitVec 128))
  let chi : BitVec 128 := 0xdeadbeefcafebabe1122334455667788#128
  let honestV0 := fun χ' => trioCompareViewSeatV χ' (aList.map (·.view ⟨0, by decide⟩)) (rRss.view ⟨0, by decide⟩)
  let honestZ0 := fun (mL : List (TrioRss (BitVec 128))) (mr' : TrioRss (BitVec 128)) χ' v =>
    trioCompareViewSeatZ χ' v (mL.map (·.view ⟨0, by decide⟩)) (mr'.view ⟨0, by decide⟩) (deltaRss.view ⟨0, by decide⟩)
  let cvHonest := trioCompareViewActiveRun ⟨0, by decide⟩ chi aList maList rRss mrRss deltaRss
    [0#128, 0#128, 0#128, 0#128] 0#128 honestV0 (honestZ0 maList mrRss)
  let badReshare := [0#128, 1#128, 0#128, 0#128]
  let mBad := List.zipWith (injectReshareErrGf128 ⟨0, by decide⟩) maList badReshare
  let cvRejectReshare := !trioCompareViewActiveRun ⟨0, by decide⟩ chi aList maList rRss mrRss deltaRss
    badReshare 0#128 honestV0 (honestZ0 mBad mrRss)
  let cvRejectLie := !trioCompareViewActiveRun ⟨0, by decide⟩ chi aList maList rRss mrRss deltaRss
    [0#128, 0#128, 0#128, 0#128] 0#128 (fun χ' => ((honestV0 χ').1 ^^^ 1#128, (honestV0 χ').2))
    (honestZ0 maList mrRss)
  -- 3. Quadratic Beaver sacrifice (RSS + BeaverTripleShare)
  let padT := trioStreamRss hashToU128 sess s01 s12 s20 62 0
  let psi : BitVec 128 := 0x13579bdf2468ace0fedcba9876543210#128
  let sacHonest := trioSacrificeVerify
    (trioSacrificeSeatShare psi (maList.map (·.view ⟨0, by decide⟩)) (bList.map (·.view ⟨0, by decide⟩))
      (cList.map (·.view ⟨0, by decide⟩)) (deltaRss.view ⟨0, by decide⟩) (padT.view ⟨0, by decide⟩))
    (trioSacrificeSeatShare psi (maList.map (·.view ⟨1, by decide⟩)) (bList.map (·.view ⟨1, by decide⟩))
      (cList.map (·.view ⟨1, by decide⟩)) (deltaRss.view ⟨1, by decide⟩) (padT.view ⟨1, by decide⟩))
    (trioSacrificeSeatShare psi (maList.map (·.view ⟨2, by decide⟩)) (bList.map (·.view ⟨2, by decide⟩))
      (cList.map (·.view ⟨2, by decide⟩)) (deltaRss.view ⟨2, by decide⟩) (padT.view ⟨2, by decide⟩))
  let cBad := match cList with
    | c0 :: rest => { c0 with s01 := !c0.s01 } :: rest
    | [] => []
  let sacReject := !trioSacrificeVerify
    (trioSacrificeSeatShare psi (maList.map (·.view ⟨0, by decide⟩)) (bList.map (·.view ⟨0, by decide⟩))
      (cBad.map (·.view ⟨0, by decide⟩)) (deltaRss.view ⟨0, by decide⟩) (padT.view ⟨0, by decide⟩))
    (trioSacrificeSeatShare psi (maList.map (·.view ⟨1, by decide⟩)) (bList.map (·.view ⟨1, by decide⟩))
      (cBad.map (·.view ⟨1, by decide⟩)) (deltaRss.view ⟨1, by decide⟩) (padT.view ⟨1, by decide⟩))
    (trioSacrificeSeatShare psi (maList.map (·.view ⟨2, by decide⟩)) (bList.map (·.view ⟨2, by decide⟩))
      (cBad.map (·.view ⟨2, by decide⟩)) (deltaRss.view ⟨2, by decide⟩) (padT.view ⟨2, by decide⟩))
  -- 4. Live 48-order demo stock checks: BeaverTripleShare sacrifice + 𝔽_{Q1} daBit batch check
  let liveStockOk := match runDealerlessTrio48OrderDemo 4 4 with
    | none => false
    | some (st0, st1, st2, _) =>
      let p0 := st0.entries[0]!.prep
      let p1 := st1.entries[0]!.prep
      let p2 := st2.entries[0]!.prep
      let ts0 := p0.phase1Triples.toList
      let ts1 := p1.phase1Triples.toList
      let ts2 := p2.phase1Triples.toList
      let batchSacOk := beaverSacrificeBatchCheck psi ts0 ts1 ts2
      let ts0Bad := match ts0 with
        | t :: rest => { t with c := { t.c with share := !t.c.share, mac := t.c.mac ^^^ p0.deltaMac } } :: rest
        | [] => []
      let batchSacReject := !beaverSacrificeBatchCheck psi ts0Bad ts1 ts2
      let ds0 := p0.daBits.toList
      let ds1 := p1.daBits.toList
      let ds2 := p2.daBits.toList
      let theta : Fin Q1 := ⟨0x123456789abc, by decide⟩
      let daOk := dabitQ1BatchCheck theta ds0 ds1 ds2 p0.alphaQ1_0 p1.alphaQ1_0 p2.alphaQ1_0
      let alpha0All := (p0.alphaQ1_0 + p1.alphaQ1_0 + p2.alphaQ1_0) % Q1
      let ds0Bad := match ds0 with
        | d :: rest =>
          { d with
            q1Share := (d.q1Share + 1) % Q1
            q1Mac0 := (d.q1Mac0 + alpha0All) % Q1 } :: rest
        | [] => []
      let daReject := !dabitQ1BatchCheck theta ds0Bad ds1 ds2 p0.alphaQ1_0 p1.alphaQ1_0 p2.alphaQ1_0
      batchSacOk && batchSacReject && daOk && daReject
  -- 5. Broadcast exploit vs recipientView redaction on the live trio seats
  let i0 := trioParty0 sess s01 s12 s20
  let i1 := trioParty1 sess s01 s12 s20
  let i2 := trioParty2 sess s01 s12 s20
  let m0 := trioPartyActiveRound1 i0
  let m1 := trioPartyActiveRound1 i1
  let m2 := trioPartyActiveRound1 i2
  let deltaTrue := trioStreamDelta sess s01 s12 s20
  let extractAllOk := (List.range 8).all fun k =>
    let (cExt, maExt) := extractFromBroadcast i2 m1 m0 k
    let aTrue := (trioStreamRss hashToBool sess s01 s12 s20 10 k).reconstruct gf2RingModel
    let bTrue := (trioStreamRss hashToBool sess s01 s12 s20 11 k).reconstruct gf2RingModel
    cExt == (aTrue && bTrue) && maExt == gf128Mul deltaTrue (boolToBv128 aTrue)
  let deltaRecovered := (List.range 8).any fun k =>
    (extractFromBroadcast i2 m1 m0 k).2 == deltaTrue
  let r1Envs : List TrioWireEnvelope := [.round1 m0, .round1 m1, .round1 m2]
  let r1To2 := r1Envs.filterMap (·.recipientView ⟨2, by decide⟩)
  let r2Env := TrioWireEnvelope.round2 ⟨0, by decide⟩ ⟨1, by decide⟩
    (some (trioPartyRound2 i0 (trioPartyRound1 i2)).dabitP2) ⟨1, 2, 3, 4⟩
  let viewRedactsOk :=
    r1To2 == [.round1 m1] &&
    (TrioWireEnvelope.round1 m0).recipientView ⟨2, by decide⟩ == none &&
    r2Env.recipientView ⟨2, by decide⟩ ==
      some (.round2 ⟨0, by decide⟩ ⟨1, by decide⟩ none ⟨1, 2, 3, 4⟩)
  gfOk && cvHonest && cvRejectReshare && cvRejectLie &&
    sacHonest && sacReject && liveStockOk && extractAllOk && deltaRecovered && viewRedactsOk

end Aurora.Protocol.Markets.DealerlessTrioActiveSoundness
