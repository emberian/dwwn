module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax

public section

namespace Aurora.Proof.BridgeCut

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP

/-! ## 2. `BitZ` $\mathbb{Z}$-in-the-Exponent Shared-Bit Bridge -/

/-- Ring exponentiation `g^n` over any `CommRingModel E`. -/
@[expose] def rpow {E : Type} (C : CommRingModel E) (g : E) : Nat → E
  | 0 => C.one
  | n + 1 => C.mul g (rpow C g n)

theorem rpow_zero {E : Type} (C : CommRingModel E) (g : E) :
    rpow C g 0 = C.one := rfl

theorem rpow_one {E : Type} (C : CommRingModel E) (g : E) :
    rpow C g 1 = g := by
  simp only [rpow, C.mul_one]

theorem rpow_add {E : Type} (C : CommRingModel E) (g : E) :
    (a b : Nat) → rpow C g (a + b) = C.mul (rpow C g a) (rpow C g b)
  | 0, b => by
    simp only [Nat.zero_add, rpow, C.one_mul]
  | a + 1, b => by
    rw [Nat.succ_add, rpow, rpow, rpow_add C g a b, C.mul_assoc]

theorem rpow_mul {E : Type} (C : CommRingModel E) (g : E) (a : Nat) :
    (b : Nat) → rpow C (rpow C g a) b = rpow C g (a * b)
  | 0 => by
    simp only [Nat.mul_zero, rpow]
  | b + 1 => by
    rw [rpow, rpow_mul C g a b, ← rpow_add C g a (a * b), Nat.mul_succ, Nat.add_comm]

/-- Single-bit exponent selector: `gVal` when `b = true`, `1` when `b = false`. -/
@[expose] def bitSel {E : Type} (C : CommRingModel E) (gVal : E) (b : Bool) : E :=
  if b then gVal else C.one

/-- Little-endian natural number evaluation of a shared `{0,1}` bit-slice: `∑ b_j 2^j`. -/
@[expose] def evalBitsLE : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * evalBitsLE bs

/-- Shifted `BitZ` exponent product `∏_j bitSel C (g^(2^(shift + j))) b_j`. -/
@[expose] def bitzExpProdAt {E : Type} (C : CommRingModel E) (g : E) (shift : Nat) :
    List Bool → E
  | [] => C.one
  | b :: bs =>
    C.mul (bitSel C (rpow C g (2 ^ shift)) b) (bitzExpProdAt C g (shift + 1) bs)

/-- `BitZ` $\mathbb{Z}$-in-the-exponent product `∏_j bitSel C (g^(2^j)) b_j`. -/
@[expose] def bitzExpProd {E : Type} (C : CommRingModel E) (g : E) (bs : List Bool) : E :=
  bitzExpProdAt C g 0 bs

private theorem bitSel_rpow {E : Type} (C : CommRingModel E) (g : E) (e : Nat) (b : Bool) :
    bitSel C (rpow C g e) b = rpow C g (e * (if b then 1 else 0)) := by
  cases b with
  | false => simp only [bitSel, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, rpow]
  | true => simp only [bitSel, ↓reduceIte, Nat.mul_one]

private theorem bitzExpProdAt_eq_rpow {E : Type} (C : CommRingModel E) (g : E) :
    (shift : Nat) → (bs : List Bool) →
      bitzExpProdAt C g shift bs = rpow C g (2 ^ shift * evalBitsLE bs)
  | _, [] => by
    simp only [bitzExpProdAt, evalBitsLE, Nat.mul_zero, rpow]
  | shift, b :: bs => by
    unfold bitzExpProdAt evalBitsLE
    rw [bitSel_rpow, bitzExpProdAt_eq_rpow C g (shift + 1) bs, ← rpow_add C g]
    congr 1
    rw [Nat.pow_succ, Nat.mul_add, Nat.mul_assoc]

/-- **Core `BitZ` Exponent Identity (`bitzExpProd_eq_rpow_evalBitsLE`):**
For every shared `{0, 1}` bit-run `bs`, the `BitZ` exponent product equals `g^(evalBitsLE bs)`. -/
theorem bitzExpProd_eq_rpow_evalBitsLE {E : Type} (C : CommRingModel E) (g : E) (bs : List Bool) :
    bitzExpProd C g bs = rpow C g (evalBitsLE bs) := by
  unfold bitzExpProd
  rw [bitzExpProdAt_eq_rpow C g 0 bs, Nat.pow_zero, Nat.one_mul]

/-- Alias matching the `gpow` naming convention (`bitzExpProd_eq_gpow_evalBitsNat`). -/
theorem bitzExpProd_eq_gpow_evalBitsNat {E : Type} (C : CommRingModel E) (g : E) (bs : List Bool) :
    bitzExpProd C g bs = rpow C g (evalBitsLE bs) :=
  bitzExpProd_eq_rpow_evalBitsLE C g bs

/-- Multiplicative order lower bound in a ring: `k ↦ g^k` is injective on `{0, ..., ord - 1}`. -/
@[expose] def HasOrderAtLeast {E : Type} (C : CommRingModel E) (g : E) (ord : Nat) : Prop :=
  ∀ i j : Nat, i < ord → j < ord → rpow C g i = rpow C g j → i = j

/-- **`BitZ` Integer Addition Bridge Soundness (`bitz_integer_add_bridge_sound`):**
Multiplying two shared-bit exponent encodings `g^a * g^b = g^c` in any ring element `g` of order
`≥ ord` (with `a + b < ord` and `c < ord`) enforces exact integer addition `a + b = c`. -/
theorem bitz_integer_add_bridge_sound {E : Type} (C : CommRingModel E) (g : E) (ord : Nat)
    (hOrd : HasOrderAtLeast C g ord) (bsA bsB bsOut : List Bool)
    (hBoundAB : evalBitsLE bsA + evalBitsLE bsB < ord)
    (hBoundOut : evalBitsLE bsOut < ord)
    (hBridge : C.mul (bitzExpProd C g bsA) (bitzExpProd C g bsB) = bitzExpProd C g bsOut) :
    evalBitsLE bsA + evalBitsLE bsB = evalBitsLE bsOut := by
  rw [bitzExpProd_eq_rpow_evalBitsLE, bitzExpProd_eq_rpow_evalBitsLE,
      bitzExpProd_eq_rpow_evalBitsLE, ← rpow_add C g] at hBridge
  exact hOrd _ _ hBoundAB hBoundOut hBridge

/-- **`BitZ` Integer Multiplicative Sum-Row Bridge Soundness (`bitz_integer_sumRow_bridge_sound`):**
Composing `bitzExpProd` over base `hA = bitzExpProd C g bsA` evaluates `(g^a)^b = g^(a * b)` in
the exponent; matching `bitzExpProd C g bsOut` under `HasOrderAtLeast C g ord` enforces exact
integer multiplication `evalBitsLE bsA * evalBitsLE bsB = evalBitsLE bsOut` with zero operand copies
and zero in-circuit field emulation. -/
theorem bitz_integer_sumRow_bridge_sound {E : Type} (C : CommRingModel E) (g : E) (ord : Nat)
    (hOrd : HasOrderAtLeast C g ord) (bsA bsB bsOut : List Bool)
    (hBoundAB : evalBitsLE bsA * evalBitsLE bsB < ord)
    (hBoundOut : evalBitsLE bsOut < ord)
    (hBridge : bitzExpProd C (bitzExpProd C g bsA) bsB = bitzExpProd C g bsOut) :
    evalBitsLE bsA * evalBitsLE bsB = evalBitsLE bsOut := by
  rw [bitzExpProd_eq_rpow_evalBitsLE, bitzExpProd_eq_rpow_evalBitsLE,
      bitzExpProd_eq_rpow_evalBitsLE, rpow_mul C g] at hBridge
  exact hOrd _ _ hBoundAB hBoundOut hBridge

/-- Multi-term `BitZ` dot-product exponent accumulator `∏_i (g^(a_i))^(b_i)`. -/
@[expose] def bitzDotRowProd {E : Type} (C : CommRingModel E) (g : E) :
    List (List Bool × List Bool) → E
  | [] => C.one
  | (bsA, bsB) :: rest =>
    C.mul (bitzExpProd C (bitzExpProd C g bsA) bsB) (bitzDotRowProd C g rest)

/-- Exact integer inner product `∑_i evalBitsLE(a_i) * evalBitsLE(b_i)`. -/
@[expose] def evalDotRowBits : List (List Bool × List Bool) → Nat
  | [] => 0
  | (bsA, bsB) :: rest => evalBitsLE bsA * evalBitsLE bsB + evalDotRowBits rest

theorem bitzDotRowProd_eq_rpow {E : Type} (C : CommRingModel E) (g : E) :
    (rows : List (List Bool × List Bool)) →
      bitzDotRowProd C g rows = rpow C g (evalDotRowBits rows)
  | [] => rfl
  | (bsA, bsB) :: rest => by
    unfold bitzDotRowProd evalDotRowBits
    rw [bitzExpProd_eq_rpow_evalBitsLE, bitzExpProd_eq_rpow_evalBitsLE, rpow_mul C g,
        bitzDotRowProd_eq_rpow C g rest, ← rpow_add C g]

/-- Multi-term `BitZ` sum-of-products bridge soundness (`∑ a_i * b_i = out`). -/
theorem bitz_integer_dotRow_bridge_sound {E : Type} (C : CommRingModel E) (g : E) (ord : Nat)
    (hOrd : HasOrderAtLeast C g ord) (rows : List (List Bool × List Bool)) (bsOut : List Bool)
    (hBoundRows : evalDotRowBits rows < ord)
    (hBoundOut : evalBitsLE bsOut < ord)
    (hBridge : bitzDotRowProd C g rows = bitzExpProd C g bsOut) :
    evalDotRowBits rows = evalBitsLE bsOut := by
  rw [bitzDotRowProd_eq_rpow, bitzExpProd_eq_rpow_evalBitsLE] at hBridge
  exact hOrd _ _ hBoundRows hBoundOut hBridge

/-! ### 2.1 Bit-Width Guard, Overflow Soundness, & Concrete `GF2_64` / `Mod 17` Witnesses -/

/-- Upper bound `evalBitsLE bs < 2 ^ bs.length`. -/
theorem evalBitsLE_lt_pow2 : (bs : List Bool) → evalBitsLE bs < 2 ^ bs.length
  | [] => by simp [evalBitsLE]
  | b :: bs => by
    have ih := evalBitsLE_lt_pow2 bs
    simp only [evalBitsLE, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- Strict width guard ensuring `aBits + bBits < ordLog2`, preventing multiplicative order wrap. -/
@[expose] def bitzWidthGuard (aBits bBits ordLog2 : Nat) : Bool :=
  decide (aBits + bBits < ordLog2)

/-- Width-guard sufficiency: `bitzWidthGuard |a| |b| ordLog2 = true` guarantees `a * b < 2^ordLog2`. -/
theorem bitzWidthGuard_implies_product_lt (bsA bsB : List Bool) (ordLog2 : Nat)
    (hOk : bitzWidthGuard bsA.length bsB.length ordLog2 = true) :
    evalBitsLE bsA * evalBitsLE bsB < 2 ^ ordLog2 := by
  have hLt : bsA.length + bsB.length < ordLog2 := of_decide_eq_true hOk
  have hA : evalBitsLE bsA < 2 ^ bsA.length := evalBitsLE_lt_pow2 bsA
  have hB : evalBitsLE bsB < 2 ^ bsB.length := evalBitsLE_lt_pow2 bsB
  have hMul : evalBitsLE bsA * evalBitsLE bsB < 2 ^ bsA.length * 2 ^ bsB.length :=
    Nat.mul_lt_mul_of_lt_of_lt hA hB
  rw [← Nat.pow_add] at hMul
  have hPowLe : 2 ^ (bsA.length + bsB.length) ≤ 2 ^ ordLog2 :=
    Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hLt)
  exact Nat.lt_of_lt_of_le hMul hPowLe

/-- Width-guard refusal: whenever `aBits + bBits ≥ ordLog2`, `bitzWidthGuard` rejects (`false`). -/
theorem bitzWidthGuard_refuses_overflow (aBits bBits ordLog2 : Nat)
    (hGe : ordLog2 ≤ aBits + bBits) :
    bitzWidthGuard aBits bBits ordLog2 = false := by
  unfold bitzWidthGuard
  exact decide_eq_false (Nat.not_lt.mpr hGe)

/-! #### Closed `GF2_64` Order-64 Witness -/

private theorem gf2_64_mulAux_zero_left :
    (k : Nat) → (b : BitVec 64) → GF2_64.mulAux k 0#64 b = 0#64
  | 0, _ => rfl
  | k + 1, b => by
    have hBit : (0#64).getLsbD 0 = false := rfl
    have hShr : (0#64) >>> 1 = 0#64 := rfl
    simp only [GF2_64.mulAux, hBit, hShr, Bool.false_eq_true, ↓reduceIte,
      gf2_64_mulAux_zero_left k (GF2_64.mulX b)]

private theorem gf2_64_mul_X (b : GF2_64) :
    GF2_64.mul ⟨2#64⟩ b = ⟨GF2_64.mulX b.val⟩ := by
  cases b with | mk bv =>
  unfold GF2_64.mul
  congr 1
  have h0 : (2#64).getLsbD 0 = false := rfl
  have h1 : (2#64) >>> 1 = 1#64 := rfl
  have h2 : (1#64).getLsbD 0 = true := rfl
  have h3 : (1#64) >>> 1 = 0#64 := rfl
  rw [GF2_64.mulAux, h0, h1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [GF2_64.mulAux, h2, h3, gf2_64_mulAux_zero_left 62]
  simp only [↓reduceIte, BitVec.xor_zero]

private theorem gf2_64_mulX_shift (k : Nat) (hk : k < 63) :
    GF2_64.mulX (1#64 <<< k) = 1#64 <<< (k + 1) := by
  have hMsb : (1#64 <<< k).msb = false := by
    rw [BitVec.msb_eq_getLsbD_last]
    simp only [BitVec.getLsbD_shiftLeft, show (64 - 1 : Nat) = 63 by rfl]
    have hNotLt : ¬ (63 < k) := by omega
    have hSubNe : 63 - k ≠ 0 := by omega
    simp [hNotLt, BitVec.getLsbD_one, hSubNe]
  unfold GF2_64.mulX
  rw [hMsb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft]
  by_cases h0 : i = 0
  · subst h0; simp
  · have hNotLt1 : ¬ (i < 1) := by omega
    have hi1 : i - 1 < 64 := by omega
    simp only [hNotLt1]
    by_cases hlt : i < k + 1
    · have hlt' : i - 1 < k := by omega
      simp [hlt, hlt']
    · have hlt' : ¬ (i - 1 < k) := by omega
      have hSub : i - 1 - k = i - (k + 1) := by omega
      simp [hi, hi1, hlt, hlt', hSub]

private theorem gf2_64_rpow_X :
    (k : Nat) → k < 64 → rpow GF2_64.ringModel ⟨2#64⟩ k = ⟨1#64 <<< k⟩
  | 0, _ => rfl
  | k + 1, hk => by
    have hk63 : k < 63 := by omega
    have hk64 : k < 64 := by omega
    rw [rpow, gf2_64_rpow_X k hk64]
    change GF2_64.mul ⟨2#64⟩ ⟨1#64 <<< k⟩ = ⟨1#64 <<< (k + 1)⟩
    rw [gf2_64_mul_X, gf2_64_mulX_shift k hk63]

/-- **Closed `GF2_64` Order-64 Witness (`gf2_64_bitz_order64_witness`):**
In $\mathbb{F}_{2^{64}}$, the monomial generator $X = \langle \mathtt{2\#64} \rangle$ satisfies
`HasOrderAtLeast GF2_64.ringModel ⟨2#64⟩ 64` (all 64 powers $1, X, \dots, X^{63}$ are distinct). -/
theorem gf2_64_bitz_order64_witness :
    HasOrderAtLeast GF2_64.ringModel ⟨2#64⟩ 64 := by
  intro i j hi hj hEq
  rw [gf2_64_rpow_X i hi, gf2_64_rpow_X j hj] at hEq
  have hBv : (1#64 <<< i) = (1#64 <<< j) := congrArg GF2_64.val hEq
  have hBit : (1#64 <<< i).getLsbD i = (1#64 <<< j).getLsbD i :=
    congrArg (fun v => v.getLsbD i) hBv
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
    Nat.lt_irrefl, decide_false, Bool.not_false, Nat.sub_self, BitVec.getLsbD_one] at hBit
  by_cases hij : i < j
  · simp [hij] at hBit
  · simp only [hij, decide_false, Bool.not_false, Bool.true_and] at hBit
    have hSub : i - j = 0 := of_decide_eq_true hBit.symm
    omega

/-- Concrete closed `GF2_64` `BitZ` multiplication witness: `5 * 7 = 35 < 64` verified purely via
exponentiation `bitzExpProd` over `GF2_64.ringModel`. -/
theorem gf2_64_bitz_mul_5_7_witness :
    let bs5 : List Bool := [true, false, true]
    let bs7 : List Bool := [true, true, true]
    let bs35 : List Bool := [true, true, false, false, false, true]
    bitzExpProd GF2_64.ringModel (bitzExpProd GF2_64.ringModel ⟨2#64⟩ bs5) bs7 =
      bitzExpProd GF2_64.ringModel ⟨2#64⟩ bs35 ∧
    evalBitsLE bs5 * evalBitsLE bs7 = evalBitsLE bs35 := by
  have hEq :
      bitzExpProd GF2_64.ringModel (bitzExpProd GF2_64.ringModel ⟨2#64⟩ [true, false, true])
        [true, true, true] =
      bitzExpProd GF2_64.ringModel ⟨2#64⟩ [true, true, false, false, false, true] := by
    rw [bitzExpProd_eq_rpow_evalBitsLE, bitzExpProd_eq_rpow_evalBitsLE,
        bitzExpProd_eq_rpow_evalBitsLE, rpow_mul]
    rfl
  exact ⟨hEq, bitz_integer_sumRow_bridge_sound GF2_64.ringModel ⟨2#64⟩ 64
    gf2_64_bitz_order64_witness [true, false, true] [true, true, true]
    [true, true, false, false, false, true] (by decide) (by decide) hEq⟩

/-! #### Concrete Prime-Modulus (`Mod 17`, Order 16) Width-Guard Refusal Counterexample -/

/-- Prime-field `CommRingModel` on `Fin 17` ($\mathbb{F}_{17}$, multiplicative order `16 = 2^4`). -/
@[expose] def mod17RingModel : CommRingModel (Fin 17) where
  zero := ⟨0, by decide⟩
  one  := ⟨1, by decide⟩
  add a b := ⟨(a.val + b.val) % 17, Nat.mod_lt _ (by decide)⟩
  mul a b := ⟨(a.val * b.val) % 17, Nat.mod_lt _ (by decide)⟩
  neg a := ⟨(17 - a.val) % 17, Nat.mod_lt _ (by decide)⟩
  add_assoc a b c := Fin.ext (by
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
  add_comm a b := Fin.ext (by dsimp only; rw [Nat.add_comm])
  zero_add a := Fin.ext (by dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt])
  add_zero a := Fin.ext (by dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt])
  add_left_neg a := Fin.ext (by
    dsimp only
    have hlt : a.val < 17 := a.isLt
    rw [Nat.mod_add_mod]
    have hSum : 17 - a.val + a.val = 17 := by omega
    rw [hSum])
  mul_assoc a b c := Fin.ext (by
    dsimp only
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc])
  mul_comm a b := Fin.ext (by dsimp only; rw [Nat.mul_comm])
  one_mul a := Fin.ext (by dsimp only; rw [Nat.one_mul, Nat.mod_eq_of_lt a.isLt])
  mul_one a := Fin.ext (by dsimp only; rw [Nat.mul_one, Nat.mod_eq_of_lt a.isLt])
  zero_mul a := Fin.ext (by dsimp only; rw [Nat.zero_mul])
  mul_zero a := Fin.ext (by dsimp only; rw [Nat.mul_zero])
  left_distrib a b c := Fin.ext (by
    dsimp only
    rw [Nat.mul_mod_mod, Nat.mul_add, ← Nat.add_mod])
  right_distrib a b c := Fin.ext (by
    dsimp only
    rw [Nat.mod_mul_mod, Nat.add_mul, ← Nat.add_mod])

/-- Generator `3 : Fin 17` has exact multiplicative order `16 = 2^4` in $\mathbb{F}_{17}^*$. -/
theorem mod17_gen3_order16_witness :
    HasOrderAtLeast mod17RingModel ⟨3, by decide⟩ 16 := by
  intro i j hi hj hEq
  have hFin : (⟨i, hi⟩ : Fin 16) = ⟨j, hj⟩ := by
    have hDec : ∀ a b : Fin 16,
        rpow mod17RingModel ⟨3, by decide⟩ a.val = rpow mod17RingModel ⟨3, by decide⟩ b.val →
        a = b := by decide
    exact hDec ⟨i, hi⟩ ⟨j, hj⟩ hEq
  exact congrArg Fin.val hFin

/-- **Width-Guard Refusal & Wraparound Collision Witness (`bitz_widthGuard_refusal_collision_witness`):**
In $\mathbb{F}_{17}^*$ (`ord = 16`, `ordLog2 = 4`), two 3-bit operands `4 * 4 = 16` violate
`aBits + bBits < ordLog2` (`3 + 3 ≥ 4`): `bitzWidthGuard` refuses (`false`), and indeed
`(3^4)^4 = 3^16 ≡ 1 = 3^0 (mod 17)` collides with output `0` despite `4 * 4 ≠ 0`. -/
theorem bitz_widthGuard_refusal_collision_witness :
    let g : Fin 17 := ⟨3, by decide⟩
    let bs4 : List Bool := [false, false, true]
    let bs0 : List Bool := []
    bitzWidthGuard bs4.length bs4.length 4 = false ∧
    bitzExpProd mod17RingModel (bitzExpProd mod17RingModel g bs4) bs4 =
      bitzExpProd mod17RingModel g bs0 ∧
    evalBitsLE bs4 * evalBitsLE bs4 ≠ evalBitsLE bs0 := by
  refine ⟨bitzWidthGuard_refuses_overflow 3 3 4 (by decide), ?_, by decide⟩
  decide

/-! ### 2.2 Exact Goldilocks Subgroup Bridge Inside `GF(2^192)^×` (`0` Carry/Quotient Bits) -/

/-- Goldilocks prime modulus `p_GL = 2^64 - 2^32 + 1 = 18446744069414584321`. -/
@[expose] def goldilocksPrime : Nat := 2 ^ 64 - 2 ^ 32 + 1

/-- Multiplicative unit-group order `|GF(2^192)^×| = 2^192 - 1`. -/
@[expose] def gf2_192UnitOrder : Nat := 2 ^ 192 - 1

/-- Exact cofactor `(2^64 - 1) * (2^64 + 2^32 + 1)` projecting `GF(2^192)^×` into the order-`p_GL`
Goldilocks subgroup (`g_GL := gen ^ goldilocksCofactor`). -/
@[expose] def goldilocksCofactor : Nat := (2 ^ 64 - 1) * (2 ^ 64 + 2 ^ 32 + 1)

/-- **Exact Goldilocks Divisibility of `|GF(2^192)^×|` (`goldilocks_divides_gf2_192_unit_order`):**
`(2^64 - 1) * (2^64 + 2^32 + 1) * (2^64 - 2^32 + 1) = 2^192 - 1`, so `p_GL = 2^64 - 2^32 + 1`
divides `|GF(2^192)^×|` evenly and `(ℤ / p_GL ℤ, +)` embeds homomorphically into `(GF(2^192)^×, ·)`
via `x ↦ g_GL^x` with **zero carry or quotient bits**. -/
theorem goldilocks_divides_gf2_192_unit_order :
    (2 ^ 64 - 1) * (2 ^ 64 + 2 ^ 32 + 1) * (2 ^ 64 - 2 ^ 32 + 1) = 2 ^ 192 - 1 ∧
    goldilocksCofactor * goldilocksPrime = gf2_192UnitOrder := by
  decide

private theorem rpow_one_base {E : Type} (C : CommRingModel E) :
    (n : Nat) → rpow C C.one n = C.one
  | 0 => rfl
  | n + 1 => by
    rw [rpow, C.one_mul, rpow_one_base C n]

theorem rpow_mod_of_order_dvd {E : Type} (C : CommRingModel E) (g : E) (p n : Nat)
    (hPer : rpow C g p = C.one) :
    rpow C g (n % p) = rpow C g n := by
  conv => rhs; rw [← Nat.div_add_mod n p]
  rw [rpow_add C g, ← rpow_mul C g p (n / p), hPer, rpow_one_base C (n / p), C.one_mul]

/-- **Zero-Carry Goldilocks Subgroup Homomorphism (`goldilocks_exp_hom_zero_carry`):**
For any element `gGL` of exact multiplicative order `goldilocksPrime` inside a commutative ring
(in particular `g_GL = gen ^ goldilocksCofactor ∈ GF(2^192)^×`), exponentiation `x ↦ gGL^x` is
an exact homomorphism `(ℤ / p_GL ℤ, +) ↪ (E^×, ·)` requiring **zero carry or quotient bits**. -/
theorem goldilocks_exp_hom_zero_carry {E : Type} (C : CommRingModel E) (gGL : E)
    (hPer : rpow C gGL goldilocksPrime = C.one) (a b : Nat) :
    rpow C gGL ((a + b) % goldilocksPrime) = C.mul (rpow C gGL a) (rpow C gGL b) := by
  rw [rpow_mod_of_order_dvd C gGL goldilocksPrime (a + b) hPer, rpow_add C gGL a b]

/-- **Exact Goldilocks Additive & Multiplicative Bridge Without Carry/Quotient Bits (`goldilocks_bridge_zero_carry_sound`):**
Inside the order-`p_GL` subgroup of `GF(2^192)^×`, group multiplication `gGL^a * gGL^b = gGL^c`
is equivalent to exact modular addition `(a + b) % p_GL = c`, and repeated exponentiation
`(gGL^a)^b = gGL^c` is equivalent to exact modular multiplication `(a * b) % p_GL = c`. -/
theorem goldilocks_bridge_zero_carry_sound {E : Type} (C : CommRingModel E) (gGL : E)
    (hPer : rpow C gGL goldilocksPrime = C.one)
    (hOrd : HasOrderAtLeast C gGL goldilocksPrime)
    (a b c : Nat) (hc : c < goldilocksPrime) :
    (C.mul (rpow C gGL a) (rpow C gGL b) = rpow C gGL c ↔ (a + b) % goldilocksPrime = c) ∧
    (rpow C (rpow C gGL a) b = rpow C gGL c ↔ (a * b) % goldilocksPrime = c) := by
  have hPos : 0 < goldilocksPrime := by decide
  constructor
  · constructor
    · intro hEq
      rw [← goldilocks_exp_hom_zero_carry C gGL hPer a b] at hEq
      exact hOrd _ _ (Nat.mod_lt _ hPos) hc hEq
    · intro hMod
      rw [← goldilocks_exp_hom_zero_carry C gGL hPer a b, hMod]
  · constructor
    · intro hEq
      rw [rpow_mul C gGL a b, ← rpow_mod_of_order_dvd C gGL goldilocksPrime (a * b) hPer] at hEq
      exact hOrd _ _ (Nat.mod_lt _ hPos) hc hEq
    · intro hMod
      rw [rpow_mul C gGL a b, ← rpow_mod_of_order_dvd C gGL goldilocksPrime (a * b) hPer, hMod]

/-- Exact multiplicative order `ord` of a unit `g` in a `CommRingModel E`:
`0 < ord`, `g^ord = 1`, `g^k ≠ 1` for every `0 < k < ord`, and `g` admits a multiplicative
inverse `gInv` (`g * gInv = 1`, giving left/right multiplicative cancellation). -/
@[expose] def ExactOrder {E : Type} (C : CommRingModel E) (g : E) (ord : Nat) : Prop :=
  0 < ord ∧
  rpow C g ord = C.one ∧
  (∀ k : Nat, 0 < k → k < ord → rpow C g k ≠ C.one) ∧
  (∃ gInv : E, C.mul g gInv = C.one)

private theorem rpow_mul_inv {E : Type} (C : CommRingModel E) (g gInv : E)
    (hInv : C.mul g gInv = C.one) :
    (k : Nat) → C.mul (rpow C gInv k) (rpow C g k) = C.one
  | 0 => C.mul_one C.one
  | k + 1 => by
    rw [rpow, rpow, C.mul_four_interchange gInv (rpow C gInv k) g (rpow C g k),
        C.mul_comm gInv g, hInv, rpow_mul_inv C g gInv hInv k, C.one_mul]

/-- Any unit `g` of exact multiplicative order `ord` is injective on `{0, ..., ord - 1}`. -/
theorem exactOrder_implies_hasOrderAtLeast {E : Type} (C : CommRingModel E) (g : E) (ord : Nat)
    (hExact : ExactOrder C g ord) : HasOrderAtLeast C g ord := by
  rcases hExact with ⟨_, _, hMin, ⟨gInv, hInv⟩⟩
  intro i j hi hj hEq
  have hCancel : ∀ a b : Nat, a < b → b < ord → rpow C g a = rpow C g b → False := by
    intro a b hab hb hAb
    have hDiffPos : 0 < b - a := by omega
    have hDiffLt : b - a < ord := by omega
    have hSplit : b = a + (b - a) := by omega
    rw [hSplit, rpow_add C g a (b - a)] at hAb
    have hMul := congrArg (C.mul (rpow C gInv a)) hAb
    rw [rpow_mul_inv C g gInv hInv a, ← C.mul_assoc, rpow_mul_inv C g gInv hInv a, C.one_mul] at hMul
    exact hMin (b - a) hDiffPos hDiffLt hMul.symm
  by_cases hij : i = j
  · exact hij
  · by_cases hlt : i < j
    · exact False.elim (hCancel i j hlt hj hEq)
    · exact False.elim (hCancel j i (by omega) hi hEq.symm)

/-- **Complete Goldilocks Subgroup Isomorphism (`goldilocks_subgroup_isomorphism_iff`):**
For any generator `g` of exact multiplicative order `goldilocksPrime` (such as
`g_GL = gen ^ goldilocksCofactor ∈ GF(2^192)^×`), exponentiation `x ↦ g^x` is an exact group
isomorphism `(ℤ / p_GL ℤ, +) ≅ ⟨g⟩` with zero carry/quotient bits in both directions:
`g^a = g^b ↔ a = b` for `a, b < p_GL`, and `g^((a + b) % p_GL) = g^a · g^b`. -/
theorem goldilocks_subgroup_isomorphism_iff {E : Type} (C : CommRingModel E) (g : E)
    (hExact : ExactOrder C g goldilocksPrime)
    (a b : Nat) (ha : a < goldilocksPrime) (hb : b < goldilocksPrime) :
    (rpow C g a = rpow C g b ↔ a = b) ∧
    rpow C g ((a + b) % goldilocksPrime) = C.mul (rpow C g a) (rpow C g b) := by
  refine ⟨⟨exactOrder_implies_hasOrderAtLeast C g goldilocksPrime hExact a b ha hb,
           fun h => h ▸ rfl⟩,
          goldilocks_exp_hom_zero_carry C g hExact.2.1 a b⟩

/-- Prime-field `CommRingModel` on `Fin 11` ($\mathbb{F}_{11}$, unit-group order `10 = 2 · 5`)
hosting an exact prime-order-`5` subgroup generated by `4 = 2^2`. -/
@[expose] def mod11RingModel : CommRingModel (Fin 11) where
  zero := ⟨0, by decide⟩
  one  := ⟨1, by decide⟩
  add a b := ⟨(a.val + b.val) % 11, Nat.mod_lt _ (by decide)⟩
  mul a b := ⟨(a.val * b.val) % 11, Nat.mod_lt _ (by decide)⟩
  neg a := ⟨(11 - a.val) % 11, Nat.mod_lt _ (by decide)⟩
  add_assoc     := by decide
  add_comm      := by decide
  zero_add      := by decide
  add_zero      := by decide
  add_left_neg  := by decide
  mul_assoc     := by decide
  mul_comm      := by decide
  one_mul       := by decide
  mul_one       := by decide
  zero_mul      := by decide
  mul_zero      := by decide
  left_distrib  := by decide
  right_distrib := by decide

/-- Closed concrete prime-order subgroup witness: `4 ∈ 𝔽₁₁^*` has exact prime order `5`
(cofactor `2`, `2 * 5 = 10 = |𝔽₁₁^*|`, inverse `3` since `4 * 3 ≡ 1 (mod 11)`). -/
theorem mod11_gen4_exactOrder5_witness :
    ExactOrder mod11RingModel ⟨4, by decide⟩ 5 := by
  refine ⟨by decide, by decide, ?_, ⟨⟨3, by decide⟩, by decide⟩⟩
  intro k hkPos hkLt
  have hCases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hCases with rfl | rfl | rfl | rfl <;> decide

/-- Closed concrete prime-order subgroup isomorphism witness over `𝔽₁₁^*` (`ord = 5`):
both injectivity `4^a = 4^b ↔ a = b` on `{0..4}` and zero-carry modular homomorphism
`4^((a + b) % 5) = 4^a * 4^b` hold constructively. -/
theorem primeOrderSubgroup_isomorphism_concrete_witness (a b : Nat) (ha : a < 5) (hb : b < 5) :
    (rpow mod11RingModel ⟨4, by decide⟩ a = rpow mod11RingModel ⟨4, by decide⟩ b ↔ a = b) ∧
    rpow mod11RingModel ⟨4, by decide⟩ ((a + b) % 5) =
      mod11RingModel.mul (rpow mod11RingModel ⟨4, by decide⟩ a)
        (rpow mod11RingModel ⟨4, by decide⟩ b) := by
  have hExact := mod11_gen4_exactOrder5_witness
  refine ⟨⟨exactOrder_implies_hasOrderAtLeast mod11RingModel ⟨4, by decide⟩ 5 hExact a b ha hb,
           fun h => h ▸ rfl⟩, ?_⟩
  rw [rpow_mod_of_order_dvd mod11RingModel ⟨4, by decide⟩ 5 (a + b) hExact.2.1, rpow_add]

end Aurora.Proof.BridgeCut

end
