module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.Syntax
public import Aurora.Core.BunchedUmem
public import Aurora.Proof.MBP
public import Aurora.Proof.PresSquares
public import Aurora.Proof.FoldCore

/-!
# `Aurora.Proof.BridgeCut` — Straight-Line Heterogeneous `bridgeCut` Cospans

Mechanizes Aurora's zero-recursion cross-algebra `bridgeCut` over shared `{0, 1}^m` boundary slices
(`0` Mathlib, `0` `Classical.choice`, kernel-only constructive proofs):

1. **`BitZ` $\mathbb{Z}$-in-the-Exponent Shared-Bit Multiplicative & Additive Bridge**:
   - `rpow`, `rpow_add`, `rpow_mul` over any `Aurora.Proof.MBP.CommRingModel E`;
   - `bitSel`, `evalBitsLE`, `bitzExpProd`, and **`bitzExpProd_eq_rpow_evalBitsLE`** (also aliased
     as **`bitzExpProd_eq_gpow_evalBitsNat`**);
   - **`bitz_integer_sumRow_bridge_sound`**, **`bitz_integer_add_bridge_sound`**, and
     **`bitz_integer_dotRow_bridge_sound`**: exact integer arithmetic across shared `{0,1}` bit-runs
     without operand copying or verifier-in-circuit field emulation;
   - Concrete closed `GF2_64` order-64 witness (`gf2_64_bitz_order64_witness`), `Fin 17` order-16
     witness, and `bitzWidthGuard` refusal with concrete wraparound collision counterexample when
     `aBits + bBits ≥ ordLog2`.

2. **Frigo–Shelat Dual-Basis Trace Bit-Plucking (`dualBasis_bit_pluck_exact`)**:
   - `DualBasisBridge E m` over any characteristic-2 `CommRingModel E` with $\mathbb{F}_2$-linear
     trace `tr`, primal/dual bases, and biorthogonality;
   - **`dualBasis_bit_pluck_exact`** (`0` bit-constraint gates) and
     **`dualBasis_linear_bitClaim_iff_traceZero`**;
   - Concrete closed `DualBasisBridge GF2_64 4` witness (`gf2_64_dualBasis4_witness`).

3. **Commitment-Free `K^-` Negative Coterm Pullback (`coterm_pullback_chain_exact`)**:
   - `LinOp`, `applyLin`, `pullCoterm`, `inner_applyLin_eq_pullCoterm`;
   - Arbitrarily deep typed `LinChain`, **`coterm_pullback_chain_exact`** (`pullCoterm_chain_exact`),
     and **`coterm_pullback_zero_commits`** (`0` intermediate committed cells on `.neg` chains).

4. **Heterogeneous `JointBridgeOpening` Cospan Composition (`bridgeCut_cospan_joint_extract`)**:
   - `SharedBoundaryPres`, `BridgeCospanStmt`, `BridgeCospanWit`, `JointOpeningStmt`, `cospanRecv`,
     `CospanBoundaryBinding`, **`cospanRbrGhost`**, **`bridgeCut_cospan_joint_extract`**, and
     additive RBR `badCard` composition (`cospan_badCard_sum_add`), with a closed concrete
     1-round-per-branch (`N = 2`, `sumBadCard = 2`) binary-to-integer cospan witness.
-/

public section

namespace Aurora.Proof.BridgeCut

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Proof.PresSquares

/-! ## 1. Finite Sums (Reusing `Aurora.Proof.MBP.finSum`), XOR Folds, & Ring Exponentiation (`rpow`) -/

/-- Structural XOR fold over `Fin n → Bool`. -/
@[expose] def finXor : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, f => xor (headFin f) (finXor (tailFin f))

theorem finSum_zero {R : Type} (C : CommRingModel R) :
    {n : Nat} → finSum C (fun _ : Fin n => C.zero) = C.zero
  | 0 => rfl
  | n + 1 => by
    unfold finSum headFin tailFin
    rw [finSum_zero C (n := n), C.add_zero]

theorem finSum_mul {R : Type} (C : CommRingModel R) (c : R) :
    {n : Nat} → (f : Fin n → R) →
      C.mul (finSum C f) c = finSum C (fun i => C.mul (f i) c)
  | 0, _ => C.zero_mul c
  | _ + 1, f => by
    unfold finSum
    rw [C.right_distrib, finSum_mul C c (tailFin f)]
    rfl

theorem finSum_swap {R : Type} (C : CommRingModel R) :
    {m n : Nat} → (f : Fin m → Fin n → R) →
      finSum C (fun i => finSum C (fun j => f i j)) =
        finSum C (fun j => finSum C (fun i => f i j))
  | 0, _, _ => by
    change C.zero = finSum C (fun _ => C.zero)
    exact (finSum_zero C).symm
  | _ + 1, _, f => by
    change C.add (finSum C (headFin f))
        (finSum C (fun i => finSum C (fun j => tailFin f i j))) =
      finSum C (fun j => C.add (headFin f j) (finSum C (fun i => tailFin f i j)))
    rw [finSum_swap C (fun i j => tailFin f i j), finSum_add C]

private theorem finXor_false : {n : Nat} → finXor (fun _ : Fin n => false) = false
  | 0 => rfl
  | n + 1 => by
    unfold finXor headFin tailFin
    rw [finXor_false (n := n)]
    rfl

private theorem finXor_single :
    {n : Nat} → (k : Fin n) → (g : Fin n → Bool) →
      finXor (fun j => if j == k then g j else false) = g k
  | 0, k, _ => Fin.elim0 k
  | n + 1, ⟨0, _⟩, g => by
    unfold finXor headFin tailFin
    have hEq0 : (⟨0, Nat.zero_lt_succ n⟩ == (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))) = true := rfl
    have hTail : (fun j : Fin n =>
        if (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1)) == ⟨0, Nat.zero_lt_succ n⟩
        then g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ else false) =
        (fun _ : Fin n => false) := by
      funext j
      simp [BEq.beq]
    simp only [hEq0, ↓reduceIte, hTail, finXor_false, Bool.xor_false]
  | n + 1, ⟨k' + 1, hk⟩, g => by
    unfold finXor headFin tailFin
    have hNe0 : ((⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) == ⟨k' + 1, hk⟩) = false := by
      simp [BEq.beq]
    have hTail : (fun j : Fin n =>
        if (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1)) == ⟨k' + 1, hk⟩
        then g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ else false) =
        (fun j : Fin n =>
          if j == ⟨k', Nat.lt_of_succ_lt_succ hk⟩
          then g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ else false) := by
      funext j
      have hBeq : ((⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1)) == ⟨k' + 1, hk⟩) =
          (j == ⟨k', Nat.lt_of_succ_lt_succ hk⟩) := by
        simp only [BEq.beq]
        by_cases h : j.val = k'
        · have hFin : j = ⟨k', Nat.lt_of_succ_lt_succ hk⟩ := Fin.ext h
          simp [hFin]
        · have hFin : j ≠ ⟨k', Nat.lt_of_succ_lt_succ hk⟩ := fun e => h (congrArg Fin.val e)
          simp [h, hFin]
      rw [hBeq]
    simp only [hNe0, Bool.false_eq_true, ↓reduceIte, Bool.false_xor, hTail]
    exact finXor_single ⟨k', Nat.lt_of_succ_lt_succ hk⟩ (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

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

/-! ## 3. Frigo–Shelat Dual-Basis Trace Bit-Plucking (`dualBasis_bit_pluck_exact`) -/

/-- Characteristic-2 dual-basis trace bridge enabling zero-gate bit-plucking and linear bit claims. -/
structure DualBasisBridge (E : Type) (m : Nat) where
  C       : CommRingModel E
  char2   : ∀ x : E, C.add x x = C.zero
  tr      : E → Bool
  tr_zero : tr C.zero = false
  tr_add  : ∀ x y : E, tr (C.add x y) = xor (tr x) (tr y)
  primal  : Fin m → E
  dual    : Fin m → E
  biorth  : ∀ j k : Fin m, tr (C.mul (primal j) (dual k)) = decide (j.val = k.val)

/-- Pack `m` bits `bs : Fin m → Bool` into one extension element `∑_j bs(j) · primal(j)`. -/
@[expose] def packBits {E : Type} {m : Nat} (B : DualBasisBridge E m) (bs : Fin m → Bool) : E :=
  finSum B.C (fun j => if bs j then B.primal j else B.C.zero)

/-- Dual linear-combination mask `∑_{k : coeffs k} dual(k)` for testing an $\mathbb{F}_2$-linear
relation on packed bits in a single field multiplication + trace. -/
@[expose] def dualMask {E : Type} {m : Nat} (B : DualBasisBridge E m)
    (coeffs : Fin m → Bool) : E :=
  finSum B.C (fun k => if coeffs k then B.dual k else B.C.zero)

/-- $\mathbb{F}_2$-linear combination `∑_{k < m} coeffs(k) · bs(k)` over `Bool`. -/
@[expose] def linearBitEval {m : Nat} (coeffs bs : Fin m → Bool) : Bool :=
  finXor (fun k => coeffs k && bs k)

private theorem tr_finSum {E : Type} {m : Nat} (B : DualBasisBridge E m) :
    {n : Nat} → (f : Fin n → E) → B.tr (finSum B.C f) = finXor (fun i => B.tr (f i))
  | 0, _ => B.tr_zero
  | _ + 1, f => by
    unfold finSum finXor
    rw [B.tr_add, tr_finSum B (tailFin f)]
    rfl

/-- **Frigo–Shelat Dual-Basis Bit-Plucking (`dualBasis_bit_pluck_exact`):**
Multiplying `packBits B bs` by `B.dual k` and applying `B.tr` extracts exact bit `bs k` with
**zero bit-constraint gates**. -/
theorem dualBasis_bit_pluck_exact {E : Type} {m : Nat} (B : DualBasisBridge E m)
    (bs : Fin m → Bool) (k : Fin m) :
    B.tr (B.C.mul (packBits B bs) (B.dual k)) = bs k := by
  unfold packBits
  rw [finSum_mul B.C (B.dual k), tr_finSum B]
  have hTerm :
      (fun j : Fin m => B.tr (B.C.mul (if bs j then B.primal j else B.C.zero) (B.dual k))) =
      (fun j : Fin m => if j == k then bs j else false) := by
    funext j
    cases hbj : bs j with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, B.C.zero_mul, B.tr_zero]
      split <;> rfl
    | true =>
      have orth : B.tr (B.C.mul (B.primal j) (B.dual k)) = (j == k) := B.biorth j k
      simp only [↓reduceIte, orth]
      cases hjk : (j == k) <;> rfl
  rw [hTerm]
  exact finXor_single k bs

/-- Single-multiplication evaluation of an arbitrary $\mathbb{F}_2$-linear bit relation via `dualMask`. -/
theorem dualBasis_linear_trace_exact {E : Type} {m : Nat} (B : DualBasisBridge E m)
    (coeffs bs : Fin m → Bool) :
    B.tr (B.C.mul (packBits B bs) (dualMask B coeffs)) = linearBitEval coeffs bs := by
  unfold dualMask linearBitEval
  rw [mul_finSum B.C (packBits B bs), tr_finSum B]
  congr 1
  funext k
  cases hck : coeffs k with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, B.C.mul_zero, B.tr_zero, Bool.false_and]
  | true =>
    simp only [↓reduceIte, Bool.true_and, dualBasis_bit_pluck_exact B bs k]

/-- **Dual-Basis Linear Bit-Claim Characterization (`dualBasis_linear_bitClaim_iff_traceZero`):**
A bit-linear relation `∑_{k < m} coeffs(k) · bs(k) = rhsBit` over $\mathbb{F}_2$ holds iff
`B.tr (packBits B bs * dualMask B coeffs) == rhsBit` (equivalently XOR with `rhsBit` is `false`). -/
theorem dualBasis_linear_bitClaim_iff_traceZero {E : Type} {m : Nat} (B : DualBasisBridge E m)
    (coeffs bs : Fin m → Bool) (rhsBit : Bool) :
    linearBitEval coeffs bs = rhsBit ↔
      (B.tr (B.C.mul (packBits B bs) (dualMask B coeffs)) == rhsBit) = true := by
  rw [dualBasis_linear_trace_exact B coeffs bs]
  cases linearBitEval coeffs bs <;> cases rhsBit <;> decide

/-- Concrete closed `DualBasisBridge` on `GF2_64` (`m = 4`) using MSB bit-coordinate linear trace
`x ↦ x.val.getLsbD 63`, primal monomials `1, X, X^2, X^3`, and dual basis `X^63, X^62, X^61, X^60`. -/
@[expose] def gf2_64_dualBasis4 : DualBasisBridge GF2_64 4 where
  C       := GF2_64.ringModel
  char2   := GF2_64.char2_add_self
  tr      := fun x => x.val.getLsbD 63
  tr_zero := rfl
  tr_add  := fun x y => by
    cases x; cases y
    change (BitVec.xor _ _).getLsbD 63 = xor _ _
    simp
  primal  := fun j => ⟨1#64 <<< j.val⟩
  dual    := fun k => ⟨1#64 <<< (63 - k.val)⟩
  biorth  := by decide

/-- Closed concrete witness exercising `dualBasis_bit_pluck_exact` and
`dualBasis_linear_bitClaim_iff_traceZero` on `GF2_64`. -/
theorem gf2_64_dualBasis4_witness :
    let bs : Fin 4 → Bool := fun k => decide (k.val = 0 ∨ k.val = 2)
    let coeffs : Fin 4 → Bool := fun k => decide (k.val = 0 ∨ k.val = 1 ∨ k.val = 2)
    gf2_64_dualBasis4.tr (GF2_64.mul (packBits gf2_64_dualBasis4 bs)
      (gf2_64_dualBasis4.dual ⟨2, by decide⟩)) = true ∧
    (gf2_64_dualBasis4.tr (GF2_64.mul (packBits gf2_64_dualBasis4 bs)
      (dualMask gf2_64_dualBasis4 coeffs)) == false) = true := by
  constructor
  · exact dualBasis_bit_pluck_exact gf2_64_dualBasis4 _ ⟨2, by decide⟩
  · exact (dualBasis_linear_bitClaim_iff_traceZero gf2_64_dualBasis4 _ _ false).mp (by decide)

/-! ### Full trace bases and finite binary fields

The four-bit projection above only spans a subspace. Soundness for an arbitrary
committed field element requires reconstruction on the entire carrier. -/

open Aurora.Proof.FoldCore (hilbert90Mask hilbert90_char2_one_square_collapse char2_frobenius_add)

section TraceCoordinates

variable {F : Type} {m : Nat} (B : DualBasisBridge F m)

@[expose] def traceBits (x : F) : Fin m → Bool :=
  fun k => B.tr (B.C.mul x (B.dual k))

/-- Lemmas 2.2 and 3.2. All coordinates vanish only on zero. -/
theorem dualBasis_trace_nondegenerate
    (spans : ∀ x, packBits B (traceBits B x) = x) (z : F)
    (hz : ∀ k, traceBits B z k = false) : z = B.C.zero := by
  calc
    z = packBits B (traceBits B z) := (spans z).symm
    _ = B.C.zero := by
      simp only [packBits, hz, Bool.false_eq_true, ↓reduceIte, finSum_zero]

theorem dualBasis_nonzero_coordinate
    (spans : ∀ x, packBits B (traceBits B x) = x) (z : F) (hz : z ≠ B.C.zero) :
    ∃ k, traceBits B z k = true := by
  apply Decidable.byContradiction
  intro hn
  apply hz
  apply dualBasis_trace_nondegenerate B spans
  intro k
  cases h : traceBits B z k with
  | false => rfl
  | true => exact False.elim (hn ⟨k, h⟩)

end TraceCoordinates

/-- A finite domain in characteristic two with a full trace basis.
The field operations used below only require cancellation of nonzero factors. -/
structure FiniteChar2FieldModel (F : Type) [DecidableEq F] where
  dim : Nat
  basis : DualBasisBridge F dim
  spans : ∀ x, packBits basis (traceBits basis x) = x
  elems : List F
  nodup : elems.Nodup
  cover : ∀ x, x ∈ elems
  domain : ∀ x y, basis.C.mul x y = basis.C.zero → x = basis.C.zero ∨ y = basis.C.zero
  tr_sq : ∀ t, basis.tr (basis.C.mul t t) = basis.tr t
  c1 : F
  tr_c1 : basis.tr c1 = true

private theorem add_eq_zero_iff {F : Type} (C : CommRingModel F)
    (char2 : ∀ x, C.add x x = C.zero) (x y : F) : C.add x y = C.zero ↔ x = y :=
  ⟨fun h => (C.neg_unique h).trans (C.neg_unique (char2 y)).symm, fun h => h ▸ char2 y⟩

private theorem add_cancel_right {F : Type} (C : CommRingModel F) (x y z : F)
    (h : C.add x z = C.add y z) : x = y := by
  have hh := congrArg (fun a => C.add a (C.neg z)) h
  rwa [C.add_assoc, C.add_assoc, C.add_right_neg, C.add_zero, C.add_zero] at hh

section FiniteField

variable {F : Type} [DecidableEq F] (K : FiniteChar2FieldModel F)

theorem artinSchreier_kernel (t : F) :
    hilbert90Mask K.basis.C t = K.basis.C.zero ↔ t = K.basis.C.zero ∨ t = K.basis.C.one := by
  have factor : hilbert90Mask K.basis.C t = K.basis.C.mul t (K.basis.C.add t K.basis.C.one) := by
    rw [K.basis.C.left_distrib, K.basis.C.mul_one]
    rfl
  rw [factor]
  constructor
  · intro h
    exact (K.domain _ _ h).imp_right (add_eq_zero_iff K.basis.C K.basis.char2 t K.basis.C.one).mp
  · rintro (rfl | rfl)
    · exact K.basis.C.zero_mul _
    · rw [K.basis.char2, K.basis.C.mul_zero]

theorem artinSchreier_trace_zero (t : F) : K.basis.tr (hilbert90Mask K.basis.C t) = false := by
  rw [hilbert90Mask, K.basis.tr_add, K.tr_sq]
  cases K.basis.tr t <;> rfl

private theorem square_injective (x y : F) (h : K.basis.C.mul x x = K.basis.C.mul y y) : x = y := by
  have hs := char2_frobenius_add K.basis.C K.basis.char2 x y
  rw [h, K.basis.char2] at hs
  exact (add_eq_zero_iff K.basis.C K.basis.char2 x y).mp ((K.domain _ _ hs).elim id id)

private theorem cancel_nonzero (x y z : F) (hz : z ≠ K.basis.C.zero)
    (h : K.basis.C.mul x z = K.basis.C.mul y z) : x = y := by
  have hm : K.basis.C.mul (K.basis.C.add x y) z = K.basis.C.zero := by
    rw [K.basis.C.right_distrib, h, K.basis.char2]
  exact (add_eq_zero_iff K.basis.C K.basis.char2 x y).mp ((K.domain _ _ hm).resolve_right hz)

end FiniteField

private theorem nodup_map_on {α β : Type} {xs : List α} (nd : xs.Nodup) (f : α → β)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun ha hb ne h => ne (inj _ ha _ hb h)) nd)

/-- Remove each member once without choosing an equality oracle for functions. -/
private theorem subset_length {α : Type} {xs ys : List α} (nd : xs.Nodup)
    (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨l, r, rfl⟩ := List.append_of_mem (sub (List.mem_cons_self (a := x)))
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have incl : xs ⊆ l ++ r := by
      intro y hy
      have h := List.mem_append.mp (sub (.tail _ hy))
      apply List.mem_append.mpr
      rcases h with left | right
      · exact Or.inl left
      · rcases List.mem_cons.mp right with rfl | mem
        · exact False.elim (fresh hy)
        · exact Or.inr mem
    have bound := ih tail incl
    rw [List.length_append] at bound
    rw [List.length_cons, List.length_append, List.length_cons, ← Nat.add_assoc]
    exact Nat.succ_le_succ bound

private theorem full_subset {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (sub : xs ⊆ ys) (len : xs.length = ys.length) : ys ⊆ xs := by
  intro x hx
  apply Decidable.byContradiction
  intro hn
  have big := List.nodup_cons.mpr (And.intro hn nd)
  have h := subset_length big (ys := ys) (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hm
    · exact hx
    · exact sub hm)
  rw [List.length_cons, len] at h
  exact Nat.not_succ_le_self _ h

/-- Count either side of a partition by an involution interchanging its sides. -/
private theorem half_of_flip {α : Type} (xs : List α) (nd : xs.Nodup)
    (p : α → Bool) (flip : α → α) (closed : ∀ x ∈ xs, flip x ∈ xs)
    (inv : ∀ x, flip (flip x) = x) (swap : ∀ x, p (flip x) = !p x) :
    2 * (xs.filter (fun x => !p x)).length = xs.length := by
  have le : ∀ q r : α → Bool, (∀ x, r (flip x) = q x) →
      (xs.filter q).length ≤ (xs.filter r).length := by
    intro q r eq
    have d := nodup_map_on (nd.sublist (List.filter_sublist (p := q))) flip (by
      intro x hx y hy h
      exact (inv x).symm.trans ((congrArg flip h).trans (inv y)))
    rw [← List.length_map (f := flip)]
    apply subset_length d
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hm, hq⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨closed x hm, (eq x).trans hq⟩
  have eq := Nat.le_antisymm (le (fun x => !p x) p swap)
    (le p (fun x => !p x) (fun x => by rw [swap, Bool.not_not]))
  have split := (List.filter_append_perm p xs).length_eq
  rw [List.length_append, ← eq, ← Nat.two_mul] at split
  exact split

section Hilbert90

variable {F : Type} [DecidableEq F] (K : FiniteChar2FieldModel F)

private theorem trace_half (p : F → Bool) (a : F) (swap : ∀ x, p (K.basis.C.add x a) = !p x) :
    2 * (K.elems.filter (fun x => !p x)).length = K.elems.length :=
  half_of_flip K.elems K.nodup p (fun x => K.basis.C.add x a) (fun _ _ => K.cover _)
    (fun x => by rw [K.basis.C.add_assoc, K.basis.char2, K.basis.C.add_zero]) swap

@[expose] def traceKernel : List F := K.elems.filter fun z => !K.basis.tr z

/-- One input per pair {t, t+1}, also when the trace of 1 is zero. -/
@[expose] def artinSchreierReps : List F :=
  K.elems.filter fun t => !K.basis.tr (K.basis.C.mul t K.c1)

@[expose] def artinSchreierImage : List F :=
  (artinSchreierReps K).map (hilbert90Mask K.basis.C)

theorem trace_kernel_card : 2 * (traceKernel K).length = K.elems.length := by
  apply trace_half K K.basis.tr K.c1
  intro x
  rw [K.basis.tr_add, K.tr_c1, Bool.xor_true]

theorem artinSchreier_image_card :
    (artinSchreierImage K).Nodup ∧ 2 * (artinSchreierImage K).length = K.elems.length := by
  constructor
  · apply nodup_map_on (K.nodup.sublist List.filter_sublist)
    intro x hx y hy eq
    have h := (hilbert90_char2_one_square_collapse K.basis.C K.basis.char2 x y).1
    rw [eq, K.basis.char2] at h
    rcases (artinSchreier_kernel K _).mp h with hz | ho
    · exact (add_eq_zero_iff K.basis.C K.basis.char2 _ _).mp hz
    · have tx := Eq.mp (Bool.not_eq_true' _) (List.mem_filter.mp hx).2
      have ty := Eq.mp (Bool.not_eq_true' _) (List.mem_filter.mp hy).2
      have bad := congrArg (fun a => K.basis.tr (K.basis.C.mul a K.c1)) ho
      rw [K.basis.C.right_distrib, K.basis.tr_add, tx, ty, K.basis.C.one_mul, K.tr_c1] at bad
      contradiction
  · rw [artinSchreierImage, List.length_map]
    apply trace_half K (fun t => K.basis.tr (K.basis.C.mul t K.c1)) K.basis.C.one
    intro t
    rw [K.basis.C.right_distrib, K.basis.C.one_mul, K.basis.tr_add, K.tr_c1, Bool.xor_true]

/-- Additive Hilbert 90 (Lemma 4.1). The image injects into the kernel,
and the two independent counts force it to fill the kernel. -/
theorem char2_trace_zero_iff_artin_schreier (z : F) :
    K.basis.tr z = false ↔ ∃ t : F, K.basis.C.add (K.basis.C.mul t t) t = z := by
  constructor
  · intro hz
    have sub : artinSchreierImage K ⊆ traceKernel K := by
      intro u hu
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
      exact List.mem_filter.mpr ⟨K.cover _, by rw [artinSchreier_trace_zero]; rfl⟩
    obtain ⟨nd, card⟩ := artinSchreier_image_card K
    have len := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (card.trans (trace_kernel_card K).symm)
    have mem : z ∈ traceKernel K := List.mem_filter.mpr ⟨K.cover _, by rw [hz]; rfl⟩
    obtain ⟨t, ht, eq⟩ := List.mem_map.mp (full_subset nd sub len mem)
    exact ⟨t, eq⟩
  · rintro ⟨t, rfl⟩
    exact artinSchreier_trace_zero K t

end Hilbert90

/-! ### Closed example in GF(2)[u]/(u³ + u + 1) -/

namespace GF8

/-- Little-endian coefficients of 1, u and u². -/
@[expose] def add (x y : Fin 8) : Fin 8 :=
  let bit := fun d => (x.val / d + y.val / d) % 2
  ⟨(bit 1 + 2 * bit 2 + 4 * bit 4) % 8, Nat.mod_lt _ (by decide)⟩

/-- Powers of u are 1, u, u², u+1, u²+u, u²+u+1, u²+1. -/
@[expose] def mul (x y : Fin 8) : Fin 8 :=
  let log : Nat → Nat
    | 1 => 0 | 2 => 1 | 4 => 2 | 3 => 3 | 6 => 4 | 7 => 5 | _ => 6
  if x.val = 0 ∨ y.val = 0 then 0 else
    match (log x.val + log y.val) % 7 with
    | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 3 | 4 => 6 | 5 => 7 | _ => 5

set_option maxHeartbeats 800000 in
@[expose] def ring : CommRingModel (Fin 8) where
  zero := 0
  one := 1
  add := add
  mul := mul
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

@[expose] def basis : DualBasisBridge (Fin 8) 3 where
  C := ring
  char2 := by decide
  tr := fun x => decide (x.val % 2 = 1)
  tr_zero := rfl
  tr_add := by decide
  primal := fun i => if i.val = 0 then 1 else if i.val = 1 then 2 else 4
  dual := fun i => if i.val = 0 then 1 else if i.val = 1 then 4 else 2
  biorth := by decide

@[expose] def field : FiniteChar2FieldModel (Fin 8) where
  dim := 3
  basis := basis
  spans := by decide
  elems := [0, 1, 2, 3, 4, 5, 6, 7]
  nodup := by decide
  cover := by decide
  domain := by decide
  tr_sq := by decide
  c1 := 1
  tr_c1 := rfl

/-- The trace is the absolute Frobenius sum on all eight elements. -/
theorem trace_formula : ∀ x : Fin 8, ring.ofBool (basis.tr x) =
    add x (add (mul x x) (mul (mul x x) (mul x x))) := by decide

theorem hilbert90_witness :
    (artinSchreierImage field).length = 4 ∧ (traceKernel field).length = 4 ∧
    (∀ z, basis.tr z = false ↔ ∃ t, add (mul t t) t = z) ∧
    (∃ k, traceBits basis 6 k = true) :=
  ⟨by decide, by decide, char2_trace_zero_iff_artin_schreier field,
   dualBasis_nonzero_coordinate basis field.spans 6 (by decide)⟩

end GF8

/-! ### Counting independent challenges -/

private theorem grid_length {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → γ) :
    (xs.flatMap fun x => ys.map (f x)).length = xs.length * ys.length := by
  induction xs with
  | nil => exact (Nat.zero_mul _).symm
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
        Nat.succ_mul, Nat.add_comm]

private theorem grid_nodup {α β γ : Type} {xs : List α} {ys : List β}
    (dx : xs.Nodup) (dy : ys.Nodup) (f : α → β → γ)
    (inj : ∀ x ∈ xs, ∀ y ∈ ys, ∀ u ∈ xs, ∀ v ∈ ys, f x y = f u v → x = u ∧ y = v) :
    (xs.flatMap fun x => ys.map (f x)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hx, dt⟩ := List.nodup_cons.mp dx
    rw [List.flatMap_cons, List.nodup_append]
    have here : x ∈ x :: xs := List.mem_cons_self
    refine ⟨nodup_map_on dy _ ?_, ih dt ?_, ?_⟩
    · exact fun y hy v hv e => (inj x here y hy x here v hv e).2
    · exact fun a ha y hy b hb => inj a (.tail _ ha) y hy b (.tail _ hb)
    · intro a ha b hb e
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp hb
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact hx ((inj x here y hy u (.tail _ hu) v hv e).1.symm ▸ hu)

/-- Cartesian power in draw order. Each entry is a complete challenge vector. -/
@[expose] def challengeSpace {α : Type} (S : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [emptyFinVec]
  | n+1 => S.flatMap fun x => (challengeSpace S n).map (consFin x)

theorem challengeSpace_length {α : Type} (S : List α) (n : Nat) :
    (challengeSpace S n).length = S.length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [challengeSpace, grid_length, ih, Nat.pow_succ, Nat.mul_comm]

theorem challengeSpace_nodup {α : Type} {S : List α} (nd : S.Nodup) (n : Nat) :
    (challengeSpace S n).Nodup := by
  induction n with
  | zero => exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | succ n ih =>
    rw [challengeSpace]
    apply grid_nodup nd ih consFin
    intro x hx t ht y hy u hu eq
    exact ⟨congrArg headFin eq, congrArg tailFin eq⟩

theorem mem_challengeSpace {α : Type} (S : List α) {n : Nat} (r : Fin n → α) :
    r ∈ challengeSpace S n ↔ ∀ i, r i ∈ S := by
  induction n with
  | zero =>
    constructor
    · exact fun _ i => Fin.elim0 i
    · intro h
      exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [challengeSpace, List.mem_flatMap]
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
      rintro ⟨i, hi⟩
      cases i with
      | zero => exact hx
      | succ j => exact (ih t).mp ht ⟨j, Nat.lt_of_succ_lt_succ hi⟩
    · intro h
      exact ⟨headFin r, h ⟨0, Nat.zero_lt_succ n⟩, List.mem_map.mpr
        ⟨tailFin r, (ih _).mpr (fun j => h j.succ), consFin_eta r⟩⟩

/-- For each accepting vector, varying its pivot over S gives |S| distinct vectors.
Uniqueness on each line through the pivot makes these sets disjoint. -/
private theorem count_by_pivot {α : Type} {n : Nat} (S : List α) (nd : S.Nodup)
    (p : (Fin n → α) → Bool) (k : Fin n)
    (unique : ∀ r s, p r = true → p s = true → (∀ j, j ≠ k → r j = s j) → r k = s k) :
    ((challengeSpace S n).filter p).length ≤ S.length ^ (n - 1) := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ n =>
    cases S with
    | nil => exact Nat.zero_le _
    | cons x xs =>
      let S := x :: xs
      let good := (challengeSpace S (n + 1)).filter p
      let vary := fun (r : Fin (n + 1) → α) a => setFin r k a
      have d : (good.flatMap fun r => S.map (vary r)).Nodup := by
        apply grid_nodup ((challengeSpace_nodup nd _).sublist List.filter_sublist) nd (fun r => setFin r k)
        intro r hr a ha s hs b hb e
        have rest : ∀ j, j ≠ k → r j = s j := by
          intro j hj
          have ej := congrFun e j
          rwa [setFin_ne _ _ hj, setFin_ne _ _ hj] at ej
        have pivot := unique r s (List.mem_filter.mp hr).2 (List.mem_filter.mp hs).2 rest
        constructor
        · funext j
          exact if h : j = k then by rw [h, pivot] else rest j h
        · have ek := congrFun e k
          rwa [setFin_self, setFin_self] at ek
      have sub : (good.flatMap fun r => S.map (vary r)) ⊆ challengeSpace S (n + 1) := by
        intro v hv
        obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hv
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
        apply (mem_challengeSpace _ _).mpr
        intro j
        unfold vary setFin
        split
        · exact ha
        · exact (mem_challengeSpace _ r).mp (List.mem_filter.mp hr).1 j
      have bound := subset_length d sub
      rw [grid_length, challengeSpace_length, Nat.pow_succ] at bound
      exact Nat.le_of_mul_le_mul_right bound (Nat.zero_lt_succ _)

private theorem finSum_cancel_at {F : Type} (C : CommRingModel F) {n : Nat}
    (k : Fin n) (f g : Fin n → F) (agree : ∀ i, i ≠ k → f i = g i)
    (eq : finSum C f = finSum C g) : f k = g k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rw [finSum, finSum] at eq
    rcases k with ⟨i, hi⟩
    cases i with
    | zero =>
      have t : tailFin f = tailFin g := by
        funext j
        exact agree j.succ (fun h => Nat.succ_ne_zero _ (congrArg Fin.val h))
      rw [t] at eq
      exact add_cancel_right C _ _ _ eq
    | succ i =>
      have hh : headFin f = headFin g :=
        agree ⟨0, Nat.zero_lt_succ n⟩ (fun h => Nat.succ_ne_zero i (congrArg Fin.val h.symm))
      rw [hh, C.add_comm (headFin g), C.add_comm (headFin g)] at eq
      apply ih ⟨i, Nat.lt_of_succ_lt_succ hi⟩ (tailFin f) (tailFin g) _ (add_cancel_right C _ _ _ eq)
      intro j ne
      exact agree j.succ (fun h => ne (Fin.ext (Nat.succ.inj (congrArg Fin.val h))))

private theorem xor_is_sum {n : Nat} (v : Fin n → Bool) :
    finXor v = finSum gf2RingModel v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finXor, finSum, ih]; rfl

/-- A single uniform bit-vector test accepts exactly half the draws. -/
theorem bit_batch_exact_half {n : Nat} (v : Fin n → Bool) (k : Fin n) (hk : v k = true) :
    ((challengeSpace [false, true] n).filter (fun r => !linearBitEval r v)).length =
      2 ^ (n - 1) := by
  let flip := fun r : Fin n → Bool => setFin r k (!r k)
  have closed : ∀ r ∈ challengeSpace [false, true] n, flip r ∈ challengeSpace [false, true] n := by
    intro r hr
    apply (mem_challengeSpace _ _).mpr
    intro i
    cases flip r i <;> decide
  have inv : ∀ r, flip (flip r) = r := by
    intro r
    funext i
    by_cases e : i = k
    · subst i
      simp only [flip, setFin_self, Bool.not_not]
    · exact (setFin_ne (flip r) _ e).trans (setFin_ne r _ e)
  have swap : ∀ r, linearBitEval (flip r) v = !linearBitEval r v := by
    intro r
    have ne : linearBitEval (flip r) v ≠ linearBitEval r v := by
      intro h
      rw [linearBitEval, linearBitEval, xor_is_sum, xor_is_sum] at h
      have diff := finSum_cancel_at gf2RingModel k _ _ (by
        intro j ej
        rw [show flip r j = r j from setFin_ne _ _ ej]) h
      simp only [flip, setFin_self, hk, Bool.and_true] at diff
      cases e : r k <;> rw [e] at diff <;> contradiction
    revert ne
    cases linearBitEval (flip r) v <;> cases linearBitEval r v <;> decide
  have count := half_of_flip _ (challengeSpace_nodup (by decide : [false, true].Nodup) n)
    (fun r => linearBitEval r v) flip closed inv swap
  rw [challengeSpace_length] at count
  cases n with
  | zero => exact Fin.elim0 k
  | succ n =>
    rw [Nat.pow_succ'] at count
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) count

section Batching

variable {F : Type} [DecidableEq F] (K : FiniteChar2FieldModel F)

/-- Linear and squared challenge weights share this pivot argument. -/
private theorem batch_pivot {n : Nat} (w : F → F) (inj : ∀ a b, w a = w b → a = b)
    (e : Fin n → F) (k : Fin n) (hk : e k ≠ K.basis.C.zero) (r s : Fin n → F)
    (rest : ∀ j, j ≠ k → r j = s j)
    (eq : vecDot K.basis.C (fun j => w (r j)) e = vecDot K.basis.C (fun j => w (s j)) e) :
    r k = s k := by
  unfold vecDot at eq
  have pivot := finSum_cancel_at K.basis.C k _ _ (by intro j hj; simp only [rest j hj]) eq
  exact inj _ _ (cancel_nonzero K _ _ _ hk pivot)

/-- Weighted trace bits, with challenges drawn independently from an arbitrary
duplicate-free subset S. At most |S|^(m−1) of |S|^m vectors pass. -/
theorem frigo_shelat_bitpack_soundness (S : List F) (nd : S.Nodup)
    (Δ : F) (bad : Δ ≠ K.basis.C.zero) :
    ((challengeSpace S K.dim).filter (fun r =>
      decide (vecDot K.basis.C r (K.basis.C.ofBoolVec (traceBits K.basis Δ)) = K.basis.C.zero))).length ≤
      S.length ^ (K.dim - 1) := by
  obtain ⟨k, hk⟩ := dualBasis_nonzero_coordinate K.basis K.spans Δ bad
  have nz : K.basis.C.ofBoolVec (traceBits K.basis Δ) k ≠ K.basis.C.zero := by
    change (if traceBits K.basis Δ k then K.basis.C.one else K.basis.C.zero) ≠ K.basis.C.zero
    simp only [hk, ↓reduceIte]
    intro eq
    have h := K.basis.C.one_mul Δ
    rw [eq, K.basis.C.zero_mul] at h
    exact bad h.symm
  apply count_by_pivot S nd _ k
  intro r s hr hs rest
  exact batch_pivot K id (fun a b e => e) _ k nz r s rest
    ((of_decide_eq_true hr).trans (of_decide_eq_true hs).symm)

end Batching

/-! ### Frigo–Shelat, equation (5) and Figure 1 -/

section Packing

variable {F : Type} [DecidableEq F] (K : FiniteChar2FieldModel F)

/-- Right hand side of (3), with bits extracted from the committed words. -/
@[expose] def unpackedEvaluation {M : Nat} (R : Fin M → Fin K.dim → F) (X : Fin M → F) : F :=
  finSum K.basis.C fun i => finSum K.basis.C fun j => if traceBits K.basis (X i) j then R i j else K.basis.C.zero

/-- The true Z values in (5). Only the packed words enter the linear relation. -/
@[expose] def packedClaims {M : Nat} (R : Fin M → Fin K.dim → F) (X : Fin M → F)
    (Y : F) (k : Fin K.dim) : F :=
  K.basis.C.add (finSum K.basis.C fun i => K.basis.C.mul (X i) (dualMask K.basis fun j => traceBits K.basis (R i j) k))
    (if traceBits K.basis Y k then K.c1 else K.basis.C.zero)

/-- Lemma 3.3 applied to every coordinate, including the public target bit. -/
theorem packedClaims_trace {M : Nat} (R : Fin M → Fin K.dim → F) (X : Fin M → F)
    (Y : F) (k : Fin K.dim) :
    K.basis.tr (packedClaims K R X Y k) =
      traceBits K.basis (K.basis.C.add (unpackedEvaluation K R X) Y) k := by
  have target : K.basis.tr (if traceBits K.basis Y k then K.c1 else K.basis.C.zero) = traceBits K.basis Y k := by
    cases traceBits K.basis Y k
    · exact K.basis.tr_zero
    · exact K.tr_c1
  rw [packedClaims, K.basis.tr_add, target, tr_finSum K.basis]
  conv => rhs; unfold traceBits; rw [K.basis.C.right_distrib, K.basis.tr_add, unpackedEvaluation,
    finSum_mul, tr_finSum K.basis]
  apply congrArg (fun t => xor t (traceBits K.basis Y k))
  apply congrArg finXor
  funext i
  have lin := dualBasis_linear_trace_exact K.basis (fun j => traceBits K.basis (R i j) k) (traceBits K.basis (X i))
  rw [K.spans] at lin
  rw [lin, linearBitEval, finSum_mul, tr_finSum K.basis]
  apply congrArg finXor
  funext j
  cases traceBits K.basis (X i) j with
  | false => rw [Bool.and_false]; exact (congrArg K.basis.tr (K.basis.C.zero_mul _ ) |>.trans K.basis.tr_zero).symm
  | true => rw [Bool.and_true]; rfl

theorem false_packing_has_trace_one {M : Nat} (R : Fin M → Fin K.dim → F)
    (X : Fin M → F) (Y : F) (bad : Y ≠ unpackedEvaluation K R X) :
    ∃ k, K.basis.tr (packedClaims K R X Y k) = true := by
  have nz : K.basis.C.add (unpackedEvaluation K R X) Y ≠ K.basis.C.zero :=
    fun h => bad ((add_eq_zero_iff K.basis.C K.basis.char2 _ _).mp h).symm
  obtain ⟨k, hk⟩ := dualBasis_nonzero_coordinate K.basis K.spans _ nz
  exact ⟨k, (packedClaims_trace K R X Y k).trans hk⟩

/-- Figure 1, steps 2 and 4, moving the two sides of the linear check to the left. -/
@[expose] def bitpackAccept {n : Nat} (Z sent γ : Fin n → F) : Bool :=
  decide ((∀ i, K.basis.tr (sent i) = false) ∧
    vecDot K.basis.C γ (fun i => K.basis.C.add (sent i) (Z i)) = K.basis.C.zero)

/-- Theorem 3.4 with the prover's actual, possibly dishonest message fixed before γ.
The dot product here uses field discrepancies, not just their traces. -/
theorem frigo_shelat_figure1_soundness {M : Nat} (R : Fin M → Fin K.dim → F)
    (X : Fin M → F) (Y : F) (bad : Y ≠ unpackedEvaluation K R X)
    (sent : Fin K.dim → F) (S : List F) (nd : S.Nodup) :
    ((challengeSpace S K.dim).filter (bitpackAccept K (packedClaims K R X Y) sent)).length ≤
      S.length ^ (K.dim - 1) := by
  obtain ⟨k, hk⟩ := false_packing_has_trace_one K R X Y bad
  apply count_by_pivot S nd _ k
  intro r s hr hs rest
  obtain ⟨ht, er⟩ := of_decide_eq_true hr
  have es := (of_decide_eq_true hs).2
  have nz : K.basis.C.add (sent k) (packedClaims K R X Y k) ≠ K.basis.C.zero := by
    intro e
    have h := congrArg K.basis.tr e
    rw [K.basis.tr_add, ht, hk, K.basis.tr_zero] at h
    contradiction
  exact batch_pivot K id (fun _ _ h => h) (fun i => K.basis.C.add (sent i) (packedClaims K R X Y i))
    k nz r s rest (er.trans es.symm)

end Packing

/-! ### Frigo–Shelat, Figure 2 with separate linear checks -/

section Blinded

variable {F : Type} [DecidableEq F] (K : FiniteChar2FieldModel F)

@[expose] def squareWeights {n : Nat} (δ : Fin n → F) : Fin n → F :=
  fun j => K.basis.C.mul (δ j) (δ j)

private theorem square_dot {n : Nat} (δ t : Fin n → F) :
    K.basis.C.mul (vecDot K.basis.C δ t) (vecDot K.basis.C δ t) =
      vecDot K.basis.C (squareWeights K δ) (squareWeights K t) := by
  induction n with
  | zero => exact K.basis.C.zero_mul _
  | succ n ih =>
    change K.basis.C.mul (K.basis.C.add (K.basis.C.mul (headFin δ) (headFin t)) (vecDot K.basis.C (tailFin δ) (tailFin t)))
      (K.basis.C.add (K.basis.C.mul (headFin δ) (headFin t)) (vecDot K.basis.C (tailFin δ) (tailFin t))) = _
    rw [char2_frobenius_add K.basis.C K.basis.char2, ih, K.basis.C.mul_four_interchange]
    rfl

/-- The challenge-dependent response A is checked separately. Equation (9)
uses the linear term t and the trace-checked message U in addition to Z.
Writing the implicit first pad explicitly also allows arbitrary fixed pads. -/
@[expose] def blindedAccept {n : Nat} (Z U t : Fin n → F) (r b : F)
    (δ : Fin n → F) (A : F) : Bool :=
  decide ((∀ i, K.basis.tr (U i) = false) ∧ A = K.basis.C.add r (vecDot K.basis.C δ t) ∧
    K.basis.C.add (K.basis.C.mul A A) (K.basis.C.add b (vecDot K.basis.C (squareWeights K δ)
      (fun j => K.basis.C.add (K.basis.C.add (U j) (Z j)) (t j)))) = K.basis.C.zero)

@[expose] def blindedErrors {n : Nat} (Z U t : Fin n → F) (j : Fin n) : F :=
  K.basis.C.add (K.basis.C.add (U j) (Z j)) (hilbert90Mask K.basis.C (t j))

/-- Substituting (8) into (9) leaves a fixed affine target r² + b. -/
theorem blindedAccept_batch {n : Nat} (Z U t : Fin n → F) (r b : F)
    (δ : Fin n → F) (A : F) (accept : blindedAccept K Z U t r b δ A = true) :
    vecDot K.basis.C (squareWeights K δ) (blindedErrors K Z U t) = K.basis.C.add (K.basis.C.mul r r) b := by
  obtain ⟨ht, e8, e9⟩ := of_decide_eq_true accept
  rw [e8, char2_frobenius_add K.basis.C K.basis.char2, square_dot K, K.basis.C.add_four_interchange] at e9
  have result := ((add_eq_zero_iff K.basis.C K.basis.char2 _ _).mp e9).symm
  rw [← result]
  unfold vecDot
  rw [← finSum_add]
  apply congrArg (finSum K.basis.C)
  funext j
  rw [← K.basis.C.left_distrib]
  dsimp only [blindedErrors, hilbert90Mask, squareWeights]
  rw [← K.basis.C.add_assoc, K.basis.C.add_comm (K.basis.C.add (U j) (Z j)) (K.basis.C.mul (t j) (t j)),
    K.basis.C.add_assoc]

private theorem blinded_nonzero {n : Nat} (Z U t : Fin n → F) (k : Fin n)
    (bad : K.basis.tr (Z k) = true) (ht : K.basis.tr (U k) = false) :
    blindedErrors K Z U t k ≠ K.basis.C.zero := by
  intro h
  have ht' := congrArg K.basis.tr h
  rw [blindedErrors, K.basis.tr_add, K.basis.tr_add, ht, bad, artinSchreier_trace_zero,
    K.basis.tr_zero] at ht'
  contradiction

/-- Fix the commitment, claim and trace messages before the challenge. Even
two different strategies for A cannot make two distinct pivot values pass. -/
theorem frigo_shelat_blinded_hilbert90_soundness {n : Nat} (Z U t : Fin n → F) (r b : F)
    (k : Fin n) (bad : K.basis.tr (Z k) = true)
    (δ δ' : Fin n → F) (rest : ∀ j, j ≠ k → δ j = δ' j) (A A' : F)
    (ha : blindedAccept K Z U t r b δ A = true)
    (ha' : blindedAccept K Z U t r b δ' A' = true) : δ k = δ' k := by
  have nz := blinded_nonzero K Z U t k bad ((of_decide_eq_true ha).1 k)
  exact batch_pivot K (fun x => K.basis.C.mul x x) (square_injective K) _ k nz δ δ' rest
    ((blindedAccept_batch K Z U t r b δ A ha).trans
      (blindedAccept_batch K Z U t r b δ' A' ha').symm)

/-- Theorem 4.3 for arbitrary response functions on all independent field draws. -/
theorem frigo_shelat_figure2_soundness {M : Nat} (R : Fin M → Fin K.dim → F)
    (X : Fin M → F) (Y : F) (bad : Y ≠ unpackedEvaluation K R X)
    (U t : Fin K.dim → F) (r b : F) (answer : (Fin K.dim → F) → F) :
    ((challengeSpace K.elems K.dim).filter (fun δ =>
      blindedAccept K (packedClaims K R X Y) U t r b δ (answer δ))).length ≤
        K.elems.length ^ (K.dim - 1) := by
  obtain ⟨k, hk⟩ := false_packing_has_trace_one K R X Y bad
  apply count_by_pivot K.elems K.nodup _ k
  intro δ δ' ha ha' rest
  exact frigo_shelat_blinded_hilbert90_soundness K _ U t r b k hk δ δ' rest _ _ ha ha'

end Blinded

section TraceCounts

variable {F : Type} [DecidableEq F] (K : FiniteChar2FieldModel F)

/-- Explicit conversion of cardinalities to powers of two using the two inverses. -/
theorem binary_field_card : K.elems.length = 2 ^ K.dim := by
  let words := challengeSpace [false, true] K.dim
  have roundtrip : ∀ v, traceBits K.basis (packBits K.basis v) = v :=
    fun v => funext (dualBasis_bit_pluck_exact K.basis v)
  have enc := nodup_map_on (challengeSpace_nodup (by decide : [false, true].Nodup) K.dim)
    (packBits K.basis) (fun x hx y hy e => (roundtrip x).symm.trans
      ((congrArg (traceBits K.basis) e).trans (roundtrip y)))
  have dec := nodup_map_on K.nodup (traceBits K.basis) (fun x hx y hy e =>
    (K.spans x).symm.trans ((congrArg (packBits K.basis) e).trans (K.spans y)))
  have bits : K.elems.map (traceBits K.basis) ⊆ words := by
    intro v hv
    apply (mem_challengeSpace _ _).mpr
    intro i
    cases v i <;> decide
  have lower := subset_length enc (ys := K.elems) (fun {x} _ => K.cover x)
  have upper := subset_length dec bits
  unfold words at upper
  rw [List.length_map, challengeSpace_length] at upper lower
  exact Nat.le_antisymm upper lower

/-- Independent repeats use a fresh entire bit vector each time. -/
theorem frigo_shelat_repeated_bits (Δ : F) (bad : Δ ≠ K.basis.C.zero) (repeats : Nat) :
    let draws := challengeSpace [false, true] K.dim
    let good := draws.filter fun r => !linearBitEval r (traceBits K.basis Δ)
    (challengeSpace good repeats).length * 2 ^ repeats = (challengeSpace draws repeats).length := by
  obtain ⟨k, hk⟩ := dualBasis_nonzero_coordinate K.basis K.spans _ bad
  have half := bit_batch_exact_half _ k hk
  have dim : (K.dim - 1).succ = K.dim := Nat.sub_add_cancel (Nat.le_trans (Nat.succ_le_succ
    (Nat.zero_le k.val)) k.isLt)
  intro draws good
  rw [challengeSpace_length, challengeSpace_length, ← Nat.mul_pow]
  apply congrArg (fun a : Nat => a ^ repeats)
  unfold good draws
  rw [half, ← Nat.pow_succ, dim, challengeSpace_length]
  rfl

/-- The trace of the pivot contribution is linear in δ. This identity alone
gives a bit test. The full field equation supplies the sharper bound above. -/
theorem trace_squared_challenge (z : F) : ∃ root : F,
    K.basis.C.mul root root = z ∧ ∀ δ rest,
    K.basis.tr (K.basis.C.add (K.basis.C.mul (K.basis.C.mul δ δ) z) rest) =
      xor (K.basis.tr (K.basis.C.mul δ root)) (K.basis.tr rest) := by
  let sq := fun x => K.basis.C.mul x x
  have d := nodup_map_on K.nodup sq (fun x hx y hy => square_injective K x y)
  have sub : K.elems.map sq ⊆ K.elems := fun {x} _ => K.cover x
  obtain ⟨root, hm, e⟩ := List.mem_map.mp (full_subset d sub (List.length_map sq) (K.cover z))
  refine ⟨root, e, ?_⟩
  intro δ rest
  rw [K.basis.tr_add, ← e]
  unfold sq
  rw [K.basis.C.mul_four_interchange, K.tr_sq]

end TraceCounts

/-- A false trace claim with a deliberately inconsistent mask commitment.
Only δ = 1 passes, and a false opening fails even at that challenge. -/
theorem GF8.blinded_witness :
    let Z : Fin 1 → Fin 8 := fun _ => 1
    let U : Fin 1 → Fin 8 := fun _ => 0
    let t : Fin 1 → Fin 8 := fun _ => 1
    GF8.basis.tr (Z 0) = true ∧ GF8.mul 1 1 ≠ 0 ∧
    (GF8.field.elems.filter fun d =>
      blindedAccept GF8.field Z U t 1 0 (fun _ => d) (GF8.add 1 d)) = [1] ∧
    blindedAccept GF8.field Z U t 1 0 (fun _ => 1) 1 = false := by
  decide

/-! ## 4. Commitment-Free `K^-` Negative Coterm Pullback (`coterm_pullback_chain_exact`) -/

/-- Finite dense/sparse linear operator `W : R^n → R^m` represented by entry map `Fin m → Fin n → R`. -/
abbrev LinOp (R : Type) (m n : Nat) := Fin m → Fin n → R

/-- Standard bilinear inner product `⟨u, v⟩ = ∑_i u_i * v_i` over any `CommRingModel R`. -/
@[expose] def innerVec {R : Type} (C : CommRingModel R) {n : Nat} (u v : Fin n → R) : R :=
  finSum C (fun i => C.mul (u i) (v i))

/-- Forward linear evaluation `(W x)_i = ∑_j W_{i,j} x_j`. -/
@[expose] def applyLin {R : Type} (C : CommRingModel R) {m n : Nat}
    (W : LinOp R m n) (x : Fin n → R) : Fin m → R :=
  fun i => finSum C (fun j => C.mul (W i j) (x j))

/-- Negative coterm transpose pullback `(W^T α)_j = ∑_i W_{i,j} α_i` (`K^-` demand propagation). -/
@[expose] def pullCoterm {R : Type} (C : CommRingModel R) {m n : Nat}
    (W : LinOp R m n) (α : Fin m → R) : Fin n → R :=
  fun j => finSum C (fun i => C.mul (W i j) (α i))

/-- **Single-Layer Adjoint Coterm Identity (`inner_applyLin_eq_pullCoterm`):**
`⟨α, W x⟩ = ⟨W^T α, x⟩` over any commutative ring `R`. -/
theorem inner_applyLin_eq_pullCoterm {R : Type} (C : CommRingModel R) {m n : Nat}
    (W : LinOp R m n) (α : Fin m → R) (x : Fin n → R) :
    innerVec C α (applyLin C W x) = innerVec C (pullCoterm C W α) x := by
  unfold innerVec applyLin pullCoterm
  have hL :
      (fun i => C.mul (α i) (finSum C (fun j => C.mul (W i j) (x j)))) =
      (fun i => finSum C (fun j => C.mul (α i) (C.mul (W i j) (x j)))) := by
    funext i; exact mul_finSum C (α i) _
  rw [hL, finSum_swap C]
  congr 1
  funext j
  rw [finSum_mul C (x j)]
  congr 1
  funext i
  rw [← C.mul_assoc, C.mul_comm (α i) (W i j)]

/-- Dimension-indexed chain of `k` linear layers `[W_1, ..., W_k]` mapping `R^n → R^m`. -/
inductive LinChain (R : Type) : Nat → Nat → Type where
  | nil  {n : Nat} : LinChain R n n
  | cons {m k n : Nat} (W : LinOp R m k) (rest : LinChain R k n) : LinChain R m n

/-- Forward evaluation of a `k`-layer linear chain `W_1 (W_2 (... (W_k x)))`. -/
@[expose] def applyLinChain {R : Type} (C : CommRingModel R) :
    {m n : Nat} → LinChain R m n → (Fin n → R) → (Fin m → R)
  | _, _, .nil, x => x
  | _, _, .cons W rest, x => applyLin C W (applyLinChain C rest x)

/-- Backward `K^-` coterm pullback `W_k^T (... (W_2^T (W_1^T α)))` with zero intermediate materialization. -/
@[expose] def pullCotermChain {R : Type} (C : CommRingModel R) :
    {m n : Nat} → LinChain R m n → (Fin m → R) → (Fin n → R)
  | _, _, .nil, α => α
  | _, _, .cons W rest, α => pullCotermChain C rest (pullCoterm C W α)

/-- Number of committed trace cells materialized per layer under `SysDPolarity` (`0` for `.neg`). -/
@[expose] def polarityCommitCells : SysDPolarity → Nat
  | .pos    => 1
  | .neg    => 0
  | .need   => 1
  | .coneed => 0

/-- Total intermediate committed trace cells along a `LinChain` evaluated at polarity `pol`. -/
@[expose] def LinChain.committedCells {R : Type} (pol : SysDPolarity) :
    {m n : Nat} → LinChain R m n → Nat
  | _, _, .nil => 0
  | _, _, .cons _ rest => polarityCommitCells pol + rest.committedCells pol

/-- **`k`-Layer Commitment-Free Coterm Pullback (`coterm_pullback_chain_exact`):**
Pulling demand `α` backward across an arbitrary `k`-layer linear chain `[W_1, ..., W_k]` yields the
exact same inner product as evaluating all `k` layers forward. -/
theorem coterm_pullback_chain_exact {R : Type} (C : CommRingModel R) :
    {m n : Nat} → (chain : LinChain R m n) → (α : Fin m → R) → (x : Fin n → R) →
      innerVec C α (applyLinChain C chain x) = innerVec C (pullCotermChain C chain α) x
  | _, _, .nil, _, _ => rfl
  | _, _, .cons W rest, α, x => by
    simp only [applyLinChain, pullCotermChain]
    rw [inner_applyLin_eq_pullCoterm C W α (applyLinChain C rest x)]
    exact coterm_pullback_chain_exact C rest (pullCoterm C W α) x

/-- Alias `pullCoterm_chain_exact` matching the pullback naming convention. -/
theorem pullCoterm_chain_exact {R : Type} (C : CommRingModel R) {m n : Nat}
    (chain : LinChain R m n) (α : Fin m → R) (x : Fin n → R) :
    innerVec C α (applyLinChain C chain x) = innerVec C (pullCotermChain C chain α) x :=
  coterm_pullback_chain_exact C chain α x

/-- **Zero Intermediate Committed Cells (`coterm_pullback_zero_commits`):**
Evaluating any `k`-layer `LinChain` in negative `K^-` coterm mode (`.neg`) commits `0` intermediate
trace cells across the entire chain. -/
theorem coterm_pullback_zero_commits {R : Type} :
    {m n : Nat} → (chain : LinChain R m n) → chain.committedCells .neg = 0
  | _, _, .nil => rfl
  | _, _, .cons _ rest => by
    simp only [LinChain.committedCells, polarityCommitCells, Nat.zero_add,
      coterm_pullback_zero_commits rest]

/-! ## 5. Heterogeneous `JointBridgeOpening` Cospan Composition (`bridgeCut_cospan_joint_extract`) -/

/-- Shared `{0,1}^m` boundary bit-slice passed across a heterogeneous `bridgeCut` cospan. -/
abbrev SharedBits := List Bool

/-- A presentation object whose witness splits cleanly into `SharedBits × PrivWit s`. -/
structure SharedBoundaryPres where
  Stmt    : Type
  Meaning : Stmt → Prop
  PrivWit : Stmt → Type

/-- Lift a `SharedBoundaryPres` into an `Aurora.Proof.PresSquares.PresObj`. -/
@[expose] def SharedBoundaryPres.toPresObj (P : SharedBoundaryPres) : PresObj where
  Stmt    := P.Stmt
  Meaning := P.Meaning
  Wit     := fun s => SharedBits × P.PrivWit s

/-- Source statement of a `bridgeCut` cospan tying a left (binary) claim and right (algebraic)
claim along one shared `{0,1}^m` boundary slice whose left and right projections agree. -/
structure BridgeCospanStmt (LStmt RStmt : Type)
    (bitsL : LStmt → SharedBits) (bitsR : RStmt → SharedBits) where
  boundaryBits : SharedBits
  leftStmt     : LStmt
  rightStmt    : RStmt
  left_align   : bitsL leftStmt = boundaryBits
  right_align  : bitsR rightStmt = boundaryBits

/-- Joint extracted witness for a `bridgeCut` cospan: carries both branch-extracted shared
bit-slices, both regime-private witnesses, and explicit proofs that BOTH `leftShared` and
`rightShared` equal `s.boundaryBits` and agree with each other (`branches_agree`). -/
structure BridgeCospanWit (P_bin P_alg : SharedBoundaryPres)
    (bitsL : P_bin.Stmt → SharedBits) (bitsR : P_alg.Stmt → SharedBits)
    (s : BridgeCospanStmt P_bin.Stmt P_alg.Stmt bitsL bitsR) where
  leftShared      : SharedBits
  rightShared     : SharedBits
  leftPriv        : P_bin.PrivWit s.leftStmt
  rightPriv       : P_alg.PrivWit s.rightStmt
  left_shared_eq  : leftShared = s.boundaryBits
  right_shared_eq : rightShared = s.boundaryBits
  branches_agree  : leftShared = rightShared

/-- Canonical shared boundary bit-slice accessor (`leftShared`, proven equal to `rightShared`). -/
@[expose] def BridgeCospanWit.shared {P_bin P_alg : SharedBoundaryPres}
    {bitsL : P_bin.Stmt → SharedBits} {bitsR : P_alg.Stmt → SharedBits}
    {s : BridgeCospanStmt P_bin.Stmt P_alg.Stmt bitsL bitsR}
    (w : BridgeCospanWit P_bin P_alg bitsL bitsR s) : SharedBits :=
  w.leftShared

theorem BridgeCospanWit.shared_eq {P_bin P_alg : SharedBoundaryPres}
    {bitsL : P_bin.Stmt → SharedBits} {bitsR : P_alg.Stmt → SharedBits}
    {s : BridgeCospanStmt P_bin.Stmt P_alg.Stmt bitsL bitsR}
    (w : BridgeCospanWit P_bin P_alg bitsL bitsR s) : w.shared = s.boundaryBits :=
  w.left_shared_eq

/-- Source cospan presentation combining `P_bin` and `P_alg` over `BridgeCospanStmt`. -/
@[expose] def cospanSrcPres (P_bin P_alg : SharedBoundaryPres)
    (bitsL : P_bin.Stmt → SharedBits) (bitsR : P_alg.Stmt → SharedBits) : PresObj where
  Stmt    := BridgeCospanStmt P_bin.Stmt P_alg.Stmt bitsL bitsR
  Meaning := fun s => P_bin.Meaning s.leftStmt ∧ P_alg.Meaning s.rightStmt
  Wit     := BridgeCospanWit P_bin P_alg bitsL bitsR

/-- Common terminal `JointOpening` statement binding both reduced claims to `boundaryBits`. -/
structure JointOpeningStmt (LOut ROut : Type) where
  boundaryBits : SharedBits
  leftOut      : LOut
  rightOut     : ROut

/-- Terminal `JointOpening` presentation object for the `bridgeCut` cospan. -/
@[expose] def jointOpeningPres (Q_bin Q_alg : PresObj) : PresObj where
  Stmt    := JointOpeningStmt Q_bin.Stmt Q_alg.Stmt
  Meaning := fun j => Q_bin.Meaning j.leftOut ∧ Q_alg.Meaning j.rightOut
  Wit     := fun j => Q_bin.Wit j.leftOut × Q_alg.Wit j.rightOut

/-- Computable sequential cospan receiver (`r_L.N + r_R.N` rounds) routing the first `r_L.N` rounds
to `r_L` and the remaining `r_R.N` rounds to `r_R`, emitting one `JointOpeningStmt`. -/
@[expose] def cospanRecv {Coin Msg LIn RIn LOut ROut : Type}
    (bitsL : LIn → SharedBits) (bitsR : RIn → SharedBits)
    (r_L : Recv Coin Msg LIn LOut) (r_R : Recv Coin Msg RIn ROut) :
    Recv Coin Msg (BridgeCospanStmt LIn RIn bitsL bitsR) (JointOpeningStmt LOut ROut) where
  N := r_L.N + r_R.N
  run s tr :=
    match r_L.run s.leftStmt (tr.take r_L.N) with
    | none => none
    | some bL =>
      match r_R.run s.rightStmt (tr.drop r_L.N) with
      | none => none
      | some bR =>
        some { boundaryBits := s.boundaryBits, leftOut := bL, rightOut := bR }

/-- Per-round RBR bad-coin bound of the composed cospan receiver. -/
@[expose] def cospanBadCard (nL : Nat) (badL badR : Nat → Nat) (i : Nat) : Nat :=
  if i < nL then badL i else badR (i - nL)

/-- Total RBR bad-coin sum `∑_{i < N} badCard i`. -/
@[expose] def sumBadCard (bad : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBadCard bad n + bad n

private theorem sumBadCard_cospan_aux (nL : Nat) (badL badR : Nat → Nat) :
    (k : Nat) →
      sumBadCard (cospanBadCard nL badL badR) (nL + k) =
        sumBadCard (cospanBadCard nL badL badR) nL + sumBadCard badR k
  | 0 => by simp [sumBadCard]
  | k + 1 => by
    rw [Nat.add_succ, sumBadCard, sumBadCard, sumBadCard_cospan_aux nL badL badR k]
    unfold cospanBadCard
    have hNotLt : ¬ (nL + k < nL) := by omega
    have hSub : nL + k - nL = k := by omega
    simp only [hNotLt, ↓reduceIte, hSub, Nat.add_assoc]

private theorem sumBadCard_cospan_left (nL : Nat) (badL badR : Nat → Nat) :
    (k : Nat) → k ≤ nL →
      sumBadCard (cospanBadCard nL badL badR) k = sumBadCard badL k
  | 0, _ => rfl
  | k + 1, hk => by
    have hkLe : k ≤ nL := by omega
    have hkLt : k < nL := by omega
    rw [sumBadCard, sumBadCard, sumBadCard_cospan_left nL badL badR k hkLe]
    unfold cospanBadCard
    simp only [hkLt, ↓reduceIte]

/-- **Additive RBR `badCard` Composition Across the Cospan (`cospan_badCard_sum_add`):**
The total RBR soundness budget across all `nL + nR` rounds of `cospanRecv` equals the exact sum
of the left and right RBR budgets (`sumBadCard badL nL + sumBadCard badR nR`). -/
theorem cospan_badCard_sum_add (nL nR : Nat) (badL badR : Nat → Nat) :
    sumBadCard (cospanBadCard nL badL badR) (nL + nR) =
      sumBadCard badL nL + sumBadCard badR nR := by
  rw [sumBadCard_cospan_aux, sumBadCard_cospan_left nL badL badR nL (Nat.le_refl nL)]

/-- Predicate certifying that an `RbrGhost` reduction's extracted `SharedBits` always agrees with
the statement's declared boundary bits (renamed `CospanBoundaryBinding` to avoid colliding with
`TwoStratumReceiver.BoundaryBinding`). -/
@[expose] def CospanBoundaryBinding {Coin Msg : Type} [DecidableEq Coin]
    {P : SharedBoundaryPres} {Q : PresObj} {r : Recv Coin Msg P.Stmt Q.Stmt}
    (stmtBits : P.Stmt → SharedBits) (g : RbrGhost P.toPresObj Q r) : Prop :=
  ∀ (a : P.Stmt) (tr : List (Msg × Coin)) (b : Q.Stmt) (hRun : r.run a tr = some b) (w : Q.Wit b),
    (g.pullWit a tr b hRun w).1 = stmtBits a

private theorem take_append_of_lt {α : Type} (xs ys : List α) (n : Nat) (h : xs.length < n) :
    (xs ++ ys).take n = xs ++ ys.take (n - xs.length) := by
  induction xs generalizing n with
  | nil => simp
  | cons x rest ih =>
    cases n with
    | zero => cases h
    | succ n' =>
      simp only [List.cons_append, List.take_succ_cons, List.length_cons] at h ⊢
      have h' : rest.length < n' := by omega
      have hSub : n' + 1 - (rest.length + 1) = n' - rest.length := by omega
      rw [hSub, ih n' h']

private theorem take_append_of_le {α : Type} (xs ys : List α) (n : Nat) (h : n ≤ xs.length) :
    (xs ++ ys).take n = xs.take n := by
  induction xs generalizing n with
  | nil =>
    have hn : n = 0 := by
      simp at h
      exact h
    subst hn; rfl
  | cons x rest ih =>
    cases n with
    | zero => rfl
    | succ n' =>
      simp only [List.cons_append, List.take_succ_cons, List.length_cons] at h ⊢
      exact congrArg (x :: ·) (ih n' (by omega))

private theorem drop_append_of_le {α : Type} (xs ys : List α) (n : Nat) (h : n ≤ xs.length) :
    (xs ++ ys).drop n = xs.drop n ++ ys := by
  induction xs generalizing n with
  | nil =>
    have hn : n = 0 := by
      simp at h
      exact h
    subst hn; rfl
  | cons x rest ih =>
    cases n with
    | zero => rfl
    | succ n' =>
      simp only [List.cons_append, List.drop_succ_cons, List.length_cons] at h ⊢
      exact ih n' (by omega)

private theorem drop_eq_nil_of_le {α : Type} (xs : List α) (n : Nat) (h : xs.length ≤ n) :
    xs.drop n = [] := by
  induction xs generalizing n with
  | nil => simp
  | cons x rest ih =>
    cases n with
    | zero => simp at h
    | succ n' =>
      simp only [List.drop_succ_cons, List.length_cons] at h ⊢
      exact ih n' (by omega)

private theorem take_eq_self_of_le {α : Type} (xs : List α) (n : Nat) (h : xs.length ≤ n) :
    xs.take n = xs := by
  induction xs generalizing n with
  | nil => simp
  | cons x rest ih =>
    cases n with
    | zero => simp at h
    | succ n' =>
      simp only [List.take_succ_cons, List.length_cons] at h ⊢
      exact congrArg (x :: ·) (ih n' (by omega))

/-- **Heterogeneous `bridgeCut` Cospan `RbrGhost` Composition (`cospanRbrGhost`):**
Given prefix-causal `RbrGhost` reductions `g_L` (binary regime) and `g_R` (algebraic regime)
whose extracted `SharedBits` agree with the statement's boundary bits, constructs a prefix-causal
`RbrGhost` for `cospanRecv bitsL bitsR r_L r_R` into `jointOpeningPres Q_bin Q_alg` with joint
witness extraction and additive RBR `badCard` budget. -/
@[expose] def cospanRbrGhost {Coin Msg : Type} [DecidableEq Coin]
    {P_bin P_alg : SharedBoundaryPres} {Q_bin Q_alg : PresObj}
    {r_L : Recv Coin Msg P_bin.Stmt Q_bin.Stmt}
    {r_R : Recv Coin Msg P_alg.Stmt Q_alg.Stmt}
    (g_L : RbrGhost P_bin.toPresObj Q_bin r_L)
    (g_R : RbrGhost P_alg.toPresObj Q_alg r_R)
    (bitsL : P_bin.Stmt → SharedBits) (bitsR : P_alg.Stmt → SharedBits)
    (hBindL : CospanBoundaryBinding bitsL g_L) (hBindR : CospanBoundaryBinding bitsR g_R) :
    RbrGhost (cospanSrcPres P_bin P_alg bitsL bitsR) (jointOpeningPres Q_bin Q_alg)
      (cospanRecv bitsL bitsR r_L r_R) where
  Live s pref :=
    g_L.Live s.leftStmt (pref.take r_L.N) ∧ g_R.Live s.rightStmt (pref.drop r_L.N)
  badCard := cospanBadCard r_L.N g_L.badCard g_R.badCard
  doomed_init s hNot hLive := by
    rcases hLive with ⟨hL, hR⟩
    simp only [List.take_nil, List.drop_nil] at hL hR
    have hNNL : ¬ ¬ P_bin.Meaning s.leftStmt := fun h => g_L.doomed_init _ h hL
    have hNNR : ¬ ¬ P_alg.Meaning s.rightStmt := fun h => g_R.doomed_init _ h hR
    exact hNNL (fun hPL => hNNR (fun hPR => hNot ⟨hPL, hPR⟩))
  accept_live s tr j hLen hRun hMean := by
    rcases hMean with ⟨hMeanL, hMeanR⟩
    change tr.length = r_L.N + r_R.N at hLen
    unfold cospanRecv at hRun
    dsimp only at hRun
    cases hL : r_L.run s.leftStmt (tr.take r_L.N) with
    | none => rw [hL] at hRun; cases hRun
    | some bL =>
      rw [hL] at hRun
      cases hR : r_R.run s.rightStmt (tr.drop r_L.N) with
      | none => rw [hR] at hRun; cases hRun
      | some bR =>
        rw [hR] at hRun
        injection hRun with hj
        subst hj
        have hLenL : (tr.take r_L.N).length = r_L.N := by
          rw [List.length_take]
          exact Nat.min_eq_left (by omega)
        have hLenR : (tr.drop r_L.N).length = r_R.N := by
          rw [List.length_drop]
          omega
        exact ⟨g_L.accept_live s.leftStmt (tr.take r_L.N) bL hLenL hL hMeanL,
               g_R.accept_live s.rightStmt (tr.drop r_L.N) bR hLenR hR hMeanR⟩
  flip_bound s pref m hLt hDoom L hNodup hFlip := by
    cases L with
    | nil => exact Nat.zero_le _
    | cons c₀ cs =>
      have hFlip0 := hFlip c₀ (.head _)
      by_cases hLeft : pref.length < r_L.N
      · unfold cospanBadCard
        simp only [hLeft, ↓reduceIte]
        have hTakeSelf : pref.take r_L.N = pref :=
          take_eq_self_of_le pref r_L.N (Nat.le_of_lt hLeft)
        have hDropNil : pref.drop r_L.N = [] :=
          drop_eq_nil_of_le pref r_L.N (Nat.le_of_lt hLeft)
        have hDropApp : ∀ c : Coin, (pref ++ [(m, c)]).drop r_L.N = [] := fun c =>
          drop_eq_nil_of_le (pref ++ [(m, c)]) r_L.N (by simp; omega)
        have hTakeApp : ∀ c : Coin, (pref ++ [(m, c)]).take r_L.N = pref ++ [(m, c)] := fun c =>
          take_eq_self_of_le (pref ++ [(m, c)]) r_L.N (by simp; omega)
        have hNNR : ¬ ¬ g_R.Live s.rightStmt [] := by
          intro hNotR
          exact hFlip0 (fun ⟨_, hR⟩ => by
            rw [hDropApp c₀] at hR
            exact hNotR hR)
        have hDoomL : ¬ g_L.Live s.leftStmt pref := by
          intro hLiveL
          exact hNNR (fun hLiveR => hDoom ⟨hTakeSelf.symm ▸ hLiveL, hDropNil.symm ▸ hLiveR⟩)
        refine g_L.flip_bound s.leftStmt pref m hLeft hDoomL (c₀ :: cs) hNodup ?_
        intro c hc hNotL
        exact hFlip c hc (fun ⟨hL, _⟩ => by
          rw [hTakeApp c] at hL
          exact hNotL hL)
      · unfold cospanBadCard
        simp only [hLeft, ↓reduceIte]
        have hGe : r_L.N ≤ pref.length := Nat.le_of_not_lt hLeft
        have hTakeApp : ∀ c : Coin, (pref ++ [(m, c)]).take r_L.N = pref.take r_L.N := fun c =>
          take_append_of_le pref [(m, c)] r_L.N hGe
        have hDropApp : ∀ c : Coin, (pref ++ [(m, c)]).drop r_L.N = pref.drop r_L.N ++ [(m, c)] :=
          fun c => drop_append_of_le pref [(m, c)] r_L.N hGe
        have hNNL : ¬ ¬ g_L.Live s.leftStmt (pref.take r_L.N) := by
          intro hNotL
          exact hFlip0 (fun ⟨hL, _⟩ => by
            rw [hTakeApp c₀] at hL
            exact hNotL hL)
        have hDoomR : ¬ g_R.Live s.rightStmt (pref.drop r_L.N) := by
          intro hLiveR
          exact hNNL (fun hLiveL => hDoom ⟨hLiveL, hLiveR⟩)
        have hDropLen : (pref.drop r_L.N).length = pref.length - r_L.N := List.length_drop
        have hLtR : (pref.drop r_L.N).length < r_R.N := by
          rw [hDropLen]
          change pref.length < r_L.N + r_R.N at hLt
          omega
        have hBnd := g_R.flip_bound s.rightStmt (pref.drop r_L.N) m hLtR hDoomR (c₀ :: cs) hNodup
          (fun c hc hNotR => hFlip c hc (fun ⟨_, hR⟩ => by
            rw [hDropApp c] at hR
            exact hNotR hR))
        rwa [hDropLen] at hBnd
  pullWit s tr j hRun wJoint :=
    match hL : r_L.run s.leftStmt (tr.take r_L.N) with
    | none => by
      unfold cospanRecv at hRun
      dsimp only at hRun
      rw [hL] at hRun
      cases hRun
    | some bL =>
      match hR : r_R.run s.rightStmt (tr.drop r_L.N) with
      | none => by
        unfold cospanRecv at hRun
        dsimp only at hRun
        rw [hL, hR] at hRun
        cases hRun
      | some bR =>
        have hj : j = { boundaryBits := s.boundaryBits, leftOut := bL, rightOut := bR } := by
          unfold cospanRecv at hRun
          dsimp only at hRun
          rw [hL, hR] at hRun
          injection hRun with hEq
          exact hEq.symm
        have hEqL : j.leftOut = bL := congrArg JointOpeningStmt.leftOut hj
        have hEqR : j.rightOut = bR := congrArg JointOpeningStmt.rightOut hj
        let wL : Q_bin.Wit bL := hEqL ▸ wJoint.1
        let wR : Q_alg.Wit bR := hEqR ▸ wJoint.2
        let extL := g_L.pullWit s.leftStmt (tr.take r_L.N) bL hL wL
        let extR := g_R.pullWit s.rightStmt (tr.drop r_L.N) bR hR wR
        have hLeftEq : extL.1 = s.boundaryBits :=
          (hBindL s.leftStmt (tr.take r_L.N) bL hL wL).trans s.left_align
        have hRightEq : extR.1 = s.boundaryBits :=
          (hBindR s.rightStmt (tr.drop r_L.N) bR hR wR).trans s.right_align
        { leftShared      := extL.1
          rightShared     := extR.1
          leftPriv        := extL.2
          rightPriv       := extR.2
          left_shared_eq  := hLeftEq
          right_shared_eq := hRightEq
          branches_agree  := hLeftEq.trans hRightEq.symm }

/-- **Joint Witness Extraction & Additive `badCard` Theorem (`bridgeCut_cospan_joint_extract`):**
Given an accepted `bridgeCut` cospan transcript and joint opening witness, extracts one coherent
`BridgeCospanWit` agreeing on `s.boundaryBits` for **both** the left and right presentations
(`leftShared = s.boundaryBits`, `rightShared = s.boundaryBits`, `leftShared = rightShared`),
while certifying exact additive RBR `badCard` composition. -/
theorem bridgeCut_cospan_joint_extract {Coin Msg : Type} [DecidableEq Coin]
    {P_bin P_alg : SharedBoundaryPres} {Q_bin Q_alg : PresObj}
    {r_L : Recv Coin Msg P_bin.Stmt Q_bin.Stmt}
    {r_R : Recv Coin Msg P_alg.Stmt Q_alg.Stmt}
    (g_L : RbrGhost P_bin.toPresObj Q_bin r_L)
    (g_R : RbrGhost P_alg.toPresObj Q_alg r_R)
    (bitsL : P_bin.Stmt → SharedBits) (bitsR : P_alg.Stmt → SharedBits)
    (hBindL : CospanBoundaryBinding bitsL g_L) (hBindR : CospanBoundaryBinding bitsR g_R)
    (s : BridgeCospanStmt P_bin.Stmt P_alg.Stmt bitsL bitsR) (tr : List (Msg × Coin))
    (j : JointOpeningStmt Q_bin.Stmt Q_alg.Stmt)
    (hRun : (cospanRecv bitsL bitsR r_L r_R).run s tr = some j)
    (wJoint : (jointOpeningPres Q_bin Q_alg).Wit j) :
    let g := cospanRbrGhost g_L g_R bitsL bitsR hBindL hBindR
    let wExt := g.pullWit s tr j hRun wJoint
    wExt.shared = s.boundaryBits ∧
    wExt.leftShared = s.boundaryBits ∧
    wExt.rightShared = s.boundaryBits ∧
    wExt.leftShared = wExt.rightShared ∧
    sumBadCard g.badCard (cospanRecv bitsL bitsR r_L r_R).N =
      sumBadCard g_L.badCard r_L.N + sumBadCard g_R.badCard r_R.N := by
  let g := cospanRbrGhost g_L g_R bitsL bitsR hBindL hBindR
  let wExt := g.pullWit s tr j hRun wJoint
  refine ⟨wExt.shared_eq, wExt.left_shared_eq, wExt.right_shared_eq, wExt.branches_agree, ?_⟩
  dsimp only [g, cospanRbrGhost, cospanRecv]
  exact cospan_badCard_sum_add r_L.N r_R.N g_L.badCard g_R.badCard

/-! ## 6. Closed Non-Schematic Inhabitedness Witnesses (Genuine 1-Round `Fin 4` Challenge Protocol) -/

/-- Concrete binary-regime presentation asserting a 4-bit slice packs cleanly into `GF2_64` via
`gf2_64_dualBasis4`. -/
@[expose] def binBitPackPres : SharedBoundaryPres where
  Stmt    := SharedBits
  Meaning := fun bs => bs.length = 4
  PrivWit := fun _ => GF2_64

/-- Concrete algebraic-regime presentation asserting a 4-bit slice maps cleanly to `rpow` in
`GF2_64` with `evalBitsLE bs < 64`. -/
@[expose] def algBitzPres : SharedBoundaryPres where
  Stmt    := SharedBits
  Meaning := fun bs => evalBitsLE bs < 64
  PrivWit := fun _ => GF2_64

/-- Genuine 1-round (`N := 1`) `Fin 4` challenge receiver on `SharedBits`: prover commits a target
`m : Fin 4`, verifier samples a challenge `c : Fin 4`, emitting `(bs, m, c)`. -/
@[expose] def fin4ChallengeRecv : Recv (Fin 4) (Fin 4) SharedBits (SharedBits × Fin 4 × Fin 4) where
  N := 1
  run bs tr :=
    match tr with
    | [(m, c)] => some (bs, m, c)
    | _        => none

/-- Target presentation for a 1-round `Fin 4` challenge check on a predicate `Pred : SharedBits → Prop`:
target statement `(bs, m, c)` is valid iff either `Pred bs` holds or the prover got lucky (`c = m`). -/
@[expose] def fin4ChallengeTarget (Pred : SharedBits → Prop) : PresObj where
  Stmt    := SharedBits × Fin 4 × Fin 4
  Meaning := fun t => Pred t.1 ∨ t.2.2 = t.2.1
  Wit     := fun _ => GF2_64

private theorem listNodup_singleton_bound {α : Type} [DecidableEq α] (m : α) :
    (L : List α) → ListNodup L → (∀ c ∈ L, c = m) → L.length ≤ 1
  | [], _, _ => Nat.zero_le 1
  | [_], _, _ => Nat.le_refl 1
  | c₁ :: c₂ :: rest, ⟨hNotIn, _⟩, hAll => by
    exfalso
    have h1 : c₁ = m := hAll c₁ (.head _)
    have h2 : c₂ = m := hAll c₂ (.tail _ (.head _))
    rw [h1, ← h2] at hNotIn
    exact hNotIn (.head _)

/-- Constructive 1-round `RbrGhost` (`N = 1`, `badCard 0 = 1`) for any `SharedBits` presentation
with private witness `GF2_64` over `fin4ChallengeRecv`: `flip_bound` is proved non-vacuously by
showing every flipping challenge `c ∈ L` must hit `c = m`, bounding `L.length ≤ 1`. -/
@[expose] def mkFin4ChallengeGhost (Pred : SharedBits → Prop) :
    RbrGhost
      ({ Stmt := SharedBits, Meaning := Pred, PrivWit := fun _ => GF2_64 } : SharedBoundaryPres).toPresObj
      (fin4ChallengeTarget Pred) fin4ChallengeRecv where
  Live bs pref :=
    match pref with
    | []          => Pred bs
    | (m, c) :: _ => Pred bs ∨ c = m
  badCard _ := 1
  doomed_init _ hNot hLive := hNot hLive
  accept_live bs tr out hLen hRun hMean := by
    cases tr with
    | nil => cases hLen
    | cons p rest =>
      cases rest with
      | cons _ _ =>
        change (_ :: _ :: _).length = 1 at hLen
        simp at hLen
      | nil =>
        rcases p with ⟨m, c⟩
        unfold fin4ChallengeRecv at hRun
        dsimp only at hRun
        injection hRun with hOut
        subst hOut
        exact hMean
  flip_bound bs pref m hLt hDoom L hNodup hFlip := by
    cases pref with
    | cons _ _ =>
      change (_ :: _).length < 1 at hLt
      simp at hLt
    | nil =>
      refine listNodup_singleton_bound m L hNodup ?_
      intro c hc
      have hNN := hFlip c hc
      by_cases hEq : c = m
      · exact hEq
      · exfalso
        exact hNN (fun hLive => by
          rcases hLive with hMean | hCm
          · exact hDoom hMean
          · exact hEq hCm)
  pullWit bs _ _ _ priv := (bs, priv)

/-- Genuine 1-round (`N = 1`, `badCard 0 = 1`) `RbrGhost` for `binBitPackPres`. -/
@[expose] def binBitPackFin4Ghost :
    RbrGhost binBitPackPres.toPresObj (fin4ChallengeTarget binBitPackPres.Meaning) fin4ChallengeRecv :=
  mkFin4ChallengeGhost binBitPackPres.Meaning

/-- Genuine 1-round (`N = 1`, `badCard 0 = 1`) `RbrGhost` for `algBitzPres`. -/
@[expose] def algBitzFin4Ghost :
    RbrGhost algBitzPres.toPresObj (fin4ChallengeTarget algBitzPres.Meaning) fin4ChallengeRecv :=
  mkFin4ChallengeGhost algBitzPres.Meaning

/-- Closed concrete witness establishing `CospanBoundaryBinding` on both 1-round `Fin 4` branches. -/
theorem cospanBoundaryBinding_concrete_witness :
    CospanBoundaryBinding (fun bs => bs) binBitPackFin4Ghost ∧
    CospanBoundaryBinding (fun bs => bs) algBitzFin4Ghost :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- Concrete closed witness establishing `HasOrderAtLeast` (already witnessed on `GF2_64` and `Fin 17`). -/
theorem hasOrderAtLeast_concrete_witness :
    HasOrderAtLeast GF2_64.ringModel ⟨2#64⟩ 64 :=
  gf2_64_bitz_order64_witness

/-- Concrete closed witness composing a 2-layer `LinChain` in `GF2_64` with `0` `.neg` commits. -/
theorem coterm_pullback_gf2_64_witness :
    let W₁ : LinOp GF2_64 2 2 := fun i j => if i = j then GF2_64.one else ⟨2#64⟩
    let W₂ : LinOp GF2_64 2 2 := fun i j => if i = j then ⟨3#64⟩ else GF2_64.zero
    let chain : LinChain GF2_64 2 2 := .cons W₁ (.cons W₂ .nil)
    let α : Fin 2 → GF2_64 := fun i => if i.val = 0 then GF2_64.one else ⟨5#64⟩
    let x : Fin 2 → GF2_64 := fun j => if j.val = 0 then ⟨7#64⟩ else GF2_64.one
    innerVec GF2_64.ringModel α (applyLinChain GF2_64.ringModel chain x) =
      innerVec GF2_64.ringModel (pullCotermChain GF2_64.ringModel chain α) x ∧
    chain.committedCells .neg = 0 :=
  ⟨coterm_pullback_chain_exact GF2_64.ringModel _ _ _,
   coterm_pullback_zero_commits _⟩

/-- Concrete closed `bridgeCut` cospan joint-extraction witness over `SharedBits = [true, false, true, false]`
composing two genuine 1-round (`N = 1`, `badCard 0 = 1`) `Fin 4` challenge branches into a
2-round cospan (`N = 2`, non-zero additive `sumBadCard = 2`) with verified left & right boundary agreement. -/
theorem bridgeCut_cospan_concrete_witness :
    let bits : SharedBits := [true, false, true, false]
    let mL : Fin 4 := ⟨1, by decide⟩
    let cL : Fin 4 := ⟨2, by decide⟩
    let mR : Fin 4 := ⟨3, by decide⟩
    let cR : Fin 4 := ⟨0, by decide⟩
    let tr : List (Fin 4 × Fin 4) := [(mL, cL), (mR, cR)]
    let s : BridgeCospanStmt SharedBits SharedBits (fun b => b) (fun b => b) :=
      { boundaryBits := bits, leftStmt := bits, rightStmt := bits,
        left_align := rfl, right_align := rfl }
    let j : JointOpeningStmt (SharedBits × Fin 4 × Fin 4) (SharedBits × Fin 4 × Fin 4) :=
      { boundaryBits := bits, leftOut := (bits, mL, cL), rightOut := (bits, mR, cR) }
    let g := cospanRbrGhost binBitPackFin4Ghost algBitzFin4Ghost (fun b => b) (fun b => b)
      cospanBoundaryBinding_concrete_witness.1 cospanBoundaryBinding_concrete_witness.2
    let rCospan := cospanRecv (fun b => b) (fun b => b) fin4ChallengeRecv fin4ChallengeRecv
    let wExt := g.pullWit s tr j rfl (GF2_64.one, bitzExpProd GF2_64.ringModel ⟨2#64⟩ bits)
    wExt.shared = bits ∧
    wExt.leftShared = bits ∧
    wExt.rightShared = bits ∧
    wExt.leftShared = wExt.rightShared ∧
    rCospan.N = 2 ∧
    sumBadCard g.badCard rCospan.N = 2 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Aurora.Proof.BridgeCut

end
