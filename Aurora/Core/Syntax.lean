module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.BunchedUmem
public import Aurora.Proof.MBP
import Std.Tactic.BVDecide

/-!
# `Aurora.Core.Syntax` — Intrinsically Multi-Sorted, `(Φ ; Δ)`-Graded Polarized Adjoint `L ⇄ K` Normal Form

Mechanizes the unified operational, WCET, and proof-circuit normal form of
`(L_SkewRig[Σ_alg] ⇄ K_μ~μ)` without single-ring monoculture, untyped register maps, or
duplicate IR twins:

1. **Multi-Sorted Types (`AlgSig`, `GF2_64`, `GF2_192`, `stdAlgSig`, `Ty`)**:
   - Native machine words `.word w` (`BitVec w`) using native `BitVec`/`UInt8` bitwise operations
     (`^^^`, `&&&`), `.bool` (`Bool`), `.unit` (`Unit`), `.addr` (`BitVec 64`), and `.cap` (`CapVal`);
   - Parametric algebraic regimes `.alg r` backed by lawful `Aurora.Proof.MBP.CommRingModel` instances
     and canonical word encoders `encodeWords : Carrier r → List UInt64`:
     instantiated in `stdAlgSig` for `GF(2)`, real `GF2_64` (`BitVec 64` polynomial basis mod
     $X^{64} + X^4 + X^3 + X + 1$), real `GF2_192` (`Ext3` over `GF2_64` mod $Z^3 + Z + 1$,
     aliased as `GF2Ext3`), and integers `Int`;
   - Polarized `System D` shifts: $\downarrow^+ A$ (`downPos`, committed trace cell),
     $\uparrow^- r$ (`upNeg`, negative virtual wire / verifier coterm pullback $\alpha \mapsto w \cdot \alpha$
     with `0` committed cells and tracked algebraic degree), $\downarrow_{\text{need}} A$ (`sharedNeed`),
     and co-dependent subtractive half-cuts $A^+ \setminus_\alpha B^-(\hat{\alpha})$ (`coCut`,
     carrying both `posA.denote` and a typed first-order negative demand contract for `negB`).

2. **3-Index Relational Context Splitting (`SplitCtx`) & Physical `.zero`-Grade Erasure**:
   - Bunched contexts `(Φ ; Δ)` separate persistent ambient `Φ` from `SkewRig`-graded `Δ`;
   - `EntryDenote` maps `.zero`-graded bindings physically to `Unit`, and `DeltaVar` requires
     `SubFIP .lin e.grade` (`zero_grade_unreadable`, `linExact_never_unused`, `uniq_split_exclusive`).

3. **Live Fiat-Shamir Transcript, Degree-Faithful `shiftCommit`, & Shared Verifier Algebra**:
   - `shiftCommit` absorbs `tagWord :: UInt64.ofNat pIn :: a.encodeWords v` into `st.transcript`;
   - `squeezeChallenge` derives challenges from `st.sponge st.transcript st.squeezeCursor` and
     absorbs a domain-separated squeeze marker (`shiftCommit_transcript_determines_challenge`);
   - `costStaticCircuit` preserves `Nat.max 1 (exprDegree rhs)` at `.shiftCommit` (`shiftCommit_preserves_rhs_degree`);
   - Exports shared verifier algebra: `BoundaryKind`, straight-line `VOp` + `evalVOp`, `ShellOp`
     with full-width 256-bit `4 × UInt64` binary Merkle sibling-path verification
     (`verifyMerklePath256`, `verifyMerklePath256_binding`), and 3-tier `CostVector3`.
-/

public section

namespace Aurora.Core.Syntax

open Aurora.Core
open Aurora.Proof.MBP

/-! ## 1. Native `BitVec` Bitwise Ops, Real Binary Tower (`GF2_64`, `GF2_192`), & `AlgSig` -/

@[expose] def bvXor {w : Nat} (a b : BitVec w) : BitVec w := a ^^^ b

@[expose] def bvAnd {w : Nat} (a b : BitVec w) : BitVec w := a &&& b

@[expose] def u8And (a b : UInt8) : UInt8 := a &&& b

/-- Structural base-$2^{64}$ limb encoder for arbitrary natural numbers. -/
@[expose] def natToWordsAux : Nat → Nat → List UInt64
  | 0, _ => []
  | fuel + 1, n =>
    if n == 0 then []
    else UInt64.ofNat n :: natToWordsAux fuel (n / 18446744073709551616)

@[expose] def natToWords (n : Nat) : List UInt64 :=
  natToWordsAux (n.log2 + 1) n

/-- Canonical injective limb encoding for arbitrary signed integers `Int`. -/
@[expose] def intToWords (z : Int) : List UInt64 :=
  if 0 ≤ z then
    let limbs := natToWords z.toNat
    0 :: UInt64.ofNat limbs.length :: limbs
  else
    let limbs := natToWords (-z).toNat
    1 :: UInt64.ofNat limbs.length :: limbs

/-- Heterogeneous algebraic regime signature mapping each regime tag `r` to a carrier equipped with
a verified `CommRingModel` dictionary and canonical transcript word encoder `encodeWords`. -/
structure AlgSig where
  Regime       : Type
  decEqRegime  : DecidableEq Regime
  Carrier      : Regime → Type
  ring         : (r : Regime) → CommRingModel (Carrier r)
  decEqCarrier : (r : Regime) → DecidableEq (Carrier r)
  encodeWords  : (r : Regime) → Carrier r → List UInt64

attribute [instance] AlgSig.decEqRegime AlgSig.decEqCarrier

/-- Real 64-bit binary field $\mathbb{F}_{2^{64}} = \mathbb{F}_2[X] / (X^{64} + X^4 + X^3 + X + 1)$
in polynomial basis over native `BitVec 64` with fast computable carryless multiplication. -/
structure GF2_64 where
  val : BitVec 64
  deriving DecidableEq, Repr, Inhabited

namespace GF2_64

/-- Primitive reduction polynomial tail $X^4 + X^3 + X + 1 = \mathtt{0x1b}$. -/
@[expose] def polyRed : BitVec 64 := 0x1b#64

@[expose] def zero : GF2_64 := ⟨0#64⟩
@[expose] def one  : GF2_64 := ⟨1#64⟩

@[expose] def add (a b : GF2_64) : GF2_64 := ⟨a.val ^^^ b.val⟩

/-- Multiply a `BitVec 64` polynomial by $X$ modulo $X^{64} + X^4 + X^3 + X + 1$. -/
@[expose] def mulX (a : BitVec 64) : BitVec 64 :=
  if a.msb then (a <<< 1) ^^^ polyRed else a <<< 1

/-- Computable carryless multiplication loop modulo $X^{64} + X^4 + X^3 + X + 1$. -/
@[expose] def mulAux : Nat → BitVec 64 → BitVec 64 → BitVec 64
  | 0, _, _ => 0#64
  | k + 1, a, b =>
    let rest := mulAux k (a >>> 1) (mulX b)
    if a.getLsbD 0 then b ^^^ rest else rest

@[expose] def mul (a b : GF2_64) : GF2_64 := ⟨mulAux 64 a.val b.val⟩

@[expose] def encodeWords (a : GF2_64) : List UInt64 := [UInt64.ofBitVec a.val]

private theorem mulX_zero : mulX 0#64 = 0#64 := by decide

private theorem mulX_xor (a b : BitVec 64) : mulX (a ^^^ b) = mulX a ^^^ mulX b := by
  unfold mulX polyRed
  bv_decide

private theorem mulAux_zero_right : (k : Nat) → (a : BitVec 64) → mulAux k a 0#64 = 0#64
  | 0, _ => rfl
  | k + 1, a => by
    simp only [mulAux, mulX_zero, mulAux_zero_right k (a >>> 1), BitVec.xor_zero]
    split <;> rfl

private theorem mulAux_zero_left : (k : Nat) → (b : BitVec 64) → mulAux k 0#64 b = 0#64
  | 0, _ => rfl
  | k + 1, b => by
    have hBit : (0#64).getLsbD 0 = false := rfl
    have hShr : (0#64) >>> 1 = 0#64 := rfl
    simp only [mulAux, hBit, hShr, Bool.false_eq_true, ↓reduceIte, mulAux_zero_left k (mulX b)]

private theorem mulAux_xor_right :
    (k : Nat) → (a b c : BitVec 64) →
    mulAux k a (b ^^^ c) = mulAux k a b ^^^ mulAux k a c
  | 0, _, _, _ => by simp [mulAux]
  | k + 1, a, b, c => by
    simp only [mulAux, mulX_xor, mulAux_xor_right k (a >>> 1) (mulX b) (mulX c)]
    cases a.getLsbD 0
    · rfl
    · simp only [↓reduceIte]
      bv_decide

private theorem mulAux_xor_left :
    (k : Nat) → (a₁ a₂ b : BitVec 64) →
    mulAux k (a₁ ^^^ a₂) b = mulAux k a₁ b ^^^ mulAux k a₂ b
  | 0, _, _, _ => by simp [mulAux]
  | k + 1, a₁, a₂, b => by
    have hShr : (a₁ ^^^ a₂) >>> 1 = (a₁ >>> 1) ^^^ (a₂ >>> 1) := by bv_decide
    have hBit : (a₁ ^^^ a₂).getLsbD 0 = xor (a₁.getLsbD 0) (a₂.getLsbD 0) := by
      simp
    simp only [mulAux, hShr, hBit, mulAux_xor_left k (a₁ >>> 1) (a₂ >>> 1) (mulX b)]
    cases a₁.getLsbD 0 <;> cases a₂.getLsbD 0 <;> simp only [xor, Bool.false_eq_true, ↓reduceIte] <;> bv_decide

private theorem mulAux_mulX_right :
    (k : Nat) → (a b : BitVec 64) →
    mulAux k a (mulX b) = mulX (mulAux k a b)
  | 0, _, _ => mulX_zero.symm
  | k + 1, a, b => by
    simp only [mulAux, mulAux_mulX_right k (a >>> 1) (mulX b)]
    cases a.getLsbD 0
    · rfl
    · simp only [↓reduceIte, mulX_xor]

private theorem mulX_one_shift (s : Nat) (hs : s < 63) :
    mulX (1#64 <<< s) = 1#64 <<< (s + 1) := by
  have hMsb : (1#64 <<< s).msb = false := by
    rw [BitVec.msb_eq_getLsbD_last]
    simp only [BitVec.getLsbD_shiftLeft, show (64 - 1 : Nat) = 63 by rfl]
    have hLt : ¬ (63 < s) := by omega
    have hSub : 63 - s ≠ 0 := by omega
    have hZero : (1#64).getLsbD (63 - s) = false := by
      rw [BitVec.getLsbD_one]
      simp [hSub]
    simp [hLt, hZero]
  unfold mulX
  rw [hMsb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft]
  by_cases h0 : i = 0
  · subst h0; simp
  · have h1 : ¬ (i < 1) := by omega
    have hi1 : i - 1 < 64 := by omega
    simp only [h1]
    by_cases hlt : i < s + 1
    · have hlt' : i - 1 < s := by omega
      simp [hlt, hlt']
    · have hlt' : ¬ (i - 1 < s) := by omega
      have hSub : i - 1 - s = i - (s + 1) := by omega
      simp [hi, hi1, hlt, hlt', hSub]

private theorem mulAux_one_shift_getLsbD :
    (k s : Nat) → k + s ≤ 64 → (a : BitVec 64) → (j : Nat) → j < 64 →
    (mulAux k a (1#64 <<< s)).getLsbD j = (decide (s ≤ j ∧ j < s + k) && a.getLsbD (j - s))
  | 0, s, _, _, j, _ => by
    have hF : ¬ (s ≤ j ∧ j < s + 0) := by omega
    simp only [mulAux, BitVec.getLsbD_zero, hF, decide_false, Bool.false_and]
  | 1, s, hks, a, j, hj => by
    simp only [mulAux, BitVec.xor_zero]
    by_cases hjs : j = s
    · subst j
      have hT : s ≤ s ∧ s < s + 1 := by omega
      have hBit1 : (1#64 <<< s).getLsbD s = true := by
        simp [show s < 64 by omega]
      cases h0 : a.getLsbD 0
      · simp [hT]
        simpa [BitVec.getLsbD_eq_getElem] using h0
      · simp [hT, hBit1]
        simpa [BitVec.getLsbD_eq_getElem] using h0
    · have hF : ¬ (s ≤ j ∧ j < s + 1) := by omega
      have hBit0 : (1#64 <<< s).getLsbD j = false := by
        simp only [BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and]
        by_cases hlt : j < s
        · simp [hlt]
        · have hNe : j - s ≠ 0 := by omega
          simp [hlt, BitVec.getLsbD_one, hNe]
      cases h0 : a.getLsbD 0 <;> simp [hF, hBit0]
  | k' + 2, s, hks, a, j, hj => by
    have hs63 : s < 63 := by omega
    have hRec : (k' + 1) + (s + 1) ≤ 64 := by omega
    rw [mulAux, mulX_one_shift s hs63]
    have ih := mulAux_one_shift_getLsbD (k' + 1) (s + 1) hRec (a >>> 1) j hj
    by_cases hjs : j = s
    · subst j
      have hT : s ≤ s ∧ s < s + (k' + 2) := by omega
      have hRF : ¬ (s + 1 ≤ s ∧ s < s + 1 + (k' + 1)) := by omega
      have hBit1 : (1#64 <<< s).getLsbD s = true := by
        simp [show s < 64 by omega]
      cases h0 : a.getLsbD 0
      · simp [ih, hRF, hT]
        simpa [BitVec.getLsbD_eq_getElem] using h0
      · simp [ih, hRF, hT, hBit1]
        simpa [BitVec.getLsbD_eq_getElem] using h0
    · have hBit0 : (1#64 <<< s).getLsbD j = false := by
        simp only [BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and]
        by_cases hlt : j < s
        · simp [hlt]
        · have hNe : j - s ≠ 0 := by omega
          simp [hlt, BitVec.getLsbD_one, hNe]
      have hRangeEq : (s ≤ j ∧ j < s + (k' + 2)) ↔ (s + 1 ≤ j ∧ j < s + 1 + (k' + 1)) := by omega
      cases h0 : a.getLsbD 0
      · simp only [Bool.false_eq_true, ↓reduceIte, ih]
        by_cases hr : s + 1 ≤ j ∧ j < s + 1 + (k' + 1)
        · have hr' : s ≤ j ∧ j < s + (k' + 2) := hRangeEq.mpr hr
          have hIdx : 1 + (j - (s + 1)) = j - s := by omega
          simp [hr, hr', BitVec.getLsbD_ushiftRight, hIdx]
        · have hr' : ¬ (s ≤ j ∧ j < s + (k' + 2)) := fun h => hr (hRangeEq.mp h)
          simp [hr, hr']
      · simp only [↓reduceIte, BitVec.getLsbD_xor, hBit0, Bool.false_xor, ih]
        by_cases hr : s + 1 ≤ j ∧ j < s + 1 + (k' + 1)
        · have hr' : s ≤ j ∧ j < s + (k' + 2) := hRangeEq.mpr hr
          have hIdx : 1 + (j - (s + 1)) = j - s := by omega
          simp [hr, hr', BitVec.getLsbD_ushiftRight, hIdx]
        · have hr' : ¬ (s ≤ j ∧ j < s + (k' + 2)) := fun h => hr (hRangeEq.mp h)
          simp [hr, hr']

private theorem mulAux_one_right (a : BitVec 64) : mulAux 64 a 1#64 = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 : (1#64 : BitVec 64) = 1#64 <<< 0 := rfl
  rw [h1, mulAux_one_shift_getLsbD 64 0 (Nat.le_refl 64) a j hj]
  have hT : 0 ≤ j ∧ j < 0 + 64 := by omega
  simp [hT]

private theorem mulAux_one_left_gen (k : Nat) (b : BitVec 64) : mulAux (k + 1) 1#64 b = b := by
  have hBit : (1#64).getLsbD 0 = true := rfl
  have hShr : (1#64) >>> 1 = 0#64 := rfl
  rw [mulAux, hBit, hShr, mulAux_zero_left k (mulX b)]
  simp only [↓reduceIte, BitVec.xor_zero]

private theorem mulAux_one_left (b : BitVec 64) : mulAux 64 1#64 b = b :=
  mulAux_one_left_gen 63 b

private theorem mulAux_interchange_right (m : Nat) :
    (k : Nat) → (b a c : BitVec 64) →
    mulAux m b (mulAux k a c) = mulAux k a (mulAux m b c)
  | 0, b, _, _ => mulAux_zero_right m b
  | k + 1, b, a, c => by
    rw [mulAux, mulAux]
    cases a.getLsbD 0
    · simp only [Bool.false_eq_true, ↓reduceIte,
        mulAux_interchange_right m k b (a >>> 1) (mulX c),
        mulAux_mulX_right m b c]
    · simp only [↓reduceIte, mulAux_xor_right m b c _,
        mulAux_interchange_right m k b (a >>> 1) (mulX c),
        mulAux_mulX_right m b c]

theorem add_assoc (a b c : GF2_64) : add (add a b) c = add a (add b c) := by
  cases a; cases b; cases c; simp only [add, BitVec.xor_assoc]

theorem add_comm (a b : GF2_64) : add a b = add b a := by
  cases a; cases b; simp only [add, BitVec.xor_comm]

theorem zero_add (a : GF2_64) : add zero a = a := by
  cases a; simp only [add, zero, BitVec.zero_xor]

theorem add_zero (a : GF2_64) : add a zero = a := by
  cases a; simp only [add, zero, BitVec.xor_zero]

theorem char2_add_self (a : GF2_64) : add a a = zero := by
  cases a; simp only [add, zero, BitVec.xor_self]

theorem mul_comm (a b : GF2_64) : mul a b = mul b a := by
  cases a with | mk av =>
  cases b with | mk bv =>
  unfold mul
  congr 1
  have h := mulAux_interchange_right 64 64 av bv 1#64
  rw [mulAux_one_right bv, mulAux_one_right av] at h
  exact h

theorem mul_assoc (a b c : GF2_64) : mul (mul a b) c = mul a (mul b c) := by
  rw [mul_comm (mul a b) c]
  cases a with | mk av =>
  cases b with | mk bv =>
  cases c with | mk cv =>
  unfold mul
  congr 1
  rw [mulAux_interchange_right 64 64 cv av bv]
  have hcb : mulAux 64 cv bv = mulAux 64 bv cv := by
    have h := mul_comm ⟨cv⟩ ⟨bv⟩
    exact congrArg GF2_64.val h
  rw [hcb]

theorem one_mul (a : GF2_64) : mul one a = a := by
  cases a; simp only [mul, one, mulAux_one_left]

theorem mul_one (a : GF2_64) : mul a one = a := by
  cases a; simp only [mul, one, mulAux_one_right]

theorem zero_mul (a : GF2_64) : mul zero a = zero := by
  cases a; simp only [mul, zero, mulAux_zero_left]

theorem mul_zero (a : GF2_64) : mul a zero = zero := by
  cases a; simp only [mul, zero, mulAux_zero_right]

theorem left_distrib (a b c : GF2_64) : mul a (add b c) = add (mul a b) (mul a c) := by
  cases a; cases b; cases c; simp only [mul, add, mulAux_xor_right]

theorem right_distrib (a b c : GF2_64) : mul (add a b) c = add (mul a c) (mul b c) := by
  cases a; cases b; cases c; simp only [mul, add, mulAux_xor_left]

/-- Lawful `CommRingModel` for $\mathbb{F}_{2^{64}} = \mathbb{F}_2[X]/(X^{64} + X^4 + X^3 + X + 1)$. -/
@[expose] def ringModel : CommRingModel GF2_64 where
  zero          := zero
  one           := one
  add           := add
  mul           := mul
  neg           := fun a => a
  add_assoc     := add_assoc
  add_comm      := add_comm
  zero_add      := zero_add
  add_zero      := add_zero
  add_left_neg  := char2_add_self
  mul_assoc     := mul_assoc
  mul_comm      := mul_comm
  one_mul       := one_mul
  mul_one       := mul_one
  zero_mul      := zero_mul
  mul_zero      := mul_zero
  left_distrib  := left_distrib
  right_distrib := right_distrib

end GF2_64

/-- Real 192-bit binary tower field $\mathbb{F}_{2^{192}} = \mathbb{F}_{2^{64}}[Z] / (Z^3 + Z + 1)$
(cubic extension over `GF2_64`, providing 192-bit soundness in characteristic 2). -/
structure GF2_192 where
  c0 : GF2_64
  c1 : GF2_64
  c2 : GF2_64
  deriving DecidableEq, Repr, Inhabited

namespace GF2_192

@[expose] def zero : GF2_192 := ⟨GF2_64.zero, GF2_64.zero, GF2_64.zero⟩
@[expose] def one  : GF2_192 := ⟨GF2_64.one, GF2_64.zero, GF2_64.zero⟩

@[expose] def add (a b : GF2_192) : GF2_192 :=
  ⟨GF2_64.add a.c0 b.c0, GF2_64.add a.c1 b.c1, GF2_64.add a.c2 b.c2⟩

/-- Cubic tower multiplication modulo $Z^3 = Z + 1$ ($Z^4 = Z^2 + Z$) over `GF2_64`. -/
@[expose] def mul (a b : GF2_192) : GF2_192 :=
  let p00 := GF2_64.mul a.c0 b.c0
  let p01 := GF2_64.mul a.c0 b.c1
  let p02 := GF2_64.mul a.c0 b.c2
  let p10 := GF2_64.mul a.c1 b.c0
  let p11 := GF2_64.mul a.c1 b.c1
  let p12 := GF2_64.mul a.c1 b.c2
  let p20 := GF2_64.mul a.c2 b.c0
  let p21 := GF2_64.mul a.c2 b.c1
  let p22 := GF2_64.mul a.c2 b.c2
  let d0 := GF2_64.add (GF2_64.add p00 p12) p21
  let d1 := GF2_64.add (GF2_64.add (GF2_64.add (GF2_64.add p01 p10) p12) p21) p22
  let d2 := GF2_64.add (GF2_64.add (GF2_64.add p02 p11) p20) p22
  ⟨d0, d1, d2⟩

@[expose] def encodeWords (a : GF2_192) : List UInt64 :=
  [UInt64.ofBitVec a.c0.val, UInt64.ofBitVec a.c1.val, UInt64.ofBitVec a.c2.val]

private local instance : Std.Associative GF2_64.add := ⟨GF2_64.add_assoc⟩
private local instance : Std.Commutative GF2_64.add := ⟨GF2_64.add_comm⟩
private local instance : Std.Associative GF2_64.mul := ⟨GF2_64.mul_assoc⟩
private local instance : Std.Commutative GF2_64.mul := ⟨GF2_64.mul_comm⟩

theorem add_assoc (a b c : GF2_192) : add (add a b) c = add a (add b c) := by
  cases a; cases b; cases c; simp only [add, GF2_64.add_assoc]

theorem add_comm (a b : GF2_192) : add a b = add b a := by
  cases a; cases b; simp only [add, GF2_64.add_comm]

theorem zero_add (a : GF2_192) : add zero a = a := by
  cases a; simp only [add, zero, GF2_64.zero_add]

theorem add_zero (a : GF2_192) : add a zero = a := by
  cases a; simp only [add, zero, GF2_64.add_zero]

theorem char2_add_self (a : GF2_192) : add a a = zero := by
  cases a; simp only [add, zero, GF2_64.char2_add_self]

theorem one_mul (a : GF2_192) : mul one a = a := by
  cases a
  simp only [mul, one, GF2_64.one_mul, GF2_64.zero_mul, GF2_64.add_zero]

theorem mul_one (a : GF2_192) : mul a one = a := by
  cases a
  simp only [mul, one, GF2_64.mul_one, GF2_64.mul_zero, GF2_64.add_zero, GF2_64.zero_add]

theorem zero_mul (a : GF2_192) : mul zero a = zero := by
  cases a
  simp only [mul, zero, GF2_64.zero_mul, GF2_64.add_zero]

theorem mul_zero (a : GF2_192) : mul a zero = zero := by
  cases a
  simp only [mul, zero, GF2_64.mul_zero, GF2_64.add_zero]

theorem mul_comm (a b : GF2_192) : mul a b = mul b a := by
  cases a; cases b
  simp only [mul]
  congr 1 <;> ac_rfl

theorem left_distrib (a b c : GF2_192) : mul a (add b c) = add (mul a b) (mul a c) := by
  cases a; cases b; cases c
  simp only [mul, add, GF2_64.left_distrib]
  congr 1 <;> ac_rfl

theorem right_distrib (a b c : GF2_192) : mul (add a b) c = add (mul a c) (mul b c) := by
  cases a; cases b; cases c
  simp only [mul, add, GF2_64.right_distrib]
  congr 1 <;> ac_rfl

theorem mul_assoc (a b c : GF2_192) : mul (mul a b) c = mul a (mul b c) := by
  cases a; cases b; cases c
  simp only [mul, GF2_64.left_distrib, GF2_64.right_distrib]
  congr 1 <;> ac_rfl

/-- Lawful `CommRingModel` for $\mathbb{F}_{2^{192}} = \mathbb{F}_{2^{64}}[Z]/(Z^3 + Z + 1)$. -/
@[expose] def ringModel : CommRingModel GF2_192 where
  zero          := zero
  one           := one
  add           := add
  mul           := mul
  neg           := fun a => a
  add_assoc     := add_assoc
  add_comm      := add_comm
  zero_add      := zero_add
  add_zero      := add_zero
  add_left_neg  := char2_add_self
  mul_assoc     := mul_assoc
  mul_comm      := mul_comm
  one_mul       := one_mul
  mul_one       := mul_one
  zero_mul      := zero_mul
  mul_zero      := mul_zero
  left_distrib  := left_distrib
  right_distrib := right_distrib

end GF2_192

/-- Backward-compatible alias naming the real 192-bit cubic binary tower field `GF2_192`. -/
abbrev GF2Ext3 := GF2_192

namespace GF2Ext3
abbrev zero := GF2_192.zero
abbrev one  := GF2_192.one
abbrev add  := GF2_192.add
abbrev mul  := GF2_192.mul
abbrev ringModel := GF2_192.ringModel
theorem char2_add_self (x : GF2Ext3) : add x x = zero := GF2_192.char2_add_self x
end GF2Ext3

/-- Standard heterogeneous algebraic regimes (`GF(2)`, `GF2_64`, `GF2_192`, and `Int`). -/
inductive StdRegime where
  | gf2
  | gf2_64
  | gf2_192
  | intRing
  deriving DecidableEq, Repr, Inhabited

/-- Backward-compatible alias pointing `StdRegime.char2Ext3` to `StdRegime.gf2_192`. -/
abbrev StdRegime.char2Ext3 : StdRegime := .gf2_192

@[expose] def stdAlgSig : AlgSig where
  Regime := StdRegime
  decEqRegime := inferInstance
  Carrier := fun r =>
    match r with
    | .gf2     => Bool
    | .gf2_64  => GF2_64
    | .gf2_192 => GF2_192
    | .intRing => Int
  ring := fun r =>
    match r with
    | .gf2     => gf2RingModel
    | .gf2_64  => GF2_64.ringModel
    | .gf2_192 => GF2_192.ringModel
    | .intRing => intRingModel
  decEqCarrier := fun r =>
    match r with
    | .gf2     => inferInstance
    | .gf2_64  => inferInstance
    | .gf2_192 => inferInstance
    | .intRing => inferInstance
  encodeWords := fun r x =>
    match r with
    | .gf2     => [if x then 1 else 0]
    | .gf2_64  => GF2_64.encodeWords x
    | .gf2_192 => GF2_192.encodeWords x
    | .intRing => intToWords x

/-- Embed a `w`-bit unsigned bitvector `{0, 1}^w` canonically into any `CommRingModel R` via Horner's
rule ($\sum_{i=0}^{w-1} b_i \cdot 2^i_R$), powering straight-line cross-regime `bridgeCut` cospans. -/
@[expose] def embedBitsAux {R : Type} (C : CommRingModel R) : Nat → Nat → R
  | 0, _ => C.zero
  | k + 1, n =>
    let bitR := if n % 2 = 1 then C.one else C.zero
    let hi   := embedBitsAux C k (n / 2)
    C.add bitR (C.add hi hi)

@[expose] def embedBitVec {R : Type} (C : CommRingModel R) {w : Nat} (bv : BitVec w) : R :=
  embedBitsAux C w bv.toNat

theorem embedBitsAux_zero {R : Type} (C : CommRingModel R) :
    (k : Nat) → embedBitsAux C k 0 = C.zero
  | 0 => rfl
  | k + 1 => by
    simp only [embedBitsAux, Nat.zero_mod, Nat.zero_div, embedBitsAux_zero C k, C.add_zero]
    rfl

/-! ## 2. Secrecy Lattice, Capability Descriptors, Co-Dependent `PendingCutVal`, & Multi-Sorted `Ty` -/

/-- Two-point information-flow / witness secrecy lattice (`pub ⊑ hid`). -/
inductive SecrecyLabel where
  | pub
  | hid
  deriving DecidableEq, Repr, Inhabited

namespace SecrecyLabel

@[expose] def le (a b : SecrecyLabel) : Bool :=
  match a with
  | .pub => true
  | .hid =>
    match b with
    | .pub => false
    | .hid => true

@[expose] def join (a b : SecrecyLabel) : SecrecyLabel :=
  match a with
  | .hid => .hid
  | .pub => b

theorem le_refl (s : SecrecyLabel) : s.le s = true := by
  cases s <;> rfl

theorem le_trans {a b c : SecrecyLabel} : a.le b = true → b.le c = true → a.le c = true := by
  cases a <;> cases b <;> cases c <;> decide

end SecrecyLabel

/-- Runtime capability handle carried in `.cap`-sorted registers and bindings. -/
structure CapVal where
  nodeId     : Nat
  bankId     : Nat
  rightsBits : UInt8
  guardBits  : Nat
  guardLen   : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Positive committed trace cell ($\downarrow^+ A$), tagged with its Fiat-Shamir commitment phase. -/
structure CommittedCell (α : Type) where
  val   : α
  phase : Nat
  deriving DecidableEq, Repr

/-- Negative virtual demand / coterm wire ($\uparrow^- r$), carrying ring value and algebraic degree. -/
structure VirtualWire (α : Type) where
  val : α
  deg : Nat
  deriving DecidableEq, Repr

/-- Asynchronous co-dependent parked half-cut payload ($A^+ \setminus_\alpha B^-(\hat{\alpha})$)
bound to `SoonSlot(slotIdx, gen)`, carrying BOTH the positive witness `payload : α` and a typed
first-order negative demand contract for `β` (`demandTag`, `expectedPlug : Option β`, and
word-level `demandWords : Option (List UInt64)`). -/
structure PendingCutVal (α β : Type) where
  slotIdx      : Nat
  gen          : Nat
  payload      : α
  demandTag    : Nat
  expectedPlug : Option β
  demandWords  : Option (List UInt64)
  deriving DecidableEq, Repr

/-- Commitment custody & blinding discipline on $\downarrow^+$ `shiftCommit` cuts. -/
inductive CommitHolder where
  | localProver
  | blindedTwoParty
  | offlineDA
  deriving DecidableEq, Repr, Inhabited

/-- Intrinsically multi-sorted types of `(L_SkewRig[Sig] ⇄ K_μ~μ)`. -/
inductive Ty (Sig : AlgSig) : Type where
  | unit
  | bool
  | word (w : Nat)
  | addr
  | cap
  | alg (r : Sig.Regime)
  | prod (a b : Ty Sig)
  | sum (a b : Ty Sig)
  | downPos (a : Ty Sig)
  | upNeg (r : Sig.Regime)
  | sharedNeed (a : Ty Sig)
  | coCut (posA negB : Ty Sig)
  deriving DecidableEq

namespace Ty

/-- Total semantic carrier denotation of each sort in `Ty Sig`. -/
@[expose] def denote {Sig : AlgSig} : Ty Sig → Type
  | .unit         => Unit
  | .bool         => Bool
  | .word w       => BitVec w
  | .addr         => BitVec 64
  | .cap          => CapVal
  | .alg r        => Sig.Carrier r
  | .prod a b     => a.denote × b.denote
  | .sum a b      => Sum a.denote b.denote
  | .downPos a    => CommittedCell a.denote
  | .upNeg r      => VirtualWire (Sig.Carrier r)
  | .sharedNeed a => a.denote
  | .coCut a b    => PendingCutVal a.denote b.denote

/-- Canonical length-framed `UInt64` word serialization for every sort in `Ty Sig`, feeding live
Fiat-Shamir transcript absorption in `shiftCommit` and demand-contract checks in `fillCut`. -/
@[expose] def encodeWords {Sig : AlgSig} : (t : Ty Sig) → t.denote → List UInt64
  | .unit, () => [0]
  | .bool, b => match b with | true => [1] | false => [0]
  | .word w, bv =>
    let limbs := natToWords bv.toNat
    UInt64.ofNat w :: UInt64.ofNat limbs.length :: limbs
  | .addr, a => [UInt64.ofBitVec a]
  | .cap, c =>
    [UInt64.ofNat c.nodeId, UInt64.ofNat c.bankId, UInt64.ofNat c.rightsBits.toNat,
     UInt64.ofNat c.guardBits, UInt64.ofNat c.guardLen]
  | .alg r, x => Sig.encodeWords r x
  | .prod a b, (x, y) =>
    let wx := a.encodeWords x
    let wy := b.encodeWords y
    UInt64.ofNat wx.length :: (wx ++ wy)
  | .sum a b, s =>
    match s with
    | .inl x => 0 :: a.encodeWords x
    | .inr y => 1 :: b.encodeWords y
  | .downPos a, cell =>
    UInt64.ofNat cell.phase :: a.encodeWords cell.val
  | .upNeg r, vw =>
    UInt64.ofNat vw.deg :: Sig.encodeWords r vw.val
  | .sharedNeed a, x => a.encodeWords x
  | .coCut a b, pc =>
    let wp := a.encodeWords pc.payload
    let wd := match pc.expectedPlug with
      | none => [0]
      | some exp => 1 :: b.encodeWords exp
    UInt64.ofNat pc.slotIdx :: UInt64.ofNat pc.gen :: UInt64.ofNat pc.demandTag ::
      UInt64.ofNat wp.length :: (wp ++ wd)

end Ty

/-- Check whether a plugged value `plugged : negB.denote` satisfies the negative demand contract
recorded inside a parked `PendingCutVal`. -/
@[expose] def PendingCutVal.satisfiesDemand {Sig : AlgSig} {posA negB : Ty Sig}
    (pc : PendingCutVal posA.denote negB.denote) (plugged : negB.denote) : Bool :=
  let plugWords := negB.encodeWords plugged
  let okWords := match pc.demandWords with
    | none => true
    | some expected => plugWords == expected
  let okTyped := match pc.expectedPlug with
    | none => true
    | some exp => plugWords == negB.encodeWords exp
  okWords && okTyped

/-! ## 3. Shared Verifier Algebra (`BoundaryKind`, `VOp`, `ShellOp`, `verifyMerklePath256`, `CostVector3`) -/

/-- Classification of data/constraint boundaries crossing verifier/prover layers. -/
inductive BoundaryKind where
  | committedCell
  | virtualWire
  | sharedNode
  | authenticatedInput
  deriving DecidableEq, Repr, Inhabited

/-- Straight-line algebraic verifier instruction operating over an indexed wire table `List R`. -/
inductive VOp (R : Type) where
  | loadConst  (c : R)
  | loadInput  (inIdx : Nat)
  | addWires   (lhsIdx rhsIdx : Nat)
  | subWires   (lhsIdx rhsIdx : Nat)
  | mulWires   (lhsIdx rhsIdx : Nat)
  | negWire    (srcIdx : Nat)
  | scaleWire  (coeff : R) (srcIdx : Nat)
  | assertZero (srcIdx : Nat)
  deriving DecidableEq, Repr

/-- Total wire lookup in a verifier tape with ring zero fallback. -/
@[expose] def vTapeGet {R : Type} (C : CommRingModel R) (tape : List R) (idx : Nat) : R :=
  match tape[idx]? with
  | some v => v
  | none   => C.zero

/-- Evaluate one straight-line algebraic verifier operation `VOp R` over `(tape, ok)`. -/
@[expose] def evalVOp {R : Type} [DecidableEq R] (C : CommRingModel R)
    (inputs : List R) (state : List R × Bool) (op : VOp R) : List R × Bool :=
  let (tape, ok) := state
  match op with
  | .loadConst c       => (tape ++ [c], ok)
  | .loadInput i       => (tape ++ [vTapeGet C inputs i], ok)
  | .addWires i j      => (tape ++ [C.add (vTapeGet C tape i) (vTapeGet C tape j)], ok)
  | .subWires i j      => (tape ++ [C.add (vTapeGet C tape i) (C.neg (vTapeGet C tape j))], ok)
  | .mulWires i j      => (tape ++ [C.mul (vTapeGet C tape i) (vTapeGet C tape j)], ok)
  | .negWire i         => (tape ++ [C.neg (vTapeGet C tape i)], ok)
  | .scaleWire k i     => (tape ++ [C.mul k (vTapeGet C tape i)], ok)
  | .assertZero i      => (tape, ok && decide (vTapeGet C tape i = C.zero))

/-- Evaluate a straight-line sequence of `VOp R` instructions starting from an empty wire tape. -/
@[expose] def evalVProg {R : Type} [DecidableEq R] (C : CommRingModel R)
    (inputs : List R) (prog : List (VOp R)) : List R × Bool :=
  prog.foldl (evalVOp C inputs) ([], true)

/-- Full-width 256-bit cryptographic hash digest (`4 × UInt64`, zero narrow scalar stand-ins). -/
structure Hash256 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- One binary Merkle sibling-path step carrying a 256-bit sibling digest and side bit. -/
structure MerkleStep256 where
  sibling : Hash256
  isRight : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Default full-width 256-bit 2-to-1 ARX/Feistel mixing compression function (computable,
`4 × UInt64` wide). Soundness theorems are parameterized over ANY 256-bit compression `H`. -/
@[expose] def defaultCompress256 (l r : Hash256) : Hash256 :=
  let mix (x y k : UInt64) : UInt64 :=
    let s := (x + y + k) * 0x9e3779b97f4a7c15
    s ^^^ (s >>> 31) ^^^ (y <<< 7)
  let a0 := mix l.w0 r.w0 0x243f6a8885a308d3
  let a1 := mix l.w1 r.w1 0x13198a2e03707344
  let a2 := mix l.w2 r.w2 0xa4093822299f31d0
  let a3 := mix l.w3 r.w3 0x082efa98ec4e6c89
  { w0 := mix a0 a1 0x452821e638d01377
    w1 := mix a1 a2 0xbe5466cf34e90c6c
    w2 := mix a2 a3 0xc0ac29b7c97c50dd
    w3 := mix a3 a0 0x3f84d5b5b5470917 }

/-- Fold a binary Merkle sibling path from `leaf` up to its 256-bit root under compression `H`. -/
@[expose] def computeMerkleRoot256 (H : Hash256 → Hash256 → Hash256) :
    Hash256 → List MerkleStep256 → Hash256
  | cur, [] => cur
  | cur, step :: rest =>
    let next := if step.isRight then H cur step.sibling else H step.sibling cur
    computeMerkleRoot256 H next rest

/-- Full-width 256-bit binary Merkle sibling-path verification against `expectedRoot`. -/
@[expose] def verifyMerklePath256 (H : Hash256 → Hash256 → Hash256)
    (leaf expectedRoot : Hash256) (path : List MerkleStep256) : Bool :=
  computeMerkleRoot256 H leaf path == expectedRoot

/-- Collision predicate for a 256-bit 2-to-1 compression function `H`. -/
@[expose] def Hash256Collision (H : Hash256 → Hash256 → Hash256) : Prop :=
  ∃ x₁ y₁ x₂ y₂ : Hash256, (x₁ ≠ x₂ ∨ y₁ ≠ y₂) ∧ H x₁ y₁ = H x₂ y₂

private theorem computeMerkleRoot256_binding_aux (H : Hash256 → Hash256 → Hash256) :
    (p₁ p₂ : List MerkleStep256) →
    p₁.map MerkleStep256.isRight = p₂.map MerkleStep256.isRight →
    (l₁ l₂ : Hash256) →
    computeMerkleRoot256 H l₁ p₁ = computeMerkleRoot256 H l₂ p₂ →
    l₁ = l₂ ∨ Hash256Collision H
  | [], [], _, _, _, hEq => Or.inl hEq
  | [], _ :: _, hDirs, _, _, _ => by cases hDirs
  | _ :: _, [], hDirs, _, _, _ => by cases hDirs
  | s₁ :: r₁, s₂ :: r₂, hDirs, l₁, l₂, hEq => by
    simp only [List.map, List.cons.injEq] at hDirs
    obtain ⟨hDirEq, hRestDirs⟩ := hDirs
    simp only [computeMerkleRoot256] at hEq
    rw [hDirEq] at hEq
    let n₁ := if s₂.isRight then H l₁ s₁.sibling else H s₁.sibling l₁
    let n₂ := if s₂.isRight then H l₂ s₂.sibling else H s₂.sibling l₂
    cases computeMerkleRoot256_binding_aux H r₁ r₂ hRestDirs n₁ n₂ hEq with
    | inr hCol => exact Or.inr hCol
    | inl hNextEq =>
      if hL : l₁ = l₂ then
        exact Or.inl hL
      else
        right
        cases hSide : s₂.isRight with
        | true =>
          simp only [n₁, n₂, hSide, ↓reduceIte] at hNextEq
          exact ⟨l₁, s₁.sibling, l₂, s₂.sibling, Or.inl hL, hNextEq⟩
        | false =>
          simp only [n₁, n₂, hSide, Bool.false_eq_true, ↓reduceIte] at hNextEq
          exact ⟨s₁.sibling, l₁, s₂.sibling, l₂, Or.inr hL, hNextEq⟩

/-- **256-Bit Merkle Binding Soundness (`verifyMerklePath256_binding`):**
If two distinct 256-bit leaves verify against the same `expectedRoot` at the same bit-path
direction sequence, they constructively witness a 256-bit compression collision in `H`. -/
theorem verifyMerklePath256_binding (H : Hash256 → Hash256 → Hash256)
    (l₁ l₂ expectedRoot : Hash256) (p₁ p₂ : List MerkleStep256)
    (hDirs : p₁.map MerkleStep256.isRight = p₂.map MerkleStep256.isRight)
    (hV₁ : verifyMerklePath256 H l₁ expectedRoot p₁ = true)
    (hV₂ : verifyMerklePath256 H l₂ expectedRoot p₂ = true) :
    l₁ = l₂ ∨ Hash256Collision H := by
  unfold verifyMerklePath256 at hV₁ hV₂
  have h1 : computeMerkleRoot256 H l₁ p₁ = expectedRoot := beq_iff_eq.mp hV₁
  have h2 : computeMerkleRoot256 H l₂ p₂ = expectedRoot := beq_iff_eq.mp hV₂
  exact computeMerkleRoot256_binding_aux H p₁ p₂ hDirs l₁ l₂ (h1.trans h2.symm)

/-- Outer cryptographic verifier shell instruction (transcript I/O, 256-bit Merkle path checks,
boundary authentication, and inner straight-line algebraic check accounting). -/
inductive ShellOp where
  | absorbWords      (words : List UInt64)
  | squeezeChallenge (tag : UInt64)
  | verifyMerkle256  (leaf expectedRoot : Hash256) (path : List MerkleStep256)
  | checkBoundary    (kind : BoundaryKind) (expectedDigest actualDigest : Hash256)
  | runAlgebraicOps  (opCount : Nat)
  deriving DecidableEq, Repr

/-- Execution state of the verifier shell (`transcript`, `squeezes`, `ok`). -/
structure ShellState where
  transcript : List UInt64
  squeezes   : Nat
  ok         : Bool
  deriving DecidableEq, Repr

/-- Evaluate one `ShellOp` under compression `H` and sponge function `sponge`. -/
@[expose] def evalShellOp (H : Hash256 → Hash256 → Hash256)
    (sponge : List UInt64 → Nat → UInt64) (st : ShellState) (op : ShellOp) : ShellState :=
  match op with
  | .absorbWords ws =>
    { st with transcript := st.transcript ++ ws }
  | .squeezeChallenge tag =>
    let raw := sponge st.transcript st.squeezes
    { st with transcript := st.transcript ++ [tag, raw], squeezes := st.squeezes + 1 }
  | .verifyMerkle256 leaf root path =>
    { st with ok := st.ok && verifyMerklePath256 H leaf root path }
  | .checkBoundary _ exp act =>
    { st with ok := st.ok && (exp == act) }
  | .runAlgebraicOps _ =>
    st

/-- Evaluate a `ShellOp` program sequentially. -/
@[expose] def evalShellProg (H : Hash256 → Hash256 → Hash256)
    (sponge : List UInt64 → Nat → UInt64) (init : ShellState) (ops : List ShellOp) : ShellState :=
  ops.foldl (evalShellOp H sponge) init

/-- Three-tier cost vector unifying clear/semantic operations, algebraic theory operations,
and hardware implementation cycles. -/
structure CostVector3 where
  clearOps   : Nat
  theoryOps  : Nat
  implCycles : Nat
  deriving DecidableEq, Repr, Inhabited

namespace CostVector3

@[expose] def zero : CostVector3 := ⟨0, 0, 0⟩

@[expose] def add (a b : CostVector3) : CostVector3 :=
  { clearOps   := a.clearOps + b.clearOps
    theoryOps  := a.theoryOps + b.theoryOps
    implCycles := a.implCycles + b.implCycles }

@[expose] def max (a b : CostVector3) : CostVector3 :=
  { clearOps   := Nat.max a.clearOps b.clearOps
    theoryOps  := Nat.max a.theoryOps b.theoryOps
    implCycles := Nat.max a.implCycles b.implCycles }

@[expose] def scale (k : Nat) (a : CostVector3) : CostVector3 :=
  { clearOps   := k * a.clearOps
    theoryOps  := k * a.theoryOps
    implCycles := k * a.implCycles }

@[expose] def le (a b : CostVector3) : Bool :=
  decide (a.clearOps ≤ b.clearOps ∧ a.theoryOps ≤ b.theoryOps ∧ a.implCycles ≤ b.implCycles)

end CostVector3

/-! ## 4. Bunched `(Φ ; Δ)` Contexts, 3-Index `SplitCtx`, & Physical `.zero` Erasure -/

/-- Substructural binding entry in `Δ`: sort `ty`, `SkewRig` resource grade `grade`, and secrecy `sec`. -/
structure BindEntry (Sig : AlgSig) where
  ty    : Ty Sig
  grade : FIPGrade
  sec   : SecrecyLabel
  deriving DecidableEq

/-- Physical runtime representation of a `Δ` entry: `.zero`-graded contemplative entries erase
physically to `Unit` (`0` runtime information), preventing cost-zero bindings from carrying values. -/
@[expose] def EntryDenote {Sig : AlgSig} (e : BindEntry Sig) : Type :=
  if e.grade == .zero then Unit else e.ty.denote

/-- Runtime environment for persistent ambient context `Φ`. -/
inductive PhiEnv {Sig : AlgSig} : List (Ty Sig × SecrecyLabel) → Type where
  | nil  : PhiEnv []
  | cons {ty : Ty Sig} {sec : SecrecyLabel} {Φ : List (Ty Sig × SecrecyLabel)}
      (val : ty.denote) (rest : PhiEnv Φ) : PhiEnv ((ty, sec) :: Φ)

/-- Runtime environment for substructural `SkewRig` context `Δ` (with `.zero` physically erased). -/
inductive DeltaEnv {Sig : AlgSig} : List (BindEntry Sig) → Type where
  | nil  : DeltaEnv []
  | cons {e : BindEntry Sig} {Δ : List (BindEntry Sig)}
      (val : EntryDenote e) (rest : DeltaEnv Δ) : DeltaEnv (e :: Δ)

/-- Proof-relevant witness that every remaining entry in `Δ` legally weakens to `.zero`
(forbidding silent dropping of `lin` or `linExact` obligations). -/
inductive UnusedCtx {Sig : AlgSig} : List (BindEntry Sig) → Type where
  | nil  : UnusedCtx []
  | cons {e : BindEntry Sig} {Δ : List (BindEntry Sig)}
      (hZero : FIPGrade.SubFIP .zero e.grade)
      (rest : UnusedCtx Δ) : UnusedCtx (e :: Δ)

/-- Wood's 3-index relational context split `Δ ↝ Δ₁ ⋈ Δ₂` over the 6-point `FIPGrade` `SkewRig`. -/
inductive SplitCtx {Sig : AlgSig} :
    List (BindEntry Sig) → List (BindEntry Sig) → List (BindEntry Sig) → Type where
  | nil : SplitCtx [] [] []
  | cons {ty : Ty Sig} {g₁ g₂ g : FIPGrade} {sec : SecrecyLabel}
      {Δ₁ Δ₂ Δ : List (BindEntry Sig)}
      (hNotBot : g₁.add g₂ ≠ .bot)
      (hSub : FIPGrade.SubFIP (g₁.add g₂) g)
      (rest : SplitCtx Δ₁ Δ₂ Δ) :
      SplitCtx (⟨ty, g₁, sec⟩ :: Δ₁) (⟨ty, g₂, sec⟩ :: Δ₂) (⟨ty, g, sec⟩ :: Δ)

/-- Typed de Bruijn variable into ambient persistent context `Φ`. -/
inductive PhiVar {Sig : AlgSig} : List (Ty Sig × SecrecyLabel) → Ty Sig → SecrecyLabel → Type where
  | here {ty : Ty Sig} {sEntry sUse : SecrecyLabel} {Φ : List (Ty Sig × SecrecyLabel)}
      (hSec : sEntry.le sUse = true) :
      PhiVar ((ty, sEntry) :: Φ) ty sUse
  | there {hd : Ty Sig × SecrecyLabel} {ty : Ty Sig} {sUse : SecrecyLabel}
      {Φ : List (Ty Sig × SecrecyLabel)}
      (v : PhiVar Φ ty sUse) :
      PhiVar (hd :: Φ) ty sUse

/-- Typed linear de Bruijn variable into substructural context `Δ`:
requires `SubFIP .lin e.grade` on the referenced slot (forbidding `.zero`) and `UnusedCtx` on all siblings. -/
inductive DeltaVar {Sig : AlgSig} : List (BindEntry Sig) → Ty Sig → SecrecyLabel → Type where
  | here {ty : Ty Sig} {g : FIPGrade} {sEntry sUse : SecrecyLabel} {Δ : List (BindEntry Sig)}
      (hLin : FIPGrade.SubFIP .lin g)
      (hSec : sEntry.le sUse = true)
      (unusedRest : UnusedCtx Δ) :
      DeltaVar (⟨ty, g, sEntry⟩ :: Δ) ty sUse
  | there {e : BindEntry Sig} {ty : Ty Sig} {sUse : SecrecyLabel} {Δ : List (BindEntry Sig)}
      (hDrop : FIPGrade.SubFIP .zero e.grade)
      (v : DeltaVar Δ ty sUse) :
      DeltaVar (e :: Δ) ty sUse

/-- **Static `.zero`-Erasure Soundness (`zero_grade_unreadable`):**
No `DeltaVar` can ever read a `.zero`-graded binding at runtime. -/
theorem zero_grade_unreadable {Sig : AlgSig} {ty : Ty Sig} {sec : SecrecyLabel}
    (v : DeltaVar [⟨ty, .zero, sec⟩] ty sec) : False := by
  cases v with
  | here hLin _ _ => cases hLin
  | there _ vRest => cases vRest

/-- **Exact-Once Non-Droppability (`linExact_never_unused`):**
A `linExact` obligation (`SoonSlot`, `InFlightLease`, 1-shot `Resumption`) cannot be dropped in `UnusedCtx`. -/
theorem linExact_never_unused {Sig : AlgSig} {ty : Ty Sig} {sec : SecrecyLabel}
    {Δ : List (BindEntry Sig)} (u : UnusedCtx (⟨ty, .linExact, sec⟩ :: Δ)) : False := by
  cases u with
  | cons hZero _ => cases hZero

/-- **Exclusive In-Place Ownership (`uniq_split_exclusive`):**
If the left branch of `SplitCtx` demands `.uniq`, the right branch must demand `.zero` (`0` aliasing). -/
theorem uniq_split_exclusive {Sig : AlgSig} {ty : Ty Sig} {g₂ : FIPGrade} {sec : SecrecyLabel}
    {Δ₁ Δ₂ Δ : List (BindEntry Sig)}
    (sp : SplitCtx (⟨ty, .uniq, sec⟩ :: Δ₁) (⟨ty, g₂, sec⟩ :: Δ₂) (⟨ty, .uniq, sec⟩ :: Δ)) :
    g₂ = .zero := by
  cases sp with
  | cons hNotBot _ _ =>
    revert hNotBot
    cases g₂ <;> decide

theorem grade_ne_zero_of_sub_lin {g : FIPGrade} (h : FIPGrade.SubFIP .lin g) :
    (g == .zero) = false := by
  revert h; cases g <;> decide

theorem split_left_nonzero {g₁ g₂ g : FIPGrade}
    (h1 : (g₁ == .zero) = false) (hNb : g₁.add g₂ ≠ .bot) (hSub : FIPGrade.SubFIP (g₁.add g₂) g) :
    (g == .zero) = false := by
  revert h1 hNb hSub; cases g₁ <;> cases g₂ <;> cases g <;> decide

theorem split_right_nonzero {g₁ g₂ g : FIPGrade}
    (h2 : (g₂ == .zero) = false) (hNb : g₁.add g₂ ≠ .bot) (hSub : FIPGrade.SubFIP (g₁.add g₂) g) :
    (g == .zero) = false := by
  revert h2 hNb hSub; cases g₁ <;> cases g₂ <;> cases g <;> decide

@[expose] def lookupPhi {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)} {ty : Ty Sig} {sec : SecrecyLabel} :
    PhiEnv Φ → PhiVar Φ ty sec → ty.denote
  | .cons val _, .here _ => val
  | .cons _ rest, .there v => lookupPhi rest v

@[expose] def lookupDelta {Sig : AlgSig} {Δ : List (BindEntry Sig)} {ty : Ty Sig} {sec : SecrecyLabel} :
    DeltaEnv Δ → DeltaVar Δ ty sec → ty.denote
  | @DeltaEnv.cons _ ⟨_, g, _⟩ _ val _, .here hLin _ _ =>
    cast (by unfold EntryDenote; rw [grade_ne_zero_of_sub_lin hLin]; rfl) val
  | .cons _ rest, .there _ v => lookupDelta rest v

@[expose] def splitEntryVal {Sig : AlgSig} {ty : Ty Sig} {g₁ g₂ g : FIPGrade} {sec : SecrecyLabel}
    (hNb : g₁.add g₂ ≠ .bot) (hSub : FIPGrade.SubFIP (g₁.add g₂) g)
    (v : EntryDenote (Sig := Sig) ⟨ty, g, sec⟩) :
    EntryDenote (Sig := Sig) ⟨ty, g₁, sec⟩ × EntryDenote (Sig := Sig) ⟨ty, g₂, sec⟩ :=
  let leftVal : EntryDenote ⟨ty, g₁, sec⟩ :=
    if h1 : (g₁ == .zero) = true then
      cast (by unfold EntryDenote; rw [h1]; rfl) ()
    else
      have h1f : (g₁ == .zero) = false := Bool.eq_false_iff.mpr h1
      have hgf : (g == .zero) = false := split_left_nonzero h1f hNb hSub
      cast (by unfold EntryDenote; rw [hgf, h1f]) v
  let rightVal : EntryDenote ⟨ty, g₂, sec⟩ :=
    if h2 : (g₂ == .zero) = true then
      cast (by unfold EntryDenote; rw [h2]; rfl) ()
    else
      have h2f : (g₂ == .zero) = false := Bool.eq_false_iff.mpr h2
      have hgf : (g == .zero) = false := split_right_nonzero h2f hNb hSub
      cast (by unfold EntryDenote; rw [hgf, h2f]) v
  (leftVal, rightVal)

@[expose] def splitDeltaEnv {Sig : AlgSig} {Δ₁ Δ₂ Δ : List (BindEntry Sig)} :
    SplitCtx Δ₁ Δ₂ Δ → DeltaEnv Δ → DeltaEnv Δ₁ × DeltaEnv Δ₂
  | .nil, .nil => (.nil, .nil)
  | .cons hNb hSub rest, .cons v env =>
    let (v₁, v₂) := splitEntryVal hNb hSub v
    let (e₁, e₂) := splitDeltaEnv rest env
    (.cons v₁ e₁, .cons v₂ e₂)

@[expose] def mkEntryVal {Sig : AlgSig} {ty : Ty Sig} {sec : SecrecyLabel}
    (g : FIPGrade) (val : ty.denote) : EntryDenote (Sig := Sig) ⟨ty, g, sec⟩ :=
  if h : (g == .zero) = true then
    cast (by unfold EntryDenote; rw [h]; rfl) ()
  else
    have hf : (g == .zero) = false := Bool.eq_false_iff.mpr h
    cast (by unfold EntryDenote; rw [hf]; rfl) val

/-- Canonical trivial left-unit split `Δ ↝ []_zero ⋈ Δ` where left demands `.zero` on every slot. -/
@[expose] def zeroizeCtx {Sig : AlgSig} : List (BindEntry Sig) → List (BindEntry Sig)
  | [] => []
  | ⟨ty, _, sec⟩ :: rest => ⟨ty, .zero, sec⟩ :: zeroizeCtx rest

@[expose] def unusedOfZeroized {Sig : AlgSig} : (Δ : List (BindEntry Sig)) → UnusedCtx (zeroizeCtx Δ)
  | [] => .nil
  | ⟨_, _, _⟩ :: rest => .cons rfl (unusedOfZeroized rest)

/-! ## 5. Multi-Sorted Pure & Polarized Expressions (`Expr`) -/

inductive BvBinOp where
  | add | sub | mul | bitXor | bitAnd
  deriving DecidableEq, Repr, Inhabited

inductive AlgBinOp where
  | add | sub | mul
  deriving DecidableEq, Repr, Inhabited

/-- Multi-sorted pure & virtual-demand expressions in `(Φ ; Δ) ⊢ e : ty @ sec`. -/
inductive Expr (Sig : AlgSig) :
    List (Ty Sig × SecrecyLabel) → List (BindEntry Sig) → Ty Sig → SecrecyLabel → Type where
  | litUnit {Φ Δ sec} (u : UnusedCtx Δ) : Expr Sig Φ Δ .unit sec
  | litBool {Φ Δ sec} (b : Bool) (u : UnusedCtx Δ) : Expr Sig Φ Δ .bool sec
  | litWord {Φ Δ w sec} (v : BitVec w) (u : UnusedCtx Δ) : Expr Sig Φ Δ (.word w) sec
  | litAddr {Φ Δ sec} (a : BitVec 64) (u : UnusedCtx Δ) : Expr Sig Φ Δ .addr sec
  | litCap  {Φ Δ sec} (c : CapVal) (u : UnusedCtx Δ) : Expr Sig Φ Δ .cap sec
  | litAlg  {Φ Δ sec} (r : Sig.Regime) (x : Sig.Carrier r) (u : UnusedCtx Δ) :
      Expr Sig Φ Δ (.alg r) sec
  | phiVar  {Φ Δ ty sec} (v : PhiVar Φ ty sec) (u : UnusedCtx Δ) : Expr Sig Φ Δ ty sec
  | deltaVar {Φ Δ ty sec} (v : DeltaVar Δ ty sec) : Expr Sig Φ Δ ty sec
  | weakenSec {Φ Δ ty s₁ s₂} (hLe : s₁.le s₂ = true) (e : Expr Sig Φ Δ ty s₁) :
      Expr Sig Φ Δ ty s₂
  | bvBin {Φ Δ₁ Δ₂ Δ w sec} (op : BvBinOp) (sp : SplitCtx Δ₁ Δ₂ Δ)
      (a : Expr Sig Φ Δ₁ (.word w) sec) (b : Expr Sig Φ Δ₂ (.word w) sec) :
      Expr Sig Φ Δ (.word w) sec
  | bvUlt {Φ Δ₁ Δ₂ Δ w sec} (sp : SplitCtx Δ₁ Δ₂ Δ)
      (a : Expr Sig Φ Δ₁ (.word w) sec) (b : Expr Sig Φ Δ₂ (.word w) sec) :
      Expr Sig Φ Δ .bool sec
  | addrOffset {Φ Δ sec} (off : BitVec 64) (base : Expr Sig Φ Δ .addr sec) :
      Expr Sig Φ Δ .addr sec
  | algNeg {Φ Δ r sec} (e : Expr Sig Φ Δ (.alg r) sec) :
      Expr Sig Φ Δ (.alg r) sec
  | algScale {Φ Δ r sec} (coeff : Sig.Carrier r) (e : Expr Sig Φ Δ (.alg r) sec) :
      Expr Sig Φ Δ (.alg r) sec
  | algBin {Φ Δ₁ Δ₂ Δ r sec} (op : AlgBinOp) (sp : SplitCtx Δ₁ Δ₂ Δ)
      (a : Expr Sig Φ Δ₁ (.alg r) sec) (b : Expr Sig Φ Δ₂ (.alg r) sec) :
      Expr Sig Φ Δ (.alg r) sec
  | pair {Φ Δ₁ Δ₂ Δ a b sec} (sp : SplitCtx Δ₁ Δ₂ Δ)
      (fst : Expr Sig Φ Δ₁ a sec) (snd : Expr Sig Φ Δ₂ b sec) :
      Expr Sig Φ Δ (.prod a b) sec
  | inl {Φ Δ a b sec} (e : Expr Sig Φ Δ a sec) : Expr Sig Φ Δ (.sum a b) sec
  | inr {Φ Δ a b sec} (e : Expr Sig Φ Δ b sec) : Expr Sig Φ Δ (.sum a b) sec
  -- System D Polarized Shifts & K^- Virtual Coterm Pullbacks:
  | readCommitted {Φ Δ a sec} (e : Expr Sig Φ Δ (.downPos a) sec) :
      Expr Sig Φ Δ a sec
  | virtLift {Φ Δ r sec} (deg : Nat) (e : Expr Sig Φ Δ (.alg r) sec) :
      Expr Sig Φ Δ (.upNeg r) sec
  | virtPullbackLin {Φ Δ r sec} (weight : Sig.Carrier r)
      (coterm : Expr Sig Φ Δ (.upNeg r) sec) :
      Expr Sig Φ Δ (.upNeg r) sec
  | virtAdd {Φ Δ₁ Δ₂ Δ r sec} (sp : SplitCtx Δ₁ Δ₂ Δ)
      (u : Expr Sig Φ Δ₁ (.upNeg r) sec) (v : Expr Sig Φ Δ₂ (.upNeg r) sec) :
      Expr Sig Φ Δ (.upNeg r) sec
  | virtMul {Φ Δ₁ Δ₂ Δ r sec} (sp : SplitCtx Δ₁ Δ₂ Δ)
      (u : Expr Sig Φ Δ₁ (.upNeg r) sec) (v : Expr Sig Φ Δ₂ (.upNeg r) sec) :
      Expr Sig Φ Δ (.upNeg r) sec
  | forceVirt {Φ Δ r sec} (e : Expr Sig Φ Δ (.upNeg r) sec) :
      Expr Sig Φ Δ (.alg r) sec

@[expose] def evalBvBin {w : Nat} (op : BvBinOp) (a b : BitVec w) : BitVec w :=
  match op with
  | .add    => BitVec.add a b
  | .sub    => BitVec.sub a b
  | .mul    => BitVec.mul a b
  | .bitXor => bvXor a b
  | .bitAnd => bvAnd a b

@[expose] def evalAlgBin {Sig : AlgSig} (r : Sig.Regime) (op : AlgBinOp)
    (a b : Sig.Carrier r) : Sig.Carrier r :=
  let C := Sig.ring r
  match op with
  | .add => C.add a b
  | .sub => C.add a (C.neg b)
  | .mul => C.mul a b

/-- Total denotational evaluator for multi-sorted `Expr`. -/
@[expose] def evalExpr {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {ty : Ty Sig} {sec : SecrecyLabel}
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) : Expr Sig Φ Δ ty sec → ty.denote
  | .litUnit _ => ()
  | .litBool b _ => b
  | .litWord v _ => v
  | .litAddr a _ => a
  | .litCap c _ => c
  | .litAlg _ x _ => x
  | .phiVar v _ => lookupPhi φ v
  | .deltaVar v => lookupDelta δ v
  | .weakenSec _ e => evalExpr φ δ e
  | .bvBin op sp a b =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    evalBvBin op (evalExpr φ δ₁ a) (evalExpr φ δ₂ b)
  | .bvUlt sp a b =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    BitVec.ult (evalExpr φ δ₁ a) (evalExpr φ δ₂ b)
  | .addrOffset off base => BitVec.add (evalExpr φ δ base) off
  | .algNeg (r := r) e => (Sig.ring r).neg (evalExpr φ δ e)
  | .algScale (r := r) coeff e => (Sig.ring r).mul coeff (evalExpr φ δ e)
  | .algBin (r := r) op sp a b =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    evalAlgBin r op (evalExpr φ δ₁ a) (evalExpr φ δ₂ b)
  | .pair sp a b =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    (evalExpr φ δ₁ a, evalExpr φ δ₂ b)
  | .inl e => .inl (evalExpr φ δ e)
  | .inr e => .inr (evalExpr φ δ e)
  | .readCommitted e => (evalExpr φ δ e).val
  | .virtLift deg e => { val := evalExpr φ δ e, deg := deg }
  | .virtPullbackLin (r := r) weight coterm =>
    let w := evalExpr φ δ coterm
    { val := (Sig.ring r).mul weight w.val, deg := w.deg }
  | .virtAdd (r := r) sp u v =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let wu := evalExpr φ δ₁ u
    let wv := evalExpr φ δ₂ v
    { val := (Sig.ring r).add wu.val wv.val, deg := Nat.max wu.deg wv.deg }
  | .virtMul (r := r) sp u v =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let wu := evalExpr φ δ₁ u
    let wv := evalExpr φ δ₂ v
    { val := (Sig.ring r).mul wu.val wv.val, deg := wu.deg + wv.deg }
  | .forceVirt e => (evalExpr φ δ e).val

/-- Static algebraic degree upper bound of an `Expr`. -/
@[expose] def exprDegree {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {ty : Ty Sig} {sec : SecrecyLabel} :
    Expr Sig Φ Δ ty sec → Nat
  | .litUnit _ => 0
  | .litBool _ _ => 0
  | .litWord _ _ => 0
  | .litAddr _ _ => 0
  | .litCap _ _ => 0
  | .litAlg _ _ _ => 0
  | .phiVar _ _ => 1
  | .deltaVar _ => 1
  | .readCommitted _ => 1
  | .weakenSec _ e => exprDegree e
  | .addrOffset _ e => exprDegree e
  | .algNeg e => exprDegree e
  | .algScale _ e => exprDegree e
  | .inl e => exprDegree e
  | .inr e => exprDegree e
  | .virtPullbackLin _ e => exprDegree e
  | .forceVirt e => exprDegree e
  | .virtLift deg _ => deg
  | .bvBin _ _ a b => Nat.max (exprDegree a) (exprDegree b)
  | .bvUlt _ a b => Nat.max (exprDegree a) (exprDegree b)
  | .pair _ a b => Nat.max (exprDegree a) (exprDegree b)
  | .virtAdd _ a b => Nat.max (exprDegree a) (exprDegree b)
  | .algBin .mul _ a b => exprDegree a + exprDegree b
  | .virtMul _ a b => exprDegree a + exprDegree b
  | .algBin .add _ a b => Nat.max (exprDegree a) (exprDegree b)
  | .algBin .sub _ a b => Nat.max (exprDegree a) (exprDegree b)

/-! ## 6. Machine State, Live Fiat-Shamir Sponge, Byte-Accurate Memory Widths, & Polarized `Term` -/

/-- Exact byte-granularity width for machine loads and stores (`1, 2, 4, 8` bytes). -/
inductive ByteWidth where
  | b1 | b2 | b4 | b8
  deriving DecidableEq, Repr, Inhabited

namespace ByteWidth

@[expose] def byteCount : ByteWidth → Nat
  | .b1 => 1 | .b2 => 2 | .b4 => 4 | .b8 => 8

@[expose] def maskWord64 (bw : ByteWidth) (v : BitVec 64) : BitVec 64 :=
  match bw with
  | .b1 => v &&& 0xff#64
  | .b2 => v &&& 0xffff#64
  | .b4 => v &&& 0xffffffff#64
  | .b8 => v

end ByteWidth

/-- Recorded memory access event for Constant-Time / DOIT and TLB equivalence proofs. -/
structure MemAccess where
  space     : Nat
  addr      : BitVec 64
  byteCount : Nat
  isWrite   : Bool
  deriving DecidableEq, Repr

/-- Syntactically computed hardware leakage / side-channel observation trace. -/
structure StepObs where
  memAccesses     : List MemAccess
  pcTrace         : List (BitVec 64)
  transcriptCount : Nat
  secretDepBranch : Bool
  deriving DecidableEq, Repr

namespace StepObs

@[expose] def empty : StepObs :=
  { memAccesses := [], pcTrace := [], transcriptCount := 0, secretDepBranch := false }

@[expose] def append (o₁ o₂ : StepObs) : StepObs :=
  { memAccesses     := o₁.memAccesses ++ o₂.memAccesses
    pcTrace         := o₁.pcTrace ++ o₂.pcTrace
    transcriptCount := o₁.transcriptCount + o₂.transcriptCount
    secretDepBranch := o₁.secretDepBranch || o₂.secretDepBranch }

/-- Hardware Data-Operand Independent Timing (`DOIT`) safety is computed from actual branch
secrecy labels rather than an asserted flag. -/
@[expose] def isDoitSafe (o : StepObs) : Bool :=
  !o.secretDepBranch

end StepObs

/-- Default deterministic transcript sponge folding absorbed words and squeeze cursor. -/
@[expose] def defaultSponge (transcript : List UInt64) (cursor : Nat) : UInt64 :=
  let init : UInt64 := (0x243f6a8885a308d3 : UInt64) ^^^ UInt64.ofNat cursor
  let acc : UInt64 := transcript.foldl (fun (s : UInt64) (w : UInt64) =>
    let x : UInt64 := (s ^^^ w) * (0x9e3779b97f4a7c15 : UInt64)
    x ^^^ (x >>> 29)) init
  let fin : UInt64 := (acc ^^^ UInt64.ofNat transcript.length) * (0xbf58476d1ce4e5b9 : UInt64)
  fin ^^^ (fin >>> 31)

/-- Unified operational machine & live Fiat-Shamir transcript state:
`sponge` derives squeezed challenges directly from `transcript` and `squeezeCursor`. -/
structure MachineState where
  pc            : BitVec 64
  regs          : Nat → BitVec 64
  mem           : Nat → BitVec 64 → BitVec 64
  transcript    : List UInt64
  sponge        : List UInt64 → Nat → UInt64 := defaultSponge
  squeezeCursor : Nat
  meter         : Nat

inductive TrapReason where
  | capFault
  | outOfMeter
  | outOfFuel
  | duplicateWrite
  | cutDemandMismatch
  deriving DecidableEq, Repr

inductive StepOutcome (α : Type) where
  | ok (val : α) (st : MachineState)
  | trapped (reason : TrapReason) (st : MachineState)

/-- Simultaneous register/PC/memory commit batch evaluated against the pre-state snapshot. -/
inductive RegWriteBatch (Sig : AlgSig) (Φ : List (Ty Sig × SecrecyLabel)) :
    List (BindEntry Sig) → Type where
  | nil {Δ} (u : UnusedCtx Δ) : RegWriteBatch Sig Φ Δ
  | cons {Δ₁ Δ₂ Δ sec} (regId : Nat) (sp : SplitCtx Δ₁ Δ₂ Δ)
      (val : Expr Sig Φ Δ₁ (.word 64) sec)
      (rest : RegWriteBatch Sig Φ Δ₂) : RegWriteBatch Sig Φ Δ

@[expose] def regWriteIds {Sig : AlgSig} {Φ} : {Δ : List (BindEntry Sig)} → RegWriteBatch Sig Φ Δ → List Nat
  | _, .nil _ => []
  | _, .cons regId _ _ rest => regId :: regWriteIds rest

@[expose] def listNodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listNodupNat xs

/-- Polarized effectful, machine, and multi-regime normal form
`(Φ ; Δ) ⊢[phaseIn ↝ phaseOut] t : ty @ sec`. -/
inductive Term (Sig : AlgSig) :
    List (Ty Sig × SecrecyLabel) → List (BindEntry Sig) → Nat → Nat → Ty Sig → SecrecyLabel → Type where
  | ret {Φ Δ pIn pOut ty sec} (hPhase : pIn ≤ pOut)
      (e : Expr Sig Φ Δ ty sec) :
      Term Sig Φ Δ pIn pOut ty sec
  | letNeed {Φ Δ₁ Δ₂ Δ pIn pOut a b secA sec}
      (g : FIPGrade) (hg : g ≠ .zero ∧ g ≠ .bot)
      (sp : SplitCtx Δ₁ Δ₂ Δ)
      (rhs : Expr Sig Φ Δ₁ a secA)
      (body : Term Sig Φ (⟨a, g, secA⟩ :: Δ₂) pIn pOut b sec) :
      Term Sig Φ Δ pIn pOut b sec
  | letPhi {Φ Δ₁ Δ₂ Δ pIn pMid pOut a b sec}
      (sp : SplitCtx Δ₁ Δ₂ Δ)
      (rhs : Term Sig Φ Δ₁ pIn pMid a .pub)
      (body : Term Sig ((a, .pub) :: Φ) Δ₂ pMid pOut b sec) :
      Term Sig Φ Δ pIn pOut b sec
  | letPair {Φ Δ₁ Δ₂ Δ pIn pOut a₁ a₂ b secP sec}
      (g₁ g₂ : FIPGrade) (hg₁ : g₁ ≠ .bot) (hg₂ : g₂ ≠ .bot)
      (sp : SplitCtx Δ₁ Δ₂ Δ)
      (scrut : Expr Sig Φ Δ₁ (.prod a₁ a₂) secP)
      (body : Term Sig Φ (⟨a₁, g₁, secP⟩ :: ⟨a₂, g₂, secP⟩ :: Δ₂) pIn pOut b sec) :
      Term Sig Φ Δ pIn pOut b sec
  | shiftCommit {Φ Δ₁ Δ₂ Δ pIn pOut a b secA sec}
      (holder : CommitHolder) (tagWord : UInt64)
      (g : FIPGrade) (hg : g ≠ .zero ∧ g ≠ .bot)
      (sp : SplitCtx Δ₁ Δ₂ Δ)
      (rhs : Expr Sig Φ Δ₁ a secA)
      (body : Term Sig Φ (⟨.downPos a, g, secA⟩ :: Δ₂) pIn pOut b sec) :
      Term Sig Φ Δ pIn pOut b sec
  | squeezeChallenge {Φ Δ pIn pMid pOut b sec}
      (r : Sig.Regime) (hAdvance : pIn < pMid)
      (decode : UInt64 → Sig.Carrier r)
      (body : Term Sig ((.alg r, .pub) :: Φ) Δ pMid pOut b sec) :
      Term Sig Φ Δ pIn pOut b sec
  | readReg {Φ Δ pIn pOut b sec}
      (regId : Nat) (g : FIPGrade) (hg : g ≠ .zero ∧ g ≠ .bot)
      (body : Term Sig Φ (⟨.word 64, g, .pub⟩ :: Δ) pIn pOut b sec) :
      Term Sig Φ Δ pIn pOut b sec
  | readPc {Φ Δ pIn pOut b sec}
      (g : FIPGrade) (hg : g ≠ .zero ∧ g ≠ .bot)
      (body : Term Sig Φ (⟨.addr, g, .pub⟩ :: Δ) pIn pOut b sec) :
      Term Sig Φ Δ pIn pOut b sec
  | memLoad {Φ Δ₁ Δ₂ Δ pIn pOut b sec}
      (space : Nat) (width : ByteWidth)
      (g : FIPGrade) (hg : g ≠ .zero ∧ g ≠ .bot)
      (sp : SplitCtx Δ₁ Δ₂ Δ)
      (addr : Expr Sig Φ Δ₁ .addr .pub)
      (body : Term Sig Φ (⟨.word 64, g, .pub⟩ :: Δ₂) pIn pOut b sec) :
      Term Sig Φ Δ pIn pOut b sec
  | memStore {Φ Δ₁ Δ₂ Δ₁₂ Δ₃ Δ pIn pOut b secV sec}
      (space : Nat) (width : ByteWidth)
      (spAddrVal : SplitCtx Δ₁ Δ₂ Δ₁₂)
      (spRest : SplitCtx Δ₁₂ Δ₃ Δ)
      (addr : Expr Sig Φ Δ₁ .addr .pub)
      (val : Expr Sig Φ Δ₂ (.word 64) secV)
      (body : Term Sig Φ Δ₃ pIn pOut b sec) :
      Term Sig Φ Δ pIn pOut b sec
  | specCapCheck {Φ Δ₁ Δ₂ Δ pIn pOut b sec}
      (expectedBank : Nat) (requiredRights : UInt8)
      (sp : SplitCtx Δ₁ Δ₂ Δ)
      (cap : Expr Sig Φ Δ₁ .cap .pub)
      (onPass : Term Sig Φ Δ₂ pIn pOut b sec) :
      Term Sig Φ Δ pIn pOut b sec
  | parCommit {Φ Δ₁ Δ₂ Δ₁₂ Δ₃ Δ pIn pOut b sec}
      (spRegsPc : SplitCtx Δ₁ Δ₂ Δ₁₂)
      (spRest : SplitCtx Δ₁₂ Δ₃ Δ)
      (regWrites : RegWriteBatch Sig Φ Δ₁)
      (nextPc : Option (Expr Sig Φ Δ₂ .addr .pub))
      (unusedPc : nextPc.isNone = true → UnusedCtx Δ₂)
      (body : Term Sig Φ Δ₃ pIn pOut b sec) :
      Term Sig Φ Δ pIn pOut b sec
  | gammaMux {Φ Δ₁ Δ₂ Δ pIn pOut b secCond sec}
      (sp : SplitCtx Δ₁ Δ₂ Δ)
      (cond : Expr Sig Φ Δ₁ .bool secCond)
      (thenBr : Term Sig Φ Δ₂ pIn pOut b sec)
      (elseBr : Term Sig Φ Δ₂ pIn pOut b sec) :
      Term Sig Φ Δ pIn pOut b sec
  | thetaLoop {Φ Δ₁ Δ₂ Δ pIn pOut a b c sec}
      (fuel : Nat)
      (sp : SplitCtx Δ₁ Δ₂ Δ)
      (init : Expr Sig Φ Δ₁ a sec)
      (step : Term Sig Φ [⟨a, .lin, sec⟩] pIn pIn (.sum a b) sec)
      (cont : Term Sig Φ (⟨b, .lin, sec⟩ :: Δ₂) pIn pOut c sec) :
      Term Sig Φ Δ pIn pOut c sec
  | bridgeCut {Φ Δ₁ Δ₂ Δ pIn pOut w b secB sec}
      (r₁ r₂ : Sig.Regime)
      (g₁ g₂ : FIPGrade) (hg₁ : g₁ ≠ .zero ∧ g₁ ≠ .bot) (hg₂ : g₂ ≠ .zero ∧ g₂ ≠ .bot)
      (sp : SplitCtx Δ₁ Δ₂ Δ)
      (bits : Expr Sig Φ Δ₁ (.word w) secB)
      (body : Term Sig Φ (⟨.alg r₁, g₁, secB⟩ :: ⟨.alg r₂, g₂, secB⟩ :: Δ₂) pIn pOut b sec) :
      Term Sig Φ Δ pIn pOut b sec
  | parkCut {Φ Δ pIn pOut posA sec}
      (slotIdx gen demandTag : Nat) (negDemand : Ty Sig)
      (expectedPlug : Option negDemand.denote) (demandWords : Option (List UInt64))
      (hPhase : pIn ≤ pOut)
      (posWitness : Expr Sig Φ Δ posA sec) :
      Term Sig Φ Δ pIn pOut (.coCut posA negDemand) sec
  | fillCut {Φ Δ₁ Δ₂ Δ₃ Δ₂₃ Δ pIn pOut posA negB outTy sec}
      (g₁ g₂ : FIPGrade) (hg₁ : g₁ ≠ .zero ∧ g₁ ≠ .bot) (hg₂ : g₂ ≠ .zero ∧ g₂ ≠ .bot)
      (sp₁ : SplitCtx Δ₁ Δ₂₃ Δ)
      (sp₂ : SplitCtx Δ₂ Δ₃ Δ₂₃)
      (half : Expr Sig Φ Δ₁ (.coCut posA negB) sec)
      (plug : Expr Sig Φ Δ₂ negB sec)
      (resumeBody : Term Sig Φ (⟨posA, g₁, sec⟩ :: ⟨negB, g₂, sec⟩ :: Δ₃) pIn pOut outTy sec) :
      Term Sig Φ Δ pIn pOut outTy sec

/-! ## 7. Three Folds Over One Normal Form: `evalSem`, `costDynamicWcet`, `costStaticCircuit` -/

@[expose] def evalRegWriteBatch {Sig : AlgSig} {Φ} (φ : PhiEnv Φ) :
    {Δ : List (BindEntry Sig)} → DeltaEnv Δ → RegWriteBatch Sig Φ Δ → List (Nat × BitVec 64)
  | _, _, .nil _ => []
  | _, δ, .cons regId sp val rest =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    (regId, evalExpr φ δ₁ val) :: evalRegWriteBatch φ δ₂ rest

@[expose] def applyRegUpdates (base : Nat → BitVec 64) : List (Nat × BitVec 64) → (Nat → BitVec 64)
  | [] => base
  | (r, v) :: rest =>
    let next := applyRegUpdates base rest
    fun q => if q == r then v else next q

/-- Structurally recursive loop driver for `thetaLoop` (`0` `WellFounded.fix` WHNF overhead). -/
@[expose] def runThetaLoop {A B C : Type}
    (stepFn : A → MachineState → StepOutcome (Sum A B) × StepObs)
    (contFn : B → MachineState → StepOutcome C × StepObs) :
    Nat → A → MachineState → StepOutcome C × StepObs
  | 0, _, curSt => (.trapped .outOfFuel curSt, StepObs.empty)
  | k + 1, acc, curSt =>
    let (stepOut, stepObs) := stepFn acc curSt
    match stepOut with
    | .trapped r sTr => (.trapped r sTr, stepObs)
    | .ok (.inl nextAcc) sNext =>
      let (recOut, recObs) := runThetaLoop stepFn contFn k nextAcc sNext
      (recOut, StepObs.append stepObs recObs)
    | .ok (.inr doneVal) sDone =>
      let (kOut, kObs) := contFn doneVal sDone
      (kOut, StepObs.append stepObs kObs)

/-- Domain-separation marker word absorbed into `st.transcript` on every `squeezeChallenge`. -/
@[expose] def squeezeDomainMarker (cursor : Nat) : UInt64 :=
  0x53515545455a4500 ^^^ UInt64.ofNat cursor

/-- Fold 1 (`evalSem`): total operational semantics producing `StepOutcome × StepObs`. -/
@[expose] def evalSem {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel}
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) :
    Term Sig Φ Δ pIn pOut ty sec → StepOutcome ty.denote × StepObs
  | .ret _ e =>
    (.ok (evalExpr φ δ e) st, StepObs.empty)
  | .letNeed (a := a) (secA := secA) g _ sp rhs body =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let v := evalExpr φ δ₁ rhs
    evalSem φ (.cons (mkEntryVal (ty := a) (sec := secA) g v) δ₂) st body
  | .letPhi (a := a) sp rhs body =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let (out1, obs1) := evalSem φ δ₁ st rhs
    match out1 with
    | .trapped reason stTr => (.trapped reason stTr, obs1)
    | .ok v stMid =>
      let (out2, obs2) := evalSem (PhiEnv.cons (ty := a) (sec := .pub) v φ) δ₂ stMid body
      (out2, StepObs.append obs1 obs2)
  | .letPair (a₁ := a₁) (a₂ := a₂) (secP := secP) g₁ g₂ _ _ sp scrut body =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let (v₁, v₂) := evalExpr φ δ₁ scrut
    evalSem φ (.cons (mkEntryVal (ty := a₁) (sec := secP) g₁ v₁)
      (.cons (mkEntryVal (ty := a₂) (sec := secP) g₂ v₂) δ₂)) st body
  | .shiftCommit (a := a) (secA := secA) _ tagWord g _ sp rhs body =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let v := evalExpr φ δ₁ rhs
    let cell : CommittedCell a.denote := { val := v, phase := pIn }
    let absorbed := tagWord :: UInt64.ofNat pIn :: a.encodeWords v
    let st' := { st with transcript := st.transcript ++ absorbed }
    let (out, obs) := evalSem φ (.cons (mkEntryVal (ty := .downPos a) (sec := secA) g cell) δ₂) st' body
    (out, StepObs.append { StepObs.empty with transcriptCount := absorbed.length } obs)
  | .squeezeChallenge r _ decode body =>
    let raw := st.sponge st.transcript st.squeezeCursor
    let ch : (Ty.alg r).denote := decode raw
    let marker := squeezeDomainMarker st.squeezeCursor
    let st' :=
      { st with
        transcript    := st.transcript ++ [marker, raw]
        squeezeCursor := st.squeezeCursor + 1 }
    let (out, obs) := evalSem (PhiEnv.cons (ty := .alg r) (sec := .pub) ch φ) δ st' body
    (out, StepObs.append { StepObs.empty with transcriptCount := 2 } obs)
  | .readReg regId g _ body =>
    let v : (Ty.word 64).denote := st.regs regId
    evalSem φ (.cons (mkEntryVal (ty := .word 64) (sec := .pub) g v) δ) st body
  | .readPc g _ body =>
    let p : (Ty.addr (Sig := Sig)).denote := st.pc
    evalSem φ (.cons (mkEntryVal (ty := .addr) (sec := .pub) g p) δ) st body
  | .memLoad space width g _ sp addr body =>
    if st.meter == 0 then
      (.trapped .outOfMeter st, StepObs.empty)
    else
      let (δ₁, δ₂) := splitDeltaEnv sp δ
      let a := evalExpr φ δ₁ addr
      let loaded : (Ty.word 64).denote := width.maskWord64 (st.mem space a)
      let st' := { st with meter := st.meter - 1 }
      let ev : MemAccess := { space := space, addr := a, byteCount := width.byteCount, isWrite := false }
      let (out, obs) := evalSem φ (.cons (mkEntryVal (ty := .word 64) (sec := .pub) g loaded) δ₂) st' body
      (out, StepObs.append { StepObs.empty with memAccesses := [ev] } obs)
  | .memStore space width spAV spRest addr val body =>
    if st.meter == 0 then
      (.trapped .outOfMeter st, StepObs.empty)
    else
      let (δAV, δ₃) := splitDeltaEnv spRest δ
      let (δ₁, δ₂) := splitDeltaEnv spAV δAV
      let a := evalExpr φ δ₁ addr
      let wVal := width.maskWord64 (evalExpr φ δ₂ val)
      let mem' : Nat → BitVec 64 → BitVec 64 :=
        fun spc adr => if spc == space && adr == a then wVal else st.mem spc adr
      let st' := { st with mem := mem', meter := st.meter - 1 }
      let ev : MemAccess := { space := space, addr := a, byteCount := width.byteCount, isWrite := true }
      let (out, obs) := evalSem φ δ₃ st' body
      (out, StepObs.append { StepObs.empty with memAccesses := [ev] } obs)
  | .specCapCheck expectedBank requiredRights sp cap onPass =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let c := evalExpr φ δ₁ cap
    if c.bankId == expectedBank && (u8And c.rightsBits requiredRights == requiredRights) then
      evalSem φ δ₂ st onPass
    else
      (.trapped .capFault st, StepObs.empty)
  | .parCommit spRP spRest regWrites nextPc _ body =>
    let (δRP, δ₃) := splitDeltaEnv spRest δ
    let (δ₁, δ₂) := splitDeltaEnv spRP δRP
    if !(listNodupNat (regWriteIds regWrites)) then
      (.trapped .duplicateWrite st, StepObs.empty)
    else
      let updates := evalRegWriteBatch φ δ₁ regWrites
      let regs' := applyRegUpdates st.regs updates
      let (pc', pcLog) :=
        match nextPc with
        | none => (st.pc, [])
        | some pcExpr =>
          let p := evalExpr φ δ₂ pcExpr
          (p, [p])
      let st' := { st with regs := regs', pc := pc' }
      let (out, obs) := evalSem φ δ₃ st' body
      (out, StepObs.append { StepObs.empty with pcTrace := pcLog } obs)
  | .gammaMux (secCond := secCond) sp cond thenBr elseBr =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let b : Bool := evalExpr φ δ₁ cond
    let branchObs : StepObs := { StepObs.empty with secretDepBranch := (secCond == .hid) }
    let (out, obs) := if b then evalSem φ δ₂ st thenBr else evalSem φ δ₂ st elseBr
    (out, StepObs.append branchObs obs)
  | .thetaLoop (a := a) (b := bTy) (sec := sec) fuel sp init step cont =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let initVal := evalExpr φ δ₁ init
    runThetaLoop
      (fun acc curSt =>
        evalSem φ (.cons (mkEntryVal (ty := a) (sec := sec) .lin acc) .nil) curSt step)
      (fun doneVal sDone =>
        evalSem φ (.cons (mkEntryVal (ty := bTy) (sec := sec) .lin doneVal) δ₂) sDone cont)
      fuel initVal st
  | .bridgeCut (secB := secB) r₁ r₂ g₁ g₂ _ _ sp bits body =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let bv := evalExpr φ δ₁ bits
    let v₁ : (Ty.alg r₁).denote := embedBitVec (Sig.ring r₁) bv
    let v₂ : (Ty.alg r₂).denote := embedBitVec (Sig.ring r₂) bv
    evalSem φ (.cons (mkEntryVal (ty := .alg r₁) (sec := secB) g₁ v₁)
      (.cons (mkEntryVal (ty := .alg r₂) (sec := secB) g₂ v₂) δ₂)) st body
  | .parkCut slotIdx gen demandTag _ expectedPlug demandWords _ posWitness =>
    let v := evalExpr φ δ posWitness
    (.ok { slotIdx := slotIdx
           gen := gen
           payload := v
           demandTag := demandTag
           expectedPlug := expectedPlug
           demandWords := demandWords } st, StepObs.empty)
  | .fillCut (posA := posA) (negB := negB) g₁ g₂ _ _ sp₁ sp₂ half plug resumeBody =>
    let (δ₁, δ₂₃) := splitDeltaEnv sp₁ δ
    let (δ₂, δ₃) := splitDeltaEnv sp₂ δ₂₃
    let parked := evalExpr φ δ₁ half
    let plugged := evalExpr φ δ₂ plug
    if parked.satisfiesDemand (posA := posA) (negB := negB) plugged then
      evalSem φ (.cons (mkEntryVal (ty := posA) (sec := sec) g₁ parked.payload)
        (.cons (mkEntryVal (ty := negB) (sec := sec) g₂ plugged) δ₃)) st resumeBody
    else
      (.trapped .cutDemandMismatch st, StepObs.empty)

/-- Fold 2 (`costDynamicWcet`): worst-case dynamic execution budget (`gammaMux = max`). -/
@[expose] def costDynamicWcet {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel} :
    Term Sig Φ Δ pIn pOut ty sec → Nat
  | .ret _ _ => 1
  | .letNeed _ _ _ _ body => 1 + costDynamicWcet body
  | .letPhi _ rhs body => costDynamicWcet rhs + costDynamicWcet body
  | .letPair _ _ _ _ _ _ body => 1 + costDynamicWcet body
  | .shiftCommit _ _ _ _ _ _ body => 2 + costDynamicWcet body
  | .squeezeChallenge _ _ _ body => 2 + costDynamicWcet body
  | .readReg _ _ _ body => 1 + costDynamicWcet body
  | .readPc _ _ body => 1 + costDynamicWcet body
  | .memLoad _ _ _ _ _ _ body => 4 + costDynamicWcet body
  | .memStore _ _ _ _ _ _ body => 4 + costDynamicWcet body
  | .specCapCheck _ _ _ _ onPass => 1 + costDynamicWcet onPass
  | .parCommit _ _ regWrites _ _ body => (regWriteIds regWrites).length + 1 + costDynamicWcet body
  | .gammaMux _ _ thenBr elseBr =>
    1 + Nat.max (costDynamicWcet thenBr) (costDynamicWcet elseBr)
  | .thetaLoop fuel _ _ step cont =>
    fuel * costDynamicWcet step + costDynamicWcet cont
  | .bridgeCut _ _ _ _ _ _ _ _ body => 2 + costDynamicWcet body
  | .parkCut _ _ _ _ _ _ _ _ => 1
  | .fillCut _ _ _ _ _ _ _ _ resumeBody => 2 + costDynamicWcet resumeBody

/-- Static circuit & accumulator cost profile (`gammaMux = sum`). -/
structure CircuitMetrics where
  committedCells     : Nat
  maxDegree          : Nat
  lookupPorts        : Nat
  bridgeCuts         : Nat
  transcriptSqueezes : Nat
  deriving DecidableEq, Repr, Inhabited

namespace CircuitMetrics

@[expose] def zero : CircuitMetrics := ⟨0, 1, 0, 0, 0⟩

@[expose] def seq (a b : CircuitMetrics) : CircuitMetrics :=
  { committedCells     := a.committedCells + b.committedCells
    maxDegree          := Nat.max a.maxDegree b.maxDegree
    lookupPorts        := a.lookupPorts + b.lookupPorts
    bridgeCuts         := a.bridgeCuts + b.bridgeCuts
    transcriptSqueezes := a.transcriptSqueezes + b.transcriptSqueezes }

end CircuitMetrics

/-- Fold 3 (`costStaticCircuit`): static committed cells, degree, lookup ports, and cospan cuts.
Crucially, `.shiftCommit` accounts for `Nat.max 1 (exprDegree rhs)` (the degree of the commitment
constraint `cell = rhs`) while binding the committed cell at degree `1` in `body`! -/
@[expose] def costStaticCircuit {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel} :
    Term Sig Φ Δ pIn pOut ty sec → CircuitMetrics
  | .ret _ e => { CircuitMetrics.zero with maxDegree := exprDegree e }
  | .letNeed _ _ _ rhs body =>
    CircuitMetrics.seq { CircuitMetrics.zero with maxDegree := exprDegree rhs } (costStaticCircuit body)
  | .letPhi _ rhs body =>
    CircuitMetrics.seq (costStaticCircuit rhs) (costStaticCircuit body)
  | .letPair _ _ _ _ _ scrut body =>
    CircuitMetrics.seq { CircuitMetrics.zero with maxDegree := exprDegree scrut } (costStaticCircuit body)
  | .shiftCommit _ _ _ _ _ rhs body =>
    CircuitMetrics.seq
      { committedCells     := 1
        maxDegree          := Nat.max 1 (exprDegree rhs)
        lookupPorts        := 0
        bridgeCuts         := 0
        transcriptSqueezes := 0 }
      (costStaticCircuit body)
  | .squeezeChallenge _ _ _ body =>
    CircuitMetrics.seq { CircuitMetrics.zero with transcriptSqueezes := 1 } (costStaticCircuit body)
  | .readReg _ _ _ body =>
    CircuitMetrics.seq { CircuitMetrics.zero with lookupPorts := 1 } (costStaticCircuit body)
  | .readPc _ _ body => costStaticCircuit body
  | .memLoad _ _ _ _ _ _ body =>
    CircuitMetrics.seq { CircuitMetrics.zero with lookupPorts := 1 } (costStaticCircuit body)
  | .memStore _ _ _ _ _ _ body =>
    CircuitMetrics.seq { CircuitMetrics.zero with lookupPorts := 1 } (costStaticCircuit body)
  | .specCapCheck _ _ _ _ onPass => costStaticCircuit onPass
  | .parCommit _ _ regWrites _ _ body =>
    CircuitMetrics.seq { CircuitMetrics.zero with lookupPorts := (regWriteIds regWrites).length }
      (costStaticCircuit body)
  | .gammaMux _ _ thenBr elseBr =>
    CircuitMetrics.seq (costStaticCircuit thenBr) (costStaticCircuit elseBr)
  | .thetaLoop fuel _ _ step cont =>
    let ms := costStaticCircuit step
    let looped : CircuitMetrics :=
      { committedCells     := fuel * ms.committedCells
        maxDegree          := ms.maxDegree
        lookupPorts        := fuel * ms.lookupPorts
        bridgeCuts         := fuel * ms.bridgeCuts
        transcriptSqueezes := fuel * ms.transcriptSqueezes }
    CircuitMetrics.seq looped (costStaticCircuit cont)
  | .bridgeCut _ _ _ _ _ _ _ _ body =>
    CircuitMetrics.seq { CircuitMetrics.zero with bridgeCuts := 1 } (costStaticCircuit body)
  | .parkCut _ _ _ _ _ _ _ e => { CircuitMetrics.zero with maxDegree := exprDegree e }
  | .fillCut _ _ _ _ _ _ _ _ resumeBody => costStaticCircuit resumeBody

/-- Derive a unified 3-tier `CostVector3` directly from a `Term`'s dynamic and static folds. -/
@[expose] def termCostVector3 {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel}
    (t : Term Sig Φ Δ pIn pOut ty sec) : CostVector3 :=
  let wcet := costDynamicWcet t
  let cm   := costStaticCircuit t
  { clearOps   := wcet
    theoryOps  := cm.committedCells + cm.lookupPorts + cm.bridgeCuts + cm.transcriptSqueezes
    implCycles := wcet * 4 + cm.committedCells * 16 + cm.maxDegree * 2 }

/-! ## 8. Mechanized Metatheorems: Transcript Binding, Degree Honesty, Squash Safety, & Noninterference -/

/-- **Live Fiat-Shamir Transcript Binding (`shiftCommit_transcript_determines_challenge`):**
Two committed values with distinct `a.encodeWords` produce strictly distinct transcripts after
`.shiftCommit` and, under any collision-free/distinguishing `st.sponge` and injective `decode`,
strictly distinct squeezed challenges in `.squeezeChallenge`. -/
theorem shiftCommit_transcript_determines_challenge {Sig : AlgSig}
    {Φ : List (Ty Sig × SecrecyLabel)} {pIn pOut : Nat}
    {a : Ty Sig} {r : Sig.Regime}
    (holder : CommitHolder) (tagWord : UInt64)
    (hAdv : pIn < pOut) (decode : UInt64 → Sig.Carrier r)
    (e₁ e₂ : Expr Sig Φ [] a .pub)
    (φ : PhiEnv Φ) (st : MachineState)
    (hDistinctWords : a.encodeWords (evalExpr φ .nil e₁) ≠ a.encodeWords (evalExpr φ .nil e₂))
    (hSpongeInj : ∀ t₁ t₂, t₁ ≠ t₂ → st.sponge t₁ st.squeezeCursor ≠ st.sponge t₂ st.squeezeCursor)
    (hDecodeInj : ∀ u₁ u₂, decode u₁ = decode u₂ → u₁ = u₂) :
    let mkTerm (e : Expr Sig Φ [] a .pub) : Term Sig Φ [] pIn pOut (.alg r) .pub :=
      .shiftCommit holder tagWord .omega ⟨by decide, by decide⟩ .nil e
        (.squeezeChallenge r hAdv decode
          (.ret (Nat.le_refl pOut) (.phiVar (.here rfl) (.cons rfl .nil))))
    match (evalSem φ .nil st (mkTerm e₁)).1, (evalSem φ .nil st (mkTerm e₂)).1 with
    | .ok ch₁ st₁, .ok ch₂ st₂ => st₁.transcript ≠ st₂.transcript ∧ ch₁ ≠ ch₂
    | _, _ => False := by
  intro mkTerm
  dsimp only [mkTerm, evalSem, splitDeltaEnv, lookupPhi]
  let t₁ := st.transcript ++ (tagWord :: UInt64.ofNat pIn :: a.encodeWords (evalExpr φ .nil e₁))
  let t₂ := st.transcript ++ (tagWord :: UInt64.ofNat pIn :: a.encodeWords (evalExpr φ .nil e₂))
  have hTransNe : t₁ ≠ t₂ := by
    intro hEq
    have hTail := List.append_cancel_left hEq
    injection hTail with _ hTail2
    injection hTail2 with _ hWordsEq
    exact hDistinctWords hWordsEq
  have hRawNe : st.sponge t₁ st.squeezeCursor ≠ st.sponge t₂ st.squeezeCursor :=
    hSpongeInj t₁ t₂ hTransNe
  have hChNe : decode (st.sponge t₁ st.squeezeCursor) ≠ decode (st.sponge t₂ st.squeezeCursor) :=
    fun hEq => hRawNe (hDecodeInj _ _ hEq)
  refine ⟨?_, hChNe⟩
  intro hPostEq
  have hRev := congrArg List.reverse hPostEq
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append] at hRev
  injection hRev with hRawEq _
  exact hRawNe hRawEq

/-- **Degree-Preserving `shiftCommit` (`shiftCommit_preserves_rhs_degree`):**
Committing a high-degree `rhs` in `.shiftCommit` never masks its degree down to `1`:
`exprDegree rhs ≤ (costStaticCircuit (.shiftCommit ... rhs body)).maxDegree`. -/
theorem shiftCommit_preserves_rhs_degree {Sig : AlgSig}
    {Φ : List (Ty Sig × SecrecyLabel)} {Δ₁ Δ₂ Δ : List (BindEntry Sig)}
    {pIn pOut : Nat} {a b : Ty Sig} {secA sec : SecrecyLabel}
    (holder : CommitHolder) (tagWord : UInt64)
    (g : FIPGrade) (hg : g ≠ .zero ∧ g ≠ .bot)
    (sp : SplitCtx Δ₁ Δ₂ Δ)
    (rhs : Expr Sig Φ Δ₁ a secA)
    (body : Term Sig Φ (⟨.downPos a, g, secA⟩ :: Δ₂) pIn pOut b sec) :
    exprDegree rhs ≤
      (costStaticCircuit (.shiftCommit holder tagWord g hg sp rhs body)).maxDegree := by
  simp only [costStaticCircuit, CircuitMetrics.seq]
  exact Nat.le_trans (Nat.le_max_right 1 (exprDegree rhs))
    (Nat.le_max_left (Nat.max 1 (exprDegree rhs)) (costStaticCircuit body).maxDegree)

/-- **Upstream Capability Squash Theorem (`specCapCheck_squash_zero_mem`):**
Whenever a capability fails bank or rights verification in `specCapCheck`, execution traps
immediately with **`0` downstream memory accesses** (`obs.memAccesses = []`). -/
theorem specCapCheck_squash_zero_mem {Sig : AlgSig}
    {Φ : List (Ty Sig × SecrecyLabel)} {Δ₁ Δ₂ Δ : List (BindEntry Sig)}
    {pIn pOut : Nat} {b : Ty Sig} {sec : SecrecyLabel}
    (expectedBank : Nat) (requiredRights : UInt8)
    (sp : SplitCtx Δ₁ Δ₂ Δ)
    (cap : Expr Sig Φ Δ₁ .cap .pub)
    (onPass : Term Sig Φ Δ₂ pIn pOut b sec)
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)
    (hFail : (let c := evalExpr φ (splitDeltaEnv sp δ).1 cap
              c.bankId == expectedBank && (u8And c.rightsBits requiredRights == requiredRights)) = false) :
    (evalSem φ δ st (.specCapCheck expectedBank requiredRights sp cap onPass)).2.memAccesses = [] := by
  simp only [evalSem]
  rw [hFail]
  rfl

/-- Public observational equivalence of two `PhiEnv`s (agreeing on `.pub` slots, arbitrary on `.hid`). -/
@[expose] def PhiPubEq {Sig : AlgSig} :
    {Φ : List (Ty Sig × SecrecyLabel)} → PhiEnv Φ → PhiEnv Φ → Prop
  | [], .nil, .nil => True
  | (_, .pub) :: _, .cons v₁ r₁, .cons v₂ r₂ => v₁ = v₂ ∧ PhiPubEq r₁ r₂
  | (_, .hid) :: _, .cons _ r₁, .cons _ r₂ => PhiPubEq r₁ r₂

/-- Public observational equivalence of two `DeltaEnv`s (agreeing on `.pub` slots, arbitrary on `.hid`). -/
@[expose] def DeltaPubEq {Sig : AlgSig} :
    {Δ : List (BindEntry Sig)} → DeltaEnv Δ → DeltaEnv Δ → Prop
  | [], .nil, .nil => True
  | ⟨_, _, .pub⟩ :: _, .cons v₁ r₁, .cons v₂ r₂ => v₁ = v₂ ∧ DeltaPubEq r₁ r₂
  | ⟨_, _, .hid⟩ :: _, .cons _ r₁, .cons _ r₂ => DeltaPubEq r₁ r₂

private theorem lookupPhi_pub_eq {Sig : AlgSig} :
    {Φ : List (Ty Sig × SecrecyLabel)} → {ty : Ty Sig} →
    (φ₁ φ₂ : PhiEnv Φ) → PhiPubEq φ₁ φ₂ →
    (v : PhiVar Φ ty .pub) → lookupPhi φ₁ v = lookupPhi φ₂ v
  | (_, .pub) :: _, _, .cons _ _, .cons _ _, hφ, .here _ => hφ.1
  | (_, .hid) :: _, _, .cons _ _, .cons _ _, _, .here hSec => by cases hSec
  | (_, .pub) :: _, _, .cons _ r₁, .cons _ r₂, hφ, .there v =>
    lookupPhi_pub_eq r₁ r₂ hφ.2 v
  | (_, .hid) :: _, _, .cons _ r₁, .cons _ r₂, hRest, .there v =>
    lookupPhi_pub_eq r₁ r₂ hRest v

private theorem lookupDelta_pub_eq {Sig : AlgSig} :
    {Δ : List (BindEntry Sig)} → {ty : Ty Sig} →
    (δ₁ δ₂ : DeltaEnv Δ) → DeltaPubEq δ₁ δ₂ →
    (v : DeltaVar Δ ty .pub) → lookupDelta δ₁ v = lookupDelta δ₂ v
  | ⟨_, _, .pub⟩ :: _, _, .cons _ _, .cons _ _, hδ, .here _ _ _ => by
    obtain ⟨hEq, _⟩ := hδ
    subst hEq; rfl
  | ⟨_, _, .hid⟩ :: _, _, .cons _ _, .cons _ _, _, .here _ hSec _ => by
    cases hSec
  | ⟨_, _, .pub⟩ :: _, _, .cons _ r₁, .cons _ r₂, hδ, .there _ v =>
    lookupDelta_pub_eq r₁ r₂ hδ.2 v
  | ⟨_, _, .hid⟩ :: _, _, .cons _ r₁, .cons _ r₂, hRest, .there _ v =>
    lookupDelta_pub_eq r₁ r₂ hRest v

private theorem splitDeltaEnv_pub_eq {Sig : AlgSig} :
    {Δ₁ Δ₂ Δ : List (BindEntry Sig)} →
    (sp : SplitCtx Δ₁ Δ₂ Δ) → (δ₁ δ₂ : DeltaEnv Δ) →
    DeltaPubEq δ₁ δ₂ →
    DeltaPubEq (splitDeltaEnv sp δ₁).1 (splitDeltaEnv sp δ₂).1 ∧
    DeltaPubEq (splitDeltaEnv sp δ₁).2 (splitDeltaEnv sp δ₂).2
  | _, _, _, .nil, .nil, .nil, _ => ⟨trivial, trivial⟩
  | _, _, _, .cons (sec := .pub) hNb hSub rest, .cons v₁ r₁, .cons v₂ r₂, hδ => by
    obtain ⟨hV, hR⟩ := hδ
    subst hV
    obtain ⟨hL, hM⟩ := splitDeltaEnv_pub_eq rest r₁ r₂ hR
    exact ⟨⟨rfl, hL⟩, ⟨rfl, hM⟩⟩
  | _, _, _, .cons (sec := .hid) hNb hSub rest, .cons _ r₁, .cons _ r₂, hR =>
    splitDeltaEnv_pub_eq rest r₁ r₂ hR

/-- **Secrecy Noninterference (`secrecy_noninterference_expr`):**
Varying `.hid` secret witnesses in `Φ` or `Δ` has zero effect on any `.pub`-graded expression. -/
theorem secrecy_noninterference_expr {Sig : AlgSig}
    {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)} {ty : Ty Sig} :
    (e : Expr Sig Φ Δ ty .pub) →
    (φ₁ φ₂ : PhiEnv Φ) → PhiPubEq φ₁ φ₂ →
    (δ₁ δ₂ : DeltaEnv Δ) → DeltaPubEq δ₁ δ₂ →
    evalExpr φ₁ δ₁ e = evalExpr φ₂ δ₂ e
  | .litUnit _, _, _, _, _, _, _ => rfl
  | .litBool _ _, _, _, _, _, _, _ => rfl
  | .litWord _ _, _, _, _, _, _, _ => rfl
  | .litAddr _ _, _, _, _, _, _, _ => rfl
  | .litCap _ _, _, _, _, _, _, _ => rfl
  | .litAlg _ _ _, _, _, _, _, _, _ => rfl
  | .phiVar v _, φ₁, φ₂, hφ, _, _, _ => lookupPhi_pub_eq φ₁ φ₂ hφ v
  | .deltaVar v, _, _, _, δ₁, δ₂, hδ => lookupDelta_pub_eq δ₁ δ₂ hδ v
  | .weakenSec (s₁ := .pub) _ e, φ₁, φ₂, hφ, δ₁, δ₂, hδ =>
    secrecy_noninterference_expr e φ₁ φ₂ hφ δ₁ δ₂ hδ
  | .weakenSec (s₁ := .hid) hLe _, _, _, _, _, _, _ => by cases hLe
  | .bvBin op sp a b, φ₁, φ₂, hφ, δ₁, δ₂, hδ => by
    obtain ⟨hL, hR⟩ := splitDeltaEnv_pub_eq sp δ₁ δ₂ hδ
    simp only [evalExpr, secrecy_noninterference_expr a φ₁ φ₂ hφ _ _ hL,
      secrecy_noninterference_expr b φ₁ φ₂ hφ _ _ hR]; rfl
  | .bvUlt sp a b, φ₁, φ₂, hφ, δ₁, δ₂, hδ => by
    obtain ⟨hL, hR⟩ := splitDeltaEnv_pub_eq sp δ₁ δ₂ hδ
    simp only [evalExpr, secrecy_noninterference_expr a φ₁ φ₂ hφ _ _ hL,
      secrecy_noninterference_expr b φ₁ φ₂ hφ _ _ hR]; rfl
  | .addrOffset _ base, φ₁, φ₂, hφ, δ₁, δ₂, hδ => by
    simp only [evalExpr, secrecy_noninterference_expr base φ₁ φ₂ hφ δ₁ δ₂ hδ]; rfl
  | .algNeg e, φ₁, φ₂, hφ, δ₁, δ₂, hδ => by
    simp only [evalExpr, secrecy_noninterference_expr e φ₁ φ₂ hφ δ₁ δ₂ hδ]; rfl
  | .algScale _ e, φ₁, φ₂, hφ, δ₁, δ₂, hδ => by
    simp only [evalExpr, secrecy_noninterference_expr e φ₁ φ₂ hφ δ₁ δ₂ hδ]; rfl
  | .algBin _ sp a b, φ₁, φ₂, hφ, δ₁, δ₂, hδ => by
    obtain ⟨hL, hR⟩ := splitDeltaEnv_pub_eq sp δ₁ δ₂ hδ
    simp only [evalExpr, secrecy_noninterference_expr a φ₁ φ₂ hφ _ _ hL,
      secrecy_noninterference_expr b φ₁ φ₂ hφ _ _ hR]; rfl
  | .pair sp a b, φ₁, φ₂, hφ, δ₁, δ₂, hδ => by
    obtain ⟨hL, hR⟩ := splitDeltaEnv_pub_eq sp δ₁ δ₂ hδ
    simp only [evalExpr, secrecy_noninterference_expr a φ₁ φ₂ hφ _ _ hL,
      secrecy_noninterference_expr b φ₁ φ₂ hφ _ _ hR]; rfl
  | .inl e, φ₁, φ₂, hφ, δ₁, δ₂, hδ => by
    simp only [evalExpr, secrecy_noninterference_expr e φ₁ φ₂ hφ δ₁ δ₂ hδ]; rfl
  | .inr e, φ₁, φ₂, hφ, δ₁, δ₂, hδ => by
    simp only [evalExpr, secrecy_noninterference_expr e φ₁ φ₂ hφ δ₁ δ₂ hδ]; rfl
  | .readCommitted e, φ₁, φ₂, hφ, δ₁, δ₂, hδ => by
    simp only [evalExpr, secrecy_noninterference_expr e φ₁ φ₂ hφ δ₁ δ₂ hδ]
  | .virtLift _ e, φ₁, φ₂, hφ, δ₁, δ₂, hδ => by
    simp only [evalExpr, secrecy_noninterference_expr e φ₁ φ₂ hφ δ₁ δ₂ hδ]; rfl
  | .virtPullbackLin _ e, φ₁, φ₂, hφ, δ₁, δ₂, hδ => by
    simp only [evalExpr, secrecy_noninterference_expr e φ₁ φ₂ hφ δ₁ δ₂ hδ]; rfl
  | .virtAdd sp u v, φ₁, φ₂, hφ, δ₁, δ₂, hδ => by
    obtain ⟨hL, hR⟩ := splitDeltaEnv_pub_eq sp δ₁ δ₂ hδ
    simp only [evalExpr, secrecy_noninterference_expr u φ₁ φ₂ hφ _ _ hL,
      secrecy_noninterference_expr v φ₁ φ₂ hφ _ _ hR]; rfl
  | .virtMul sp u v, φ₁, φ₂, hφ, δ₁, δ₂, hδ => by
    obtain ⟨hL, hR⟩ := splitDeltaEnv_pub_eq sp δ₁ δ₂ hδ
    simp only [evalExpr, secrecy_noninterference_expr u φ₁ φ₂ hφ _ _ hL,
      secrecy_noninterference_expr v φ₁ φ₂ hφ _ _ hR]; rfl
  | .forceVirt e, φ₁, φ₂, hφ, δ₁, δ₂, hδ => by
    simp only [evalExpr, secrecy_noninterference_expr e φ₁ φ₂ hφ δ₁ δ₂ hδ]; rfl

/-- **`gs`-Monoidal Interchange (`letNeed_commute_closed`):**
Two independent pure $\downarrow_{\text{need}}$ DAG bindings commute cleanly to identical semantics
and identical observations. -/
theorem letNeed_commute_closed {Sig : AlgSig}
    {Φ : List (Ty Sig × SecrecyLabel)} {pIn pOut : Nat}
    {a b c : Ty Sig} {sec : SecrecyLabel}
    (ea : Expr Sig Φ [] a sec) (eb : Expr Sig Φ [] b sec)
    (eaW : Expr Sig Φ [⟨b, .zero, sec⟩] a sec)
    (ebW : Expr Sig Φ [⟨a, .zero, sec⟩] b sec)
    (kSwap : Term Sig Φ [⟨b, .lin, sec⟩, ⟨a, .lin, sec⟩] pIn pOut c sec)
    (kOrig : Term Sig Φ [⟨a, .lin, sec⟩, ⟨b, .lin, sec⟩] pIn pOut c sec)
    (φ : PhiEnv Φ) (st : MachineState)
    (hEa : evalExpr φ (.cons (mkEntryVal (ty := b) (sec := sec) .zero (evalExpr φ .nil eb)) .nil) eaW =
           evalExpr φ .nil ea)
    (hEb : evalExpr φ (.cons (mkEntryVal (ty := a) (sec := sec) .zero (evalExpr φ .nil ea)) .nil) ebW =
           evalExpr φ .nil eb)
    (hBodySwap : ∀ va vb,
      evalSem φ (.cons (mkEntryVal .lin vb) (.cons (mkEntryVal .lin va) .nil)) st kSwap =
      evalSem φ (.cons (mkEntryVal .lin va) (.cons (mkEntryVal .lin vb) .nil)) st kOrig) :
    let sp0 : SplitCtx (Sig := Sig) [] [] [] := .nil
    let sp1a : SplitCtx (Sig := Sig) [⟨a, .zero, sec⟩] [⟨a, .lin, sec⟩] [⟨a, .lin, sec⟩] :=
      .cons (by decide) (by decide) .nil
    let sp1b : SplitCtx (Sig := Sig) [⟨b, .zero, sec⟩] [⟨b, .lin, sec⟩] [⟨b, .lin, sec⟩] :=
      .cons (by decide) (by decide) .nil
    evalSem φ .nil st
      (.letNeed .lin ⟨by decide, by decide⟩ sp0 ea
        (.letNeed .lin ⟨by decide, by decide⟩ sp1a ebW kSwap)) =
    evalSem φ .nil st
      (.letNeed .lin ⟨by decide, by decide⟩ sp0 eb
        (.letNeed .lin ⟨by decide, by decide⟩ sp1b eaW kOrig)) := by
  intro sp0 sp1a sp1b
  have hL1 :
      (splitDeltaEnv sp1a (.cons (mkEntryVal (ty := a) (sec := sec) .lin (evalExpr φ .nil ea)) .nil)) =
      (@DeltaEnv.cons Sig ⟨a, .zero, sec⟩ [] (mkEntryVal (ty := a) (sec := sec) .zero (evalExpr φ .nil ea)) .nil,
       @DeltaEnv.cons Sig ⟨a, .lin, sec⟩ [] (mkEntryVal (ty := a) (sec := sec) .lin (evalExpr φ .nil ea)) .nil) := rfl
  have hL2 :
      (splitDeltaEnv sp1b (.cons (mkEntryVal (ty := b) (sec := sec) .lin (evalExpr φ .nil eb)) .nil)) =
      (@DeltaEnv.cons Sig ⟨b, .zero, sec⟩ [] (mkEntryVal (ty := b) (sec := sec) .zero (evalExpr φ .nil eb)) .nil,
       @DeltaEnv.cons Sig ⟨b, .lin, sec⟩ [] (mkEntryVal (ty := b) (sec := sec) .lin (evalExpr φ .nil eb)) .nil) := rfl
  dsimp only [evalSem]
  change
    evalSem φ
      (.cons (mkEntryVal .lin (evalExpr φ (splitDeltaEnv sp1a (.cons (mkEntryVal .lin (evalExpr φ .nil ea)) .nil)).1 ebW))
             (splitDeltaEnv sp1a (.cons (mkEntryVal .lin (evalExpr φ .nil ea)) .nil)).2) st kSwap =
    evalSem φ
      (.cons (mkEntryVal .lin (evalExpr φ (splitDeltaEnv sp1b (.cons (mkEntryVal .lin (evalExpr φ .nil eb)) .nil)).1 eaW))
             (splitDeltaEnv sp1b (.cons (mkEntryVal .lin (evalExpr φ .nil eb)) .nil)).2) st kOrig
  rw [hL1, hL2]
  dsimp only
  rw [hEb, hEa]
  exact hBodySwap (evalExpr φ .nil ea) (evalExpr φ .nil eb)

/-- **Straight-Line Cross-Regime Cospan Soundness (`bridgeCut_shared_bits_sound`):**
`bridgeCut` injects the exact same underlying `{0, 1}^w` bitvector `bv` into both algebraic regimes
`r₁` and `r₂` under their respective lawful `CommRingModel`s, requiring `0` inner verifier gates. -/
theorem bridgeCut_shared_bits_sound {Sig : AlgSig}
    {Φ : List (Ty Sig × SecrecyLabel)} {w : Nat} {p : Nat}
    (r₁ r₂ : Sig.Regime) (bv : BitVec w) (φ : PhiEnv Φ) (st : MachineState) :
    let term : Term Sig Φ [] p p (.prod (.alg r₁) (.alg r₂)) .pub :=
      .bridgeCut r₁ r₂ .lin .lin ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ .nil
        (.litWord bv .nil)
        (.ret (Nat.le_refl p)
          (.pair
            (.cons (g₁ := .lin) (g₂ := .zero) (g := .lin) (by decide) (by decide)
              (.cons (g₁ := .zero) (g₂ := .lin) (g := .lin) (by decide) (by decide) .nil))
            (.deltaVar (.here (sEntry := .pub) rfl rfl (.cons rfl .nil)))
            (.deltaVar (.there rfl (.here (sEntry := .pub) rfl rfl .nil)))))
    match (evalSem φ .nil st term).1 with
    | .ok (x₁, x₂) _ =>
      x₁ = embedBitVec (Sig.ring r₁) bv ∧ x₂ = embedBitVec (Sig.ring r₂) bv
    | .trapped _ _ => False := by
  exact ⟨rfl, rfl⟩

/-- **Negative Polarity `K^-` Zero-Cell Pullback (`virtPullbackLin_zero_committed_cells`):**
Pulling a linear weight backwards through an $\uparrow^-$ virtual coterm allocates `0` committed
cells and adds `0` algebraic degree growth. -/
theorem virtPullbackLin_zero_committed_cells {Sig : AlgSig}
    {Φ : List (Ty Sig × SecrecyLabel)} {r : Sig.Regime} {p : Nat}
    (w : Sig.Carrier r) (e : Expr Sig Φ [] (.alg r) .pub) :
    let t : Term Sig Φ [] p p (.alg r) .pub :=
      .ret (Nat.le_refl p) (.forceVirt (.virtPullbackLin w (.virtLift 1 e)))
    (costStaticCircuit t).committedCells = 0 ∧
    (costStaticCircuit t).maxDegree = 1 := by
  exact ⟨rfl, rfl⟩

end Aurora.Core.Syntax

end
