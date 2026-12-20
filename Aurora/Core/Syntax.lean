module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic
public import Aurora.Core.ModesAndGrades
public import Aurora.Core.ABTAndCAM
public import Aurora.Core.BunchedUmem
public import Aurora.Proof.MBP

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

open Aurora.Prelude
open Aurora.Core
open Aurora.Core.ABT
open Aurora.Proof.MBP

export Aurora.Prelude
  (CommRingModel Hash256 Digest384 MerkleStep256 MerkleStep384
   defaultCompress256 computeMerkleRoot256 verifyMerklePath256 Hash256Collision verifyMerklePath256_binding
   digest384Eq digest384Eq_eq_true_iff defaultCompress384 computeMerkleRoot384 verifyMerklePath384
   Digest384Collision verifyMerklePath384_binding
   MemAccess StepObs TrapReason)

export Aurora.Core.ABT (ChallengeCodec CamHandle)

/-- Exposed `StepObs.isDoitSafe` alias preserving `Aurora.Core.Syntax.StepObs.isDoitSafe` paths. -/
abbrev StepObs.isDoitSafe (o : StepObs) : Bool :=
  Aurora.Prelude.StepObs.isDoitSafe o

abbrev StepObs.empty : StepObs :=
  Aurora.Prelude.StepObs.empty

abbrev StepObs.append (o₁ o₂ : StepObs) : StepObs :=
  Aurora.Prelude.StepObs.append o₁ o₂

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

/-- Fixed-length base-$2^{64}$ limb encoder (constant-time, length-invariant for `.word w`). -/
@[expose] def natToFixedWords : Nat → Nat → List UInt64
  | 0, _ => []
  | k + 1, n => UInt64.ofNat n :: natToFixedWords k (n / 18446744073709551616)

/-- Canonical injective limb encoding for arbitrary signed integers `Int`. -/
@[expose] def intToWords (z : Int) : List UInt64 :=
  if 0 ≤ z then
    let limbs := natToWords z.toNat
    0 :: UInt64.ofNat limbs.length :: limbs
  else
    let limbs := natToWords (-z).toNat
    1 :: UInt64.ofNat limbs.length :: limbs

/-- Heterogeneous algebraic regime signature mapping each regime tag `r` to a carrier equipped with
a verified `CommRingModel` dictionary, canonical transcript word encoder `encodeWords`,
non-nilpotent Horner bit-embedding generator `radixGen` ($X$ in char-2 fields, $2$ in prime/integer/
cyclotomic rings), and full-width Fiat-Shamir challenge width & decoder (`challengeWords`,
`decodeChallengeWords`). -/
structure AlgSig where
  Regime               : Type
  decEqRegime          : DecidableEq Regime
  Carrier              : Regime → Type
  ring                 : (r : Regime) → CommRingModel (Carrier r)
  decEqCarrier         : (r : Regime) → DecidableEq (Carrier r)
  encodeWords          : (r : Regime) → Carrier r → List UInt64
  radixGen             : (r : Regime) → Carrier r := fun r => (ring r).add (ring r).one (ring r).one
  challengeWords       : Regime → Nat := fun _ => 1
  decodeChallengeWords : (r : Regime) → List UInt64 → Carrier r := fun r _ => (ring r).zero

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

private theorem bv64_shiftLeft1_xor (a b : BitVec 64) :
    (a ^^^ b) <<< 1 = (a <<< 1) ^^^ (b <<< 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  by_cases h0 : i < 1
  · simp [h0]
  · simp [h0]

private theorem bv64_ushiftRight1_xor (a b : BitVec 64) :
    (a ^^^ b) >>> 1 = (a >>> 1) ^^^ (b >>> 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

private theorem bv64_msb_xor (a b : BitVec 64) :
    (a ^^^ b).msb = Bool.xor a.msb b.msb := by
  simp only [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_xor]

private theorem mulX_xor (a b : BitVec 64) : mulX (a ^^^ b) = mulX a ^^^ mulX b := by
  unfold mulX
  rw [bv64_msb_xor, bv64_shiftLeft1_xor]
  cases ha : a.msb <;> cases hb : b.msb
  · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
  · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_xor]
    cases (a <<< 1).getLsbD i <;> cases (b <<< 1).getLsbD i <;> cases polyRed.getLsbD i <;> rfl
  · simp only [Bool.true_xor, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_xor]
    cases (a <<< 1).getLsbD i <;> cases (b <<< 1).getLsbD i <;> cases polyRed.getLsbD i <;> rfl
  · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_xor]
    cases (a <<< 1).getLsbD i <;> cases (b <<< 1).getLsbD i <;> cases polyRed.getLsbD i <;> rfl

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
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp only [BitVec.getLsbD_xor]
      cases b.getLsbD i <;> cases c.getLsbD i <;>
        cases (mulAux k (a >>> 1) (mulX b)).getLsbD i <;>
        cases (mulAux k (a >>> 1) (mulX c)).getLsbD i <;> rfl

private theorem mulAux_xor_left :
    (k : Nat) → (a₁ a₂ b : BitVec 64) →
    mulAux k (a₁ ^^^ a₂) b = mulAux k a₁ b ^^^ mulAux k a₂ b
  | 0, _, _, _ => by simp [mulAux]
  | k + 1, a₁, a₂, b => by
    have hShr : (a₁ ^^^ a₂) >>> 1 = (a₁ >>> 1) ^^^ (a₂ >>> 1) := bv64_ushiftRight1_xor a₁ a₂
    have hBit : (a₁ ^^^ a₂).getLsbD 0 = xor (a₁.getLsbD 0) (a₂.getLsbD 0) := by
      simp
    simp only [mulAux, hShr, hBit, mulAux_xor_left k (a₁ >>> 1) (a₂ >>> 1) (mulX b)]
    cases a₁.getLsbD 0 <;> cases a₂.getLsbD 0
    · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [BitVec.getLsbD_xor]
      cases b.getLsbD i <;> cases (mulAux k (a₁ >>> 1) (mulX b)).getLsbD i <;>
        cases (mulAux k (a₂ >>> 1) (mulX b)).getLsbD i <;> rfl
    · simp only [Bool.true_xor, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [BitVec.getLsbD_xor]
      cases b.getLsbD i <;> cases (mulAux k (a₁ >>> 1) (mulX b)).getLsbD i <;>
        cases (mulAux k (a₂ >>> 1) (mulX b)).getLsbD i <;> rfl
    · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [BitVec.getLsbD_xor]
      cases b.getLsbD i <;> cases (mulAux k (a₁ >>> 1) (mulX b)).getLsbD i <;>
        cases (mulAux k (a₂ >>> 1) (mulX b)).getLsbD i <;> rfl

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

/-- Constructive modular residue ring $\mathbb{Z}/q\mathbb{Z}$ for any modulus $q > 1$. -/
structure ModRing (q : Nat) (hq : 1 < q) where
  val : Nat
  lt  : val < q
  deriving Repr

namespace ModRing

@[expose] def zero {q : Nat} {hq : 1 < q} : ModRing q hq :=
  ⟨0, Nat.lt_trans Nat.zero_lt_one hq⟩

@[expose] def one {q : Nat} {hq : 1 < q} : ModRing q hq :=
  ⟨1, hq⟩

instance {q : Nat} {hq : 1 < q} : Inhabited (ModRing q hq) := ⟨zero⟩

@[expose] def ofNat {q : Nat} {hq : 1 < q} (n : Nat) : ModRing q hq :=
  ⟨n % q, Nat.mod_lt n (Nat.lt_trans Nat.zero_lt_one hq)⟩

@[expose] def add {q : Nat} {hq : 1 < q} (a b : ModRing q hq) : ModRing q hq :=
  ofNat (a.val + b.val)

@[expose] def mul {q : Nat} {hq : 1 < q} (a b : ModRing q hq) : ModRing q hq :=
  ofNat (a.val * b.val)

@[expose] def neg {q : Nat} {hq : 1 < q} (a : ModRing q hq) : ModRing q hq :=
  ofNat (q - a.val)

/-- Centered infinity-norm magnitude in $[0, \lfloor q/2 \rfloor]$ for a residue mod $q$. -/
@[expose] def centeredAbs {q : Nat} {hq : 1 < q} (a : ModRing q hq) : Nat :=
  Nat.min a.val (q - a.val)

theorem mk_eq {q : Nat} {hq : 1 < q} :
    {a b : ModRing q hq} → a.val = b.val → a = b
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

instance instDecidableEqModRing {q : Nat} {hq : 1 < q} : DecidableEq (ModRing q hq) :=
  fun a b =>
    if h : a.val = b.val then isTrue (mk_eq h)
    else isFalse (fun hEq => h (congrArg ModRing.val hEq))

theorem add_assoc {q : Nat} {hq : 1 < q} (a b c : ModRing q hq) :
    add (add a b) c = add a (add b c) := by
  apply mk_eq
  change ((a.val + b.val) % q + c.val) % q = (a.val + (b.val + c.val) % q) % q
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem add_comm {q : Nat} {hq : 1 < q} (a b : ModRing q hq) :
    add a b = add b a := by
  apply mk_eq
  change (a.val + b.val) % q = (b.val + a.val) % q
  rw [Nat.add_comm]

theorem zero_add {q : Nat} {hq : 1 < q} (a : ModRing q hq) :
    add zero a = a := by
  apply mk_eq
  change (0 + a.val) % q = a.val
  rw [Nat.zero_add, Nat.mod_eq_of_lt a.lt]

theorem add_zero {q : Nat} {hq : 1 < q} (a : ModRing q hq) :
    add a zero = a := by
  rw [add_comm, zero_add]

theorem add_left_neg {q : Nat} {hq : 1 < q} (a : ModRing q hq) :
    add (neg a) a = zero := by
  apply mk_eq
  change ((q - a.val) % q + a.val) % q = 0
  rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.lt), Nat.mod_self]

theorem add_right_neg {q : Nat} {hq : 1 < q} (a : ModRing q hq) :
    add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem mul_assoc {q : Nat} {hq : 1 < q} (a b c : ModRing q hq) :
    mul (mul a b) c = mul a (mul b c) := by
  apply mk_eq
  change ((a.val * b.val) % q * c.val) % q = (a.val * ((b.val * c.val) % q)) % q
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem mul_comm {q : Nat} {hq : 1 < q} (a b : ModRing q hq) :
    mul a b = mul b a := by
  apply mk_eq
  change (a.val * b.val) % q = (b.val * a.val) % q
  rw [Nat.mul_comm]

theorem one_mul {q : Nat} {hq : 1 < q} (a : ModRing q hq) :
    mul one a = a := by
  apply mk_eq
  change (1 * a.val) % q = a.val
  rw [Nat.one_mul, Nat.mod_eq_of_lt a.lt]

theorem mul_one {q : Nat} {hq : 1 < q} (a : ModRing q hq) :
    mul a one = a := by
  rw [mul_comm, one_mul]

theorem zero_mul {q : Nat} {hq : 1 < q} (a : ModRing q hq) :
    mul zero a = zero := by
  apply mk_eq
  change (0 * a.val) % q = 0
  simp

theorem mul_zero {q : Nat} {hq : 1 < q} (a : ModRing q hq) :
    mul a zero = zero := by
  rw [mul_comm, zero_mul]

theorem left_distrib {q : Nat} {hq : 1 < q} (a b c : ModRing q hq) :
    mul a (add b c) = add (mul a b) (mul a c) := by
  apply mk_eq
  change (a.val * ((b.val + c.val) % q)) % q = ((a.val * b.val) % q + (a.val * c.val) % q) % q
  rw [Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.left_distrib]

theorem right_distrib {q : Nat} {hq : 1 < q} (a b c : ModRing q hq) :
    mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem neg_unique {q : Nat} {hq : 1 < q} {x y : ModRing q hq} (h : add x y = zero) :
    x = neg y := by
  calc x = add x zero := (add_zero x).symm
       _ = add x (add y (neg y)) := by rw [add_right_neg]
       _ = add (add x y) (neg y) := (add_assoc x y (neg y)).symm
       _ = add zero (neg y) := by rw [h]
       _ = neg y := zero_add (neg y)

theorem neg_zero {q : Nat} {hq : 1 < q} : neg (zero (q := q) (hq := hq)) = zero :=
  (neg_unique (zero_add zero)).symm

theorem neg_neg {q : Nat} {hq : 1 < q} (a : ModRing q hq) : neg (neg a) = a :=
  (neg_unique (add_right_neg a)).symm

theorem neg_add {q : Nat} {hq : 1 < q} (a b : ModRing q hq) :
    neg (add a b) = add (neg a) (neg b) := by
  symm
  apply neg_unique
  calc add (add (neg a) (neg b)) (add a b)
      = add (add (neg a) a) (add (neg b) b) := by
          rw [add_assoc, ← add_assoc (neg b) a b, add_comm (neg b) a,
              add_assoc a (neg b) b, ← add_assoc]
    _ = add zero zero := by rw [add_left_neg, add_left_neg]
    _ = zero := zero_add zero

theorem mul_neg {q : Nat} {hq : 1 < q} (a b : ModRing q hq) :
    mul a (neg b) = neg (mul a b) := by
  apply neg_unique
  rw [← left_distrib, add_left_neg, mul_zero]

theorem neg_mul {q : Nat} {hq : 1 < q} (a b : ModRing q hq) :
    mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

@[expose] def ringModel (q : Nat) (hq : 1 < q) : CommRingModel (ModRing q hq) where
  zero          := zero
  one           := one
  add           := add
  mul           := mul
  neg           := neg
  add_assoc     := add_assoc
  add_comm      := add_comm
  zero_add      := zero_add
  add_zero      := add_zero
  add_left_neg  := add_left_neg
  mul_assoc     := mul_assoc
  mul_comm      := mul_comm
  one_mul       := one_mul
  mul_one       := mul_one
  zero_mul      := zero_mul
  mul_zero      := mul_zero
  left_distrib  := left_distrib
  right_distrib := right_distrib

end ModRing

/-- Prime modulus $p_{61} = 2^{61} - 2^{54} + 1 = 2287828610704211969$. -/
@[expose] def fp61Mod : Nat := 2287828610704211969

theorem fp61Mod_eq : fp61Mod = 2 ^ 61 - 2 ^ 54 + 1 := by decide
theorem fp61Mod_gt_one : 1 < fp61Mod := by decide

/-- First-class prime field $\mathbb{F}_{p_{61}}$ ($p_{61} = 2^{61} - 2^{54} + 1$). -/
abbrev Fp61 := ModRing fp61Mod fp61Mod_gt_one

namespace Fp61
@[expose] def zero : Fp61 := ModRing.zero
@[expose] def one  : Fp61 := ModRing.one
@[expose] def ofNat (n : Nat) : Fp61 := ModRing.ofNat n
@[expose] def add (a b : Fp61) : Fp61 := ModRing.add a b
@[expose] def mul (a b : Fp61) : Fp61 := ModRing.mul a b
@[expose] def neg (a : Fp61) : Fp61 := ModRing.neg a
@[expose] def encodeWords (a : Fp61) : List UInt64 := [UInt64.ofNat a.val]
@[expose] def ringModel : CommRingModel Fp61 := ModRing.ringModel fp61Mod fp61Mod_gt_one
end Fp61

/-- Power-of-two cyclotomic lattice modulus $q = 65537$. -/
@[expose] def cycloQ : Nat := 65537

theorem cycloQ_gt_one : 1 < cycloQ := by decide

/-- Coefficient ring $\mathbb{Z}_q$ ($q = 65537$) for `CycloModQ`. -/
abbrev Zq := ModRing cycloQ cycloQ_gt_one

/-- Power-of-two cyclotomic quotient ring $\mathbb{Z}_q[X] / (X^4 + 1)$ ($q = 65537$),
representing first-class rank-$\kappa \ge 2$ `Module-SIS` / `Akita` / `Whiteout` /
`payPerSupportAjtai` / `coLatticeThresholdMpc` ring coordinates. -/
structure CycloModQ where
  c0 : Zq
  c1 : Zq
  c2 : Zq
  c3 : Zq
  deriving DecidableEq, Repr, Inhabited

namespace CycloModQ

@[expose] def zero : CycloModQ := ⟨ModRing.zero, ModRing.zero, ModRing.zero, ModRing.zero⟩
@[expose] def one  : CycloModQ := ⟨ModRing.one, ModRing.zero, ModRing.zero, ModRing.zero⟩

@[expose] def ofCoeffs (n0 n1 n2 n3 : Nat) : CycloModQ :=
  ⟨ModRing.ofNat n0, ModRing.ofNat n1, ModRing.ofNat n2, ModRing.ofNat n3⟩

@[expose] def add (a b : CycloModQ) : CycloModQ :=
  ⟨ModRing.add a.c0 b.c0, ModRing.add a.c1 b.c1, ModRing.add a.c2 b.c2, ModRing.add a.c3 b.c3⟩

@[expose] def neg (a : CycloModQ) : CycloModQ :=
  ⟨ModRing.neg a.c0, ModRing.neg a.c1, ModRing.neg a.c2, ModRing.neg a.c3⟩

/-- Negacyclic polynomial multiplication in $\mathbb{Z}_q[X]/(X^4 + 1)$ ($X^4 = -1$). -/
@[expose] def mul (a b : CycloModQ) : CycloModQ :=
  let p00 := ModRing.mul a.c0 b.c0
  let p01 := ModRing.mul a.c0 b.c1
  let p02 := ModRing.mul a.c0 b.c2
  let p03 := ModRing.mul a.c0 b.c3
  let p10 := ModRing.mul a.c1 b.c0
  let p11 := ModRing.mul a.c1 b.c1
  let p12 := ModRing.mul a.c1 b.c2
  let p13 := ModRing.mul a.c1 b.c3
  let p20 := ModRing.mul a.c2 b.c0
  let p21 := ModRing.mul a.c2 b.c1
  let p22 := ModRing.mul a.c2 b.c2
  let p23 := ModRing.mul a.c2 b.c3
  let p30 := ModRing.mul a.c3 b.c0
  let p31 := ModRing.mul a.c3 b.c1
  let p32 := ModRing.mul a.c3 b.c2
  let p33 := ModRing.mul a.c3 b.c3
  let d0 := ModRing.add (ModRing.add (ModRing.add p00 (ModRing.neg p13)) (ModRing.neg p22)) (ModRing.neg p31)
  let d1 := ModRing.add (ModRing.add (ModRing.add p01 p10) (ModRing.neg p23)) (ModRing.neg p32)
  let d2 := ModRing.add (ModRing.add (ModRing.add p02 p11) p20) (ModRing.neg p33)
  let d3 := ModRing.add (ModRing.add (ModRing.add p03 p12) p21) p30
  ⟨d0, d1, d2, d3⟩

/-- Exact centered infinity norm $\max_{i \in \{0..3\}} \min(c_i, q - c_i)$. -/
@[expose] def infNorm (a : CycloModQ) : Nat :=
  Nat.max (Nat.max a.c0.centeredAbs a.c1.centeredAbs)
          (Nat.max a.c2.centeredAbs a.c3.centeredAbs)

@[expose] def encodeWords (a : CycloModQ) : List UInt64 :=
  [UInt64.ofNat a.c0.val, UInt64.ofNat a.c1.val, UInt64.ofNat a.c2.val, UInt64.ofNat a.c3.val]

private local instance : Std.Associative (ModRing.add (q := cycloQ) (hq := cycloQ_gt_one)) :=
  ⟨ModRing.add_assoc⟩
private local instance : Std.Commutative (ModRing.add (q := cycloQ) (hq := cycloQ_gt_one)) :=
  ⟨ModRing.add_comm⟩
private local instance : Std.Associative (ModRing.mul (q := cycloQ) (hq := cycloQ_gt_one)) :=
  ⟨ModRing.mul_assoc⟩
private local instance : Std.Commutative (ModRing.mul (q := cycloQ) (hq := cycloQ_gt_one)) :=
  ⟨ModRing.mul_comm⟩

theorem add_assoc (a b c : CycloModQ) : add (add a b) c = add a (add b c) := by
  cases a; cases b; cases c; simp only [add, ModRing.add_assoc]

theorem add_comm (a b : CycloModQ) : add a b = add b a := by
  cases a; cases b; simp only [add, ModRing.add_comm]

theorem zero_add (a : CycloModQ) : add zero a = a := by
  cases a; simp only [add, zero, ModRing.zero_add]

theorem add_zero (a : CycloModQ) : add a zero = a := by
  cases a; simp only [add, zero, ModRing.add_zero]

theorem add_left_neg (a : CycloModQ) : add (neg a) a = zero := by
  cases a; simp only [add, neg, zero, ModRing.add_left_neg]

theorem one_mul (a : CycloModQ) : mul one a = a := by
  cases a
  simp only [mul, one, ModRing.one_mul, ModRing.zero_mul, ModRing.neg_zero, ModRing.add_zero]

theorem mul_one (a : CycloModQ) : mul a one = a := by
  cases a
  simp only [mul, one, ModRing.mul_one, ModRing.mul_zero, ModRing.neg_zero,
    ModRing.add_zero, ModRing.zero_add]

theorem zero_mul (a : CycloModQ) : mul zero a = zero := by
  cases a
  simp only [mul, zero, ModRing.zero_mul, ModRing.neg_zero, ModRing.add_zero]

theorem mul_zero (a : CycloModQ) : mul a zero = zero := by
  cases a
  simp only [mul, zero, ModRing.mul_zero, ModRing.neg_zero, ModRing.add_zero]

theorem mul_comm (a b : CycloModQ) : mul a b = mul b a := by
  cases a; cases b
  simp only [mul]
  congr 1 <;> ac_rfl

theorem left_distrib (a b c : CycloModQ) : mul a (add b c) = add (mul a b) (mul a c) := by
  cases a; cases b; cases c
  simp only [mul, add, ModRing.left_distrib, ModRing.neg_add]
  congr 1 <;> ac_rfl

theorem right_distrib (a b c : CycloModQ) : mul (add a b) c = add (mul a c) (mul b c) := by
  cases a; cases b; cases c
  simp only [mul, add, ModRing.right_distrib, ModRing.neg_add]
  congr 1 <;> ac_rfl

theorem mul_assoc (a b c : CycloModQ) : mul (mul a b) c = mul a (mul b c) := by
  cases a; cases b; cases c
  simp only [mul, ModRing.left_distrib, ModRing.right_distrib,
    ModRing.neg_add, ModRing.mul_neg, ModRing.neg_mul, ModRing.neg_neg]
  congr 1 <;> ac_rfl

/-- Lawful `CommRingModel` for $\mathbb{Z}_{65537}[X]/(X^4 + 1)$. -/
@[expose] def ringModel : CommRingModel CycloModQ where
  zero          := zero
  one           := one
  add           := add
  mul           := mul
  neg           := neg
  add_assoc     := add_assoc
  add_comm      := add_comm
  zero_add      := zero_add
  add_zero      := add_zero
  add_left_neg  := add_left_neg
  mul_assoc     := mul_assoc
  mul_comm      := mul_comm
  one_mul       := one_mul
  mul_one       := mul_one
  zero_mul      := zero_mul
  mul_zero      := mul_zero
  left_distrib  := left_distrib
  right_distrib := right_distrib

end CycloModQ

/-- Standard heterogeneous algebraic regimes (`GF(2)`, `GF2_64`, `GF2_192`, `Int`,
prime field `Fp61`, and rank-$\kappa \ge 2$ cyclotomic quotient ring `CycloModQ`). -/
inductive StdRegime where
  | gf2
  | gf2_64
  | gf2_192
  | intRing
  | fp61
  | cycloModQ
  deriving DecidableEq, Repr, Inhabited

/-- Backward-compatible alias pointing `StdRegime.char2Ext3` to `StdRegime.gf2_192`. -/
abbrev StdRegime.char2Ext3 : StdRegime := .gf2_192

@[expose] def stdAlgSig : AlgSig where
  Regime := StdRegime
  decEqRegime := inferInstance
  Carrier := fun r =>
    match r with
    | .gf2       => Bool
    | .gf2_64    => GF2_64
    | .gf2_192   => GF2_192
    | .intRing   => Int
    | .fp61      => Fp61
    | .cycloModQ => CycloModQ
  ring := fun r =>
    match r with
    | .gf2       => gf2RingModel
    | .gf2_64    => GF2_64.ringModel
    | .gf2_192   => GF2_192.ringModel
    | .intRing   => intRingModel
    | .fp61      => Fp61.ringModel
    | .cycloModQ => CycloModQ.ringModel
  decEqCarrier := fun r =>
    match r with
    | .gf2       => inferInstance
    | .gf2_64    => inferInstance
    | .gf2_192   => inferInstance
    | .intRing   => inferInstance
    | .fp61      => inferInstance
    | .cycloModQ => inferInstance
  encodeWords := fun r x =>
    match r with
    | .gf2       => [if x then 1 else 0]
    | .gf2_64    => GF2_64.encodeWords x
    | .gf2_192   => GF2_192.encodeWords x
    | .intRing   => intToWords x
    | .fp61      => Fp61.encodeWords x
    | .cycloModQ => CycloModQ.encodeWords x
  radixGen := fun r =>
    match r with
    | .gf2       => true
    | .gf2_64    => ⟨2#64⟩
    | .gf2_192   => ⟨⟨2#64⟩, GF2_64.zero, GF2_64.zero⟩
    | .intRing   => 2
    | .fp61      => Fp61.ofNat 2
    | .cycloModQ => CycloModQ.ofCoeffs 2 0 0 0
  challengeWords := fun r =>
    match r with
    | .gf2       => 1
    | .gf2_64    => 1
    | .gf2_192   => 3
    | .intRing   => 1
    | .fp61      => 1
    | .cycloModQ => 4
  decodeChallengeWords := fun r ws =>
    match r with
    | .gf2 =>
      match ws with
      | w :: _ => (w &&& 1) == 1
      | [] => false
    | .gf2_64 =>
      match ws with
      | w :: _ => ⟨w.toBitVec⟩
      | [] => GF2_64.zero
    | .gf2_192 =>
      match ws with
      | w0 :: w1 :: w2 :: _ => ⟨⟨w0.toBitVec⟩, ⟨w1.toBitVec⟩, ⟨w2.toBitVec⟩⟩
      | _ => GF2_192.zero
    | .intRing =>
      match ws with
      | w :: _ => Int.ofNat w.toNat
      | [] => 0
    | .fp61 =>
      match ws with
      | w :: _ => Fp61.ofNat w.toNat
      | [] => Fp61.zero
    | .cycloModQ =>
      match ws with
      | w0 :: w1 :: w2 :: w3 :: _ => CycloModQ.ofCoeffs w0.toNat w1.toNat w2.toNat w3.toNat
      | _ => CycloModQ.zero

/-- Embed a `w`-bit unsigned bitvector `{0, 1}^w` canonically into `Sig.Carrier r` via Horner's
rule ($\sum_{i=0}^{w-1} b_i \cdot g^i$, where $g = \mathsf{Sig.radixGen}\;r$ is the polynomial
generator $X$ in char-2 fields and $2$ in prime/integer/cyclotomic rings), preventing char-2
annihilation (`hi + hi = 0`) and powering straight-line cross-regime `bridgeCut` cospans. -/
@[expose] def embedBitsAux {R : Type} (C : CommRingModel R) (gen : R) : Nat → Nat → R
  | 0, _ => C.zero
  | k + 1, n =>
    let bitR := if n % 2 = 1 then C.one else C.zero
    let hi   := embedBitsAux C gen k (n / 2)
    C.add bitR (C.mul gen hi)

@[expose] def embedBitVec (Sig : AlgSig) (r : Sig.Regime) {w : Nat} (bv : BitVec w) : Sig.Carrier r :=
  embedBitsAux (Sig.ring r) (Sig.radixGen r) w bv.toNat

theorem embedBitsAux_zero {R : Type} (C : CommRingModel R) (gen : R) :
    (k : Nat) → embedBitsAux C gen k 0 = C.zero
  | 0 => rfl
  | k + 1 => by
    simp only [embedBitsAux, Nat.zero_mod, Nat.zero_div, embedBitsAux_zero C gen k,
      C.mul_zero, C.add_zero]
    rfl

private theorem gf2_64_mul_two (x : GF2_64) :
    GF2_64.mul ⟨2#64⟩ x = ⟨GF2_64.mulX x.val⟩ := by
  cases x with | mk xv =>
  unfold GF2_64.mul
  congr 1
  have hBit0 : (2#64).getLsbD 0 = false := rfl
  have hShr0 : (2#64) >>> 1 = 1#64 := rfl
  change GF2_64.mulAux (63 + 1) 2#64 xv = GF2_64.mulX xv
  rw [GF2_64.mulAux, hBit0, hShr0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact GF2_64.mulAux_one_left_gen 62 (GF2_64.mulX xv)

private theorem nat_div2_testBit (x k : Nat) : (x / 2).testBit k = x.testBit (k + 1) := by
  have h1 : x / 2 = x >>> 1 := (Nat.shiftRight_eq_div_pow x 1).symm
  rw [h1, Nat.testBit_shiftRight, Nat.add_comm]

private theorem embedBitsAux_gf2_64_getLsbD :
    (k : Nat) → k ≤ 64 → (n : Nat) → (j : Nat) → j < 64 →
    (embedBitsAux GF2_64.ringModel ⟨2#64⟩ k n).val.getLsbD j =
      (decide (j < k) && n.testBit j)
  | 0, _, _, j, _ => by
    have hF : ¬ (j < 0) := by omega
    simp only [embedBitsAux, GF2_64.ringModel, GF2_64.zero, BitVec.getLsbD_zero,
      hF, decide_false, Bool.false_and]
  | k + 1, hk, n, j, hj => by
    have hk64 : k ≤ 64 := by omega
    let hi := embedBitsAux GF2_64.ringModel ⟨2#64⟩ k (n / 2)
    have hMsb : hi.val.msb = false := by
      rw [BitVec.msb_eq_getLsbD_last]
      have h63 := embedBitsAux_gf2_64_getLsbD k hk64 (n / 2) 63 (by decide)
      have hF : ¬ (63 < k) := by omega
      simp only [hF, decide_false, Bool.false_and] at h63
      simpa using h63
    have hMul : GF2_64.mul ⟨2#64⟩ hi = ⟨hi.val <<< 1⟩ := by
      rw [gf2_64_mul_two hi]
      unfold GF2_64.mulX
      rw [hMsb]
      rfl
    change (GF2_64.add (if n % 2 = 1 then GF2_64.one else GF2_64.zero)
      (GF2_64.mul ⟨2#64⟩ hi)).val.getLsbD j = _
    rw [hMul]
    unfold GF2_64.add
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and]
    cases j with
    | zero =>
      simp only [show (0 : Nat) < 1 by decide, show (0 : Nat) < k + 1 by omega,
        decide_true, Bool.true_and, Nat.testBit_zero]
      by_cases hOdd : n % 2 = 1
      · simp [hOdd, GF2_64.one]
      · have hMod0 : n % 2 = 0 := by omega
        simp [hMod0, GF2_64.zero]
    | succ j' =>
      have hBit0 : (if n % 2 = 1 then GF2_64.one else GF2_64.zero).val.getLsbD (j' + 1) = false := by
        split <;> simp [GF2_64.one, GF2_64.zero, BitVec.getLsbD_one]
      have hNotLt1 : ¬ (j' + 1 < 1) := by omega
      have hSub1 : j' + 1 - 1 = j' := by omega
      have hj'64 : j' < 64 := by omega
      rw [hBit0, Bool.false_xor]
      simp only [hNotLt1, hSub1]
      have hHiBit : hi.val.getLsbD j' = (decide (j' < k) && (n / 2).testBit j') :=
        embedBitsAux_gf2_64_getLsbD k hk64 (n / 2) j' hj'64
      rw [hHiBit, nat_div2_testBit]
      have hLtIff : (j' < k) ↔ (j' + 1 < k + 1) := by omega
      by_cases hjk : j' < k
      · have hjk' : j' + 1 < k + 1 := hLtIff.mp hjk
        simp [hjk, hjk']
      · have hjk' : ¬ (j' + 1 < k + 1) := fun h => hjk (hLtIff.mpr h)
        simp [hjk, hjk']

/-- Exact bit-faithful embedding theorem for `.gf2_64`: embedding any `bv : BitVec 64` via
`embedBitVec stdAlgSig .gf2_64` recovers `bv` verbatim as its polynomial-basis bitvector. -/
theorem embedBitVec_gf2_64_val (bv : BitVec 64) :
    (embedBitVec stdAlgSig .gf2_64 bv).val = bv := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold embedBitVec
  change (embedBitsAux GF2_64.ringModel ⟨2#64⟩ 64 bv.toNat).val.getLsbD j = bv.getLsbD j
  rw [embedBitsAux_gf2_64_getLsbD 64 (Nat.le_refl 64) bv.toNat j hj]
  simp only [hj, decide_true, Bool.true_and]
  rfl

/-- **Exact Injectivity of `embedBitVec` on `.gf2_64` (`embedBitVec_gf2_64_injective`):**
No bit `0..63` is lost or annihilated in characteristic-2 polynomial embedding. -/
theorem embedBitVec_gf2_64_injective (a b : BitVec 64)
    (hEq : embedBitVec stdAlgSig .gf2_64 a = embedBitVec stdAlgSig .gf2_64 b) :
    a = b := by
  rw [← embedBitVec_gf2_64_val a, ← embedBitVec_gf2_64_val b, hEq]

private theorem embedBitsAux_gf2_192_eq_c0 :
    (k : Nat) → (n : Nat) →
    embedBitsAux GF2_192.ringModel ⟨⟨2#64⟩, GF2_64.zero, GF2_64.zero⟩ k n =
      ⟨embedBitsAux GF2_64.ringModel ⟨2#64⟩ k n, GF2_64.zero, GF2_64.zero⟩
  | 0, _ => rfl
  | k + 1, n => by
    simp only [embedBitsAux, embedBitsAux_gf2_192_eq_c0 k (n / 2)]
    by_cases hOdd : n % 2 = 1
    · simp only [hOdd, ↓reduceIte, GF2_192.ringModel, GF2_64.ringModel,
        GF2_192.add, GF2_192.mul, GF2_192.one, GF2_64.zero_mul, GF2_64.mul_zero,
        GF2_64.add_zero]
    · simp only [hOdd, ↓reduceIte, GF2_192.ringModel, GF2_64.ringModel,
        GF2_192.add, GF2_192.mul, GF2_192.zero, GF2_64.zero_mul, GF2_64.mul_zero,
        GF2_64.add_zero, GF2_64.zero_add]

/-- **Exact Injectivity of `embedBitVec` on `.gf2_192` for all `w ≤ 64`:**
Every bitvector of width `w ≤ 64` embeds injectively into the base coordinate of `GF2_192`. -/
theorem embedBitVec_gf2_192_injective {w : Nat} (hw : w ≤ 64) (a b : BitVec w)
    (hEq : embedBitVec stdAlgSig .gf2_192 a = embedBitVec stdAlgSig .gf2_192 b) :
    a = b := by
  have hC0 : (embedBitVec stdAlgSig .gf2_192 a).c0.val = (embedBitVec stdAlgSig .gf2_192 b).c0.val := by
    rw [hEq]
  unfold embedBitVec at hC0
  change (embedBitsAux GF2_192.ringModel ⟨⟨2#64⟩, GF2_64.zero, GF2_64.zero⟩ w a.toNat).c0.val =
         (embedBitsAux GF2_192.ringModel ⟨⟨2#64⟩, GF2_64.zero, GF2_64.zero⟩ w b.toNat).c0.val at hC0
  rw [embedBitsAux_gf2_192_eq_c0 w a.toNat, embedBitsAux_gf2_192_eq_c0 w b.toNat] at hC0
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hj64 : j < 64 := Nat.lt_of_lt_of_le hj hw
  have hBit := congrArg (fun bv : BitVec 64 => bv.getLsbD j) hC0
  rw [embedBitsAux_gf2_64_getLsbD w hw a.toNat j hj64,
      embedBitsAux_gf2_64_getLsbD w hw b.toNat j hj64] at hBit
  simp only [hj, decide_true, Bool.true_and] at hBit
  exact hBit

private theorem embedBitsAux_intRing_eq :
    (k : Nat) → (n : Nat) →
    embedBitsAux intRingModel 2 k n = Int.ofNat (n % 2 ^ k)
  | 0, n => by
    simp only [embedBitsAux, intRingModel, Nat.pow_zero, Nat.mod_one]
    rfl
  | k + 1, n => by
    have ih := embedBitsAux_intRing_eq k (n / 2)
    have hMod : n % 2 ^ (k + 1) = n % 2 + 2 * ((n / 2) % 2 ^ k) := by
      have hPow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hPow]
      have hDiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
      have hDiv2 : n / 2 = 2 ^ k * ((n / 2) / 2 ^ k) + (n / 2) % 2 ^ k :=
        (Nat.div_add_mod (n / 2) (2 ^ k)).symm
      have hLt : n % 2 + 2 * ((n / 2) % 2 ^ k) < 2 * 2 ^ k := by
        have h1 : n % 2 < 2 := Nat.mod_lt n (by decide)
        have h2 : (n / 2) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
        omega
      have hEq : n = (n % 2 + 2 * ((n / 2) % 2 ^ k)) + (2 * 2 ^ k) * ((n / 2) / 2 ^ k) := by
        calc n = 2 * (n / 2) + n % 2 := hDiv
             _ = 2 * (2 ^ k * ((n / 2) / 2 ^ k) + (n / 2) % 2 ^ k) + n % 2 := by rw [← hDiv2]
             _ = (n % 2 + 2 * ((n / 2) % 2 ^ k)) + (2 * 2 ^ k) * ((n / 2) / 2 ^ k) := by
               rw [Nat.left_distrib, ← Nat.mul_assoc]; omega
      calc n % (2 * 2 ^ k)
          = ((n % 2 + 2 * ((n / 2) % 2 ^ k)) + (2 * 2 ^ k) * ((n / 2) / 2 ^ k)) % (2 * 2 ^ k) :=
              congrArg (· % (2 * 2 ^ k)) hEq
        _ = (n % 2 + 2 * ((n / 2) % 2 ^ k)) % (2 * 2 ^ k) := Nat.add_mul_mod_self_left _ _ _
        _ = n % 2 + 2 * ((n / 2) % 2 ^ k) := Nat.mod_eq_of_lt hLt
    rw [embedBitsAux]
    dsimp only
    rw [ih]
    simp only [intRingModel]
    by_cases hOdd : n % 2 = 1
    · simp only [hOdd, ↓reduceIte]
      have hArith : n % 2 ^ (k + 1) = 1 + 2 * ((n / 2) % 2 ^ k) := by omega
      rw [hArith]
      rfl
    · simp only [hOdd, ↓reduceIte]
      have hMod0 : n % 2 = 0 := by omega
      have hArith : n % 2 ^ (k + 1) = 2 * ((n / 2) % 2 ^ k) := by omega
      rw [hArith]
      rw [Int.zero_add]
      rfl

/-- **Exact Injectivity of `embedBitVec` on `.intRing` for arbitrary width `w`:** -/
theorem embedBitVec_intRing_injective {w : Nat} (a b : BitVec w)
    (hEq : embedBitVec stdAlgSig .intRing a = embedBitVec stdAlgSig .intRing b) :
    a = b := by
  unfold embedBitVec at hEq
  change embedBitsAux intRingModel 2 w a.toNat = embedBitsAux intRingModel 2 w b.toNat at hEq
  rw [embedBitsAux_intRing_eq w a.toNat, embedBitsAux_intRing_eq w b.toNat,
      Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hEq
  have hNat : a.toNat = b.toNat := Int.ofNat.inj hEq
  exact BitVec.eq_of_toNat_eq hNat

/-- Squeeze `k` domain-separated 64-bit challenge words from `sponge` starting at `cursor`:
`[sponge transcript cursor, sponge transcript (cursor + 1), ..., sponge transcript (cursor + k - 1)]`. -/
@[expose] def squeezeWords (sponge : List UInt64 → Nat → UInt64)
    (transcript : List UInt64) : Nat → Nat → List UInt64
  | _, 0 => []
  | cursor, k + 1 => sponge transcript cursor :: squeezeWords sponge transcript (cursor + 1) k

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
  demandHandle : Option CamHandle := none
  deriving DecidableEq, Repr

/-- Commitment custody & blinding discipline on $\downarrow^+$ `shiftCommit` cuts. -/
inductive CommitHolder where
  | localProver
  | blindedTwoParty
  | offlineDA
  deriving DecidableEq, Repr, Inhabited

/-- Canonical domain-separation tag word for each `CommitHolder`. -/
@[expose] def CommitHolder.tagWord : CommitHolder → UInt64
  | .localProver     => 0x01
  | .blindedTwoParty => 0x02
  | .offlineDA       => 0x03

/-- One independent uniform word per encoded word, including internal framing.
The outer index of MachineState.padTape selects a fresh stream per commit. -/
abbrev BlindPads := Nat → UInt64

@[expose] def maskWords (pads : BlindPads) : List UInt64 → List UInt64
  | [] => []
  | w :: ws => (w ^^^ pads 0) :: maskWords (fun i => pads (i + 1)) ws

/-- The mode word distinguishes a provisioned commitment (1) from an
unprovisioned simulation (0). The latter publishes no payload and supplies
no binding. Protocols requiring binding must supply fresh private tapes. -/
@[expose] def defaultBlindCommit (tagWord : UInt64) (pIn : Nat) (holder : CommitHolder)
    (payload : List UInt64) (pads : Option BlindPads) : List UInt64 :=
  tagWord :: UInt64.ofNat pIn :: holder.tagWord ::
    match pads with
    | none => [0]
    | some stream => 1 :: UInt64.ofNat payload.length :: maskWords stream payload

private theorem u64_xor_cancel_right (x p : UInt64) : (x ^^^ p) ^^^ p = x := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_xor]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases x.toBitVec.getLsbD i <;> cases p.toBitVec.getLsbD i <;> rfl

private theorem maskWords_twice (pads : BlindPads) (xs : List UInt64) :
    maskWords pads (maskWords pads xs) = xs := by
  induction xs generalizing pads with
  | nil => rfl
  | cons w ws ih => rw [maskWords, maskWords, u64_xor_cancel_right, ih]

theorem defaultBlindCommit_injective (tagWord : UInt64) (pIn : Nat) (holder : CommitHolder)
    (pads : BlindPads) (w₁ w₂ : List UInt64)
    (hEq : defaultBlindCommit tagWord pIn holder w₁ (some pads) =
           defaultBlindCommit tagWord pIn holder w₂ (some pads)) :
    w₁ = w₂ := by
  simp only [defaultBlindCommit, List.cons.injEq, true_and] at hEq
  simpa only [maskWords_twice] using congrArg (maskWords pads) hEq.2

/-- Coordinatewise change of pads. Coordinates beyond the message are unchanged. -/
@[expose] def shiftBlindPads (xs ys : List UInt64) (pads : BlindPads) : BlindPads :=
  fun i => pads i ^^^ (xs[i]?.getD 0 ^^^ ys[i]?.getD 0)

theorem shiftBlindPads_involutive (xs ys : List UInt64) (pads : BlindPads) :
    shiftBlindPads xs ys (shiftBlindPads xs ys pads) = pads :=
  funext fun _ => u64_xor_cancel_right _ _

private theorem xor_shift_word (x y p : UInt64) :
    x ^^^ p = y ^^^ (p ^^^ (x ^^^ y)) := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_xor]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases x.toBitVec.getLsbD i <;> cases y.toBitVec.getLsbD i <;> cases p.toBitVec.getLsbD i <;> rfl

private theorem maskWords_shift (xs ys : List UInt64) (h : xs.length = ys.length)
    (pads : BlindPads) :
    maskWords pads xs = maskWords (shiftBlindPads xs ys pads) ys := by
  induction xs generalizing ys pads with
  | nil => cases ys <;> first | rfl | cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      exact congr (congrArg List.cons (xor_shift_word x y (pads 0)))
        (ih ys (Nat.succ.inj h) (fun i => pads (i + 1)))

theorem defaultBlindCommit_hiding (tag : UInt64) (phase : Nat) (holder : CommitHolder)
    (xs ys : List UInt64) (h : xs.length = ys.length) :
    ∃ shift : BlindPads → BlindPads, (∀ p, shift (shift p) = p) ∧
      ∀ p, defaultBlindCommit tag phase holder xs (some p) =
        defaultBlindCommit tag phase holder ys (some (shift p)) := by
  refine ⟨shiftBlindPads xs ys, shiftBlindPads_involutive xs ys, fun p => ?_⟩
  simp only [defaultBlindCommit, h, maskWords_shift xs ys h]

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
    if w == 0 then [0] else natToFixedWords ((w + 63) / 64) bv.toNat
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

/-- Exact-once linearity obligation predicate on types: pending subtractive half-cuts `.coCut`
(and compound carriers containing them) forbid `.omega` duplication, preventing `SoonSlot` double-fill. -/
@[expose] def Ty.mustBeExact {Sig : AlgSig} : Ty Sig → Bool
  | .coCut _ _    => true
  | .prod a b     => a.mustBeExact || b.mustBeExact
  | .sum a b      => a.mustBeExact || b.mustBeExact
  | .downPos a    => a.mustBeExact
  | .sharedNeed a => a.mustBeExact
  | .unit | .bool | .word _ | .addr | .cap | .alg _ | .upNeg _ => false

/-- Grade admissibility gate enforcing exact-once linearity (`linExact`, `uniq`, or erased `zero`)
for every `mustBeExact` type. -/
@[expose] def tyAllowsGrade {Sig : AlgSig} (t : Ty Sig) (g : FIPGrade) : Bool :=
  if t.mustBeExact then (g == .linExact || g == .uniq || g == .zero) else true

/-- **Pending Cut Non-Duplication (`coCut_forbids_omega_duplication`):**
`Ty.coCut` is strictly `mustBeExact`, rejecting `.omega` duplication while admitting `.linExact`
and `.uniq`. -/
theorem coCut_forbids_omega_duplication {Sig : AlgSig} (posA negB : Ty Sig) :
    Ty.mustBeExact (Ty.coCut posA negB) = true ∧
    tyAllowsGrade (Ty.coCut posA negB) .omega = false ∧
    tyAllowsGrade (Ty.coCut posA negB) .linExact = true ∧
    tyAllowsGrade (Ty.coCut posA negB) .uniq = true :=
  ⟨rfl, rfl, rfl, rfl⟩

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

-- `Hash256`, `Digest384`, `MerkleStep256`, `MerkleStep384`, `verifyMerklePath256_binding`, and
-- `verifyMerklePath384_binding` are canonically defined in `Aurora.Prelude.Basic` and re-exported above.

/-- Inner product of two `CycloModQ` vectors modulo $X^4 + 1$ and $q = 65537$. -/
@[expose] def cycloDot : List CycloModQ → List CycloModQ → CycloModQ
  | [], _ => CycloModQ.zero
  | _, [] => CycloModQ.zero
  | a :: ar, x :: xr => CycloModQ.add (CycloModQ.mul a x) (cycloDot ar xr)

/-- Matrix-vector product $A \cdot z$ over `CycloModQ`. -/
@[expose] def cycloMatVec (mat : List (List CycloModQ)) (vec : List CycloModQ) : List CycloModQ :=
  mat.map (fun row => cycloDot row vec)

/-- First-class Ajtai Module-SIS verifier check:
enforces module rank `rankKappa ≥ 2` (blocking Kim `2026/3208` rank-1 smooth-conductor Ring-SIS),
non-wraparound `2 * beta < modulusQ`, modulus match `modulusQ = cycloQ`, `matA.length = rankKappa`,
centered infinity-norm bound `∀ zi ∈ zVec, zi.infNorm ≤ beta`, and linear relation `A * z ≡ t (mod q)`. -/
@[expose] def verifyAjtaiModuleSisCheck (rankKappa beta modulusQ : Nat)
    (matA : List (List CycloModQ)) (zVec targetT : List CycloModQ) : Bool :=
  decide (2 ≤ rankKappa) &&
  decide (2 * beta < modulusQ) &&
  decide (modulusQ = cycloQ) &&
  (matA.length == rankKappa) &&
  zVec.all (fun zi => decide (zi.infNorm ≤ beta)) &&
  (cycloMatVec matA zVec == targetT)

/-- First-class VOLE Information-Theoretic MAC verification over `GF2_192`: $q = v + w \cdot \Delta$. -/
@[expose] def verifyVoleItMacCheck (qTag vKey wMsg delta : GF2_192) : Bool :=
  qTag == GF2_192.add vKey (GF2_192.mul wMsg delta)

/-- Outer cryptographic verifier shell instruction (transcript I/O, 256-bit Merkle path checks,
first-class Ajtai Module-SIS and VOLE IT-MAC checks, boundary authentication, and inner
straight-line algebraic check accounting). -/
inductive ShellOp where
  | absorbWords          (words : List UInt64)
  | squeezeChallenge     (tag : UInt64)
  | verifyMerkle256      (leaf expectedRoot : Hash256) (path : List MerkleStep256)
  | verifyAjtaiModuleSis (rankKappa beta modulusQ : Nat)
      (matA : List (List CycloModQ)) (zVec targetT : List CycloModQ)
  | verifyVoleItMac      (qTag vKey wMsg delta : GF2_192)
  | checkBoundary        (kind : BoundaryKind) (expectedDigest actualDigest : Hash256)
  | runAlgebraicOps      (opCount : Nat)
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
  | .verifyAjtaiModuleSis rankKappa beta modulusQ matA zVec targetT =>
    { st with ok := st.ok && verifyAjtaiModuleSisCheck rankKappa beta modulusQ matA zVec targetT }
  | .verifyVoleItMac qTag vKey wMsg delta =>
    { st with ok := st.ok && verifyVoleItMacCheck qTag vKey wMsg delta }
  | .checkBoundary _ exp act =>
    { st with ok := st.ok && (exp == act) }
  | .runAlgebraicOps _ =>
    st

/-- **Ajtai Module-SIS Rank & Norm-Overflow Rejection (`verifyAjtaiModuleSis_rejects_rank1_or_norm_overflow`):**
`ShellOp.verifyAjtaiModuleSis` unconditionally rejects any instance with rank `kappa < 2`
(blocking rank-1 Ring-SIS), wraparound `modulusQ ≤ 2 * beta`, or any witness coordinate
exceeding infinity-norm bound `beta`. -/
theorem verifyAjtaiModuleSis_rejects_rank1_or_norm_overflow
    (H : Hash256 → Hash256 → Hash256) (sponge : List UInt64 → Nat → UInt64)
    (st : ShellState) (rankKappa beta modulusQ : Nat)
    (matA : List (List CycloModQ)) (zVec targetT : List CycloModQ)
    (hBad : rankKappa < 2 ∨ modulusQ ≤ 2 * beta ∨ ∃ zi ∈ zVec, beta < zi.infNorm) :
    (evalShellOp H sponge st
      (.verifyAjtaiModuleSis rankKappa beta modulusQ matA zVec targetT)).ok = false := by
  have hCheckFalse : verifyAjtaiModuleSisCheck rankKappa beta modulusQ matA zVec targetT = false := by
    unfold verifyAjtaiModuleSisCheck
    rcases hBad with hRank | hWrap | ⟨zi, hMem, hNorm⟩
    · have hF : decide (2 ≤ rankKappa) = false := by
        rw [decide_eq_false_iff_not]; omega
      simp [hF]
    · have hF : decide (2 * beta < modulusQ) = false := by
        rw [decide_eq_false_iff_not]; omega
      simp [hF]
    · have hAllF : zVec.all (fun z => decide (z.infNorm ≤ beta)) = false := by
        cases hAll : zVec.all (fun z => decide (z.infNorm ≤ beta)) with
        | false => rfl
        | true =>
          have hZi := List.all_eq_true.mp hAll zi hMem
          rw [decide_eq_true_eq] at hZi
          omega
      simp [hAllF]
  simp only [evalShellOp, hCheckFalse, Bool.and_false]

/-- Non-degenerate positive acceptance witness for a rank-2 Ajtai Module-SIS relation over `CycloModQ`. -/
theorem verifyAjtaiModuleSis_accepts_rank2_valid :
    let z0 := CycloModQ.ofCoeffs 1 0 0 0
    let z1 := CycloModQ.ofCoeffs 0 2 0 0
    let row0 := [CycloModQ.one, CycloModQ.one]
    let row1 := [CycloModQ.ofCoeffs 2 0 0 0, CycloModQ.one]
    let matA := [row0, row1]
    let zVec := [z0, z1]
    let tVec := cycloMatVec matA zVec
    verifyAjtaiModuleSisCheck 2 4 cycloQ matA zVec tVec = true := by
  decide

/-- Soundness and tamper-rejection of first-class `ShellOp.verifyVoleItMac`. -/
theorem verifyVoleItMac_sound (qTag vKey wMsg delta : GF2_192) :
    verifyVoleItMacCheck qTag vKey wMsg delta = true ↔
      qTag = GF2_192.add vKey (GF2_192.mul wMsg delta) :=
  beq_iff_eq

theorem verifyVoleItMac_rejects_tampered_mac :
    let vKey : GF2_192 := GF2_192.one
    let wMsg : GF2_192 := ⟨⟨3#64⟩, GF2_64.zero, GF2_64.zero⟩
    let delta : GF2_192 := ⟨⟨5#64⟩, GF2_64.one, GF2_64.zero⟩
    let validTag := GF2_192.add vKey (GF2_192.mul wMsg delta)
    let tamperedTag := GF2_192.add validTag GF2_192.one
    verifyVoleItMacCheck validTag vKey wMsg delta = true ∧
    verifyVoleItMacCheck tamperedTag vKey wMsg delta = false := by
  decide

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
  /-- Interpret a machine register as a byte address, retaining its entire footprint and label. -/
  | wordToAddr {Φ Δ sec} (e : Expr Sig Φ Δ (.word 64) sec) : Expr Sig Φ Δ .addr sec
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
  | .wordToAddr e => evalExpr (ty := .word 64) φ δ e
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

/-- Look up the tracked algebraic degree of a persistent variable in `phiDeg` (default `1`). -/
@[expose] def phiVarDeg {Sig : AlgSig} :
    {Φ : List (Ty Sig × SecrecyLabel)} → {ty : Ty Sig} → {sec : SecrecyLabel} →
    List Nat → PhiVar Φ ty sec → Nat
  | _, _, _, d :: _, .here _ => d
  | _, _, _, [], .here _ => 1
  | _, _, _, _ :: ds, .there v => phiVarDeg ds v
  | _, _, _, [], .there _ => 1

/-- Look up the tracked algebraic degree of a substructural variable in `deltaDeg` (default `1`). -/
@[expose] def deltaVarDeg {Sig : AlgSig} :
    {Δ : List (BindEntry Sig)} → {ty : Ty Sig} → {sec : SecrecyLabel} →
    List Nat → DeltaVar Δ ty sec → Nat
  | _, _, _, d :: _, .here _ _ _ => d
  | _, _, _, [], .here _ _ _ => 1
  | _, _, _, _ :: ds, .there _ v => deltaVarDeg ds v
  | _, _, _, [], .there _ _ => 1

/-- Environment-aware static algebraic degree upper bound of an `Expr` (closing both `.virtLift`
and `.letNeed` chained-squaring degree-laundering holes). -/
@[expose] def exprDegreeEnv {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {ty : Ty Sig} {sec : SecrecyLabel}
    (phiDeg deltaDeg : List Nat) : Expr Sig Φ Δ ty sec → Nat
  | .litUnit _ => 0
  | .litBool _ _ => 0
  | .litWord _ _ => 0
  | .litAddr _ _ => 0
  | .litCap _ _ => 0
  | .litAlg _ _ _ => 0
  | .phiVar v _ => phiVarDeg phiDeg v
  | .deltaVar v => deltaVarDeg deltaDeg v
  | .readCommitted _ => 1
  | .weakenSec _ e => exprDegreeEnv phiDeg deltaDeg e
  | .wordToAddr e => exprDegreeEnv phiDeg deltaDeg e
  | .addrOffset _ e => exprDegreeEnv phiDeg deltaDeg e
  | .algNeg e => exprDegreeEnv phiDeg deltaDeg e
  | .algScale _ e => exprDegreeEnv phiDeg deltaDeg e
  | .inl e => exprDegreeEnv phiDeg deltaDeg e
  | .inr e => exprDegreeEnv phiDeg deltaDeg e
  | .virtPullbackLin _ e => exprDegreeEnv phiDeg deltaDeg e
  | .forceVirt e => exprDegreeEnv phiDeg deltaDeg e
  | .virtLift deg e => Nat.max deg (exprDegreeEnv phiDeg deltaDeg e)
  | .bvBin _ _ a b => Nat.max (exprDegreeEnv phiDeg deltaDeg a) (exprDegreeEnv phiDeg deltaDeg b)
  | .bvUlt _ a b => Nat.max (exprDegreeEnv phiDeg deltaDeg a) (exprDegreeEnv phiDeg deltaDeg b)
  | .pair _ a b => Nat.max (exprDegreeEnv phiDeg deltaDeg a) (exprDegreeEnv phiDeg deltaDeg b)
  | .virtAdd _ a b => Nat.max (exprDegreeEnv phiDeg deltaDeg a) (exprDegreeEnv phiDeg deltaDeg b)
  | .algBin .mul _ a b => exprDegreeEnv phiDeg deltaDeg a + exprDegreeEnv phiDeg deltaDeg b
  | .virtMul _ a b => exprDegreeEnv phiDeg deltaDeg a + exprDegreeEnv phiDeg deltaDeg b
  | .algBin .add _ a b => Nat.max (exprDegreeEnv phiDeg deltaDeg a) (exprDegreeEnv phiDeg deltaDeg b)
  | .algBin .sub _ a b => Nat.max (exprDegreeEnv phiDeg deltaDeg a) (exprDegreeEnv phiDeg deltaDeg b)

/-- Static algebraic degree upper bound of an `Expr` under unit-degree ambient bindings
(`.virtLift deg e` takes `Nat.max deg (exprDegree e)` and can never launder degree downward). -/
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
  | .wordToAddr e => exprDegree e
  | .addrOffset _ e => exprDegree e
  | .algNeg e => exprDegree e
  | .algScale _ e => exprDegree e
  | .inl e => exprDegree e
  | .inr e => exprDegree e
  | .virtPullbackLin _ e => exprDegree e
  | .forceVirt e => exprDegree e
  | .virtLift deg e => Nat.max deg (exprDegree e)
  | .bvBin _ _ a b => Nat.max (exprDegree a) (exprDegree b)
  | .bvUlt _ a b => Nat.max (exprDegree a) (exprDegree b)
  | .pair _ a b => Nat.max (exprDegree a) (exprDegree b)
  | .virtAdd _ a b => Nat.max (exprDegree a) (exprDegree b)
  | .algBin .mul _ a b => exprDegree a + exprDegree b
  | .virtMul _ a b => exprDegree a + exprDegree b
  | .algBin .add _ a b => Nat.max (exprDegree a) (exprDegree b)
  | .algBin .sub _ a b => Nat.max (exprDegree a) (exprDegree b)

private theorem phiVarDeg_replicate_one {Sig : AlgSig} :
    {Φ : List (Ty Sig × SecrecyLabel)} → {ty : Ty Sig} → {sec : SecrecyLabel} →
    (k : Nat) → (v : PhiVar Φ ty sec) → phiVarDeg (List.replicate k 1) v = 1
  | _, _, _, 0, .here _ => rfl
  | _, _, _, _ + 1, .here _ => rfl
  | _, _, _, 0, .there _ => rfl
  | _, _, _, k + 1, .there v => phiVarDeg_replicate_one k v

private theorem deltaVarDeg_replicate_one {Sig : AlgSig} :
    {Δ : List (BindEntry Sig)} → {ty : Ty Sig} → {sec : SecrecyLabel} →
    (k : Nat) → (v : DeltaVar Δ ty sec) → deltaVarDeg (List.replicate k 1) v = 1
  | _, _, _, 0, .here _ _ _ => rfl
  | _, _, _, _ + 1, .here _ _ _ => rfl
  | _, _, _, 0, .there _ _ => rfl
  | _, _, _, k + 1, .there _ v => deltaVarDeg_replicate_one k v

private theorem exprDegreeEnv_replicate_one {Sig : AlgSig}
    {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)} {ty : Ty Sig} {sec : SecrecyLabel}
    (kPhi kDelta : Nat) :
    (e : Expr Sig Φ Δ ty sec) →
    exprDegreeEnv (List.replicate kPhi 1) (List.replicate kDelta 1) e = exprDegree e
  | .litUnit _ => rfl
  | .litBool _ _ => rfl
  | .litWord _ _ => rfl
  | .litAddr _ _ => rfl
  | .litCap _ _ => rfl
  | .litAlg _ _ _ => rfl
  | .phiVar v _ => phiVarDeg_replicate_one kPhi v
  | .deltaVar v => deltaVarDeg_replicate_one kDelta v
  | .readCommitted _ => rfl
  | .weakenSec _ e => exprDegreeEnv_replicate_one kPhi kDelta e
  | .wordToAddr e => exprDegreeEnv_replicate_one kPhi kDelta e
  | .addrOffset _ e => exprDegreeEnv_replicate_one kPhi kDelta e
  | .algNeg e => exprDegreeEnv_replicate_one kPhi kDelta e
  | .algScale _ e => exprDegreeEnv_replicate_one kPhi kDelta e
  | .inl e => exprDegreeEnv_replicate_one kPhi kDelta e
  | .inr e => exprDegreeEnv_replicate_one kPhi kDelta e
  | .virtPullbackLin _ e => exprDegreeEnv_replicate_one kPhi kDelta e
  | .forceVirt e => exprDegreeEnv_replicate_one kPhi kDelta e
  | .virtLift deg e => congrArg (Nat.max deg) (exprDegreeEnv_replicate_one kPhi kDelta e)
  | .bvBin _ _ a b => by
    simp only [exprDegreeEnv, exprDegree, exprDegreeEnv_replicate_one kPhi kDelta a,
      exprDegreeEnv_replicate_one kPhi kDelta b]
  | .bvUlt _ a b => by
    simp only [exprDegreeEnv, exprDegree, exprDegreeEnv_replicate_one kPhi kDelta a,
      exprDegreeEnv_replicate_one kPhi kDelta b]
  | .pair _ a b => by
    simp only [exprDegreeEnv, exprDegree, exprDegreeEnv_replicate_one kPhi kDelta a,
      exprDegreeEnv_replicate_one kPhi kDelta b]
  | .virtAdd _ a b => by
    simp only [exprDegreeEnv, exprDegree, exprDegreeEnv_replicate_one kPhi kDelta a,
      exprDegreeEnv_replicate_one kPhi kDelta b]
  | .algBin .mul _ a b => by
    simp only [exprDegreeEnv, exprDegree, exprDegreeEnv_replicate_one kPhi kDelta a,
      exprDegreeEnv_replicate_one kPhi kDelta b]
  | .virtMul _ a b => by
    simp only [exprDegreeEnv, exprDegree, exprDegreeEnv_replicate_one kPhi kDelta a,
      exprDegreeEnv_replicate_one kPhi kDelta b]
  | .algBin .add _ a b => by
    simp only [exprDegreeEnv, exprDegree, exprDegreeEnv_replicate_one kPhi kDelta a,
      exprDegreeEnv_replicate_one kPhi kDelta b]
  | .algBin .sub _ a b => by
    simp only [exprDegreeEnv, exprDegree, exprDegreeEnv_replicate_one kPhi kDelta a,
      exprDegreeEnv_replicate_one kPhi kDelta b]

/-- **No `.virtLift` Degree Laundering (`exprDegree_forceVirt_no_launder`):**
Wrapping any expression `e` in `.forceVirt (.virtLift deg e)` can never launder its algebraic
degree below `exprDegree e`. -/
theorem exprDegree_forceVirt_no_launder {Sig : AlgSig}
    {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)} {r : Sig.Regime} {sec : SecrecyLabel}
    (deg : Nat) (e : Expr Sig Φ Δ (.alg r) sec) :
    exprDegree e ≤ exprDegree (.forceVirt (.virtLift deg e)) :=
  Nat.le_max_right deg (exprDegree e)

theorem exprDegreeEnv_forceVirt_no_launder {Sig : AlgSig}
    {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)} {r : Sig.Regime} {sec : SecrecyLabel}
    (phiDeg deltaDeg : List Nat) (deg : Nat) (e : Expr Sig Φ Δ (.alg r) sec) :
    exprDegreeEnv phiDeg deltaDeg e ≤ exprDegreeEnv phiDeg deltaDeg (.forceVirt (.virtLift deg e)) :=
  Nat.le_max_right deg (exprDegreeEnv phiDeg deltaDeg e)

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

-- `MemAccess`, `StepObs`, and `TrapReason` are canonically defined in `Aurora.Prelude.Basic`
-- and re-exported above.

/-- Default deterministic transcript sponge folding absorbed words and squeeze cursor. -/
@[expose] def defaultSponge (transcript : List UInt64) (cursor : Nat) : UInt64 :=
  let init : UInt64 := (0x243f6a8885a308d3 : UInt64) ^^^ UInt64.ofNat cursor
  let acc : UInt64 := transcript.foldl (fun (s : UInt64) (w : UInt64) =>
    let x : UInt64 := (s ^^^ w) * (0x9e3779b97f4a7c15 : UInt64)
    x ^^^ (x >>> 29)) init
  let fin : UInt64 := (acc ^^^ UInt64.ofNat transcript.length) * (0xbf58476d1ce4e5b9 : UInt64)
  fin ^^^ (fin >>> 31)

/-- Unified operational machine & live Fiat-Shamir transcript state:
`sponge` derives squeezed challenges directly from `transcript` and `squeezeCursor`;
The default blinder redacts unprovisioned events. Real commitments require private pad streams. -/
structure MachineState where
  pc            : BitVec 64
  regs          : Nat → BitVec 64
  mem           : Nat → BitVec 64 → BitVec 64
  transcript    : List UInt64
  sponge        : List UInt64 → Nat → UInt64 := defaultSponge
  squeezeCursor : Nat
  meter         : Nat
  blindNonce    : Nat := 0
  padTape       : Nat → Option BlindPads := fun _ => none
  blindCommit   : UInt64 → Nat → CommitHolder → List UInt64 → Option BlindPads → List UInt64 := defaultBlindCommit

/-- Operational step outcome specialized to `MachineState`, unified with `Aurora.Prelude.StepOutcome`. -/
abbrev StepOutcome (α : Type) := Aurora.Prelude.StepOutcome α MachineState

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
      (codec : ChallengeCodec)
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
  | thetaLoop {Φ Δ₁ Δ₂ Δ pIn pOut a b c sec} {phaseStride : Nat}
      (fuel : Nat)
      (sp : SplitCtx Δ₁ Δ₂ Δ)
      (init : Expr Sig Φ Δ₁ a sec)
      (step : Term Sig Φ [⟨a, .lin, sec⟩] pIn (pIn + phaseStride) (.sum a b) sec)
      (cont : Term Sig Φ (⟨b, .lin, sec⟩ :: Δ₂) (pIn + fuel * phaseStride) pOut c sec) :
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
  | .shiftCommit (a := a) (secA := secA) holder tagWord g _ sp rhs body =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let v := evalExpr φ δ₁ rhs
    let cell : CommittedCell a.denote := { val := v, phase := pIn }
    let absorbed :=
      if secA == .pub && holder == .localProver then
        tagWord :: UInt64.ofNat pIn :: a.encodeWords v
      else
        st.blindCommit tagWord pIn holder (a.encodeWords v) (st.padTape st.blindNonce)
    let st' :=
      if secA == .pub && holder == .localProver then
        { st with transcript := st.transcript ++ absorbed }
      else
        { st with transcript := st.transcript ++ absorbed, blindNonce := st.blindNonce + 1 }
    let (out, obs) := evalSem φ (.cons (mkEntryVal (ty := .downPos a) (sec := secA) g cell) δ₂) st' body
    (out, StepObs.append { StepObs.empty with transcriptCount := absorbed.length } obs)
  | .squeezeChallenge r _ _ body =>
    let k := Sig.challengeWords r
    let ws := squeezeWords st.sponge st.transcript st.squeezeCursor k
    let ch : (Ty.alg r).denote := Sig.decodeChallengeWords r ws
    let marker := squeezeDomainMarker st.squeezeCursor
    let st' :=
      { st with
        transcript    := st.transcript ++ (marker :: ws)
        squeezeCursor := st.squeezeCursor + k }
    let (out, obs) := evalSem (PhiEnv.cons (ty := .alg r) (sec := .pub) ch φ) δ st' body
    (out, StepObs.append { StepObs.empty with transcriptCount := 1 + ws.length } obs)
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
    let v₁ : (Ty.alg r₁).denote := embedBitVec Sig r₁ bv
    let v₂ : (Ty.alg r₂).denote := embedBitVec Sig r₂ bv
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

/-- Environment-aware static circuit fold (`costStaticCircuitEnv`):
- `.shiftCommit` (`↓⁺`) commits 1 trace cell, accounts `Nat.max 1 (exprDegreeEnv phiDeg deltaDeg rhs)`,
  and resets the newly bound committed-cell wire's degree to `1` in `body`;
- `.letNeed` (`↓_need`, 0 committed cells) and `.letPhi` propagate the true algebraic degree
  `Nat.max 1 dRhs` into `body`, closing chained-squaring degree laundering! -/
@[expose] def costStaticCircuitEnv {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel}
    (phiDeg deltaDeg : List Nat) : Term Sig Φ Δ pIn pOut ty sec → CircuitMetrics
  | .ret _ e => { CircuitMetrics.zero with maxDegree := exprDegreeEnv phiDeg deltaDeg e }
  | .letNeed _ _ _ rhs body =>
    let dRhs := exprDegreeEnv phiDeg deltaDeg rhs
    CircuitMetrics.seq { CircuitMetrics.zero with maxDegree := dRhs }
      (costStaticCircuitEnv phiDeg (Nat.max 1 dRhs :: deltaDeg) body)
  | .letPhi _ rhs body =>
    let mRhs := costStaticCircuitEnv phiDeg deltaDeg rhs
    CircuitMetrics.seq mRhs
      (costStaticCircuitEnv (Nat.max 1 mRhs.maxDegree :: phiDeg) deltaDeg body)
  | .letPair _ _ _ _ _ scrut body =>
    let dScrut := exprDegreeEnv phiDeg deltaDeg scrut
    CircuitMetrics.seq { CircuitMetrics.zero with maxDegree := dScrut }
      (costStaticCircuitEnv phiDeg (Nat.max 1 dScrut :: Nat.max 1 dScrut :: deltaDeg) body)
  | .shiftCommit _ _ _ _ _ rhs body =>
    CircuitMetrics.seq
      { committedCells     := 1
        maxDegree          := Nat.max 1 (exprDegreeEnv phiDeg deltaDeg rhs)
        lookupPorts        := 0
        bridgeCuts         := 0
        transcriptSqueezes := 0 }
      (costStaticCircuitEnv phiDeg (1 :: deltaDeg) body)
  | .squeezeChallenge _ _ _ body =>
    CircuitMetrics.seq { CircuitMetrics.zero with transcriptSqueezes := 1 }
      (costStaticCircuitEnv (1 :: phiDeg) deltaDeg body)
  | .readReg _ _ _ body =>
    CircuitMetrics.seq { CircuitMetrics.zero with lookupPorts := 1 }
      (costStaticCircuitEnv phiDeg (1 :: deltaDeg) body)
  | .readPc _ _ body =>
    costStaticCircuitEnv phiDeg (1 :: deltaDeg) body
  | .memLoad _ _ _ _ _ _ body =>
    CircuitMetrics.seq { CircuitMetrics.zero with lookupPorts := 1 }
      (costStaticCircuitEnv phiDeg (1 :: deltaDeg) body)
  | .memStore _ _ _ _ _ _ body =>
    CircuitMetrics.seq { CircuitMetrics.zero with lookupPorts := 1 }
      (costStaticCircuitEnv phiDeg deltaDeg body)
  | .specCapCheck _ _ _ _ onPass =>
    costStaticCircuitEnv phiDeg deltaDeg onPass
  | .parCommit _ _ regWrites _ _ body =>
    CircuitMetrics.seq { CircuitMetrics.zero with lookupPorts := (regWriteIds regWrites).length }
      (costStaticCircuitEnv phiDeg deltaDeg body)
  | .gammaMux _ _ thenBr elseBr =>
    CircuitMetrics.seq (costStaticCircuitEnv phiDeg deltaDeg thenBr)
      (costStaticCircuitEnv phiDeg deltaDeg elseBr)
  | .thetaLoop fuel _ _ step cont =>
    let ms := costStaticCircuitEnv phiDeg [1] step
    let looped : CircuitMetrics :=
      { committedCells     := fuel * ms.committedCells
        maxDegree          := ms.maxDegree
        lookupPorts        := fuel * ms.lookupPorts
        bridgeCuts         := fuel * ms.bridgeCuts
        transcriptSqueezes := fuel * ms.transcriptSqueezes }
    CircuitMetrics.seq looped
      (costStaticCircuitEnv phiDeg (Nat.max 1 ms.maxDegree :: deltaDeg) cont)
  | .bridgeCut _ _ _ _ _ _ _ bits body =>
    let dBits := exprDegreeEnv phiDeg deltaDeg bits
    CircuitMetrics.seq { CircuitMetrics.zero with bridgeCuts := 1, maxDegree := Nat.max 1 dBits }
      (costStaticCircuitEnv phiDeg (1 :: 1 :: deltaDeg) body)
  | .parkCut _ _ _ _ _ _ _ e =>
    { CircuitMetrics.zero with maxDegree := exprDegreeEnv phiDeg deltaDeg e }
  | .fillCut _ _ _ _ _ _ half plug resumeBody =>
    let dH := exprDegreeEnv phiDeg deltaDeg half
    let dP := exprDegreeEnv phiDeg deltaDeg plug
    costStaticCircuitEnv phiDeg (Nat.max 1 dH :: Nat.max 1 dP :: deltaDeg) resumeBody

/-- Fold 3 (`costStaticCircuit`): static committed cells, degree, lookup ports, and cospan cuts,
instantiating `costStaticCircuitEnv` with unit-degree ambient bindings (`List.replicate _ 1`). -/
@[expose] def costStaticCircuit {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel}
    (t : Term Sig Φ Δ pIn pOut ty sec) : CircuitMetrics :=
  costStaticCircuitEnv (List.replicate Φ.length 1) (List.replicate Δ.length 1) t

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

private theorem squeezeWords_length (sponge : List UInt64 → Nat → UInt64)
    (transcript : List UInt64) : (cursor k : Nat) →
    (squeezeWords sponge transcript cursor k).length = k
  | _, 0 => rfl
  | cursor, k + 1 => by
    simp only [squeezeWords, List.length_cons, squeezeWords_length sponge transcript (cursor + 1) k]

private theorem list_append_eq_left_of_length {α : Type} :
    {a b c d : List α} → a.length = b.length → a ++ c = b ++ d → a = b
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, hLen, _ => by cases hLen
  | _ :: _, [], _, _, hLen, _ => by cases hLen
  | x :: xs, y :: ys, c, d, hLen, hEq => by
    simp only [List.length_cons, Nat.succ.injEq] at hLen
    simp only [List.cons_append, List.cons.injEq] at hEq
    rw [hEq.1, list_append_eq_left_of_length hLen hEq.2]

/-- **Live Fiat-Shamir Transcript Binding (`shiftCommit_transcript_determines_challenge`):**
Two `.pub` committed values with distinct `a.encodeWords` produce strictly distinct transcripts
after `.shiftCommit` (for `.localProver`, or for any blinded `CommitHolder` whose `st.blindCommit`
is injective — satisfied with supplied pads by `defaultBlindCommit` via `defaultBlindCommit_injective`)
and, under any distinguishing `st.sponge`, positive challenge width `0 < Sig.challengeWords r`, and
injective multi-word decoder `Sig.decodeChallengeWords r`, strictly distinct squeezed challenges
in `.squeezeChallenge`. -/
theorem shiftCommit_transcript_determines_challenge {Sig : AlgSig}
    {Φ : List (Ty Sig × SecrecyLabel)} {pIn pOut : Nat}
    {a : Ty Sig} {r : Sig.Regime}
    (holder : CommitHolder) (tagWord : UInt64)
    (hAdv : pIn < pOut) (codec : ChallengeCodec)
    (e₁ e₂ : Expr Sig Φ [] a .pub)
    (φ : PhiEnv Φ) (st : MachineState)
    (hLocalOrBlindInj :
      holder = .localProver ∨
      ∀ w₁ w₂, w₁ ≠ w₂ →
        st.blindCommit tagWord pIn holder w₁ (st.padTape st.blindNonce) ≠
        st.blindCommit tagWord pIn holder w₂ (st.padTape st.blindNonce))
    (hDistinctWords : a.encodeWords (evalExpr φ .nil e₁) ≠ a.encodeWords (evalExpr φ .nil e₂))
    (hWidthPos : 0 < Sig.challengeWords r)
    (hSpongeInj : ∀ t₁ t₂, t₁ ≠ t₂ → st.sponge t₁ st.squeezeCursor ≠ st.sponge t₂ st.squeezeCursor)
    (hDecodeInj : ∀ ws₁ ws₂, ws₁.length = Sig.challengeWords r → ws₂.length = Sig.challengeWords r →
      Sig.decodeChallengeWords r ws₁ = Sig.decodeChallengeWords r ws₂ → ws₁ = ws₂) :
    let mkTerm (e : Expr Sig Φ [] a .pub) : Term Sig Φ [] pIn pOut (.alg r) .pub :=
      .shiftCommit holder tagWord .omega ⟨by decide, by decide⟩ .nil e
        (.squeezeChallenge r hAdv codec
          (.ret (Nat.le_refl pOut) (.phiVar (.here rfl) (.cons rfl .nil))))
    match (evalSem φ .nil st (mkTerm e₁)).1, (evalSem φ .nil st (mkTerm e₂)).1 with
    | .ok ch₁ st₁, .ok ch₂ st₂ => st₁.transcript ≠ st₂.transcript ∧ ch₁ ≠ ch₂
    | _, _ => False := by
  intro mkTerm
  dsimp only [mkTerm, evalSem, splitDeltaEnv, lookupPhi]
  obtain ⟨k', hk⟩ : ∃ k', Sig.challengeWords r = k' + 1 :=
    ⟨Sig.challengeWords r - 1, by omega⟩
  have finish : ∀ (t₁ t₂ : List UInt64), t₁ ≠ t₂ →
      let ws₁ := squeezeWords st.sponge t₁ st.squeezeCursor (Sig.challengeWords r)
      let ws₂ := squeezeWords st.sponge t₂ st.squeezeCursor (Sig.challengeWords r)
      t₁ ++ (squeezeDomainMarker st.squeezeCursor :: ws₁) ≠
      t₂ ++ (squeezeDomainMarker st.squeezeCursor :: ws₂) ∧
      Sig.decodeChallengeWords r ws₁ ≠ Sig.decodeChallengeWords r ws₂ := by
    intro t₁ t₂ hTransNe ws₁ ws₂
    have hRawNe : st.sponge t₁ st.squeezeCursor ≠ st.sponge t₂ st.squeezeCursor :=
      hSpongeInj t₁ t₂ hTransNe
    have hWsNe : ws₁ ≠ ws₂ := by
      intro hWsEq
      dsimp only [ws₁, ws₂] at hWsEq
      rw [hk] at hWsEq
      simp only [squeezeWords, List.cons.injEq] at hWsEq
      exact hRawNe hWsEq.1
    have hLen1 : ws₁.length = Sig.challengeWords r := squeezeWords_length _ _ _ _
    have hLen2 : ws₂.length = Sig.challengeWords r := squeezeWords_length _ _ _ _
    refine ⟨?_, fun hEq => hWsNe (hDecodeInj ws₁ ws₂ hLen1 hLen2 hEq)⟩
    intro hPostEq
    have hRev := congrArg List.reverse hPostEq
    simp only [List.reverse_append] at hRev
    have hRevLen :
        (squeezeDomainMarker st.squeezeCursor :: ws₁).reverse.length =
        (squeezeDomainMarker st.squeezeCursor :: ws₂).reverse.length := by
      simp only [List.length_reverse, List.length_cons, hLen1, hLen2]
    have hSuffRev := list_append_eq_left_of_length hRevLen hRev
    have hSuff := congrArg List.reverse hSuffRev
    simp only [List.reverse_reverse, List.cons.injEq] at hSuff
    exact hWsNe hSuff.2
  cases holder with
  | localProver =>
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
    apply finish
    intro hEq
    have hTail := List.append_cancel_left hEq
    injection hTail with _ hTail2
    injection hTail2 with _ hWordsEq
    exact hDistinctWords hWordsEq
  | blindedTwoParty =>
    have hInj : ∀ w₁ w₂, w₁ ≠ w₂ →
        st.blindCommit tagWord pIn .blindedTwoParty w₁ (st.padTape st.blindNonce) ≠
        st.blindCommit tagWord pIn .blindedTwoParty w₂ (st.padTape st.blindNonce) :=
      match hLocalOrBlindInj with
      | .inl h => by cases h
      | .inr h => h
    have hCond : (SecrecyLabel.pub == .pub && CommitHolder.blindedTwoParty == .localProver) = false := rfl
    simp only [hCond, Bool.false_eq_true, ↓reduceIte]
    apply finish
    intro hEq
    exact hInj _ _ hDistinctWords (List.append_cancel_left hEq)
  | offlineDA =>
    have hInj : ∀ w₁ w₂, w₁ ≠ w₂ →
        st.blindCommit tagWord pIn .offlineDA w₁ (st.padTape st.blindNonce) ≠
        st.blindCommit tagWord pIn .offlineDA w₂ (st.padTape st.blindNonce) :=
      match hLocalOrBlindInj with
      | .inl h => by cases h
      | .inr h => h
    have hCond : (SecrecyLabel.pub == .pub && CommitHolder.offlineDA == .localProver) = false := rfl
    simp only [hCond, Bool.false_eq_true, ↓reduceIte]
    apply finish
    intro hEq
    exact hInj _ _ hDistinctWords (List.append_cancel_left hEq)

/-- **Full 192-Bit Challenge Surjectivity via `evalSem` (`squeezeChallenge_gf2_192_surjective`):**
Every 192-bit element `c : GF2_192` is hit directly by `evalSem` of `Term.squeezeChallenge`
from its 3-word sponge output `[UInt64.ofBitVec c.c0.val, UInt64.ofBitVec c.c1.val,
UInt64.ofBitVec c.c2.val]`, advancing `squeezeCursor` by `3` and absorbing all 3 challenge words
(eliminating the 64-bit challenge entropy bottleneck!). -/
theorem squeezeChallenge_gf2_192_surjective (c : GF2_192) (st : MachineState) :
    let st' : MachineState :=
      { st with
        sponge := fun _ idx =>
          if idx == st.squeezeCursor then UInt64.ofBitVec c.c0.val
          else if idx == st.squeezeCursor + 1 then UInt64.ofBitVec c.c1.val
          else UInt64.ofBitVec c.c2.val }
    let term : Term stdAlgSig [] [] 0 1 (.alg .gf2_192) .pub :=
      .squeezeChallenge .gf2_192 (by decide) .gf2_192
        (.ret (Nat.le_refl 1) (.phiVar (.here rfl) .nil))
    stdAlgSig.challengeWords .gf2_192 = 3 ∧
    match (evalSem .nil .nil st' term).1 with
    | .ok ch outSt =>
      ch = c ∧
      outSt.squeezeCursor = st.squeezeCursor + 3 ∧
      outSt.transcript = st.transcript ++
        [squeezeDomainMarker st.squeezeCursor,
         UInt64.ofBitVec c.c0.val, UInt64.ofBitVec c.c1.val, UInt64.ofBitVec c.c2.val]
    | .trapped _ _ => False := by
  intro st' term
  have hNe01 : (st.squeezeCursor + 1 == st.squeezeCursor) = false :=
    beq_eq_false_iff_ne.mpr (by omega)
  have hNe02 : (st.squeezeCursor + 2 == st.squeezeCursor) = false :=
    beq_eq_false_iff_ne.mpr (by omega)
  have hNe12 : (st.squeezeCursor + 2 == st.squeezeCursor + 1) = false :=
    beq_eq_false_iff_ne.mpr (by omega)
  refine ⟨rfl, ?_⟩
  cases c with | mk c0 c1 c2 =>
  cases c0; cases c1; cases c2
  dsimp only [term, evalSem, evalExpr, st', stdAlgSig, squeezeWords]
  simp only [beq_self_eq_true, ↓reduceIte, hNe01, hNe02, hNe12, Bool.false_eq_true,
    and_self]
  exact ⟨rfl, trivial⟩

private theorem u64_ofNat_toNat_eq_ofBitVec (v : BitVec 64) :
    UInt64.ofNat v.toNat = UInt64.ofBitVec v := by
  apply UInt64.eq_of_toBitVec_eq
  simp

private theorem u64_otp_shift (v₁ v₂ : BitVec 64) (pad₁ : UInt64) :
    UInt64.ofBitVec v₁ ^^^ pad₁ =
    UInt64.ofBitVec v₂ ^^^ (pad₁ ^^^ UInt64.ofBitVec (v₁ ^^^ v₂)) := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_xor]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases v₁.getLsbD i <;> cases v₂.getLsbD i <;> cases pad₁.toBitVec.getLsbD i <;> rfl

/-- **`.hid` Transcript Hiding (`shiftCommit_hid_transcript_hiding`, closes `AUDIT_W5_01 C-04`):**
For any two secret `.hid` 64-bit values `v₁, v₂ : BitVec 64` and any `CommitHolder`, under the
involutive one-time-pad shift `pad₂ = pad₁ ^^^ UInt64.ofBitVec (v₁ ^^^ v₂)` at `st.blindNonce`,
`evalSem` of `.shiftCommit` produces **byte-identical public `st.transcript`** and identical
`st.blindNonce`! -/
theorem shiftCommit_hid_transcript_hiding {Sig : AlgSig}
    {Φ : List (Ty Sig × SecrecyLabel)} {pIn : Nat}
    (holder : CommitHolder) (tagWord : UInt64)
    (v₁ v₂ : BitVec 64) (pad₁ : UInt64)
    (φ : PhiEnv Φ) (st : MachineState)
    (hDefaultBlind : st.blindCommit = defaultBlindCommit) :
    let st₁ : MachineState :=
      { st with padTape := fun i => if i == st.blindNonce then some (fun _ => pad₁) else st.padTape i }
    let pad₂ : UInt64 := pad₁ ^^^ UInt64.ofBitVec (v₁ ^^^ v₂)
    let st₂ : MachineState :=
      { st with padTape := fun i => if i == st.blindNonce then some (fun _ => pad₂) else st.padTape i }
    let mkTerm (v : BitVec 64) : Term Sig Φ [] pIn pIn .unit .pub :=
      .shiftCommit holder tagWord .omega ⟨by decide, by decide⟩ .nil
        (.litWord (sec := .hid) v .nil)
        (.ret (Nat.le_refl pIn) (.litUnit (.cons rfl .nil)))
    match (evalSem φ .nil st₁ (mkTerm v₁)).1, (evalSem φ .nil st₂ (mkTerm v₂)).1 with
    | .ok () out₁, .ok () out₂ =>
      out₁.transcript = out₂.transcript ∧ out₁.blindNonce = out₂.blindNonce
    | _, _ => False := by
  intro st₁ pad₂ st₂ mkTerm
  have hCond : (SecrecyLabel.hid == .pub && holder == .localProver) = false := rfl
  dsimp only [mkTerm, evalSem, splitDeltaEnv, evalExpr, st₁, st₂]
  simp only [hCond, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hDefaultBlind]
  refine ⟨?_, trivial⟩
  congr 1
  simp only [defaultBlindCommit, Ty.encodeWords, natToFixedWords, beq_iff_eq,
    show (64 : Nat) ≠ 0 by decide, ↓reduceIte,
    show (64 + 63) / 64 = 1 by decide, maskWords, List.length, u64_ofNat_toNat_eq_ofBitVec, pad₂]
  rw [u64_otp_shift v₁ v₂ pad₁]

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
  simp only [costStaticCircuit, costStaticCircuitEnv, CircuitMetrics.seq,
    exprDegreeEnv_replicate_one]
  exact Nat.le_trans (Nat.le_max_right 1 (exprDegree rhs))
    (Nat.le_max_left (Nat.max 1 (exprDegree rhs))
      (costStaticCircuitEnv (List.replicate Φ.length 1) (1 :: List.replicate Δ.length 1) body).maxDegree)

/-- **Strict `↓_need` vs `↓⁺` Degree Separation (`letNeed_vs_shiftCommit_degree_separation`):**
Feeding `x * x` into `y * y`:
- under `letNeed` (`↓_need`, 0 committed cells), algebraic degree accumulates faithfully to `4`
  (`committedCells = 0 ∧ maxDegree = 4`), closing the chained-squaring degree-laundering hole;
- under `shiftCommit` (`↓⁺`, 1 committed cell), committing the intermediate cell resets wire
  degree to `1` in `body` (`committedCells = 1 ∧ maxDegree = 2`). -/
theorem letNeed_vs_shiftCommit_degree_separation (Sig : AlgSig) (r : Sig.Regime) (p : Nat) :
    let xE : Expr Sig [(.alg r, .pub)] [] (.alg r) .pub := .phiVar (.here rfl) .nil
    let xx : Expr Sig [(.alg r, .pub)] [] (.alg r) .pub := .algBin .mul .nil xE xE
    let tNeed : Term Sig [(.alg r, .pub)] [] p p (.alg r) .pub :=
      .letNeed .omega ⟨by decide, by decide⟩ .nil xx
        (.ret (Nat.le_refl p)
          (.algBin .mul
            (.cons (g₁ := .omega) (g₂ := .omega) (g := .omega) (by decide) (by decide) .nil)
            (.deltaVar (.here (by decide) rfl .nil))
            (.deltaVar (.here (by decide) rfl .nil))))
    let tCommit : Term Sig [(.alg r, .pub)] [] p p (.alg r) .pub :=
      .shiftCommit .localProver 0 .omega ⟨by decide, by decide⟩ .nil xx
        (.ret (Nat.le_refl p)
          (.algBin .mul
            (.cons (g₁ := .omega) (g₂ := .omega) (g := .omega) (by decide) (by decide) .nil)
            (.readCommitted (.deltaVar (.here (by decide) rfl .nil)))
            (.readCommitted (.deltaVar (.here (by decide) rfl .nil)))))
    (costStaticCircuit tNeed).committedCells = 0 ∧
    (costStaticCircuit tNeed).maxDegree = 4 ∧
    (costStaticCircuit tCommit).committedCells = 1 ∧
    (costStaticCircuit tCommit).maxDegree = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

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

/-- Non-degenerate closed witness for `PhiPubEq` on 2-element context
`[(.word 64, .pub), (.word 64, .hid)]` with equal `.pub` word `42#64` and distinct `.hid` words `1#64 ≠ 2#64`. -/
theorem phiPubEq_nonempty_witness :
    PhiPubEq (Sig := stdAlgSig) (Φ := [(.word 64, .pub), (.word 64, .hid)])
      (.cons (42#64) (.cons (1#64) .nil))
      (.cons (42#64) (.cons (2#64) .nil)) ∧
    (1#64 : BitVec 64) ≠ 2#64 :=
  ⟨⟨rfl, trivial⟩, by decide⟩

/-- Non-degenerate closed witness for `DeltaPubEq` on 2-element context
`[⟨.word 64, .omega, .pub⟩, ⟨.word 64, .omega, .hid⟩]` with equal `.pub` word `42#64` and distinct
`.hid` words `1#64 ≠ 2#64`. -/
theorem deltaPubEq_nonempty_witness :
    DeltaPubEq (Sig := stdAlgSig)
      (Δ := [⟨.word 64, .omega, .pub⟩, ⟨.word 64, .omega, .hid⟩])
      (.cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega 42#64)
        (.cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .hid) .omega 1#64) .nil))
      (.cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .omega 42#64)
        (.cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .hid) .omega 2#64) .nil)) ∧
    (1#64 : BitVec 64) ≠ 2#64 :=
  ⟨⟨rfl, trivial⟩, by decide⟩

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
  | .wordToAddr e, φ₁, φ₂, hφ, δ₁, δ₂, hδ => by
    simp only [evalExpr, secrecy_noninterference_expr e φ₁ φ₂ hφ δ₁ δ₂ hδ]; rfl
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
      x₁ = embedBitVec Sig r₁ bv ∧ x₂ = embedBitVec Sig r₂ bv
    | .trapped _ _ => False := by
  exact ⟨rfl, rfl⟩

/-- **Negative Polarity `K^-` Zero-Cell Pullback (`virtPullbackLin_zero_committed_cells`):**
Pulling a linear weight backwards through an $\uparrow^-$ virtual coterm allocates `0` committed
cells and adds `0` algebraic degree growth beyond `Nat.max 1 (exprDegree e)` (never laundering
high-degree expressions downward). -/
theorem virtPullbackLin_zero_committed_cells {Sig : AlgSig}
    {Φ : List (Ty Sig × SecrecyLabel)} {r : Sig.Regime} {p : Nat}
    (w : Sig.Carrier r) (e : Expr Sig Φ [] (.alg r) .pub) :
    let t : Term Sig Φ [] p p (.alg r) .pub :=
      .ret (Nat.le_refl p) (.forceVirt (.virtPullbackLin w (.virtLift 1 e)))
    (costStaticCircuit t).committedCells = 0 ∧
    (costStaticCircuit t).maxDegree = Nat.max 1 (exprDegree e) := by
  refine ⟨rfl, ?_⟩
  simp only [costStaticCircuit, costStaticCircuitEnv, exprDegreeEnv,
    exprDegreeEnv_replicate_one]

/-! ## 9. Polarized Adjoint Mode-Gated Core (`@aramh` `Fire-Triangle`, `DepPar`, `CoSubHole`, `ClairvoyantBook`, `TrCone`) -/

/-! ### 9.1 Mode-Gated Sequent Judgments & Aram's $\uparrow^{M_0}_{K^-}$ `ThunkValK` (`Fire-Triangle` Gate) -/

/-- First-order syntactic negative demand consumer in mode `K^-` (zero host-Lean closures). -/
inductive CotermK (Sig : AlgSig) : Ty Sig → Type where
  | done       {a : Ty Sig} : CotermK Sig a
  | scaleDem   {r : Sig.Regime} (weight : Sig.Carrier r) (k : CotermK Sig (.alg r)) :
      CotermK Sig (.alg r)
  | projFstDem {a b : Ty Sig} (k : CotermK Sig a) : CotermK Sig (.prod a b)
  | projSndDem {a b : Ty Sig} (k : CotermK Sig b) : CotermK Sig (.prod a b)
  | caseDem    {a b : Ty Sig} (kL : CotermK Sig a) (kR : CotermK Sig b) :
      CotermK Sig (.sum a b)
  | bindCutDem {a : Ty Sig} (slotTag : Nat) (k : CotermK Sig a) : CotermK Sig a

/-- Aram's $\uparrow^{M_0}_{K^-}$ upshift: suspends a live mode-`K^-` demand consumer `CotermK`
into an inert first-order data value in mode `.M0`, solving Herbelin's Fire Triangle without
allowing bare `.K` terms to index dependent families. -/
structure ThunkValK (Sig : AlgSig) (a : Ty Sig) where
  demand : CotermK Sig a
  tag    : Nat

/-- Polarized adjoint sort classifying values, mode-`K^-` consumers, upshifted thunks,
and dependent family indices. -/
inductive AdjointSort (Sig : AlgSig) : Type where
  | valTy     (t : Ty Sig)
  | negCoterm (t : Ty Sig)
  | thunkK    (t : Ty Sig)
  | depFamily (idxSort : AdjointSort Sig) (familyTag : Nat)

/-- Mode-gated polarized adjoint typing judgment `AdjointTyped m s`:
enforces `AuroraMode.capabilities m` directly in its typing rules:
- `ofVal`: inert positive value at any mode;
- `ofCotermK`: live `CotermK` demand consumer strictly in mode `.K`;
- `thunkUp`: upshift $\uparrow^{M_0}_{K^-}$ suspending a `K^-` consumer into `.M0`;
- `forceDown`: downshift $\downarrow^{M_0}_{K^-}$ resuming an `.M0` thunk back into `.K`;
- `depIndex`: dependent family indexing requires `m.capabilities.allowsDepElim = true`
  (`.M0` or `.G`, NEVER bare `.K` or `.L`). -/
inductive AdjointTyped (Sig : AlgSig) : AuroraMode → AdjointSort Sig → Type where
  | ofVal {m : AuroraMode} {t : Ty Sig} (v : t.denote) :
      AdjointTyped Sig m (.valTy t)
  | ofCotermK {t : Ty Sig} (k : CotermK Sig t) :
      AdjointTyped Sig .K (.negCoterm t)
  | thunkUp {t : Ty Sig} (k : CotermK Sig t) (tag : Nat) :
      AdjointTyped Sig .M0 (.thunkK t)
  | forceDown {t : Ty Sig} (th : ThunkValK Sig t) :
      AdjointTyped Sig .K (.negCoterm t)
  | depIndex {m : AuroraMode} {idxSort : AdjointSort Sig}
      (hDep : m.capabilities.allowsDepElim = true)
      (idx : AdjointTyped Sig m idxSort) (familyTag : Nat) :
      AdjointTyped Sig m (.depFamily idxSort familyTag)

/-- **Fire-Triangle Gate (`bare_K_cannot_index_dep_family`):**
No bare mode-`.K` derivation can ever index a dependent family (`allowsDepElim = false` on `.K`). -/
theorem bare_K_cannot_index_dep_family {Sig : AlgSig}
    {idxSort : AdjointSort Sig} {familyTag : Nat}
    (d : AdjointTyped Sig .K (.depFamily idxSort familyTag)) : False := by
  cases d with
  | depIndex hDep _ _ => cases hDep

/-- **$\uparrow^{M_0}_{K^-}$ Dependent Indexing Construction (`thunkValK_enables_M0_dep_indexing`):**
Suspending a `K^-` demand consumer via `ThunkValK` ($\uparrow^{M_0}_{K^-}$) constructively inhabits
dependent family indexing in mode `.M0`. -/
@[expose] def thunkValK_enables_M0_dep_indexing {Sig : AlgSig} {t : Ty Sig}
    (th : ThunkValK Sig t) (familyTag : Nat) :
    AdjointTyped Sig .M0 (.depFamily (.thunkK t) familyTag) :=
  .depIndex rfl (.thunkUp th.demand th.tag) familyTag

theorem thunkValK_M0_dep_indexing_sound {Sig : AlgSig} {t : Ty Sig}
    (th : ThunkValK Sig t) (familyTag : Nat) :
    AuroraMode.M0.capabilities.allowsDepElim = true ∧
    AuroraMode.K.capabilities.allowsDepElim = false ∧
    Nonempty (AdjointTyped Sig .M0 (.depFamily (.thunkK t) familyTag)) :=
  ⟨rfl, rfl, ⟨thunkValK_enables_M0_dep_indexing th familyTag⟩⟩

/-! ### 9.2 Co-Dependent Negative Par (`DepPar`) & Multi-Coordinate Vector Coterm Pullback -/

/-- Inner product $\langle x, \alpha \rangle = \sum_i x_i \cdot \alpha_i$ over any `CommRingModel R`. -/
@[expose] def ringDot {R : Type} (C : CommRingModel R) : List R → List R → R
  | [], _ => C.zero
  | _, [] => C.zero
  | x :: xs, a :: as => C.add (C.mul x a) (ringDot C xs as)

/-- Matrix-vector product $(W x)_i = \langle W_i, x \rangle$ over any `CommRingModel R`. -/
@[expose] def ringMatVec {R : Type} (C : CommRingModel R)
    (W : List (List R)) (x : List R) : List R :=
  W.map (fun row => ringDot C row x)

/-- Scalar-vector product $c \cdot v$ over any `CommRingModel R`. -/
@[expose] def ringVecScale {R : Type} (C : CommRingModel R) (c : R) (v : List R) : List R :=
  v.map (C.mul c)

/-- Componentwise vector addition over `CommRingModel R` (padding shorter side with `C.zero`). -/
@[expose] def ringVecAdd {R : Type} (C : CommRingModel R) : List R → List R → List R
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => C.add x y :: ringVecAdd C xs ys

/-- Multi-coordinate negative coterm pullback $\alpha \mapsto W^\top \alpha = \sum_i \alpha_i W_i$
in `0` committed cells over any `CommRingModel R`. -/
@[expose] def pullCotermMatrixAux {R : Type} (C : CommRingModel R) :
    List (List R) → List R → List R
  | [], _ => []
  | _, [] => []
  | row :: rows, a :: as =>
    ringVecAdd C (ringVecScale C a row) (pullCotermMatrixAux C rows as)

/-- Signature-indexed multi-coordinate linear operator pullback `pullCotermMatrix`
($\alpha \mapsto W^\top \alpha$) in `0` committed cells. -/
@[expose] def pullCotermMatrix {Sig : AlgSig} (r : Sig.Regime)
    (W : List (List (Sig.Carrier r))) (alpha : List (Sig.Carrier r)) :
    List (Sig.Carrier r) :=
  pullCotermMatrixAux (Sig.ring r) W alpha

private theorem ringDot_nil_right {R : Type} (C : CommRingModel R) (xs : List R) :
    ringDot C xs [] = C.zero := by
  cases xs <;> rfl

private theorem ringDot_vecAdd_right {R : Type} (C : CommRingModel R) :
    (x u v : List R) →
    ringDot C x (ringVecAdd C u v) = C.add (ringDot C x u) (ringDot C x v)
  | [], _, _ => (C.zero_add C.zero).symm
  | _ :: _, [], v => (C.zero_add _).symm
  | _ :: _, _ :: _, [] => (C.add_zero _).symm
  | x0 :: xs, u0 :: us, v0 :: vs => by
    haveI : Std.Associative C.add := ⟨C.add_assoc⟩
    haveI : Std.Commutative C.add := ⟨C.add_comm⟩
    simp only [ringVecAdd, ringDot, ringDot_vecAdd_right C xs us vs, C.left_distrib]
    ac_rfl

private theorem ringDot_vecScale_right {R : Type} (C : CommRingModel R) :
    (a : R) → (x row : List R) →
    ringDot C x (ringVecScale C a row) = C.mul (ringDot C row x) a
  | a, [], row => by rw [ringDot, ringDot_nil_right, C.zero_mul]
  | a, _ :: _, [] => by simp only [ringVecScale, List.map, ringDot, C.zero_mul]
  | a, x0 :: xs, r0 :: rs => by
    haveI : Std.Associative C.mul := ⟨C.mul_assoc⟩
    haveI : Std.Commutative C.mul := ⟨C.mul_comm⟩
    have ih := ringDot_vecScale_right C a xs rs
    unfold ringVecScale at ih
    simp only [ringVecScale, List.map, ringDot, ih, C.right_distrib]
    congr 1
    ac_rfl

/-- **Bilinear Coterm Pullback Transpose Identity (`pullCotermMatrix_transpose_sound`):**
Over ANY `CommRingModel`, pulling a multi-coordinate verifier demand vector $\alpha$ backwards
through linear operator $W$ (`pullCotermMatrix`) satisfies the exact adjoint identity
$\langle W x, \alpha \rangle = \langle x, W^\top \alpha \rangle$ with zero length preconditions. -/
theorem pullCotermMatrix_transpose_sound {R : Type} (C : CommRingModel R) :
    (W : List (List R)) → (x alpha : List R) →
    ringDot C (ringMatVec C W x) alpha = ringDot C x (pullCotermMatrixAux C W alpha)
  | [], x, _ => by
    simp only [ringMatVec, List.map, ringDot, pullCotermMatrixAux, ringDot_nil_right]
  | _ :: _, x, [] => by
    simp only [ringMatVec, List.map, pullCotermMatrixAux, ringDot_nil_right]
  | row :: rows, x, a :: as => by
    have ih := pullCotermMatrix_transpose_sound C rows x as
    unfold ringMatVec at ih
    simp only [ringMatVec, List.map, ringDot, pullCotermMatrixAux,
      ringDot_vecAdd_right, ringDot_vecScale_right, ih]

/-- Signature-specialized corollary of `pullCotermMatrix_transpose_sound`. -/
theorem pullCotermMatrix_sig_transpose_sound {Sig : AlgSig} (r : Sig.Regime)
    (W : List (List (Sig.Carrier r))) (x alpha : List (Sig.Carrier r)) :
    ringDot (Sig.ring r) (ringMatVec (Sig.ring r) W x) alpha =
    ringDot (Sig.ring r) x (pullCotermMatrix r W alpha) :=
  pullCotermMatrix_transpose_sound (Sig.ring r) W x alpha

/-- Syntactic co-dependent negative par $\bigparr_{\alpha : A^-} B^-(\hat{\alpha})$
(zero host-Lean closures): a suspended consumer choice $\hat{\alpha} : \mathsf{ThunkValK}\;A$
indexes the residual negative obligation schema $B^-(\hat{\alpha})$ via a first-order branch table. -/
structure DepParSpec (Sig : AlgSig) (a b : Ty Sig) where
  choiceTag     : Nat
  residualTable : List (Nat × CotermK Sig b)
  defaultRes    : CotermK Sig b

/-- Resolve the co-dependent residual negative obligation $B^-(\hat{\alpha})$ for consumer choice
`alphaHat : ThunkValK Sig a`. -/
@[expose] def DepParSpec.resolveResidual {Sig : AlgSig} {a b : Ty Sig}
    (spec : DepParSpec Sig a b) (alphaHat : ThunkValK Sig a) : CotermK Sig b :=
  match spec.residualTable.find? (fun entry => entry.1 == alphaHat.tag) with
  | some (_, k) => k
  | none        => spec.defaultRes

theorem depPar_resolves_indexed_residual {Sig : AlgSig} {a b : Ty Sig}
    (tag₁ tag₂ : Nat) (hNe : tag₁ ≠ tag₂)
    (k₁ k₂ kDef : CotermK Sig b) (d₁ d₂ : CotermK Sig a) :
    let spec : DepParSpec Sig a b :=
      { choiceTag := 0, residualTable := [(tag₁, k₁), (tag₂, k₂)], defaultRes := kDef }
    spec.resolveResidual ⟨d₁, tag₁⟩ = k₁ ∧
    spec.resolveResidual ⟨d₂, tag₂⟩ = k₂ := by
  have hF : (tag₁ == tag₂) = false := beq_eq_false_iff_ne.mpr hNe
  simp [DepParSpec.resolveResidual, List.find?, hF]

/-! ### 9.3 Co-Dependent Subtractive Coroutine Holes (`CoSubHole`) & `BranchRights` Coupled to `BunchedUmem` -/

/-- Branch continuation rights coupling a 64-bit allowed-arms bitmask with a live
`Aurora.Core.Umem.UmemView` resource view. -/
structure BranchRights where
  allowedArmsMask : BitVec 64
  heldView        : Aurora.Core.Umem.UmemView

/-- A coroutine branch may be snapshotted for multi-shot resumption iff its `heldView` contains
zero exclusive leaves (`!hasExcl br.heldView`). -/
@[expose] def canSnapshotMultiShot (br : BranchRights) : Bool :=
  !Aurora.Core.Umem.hasExcl br.heldView

/-- Check whether branch arm `armIdx` (`0 ≤ armIdx < 64`) is enabled in `br.allowedArmsMask`. -/
@[expose] def BranchRights.allowsArm (br : BranchRights) (armIdx : Nat) : Bool :=
  decide (armIdx < 64) && br.allowedArmsMask.getLsbD armIdx

/-- **`BranchRights` Multi-Shot Snapshot Characterization (`branchRights_snapshot_iff_pcmCore`):**
`canSnapshotMultiShot br = true` iff `br.heldView` equals its Iris persistent core
`pcmCore br.heldView` (direct consequence of `Aurora.Core.Umem.pcmCore_eq_self_iff_no_excl`). -/
theorem branchRights_snapshot_iff_pcmCore (br : BranchRights) :
    canSnapshotMultiShot br = true ↔
      Aurora.Core.Umem.pcmCore br.heldView = br.heldView := by
  rw [Aurora.Core.Umem.pcmCore_eq_self_iff_no_excl]
  unfold canSnapshotMultiShot
  cases Aurora.Core.Umem.hasExcl br.heldView <;> decide

/-- First-order syntactic relational predicate checked when filling a subtractive coroutine hole
`CoSubHole` (zero host-Lean closures, never trivially vacuous). -/
inductive DemandRel where
  | eqPlugWords    (expectedPlug : List UInt64)
  | matchFirstWord (expectedXor  : UInt64)
  | prefixMatchesPos
  | conj           (r₁ r₂ : DemandRel)
  deriving DecidableEq, Repr

/-- Evaluate a first-order `DemandRel` over `(posPayloadWords, plugWords)`. -/
@[expose] def DemandRel.eval (posWords plugWords : List UInt64) : DemandRel → Bool
  | .eqPlugWords exp => plugWords == exp
  | .matchFirstWord x =>
    match posWords, plugWords with
    | p :: _, q :: _ => (p ^^^ q) == x
    | _, _ => false
  | .prefixMatchesPos =>
    match posWords, plugWords with
    | p :: _, q :: _ => p == q
    | _, _ => false
  | .conj r₁ r₂ => r₁.eval posWords plugWords && r₂.eval posWords plugWords

/-- First-order syntactic demand contract guarding a co-dependent subtractive coroutine hole:
checks BOTH `br.allowsArm armIdx` AND the relational predicate `rel` over `(posWords, plugWords)`. -/
structure DemandContract where
  armIdx          : Nat
  rel             : DemandRel
  predicateHandle : Option CamHandle := none
  deriving DecidableEq, Repr

@[expose] def DemandContract.check (br : BranchRights) (c : DemandContract)
    (posWords plugWords : List UInt64) : Bool :=
  br.allowsArm c.armIdx && c.rel.eval posWords plugWords

/-- Evaluate an optional `CamHandle`-backed demand predicate residing inside a `HomoiconicArena`:
when `c.predicateHandle = some h`, verifies `h` is a valid non-`@Hid` closed node in `A`
matching `c.rel` (zero opaque host closures). -/
@[expose] def DemandContract.checkWithArena (A : HomoiconicArena) (br : BranchRights)
    (c : DemandContract) (posWords plugWords : List UInt64) : Bool :=
  let baseOk := c.check br posWords plugWords
  match c.predicateHandle with
  | none => baseOk
  | some h =>
    match A.summaries[h.toNat]? with
    | some sum => baseOk && !sum.hasHid && decide (sum.freeDepth16 = 0)
    | none     => false

/-- Co-dependent subtractive coroutine hole $A^+ \setminus_{\alpha : B^-} C^+(\hat{\alpha})$
anchored to a linear `.exclLeaf (.soonSlot slotIdx gen)` token at nibble path `slotPath` in
`Aurora.Core.Umem.UmemView`. -/
structure CoSubHole (Sig : AlgSig) (posA negB : Ty Sig) where
  slotPath : Aurora.Core.Umem.NibPath
  slotIdx  : Nat
  gen      : Nat
  payload  : posA.denote
  rights   : BranchRights
  contract : DemandContract

/-- Park a co-dependent subtractive coroutine hole against a live `UmemView`, succeeding only
when `view` currently owns `.exclLeaf (.soonSlot slotIdx gen)` at `slotPath`. -/
@[expose] def parkCoSubUmem {Sig : AlgSig} {posA negB : Ty Sig}
    (view : Aurora.Core.Umem.UmemView)
    (slotPath : Aurora.Core.Umem.NibPath) (slotIdx gen : Nat)
    (payload : posA.denote) (rights : BranchRights) (contract : DemandContract) :
    Option (CoSubHole Sig posA negB) :=
  if Aurora.Core.Umem.exclAt slotPath view == some (.soonSlot slotIdx gen) then
    some { slotPath := slotPath
           slotIdx  := slotIdx
           gen      := gen
           payload  := payload
           rights   := rights
           contract := contract }
  else
    none

/-- Fill a parked `CoSubHole` over a real `UmemView`:
1. verifies `view` still holds `.exclLeaf (.soonSlot hole.slotIdx hole.gen)` at `hole.slotPath`;
2. checks `hole.contract.check hole.rights (posA.encodeWords hole.payload) (negB.encodeWords plug)`;
3. consumes the `SoonSlot` via `Aurora.Core.Umem.complementView [hole.slotPath] view`,
   returning `((hole.payload, plug), consumedView)`. -/
@[expose] def fillCoSubUmem {Sig : AlgSig} {posA negB : Ty Sig}
    (view : Aurora.Core.Umem.UmemView)
    (hole : CoSubHole Sig posA negB) (plug : negB.denote) :
    Option ((posA.denote × negB.denote) × Aurora.Core.Umem.UmemView) :=
  if Aurora.Core.Umem.exclAt hole.slotPath view == some (.soonSlot hole.slotIdx hole.gen) &&
     hole.contract.check hole.rights (posA.encodeWords hole.payload) (negB.encodeWords plug) then
    let viewAfter := Aurora.Core.Umem.complementView [hole.slotPath] view
    some ((hole.payload, plug), viewAfter)
  else
    none

private theorem pathSelected_singleton_self :
    (p : Aurora.Core.Umem.NibPath) → Aurora.Core.Umem.pathSelected [p] p = true
  | [] => rfl
  | i :: rest => by
    have hStep : Aurora.Core.Umem.stepSupport i [i :: rest] = [rest] := by
      simp [Aurora.Core.Umem.stepSupport]
    simp only [Aurora.Core.Umem.pathSelected, Aurora.Core.Umem.hasRootPath, List.any,
      List.isEmpty, Bool.false_or, hStep]
    exact pathSelected_singleton_self rest

/-- **Arm-Mask Rejection (`fillCoSubUmem_rejects_disallowed_arm`):**
Filling a `CoSubHole` whose contract targets an arm disabled in `hole.rights.allowedArmsMask`
is unconditionally rejected (`none`). -/
theorem fillCoSubUmem_rejects_disallowed_arm {Sig : AlgSig} {posA negB : Ty Sig}
    (view : Aurora.Core.Umem.UmemView)
    (hole : CoSubHole Sig posA negB) (plug : negB.denote)
    (hDisallowed : hole.rights.allowsArm hole.contract.armIdx = false) :
    fillCoSubUmem view hole plug = none := by
  unfold fillCoSubUmem DemandContract.check
  rw [hDisallowed]
  simp

/-- **Strict Exact-Once `SoonSlot` Consumption (`fillCoSubUmem_consumes_soonSlot_once`):**
Any successful `fillCoSubUmem view hole plug = some (res, viewAfter)` permanently removes the
`.soonSlot` token at `hole.slotPath` from `viewAfter` (`exclAt hole.slotPath viewAfter = none`),
so every subsequent fill attempt on `viewAfter` returns `none`. -/
theorem fillCoSubUmem_consumes_soonSlot_once {Sig : AlgSig} {posA negB : Ty Sig}
    (view viewAfter : Aurora.Core.Umem.UmemView)
    (hole : CoSubHole Sig posA negB) (plug plug₂ : negB.denote)
    (res : posA.denote × negB.denote)
    (hFill : fillCoSubUmem view hole plug = some (res, viewAfter)) :
    Aurora.Core.Umem.exclAt hole.slotPath viewAfter = none ∧
    fillCoSubUmem viewAfter hole plug₂ = none := by
  unfold fillCoSubUmem at hFill
  split at hFill
  · injection hFill with hPair
    injection hPair with _ hViewEq
    subst hViewEq
    have hGone :
        Aurora.Core.Umem.exclAt hole.slotPath
          (Aurora.Core.Umem.complementView [hole.slotPath] view) = none := by
      rw [Aurora.Core.Umem.exclAt_complementView, pathSelected_singleton_self hole.slotPath]
      rfl
    refine ⟨hGone, ?_⟩
    unfold fillCoSubUmem
    rw [hGone]
    simp
  · cases hFill

/-- Concrete positive witness: parking and filling a `CoSubHole` over a real `.soonSlot` view
succeeds on an allowed arm and consumes the `SoonSlot` to `.hole`. -/
theorem parkAndFillCoSubUmem_valid_witness :
    let view : Aurora.Core.Umem.UmemView := .exclLeaf (.soonSlot 3 1)
    let br : BranchRights := { allowedArmsMask := 0b10#64, heldView := view }
    let contract : DemandContract := { armIdx := 1, rel := .prefixMatchesPos }
    match parkCoSubUmem (Sig := stdAlgSig) (posA := .word 64) (negB := .word 64)
        view [] 3 1 99#64 br contract with
    | some hole =>
      match fillCoSubUmem view hole 99#64 with
      | some ((p, q), vAfter) =>
        p = 99#64 ∧ q = 99#64 ∧ Aurora.Core.Umem.exclAt [] vAfter = none
      | none => False
    | none => False := by
  simp [parkCoSubUmem, fillCoSubUmem, Aurora.Core.Umem.exclAt, DemandContract.check,
    BranchRights.allowsArm, DemandRel.eval, Ty.encodeWords, natToFixedWords,
    Aurora.Core.Umem.complementView, Aurora.Core.Umem.hasRootPath]
  rfl

/-! ### 9.4 `ClairvoyantBook` 1-Bit-Advice Rank-Guarded `↓_need` & `↑_coneed` Join Points -/

/-- One row of a `ClairvoyantBook` memo table: key `(fnId, argWord)`, result `resWord`,
well-founded call rank `rank`, 1-bit demand advice `needed`, and optional callee key edges
`calleeKeys` checked for strict rank descent (`callee.rank < caller.rank`). -/
structure ClairvoyantRow where
  fnId       : UInt64
  argWord    : UInt64
  resWord    : UInt64
  rank       : UInt64
  needed     : Bool
  calleeKeys : List (UInt64 × UInt64) := []
  deriving DecidableEq, Repr, Inhabited

/-- Strict lexicographic ordering on `(fnId, argWord)`. -/
@[expose] def clairvoyantKeyLt (a b : ClairvoyantRow) : Bool :=
  decide (a.fnId.toNat < b.fnId.toNat ∨ (a.fnId = b.fnId ∧ a.argWord.toNat < b.argWord.toNat))

/-- Strictly increasing `(fnId, argWord)` ordering check across a `ClairvoyantBook`. -/
@[expose] def isStrictlySortedClairvoyant : List ClairvoyantRow → Bool
  | [] => true
  | [_] => true
  | r₁ :: r₂ :: rest => clairvoyantKeyLt r₁ r₂ && isStrictlySortedClairvoyant (r₂ :: rest)

/-- Lookup a `(fnId, argWord)` key in a `ClairvoyantBook`. -/
@[expose] def lookupClairvoyant (rows : List ClairvoyantRow) (fnId argWord : UInt64) :
    Option ClairvoyantRow :=
  rows.find? (fun r => r.fnId == fnId && r.argWord == argWord)

/-- Verify strict rank descent (`callee.rank < row.rank`) and demand closure (`row.needed → callee.needed`)
across every recorded call edge of `row`. -/
@[expose] def checkRankDescent (allRows : List ClairvoyantRow) (row : ClairvoyantRow) : Bool :=
  row.calleeKeys.all fun (cfn, carg) =>
    match lookupClairvoyant allRows cfn carg with
    | some callee => decide (callee.rank.toNat < row.rank.toNat) && (!row.needed || callee.needed)
    | none => false

/-- Whole-book verifier for a `ClairvoyantBook`: enforces strict lexicographic key uniqueness
and well-founded rank descent on every call edge. -/
@[expose] def checkClairvoyantBook (rows : List ClairvoyantRow) : Bool :=
  isStrictlySortedClairvoyant rows && rows.all (checkRankDescent rows)

/-- Result of evaluating a 1-bit-advice `↓_need` memoized demand against a `ClairvoyantBook`. -/
structure ClairvoyantEvalResult where
  resultWord     : Option UInt64
  committedCells : Nat
  deriving DecidableEq, Repr

/-- Evaluate a `↓_need` demand with 1-bit advice `needed`:
- `needed = false` skips evaluation at `0` committed cells;
- `needed = true` looks up the unique certified row in `book` (`1` committed cell). -/
@[expose] def evalClairvoyantNeed (book : List ClairvoyantRow)
    (fnId argWord : UInt64) (needed : Bool) : ClairvoyantEvalResult :=
  if !needed then
    { resultWord := none, committedCells := 0 }
  else
    match lookupClairvoyant book fnId argWord with
    | some row =>
      if row.needed then
        { resultWord := some row.resWord, committedCells := 1 }
      else
        { resultWord := none, committedCells := 0 }
    | none =>
      { resultWord := none, committedCells := 0 }

private theorem clairvoyantKeyLt_trans {a b c : ClairvoyantRow}
    (hab : clairvoyantKeyLt a b = true) (hbc : clairvoyantKeyLt b c = true) :
    clairvoyantKeyLt a c = true := by
  simp only [clairvoyantKeyLt, decide_eq_true_eq] at hab hbc ⊢
  rcases hab with h1 | ⟨hEq1, h2⟩ <;> rcases hbc with h3 | ⟨hEq2, h4⟩
  · exact Or.inl (Nat.lt_trans h1 h3)
  · rw [← hEq2]; exact Or.inl h1
  · rw [hEq1]; exact Or.inl h3
  · exact Or.inr ⟨hEq1.trans hEq2, Nat.lt_trans h2 h4⟩

private theorem clairvoyantKeyLt_ne_key {a b : ClairvoyantRow}
    (hlt : clairvoyantKeyLt a b = true) (hFn : a.fnId = b.fnId) (hArg : a.argWord = b.argWord) :
    False := by
  simp only [clairvoyantKeyLt, decide_eq_true_eq, hFn, hArg] at hlt
  omega

private theorem sortedClairvoyant_head_lt_mem :
    (a : ClairvoyantRow) → (xs : List ClairvoyantRow) →
    isStrictlySortedClairvoyant (a :: xs) = true →
    ∀ b ∈ xs, clairvoyantKeyLt a b = true
  | _, [], _, _, hMem => by cases hMem
  | a, x :: xs, hSort, b, hMem => by
    simp only [isStrictlySortedClairvoyant, Bool.and_eq_true] at hSort
    obtain ⟨hax, hRest⟩ := hSort
    rcases List.mem_cons.mp hMem with rfl | hInXs
    · exact hax
    · exact clairvoyantKeyLt_trans hax (sortedClairvoyant_head_lt_mem x xs hRest b hInXs)

private theorem sortedClairvoyant_key_unique :
    (rows : List ClairvoyantRow) →
    isStrictlySortedClairvoyant rows = true →
    ∀ r₁ ∈ rows, ∀ r₂ ∈ rows, r₁.fnId = r₂.fnId → r₁.argWord = r₂.argWord → r₁ = r₂
  | [], _, _, h1, _, _, _, _ => by cases h1
  | a :: xs, hSort, r₁, h1, r₂, h2, hFn, hArg => by
    rcases List.mem_cons.mp h1 with rfl | h1xs <;>
    rcases List.mem_cons.mp h2 with rfl | h2xs
    · rfl
    · exact False.elim (clairvoyantKeyLt_ne_key
        (sortedClairvoyant_head_lt_mem r₁ xs hSort r₂ h2xs) hFn hArg)
    · exact False.elim (clairvoyantKeyLt_ne_key
        (sortedClairvoyant_head_lt_mem r₂ xs hSort r₁ h1xs) hFn.symm hArg.symm)
    · have hSortXs : isStrictlySortedClairvoyant xs = true := by
        cases xs with
        | nil => rfl
        | cons _ _ =>
          simp only [isStrictlySortedClairvoyant, Bool.and_eq_true] at hSort
          exact hSort.2
      exact sortedClairvoyant_key_unique xs hSortXs r₁ h1xs r₂ h2xs hFn hArg

private theorem lookupClairvoyant_of_sorted_mem :
    (rows : List ClairvoyantRow) →
    isStrictlySortedClairvoyant rows = true →
    ∀ r ∈ rows, lookupClairvoyant rows r.fnId r.argWord = some r
  | [], _, _, hMem => by cases hMem
  | a :: xs, hSort, r, hMem => by
    unfold lookupClairvoyant
    simp only [List.find?]
    rcases List.mem_cons.mp hMem with rfl | hInXs
    · simp only [beq_self_eq_true, Bool.and_self]
    · have hLt : clairvoyantKeyLt a r = true :=
        sortedClairvoyant_head_lt_mem a xs hSort r hInXs
      have hNe : (a.fnId == r.fnId && a.argWord == r.argWord) = false := by
        cases hEq : (a.fnId == r.fnId && a.argWord == r.argWord) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hEq
          exact False.elim (clairvoyantKeyLt_ne_key hLt hEq.1 hEq.2)
      rw [hNe]
      have hSortXs : isStrictlySortedClairvoyant xs = true := by
        cases xs with
        | nil => rfl
        | cons _ _ =>
          simp only [isStrictlySortedClairvoyant, Bool.and_eq_true] at hSort
          exact hSort.2
      exact lookupClairvoyant_of_sorted_mem xs hSortXs r hInXs

/-- **Unique Certified Memo Lookup (`clairvoyantBook_lookup_unique`):**
In any valid `ClairvoyantBook` (`checkClairvoyantBook book = true`), every `(fnId, argWord)` key
uniquely determines its row (`r₁ = r₂`) and `lookupClairvoyant book r₁.fnId r₁.argWord = some r₁`. -/
theorem clairvoyantBook_lookup_unique (book : List ClairvoyantRow)
    (hBook : checkClairvoyantBook book = true)
    (r₁ r₂ : ClairvoyantRow) (h₁ : r₁ ∈ book) (h₂ : r₂ ∈ book)
    (hFn : r₁.fnId = r₂.fnId) (hArg : r₁.argWord = r₂.argWord) :
    r₁ = r₂ ∧ lookupClairvoyant book r₁.fnId r₁.argWord = some r₁ := by
  simp only [checkClairvoyantBook, Bool.and_eq_true] at hBook
  exact ⟨sortedClairvoyant_key_unique book hBook.1 r₁ h₁ r₂ h₂ hFn hArg,
         lookupClairvoyant_of_sorted_mem book hBook.1 r₁ h₁⟩

/-- **1-Bit-Advice Zero-Cell Skip (`clairvoyantNeed_unneeded_zero_cells`):**
When the 1-bit demand advice is `needed = false`, `evalClairvoyantNeed` skips evaluation with
strictly `0` committed cells and `resultWord = none`. -/
theorem clairvoyantNeed_unneeded_zero_cells (book : List ClairvoyantRow)
    (fnId argWord : UInt64) :
    (evalClairvoyantNeed book fnId argWord false).committedCells = 0 ∧
    (evalClairvoyantNeed book fnId argWord false).resultWord = none :=
  ⟨rfl, rfl⟩

/-- When `needed = true` on a valid `ClairvoyantBook` containing needed row `r`,
`evalClairvoyantNeed` resolves uniquely to `some r.resWord` with `1` committed cell. -/
theorem clairvoyantNeed_needed_returns_unique_row (book : List ClairvoyantRow)
    (hBook : checkClairvoyantBook book = true)
    (r : ClairvoyantRow) (hMem : r ∈ book) (hNeed : r.needed = true) :
    evalClairvoyantNeed book r.fnId r.argWord true =
      { resultWord := some r.resWord, committedCells := 1 } := by
  have hLk := (clairvoyantBook_lookup_unique book hBook r r hMem hMem rfl rfl).2
  simp only [evalClairvoyantNeed, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLk, hNeed]

/-- Concrete 2-row rank-descending `ClairvoyantBook` acceptance witness (`callee.rank = 1 < 2`). -/
theorem clairvoyantBook_valid_witness :
    let baseRow : ClairvoyantRow :=
      { fnId := 1, argWord := 0, resWord := 1, rank := 1, needed := true, calleeKeys := [] }
    let callerRow : ClairvoyantRow :=
      { fnId := 1, argWord := 1, resWord := 2, rank := 2, needed := true, calleeKeys := [(1, 0)] }
    checkClairvoyantBook [baseRow, callerRow] = true := by
  decide

/-- First-order basic-block target in a zero-closure `↑_coneed` control join-point table. -/
structure ConeedJoinBlock where
  joinId         : Nat
  targetPc       : BitVec 64
  argMask        : BitVec 64
  committedCells : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Zero-closure `↑_coneed` join-point dispatch table mapping join IDs directly to basic-block targets. -/
structure ConeedJoinTable where
  blocks       : List ConeedJoinBlock
  defaultBlock : ConeedJoinBlock
  deriving DecidableEq, Repr

@[expose] def ConeedJoinTable.dispatch (tbl : ConeedJoinTable) (joinId : Nat) :
    ConeedJoinBlock :=
  match tbl.blocks.find? (fun b => b.joinId == joinId) with
  | some blk => blk
  | none     => tbl.defaultBlock

theorem coneedJoinTable_zero_cells_dispatch (tbl : ConeedJoinTable) (joinId : Nat)
    (hAllZero : tbl.blocks.all (fun b => b.committedCells == 0) = true)
    (hDefZero : tbl.defaultBlock.committedCells = 0) :
    (tbl.dispatch joinId).committedCells = 0 := by
  unfold ConeedJoinTable.dispatch
  cases hFind : tbl.blocks.find? (fun b => b.joinId == joinId) with
  | none => exact hDefZero
  | some blk =>
    have hMem : blk ∈ tbl.blocks := List.mem_of_find?_eq_some hFind
    have hZ := List.all_eq_true.mp hAllZero blk hMem
    exact beq_iff_eq.mp hZ

/-! ### 9.5 Monogamous Causal Coin-Wire Support Cones (`TrCone`, `CoinInCone`) -/

/-- Unique linear Fiat-Shamir transcript sponge token indexed by the exact set `absorbed : List Nat`
of commitment IDs absorbed so far (enforcing monogamous `id ∉ S` absorption). -/
structure TrCone (absorbed : List Nat) where
  spongeWord    : UInt64
  squeezeCursor : Nat
  deriving DecidableEq, Repr

/-- Persistent squeezed Fiat-Shamir coin token carrying derived challenge word `val : UInt64`
and statically pinned to the exact causal support cone `support : List Nat` of commitments
absorbed *strictly before* the squeeze. -/
structure CoinInCone (support : List Nat) where
  val : UInt64
  deriving DecidableEq, Repr

/-- Monogamous absorption into `TrCone S`: rejects duplicate absorption of any commitment ID
already in `S` (`id ∈ S`), returning `none`; otherwise advances the sponge to `TrCone (id :: S)`. -/
@[expose] def absorbIntoCone {S : List Nat} (id : Nat) (commitWord : UInt64)
    (tr : TrCone S) : Option (TrCone (id :: S)) :=
  if S.contains id then
    none
  else
    let nextWord := defaultSponge [tr.spongeWord, UInt64.ofNat id, commitWord] tr.squeezeCursor
    some { spongeWord := nextWord, squeezeCursor := tr.squeezeCursor }

/-- Squeeze a persistent `CoinInCone S` from `TrCone S`, freezing its causal support cone at `S`. -/
@[expose] def squeezeFromCone {S : List Nat} (tr : TrCone S) : TrCone S × CoinInCone S :=
  let coinWord := defaultSponge [tr.spongeWord, squeezeDomainMarker tr.squeezeCursor] tr.squeezeCursor
  let nextSponge := defaultSponge [tr.spongeWord, coinWord] (tr.squeezeCursor + 1)
  ({ spongeWord := nextSponge, squeezeCursor := tr.squeezeCursor + 1 }, { val := coinWord })

/-- Causal soundness guard verifying that every commitment ID in `requiredCommits` lies inside
the coin's pre-squeeze support cone `S`. -/
@[expose] def checkCausalGuard {S : List Nat} (requiredCommits : List Nat)
    (_coin : CoinInCone S) : Bool :=
  requiredCommits.all (fun id => S.contains id)

/-- **Monogamy of `TrCone` Absorption (`absorbIntoCone_enforces_monogamy`):**
Attempting to absorb an already-absorbed commitment ID `id ∈ S` returns `none`. -/
theorem absorbIntoCone_enforces_monogamy {S : List Nat} (id : Nat) (commitWord : UInt64)
    (tr : TrCone S) (hDup : S.contains id = true) :
    absorbIntoCone id commitWord tr = none := by
  simp only [absorbIntoCone, hDup, ↓reduceIte]

/-- **Premature Challenge Attack Rejection (`premature_challenge_rejected_by_trCone`):**
Mechanizes the defense against `PointerLinkSound.rust_order_attack`:
any coin squeezed *before* commitment `rvId` is absorbed (`S.contains rvId = false`) fails
`checkCausalGuard [rvId] prematureCoin = false` — even after `rvId` is subsequently absorbed
into the sponge inside an outer `letPhi`-shaped continuation — whereas a fresh coin squeezed
*after* `rvId` absorption passes `checkCausalGuard [rvId] postCoin = true`. -/
theorem premature_challenge_rejected_by_trCone {S : List Nat}
    (rvId : Nat) (commitWord : UInt64) (tr₀ : TrCone S)
    (hNotYetAbsorbed : S.contains rvId = false) :
    let (tr₁, prematureCoin) := squeezeFromCone tr₀
    checkCausalGuard [rvId] prematureCoin = false ∧
    (match absorbIntoCone rvId commitWord tr₁ with
     | some trAfter =>
       let (_, postCoin) := squeezeFromCone trAfter
       checkCausalGuard [rvId] prematureCoin = false ∧
       checkCausalGuard [rvId] postCoin = true
     | none => False) := by
  dsimp only [squeezeFromCone, absorbIntoCone, checkCausalGuard]
  simp only [hNotYetAbsorbed, Bool.false_eq_true, ↓reduceIte, List.all, List.contains,
    List.elem_cons, beq_self_eq_true, Bool.and_true, and_self]

/-! ## 10. `ChallengeCodec`, `thetaLoop` Phase Stride, 1-Pass `checkHomoiconicArena`, `System D`, & `∂CBPV` -/

/-! ### 10.1 First-Order `ChallengeCodec` Decoding & Strided `thetaLoop` Phase Soundness -/

/-- Canonical injection from first-order `ChallengeCodec` to `StdRegime`. -/
@[expose] def ChallengeCodec.toStdRegime : ChallengeCodec → StdRegime
  | .gf2       => .gf2
  | .gf2_64    => .gf2_64
  | .gf2_192   => .gf2_192
  | .fp61      => .fp61
  | .cycloModQ => .cycloModQ
  | .intRing   => .intRing

/-- First-order challenge decoder requiring zero opaque host closures. -/
@[expose] def ChallengeCodec.decodeStd (c : ChallengeCodec) (ws : List UInt64) :
    stdAlgSig.Carrier (ChallengeCodec.toStdRegime c) :=
  stdAlgSig.decodeChallengeWords (ChallengeCodec.toStdRegime c) ws

theorem ChallengeCodec.wordCount_eq_stdAlgSig (c : ChallengeCodec) :
    c.wordCount = stdAlgSig.challengeWords (ChallengeCodec.toStdRegime c) := by
  cases c <;> rfl

theorem ChallengeCodec.decodeStd_eq_stdAlgSig (c : ChallengeCodec) (ws : List UInt64) :
    ChallengeCodec.decodeStd c ws = stdAlgSig.decodeChallengeWords (ChallengeCodec.toStdRegime c) ws :=
  rfl

/-- **`thetaLoop` Phase-Stride Soundness (`thetaLoop_phaseStride_sound`):**
A `thetaLoop` with nonzero `phaseStride := 1` whose step body squeezes a fresh `GF2_64`
Fiat-Shamir challenge (`pIn ↝ pIn + 1` per iteration) transitions cleanly across
`pIn ↝ pIn + fuel * phaseStride`, accounts `fuel` squeezes statically in `costStaticCircuit`,
and evaluates cleanly under `evalSem` while advancing `squeezeCursor` and `transcript`! -/
theorem thetaLoop_phaseStride_sound (fuel : Nat) (hPos : 0 < fuel) (st : MachineState) :
    let stepBody : Term stdAlgSig [] [⟨.word 64, .lin, .pub⟩] 0 (0 + 1) (.sum (.word 64) (.word 64)) .pub :=
      .squeezeChallenge .gf2_64 (by decide) .gf2_64
        (.ret (Nat.le_refl 1) (.inr (.deltaVar (.here (by decide) rfl .nil))))
    let contBody : Term stdAlgSig [] [⟨.word 64, .lin, .pub⟩] (0 + fuel * 1) (0 + fuel * 1) (.word 64) .pub :=
      .ret (Nat.le_refl _) (.deltaVar (.here (by decide) rfl .nil))
    let loopTerm : Term stdAlgSig [] [] 0 (0 + fuel * 1) (.word 64) .pub :=
      .thetaLoop (phaseStride := 1) fuel .nil (.litWord 42#64 .nil) stepBody contBody
    (costStaticCircuit loopTerm).transcriptSqueezes = fuel ∧
    match (evalSem .nil .nil st loopTerm).1 with
    | .ok res outSt => res = 42#64 ∧ outSt.squeezeCursor = st.squeezeCursor + 1
    | .trapped _ _ => False := by
  intro stepBody contBody loopTerm
  refine ⟨?_, ?_⟩
  · simp [loopTerm, stepBody, contBody, costStaticCircuit, costStaticCircuitEnv,
      CircuitMetrics.seq, CircuitMetrics.zero]
  · obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp [loopTerm, stepBody, contBody, evalSem, runThetaLoop, splitDeltaEnv,
      evalExpr, mkEntryVal, stdAlgSig, squeezeWords]
    rfl

/-! ### 10.2 1-Pass $O(|A|)$ Bottom-Up Arena Elaborator (`checkHomoiconicArena`) & Soundness -/

/-- Lift a `BinPrim64` opcode directly to `BvBinOp`. -/
@[expose] def binPrim64ToBvBinOp : BinPrim64 → BvBinOp
  | .add    => .add
  | .sub    => .sub
  | .mul    => .mul
  | .bitXor => .bitXor
  | .bitAnd => .bitAnd

/-- Closed 64-bit word `Term` over `stdAlgSig` elaborated from one `HomoiconicArena` slot. -/
abbrev ArenaWordTerm := Term stdAlgSig [] [] 0 0 (.word 64) .pub

/-- Closed 64-bit word `Expr` over `stdAlgSig` with a read-only `MachineState` register oracle
elaborated in one bottom-up $O(|A|)$ pass from `HomoiconicArena`. -/
@[expose] def elaborateNodeStep
    (acc : Array (Option ArenaWordTerm)) (idx : Nat) (node : ArenaNode24) :
    Option ArenaWordTerm :=
  match node with
  | .bvar _ _ => none
  | .opNode (.kernel (.Prim64 (.lit w))) [] _ false =>
    some (.ret (Nat.le_refl 0) (.litWord w.toBitVec .nil))
  | .opNode (.readReg regId) [] _ false =>
    some (.readReg regId .lin ⟨by decide, by decide⟩
      (.ret (Nat.le_refl 0) (.deltaVar (.here (by decide) rfl .nil))))
  | .opNode (.kernel (.Prim64 (.bin bop))) [(0, c₁), (0, c₂)] _ false =>
    if c₁ < idx && c₂ < idx then
      match acc[c₁]?, acc[c₂]? with
      | some (some (.ret _ e₁)), some (some (.ret _ e₂)) =>
        some (.ret (Nat.le_refl 0) (.bvBin (binPrim64ToBvBinOp bop) .nil e₁ e₂))
      | _, _ => none
    else
      none
  | _ => none

/-- 1-pass $O(|A|)$ bottom-up sweep elaborating `A.nodes[0 .. i-1]` into `Array (Option ArenaWordTerm)`. -/
@[expose] def checkHomoiconicArenaLoop (A : HomoiconicArena) :
    Nat → Array (Option ArenaWordTerm) → Array (Option ArenaWordTerm)
  | 0, acc => acc
  | n + 1, acc =>
    let accPrev := checkHomoiconicArenaLoop A n acc
    let slot := match A.nodes[n]? with
      | some nd => elaborateNodeStep accPrev n nd
      | none    => none
    accPrev.push slot

/-- **1-Pass $O(|A|)$ Bottom-Up Arena Elaborator (`checkHomoiconicArena`):**
Validates and elaborates every slot `0 .. A.nodes.size - 1` of a `HomoiconicArena` in a single
bottom-up linear sweep into `Array ArenaWordTerm`, succeeding (`some arr`) iff every slot in
`A` elaborates cleanly. -/
@[expose] def checkHomoiconicArena (A : HomoiconicArena) : Option (Array ArenaWordTerm) :=
  let raw := checkHomoiconicArenaLoop A A.nodes.size #[]
  if raw.all Option.isSome then
    some (raw.map fun o => match o with | some t => t | none => .ret (Nat.le_refl 0) (.litWord 0#64 .nil))
  else
    none

/-- Direct 1-pass $O(|A|)$ bottom-up evaluator on `HomoiconicArena` returning `BitVec 64` per slot. -/
@[expose] def evalHomoiconicArenaLoop (st : MachineState) (A : HomoiconicArena) :
    Nat → Array (Option (BitVec 64)) → Array (Option (BitVec 64))
  | 0, acc => acc
  | n + 1, acc =>
    let accPrev := evalHomoiconicArenaLoop st A n acc
    let val : Option (BitVec 64) :=
      match A.nodes[n]? with
      | some (.opNode (.kernel (.Prim64 (.lit w))) [] _ false) => some w.toBitVec
      | some (.opNode (.readReg regId) [] _ false) => some (st.regs regId)
      | some (.opNode (.kernel (.Prim64 (.bin bop))) [(0, c₁), (0, c₂)] _ false) =>
        if c₁ < n && c₂ < n then
          match accPrev[c₁]?, accPrev[c₂]? with
          | some (some v₁), some (some v₂) => some (evalBvBin (binPrim64ToBvBinOp bop) v₁ v₂)
          | _, _ => none
        else
          none
      | _ => none
    accPrev.push val

@[expose] def evalHomoiconicArena (st : MachineState) (A : HomoiconicArena) (h : CamHandle) :
    Option (BitVec 64) :=
  match (evalHomoiconicArenaLoop st A A.nodes.size #[])[h.toNat]? with
  | some v => v
  | none   => none

private theorem checkHomoiconicArenaLoop_size (A : HomoiconicArena) :
    (n : Nat) → (checkHomoiconicArenaLoop A n #[]).size = n
  | 0 => rfl
  | n + 1 => by
    simp [checkHomoiconicArenaLoop, checkHomoiconicArenaLoop_size A n]

private theorem evalHomoiconicArenaLoop_size (st : MachineState) (A : HomoiconicArena) :
    (n : Nat) → (evalHomoiconicArenaLoop st A n #[]).size = n
  | 0 => rfl
  | n + 1 => by
    simp [evalHomoiconicArenaLoop, evalHomoiconicArenaLoop_size st A n]

private theorem checkHomoiconicArenaLoop_sound_aux (st : MachineState) (A : HomoiconicArena) :
    (n : Nat) →
    ∀ i < n,
      ∀ t : ArenaWordTerm,
        (checkHomoiconicArenaLoop A n #[])[i]? = some (some t) →
        ∃ v : BitVec 64,
          (evalSem .nil .nil st t).1 = .ok v st ∧
          (evalHomoiconicArenaLoop st A n #[])[i]? = some (some v)
  | 0, _, hi, _, _ => by cases hi
  | n + 1, i, hi, t, hAt => by
    have hSzC := checkHomoiconicArenaLoop_size A n
    have hSzE := evalHomoiconicArenaLoop_size st A n
    unfold checkHomoiconicArenaLoop at hAt
    unfold evalHomoiconicArenaLoop
    by_cases hin : i < n
    · have hLtC : i < (checkHomoiconicArenaLoop A n #[]).size := by omega
      have hLtE : i < (evalHomoiconicArenaLoop st A n #[]).size := by omega
      rw [Array.getElem?_push_lt hLtC, ← Array.getElem?_eq_getElem hLtC] at hAt
      obtain ⟨v, hEval, hValAt⟩ := checkHomoiconicArenaLoop_sound_aux st A n i hin t hAt
      rw [Array.getElem?_push_lt hLtE, ← Array.getElem?_eq_getElem hLtE]
      exact ⟨v, hEval, hValAt⟩
    · have hiEq : i = n := by omega
      subst hiEq
      dsimp only at hAt ⊢
      have hPushC :
          ((checkHomoiconicArenaLoop A i #[]).push
            (match A.nodes[i]? with
             | some nd => elaborateNodeStep (checkHomoiconicArenaLoop A i #[]) i nd
             | none    => none))[i]? =
          some (match A.nodes[i]? with
             | some nd => elaborateNodeStep (checkHomoiconicArenaLoop A i #[]) i nd
             | none    => none) := by
        simpa only [hSzC] using
          @Array.getElem?_push_size _ (checkHomoiconicArenaLoop A i #[])
            (match A.nodes[i]? with
             | some nd => elaborateNodeStep (checkHomoiconicArenaLoop A i #[]) i nd
             | none    => none)
      rw [hPushC] at hAt
      have hSlot : (match A.nodes[i]? with
          | some nd => elaborateNodeStep (checkHomoiconicArenaLoop A i #[]) i nd
          | none    => none) = some t := Option.some.inj hAt
      cases hNd : A.nodes[i]? with
      | none => rw [hNd] at hSlot; cases hSlot
      | some nd =>
        rw [hNd] at hSlot
        cases nd with
        | bvar _ _ => simp [elaborateNodeStep] at hSlot
        | opNode op kids weight isHid =>
          cases isHid with
          | true => simp [elaborateNodeStep] at hSlot
          | false =>
            cases op with
            | readReg regId =>
              cases kids with
              | nil =>
                simp [elaborateNodeStep] at hSlot
                subst hSlot
                refine ⟨st.regs regId, rfl, ?_⟩
                simpa only [hSzE] using
                  @Array.getElem?_push_size _ (evalHomoiconicArenaLoop st A i #[]) (some (st.regs regId))
              | cons _ _ => simp [elaborateNodeStep] at hSlot
            | kernel kop =>
              cases kop with
              | Prim64 pop =>
                cases pop with
                | lit w =>
                  cases kids with
                  | nil =>
                    simp [elaborateNodeStep] at hSlot
                    subst hSlot
                    refine ⟨w.toBitVec, rfl, ?_⟩
                    simpa only [hSzE] using
                      @Array.getElem?_push_size _ (evalHomoiconicArenaLoop st A i #[]) (some w.toBitVec)
                  | cons _ _ => simp [elaborateNodeStep] at hSlot
                | bin bop =>
                  cases kids with
                  | nil => simp [elaborateNodeStep] at hSlot
                  | cons p1 rest1 =>
                    cases rest1 with
                    | nil => simp [elaborateNodeStep] at hSlot
                    | cons p2 rest2 =>
                      cases rest2 with
                      | cons _ _ => simp [elaborateNodeStep] at hSlot
                      | nil =>
                        rcases p1 with ⟨k1, c1⟩
                        rcases p2 with ⟨k2, c2⟩
                        cases k1 with
                        | succ _ => simp [elaborateNodeStep] at hSlot
                        | zero =>
                          cases k2 with
                          | succ _ => simp [elaborateNodeStep] at hSlot
                          | zero =>
                            dsimp only [elaborateNodeStep] at hSlot
                            by_cases hBnd : (decide (c1 < i) && decide (c2 < i)) = true
                            · simp only [hBnd, ↓reduceIte] at hSlot
                              simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd
                              cases hC1 : (checkHomoiconicArenaLoop A i #[])[c1]? with
                              | none => simp [hC1] at hSlot
                              | some o1 =>
                                cases o1 with
                                | none => simp [hC1] at hSlot
                                | some t1 =>
                                  cases t1 with
                                  | ret hP1 e1 =>
                                    cases hC2 : (checkHomoiconicArenaLoop A i #[])[c2]? with
                                    | none => simp [hC1, hC2] at hSlot
                                    | some o2 =>
                                      cases o2 with
                                      | none => simp [hC1, hC2] at hSlot
                                      | some t2 =>
                                        cases t2 with
                                        | ret hP2 e2 =>
                                          simp only [hC1, hC2, Option.some.injEq] at hSlot
                                          subst hSlot
                                          obtain ⟨v1, hEv1, hAt1⟩ :=
                                            checkHomoiconicArenaLoop_sound_aux st A i c1 hBnd.1 (.ret hP1 e1) hC1
                                          obtain ⟨v2, hEv2, hAt2⟩ :=
                                            checkHomoiconicArenaLoop_sound_aux st A i c2 hBnd.2 (.ret hP2 e2) hC2
                                          simp only [evalSem] at hEv1 hEv2
                                          have hv1 : evalExpr .nil .nil e1 = v1 := by
                                            injection hEv1
                                          have hv2 : evalExpr .nil .nil e2 = v2 := by
                                            injection hEv2
                                          refine ⟨evalBvBin (binPrim64ToBvBinOp bop) v1 v2, ?_, ?_⟩
                                          · simp [evalSem, evalExpr, splitDeltaEnv, hv1, hv2]
                                          · have hPushE :
                                              ((evalHomoiconicArenaLoop st A i #[]).push
                                                (some (evalBvBin (binPrim64ToBvBinOp bop) v1 v2)))[i]? =
                                              some (some (evalBvBin (binPrim64ToBvBinOp bop) v1 v2)) := by
                                              simpa only [hSzE] using
                                                @Array.getElem?_push_size _ (evalHomoiconicArenaLoop st A i #[])
                                                  (some (evalBvBin (binPrim64ToBvBinOp bop) v1 v2))
                                            simpa [hBnd.1, hBnd.2, hAt1, hAt2] using hPushE
                                        | _ => simp [hC1, hC2] at hSlot
                                  | _ => simp [hC1] at hSlot
                            · simp only [hBnd, Bool.false_eq_true, ↓reduceIte] at hSlot
                              cases hSlot
              | _ => simp [elaborateNodeStep] at hSlot
            | _ => simp [elaborateNodeStep] at hSlot

/-- **1-Pass $O(|A|)$ Arena Elaborator Soundness (`checkHomoiconicArena_sound`):**
Whenever `checkHomoiconicArena A = some terms`, every handle `h` with `h.toNat < A.nodes.size`
elaborates to `terms[h.toNat]` whose `Syntax.evalSem` produces the EXACT same `BitVec 64` result
as direct bottom-up execution `evalHomoiconicArena st A h`! -/
theorem checkHomoiconicArena_sound (A : HomoiconicArena) (terms : Array ArenaWordTerm)
    (st : MachineState) (hCheck : checkHomoiconicArena A = some terms)
    (h : CamHandle) (hLt : h.toNat < A.nodes.size) :
    ∃ (t : ArenaWordTerm) (v : BitVec 64),
      terms[h.toNat]? = some t ∧
      (evalSem .nil .nil st t).1 = .ok v st ∧
      evalHomoiconicArena st A h = some v := by
  unfold checkHomoiconicArena at hCheck
  dsimp only at hCheck
  by_cases hAll : (checkHomoiconicArenaLoop A A.nodes.size #[]).all Option.isSome = true
  · simp only [hAll, ↓reduceIte, Option.some.injEq] at hCheck
    subst hCheck
    have hSz := checkHomoiconicArenaLoop_size A A.nodes.size
    have hIdxLt : h.toNat < (checkHomoiconicArenaLoop A A.nodes.size #[]).size := by omega
    have hIsSome : ((checkHomoiconicArenaLoop A A.nodes.size #[])[h.toNat]).isSome = true := by
      have hAllMem := Array.all_eq_true.mp hAll h.toNat hIdxLt
      exact hAllMem
    cases hElem : (checkHomoiconicArenaLoop A A.nodes.size #[])[h.toNat] with
    | none => rw [hElem] at hIsSome; cases hIsSome
    | some t =>
      have hOpt : (checkHomoiconicArenaLoop A A.nodes.size #[])[h.toNat]? = some (some t) := by
        rw [Array.getElem?_eq_getElem hIdxLt, hElem]
      obtain ⟨v, hEval, hVal⟩ :=
        checkHomoiconicArenaLoop_sound_aux st A A.nodes.size h.toNat hLt t hOpt
      refine ⟨t, v, ?_, hEval, ?_⟩
      · have hMapLt : h.toNat <
            ((checkHomoiconicArenaLoop A A.nodes.size #[]).map
              (fun o => match o with | some x => x | none => .ret (Nat.le_refl 0) (.litWord 0#64 .nil))).size := by
          simp [hIdxLt]
        rw [Array.getElem?_eq_getElem hMapLt, Array.getElem_map, hElem]
      · unfold evalHomoiconicArena
        rw [hVal]
  · simp only [hAll, Bool.false_eq_true, ↓reduceIte] at hCheck
    cases hCheck

/-- Closed concrete witness for `checkHomoiconicArena`: evaluates `(lit 10) + (lit 32)` in a
3-node `HomoiconicArena` directly to `42#64` for every `MachineState` `st`. -/
theorem checkHomoiconicArena_concrete_witness (st : MachineState) :
    let a3 : HomoiconicArena :=
      { nodes := #[
          .opNode (.kernel (.Prim64 (.lit 10))) [] 1 false,
          .opNode (.kernel (.Prim64 (.lit 32))) [] 1 false,
          .opNode (.kernel (.Prim64 (.bin .add))) [(0, 0), (0, 1)] 1 false
        ]
        summaries := #[]
        digests := #[] }
    evalHomoiconicArena st a3 (CamHandle.ofNat 2) = some 42#64 ∧
    (checkHomoiconicArena a3).isSome = true := by
  refine ⟨?_, ?_⟩
  · simp [evalHomoiconicArena, evalHomoiconicArenaLoop, CamHandle.ofNat, CamHandle.toNat,
      evalBvBin, binPrim64ToBvBinOp]
  · simp [checkHomoiconicArena, checkHomoiconicArenaLoop, elaborateNodeStep]

/-! ### 10.3 System D, first-order connectives of Figures 12–18

A binder of each sort extends just that sort at index zero. Binary patterns put
the first component at zero. A terminal observation is an extension of D.
-/
inductive SysDTy where
  | atom (s : SysDPolarity) (id : Nat)
  | unitPos
  | zeroPos
  | tensor (a b : SysDTy)
  | plus (a b : SysDTy)
  | subPos (a : SysDTy)
  | topNeg
  | botNeg
  | withNeg (a b : SysDTy)
  | parNeg (a b : SysDTy)
  | notNeg (a : SysDTy)
  | downShift (s : SysDPolarity) (a : SysDTy)
  | upShift (s : SysDPolarity) (a : SysDTy)
  | liftPos (s : SysDPolarity) (a : SysDTy)
  | liftNeg (s : SysDPolarity) (a : SysDTy)
  deriving DecidableEq

@[expose] def SysDTy.kind : SysDTy → SysDPolarity
  | .atom s _ => s
  | .unitPos => .pos
  | .zeroPos => .pos
  | .tensor _ _ => .pos
  | .plus _ _ => .pos
  | .subPos _ => .pos
  | .topNeg => .neg
  | .botNeg => .neg
  | .withNeg _ _ => .neg
  | .parNeg _ _ => .neg
  | .notNeg _ => .neg
  | .downShift _ _ => .pos
  | .upShift _ _ => .neg
  | .liftPos s _ => s
  | .liftNeg s _ => s

inductive SysDTyKinded : SysDTy → SysDPolarity → Prop where
  | atom {s i} : SysDTyKinded (.atom s i) s
  | unitPos : SysDTyKinded .unitPos .pos
  | zeroPos : SysDTyKinded .zeroPos .pos
  | tensor {A B} : SysDTyKinded A .pos → SysDTyKinded B .pos → SysDTyKinded (.tensor A B) .pos
  | plus {A B} : SysDTyKinded A .pos → SysDTyKinded B .pos → SysDTyKinded (.plus A B) .pos
  | subPos {A} : SysDTyKinded A .neg → SysDTyKinded (.subPos A) .pos
  | topNeg : SysDTyKinded .topNeg .neg
  | botNeg : SysDTyKinded .botNeg .neg
  | withNeg {A B} : SysDTyKinded A .neg → SysDTyKinded B .neg → SysDTyKinded (.withNeg A B) .neg
  | parNeg {A B} : SysDTyKinded A .neg → SysDTyKinded B .neg → SysDTyKinded (.parNeg A B) .neg
  | notNeg {A} : SysDTyKinded A .pos → SysDTyKinded (.notNeg A) .neg
  | downShift {s A} : SysDTyKinded A s → SysDTyKinded (.downShift s A) .pos
  | upShift {s A} : SysDTyKinded A s → SysDTyKinded (.upShift s A) .neg
  | liftPos {s A} : SysDTyKinded A .pos → SysDTyKinded (.liftPos s A) s
  | liftNeg {s A} : SysDTyKinded A .neg → SysDTyKinded (.liftNeg s A) s

theorem SysDTyKinded.kind_eq {A s} (h : SysDTyKinded A s) : A.kind = s := by
  cases h <;> rfl

mutual
  inductive ProdD where
    | var (a : Nat)
    | mu (a : CmdD)
    | unitVal
    | pairVal (a : ProdD) (b : ProdD)
    | inlVal (a : ProdD)
    | inrVal (a : ProdD)
    | subVal (a : ConsD)
    | lamWith (a : CmdD) (b : CmdD)
    | lamPar (a : CmdD)
    | lamBot (a : CmdD)
    | lamTop
    | lamNot (a : CmdD)
    | downVal (a : ProdD)
    | lamUp (a : CmdD)
    | liftVal (a : ProdD)
    | lamLift (a : CmdD)
    deriving DecidableEq

  inductive ConsD where
    | covar (a : Nat)
    | muTilde (a : CmdD)
    | lamUnit (a : CmdD)
    | lamZero
    | lamPair (a : CmdD)
    | casePlus (a : CmdD) (b : CmdD)
    | lamSub (a : CmdD)
    | proj1 (a : ConsD)
    | proj2 (a : ConsD)
    | parObs (a : ConsD) (b : ConsD)
    | botObs
    | notObs (a : ProdD)
    | lamDown (a : CmdD)
    | upObs (a : ConsD)
    | lamLiftPos (a : CmdD)
    | liftObs (a : ConsD)
    deriving DecidableEq

  inductive CmdD where
    | cut (a : ProdD) (b : SysDTy) (c : SysDPolarity) (d : ConsD)
    | done (a : Nat)
    deriving DecidableEq

end

@[expose] def liftDIndex (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => r n + 1

mutual
  @[expose] def renProdD (r q : Nat → Nat) : ProdD → ProdD
    | .var a => .var (r a)
    | .mu a => .mu (renCmdD r (liftDIndex q) a)
    | .unitVal => .unitVal
    | .pairVal a b => .pairVal (renProdD r q a) (renProdD r q b)
    | .inlVal a => .inlVal (renProdD r q a)
    | .inrVal a => .inrVal (renProdD r q a)
    | .subVal a => .subVal (renConsD r q a)
    | .lamWith a b => .lamWith (renCmdD r (liftDIndex q) a) (renCmdD r (liftDIndex q) b)
    | .lamPar a => .lamPar (renCmdD r (liftDIndex (liftDIndex q)) a)
    | .lamBot a => .lamBot (renCmdD r q a)
    | .lamTop => .lamTop
    | .lamNot a => .lamNot (renCmdD (liftDIndex r) q a)
    | .downVal a => .downVal (renProdD r q a)
    | .lamUp a => .lamUp (renCmdD r (liftDIndex q) a)
    | .liftVal a => .liftVal (renProdD r q a)
    | .lamLift a => .lamLift (renCmdD r (liftDIndex q) a)

  @[expose] def renConsD (r q : Nat → Nat) : ConsD → ConsD
    | .covar a => .covar (q a)
    | .muTilde a => .muTilde (renCmdD (liftDIndex r) q a)
    | .lamUnit a => .lamUnit (renCmdD r q a)
    | .lamZero => .lamZero
    | .lamPair a => .lamPair (renCmdD (liftDIndex (liftDIndex r)) q a)
    | .casePlus a b => .casePlus (renCmdD (liftDIndex r) q a) (renCmdD (liftDIndex r) q b)
    | .lamSub a => .lamSub (renCmdD r (liftDIndex q) a)
    | .proj1 a => .proj1 (renConsD r q a)
    | .proj2 a => .proj2 (renConsD r q a)
    | .parObs a b => .parObs (renConsD r q a) (renConsD r q b)
    | .botObs => .botObs
    | .notObs a => .notObs (renProdD r q a)
    | .lamDown a => .lamDown (renCmdD (liftDIndex r) q a)
    | .upObs a => .upObs (renConsD r q a)
    | .lamLiftPos a => .lamLiftPos (renCmdD (liftDIndex r) q a)
    | .liftObs a => .liftObs (renConsD r q a)

  @[expose] def renCmdD (r q : Nat → Nat) : CmdD → CmdD
    | .cut a b c d => .cut (renProdD r q a) b c (renConsD r q d)
    | .done a => .done a

end

structure DSub where
  var : Nat → ProdD
  covar : Nat → ConsD

@[expose] def DSub.left (σ : DSub) : DSub :=
  ⟨fun i => match i with
    | 0 => .var 0
    | n + 1 => renProdD Nat.succ id (σ.var n),
   fun i => renConsD Nat.succ id (σ.covar i)⟩

@[expose] def DSub.right (σ : DSub) : DSub :=
  ⟨fun i => renProdD id Nat.succ (σ.var i),
   fun i => match i with
    | 0 => .covar 0
    | n + 1 => renConsD id Nat.succ (σ.covar n)⟩

mutual
  @[expose] def substProdD (σ : DSub) : ProdD → ProdD
    | .var a => σ.var a
    | .mu a => .mu (substCmdD σ.right a)
    | .unitVal => .unitVal
    | .pairVal a b => .pairVal (substProdD σ a) (substProdD σ b)
    | .inlVal a => .inlVal (substProdD σ a)
    | .inrVal a => .inrVal (substProdD σ a)
    | .subVal a => .subVal (substConsD σ a)
    | .lamWith a b => .lamWith (substCmdD σ.right a) (substCmdD σ.right b)
    | .lamPar a => .lamPar (substCmdD σ.right.right a)
    | .lamBot a => .lamBot (substCmdD σ a)
    | .lamTop => .lamTop
    | .lamNot a => .lamNot (substCmdD σ.left a)
    | .downVal a => .downVal (substProdD σ a)
    | .lamUp a => .lamUp (substCmdD σ.right a)
    | .liftVal a => .liftVal (substProdD σ a)
    | .lamLift a => .lamLift (substCmdD σ.right a)

  @[expose] def substConsD (σ : DSub) : ConsD → ConsD
    | .covar a => σ.covar a
    | .muTilde a => .muTilde (substCmdD σ.left a)
    | .lamUnit a => .lamUnit (substCmdD σ a)
    | .lamZero => .lamZero
    | .lamPair a => .lamPair (substCmdD σ.left.left a)
    | .casePlus a b => .casePlus (substCmdD σ.left a) (substCmdD σ.left b)
    | .lamSub a => .lamSub (substCmdD σ.right a)
    | .proj1 a => .proj1 (substConsD σ a)
    | .proj2 a => .proj2 (substConsD σ a)
    | .parObs a b => .parObs (substConsD σ a) (substConsD σ b)
    | .botObs => .botObs
    | .notObs a => .notObs (substProdD σ a)
    | .lamDown a => .lamDown (substCmdD σ.left a)
    | .upObs a => .upObs (substConsD σ a)
    | .lamLiftPos a => .lamLiftPos (substCmdD σ.left a)
    | .liftObs a => .liftObs (substConsD σ a)

  @[expose] def substCmdD (σ : DSub) : CmdD → CmdD
    | .cut a b c d => .cut (substProdD σ a) b c (substConsD σ d)
    | .done a => .done a

end

@[expose] def replaceD {α : Type} (mk : Nat → α) (i : Nat) (x : α) (j : Nat) : α :=
  if j = i then x else mk (if i < j then j - 1 else j)

@[expose] def DSub.singleVar (i : Nat) (v : ProdD) : DSub :=
  ⟨replaceD .var i v, .covar⟩

@[expose] def DSub.singleCovar (i : Nat) (e : ConsD) : DSub :=
  ⟨.var, replaceD .covar i e⟩

@[expose] def substVarProdD (i : Nat) (v : ProdD) := substProdD (.singleVar i v)
@[expose] def substVarConsD (i : Nat) (v : ProdD) := substConsD (.singleVar i v)
@[expose] def substVarCmdD (i : Nat) (v : ProdD) := substCmdD (.singleVar i v)
@[expose] def substCovarProdD (i : Nat) (e : ConsD) := substProdD (.singleCovar i e)
@[expose] def substCovarConsD (i : Nat) (e : ConsD) := substConsD (.singleCovar i e)
@[expose] def substCovarCmdD (i : Nat) (e : ConsD) := substCmdD (.singleCovar i e)

@[expose] def DSub.pair (v w : ProdD) : DSub :=
  ⟨fun | 0 => v | 1 => w | n+2 => .var n, .covar⟩

@[expose] def DSub.par (e f : ConsD) : DSub :=
  ⟨.var, fun | 0 => e | 1 => f | n+2 => .covar n⟩

/-- Distinguished hole of the mixed heap grammar. -/
inductive DTarget where
  | input (i : Nat)
  | output (i : Nat)
  deriving DecidableEq

@[expose] def DTarget.left : DTarget → DTarget
  | .input i => .input (i+1)
  | .output i => .output i

@[expose] def DTarget.right : DTarget → DTarget
  | .input i => .input i
  | .output i => .output (i+1)

@[expose] def DTarget.atVar (t : DTarget) : ProdD → Bool
  | .var i => decide (t = .input i)
  | _ => false

@[expose] def DTarget.atCovar (t : DTarget) : ConsD → Bool
  | .covar i => decide (t = .output i)
  | _ => false

/-- The two disjuncts are distinct parses. The current cut can be the
demand site with a recursively demanded observer, or a heap frame. -/
@[expose] def heapDemandD (t : DTarget) : CmdD → Bool
  | .cut v _ .need e =>
    match e with
    | .muTilde c => (t.atVar v && heapDemandD (.input 0) c) || heapDemandD t.left c
    | _ => t.atVar v
  | .cut v _ .coneed e =>
    match v with
    | .mu c => (t.atCovar e && heapDemandD (.output 0) c) || heapDemandD t.right c
    | _ => t.atCovar e
  | _ => false

@[expose] def isSubstVal : ProdD → Bool
  | .mu _ => false
  | _ => true

@[expose] def isForcingObs : ConsD → Bool
  | .muTilde _ => false
  | _ => true

@[expose] def isConeededValue : ProdD → Bool
  | .mu c => heapDemandD (.output 0) c
  | _ => true

@[expose] def isNeededCovalue : ConsD → Bool
  | .muTilde c => heapDemandD (.input 0) c
  | _ => true

@[expose] def isStoupValue : SysDPolarity → ProdD → Bool
  | .neg, _ => true
  | .coneed, v => isConeededValue v
  | _, v => isSubstVal v

@[expose] def isStoupCovalue : SysDPolarity → ConsD → Bool
  | .pos, _ => true
  | .need, e => isNeededCovalue e
  | _, e => isForcingObs e

/- Unfocused and focused rules are in normal form, eliminating consecutive
FR/BR and FL/BL. Only the two activation rules need separate stoup cases.
The path judgment records a derivation of the syntactic demand test. -/
mutual
  inductive SysDProdTyped : List SysDTy → List SysDTy → Bool → ProdD → SysDTy → Prop where
    | varR {Γ Δ b i A} : Γ[i]? = some A →
        SysDProdTyped Γ Δ b (.var i) (A)
    | actR {Γ Δ c A} : SysDCmdTyped Γ (A :: Δ) c →
        SysDProdTyped Γ Δ false (.mu c) (A)
    | negR {Γ Δ c A} : A.kind = .neg →
        SysDCmdTyped Γ (A :: Δ) c →
        SysDProdTyped Γ Δ true (.mu c) (A)
    | coneedR {Γ Δ c A} : A.kind = .coneed →
        SysDCmdTyped Γ (A :: Δ) c →
        DPath Γ (A :: Δ) (.output 0) c →
        SysDProdTyped Γ Δ true (.mu c) (A)
    | unitR {Γ Δ b} : SysDProdTyped Γ Δ b (.unitVal) (.unitPos)
    | pairR {Γ Δ b v w A B} : SysDProdTyped Γ Δ true v A →
        SysDProdTyped Γ Δ true w B →
        SysDProdTyped Γ Δ b (.pairVal v w) (.tensor A B)
    | inlR {Γ Δ b v A B} : SysDProdTyped Γ Δ true v A →
        SysDProdTyped Γ Δ b (.inlVal v) (.plus A B)
    | inrR {Γ Δ b v A B} : SysDProdTyped Γ Δ true v B →
        SysDProdTyped Γ Δ b (.inrVal v) (.plus A B)
    | subR {Γ Δ b e A} : SysDConsTyped Γ Δ true e A →
        SysDProdTyped Γ Δ b (.subVal e) (.subPos A)
    | withR {Γ Δ b c d A B} : SysDCmdTyped Γ (A :: Δ) c →
        SysDCmdTyped Γ (B :: Δ) d →
        SysDProdTyped Γ Δ b (.lamWith c d) (.withNeg A B)
    | parR {Γ Δ b c A B} : SysDCmdTyped Γ (A :: B :: Δ) c →
        SysDProdTyped Γ Δ b (.lamPar c) (.parNeg A B)
    | botR {Γ Δ b c} : SysDCmdTyped Γ Δ c →
        SysDProdTyped Γ Δ b (.lamBot c) (.botNeg)
    | topR {Γ Δ b} : SysDProdTyped Γ Δ b (.lamTop) (.topNeg)
    | notR {Γ Δ b c A} : SysDCmdTyped (A :: Γ) Δ c →
        SysDProdTyped Γ Δ b (.lamNot c) (.notNeg A)
    | downR {Γ Δ b v A s} : SysDProdTyped Γ Δ true v A →
        SysDProdTyped Γ Δ b (.downVal v) (.downShift s A)
    | upR {Γ Δ b c A s} : SysDCmdTyped Γ (A :: Δ) c →
        SysDProdTyped Γ Δ b (.lamUp c) (.upShift s A)
    | liftPosR {Γ Δ b v A s} : SysDProdTyped Γ Δ true v A →
        SysDProdTyped Γ Δ b (.liftVal v) (.liftPos s A)
    | liftNegR {Γ Δ b c A s} : SysDCmdTyped Γ (A :: Δ) c →
        SysDProdTyped Γ Δ b (.lamLift c) (.liftNeg s A)

  inductive SysDConsTyped : List SysDTy → List SysDTy → Bool → ConsD → SysDTy → Prop where
    | covarL {Γ Δ b i A} : Δ[i]? = some A →
        SysDConsTyped Γ Δ b (.covar i) (A)
    | actL {Γ Δ c A} : SysDCmdTyped (A :: Γ) Δ c →
        SysDConsTyped Γ Δ false (.muTilde c) (A)
    | posL {Γ Δ c A} : A.kind = .pos →
        SysDCmdTyped (A :: Γ) Δ c →
        SysDConsTyped Γ Δ true (.muTilde c) (A)
    | needL {Γ Δ c A} : A.kind = .need →
        SysDCmdTyped (A :: Γ) Δ c →
        DPath (A :: Γ) Δ (.input 0) c →
        SysDConsTyped Γ Δ true (.muTilde c) (A)
    | unitL {Γ Δ b c} : SysDCmdTyped Γ Δ c →
        SysDConsTyped Γ Δ b (.lamUnit c) (.unitPos)
    | zeroL {Γ Δ b} : SysDConsTyped Γ Δ b (.lamZero) (.zeroPos)
    | pairL {Γ Δ b c A B} : SysDCmdTyped (A :: B :: Γ) Δ c →
        SysDConsTyped Γ Δ b (.lamPair c) (.tensor A B)
    | plusL {Γ Δ b c d A B} : SysDCmdTyped (A :: Γ) Δ c →
        SysDCmdTyped (B :: Γ) Δ d →
        SysDConsTyped Γ Δ b (.casePlus c d) (.plus A B)
    | subL {Γ Δ b c A} : SysDCmdTyped Γ (A :: Δ) c →
        SysDConsTyped Γ Δ b (.lamSub c) (.subPos A)
    | proj1L {Γ Δ b e A B} : SysDConsTyped Γ Δ true e A →
        SysDConsTyped Γ Δ b (.proj1 e) (.withNeg A B)
    | proj2L {Γ Δ b e A B} : SysDConsTyped Γ Δ true e B →
        SysDConsTyped Γ Δ b (.proj2 e) (.withNeg A B)
    | parL {Γ Δ b e f A B} : SysDConsTyped Γ Δ true e A →
        SysDConsTyped Γ Δ true f B →
        SysDConsTyped Γ Δ b (.parObs e f) (.parNeg A B)
    | botL {Γ Δ b} : SysDConsTyped Γ Δ b (.botObs) (.botNeg)
    | notL {Γ Δ b v A} : SysDProdTyped Γ Δ true v A →
        SysDConsTyped Γ Δ b (.notObs v) (.notNeg A)
    | downL {Γ Δ b c A s} : SysDCmdTyped (A :: Γ) Δ c →
        SysDConsTyped Γ Δ b (.lamDown c) (.downShift s A)
    | upL {Γ Δ b e A s} : SysDConsTyped Γ Δ true e A →
        SysDConsTyped Γ Δ b (.upObs e) (.upShift s A)
    | liftPosL {Γ Δ b c A s} : SysDCmdTyped (A :: Γ) Δ c →
        SysDConsTyped Γ Δ b (.lamLiftPos c) (.liftPos s A)
    | liftNegL {Γ Δ b e A s} : SysDConsTyped Γ Δ true e A →
        SysDConsTyped Γ Δ b (.liftObs e) (.liftNeg s A)

  inductive SysDCmdTyped : List SysDTy → List SysDTy → CmdD → Prop where
    | done {Γ Δ n} : SysDCmdTyped Γ Δ (.done n)
    | cut {Γ Δ v e A s} : SysDTyKinded A s →
        SysDProdTyped Γ Δ false v A →
        SysDConsTyped Γ Δ false e A →
        SysDCmdTyped Γ Δ (.cut v A s e)

  inductive DPath : List SysDTy → List SysDTy → DTarget → CmdD → Prop where
    | input {Γ Δ i A e} : SysDConsTyped Γ Δ true e A →
        DPath Γ Δ (.input i) (.cut (.var i) A .need e)
    | output {Γ Δ i A v} : SysDProdTyped Γ Δ true v A →
        DPath Γ Δ (.output i) (.cut v A .coneed (.covar i))
    | left {Γ Δ t c A v} : DPath (A :: Γ) Δ t.left c →
        DPath Γ Δ t (.cut v A .need (.muTilde c))
    | right {Γ Δ t c A e} : DPath Γ (A :: Δ) t.right c →
        DPath Γ Δ t (.cut (.mu c) A .coneed e)
end

theorem sysDTyKinded_closed_witness : SysDTyKinded .unitPos .pos := .unitPos
theorem sysDProdTyped_closed_witness : SysDProdTyped [] [] true .unitVal .unitPos := .unitR
theorem sysDConsTyped_closed_witness :
    SysDConsTyped [] [] true (.lamUnit (.done 1)) .unitPos := .unitL .done
theorem sysDCmdTyped_closed_witness :
    SysDCmdTyped [] [] (.cut .unitVal .unitPos .pos (.lamUnit (.done 1))) :=
  .cut .unitPos .unitR (.unitL .done)
theorem dPath_closed_witness :
    DPath [.atom .need 0] [.atom .need 0] (.input 0)
      (.cut (.var 0) (.atom .need 0) .need (.covar 0)) := .input (.covarL rfl)

theorem SysDProdTyped.focusR {Γ Δ v A} (h : SysDProdTyped Γ Δ true v A) : SysDProdTyped Γ Δ false v A := by
  cases h with
  | varR x => exact .varR x
  | negR x y => exact .actR y
  | coneedR x y z => exact .actR y
  | unitR => exact .unitR
  | pairR x y => exact .pairR x y
  | inlR x => exact .inlR x
  | inrR x => exact .inrR x
  | subR x => exact .subR x
  | withR x y => exact .withR x y
  | parR x => exact .parR x
  | botR x => exact .botR x
  | topR => exact .topR
  | notR x => exact .notR x
  | downR x => exact .downR x
  | upR x => exact .upR x
  | liftPosR x => exact .liftPosR x
  | liftNegR x => exact .liftNegR x

theorem SysDProdTyped.force {Γ Δ v A} (h : SysDProdTyped Γ Δ false v A)
    (hW : isSubstVal v = true) : SysDProdTyped Γ Δ true v A := by
  cases h with
  | varR x => exact .varR x
  | actR => cases hW
  | unitR => exact .unitR
  | pairR x y => exact .pairR x y
  | inlR x => exact .inlR x
  | inrR x => exact .inrR x
  | subR x => exact .subR x
  | withR x y => exact .withR x y
  | parR x => exact .parR x
  | botR x => exact .botR x
  | topR => exact .topR
  | notR x => exact .notR x
  | downR x => exact .downR x
  | upR x => exact .upR x
  | liftPosR x => exact .liftPosR x
  | liftNegR x => exact .liftNegR x

theorem SysDConsTyped.focusL {Γ Δ v A} (h : SysDConsTyped Γ Δ true v A) : SysDConsTyped Γ Δ false v A := by
  cases h with
  | covarL x => exact .covarL x
  | posL x y => exact .actL y
  | needL x y z => exact .actL y
  | unitL x => exact .unitL x
  | zeroL => exact .zeroL
  | pairL x => exact .pairL x
  | plusL x y => exact .plusL x y
  | subL x => exact .subL x
  | proj1L x => exact .proj1L x
  | proj2L x => exact .proj2L x
  | parL x y => exact .parL x y
  | botL => exact .botL
  | notL x => exact .notL x
  | downL x => exact .downL x
  | upL x => exact .upL x
  | liftPosL x => exact .liftPosL x
  | liftNegL x => exact .liftNegL x

theorem SysDConsTyped.force {Γ Δ v A} (h : SysDConsTyped Γ Δ false v A)
    (hW : isForcingObs v = true) : SysDConsTyped Γ Δ true v A := by
  cases h with
  | covarL x => exact .covarL x
  | actL => cases hW
  | unitL x => exact .unitL x
  | zeroL => exact .zeroL
  | pairL x => exact .pairL x
  | plusL x y => exact .plusL x y
  | subL x => exact .subL x
  | proj1L x => exact .proj1L x
  | proj2L x => exact .proj2L x
  | parL x y => exact .parL x y
  | botL => exact .botL
  | notL x => exact .notL x
  | downL x => exact .downL x
  | upL x => exact .upL x
  | liftPosL x => exact .liftPosL x
  | liftNegL x => exact .liftNegL x

theorem SysDProdTyped.mu_inv {Γ Δ c A} (h : SysDProdTyped Γ Δ false (.mu c) A) :
    SysDCmdTyped Γ (A :: Δ) c := by cases h with | actR hc => exact hc

theorem SysDConsTyped.muTilde_inv {Γ Δ c A} (h : SysDConsTyped Γ Δ false (.muTilde c) A) :
    SysDCmdTyped (A :: Γ) Δ c := by cases h with | actL hc => exact hc

theorem SysDCmdTyped.invert {Γ Δ v A s e} (h : SysDCmdTyped Γ Δ (.cut v A s e)) :
    SysDTyKinded A s ∧ SysDProdTyped Γ Δ false v A ∧ SysDConsTyped Γ Δ false e A := by
  cases h with | cut hk hv he => exact ⟨hk, hv, he⟩

/-- Reconstruct the path *from* the heap test and ordinary cut typing. -/
theorem heapDemandD_typed {Γ Δ t c} (h : SysDCmdTyped Γ Δ c)
    (d : heapDemandD t c = true) : DPath Γ Δ t c := by
  cases c with
  | done => cases d
  | cut v A s e =>
    have ⟨hk, hv, he⟩ := SysDCmdTyped.invert h
    cases s with
    | pos | neg => cases d
    | need =>
      cases e with
      | muTilde b =>
        have hb := he.muTilde_inv
        simp only [heapDemandD, Bool.or_eq_true, Bool.and_eq_true] at d
        rcases d with ⟨hvar, hinner⟩ | houter
        · cases v <;> simp only [DTarget.atVar, Bool.false_eq_true, decide_eq_true_eq] at hvar
          subst t
          exact .input (.needL hk.kind_eq hb (heapDemandD_typed hb hinner))
        · exact .left (heapDemandD_typed hb houter)
      | _ =>
        all_goals
          have ht : t.atVar v = true := d
          cases v <;> simp only [DTarget.atVar, Bool.false_eq_true, decide_eq_true_eq] at ht
          subst t
          exact .input (he.force rfl)
    | coneed =>
      cases v with
      | mu b =>
        have hb := hv.mu_inv
        simp only [heapDemandD, Bool.or_eq_true, Bool.and_eq_true] at d
        rcases d with ⟨hvar, hinner⟩ | houter
        · cases e <;> simp only [DTarget.atCovar, Bool.false_eq_true, decide_eq_true_eq] at hvar
          subst t
          exact .output (.coneedR hk.kind_eq hb (heapDemandD_typed hb hinner))
        · exact .right (heapDemandD_typed hb houter)
      | _ =>
        all_goals
          have ht : t.atCovar e = true := d
          cases e <;> simp only [DTarget.atCovar, Bool.false_eq_true, decide_eq_true_eq] at ht
          subst t
          exact .output (hv.force rfl)
termination_by structural c

theorem SysDProdTyped.blurR {Γ Δ v A s} (h : SysDProdTyped Γ Δ false v A)
    (k : SysDTyKinded A s) (d : isStoupValue s v = true) : SysDProdTyped Γ Δ true v A := by
  cases v with
  | mu c =>
    cases s with
    | neg => exact .negR k.kind_eq h.mu_inv
    | coneed => exact .coneedR k.kind_eq h.mu_inv (heapDemandD_typed h.mu_inv d)
    | _ => cases d
  | _ => exact h.force rfl

theorem SysDConsTyped.blurL {Γ Δ e A s} (h : SysDConsTyped Γ Δ false e A)
    (k : SysDTyKinded A s) (d : isStoupCovalue s e = true) : SysDConsTyped Γ Δ true e A := by
  cases e with
  | muTilde c =>
    cases s with
    | pos => exact .posL k.kind_eq h.muTilde_inv
    | need => exact .needL k.kind_eq h.muTilde_inv (heapDemandD_typed h.muTilde_inv d)
    | _ => cases d
  | _ => exact h.force rfl

structure DRen (Γ Δ Γ' Δ' : List SysDTy) (r q : Nat → Nat) : Prop where
  var : ∀ i A, Γ[i]? = some A → Γ'[r i]? = some A
  covar : ∀ i A, Δ[i]? = some A → Δ'[q i]? = some A

theorem dRen_closed_witness : DRen [] [] [] [] id id :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem DRen.left {Γ Δ Γ' Δ' r q} (h : DRen Γ Δ Γ' Δ' r q) {A} :
    DRen (A::Γ) Δ (A::Γ') Δ' (liftDIndex r) q :=
  ⟨fun | 0, _, e => e | i+1, _, e => h.var i _ e, h.covar⟩

theorem DRen.right {Γ Δ Γ' Δ' r q} (h : DRen Γ Δ Γ' Δ' r q) {A} :
    DRen Γ (A::Δ) Γ' (A::Δ') r (liftDIndex q) :=
  ⟨h.var, fun | 0, _, e => e | i+1, _, e => h.covar i _ e⟩

@[expose] def DTarget.ren (r q : Nat → Nat) : DTarget → DTarget
  | .input i => .input (r i)
  | .output i => .output (q i)

mutual
  theorem renProdD_typed {Γ Δ Γ' Δ' r q} (h : DRen Γ Δ Γ' Δ' r q)
      {b v A} : SysDProdTyped Γ Δ b v A → SysDProdTyped Γ' Δ' b (renProdD r q v) A
    | .varR x => .varR (h.var _ _ x)
    | .actR x => .actR (renCmdD_typed h.right x)
    | .negR x y => .negR x (renCmdD_typed h.right y)
    | .coneedR x y z => .coneedR x (renCmdD_typed h.right y) (renPathD_typed h.right z)
    | .unitR => .unitR
    | .pairR x y => .pairR (renProdD_typed h x) (renProdD_typed h y)
    | .inlR x => .inlR (renProdD_typed h x)
    | .inrR x => .inrR (renProdD_typed h x)
    | .subR x => .subR (renConsD_typed h x)
    | .withR x y => .withR (renCmdD_typed h.right x) (renCmdD_typed h.right y)
    | .parR x => .parR (renCmdD_typed h.right.right x)
    | .botR x => .botR (renCmdD_typed h x)
    | .topR => .topR
    | .notR x => .notR (renCmdD_typed h.left x)
    | .downR x => .downR (renProdD_typed h x)
    | .upR x => .upR (renCmdD_typed h.right x)
    | .liftPosR x => .liftPosR (renProdD_typed h x)
    | .liftNegR x => .liftNegR (renCmdD_typed h.right x)

  theorem renConsD_typed {Γ Δ Γ' Δ' r q} (h : DRen Γ Δ Γ' Δ' r q)
      {b v A} : SysDConsTyped Γ Δ b v A → SysDConsTyped Γ' Δ' b (renConsD r q v) A
    | .covarL x => .covarL (h.covar _ _ x)
    | .actL x => .actL (renCmdD_typed h.left x)
    | .posL x y => .posL x (renCmdD_typed h.left y)
    | .needL x y z => .needL x (renCmdD_typed h.left y) (renPathD_typed h.left z)
    | .unitL x => .unitL (renCmdD_typed h x)
    | .zeroL => .zeroL
    | .pairL x => .pairL (renCmdD_typed h.left.left x)
    | .plusL x y => .plusL (renCmdD_typed h.left x) (renCmdD_typed h.left y)
    | .subL x => .subL (renCmdD_typed h.right x)
    | .proj1L x => .proj1L (renConsD_typed h x)
    | .proj2L x => .proj2L (renConsD_typed h x)
    | .parL x y => .parL (renConsD_typed h x) (renConsD_typed h y)
    | .botL => .botL
    | .notL x => .notL (renProdD_typed h x)
    | .downL x => .downL (renCmdD_typed h.left x)
    | .upL x => .upL (renConsD_typed h x)
    | .liftPosL x => .liftPosL (renCmdD_typed h.left x)
    | .liftNegL x => .liftNegL (renConsD_typed h x)

  theorem renCmdD_typed {Γ Δ Γ' Δ' r q} (h : DRen Γ Δ Γ' Δ' r q)
      {v} : SysDCmdTyped Γ Δ v → SysDCmdTyped Γ' Δ' (renCmdD r q v)
    | .done => .done
    | .cut x y z => .cut x (renProdD_typed h y) (renConsD_typed h z)

  theorem renPathD_typed {Γ Δ Γ' Δ' r q} (h : DRen Γ Δ Γ' Δ' r q)
      {t c} : DPath Γ Δ t c → DPath Γ' Δ' (DTarget.ren r q t) (renCmdD r q c)
    | .input he => .input (renConsD_typed h he)
    | .output hv => .output (renProdD_typed h hv)
    | .left (t := t) hc => by
      cases t <;> exact .left (renPathD_typed h.left hc)
    | .right (t := t) hc => by
      cases t <;> exact .right (renPathD_typed h.right hc)
end

structure DSub.Typed (σ : DSub) (Γ Δ Γ' Δ' : List SysDTy) : Prop where
  var : ∀ i A, Γ[i]? = some A → SysDProdTyped Γ' Δ' true (σ.var i) A
  covar : ∀ i A, Δ[i]? = some A → SysDConsTyped Γ' Δ' true (σ.covar i) A

theorem dSub_closed_witness : DSub.Typed ⟨.var, .covar⟩ [] [] [] [] :=
  ⟨fun _ _ h => .varR h, fun _ _ h => .covarL h⟩

theorem DSub.Typed.left {σ : DSub} {Γ Δ Γ' Δ'} (h : σ.Typed Γ Δ Γ' Δ') {A} :
    σ.left.Typed (A::Γ) Δ (A::Γ') Δ' := by
  have w : DRen Γ' Δ' (A::Γ') Δ' Nat.succ id := ⟨fun _ _ e => e, fun _ _ e => e⟩
  constructor
  · intro i B e
    cases i with
    | zero => exact .varR e
    | succ i => exact renProdD_typed w (h.var i B e)
  · exact fun i B e => renConsD_typed w (h.covar i B e)

theorem DSub.Typed.right {σ : DSub} {Γ Δ Γ' Δ'} (h : σ.Typed Γ Δ Γ' Δ') {A} :
    σ.right.Typed Γ (A::Δ) Γ' (A::Δ') := by
  have w : DRen Γ' Δ' Γ' (A::Δ') id Nat.succ := ⟨fun _ _ e => e, fun _ _ e => e⟩
  constructor
  · exact fun i B e => renProdD_typed w (h.var i B e)
  · intro i B e
    cases i with
    | zero => exact .covarL e
    | succ i => exact renConsD_typed w (h.covar i B e)

@[expose] def DTarget.fixed (σ : DSub) : DTarget → Prop
  | .input i => σ.var i = .var i
  | .output i => σ.covar i = .covar i

theorem dTarget_fixed_witness : DTarget.fixed ⟨.var, .covar⟩ (.input 0) := rfl

theorem DTarget.fixed.left {σ t} (h : DTarget.fixed σ t) : DTarget.fixed σ.left t.left := by
  cases t <;> simp only [DTarget.fixed, DTarget.left, DSub.left] at h ⊢ <;> rw [h] <;> rfl

theorem DTarget.fixed.right {σ t} (h : DTarget.fixed σ t) : DTarget.fixed σ.right t.right := by
  cases t <;> simp only [DTarget.fixed, DTarget.right, DSub.right] at h ⊢ <;> rw [h] <;> rfl

mutual
  theorem substProdD_typed {Γ Δ Γ' Δ' σ} (h : DSub.Typed σ Γ Δ Γ' Δ')
      {b v A} : SysDProdTyped Γ Δ b v A → SysDProdTyped Γ' Δ' b (substProdD σ v) A
    | .varR x => by
      have hv := (h.var _ _ x)
      cases b
      · exact hv.focusR
      · exact hv
    | .actR x => .actR (substCmdD_typed h.right x)
    | .negR x y => .negR x (substCmdD_typed h.right y)
    | .coneedR x y z => .coneedR x (substCmdD_typed h.right y) (substPathD_typed h.right z rfl)
    | .unitR => .unitR
    | .pairR x y => .pairR (substProdD_typed h x) (substProdD_typed h y)
    | .inlR x => .inlR (substProdD_typed h x)
    | .inrR x => .inrR (substProdD_typed h x)
    | .subR x => .subR (substConsD_typed h x)
    | .withR x y => .withR (substCmdD_typed h.right x) (substCmdD_typed h.right y)
    | .parR x => .parR (substCmdD_typed h.right.right x)
    | .botR x => .botR (substCmdD_typed h x)
    | .topR => .topR
    | .notR x => .notR (substCmdD_typed h.left x)
    | .downR x => .downR (substProdD_typed h x)
    | .upR x => .upR (substCmdD_typed h.right x)
    | .liftPosR x => .liftPosR (substProdD_typed h x)
    | .liftNegR x => .liftNegR (substCmdD_typed h.right x)

  theorem substConsD_typed {Γ Δ Γ' Δ' σ} (h : DSub.Typed σ Γ Δ Γ' Δ')
      {b v A} : SysDConsTyped Γ Δ b v A → SysDConsTyped Γ' Δ' b (substConsD σ v) A
    | .covarL x => by
      have hv := (h.covar _ _ x)
      cases b
      · exact hv.focusL
      · exact hv
    | .actL x => .actL (substCmdD_typed h.left x)
    | .posL x y => .posL x (substCmdD_typed h.left y)
    | .needL x y z => .needL x (substCmdD_typed h.left y) (substPathD_typed h.left z rfl)
    | .unitL x => .unitL (substCmdD_typed h x)
    | .zeroL => .zeroL
    | .pairL x => .pairL (substCmdD_typed h.left.left x)
    | .plusL x y => .plusL (substCmdD_typed h.left x) (substCmdD_typed h.left y)
    | .subL x => .subL (substCmdD_typed h.right x)
    | .proj1L x => .proj1L (substConsD_typed h x)
    | .proj2L x => .proj2L (substConsD_typed h x)
    | .parL x y => .parL (substConsD_typed h x) (substConsD_typed h y)
    | .botL => .botL
    | .notL x => .notL (substProdD_typed h x)
    | .downL x => .downL (substCmdD_typed h.left x)
    | .upL x => .upL (substConsD_typed h x)
    | .liftPosL x => .liftPosL (substCmdD_typed h.left x)
    | .liftNegL x => .liftNegL (substConsD_typed h x)

  theorem substCmdD_typed {Γ Δ Γ' Δ' σ} (h : DSub.Typed σ Γ Δ Γ' Δ')
      {v} : SysDCmdTyped Γ Δ v → SysDCmdTyped Γ' Δ' (substCmdD σ v)
    | .done => .done
    | .cut x y z => .cut x (substProdD_typed h y) (substConsD_typed h z)

  theorem substPathD_typed {Γ Δ Γ' Δ' σ} (h : DSub.Typed σ Γ Δ Γ' Δ')
      {t c} : DPath Γ Δ t c → DTarget.fixed σ t → DPath Γ' Δ' t (substCmdD σ c)
    | .input he, d => by
      simp only [DTarget.fixed] at d
      simp only [substCmdD, substProdD, d]
      exact .input (substConsD_typed h he)
    | .output hv, d => by
      simp only [DTarget.fixed] at d
      simp only [substCmdD, substConsD, d]
      exact .output (substProdD_typed h hv)
    | .left hc, d => .left (substPathD_typed h.left hc d.left)
    | .right hc, d => .right (substPathD_typed h.right hc d.right)
end

theorem substVarCmdD_preserves_typing {Γ Δ A v c}
    (hv : SysDProdTyped Γ Δ true v A) (hc : SysDCmdTyped (A::Γ) Δ c) :
    SysDCmdTyped Γ Δ (substVarCmdD 0 v c) := by
  apply substCmdD_typed _ hc
  refine ⟨?_, fun _ _ e => .covarL e⟩
  intro i B e
  cases i with
  | zero => cases Option.some.inj e; exact hv
  | succ i => exact .varR e

theorem substCovarCmdD_preserves_typing {Γ Δ A e c}
    (he : SysDConsTyped Γ Δ true e A) (hc : SysDCmdTyped Γ (A::Δ) c) :
    SysDCmdTyped Γ Δ (substCovarCmdD 0 e c) := by
  apply substCmdD_typed _ hc
  refine ⟨fun _ _ h => .varR h, ?_⟩
  intro i B h
  cases i with
  | zero => cases Option.some.inj h; exact he
  | succ i => exact .covarL h

theorem substPairD_typed {Γ Δ A B v w c} (hv : SysDProdTyped Γ Δ true v A)
    (hw : SysDProdTyped Γ Δ true w B) (hc : SysDCmdTyped (A::B::Γ) Δ c) :
    SysDCmdTyped Γ Δ (substCmdD (.pair v w) c) := by
  apply substCmdD_typed _ hc
  refine ⟨?_, fun _ _ h => .covarL h⟩
  intro i T h
  match i with
  | 0 => cases Option.some.inj h; exact hv
  | 1 => cases Option.some.inj h; exact hw
  | _+2 => exact .varR h

theorem substParD_typed {Γ Δ A B e f c} (he : SysDConsTyped Γ Δ true e A)
    (hf : SysDConsTyped Γ Δ true f B) (hc : SysDCmdTyped Γ (A::B::Δ) c) :
    SysDCmdTyped Γ Δ (substCmdD (.par e f) c) := by
  apply substCmdD_typed _ hc
  refine ⟨fun _ _ h => .varR h, ?_⟩
  intro i T h
  match i with
  | 0 => cases Option.some.inj h; exact he
  | 1 => cases Option.some.inj h; exact hf
  | _+2 => exact .covarL h

/-- Pattern and copattern cuts. Nullary patterns bind nothing. -/
@[expose] def betaD : ProdD → ConsD → Option CmdD
  | .unitVal, .lamUnit c | .lamBot c, .botObs => some c
  | .pairVal v w, .lamPair c => some (substCmdD (.pair v w) c)
  | .lamPar c, .parObs e f => some (substCmdD (.par e f) c)
  | .inlVal v, .casePlus c _ | .inrVal v, .casePlus _ c
  | .lamNot c, .notObs v | .downVal v, .lamDown c
  | .liftVal v, .lamLiftPos c => some (substVarCmdD 0 v c)
  | .lamWith c _, .proj1 e | .lamWith _ c, .proj2 e
  | .subVal e, .lamSub c | .lamUp c, .upObs e
  | .lamLift c, .liftObs e => some (substCovarCmdD 0 e c)
  | _, _ => none

private theorem betaD_typed {Γ Δ v e A c}
    (hv : SysDProdTyped Γ Δ false v A) (he : SysDConsTyped Γ Δ false e A)
    (hs : betaD v e = some c) : SysDCmdTyped Γ Δ c := by
  unfold betaD at hs
  split at hs <;> cases hs <;> cases hv <;> cases he
  all_goals first
    | assumption
    | exact substPairD_typed (by assumption) (by assumption) (by assumption)
    | exact substParD_typed (by assumption) (by assumption) (by assumption)
    | exact substVarCmdD_preserves_typing (by assumption) (by assumption)
    | exact substCovarCmdD_preserves_typing (by assumption) (by assumption)

/-- Delay an unforced cut. Only a terminal observation can discard a
non-value without a demand. In particular an open suspension is retained. -/
@[expose] def stepCmdD : CmdD → Option CmdD
  | .done _ => none
  | .cut v A s e =>
    match v, e with
    | .mu c, .muTilde d =>
      match s with
      | .pos => some (substCovarCmdD 0 (.muTilde d) c)
      | .neg => some (substVarCmdD 0 (.mu c) d)
      | .need =>
        if heapDemandD (.input 0) d then some (substCovarCmdD 0 (.muTilde d) c)
        else match d with
          | .done n => some (.done n)
          | _ => (stepCmdD d).map fun d' => .cut (.mu c) A .need (.muTilde d')
      | .coneed =>
        if heapDemandD (.output 0) c then some (substVarCmdD 0 (.mu c) d)
        else match c with
          | .done n => some (.done n)
          | _ => (stepCmdD c).map fun c' => .cut (.mu c') A .coneed (.muTilde d)
    | .mu c, e => some (substCovarCmdD 0 e c)
    | v, .muTilde d => some (substVarCmdD 0 v d)
    | v, e => betaD v e

@[expose] def StepCmdDRel (c c' : CmdD) : Prop := stepCmdD c = some c'

theorem stepCmdDRel_closed_witness :
    StepCmdDRel (.cut .unitVal .unitPos .pos (.lamUnit (.done 7))) (.done 7) := rfl

theorem stepCmdD_deterministic {c c₁ c₂ : CmdD}
    (h₁ : StepCmdDRel c c₁) (h₂ : StepCmdDRel c c₂) : c₁ = c₂ :=
  Option.some.inj (h₁.symm.trans h₂)

theorem lafont_critical_pair_disambiguated (A : SysDTy) :
    stepCmdD (.cut (.mu (.done 1)) A .pos (.muTilde (.done 2))) = some (.done 1) ∧
    stepCmdD (.cut (.mu (.done 1)) A .need (.muTilde (.done 2))) = some (.done 2) ∧
    stepCmdD (.cut (.mu (.done 1)) A .neg (.muTilde (.done 2))) = some (.done 2) ∧
    stepCmdD (.cut (.mu (.done 1)) A .coneed (.muTilde (.done 2))) = some (.done 1) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem need_forces_demanded (A : SysDTy) :
    let demand := ConsD.muTilde (.cut (.var 0) A .need (.covar 0))
    stepCmdD (.cut (.mu (.done 1)) A .need demand) = some (.done 1) ∧
    stepCmdD (.cut (.mu (.done 1)) A .neg demand) =
      some (.cut (.mu (.done 1)) A .need (.covar 0)) := ⟨rfl, rfl⟩

theorem coneed_supplies_demanded (A : SysDTy) :
    stepCmdD (.cut (.mu (.cut (.var 0) A .coneed (.covar 0))) A .coneed
      (.muTilde (.done 2))) = some (.done 2) := by
  simp only [stepCmdD, heapDemandD, DTarget.atCovar, decide_true, ↓reduceIte]
  rfl

theorem mixed_heap_demand (A : SysDTy) :
    isNeededCovalue (.muTilde (.cut (.mu (.cut (.var 2) A .need (.covar 0))) A
      .coneed (.covar 1))) = false ∧
    isNeededCovalue (.muTilde (.cut (.var 1) A .need (.muTilde
      (.cut (.mu (.cut (.var 1) A .need (.covar 0))) A .coneed (.covar 1))))) = true :=
  ⟨rfl, rfl⟩

theorem stepCmdD_preserves_typing {Γ Δ : List SysDTy} {c c' : CmdD}
    (hTy : SysDCmdTyped Γ Δ c) (hStep : stepCmdD c = some c') :
    SysDCmdTyped Γ Δ c' := by
  cases c with
  | done => cases hStep
  | cut v A s e =>
    have ⟨hk, hv, he⟩ := hTy.invert
    unfold stepCmdD at hStep
    split at hStep
    · rename_i b d
      have hb := hv.mu_inv
      have hd := he.muTilde_inv
      cases s with
      | pos =>
        cases hStep
        exact substCovarCmdD_preserves_typing (.posL hk.kind_eq hd) hb
      | neg =>
        cases hStep
        exact substVarCmdD_preserves_typing (.negR hk.kind_eq hb) hd
      | need =>
        dsimp only at hStep
        split at hStep
        · rename_i h
          cases hStep
          exact substCovarCmdD_preserves_typing (he.blurL hk h) hb
        · split at hStep
          · cases hStep; exact .done
          · obtain ⟨d', hs, rfl⟩ := Option.map_eq_some_iff.mp hStep
            exact .cut hk hv (.actL (stepCmdD_preserves_typing hd hs))
      | coneed =>
        dsimp only at hStep
        split at hStep
        · rename_i h
          cases hStep
          exact substVarCmdD_preserves_typing (hv.blurR hk h) hd
        · split at hStep
          · cases hStep; exact .done
          · obtain ⟨b', hs, rfl⟩ := Option.map_eq_some_iff.mp hStep
            exact .cut hk (.actR (stepCmdD_preserves_typing hb hs)) he
    · cases hStep
      apply substCovarCmdD_preserves_typing _ hv.mu_inv
      apply he.force
      cases e <;> first | rfl | (rename_i hn; exact False.elim (hn _ rfl))
    · cases hStep
      apply substVarCmdD_preserves_typing _ he.muTilde_inv
      apply hv.force
      cases v <;> first | rfl | (rename_i hn; exact False.elim (hn _ rfl))
    · exact betaD_typed hv he hStep
termination_by sizeOf c
decreasing_by
  all_goals subst_vars; simp_all only [CmdD.cut.sizeOf_spec, ConsD.muTilde.sizeOf_spec, ProdD.mu.sizeOf_spec]; omega

/- Figure 24. Use the contextual βη equations in an oriented presentation.
The η rules below are ηp and ηq with a continuation or producer substituted
for the fresh (co)variable. Testing a *positive* input substitutes its
constructor, testing a *negative* result substitutes its observation. -/
@[expose] def DSub.testInput (v : ProdD) : DSub :=
  -- A constructor branch adds its payload in front of the original context.
  ⟨fun | 0 => v | n+1 => .var (n+2), .covar⟩

@[expose] def DSub.testNot : DSub :=
  ⟨fun i => .var (i+1), fun | 0 => .notObs (.var 0) | n+1 => .covar (n+1)⟩

@[expose] def DSub.testWith (e : ConsD) : DSub :=
  ⟨.var, fun | 0 => e | n+1 => .covar (n+2)⟩

inductive SysDBetaEta : CmdD → CmdD → Prop where
  | refl {c} : SysDBetaEta c c
  | beta {c d} (h : (stepCmdD c).isSome = true) :
      SysDBetaEta ((stepCmdD c).get h) d → SysDBetaEta c d
  | etaDown {A b c} :
      SysDBetaEta b (substCmdD (.testInput (.downVal (.var 0))) c) →
      SysDBetaEta (.cut (.var 0) (.downShift .pos A) .pos (.lamDown b)) c
  | etaSum {A B l r c} :
      SysDBetaEta l (substCmdD (.testInput (.inlVal (.var 0))) c) →
      SysDBetaEta r (substCmdD (.testInput (.inrVal (.var 0))) c) →
      SysDBetaEta (.cut (.var 0) (.plus A B) .pos (.casePlus l r)) c
  | etaNot {A b c} :
      SysDBetaEta b (substCmdD .testNot c) →
      SysDBetaEta (.cut (.lamNot b) (.notNeg A) .neg (.covar 0)) c
  | etaWith {A B l r c} :
      SysDBetaEta l (substCmdD (.testWith (.proj1 (.covar 0))) c) →
      SysDBetaEta r (substCmdD (.testWith (.proj2 (.covar 0))) c) →
      SysDBetaEta (.cut (.lamWith l r) (.withNeg A B) .neg (.covar 0)) c

theorem sysDBetaEta_closed_witness :
    SysDBetaEta (.cut .unitVal .unitPos .pos (.lamUnit (.done 1))) (.done 1) :=
  .beta rfl .refl

@[expose] def dIdentity (A : SysDTy) (s : SysDPolarity) : CmdD := .cut (.var 0) A s (.covar 0)
@[expose] def dCompose (A : SysDTy) (s : SysDPolarity) (f g : CmdD) : CmdD :=
  .cut (.mu f) A s (.muTilde g)

/-- The endpoints have singleton contexts. The extra outer variable of the
second map and the extra outer covariable of the first are both unused. -/
structure SysDTyIso (A B : SysDTy) where
  discipline : SysDPolarity
  source : SysDTyKinded A discipline
  target : SysDTyKinded B discipline
  forward : CmdD
  backward : CmdD
  toTyped : SysDCmdTyped [A] [B] forward
  fromTyped : SysDCmdTyped [B] [A] backward
  leftInv : SysDBetaEta (dCompose B discipline forward backward) (dIdentity A discipline)
  rightInv : SysDBetaEta (dCompose A discipline backward forward) (dIdentity B discipline)

@[expose] def downShift_pos_iso (A : SysDTy) (ha : SysDTyKinded A .pos) :
    SysDTyIso (.downShift .pos A) A where
  discipline := .pos
  source := .downShift ha
  target := ha
  forward := .cut (.var 0) (.downShift .pos A) .pos (.lamDown (dIdentity A .pos))
  backward := .cut (.downVal (.var 0)) (.downShift .pos A) .pos (.covar 0)
  toTyped := .cut (.downShift ha) (.varR rfl) (.downL (.cut ha (.varR rfl) (.covarL rfl)))
  fromTyped := .cut (.downShift ha) (.downR (.varR rfl)) (.covarL rfl)
  leftInv := .beta rfl (.etaDown (.beta rfl .refl))
  rightInv := .beta rfl (.beta rfl (.beta rfl .refl))

@[expose] def dDeMorganTo (A B : SysDTy) : CmdD :=
  .cut (.lamWith
    (.cut (.lamNot (.cut (.var 1) (.notNeg (.plus A B)) .neg (.notObs (.inlVal (.var 0)))))
      (.notNeg A) .neg (.covar 0))
    (.cut (.lamNot (.cut (.var 1) (.notNeg (.plus A B)) .neg (.notObs (.inrVal (.var 0)))))
      (.notNeg B) .neg (.covar 0)))
    (.withNeg (.notNeg A) (.notNeg B)) .neg (.covar 0)

@[expose] def dDeMorganFrom (A B : SysDTy) : CmdD :=
  let W := SysDTy.withNeg (.notNeg A) (.notNeg B)
  .cut (.lamNot (.cut (.var 0) (.plus A B) .pos (.casePlus
    (.cut (.var 2) W .neg (.proj1 (.notObs (.var 0))))
    (.cut (.var 2) W .neg (.proj2 (.notObs (.var 0)))))))
    (.notNeg (.plus A B)) .neg (.covar 0)

@[expose] def not_plus_iso (A B : SysDTy) (ha : SysDTyKinded A .pos) (hb : SysDTyKinded B .pos) :
    SysDTyIso (.notNeg (.plus A B)) (.withNeg (.notNeg A) (.notNeg B)) where
  discipline := .neg
  source := .notNeg (.plus ha hb)
  target := .withNeg (.notNeg ha) (.notNeg hb)
  forward := dDeMorganTo A B
  backward := dDeMorganFrom A B
  toTyped := .cut (.withNeg (.notNeg ha) (.notNeg hb)) (.withR
    (.cut (.notNeg ha) (.notR (.cut (.notNeg (.plus ha hb)) (.varR rfl)
      (.notL (.inlR (.varR rfl))))) (.covarL rfl))
    (.cut (.notNeg hb) (.notR (.cut (.notNeg (.plus ha hb)) (.varR rfl)
      (.notL (.inrR (.varR rfl))))) (.covarL rfl))) (.covarL rfl)
  fromTyped := .cut (.notNeg (.plus ha hb)) (.notR (.cut (.plus ha hb) (.varR rfl) (.plusL
    (.cut (.withNeg (.notNeg ha) (.notNeg hb)) (.varR rfl) (.proj1L (.notL (.varR rfl))))
    (.cut (.withNeg (.notNeg ha) (.notNeg hb)) (.varR rfl) (.proj2L (.notL (.varR rfl)))))))
    (.covarL rfl)
  leftInv := .beta rfl (.etaNot (.etaSum
    (.beta rfl (.beta rfl (.beta rfl (by
      change SysDBetaEta (.cut (.var 2) (.notNeg (.plus A B)) .neg (.notObs (.inlVal (.var 0)))) _
      exact .refl))))
    (.beta rfl (.beta rfl (.beta rfl (by
      change SysDBetaEta (.cut (.var 2) (.notNeg (.plus A B)) .neg (.notObs (.inrVal (.var 0)))) _
      exact .refl))))))
  rightInv := .beta rfl (.etaWith
    (.etaNot (.beta rfl (.beta rfl (.beta rfl .refl))))
    (.etaNot (.beta rfl (.beta rfl (.beta rfl .refl)))))

theorem sysDTyIso_closed_witness : Nonempty (SysDTyIso (.notNeg (.plus .unitPos .unitPos))
    (.withNeg (.notNeg .unitPos) (.notNeg .unitPos))) :=
  ⟨not_plus_iso _ _ .unitPos .unitPos⟩

/-! ### 10.4 Pédrot–Tabareau `∂CBPV` (POPL 2020 Fig. 3): Value/Computation Universes & Synchronized Dependent `letSync` -/

/-- Parallel value/computation universe hierarchy $\square^v_i / \square^c_i$ of Pédrot–Tabareau
`∂CBPV` (POPL 2020 Fig. 3): `F □^v_i` is NEVER convertible to `□^c_i`, and `U □^c_i` is NEVER
convertible to `□^v_i`. -/
inductive DCBPVUniv where
  | valUniv  (lvl : Nat)
  | compUniv (lvl : Nat)
  deriving DecidableEq, Repr

/-- Universe separation theorem ($\square^v_i \neq \square^c_j$ for all levels `i, j`). -/
theorem dcbpv_universes_distinct (i j : Nat) :
    DCBPVUniv.valUniv i ≠ DCBPVUniv.compUniv j := by
  intro h; cases h

/- Minimal `∂CBPV` value & computation terms featuring thunk/force and synchronized dependent
`letSync x : A := t in u` (forcing `t : F A` to a pure value `v` before instantiating `u[v/x]`). -/
mutual
  inductive DCBPVVal where
    | bvar  (idx : Nat)
    | lit   (w : UInt64)
    | thunk (comp : DCBPVComp)
    deriving DecidableEq, Repr

  inductive DCBPVComp where
    | ret     (v : DCBPVVal)
    | force   (v : DCBPVVal)
    | letSync (scrut : DCBPVComp) (body : DCBPVComp)
    deriving DecidableEq, Repr
end

mutual
  /-- Substitute closed value `arg` for de Bruijn index `depth` in a `∂CBPV` value. -/
  @[expose] def substDCBPVVal (depth : Nat) (arg : DCBPVVal) : DCBPVVal → DCBPVVal
    | .bvar i => if i == depth then arg else .bvar i
    | .lit w => .lit w
    | .thunk c => .thunk (substDCBPVComp depth arg c)

  /-- Substitute closed value `arg` for de Bruijn index `depth` in a `∂CBPV` computation. -/
  @[expose] def substDCBPVComp (depth : Nat) (arg : DCBPVVal) : DCBPVComp → DCBPVComp
    | .ret v => .ret (substDCBPVVal depth arg v)
    | .force v => .force (substDCBPVVal depth arg v)
    | .letSync s b => .letSync (substDCBPVComp depth arg s) (substDCBPVComp (depth + 1) arg b)
end

/-- 1-step operational semantics of `∂CBPV` computations (`force (thunk c) ↦ c`,
synchronized dependent `letSync (ret v) body ↦ body[v/0]`, and congruence on `scrut`). -/
@[expose] def stepDCBPV : DCBPVComp → Option DCBPVComp
  | .ret _ => none
  | .force (.thunk c) => some c
  | .force _ => none
  | .letSync (.ret v) body => some (substDCBPVComp 0 v body)
  | .letSync scrut body =>
    match stepDCBPV scrut with
    | some scrut' => some (.letSync scrut' body)
    | none        => none

/-- **Synchronized Dependent `letSync` $\beta$-Law (`letSync_return_beta`):**
`letSync (ret v) body` steps deterministically in 1 step to `substDCBPVComp 0 v body`,
synchronizing pure value substitution before entering the dependent computation `body`. -/
theorem letSync_return_beta (v : DCBPVVal) (body : DCBPVComp) :
    stepDCBPV (.letSync (.ret v) body) = some (substDCBPVComp 0 v body) :=
  rfl

/-- Concrete `∂CBPV` witness: `letSync (force (thunk (ret 99))) (ret (bvar 0))` reduces in two
deterministic steps to `ret 99`. -/
theorem dcbpv_letSync_force_thunk_witness :
    let prog : DCBPVComp := .letSync (.force (.thunk (.ret (.lit 99)))) (.ret (.bvar 0))
    match stepDCBPV prog with
    | some mid => stepDCBPV mid = some (.ret (.lit 99))
    | none     => False :=
  rfl

end Aurora.Core.Syntax

end
