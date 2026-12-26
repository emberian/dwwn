module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic
public import Aurora.Prelude.BoundedXor
public import Aurora.Core.ModesAndGrades
public import Aurora.Core.DependentCBPV
public import Aurora.Core.ABTAndCAM
public import Aurora.Core.ArenaDecoder.Fields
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
   - `shiftCommit` absorbs `tagWord :: UInt64.ofNat (pIn + st.phaseOffset) :: a.encodeWords v` into `st.transcript`;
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

@[expose] def u8And (a b : UInt8) : UInt8 :=
  UInt8.ofBitVec (Aurora.Prelude.boundedAnd a.toBitVec b.toBitVec)

theorem u8And_native (a b : UInt8) : u8And a b = a &&& b := by
  rw [u8And, Aurora.Prelude.boundedAnd_eq_native]
  rfl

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
  challengeCodec       : Regime → ChallengeCodec := fun _ => .gf2_64
  challengeWords       : Regime → Nat := fun _ => 1
  decodeChallengeWords : (r : Regime) → List UInt64 → Carrier r := fun r _ => (ring r).zero
  /-- Lossless arena storage is optional for abstract rings. In particular,
  transcript words need not admit a computable left inverse. -/
  storage : Option (ArenaDecoder.Wire Regime × ((r : Regime) → ArenaDecoder.Wire (Carrier r))) := none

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

end Aurora.Core.Syntax

namespace Aurora.Core.ArenaDecoder
open Aurora.Core.Syntax

namespace Wire
instance : Wire StdRegime :=
  enum [.gf2, .gf2_64, .gf2_192, .intRing, .fp61, .cycloModQ]
    (fun | .gf2 => 0 | .gf2_64 => 1 | .gf2_192 => 2 | .intRing => 3 | .fp61 => 4 | .cycloModQ => 5)
    (by intro r; cases r <;> rfl)

end Wire

instance : Wire GF2_64 :=
  Wire.via GF2_64.val GF2_64.mk (fun _ => rfl)

instance : Wire GF2_192 :=
  Wire.via (fun x => (x.c0, x.c1, x.c2)) (fun (x,y,z) => ⟨x,y,z⟩) (fun _ => rfl)

/-- Reject out-of-range residues at the point of decoding. -/
instance {q : Nat} {hq : 1 < q} : Wire (ModRing q hq) :=
  Wire.via? ModRing.val (fun n => if h : n < q then some ⟨n,h⟩ else none)
    (fun x => dite_eq_left x.lt)

instance : Wire CycloModQ :=
  Wire.via (fun x => (x.c0, x.c1, x.c2, x.c3)) (fun (a,b,c,d) => ⟨a,b,c,d⟩)
    (fun _ => rfl)

end Aurora.Core.ArenaDecoder

namespace Aurora.Core.Syntax

open Aurora.Prelude
open Aurora.Core
open Aurora.Core.ABT
open Aurora.Proof.MBP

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
  storage := some (inferInstanceAs (ArenaDecoder.Wire StdRegime), fun r =>
    match r with
    | .gf2       => inferInstanceAs (ArenaDecoder.Wire Bool)
    | .gf2_64    => inferInstanceAs (ArenaDecoder.Wire GF2_64)
    | .gf2_192   => inferInstanceAs (ArenaDecoder.Wire GF2_192)
    | .intRing   => inferInstanceAs (ArenaDecoder.Wire Int)
    | .fp61      => inferInstanceAs (ArenaDecoder.Wire Fp61)
    | .cycloModQ => inferInstanceAs (ArenaDecoder.Wire CycloModQ))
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
  challengeCodec := fun r =>
    match r with
    | .gf2 => .gf2
    | .gf2_64 => .gf2_64
    | .gf2_192 => .gf2_192
    | .intRing => .intRing
    | .fp61 => .fp61
    | .cycloModQ => .cycloModQ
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
      rw [maskWords, maskWords]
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

/-- Self-delimiting words. A continuation tag before each word permits arbitrary
lengths without casting a list length to a machine integer. -/
@[expose] def cutFrame (tail : List UInt64) : List UInt64 → List UInt64
  | [] => 0 :: tail
  | x :: xs => 1 :: x :: cutFrame tail xs

@[expose] def cutOption (xs : Option (List UInt64)) (tail : List UInt64) : List UInt64 :=
  match xs with
  | none => 0 :: tail
  | some ws => 1 :: cutFrame tail ws

private theorem cutFrame_inj {xs ys a b : List UInt64} (h : cutFrame a xs = cutFrame b ys) :
    xs = ys ∧ a = b := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [cutFrame] at h ⊢; exact h
  | cons x xs ih =>
    cases ys with
    | nil => simp [cutFrame] at h
    | cons y ys =>
      simp only [cutFrame, List.cons.injEq, true_and] at h
      obtain ⟨rfl,tail⟩ := h
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl⟩

theorem cutOption_inj {xs ys : Option (List UInt64)} {a b : List UInt64}
    (h : cutOption xs a = cutOption ys b) : xs = ys ∧ a = b := by
  cases xs <;> cases ys <;> simp [cutOption] at h ⊢
  · exact h
  · exact cutFrame_inj h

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
    let handle := pc.demandHandle.map (fun h => [h.raw.toUInt64])
    UInt64.ofNat pc.slotIdx :: UInt64.ofNat pc.gen :: UInt64.ofNat pc.demandTag ::
      cutOption pc.demandWords (cutOption handle
        (cutOption (pc.expectedPlug.map b.encodeWords) (UInt64.ofNat wp.length :: wp)))

/-- Equal transcript words force equal runtime demands, including the optional
handle and the typed plug's encoding, irrespective of the payload. -/
theorem coCut_demands_bound {Sig : AlgSig} {a b : Ty Sig}
    {x y : PendingCutVal a.denote b.denote}
    (h : (Ty.coCut a b).encodeWords x = (Ty.coCut a b).encodeWords y) :
    x.demandWords = y.demandWords ∧ x.demandHandle = y.demandHandle ∧
    x.expectedPlug.map b.encodeWords = y.expectedPlug.map b.encodeWords := by
  simp only [encodeWords, List.cons.injEq] at h
  obtain ⟨words,rest⟩ := cutOption_inj h.2.2.2
  obtain ⟨handles,rest⟩ := cutOption_inj rest
  refine ⟨words,?_,(cutOption_inj rest).1⟩
  cases hx : x.demandHandle <;> cases hy : y.demandHandle <;>
    simp [hx,hy,UInt32.toUInt64_inj] at handles ⊢
  exact CamHandle.ext handles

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

/-- The supply for an exact binding must forbid both weakening and
contraction. A split can give the unused child a zero *demand*. That
erased placeholder is not a fresh supply. -/
@[expose] def tyAllowsGrade {Sig : AlgSig} (t : Ty Sig) (g : FIPGrade) : Bool :=
  if t.mustBeExact then g == .linExact else true

theorem tyAllowsGrade_exact_iff {Sig : AlgSig} {t : Ty Sig} (ht : t.mustBeExact = true)
    (g : FIPGrade) : tyAllowsGrade t g = true ↔ g = .linExact := by
  rw [tyAllowsGrade, ht]
  cases g <;> decide

theorem exact_grade_no_structural_rules {Sig : AlgSig} {t : Ty Sig} {g : FIPGrade}
    (ht : t.mustBeExact = true) (hg : tyAllowsGrade t g = true) :
    ¬ FIPGrade.SubFIP .zero g ∧ ¬ FIPGrade.SubFIP .omega g := by
  rw [(tyAllowsGrade_exact_iff ht g).mp hg]
  decide

/-- A unique reference may be dropped or frozen to a shared one, so it
cannot discharge a pending cut. -/
theorem coCut_forbids_omega_duplication {Sig : AlgSig} (posA negB : Ty Sig) :
    Ty.mustBeExact (Ty.coCut posA negB) = true ∧
    tyAllowsGrade (Ty.coCut posA negB) .omega = false ∧
    tyAllowsGrade (Ty.coCut posA negB) .linExact = true ∧
    tyAllowsGrade (Ty.coCut posA negB) .uniq = false ∧
    tyAllowsGrade (Ty.coCut posA negB) .zero = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Check whether a plugged value `plugged : negB.denote` satisfies the negative demand contract
recorded inside a parked `PendingCutVal`. -/
@[expose] def PendingCutVal.satisfiesDemand {Sig : AlgSig} {posA negB : Ty Sig}
    (pc : PendingCutVal posA.denote negB.denote) (plugged : negB.denote) : Bool :=
  let plugWords := negB.encodeWords plugged
  let okWords := match pc.demandWords with
    | none => true
    | some expected => decide (plugWords = expected)
  let okTyped := match pc.expectedPlug with
    | none => true
    | some exp => decide (plugWords = negB.encodeWords exp)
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

/-- Splitting any admissible exact supply routes precisely one live
demand. The other path cannot observe the erased placeholder. -/
theorem exact_grade_split {Sig : AlgSig} {t : Ty Sig} {s : SecrecyLabel}
    {g l r : FIPGrade} {L R Δ : List (BindEntry Sig)}
    (ht : t.mustBeExact = true) (hg : tyAllowsGrade t g = true)
    (sp : SplitCtx (⟨t,l,s⟩ :: L) (⟨t,r,s⟩ :: R) (⟨t,g,s⟩ :: Δ)) :
    (l = .zero ∧ (r = .lin ∨ r = .linExact)) ∨
    (r = .zero ∧ (l = .lin ∨ l = .linExact)) := by
  have eq := (tyAllowsGrade_exact_iff ht g).mp hg
  subst g
  cases sp with
  | cons _ sub _ => revert sub; cases l <;> cases r <;> decide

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
  | .bitXor => Aurora.Prelude.BoundedXor.bvXor a b
  | .bitAnd => Aurora.Prelude.boundedAnd a b

theorem evalBvBin_bitXor {w : Nat} (a b : BitVec w) :
    evalBvBin .bitXor a b = bvXor a b :=
  Aurora.Prelude.BoundedXor.bvXor_eq_native a b

theorem evalBvBin_bitAnd {w : Nat} (a b : BitVec w) :
    evalBvBin .bitAnd a b = bvAnd a b :=
  Aurora.Prelude.boundedAnd_eq_native a b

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
  | .b1 => BitVec.ofNat 64 (v.toNat % 2^8)
  | .b2 => BitVec.ofNat 64 (v.toNat % 2^16)
  | .b4 => BitVec.ofNat 64 (v.toNat % 2^32)
  | .b8 => v


private theorem truncate_native (v : BitVec 64) (n : Nat) (hn : n ≤ 64) :
    BitVec.ofNat 64 (v.toNat % 2^n) = v &&& BitVec.ofNat 64 (2^n - 1) := by
  have bound : 2^n ≤ 2^64 := Nat.pow_le_pow_right (by decide) hn
  have small : 2^n - 1 < 2^64 := Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)) bound
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) bound)]

theorem maskWord64_native (bw : ByteWidth) (v : BitVec 64) :
    maskWord64 bw v = match bw with
      | .b1 => v &&& 0xff#64
      | .b2 => v &&& 0xffff#64
      | .b4 => v &&& 0xffffffff#64
      | .b8 => v := by
  cases bw with
  | b1 => exact truncate_native v 8 (by decide)
  | b2 => exact truncate_native v 16 (by decide)
  | b4 => exact truncate_native v 32 (by decide)
  | b8 => rfl

end ByteWidth

-- `MemAccess`, `StepObs`, and `TrapReason` are canonically defined in `Aurora.Prelude.Basic`
-- and re-exported above.

/-- Word-aligned Fiat–Shamir input. The little-endian domain bytes are
`AURFS001`. Both natural numbers have self-delimiting limb counts. -/
@[expose] def spongeFrame (transcript : List UInt64) (cursor : Nat) : List UInt64 :=
  0x3130305346525541 :: (encodeNatLimbs cursor ++ encodeNatLimbs transcript.length ++ transcript)

/-- Equality of the permutation inputs before absorption determines the
entire cursor and every transcript word. No digest property is assumed. -/
theorem spongeFrame_injective {xs ys : List UInt64} {i j : Nat}
    (h : spongeFrame xs i = spongeFrame ys j) : i = j ∧ xs = ys := by
  simp only [spongeFrame, List.cons.injEq, true_and, List.append_assoc] at h
  obtain ⟨sameCursor, rest⟩ := Aurora.Core.ABT.encodeNatLimbs_append_injective h
  exact ⟨sameCursor, (Aurora.Core.ABT.encodeNatLimbs_append_injective rest).2⟩

/-- One indexed squeeze using the 24-round permutation at a 16-word rate.
Permute immediately on a full block, including an exact boundary. Finalize
with suffix 0x06 and the high bit of lane 15, even when they share a lane.
The public API returns just the first 64 bits of the final state. -/
@[expose] def defaultSponge (transcript : List UInt64) (cursor : Nat) : UInt64 :=
  let (s, pos) := (spongeFrame transcript cursor).foldl (fun (s, pos) w =>
    let next := xorRateLaneK s pos w
    if pos == 15 then (keccakF1600 next, 0) else (next, pos + 1)) (zeroKState, 0)
  (keccakF1600 (xorRateLaneK (xorRateLaneK s pos 0x06) 15 0x8000000000000000)).a00

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
/-- Independent Keccak vectors at capacity 72 bytes. The last vector fills
the first rate block exactly. The two central vectors differ only in bit
64 of the cursor. -/
theorem defaultSponge_known_answers :
    defaultSponge [] 0 = 0x5e1f8a187519dbe6 ∧
    defaultSponge [1,2] 0 = 0x670a73eaf69f7e23 ∧
    defaultSponge [1,2] 18446744073709551616 = 0x63412d216a0146c2 ∧
    defaultSponge [1,2,3,4,5,6,7,8,9,10,11,12] 0 = 0xbe3149f945a0137c := by
  decide +kernel

/- A regression for the state/word XOR relation in the review.
The two fixed inputs have the same XOR and different framed outputs.
This checks these inputs only, without assuming injectivity. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem defaultSponge_resists_xor_cancel_collision :
    ((1 : UInt64) ^^^ 2) = ((2 : UInt64) ^^^ 1) ∧
    defaultSponge [1,2] 0 ≠ defaultSponge [2,1] 0 := by
  decide +kernel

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
  phaseOffset   : Nat := 0
  blindNonce    : Nat := 0
  padTape       : Nat → Option BlindPads := fun _ => none
  blindCommit   : UInt64 → Nat → CommitHolder → List UInt64 → Option BlindPads → List UInt64 := defaultBlindCommit

/-- Operational step outcome specialized to `MachineState`, unified with `Aurora.Prelude.StepOutcome`. -/
abbrev StepOutcome (α : Type) := Aurora.Prelude.StepOutcome α MachineState

/-- Simultaneous register/PC/memory commit batch evaluated against the pre-state snapshot. -/
inductive RegWriteBatch (Sig : AlgSig) (Φ : List (Ty Sig × SecrecyLabel)) :
    List (BindEntry Sig) → Type where
  | nil {Δ} (u : UnusedCtx Δ) : RegWriteBatch Sig Φ Δ
  | cons {Δ₁ Δ₂ Δ} (regId : Nat) (sp : SplitCtx Δ₁ Δ₂ Δ)
      (val : Expr Sig Φ Δ₁ (.word 64) .pub)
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
      (g : FIPGrade) (hg : (g ≠ .zero ∧ g ≠ .bot) ∧ tyAllowsGrade a g = true)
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
      (codec : { c : ChallengeCodec // c = Sig.challengeCodec r })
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
  | memStore {Φ Δ₁ Δ₂ Δ₁₂ Δ₃ Δ pIn pOut b sec}
      (space : Nat) (width : ByteWidth)
      (spAddrVal : SplitCtx Δ₁ Δ₂ Δ₁₂)
      (spRest : SplitCtx Δ₁₂ Δ₃ Δ)
      (addr : Expr Sig Φ Δ₁ .addr .pub)
      (val : Expr Sig Φ Δ₂ (.word 64) .pub)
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
  /-- Positive sum elimination. Split once for the scrutinee. Both alternatives
  receive the same residual supply and only the selected payload. -/
  | caseSum {Φ Δ₁ Δ₂ Δ pIn pOut a₁ a₂ b secP sec}
      (g₁ g₂ : FIPGrade) (hg₁ : g₁ ≠ .zero ∧ g₁ ≠ .bot) (hg₂ : g₂ ≠ .zero ∧ g₂ ≠ .bot)
      (sp : SplitCtx Δ₁ Δ₂ Δ)
      (scrut : Expr Sig Φ Δ₁ (.sum a₁ a₂) secP)
      (left : Term Sig Φ (⟨a₁, g₁, secP⟩ :: Δ₂) pIn pOut b sec)
      (right : Term Sig Φ (⟨a₂, g₂, secP⟩ :: Δ₂) pIn pOut b sec) :
      Term Sig Φ Δ pIn pOut b sec

/-! ### Exact runtime supplies and multiplicity of open persistent parameters

A zero position produced by a split is a demand placeholder, represented
by Unit at runtime. Check supplies at entry and at each introducing binder.
Persistent inputs have no grade, so exact ones need a pathwise count.
-/
@[expose] def PhiVar.readsAt {Sig : AlgSig} {Φ a s} (i : Nat) : PhiVar Φ (a : Ty Sig) s → Nat
  | .here _ => if i == 0 then 1 else 0
  | .there x => match i with
    | 0 => 0
    | j+1 => x.readsAt j

@[expose] def Expr.phiReads {Sig : AlgSig} {Φ Δ a s} (i : Nat) : Expr Sig Φ Δ a s → Nat
  | .phiVar v _ => v.readsAt i
  | .weakenSec _ x | .wordToAddr x | .addrOffset _ x | .algNeg x
  | .algScale _ x | .inl x | .inr x | .readCommitted x | .virtLift _ x
  | .virtPullbackLin _ x | .forceVirt x => x.phiReads i
  | .bvBin _ _ x y | .bvUlt _ x y | .algBin _ _ x y | .pair _ x y
  | .virtAdd _ x y | .virtMul _ x y => x.phiReads i + y.phiReads i
  | .litUnit .. | .litBool .. | .litWord .. | .litAddr .. | .litCap ..
  | .litAlg .. | .deltaVar .. => 0

@[expose] def RegWriteBatch.phiReads {Sig : AlgSig} {Φ Δ} (i : Nat) :
    RegWriteBatch Sig Φ Δ → Nat
  | .nil _ => 0
  | .cons _ _ x rest => x.phiReads i + rest.phiReads i

/-- Zero and one mean the same count on every normal path. Counts above
one include path mismatches and captures by an arbitrarily repeated step. -/
@[expose] def Term.phiReads {Sig : AlgSig} {Φ Δ p q a s} (i : Nat) :
    Term Sig Φ Δ p q a s → Nat
  | .ret _ x | .parkCut _ _ _ _ _ _ _ x => x.phiReads i
  | .letNeed _ _ _ x k | .letPair _ _ _ _ _ x k | .shiftCommit _ _ _ _ _ x k
  | .memLoad _ _ _ _ _ x k | .specCapCheck _ _ _ x k | .bridgeCut _ _ _ _ _ _ _ x k =>
    x.phiReads i + k.phiReads i
  | .letPhi _ x k => x.phiReads i + k.phiReads (i+1)
  | .squeezeChallenge _ _ _ k => k.phiReads (i+1)
  | .readReg _ _ _ k | .readPc _ _ k => k.phiReads i
  | .memStore _ _ _ _ x y k | .fillCut _ _ _ _ _ _ x y k =>
    x.phiReads i + y.phiReads i + k.phiReads i
  | .parCommit _ _ w pc _ k =>
    w.phiReads i + (pc.map (fun x => x.phiReads i)).getD 0 + k.phiReads i
  | .gammaMux _ c l r | .caseSum _ _ _ _ _ c l r =>
    let nl := l.phiReads i
    let nr := r.phiReads i
    if nl == nr then c.phiReads i + nl else 2
  | .thetaLoop _ _ x step k =>
    if step.phiReads i == 0 then x.phiReads i + k.phiReads i else 2

/-- A one-shot result can be forwarded directly, or moved immediately
to Δ. After a move the persistent slot must never be read again. -/
@[expose] def Term.transfersHead {Sig : AlgSig} {Φ Δ p q a s} :
    Term Sig Φ Δ p q a s → Bool
  | .ret _ (.phiVar (.here _) _) => true
  | .letNeed .linExact _ _ (.phiVar (.here _) _) k => k.phiReads 0 == 0
  | _ => false

@[expose] def Term.exactBinders {Sig : AlgSig} {Φ Δ p q a s} :
    Term Sig Φ Δ p q a s → Bool
  | .ret .. | .parkCut .. => true
  | .letNeed _ _ _ _ k | .readReg _ _ _ k | .readPc _ _ k
  | .squeezeChallenge _ _ _ k | .memLoad _ _ _ _ _ _ k | .memStore _ _ _ _ _ _ k
  | .specCapCheck _ _ _ _ k | .parCommit _ _ _ _ _ k | .bridgeCut _ _ _ _ _ _ _ _ k =>
    k.exactBinders
  | .letPhi (a := t) _ x k =>
    (!t.mustBeExact || k.transfersHead) && x.exactBinders && k.exactBinders
  | .letPair (a₁ := u) (a₂ := v) g h _ _ _ _ k =>
    tyAllowsGrade u g && tyAllowsGrade v h && k.exactBinders
  | .shiftCommit (a := t) _ _ g _ _ _ k => tyAllowsGrade (.downPos t) g && k.exactBinders
  | .gammaMux _ _ l r => l.exactBinders && r.exactBinders
  | .caseSum (a₁ := u) (a₂ := v) g h _ _ _ _ l r =>
    tyAllowsGrade u g && tyAllowsGrade v h && l.exactBinders && r.exactBinders
  | .thetaLoop (a := u) (b := v) _ _ _ step k =>
    tyAllowsGrade u .lin && tyAllowsGrade v .lin && step.exactBinders && k.exactBinders
  | .fillCut (posA := u) (negB := v) g h _ _ _ _ _ _ k =>
    tyAllowsGrade u g && tyAllowsGrade v h && k.exactBinders

@[expose] def Term.exactBindings {Sig : AlgSig} {Φ Δ p q a s} (t : Term Sig Φ Δ p q a s) : Bool :=
  Δ.all (fun e => tyAllowsGrade e.ty e.grade) &&
  Φ.zipIdx.all (fun x => !x.1.1.mustBeExact || t.phiReads x.2 == 1) &&
  t.exactBinders

/-- An exact temporary cannot be ignored, duplicated or read again after a
transfer. The accepted program moves its freshly parked ticket exactly once. -/
theorem exactBindings_park_transfer :
    let T : Ty stdAlgSig := .coCut .unit .unit
    let ticket : Term stdAlgSig [] [] 0 0 T .pub :=
      .parkCut 0 0 0 .unit none none (Nat.le_refl 0) (.litUnit .nil)
    let x : Expr stdAlgSig [(T,.pub)] [] T .pub := .phiVar (.here rfl) .nil
    let take : Expr stdAlgSig [(T,.pub)] [⟨T,.linExact,.pub⟩] T .pub :=
      .deltaVar (.here rfl rfl .nil)
    let transfer : Term stdAlgSig [] [] 0 0 T .pub :=
      .letPhi .nil ticket (.letNeed .linExact ⟨by decide, rfl⟩ .nil x (.ret (Nat.le_refl 0) take))
    let drop : Term stdAlgSig [] [] 0 0 .unit .pub :=
      .letPhi .nil ticket (.ret (Nat.le_refl 0) (.litUnit .nil))
    let dup : Term stdAlgSig [] [] 0 0 (.prod T T) .pub :=
      .letPhi .nil ticket (.ret (Nat.le_refl 0) (.pair .nil x x))
    let twice : Term stdAlgSig [] [] 0 0 (.prod T T) .pub :=
      .letPhi .nil ticket (.letNeed .linExact ⟨by decide, rfl⟩ .nil x
        (.ret (Nat.le_refl 0) (.pair
          (.cons (g₁ := .linExact) (g₂ := .zero) (by decide) rfl .nil)
          take (.phiVar (.here rfl) (.cons rfl .nil)))))
    transfer.exactBindings = true ∧ drop.exactBindings = false ∧
      dup.exactBindings = false ∧ twice.exactBindings = false :=
  ⟨rfl, rfl, rfl, rfl⟩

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

/-- The body is a template at its static input phase. Iteration i rebases
all commitments, including nested ones, by i times the stride. The unused
suffix on early exit is reserved as empty phases. The continuation already
has the end-of-reservation phase in its static index. -/
@[expose] def runThetaPhases {A B C : Type}
    (stepFn : A → MachineState → StepOutcome (Sum A B) × StepObs)
    (contFn : B → MachineState → StepOutcome C × StepObs)
    (stride base : Nat) : Nat → Nat → A → MachineState → StepOutcome C × StepObs
  | 0, _, _, st => (.trapped .outOfFuel { st with phaseOffset := base }, .empty)
  | k+1, i, a, st =>
    let (out, obs) := stepFn a { st with phaseOffset := base + i * stride }
    match out with
    | .trapped r t => (.trapped r { t with phaseOffset := base }, obs)
    | .ok (.inl a') t =>
      let (res, more) := runThetaPhases stepFn contFn stride base k (i+1) a' t
      (res, obs.append more)
    | .ok (.inr b) t =>
      let (res, more) := contFn b { t with phaseOffset := base }
      (res, obs.append more)

@[expose] def runStridedThetaLoop {A B C : Type} (stride : Nat)
    (stepFn : A → MachineState → StepOutcome (Sum A B) × StepObs)
    (contFn : B → MachineState → StepOutcome C × StepObs)
    (fuel : Nat) (a : A) (st : MachineState) : StepOutcome C × StepObs :=
  match stride with
  | 0 => runThetaLoop stepFn contFn fuel a st
  | n+1 => runThetaPhases stepFn contFn (n+1) st.phaseOffset fuel 0 a st

/-- Domain-separation marker word absorbed into `st.transcript` on every `squeezeChallenge`. -/
@[expose] def squeezeDomainMarker (cursor : Nat) : UInt64 :=
  Aurora.Prelude.boundedXor64 0x53515545455a4500 (UInt64.ofNat cursor)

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
    let cell : CommittedCell a.denote := { val := v, phase := pIn + st.phaseOffset }
    let absorbed :=
      if secA == .pub && holder == .localProver then
        tagWord :: UInt64.ofNat (pIn + st.phaseOffset) :: a.encodeWords v
      else
        st.blindCommit tagWord (pIn + st.phaseOffset) holder (a.encodeWords v) (st.padTape st.blindNonce)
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
        -- Use decidable equality directly here and in the rights check to avoid order instances.
        fun spc adr => if spc == space && decide (adr.toNat = BitVec.toNat a) then wVal else st.mem spc adr
      let st' := { st with mem := mem', meter := st.meter - 1 }
      let ev : MemAccess := { space := space, addr := a, byteCount := width.byteCount, isWrite := true }
      let (out, obs) := evalSem φ δ₃ st' body
      (out, StepObs.append { StepObs.empty with memAccesses := [ev] } obs)
  | .specCapCheck expectedBank requiredRights sp cap onPass =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let c := evalExpr φ δ₁ cap
    if c.bankId == expectedBank && decide (u8And c.rightsBits requiredRights = requiredRights) then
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
  | .caseSum (a₁ := a₁) (a₂ := a₂) (secP := secP) g₁ g₂ _ _ sp scrut left right =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let branchObs : StepObs := { StepObs.empty with secretDepBranch := (secP == .hid) }
    let (out, obs) := match evalExpr φ δ₁ scrut with
      | .inl v => evalSem φ (.cons (mkEntryVal (ty := a₁) (sec := secP) g₁ v) δ₂) st left
      | .inr v => evalSem φ (.cons (mkEntryVal (ty := a₂) (sec := secP) g₂ v) δ₂) st right
    (out, StepObs.append branchObs obs)
  | .gammaMux (secCond := secCond) sp cond thenBr elseBr =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let b : Bool := evalExpr φ δ₁ cond
    let branchObs : StepObs := { StepObs.empty with secretDepBranch := (secCond == .hid) }
    let (out, obs) := if b then evalSem φ δ₂ st thenBr else evalSem φ δ₂ st elseBr
    (out, StepObs.append branchObs obs)
  | .thetaLoop (a := a) (b := bTy) (sec := sec) (phaseStride := stride) fuel sp init step cont =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let initVal := evalExpr φ δ₁ init
    runStridedThetaLoop stride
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
  | .gammaMux _ _ thenBr elseBr | .caseSum _ _ _ _ _ _ thenBr elseBr =>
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

/-- The step returns a sum. Its peak bounds both feedback and the exit
payload. Stop when further iterations cannot raise the bound. -/
@[expose] def thetaDegree (step : Nat → Nat) : Nat → Nat → Nat
  | 0, d => d
  | n + 1, d =>
    let next := step d
    if next ≤ d then d else thetaDegree step n next

theorem thetaDegree_one (step : Nat → Nat) (d : Nat) :
    thetaDegree step 1 d = max d (step d) := by
  simp only [thetaDegree]
  split <;> omega

theorem thetaDegree_init_le (step : Nat → Nat) (fuel d : Nat) :
    d ≤ thetaDegree step fuel d := by
  induction fuel generalizing d with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [thetaDegree]
    dsimp only
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (by omega) (ih (step d))

theorem thetaDegree_prefix (step : Nat → Nat) {i n : Nat} (h : i ≤ n) (d : Nat) :
    thetaDegree step i d ≤ thetaDegree step n d := by
  induction n generalizing i d with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ n ih =>
    cases i with
    | zero => exact thetaDegree_init_le step _ d
    | succ i =>
      rw [thetaDegree, thetaDegree]
      dsimp only
      split
      · exact Nat.le_refl _
      · exact ih (Nat.le_of_succ_le_succ h) (step d)

/-- Share the first body traversal with the degree-independent event counts. -/
@[expose] def thetaMetrics (body : Nat → CircuitMetrics) (fuel d : Nat) : CircuitMetrics :=
  let ms := body d
  let peak := match fuel with
    | 0 => d
    | n + 1 => if ms.maxDegree ≤ d then d
      else thetaDegree (fun x => (body x).maxDegree) n ms.maxDegree
  { committedCells     := fuel * ms.committedCells
    maxDegree          := peak
    lookupPorts        := fuel * ms.lookupPorts
    bridgeCuts         := fuel * ms.bridgeCuts
    transcriptSqueezes := fuel * ms.transcriptSqueezes }

theorem thetaMetrics_degree (body : Nat → CircuitMetrics) (fuel d : Nat) :
    (thetaMetrics body fuel d).maxDegree =
      thetaDegree (fun x => (body x).maxDegree) fuel d := by
  cases fuel <;> rfl

/-- Environment-aware static circuit fold (`costStaticCircuitEnv`):
- `.shiftCommit` (`↓⁺`) commits 1 trace cell, accounts `Nat.max 1 (exprDegreeEnv phiDeg deltaDeg rhs)`,
  and resets the newly bound committed-cell wire's degree to `1` in `body`;
- `.letNeed` propagates the expression degree unchanged, including degree zero
  for constants. Only an actual commitment turns a constant into a degree-one wire.
- `.letPhi` conservatively passes at least one for the result of a computation. -/
@[expose] def costStaticCircuitEnv {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel}
    (phiDeg deltaDeg : List Nat) : Term Sig Φ Δ pIn pOut ty sec → CircuitMetrics
  | .ret _ e => { CircuitMetrics.zero with maxDegree := exprDegreeEnv phiDeg deltaDeg e }
  | .letNeed _ _ _ rhs body =>
    let dRhs := exprDegreeEnv phiDeg deltaDeg rhs
    CircuitMetrics.seq { CircuitMetrics.zero with maxDegree := dRhs }
      (costStaticCircuitEnv phiDeg (dRhs :: deltaDeg) body)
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
  | .caseSum _ _ _ _ _ scrut left right =>
    let d := Nat.max 1 (exprDegreeEnv phiDeg deltaDeg scrut)
    CircuitMetrics.seq { CircuitMetrics.zero with maxDegree := d }
      (CircuitMetrics.seq (costStaticCircuitEnv phiDeg (d :: deltaDeg) left)
        (costStaticCircuitEnv phiDeg (d :: deltaDeg) right))
  | .gammaMux _ _ thenBr elseBr =>
    CircuitMetrics.seq (costStaticCircuitEnv phiDeg deltaDeg thenBr)
      (costStaticCircuitEnv phiDeg deltaDeg elseBr)
  | .thetaLoop fuel _ init step cont =>
    let looped := thetaMetrics (fun d => costStaticCircuitEnv phiDeg [d] step)
      fuel (exprDegreeEnv phiDeg deltaDeg init)
    CircuitMetrics.seq looped
      (costStaticCircuitEnv phiDeg (Nat.max 1 looped.maxDegree :: deltaDeg) cont)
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

/-- Each prefix includes the initializer and every feedback degree
through that iteration. This bounds early exits too. The continuation
is charged once at the largest possible payload degree. -/
theorem thetaLoop_degree {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ₁ Δ₂ Δ : List (BindEntry Sig)} {p q stride : Nat} {a b c : Ty Sig} {sec : SecrecyLabel}
    (φ δ : List Nat) (fuel : Nat) (sp : SplitCtx Δ₁ Δ₂ Δ) (init : Expr Sig Φ Δ₁ a sec)
    (body : Term Sig Φ [⟨a, .lin, sec⟩] p (p + stride) (.sum a b) sec)
    (k : Term Sig Φ (⟨b, .lin, sec⟩ :: Δ₂) (p + fuel * stride) q c sec) :
    let transfer := fun d => (costStaticCircuitEnv φ [d] body).maxDegree
    let run := fun n => thetaDegree transfer n (exprDegreeEnv φ δ init)
    let bound := (costStaticCircuitEnv φ δ (.thetaLoop (phaseStride := stride) fuel sp init body k)).maxDegree
    bound = max (run fuel) (costStaticCircuitEnv φ (max 1 (run fuel) :: δ) k).maxDegree ∧
      ∀ i, i ≤ fuel → run i ≤ bound := by
  intro transfer run bound
  have eq : bound = max (run fuel) (costStaticCircuitEnv φ (max 1 (run fuel) :: δ) k).maxDegree := by
    simp only [bound, costStaticCircuitEnv, CircuitMetrics.seq, thetaMetrics_degree, run, transfer]
  refine ⟨eq, fun i hi => ?_⟩
  rw [eq]
  exact Nat.le_trans (thetaDegree_prefix transfer hi _) (Nat.le_max_left _ _)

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

/-- Evidence specific to two invocations, with the cursor already fixed in
`f`. Both the input inequality and the observed output equality refer to
the supplied traces. -/
structure SpongeCollisionBetween (f : List UInt64 → UInt64) (xs ys : List UInt64) : Type where
  evidence : PLift (xs ≠ ys ∧ f xs = f ys)

/-- The branch is computed by comparing the supplied inputs. -/
@[expose] def extractSpongeCollision (f : List UInt64 → UInt64) (xs ys : List UInt64)
    (observed : f xs = f ys) : PSum (xs = ys) (SpongeCollisionBetween f xs ys) :=
  if h : xs = ys then .inl h else .inr ⟨⟨h, observed⟩⟩

theorem sponge_eq_or_collision_between (f : List UInt64 → UInt64) (xs ys : List UInt64)
    (observed : f xs = f ys) :
    xs = ys ∨ ((xs ≠ ys ∧ f xs = f ys) ∧
      ∃ w : SpongeCollisionBetween f xs ys, extractSpongeCollision f xs ys observed = .inr w) := by
  cases extractSpongeCollision f xs ys observed with
  | inl h => exact .inl h
  | inr w => exact .inr ⟨w.evidence.down, w, rfl⟩

/-- The transcript passed to the squeeze after committing a public value.
A blinded holder can intentionally redact an unprovisioned payload. -/
@[expose] def publicCommitTrace (st : MachineState) (holder : CommitHolder)
    (tag : UInt64) (phase : Nat) (words : List UInt64) : List UInt64 :=
  st.transcript ++
    if holder == .localProver then tag :: UInt64.ofNat (phase + st.phaseOffset) :: words
    else st.blindCommit tag (phase + st.phaseOffset) holder words (st.padTape st.blindNonce)

theorem publicCommitTrace_local_iff (st : MachineState) (tag : UInt64) (phase : Nat)
    (xs ys : List UInt64) :
    publicCommitTrace st .localProver tag phase xs = publicCommitTrace st .localProver tag phase ys ↔
      xs = ys := by
  constructor
  · intro h
    exact (List.cons.inj (List.cons.inj (List.append_cancel_left h)).2).2
  · intro h; rw [h]

/-- Suffixes have the same length, so extending the public transcript
cannot erase a difference between the two pre-squeeze traces. -/
theorem squeeze_trace_eq_iff (sponge : List UInt64 → Nat → UInt64)
    (xs ys : List UInt64) (cursor k : Nat) :
    xs ++ (squeezeDomainMarker cursor :: squeezeWords sponge xs cursor k) =
    ys ++ (squeezeDomainMarker cursor :: squeezeWords sponge ys cursor k) ↔ xs = ys := by
  constructor
  · intro h
    have he := congrArg List.length h
    simp only [List.length_append, List.length_cons, squeezeWords_length] at he
    exact list_append_eq_left_of_length (Nat.add_right_cancel he) h
  · intro h; rw [h]

/-- For any nonempty width, equality of the entire squeezed stream
implies equality of the first word at the specified cursor. -/
theorem squeezeWords_first_eq (sponge : List UInt64 → Nat → UInt64) (xs ys : List UInt64)
    (cursor k : Nat) (width : 0 < k)
    (h : squeezeWords sponge xs cursor k = squeezeWords sponge ys cursor k) :
    sponge xs cursor = sponge ys cursor := by
  cases k with
  | zero => cases width
  | succ => exact (List.cons.inj h).1

/-- A decoder such as GF(2) can identify distinct word streams. Account for
that separately from equality of the full stream, at every width. -/
theorem decoded_challenge_binding {Sig : AlgSig} (r : Sig.Regime)
    (sponge : List UInt64 → Nat → UInt64) (cursor : Nat) (xs ys : List UInt64)
    (width : 0 < Sig.challengeWords r) :
    let a := squeezeWords sponge xs cursor (Sig.challengeWords r)
    let b := squeezeWords sponge ys cursor (Sig.challengeWords r)
    Sig.decodeChallengeWords r a = Sig.decodeChallengeWords r b →
      xs = ys ∨ (xs ≠ ys ∧ a = b ∧ sponge xs cursor = sponge ys cursor) ∨
      (a ≠ b ∧ Sig.decodeChallengeWords r a = Sig.decodeChallengeWords r b) := by
  intro a b same
  if h : a = b then
    have first := squeezeWords_first_eq sponge xs ys cursor _ width h
    exact (sponge_eq_or_collision_between (fun t => sponge t cursor) xs ys first).imp_right
      (fun bad => Or.inl ⟨bad.1.1, h, bad.1.2⟩)
  else
    exact .inr (.inr ⟨h, same⟩)

/-- Evaluate both actual commit/squeeze programs. Their final transcripts
are equal precisely when their pre-squeeze traces agree. Equal challenges
on distinct traces give either a match at every raw word or a decoder alias.
Trace equality alone need not imply equality of arbitrary committed values. -/
theorem shiftCommit_transcript_determines_challenge {Sig : AlgSig}
    {Φ : List (Ty Sig × SecrecyLabel)} {pIn pOut : Nat}
    {a : Ty Sig} {r : Sig.Regime}
    (holder : CommitHolder) (tagWord : UInt64)
    (hAdv : pIn < pOut) (codec : { c : ChallengeCodec // c = Sig.challengeCodec r })
    (e₁ e₂ : Expr Sig Φ [] a .pub)
    (φ : PhiEnv Φ) (st : MachineState)
    (hWidthPos : 0 < Sig.challengeWords r) :
    let mkTerm (e : Expr Sig Φ [] a .pub) : Term Sig Φ [] pIn pOut (.alg r) .pub :=
      .shiftCommit holder tagWord .omega ⟨by decide, by decide⟩ .nil e
        (.squeezeChallenge r hAdv codec
          (.ret (Nat.le_refl pOut) (.phiVar (.here rfl) (.cons rfl .nil))))
    let tr₁ := publicCommitTrace st holder tagWord pIn (a.encodeWords (evalExpr φ .nil e₁))
    let tr₂ := publicCommitTrace st holder tagWord pIn (a.encodeWords (evalExpr φ .nil e₂))
    let ws₁ := squeezeWords st.sponge tr₁ st.squeezeCursor (Sig.challengeWords r)
    let ws₂ := squeezeWords st.sponge tr₂ st.squeezeCursor (Sig.challengeWords r)
    match (evalSem φ .nil st (mkTerm e₁)).1, (evalSem φ .nil st (mkTerm e₂)).1 with
    | .ok ch₁ st₁, .ok ch₂ st₂ =>
      (st₁.transcript = st₂.transcript ↔ tr₁ = tr₂) ∧
      (tr₁ = tr₂ → ch₁ = ch₂) ∧
      (ch₁ = ch₂ → tr₁ = tr₂ ∨
        (tr₁ ≠ tr₂ ∧ ws₁ = ws₂ ∧ st.sponge tr₁ st.squeezeCursor = st.sponge tr₂ st.squeezeCursor) ∨
        (ws₁ ≠ ws₂ ∧ Sig.decodeChallengeWords r ws₁ = Sig.decodeChallengeWords r ws₂))
    | _, _ => False := by
  intro mkTerm tr₁ tr₂ ws₁ ws₂
  have forward : tr₁ = tr₂ → Sig.decodeChallengeWords r ws₁ = Sig.decodeChallengeWords r ws₂ := by
    intro h
    unfold ws₁ ws₂
    rw [h]
  have post := squeeze_trace_eq_iff st.sponge tr₁ tr₂ st.squeezeCursor (Sig.challengeWords r)
  have binding := decoded_challenge_binding (Sig := Sig) r st.sponge st.squeezeCursor tr₁ tr₂ hWidthPos
  cases holder <;> exact ⟨post, forward, binding⟩

/-- With a provisioned pad stream the default blinder also preserves the
distinction between two payloads. This does not apply to redacted events. -/
theorem publicCommitTrace_provisioned_iff (st : MachineState) (holder : CommitHolder)
    (tag : UInt64) (phase : Nat) (xs ys : List UInt64) (pads : BlindPads)
    (hd : st.blindCommit = defaultBlindCommit) (hp : st.padTape st.blindNonce = some pads) :
    publicCommitTrace st holder tag phase xs = publicCommitTrace st holder tag phase ys ↔ xs = ys := by
  constructor
  · intro h
    unfold publicCommitTrace at h
    have ht := List.append_cancel_left h
    split at ht
    · exact (List.cons.inj (List.cons.inj ht).2).2
    · rw [hd, hp] at ht
      exact defaultBlindCommit_injective tag (phase + st.phaseOffset) holder pads xs ys ht
  · intro h; rw [h]

/-- The 64-bit binary-field decoder preserves every bit, so equal live
challenges here cannot be explained by a decoder alias. -/
theorem shiftCommit_gf2_64_binding (st : MachineState) (tag : UInt64)
    (x y : BitVec 64) :
    let run (w : BitVec 64) : Term stdAlgSig [] [] 0 1 (.alg .gf2_64) .pub :=
      .shiftCommit .localProver tag .omega ⟨by decide, by decide⟩ .nil (.litWord (sec := .pub) w .nil)
        (.squeezeChallenge .gf2_64 (by decide) ⟨.gf2_64, rfl⟩
          (.ret (Nat.le_refl 1) (.phiVar (.here rfl) (.cons rfl .nil))))
    let trace := fun w => publicCommitTrace st .localProver tag 0
      ((Ty.word (Sig := stdAlgSig) 64).encodeWords w)
    match (evalSem .nil .nil st (run x)).1, (evalSem .nil .nil st (run y)).1 with
    | .ok a _, .ok b _ =>
      a = b → trace x = trace y ∨
        (trace x ≠ trace y ∧ st.sponge (trace x) st.squeezeCursor = st.sponge (trace y) st.squeezeCursor)
    | _, _ => False := by
  intro run trace
  change GF2_64.mk (st.sponge (trace x) st.squeezeCursor).toBitVec =
      GF2_64.mk (st.sponge (trace y) st.squeezeCursor).toBitVec → _
  intro he
  exact (sponge_eq_or_collision_between (fun t => st.sponge t st.squeezeCursor) (trace x) (trace y)
    (UInt64.eq_of_toBitVec_eq (GF2_64.mk.inj he))).imp_right And.left

/-- At a 64-bit public input the serializer retains the entire machine
word. This statement deliberately fixes the input type. -/
theorem publicCommitTrace_word64_injective (st : MachineState) (tag : UInt64)
    (phase : Nat) (x y : BitVec 64)
    (h : publicCommitTrace st .localProver tag phase ((Ty.word (Sig := stdAlgSig) 64).encodeWords x) =
         publicCommitTrace st .localProver tag phase ((Ty.word (Sig := stdAlgSig) 64).encodeWords y)) :
    x = y := by
  have words : [UInt64.ofNat x.toNat] = [UInt64.ofNat y.toNat] :=
    (publicCommitTrace_local_iff st tag phase _ _).mp h
  have n := congrArg UInt64.toNat (List.cons.inj words).1
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at n
  exact BitVec.eq_of_toNat_eq n

/-- The tower-field decoder retains all three words. On a public local
word commitment, equal challenges imply equal inputs or a match of the
full 192-bit streams on the two distinct, actual traces. -/
theorem shiftCommit_gf2_192_binding (st : MachineState) (tag : UInt64)
    (x y : BitVec 64) :
    let run (w : BitVec 64) : Term stdAlgSig [] [] 0 1 (.alg .gf2_192) .pub :=
      .shiftCommit .localProver tag .omega ⟨by decide, by decide⟩ .nil (.litWord (sec := .pub) w .nil)
        (.squeezeChallenge .gf2_192 (by decide) ⟨.gf2_192, rfl⟩
          (.ret (Nat.le_refl 1) (.phiVar (.here rfl) (.cons rfl .nil))))
    let trace := fun w => publicCommitTrace st .localProver tag 0
      ((Ty.word (Sig := stdAlgSig) 64).encodeWords w)
    match (evalSem .nil .nil st (run x)).1, (evalSem .nil .nil st (run y)).1 with
    | .ok a _, .ok b _ =>
      a = b → x = y ∨ (trace x ≠ trace y ∧
        squeezeWords st.sponge (trace x) st.squeezeCursor 3 =
        squeezeWords st.sponge (trace y) st.squeezeCursor 3)
    | _, _ => False := by
  intro run trace
  change stdAlgSig.decodeChallengeWords .gf2_192 (squeezeWords st.sponge (trace x) st.squeezeCursor 3) =
         stdAlgSig.decodeChallengeWords .gf2_192 (squeezeWords st.sponge (trace y) st.squeezeCursor 3) → _
  intro he
  if ht : trace x = trace y then
    exact .inl (publicCommitTrace_word64_injective st tag 0 x y ht)
  else
    refine .inr ⟨ht, ?_⟩
    simp only [squeezeWords, List.cons.injEq, and_true]
    exact ⟨UInt64.eq_of_toBitVec_eq (congrArg (fun z : GF2_192 => z.c0.val) he),
           UInt64.eq_of_toBitVec_eq (congrArg (fun z : GF2_192 => z.c1.val) he),
           UInt64.eq_of_toBitVec_eq (congrArg (fun z : GF2_192 => z.c2.val) he)⟩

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
      .squeezeChallenge .gf2_192 (by decide) ⟨.gf2_192, rfl⟩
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
      .letNeed .omega ⟨by decide, by rfl⟩ .nil xx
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
  erw [hFail]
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

theorem splitDeltaEnv_pub_eq {Sig : AlgSig} :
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

/-! ### Checking public effects

Memory and architectural registers have public contents by construction.
Control-dependent traps, access traces and transcripts are observable too.
The deterministic check uses the same random tape on both runs. A hidden
commit requires a separate coupling argument and cannot pass this gate. -/
section
variable {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
  {D : List (BindEntry S)} {a : Ty S} {s : SecrecyLabel} {p q : Nat}

@[expose] def Expr.isPublic {S : AlgSig} {Φ D a l} (_ : Expr S Φ D a l) : Bool :=
  l == .pub

@[expose] def RegWriteBatch.isIfcSafe {D : List (BindEntry S)} : RegWriteBatch S Φ D → Bool
  | .nil _ => true
  | .cons _ _ x xs => x.isPublic && xs.isIfcSafe

theorem RegWriteBatch.public (w : RegWriteBatch S Φ D) : w.isIfcSafe = true := by
  induction w with
  | nil => rfl
  | cons _ _ _ _ ih => exact ih

theorem evalRegWriteBatch_pub_eq (φ ψ : PhiEnv Φ) (hp : PhiPubEq φ ψ)
    (δ ε : DeltaEnv D) (hd : DeltaPubEq δ ε) (w : RegWriteBatch S Φ D) :
    evalRegWriteBatch φ δ w = evalRegWriteBatch ψ ε w := by
  induction w with
  | nil => rfl
  | cons _ sp val _ ih =>
    obtain ⟨hl,hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [evalRegWriteBatch, secrecy_noninterference_expr val φ ψ hp _ _ hl,
      ih _ _ hr]

-- Keep the generated matcher independent of the sparse bit-mask primitive.
set_option backward.match.sparseCases false in
/-- A hidden choice is confined to two effect-free returns of hidden type.
In particular even a hidden-result branch cannot condition a public store. -/
@[expose] def Term.justReturns : Term S Φ D p q a s → Bool
  | .ret .. => true
  | _ => false

@[expose] def Term.isIfcSafe {Φ : List (Ty S × SecrecyLabel)} {D : List (BindEntry S)}
    {p q : Nat} {a : Ty S} {s : SecrecyLabel} : Term S Φ D p q a s → Bool
  | .ret .. | .parkCut .. => true
  | .letNeed _ _ _ _ k | .letPair _ _ _ _ _ _ k | .readReg _ _ _ k | .readPc _ _ k
  | .memLoad _ _ _ _ _ _ k | .specCapCheck _ _ _ _ k | .squeezeChallenge _ _ _ k
  | .bridgeCut _ _ _ _ _ _ _ _ k => k.isIfcSafe
  | .letPhi _ x k => x.isIfcSafe && k.isIfcSafe
  | .gammaMux (secCond := l) _ _ x y | .caseSum (secP := l) _ _ _ _ _ _ x y =>
      l.le s && (l == .pub || (x.justReturns && y.justReturns)) && x.isIfcSafe && y.isIfcSafe
  | .thetaLoop _ _ _ step k => s.le .pub && step.isIfcSafe && k.isIfcSafe
  | .parCommit _ _ w _ _ k => w.isIfcSafe && k.isIfcSafe
  | .memStore _ _ _ _ _ val k => val.isPublic && k.isIfcSafe
  | .fillCut _ _ _ _ _ _ _ _ k => s.le .pub && k.isIfcSafe
  | .shiftCommit _ _ _ _ _ x k => x.isPublic && k.isIfcSafe

private theorem ifc_le_pub {l : SecrecyLabel} (h : l.le .pub = true) : l = .pub := by
  cases l with
  | pub => rfl
  | hid => cases h

private theorem append_obs_eq {α : Type} {l r : StepOutcome α × StepObs} (o : StepObs)
    (h : l = r) : (l.1, o.append l.2) = (r.1, o.append r.2) := by
  rw [h]

private theorem evalIfc_lockstep (e : Term S Φ D p q a s) (pub : s = .pub)
    (he : Term.isIfcSafe e = true)
    (φ ψ : PhiEnv Φ) (hp : PhiPubEq φ ψ)
    (δ ε : DeltaEnv D) (hd : DeltaPubEq δ ε) (st : MachineState) :
    evalSem φ δ st e = evalSem ψ ε st e := by
  induction e generalizing st with
  | ret _ x | parkCut _ _ _ _ _ _ _ x =>
    subst pub
    simp only [evalSem, secrecy_noninterference_expr x φ ψ hp δ ε hd]
  | @letNeed _ _ _ _ _ _ _ _ label _ g _ sp x _ ih =>
    obtain ⟨hl,hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [evalSem]
    refine ih pub he φ ψ hp _ _ ?_ st
    cases label
    all_goals first
      | exact hr
      | exact ⟨congrArg (mkEntryVal g) (secrecy_noninterference_expr x φ ψ hp _ _ hl), hr⟩
  | @letPair _ _ _ _ _ _ _ _ _ label _ g f _ _ sp x _ ih =>
    obtain ⟨hl,hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [evalSem]
    refine ih pub he φ ψ hp _ _ ?_ st
    cases label
    all_goals first
      | exact hr
      | rw [secrecy_noninterference_expr x φ ψ hp _ _ hl]; exact ⟨rfl,rfl,hr⟩
  | letPhi sp x k ix ik =>
    obtain ⟨hl,hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    obtain ⟨hx,hk⟩ := Bool.and_eq_true _ _ |>.mp he
    simp only [evalSem, ix rfl hx φ ψ hp _ _ hl st]
    split
    · rfl
    · rename_i v mid _
      rw [ik pub hk (.cons v φ) (.cons v ψ) ⟨rfl,hp⟩ _ _ hr mid]
  | shiftCommit holder tag g _ sp x _ ih =>
    obtain ⟨hl,hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [Term.isIfcSafe, Expr.isPublic, Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨rfl,hk⟩ := he
    simp only [evalSem, secrecy_noninterference_expr x φ ψ hp _ _ hl]
    apply append_obs_eq
    refine ih pub hk φ ψ hp _ _ ?_ _; exact ⟨rfl,hr⟩
  | squeezeChallenge _ _ _ _ ih =>
    simp only [evalSem]
    apply append_obs_eq
    refine ih pub he _ _ ?_ δ ε hd _; exact ⟨rfl,hp⟩
  | readReg _ _ _ _ ih | readPc _ _ _ ih =>
    simp only [evalSem]
    refine ih pub he φ ψ hp _ _ ?_ st
    exact ⟨rfl,hd⟩
  | memLoad _ _ _ _ sp x _ ih =>
    obtain ⟨hl,hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [evalSem, secrecy_noninterference_expr x φ ψ hp _ _ hl]
    split
    · rfl
    · apply append_obs_eq
      refine ih pub he φ ψ hp _ _ ?_ _; exact ⟨rfl,hr⟩
  | memStore _ _ av sp x y _ ih =>
    obtain ⟨hl,hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    obtain ⟨ha,hv⟩ := splitDeltaEnv_pub_eq av _ _ hl
    simp only [evalSem, secrecy_noninterference_expr x φ ψ hp _ _ ha,
      secrecy_noninterference_expr y φ ψ hp _ _ hv, ih pub he φ ψ hp _ _ hr]
  | specCapCheck _ _ sp x _ ih =>
    obtain ⟨hl,hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [evalSem, secrecy_noninterference_expr x φ ψ hp _ _ hl, ih pub he φ ψ hp _ _ hr]
  | parCommit rp sp w pc _ _ ih =>
    obtain ⟨hl,hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    obtain ⟨hw,hpc⟩ := splitDeltaEnv_pub_eq rp _ _ hl
    obtain ⟨_,hk⟩ := Bool.and_eq_true _ _ |>.mp he
    cases pc with
    | none =>
      simp only [evalSem, evalRegWriteBatch_pub_eq φ ψ hp _ _ hw w, ih pub hk φ ψ hp _ _ hr]
    | some x =>
      simp only [evalSem, evalRegWriteBatch_pub_eq φ ψ hp _ _ hw w,
        secrecy_noninterference_expr x φ ψ hp _ _ hpc, ih pub hk φ ψ hp _ _ hr]
  | caseSum _ _ _ _ sp x _ _ il ir =>
    obtain ⟨hl,hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    subst pub
    simp only [Term.isIfcSafe, Bool.and_eq_true] at he
    obtain ⟨⟨⟨hle,_⟩,hy⟩,hn⟩ := he
    cases ifc_le_pub hle
    simp only [evalSem]
    rw [secrecy_noninterference_expr x φ ψ hp _ _ hl]
    apply append_obs_eq
    split
    · refine il rfl hy φ ψ hp _ _ ?_ st
      exact ⟨rfl,hr⟩
    · refine ir rfl hn φ ψ hp _ _ ?_ st
      exact ⟨rfl,hr⟩
  | gammaMux sp x _ _ iy ino =>
    obtain ⟨hl,hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    subst pub
    simp only [Term.isIfcSafe, Bool.and_eq_true] at he
    obtain ⟨⟨⟨hle,_⟩,hy⟩,hn⟩ := he
    cases ifc_le_pub hle
    simp only [evalSem, secrecy_noninterference_expr x φ ψ hp _ _ hl,
      iy rfl hy φ ψ hp _ _ hr, ino rfl hn φ ψ hp _ _ hr]
    rw [secrecy_noninterference_expr x φ ψ hp _ _ hl]
  | thetaLoop _ sp x _ _ ist ik =>
    subst pub
    obtain ⟨hl,hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [Term.isIfcSafe, Bool.and_eq_true] at he
    obtain ⟨⟨_,hs⟩,hk⟩ := he
    simp only [evalSem, secrecy_noninterference_expr x φ ψ hp _ _ hl]
    congr 1
    · funext acc cur
      refine ist rfl hs φ ψ hp _ _ ?_ cur
      exact ⟨rfl,trivial⟩
    · funext v cur
      refine ik rfl hk φ ψ hp _ _ ?_ cur
      exact ⟨rfl,hr⟩
  | @bridgeCut _ _ _ _ _ _ _ _ label _ _ _ _ _ _ _ sp x _ ih =>
    obtain ⟨hl,hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [evalSem]
    refine ih pub he φ ψ hp _ _ ?_ st
    cases label
    all_goals first
      | exact hr
      | rw [secrecy_noninterference_expr x φ ψ hp _ _ hl]; exact ⟨rfl,rfl,hr⟩
  | fillCut _ _ _ _ sp sp' x y _ ih =>
    subst pub
    obtain ⟨hl,hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    obtain ⟨hy,hk⟩ := splitDeltaEnv_pub_eq sp' _ _ hr
    simp only [evalSem, secrecy_noninterference_expr x φ ψ hp _ _ hl,
      secrecy_noninterference_expr y φ ψ hp _ _ hy]
    split
    · refine ih rfl he φ ψ hp _ _ ?_ st
      exact ⟨rfl,rfl,hk⟩
    · rfl

/-- Vary all hidden entries in both contexts at once. Equality includes
the result or trap, complete final machine state, and ordered observations. -/
theorem evalSem_isIfcSafe_pub_noninterference (e : Term S Φ D p q a .pub)
    (he : e.isIfcSafe = true) (φ ψ : PhiEnv Φ) (hp : PhiPubEq φ ψ)
    (δ ε : DeltaEnv D) (hd : DeltaPubEq δ ε) (st : MachineState) :
    evalSem φ δ st e = evalSem ψ ε st e :=
  evalIfc_lockstep e rfl he φ ψ hp δ ε hd st

/-- The checked public execution boundary. Rejection happens before
evaluation. A machine trap after admission remains an observable result. -/
@[expose] def Term.evalPublic? (e : Term S Φ D p q a .pub)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState) :
    Option (StepOutcome a.denote × StepObs) :=
  if e.isIfcSafe && e.exactBindings then some (evalSem φ δ st e) else none

theorem evalPublic?_accepts_iff (e : Term S Φ D p q a .pub)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState) (out) :
    e.evalPublic? φ δ st = some out ↔
      e.isIfcSafe = true ∧ e.exactBindings = true ∧ evalSem φ δ st e = out := by
  simp [Term.evalPublic?, and_assoc]

theorem evalPublic?_noninterference (e : Term S Φ D p q a .pub)
    (φ ψ : PhiEnv Φ) (hp : PhiPubEq φ ψ) (δ ε : DeltaEnv D) (hd : DeltaPubEq δ ε)
    (st : MachineState) :
    e.evalPublic? φ δ st = e.evalPublic? ψ ε st := by
  unfold Term.evalPublic?
  split
  · rename_i accepted
    rw [evalSem_isIfcSafe_pub_noninterference e (Bool.and_eq_true _ _ |>.mp accepted).1
      φ ψ hp δ ε hd st]
  · rfl

/-- On open programs a persistent ticket must be consumed on both paths
of a choice, and neither copy may be smuggled into a shared commit. -/
theorem evalPublic?_exact_paths
    (φ : PhiEnv (Sig := stdAlgSig) [(.coCut .unit .unit,.pub)]) (st : MachineState) :
    let T : Ty stdAlgSig := .coCut .unit .unit
    let x : Expr stdAlgSig [(T,.pub)] [] T .pub := .phiVar (.here rfl) .nil
    let ok : Term stdAlgSig [(T,.pub)] [] 0 0 T .pub := .ret (Nat.le_refl 0) x
    let fresh : Term stdAlgSig [(T,.pub)] [] 0 0 T .pub :=
      .parkCut 0 0 0 .unit none none (Nat.le_refl 0) (.litUnit .nil)
    let choose := fun k : Term stdAlgSig [(T,.pub)] [] 0 0 T .pub =>
      Term.gammaMux .nil (.litBool (sec := .pub) true .nil) ok k
    let freeze : Term stdAlgSig [(T,.pub)] [] 0 0 T .pub :=
      .shiftCommit .localProver 0 .omega ⟨by decide, by decide⟩ .nil x
        (.ret (Nat.le_refl 0) (.readCommitted (.deltaVar (.here rfl rfl .nil))))
    ((choose ok).evalPublic? φ .nil st).isSome = true ∧
    (choose fresh).evalPublic? φ .nil st = none ∧
    freeze.evalPublic? φ .nil st = none :=
  ⟨rfl, rfl, rfl⟩

/-- A hidden result alone cannot justify a public write under a hidden guard. -/
theorem ifc_implicit_register_flow_rejected :
    let Φ : List (Ty stdAlgSig × SecrecyLabel) := [(.bool,.hid)]
    let write (w : BitVec 64) : Term stdAlgSig Φ [] 0 0 .unit .hid :=
      .parCommit .nil .nil (.cons 0 .nil (.litWord w .nil) (.nil .nil))
        none (fun _ => .nil) (.ret (Nat.le_refl 0) (.litUnit .nil))
    let t : Term stdAlgSig Φ [] 0 0 .unit .hid :=
      .gammaMux .nil (.phiVar (sec := .hid) (.here rfl) .nil) (write 0#64) (write 1#64)
    t.isIfcSafe = false := rfl

/-- A positive witness exercises a write and a load with a genuine hidden
parameter. The read-back is public and both accesses consume meter. -/
theorem ifc_store_load_accepted (st : MachineState) (secret : Bool) (word : BitVec 64) :
    let Φ : List (Ty stdAlgSig × SecrecyLabel) := [(.bool,.hid)]
    let t : Term stdAlgSig Φ [] 0 0 (.word 64) .pub :=
      .memStore 0 .b8 .nil .nil (.litAddr 9#64 .nil) (.litWord word .nil)
        (.memLoad 0 .b8 .lin (by decide) .nil (.litAddr 9#64 .nil)
          (.ret (Nat.le_refl 0) (.deltaVar (.here (by decide) rfl .nil))))
    let φ : PhiEnv Φ := .cons secret .nil
    let initial := { st with meter := 2 }
    t.evalPublic? φ .nil initial = some (evalSem φ .nil initial t) ∧
      (match t.evalPublic? φ .nil initial with
      | some (.ok x after, obs) => x = word ∧ after.meter = 0 ∧
          obs.memAccesses = [⟨0,9#64,8,true⟩,⟨0,9#64,8,false⟩]
      | _ => False) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem ifc_hidden_selector_rejected :
    let t : Term stdAlgSig [(.bool,.hid)] [] 0 0 .bool .pub :=
      .gammaMux .nil (.phiVar (sec := .hid) (.here rfl) .nil)
        (.ret (Nat.le_refl 0) (.litBool true .nil)) (.ret (Nat.le_refl 0) (.litBool false .nil))
    t.isIfcSafe = false := rfl

end

/-- **`gs`-Monoidal Interchange (`letNeed_commute_closed`):**
Two independent pure $\downarrow_{\text{need}}$ DAG bindings commute cleanly to identical semantics
and identical observations. -/
theorem letNeed_commute_closed {Sig : AlgSig}
    {Φ : List (Ty Sig × SecrecyLabel)} {pIn pOut : Nat}
    {a b c : Ty Sig} {sec : SecrecyLabel}
    {ga gb : FIPGrade}
    (ha : (ga ≠ .zero ∧ ga ≠ .bot) ∧ tyAllowsGrade a ga = true)
    (hb : (gb ≠ .zero ∧ gb ≠ .bot) ∧ tyAllowsGrade b gb = true)
    (ea : Expr Sig Φ [] a sec) (eb : Expr Sig Φ [] b sec)
    (eaW : Expr Sig Φ [⟨b, .zero, sec⟩] a sec)
    (ebW : Expr Sig Φ [⟨a, .zero, sec⟩] b sec)
    (kSwap : Term Sig Φ [⟨b, gb, sec⟩, ⟨a, ga, sec⟩] pIn pOut c sec)
    (kOrig : Term Sig Φ [⟨a, ga, sec⟩, ⟨b, gb, sec⟩] pIn pOut c sec)
    (φ : PhiEnv Φ) (st : MachineState)
    (hEa : evalExpr φ (.cons (mkEntryVal (ty := b) (sec := sec) .zero (evalExpr φ .nil eb)) .nil) eaW =
           evalExpr φ .nil ea)
    (hEb : evalExpr φ (.cons (mkEntryVal (ty := a) (sec := sec) .zero (evalExpr φ .nil ea)) .nil) ebW =
           evalExpr φ .nil eb)
    (hBodySwap : ∀ va vb,
      evalSem φ (.cons (mkEntryVal gb vb) (.cons (mkEntryVal ga va) .nil)) st kSwap =
      evalSem φ (.cons (mkEntryVal ga va) (.cons (mkEntryVal gb vb) .nil)) st kOrig) :
    let sp0 : SplitCtx (Sig := Sig) [] [] [] := .nil
    let sp1a : SplitCtx (Sig := Sig) [⟨a, .zero, sec⟩] [⟨a, ga, sec⟩] [⟨a, ga, sec⟩] :=
      .cons ha.1.2 (FIPGrade.sub_refl ga) .nil
    let sp1b : SplitCtx (Sig := Sig) [⟨b, .zero, sec⟩] [⟨b, gb, sec⟩] [⟨b, gb, sec⟩] :=
      .cons hb.1.2 (FIPGrade.sub_refl gb) .nil
    evalSem φ .nil st
      (.letNeed ga ha sp0 ea
        (.letNeed gb hb sp1a ebW kSwap)) =
    evalSem φ .nil st
      (.letNeed gb hb sp0 eb
        (.letNeed ga ha sp1b eaW kOrig)) := by
  intro sp0 sp1a sp1b
  have hL1 :
      (splitDeltaEnv sp1a (.cons (mkEntryVal (ty := a) (sec := sec) ga (evalExpr φ .nil ea)) .nil)) =
      (@DeltaEnv.cons Sig ⟨a, .zero, sec⟩ [] (mkEntryVal (ty := a) (sec := sec) .zero (evalExpr φ .nil ea)) .nil,
       @DeltaEnv.cons Sig ⟨a, ga, sec⟩ [] (mkEntryVal (ty := a) (sec := sec) ga (evalExpr φ .nil ea)) .nil) := by cases ga <;> rfl
  have hL2 :
      (splitDeltaEnv sp1b (.cons (mkEntryVal (ty := b) (sec := sec) gb (evalExpr φ .nil eb)) .nil)) =
      (@DeltaEnv.cons Sig ⟨b, .zero, sec⟩ [] (mkEntryVal (ty := b) (sec := sec) .zero (evalExpr φ .nil eb)) .nil,
       @DeltaEnv.cons Sig ⟨b, gb, sec⟩ [] (mkEntryVal (ty := b) (sec := sec) gb (evalExpr φ .nil eb)) .nil) := by cases gb <;> rfl
  dsimp only [evalSem]
  change
    evalSem φ
      (.cons (mkEntryVal gb (evalExpr φ (splitDeltaEnv sp1a (.cons (mkEntryVal ga (evalExpr φ .nil ea)) .nil)).1 ebW))
             (splitDeltaEnv sp1a (.cons (mkEntryVal ga (evalExpr φ .nil ea)) .nil)).2) st kSwap =
    evalSem φ
      (.cons (mkEntryVal ga (evalExpr φ (splitDeltaEnv sp1b (.cons (mkEntryVal gb (evalExpr φ .nil eb)) .nil)).1 eaW))
             (splitDeltaEnv sp1b (.cons (mkEntryVal gb (evalExpr φ .nil eb)) .nil)).2) st kOrig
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
  if Aurora.Core.Umem.guardedExclAt slotPath view == some (.soonSlot slotIdx gen) then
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
3. consumes the `SoonSlot` via `Aurora.Core.Umem.guardedComplementView [hole.slotPath] view`,
   returning `((hole.payload, plug), consumedView)`. -/
@[expose] def fillCoSubUmem {Sig : AlgSig} {posA negB : Ty Sig}
    (view : Aurora.Core.Umem.UmemView)
    (hole : CoSubHole Sig posA negB) (plug : negB.denote) :
    Option ((posA.denote × negB.denote) × Aurora.Core.Umem.UmemView) :=
  if Aurora.Core.Umem.guardedExclAt hole.slotPath view == some (.soonSlot hole.slotIdx hole.gen) &&
     hole.contract.check hole.rights (posA.encodeWords hole.payload) (negB.encodeWords plug) then
    let viewAfter := Aurora.Core.Umem.guardedComplementView [hole.slotPath] view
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
    Aurora.Core.Umem.guardedExclAt hole.slotPath viewAfter = none ∧
    fillCoSubUmem viewAfter hole plug₂ = none := by
  unfold fillCoSubUmem at hFill
  split at hFill
  · injection hFill with hPair
    injection hPair with _ hViewEq
    subst hViewEq
    have hGone :
        Aurora.Core.Umem.guardedExclAt hole.slotPath
          (Aurora.Core.Umem.guardedComplementView [hole.slotPath] view) = none := by
      rw [(Aurora.Core.Umem.guardedExclAt_support _ _ _).2, pathSelected_singleton_self hole.slotPath]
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
        p = 99#64 ∧ q = 99#64 ∧ Aurora.Core.Umem.guardedExclAt [] vAfter = none
      | none => False
    | none => False := by
  simp [parkCoSubUmem, fillCoSubUmem, Aurora.Core.Umem.guardedExclAt, Aurora.Core.Umem.resolveGuardedView, DemandContract.check,
    BranchRights.allowsArm, DemandRel.eval, Ty.encodeWords, natToFixedWords,
    Aurora.Core.Umem.guardedComplementView, Aurora.Core.Umem.hasRootPath]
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
    let nextWord := defaultSponge (tr.spongeWord :: (encodeNatLimbs id ++ [commitWord])) tr.squeezeCursor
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

theorem stdCodec_regime (r : StdRegime) :
    ChallengeCodec.toStdRegime (stdAlgSig.challengeCodec r) = r := by cases r <;> rfl

/-- The first iteration takes the back edge, the second exits. Each step
commits at its own phase and squeezes one word. Extra fuel is an upper bound. -/
@[expose] def thetaPhaseExample (fuel : Nat) :
    Term stdAlgSig [] [] 0 (0 + fuel * 1) (.word 64) .pub :=
  .thetaLoop (phaseStride := 1) (a := .word 64) (b := .word 64) fuel .nil
    (.litWord 0#64 .nil)
    (.shiftCommit .localProver 17 .omega ⟨by decide, by decide⟩
      (.cons (g₁ := .zero) (g₂ := .lin) (by decide) (by decide) .nil)
      (.litUnit (sec := .pub) (.cons (by decide) .nil))
      (.squeezeChallenge .gf2_64 (by decide) ⟨.gf2_64, rfl⟩
        (.gammaMux
          (.cons (g₁ := .zero) (g₂ := .zero) (by decide) (by decide)
            (.cons (g₁ := .lin) (g₂ := .zero) (by decide) (by decide) .nil))
          (.bvUlt (sec := .pub)
            (.cons (g₁ := .zero) (g₂ := .zero) (by decide) (by decide)
              (.cons (g₁ := .lin) (g₂ := .zero) (by decide) (by decide) .nil))
            (.deltaVar (.there (by decide) (.here (by decide) rfl .nil)))
            (.litWord 1#64 (.cons (by decide) (.cons (by decide) .nil))))
          (.ret (Nat.le_refl _) (.inl (.litWord 1#64 (.cons (by decide) (.cons (by decide) .nil)))))
          (.ret (Nat.le_refl _) (.inr (.litWord 42#64 (.cons (by decide) (.cons (by decide) .nil))))))))
    (.ret (Nat.le_refl _) (.deltaVar (.here (by decide) rfl .nil)))

theorem thetaLoop_phaseStride_sound (fuel : Nat) (h : 2 ≤ fuel) (st : MachineState) :
    (costStaticCircuit (thetaPhaseExample fuel)).transcriptSqueezes = fuel ∧
    match (evalSem .nil .nil st (thetaPhaseExample fuel)).1 with
    | .ok res t => res = 42#64 ∧ t.squeezeCursor = st.squeezeCursor + 2 ∧
        t.phaseOffset = st.phaseOffset ∧
        (t.transcript.drop st.transcript.length)[1]? = some (UInt64.ofNat st.phaseOffset) ∧
        (t.transcript.drop st.transcript.length)[5 + ((Ty.unit (Sig := stdAlgSig)).encodeWords ()).length]? =
          some (UInt64.ofNat (st.phaseOffset + 1))
    | .trapped _ _ => False := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k+2 := ⟨fuel-2, by omega⟩
  constructor
  · simp [thetaPhaseExample, costStaticCircuit, costStaticCircuitEnv, thetaMetrics, CircuitMetrics.seq,
      CircuitMetrics.zero]
  · let step := fun (ws : List UInt64) (phase cursor : Nat) =>
      let committed := ws ++ [17, UInt64.ofNat (0 + phase), 0]
      committed ++ [squeezeDomainMarker cursor, st.sponge committed cursor]
    let first := step st.transcript st.phaseOffset st.squeezeCursor
    let second := step first (st.phaseOffset + 1) (st.squeezeCursor + 1)
    have run : (evalSem .nil .nil st (thetaPhaseExample (k + 2))).1 =
        .ok 42#64 { st with transcript := second, squeezeCursor := st.squeezeCursor + 2 } := rfl
    rw [run]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;>
      simp only [second, first, step, Nat.zero_add, List.append_assoc, List.drop_left] <;> rfl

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

abbrev ArenaPhi := List (Ty stdAlgSig × SecrecyLabel)
abbrev ArenaVar (Φ : ArenaPhi) := PhiVar Φ (.word 64) .pub
abbrev ArenaTerm (Φ : ArenaPhi) := Term stdAlgSig Φ [] 0 0 (.word 64) .pub
abbrev ArenaRun := StepOutcome (BitVec 64) × StepObs

/-- Sequence an observation-producing computation. A trap retains the
prefix of observations and the state at the failing access. -/
@[expose] def arenaThen (x : ArenaRun) (k : BitVec 64 → MachineState → ArenaRun) : ArenaRun :=
  match x with
  | (.trapped r st, obs) => (.trapped r st, obs)
  | (.ok w st, obs) =>
    let (y, more) := k w st
    (y, obs.append more)

theorem arenaThen_letPhi {Φ : ArenaPhi} (φ : PhiEnv Φ) (st : MachineState)
    (t : ArenaTerm Φ) (k : ArenaTerm ((.word 64,.pub)::Φ)) :
    evalSem φ .nil st (.letPhi .nil t k) =
      arenaThen (evalSem φ .nil st t) (fun w s => evalSem (.cons (ty := .word 64) (sec := .pub) w φ) .nil s k) := by
  simp only [evalSem, splitDeltaEnv]
  cases evalSem φ .nil st t with
  | mk x o => cases x <;> rfl

/-- One slot carries open code and an independent state transformer. The
environment is an embedding of exactly its free indices into Φ. -/
structure ArenaPlan where
  depth : Nat
  emit : ∀ {Φ : ArenaPhi}, (Fin depth → ArenaVar Φ) → ArenaTerm Φ
  run : (Fin depth → BitVec 64) → MachineState → ArenaRun
  safe : ∀ {Φ : ArenaPhi} (ρ : Fin depth → ArenaVar Φ), (emit ρ).isIfcSafe = true
  correct : ∀ {Φ : ArenaPhi} (ρ : Fin depth → ArenaVar Φ) (φ : PhiEnv Φ) st,
    evalSem φ .nil st (emit ρ) = run (fun i => lookupPhi φ (ρ i)) st

namespace ArenaPlan

@[expose] def literal (w : BitVec 64) : ArenaPlan where
  depth := 0
  emit := fun _ => .ret (Nat.le_refl _) (.litWord w .nil)
  run := fun _ st => (.ok w st, .empty)
  safe := fun _ => rfl
  correct := fun _ _ _ => rfl

@[expose] def reg (r : Nat) : ArenaPlan where
  depth := 0
  emit := fun _ => .readReg r .lin ⟨by decide, by decide⟩
    (.ret (Nat.le_refl _) (.deltaVar (.here (by decide) rfl .nil)))
  run := fun _ st => (.ok (st.regs r) st, .empty)
  safe := fun _ => rfl
  correct := fun _ _ _ => rfl

@[expose] def ref (i : Nat) : ArenaPlan where
  depth := i+1
  emit := fun ρ => .ret (Nat.le_refl _) (.phiVar (ρ ⟨i, Nat.lt_succ_self _⟩) .nil)
  run := fun σ st => (.ok (σ ⟨i, Nat.lt_succ_self _⟩) st, .empty)
  safe := fun _ => rfl
  correct := fun _ _ _ => rfl

@[expose] def lhs {m n : Nat} (i : Fin m) : Fin (max m n) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_max_left _ _)⟩

@[expose] def rhs {m n : Nat} (i : Fin n) : Fin (max m n) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_max_right _ _)⟩

@[expose] def binary (op : BvBinOp) (a b : ArenaPlan) : ArenaPlan where
  depth := max a.depth b.depth
  emit := fun ρ => .letPhi .nil (a.emit (fun i => ρ (lhs i)))
    (.letPhi .nil (b.emit (fun i => .there (ρ (rhs i))))
      (.ret (Nat.le_refl _) (.bvBin op .nil (.phiVar (.there (.here rfl)) .nil)
        (.phiVar (.here rfl) .nil))))
  run := fun σ st =>
    arenaThen (a.run (fun i => σ (lhs i)) st) fun v s =>
    arenaThen (b.run (fun i => σ (rhs i)) s) fun w t =>
      (.ok (evalBvBin op v w) t, .empty)
  safe := by
    intro Φ ρ
    simp only [Term.isIfcSafe, a.safe, b.safe, Bool.and_true]
  correct := by
    intro Φ ρ φ st
    rw [arenaThen_letPhi, a.correct]
    congr 1
    funext v s
    rw [arenaThen_letPhi, b.correct]
    rfl

@[expose] def under {m n : Nat} {α : Type} (x : α)
    (ρ : Fin (max m (n-1)) → α) : Fin n → α
  | ⟨0, _⟩ => x
  | ⟨i+1, h⟩ => ρ (rhs ⟨i, by omega⟩)

@[expose] def letVal (a b : ArenaPlan) : ArenaPlan where
  depth := max a.depth (b.depth - 1)
  emit := fun ρ => .letPhi .nil (a.emit (fun i => ρ (lhs i)))
    (b.emit (under (.here rfl) (fun i => .there (ρ i))))
  run := fun σ st =>
    arenaThen (a.run (fun i => σ (lhs i)) st) fun v s => b.run (under v σ) s
  safe := by
    intro Φ ρ
    simp only [Term.isIfcSafe, a.safe, b.safe, Bool.and_true]
  correct := by
    intro Φ ρ φ st
    rw [arenaThen_letPhi, a.correct]
    congr 1
    funext v s
    rw [b.correct]
    congr 1
    funext i
    obtain ⟨i, hi⟩ := i
    cases i <;> rfl

@[expose] def load (space : Nat) (w : ByteWidth) (a : ArenaPlan) : ArenaPlan where
  depth := a.depth
  emit := fun ρ => .letPhi .nil (a.emit ρ)
    (.memLoad space w .lin ⟨by decide, by decide⟩ .nil (.wordToAddr (.phiVar (.here rfl) .nil))
      (.ret (Nat.le_refl _) (.deltaVar (.here (by decide) rfl .nil))))
  run := fun σ st => arenaThen (a.run σ st) fun addr s =>
    if s.meter == 0 then (.trapped .outOfMeter s, .empty)
    else (.ok (w.maskWord64 (s.mem space addr)) { s with meter := s.meter - 1 },
      { StepObs.empty with memAccesses := [⟨space, addr, w.byteCount, false⟩] })
  safe := by
    intro Φ ρ
    simp only [Term.isIfcSafe, a.safe, Bool.and_true]
  correct := by
    intro Φ ρ φ st
    rw [arenaThen_letPhi, a.correct]
    congr 1

end ArenaPlan

inductive ArenaSlot where
  | wordTy
  | word (p : ArenaPlan)

@[expose] def ArenaSlot.plan : ArenaSlot → Option ArenaPlan
  | .word p => some p
  | .wordTy => none

@[expose] def arenaWidth : Nat → Option ByteWidth
  | 1 => some .b1
  | 2 => some .b2
  | 4 => some .b4
  | 8 => some .b8
  | _ => none

/-- Reference semantics has neither a Term nor a compiler. With de Bruijn
variables, each slot is a function of the values of its free inputs. -/
structure ArenaDen where
  depth : Nat
  run : (Fin depth → BitVec 64) → MachineState → ArenaRun

@[expose] def ArenaPlan.den (x : ArenaPlan) : ArenaDen := ⟨x.depth, x.run⟩

@[expose] def ArenaSlot.den (x : ArenaSlot) : Option ArenaDen := x.plan.map ArenaPlan.den

@[expose] def ArenaDen.bind (a b : ArenaDen) : ArenaDen :=
  ⟨max a.depth (b.depth - 1), fun σ st =>
    arenaThen (a.run (fun i => σ (ArenaPlan.lhs i)) st) fun v t =>
      b.run (ArenaPlan.under v σ) t⟩

@[expose] def ArenaDen.bin (op : BinPrim64) (a b : ArenaDen) : ArenaDen :=
  ⟨max a.depth b.depth, fun σ st =>
    arenaThen (a.run (fun i => σ (ArenaPlan.lhs i)) st) fun u s =>
    arenaThen (b.run (fun i => σ (ArenaPlan.rhs i)) s) fun v t =>
      (.ok (evalBvBin (binPrim64ToBvBinOp op) u v) t, .empty)⟩

@[expose] def ArenaDen.load (space : Nat) (w : ByteWidth) (a : ArenaDen) : ArenaDen :=
  ⟨a.depth, fun σ st => arenaThen (a.run σ st) fun addr s =>
    if s.meter == 0 then (.trapped .outOfMeter s, .empty)
    else (.ok (w.maskWord64 (s.mem space addr)) { s with meter := s.meter - 1 },
      { StepObs.empty with memAccesses := [⟨space, addr, w.byteCount, false⟩] })⟩

/-- Only word-level polarity transports are transparent. In particular,
the modal box and the machine commitment are not word identities. -/
@[expose] def wordTransport : ShiftAdj → Bool
  | .downPos | .upNeg | .downNeed | .upConeed => true
  | _ => false

@[expose] def interpretArenaNode (get : Nat → Option ArenaDen) : ArenaNode24 → Option ArenaDen
  | .bvar i false => some ⟨i+1, fun σ s => (.ok (σ ⟨i,Nat.lt_succ_self i⟩) s, .empty)⟩
  | .opNode (.readReg r) [] 1 false => some ⟨0, fun _ s => (.ok (s.regs r) s, .empty)⟩
  | .opNode (.kernel (.Prim64 (.lit w))) [] 1 false =>
    some ⟨0, fun _ s => (.ok w.toBitVec s, .empty)⟩
  | .opNode (.kernel (.Prim64 (.bin op))) [(0,i),(0,j)] 1 false => do
    return .bin op (← get i) (← get j)
  | .opNode (.kernel (.Shift k)) [(0,i)] 1 false => do
    guard (wordTransport k)
    return .bind (← get i) ⟨1, fun σ s => (.ok (σ 0) s, .empty)⟩
  | .opNode (.memLoad sp n) [(0,i),(1,j)] 1 false => do
    return .bind (.load sp (← arenaWidth n) (← get i)) (← get j)
  | .opNode (.kernel (.Cut .pos)) [(0,i),(0,_),(1,j)] 1 false => do
    return .bind (← get i) (← get j)
  | _ => none

@[expose] def interpretArena (A : HomoiconicArena) : Nat → Array (Option ArenaDen)
  | 0 => #[]
  | n+1 =>
    let acc := interpretArena A n
    acc.push (A.nodes[n]?.bind (interpretArenaNode (fun i => acc[i]?.join)))

@[expose] def arenaChild (acc : Array ArenaSlot) (i : Nat) := acc[i]?.bind ArenaSlot.plan

/-- Public word fragment. A pure shift preserves the represented word.
Commitments have separate machine operators. Reject secret nodes, unsupported
weights, incorrect valences, forward edges and non-word cut annotations. -/
@[expose] def elaborateNodeStep (acc : Array ArenaSlot) (node : ArenaNode24) : Option ArenaSlot := do
  let child := arenaChild acc
  match node with
  | .bvar i false => return .word (.ref i)
  | .opNode (.kernel (.Data 3 0)) [] 1 false => return .wordTy
  | .opNode (.kernel (.Prim64 (.lit w))) [] 1 false => return .word (.literal w.toBitVec)
  | .opNode (.readReg r) [] 1 false => return .word (.reg r)
  | .opNode (.kernel (.Prim64 (.bin op))) [(0,i),(0,j)] 1 false =>
    return .word (.binary (binPrim64ToBvBinOp op) (← child i) (← child j))
  | .opNode (.kernel (.Shift k)) [(0,i)] 1 false =>
    guard (wordTransport k)
    return .word (.letVal (← child i) (.ref 0))
  | .opNode (.memLoad space w) [(0,i),(1,j)] 1 false =>
    return .word (.letVal (.load space (← arenaWidth w) (← child i)) (← child j))
  | .opNode (.kernel (.Cut .pos)) [(0,i),(0,t),(1,j)] 1 false =>
    let some .wordTy := acc[t]? | none
    return .word (.letVal (← child i) (← child j))
  | _ => none

@[expose] def checkHomoiconicArenaLoop (A : HomoiconicArena) : Nat → Option (Array ArenaSlot)
  | 0 => some #[]
  | n+1 => do
    let acc ← checkHomoiconicArenaLoop A n
    return acc.push (← elaborateNodeStep acc (← A.nodes[n]?))

private theorem arenaChild_den (acc : Array ArenaSlot) (i : Nat) :
    (acc.map ArenaSlot.den)[i]?.join = (arenaChild acc i).map ArenaPlan.den := by
  rw [Array.getElem?_map]
  unfold arenaChild
  cases acc[i]? <;> rfl

theorem elaborateNodeStep_sound (acc : Array ArenaSlot) (node : ArenaNode24)
    (slot : ArenaSlot) (h : elaborateNodeStep acc node = some slot) :
    interpretArenaNode (fun i => (acc.map ArenaSlot.den)[i]?.join) node = slot.den := by
  simp only [arenaChild_den]
  unfold elaborateNodeStep at h
  dsimp only at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · rename_i op i j
    cases hx : arenaChild acc i with
    | none => simp [hx, Bind.bind, Option.bind] at h
    | some x =>
      cases hy : arenaChild acc j with
      | none => simp [hx, hy, Bind.bind, Option.bind] at h
      | some y =>
        simp [hx, hy, Bind.bind, Pure.pure, Option.bind] at h
        subst h
        simp [interpretArenaNode, hx, hy, Bind.bind, Pure.pure, Option.bind]
        rfl
  · rename_i k i
    cases g : wordTransport k
    · simp [g, guard, Bind.bind, Option.bind, Alternative.failure] at h
    · cases hx : arenaChild acc i with
      | none => simp [g, hx, guard, Bind.bind, Pure.pure, Option.bind] at h
      | some x =>
        simp [g, hx, guard, Bind.bind, Pure.pure, Option.bind] at h
        subst h
        simp [interpretArenaNode, g, hx, guard, Bind.bind, Pure.pure, Option.bind]
        rfl
  · rename_i space w i j
    cases hw : arenaWidth w with
    | none => simp [hw, Bind.bind, Option.bind] at h
    | some bw =>
      cases hx : arenaChild acc i with
      | none => simp [hw, hx, Bind.bind, Option.bind] at h
      | some x =>
        cases hy : arenaChild acc j with
        | none => simp [hw, hx, hy, Bind.bind, Option.bind] at h
        | some y =>
          simp [hw, hx, hy, Bind.bind, Pure.pure, Option.bind] at h
          subst h
          simp [interpretArenaNode, hw, hx, hy, Bind.bind, Pure.pure, Option.bind]
          rfl
  · rename_i i t j
    split at h
    · cases hx : arenaChild acc i with
      | none => simp [hx, Bind.bind, Option.bind] at h
      | some x =>
        cases hy : arenaChild acc j with
        | none => simp [hx, hy, Bind.bind, Option.bind] at h
        | some y =>
          simp [hx, hy, Bind.bind, Pure.pure, Option.bind] at h
          subst h
          simp [interpretArenaNode, hx, hy, Bind.bind, Pure.pure, Option.bind]
          rfl
    · cases h
  · cases h

theorem checkHomoiconicArenaLoop_sound (A : HomoiconicArena) (n : Nat) {acc}
    (h : checkHomoiconicArenaLoop A n = some acc) :
    interpretArena A n = acc.map ArenaSlot.den := by
  induction n generalizing acc with
  | zero =>
    injection h with hEq
    subst hEq
    simp [interpretArena]
  | succ n ih =>
    unfold checkHomoiconicArenaLoop at h
    cases hx : checkHomoiconicArenaLoop A n with
    | none => simp [hx, Bind.bind, Option.bind] at h
    | some xs =>
      cases hn : A.nodes[n]? with
      | none => simp [hx, hn, Bind.bind, Option.bind] at h
      | some node =>
        cases hs : elaborateNodeStep xs node with
        | none => simp [hx, hn, hs, Bind.bind, Option.bind] at h
        | some slot =>
          simp [hx, hn, hs, Bind.bind, Pure.pure, Option.bind] at h
          subst h
          rw [interpretArena, ih hx, hn, Array.map_push]
          exact congrArg (Array.push (xs.map ArenaSlot.den)) (elaborateNodeStep_sound xs node slot hs)

/-- Interior slots can be open. Require a closed word at the root. -/
@[expose] def checkHomoiconicArena (A : HomoiconicArena) : Option (Array ArenaSlot) := do
  let acc ← checkHomoiconicArenaLoop A A.nodes.size
  let some (.word p) := acc.back? | none
  if p.depth == 0 then some acc else none

@[expose] def closedArenaSlot (acc : Array ArenaSlot) (h : CamHandle) :
    Option (ArenaWordTerm × (MachineState → ArenaRun)) := do
  let some (.word p) := acc[h.toNat]? | none
  if z : p.depth = 0 then
    have noIndex (i : Fin p.depth) : False :=
      Nat.not_lt_zero i.val (Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq z))
    return (p.emit (fun i => False.elim (noIndex i)), p.run (fun i => False.elim (noIndex i)))
  else none

@[expose] def evalArenaState (st : MachineState) (A : HomoiconicArena) (h : CamHandle) :
    Option ArenaRun := do
  let (_, run) ← closedArenaSlot (← checkHomoiconicArena A) h
  return run st

@[expose] def evalHomoiconicArena (st : MachineState) (A : HomoiconicArena) (h : CamHandle) :
    Option (BitVec 64) := do
  let some (.ok v _, _) := evalArenaState st A h | none
  return v

theorem checkHomoiconicArena_den {A : HomoiconicArena} {acc : Array ArenaSlot}
    (hc : checkHomoiconicArena A = some acc) :
    interpretArena A A.nodes.size = acc.map ArenaSlot.den := by
  unfold checkHomoiconicArena at hc
  cases e : checkHomoiconicArenaLoop A A.nodes.size with
  | none => simp [e, Bind.bind, Option.bind] at hc
  | some xs =>
    simp only [e, Bind.bind, Option.bind] at hc
    split at hc
    · split at hc <;> cases hc
      exact checkHomoiconicArenaLoop_sound _ _ e
    · cases hc

theorem checkHomoiconicArena_sound (st : MachineState) {A : HomoiconicArena} {acc h t run}
    (hc : checkHomoiconicArena A = some acc) (hs : closedArenaSlot acc h = some (t, run)) :
    evalSem .nil .nil st t = run st ∧ evalArenaState st A h = some (run st) ∧
      (interpretArena A A.nodes.size)[h.toNat]?.join =
        some ⟨0, fun _ => run⟩ := by
  rw [checkHomoiconicArena_den hc, arenaChild_den]
  refine ⟨?_, by simp [evalArenaState, hc, hs], ?_⟩
  all_goals
    unfold closedArenaSlot at hs
    cases e : acc[h.toNat]? with
    | none => rw [e] at hs; cases hs
    | some slot =>
      rw [e] at hs
      cases slot with
      | wordTy => cases hs
      | word p =>
        cases p with
        | mk n emit run' _ correct =>
          cases n with
          | succ => cases hs
          | zero =>
            cases hs
            first
            | (rw [correct]; congr 1; funext i; exact Fin.elim0 i)
            | (rw [arenaChild, e]; simp only [Option.bind_some, ArenaSlot.plan,
                Option.map_some, ArenaPlan.den, Option.some.injEq]
               congr 1; funext ρ; congr 1; funext i; exact Fin.elim0 i)

/-- Every word slot returned by the arena checker is safe at every
well-scoped embedding, even before the root is specialized to a closed term. -/
theorem checkHomoiconicArena_isIfcSafe {A : HomoiconicArena}
    {acc : Array ArenaSlot} {i : Nat} {p : ArenaPlan}
    (hc : checkHomoiconicArena A = some acc) (hs : acc[i]? = some (.word p))
    {Φ : ArenaPhi} (ρ : Fin p.depth → ArenaVar Φ) :
    (p.emit ρ).isIfcSafe = true ∧
      (interpretArena A A.nodes.size)[i]?.join = some p.den := by
  refine ⟨p.safe ρ, ?_⟩
  rw [checkHomoiconicArena_den hc, Array.getElem?_map, hs]
  rfl

theorem closedArenaSlot_isIfcSafe {acc : Array ArenaSlot} {h t run}
    (hs : closedArenaSlot acc h = some (t,run)) : t.isIfcSafe = true := by
  unfold closedArenaSlot at hs
  split at hs
  · rename_i p _
    split at hs
    · cases hs
      exact p.safe _
    · cases hs
  · cases hs

/-- Serialized arenas cross a stricter boundary than uncached local node
arrays. Validate scopes, uniqueness, summaries and digests before projecting
a slot. Run the actual checked term so the result includes traps and traces. -/
@[expose] def evalPublicArena? (st : MachineState) (A : HomoiconicArena) (h : CamHandle) :
    Option ArenaRun :=
  if A.checkHomoiconicArenaValid then
    match checkHomoiconicArena A with
    | none => none
    | some acc =>
      match closedArenaSlot acc h with
      | none => none
      | some (t, _) => t.evalPublic? .nil .nil st
  else none

/-! ## Public execution without expanding pure subgraphs

Keep the ordinary elaborator for every slot. Alongside its plan, cache
a word only when the plan is closed, consumes no exact inputs, emits no
observations and leaves the state unchanged. Registers are read at the
initial state. Loads, traps and open terms retain the original evaluator. -/
namespace WordPlan

private structure PureWord (st : MachineState) (p : ArenaPlan) (w : BitVec 64) : Prop where
  closed : p.depth = 0
  exactUse : ∀ {Φ : ArenaPhi} (ρ : Fin p.depth → ArenaVar Φ), (p.emit ρ).exactBinders = true
  run : ∀ ρ, p.run ρ st = (.ok w st, .empty)

private theorem bin {st : MachineState} {a b : ArenaPlan} {u v : BitVec 64}
    (op : BvBinOp) (x : PureWord st a u) (y : PureWord st b v) :
    PureWord st (.binary op a b) (evalBvBin op u v) where
  closed := by simp only [ArenaPlan.binary, x.closed, y.closed, Nat.max_self]
  exactUse := by
    intro Φ ρ
    simp only [ArenaPlan.binary, Term.exactBinders, x.exactUse, y.exactUse]
    rfl
  run := by
    intro ρ
    simp only [ArenaPlan.binary, x.run, arenaThen, y.run]
    rfl

private def At (st : MachineState) (slots : Array ArenaSlot) (i : Nat) (v : BitVec 64) : Prop :=
  ∃ p, slots[i]? = some (.word p) ∧ PureWord st p v

/-- A pure word slot pushed onto the slots is found at its own index. -/
private theorem At.last {st : MachineState} {slots : Array ArenaSlot} {p : ArenaPlan}
    {v : BitVec 64} (hp : PureWord st p v) : At st (slots.push (.word p)) slots.size v :=
  ⟨p, by simp, hp⟩

private structure Rows (st : MachineState) where
  slots : Array ArenaSlot
  values : Array (Option (BitVec 64))
  size : values.size = slots.size
  sound : ∀ i v, values[i]?.join = some v → At st slots i v

private def step (st : MachineState) (vs : Array (Option (BitVec 64))) :
    ArenaNode24 → Option (BitVec 64)
  | .opNode (.kernel (.Prim64 (.lit w))) [] 1 false => some w.toBitVec
  | .opNode (.readReg r) [] 1 false => some (st.regs r)
  | .opNode (.kernel (.Prim64 (.bin op))) [(0,i),(0,j)] 1 false => do
    return evalBvBin (binPrim64ToBvBinOp op) (← vs[i]?.join) (← vs[j]?.join)
  | _ => none

private theorem soundStep {st : MachineState} (r : Rows st) (n : ArenaNode24)
    (s : ArenaSlot) (hs : elaborateNodeStep r.slots n = some s) (w : BitVec 64)
    (hw : step st r.values n = some w) : ∃ p, s = .word p ∧ PureWord st p w := by
  unfold step at hw
  split at hw
  · cases hw; cases hs; exact ⟨_,rfl,rfl,fun _ => rfl,fun _ => rfl⟩
  · cases hw; cases hs; exact ⟨_,rfl,rfl,fun _ => rfl,fun _ => rfl⟩
  · rename_i op i j
    simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at hw
    obtain ⟨u,hu,v,hv,rfl⟩ := hw
    obtain ⟨a,ha,x⟩ := r.sound i u hu
    obtain ⟨b,hb,y⟩ := r.sound j v hv
    simp only [elaborateNodeStep, arenaChild, ha, hb, Bind.bind, Option.bind_some,
      ArenaSlot.plan, Pure.pure, Option.some.injEq] at hs
    exact ⟨_,hs.symm,bin _ x y⟩
  · cases hw

private def push {st : MachineState} (r : Rows st) (n : ArenaNode24) (s : ArenaSlot)
    (hs : elaborateNodeStep r.slots n = some s) : Rows st where
  slots := r.slots.push s
  values := r.values.push (step st r.values n)
  size := by simp only [Array.size_push, r.size]
  sound := by
    intro i v h
    rw [Array.getElem?_push, r.size] at h
    split at h
    · next eq =>
        subst eq
        obtain ⟨p,rfl,hp⟩ := soundStep r n s hs v h
        exact At.last hp
    · next ne =>
        obtain ⟨p,hp,pure⟩ := r.sound i v h
        exact ⟨p, by rw [Array.getElem?_push, ite_eq_right ne]; exact hp, pure⟩

private def loop (st : MachineState) (A : HomoiconicArena) :
    (n : Nat) → Option {r : Rows st // checkHomoiconicArenaLoop A n = some r.slots}
  | 0 => some ⟨⟨#[],#[],rfl,by simp⟩,rfl⟩
  | i+1 => do
    let ⟨r,h⟩ ← loop st A i
    match hn : A.nodes[i]? with
    | none => none
    | some nd =>
      match hs : elaborateNodeStep r.slots nd with
      | none => none
      | some s =>
        return ⟨push r nd s hs, by
          rw [checkHomoiconicArenaLoop, h]
          simp only [Bind.bind, Option.bind_some, hn, hs]
          rfl⟩

private theorem project {st : MachineState} {A : HomoiconicArena} {h : CamHandle}
    {slots : Array ArenaSlot} {v : BitVec 64}
    (ok : checkHomoiconicArena A = some slots) (hit : At st slots h.toNat v) :
    evalArenaState st A h = some (.ok v st, .empty) ∧
      (A.checkHomoiconicArenaValid = true → evalPublicArena? st A h = some (.ok v st, .empty)) := by
  obtain ⟨p,hp,pure⟩ := hit
  have empty (i : Fin p.depth) : False := Nat.not_lt_zero i.val (pure.closed ▸ i.isLt)
  let ρ : Fin p.depth → ArenaVar [] := fun i => (empty i).elim
  let σ : Fin p.depth → BitVec 64 := fun i => (empty i).elim
  have slot : closedArenaSlot slots h = some (p.emit ρ, p.run σ) := by
    rw [closedArenaSlot, hp]
    simp only [dite_eq_left pure.closed]
    rfl
  have spec := checkHomoiconicArena_sound st ok slot
  refine ⟨spec.2.1.trans (congrArg some (pure.run σ)), fun valid => ?_⟩
  rw [evalPublicArena?, ite_eq_left valid]
  simp only [ok, slot]
  exact (evalPublic?_accepts_iff _ _ _ _ _).mpr
    ⟨p.safe ρ, pure.exactUse ρ, spec.1.trans (pure.run σ)⟩

private def cached (st : MachineState) (A : HomoiconicArena) (h : CamHandle) :
    Option {v : BitVec 64 // evalArenaState st A h = some (.ok v st, .empty) ∧
      (A.checkHomoiconicArenaValid = true → evalPublicArena? st A h = some (.ok v st, .empty))} := do
  let ⟨r,hr⟩ ← loop st A A.nodes.size
  match e : r.slots.back? with
  | some (.word p) =>
    if closed : p.depth == 0 then
      match hit : r.values[h.toNat]?.join with
      | some v =>
        have ok : checkHomoiconicArena A = some r.slots := by
          rw [checkHomoiconicArena,hr]
          simp only [Bind.bind, Option.bind_some, e, ite_eq_left closed]
        return ⟨v,project ok (r.sound _ _ hit)⟩
      | none => none
    else none
  | _ => none

end WordPlan

def evalArenaStateFast (st : MachineState) (A : HomoiconicArena) (h : CamHandle) :
    Option ArenaRun :=
  match WordPlan.cached st A h with
  | some v => some (.ok v.val st, .empty)
  | none => evalArenaState st A h

def evalPublicArenaFast (st : MachineState) (A : HomoiconicArena) (h : CamHandle) :
    Option ArenaRun :=
  if A.checkHomoiconicArenaValid then
    match WordPlan.cached st A h with
    | some v => some (.ok v.val st, .empty)
    | none => evalPublicArena? st A h
  else none

@[csimp] theorem evalArenaState_csimp : @evalArenaState = @evalArenaStateFast := by
  funext st A h
  unfold evalArenaStateFast
  split
  · rename_i v _; exact v.property.1
  · rfl

@[csimp] theorem evalPublicArena_csimp : @evalPublicArena? = @evalPublicArenaFast := by
  funext st A h
  unfold evalPublicArenaFast
  split
  · rename_i valid
    split
    · rename_i v _; exact v.property.2 valid
    · rfl
  · rename_i bad; rw [evalPublicArena?, ite_eq_right bad]

theorem evalPublicArena?_sound {st A h out}
    (ok : evalPublicArena? st A h = some out) :
    A.Valid ∧ evalArenaState st A h = some out ∧
      ∃ t : ArenaWordTerm, t.isIfcSafe = true ∧ t.exactBindings = true ∧
        evalSem .nil .nil st t = out := by
  unfold evalPublicArena? at ok
  split at ok
  · rename_i hv
    split at ok
    · cases ok
    · rename_i acc hc
      split at ok
      · cases ok
      · rename_i t run hs
        obtain ⟨safe,exactUse,eq⟩ := (evalPublic?_accepts_iff _ _ _ _ _).mp ok
        obtain ⟨he,hr,_⟩ := checkHomoiconicArena_sound st hc hs
        exact ⟨A.checkHomoiconicArenaValid_iff.mp hv,
          hr.trans (congrArg some (he.symm.trans eq)),t,safe,exactUse,eq⟩
  · cases ok

/-- The real interner supplies both caches. Dropping just the digest
rejects the same read, before the machine state is inspected. -/
theorem evalPublicArena?_register (st : MachineState) (r : Nat) :
    let a := HomoiconicArena.empty.internNode24 (.opNode (.readReg r) [])
    evalPublicArena? st a.1 a.2 = some (.ok (st.regs r) st, .empty) ∧
      evalPublicArena? st { a.1 with digests := #[] } a.2 = none := by
  intro a
  have hv : a.1.Valid :=
    (HomoiconicArena.internNode24_spec .empty HomoiconicArena.empty_valid
      (.opNode (.readReg r) []) ⟨rfl,by simp⟩ (by decide)).1
  constructor
  · rw [evalPublicArena?, a.1.checkHomoiconicArenaValid_iff.mpr hv]
    rfl
  · rfl

theorem checkHomoiconicArena_concrete_witness (st : MachineState) :
    let a : HomoiconicArena := ⟨#[
      .opNode (.kernel (.Prim64 (.lit 10))) [],
      .opNode (.kernel (.Prim64 (.lit 32))) [],
      .opNode (.kernel (.Prim64 (.bin .add))) [(0,0),(0,1)]], #[], #[], ∅⟩
    evalHomoiconicArena st a (CamHandle.ofNat 2) = some 42#64 ∧
      (checkHomoiconicArena a).isSome = true := ⟨rfl, rfl⟩

theorem arena_register_add (st : MachineState) :
    let a : HomoiconicArena := ⟨#[
      .opNode (.readReg 2) [], .opNode (.kernel (.Prim64 (.lit 1))) [],
      .opNode (.kernel (.Prim64 (.bin .add))) [(0,0),(0,1)]], #[], #[], ∅⟩
    evalHomoiconicArena st a (CamHandle.ofNat 2) = some (st.regs 2 + 1#64) := rfl

theorem arena_rejects_weight :
    elaborateNodeStep #[] (.opNode (.readReg 0) [] 2 false) = none := rfl

/-- Load into a binder, use that binder in an addition, then make the
result the input of a second effect. The zero-meter case traps on the
first access. The one-meter case retains the first observation. -/
@[expose] def arenaTwoLoads : HomoiconicArena :=
  ⟨#[.opNode (.readReg 4) [], .bvar 0, .opNode (.kernel (.Prim64 (.lit 1))) [],
      .opNode (.kernel (.Prim64 (.bin .add))) [(0,1),(0,2)],
      .opNode (.memLoad 2 8) [(0,0),(1,3)], .opNode (.memLoad 3 8) [(0,4),(1,1)]],
    #[], #[], ∅⟩

theorem arena_load_observations (st : MachineState) :
    evalArenaState { st with meter := 0 } arenaTwoLoads (CamHandle.ofNat 5) =
      some (.trapped .outOfMeter { st with meter := 0 }, .empty) ∧
    evalArenaState { st with meter := 1 } arenaTwoLoads (CamHandle.ofNat 5) =
      some (.trapped .outOfMeter { st with meter := 0 },
        { StepObs.empty with memAccesses := [⟨2,st.regs 4,8,false⟩] }) ∧
    evalHomoiconicArena { st with meter := 2 } arenaTwoLoads (CamHandle.ofNat 5) =
      some (st.mem 3 (st.mem 2 (st.regs 4) + 1#64)) := ⟨rfl,rfl,rfl⟩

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

@[expose] def isVariableD : ProdD → Bool
  | .var _ => true
  | _ => false

@[expose] def isCovariableD : ConsD → Bool
  | .covar _ => true
  | _ => false

/-- Figure 19. Delay an unforced cut. Only a terminal observation can discard a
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
    | .mu c, e =>
      if s = .coneed then
        if heapDemandD (.output 0) c then
          if isCovariableD e then none else some (substCovarCmdD 0 e c)
        else match c with
          | .done n => some (.done n)
          | _ => (stepCmdD c).map fun c' => .cut (.mu c') A s e
      else some (substCovarCmdD 0 e c)
    | v, .muTilde d =>
      if s = .need then
        if heapDemandD (.input 0) d then
          if isVariableD v then none else some (substVarCmdD 0 v d)
        else match d with
          | .done n => some (.done n)
          | _ => (stepCmdD d).map fun d' => .cut v A s (.muTilde d')
      else some (substVarCmdD 0 v d)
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
    · have hf : isForcingObs e = true := by
        cases e <;> first | rfl | (rename_i hn; exact False.elim (hn _ rfl))
      have hd := hv.mu_inv
      split at hStep
      · split at hStep
        · split at hStep <;> cases hStep
          exact substCovarCmdD_preserves_typing (he.force hf) hd
        · split at hStep
          · cases hStep; exact .done
          · obtain ⟨d, hs, rfl⟩ := Option.map_eq_some_iff.mp hStep
            exact .cut hk (.actR (stepCmdD_preserves_typing hd hs)) he
      · cases hStep; exact substCovarCmdD_preserves_typing (he.force hf) hd
    · have hf : isSubstVal v = true := by
        cases v <;> first | rfl | (rename_i hn; exact False.elim (hn _ rfl))
      have hd := he.muTilde_inv
      split at hStep
      · split at hStep
        · split at hStep <;> cases hStep
          exact substVarCmdD_preserves_typing (hv.force hf) hd
        · split at hStep
          · cases hStep; exact .done
          · obtain ⟨d, hs, rfl⟩ := Option.map_eq_some_iff.mp hStep
            exact .cut hk hv (.actL (stepCmdD_preserves_typing hd hs))
      · cases hStep; exact substVarCmdD_preserves_typing (hv.force hf) hd
    · exact betaD_typed hv he hStep
termination_by sizeOf c
decreasing_by
  all_goals subst_vars; simp_all only [CmdD.cut.sizeOf_spec, ConsD.muTilde.sizeOf_spec, ProdD.mu.sizeOf_spec]; omega

theorem need_heap_compatibility :
    let A := SysDTy.liftPos .need .unitPos
    stepCmdD (.cut (.liftVal .unitVal) A .need
      (.muTilde (.cut .unitVal .unitPos .pos (.lamUnit (.done 7))))) =
      some (.cut (.liftVal .unitVal) A .need (.muTilde (.done 7))) ∧
    stepCmdD (.cut (.var 0) A .need (.muTilde (.cut (.var 0) A .need (.covar 0)))) = none :=
  ⟨rfl, rfl⟩

/-- The path used by BR and BL implies the executable demand test on the
same command. Kinding of the cut rules out a positive activation at a need
site and a negative activation at a coneed site. -/
theorem DPath.sound {Γ Δ t c} (h : DPath Γ Δ t c) (hc : SysDCmdTyped Γ Δ c) :
    heapDemandD t c = true := by
  cases c with
  | done => cases h
  | cut v A s e =>
    have ⟨hk,hv,he⟩ := hc.invert
    cases h with
    | input ht =>
      cases ht with
      | posL p => rw [hk.kind_eq] at p; cases p
      | needL _ b d =>
        simp only [heapDemandD, DTarget.atVar, decide_true, DPath.sound d b,
          Bool.and_true, Bool.true_or]
      | _ => simp only [heapDemandD, DTarget.atVar, decide_true]
    | output ht =>
      cases ht with
      | negR p => rw [hk.kind_eq] at p; cases p
      | coneedR _ b d =>
        simp only [heapDemandD, DTarget.atCovar, decide_true, DPath.sound d b,
          Bool.and_true, Bool.true_or]
      | _ => simp only [heapDemandD, DTarget.atCovar, decide_true]
    | left d => simp only [heapDemandD, DPath.sound d he.muTilde_inv, Bool.or_true]
    | right d => simp only [heapDemandD, DPath.sound d hv.mu_inv, Bool.or_true]
termination_by sizeOf c
decreasing_by
  all_goals subst_vars; simp_all only [CmdD.cut.sizeOf_spec, ConsD.muTilde.sizeOf_spec, ProdD.mu.sizeOf_spec]; omega

theorem SysDProdTyped.stoup {Γ Δ v A s} (h : SysDProdTyped Γ Δ true v A)
    (k : SysDTyKinded A s) : isStoupValue s v = true := by
  cases h with
  | negR p => rw [← k.kind_eq, p]; rfl
  | coneedR p hc d => rw [← k.kind_eq, p]; exact d.sound hc
  | _ => cases s <;> rfl

theorem SysDConsTyped.stoup {Γ Δ e A s} (h : SysDConsTyped Γ Δ true e A)
    (k : SysDTyKinded A s) : isStoupCovalue s e = true := by
  cases h with
  | posL p => rw [← k.kind_eq, p]; rfl
  | needL p hc d => rw [← k.kind_eq, p]; exact d.sound hc
  | _ => cases s <;> rfl

theorem sysD_reject_bad_tensor : ¬ SysDTyKinded (.tensor .botNeg .unitPos) .pos := by
  intro h; cases h with | tensor bad _ => cases bad

theorem downShift_open_beta :
    let c := CmdD.cut (.downVal .unitVal) (.downShift .pos .unitPos) .pos
      (.lamDown (.cut (.var 0) .unitPos .pos (.lamUnit (.done 9))))
    SysDCmdTyped [] [] c ∧ stepCmdD c = some (.cut .unitVal .unitPos .pos (.lamUnit (.done 9))) :=
  ⟨.cut (.downShift .unitPos) (.downR .unitR)
    (.downL (.cut .unitPos (.varR rfl) (.unitL .done))), rfl⟩

theorem sysD_cross_zone_capture :
    substVarProdD 0 (.subVal (.covar 0))
      (.mu (.cut (.var 0) (.subPos .botNeg) .pos (.covar 0))) =
      .mu (.cut (.subVal (.covar 1)) (.subPos .botNeg) .pos (.covar 0)) ∧
    substCovarConsD 0 (.notObs (.var 0))
      (.muTilde (.cut (.var 0) (.notNeg .unitPos) .neg (.covar 0))) =
      .muTilde (.cut (.var 0) (.notNeg .unitPos) .neg (.notObs (.var 1))) := ⟨rfl,rfl⟩

/- Figure 24. Oriented fragment for the shift and De Morgan round trips.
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
  | etaUp {A b c} :
      SysDBetaEta b (substCmdD (.testWith (.upObs (.covar 0))) c) →
      SysDBetaEta (.cut (.lamUp b) (.upShift .neg A) .neg (.covar 0)) c
  /-- ηp at an arbitrary discipline. Only the covariable itself is used
  as the continuation, since a general consumer may fail the stoup test. -/
  | etaLiftPos {A s b} :
      SysDBetaEta b (.cut (.liftVal (.var 0)) (.liftPos s A) s (.covar 0)) →
      SysDBetaEta (.cut (.var 0) (.liftPos s A) s (.lamLiftPos b))
        (.cut (.var 0) (.liftPos s A) s (.covar 0))
  /-- Dual ηq at a lifted negative type, with a variable producer. -/
  | etaLiftNeg {A s b} :
      SysDBetaEta b (.cut (.var 0) (.liftNeg s A) s (.liftObs (.covar 0))) →
      SysDBetaEta (.cut (.lamLift b) (.liftNeg s A) s (.covar 0))
        (.cut (.var 0) (.liftNeg s A) s (.covar 0))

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

/- Figure 24 and Theorem 10.3. The identity shifts live at + and −.
Transport them through the corresponding data and codata lifts. In each
round trip the first β step must pass the mixed heap demand test. -/

/-- Need-lifted ↓₊A ≈ A. Each map forces its input before repacking. -/
@[expose] def need_lift_downShift_iso (A : SysDTy) (ha : SysDTyKinded A .pos) :
    SysDTyIso (.liftPos .need (.downShift .pos A)) (.liftPos .need A) where
  discipline := .need
  source := .liftPos (.downShift ha)
  target := .liftPos ha
  forward := .cut (.var 0) (.liftPos .need (.downShift .pos A)) .need
    (.lamLiftPos (.cut (.var 0) (.downShift .pos A) .pos
      (.lamDown (.cut (.liftVal (.var 0)) (.liftPos .need A) .need (.covar 0)))))
  backward := .cut (.var 0) (.liftPos .need A) .need
    (.lamLiftPos (.cut (.liftVal (.downVal (.var 0)))
      (.liftPos .need (.downShift .pos A)) .need (.covar 0)))
  toTyped := .cut (.liftPos (.downShift ha)) (.varR rfl) (.liftPosL
    (.cut (.downShift ha) (.varR rfl) (.downL
      (.cut (.liftPos ha) (.liftPosR (.varR rfl)) (.covarL rfl)))))
  fromTyped := .cut (.liftPos ha) (.varR rfl) (.liftPosL
    (.cut (.liftPos (.downShift ha)) (.liftPosR (.downR (.varR rfl))) (.covarL rfl)))
  leftInv := by
    refine .beta rfl ?_
    apply SysDBetaEta.etaLiftPos (s := .need) (A := .downShift .pos A)
    apply SysDBetaEta.etaDown (A := A)
    exact .beta rfl (.beta rfl .refl)
  rightInv := by
    refine .beta rfl ?_
    apply SysDBetaEta.etaLiftPos (s := .need) (A := A)
    exact .beta rfl (.beta rfl (.beta rfl .refl))

/-- Coneed-lifted ↑₋A ≈ A. The two maps transpose the observation. -/
@[expose] def coneed_lift_upShift_iso (A : SysDTy) (ha : SysDTyKinded A .neg) :
    SysDTyIso (.liftNeg .coneed (.upShift .neg A)) (.liftNeg .coneed A) where
  discipline := .coneed
  source := .liftNeg (.upShift ha)
  target := .liftNeg ha
  forward := .cut (.lamLift (.cut (.var 0) (.liftNeg .coneed (.upShift .neg A))
    .coneed (.liftObs (.upObs (.covar 0))))) (.liftNeg .coneed A) .coneed (.covar 0)
  backward := .cut (.lamLift (.cut (.lamUp (.cut (.var 0) (.liftNeg .coneed A)
    .coneed (.liftObs (.covar 0)))) (.upShift .neg A) .neg (.covar 0)))
    (.liftNeg .coneed (.upShift .neg A)) .coneed (.covar 0)
  toTyped := .cut (.liftNeg ha) (.liftNegR
    (.cut (.liftNeg (.upShift ha)) (.varR rfl) (.liftNegL (.upL (.covarL rfl))))) (.covarL rfl)
  fromTyped := .cut (.liftNeg (.upShift ha)) (.liftNegR
    (.cut (.upShift ha) (.upR
      (.cut (.liftNeg ha) (.varR rfl) (.liftNegL (.covarL rfl)))) (.covarL rfl))) (.covarL rfl)
  leftInv := by
    refine .beta rfl ?_
    apply SysDBetaEta.etaLiftNeg (s := .coneed) (A := .upShift .neg A)
    apply SysDBetaEta.etaUp (A := A)
    exact .beta rfl (.beta rfl .refl)
  rightInv := by
    refine .beta rfl ?_
    apply SysDBetaEta.etaLiftNeg (s := .coneed) (A := A)
    exact .beta rfl (.beta rfl (.beta rfl .refl))

theorem sysD_need_coneed_iso_witness :
    Nonempty (SysDTyIso (.liftPos .need (.downShift .pos .unitPos)) (.liftPos .need .unitPos)) ∧
    Nonempty (SysDTyIso (.liftNeg .coneed (.upShift .neg .botNeg)) (.liftNeg .coneed .botNeg)) :=
  ⟨⟨need_lift_downShift_iso _ .unitPos⟩, ⟨coneed_lift_upShift_iso _ .botNeg⟩⟩

/-! ### 10.3.1 System D progress (Definitions 7.3–7.4, Theorem 7.5a)

A demand path ends at a variable opposite a stoup covalue or at a
covariable opposite a stoup value. In contrast to DPath, the final cut
can have any discipline. Lifting its index through every delayed frame
ensures that it remains free. The status theorem also requires that the
machine stopped, as in Definition 7.3.
-/
inductive SysDNeedAt : DTarget → SysDTy → SysDPolarity → CmdD → Prop where
  | input {i A s e} : isStoupCovalue s e = true →
      SysDNeedAt (.input i) A s (.cut (.var i) A s e)
  | output {i A s v} : isStoupValue s v = true →
      SysDNeedAt (.output i) A s (.cut v A s (.covar i))
  | left {t A s c v B} : SysDNeedAt t.left A s c →
      SysDNeedAt t A s (.cut v B .need (.muTilde c))
  | right {t A s c e B} : SysDNeedAt t.right A s c →
      SysDNeedAt t A s (.cut (.mu c) B .coneed e)

theorem sysDNeedAt_closed_witness :
    SysDNeedAt (.output 0) .unitPos .pos (.cut .unitVal .unitPos .pos (.covar 0)) :=
  .output rfl

@[expose] def DTarget.lookup (Γ Δ : List SysDTy) : DTarget → Option SysDTy
  | .input i => Γ[i]?
  | .output i => Δ[i]?

theorem SysDNeedAt.typed {t A s c} (path : SysDNeedAt t A s c)
    {Γ Δ} (h : SysDCmdTyped Γ Δ c) : DTarget.lookup Γ Δ t = some A ∧ SysDTyKinded A s := by
  induction path generalizing Γ Δ with
  | input =>
    obtain ⟨hk,hv,_⟩ := h.invert
    cases hv with | varR e => exact ⟨e,hk⟩
  | output =>
    obtain ⟨hk,_,he⟩ := h.invert
    cases he with | covarL e => exact ⟨e,hk⟩
  | @left t _ _ _ _ _ _ ih =>
    have inner := ih h.invert.2.2.muTilde_inv
    cases t <;> exact inner
  | @right t _ _ _ _ _ _ ih =>
    have inner := ih h.invert.2.1.mu_inv
    cases t <;> exact inner

/-- A need input or coneed output is exactly the kind of free demand
that can force a surrounding heap frame. -/
@[expose] def DTarget.trigger : DTarget → SysDPolarity
  | .input _ => .need
  | .output _ => .coneed

theorem SysDNeedAt.force {t A s c} (path : SysDNeedAt t A s c)
    (p : t.trigger = s) : heapDemandD t c = true := by
  induction path with
  | @input i A s e h =>
    subst s
    cases e with
    | muTilde c =>
      change heapDemandD (.input 0) c = true at h
      simp only [DTarget.trigger, heapDemandD, DTarget.atVar, decide_true, h,
        Bool.and_true, Bool.true_or]
    | _ => simp only [DTarget.trigger, heapDemandD, DTarget.atVar, decide_true]
  | @output i A s v h =>
    subst s
    cases v with
    | mu c =>
      change heapDemandD (.output 0) c = true at h
      simp only [DTarget.trigger, heapDemandD, DTarget.atCovar, decide_true, h,
        Bool.and_true, Bool.true_or]
    | _ => simp only [DTarget.trigger, heapDemandD, DTarget.atCovar, decide_true]
  | @left t _ s _ _ _ _ ih =>
    have step : t.left.trigger = s := by cases t <;> exact p
    simp only [heapDemandD, ih step, Bool.or_true]
  | @right t _ s _ _ _ _ ih =>
    have step : t.right.trigger = s := by cases t <;> exact p
    simp only [heapDemandD, ih step, Bool.or_true]

/-- The demanded variable cannot be the one just bound. Otherwise
the demand test would have fired. Its outer index is therefore defined. -/
private theorem needAt_under_left {Γ Δ c B v} (hc : SysDCmdTyped (B::Γ) Δ c)
    (hk : SysDTyKinded B .need) (cold : ¬ heapDemandD (.input 0) c = true)
    (pending : ∃ t A s, SysDNeedAt t A s c) :
    ∃ t A s, SysDNeedAt t A s (.cut v B .need (.muTilde c)) := by
  obtain ⟨t,A,s,h⟩ := pending
  match t with
  | .output i => exact ⟨.output i,A,s,.left h⟩
  | .input (i+1) => exact ⟨.input i,A,s,.left h⟩
  | .input 0 =>
    obtain ⟨eq,k⟩ := h.typed hc
    have e : B = A := Option.some.inj eq
    subst B
    exact False.elim (cold (h.force (hk.kind_eq.symm.trans k.kind_eq)))

private theorem needAt_under_right {Γ Δ c B e} (hc : SysDCmdTyped Γ (B::Δ) c)
    (hk : SysDTyKinded B .coneed) (cold : ¬ heapDemandD (.output 0) c = true)
    (pending : ∃ t A s, SysDNeedAt t A s c) :
    ∃ t A s, SysDNeedAt t A s (.cut (.mu c) B .coneed e) := by
  obtain ⟨t,A,s,h⟩ := pending
  match t with
  | .input i => exact ⟨.input i,A,s,.right h⟩
  | .output (i+1) => exact ⟨.output i,A,s,.right h⟩
  | .output 0 =>
    obtain ⟨eq,k⟩ := h.typed hc
    have hBA : B = A := Option.some.inj eq
    subst B
    exact False.elim (cold (h.force (hk.kind_eq.symm.trans k.kind_eq)))

private theorem betaD_no_match {Γ Δ v e A s}
    (hv : SysDProdTyped Γ Δ false v A) (he : SysDConsTyped Γ Δ false e A)
    (hk : SysDTyKinded A s) (w : isSubstVal v = true) (f : isForcingObs e = true)
    (h : betaD v e = none) :
    ∃ t B p, SysDNeedAt t B p (.cut v A s e) := by
  have hf := (he.force f).stoup hk
  have hw := (hv.force w).stoup hk
  cases hv with
  | varR => exact ⟨_,_,_,.input hf⟩
  | actR => cases w
  | _ =>
    all_goals
      cases he with
      | covarL => exact ⟨_,_,_,.output hw⟩
      | actL => cases f
      | _ => cases h

private theorem sysD_stopped_cut {Γ Δ c} (h : SysDCmdTyped Γ Δ c)
    (stop : stepCmdD c = none) (cut : ∀ n, c = .done n → False) :
    ∃ t A s, SysDNeedAt t A s c := by
  cases c with
  | done n => exact False.elim (cut n rfl)
  | cut v A s e =>
    obtain ⟨hk,hv,he⟩ := h.invert
    unfold stepCmdD at stop
    split at stop
    · cases s with
      | pos | neg => cases stop
      | need =>
        dsimp only at stop
        split at stop
        · cases stop
        · rename_i cold
          split at stop
          · cases stop
          · rename_i live
            exact needAt_under_left he.muTilde_inv hk cold
              (sysD_stopped_cut he.muTilde_inv (Option.map_eq_none_iff.mp stop) live)
      | coneed =>
        dsimp only at stop
        split at stop
        · cases stop
        · rename_i cold
          split at stop
          · cases stop
          · rename_i live
            exact needAt_under_right hv.mu_inv hk cold
              (sysD_stopped_cut hv.mu_inv (Option.map_eq_none_iff.mp stop) live)
    · split at stop
      · rename_i p
        subst s
        split at stop
        · rename_i hot
          split at stop
          · rename_i hvar
            cases e with
            | covar => exact ⟨_,_,_,.output hot⟩
            | _ => cases hvar
          · cases stop
        · rename_i cold
          split at stop
          · cases stop
          · rename_i live
            exact needAt_under_right hv.mu_inv hk cold
              (sysD_stopped_cut hv.mu_inv (Option.map_eq_none_iff.mp stop) live)
      · cases stop
    · split at stop
      · rename_i p
        subst s
        split at stop
        · rename_i hot
          split at stop
          · rename_i hvar
            cases v with
            | var => exact ⟨_,_,_,.input hot⟩
            | _ => cases hvar
          · cases stop
        · rename_i cold
          split at stop
          · cases stop
          · rename_i live
            exact needAt_under_left he.muTilde_inv hk cold
              (sysD_stopped_cut he.muTilde_inv (Option.map_eq_none_iff.mp stop) live)
      · cases stop
    · refine betaD_no_match hv he hk ?_ ?_ stop
      · cases v <;> first | rfl | (exfalso; solve_by_elim)
      · cases e <;> first | rfl | (exfalso; solve_by_elim)
termination_by sizeOf c
decreasing_by
  all_goals subst_vars; simp_all only [CmdD.cut.sizeOf_spec, ConsD.muTilde.sizeOf_spec, ProdD.mu.sizeOf_spec]; omega

/-- Theorem 7.5a for open sequents, extended by the terminal observation.
A finished cut has a concrete free input/output demanded through a heap. -/
theorem sysDCmd_progress {Γ Δ c} (h : SysDCmdTyped Γ Δ c) :
    (∃ d, stepCmdD c = some d) ∨ (∃ n, c = .done n) ∨
    (stepCmdD c = none ∧ ∃ t A s, DTarget.lookup Γ Δ t = some A ∧
      SysDTyKinded A s ∧ SysDNeedAt t A s c) := by
  cases e : stepCmdD c with
  | some d => exact .inl ⟨d,rfl⟩
  | none =>
    cases c with
    | done n => exact .inr (.inl ⟨n,rfl⟩)
    | cut v A s k =>
      obtain ⟨t,B,p,path⟩ := sysD_stopped_cut h e (fun _ he => by cases he)
      have ⟨lk,kind⟩ := path.typed h
      exact .inr (.inr ⟨rfl,t,B,p,lk,kind,path⟩)

/-- With no free names only a terminal observation can stop. -/
theorem sysDCmd_progress_closed {c} (h : SysDCmdTyped [] [] c) :
    (∃ d, stepCmdD c = some d) ∨ ∃ n, c = .done n := by
  rcases sysDCmd_progress h with step | tag | ⟨_,t,A,s,lk,_⟩
  · exact .inl step
  · exact .inr tag
  · cases t <;> simp only [DTarget.lookup, List.getElem?_nil, reduceCtorEq] at lk

/-- A free return continuation may be buried under delayed bindings.
It is the only additional normal form when the output zone is a singleton. -/
theorem sysDCmd_progress_terminal {R c} (h : SysDCmdTyped [] [R] c) :
    (∃ d, stepCmdD c = some d) ∨ (∃ n, c = .done n) ∨
    (stepCmdD c = none ∧ SysDNeedAt (.output 0) R R.kind c) := by
  rcases sysDCmd_progress h with step | tag | ⟨stop,t,A,s,lk,k,path⟩
  · exact .inl step
  · exact .inr (.inl tag)
  · cases t with
    | input => cases lk
    | output i =>
      cases i with
      | zero =>
        have e : R = A := Option.some.inj lk
        subst A
        rw [k.kind_eq]
        exact .inr (.inr ⟨stop,path⟩)
      | succ => cases lk

/-- A terminal continuation at index zero lives at index one past the
coneed frame. Neither of the two heap bindings is demanded. -/
theorem sysD_terminal_under_mixed_heap :
    let c := CmdD.cut (.liftVal .unitVal) (.liftPos .need .unitPos) .need (.muTilde
      (.cut (.mu (.cut .unitVal .unitPos .pos (.covar 1))) (.liftPos .coneed .unitPos)
        .coneed (.lamLiftPos (.done 7))))
    SysDCmdTyped [] [.unitPos] c ∧ stepCmdD c = none ∧
      SysDNeedAt (.output 0) .unitPos .pos c :=
  ⟨.cut (.liftPos .unitPos) (.liftPosR .unitR) (.actL
    (.cut (.liftPos .unitPos) (.actR (.cut .unitPos .unitR (.covarL rfl)))
      (.liftPosL .done))), rfl, .left (.right (.output rfl))⟩

/-! ### 10.4 Dependent call-by-push-value

The public import `Aurora.Core.DependentCBPV` contains the shared de Bruijn
index operations, executable head semantics, contextual conversion, and
preservation proofs in this namespace. -/

end Aurora.Core.Syntax

end
