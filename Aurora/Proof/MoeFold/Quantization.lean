module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.MoeFold.MxfpBlocks
public import Aurora.Prob.OwlAgility

public section

namespace Aurora.Proof.MoeFold

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Proof.PresSquares

/-! ## 3. Closing `ePrint 2026/3228`: `@Prover[Hid]` Scales & Round-Half-to-Even Check -/

/-- Unbiased round-half-to-even integer division predicate:
`num = q * denom + rem` with `denom > 0` and either `2 * |rem| < denom` or
(`2 * |rem| = denom` and `q` is even). -/
@[expose] def RoundHalfToEven (num denom q rem : Int) : Prop :=
  0 < denom ∧
  num = q * denom + rem ∧
  ((2 * rem < denom ∧ -denom < 2 * rem) ∨
   ((2 * rem = denom ∨ 2 * rem = -denom) ∧ q % 2 = 0))

/-- **`@Prover[Hid]` Quantization Requantization Witness (`HidQuantRequantSpec`):**
Binds accumulator `accVal`, input scale `sIn`, weight scale `sW`, quantized output `qOut`,
output scale `sOut`, remainder `rem`, and secrecy label `scaleSec` (enforced to `.hid`). -/
structure HidQuantRequantSpec where
  accVal   : Int
  sIn      : Int
  sW       : Int
  qOut     : Int
  sOut     : Int
  rem      : Int
  scaleSec : SecrecyLabel
  deriving DecidableEq, Repr

/-- Validity contract for `@Prover[Hid]` requantization: scales are secret (`SecrecyLabel.hid`)
and `accVal * sIn * sW = qOut * sOut + rem` obeys unbiased round-half-to-even. -/
@[expose] def HidQuantRequantSpec.Valid (S : HidQuantRequantSpec) : Prop :=
  S.scaleSec = .hid ∧ RoundHalfToEven (S.accVal * S.sIn * S.sW) S.sOut S.qOut S.rem

private theorem int_mul_le_of_le_pos {a b d : Int} (hab : a ≤ b) (hd : 0 < d) :
    a * d ≤ b * d := by
  have hDiff : 0 ≤ (b - a) * d := Int.mul_nonneg (by omega) (by omega)
  have hExpand : (b - a) * d = b * d - a * d := Int.sub_mul b a d
  omega

/-- **Unbiased Round-Half-to-Even Uniqueness (`roundHalfToEven_unique`):**
For every `(num, denom)` with `denom > 0`, `RoundHalfToEven num denom q rem` uniquely determines
both quotient `q` and remainder `rem` (preventing ambiguous half-tie rounding cheats). -/
theorem roundHalfToEven_unique {num denom q₁ rem₁ q₂ rem₂ : Int}
    (h₁ : RoundHalfToEven num denom q₁ rem₁)
    (h₂ : RoundHalfToEven num denom q₂ rem₂) :
    q₁ = q₂ ∧ rem₁ = rem₂ := by
  rcases h₁ with ⟨hPos, hEq₁, hRem₁⟩
  rcases h₂ with ⟨_, hEq₂, hRem₂⟩
  have hBnd₁ : -denom ≤ 2 * rem₁ ∧ 2 * rem₁ ≤ denom := by
    rcases hRem₁ with ⟨hA, hB⟩ | ⟨hTie, _⟩ <;> omega
  have hBnd₂ : -denom ≤ 2 * rem₂ ∧ 2 * rem₂ ≤ denom := by
    rcases hRem₂ with ⟨hA, hB⟩ | ⟨hTie, _⟩ <;> omega
  have hDiffMul : (q₁ - q₂) * denom = rem₂ - rem₁ := by
    have hSub : (q₁ - q₂) * denom = q₁ * denom - q₂ * denom := Int.sub_mul q₁ q₂ denom
    omega
  have hDiffLe1 : q₁ - q₂ ≤ 1 := by
    by_cases hGt : 2 ≤ q₁ - q₂
    · have hM := int_mul_le_of_le_pos hGt hPos
      omega
    · omega
  have hDiffGeNeg1 : -1 ≤ q₁ - q₂ := by
    by_cases hLt : q₁ - q₂ ≤ -2
    · have hM := int_mul_le_of_le_pos hLt hPos
      omega
    · omega
  have hQEq : q₁ = q₂ := by
    by_cases hPlus : q₁ - q₂ = 1
    · have hRemDiff : rem₂ - rem₁ = denom := by
        rw [hPlus, Int.one_mul] at hDiffMul
        exact hDiffMul.symm
      have hExact₁ : 2 * rem₁ = -denom := by omega
      have hExact₂ : 2 * rem₂ = denom := by omega
      have hEv₁ : q₁ % 2 = 0 := by
        rcases hRem₁ with ⟨_, hB⟩ | ⟨_, hE⟩
        · omega
        · exact hE
      have hEv₂ : q₂ % 2 = 0 := by
        rcases hRem₂ with ⟨hA, _⟩ | ⟨_, hE⟩
        · omega
        · exact hE
      omega
    · by_cases hMinus : q₁ - q₂ = -1
      · have hRemDiff : rem₂ - rem₁ = -denom := by
          rw [hMinus] at hDiffMul
          have hNeg : (-1 : Int) * denom = -denom := by
            rw [Int.neg_mul, Int.one_mul]
          omega
        have hExact₁ : 2 * rem₁ = denom := by omega
        have hExact₂ : 2 * rem₂ = -denom := by omega
        have hEv₁ : q₁ % 2 = 0 := by
          rcases hRem₁ with ⟨hA, _⟩ | ⟨_, hE⟩
          · omega
          · exact hE
        have hEv₂ : q₂ % 2 = 0 := by
          rcases hRem₂ with ⟨_, hB⟩ | ⟨_, hE⟩
          · omega
          · exact hE
        omega
      · omega
  subst hQEq
  exact ⟨rfl, by omega⟩

/-- Two valid `@Prover[Hid]` requantization records with identical `(accVal, sIn, sW, sOut)`
must agree on `(qOut, rem)`. -/
theorem hidQuantRequant_unique (S₁ S₂ : HidQuantRequantSpec)
    (hV₁ : S₁.Valid) (hV₂ : S₂.Valid)
    (hAcc : S₁.accVal = S₂.accVal) (hIn : S₁.sIn = S₂.sIn)
    (hW : S₁.sW = S₂.sW) (hOut : S₁.sOut = S₂.sOut) :
    S₁.qOut = S₂.qOut ∧ S₁.rem = S₂.rem := by
  have hR₂ := hV₂.2
  rw [← hAcc, ← hIn, ← hW, ← hOut] at hR₂
  exact roundHalfToEven_unique hV₁.2 hR₂

/-! ### 3.1 `@Prover[Hid]` One-Time-Pad Scale Blinding (`hidScale_otp_blinded_indistinguishable`) -/

/-- Additive one-time-pad blinding `sHat = s + pad` of a `@Prover[Hid]` scale over `CommRingModel R`. -/
@[expose] def otpBlind {R : Type} (C : CommRingModel R) (sec : SecrecyLabel) (s pad : R) : R :=
  match sec with
  | .hid => C.add s pad
  | .pub => s

/-- Pad transport bijection `pad ↦ pad + (s₁ - s₂)` mapping the pad distribution of `s₁` to `s₂`. -/
@[expose] def padTransport {R : Type} (C : CommRingModel R) (s₁ s₂ pad : R) : R :=
  C.add pad (C.add s₁ (C.neg s₂))

private theorem add_sub_cancel_pair {R : Type} (C : CommRingModel R) (a b : R) :
    C.add (C.add a (C.neg b)) (C.add b (C.neg a)) = C.zero := by
  rw [C.add_assoc a (C.neg b), ← C.add_assoc (C.neg b) b (C.neg a),
      C.add_left_neg b, C.zero_add, C.add_right_neg a]

/-- **Perfect Indistinguishability of `@Prover[Hid]` Blinded Scales (`hidScale_otp_blinded_indistinguishable`):**
For any two distinct private quantization scales `s₁, s₂ : R` under `SecrecyLabel.hid`, pad
transport `padTransport C s₁ s₂` is an exact two-sided bijection on pads that induces identical
blinded transcripts `otpBlind C .hid s₂ (padTransport C s₁ s₂ pad) = otpBlind C .hid s₁ pad`,
closing `ePrint 2026/3228` quantization-grid leakage. -/
theorem hidScale_otp_blinded_indistinguishable {R : Type} (C : CommRingModel R) (s₁ s₂ : R) :
    (∀ pad : R, otpBlind C .hid s₂ (padTransport C s₁ s₂ pad) = otpBlind C .hid s₁ pad) ∧
    (∀ pad : R, padTransport C s₂ s₁ (padTransport C s₁ s₂ pad) = pad) ∧
    (∀ pad : R, padTransport C s₁ s₂ (padTransport C s₂ s₁ pad) = pad) := by
  refine ⟨?_, ?_, ?_⟩
  · intro pad
    unfold otpBlind padTransport
    rw [C.add_comm s₂ _, C.add_assoc, C.add_assoc, C.add_left_neg, C.add_zero, C.add_comm]
  · intro pad
    unfold padTransport
    rw [C.add_assoc, add_sub_cancel_pair C s₁ s₂, C.add_zero]
  · intro pad
    unfold padTransport
    rw [C.add_assoc, add_sub_cancel_pair C s₂ s₁, C.add_zero]

/-- Concrete finite-pad L1 indistinguishability witness over `Fin 16` (`l1Count = 0` between
distinct private scales `3` and `11` blinded modulo 16). -/
theorem hidScale_fin16_l1_zero :
    let dist : Fin 16 → List (Fin 16) := fun s =>
      (finRange 16).map fun pad => ⟨(s.val + pad.val) % 16, Nat.mod_lt _ (by decide)⟩
    l1Count (dist ⟨3, by decide⟩) (dist ⟨11, by decide⟩) = 0 := by
  decide

/-! ### Algorithm 6 and the public view of a quantized row -/

open Aurora.Prob.FinProb

/-- Algorithm 6 (2026/3228), line 4. At either endpoint of the interval only
an even quotient survives. Uniqueness ranges over all integer decompositions. -/
theorem alg6_roundHalfToEven_iff (N D k l r : Int) (hd : 0 < D)
    (hb : l = 0 ∨ l = 1) (he : N = (2*k + l) * D + r) :
    (0 ≤ 2*r + D - l ∧ 0 ≤ D - l - 2*r) ↔
      RoundHalfToEven N D (2*k + l) r ∧
      ∀ q s, RoundHalfToEven N D q s → q = 2*k + l ∧ s = r := by
  constructor
  · intro h
    have hv : RoundHalfToEven N D (2*k + l) r := ⟨hd, he, by omega⟩
    exact ⟨hv, fun _ _ h' => roundHalfToEven_unique h' hv⟩
  · rintro ⟨⟨_,_,h⟩,_⟩
    omega

/-- Fixed-point setup, separate from rounding a row output. The two public
precisions determine all coefficients. Inputs are ŝ₁, ŝ₂, ŝy, κ, κ', ℓ, r. -/
@[expose] def compileQuantSetupOps (f fS : Nat) : List (VOp Int) :=
  [.loadInput 0, .loadInput 1, .loadInput 2, .loadInput 3, .loadInput 4,
   .loadInput 5, .loadInput 6, .mulWires 0 1, .scaleWire (2^f) 7, .scaleWire (2^fS) 2,
   .mulWires 3 9, .addWires 10 6, .subWires 8 11, .assertZero 12,
   .scaleWire 2 4, .addWires 13 5, .subWires 3 14, .assertZero 15]

@[expose] def alg6RangeChecks (fS bits : Nat) (a b y q k l r : Int) : Bool :=
  let d := 2^fS * y
  [a,b,y,q,k,r].all (fun v => decide (v.natAbs < 2^bits)) &&
    decide (0 < a ∧ 0 < b ∧ 0 < d ∧ 0 ≤ k ∧ (l = 0 ∨ l = 1)) &&
    decide (0 ≤ 2*r + d - l ∧ 0 ≤ d - l - 2*r)

/-- Both wire assertions and all signed bounds are necessary and sufficient
for the bounded setup relation, including ties at negative remainders. -/
theorem alg6_setup_accepts_iff (f fS bits : Nat) (a b y q k l r : Int) :
    ((evalVProg intRingModel [a,b,y,q,k,l,r] (compileQuantSetupOps f fS)).2 &&
      alg6RangeChecks fS bits a b y q k l r) = true ↔
    (∀ v ∈ [a,b,y,q,k,r], v.natAbs < 2^bits) ∧
    (0 < a ∧ 0 < b ∧ 0 ≤ k ∧ (l = 0 ∨ l = 1)) ∧ q = 2*k+l ∧
    RoundHalfToEven (2^f * (a*b)) (2^fS * y) q r := by
  let N := 2^f * (a*b)
  let D := 2^fS * y
  have eq : (evalVProg intRingModel [a,b,y,q,k,l,r] (compileQuantSetupOps f fS)).2 =
      (true && decide (N + -(q*D + r) = 0) && decide (q + -(2*k + l) = 0)) := by
    simp only [compileQuantSetupOps, evalVProg, List.foldl_cons, List.foldl_nil, evalVOp,
      vTapeGet, List.getElem?_cons_zero, List.getElem?_cons_succ, List.nil_append, List.cons_append]
    rfl
  simp only [alg6RangeChecks, ← Bool.and_assoc, eq]
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, true_and]
  constructor
  · rintro ⟨⟨⟨⟨h₁,h₂⟩,hv⟩,ha,hb,hd,hk,hl⟩,hr⟩
    have hq : q = 2*k+l := by omega
    have he : N = q*D + r := by omega
    refine ⟨hv, ⟨ha,hb,hk,hl⟩, hq, ?_⟩
    rw [hq] at he ⊢
    exact ((alg6_roundHalfToEven_iff N D k l r hd hl he).mp hr).1
  · rintro ⟨hv,⟨ha,hb,hk,hl⟩,hq,hr⟩
    have hd : 0 < D := hr.1
    have he : N = q*D + r := hr.2.1
    refine ⟨⟨⟨⟨by omega,by omega⟩,hv⟩,ha,hb,hd,hk,hl⟩,?_⟩
    rw [hq] at he hr
    exact (alg6_roundHalfToEven_iff N D k l r hd hl he).mpr
      ⟨hr, fun _ _ h => roundHalfToEven_unique h hr⟩

theorem alg6_setup_tie_witness :
    ((evalVProg intRingModel [1,3,2,2,1,0,-2] (compileQuantSetupOps 1 1)).2 &&
      alg6RangeChecks 1 4 1 3 2 2 1 0 (-2)) = true ∧
    ((evalVProg intRingModel [1,3,2,1,0,1,2] (compileQuantSetupOps 1 1)).2 &&
      alg6RangeChecks 1 4 1 3 2 1 0 1 2) = false := by decide

/-- One row applied to a broadcast input. The public layout contains its
fan-in and the common signed-magnitude precision. -/
structure QuantizedRow where
  weights : List Int
  bits : Nat
  sIn : Int
  sW : Int
  sOut : Int
  qOut : Int
  rem : Int
  deriving DecidableEq

@[expose] def QuantizedRow.layout (m : QuantizedRow) := (m.weights.length, m.bits)

@[expose] def QuantizedRow.requant (m : QuantizedRow) (x : Int) : HidQuantRequantSpec :=
  ⟨m.weights.sum * x, m.sIn, m.sW, m.qOut, m.sOut, m.rem, .hid⟩

@[expose] def QuantizedRow.witness (m : QuantizedRow) : List Int :=
  m.sIn :: m.sW :: m.sOut :: m.rem :: m.weights

/-- Public inputs occupy slots 0 and 1. All remaining input slots are hidden.
The program checks the integer identity. The parity and width obligations
are checked separately by RoundHalfToEven and the public range predicate. -/
@[expose] def compileQuantVerifierOps (layout : Nat × Nat) : List (VOp Int) :=
  let last := 6 + 3 * layout.1
  [.loadInput 0, .loadInput 1, .loadInput 2, .loadInput 3, .loadInput 4, .loadInput 5,
    .loadConst 0] ++
  (List.range layout.1).flatMap (fun i =>
    let s := 6 + 3 * i
    [.loadInput (6+i), .mulWires 0 (s+1), .addWires s (s+2)]) ++
  [.mulWires last 2, .mulWires (last+1) 3, .mulWires 1 4, .addWires (last+3) 5,
    .subWires (last+2) (last+4), .assertZero (last+5)]

@[expose] def QuantizedRow.inputs (m : QuantizedRow) (x : Int) : List (SecrecyLabel × Int) :=
  (.pub,x) :: (.pub,m.qOut) :: m.witness.map (fun w => (.hid,w))

@[expose] def QuantizedRow.rangeChecks (m : QuantizedRow) : Bool :=
  m.witness.all (fun w => decide (w.natAbs < 2 ^ m.bits)) &&
    decide (0 < m.sIn ∧ 0 < m.sW ∧ 0 < m.sOut) &&
    decide (0 ≤ 2*m.rem + m.sOut - m.qOut % 2 ∧ 0 ≤ m.sOut - m.qOut % 2 - 2*m.rem)

private theorem quantTape_suffix (t : List Int) (n : Nat) (ht : t.length = n)
    (xs : List Int) (i : Nat) :
    vTapeGet intRingModel (t ++ xs) (n + i) = vTapeGet intRingModel xs i := by
  unfold vTapeGet
  rw [List.getElem?_append_right (by omega), ht, Nat.add_sub_cancel_left]

private theorem quantTape_head (t : List Int) (n : Nat) (ht : t.length = n)
    (x : Int) (xs : List Int) : vTapeGet intRingModel (t ++ x :: xs) n = x :=
  quantTape_suffix t n ht (x :: xs) 0

private theorem row_accumulate (m : QuantizedRow) (x : Int) (n : Nat) (h : n ≤ m.weights.length) :
    let front := [x,m.qOut,m.sIn,m.sW,m.sOut,m.rem]
    let ops : List (VOp Int) := (List.range n).flatMap fun i =>
      let s := 6 + 3 * i
      [.loadInput (6+i), .mulWires 0 (s+1), .addWires s (s+2)]
    ∃ trail : List Int, trail.length = 3*n ∧
      ops.foldl (evalVOp intRingModel (front ++ m.weights)) (front ++ [0],true) =
        ((front ++ trail) ++ [(m.weights.take n).sum * x],true) := by
  intro front
  induction n with
  | zero => exact ⟨[], rfl, by simp [front]⟩
  | succ n ih =>
    obtain ⟨tr, hl, hp⟩ := ih (Nat.le_of_succ_le h)
    let s := (m.weights.take n).sum * x
    let a := m.weights[n]
    let t := front ++ tr
    have ht : t.length = 6+3*n := by simp only [t,List.length_append,hl]; rfl
    have hw : vTapeGet intRingModel (front ++ m.weights) (6+n) = a := by
      rw [quantTape_suffix front 6 rfl]
      simp [vTapeGet, List.getElem?_eq_getElem (show n < m.weights.length from h), a]
    have h0 (ys : List Int) : vTapeGet intRingModel (t ++ ys) 0 = x := by rfl
    refine ⟨tr ++ [s,a,x*a], by simp [hl, Nat.mul_succ], ?_⟩
    dsimp only at hp ⊢
    rw [List.range_succ, List.flatMap_append, List.foldl_append, hp]
    have he : (m.weights.take (n+1)).sum * x = s + x*a := by
      rw [List.take_succ_eq_append_getElem h, List.sum_append]
      simp [s,a, Int.add_mul, Int.mul_comm x]
    rw [he]
    change ([VOp.loadInput (6+n), .mulWires 0 (6+3*n+1), .addWires (6+3*n) (6+3*n+2)]).foldl
      (evalVOp intRingModel (front ++ m.weights)) (t ++ [s],true) = _
    simp only [List.foldl_cons, List.foldl_nil, evalVOp, hw, List.append_assoc,
      List.cons_append, List.nil_append, h0, quantTape_head t _ ht, quantTape_suffix t _ ht]
    rfl

/-- The actual straight-line verifier computes the broadcast dot product
before checking the requantization equation, for every row length. -/
theorem quantVerifierOps_exact (m : QuantizedRow) (x : Int) :
    (evalVProg intRingModel ((m.inputs x).map Prod.snd) (compileQuantVerifierOps m.layout)).2 = true ↔
      m.weights.sum * x * m.sIn * m.sW = m.qOut * m.sOut + m.rem := by
  let front := [x,m.qOut,m.sIn,m.sW,m.sOut,m.rem]
  have hi : (m.inputs x).map Prod.snd = front ++ m.weights := by
    simp [QuantizedRow.inputs, QuantizedRow.witness, front, Function.comp_def]
  obtain ⟨tr, hl, hp⟩ := row_accumulate m x m.weights.length (Nat.le_refl _)
  rw [List.take_length] at hp
  let t := front ++ tr
  let s := 6 + 3*m.weights.length
  have ht : t.length = s := by simp only [t,List.length_append,hl]; rfl
  rw [hi, evalVProg, compileQuantVerifierOps, List.foldl_append, List.foldl_append]
  dsimp only [QuantizedRow.layout]
  erw [hp]
  change (([VOp.mulWires s 2, .mulWires (s+1) 3, .mulWires 1 4,
        .addWires (s+3) 5, .subWires (s+2) (s+4), .assertZero (s+5)]).foldl
      (evalVOp intRingModel (front ++ m.weights)) (t ++ [m.weights.sum*x], true)).2 = true ↔ _
  simp only [List.foldl_cons, List.foldl_nil, evalVOp, List.append_assoc, List.cons_append,
    List.nil_append, quantTape_head t s ht, quantTape_suffix t s ht]
  change (true && decide (m.weights.sum*x*m.sIn*m.sW + -(m.qOut*m.sOut + m.rem) = 0)) = true ↔ _
  simp only [Bool.true_and, decide_eq_true_eq]
  omega

theorem quantizedRow_accepts_iff (m : QuantizedRow) (x : Int) :
    ((evalVProg intRingModel ((m.inputs x).map Prod.snd) (compileQuantVerifierOps m.layout)).2 &&
      m.rangeChecks) = true ↔ (m.requant x).Valid ∧
      (∀ v ∈ m.witness, v.natAbs < 2^m.bits) ∧ 0 < m.sIn ∧ 0 < m.sW := by
  simp only [QuantizedRow.rangeChecks, ← Bool.and_assoc]
  simp only [Bool.and_eq_true, quantVerifierOps_exact,
    List.all_eq_true, decide_eq_true_eq, HidQuantRequantSpec.Valid, QuantizedRow.requant,
    RoundHalfToEven, true_and]
  constructor
  · rintro ⟨⟨⟨he,hv⟩,ha,hb,hd⟩,hr⟩
    exact ⟨⟨hd,he,by omega⟩,hv,ha,hb⟩
  · rintro ⟨⟨hd,he,hr⟩,hv,ha,hb⟩
    exact ⟨⟨⟨he,hv⟩,ha,hb,hd⟩,by omega⟩

@[expose] def QuantizedRow.bitsOf (m : QuantizedRow) : List Bool :=
  m.witness.flatMap fun w => decide (w < 0) :: (List.range m.bits).map (fun i => w.natAbs / 2^i % 2 == 1)

theorem quantizedRow_bits_length (m : QuantizedRow) :
    m.bitsOf.length = (m.layout.1 + 4) * (m.layout.2 + 1) := by
  have h (xs : List Int) :
      (xs.flatMap fun w => decide (w < 0) :: (List.range m.bits).map (fun i => w.natAbs / 2^i % 2 == 1)).length =
        xs.length * (m.bits+1) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_map,
        List.length_range, List.length_cons, Nat.succ_mul, Nat.add_comm]
  rw [QuantizedRow.bitsOf, h]
  rfl

@[expose] def QuantizedRow.clearView (m : QuantizedRow) (x : Int) :=
  SampleDist.pure (m.layout, x, m.qOut, m.sIn, m.sW, m.sOut)

@[expose] def QuantizedRow.hidView (m : QuantizedRow) (x : Int) :=
  (otpBuffer m.bitsOf).map (fun c => (m.layout, x, m.qOut, c))

open Aurora.Prob.OwlAgility in
/-- The public layout fixes the encrypted frame size. This instantiates
Owl's checked buffer with the bits of the actual quantization witness. -/
theorem quantizedRow_owl_flow (a b : QuantizedRow) (hl : a.layout = b.layout) :
    (SampleDist.tv (otpBuffer a.bitsOf) (otpBuffer b.bitsOf)).num = 0 := by
  let n := (a.layout.1 + 4) * (a.layout.2 + 1)
  have ha : a.bitsOf.length = n := quantizedRow_bits_length a
  have hb : b.bitsOf.length = n := by rw [quantizedRow_bits_length, ← hl]
  have ok := checkOwlFlow_pub_noninterference_tv_zero [] 0 (.fixed n) true
    (fun _ => a.bitsOf) (fun _ => b.bitsOf) (by simp) (by
      simp [checkOwlFlow, OwlLength.label, OwlLabel.le, OwlLabel.normal])
  simp only [owlBufferView, OwlLength.eval, List.take_left' ha, List.take_left' hb, ↓reduceIte] at ok
  change _ * 1 = 0 * _ at ok
  rwa [Nat.mul_one, Nat.zero_mul] at ok

/-- Exact WI in the finite independent-pad model. The public layout also
determines the verifier program, so it can be reconstructed from either view. -/
theorem hid_scales_circuitIndependent_and_wi (a b : QuantizedRow) (x : Int)
    (hl : a.layout = b.layout) (ho : a.qOut = b.qOut) :
    compileQuantVerifierOps a.layout = compileQuantVerifierOps b.layout ∧
    (∀ entry ∈ (a.inputs x).drop 2, entry.1 = .hid) ∧
    (∀ entry ∈ (b.inputs x).drop 2, entry.1 = .hid) ∧
    QProb.eq (SampleDist.tv (a.hidView x) (b.hidView x)) QProb.zero := by
  refine ⟨congrArg _ hl, ?_, ?_, ?_⟩
  · simp [QuantizedRow.inputs]
  · simp [QuantizedRow.inputs]
  · unfold QuantizedRow.hidView
    rw [hl, ho]
    apply tv_zero_exact
    have bound := sampleDist_tv_map_le (fun c => (b.layout, x, b.qOut, c))
      (otpBuffer a.bitsOf) (otpBuffer b.bitsOf)
    unfold QProb.le Aurora.Proof.Soundcalc.ExactRat.le at bound
    rw [quantizedRow_owl_flow a b hl, Nat.zero_mul] at bound
    apply Nat.eq_of_mul_eq_mul_right (SampleDist.tv (otpBuffer a.bitsOf) (otpBuffer b.bitsOf)).denPos
    rw [Nat.zero_mul]
    exact Nat.eq_zero_of_le_zero bound

/-- Same public layout and output at x=1. The first row rounds 6/4 up on
an even tie, the second is exactly 8/4. The public scale alone separates them. -/
theorem public_scale_leaks_model_weights :
    ∃ a b : QuantizedRow, a.weights ≠ b.weights ∧ a.sW ≠ b.sW ∧
      a.layout = b.layout ∧ a.qOut = b.qOut ∧
      (a.requant 1).Valid ∧ (b.requant 1).Valid ∧
      ((evalVProg intRingModel ((a.inputs 1).map Prod.snd) (compileQuantVerifierOps a.layout)).2 &&
        a.rangeChecks) = true ∧
      ((evalVProg intRingModel ((b.inputs 1).map Prod.snd) (compileQuantVerifierOps b.layout)).2 &&
        b.rangeChecks) = true ∧
      QProb.eq (SampleDist.tv (a.clearView 1) (b.clearView 1)) QProb.one ∧
      QProb.eq (SampleDist.tv (a.hidView 1) (b.hidView 1)) QProb.zero := by
  let a : QuantizedRow := ⟨[2], 4, 1, 3, 4, 2, -2⟩
  let b : QuantizedRow := ⟨[4], 4, 1, 2, 4, 2, 0⟩
  refine ⟨a,b,by decide,by decide,rfl,rfl,?_,?_,by decide,by decide,?_,
    (hid_scales_circuitIndependent_and_wi a b 1 rfl rfl).2.2.2⟩
  · exact ⟨rfl, by decide, by decide, Or.inr ⟨Or.inr rfl, rfl⟩⟩
  · exact ⟨rfl, by decide, by decide, Or.inl ⟨by decide, by decide⟩⟩
  · unfold QProb.eq
    decide

/-- Closed concrete witness establishing `RoundHalfToEven` on a half-tie (`5 / 2 → q = 2, rem = 1`)
and `HidQuantRequantSpec.Valid` (`SecrecyLabel.hid`). -/
theorem roundHalfToEven_and_hidQuant_witness :
    let S : HidQuantRequantSpec :=
      { accVal := 5, sIn := 1, sW := 1, qOut := 2, sOut := 2, rem := 1, scaleSec := .hid }
    RoundHalfToEven 5 2 2 1 ∧ S.Valid := by
  refine ⟨?_, rfl, ?_⟩
  · exact ⟨by decide, by decide, Or.inr ⟨Or.inl rfl, rfl⟩⟩
  · exact ⟨by decide, by decide, Or.inr ⟨Or.inl rfl, rfl⟩⟩

end Aurora.Proof.MoeFold

end
