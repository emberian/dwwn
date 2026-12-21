module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Custody.BeltLatchWal
public import Aurora.Protocol.Custody.JortsAndPir

public section
namespace Aurora.Protocol.CustodyAndSettlement

open Aurora.Proof.MBP
open Aurora.Prelude (Hash256)

/-- Honest Phase-1 randomness in two-phase `Cut-the-Hash` prior to the `MAC-OK` `OpenPermit`
barrier: additive Beaver/BDOZ ring mask `beaverRingMask`, boolean/sponge XOR wire mask
`beaverXorMask`, and commitment blinding pad `commitBlindMask`. -/
structure CutTheHashPhase1Masks (Q w : Nat) where
  beaverRingMask  : Fin Q
  beaverXorMask   : BitVec w
  commitBlindMask : BitVec w
  deriving DecidableEq, Repr

/-- Malicious adversary's complete pre-`OPEN` Phase-1 view prior to the `MAC-OK` barrier:
masked Beaver openings `(maskedDiffRing, maskedDiffXor)` and blinded Phase-1 commitment
`commitTag` to `(y_share, mac_share)`. -/
structure CutTheHashAdvView (Q w : Nat) where
  maskedDiffRing : Fin Q
  maskedDiffXor  : BitVec w
  commitTag      : BitVec w
  deriving DecidableEq, Repr

/-- Rushing corrupt party whose Phase-1 inputs adaptively react to the honest masked openings
observed in the same round. -/
structure RushingAdvStrategy (CorruptIn : Type) (Q w : Nat) where
  reactToRingOpen : Fin Q → CorruptIn
  reactToAllOpens : Fin Q → BitVec w → CorruptIn

/-- Non-adaptive corrupt strategy with one fixed contribution. -/
@[expose] def RushingAdvStrategy.const {CorruptIn : Type} {Q w : Nat} (c : CorruptIn) :
    RushingAdvStrategy CorruptIn Q w where
  reactToRingOpen := fun _ => c
  reactToAllOpens := fun _ _ => c

/-- Corrupt party's complete Phase-1 contribution replayed from its observed Phase-1 view. -/
@[expose] def corruptContribution {CorruptIn : Type} {Q w : Nat}
    (adv : RushingAdvStrategy CorruptIn Q w) (view : CutTheHashAdvView Q w) : CorruptIn :=
  adv.reactToAllOpens view.maskedDiffRing view.maskedDiffXor

/-- Parameterized two-phase `Cut-the-Hash` signing specification (`Phase 1` masked Beaver +
perfectly-hiding `COMMIT(y_share, mac_share; blind)` → `MAC-OK` `OpenPermit` barrier → `Phase 2`
`OPEN(y_share)` reconstructing `finalSignature sk msg R`). -/
structure CutTheHashSpec (SK Msg Rand CorruptIn : Type) (Q w : Nat) where
  wireRingSecret : SK → Msg → Rand → Fin Q
  wireXorSecret  : SK → Msg → Rand → CorruptIn → BitVec w
  yShareHonest   : SK → Msg → Rand → CorruptIn → BitVec w
  yShareCorrupt  : SK → Msg → Rand → CorruptIn → BitVec w
  macShareHonest : SK → Msg → Rand → CorruptIn → BitVec w
  commitHiding   : BitVec w → BitVec w → SimpleEquiv (BitVec w) (BitVec w)
  finalSignature : SK → Msg → Rand → BitVec w
  -- The barrier decision must be simulatable from the public rushing transcript.
  barrier : CorruptIn → Bool
  committedY : SK → Msg → Rand → CorruptIn → BitVec w
  authenticatedY : SK → Msg → Rand → CorruptIn → BitVec w
  commitment_binding : ∀ sk msg r c, barrier c = true →
    yShareHonest sk msg r c = committedY sk msg r c
  mac_unforgeability : ∀ sk msg r c, barrier c = true →
    committedY sk msg r c = authenticatedY sk msg r c
  circuit_correct : ∀ sk msg r c,
    authenticatedY sk msg r c ^^^ yShareCorrupt sk msg r c = finalSignature sk msg r

theorem CutTheHashSpec.reconstruct_eq {SK Msg Rand CorruptIn : Type} {Q w : Nat}
    (spec : CutTheHashSpec SK Msg Rand CorruptIn Q w)
    (sk : SK) (msg : Msg) (r : Rand) (c : CorruptIn) (ok : spec.barrier c = true) :
    spec.yShareHonest sk msg r c ^^^ spec.yShareCorrupt sk msg r c = spec.finalSignature sk msg r := by
  rw [spec.commitment_binding sk msg r c ok, spec.mac_unforgeability sk msg r c ok,
    spec.circuit_correct]

/-- Phase-1 pre-`OPEN` adversary view induced by `(sk, msg, R)`, rushing strategy `adv`, and
honest masks `m` in exact protocol order. -/
@[expose] def evalPhase1View {SK Msg Rand CorruptIn : Type} {Q w : Nat}
    (spec : CutTheHashSpec SK Msg Rand CorruptIn Q w)
    (sk : SK) (msg : Msg) (R : Rand) (adv : RushingAdvStrategy CorruptIn Q w) (hQ : 0 < Q)
    (m : CutTheHashPhase1Masks Q w) : CutTheHashAdvView Q w :=
  let dRing := subModFinQ Q hQ (spec.wireRingSecret sk msg R) m.beaverRingMask
  let dXor := spec.wireXorSecret sk msg R (adv.reactToRingOpen dRing) ^^^ m.beaverXorMask
  let cAll := adv.reactToAllOpens dRing dXor
  { maskedDiffRing := dRing
    maskedDiffXor  := dXor
    commitTag      :=
      (spec.commitHiding (spec.committedY sk msg R cAll)
        (spec.macShareHonest sk msg R cAll)).toFun m.commitBlindMask }

/-- **Uniform Mask Bijection (`phase1MaskBijection`):**
For EVERY fixed `(sk, msg, R)` and EVERY rushing adversary `adv`, `evalPhase1View` is an explicit
`SimpleEquiv` bijection from `CutTheHashPhase1Masks Q w` onto `CutTheHashAdvView Q w`. -/
@[expose] def phase1MaskBijection {SK Msg Rand CorruptIn : Type} {Q w : Nat}
    (spec : CutTheHashSpec SK Msg Rand CorruptIn Q w)
    (sk : SK) (msg : Msg) (R : Rand) (adv : RushingAdvStrategy CorruptIn Q w) (hQ : 0 < Q) :
    SimpleEquiv (CutTheHashPhase1Masks Q w) (CutTheHashAdvView Q w) where
  toFun m := evalPhase1View spec sk msg R adv hQ m
  invFun v :=
    let cAll := corruptContribution adv v
    { beaverRingMask  := subModFinQ Q hQ (spec.wireRingSecret sk msg R) v.maskedDiffRing
      beaverXorMask   :=
        spec.wireXorSecret sk msg R (adv.reactToRingOpen v.maskedDiffRing) ^^^ v.maskedDiffXor
      commitBlindMask :=
        (spec.commitHiding (spec.committedY sk msg R cAll)
          (spec.macShareHonest sk msg R cAll)).invFun v.commitTag }
  left_inv m := by
    cases m with
    | mk mr mx mc =>
      simp only [evalPhase1View, corruptContribution, subModFinQ_involutive,
        ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, SimpleEquiv.left_inv]
  right_inv v := by
    cases v with
    | mk vr vx vc =>
      simp only [evalPhase1View, corruptContribution, subModFinQ_involutive,
        ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, SimpleEquiv.right_inv]

/-- Explicit pad-coupling bijection `φ : CutTheHashPhase1Masks Q w ≃ CutTheHashPhase1Masks Q w`
mapping uniform pads under `(sk₀, msg₀, R₀)` identically onto uniform pads under `(sk₁, msg₁, R₁)`
so both executions induce the **exact same** Phase-1 adversary view. -/
@[expose] def phase1CouplingBijection {SK Msg Rand CorruptIn : Type} {Q w : Nat}
    (spec : CutTheHashSpec SK Msg Rand CorruptIn Q w)
    (sk₀ : SK) (msg₀ : Msg) (R₀ : Rand)
    (sk₁ : SK) (msg₁ : Msg) (R₁ : Rand)
    (adv : RushingAdvStrategy CorruptIn Q w) (hQ : 0 < Q) :
    SimpleEquiv (CutTheHashPhase1Masks Q w) (CutTheHashPhase1Masks Q w) :=
  (phase1MaskBijection spec sk₀ msg₀ R₀ adv hQ).trans
    (phase1MaskBijection spec sk₁ msg₁ R₁ adv hQ).symm

@[expose] def phase1Abort {SK Msg Rand CorruptIn : Type} {Q w : Nat}
    (spec : CutTheHashSpec SK Msg Rand CorruptIn Q w) (adv : RushingAdvStrategy CorruptIn Q w)
    (abortPred : CutTheHashAdvView Q w → Bool) (v : CutTheHashAdvView Q w) : Bool :=
  abortPred v || !spec.barrier (corruptContribution adv v)

/-- Two-phase `Cut-the-Hash` execution with `MAC-OK` `OpenPermit` barrier:
if the adversary aborts based on Phase-1 view (`abortPred view = true`), unmasking pads are
**never** opened (`none`); otherwise Phase 2 reveals `y_H` and reconstructs `finalSignature`. -/
@[expose] def execCutTheHashTwoPhase {SK Msg Rand CorruptIn : Type} {Q w : Nat}
    (spec : CutTheHashSpec SK Msg Rand CorruptIn Q w)
    (sk : SK) (msg : Msg) (R : Rand) (adv : RushingAdvStrategy CorruptIn Q w) (hQ : 0 < Q)
    (m : CutTheHashPhase1Masks Q w)
    (abortPred : CutTheHashAdvView Q w → Bool) : Option (BitVec w) :=
  let v := evalPhase1View spec sk msg R adv hQ m
  if phase1Abort spec adv abortPred v then
    none
  else
    let cAll := corruptContribution adv v
    some (spec.yShareHonest sk msg R cAll ^^^ spec.yShareCorrupt sk msg R cAll)

theorem execCutTheHashTwoPhase_eq {SK Msg Rand CorruptIn : Type} {Q w : Nat}
    (spec : CutTheHashSpec SK Msg Rand CorruptIn Q w)
    (sk : SK) (msg : Msg) (R : Rand) (adv : RushingAdvStrategy CorruptIn Q w) (hQ : 0 < Q)
    (m : CutTheHashPhase1Masks Q w) (abortPred : CutTheHashAdvView Q w → Bool) :
    execCutTheHashTwoPhase spec sk msg R adv hQ m abortPred =
    if phase1Abort spec adv abortPred (evalPhase1View spec sk msg R adv hQ m) then none
    else some (spec.finalSignature sk msg R) := by
  unfold execCutTheHashTwoPhase
  dsimp only
  split
  · rfl
  · rename_i h
    simp [phase1Abort] at h
    rw [spec.reconstruct_eq sk msg R _ h.2]

/-- Instantiate the abstract transcript barrier with the executable
quorum and blinded residual checks. The statement relates both execution
paths on the same rushing contribution, including rejected openings. -/
theorem execCutTheHashTwoPhase_permit {R SK Msg Rand : Type} [DecidableEq R] {Q w : Nat}
    (C : CommRingModel R) (cfg : ThresholdConfig) (keys : MacKeys R) (latch : BeltLatchState)
    (leaf : Nat) (digest : Hash256) (spec : CutTheHashSpec SK Msg Rand (List (MacShare R)) Q w)
    (sk : SK) (msg : Msg) (r : Rand) (adv : RushingAdvStrategy (List (MacShare R)) Q w)
    (hQ : 0 < Q) (m : CutTheHashPhase1Masks Q w) (abortPred : CutTheHashAdvView Q w → Bool)
    (gate : spec.barrier = cutTheHashBarrier C cfg keys latch leaf digest) :
    let view := evalPhase1View spec sk msg r adv hQ m
    let shares := corruptContribution adv view
    (execCutTheHashTwoPhase spec sk msg r adv hQ m abortPred).isSome = true ↔
      abortPred view = false ∧
        (cutTheHashOpenPermit C cfg keys latch leaf digest shares).1 ≠ .aborted := by
  intro view shares
  rw [execCutTheHashTwoPhase_eq]
  change (if phase1Abort spec adv abortPred view then none
    else some (spec.finalSignature sk msg r)).isSome = true ↔ _
  unfold phase1Abort
  rw [gate]
  unfold cutTheHashOpenPermit
  dsimp only [shares]
  cases abortPred view <;>
    cases cutTheHashBarrier C cfg keys latch leaf digest (corruptContribution adv view) <;> simp

/-- A post-open filter can change acceptance. With deterministic signing every
surviving output is still the unique standalone signature. -/
theorem cutTheHash_post_open_deterministic {SK Msg CorruptIn : Type} {Q w : Nat}
    (spec : CutTheHashSpec SK Msg Unit CorruptIn Q w)
    (sk : SK) (msg : Msg) (adv : RushingAdvStrategy CorruptIn Q w) (hQ : 0 < Q)
    (m : CutTheHashPhase1Masks Q w) (abortPred : CutTheHashAdvView Q w → Bool)
    (keep : BitVec w → Bool) (sig : BitVec w)
    (h : (execCutTheHashTwoPhase spec sk msg () adv hQ m abortPred).filter keep = some sig) :
    sig = spec.finalSignature sk msg () ∧ keep sig = true := by
  rw [execCutTheHashTwoPhase_eq] at h
  split at h
  · cases h
  · simp [Option.filter] at h
    obtain ⟨hk, rfl⟩ := h
    exact ⟨rfl, hk⟩

/-- Constructive finite sum `∑_{i : Fin n} f i` over `Nat`. -/
@[expose] def finSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f =>
    f ⟨n, Nat.lt_succ_self n⟩ + finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- Absolute difference `|a - b|` over `Nat`. -/
@[expose] def natAbsDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

private theorem natAbsDiff_self (a : Nat) : natAbsDiff a a = 0 := by
  unfold natAbsDiff
  simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self]

private theorem finSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold finSum
    rw [h ⟨m, Nat.lt_succ_self m⟩, ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

private theorem finSum_const (n c : Nat) : finSum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    unfold finSum
    rw [ih, Nat.succ_mul, Nat.add_comm]

private theorem finSum_add {n : Nat} (f g : Fin n → Nat) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold finSum
    dsimp only
    rw [ih]
    omega

private theorem finSum_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    unfold finSum
    rw [ih, Nat.add_mul]

private theorem finSum_comm {m n : Nat} (g : Fin m → Fin n → Nat) :
    finSum m (fun i => finSum n (fun j => g i j)) =
    finSum n (fun j => finSum m (fun i => g i j)) := by
  induction m with
  | zero =>
    change 0 = finSum n (fun _ => 0)
    rw [finSum_const, Nat.mul_zero]
  | succ k ih =>
    change finSum n (fun j => g ⟨k, Nat.lt_succ_self k⟩ j) +
        finSum k (fun i => finSum n (fun j => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)) =
      finSum n (fun j => g ⟨k, Nat.lt_succ_self k⟩ j +
        finSum k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j))
    rw [ih, ← finSum_add]

private theorem finSum_eq_indicator_val {n : Nat} (k : Fin n) (v : Nat) :
    finSum n (fun i => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    unfold finSum
    by_cases hk : k.val = m
    · have hkEq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = k := Fin.ext hk.symm
      simp only [hkEq, ↓reduceIte]
      have hRest : finSum m (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = k then v else 0) =
          finSum m (fun _ => 0) := by
        apply finSum_congr
        intro i
        have hNe : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ k := by
          intro hEq
          have hv := congrArg Fin.val hEq
          dsimp only at hv
          omega
        simp only [hNe, ↓reduceIte]
      rw [hRest, finSum_const, Nat.mul_zero, Nat.add_zero]
    · have hNeTop : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ k := by
        intro hEq
        exact hk (congrArg Fin.val hEq).symm
      simp only [hNeTop, ↓reduceIte, Nat.zero_add]
      let k' : Fin m := ⟨k.val, by omega⟩
      have hCong : finSum m (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = k then v else 0) =
          finSum m (fun i => if i = k' then v else 0) := by
        apply finSum_congr
        intro i
        by_cases hi : i = k'
        · subst hi
          have hEq : (⟨k'.val, Nat.lt_succ_of_lt k'.isLt⟩ : Fin (m + 1)) = k := Fin.ext rfl
          simp only [hEq, ↓reduceIte]
        · have hNe : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ k := by
            intro hEq
            apply hi
            have hv : i.val = k.val := congrArg Fin.val hEq
            exact Fin.ext hv
          simp only [hNe, hi, ↓reduceIte]
      rw [hCong, ih k']

private theorem finSum_perm_invariant {n : Nat}
    (π πinv : Fin n → Fin n)
    (hLeft : ∀ i, πinv (π i) = i) (hRight : ∀ j, π (πinv j) = j)
    (f : Fin n → Nat) :
    finSum n (fun i => f (π i)) = finSum n f := by
  have hPoint : ∀ i : Fin n, f (π i) = finSum n (fun j => if π i = j then f j else 0) := by
    intro i
    have hSym : finSum n (fun j => if π i = j then f j else 0) =
        finSum n (fun j => if j = π i then f (π i) else 0) := by
      apply finSum_congr
      intro j
      by_cases h : j = π i
      · subst h; simp only [↓reduceIte]
      · have h' : π i ≠ j := fun he => h he.symm
        simp only [h, h', ↓reduceIte]
    rw [hSym, finSum_eq_indicator_val]
  calc finSum n (fun i => f (π i))
      = finSum n (fun i => finSum n (fun j => if π i = j then f j else 0)) :=
        finSum_congr hPoint
    _ = finSum n (fun j => finSum n (fun i => if π i = j then f j else 0)) :=
        finSum_comm _
    _ = finSum n (fun j => finSum n (fun i => if i = πinv j then f j else 0)) := by
        apply finSum_congr
        intro j
        apply finSum_congr
        intro i
        by_cases h : i = πinv j
        · subst h; simp only [hRight j, ↓reduceIte]
        · have h' : π i ≠ j := by
            intro he
            apply h
            have := congrArg πinv he
            rw [hLeft i] at this
            exact this
          simp only [h', h, ↓reduceIte]
    _ = finSum n f := by
        apply finSum_congr
        intro j
        exact finSum_eq_indicator_val (πinv j) (f j)

/-- Total Phase-1 uniform mask-space cardinality `Q * 2^w * 2^w`. -/
abbrev phase1MaskCard (Q w : Nat) : Nat := Q * 2 ^ w * 2 ^ w

/-- Constructive enumeration of `CutTheHashPhase1Masks Q w`. -/
@[expose] def enumPhase1Masks (Q w : Nat) :
    SimpleEquiv (Fin (phase1MaskCard Q w)) (CutTheHashPhase1Masks Q w) :=
  let eqv12 := enumProd (Nat.two_pow_pos w)
    { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    (enumBitVec w)
  let eqv123 := enumProd (Nat.two_pow_pos w) eqv12 (enumBitVec w)
  { toFun := fun k =>
      let ((mr, mx), mc) := eqv123.toFun k
      ⟨mr, mx, mc⟩
    invFun := fun ⟨mr, mx, mc⟩ => eqv123.invFun ((mr, mx), mc)
    left_inv := fun k => eqv123.left_inv k
    right_inv := fun ⟨mr, mx, mc⟩ => by
      have h := eqv123.right_inv ((mr, mx), mc)
      exact congrArg (fun p => CutTheHashPhase1Masks.mk p.1.1 p.1.2 p.2) h }

/-- Constructive enumeration of `CutTheHashAdvView Q w`. -/
@[expose] def enumPhase1Views (Q w : Nat) :
    SimpleEquiv (Fin (phase1MaskCard Q w)) (CutTheHashAdvView Q w) :=
  let base := enumPhase1Masks Q w
  { toFun := fun k =>
      let m := base.toFun k
      ⟨m.beaverRingMask, m.beaverXorMask, m.commitBlindMask⟩
    invFun := fun v => base.invFun ⟨v.maskedDiffRing, v.maskedDiffXor, v.commitTag⟩
    left_inv := fun k => base.left_inv k
    right_inv := fun ⟨vr, vx, vc⟩ => by
      have h := base.right_inv ⟨vr, vx, vc⟩
      exact congrArg (fun m => CutTheHashAdvView.mk m.beaverRingMask m.beaverXorMask m.commitBlindMask) h }

/-- Secret-independent count of Phase-1 adversary views passing the abort predicate. -/
@[expose] def viewMaskSurviveCount {Q w : Nat} (abortPred : CutTheHashAdvView Q w → Bool) : Nat :=
  finSum (phase1MaskCard Q w) (fun idx =>
    if abortPred ((enumPhase1Views Q w).toFun idx) then 0 else 1)

/-- Standalone signature output count over randomizer space `Fin cardR`. -/
@[expose] def idealStandaloneSigCount {SK Msg Rand CorruptIn : Type} {Q w : Nat}
    (spec : CutTheHashSpec SK Msg Rand CorruptIn Q w)
    (sk : SK) (msg : Msg) (cardR : Nat) (decodeRand : Fin cardR → Rand)
    (targetSig : BitVec w) : Nat :=
  finSum cardR (fun rIdx =>
    if spec.finalSignature sk msg (decodeRand rIdx) = targetSig then 1 else 0)

/-- Surviving emitted signature count for `targetSig` under selective abort `abortPred`. -/
@[expose] def survivingRealSigCount {SK Msg Rand CorruptIn : Type} {Q w : Nat}
    (spec : CutTheHashSpec SK Msg Rand CorruptIn Q w)
    (sk : SK) (msg : Msg) (cardR : Nat) (decodeRand : Fin cardR → Rand)
    (adv : RushingAdvStrategy CorruptIn Q w) (hQ : 0 < Q)
    (abortPred : CutTheHashAdvView Q w → Bool) (targetSig : BitVec w) : Nat :=
  finSum cardR (fun rIdx =>
    finSum (phase1MaskCard Q w) (fun mIdx =>
      if execCutTheHashTwoPhase spec sk msg (decodeRand rIdx) adv hQ
          ((enumPhase1Masks Q w).toFun mIdx) abortPred = some targetSig then 1 else 0))

/-- Constructive `{0, 1}` indicator of `Option.isSome`. -/
@[expose] def optSomeInd {α : Type} : Option α → Nat
  | some _ => 1
  | none   => 0

/-- Total non-aborted executions across `(Fin cardR × Fin (phase1MaskCard Q w))`. -/
@[expose] def totalSurvivingRuns {SK Msg Rand CorruptIn : Type} {Q w : Nat}
    (spec : CutTheHashSpec SK Msg Rand CorruptIn Q w)
    (sk : SK) (msg : Msg) (cardR : Nat) (decodeRand : Fin cardR → Rand)
    (adv : RushingAdvStrategy CorruptIn Q w) (hQ : 0 < Q)
    (abortPred : CutTheHashAdvView Q w → Bool) : Nat :=
  finSum cardR (fun rIdx =>
    finSum (phase1MaskCard Q w) (fun mIdx =>
      optSomeInd (execCutTheHashTwoPhase spec sk msg (decodeRand rIdx) adv hQ
        ((enumPhase1Masks Q w).toFun mIdx) abortPred)))

/-- Cross-multiplied L1 statistical distance numerator over all `2^w` possible `w`-bit signatures
comparing the abort-conditioned surviving Cut-the-Hash output distribution against the
standalone signer. -/
@[expose] def abortConditionedStatDistNum {SK Msg Rand CorruptIn : Type} {Q w : Nat}
    (spec : CutTheHashSpec SK Msg Rand CorruptIn Q w)
    (sk : SK) (msg : Msg) (cardR : Nat) (decodeRand : Fin cardR → Rand)
    (adv : RushingAdvStrategy CorruptIn Q w) (hQ : 0 < Q)
    (abortPred : CutTheHashAdvView Q w → Bool) : Nat :=
  let totalSurv := totalSurvivingRuns spec sk msg cardR decodeRand adv hQ abortPred
  finSum (2 ^ w) (fun sIdx =>
    let sig := (enumBitVec w).toFun sIdx
    natAbsDiff
      (survivingRealSigCount spec sk msg cardR decodeRand adv hQ abortPred sig * cardR)
      (idealStandaloneSigCount spec sk msg cardR decodeRand sig * totalSurv))

private theorem phase1View_sum_invariant {SK Msg Rand CorruptIn : Type} {Q w : Nat}
    (spec : CutTheHashSpec SK Msg Rand CorruptIn Q w)
    (sk : SK) (msg : Msg) (R : Rand) (adv : RushingAdvStrategy CorruptIn Q w) (hQ : 0 < Q)
    (weight : CutTheHashAdvView Q w → Nat) :
    finSum (phase1MaskCard Q w) (fun mIdx =>
      weight (evalPhase1View spec sk msg R adv hQ ((enumPhase1Masks Q w).toFun mIdx))) =
    finSum (phase1MaskCard Q w) (fun vIdx =>
      weight ((enumPhase1Views Q w).toFun vIdx)) := by
  let bij := phase1MaskBijection spec sk msg R adv hQ
  let enumM := enumPhase1Masks Q w
  let enumV := enumPhase1Views Q w
  let π : Fin (phase1MaskCard Q w) → Fin (phase1MaskCard Q w) :=
    fun mIdx => enumV.invFun (bij.toFun (enumM.toFun mIdx))
  let πinv : Fin (phase1MaskCard Q w) → Fin (phase1MaskCard Q w) :=
    fun vIdx => enumM.invFun (bij.invFun (enumV.toFun vIdx))
  have hPerm := finSum_perm_invariant π πinv
    (fun i => by simp [π, πinv, enumV.right_inv, bij.left_inv, enumM.left_inv])
    (fun j => by simp [π, πinv, enumM.right_inv, bij.right_inv, enumV.left_inv])
    (fun vIdx => weight (enumV.toFun vIdx))
  have hCong :
      finSum (phase1MaskCard Q w) (fun mIdx =>
        weight (evalPhase1View spec sk msg R adv hQ (enumM.toFun mIdx))) =
      finSum (phase1MaskCard Q w) (fun i => weight (enumV.toFun (π i))) := by
    apply finSum_congr
    intro i
    dsimp only [π, bij, phase1MaskBijection]
    rw [enumV.right_inv]
  exact hCong.trans hPerm

/-- **Exact Fiber Uniformity of Phase-1 Pre-`OPEN` View (`phase1View_exact_fiber_one`):**
For every `(sk, msg, R)`, rushing adversary `adv`, and target `targetView`, exact mask
multiplicity `1` maps to `targetView`, strictly independent of `(sk, finalSignature sk msg R)`. -/
theorem phase1View_exact_fiber_one {SK Msg Rand CorruptIn : Type} {Q w : Nat}
    (spec : CutTheHashSpec SK Msg Rand CorruptIn Q w)
    (sk : SK) (msg : Msg) (R : Rand) (adv : RushingAdvStrategy CorruptIn Q w) (hQ : 0 < Q)
    (targetView : CutTheHashAdvView Q w) :
    finSum (phase1MaskCard Q w) (fun mIdx =>
      if evalPhase1View spec sk msg R adv hQ ((enumPhase1Masks Q w).toFun mIdx) = targetView
      then 1 else 0) = 1 := by
  rw [phase1View_sum_invariant spec sk msg R adv hQ (fun v => if v = targetView then 1 else 0)]
  let enumV := enumPhase1Views Q w
  let iStar := enumV.invFun targetView
  have hCong :
      finSum (phase1MaskCard Q w) (fun vIdx => if enumV.toFun vIdx = targetView then 1 else 0) =
      finSum (phase1MaskCard Q w) (fun vIdx => if vIdx = iStar then 1 else 0) := by
    apply finSum_congr
    intro vIdx
    by_cases hEq : vIdx = iStar
    · subst hEq; simp [iStar, enumV.right_inv]
    · have hNe : enumV.toFun vIdx ≠ targetView := by
        intro hv
        apply hEq
        have := congrArg enumV.invFun hv
        simpa [iStar, enumV.left_inv] using this
      simp [hEq, hNe]
  rw [hCong, finSum_eq_indicator_val]

private theorem optSomeInd_ite {α : Type} (b : Bool) (x : α) :
    optSomeInd (if b then none else some x) = if b then 0 else 1 := by
  cases b <;> rfl

private theorem indicator_ite_none_some {α : Type} [DecidableEq α] (b : Bool) (x y : α) :
    (if (if b then none else some x) = some y then 1 else 0) =
      if b then 0 else (if x = y then 1 else 0) := by
  cases b
  · change (if (some x : Option α) = some y then 1 else 0) = if x = y then 1 else 0
    by_cases h : x = y
    · subst h; simp only [↓reduceIte]
    · have hNe : (some x : Option α) ≠ some y := fun he => h (Option.some.inj he)
      simp only [hNe, h, ↓reduceIte]
  · rfl

/-- Total surviving runs factor unconditionally as `cardR * viewMaskSurviveCount (phase1Abort spec adv abortPred)`. -/
theorem totalSurvivingRuns_eq {SK Msg Rand CorruptIn : Type} {Q w : Nat}
    (spec : CutTheHashSpec SK Msg Rand CorruptIn Q w)
    (sk : SK) (msg : Msg) (cardR : Nat) (decodeRand : Fin cardR → Rand)
    (adv : RushingAdvStrategy CorruptIn Q w) (hQ : 0 < Q)
    (abortPred : CutTheHashAdvView Q w → Bool) :
    totalSurvivingRuns spec sk msg cardR decodeRand adv hQ abortPred =
      cardR * viewMaskSurviveCount (phase1Abort spec adv abortPred) := by
  have hInner : ∀ rIdx : Fin cardR,
      finSum (phase1MaskCard Q w) (fun mIdx =>
        optSomeInd (execCutTheHashTwoPhase spec sk msg (decodeRand rIdx) adv hQ
          ((enumPhase1Masks Q w).toFun mIdx) abortPred)) = viewMaskSurviveCount (phase1Abort spec adv abortPred) := by
    intro rIdx
    have hPoint :
        finSum (phase1MaskCard Q w) (fun mIdx =>
          optSomeInd (execCutTheHashTwoPhase spec sk msg (decodeRand rIdx) adv hQ
            ((enumPhase1Masks Q w).toFun mIdx) abortPred)) =
        finSum (phase1MaskCard Q w) (fun mIdx =>
          if phase1Abort spec adv abortPred (evalPhase1View spec sk msg (decodeRand rIdx) adv hQ
              ((enumPhase1Masks Q w).toFun mIdx)) then 0 else 1) := by
      apply finSum_congr
      intro mIdx
      unfold execCutTheHashTwoPhase
      exact optSomeInd_ite _ _
    rw [hPoint]
    exact phase1View_sum_invariant spec sk msg (decodeRand rIdx) adv hQ
      (fun v => if phase1Abort spec adv abortPred v then 0 else 1)
  unfold totalSurvivingRuns
  rw [finSum_congr hInner, finSum_const]

/-- When the barrier accepts every contribution, only the transcript predicate
filters runs. This recovers the survivor count for the model without a separate gate. -/
theorem totalSurvivingRuns_open_barrier {SK Msg Rand CorruptIn : Type} {Q w : Nat}
    (spec : CutTheHashSpec SK Msg Rand CorruptIn Q w)
    (sk : SK) (msg : Msg) (cardR : Nat) (decodeRand : Fin cardR → Rand)
    (adv : RushingAdvStrategy CorruptIn Q w) (hQ : 0 < Q)
    (abortPred : CutTheHashAdvView Q w → Bool)
    (accepts : ∀ c, spec.barrier c = true) :
    totalSurvivingRuns spec sk msg cardR decodeRand adv hQ abortPred =
      cardR * viewMaskSurviveCount abortPred := by
  have same : phase1Abort spec adv abortPred = abortPred := by
    funext v
    simp only [phase1Abort, accepts, Bool.not_true, Bool.or_false]
  rw [totalSurvivingRuns_eq, same]

/-- Unnormalized coupling and counting identities. For an empty survivor
set both cross-products vanish. Only the positive-survival form below
defines a conditional distribution. -/

theorem cutTheHash_masked_abort_view_bijection_sd_zero
    {SK Msg Rand CorruptIn : Type} {Q w : Nat}
    (spec : CutTheHashSpec SK Msg Rand CorruptIn Q w)
    (sk₀ sk₁ : SK) (msg₀ msg₁ : Msg) (R₀ R₁ : Rand)
    (cardR : Nat) (decodeRand : Fin cardR → Rand)
    (adv : RushingAdvStrategy CorruptIn Q w) (hQ : 0 < Q)
    (abortPred : CutTheHashAdvView Q w → Bool) :
    let φ := phase1CouplingBijection spec sk₀ msg₀ R₀ sk₁ msg₁ R₁ adv hQ
    let totalSurv := totalSurvivingRuns spec sk₀ msg₀ cardR decodeRand adv hQ abortPred
    (∀ m : CutTheHashPhase1Masks Q w,
      evalPhase1View spec sk₁ msg₁ R₁ adv hQ (φ.toFun m) =
        evalPhase1View spec sk₀ msg₀ R₀ adv hQ m ∧
      abortPred (evalPhase1View spec sk₁ msg₁ R₁ adv hQ (φ.toFun m)) =
        abortPred (evalPhase1View spec sk₀ msg₀ R₀ adv hQ m)) ∧
    totalSurv = cardR * viewMaskSurviveCount (phase1Abort spec adv abortPred) ∧
    (∀ targetSig : BitVec w,
      survivingRealSigCount spec sk₀ msg₀ cardR decodeRand adv hQ abortPred targetSig * cardR =
        idealStandaloneSigCount spec sk₀ msg₀ cardR decodeRand targetSig * totalSurv) ∧
    abortConditionedStatDistNum spec sk₀ msg₀ cardR decodeRand adv hQ abortPred = 0 := by
  intro φ totalSurv
  have hCoupling : ∀ m : CutTheHashPhase1Masks Q w,
      evalPhase1View spec sk₁ msg₁ R₁ adv hQ (φ.toFun m) =
        evalPhase1View spec sk₀ msg₀ R₀ adv hQ m ∧
      abortPred (evalPhase1View spec sk₁ msg₁ R₁ adv hQ (φ.toFun m)) =
        abortPred (evalPhase1View spec sk₀ msg₀ R₀ adv hQ m) := by
    intro m
    have hView : evalPhase1View spec sk₁ msg₁ R₁ adv hQ (φ.toFun m) =
        evalPhase1View spec sk₀ msg₀ R₀ adv hQ m := by
      change (phase1MaskBijection spec sk₁ msg₁ R₁ adv hQ).toFun
        ((phase1MaskBijection spec sk₁ msg₁ R₁ adv hQ).invFun
          ((phase1MaskBijection spec sk₀ msg₀ R₀ adv hQ).toFun m)) =
        (phase1MaskBijection spec sk₀ msg₀ R₀ adv hQ).toFun m
      exact (phase1MaskBijection spec sk₁ msg₁ R₁ adv hQ).right_inv _
    exact ⟨hView, congrArg abortPred hView⟩
  have hTotalEq : totalSurv = cardR * viewMaskSurviveCount (phase1Abort spec adv abortPred) :=
    totalSurvivingRuns_eq spec sk₀ msg₀ cardR decodeRand adv hQ abortPred
  have hSigFactor : ∀ targetSig : BitVec w,
      survivingRealSigCount spec sk₀ msg₀ cardR decodeRand adv hQ abortPred targetSig =
        idealStandaloneSigCount spec sk₀ msg₀ cardR decodeRand targetSig *
          viewMaskSurviveCount (phase1Abort spec adv abortPred) := by
    intro targetSig
    unfold survivingRealSigCount
    have hPerR : ∀ rIdx : Fin cardR,
        finSum (phase1MaskCard Q w) (fun mIdx =>
          if execCutTheHashTwoPhase spec sk₀ msg₀ (decodeRand rIdx) adv hQ
              ((enumPhase1Masks Q w).toFun mIdx) abortPred = some targetSig then 1 else 0) =
        (if spec.finalSignature sk₀ msg₀ (decodeRand rIdx) = targetSig then 1 else 0) *
          viewMaskSurviveCount (phase1Abort spec adv abortPred) := by
      intro rIdx
      by_cases hMatch : spec.finalSignature sk₀ msg₀ (decodeRand rIdx) = targetSig
      · simp only [hMatch, ↓reduceIte, Nat.one_mul]
        have hEqSurv :
            finSum (phase1MaskCard Q w) (fun mIdx =>
              if execCutTheHashTwoPhase spec sk₀ msg₀ (decodeRand rIdx) adv hQ
                  ((enumPhase1Masks Q w).toFun mIdx) abortPred = some targetSig then 1 else 0) =
            finSum (phase1MaskCard Q w) (fun mIdx =>
              if phase1Abort spec adv abortPred (evalPhase1View spec sk₀ msg₀ (decodeRand rIdx) adv hQ
                  ((enumPhase1Masks Q w).toFun mIdx)) then 0 else 1) := by
          apply finSum_congr
          intro mIdx
          rw [execCutTheHashTwoPhase_eq, indicator_ite_none_some, hMatch]
          simp only [↓reduceIte]
        rw [hEqSurv]
        exact phase1View_sum_invariant spec sk₀ msg₀ (decodeRand rIdx) adv hQ
          (fun v => if phase1Abort spec adv abortPred v then 0 else 1)
      · simp only [hMatch, ↓reduceIte, Nat.zero_mul]
        have hZero :
            finSum (phase1MaskCard Q w) (fun mIdx =>
              if execCutTheHashTwoPhase spec sk₀ msg₀ (decodeRand rIdx) adv hQ
                  ((enumPhase1Masks Q w).toFun mIdx) abortPred = some targetSig then 1 else 0) =
            finSum (phase1MaskCard Q w) (fun _ => 0) := by
          apply finSum_congr
          intro mIdx
          rw [execCutTheHashTwoPhase_eq, indicator_ite_none_some]
          simp only [hMatch, ↓reduceIte]
          cases phase1Abort spec adv abortPred (evalPhase1View spec sk₀ msg₀ (decodeRand rIdx) adv hQ
            ((enumPhase1Masks Q w).toFun mIdx)) <;> rfl
        rw [hZero, finSum_const, Nat.mul_zero]
    rw [finSum_congr hPerR, finSum_mul_right]
    rfl
  have hCrossEq : ∀ targetSig : BitVec w,
      survivingRealSigCount spec sk₀ msg₀ cardR decodeRand adv hQ abortPred targetSig * cardR =
        idealStandaloneSigCount spec sk₀ msg₀ cardR decodeRand targetSig * totalSurv := by
    intro targetSig
    rw [hSigFactor targetSig, hTotalEq]
    rw [Nat.mul_assoc, Nat.mul_comm (viewMaskSurviveCount (phase1Abort spec adv abortPred)) cardR, ← Nat.mul_assoc]
  refine ⟨hCoupling, hTotalEq, hCrossEq, ?_⟩
  unfold abortConditionedStatDistNum
  dsimp only
  have hAllZero :
      finSum (2 ^ w) (fun sIdx =>
        let sig := (enumBitVec w).toFun sIdx
        natAbsDiff
          (survivingRealSigCount spec sk₀ msg₀ cardR decodeRand adv hQ abortPred sig * cardR)
          (idealStandaloneSigCount spec sk₀ msg₀ cardR decodeRand sig * totalSurv)) =
      finSum (2 ^ w) (fun _ => 0) := by
    apply finSum_congr
    intro sIdx
    dsimp only
    rw [hCrossEq ((enumBitVec w).toFun sIdx), natAbsDiff_self]
  rw [hAllZero, finSum_const, Nat.mul_zero]

/-- Conditional form of the coupling result. Require a positive denominator before
interpreting the cross-products as equality of conditional probabilities. -/
theorem cutTheHash_masked_abort_view_bijection_sd_zero_of_survival
    {SK Msg Rand CorruptIn : Type} {Q w : Nat}
    (spec : CutTheHashSpec SK Msg Rand CorruptIn Q w)
    (sk₀ sk₁ : SK) (msg₀ msg₁ : Msg) (R₀ R₁ : Rand)
    (cardR : Nat) (decodeRand : Fin cardR → Rand)
    (adv : RushingAdvStrategy CorruptIn Q w) (hQ : 0 < Q)
    (abortPred : CutTheHashAdvView Q w → Bool)
    (hSurvive : 0 < totalSurvivingRuns spec sk₀ msg₀ cardR decodeRand adv hQ abortPred) :
    let φ := phase1CouplingBijection spec sk₀ msg₀ R₀ sk₁ msg₁ R₁ adv hQ
    let totalSurv := totalSurvivingRuns spec sk₀ msg₀ cardR decodeRand adv hQ abortPred
    (∀ m : CutTheHashPhase1Masks Q w,
      evalPhase1View spec sk₁ msg₁ R₁ adv hQ (φ.toFun m) =
        evalPhase1View spec sk₀ msg₀ R₀ adv hQ m ∧
      abortPred (evalPhase1View spec sk₁ msg₁ R₁ adv hQ (φ.toFun m)) =
        abortPred (evalPhase1View spec sk₀ msg₀ R₀ adv hQ m)) ∧
    0 < totalSurv ∧
    totalSurv = cardR * viewMaskSurviveCount (phase1Abort spec adv abortPred) ∧
    (∀ targetSig : BitVec w,
      survivingRealSigCount spec sk₀ msg₀ cardR decodeRand adv hQ abortPred targetSig * cardR =
        idealStandaloneSigCount spec sk₀ msg₀ cardR decodeRand targetSig * totalSurv) ∧
    abortConditionedStatDistNum spec sk₀ msg₀ cardR decodeRand adv hQ abortPred = 0 := by
  have h := cutTheHash_masked_abort_view_bijection_sd_zero spec sk₀ sk₁ msg₀ msg₁ R₀ R₁
    cardR decodeRand adv hQ abortPred
  exact ⟨h.1, hSurvive, h.2⟩

/-- Both denominators are positive when a run survives. The unnormalized counting
identity above also covers empty samples and predicates that always abort. -/
theorem cutTheHash_positive_survival_sd_zero
    {SK Msg Rand CorruptIn : Type} {Q w : Nat}
    (spec : CutTheHashSpec SK Msg Rand CorruptIn Q w) (sk : SK) (msg : Msg)
    (cardR : Nat) (decodeRand : Fin cardR → Rand)
    (adv : RushingAdvStrategy CorruptIn Q w) (hQ : 0 < Q)
    (abortPred : CutTheHashAdvView Q w → Bool)
    (hSurvive : 0 < totalSurvivingRuns spec sk msg cardR decodeRand adv hQ abortPred) :
    0 < cardR ∧ 0 < viewMaskSurviveCount (phase1Abort spec adv abortPred) ∧
    abortConditionedStatDistNum spec sk msg cardR decodeRand adv hQ abortPred = 0 := by
  have hTotal := totalSurvivingRuns_eq spec sk msg cardR decodeRand adv hQ abortPred
  rw [hTotal] at hSurvive
  have hCard : 0 < cardR := Nat.pos_of_ne_zero fun hz => by
    rw [hz, Nat.zero_mul] at hSurvive
    exact Nat.lt_irrefl _ hSurvive
  have hViews : 0 < viewMaskSurviveCount (phase1Abort spec adv abortPred) :=
    Nat.pos_of_ne_zero fun hz => by
      rw [hz, Nat.mul_zero] at hSurvive
      exact Nat.lt_irrefl _ hSurvive
  let r := decodeRand ⟨0, hCard⟩
  exact ⟨hCard, hViews, (cutTheHash_masked_abort_view_bijection_sd_zero spec sk sk msg msg
    r r cardR decodeRand adv hQ abortPred).2.2.2⟩

/-- Exact conditional total variation as a numerator and denominator.
There is no conditioned distribution when every run aborts. -/
@[expose] def cutTheHashConditionalSD {SK Msg Rand CorruptIn : Type} {Q w : Nat}
    (spec : CutTheHashSpec SK Msg Rand CorruptIn Q w) (sk : SK) (msg : Msg)
    (cardR : Nat) (decodeRand : Fin cardR → Rand)
    (adv : RushingAdvStrategy CorruptIn Q w) (hQ : 0 < Q)
    (abortPred : CutTheHashAdvView Q w → Bool) : Option (Nat × Nat) :=
  let surv := totalSurvivingRuns spec sk msg cardR decodeRand adv hQ abortPred
  if 0 < surv then
    some (abortConditionedStatDistNum spec sk msg cardR decodeRand adv hQ abortPred, 2 * cardR * surv)
  else none

theorem cutTheHash_conditional_sd_zero {SK Msg Rand CorruptIn : Type} {Q w : Nat}
    (spec : CutTheHashSpec SK Msg Rand CorruptIn Q w) (sk : SK) (msg : Msg)
    (cardR : Nat) (decodeRand : Fin cardR → Rand)
    (adv : RushingAdvStrategy CorruptIn Q w) (hQ : 0 < Q)
    (abortPred : CutTheHashAdvView Q w → Bool)
    (hSurvive : 0 < totalSurvivingRuns spec sk msg cardR decodeRand adv hQ abortPred) :
    ∃ den, 0 < den ∧ cutTheHashConditionalSD spec sk msg cardR decodeRand adv hQ abortPred =
      some (0,den) := by
  obtain ⟨hc, _, hz⟩ := cutTheHash_positive_survival_sd_zero spec sk msg cardR decodeRand adv hQ
    abortPred hSurvive
  exact ⟨_, Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hc) hSurvive,
    by simp only [cutTheHashConditionalSD, hSurvive, hz, ↓reduceIte]⟩

/-- With a rushing response and a tag-dependent abort, eight of sixteen runs survive.
Both output values occur four times. Positive mass makes the conditional comparison meaningful. -/
theorem cutTheHash_selective_survival_witness :
    let spec : CutTheHashSpec (Fin 2) Unit (Fin 2) (BitVec 1) 2 1 :=
      { wireRingSecret := fun sk _ _ => sk
        wireXorSecret := fun _ _ r c => c ^^^ BitVec.ofNat 1 r.val
        yShareHonest := fun _ _ r c => BitVec.ofNat 1 r.val ^^^ c
        yShareCorrupt := fun _ _ _ c => c
        macShareHonest := fun sk _ _ c => BitVec.ofNat 1 sk.val ^^^ c
        commitHiding := fun y tag => maskBijectionBitVec 1 (y ^^^ tag)
        finalSignature := fun _ _ r => BitVec.ofNat 1 r.val
        barrier := fun _ => true
        committedY := fun _ _ r c => BitVec.ofNat 1 r.val ^^^ c
        authenticatedY := fun _ _ r c => BitVec.ofNat 1 r.val ^^^ c
        commitment_binding := by intros; rfl
        mac_unforgeability := by intros; rfl
        circuit_correct := by
          intro _ _ _ _
          rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] }
    let adv : RushingAdvStrategy (BitVec 1) 2 1 :=
      ⟨fun d => BitVec.ofNat 1 d.val, fun d b => BitVec.ofNat 1 d.val ^^^ b⟩
    let abort : CutTheHashAdvView 2 1 → Bool := fun v => v.commitTag.getLsbD 0
    totalSurvivingRuns spec 0 () 2 id adv (by decide) abort = 8 ∧
    survivingRealSigCount spec 0 () 2 id adv (by decide) abort 0 = 4 ∧
    survivingRealSigCount spec 0 () 2 id adv (by decide) abort 1 = 4 ∧
    abortConditionedStatDistNum spec 0 () 2 id adv (by decide) abort = 0 := by
  intro spec adv abort
  have eight : totalSurvivingRuns spec 0 () 2 id adv (by decide) abort = 8 :=
    (totalSurvivingRuns_open_barrier spec 0 () 2 id adv (by decide) abort (fun _ => rfl)).trans rfl
  have pos : 0 < totalSurvivingRuns spec 0 () 2 id adv (by decide) abort := by rw [eight]; decide
  have h := cutTheHash_masked_abort_view_bijection_sd_zero_of_survival spec 0 1 () () 0 1 2 id adv
    (by decide) abort pos
  refine ⟨eight, ?_, ?_, ?_⟩
  · have hc := h.2.2.2.1 0
    rw [eight] at hc
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hc
  · have hc := h.2.2.2.1 1
    rw [eight] at hc
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hc
  · obtain ⟨_, _, he⟩ := cutTheHash_conditional_sd_zero spec 0 () 2 id adv (by decide) abort pos
    simp only [cutTheHashConditionalSD, pos, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at he
    exact he.1

/-- **Sharpness Falsifier (`tooth_early_open_before_mac_barrier_skews_sd_gt_zero`):**
If Party 0 reveals `yShareHonest` **before** the `MAC-OK` `OpenPermit` barrier, a selective-abort
adversary who aborts whenever bit 0 of `y_0 ^^^ y_1` equals `1` eliminates signature `1` while
keeping all `r = 0` runs — driving the cross-multiplied L1 skew strictly above `0` (`SD > 0`)! -/
theorem tooth_early_open_before_mac_barrier_skews_sd_gt_zero :
    let toySig : Fin 2 → BitVec 2 := fun r => if r.val = 0 then BitVec.ofNat 2 0 else BitVec.ofNat 2 1
    let sk : BitVec 2 := BitVec.ofNat 2 2
    let yH : Fin 2 → BitVec 2 := fun r => toySig r ^^^ sk
    let yC : BitVec 2 := sk
    let leakyExec : Fin 2 → Option (BitVec 2) := fun r =>
      if (yH r ^^^ yC).getLsbD 0 then none else some (yH r ^^^ yC)
    let survTotal := finSum 2 (fun r => optSomeInd (leakyExec r))
    let survSig1 := finSum 2 (fun r => if leakyExec r = some (BitVec.ofNat 2 1) then 1 else 0)
    let idealSig1 := finSum 2 (fun r => if toySig r = BitVec.ofNat 2 1 then 1 else 0)
    0 < survTotal ∧ 0 < natAbsDiff (survSig1 * 2) (idealSig1 * survTotal) := by
  decide

theorem cutTheHash_all_abort_no_survivors {SK Msg Rand CorruptIn : Type} {Q w : Nat}
    (spec : CutTheHashSpec SK Msg Rand CorruptIn Q w)
    (sk : SK) (msg : Msg) (n : Nat) (decode : Fin n → Rand)
    (adv : RushingAdvStrategy CorruptIn Q w) (hQ : 0 < Q) :
    totalSurvivingRuns spec sk msg n decode adv hQ (fun _ => true) = 0 := by
  rw [totalSurvivingRuns_eq]
  simp [viewMaskSurviveCount, phase1Abort, finSum_const]

theorem cutTheHash_all_abort_sd_undefined {SK Msg Rand CorruptIn : Type} {Q w : Nat}
    (spec : CutTheHashSpec SK Msg Rand CorruptIn Q w) (sk : SK) (msg : Msg)
    (n : Nat) (decode : Fin n → Rand) (adv : RushingAdvStrategy CorruptIn Q w) (hQ : 0 < Q) :
    cutTheHashConditionalSD spec sk msg n decode adv hQ (fun _ => true) = none := by
  simp [cutTheHashConditionalSD, cutTheHash_all_abort_no_survivors]

theorem cutTheHash_permit_witness :
    let k : MacKeys Int := ⟨3, fun _ _ _ => 0, fun _ _ _ => 5, fun _ _ _ => (-1,-1)⟩
    let latch := BeltLatchState.init 0 0 default
    let cfg : ThresholdConfig := ⟨1,1⟩
    let run := cutTheHashOpenPermit intRingModel cfg k
    let good : List (MacShare Int) := [⟨0,12,21⟩]
    let bad : List (MacShare Int) := [⟨0,13,21⟩]
    let bad' : List (MacShare Int) := [⟨0,12,22⟩]
    let after := latch.burn default
    run latch 0 default good = (.opened 0 [7],after) ∧
    (run after 0 default good).1 = .aborted ∧
    run latch 0 default bad = (.aborted,latch) ∧ run latch 0 default bad' = (.aborted,latch) := by
  intro k latch cfg run good bad bad' after
  have ok : run latch 0 default good = (.opened 0 [7],after) := rfl
  exact ⟨ok, beltLatch_inside_mpc_prevents_wots_reuse intRingModel cfg k latch after 0 0
    default default [7] good good ok (Nat.le_refl _),
    cutTheHash_openPermit_zero_selective_abort_leak intRingModel cfg k latch 0 default bad bad'
      ⟨_,.head _,rfl⟩ ⟨_,.head _,rfl⟩⟩

/-! ### One preprocessed MAC ceremony

The verifier fixes the ordered (party, affine tag) vector produced by the
authorized circuit for one leaf and digest. A rushing participant supplies
the masked openings and tags. The verifier checks both the frozen vector and
the per-share residuals. Even a second valid codeword cannot replace the first.
The concrete reconstruction below requires a unit MAC multiplier. -/

structure MacCeremony (R : Type) (Q w : Nat) where
  cfg : ThresholdConfig
  keys : MacKeys R
  alphaInv : R
  leaf : Nat
  digest : Hash256
  trustedTags : List (Nat × R)
  pack : R → BitVec w
  ringWire : Fin Q
  xorWire : BitVec w
  companion : BitVec w

namespace MacCeremony

variable {R : Type} {Q w : Nat} (C : CommRingModel R) (p : MacCeremony R Q w)

@[expose] def maskOf (sh : MacShare R) : R := p.keys.mask sh.partyId p.leaf p.digest

@[expose] def unmask (sh : MacShare R) : R := ringSub C sh.maskedOpen (p.maskOf sh)

/-- Internal MPC aggregate prior to opening any individual mask. -/
@[expose] def aggregate (xs : List (MacShare R)) : R :=
  ringSub C ((xs.map MacShare.maskedOpen).foldr C.add C.zero)
    ((xs.map p.maskOf).foldr C.add C.zero)

theorem aggregate_eq_unmasked (xs : List (MacShare R)) :
    p.aggregate C xs = (xs.map (p.unmask C)).foldr C.add C.zero := by
  induction xs with
  | nil => exact C.ringSub_self C.zero
  | cons x xs ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih]
    simp only [aggregate, unmask, List.map_cons, List.foldr_cons, Aurora.Prelude.ringSub,
      Aurora.Prelude.CommRingModel.ringSub, C.ringNeg_add_distrib]
    exact C.add_four_interchange _ _ _ _

@[expose] def decodeTag (t : Nat × R) : R :=
  C.mul p.alphaInv (ringSub C t.2 (p.keys.beta t.1 p.leaf p.digest))

@[expose] def tags (xs : List (MacShare R)) : List (Nat × R) :=
  xs.map fun sh => (sh.partyId, sh.macTag)

@[expose] def reconstructed : BitVec w :=
  p.pack ((p.trustedTags.map (p.decodeTag C)).foldr C.add C.zero)

variable [DecidableEq R]

private theorem unmask_eq_decode (unit : C.mul p.alphaInv p.keys.alpha = C.one)
    (sh : MacShare R) (ok : verifyMacShare C p.keys p.leaf p.digest sh = true) :
    p.unmask C sh = p.decodeTag C (sh.partyId, sh.macTag) := by
  simp only [verifyMacShare, decide_eq_true_eq] at ok
  have ht := (blinded_residual_zero_iff C _ _ _ ok.1).mp ok.2
  unfold itMacMaskedCheckResidual Aurora.Prelude.ringSub Aurora.Prelude.CommRingModel.ringSub at ht
  have tag := C.neg_unique ht
  rw [C.neg_neg] at tag
  dsimp only [unmask, maskOf, decodeTag, Aurora.Prelude.ringSub, Aurora.Prelude.CommRingModel.ringSub]
  rw [tag]
  rw [C.add_assoc, C.add_comm (p.keys.beta _ _ _), C.add_assoc _ (p.keys.beta _ _ _),
      C.add_right_neg, C.add_zero, ← C.ringMul_neg_right, ← C.left_distrib,
      ← C.mul_assoc, unit, C.one_mul]

/-- Equality in the full ring, before packing or truncation. -/
theorem accepted_values (unit : C.mul p.alphaInv p.keys.alpha = C.one)
    (xs : List (MacShare R)) (freeze : tags xs = p.trustedTags)
    (ok : verifyAllMacShares C p.keys p.leaf p.digest xs = true) :
    xs.map (p.unmask C) = p.trustedTags.map (p.decodeTag C) := by
  rw [← freeze, tags, List.map_map]
  exact List.map_congr_left fun sh hm =>
    p.unmask_eq_decode C unit sh (List.all_eq_true.mp ok sh hm)

/-- Fix one message, since the executable MAC schedule and frozen tags are
indexed by its digest. The private input comprises both Beaver circuit wires.
The randomizer selects the complementary XOR share. It can have any finite
distribution supplied by the signer's decoder. The concrete runner below
uses the wires and share selected by the provisioned ceremony. -/
@[expose] def spec (unit : C.mul p.alphaInv p.keys.alpha = C.one) (s : BeltLatchState) :
    CutTheHashSpec (Fin Q × BitVec w) Unit (BitVec w) (List (MacShare R)) Q w where
  wireRingSecret := fun key _ _ => key.1
  wireXorSecret := fun key _ _ _ => key.2
  yShareHonest := fun _ _ _ xs => p.pack ((xs.map (p.unmask C)).foldr C.add C.zero)
  yShareCorrupt := fun _ _ r _ => r
  macShareHonest := fun _ _ _ xs => p.pack ((xs.map MacShare.macTag).foldr C.add C.zero)
  commitHiding := fun y tag => maskBijectionBitVec w (y ^^^ tag)
  finalSignature := fun _ _ r => p.reconstructed C ^^^ r
  barrier := fun xs => decide (tags xs = p.trustedTags) &&
    cutTheHashBarrier C p.cfg p.keys s p.leaf p.digest xs
  committedY := fun _ _ _ xs => p.pack (p.aggregate C xs)
  authenticatedY := fun _ _ _ _ => p.reconstructed C
  commitment_binding := by
    intro _ _ _ xs _
    rw [p.aggregate_eq_unmasked C xs]
  mac_unforgeability := by
    intro _ _ _ xs ok
    have h := Bool.and_eq_true_iff.mp ok
    rw [p.aggregate_eq_unmasked C xs, p.accepted_values C unit xs
      (of_decide_eq_true h.1) (Bool.and_eq_true_iff.mp h.2).2]
    rfl
  circuit_correct := by intros; rfl

theorem committedY_eq_opened (unit : C.mul p.alphaInv p.keys.alpha = C.one)
    (s s' : BeltLatchState) (xs : List (MacShare R)) (values : List R)
    (ok : cutTheHashOpenPermit C p.cfg p.keys s p.leaf p.digest xs = (.opened p.leaf values, s')) :
    (p.spec C unit s).committedY (p.ringWire, p.xorWire) () p.companion xs = p.pack (values.foldr C.add C.zero) := by
  rw [(cutTheHash_opened_spec C p.cfg p.keys s s' p.leaf p.digest xs values ok).2.2.2]
  exact congrArg p.pack (p.aggregate_eq_unmasked C xs)

/-- Release uses the values actually returned by the durable permit. -/
@[expose] def run (unit : C.mul p.alphaInv p.keys.alpha = C.one) (s : BeltLatchState)
    (adv : RushingAdvStrategy (List (MacShare R)) Q w) (hQ : 0 < Q)
    (m : CutTheHashPhase1Masks Q w) (abort : CutTheHashAdvView Q w → Bool) :
    Option (BitVec w) × BeltLatchState :=
  let view := evalPhase1View (p.spec C unit s) (p.ringWire, p.xorWire) () p.companion adv hQ m
  let xs := corruptContribution adv view
  if abort view || !decide (tags xs = p.trustedTags) then (none, s)
  else
    match cutTheHashOpenPermit C p.cfg p.keys s p.leaf p.digest xs with
    | (.aborted, s') => (none, s')
    | (.opened _ vals, s') => (some (p.pack (vals.foldr C.add C.zero) ^^^ p.companion), s')

theorem run_eq (unit : C.mul p.alphaInv p.keys.alpha = C.one) (s : BeltLatchState)
    (adv : RushingAdvStrategy (List (MacShare R)) Q w) (hQ : 0 < Q)
    (m : CutTheHashPhase1Masks Q w) (abort : CutTheHashAdvView Q w → Bool) :
    let out := execCutTheHashTwoPhase (p.spec C unit s) (p.ringWire, p.xorWire) () p.companion adv hQ m abort
    p.run C unit s adv hQ m abort = (out, if out.isSome then s.burn p.digest else s) := by
  unfold run execCutTheHashTwoPhase
  dsimp only
  unfold phase1Abort cutTheHashOpenPermit
  generalize evalPhase1View (p.spec C unit s) (p.ringWire, p.xorWire) () p.companion adv hQ m = v
  generalize corruptContribution adv v = xs
  have gate : (p.spec C unit s).barrier xs = (decide (tags xs = p.trustedTags) &&
      cutTheHashBarrier C p.cfg p.keys s p.leaf p.digest xs) := rfl
  rw [gate]
  cases abort v <;> cases decide (tags xs = p.trustedTags) <;>
    cases cutTheHashBarrier C p.cfg p.keys s p.leaf p.digest xs <;> rfl

/-- The signature returned by the stateful runner is the authorized
reconstruction. Its new checkpoint independently rules out a second release
of this leaf (or any earlier one) throughout every subsequent crash trace,
including traces with a different set of one-time MAC keys. -/
theorem release_durable (unit : C.mul p.alphaInv p.keys.alpha = C.one)
    (s s' : BeltLatchState) (adv : RushingAdvStrategy (List (MacShare R)) Q w) (hQ : 0 < Q)
    (m : CutTheHashPhase1Masks Q w) (abort : CutTheHashAdvView Q w → Bool) (sig : BitVec w)
    (ok : p.run C unit s adv hQ m abort = (some sig, s')) :
    sig = p.reconstructed C ^^^ p.companion ∧ s'.wal.anchorGen = p.leaf + 1 ∧
    s'.ready = true ∧ ∀ cfg keys es i, i ∈ (runBelt C cfg keys s' es).1 → p.leaf < i := by
  rw [p.run_eq C unit s adv hQ m abort] at ok
  rw [execCutTheHashTwoPhase_eq] at ok
  split at ok
  · cases (Prod.mk.inj ok).1
  · rename_i pass
    simp only [phase1Abort, Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at pass
    have gate := (Bool.and_eq_true_iff.mp pass.2).2
    simp only [cutTheHashBarrier, Bool.and_eq_true, beq_iff_eq] at gate
    obtain ⟨hsig, hs⟩ := Prod.mk.inj ok
    subst s'
    refine ⟨(Option.some.inj hsig).symm, congrArg Nat.succ gate.1.1.2.symm, gate.1.2, ?_⟩
    intro cfg keys es i mem
    rw [gate.1.1.2]
    exact (no_leaf_double_sign_across_crash C cfg keys _ es).2 i mem

end MacCeremony

namespace MacCeremony

/-- The reconstructed signature is exactly one profile's worth of bits.
The serializer preserves every bit, including leading zero octets. -/
@[expose] def wireBytes (profile : JortsProfile) (sig : BitVec (8 * profile.wireBytes)) : ByteArray :=
  (leBytes profile.wireBytes sig.toNat).toByteArray

theorem wireBytes_exact (profile : JortsProfile) (sig : BitVec (8 * profile.wireBytes)) :
    (wireBytes profile sig).size = profile.wireBytes ∧
    (wireBytes profile sig).data.toList.foldr (fun b acc => b.toNat + 256 * acc) 0 = sig.toNat := by
  rw [wireBytes, List.size_toByteArray, leBytes_length, List.toList_data_toByteArray]
  refine ⟨rfl, leBytes_read _ _ ?_⟩
  have h := sig.isLt
  rw [Nat.pow_mul] at h
  exact h

variable {R : Type} [DecidableEq R] {Q : Nat} (C : CommRingModel R)
    (profile : JortsProfile) (p : MacCeremony R Q (8 * profile.wireBytes))

/-- Verify the reconstructed signature under the provisioned profile and key.
After an opening even a rejected signature consumes the durable reservation. -/
@[expose] def runJorts (unit : C.mul p.alphaInv p.keys.alpha = C.one) (s : BeltLatchState)
    (seed root : ByteArray) (adv : RushingAdvStrategy (List (MacShare R)) Q (8 * profile.wireBytes))
    (hQ : 0 < Q) (m : CutTheHashPhase1Masks Q (8 * profile.wireBytes))
    (abort : CutTheHashAdvView Q (8 * profile.wireBytes) → Bool) :
    Option ByteArray × BeltLatchState :=
  let (out, next) := p.run C unit s adv hQ m abort
  let accepted := (out.map (wireBytes profile)).filter fun sig =>
    (jortsWireLeaf profile sig).toNat == p.leaf &&
      verifyJortsKeccakWire profile seed root p.digest sig
  (accepted, next)

theorem runJorts_verified (unit : C.mul p.alphaInv p.keys.alpha = C.one) (s s' : BeltLatchState)
    (seed root sig : ByteArray) (adv : RushingAdvStrategy (List (MacShare R)) Q (8 * profile.wireBytes))
    (hQ : 0 < Q) (m : CutTheHashPhase1Masks Q (8 * profile.wireBytes))
    (abort : CutTheHashAdvView Q (8 * profile.wireBytes) → Bool)
    (ok : p.runJorts C profile unit s seed root adv hQ m abort = (some sig, s')) :
    sig = wireBytes profile (p.reconstructed C ^^^ p.companion) ∧
    verifyJortsKeccakWire profile seed root p.digest sig = true ∧
    (jortsWireLeaf profile sig).toNat = p.leaf ∧ p.leaf < 2 ^ profile.height ∧
    s'.wal.anchorGen = p.leaf + 1 ∧
    ∀ cfg keys es i, i ∈ (runBelt C cfg keys s' es).1 → p.leaf < i := by
  unfold runJorts at ok
  cases runOk : p.run C unit s adv hQ m abort with
  | mk out next =>
    rw [runOk] at ok
    obtain ⟨filter, rfl⟩ := Prod.mk.inj ok
    obtain ⟨bytes, check⟩ := Option.filter_eq_some_iff.mp filter
    obtain ⟨leaf, verified⟩ := Bool.and_eq_true_iff.mp check
    have leafEq := eq_of_beq leaf
    cases out with
    | none => cases bytes
    | some bits =>
      obtain ⟨recon, anchor, _, future⟩ := p.release_durable C unit s next adv hQ m abort bits runOk
      refine ⟨(Option.some.inj bytes).symm.trans (congrArg (wireBytes profile) recon),
        verified, leafEq, ?_, anchor, future⟩
      rw [← leafEq]
      exact (jorts_wire_accepted _ _ _ _ _ verified).2.1

/-- A post-opening verification failure withholds the packet but cannot
roll back its leaf, even when the caller immediately restarts the device. -/
theorem runJorts_rejected_burn (unit : C.mul p.alphaInv p.keys.alpha = C.one)
    (s s' : BeltLatchState) (seed root : ByteArray) (bits : BitVec (8 * profile.wireBytes))
    (adv : RushingAdvStrategy (List (MacShare R)) Q (8 * profile.wireBytes))
    (hQ : 0 < Q) (m : CutTheHashPhase1Masks Q (8 * profile.wireBytes))
    (abort : CutTheHashAdvView Q (8 * profile.wireBytes) → Bool)
    (opened : p.run C unit s adv hQ m abort = (some bits, s'))
    (reject : verifyJortsKeccakWire profile seed root p.digest (wireBytes profile bits) = false) :
    p.runJorts C profile unit s seed root adv hQ m abort = (none, s') ∧
    ∀ mode cfg keys es i, i ∈ (runBelt C cfg keys (s'.crash mode) es).1 → p.leaf < i := by
  constructor
  · simp only [runJorts, opened, Option.map_some, Option.filter, reject, Bool.and_false]
    rfl
  · intro mode cfg keys es i mem
    have floor := (no_leaf_double_sign_across_crash C cfg keys (s'.crash mode) es).2 i mem
    rw [BeltLatchState.crash_anchor, (p.release_durable C unit s s' adv hQ m abort bits opened).2.1]
      at floor
    exact floor

end MacCeremony

theorem cutTheHash_post_open_witness :
    let k : MacKeys Int := ⟨-1, fun _ _ _ => 10, fun _ _ _ => 5, fun _ _ _ => (1,1)⟩
    let p : MacCeremony Int 2 8 :=
      ⟨⟨2,3⟩, k, -1, 0, default, [(0,3),(2,0)], fun v => BitVec.ofNat 8 v.toNat, 1, 9, 3⟩
    let latch := BeltLatchState.init 0 0 default
    let execute := fun xs => p.run intRingModel (by decide) latch (.const xs) (by decide)
      ⟨1,0,1⟩ (fun _ => false)
    execute [⟨0,12,3⟩, ⟨2,15,0⟩] = (some 18, latch.burn default) ∧
    execute [⟨0,13,3⟩, ⟨2,15,0⟩] = (none, latch) ∧
    execute [⟨0,13,2⟩, ⟨2,15,0⟩] = (none, latch) := by
  exact ⟨rfl, rfl, rfl⟩

end Aurora.Protocol.CustodyAndSettlement
end
