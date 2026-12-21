module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.MBP

public section
namespace Aurora.Protocol.CustodyAndSettlement

open Aurora.Proof.MBP
open Aurora.Prelude (Hash256)

/-! ## 1. `Cut-the-Hash` Threshold PQ Custody + `OpenPermit` (`SD = 0`) -/

/-- General `(t, N)` threshold quorum configuration (`1 ≤ t ≤ N`). -/
structure ThresholdConfig where
  threshold    : Nat
  totalParties : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Valid general threshold configuration check (`1 ≤ t ∧ t ≤ N`). -/
@[expose] def ThresholdConfig.valid (cfg : ThresholdConfig) : Bool :=
  decide (1 ≤ cfg.threshold ∧ cfg.threshold ≤ cfg.totalParties)

/-! The leaf ledger specializes the alternating snapshot protocol of
`CeremonyAtomicityAndAbort` §1. One durable generation burns exactly one leaf.
The generation is the next unused index. Authentication covers the whole slot,
including its lair and generation. The external checkpoint is outside the disk's
rollback domain. A lost checkpoint or MAC forgery is outside the crash model. -/

structure WalSlot where
  lairId : Nat
  generation : Nat
  headDigest : Hash256
  macValid : Bool
  deriving DecidableEq, Repr, Inhabited

structure TwoSlotWal where
  slotEven : Option WalSlot
  slotOdd : Option WalSlot
  anchorGen : Nat
  volatileStage : Option WalSlot
  deriving DecidableEq, Repr, Inhabited

namespace TwoSlotWal

/-- A completed write and a torn write both replace only the target parity. -/
@[expose] def writeSlot (wal : TwoSlotWal) (s : WalSlot) : TwoSlotWal :=
  if s.generation % 2 = 0 then { wal with slotEven := some s, volatileStage := none }
  else { wal with slotOdd := some s, volatileStage := none }

@[expose] def init (lair leaf : Nat) (digest : Hash256) : TwoSlotWal :=
  writeSlot ⟨none, none, leaf, none⟩ ⟨lair, leaf, digest, true⟩

@[expose] def usable (lair parity : Nat) (slot : Option WalSlot) : Option WalSlot :=
  slot.filter fun s => s.macValid && s.lairId == lair && s.generation % 2 == parity

/-- Recover the newest authentic snapshot or fail closed. Applying the minimum
generation test after the maximum is equivalent to checking both slots first. -/
@[expose] def recover (wal : TwoSlotWal) (lair : Nat) : Option WalSlot :=
  let best := match usable lair 0 wal.slotEven, usable lair 1 wal.slotOdd with
    | some a, some b => if a.generation ≤ b.generation then some b else some a
    | some a, none => some a
    | none, some b => some b
    | none, none => none
  best.filter fun s => decide (wal.anchorGen ≤ s.generation)

theorem recover_above_anchor (w : TwoSlotWal) (lair : Nat) (s : WalSlot)
    (ok : w.recover lair = some s) : w.anchorGen ≤ s.generation := by
  unfold recover at ok
  exact of_decide_eq_true (Option.filter_eq_some_iff.mp ok).2

@[expose] def flush (w : TwoSlotWal) (complete : Bool) : TwoSlotWal :=
  match w.volatileStage with
  | none => w
  | some s => w.writeSlot {s with macValid := complete}

@[expose] def invalidate (w : TwoSlotWal) (g : Nat) : TwoSlotWal :=
  if g % 2 = 0 then { w with slotEven := none, volatileStage := none }
  else { w with slotOdd := none, volatileStage := none }

theorem flush_anchor (w : TwoSlotWal) (b : Bool) : (w.flush b).anchorGen = w.anchorGen := by
  unfold flush
  split
  · rfl
  · unfold writeSlot
    split <;> rfl

end TwoSlotWal

/-- The first three fields cache the opened header. The actual authority for
release remains the durable log. Only provisioning initializes a fresh log. -/
structure BeltLatchState where
  lairId : Nat
  nextLeafIdx : Nat
  headDigest : Hash256
  wal : TwoSlotWal := TwoSlotWal.init lairId nextLeafIdx headDigest
  deriving DecidableEq, Repr, Inhabited

inductive WalCrashBehavior where
  | dropVolatile | tornInactiveWrite | flushedBeforePowerLoss | tornActiveSlot | idleSlotDamaged
  deriving DecidableEq, Repr

namespace BeltLatchState

@[expose] def init (lair leaf : Nat) (digest : Hash256) : BeltLatchState :=
  { lairId := lair, nextLeafIdx := leaf, headDigest := digest }

/-- A stale cache, an unfinished write and the absence of a usable slot all
block signing. Recovery has no fallback to the provisioning state. -/
@[expose] def ready (s : BeltLatchState) : Bool :=
  s.wal.volatileStage.isNone &&
    match s.wal.recover s.lairId with
    | none => false
    | some t => (decide (t.headDigest.w0 = s.headDigest.w0) && decide (t.headDigest.w1 = s.headDigest.w1) &&
        decide (t.headDigest.w2 = s.headDigest.w2) && decide (t.headDigest.w3 = s.headDigest.w3)) &&
        t.generation == s.nextLeafIdx

theorem ready_anchor (s : BeltLatchState) (h : s.ready = true) : s.wal.anchorGen ≤ s.nextLeafIdx := by
  unfold ready at h
  cases r : s.wal.recover s.lairId with
  | none => simp [r] at h
  | some t =>
    rw [r] at h
    have e : t.generation = s.nextLeafIdx :=
      eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2
    rw [← e]
    exact s.wal.recover_above_anchor s.lairId t r

@[expose] def stage (s : BeltLatchState) (digest : Hash256) : BeltLatchState :=
  { s with wal := { s.wal with
      volatileStage := some ⟨s.lairId, s.nextLeafIdx + 1, digest, true⟩ } }

@[expose] def flush (s : BeltLatchState) : BeltLatchState :=
  { s with wal := s.wal.flush true }

/-- Successful storage path. Power cuts before this checkpoint are separate
transitions below. The release barrier additionally verifies read-back. -/
@[expose] def burn (s : BeltLatchState) (digest : Hash256) : BeltLatchState :=
  let disk := (s.stage digest).flush.wal
  { s with nextLeafIdx := s.nextLeafIdx + 1, headDigest := digest,
           wal := { disk with anchorGen := s.nextLeafIdx + 1 } }

/-- A damaged active slot may disclose an older, uncheckpointed snapshot to
recovery. If no usable snapshot remains, the stale cache cannot pass `ready`. -/
@[expose] def crash (s : BeltLatchState) (mode : WalCrashBehavior) : BeltLatchState :=
  let active := (s.wal.recover s.lairId).getD ⟨s.lairId, s.nextLeafIdx, s.headDigest, false⟩
  let disk := match mode with
    | .dropVolatile => { s.wal with volatileStage := none }
    | .tornInactiveWrite => s.wal.flush false
    | .flushedBeforePowerLoss => s.wal.flush true
    | .tornActiveSlot => s.wal.invalidate active.generation
    | .idleSlotDamaged => s.wal.invalidate (active.generation + 1)
  match disk.recover s.lairId with
  | none => { s with wal := disk }
  | some p => { s with wal := disk, nextLeafIdx := p.generation, headDigest := p.headDigest }

theorem crash_anchor (s : BeltLatchState) (mode : WalCrashBehavior) :
    (s.crash mode).wal.anchorGen = s.wal.anchorGen := by
  have inv (g : Nat) : (s.wal.invalidate g).anchorGen = s.wal.anchorGen := by
    unfold TwoSlotWal.invalidate
    split <;> rfl
  unfold crash
  dsimp only
  cases mode <;> split <;> first | rfl | exact s.wal.flush_anchor _ | exact inv _

end BeltLatchState

/-! ### 1.1 Cryptographic 2-Phase `OpenPermit`, Information-Theoretic Affine MAC, & Uniform Mask Bijection (`SD = 0`) -/

/-- Compute affine information-theoretic MAC tag `τ = α · s + β` over `CommRingModel R`. -/
@[expose] def itMacComputeTag {R : Type} (C : CommRingModel R) (alpha beta share : R) : R :=
  C.add (C.mul alpha share) beta

/-- Phase-1 `OpenPermit` masked MAC check residual computed **before** unmasking pad `r`:
given masked broadcast `m = s + r (+ e_val)`, tag `τ = α · s + β (+ e_mac)`, and pre-masked
verifier offset `β_mask = β - α · r`, computes `τ - (α · m + β_mask)`. -/
@[expose] def itMacMaskedCheckResidual {R : Type} (C : CommRingModel R)
    (alpha betaMask maskedVal macTag : R) : R :=
  ringSub C macTag (C.add (C.mul alpha maskedVal) betaMask)

/-- **Information-Theoretic Affine MAC Phase-1 Masked Check Residual (`itMac_phase1_masked_check_exact_residual`):**
Checking the MAC equation on the masked opening `m = s + r + e_val` using the pre-masked key
offset `β_mask = β - α · r` yields `e_mac - α · e_val` identically — revealing zero bits of the
honest secret share `s` or uniform pad `r`, and equaling `0` on honest shares (`e_val = e_mac = 0`). -/
theorem itMac_phase1_masked_check_exact_residual {R : Type} (C : CommRingModel R)
    (alpha beta s r eVal eMac : R) :
    let betaMask := ringSub C beta (C.mul alpha r)
    let maskedVal := C.add (C.add s r) eVal
    let macTag := C.add (itMacComputeTag C alpha beta s) eMac
    itMacMaskedCheckResidual C alpha betaMask maskedVal macTag =
      ringSub C eMac (C.mul alpha eVal) := by
  dsimp only [itMacMaskedCheckResidual, itMacComputeTag, Aurora.Prelude.ringSub, Aurora.Prelude.CommRingModel.ringSub]
  have hExpand :
      C.add (C.mul alpha (C.add (C.add s r) eVal)) (C.add beta (C.neg (C.mul alpha r))) =
      C.add (C.add (C.mul alpha s) beta) (C.mul alpha eVal) := by
    rw [C.left_distrib, C.left_distrib]
    calc C.add (C.add (C.add (C.mul alpha s) (C.mul alpha r)) (C.mul alpha eVal))
               (C.add beta (C.neg (C.mul alpha r)))
        = C.add (C.add (C.add (C.mul alpha s) (C.mul alpha r)) beta)
                (C.add (C.mul alpha eVal) (C.neg (C.mul alpha r))) :=
          C.add_four_interchange _ _ _ _
      _ = C.add (C.add (C.mul alpha s) (C.add (C.mul alpha r) beta))
                (C.add (C.neg (C.mul alpha r)) (C.mul alpha eVal)) := by
          rw [C.add_assoc (C.mul alpha s), C.add_comm (C.mul alpha eVal)]
      _ = C.add (C.add (C.mul alpha s) (C.add beta (C.mul alpha r)))
                (C.add (C.neg (C.mul alpha r)) (C.mul alpha eVal)) := by
          rw [C.add_comm (C.mul alpha r) beta]
      _ = C.add (C.add (C.add (C.mul alpha s) beta) (C.mul alpha r))
                (C.add (C.neg (C.mul alpha r)) (C.mul alpha eVal)) := by
          rw [← C.add_assoc (C.mul alpha s) beta (C.mul alpha r)]
      _ = C.add (C.add (C.mul alpha s) beta)
                (C.add (C.mul alpha r) (C.add (C.neg (C.mul alpha r)) (C.mul alpha eVal))) := by
          rw [C.add_assoc]
      _ = C.add (C.add (C.mul alpha s) beta)
                (C.add (C.add (C.mul alpha r) (C.neg (C.mul alpha r))) (C.mul alpha eVal)) := by
          rw [← C.add_assoc (C.mul alpha r)]
      _ = C.add (C.add (C.mul alpha s) beta) (C.mul alpha eVal) := by
          rw [C.add_right_neg, C.zero_add]
  rw [hExpand, C.ringNeg_add_distrib]
  calc C.add (C.add (C.add (C.mul alpha s) beta) eMac)
             (C.add (C.neg (C.add (C.mul alpha s) beta)) (C.neg (C.mul alpha eVal)))
      = C.add (C.add (C.add (C.mul alpha s) beta) (C.neg (C.add (C.mul alpha s) beta)))
              (C.add eMac (C.neg (C.mul alpha eVal))) :=
        C.add_four_interchange _ _ _ _
    _ = C.add C.zero (C.add eMac (C.neg (C.mul alpha eVal))) := by rw [C.add_right_neg]
    _ = C.add eMac (C.neg (C.mul alpha eVal)) := C.zero_add _

/-- The wire contains only the masked value and its affine tag. -/
structure MacShare (R : Type) where
  partyId : Nat
  maskedOpen : R
  macTag : R
  deriving DecidableEq

/-- Verifier-only preprocessing. Use independent one-time offsets and masks for
each (party, leaf, message) and a fresh random unit for every zero test. -/
structure MacKeys (R : Type) where
  alpha : R
  beta : Nat → Nat → Hash256 → R
  mask : Nat → Nat → Hash256 → R
  blind : Nat → Nat → Hash256 → R × R

/-- The tuple indexes a one-time affine key without truncating either index.
Only the zero-test bit escapes the MPC. Even in rings with zero divisors
the verifier checks the blinder's inverse before accepting. -/
@[expose] def verifyMacShare {R : Type} [DecidableEq R] (C : CommRingModel R)
    (keys : MacKeys R) (leaf : Nat) (msg : Hash256) (sh : MacShare R) : Bool :=
  let (r, ri) := keys.blind sh.partyId leaf msg
  let offset := ringSub C (keys.beta sh.partyId leaf msg)
    (C.mul keys.alpha (keys.mask sh.partyId leaf msg))
  let residual := itMacMaskedCheckResidual C keys.alpha offset sh.maskedOpen sh.macTag
  decide (C.mul ri r = C.one ∧ C.mul r residual = C.zero)

theorem blinded_residual_zero_iff {R : Type} (C : CommRingModel R) (r ri d : R)
    (hu : C.mul ri r = C.one) : C.mul r d = C.zero ↔ d = C.zero := by
  constructor
  · intro h
    have t := congrArg (C.mul ri) h
    rwa [← C.mul_assoc, hu, C.one_mul, C.mul_zero] at t
  · intro h
    rw [h, C.mul_zero]

@[expose] def verifyAllMacShares {R : Type} [DecidableEq R] (C : CommRingModel R)
    (keys : MacKeys R) (leaf : Nat) (msg : Hash256) (shares : List (MacShare R)) : Bool :=
  shares.all (verifyMacShare C keys leaf msg)

inductive OpenPermitView (R : Type) where
  | aborted
  | opened (leafIdx : Nat) (revealedShares : List R)
  deriving DecidableEq

@[expose] def quorumOk {R : Type} (cfg : ThresholdConfig) (shares : List (MacShare R)) : Bool :=
  cfg.valid && decide (cfg.threshold ≤ shares.length) &&
    decide (shares.map MacShare.partyId).Nodup &&
    shares.all (fun sh => decide (sh.partyId < cfg.totalParties))

@[expose] def cutTheHashBarrier {R : Type} [DecidableEq R] (C : CommRingModel R)
    (cfg : ThresholdConfig) (keys : MacKeys R) (latch : BeltLatchState)
    (leaf : Nat) (msg : Hash256) (shares : List (MacShare R)) : Bool :=
  quorumOk cfg shares && latch.ready && (leaf == latch.nextLeafIdx) &&
    (latch.burn msg).ready && verifyAllMacShares C keys leaf msg shares

@[expose] def cutTheHashOpenPermit {R : Type} [DecidableEq R] (C : CommRingModel R)
    (cfg : ThresholdConfig) (keys : MacKeys R) (latch : BeltLatchState)
    (leaf : Nat) (msg : Hash256) (shares : List (MacShare R)) :
    OpenPermitView R × BeltLatchState :=
  if cutTheHashBarrier C cfg keys latch leaf msg shares then
    (.opened leaf (shares.map fun sh =>
       ringSub C sh.maskedOpen (keys.mask sh.partyId leaf msg)),
     latch.burn msg)
  else (.aborted, latch)

/-- Every accepted collection has a genuine quorum. Each blinded
residual must already have been zero before multiplication. -/
theorem cutTheHash_opened_spec {R : Type} [DecidableEq R] (C : CommRingModel R)
    (cfg : ThresholdConfig) (keys : MacKeys R) (latch latch' : BeltLatchState)
    (leaf : Nat) (msg : Hash256) (shares : List (MacShare R)) (values : List R)
    (h : cutTheHashOpenPermit C cfg keys latch leaf msg shares = (.opened leaf values, latch')) :
    (shares.map MacShare.partyId).Nodup ∧ cfg.threshold ≤ shares.length ∧
    (∀ sh ∈ shares, sh.partyId < cfg.totalParties ∧
      itMacMaskedCheckResidual C keys.alpha
        (ringSub C (keys.beta sh.partyId leaf msg) (C.mul keys.alpha (keys.mask sh.partyId leaf msg)))
        sh.maskedOpen sh.macTag = C.zero) ∧
    values = shares.map (fun sh => ringSub C sh.maskedOpen (keys.mask sh.partyId leaf msg)) := by
  unfold cutTheHashOpenPermit at h
  split at h
  · rename_i ok
    simp only [cutTheHashBarrier, quorumOk, verifyAllMacShares, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨_, ht⟩, hn⟩, hr⟩, _⟩, _⟩, _⟩, hm⟩ := ok
    refine ⟨hn, ht, ?_, ?_⟩
    · intro sh hs
      have ha := hm sh hs
      simp only [verifyMacShare, decide_eq_true_eq] at ha
      exact ⟨hr sh hs, (blinded_residual_zero_iff C _ _ _ ha.1).mp ha.2⟩
    · exact (OpenPermitView.opened.inj (Prod.mk.inj h).1).2.symm
  · cases (Prod.mk.inj h).1

theorem cutTheHash_duplicate_quorum_rejected {R : Type} [DecidableEq R] (C : CommRingModel R)
    (n : Nat) (keys : MacKeys R) (latch : BeltLatchState)
    (leaf : Nat) (msg : Hash256) (sh : MacShare R) :
    cutTheHashOpenPermit C ⟨3,n⟩ keys latch leaf msg (List.replicate 3 sh) = (.aborted, latch) := by
  change cutTheHashOpenPermit C ⟨3,n⟩ keys latch leaf msg [sh,sh,sh] = _
  unfold cutTheHashOpenPermit
  split
  · rename_i ok
    simp only [cutTheHashBarrier, quorumOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact False.elim ((List.nodup_cons.mp ok.1.1.1.1.1.2).1 List.mem_cons_self)
  · rfl

theorem cutTheHash_openPermit_zero_selective_abort_leak {R : Type} [DecidableEq R]
    (C : CommRingModel R) (cfg : ThresholdConfig) (keys : MacKeys R) (latch : BeltLatchState)
    (leaf : Nat) (msg : Hash256) (xs ys : List (MacShare R))
    (hx : ∃ sh ∈ xs, verifyMacShare C keys leaf msg sh = false)
    (hy : ∃ sh ∈ ys, verifyMacShare C keys leaf msg sh = false) :
    cutTheHashOpenPermit C cfg keys latch leaf msg xs = (.aborted, latch) ∧
    cutTheHashOpenPermit C cfg keys latch leaf msg ys = (.aborted, latch) := by
  have abort : ∀ zs : List (MacShare R), (∃ sh ∈ zs, verifyMacShare C keys leaf msg sh = false) →
      cutTheHashOpenPermit C cfg keys latch leaf msg zs = (.aborted, latch) := by
    rintro zs ⟨sh, hm, hf⟩
    unfold cutTheHashOpenPermit
    split
    · rename_i h
      unfold cutTheHashBarrier at h
      have ht := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 sh hm
      rw [hf] at ht
      contradiction
    · rfl
  exact ⟨abort xs hx, abort ys hy⟩

theorem beltLatch_inside_mpc_prevents_wots_reuse {R : Type} [DecidableEq R]
    (C : CommRingModel R) (cfg : ThresholdConfig) (keys : MacKeys R)
    (latch latch' : BeltLatchState) (leaf idx : Nat) (msg msg' : Hash256)
    (revealed : List R) (xs ys : List (MacShare R))
    (hOpen : cutTheHashOpenPermit C cfg keys latch leaf msg xs = (.opened leaf revealed, latch'))
    (hLe : idx ≤ leaf) :
    (cutTheHashOpenPermit C cfg keys latch' idx msg' ys).1 = .aborted := by
  unfold cutTheHashOpenPermit at *
  split at hOpen
  · rename_i h
    simp only [cutTheHashBarrier, Bool.and_eq_true, beq_iff_eq] at h
    have he := (Prod.mk.inj hOpen).2
    subst latch'
    have lt : idx < latch.nextLeafIdx + 1 :=
      Nat.lt_succ_of_le (Nat.le_trans hLe (Nat.le_of_eq h.1.1.2))
    split
    · rename_i again
      simp only [cutTheHashBarrier, Bool.and_eq_true, beq_iff_eq] at again
      exact False.elim ((Nat.ne_of_lt lt) again.1.1.2)
    · rfl
  · cases (Prod.mk.inj hOpen).1

/-- Honest opening, replay under a different message, and a malformed masked value. -/
theorem cutTheHash_mac_execution_witness :
    let k : MacKeys Int := ⟨3, fun i l m => i + l + m.w0.toNat,
      fun _ _ _ => 5, fun _ _ _ => (-1,-1)⟩
    let latch := BeltLatchState.init 0 0 default
    let run := cutTheHashOpenPermit intRingModel ⟨1,1⟩ k latch 0
    run ⟨0,0,0,0⟩ [⟨0,12,21⟩] = (.opened 0 [7], latch.burn ⟨0,0,0,0⟩) ∧
    run ⟨1,0,0,0⟩ [⟨0,12,21⟩] = (.aborted, latch) ∧
    run ⟨0,0,0,0⟩ [⟨0,13,21⟩] = (.aborted, latch) := by
  exact ⟨rfl,rfl,rfl⟩

/-! ### Crash-cut semantics of the opening path

A normal request uses `cutTheHashOpenPermit`. Interrupted requests use the same
authorization and storage steps but never emit. Power loss after release is a
subsequent restart. Arbitrary sequences include repeated crashes, abandoned
writes and requests for different leaves and messages. -/

inductive BeltCut where
  | beforeFlush | beforeCheckpoint | beforeRelease
  deriving DecidableEq, Repr

inductive BeltEvent (R : Type) where
  | restart (mode : WalCrashBehavior)
  | request (leaf : Nat) (msg : Hash256) (shares : List (MacShare R))
      (interrupt : Option (BeltCut × WalCrashBehavior))

@[expose] def beltStep {R : Type} [DecidableEq R] (C : CommRingModel R)
    (cfg : ThresholdConfig) (keys : MacKeys R) (s : BeltLatchState) :
    BeltEvent R → OpenPermitView R × BeltLatchState
  | .restart m => (.aborted, s.crash m)
  | .request i msg xs none => cutTheHashOpenPermit C cfg keys s i msg xs
  | .request i msg xs (some (cut, m)) =>
    if cutTheHashBarrier C cfg keys s i msg xs then
      let atCut := match cut with
        | .beforeFlush => s.stage msg
        | .beforeCheckpoint => (s.stage msg).flush
        | .beforeRelease => s.burn msg
      (.aborted, atCut.crash m)
    else (.aborted, s.crash m)

private theorem beltStep_bounds {R : Type} [DecidableEq R] (C : CommRingModel R)
    (cfg : ThresholdConfig) (keys : MacKeys R) (s : BeltLatchState) (e : BeltEvent R) :
    let (out, s') := beltStep C cfg keys s e
    match out with
    | .aborted => s.wal.anchorGen ≤ s'.wal.anchorGen
    | .opened i _ => s.wal.anchorGen ≤ i ∧ i < s'.wal.anchorGen := by
  have bound (i : Nat) (msg : Hash256) (xs : List (MacShare R))
      (h : cutTheHashBarrier C cfg keys s i msg xs = true) :
      s.wal.anchorGen ≤ s.nextLeafIdx ∧ i = s.nextLeafIdx := by
    simp only [cutTheHashBarrier, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨s.ready_anchor h.1.1.1.2, h.1.1.2⟩
  cases e with
  | restart m => exact Nat.le_of_eq (s.crash_anchor m).symm
  | request i msg xs interrupt =>
    cases interrupt with
    | none =>
      simp only [beltStep, cutTheHashOpenPermit]
      cases ok : cutTheHashBarrier C cfg keys s i msg xs
      · exact Nat.le_refl _
      · obtain ⟨h, rfl⟩ := bound i msg xs ok
        exact ⟨h, Nat.lt_succ_self s.nextLeafIdx⟩
    | some p =>
      obtain ⟨cut, m⟩ := p
      simp only [beltStep]
      cases ok : cutTheHashBarrier C cfg keys s i msg xs
      · exact Nat.le_of_eq (s.crash_anchor m).symm
      · have h := (bound i msg xs ok).1
        simp only [↓reduceIte, BeltLatchState.crash_anchor]
        cases cut with
        | beforeFlush => exact Nat.le_refl _
        | beforeCheckpoint => exact Nat.le_of_eq ((s.stage msg).wal.flush_anchor true).symm
        | beforeRelease => exact Nat.le.step h

@[expose] def runBelt {R : Type} [DecidableEq R] (C : CommRingModel R)
    (cfg : ThresholdConfig) (keys : MacKeys R) :
    BeltLatchState → List (BeltEvent R) → List Nat × BeltLatchState
  | s, [] => ([], s)
  | s, e :: es =>
    let (out, s') := beltStep C cfg keys s e
    let (wire, last) := runBelt C cfg keys s' es
    match out with
    | .aborted => (wire, last)
    | .opened i _ => (i :: wire, last)

/-- All actual wire releases are strictly increasing, even across an arbitrary
number of power failures. No initial well-formedness or liveness premise. -/
theorem no_leaf_double_sign_across_crash {R : Type} [DecidableEq R] (C : CommRingModel R)
    (cfg : ThresholdConfig) (keys : MacKeys R) (s : BeltLatchState) (es : List (BeltEvent R)) :
    let wire := (runBelt C cfg keys s es).1
    wire.Pairwise (· < ·) ∧ ∀ i ∈ wire, s.wal.anchorGen ≤ i := by
  induction es generalizing s with
  | nil => exact ⟨.nil, fun _ h => nomatch h⟩
  | cons e es ih =>
    have b := beltStep_bounds C cfg keys s e
    generalize h : beltStep C cfg keys s e = p at b
    obtain ⟨out, s'⟩ := p
    obtain ⟨sorted, floor⟩ := ih s'
    cases out with
    | aborted =>
      simp only [runBelt, h]
      exact ⟨sorted, fun i mem => Nat.le_trans b (floor i mem)⟩
    | opened i values =>
      dsimp only at b
      simp only [runBelt, h, List.pairwise_cons]
      refine ⟨⟨fun j mem => Nat.lt_of_lt_of_le b.2 (floor j mem), sorted⟩, ?_⟩
      intro j mem
      cases mem with
      | head => exact b.1
      | tail _ hj => exact Nat.le_trans b.1 (Nat.le_trans (Nat.le_of_lt b.2) (floor j hj))

/-- Before checkpointing, a torn active slot permits retry. After checkpointing,
the exact same damage fails closed. A torn inactive write never authorizes
an opening and a complete write surviving power loss advances the cursor. -/
theorem beltCrash_witness :
    let s := BeltLatchState.init 9 0 default
    let pending := s.stage default
    let committed := s.burn default
    (pending.crash .tornInactiveWrite).ready = true ∧
    (pending.crash .tornInactiveWrite).nextLeafIdx = 0 ∧
    (pending.crash .flushedBeforePowerLoss).nextLeafIdx = 1 ∧
    (pending.flush.crash .tornActiveSlot).nextLeafIdx = 0 ∧
    (pending.flush.crash .tornActiveSlot).ready = true ∧
    (committed.crash .tornActiveSlot).ready = false ∧
    (committed.crash .idleSlotDamaged).ready = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A torn inactive write permits retry. A completed burn survives media loss
in the other slot. A power cut just before release consumes leaf one without
releasing it. The next accepted request therefore opens leaf two. -/
theorem beltTrace_witness :
    let k : MacKeys Int := ⟨3, fun _ _ _ => 0, fun _ _ _ => 5, fun _ _ _ => (1,1)⟩
    let submit := fun i mode => BeltEvent.request i default [⟨0,12,21⟩] mode
    let trace := [submit 0 (some (.beforeFlush, .tornInactiveWrite)), submit 0 none,
      .restart .idleSlotDamaged, submit 0 none, submit 1 (some (.beforeRelease, .dropVolatile)),
      submit 1 none, submit 2 none]
    (runBelt intRingModel ⟨1,1⟩ k (.init 7 0 default) trace).1 = [0,2] := by
  rfl

end Aurora.Protocol.CustodyAndSettlement
end
