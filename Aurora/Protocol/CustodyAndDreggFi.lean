module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Proof.MBP
public import Aurora.OS.SoonvarAndMembrane

/-!
# `Aurora.Protocol.CustodyAndDreggFi` — Threshold PQ Custody, `Authmesh`, `pqtlsn`, `Keygate`, & `DreggFi`

Mechanizes the post-quantum custody, private networking, capability confinement, and court-free
shielded financial protocol layer:

1. **`Cut-the-Hash` Threshold PQ Custody + `OpenPermit` & `JortsKeccak256`**:
   - General `(t, N)` quorum with IT-MAC `OpenPermit` barrier and in-MPC monotone `BeltLatch`:
     proves `cutTheHash_openPermit_zero_selective_abort_leak` (`SD = 0` constant abort view)
     and `beltLatch_inside_mpc_prevents_wots_reuse`;
   - `JortsKeccak256` 1-TX PQ-signature verifier (`verifyJortsKeccak1Tx`) with prefix-disjoint
     tweakable chain hashing (`jortsKeccak_tweak_domain_disjoint`) and strict receipt separation
     (`PqSignatureReceipt` vs `ZkSpendReceipt`).

2. **`Authmesh`, `pqtlsn`, `Keygate`, & Unbounded-Hop (`H = ∞`) Lattice PTLCs**:
   - `ObliviousDirectory` `EpochPIR` query masking (`epochPir_query_privacy_uniform_mask`) and
     4 PQ onboarding profiles with `64 B` `seed_i` self-proving fault attribution
     (`slashBadKemShare_never_slashes_honest`);
   - `pqtlsn` 1-RTT `KeyUpdate` disjoint `kdf_scope` redaction + linear `OpenPermit`
     (`pqtlsn_auth_header_remains_hidden_after_body_open`);
   - `Keygate` `DcborTreeAut` tool-call confinement (`checkDcborPolicy`), uniform `.denied`
     refusal (`uniform_refusal_hides_revocation_reason`), and field-polymorphic degree-1 Shamir
     double-show extraction over `CommRingModel` (`shamir_double_show_extracts_secret_line`);
   - Unbounded-hop constant-norm telescoping lattice PTLCs (`ptlc_unbounded_hops_constant_norm_and_atomic`).

3. **`DreggFi` Shielded Value, `ERC-4626`, `GR(2^128, 5)` Dark CoW, `180 B` SURBs, & 1-Tx Slashing**:
   - `Pool5JoinSplit` (`pool5JoinSplit_value_conserved`);
   - Uniform `6,386 B` memo & shared recipient / 7-day `P_pend` reclaim nullifier
     (`recipient_and_reclaim_share_nullifier_no_double_spend`);
   - `ERC-4626` virtual-offset `V = 10^6` inflation defense
     (`erc4626_virtual_offset_prevents_donation_rounding_theft`) + `TSTORE` reentrancy lock
     (`tstore_mutex_blocks_reentrant_call`);
   - `GR(2^128, 5)` rank-`κ ≥ 2` Dark CoW FBA (`darkCowParams_blocks_rank1`,
     `checkDarkCowClearing_supply_eq_demand`, `rollPendingCutPartialFill_conserves_quantity`);
   - `180 B` 0-RAM `SURB` hop peeling (`surb_hop_keys_pairwise_disjoint`, `peelSurbHop_zero_per_flow_ram`);
   - Court-free 1-Tx `SLASH_ATTRIBUTED_FAULT` (`victim_principal_loss_eq_zero`,
     `slashAttributedFault_exact_conservation`).
-/

public section

namespace Aurora.Protocol.CustodyAndDreggFi

open Aurora.Core
open Aurora.Proof.MBP
open Aurora.OS.Soonvar

/-! ## 1. `Cut-the-Hash` Threshold PQ Custody + `OpenPermit` (`SD = 0`) & `JortsKeccak256` -/

/-- General `(t, N)` threshold quorum configuration (`1 ≤ t ≤ N`). -/
structure ThresholdConfig where
  threshold    : Nat
  totalParties : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Valid general threshold configuration check (`1 ≤ t ∧ t ≤ N`). -/
@[expose] def ThresholdConfig.valid (cfg : ThresholdConfig) : Bool :=
  decide (1 ≤ cfg.threshold ∧ cfg.threshold ≤ cfg.totalParties)

/-- One party's secret PRF/chain-start share authenticated by an IT-MAC tag. -/
structure MacShare where
  partyId     : Nat
  secretShare : Hash256
  macTag      : Hash256
  deriving DecidableEq, Repr, Inhabited

/-- Verify one IT-MAC share against `macKey`. -/
@[expose] def verifyMacShare (H : Hash256 → Hash256 → Hash256)
    (macKey : Hash256) (sh : MacShare) : Bool :=
  H macKey sh.secretShare == sh.macTag

/-- IT-MAC `OpenPermit` barrier: every submitted share must authenticate before any opening occurs. -/
@[expose] def verifyAllMacShares (H : Hash256 → Hash256 → Hash256)
    (macKey : Hash256) (shares : List MacShare) : Bool :=
  shares.all (verifyMacShare H macKey)

/-- Hardware/MPC-bound monotone `BeltLatch` state preventing WOTS leaf reuse. -/
structure BeltLatchState where
  lairId      : Nat
  nextLeafIdx : Nat
  headDigest  : Hash256
  deriving DecidableEq, Repr, Inhabited

/-- Observable opening view emitted by `cutTheHashOpenPermit`: either the constant `.aborted` view
or `.opened` shares after all MAC checks and the monotone `BeltLatch` check succeed. -/
inductive OpenPermitView where
  | aborted
  | opened (leafIdx : Nat) (revealedShares : List Hash256)
  deriving DecidableEq, Repr, Inhabited

/-- Execute the `Cut-the-Hash` IT-MAC `OpenPermit` barrier with in-MPC `BeltLatch` enforcement:
reveals partial opening shares **only after** `cfg.valid`, quorum size `≥ t`, exact monotone
`reqLeafIdx == latch.nextLeafIdx`, and `verifyAllMacShares` all pass. -/
@[expose] def cutTheHashOpenPermit (H : Hash256 → Hash256 → Hash256)
    (cfg : ThresholdConfig) (macKey : Hash256) (latch : BeltLatchState)
    (reqLeafIdx : Nat) (shares : List MacShare) : OpenPermitView × BeltLatchState :=
  if cfg.valid &&
     decide (cfg.threshold ≤ shares.length) &&
     (reqLeafIdx == latch.nextLeafIdx) &&
     verifyAllMacShares H macKey shares then
    (.opened reqLeafIdx (shares.map (·.secretShare)),
     { latch with nextLeafIdx := latch.nextLeafIdx + 1 })
  else
    (.aborted, latch)

private theorem verifyAllMacShares_false_of_bad_mem (H : Hash256 → Hash256 → Hash256)
    (macKey : Hash256) (shares : List MacShare)
    (hBad : ∃ sh : MacShare, sh ∈ shares ∧ verifyMacShare H macKey sh = false) :
    verifyAllMacShares H macKey shares = false := by
  rcases hBad with ⟨sh, hMem, hFalse⟩
  unfold verifyAllMacShares
  cases hAll : shares.all (verifyMacShare H macKey) with
  | false => rfl
  | true =>
    have hT := List.all_eq_true.mp hAll sh hMem
    rw [hFalse] at hT
    cases hT

/-- **`SD = 0` Selective-Abort Zero Leakage (`cutTheHash_openPermit_zero_selective_abort_leak`):**
Whenever an execution contains at least one invalid MAC share, `cutTheHashOpenPermit` returns the
identical constant `.aborted` view (and unchanged `BeltLatchState`), strictly independent of all
honest secret shares in `shares₁` vs `shares₂`. -/
theorem cutTheHash_openPermit_zero_selective_abort_leak (H : Hash256 → Hash256 → Hash256)
    (cfg : ThresholdConfig) (macKey : Hash256) (latch : BeltLatchState) (reqLeafIdx : Nat)
    (shares₁ shares₂ : List MacShare)
    (hBad₁ : ∃ sh : MacShare, sh ∈ shares₁ ∧ verifyMacShare H macKey sh = false)
    (hBad₂ : ∃ sh : MacShare, sh ∈ shares₂ ∧ verifyMacShare H macKey sh = false) :
    cutTheHashOpenPermit H cfg macKey latch reqLeafIdx shares₁ = (.aborted, latch) ∧
    cutTheHashOpenPermit H cfg macKey latch reqLeafIdx shares₁ =
      cutTheHashOpenPermit H cfg macKey latch reqLeafIdx shares₂ := by
  have hF₁ := verifyAllMacShares_false_of_bad_mem H macKey shares₁ hBad₁
  have hF₂ := verifyAllMacShares_false_of_bad_mem H macKey shares₂ hBad₂
  simp only [cutTheHashOpenPermit, hF₁, hF₂, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    and_self]

/-! ### 1.1 Cryptographic 2-Phase `OpenPermit`, Information-Theoretic Affine MAC, & Uniform Mask Bijection (`SD = 0`) -/

/-- Constructive explicit bijection between types `α` and `β` (`0 Classical.choice`). -/
structure SimpleEquiv (α β : Type) where
  toFun     : α → β
  invFun    : β → α
  left_inv  : ∀ a : α, invFun (toFun a) = a
  right_inv : ∀ b : β, toFun (invFun b) = b

/-- Inverse of a constructive bijection. -/
@[expose] def SimpleEquiv.symm {α β : Type} (e : SimpleEquiv α β) : SimpleEquiv β α where
  toFun     := e.invFun
  invFun    := e.toFun
  left_inv  := e.right_inv
  right_inv := e.left_inv

/-- Composition of constructive bijections. -/
@[expose] def SimpleEquiv.trans {α β γ : Type}
    (e₁ : SimpleEquiv α β) (e₂ : SimpleEquiv β γ) : SimpleEquiv α γ where
  toFun     := fun a => e₂.toFun (e₁.toFun a)
  invFun    := fun c => e₁.invFun (e₂.invFun c)
  left_inv  := fun a => by rw [e₂.left_inv, e₁.left_inv]
  right_inv := fun c => by rw [e₁.right_inv, e₂.right_inv]

/-- Party `i`'s secret share `share`, uniform additive pad `mask`, Phase-1 masked opening
`maskedOpen = share + mask`, and affine IT-MAC tag `macTag = alpha * share + beta` over any
`CommRingModel R`. -/
structure ItMacMaskedShare (R : Type) where
  partyId    : Nat
  share      : R
  mask       : R
  maskedOpen : R
  macTag     : R
  deriving DecidableEq, Repr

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

/-- Constructive modular subtraction `x - y mod Q` on `Fin Q` (`0 < Q`), modeling additive
Beaver/BDOZ masked wire openings `d_i = x_i - a_i mod Q`. -/
@[expose] def subModFinQ (Q : Nat) (hQ : 0 < Q) (x y : Fin Q) : Fin Q :=
  ⟨(x.val + Q - y.val) % Q, Nat.mod_lt _ hQ⟩

theorem subModFinQ_involutive (Q : Nat) (hQ : 0 < Q) (x a : Fin Q) :
    subModFinQ Q hQ x (subModFinQ Q hQ x a) = a := by
  apply Fin.ext
  simp only [subModFinQ]
  have hx : x.val < Q := x.isLt
  have ha : a.val < Q := a.isLt
  by_cases hle : a.val ≤ x.val
  · have h1 : (x.val + Q - a.val) % Q = x.val - a.val := by
      have hEq : x.val + Q - a.val = (x.val - a.val) + 1 * Q := by omega
      rw [hEq, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : x.val + Q - (x.val - a.val) = a.val + 1 * Q := by omega
    rw [h2, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt ha
  · have h1 : (x.val + Q - a.val) % Q = x.val + Q - a.val :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : x.val + Q - (x.val + Q - a.val) = a.val := by omega
    rw [h2]
    exact Nat.mod_eq_of_lt ha

theorem bv_xor_cancel_left {w : Nat} (a b : BitVec w) : a ^^^ (a ^^^ b) = b := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Uniform Beaver mask bijection over `Fin Q` (`d = x - a mod Q`). -/
@[expose] def maskBijectionFinQ (Q : Nat) (hQ : 0 < Q) (wireSecret : Fin Q) :
    SimpleEquiv (Fin Q) (Fin Q) where
  toFun     := fun a => subModFinQ Q hQ wireSecret a
  invFun    := fun d => subModFinQ Q hQ wireSecret d
  left_inv  := subModFinQ_involutive Q hQ wireSecret
  right_inv := subModFinQ_involutive Q hQ wireSecret

/-- Uniform XOR Beaver/commitment mask bijection over `BitVec w` (`d = x ^^^ a`). -/
@[expose] def maskBijectionBitVec (w : Nat) (wireSecret : BitVec w) :
    SimpleEquiv (BitVec w) (BitVec w) where
  toFun     := fun a => wireSecret ^^^ a
  invFun    := fun d => wireSecret ^^^ d
  left_inv  := bv_xor_cancel_left wireSecret
  right_inv := bv_xor_cancel_left wireSecret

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
  reconstruct_eq : ∀ sk msg R cIn,
    yShareHonest sk msg R cIn ^^^ yShareCorrupt sk msg R cIn = finalSignature sk msg R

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
      (spec.commitHiding (spec.yShareHonest sk msg R cAll)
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
        (spec.commitHiding (spec.yShareHonest sk msg R cAll)
          (spec.macShareHonest sk msg R cAll)).invFun v.commitTag }
  left_inv m := by
    cases m with
    | mk mr mx mc =>
      simp only [evalPhase1View, corruptContribution, subModFinQ_involutive,
        bv_xor_cancel_left, SimpleEquiv.left_inv]
  right_inv v := by
    cases v with
    | mk vr vx vc =>
      simp only [evalPhase1View, corruptContribution, subModFinQ_involutive,
        bv_xor_cancel_left, SimpleEquiv.right_inv]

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

/-- Two-phase `Cut-the-Hash` execution with `MAC-OK` `OpenPermit` barrier:
if the adversary aborts based on Phase-1 view (`abortPred view = true`), unmasking pads are
**never** opened (`none`); otherwise Phase 2 reveals `y_H` and reconstructs `finalSignature`. -/
@[expose] def execCutTheHashTwoPhase {SK Msg Rand CorruptIn : Type} {Q w : Nat}
    (spec : CutTheHashSpec SK Msg Rand CorruptIn Q w)
    (sk : SK) (msg : Msg) (R : Rand) (adv : RushingAdvStrategy CorruptIn Q w) (hQ : 0 < Q)
    (m : CutTheHashPhase1Masks Q w)
    (abortPred : CutTheHashAdvView Q w → Bool) : Option (BitVec w) :=
  let v := evalPhase1View spec sk msg R adv hQ m
  if abortPred v then
    none
  else
    let cAll := corruptContribution adv v
    some (spec.yShareHonest sk msg R cAll ^^^ spec.yShareCorrupt sk msg R cAll)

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

/-- Constructive enumeration of `BitVec w` by `Fin (2 ^ w)`. -/
@[expose] def enumBitVec (w : Nat) : SimpleEquiv (Fin (2 ^ w)) (BitVec w) where
  toFun  := fun i => BitVec.ofNat w i.val
  invFun := fun bv => ⟨bv.toNat, bv.isLt⟩
  left_inv i := by
    apply Fin.ext
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt i.isLt
  right_inv bv := BitVec.eq_of_toNat_eq (by simp)

theorem prod_idx_lt {n m : Nat} (a : Fin n) (b : Fin m) :
    a.val * m + b.val < n * m := by
  have ha1 : a.val + 1 ≤ n := a.isLt
  have hMul : (a.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m ha1
  rw [Nat.add_mul, Nat.one_mul] at hMul
  have hb : b.val < m := b.isLt
  omega

theorem div_lt_of_lt_mul {n m k : Nat} (_hm : 0 < m) (hk : k < n * m) :
    k / m < n := by
  by_cases hLt : k / m < n
  · exact hLt
  · exfalso
    have hGe : n ≤ k / m := Nat.le_of_not_lt hLt
    have hMul : n * m ≤ (k / m) * m := Nat.mul_le_mul_right m hGe
    have hDivMod := Nat.div_add_mod k m
    rw [Nat.mul_comm] at hDivMod
    omega

/-- Constructive product enumeration `SimpleEquiv (Fin (n * m)) (A × B)` for `0 < m`. -/
@[expose] def enumProd {A B : Type} {n m : Nat} (hm : 0 < m)
    (ea : SimpleEquiv (Fin n) A) (eb : SimpleEquiv (Fin m) B) :
    SimpleEquiv (Fin (n * m)) (A × B) where
  toFun k :=
    (ea.toFun ⟨k.val / m, div_lt_of_lt_mul hm k.isLt⟩,
     eb.toFun ⟨k.val % m, Nat.mod_lt k.val hm⟩)
  invFun p :=
    ⟨(ea.invFun p.1).val * m + (eb.invFun p.2).val, prod_idx_lt (ea.invFun p.1) (eb.invFun p.2)⟩
  left_inv k := by
    simp only [ea.left_inv, eb.left_inv]
    apply Fin.ext
    have hDivMod := Nat.div_add_mod k.val m
    rw [Nat.mul_comm] at hDivMod
    exact hDivMod
  right_inv p := by
    rcases p with ⟨a, b⟩
    let ia := ea.invFun a
    let ib := eb.invFun b
    have hComm : ia.val * m + ib.val = ib.val + m * ia.val := by
      rw [Nat.mul_comm ia.val m, Nat.add_comm]
    have hDiv : (ia.val * m + ib.val) / m = ia.val := by
      rw [hComm, Nat.add_mul_div_left ib.val ia.val hm, Nat.div_eq_of_lt ib.isLt, Nat.zero_add]
    have hMod : (ia.val * m + ib.val) % m = ib.val := by
      rw [hComm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ib.isLt]
    have hFst : (⟨(ia.val * m + ib.val) / m, div_lt_of_lt_mul hm (prod_idx_lt ia ib)⟩ : Fin n) = ia :=
      Fin.ext hDiv
    have hSnd : (⟨(ia.val * m + ib.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = ib :=
      Fin.ext hMod
    exact Prod.ext
      (by change ea.toFun _ = a; rw [hFst]; exact ea.right_inv a)
      (by change eb.toFun _ = b; rw [hSnd]; exact eb.right_inv b)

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

/-- Total surviving runs factor unconditionally as `cardR * viewMaskSurviveCount abortPred`. -/
theorem totalSurvivingRuns_eq {SK Msg Rand CorruptIn : Type} {Q w : Nat}
    (spec : CutTheHashSpec SK Msg Rand CorruptIn Q w)
    (sk : SK) (msg : Msg) (cardR : Nat) (decodeRand : Fin cardR → Rand)
    (adv : RushingAdvStrategy CorruptIn Q w) (hQ : 0 < Q)
    (abortPred : CutTheHashAdvView Q w → Bool) :
    totalSurvivingRuns spec sk msg cardR decodeRand adv hQ abortPred =
      cardR * viewMaskSurviveCount abortPred := by
  have hInner : ∀ rIdx : Fin cardR,
      finSum (phase1MaskCard Q w) (fun mIdx =>
        optSomeInd (execCutTheHashTwoPhase spec sk msg (decodeRand rIdx) adv hQ
          ((enumPhase1Masks Q w).toFun mIdx) abortPred)) = viewMaskSurviveCount abortPred := by
    intro rIdx
    have hPoint :
        finSum (phase1MaskCard Q w) (fun mIdx =>
          optSomeInd (execCutTheHashTwoPhase spec sk msg (decodeRand rIdx) adv hQ
            ((enumPhase1Masks Q w).toFun mIdx) abortPred)) =
        finSum (phase1MaskCard Q w) (fun mIdx =>
          if abortPred (evalPhase1View spec sk msg (decodeRand rIdx) adv hQ
              ((enumPhase1Masks Q w).toFun mIdx)) then 0 else 1) := by
      apply finSum_congr
      intro mIdx
      unfold execCutTheHashTwoPhase
      exact optSomeInd_ite _ _
    rw [hPoint]
    exact phase1View_sum_invariant spec sk msg (decodeRand rIdx) adv hQ
      (fun v => if abortPred v then 0 else 1)
  unfold totalSurvivingRuns
  rw [finSum_congr hInner, finSum_const]

/-- **Genuine Bijective Pad-Coupling & Exact `SD = 0` Barrier Theorem (`cutTheHash_masked_abort_view_bijection_sd_zero`):**
1. **Explicit Uniform-Pad Bijection**: For ANY two secret-share worlds `(sk₀, msg₀, R₀)` and
   `(sk₁, msg₁, R₁)` and ANY rushing adversary `adv`, `φ := phase1CouplingBijection ...` is a
   constructive bijection on `CutTheHashPhase1Masks Q w` coupling every pad tuple `m` under world `0`
   to `φ.toFun m` under world `1` with **identical Phase-1 adversary view** and **identical abort
   decision** under every predicate `abortPred`;
2. **Exact Zero Total-Variation / Statistical Distance (`SD = 0`)**: Across any randomizer space
   `decodeRand : Fin cardR → Rand` and any selective-abort predicate `abortPred`, every target
   signature `targetSig : BitVec w` satisfies the exact cross-multiplied conditional identity
   `survivingRealSigCount * cardR = idealStandaloneSigCount * totalSurvivingRuns`, and the full
   L1 statistical distance numerator across all `2^w` signatures is **identically `0`**.
   Conditional probabilities are defined only when at least one run survives. -/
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
    totalSurv = cardR * viewMaskSurviveCount abortPred ∧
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
  have hTotalEq : totalSurv = cardR * viewMaskSurviveCount abortPred :=
    totalSurvivingRuns_eq spec sk₀ msg₀ cardR decodeRand adv hQ abortPred
  have hSigFactor : ∀ targetSig : BitVec w,
      survivingRealSigCount spec sk₀ msg₀ cardR decodeRand adv hQ abortPred targetSig =
        idealStandaloneSigCount spec sk₀ msg₀ cardR decodeRand targetSig *
          viewMaskSurviveCount abortPred := by
    intro targetSig
    unfold survivingRealSigCount
    have hPerR : ∀ rIdx : Fin cardR,
        finSum (phase1MaskCard Q w) (fun mIdx =>
          if execCutTheHashTwoPhase spec sk₀ msg₀ (decodeRand rIdx) adv hQ
              ((enumPhase1Masks Q w).toFun mIdx) abortPred = some targetSig then 1 else 0) =
        (if spec.finalSignature sk₀ msg₀ (decodeRand rIdx) = targetSig then 1 else 0) *
          viewMaskSurviveCount abortPred := by
      intro rIdx
      have hRec := spec.reconstruct_eq sk₀ msg₀ (decodeRand rIdx)
      by_cases hMatch : spec.finalSignature sk₀ msg₀ (decodeRand rIdx) = targetSig
      · simp only [hMatch, ↓reduceIte, Nat.one_mul]
        have hEqSurv :
            finSum (phase1MaskCard Q w) (fun mIdx =>
              if execCutTheHashTwoPhase spec sk₀ msg₀ (decodeRand rIdx) adv hQ
                  ((enumPhase1Masks Q w).toFun mIdx) abortPred = some targetSig then 1 else 0) =
            finSum (phase1MaskCard Q w) (fun mIdx =>
              if abortPred (evalPhase1View spec sk₀ msg₀ (decodeRand rIdx) adv hQ
                  ((enumPhase1Masks Q w).toFun mIdx)) then 0 else 1) := by
          apply finSum_congr
          intro mIdx
          unfold execCutTheHashTwoPhase
          dsimp only
          rw [indicator_ite_none_some, hRec, hMatch]
          simp only [↓reduceIte]
        rw [hEqSurv]
        exact phase1View_sum_invariant spec sk₀ msg₀ (decodeRand rIdx) adv hQ
          (fun v => if abortPred v then 0 else 1)
      · simp only [hMatch, ↓reduceIte, Nat.zero_mul]
        have hZero :
            finSum (phase1MaskCard Q w) (fun mIdx =>
              if execCutTheHashTwoPhase spec sk₀ msg₀ (decodeRand rIdx) adv hQ
                  ((enumPhase1Masks Q w).toFun mIdx) abortPred = some targetSig then 1 else 0) =
            finSum (phase1MaskCard Q w) (fun _ => 0) := by
          apply finSum_congr
          intro mIdx
          unfold execCutTheHashTwoPhase
          dsimp only
          rw [indicator_ite_none_some, hRec]
          simp only [hMatch, ↓reduceIte]
          cases abortPred (evalPhase1View spec sk₀ msg₀ (decodeRand rIdx) adv hQ
            ((enumPhase1Masks Q w).toFun mIdx)) <;> rfl
        rw [hZero, finSum_const, Nat.mul_zero]
    rw [finSum_congr hPerR, finSum_mul_right]
    rfl
  have hCrossEq : ∀ targetSig : BitVec w,
      survivingRealSigCount spec sk₀ msg₀ cardR decodeRand adv hQ abortPred targetSig * cardR =
        idealStandaloneSigCount spec sk₀ msg₀ cardR decodeRand targetSig * totalSurv := by
    intro targetSig
    rw [hSigFactor targetSig, hTotalEq]
    rw [Nat.mul_assoc, Nat.mul_comm (viewMaskSurviveCount abortPred) cardR, ← Nat.mul_assoc]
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
        reconstruct_eq := by
          intro sk msg r c
          rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] }
    let adv : RushingAdvStrategy (BitVec 1) 2 1 :=
      ⟨fun d => BitVec.ofNat 1 d.val, fun d b => BitVec.ofNat 1 d.val ^^^ b⟩
    let abort : CutTheHashAdvView 2 1 → Bool := fun v => v.commitTag.getLsbD 0
    totalSurvivingRuns spec 0 () 2 id adv (by decide) abort = 8 ∧
    survivingRealSigCount spec 0 () 2 id adv (by decide) abort 0 = 4 ∧
    survivingRealSigCount spec 0 () 2 id adv (by decide) abort 1 = 4 ∧
    abortConditionedStatDistNum spec 0 () 2 id adv (by decide) abort = 0 := by
  intro spec adv abort
  have h := cutTheHash_masked_abort_view_bijection_sd_zero spec 0 1 () () 0 1 2 id adv
    (by decide) abort
  refine ⟨h.2.1.trans rfl, ?_, ?_, h.2.2.2⟩
  · have hc := h.2.2.1 0
    rw [h.2.1] at hc
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hc
  · have hc := h.2.2.1 1
    rw [h.2.1] at hc
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hc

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

/-- **In-MPC `BeltLatch` Anti-WOTS-Reuse (`beltLatch_inside_mpc_prevents_wots_reuse`):**
Once `cutTheHashOpenPermit` opens `leafIdx` producing `latch'`, any subsequent attempt to reopen
`leafIdx` (or any earlier index `idx ≤ leafIdx`) unconditionally aborts. -/
theorem beltLatch_inside_mpc_prevents_wots_reuse (H : Hash256 → Hash256 → Hash256)
    (cfg : ThresholdConfig) (macKey : Hash256) (latch latch' : BeltLatchState)
    (leafIdx : Nat) (revealed : List Hash256) (shares₁ shares₂ : List MacShare)
    (hOpen : cutTheHashOpenPermit H cfg macKey latch leafIdx shares₁ =
             (.opened leafIdx revealed, latch'))
    (idx : Nat) (hLe : idx ≤ leafIdx) :
    (cutTheHashOpenPermit H cfg macKey latch' idx shares₂).1 = .aborted := by
  unfold cutTheHashOpenPermit at hOpen
  cases hCond :
      (cfg.valid && decide (cfg.threshold ≤ shares₁.length) &&
       (leafIdx == latch.nextLeafIdx) && verifyAllMacShares H macKey shares₁) with
  | false =>
    rw [hCond] at hOpen
    simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hOpen
    cases hOpen.1
  | true =>
    rw [hCond] at hOpen
    simp only [↓reduceIte, Prod.mk.injEq] at hOpen
    rcases hOpen with ⟨_, hLatchEq⟩
    subst hLatchEq
    simp only [Bool.and_eq_true, beq_iff_eq] at hCond
    have hNext : latch.nextLeafIdx = leafIdx := hCond.1.2.symm
    have hNe : (idx == latch.nextLeafIdx + 1) = false := by
      simp only [beq_eq_false_iff_ne]
      omega
    unfold cutTheHashOpenPermit
    simp only [hNe, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- `JortsKeccak256` Winternitz chain count (`n = 20`) and parameter (`w = 32`). -/
@[expose] def jortsChainCount : Nat := 20
@[expose] def jortsWinternitzW : Nat := 32

/-- 16-byte prefix-disjoint domain tweak word binding `(leafIdx, chainIdx, stepIdx)` into
separate 64-bit lanes of a 256-bit tweak block. -/
@[expose] def jortsTweakWord (leafIdx chainIdx stepIdx : Nat) : Hash256 where
  w0 := UInt64.ofNat leafIdx
  w1 := UInt64.ofNat chainIdx
  w2 := UInt64.ofNat stepIdx
  w3 := 0x4A4F525453323536

/-- Prefix-disjoint tweakable chain hash `tweakHash(pkSeed, leafIdx, chainIdx, stepIdx, val)`. -/
@[expose] def tweakHash (H : Hash256 → Hash256 → Hash256)
    (pkSeed : Hash256) (leafIdx chainIdx stepIdx : Nat) (val : Hash256) : Hash256 :=
  H (H pkSeed (jortsTweakWord leafIdx chainIdx stepIdx)) val

/-- **`JortsKeccak256` Tweak Domain Disjointness (`jortsKeccak_tweak_domain_disjoint`):**
Any two distinct `(leafIdx, chainIdx, stepIdx)` triples within `64`-bit range produce distinct
tweak words and cannot collide under `tweakHash` unless they witness a 256-bit collision in `H`. -/
theorem jortsKeccak_tweak_domain_disjoint (H : Hash256 → Hash256 → Hash256)
    (pkSeed val₁ val₂ : Hash256)
    (l₁ c₁ s₁ l₂ c₂ s₂ : Nat)
    (hl₁ : l₁ < 2 ^ 64) (hc₁ : c₁ < 2 ^ 64) (hs₁ : s₁ < 2 ^ 64)
    (hl₂ : l₂ < 2 ^ 64) (hc₂ : c₂ < 2 ^ 64) (hs₂ : s₂ < 2 ^ 64)
    (hDiff : l₁ ≠ l₂ ∨ c₁ ≠ c₂ ∨ s₁ ≠ s₂)
    (hEq : tweakHash H pkSeed l₁ c₁ s₁ val₁ = tweakHash H pkSeed l₂ c₂ s₂ val₂) :
    Hash256Collision H := by
  have hTweakNe : jortsTweakWord l₁ c₁ s₁ ≠ jortsTweakWord l₂ c₂ s₂ := by
    intro hW
    have hw0 : (UInt64.ofNat l₁).toNat = (UInt64.ofNat l₂).toNat :=
      congrArg (fun h => h.w0.toNat) hW
    have hw1 : (UInt64.ofNat c₁).toNat = (UInt64.ofNat c₂).toNat :=
      congrArg (fun h => h.w1.toNat) hW
    have hw2 : (UInt64.ofNat s₁).toNat = (UInt64.ofNat s₂).toNat :=
      congrArg (fun h => h.w2.toNat) hW
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hl₁, Nat.mod_eq_of_lt hl₂] at hw0
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hc₁, Nat.mod_eq_of_lt hc₂] at hw1
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hs₁, Nat.mod_eq_of_lt hs₂] at hw2
    rcases hDiff with hL | hC | hS
    · exact hL hw0
    · exact hC hw1
    · exact hS hw2
  unfold tweakHash at hEq
  let tw₁ := jortsTweakWord l₁ c₁ s₁
  let tw₂ := jortsTweakWord l₂ c₂ s₂
  if hInner : H pkSeed tw₁ = H pkSeed tw₂ then
    exact ⟨pkSeed, tw₁, pkSeed, tw₂, Or.inr hTweakNe, hInner⟩
  else
    exact ⟨H pkSeed tw₁, val₁, H pkSeed tw₂, val₂, Or.inl hInner, hEq⟩

/-- Advance one Winternitz hash chain by `steps` steps starting at `startStep`. -/
@[expose] def evalWotsChain (H : Hash256 → Hash256 → Hash256)
    (pkSeed : Hash256) (leafIdx chainIdx : Nat) : Nat → Nat → Hash256 → Hash256
  | _, 0, cur => cur
  | stepIdx, rem + 1, cur =>
    evalWotsChain H pkSeed leafIdx chainIdx (stepIdx + 1) rem
      (tweakHash H pkSeed leafIdx chainIdx stepIdx cur)

/-- Fold all `n = 20` Winternitz chain tips into the WOTS leaf commitment. -/
@[expose] def foldJortsChains (H : Hash256 → Hash256 → Hash256)
    (pkSeed : Hash256) (leafIdx : Nat) : Nat → Hash256 → List (Nat × Hash256) → Hash256
  | _, acc, [] => acc
  | cIdx, acc, (digit, sigNode) :: rest =>
    let tip := evalWotsChain H pkSeed leafIdx cIdx digit (jortsWinternitzW - 1 - digit) sigNode
    foldJortsChains H pkSeed leafIdx (cIdx + 1) (H acc tip) rest

/-- Single-slice 1-TX `JortsKeccak256` signature payload (`n = 20, w = 32` + depth-`h` Merkle path). -/
structure JortsSignature where
  leafIdx    : Nat
  sigChains  : List (Nat × Hash256)
  merklePath : List MerkleStep256
  deriving DecidableEq, Repr

/-- `JortsKeccak256` 1-TX PQ-signature verifier: validates chain count `n = 20`, Winternitz
digits `< w = 32`, chain-tip hash folding, and Merkle authentication against `expectedRoot`. -/
@[expose] def verifyJortsKeccak1Tx (H : Hash256 → Hash256 → Hash256)
    (pkSeed expectedRoot : Hash256) (sig : JortsSignature) : Bool :=
  (sig.sigChains.length == jortsChainCount) &&
  sig.sigChains.all (fun p => decide (p.1 < jortsWinternitzW)) &&
  let wotsLeaf := foldJortsChains H pkSeed sig.leafIdx 0 pkSeed sig.sigChains
  verifyMerklePath256 H wotsLeaf expectedRoot sig.merklePath

/-- Distinct receipt type for 1-TX PQ signature verification (`JortsKeccak256`). -/
structure PqSignatureReceipt where
  pkSeed   : Hash256
  leafIdx  : Nat
  rootHash : Hash256
  deriving DecidableEq, Repr, Inhabited

/-- Distinct receipt type for shielded ZK spend verification (strictly separate from PQ sigs). -/
structure ZkSpendReceipt where
  vkDigest      : Hash256
  nullifierHash : Hash256
  tctRoot       : Hash256
  deriving DecidableEq, Repr, Inhabited

/-- Tagged verification receipt ensuring PQ signature receipts and ZK spend receipts are never conflated. -/
inductive ProtocolReceipt where
  | pqSig   (r : PqSignatureReceipt)
  | zkSpend (r : ZkSpendReceipt)
  deriving DecidableEq, Repr

theorem pqSig_receipt_ne_zkSpend_receipt (p : PqSignatureReceipt) (z : ZkSpendReceipt) :
    ProtocolReceipt.pqSig p ≠ ProtocolReceipt.zkSpend z := by
  intro h
  cases h

/-! ## 2. `Authmesh`, `pqtlsn`, `Keygate`, & Unbounded-Hop (`H = ∞`) Lattice PTLCs -/

/-- Masked `EpochPIR` directory query over a directory of size `dirSize > 0`. -/
@[expose] def epochPirMaskQuery (dirSize targetIdx clientPad : Nat) : Nat :=
  (targetIdx + clientPad) % dirSize

/-- **`ObliviousDirectory` `EpochPIR` Query Privacy (`epochPir_query_privacy_uniform_mask`):**
For any directory size `dirSize > 0`, any two target indices `i₁, i₂`, and any observed query
`q < dirSize`, there exist masks `r₁, r₂ < dirSize` mapping both targets to the exact same
server query `q` (`0` bits of index leakage from the masked query). -/
theorem epochPir_query_privacy_uniform_mask (dirSize i₁ i₂ q : Nat)
    (hPos : 0 < dirSize) (hq : q < dirSize) :
    ∃ r₁ r₂ : Nat,
      r₁ < dirSize ∧ r₂ < dirSize ∧
      epochPirMaskQuery dirSize i₁ r₁ = q ∧
      epochPirMaskQuery dirSize i₂ r₂ = q := by
  let r₁ := (q + dirSize - (i₁ % dirSize)) % dirSize
  let r₂ := (q + dirSize - (i₂ % dirSize)) % dirSize
  refine ⟨r₁, r₂, Nat.mod_lt _ hPos, Nat.mod_lt _ hPos, ?_, ?_⟩
  · unfold epochPirMaskQuery
    have h1 : i₁ % dirSize < dirSize := Nat.mod_lt i₁ hPos
    have hSum : i₁ % dirSize + (q + dirSize - i₁ % dirSize) = q + dirSize := by omega
    calc
      (i₁ + (q + dirSize - i₁ % dirSize) % dirSize) % dirSize
        = (i₁ % dirSize + (q + dirSize - i₁ % dirSize) % dirSize % dirSize) % dirSize :=
          Nat.add_mod _ _ _
      _ = (i₁ % dirSize % dirSize + (q + dirSize - i₁ % dirSize) % dirSize) % dirSize := by
          rw [Nat.mod_mod, Nat.mod_mod]
      _ = (i₁ % dirSize + (q + dirSize - i₁ % dirSize)) % dirSize := (Nat.add_mod _ _ _).symm
      _ = (q + dirSize) % dirSize := by rw [hSum]
      _ = q % dirSize := Nat.add_mod_right q dirSize
      _ = q := Nat.mod_eq_of_lt hq
  · unfold epochPirMaskQuery
    have h2 : i₂ % dirSize < dirSize := Nat.mod_lt i₂ hPos
    have hSum : i₂ % dirSize + (q + dirSize - i₂ % dirSize) = q + dirSize := by omega
    calc
      (i₂ + (q + dirSize - i₂ % dirSize) % dirSize) % dirSize
        = (i₂ % dirSize + (q + dirSize - i₂ % dirSize) % dirSize % dirSize) % dirSize :=
          Nat.add_mod _ _ _
      _ = (i₂ % dirSize % dirSize + (q + dirSize - i₂ % dirSize) % dirSize) % dirSize := by
          rw [Nat.mod_mod, Nat.mod_mod]
      _ = (i₂ % dirSize + (q + dirSize - i₂ % dirSize)) % dirSize := (Nat.add_mod _ _ _).symm
      _ = (q + dirSize) % dirSize := by rw [hSum]
      _ = q % dirSize := Nat.add_mod_right q dirSize
      _ = q := Nat.mod_eq_of_lt hq

/-- The four post-quantum onboarding profiles of `Authmesh`. -/
inductive AuthmeshProfile where
  | stealthKem
  | multiRecipientKem   (groupSize : Nat)
  | thresholdWitnessKem (t n : Nat)
  | cuckooRbe           (treeDepth : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Submitted `(t, N)` `ThresholdWitnessKem` share carrying its `Π_wf` witness-shortness flag
and 64-byte `seed_i` self-proving attribution witness. -/
structure WitnessKemShare where
  partyId     : Nat
  seed64      : Hash256
  shareDigest : Hash256
  wfProofOk   : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Deterministic expected share commitment derived from `(gateId, partyId, seed64)`. -/
@[expose] def deriveExpectedKemShare (H : Hash256 → Hash256 → Hash256)
    (gateId : Hash256) (partyId : Nat) (seed64 : Hash256) : Hash256 :=
  H (H gateId { w0 := UInt64.ofNat partyId, w1 := 0, w2 := 0, w3 := 0x574B454D }) seed64

/-- Self-proving fault attribution predicate for `ThresholdWitnessKem`: slashes iff `Π_wf` fails
or the submitted `shareDigest` disagrees with the `seed64`-derived honest share. -/
@[expose] def slashBadKemShare (H : Hash256 → Hash256 → Hash256)
    (gateId : Hash256) (sh : WitnessKemShare) : Bool :=
  (!sh.wfProofOk) || (sh.shareDigest != deriveExpectedKemShare H gateId sh.partyId sh.seed64)

/-- **Zero False Slashing on `ThresholdWitnessKem` (`slashBadKemShare_never_slashes_honest`):**
An honest share passing `Π_wf` with `shareDigest = deriveExpectedKemShare H gateId partyId seed64`
is never slashed. -/
theorem slashBadKemShare_never_slashes_honest (H : Hash256 → Hash256 → Hash256)
    (gateId : Hash256) (sh : WitnessKemShare)
    (hWf : sh.wfProofOk = true)
    (hMatch : sh.shareDigest = deriveExpectedKemShare H gateId sh.partyId sh.seed64) :
    slashBadKemShare H gateId sh = false := by
  unfold slashBadKemShare
  rw [hWf, hMatch]
  simp only [Bool.not_true, Bool.false_or, bne_self_eq_false]

/-- Any omitted `Π_wf` shortness proof or forged share digest is deterministically caught. -/
theorem slashBadKemShare_catches_fault (H : Hash256 → Hash256 → Hash256)
    (gateId : Hash256) (sh : WitnessKemShare)
    (hFault : sh.wfProofOk = false ∨
              sh.shareDigest ≠ deriveExpectedKemShare H gateId sh.partyId sh.seed64) :
    slashBadKemShare H gateId sh = true := by
  unfold slashBadKemShare
  cases hFault with
  | inl hBadWf =>
    simp only [hBadWf, Bool.not_false, Bool.true_or]
  | inr hBadDig =>
    have hBne : (sh.shareDigest != deriveExpectedKemShare H gateId sh.partyId sh.seed64) = true :=
      bne_iff_ne.mpr hBadDig
    simp only [hBne, Bool.or_true]

/-- Disjoint `pqtlsn` `KeyUpdate` KDF scopes separating `Authorization` headers from SSE bodies. -/
inductive KdfScope where
  | authHeader
  | sseBody
  deriving DecidableEq, Repr, Inhabited

/-- Linear `OpenPermit` phase of `[K_server @ Closed]` in `pqtlsn`. -/
inductive PqtlsnPhase where
  | closed
  | bodyOpened
  deriving DecidableEq, Repr, Inhabited

/-- `pqtlsn` session transcript enforcing commit-ciphertext-before-open-`K_server`. -/
structure PqtlsnTranscript where
  reqCtDigest  : Hash256
  respCtDigest : Hash256
  ctCommitted  : Bool
  phase        : PqtlsnPhase
  deriving DecidableEq, Repr, Inhabited

/-- Derive scope-separated traffic keys under `H` for `.authHeader` vs `.sseBody`. -/
@[expose] def derivePqtlsnScopeKey (H : Hash256 → Hash256 → Hash256)
    (masterSecret : Hash256) (scope : KdfScope) : Hash256 :=
  match scope with
  | .authHeader => H masterSecret { w0 := 1, w1 := 0, w2 := 0, w3 := 0x5051544C }
  | .sseBody    => H masterSecret { w0 := 2, w1 := 0, w2 := 0, w3 := 0x5051544C }

/-- Linear `OpenPermit` transition: opens `kdfSseBody` **only after** `ctCommitted = true`. -/
@[expose] def pqtlsnOpenSseBody (tr : PqtlsnTranscript) : PqtlsnTranscript :=
  if tr.ctCommitted then { tr with phase := .bodyOpened } else tr

/-- Scopes revealed to the verifier/notary in the current `pqtlsn` phase. -/
@[expose] def pqtlsnVisibleScopes (tr : PqtlsnTranscript) : List KdfScope :=
  match tr.phase with
  | .closed     => []
  | .bodyOpened => [.sseBody]

/-- **`pqtlsn` Header Redaction & Commit-Before-Open (`pqtlsn_auth_header_remains_hidden_after_body_open`):**
1. Even after `pqtlsnOpenSseBody`, `.authHeader` is NEVER in `pqtlsnVisibleScopes`.
2. Before `ctCommitted = true`, opening a `.closed` transcript reveals zero scopes.
3. The `.authHeader` and `.sseBody` KDF keys are collision-resistantly disjoint. -/
theorem pqtlsn_auth_header_remains_hidden_after_body_open (H : Hash256 → Hash256 → Hash256)
    (masterSecret : Hash256) (tr : PqtlsnTranscript) :
    KdfScope.authHeader ∉ pqtlsnVisibleScopes (pqtlsnOpenSseBody tr) ∧
    (tr.ctCommitted = false → tr.phase = .closed →
      pqtlsnVisibleScopes (pqtlsnOpenSseBody tr) = []) ∧
    (derivePqtlsnScopeKey H masterSecret .authHeader =
     derivePqtlsnScopeKey H masterSecret .sseBody → Hash256Collision H) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold pqtlsnOpenSseBody
    cases hCom : tr.ctCommitted with
    | true =>
      simp only [↓reduceIte, pqtlsnVisibleScopes, List.mem_singleton]
      intro h; cases h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, pqtlsnVisibleScopes]
      cases hPh : tr.phase with
      | closed => simp only [List.not_mem_nil, not_false_eq_true]
      | bodyOpened =>
        simp only [List.mem_singleton]
        intro h; cases h
  · intro hNoCom hCl
    simp only [pqtlsnOpenSseBody, hNoCom, Bool.false_eq_true, ↓reduceIte, pqtlsnVisibleScopes, hCl]
  · intro hKeyEq
    unfold derivePqtlsnScopeKey at hKeyEq
    have hTagNe : ({ w0 := 1, w1 := 0, w2 := 0, w3 := 0x5051544C } : Hash256) ≠
                  ({ w0 := 2, w1 := 0, w2 := 0, w3 := 0x5051544C } : Hash256) := by
      intro hEq
      have h0 : (1 : UInt64) = 2 := congrArg Hash256.w0 hEq
      cases h0
    exact ⟨masterSecret, { w0 := 1, w1 := 0, w2 := 0, w3 := 0x5051544C },
           masterSecret, { w0 := 2, w1 := 0, w2 := 0, w3 := 0x5051544C },
           Or.inr hTagNe, hKeyEq⟩

/-- Deterministic dCBOR tree value for `Keygate` `DcborTreeAut` tool-call confinement
(omits `deriving Repr` on recursive inductive to stay 100% `partial`-free). -/
inductive DcborVal where
  | uint  (n : Nat)
  | text  (tag : Nat)
  | array (items : List DcborVal)

/-- Deterministic hedge-automaton policy bounding allowed root tags, depth, and array arity. -/
structure DcborPolicy where
  allowedTags : List Nat
  maxDepth    : Nat
  maxArity    : Nat
  deriving DecidableEq, Repr, Inhabited

mutual
  /-- Deterministic hedge-automaton checker (`DcborTreeAut`) for structured tool-call confinement. -/
  @[expose] def checkDcborPolicy (pol : DcborPolicy) (depth : Nat) : DcborVal → Bool
    | .uint _ => decide (depth ≤ pol.maxDepth)
    | .text tag => decide (depth ≤ pol.maxDepth) && pol.allowedTags.contains tag
    | .array items =>
      decide (depth < pol.maxDepth) &&
      decide (items.length ≤ pol.maxArity) &&
      checkDcborList pol (depth + 1) items

  @[expose] def checkDcborList (pol : DcborPolicy) (depth : Nat) : List DcborVal → Bool
    | [] => true
    | v :: vs => checkDcborPolicy pol depth v && checkDcborList pol depth vs
end

/-- `Keygate` capability lookup verdict: all failure modes collapse to uniform `.denied`. -/
inductive KeygateVerdict where
  | allowed (token : Hash256)
  | denied
  deriving DecidableEq, Repr, Inhabited

/-- Internal failure reasons hidden behind `Keygate`'s uniform `.denied` refusal surface. -/
inductive DenialReason where
  | revokedCap
  | unknownKey
  | policyRejected
  deriving DecidableEq, Repr, Inhabited

/-- Uniform refusal constructor erasing all internal denial causes. -/
@[expose] def keygateRefuse (_reason : DenialReason) : KeygateVerdict :=
  .denied

/-- **Zero Membership-Oracle Refusal Uniformity (`uniform_refusal_hides_revocation_reason`):**
Every internal denial reason maps to the exact same `.denied` verdict. -/
theorem uniform_refusal_hides_revocation_reason (r₁ r₂ : DenialReason) :
    keygateRefuse r₁ = keygateRefuse r₂ ∧ keygateRefuse r₁ = .denied :=
  ⟨rfl, rfl⟩

/-- Integral-domain cancellation predicate on `Aurora.Proof.MBP.CommRingModel`. -/
@[expose] def IsIntegralDomain {R : Type} (C : CommRingModel R) : Prop :=
  ∀ a b : R, C.mul a b = C.zero → a = C.zero ∨ b = C.zero

/-- Closed non-vacuous witness establishing `IsIntegralDomain` on `intRingModel`. -/
theorem isIntegralDomain_int_witness : IsIntegralDomain intRingModel := by
  intro a b h
  exact Int.mul_eq_zero.mp h

/-- Field-polymorphic degree-1 Shamir double-show tag: `tag(x) = s + k · x`. -/
@[expose] def shamirTag {R : Type} (C : CommRingModel R) (s k x : R) : R :=
  C.add s (C.mul k x)

private theorem ring_sub_eq_zero_iff {R : Type} (C : CommRingModel R) (a b : R) :
    C.add a (C.neg b) = C.zero ↔ a = b := by
  constructor
  · intro h
    calc
      a = C.add a C.zero := (C.add_zero a).symm
      _ = C.add a (C.add (C.neg b) b) := by rw [C.add_left_neg]
      _ = C.add (C.add a (C.neg b)) b := (C.add_assoc a (C.neg b) b).symm
      _ = C.add C.zero b := by rw [h]
      _ = b := C.zero_add b
  · intro h
    subst h
    exact C.add_right_neg a

private theorem ring_neg_add {R : Type} (C : CommRingModel R) (a b : R) :
    C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  have hZero : C.add (C.add a b) (C.add (C.neg a) (C.neg b)) = C.zero := by
    rw [C.add_four_interchange, C.add_right_neg, C.add_right_neg, C.add_zero]
  calc
    C.neg (C.add a b)
      = C.add (C.neg (C.add a b)) C.zero := (C.add_zero _).symm
    _ = C.add (C.neg (C.add a b)) (C.add (C.add a b) (C.add (C.neg a) (C.neg b))) := by
        rw [hZero]
    _ = C.add (C.add (C.neg (C.add a b)) (C.add a b)) (C.add (C.neg a) (C.neg b)) :=
        (C.add_assoc _ _ _).symm
    _ = C.add C.zero (C.add (C.neg a) (C.neg b)) := by rw [C.add_left_neg]
    _ = C.add (C.neg a) (C.neg b) := C.zero_add _

private theorem ring_mul_neg_right {R : Type} (C : CommRingModel R) (a b : R) :
    C.mul a (C.neg b) = C.neg (C.mul a b) := by
  have hZero : C.add (C.mul a b) (C.mul a (C.neg b)) = C.zero := by
    rw [← C.left_distrib, C.add_right_neg, C.mul_zero]
  calc
    C.mul a (C.neg b)
      = C.add C.zero (C.mul a (C.neg b)) := (C.zero_add _).symm
    _ = C.add (C.add (C.neg (C.mul a b)) (C.mul a b)) (C.mul a (C.neg b)) := by
        rw [C.add_left_neg]
    _ = C.add (C.neg (C.mul a b)) (C.add (C.mul a b) (C.mul a (C.neg b))) :=
        C.add_assoc _ _ _
    _ = C.add (C.neg (C.mul a b)) C.zero := by rw [hZero]
    _ = C.neg (C.mul a b) := C.add_zero _

private theorem ring_mul_neg_left {R : Type} (C : CommRingModel R) (a b : R) :
    C.mul (C.neg a) b = C.neg (C.mul a b) := by
  rw [C.mul_comm, ring_mul_neg_right, C.mul_comm]

/-- **Field-Polymorphic Shamir Double-Show Secret Extraction (`shamir_double_show_extracts_secret_line`):**
Over ANY commutative ring `C : CommRingModel R` satisfying `IsIntegralDomain C`:
1. Two shows at `x₁, x₂` satisfy exact slope linearity: `t₁ - t₂ = k · (x₁ - x₂)`.
2. For `x₁ ≠ x₂`, any pair `(s', k')` matching both tags MUST satisfy `k' = k` and `s' = s`
   (unique extraction of the secret line).
3. Single-show uniformity: for any invertible challenge `x` (`x · xInv = 1`), any two secrets
   `s₁, s₂` admit matching masks `k₁, k₂` producing the exact same single tag. -/
theorem shamir_double_show_extracts_secret_line {R : Type}
    (C : CommRingModel R) (hDom : IsIntegralDomain C)
    (s k x₁ x₂ : R) :
    C.add (shamirTag C s k x₁) (C.neg (shamirTag C s k x₂)) =
      C.mul k (C.add x₁ (C.neg x₂)) ∧
    (x₁ ≠ x₂ → ∀ s' k' : R,
      shamirTag C s' k' x₁ = shamirTag C s k x₁ →
      shamirTag C s' k' x₂ = shamirTag C s k x₂ →
      k' = k ∧ s' = s) ∧
    (∀ s₂ x xInv : R, C.mul x xInv = C.one →
      ∃ k₂ : R, shamirTag C s₂ k₂ x = shamirTag C s k x) := by
  have hDiff : ∀ (a b u v : R),
      C.add (shamirTag C a b u) (C.neg (shamirTag C a b v)) = C.mul b (C.add u (C.neg v)) := by
    intro a b u v
    unfold shamirTag
    rw [ring_neg_add C a (C.mul b v), C.add_four_interchange, C.add_right_neg, C.zero_add,
        ← ring_mul_neg_right C b v, ← C.left_distrib]
  refine ⟨hDiff s k x₁ x₂, ?_, ?_⟩
  · intro hNe s' k' h1 h2
    have hSlopeEq : C.mul k' (C.add x₁ (C.neg x₂)) = C.mul k (C.add x₁ (C.neg x₂)) := by
      rw [← hDiff s' k' x₁ x₂, ← hDiff s k x₁ x₂, h1, h2]
    have hProdZero : C.mul (C.add k' (C.neg k)) (C.add x₁ (C.neg x₂)) = C.zero := by
      rw [C.right_distrib, ring_mul_neg_left C k, hSlopeEq, C.add_right_neg]
    have hXDiffNe : C.add x₁ (C.neg x₂) ≠ C.zero := fun hz =>
      hNe ((ring_sub_eq_zero_iff C x₁ x₂).mp hz)
    have hkEq : k' = k := by
      cases hDom _ _ hProdZero with
      | inl hk0 => exact (ring_sub_eq_zero_iff C k' k).mp hk0
      | inr hx0 => exact absurd hx0 hXDiffNe
    subst hkEq
    have hsZero : C.add s' (C.neg s) = C.zero := by
      unfold shamirTag at h1
      have hSub : C.add (C.add s' (C.mul k' x₁)) (C.neg (C.add s (C.mul k' x₁))) = C.zero := by
        rw [h1, C.add_right_neg]
      rw [ring_neg_add C s (C.mul k' x₁), C.add_four_interchange, C.add_right_neg, C.add_zero] at hSub
      exact hSub
    exact ⟨rfl, (ring_sub_eq_zero_iff C s' s).mp hsZero⟩
  · intro s₂ x xInv hInv
    refine ⟨C.add k (C.mul (C.add s (C.neg s₂)) xInv), ?_⟩
    unfold shamirTag
    rw [C.right_distrib, C.mul_assoc, C.mul_comm xInv x, hInv, C.mul_one,
        ← C.add_assoc, C.add_comm s₂ (C.mul k x), C.add_assoc (C.mul k x) s₂,
        C.add_comm s₂ (C.add s (C.neg s₂)), C.add_assoc, C.add_left_neg, C.add_zero, C.add_comm]

/-- State of one hop in an unbounded-hop (`H = ∞`) telescoping lattice PTLC. -/
inductive PtlcState where
  | pending
  | unlocked
  | locked
  deriving DecidableEq, Repr, Inhabited

/-- One PTLC hop carrying its hop secret `s_i`, adaptor offset `δ_i`, local norm, and state. -/
structure PtlcHop where
  hopSecret    : UInt64
  adaptorDelta : UInt64
  localNorm    : Nat
  state        : PtlcState
  deriving DecidableEq, Repr, Inhabited

/-- Adaptor lock `L_i = s_i ⊕ δ_i` linking adjacent hops with constant $O(1)$ norm. -/
@[expose] def ptlcHopLock (h : PtlcHop) : UInt64 :=
  h.hopSecret ^^^ h.adaptorDelta

/-- Maximum lattice norm observed across a PTLC chain of arbitrary hop count `H`. -/
@[expose] def ptlcChainMaxNorm : List PtlcHop → Nat
  | [] => 0
  | h :: hs => Nat.max h.localNorm (ptlcChainMaxNorm hs)

/-- Check that an arbitrary-length `H`-hop PTLC chain satisfies the $O(1)$ local norm bound
`boundB` and exact adjacent telescoping (`h_i.hopSecret == h_{i+1}.hopSecret ^^^ h_i.adaptorDelta`). -/
@[expose] def telescopingPtlc (boundB : Nat) : List PtlcHop → Bool
  | [] => true
  | [h] => decide (h.localNorm ≤ boundB)
  | h₁ :: h₂ :: rest =>
    decide (h₁.localNorm ≤ boundB) &&
    (h₁.hopSecret == (h₂.hopSecret ^^^ h₁.adaptorDelta)) &&
    telescopingPtlc boundB (h₂ :: rest)

/-- Attempt to unlock a PTLC hop with a revealed secret (terminal `.locked` guards refuse unlock). -/
@[expose] def settlePtlcHop (h : PtlcHop) (revealedSecret : UInt64) : PtlcHop :=
  match h.state with
  | .pending => if revealedSecret == h.hopSecret then { h with state := .unlocked } else h
  | .unlocked => h
  | .locked => h

/-- **Unbounded-Hop Constant-Norm & Atomic PTLC (`ptlc_unbounded_hops_constant_norm_and_atomic`):**
1. For ANY hop list of arbitrary length `H` accepted by `telescopingPtlc boundB`, the chain's
   maximum norm stays bounded by `boundB` (`O(1)`, zero `H`-fold norm growth).
2. In any valid adjacent telescoping pair `h₁, h₂`, revealing `h₂.hopSecret` deterministically
   unlocks `h₁` via `h₂.hopSecret ^^^ h₁.adaptorDelta`.
3. Any terminal `.locked` hop can never be unlocked, blocking partial-hop griefing. -/
theorem ptlc_unbounded_hops_constant_norm_and_atomic (boundB : Nat) :
    (∀ hops : List PtlcHop,
      telescopingPtlc boundB hops = true → ptlcChainMaxNorm hops ≤ boundB) ∧
    (∀ h₁ h₂ : PtlcHop, ∀ rest : List PtlcHop,
      telescopingPtlc boundB (h₁ :: h₂ :: rest) = true →
      h₁.state = .pending →
      (settlePtlcHop h₁ (h₂.hopSecret ^^^ h₁.adaptorDelta)).state = .unlocked) ∧
    (∀ h : PtlcHop, ∀ secret : UInt64,
      h.state = .locked → (settlePtlcHop h secret).state = .locked) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hops
    induction hops with
    | nil =>
      intro _
      exact Nat.zero_le boundB
    | cons h hs ih =>
      cases hs with
      | nil =>
        intro hVal
        simp only [telescopingPtlc, decide_eq_true_eq] at hVal
        simp only [ptlcChainMaxNorm]
        exact Nat.max_le.mpr ⟨hVal, Nat.zero_le boundB⟩
      | cons h₂ rest =>
        intro hVal
        simp only [telescopingPtlc, Bool.and_eq_true, decide_eq_true_eq] at hVal
        have hTail := ih hVal.2
        simp only [ptlcChainMaxNorm] at hTail ⊢
        exact Nat.max_le.mpr ⟨hVal.1.1, hTail⟩
  · intro h₁ h₂ rest hVal hPend
    simp only [telescopingPtlc, Bool.and_eq_true, beq_iff_eq] at hVal
    have hSec : h₂.hopSecret ^^^ h₁.adaptorDelta = h₁.hopSecret := hVal.1.2.symm
    simp only [settlePtlcHop, hPend, hSec, beq_self_eq_true, ↓reduceIte]
  · intro h secret hLock
    simp only [settlePtlcHop, hLock]

/-! ## 3. `DreggFi` (`Pool5JoinSplit`, Reclaim Nullifiers, `ERC-4626`, Dark CoW, `180 B` SURBs, & 1-Tx Slashing) -/

/-- `Pool5JoinSplit` 4-ary depth-16 Keccak note tree parameters (`4^16 = 2^32` leaves). -/
@[expose] def pool5Arity : Nat := 4
@[expose] def pool5Depth : Nat := 16

/-- Distinct domain tags separating `jsRouteTag` from `jsBindTag`. -/
@[expose] def jsRouteTag : UInt64 := 0x504F4F4C35524F55
@[expose] def jsBindTag  : UInt64 := 0x504F4F4C3542494E

/-- Strict 64-bit unsigned overflow ceiling (`2^64`). -/
@[expose] def u64Ceiling : Nat := 18446744073709551616

/-- Structural sum of a list of natural values. -/
@[expose] def listSumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSumNat xs

/-- `Pool5JoinSplit` shielded transaction statement with domain tags and 64-bit amounts. -/
structure Pool5JoinSplitTx where
  inValues       : List Nat
  outValues      : List Nat
  publicDeposit  : Nat
  publicWithdraw : Nat
  relayerFee     : Nat
  routeTag       : UInt64
  bindTag        : UInt64
  deriving DecidableEq, Repr

/-- `Pool5JoinSplit` verifier checking domain separation, 64-bit non-overflow, and value conservation. -/
@[expose] def checkPool5JoinSplit (tx : Pool5JoinSplitTx) : Bool :=
  (tx.routeTag == jsRouteTag) &&
  (tx.bindTag == jsBindTag) &&
  (tx.routeTag != tx.bindTag) &&
  decide (listSumNat tx.inValues + tx.publicDeposit < u64Ceiling) &&
  decide (listSumNat tx.outValues + tx.publicWithdraw + tx.relayerFee < u64Ceiling) &&
  (listSumNat tx.inValues + tx.publicDeposit ==
   listSumNat tx.outValues + tx.publicWithdraw + tx.relayerFee)

/-- **`Pool5JoinSplit` Value Conservation (`pool5JoinSplit_value_conserved`):**
Any accepted `Pool5JoinSplitTx` strictly conserves value without 64-bit wraparound and keeps
`jsRouteTag ≠ jsBindTag`. -/
theorem pool5JoinSplit_value_conserved (tx : Pool5JoinSplitTx)
    (hOk : checkPool5JoinSplit tx = true) :
    listSumNat tx.inValues + tx.publicDeposit =
      listSumNat tx.outValues + tx.publicWithdraw + tx.relayerFee ∧
    listSumNat tx.inValues + tx.publicDeposit < u64Ceiling ∧
    tx.routeTag ≠ tx.bindTag := by
  simp only [checkPool5JoinSplit, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    decide_eq_true_eq] at hOk
  exact ⟨hOk.2, hOk.1.1.2, hOk.1.1.1.2⟩

/-- Uniform shielded memo length (`6,386 B`) and `P_pend` sender-reclaim timelock (`7` days). -/
@[expose] def uniformMemoBytes : Nat := 6386
@[expose] def pendingReclaimDays : Nat := 7

/-- Dual spend paths for a shielded note: immediate recipient claim or 7-day sender `P_pend` reclaim. -/
inductive NoteClaimPath where
  | recipientClaim
  | senderReclaim (elapsedDays : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Path-independent note nullifier derivation: recipient claim and 7-day sender reclaim derive the
**exact same** 256-bit nullifier. -/
@[expose] def deriveNoteNullifier (H : Hash256 → Hash256 → Hash256)
    (noteCm spendTag : Hash256) (_path : NoteClaimPath) : Hash256 :=
  H noteCm spendTag

/-- Spend-ledger tracking burned 256-bit nullifiers. -/
structure NullifierLedger where
  spent : Hash256 → Bool

/-- Attempt to spend a shielded note along `path`, enforcing the 7-day timelock on `.senderReclaim`
and rejecting any already-spent nullifier. -/
@[expose] def spendNoteWithPath (H : Hash256 → Hash256 → Hash256) (ledger : NullifierLedger)
    (noteCm spendTag : Hash256) (path : NoteClaimPath) : Option NullifierLedger :=
  let pathAllowed :=
    match path with
    | .recipientClaim  => true
    | .senderReclaim d => decide (pendingReclaimDays ≤ d)
  let nf := deriveNoteNullifier H noteCm spendTag path
  if pathAllowed && !(ledger.spent nf) then
    some { spent := fun x => ledger.spent x || (x == nf) }
  else
    none

/-- **Shared Recipient / 7-Day Reclaim Nullifier (`recipient_and_reclaim_share_nullifier_no_double_spend`):**
1. Recipient claim and 7-day sender reclaim produce the identical 256-bit nullifier.
2. Once either path succeeds on `ledger` producing `ledger'`, EVERY subsequent spend attempt
   (whether recipient claim or sender reclaim) on `ledger'` is permanently rejected (`none`). -/
theorem recipient_and_reclaim_share_nullifier_no_double_spend (H : Hash256 → Hash256 → Hash256)
    (ledger ledger' : NullifierLedger) (noteCm spendTag : Hash256)
    (p₁ p₂ : NoteClaimPath) (days : Nat)
    (hSpent : spendNoteWithPath H ledger noteCm spendTag p₁ = some ledger') :
    deriveNoteNullifier H noteCm spendTag .recipientClaim =
      deriveNoteNullifier H noteCm spendTag (.senderReclaim days) ∧
    spendNoteWithPath H ledger' noteCm spendTag p₂ = none := by
  refine ⟨rfl, ?_⟩
  unfold spendNoteWithPath at hSpent
  cases p₁ with
  | recipientClaim =>
    dsimp only at hSpent
    split at hSpent
    · injection hSpent with hEq
      subst hEq
      unfold spendNoteWithPath
      dsimp only [deriveNoteNullifier]
      simp only [beq_self_eq_true, Bool.or_true, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
    · cases hSpent
  | senderReclaim d =>
    dsimp only at hSpent
    split at hSpent
    · injection hSpent with hEq
      subst hEq
      unfold spendNoteWithPath
      dsimp only [deriveNoteNullifier]
      simp only [beq_self_eq_true, Bool.or_true, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
    · cases hSpent

/-- `ERC-4626` virtual share offset `V = 10^6` defending against first-depositor inflation attacks. -/
@[expose] def erc4626VirtualOffset : Nat := 1000000

/-- `ERC-4626` `previewDeposit` with virtual shares `V = 10^6` and `+1` virtual asset guard. -/
@[expose] def erc4626PreviewDeposit (assets totalSupply totalAssets : Nat) : Nat :=
  (assets * (totalSupply + erc4626VirtualOffset)) / (totalAssets + 1)

/-- `ERC-4626` `previewRedeem` with matching virtual shares `V = 10^6` and `+1` virtual asset guard. -/
@[expose] def erc4626PreviewRedeem (shares totalSupply totalAssets : Nat) : Nat :=
  (shares * (totalAssets + 1)) / (totalSupply + erc4626VirtualOffset)

/-- **`ERC-4626` Virtual-Offset Inflation-Attack Defense (`erc4626_virtual_offset_prevents_donation_rounding_theft`):**
Consider an attacker who mints `1` initial share for `1` asset (`totalSupply = 1`) and donates
`donation` assets (`totalAssets = 1 + donation`), followed by a victim deposit of `victimAssets`:
1. Whenever `1 + donation + 1 ≤ victimAssets * (1 + V)`, the victim receives `≥ 1` shares (zero
   rounding-to-zero theft).
2. Whenever `victimAssets + 1 < V * (1 + donation)`, redeeming the attacker's `1` share after the
   victim's deposit yields strictly less than the attacker's `1 + donation` cost (strict net loss
   for the attacker!). -/
theorem erc4626_virtual_offset_prevents_donation_rounding_theft
    (donation victimAssets : Nat) :
    let sharesV := erc4626PreviewDeposit victimAssets 1 (1 + donation)
    (2 + donation ≤ victimAssets * (1 + erc4626VirtualOffset) → 1 ≤ sharesV) ∧
    (victimAssets + 1 < erc4626VirtualOffset * (1 + donation) →
      erc4626PreviewRedeem 1 (1 + sharesV) (1 + donation + victimAssets) < 1 + donation) := by
  dsimp only
  constructor
  · intro hGe
    unfold erc4626PreviewDeposit
    have hDenPos : 0 < 1 + donation + 1 := by omega
    exact (Nat.le_div_iff_mul_le hDenPos).mpr (by omega)
  · intro hLt
    unfold erc4626PreviewRedeem
    have hDenPos : 0 < 1 + erc4626PreviewDeposit victimAssets 1 (1 + donation) + erc4626VirtualOffset := by
      unfold erc4626VirtualOffset; omega
    have hNumLt : 1 * (1 + donation + victimAssets + 1) <
                  (1 + donation) * (1 + erc4626PreviewDeposit victimAssets 1 (1 + donation) + erc4626VirtualOffset) := by
      have h1 : (1 + donation) * (1 + erc4626VirtualOffset) ≤
                (1 + donation) * (1 + erc4626PreviewDeposit victimAssets 1 (1 + donation) + erc4626VirtualOffset) :=
        Nat.mul_le_mul_left (1 + donation) (by omega)
      have h2 : 1 * (1 + donation + victimAssets + 1) <
                (1 + donation) * (1 + erc4626VirtualOffset) := by
        rw [Nat.one_mul, Nat.mul_add, Nat.mul_one, Nat.mul_comm (1 + donation) erc4626VirtualOffset]
        omega
      exact Nat.lt_of_lt_of_le h2 h1
    exact (Nat.div_lt_iff_lt_mul hDenPos).mpr hNumLt

/-- EIP-1153 `TSTORE` transient reentrancy mutex state. -/
structure TransientLockState where
  tstoreLocked : Bool
  vaultBalance : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Execute `body` inside an EIP-1153 `TSTORE` reentrancy guard (`none` if already locked). -/
@[expose] def withTstoreMutex (st : TransientLockState)
    (body : TransientLockState → TransientLockState) : Option TransientLockState :=
  if st.tstoreLocked then
    none
  else
    let st' := body { st with tstoreLocked := true }
    some { st' with tstoreLocked := false }

/-- **`TSTORE` Reentrancy Lock (`tstore_mutex_blocks_reentrant_call`):**
Any reentrant invocation while `tstoreLocked = true` is unconditionally rejected (`none`). -/
theorem tstore_mutex_blocks_reentrant_call (st : TransientLockState)
    (body : TransientLockState → TransientLockState)
    (hLocked : st.tstoreLocked = true) :
    withTstoreMutex st body = none := by
  simp only [withTstoreMutex, hLocked, ↓reduceIte]

/-- `GR(2^128, 5)` Dark CoW FBA lattice parameters enforcing module rank `κ ≥ 2`
(blocking rank-1 smooth-conductor Ring-SIS weakness). -/
structure DarkCowParams where
  ringLogMod : Nat
  galoisDeg  : Nat
  moduleRank : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Parameter validation gate for `GR(2^128, 5)` Dark CoW (`moduleRank ≥ 2`). -/
@[expose] def DarkCowParams.valid (p : DarkCowParams) : Bool :=
  decide (p.ringLogMod = 128 ∧ p.galoisDeg = 5 ∧ 2 ≤ p.moduleRank) &&
  CryptoAssumptionTag.isFirstClassValid (.moduleSisRankGe2 p.moduleRank)

/-- Rank-1 Ring-SIS is strictly rejected by `DarkCowParams.valid`. -/
theorem darkCowParams_blocks_rank1 (p : DarkCowParams) (hLt : p.moduleRank < 2) :
    p.valid = false := by
  unfold DarkCowParams.valid
  rw [CryptoAssumptionTag.isFirstClassValid_blocks_rank_lt_2 p.moduleRank hLt, Bool.and_false]

/-! ### 3.1 Galois Ring $\mathrm{GR}(2^{128}, 5)$ Base-Ring Zero Divisors, Hensel Unit Lifting, & Teichmüller Unit-Difference Algebra -/

/-- Constructive commutative ring $\mathbb{Z}/2^k\mathbb{Z} = \mathrm{GR}(2^k, 1)$ over `Fin (2^k)`
for any `k > 0` (including the base ring $\mathbb{Z}/2^{128}\mathbb{Z}$ of $\mathrm{GR}(2^{128}, 5)$). -/
@[expose] def zmodPow2RingModel (k : Nat) (hk : 0 < k) : CommRingModel (Fin (2 ^ k)) where
  zero := ⟨0, Nat.two_pow_pos k⟩
  one  := ⟨1 % 2 ^ k, Nat.mod_lt 1 (Nat.two_pow_pos k)⟩
  add  := fun a b => ⟨(a.val + b.val) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
  mul  := fun a b => ⟨(a.val * b.val) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
  neg  := fun a => ⟨(2 ^ k - a.val) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
  add_assoc a b c := by
    apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by
    apply Fin.ext; dsimp only
    rw [Nat.add_comm]
  zero_add a := by
    apply Fin.ext; dsimp only
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_zero a := by
    apply Fin.ext; dsimp only
    rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
  add_left_neg a := by
    apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]
  mul_assoc a b c := by
    apply Fin.ext; dsimp only
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  mul_comm a b := by
    apply Fin.ext; dsimp only
    rw [Nat.mul_comm]
  one_mul a := by
    apply Fin.ext; dsimp only
    have h1 : 1 < 2 ^ k := by
      have h2 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega
    rw [Nat.mod_eq_of_lt h1, Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
  mul_one a := by
    apply Fin.ext; dsimp only
    have h1 : 1 < 2 ^ k := by
      have h2 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega
    rw [Nat.mod_eq_of_lt h1, Nat.mul_one, Nat.mod_eq_of_lt a.isLt]
  zero_mul a := by
    apply Fin.ext; dsimp only
    rw [Nat.zero_mul, Nat.zero_mod]
  mul_zero a := by
    apply Fin.ext; dsimp only
    rw [Nat.mul_zero, Nat.zero_mod]
  left_distrib a b c := by
    apply Fin.ext; dsimp only
    rw [Nat.mul_mod_mod, Nat.mul_add, ← Nat.add_mod]
  right_distrib a b c := by
    apply Fin.ext; dsimp only
    rw [Nat.mod_mul_mod, Nat.add_mul, ← Nat.add_mod]

/-- **Zero-Divisor Witness in $\mathbb{Z}/2^k\mathbb{Z}$ (`zmodPow2_two_is_zero_divisor`):**
For every `k ≥ 2` (in particular `k = 128`, the base ring of $\mathrm{GR}(2^{128}, 5)$), `2` is a
genuine non-zero zero divisor: `2 ≠ 0`, `2^{k-1} ≠ 0`, yet `2 · 2^{k-1} = 0 (mod 2^k)`. -/
theorem zmodPow2_two_is_zero_divisor (k : Nat) (hk : 2 ≤ k) :
    let R := zmodPow2RingModel k (by omega)
    let two : Fin (2 ^ k) := ⟨2, by
      have h4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega⟩
    let half : Fin (2 ^ k) := ⟨2 ^ (k - 1), Nat.pow_lt_pow_right (by decide) (by omega)⟩
    two ≠ R.zero ∧ half ≠ R.zero ∧ R.mul two half = R.zero := by
  intro R two half
  refine ⟨?_, ?_, ?_⟩
  · intro h; have hv := congrArg Fin.val h; dsimp only [two, R, zmodPow2RingModel] at hv; omega
  · intro h
    have hv := congrArg Fin.val h
    dsimp only [half, R, zmodPow2RingModel] at hv
    have hPos : 0 < 2 ^ (k - 1) := Nat.two_pow_pos (k - 1)
    omega
  · apply Fin.ext
    dsimp only [two, half, R, zmodPow2RingModel]
    have hPow : 2 * 2 ^ (k - 1) = 2 ^ k := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
      exact congrArg (2 ^ ·) (by omega)
    rw [hPow, Nat.mod_self]

/-- Constructive 1-bit Hensel lifting computing the multiplicative inverse of any odd `x`
modulo `2^k` in the base ring, including `k = 128`. -/
@[expose] def henselInvModPow2 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x =>
    let y := henselInvModPow2 k x
    let m := 2 ^ (k + 1)
    if (x * y) % m == 1 then y % m else (y + 2 ^ k) % m

/-- **Constructive Hensel Unit Lifting (`henselInvModPow2_spec`):**
Every odd residue `x` (`x % 2 = 1`) is an invertible unit modulo `2^k` for every `k ≥ 1`, with
explicit inverse `henselInvModPow2 k x < 2^k` satisfying `(x * henselInvModPow2 k x) % 2^k = 1`. -/
theorem henselInvModPow2_spec :
    (k : Nat) → (hk : 1 ≤ k) → (x : Nat) → (hOdd : x % 2 = 1) →
    henselInvModPow2 k x < 2 ^ k ∧ (x * henselInvModPow2 k x) % 2 ^ k = 1
  | 0, hk, _, _ => by omega
  | 1, _, x, hOdd => by
    have hBase : henselInvModPow2 1 x = 1 := rfl
    rw [hBase, Nat.pow_one, Nat.mul_one]
    exact ⟨by decide, hOdd⟩
  | k + 2, _, x, hOdd => by
    have ih := henselInvModPow2_spec (k + 1) (by omega) x hOdd
    unfold henselInvModPow2
    dsimp only
    let y := henselInvModPow2 (k + 1) x
    let m := 2 ^ (k + 2)
    have hPosM : 0 < m := Nat.two_pow_pos (k + 2)
    by_cases hHit : (x * y) % m = 1
    · have hBeq : ((x * y) % m == 1) = true := beq_iff_eq.mpr hHit
      rw [hBeq]
      simp only [↓reduceIte]
      refine ⟨Nat.mod_lt y hPosM, ?_⟩
      rw [Nat.mul_mod_mod]
      exact hHit
    · have hBeq : ((x * y) % m == 1) = false := beq_false_of_ne hHit
      rw [hBeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨Nat.mod_lt _ hPosM, ?_⟩
      rw [Nat.mul_mod_mod]
      have hDivMod := Nat.div_add_mod (x * y) (2 ^ (k + 1))
      have hRem : (x * y) % 2 ^ (k + 1) = 1 := ih.2
      rw [hRem] at hDivMod
      let q := (x * y) / 2 ^ (k + 1)
      have hM : m = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1)
      have hQOdd : q % 2 = 1 := by
        by_cases hQ0 : q % 2 = 0
        · exfalso
          have hEq1 : (x * y) % m = 1 := by
            have hMul : x * y = 1 + m * (q / 2) := by
              have hq2 := Nat.div_add_mod q 2
              rw [hQ0, Nat.add_zero] at hq2
              calc x * y = 2 ^ (k + 1) * q + 1 := hDivMod.symm
                _ = 1 + 2 ^ (k + 1) * (2 * (q / 2)) := by rw [hq2, Nat.add_comm]
                _ = 1 + (2 ^ (k + 1) * 2) * (q / 2) := by rw [Nat.mul_assoc]
                _ = 1 + m * (q / 2) := by rw [← hM]
            rw [hMul, Nat.add_mul_mod_self_left]
            have h1LtM : 1 < m := by
              have h4 : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            exact Nat.mod_eq_of_lt h1LtM
          exact hHit hEq1
        · omega
      have hQxEven : (q + x) % 2 = 0 := by omega
      have hQx2 := Nat.div_add_mod (q + x) 2
      rw [hQxEven, Nat.add_zero] at hQx2
      have hProd : x * (y + 2 ^ (k + 1)) = 1 + m * ((q + x) / 2) := by
        calc x * (y + 2 ^ (k + 1))
            = x * y + x * 2 ^ (k + 1) := Nat.mul_add x y (2 ^ (k + 1))
          _ = (2 ^ (k + 1) * q + 1) + 2 ^ (k + 1) * x := by rw [hDivMod, Nat.mul_comm x (2 ^ (k + 1))]
          _ = 1 + (2 ^ (k + 1) * q + 2 ^ (k + 1) * x) := by omega
          _ = 1 + 2 ^ (k + 1) * (q + x) := by rw [← Nat.mul_add]
          _ = 1 + 2 ^ (k + 1) * (2 * ((q + x) / 2)) := by rw [hQx2]
          _ = 1 + (2 ^ (k + 1) * 2) * ((q + x) / 2) := by rw [Nat.mul_assoc]
          _ = 1 + m * ((q + x) / 2) := by rw [← hM]
      rw [hProd, Nat.add_mul_mod_self_left]
      have h1LtM : 1 < m := by
        have h4 : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact Nat.mod_eq_of_lt h1LtM

/-- **Teichmüller Exceptional-Set Unit-Difference Predicate (`IsTeichmullerUnitSet`):**
Every pair of distinct challenges `x ≠ y` in `T` has an invertible difference
`∃ u, u * (x - y) = 1` over `CommRingModel R` — holding in Galois rings $\mathrm{GR}(2^{128}, 5)$
despite zero divisors `2 · 2^{127} = 0`. -/
@[expose] def IsTeichmullerUnitSet {R : Type} (C : CommRingModel R) (T : List R) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∃ u : R, C.mul u (ringSub C x y) = C.one

/-- Closed concrete Gate-4 witness: `[0, 1]` is a Teichmüller unit-difference set in the
zero-divisor base ring $\mathbb{Z}/2^{128}\mathbb{Z}$ (`zmodPow2RingModel 128`), alongside an
explicit Hensel inverse for `3`. The zero divisors are shown by `zmodPow2_two_is_zero_divisor`. -/
theorem gr128_teichmuller_and_hensel_witness :
    let R := zmodPow2RingModel 128 (by decide)
    IsTeichmullerUnitSet R [R.zero, R.one] ∧
    (3 * henselInvModPow2 128 3) % 2 ^ 128 = 1 := by
  intro R
  refine ⟨?_, (henselInvModPow2_spec 128 (by decide) 3 (by decide)).2⟩
  intro x hx y hy hNe
  rcases List.mem_cons.mp hx with rfl | hx1
  · rcases List.mem_cons.mp hy with rfl | hy1
    · exact absurd rfl hNe
    · rcases List.mem_cons.mp hy1 with rfl | hy2
      · refine ⟨R.neg R.one, ?_⟩
        dsimp only [Aurora.Prelude.ringSub, Aurora.Prelude.CommRingModel.ringSub]
        rw [R.zero_add, R.ringMul_neg_right, R.mul_one, R.neg_neg]
      · cases hy2
  · rcases List.mem_cons.mp hx1 with rfl | hx2
    · rcases List.mem_cons.mp hy with rfl | hy1
      · refine ⟨R.one, ?_⟩
        dsimp only [Aurora.Prelude.ringSub, Aurora.Prelude.CommRingModel.ringSub]
        rw [R.neg_zero, R.add_zero, R.mul_one]
      · rcases List.mem_cons.mp hy1 with rfl | hy2
        · exact absurd rfl hNe
        · cases hy2
    · cases hx2

/-- Expose the concrete unit-set predicate directly for the closed-premise audit. -/
theorem gr128_unit_set_witness :
    IsTeichmullerUnitSet (zmodPow2RingModel 128 (by decide))
      [(zmodPow2RingModel 128 (by decide)).zero, (zmodPow2RingModel 128 (by decide)).one] :=
  gr128_teichmuller_and_hensel_witness.1

/-- **Galois-Ring Teichmüller Unit-Difference Shamir Extraction (`galoisRing_teichmuller_unit_diff_shamir_extract`):**
Over ANY commutative ring `CommRingModel R` (including $\mathcal{A}_{\mathrm{GR}}(2^{128}, 5)$
with zero divisors!), given ANY two distinct Teichmüller evaluation points `x₁ ≠ x₂ ∈ T`
(`hTeich : IsTeichmullerUnitSet C T`) and a degree-1 Shamir polynomial `f(x) = s + a · x` with
shares `y₁ = f(x₁)` and `y₂ = f(x₂)`:
1. There exists an invertible difference unit `u` with `u · (x₁ - x₂) = 1`;
2. `u` constructively extracts BOTH the slope `a = u · (y₁ - y₂)` AND the secret constant term
   `s = u · (x₁ · y₂ - x₂ · y₁)`;
3. Any second degree-1 polynomial `(s', a')` agreeing on `(x₁, x₂)` satisfies `s' = s ∧ a' = a`. -/
theorem galoisRing_teichmuller_unit_diff_shamir_extract {R : Type} (C : CommRingModel R)
    (T : List R) (hTeich : IsTeichmullerUnitSet C T)
    (x₁ x₂ s a : R) (hx₁ : x₁ ∈ T) (hx₂ : x₂ ∈ T) (hNe : x₁ ≠ x₂) :
    let y₁ := C.add s (C.mul a x₁)
    let y₂ := C.add s (C.mul a x₂)
    ∃ u : R,
      C.mul u (ringSub C x₁ x₂) = C.one ∧
      C.mul u (ringSub C y₁ y₂) = a ∧
      C.mul u (ringSub C (C.mul x₁ y₂) (C.mul x₂ y₁)) = s ∧
      (∀ s' a' : R,
        C.add s' (C.mul a' x₁) = y₁ →
        C.add s' (C.mul a' x₂) = y₂ →
        s' = s ∧ a' = a) := by
  intro y₁ y₂
  obtain ⟨u, hu⟩ := hTeich x₁ hx₁ x₂ hx₂ hNe
  have hDiffY : ringSub C y₁ y₂ = C.mul a (ringSub C x₁ x₂) := by
    dsimp only [y₁, y₂, Aurora.Prelude.ringSub, Aurora.Prelude.CommRingModel.ringSub]
    rw [C.ringNeg_add_distrib, C.left_distrib, C.ringMul_neg_right]
    calc C.add (C.add s (C.mul a x₁)) (C.add (C.neg s) (C.neg (C.mul a x₂)))
        = C.add (C.add s (C.neg s)) (C.add (C.mul a x₁) (C.neg (C.mul a x₂))) :=
          C.add_four_interchange _ _ _ _
      _ = C.add (C.mul a x₁) (C.neg (C.mul a x₂)) := by rw [C.add_right_neg, C.zero_add]
  have hSlope : C.mul u (ringSub C y₁ y₂) = a := by
    rw [hDiffY, ← C.mul_assoc, C.mul_comm u a, C.mul_assoc, hu, C.mul_one]
  have hCross : ringSub C (C.mul x₁ y₂) (C.mul x₂ y₁) = C.mul s (ringSub C x₁ x₂) := by
    dsimp only [y₁, y₂, Aurora.Prelude.ringSub, Aurora.Prelude.CommRingModel.ringSub]
    rw [C.left_distrib, C.left_distrib, C.ringNeg_add_distrib, C.left_distrib, C.ringMul_neg_right]
    have hMid : C.mul x₁ (C.mul a x₂) = C.mul x₂ (C.mul a x₁) := by
      calc C.mul x₁ (C.mul a x₂)
          = C.mul (C.mul x₁ a) x₂ := (C.mul_assoc _ _ _).symm
        _ = C.mul x₂ (C.mul x₁ a) := C.mul_comm _ _
        _ = C.mul x₂ (C.mul a x₁) := by rw [C.mul_comm x₁ a]
    rw [hMid]
    calc C.add (C.add (C.mul x₁ s) (C.mul x₂ (C.mul a x₁)))
               (C.add (C.neg (C.mul x₂ s)) (C.neg (C.mul x₂ (C.mul a x₁))))
        = C.add (C.add (C.mul x₁ s) (C.neg (C.mul x₂ s)))
                (C.add (C.mul x₂ (C.mul a x₁)) (C.neg (C.mul x₂ (C.mul a x₁)))) :=
          C.add_four_interchange _ _ _ _
      _ = C.add (C.mul x₁ s) (C.neg (C.mul x₂ s)) := by rw [C.add_right_neg, C.add_zero]
      _ = C.add (C.mul s x₁) (C.neg (C.mul s x₂)) := by rw [C.mul_comm x₁ s, C.mul_comm x₂ s]
  have hSecret : C.mul u (ringSub C (C.mul x₁ y₂) (C.mul x₂ y₁)) = s := by
    rw [hCross, ← C.mul_assoc, C.mul_comm u s, C.mul_assoc, hu, C.mul_one]
  refine ⟨u, hu, hSlope, hSecret, ?_⟩
  intro s' a' h1 h2
  have hDiffY' : ringSub C y₁ y₂ = C.mul a' (ringSub C x₁ x₂) := by
    rw [← h1, ← h2]
    dsimp only [Aurora.Prelude.ringSub, Aurora.Prelude.CommRingModel.ringSub]
    rw [C.ringNeg_add_distrib, C.left_distrib, C.ringMul_neg_right]
    calc C.add (C.add s' (C.mul a' x₁)) (C.add (C.neg s') (C.neg (C.mul a' x₂)))
        = C.add (C.add s' (C.neg s')) (C.add (C.mul a' x₁) (C.neg (C.mul a' x₂))) :=
          C.add_four_interchange _ _ _ _
      _ = C.add (C.mul a' x₁) (C.neg (C.mul a' x₂)) := by rw [C.add_right_neg, C.zero_add]
  have haEq : a' = a := by
    calc a' = C.mul a' C.one := (C.mul_one a').symm
      _ = C.mul a' (C.mul u (ringSub C x₁ x₂)) := by rw [hu]
      _ = C.mul u (C.mul a' (ringSub C x₁ x₂)) := by
          rw [← C.mul_assoc, C.mul_comm a' u, C.mul_assoc]
      _ = C.mul u (ringSub C y₁ y₂) := by rw [← hDiffY']
      _ = a := hSlope
  subst haEq
  have hsEq : s' = s := by
    have hCancel := congrArg (fun z => ringSub C z (C.mul a' x₁)) h1
    dsimp only [y₁, Aurora.Prelude.ringSub, Aurora.Prelude.CommRingModel.ringSub] at hCancel
    rw [C.add_assoc, C.add_right_neg, C.add_zero, C.add_assoc, C.add_right_neg, C.add_zero] at hCancel
    exact hCancel
  exact ⟨hsEq, rfl⟩

/-- Constructive Teichmüller Lagrange basis polynomial `L(z) = ∏_{(x_j, u_j) ∈ others} (z - x_j) · u_j`
over any `CommRingModel R`, where `u_j · (x_i - x_j) = 1` for every `j ≠ i`. -/
@[expose] def teichmullerLagrangeEval {R : Type} (C : CommRingModel R)
    (others : List (R × R)) (z : R) : R :=
  others.foldl (fun acc p => C.mul acc (C.mul (ringSub C z p.1) p.2)) C.one

private theorem teichmullerLagrangeEval_mul_shift {R : Type} (C : CommRingModel R)
    (init : R) :
    (others : List (R × R)) → (z : R) →
    others.foldl (fun acc p => C.mul acc (C.mul (ringSub C z p.1) p.2)) init =
      C.mul init (teichmullerLagrangeEval C others z)
  | [], _ => (C.mul_one init).symm
  | p :: rest, z => by
    unfold teichmullerLagrangeEval
    simp only [List.foldl_cons, C.one_mul]
    rw [teichmullerLagrangeEval_mul_shift C (C.mul init (C.mul (ringSub C z p.1) p.2)) rest z,
        teichmullerLagrangeEval_mul_shift C (C.mul (ringSub C z p.1) p.2) rest z,
        C.mul_assoc]

/-- **Galois-Ring Teichmüller Lagrange Kronecker-Delta Property (`galoisRing_teichmuller_lagrange_kronecker`):**
For any target Teichmüller point `x_i` and list `others` of `(x_j, u_j)` pairs satisfying
`u_j · (x_i - x_j) = 1`, the Lagrange polynomial evaluates to `1` at `x_i` and `0` at every
other node `x_j`. The caller supplies the inverse differences for the chosen nodes. -/
theorem galoisRing_teichmuller_lagrange_kronecker {R : Type} (C : CommRingModel R)
    (x_i : R) :
    (others : List (R × R)) →
    (∀ p ∈ others, C.mul p.2 (ringSub C x_i p.1) = C.one) →
    teichmullerLagrangeEval C others x_i = C.one ∧
    (∀ p ∈ others, teichmullerLagrangeEval C others p.1 = C.zero)
  | [], _ => ⟨rfl, fun _ h => by cases h⟩
  | p :: rest, hInv => by
    have hp := hInv p (.head _)
    have hRest := galoisRing_teichmuller_lagrange_kronecker C x_i rest
      (fun q hq => hInv q (.tail _ hq))
    constructor
    · unfold teichmullerLagrangeEval
      simp only [List.foldl_cons, C.one_mul]
      rw [C.mul_comm (ringSub C x_i p.1) p.2, hp]
      exact hRest.1
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hqTail
      · unfold teichmullerLagrangeEval
        simp only [List.foldl_cons, C.one_mul]
        rw [teichmullerLagrangeEval_mul_shift C _ rest q.1,
            ringSub_self C q.1, C.zero_mul, C.zero_mul]
      · unfold teichmullerLagrangeEval
        simp only [List.foldl_cons, C.one_mul]
        rw [teichmullerLagrangeEval_mul_shift C _ rest q.1, hRest.2 q hqTail, C.mul_zero]

/-- Two distinct base-ring points give both an actual extraction and a nonempty basis.
This instantiates the unit-difference hypothesis without assuming a field or an extension. -/
theorem gr128_interpolation_witness :
    let C := zmodPow2RingModel 128 (by decide)
    let s : Fin (2 ^ 128) := ⟨5, by decide⟩
    let a : Fin (2 ^ 128) := ⟨3, by decide⟩
    let y₁ := C.add s (C.mul a C.one)
    let y₀ := C.add s (C.mul a C.zero)
    C.one ≠ C.zero ∧ y₁ ≠ y₀ ∧
    (∃ u, C.mul u (ringSub C y₁ y₀) = a ∧
      C.mul u (ringSub C (C.mul C.one y₀) (C.mul C.zero y₁)) = s ∧
      teichmullerLagrangeEval C [(C.zero, u)] C.one = C.one ∧
      teichmullerLagrangeEval C [(C.zero, u)] C.zero = C.zero) := by
  intro C s a y₁ y₀
  have hNe : C.one ≠ C.zero := by decide
  obtain ⟨u, hu, ha, hs, _⟩ := galoisRing_teichmuller_unit_diff_shamir_extract C
    [C.zero, C.one] gr128_unit_set_witness C.one C.zero s a (.tail _ (.head _)) (.head _) hNe
  have hBasis := galoisRing_teichmuller_lagrange_kronecker C C.one [(C.zero, u)] (by
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact hu)
  exact ⟨hNe, by decide, u, ha, hs, hBasis.1, hBasis.2 _ (.head _)⟩

/-- One limit order in a `GR(2^128, 5)` Frequent Batch Auction. -/
structure DarkCowOrder where
  limitPrice : Nat
  quantity   : Nat
  isBuy      : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Fenchel-dual complementary-slackness clearing batch with uniform `clearPrice`. -/
structure DarkCowClearing where
  clearPrice : Nat
  buyOrders  : List (DarkCowOrder × Nat)
  sellOrders : List (DarkCowOrder × Nat)
  deriving DecidableEq, Repr

/-- Check buy-side complementary slackness: `fill ≤ qty`, `isBuy = true`, and `fill > 0 → clearPrice ≤ limitPrice`. -/
@[expose] def buyOrderSlackOk (clearPrice : Nat) (pair : DarkCowOrder × Nat) : Bool :=
  pair.1.isBuy &&
  decide (pair.2 ≤ pair.1.quantity) &&
  (decide (pair.2 = 0) || decide (clearPrice ≤ pair.1.limitPrice))

/-- Check sell-side complementary slackness: `fill ≤ qty`, `isBuy = false`, and `fill > 0 → limitPrice ≤ clearPrice`. -/
@[expose] def sellOrderSlackOk (clearPrice : Nat) (pair : DarkCowOrder × Nat) : Bool :=
  (!pair.1.isBuy) &&
  decide (pair.2 ≤ pair.1.quantity) &&
  (decide (pair.2 = 0) || decide (pair.1.limitPrice ≤ clearPrice))

/-- Fenchel-dual uniform-clearing-price verifier: total buy fills equal total sell fills and every
positive fill obeys complementary slackness. -/
@[expose] def checkDarkCowClearing (clr : DarkCowClearing) : Bool :=
  (listSumNat (clr.buyOrders.map Prod.snd) == listSumNat (clr.sellOrders.map Prod.snd)) &&
  clr.buyOrders.all (buyOrderSlackOk clr.clearPrice) &&
  clr.sellOrders.all (sellOrderSlackOk clr.clearPrice)

/-- **Fenchel-Dual Uniform Clearing Soundness (`checkDarkCowClearing_supply_eq_demand`):**
Any accepted `DarkCowClearing` balances total demand against total supply identically and
guarantees every filled buy respects `clearPrice ≤ limitPrice` and every filled sell respects
`limitPrice ≤ clearPrice`. -/
theorem checkDarkCowClearing_supply_eq_demand (clr : DarkCowClearing)
    (hOk : checkDarkCowClearing clr = true) :
    listSumNat (clr.buyOrders.map Prod.snd) = listSumNat (clr.sellOrders.map Prod.snd) ∧
    (∀ ord fill, (ord, fill) ∈ clr.buyOrders → 0 < fill → clr.clearPrice ≤ ord.limitPrice) ∧
    (∀ ord fill, (ord, fill) ∈ clr.sellOrders → 0 < fill → ord.limitPrice ≤ clr.clearPrice) := by
  simp only [checkDarkCowClearing, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hOk
  obtain ⟨⟨hBal, hBuy⟩, hSell⟩ := hOk
  refine ⟨hBal, ?_, ?_⟩
  · intro ord fill hMem hPos
    have hS := hBuy (ord, fill) hMem
    simp only [buyOrderSlackOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hS
    cases hS.2 with
    | inl hZ => omega
    | inr hP => exact hP
  · intro ord fill hMem hPos
    have hS := hSell (ord, fill) hMem
    simp only [sellOrderSlackOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hS
    cases hS.2 with
    | inl hZ => omega
    | inr hP => exact hP

/-- Rolling `PendingCut` partial fill splitting `totalQty` into `(filled, residual)`. -/
@[expose] def rollPendingCutPartialFill (totalQty fillQty : Nat) : Option (Nat × Nat) :=
  if fillQty ≤ totalQty then some (fillQty, totalQty - fillQty) else none

/-- Rolling `PendingCut` partial fills conserve total order quantity identically. -/
theorem rollPendingCutPartialFill_conserves_quantity (totalQty fillQty filled residual : Nat)
    (hOk : rollPendingCutPartialFill totalQty fillQty = some (filled, residual)) :
    filled + residual = totalQty := by
  unfold rollPendingCutPartialFill at hOk
  by_cases hLe : fillQty ≤ totalQty
  · simp only [hLe, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hOk
    omega
  · simp only [hLe, ↓reduceIte] at hOk
    cases hOk

/-- Fixed `180 B` triangular-affine `POLYVAL` + `HCTR2` single-use reply block (`SURB`) size. -/
@[expose] def surbPacketBytes : Nat := 180

/-- `180 B` `SURB` hop header carrying `hopIndex`, `surbKeyEpoch`, routing tag, `POLYVAL` MAC,
and `HCTR2` encrypted onion layer. -/
structure SurbHopHeader where
  hopIndex     : Nat
  surbKeyEpoch : Nat
  routingTag   : Hash256
  polyvalMac   : Hash256
  hctr2Payload : Hash256
  deriving DecidableEq, Repr, Inhabited

/-- Stateless onion relay holding only its epoch secret and `0 B` per-flow RAM. -/
structure RelayState where
  epochSecret     : Hash256
  perFlowRamBytes : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Hop-isolated `kdf_scope` key derivation for `180 B` `SURB` peeling. -/
@[expose] def deriveSurbHopKey (H : Hash256 → Hash256 → Hash256)
    (epochSecret : Hash256) (hopIndex surbKeyEpoch : Nat) : Hash256 :=
  H epochSecret
    { w0 := UInt64.ofNat hopIndex
      w1 := UInt64.ofNat surbKeyEpoch
      w2 := 0x5355524231383042
      w3 := 0 }

/-- Stateless `peelSurbHop`: peels one onion hop using `deriveSurbHopKey` without allocating any
per-flow relay state (`relay` returned unchanged with `0` per-flow RAM). -/
@[expose] def peelSurbHop (H : Hash256 → Hash256 → Hash256)
    (relay : RelayState) (hdr : SurbHopHeader) : SurbHopHeader × RelayState :=
  let hopKey := deriveSurbHopKey H relay.epochSecret hdr.hopIndex hdr.surbKeyEpoch
  let nextHdr : SurbHopHeader :=
    { hopIndex     := hdr.hopIndex + 1
      surbKeyEpoch := hdr.surbKeyEpoch
      routingTag   := H hopKey hdr.routingTag
      polyvalMac   := H hopKey hdr.polyvalMac
      hctr2Payload := H hopKey hdr.hctr2Payload }
  (nextHdr, relay)

/-- **Pairwise Hop-Key Disjointness (`surb_hop_keys_pairwise_disjoint`):**
Distinct `(hopIndex, surbKeyEpoch)` pairs (within `64`-bit range) derive distinct hop keys under
`deriveSurbHopKey`, or constructively witness a 256-bit collision in `H`. -/
theorem surb_hop_keys_pairwise_disjoint (H : Hash256 → Hash256 → Hash256)
    (epochSecret : Hash256) (h₁ e₁ h₂ e₂ : Nat)
    (hh₁ : h₁ < 2 ^ 64) (he₁ : e₁ < 2 ^ 64) (hh₂ : h₂ < 2 ^ 64) (he₂ : e₂ < 2 ^ 64)
    (hDiff : h₁ ≠ h₂ ∨ e₁ ≠ e₂)
    (hEq : deriveSurbHopKey H epochSecret h₁ e₁ = deriveSurbHopKey H epochSecret h₂ e₂) :
    Hash256Collision H := by
  let d₁ : Hash256 := { w0 := UInt64.ofNat h₁, w1 := UInt64.ofNat e₁, w2 := 0x5355524231383042, w3 := 0 }
  let d₂ : Hash256 := { w0 := UInt64.ofNat h₂, w1 := UInt64.ofNat e₂, w2 := 0x5355524231383042, w3 := 0 }
  have hNe : d₁ ≠ d₂ := by
    intro hD
    have hw0 : (UInt64.ofNat h₁).toNat = (UInt64.ofNat h₂).toNat := congrArg (fun x => x.w0.toNat) hD
    have hw1 : (UInt64.ofNat e₁).toNat = (UInt64.ofNat e₂).toNat := congrArg (fun x => x.w1.toNat) hD
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hh₁, Nat.mod_eq_of_lt hh₂] at hw0
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt he₁, Nat.mod_eq_of_lt he₂] at hw1
    cases hDiff with
    | inl hh => exact hh hw0
    | inr he => exact he hw1
  unfold deriveSurbHopKey at hEq
  exact ⟨epochSecret, d₁, epochSecret, d₂, Or.inr hNe, hEq⟩

/-- Stateless relay invariant: `peelSurbHop` keeps per-flow RAM at `0 B` and advances `hopIndex`. -/
theorem peelSurbHop_zero_per_flow_ram (H : Hash256 → Hash256 → Hash256)
    (relay : RelayState) (hdr : SurbHopHeader) (hZero : relay.perFlowRamBytes = 0) :
    (peelSurbHop H relay hdr).2.perFlowRamBytes = 0 ∧
    (peelSurbHop H relay hdr).1.hopIndex = hdr.hopIndex + 1 :=
  ⟨hZero, rfl⟩

/-- Self-proving single-message fault classes handled by 1-Tx `SLASH_ATTRIBUTED_FAULT`. -/
inductive AttributedFaultKind where
  | scanColumnFault
  | dropletStripMismatch
  | witnessKemSeedFault
  | beltLatchEquivocation
  | shamirDoubleShow
  deriving DecidableEq, Repr, Inhabited

/-- Input to the court-free 1-Tx `SLASH_ATTRIBUTED_FAULT` entry point. -/
structure FaultSettlementInput where
  faultKind         : AttributedFaultKind
  proofValid        : Bool
  victimPrincipal   : Nat
  unsettledTabClaim : Nat
  workerBond        : Nat
  finderIsWorker    : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Output of 1-Tx `SLASH_ATTRIBUTED_FAULT`: cancels unsettled tab (`$0` victim principal loss),
pays `10%` finder bounty, and burns `90%` of the slashed worker bond. -/
structure FaultSettlementResult where
  victimRecovered     : Nat
  victimPrincipalLoss : Nat
  tabCanceled         : Bool
  finderBounty        : Nat
  burnedStake         : Nat
  remainingWorkerBond : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Execute court-free 1-Tx `SLASH_ATTRIBUTED_FAULT` (requires valid self-proving fault proof and
non-worker `TabPayerProof`). -/
@[expose] def settleAttributedFault (inp : FaultSettlementInput) : Option FaultSettlementResult :=
  if inp.proofValid && !inp.finderIsWorker then
    let bounty := inp.workerBond / 10
    let burned := inp.workerBond - bounty
    some
      { victimRecovered     := inp.victimPrincipal
        victimPrincipalLoss := 0
        tabCanceled         := true
        finderBounty        := bounty
        burnedStake         := burned
        remainingWorkerBond := 0 }
  else
    none

/-- **Zero Victim Principal Loss (`victim_principal_loss_eq_zero`):**
Whenever `settleAttributedFault` accepts a fault proof, the worker's unsettled tab claim is
atomically canceled so the victim recovers `100%` of `victimPrincipal` (`victimPrincipalLoss = 0`). -/
theorem victim_principal_loss_eq_zero (inp : FaultSettlementInput) (res : FaultSettlementResult)
    (hOk : settleAttributedFault inp = some res) :
    res.victimPrincipalLoss = 0 ∧
    res.victimRecovered = inp.victimPrincipal ∧
    res.tabCanceled = true := by
  unfold settleAttributedFault at hOk
  cases hCond : (inp.proofValid && !inp.finderIsWorker) with
  | false =>
    rw [hCond] at hOk
    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    cases hOk
  | true =>
    rw [hCond] at hOk
    simp only [↓reduceIte, Option.some.injEq] at hOk
    subst hOk
    exact ⟨rfl, rfl, rfl⟩

/-- **Exact 10%/90% Slash Conservation (`slashAttributedFault_exact_conservation`):**
Whenever `settleAttributedFault` succeeds, `finderBounty (10%) + burnedStake (90%) = workerBond`,
`remainingWorkerBond = 0`, and `finderBounty * 10 ≤ workerBond`. -/
theorem slashAttributedFault_exact_conservation (inp : FaultSettlementInput)
    (res : FaultSettlementResult) (hOk : settleAttributedFault inp = some res) :
    res.finderBounty + res.burnedStake = inp.workerBond ∧
    res.remainingWorkerBond = 0 ∧
    res.finderBounty * 10 ≤ inp.workerBond := by
  unfold settleAttributedFault at hOk
  cases hCond : (inp.proofValid && !inp.finderIsWorker) with
  | false =>
    rw [hCond] at hOk
    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    cases hOk
  | true =>
    rw [hCond] at hOk
    simp only [↓reduceIte, Option.some.injEq] at hOk
    subst hOk
    dsimp only
    refine ⟨?_, rfl, ?_⟩
    · have hLe : inp.workerBond / 10 ≤ inp.workerBond := Nat.div_le_self inp.workerBond 10
      omega
    · omega

end Aurora.Protocol.CustodyAndDreggFi

end
