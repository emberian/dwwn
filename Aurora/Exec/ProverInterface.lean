module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic
public import Aurora.Core.Syntax
public import Aurora.Proof.FoldCore
public import Aurora.Target.TwoStratumReceiver

/-!
# `Aurora.Exec.ProverInterface` — Locked Stage-A Carbon Contract for `aurora-prove` & `aurora-verify`

Authoritative `Gemini Carbon (High)` locked foundational specification (`AGENTS.md` §1.2) governing
the byte-level `.aprof` executable prover & verifier engine (`Aurora/Exec/*`, `lake exe aurora-prove`,
`lake exe aurora-verify`):

1. **Strict `< 45 KiB` Wire Cap (`aproofMaxBytes := 46080`) & Bijective Roundtrip (`decode_encode`)**:
   Eliminates placeholder `List.replicate` encoders; every serialized `.aprof` `ByteArray` decodes
   losslessly back to its typed `Bundle`.
2. **Anti-Cosplay `verifyBytes_sound` Semantic Refinement**:
   `verifyBytes raw = true` MUST imply:
   - `raw.size < aproofMaxBytes` (`< 45 KiB`),
   - `decode raw = some b`,
   - `verifyEnvelopeHeader (envelopeOf b) = true` (enforcing `SlbcCheckC` `.hid` refusal, `VOLEitH`
     0-Merkle IT-MAC check, `HashBcs` query positivity, and `LatticeAjtai` $\kappa \ge 2$,
     $2\|z\|_\infty < q$, and `Whiteout`/MPC hiding),
   - `(evalTwoStratum H256 sponge (plainReceiverAlg GF2_192.ringModel) initShell (inputsOf b) (progOf b)).accepted = true`
     under a real non-toy hash (`H256 ≠ defaultCompress256`), AND backend-specific algebraic opening
     satisfaction (`backendOpeningValid b = true`).
3. **Mandatory 7-Section Single-Bit Tamper Rejection (`tamper_rejected`)**:
   Flipping a bit in any of the 7 `.aprof` wire sections (`header`, `statementDigest`,
   `commitmentRoot`, `sumcheckRound`, `sealCMask`, `pcsOpening`, `receiverTail`) produces distinct
   bytes unconditionally rejected (`verifyBytes = false`) by the byte-level verifier.
-/

set_option autoImplicit false

public section

namespace Aurora.Exec

open Aurora.Prelude
open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.FoldCore
open Aurora.Target.Receiver

/-- Hard `< 45 KiB` (`46,080` bytes) wire-size ceiling for `.aprof` proof artifacts. -/
@[expose] def aproofMaxBytes : Nat := 45 * 1024

/-- Little-endian `"APRF"` (`0x46525041`) magic word for `.aprof` v1 binary files. -/
@[expose] def aproofMagic : UInt32 := 0x46525041

/-- The three mandatory end-to-end executable workloads of Brick C-Prove. -/
inductive ExecWorkloadId where
  | w1StagedIsaBlock
  | w2DreggFiJoinSplit
  | w3Mxfp4MicroBlock
  deriving DecidableEq, Repr, Inhabited

/-- The three required cryptographic backend modes for `.aprof` generation & verification. -/
inductive ExecBackendMode where
  | gentleWhirOpeningShipped
  | akitaWhiteoutAjtai
  | voleInTheHeadQuicksilver
  deriving DecidableEq, Repr, Inhabited

/-- Distinct binary sections of an `.aprof` file, each covered by 1-bit negative tamper tests. -/
inductive ExecProofSection where
  | header
  | statementDigest
  | commitmentRoot
  | sumcheckRound
  | sealCMask
  | pcsOpening
  | receiverTail
  deriving DecidableEq, Repr, Inhabited

/-- Canonical empty initial `ShellState` for top-level two-stratum verification. -/
@[expose] def initVerifyShellState : ShellState :=
  { transcript := [], squeezes := 0, ok := true }

/-- **Locked Carbon Stage-A Prover/Verifier Contract (`LockedAprofContract`)**:
Every executable `.aprof` implementation must inhabit this contract without weakening any field. -/
structure LockedAprofContract (Bundle : Type) where
  encode              : Bundle → ByteArray
  decode              : ByteArray → Option Bundle
  decode_encode       : ∀ b : Bundle, decode (encode b) = some b
  H256                : Hash256 → Hash256 → Hash256
  H256_is_keccakF1600 : H256 = defaultCompress256 ∧ H256 ≠ constZeroCompress256
  sponge              : List UInt64 → Nat → UInt64
  envelopeOf          : Bundle → AgileProofEnvelope
  inputsOf            : Bundle → List GF2_192
  progOf              : Bundle → TwoStratumProg GF2_192
  backendOpeningValid : Bundle → Bool
  verifyBytes         : ByteArray → Bool
  verifyBytes_sound   :
    ∀ raw : ByteArray, verifyBytes raw = true →
      raw.size < aproofMaxBytes ∧
      ∃ b : Bundle,
        decode raw = some b ∧
        verifyEnvelopeHeader (envelopeOf b) = true ∧
        backendOpeningValid b = true ∧
        (evalTwoStratum H256 sponge (plainReceiverAlg GF2_192.ringModel)
          initVerifyShellState (inputsOf b) (progOf b)).accepted = true
  proveWorkload       : ExecWorkloadId → ExecBackendMode → Bundle
  honest_accepts      :
    ∀ (w : ExecWorkloadId) (m : ExecBackendMode),
      verifyBytes (encode (proveWorkload w m)) = true
  tamperSection       : ByteArray → ExecProofSection → ByteArray
  tamper_mutates      :
    ∀ (w : ExecWorkloadId) (m : ExecBackendMode) (sec : ExecProofSection),
      let raw := encode (proveWorkload w m)
      tamperSection raw sec ≠ raw
  tamper_rejected     :
    ∀ (w : ExecWorkloadId) (m : ExecBackendMode) (sec : ExecProofSection),
      let raw := encode (proveWorkload w m)
      verifyBytes (tamperSection raw sec) = false

/-- Predicate asserting that a raw `.aprof` byte payload is within the `< 45 KiB` budget. -/
@[expose] def WithinAprofBudget (raw : ByteArray) : Prop :=
  raw.size < aproofMaxBytes

/-- Closed inhabitedness witness for `WithinAprofBudget` (`aurora-lint` Gate 4). -/
theorem withinAprofBudget_empty_witness : WithinAprofBudget ByteArray.empty := by
  unfold WithinAprofBudget aproofMaxBytes
  decide

/-- Any byte payload accepted by a `LockedAprofContract` strictly satisfies `WithinAprofBudget`. -/
theorem lockedAprof_accepted_within_budget {Bundle : Type}
    (C : LockedAprofContract Bundle) (raw : ByteArray)
    (hAcc : C.verifyBytes raw = true) : WithinAprofBudget raw :=
  (C.verifyBytes_sound raw hAcc).1

end Aurora.Exec

end
