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
# Shared names for the executable prover and verifier

`aurora-prove` and `aurora-verify` have one proof system: the dynamic circuit
proof of `Aurora.Exec.CircuitDynamic` and its byte codec. The shipped
workloads are statements of that system (`Aurora.Exec.WorkloadStatements`).
This module keeps the workload identifiers, the section tags of the
seven-frame `.aprof` transport still used by the Solana vault's fixed
demonstration packet, and the empty initial shell state.
-/

set_option autoImplicit false

public section

namespace Aurora.Exec

open Aurora.Prelude
open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.FoldCore
open Aurora.Target.Receiver

/-- `< 45 KiB` (`46,080` bytes) ceiling of the seven-frame `.aprof` transport. The dynamic
circuit proof has its own bound, `Circuit384.circuitProofMaxBytes`. -/
@[expose] def aproofMaxBytes : Nat := 45 * 1024

/-- Little-endian `"APRF"` (`0x46525041`) magic word for `.aprof` v1 binary files. -/
@[expose] def aproofMagic : UInt32 := 0x46525041

/-- The three receiver workloads shipped with the executables. -/
inductive ExecWorkloadId where
  | w1StagedIsaBlock
  | w2JoinSplit
  | w3Mxfp4MicroBlock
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

/-- Predicate asserting that a raw `.aprof` byte payload is within the `< 45 KiB` budget. -/
@[expose] def WithinAprofBudget (raw : ByteArray) : Prop :=
  raw.size < aproofMaxBytes

/-- Closed inhabitedness witness for `WithinAprofBudget` (`aurora-lint` Gate 4). -/
theorem withinAprofBudget_empty_witness : WithinAprofBudget ByteArray.empty := by
  unfold WithinAprofBudget aproofMaxBytes
  decide

end Aurora.Exec

end
