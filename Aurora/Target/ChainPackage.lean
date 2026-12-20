module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.BoundKernels
public import Aurora.Target.SbpfShellRead
public import Aurora.Target.SbpfMerkle384Exec
public import Aurora.Target.CancunShellProof
public import Aurora.Target.CancunFlatMerkle384
public import Aurora.Target.BoundPortalRefinement
public import Aurora.Target.AgaveCustodyEntry
public import Aurora.Target.AgaveOpening
public import Aurora.Target.AgaveAprofFixture
public import Aurora.Target.AgaveGf192Sound
public import Aurora.Target.AgaveKeccakJoin
public import Aurora.Target.AgaveWhir384Source
public import Aurora.Target.AgaveWhir384Fold
public import Aurora.Target.AgaveCpiHandoff
public import Aurora.Target.AgaveCounters
public import Aurora.Target.AgaveDeployment

/-!
# Chain packages

The CLI emits `compileBonsaiVault` for the signed eight-account Solana ABI.
Its loaded code walks aligned records, validates multisig custody, gathers
the pinned and signed inputs, verifies staged APRF and optionally a Scaled384
opening, and invokes Token-2022. The proof modules cover individual mounted
blocks and the loaded verifier's account isolation. The transaction gates
exercise CPI and account writeback in the external runtimes.

The separate `AgaveDeployment` example exercises a smaller three-account
calling convention for the live-slot compiler.

`BoundKernels` checks untrusted proof regions on the target VMs.
`BoundPortalRefinement` relates the explicit root/admin constructor and
the generated stateful Cancun program to two Merkle openings, a transcript
challenge and a checked arithmetic relation.
-/
