module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Runtime.WordAndState
public import Aurora.Mounts.JauneEvmMount.Runtime.StepAndFrame
public import Aurora.Mounts.JauneEvmMount.Runtime.FrameRollback
public import Aurora.Mounts.JauneEvmMount.Runtime.KeccakKats

/-!
# Cancun frame instructions and the Aurora portal

The single-frame interpreter follows Jaune's word, memory and storage rows
(`Jaune/Instructions/Table.lean`) and control rules. It does not model calls,
accounts, logs, gas refunds or block context. Unsupported instructions fault.

`MULFIELD` (0x1f, 8 gas) is Aurora's binary-tower draft extension over that
baseline. “EIP-8288” is the project's label for this experiment. Neither Jaune
nor the published EIP-8288 aggregation proposal specifies this opcode.

Import JauneEvmMount for the certified table, sidecar and portal runtime.
-/
