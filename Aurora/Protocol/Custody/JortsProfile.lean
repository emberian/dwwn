module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public section
namespace Aurora.Protocol.CustodyAndSettlement

/-! ## Native Jorts Keccak wires

Profiles are a closed set. The public key fixes the profile before parsing.
The wire carries a leaf index (except for Guard), a 32-bit counter, a salt,
one node per chain, and the sibling path. Digits and directions are derived.
-/

inductive JortsProfile where
  | ev80_1tx | std128Jorts | std128Guard | cat1_1tx
  deriving DecidableEq, Repr

export JortsProfile (ev80_1tx std128Jorts std128Guard cat1_1tx)

namespace JortsProfile

@[expose] def profileId : JortsProfile → UInt8
  | .ev80_1tx => 1 | .std128Jorts => 2 | .std128Guard => 3 | .cat1_1tx => 4

@[expose] def nBytes : JortsProfile → Nat
  | .ev80_1tx => 20 | .cat1_1tx => 16 | _ => 32

@[expose] def log2W : JortsProfile → Nat
  | .ev80_1tx => 5 | _ => 4

@[expose] def w (p : JortsProfile) : Nat := 2 ^ p.log2W
@[expose] def chains (p : JortsProfile) : Nat := 8 * p.nBytes / p.log2W

@[expose] def targetSum : JortsProfile → Nat
  | .ev80_1tx => 640 | .cat1_1tx => 240 | _ => 560

@[expose] def height : JortsProfile → Nat
  | .std128Guard => 0 | _ => 10

@[expose] def grindLimit : JortsProfile → Nat
  | .cat1_1tx => 2 ^ 22 | _ => 2 ^ 24

@[expose] def leafBytes (p : JortsProfile) : Nat := if p.height = 0 then 0 else 4
@[expose] def chainsOff (p : JortsProfile) : Nat := p.leafBytes + 4 + p.nBytes
@[expose] def pathOff (p : JortsProfile) : Nat := p.chainsOff + p.chains * p.nBytes
@[expose] def wireBytes (p : JortsProfile) : Nat := p.pathOff + p.height * p.nBytes
@[expose] def verifySteps (p : JortsProfile) : Nat := p.chains * (p.w - 1) - p.targetSum

theorem geometry (p : JortsProfile) :
    p.chains * p.log2W = 8 * p.nBytes ∧ 0 < p.targetSum ∧ p.targetSum < p.chains * (p.w-1) ∧
    p.height ≤ 32 ∧ p.chains < 2 ^ 32 ∧ p.w < 2 ^ 32 := by
  cases p <;> decide

/-- Keccak input lengths for message binding, digest grinding, a chain
step, the all-tips fold and each parent. The caller chooses the unit
per input, so the rate and syscall meters share the wire geometry. -/
@[expose] def meter (p : JortsProfile) (cost : Nat → Nat) : Nat :=
  let n := p.nBytes
  cost (16 + 3*n + 32) + cost (16 + n + 32) +
    p.verifySteps * cost (16 + 2*n) + cost (16 + n + p.chains*n) +
    p.height * cost (16 + 3*n)

@[expose] def hashCalls (p : JortsProfile) := p.meter (fun _ => 1)
@[expose] def spongeBlocks (p : JortsProfile) := p.meter (fun n => n / 136 + 1)

/-- Native single-slice sol_keccak256 charges only. The rest of the
instruction, latch and treasury transfer are outside this count. -/
@[expose] def syscallCu (p : JortsProfile) := p.meter (fun n => 85 + max 10 (n / 2))

theorem one_transaction_hash_costs :
    ev80_1tx.hashCalls = 365 ∧ ev80_1tx.spongeBlocks = 369 ∧ ev80_1tx.syscallCu = 41687 ∧
    cat1_1tx.hashCalls = 253 ∧ cat1_1tx.spongeBlocks = 257 := by decide


end JortsProfile

theorem jorts_wire_geometry :
    ev80_1tx.wireBytes = 868 ∧ ev80_1tx.verifySteps = 352 ∧
    cat1_1tx.wireBytes = 696 ∧ cat1_1tx.verifySteps = 240 ∧
    std128Guard.height = 0 ∧ std128Guard.wireBytes = 2084 ∧
    std128Jorts.wireBytes = 2408 ∧ std128Jorts.verifySteps = 400 := by decide

theorem jorts_1tx_mtu :
    ev80_1tx.wireBytes ≤ 1232 ∧ cat1_1tx.wireBytes ≤ 1232 := by decide

/-- Includes the 245-byte treasury transaction envelope of the QSAG profiles. -/
theorem jorts_1tx_with_envelope :
    245 + ev80_1tx.wireBytes < 1232 ∧ 245 + cat1_1tx.wireBytes < 1232 := by decide

end Aurora.Protocol.CustodyAndSettlement
end
