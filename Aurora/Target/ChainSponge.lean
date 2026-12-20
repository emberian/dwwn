module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax
public import Aurora.Exec.KeccakBytes

/-! A transcript challenge shared by the two chains. Both VMs provide Keccak-256
on bytes. This profile keeps the core self-delimiting framing and fixes the
rate to 136 bytes with Keccak padding. The CPU `defaultSponge` profile uses a
128-byte rate with SHA-3 padding and cannot be substituted for it. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage

open Aurora.Core.Syntax Aurora.Exec.KeccakDuplexMerkle

@[expose] def chainWordLE (w : UInt64) : List UInt8 :=
  (List.range 8).map fun j => (w >>> UInt64.ofNat (8*j)).toUInt8

@[expose] def chainFrame (transcript : List UInt64) (cursor : Nat) : ByteArray :=
  ⟨((spongeFrame transcript cursor).flatMap chainWordLE).toArray⟩

@[expose] def onChainSponge (transcript : List UInt64) (cursor : Nat) : UInt64 :=
  (keccak256Bytes (chainFrame transcript cursor)).w0

theorem chainFrame_size (transcript : List UInt64) (cursor : Nat) :
    (chainFrame transcript cursor).size = 8 * (spongeFrame transcript cursor).length := by
  suffices h : ∀ ws, (List.flatMap chainWordLE ws).length = 8 * ws.length from h _
  intro ws
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ,
      chainWordLE, List.length_map, List.length_range, Nat.add_comm]

end Aurora.Target.ChainPackage
end
