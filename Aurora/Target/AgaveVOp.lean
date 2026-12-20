module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveLiveInput

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Mounts.SvmMount Aurora.Target.SbpfV3
open Aurora.Core.Syntax Aurora.Target.Receiver

/-- A signed arithmetic instruction exposes four old-root limbs, four proposed
limbs, epoch, cursor and four proof words. This slice is part of the Agave ABI,
independent of how many scratch locations the allocator needs. -/
@[expose] def vaultInputWords (b : ByteArray) : List UInt64 :=
  VaultLive.readWordsFrom b 31136 14

theorem vaultInputWords_length (b : ByteArray) : (vaultInputWords b).length = 14 :=
  VaultLive.length_readWordsFrom b 31136 14

@[expose] def vaultProofOk (ops : List (VOp UInt64)) (b : ByteArray) : Bool :=
  (evalVProg u64RingModel (vaultInputWords b) ops).2

/-- Small executable settlement example. The four proof limbs at input indices
10..13 satisfy the product and affine constraints. Each is also the increment
of one 64-bit root limb (modulo 2^64). This is a signed arithmetic transition,
not a succinct proof system. -/
@[expose] def vaultVops : List (VOp UInt64) :=
  let proof := (productFoldVops (3 : UInt64) 5).map fun op =>
    match op with
    | .loadInput i => VOp.loadInput (10 + i)
    | op => op
  proof ++ (List.range 4).flatMap fun i =>
    let j := 10 + 4*i
    [.loadInput i, .loadInput (4+i), .subWires (j+1) j, .subWires (j+2) i, .assertZero (j+3)]

end Aurora.Target.ChainPackage
end
