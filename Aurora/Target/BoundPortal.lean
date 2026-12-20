module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.CancunMerkle
public import Aurora.Target.BoundReceiver
public import Aurora.Target.EvmStackSched

/-! Runtime specialization of a two-opening receiver. The first proof opens
a leaf of the current root. The second changes just that leaf and checks the
proposed post-root. Only the immediate admin can consume the current epoch.
Merkle words and the transcript are loaded from each transaction. -/

set_option autoImplicit false
set_option maxRecDepth 4096
public section
namespace Aurora.Target.ChainPackage
open Aurora.Core.Syntax Aurora.Prelude Aurora.Mounts.JauneEvmMount
open Aurora.Lift CancunShell

namespace BoundPortal
open Aurora.Target.JauneEvm Aurora.Target.Receiver

/-- The shell supplies the new leaf's four little-endian lanes and a challenge
from the four lanes of the old leaf. Both arithmetic checks run modulo p251. -/
@[expose] def relation : List (VOp Nat) :=
  [.loadInput 0, .loadInput 1, .loadInput 2, .loadInput 3,
   .mulWires 0 1, .subWires 4 2, .assertZero 5,
   .scaleWire 3 0, .scaleWire 5 1, .addWires 6 7,
   .loadInput 4, .addWires 8 9, .subWires 10 3, .assertZero 11]

/-- Public words are the two roots. Proof words are the old leaf, its two
siblings and the new leaf. The openings must follow the same path. -/
@[expose] def rotateReceiver (directions : List Bool) (vops : List (VOp Nat)) :
    BoundTwoStratumProg Nat :=
  ⟨⟨[], [], vops⟩,
   [.verifiedMerkleLeaf 1 0, .verifiedMerkleLeaf 1 1, .verifiedMerkleLeaf 1 2,
    .verifiedMerkleLeaf 1 3, .squeezedChallengeLimb 0 0],
   8, 16, [.verifyMerkle256Dyn 0 0 4 directions, .verifyMerkle256Dyn 12 4 4 directions,
     .absorbProofSlice 0 4, .squeezeChallenge256 0x4155524f5241]⟩

/-- Slots 0, 1, 2 hold the root, admin, and epoch. Six calldata words contain
old leaf, lower and upper sibling, new leaf, epoch and proposed root. -/
@[expose] def header : List UInt8 :=
  emitPush32 (BitVec.ofNat 256 Aurora.Mounts.JauneEvmMount.p251) ++
  [0x36,0x60,192,0x14, 0x33,0x60,1,0x54,0x14,0x16] ++
  cLoad 4 ++ [0x60,2,0x54,0x14,0x16] ++
  cLoad 4 ++ [0x60,1,0x01,0x15,0x15,0x16] ++
  cLoad 0 ++ cLoad 3 ++ [0x14,0x15,0x16]

@[expose] def openings (old new : List MerkleStep256) : List UInt8 :=
  merkle 0 old ++ [0x60,0,0x54,0x14,0x16] ++ cLoad 3 ++
  (new.zipIdx 1).flatMap (fun (s,k) => hashPair s.isRight k) ++
  cLoad 5 ++ [0x14,0x16]

/-- Relocate every scheduled calldata input to the instruction sequence
implementing its source. The rest of the schedule, including spill slots at
128 and above, is unchanged. Shell operations use only bytes 0 through 95. -/
@[expose] def sourceCode : BoundInputSource → List UInt8
  | .verifiedMerkleLeaf 0 j => limb 0 j
  | .verifiedMerkleLeaf 1 j => limb 3 j
  | .squeezedChallengeLimb 0 0 => squeezeLeaf 0
  | _ => [0xfe]

@[expose] def inlineSources (sources : List BoundInputSource) : List CancunOp → List UInt8
  | .push _ offset :: .calldataload :: rest =>
    let read := (sources[offset.toNat/32]?).map sourceCode
    read.getD [0xfe] ++ inlineSources sources rest
  | op :: rest => StackSched.encode op ++ inlineSources sources rest
  | [] => []

@[expose] def arithmetic (p : BoundTwoStratumProg Nat) : List UInt8 :=
  inlineSources p.sources (StackSched.arithmetic p.sources.length p.prog.vops).ops

/-- After the sole success branch, update root and epoch and halt. No store
is reachable before the authorization, two openings and all VOp checks pass. -/
@[expose] def finish : List UInt8 :=
  revertZeroBytes ++
  cLoad 5 ++ [0x60,0,0x55] ++ cLoad 4 ++ [0x60,1,0x01,0x60,2,0x55,0x00]

@[expose] def supported : BoundInputSource → Bool
  | .verifiedMerkleLeaf 0 _ | .verifiedMerkleLeaf 1 _ | .squeezedChallengeLimb 0 0 => true
  | _ => false

/-- This ABI takes a pair of depth-two openings of the same position.
Templates provide the path directions, transcript source and VOp relation.
The root and leaf values supplied to a template never become literals. -/
@[expose] def compile (p : BoundTwoStratumProg Nat) : Option (List UInt8) :=
  match p.dynShell with
  | [.verifyMerkle256Dyn 0 0 4 old, .verifyMerkle256Dyn 12 4 4 new,
      .absorbProofSlice 0 4, .squeezeChallenge256 0x4155524f5241] =>
    if checkDynShell p && p.pubWords == 8 && p.proofWords == 16 &&
        old.length == 2 && old == new && p.sources.all supported then
      let ps := old.map fun side => MerkleStep256.mk default side
      let code := nonpayableGuard ++ header ++ openings ps ps ++ arithmetic p ++ finish
      if checkEip170ByteLength code.length then some code else none
    else none
  | _ => none

@[expose] def template : BoundTwoStratumProg Nat := rotateReceiver [true,false] relation

@[expose] def initLeaf : Hash256 := ⟨7,11,77,76⟩
@[expose] def sibling0 : Hash256 :=
  let x := 0x1111111111111111
  ⟨x,x,x,x⟩
@[expose] def sibling1 : Hash256 :=
  let x := 0x2222222222222222
  ⟨x,x,x,x⟩

@[expose] def rootOf (leaf : Hash256) : EvmWord :=
  packWord (defaultCompress256 sibling1 (defaultCompress256 leaf sibling0))

end BoundPortal

@[expose] def boundPortalRuntime : List UInt8 := (BoundPortal.compile BoundPortal.template).getD []

@[expose] def boundPortalInitialRoot : EvmWord := BoundPortal.rootOf BoundPortal.initLeaf

/-- Public development key for a private-chain demonstration only. -/
@[expose] def boundPortalDemoAdmin : BitVec 160 :=
  0x7E5F4552091A69125d5DfCb7b8C2659029395Bdf

@[expose] def boundPortalFrame (st : EvmWord → EvmWord) (cd : List UInt8)
    (caller : BitVec 160) (value : EvmWord) (gas : Nat) : CancunState :=
  let s := startFrame boundPortalRuntime cd gas st (fun _ => 0)
  {s with world := {s.world with caller, callvalue := value}}

open BoundPortal in
@[expose] def boundPortalSelfTest : Bool := Id.run do
  let r := onChainSponge [7,11,77,76,0x4155524f5241] 0
  let leaf : Hash256 := ⟨2,3,6,21+r⟩
  let out := rootOf leaf
  let packet := packHash initLeaf ++ packHash sibling0 ++ packHash sibling1 ++ packHash leaf ++
    wordToBytes32BE 0 ++ wordToBytes32BE out
  let st := storageSet (storageSet (fun _ => 0) 0 boundPortalInitialRoot) 1
    (BitVec.ofNat 256 boundPortalDemoAdmin.toNat)
  let run := fun d v => runCancunFuel 1024 (boundPortalFrame st d boundPortalDemoAdmin v 120000)
  let .halted u 0 := run packet 0 | return false
  let .halted a 1 := run packet 1 | return false
  let .halted b 1 := run (packet.set 32 0) 0 | return false
  return !u.world.reverted && u.world.storage 0 == out && u.world.storage 2 == 1 &&
    a.world.reverted && b.world.reverted && a.world.storage 0 == st 0 && b.world.storage 0 == st 0

end Aurora.Target.ChainPackage
end
