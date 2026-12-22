module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Custody.JortsAndPir

/-!
# Key generation and signing for the Jorts wire

The counterpart of `verifyJortsKeccakWire`, for programs that hold a key. Every
secret chain start, the public seed and the salts are derived from one 32-byte
secret. A leaf must sign at most one message: the caller owns the leaf counter
and must record it as used before releasing a signature.

`jortsSign` runs the verifier on its own output, so it never returns a
signature that would be rejected. `tools/check_jorts.py` is an independent
signer in Python and checks the verifier separately.
-/

set_option autoImplicit false

@[expose] public section
namespace Aurora.Protocol.CustodyAndSettlement

open Aurora.Prelude (Hash256)
open Aurora.Exec.KeccakDuplexMerkle (keccak256Bytes hash256ToBytes)

/-- A value derived from the secret. The profile, the role and both indices
are framed at fixed width before the variable part. -/
def jortsDerive (p : JortsProfile) (secret : ByteArray) (role : UInt8) (i j : Nat)
    (extra : ByteArray := .empty) : ByteArray :=
  let head := ([0x4a, 0x53, p.profileId, role] ++ KeccakAdrs.le4 (.ofNat i) ++
    KeccakAdrs.le4 (.ofNat j)).toByteArray
  (hash256ToBytes (keccak256Bytes (head ++ secret ++ extra))).extract 0 p.nBytes

def jortsPublicSeed (p : JortsProfile) (secret : ByteArray) : ByteArray :=
  jortsDerive p secret 0 0 0

/-- The node of a chain after `digit` steps. -/
def jortsChainNode (p : JortsProfile) (seed secret : ByteArray) (leaf chain digit : Nat) :
    ByteArray :=
  jortsAdvance (fun i => jortsWireHash p
    (.chainStep p (.ofNat leaf) (.ofNat chain) (.ofNat i)) seed) 0 digit
    (jortsDerive p secret 1 leaf chain)

def jortsLeaf (p : JortsProfile) (seed secret : ByteArray) (leaf : Nat) : ByteArray :=
  jortsWireHash p (.tipFold p (.ofNat leaf)) seed
    ((List.range p.chains).foldl (fun buf chain =>
      buf ++ jortsChainNode p seed secret leaf chain (p.w - 1)) ByteArray.empty)

/-- All leaf commitments, computed in parallel. -/
def jortsLeaves (p : JortsProfile) (secret : ByteArray) : Array ByteArray :=
  let seed := jortsPublicSeed p secret
  let block := 32
  let tasks := (Array.range ((2 ^ p.height + block - 1) / block)).map fun k => Task.spawn fun _ =>
    (Array.range (min block (2 ^ p.height - k * block))).map fun i =>
      jortsLeaf p seed secret (k * block + i)
  tasks.flatMap Task.get

/-- The tree over the leaves, lowest level first. -/
def jortsTree (p : JortsProfile) (seed : ByteArray) (leaves : Array ByteArray) :
    Array (Array ByteArray) :=
  (List.range p.height).foldl (fun levels level =>
    let below := levels.back?.getD #[]
    levels.push ((Array.range (below.size / 2)).map fun i =>
      jortsWireHash p (.tree p (.ofNat level) (.ofNat i)) seed
        (below.getD (2 * i) .empty ++ below.getD (2 * i + 1) .empty))) #[leaves]

def jortsTreeRoot (tree : Array (Array ByteArray)) : ByteArray :=
  (tree.back?.getD #[]).getD 0 .empty

/-- Try counters until the codeword has the profile's digit sum. The result is
the wire up to the salt, and the digits. -/
def jortsGrind (p : JortsProfile) (seed root salt : ByteArray) (msg : Hash256) (leaf : Nat) :
    Nat → Nat → Option (ByteArray × List Nat)
  | 0, _ => none
  | fuel + 1, ctr =>
    let head := (if p.height = 0 then .empty else (KeccakAdrs.le4 (.ofNat leaf)).toByteArray) ++
      (KeccakAdrs.le4 (.ofNat ctr)).toByteArray ++ salt
    let digits := jortsWireDigits p seed root msg head (.ofNat leaf) (.ofNat ctr)
    if digits.sum = p.targetSum then some (head, digits)
    else jortsGrind p seed root salt msg leaf fuel (ctr + 1)

/-- Sign with one leaf. `tree` is `jortsTree` of the leaf commitments. -/
def jortsSign (p : JortsProfile) (secret : ByteArray) (tree : Array (Array ByteArray))
    (leaf : Nat) (msg : Hash256) : Option ByteArray := do
  let seed := jortsPublicSeed p secret
  let root := jortsTreeRoot tree
  let salt := jortsDerive p secret 2 leaf 0 (hash256ToBytes msg)
  let (head, digits) ← jortsGrind p seed root salt msg leaf p.grindLimit 0
  let opened := digits.zipIdx.foldl (fun buf (digit, chain) =>
    buf ++ jortsChainNode p seed secret leaf chain digit) head
  let sig := (List.range p.height).foldl (fun buf level =>
    buf ++ (tree.getD level #[]).getD (leaf / 2 ^ level ^^^ 1) .empty) opened
  if verifyJortsKeccakWire p seed root msg sig then some sig else none

theorem jortsSign_verifies {p : JortsProfile} {secret : ByteArray}
    {tree : Array (Array ByteArray)} {leaf : Nat} {msg : Hash256} {sig : ByteArray}
    (h : jortsSign p secret tree leaf msg = some sig) :
    verifyJortsKeccakWire p (jortsPublicSeed p secret) (jortsTreeRoot tree) msg sig = true := by
  unfold jortsSign at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · rename_i ok
    cases h
    exact ok
  · cases h

end Aurora.Protocol.CustodyAndSettlement
end
