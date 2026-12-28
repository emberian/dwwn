module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Proof.TreeReceipt

/-!
# Pocket withdrawal tree profile

Use the existing four gears, a starting balance of 100, and left-associated
joins in the supplied order. A public record contains the key index, serial
and commitment. These suffice to reconstruct the complete statement and RAM
handoff. This example checks the multiplication rows, not a signature.
-/

set_option autoImplicit false
public section
namespace Aurora.TreeCli
open Aurora.Prelude Aurora.Exec Aurora.Exec.FieldsSoA
open Aurora.Proof.ArbitraryVkTreePcd Aurora.Proof.VirtualSpartanMosaic

abbrev Order := Nat × UInt64

def registry : Registry 1 :=
  ⟨pocketSpec,pocketKeys.filterMap fun k => registerGear pocketSpec k (pocketGear k)⟩

private def names := ["cold","hot","diagonal","upper"]

def parse (arg : String) : Option (List Order) := do
  let entries := arg.splitOn ","
  guard (entries.length ≤ 100)
  entries.mapM fun entry => do
    let [name,num] := entry.splitOn ":" | none
    let idx := names.idxOf name
    guard (idx < pocketKeys.length && num.length ≤ 20)
    let n ← num.toNat?
    guard (n < 2^64)
    return (idx,n.toUInt64)

private def magic : UInt64 := 0x31544b43504e5744

private def build {P A : Type} (rows : List (Order × A))
    (make : RouterKey 1 → Nat → UInt64 → A → Digest384 × P) :
    Option (ProofTree P 1) := do
  guard (!rows.isEmpty && rows.length ≤ 100)
  let mut tree := none
  let mut pre := 100
  for ((idx,serial),arg) in rows do
    let key ← pocketKeys[idx]?
    let v : GF192Word := ⟨serial,1,0⟩
    let debit := pocketDebit v
    guard (debit ≤ pre)
    let post := pre - debit
    let (root,raw) := make key pre serial arg
    let leaf : Packet P 1 :=
      ⟨pocketLayout,pocketStatement key.vk,pocketPorts pre post v,root,raw⟩
    tree := some (match tree with
      | none => ProofTree.leaf leaf
      | some t => ProofTree.step t leaf)
    pre := post
  tree

/-- The supplied salt sources are private. Only their commitments are
written to the public file. -/
def source (orders : List Order) (seeds : List Digest384) : Option (SourceTree 1) := do
  guard (orders.length = seeds.length)
  build (P := LeafWitness 1) (orders.zip seeds) fun key pre serial seed =>
    let salts := Scaled384.deriveSaltSource seed
    let tables := Regression.withdrawalTables key pre serial.toNat false
    let root := commitMosaic384 (Aurora.Proof.MosaicHolography.packMosaicTable
      gf192RingModel pocketLayout tables) (salts 0)
    (root,⟨key,tables,salts⟩)

def statement (orders : List Order) (t : SourceTree 1) : ByteArray :=
  (wordsLE (magic :: orders.length.toUInt64 ::
    (orders.zip t.leaves).flatMap fun ((i,n),l) => i.toUInt64 :: n :: CircuitFS.words l.root)).toByteArray

private def record (ws : List UInt64) : Option ((Order × Digest384) × List UInt64) := do
  let i :: n :: xs := ws | none
  let (root,rest) ← Circuit384.Wire.readHash xs
  return (((i.toNat,n),root),rest)

def publicTree (bs : ByteArray) : Option (PublicTree 1) := do
  let tag :: count :: ws ← WitnessFree.bytesToWordsLEArray bs | none
  guard (tag == magic && count ≤ 100)
  let (rows,[]) ← Circuit384.Wire.many record count.toNat ws | none
  build rows fun _ _ _ root => (root,())

def prove (orders : List Order) (seeds : List Digest384) : Option (ByteArray × ByteArray) := do
  let t ← source orders seeds
  let tree := t.prove
  return (statement orders t,TreeWire.encode TreeWire.compact tree (Shared.proveTree registry tree))

/-- The verifier gets two byte buffers, with no tables or salt source. -/
def verify (stmt proof : ByteArray) :=
  (publicTree stmt).bind fun t => TreeWire.verify registry t proof

end Aurora.TreeCli
end
