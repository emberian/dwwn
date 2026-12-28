module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.TreeCli

set_option autoImplicit false
public section
namespace Aurora.Proof.VirtualSpartanMosaic.SingleAudit
open Aurora.Prelude Aurora.Exec Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W)
open Aurora.Proof.MBP Aurora.Proof.MosaicHolography Spartan

/-- Hold the commitment, two multiplication rows, and ambient width
fixed while varying how much of the upper subcube is public. -/
private def layout : MosaicSubcubeLayout :=
  ⟨5,#[⟨1,#[false,false,false,false]⟩,⟨1,#[true,false,false,false]⟩,
    ⟨1,#[false,true,false,false]⟩,⟨4,#[true]⟩]⟩

private def statement : LeafStatement layout 1 :=
  ⟨⟨3,1,4,1⟩,by decide,[⟨⟨0,by decide⟩,rfl,gf192One⟩],
    [⟨⟨1,by decide⟩,rfl,gf192One⟩],[⟨⟨2,by decide⟩,rfl,gf192One⟩],16⟩

private def matrix : Matrix W 1 := fun x y => if x 0 = y 0 then gf192One else gf192Zero

private def value (i : Nat) : W :=
  ⟨UInt64.ofNat (i+5), UInt64.ofNat (i+17), UInt64.ofNat (i+33)⟩

private def tables : Tables W := fun j _ x =>
  let i := toNatBits x
  match j with
  | 0 => value i
  | 1 => value (i+2)
  | 2 => gf192RingModel.mul (value i) (value (i+2))
  | _ => value i

private def salts : Scaled384.SaltSource := fun s i => ⟨s.toUInt64,i.toUInt64,2,3,4,5⟩

private def flip (v : W) : W := {v with w0 := v.w0 ^^^ 1}

def measure (m : Nat) : Nat × Nat × Bool :=
  let s := statement
  let p : LeafPorts := ⟨⟨9,2,6,5⟩,(List.range m).flatMap fun i => Scaled.limbs (value i),[]⟩
  let root := commitMosaic384 (packMosaicTable gf192RingModel layout tables) (salts 0)
  let old := proveLeafMosaic384 s p matrix tables salts
  let raw := proveLeafSingleOpening384 s p matrix tables salts
  let changed := {p with inputs := p.inputs.modify (p.inputs.length - 1) (· ^^^ 1)}
  -- Recompute the entire Fiat–Shamir prefix for the changed port. Merely
  -- committing to the new public statement must not authenticate its slice.
  let reissued := proveLeafSingleOpening384 s changed matrix tables salts
  let badFold := {raw with portFold := raw.portFold.modify 0 fun msg => (flip msg.1,msg.2)}
  let badHats := {raw with hats := (flip raw.hats.1,raw.hats.2)}
  let accept := verifyLeafSingleOpening384 s p root
  let ok := (portWords p).length == m && old.ports.length == m &&
    raw.portFold.length == layout.ambientVars &&
    decide (PortsBound layout s.start p tables) &&
    decide (rows (derived gf192RingModel s.segA tables matrix)
      (derived gf192RingModel s.segB tables matrix) (derived gf192RingModel s.segC tables matrix)) &&
    (match verifyLeafMosaic384 s p root (s.fsTrace p root old), accept raw with
      | some a, some b => decide (mle2 gf192RingModel matrix a.alpha a.beta = a.gamma) &&
        decide (mle2 gf192RingModel matrix b.alpha b.beta = b.gamma) &&
        decide (a.gamma = b.gamma) && hash256EqB b.vk s.implVk
      | _,_ => false) &&
    (verifyLeafSingleOpening384 s changed root raw).isNone &&
    (verifyLeafSingleOpening384 s changed root reissued).isNone &&
    (accept {raw with opening := raw.opening.set! 0 (raw.opening[0]! ^^^ 1)}).isNone &&
    (accept badFold).isNone && (accept badHats).isNone &&
    (accept {raw with portFold := raw.portFold.drop 1}).isNone &&
    (accept {raw with opening := raw.opening.extract 0 23}).isNone &&
    (accept {raw with opening := raw.opening ++ raw.opening}).isNone
  (old.wire.size,raw.wire.size,ok)

open Aurora.Proof.ArbitraryVkTreePcd Aurora.OS.Evolution

private def readWide : SemanticSpec where
  semVk := ⟨9,2,6,5⟩
  A := PocketVaultCat
  floor := pocketVaultSpec
  before _ := pocketState 100
  after _ := pocketState 100
  Step p ts := PortsBound layout 16 p ts
  step_run _ _ _ := ⟨rfl,⟨PocketVaultCat.id _⟩⟩
  PortMap := Unit
  checkPorts {L} {_} _ _ s := decide (L = layout ∧ s.start = 16)

private def gear : Gear readWide 1 :=
  ⟨Regression.cold,⟨(),by
    intro L p s ts _ _ h sat
    change decide (L = layout ∧ s.start = 16) = true at h
    obtain ⟨rfl,start⟩ := of_decide_eq_true h
    have ports := sat.2
    rw [start] at ports
    exact ports⟩,Regression.cold.vk,rfl,by decide⟩

/-- A real common-key merge across the two width-five port exposures. -/
def wideTree (m n : Nat) : Bool := Id.run do
  if !(0 < m && m < n && n ≤ 16) then return false
  let s := {statement with implVk := gear.key.vk}
  let leaf := fun m => witnessLeaf s
    ⟨readWide.semVk,(List.range m).flatMap fun i => Scaled.limbs (value i),[]⟩ gear.key tables salts
  let reg : Registry 1 := ⟨readWide,[gear]⟩
  let src := (ProofTree.leaf (leaf m)).step (leaf n)
  let t := SourceTree.prove src
  let proof := Shared.proveTree reg t
  let raw := TreeWire.encode TreeWire.compact t proof
  let some z := TreeWire.verify reg src.publicData raw | return false
  let some (decoded,receipt) := TreeWire.decode TreeWire.compact src.publicData raw | return false
  let some l := decoded.leaves.head? | return false
  let bad := {l with raw := {l.raw with portFold := l.raw.portFold.modify 0 fun m => (m.1, flip m.2)}}
  let some r := decoded.leaves[1]? | return false
  let rejected := fun a => (Shared.decideRoot reg ((ProofTree.leaf a).step r) receipt).isNone
  let port := {l.ports with inputs := l.inputs.modify 0 (· ^^^ 1)}
  let wrong := proveLeafSingleOpening384 l.s port gear.key.matrix tables salts
  return z.events.length == 1 && z.front.inputs == src.span && z.front.inputs.length == 3 * (m+n) &&
    z.front.pending.isEmpty && z.rest.isEmpty && l.raw.portFold.length == 5 &&
    (TreeWire.encode TreeWire.compact decoded receipt == raw) &&
    rejected bad && rejected {l with ports := port} &&
    rejected {l with ports := port, raw := wrong} &&
    rejected {l with raw := {l.raw with opening := r.raw.opening}}

/-- Verify independently encoded complete receipts, and change public data
without regenerating the compact proofs. -/
def checkTree (mixed : Bool) : Bool := Id.run do
  let some orders := Aurora.TreeCli.parse (if mixed then "cold:1,diagonal:2,hot:3,upper:4,cold:5"
    else "cold:1,cold:2,cold:3,cold:4,cold:5") | return false
  let some src := Aurora.TreeCli.source orders
      ((List.range orders.length).map fun i => ⟨i.toUInt64,3,5,7,11,13⟩) | return false
  let reg := Aurora.TreeCli.registry
  let pub := Aurora.TreeCli.statement orders src
  let some view := Aurora.TreeCli.publicTree pub | return false
  let t := src.prove
  let old := src.mapRaw SourceTree.perWord
  let bytes := TreeWire.encode TreeWire.compact t (Shared.proveTree reg t)
  let prior := TreeWire.encode TreeWire.perWord old (proveTree reg old)
  let some (original,a) := TreeWire.decode TreeWire.perWord view prior | return false
  let some (decoded,b) := TreeWire.decode TreeWire.compact view bytes | return false
  let some x := decideRoot reg original a | return false
  let some y := Aurora.TreeCli.verify pub bytes | return false
  let some l := decoded.leaves.head? | return false
  let mismatched := {l with s := {l.s with implVk := Regression.hot.vk}}
  let otherSpec := {l with ports := {l.ports with semVk := Regression.hot.vk}}
  let mutate := fun (data : ByteArray) (i : Nat) => data.set! i (data[i]! ^^^ 1)
  let rejected := fun i => (Aurora.TreeCli.verify (mutate pub i) bytes).isNone
  return x.front.inputs == y.front.inputs && y.front.inputs == src.span &&
    x.front.acc.ramBoundary == [⟨0,100,80⟩] && y.front.acc.ramBoundary == x.front.acc.ramBoundary &&
    x.front.pending.isEmpty && y.front.pending.isEmpty && x.rest.isEmpty && y.rest.isEmpty &&
    a.merges.length == b.merges.length && b.merges.length == (if mixed then 1 else 4) &&
    b.rounds.length == (if mixed then 2 else 0) && y.events.length == b.merges.length &&
    x.front.acc.rbrNum == (if mixed then 101 else 114) && y.front.acc.rbrNum == x.front.acc.rbrNum + 50 &&
    prior.size == (if mixed then 33480 else 33744) && bytes.size == (if mixed then 9840 else 10104) &&
    pub.size == 336 && TreeWire.encode TreeWire.compact decoded b == bytes &&
    TreeWire.encode TreeWire.perWord original a == prior &&
    (CompactLeaf.verify mismatched reg).isNone && (CompactLeaf.verify otherSpec reg).isNone &&
    (TreeWire.verify ⟨reg.spec,[]⟩ view bytes).isNone &&
    rejected 16 && rejected 24 && rejected 32 &&
    (Aurora.TreeCli.verify pub prior).isNone && (TreeWire.decode TreeWire.perWord view bytes).isNone &&
    (Aurora.TreeCli.verify pub (mutate bytes 16)).isNone &&
    (Aurora.TreeCli.verify pub (mutate bytes (bytes.size-1))).isNone &&
    (Aurora.TreeCli.verify pub (bytes ++ (wordsLE [0]).toByteArray)).isNone &&
    (Aurora.TreeCli.verify pub (bytes.extract 0 (bytes.size-1))).isNone &&
    (Shared.decideRoot reg t a).isNone


end Aurora.Proof.VirtualSpartanMosaic.SingleAudit
end
