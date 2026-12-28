module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Protocol.Custody.FifoExitMigration
public import Aurora.Proof.TreeReceipt
import all Aurora.Proof.ArbitraryVkTreePcd
import all Aurora.Proof.VirtualSpartanMosaic

/-!
# A compact read receipt for a FIFO entitlement

The issuer reads a position of the old, signed settlement table. The holder
keeps six commitments independently of the proof. Verification reconstructs
the port values from the holder's private copy of the payment. The receipt
authenticates the encoding relative to those commitments. The installed
market, the owner's key and the live spent set decide whether it is payable.

The receipt is for the holder. Neither file is intended for publication.
The original collection operation remains available without a receipt.
-/
set_option autoImplicit false
public section
namespace Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt

open Aurora.Prelude Aurora.Exec Aurora.Exec.FieldsSoA
open Aurora.Proof.ArbitraryVkTreePcd Aurora.Proof.VirtualSpartanMosaic
open Aurora.Proof.MosaicHolography
open Aurora.Exec.Scaled (W)
open Aurora.Proof.ArbitraryVkTreePcd.Regression (readSpec readGear readStatement)

def registry : Registry 0 := ⟨readSpec,[readGear]⟩

private def frame (a b : UInt64) (h : Hash256) : Digest384 :=
  ⟨a,b,h.w0,h.w1,h.w2,h.w3⟩

/-- No truncation of positions, heights or amounts in the six-row profile.
The two assets and the two destination fields occupy distinct tagged rows. -/
def fields (i : Nat) (p : Payment) : Option (List Digest384) := do
  guard (i < UInt64.size ∧ p.height < UInt64.size ∧
    p.proceeds < UInt64.size ∧ p.refund < UInt64.size)
  return [frame 0x4649464f45584954 1 p.instanceId,
    frame i.toUInt64 p.height.toUInt64 p.funding,
    frame 1 0 p.dest.owner, frame 2 0 p.dest.tag,
    frame 3 p.proceeds.toUInt64 p.outputAsset, frame 4 p.refund.toUInt64 p.inputAsset]

private def ports (x : Digest384) : LeafPorts :=
  ⟨readSpec.semVk, CircuitFS.words x, []⟩

private def readPair (x : Digest384) : Tables W :=
  fun i _ _ => if i = 0 then ⟨x.w0,x.w1,x.w2⟩ else ⟨x.w3,x.w4,x.w5⟩

/-- Both endpoints use the same ordered packet shape. -/
private def build {P : Type} (xs roots : List Digest384)
    (packet : Digest384 → Digest384 → Packet P 0) : Option (ProofTree P 0) := do
  guard (xs.length = 6 ∧ roots.length = 6)
  let (x,r) :: rest := xs.zip roots | none
  return rest.foldl (fun t item => t.step (packet item.1 item.2))
    (ProofTree.leaf (packet x r))

private def pinBytes (roots : List Digest384) : ByteArray :=
  (wordsLE (roots.flatMap CircuitFS.words)).toByteArray

/-- The verifier takes its pin from the original settlement, never from the proof. -/
def expected (i : Nat) (p : Payment) (pin : ByteArray) : Option (PublicTree 0) := do
  guard (pin.size = 6 * 48)
  let ws ← WitnessFree.bytesToWordsLEArray pin
  let (roots,[]) ← Circuit384.Wire.many Circuit384.Wire.readHash 6 ws | none
  build (← fields i p) roots fun x root => ⟨_,readStatement,ports x,root,()⟩

def check (i : Nat) (p : Payment) (pin raw : ByteArray) : Option (Checked W 0) := do
  let tree ← expected i p pin
  TreeWire.verify registry tree raw

private def emit (i : Nat) (p : Payment) (seeds : List Digest384) :
    Option (ByteArray × ByteArray) := do
  let src ← build (P := LeafWitness 0) (← fields i p) seeds fun x seed =>
    witnessLeaf readStatement (ports x) readGear.key (readPair x) (Scaled384.deriveSaltSource seed)
  let pin := pinBytes (src.leaves.map fun l => l.root)
  let tree := SourceTree.prove src
  let raw := TreeWire.encode TreeWire.compact tree (Shared.proveTree registry tree)
  return (pin,raw)

/-- Issue only a checked receipt from the ordered table. The issuer
does not need the holder's key. Use six fresh, independent seeds. -/
def issue (s : Ordered) (i : Nat) (seeds : List Digest384) :
    Option (ByteArray × ByteArray) := do
  let p ← s.rows[i]?
  let packet ← emit i p seeds
  if (check i p packet.1 packet.2).isSome then some packet else none

/-- Consume the unchanged old proof on the indexed ledger. No ledger
update is returned unless both the read and ordinary claim succeed. -/
def redeem (t : Indexed) (w : Evidence) (pin raw : ByteArray) :
    Option (Indexed × Payment) := do
  let _ ← check w.index w.due pin raw
  collect t w

theorem redeem_iff (t u : Indexed) (w : Evidence) (pin raw : ByteArray) (p : Payment) :
    redeem t w pin raw = some (u, p) ↔
      (check w.index w.due pin raw).isSome = true ∧ collect t w = some (u, p) := by
  unfold redeem
  cases check w.index w.due pin raw <;> simp


/-- A receipt issued on the ordered table survives the cut verbatim.
This also covers a position consumed before the migration. -/
theorem redeem_after_issue {s : Ordered} {t : Indexed} {h : Header} {w : Evidence}
    {pin raw : ByteArray} {seeds : List Digest384}
    (row : s.rows[w.index]? = some w.due)
    (made : issue s w.index seeds = some (pin, raw))
    (cut : install s h = .inr t) :
    redeem t w pin raw = (collectOrdered s w).map (fun (z, q) => (index z, q)) := by
  obtain ⟨_, rfl⟩ := (installed_iff s h t).mp cut
  rw [← collect_index]
  unfold issue at made
  rw [row] at made
  simp only [bind, Option.bind_some] at made
  obtain ⟨packet, _, accepted⟩ := Option.bind_eq_some_iff.mp made
  change (if (check w.index w.due packet.1 packet.2).isSome then some packet else none) =
    some (pin, raw) at accepted
  split at accepted
  · rename_i valid
    have eq := Option.some.inj accepted
    subst packet
    obtain ⟨z, ok⟩ := Option.isSome_iff_exists.mp valid
    unfold redeem
    rw [ok]
    rfl
  · contradiction

/-- The receiver replays the tree against these particular six rows.
It retains the same explicit exceptional events as the tree receiver. -/
theorem checked_read {i : Nat} {p : Payment} {pin raw : ByteArray} {z : Checked W 0}
    (ok : check i p pin raw = some z)
    (dec : Scaled384.Decoder) (salt : Nat → Digest384 → Nat → Digest384) :
    ∃ t tree proof, expected i p pin = some t ∧
      TreeWire.decode TreeWire.compact t raw = some (tree, proof) ∧ tree.publicData = t ∧
      Shared.decideRoot registry tree proof = some z ∧ z.front.inputs = t.span ∧
      t.boundary = some z.front.acc.ramBoundary ∧ z.front.pending = [] ∧ z.rest = [] ∧
      ((∀ l ∈ tree.leaves, CompactLeaf.Meaning l registry dec salt) ∨
        Shared.TreeEvent registry tree proof z) := by
  obtain ⟨t, found, checked⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨tree, proof, facts⟩ := TreeWire.verify_sound registry t raw z checked dec salt
  exact ⟨t, tree, proof, found, facts⟩

/-- Acceptance on the new representation requires a real old entitlement.
The key and the spent check are derived from the successful call. The
unchanged proof cannot pay twice, even if another proof is supplied. -/
theorem redeem_migrated {C : Committee} {m : Market C} {c : Chain C} {g : Pool}
    (law : OpeningLaw m) {s : Ordered} {h : Header} {t u : Indexed}
    {w : Evidence} {pin raw : ByteArray} {p : Payment}
    (history : History m c g s) (cut : install s h = .inr t)
    (paid : redeem t w pin raw = some (u,p)) :
    Preserved law c g s h t w ∧ p = w.due ∧ Issued law c g s.venue w.index p ∧
    collectOrdered s w = some (burn s p.dest.tag, p) ∧
    (∃ z, check w.index p pin raw = some z) ∧
    u.market.ledger.spent p.dest.tag = true ∧
    ∀ other : Evidence, other.due.dest.tag = p.dest.tag →
      ∀ pin' raw', redeem u other pin' raw' = none := by
  obtain ⟨valid, result⟩ := (redeem_iff _ _ _ _ _ _).mp paid
  obtain ⟨auth, fresh, _, eq⟩ := (collect_iff _ _ _ _).mp result
  subst p
  have same : t = index s := ((installed_iff s h t).mp cut).2
  subst t
  have old := (index_auth s w).mp auth
  have keep := migrated law history cut old
  have oldPaid : collectOrdered s w = some (burn s w.due.dest.tag, w.due) := by
    rw [ordered_rule, ite_eq_left ⟨old, fresh⟩]
  obtain ⟨_, _, _, spent, replay, _⟩ := collected _ _ _ _ result
  refine ⟨keep, rfl, keep.issued, oldPaid, Option.isSome_iff_exists.mp valid, spent, ?_⟩
  intro other tag pin' raw'
  unfold redeem
  cases check other.index other.due pin' raw' with
  | none => rfl
  | some _ => exact replay other tag

end Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt
end
