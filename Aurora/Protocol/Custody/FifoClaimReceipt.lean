module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Protocol.Custody.FifoExitMigration
public import Aurora.Proof.TreeReceipt
import all Aurora.Proof.TreeReceipt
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

open Aurora.Proof.VirtualSpartanMosaic.Spartan Aurora.Proof.MBP
open Aurora.Proof.ArbitraryVkTreePcd.Regression (scalarRouter)

def readLeaf (x seed : Digest384) : SourceTree.Input 0 :=
  witnessLeaf readStatement (ports x) readGear.key (readPair x) (Scaled384.deriveSaltSource seed)

/-- The private six-row tree, before any proof is generated. -/
def source (i : Nat) (p : Payment) (seeds : List Digest384) : Option (SourceTree 0) := do
  build (← fields i p) seeds readLeaf

def sourcePin (src : SourceTree 0) : ByteArray :=
  pinBytes (src.leaves.map fun l => l.root)

def sourceProof (src : SourceTree 0) : ByteArray :=
  let tree := src.prove
  TreeWire.encode TreeWire.compact tree (Shared.proveTree registry tree)

private def emit (i : Nat) (p : Payment) (seeds : List Digest384) :
    Option (ByteArray × ByteArray) := do
  let src ← source i p seeds
  return (sourcePin src,sourceProof src)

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

/-- The port encoder and the committed table place the six limbs of
every digest in the same two scalar cells, including trailing zero limbs. -/
theorem read_slots (x seed : Digest384) :
    let l := readLeaf x seed
    portWords l.ports = [⟨x.w0,x.w1,x.w2⟩,⟨x.w3,x.w4,x.w5⟩] ∧
    PortsBound l.layout l.s.start l.ports l.raw.tables := by
  intro l
  change portWords (ports x) = _ ∧ PortsBound scalarLayout 0 (ports x) (readPair x)
  refine ⟨rfl,Nat.le_refl _,rfl,?_,trivial⟩
  change packMosaicTable gf192RingModel scalarLayout (readPair x)
    (Aurora.Proof.TensorCarryKeyWeight.bits 1 1) = _
  rw [portBits]
  rfl

private theorem read_sat (x : Digest384) (bound : PortsBound scalarLayout 0 (ports x) (readPair x)) :
    LocalSpartanSat readStatement scalarRouter.matrix (ports x) (readPair x) := by
  refine ⟨?_,bound⟩
  intro y
  have b : derived gf192RingModel readStatement.segB (readPair x) scalarRouter.matrix y =
      gf192Zero := gf192RingModel.zero_mul (scalarRouter.matrix y emptyFinVec)
  have c : derived gf192RingModel readStatement.segC (readPair x) scalarRouter.matrix y =
      gf192Zero := gf192RingModel.zero_mul (scalarRouter.matrix y emptyFinVec)
  rw [b,c]
  exact gf192RingModel.mul_zero _

/-- Only the two-cell projection is active. Its weights sum to one at
every evaluation point, so these reads require no leaf-side exception. -/
private theorem read_nondegenerate (x root : Digest384) :
    readStatement.Nondegenerate (ports x) scalarRouter.matrix (readPair x) root := by
  let r := readStatement.sendOuter (ports x) root
    (readStatement.columns scalarRouter.matrix (readPair x))
  have eq : combine readStatement.segA readStatement.segB readStatement.segC r.eta =
      scalarSegment scalarRouter.vk := by
    simp only [combine,readStatement,LeafStatement.segA,LeafStatement.segB,LeafStatement.segC,
      scaleSources,List.map_nil,ite_self,List.append_nil]
    rfl
  change (readStatement.sendLeaf scalarRouter.matrix (readPair x) r).Nondegenerate
    (combine readStatement.segA readStatement.segB readStatement.segC r.eta)
  rw [eq]
  exact scalar_nondegenerate _ _ rfl

theorem read_admitted (x seed : Digest384) :
    SourceTree.Admitted registry (readLeaf x seed) := by
  have lookup : registry.lookup readStatement.implVk = some readGear := by
    change [readGear].find? (fun a => hash256EqB a.digest scalarRouter.vk) = some readGear
    rw [List.find?_cons,(hash256EqB_eq_true_iff readGear.digest scalarRouter.vk).mpr rfl]
  have checked : readGear.cert.check (ports x) readStatement = true :=
    (readGear.cert.check_iff _ _).mpr ⟨rfl,by
      change decide (scalarLayout = scalarLayout ∧ readStatement.start = 0) = true
      exact decide_eq_true ⟨rfl,rfl⟩⟩
  dsimp only [readLeaf,witnessLeaf,SourceTree.Admitted]
  exact ⟨⟨readGear,lookup,rfl,checked⟩,by decide,by decide,by decide,rfl,
    read_sat x (read_slots x seed).2,read_nondegenerate x _⟩

private theorem six_entries (xs : List Digest384) (h : xs.length = 6) :
    ∃ a b c d e f, xs = [a,b,c,d,e,f] := by
  rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,xs⟩⟩⟩⟩⟩⟩ <;>
    try simp at h
  exact ⟨a,b,c,d,e,f,by rw [h]⟩

/-- The verifier reads all six commitments in order and consumes the pin
exactly. Its size is independent of the variable-length WHIR proofs. -/
private theorem pin_read (roots : List Digest384) (size : roots.length = 6) :
    (pinBytes roots).size = 288 ∧
    (WitnessFree.bytesToWordsLEArray (pinBytes roots)).bind
      (Circuit384.Wire.many Circuit384.Wire.readHash 6) = some (roots,[]) := by
  have read := Circuit384.Wire.many_read Circuit384.Wire.readHash CircuitFS.words roots
    (fun _ _ _ => rfl) []
  rw [List.append_nil,size] at read
  unfold pinBytes
  constructor
  · rw [List.size_toByteArray,wordsLE_len,
      Circuit384.Wire.flat_size CircuitFS.words 6 _ (fun _ _ => rfl),size]
  · rw [WitnessFree.bytesToWordsLEArray_wordsLE,Option.bind_some,read]

private theorem public_pin {i : Nat} {p : Payment} {xs : List Digest384}
    (payload : fields i p = some xs) (roots : List Digest384) (len : roots.length = 6) :
    (pinBytes roots).size = 288 ∧
    expected i p (pinBytes roots) =
      build xs roots (fun x root => ⟨_,readStatement,ports x,root,()⟩) := by
  obtain ⟨size,read⟩ := pin_read roots len
  obtain ⟨ws,parsed,stream⟩ := Option.bind_eq_some_iff.mp read
  refine ⟨size,?_⟩
  have eq : (pinBytes roots).size = 6 * 48 := size
  simp only [expected,guard,eq,↓reduceIte,bind,pure,Option.bind_some,parsed,stream,payload]

private theorem build_six {P : Type} (a b c d e f u v w x y z : Digest384)
    (packet : Digest384 → Digest384 → Packet P 0) :
    build [a,b,c,d,e,f] [u,v,w,x,y,z] packet =
      some ((((((ProofTree.leaf (packet a u)).step (packet b v)).step
        (packet c w)).step (packet d x)).step (packet e y)).step (packet f z)) := by
  rfl

private theorem build_source {i : Nat} {p : Payment} {xs seeds : List Digest384}
    (payload : fields i p = some xs) (width : xs.length = 6) (six : seeds.length = 6) :
    ∃ src, source i p seeds = some src ∧ src.leaves = xs.zipWith readLeaf seeds ∧
      src.leaves.length = 6 ∧ src.boundary = some [] ∧ src.span = xs.flatMap CircuitFS.words ∧
      (sourcePin src).size = 288 ∧ expected i p (sourcePin src) = some src.publicData := by
  obtain ⟨a,b,c,d,e,f,rfl⟩ := six_entries xs width
  obtain ⟨u,v,w,x,y,z,rfl⟩ := six_entries seeds six
  let src : SourceTree 0 := (((((ProofTree.leaf (readLeaf a u)).step (readLeaf b v)).step
    (readLeaf c w)).step (readLeaf d x)).step (readLeaf e y)).step (readLeaf f z)
  have len : src.leaves.length = 6 := rfl
  have roots := public_pin payload (src.leaves.map fun l => l.root)
    ((List.length_map _).trans len)
  refine ⟨src,?_,rfl,len,rfl,rfl,roots.1,roots.2.trans ?_⟩
  · rw [source,payload,Option.bind_eq_bind,Option.bind_some,build_six]
  · have project (q seed : Digest384) :
        (readLeaf q seed).replace () =
          (⟨_,readStatement,ports q,(readLeaf q seed).root,()⟩ : Packet Unit 0) := rfl
    simp only [src,ProofTree.step,ProofTree.publicData,ProofTree.mapRaw,ProofTree.leaves,
      List.cons_append,List.nil_append,List.map_cons,List.map_nil,project,build_six]

private theorem admitted_rows (xs seeds : List Digest384) :
    ∀ l ∈ xs.zipWith readLeaf seeds, SourceTree.Admitted registry l := by
  induction xs generalizing seeds with
  | nil => simp
  | cons x xs ih =>
    cases seeds with
    | nil => simp
    | cons seed seeds =>
      exact List.forall_mem_cons.mpr ⟨read_admitted x seed,ih seeds⟩

/-- Source existence and the pin round trip do not depend on the merge
weights. The leaves cover exactly the six tagged rows in field order. -/
theorem source_exists {i : Nat} {p : Payment} {seeds : List Digest384}
    (fit : i < UInt64.size ∧ p.height < UInt64.size ∧
      p.proceeds < UInt64.size ∧ p.refund < UInt64.size)
    (six : seeds.length = 6) :
    ∃ src xs, source i p seeds = some src ∧ fields i p = some xs ∧
      src.leaves = xs.zipWith readLeaf seeds ∧ src.leaves.length = 6 ∧
      (∀ l ∈ src.leaves, SourceTree.Admitted registry l) ∧ src.boundary = some [] ∧
      src.span = xs.flatMap CircuitFS.words ∧ src.span.length = 36 ∧
      (sourcePin src).size = 288 ∧ expected i p (sourcePin src) = some src.publicData := by
  have ready : ∃ xs, fields i p = some xs ∧ xs.length = 6 := by
    unfold fields
    simp only [guard,fit,pure,bind]
    exact ⟨_,rfl,rfl⟩
  obtain ⟨xs,payload,width⟩ := ready
  obtain ⟨src,made,leaves,len,ram,span,size,pin⟩ := build_source payload width six
  refine ⟨src,xs,made,payload,leaves,len,?_,ram,span,?_,size,pin⟩
  · rw [leaves]
    exact admitted_rows _ _
  · rw [span,Circuit384.Wire.flat_size CircuitFS.words 6 _ (fun _ _ => rfl),width]

/-- The sole challenge condition is on the actual five merges. Existence
of the source and admissibility of every leaf follow from fit and six. -/
theorem issue_complete {s : Ordered} {i : Nat} {p : Payment} {seeds : List Digest384}
    (row : s.rows[i]? = some p)
    (fit : i < UInt64.size ∧ p.height < UInt64.size ∧
      p.proceeds < UInt64.size ∧ p.refund < UInt64.size)
    (six : seeds.length = 6)
    (nz : ∀ src, source i p seeds = some src →
      (Shared.proposeTreeFS384 registry [] src.prove).1.nonzero = true) :
    ∃ src z, source i p seeds = some src ∧
      issue s i seeds = some (sourcePin src, sourceProof src) ∧
      expected i p (sourcePin src) = some src.publicData ∧
      check i p (sourcePin src) (sourceProof src) = some z ∧
      (sourcePin src).size = 288 ∧ src.leaves.length = 6 ∧
      z.front.inputs = src.span ∧ z.front.inputs.length = 36 ∧
      z.front.acc.ramBoundary = [] ∧ z.front.pending = [] ∧ z.rest = [] := by
  obtain ⟨src,_,made,_,_,len,valid,ram,_,width,size,pin⟩ := source_exists fit six
  have fits : src.leaves.length ≤ UInt64.size := by rw [len]; decide
  obtain ⟨z,accepted,span,empty,done⟩ :=
    TreeWire.verify_complete registry src [] valid ram (nz src made) fits
  have ok : check i p (sourcePin src) (sourceProof src) = some z := by
    rw [check,pin]
    exact accepted
  have rest : z.rest = [] := by
    obtain ⟨⟨tree,proof⟩,_,run⟩ := Option.bind_eq_some_iff.mp accepted
    exact (Shared.tree_sound registry tree proof z run).2.1
  refine ⟨src,z,made,?_,pin,ok,size,len,span,by rw [span,width],empty,done,rest⟩
  simp only [issue,row,emit,made,bind,pure,Option.bind_some,ok,Option.isSome_some,↓reduceIte]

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

/-- A fresh authenticated holder collects the original payment after the
cut. No other evidence or receipt can collect that same tag again. -/
theorem redeem_honest {s : Ordered} {t : Indexed} {h : Header} {w : Evidence}
    {seeds : List Digest384}
    (owned : Authenticated s.rows[w.index]? w)
    (fresh : s.market.ledger.spent w.due.dest.tag = false)
    (fit : w.index < UInt64.size ∧ w.due.height < UInt64.size ∧
      w.due.proceeds < UInt64.size ∧ w.due.refund < UInt64.size)
    (six : seeds.length = 6)
    (nz : ∀ src, source w.index w.due seeds = some src →
      (Shared.proposeTreeFS384 registry [] src.prove).1.nonzero = true)
    (cut : install s h = .inr t) :
    ∃ src, source w.index w.due seeds = some src ∧
      issue s w.index seeds = some (sourcePin src, sourceProof src) ∧
      redeem t w (sourcePin src) (sourceProof src) = some (burn t w.due.dest.tag, w.due) ∧
      ∀ other : Evidence, other.due.dest.tag = w.due.dest.tag →
        ∀ pin raw, redeem (burn t w.due.dest.tag) other pin raw = none := by
  obtain ⟨src,_,made,issued,_⟩ := issue_complete owned.1 fit six nz
  have paid : redeem t w (sourcePin src) (sourceProof src) =
      some (burn t w.due.dest.tag,w.due) := by
    rw [redeem_after_issue owned.1 issued cut,ordered_rule,ite_eq_left ⟨owned,fresh⟩]
    rw [((installed_iff s h t).mp cut).2]
    rfl
  obtain ⟨_,_,_,_,again,_⟩ :=
    collected _ _ _ _ ((redeem_iff _ _ _ _ _ _).mp paid).2
  refine ⟨src,made,issued,paid,?_⟩
  intro other same pin raw
  unfold redeem
  cases check other.index other.due pin raw with
  | none => rfl
  | some _ => exact again other same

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
