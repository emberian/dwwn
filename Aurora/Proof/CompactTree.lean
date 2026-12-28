module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Proof.ArbitraryVkTreePcd
import all Aurora.Proof.ArbitraryVkTreePcd

/-!
# Single-opening packets in the arbitrary-key receiver

Both senders start from the same tree of private inputs. Changing the leaf
format changes the charge absorbed at a join, so each sender constructs its
own receipt. Only the ordered public data and deferred leaf claims coincide.
-/
set_option autoImplicit false
public section
namespace Aurora.Proof.ArbitraryVkTreePcd

open Aurora.Prelude Aurora.Exec Aurora.Exec.FieldsSoA Aurora.Proof.FoldCore
open Aurora.Proof.MosaicHolography Aurora.Proof.VirtualSpartanMosaic
open Aurora.Proof.VirtualSpartanMosaic.Spartan
open Aurora.Exec.Scaled (W)
local notation "F" => gf192RingModel
variable {nu : Nat} {P Q : Type}

@[expose] def Packet.replace (l : Packet P nu) (raw : Q) : Packet Q nu :=
  ⟨l.layout,l.s,l.ports,l.root,raw⟩

@[expose] def ProofTree.mapRaw (f : Packet P nu → Q) : ProofTree P nu → ProofTree Q nu
  | .leaf l => .leaf (l.replace (f l))
  | .join a b => .join (a.mapRaw f) (b.mapRaw f)

@[expose] def ProofTree.publicData (t : ProofTree P nu) := t.mapRaw fun _ => ()

theorem ProofTree.public_map (t : ProofTree P nu) (f : Packet P nu → Q) :
    (t.mapRaw f).publicData = t.publicData := by
  unfold publicData
  induction t with
  | leaf => rfl
  | join a b ia ib => simp only [mapRaw,ia,ib]

theorem ProofTree.map_leaves (t : ProofTree P nu) (f : Packet P nu → Q) :
    (t.mapRaw f).leaves = t.leaves.map fun l => l.replace (f l) := by
  induction t with
  | leaf => rfl
  | join a b ia ib => simp only [mapRaw,leaves,ia,ib,List.map_append]

theorem ProofTree.map_span (t : ProofTree P nu) (f : Packet P nu → Q) :
    (t.mapRaw f).span = t.span := by
  simp only [span,map_leaves,List.flatMap_map]
  rfl

theorem ProofTree.map_boundary (t : ProofTree P nu) (f : Packet P nu → Q) :
    (t.mapRaw f).boundary = t.boundary := by
  induction t with
  | leaf => rfl
  | join a b ia ib => simp only [mapRaw,boundary,ia,ib]

/-- Prover-only information. It is discarded at the packet boundary. -/
structure LeafWitness (nu : Nat) where
  key : RouterKey nu
  tables : Tables W
  salts : Scaled384.SaltSource

abbrev SourceTree (nu : Nat) := ProofTree (LeafWitness nu) nu

@[expose] def witnessLeaf {L : MosaicSubcubeLayout} (s : LeafStatement L nu) (p : LeafPorts)
    (key : RouterKey nu) (tables : Tables W) (salts : Scaled384.SaltSource) :
    Packet (LeafWitness nu) nu :=
  ⟨L,s,p,commitMosaic384 (packMosaicTable F L tables) (salts 0),⟨key,tables,salts⟩⟩

namespace SourceTree
abbrev Input (n : Nat) := Packet (LeafWitness n) n

@[expose] def single (l : Input nu) :=
  proveLeafSingleOpening384 l.s l.ports l.raw.key.matrix l.raw.tables l.raw.salts

@[expose] def perWord (l : Input nu) :=
  proveLeafMosaic384 l.s l.ports l.raw.key.matrix l.raw.tables l.raw.salts

@[expose] def prove (t : SourceTree nu) : CompactTree nu := t.mapRaw single

@[expose] def Admitted (reg : Registry nu) (l : Input nu) : Prop :=
  (∃ g, reg.lookup l.s.implVk = some g ∧ g.key = l.raw.key ∧ g.cert.check l.ports l.s = true) ∧
  nu ≤ 18 ∧ 0 < l.layout.ambientVars ∧ l.layout.ambientVars ≤ 18 ∧
  l.root = commitMosaic384 (packMosaicTable F l.layout l.raw.tables) (l.raw.salts 0) ∧
  LocalSpartanSat l.s l.raw.key.matrix l.ports l.raw.tables ∧
  l.s.Nondegenerate l.ports l.raw.key.matrix l.raw.tables l.root

/-- Recover the very same deferred claim from successful checks of the
two honest formats. The inner receiver depends only on the common head. -/
private theorem common_claim (l : Input nu) (a b : Claim W nu)
    (x : verifyLeafMosaic384 l.s l.ports l.root
      (l.s.fsTrace l.ports l.root (perWord l)) = some a)
    (y : verifyLeafSingleOpening384 l.s l.ports l.root (single l) = some b) : a = b := by
  obtain ⟨_,_,_,_,out,ran,rfl,_⟩ := verifyLeafMosaic384_replay _ _ _ _ a x
  obtain ⟨vw,_,ok⟩ := Option.bind_eq_some_iff.mp y
  dsimp only at ok
  rw [verifySingleTrace] at ok
  split at ok
  · obtain ⟨o,run,accepted⟩ := Option.bind_eq_some_iff.mp ok
    have same : out = o := Option.some.inj (ran.symm.trans run)
    dsimp only at accepted
    split at accepted
    · cases accepted
      exact congrArg VirtualOutput.holo same
    · cases accepted
  · cases ok

theorem pair_settled (reg : Registry nu) (l : Input nu) (ok : Admitted reg l) :
    ∃ c, (l.replace (perWord l)).receive reg = some c ∧
      (l.replace (single l)).receive reg = some c ∧ c.vk = l.s.implVk ∧ Holds reg c := by
  obtain ⟨⟨g,hit,key,checked⟩,hn,lo,hi,root,sat,nz⟩ := ok
  rw [root] at nz
  obtain ⟨a,x,_,_⟩ := verifyLeafMosaic384_complete l.s l.ports l.raw.key.matrix l.raw.tables
    l.raw.salts hn lo hi sat nz
  obtain ⟨b,y,vk,h⟩ := verifyLeafSingleOpening384_complete l.s l.ports l.raw.key.matrix
    l.raw.tables l.raw.salts hn lo hi sat nz
  rw [← root] at x y
  obtain rfl := common_claim l a b x y
  refine ⟨a,?_,?_,vk,g,by rw [vk,hit],by rw [key]; exact h⟩
  · change Leaf.verify (l.replace (perWord l)) reg = _
    simpa only [Leaf.verify,Leaf.verifyWith,Leaf.fs,Packet.replace,hit,Option.bind_some,
      perWord,checked,↓reduceIte] using x
  · change CompactLeaf.verify (l.replace (single l)) reg = _
    simpa only [CompactLeaf.verify,Packet.replace,hit,Option.bind_some,single,checked,↓reduceIte] using y

/-- Acceptance for a sender follows from local obligations and the
existing nonzero merge condition for this format's own transcript. -/
private theorem accept_map [LeafFormat Q] (reg : Registry nu) (t : SourceTree nu)
    (ram : List RamSlotVal) (boundary : t.boundary = some ram) (send : Input nu → Q)
    (settles : ∀ l ∈ t.leaves, (l.replace (send l)).Settled reg)
    (nz : (Shared.proposeTreeFS384 reg [] (t.mapRaw send)).1.nonzero = true) :
    ∃ z, Shared.decideRoot reg (t.mapRaw send) (Shared.proveTree reg (t.mapRaw send)) = some z ∧
      z.front.inputs = t.span ∧ z.front.acc.ramBoundary = ram ∧ z.front.pending = [] := by
  rw [← t.map_span send]
  apply Shared.tree_complete reg _ ram _ ((t.map_boundary send).trans boundary) nz
  rw [ProofTree.map_leaves]
  intro a ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
  exact settles l hl

theorem settled (reg : Registry nu) (l : Input nu) (ok : Admitted reg l) :
    (l.replace (single l)).Settled reg := by
  obtain ⟨c,_,run,_,holds⟩ := pair_settled reg l ok
  exact ⟨c,run,holds⟩

theorem complete (reg : Registry nu) (t : SourceTree nu) (ram : List RamSlotVal)
    (valid : ∀ l ∈ t.leaves, Admitted reg l) (boundary : t.boundary = some ram)
    (nz : (Shared.proposeTreeFS384 reg [] t.prove).1.nonzero = true) :
    ∃ z, Shared.decideRoot reg t.prove (Shared.proveTree reg t.prove) = some z ∧
      z.front.inputs = t.span ∧ z.front.acc.ramBoundary = ram ∧ z.front.pending = [] := by
  exact accept_map reg t ram boundary single (fun l hl => settled reg l (valid l hl)) nz

theorem switch (reg : Registry nu) (t : SourceTree nu) (ram : List RamSlotVal)
    (valid : ∀ l ∈ t.leaves, Admitted reg l) (boundary : t.boundary = some ram)
    (old : (proposeTreeFS384 reg [] (t.mapRaw perWord)).1.nonzero = true)
    (new : (Shared.proposeTreeFS384 reg [] t.prove).1.nonzero = true) :
    (t.mapRaw perWord).publicData = t.prove.publicData ∧ t.prove.publicData = t.publicData ∧
    (∀ l ∈ t.leaves, ∃ c, (l.replace (perWord l)).receive reg = some c ∧
      (l.replace (single l)).receive reg = some c ∧ c.vk = l.s.implVk ∧ Holds reg c) ∧
    ∃ x y, decideRoot reg (t.mapRaw perWord) (proveTree reg (t.mapRaw perWord)) = some x ∧
      Shared.decideRoot reg t.prove (Shared.proveTree reg t.prove) = some y ∧
      x.front.inputs = t.span ∧ y.front.inputs = t.span ∧
      x.front.acc.ramBoundary = ram ∧ y.front.acc.ramBoundary = ram ∧
      x.front.pending = [] ∧ y.front.pending = [] := by
  have both := fun l hl => pair_settled reg l (valid l hl)
  obtain ⟨x,hx,sx,rx,px⟩ := accept_map reg t ram boundary perWord (by
    intro l hl
    obtain ⟨c,ok,_,_,h⟩ := both l hl
    exact ⟨c,ok,h⟩) old
  obtain ⟨y,hy,sy,ry,py⟩ := complete reg t ram valid boundary new
  exact ⟨(t.public_map perWord).trans (t.public_map single).symm,t.public_map single,both,
    x,y,hx,hy,sx,sy,rx,ry,px,py⟩

end SourceTree

/-- The caller retains the actual wire and the associated committed table
in each exceptional case. The value and challenge draw are recovered by
the receiver from that wire. -/
@[expose] def CompactLeaf.Exceptional (l : CompactLeaf nu) (M : Matrix W nu)
    (tables : Tables W) (salt : Nat → Digest384) (decode : Scaled384.Decoder)
    (decodeSalt : Nat → Digest384 → Nat → Digest384) : Prop :=
  ∃ vw, unpackOpening l.raw.opening = some vw ∧
    let head := l.raw.replayHead l.s l.ports l.root vw.2
    let draw := l.raw.draw head.2
    SingleBad l.s l.ports M tables head.1 draw ∨
      SingleOpeningEvent l.s head.1 draw vw.1 tables salt decode decodeSalt

private theorem compact_key {L : MosaicSubcubeLayout} (s : LeafStatement L nu)
    (p : LeafPorts) (root : Digest384) (raw : CompactLeafProof) (c : Claim W nu)
    (ok : verifyLeafSingleOpening384 s p root raw = some c) : c.vk = s.implVk := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  rw [verifySingleTrace] at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at ok
    split at ok
    · rename_i tests
      cases ok
      simp only [Bool.and_eq_true,hash256EqB_eq_true_iff] at tests
      exact tests.1.1
    · contradiction
  · contradiction

@[expose] def CompactLeaf.Meaning (l : CompactLeaf nu) (reg : Registry nu)
    (decode : Scaled384.Decoder) (decodeSalt : Nat → Digest384 → Nat → Digest384) : Prop :=
  ∃ g c, reg.lookup l.s.implVk = some g ∧ g.key.vk = l.s.implVk ∧
    g.cert.check l.ports l.s = true ∧
    verifyLeafSingleOpening384 l.s l.ports l.root l.raw = some c ∧
    c.vk = l.s.implVk ∧ c.Holds F g.key.matrix ∧
    ∀ tables salt, l.root = commitMosaic384 (packMosaicTable F l.layout tables) salt →
      (LocalSpartanSat l.s g.key.matrix l.ports tables ∧ l.ports.semVk = reg.spec.semVk ∧
        reg.spec.Holds l.ports tables) ∨ l.Exceptional g.key.matrix tables salt decode decodeSalt

theorem CompactLeaf.sound (l : CompactLeaf nu) (reg : Registry nu) (ok : l.Settled reg)
    (decode : Scaled384.Decoder) (decodeSalt : Nat → Digest384 → Nat → Digest384) :
    l.Meaning reg decode decodeSalt := by
  obtain ⟨c,run,g,hit,h⟩ := ok
  change l.verify reg = some c at run
  obtain ⟨entry,found,verified⟩ := Option.bind_eq_some_iff.mp run
  split at verified
  · rename_i checked
    have key := compact_key l.s l.ports l.root l.raw c verified
    rw [key,found] at hit
    cases hit
    have impl := reg.lookup_bound _ _ found
    refine ⟨g,c,found,impl,checked,verified,key,h,?_⟩
    intro tables salt committed
    rw [committed] at verified
    rcases verifyLeafSingleOpening384_sound _ _ _ _ _ _ decode decodeSalt _ verified h with sat | bad
    · have step := g.cert.sound l.ports l.s tables checked impl.symm sat
      exact .inl ⟨sat,step.1,step.2.2⟩
    · right
      unfold Exceptional
      rw [committed]
      exact bad
  · contradiction

/-- Soundness for arbitrary supplied proof data. The terminal sparse
event concerns the exact list returned by prepare on this replay. -/
theorem CompactTree.semantic_sound (reg : Registry nu) (t : CompactTree nu) (proof : RootProof)
    (z : Checked W nu) (ok : Shared.decideRoot reg t proof = some z)
    (decode : Scaled384.Decoder) (decodeSalt : Nat → Digest384 → Nat → Digest384) :
    z.front.pending = [] ∧ z.rest = [] ∧ z.front.inputs = t.span ∧
    t.boundary = some z.front.acc.ramBoundary ∧
    StrictlySortedRamSlots z.front.acc.ramBoundary = true ∧
    z.front.semVk = reg.spec.semVk ∧
    (∃ r xs, Shared.replayTreeFS384 reg [] t proof.merges = some r ∧
      prepare reg r.front.pending = some xs ∧
      z.front.acc.rbrNum = Shared.totalRbrNum t z.numSameVkMerges xs.length) ∧
    ((∀ l ∈ t.leaves, CompactLeaf.Meaning l reg decode decodeSalt) ∨ Shared.TreeEvent reg t proof z) := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := Shared.tree_sound reg t proof z ok
  exact ⟨a,b,c,d,e,f,g,h.imp_left fun valid l hl =>
    CompactLeaf.sound l reg (valid l hl) decode decodeSalt⟩

theorem CompactTree.charge (t : CompactTree nu) :
    t.leafCharge = (t.leaves.map fun l =>
      singleCharge nu l.layout.ambientVars (portWords l.ports).length).sum := by
  induction t with
  | leaf l => simp only [ProofTree.leaves,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero]; rfl
  | join a b ia ib => rw [ProofTree.leafCharge,ia,ib,ProofTree.leaves,List.map_append,List.sum_append]

namespace Regression

private theorem switch_read (reg : Registry 0) (l : SourceTree.Input 0)
    (admitted : SourceTree.Admitted reg l) (empty : l.ram = []) :
    let t : SourceTree 0 := .leaf l
    ∃ x y, decideRoot reg (t.mapRaw SourceTree.perWord)
        (proveTree reg (t.mapRaw SourceTree.perWord)) = some x ∧
      Shared.decideRoot reg t.prove (Shared.proveTree reg t.prove) = some y ∧
      x.front.inputs = l.inputs ∧ y.front.inputs = l.inputs ∧ y.front.pending = [] := by
  intro t
  have bound : t.boundary = some [] := by
    change (if StrictlySortedRamSlots l.ram then some l.ram else none) = _
    rw [empty]
    rfl
  have valid : ∀ a ∈ t.leaves, SourceTree.Admitted reg a := by
    intro a mem
    obtain rfl := List.mem_singleton.mp mem
    exact admitted
  obtain ⟨_,_,_,x,y,hx,hy,sx,sy,_,_,_,done⟩ :=
    SourceTree.switch reg t [] valid bound rfl rfl
  exact ⟨x,y,hx,hy,sx.trans (List.append_nil _),sy.trans (List.append_nil _),done⟩

/-- A nonconstant committed table, with the original two public scalar
reads and the very same registered gear, discharges both senders. -/
theorem read_switch_witness :
    let reg : Registry 0 := ⟨readSpec,[readGear]⟩
    let p : LeafPorts := ⟨readSpec.semVk,[6,0,0,7,0,0],[]⟩
    let salts : Scaled384.SaltSource := fun s i => ⟨s.toUInt64,i.toUInt64,3,4,5,6⟩
    let l := witnessLeaf readStatement p readGear.key readTables salts
    let t : SourceTree 0 := .leaf l
    SourceTree.Admitted reg l ∧
      ∃ x y, decideRoot reg (t.mapRaw SourceTree.perWord)
          (proveTree reg (t.mapRaw SourceTree.perWord)) = some x ∧
        Shared.decideRoot reg t.prove (Shared.proveTree reg t.prove) = some y ∧
        x.front.inputs = p.inputs ∧ y.front.inputs = p.inputs ∧ y.front.pending = [] := by
  intro reg p salts l t
  have lookup : reg.lookup readStatement.implVk = some readGear := by
    change [readGear].find? (fun a => hash256EqB a.digest scalarRouter.vk) = some readGear
    rw [List.find?_cons,(hash256EqB_eq_true_iff readGear.digest scalarRouter.vk).mpr rfl]
  have checked : readGear.cert.check p readStatement = true :=
    (readGear.cert.check_iff p readStatement).mpr ⟨rfl,by
      change decide (scalarLayout = scalarLayout ∧ readStatement.start = 0) = true
      exact decide_eq_true ⟨rfl,rfl⟩⟩
  have sat : LocalSpartanSat readStatement scalarRouter.matrix p readTables :=
    ⟨read_rows,Nat.le_refl _,rfl,rfl,trivial⟩
  have admitted : SourceTree.Admitted reg l := by
    dsimp only [l,witnessLeaf,SourceTree.Admitted]
    exact ⟨⟨readGear,lookup,rfl,checked⟩,by decide,by decide,by decide,rfl,sat,
      read_weights p _⟩
  refine ⟨admitted,?_⟩
  have run := switch_read reg l admitted rfl
  exact run

end Regression
end Aurora.Proof.ArbitraryVkTreePcd
end
