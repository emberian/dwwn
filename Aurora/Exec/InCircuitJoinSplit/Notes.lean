module

public import Aurora.Exec.InCircuitJoinSplit.Compression
public import Aurora.Exec.InCircuitJoinSplit.Path
public import Aurora.Exec.InCircuitJoinSplit.Pins

/-! Each note shares its amount wires with the balance circuit. In a spend
the very same leaf index selects children in the path and enters the spend
tag. The public bank is addressed in packed 64-bit limbs. -/
set_option autoImplicit false
public section
namespace Aurora.Exec.InCircuitJoinSplit
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Exec.PrivateWorkloads Aurora.Proof.ProvableCircuit
open Aurora.Protocol.CustodyAndSettlement

structure InputOpening where
  spendKey : Hash256
  salt : Hash256
  leafIdx : UInt32
  path : List Pool5QuadStep

structure OutputOpening where
  owner : Hash256
  salt : Hash256

@[expose] def InputOpening.note (s : InputOpening) (asset : Hash256) (v : UInt64) : Pool5Note :=
  ⟨asset,v,pool5Owner defaultCompress256 s.spendKey,s.salt⟩

@[expose] def OutputOpening.note (s : OutputOpening) (asset : Hash256) (v : UInt64) : Pool5Note :=
  ⟨asset,v,s.owner,s.salt⟩

@[expose] def InputOpening.Valid (s : InputOpening) (d : Nat) (root asset nf : Hash256)
    (v : UInt64) : Prop :=
  let leaf := pool5Commit defaultCompress256 (s.note asset v)
  s.path.length = d ∧ s.leafIdx.toNat < 4^d ∧
    pool5QuadRoot s.leafIdx leaf s.path = root ∧
    pool5Nullifier defaultCompress256 leaf s.spendKey s.leafIdx = nf

@[expose] def OutputOpening.Valid (s : OutputOpening) (asset cm : Hash256) (v : UInt64) : Prop :=
  pool5Commit defaultCompress256 (s.note asset v) = cm

@[expose] def amountLane (off : Nat) : Lane := fun i => affWire (off+i.val)

theorem amount_rep (p : Array W) {w : Array W} {off : Nat} {v : UInt64}
    (h : AmountRep w off v) : LaneRep p w (amountLane off) v :=
  fun i => (evalAff_wire _ p w).trans (h i)

@[expose] def commitRows (off : Nat) (asset : Hash256) (amount : Lane) (owner salt : HashBits) :=
  treeRows off (tagged jsBindTag amount 0) (constHash asset) owner salt

@[expose] def commitWires (n : Pool5Note) :=
  treeWires ⟨jsBindTag,n.amount,0,0⟩ n.assetId n.owner n.salt

@[expose] def treeOut (off : Nat) := digestOut (off+38400+38400)

theorem commit_size (n : Pool5Note) : (commitWires n).size = 115200 := tree_size ..

variable {p w : Array W} {amount : Lane} {v : UInt64} {asset : Hash256}

theorem commit_iff (off : Nat) (asset : Hash256) {owner salt : HashBits} {x y : Hash256}
    (hv : LaneRep p w amount v) (ho : HashRep p w owner x) (hs : HashRep p w salt y) :
    Holds p w (commitRows off asset amount owner salt) ↔
      Segment w off (commitWires ⟨asset,v,x,y⟩) :=
  tree_iff off (tagged_rep _ _ hv) (constHash_rep p w asset) ho hs

theorem commit_rep (p : Array W) {off : Nat} {n : Pool5Note}
    (h : Segment w off (commitWires n)) :
    HashRep p w (treeOut off) (pool5Commit defaultCompress256 n) := tree_rep p h

/-- A commitment is used both as the Merkle leaf and in the first branch
of the nullifier. The other branch derives the spend tag. -/
@[expose] def nfRows (off : Nat) (leaf key : HashBits) (idx : Lane) :=
  treeRows off (constHash ⟨jsRouteTag,0,0,2⟩) leaf (tagged jsRouteTag idx 1) key

@[expose] def nfWires (x k : Hash256) (i : UInt32) :=
  treeWires ⟨jsRouteTag,0,0,2⟩ x ⟨jsRouteTag,i.toUInt64,0,1⟩ k

theorem nf_size (x k : Hash256) (i : UInt32) : (nfWires x k i).size = 115200 := tree_size ..

theorem nf_iff (off : Nat) {leaf key : HashBits} {idx : Lane} {x k : Hash256} {i : UInt32}
    (hl : HashRep p w leaf x) (hk : HashRep p w key k) (hi : LaneRep p w idx i.toUInt64) :
    Holds p w (nfRows off leaf key idx) ↔ Segment w off (nfWires x k i) :=
  tree_iff off (constHash_rep p w _) hl (tagged_rep _ _ hi) hk

theorem nf_rep (p : Array W) {off : Nat} {x k : Hash256} {i : UInt32}
    (h : Segment w off (nfWires x k i)) :
    HashRep p w (treeOut off) (pool5Nullifier defaultCompress256 x k i) := tree_rep p h

@[expose] def outputRows (off slot : Nat) (asset : Hash256) (amount : Lane) : Rows :=
  boolRangeRows off 256 ++ (boolRangeRows (off+256) 256 ++
    (commitRows (off+256+256) asset amount (readHash off) (readHash (off+256)) ++
     pinHash (treeOut (off+256+256)) slot))

@[expose] def outputWires (s : OutputOpening) (asset : Hash256) (v : UInt64) :=
  hashWires s.owner ++ (hashWires s.salt ++ commitWires (s.note asset v))

@[expose] def outputSize : Nat := 256 + (256 + 115200)

theorem output_size (s : OutputOpening) (asset : Hash256) (v : UInt64) :
    (outputWires s asset v).size = outputSize := by
  rw [outputWires, Array.size_append, Array.size_append, hashWires_size, hashWires_size, commit_size]
  rfl

theorem output_iff (off slot : Nat) (asset cm : Hash256) (hv : LaneRep p w amount v)
    (hp : PublicHash p slot cm) :
    Holds p w (outputRows off slot asset amount) ↔
      ∃ s : OutputOpening, s.Valid asset cm v ∧ Segment w off (outputWires s asset v) := by
  simp only [outputRows, holds_append, readHash_sound, outputWires, segment_append,
    hashWires_size, readHash_rep p]
  constructor
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩,hc,hpin⟩
    have seg := (commit_iff _ asset hv hx hy).mp hc
    exact ⟨⟨x,y⟩,(pinHash_iff _ _ _ _ _ _ (commit_rep p seg) hp).mp hpin,hx,hy,seg⟩
  · rintro ⟨s,valid,hx,hy,seg⟩
    exact ⟨⟨_,hx⟩,⟨_,hy⟩,(commit_iff _ asset hv hx hy).mpr seg,
      (pinHash_iff _ _ _ _ _ _ (commit_rep p seg) hp).mpr valid⟩

/-- End of an input opening. Pin both the nullifier and the root from
a single commitment, index and spending key. -/
@[expose] def membershipRows (d off slot : Nat) (leaf key : HashBits) (idx : Lane) : Rows :=
  nfRows off leaf key idx ++ (pinHash (treeOut off) slot ++
    (pathRows d (off+115200) idx leaf ++ pinHash (pathOut d (off+115200) leaf) 0))

@[expose] def membershipWires (x k : Hash256) (i : UInt32) (path : List Pool5QuadStep) :=
  nfWires x k i ++ pathWires i x path

theorem membership_size (x k : Hash256) (i : UInt32) (path : List Pool5QuadStep) :
    (membershipWires x k i path).size = 115200 + pathSize path.length := by
  rw [membershipWires, Array.size_append, nf_size, pathWires_size]

theorem membership_iff (d off slot : Nat) {leaf key : HashBits} {idx : Lane}
    {x k nf root : Hash256} {i : UInt32}
    (hl : HashRep p w leaf x) (hk : HashRep p w key k) (hi : LaneRep p w idx i.toUInt64)
    (hp : PublicHash p slot nf) (hr : PublicHash p 0 root) :
    Holds p w (membershipRows d off slot leaf key idx) ↔
      ∃ path : List Pool5QuadStep, (path.length = d ∧ i.toNat < 4^d ∧
        pool5QuadRoot i x path = root ∧ pool5Nullifier defaultCompress256 x k i = nf) ∧
        Segment w off (membershipWires x k i path) := by
  simp only [membershipRows, holds_append, nf_iff off hl hk hi, path_iff _ _ d _ _ _ i x hi hl,
    membershipWires, segment_append, nf_size]
  have pinRoot (path : List Pool5QuadStep) (len : path.length = d)
      (seg : Segment w (off+115200) (pathWires i x path)) :
      Holds p w (pinHash (pathOut d (off+115200) leaf) 0) ↔ pool5QuadRoot i x path = root := by
    rw [← len]
    exact pinHash_iff _ _ _ _ _ _ (path_rep p w _ leaf _ _ _ hl seg) hr
  constructor
  · rintro ⟨h,hpin,⟨path,len,lt,seg⟩,hroot⟩
    exact ⟨path,⟨len,lt,(pinRoot path len seg).mp hroot,
      (pinHash_iff _ _ _ _ _ _ (nf_rep p h) hp).mp hpin⟩,h,seg⟩
  · rintro ⟨path,⟨len,lt,rootEq,nfEq⟩,h,seg⟩
    exact ⟨h,(pinHash_iff _ _ _ _ _ _ (nf_rep p h) hp).mpr nfEq,
      ⟨path,len,lt,seg⟩,(pinRoot path len seg).mpr rootEq⟩

@[expose] def ownerTag : Hash256 := ⟨jsBindTag,0,0,1⟩

@[expose] def inputRows (d off slot : Nat) (asset : Hash256) (amount : Lane) : Rows :=
  let key := readHash off
  let salt := readHash (off+256)
  let idx := indexLane (off+256+256)
  let o := off+256+256+32
  let c := o+38400
  boolRangeRows off 256 ++ (boolRangeRows (off+256) 256 ++
    (boolRangeRows (off+256+256) 32 ++ (compressRows o (constHash ownerTag) key ++
      (commitRows c asset amount (digestOut o) salt ++
       membershipRows d (c+115200) slot (treeOut c) key idx))))

@[expose] def inputWires (s : InputOpening) (asset : Hash256) (v : UInt64) : Array W :=
  let note := s.note asset v
  hashWires s.spendKey ++ (hashWires s.salt ++ (indexWires s.leafIdx ++
    (compressWires ownerTag s.spendKey ++ (commitWires note ++
      membershipWires (pool5Commit defaultCompress256 note) s.spendKey s.leafIdx s.path))))

@[expose] def inputSize (d : Nat) : Nat :=
  256 + (256 + (32 + (38400 + (115200 + (115200 + pathSize d)))))

theorem input_size (s : InputOpening) (asset : Hash256) (v : UInt64) :
    (inputWires s asset v).size = inputSize s.path.length := by
  simp only [inputWires,inputSize,Array.size_append, hashWires_size, indexWires_size,
    compress_size, commit_size, membership_size]

theorem input_iff (d off slot : Nat) (root asset nf : Hash256) (hv : LaneRep p w amount v)
    (hp : PublicHash p slot nf) (hr : PublicHash p 0 root) :
    Holds p w (inputRows d off slot asset amount) ↔
      ∃ s : InputOpening, s.Valid d root asset nf v ∧ Segment w off (inputWires s asset v) := by
  simp only [inputRows, holds_append, readHash_sound, index_sound, inputWires, segment_append,
    hashWires_size, indexWires_size, readHash_rep p, index_rep p, compress_size, commit_size]
  constructor
  · rintro ⟨⟨k,hk⟩,⟨y,hy⟩,⟨i,hi⟩,ho,hc,hm⟩
    have so := (compress_iff _ (constHash_rep p w ownerTag) hk).mp ho
    have sc := (commit_iff _ asset hv (compress_rep p so) hy).mp hc
    obtain ⟨path,valid,seg⟩ := (membership_iff d _ _ (commit_rep p sc) hk hi hp hr).mp hm
    exact ⟨⟨k,y,i,path⟩,valid,hk,hy,hi,so,sc,seg⟩
  · rintro ⟨s,valid,hk,hy,hi,so,sc,seg⟩
    exact ⟨⟨_,hk⟩,⟨_,hy⟩,⟨_,hi⟩,(compress_iff _ (constHash_rep p w ownerTag) hk).mpr so,
      (commit_iff _ asset hv (compress_rep p so) hy).mpr sc,
      (membership_iff d _ _ (commit_rep p sc) hk hi hp hr).mpr ⟨s.path,valid,seg⟩⟩

end Aurora.Exec.InCircuitJoinSplit
end
