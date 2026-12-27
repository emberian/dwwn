module

public import Aurora.Exec.InCircuitJoinSplit.PackedCall
import all Aurora.Exec.InCircuitJoinSplit.Pins
import all Aurora.Exec.InCircuitJoinSplit.Footprint
import all Aurora.Exec.InCircuitJoinSplit.NoteFootprint

/-!
# Packed owner, commitment and nullifier constraints

Each compression consumes two four-lane digests and returns five constrained
lanes. The first four feed the next compression or the public endpoint.
The spend uses the same index bits for its route tag and its path.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.InCircuitJoinSplit.AuthenticatedPacked

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Exec.PrivateWorkloads Aurora.Proof.ProvableCircuit
open Aurora.Protocol.CustodyAndSettlement
open Aurora.Exec.KeccakGkr384 (pack_size)

@[expose] def fixedDigest (x : Hash256) : DigestAff :=
  fun i => affConst (laneWord (hLane x i))

@[expose] def taggedDigest (tag : UInt64) (value : Lane) (domain : UInt64) : DigestAff :=
  fun i => match i.val with
  | 0 => affConst (laneWord tag)
  | 1 => packLaneAff 64 (atBit value)
  | 2 => affZero
  | _ => affConst (laneWord domain)

@[expose] def compressionAff (a e : DigestAff) : StateAff := fun i =>
  match i.val with
  | 0 => a 0
  | 1 => a 1
  | 2 => a 2
  | 3 => a 3
  | 4 => e 0
  | 5 => e 1
  | 6 => e 2
  | 7 => e 3
  | 8 => affConst (laneWord 0x101)
  | 16 => affConst (laneWord 0x8000000000000000)
  | _ => affZero

@[expose] def treeRows (b r : Nat) (a e c d : DigestAff) : Rows :=
  callRows b r (compressionAff a e) ++
    (callRows (b+17) (r+5) (compressionAff c d) ++
      callRows (b+34) (r+10) (compressionAff (digest r) (digest (r+5))))

@[expose] def frontPorts (s : InputOpening) (asset : Hash256) (v : UInt64) : List KState :=
  let n := s.note asset v
  let leaf := pool5Commit defaultCompress256 n
  compressionState ownerTag s.spendKey ::
    (notePorts n ++ treePorts ⟨jsRouteTag,0,0,2⟩ leaf
      ⟨jsRouteTag,s.leafIdx.toUInt64,0,1⟩ s.spendKey)

theorem frontPorts_length (s : InputOpening) (asset : Hash256) (v : UInt64) :
    (frontPorts s asset v).length = 7 := rfl

theorem inputPorts_eq (s : InputOpening) (asset : Hash256) (v : UInt64) :
    inputPorts s asset v = frontPorts s asset v ++
      pathPorts s.leafIdx (pool5Commit defaultCompress256 (s.note asset v)) s.path := rfl

@[expose] def spendRows (b r k j : Nat) (asset nf : Hash256) (amount : Lane) : Rows :=
  callRows b r (compressionAff (fixedDigest ownerTag) (digest k)) ++
    (treeRows (b+17) (r+5) (taggedDigest jsBindTag amount 0) (fixedDigest asset)
      (digest r) (digest (k+4)) ++
    (treeRows (b+68) (r+20) (fixedDigest ⟨jsRouteTag,0,0,2⟩) (digest (r+15))
      (taggedDigest jsRouteTag (indexLane j) 1) (digest k) ++ pin (digest (r+30)) nf))

@[expose] def frontRows (b r k j : Nat) (asset nf : Hash256) (amount : Lane) : Rows :=
  boolRangeRows j 32 ++ spendRows b r k j asset nf amount

@[expose] def outputRows (b r k : Nat) (asset cm : Hash256) (amount : Lane) : Rows :=
  treeRows b r (taggedDigest jsBindTag amount 0) (fixedDigest asset) (digest k) (digest (k+4)) ++
    pin (digest (r+10)) cm

variable {p w : Array W} {b r k j : Nat} {a e c d : DigestAff} {x y z t : Hash256}
  {amount : Lane} {v : UInt64}

private theorem fixed_rep (p w : Array W) (x : Hash256) : DRep p w (fixedDigest x) x :=
  fun _ => rfl

private theorem tagged_rep (tag domain : UInt64) (hv : LaneRep p w amount v) :
    DRep p w (taggedDigest tag amount domain) ⟨tag,v,0,domain⟩ := by
  intro i
  match i with
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => exact pack_rep hv
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl

private theorem compression_rep (ha : DRep p w a x) (he : DRep p w e y) :
    SRep p w (compressionAff a e) (compressionState x y) := by
  intro i
  match i with
  | ⟨0,_⟩ => exact ha 0
  | ⟨1,_⟩ => exact ha 1
  | ⟨2,_⟩ => exact ha 2
  | ⟨3,_⟩ => exact ha 3
  | ⟨4,_⟩ => exact he 0
  | ⟨5,_⟩ => exact he 1
  | ⟨6,_⟩ => exact he 2
  | ⟨7,_⟩ => exact he 3
  | ⟨8,_⟩ | ⟨9,_⟩ | ⟨10,_⟩ | ⟨11,_⟩ | ⟨12,_⟩ | ⟨13,_⟩ | ⟨14,_⟩ | ⟨15,_⟩
  | ⟨16,_⟩ | ⟨17,_⟩ | ⟨18,_⟩ | ⟨19,_⟩ | ⟨20,_⟩ | ⟨21,_⟩ | ⟨22,_⟩ | ⟨23,_⟩
  | ⟨24,_⟩ => rfl
  | ⟨_+25,_⟩ => omega

private theorem compress_rep (p : Array W) (s : Segment w r (resultData (compressionState x y))) :
    DRep p w (digest r) (defaultCompress256 x y) := results_rep p w r _ s

private theorem tree_rep (p : Array W) (s : Segment w r (results (treePorts x y z t))) :
    DRep p w (digest (r+10))
      (defaultCompress256 (defaultCompress256 x y) (defaultCompress256 z t)) := by
  simp only [treePorts, results_cons, segment_append, resultData_size] at s
  exact compress_rep p s.2.2.1

private theorem tree_iff (perm : Perms w b 3) (low : Low w r 15)
    (ha : DRep p w a x) (he : DRep p w e y) (hc : DRep p w c z) (hd : DRep p w d t) :
    Holds p w (treeRows b r a e c d) ↔
      Segment w b (packedPorts (treePorts x y z t)) ∧ Segment w r (results (treePorts x y z t)) := by
  have first := call_iff (perm.sub 0 1 (by decide)) (low.sub r 5 (by omega) (by omega))
    (compression_rep ha he)
  have second := call_iff (perm.sub 1 1 (by decide)) (low.sub (r+5) 5 (by omega) (by omega))
    (compression_rep hc hd)
  have third (s : Segment w r (resultData (compressionState x y)))
      (u : Segment w (r+5) (resultData (compressionState z t))) :=
    call_iff (perm.sub 2 1 (by decide)) (low.sub (r+10) 5 (by omega) (by omega))
      (compression_rep (compress_rep p s) (compress_rep p u))
  have empty₀ (i : Nat) : Segment w i (packedPorts []) := fun m hm => (Nat.not_lt_zero m hm).elim
  have empty₁ (i : Nat) : Segment w i (results []) := by
    intro m hm
    rw [results_size, List.length_nil, Nat.mul_zero] at hm
    omega
  simp only [treeRows, holds_append, treePorts, packedPorts_cons, results_cons,
    segment_append, pack_size, resultData_size, empty₀, empty₁, and_true]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    obtain ⟨x₁,y₁⟩ := first.mp h₁
    obtain ⟨x₂,y₂⟩ := second.mp h₂
    obtain ⟨x₃,y₃⟩ := (third y₁ y₂).mp h₃
    exact ⟨⟨x₁,x₂,x₃⟩,y₁,y₂,y₃⟩
  · rintro ⟨⟨x₁,x₂,x₃⟩,y₁,y₂,y₃⟩
    exact ⟨first.mpr ⟨x₁,y₁⟩,second.mpr ⟨x₂,y₂⟩,(third y₁ y₂).mpr ⟨x₃,y₃⟩⟩

theorem output_iff (asset cm : Hash256) (perm : Perms w b 3) (low : Low w r 15)
    (key : Low w k 8) (hv : LaneRep p w amount v) :
    Holds p w (outputRows b r k asset cm amount) ↔
      ∃ s : OutputOpening, s.Valid asset cm v ∧
        Segment w k (digestData s.owner ++ digestData s.salt) ∧
        Segment w b (packedPorts (outputPorts s asset v)) ∧
        Segment w r (results (outputPorts s asset v)) := by
  simp only [outputRows, holds_append, segment_append, digestData_size, digest_rep p]
  constructor
  · rintro ⟨rows,hpin⟩
    obtain ⟨owner,ho⟩ := key.read p k (by omega) (by omega)
    obtain ⟨salt,hs⟩ := key.read p (k+4) (by omega) (by omega)
    obtain ⟨sb,sr⟩ := (tree_iff perm low (tagged_rep jsBindTag 0 hv)
      (fixed_rep p w asset) ho hs).mp rows
    exact ⟨⟨owner,salt⟩,(pin_iff (tree_rep p sr)).mp hpin,⟨ho,hs⟩,sb,sr⟩
  · rintro ⟨s,valid,⟨ho,hs⟩,sb,sr⟩
    exact ⟨(tree_iff perm low (tagged_rep jsBindTag 0 hv)
      (fixed_rep p w asset) ho hs).mpr ⟨sb,sr⟩,
      (pin_iff (tree_rep p (x := ⟨jsBindTag,v,0,0⟩) (y := asset)
        (z := s.owner) (t := s.salt) sr)).mpr valid⟩

theorem front_rep (p w : Array W) (r : Nat) (s : InputOpening) (asset : Hash256) (v : UInt64)
    (seg : Segment w r (results (frontPorts s asset v))) :
    DRep p w (digest (r+15)) (pool5Commit defaultCompress256 (s.note asset v)) := by
  simp only [frontPorts, results_cons, segment_append, resultData_size, results_append] at seg
  exact tree_rep p (x := ⟨jsBindTag,v,0,0⟩) (y := asset) (z := (s.note asset v).owner)
    (t := s.salt) seg.2.1

private theorem front_inner (asset nf : Hash256) (perm : Perms w b 7) (low : Low w r 35)
    (hv : LaneRep p w amount v) (s : InputOpening)
    (hk : DRep p w (digest k) s.spendKey) (hs : DRep p w (digest (k+4)) s.salt)
    (hi : LaneRep p w (indexLane j) s.leafIdx.toUInt64) :
    Holds p w (spendRows b r k j asset nf amount) ↔
    pool5Nullifier defaultCompress256 (pool5Commit defaultCompress256 (s.note asset v))
      s.spendKey s.leafIdx = nf ∧ Segment w b (packedPorts (frontPorts s asset v)) ∧
        Segment w r (results (frontPorts s asset v)) := by
  let n := s.note asset v
  let x := pool5Commit defaultCompress256 n
  let tag : Hash256 := ⟨jsRouteTag,0,0,2⟩
  let route : Hash256 := ⟨jsRouteTag,s.leafIdx.toUInt64,0,1⟩
  have owner := call_iff (perm.sub 0 1 (by decide)) (low.sub r 5 (by omega) (by omega))
    (compression_rep (fixed_rep p w ownerTag) hk)
  have note (a : Segment w r (resultData (compressionState ownerTag s.spendKey))) :=
    tree_iff (perm.sub 1 3 (by decide)) (low.sub (r+5) 15 (by omega) (by omega))
      (tagged_rep jsBindTag 0 hv) (fixed_rep p w asset) (compress_rep p a) hs
  have nullifier (a : Segment w (r+5) (results (notePorts n))) :=
    tree_iff (perm.sub 4 3 (by decide)) (low.sub (r+20) 15 (by omega) (by omega))
      (fixed_rep p w tag)
      (tree_rep p (x := ⟨jsBindTag,v,0,0⟩) (y := asset) (z := n.owner) (t := s.salt) a)
      (tagged_rep jsRouteTag 1 hi) hk
  have last (a : Segment w (r+20) (results (treePorts tag x route s.spendKey))) :
      Holds p w (pin (digest (r+30)) nf) ↔
        pool5Nullifier defaultCompress256 x s.spendKey s.leafIdx = nf :=
    pin_iff (tree_rep p a)
  simp only [spendRows, holds_append, frontPorts, packedPorts_cons, results_cons, packedPorts_append,
    results_append, segment_append, pack_size, resultData_size, packedPorts_size, results_size]
  constructor
  · rintro ⟨o,m,u,h⟩
    obtain ⟨bo,ro⟩ := owner.mp o
    obtain ⟨bm,rm⟩ := (note ro).mp m
    obtain ⟨bu,ru⟩ := (nullifier rm).mp u
    exact ⟨(last ru).mp h,⟨bo,bm,bu⟩,ro,rm,ru⟩
  · rintro ⟨eq,⟨bo,bm,bu⟩,ro,rm,ru⟩
    exact ⟨owner.mpr ⟨bo,ro⟩,(note ro).mpr ⟨bm,rm⟩,(nullifier rm).mpr ⟨bu,ru⟩,(last ru).mpr eq⟩

/-- The seven calls preceding the path use one key, salt and bounded-width
index. Both consumers of the leaf read the digest at result offset 15. -/
theorem front_iff (asset nf : Hash256) (perm : Perms w b 7) (low : Low w r 35)
    (key : Low w k 8) (hv : LaneRep p w amount v) :
    Holds p w (frontRows b r k j asset nf amount) ↔
      ∃ sk salt : Hash256, ∃ i : UInt32,
        let s : InputOpening := ⟨sk,salt,i,[]⟩
        let x := pool5Commit defaultCompress256 (s.note asset v)
        pool5Nullifier defaultCompress256 x sk i = nf ∧
          Segment w k (digestData sk ++ digestData salt) ∧ Segment w j (indexWires i) ∧
          Segment w b (packedPorts (frontPorts s asset v)) ∧
          Segment w r (results (frontPorts s asset v)) := by
  rw [frontRows, holds_append, index_sound]
  simp only [segment_append, digestData_size, digest_rep p, index_rep p]
  constructor
  · rintro ⟨⟨i,hi⟩,rows⟩
    obtain ⟨sk,hk⟩ := key.read p k (by omega) (by omega)
    obtain ⟨salt,hs⟩ := key.read p (k+4) (by omega) (by omega)
    obtain ⟨eq,sb,sr⟩ :=
      (front_inner asset nf perm low hv ⟨sk,salt,i,[]⟩ hk hs hi).mp rows
    exact ⟨sk,salt,i,eq,⟨hk,hs⟩,hi,sb,sr⟩
  · rintro ⟨sk,salt,i,eq,⟨hk,hs⟩,hi,sb,sr⟩
    exact ⟨⟨i,hi⟩,(front_inner asset nf perm low hv ⟨sk,salt,i,[]⟩ hk hs hi).mpr ⟨eq,sb,sr⟩⟩

variable {n : Nat}

private theorem fixed_ok (n : Nat) (x : Hash256) : DOk n (fixedDigest x) :=
  fun _ => (Footprint.const n _).weaken (by decide)

private theorem tagged_ok (tag domain : UInt64) (h : Footprint.LaneOk n amount) :
    DOk n (taggedDigest tag amount domain) := by
  intro i
  rw [taggedDigest]
  split
  · exact (Footprint.const n _).weaken (by decide)
  · exact Footprint.packed h 64 (by decide)
  · exact (Footprint.zero n).weaken (by decide)
  · exact (Footprint.const n _).weaken (by decide)

private theorem compression_ok (ha : DOk n a) (he : DOk n e) :
    SOk n (compressionAff a e) := by
  intro i
  rw [compressionAff]
  split <;> first
    | exact ha _
    | exact he _
    | exact (Footprint.const n _).weaken (by decide)
    | exact (Footprint.zero n).weaken (by decide)

private theorem tree_bound (hb : b+51 ≤ n) (hr : r+15 ≤ n)
    (ha : DOk n a) (he : DOk n e) (hc : DOk n c) (hd : DOk n d) :
    Footprint.Bound n 30 24000 (treeRows b r a e c d) := by
  have f := call_bound (b := b) (r := r) (by omega) (by omega) (compression_ok ha he)
  have g := call_bound (b := b+17) (r := r+5) (by omega) (by omega) (compression_ok hc hd)
  have h := call_bound (b := b+34) (r := r+10) (by omega) (by omega)
    (compression_ok (digest_ok (n := n) (r := r) (by omega)) (digest_ok (r := r+5) (by omega)))
  exact f.append (g.append h)

theorem output_bound (asset cm : Hash256)
    (hb : b+51 ≤ n) (hr : r+15 ≤ n) (hk : k+8 ≤ n) (hv : Footprint.LaneOk n amount) :
    Footprint.Bound n 34 26000 (outputRows b r k asset cm amount) := by
  have m := tree_bound hb hr (tagged_ok jsBindTag 0 hv) (fixed_ok n asset)
    (digest_ok (r := k) (by omega)) (digest_ok (r := k+4) (by omega))
  have h := pin_bound (digest_ok (n := n) (r := r+10) (by omega)) cm
  exact (m.append h).weaken (by decide)

theorem front_bound (asset nf : Hash256)
    (hb : b+119 ≤ n) (hr : r+35 ≤ n) (hk : k+8 ≤ n) (hj : j+32 ≤ n)
    (hv : Footprint.LaneOk n amount) :
    Footprint.Bound n 106 60000 (frontRows b r k j asset nf amount) := by
  have key := digest_ok (r := k) (n := n) (by omega)
  have a := Footprint.bool_bound (off := j) (n := 32) hj
  have o := call_bound (b := b) (r := r) (by omega) (by omega)
    (compression_ok (fixed_ok n ownerTag) key)
  have m := tree_bound (b := b+17) (r := r+5) (by omega) (by omega)
    (tagged_ok jsBindTag 0 hv) (fixed_ok n asset) (digest_ok (r := r) (by omega))
    (digest_ok (r := k+4) (by omega))
  have u := tree_bound (b := b+68) (r := r+20) (by omega) (by omega)
    (fixed_ok n ⟨jsRouteTag,0,0,2⟩) (digest_ok (r := r+15) (by omega))
    (tagged_ok jsRouteTag 1 (Footprint.index_ok (off := j) hj)) key
  have h := pin_bound (digest_ok (n := n) (r := r+30) (by omega)) nf
  exact (a.append (o.append (m.append (u.append h)))).weaken (by decide)

end Aurora.Exec.InCircuitJoinSplit.AuthenticatedPacked
end
