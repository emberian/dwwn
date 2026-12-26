module

public import Aurora.Exec.InCircuitJoinSplit.Keccak
public import Aurora.Protocol.Pool5

/-! The Pool5 domain-separated 64-byte compression and its three-compression
tree. Both a note commitment and a nullifier have this shape, with distinct
tagged inputs. No intermediate digest is supplied by a verifier. -/
set_option autoImplicit false
public section
namespace Aurora.Exec.InCircuitJoinSplit
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Exec.PrivateWorkloads Aurora.Proof.ProvableCircuit
open Aurora.Protocol.CustodyAndSettlement

@[expose] def constHash (x : Hash256) : HashBits := fun i => constLane (hLane x i)

theorem constHash_rep (p w : Array W) (x : Hash256) : HashRep p w (constHash x) x :=
  fun _ => constLane_rep p w _

@[expose] def tagged (tag : UInt64) (value : Lane) (domain : UInt64) : HashBits :=
  fun i => match i.val with
  | 0 => constLane tag
  | 1 => value
  | 2 => constLane 0
  | _ => constLane domain

theorem tagged_rep {p w : Array W} {v : Lane} {x : UInt64} (tag domain : UInt64)
    (h : LaneRep p w v x) : HashRep p w (tagged tag v domain) ⟨tag,x,0,domain⟩ :=
  (hashRep_iff ..).mpr ⟨constLane_rep p w _, h, constLane_rep p w _, constLane_rep p w _⟩

@[expose] def compressionState (x y : Hash256) : KState :=
  { zeroKState with
    a00 := x.w0, a01 := x.w1, a02 := x.w2, a03 := x.w3,
    a04 := y.w0, a05 := y.w1, a06 := y.w2, a07 := y.w3,
    a08 := 0x101, a16 := 0x8000000000000000 }

@[expose] def compressionBits (a b : HashBits) : KBits := fun i =>
  match i.val with
  | 0 => a 0
  | 1 => a 1
  | 2 => a 2
  | 3 => a 3
  | 4 => b 0
  | 5 => b 1
  | 6 => b 2
  | 7 => b 3
  | 8 => constLane 0x101
  | 16 => constLane 0x8000000000000000
  | _ => constLane 0

variable {p w : Array W} {a b c d : HashBits} {x y z t : Hash256}

private theorem compression_rep (ha : HashRep p w a x) (hb : HashRep p w b y) :
    KRep p w (compressionBits a b) (compressionState x y) := by
  intro i
  match i with
  | ⟨0,_⟩ => exact ha 0
  | ⟨1,_⟩ => exact ha 1
  | ⟨2,_⟩ => exact ha 2
  | ⟨3,_⟩ => exact ha 3
  | ⟨4,_⟩ => exact hb 0
  | ⟨5,_⟩ => exact hb 1
  | ⟨6,_⟩ => exact hb 2
  | ⟨7,_⟩ => exact hb 3
  | ⟨8,_⟩ | ⟨9,_⟩ | ⟨10,_⟩ | ⟨11,_⟩ | ⟨12,_⟩ | ⟨13,_⟩ | ⟨14,_⟩ | ⟨15,_⟩
  | ⟨16,_⟩ | ⟨17,_⟩ | ⟨18,_⟩ | ⟨19,_⟩ | ⟨20,_⟩ | ⟨21,_⟩ | ⟨22,_⟩ | ⟨23,_⟩
  | ⟨24,_⟩ => exact fun _ => rfl
  | ⟨_+25,_⟩ => omega

@[expose] def compressRows (off : Nat) (a b : HashBits) : Rows :=
  compileKeccakF1600Gadget off (compressionBits a b)

@[expose] def compressWires (x y : Hash256) : Array W := keccakWires (compressionState x y)

theorem compress_size (x y : Hash256) : (compressWires x y).size = 38400 :=
  keccakWires_size _

theorem compress_iff (off : Nat) (ha : HashRep p w a x) (hb : HashRep p w b y) :
    Holds p w (compressRows off a b) ↔ Segment w off (compressWires x y) := by
  rw [compressRows, keccakF1600Gadget_sound_and_complete p w off _ _ (compression_rep ha hb)]
  exact ⟨And.left, fun h => ⟨h, keccakWires_rep p w off _ h⟩⟩

theorem compress_rep (p : Array W) {off : Nat} (h : Segment w off (compressWires x y)) :
    HashRep p w (digestOut off) (defaultCompress256 x y) :=
  digestOut_rep p w off _ (keccakWires_rep p w off (compressionState x y) h)

@[expose] def treeRows (off : Nat) (a b c d : HashBits) : Rows :=
  compressRows off a b ++
  (compressRows (off+38400) c d ++
   compressRows (off+38400+38400) (digestOut off) (digestOut (off+38400)))

@[expose] def treeWires (x y z t : Hash256) : Array W :=
  compressWires x y ++ (compressWires z t ++
    compressWires (defaultCompress256 x y) (defaultCompress256 z t))

theorem tree_size (x y z t : Hash256) : (treeWires x y z t).size = 115200 := by
  simp only [treeWires,Array.size_append,compress_size]

theorem tree_iff (off : Nat) (ha : HashRep p w a x) (hb : HashRep p w b y)
    (hc : HashRep p w c z) (hd : HashRep p w d t) :
    Holds p w (treeRows off a b c d) ↔ Segment w off (treeWires x y z t) := by
  rw [treeRows, treeWires, holds_append, holds_append, segment_append, segment_append,
      compress_size, compress_size, compress_iff off ha hb, compress_iff _ hc hd]
  exact and_congr_right fun h₁ => and_congr_right fun h₂ =>
    compress_iff _ (compress_rep p h₁) (compress_rep p h₂)

theorem tree_rep (p : Array W) {off : Nat} (h : Segment w off (treeWires x y z t)) :
    HashRep p w (digestOut (off+38400+38400))
      (defaultCompress256 (defaultCompress256 x y) (defaultCompress256 z t)) := by
  rw [treeWires, segment_append, segment_append, compress_size, compress_size] at h
  exact compress_rep p h.2.2

end Aurora.Exec.InCircuitJoinSplit
end
