module

public import Aurora.Core.OpenHypergraph.Basic
public import Aurora.Core.ArenaDecoder.Values
public import Aurora.Core.ArenaDecoder.Dag

/-! # Direct CSR storage in the annotated arena

The graph is stored as columns. Incidences remain wire indices, including
repeated occurrences in a boundary or an edge. No operation recursively
serializes its producers. Reading follows the shared metadata DAG with
a handle memo. Both passes are linear in the CSR data, including port
occurrences, type labels and literal payloads, for linear field codecs.
-/

public section
namespace Aurora.Core.OpenHypergraph
open Aurora.Core.ABT Aurora.Core.Syntax Aurora.Core.ArenaDecoder
open Aurora.Core.ABT.HomoiconicArena

variable {Sig : AlgSig}

namespace CsrStorage

local instance {α : Type} [Wire α] : Wire (Array α) :=
  Wire.via Array.toList List.toArray (fun _ => rfl)

local instance : Wire FiniteFunction :=
  Wire.via (fun f => (f.table, f.target)) (fun (xs,n) => ⟨xs,n⟩) (fun _ => rfl)

local instance : Wire IndexedCoproduct :=
  Wire.via (fun f => (f.lengths, f.values)) (fun (ns,v) => ⟨ns,v⟩) (fun _ => rfl)

variable [Wire Sig.Regime]

local instance : Wire (WireDecl Sig) :=
  Wire.via (fun d => (d.ty, d.grade, d.sec)) (fun (t,g,s) => ⟨t,g,s⟩) (fun _ => rfl)

/-- A dependent field carries its dictionary index in the first child. -/
private def indexed {α : Type} [Wire α] (tag : Nat) (r : Sig.Regime) (x : α) : Tree :=
  Tree.node (.kernel (.Con tag 2)) [(0, pack r), (0, pack x)]

private def field {α : Type} [Wire α] (tag : Nat) (x : α) : Tree :=
  Tree.node (.kernel (.Con tag 1)) [(0, pack x)]

private theorem indexed_val {α : Type} [Wire α] (tag : Nat) (r : Sig.Regime) (x : α) :
    (indexed tag r x).val = .opNode (.kernel (.Con tag 2)) [(0,(pack r).val),(0,(pack x).val)] := rfl

private theorem field_val {α : Type} [Wire α] (tag : Nat) (x : α) :
    (field tag x).val = .opNode (.kernel (.Con tag 1)) [(0,(pack x).val)] := rfl

variable [∀ r, Wire (Sig.Carrier r)]

def putOp : HOp Sig → Tree
  | .const r c             => indexed 200 r c
  | .copy r k              => field 201 (r,k)
  | .add r                 => field 202 r
  | .neg r                 => field 203 r
  | .scale r c             => indexed 204 r c
  | .mul r                 => field 205 r
  | .matVec r m n w        => indexed 206 r (m,n,w)
  | .varMatVec r m n t     => field 207 (r,m,n,t)
  | .outer r m n           => field 208 (r,m,n)
  | .rankOneUpdate r n a   => indexed 209 r (n,a)
  | .hadamard r k          => field 210 (r,k)
  | .mbpPerm r n g         => field 211 (r,n,g)
  | .lookup r t            => indexed 212 r t
  | .bvPrim w op           => field 213 (w,op)
  | .bridgeEmbed w r t     => field 214 (w,r,t)
  | .blindCommit r h k p   => field 215 (r,h,k,p)
  | .squeezeChal r p       => field 216 (r,p)
  | .memEffect s w b       => field 217 (s,w,b)
  | .gammaSec r            => field 218 r

def getOp : UnfoldedNode24 → Option (HOp Sig)
  | .opNode (.kernel (.Con k 2)) [(0,x),(0,y)] 1 false =>
    (unpack x).bind fun (r : Sig.Regime) =>
      match k with
      | 200 => (unpack y).map (HOp.const r)
      | 204 => (unpack y).map (HOp.scale r)
      | 206 => (unpack y).map fun (m,n,w) => .matVec r m n w
      | 209 => (unpack y).map fun (n,a) => .rankOneUpdate r n a
      | 212 => (unpack y).map (HOp.lookup r)
      | _ => none
  | .opNode (.kernel (.Con k 1)) [(0,x)] 1 false =>
    match k with
    | 201 => (unpack x).map fun (r,n) => .copy r n
    | 202 => (unpack x).map HOp.add
    | 203 => (unpack x).map HOp.neg
    | 205 => (unpack x).map HOp.mul
    | 207 => (unpack x).map fun (r,m,n,t) => .varMatVec r m n t
    | 208 => (unpack x).map fun (r,m,n) => .outer r m n
    | 210 => (unpack x).map fun (r,n) => .hadamard r n
    | 211 => (unpack x).map fun (r,n,g) => .mbpPerm r n g
    | 213 => (unpack x).map fun (w,op) => .bvPrim w op
    | 214 => (unpack x).map fun (w,r,t) => .bridgeEmbed w r t
    | 215 => (unpack x).map fun (r,h,t,p) => .blindCommit r h t p
    | 216 => (unpack x).map fun (r,p) => .squeezeChal r p
    | 217 => (unpack x).map fun (s,w,b) => .memEffect s w b
    | 218 => (unpack x).map HOp.gammaSec
    | _ => none
  | _ => none

theorem get_put (op : HOp Sig) : getOp (putOp op).val = some op := by
  cases op <;>
    simp only [putOp, field_val, indexed_val,
      getOp, unpack_pack, Option.bind_some, Option.map_some]

local instance : Wire (HOp Sig) := ⟨putOp, getOp, get_put⟩

/-- Persist targets and lengths exactly, even for empty segments. -/
@[instance_reducible] def columns : Wire (HHg Sig) :=
  Wire.via (fun g =>
    (g.core.s,g.core.t,g.core.w,g.core.x,g.core.hs,g.core.ht,g.padInputs))
    (fun (s,t,w,x,hs,ht,p) => ⟨⟨s,t,w,x,hs,ht⟩,p⟩) (fun _ => rfl)

end CsrStorage

/-- The storage schema is supplied by the signature. A transcript encoder
alone cannot in general recover even a regime identifier. -/
def csrCodec (Sig : AlgSig) : Option (Wire (HHg Sig)) :=
  Sig.storage.map fun codecs => @CsrStorage.columns Sig codecs.1 codecs.2

/-- The constructor tag separates the CSR schema from term roots. -/
def csrFrame (codec : Wire (HHg Sig)) (g : HHg Sig) : Tree :=
  Tree.node (.kernel (.Con 219 1)) [(0, codec.pack g)]

def readFrame (codec : Wire (HHg Sig)) : UnfoldedNode24 → Option (HHg Sig)
  | .opNode (.kernel (.Con 219 1)) [(0,t)] 1 false => codec.unpack t
  | _ => none

@[expose] def packArena (g : HHg Sig) (a : HomoiconicArena) :
    Option (HomoiconicArena × CamHandle) :=
  (csrCodec Sig).bind fun c => a.internAnnotatedNode (csrFrame c g).val

@[expose] def unpackArena (a : HomoiconicArena) (h : CamHandle) : Option (HHg Sig) :=
  (csrCodec Sig).bind fun c =>
    (readDagBounded a h.toNat (h.toNat+1)).bind (readFrame c)

theorem arena_csr_roundtrip (g : HHg Sig) (a₀ a : HomoiconicArena) (h : CamHandle)
    (v : a₀.Valid) (ok : packArena g a₀ = some (a,h)) :
    a.Valid ∧ unpackArena a h = some g := by
  rw [packArena, Option.bind_eq_some_iff] at ok
  obtain ⟨c,hc,hi⟩ := ok
  obtain ⟨va,_,lt,read⟩ := internAnnotatedNode_roundtrip (csrFrame c g).val v hi
  refine ⟨va, ?_⟩
  rw [unpackArena, hc, Option.bind_some, readDagBounded_full va lt, read, Option.bind_some]
  exact c.unpack_pack g

/-- One slot per metadata occurrence is sufficient. Interner reuse can
only reduce the required capacity. -/
theorem packArena_total (g : HHg Sig) {a : HomoiconicArena} (v : a.Valid)
    (c : Wire (HHg Sig)) (hc : csrCodec Sig = some c)
    (room : a.nodes.size + nodeCount24 (csrFrame c g).val < 2147483648) :
    ∃ b h, packArena g a = some (b,h) ∧ b.Valid ∧ unpackArena b h = some g := by
  obtain ⟨b,h,hi⟩ := internAnnotatedNode_total v _ (csrFrame c g).property room
  have ok : packArena g a = some (b,h) := by rw [packArena, hc, Option.bind_some, hi]
  exact ⟨b,h,ok,arena_csr_roundtrip g a b h v ok⟩

/-- A computable upper bound on the extra capacity required by the
standard signature. It counts data slots, never paths through the net. -/
def csrSlots (g : HHg stdAlgSig) : Nat :=
  nodeCount24 (csrFrame ((csrCodec stdAlgSig).get rfl) g).val

theorem std_packArena_total (g : HHg stdAlgSig) {a : HomoiconicArena} (v : a.Valid)
    (room : a.nodes.size + csrSlots g < 2147483648) :
    ∃ b h, packArena g a = some (b,h) ∧ b.Valid ∧ unpackArena b h = some g :=
  packArena_total g v ((csrCodec stdAlgSig).get rfl) rfl room

end Aurora.Core.OpenHypergraph
end
