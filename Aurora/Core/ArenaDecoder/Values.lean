module
public import Aurora.Core.ArenaDecoder.StandardValues

/-! # Type indices and values in the annotated arena

Types use distinct constructor tags, including width, regime and both arms of
each binary type. Runtime values use their expected type as the schema. In
particular the wire for a parked demand includes its typed plug and its
optional words and handle. Transcript encodings alone cannot recover every
field of a value, such as the unbounded identifiers of a capability.
-/

public section
namespace Aurora.Core.ArenaDecoder
open Aurora.Core.ABT Aurora.Core.Syntax

variable {Sig : AlgSig} [Wire Sig.Regime]

@[expose] def packTy : Ty Sig → Tree
  | .unit         => Tree.node (.kernel (.Con 20 0)) []
  | .bool         => Tree.node (.kernel (.Con 21 0)) []
  | .word w       => Tree.node (.kernel (.Con 22 1)) [(0, pack w)]
  | .addr         => Tree.node (.kernel (.Con 23 0)) []
  | .cap          => Tree.node (.kernel (.Con 24 0)) []
  | .alg r        => Tree.node (.kernel (.Con 25 1)) [(0, pack r)]
  | .prod a b     => Tree.node (.kernel (.Con 26 2)) [(0, packTy a), (0, packTy b)]
  | .sum a b      => Tree.node (.kernel (.Con 27 2)) [(0, packTy a), (0, packTy b)]
  | .downPos a    => Tree.node (.kernel (.Con 28 1)) [(0, packTy a)]
  | .upNeg r      => Tree.node (.kernel (.Con 29 1)) [(0, pack r)]
  | .sharedNeed a => Tree.node (.kernel (.Con 30 1)) [(0, packTy a)]
  | .coCut a b    => Tree.node (.kernel (.Con 31 2)) [(0, packTy a), (0, packTy b)]

/-- Dispatch on arity before the type tag to keep the recursive matcher
small. All children must be present, unweighted and binder-free. -/
@[expose] def unpackTy : UnfoldedNode24 → Option (Ty Sig)
  | .opNode (.kernel (.Con k 0)) [] 1 false =>
    match k with
    | 20 => some .unit
    | 21 => some .bool
    | 23 => some .addr
    | 24 => some .cap
    | _ => none
  | .opNode (.kernel (.Con k 1)) [(0,x)] 1 false =>
    match k with
    | 22 => (unpack x).map Ty.word
    | 25 => (unpack x).map Ty.alg
    | 28 => (unpackTy x).map Ty.downPos
    | 29 => (unpack x).map Ty.upNeg
    | 30 => (unpackTy x).map Ty.sharedNeed
    | _ => none
  | .opNode (.kernel (.Con k 2)) [(0,a),(0,b)] 1 false =>
    match k with
    | 26 => (unpackTy a).bind fun x => (unpackTy b).map (Ty.prod x)
    | 27 => (unpackTy a).bind fun x => (unpackTy b).map (Ty.sum x)
    | 31 => (unpackTy a).bind fun x => (unpackTy b).map (Ty.coCut x)
    | _ => none
  | _ => none

theorem unpackTy_packTy (a : Ty Sig) : unpackTy (packTy a).val = some a := by
  induction a <;>
    simp only [packTy, Tree.node_val, List.map_cons, List.map_nil, unpackTy, unpack_pack,
      Option.bind_some, Option.map_some, *]

instance : Wire (Ty Sig) := ⟨packTy, unpackTy, unpackTy_packTy⟩

instance : Wire (BindEntry Sig) :=
  Wire.via (fun e => (e.ty, e.grade, e.sec)) (fun (a,g,s) => ⟨a,g,s⟩) (fun _ => rfl)

instance instWireCommittedCell {α : Type} [Wire α] : Wire (CommittedCell α) :=
  Wire.via (fun c => (c.val, c.phase)) (fun (x,p) => ⟨x,p⟩) (fun _ => rfl)

instance {α : Type} [Wire α] : Wire (VirtualWire α) :=
  Wire.via (fun c => (c.val, c.deg)) (fun (x,d) => ⟨x,d⟩) (fun _ => rfl)

instance instWirePendingCutVal {α β : Type} [Wire α] [Wire β] : Wire (PendingCutVal α β) :=
  Wire.via (fun c => (c.slotIdx, c.gen, c.payload, c.demandTag,
      c.expectedPlug, c.demandWords, c.demandHandle))
    (fun (i,g,x,t,p,w,h) => ⟨i,g,x,t,p,w,h⟩) (fun _ => rfl)

variable [∀ r, Wire (Sig.Carrier r)]

/-- Compute the codec from the expected type, including at arbitrary nested
demand types. The recursive instances carry the left-inverse proof. -/
@[expose, instance_reducible] def denoteWire : (a : Ty Sig) → Wire a.denote
  | .unit => inferInstanceAs (Wire Unit)
  | .bool => inferInstanceAs (Wire Bool)
  | .word w => inferInstanceAs (Wire (BitVec w))
  | .addr => inferInstanceAs (Wire (BitVec 64))
  | .cap => inferInstanceAs (Wire CapVal)
  | .alg r => inferInstanceAs (Wire (Sig.Carrier r))
  -- Pass each recursive dictionary once. Reconstructing it via
  -- inferInstanceAs duplicates the calls in the pack and unpack fields.
  | .prod a b => @Wire.instProd a.denote b.denote (denoteWire a) (denoteWire b)
  | .sum a b => @Wire.instSum a.denote b.denote (denoteWire a) (denoteWire b)
  | .downPos a => @instWireCommittedCell a.denote (denoteWire a)
  | .upNeg r => inferInstanceAs (Wire (VirtualWire (Sig.Carrier r)))
  | .sharedNeed a => denoteWire a
  | .coCut a b => @instWirePendingCutVal a.denote b.denote (denoteWire a) (denoteWire b)

omit [Wire Sig.Regime] in
theorem unpack_denote_pack (a : Ty Sig) (v : a.denote) :
    letI := denoteWire a
    unpack (pack v).val = some v :=
  (denoteWire a).unpack_pack v

end Aurora.Core.ArenaDecoder
end
