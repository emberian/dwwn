module
public import Aurora.Core.ArenaDecoder.ExprFields

public section
namespace Aurora.Core.ArenaDecoder
open Aurora.Core.ABT Aurora.Core.Syntax
open ExprField

variable {Sig : AlgSig} [Wire Sig.Regime] [∀ r, Wire (Sig.Carrier r)]

@[expose] def unpackExpr (Φ : List (Ty Sig × SecrecyLabel)) (D : List (BindEntry Sig)) (s : SecrecyLabel) :
    UnfoldedNode24 → (a : Ty Sig) → Option (Expr Sig Φ D a s)
  | .opNode (.kernel (.Prim64 (.lit v))) [] 1 h, .word 64 => do
    mark s h
    return .litWord v.toBitVec (← unused? D)
  | .opNode (.kernel (.Con 40 0)) [] 1 h, .unit => do
    mark s h
    return .litUnit (← unused? D)
  | .opNode (.kernel (.Con 49 2))
      [(0,d),(0,.opNode (.kernel (.Prim64 (.bin op))) [(0,x),(0,y)] 1 b)] 1 h, .word 64 => do
    mark s h
    mark s b
    let ⟨L,R,sp⟩ ← unpackSplit D d
    return .bvBin (binPrim64ToBvBinOp op) sp
      (← unpackExpr Φ L s x (.word 64)) (← unpackExpr Φ R s y (.word 64))
  | .opNode (.kernel (.Con tag 1)) [(0,x)] 1 h, a =>
    (mark s h).bind fun _ => singleField Φ D s x (fun d l => unpackExpr Φ d l x) tag a
  | .opNode (.kernel (.Con tag 2)) [(0,m),(0,x)] 1 h, a =>
    (mark s h).bind fun _ => annotatedChild Φ D s m (fun d l => unpackExpr Φ d l x) tag a
  | .opNode (.kernel (.Con tag 3)) [(0,d),(0,x),(0,y)] 1 h, a =>
    (mark s h).bind fun _ => splitPair Φ D s d (fun d l => unpackExpr Φ d l x)
      (fun d l => unpackExpr Φ d l y) tag a
  | .opNode (.kernel (.Con tag 4)) [(0,m),(0,d),(0,x),(0,y)] 1 h, a =>
    (mark s h).bind fun _ => annotatedPair Φ D s m d (fun d l => unpackExpr Φ d l x)
      (fun d l => unpackExpr Φ d l y) tag a
  | _, _ => none

/-- The left inverse recovers the exact intrinsic expression, even with
repeated types in the context and nontrivial linear resource splits. -/
theorem unpackExpr_packExpr {Φ D a s} (e : Expr Sig Φ D a s) :
    unpackExpr Φ D s (packExpr e).val a = some e := by
  induction e with
  | @litWord _ w _ v u =>
    by_cases hw : w = 64
    · subst w
      simp only [packExpr, ↓reduceDIte, Tree.node_val, List.map_nil, unpackExpr, mark_ok,
        Bind.bind, Option.bind_some, unused?_eq u]
      rfl
    · simp only [packExpr, hw, ↓reduceDIte, con, Tree.node_val, List.map_nil, List.map_cons,
        List.length_cons, List.length_nil, Nat.reduceAdd, unpackExpr,
        singleField, mark_ok, Bind.bind, Option.bind_some,
        ↓reduceIte, unpack_pack, unused?_eq u]
      rfl
  | @bvBin _ _ _ w _ op sp x y ix iy =>
    by_cases hw : w = 64
    · subst w
      simp only [packExpr, ↓reduceIte, con, Tree.node_val, List.map_nil, List.map_cons,
        List.length_cons, List.length_nil, Nat.reduceAdd, unpackExpr,
        mark_ok, Bind.bind, Option.bind_some,
        unpackSplit_packSplit, ix, iy, prim_roundtrip]
      rfl
    · simp only [packExpr, hw, ↓reduceIte, con, Tree.node_val, List.map_nil, List.map_cons,
        List.length_cons, List.length_nil, Nat.reduceAdd, unpackExpr,
        annotatedPair, mark_ok, Bind.bind, Option.bind_some,
        unpack_pack, unpackSplit_packSplit, ix, iy]
      rfl
  | litUnit u | litBool _ u | litAddr _ u | litCap _ u | litAlg _ _ u | phiVar _ u =>
    simp only [packExpr, con, Tree.node_val, Tree.var_val, List.map_nil, List.map_cons,
      List.length_cons, List.length_nil, Nat.reduceAdd, unpackExpr,
      singleField, mark_ok, Bind.bind, Option.bind_some,
      unpack_pack, phi?_idx, unused?_eq u]
    rfl
  | _ =>
    simp only [packExpr, con, Tree.node_val, Tree.var_val, List.map_nil, List.map_cons,
      List.length_cons, List.length_nil, Nat.reduceAdd, unpackExpr,
      singleField, annotatedChild, splitPair, annotatedPair,
      mark_ok, Bind.bind, Option.bind_some,
      unpack_pack, unpackSplit_packSplit, delta?_idx, *, ↓reduceDIte]
    rfl

instance exprWire {Φ D a s} : Wire (Expr Sig Φ D a s) where
  pack := packExpr
  unpack t := unpackExpr Φ D s t a
  unpack_pack := unpackExpr_packExpr

end Aurora.Core.ArenaDecoder
end
