module
public import Aurora.Core.ArenaDecoder.Expressions

/-! # Simultaneous register writes

Tag 23 carries the ordered register destinations. Each value child pairs
its context split with the public word expression. The optional PC and
continuation use the final one or two edges. Repeated destinations are
retained so the evaluator can give its duplicate-write trap.
-/

public section
namespace Aurora.Core.ArenaDecoder
open Aurora.Core.ABT Aurora.Core.Syntax

variable {Sig : AlgSig} [Wire Sig.Regime] [∀ r, Wire (Sig.Carrier r)]

variable {Φ : List (Ty Sig × SecrecyLabel)} {D E : List (BindEntry Sig)}

@[expose] def parKids (pc : Option (Expr Sig Φ E .addr .pub)) (body : Tree) :
    {D : List (BindEntry Sig)} → RegWriteBatch Sig Φ D → List (Nat × Tree)
  | _, .nil _ =>
    match pc with
    | none => [(0, body)]
    | some x => [(0, pack x), (0, body)]
  | _, .cons _ sp x xs =>
    (0, Tree.node (.kernel (.Con 23 2)) [(0, packSplit sp), (0, pack x)]) ::
      parKids pc body xs

theorem parKids_arity (w : RegWriteBatch Sig Φ D)
    (pc : Option (Expr Sig Φ E .addr .pub)) (body : Tree) :
    (parKids pc body w).map Prod.fst =
      (AuroraOp.parCommit (regWriteIds w) pc.isSome).valence := by
  rw [AuroraOp.valence]
  induction w with
  | nil => cases pc <;> rfl
  | cons _ _ _ _ ih =>
    rw [parKids, List.map_cons, ih]
    cases pc <;> rfl

@[expose] def packPar (w : RegWriteBatch Sig Φ D)
    (pc : Option (Expr Sig Φ E .addr .pub)) (body : Tree) : Tree :=
  Tree.node (.parCommit (regWriteIds w) pc.isSome) (parKids pc body w) (parKids_arity w pc body)

theorem nodeCount24_packPar_lt (w : RegWriteBatch Sig Φ D)
    (pc : Option (Expr Sig Φ E .addr .pub)) (body : Tree) :
    nodeCount24 body.val < nodeCount24 (packPar w pc body).val := by
  rw [packPar, Tree.node_val, nodeCount24]
  apply Nat.lt_succ_of_le
  induction w with
  | nil =>
    cases pc with
    | none => exact Nat.le_refl _
    | some _ => exact Nat.le_add_left _ _
  | cons _ _ _ _ ih =>
    rw [parKids, List.map_cons, kidsCount24]
    exact Nat.le_trans ih (Nat.le_add_left _ _)

@[expose] def readParKids (Φ : List (Ty Sig × SecrecyLabel)) (E : List (BindEntry Sig)) (next : Bool) :
    List Nat → (D : List (BindEntry Sig)) → List (Nat × UnfoldedNode24) →
      Option (RegWriteBatch Sig Φ D × Option (Expr Sig Φ E .addr .pub) × UnfoldedNode24)
  | [], D, kids =>
    match next, kids with
    | false, [(0, body)] => (unused? D).map fun u => (.nil u, none, body)
    | true, [(0, x), (0, body)] =>
      (unused? D).bind fun u =>
        (unpack (α := Expr Sig Φ E .addr .pub) x).map fun p => (.nil u, some p, body)
    | _, _ => none
  | r :: rs, D, (0, .opNode (.kernel (.Con 23 2)) [(0, c), (0, x)] 1 false) :: rest =>
    (unpackSplit D c).bind fun ⟨L,R,sp⟩ =>
      (unpack (α := Expr Sig Φ L (.word 64) .pub) x).bind fun v =>
        (readParKids Φ E next rs R rest).map fun tail => (.cons r sp v tail.1, tail.2)
  | _, _, _ => none

@[expose] def unpackPar (Φ : List (Ty Sig × SecrecyLabel)) (D E : List (BindEntry Sig)) :
    UnfoldedNode24 →
      Option (RegWriteBatch Sig Φ D × Option (Expr Sig Φ E .addr .pub) × UnfoldedNode24)
  | .opNode (.parCommit rs next) kids 1 false => readParKids Φ E next rs D kids
  | _ => none

@[simp] theorem unpackPar_packPar (w : RegWriteBatch Sig Φ D)
    (pc : Option (Expr Sig Φ E .addr .pub)) (body : Tree) :
    unpackPar Φ D E (packPar w pc body).val = some (w, pc, body.val) := by
  rw [packPar, Tree.node_val, unpackPar]
  induction w with
  | nil u =>
    cases pc with
    | none => simp only [regWriteIds, parKids, List.map_cons, List.map_nil, Option.isSome_none,
        readParKids, unused?_eq u, Option.map_some]
    | some _ => simp only [regWriteIds, parKids, List.map_cons, List.map_nil, Option.isSome_some,
        readParKids, unused?_eq u, Option.bind_some, unpack_pack, Option.map_some]
  | cons _ _ _ _ ih =>
    simp only [regWriteIds, parKids, List.map_cons, Tree.node_val, List.map_nil,
      readParKids, unpack_pack, Option.bind_some, unpackSplit_packSplit, ih, Option.map_some]

/-- With no PC expression the entire PC demand must admit weakening. -/
@[expose] def unusedPc? : (pc : Option (Expr Sig Φ E .addr .pub)) →
    Option (pc.isNone = true → UnusedCtx E)
  | none => (unused? E).map fun u _ => u
  | some _ => some fun h => nomatch h

omit [Wire Sig.Regime] [∀ r, Wire (Sig.Carrier r)] in
theorem unusedPc?_eq {pc : Option (Expr Sig Φ E .addr .pub)}
    (u : pc.isNone = true → UnusedCtx E) : unusedPc? pc = some u := by
  cases pc with
  | none =>
    rw [unusedPc?, unused?_eq (u rfl), Option.map_some]
  | some _ =>
    apply congrArg some
    funext h
    cases h

end Aurora.Core.ArenaDecoder
end
