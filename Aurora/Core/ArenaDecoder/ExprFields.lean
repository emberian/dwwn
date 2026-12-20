module
public import Aurora.Core.ArenaDecoder.Context
public import Aurora.Core.ArenaDecoder.Heads
public import Aurora.Core.ArenaDecoder.Values

/-! # Intrinsic expression readback

At every edge the parent determines the expected type and use label. The
wire carries a split at each binary node and the forgotten width of a
comparison. The two variable namespaces have distinct heads, with the
original index on an actual variable leaf. A machine word and its binary
primitives use Prim64. Other widths use the generic scalar field.

All recursive calls check their children, including virtual wires and the
source of a label weakening. Only the checked contexts supply the witnesses
of resource use in the reconstructed expression.
-/

public section
namespace Aurora.Core.ArenaDecoder
open Aurora.Core.ABT Aurora.Core.Syntax

variable {Sig : AlgSig} [Wire Sig.Regime]

@[expose] def packSplit {L R D} (_sp : SplitCtx (Sig := Sig) L R D) : Tree :=
  pack (L, R)

@[expose] def unpackSplit (D : List (BindEntry Sig)) (t : UnfoldedNode24) :
    Option (Σ L R, SplitCtx L R D) := do
  let (L, R) ← unpack (α := List (BindEntry Sig) × List (BindEntry Sig)) t
  return ⟨L, R, ← split? L R D⟩

@[simp] theorem unpackSplit_packSplit {L R D} (sp : SplitCtx (Sig := Sig) L R D) :
    unpackSplit D (packSplit sp).val = some ⟨L, R, sp⟩ := by
  simp only [unpackSplit, packSplit, unpack_pack, Bind.bind, Option.bind_some, split?_eq sp]
  rfl

namespace ExprField

@[expose] def mark (s : SecrecyLabel) (h : Bool) : Option Unit :=
  if h = (s == .hid) then some () else none

theorem mark_ok (s : SecrecyLabel) : mark s (s == .hid) = some () := ite_eq_left rfl

end ExprField

open ExprField

variable [∀ r, Wire (Sig.Carrier r)]

@[expose] def packExpr {Φ D a s} : Expr Sig Φ D a s → Tree
  | .litUnit _ => con s 40 []
  | .litBool b _ => con s 41 [pack b]
  | .litWord (w := w) v _ =>
    if hw : w = 64 then
      Tree.node (.kernel (.Prim64 (.lit (UInt64.ofBitVec (hw ▸ v))))) [] (hidden := s == .hid)
    else con s 42 [pack v]
  | .litAddr x _ => con s 43 [pack x]
  | .litCap x _ => con s 44 [pack x]
  | .litAlg _ x _ => con s 45 [pack x]
  | .phiVar v _ => con s 46 [Tree.var (phiIdx v) (s == .hid)]
  | .deltaVar v => con s 47 [Tree.var (deltaIdx v) (s == .hid)]
  | .weakenSec (s₁ := l) _ x => con s 48 [pack l, packExpr x]
  | .bvBin (w := w) op sp x y =>
    if w = 64 then
      con s 49 [packSplit sp, Tree.node (.kernel (.Prim64 (.bin (prim op))))
        [(0, packExpr x), (0, packExpr y)] (hidden := s == .hid)]
    else con s 65 [pack op, packSplit sp, packExpr x, packExpr y]
  | .bvUlt (w := w) sp x y => con s 50 [pack w, packSplit sp, packExpr x, packExpr y]
  | .wordToAddr x => con s 51 [packExpr x]
  | .addrOffset off x => con s 52 [pack off, packExpr x]
  | .algNeg x => con s 53 [packExpr x]
  | .algScale c x => con s 54 [pack c, packExpr x]
  | .algBin op sp x y => con s 55 [pack op, packSplit sp, packExpr x, packExpr y]
  | .pair sp x y => con s 56 [packSplit sp, packExpr x, packExpr y]
  | .inl x => con s 57 [packExpr x]
  | .inr y => con s 58 [packExpr y]
  | .readCommitted x => con s 59 [packExpr x]
  | .virtLift d x => con s 60 [pack d, packExpr x]
  | .virtPullbackLin c x => con s 61 [pack c, packExpr x]
  | .virtAdd sp x y => con s 62 [packSplit sp, packExpr x, packExpr y]
  | .virtMul sp x y => con s 63 [packSplit sp, packExpr x, packExpr y]
  | .forceVirt x => con s 64 [packExpr x]

namespace ExprField

/-- A continuation checks the given child under the demand and label
assigned by its parent. Separating the four field layouts keeps the
structural recursion independent of the typed checks. -/
abbrev Plan (Φ : List (Ty Sig × SecrecyLabel)) := (D : List (BindEntry Sig)) → (s : SecrecyLabel) →
  (a : Ty Sig) → Option (Expr Sig Φ D a s)

@[expose] def singleField (Φ : List (Ty Sig × SecrecyLabel)) (D : List (BindEntry Sig)) (s : SecrecyLabel)
    (x : UnfoldedNode24) (readX : Plan Φ) :
    Nat → (a : Ty Sig) → Option (Expr Sig Φ D a s)
  | 41, .bool => do
    return .litBool (← unpack x) (← unused? D)
  | 42, .word w => do
    if w = 64 then none else return .litWord (← unpack x) (← unused? D)
  | 43, .addr => do
    return .litAddr (← unpack x) (← unused? D)
  | 44, .cap => do
    return .litCap (← unpack x) (← unused? D)
  | 45, .alg r => do
    return .litAlg r (← unpack x) (← unused? D)
  | 46, a => do
    let .bvar i b := x | none
    mark s b
    return .phiVar (← phi? Φ a s i) (← unused? D)
  | 47, a => do
    let .bvar i b := x | none
    mark s b
    return .deltaVar (← delta? D a s i)
  | 51, .addr => do
    return .wordToAddr (← readX D s (.word 64))
  | 53, .alg r => do
    return .algNeg (← readX D s (.alg r))
  | 57, .sum a _ => do
    return .inl (← readX D s a)
  | 58, .sum _ b => do
    return .inr (← readX D s b)
  | 59, a => do
    return .readCommitted (← readX D s (.downPos a))
  | 64, .alg r => do
    return .forceVirt (← readX D s (.upNeg r))
  | _, _ => none

@[expose] def annotatedChild (Φ : List (Ty Sig × SecrecyLabel)) (D : List (BindEntry Sig)) (s : SecrecyLabel)
    (m : UnfoldedNode24) (readX : Plan Φ) :
    Nat → (a : Ty Sig) → Option (Expr Sig Φ D a s)
  | 48, a => do
    let src ← unpack (α := SecrecyLabel) m
    if le : src.le s = true then return .weakenSec le (← readX D src a)
    else none
  | 52, .addr => do
    return .addrOffset (← unpack m) (← readX D s .addr)
  | 54, .alg r => do
    return .algScale (← unpack m) (← readX D s (.alg r))
  | 60, .upNeg r => do
    return .virtLift (← unpack m) (← readX D s (.alg r))
  | 61, .upNeg r => do
    return .virtPullbackLin (← unpack m) (← readX D s (.upNeg r))
  | _, _ => none

@[expose] def splitPair (Φ : List (Ty Sig × SecrecyLabel)) (D : List (BindEntry Sig)) (s : SecrecyLabel)
    (d : UnfoldedNode24) (readX readY : Plan Φ) :
    Nat → (a : Ty Sig) → Option (Expr Sig Φ D a s)
  | 56, .prod a b => do
    let ⟨L,R,sp⟩ ← unpackSplit D d
    return .pair sp (← readX L s a) (← readY R s b)
  | 62, .upNeg r => do
    let ⟨L,R,sp⟩ ← unpackSplit D d
    return .virtAdd sp (← readX L s (.upNeg r)) (← readY R s (.upNeg r))
  | 63, .upNeg r => do
    let ⟨L,R,sp⟩ ← unpackSplit D d
    return .virtMul sp (← readX L s (.upNeg r)) (← readY R s (.upNeg r))
  | _, _ => none

@[expose] def annotatedPair (Φ : List (Ty Sig × SecrecyLabel)) (D : List (BindEntry Sig)) (s : SecrecyLabel)
    (m d : UnfoldedNode24) (readX readY : Plan Φ) :
    Nat → (a : Ty Sig) → Option (Expr Sig Φ D a s)
  | 65, .word w => do
    if w = 64 then none else
      let ⟨L,R,sp⟩ ← unpackSplit D d
      return .bvBin (← unpack m) sp
        (← readX L s (.word w)) (← readY R s (.word w))
  | 50, .bool => do
    let w ← unpack (α := Nat) m
    let ⟨L,R,sp⟩ ← unpackSplit D d
    return .bvUlt sp (← readX L s (.word w)) (← readY R s (.word w))
  | 55, .alg r => do
    let ⟨L,R,sp⟩ ← unpackSplit D d
    return .algBin (← unpack m) sp
      (← readX L s (.alg r)) (← readY R s (.alg r))
  | _, _ => none

end ExprField

end Aurora.Core.ArenaDecoder
end
