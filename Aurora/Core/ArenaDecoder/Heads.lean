module

public import Aurora.Core.Syntax
public import Aurora.Core.ArenaDecoder.Intern

/-! # Shared operator heads for lossless quotation and executable lowering -/

public section
namespace Aurora.Core.ArenaDecoder
open Aurora.Core.ABT Aurora.Core.Syntax

namespace ExprField

/-- Structural inspection fields are zero-binding edges. -/
@[expose] def con (s : SecrecyLabel) (tag : Nat) (xs : List Tree) : Tree :=
  Tree.node (.kernel (.Con tag xs.length)) (xs.map fun t => (0, t)) (by
    rw [List.map_map]
    exact List.map_const') (s == .hid)

@[expose] def prim : BvBinOp → BinPrim64
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .bitXor => .bitXor
  | .bitAnd => .bitAnd

theorem prim_roundtrip (op : BvBinOp) : binPrim64ToBvBinOp (prim op) = op := by
  cases op <;> rfl

end ExprField
end Aurora.Core.ArenaDecoder
end
