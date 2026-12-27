module

public import Aurora.Exec.InCircuitJoinSplit.Basic

/-! A local affine row reads bits of one permutation only. The constant
term includes the Boolean complement or the public round constant.
The GKR transpose consumes exactly the sparse coefficients below. -/

set_option autoImplicit false
public section
namespace Aurora.Exec.KeccakGkr384

open Aurora.Exec.FieldsSoA Aurora.Proof.ProvableCircuit

structure LocalForm (a : SparseAffine GF192Word) : Prop where
  inputs : a.inputs = []
  wires : ∀ t ∈ a.wires, t.1 < 1600

@[expose] def evalForm (a : SparseAffine GF192Word) (x : Nat → GF192Word) : GF192Word :=
  gf192AddExec a.offset
    ((a.wires.map fun t => gf192MulExec t.2 (x t.1)).foldr gf192AddExec gf192Zero)

@[expose] def evalRow (g : GateRow GF192Word) (x : Nat → GF192Word) : Words GF192Word :=
  (evalForm g.left x, evalForm g.right x, evalForm g.out x)

end Aurora.Exec.KeccakGkr384
end
