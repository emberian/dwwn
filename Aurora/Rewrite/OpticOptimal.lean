module
public import Aurora.Rewrite.OpticCuts
public import Aurora.Core.OpenHypergraph.OpticSound

/-! # Tape-independent execution and price of the selected optic -/
set_option backward.match.sparseCases false
public section
namespace Aurora.Rewrite
open Aurora.Core.Syntax Aurora.Core.OpenHypergraph Aurora.Proof.FoldCore
variable {Sig : AlgSig}

/-- Both emitted forward programs evaluate the same registers. The extra
outputs contain their own tape, so we compare the original boundary and
feed each reverse program exactly its own residual values. -/
theorem optic_masks_equivalent (net : HNet Sig) (m n : CutMask) (r : Sig.Regime)
    (x : List (Sig.Carrier r)) (v dx q : RegimeAssign Sig r)
    (ev : evalRegime r net x = some v) :
    evalRegime r (toOptic m net).fwd x = some v ∧
    evalRegime r (toOptic n net).fwd x = some v ∧
    (toOptic m net).fwd.outputs.take net.outputs.length =
      (toOptic n net).fwd.outputs.take net.outputs.length ∧
    ∃ g h, evalRegime r (toOptic m net).rev
        (((toOptic m net).residuals.map v) ++ net.outputs.map q) = some g ∧
      evalRegime r (toOptic n net).rev
        (((toOptic n net).residuals.map v) ++ net.outputs.map q) = some h ∧
      dotPorts r net.inputs g dx = dotPorts r net.inputs h dx := by
  obtain ⟨g,hg,eg⟩ := reverse_correct r m net v dx q
  obtain ⟨h,hh,eh⟩ := reverse_correct r n net v dx q
  refine ⟨ev,ev,?_,g,h,hg,hh,eg.symm.trans eh⟩
  simp only [toOptic, List.take_left]

theorem searchOpticCutMask_vjp_and_cost_optimal {net : HNet Sig} {cap width : Nat}
    {spec : ProofBackendSpec} {winner : CutMask}
    (found : searchOpticCutMask net cap width spec = some winner) :
    (∃ price, checkOpticCutMask net cap spec winner = some price ∧
      ∀ other p, checkOpticCutMask net cap spec other = some p → price ≤ p) ∧
    ∀ (m n : CutMask) (r : Sig.Regime) (x : List (Sig.Carrier r)) (v dx q : RegimeAssign Sig r),
      evalRegime r net x = some v →
      evalRegime r (toOptic m net).fwd x = some v ∧
      evalRegime r (toOptic n net).fwd x = some v ∧
      (toOptic m net).fwd.outputs.take net.outputs.length =
        (toOptic n net).fwd.outputs.take net.outputs.length ∧
      ∃ g h, evalRegime r (toOptic m net).rev
          (((toOptic m net).residuals.map v) ++ net.outputs.map q) = some g ∧
        evalRegime r (toOptic n net).rev
          (((toOptic n net).residuals.map v) ++ net.outputs.map q) = some h ∧
        dotPorts r net.inputs g dx = dotPorts r net.inputs h dx :=
  ⟨searchOpticCutMask_optimal found, optic_masks_equivalent net⟩

end Aurora.Rewrite
end
