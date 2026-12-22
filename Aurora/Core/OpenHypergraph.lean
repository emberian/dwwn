module
public import Aurora.Core.OpenHypergraph.Adapt
public import Aurora.Core.OpenHypergraph.ArenaCsr
public import Aurora.Core.OpenHypergraph.OpticSound
public import Aurora.Core.OpenHypergraph.Project
import all Aurora.Core.OpenHypergraph.Net

/-! # Graded hypergraph compiler and its verified reverse pass -/

public section
namespace Aurora.Core.OpenHypergraph
open Aurora.Core.Syntax

/-- Check grades and run both legs, retaining the primal assignment
so consumers can read any number of primal outputs alongside the VJP. -/
@[expose] def evalPullback {Sig : AlgSig} (r : Sig.Regime) (mask : CutMask) (net : HNet Sig)
    (x : List (Sig.Carrier r)) (q : RegimeAssign Sig r) :
    Option (RegimeAssign Sig r × RegimeAssign Sig r) := do
  guard (wfGraded (toHg net))
  let o := toOptic mask net
  let v ← evalRegime r o.fwd x
  let g ← evalRegime r o.rev (o.residuals.map v ++ net.outputs.map q)
  return (v,g)

theorem eval_forward {Sig : AlgSig} (r : Sig.Regime) (mask : CutMask) (net : HNet Sig)
    (x : List (Sig.Carrier r)) :
    evalRegime r (toOptic mask net).fwd x = evalRegime r net x := rfl

/-- The checked call succeeds on every admitted primal execution. -/
theorem evalPullback_sound {Sig : AlgSig} (r : Sig.Regime) (mask : CutMask) (net : HNet Sig)
    (x : List (Sig.Carrier r)) (v dx q : RegimeAssign Sig r)
    (wf : wfGraded (toHg net) = true) (ev : evalRegime r net x = some v) :
    ∃ g, evalPullback r mask net x q = some (v,g) ∧
      dotPorts r net.outputs q (jvpRegime r net v dx) = dotPorts r net.inputs g dx := by
  obtain ⟨g,hg,dual⟩ := reverse_correct r mask net v dx q
  exact ⟨g, by simp [evalPullback, guard, wf, eval_forward, ev, hg], dual⟩

/-- Project the reverse execution from the checked call. -/
theorem toOptic_vjp_sound {Sig : AlgSig} (r : Sig.Regime) (mask : CutMask) (net : HNet Sig)
    (x : List (Sig.Carrier r)) (v dx q : RegimeAssign Sig r)
    (wf : wfGraded (toHg net) = true) (ev : evalRegime r net x = some v) :
    ∃ revAssign,
      evalRegime r (toOptic mask net).rev
        (((toOptic mask net).residuals.map v) ++ (net.outputs.map q)) = some revAssign ∧
      dotPorts r net.outputs q (jvpRegime r net v dx) =
        dotPorts r net.inputs revAssign dx := by
  obtain ⟨g,run,dual⟩ := evalPullback_sound r mask net x v dx q wf ev
  refine ⟨g, ?_, dual⟩
  simpa [evalPullback, guard, wf, eval_forward, ev, Option.bind_eq_some_iff] using run

/-- The standard spine is polymorphic in the algebra. Successful storage
requires the signature's lossless arena codec and room for the CSR root. -/
@[expose] def stdHypergraphOpticSpine (Sig : AlgSig) : HypergraphOpticSpine Sig where
  toHg := toHg
  wfGraded := wfGraded
  evalRegime := evalRegime
  jvpRegime := jvpRegime
  toOptic := toOptic
  adapt := adapt
  packArena := packArena
  unpackArena := unpackArena
  linear_zero_residuals := linear_zero_residuals
  toOptic_vjp_sound := toOptic_vjp_sound
  blindPads_linExact_once := blindPads_linExact_once
  arena_csr_roundtrip := fun g a₀ a h hv _ => arena_csr_roundtrip g a₀ a h hv

/-- An open nonlinear example with a shared operand. The two product-rule
contributions and the direct summand meet at one input cotangent. -/
@[expose] def squarePlus {Sig : AlgSig} (r : Sig.Regime) : HNet Sig :=
  ⟨List.replicate 3 ⟨.alg r, .omega, .pub⟩,
   [⟨.mul r, [0,0], [1]⟩, ⟨.add r, [1,0], [2]⟩], [0], [], [2]⟩

theorem squarePlus_graded {Sig : AlgSig} (r : Sig.Regime) :
    wfGraded (toHg (squarePlus (Sig := Sig) r)) = true := by
  rw [wfGraded, ofHg_toHg]
  rfl

theorem squarePlus_pullback {Sig : AlgSig} (r : Sig.Regime) (x : Sig.Carrier r)
    (dx q : RegimeAssign Sig r) :
    let net := squarePlus (Sig := Sig) r
    let o := toOptic #[] net
    o.residuals = [0] ∧ wfGraded (toHg net) = true ∧
    (∃ g, evalPullback r #[] net [x] q = some ((evalRegime r net [x]).getD dx,g) ∧
      dotPorts r [2] q (jvpRegime r net ((evalRegime r net [x]).getD dx) dx) =
        dotPorts r [0] g dx) ∧
    ∃ v g, evalRegime r net [x] = some v ∧
      evalRegime r o.rev [v 0, q 2] = some g ∧
      dotPorts r [2] q (jvpRegime r net v dx) = dotPorts r [0] g dx := by
  have call := evalPullback_sound r #[] (squarePlus r) [x]
    ((evalRegime r (squarePlus r) [x]).getD dx) dx q (squarePlus_graded r) rfl
  have pull := toOptic_vjp_sound r #[] (squarePlus r) [x]
    ((evalRegime r (squarePlus r) [x]).getD dx) dx q (squarePlus_graded r) rfl
  intro net o
  have tape : o.residuals = [0] := rfl
  obtain ⟨g, hg, dual⟩ := pull
  rw [show (toOptic #[] (squarePlus (Sig := Sig) r)).residuals = [0] from tape] at hg
  exact ⟨tape,squarePlus_graded r,call,_,g,rfl,hg,dual⟩

end Aurora.Core.OpenHypergraph
end
