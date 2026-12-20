module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.ArenaPlan
public import Aurora.Rewrite.HypergraphDpo
public import Aurora.Rewrite.HypergraphElementary
public import Aurora.Rewrite.HypergraphKaratsuba
public import Aurora.Rewrite.OpticOptimal
public import Aurora.Rewrite.OpticProjection
public import Aurora.Core.OpenHypergraph.ArenaCsr
import all Aurora.Core.OpenHypergraph.Net
import all Aurora.Rewrite.OpticCuts

set_option autoImplicit false
set_option backward.match.sparseCases false
public section
namespace Aurora.Rewrite.ArenaCuts
open Aurora.Core.Syntax Aurora.Target.Receiver Aurora.Rewrite.CutAssign
open Aurora.Prelude Aurora.Core.ABT Aurora.Rewrite.CutDp Aurora.Proof.FoldCore
open Aurora.Meta.Stage

/-! ## Graded arena backend

A match is checked on the decoded graph before any commitment decision.
The emitted optic and scalar view share a single, wire-indexed mask.
-/
open Aurora.Core.OpenHypergraph
variable {Sig : AlgSig}

structure OpticPlan (Sig : AlgSig) where
  net : HNet Sig
  mask : CutMask
  price : Nat

@[expose] def OpticPlan.optic (p : OpticPlan Sig) := toOptic p.mask p.net

/-- In the scalar view, indices count instructions instead of wires.
Translate the selected sites by the SSA definition order. -/
@[expose] def OpticPlan.scalar (p : OpticPlan Sig) (r : Sig.Regime) :
    Option (PolDag (Sig.Carrier r)) := do
  let d ← projectOpticDag r p.net
  let ws := p.net.inputs ++ p.net.edges.flatMap HEdge.tgts
  return applyCutMask d (ws.map (fun i => p.mask.getD i false))

theorem OpticPlan.scalar_eval {p : OpticPlan Sig} {r : Sig.Regime}
    {d : PolDag (Sig.Carrier r)} (ok : p.scalar r = some d)
    (x : List (Sig.Carrier r)) (len : x.length = p.net.inputs.length) (g : Nat → Bool) :
    ∃ u, evalRegime r p.optic.fwd x = some u ∧
      evalPolDag (Sig.ring r) (scatter (Sig.ring r) p.net.inputs x) g d = p.net.outputs.map u := by
  unfold scalar at ok
  obtain ⟨before,proj,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  rw [evalPolDag_of_erasePol_eq (Sig.ring r) (erasePol_applyCutMask before _).symm]
  exact projectOpticDag_eval r p.net before proj x len g

@[expose] def compileOpticCuts (host : HNet Sig) (rule : SmcRewriteRule Sig)
    (m : SmcRewriteMatch) (cap width : Nat) (spec : ProofBackendSpec) :
    Option (OpticPlan Sig) := do
  let net ← applySmcRewrite host rule m
  let mask ← searchOpticCutMask net cap width spec
  let price ← checkOpticCutMask net cap spec mask
  return ⟨net,mask,price⟩

/-- Accept the result of unpackArena, so several candidate rules can share
one arena read. Reject both decode failures and invalid CSR segments. -/
@[expose] def compileArenaOptic (decoded : Option (HHg Sig))
    (rule : SmcRewriteRule Sig) (m : SmcRewriteMatch) (cap width : Nat)
    (spec : ProofBackendSpec) : Option (OpticPlan Sig) := do
  let g ← decoded
  let net ← ofHg g
  compileOpticCuts net rule m cap width spec

theorem compileArenaOptic_packed {arena start : HomoiconicArena} {root : CamHandle}
    {host : HNet Sig} (valid : start.Valid) (packed : packArena (toHg host) start = some (arena,root))
    (rule : SmcRewriteRule Sig) (m : SmcRewriteMatch) (cap width : Nat) (spec : ProofBackendSpec) :
    arena.Valid ∧ compileArenaOptic (unpackArena arena root) rule m cap width spec =
      compileOpticCuts host rule m cap width spec := by
  obtain ⟨ok,read⟩ := arena_csr_roundtrip _ _ _ _ valid packed
  exact ⟨ok, by simp [compileArenaOptic,read]⟩

theorem compileOpticCuts_sound {host : HNet Sig} {rule : SmcRewriteRule Sig}
    {m : SmcRewriteMatch} {cap width : Nat} {spec : ProofBackendSpec} {p : OpticPlan Sig}
    (ok : compileOpticCuts host rule m cap width spec = some p) :
    wfGraded (toHg p.net) = true ∧ wfGraded (toHg p.optic.fwd) = true ∧
    p.net.padInputs = host.padInputs ∧
    checkOpticCutMask p.net cap spec p.mask = some p.price ∧
    (∀ other price, checkOpticCutMask p.net cap spec other = some price → p.price ≤ price) ∧
    ∀ (mask : CutMask) (r : Sig.Regime) (x : List (Sig.Carrier r)) (v dx q : RegimeAssign Sig r),
      evalRegime r host x = some v →
      ∃ u g g', evalRegime r p.optic.fwd x = some u ∧ p.net.outputs.map u = host.outputs.map v ∧
        evalRegime r (toOptic mask host).rev
          (((toOptic mask host).residuals.map v) ++ host.outputs.map q) = some g ∧
        evalRegime r p.optic.rev
          ((p.optic.residuals.map u) ++ p.net.outputs.map q) = some g' ∧
        dotPorts r host.inputs g dx = dotPorts r host.inputs g' dx := by
  unfold compileOpticCuts at ok
  obtain ⟨net,applied,ok⟩ := Option.bind_eq_some_iff.mp ok
  have wf := (Dpo.replay_result applied).2.2.2.2.2.1
  obtain ⟨winner,found,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨price,checked,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  obtain ⟨⟨cost,hit,low⟩,_⟩ := searchOpticCutMask_vjp_and_cost_optimal found
  cases checked.symm.trans hit
  obtain ⟨grade,_,_,pads,_,_,run⟩ := applySmcRewrite_sound wf applied
  refine ⟨grade,checkOpticCutMask_forward_graded checked,pads,checked,low,?_⟩
  intro mask r x v dx q ev
  obtain ⟨u,g,h,hu,hg,hh,dual⟩ :=
    applySmcRewrite_optic_vjp_sound wf applied r mask winner x v dx q ev
  obtain ⟨u',hu',equal,_⟩ := run r x v dx ev
  cases hu.symm.trans hu'
  exact ⟨u,g,h,hu,equal,hg,hh,dual⟩

/-- For a recognized convolution, use only the rule for its arity. -/
@[expose] def compileArenaConvolution (decoded : Option (HHg Sig))
    (r : Sig.Regime) (limbs : Nat) (m : SmcRewriteMatch) (cap width : Nat)
    (spec : ProofBackendSpec) : Option (OpticPlan Sig) :=
  match limbs with
  | 2 => compileArenaOptic decoded (karatsuba2Rule r) m cap width spec
  | 3 => compileArenaOptic decoded (karatsuba3Rule r) m cap width spec
  | _ => none

/-- Nonidentity wire embedding, a prefix, an independent edge in the
middle and a consuming suffix. No cut is needed after fusion. -/
@[expose] def scaleWindow : HNet wordSig :=
  ⟨List.replicate 7 ⟨.alg (), .omega, .pub⟩,
    [⟨.neg (),[0],[3]⟩, ⟨.scale () (3 : UInt64),[3],[4]⟩, ⟨.neg (),[1],[2]⟩,
     ⟨.scale () (5 : UInt64),[4],[5]⟩, ⟨.add (),[5,2],[6]⟩], [0,1], [], [6]⟩

set_option maxHeartbeats 1000000 in
theorem fuse_inside_arena_schedule :
    (compileOpticCuts scaleWindow (scaleFusionRule () (5 : UInt64) (3 : UInt64)) ⟨[3,4,5],[1,3]⟩
      1 2 defaultBinPcsSpec).map (fun p => (p.net.edges.length, p.optic.residuals)) =
        some (4,[]) := by
  cbv

end Aurora.Rewrite.ArenaCuts
end
