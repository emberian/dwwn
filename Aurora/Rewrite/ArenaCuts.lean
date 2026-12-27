module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.ArenaPlan
public import Aurora.Rewrite.HypergraphDrive
public import Aurora.Rewrite.OpticOptimal
public import Aurora.Rewrite.OpticProjection
public import Aurora.Core.OpenHypergraph.ArenaCsr
public import Aurora.Core.OpenHypergraph.Project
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

The decoded graph is rewritten to a normal form of the rule source before
any commitment decision. The plan keeps the steps, which replay through
`applySmcRewrite`. The emitted optic and scalar view share a single,
wire-indexed mask.
-/
open Aurora.Core.OpenHypergraph
variable {Sig : AlgSig}

instance : Subsingleton wordSig.Regime := inferInstanceAs (Subsingleton Unit)

structure OpticPlan (Sig : AlgSig) where
  net : HNet Sig
  steps : List (RewriteStep Sig)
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

/-- Rewrite to a normal form of the rule source, then search the cut mask
of the result. -/
@[expose] def compileOpticCuts (host : HNet Sig) (rules : RuleSource Sig)
    (light : Lightening rules) (cap width : Nat) (spec : ProofBackendSpec) :
    Option (OpticPlan Sig) := do
  let normal := normalize rules light host
  let mask ← searchOpticCutMask normal.1 cap width spec
  let price ← checkOpticCutMask normal.1 cap spec mask
  return ⟨normal.1,normal.2,mask,price⟩

/-- Feasibility and width refer to the normalized schedule, which is the
one the compiler prices and emits. The price bound holds even if the
feasible mask was padded, partial, or committed additional input wires. -/
theorem compileOpticCuts_complete (host : HNet Sig) (rules : RuleSource Sig)
    (light : Lightening rules) {cap width : Nat} {spec : ProofBackendSpec}
    {ps : List (OpticCut.Scheduled Sig)} {mask : CutMask} {price : Nat}
    (scheduled : OpticCut.schedule (normalize rules light host).1 = some ps)
    (nd : (ps.map (fun p => p.1.1)).Nodup)
    (valid : ∀ w ∈ ps.map (fun p => p.1.1), w < (normalize rules light host).1.wires.length)
    (widthOk : OpticCut.WidthBound (normalize rules light host).1 ps width)
    (feasible : checkOpticCutMask (normalize rules light host).1 cap spec mask = some price) :
    ∃ plan, compileOpticCuts host rules light cap width spec = some plan ∧
      plan.net = (normalize rules light host).1 ∧ plan.price ≤ price := by
  obtain ⟨winner,cost,found,checked,low⟩ :=
    searchOpticCutMask_complete scheduled nd valid widthOk feasible
  refine ⟨⟨_, (normalize rules light host).2, winner, cost⟩, ?_, rfl, low⟩
  simp only [compileOpticCuts, found, checked, Bind.bind, Option.bind]
  rfl

/-- The cubic compiles from the initial host with a real nonempty mask
and two compulsory residual slots. -/
theorem compileOpticCuts_cubic :
    let net := OpticCut.cubic (Sig := stdAlgSig) .intRing
    let rules : RuleSource stdAlgSig := fun _ => []
    let light : Lightening rules := fun _ _ h => nomatch h
    compileOpticCuts net rules light 2 1 defaultBinPcsSpec =
      some ⟨net,[],#[false,true,false],40⟩ := by
  intro net rules light
  have norm : normalize rules light net = (net, []) := normalize_none light rfl
  simp only [compileOpticCuts, norm, optic_cubic_required.1, optic_cubic_required.2.2,
    Bind.bind, Option.bind, net]
  rfl

/-- Accept the result of unpackArena, so several rule sources can share
one arena read. Reject both decode failures and invalid CSR segments. -/
@[expose] def compileArenaOptic (decoded : Option (HHg Sig)) (rules : RuleSource Sig)
    (light : Lightening rules) (cap width : Nat) (spec : ProofBackendSpec) :
    Option (OpticPlan Sig) := do
  let g ← decoded
  let net ← ofHg g
  compileOpticCuts net rules light cap width spec

theorem compileArenaOptic_packed {arena start : HomoiconicArena} {root : CamHandle}
    {host : HNet Sig} (valid : start.Valid) (packed : packArena (toHg host) start = some (arena,root))
    (rules : RuleSource Sig) (light : Lightening rules) (cap width : Nat) (spec : ProofBackendSpec) :
    arena.Valid ∧ compileArenaOptic (unpackArena arena root) rules light cap width spec =
      compileOpticCuts host rules light cap width spec := by
  obtain ⟨ok,read⟩ := arena_csr_roundtrip _ _ _ _ valid packed
  exact ⟨ok, by simp [compileArenaOptic,read]⟩

/-- The recorded steps replay from the host to the planned net. At that net
no offered rule with a covered left-hand side has any accepted match. The
planned net is graded, keeps the pads, carries a cheapest feasible mask, and
against the host under any mask it has the same outputs and the same
pairing of its reverse program with every input direction. -/
theorem compileOpticCuts_sound {host : HNet Sig} {rules : RuleSource Sig}
    {light : Lightening rules} {cap width : Nat} {spec : ProofBackendSpec} {p : OpticPlan Sig}
    (ok : compileOpticCuts host rules light cap width spec = some p) :
    replaySteps host p.steps = some p.net ∧
    (∀ rule ∈ rules p.net, Find.covered rule.lhs = true →
      ∀ m, applySmcRewrite p.net rule m = none) ∧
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
  obtain ⟨winner,found,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨price,checked,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  obtain ⟨⟨cost,hit,low⟩,_⟩ := searchOpticCutMask_vjp_and_cost_optimal found
  cases checked.symm.trans hit
  have same := normalize_observation rules light host
  have graded : wfGraded (toHg (normalize rules light host).1) = true := by
    have h := checked
    simp only [checkOpticCutMask] at h
    split at h
    · next hg => exact (Bool.and_eq_true_iff.mp hg).1
    · contradiction
  refine ⟨normalize_replays rules light host, normalize_irreducible rules light host, graded,
    checkOpticCutMask_forward_graded checked, same.pads, checked, low, ?_⟩
  intro mask r x v dx q ev
  obtain ⟨u,g,h,hu,hg,hh,dual⟩ := same.vjp r mask winner x v dx q ev
  obtain ⟨u',hu',equal,_⟩ := same.forward dx ev
  cases hu.symm.trans hu'
  exact ⟨u,g,h,hu,equal,hg,hh,dual⟩

/-- The planned net as a CSR graph for the executable evaluator of one
regime. Absent when an operation has no gate image there. -/
@[expose] def OpticPlan.exec (p : OpticPlan Sig) (r : Sig.Regime) :=
  p.net.toDiffGraph? r

/-- Whatever the CSR evaluator answers on the planned graph is the output
of the host on that input. -/
theorem compileOpticCuts_exec {host : HNet Sig} {rules : RuleSource Sig}
    {light : Lightening rules} {cap width : Nat} {spec : ProofBackendSpec} {p : OpticPlan Sig}
    (ok : compileOpticCuts host rules light cap width spec = some p) {r : Sig.Regime}
    {g : Aurora.Exec.OpenHypergraph.DiffGraph (Sig.Carrier r)} (proj : p.exec r = some g)
    {x : List (Sig.Carrier r)} {y : Array (Sig.Carrier r)}
    (run : Aurora.Exec.OpenHypergraph.evalHg (Sig.ring r) g x.toArray = some y) :
    ∃ v, evalRegime r host x = some v ∧ host.outputs.map v = y.toList := by
  obtain ⟨replays,_,graded,_⟩ := compileOpticCuts_sound ok
  have same := replaySteps_observation replays
  obtain ⟨u,hu,outs⟩ := evalHg_agrees proj graded run
  have eq := same.result r x (fun _ => (Sig.ring r).zero)
  simp only [Dpo.result, hu, Option.map_some] at eq
  cases hv : evalRegime r host x with
  | none => rw [hv] at eq; cases eq
  | some v =>
    rw [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at eq
    exact ⟨v, rfl, eq.1 ▸ outs⟩

end Aurora.Rewrite.ArenaCuts
end
