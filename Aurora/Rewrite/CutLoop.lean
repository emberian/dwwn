module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.CutSearch
public import Aurora.Rewrite.CutLowering
public import Aurora.Rewrite.GuardedLoop
public import Aurora.Rewrite.FutamuraLoop
public import Aurora.Rewrite.ResidualOptic
public import Aurora.Rewrite.ArenaCuts
import all Aurora.Core.OpenHypergraph.Net

public section

namespace Aurora.Rewrite.CutDp

open Aurora.Prelude
open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Meta.Stage
open Aurora.Proof.MBP
open Aurora.Proof.FoldCore
open Aurora.Choreo
open Aurora.Rewrite
open Aurora.Rewrite.Supercompile
open Aurora.Rewrite.CutAssign

/-- Lower the checked cut directly to Core. The Boolean selector port
carries the same guard as the original source. -/
theorem foldGuardedLoop?_core (S : AlgSig) (r : S.Regime) [DecidableEq (S.Carrier r)]
    (phase : Nat) (body : DriveExpr (S.Carrier r)) (n : Nat) (d : PolDag (S.Carrier r))
    (ok : foldGuardedLoop? (S.ring r) body n = some d)
    (cap width : Nat) (spec : ProofBackendSpec) (mask : List Bool) (peak : Nat)
    (found : (searchMinBackendCostCuts d cap width true spec).summary? = some (mask, peak))
    (env : Nat → S.Carrier r) (condEnv : Nat → Bool) (u : Nat → UInt64)
    (flag : condEnv 0 = (u 0 == 1)) (st : MachineState) :
    let after := applyCutMask d mask
    let term := lowerCutAssign S r phase after ⟨mask, cap⟩
    (outcomeVal (evalSem (Lower.inputs S r (Lower.ports after.nodes) env condEnv)
      .nil st term).1).map (Lower.unpack S r after.outputs) =
        some [iterLoop (sourceStep (S.ring r) u body env) n (env 0)] := by
  dsimp only
  rw [lowerCutAssign_evalSem, (searchMinBackendCostCuts_sound (S.ring r) width found).1,
    foldGuardedLoop?_sound _ _ _ _ ok env condEnv u flag]

/-- Naive 12-committed-cell 4-iteration guarded ALU-mux loop DAG (`3` committed cells × `4` = `12`). -/
@[expose] def aluMuxLoopNaiveDag (δ bad : Int) : PolDag Int where
  nodes := [
    { op := .input 0, pol := .neg },
    { op := .const δ, pol := .neg },
    { op := .const bad, pol := .neg },
    { op := .add 0 1, pol := .pos },    -- 3
    { op := .add 0 2, pol := .pos },    -- 4
    { op := .mux 0 3 4, pol := .pos },  -- 5
    { op := .add 5 1, pol := .pos },    -- 6
    { op := .add 5 2, pol := .pos },    -- 7
    { op := .mux 0 6 7, pol := .pos },  -- 8
    { op := .add 8 1, pol := .pos },    -- 9
    { op := .add 8 2, pol := .pos },    -- 10
    { op := .mux 0 9 10, pol := .pos }, -- 11
    { op := .add 11 1, pol := .pos },   -- 12
    { op := .add 11 2, pol := .pos },   -- 13
    { op := .mux 0 12 13, pol := .pos } -- 14
  ]
  outputs := [14]

/-- The graph before polarization is the one produced by driving the
original body. There is no negative-branch specialization assumption. -/
structure SuperoptLoopResult (R : Type) where
  foldedPreDag   : PolDag R
  cutResult      : CutDpResult R
  deriving DecidableEq

private theorem folded_check (a b : Int) :
    checkCutAssign (foldedDag a b) (foldedDag a b)
      ⟨[false, false, false, false, true], 2⟩ defaultBinPcsSpec = true := by
  unfold checkCutAssign checkCutFeasible
  rw [beq_self_eq_true (erasePol (foldedDag a b))]
  cbv

private theorem folded_summary (a b : Int) :
    (searchMinBackendCostCuts (foldedDag a b) 2 6 true).summary? =
      some ([false, false, false, false, true], 1) := by
  apply searchMinBackendCostCuts_summary
  · cbv
  · decide
  · rfl
  · exact (Bool.and_eq_true_iff.mp (folded_check a b)).1

@[expose] def runSuperoptPipeline (δ bad : Int) : SuperoptLoopResult Int :=
  let folded := (foldGuardedLoop? intRingModel (guardedStep δ bad) 4).get
    (by rw [foldGuardedLoop?_step]; rfl)
  let cutRes := (searchMinBackendCostCuts folded 2 6 true).get (by
    unfold folded
    rw [Option.get_of_eq_some _ (foldGuardedLoop?_step intRingModel δ bad 4), folded_summary]
    rfl)
  ⟨folded, cutRes⟩

/-- Both branch-specific certificates derive from the original source.
The choice of equality or disequality is determined by the supplied
control register, even for non-Boolean words. -/
theorem aluMuxLoop_checkedCycle (δ bad : Int) (ρ : Nat → Int) (u : Nat → UInt64) (n : Nat) :
    let inc := if u 0 == 1 then δ else bad
    let facts := if u 0 == 1 then Restrictions.empty.addEq 0 1 else Restrictions.empty.addNe 0 1
    let g := affineCycle (guardedStep δ bad) facts inc
    checkResidualGraph g = true ∧
      evalResidualLoop intRingModel u g n g.root ρ =
        some (intRingModel.add (ρ 0) (ringNatScale intRingModel n inc)) ∧
      iterLoop (sourceStep intRingModel u g.source ρ) n (ρ 0) =
        intRingModel.add (ρ 0) (ringNatScale intRingModel n inc) := by
  intro inc facts g
  have holds : facts.Holds u := by
    intro c hc
    cases h : (u 0 == 1) with
    | true =>
      simp only [facts, h, ↓reduceIte, Restrictions.addEq, Restrictions.empty,
        List.mem_singleton] at hc
      subst c
      exact beq_iff_eq.mp h
    | false =>
      simp only [facts, h, Bool.false_eq_true, ↓reduceIte, Restrictions.addNe,
        Restrictions.empty, List.mem_singleton] at hc
      subst c
      exact beq_eq_false_iff_ne.mp h
  have ok : checkResidualGraph g = true := by
    unfold g facts inc
    cases (u 0 == 1) with
    | true =>
      change (true && ((true && true && decide
        (DriveExpr.add (.var 0) (.const δ) = DriveExpr.add (.var 0) (.const δ))) && true)) = true
      simp
    | false =>
      change (true && ((true && true && decide
        (DriveExpr.add (.var 0) (.const bad) = DriveExpr.add (.var 0) (.const bad))) && true)) = true
      simp
  obtain ⟨cert, run⟩ := checkResidualGraph_to_loopRelationCert intRingModel
    (guardedStep δ bad) facts inc ok u holds ρ
  exact ⟨ok, (run n).2, cert.inv_eq_close n _ _ (run n).1⟩

/-- The DAG and the guarded driver agree on *both* guard outcomes. -/
theorem aluMuxLoopNaiveDag_source (δ bad : Int) (env : Nat → Int) (condEnv : Nat → Bool)
    (u : Nat → UInt64) (flag : condEnv 0 = (u 0 == 1)) :
    evalPolDag intRingModel env condEnv (aluMuxLoopNaiveDag δ bad) =
      [iterLoop (sourceStep intRingModel u (guardedStep δ bad) env) 4 (env 0)] := by
  let step := fun x => if condEnv 0 then intRingModel.add x δ else intRingModel.add x bad
  have hs : sourceStep intRingModel u (guardedStep δ bad) env = step := by
    funext x
    simp only [sourceStep, guardedStep, evalDriveExpr, guardEq_eq_beq, step, flag]
    cases (u 0 == 1) <;> rfl
  rw [hs]
  simp +decide only [step, evalPolDag, aluMuxLoopNaiveDag, evalDagArray, evalNodeOp, List.map,
    Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.size_push, Array.size_empty,
    Option.getD_some, ↓reduceIte, iterLoop, Nat.reduceAdd]

private theorem pipeline_folded (δ bad : Int) :
    (runSuperoptPipeline δ bad).foldedPreDag =
      foldedDag (ringNatScale intRingModel 4 δ) (ringNatScale intRingModel 4 bad) :=
  Option.get_of_eq_some (by rw [foldGuardedLoop?_step]; rfl) (foldGuardedLoop?_step intRingModel δ bad 4)

private theorem pipeline_result (δ bad : Int) :
    (runSuperoptPipeline δ bad).cutResult =
      ⟨⟨[false, false, false, false, true], 2⟩,
        (runSuperoptPipeline δ bad).foldedPreDag, 1, true, 1⟩ := by
  let r := runSuperoptPipeline δ bad
  have found : (searchMinBackendCostCuts r.foldedPreDag 2).summary? =
      some ([false, false, false, false, true], 1) := by
    rw [pipeline_folded]
    exact folded_summary _ _
  refine (CutSearchResult.get_eq (searchMinBackendCostCuts r.foldedPreDag 2)
    (by rw [found]; rfl) found).trans ?_
  change (⟨_, applyCutMask (runSuperoptPipeline δ bad).foldedPreDag _, _, _, _⟩ : CutDpResult Int) = _
  rw [pipeline_folded]
  rfl

private theorem pipeline_optimized (δ bad : Int) :
    (runSuperoptPipeline δ bad).cutResult.optimizedDag = (runSuperoptPipeline δ bad).foldedPreDag := by
  rw [pipeline_result]

private def control (flags : Nat → Bool) : Nat → UInt64 :=
  fun i => if flags i then 1 else 0

private theorem control_flag (flags : Nat → Bool) :
    flags 0 = (control flags 0 == 1) := by
  unfold control
  cases flags 0 <;> rfl

theorem aluMuxLoopOptDag_eval_eq (δ bad : Int) (env : Nat → Int) (condEnv : Nat → Bool) :
    evalPolDag intRingModel env condEnv (runSuperoptPipeline δ bad).cutResult.optimizedDag =
      [intRingModel.add (env 0) (ringNatScale intRingModel 4 (if condEnv 0 then δ else bad))] := by
  rw [pipeline_optimized, pipeline_folded]
  change [intRingModel.add (env 0) (if condEnv 0 then ringNatScale intRingModel 4 δ
    else ringNatScale intRingModel 4 bad)] = _
  cases condEnv 0 <;> rfl

theorem alu_equiv (δ bad : Int) (env : Nat → Int) (condEnv : Nat → Bool) :
    evalPolDag intRingModel env condEnv (runSuperoptPipeline δ bad).cutResult.optimizedDag =
      evalPolDag intRingModel env condEnv (aluMuxLoopNaiveDag δ bad) := by
  rw [pipeline_optimized, pipeline_folded,
      aluMuxLoopNaiveDag_source δ bad env condEnv _ (control_flag condEnv)]
  exact foldGuardedLoop?_sound _ _ _ _ (foldGuardedLoop?_step intRingModel δ bad 4)
    env condEnv _ (control_flag condEnv)

theorem aluMuxLoopNaiveDag_eval_eq (δ bad : Int) (env : Nat → Int) (condEnv : Nat → Bool) :
    evalPolDag intRingModel env condEnv (aluMuxLoopNaiveDag δ bad) =
      [iterLoop (fun x => intRingModel.add x (if condEnv 0 then δ else bad)) 4 (env 0)] := by
  rw [← alu_equiv, aluMuxLoopOptDag_eval_eq, affAccumLoop_folded_eq]

theorem pipeline_price (δ bad : Int) :
    dagBackendCost defaultBinPcsSpec (runSuperoptPipeline δ bad).cutResult.optimizedDag <
    dagBackendCost defaultBinPcsSpec (aluMuxLoopNaiveDag δ bad) := by
  rw [pipeline_optimized, pipeline_folded]
  cbv

theorem aluMuxLoop_superopt_12_to_1_sound (δ bad : Int) :
    let res := runSuperoptPipeline δ bad
    res.cutResult.usedExactFpt = true ∧
    res.cutResult.maxFrontier = 1 ∧
    (dagCircuitMetrics (aluMuxLoopNaiveDag δ bad)).committedCells = 12 ∧
    (dagCircuitMetrics res.cutResult.optimizedDag).committedCells = 1 ∧
    cutAssignCells res.cutResult.cert = 1 ∧
    checkCutAssign res.foldedPreDag res.cutResult.optimizedDag
      res.cutResult.cert defaultBinPcsSpec = true ∧
    dagBackendCost defaultBinPcsSpec res.cutResult.optimizedDag <
      dagBackendCost defaultBinPcsSpec (aluMuxLoopNaiveDag δ bad) ∧
    ∀ (env : Nat → Int) (condEnv : Nat → Bool),
      evalPolDag intRingModel env condEnv res.cutResult.optimizedDag =
        evalPolDag intRingModel env condEnv (aluMuxLoopNaiveDag δ bad) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, pipeline_price δ bad, alu_equiv δ bad⟩
  · rw [pipeline_result]
  · rw [pipeline_result]
  · rfl
  · rw [pipeline_optimized, pipeline_folded]
    rfl
  · rw [pipeline_result]
    rfl
  · rw [pipeline_result, pipeline_folded]
    exact folded_check _ _

/-- Full witness transport over arbitrary selector valuations. -/
@[expose] def guardedBackendCert (a b : PolDag Int)
    (sem : ∀ (env : Nat → Int) (guard : Nat → Bool),
      evalPolDag intRingModel env guard b = evalPolDag intRingModel env guard a)
    (price : dagBackendCost defaultBinPcsSpec b < dagBackendCost defaultBinPcsSpec a) :
    BackendRewriteCert (polDagRewriteObj intRingModel) defaultBinPcsSpec dagBackendCost a b where
  sem_eq env := (sem env.1 env.2).symm
  pushWit := pushCutWit intRingModel b
  pullWit := pullCutWit intRingModel a
  pushWit_valid := fun _ _ => rfl
  pullWit_valid := fun _ _ => rfl
  rbrDelta := cutRbrDelta defaultBinPcsSpec a b
  degOut := (dagCircuitMetrics b).maxDegree
  backendCostLe := Nat.le_of_lt price

@[expose] def aluMuxLoop_superopt_12_to_1_backendCert (δ bad : Int) :
    BackendRewriteCert (polDagRewriteObj intRingModel) defaultBinPcsSpec dagBackendCost
      (aluMuxLoopNaiveDag δ bad) (runSuperoptPipeline δ bad).cutResult.optimizedDag :=
  guardedBackendCert _ _ (alu_equiv δ bad) (pipeline_price δ bad)

theorem alu_guard_regression :
    let result := (runSuperoptPipeline 7 99).cutResult.optimizedDag
    evalPolDag intRingModel (fun _ => 10) (fun _ => true) result = [38] ∧
    evalPolDag intRingModel (fun _ => 10) (fun _ => false) result = [406] := by
  dsimp only
  rw [aluMuxLoopOptDag_eval_eq, aluMuxLoopOptDag_eval_eq]
  decide


/-! ## One checked process tree, two execution paths -/

open Aurora.Rewrite.Futamura Aurora.Lift

/-- Port convention shared by the pure body and its control wrapper. -/
@[expose] def bodyPorts (d : FoldedResidualLoop) :=
  [d.guardLhs,d.guardRhs,d.nextCounter,d.nextAcc,d.exitResult]

/-- Discover and validate the back edge once. The selected cut mask uses the
same wire indices as the net and supplies its reverse leg via `Plan.optic`. -/
@[expose] def specializeWithCuts {Sig : AlgSig} (guest : Aurora.Link.SailImage) (δ : UInt64)
    (fuel cap width : Nat) (spec : ProofBackendSpec := defaultBinPcsSpec) :
    Option (Term Sig (FutamuraPhi Sig) [] 0 0 (.word 64) .pub × ResidualOptic.Plan) := do
  let d ← checkedProcessTree guest δ
  let term ← lowerResidualLoopToTheta Sig fuel d
  let plan ← ResidualOptic.compile d.counterVar d.accVar (bodyPorts d) cap width spec
  return (term,plan)

set_option backward.match.sparseCases false in
/-- Evaluate a residual body in the wrapping word ring. Equality controls
the branch outside the differentiable straight-line network. -/
@[expose] def runBodyNet (net : Aurora.Core.OpenHypergraph.HNet ArenaCuts.wordSig)
    (init limit : UInt64) (st : MachineState) :
    Nat → UInt64 → UInt64 → Option (Aurora.Core.Syntax.StepOutcome (BitVec 64))
  | 0, _, _ => some (.trapped .outOfFuel st)
  | k + 1, i, a => do
    let v ← Aurora.Core.OpenHypergraph.evalRegime () net [init,limit,i,a]
    let [l,r,i',a',out] := net.outputs.map v | none
    if (l : UInt64) = (r : UInt64) then return .ok (out : UInt64).toBitVec st
    else runBodyNet net init limit st k i' a'

private theorem bodyNet_run {d : FoldedResidualLoop} {cap width : Nat} {spec : ProofBackendSpec}
    {plan : ResidualOptic.Plan} (hc : 2 ≤ d.counterVar) (ha : 2 ≤ d.accVar)
    (ne : d.counterVar ≠ d.accVar)
    (ok : ResidualOptic.Correct d.counterVar d.accVar (bodyPorts d) cap width spec plan)
    (init limit : UInt64) (st : MachineState) (fuel : Nat) (i a : UInt64) :
    runBodyNet plan.net init limit st fuel i a =
      some (residualRun d init limit st fuel i a) := by
  induction fuel generalizing i a with
  | zero => rfl
  | succ k ih =>
    let ρ := loopEnv d init limit i a
    obtain ⟨v,h,outputs,_⟩ := ok.forward ρ
    have slots : ResidualOptic.inputs d.counterVar d.accVar ρ = [init,limit,i,a] := by
      simp [ResidualOptic.inputs, ρ, loopEnv, Ne.symm ne, show 0 ≠ d.counterVar by omega,
        show 1 ≠ d.counterVar by omega, show 0 ≠ d.accVar by omega, show 1 ≠ d.accVar by omega]
    rw [slots] at h
    rw [runBodyNet, residualRun]
    erw [h]
    simp only [bind, Option.bind]
    erw [outputs]
    simp only [bodyPorts,List.map_cons,List.map_nil,ρ,Futamura.u64RingModel]
    split
    · rename_i eq
      erw [ite_eq_left eq]
      rfl
    · rename_i ne'
      erw [ite_eq_right ne']
      exact ih _ _

theorem specializeWithCuts_sound {Sig : AlgSig} {guest : Aurora.Link.SailImage} {δ : UInt64}
    {fuel cap width : Nat} {spec : ProofBackendSpec}
    {term : Term Sig (FutamuraPhi Sig) [] 0 0 (.word 64) .pub} {plan : ResidualOptic.Plan}
    (ok : specializeWithCuts guest δ fuel cap width spec = some (term,plan)) :
    futamura2CompileToTheta guest δ fuel = some term ∧
    (∃ d, checkedProcessTree guest δ = some d ∧
      ResidualOptic.Correct d.counterVar d.accVar (bodyPorts d) cap width spec plan) ∧
    ∀ (init limit : UInt64) (st : MachineState),
      runBodyNet plan.net init limit st fuel 0 init =
        some (evalSem (loopPhi Sig init limit) .nil st term).1 := by
  unfold specializeWithCuts at ok
  obtain ⟨d,checked,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t,lower,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p,compiled,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  have correct := ResidualOptic.compile_sound compiled
  refine ⟨Option.bind_eq_some_iff.mpr ⟨d,checked,lower⟩, ⟨d,checked,correct⟩, ?_⟩
  intro init limit st
  have replay : checkFold guest δ d = true := by
    obtain ⟨d',_,h⟩ := Option.bind_eq_some_iff.mp checked
    split at h
    · cases h; assumption
    · contradiction
  simp only [checkFold,decide_eq_true_eq] at replay
  obtain ⟨_,hc,ha,ne,ci,ai,_⟩ := replay
  rw [lower_eval Sig lower,ci,ai]
  exact bodyNet_run hc ha ne correct init limit st fuel 0 init


/-- A trace of the same guest witnesses the graph execution. No branch
condition or particular number of loop iterations is assumed. -/
theorem specializeWithCuts_traced {Sig : AlgSig} {guest : Aurora.Link.SailImage} {δ : UInt64}
    {fuel cap width : Nat} {spec : ProofBackendSpec}
    {term : Term Sig (FutamuraPhi Sig) [] 0 0 (.word 64) .pub} {plan : ResidualOptic.Plan}
    (ok : specializeWithCuts guest δ fuel cap width spec = some (term,plan))
    (v : Aurora.Mounts.Rv64SailMount.Rv64SailState) (st : MachineState) (pc : v.pc = 0)
    (a0 : v.regs Gpr.a0.reg = 0) (a2 : v.regs Gpr.a2.reg = 1)
    (t0 : v.regs Gpr.t0.reg = δ.toBitVec) :
    ∃ d, checkedProcessTree guest δ = some d ∧
      ResidualOptic.Correct d.counterVar d.accVar (bodyPorts d) cap width spec plan ∧
      (meterBound guest δ d fuel ≤ v.meter → ∃ out,
        runBodyNet plan.net (.ofBitVec (v.regs Gpr.a1.reg)) (.ofBitVec (v.regs Gpr.t1.reg)) st fuel 0
          (.ofBitVec (v.regs Gpr.a1.reg)) = some out ∧
        TracedResult guest δ d fuel v st out) := by
  obtain ⟨compiled,⟨d,tree,correct⟩,net⟩ := specializeWithCuts_sound ok
  obtain ⟨e,he,run⟩ := compileToTheta_traced compiled v st pc a0 a2 t0
  rw [tree] at he
  cases he
  exact ⟨d,tree,correct,fun bound => ⟨_,net _ _ st,run bound⟩⟩

/-- On #15022 the guard and result read the same accumulator but have
different cotangent ports. The checked net exits on its first comparison. -/
theorem accumulatorGuard_cuts :
    ∃ p : ResidualOptic.Plan,
      ResidualOptic.Correct 2 3 (bodyPorts {cyclicDescriptor 1 with guardLhs := .var 3})
        2 6 defaultBinPcsSpec p ∧
      p.net.outputs.Nodup ∧
      ∃ t, specializeWithCuts (Sig := stdAlgSig) accumulatorGuardGuest 1 2 2 6 = some (t,p) ∧
        ∀ st, runBodyNet p.net 1 1 st 2 0 1 = some (.ok 1#64 st) := by
  let d := {cyclicDescriptor 1 with guardLhs := SymExpr.var 3}
  have tree : checkedProcessTree accumulatorGuardGuest 1 = some d := by decide +kernel
  let s : ResidualOptic.Schedule := ⟨
    #[⟨.input 0,.neg⟩, ⟨.input 1,.neg⟩, ⟨.input 2,.neg⟩, ⟨.input 3,.neg⟩,
      ⟨.const 1,.neg⟩, ⟨.add 2 4,.neg⟩, ⟨.const 1,.neg⟩, ⟨.add 3 6,.neg⟩, ⟨.scale 1 3,.neg⟩],
    #[⟨.const () (1 : UInt64),[],[4]⟩, ⟨.add (),[2,4],[5]⟩, ⟨.const () (1 : UInt64),[],[6]⟩,
      ⟨.add (),[3,6],[7]⟩, ⟨.scale () (1 : UInt64),[3],[8]⟩]⟩
  let out := [8,1,5,7,3]
  let dag : PolDag UInt64 := ⟨s.nodes.toList,out⟩
  let mask := [false,true,false,true,false,true,false,true,true]
  have lowered : ResidualOptic.lowerAll 2 3 (bodyPorts d) (ResidualOptic.start 2 3) =
      some (out,s) := by rfl
  have wf : OpenHypergraph.wfGraded (OpenHypergraph.toHg (s.net out)) = true := by
    have reads : OpenHypergraph.demands (s.net out) =
        #[.zero,.lin,.lin,.omega,.lin,.lin,.lin,.lin,.lin] := by cbv
    simp only [OpenHypergraph.wfGraded, OpenHypergraph.ofHg_toHg, OpenHypergraph.checkNet, reads]
    cbv
  -- Exhibit a legal mask. The search supplies its own winner and peak.
  have feasible : checkCutFeasible dag (applyCutMask dag mask) ⟨mask,2⟩ = true := by cbv
  obtain ⟨winner,cert,won⟩ := searchMinBackendCostCuts_complete dag 2 6 true
    defaultBinPcsSpec mask feasible rfl (by cbv)
  have found : (searchMinBackendCostCuts dag 2 6 true defaultBinPcsSpec).summary? =
      some (winner,cert.peak) := by rw [won]; rfl
  let p : ResidualOptic.Plan := ⟨dag,s.net out,winner,cert.peak⟩
  have hp : ResidualOptic.compile 2 3 (bodyPorts d) 2 6 defaultBinPcsSpec = some p := by
    unfold ResidualOptic.compile
    apply Option.bind_eq_some_iff.mpr
    refine ⟨(out,s), lowered, ?_⟩
    dsimp only
    rw [ite_eq_left wf]
    exact Option.bind_eq_some_iff.mpr ⟨(winner,cert.peak),found,rfl⟩
  have correct := ResidualOptic.compile_sound hp
  let t := (lowerResidualLoopToTheta stdAlgSig 2 d).get (by decide)
  have low : lowerResidualLoopToTheta stdAlgSig 2 d = some t := rfl
  have ok : specializeWithCuts (Sig := stdAlgSig) accumulatorGuardGuest 1 2 2 6 = some (t,p) := by
    unfold specializeWithCuts
    exact Option.bind_eq_some_iff.mpr ⟨d,tree,Option.bind_eq_some_iff.mpr
      ⟨t,low,Option.bind_eq_some_iff.mpr ⟨p,hp,rfl⟩⟩⟩
  refine ⟨p,correct,correct.distinct,t,ok,fun st => ?_⟩
  rw [(specializeWithCuts_sound ok).2.2, lower_eval stdAlgSig low]
  rfl

/-! ## The residual body in rule normal form -/

/-- The loop wrapper reads a body only through its outputs, so two bodies
with the same observation run the same loop. -/
theorem runBodyNet_observation {a b : Aurora.Core.OpenHypergraph.HNet ArenaCuts.wordSig}
    (same : SameObservation a b) (init limit : UInt64) (st : MachineState) (fuel : Nat)
    (i acc : UInt64) :
    runBodyNet b init limit st fuel i acc = runBodyNet a init limit st fuel i acc := by
  induction fuel generalizing i acc with
  | zero => rfl
  | succ k ih =>
    have eq := same.result () [init,limit,i,acc] (fun _ => (0 : UInt64))
    simp only [Dpo.result] at eq
    rw [runBodyNet, runBodyNet]
    cases ha : Aurora.Core.OpenHypergraph.evalRegime () a [init,limit,i,acc] with
    | none =>
      cases hb : Aurora.Core.OpenHypergraph.evalRegime () b [init,limit,i,acc] with
      | none => rfl
      | some u => rw [ha, hb] at eq; cases eq
    | some v =>
      cases hb : Aurora.Core.OpenHypergraph.evalRegime () b [init,limit,i,acc] with
      | none => rw [ha, hb] at eq; cases eq
      | some u =>
        rw [ha, hb, Option.map_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at eq
        simp only [bind, Option.bind, eq.1]
        split
        · split
          · rfl
          · exact ih _ _
        · rfl

/-- Rewrite a compiled residual body to a normal form of the single-regime
rules and search the cut mask of the result. -/
@[expose] def rewriteBody (plan : ResidualOptic.Plan) (cap width : Nat)
    (spec : ProofBackendSpec := defaultBinPcsSpec) :
    Option (ArenaCuts.OpticPlan ArenaCuts.wordSig) :=
  ArenaCuts.compileOpticCuts plan.net homogeneousRules homogeneousRules_lightening cap width spec

/-- The rewritten body is reached from the compiled one by the recorded
steps, admits no further step of any offered rule instance, and runs the
same loop from every state. -/
theorem rewriteBody_sound {plan : ResidualOptic.Plan} {cap width : Nat}
    {spec : ProofBackendSpec} {optic : ArenaCuts.OpticPlan ArenaCuts.wordSig}
    (ok : rewriteBody plan cap width spec = some optic) :
    replaySteps plan.net optic.steps = some optic.net ∧
    (∀ rule ∈ homogeneousRules optic.net, ∀ m, applySmcRewrite optic.net rule m = none) ∧
    SameObservation plan.net optic.net ∧
    ∀ (init limit : UInt64) (st : MachineState) (fuel : Nat) (i acc : UInt64),
      runBodyNet optic.net init limit st fuel i acc =
        runBodyNet plan.net init limit st fuel i acc := by
  obtain ⟨replays,normal,_⟩ := ArenaCuts.compileOpticCuts_sound ok
  have same := replaySteps_observation replays
  exact ⟨replays,fun rule mem m => normal rule mem (homogeneousRules_covered _ rule mem) m,same,
    fun init limit st fuel i acc => runBodyNet_observation same init limit st fuel i acc⟩

/-- The loop over the rewritten body computes what the Core term of the
same guest computes, for every initial value, limit and machine state. -/
theorem specializeWithCuts_rewritten {Sig : AlgSig} {guest} {δ : UInt64}
    {fuel cap width : Nat} {spec : ProofBackendSpec}
    {term : Term Sig (FutamuraPhi Sig) [] 0 0 (.word 64) .pub} {plan : ResidualOptic.Plan}
    {optic : ArenaCuts.OpticPlan ArenaCuts.wordSig}
    (ok : specializeWithCuts guest δ fuel cap width spec = some (term,plan))
    (rewritten : rewriteBody plan cap width spec = some optic)
    (init limit : UInt64) (st : MachineState) :
    runBodyNet optic.net init limit st fuel 0 init =
      some (evalSem (loopPhi Sig init limit) .nil st term).1 := by
  rw [(rewriteBody_sound rewritten).2.2.2]
  exact (specializeWithCuts_sound ok).2.2 init limit st

end Aurora.Rewrite.CutDp
end
