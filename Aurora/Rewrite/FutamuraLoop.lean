module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.FutamuraLower
public import Aurora.Rewrite.FutamuraReplay

/-!
# Checked RV64-H loop specialization

Turchin.Check separates search from certification. Here a successful fold
is replayed at the generalized header before lowering. Each call of the
Core step then corresponds to a traced prefix of the original guest,
including the final comparison and any straight-line exit computations.
-/

public section

namespace Aurora.Rewrite.Futamura

open Aurora.Prelude
open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift
open Aurora.Link
open Aurora.Rewrite
open Aurora.Rewrite.Supercompile

/-! ## 1. Lawful `CommRingModel UInt64` & Multi-Instruction Cyclic Guest Loop in `MachineTable` -/

private theorem u64_of_bv (a b : UInt64) (h : a.toBitVec = b.toBitVec) : a = b :=
  UInt64.eq_of_toBitVec_eq h

/-- Compile only after replaying the two edges under the final header
bindings. Missing variables and unsupported instructions propagate failure. -/
@[expose] def futamura2CompileToTheta {Sig : AlgSig} (guest : Nat → Option Rv64hOp) (δ : UInt64) (fuel : Nat) :
    Option (Term Sig (FutamuraPhi Sig) [] 0 0 (.word 64) .pub) :=
  (checkedProcessTree guest δ).bind (lowerResidualLoopToTheta Sig fuel)

/-- Each transient drive counts its terminal observation. That observation
costs no machine step, cancelling the one step spent on the header. -/
@[expose] def pathCost (guest : Nat → Option Rv64hOp) (δ : UInt64) (d : FoldedResidualLoop)
    (pc : Nat) := (pathFrom guest (header δ d) pc).2.2.visits

/-- A fuel unit permits one test. After the last unequal comparison we
already know that Core exhausts fuel, without charging another guest body. -/
@[expose] def meterBound (guest : Nat → Option Rv64hOp) (δ : UInt64) (d : FoldedResidualLoop) :
    Nat → Nat
  | 0 => 0
  | k+1 => k * pathCost guest δ d d.onNePc + max 1 (pathCost guest δ d d.onEqPc)

/-- The table reaches its code boundary with the returned word, or fuel expires on the last
fall-through. At zero fuel both machines stay at entry. -/
@[expose] def TracedResult (guest : Nat → Option Rv64hOp) (δ : UInt64)
    (d : FoldedResidualLoop) (fuel : Nat) (v : rv64hSig.Val) (st : MachineState)
    (out : Aurora.Prelude.StepOutcome (BitVec 64) MachineState) : Prop :=
  ∃ n w tr, runTracedSteps (rv64hCodeTable guest) n v = some (w,tr) ∧
    ((guest w.pc = none ∧ w.pc = d.exitPc ∧ out = .ok (w.regs .a1).toBitVec st ∧
        ∃ k < fuel, n = k * pathCost guest δ d d.onNePc + pathCost guest δ d d.onEqPc) ∨
     (out = .trapped .outOfFuel st ∧
       match fuel with
       | 0 => n = 0
       | k+1 => n = k * pathCost guest δ d d.onNePc + 1 ∧ w.pc = d.onNePc))

private theorem replayPath {guest c pc ρ v}
    (ok : (pathFrom guest c pc).1 ≠ .stuck)
    (hv : Represents ρ { c with pc } v)
    (hm : (pathFrom guest c pc).2.2.visits ≤ v.meter + 1) :
    ∃ n w tr, n + 1 = (pathFrom guest c pc).2.2.visits ∧
      runTracedSteps (rv64hCodeTable guest) n v = some (w,tr) ∧
      w.meter + n = v.meter ∧ Represents ρ (pathFrom guest c pc).2.1 w := by
  obtain ⟨n,w,tr,_,count,rest⟩ :=
    replayChain (budget := 16) (st := {}) (d := (pathFrom guest c pc).2.1)
      (stats := (pathFrom guest c pc).2.2) rfl ok hv hm
  exact ⟨n,w,tr,count,rest⟩

private theorem residualRun_traced (guest : Nat → Option Rv64hOp) (δ init limit : UInt64)
    (d : FoldedResidualLoop) (checked : checkFold guest δ d = true) (st : MachineState)
    (fuel : Nat) (i a : UInt64) (v : rv64hSig.Val)
    (hv : Represents (loopEnv d init limit i a) (header δ d) v)
    (hm : meterBound guest δ d fuel ≤ v.meter) :
    TracedResult guest δ d fuel v st (residualRun d init limit st fuel i a) := by
  have facts := checked
  simp only [checkFold, decide_eq_true_eq] at facts
  obtain ⟨_,hc,ha,ne,_,_,branch,goodY,exitPc,halted,exitVal,goodN,back⟩ := facts
  induction fuel generalizing i a v with
  | zero => exact ⟨0,v,[],rfl,.inr ⟨rfl,rfl⟩⟩
  | succ k ih =>
    rw [meterBound] at hm
    obtain ⟨u,tr,step,paid,edge⟩ := replayBranch branch hv (by omega)
    rw [residualRun]
    dsimp only
    split
    · rename_i eq
      rw [ite_eq_left eq] at edge
      obtain ⟨n,w,tail,count,run,_,rel⟩ := replayPath goodY edge (by unfold pathCost at hm; omega)
      have result := rel.2 .a1
      simp only [Gpr.reg, SymMachConfig.getReg, exitVal] at result
      have pc := rel.1.trans exitPc
      refine ⟨1+n,w,tr ++ tail,runTracedSteps_append _ _ _ _ _ _ _ _ step run,
        .inl ⟨?_,pc,?_,0,Nat.zero_lt_succ _,?_⟩⟩
      · rw [pc]; exact Option.isNone_iff_eq_none.mp halted
      · rw [result]
      · rw [Nat.zero_mul,Nat.zero_add,Nat.add_comm]; exact count
    · rename_i neq
      rw [ite_eq_right neq] at edge
      cases k with
      | zero =>
        refine ⟨1,u,tr,step,.inr ⟨rfl,?_,edge.1⟩⟩
        rw [Nat.zero_mul]
      | succ k =>
        rw [Nat.succ_mul] at hm
        obtain ⟨n,w,tail,count,run,cost,rel⟩ := replayPath goodN edge (by unfold pathCost at hm; omega)
        rw [back] at rel
        let ρ := loopEnv d init limit i a
        let j := evalSymExpr u64RingModel ρ d.nextCounter
        let b := evalSymExpr u64RingModel ρ d.nextAcc
        have hv' : Represents (loopEnv d init limit j b) (header δ d) w := by
          refine ⟨rel.1, fun r => ?_⟩
          rw [rel.2 r]
          cases r <;> simp [header, guestLoopEntryConfig, SymMachConfig.getReg, evalSymExpr,
            loopEnv, Ne.symm ne, show 1 ≠ d.counterVar by omega, show 1 ≠ d.accVar by omega, j, b, ρ]
        have hm' : meterBound guest δ d (k+1) ≤ w.meter := by
          rw [meterBound]
          unfold pathCost at hm ⊢
          omega
        obtain ⟨m,z,ts,rest,endState⟩ := ih j b w hv' hm'
        have first := runTracedSteps_append _ _ _ _ _ _ _ _ step run
        refine ⟨1+n+m,z,_,runTracedSteps_append _ _ _ _ _ _ _ _ first rest,?_⟩
        rcases endState with done | ⟨timeout,steps,pc⟩
        · obtain ⟨halt,pc,out,l,lt,sz⟩ := done
          refine .inl ⟨halt,pc,out,l+1,Nat.succ_lt_succ lt,?_⟩
          rw [Nat.succ_mul]
          unfold pathCost at sz ⊢
          omega
        · refine .inr ⟨timeout,?_,pc⟩
          rw [Nat.succ_mul]
          unfold pathCost at steps ⊢
          omega

/-- Source-independent compiler theorem for the two-parameter calling
convention. There is no assumption about guest shape or termination. -/
theorem compileToTheta_traced {Sig : AlgSig} {guest δ fuel theta}
    (compiled : futamura2CompileToTheta (Sig := Sig) guest δ fuel = some theta)
    (v : rv64hSig.Val) (st : MachineState) (pc : v.pc = 0)
    (a0 : v.regs .a0 = 0) (a2 : v.regs .a2 = 1) (t0 : v.regs .t0 = δ) :
    ∃ d, checkedProcessTree guest δ = some d ∧
      (meterBound guest δ d fuel ≤ v.meter →
        TracedResult guest δ d fuel v st
          (evalSem (loopPhi Sig (v.regs .a1) (v.regs .t1)) .nil st theta).1) := by
  obtain ⟨d,tree,lower⟩ := Option.bind_eq_some_iff.mp compiled
  refine ⟨d,tree,fun meter => ?_⟩
  have ok : checkFold guest δ d = true := by
    obtain ⟨e,_,h⟩ := Option.bind_eq_some_iff.mp tree
    split at h <;> cases h
    assumption
  have facts := ok
  simp only [checkFold, decide_eq_true_eq] at facts
  obtain ⟨_,hc,ha,ne,initI,initA,_⟩ := facts
  rw [lower_eval Sig lower, initI, initA]
  apply residualRun_traced guest δ _ _ d ok st _ _ _ v _ meter
  refine ⟨pc, fun r => ?_⟩
  cases r <;> simp [header, guestLoopEntryConfig, SymMachConfig.getReg, evalSymExpr,
    Gpr.reg, loopEnv, Ne.symm ne, show 1 ≠ d.counterVar by omega, show 1 ≠ d.accVar by omega,
    a0, a2, t0]

/-- Checked entry point for arbitrary architectural states. The code
itself depends only on the static t0 and fuel, never on dynamic inputs. -/
@[expose] def specializeGuest {Sig : AlgSig} (guest : Nat → Option Rv64hOp)
    (pc : Nat) (regs : Rv64hReg → UInt64) (meter fuel : Nat) :
    Option (Term Sig (FutamuraPhi Sig) [] 0 0 (.word 64) .pub) := do
  let d ← checkedProcessTree guest (regs .t0)
  if pc = 0 ∧ regs .a0 = 0 ∧ regs .a2 = 1 ∧
      meterBound guest (regs .t0) d fuel ≤ meter then
    lowerResidualLoopToTheta Sig fuel d
  else none

theorem futamura2_specialize_any_guest_sound {Sig : AlgSig} (guest : Nat → Option Rv64hOp)
    (v : rv64hSig.Val) (fuel : Nat) (st : MachineState) {theta}
    (ok : specializeGuest (Sig := Sig) guest v.pc v.regs v.meter fuel = some theta) :
    ∃ d, checkedProcessTree guest (v.regs .t0) = some d ∧
      TracedResult guest (v.regs .t0) d fuel v st
        (evalSem (loopPhi Sig (v.regs .a1) (v.regs .t1)) .nil st theta).1 := by
  obtain ⟨d,tree,h⟩ := Option.bind_eq_some_iff.mp ok
  split at h
  · rename_i entry
    have compiled : futamura2CompileToTheta (Sig := Sig) guest (v.regs .t0) fuel = some theta :=
      Option.bind_eq_some_iff.mpr ⟨d,tree,h⟩
    obtain ⟨e,he,run⟩ := compileToTheta_traced compiled v st entry.1 entry.2.1 entry.2.2.1 rfl
    rw [tree] at he
    cases he
    exact ⟨d,tree,run entry.2.2.2⟩
  · contradiction

/-- The descriptor found by the two visits to the global branch. Each pass
executes the branch, the exit, and four instructions reaching the next branch. -/
@[expose] def cyclicDescriptor (δ : UInt64) : FoldedResidualLoop where
  headerPc := 0
  exitPc := 16
  counterVar := 2
  accVar := 3
  initCounter := .const 0
  initAcc := .var 0
  guardLhs := .var 2
  guardRhs := .var 1
  onEqPc := 16
  onNePc := 4
  nextCounter := .add (.var 2) (.const 1)
  nextAcc := .add (.var 3) (.const δ)
  exitResult := .var 3
  stats := ⟨12, 1, 1, 1⟩

/-- Replay the two ALU operations and the unconditional backward branch
separately, so the wrapping target arithmetic is proved once. -/
private theorem driveCyclicBody (c : SymMachConfig) (st : TurchinStats) :
    driveTransientChain cyclicCounterAccGuestCode 16 { c with pc := 4 } st =
      driveTransientChain cyclicCounterAccGuestCode 13
        { c with pc := 0, rA1 := .add c.rA1 c.rT0, rA0 := .add c.rA0 c.rA2 }
        { st with visits := st.visits + 3 } := by
  let c8 := { c with pc := 8, rA1 := .add c.rA1 c.rT0 }
  let c12 := { c8 with pc := 12, rA0 := .add c.rA0 c.rA2 }
  have a : symDriveStep cyclicCounterAccGuestCode { c with pc := 4 } = .transient c8 := rfl
  have b : symDriveStep cyclicCounterAccGuestCode c8 = .transient c12 := rfl
  have j : symDriveStep cyclicCounterAccGuestCode c12 = .transient { c12 with pc := 0 } := by
    have fetch : cyclicCounterAccGuestCode c12.pc = some (.beq .a2 .a2 backBranchMinus12) := rfl
    unfold symDriveStep
    rw [fetch]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact congrArg (fun pc => SymDriveStep.transient { c12 with pc }) backBranchMinus12_wraps_to_zero
  rw [driveTransientChain, a]
  dsimp only
  rw [driveTransientChain, b]
  dsimp only
  rw [driveTransientChain, j]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem turchinProcessTree_cyclic_eq (δ : UInt64) :
    turchinProcessTree cyclicCounterAccGuestCode δ = some (cyclicDescriptor δ) := by
  let entry := guestLoopEntryConfig δ
  let back := { entry with rA0 := .add (.const 0) (.const 1), rA1 := .add (.var 0) (.const δ) }
  let gen := { entry with rA0 := .var 2, rA1 := .var 3 }
  let next := { gen with rA0 := .add (.var 2) (.const 1), rA1 := .add (.var 3) (.const δ) }
  let binds : List (Nat × SymExpr UInt64 × SymExpr UInt64) :=
    [(2, entry.rA0, back.rA0), (3, entry.rA1, back.rA1)]
  let args := [(1, SymExpr.var (R := UInt64) 1), (3, next.rA1), (2, next.rA0)]
  have bad : matchConfig entry back = none := rfl
  have whistle : whistleConfig entry back = true := by
    let shared : TreeTerm :=
      .bin 11 (symExprToTree entry.rA2) (.bin 12 (symExprToTree entry.rT0) (symExprToTree entry.rT1))
    let l := TreeTerm.bin 10 (symExprToTree entry.rA0) (symExprToTree entry.rA1)
    let r := TreeTerm.bin 10 (symExprToTree back.rA0) (symExprToTree back.rA1)
    change (true && homeoEmbed (.bin 100 l shared) (.bin 100 r shared)) = true
    rw [homeoEmbed]
    dsimp only
    rw [homeoEmbed_refl shared]
    rfl
  have msg : msgConfig entry back = some (gen, binds) := by
    have distinct (x y : SymExpr UInt64) :
        [(SymExpr.const (0 : UInt64), x), (.var 0, y)].eraseDups =
          [(.const 0, x), (.var 0, y)] := rfl
    simp [msgConfig, entry, gen, back, binds, guestLoopEntryConfig, SymMachConfig.pack,
      nextFreshVar, msgGeneralize, msgGeneralizeAux, msgDisagreements, msgShape, distinct, List.idxOf_cons, msgNumber]

  have valid : configRank gen < configRank entry := show 2 < 3 by decide
  have good : matchConfig gen next = some args := by
    simp [matchConfig, gen, next, entry, guestLoopEntryConfig, args, matchSymExpr, lookupSymSubst]
  have first : driveTransientChain cyclicCounterAccGuestCode 16 entry {} =
      (.branchEq entry.rA0 entry.rT1 {entry with pc := 16} {entry with pc := 4},
        entry, ⟨1,0,0,0⟩) := rfl
  have exit₁ : driveTransientChain cyclicCounterAccGuestCode 16 {entry with pc := 16} ⟨1,0,0,0⟩ =
      (.halted {entry with pc := 16}, {entry with pc := 16}, ⟨2,0,0,0⟩) := rfl
  have body₁ : driveTransientChain cyclicCounterAccGuestCode 16 {entry with pc := 4} ⟨2,0,0,0⟩ =
      (.branchEq back.rA0 back.rT1 {back with pc := 16} {back with pc := 4},
        back, ⟨6,0,0,0⟩) := by rw [driveCyclicBody]; rfl
  have second : driveTransientChain cyclicCounterAccGuestCode 16 gen ⟨6,1,1,0⟩ =
      (.branchEq gen.rA0 gen.rT1 {gen with pc := 16} {gen with pc := 4},
        gen, ⟨7,1,1,0⟩) := rfl
  have exit₂ : driveTransientChain cyclicCounterAccGuestCode 16 {gen with pc := 16} ⟨7,1,1,0⟩ =
      (.halted {gen with pc := 16}, {gen with pc := 16}, ⟨8,1,1,0⟩) := rfl
  have body₂ : driveTransientChain cyclicCounterAccGuestCode 16 {gen with pc := 4} ⟨8,1,1,0⟩ =
      (.branchEq next.rA0 next.rT1 {next with pc := 16} {next with pc := 4},
        next, ⟨12,1,1,0⟩) := by rw [driveCyclicBody]; rfl
  change turchinDriveHeader cyclicCounterAccGuestCode 16 4 entry SymExpr.var {} = _
  rw [turchinDriveHeader, first]
  simp only [exit₁, body₁, bad, whistle, msg, valid, ↓reduceIte]
  rw [turchinDriveHeader, second]
  simp only [exit₂, body₂, good]
  rfl

/-- **Live `turchin` Whistle + MSG Rollback + Fold Telemetry (`turchinProcessTree_cyclic_telemetry`):**
Verifies that on `cyclicCounterAccGuestCode`, `turchinProcessTree` genuinely fires Kruskal's
`homeoEmbed` whistle (`whistleHits = 1`), generalizes `(a0 = 0, a1 = var 0)` via `msgGeneralizeAux`
rollback (`rollbacks = 1`), and ties the re-driven back-edge via `matchConfig` (`folds = 1`)! -/
theorem turchinProcessTree_cyclic_telemetry (δ : UInt64) :
    ∃ res : FoldedResidualLoop,
      turchinProcessTree cyclicCounterAccGuestCode δ = some res ∧
      res.stats.whistleHits = 1 ∧
      res.stats.rollbacks = 1 ∧
      res.stats.folds = 1 ∧
      res.headerPc = 0 ∧
      res.exitPc = 16 ∧
      res.initCounter = .const 0 ∧
      res.initAcc = .var 0 ∧
      res.guardLhs = .var res.counterVar ∧
      res.guardRhs = .var 1 ∧
      res.nextCounter = .add (.var res.counterVar) (.const 1) ∧
      res.nextAcc = .add (.var res.accVar) (.const δ) ∧
      res.exitResult = .var res.accVar := by
  exact ⟨cyclicDescriptor δ, turchinProcessTree_cyclic_eq δ, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem checkedProcessTree_cyclic (δ : UInt64) :
    checkedProcessTree cyclicCounterAccGuestCode δ = some (cyclicDescriptor δ) := by
  rw [checkedProcessTree, turchinProcessTree_cyclic_eq]
  have ok : checkFold cyclicCounterAccGuestCode δ (cyclicDescriptor δ) = true := by
    let c := header δ (cyclicDescriptor δ)
    have y : pathFrom cyclicCounterAccGuestCode c 16 =
        (.halted {c with pc := 16}, {c with pc := 16}, ⟨1,0,0,0⟩) := rfl
    let b := {c with rA0 := .add c.rA0 c.rA2, rA1 := .add c.rA1 c.rT0}
    have n : pathFrom cyclicCounterAccGuestCode c 4 =
        (.branchEq b.rA0 b.rT1 {b with pc := 16} {b with pc := 4}, b, ⟨4,0,0,0⟩) := by
      unfold pathFrom
      rw [driveCyclicBody]
      rfl
    simp only [checkFold, decide_eq_true_eq]
    refine ⟨rfl, Nat.le_refl 2, show 2 ≤ 3 by decide, show 2 ≠ 3 by decide,rfl,rfl,rfl,?_,rfl,rfl,rfl,?_,?_⟩
    · exact fun h => by rw [show (cyclicDescriptor δ).onEqPc = 16 from rfl, y] at h; cases h
    · exact fun h => by rw [show (cyclicDescriptor δ).onNePc = 4 from rfl, n] at h; cases h
    · rw [show (cyclicDescriptor δ).onNePc = 4 from rfl, n]
      rfl
  simp [ok]

private theorem cyclic_bound (δ : UInt64) (n : Nat) :
    meterBound cyclicCounterAccGuestCode δ (cyclicDescriptor δ) (n+1) = 1 + 4*n := by
  rw [meterBound]
  have body : pathCost cyclicCounterAccGuestCode δ (cyclicDescriptor δ) (cyclicDescriptor δ).onNePc = 4 := by
    unfold pathCost pathFrom
    rw [show (cyclicDescriptor δ).onNePc = 4 from rfl, driveCyclicBody]
    rfl
  rw [body,Nat.mul_comm,Nat.add_comm]
  rfl

private theorem halted_unique {guest : Nat → Option Rv64hOp}
    {v w z : rv64hSig.Val} {n m : Nat} {tr ts}
    (left : runTracedSteps (rv64hCodeTable guest) n v = some (w,tr))
    (right : runTracedSteps (rv64hCodeTable guest) m v = some (z,ts))
    (hw : guest w.pc = none) (hz : guest z.pc = none) : w = z := by
  induction n generalizing m v tr ts with
  | zero =>
    cases left
    cases m with
    | zero => cases right; rfl
    | succ m =>
      rw [runTracedSteps, show (rv64hCodeMachine guest).fetch _ = none from hw] at right
      contradiction
  | succ n ih =>
    cases m with
    | zero =>
      cases right
      rw [runTracedSteps, show (rv64hCodeMachine guest).fetch _ = none from hz] at left
      contradiction
    | succ m =>
      rw [runTracedSteps] at left right
      cases hf : (rv64hCodeMachine guest).fetch v <;> rw [hf] at left right <;> try contradiction
      dsimp only at left right
      cases hs : (rv64hRefStep {val := v, code := guest}).mapState Rv64hState.val <;>
        rw [hs] at left right <;> try contradiction
      dsimp only at left right
      split at left <;> try contradiction
      split at right <;> try contradiction
      cases left
      cases right
      exact ih (by assumption) (by assumption)

/-- Syntactic check verifying a `Syntax.Term` is **100% dispatch-free** (`0` `.readPc`,
`0` `.parCommit` PC jumps, `0` `.memLoad` instruction fetches anywhere in the term or loop body!). -/
@[expose] def isDispatchFreeCoreTerm {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel} :
    Term Sig Φ Δ pIn pOut ty sec → Bool
  | .ret _ _                       => true
  | .letNeed _ _ _ _ body          => isDispatchFreeCoreTerm body
  | .letPhi _ rhs body             => isDispatchFreeCoreTerm rhs && isDispatchFreeCoreTerm body
  | .letPair _ _ _ _ _ _ body      => isDispatchFreeCoreTerm body
  | .shiftCommit _ _ _ _ _ _ body  => isDispatchFreeCoreTerm body
  | .squeezeChallenge _ _ _ body   => isDispatchFreeCoreTerm body
  | .readReg _ _ _ body            => isDispatchFreeCoreTerm body
  | .readPc _ _ _                  => false
  | .memLoad _ _ _ _ _ _ _         => false
  | .memStore _ _ _ _ _ _ body     => isDispatchFreeCoreTerm body
  | .specCapCheck _ _ _ _ body     => isDispatchFreeCoreTerm body
  | .parCommit _ _ _ _ _ _         => false
  | .gammaMux _ _ t e
  | .caseSum _ _ _ _ _ _ t e        => isDispatchFreeCoreTerm t && isDispatchFreeCoreTerm e
  | .thetaLoop _ _ _ step cont     => isDispatchFreeCoreTerm step && isDispatchFreeCoreTerm cont
  | .bridgeCut _ _ _ _ _ _ _ _ b   => isDispatchFreeCoreTerm b
  | .parkCut _ _ _ _ _ _ _ _       => true
  | .fillCut _ _ _ _ _ _ _ _ b     => isDispatchFreeCoreTerm b

/-- Check whether the root of a `Syntax.Term` is `.thetaLoop`. -/
@[expose] def isRootThetaLoop {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel} :
    Term Sig Φ Δ pIn pOut ty sec → Bool
  | .thetaLoop _ _ _ _ _ => true
  | _                    => false

/-- A bare return passes the dispatch check but is never a folded loop. -/
theorem return_is_not_theta {Sig : AlgSig} {Φ Δ ty sec} {p q : Nat}
    (h : p ≤ q) (e : Expr Sig Φ Δ ty sec) :
    isRootThetaLoop (.ret h e) = false ∧ isDispatchFreeCoreTerm (.ret h e) = true :=
  ⟨rfl,rfl⟩

/-- Dispatch is eliminated for every accepted code image, independently of
the choice of word operands, exit calculation, and fuel. -/
theorem futamura2_dispatch_free {Sig : AlgSig} {guest δ fuel t}
    (ok : futamura2CompileToTheta (Sig := Sig) guest δ fuel = some t) :
    isRootThetaLoop t = true ∧ isDispatchFreeCoreTerm t = true := by
  obtain ⟨d,_,lower⟩ := Option.bind_eq_some_iff.mp ok
  simp only [lowerResidualLoopToTheta, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at lower
  obtain ⟨_,_,_,_,step,hs,rfl⟩ := lower
  simp only [lowerResidualStep, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hs
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := hs
  exact ⟨rfl,rfl⟩

theorem futamura2CompileToTheta_isDispatchFree (δ : UInt64) (fuel : Nat) :
    ∃ thetaTerm,
      futamura2CompileToTheta (Sig := stdAlgSig) cyclicCounterAccGuestCode δ fuel = some thetaTerm ∧
      isRootThetaLoop thetaTerm = true ∧
      isDispatchFreeCoreTerm thetaTerm = true := by
  have hit : (futamura2CompileToTheta (Sig := stdAlgSig) cyclicCounterAccGuestCode δ fuel).isSome = true := by
    rw [futamura2CompileToTheta, checkedProcessTree_cyclic]
    rfl
  obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp hit
  exact ⟨t,h,futamura2_dispatch_free h⟩

/-! ## 4. Machine-Checked `TableLoopCert` & `∀ n` `evalSem` Equivalence (`futamura2_interp_loop_collapses_to_theta_sound`) -/

/-- Specification step `acc ↦ acc + δ` for the counter-bounded accumulation loop. -/
@[expose] def counterAccSpecStep (δ : UInt64) (acc : UInt64) : UInt64 :=
  acc + δ

/-- Full traced execution of `cyclicCounterAccGuestCode` on `rv64hCodeTable` for `n` loop trips
(`1 + 4 * n` architectural steps: `n` 4-instruction trips + `1` exit-branch step to `PC = 16`). -/
@[expose] def cyclicGuestFullExec (n : Nat) (v : rv64hSig.Val) :
    Option (rv64hSig.Val × List (IsaStepObs Nat)) :=
  runTracedSteps (rv64hCodeTable cyclicCounterAccGuestCode) (1 + 4 * n) v

/-- Single 4-instruction loop-body cut (`PC = 0 → 4 → 8 → 12 → 0`) on `rv64hCodeTable`. -/
@[expose] def cyclicGuestBodyCut (v : rv64hSig.Val) :
    Option (rv64hSig.Val × List (IsaStepObs Nat)) :=
  runTracedSteps (rv64hCodeTable cyclicCounterAccGuestCode) 4 v

/-- Constant-time public `IsaStepObs` trace emitted by each 4-instruction trip `[0, 4, 8, 12]`. -/
@[expose] def cyclicGuestBodyObs : List (IsaStepObs Nat) :=
  [ { pc := 0,  memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 },
    { pc := 4,  memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 },
    { pc := 8,  memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 },
    { pc := 12, memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 } ]

/-- Public `IsaStepObs` trace emitted by the final `PC = 0 → 16` exit test. -/
@[expose] def cyclicGuestExitObs : List (IsaStepObs Nat) :=
  [ { pc := 0, memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 } ]

private theorem runTableCuts_eq_runTracedSteps_4x :
    (k : Nat) → (v vEnd : rv64hSig.Val) → (tr : List (IsaStepObs Nat)) →
    runTableCuts cyclicGuestBodyCut k v = some (vEnd, tr) →
    runTracedSteps (rv64hCodeTable cyclicCounterAccGuestCode) (4 * k) v = some (vEnd, tr)
  | 0, v, vEnd, tr, h => by
    injection h with hP
    rcases Prod.mk.inj hP with ⟨rfl, rfl⟩
    rfl
  | k + 1, v, vEnd, tr, h => by
    unfold runTableCuts at h
    cases h1 : cyclicGuestBodyCut v with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨v1, tr1⟩
      rw [h1] at h
      dsimp only at h
      cases hRest : runTableCuts cyclicGuestBodyCut k v1 with
      | none => rw [hRest] at h; cases h
      | some p2 =>
        rcases p2 with ⟨v2, tr2⟩
        rw [hRest] at h
        injection h with hP
        rcases Prod.mk.inj hP with ⟨rfl, rfl⟩
        have ih := runTableCuts_eq_runTracedSteps_4x k v1 v2 tr2 hRest
        have hApp := runTracedSteps_append (rv64hCodeTable cyclicCounterAccGuestCode)
          4 (4 * k) v v1 v2 tr1 tr2 h1 ih
        have hArith : 4 + 4 * k = 4 * (k + 1) := by omega
        rwa [hArith] at hApp

/-- Whichever way BEQ branches, it records its own PC and one cycle. -/
private theorem cyclic_beq_obs (v : rv64hSig.Val) (a b : Gpr) (off : Nat) :
    (evalStepRegion (rv64hSem (.beq a b off)) v).2 = IsaStepObs.silent v.pc := by
  rw [evalStepRegion, rv64hSem, evalStepRegionAux]
  dsimp only
  split <;> dsimp only [evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero] <;>
    split <;> rfl

/-- **Synthesized `Aurora.Lift.TableLoopCert` (`cyclicCounterAccLoopCert`):**
Certifies the cyclic 4-instruction RV64-H guest loop across **all** `n = 0` and `n > 0`
(`n < 2 ^ 64`), proving exact functional postcondition `(pc = 16, a0 = n, a1 = iterSpec (· + δ) n m₀)`
and clean constant-time `IsaStepObs` traces! -/
@[expose] def cyclicCounterAccLoopCert (δ : UInt64) :
    TableLoopCert rv64hSig.Val UInt64 Nat
      cyclicGuestFullExec
      cyclicGuestBodyCut
      (counterAccSpecStep δ)
      (fun bound vF specAcc =>
        vF.pc = 16 ∧ vF.regs .a0 = UInt64.ofNat bound ∧ vF.regs .a1 = specAcc) where
  zeroSched  := cyclicGuestExitObs
  entrySched := []
  bodySched  := fun _ => cyclicGuestBodyObs
  exitSched  := cyclicGuestExitObs
  zeroClean  := rfl
  entryClean := rfl
  bodyClean  := fun _ => rfl
  exitClean  := rfl
  LoopRel    := fun bound i v specAcc =>
    bound < 2 ^ 64 ∧
    i ≤ bound ∧
    v.pc = 0 ∧
    v.regs .a0 = UInt64.ofNat i ∧
    v.regs .a1 = specAcc ∧
    v.regs .a2 = 1 ∧
    v.regs .t0 = δ ∧
    v.regs .t1 = UInt64.ofNat bound ∧
    1 + 4 * (bound - i) ≤ v.meter
  zero_cut := by
    intro v₀ m₀ hRel
    rcases hRel with ⟨_, _, hPc, hA0, hA1, _, _, hT1, hMeter⟩
    have hM1 : decide (1 ≤ v₀.meter) = true := decide_eq_true (by omega)
    have hEq0 : decide ((v₀.regs Gpr.a0.reg).toNat = (v₀.regs Gpr.t1.reg).toNat) = true := by
      change decide ((v₀.regs .a0).toNat = (v₀.regs .t1).toNat) = true
      rw [hA0, hT1]; rfl
    let vF : rv64hSig.Val := { v₀ with pc := 16, meter := v₀.meter - 1 }
    have hStep : (rv64hCodeMachine cyclicCounterAccGuestCode).step v₀ = .next vF := by
      change (rv64hRefStep { val := v₀, code := cyclicCounterAccGuestCode }).mapState Rv64hState.val = .next vF
      unfold rv64hRefStep
      dsimp only
      rw [hPc]
      rw [show cyclicCounterAccGuestCode 0 = some (.beq .a0 .t1 16) from rfl]; dsimp only
      rw [hM1, hEq0]
      rfl
    refine ⟨vF, ?_, rfl, hA0, hA1⟩
    unfold cyclicGuestFullExec
    simp only [Nat.mul_zero, Nat.add_zero]
    unfold runTracedSteps
    have hF : (rv64hCodeMachine cyclicCounterAccGuestCode).fetch v₀ = some (.beq .a0 .t1 16) := by
      change cyclicCounterAccGuestCode v₀.pc = _; rw [hPc]; rfl
    rw [hF, hStep]
    dsimp only [rv64hCodeTable, id]
    change some (vF, [(evalStepRegion (rv64hSem (.beq .a0 .t1 16)) v₀).2]) = _
    rw [cyclic_beq_obs, hPc]
    rfl
  pos_entry := by
    intro k v₀ m₀ hRel
    refine ⟨v₀, hRel, ?_⟩
    intro vLoopEnd trLoop hCuts hRelEnd
    rcases hRelEnd with ⟨_, _, hPcE, hA0E, hA1E, _, _, hT1E, hMeterE⟩
    have hTraced4 := runTableCuts_eq_runTracedSteps_4x (k + 1) v₀ vLoopEnd trLoop hCuts
    have hM1 : decide (1 ≤ vLoopEnd.meter) = true := decide_eq_true (by omega)
    have hEqEnd : decide ((vLoopEnd.regs Gpr.a0.reg).toNat = (vLoopEnd.regs Gpr.t1.reg).toNat) = true := by
      change decide ((vLoopEnd.regs .a0).toNat = (vLoopEnd.regs .t1).toNat) = true
      rw [hA0E, hT1E]; exact decide_eq_true rfl
    let vF : rv64hSig.Val := { vLoopEnd with pc := 16, meter := vLoopEnd.meter - 1 }
    have hExitStep :
        runTracedSteps (rv64hCodeTable cyclicCounterAccGuestCode) 1 vLoopEnd =
          some (vF, cyclicGuestExitObs) := by
      have hStep : (rv64hCodeMachine cyclicCounterAccGuestCode).step vLoopEnd = .next vF := by
        change (rv64hRefStep { val := vLoopEnd, code := cyclicCounterAccGuestCode }).mapState Rv64hState.val = .next vF
        unfold rv64hRefStep; dsimp only; rw [hPcE]; rw [show cyclicCounterAccGuestCode 0 = some (.beq .a0 .t1 16) from rfl]; dsimp only
        rw [hM1, hEqEnd]; rfl
      unfold runTracedSteps
      have hF : (rv64hCodeMachine cyclicCounterAccGuestCode).fetch vLoopEnd = some (.beq .a0 .t1 16) := by
        change cyclicCounterAccGuestCode vLoopEnd.pc = _; rw [hPcE]; rfl
      rw [hF, hStep]
      dsimp only [rv64hCodeTable, id]
      change some (vF, [(evalStepRegion (rv64hSem (.beq .a0 .t1 16)) vLoopEnd).2]) = _
      rw [cyclic_beq_obs, hPcE]
      rfl
    have hCombined := runTracedSteps_append (rv64hCodeTable cyclicCounterAccGuestCode)
      (4 * (k + 1)) 1 v₀ vLoopEnd vF trLoop cyclicGuestExitObs hTraced4 hExitStep
    refine ⟨vF, ?_, rfl, hA0E, hA1E⟩
    unfold cyclicGuestFullExec
    rw [List.nil_append, Nat.add_comm 1 (4 * (k + 1))]
    exact hCombined
  pos_body := by
    intro bound i v specAcc hLt hRel
    rcases hRel with ⟨hBnd64, _, hPc, hA0, hA1, hA2, hT0, hT1, hMeter⟩
    have hiLt64 : i < 2 ^ 64 := Nat.lt_trans hLt hBnd64
    have hNe : decide ((v.regs Gpr.a0.reg).toNat = (v.regs Gpr.t1.reg).toNat) = false := by
      change decide ((v.regs .a0).toNat = (v.regs .t1).toNat) = false
      rw [hA0, hT1]
      change decide ((BitVec.ofNat 64 i).toNat = (BitVec.ofNat 64 bound).toNat) = false
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiLt64, Nat.mod_eq_of_lt hBnd64]
      exact decide_eq_false (Nat.ne_of_lt hLt)
    have hM0 : decide (1 ≤ v.meter) = true := decide_eq_true (by omega)
    have hM1 : decide (1 ≤ v.meter - 1) = true := decide_eq_true (by omega)
    have hM2 : decide (1 ≤ v.meter - 1 - 1) = true := decide_eq_true (by omega)
    have hM3 : decide (1 ≤ v.meter - 1 - 1 - 1) = true := decide_eq_true (by omega)
    let v1 : rv64hSig.Val := { v with pc := 4, meter := v.meter - 1 }
    let v2 : rv64hSig.Val :=
      { v1 with
        pc := 8
        regs := updateRegs rv64hSig v1.regs [(.a1, v1.regs .a1 + v1.regs .t0)]
        meter := v1.meter - 1 }
    let v3 : rv64hSig.Val :=
      { v2 with
        pc := 12
        regs := updateRegs rv64hSig v2.regs [(.a0, v2.regs .a0 + v2.regs .a2)]
        meter := v2.meter - 1 }
    let v4 : rv64hSig.Val := { v3 with pc := 0, meter := v3.meter - 1 }
    have hS0 : (rv64hCodeMachine cyclicCounterAccGuestCode).step v = .next v1 := by
      change (rv64hRefStep { val := v, code := cyclicCounterAccGuestCode }).mapState Rv64hState.val = .next v1
      unfold rv64hRefStep; dsimp only; rw [hPc]; rw [show cyclicCounterAccGuestCode 0 = some (.beq .a0 .t1 16) from rfl]; dsimp only
      rw [hM0, hNe]; rfl
    have hS1 : (rv64hCodeMachine cyclicCounterAccGuestCode).step v1 = .next v2 := by
      change (rv64hRefStep { val := v1, code := cyclicCounterAccGuestCode }).mapState Rv64hState.val = .next v2
      unfold rv64hRefStep; dsimp only [v1, cyclicCounterAccGuestCode]; rw [hM1]; rfl
    have hS2 : (rv64hCodeMachine cyclicCounterAccGuestCode).step v2 = .next v3 := by
      change (rv64hRefStep { val := v2, code := cyclicCounterAccGuestCode }).mapState Rv64hState.val = .next v3
      unfold rv64hRefStep; dsimp only [v2, cyclicCounterAccGuestCode]; rw [hM2]; rfl
    have hEqA2 : decide ((v3.regs Gpr.a2.reg).toNat = (v3.regs Gpr.a2.reg).toNat) = true :=
      decide_eq_true rfl
    have hS3 : (rv64hCodeMachine cyclicCounterAccGuestCode).step v3 = .next v4 := by
      change (rv64hRefStep { val := v3, code := cyclicCounterAccGuestCode }).mapState Rv64hState.val = .next v4
      have hf : cyclicCounterAccGuestCode v3.pc = some (.beq .a2 .a2 backBranchMinus12) := rfl
      have hm : decide (1 ≤ v3.meter) = true := hM3
      unfold rv64hRefStep
      dsimp only
      rw [hf]
      dsimp only
      rw [hm, hEqA2]
      simp only [↓reduceIte, IsaStepOutcome.mapState, show v3.pc = 12 from rfl,
        backBranchMinus12_wraps_to_zero]
      rfl
    have hA0_v4 : v4.regs .a0 = UInt64.ofNat (i + 1) := by
      dsimp only [v4, v3, v2, v1, updateRegs, rv64hSig]
      simp only [decide_true, show decide (Rv64hReg.a0 = .a1) = false by rfl,
        show decide (Rv64hReg.a2 = .a1) = false by rfl, Bool.false_eq_true, ↓reduceIte]
      rw [hA0, hA2]
      apply u64_of_bv
      apply BitVec.eq_of_toNat_eq
      change (BitVec.ofNat 64 i + 1#64).toNat = (BitVec.ofNat 64 (i + 1)).toNat
      have hi1Lt64 : i + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hLt) hBnd64
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiLt64,
        show (1 : Nat) % 2 ^ 64 = 1 by decide, Nat.mod_eq_of_lt hi1Lt64]
    have hA1_v4 : v4.regs .a1 = specAcc + δ := by
      dsimp only [v4, v3, v2, v1, updateRegs, rv64hSig]
      simp only [show decide (Rv64hReg.a1 = .a0) = false by rfl, decide_true,
        Bool.false_eq_true, ↓reduceIte]
      rw [hA1, hT0]
    refine ⟨v4, ?_, hBnd64, Nat.succ_le_of_lt hLt, rfl, hA0_v4, hA1_v4, ?_, ?_, ?_, ?_⟩
    · unfold cyclicGuestBodyCut
      unfold runTracedSteps
      have hF0 : (rv64hCodeMachine cyclicCounterAccGuestCode).fetch v = some (.beq .a0 .t1 16) := by
        change cyclicCounterAccGuestCode v.pc = _; rw [hPc]; rfl
      have hF1 : (rv64hCodeMachine cyclicCounterAccGuestCode).fetch v1 = some (.aluAdd .a1 .a1 .t0) := rfl
      have hF2 : (rv64hCodeMachine cyclicCounterAccGuestCode).fetch v2 = some (.aluAdd .a0 .a0 .a2) := rfl
      have hF3 : (rv64hCodeMachine cyclicCounterAccGuestCode).fetch v3 =
          some (.beq .a2 .a2 backBranchMinus12) := rfl
      rw [hF0, hS0]; dsimp only
      unfold runTracedSteps; rw [hF1, hS1]; dsimp only
      unfold runTracedSteps; rw [hF2, hS2]; dsimp only
      unfold runTracedSteps; rw [hF3, hS3]; dsimp only
      unfold runTracedSteps
      dsimp only [rv64hCodeTable, id]
      have hObs0 : (evalStepRegion (rv64hSem (.beq .a0 .t1 16)) v).2 =
          { pc := 0, memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 } := by
        rw [cyclic_beq_obs, hPc]
        rfl
      have hObs1 : (evalStepRegion (rv64hSem (.aluAdd .a1 .a1 .t0)) v1).2 =
          { pc := 4, memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 } := by
        unfold evalStepRegion rv64hSem evalStepRegionAux
        dsimp only [evalCommitStores, Nat.zero_add, Nat.add_zero]
        rw [show decide (1 ≤ v1.meter) = true from hM1]
        rfl
      have hObs2 : (evalStepRegion (rv64hSem (.aluAdd .a0 .a0 .a2)) v2).2 =
          { pc := 8, memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 } := by
        unfold evalStepRegion rv64hSem evalStepRegionAux
        dsimp only [evalCommitStores, Nat.zero_add, Nat.add_zero]
        rw [show decide (1 ≤ v2.meter) = true from hM2]
        rfl
      have hObs3 : (evalStepRegion (rv64hSem (.beq .a2 .a2 backBranchMinus12)) v3).2 =
          { pc := 12, memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 } := by
        exact cyclic_beq_obs v3 .a2 .a2 backBranchMinus12
      rw [hObs0, hObs1, hObs2, hObs3]
      rfl
    · dsimp only [v4, v3, v2, v1, updateRegs, rv64hSig]
      exact hA2
    · dsimp only [v4, v3, v2, v1, updateRegs, rv64hSig]
      exact hT0
    · dsimp only [v4, v3, v2, v1, updateRegs, rv64hSig]
      exact hT1
    · dsimp only [v4, v3, v2, v1]; omega

/-- **Master 2nd-Futamura Loop-to-`θ` Theorem (`futamura2_interp_loop_collapses_to_theta_sound`):**
For **every** increment `δ : UInt64`, initial accumulator `initAcc : UInt64`, trip count `n : Nat`
(`n < 2 ^ 64`), and machine valuation `v₀ : rv64hSig.Val` initialized at `PC = 0` with
`(a0 = 0, a1 = initAcc, a2 = 1, t0 = δ, t1 = n)` and `1 + 4 * n ≤ v₀.meter`:
1. `futamura2CompileToTheta cyclicCounterAccGuestCode δ (n + 1)` terminates via Kruskal's
   `homeoEmbed` whistle + `msgGeneralizeAux` rollback + `matchConfig` folding and emits a single
   **dispatch-free `Aurora.Core.Syntax.Term.thetaLoop`** (`isDispatchFreeCoreTerm = true`,
   `0` PC fetch/decode inside the residual loop body!);
2. Executing the cyclic guest loop on the `rv64hCodeTable` interpreter for `1 + 4 * n` steps
   halts cleanly at `PC = 16` (certified by `cyclicCounterAccLoopCert δ` &
   `Aurora.Lift.table_sydtv_refines_all_n`) with `vF.regs .a1 = iterSpec (· + δ) n initAcc`
   and `AllObsClean tr = true`; AND
3. Evaluating the supercompiled `Syntax.Term.thetaLoop` under `Aurora.Core.Syntax.evalSem`
   returns `.ok (vF.regs .a1).toBitVec st` — agreeing **identically for all `n : Nat`**! -/
theorem futamura2_interp_loop_collapses_to_theta_sound
    (δ initAcc : UInt64) (n : Nat) (hLt64 : n < 2 ^ 64)
    (v₀ : rv64hSig.Val) (st : MachineState)
    (hPc : v₀.pc = 0)
    (hA0 : v₀.regs .a0 = 0)
    (hA1 : v₀.regs .a1 = initAcc)
    (hA2 : v₀.regs .a2 = 1)
    (hT0 : v₀.regs .t0 = δ)
    (hT1 : v₀.regs .t1 = UInt64.ofNat n)
    (hMeter : 1 + 4 * n ≤ v₀.meter) :
    let φ : PhiEnv (FutamuraPhi stdAlgSig) :=
      .cons (ty := .word 64) (sec := .pub) initAcc.toBitVec
        (.cons (ty := .word 64) (sec := .pub) (BitVec.ofNat 64 n) .nil)
    ∃ (thetaTerm : Term stdAlgSig (FutamuraPhi stdAlgSig) [] 0 0 (.word 64) .pub)
      (vF : rv64hSig.Val) (tr : List (IsaStepObs Nat)),
      futamura2CompileToTheta cyclicCounterAccGuestCode δ (n + 1) = some thetaTerm ∧
      isRootThetaLoop thetaTerm = true ∧
      isDispatchFreeCoreTerm thetaTerm = true ∧
      runTracedSteps (rv64hCodeTable cyclicCounterAccGuestCode) (1 + 4 * n) v₀ = some (vF, tr) ∧
      AllObsClean tr = true ∧
      vF.pc = 16 ∧
      vF.regs .a0 = UInt64.ofNat n ∧
      vF.regs .a1 = iterSpec (counterAccSpecStep δ) n initAcc ∧
      (evalSem φ .nil st thetaTerm).1 = .ok (vF.regs .a1).toBitVec st := by
  intro φ
  obtain ⟨thetaTerm, hComp, hRoot, hFree⟩ := futamura2CompileToTheta_isDispatchFree δ (n + 1)
  have hInitRel : (cyclicCounterAccLoopCert δ).LoopRel n 0 v₀ initAcc := by
    refine ⟨hLt64, Nat.zero_le n, hPc, hA0, hA1, hA2, hT0, hT1, ?_⟩
    simpa only [Nat.sub_zero] using hMeter
  obtain ⟨vF, hRun, ⟨hPcF, hA0F, hA1F⟩, hClean⟩ :=
    table_sydtv_refines_all_n (cyclicCounterAccLoopCert δ) n v₀ initAcc hInitRel
  refine ⟨thetaTerm, vF, _, hComp, hRoot, hFree, hRun, hClean, hPcF, hA0F, hA1F, ?_⟩
  obtain ⟨d,hd,replay⟩ := compileToTheta_traced hComp v₀ st hPc hA0 hA2 hT0
  rw [checkedProcessTree_cyclic] at hd
  cases hd
  obtain ⟨k,w,tr,run,done⟩ := replay (by rwa [cyclic_bound])
  rw [hA1,hT1] at done
  rcases done with ⟨halt,_,out,_⟩ | ⟨_,steps,fall⟩
  · have same := halted_unique run hRun halt (by rw [hPcF]; rfl)
    subst w
    exact out
  · have bound := cyclic_bound δ n
    rw [meterBound] at bound
    change n * pathCost cyclicCounterAccGuestCode δ (cyclicDescriptor δ)
      (cyclicDescriptor δ).onNePc + 1 = _ at bound
    rw [steps,bound] at run
    unfold cyclicGuestFullExec at hRun
    rw [hRun] at run
    cases run
    exact absurd (hPcF.symm.trans fall) (by decide : (16 : Nat) ≠ 4)

/-- #15022 changes only the left operand of the header BEQ. -/
@[expose] def accumulatorGuardGuest : Nat → Option Rv64hOp
  | 0 => some (.beq .a1 .t1 16)
  | pc => cyclicCounterAccGuestCode pc

@[expose] def accumulatorGuardEntry : rv64hSig.Val :=
  { sampleCyclicInitVal with regs := fun
      | .a1 | .t0 | .t1 => 1
      | r => sampleCyclicInitVal.regs r }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- The mutant is accepted. Both machines exit on the first test, before
the accumulator can be incremented. No successful compilation returns two. -/
theorem futamura2_guard_lhs_regression_15022 (st : MachineState) :
    let v := accumulatorGuardEntry
    runTracedSteps (rv64hCodeTable accumulatorGuardGuest) 1 v =
      some ({v with pc := 16, meter := 31}, [IsaStepObs.silent 0]) ∧
    ∃ theta, specializeGuest (Sig := stdAlgSig) accumulatorGuardGuest v.pc v.regs v.meter 2 = some theta ∧
      futamura2CompileToTheta accumulatorGuardGuest 1 2 = some theta ∧
      (evalSem (loopPhi stdAlgSig 1 1) .nil st theta).1 = .ok 1#64 st ∧
      (evalSem (loopPhi stdAlgSig 1 1) .nil st theta).1 ≠ .ok 2#64 st := by
  let d := { cyclicDescriptor 1 with guardLhs := SymExpr.var 3 }
  have tree : checkedProcessTree accumulatorGuardGuest 1 = some d := by decide +kernel
  have gas : meterBound accumulatorGuardGuest 1 d 2 ≤ accumulatorGuardEntry.meter := by decide +kernel
  intro v
  let t := (lowerResidualLoopToTheta stdAlgSig 2 d).get (by decide)
  have low : lowerResidualLoopToTheta stdAlgSig 2 d = some t := rfl
  have out : (evalSem (loopPhi stdAlgSig 1 1) .nil st t).1 = .ok 1#64 st := by
    rw [lower_eval stdAlgSig low]
    rfl
  refine ⟨rfl,t,?_,?_,out,?_⟩
  · change specializeGuest (Sig := stdAlgSig) accumulatorGuardGuest v.pc v.regs v.meter 2 = _
    unfold specializeGuest
    apply Option.bind_eq_some_iff.mpr
    refine ⟨d,tree,?_⟩
    split
    · exact low
    · rename_i bad
      exact (bad ⟨rfl,rfl,rfl,gas⟩).elim
  · rw [futamura2CompileToTheta,tree]; exact low
  · rw [out]
    intro h
    injection h with eq
    exact absurd eq (by decide : 1#64 ≠ 2#64)

set_option maxRecDepth 8192 in
/-- An operation with effects outside the modeled GPR bank must never
disappear. A write to t1 also invalidates the proposed invariant. -/
theorem futamura2_rejects_unmodeled_steps :
    let patch := fun op pc => if pc = 4 then some op else cyclicCounterAccGuestCode pc
    checkedProcessTree (patch (.csrrw .a1 .sstatus .a0)) 1 = none ∧
    checkedProcessTree (patch (.aluXor .a1 .a1 .t0)) 1 = none ∧
    checkedProcessTree (patch (.aluAdd .t1 .t1 .t0)) 1 = none := by
  decide +kernel

/-- Closed 0-binder witness exercising `cyclicCounterAccLoopCert.LoopRel`, `whistleConfig`,
`turchinProcessTree`, and `futamura2CompileToTheta`. -/
theorem futamuraLoop_predicates_witnessed :
    TableLoopCert.LoopRel (cyclicCounterAccLoopCert 7) 4 0 sampleCyclicInitVal 10 ∧
    whistleConfig (guestLoopEntryConfig 7) (guestLoopEntryConfig 7) = true ∧
    (futamura2CompileToTheta (Sig := stdAlgSig) cyclicCounterAccGuestCode 7 5).isSome = true := by
  refine ⟨⟨by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩,
    whistleConfig_refl (guestLoopEntryConfig 7), ?_⟩
  rw [futamura2CompileToTheta, checkedProcessTree_cyclic]
  rfl

end Aurora.Rewrite.Futamura

end