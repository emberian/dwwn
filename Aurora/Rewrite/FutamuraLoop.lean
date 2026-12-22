module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.FutamuraLower
public import Aurora.Rewrite.FutamuraReplay

/-!
# Checked RV64 loop specialization

Turchin.Check separates search from certification. Here a successful fold
is replayed at the generalized header before lowering. Each call of the
Core step then corresponds to a traced prefix of the original guest,
including the final comparison and any straight-line exit computations.

The guest is an image of 32-bit instruction words, run by the mounted machine
`rv64SailCodeTable guest`. The descriptor computes on `UInt64`, the machine on
`BitVec 64`; `UInt64.toBitVec` relates them.
-/

public section

namespace Aurora.Rewrite.Futamura

open Aurora.Prelude
open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift
open Aurora.Link
open Aurora.Mounts.Rv64SailMount
open Aurora.Rewrite
open Aurora.Rewrite.Supercompile

/-- Compile only after replaying the two edges under the final header
bindings. Missing variables and unsupported instructions propagate failure. -/
@[expose] def futamura2CompileToTheta {Sig : AlgSig} (guest : SailImage) (δ : UInt64) (fuel : Nat) :
    Option (Term Sig (FutamuraPhi Sig) [] 0 0 (.word 64) .pub) :=
  (checkedProcessTree guest δ).bind (lowerResidualLoopToTheta Sig fuel)

/-- Each transient drive counts its terminal observation. That observation
costs no machine step, cancelling the one step spent on the header. -/
@[expose] def pathCost (guest : SailImage) (δ : UInt64) (d : FoldedResidualLoop)
    (pc : Rv64Word) := (pathFrom guest (header δ d) pc).2.2.visits

/-- A fuel unit permits one test. After the last unequal comparison we
already know that Core exhausts fuel, without charging another guest body. -/
@[expose] def meterBound (guest : SailImage) (δ : UInt64) (d : FoldedResidualLoop) :
    Nat → Nat
  | 0 => 0
  | k+1 => k * pathCost guest δ d d.onNePc + max 1 (pathCost guest δ d d.onEqPc)

/-- The table reaches its code boundary with the returned word, or fuel expires on the last
fall-through. At zero fuel both machines stay at entry. Every step of the run
is DOIT-safe. -/
@[expose] def TracedResult (guest : SailImage) (δ : UInt64)
    (d : FoldedResidualLoop) (fuel : Nat) (v : Rv64SailState) (st : MachineState)
    (out : Aurora.Prelude.StepOutcome (BitVec 64) MachineState) : Prop :=
  ∃ n w tr, runTracedSteps (rv64SailCodeTable guest) n v = some (w,tr) ∧
    AllObsClean tr = true ∧
    ((guest w.pc = none ∧ w.pc = d.exitPc ∧ out = .ok (w.regs Gpr.a1.reg) st ∧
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
      runTracedSteps (rv64SailCodeTable guest) n v = some (w,tr) ∧
      AllObsClean tr = true ∧
      w.meter + n = v.meter ∧ Represents ρ (pathFrom guest c pc).2.1 w := by
  obtain ⟨n,w,tr,_,count,rest⟩ :=
    replayChain (budget := 16) (st := {}) (d := (pathFrom guest c pc).2.1)
      (stats := (pathFrom guest c pc).2.2) rfl ok hv hm
  exact ⟨n,w,tr,count,rest⟩

private theorem residualRun_traced (guest : SailImage) (δ init limit : UInt64)
    (d : FoldedResidualLoop) (checked : checkFold guest δ d = true) (st : MachineState)
    (fuel : Nat) (i a : UInt64) (v : Rv64SailState)
    (hv : Represents (loopEnv d init limit i a) (header δ d) v)
    (hm : meterBound guest δ d fuel ≤ v.meter) :
    TracedResult guest δ d fuel v st (residualRun d init limit st fuel i a) := by
  have facts := checked
  simp only [checkFold, decide_eq_true_eq] at facts
  obtain ⟨_,hc,ha,ne,_,_,branch,goodY,exitPc,halted,exitVal,goodN,back⟩ := facts
  induction fuel generalizing i a v with
  | zero => exact ⟨0,v,[],rfl,rfl,.inr ⟨rfl,rfl⟩⟩
  | succ k ih =>
    rw [meterBound] at hm
    obtain ⟨u,step,paid,edge⟩ := replayBranch branch hv (by omega)
    rw [residualRun]
    dsimp only
    split
    · rename_i eq
      rw [ite_eq_left eq] at edge
      obtain ⟨n,w,tail,count,run,clean,_,rel⟩ := replayPath goodY edge (by unfold pathCost at hm; omega)
      have result := rel.2 .a1
      simp only [Gpr.reg, SymMachConfig.getReg, exitVal] at result
      have pc := rel.1.trans exitPc
      refine ⟨1+n,w,_ :: tail,runTracedSteps_append _ _ _ _ _ _ _ _ step run,clean,
        .inl ⟨?_,pc,?_,0,Nat.zero_lt_succ _,?_⟩⟩
      · rw [pc]; exact Option.isNone_iff_eq_none.mp halted
      · rw [result]
      · rw [Nat.zero_mul,Nat.zero_add,Nat.add_comm]; exact count
    · rename_i neq
      rw [ite_eq_right neq] at edge
      cases k with
      | zero =>
        refine ⟨1,u,_,step,rfl,.inr ⟨rfl,?_,edge.1⟩⟩
        rw [Nat.zero_mul]
      | succ k =>
        rw [Nat.succ_mul] at hm
        obtain ⟨n,w,tail,count,run,clean,cost,rel⟩ := replayPath goodN edge (by unfold pathCost at hm; omega)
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
        obtain ⟨m,z,ts,rest,clean',endState⟩ := ih j b w hv' hm'
        have first := runTracedSteps_append _ _ _ _ _ _ _ _ step run
        refine ⟨1+n+m,z,_,runTracedSteps_append _ _ _ _ _ _ _ _ first rest,
          allObsClean_append_pub _ _ clean clean',?_⟩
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
    (v : Rv64SailState) (st : MachineState) (pc : v.pc = 0)
    (a0 : v.regs Gpr.a0.reg = 0) (a2 : v.regs Gpr.a2.reg = 1)
    (t0 : v.regs Gpr.t0.reg = δ.toBitVec) :
    ∃ d, checkedProcessTree guest δ = some d ∧
      (meterBound guest δ d fuel ≤ v.meter →
        TracedResult guest δ d fuel v st
          (evalSem (loopPhi Sig (.ofBitVec (v.regs Gpr.a1.reg)) (.ofBitVec (v.regs Gpr.t1.reg))) .nil st theta).1) := by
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
    loopEnv, Ne.symm ne, show 1 ≠ d.counterVar by omega, show 1 ≠ d.accVar by omega,
    a0, a2, t0]

/-- Checked entry point for arbitrary architectural states. The code
itself depends only on the static t0 and fuel, never on dynamic inputs. -/
@[expose] def specializeGuest {Sig : AlgSig} (guest : SailImage)
    (pc : Rv64Word) (regs : Rv64SailReg → Rv64Word) (meter fuel : Nat) :
    Option (Term Sig (FutamuraPhi Sig) [] 0 0 (.word 64) .pub) := do
  let d ← checkedProcessTree guest (.ofBitVec (regs Gpr.t0.reg))
  if pc = 0 ∧ regs Gpr.a0.reg = 0 ∧ regs Gpr.a2.reg = 1 ∧
      meterBound guest (.ofBitVec (regs Gpr.t0.reg)) d fuel ≤ meter then
    lowerResidualLoopToTheta Sig fuel d
  else none

theorem futamura2_specialize_any_guest_sound {Sig : AlgSig} (guest : SailImage)
    (v : Rv64SailState) (fuel : Nat) (st : MachineState) {theta}
    (ok : specializeGuest (Sig := Sig) guest v.pc v.regs v.meter fuel = some theta) :
    ∃ d, checkedProcessTree guest (.ofBitVec (v.regs Gpr.t0.reg)) = some d ∧
      TracedResult guest (.ofBitVec (v.regs Gpr.t0.reg)) d fuel v st
        (evalSem (loopPhi Sig (.ofBitVec (v.regs Gpr.a1.reg)) (.ofBitVec (v.regs Gpr.t1.reg))) .nil st theta).1 := by
  obtain ⟨d,tree,h⟩ := Option.bind_eq_some_iff.mp ok
  split at h
  · rename_i entry
    have compiled : futamura2CompileToTheta (Sig := Sig) guest (.ofBitVec (v.regs Gpr.t0.reg)) fuel = some theta :=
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

private theorem drive_add {img : SailImage} {c next : SymMachConfig} {w : UInt32}
    {rd rs1 rs2 : Rv64Gpr} {a b : SymExpr UInt64}
    (al : aligned4 c.pc = true) (hw : img c.pc = some w)
    (hd : decodeRv64Word w = some (.rtype .add rd rs1 rs2))
    (ha : c.read rs1 = some a) (hb : c.read rs2 = some b)
    (hn : c.write rd (.add a b) = some next) :
    symDriveStep img c = .transient { next with pc := c.pc + 4 } := by
  unfold symDriveStep
  simp only [al, ↓reduceIte, hw, hd, ha, hb, hn]

private theorem drive_beq {img : SailImage} {c : SymMachConfig} {w : UInt32}
    {rs1 rs2 : Rv64Gpr} {imm : BitVec 13} {a b : SymExpr UInt64}
    (al : aligned4 c.pc = true) (hw : img c.pc = some w)
    (hd : decodeRv64Word w = some (.branch .beq rs1 rs2 imm))
    (ha : c.read rs1 = some a) (hb : c.read rs2 = some b) :
    symDriveStep img c = driveBeq c a b imm := by
  unfold symDriveStep
  simp only [al, ↓reduceIte, hw, hd, ha, hb]

private theorem drive_halt {img : SailImage} {c : SymMachConfig}
    (al : aligned4 c.pc = true) (hw : img c.pc = none) : symDriveStep img c = .halted c := by
  unfold symDriveStep
  simp only [al, ↓reduceIte, hw]

private theorem al0 : aligned4 0 = true := by decide
private theorem al4 : aligned4 4 = true := by decide
private theorem al8 : aligned4 8 = true := by decide
private theorem al12 : aligned4 12 = true := by decide
private theorem al16 : aligned4 16 = true := by decide
private theorem exitTarget : (0 : Rv64Word) + (16 : BitVec 13).signExtend 64 = 16 := by decide
private theorem backTarget : (12 : Rv64Word) + (0x1ff4 : BitVec 13).signExtend 64 = 0 := by decide

/-- The header of the counter loop splits whenever the counter is not
syntactically the limit variable. -/
private theorem drive_header (c : SymMachConfig) {k : Nat} (hr : c.rT1 = .var k)
    (hl : (c.rA0 == .var k) = false) :
    symDriveStep cyclicCounterAccGuestCode { c with pc := 0 } =
      .branchEq c.rA0 (.var k) { c with pc := 16 } { c with pc := 4 } := by
  refine (drive_beq (img := cyclicCounterAccGuestCode) (c := { c with pc := 0 })
    (w := 0x00650863) (rs1 := 10) (rs2 := 6) (imm := 16) (a := c.rA0) (b := c.rT1)
    al0 rfl (by decide) rfl rfl).trans ?_
  unfold driveBeq
  dsimp only
  rw [hr, hl, exitTarget, al16]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h
    cases h
  · rfl

private theorem drive_exit (c : SymMachConfig) :
    symDriveStep cyclicCounterAccGuestCode { c with pc := 16 } = .halted { c with pc := 16 } :=
  drive_halt al16 rfl

private theorem chain_branch {img c st l r yes no} {fuel : Nat}
    (h : symDriveStep img c = .branchEq l r yes no) :
    driveTransientChain img (fuel + 1) c st =
      (.branchEq l r yes no, c, { st with visits := st.visits + 1 }) := by
  rw [driveTransientChain, h]

private theorem chain_halt {img c d st} {fuel : Nat} (h : symDriveStep img c = .halted d) :
    driveTransientChain img (fuel + 1) c st =
      (.halted d, c, { st with visits := st.visits + 1 }) := by
  rw [driveTransientChain, h]

/-- Replay the two ALU operations and the unconditional backward branch
separately, so the wrapping target arithmetic is proved once. -/
private theorem driveCyclicBody (c : SymMachConfig) (st : TurchinStats) :
    driveTransientChain cyclicCounterAccGuestCode 16 { c with pc := 4 } st =
      driveTransientChain cyclicCounterAccGuestCode 13
        { c with pc := 0, rA1 := .add c.rA1 c.rT0, rA0 := .add c.rA0 c.rA2 }
        { st with visits := st.visits + 3 } := by
  let c8 := { c with pc := 8, rA1 := .add c.rA1 c.rT0 }
  let c12 := { c8 with pc := 12, rA0 := .add c.rA0 c.rA2 }
  have a : symDriveStep cyclicCounterAccGuestCode { c with pc := 4 } = .transient c8 :=
    drive_add (rd := 11) (rs1 := 11) (rs2 := 5) al4 rfl (by decide) rfl rfl rfl
  have b : symDriveStep cyclicCounterAccGuestCode c8 = .transient c12 :=
    drive_add (c := c8) (rd := 10) (rs1 := 10) (rs2 := 12) al8 rfl (by decide) rfl rfl rfl
  have j : symDriveStep cyclicCounterAccGuestCode c12 = .transient { c12 with pc := 0 } := by
    refine (drive_beq (c := c12) (rs1 := 12) (rs2 := 12) (imm := 0x1ff4) (a := c12.rA2)
      (b := c12.rA2) al12 rfl (by decide) rfl rfl).trans ?_
    unfold driveBeq
    dsimp only
    rw [show c12.pc + (0x1ff4 : BitVec 13).signExtend 64 = 0 from backTarget, al0]
    simp only [beq_self_eq_true, ↓reduceIte]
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
        entry, ⟨1,0,0,0⟩) := chain_branch (drive_header entry rfl rfl)
  have exit₁ : driveTransientChain cyclicCounterAccGuestCode 16 {entry with pc := 16} ⟨1,0,0,0⟩ =
      (.halted {entry with pc := 16}, {entry with pc := 16}, ⟨2,0,0,0⟩) := chain_halt (drive_exit entry)
  have body₁ : driveTransientChain cyclicCounterAccGuestCode 16 {entry with pc := 4} ⟨2,0,0,0⟩ =
      (.branchEq back.rA0 back.rT1 {back with pc := 16} {back with pc := 4},
        back, ⟨6,0,0,0⟩) := by
    rw [driveCyclicBody]
    exact chain_branch (drive_header back rfl rfl)
  have second : driveTransientChain cyclicCounterAccGuestCode 16 gen ⟨6,1,1,0⟩ =
      (.branchEq gen.rA0 gen.rT1 {gen with pc := 16} {gen with pc := 4},
        gen, ⟨7,1,1,0⟩) := chain_branch (drive_header gen rfl rfl)
  have exit₂ : driveTransientChain cyclicCounterAccGuestCode 16 {gen with pc := 16} ⟨7,1,1,0⟩ =
      (.halted {gen with pc := 16}, {gen with pc := 16}, ⟨8,1,1,0⟩) := chain_halt (drive_exit gen)
  have body₂ : driveTransientChain cyclicCounterAccGuestCode 16 {gen with pc := 4} ⟨8,1,1,0⟩ =
      (.branchEq next.rA0 next.rT1 {next with pc := 16} {next with pc := 4},
        next, ⟨12,1,1,0⟩) := by
    rw [driveCyclicBody]
    exact chain_branch (drive_header next rfl rfl)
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
        (.halted {c with pc := 16}, {c with pc := 16}, ⟨1,0,0,0⟩) :=
      chain_halt (drive_exit c)
    let b := {c with rA0 := .add c.rA0 c.rA2, rA1 := .add c.rA1 c.rT0}
    have n : pathFrom cyclicCounterAccGuestCode c 4 =
        (.branchEq b.rA0 b.rT1 {b with pc := 16} {b with pc := 4}, b, ⟨4,0,0,0⟩) := by
      rw [pathFrom, driveCyclicBody]
      exact chain_branch (drive_header b rfl rfl)
    simp only [checkFold, decide_eq_true_eq]
    refine ⟨rfl, Nat.le_refl 2, show 2 ≤ 3 by decide, show 2 ≠ 3 by decide, rfl, rfl,
      drive_header c rfl rfl, ?_, congrArg (fun r => r.2.1.pc) y, rfl,
      congrArg (fun r => r.2.1.rA1) y, ?_, ?_⟩
    · exact fun h => by rw [show (cyclicDescriptor δ).onEqPc = 16 from rfl, y] at h; cases h
    · exact fun h => by rw [show (cyclicDescriptor δ).onNePc = 4 from rfl, n] at h; cases h
    · rw [show (cyclicDescriptor δ).onNePc = 4 from rfl, n]
      rfl
  simp [ok]

private theorem cyclic_cost (δ : UInt64) :
    pathCost cyclicCounterAccGuestCode δ (cyclicDescriptor δ) (cyclicDescriptor δ).onNePc = 4 ∧
    pathCost cyclicCounterAccGuestCode δ (cyclicDescriptor δ) (cyclicDescriptor δ).onEqPc = 1 := by
  constructor
  · unfold pathCost pathFrom
    rw [show (cyclicDescriptor δ).onNePc = 4 from rfl, driveCyclicBody]
    exact congrArg (fun r => r.2.2.visits) (chain_branch
      (drive_header { header δ (cyclicDescriptor δ) with
        rA1 := .add (.var 3) (.const δ), rA0 := .add (.var 2) (.const 1) } rfl rfl))
  · exact congrArg (fun r => r.2.2.visits) (chain_halt (drive_exit (header δ (cyclicDescriptor δ))))

private theorem cyclic_bound (δ : UInt64) (n : Nat) :
    meterBound cyclicCounterAccGuestCode δ (cyclicDescriptor δ) (n+1) = 1 + 4*n := by
  rw [meterBound, (cyclic_cost δ).1, (cyclic_cost δ).2, Nat.mul_comm, Nat.add_comm]
  rfl

private theorem fetch_boundary {guest : SailImage} {s : Rv64SailState} (h : guest s.pc = none) :
    (rv64SailCodeMachine guest).fetch s = none := by
  change rv64SailFetch { s with code := guest } = none
  simp only [rv64SailFetch]
  split <;> simp only [h]

private theorem halted_unique {guest : SailImage}
    {v w z : Rv64SailState} {n m : Nat} {tr ts}
    (left : runTracedSteps (rv64SailCodeTable guest) n v = some (w,tr))
    (right : runTracedSteps (rv64SailCodeTable guest) m v = some (z,ts))
    (hw : guest w.pc = none) (hz : guest z.pc = none) : w = z := by
  induction n generalizing m v tr ts with
  | zero =>
    cases left
    cases m with
    | zero => cases right; rfl
    | succ m =>
      rw [runTracedSteps, fetch_boundary hw] at right
      contradiction
  | succ n ih =>
    cases m with
    | zero =>
      cases right
      rw [runTracedSteps, fetch_boundary hz] at left
      contradiction
    | succ m =>
      rw [runTracedSteps] at left right
      cases hf : (rv64SailCodeMachine guest).fetch v <;> rw [hf] at left right <;> try contradiction
      dsimp only at left right
      cases hs : rv64SailRefStep { v with code := guest } <;>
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

/-- Traced execution of `cyclicCounterAccGuestCode` for `n` trips: `n` passes of
four instructions and one exit branch to `PC = 16`. -/
@[expose] def cyclicGuestFullExec (n : Nat) (v : Rv64SailState) :
    Option (Rv64SailState × List (IsaStepObs Rv64Word)) :=
  runTracedSteps (rv64SailCodeTable cyclicCounterAccGuestCode) (1 + 4 * n) v

/-- One loop body, `PC = 0 → 4 → 8 → 12 → 0`. -/
@[expose] def cyclicGuestBodyCut (v : Rv64SailState) :
    Option (Rv64SailState × List (IsaStepObs Rv64Word)) :=
  runTracedSteps (rv64SailCodeTable cyclicCounterAccGuestCode) 4 v

/-- The trace of one body: four silent steps, whatever the data. -/
@[expose] def cyclicGuestBodyObs : List (IsaStepObs Rv64Word) :=
  [.silent 0, .silent 4, .silent 8, .silent 12]

/-- The trace of the final `PC = 0 → 16` exit test. -/
@[expose] def cyclicGuestExitObs : List (IsaStepObs Rv64Word) := [.silent 0]

private theorem runTableCuts_eq_runTracedSteps_4x :
    (k : Nat) → (v vEnd : Rv64SailState) → (tr : List (IsaStepObs Rv64Word)) →
    runTableCuts cyclicGuestBodyCut k v = some (vEnd, tr) →
    runTracedSteps (rv64SailCodeTable cyclicCounterAccGuestCode) (4 * k) v = some (vEnd, tr)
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
        have hApp := runTracedSteps_append (rv64SailCodeTable cyclicCounterAccGuestCode)
          4 (4 * k) v v1 v2 tr1 tr2 h1 ih
        have hArith : 4 + 4 * k = 4 * (k + 1) := by omega
        rwa [hArith] at hApp

/-- The header leaves for `PC = 16` when the counter equals the limit. -/
private theorem cyclic_exit (s : Rv64SailState) (pc : s.pc = 0)
    (eq : s.regs Gpr.a0.reg = s.regs Gpr.t1.reg) (hm : 1 ≤ s.meter) :
    ∃ w, runTracedSteps (rv64SailCodeTable cyclicCounterAccGuestCode) 1 s =
        some (w, cyclicGuestExitObs) ∧
      w.pc = 16 ∧ ∀ g : Gpr, w.regs g.reg = s.regs g.reg := by
  obtain ⟨p, regs, mem, code, meter⟩ := s
  change p = 0 at pc
  subst pc
  refine ⟨_, beq_step (rs1 := 10) (rs2 := 6) (imm := 16) al0 rfl (by decide) hm
    (fun _ => (congrArg aligned4 exitTarget).trans al16),
    ?_, fun g => by cases g <;> rfl⟩
  exact (ite_eq_left (show readGpr (normRegs regs) 10 = readGpr (normRegs regs) 6 from eq)).trans exitTarget

/-- One pass of the body when the counter differs from the limit. -/
private theorem cyclic_body (s : Rv64SailState) (pc : s.pc = 0)
    (ne : s.regs Gpr.a0.reg ≠ s.regs Gpr.t1.reg) (hm : 4 ≤ s.meter) :
    ∃ w, cyclicGuestBodyCut s = some (w, cyclicGuestBodyObs) ∧
      w.pc = 0 ∧ w.meter + 4 = s.meter ∧
      w.regs Gpr.a0.reg = s.regs Gpr.a0.reg + s.regs Gpr.a2.reg ∧
      w.regs Gpr.a1.reg = s.regs Gpr.a1.reg + s.regs Gpr.t0.reg ∧
      w.regs Gpr.a2.reg = s.regs Gpr.a2.reg ∧ w.regs Gpr.t0.reg = s.regs Gpr.t0.reg ∧
      w.regs Gpr.t1.reg = s.regs Gpr.t1.reg := by
  obtain ⟨p, regs, mem, code, meter⟩ := s
  change p = 0 at pc
  subst pc
  change 4 ≤ meter at hm
  have h0 := beq_step (img := cyclicCounterAccGuestCode) (s := ⟨0, regs, mem, code, meter⟩)
    (rs1 := 10) (rs2 := 6) (imm := 16) al0 rfl (by decide) (show 1 ≤ meter by omega)
    (fun _ => (congrArg aligned4 exitTarget).trans al16)
  dsimp only at h0
  rw [ite_eq_right (show ¬ readGpr (normRegs regs) 10 = readGpr (normRegs regs) 6 from ne)] at h0
  have h1 := add_step (img := cyclicCounterAccGuestCode)
    (s := ⟨4, normRegs regs, mem, cyclicCounterAccGuestCode, meter - 1⟩)
    (rd := 11) (rs1 := 11) (rs2 := 5) al4 rfl (by decide) (show 1 ≤ meter - 1 by omega)
  let r2 := writeGpr (normRegs (normRegs regs)) 11
    (readGpr (normRegs (normRegs regs)) 11 + readGpr (normRegs (normRegs regs)) 5)
  have h2 := add_step (img := cyclicCounterAccGuestCode)
    (s := ⟨8, r2, mem, cyclicCounterAccGuestCode, meter - 1 - 1⟩)
    (rd := 10) (rs1 := 10) (rs2 := 12) al8 rfl (by decide) (show 1 ≤ meter - 1 - 1 by omega)
  let r3 := writeGpr (normRegs r2) 10 (readGpr (normRegs r2) 10 + readGpr (normRegs r2) 12)
  have h3 := beq_step (img := cyclicCounterAccGuestCode)
    (s := ⟨12, r3, mem, cyclicCounterAccGuestCode, meter - 1 - 1 - 1⟩)
    (rs1 := 12) (rs2 := 12) (imm := 0x1ff4) al12 rfl (by decide) (show 1 ≤ meter - 1 - 1 - 1 by omega)
    (fun _ => (congrArg aligned4 backTarget).trans al0)
  dsimp only at h3
  rw [ite_eq_left rfl] at h3
  have run := runTracedSteps_append _ _ _ _ _ _ _ _ h0
    (runTracedSteps_append _ _ _ _ _ _ _ _ h1 (runTracedSteps_append _ _ _ _ _ _ _ _ h2 h3))
  exact ⟨_, run, backTarget, show meter - 1 - 1 - 1 - 1 + 4 = meter by omega, rfl, rfl, rfl, rfl, rfl⟩

/-- Loop certificate of the cyclic guest for every trip count below `2 ^ 64`,
including zero: it stops at `PC = 16` with the counter at the bound and the
accumulator advanced `n` times, on a silent trace. -/
@[expose] def cyclicCounterAccLoopCert (δ : UInt64) :
    TableLoopCert Rv64SailState UInt64 Rv64Word
      cyclicGuestFullExec
      cyclicGuestBodyCut
      (counterAccSpecStep δ)
      (fun bound vF specAcc =>
        vF.pc = 16 ∧ vF.regs Gpr.a0.reg = BitVec.ofNat 64 bound ∧
          vF.regs Gpr.a1.reg = specAcc.toBitVec) where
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
    v.regs Gpr.a0.reg = BitVec.ofNat 64 i ∧
    v.regs Gpr.a1.reg = specAcc.toBitVec ∧
    v.regs Gpr.a2.reg = 1 ∧
    v.regs Gpr.t0.reg = δ.toBitVec ∧
    v.regs Gpr.t1.reg = BitVec.ofNat 64 bound ∧
    1 + 4 * (bound - i) ≤ v.meter
  zero_cut := by
    intro v₀ m₀ ⟨_, _, hPc, hA0, hA1, _, _, hT1, hMeter⟩
    obtain ⟨w, run, pc, same⟩ := cyclic_exit v₀ hPc (hA0.trans hT1.symm) (by omega)
    exact ⟨w, run, pc, (same .a0).trans hA0, (same .a1).trans hA1⟩
  pos_entry := by
    intro k v₀ m₀ hRel
    refine ⟨v₀, hRel, ?_⟩
    intro vLoopEnd trLoop hCuts ⟨_, _, hPc, hA0, hA1, _, _, hT1, hMeter⟩
    have body := runTableCuts_eq_runTracedSteps_4x (k + 1) v₀ vLoopEnd trLoop hCuts
    obtain ⟨w, run, pc, same⟩ := cyclic_exit vLoopEnd hPc (hA0.trans hT1.symm) (by omega)
    refine ⟨w, ?_, pc, (same .a0).trans hA0, (same .a1).trans hA1⟩
    unfold cyclicGuestFullExec
    rw [List.nil_append, Nat.add_comm 1 (4 * (k + 1))]
    exact runTracedSteps_append _ _ _ _ _ _ _ _ body run
  pos_body := by
    intro bound i v specAcc hLt ⟨hBnd, _, hPc, hA0, hA1, hA2, hT0, hT1, hMeter⟩
    have ne : v.regs Gpr.a0.reg ≠ v.regs Gpr.t1.reg := by
      rw [hA0, hT1]
      intro same
      have := congrArg BitVec.toNat same
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBnd,
        Nat.mod_eq_of_lt (Nat.lt_trans hLt hBnd)] at this
      omega
    obtain ⟨w, run, pc, cost, a0, a1, a2, t0, t1⟩ := cyclic_body v hPc ne (by omega)
    refine ⟨w, run, hBnd, hLt, pc, ?_, ?_, a2.trans hA2, t0.trans hT0, t1.trans hT1, by omega⟩
    · rw [a0, hA0, hA2]
      exact (BitVec.ofNat_add i 1).symm
    · rw [a1, hA1, hT0]
      rfl

/-- **The interpreter loop specializes to a dispatch-free `θ`.** For every
increment `δ`, initial accumulator, trip count `n < 2 ^ 64` and state of the
mounted machine at `PC = 0` with `(x10, x11, x12, x5, x6) = (0, initAcc, 1, δ, n)`
and `1 + 4 * n` units of meter:

1. the specializer accepts the instruction words of `cyclicCounterAccGuestCode`
   and returns a `thetaLoop` with no program-counter read, commit or load;
2. the mounted machine runs those words for `1 + 4 * n` steps, stops at
   `PC = 16` on a DOIT-safe trace, and x11 holds `n` increments of `initAcc`;
3. `evalSem` of the residual term returns that x11. -/
theorem futamura2_interp_loop_collapses_to_theta_sound
    (δ initAcc : UInt64) (n : Nat) (hLt64 : n < 2 ^ 64)
    (v₀ : Rv64SailState) (st : MachineState)
    (hPc : v₀.pc = 0)
    (hA0 : v₀.regs Gpr.a0.reg = 0)
    (hA1 : v₀.regs Gpr.a1.reg = initAcc.toBitVec)
    (hA2 : v₀.regs Gpr.a2.reg = 1)
    (hT0 : v₀.regs Gpr.t0.reg = δ.toBitVec)
    (hT1 : v₀.regs Gpr.t1.reg = BitVec.ofNat 64 n)
    (hMeter : 1 + 4 * n ≤ v₀.meter) :
    let φ : PhiEnv (FutamuraPhi stdAlgSig) :=
      .cons (ty := .word 64) (sec := .pub) initAcc.toBitVec
        (.cons (ty := .word 64) (sec := .pub) (BitVec.ofNat 64 n) .nil)
    ∃ (thetaTerm : Term stdAlgSig (FutamuraPhi stdAlgSig) [] 0 0 (.word 64) .pub)
      (vF : Rv64SailState) (tr : List (IsaStepObs Rv64Word)),
      futamura2CompileToTheta cyclicCounterAccGuestCode δ (n + 1) = some thetaTerm ∧
      isRootThetaLoop thetaTerm = true ∧
      isDispatchFreeCoreTerm thetaTerm = true ∧
      runTracedSteps (rv64SailCodeTable cyclicCounterAccGuestCode) (1 + 4 * n) v₀ = some (vF, tr) ∧
      AllObsClean tr = true ∧
      vF.pc = 16 ∧
      vF.regs Gpr.a0.reg = BitVec.ofNat 64 n ∧
      vF.regs Gpr.a1.reg = (iterSpec (counterAccSpecStep δ) n initAcc).toBitVec ∧
      (evalSem φ .nil st thetaTerm).1 = .ok (vF.regs Gpr.a1.reg) st := by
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
  obtain ⟨k,w,tr,run,_,done⟩ := replay (by rwa [cyclic_bound])
  rw [hA1,hT1] at done
  rcases done with ⟨halt,_,out,_⟩ | ⟨_,steps,fall⟩
  · have same := halted_unique run hRun halt (by rw [hPcF]; rfl)
    subst w
    exact out
  · have bound := cyclic_bound δ n
    rw [meterBound, (cyclic_cost δ).2] at bound
    change n * pathCost cyclicCounterAccGuestCode δ (cyclicDescriptor δ)
      (cyclicDescriptor δ).onNePc + 1 = _ at bound
    rw [steps,bound] at run
    unfold cyclicGuestFullExec at hRun
    rw [hRun] at run
    cases run
    exact absurd (hPcF.symm.trans fall) (by decide : (16 : Rv64Word) ≠ 4)

/-- #15022 changes only the left operand of the header: `beq x11, x6, +16`. -/
@[expose] def accumulatorGuardGuest : SailImage :=
  fun pc => if pc = 0 then some 0x00658863 else cyclicCounterAccGuestCode pc

@[expose] def accumulatorGuardEntry : Rv64SailState :=
  { sampleCyclicInitVal with regs := fun
      | .gpr 11 | .gpr 5 | .gpr 6 => 1
      | r => sampleCyclicInitVal.regs r }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- The mutant is accepted. Both machines exit on the first test, before
the accumulator can be incremented. No successful compilation returns two. -/
theorem futamura2_guard_lhs_regression_15022 (st : MachineState) :
    let v := accumulatorGuardEntry
    runTracedSteps (rv64SailCodeTable accumulatorGuardGuest) 1 v =
      some ({v with code := accumulatorGuardGuest, regs := normRegs v.regs, pc := 16, meter := 31},
        [IsaStepObs.silent 0]) ∧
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
  refine ⟨?_,t,?_,?_,out,?_⟩
  · exact beq_step (rs1 := 11) (rs2 := 6) (imm := 16) al0 rfl (by decide) (by decide)
      (fun _ => (congrArg aligned4 exitTarget).trans al16)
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
/-- What the driver refuses, each as an instruction word at `PC = 4`: a CSR
write, an operation it does not model, a write to the limit register (which
breaks the invariant), a word that does not decode, and a branch that may be
taken to a target that is not 4-byte aligned, where the machine faults. -/
theorem futamura2_rejects_unmodeled_steps :
    let patch : UInt32 → SailImage := fun w pc =>
      if pc = 4 then some w else cyclicCounterAccGuestCode pc
    (decodeRv64Word 0x100515f3).isSome = true ∧
    checkedProcessTree (patch 0x100515f3) 1 = none ∧
    decodeRv64Word 0x0055c5b3 = some (.rtype .xor 11 11 5) ∧
    checkedProcessTree (patch 0x0055c5b3) 1 = none ∧
    decodeRv64Word 0x00530333 = some (.rtype .add 6 6 5) ∧
    checkedProcessTree (patch 0x00530333) 1 = none ∧
    checkedProcessTree (patch 0) 1 = none ∧
    decodeRv64Word 0x00650963 = some (.branch .beq 10 6 18) ∧
    checkedProcessTree (patch 0x00650963) 1 = none := by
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