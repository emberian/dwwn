module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.FutamuraDrive

/-!
# Dynamic replay of symbolic paths

One step of the reference table pays for each contraction. A transient
path stops *before* the branch or absent instruction at its endpoint.
The caller therefore spends the header cycle once, on the selected edge.
-/

public section
namespace Aurora.Rewrite.Futamura

open Aurora.Lift Aurora.Link Aurora.Rewrite

private def successor (ρ : Nat → UInt64) : SymDriveStep → Option SymMachConfig
  | .transient d => some d
  | .branchEq l r yes no =>
    some (if evalSymExpr u64RingModel ρ l = evalSymExpr u64RingModel ρ r then yes else no)
  | .halted _ | .stuck => none

private theorem oneStep {guest : Nat → Option Rv64hOp} {v w : rv64hSig.Val} {op : Rv64hOp}
    (fetch : guest v.pc = some op)
    (step : (rv64hCodeMachine guest).step v = .next w) :
    ∃ tr, runTracedSteps (rv64hCodeTable guest) 1 v = some (w,tr) := by
  have get : (rv64hCodeMachine guest).fetch v = some op := fetch
  rw [runTracedSteps, get, step]
  exact ⟨_, rfl⟩

private theorem writeGpr (ρ : Nat → UInt64) (c : SymMachConfig) (v : rv64hSig.Val)
    (hv : Represents ρ c v) (rd : Gpr) (e : SymExpr UInt64) (r : Gpr) :
    updateRegs rv64hSig v.regs [(rd.reg, evalSymExpr u64RingModel ρ e)] r.reg =
      evalSymExpr u64RingModel ρ ((c.setReg rd e).getReg r) := by
  have hr := hv.2 r
  cases rd <;> cases r <;> first | rfl | exact hr

private theorem replayStep {guest : Nat → Option Rv64hOp} {c d : SymMachConfig}
    {ρ : Nat → UInt64} {v : rv64hSig.Val}
    (hs : successor ρ (symDriveStep guest c) = some d)
    (hv : Represents ρ c v) (hm : 1 ≤ v.meter) :
    ∃ w tr, runTracedSteps (rv64hCodeTable guest) 1 v = some (w,tr) ∧
      w.meter + 1 = v.meter ∧ Represents ρ d w := by
  unfold symDriveStep at hs
  cases fetch : guest c.pc with
  | none => rw [fetch] at hs; cases hs
  | some op =>
    rw [fetch] at hs
    have get : guest v.pc = some op := hv.1.symm ▸ fetch
    cases op with
    | aluAdd rd a b =>
      let w : rv64hSig.Val := { v with
        pc := (UInt64.ofNat v.pc + 4).toNat
        regs := updateRegs rv64hSig v.regs [(rd.reg, v.regs a.reg + v.regs b.reg)]
        meter := v.meter - 1 }
      have step : (rv64hCodeMachine guest).step v = .next w := by
        change (rv64hRefStep {val := v, code := guest}).mapState Rv64hState.val = _
        unfold rv64hRefStep
        dsimp only
        rw [get]
        dsimp only
        rw [decide_eq_true hm]
        rfl
      obtain ⟨tr, run⟩ := oneStep get step
      cases hs
      refine ⟨w, tr, run, Nat.sub_add_cancel hm, ?_, ?_⟩
      · exact congrArg (fun pc => (UInt64.ofNat pc + 4).toNat) hv.1
      · intro r
        dsimp only [w]
        rw [hv.2 a, hv.2 b]
        exact writeGpr ρ c v hv rd (.add (c.getReg a) (c.getReg b)) r
    | beq a b off =>
      let pc := if evalSymExpr u64RingModel ρ (c.getReg a) =
          evalSymExpr u64RingModel ρ (c.getReg b) then
        (UInt64.ofNat c.pc + UInt64.ofNat off).toNat else (UInt64.ofNat c.pc + 4).toNat
      let w : rv64hSig.Val := { v with pc, meter := v.meter - 1 }
      have step : (rv64hCodeMachine guest).step v = .next w := by
        change (rv64hRefStep {val := v, code := guest}).mapState Rv64hState.val = _
        unfold rv64hRefStep
        dsimp only
        rw [get]
        dsimp only
        rw [decide_eq_true hm]
        simp only [↓reduceIte, hv.1, hv.2 a, hv.2 b, decide_eq_true_eq, UInt64.toNat_inj]
        rfl
      obtain ⟨tr, run⟩ := oneStep get step
      have hd : d = { c with pc } := by
        dsimp only at hs
        dsimp only [pc]
        generalize c.getReg a = l, c.getReg b = r at hs ⊢
        split at hs
        · rename_i same
          have eq := eq_of_beq same
          subst r
          cases hs
          simp
        · split at hs
          · simp only [evalSymExpr]
            split at hs <;> rename_i he <;> cases hs <;> simp [he]
          · simp only [successor, Option.some.injEq] at hs
            rw [← hs]
            split <;> rfl
      rw [hd]
      exact ⟨w, tr, run, Nat.sub_add_cancel hm, rfl, hv.2⟩
    | _ => cases hs

/-- Both operands are evaluated in the pre-branch environment. Equality
follows the taken PC, disequality follows the fall-through PC. -/
theorem replayBranch {guest c l r yes no ρ v}
    (hs : symDriveStep guest c = .branchEq l r yes no)
    (hv : Represents ρ c v) (hm : 1 ≤ v.meter) :
    ∃ w tr, runTracedSteps (rv64hCodeTable guest) 1 v = some (w,tr) ∧
      w.meter + 1 = v.meter ∧
      Represents ρ (if evalSymExpr u64RingModel ρ l = evalSymExpr u64RingModel ρ r
        then yes else no) w :=
  replayStep (by rw [hs]; rfl) hv hm

private theorem visitsIncrease {guest budget c st outcome d stats}
    (hs : driveTransientChain guest budget c st = (outcome,d,stats))
    (ok : outcome ≠ .stuck) : st.visits < stats.visits := by
  induction budget generalizing c st with
  | zero => cases hs; contradiction
  | succ k ih =>
    rw [driveTransientChain] at hs
    cases hstep : symDriveStep guest c with
    | transient mid =>
      rw [hstep] at hs
      exact Nat.lt_trans (Nat.lt_succ_self _) (ih hs)
    | stuck => rw [hstep] at hs; cases hs; contradiction
    | halted | branchEq =>
      rw [hstep] at hs
      cases hs
      exact Nat.lt_succ_self _

/-- A successful transient drive pays for exactly the contracting steps.
The last visit observes a header or missing instruction without consuming
a machine cycle, even when the search budget exceeds available gas. -/
theorem replayChain {guest budget c st outcome d stats ρ v}
    (hs : driveTransientChain guest budget c st = (outcome,d,stats))
    (ok : outcome ≠ .stuck) (hv : Represents ρ c v)
    (hm : stats.visits ≤ v.meter + st.visits + 1) :
    ∃ n w tr, n < budget ∧ n + st.visits + 1 = stats.visits ∧
      runTracedSteps (rv64hCodeTable guest) n v = some (w,tr) ∧
      w.meter + n = v.meter ∧ Represents ρ d w := by
  induction budget generalizing c st v with
  | zero => cases hs; contradiction
  | succ k ih =>
    rw [driveTransientChain] at hs
    cases hstep : symDriveStep guest c with
    | transient mid =>
      rw [hstep] at hs
      have paid : st.visits + 1 < stats.visits := visitsIncrease hs ok
      have edge : successor ρ (symDriveStep guest c) = some mid := by rw [hstep]; rfl
      obtain ⟨u,tr,run,pay,rel⟩ := replayStep edge hv (by omega)
      obtain ⟨n,w,tail,lt,visits,rest,cost,done⟩ := ih hs rel (by
        change stats.visits ≤ u.meter + (st.visits + 1) + 1
        omega)
      change n + (st.visits + 1) + 1 = stats.visits at visits
      exact ⟨1 + n, w, tr ++ tail, by omega, by omega,
        runTracedSteps_append _ _ _ _ _ _ _ _ run rest, by omega, done⟩
    | stuck => rw [hstep] at hs; cases hs; contradiction
    | halted | branchEq =>
      rw [hstep] at hs
      cases hs
      exact ⟨0, v, [], Nat.zero_lt_succ _, by simp, rfl, rfl, hv⟩

/-- A concrete non-equal header leaves the GPRs unchanged and pays one
cycle to reach the first ADD. -/
theorem replay_fallthrough_witness :
    Represents (fun x => if x = 0 then 10 else 4) (guestLoopEntryConfig 7) sampleCyclicInitVal ∧
    runTracedSteps (rv64hCodeTable cyclicCounterAccGuestCode) 1 sampleCyclicInitVal =
      some ({sampleCyclicInitVal with pc := 4, meter := 31}, [IsaStepObs.silent 0]) := by
  exact ⟨⟨rfl, by intro r; cases r <;> rfl⟩, rfl⟩

end Aurora.Rewrite.Futamura
end
