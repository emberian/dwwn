module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.FutamuraDrive

/-!
# Dynamic replay of symbolic paths on the mounted RV64 machine

One step of the byte-decoded reference machine pays for each contraction of
the symbolic drive. A transient path stops *before* the branch or absent
instruction at its endpoint. The caller therefore spends the header cycle
once, on the selected edge.

The machine is `rv64SailCodeTable guest`: fetch reads the instruction word
of the image at an aligned program counter and decodes it, and the step is
the mount's `rv64SailRefStep`.
-/

public section
namespace Aurora.Rewrite.Futamura

open Aurora.Lift Aurora.Link Aurora.Rewrite Aurora.Mounts.Rv64SailMount

/-! ## One decoded `ADD` or `BEQ` on the image machine -/

/-- A word of the image that decodes, at an aligned PC, is what the machine fetches. -/
theorem fetch_decoded {img : SailImage} {s : Rv64SailState} {w : UInt32} {op : Rv64SailInstr}
    (al : aligned4 s.pc = true) (hw : img s.pc = some w) (hd : decodeRv64Word w = some op) :
    (rv64SailCodeMachine img).fetch s = some op := by
  change rv64SailFetch { s with code := img } = _
  simp only [rv64SailFetch, al, ↓reduceIte, hw, hd]

private theorem gprTerm_doit (r : Rv64Gpr) : termDoitSafe (gprTerm r) = true := by
  unfold gprTerm
  split <;> rfl

/-- An `ADD` leaks nothing but its own program counter, whatever its operands. -/
theorem add_obs (v : rv64SailSig.Val) (rd rs1 rs2 : Rv64Gpr) :
    (evalStepRegion (rv64SailSem (.rtype .add rd rs1 rs2)) v).2 = IsaStepObs.silent v.pc := by
  have h1 := gprTerm_doit rs1
  have h2 := gprTerm_doit rs2
  rw [rv64SailSem]
  unfold gprWriteList evalStepRegion
  split <;>
    simp only [evalStepRegionAux, evalCommitStores, List.all_cons, List.all_nil, termDoitSafe,
      h1, h2, Nat.zero_add, Nat.add_zero, Bool.and_true, Bool.true_and] <;>
    split <;> rfl

/-- A `BEQ` leaks nothing but its own program counter on either edge,
including the edge that faults on a misaligned target. -/
theorem beq_obs (v : rv64SailSig.Val) (rs1 rs2 : Rv64Gpr) (imm : BitVec 13) :
    (evalStepRegion (rv64SailSem (.branch .beq rs1 rs2 imm)) v).2 = IsaStepObs.silent v.pc := by
  have h1 := gprTerm_doit rs1
  have h2 := gprTerm_doit rs2
  rw [rv64SailSem]
  unfold evalStepRegion
  simp only [evalStepRegionAux, evalCommitStores, predDoitSafe, termDoitSafe, List.all_nil,
    h1, h2, Nat.zero_add, Nat.add_zero, Bool.and_true]
  repeat' split
  all_goals rfl

/-- One `ADD` on the image machine: the destination receives the sum of the
two operand reads, x0 stays zero, and the trace is the silent observation. -/
theorem add_step {img : SailImage} {s : Rv64SailState} {w : UInt32} {rd rs1 rs2 : Rv64Gpr}
    (al : aligned4 s.pc = true) (hw : img s.pc = some w)
    (hd : decodeRv64Word w = some (.rtype .add rd rs1 rs2)) (hm : 1 ≤ s.meter) :
    runTracedSteps (rv64SailCodeTable img) 1 s =
      some ({ s with
              code := img, pc := s.pc + 4, meter := s.meter - 1
              regs := writeGpr (normRegs s.regs) rd
                (readGpr (normRegs s.regs) rs1 + readGpr (normRegs s.regs) rs2) },
            [IsaStepObs.silent s.pc]) := by
  have hf := fetch_decoded al hw hd
  have hstep : (rv64SailCodeMachine img).step s =
      .next { s with
              code := img, pc := s.pc + 4, meter := s.meter - 1
              regs := writeGpr (normRegs s.regs) rd
                (readGpr (normRegs s.regs) rs1 + readGpr (normRegs s.regs) rs2) } := by
    change rv64SailRefStep { s with code := img } = _
    unfold rv64SailRefStep
    rw [show rv64SailFetch { s with code := img } = some (.rtype .add rd rs1 rs2) from hf]
    dsimp only [rv64SailRefExec]
    rw [decide_eq_true hm]
    rfl
  rw [runTracedSteps, hf, hstep]
  change some (_, [(evalStepRegion (rv64SailSem (.rtype .add rd rs1 rs2)) (rv64SailEnc s)).2]) = _
  rw [add_obs]
  rfl

/-- One `BEQ` on the image machine. The hypothesis `tgt` is the machine's own
side condition: a taken branch to a target that is not 4-byte aligned faults. -/
theorem beq_step {img : SailImage} {s : Rv64SailState} {w : UInt32} {rs1 rs2 : Rv64Gpr}
    {imm : BitVec 13}
    (al : aligned4 s.pc = true) (hw : img s.pc = some w)
    (hd : decodeRv64Word w = some (.branch .beq rs1 rs2 imm)) (hm : 1 ≤ s.meter)
    (tgt : readGpr (normRegs s.regs) rs1 = readGpr (normRegs s.regs) rs2 →
      aligned4 (s.pc + imm.signExtend 64) = true) :
    runTracedSteps (rv64SailCodeTable img) 1 s =
      some ({ s with
              code := img, regs := normRegs s.regs, meter := s.meter - 1
              pc := if readGpr (normRegs s.regs) rs1 = readGpr (normRegs s.regs) rs2
                then s.pc + imm.signExtend 64 else s.pc + 4 },
            [IsaStepObs.silent s.pc]) := by
  have hf := fetch_decoded al hw hd
  have hstep : (rv64SailCodeMachine img).step s =
      .next { s with
              code := img, regs := normRegs s.regs, meter := s.meter - 1
              pc := if readGpr (normRegs s.regs) rs1 = readGpr (normRegs s.regs) rs2
                then s.pc + imm.signExtend 64 else s.pc + 4 } := by
    change rv64SailRefStep { s with code := img } = _
    unfold rv64SailRefStep
    rw [show rv64SailFetch { s with code := img } = some (.branch .beq rs1 rs2 imm) from hf]
    dsimp only [rv64SailRefExec, Rv64BOp.cond]
    by_cases e : readGpr (normRegs s.regs) rs1 = readGpr (normRegs s.regs) rs2
    · rw [ite_eq_left e]
      simp only [beq_iff_eq.mpr e, ↓reduceIte, tgt e, decide_eq_true hm]
    · rw [ite_eq_right e]
      simp only [beq_eq_false_iff_ne.mpr e, Bool.false_eq_true, ↓reduceIte, decide_eq_true hm]
      rfl
  rw [runTracedSteps, hf, hstep]
  change some (_, [(evalStepRegion (rv64SailSem (.branch .beq rs1 rs2 imm)) (rv64SailEnc s)).2]) = _
  rw [beq_obs]
  rfl

/-! ## The symbolic bank against the register file -/

private theorem banked_read (regs : Rv64SailReg → Rv64Word) (g : Gpr) :
    readGpr (normRegs regs) g.idx = regs g.reg := by
  cases g <;> rfl

private theorem banked_norm (regs : Rv64SailReg → Rv64Word) (g : Gpr) :
    normRegs regs g.reg = regs g.reg := by
  cases g <;> rfl

private theorem getReg_pc (c : SymMachConfig) (pc : Rv64Word) (g : Gpr) :
    ({ c with pc } : SymMachConfig).getReg g = c.getReg g := by
  cases g <;> rfl

/-- An accepted operand read is the machine's read of that register. -/
private theorem read_sound {ρ : Nat → UInt64} {c : SymMachConfig} {s : Rv64SailState}
    {r : Rv64Gpr} {e : SymExpr UInt64}
    (hv : Represents ρ c s) (h : c.read r = some e) :
    readGpr (normRegs s.regs) r = (evalSymExpr u64RingModel ρ e).toBitVec := by
  unfold SymMachConfig.read at h
  split at h
  · rename_i z
    cases h
    subst z
    rfl
  · cases hg : Gpr.ofIdx? r with
    | none => rw [hg] at h; cases h
    | some g =>
      rw [hg] at h
      cases h
      rw [← Gpr.ofIdx?_some hg, banked_read]
      exact hv.2 g

/-- An accepted destination write is the machine's write to that register,
seen through every banked register. -/
private theorem write_sound {ρ : Nat → UInt64} {c next : SymMachConfig} {s : Rv64SailState}
    {rd : Rv64Gpr} {e : SymExpr UInt64}
    (hv : Represents ρ c s) (h : c.write rd e = some next) (g : Gpr) :
    writeGpr (normRegs s.regs) rd (evalSymExpr u64RingModel ρ e).toBitVec g.reg =
      (evalSymExpr u64RingModel ρ (next.getReg g)).toBitVec := by
  unfold SymMachConfig.write at h
  split at h
  · rename_i z
    cases h
    subst z
    change normRegs s.regs g.reg = _
    rw [banked_norm]
    exact hv.2 g
  · cases hg : Gpr.ofIdx? rd with
    | none => rw [hg] at h; cases h
    | some g' =>
      rw [hg] at h
      cases h
      rw [← Gpr.ofIdx?_some hg]
      have hr := hv.2 g
      cases g' <;> cases g <;> first | rfl | exact hr

/-! ## Replay -/

private def successor (ρ : Nat → UInt64) : SymDriveStep → Option SymMachConfig
  | .transient d => some d
  | .branchEq l r yes no =>
    some (if evalSymExpr u64RingModel ρ l = evalSymExpr u64RingModel ρ r then yes else no)
  | .halted _ | .stuck => none

/-- Whatever `driveBeq` decides, the successor is the edge the values select,
and the taken edge has an aligned target. -/
private theorem driveBeq_successor {ρ : Nat → UInt64} {c d : SymMachConfig}
    {l r : SymExpr UInt64} {imm : BitVec 13}
    (hs : successor ρ (driveBeq c l r imm) = some d) :
    d = { c with pc := if evalSymExpr u64RingModel ρ l = evalSymExpr u64RingModel ρ r
            then c.pc + imm.signExtend 64 else c.pc + 4 } ∧
    (evalSymExpr u64RingModel ρ l = evalSymExpr u64RingModel ρ r →
      aligned4 (c.pc + imm.signExtend 64) = true) := by
  unfold driveBeq at hs
  dsimp only at hs
  split at hs
  · rename_i same
    have eq := eq_of_beq same
    subst eq
    split at hs
    · rename_i al
      cases hs
      exact ⟨by simp, fun _ => al⟩
    · cases hs
  · split at hs
    · rename_i w₁ w₂
      split at hs
      · rename_i eq
        subst eq
        split at hs
        · rename_i al
          cases hs
          exact ⟨by simp, fun _ => al⟩
        · cases hs
      · rename_i ne
        cases hs
        exact ⟨by simp [evalSymExpr, ne], fun h => absurd h ne⟩
    · split at hs
      · rename_i al
        simp only [successor, Option.some.injEq] at hs
        refine ⟨?_, fun _ => al⟩
        rw [← hs]
        split <;> rfl
      · cases hs

private theorem replayStep {guest : SailImage} {c d : SymMachConfig}
    {ρ : Nat → UInt64} {s : Rv64SailState}
    (hs : successor ρ (symDriveStep guest c) = some d)
    (hv : Represents ρ c s) (hm : 1 ≤ s.meter) :
    ∃ w, runTracedSteps (rv64SailCodeTable guest) 1 s = some (w, [IsaStepObs.silent s.pc]) ∧
      w.meter + 1 = s.meter ∧ Represents ρ d w := by
  unfold symDriveStep at hs
  split at hs
  · rename_i al
    rw [← hv.1] at al
    split at hs
    · cases hs
    · rename_i word hw
      rw [← hv.1] at hw
      split at hs
      · rename_i rd rs1 rs2 hd
        split at hs
        · rename_i a b ha hb
          split at hs
          · rename_i next hn
            cases hs
            refine ⟨_, add_step al hw hd hm, Nat.sub_add_cancel hm, ?_, ?_⟩
            · exact congrArg (· + 4) hv.1
            · intro g
              rw [read_sound hv ha, read_sound hv hb, getReg_pc]
              exact write_sound hv hn g
          · cases hs
        · cases hs
      · rename_i rs1 rs2 imm hd
        split at hs
        · rename_i l r hl hr
          obtain ⟨hd', tgt⟩ := driveBeq_successor hs
          have cond : readGpr (normRegs s.regs) rs1 = readGpr (normRegs s.regs) rs2 ↔
              evalSymExpr u64RingModel ρ l = evalSymExpr u64RingModel ρ r := by
            rw [read_sound hv hl, read_sound hv hr]
            exact ⟨UInt64.eq_of_toBitVec_eq, congrArg UInt64.toBitVec⟩
          refine ⟨_, beq_step al hw hd hm (fun e => by rw [hv.1]; exact tgt (cond.mp e)),
            Nat.sub_add_cancel hm, ?_, ?_⟩
          · rw [hd']
            dsimp only
            rw [hv.1]
            by_cases e : evalSymExpr u64RingModel ρ l = evalSymExpr u64RingModel ρ r
            · rw [ite_eq_left e, ite_eq_left (cond.mpr e)]
            · rw [ite_eq_right e, ite_eq_right (fun h => e (cond.mp h))]
          · intro g
            rw [hd', getReg_pc]
            exact (banked_norm s.regs g).trans (hv.2 g)
        · cases hs
      · cases hs
  · cases hs

/-- Both operands are evaluated in the pre-branch environment. Equality
follows the taken PC, disequality follows the fall-through PC. -/
theorem replayBranch {guest : SailImage} {c : SymMachConfig} {l r : SymExpr UInt64}
    {yes no : SymMachConfig} {ρ : Nat → UInt64} {s : Rv64SailState}
    (hs : symDriveStep guest c = .branchEq l r yes no)
    (hv : Represents ρ c s) (hm : 1 ≤ s.meter) :
    ∃ w, runTracedSteps (rv64SailCodeTable guest) 1 s = some (w, [IsaStepObs.silent s.pc]) ∧
      w.meter + 1 = s.meter ∧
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
a machine cycle, even when the search budget exceeds available gas. Every
step of the replayed run is DOIT-safe. -/
theorem replayChain {guest budget c st outcome d stats ρ} {s : Rv64SailState}
    (hs : driveTransientChain guest budget c st = (outcome,d,stats))
    (ok : outcome ≠ .stuck) (hv : Represents ρ c s)
    (hm : stats.visits ≤ s.meter + st.visits + 1) :
    ∃ n w tr, n < budget ∧ n + st.visits + 1 = stats.visits ∧
      runTracedSteps (rv64SailCodeTable guest) n s = some (w,tr) ∧
      AllObsClean tr = true ∧
      w.meter + n = s.meter ∧ Represents ρ d w := by
  induction budget generalizing c st s with
  | zero => cases hs; contradiction
  | succ k ih =>
    rw [driveTransientChain] at hs
    cases hstep : symDriveStep guest c with
    | transient mid =>
      rw [hstep] at hs
      have paid : st.visits + 1 < stats.visits := visitsIncrease hs ok
      have edge : successor ρ (symDriveStep guest c) = some mid := by rw [hstep]; rfl
      obtain ⟨u,run,pay,rel⟩ := replayStep edge hv (by omega)
      obtain ⟨n,w,tail,lt,visits,rest,clean,cost,done⟩ := ih hs rel (by
        change stats.visits ≤ u.meter + (st.visits + 1) + 1
        omega)
      change n + (st.visits + 1) + 1 = stats.visits at visits
      exact ⟨1 + n, w, _ :: tail, by omega, by omega,
        runTracedSteps_append _ _ _ _ _ _ _ _ run rest, clean, by omega, done⟩
    | stuck => rw [hstep] at hs; cases hs; contradiction
    | halted | branchEq =>
      rw [hstep] at hs
      cases hs
      exact ⟨0, s, [], Nat.zero_lt_succ _, by simp, rfl, rfl, rfl, hv⟩

/-- A concrete non-equal header leaves the GPRs unchanged and pays one
cycle to reach the first ADD. -/
theorem replay_fallthrough_witness :
    Represents (fun x => if x = 0 then 10 else 4) (guestLoopEntryConfig 7) sampleCyclicInitVal ∧
    ∃ w, runTracedSteps (rv64SailCodeTable cyclicCounterAccGuestCode) 1 sampleCyclicInitVal =
        some (w, [IsaStepObs.silent 0]) ∧
      w.pc = 4 ∧ w.meter = 31 ∧ w.regs = normRegs sampleCyclicInitVal.regs := by
  refine ⟨⟨rfl, by intro r; cases r <;> rfl⟩, _,
    beq_step (rs1 := 10) (rs2 := 6) (imm := 16) rfl rfl (by decide) (by decide)
      (fun h => absurd h (by decide)), ?_, rfl, rfl⟩
  decide

end Aurora.Rewrite.Futamura
end
