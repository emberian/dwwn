module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.SvmMount.Core
public import Aurora.Mounts.MountSemBridge

set_option autoImplicit false

public section

namespace Aurora.Mounts.SvmMount

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift

/-! ## 7. Multi-Step `runSvmV3Block` & Workload `w1` Lowering to `Aurora.Core.Syntax.Term` -/

/-- Static `SBPFv3` code image derived from an `SvmProgram`. -/
@[expose] def svmStaticImage (p : SvmProgram) : StaticImage UInt64 SvmInstr where
  lookup := fun pc => p.instrAt pc.toNat

open Aurora.Link Aurora.Mounts.MountSemBridge

/-- LDDW occupies two words but consumes one instruction. Decode the first
word here and check the continuation word when the region executes. -/
@[expose] def svmFallthrough (pc : UInt64) : SvmInstr → UInt64
  | .lddw .. => pc + 2
  | _ => pc + 1

/-- A complete staged instruction must include the second LDDW word.
Keep the general static image unchanged for the Harvard immutability law. -/
@[expose] def svmBlockImage (p : SvmProgram) : StaticImage UInt64 SvmInstr where
  lookup := fun pc =>
    let instr := p.instrAt pc.toNat
    if (match instr with | some (.lddw ..) => true | _ => false) &&
        p.text[pc.toNat + 1]?.isNone then none
    else instr

/-- Stage any number of instructions from the actual binary, starting at
any instruction index. The resulting rows index `svmV3Table.sem`. -/
@[expose] def lowerSvmV3Block (p : SvmProgram) (entry : UInt64) (n : Nat) :=
  lowerIsaSteps (svmBlockImage p) svmFallthrough n entry

/-- Check the version and every executed word against the staged binary.
In particular the high immediate of LDDW is absent from the decoded op.
The comparison is local to this row, independent of whole program size. -/
@[expose] def svmV3FetchVal (p : SvmProgram) (v : svmV3Sig.Val) : Option SvmInstr :=
  let q := v.mem.prog
  let k := v.pc.toNat
  if q.version = p.version ∧ q.text[k]? = p.text[k]? ∧
      (match q.instrAt k with
       | some (.lddw ..) => q.text[k+1]? == p.text[k+1]?
       | _ => true) = true then (svmBlockImage q).lookup v.pc
  else none

theorem svmV3FetchVal_refines (p : SvmProgram) :
    TableRefinesRef svmV3Table (svmV3FetchVal p) := by
  intro s op h
  dsimp only [svmV3FetchVal, svmBlockImage] at h
  repeat' split at h
  all_goals first | exact h | contradiction

private theorem svmV3FetchVal_self (v : svmV3Sig.Val) (p : SvmProgram)
    (hp : v.mem.prog = p) : svmV3FetchVal p v = (svmBlockImage p).lookup v.pc := by
  dsimp only [svmV3FetchVal]
  rw [hp]
  split <;> simp

/-- All straight-line blocks, including memory operations. Each successful
certificate checks the dynamic instruction and next PC at every row. -/
theorem svmV3Block_inhabits_semFn (p : SvmProgram) (entry exit : UInt64) (n : Nat)
    {cc : CallingConv svmV3Sig} {Φ : Prop} {τ σ : SemTypeSpec svmV3Sig.Val} {B : WcetBudget}
    (cert : match lowerSvmV3Block p entry n with
      | none => False
      | some (ops, stop) => stop = exit ∧
        StagedBlockSpec svmV3Table (svmV3FetchVal p) ops cc entry exit Φ τ σ B) :
    InhabitsSemFn svmV3Table cc entry exit Φ τ σ B := by
  split at cert
  · contradiction
  · exact stagedIsaBlock_inhabitsSemFn svmV3Table (svmV3FetchVal p) (svmV3FetchVal_refines p) _ cert.2

/-- Executable, single-run projection of the same validation. -/
@[expose] def checkSvmV3Block (p : SvmProgram) (entry : UInt64) (n : Nat)
    (v : svmV3Sig.Val) : Option (svmV3Sig.Val × List (IsaStepObs UInt64)) := do
  let (ops, stop) ← lowerSvmV3Block p entry n
  let (w, tr) ← runStepList svmV3Table (svmV3FetchVal p) ops v
  if w.pc = stop then some (w, tr) else none

theorem checkSvmV3Block_sound (p : SvmProgram) (entry : UInt64) (n : Nat)
    (s : SvmV3State) (v : svmV3Sig.Val) (tr : List (IsaStepObs UInt64))
    (h : checkSvmV3Block p entry n (svmV3Enc s) = some (v, tr)) :
    ∃ t, runTracedSteps svmV3Table n s = some (t, tr) ∧
      svmV3Enc t = v ∧ AllObsClean tr = true ∧ tr.length = n := by
  unfold checkSvmV3Block at h
  cases hl : lowerSvmV3Block p entry n with
  | none => rw [hl] at h; cases h
  | some pair =>
    obtain ⟨ops, stop⟩ := pair
    rw [hl] at h
    dsimp only [Bind.bind, Option.bind] at h
    cases hr : runStepList svmV3Table (svmV3FetchVal p) ops (svmV3Enc s) with
    | none => rw [hr] at h; cases h
    | some pair =>
      obtain ⟨w, tail⟩ := pair
      rw [hr] at h
      dsimp only [Bind.bind, Option.bind] at h
      split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rw [← lowerIsaSteps_length (svmBlockImage p) svmFallthrough n entry ops stop hl]
        exact runTracedSteps_straightLine_of_stepList svmV3Table (svmV3FetchVal p)
          (svmV3FetchVal_refines p) ops s w tail hr
      · cases h

/-- Multi-step execution of a planned PC sequence over `svmV3Table` via Stage-2 `residualize`. -/
@[expose] def runSvmV3Block (p : SvmProgram) (pcs : List UInt64) (s₀ : SvmV3State) :
    Option (svmV3Sig.Val × List (IsaStepObs UInt64)) :=
  match residualize svmV3Table (svmStaticImage p) pcs with
  | none => none
  | some blk => evalResidualSteps blk.steps (svmV3Table.enc s₀)

/-- A truncated instruction, and replacement of its high immediate by the
running program, must both fail before a certificate can be issued. -/
theorem svmV3_block_lddw_guard :
    let p : SvmProgram := { text := #[0x18, 0x1234567800000000] }
    let q : SvmProgram := { text := #[0x18, 0x0badcafe00000000] }
    let v := fun prog => svmV3Enc {
      regs := fun _ => 0, pc := 0, frames := [], mem := .empty, cu := 1, prog }
    lowerSvmV3Block { p with text := #[0x18] } 0 1 = none ∧
    checkSvmV3Block p 0 1 (v q) = none ∧
    (checkSvmV3Block p 0 1 (v p)).map (fun r => (r.1.pc, r.1.regs 0)) =
      some ((2 : UInt64), (0x1234567800000000 : UInt64)) := by
    intro p q v
    refine ⟨rfl, rfl, ?_⟩
    let hi := (RawSvmInstr.ofWord 0x1234567800000000).imm
    let out : svmV3Sig.Val := { v p with
      pc := 2, meter := 0, regs := setRegFn (v p).regs 0 (zx32 0 ||| (zx32 hi <<< 32)) }
    have decoded : (svmBlockImage p).lookup 0 = some (.lddw 0 0) := by
      dsimp only [svmBlockImage, SvmProgram.instrAt]
      rw [show p.text[(0 : UInt64).toNat]? = some 0x18 from rfl]
      dsimp only
      have hr : RawSvmInstr.ofWord 0x18 = ⟨0x18, 0, 0, 0, 0⟩ :=
        RawSvmInstr.ofWord_toWord ⟨0x18, 0, 0, 0, 0⟩
      simp only [hr]
      rfl
    have hr : runStepList svmV3Table (svmV3FetchVal p) [(0, .lddw 0 0)] (v p) =
        some (out, [.silent 0]) :=
      runStepList_cons _ _ (mid := out) rfl ((svmV3FetchVal_self _ p rfl).trans decoded) rfl rfl rfl
    have hl : lowerSvmV3Block p 0 1 = some ([(0, .lddw 0 0)], 2) := by
      rw [lowerSvmV3Block, lowerIsaSteps, decoded]; rfl
    simp only [checkSvmV3Block, hl, Bind.bind, Option.bind, hr]
    have hhi : (zx32 0 ||| (zx32 hi <<< 32)) = (0x1234567800000000 : UInt64) := by decide +kernel
    change some ((2 : UInt64), zx32 0 ||| (zx32 hi <<< 32)) = _
    rw [hhi]

/-- Every state running under immutable Harvard program `p` satisfies `CodeImmutableAlong`
for arbitrary step counts `n` (free on Harvard `SBPFv3`). -/
theorem svmV3_codeImmutableAlong (p : SvmProgram) :
    (n : Nat) → (s : SvmV3State) → s.prog = p →
    CodeImmutableAlong svmV3Table (svmStaticImage p) n s
  | 0, _, _ => trivial
  | n + 1, s, hProg => by
    refine ⟨by simp [svmV3Machine, svmStaticImage, svmV3Table, svmV3Enc, hProg], ?_⟩
    intro s' hStep
    apply svmV3_codeImmutableAlong p n s'
    change svmV3RefStep s = .next s' at hStep
    cases hf : s.prog.instrAt s.pc.toNat with
    | none =>
      simp only [svmV3RefStep, hf] at hStep
      split at hStep <;> cases hStep
    | some instr =>
      cases hm : decide (1 ≤ s.cu) with
      | false =>
        simp only [svmV3RefStep, hf, svmV3RefExec, hm, Bool.false_eq_true, ↓reduceIte] at hStep
        cases hStep
      | true =>
        cases instr <;>
          simp only [svmV3RefStep, hf, svmV3RefExec, hm, ↓reduceIte] at hStep
        all_goals
          first
          | (injection hStep with he; rw [← he, hProg])
          | (split at hStep <;> first
            | exact (SyscallHandler_preserves_prog _ _ _ hStep).trans hProg
            | cases hStep <;> exact hProg
            | (split at hStep <;> cases hStep <;> exact hProg))

/-- **Multi-Step `runSvmV3Block` Soundness (`runSvmV3Block_sound`):**
Composes `Aurora.Lift.residualize_sound` with Harvard `svmV3_codeImmutableAlong`: any successful
`runSvmV3Block p pcs s₀ = some (vFinal, tr)` certifies `pcs.length` reference `svmV3Machine` steps
reaching `sFinal` with `svmV3Enc sFinal = vFinal` and `tr.length = pcs.length`. -/
theorem runSvmV3Block_sound (p : SvmProgram) (pcs : List UInt64) (s₀ : SvmV3State)
    (vFinal : svmV3Sig.Val) (tr : List (IsaStepObs UInt64))
    (hProg : s₀.prog = p)
    (hRun : runSvmV3Block p pcs s₀ = some (vFinal, tr)) :
    ∃ sFinal : SvmV3State,
      runMachineSteps svmV3Machine pcs.length s₀ = some sFinal ∧
      svmV3Enc sFinal = vFinal ∧
      tr.length = pcs.length := by
  unfold runSvmV3Block at hRun
  cases hRes : residualize svmV3Table (svmStaticImage p) pcs with
  | none => rw [hRes] at hRun; cases hRun
  | some blk =>
    rw [hRes] at hRun
    exact residualize_sound svmV3Table (svmStaticImage p) pcs blk hRes s₀ vFinal tr
      (svmV3_codeImmutableAlong p pcs.length s₀ hProg) hRun

/-! ## A static proof rule for ALU blocks

For this frequent case the checker needs only a decoder result and an
instruction-wise test. There is no semantic or execution premise per input.
The general theorem above also supports non-ALU blocks. -/

/-- Reject division, remainder and writes to the chosen callee-saved set. -/
@[expose] def svmAluSafe (saved : List SvmReg) : SvmInstr → Bool
  | .alu w op dst _ => svmDoitOp2 (.aluReg w op) && decide (dst ∉ saved)
  | _ => false

/-- The register effect of the ALU rows in a decoded sequence. -/
@[expose] def svmAluUpdate (r : SvmReg → UInt64) (row : UInt64 × SvmInstr) :
    SvmReg → UInt64 :=
  match row.2 with
  | .alu w op dst src =>
    setRegFn r dst (svmAluVal .v3 w op src.isImm (r dst) (src.evalSx r))
  | _ => r

private theorem svmAlu_step (v : svmV3Sig.Val) (i : SvmInstr)
    (ver : v.mem.prog.version = .v3) (cu : 1 ≤ v.meter) (saved : List SvmReg)
    (safe : svmAluSafe saved i = true) :
    evalStepRegion (svmV3Table.sem i) v =
      (.next { v with
        pc := svmFallthrough v.pc i, meter := v.meter - 1,
        regs := svmAluUpdate v.regs (v.pc, i) }, .silent v.pc) ∧
    ∀ r, r ∈ saved → svmAluUpdate v.regs (v.pc, i) r = v.regs r := by
  cases i <;> first | contradiction | skip
  case alu w op dst src =>
    simp only [svmAluSafe, Bool.and_eq_true, decide_eq_true_eq] at safe
    have hdiv : (op == .div || op == .mod) = false := by
      have h := safe.1
      cases op <;> first | rfl | contradiction
    constructor
    · have safeImm (k : UInt32) : svmDoitOp2 (.aluVerImm w op k) = true := by
        cases op <;> first | rfl | contradiction
      cases src <;>
        simp only [svmV3Table, svmV3Sem, hdiv, Bool.false_eq_true, ↓reduceIte,
          evalStepRegion, evalStepRegionAux, evalCommitStores, svmBindLoad, svmEvalLoad,
          evalTerm, evalPred, id, listGetD, ver, Nat.zero_add, Nat.add_zero,
          decide_eq_true cu, List.all_cons, termDoitSafe, safe.1, safeImm] <;> rfl
    · intro r hr
      have hne : r ≠ dst := fun eq => safe.2 (eq ▸ hr)
      simp only [svmAluUpdate, setRegFn, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]

@[expose] def svmAluTrace (ops : List (UInt64 × SvmInstr)) : List (IsaStepObs UInt64) :=
  ops.map fun row => .silent row.1

/-- Every accepted ALU sequence runs on arbitrary register banks and memories.
The fold gives the complete register file, including overwritten destinations. -/
theorem svmV3_alu_block_run (p : SvmProgram) (entry stop : UInt64) (n : Nat)
    (ops : List (UInt64 × SvmInstr)) (saved : List SvmReg)
    (ver : p.version = .v3) (hl : lowerSvmV3Block p entry n = some (ops, stop))
    (safe : (ops.all fun row => svmAluSafe saved row.2) = true)
    (v : svmV3Sig.Val) (prog : v.mem.prog = p) (pc : v.pc = entry) (cu : n ≤ v.meter) :
    ∃ a, runStepList svmV3Table (svmV3FetchVal p) ops v = some (a, svmAluTrace ops) ∧
      a.pc = stop ∧ a.mem = v.mem ∧ a.meter = v.meter - n ∧
      a.regs = ops.foldl svmAluUpdate v.regs ∧
      ∀ r, r ∈ saved → a.regs r = v.regs r := by
  unfold lowerSvmV3Block at hl
  induction n generalizing entry ops v with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hl)
    exact ⟨v, rfl, pc, rfl, rfl, rfl, fun _ _ => rfl⟩
  | succ n ih =>
    rw [lowerIsaSteps] at hl
    cases hf : (svmBlockImage p).lookup entry with
    | none => rw [hf] at hl; cases hl
    | some i =>
      rw [hf] at hl
      dsimp only [Bind.bind, Option.bind] at hl
      cases ht : lowerIsaSteps (svmBlockImage p) svmFallthrough n (svmFallthrough entry i) with
      | none => rw [ht] at hl; cases hl
      | some pair =>
        obtain ⟨rest, endPc⟩ := pair
        rw [ht] at hl
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hl)
        rw [List.all_cons, Bool.and_eq_true] at safe
        have fetch : svmV3FetchVal p v = some i := by
          rw [svmV3FetchVal_self v p prog, pc]
          exact hf
        obtain ⟨he, keep⟩ := svmAlu_step v i (by rw [prog, ver])
          (by omega) saved safe.1
        let mid : svmV3Sig.Val := { v with
          pc := svmFallthrough v.pc i, meter := v.meter - 1, regs := svmAluUpdate v.regs (v.pc, i) }
        obtain ⟨a, hr, pa, ma, ca, ra, ka⟩ :=
          ih _ rest ht safe.2 mid prog (congrArg (fun k => svmFallthrough k i) pc)
            (by change n ≤ v.meter - 1; omega)
        refine ⟨a, ?_, pa, ma, ?_, ?_, fun r h => (ka r h).trans (keep r h)⟩
        · have h := runStepList_cons svmV3Table (svmV3FetchVal p) pc fetch he rfl hr
          rw [pc] at h
          exact h
        · rw [ca]
          change v.meter - 1 - n = _
          omega
        · rw [ra, List.foldl_cons]
          rfl

@[expose] def svmAluCc (saved : List SvmReg) : CallingConv svmV3Sig where
  calleeSaved := saved
  scratchZero := []
  frameRel := fun _ v w => v.mem = w.mem
  frameRel_refl := fun _ _ => rfl
  frameRel_trans := fun _ _ _ _ h g => h.trans g

/-- Only the program and the lower bound on fuel are public requirements.
Registers, remaining CU, frames and writable data may differ between runs. -/
@[expose] def svmAluInput (p : SvmProgram) (n : Nat) : SemTypeSpec svmV3Sig.Val where
  fipGrade := .lin
  secrecy := .hid
  ViewRel := fun _ v w => v.mem.prog = p ∧ w.mem.prog = p ∧ n ≤ v.meter ∧ n ≤ w.meter
  pub_agrees := by intro h; cases h
  closure_lock_sound := by rintro (h | h) <;> cases h

@[expose] def svmAluOutput (p : SvmProgram) (saved : List SvmReg) : SemTypeSpec svmV3Sig.Val where
  fipGrade := .lin
  secrecy := .hid
  ViewRel := fun _ v w => v.mem.prog = p ∧ w.mem.prog = p ∧
    ∀ r, r ∈ saved → v.regs r = w.regs r
  pub_agrees := by intro h; cases h
  closure_lock_sound := by rintro (h | h) <;> cases h

private theorem svmAluTrace_cost (ops : List (UInt64 × SvmInstr)) :
    totalObsAccesses (svmAluTrace ops) = 0 ∧ totalObsCommits (svmAluTrace ops) = 0 := by
  induction ops with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ⟨(Nat.zero_add _).trans ih.1, (Nat.zero_add _).trans ih.2⟩

/-- The hypotheses are purely static, even for an unbounded block length.
This discharges the general two-run contract without requiring a simulation
proof or even a trace from the caller. -/
theorem svmV3AluBlock_inhabits_semFn (p : SvmProgram) (entry stop : UInt64) (n : Nat)
    (ops : List (UInt64 × SvmInstr)) (saved : List SvmReg)
    (ver : p.version = .v3) (hl : lowerSvmV3Block p entry n = some (ops, stop))
    (safe : (ops.all fun row => svmAluSafe saved row.2) = true) :
    InhabitsSemFn svmV3Table (svmAluCc saved) entry stop True
      (svmAluInput p n) (svmAluOutput p saved) ⟨n, 0, 0⟩ := by
  apply svmV3Block_inhabits_semFn p entry stop n
  rw [hl]
  have len := lowerIsaSteps_length (svmBlockImage p) svmFallthrough n entry ops stop hl
  refine ⟨rfl, rfl, Nat.le_of_eq len, ?_⟩
  rintro Δ frame total v w ⟨_, split, pv, pw, ⟨iv, iw, cv, cw⟩, agree⟩
  obtain ⟨a, ra, pa, ma, _, _, sa⟩ := svmV3_alu_block_run p entry stop n ops saved ver hl safe v iv pv cv
  obtain ⟨b, rb, pb, mb, _, _, sb⟩ := svmV3_alu_block_run p entry stop n ops saved ver hl safe w iw pw cw
  obtain ⟨access, coins⟩ := svmAluTrace_cost ops
  exact ⟨a, b, _, ra, rb, Nat.le_of_eq access, Nat.le_of_eq coins, Δ, total, pa, pb,
    split, ma.symm, mb.symm, ⟨by rw [ma, iv], by rw [mb, iw],
      fun r h => (sa r h).trans ((agree r h).trans (sb r h).symm)⟩,
    fun r h => ⟨sa r h, sb r h⟩, fun _ h => nomatch h⟩

/-- Workload `w1` 4-instruction `SBPFv3` straight-line hash-mix / accumulator program:
1. `pc = 0`: `add64 r0, r1`   (`0x0f`)
2. `pc = 1`: `xor64 r0, r2`   (`0xaf`)
3. `pc = 2`: `add64 r1, 8`    (`0x07`)
4. `pc = 3`: `xor64 r0, r1`   (`0xaf`) -/
@[expose] def svmW1ProgramWords : Array UInt64 :=
  #[ RawSvmInstr.toWord { opc := 0x0f, dst := ⟨0, by decide⟩, src := ⟨1, by decide⟩, off := 0, imm := 0 },
     RawSvmInstr.toWord { opc := 0xaf, dst := ⟨0, by decide⟩, src := ⟨2, by decide⟩, off := 0, imm := 0 },
     RawSvmInstr.toWord { opc := 0x07, dst := ⟨1, by decide⟩, src := ⟨0, by decide⟩, off := 0, imm := 8 },
     RawSvmInstr.toWord { opc := 0xaf, dst := ⟨0, by decide⟩, src := ⟨1, by decide⟩, off := 0, imm := 0 } ]

@[expose] def svmW1Program : SvmProgram where
  version := .v3
  text    := svmW1ProgramWords
  entryPc := 0

/-- The four concrete PCs in the staged block are read from one immutable image. -/
theorem svmV3_code_immutable_witness :
    let s : SvmV3State := {
      regs := fun _ => 0, pc := 0, frames := [], mem := .empty, cu := 4, prog := svmW1Program }
    CodeImmutableAlong svmV3Table (svmStaticImage svmW1Program) 4 s := by
  intro s
  exact svmV3_codeImmutableAlong svmW1Program 4 s rfl

/-- Lowered closed `Aurora.Core.Syntax.Term` for Workload `w1` (`SBPFv3` 4-instruction mix block):
snapshots `r0, r1, r2`, computes `t0 := r0 + r1`, `t1 := t0 ^^^ r2`, `r1' := r1 + 8`,
`r0' := t1 ^^^ r1'`, and commits `(r0 := r0', r1 := r1', pc := entryPc + 4)` in one `.parCommit`. -/
@[expose] def svmW1CoreTerm (entryPc : BitVec 64) :
    Aurora.Core.Syntax.Term stdAlgSig [] [] 0 0 .unit .pub :=
  .readReg 2 .omega ⟨by decide, by decide⟩ <|
  .readReg 1 .omega ⟨by decide, by decide⟩ <|
  .readReg 0 .omega ⟨by decide, by decide⟩ <|
  -- Delta slots: 0 = r0, 1 = r1, 2 = r2
  let r0e : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .deltaVar (deltaVarOmega 3 0 (by decide))
  let r1e : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .deltaVar (deltaVarOmega 3 1 (by decide))
  let r2e : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .deltaVar (deltaVarOmega 3 2 (by decide))
  let r1Next : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .bvBin .add (splitOmegaCtx 3) r1e (.litWord 8#64 (unusedOmegaCtx 3))
  let t0 : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .bvBin .add (splitOmegaCtx 3) r0e r1e
  let t1 : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .bvBin .bitXor (splitOmegaCtx 3) t0 r2e
  let r0Next : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .bvBin .bitXor (splitOmegaCtx 3) t1 r1Next
  let writes : RegWriteBatch stdAlgSig [] (omegaCtx 3) :=
    .cons 0 (splitOmegaCtx 3) r0Next
      (.cons 1 (splitOmegaCtx 3) r1Next
        (.nil (unusedOmegaCtx 3)))
  .parCommit (splitOmegaCtx 3) (splitOmegaCtx 3) writes
    (some (.litAddr (BitVec.add entryPc 4#64) (unusedOmegaCtx 3)))
    (fun _ => unusedOmegaCtx 3)
    (.ret (Nat.le_refl 0) (.litUnit (unusedOmegaCtx 3)))

@[expose] def svmW1Rows : List (UInt64 × SvmInstr) :=
  [(0, .alu .w64 .add 0 (.reg 1)), (1, .alu .w64 .xor 0 (.reg 2)),
   (2, .alu .w64 .add 1 (.imm 8)), (3, .alu .w64 .xor 0 (.reg 1))]

theorem svmW1_lowered : lowerSvmV3Block svmW1Program 0 4 = some (svmW1Rows, 4) := by
  rfl

/-- Validate a decoded ALU program at the semantic linker boundary. Entry and
exit are supplied by the caller and checked by staging. -/
@[expose] def svmAluBackendCert (entry stop : UInt64) (n : Nat) (saved : List SvmReg) :
    BackendCompilerCert (SrcTerm := SvmProgram) svmV3Table (svmAluCc saved)
      (fun _ => (entry, stop)) where
  trust := .leanKernel
  SourceTyped := fun Φ τ σ B p =>
    Φ = True ∧ τ = svmAluInput p n ∧ σ = svmAluOutput p saved ∧
    WcetBudget.le ⟨n, 0, 0⟩ B ∧ p.version = .v3 ∧
    ∃ ops, lowerSvmV3Block p entry n = some (ops, stop) ∧
      (ops.all fun row => svmAluSafe saved row.2) = true
  simulates := by
    rintro Φ τ σ B p ⟨rfl, rfl, rfl, ⟨steps, mem, coins⟩, ver, ops, hl, safe⟩
    obtain ⟨flow, runs⟩ := svmV3AluBlock_inhabits_semFn p entry stop n ops saved ver hl safe
    refine ⟨flow, ?_⟩
    intro s t Δ f u hΦ split ps pt rel agree
    obtain ⟨k, a, b, tr, Δ', u', r, q, sk, sm, sc, post⟩ :=
      runs s t Δ f u hΦ split ps pt rel agree
    exact ⟨k, a, b, tr, Δ', u', r, q, Nat.le_trans sk steps, Nat.le_trans sm mem,
      Nat.le_trans sc coins, post⟩

theorem svmW1_checked :
    (svmAluBackendCert 0 4 4 [6,7,8,9,10]).SourceTyped True
      (svmAluInput svmW1Program 4) (svmAluOutput svmW1Program [6,7,8,9,10])
      ⟨4,0,0⟩ svmW1Program ∧ WcetBudget.le ⟨4,0,0⟩ ⟨5,1,0⟩ ∧
    ¬ WcetBudget.le ⟨4,0,0⟩ ⟨3,1,0⟩ :=
  ⟨⟨rfl, rfl, rfl, WcetBudget.le_refl _, rfl, svmW1Rows, svmW1_lowered, rfl⟩,
    ⟨by decide, by decide, by decide⟩, fun h => (by decide : ¬ 4 ≤ 3) h.1⟩

theorem svmW1_inhabits_semFn :
    InhabitsSemFn svmV3Table (svmAluCc [6,7,8,9,10]) 0 4 True
      (svmAluInput svmW1Program 4) (svmAluOutput svmW1Program [6,7,8,9,10]) ⟨4,0,0⟩ :=
  (fundamental_compiler_bridge (svmAluBackendCert 0 4 4 [6,7,8,9,10]) .leanKernel rfl
    _ _ _ _ svmW1Program svmW1_checked.1).2

private theorem svmW1_run (s₀ : SvmV3State)
    (hProg : s₀.prog = svmW1Program) (hPc : s₀.pc = 0) (hCu : 4 ≤ s₀.cu) :
    ∃ v, runMachineSteps svmV3Machine 4 s₀ = some v ∧
      v.regs 0 = (((s₀.regs 0 + s₀.regs 1) ^^^ s₀.regs 2) ^^^ (s₀.regs 1 + 8)) ∧
      v.regs 1 = s₀.regs 1 + 8 ∧ v.pc = 4 := by
  obtain ⟨a, hr, hp, _, _, ha, _⟩ := svmV3_alu_block_run svmW1Program 0 4 4 svmW1Rows
    [6,7,8,9,10] rfl svmW1_lowered rfl (svmV3Enc s₀) hProg hPc hCu
  obtain ⟨v, hv, he, _, _⟩ := runTracedSteps_straightLine_of_stepList
    svmV3Table (svmV3FetchVal svmW1Program) (svmV3FetchVal_refines _) svmW1Rows s₀ _ _ hr
  have regs : v.regs = svmW1Rows.foldl svmAluUpdate s₀.regs :=
    (congrArg MachineSig.Val.regs he).trans ha
  refine ⟨v, forgetTracedSteps svmV3Table 4 s₀ v _ hv, ?_, ?_, (congrArg MachineSig.Val.pc he).trans hp⟩
  · rw [regs]; rfl
  · rw [regs]; rfl

private theorem add_bits (a b : UInt64) :
    (a + b).toBitVec = a.toBitVec + b.toBitVec := rfl

private theorem svmW1_term (st : Aurora.Core.Syntax.MachineState) :
    ∃ t, (Aurora.Core.Syntax.evalSem .nil .nil st (svmW1CoreTerm 0#64)).1 = .ok () t ∧
      t.regs 0 = (((st.regs 0 + st.regs 1) ^^^ st.regs 2) ^^^ (st.regs 1 + 8#64)) ∧
      t.regs 1 = st.regs 1 + 8#64 ∧ t.pc = 4#64 := by
  let a := st.regs 0 + st.regs 1
  let b := st.regs 1 + 8#64
  have hx : evalBvBin .bitXor (evalBvBin .bitXor a (st.regs 2)) b =
      (a ^^^ st.regs 2) ^^^ b := by
    rw [evalBvBin_bitXor, evalBvBin_bitXor]
    rfl
  rw [← hx]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- **Workload `w1` `SBPFv3` → `Aurora.Core.Syntax.Term` Exact Refinement (`svmW1CoreTerm_refines_svmV3`):**
For any initial `SBPFv3` state `s₀` at `pc = 0` with `cu ≥ 4` and any matching `MachineState` `st`,
executing `svmW1CoreTerm 0#64` in `Aurora.Core.Syntax.evalSem` produces the **exact same `r0`, `r1`,
and `pc`** as running 4 decoded `SBPFv3` steps in `svmV3Machine` (`runMachineSteps svmV3Machine 4 s₀`). -/
theorem svmW1CoreTerm_refines_svmV3 (s₀ : SvmV3State) (st : Aurora.Core.Syntax.MachineState)
    (hProg : s₀.prog = svmW1Program)
    (hPc : s₀.pc = 0)
    (hCu : 4 ≤ s₀.cu)
    (hR0 : st.regs 0 = (s₀.regs ⟨0, by decide⟩).toBitVec)
    (hR1 : st.regs 1 = (s₀.regs ⟨1, by decide⟩).toBitVec)
    (hR2 : st.regs 2 = (s₀.regs ⟨2, by decide⟩).toBitVec) :
    ∃ sFinal st',
      runMachineSteps svmV3Machine 4 s₀ = some sFinal ∧
      (Aurora.Core.Syntax.evalSem .nil .nil st (svmW1CoreTerm 0#64)).1 = .ok () st' ∧
      st'.regs 0 = (sFinal.regs ⟨0, by decide⟩).toBitVec ∧
      st'.regs 1 = (sFinal.regs ⟨1, by decide⟩).toBitVec ∧
      st'.pc = sFinal.pc.toBitVec := by
  obtain ⟨s, hs, hr0, hr1, hp⟩ := svmW1_run s₀ hProg hPc hCu
  obtain ⟨t, ht, ht0, ht1, htp⟩ := svmW1_term st
  refine ⟨s, t, hs, ht, ?_, ?_, ?_⟩
  · change t.regs 0 = (s.regs 0).toBitVec
    rw [ht0, hr0, hR0, hR1, hR2, UInt64.toBitVec_xor, UInt64.toBitVec_xor, add_bits, add_bits]
    rfl
  · change t.regs 1 = (s.regs 1).toBitVec
    rw [ht1, hr1, hR1, add_bits]
    rfl
  · rw [hp, htp]
    rfl

/-! ## Repeated cuts over the staged checker -/

/-- A backward jump is a one-instruction cut. Its run is bounded by the
meter even though it returns to exactly the same instruction. -/
@[expose] def svmSpinProgram : SvmProgram where
  text := #[0xffff0005]

@[expose] def svmSpinCut :=
  runStepList svmV3Table (svmV3FetchVal svmSpinProgram) [(0, .ja 0xffff)]

/-- Each trip consumes exactly one CU and preserves all registers and
memory. The loop invariant relates the remaining meter to the trip index. -/
@[expose] def svmSpinCert :
    TableLoopCert svmV3Sig.Val svmV3Sig.Val UInt64 (runTableCuts svmSpinCut) svmSpinCut
      (fun m => { m with meter := m.meter - 1 }) (fun _ s m => s = m) where
  zeroSched := []
  entrySched := []
  bodySched := fun _ => [.silent 0]
  exitSched := []
  zeroClean := rfl
  entryClean := rfl
  bodyClean := fun _ => rfl
  exitClean := rfl
  LoopRel := fun n i s m => s = m ∧ s.pc = 0 ∧ s.mem.prog = svmSpinProgram ∧ n ≤ i + s.meter
  zero_cut := fun s _ h => ⟨s, rfl, h.1⟩
  pos_entry := by
    intro k s m h
    refine ⟨s, h, ?_⟩
    intro u tr hr hu
    exact ⟨u, by rw [List.nil_append, List.append_nil]; exact hr, hu.1⟩
  pos_body := by
    rintro n i s m hi ⟨rfl, pc, prog, fuel⟩
    let t : svmV3Sig.Val := { s with meter := s.meter - 1 }
    have hf : svmV3FetchVal svmSpinProgram s = some (.ja 0xffff) := by
      rw [svmV3FetchVal_self s _ prog, pc]
      rfl
    have he : evalStepRegion (svmV3Table.sem (.ja 0xffff)) s = (.next t, .silent 0) := by
      have h : decide (1 ≤ s.meter) = true := decide_eq_true (by omega)
      dsimp only [svmV3Table, svmV3Sem, evalStepRegion, evalStepRegionAux, evalCommitStores,
        Nat.zero_add, Nat.add_zero, evalTerm, id]
      unfold t
      rw [h, pc]
      rfl
    exact ⟨t, runStepList_cons _ _ pc hf he rfl rfl, rfl, pc, prog,
      by change n ≤ i + 1 + (s.meter - 1); omega⟩

/-- A metered run of the actual decoded backward jump has exactly one
clean zero-PC observation per trip, for all initial register files. -/
theorem svmSpin_run (n : Nat) (s : SvmV3State) (pc : s.pc = 0)
    (prog : s.prog = svmSpinProgram) (cu : n ≤ s.cu) :
    ∃ t tr, runTracedSteps svmV3Table n s = some (t, tr) ∧
      t.cu = s.cu - n ∧ t.regs = s.regs ∧ t.pc = 0 ∧
      tr = loopObsSchedule (fun _ => [.silent 0]) n 0 ∧ AllObsClean tr = true := by
  have h : svmSpinCert.LoopRel n 0 (svmV3Enc s) (svmV3Enc s) :=
    ⟨rfl, pc, prog, by rw [Nat.zero_add]; exact cu⟩
  obtain ⟨u, run, post, _⟩ := table_sydtv_refines_all_n svmSpinCert n _ _ h
  obtain ⟨t, hr, he, clean⟩ := runTracedSteps_of_stepList_cuts svmV3Table
    (svmV3FetchVal svmSpinProgram) (svmV3FetchVal_refines _) [(0, .ja 0xffff)] n s u _ run
  have iter (k : Nat) :
      iterSpec (fun v : svmV3Sig.Val => { v with meter := v.meter - 1 }) k (svmV3Enc s) =
        { svmV3Enc s with meter := s.cu - k } := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterSpec, ih, Nat.sub_sub]
  have final : svmV3Enc t = { svmV3Enc s with meter := s.cu - n } :=
    he.trans (Eq.trans post (iter n))
  rw [List.length_cons, List.length_nil, Nat.one_mul] at hr
  refine ⟨t, _, hr, congrArg MachineSig.Val.meter final, congrArg MachineSig.Val.regs final,
    (congrArg MachineSig.Val.pc final).trans pc, ?_, clean⟩
  cases n with
  | zero => rfl
  | succ n => simp only [fullLoopSchedule, svmSpinCert, List.nil_append, List.append_nil]

theorem svmSpin_two_trips :
    let v := svmV3Enc {
      regs := fun _ => 7, pc := 0, prog := svmSpinProgram,
      frames := [], cu := 2, mem := .empty }
    svmSpinCert.LoopRel 2 0 v v ∧
    ∃ u, runTableCuts svmSpinCut 2 v = some (u, [.silent 0, .silent 0]) ∧
      u.meter = 0 ∧ u.regs = v.regs := by
  intro v
  have h : svmSpinCert.LoopRel 2 0 v v := ⟨rfl, rfl, rfl, Nat.le_refl 2⟩
  obtain ⟨u, run, post, _⟩ := table_sydtv_refines_all_n svmSpinCert 2 v v h
  change u = _ at post
  subst u
  exact ⟨h, _, run, rfl, rfl⟩

end Aurora.Mounts.SvmMount

end
