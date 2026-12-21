module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.SvmMount.StepRegion

set_option autoImplicit false

public section

namespace Aurora.Mounts.SvmMount

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift

/-- Authoritative single-step `SBPFv3` reference semantics (`cu = 0` ALWAYS faults
`faultOutOfMeter` before executing any instruction, matching `ar-lean-svm` pre-instruction metering). -/
@[expose] def svmV3RefExec (s : SvmV3State) (instr : SvmInstr) :
    IsaStepOutcome SvmV3State SvmSyscallReq :=
  if decide (1 ≤ s.cu) then
    let cu' := s.cu - 1
    let p := s.prog
    match instr with
    | .alu w op dst src =>
      match svmAluEval p.version w op src.isImm (s.regs dst) (src.evalSx s.regs) with
      | .error code => .fault code
      | .ok val =>
        .next { s with
          pc := s.pc + 1
          regs := setRegFn s.regs dst val
          cu := cu' }
    | .neg w dst =>
      .next { s with
        pc := s.pc + 1
        regs := setRegFn s.regs dst (svmNegEval w (s.regs dst))
        cu := cu' }
    | .pqr w op dst src =>
      match svmPqrEval w op (s.regs dst) (src.evalSx s.regs) (src.evalZx s.regs) with
      | .error code => .fault code
      | .ok val =>
        .next { s with
          pc := s.pc + 1
          regs := setRegFn s.regs dst val
          cu := cu' }
    | .hor64 dst imm =>
      .next { s with
        pc := s.pc + 1
        regs := setRegFn s.regs dst (s.regs dst ||| (zx32 imm <<< 32))
        cu := cu' }
    | .lddw dst lo =>
      match p.text[s.pc.toNat + 1]? with
      | none => .fault faultExecOverrun
      | some w2 =>
        let hi := (RawSvmInstr.ofWord w2).imm
        let val := zx32 lo ||| (zx32 hi <<< 32)
        .next { s with
          pc := s.pc + 2
          regs := setRegFn s.regs dst val
          cu := cu' }
    | .endian big dst bits =>
      match svmEndianEval big bits (s.regs dst) with
      | .error code => .fault code
      | .ok val =>
        .next { s with
          pc := s.pc + 1
          regs := setRegFn s.regs dst val
          cu := cu' }
    | .load sz dst src off =>
      let vaddr := s.regs src + sx16 off
      match s.mem.translate p.memCfg vaddr sz.bytes false with
      | none => .fault faultMemAccess
      | some loc =>
        let val := s.mem.load loc sz.bytes
        .next { s with
          pc := s.pc + 1
          regs := setRegFn s.regs dst val
          cu := cu' }
    | .store sz dst off src =>
      let vaddr := s.regs dst + sx16 off
      let mem1 := s.mem.growForWrite p.memCfg vaddr sz.bytes
      match mem1.translate p.memCfg vaddr sz.bytes true with
      | none => .fault faultMemAccess
      | some loc =>
        let mem2 := mem1.store loc sz.bytes (src.evalSx s.regs)
        .next { s with
          pc := s.pc + 1
          mem := mem2
          cu := cu' }
    | .ja off =>
      .next { s with
        pc := UInt64.ofNat (svmJumpTarget s.pc.toNat off)
        cu := cu' }
    | .jmp w c dst src off =>
      let taken := svmCondEval w c (s.regs dst) (src.evalSx s.regs)
      let nextPc := if taken then UInt64.ofNat (svmJumpTarget s.pc.toNat off) else s.pc + 1
      .next { s with pc := nextPc, cu := cu' }
    | .call src imm =>
      match resolveCall p s.pc.toNat s.frames.length src imm with
      | .fault code => .fault code
      | .syscall req => SyscallHandler s req
      | .internalCall target =>
        let fr : SvmFrame :=
          { r6 := s.regs ⟨6, by decide⟩, r7 := s.regs ⟨7, by decide⟩,
            r8 := s.regs ⟨8, by decide⟩, r9 := s.regs ⟨9, by decide⟩,
            r10 := s.regs ⟨10, by decide⟩, retPc := s.pc.toNat }
        let regs' := setRegFn s.regs ⟨10, by decide⟩
          (s.regs ⟨10, by decide⟩ + UInt64.ofNat p.stackBump)
        .next { s with
          pc := UInt64.ofNat target
          regs := regs'
          frames := fr :: s.frames
          cu := cu' }
    | .callx dst src imm =>
      if s.frames.length + 1 ≥ maxCallDepth then .fault faultCallDepth
      else
        let fr : SvmFrame :=
          { r6 := s.regs ⟨6, by decide⟩, r7 := s.regs ⟨7, by decide⟩,
            r8 := s.regs ⟨8, by decide⟩, r9 := s.regs ⟨9, by decide⟩,
            r10 := s.regs ⟨10, by decide⟩, retPc := s.pc.toNat }
        let regs' := setRegFn s.regs ⟨10, by decide⟩
          (s.regs ⟨10, by decide⟩ + UInt64.ofNat p.stackBump)
        let tgtRegs := if p.version.callxUsesSrcReg then s.regs else regs'
        match resolveCallxTarget p tgtRegs dst src imm with
        | none => .fault faultCallOutsideText
        | some target =>
          .next { s with
            pc := UInt64.ofNat target
            regs := regs'
            frames := fr :: s.frames
            cu := cu' }
    | .exit =>
      match s.frames with
      | [] => .halted { s with cu := cu' } (s.regs 0).toNat
      | fr :: rest =>
        let r' :=
          setRegFn (setRegFn (setRegFn (setRegFn (setRegFn s.regs
            ⟨10, by decide⟩ fr.r10) ⟨9, by decide⟩ fr.r9)
            ⟨8, by decide⟩ fr.r8) ⟨7, by decide⟩ fr.r7) ⟨6, by decide⟩ fr.r6
        .next { s with
          pc := UInt64.ofNat (fr.retPc + 1)
          regs := r'
          frames := rest
          cu := cu' }
  else
    .fault faultOutOfMeter

@[expose] def svmV3RefStep (s : SvmV3State) : IsaStepOutcome SvmV3State SvmSyscallReq :=
  match s.prog.instrAt s.pc.toNat with
  | none =>
    if decide (1 ≤ s.cu) then
      .fault (if s.pc.toNat < s.prog.text.size then faultUnsupportedInstr else faultExecutionOverrun)
    else .fault faultOutOfMeter
  | some instr => svmV3RefExec s instr

/-- A metered outer return preserves the full register file and reports all 64 bits of r0. -/
theorem svmV3_exit_depth0_returns_r0 (s : SvmV3State) (hFr : s.frames = []) (hCu : 1 ≤ s.cu) :
    svmV3RefExec s .exit = .halted { s with cu := s.cu - 1 } (s.regs 0).toNat := by
  unfold svmV3RefExec
  rw [decide_eq_true hCu, hFr]
  rfl

theorem svmV3_fetch_oob_faults_overrun (s : SvmV3State)
    (hPc : s.prog.text.size ≤ s.pc.toNat) (hCu : 1 ≤ s.cu) :
    svmV3RefStep s = .fault faultExecutionOverrun := by
  have h : s.prog.instrAt s.pc.toNat = none := by
    unfold SvmProgram.instrAt
    rw [Array.getElem?_eq_none hPc]
  unfold svmV3RefStep
  rw [h]
  simp only [decide_eq_true hCu, Nat.not_lt.mpr hPc, ↓reduceIte]

theorem svmV3_malformed_opcode_faults_unsupported (s : SvmV3State) (w : UInt64)
    (hWord : s.prog.text[s.pc.toNat]? = some w)
    (hBad : decodeSvm s.prog.version (RawSvmInstr.ofWord w) = none) (hCu : 1 ≤ s.cu) :
    svmV3RefStep s = .fault faultUnsupportedInstr := by
  have hPc : s.pc.toNat < s.prog.text.size := by
    by_cases h : s.pc.toNat < s.prog.text.size
    · exact h
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt h)] at hWord
      cases hWord
  have h : s.prog.instrAt s.pc.toNat = none := by
    unfold SvmProgram.instrAt
    rw [hWord]
    exact hBad
  unfold svmV3RefStep
  rw [h]
  simp only [hPc, decide_eq_true hCu, ↓reduceIte]

private theorem runHash_next_cu (alg : SvmHash) (s s' : SvmV3State)
    (h : runHash alg s = .next s') : s'.cu < s.cu := by
  unfold runHash at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; try dsimp only
       simp only [decide_eq_true_eq] at *; omega)

private theorem SyscallHandler_next_cu (s s' : SvmV3State) (req : SvmSyscallReq)
    (h : SyscallHandler s req = .next s') : s'.cu < s.cu := by
  unfold SyscallHandler at h
  split at h
  · exact runHash_next_cu _ s s' h
  · exact runHash_next_cu _ s s' h
  · cases h

/-- Every continuing step of the byte-decoded machine consumes compute units:
one for an ordinary instruction, the fee plus one for an in-band hash syscall.
Faults, halts and environment calls are not `.next` and are not covered. -/
theorem svmV3_next_cu_lt (s s' : SvmV3State) (h : svmV3RefStep s = .next s') :
    s'.cu < s.cu := by
  unfold svmV3RefStep at h
  split at h
  · repeat' split at h
    all_goals cases h
  · simp only [svmV3RefExec] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | exact SyscallHandler_next_cu s s' _ h
      | (cases h; try simp only [decide_eq_true_eq] at *
         omega)
      | (obtain ⟨hCu, h⟩ := h; first
          | exact SyscallHandler_next_cu s s' _ h
          | (cases h; omega))

/-- Authoritative `Aurora.Lift.Machine` instance for `SBPFv3`. -/
abbrev svmV3Machine : Aurora.Lift.Machine where
  State  := SvmV3State
  Op     := SvmInstr
  EnvReq := SvmSyscallReq
  fetch  := fun s => s.prog.instrAt s.pc.toNat
  step   := svmV3RefStep

/-- Factoring operand selection out of the PQR region avoids a separate
proof of all fault and overflow cases for each operand encoding. -/
@[expose] def pqrTerm (w : SvmWidth) (op : SvmPqrOp) (dst : SvmReg) :
    SvmOperand → StepTerm svmV3Sig
  | .imm imm => .un (.pqrImm w op imm) (.reg dst)
  | .reg r => .bin (.pqrReg w op) (.reg dst) (.reg r)

private theorem eval_pqrTerm (v : svmV3Sig.Val) (env : List UInt64) (w : SvmWidth) (op : SvmPqrOp)
    (dst : SvmReg) (src : SvmOperand) :
    evalTerm v env (pqrTerm w op dst src) =
      match svmPqrEval w op (v.regs dst) (src.evalSx v.regs) (src.evalZx v.regs) with
      | .ok x => x
      | .error _ => 0 := by cases src <;> rfl

private theorem eval_sxTerm (v : svmV3Sig.Val) (env : List UInt64) (src : SvmOperand) :
    evalTerm v env (operandSxTerm src) = src.evalSx v.regs := by cases src <;> rfl

private theorem eval_zxTerm (v : svmV3Sig.Val) (env : List UInt64) (src : SvmOperand) :
    evalTerm v env (operandZxTerm src) = src.evalZx v.regs := by cases src <;> rfl

/-- Full reflected `StepRegion` semantics for EVERY `SvmInstr` constructor. -/
@[expose] def svmV3Sem : SvmInstr → StepRegion svmV3Sig SvmSyscallReq
  | .alu w op dst src =>
    let doDivCheck := op == .div || op == .mod
    let srcT := operandSxTerm src
    let resRegion : StepRegion svmV3Sig SvmSyscallReq :=
      match src with
      | .imm imm =>
        .letLoad .neg .readVersionFlag .pc
          (.commit [(dst, .bin (.aluVerImm w op imm) (.reg dst) (.bvar 0))] [] 1
            (.jump (.un .add1 .pc)))
      | .reg r =>
        .letLoad .neg .readVersionFlag .pc
          (.gammaMux (.cmp .eqWord (.bvar 0) (.const 2))
            (.commit [(dst, .bin (.aluRegV2 w op) (.reg dst) (.reg r))] [] 1 (.jump (.un .add1 .pc)))
            (.commit [(dst, .bin (.aluReg w op) (.reg dst) (.reg r))] [] 1 (.jump (.un .add1 .pc))))
    if doDivCheck then
      .gammaMux (.cmp (.divByZero w) (.reg dst) srcT)
        (.commit [] [] 1 (.fault faultDivByZero))
        resRegion
    else
      resRegion
  | .neg w dst =>
    .commit [(dst, .un (.neg w) (.reg dst))] [] 1 (.jump (.un .add1 .pc))
  | .pqr w op dst src =>
    let resT := pqrTerm w op dst src
    let okCommit : StepRegion svmV3Sig SvmSyscallReq :=
      .commit [(dst, resT)] [] 1 (.jump (.un .add1 .pc))
    match w, op with
    | .w32, .uhmul | .w32, .shmul =>
      .commit [] [] 1 (.fault faultUnsupportedInstr)
    | .w64, .udiv | .w64, .urem =>
      .gammaMux (.cmp (.divByZero .w64) (.reg dst) (operandZxTerm src))
        (.commit [] [] 1 (.fault faultDivByZero))
        okCommit
    | .w32, .udiv | .w32, .urem =>
      .gammaMux (.cmp (.divByZero .w32) (.reg dst) (operandSxTerm src))
        (.commit [] [] 1 (.fault faultDivByZero))
        okCommit
    | _, .sdiv | _, .srem =>
      let srcT := operandSxTerm src
      .gammaMux (.cmp (.divByZero w) (.reg dst) srcT)
        (.commit [] [] 1 (.fault faultDivByZero))
        (.gammaMux (.cmp (.signedDivOvf w) (.reg dst) srcT)
          (.commit [] [] 1 (.fault faultDivOverflow))
          okCommit)
    | _, .lmul | .w64, .uhmul | .w64, .shmul =>
      okCommit
  | .hor64 dst imm =>
    .commit [(dst, .un (.hor64 imm) (.reg dst))] [] 1 (.jump (.un .add1 .pc))
  | .lddw dst lo =>
    .letLoad .neg .hasNextWord .pc
      (.gammaMux (.cmp .neWord (.bvar 0) (.const 0))
        (.letLoad .neg .readNextWord .pc
          (.commit [(dst, .un (.lddwCombine lo) (.bvar 0))] [] 1 (.jump (.un .add2 .pc))))
        (.commit [] [] 1 (.fault faultExecOverrun)))
  | .endian big dst bits =>
    .gammaMux (.cmp .endianValid (.const (zx32 bits)) (.const 0))
      (.commit [(dst, .un (.endian big bits) (.reg dst))] [] 1 (.jump (.un .add1 .pc)))
      (.commit [] [] 1 (.fault faultInvalidInstr))
  | .load sz dst src off =>
    let addrT : StepTerm svmV3Sig := .un (.sx16Add off) (.reg src)
    .letLoad .neg (.memCanLoad sz) addrT
      (.gammaMux (.cmp .neWord (.bvar 0) (.const 0))
        (.letLoad .pos (.memLoad sz) addrT
          (.commit [(dst, .bvar 0)] [] 1 (.jump (.un .add1 .pc))))
        (.commit [] [] 1 (.fault faultMemAccess)))
  | .store sz dst off src =>
    let addrT : StepTerm svmV3Sig := .un (.sx16Add off) (.reg dst)
    .letLoad .neg (.memCanStore sz) addrT
      (.gammaMux (.cmp .neWord (.bvar 0) (.const 0))
        (.commit [] [(.memStore sz, addrT, operandSxTerm src)] 1 (.jump (.un .add1 .pc)))
        (.commit [] [] 1 (.fault faultMemAccess)))
  | .ja off =>
    .commit [] [] 1 (.jump (.un (.jumpTarget off) .pc))
  | .jmp w c dst src off =>
    .gammaMux (.cmp (.cond w c) (.reg dst) (operandSxTerm src))
      (.commit [] [] 1 (.jump (.un (.jumpTarget off) .pc)))
      (.commit [] [] 1 (.jump (.un .add1 .pc)))
  | .call src imm =>
    .letLoad .neg (.callStatus src imm) .pc
      (.gammaMux (.cmp .eqWord (.bvar 0) (.const 1))
        (svmSyscallRegion (mkSyscallReq imm))
        (.gammaMux (.cmp .eqWord (.bvar 0) (.const 2))
          (.letLoad .neg (.callTarget src imm) .pc
            (.letLoad .neg .readStackBump .pc
              (.commit [(⟨10, by decide⟩, .bin .addRaw (.reg ⟨10, by decide⟩) (.bvar 0))]
                pushFrameStores 1 (.jump (.bvar 1)))))
          (.gammaMux (.cmp .eqWord (.bvar 0) (.const 3))
            (.commit [] [] 1 (.fault faultCallDepth))
            (.commit [] [] 1 (.fault faultUnsupportedInstr)))))
  | .callx dst src imm =>
    let immReg : SvmReg := ⟨imm.toNat % 16, Nat.mod_lt _ (by decide)⟩
    .letLoad .neg .callxCanPush .pc
      (.gammaMux (.cmp .neWord (.bvar 0) (.const 0))
        (.letLoad .neg .readStackBump .pc
          (.letLoad .neg .callxUsesSrc .pc
            (.gammaMux (.cmp .eqWord (.bvar 0) (.const 1))
              (callxWithCandRegion dst src imm false (.reg src))
              (.gammaMux (.cmp .eqWord (.bvar 0) (.const 2))
                (callxWithCandRegion dst src imm true
                  (if dst == ⟨10, by decide⟩ then .bin .addRaw (.reg ⟨10, by decide⟩) (.bvar 1)
                   else .reg dst))
                (callxWithCandRegion dst src imm true
                  (if immReg == ⟨10, by decide⟩ then .bin .addRaw (.reg ⟨10, by decide⟩) (.bvar 1)
                   else .reg immReg))))))
        (.commit [] [] 1 (.fault faultCallDepth)))
  | .exit =>
    .letLoad .neg .hasFrame .pc
      (.gammaMux (.cmp .eqWord (.bvar 0) (.const 0))
        (.commit [] [] 1 (.haltWord (.reg 0) UInt64.toNat))
        (.letLoad .neg (.topFrame .retPcPlus1) .pc
          (.letLoad .neg (.topFrame .r6) .pc
            (.letLoad .neg (.topFrame .r7) .pc
              (.letLoad .neg (.topFrame .r8) .pc
                (.letLoad .neg (.topFrame .r9) .pc
                  (.letLoad .neg (.topFrame .r10) .pc
                    (.commit
                      [(⟨6, by decide⟩, .bvar 4),
                       (⟨7, by decide⟩, .bvar 3),
                       (⟨8, by decide⟩, .bvar 2),
                       (⟨9, by decide⟩, .bvar 1),
                       (⟨10, by decide⟩, .bvar 0)]
                      [(.popFrame, .pc, .const 0)]
                      1 (.jump (.bvar 5))))))))))

private theorem decodeVersionTag_encode (v : SvmVersion) :
    decodeVersionTag (encodeVersionTag v) = v := by
  cases v <;> rfl

/-- Encode `SvmV3State` into `svmV3Sig.Val`. -/
@[expose] def svmV3Enc (s : SvmV3State) : svmV3Sig.Val where
  pc    := s.pc
  regs  := s.regs
  mem   := { mem := s.mem, frames := s.frames, prog := s.prog, scratchFrame := SvmFrame.zero }
  meter := s.cu

private theorem resolveCall_cases (p : SvmProgram) (pc depth : Nat) (src : SvmReg) (imm : UInt32) :
    match resolveCall p pc depth src imm with
    | .syscall req => req = mkSyscallReq imm
    | .internalCall _ => True
    | .fault code => code = faultCallDepth ∨ code = faultUnsupportedInstr := by
  generalize he : resolveCall p pc depth src imm = result
  unfold resolveCall at he
  split at he <;> grind

private theorem reg_version (v : SvmVersion) (w : SvmWidth) (op : SvmAluOp) (d a : UInt64)
    (h : (encodeVersionTag v == 2) = false) :
    svmAluEval v w op false d a = svmAluEval .v3 w op false d a := by
  cases v <;> first | rfl | (cases w <;> cases op <;> rfl) | contradiction

private theorem reg_version_two (v : SvmVersion) (h : (encodeVersionTag v == 2) = true) :
    v = .v2 := by
  cases v <;> first | rfl | contradiction

/-- Normalize the ALU's sole exceptional result once, independently of the
meter, operand source or decoded register numbers. -/
private theorem alu_spec (v : SvmVersion) (w : SvmWidth) (op : SvmAluOp)
    (imm : Bool) (d b : UInt64) :
    svmAluEval v w op imm d b =
      if (op == .div || op == .mod) && svmEvalPred (.divByZero w) d b then
        .error faultDivByZero
      else .ok (svmAluVal v w op imm d b) := by
  cases op <;> cases w <;> first
    | rfl
    | (cases h : (lo32 b == 0) <;>
         simp only [svmAluVal, svmAluEval, svmEvalPred, h] <;> rfl)
    | (cases h : (b == 0) <;>
         simp only [svmAluVal, svmAluEval, svmEvalPred, h] <;> rfl)

private theorem code_eq (a b : UInt64) : svmEvalPred .eqWord a b = (a == b) := rfl

private theorem alu_reg (v : SvmVersion) (w : SvmWidth) (op : SvmAluOp)
    (d b : UInt64) :
    svmAluVal v w op false d b =
      if encodeVersionTag v == 2 then svmAluVal .v2 w op false d b
      else svmAluVal .v3 w op false d b := by
  cases h : (encodeVersionTag v == 2) with
  | true => rw [reg_version_two v h]; rfl
  | false =>
    unfold svmAluVal
    rw [reg_version v w op d b h]
    rfl

private theorem iz32 (n : UInt32) : (n.toInt32 == 0) = (n == 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq]
  exact ⟨fun h => congrArg Int32.toUInt32 h, fun h => congrArg UInt32.toInt32 h⟩
private theorem iz64 (n : UInt64) : (n.toInt64 == 0) = (n == 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq]
  exact ⟨fun h => congrArg Int64.toUInt64 h, fun h => congrArg UInt64.toInt64 h⟩

private theorem runHash_preserves_prog (s : SvmV3State) (alg : SvmHash) (t : SvmV3State)
    (h : runHash alg s = .next t) : t.prog = s.prog := by
  unfold runHash at h
  split at h <;> split at h <;> cases h
  rfl

theorem SyscallHandler_preserves_prog (s : SvmV3State) (req : SvmSyscallReq) (t : SvmV3State)
    (h : SyscallHandler s req = .next t) : t.prog = s.prog := by
  unfold SyscallHandler at h
  split at h
  · exact runHash_preserves_prog _ _ _ h
  · exact runHash_preserves_prog _ _ _ h
  · cases h

private theorem hashRegion_sound (s : SvmV3State) (alg : SvmHash)
    (env : List UInt64) (commits : Nat) (safe : Bool) (ptes : List UInt64) :
    (if decide (1 ≤ s.cu) then runHash alg s else .fault faultOutOfMeter).mapState svmV3Enc =
    (evalStepRegionAux (svmV3Enc s) env [] 0 commits safe (svmHashRegion alg) ptes).1 := by
  cases hp : planHash s.prog.memCfg s.mem (s.regs 1) (s.regs 2) (s.regs 3) (some s.cu) with
  | invalid fee reads =>
    by_cases hc : fee + 1 ≤ s.cu
    · have h : 1 ≤ s.cu := by omega
      simp only [runHash, hp, svmHashRegion, evalStepRegionAux, evalCommitStores, evalTerm,
        id, svmV3Enc, svmBindLoad, svmEvalLoad, svmEvalPred, evalPred, listGetD, Nat.zero_add,
        Nat.add_zero, decide_eq_true hc, decide_eq_true h, ↓reduceIte]
      rfl
    · cases decide (1 ≤ s.cu) <;>
        simp only [runHash, hp, svmHashRegion, evalStepRegionAux, evalCommitStores, evalTerm,
          id, svmV3Enc, svmBindLoad, svmEvalLoad, svmEvalPred, evalPred, listGetD, Nat.zero_add,
          Nat.add_zero, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] <;> rfl
  | ready fee reads m out parts =>
    obtain ⟨_,hc,replay⟩ := planHash_ready_charge _ _ _ _ _ _ _ _ _ _ _ hp
    have h : 1 ≤ s.cu := by omega
    simp only [runHash, hp, replay, svmHashRegion, evalStepRegionAux, evalCommitStores, evalTerm,
      id, svmV3Enc, svmBindLoad, svmEvalLoad, svmEvalStore, svmEvalPred, evalPred, listGetD,
      Nat.zero_add, Nat.add_zero, decide_eq_true hc, decide_eq_true h, ↓reduceIte]
    rfl

private theorem syscallRegion_sound (s : SvmV3State) (req : SvmSyscallReq)
    (env : List UInt64) (commits : Nat) (safe : Bool) (ptes : List UInt64) :
    (if decide (1 ≤ s.cu) then SyscallHandler s req else .fault faultOutOfMeter).mapState svmV3Enc =
    (evalStepRegionAux (svmV3Enc s) env [] 0 commits safe (svmSyscallRegion req) ptes).1 := by
  unfold SyscallHandler svmSyscallRegion
  cases req.kind with
  | solKeccak256 => exact hashRegion_sound s .keccak256 env commits safe ptes
  | solBlake3 => exact hashRegion_sound s .blake3 env commits safe ptes
  | custom _ =>
    dsimp only [evalStepRegionAux, evalCommitStores, svmV3Enc]
    cases decide (1 ≤ s.cu) <;> rfl

set_option maxHeartbeats 1400000 in
private theorem svmV3Exec_sound (s : SvmV3State) (op : SvmInstr) :
    (svmV3RefExec s op).mapState svmV3Enc = (evalStepRegion (svmV3Sem op) (svmV3Enc s)).1 := by
  cases op with
  | alu w aop dst src =>
    cases src <;> cases hdiv : (aop == .div || aop == .mod) <;>
      simp only [svmV3RefExec, SvmOperand.isImm, SvmOperand.evalSx, svmV3Sem, operandSxTerm,
        evalStepRegion, evalStepRegionAux, evalCommitStores, evalTerm, evalPred, listGetD,
        svmV3Enc, svmEvalOp2, svmBindLoad, svmEvalLoad, code_eq, id, List.map, alu_spec,
        alu_reg s.prog.version, decodeVersionTag_encode, hdiv, Bool.false_eq_true, Bool.false_and,
        Bool.true_and, Nat.zero_add, Nat.add_zero, ↓reduceIte]
    all_goals
      repeat' first
        | rfl
        | (split <;> simp_all -failIfUnchanged only [↓reduceIte, Bool.false_eq_true,
             Except.ok.injEq, Except.error.injEq])
        | contradiction

  | pqr w pop dst src =>
    cases w <;> cases pop <;>
      simp only [svmV3RefExec, svmV3Sem, eval_pqrTerm, eval_sxTerm, eval_zxTerm,
        evalStepRegion, evalStepRegionAux, evalCommitStores, evalTerm, evalPred,
        svmV3Enc, svmEvalPred, id, List.map, svmPqrEval,
        signedDiv32, signedDiv64, iz32, iz64, Nat.zero_add, Nat.add_zero] <;>
      (repeat' first | rfl | contradiction | (split <;> simp_all -failIfUnchanged only [↓reduceIte, Bool.false_eq_true, Except.ok.injEq, Except.error.injEq]))
  | neg _ _ | hor64 _ _ | ja _ =>
    dsimp only [svmV3RefExec, svmV3Sem, evalStepRegion, evalStepRegionAux, evalCommitStores, svmV3Enc]
    cases decide (1 ≤ s.cu) <;> rfl
  | jmp w c dst src off =>
    cases src <;>
      dsimp only [svmV3RefExec, svmV3Sem, evalStepRegion, evalStepRegionAux, evalPred, evalTerm,
        svmEvalOp1, svmEvalOp2, svmBindLoad, svmEvalLoad, svmEvalStore, svmEvalPred, svmV3Enc, operandSxTerm, SvmOperand.evalSx, evalCommitStores] <;>
      (repeat' first | rfl | contradiction | (split <;> simp_all -failIfUnchanged only []))
  | endian big dst bits =>
    dsimp only [svmV3RefExec, svmV3Sem, evalStepRegion, evalStepRegionAux, evalPred, evalTerm,
      svmEvalOp1, svmEvalOp2, svmBindLoad, svmEvalLoad, svmEvalStore, svmEvalPred, svmV3Enc, zx32, evalCommitStores, List.map]
    simp only [UInt32.toNat_toUInt64, Nat.zero_add, Nat.add_zero]
    by_cases h16 : bits.toNat = 16
    · simp only [svmEndianEval, h16, beq_self_eq_true, Bool.true_or, ↓reduceIte]
      cases decide (1 ≤ s.cu) <;> rfl
    by_cases h32 : bits.toNat = 32
    · simp only [svmEndianEval, h32, beq_self_eq_true, Bool.or_true, Bool.true_or, ↓reduceIte]
      cases decide (1 ≤ s.cu) <;> rfl
    by_cases h64 : bits.toNat = 64
    · simp only [svmEndianEval, h64, beq_self_eq_true, Bool.or_true, ↓reduceIte]
      cases decide (1 ≤ s.cu) <;> rfl
    have herr : svmEndianEval big bits (s.regs dst) = .error faultInvalidInstr := by
      unfold svmEndianEval
      split <;> first | rfl | contradiction
    simp only [herr, beq_eq_false_iff_ne.mpr h16, beq_eq_false_iff_ne.mpr h32, beq_eq_false_iff_ne.mpr h64]
    cases decide (1 ≤ s.cu) <;> rfl
  | exit =>
    cases hf : s.frames <;> cases hm : decide (1 ≤ s.cu) <;>
      simp only [svmV3RefExec, svmV3Sem, evalStepRegion, evalStepRegionAux, evalCommitStores,
        svmV3Enc, svmBindLoad, svmEvalLoad, svmEvalStore, hf, hm, Nat.zero_add, Nat.add_zero, Bool.false_eq_true, ↓reduceIte] <;> rfl
  | lddw dst lo =>
    cases hw : s.prog.text[s.pc.toNat + 1]? <;> cases hm : decide (1 ≤ s.cu) <;>
      simp only [svmV3RefExec, svmV3Sem, evalStepRegion, evalStepRegionAux, evalCommitStores,
        evalTerm, id, svmV3Enc, svmEvalOp1, svmBindLoad, svmEvalLoad, hw, hm, Nat.zero_add, Nat.add_zero, Bool.false_eq_true, ↓reduceIte] <;> rfl
  | load sz dst src off =>
    cases ht : s.mem.translate s.prog.memCfg (s.regs src + sx16 off) sz.bytes false <;>
      cases hm : decide (1 ≤ s.cu) <;>
      simp only [svmV3RefExec, svmV3Sem, evalStepRegion, evalStepRegionAux, evalCommitStores,
        evalTerm, id, svmV3Enc, svmEvalOp1, svmBindLoad, svmEvalLoad, ht, hm, Nat.zero_add, Nat.add_zero, Bool.false_eq_true, ↓reduceIte] <;> rfl
  | store sz dst off src =>
    cases ht : (s.mem.growForWrite s.prog.memCfg (s.regs dst + sx16 off) sz.bytes).translate
          s.prog.memCfg (s.regs dst + sx16 off) sz.bytes true <;>
      cases src <;> cases hm : decide (1 ≤ s.cu) <;>
      simp only [svmV3RefExec, svmV3Sem, evalStepRegion, evalStepRegionAux, evalCommitStores,
        evalTerm, id, svmV3Enc, svmEvalOp1, svmBindLoad, svmEvalLoad, svmEvalStore, ht, hm, Nat.zero_add, Nat.add_zero, Bool.false_eq_true, ↓reduceIte] <;> rfl
  | call src imm =>
    have h := resolveCall_cases s.prog s.pc.toNat s.frames.length src imm
    cases hc : resolveCall s.prog s.pc.toNat s.frames.length src imm <;> rw [hc] at h
    case syscall req =>
      change req = _ at h
      subst req
      simp only [svmV3RefExec, svmV3Sem, evalStepRegion, evalStepRegionAux, evalTerm,
        id, svmV3Enc, svmBindLoad, svmEvalLoad, svmEvalPred, evalPred, listGetD, hc, Nat.zero_add, Nat.add_zero]
      apply syscallRegion_sound
    case' fault code => rcases h with rfl | rfl
    all_goals
      cases hm : decide (1 ≤ s.cu) <;>
        simp only [svmV3RefExec, svmV3Sem, evalStepRegion, evalStepRegionAux, evalCommitStores,
          evalTerm, id, svmV3Enc, svmBindLoad, svmEvalLoad, svmEvalStore, svmEvalPred, pushFrameStores, evalPred, listGetD, hc, hm, Nat.zero_add, Nat.add_zero, Bool.false_eq_true, ↓reduceIte] <;> rfl
  | callx dst src imm =>
    dsimp only [svmV3RefExec, svmV3Sem, evalStepRegion, evalStepRegionAux, evalCommitStores,
      callxWithCandRegion, evalTerm, evalPred, listGetD, svmV3Enc, svmEvalOp1, svmEvalOp2, svmBindLoad, svmEvalLoad, svmEvalStore, svmEvalPred, id, List.map]
    have htarget (regs : SvmReg → UInt64) :
        resolveCallxTarget s.prog regs dst src imm =
          callxTargetOfAddr s.prog (if s.prog.version.callxUsesSrcReg then regs src
            else if s.prog.version.callxUsesDstReg then regs dst
            else regs ⟨imm.toNat % 16, Nat.mod_lt _ (by decide)⟩) := rfl
    rw [htarget]
    by_cases hd : s.frames.length + 1 ≥ maxCallDepth
    · simp only [hd, ↓reduceIte]
      cases decide (1 ≤ s.cu) <;> rfl
    · cases hv : s.prog.version <;>
        simp [hd, SvmVersion.callxUsesSrcReg, SvmVersion.callxUsesDstReg, SvmVersion.geV3, setRegFn]
      all_goals
        simp only [apply_ite (evalTerm _ _), evalTerm, listGetD, svmEvalOp2, pushFrameStores,
          evalCommitStores, svmEvalStore, id]
        cases ht : callxTargetOfAddr s.prog _ <;> by_cases hm : 1 ≤ s.cu <;>
          simp [hm] <;> rfl

/-- The table refines the reference on every decoded operation, including the outer return. -/
@[expose] def svmV3Table : Aurora.Lift.Table svmV3Machine svmV3Sig where
  enc := svmV3Enc
  sem := svmV3Sem
  sound := by
    intro s op h
    change s.prog.instrAt s.pc.toNat = some op at h
    change (svmV3RefStep s).mapState svmV3Enc = _
    unfold svmV3RefStep
    rw [h]
    exact svmV3Exec_sound s op

/-- Total table dispatch, including the failures outside the successful-fetch premise of Table.sound. -/
@[expose] def svmV3FetchRegion (s : SvmV3State) : StepRegion svmV3Sig SvmSyscallReq :=
  match svmV3Machine.fetch s with
  | some op => svmV3Table.sem op
  | none => .commit [] [] 1 (.fault
      (if s.pc.toNat < s.prog.text.size then faultUnsupportedInstr else faultExecutionOverrun))

theorem svmV3_fetch_region_sound (s : SvmV3State) :
    (svmV3RefStep s).mapState svmV3Enc = (evalStepRegion (svmV3FetchRegion s) (svmV3Enc s)).1 := by
  unfold svmV3FetchRegion
  cases hf : svmV3Machine.fetch s with
  | some op => exact svmV3Table.sound s op hf
  | none =>
    change s.prog.instrAt s.pc.toNat = none at hf
    unfold svmV3RefStep
    rw [hf]
    dsimp only [evalStepRegion, evalStepRegionAux, evalCommitStores, svmV3Enc]
    cases decide (1 ≤ s.cu) <;> rfl

theorem svmV3_table_exit_depth0_returns_r0 (s : SvmV3State) (hFr : s.frames = []) (hCu : 1 ≤ s.cu) :
    (evalStepRegion (svmV3Table.sem .exit) (svmV3Enc s)).1 =
      .halted (svmV3Enc { s with cu := s.cu - 1 }) (s.regs 0).toNat := by
  change (evalStepRegion (svmV3Sem .exit) (svmV3Enc s)).1 = _
  rw [← svmV3Exec_sound, svmV3_exit_depth0_returns_r0 s hFr hCu]
  rfl


/-- One decoded instruction on every machine state, including every registered
syscall, refines the matching reflected step. -/
theorem svmV3_table_refines_ref (s : SvmV3State) (op : SvmInstr) :
    (svmV3RefExec s op).mapState svmV3Enc = (evalStepRegion (svmV3Table.sem op) (svmV3Enc s)).1 :=
  svmV3Exec_sound s op


open Aurora.Exec.KeccakDuplexMerkle

private theorem syscall_success (s : SvmV3State) (key : UInt32) (alg : SvmHash)
    (fee : Nat) (reads : List (UInt64 × Nat)) (m : SvmMemory) (out : SvmLoc)
    (parts : List (SvmLoc × Nat))
    (hFetch : s.prog.instrAt s.pc.toNat = some (.call 0 key))
    (hReg : s.prog.isSyscall key = true)
    (hAlg : SyscallHandler s (mkSyscallReq key) = runHash alg s)
    (hPlan : planHash s.prog.memCfg s.mem (s.regs 1) (s.regs 2) (s.regs 3) (some s.cu) =
      .ready fee reads m out parts) :
    let t := { s with
      pc := s.pc + 1, regs := setRegFn s.regs 0 0,
      cu := s.cu - (hashCharge (s.regs 2) parts + 1), mem := writeDigest m out (alg.digest (hashMessage m parts)) }
    svmV3RefStep s = .next t ∧
      (evalStepRegion (svmV3FetchRegion s) (svmV3Enc s)).1 = .next (svmV3Enc t) := by
  obtain ⟨hFee,hCu,_⟩ := planHash_ready_charge _ _ _ _ _ _ _ _ _ _ _ hPlan
  rw [← hFee]
  have hResolve : resolveCall s.prog s.pc.toNat s.frames.length 0 key =
      .syscall (mkSyscallReq key) := by
    unfold resolveCall
    rw [hReg]
    cases s.prog.version.staticSyscalls <;> rfl
  have h : 1 ≤ s.cu := by omega
  intro t
  have hs : svmV3RefStep s = .next t := by
    simp only [svmV3RefStep, hFetch, svmV3RefExec, decide_eq_true h, ↓reduceIte,
      hResolve, hAlg, runHash, hPlan, decide_eq_true hCu]
    rfl
  exact ⟨hs, (svmV3_fetch_region_sound s).symm.trans (congrArg (IsaStepOutcome.mapState svmV3Enc) hs)⟩

/-- Every decoded, registered Keccak call with a valid descriptor walk and
sufficient CU writes Keccak-256 of the concatenation in little-endian lane order. -/
theorem svmV3_sol_keccak256_exec_sound (s : SvmV3State)
    (fee : Nat) (reads : List (UInt64 × Nat)) (m : SvmMemory) (out : SvmLoc)
    (parts : List (SvmLoc × Nat))
    (hFetch : s.prog.instrAt s.pc.toNat = some (.call 0 syscallKeyKeccak256))
    (hReg : s.prog.isSyscall syscallKeyKeccak256 = true)
    (hPlan : planHash s.prog.memCfg s.mem (s.regs 1) (s.regs 2) (s.regs 3) (some s.cu) =
      .ready fee reads m out parts) :
    let t := { s with
      pc := s.pc + 1, regs := setRegFn s.regs 0 0, cu := s.cu - (hashCharge (s.regs 2) parts + 1),
      mem := writeDigest m out (hash256ToBytes (keccak256Bytes (hashMessage m parts))) }
    svmV3RefStep s = .next t ∧
      (evalStepRegion (svmV3FetchRegion s) (svmV3Enc s)).1 = .next (svmV3Enc t) :=
  syscall_success s syscallKeyKeccak256 .keccak256 fee reads m out parts hFetch hReg rfl hPlan

/-- BLAKE3 uses precisely the same ABI, status and CU accounting. -/
theorem svmV3_sol_blake3_exec_sound (s : SvmV3State)
    (fee : Nat) (reads : List (UInt64 × Nat)) (m : SvmMemory) (out : SvmLoc)
    (parts : List (SvmLoc × Nat))
    (hFetch : s.prog.instrAt s.pc.toNat = some (.call 0 syscallKeyBlake3))
    (hReg : s.prog.isSyscall syscallKeyBlake3 = true)
    (hPlan : planHash s.prog.memCfg s.mem (s.regs 1) (s.regs 2) (s.regs 3) (some s.cu) =
      .ready fee reads m out parts) :
    let t := { s with
      pc := s.pc + 1, regs := setRegFn s.regs 0 0, cu := s.cu - (hashCharge (s.regs 2) parts + 1),
      mem := writeDigest m out (blake3Hash (hashMessage m parts)) }
    svmV3RefStep s = .next t ∧
      (evalStepRegion (svmV3FetchRegion s) (svmV3Enc s)).1 = .next (svmV3Enc t) :=
  syscall_success s syscallKeyBlake3 .blake3 fee reads m out parts hFetch hReg rfl hPlan

end Aurora.Mounts.SvmMount

end
