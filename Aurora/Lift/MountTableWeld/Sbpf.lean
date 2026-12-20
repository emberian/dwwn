module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lift.MountTableWeld.SbpfHash

set_option autoImplicit false

@[expose] public section

namespace Aurora.Lift.MountTableWeld.Sbpf

open Aurora.Mounts.SvmMount

/-! ## From the eight compact instructions to the mounted v3 interpreter

Absolute targets in the compact table correspond to checked PC-relative
operands in the mount. The compact CALL saves the resume PC, while v3
saves the call site. Subtract in the word ring so a return to zero works.
The 11 architectural registers are unchanged by extension to 16 slots.
-/

def reg (r : Fin 11) : SvmReg := ⟨r.val, Nat.lt_trans r.isLt (by decide)⟩

def regs (rs : Fin 11 → UInt64) (r : SvmReg) : UInt64 :=
  if h : r.val < 11 then rs ⟨r.val,h⟩ else 0

theorem regs_read (rs : Fin 11 → UInt64) (r : Fin 11) : regs rs (reg r) = rs r := by
  exact dite_eq_left r.isLt

private theorem regs_cons (rs : Fin 11 → UInt64) (r : Fin 11) (v : UInt64)
    (ws : List (Fin 11 × UInt64)) :
    regs (updateRegs svmSbpfSig rs ((r,v) :: ws)) =
      setRegFn (regs (updateRegs svmSbpfSig rs ws)) (reg r) v := by
  funext q
  unfold regs setRegFn reg
  split
  · rename_i h
    simp only [h, ↓reduceDIte, updateRegs, svmSbpfSig, decide_eq_true_eq, Fin.ext_iff]
  · rename_i h
    have hn : q.val ≠ r.val := fun he => h (he.symm ▸ r.isLt)
    simp only [decide_eq_true_eq, Fin.ext_iff, hn, h, ↓reduceDIte, ↓reduceIte]

def frame (f : Aurora.Lift.SvmFrame) : Aurora.Mounts.SvmMount.SvmFrame :=
  ⟨f.savedR6, f.savedR7, f.savedR8, f.savedR9, f.framePtr, (UInt64.ofNat f.retPc - 1).toNat⟩

theorem frame_resume (f : Aurora.Lift.SvmFrame) :
    UInt64.ofNat ((frame f).retPc + 1) = UInt64.ofNat f.retPc := by
  rw [frame, UInt64.ofNat_add, UInt64.ofNat_toNat]
  exact UInt64.sub_add_cancel _ _

abbrev embed (s : SvmState) (p : SvmProgram) (m : SvmMemory) : SvmV3State where
  regs := regs s.regs
  pc := UInt64.ofNat s.pc
  frames := s.callFrames.map frame
  mem := m
  cu := s.cuMeter
  prog := p

def message (s : SvmState) :=
  (descriptors s.mem (s.regs 1) (s.regs 2)).flatMap (sliceBytes s.mem)

abbrev charge (s : SvmState) := 85 + fees (descriptors s.mem (s.regs 1) (s.regs 2))

/-- An instruction pairing determines **both** output memories. A scalar
load/store costs two compact cycles against one v3 CU, so the post-state
comparison credits one CU there. No adjustment for calls or hash operations. -/
inductive Row (s : SvmState) (p : SvmProgram) (m : SvmMemory) :
    SbpfOp → SvmInstr → SvmRegions → SvmMemory → Nat → Prop where
  | add (d a) : Row s p m (.add64 d a) (.alu .w64 .add (reg d) (.reg (reg a))) s.mem m 0
  | xor (d a) : Row s p m (.xor64 d a) (.alu .w64 .xor (reg d) (.reg (reg a))) s.mem m 0
  | load (d a) (off : UInt16) (l : SvmLoc)
      (budget : 2 ≤ s.cuMeter)
      (ok : svmReadable (s.regs a + sx16 off).toNat 8 = true)
      (mapped : m.translate p.memCfg (s.regs a + sx16 off) 8 false = some l)
      (word : svmReadDw s.mem (s.regs a + sx16 off).toNat = m.load l 8) :
      Row s p m (.ldxdw d a (sx16 off).toNat) (.load .q (reg d) (reg a) off) s.mem m 1
  | store (d a) (off : UInt16) (l : SvmLoc)
      (budget : 2 ≤ s.cuMeter)
      (ok : svmWritable (s.regs d + sx16 off).toNat 8 = true)
      (mapped : (m.growForWrite p.memCfg (s.regs d + sx16 off) 8).translate
        p.memCfg (s.regs d + sx16 off) 8 true = some l) :
      Row s p m (.stxdw d a (sx16 off).toNat) (.store .q (reg d) off (.reg (reg a)))
        (svmWriteDw s.mem (s.regs d + sx16 off).toNat (s.regs a))
        ((m.growForWrite p.memCfg (s.regs d + sx16 off) 8).store l 8 (s.regs a)) 1
  | jeq (a b) (off : UInt16) :
      Row s p m (.jeq a b (svmJumpTarget (UInt64.ofNat s.pc).toNat off))
        (.jmp .w64 .eq (reg a) (.reg (reg b)) off) s.mem m 0
  | call (target : Nat) (imm : UInt32)
      (rel : ((UInt64.ofNat s.pc).toNat : Int) + imm.toInt32.toInt + 1 = target)
      (inside : target < p.text.size) :
      Row s p m (.callFrame target) (.call 1 imm) s.mem m 0
  | exit : Row s p m .exit .exit s.mem m 0
  | hash (alg : SvmHash) (out : SvmLoc)
      (registered : p.isSyscall (key alg) = true)
      (buf : Buffers s.mem p.memCfg m (s.regs 1) (s.regs 2) (s.regs 3) out) :
      Row s p m (.syscallMurmur3 (key alg)) (.call 0 (key alg))
        (svmWriteBytes s.mem (s.regs 3).toNat (digest alg (message s)).data.toList)
        (writeDigest (m.growForWrite p.memCfg (s.regs 3) 32) out (digest alg (message s))) 0

/-- Next and halted states agree on all registers, the PC, every frame,
and the specified memory effect. Faults agree on their precise tag. -/
def Agree (p : SvmProgram) (r : SvmRegions) (m : SvmMemory) (credit : Nat)
    (c : IsaStepOutcome SvmState Unit) (v : IsaStepOutcome SvmV3State SvmSyscallReq) : Prop :=
  match c with
  | .next t => t.mem = r ∧ v = .next { embed t p m with cu := t.cuMeter + credit }
  | .halted t code => t.mem = r ∧ v = .halted { embed t p m with cu := t.cuMeter + credit } code
  | .fault tag => v = .fault tag
  | .envCall .. => False

private theorem relative_call {s : SvmState} {p : SvmProgram} {target : Nat} {imm : UInt32}
    (v3 : p.version = .v3)
    (rel : ((UInt64.ofNat s.pc).toNat : Int) + imm.toInt32.toInt + 1 = target)
    (inside : target < p.text.size) :
    resolveCall p (UInt64.ofNat s.pc).toNat (s.callFrames.map frame).length 1 imm =
      if decide (s.callFrames.length + 1 < svmMaxCallDepth) then .internalCall target
      else .fault faultCallDepth := by
  have hneg : ¬ (target : Int) < 0 := by omega
  have hbound : ¬ (target : Int) ≥ (p.text.size : Int) := by omega
  simp only [resolveCall, v3, SvmVersion.staticSyscalls, SvmVersion.geV3, ↓reduceIte,
    rel, decide_eq_false hneg, decide_eq_false hbound, List.length_map, Int.toNat_natCast]
  by_cases hd : s.callFrames.length + 1 < svmMaxCallDepth
  · have hn : ¬s.callFrames.length + 1 ≥ maxCallDepth := Nat.not_le_of_lt hd
    rw [decide_eq_true hd]
    simp only [hn, ↓reduceIte]
    rfl
  · have hn : s.callFrames.length + 1 ≥ maxCallDepth := Nat.le_of_not_gt hd
    rw [decide_eq_false hd]
    simp only [hn, ↓reduceIte]
    rfl

private theorem hash_exec (s : SvmState) (p : SvmProgram) (m : SvmMemory) (alg : SvmHash)
    (out : SvmLoc) (registered : p.isSyscall (key alg) = true)
    (buf : Buffers s.mem p.memCfg m (s.regs 1) (s.regs 2) (s.regs 3) out) :
    svmV3RefExec (embed s p m) (.call 0 (key alg)) =
      if decide (charge s + 1 ≤ s.cuMeter) then .next { embed s p m with
        regs := setRegFn (regs s.regs) 0 0
        pc := UInt64.ofNat s.pc + 1
        mem := writeDigest (m.growForWrite p.memCfg (s.regs 3) 32) out (digest alg (message s))
        cu := s.cuMeter - (charge s + 1) }
      else .fault faultOutOfMeter := by
  have hres : resolveCall p (UInt64.ofNat s.pc).toNat (s.callFrames.map frame).length 0
      (key alg) = .syscall (mkSyscallReq (key alg)) := by
    unfold resolveCall
    rw [registered]
    cases p.version.staticSyscalls <;> rfl
  have hs : SyscallHandler (embed s p m) (mkSyscallReq (key alg)) =
      runHash alg (embed s p m) := by cases alg <;> rfl
  by_cases hcu : 1 ≤ s.cuMeter
  case neg =>
    have hshort : ¬ charge s + 1 ≤ s.cuMeter := by omega
    simp only [svmV3RefExec, decide_eq_false hcu, decide_eq_false hshort,
      Bool.false_eq_true, ↓reduceIte]
  unfold svmV3RefExec
  dsimp only [embed] at hs ⊢
  rw [decide_eq_true hcu, ite_eq_left rfl, hres]
  dsimp only
  rw [hs, runHash]
  have hr1 : regs s.regs 1 = s.regs 1 := rfl
  have hr2 : regs s.regs 2 = s.regs 2 := rfl
  have hr3 : regs s.regs 3 = s.regs 3 := rfl
  by_cases paid : charge s + 1 ≤ s.cuMeter
  · obtain ⟨rs, qs, plan, msg⟩ := buf.plan s.cuMeter paid
    let m' := m.growForWrite p.memCfg (s.regs 3) 32
    have hm : hashMessage m' qs = ByteArray.mk (message s).toArray := by
      apply ByteArray.ext
      exact Array.toList_inj.mp (msg.trans List.toList_toArray.symm)
    simp only [hr1, hr2, hr3, plan, decide_eq_true paid, ↓reduceIte]
    rw [hm]
    rfl
  · obtain ⟨fee, rs, plan, hfee⟩ := buf.exhausted s.cuMeter paid
    simp only [hr1, hr2, hr3, plan, decide_eq_false paid, decide_eq_false hfee,
      Bool.false_eq_true, ↓reduceIte]

theorem Row.step {s : SvmState} {p : SvmProgram} {m m' : SvmMemory}
    {op instr r credit} (h : Row s p m op instr r m' credit)
    (v3 : p.version = .v3) (hf : s.code s.pc = some op) :
    Agree p r m' credit (svmSbpfRefStep s) (svmV3RefExec (embed s p m) instr) := by
  unfold svmSbpfRefStep
  rw [hf]
  cases h with
  | add d a | xor d a => as_aux_lemma =>
    cases hc : decide (1 ≤ s.cuMeter) <;>
      simp only [svmV3RefExec, hc, Bool.false_eq_true, ↓reduceIte, Agree,
        SvmOperand.evalSx, svmAluEval, regs_read, UInt64.ofNat_toNat,
        true_and] <;> rw [regs_cons] <;> rfl
  | load d a off l budget ok mapped word => as_aux_lemma =>
    have hc : 1 ≤ s.cuMeter := by omega
    have fee : s.cuMeter - 2 + 1 = s.cuMeter - 1 := by omega
    simp only [svmV3RefExec, decide_eq_true hc, ↓reduceIte, SvmMemSz.bytes,
      regs_read, UInt64.ofNat_toNat, ok, mapped, word, decide_eq_true budget,
      Agree, fee, true_and]
    rw [regs_cons]
    rfl
  | store d a off l budget ok mapped => as_aux_lemma =>
    have hc : 1 ≤ s.cuMeter := by omega
    have fee : s.cuMeter - 2 + 1 = s.cuMeter - 1 := by omega
    simp only [svmV3RefExec, decide_eq_true hc, ↓reduceIte, SvmMemSz.bytes,
      SvmOperand.evalSx, regs_read, UInt64.ofNat_toNat, ok, mapped, decide_eq_true budget,
      Agree, fee, true_and]
  | jeq a b off => as_aux_lemma =>
    cases hc : decide (1 ≤ s.cuMeter) <;> by_cases he : s.regs a = s.regs b <;>
      simp only [svmV3RefExec, hc, Bool.false_eq_true, ↓reduceIte,
        SvmOperand.evalSx, svmCondEval, svmCondEval64, regs_read,
        decide_eq_true_eq, UInt64.toNat_inj, beq_iff_eq, he, Agree,
        UInt64.ofNat_toNat, true_and] <;> rfl
  | call target imm rel inside => as_aux_lemma =>
    have resolved := relative_call v3 rel inside
    have bump : p.stackBump = 4096 := by
      rw [SvmProgram.stackBump, SvmProgram.stackGaps, v3]
      rfl
    cases hc : decide (1 ≤ s.cuMeter) <;>
      cases hd : decide (s.callFrames.length + 1 < svmMaxCallDepth) <;>
      simp only [svmV3RefExec, resolved, hc, hd, Bool.false_eq_true, ↓reduceIte,
        Agree, List.map_cons, frame, UInt64.ofNat_toNat, UInt64.add_sub_cancel,
        bump, true_and] <;> rw [regs_cons] <;> rfl
  | exit => as_aux_lemma =>
    cases hfs : s.callFrames <;> cases hc : decide (1 ≤ s.cuMeter) <;>
      simp only [svmV3RefExec, hfs, List.map_nil, List.map_cons, hc,
        Bool.false_eq_true, ↓reduceIte, Agree, frame_resume, UInt64.ofNat_toNat,
        true_and] <;> (repeat' rw [regs_cons]) <;> rfl
  | hash alg out registered buf => as_aux_lemma =>
    have hk : Aurora.Lift.pchashInverse (key alg) = some (syscall alg) := by
      cases alg <;> rfl
    rw [hash_exec s p m alg out registered buf]
    simp only [hk, buf.compact alg, Nat.add_comm 1, message]
    cases decide (85 + fees (descriptors s.mem (s.regs 1) (s.regs 2)) + 1 ≤ s.cuMeter) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Agree, UInt64.ofNat_toNat, true_and]
    rw [regs_cons]
    rfl

/-- The same relation on the public reflected tables. Both valuations
come from the actual steps, including halts and metering/depth faults. -/
theorem Row.tables {s : SvmState} {p : SvmProgram} {m m' : SvmMemory}
    {op instr r credit} (h : Row s p m op instr r m' credit)
    (v3 : p.version = .v3) (hf : s.code s.pc = some op)
    (word : p.instrAt (UInt64.ofNat s.pc).toNat = some instr) :
    let v := embed s p m
    Agree p r m' credit (svmSbpfMachine.step s) (svmV3Machine.step v) ∧
    (evalStepRegion (svmSbpfTable.sem op) (svmSbpfTable.enc s)).1 =
      (svmSbpfMachine.step s).mapState svmSbpfTable.enc ∧
    (evalStepRegion (svmV3Table.sem instr) (svmV3Table.enc v)).1 =
      (svmV3Machine.step v).mapState svmV3Table.enc := by
  intro v
  refine ⟨?_, (svmSbpfTable.sound s op hf).symm, (svmV3Table.sound v instr word).symm⟩
  have hw : v.prog.instrAt v.pc.toNat = some instr := word
  change Agree _ _ _ _ _ (svmV3RefStep v)
  rw [svmV3RefStep, hw]
  exact h.step v3 hf

/-- The call-depth boundary transfers from the compact theorem to a
decoded mounted program. Zero CU still wins over a full stack. -/
theorem mounted_call_depth_iff (s : SvmState) (p : SvmProgram) (m : SvmMemory)
    (target : Nat) (imm : UInt32) (v3 : p.version = .v3)
    (hf : s.code s.pc = some (.callFrame target))
    (word : p.instrAt (UInt64.ofNat s.pc).toNat = some (.call 1 imm))
    (rel : ((UInt64.ofNat s.pc).toNat : Int) + imm.toInt32.toInt + 1 = target)
    (inside : target < p.text.size) :
    (evalStepRegion (svmV3Table.sem (.call 1 imm)) (svmV3Table.enc (embed s p m))).1 =
        .fault faultCallDepth ↔ 1 ≤ s.cuMeter ∧ 64 ≤ s.callFrames.length + 1 := by
  have row : Row s p m (.callFrame target) (.call 1 imm) s.mem m 0 :=
    .call target imm rel inside
  obtain ⟨agree,c,v⟩ := row.tables v3 hf word
  have boundary := svmSbpf_call_depth_fault_iff s target hf
  rw [c, svmMaxCallDepth] at boundary
  rw [v, ← boundary]
  cases hc : svmSbpfMachine.step s <;> rw [hc] at agree
  · rw [agree.2]; simp only [IsaStepOutcome.mapState, reduceCtorEq]
  · exact False.elim agree
  · rw [agree.2]; simp only [IsaStepOutcome.mapState, reduceCtorEq]
  · rw [agree]; simp only [IsaStepOutcome.mapState, IsaStepOutcome.fault.injEq]

/-- Two slices `ab` and `c`. The destination overwrites both sources.
The descriptor vector lies on the stack and the bytes lie on the heap. -/
def aliasState : SvmState where
  regs r := match r.val with
    | 1 => 0x200000000
    | 2 => 2
    | 3 => 0x300000000
    | _ => 9
  mem r i := match r, i with
    | 2, 0 => 0x300000000
    | 2, 8 => 2
    | 2, 16 => 0x300000002
    | 2, 24 => 1
    | 3, 0 => 0x636261
    | _, _ => 0
  pc := 0
  code := fun _ => some (.syscallMurmur3 0x174c5122)
  callFrames := []
  cuMeter := 106

def aliasMemory : SvmMemory :=
  { SvmMemory.empty with
    stack := ⟨#[0,0,0,0,3,0,0,0, 2,0,0,0,0,0,0,0,
                2,0,0,0,3,0,0,0, 1,0,0,0,0,0,0,0]⟩
    heap := ByteArray.mk #[0x61,0x62,0x63] ++ zeroBytes 29 }

def aliasProgram : SvmProgram :=
  { text := #[RawSvmInstr.toWord ⟨0x85, 0, 0, 0, 0x174c5122⟩] }

theorem aliasSlices :
    SliceView aliasState.mem aliasProgram.memCfg aliasMemory aliasMemory.stack 0
      (descriptors aliasState.mem (aliasState.regs 1) (aliasState.regs 2)) :=
  ⟨rfl,rfl,(fun _ => ⟨rfl,by decide,⟨.heap,0⟩,rfl,rfl⟩),
    rfl,rfl,(fun _ => ⟨rfl,by decide,⟨.heap,2⟩,rfl,rfl⟩),by trivial⟩

theorem aliasBuffers :
    Buffers aliasState.mem aliasProgram.memCfg aliasMemory (aliasState.regs 1)
      (aliasState.regs 2) (aliasState.regs 3) ⟨.heap,0⟩ :=
  ⟨by decide, rfl, rfl, fun _ => ⟨rfl,rfl,⟨.stack,0⟩,rfl,rfl,aliasSlices⟩⟩

def aliasDigest := digest .blake3 [0x61,0x62,0x63]

theorem aliasRow :
    Row aliasState aliasProgram aliasMemory (.syscallMurmur3 0x174c5122) (.call 0 0x174c5122)
      (svmWriteBytes aliasState.mem 0x300000000 aliasDigest.data.toList)
      (writeDigest aliasMemory ⟨.heap,0⟩ aliasDigest) 0 :=
  .hash .blake3 ⟨.heap,0⟩ rfl aliasBuffers

/-- A real decoded CALL and both reflected tables exhaust 106 CU. The
first and last words in both destinations match BLAKE3("abc"). -/
theorem blake3_alias_witness :
    let v := embed aliasState aliasProgram aliasMemory
    match (evalStepRegion (svmSbpfTable.sem (.syscallMurmur3 0x174c5122))
        (svmSbpfTable.enc aliasState)).1,
        (evalStepRegion (svmV3Table.sem (.call 0 0x174c5122)) (svmV3Table.enc v)).1 with
    | .next c, .next t =>
      c.meter = 0 ∧ t.meter = 0 ∧ c.regs 0 = 0 ∧ t.regs 0 = 0 ∧
      c.mem.regions 3 0 = 0x33514638acb33764 ∧ c.mem.regions 3 24 = 0x859dbdd56c9c35fd ∧
      loadLE64 t.mem.mem.heap 0 8 = 0x33514638acb33764 ∧
      loadLE64 t.mem.mem.heap 24 8 = 0x859dbdd56c9c35fd
    | _, _ => False := by
  obtain ⟨agree,c,t⟩ := aliasRow.tables rfl rfl rfl
  let res := { aliasState with
    regs := updateRegs svmSbpfSig aliasState.regs [(0,0)]
    pc := 1, cuMeter := 0
    mem := svmWriteBytes aliasState.mem 0x300000000 aliasDigest.data.toList }
  have hc : svmSbpfMachine.step aliasState = .next res := by
    change svmSbpfRefStep aliasState = _
    have walk := aliasBuffers.compact .blake3
    unfold svmSbpfRefStep
    rw [show aliasState.code aliasState.pc = some (.syscallMurmur3 (key .blake3)) by rfl]
    simp only [show Aurora.Lift.pchashInverse (key .blake3) = some (syscall .blake3) by rfl,
      walk]
    rfl
  rw [hc] at agree
  change _ ∧ _ at agree
  dsimp only
  rw [c, t, hc, agree.2]
  dsimp only [IsaStepOutcome.mapState, res, aliasDigest, digest, SvmHash.digest, blake3Hash]
  rw [Aurora.Exec.Blake3.blake3_abc]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Aurora.Lift.MountTableWeld.Sbpf

end
