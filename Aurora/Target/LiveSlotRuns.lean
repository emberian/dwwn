module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.SbpfV3Core

/-!
Continuation rules for the word stream installed by `runMountedSbpf`. The prefix
fixes the fetch address and the suffix is arbitrary. Each rule keeps the entire
image, the read-only input and the remaining meter in the continuation.
-/

set_option autoImplicit false

public section
namespace Aurora.Target.SbpfV3

open Aurora.Mounts.SvmMount

abbrev Regs := SvmReg → UInt64

@[expose] def slotMem (xs : List UInt64) (b : ByteArray) : SvmMemory :=
  let data := ByteArray.mk (xs.flatMap wordToBytesLE).toArray
  { SvmMemory.empty with stack := b, inputs := #[{
      vaddrOffset := 0, data, addressSpaceReserved := data.size, writable := false }] }

@[expose] def slotState (xs : List UInt64) (text : Array UInt64) (pc : UInt64) (cu : Nat)
    (r : Regs) (b : ByteArray) : SvmV3State :=
  { prog := { text }, regs := r, pc, frames := [], cu, mem := slotMem xs b }

/-- A block can be bypassed in any enclosing image if we advance the PC by
its length and deduct the actual number of instructions executed. A taken
branch can consume less fuel than the length. -/
@[expose] def Runs (xs : List UInt64) (code : List SbpfInsn) (r : Regs) (b : ByteArray)
    (r' : Regs) (b' : ByteArray) : Prop :=
  ∀ (pre post : List SbpfInsn) (fuel cu : Nat),
    pre.length + code.length ≤ 1400000 → code.length ≤ fuel → code.length ≤ cu →
    let text := ((pre ++ code ++ post).map encodeInsnWord).toArray
    ∃ used, used ≤ code.length ∧
      runSvmToExit fuel (slotState xs text (UInt64.ofNat pre.length) cu r b) =
      runSvmToExit (fuel - used)
        (slotState xs text (UInt64.ofNat (pre.length + code.length)) (cu - used) r' b')

theorem runsNil (xs : List UInt64) (r : Regs) (b : ByteArray) : Runs xs [] r b r b :=
  fun _ _ _ _ _ _ _ => ⟨0, Nat.le_refl _, rfl⟩

private theorem reserve {cost used rest limit : Nat}
    (used_le : used ≤ cost) (fits : cost + rest ≤ limit) : rest ≤ limit - used := by
  apply Nat.le_sub_of_add_le
  rw [Nat.add_comm]
  exact Nat.le_trans (Nat.add_le_add_right used_le _) fits

theorem Runs.append {xs : List UInt64} {code₁ code₂ : List SbpfInsn}
    {r r₁ r₂ : Regs} {b b₁ b₂ : ByteArray}
    (h₁ : Runs xs code₁ r b r₁ b₁) (h₂ : Runs xs code₂ r₁ b₁ r₂ b₂) :
    Runs xs (code₁ ++ code₂) r b r₂ b₂ := by
  intro pre post fuel cu hp hf hc
  simp only [List.length_append] at hp hf hc
  have hw := Nat.le_add_right code₁.length code₂.length
  obtain ⟨k, hk, e₁⟩ := h₁ pre (code₂ ++ post) fuel cu
    (Nat.le_trans (Nat.add_le_add_left hw _) hp) (Nat.le_trans hw hf) (Nat.le_trans hw hc)
  obtain ⟨l, hl, e₂⟩ := h₂ (pre ++ code₁) post (fuel - k) (cu - k)
    (by rw [List.length_append, Nat.add_assoc]; exact hp) (reserve hk hf) (reserve hk hc)
  refine ⟨k + l, by rw [List.length_append]; exact Nat.add_le_add hk hl, ?_⟩
  simp only [List.append_assoc, List.length_append, Nat.add_assoc, Nat.sub_sub] at e₁ e₂ ⊢
  exact e₁.trans e₂

private theorem fetchSlot (xs : List UInt64) (r : Regs) (b : ByteArray)
    (pre post : List SbpfInsn) (i : SbpfInsn) (cu : Nat)
    (hp : pre.length ≤ 1400000) (d : SvmInstr)
    (hd : decodeSvmV3 (encodeInsnWord i) = some d) :
    let text := ((pre ++ i :: post).map encodeInsnWord).toArray
    let s := slotState xs text (UInt64.ofNat pre.length) cu r b
    svmV3Machine.step s = svmV3RefExec s d := by
  intro text s
  have hpc : s.pc.toNat = pre.length :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hp (by decide))
  have fetch : text[pre.length]? = some (encodeInsnWord i) := by
    rw [show text = ((pre ++ i :: post).map encodeInsnWord).toArray from rfl,
      List.getElem?_toArray, List.getElem?_map,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have h : s.prog.instrAt s.pc.toNat = some d := by
    rw [hpc, SvmProgram.instrAt, show s.prog.text = text from rfl, fetch]
    exact hd
  change svmV3RefStep s = _
  rw [svmV3RefStep, h]

/-- One successful fetch can also skip the rest of its block. -/
theorem runsSkip {xs : List UInt64} {i : SbpfInsn} {skip : List SbpfInsn}
    {r r' : Regs} {b b' : ByteArray}
    (d : SvmInstr) (hd : decodeSvmV3 (encodeInsnWord i) = some d)
    (he : ∀ (text : Array UInt64) (pc : UInt64) (cu : Nat),
      svmV3RefExec (slotState xs text pc (cu + 1) r b) d =
        .next (slotState xs text (pc + UInt64.ofNat (skip.length + 1)) cu r' b')) :
    Runs xs (i :: skip) r b r' b' := by
  intro pre post fuel cu hp hf hc
  cases fuel with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hf)
  | succ f =>
    cases cu with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hc)
    | succ c =>
      refine ⟨1, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
      have step := fetchSlot xs r b pre (skip ++ post) i (c + 1)
        (Nat.le_trans (Nat.le_add_right _ _) hp) d hd
      simp only [List.append_assoc, List.cons_append, List.length_cons, Nat.succ_sub_one]
      rw [runSvmToExit_succ, step, he, UInt64.ofNat_add pre.length (skip.length + 1)]

theorem runsOne {xs : List UInt64} {i : SbpfInsn} {r r' : Regs} {b b' : ByteArray}
    (d : SvmInstr) (hd : decodeSvmV3 (encodeInsnWord i) = some d)
    (he : ∀ (text : Array UInt64) (pc : UInt64) (cu : Nat),
      svmV3RefExec (slotState xs text pc (cu + 1) r b) d =
        .next (slotState xs text (pc + 1) cu r' b')) :
    Runs xs [i] r b r' b' :=
  runsSkip (skip := []) d hd he

/-- Register file immediately after saving the input base and initializing the verdict. -/
@[expose] def initRegs (n : Nat) : Regs := setRegFn (setRegFn (entryRegs n) 6 inputRegionStart) 0 1

private theorem runsEntry (xs : List UInt64) (b : ByteArray) :
    Runs xs [.mov64Reg .r6 .r1, .mov64Imm .r0 1] (entryRegs xs.length) b (initRegs xs.length) b := by
  have h₁ : Runs xs [.mov64Reg .r6 .r1] (entryRegs xs.length) b
      (setRegFn (entryRegs xs.length) 6 inputRegionStart) b := by
    apply runsOne (.alu .w64 .mov 6 (.reg 1))
    · simp only [decodeSvmV3, encodeInsnWord, packSbpfWord_roundtrip]
      rfl
    · intro _ _ _
      rfl
  have h₂ : Runs xs [.mov64Imm .r0 1] (setRegFn (entryRegs xs.length) 6 inputRegionStart) b (initRegs xs.length) b := by
    apply runsOne (.alu .w64 .mov 0 (.imm 1))
    · simp only [decodeSvmV3, encodeInsnWord, packSbpfWord_roundtrip]
      rfl
    · intro _ _ _
      rfl
  exact h₁.append h₂

/-- The entry block is executable even with empty calldata. It saves
the base without reading through it or changing the frame pointer. -/
theorem runsEntry_witness :
    Runs [] [.mov64Reg .r6 .r1, .mov64Imm .r0 1] (entryRegs 0) (zeroBytes stackFrameSize)
      (initRegs 0) (zeroBytes stackFrameSize) ∧
    (initRegs 0) 0 = 1 ∧ (initRegs 0) 6 = inputRegionStart ∧
    (initRegs 0) 10 = stackRegionStart + UInt64.ofNat stackFrameSize :=
  ⟨runsEntry [] _, rfl, rfl, rfl⟩

private theorem exitAt (xs : List UInt64) (r : Regs) (b : ByteArray) (pre : List SbpfInsn)
    (fuel cu : Nat) (hp : pre.length ≤ 1400000) (hf : 1 ≤ fuel) (hc : 1 ≤ cu) :
    let text := ((pre ++ [SbpfInsn.exit]).map encodeInsnWord).toArray
    runSvmToExit fuel (slotState xs text (UInt64.ofNat pre.length) cu r b) = some (r 0) := by
  intro text
  have step := fetchSlot xs r b pre [] .exit cu hp .exit (by rfl)
  cases fuel with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hf)
  | succ f =>
    rw [runSvmToExit_succ, step, svmV3_exit_depth0_returns_r0 _ rfl hc]
    simp only [slotState, beq_self_eq_true, ↓reduceIte]

/-- The closed shell's reject image returns a real zero status on the
raw predicate ABI. It neither reads the supplied data nor relies on a fault. -/
theorem runsReject (xs : List UInt64) :
    runMountedSbpf (([.mov64Imm .r0 0, .exit] : List SbpfInsn).map encodeInsnWord) xs = some 0 := by
  let pre : List SbpfInsn := [.mov64Imm .r0 0]
  let b := zeroBytes stackFrameSize
  have p : Runs xs pre (entryRegs xs.length) b (setRegFn (entryRegs xs.length) 0 0) b := by
    apply runsOne (.alu .w64 .mov 0 (.imm 0))
    · simp only [decodeSvmV3, encodeInsnWord, packSbpfWord_roundtrip]
      rfl
    · intro _ _ _
      rfl
  unfold pre at p
  obtain ⟨k, hk, e⟩ := p [] [.exit] 2 1400000 (by decide) (by decide) (by decide)
  change k ≤ 1 at hk
  exact e.trans (exitAt xs (setRegFn (entryRegs xs.length) 0 0) b pre (2 - k) (1400000 - k)
    (show 1 ≤ 1400000 by decide) (reserve hk (Nat.le_refl 2)) (reserve hk (by decide)))

/-- The sign extension in JEQ cannot alter a supported arity. -/
private theorem sx_arity (n : Nat) (bound : n ≤ 4096) :
    sx32 (UInt32.ofNat n) = UInt64.ofNat n := by
  have small : n < 2^32 := Nat.lt_of_le_of_lt bound (by decide)
  have bits : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ bound) (by decide)
  apply UInt64.eq_of_toBitVec_eq
  change (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n
  rw [BitVec.signExtend_eq_setWidth_of_msb_false bits, BitVec.setWidth_ofNat_of_le_of_lt
    (show 32 ≤ 64 by decide) small]

private theorem arity_iff (xs : List UInt64) (n : Nat) (bound : n ≤ 4096) :
    (entryRegs xs.length 2 == sx32 (UInt32.ofNat n)) = true ↔ xs.length = n := by
  rw [beq_iff_eq, sx_arity n bound]
  change UInt64.ofNat (min xs.length 4097) = UInt64.ofNat n ↔ _
  constructor
  · intro eq
    have a : min xs.length 4097 = n := by
      have small : min xs.length 4097 < 2^64 :=
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)
      exact (UInt64.toNat_ofNat_of_lt' small).symm.trans ((congrArg UInt64.toNat eq).trans
        (UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt bound (by decide))))
    rcases Nat.le_total xs.length 4097 with h|h
    · rwa [Nat.min_eq_left h] at a
    · rw [Nat.min_eq_right h] at a
      exact False.elim (Nat.ne_of_lt (show n < 4097 from Nat.lt_succ_of_le bound) a.symm)
  · intro eq
    rw [eq, Nat.min_eq_left (Nat.le_succ_of_le bound)]

private theorem arity_decode (n : Nat) :
    decodeSvmV3 (encodeInsnWord (.jeqImm .r2 (UInt32.ofNat n) 1)) =
      some (.jmp .w64 .eq 2 (.imm (UInt32.ofNat n)) 1) := by
  simp only [decodeSvmV3, encodeInsnWord, packSbpfWord_roundtrip]
  rfl

private theorem runsArity (xs : List UInt64) (b : ByteArray) (bound : xs.length ≤ 4096) :
    Runs xs [.jeqImm .r2 (UInt32.ofNat xs.length) 1, .exit]
      (entryRegs xs.length) b (entryRegs xs.length) b := by
  apply runsSkip _ (arity_decode xs.length)
  intro text pc cu
  let r := entryRegs xs.length
  change Aurora.Lift.IsaStepOutcome.next (EnvReq := SvmSyscallReq)
    (slotState xs text (if r 2 == sx32 (UInt32.ofNat xs.length) then
      UInt64.ofNat (svmJumpTarget pc.toNat 1) else pc + 1) cu r b) = _
  rw [ite_eq_left ((arity_iff xs xs.length bound).mpr rfl), svmJumpTarget,
    UInt64.ofNat_toNat, UInt64.ofNat_toNat, UInt64.add_assoc]
  rfl

/-- The mismatched-length path executes precisely JEQ and EXIT. The
remaining instruction stream, even a malformed one, cannot be reached. -/
theorem runsWrongArity (xs : List UInt64) (n : Nat) (tail : List SbpfInsn)
    (bound : n ≤ 4096) (wrong : xs.length ≠ n) :
    runMountedSbpf ((.jeqImm .r2 (UInt32.ofNat n) 1 :: .exit :: tail :
      List SbpfInsn).map encodeInsnWord) xs = some 0 := by
  let guardInsn := SbpfInsn.jeqImm .r2 (UInt32.ofNat n) 1
  let r := entryRegs xs.length
  let b := zeroBytes stackFrameSize
  let text := ((guardInsn :: .exit :: tail).map encodeInsnWord).toArray
  have branch := fetchSlot xs r b [] (.exit :: tail) guardInsn 1400000
    (Nat.zero_le _) _ (arity_decode n)
  have step :
      svmV3Machine.step (slotState xs text 0 1400000 r b) =
        .next (slotState xs text 1 1399999 r b) := by
    dsimp only [List.nil_append, List.length_nil] at branch
    refine branch.trans ?_
    change Aurora.Lift.IsaStepOutcome.next (EnvReq := SvmSyscallReq)
      (slotState xs text (if r 2 == sx32 (UInt32.ofNat n) then
        UInt64.ofNat (svmJumpTarget 0 1) else 1) 1399999 r b) = _
    rw [ite_eq_right (mt (arity_iff xs n bound).mp wrong)]
  have exitStep : svmV3Machine.step (slotState xs text 1 1399999 r b) =
      svmV3RefExec (slotState xs text 1 1399999 r b) .exit :=
    fetchSlot xs r b [guardInsn] tail .exit 1399999 (show 1 ≤ 1400000 by decide) .exit rfl
  change runSvmToExit ((guardInsn :: .exit :: tail).map encodeInsnWord).length
    (slotState xs text 0 1400000 r b) = some 0
  rw [List.length_map, List.length_cons, List.length_cons, runSvmToExit_succ, step]
  dsimp only
  rw [runSvmToExit_succ, exitStep, svmV3_exit_depth0_returns_r0 _ rfl (show 1 ≤ 1399999 by decide)]
  rfl

/-- Install the complete encoded image. The architectural EXIT executes with
both a positive fuel reserve and a positive CU reserve. -/
theorem runsFinish {xs : List UInt64} {body : List SbpfInsn} {r : Regs} {b : ByteArray}
    (h : Runs xs body (initRegs xs.length) (zeroBytes stackFrameSize) r b)
    (hc : body.length + 5 ≤ 1400000) (arity : xs.length ≤ 4096) :
    runMountedSbpf ((.jeqImm .r2 (UInt32.ofNat xs.length) 1 :: .exit ::
      .mov64Reg .r6 .r1 :: .mov64Imm .r0 1 :: body ++ [.exit] :
      List SbpfInsn).map encodeInsnWord) xs = some (r 0) := by
  let pre : List SbpfInsn := [.jeqImm .r2 (UInt32.ofNat xs.length) 1, .exit,
    .mov64Reg .r6 .r1, .mov64Imm .r0 1] ++ body
  let text := ((pre ++ [SbpfInsn.exit]).map encodeInsnWord).toArray
  have hp : pre.length + 1 ≤ 1400000 := by
    rw [show pre.length = 4 + body.length from List.length_append, Nat.add_comm 4]
    exact hc
  have hp' := Nat.le_trans (Nat.le_succ _) hp
  have p : Runs xs pre (entryRegs xs.length) (zeroBytes stackFrameSize) r b :=
    (runsArity xs _ arity).append ((runsEntry xs _).append h)
  obtain ⟨k, hk, e⟩ := p [] [.exit] (pre.length + 1) 1400000
    (by rw [List.length_nil, Nat.zero_add]; exact hp') (Nat.le_succ _) hp'
  change runSvmToExit ((pre ++ [SbpfInsn.exit]).map encodeInsnWord).length
    (slotState xs text 0 1400000 (entryRegs xs.length) (zeroBytes stackFrameSize)) = _
  rw [List.length_map, List.length_append]
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at e
  exact e.trans (exitAt xs r b pre _ _ hp' (reserve hk (Nat.le_refl _)) (reserve hk hp))

end Aurora.Target.SbpfV3
end
