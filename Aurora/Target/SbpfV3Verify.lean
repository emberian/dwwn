module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgavePredicateCore
public import Aurora.Target.SbpfStrictElf

/-! Static checks for generated single-word v3 instructions. The v3 verifier
checks the raw destination even for comparisons. A store may use r10 as its
base. Every instruction must decode, so every in-bounds jump target is a
complete instruction. CALL is restricted to registered static syscalls.

See Svm.Spec.Sbpf.Verify.verifyInstr and Svm.Spec.Syscall.Registry.
Program-specific memory safety, metering, syscall arguments and effects
remain obligations of the caller. -/

set_option autoImplicit false
public section
namespace Aurora.Target.SbpfV3
open Aurora.Mounts.SvmMount Aurora.Target.ChainPackage

/-- Deployment environment for the vault. Other loaders can pass their
own syscall registry to `checkSbpfV3With`. -/
@[expose] def vaultSyscalls (key : UInt32) : Bool :=
  key == syscallKeccak256 || key == syscallBlake3 ||
  key == syscallInvokeSignedC || key == syscallCreateProgramAddress

/-- Signed relative displacement as checked by the static verifier. -/
@[expose] def branchPc (pc : Nat) (off : UInt16) : Int :=
  (pc : Int) + off.toInt16.toInt + 1

namespace StaticV3

@[expose] def allowed (registered : UInt32 → Bool) (n pc : Nat) : SvmInstr → Bool
  | .jmp _ _ _ _ off => decide (0 ≤ branchPc pc off ∧ branchPc pc off < n)
  | .call src key => src == 0 && registered key
  | .alu _ _ _ (.reg _) | .alu _ .mov _ (.imm _) | .alu .w64 .add _ (.imm _)
  | .load .. | .store .. | .exit => true
  | _ => false

@[expose] def destinationLimit : SvmInstr → Nat
  | .store .. => 10
  | _ => 9

@[expose] def checkWord (registered : UInt32 → Bool) (n pc : Nat) (w : UInt64) : Bool :=
  let r := RawSvmInstr.ofWord w
  match decodeSvm .v3 r with
  | none => false
  | some op =>
    decide (r.opc ≠ 0 ∧ r.src.val ≤ 10 ∧ r.dst.val ≤ destinationLimit op) &&
      allowed registered n pc op

end StaticV3

open StaticV3

/-- Re-read the executable words. The size limit is imposed by the strict
ELF parser on the bytecode segment. -/
@[expose] def checkSbpfV3Text (registered : UInt32 → Bool) (text : List UInt64) : Bool :=
  let n := text.length
  decide (0 < n ∧ 8*n < 2^32) &&
    text.zipIdx.all (fun entry => checkWord registered n entry.2 entry.1)

@[expose] def checkSbpfV3With (registered : UInt32 → Bool) (code : List SbpfInsn) : Bool :=
  checkSbpfV3Text registered (code.map encodeInsnWord)

@[expose] def checkSbpfV3 (code : List SbpfInsn) : Bool :=
  checkSbpfV3With vaultSyscalls code

theorem checkSbpfV3Text_at {registered : UInt32 → Bool} {text : List UInt64}
    (ok : checkSbpfV3Text registered text = true) (pc : Nat) (w : UInt64)
    (fetch : text[pc]? = some w) :
    let raw := RawSvmInstr.ofWord w
    ∃ op, decodeSvmV3 w = some op ∧ raw.opc ≠ 0 ∧ raw.src.val ≤ 10 ∧
      raw.dst.val ≤ destinationLimit op ∧ allowed registered text.length pc op = true := by
  have good := (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ok).2) (w,pc)
    (List.mem_zipIdx_iff_getElem?.mpr fetch)
  change checkWord registered text.length pc w = true at good
  unfold checkWord at good
  cases h : decodeSvmV3 w with
  | none =>
    unfold decodeSvmV3 at h
    simp only [h, Bool.false_eq_true] at good
  | some op =>
    refine ⟨op, rfl, ?_⟩
    unfold decodeSvmV3 at h
    simp only [h, Bool.and_eq_true, decide_eq_true_eq] at good
    exact ⟨good.1.1, good.1.2.1, good.1.2.2, good.2⟩

theorem checkSbpfV3With_at {registered : UInt32 → Bool} {code : List SbpfInsn}
    (ok : checkSbpfV3With registered code = true) (pc : Nat) (i : SbpfInsn)
    (fetch : code[pc]? = some i) :
    let raw := RawSvmInstr.ofWord (encodeInsnWord i)
    let op := VaultPredicate.decoded i
    raw.opc ≠ 0 ∧ raw.src.val ≤ 10 ∧ raw.dst.val ≤ destinationLimit op ∧
      allowed registered code.length pc op = true := by
  have hw : (code.map encodeInsnWord)[pc]? = some (encodeInsnWord i) := by
    rw [List.getElem?_map, fetch, Option.map_some]
  obtain ⟨op, dec, fields⟩ := checkSbpfV3Text_at ok pc _ hw
  rw [VaultPredicate.decoded_eq] at dec
  cases Option.some.inj dec
  rw [List.length_map] at fields
  exact fields

/-- In particular this check does not silently allow an internal call to
take the place of a whitelisted syscall. -/
theorem checked_syscall {registered : UInt32 → Bool} {code : List SbpfInsn}
    (ok : checkSbpfV3With registered code = true) {pc : Nat} {key : UInt32}
    (fetch : code[pc]? = some (.callSyscall key)) : registered key = true := by
  have h := (checkSbpfV3With_at ok pc _ fetch).2.2.2
  rw [VaultPredicate.decoded, allowed, Bool.and_eq_true] at h
  exact h.2

/-- Relate the verifier's signed integer computation to the VM's wrapping
64-bit jump address for any approved destination. -/
theorem branchPc_mounted {pc : Nat} {off : UInt16} (lo : 0 ≤ branchPc pc off)
    (hi : branchPc pc off < 2^32) :
    svmJumpTarget pc off = (branchPc pc off).toNat := by
  have jump : svmJumpTarget pc off = (BitVec.ofInt 64 (branchPc pc off)).toNat := by
    rw [branchPc, BitVec.ofInt_add, BitVec.ofInt_add]
    rfl
  have small : branchPc pc off < ((2^64 : Nat) : Int) :=
    Int.lt_trans hi (by decide)
  rw [jump, BitVec.toNat_ofInt, Int.emod_eq_of_lt lo small]

/-- A branch always lands on a complete word, never on an LDDW tail. -/
theorem checked_jump {registered : UInt32 → Bool} {text : List UInt64}
    (ok : checkSbpfV3Text registered text = true) {pc : Nat} {w : UInt64}
    (fetch : text[pc]? = some w)
    {width : SvmWidth} {cond : SvmCond} {dst : SvmReg} {src : SvmOperand} {off : UInt16}
    (jump : decodeSvmV3 w = some (.jmp width cond dst src off)) :
    0 ≤ branchPc pc off ∧ branchPc pc off < text.length ∧
    ∃ target op, text[svmJumpTarget pc off]? = some target ∧ target.toUInt8 ≠ 0 ∧
      decodeSvmV3 target = some op := by
  obtain ⟨op, hd, _, _, _, good⟩ := checkSbpfV3Text_at ok pc w fetch
  rw [jump] at hd
  cases Option.some.inj hd
  rw [allowed, decide_eq_true_eq] at good
  have lt : (branchPc pc off).toNat < text.length := by omega
  have ht := List.getElem?_eq_getElem (l := text) lt
  obtain ⟨other, hd', nz, _⟩ := checkSbpfV3Text_at ok _ _ ht
  have size : 8 * text.length < 2^32 := by
    simp only [checkSbpfV3Text, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1.2
  rw [branchPc_mounted good.1 (by omega)]
  exact ⟨good.1, good.2, _, other, ht, nz, hd'⟩

/-- The very words delivered by the strict reloader pass the same checks. -/
theorem checked_elf_reloads {registered : UInt32 → Bool} {code : List SbpfInsn}
    (ok : checkSbpfV3With registered code = true) :
    ∃ img, loadStrictSbpfV3 (emitStrictSbpfV3Elf [] code) = some img ∧
      img.entryPc = 0 ∧ img.words = code.map encodeInsnWord ∧
      checkSbpfV3Text registered img.words = true := by
  have h := ok
  simp only [checkSbpfV3With, checkSbpfV3Text, Bool.and_eq_true, decide_eq_true_eq,
    List.length_map] at h
  have hn := List.ne_nil_of_length_pos h.1.1
  have hLoad := loadStrictSbpfV3_emit [] code rfl (by decide) hn h.1.2
  have hWords := loadStrictSbpfV3_words [] code rfl (by decide) hn h.1.2
  rw [hLoad, Option.map_some, Option.some.injEq] at hWords
  refine ⟨_, hLoad, rfl, hWords, ?_⟩
  rw [hWords]
  exact ok

/-- Move the cursor 32,768 bytes forward, then use the most negative
displacement to recover the first byte and an unaligned 32-bit word. A
high bit in the word checks zero-extension. ADD -1 checks sign-extension. -/
@[expose] def cursorLoadKat : List SbpfInsn :=
  [.mov64Reg .r7 .r1, .add64Imm .r7 32768, .ldxb .r2 .r7 0x8000,
   .ldxw .r3 .r7 0x8001, .jneImm .r2 0xab 5, .mov32Imm .r4 0x80fedcba,
   .jneReg .r3 .r4 3, .mov64Imm .r0 2, .add64Imm .r0 0xffffffff,
   .exit, .mov64Imm .r0 0, .exit]

theorem cursorLoadKat_checked :
    checkSbpfV3 cursorLoadKat = true ∧
    checkSbpfV3 [.add64Imm .r10 64, .exit] = false ∧
    checkSbpfV3 [.jneReg .r10 .r1 0, .exit] = false ∧
    checkSbpfV3 [.jneImm .r1 1 1, .exit] = false ∧
    checkSbpfV3 [.jneImm .r1 1 0xfffe, .exit] = false ∧
    checkSbpfV3 [.mov64Imm .r1 0, .jneImm .r1 1 0xfffe, .exit] = true ∧
    checkSbpfV3 [.callSyscall syscallInvokeSignedC, .callSyscall syscallCreateProgramAddress,
      .callSyscall syscallKeccak256, .callSyscall syscallBlake3, .exit] = true ∧
    checkSbpfV3 [.callSyscall 0, .exit] = false := by decide +kernel

theorem cursorLoadKat_executes :
    let code := cursorLoadKat.map encodeInsnWord
    runMountedSbpf code [0x80fedcbaab] = some 1 ∧
    runMountedSbpf code [0x80fedcbaaa] = some 0 ∧
    runMountedSbpf code [0x00fedcbaab] = some 0 ∧
    runMountedSbpf code [] = none := by decide +kernel

theorem checked_cursor_elf :
    ∃ img, loadStrictSbpfV3 (emitStrictSbpfV3Elf [] cursorLoadKat) = some img ∧
      img.entryPc = 0 ∧ checkSbpfV3Text vaultSyscalls img.words = true ∧
      runMountedSbpf img.words [0x80fedcbaab] = some 1 := by
  obtain ⟨img, h, pc, words, ok⟩ := checked_elf_reloads
    (registered := vaultSyscalls) (code := cursorLoadKat) cursorLoadKat_checked.1
  refine ⟨img, h, pc, ok, ?_⟩
  rw [words]
  exact cursorLoadKat_executes.1

/-- Exercise the backward sign-extended destination and the CPI whitelist. -/
theorem checked_backward_and_cpi :
    let code := [SbpfInsn.mov64Imm .r1 0, .jneImm .r1 1 0xfffe, .callSyscall syscallInvokeSignedC, .exit]
    let text := code.map encodeInsnWord
    vaultSyscalls syscallInvokeSignedC = true ∧
    svmJumpTarget 1 0xfffe = 0 ∧
    ∃ target op, text[0]? = some target ∧ target.toUInt8 ≠ 0 ∧ decodeSvmV3 target = some op := by
  intro code text
  have ok : checkSbpfV3With vaultSyscalls code = true := by decide +kernel
  have cpi := checked_syscall ok (pc := 2) (key := syscallInvokeSignedC) rfl
  have jump := checked_jump (text := text) (registered := vaultSyscalls) ok (pc := 1)
    (w := encodeInsnWord (.jneImm .r1 1 0xfffe)) rfl
    (width := .w64) (cond := .ne) (dst := 1) (src := .imm 1) (off := 0xfffe)
    (VaultPredicate.decoded_eq (.jneImm .r1 1 0xfffe))
  have hpc : svmJumpTarget 1 0xfffe = 0 :=
    branchPc_mounted jump.1 (by decide)
  rw [hpc] at jump
  exact ⟨cpi, hpc, jump.2.2⟩

/-- The first two fetched words preserve the code image and carry the cursor
past the maximum positive signed displacement. -/
theorem cursorLoadKat_advance :
    let p : SvmProgram := { text := (cursorLoadKat.map encodeInsnWord).toArray }
    let s : SvmV3State := ⟨(fun r => if r = 1 then inputRegionStart else 0),
      0, [], .empty, 2, p⟩
    Aurora.Lift.CodeImmutableAlong svmV3Table
      { lookup := fun pc => p.instrAt pc.toNat } 2 s ∧
    ∃ u v, svmV3RefStep s = .next u ∧ svmV3RefStep u = .next v ∧
      v.regs 7 = inputRegionStart + 32768 ∧ v.pc = 2 ∧ v.cu = 0 := by
  intro p s
  let u := { s with regs := setRegFn s.regs 7 inputRegionStart, pc := 1, cu := 1 }
  let v := { u with regs := setRegFn u.regs 7 (inputRegionStart + 32768), pc := 2, cu := 0 }
  have first : svmV3RefStep s = .next u := by
    rw [VaultPredicate.step_encoded _ (.mov64Reg .r7 .r1) rfl rfl, VaultPredicate.decoded]
    rfl
  have second : svmV3RefStep u = .next v := by
    rw [VaultPredicate.step_encoded _ (.add64Imm .r7 32768) rfl rfl, VaultPredicate.decoded]
    rfl
  refine ⟨⟨rfl, ?_⟩, u, v, first, second, rfl, rfl, rfl⟩
  intro u' h
  change svmV3RefStep s = .next u' at h
  rw [first] at h
  cases h
  exact ⟨rfl, fun _ _ => trivial⟩

end Aurora.Target.SbpfV3
end
