module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveHashFrame
public import Aurora.Mounts.SvmMount.Run
public import Aurora.Target.SbpfV3Core

/-!
# Account isolation for inline sBPF proof verification

The checker examines loaded instruction words, including both targets of
each conditional jump. A store must use the frame pointer. For a hash call,
the register holding the digest destination must be derived from r10 and
point into region 2. A jump into the middle of the pointer calculation is
therefore rejected. Stack reachability and metering remain runtime checks.
-/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Mounts.SvmMount

namespace AprofFrame

abbrev fp : UInt64 := stackRegionStart + 4096

inductive Need where
  | free | base | stack
  deriving DecidableEq

@[expose] def holds (v : UInt64) : Need → Prop
  | .free => True
  | .base => v = fp
  | .stack => (v >>> 32).toNat = 2

@[expose] def need : Option SvmInstr → Need
  | some (.call ..) => .stack
  | some (.alu .w64 .add d (.imm _)) => if d = 3 then .base else .free
  | _ => .free

@[expose] def required (p : SvmProgram) (hi pc : Nat) : Need :=
  if pc = hi then .free else need (p.instrAt pc)

/-- Requirements on the successor are met by its immediate predecessor.
The add immediate is checked after sign extension. -/
@[expose] def allows (i : SvmInstr) : Need → Bool
  | .free => true
  | .base =>
    match i with
    | .alu .w64 .mov d (.reg r) => decide (d = 3 ∧ r = 10)
    | _ => false
  | .stack =>
    match i with
    | .alu .w64 .add d (.imm imm) => decide (d = 3 ∧ ((fp + sx32 imm) >>> 32).toNat = 2)
    | _ => false

@[expose] def checkOp (p : SvmProgram) (lo hi : Nat) (pc : UInt64) (i : SvmInstr) : Bool :=
  let q := (pc + 1).toNat
  let cond := required p hi q
  decide (lo ≤ q ∧ q ≤ hi) &&
  match i with
  | .alu _ _ d _ => decide (d ≠ 10) && allows i cond
  | .load _ d _ _ => decide (d ≠ 10 ∧ cond = .free)
  | .store _ d off _ => decide (d = 10 ∧ ((fp + sx16 off) >>> 32).toNat = 2 ∧ cond = .free)
  | .jmp _ _ _ _ off =>
    let j := (UInt64.ofNat (svmJumpTarget pc.toNat off)).toNat
    decide (cond = .free ∧ lo ≤ j ∧ j ≤ hi ∧ required p hi j = .free)
  | .call src key =>
    decide (cond = .free ∧ src = 0 ∧ (key = syscallKeyKeccak256 ∨ key = syscallKeyBlake3))
  | .exit => true
  | _ => false

/-- Half-open instruction range [lo,hi). Its only nonterminal successor
outside the range is the continuation at hi. -/
@[expose] def check (p : SvmProgram) (lo hi : Nat) : Bool :=
  decide (lo < hi ∧ hi ≤ p.text.size ∧ p.version = .v3 ∧ required p hi lo = .free) &&
    (List.range' lo (hi-lo)).all fun j =>
      match p.instrAt j with
      | none => false
      | some i => checkOp p lo hi (UInt64.ofNat j) i

@[expose] def At (p : SvmProgram) (lo hi : Nat) (s : SvmV3State) : Prop :=
  s.prog = p ∧ s.regs 10 = fp ∧ s.frames = [] ∧
  lo ≤ s.pc.toNat ∧ s.pc.toNat ≤ hi ∧ holds (s.regs 3) (required p hi s.pc.toNat)

private theorem alu_post (s : SvmV3State) (w : SvmWidth) (op : SvmAluOp)
    (d : SvmReg) (src : SvmOperand) (v : UInt64) (post : Need)
    (hf : s.regs 10 = fp)
    (pre : holds (s.regs 3) (need (some (.alu w op d src))))
    (cert : allows (.alu w op d src) post = true)
    (eval : svmAluEval s.prog.version w op src.isImm (s.regs d) (src.evalSx s.regs) = .ok v) :
    holds (setRegFn s.regs d v 3) post := by
  cases post with
  | free => trivial
  | base =>
    simp only [allows] at cert
    split at cert
    · rw [decide_eq_true_eq] at cert
      obtain ⟨rfl,rfl⟩ := cert
      rename_i heq
      cases heq
      change Except.ok (s.regs 10) = _ at eval
      cases eval
      exact hf
    · contradiction
  | stack =>
    simp only [allows] at cert
    split at cert
    · rw [decide_eq_true_eq] at cert
      obtain ⟨rfl, dest⟩ := cert
      rename_i imm heq
      cases heq
      change s.regs 3 = fp at pre
      change Except.ok (s.regs 3 + sx32 imm) = _ at eval
      rw [pre] at eval
      cases eval
      exact dest
    · contradiction

private theorem stack_write (cfg : SvmMemCfg) (m : SvmMemory) (a : UInt64)
    (n : Nat) (l : SvmLoc) (v : UInt64) (h : (a >>> 32).toNat = 2)
    (ok : (m.growForWrite cfg a n).translate cfg a n true = some l) :
    ((m.growForWrite cfg a n).store l n v).inputs = m.inputs := by
  have ne : a >>> 32 ≠ 4 := by intro he; rw [he] at h; contradiction
  have noGrow : m.growForWrite cfg a n = m := by
    simp only [SvmMemory.growForWrite, decide_eq_true ne, Bool.or_true, ↓reduceIte]
  rw [noGrow] at ok ⊢
  simp only [SvmMemory.translate, h] at ok
  split at ok
  · split at ok
    · contradiction
    · split at ok
      · cases ok; rfl
      · contradiction
  · split at ok
    · cases ok; rfl
    · contradiction

private theorem hash_step (s t : SvmV3State) (key : UInt32)
    (version : s.prog.version = .v3)
    (kind : key = syscallKeyKeccak256 ∨ key = syscallKeyBlake3)
    (dest : (s.regs 3 >>> 32).toNat = 2) (cu : 1 ≤ s.cu)
    (exec : svmV3RefExec s (.call 0 key) = .next t) :
    t.prog = s.prog ∧ t.pc = s.pc + 1 ∧ t.regs 10 = s.regs 10 ∧
    t.mem.inputs = s.mem.inputs ∧ t.frames = s.frames := by
  have hc : resolveCall s.prog s.pc.toNat s.frames.length 0 key =
      if s.prog.isSyscall key then .syscall (mkSyscallReq key) else .fault faultUnsupportedInstr := by
    rw [resolveCall, version]
    rfl
  simp only [svmV3RefExec, decide_eq_true cu, ↓reduceIte, hc] at exec
  cases h : s.prog.isSyscall key <;> rw [h] at exec
  · contradiction
  · rcases kind with rfl|rfl
    · exact runHash_frame .keccak256 _ _ dest exec
    · exact runHash_frame .blake3 _ _ dest exec


private theorem fetch_cert {p : SvmProgram} {lo hi : Nat} {s : SvmV3State}
    (ok : check p lo hi = true) (hs : At p lo hi s) (inside : s.pc.toNat < hi) :
    ∃ i, s.prog.instrAt s.pc.toNat = some i ∧ checkOp s.prog lo hi s.pc i = true ∧
      holds (s.regs 3) (need (some i)) ∧ s.prog.version = .v3 := by
  obtain ⟨rfl, _, _, lower, _, pre⟩ := hs
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  have cert := List.all_eq_true.mp ok.2 s.pc.toNat
    (List.mem_range'.mpr ⟨s.pc.toNat-lo, by omega, by omega⟩)
  rw [required, ite_eq_right (Nat.ne_of_lt inside)] at pre
  cases fetch : s.prog.instrAt s.pc.toNat with
  | none => rw [fetch] at cert; contradiction
  | some i =>
    rw [fetch, UInt64.ofNat_toNat] at cert
    rw [fetch] at pre
    exact ⟨_, rfl, cert, pre, ok.1.2.2.1⟩

private theorem store_next {s t : SvmV3State} {lo hi : Nat}
    {sz : SvmMemSz} {d : SvmReg} {off : UInt16} {src : SvmOperand}
    (hf : s.regs 10 = fp) (frames : s.frames = []) (cu : 1 ≤ s.cu)
    (low : lo ≤ (s.pc+1).toNat) (high : (s.pc+1).toNat ≤ hi)
    (cert : decide (d = 10 ∧ ((fp + sx16 off) >>> 32).toNat = 2 ∧
      required s.prog hi (s.pc+1).toNat = .free) = true)
    (exec : svmV3RefExec s (.store sz d off src) = .next t) :
    At s.prog lo hi t ∧ t.mem.inputs = s.mem.inputs := by
  simp only [decide_eq_true_eq] at cert
  obtain ⟨rfl, dest, next⟩ := cert
  simp only [svmV3RefExec, decide_eq_true cu, ↓reduceIte, hf] at exec
  split at exec
  · contradiction
  · rename_i l tr
    cases exec
    refine ⟨⟨rfl, hf, frames, low, high, ?_⟩, stack_write _ _ _ _ l _ dest tr⟩
    simp only [next, holds]

/-- The checked destination and pointer facts are maintained in every
reachable state, including backward edges. No property of the proof,
owner, account lengths, instruction bytes or pre-state is assumed. -/
theorem step {p : SvmProgram} {lo hi : Nat} {s t : SvmV3State}
    (ok : check p lo hi = true) (hs : At p lo hi s) (inside : s.pc.toNat < hi)
    (exec : svmV3RefStep s = .next t) :
    At p lo hi t ∧ t.mem.inputs = s.mem.inputs := by
  obtain ⟨i, fetch, cert, pre, version⟩ := fetch_cert ok hs inside
  obtain ⟨rfl, hf, frames, _⟩ := hs
  rw [svmV3RefStep, fetch] at exec
  change svmV3RefExec _ i = .next t at exec
  have cu : 1 ≤ s.cu := by
    apply Classical.byContradiction
    intro h
    simp only [svmV3RefExec, decide_eq_false h, Bool.false_eq_true, ↓reduceIte] at exec
    contradiction
  simp only [checkOp, Bool.and_eq_true, decide_eq_true_eq] at cert
  obtain ⟨⟨low,high⟩, cert⟩ := cert
  cases i with
  | alu w op d src =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at cert
    simp only [svmV3RefExec, decide_eq_true cu, ↓reduceIte] at exec
    split at exec
    · contradiction
    · rename_i v ev
      cases exec
      refine ⟨⟨rfl, ?_, frames, low, high, alu_post _ _ _ _ _ _ _ hf pre cert.2 ev⟩, rfl⟩
      simp only [setRegFn, decide_eq_true_eq, Ne.symm cert.1, ↓reduceIte, hf]
  | load sz d src off =>
    simp only [decide_eq_true_eq] at cert
    simp only [svmV3RefExec, decide_eq_true cu, ↓reduceIte] at exec
    split at exec
    · contradiction
    · cases exec
      refine ⟨⟨rfl, ?_, frames, low, high, ?_⟩, rfl⟩
      · simp only [setRegFn, decide_eq_true_eq, Ne.symm cert.1, ↓reduceIte, hf]
      · simp only [cert.2, holds]
  | store sz d off src => exact store_next hf frames cu low high cert exec
  | jmp w c d src off =>
    simp only [decide_eq_true_eq] at cert
    simp only [svmV3RefExec, decide_eq_true cu, ↓reduceIte] at exec
    cases exec
    split
    · exact ⟨⟨rfl, hf, frames, cert.2.1, cert.2.2.1, by simp only [cert.2.2.2, holds]⟩, rfl⟩
    · exact ⟨⟨rfl, hf, frames, low, high, by simp only [cert.1, holds]⟩, rfl⟩
  | call src key =>
    simp only [decide_eq_true_eq] at cert
    obtain ⟨next, rfl, kind⟩ := cert
    obtain ⟨prog, pc, base, mem, rest⟩ := hash_step s t key version kind pre cu exec
    refine ⟨⟨prog, base.trans hf, rest.trans frames, ?_, ?_, ?_⟩, mem⟩
    · rw [pc]; exact low
    · rw [pc]; exact high
    · simp only [pc, next, holds]
  | exit =>
    simp only [svmV3RefExec, decide_eq_true cu, ↓reduceIte, frames] at exec
    contradiction
  | _ => contradiction

/-- The VM quiesces on the rejecting EXIT. Returning the post-state of
EXIT instead of the pre-state changes only the remaining CU. -/
private theorem halt_frame {s t : SvmV3State} {status : Nat}
    (h : svmV3RefStep s = .halted t status) :
    t.mem.inputs = s.mem.inputs := by
  rw [svmV3RefStep] at h
  split at h
  · split at h <;> contradiction
  · rename_i i fetch
    unfold svmV3RefExec at h
    split at h
    · cases i <;> dsimp only at h <;> repeat' first | contradiction | split at h
      · unfold SyscallHandler at h
        split at h
        · unfold runHash at h
          split at h <;> split at h <;> contradiction
        · unfold runHash at h
          split at h <;> split at h <;> contradiction
        · contradiction
      · cases h; rfl
    · contradiction

/-- Execute to the first continuation, halt or fuel boundary. In particular
a failing check returns its actual halted state, and no continuation executes
before the caller receives that state. -/
@[expose] def run (hi : Nat) : Nat → SvmV3State → Option SvmV3State
  | 0, s => some s
  | n+1, s =>
    if s.pc.toNat = hi then some s
    else match svmV3RefStep s with
      | .next u => run hi n (periodically n u)
      | .halted t _ => some t
      | _ => none

private theorem keep {p : SvmProgram} {lo hi : Nat} {s t : SvmV3State} (n : Nat)
    (ok : check p lo hi = true) (hs : At p lo hi s)
    (exec : run hi n s = some t) :
    t.mem.inputs = s.mem.inputs := by
  induction n generalizing s with
  | zero => cases exec; rfl
  | succ n ih =>
    rw [run] at exec
    split at exec
    · cases exec; rfl
    · rename_i before
      have inside := Nat.lt_of_le_of_ne hs.2.2.2.2.1 before
      cases h : svmV3RefStep s <;> rw [h] at exec
      case next u =>
        obtain ⟨hu,hmem⟩ := step ok hs inside h
        simp only [periodically_eq] at exec
        exact (ih hu exec).trans hmem
      case halted u status =>
        cases exec
        exact halt_frame h
      all_goals contradiction

/-- A check of a loaded range, without assumptions on account layouts,
proof contents, challenges or control flow, suffices to keep all account
regions byte-identical. This includes prefix runs before an early return. -/
theorem accounts_unchanged {lo hi : Nat} {s t : SvmV3State} (n : Nat)
    (ok : check s.prog lo hi = true) (start : s.pc.toNat = lo)
    (frame : s.regs 10 = fp) (outer : s.frames = [])
    (exec : run hi n s = some t) :
    t.mem.inputs = s.mem.inputs := by
  refine keep n ok ⟨rfl, frame, outer, ?_, ?_, ?_⟩ exec
  · exact Nat.le_of_eq start.symm
  · rw [start]
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact Nat.le_of_lt ok.1.1
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [start, ok.1.2.2.2]
    trivial

@[expose] def checkCode (code : List Aurora.Target.SbpfV3.SbpfInsn) : Bool :=
  check {text := (code.map Aurora.Target.SbpfV3.encodeInsnWord).toArray} 0 code.length

theorem check_congr (p : SvmProgram) (words : Array UInt64) (lo hi : Nat)
    (text : p.text = words) (ver : p.version = .v3)
    (ok : check {text := words} lo hi = true) :
    check p lo hi = true := by
  cases p
  dsimp only at text ver
  cases ver
  cases text
  exact ok

/-- One valid stack write, an actual next step and an exit. -/
theorem store_witness :
    let s : SvmV3State := {
      regs := fun r => if r = 10 then fp else 123
      prog := {text := #[0xfff81a7b,0x95]}
      pc := 0, frames := [], cu := 2, mem := {SvmMemory.empty with stack := zeroBytes 4096} }
    At s.prog 0 2 s ∧ check s.prog 0 2 = true ∧
      ∃ t, run 2 2 s = some t ∧ t.mem.inputs = s.mem.inputs := by
  intro s
  have ok : check s.prog 0 2 = true := by decide +kernel
  have first : required s.prog 2 s.pc.toNat = .free := by decide +kernel
  have init : At s.prog 0 2 s := ⟨rfl, rfl, rfl, Nat.le_refl _, by decide, by rw [first]; trivial⟩
  have ready : (run 2 2 s).isSome = true := by decide +kernel
  obtain ⟨t, exec⟩ := Option.isSome_iff_exists.mp ready
  exact ⟨init,ok,t,exec,accounts_unchanged _ ok rfl rfl rfl exec⟩

open Aurora.Target.SbpfV3 in
theorem checked_syscall_witness :
    holds fp .base ∧ holds (fp + sx32 (0-32)) .stack ∧
    checkCode [.mov64Reg .r3 .r10, .add64Imm .r3 (0-32), .callSyscall syscallKeccak256, .exit] = true ∧
    checkCode [.mov64Reg .r3 .r1, .add64Imm .r3 (0-32), .callSyscall syscallKeccak256, .exit] = false ∧
    checkCode [.jeqImm .r0 0 2, .mov64Reg .r3 .r10, .add64Imm .r3 (0-32),
      .callSyscall syscallKeccak256, .exit] = false ∧
    checkCode [.stxdw .r6 .r1 0, .exit] = false := by
  refine ⟨rfl, ?_, ?_⟩
  · change ((fp + sx32 (0-32)) >>> 32).toNat = 2
    decide +kernel
  · decide +kernel

end AprofFrame

end Aurora.Target.ChainPackage
end
