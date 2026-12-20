module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveRun
public import Aurora.Target.SbpfHash

/-! Exact block rules for sBPF code that preserves the serialized input.
The code length, number of steps and charge differ for forward jumps and
metered syscalls. Specify them independently and preserve the suffix meter. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Target.SbpfV3 Aurora.Mounts.SvmMount Aurora.Lift

@[expose] def Executes (code : List SbpfInsn) (steps charge : Nat)
    (b : ByteArray) (r : Regs) (s : ByteArray) (r' : Regs) (s' : ByteArray) : Prop :=
  ∀ t pc cu, pc + code.length ≤ 2^64 → EncodedAt t pc code →
    runMachineSteps svmV3Machine steps (vaultState t pc (cu + charge) r b s) =
      some (vaultState t (pc + code.length) cu r' b s')

namespace Executes
variable {a z : List SbpfInsn} {i : SbpfInsn} {r u v : Regs} {b s x y : ByteArray} {n k g h : Nat}

theorem concat {M : Machine} {p q w : M.State}
    (l : runMachineSteps M n p = some q) (r : runMachineSteps M k q = some w) :
    runMachineSteps M (n+k) p = some w := by
  induction n generalizing p with
  | zero =>
    rw [runMachineSteps] at l
    rw [Nat.zero_add, Option.some.inj l]
    exact r
  | succ n ih =>
    rw [runMachineSteps] at l
    rw [Nat.succ_add, runMachineSteps]
    cases step : M.step p <;> rw [step] at l <;> first | contradiction | exact ih l

theorem append (first : Executes a n g b r s u x) (second : Executes z k h b u x v y) :
    Executes (a ++ z) (n + k) (g + h) b r s v y := by
  intro t pc cu hp he
  rw [List.length_append, ← Nat.add_assoc] at hp
  rw [List.length_append, ← Nat.add_assoc pc, Nat.add_comm g h, ← Nat.add_assoc]
  refine concat (first t pc (cu+h) (by omega) ?_) (second t (pc+a.length) cu hp ?_)
  · intro j i hj
    have lt : j < a.length := List.getElem?_eq_some_iff.mp hj |>.choose
    exact he j i (by rw [List.getElem?_append_left lt, hj])
  · intro j i hj
    rw [Nat.add_assoc]
    exact he _ i (by rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hj])

theorem single (step : ∀ (t : Array UInt64) (pc cu : Nat),
    svmV3RefStepAt i (vaultState t pc (cu+g) r b s) =
      .next (vaultState t (pc+(i::a).length) cu u b x)) :
    Executes (i :: a) 1 g b r s u x := by
  intro t pc cu hp he
  have hf : t[pc]? = some (encodeInsnWord i) := he 0 _ rfl
  have pc' : (UInt64.ofNat pc).toNat = pc := UInt64.toNat_ofNat_of_lt' (by
    rw [List.length_cons] at hp; change pc < 2^64; omega)
  have eq := step t pc cu
  rw [svmV3RefStepAt, VaultPredicate.decoded_eq] at eq
  rw [runMachineSteps]
  have fetch : svmV3Machine.step (vaultState t pc (cu+g) r b s) =
      .next (vaultState t (pc+(i::a).length) cu u b x) := by
    change svmV3RefStep _ = _
    rw [VaultPredicate.step_encoded _ i rfl]
    · exact eq
    · change t[(UInt64.ofNat pc).toNat]? = _
      rw [pc', hf]
  rw [fetch]
  rfl

theorem one (step : ∀ (t : Array UInt64) (pc cu : Nat),
    svmV3RefStepAt i (vaultState t pc (cu+1) r b s) = .next (vaultState t (pc+1) cu u b x)) :
    Executes [i] 1 1 b r s u x := single step

theorem cons (step : ∀ (t : Array UInt64) (pc cu : Nat),
    svmV3RefStepAt i (vaultState t pc (cu+1) r b s) = .next (vaultState t (pc+1) cu u b x))
    (tail : Executes a n g b u x v y) : Executes (i::a) (n+1) (g+1) b r s v y := by
  rw [Nat.add_comm n, Nat.add_comm g]
  exact (one step).append tail

theorem nil : Executes [] 0 0 b r s r s := fun _ _ _ _ _ => rfl


theorem alu (b s : ByteArray) (r : Regs) (i : SbpfInsn) (w : SvmWidth) (op : SvmAluOp)
    (d : SvmReg) (src : SvmOperand) (val : UInt64)
    (hd : VaultPredicate.decoded i = .alu w op d src)
    (hv : svmAluEval .v3 w op src.isImm (r d) (src.evalSx r) = .ok val) :
    Executes [i] 1 1 b r s (setRegFn r d val) s := by
  apply one
  intro t pc cu
  rw [svmV3RefStepAt, VaultPredicate.decoded_eq, hd]
  simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff,
    Nat.zero_le, decide_true, ↓reduceIte, hv, UInt64.ofNat_add]
  rfl

theorem mov (b s : ByteArray) (r : Regs) (d src : SbpfReg) :
    Executes [.mov64Reg d src] 1 1 b r s (setRegFn r d.mounted (r src.mounted)) s :=
  alu b s r _ .w64 .mov d.mounted (.reg src.mounted) _ rfl rfl

theorem mov32 (b s : ByteArray) (r : Regs) (d : SbpfReg) (v : UInt32) :
    Executes [.mov32Imm d v] 1 1 b r s (setRegFn r d.mounted v.toUInt64) s := by
  apply alu b s r _ .w32 .mov d.mounted (.imm v) _ rfl
  have h : (sx32 v).toUInt32 = v := by
    apply UInt32.eq_of_toBitVec_eq
    change (v.toBitVec.signExtend 64).setWidth 32 = v.toBitVec
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi' : i < 64 := Nat.lt_trans hi (by decide)
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, hi', decide_true,
      Bool.true_and, ↓reduceIte]
  change Except.ok (sx32 v).toUInt32.toUInt64 = _
  rw [h]

theorem addImm (b s : ByteArray) (r : Regs) (d : SbpfReg) (v : UInt32) :
    Executes [.add64Imm d v] 1 1 b r s (setRegFn r d.mounted (r d.mounted + sx32 v)) s :=
  alu b s r _ .w64 .add d.mounted (.imm v) _ rfl rfl

theorem stackStore (b s : ByteArray) (r : Regs) (src : SbpfReg) (depth : Nat)
    (hs : s.size = 4096) (h10 : r 10 = stackRegionStart + 4096)
    (lo : 8 ≤ depth) (hi : depth ≤ 4096) :
    Executes [.stxdw .r10 src (SbpfHash.frame depth)] 1 1 b r s r
      (storeLE64 s (4096-depth) (r src.mounted) 8) := by
  apply one
  intro t pc cu
  let off := SbpfHash.frame depth
  have ho : off.toNat = 65536 - depth := by
    unfold off SbpfHash.frame
    rw [UInt16.toNat_sub, UInt16.toNat_ofNat']
    change (65536 - depth % 65536 + 0) % 65536 = _
    omega
  have tr := vault_stack_translate b s off true (by omega) (by omega) (Nat.le_of_eq hs.symm)
  rw [show off.toNat - 61440 = 4096-depth from by omega] at tr
  have cfg : ({text := t} : SvmProgram).memCfg = {} := rfl
  have grow (a : UInt64) : (vaultMem b s).growForWrite {} a 8 = vaultMem b s := rfl
  rw [svmV3RefStepAt, VaultPredicate.decoded_eq, VaultPredicate.decoded]
  change svmV3RefExec _ (.store .q 10 off (.reg src.mounted)) = _
  simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff,
    Nat.zero_le, decide_true, ↓reduceIte, cfg, h10, SvmMemSz.bytes, grow, tr,
    vault_stack_store, SvmOperand.evalSx, UInt64.ofNat_add]
  rfl

theorem load (b s : ByteArray) (r : Regs) (d base : SbpfReg) (off : UInt16) (loc : SvmLoc)
    (h : (vaultMem b s).translate {} (r base.mounted + sx16 off) 8 false = some loc) :
    Executes [.ldxdw d base off] 1 1 b r s
      (setRegFn r d.mounted ((vaultMem b s).load loc 8)) s := by
  apply one
  intro t pc cu
  have cfg : ({text := t} : SvmProgram).memCfg = {} := rfl
  rw [svmV3RefStepAt, VaultPredicate.decoded_eq, VaultPredicate.decoded]
  simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff,
    Nat.zero_le, decide_true, ↓reduceIte, cfg, SvmMemSz.bytes, h, UInt64.ofNat_add]
  rfl

theorem jeq (b s : ByteArray) (r : Regs) (d : SbpfReg) (imm : UInt32) (i : SbpfInsn)
    (heq : r d.mounted = sx32 imm) :
    Executes [.jeqImm d imm 1, i] 1 1 b r s r s := by
  apply single
  intro t pc cu
  rw [svmV3RefStepAt, VaultPredicate.decoded_eq, VaultPredicate.decoded]
  have target : UInt64.ofNat (svmJumpTarget (UInt64.ofNat pc).toNat 1) =
      UInt64.ofNat (pc+2) := by
    rw [svmJumpTarget, UInt64.ofNat_toNat, UInt64.ofNat_toNat, UInt64.ofNat_add,
      UInt64.add_assoc]
    rfl
  simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff,
    Nat.zero_le, decide_true, ↓reduceIte, heq, SvmOperand.evalSx, svmCondEval,
    svmCondEval64, beq_self_eq_true, target]
  rfl

end Executes

/-- Execute the emitter's two-half constant materialization on any distinct
pair of registers. The upper half survives MOV32 zero extension and all
registers other than destination and temporary keep their values. -/
theorem Executes.imm64 (b s : ByteArray) (r : Regs) (d tmp : SbpfReg) (v : UInt64)
    (hne : d.mounted ≠ tmp.mounted) :
    ∃ u, Executes (emitLoadImm64 d tmp v) 5 5 b r s u s ∧ u d.mounted = v ∧
      ∀ j : SvmReg, j ≠ d.mounted → j ≠ tmp.mounted → u j = r j := by
  have shift (q : Regs) : Executes [.lsh64 d tmp] 1 1 b q s
      (setRegFn q d.mounted (q d.mounted <<< (q tmp.mounted % 64))) s :=
    Executes.alu _ _ _ _ .w64 .lsh d.mounted (.reg tmp.mounted) _ rfl rfl
  have xor (q : Regs) : Executes [.xor64 d tmp] 1 1 b q s
      (setRegFn q d.mounted (q d.mounted ^^^ q tmp.mounted)) s :=
    Executes.alu _ _ _ _ .w64 .xor d.mounted (.reg tmp.mounted) _ rfl rfl
  have t := (Executes.mov32 b s r d (v >>> 32).toUInt32).append (Executes.mov32 _ _ _ tmp 32)
  have u := (t.append (shift _)).append (Executes.mov32 _ _ _ tmp v.toUInt32)
  refine ⟨_, u.append (xor _), ?_, ?_⟩
  · simp only [setRegFn, decide_eq_true_eq, hne, ↓reduceIte]
    exact loadImm64_reconstruct v
  · intro j neD neT
    simp only [setRegFn, decide_eq_true_eq, neD, neT, ↓reduceIte]

/-- A nonzero return survives the actual error arm. No suffix instruction
executes and the input bytes are unchanged. -/
theorem hash_error_exit :
    let r : Regs := fun _ => 1
    let code : List SbpfInsn := [.jeqImm .r0 0 1,.exit,.mov32Imm .r0 0,.exit]
    let words := (code.map encodeInsnWord).toArray
    EncodedAt words 0 code ∧ Returns code r .empty .empty (1,.empty) ∧
    runVault 4 (vaultState words 0 4 r .empty .empty) = some (1,.empty) := by
  intro r code words
  have he : EncodedAt words 0 code := by
    intro j op h
    simp only [words, Nat.zero_add, List.getElem?_toArray, List.getElem?_map, h, Option.map_some]
  have done : Returns code r .empty .empty (1,.empty) :=
    returns_jeq_one .r0 0 (by exact returns_exit)
  exact ⟨he,done,done words 0 4 (by decide) (by decide) he⟩

end Aurora.Target.ChainPackage
end
