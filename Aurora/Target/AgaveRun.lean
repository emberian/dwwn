module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveMemory
public import Aurora.Target.AgavePredicateCore
public import Aurora.Target.ChainPackageDefs

/-! Continuation rules for actual metered fetch/decode/execute. Branches may skip
an instruction, so remaining fuel is an upper bound, not an equality. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Mounts.SvmMount Aurora.Target.SbpfV3

abbrev Regs := SvmReg → UInt64

@[expose] def vaultState (t : Array UInt64) (pc cu : Nat) (r : Regs) (b stack : ByteArray) :
    SvmV3State :=
  ⟨r, UInt64.ofNat pc, [], vaultMem b stack, cu, { text := t }⟩

/-- Observe a top-level exit and the entire input region, including all account
metadata. An environment call, fault or timeout cannot discharge a return. -/
@[expose] def runVault : Nat → SvmV3State → Option (UInt64 × ByteArray)
  | 0, _ => none
  | fuel + 1, s =>
    match svmV3Machine.step s with
    | .next u => runVault fuel u
    | .halted u status =>
      if status == (u.regs 0).toNat then some (u.regs 0, u.mem.bytes (.input 0)) else none
    | _ => none

/-- Long-running permutation and field loops must keep fixed-register
reads independent of the number of preceding ALU operations. -/
@[expose] def runVaultFast (fuel : Nat) (s : SvmV3State) : Option (UInt64 × ByteArray) :=
  (runSvmUntilHalt fuel s).map fun t => (t.regs 0, t.mem.bytes (.input 0))

@[csimp] theorem runVault_csimp : runVault = runVaultFast := by
  funext fuel s
  unfold runVaultFast
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [runVault, runSvmUntilHalt]
    cases svmV3Machine.step s with
    | next t => simp only [periodically_eq, ih]
    | halted t status =>
      simp only
      split <;> rfl
    | _ => rfl

@[expose] def svmV3RefStepAt (i : SbpfInsn) (s : SvmV3State) :
    Aurora.Lift.IsaStepOutcome SvmV3State SvmSyscallReq :=
  match decodeSvmV3 (encodeInsnWord i) with
  | some op => svmV3RefExec s op
  | none => .fault faultUnsupportedInstr

@[expose] def EncodedAt (t : Array UInt64) (pc : Nat) (code : List SbpfInsn) : Prop :=
  ∀ j i, code[j]? = some i → t[pc + j]? = some (encodeInsnWord i)

/-- Uniform over the entire surrounding executable and any sufficient CU budget. -/
@[expose] def Returns (code : List SbpfInsn) (r : Regs) (b stack : ByteArray)
    (out : UInt64 × ByteArray) : Prop :=
  ∀ t pc cu, pc + code.length ≤ 2^64 → code.length ≤ cu → EncodedAt t pc code →
    runVault cu (vaultState t pc cu r b stack) = some out

private theorem advance {t : Array UInt64} {pc : Nat} {i : SbpfInsn} {tail : List SbpfInsn}
    (he : EncodedAt t pc (i :: tail)) : EncodedAt t (pc + 1) tail := by
  intro j x h
  rw [Nat.add_assoc, Nat.add_comm 1]
  exact he (j+1) x h

private theorem fetch {t : Array UInt64} {pc cu : Nat} {i : SbpfInsn} {tail : List SbpfInsn}
    {r : Regs} {b stack : ByteArray}
    (hp : pc < 2^64) (he : EncodedAt t pc (i :: tail)) :
    svmV3Machine.step (vaultState t pc (cu+1) r b stack) =
      svmV3RefStepAt i (vaultState t pc (cu+1) r b stack) := by
  have h : t[pc]? = some (encodeInsnWord i) := he 0 i rfl
  have hc : (UInt64.ofNat pc).toNat = pc := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hp]
  change svmV3RefStep _ = _
  rw [VaultPredicate.step_encoded _ i rfl, svmV3RefStepAt, VaultPredicate.decoded_eq]
  change t[(UInt64.ofNat pc).toNat]? = _
  rw [hc, h]

variable {i : SbpfInsn} {tail : List SbpfInsn} {r r' : Regs} {b b' stack stack' : ByteArray}
  {out : UInt64 × ByteArray}

theorem returns_step
    (h : ∀ (t : Array UInt64) (pc cu : Nat),
      svmV3RefStepAt i (vaultState t pc (cu+1) r b stack) =
        .next (vaultState t (pc+1) cu r' b' stack'))
    (k : Returns tail r' b' stack' out) : Returns (i::tail) r b stack out := by
  intro t pc cu hp hc he
  simp only [List.length_cons] at hp hc
  cases cu with
  | zero => omega
  | succ cu =>
    rw [runVault, fetch (by omega) he, h]
    exact k t (pc+1) cu (by omega) (by omega) (advance he)

theorem returns_alu (i : SbpfInsn) (w : SvmWidth) (op : SvmAluOp)
    (d : SvmReg) (src : SvmOperand) (val : UInt64)
    (hd : VaultPredicate.decoded i = .alu w op d src)
    (hv : svmAluEval .v3 w op src.isImm (r d) (src.evalSx r) = .ok val)
    (k : Returns tail (setRegFn r d val) b stack out) :
    Returns (i :: tail) r b stack out := by
  refine returns_step ?_ k
  intro t pc cu
  rw [svmV3RefStepAt, VaultPredicate.decoded_eq, hd]
  simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff,
    Nat.zero_le, decide_true, ↓reduceIte, hv, UInt64.ofNat_add]
  rfl

theorem returns_mov32 (d : SbpfReg) (v : UInt32)
    (k : Returns tail (setRegFn r d.mounted v.toUInt64) b stack out) :
    Returns (.mov32Imm d v :: tail) r b stack out := by
  refine returns_alu _ .w32 .mov d.mounted (.imm v) _ rfl ?_ k
  have hv : (sx32 v).toUInt32 = v := by
    apply UInt32.eq_of_toBitVec_eq
    change (v.toBitVec.signExtend 64).setWidth 32 = v.toBitVec
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi' : i < 64 := Nat.lt_trans hi (by decide)
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, hi', decide_true,
      Bool.true_and, ↓reduceIte]
  change Except.ok (sx32 v).toUInt32.toUInt64 = _
  rw [hv]

theorem returns_exit : Returns (.exit::tail) r b stack (r 0, b) := by
  intro t pc cu hp hc he
  simp only [List.length_cons] at hp hc
  cases cu with
  | zero => omega
  | succ cu =>
    rw [runVault, fetch (by omega) he, svmV3RefStepAt, VaultPredicate.decoded_eq,
      VaultPredicate.decoded]
    change (if (r 0).toNat == (r 0).toNat then some (r 0, b) else none) = _
    rw [beq_self_eq_true, ite_eq_left rfl]

private theorem vault_jump_pc (pc : Nat) (take : Bool) :
    (if take then UInt64.ofNat (svmJumpTarget (UInt64.ofNat pc).toNat 1)
     else UInt64.ofNat pc + 1) = UInt64.ofNat (if take then pc+1+1 else pc+1) := by
  cases take <;>
    simp only [svmJumpTarget, UInt64.ofNat_toNat, show sx16 1 = 1 by decide,
      Bool.false_eq_true, ↓reduceIte, UInt64.ofNat_add] <;> rfl

private theorem vault_jump_step (reg : SbpfReg) (imm : UInt32) (t : Array UInt64)
    (pc cu : Nat) (regs : Regs) (input st : ByteArray) :
    svmV3RefStepAt (.jeqImm reg imm 1) (vaultState t pc (cu+1) regs input st) =
      .next (vaultState t (if regs reg.mounted == sx32 imm then pc+1+1 else pc+1) cu regs input st) := by
  rw [svmV3RefStepAt, VaultPredicate.decoded_eq, VaultPredicate.decoded]
  exact congrArg (fun q => Aurora.Lift.IsaStepOutcome.next
    ({vaultState t pc cu regs input st with pc := q}))
      (vault_jump_pc pc (regs reg.mounted == sx32 imm))

theorem returns_jeq_one (reg : SbpfReg) (imm : UInt32)
    (k : Returns (if r reg.mounted == sx32 imm then tail else i::tail) r b stack out) :
    Returns (.jeqImm reg imm 1 :: i :: tail) r b stack out := by
  intro t pc cu hp hc he
  simp only [List.length_cons] at hp hc
  cases cu with
  | zero => omega
  | succ cu =>
    rw [runVault, fetch (by omega) he, vault_jump_step]
    by_cases h : (r reg.mounted == sx32 imm) = true
    · rw [ite_eq_left h] at k ⊢
      exact k t (pc+1+1) cu (by omega) (by omega) (advance (advance he))
    · rw [ite_eq_right h] at k ⊢
      exact k t (pc+1) cu (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega) (advance he)


theorem returns_load (dst : SbpfReg) (off : UInt16) (h6 : r 6 = inputRegionStart)
    (h : off.toNat < 32768) (hb : off.toNat + 8 ≤ b.size)
    (k : Returns tail (setRegFn r dst.mounted (loadLE64 b off.toNat 8)) b stack out) :
    Returns (.ldxdw dst .r6 off :: tail) r b stack out := by
  refine returns_step ?_ k
  intro t pc cu
  rw [svmV3RefStepAt, VaultPredicate.decoded_eq, VaultPredicate.decoded]
  have ht : (vaultMem b stack).translate ({text := t} : SvmProgram).memCfg
      (r SbpfReg.r6.mounted + sx16 off) 8 false =
        some ⟨.input 0, off.toNat⟩ := by
    change (vaultMem b stack).translate {} (r 6 + sx16 off) 8 false = _
    rw [h6, vault_translate b stack off false h hb]
  change svmV3RefExec _ (.load .q dst.mounted SbpfReg.r6.mounted off) = _
  simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff,
    Nat.zero_le, decide_true, ↓reduceIte, ht, SvmMemSz.bytes, vault_load, UInt64.ofNat_add]
  rfl

end Aurora.Target.ChainPackage
end
