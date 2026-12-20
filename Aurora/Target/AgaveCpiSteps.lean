module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveTokenCpi
public import Aurora.Target.AgaveCursorMemory

/-!
# Instruction-level CPI preparation

The mounted VM supplies fetch, decode, ALU operations, bounds checks and stores.
The observation stops at the first environment call, so a proof of this
observation establishes a handoff, not token program correctness. The latter
runs in the deployment tests against the actual SPL program.
-/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage.TokenCpi
open Aurora.Lift Aurora.Mounts.SvmMount Aurora.Target.SbpfV3 AgaveCursor

@[expose] def toRequest : Nat → SvmV3State → Option (SvmSyscallReq × SvmV3State)
  | 0, _ => none
  | n+1, s =>
    match svmV3Machine.step s with
    | .next t => toRequest n t
    | .envCall req t => some (req, t)
    | _ => none

abbrev Bank := SvmReg → UInt64

@[expose] def init (p : SvmProgram) (pc cu : Nat) (r : Bank) (b stack : ByteArray) : SvmV3State :=
  ⟨r, UInt64.ofNat pc, [], vaultMem b stack, cu, p⟩

/-- Parametric in the surrounding program and budget. The successful request
retains the complete input image up to the syscall boundary. -/
@[expose] def Requests (code : List SbpfInsn) (r : Bank) (b st : ByteArray)
    (Q : UInt32 → Bank → ByteArray → Prop) : Prop :=
  ∀ p pc cu, p.version = .v3 → p.vasAdjust = false →
    p.isSyscall syscallInvokeSignedC = true →
    pc + code.length ≤ 2^64 → code.length ≤ cu → EncodedAt p.text pc code →
    ∃ req s stack, toRequest cu (init p pc cu r b st) = some (req,s) ∧
      s.mem = vaultMem b stack ∧ Q req.key s.regs stack

variable {i : SbpfInsn} {tail : List SbpfInsn} {r r' : Bank} {b st st' : ByteArray}
    {Q : UInt32 → Bank → ByteArray → Prop}

private theorem advance {t : Array UInt64} {pc : Nat}
    (he : EncodedAt t pc (i :: tail)) : EncodedAt t (pc + 1) tail := by
  intro j x h
  rw [Nat.add_assoc, Nat.add_comm 1]
  exact he (j+1) x h

private theorem fetch {p : SvmProgram} {pc cu : Nat}
    (hv : p.version = .v3) (hp : pc < 2^64) (he : EncodedAt p.text pc (i :: tail)) :
    svmV3Machine.step (init p pc (cu+1) r b st) =
      svmV3RefExec (init p pc (cu+1) r b st) (VaultPredicate.decoded i) := by
  apply VaultPredicate.step_encoded _ _ hv
  change p.text[(UInt64.ofNat pc).toNat]? = _
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hp]
  exact he 0 i rfl

theorem step
    (h : ∀ (p : SvmProgram) (pc cu : Nat), p.version = .v3 → p.memCfg = {} →
      svmV3RefExec (init p pc (cu+1) r b st) (VaultPredicate.decoded i) =
        .next (init p (pc+1) cu r' b st'))
    (k : Requests tail r' b st' Q) : Requests (i :: tail) r b st Q := by
  intro p pc cu hv ha hc hp hm he
  simp only [List.length_cons] at hp hm
  cases cu with
  | zero => omega
  | succ cu =>
    have cfg : p.memCfg = {} := by
      rw [SvmProgram.memCfg, SvmProgram.stackGaps, hv, ha]
      rfl
    rw [show toRequest (cu+1) (init p pc (cu+1) r b st) =
        toRequest cu (init p (pc+1) cu r' b st') by
      rw [toRequest, fetch hv (by omega) he, h p pc cu hv cfg]]
    exact k p (pc+1) cu hv ha hc (by omega) (by omega) (advance he)

theorem call (done : Q syscallInvokeSignedC r st) :
    Requests (.callSyscall syscallInvokeSignedC :: tail) r b st Q := by
  intro p pc cu hv ha hc hp hm he
  simp only [List.length_cons] at hp hm
  cases cu with
  | zero => omega
  | succ cu =>
    refine ⟨mkSyscallReq syscallInvokeSignedC, init p (pc+1) cu r b st, st, ?_, rfl, done⟩
    have resolved : resolveCall p (UInt64.ofNat pc).toNat 0 0 syscallInvokeSignedC =
        .syscall (mkSyscallReq syscallInvokeSignedC) := by
      unfold resolveCall
      rw [hv, hc]
      rfl
    rw [toRequest, fetch hv (by omega) he, VaultPredicate.decoded]
    simp only [svmV3RefExec, init, Nat.succ_le_succ_iff, Nat.zero_le,
      decide_true, ↓reduceIte, List.length_nil, resolved, UInt64.ofNat_add]
    rfl

theorem alu (w : SvmWidth) (op : SvmAluOp) (d : SvmReg) (src : SvmOperand)
    (v : UInt64) (hd : VaultPredicate.decoded i = .alu w op d src)
    (hv : svmAluEval .v3 w op src.isImm (r d) (src.evalSx r) = .ok v)
    (k : Requests tail (setRegFn r d v) b st Q) :
    Requests (i :: tail) r b st Q := by
  refine step ?_ k
  intro p pc cu hv' _
  simp only [hd, svmV3RefExec, init, Nat.succ_sub_one, Nat.succ_le_succ_iff, Nat.zero_le,
    decide_true, ↓reduceIte, hv', hv, UInt64.ofNat_add]
  rfl

theorem mov (d s : SbpfReg)
    (k : Requests tail (setRegFn r d.mounted (r s.mounted)) b st Q) :
    Requests (.mov64Reg d s :: tail) r b st Q :=
  alu .w64 .mov d.mounted (.reg s.mounted) _ rfl rfl k

theorem immediate (d : SbpfReg) (v : UInt32)
    (k : Requests tail (setRegFn r d.mounted v.toUInt64) b st Q) :
    Requests (.mov32Imm d v :: tail) r b st Q := by
  refine alu .w32 .mov d.mounted (.imm v) _ rfl ?_ k
  have hv : (sx32 v).toUInt32 = v := by
    apply UInt32.eq_of_toBitVec_eq
    change (v.toBitVec.signExtend 64).setWidth 32 = v.toBitVec
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have h' : j < 64 := Nat.lt_trans hj (by decide)
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hj, h', decide_true,
      Bool.true_and, ↓reduceIte]
  change Except.ok (sx32 v).toUInt32.toUInt64 = _
  rw [hv]

theorem bump (d : SbpfReg) (v : UInt32)
    (k : Requests tail (setRegFn r d.mounted (r d.mounted + sx32 v)) b st Q) :
    Requests (.add64Imm d v :: tail) r b st Q :=
  alu .w64 .add d.mounted (.imm v) _ rfl rfl k

/-- The first 544 bytes starting at r10−1024 hold the entire ABI. -/
abbrev fp : UInt64 := stackRegionStart + 4096
abbrev ptr (n : Nat) : UInt64 := stackRegionStart + UInt64.ofNat (3072 + n)
abbrev put (s : ByteArray) (n : Nat) (v : UInt64) : ByteArray := storeLE64 s (3072+n) v 8

theorem stack_addr (off : Nat) (h : off ≤ 544) :
    fp + sx32 (UInt32.ofNat (2^32-1024+off)) = ptr off := by
  let x := UInt32.ofNat (2^32-1024+off)
  have hx : x.toNat = 2^32-1024+off := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have high : x.toBitVec.msb = true := by
    rw [BitVec.msb_eq_true_iff_two_mul_ge, UInt32.toNat_toBitVec]; omega
  have sign : (sx32 x).toNat = x.toNat + (2^64 - 2^32) := by
    change (x.toBitVec.signExtend 64).toNat = _
    rw [BitVec.toNat_signExtend, high, BitVec.toNat_setWidth_of_le (by decide)]
    rfl
  rw [← UInt64.toNat_inj, UInt64.toNat_add, sign, hx, ptr, UInt64.toNat_add stackRegionStart (UInt64.ofNat (3072+off)),
    UInt64.toNat_ofNat']
  change (0x200001000 + _)%2^64 = (0x200000000 + (3072+off)%2^64)%2^64
  omega

theorem stack (d : SbpfReg) (off : Nat) (h : off ≤ 544) (hr : r 10 = fp)
    (k : Requests tail (setRegFn (setRegFn r d.mounted fp) d.mounted (ptr off)) b st Q) :
    Requests (address d off ++ tail) r b st Q := by
  apply mov
  apply bump
  have hd : SbpfReg.r10.mounted = 10 := rfl
  have get (u : Bank) (reg : SvmReg) (v : UInt64) : setRegFn u reg v reg = v := by
    simp [setRegFn]
  rw [hd, hr, get, stack_addr off h]
  exact k

theorem store (src : SbpfReg) (n : Nat) (hn : n+8 ≤ 544)
    (hr : r 10 = fp) (hs : 4096 ≤ st.size)
    (k : Requests tail r b (put st n (r src.mounted)) Q) :
    Requests (.stxdw .r10 src (frame n) :: tail) r b st Q := by
  refine step ?_ k
  intro p pc cu _ cfg
  have hf : (frame n).toNat = 64512 + n := by
    rw [frame, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hg (a : UInt64) : (vaultMem b st).growForWrite {} a 8 = vaultMem b st := rfl
  have ht := vault_stack_translate b st (frame n) true (by omega) (by omega) hs
  rw [show (frame n).toNat - 61440 = 3072 + n by omega] at ht
  rw [VaultPredicate.decoded]
  simp only [svmV3RefExec, init, Nat.succ_sub_one, Nat.succ_le_succ_iff, Nat.zero_le,
    decide_true, ↓reduceIte, cfg, SvmMemSz.bytes, hg, show SbpfReg.r10.mounted = 10 by rfl,
    hr, fp, ht, vault_stack_store, SvmOperand.evalSx, UInt64.ofNat_add]
  rfl

theorem record (d : SbpfReg) (n : Nat) (a : Nat) (hn : n < 8)
    (hr : r 10 = fp) (hs : 4096 ≤ st.size)
    (slot : loadLE64 st (4088-8*n) 8 = addr a)
    (k : Requests tail (setRegFn r d.mounted (addr a)) b st Q) :
    Requests (.ldxdw d .r10 (accountSlot n) :: tail) r b st Q := by
  refine step ?_ k
  intro p pc cu _ cfg
  have hf : (accountSlot n).toNat = 65528 - 8*n := by
    rw [accountSlot, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have ht := vault_stack_translate b st (accountSlot n) false (by omega) (by omega) hs
  rw [show (accountSlot n).toNat - 61440 = 4088 - 8*n by omega] at ht
  rw [VaultPredicate.decoded]
  simp only [svmV3RefExec, init, Nat.succ_sub_one, Nat.succ_le_succ_iff, Nat.zero_le,
    decide_true, ↓reduceIte, cfg, SvmMemSz.bytes, show SbpfReg.r10.mounted = 10 by rfl,
    hr, fp, ht, vault_stack_load, slot, UInt64.ofNat_add]
  rfl

theorem load (sz : SvmMemSz) (d s : SvmReg) (n a : Nat)
    (hd : VaultPredicate.decoded i = .load sz d s (UInt16.ofNat n))
    (hn : n < 32768) (hr : r s = addr a) (h : a+n < 2^32) (hb : a+n+sz.bytes ≤ b.size)
    (k : Requests tail (setRegFn r d (loadLE64 b (a+n) sz.bytes)) b st Q) :
    Requests (i :: tail) r b st Q := by
  refine step ?_ k
  intro p pc cu _ cfg
  have ho : sx16 (UInt16.ofNat n) = UInt64.ofNat n := by
    have ho : (UInt16.ofNat n).toNat = n := UInt16.toNat_ofNat_of_lt' (by change n < 2^16; omega)
    rw [← UInt64.toNat_inj, sx16_nonnegative _ (by omega), ho, UInt64.toNat_ofNat_of_lt' (by change n < 2^64; omega)]
  have ht := AgaveCursor.translate b st (a+n) sz.bytes h hb
  rw [hd]
  simp only [svmV3RefExec, init, Nat.succ_sub_one, Nat.succ_le_succ_iff, Nat.zero_le,
    decide_true, ↓reduceIte, cfg, hr, ho, addr_add, ht, UInt64.ofNat_add]
  rfl

theorem zero_skip (reg : SbpfReg) (heq : r reg.mounted = 0)
    (k : Requests tail r b st Q) :
    Requests (.jeqImm reg 0 1 :: .exit :: tail) r b st Q := by
  intro p pc cu hv ha hc hp hm he
  simp only [List.length_cons] at hp hm
  cases cu with
  | zero => omega
  | succ cu =>
    have take : svmV3RefExec (init p pc (cu+1) r b st) (.jmp .w64 .eq reg.mounted (.imm 0) 1) =
        .next (init p (pc+1+1) cu r b st) := by
      simp only [svmV3RefExec, init, Nat.succ_sub_one, Nat.succ_le_succ_iff, Nat.zero_le,
        decide_true, ↓reduceIte, svmCondEval, svmCondEval64, heq, SvmOperand.evalSx,
        show sx32 0 = 0 by decide, beq_self_eq_true, svmJumpTarget,
        UInt64.ofNat_toNat, show sx16 1 = 1 by decide, UInt64.ofNat_add]
      rfl
    rw [show toRequest (cu+1) (init p pc (cu+1) r b st) =
        toRequest cu (init p (pc+1+1) cu r b st) by
      rw [toRequest, fetch hv (by omega) he, VaultPredicate.decoded, take]]
    exact k p (pc+1+1) cu hv ha hc (by omega) (by omega) (advance (advance he))

theorem write_ptr (field : UInt32) (off : Nat) (hn : off + 8 ≤ 544)
    (hr : r 10 = fp) (hs : 4096 ≤ st.size)
    (k : Requests tail (setRegFn (setRegFn r 2 (r 1)) 2 (r 1 + sx32 field)) b
      (put st off (r 1 + sx32 field)) Q) :
    Requests (point field off ++ tail) r b st Q := by
  apply mov
  apply bump
  refine store .r2 off hn ?_ hs k
  exact hr

theorem slot_preserved (st : ByteArray) (k off : Nat) (v : UInt64)
    (hk : k < 8) (hn : off + 8 ≤ 544) :
    loadLE64 (put st off v) (4088-8*k) 8 = loadLE64 st (4088-8*k) 8 :=
  loadLE64_storeLE64_other _ _ _ _ (by omega)

/-- An account header needs its first 88 bytes mapped. No assumption is
made about the absolute offset fitting in a signed displacement. -/
structure Layout (r : Bank) (b st : ByteArray) (a : Nat → Nat) (ix : Nat) : Prop where
  valid : ∀ k, k < 8 → a k + 88 ≤ b.size
  saved : ∀ k, k < 8 → loadLE64 st (4088-8*k) 8 = addr (a k)
  space : b.size < 2^32
  mint : a 4 + 133 ≤ b.size
  enough : ix + 32 ≤ b.size
  stackSize : 4096 ≤ st.size
  input : r 7 = addr ix
  state : r 8 = addr (a 0) + 88
  stackTop : r 10 = fp

variable {a : Nat → Nat} {ix : Nat}

theorem Layout.write (h : Layout r b st a ix) (off : Nat) (v : UInt64)
    (hn : off + 8 ≤ 544) : Layout r b (put st off v) a ix := by
  refine ⟨h.valid, ?_, h.space, h.mint, h.enough, ?_, h.input, h.state, h.stackTop⟩
  · intro k hk
    rw [slot_preserved _ _ _ _ hk hn, h.saved k hk]
  · rw [put, size_storeLE64]; exact h.stackSize

theorem Layout.regs (h : Layout r b st a ix) (hi : r' 7 = r 7) (hs : r' 8 = r 8)
    (hf : r' 10 = r 10) : Layout r' b st a ix :=
  ⟨h.valid, h.saved, h.space, h.mint, h.enough, h.stackSize, hi.trans h.input, hs.trans h.state, hf.trans h.stackTop⟩

end Aurora.Target.ChainPackage.TokenCpi
end
