module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveCpiSteps
public import Aurora.Target.AgaveBytes
public import Aurora.Target.AgaveCursorProof

/-! The return paths following PDA derivation and token execution.
A failed transfer propagates its status. Initialization checks a successful
derivation and the full 32-byte key before reaching its continuation. -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section
namespace Aurora.Target.ChainPackage.TokenCpi
open Aurora.Lift Aurora.Mounts.SvmMount Aurora.Target.SbpfV3 AgaveCursor

variable {b st : ByteArray} {r : Bank} {ix : Nat} {a : Nat → Nat}
    {tail : List SbpfInsn} {out : UInt64 × ByteArray}

@[expose] def afterCpi : List SbpfInsn := [.jeqImm .r0 0 1, .exit]

@[expose] def afterPda : List SbpfInsn :=
  [.mov64Reg .r1 .r0] ++ AgaveCursor.setError ++
    [.jeqImm .r1 0 1, .exit, .ldxdw .r1 .r10 (accountSlot 2)] ++
    (List.range 4).flatMap pdaWord

/-- Locate both calls and their exact remaining word streams. -/
theorem transfer_continuation :
    transferCheckedCode.drop 198 = .callSyscall syscallInvokeSignedC :: afterCpi := rfl

theorem pda_continuation (bumpOff pid : UInt16) :
    (checkVaultPda bumpOff pid).drop 27 =
    .callSyscall syscallCreateProgramAddress :: afterPda := rfl

private theorem compare (d : SbpfReg) (h0 : r 0 = agaveStatusInvalidAccountData)
    (ok : r d.mounted = 0 → Returns tail r b st out)
    (err : r d.mounted ≠ 0 → out = (agaveStatusInvalidAccountData,b)) :
    Returns (.jeqImm d 0 1 :: .exit :: tail) r b st out := by
  apply returns_jeq_one
  split <;> rename_i hz
  · exact ok (beq_iff_eq.mp hz)
  · rw [err (fun e => hz (beq_iff_eq.mpr e)), ← h0]
    exact returns_exit

/-- The outer program can update its vault only after syscall success.
All nonzero statuses, including custom token errors, are propagated exactly. -/
theorem afterCpi_returns
    (ok : r 0 = 0 → Returns tail r b st out)
    (err : r 0 ≠ 0 → out = (r 0,b)) :
    Returns (afterCpi ++ tail) r b st out := by
  apply returns_jeq_one
  split <;> rename_i hz
  · exact ok (beq_iff_eq.mp hz)
  · rw [err (fun e => hz (beq_iff_eq.mpr e))]
    exact returns_exit

private theorem output_word (i : Nat) (hi : i < 4)
    (h : Layout r b st a ix) :
    Executes [.ldxdw .r2 .r10 (frame (8*i))] 1 1 b r st
      (setRegFn r 2 (loadLE64 st (3072+8*i) 8)) st := by
  have hf : (frame (8*i)).toNat = 64512 + 8*i := by
    rw [frame, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have tr := vault_stack_translate b st (frame (8*i)) false (by omega) (by omega) h.stackSize
  rw [show (frame (8*i)).toNat - 61440 = 3072+8*i by omega] at tr
  exact Executes.load b st r .r2 .r10 (frame (8*i)) ⟨.stack,3072+8*i⟩ (by
    change (vaultMem b st).translate {} (r 10 + sx16 (frame (8*i))) 8 false = _
    rw [h.stackTop]
    exact tr)

private theorem account_word (i : Nat) (hi : i < 4)
    (h : Layout r b st a ix) (h1 : r 1 = addr (a 2)) :
    Executes [.ldxdw .r3 .r1 (UInt16.ofNat (8+8*i))] 1 1 b r st
      (setRegFn r 3 (loadLE64 b (a 2+8+8*i) 8)) st := by
  have ho : sx16 (UInt16.ofNat (8+8*i)) = UInt64.ofNat (8+8*i) := by
    have h' : (UInt16.ofNat (8+8*i)).toNat = 8+8*i :=
      UInt16.toNat_ofNat_of_lt' (by change 8+8*i < 2^16; omega)
    rw [← UInt64.toNat_inj, sx16_nonnegative _ (by omega), h',
      UInt64.toNat_ofNat_of_lt' (by change 8+8*i < 2^64; omega)]
  have size := h.space
  have room := h.valid 2 (by decide)
  exact Executes.load b st r .r3 .r1 _ ⟨.input 0,a 2+8+8*i⟩ (by
    change (vaultMem b st).translate {} (r 1 + sx16 (UInt16.ofNat (8+8*i))) 8 false = _
    rw [h1, ho, addr_add, ← Nat.add_assoc]
    exact AgaveCursor.translate _ _ _ _ (by omega) (by omega))

private theorem xor_eq (x y : UInt64) : x ^^^ y = 0 ↔ x = y := by
  rw [← UInt64.toBitVec_inj, UInt64.toBitVec_xor, show (0 : UInt64).toBitVec = 0#64 by rfl,
    BitVec.xor_eq_zero_iff, UInt64.toBitVec_inj]

private theorem pda_word (i : Nat) (hi : i < 4)
    (h : Layout r b st a ix) (h0 : r 0 = agaveStatusInvalidAccountData) (h1 : r 1 = addr (a 2))
    (k : ∀ u, Layout u b st a ix → u 0 = agaveStatusInvalidAccountData → u 1 = addr (a 2) →
      loadLE64 st (3072+8*i) 8 = loadLE64 b (a 2+8+8*i) 8 → Returns tail u b st out)
    (err : loadLE64 st (3072+8*i) 8 ≠ loadLE64 b (a 2+8+8*i) 8 →
      out = (agaveStatusInvalidAccountData,b)) :
    Returns (pdaWord i ++ tail) r b st out := by
  let x := loadLE64 st (3072+8*i) 8
  let y := loadLE64 b (a 2+8+8*i) 8
  have first := output_word i hi h
  have second := account_word i hi (r := setRegFn r 2 x) (h.regs rfl rfl rfl) h1
  have third := Executes.alu b st (setRegFn (setRegFn r 2 x) 3 y) (.xor64 .r2 .r3)
    .w64 .xor 2 (.reg 3) (x ^^^ y) rfl rfl
  refine first.thenReturns (Nat.le_refl 1) (second.thenReturns (Nat.le_refl 1) (third.thenReturns (Nat.le_refl 1) ?_))
  refine compare .r2 ?_ ?_ ?_
  · exact h0
  · exact fun eq => k _ (h.regs rfl rfl rfl) h0 h1 ((xor_eq x y).mp eq)
  · exact fun hn => err (fun eq => hn ((xor_eq x y).mpr eq))

private theorem pda_words (is : List Nat) (small : ∀ i ∈ is, i < 4)
    (h : Layout r b st a ix) (h0 : r 0 = agaveStatusInvalidAccountData) (h1 : r 1 = addr (a 2))
    (k : ∀ u, Layout u b st a ix → u 0 = agaveStatusInvalidAccountData →
      (∀ i ∈ is, loadLE64 st (3072+8*i) 8 = loadLE64 b (a 2+8+8*i) 8) → Returns tail u b st out)
    (err : ¬(∀ i ∈ is, loadLE64 st (3072+8*i) 8 = loadLE64 b (a 2+8+8*i) 8) →
      out = (agaveStatusInvalidAccountData,b)) :
    Returns (is.flatMap pdaWord ++ tail) r b st out := by
  induction is generalizing r with
  | nil => exact k r h h0 (by simp)
  | cons i is ih =>
    rw [List.flatMap_cons, List.append_assoc]
    refine pda_word i (small _ (.head _)) h h0 h1 ?_ (fun ne => err fun ok => ne (ok i (.head _)))
    intro u hu hu0 hu1 eq
    refine ih (fun j hj => small _ (.tail i hj)) hu hu0 hu1 ?_ ?_
    · intro v hv hv0 rest
      apply k _ hv hv0
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact eq
      · exact rest j hj
    · exact fun ne => err fun ok => ne fun j hj => ok j (.tail i hj)

private theorem setupError (b st : ByteArray) (r : Bank) :
    Executes AgaveCursor.setError 3 3 b r st
      (setRegFn (setRegFn (setRegFn r 0 4) 2 32) 0 agaveStatusInvalidAccountData) st := by
  have m := Executes.alu b st r (.mov64Imm .r0 4) .w64 .mov 0 (.imm 4) 4 rfl rfl
  have s := Executes.alu b st (setRegFn r 0 4) (.mov64Imm .r2 32) .w64 .mov 2 (.imm 32) 32 rfl rfl
  have l := Executes.alu b st (setRegFn (setRegFn r 0 4) 2 32) (.lsh64 .r0 .r2)
    .w64 .lsh 0 (.reg 2) agaveStatusInvalidAccountData rfl (by
      change Except.ok ((4 : UInt64) <<< ((32 : UInt64) % 64)) = _
      rw [show ((4 : UInt64) <<< ((32 : UInt64) % 64)) = agaveStatusInvalidAccountData by decide])
  exact (m.append s).append l

private theorem loadPda (h : Layout r b st a ix) :
    Executes [.ldxdw .r1 .r10 (accountSlot 2)] 1 1 b r st
      (setRegFn r 1 (addr (a 2))) st := by
  have tr := vault_stack_translate b st (accountSlot 2) false (by decide) (by decide) h.stackSize
  have saved := h.saved 2 (by decide)
  rw [← saved]
  exact Executes.load b st r .r1 .r10 (accountSlot 2) ⟨.stack,4088-8*2⟩ (by
    change (vaultMem b st).translate {} (r 10 + sx16 (accountSlot 2)) 8 false = _
    rw [h.stackTop]
    exact tr)

/-- Response to sol_create_program_address. No initialization write can be
reached on a nonzero status or even a single differing byte in the 32-byte
key. No digest injectivity or private-key assumption is needed. -/
theorem afterPda_returns (h : Layout r b st a ix)
    (ok : ∀ u, Layout u b st a ix → u 0 = agaveStatusInvalidAccountData → r 0 = 0 →
      st.extract 3072 3104 = b.extract (a 2+8) (a 2+40) → Returns tail u b st out)
    (bad : ¬(r 0 = 0 ∧ st.extract 3072 3104 = b.extract (a 2+8) (a 2+40)) →
      out = (agaveStatusInvalidAccountData,b)) :
    Returns (afterPda ++ tail) r b st out := by
  have hs := h.stackSize
  have hr := h.valid 2 (by decide)
  have bytes := words_iff_bytes st b 3072 (a 2+8) 4 (by omega) (by omega)
  have e := Executes.mov b st r .r1 .r0
  simp only [afterPda, List.append_assoc]
  refine e.thenReturns (Nat.le_refl 1) ?_
  refine (setupError _ _ _).thenReturns (Nat.le_refl 3) ?_
  refine compare .r1 rfl ?_ (fun ne => bad fun p => ne p.1)
  intro success
  let u := setRegFn (setRegFn (setRegFn (setRegFn r 1 (r 0)) 0 4) 2 32) 0 agaveStatusInvalidAccountData
  have hu : Layout u b st a ix := h.regs rfl rfl rfl
  refine (loadPda hu).thenReturns (Nat.le_refl 1) ?_
  refine pda_words (List.range 4) (fun _ hx => List.mem_range.mp hx)
    (hu.regs rfl rfl rfl) rfl rfl ?_ ?_
  · intro v hv he terms
    apply ok _ hv he success
    exact bytes.mp fun i hi => terms i (List.mem_range.mpr hi)
  · intro ne
    exact bad fun p => ne fun i hi => bytes.mpr p.2 i (List.mem_range.mp hi)

private theorem bumpLoad (h : Layout r b st a ix) :
    Executes [.ldxdw .r1 .r7 16] 1 1 b r st
      (setRegFn r 1 (loadLE64 b (ix+16) 8)) st := by
  have room := h.enough
  have size := h.space
  exact Executes.load b st r .r1 .r7 16 ⟨.input 0,ix+16⟩ (by
    change (vaultMem b st).translate {} (r 7 + UInt64.ofNat 16) 8 false = _
    rw [h.input, addr_add]
    exact AgaveCursor.translate _ _ _ _ (by omega) (by omega))

private theorem bumpShift (b st : ByteArray) (r : Bank) :
    Executes [.rsh64 .r1 .r2] 1 1 b r st (setRegFn r 1 (r 1 >>> (r 2 % 64))) st :=
  Executes.alu _ _ _ _ .w64 .rsh 1 (.reg 2) _ rfl rfl

private theorem bump_valid (x : UInt64) : x >>> 8 = 0 ↔ x.toNat < 256 := by
  rw [← UInt64.toNat_inj, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  change x.toNat / 256 = 0 ↔ _
  omega

@[expose] def bumpGuard : List SbpfInsn :=
  AgaveCursor.setError ++ [.ldxdw .r1 .r7 16, .mov32Imm .r2 8, .rsh64 .r1 .r2, .jeqImm .r1 0 1, .exit]

theorem bumpGuard_reject (h : Layout r b st a ix)
    (bad : 256 ≤ (loadLE64 b (ix+16) 8).toNat) :
    Returns (bumpGuard ++ tail) r b st (agaveStatusInvalidAccountData,b) := by
  have e := setupError b st r
  have m := bumpLoad (r := setRegFn (setRegFn (setRegFn r 0 4) 2 32) 0 agaveStatusInvalidAccountData)
    (h.regs rfl rfl rfl)
  have pre := ((e.append m).append (Executes.mov32 _ _ _ .r2 8)).append (bumpShift _ _ _)
  refine pre.thenReturns (Nat.le_refl 6) (compare .r1 rfl ?_ (fun _ => rfl))
  exact fun hz => False.elim (Nat.not_lt_of_ge bad ((bump_valid _).mp hz))

private theorem bumpGuard_ok (h : Layout r b st a ix)
    (ok : (loadLE64 b (ix+16) 8).toNat < 256) :
    ∃ u, Executes bumpGuard 7 7 b r st u st ∧ Layout u b st a ix := by
  have e := setupError b st r
  have m := bumpLoad (r := setRegFn (setRegFn (setRegFn r 0 4) 2 32) 0 agaveStatusInvalidAccountData)
    (h.regs rfl rfl rfl)
  have pre := ((e.append m).append (Executes.mov32 _ _ _ .r2 8)).append (bumpShift _ _ _)
  have done := pre.append (Executes.jeq _ _ _ .r1 0 .exit (by exact (bump_valid _).mpr ok))
  exact ⟨_, done, h.regs rfl rfl rfl⟩

private theorem loadState (h : Layout r b st a ix) :
    Executes [.ldxdw .r1 .r10 (accountSlot 0)] 1 1 b r st
      (setRegFn r 1 (addr (a 0))) st := by
  have tr := vault_stack_translate b st (accountSlot 0) false (by decide) (by decide) h.stackSize
  have saved := h.saved 0 (by decide)
  rw [← saved]
  exact Executes.load b st r .r1 .r10 (accountSlot 0) ⟨.stack,4088⟩ (by
    change (vaultMem b st).translate {} (r 10 + sx16 (accountSlot 0)) 8 false = _
    rw [h.stackTop]
    exact tr)

@[expose] def pdaFrame (a : Nat → Nat) (ix : Nat) (s : ByteArray) : ByteArray :=
  let s := put s 496 (addr (a 0) + 8)
  let s := put s 504 32
  let s := put s 512 (addr ix + 16)
  put s 520 1

private theorem seed_frame (h : Layout r b st a ix) (hs : st.size = 4096) :
    ∃ u, Executes (pdaSeeds .r7 16) 11 11 b r st u (pdaFrame a ix st) ∧
      Layout u b (pdaFrame a ix st) a ix := by
  have e := ((loadState h).append (Executes.mov _ _ _ .r2 .r1)).append
    (Executes.addImm _ _ _ .r2 8)
  have a1 := e.append (Executes.stackStore _ _ _ .r2 528 hs (by exact h.stackTop) (by decide) (by decide))
  have a2 := (a1.append (Executes.mov32 _ _ _ .r2 32)).append
    (Executes.stackStore _ _ _ .r2 520 (by rw [size_storeLE64, hs]) (by exact h.stackTop)
      (by decide) (by decide))
  have e2 := (a2.append (Executes.mov _ _ _ .r2 .r7)).append (Executes.addImm _ _ _ .r2 16)
  have a3 := e2.append (Executes.stackStore _ _ _ .r2 512
      (by simp only [size_storeLE64,hs]) (by exact h.stackTop) (by decide) (by decide))
  have a4 := (a3.append (Executes.mov32 _ _ _ .r2 1)).append
    (Executes.stackStore _ _ _ .r2 504 (by simp only [size_storeLE64,hs])
      (by exact h.stackTop) (by decide) (by decide))
  rw [pdaFrame, ← h.input]
  refine ⟨_, a4, ?_⟩
  exact ((((h.write 496 _ (by decide)).write 504 _ (by decide)).write
    512 _ (by decide)).write 520 _ (by decide)).regs rfl rfl rfl

@[expose] def pdaArguments : List SbpfInsn :=
  address .r1 seeds ++
    [.mov32Imm .r2 2, .mov64Reg .r3 .r7, .add64Imm .r3 152] ++
    address .r4 0 ++ [.mov32Imm .r5 0]

@[expose] def pdaPrepare : List SbpfInsn :=
  bumpGuard ++ pdaSeeds .r7 16 ++ pdaArguments

/-- Exact decomposition for the initialization instruction. r7+16 holds the
bump word. After the eight-byte length and 144 bytes of instruction data,
r7+152 is the true program id serialized by the loader. -/
theorem checkVaultPda_link :
    checkVaultPda 16 152 =
      pdaPrepare ++ (.callSyscall syscallCreateProgramAddress :: afterPda) := rfl

private theorem pdaArgs_exec (h : Layout r b st a ix) :
    ∃ u, Executes pdaArguments 8 8 b r st u st ∧ Layout u b st a ix ∧
      u 1 = ptr 496 ∧ u 2 = 2 ∧ u 3 = addr (ix+152) ∧ u 4 = ptr 0 ∧ u 5 = 0 := by
  have e := (Executes.mov b st r .r1 .r10).append
    (Executes.addImm _ _ _ .r1 (UInt32.ofNat (2^32 - 1024 + seeds)))
  have mid := ((e.append (Executes.mov32 _ _ _ .r2 2)).append
    (Executes.mov _ _ _ .r3 .r7)).append (Executes.addImm _ _ _ .r3 152)
  have done := ((mid.append (Executes.mov _ _ _ .r4 .r10)).append
    (Executes.addImm _ _ _ .r4 (UInt32.ofNat (2^32 - 1024)))).append
    (Executes.mov32 _ _ _ .r5 0)
  refine ⟨_,done,h.regs rfl rfl rfl,?_,rfl,?_,?_,rfl⟩
  · have z := stack_addr seeds (by decide)
    rw [← h.stackTop] at z
    exact z
  · change r 7 + UInt64.ofNat 152 = _
    rw [h.input, addr_add]
  · have z := stack_addr 0 (by decide)
    rw [← h.stackTop] at z
    exact z

/-- The prefix prepares precisely two seeds, the serialized state key and
the low byte of the checked bump. The output pointer targets the 32 bytes
read by afterPda_returns. No caller-controlled program-id or output pointer
is taken from instruction data. -/
theorem pda_prepares (h : Layout r b st a ix) (hs : st.size = 4096)
    (ok : (loadLE64 b (ix+16) 8).toNat < 256) :
    ∃ u s, Executes pdaPrepare 26 26 b r st u s ∧ Layout u b s a ix ∧
      u 1 = ptr 496 ∧ u 2 = 2 ∧ u 3 = addr (ix+152) ∧ u 4 = ptr 0 ∧ u 5 = 0 ∧
      loadLE64 s (3072+496) 8 = addr (a 0) + 8 ∧ loadLE64 s (3072+504) 8 = 32 ∧
      loadLE64 s (3072+512) 8 = addr ix + 16 ∧ loadLE64 s (3072+520) 8 = 1 := by
  obtain ⟨u, e, hu⟩ := bumpGuard_ok h ok
  obtain ⟨v, t, hv⟩ := seed_frame hu hs
  obtain ⟨w, z, hw, r1, r2, r3, r4, r5⟩ := pdaArgs_exec hv
  refine ⟨w, _, (e.append t).append z, hw, r1, r2, r3, r4, r5, ?_⟩
  simp (disch := first | decide | simp only [size_storeLE64,hs]; decide) only
    [pdaFrame, put, loadLE64_storeLE64_same, loadLE64_storeLE64_other, and_self]

/-- With the PDA syscall registered, the instruction at the handoff requests
the exact environment operation and returns to the guard's first word. -/
theorem pda_dispatch (s : SvmV3State) (hv : s.prog.version = .v3)
    (hc : s.prog.isSyscall syscallCreateProgramAddress = true)
    (hf : s.prog.text[s.pc.toNat]? = some (encodeInsnWord (.callSyscall syscallCreateProgramAddress)))
    (hm : 1 ≤ s.cu) :
    svmV3RefStep s = .envCall (mkSyscallReq syscallCreateProgramAddress)
      { s with pc := s.pc + 1, cu := s.cu - 1 } := by
  have resolved : resolveCall s.prog s.pc.toNat s.frames.length 0 syscallCreateProgramAddress =
      .syscall (mkSyscallReq syscallCreateProgramAddress) := by
    unfold resolveCall
    rw [hv, hc]
    rfl
  rw [VaultPredicate.step_encoded _ _ hv hf, VaultPredicate.decoded]
  simp only [svmV3RefExec, decide_eq_true hm, ↓reduceIte, resolved]
  rfl

end Aurora.Target.ChainPackage.TokenCpi
end
