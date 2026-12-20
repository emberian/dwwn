module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.BonsaiVaultElf
public import Aurora.Target.AgaveCpiReadback
public import Aurora.Target.AgaveCpiResponse
public import Aurora.Target.AgaveCursorProof

/-! Link the cursor's saved stack slots to the exact invocation observed
when the mounted VM executes the checked transfer block. This is the caller
boundary. Actual nested execution is checked with the external SPL runtime. -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section
namespace Aurora.Target.ChainPackage.TokenCpi
open Aurora.Lift Aurora.Mounts.SvmMount Aurora.Target.SbpfV3 AgaveCursor

variable {b st : ByteArray} {r : Bank} {ix : Nat} {a : Nat → Nat}
    {tail : List SbpfInsn} {Q : UInt32 → Bank → ByteArray → Prop}

/-- VM byte addresses of actual accounts from their aligned v1 lengths. -/
@[expose] def positions (ds : List Nat) (k : Nat) := skipRecords 8 (ds.take k)

private theorem before_trailer (ds : List Nat) (p i : Nat) (hi : i < ds.length) :
    skipRecords p (ds.take i) + 10336 ≤ skipRecords p ds := by
  induction ds generalizing p i with
  | nil => contradiction
  | cons n ds ih =>
    cases i with
    | zero =>
      have mono (m : Nat) : m ≤ skipRecords m ds := by
        clear ih hi
        induction ds generalizing m with
        | nil => exact Nat.le_refl _
        | cons n ds ih =>
          rw [skipRecords_cons]
          exact Nat.le_trans (Nat.le_add_right _ _) (ih _)
      rw [List.take_zero, skipRecords_cons]
      apply Nat.le_trans _ (mono _)
      change p + 10336 ≤ p + stride n
      unfold stride
      omega
    | succ i =>
      rw [List.take_succ_cons, skipRecords_cons, skipRecords_cons]
      exact ih _ _ (Nat.lt_of_succ_lt_succ hi)

theorem cursor_layout (ds : List Nat) (n : ds.length = 8) (hs : 4096 ≤ st.size)
    (space : b.size < 2^32) (enough : skipRecords 8 ds + 32 ≤ b.size)
    (input : r 7 = addr (skipRecords 8 ds))
    (state : r 8 = addr 8 + 88) (top : r 10 = fp) :
    Layout r b (saveAll st 0 8 ds) (positions ds) (skipRecords 8 ds) := by
  have room (j : Nat) (h : j < 8) : positions ds j + 10336 ≤ skipRecords 8 ds :=
    before_trailer ds 8 j (by omega)
  refine ⟨?_, ?_, space, ?_, enough, ?_, input, state, top⟩
  · intro k hk
    have := room k hk
    omega
  · intro k hk
    have saved := saved_pointer st 0 8 ds k (by omega) (by omega) hs
    rw [Nat.zero_add] at saved
    exact saved
  · have := room 4 (by decide)
    omega
  · rw [saveAll_size]; exact hs

/-- C ABI by field. The token program sees exactly two signer metas and one
derived signer. The owner's authority therefore comes from the transaction.
The transfer packet is tag 12 at offset 479, all eight amount bytes at 480,
and the mint-checked decimal byte at 488. -/
@[expose] def transferRequest (a : Nat → Nat) (ix : Nat) (b : ByteArray)
    (key : UInt32) (r : Bank) (s : ByteArray) : Prop :=
  key = syscallInvokeSignedC ∧ Args r ∧ Layout r b s a ix ∧
  (read s 0 = addr (a 7) + 8 ∧ read s 8 = ptr 40 ∧ read s 16 = 6 ∧
   read s 24 = ptr 479 ∧ read s 32 = 10) ∧
  (read s 472 = 0x0c00000000000000 ∧ read s 480 = loadLE64 b (ix+16) 8 ∧
   read s 488 = loadLE64 b (a 4+132) 1) ∧
  (read s 496 = addr (a 0) + 8 ∧ read s 504 = 32 ∧
   read s 512 = addr (a 0) + 88 + 8 ∧ read s 520 = 1 ∧
   read s 528 = ptr 496 ∧ read s 536 = 2) ∧
  Role b s 0 (a 3) 1 ∧ Role b s 1 (a 4) 0 ∧ Role b s 2 (a 5) 1 ∧
  Role b s 3 (a 6) 0 ∧ Role b s 4 (a 2) 256 ∧ Role b s 5 (a 1) 256

theorem transferChecked_handoff (h : Layout r b st a ix)
    (sameDecimals : loadLE64 b (ix+24) 8 = loadLE64 b (a 4+132) 1) :
    Requests (transferCheckedCode ++ tail) r b st (transferRequest a ix b) := by
  intro p pc cu hv ha hc hp hm he
  obtain ⟨req,s,t,run,input,key,args,e,layout⟩ :=
    transferChecked_requests h sameDecimals p pc cu hv ha hc hp hm he
  subst t
  have packetOk := cpiFrame_packet a ix b st h.stackSize
  have roles := cpiFrame_roles a ix b st h.stackSize
  exact ⟨req,s,_,run,input,key,args,layout,cpiFrame_header a ix b st h.stackSize,
    ⟨packetOk.1,packetOk.2.1,packetOk.2.2.trans sameDecimals⟩, cpiFrame_pda a ix b st h.stackSize,
    roles 0 3 1 (by decide), roles 1 4 0 (by decide), roles 2 5 1 (by decide),
    roles 3 6 0 (by decide), roles 4 2 256 (by decide), roles 5 1 256 (by decide)⟩

private theorem load_zeros (n i w : Nat) (h : i+w ≤ n) :
    loadLE64 (zeroBytes n) i w = 0 := by
  suffices hzero : loadLE (zeroBytes n) i w = 0 by rw [loadLE64,hzero]; rfl
  induction w generalizing i with
  | zero => rfl
  | succ w ih =>
    have hz : (zeroBytes n).get! i = 0 := by
      have hi : i < (Array.replicate n (0 : UInt8)).size := by rw [Array.size_replicate]; omega
      change (Array.replicate n (0 : UInt8))[i]! = _
      rw [getElem!_pos (Array.replicate n (0 : UInt8)) i hi, Array.getElem_replicate]
    rw [loadLE, hz, ih _ (by omega)]
    rfl

/-- A closed witness for the pointer and syscall boundary. The account
sizes are those of the base settlement layout. The zero-filled data model
only concerns pointer preparation, not token authorization. -/
theorem request_witness :
    let ds := [2560,0,0,165,82,165,355,0]
    let a := positions ds
    let b := zeroBytes 86192
    let r : Bank := fun i => if i = 7 then addr 86040 else if i = 8 then addr 8 + 88
                            else if i = 10 then fp else 0
    let st := saveAll (zeroBytes 4096) 0 8 ds
    Layout r b st a 86040 ∧
    Requests (transferCheckedCode ++ [.exit]) r b st (transferRequest a 86040 b) ∧
    disjoint 472 5 := by
  intro ds a b r st
  have len : ds.length = 8 := rfl
  have size : b.size = 86192 := Array.size_replicate
  have pos : skipRecords 8 ds = 86040 := by decide +kernel
  have h : Layout r b st a 86040 := by
    rw [← pos]
    exact cursor_layout ds len (Nat.le_of_eq Array.size_replicate.symm)
      (by rw [size]; decide) (by rw [size,pos]; decide) (by rw [pos]; rfl) rfl rfl
  have hd : loadLE64 b (86040+24) 8 = loadLE64 b (a 4+132) 1 := by
    exact (load_zeros 86192 _ _ (by decide)).trans (load_zeros 86192 _ _ (by decide +kernel)).symm
  exact ⟨h, transferChecked_handoff h hd, by unfold disjoint; omega⟩

@[expose] def testLengths : List Nat := [2560,0,0,165,82,165,355,0]

@[expose] def testRegs (status : UInt64) : Bank := fun i =>
  if i = 7 then addr 86040 else if i = 8 then addr 8 + 88
  else if i = 10 then fp else if i = 0 then status else 0

@[expose] def testStack := saveAll (zeroBytes 4096) 0 8 testLengths

private theorem test_layout (status : UInt64) (input : ByteArray) (size : input.size = 86192) :
    Layout (testRegs status) input testStack (positions testLengths) 86040 := by
  have pos : skipRecords 8 testLengths = 86040 := by decide +kernel
  rw [← pos]
  exact cursor_layout testLengths rfl (Nat.le_of_eq Array.size_replicate.symm)
    (by rw [size]; decide) (by rw [size,pos]; decide) (by rw [pos]; rfl) rfl rfl

/-- Show that actual encoded instructions reach the environment with
known instruction and seed pointers. This instantiates both the arbitrary
placement hypothesis and the signer privilege assertions. -/
theorem encoded_invocation_witness :
    let s := zeroBytes 86192
    let code : List SbpfInsn := transferCheckedCode ++ [.exit]
    let p : SvmProgram := { text := (code.map encodeInsnWord).toArray,
                            isSyscall := fun k => k == syscallInvokeSignedC }
    ∃ req z, toRequest 202 (init p 0 202 (testRegs 0) s testStack) = some (req,z) ∧
      req.key = syscallInvokeSignedC ∧ Args z.regs ∧
      Role s z.mem.stack 4 (positions testLengths 2) 256 ∧
      Role s z.mem.stack 5 (positions testLengths 1) 256 := by
  intro s code p
  have he : EncodedAt p.text 0 code := by
    intro j i h
    simp only [p, List.getElem?_toArray, List.getElem?_map, Nat.zero_add, h, Option.map_some]
  have len : code.length = 202 := by decide +kernel
  have h := test_layout 0 s Array.size_replicate
  have hd : loadLE64 s (86040+24) 8 = loadLE64 s (positions testLengths 4+132) 1 :=
    (load_zeros 86192 _ _ (by decide)).trans (load_zeros 86192 _ _ (by decide +kernel)).symm
  obtain ⟨req,z,t,run,eq,key,args,_,_,_,_,_,_,_,_,pda,owner⟩ :=
    transferChecked_handoff (tail := [.exit]) h hd p 0 202 rfl rfl rfl
      (by change 0 + code.length ≤ _; rw [len]; decide)
      (Nat.le_of_eq len) he
  refine ⟨req,z,run,key,args,?_⟩
  rw [eq]
  exact ⟨pda,owner⟩

/-- A failed token CPI cannot reach even a success-only continuation.
The PDA guard likewise rejects an invalid environment output status. -/
theorem response_witness :
    let b := zeroBytes 86192
    let finish : List SbpfInsn := [.mov32Imm .r0 0, .exit]
    let bad := storeLE64 b (86040+16) 256 8
    Returns (afterCpi ++ finish) (testRegs 1) b testStack (1,b) ∧
    Returns (afterPda ++ finish) (testRegs 1) b testStack (agaveStatusInvalidAccountData,b) ∧
    Returns (bumpGuard ++ finish) (testRegs 0) bad testStack (agaveStatusInvalidAccountData,bad) := by
  intro b finish bad
  have fail : testRegs 1 0 ≠ 0 := by change (1 : UInt64) ≠ 0; decide
  have good : b.size = 86192 := Array.size_replicate
  have badSize : bad.size = 86192 := by unfold bad; rw [size_storeLE64, good]
  refine ⟨afterCpi_returns (fun hz => (fail hz).elim) (fun _ => rfl),
    afterPda_returns (test_layout _ _ good) (fun _ _ _ hz => (fail hz).elim) (fun _ => rfl),
    bumpGuard_reject (test_layout _ _ badSize) ?_⟩
  unfold bad
  rw [loadLE64_storeLE64_same _ _ _ (by rw [good]; decide)]
  decide

theorem pda_witness :
    let b := zeroBytes 86192
    let p : SvmProgram :=
      { text := #[encodeInsnWord (.callSyscall syscallCreateProgramAddress)]
        isSyscall := fun k => k == syscallCreateProgramAddress }
    ∃ r s, Executes pdaPrepare 26 26 b (testRegs 0) testStack r s ∧
      r 3 = addr (86040+152) ∧
      svmV3RefStep (init p 0 1 r b s) =
        .envCall (mkSyscallReq syscallCreateProgramAddress) (init p 1 0 r b s) := by
  intro b p
  have sz : testStack.size = 4096 := by
    rw [testStack, saveAll_size]
    exact Array.size_replicate
  have hb : (loadLE64 b (86040+16) 8).toNat < 256 := by
    unfold b
    rw [load_zeros _ _ _ (by decide)]
    decide
  obtain ⟨r,s,go,_,_,_,pid,_⟩ := pda_prepares (test_layout 0 b Array.size_replicate) sz hb
  exact ⟨r,s,go,pid,pda_dispatch (init p 0 1 r b s) rfl rfl rfl (Nat.le_refl 1)⟩

open VaultAbi in
@[expose] def TransferSite (elf : ByteArray) : Prop :=
    ∃ img pc, loadStrictSbpfV3 elf = some img ∧
      pc + transferCheckedCode.length + writeback.length = img.words.length ∧
      img.words[pc+198]? = some (encodeInsnWord (.callSyscall syscallInvokeSignedC)) ∧
      ∀ (b st : ByteArray) (r : Bank) (a : Nat → Nat) (ix cu : Nat),
        Layout r b st a ix →
        loadLE64 b (ix+24) 8 = loadLE64 b (a 4+132) 1 →
        transferCheckedCode.length ≤ cu →
        ∃ req s t,
          toRequest cu (init {text := img.words.toArray, isSyscall := vaultSyscalls} pc cu r b st) =
            some (req,s) ∧ s.mem = vaultMem b t ∧ transferRequest a ix b req.key s.regs t

open VaultAbi in
/-- The linked ELF carries the exact invocation block before writeback,
regardless of the verifier length or register allocation. The offset is
measured from the end of text so it does not depend on a fixed proof size.
The precondition describes the memory at entry to the transfer block. -/
theorem linked_transfer_handoff (verifier : Code) (elf : ByteArray)
    (linked : link verifier = some elf) :
    TransferSite elf := by
  obtain ⟨body, _, bound, words⟩ := link_loaded verifier elf linked
  cases loaded : loadStrictSbpfV3 elf with
  | none => simp only [loaded, Option.map_none, reduceCtorEq] at words
  | some img =>
    rw [loaded, Option.map_some, Option.some.injEq] at words
    let loc := before ++ body ++ (stagedProof ++ verifier) ++
      ([account .r8 0, .add64Imm .r8 88] ++ bonsaiCode true)
    have code : before ++ body ++ (stagedProof ++ verifier ++ afterProof) =
        loc ++ (transferCheckedCode ++ writeback) := by
      simp only [loc, afterProof, List.append_assoc]
    rw [code] at words bound
    have atPc : EncodedAt img.words.toArray loc.length transferCheckedCode := by
      intro j i hj
      have lt : j < transferCheckedCode.length := (List.getElem?_eq_some_iff.mp hj).choose
      rw [List.getElem?_toArray, words, List.getElem?_map,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_append_left lt, hj, Option.map_some]
    refine ⟨img,loc.length,loaded,?_,?_,?_⟩
    · simp only [words, List.length_map, List.length_append, Nat.add_assoc]
    · rw [← List.getElem?_toArray]
      apply atPc
      rw [← List.head?_drop, transfer_continuation]; rfl
    intro b st r a ix cu h dec budget
    have hr := transferChecked_handoff (tail := []) h dec
    rw [List.append_nil] at hr
    simp only [List.length_append] at bound
    exact hr _ loc.length cu rfl rfl rfl (by omega) budget atPc

open VaultAbi in
/-- In particular the CLI's actual static registry performs the call at
the measured PC. Host code cannot replace its verified instruction bytes. -/
theorem compiled_transfer_handoff (elf : ByteArray) (built : compileBonsaiVault = some elf) :
    TransferSite elf := by
  simp [compileBonsaiVault, Option.bind_eq_some_iff, guard, Bool.and_eq_true] at built
  obtain ⟨_, e, he, _, _, _, rfl⟩ := built
  exact linked_transfer_handoff settlementVerifier _ he

end Aurora.Target.ChainPackage.TokenCpi
end
