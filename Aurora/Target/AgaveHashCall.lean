module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveHashBytes
public import Aurora.Target.AgaveRun
public import Aurora.Target.SbpfCompress

/-! One mounted Keccak invocation at the Bonsai compression site. The single
SolBytes descriptor occupies 16 bytes after the padded message buffer.
Output is written only after successful address translation and CU charging. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage.Bonsai
open Aurora.Prelude Aurora.Mounts.SvmMount Aurora.Target.SbpfV3 Aurora.Exec.KeccakDuplexMerkle

/-- The 65th byte is the domain. Padding is supplied by Keccak itself. -/
@[expose] def digestStack (stack : ByteArray) (out : Nat) : ByteArray :=
  (hash256ToBytes (keccak256Bytes (stack.extract 3584 3649))).copySlice 0 stack (4096-out) 32

private theorem write_bytes (stack bytes : ByteArray) (i : Nat) (hb : bytes.size = 32) :
    bytes.copySlice 0 stack i 32 =
      stack.extract 0 i ++ bytes ++ stack.extract (i+32) stack.size := by
  have he : bytes.extract 0 32 = bytes := hb ▸ ByteArray.extract_zero_size
  rw [ByteArray.copySlice_eq_append, ByteArray.size_data, ByteArray.size_data, hb,
    Nat.sub_zero, Nat.min_self, Nat.zero_add, he]

private theorem write_frame (stack bytes : ByteArray) (i : Nat)
    (hb : bytes.size = 32) (hi : i + 32 ≤ stack.size) :
    let s := bytes.copySlice 0 stack i 32
    s.size = stack.size ∧ s.extract i (i+32) = bytes ∧
      ∀ (j n : Nat), j+n ≤ stack.size → i+32 ≤ j ∨ j+n ≤ i →
        s.extract j (j+n) = stack.extract j (j+n) := by
  rw [write_bytes _ _ _ hb]
  let l := stack.extract 0 i
  have hl : l.size = i := by rw [ByteArray.size_extract, Nat.sub_zero, Nat.min_eq_left (by omega)]
  have hm : (l ++ bytes).size = i + 32 := by rw [ByteArray.size_append, hl, hb]
  intro s
  have hs : s.size = stack.size := by
    rw [ByteArray.size_append, hm, ByteArray.size_extract, Nat.min_self, Nat.add_sub_of_le hi]
  refine ⟨hs, ?_, ?_⟩
  · change (l ++ bytes ++ _).extract i (i+32) = _
    rw [← hm, ByteArray.extract_append_size_left]
    exact ByteArray.extract_append_eq_right hl.symm ByteArray.size_append
  · intro j n hj sep
    apply (ByteArray.extract_eq_extract_iff_getElem (hs.symm ▸ hj) hj).mpr
    intro k hk
    unfold s
    rcases sep with right | left
    · rw [ByteArray.getElem_append_right (by rw [hm]; omega), ByteArray.getElem_extract]
      congr 1
      rw [hm]
      omega
    · rw [ByteArray.getElem_append_left (by rw [hm]; omega),
          ByteArray.getElem_append_left (by rw [hl]; omega), ByteArray.getElem_extract]
      congr 1
      exact Nat.zero_add _

theorem size_digestStack (stack : ByteArray) (out : Nat)
    (hs : stack.size = 4096) (lo : 128 ≤ out) (hi : out ≤ 320) :
    (digestStack stack out).size = 4096 :=
  (write_frame stack _ (4096-out) (hash256ToBytes_chain_size (keccak256Bytes (stack.extract 3584 3649))) (by omega)).1.trans hs

theorem extract_digestStack_same (stack : ByteArray) (out : Nat)
    (hs : stack.size = 4096) (lo : 128 ≤ out) (hi : out ≤ 320) :
    (digestStack stack out).extract (4096-out) (4096-out+32) =
      hash256ToBytes (keccak256Bytes (stack.extract 3584 3649)) :=
  (write_frame stack _ (4096-out) (hash256ToBytes_chain_size (keccak256Bytes (stack.extract 3584 3649))) (by omega)).2.1

theorem extract_digestStack_other (stack : ByteArray) (out : Nat)
    (hs : stack.size = 4096) (lo : 128 ≤ out) (hi : out ≤ 320)
    (d : Nat) (dl : 32 ≤ d) (dh : d ≤ 4096) (apart : out+32 ≤ d ∨ d+32 ≤ out) :
    (digestStack stack out).extract (4096-d) (4096-d+32) =
      stack.extract (4096-d) (4096-d+32) :=
  (write_frame stack _ (4096-out) (hash256ToBytes_chain_size (keccak256Bytes (stack.extract 3584 3649))) (by omega)).2.2 (4096-d) 32 (by omega) (by omega)

private theorem keccak_plan (b stack : ByteArray) (out cu : Nat)
    (hs : stack.size = 4096) (lo : 128 ≤ out) (hi : out ≤ 320)
    (ptr : loadLE64 stack 3656 8 = stackRegionStart+3584) (len : loadLE64 stack 3664 8 = 65) :
    planHash {} (vaultMem b stack) (stackRegionStart+3656) 1
      (stackRegionStart + UInt64.ofNat (4096-out)) (some (cu+118)) =
    .ready 117 [(stackRegionStart+3656,16), (stackRegionStart+3584,65)] (vaultMem b stack)
      ⟨.stack, 4096-out⟩ [(⟨.stack,3584⟩,65)] := by
  exact SbpfHash.merkle_plan {} rfl (vaultMem b stack) 3584 (4096-out) (cu+118)
    (Nat.le_of_eq hs.symm) (by decide) (by omega) (by decide) (by omega) ptr len

/-- A checked CALL costs one CU plus 85 base and floor(65/2) input CU. The
outer invocation need only arrange the descriptor and the three ABI registers.
The effective memory and read/write sets are computed here by the mount. -/
theorem call_keccak (r : Regs) (b stack : ByteArray) (out : Nat)
    (hs : stack.size = 4096) (lo : 128 ≤ out) (hi : out ≤ 320)
    (h1 : r 1 = stackRegionStart+3656) (h2 : r 2 = 1)
    (h3 : r 3 = stackRegionStart + UInt64.ofNat (4096-out))
    (ptr : loadLE64 stack 3656 8 = stackRegionStart+3584) (len : loadLE64 stack 3664 8 = 65) :
    ∀ t pc cu, svmV3RefStepAt (.callSyscall syscallKeccak256) (vaultState t pc (cu+118) r b stack) =
      .next (vaultState t (pc+1) cu (setRegFn r 0 0) b (digestStack stack out)) := by
  intro t pc cu
  have hd : decodeSvmV3 (encodeInsnWord (.callSyscall syscallKeccak256)) =
      some (.call 0 syscallKeyKeccak256) :=
    (SbpfHash.selected .keccak256 (vaultState t pc cu r b stack)).1
  rw [svmV3RefStepAt, hd]
  change svmV3RefExec _ (.call 0 syscallKeyKeccak256) = _
  have hr : resolveCall {text := t} (UInt64.ofNat pc).toNat 0 0 syscallKeyKeccak256 =
      .syscall (mkSyscallReq syscallKeyKeccak256) := rfl
  have hreg (s : SvmV3State) :
      SyscallHandler s (mkSyscallReq syscallKeyKeccak256) = runHash .keccak256 s := rfl
  have cfg : ({text := t} : SvmProgram).memCfg = {} := rfl
  simp only [svmV3RefExec, vaultState, Nat.succ_le_succ_iff, Nat.zero_le, decide_true,
    ↓reduceIte, List.length_nil, hr, hreg, runHash, cfg, h1, h2, h3,
    keccak_plan b stack out cu hs lo hi ptr len,
    Nat.add_sub_cancel, UInt64.ofNat_add, SvmHash.digest, hashMessage, List.foldl_cons,
    List.foldl_nil, ByteArray.empty_append]
  rfl

/-- Write the SolBytes descriptor just beyond the 72-byte message area. -/
@[expose] def staged (stack : ByteArray) : ByteArray :=
  storeLE64 (storeLE64 stack 3656 (stackRegionStart+3584) 8) 3664 65 8

theorem staged_descriptor (s : ByteArray) (hs : s.size = 4096) :
    (staged s).size = 4096 ∧ loadLE64 (staged s) 3656 8 = stackRegionStart+3584 ∧
    loadLE64 (staged s) 3664 8 = 65 := by
  unfold staged
  rw [size_storeLE64, size_storeLE64, hs, loadLE64_storeLE64_other _ _ _ _ (.inr (by decide)),
    loadLE64_storeLE64_same _ _ _ (by rw [hs]; decide),
    loadLE64_storeLE64_same _ _ _ (by rw [size_storeLE64, hs]; decide)]
  exact ⟨rfl, rfl, rfl⟩

private theorem get_byte (s : ByteArray) (i : Nat) (h : i < s.size) : s[i] = s.get! i :=
  (getElem!_pos s.data i h).symm

private theorem before_descriptor (s : ByteArray) (hs : s.size = 4096) :
    (staged s).extract 3584 3649 = s.extract 3584 3649 := by
  have size := (staged_descriptor s hs).1
  apply (ByteArray.extract_eq_extract_iff_getElem (i := 3584) (j := 3584) (len := 65)
    (by rw [size]; decide) (by rw [hs]; decide)).mpr
  intro k hk
  rw [get_byte (staged s) _ _, get_byte s _ _]
  rw [staged, storeLE64, storeLE64, get_storeLE_other _ _ _ _ _ (.inl (by omega)),
    get_storeLE_other _ _ _ _ _ (.inl (by omega))]

private theorem read_at (s : ByteArray) (p : Nat) (h : p+32 ≤ s.size) :
    read32 (s.extract p (p+32)) 0 = read32 s p := by
  rw [read32_extract s p h, read32_hash256ToBytes]

/-- Composition with both operand copies. Only the output node changes
among the reusable tree slots, and the message contains exactly one domain byte. -/
theorem digestStack_staged (s : ByteArray) (x y : Hash256) (out : Nat)
    (hs : s.size = 4096) (lo : 128 ≤ out) (hi : out ≤ 320) :
    let t := digestStack (staged (prep s x y)) out
    t.size = 4096 ∧ read32 t (4096-out) =
      keccak256Bytes ((hash256ToBytes x ++ hash256ToBytes y).push 1) ∧
    ∀ d, 32 ≤ d → d ≤ 352 → (out+32 ≤ d ∨ d+32 ≤ out) →
      read32 t (4096-d) = read32 s (4096-d) := by
  have hp : (prep s x y).size = 4096 := (size_prep s x y).trans hs
  have hd := (staged_descriptor _ hp).1
  have ht := size_digestStack _ out hd lo hi
  intro t
  refine ⟨ht, ?_, ?_⟩
  · rw [← read_at t _ (by unfold t; rw [ht]; omega)]
    unfold t
    rw [extract_digestStack_same _ _ hd lo hi, before_descriptor _ hp, prep_payload s x y hs,
      read32_hash256ToBytes]
  · intro d dl dh apart
    rw [← read_at t _ (by unfold t; rw [ht]; omega)]
    unfold t
    rw [extract_digestStack_other _ _ hd lo hi d dl (by omega) apart,
      read_at _ _ (by rw [hd]; omega), staged, read32_storeLE64_other _ _ _ _ (.inl (by omega)),
      read32_storeLE64_other _ _ _ _ (.inl (by omega)), read32_prep_other _ _ _ _ (by omega)]

private theorem write_after (s bytes : ByteArray) (p i : Nat) (hb : bytes.size = 32)
    (h : p + 32 ≤ i) (hi : i < s.size) :
    (bytes.copySlice 0 s p 32).get! i = s.get! i := by
  obtain ⟨hsize, _, he⟩ := write_frame s bytes p hb (by omega)
  have eq := he i 1 hi (.inl h)
  have new : i < (bytes.copySlice 0 s p 32).size := by rw [hsize]; exact hi
  rw [ByteArray.extract_add_one new, ByteArray.extract_add_one hi, List.toByteArray_inj,
    List.cons.injEq] at eq
  rw [← get_byte _ _ new, ← get_byte _ _ hi]
  exact eq.1

/-- Account pointers and the remaining caller-owned words above the root
slot are outside all writes, including message and descriptor staging. -/
theorem digestStack_staged_byte (s : ByteArray) (x y : Hash256) (out : Nat)
    (hs : s.size = 4096) (lo : 128 ≤ out) (hi : out ≤ 320)
    (i : Nat) (hlo : 4000 ≤ i) (hhi : i < 4096) :
    (digestStack (staged (prep s x y)) out).get! i = s.get! i := by
  have hp : (prep s x y).size = 4096 := (size_prep s x y).trans hs
  have hd := (staged_descriptor _ hp).1
  rw [digestStack, write_after _ _ _ _ (hash256ToBytes_chain_size _) (by omega) (by rw [hd]; exact hhi)]
  simp (disch := omega) only [staged, prep, put32, storeLE64, get_storeLE_other]

/-- Even when this is the last paid CALL, the previous tree node at the
adjacent stack address survives byte-for-byte. -/
theorem final_call_witness :
    let stack := staged (zeroBytes 4096)
    let r : Regs := fun i => match i.val with
      | 1 => stackRegionStart + 3656
      | 2 => 1
      | 3 => stackRegionStart + 3968
      | _ => 0
    let op := SbpfInsn.callSyscall syscallKeccak256
    let text := #[encodeInsnWord op]
    svmV3RefStepAt op (vaultState text 0 118 r .empty stack) =
      .next (vaultState text 1 0 (setRegFn r 0 0) .empty (digestStack stack 128)) ∧
    (digestStack stack 128).size = 4096 ∧
    (digestStack stack 128).extract 3968 4000 =
      hash256ToBytes (keccak256Bytes (stack.extract 3584 3649)) ∧
    (digestStack stack 128).extract 3936 3968 = stack.extract 3936 3968 := by
  intro stack r op text
  have size : (zeroBytes 4096).size = 4096 := Array.size_replicate
  obtain ⟨hs, ptr, len⟩ := staged_descriptor _ size
  refine ⟨call_keccak r .empty stack 128 hs (by decide) (by decide) rfl rfl rfl ptr len text 0 0,
    size_digestStack stack 128 hs (by decide) (by decide),
    extract_digestStack_same stack 128 hs (by decide) (by decide),
    extract_digestStack_other stack 128 hs (by decide) (by decide) 160
      (by decide) (by decide) (by decide)⟩

end Aurora.Target.ChainPackage.Bonsai
end
