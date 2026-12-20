module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveCursorProof
public import Aurora.Target.SbpfStrictElf

/-! Byte-level connection between aligned v1 serialization and the mounted
cursor. A row consists of the 79 metadata bytes after the distinct marker
through lamports, and an arbitrary account data buffer. No account length,
header address or instruction offset is supplied to the emitted machine. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Mounts.SvmMount Aurora.Target.SbpfV3

namespace AgaveCursor
open StrictElf

abbrev Rows := List (ByteArray × ByteArray)

/-- Agave's aligned, distinct-account record, including the sentinel rent
epoch. The data length is computed from the byte array actually appended. -/
@[expose] def encodeRow (fields data : ByteArray) : ByteArray :=
  let pad := (data.size + 8 - 1) / 8 * 8 - data.size
  le 1 255 ++ fields ++ le 8 data.size ++ data ++ zeroBytes (10240 + pad) ++ le 8 (2^64-1)

@[expose] def encodeRows : Rows → ByteArray
  | [] => .empty
  | (m,d) :: rows => encodeRow m d ++ encodeRows rows

@[expose] def lengths (rows : Rows) : List Nat := rows.map (·.2.size)

/-- Trailing bytes include the program id and may include aligned direct
account pointers after it. Their presence never changes the instruction base. -/
@[expose] def parameters (rows : Rows) (instruction trailer : ByteArray) : ByteArray :=
  le 8 rows.length ++ encodeRows rows ++ (le 8 instruction.size ++ instruction ++ trailer)

@[expose] def ValidRows (rows : Rows) : Prop :=
  ∀ x ∈ rows, x.1.size = 79 ∧ x.2.size ≤ 10*1024*1024

private theorem size_row (m d : ByteArray) (hm : m.size = 79) :
    (encodeRow m d).size = stride d.size := by
  have zeros (n : Nat) : (zeroBytes n).size = n := Array.size_replicate
  simp only [encodeRow, ByteArray.size_append, size_le, zeros, hm, stride]
  omega

theorem size_rows (rows : Rows) (ok : ValidRows rows) (p : Nat) :
    p + (encodeRows rows).size = skipRecords p (lengths rows) := by
  induction rows generalizing p with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨m,d⟩ := row
    obtain ⟨hm,_⟩ := ok _ (.head _)
    have hd : lengths ((m,d)::rows) = d.size :: lengths rows := rfl
    rw [encodeRows, ByteArray.size_append, size_row _ _ hm, ← Nat.add_assoc, hd, skipRecords_cons]
    exact ih (fun _ hx => ok _ (.tail _ hx)) _

private theorem field (pre suffix : ByteArray) (size n : Nat) (hn : n < 256^size) :
    loadLE64 (pre ++ (le size n ++ suffix)) pre.size size = UInt64.ofNat n := by
  rw [loadLE64, load_skip pre _ _ _ (Nat.le_refl _), Nat.sub_self, load_le _ _ _ hn]

private theorem row_fields (pre m d suffix : ByteArray) (hm : m.size = 79)
    (hd : d.size ≤ 10*1024*1024) :
    let b := pre ++ encodeRow m d ++ suffix
    loadLE64 b pre.size 1 = 255 ∧ (loadLE64 b (pre.size + 80) 8).toNat = d.size := by
  intro b
  constructor
  · unfold b
    simp only [encodeRow, ByteArray.append_assoc]
    exact field pre _ 1 255 (by decide)
  · let headBytes := pre ++ le 1 255 ++ m
    have hsz : headBytes.size = pre.size + 80 := by
      simp only [headBytes, ByteArray.size_append, size_le, hm]
    have h : d.size < 2^64 := by omega
    have hl : ∀ post, (loadLE64 (headBytes ++ (le 8 d.size ++ post))
        (pre.size + 80) 8).toNat = d.size := by
      intro post
      rw [← hsz, field _ _ _ _ h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
    unfold b encodeRow
    simp only [ByteArray.append_assoc] at *
    unfold headBytes at hl
    simp only [ByteArray.append_assoc] at hl
    exact hl _

theorem headers_rows (rows : Rows) (ok : ValidRows rows) (pre tail : ByteArray) :
    Headers (pre ++ encodeRows rows ++ tail) pre.size (lengths rows) := by
  induction rows generalizing pre with
  | nil => trivial
  | cons row rows ih =>
    obtain ⟨m,d⟩ := row
    obtain ⟨hm,hd⟩ := ok _ (.head _)
    change d.size ≤ _ at hd
    have step := row_fields pre m d (encodeRows rows ++ tail) hm hd
    have h := ih (fun _ hx => ok _ (.tail _ hx)) (pre ++ encodeRow m d)
    have hd' : lengths ((m,d)::rows) = d.size :: lengths rows := rfl
    rw [hd', Headers, encodeRows]
    rw [ByteArray.size_append, size_row _ _ hm] at h
    simp only [ByteArray.append_assoc] at step h ⊢
    refine ⟨?_, step.1, step.2, by omega, h⟩
    rw [ByteArray.size_append, ByteArray.size_append, size_row _ _ hm]
    unfold stride
    omega

theorem headers_parameters (rows : Rows) (ok : ValidRows rows) (instruction trailer : ByteArray) :
    Headers (parameters rows instruction trailer) 8 (lengths rows) := by
  have h := headers_rows rows ok (le 8 rows.length) (le 8 instruction.size ++ instruction ++ trailer)
  rw [size_le] at h
  exact h

private theorem size_count (rows : Rows) :
    (le 8 rows.length ++ encodeRows rows).size = 8 + (encodeRows rows).size := by
  rw [ByteArray.size_append, size_le]

theorem count_field (rows : Rows) (ix trailer : ByteArray) (hn : rows.length ≤ 255) :
    loadLE64 (parameters rows ix trailer) 0 8 = UInt64.ofNat rows.length := by
  rw [parameters, ByteArray.append_assoc, loadLE64, load_le _ _ _ (by omega)]

theorem instruction_field (rows : Rows) (ix trailer : ByteArray) (ok : ValidRows rows)
    (hi : ix.size ≤ 10*1024*1024) :
    loadLE64 (parameters rows ix trailer) (skipRecords 8 (lengths rows)) 8 = UInt64.ofNat ix.size := by
  rw [← size_rows rows ok 8, ← size_count, parameters, ByteArray.append_assoc (a := le 8 ix.size) (b := ix) (c := trailer)]
  exact field _ _ _ _ (by omega)

theorem parameters_size (rows : Rows) (ix trailer : ByteArray) (ok : ValidRows rows) :
    (parameters rows ix trailer).size = skipRecords 8 (lengths rows) + 8 + ix.size + trailer.size := by
  rw [← size_rows rows ok 8]
  simp only [parameters, ByteArray.size_append, size_le]
  omega

/-- This prefix check is a probe, parametric in both the bytes supplied by
the runtime and the literal instruction length required by the program. -/
@[expose] def lengthProbe (count : Nat) (expected : UInt32) : List SbpfInsn :=
  agaveCursor count ++ [.ldxdw .r1 .r7 0, .jeqImm .r1 expected 1, .exit,
    .mov64Imm .r0 0, .exit]

private theorem probe_tail (p : Nat) (expected : UInt32) (actual : UInt64)
    (r : Regs) (b stack : ByteArray)
    (h7 : r 7 = addr p) (h0 : r 0 = agaveStatusInvalidAccountData)
    (room : p < 2^32) (hb : p+8 ≤ b.size) (hv : loadLE64 b p 8 = actual) :
    Returns [.ldxdw .r1 .r7 0, .jeqImm .r1 expected 1, .exit, .mov64Imm .r0 0, .exit]
      r b stack (if actual == sx32 expected then 0 else agaveStatusInvalidAccountData, b) := by
  refine returns_step (r' := setRegFn r 1 actual) (b' := b) (stack' := stack) ?_ ?_
  · intro t pc cu
    have m : ({ text := t } : SvmProgram).memCfg = {} := rfl
    rw [svmV3RefStepAt, VaultPredicate.decoded_eq, VaultPredicate.decoded]
    change svmV3RefExec _ (.load .q 1 7 0) = _
    simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff, Nat.zero_le,
      decide_true, ↓reduceIte, m, h7, SvmMemSz.bytes, show sx16 0 = 0 by decide, UInt64.add_zero,
      translate _ _ _ _ room hb, vault_load, hv, UInt64.ofNat_add]
    rfl
  apply returns_jeq_one
  have h : setRegFn r 1 actual SbpfReg.r1.mounted = actual := rfl
  rw [h]
  split
  · refine returns_step (r' := setRegFn (setRegFn r 1 actual) 0 0) (b' := b) (stack' := stack) ?_
      returns_exit
    intro t pc cu
    rw [svmV3RefStepAt, VaultPredicate.decoded_eq, VaultPredicate.decoded]
    simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff,
      Nat.zero_le, decide_true, ↓reduceIte, UInt64.ofNat_add]
    rfl
  · rw [← h0]
    exact returns_exit

/-- Decode the actual emitted instructions with a metered machine. On every
well-sized serialization, no account-length argument or host-side dispatch is
needed to find the packet. Its length check either succeeds or rejects with the
original input bytes. This holds for arbitrary metadata, data and payload. -/
theorem lengthProbe_executes (rows : Rows) (ix trailer : ByteArray) (expected : UInt32)
    (hn : rows.length ≤ 255) (ok : ValidRows rows) (hi : ix.size ≤ 10*1024*1024)
    (r : Regs) (stack : ByteArray) (h1 : r 1 = inputRegionStart)
    (hf : r 10 = stackRegionStart + 4096) (hs : 4096 ≤ stack.size) :
    let code := lengthProbe rows.length expected
    let b := parameters rows ix trailer
    runVault code.length (vaultState (code.map encodeInsnWord).toArray 0 code.length r b stack) =
      some (if UInt64.ofNat ix.size == sx32 expected then 0 else agaveStatusInvalidAccountData, b) := by
  intro code b
  have ds : (lengths rows).length = rows.length := by simp [lengths]
  have hend := trailer_fits _ ix.size (by rw [ds]; exact hn) (headers_parameters rows ok ix trailer) hi
  have hsize := parameters_size rows ix trailer ok
  have length : code.length = (9 + 16 * rows.length) + 5 := by
    unfold code
    rw [lengthProbe, List.length_append, cursor_length _ hn]
    rfl
  have result : Returns code r b stack (if UInt64.ofNat ix.size == sx32 expected
      then 0 else agaveStatusInvalidAccountData, b) := by
    unfold code lengthProbe
    rw [← ds]
    refine returns_cursor _ (by rw [ds]; exact hn) h1 hf hs ?_ ?_ (headers_parameters rows ok ix trailer) ?_
    · unfold b; omega
    · rw [ds]; exact count_field rows ix trailer hn
    intro u s h0 _ h7 _ _ _ _ _
    exact probe_tail _ _ _ _ _ _ h7 h0 (by omega) (by unfold b; omega) (instruction_field rows ix trailer ok hi)
  apply result _ 0 _ (by omega) (Nat.le_refl _)
  intro j i h
  simp only [Nat.zero_add, List.getElem?_toArray, List.getElem?_map, h, Option.map_some]

@[expose] def sampleRows : Rows :=
  [2560,0,0,165,82,165,355,0].map fun n => (zeroBytes 79, zeroBytes n)

@[expose] def sampleRegs : Regs := fun j =>
  if j = 1 then inputRegionStart else if j = 10 then stackRegionStart + 4096 else 0

private theorem sampleRows_ok : ValidRows sampleRows := by
  have zeros (n : Nat) : (zeroBytes n).size = n := Array.size_replicate
  intro x hx
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
  change d ∈ ([2560,0,0,165,82,165,355,0] : List Nat) at hd
  simp only [zeros, true_and]
  simp only [List.mem_cons, List.not_mem_nil] at hd
  simp only [or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- Eight accounts using the state, token-account, mint and multisig sizes
of the settlement ABI, with a packet that would overflow a signed displacement
even after just three accounts. No giant byte array evaluation in the kernel. -/
theorem cursor_beyond_signed16 :
    let b := parameters sampleRows (zeroBytes 1812) (zeroBytes 32)
    let image := fun n => ((lengthProbe 8 n).map encodeInsnWord).toArray
    let launch := fun n => runVault 142 (vaultState (image n) 0 142 sampleRegs b (zeroBytes 4096))
    ValidRows sampleRows ∧ Headers b 8 (lengths sampleRows) ∧
    skipRecords 8 (lengths sampleRows) = 86040 ∧
    launch 1812 = some (0, b) ∧ launch 1811 = some (agaveStatusInvalidAccountData, b) := by
  intro b image launch
  have zeros (n : Nat) : (zeroBytes n).size = n := Array.size_replicate
  have hn : sampleRows.length = 8 := by rw [sampleRows, List.length_map]; rfl
  have checked (n : UInt32) := lengthProbe_executes sampleRows (zeroBytes 1812) (zeroBytes 32)
    n (by rw [hn]; decide) sampleRows_ok (by rw [zeros]; decide) sampleRegs (zeroBytes 4096)
    rfl rfl (Nat.le_of_eq (zeros 4096).symm)
  have hl (n : UInt32) : (lengthProbe 8 n).length = 142 := by
    rw [lengthProbe, List.length_append, cursor_length 8 (by decide)]
    rfl
  simp only [hn, hl, zeros] at checked
  refine ⟨sampleRows_ok, headers_parameters _ sampleRows_ok _ _, ?_, ?_, ?_⟩
  simp only [lengths, sampleRows, List.map_cons, List.map_nil, zeros]
  decide
  · dsimp only [launch, image, b]
    rw [checked, ite_eq_left (by decide : (UInt64.ofNat 1812 == sx32 1812) = true)]
  · dsimp only [launch, image, b]
    rw [checked, ite_eq_right (by decide : ¬ (UInt64.ofNat 1812 == sx32 1811) = true)]

/-- The first post-walk load obtains the Token-2022 account at byte 75,704
even when r2 contains no direct pointer to the instruction. -/
theorem cursor_loads_token_program :
    let ds := lengths sampleRows
    let b := parameters sampleRows (zeroBytes 1812) (zeroBytes 32)
    let frame := zeroBytes 4096
    ∃ u : Regs, Executes (agaveCursor 8 ++ [.ldxdw .r5 .r10 (accountSlot 7)]) 121 121
      b sampleRegs frame (setRegFn u 5 (addr 75704)) (saveAll frame 0 8 ds) ∧
      u 7 = addr 86040 := by
  intro ds b frame
  have hn : sampleRows.length = 8 := by rw [sampleRows, List.length_map]; rfl
  have zeros (n : Nat) : (zeroBytes n).size = n := Array.size_replicate
  have hds : ds = [2560,0,0,165,82,165,355,0] := by
    simp only [ds, lengths, sampleRows, List.map_cons, List.map_nil, zeros]
  have nd : ds.length = 8 := by rw [hds]; rfl
  have hd : ds.length = sampleRows.length := by rw [hn, nd]
  have hb : 8 ≤ b.size := by
    unfold b
    rw [parameters_size _ _ _ sampleRows_ok]
    omega
  have count : loadLE64 b 0 8 = UInt64.ofNat ds.length := by
    rw [hd]
    exact count_field _ _ _ (by rw [hn]; decide)
  have headers : Headers b 8 ds := headers_parameters _ sampleRows_ok _ _
  obtain ⟨u, ex, _, _, h7, _⟩ := executes_account ds (by rw [nd]; decide)
    7 (by rw [nd]; decide) .r5 (r := sampleRegs) (stack := frame)
    rfl rfl (Nat.le_of_eq (zeros 4096).symm) hb count headers
  have at7 : skipRecords 8 (ds.take 7) = 75704 := by rw [hds]; decide
  have fin : skipRecords 8 ds = 86040 := by rw [hds]; decide
  rw [at7, nd] at ex
  rw [fin] at h7
  exact ⟨u, ex, h7⟩

/-- Even an eight-byte mapping suffices for count rejection. The returned
input is the original buffer. -/
theorem rejects_empty_table :
    let b := le 8 0 ++ ByteArray.empty
    let code := agaveCursor 1 ++ [.exit]
    let table := (code.map encodeInsnWord).toArray
    let s := zeroBytes 4096
    EncodedAt table 0 code ∧ Returns code sampleRegs b s (agaveStatusInvalidAccountData,b) ∧
      runVault 26 (vaultState table 0 26 sampleRegs b s) = some (agaveStatusInvalidAccountData,b) := by
  intro b code table s
  have enc : EncodedAt table 0 code := by
    intro j i hi
    simp only [table, Nat.zero_add, List.getElem?_toArray, List.getElem?_map, hi, Option.map_some]
  have ex : Returns code sampleRegs b s (agaveStatusInvalidAccountData,b) :=
    rejects_count 1 (by decide) rfl (by unfold b; rw [ByteArray.size_append, size_le]; omega)
      (by unfold b; rw [loadLE64, load_le 8 0 _ (by decide)]; decide)
  have hl : code.length = 26 := by
    unfold code
    rw [List.length_append, cursor_length 1 (by decide)]
    rfl
  exact ⟨enc, ex, ex table 0 26 (by rw [hl]; decide) (Nat.le_of_eq hl) enc⟩

end AgaveCursor

end Aurora.Target.ChainPackage
end
