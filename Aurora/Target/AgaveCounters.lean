module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveBonsaiMetadata
public import Aurora.Target.AgaveCursorProof
public import Aurora.Target.AgaveSettlement
public import Aurora.Target.AgaveCpiResponse

/-! Metered counter guards and writeback in the dynamic eight-account ABI.
JNE64 compares a sign-extended immediate. Its -1 operand is the last UInt64
value. In the success arm both words are ordinary natural successors and
exactly match the metadata committed by the Keccak schedule. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage.VaultAbi
open Aurora.Prelude Aurora.Target.SbpfV3 Aurora.Mounts.SvmMount Bonsai

private abbrev last : UInt64 := 0xffffffffffffffff

private theorem counter_jump (b s : ByteArray) (r : Regs) (h : r 1 ≠ last) :
    Executes [.jneImm .r1 0xffffffff 1, .exit] 1 1 b r s r s := by
  apply Executes.single
  intro t pc cu
  rw [svmV3RefStepAt, VaultPredicate.decoded_eq, VaultPredicate.decoded]
  have target : UInt64.ofNat (svmJumpTarget (UInt64.ofNat pc).toNat 1) =
      UInt64.ofNat (pc+2) := by
    rw [svmJumpTarget, UInt64.ofNat_toNat, UInt64.ofNat_toNat, UInt64.ofNat_add,
      UInt64.add_assoc]
    rfl
  have taken : (r SbpfReg.r1.mounted != sx32 0xffffffff) = true := bne_iff_ne.mpr h
  simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff,
    Nat.zero_le, decide_true, ↓reduceIte, SvmOperand.evalSx, svmCondEval,
    svmCondEval64, taken, target]
  rfl

private theorem counter_exit (b s : ByteArray) (r : Regs) (h : r 1 = last) :
    Executes [.jneImm .r1 0xffffffff 1] 1 1 b r s r s := by
  apply Executes.one
  intro t pc cu
  rw [svmV3RefStepAt, VaultPredicate.decoded_eq, VaultPredicate.decoded]
  have test : (r SbpfReg.r1.mounted != sx32 0xffffffff) = false := bne_eq_false_iff_eq.mpr h
  simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff,
    Nat.zero_le, decide_true, ↓reduceIte, SvmOperand.evalSx, svmCondEval,
    svmCondEval64, test, Bool.false_eq_true, UInt64.ofNat_add]
  rfl

private theorem guard_ok (b s : ByteArray) (r : Regs) (x d : Nat)
    (h8 : r 8 = AgaveCursor.addr x) (hx : x + 48 ≤ b.size) (hm : b.size < 2^32)
    (hd : d ≤ 40) (h : loadLE64 b (x+d) 8 ≠ last) :
    Executes (counterGuard d) 2 2 b r s (setRegFn r 1 (loadLE64 b (x+d) 8)) s := by
  have ld := load_field b s r x d .r1 h8 hx hm hd
  exact ld.append (counter_jump _ _ _ (by exact h))

private theorem guard_fail (b s : ByteArray) (r : Regs) (x d : Nat)
    (h8 : r 8 = AgaveCursor.addr x) (hx : x + 48 ≤ b.size) (hm : b.size < 2^32)
    (hd : d ≤ 40) (h : loadLE64 b (x+d) 8 = last) (tail : Code) :
    Returns (counterGuard d ++ tail) r b s (r 0,b) := by
  have ld := load_field b s r x d .r1 h8 hx hm hd
  exact (ld.append (counter_exit _ _ _ (by exact h))).thenReturns (Nat.le_refl 2)
    (returns_exit (tail := tail))

private theorem succ_nat (v : UInt64) (h : v ≠ last) : (v+1).toNat = v.toNat + 1 := by
  have lt := v.toNat_lt
  have ne : v.toNat ≠ 18446744073709551615 := fun eq => h (UInt64.toNat_inj.mp eq)
  rw [UInt64.toNat_add]
  change (v.toNat + 1) % 2^64 = _
  exact Nat.mod_eq_of_lt (by omega)

/-- At either overflow no byte is written and even a hostile continuation
is unreachable. Otherwise execution advances through all six instructions,
consuming four compute units, and both metadata limbs strictly advance. -/
theorem counter_guard_atomic (b s : ByteArray) (r : Regs) (x : Nat)
    (h8 : r 8 = AgaveCursor.addr x) (hx : x + 48 ≤ b.size) (hm : b.size < 2^32)
    (h0 : r 0 = agaveStatusInvalidAccountData) :
    ((loadLE64 b (x+24) 8 = 0xffffffffffffffff ∨ loadLE64 b (x+40) 8 = 0xffffffffffffffff) →
      ∀ tail : Code, Returns (counters.flatMap counterGuard ++ tail) r b s
        (agaveStatusInvalidAccountData,b)) ∧
    (¬ (loadLE64 b (x+24) 8 = 0xffffffffffffffff ∨ loadLE64 b (x+40) 8 = 0xffffffffffffffff) →
      ∃ u, Executes (counters.flatMap counterGuard) 4 4 b r s u s ∧
        (∀ j : SvmReg, j ≠ 1 → u j = r j) ∧
        (metadataWords true b x).w1.toNat = (loadLE64 b (x+24) 8).toNat + 1 ∧
        (metadataWords true b x).w3.toNat = (loadLE64 b (x+40) 8).toNat + 1) := by
  have arms : counters.flatMap counterGuard = counterGuard 24 ++ counterGuard 40 := rfl
  rw [arms]
  constructor
  · intro bad
    intro tail
    rw [← h0, List.append_assoc]
    by_cases first : loadLE64 b (x+24) 8 = last
    · exact guard_fail _ _ _ _ 24 h8 hx hm (by decide) first _
    · have ex := guard_ok b s r x 24 h8 hx hm (by decide) first
      exact ex.thenReturns (by decide)
        (guard_fail _ _ _ x 40 (by exact h8) hx hm (by decide) (bad.resolve_left first) _)
  · intro good
    obtain ⟨ha,hb⟩ := not_or.mp good
    have ex := guard_ok b s r x 24 h8 hx hm (by decide) ha
    have both := ex.append (guard_ok _ _ _ x 40 (by exact h8) hx hm (by decide) hb)
    refine ⟨_, both, ?_, succ_nat _ ha, succ_nat _ hb⟩
    intro j ne
    simp only [setRegFn, decide_eq_true_eq, ne, ↓reduceIte]

private theorem write_field {b s : ByteArray} {r : Regs} {tail : Code} {out : UInt64 × ByteArray}
    (x d : Nat) (h8 : r 8 = AgaveCursor.addr x)
    (hx : x + d + 8 ≤ b.size) (hm : b.size < 2^32) (hd : d < 32768)
    (k : Returns tail r (storeLE64 b (x+d) (r 1) 8) s out) :
    Returns (.stxdw .r8 .r1 (off d) :: tail) r b s out := by
  refine returns_step ?_ k
  intro text pc cu
  have cfg : ({text} : SvmProgram).memCfg = {} := rfl
  have grow (a : UInt64) : (vaultMem b s).growForWrite {} a 8 = vaultMem b s := rfl
  have tr : (vaultMem b s).translate {} (r 8 + sx16 (off d)) 8 true =
      some ⟨.input 0, x+d⟩ := by
    rw [AgaveCursor.field_addr _ x d h8 (by omega)]
    exact AgaveCursor.translate_access _ _ _ _ _ (by omega) (by omega)
  rw [svmV3RefStepAt, VaultPredicate.decoded_eq, VaultPredicate.decoded]
  change svmV3RefExec _ (.store .q 8 (off d) (.reg 1)) = _
  simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff, Nat.zero_le,
    decide_true, ↓reduceIte, cfg, SvmMemSz.bytes, grow, tr, SvmOperand.evalSx, vault_store, UInt64.ofNat_add]
  rfl

private theorem advance {b s : ByteArray} {r : Regs} {tail : Code} {out : UInt64 × ByteArray}
    (x d : Nat) (h8 : r 8 = AgaveCursor.addr x)
    (hx : x + 48 ≤ b.size) (hm : b.size < 2^32) (hd : d ≤ 40)
    (k : ∀ u : Regs, (∀ j : SvmReg, j ≠ 1 → u j = r j) →
      Returns tail u (storeLE64 b (x+d) (loadLE64 b (x+d) 8 + 1) 8) s out) :
    Returns (advanceCounter d ++ tail) r b s out := by
  have ld := load_field b s r x d .r1 h8 hx hm hd
  have add := ld.append (Executes.addImm _ _ _ .r1 1)
  refine add.thenReturns (Nat.le_refl 2) (write_field x d ?_ (by omega) hm (by omega) (k _ ?_))
  · exact h8
  · intro j ne
    simp only [show SbpfReg.r1.mounted = 1 from rfl, setRegFn, decide_eq_true_eq, ne, ↓reduceIte]

/-- The committed words also specify the exact writes, down to the
positions of the two little-endian stores in the original byte array. -/
@[expose] def counterBytes (b : ByteArray) (x : Nat) : ByteArray :=
  let h := metadataWords true b x
  storeLE64 (storeLE64 b (x+24) h.w1 8) (x+40) h.w3 8

theorem counter_bytes_same (b : ByteArray) (x : Nat) (hx : x+48 ≤ b.size) :
    read32 (counterBytes b x) (x+16) = metadataWords true b x := by
  simp (disch := first | omega | (rw [size_storeLE64]; omega)) only
    [read32, counterBytes, loadLE64_storeLE64_same, loadLE64_storeLE64_other]
  rfl

theorem counter_bytes_other (b : ByteArray) (x i : Nat)
    (h : (i < x+24 ∨ x+32 ≤ i) ∧ (i < x+40 ∨ x+48 ≤ i)) :
    (counterBytes b x).get! i = b.get! i := by
  rw [counterBytes, storeLE64, get_storeLE_other _ _ _ _ _ h.2,
    storeLE64, get_storeLE_other _ _ _ _ _ h.1]

/-- Transfer to an arbitrary suffix only after both stores, with no
assumption about the incoming temporary or its value in the suffix. -/
theorem counter_writeback {b s : ByteArray} {r : Regs} {tail : Code} {out : UInt64 × ByteArray}
    (x : Nat) (h8 : r 8 = AgaveCursor.addr x) (hx : x+48 ≤ b.size) (hm : b.size < 2^32)
    (k : ∀ u : Regs, (∀ j : SvmReg, j ≠ 1 → u j = r j) →
      Returns tail u (counterBytes b x) s out) :
    Returns (counters.flatMap advanceCounter ++ tail) r b s out := by
  rw [show counters.flatMap advanceCounter = advanceCounter 24 ++ advanceCounter 40 from rfl,
    List.append_assoc]
  apply advance x 24 h8 hx hm (by decide)
  intro v hv
  apply advance x 40 ((hv 8 (by decide)).trans h8)
    (by rw [size_storeLE64]; exact hx) (by rw [size_storeLE64]; exact hm) (by decide)
  intro u hu
  rw [loadLE64_storeLE64_other _ _ _ _ (.inl (by omega))]
  exact k u fun j hj => (hu j hj).trans (hv j hj)

/-- One word of a digest copy, keeping the source in the original image.
A later field read must remain valid after the earlier target stores. -/
private theorem copy_limb {b s : ByteArray} {r : Regs} {tail : Code} {out : UInt64 × ByteArray}
    (x d : Nat) (src : SbpfReg) (p : Nat) (v : UInt64)
    (h8 : r 8 = AgaveCursor.addr x)
    (hx : x+d+8 ≤ b.size) (hm : b.size < 2^32) (hd : d < 32768)
    (ld : Executes [.ldxdw .r1 src (off p)] 1 1 b r s (setRegFn r 1 v) s)
    (k : Returns tail (setRegFn r 1 v) (storeLE64 b (x+d) v 8) s out) :
    Returns (.ldxdw .r1 src (off p) :: .stxdw .r8 .r1 (off d) :: tail) r b s out :=
  ld.thenReturns (Nat.le_refl 1) (write_field x d (by exact h8) hx hm hd k)

private theorem copy_digest {b s : ByteArray} {r : Regs} {tail : Code} {out : UInt64 × ByteArray}
    (x d : Nat) (src : SbpfReg) (p : Nat) (m : ByteArray) (q : Nat)
    (h8 : r 8 = AgaveCursor.addr x)
    (hx : x+d+32 ≤ b.size) (hm : b.size < 2^32) (hd : d ≤ 32736)
    (ld : ∀ (u : Regs) (t : ByteArray) (i : Nat), i ≤ 24 →
      (∀ j : SvmReg, j ≠ 1 → u j = r j) → t.size = b.size →
      (∀ j, x+d+32 ≤ j → t.get! j = b.get! j) →
      Executes [.ldxdw .r1 src (off (p+i))] 1 1 t u s (setRegFn u 1 (loadLE64 m (q+i) 8)) s)
    (k : ∀ u : Regs, (∀ j : SvmReg, j ≠ 1 → u j = r j) →
      Returns tail u (put32 b (x+d) (read32 m q)) s out) :
    Returns (copyWords .r8 d src p 4 ++ tail) r b s out := by
  have lift (i : Nat) (hi : i ≤ 24) (u : Regs) (t : ByteArray)
      (same : ∀ j : SvmReg, j ≠ 1 → u j = r j)
      (size : t.size = b.size) (keep : ∀ j, x+d+32 ≤ j → t.get! j = b.get! j)
      (tail' : Code) :
      Returns tail' (setRegFn u 1 (loadLE64 m (q+i) 8))
        (storeLE64 t (x+d+i) (loadLE64 m (q+i) 8) 8) s out →
      Returns (.ldxdw .r1 src (off (p+i)) :: .stxdw .r8 .r1 (off (d+i)) :: tail') u t s out := by
    rw [Nat.add_assoc x d i]
    exact copy_limb x (d+i) src (p+i) _ ((same 8 (by decide)).trans h8)
      (by omega) (by omega) (by omega) (ld u t i hi same size keep)
  refine lift 0 (by decide) r b (fun _ _ => rfl) rfl (fun _ _ => rfl) _ ?_
  refine lift 8 (by decide) _ _ ?_ ?_ ?_ _ ?_
  · intro j hj; simp only [setRegFn, decide_eq_true_eq, hj, ↓reduceIte]
  · simp only [size_storeLE64]
  · intro j hj; simp (disch := omega) only [storeLE64, get_storeLE_other]
  refine lift 16 (by decide) _ _ ?_ ?_ ?_ _ ?_
  · intro j hj; simp only [setRegFn, decide_eq_true_eq, hj, ↓reduceIte]
  · simp only [size_storeLE64]
  · intro j hj; simp (disch := omega) only [storeLE64, get_storeLE_other]
  refine lift 24 (by decide) _ _ ?_ ?_ ?_ _ ?_
  · intro j hj; simp only [setRegFn, decide_eq_true_eq, hj, ↓reduceIte]
  · simp only [size_storeLE64]
  · intro j hj; simp (disch := omega) only [storeLE64, get_storeLE_other]
  apply k
  intro j hj
  simp only [setRegFn, decide_eq_true_eq, hj, ↓reduceIte]

/-- The source is instruction data, above both the vault and its
reservation. The bound on y comes from the record walk. -/
private theorem portfolio_copy {b s : ByteArray} {r : Regs} {tail : Code} {out : UInt64 × ByteArray}
    (x y : Nat) (h8 : r 8 = AgaveCursor.addr x) (h7 : r 7 = AgaveCursor.addr y)
    (sep : x+432 ≤ y) (hy : y+96 ≤ b.size) (hm : b.size < 2^32)
    (k : ∀ u : Regs, (∀ j : SvmReg, j ≠ 1 → u j = r j) →
      Returns tail u (put32 b (x+176) (read32 b (y+64))) s out) :
    Returns (copyWords .r8 176 .r7 64 4 ++ tail) r b s out := by
  refine copy_digest x 176 .r7 64 b (y+64) h8 (by omega) hm (by decide) ?_ k
  intro u t i hi same size keep
  have tr : (vaultMem t s).translate {} (u 7 + sx16 (off (64+i))) 8 false =
      some ⟨.input 0, y+64+i⟩ := by
    rw [AgaveCursor.field_addr _ y (64+i) ((same 7 (by decide)).trans h7) (by omega),
      Nat.add_assoc y 64]
    exact AgaveCursor.translate _ _ _ _ (by omega) (by omega)
  have ex := Executes.load t s u .r1 .r7 _ ⟨.input 0, y+64+i⟩ tr
  have eq : loadLE64 t (y+64+i) 8 = loadLE64 b (y+64+i) 8 :=
    (words_iff_get! t b (y+64+i) (y+64+i) 1).mpr (fun j _ => keep _ (by omega)) 0 (by decide)
  rw [vault_load, eq] at ex
  exact ex

private theorem root_copy {b s : ByteArray} {r : Regs} {tail : Code} {out : UInt64 × ByteArray}
    (x : Nat) (h8 : r 8 = AgaveCursor.addr x) (h10 : r 10 = stackRegionStart + 4096)
    (hs : s.size = 4096) (hx : x+432 ≤ b.size) (hm : b.size < 2^32)
    (k : ∀ u : Regs, (∀ j : SvmReg, j ≠ 1 → u j = r j) →
      Returns tail u (put32 b (x+240) (read32 s 3968)) s out) :
    Returns (copyWords .r8 root .r10 (65536-128) 4 ++ tail) r b s out := by
  refine copy_digest x 240 .r10 (65536-128) s 3968 h8 (by omega) hm (by decide) ?_ k
  intro u t i hi same _ _
  let p := off (65536-128+i)
  have hp : p.toNat = 65408 + i := UInt16.toNat_ofNat_of_lt' (by change 65408+i < 65536; omega)
  have tr : (vaultMem t s).translate {} (u 10 + sx16 p) 8 false =
      some ⟨.stack, 3968+i⟩ := by
    rw [same 10 (by decide), h10, vault_stack_translate _ _ _ _ (by omega) (by omega)
      (Nat.le_of_eq hs.symm), show p.toNat-61440 = 3968+i by omega]
  exact Executes.load t s u .r1 .r10 p ⟨.stack, 3968+i⟩ tr

/-- The complete account writeback image, parameterized by the original
input and post-CPI frame. -/
@[expose] def settledBytes (b s : ByteArray) (x y : Nat) : ByteArray :=
  let portfolio := put32 b (x+176) (read32 b (y+64))
  let state := counterBytes portfolio x
  let committed := put32 state (x+240) (read32 s 3968)
  storeLE64 committed (x+424) 0 8

private theorem clear_proof (b s : ByteArray) (r : Regs) (x : Nat)
    (h8 : r 8 = AgaveCursor.addr x) (hx : x+432 ≤ b.size) (hm : b.size < 2^32) :
    Returns (setWord .r8 mask 0 ++ success) r b s (0,storeLE64 b (x+424) 0 8) := by
  refine (Executes.mov32 b s r .r1 0).thenReturns (Nat.le_refl 1) ?_
  refine write_field x 424 ?_ hx hm (by decide) ?_
  · exact h8
  · exact (Executes.mov32 _ _ _ .r0 0).thenReturns (Nat.le_refl 1)
      (returns_exit (tail := []))

/-- Fetch and execute the exact writeback suffix and EXIT after the token
program returns successfully. No assumption on the contents of r0–r5. -/
theorem writeback_exec (b s : ByteArray) (r : Regs) (x y : Nat)
    (h8 : r 8 = AgaveCursor.addr x) (h7 : r 7 = AgaveCursor.addr y)
    (h10 : r 10 = stackRegionStart + 4096) (hs : s.size = 4096)
    (sep : x+432 ≤ y) (hy : y+96 ≤ b.size) (hm : b.size < 2^32) :
    Returns writeback r b s (0, settledBytes b s x y) := by
  simp only [writeback, List.append_assoc]
  have bound : x+432 ≤ b.size := by omega
  apply portfolio_copy x y h8 h7 sep hy hm
  intro a ha
  have ha8 := (ha 8 (by decide)).trans h8
  apply counter_writeback x ha8 (by rw [size_put32]; omega) (by rw [size_put32]; exact hm)
  intro u hu
  have hu8 := (hu 8 (by decide)).trans ha8
  have hu10 := (hu 10 (by decide)).trans ((ha 10 (by decide)).trans h10)
  apply root_copy x hu8 hu10 hs
    (by simp only [counterBytes, size_storeLE64, size_put32]; exact bound)
    (by simp only [counterBytes, size_storeLE64, size_put32]; exact hm)
  intro v hv
  exact clear_proof _ _ v x ((hv 8 (by decide)).trans hu8)
    (by simp only [counterBytes, size_storeLE64, size_put32]; exact bound)
    (by simp only [counterBytes, size_storeLE64, size_put32]; exact hm)

/-- The PC immediately following the Token-2022 invocation is determined
by the emitted prefix, independently of verifier length or input data. -/
theorem post_transfer_stream :
    afterProof.drop (2 + (bonsaiCode true).length + 199) = TokenCpi.afterCpi ++ writeback := by
  let pre : Code := [account .r8 0, .add64Imm .r8 88] ++ bonsaiCode true
  have after : afterProof = pre ++ (transferCheckedCode ++ writeback) := by
    unfold pre afterProof
    rw [List.append_assoc _ transferCheckedCode]
  have plen : pre.length = 2 + (bonsaiCode true).length := by
    simp only [pre, List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd]
  have fit : 199 ≤ transferCheckedCode.length := by
    have h := congrArg List.length TokenCpi.transfer_continuation
    rw [List.length_drop, List.length_cons] at h
    omega
  rw [after, ← plen, ← List.drop_drop, List.drop_left, List.drop_append_of_le_length fit]
  rw [show 199 = 198+1 from rfl, ← List.drop_drop, TokenCpi.transfer_continuation]
  rfl

/-- The post-invocation branch propagates every nonzero program code untouched.
Success runs the complete writeback and exits with zero. The input in this
statement is the account image returned by the invocation. -/
theorem transfer_response (b s : ByteArray) (r : Regs) (x y : Nat)
    (h8 : r 8 = AgaveCursor.addr x) (h7 : r 7 = AgaveCursor.addr y)
    (h10 : r 10 = stackRegionStart + 4096) (hs : s.size = 4096)
    (sep : x+432 ≤ y) (hy : y+96 ≤ b.size) (hm : b.size < 2^32) :
    Returns (afterProof.drop (2 + (bonsaiCode true).length + 199)) r b s
      (r 0, if r 0 = 0 then settledBytes b s x y else b) := by
  rw [post_transfer_stream]
  apply TokenCpi.afterCpi_returns
  · intro ok
    rw [ite_eq_left ok, ok]
    exact writeback_exec b s r x y h8 h7 h10 hs sep hy hm
  · intro err
    rw [ite_eq_right err]

/-- The continuation is fetched from the actual loaded instruction stream
of any successful vault link. The two words after the call are the status
test and the rejecting EXIT, followed by the complete writeback. -/
theorem linked_transfer_response (verifier : Code) (elf : ByteArray)
    (linked : link verifier = some elf) :
    ∃ img pc, loadStrictSbpfV3 elf = some img ∧
      img.words[pc]? = some (encodeInsnWord (.callSyscall syscallInvokeSignedC)) ∧
      ∀ (b s : ByteArray) (r : Regs) (x y cu : Nat),
        r 8 = AgaveCursor.addr x → r 7 = AgaveCursor.addr y →
        r 10 = stackRegionStart + 4096 → s.size = 4096 →
        x+432 ≤ y → y+96 ≤ b.size → b.size < 2^32 → 28 ≤ cu →
        runVault cu (vaultState img.words.toArray (pc+1) cu r b s) =
          some (r 0, if r 0 = 0 then settledBytes b s x y else b) := by
  obtain ⟨body, _, bound, words⟩ := link_loaded verifier elf linked
  cases loaded : loadStrictSbpfV3 elf with
  | none => simp only [loaded, Option.map_none, reduceCtorEq] at words
  | some img =>
    rw [loaded, Option.map_some, Option.some.injEq] at words
    let loc := before ++ body ++ (stagedProof ++ verifier) ++
      ([account .r8 0, .add64Imm .r8 88] ++ bonsaiCode true)
    let pc := loc.length + 198
    have code : before ++ body ++ (stagedProof ++ verifier ++ afterProof) =
        loc ++ (transferCheckedCode ++ writeback) := by
      simp only [loc, afterProof, List.append_assoc]
    rw [code] at words bound
    have suffix : img.words.drop pc =
        (SbpfInsn.callSyscall syscallInvokeSignedC :: (TokenCpi.afterCpi ++ writeback)).map encodeInsnWord := by
      have fit : 198 ≤ transferCheckedCode.length := by
        have h := congrArg List.length TokenCpi.transfer_continuation
        rw [List.length_drop, List.length_cons] at h
        omega
      unfold pc
      rw [words, ← List.map_drop, ← List.drop_drop, List.drop_left,
        List.drop_append_of_le_length fit, TokenCpi.transfer_continuation, List.cons_append]
    refine ⟨img,pc,rfl,?_,?_⟩
    · rw [← List.head?_drop, suffix]; rfl
    intro b s r x y cu h8 h7 h10 hs sep hy hm budget
    have ret := transfer_response b s r x y h8 h7 h10 hs sep hy hm
    rw [post_transfer_stream] at ret
    have length : (TokenCpi.afterCpi ++ writeback).length = 28 := by decide
    have fits : pc + 1 + 28 ≤ 2^64 := by
      rw [List.length_append] at bound
      unfold pc
      omega
    apply ret _ (pc+1) cu (by rw [length]; exact fits) (by rw [length]; exact budget)
    intro j i hj
    rw [List.getElem?_toArray, Nat.add_assoc, Nat.add_comm 1,
      ← List.getElem?_drop, suffix, List.map_cons, List.getElem?_cons_succ,
      List.getElem?_map, hj, Option.map_some]

private theorem put32_other_byte (b : ByteArray) (w i : Nat) (v : Hash256)
    (h : i < w ∨ w+32 ≤ i) : (put32 b w v).get! i = b.get! i := by
  simp (disch := omega) only [put32, storeLE64, get_storeLE_other]

theorem settled_frame (b s : ByteArray) (x y i : Nat)
    (hc : i < x+24 ∨ x+32 ≤ i) (he : i < x+40 ∨ x+48 ≤ i)
    (hp : i < x+176 ∨ x+208 ≤ i) (hr : i < x+240 ∨ x+272 ≤ i)
    (hm : i < x+424 ∨ x+432 ≤ i) :
    (settledBytes b s x y).get! i = b.get! i := by
  rw [settledBytes, storeLE64, get_storeLE_other _ _ _ _ _ hm,
    put32_other_byte _ _ _ _ hr, counter_bytes_other _ _ _ ⟨hc,he⟩, put32_other_byte _ _ _ _ hp]

@[simp] theorem settled_size (b s : ByteArray) (x y : Nat) :
    (settledBytes b s x y).size = b.size := by
  simp only [settledBytes, counterBytes, size_storeLE64, size_put32]

/-- The message opened by Keccak, proposed portfolio, root and mask appear
in the account at their precise byte offsets. -/
theorem settled_fields (b s : ByteArray) (x y : Nat) (h : x+432 ≤ b.size) :
    let t := settledBytes b s x y
    read32 t (x+16) = metadataWords true b x ∧ read32 t (x+176) = read32 b (y+64) ∧
    read32 t (x+240) = read32 s 3968 ∧ loadLE64 t (x+424) 8 = 0 := by
  have size (v : Hash256) : (counterBytes (put32 b (x+176) v) x).size = b.size := by
    simp only [counterBytes,size_storeLE64,size_put32]
  dsimp only [settledBytes]
  refine ⟨?_,?_,?_,?_⟩
  · rw [read32_storeLE64_other _ _ _ _ (by omega), read32_put32_other _ _ _ _ (by omega),
      counter_bytes_same _ x (by rw [size_put32]; omega)]
    simp (disch := omega) only [metadataWords, loadLE64_put32_other]
  · rw [read32_storeLE64_other _ _ _ _ (by omega), read32_put32_other _ _ _ _ (by omega),
      counterBytes, read32_storeLE64_other _ _ _ _ (by omega),
      read32_storeLE64_other _ _ _ _ (by omega), read32_put32 _ _ _ (by omega)]
  · rw [read32_storeLE64_other _ _ _ _ (by omega), read32_put32 _ _ _ (by rw [size]; omega)]
  · exact loadLE64_storeLE64_same _ _ _ (by rw [size_put32, size]; omega)

/-- Preflight and post-CPI writeback as a two-sided contract. The token CPI
can change the rest of the serialized input. Only the two counter values are
carried across this boundary. A failed preflight ignores any suffix. -/
theorem counters_and_writeback (b c s t : ByteArray) (r v : Regs) (x y : Nat)
    (h8 : r 8 = AgaveCursor.addr x) (hx : x + 48 ≤ b.size) (hm : b.size < 2^32)
    (h0 : r 0 = agaveStatusInvalidAccountData)
    (post8 : v 8 = AgaveCursor.addr x) (post7 : v 7 = AgaveCursor.addr y)
    (post10 : v 10 = stackRegionStart + 4096) (ht : t.size = 4096)
    (sep : x+432 ≤ y) (hy : y+96 ≤ c.size) (hc : c.size < 2^32)
    (cursor : loadLE64 c (x+24) 8 = loadLE64 b (x+24) 8)
    (epoch : loadLE64 c (x+40) 8 = loadLE64 b (x+40) 8) :
    if loadLE64 b (x+24) 8 = 0xffffffffffffffff ∨ loadLE64 b (x+40) 8 = 0xffffffffffffffff then
      ∀ tail : Code, Returns (counters.flatMap counterGuard ++ tail) r b s
        (agaveStatusInvalidAccountData,b)
    else
      let result := settledBytes c t x y
      (∃ u, Executes (counters.flatMap counterGuard) 4 4 b r s u s) ∧
      Returns writeback v c t (0, result) ∧
      (loadLE64 result (x+24) 8).toNat = (loadLE64 b (x+24) 8).toNat + 1 ∧
      (loadLE64 result (x+40) 8).toNat = (loadLE64 b (x+40) 8).toNat + 1 ∧
      read32 result (x+176) = read32 c (y+64) ∧
      read32 result (x+240) = read32 t 3968 ∧ loadLE64 result (x+424) 8 = 0 := by
  have g := counter_guard_atomic b s r x h8 hx hm h0
  split <;> rename_i h
  · exact g.1 h
  · obtain ⟨u, ex, _, cur, ep⟩ := g.2 h
    obtain ⟨words, rest⟩ := settled_fields c t x y (by omega)
    refine ⟨⟨u, ex⟩, writeback_exec c t v x y post8 post7 post10 ht sep hy hc, ?_, ?_, rest⟩
    · have hcur := congrArg Hash256.w1 words
      change loadLE64 (settledBytes c t x y) (x+24) 8 = loadLE64 c (x+24) 8 + 1 at hcur
      rw [hcur, cursor]
      exact cur
    · have hep := congrArg Hash256.w3 words
      change loadLE64 (settledBytes c t x y) (x+40) 8 = loadLE64 c (x+40) 8 + 1 at hep
      rw [hep, epoch]
      exact ep

private theorem at_last_epoch (b s : ByteArray) (r : Regs)
    (hb : b.size = 85120) (hs : s.size = 4096)
    (h8 : r 8 = AgaveCursor.addr 96) (h7 : r 7 = AgaveCursor.addr 85000)
    (h10 : r 10 = stackRegionStart + 4096) (h0 : r 0 = agaveStatusInvalidAccountData)
    (old : read32 b 112 = ⟨0,0xffffffff,0,0xfffffffffffffffe⟩) :
    let t := settledBytes b s 96 85000
    (∃ u, Executes (counters.flatMap counterGuard) 4 4 b r s u s) ∧
    Returns writeback r b s (0,t) ∧ loadLE64 t 120 8 = 0x100000000 ∧
    loadLE64 t 136 8 = 0xffffffffffffffff ∧ t.get! 271 = b.get! 271 ∧
    Returns (counters.flatMap counterGuard ++ writeback) r t s (agaveStatusInvalidAccountData,t) := by
  intro after
  have hsize : after.size = 85120 := (settled_size _ _ _ _).trans hb
  have hOld := Hash256.mk.inj old
  have c : loadLE64 b 120 8 = 0xffffffff := hOld.2.1
  have e : loadLE64 b 136 8 = 0xfffffffffffffffe := hOld.2.2.2
  have new : read32 after 112 = ⟨0,0x100000000,0,0xffffffffffffffff⟩ := by
    have hh := (settled_fields b s 96 85000 (by rw [hb]; decide)).1
    rw [hh]
    change (let a := read32 b 112
            Hash256.mk a.w0 (a.w1 + 1) a.w2 (a.w3 + 1)) = _
    rw [old]
    rfl
  have steps := Hash256.mk.inj new
  have next : loadLE64 after 136 8 = 0xffffffffffffffff := steps.2.2.2
  have pass := counter_guard_atomic b s r 96 h8 (by rw [hb]; decide) (by rw [hb]; decide) h0
  have reject := counter_guard_atomic after s r 96 h8 (by rw [hsize]; decide) (by rw [hsize]; decide) h0
  have legal : ¬ (loadLE64 b 120 8 = 0xffffffffffffffff ∨ loadLE64 b 136 8 = 0xffffffffffffffff) := by
    rw [c, e]; decide
  obtain ⟨u,run,_⟩ := pass.2 legal
  exact ⟨⟨u,run⟩, writeback_exec b s r 96 85000 h8 h7 h10 hs (by decide)
    (by rw [hb]; decide) (by rw [hb]; decide), steps.2.1, next,
    settled_frame b s 96 85000 271 (by decide) (by decide) (by decide) (by decide) (by decide),
    reject.1 (.inr next) writeback⟩

/-- The first transaction reaches the final representable epoch. Reusing
the updated vault rejects before the suffix, even if that suffix would
write another state. The instruction pointer is beyond 32 KiB and the
last byte of the mandate immediately before the portfolio is preserved. -/
theorem counter_boundary_witness :
    let r : Regs := fun j => match j.val with
      | 7 => AgaveCursor.addr 85000
      | 8 => AgaveCursor.addr 96
      | 10 => stackRegionStart + 4096
      | _ => agaveStatusInvalidAccountData
    let s := put32 (zeroBytes 4096) 3968 ⟨0,3,5,0x8000000000000000⟩
    let b := put32 (zeroBytes 85120) 112 ⟨0,0xffffffff,0,0xfffffffffffffffe⟩
    let t := settledBytes b s 96 85000
    (∃ u, Executes (counters.flatMap counterGuard) 4 4 b r s u s) ∧
    Returns writeback r b s (0,t) ∧ loadLE64 t 120 8 = 0x100000000 ∧
    loadLE64 t 136 8 = 0xffffffffffffffff ∧ t.get! 271 = b.get! 271 ∧
    Returns (counters.flatMap counterGuard ++ writeback) r t s (agaveStatusInvalidAccountData,t) := by
  intro r s b t
  have size : (zeroBytes 85120).size = 85120 := Array.size_replicate
  have hb : b.size = 85120 := by unfold b; rw [size_put32, size]
  have hs : s.size = 4096 := by unfold s; rw [size_put32]; exact Array.size_replicate
  have old : read32 b 112 = ⟨0,0xffffffff,0,0xfffffffffffffffe⟩ :=
    read32_put32 _ _ _ (by rw [size]; decide)
  exact at_last_epoch b s r hb hs rfl rfl rfl rfl old

end Aurora.Target.ChainPackage.VaultAbi
end
