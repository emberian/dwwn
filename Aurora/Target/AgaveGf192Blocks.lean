module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveGf192Loop

/-! Exact metered execution of the field assembly blocks. A block is
parameterized by the surrounding executable, entry PC and meter reserve.
The proof uses the first 4 KiB stack frame and covers any contiguous input. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Target.SbpfV3

open Aurora.Mounts.SvmMount Aurora.Exec.FieldsSoA Aurora.Lift
namespace GfKernel

/-- Word displacements use the signed 16-bit ISA encoding. -/
@[expose] def mapped (o : UInt16) : Prop := 61440 ≤ o.toNat ∧ o.toNat ≤ 65528

@[expose] def read (s : ByteArray) (o : UInt16) : UInt64 := loadLE64 s (o.toNat-61440) 8
@[expose] def write (s : ByteArray) (o : UInt16) (v : UInt64) : ByteArray :=
  storeLE64 s (o.toNat-61440) v 8

@[simp] theorem size_write (s : ByteArray) (o : UInt16) (v : UInt64) :
    (write s o v).size = s.size := size_storeLE64 _ _ _ _

/-- In any executable containing the given code, run exactly the given
number of machine steps, preserving the whole input and the meter reserve. -/
@[expose] def Block (code : List SbpfInsn) (cost : Nat) (r : Regs)
    (s s' : ByteArray) (P : Regs → Prop) : Prop :=
  ∀ b t pc cu, pc + code.length ≤ 2^64 → EncodedAt t pc code →
    ∃ u, runMachineSteps svmV3Machine cost (vaultState t pc (cu + cost) r b s) =
      some (vaultState t (pc + code.length) cu u b s') ∧ P u

private theorem add_steps (n m : Nat) (s u : SvmV3State)
    (h : runMachineSteps svmV3Machine n s = some u) :
    runMachineSteps svmV3Machine (n+m) s = runMachineSteps svmV3Machine m u := by
  induction n generalizing s with
  | zero => rw [runMachineSteps] at h; cases h; rw [Nat.zero_add]
  | succ n ih =>
    rw [Nat.succ_add, runMachineSteps]
    rw [runMachineSteps] at h
    cases hs : svmV3Machine.step s <;> rw [hs] at h <;> first | contradiction | exact ih _ h

variable {code tail : List SbpfInsn} {k m : Nat} {r u : Regs}
  {s w z : ByteArray} {P Q : Regs → Prop}

theorem Block.append (left : Block code k r s w P) (right : ∀ u, P u → Block tail m u w z Q) :
    Block (code ++ tail) (k + m) r s z Q := by
  intro b t pc cu good hit
  rw [List.length_append] at good
  have hl : EncodedAt t pc code := by
    intro j i hj
    apply hit
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).choose, hj]
  have hr : EncodedAt t (pc+code.length) tail := by
    intro j i hj
    rw [Nat.add_assoc]
    apply hit
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hj]
  obtain ⟨u,h,hu⟩ := left b t pc (cu+m) (by omega) hl
  obtain ⟨v,h',hv⟩ := right u hu b t (pc+code.length) cu (by omega) hr
  refine ⟨v, ?_, hv⟩
  rw [show cu+(k+m) = cu+m+k by omega, add_steps k m _ _ h,
      List.length_append, ← Nat.add_assoc]
  exact h'

theorem Block.nil (done : P r) : Block [] 0 r s s P := fun _ _ _ _ _ _ => ⟨r,rfl,done⟩

private theorem lead (i : SbpfInsn)
    (h : ∀ (b : ByteArray) (t : Array UInt64) (pc cu : Nat),
      svmV3RefExec (vaultState t pc (cu+1) r b s) (VaultPredicate.decoded i) =
        .next (vaultState t (pc+1) cu u b w))
    (rest : Block tail k u w z P) : Block (i :: tail) (k+1) r s z P := by
  intro b t pc cu good hit
  simp only [List.length_cons] at good
  have hn : EncodedAt t (pc+1) tail := by
    intro j x hj
    rw [Nat.add_assoc, Nat.add_comm 1]
    exact hit (j+1) x hj
  obtain ⟨v,hv,p⟩ := rest b t (pc+1) cu (by omega) hn
  have hi : t[pc]? = some (encodeInsnWord i) := hit 0 i rfl
  have hw : (UInt64.ofNat pc).toNat = pc := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hd := VaultPredicate.decoded_eq i
  unfold decodeSvmV3 at hd
  have step : svmV3Machine.step (vaultState t pc (cu+k+1) r b s) =
      .next (vaultState t (pc+1) (cu+k) u b w) := by
    change svmV3RefStep _ = _
    rw [← h b t pc (cu+k)]
    simp only [svmV3RefStep, vaultState, SvmProgram.instrAt, hw, hi, hd]
  refine ⟨v, ?_, p⟩
  rw [runMachineSteps, ← Nat.add_assoc cu, step, List.length_cons,
    show pc + (tail.length+1) = pc+1+tail.length by omega]
  exact hv

private theorem load (d : SbpfReg) (o : UInt16)
    (fp : r 10 = stackRegionStart + 4096) (hs : 4096 ≤ s.size) (ho : mapped o)
    (rest : Block tail k (setRegFn r d.mounted (read s o)) s z P) :
    Block (.ldxdw d .r10 o :: tail) (k+1) r s z P := by
  refine lead _ ?_ rest
  intro b t pc cu
  have ht : (vaultMem b s).translate ({ text := t } : SvmProgram).memCfg
      (r SbpfReg.r10.mounted + sx16 o) 8 false = some ⟨.stack, o.toNat - 61440⟩ := by
    change (vaultMem b s).translate {} (r 10 + sx16 o) 8 false = _
    rw [fp, vault_stack_translate _ _ o false ho.1 ho.2 hs]
  simp only [VaultPredicate.decoded, svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff,
    Nat.zero_le, decide_true, ↓reduceIte, SvmMemSz.bytes, ht, vault_stack_load, UInt64.ofNat_add]
  rfl

private theorem store (d : SbpfReg) (o : UInt16)
    (fp : r 10 = stackRegionStart + 4096) (hs : 4096 ≤ s.size) (ho : mapped o)
    (rest : Block tail k r (write s o (r d.mounted)) z P) :
    Block (.stxdw .r10 d o :: tail) (k+1) r s z P := by
  refine lead _ ?_ rest
  intro b t pc cu
  have hg : (vaultMem b s).growForWrite ({ text := t } : SvmProgram).memCfg
      (r SbpfReg.r10.mounted + sx16 o) 8 = vaultMem b s := rfl
  have ht : (vaultMem b s).translate ({ text := t } : SvmProgram).memCfg
      (r SbpfReg.r10.mounted + sx16 o) 8 true = some ⟨.stack, o.toNat - 61440⟩ := by
    change (vaultMem b s).translate {} (r 10 + sx16 o) 8 true = _
    rw [fp, vault_stack_translate _ _ o true ho.1 ho.2 hs]
  simp only [VaultPredicate.decoded, svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff,
    Nat.zero_le, decide_true, ↓reduceIte, SvmMemSz.bytes, hg, ht, SvmOperand.evalSx,
    vault_stack_store, UInt64.ofNat_add]
  rfl

private theorem xor (d a : SbpfReg)
    (rest : Block tail k (setRegFn r d.mounted (r d.mounted ^^^ r a.mounted)) s z P) :
    Block (.xor64 d a :: tail) (k+1) r s z P := by
  refine lead _ ?_ rest
  intro b t pc cu
  simp only [VaultPredicate.decoded, svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff,
    Nat.zero_le, decide_true, ↓reduceIte, UInt64.ofNat_add]
  rfl

private theorem move (d : SbpfReg) (v : UInt32)
    (rest : Block tail k (setRegFn r d.mounted (zx32 (lo32 (sx32 v)))) s z P) :
    Block (.mov32Imm d v :: tail) (k+1) r s z P := by
  refine lead _ ?_ rest
  intro b t pc cu
  simp only [VaultPredicate.decoded, svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff,
    Nat.zero_le, decide_true, ↓reduceIte, UInt64.ofNat_add]
  rfl


/-- Persistent components during arithmetic. r6 and r7 are restored
at the end from stack words 48 and 56. -/
@[expose] def Ready (r u : Regs) : Prop :=
  u 4 = 63 ∧ u 5 = 1 ∧ u 7 = 0x1b ∧ ∀ i : SvmReg, 8 ≤ i.val → u i = r i

theorem Ready.fp (h : Ready r u) (base : r 10 = stackRegionStart+4096) :
    u 10 = stackRegionStart+4096 :=
  (h.2.2.2 10 (by decide)).trans base

private theorem Ready.put {v : UInt64} {d : SvmReg} (h : Ready r u) (hd : d.val < 4) :
    Ready r (setRegFn u d v) := by
  have hs : ∀ i : SvmReg, 4 ≤ i.val → setRegFn u d v i = u i := by
    intro i hi
    have hn : i ≠ d := by intro e; subst d; omega
    simp only [setRegFn, decide_eq_true_eq, hn, ↓reduceIte]
  exact ⟨(hs 4 (by decide)).trans h.1, (hs 5 (by decide)).trans h.2.1,
    (hs 7 (by decide)).trans h.2.2.1, fun i hi => (hs i (by omega)).trans (h.2.2.2 i hi)⟩

@[expose] def save (s : ByteArray) (r : Regs) : ByteArray :=
  write (write s (scratch+48) (r 6)) (scratch+56) (r 7)

theorem setup_runs (r : Regs) (s : ByteArray) (base : r 10 = stackRegionStart+4096)
    (hs : 4096 ≤ s.size) : Block setup 5 r s (save s r) (Ready r) := by
  refine store _ _ base hs ⟨by decide, by decide⟩ ?_
  refine store _ _ base (by rw [size_write]; exact hs) ⟨by decide, by decide⟩ ?_
  apply move
  apply move
  apply move
  apply Block.nil
  refine ⟨rfl,rfl,rfl,?_⟩
  intro i hi
  have h7 : i ≠ SbpfReg.r7.mounted := by
    intro e; subst i; exact (by decide : ¬ 8 ≤ SbpfReg.r7.mounted.val) hi
  have h5 : i ≠ SbpfReg.r5.mounted := by
    intro e; subst i; exact (by decide : ¬ 8 ≤ SbpfReg.r5.mounted.val) hi
  have h4 : i ≠ SbpfReg.r4.mounted := by
    intro e; subst i; exact (by decide : ¬ 8 ≤ SbpfReg.r4.mounted.val) hi
  simp only [setRegFn, decide_eq_true_eq, h4, h5, h7, ↓reduceIte]

private theorem product_runs (bits : Nat) (h : Ready r u) (s : ByteArray) :
    Block (product bits) (productCost bits) u s s
      (fun v => Ready r v ∧ v 0 = accumulate (min bits 64) 0 (u 1) (u 2)) := by
  intro b t pc cu good hit
  obtain ⟨v,hv,h0,h4,h5,h7,hh⟩ := product_mounted bits t pc cu u b s
    h.1 h.2.1 h.2.2.1 good hit
  exact ⟨v,hv,⟨h4,h5,h7,fun i hi => (hh i hi).trans (h.2.2.2 i hi)⟩,
    h0.trans (accumulate_truncated bits _ _).symm⟩

private theorem store_product (off : UInt16) (bits : Nat)
    (base : r 10 = stackRegionStart+4096) (h : Ready r u)
    (hs : 4096 ≤ s.size) (ho : mapped off) :
    Block (product bits ++ [.stxdw .r10 .r0 off]) (productCost bits + 1) u s
      (write s off (accumulate (min bits 64) 0 (u 1) (u 2))) (Ready r) := by
  refine (product_runs bits h s).append ?_
  intro v hv
  rw [← hv.2]
  exact store _ _ (hv.1.fp base) hs ho (Block.nil hv.1)

theorem direct_runs (a b out : UInt16) (bits : Nat)
    (base : r 10 = stackRegionStart+4096) (h : Ready r u) (hs : 4096 ≤ s.size)
    (ha : mapped a) (hb : mapped b) (ho : mapped (scratch+out)) :
    Block (direct a b out bits) (productCost bits + 3) u s
      (write s (scratch+out) (accumulate (min bits 64) 0 (read s a) (read s b))) (Ready r) := by
  rw [direct, List.append_assoc]
  refine load _ _ (h.fp base) hs ha ?_
  refine load _ _ ?_ hs hb ?_
  · exact h.fp base
  · refine store_product _ _ base ?_ hs ho
    exact (h.put (by decide)).put (by decide)

theorem direct64_runs (a b out : UInt16)
    (base : r 10 = stackRegionStart+4096) (h : Ready r u) (hs : 4096 ≤ s.size)
    (ha : mapped a) (hb : mapped b) (ho : mapped (scratch+out)) :
    Block (direct a b out 64) 773 u s
      (write s (scratch+out) (gf64MulExec (read s a) (read s b))) (Ready r) := by
  have hh := direct_runs a b out 64 base h hs ha hb ho
  rw [show min 64 64 = 64 by rfl, accumulate_64] at hh
  exact hh

theorem mixed_runs (a b i j out : UInt16)
    (base : r 10 = stackRegionStart+4096) (h : Ready r u) (hs : 4096 ≤ s.size)
    (hai : mapped (a+i)) (haj : mapped (a+j))
    (hbi : mapped (b+i)) (hbj : mapped (b+j)) (ho : mapped (scratch+out)) :
    Block (mixed a b i j out) 777 u s
      (write s (scratch+out) (gf64MulExec (read s (a+i) ^^^ read s (a+j))
        (read s (b+i) ^^^ read s (b+j)))) (Ready r) := by
  rw [mixed, List.append_assoc, ← accumulate_64]
  refine load _ _ (h.fp base) hs hai ?_
  refine load _ _ ?_ hs haj ?_
  · exact h.fp base
  apply xor
  refine load _ _ ?_ hs hbi ?_
  · exact h.fp base
  refine load _ _ ?_ hs hbj ?_
  · exact h.fp base
  apply xor
  refine store_product _ 64 base ?_ hs ho
  apply Ready.put _ (by decide)
  apply Ready.put _ (by decide)
  apply Ready.put _ (by decide)
  apply Ready.put _ (by decide)
  apply Ready.put _ (by decide)
  exact h.put (by decide)

@[expose] def restXor (s : ByteArray) (acc : UInt64) (rest : List UInt16) : UInt64 :=
  rest.foldl (fun val o => val ^^^ read s (scratch+o)) acc

private theorem load_xors (rest : List UInt16)
    (base : r 10 = stackRegionStart+4096) (h : Ready r u) (hs : 4096 ≤ s.size)
    (hrs : ∀ o ∈ rest, mapped (scratch+o)) :
    Block (rest.flatMap fun o => [.ldxdw .r1 .r10 (scratch+o), .xor64 .r0 .r1])
      (rest.length * 2) u s s (fun v => Ready r v ∧ v 0 = restXor s (u 0) rest) := by
  induction rest generalizing u with
  | nil => exact Block.nil ⟨h,rfl⟩
  | cons o os ih =>
    rw [List.length_cons, Nat.succ_mul, List.flatMap_cons]
    refine load _ _ (h.fp base) hs (hrs _ (.head _)) ?_
    apply xor
    unfold restXor
    rw [List.foldl_cons]
    refine ih ?_ (fun j hj => hrs j (.tail _ hj))
    apply Ready.put _ (by decide)
    exact h.put (by decide)

theorem combine_runs (dst first : UInt16) (rest : List UInt16)
    (base : r 10 = stackRegionStart+4096) (h : Ready r u) (hs : 4096 ≤ s.size)
    (hd : mapped dst) (hf : mapped (scratch+first))
    (hrs : ∀ o ∈ rest, mapped (scratch+o)) :
    Block (combine dst first rest) (rest.length * 2 + 2) u s
      (write s dst (restXor s (read s (scratch+first)) rest)) (Ready r) := by
  rw [combine, List.append_assoc]
  refine load _ _ (h.fp base) hs hf ?_
  refine (load_xors rest base (h.put (d := SbpfReg.r0.mounted) (v := read s (scratch+first))
    (by decide)) hs hrs).append ?_
  intro v hv
  have he : v 0 = restXor s (read s (scratch+first)) rest := hv.2
  rw [← he]
  exact store _ _ (hv.1.fp base) hs hd (Block.nil hv.1)

theorem restore_runs (base : r 10 = stackRegionStart+4096) (h : Ready r u)
    (hs : 4096 ≤ s.size)
    (h6 : read s (scratch+48) = r 6) (h7 : read s (scratch+56) = r 7) :
    Block restore 2 u s s (fun v => ∀ i : SvmReg, 6 ≤ i.val → v i = r i) := by
  refine load _ _ (h.fp base) hs ⟨by decide, by decide⟩ ?_
  refine load _ _ ?_ hs ⟨by decide, by decide⟩ ?_
  · exact h.fp base
  apply Block.nil
  intro i hi
  have eq6 : SbpfReg.r6.mounted = 6 := rfl
  have eq7 : SbpfReg.r7.mounted = 7 := rfl
  rw [eq6, eq7, h6, h7]
  simp only [setRegFn, decide_eq_true_eq]
  split
  · subst i; rfl
  split
  · subst i; rfl
  rename_i n7 n6
  have e6 : i.val ≠ 6 := fun he => n6 (Fin.ext he)
  have e7 : i.val ≠ 7 := fun he => n7 (Fin.ext he)
  exact h.2.2.2 i (by omega)


/-- The setup block has a concrete stack witness including the two memory
stores and all three register constants. -/
theorem setup_witness :
    let s := zeroBytes 4096
    let r : Regs := fun _ => stackRegionStart + 4096
    mapped (scratch+56) ∧ Ready r (setRegFn (setRegFn (setRegFn r 4 63) 5 1) 7 0x1b) ∧
      Block setup 5 r s (save s r) (Ready r) := by
  intro s r
  refine ⟨⟨by decide, by decide⟩, ⟨rfl,rfl,rfl,?_⟩, setup_runs r s rfl ?_⟩
  · intro i hi
    have h7 : i ≠ 7 := by intro e; subst i; exact (by decide : ¬ 8 ≤ (7 : SvmReg).val) hi
    have h5 : i ≠ 5 := by intro e; subst i; exact (by decide : ¬ 8 ≤ (5 : SvmReg).val) hi
    have h4 : i ≠ 4 := by intro e; subst i; exact (by decide : ¬ 8 ≤ (4 : SvmReg).val) hi
    simp only [setRegFn, decide_eq_true_eq, h4, h5, h7, ↓reduceIte]
  · exact Nat.le_of_eq Array.size_replicate.symm

/-- Four instructions forming one field-addition limb. -/
@[expose] def limbAdd (dst a b : UInt16) : List SbpfInsn :=
  [.ldxdw .r1 .r10 a, .ldxdw .r2 .r10 b, .xor64 .r1 .r2, .stxdw .r10 .r1 dst]

theorem limbAdd_runs (dst a b : UInt16) (r : Regs) (s : ByteArray)
    (fp : r 10 = stackRegionStart+4096) (hs : 4096 ≤ s.size)
    (hd : mapped dst) (ha : mapped a) (hb : mapped b) :
    Block (limbAdd dst a b) 4 r s (write s dst (read s a ^^^ read s b))
      (fun u => ∀ i : SvmReg, i ≠ 1 → i ≠ 2 → u i = r i) := by
  refine load _ _ fp hs ha ?_
  refine load _ _ ?_ hs hb ?_
  · exact fp
  apply xor
  refine store _ _ ?_ hs hd ?_
  · exact fp
  apply Block.nil
  intro i h1 h2
  simp only [setRegFn, show SbpfReg.r1.mounted = 1 by rfl, show SbpfReg.r2.mounted = 2 by rfl,
    decide_eq_true_eq, h1, h2, ↓reduceIte]
end GfKernel

end Aurora.Target.ChainPackage
end
