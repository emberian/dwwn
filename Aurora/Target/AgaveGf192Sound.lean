module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveGf192Blocks

/-! The three-limb sBPF product in the mounted machine. Each field base
must leave room for three words and avoid the private eight-word spill area.
The inputs and output may overlap one another arbitrarily. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Target.SbpfV3

open Aurora.Mounts.SvmMount Aurora.Exec.FieldsSoA Aurora.Lift
namespace GfKernel

/-- Physical stack frame displacements excluding eight internal spill words. -/
@[expose] def operand (o : UInt16) : Prop :=
  mapped o ∧ (o.toNat + 8 ≤ 62536 ∨ 62600 ≤ o.toNat)

@[expose] def fieldBase (o : UInt16) : Prop :=
  61440 ≤ o.toNat ∧ o.toNat ≤ 65512 ∧ (o.toNat + 24 ≤ 62536 ∨ 62600 ≤ o.toNat)

theorem fieldBase.limb {o : UInt16} (h : fieldBase o) (k : UInt16) (bound : k.toNat ≤ 16) :
    operand (o + k) := by
  unfold fieldBase at h
  unfold operand mapped
  rw [UInt16.toNat_add]
  omega

@[expose] def readField (s : ByteArray) (o : UInt16) : GF192Word :=
  ⟨read s o, read s (o+8), read s (o+16)⟩

@[expose] def writeField (s : ByteArray) (o : UInt16) (v : GF192Word) : ByteArray :=
  write (write (write s o v.w0) (o+8) v.w1) (o+16) v.w2

private theorem read_same (s : ByteArray) (o : UInt16) (v : UInt64)
    (hs : 4096 ≤ s.size) (ho : mapped o) : read (write s o v) o = v :=
  loadLE64_storeLE64_same _ _ _ (by unfold mapped at ho; omega)

private theorem read_other (s : ByteArray) (x y : UInt16) (v : UInt64)
    (hd : (x.toNat - 61440) + 8 ≤ y.toNat - 61440 ∨
      (y.toNat - 61440) + 8 ≤ x.toNat - 61440) :
    read (write s x v) y = read s y :=
  loadLE64_storeLE64_other s _ _ v hd

private theorem read_spill (s : ByteArray) (o k : UInt16) (v : UInt64)
    (ho : operand o) (hk : k.toNat ≤ 56) :
    read (write s (scratch+k) v) o = read s o := by
  apply read_other
  unfold operand mapped at ho
  rw [UInt16.toNat_add, show scratch.toNat = 62536 by decide]
  omega

private theorem read_data (s : ByteArray) (o k : UInt16) (v : UInt64)
    (ho : operand o) (hk : k.toNat ≤ 56) :
    read (write s o v) (scratch+k) = read s (scratch+k) := by
  apply read_other
  unfold operand mapped at ho
  rw [UInt16.toNat_add, show scratch.toNat = 62536 by decide]
  omega

theorem readField_writeField (s : ByteArray) (o : UInt16) (v : GF192Word)
    (hs : 4096 ≤ s.size) (ho : fieldBase o) :
    readField (writeField s o v) o = v := by
  have h0 := (ho.limb 0 (by decide)).1
  rw [UInt16.add_zero] at h0
  have h8 := (ho.limb 8 (by decide)).1
  have h16 := (ho.limb 16 (by decide)).1
  have e8 : (o + 8).toNat = o.toNat + 8 := by
    unfold fieldBase at ho
    rw [UInt16.toNat_add, show (8 : UInt16).toNat = 8 by decide]; omega
  have e16 : (o + 16).toNat = o.toNat + 16 := by
    unfold fieldBase at ho
    rw [UInt16.toNat_add, show (16 : UInt16).toNat = 16 by decide]; omega
  have ge := h0.1
  rw [readField, writeField, read_other _ _ o _ (by omega), read_other _ _ o _ (by omega),
    read_same _ _ _ hs h0, read_other _ _ (o+8) _ (by omega),
    read_same _ _ _ (by rw [size_write]; exact hs) h8,
    read_same _ _ _ (by rw [size_write, size_write]; exact hs) h16]

variable {s w : ByteArray} {r u : Regs}

private def Keeps (s w : ByteArray) : Prop :=
  w.size = s.size ∧ ∀ o, operand o → read w o = read s o

private theorem Keeps.after (hw : Keeps s w) (k : UInt16) (v : UInt64) (hk : k.toNat ≤ 56) :
    Keeps s (write w (scratch+k) v) :=
  ⟨(size_write _ _ _).trans hw.1, fun o ho =>
    (read_spill _ _ _ _ ho hk).trans (hw.2 o ho)⟩

private theorem keep_save (s : ByteArray) (r : Regs) : Keeps s (save s r) :=
  ((show Keeps s s from ⟨rfl,fun _ _ => rfl⟩).after 48 _ (by decide)).after 56 _ (by decide)

private theorem capture (a b out : UInt16)
    (base : r 10 = stackRegionStart+4096) (h : Ready r u) (hs : 4096 ≤ s.size)
    (hw : Keeps s w) (ha : operand a) (hb : operand b) (ho : mapped (scratch+out)) :
    Block (direct a b out 64) 773 u w
      (write w (scratch+out) (gf64MulExec (read s a) (read s b))) (Ready r) := by
  rw [← hw.2 _ ha, ← hw.2 _ hb]
  exact direct64_runs a b out base h (by rw [hw.1]; exact hs) ha.1 hb.1 ho

private theorem cross (a b i j out : UInt16)
    (base : r 10 = stackRegionStart+4096) (h : Ready r u) (hs : 4096 ≤ s.size)
    (hw : Keeps s w) (ha : fieldBase a) (hb : fieldBase b)
    (hi : i.toNat ≤ 16) (hj : j.toNat ≤ 16) (ho : mapped (scratch+out)) :
    Block (mixed a b i j out) 777 u w
      (write w (scratch+out) (gf64MulExec (read s (a+i) ^^^ read s (a+j))
        (read s (b+i) ^^^ read s (b+j)))) (Ready r) := by
  rw [← hw.2 _ (ha.limb i hi), ← hw.2 _ (ha.limb j hj), ← hw.2 _ (hb.limb i hi),
    ← hw.2 _ (hb.limb j hj)]
  exact mixed_runs a b i j out base h (by rw [hw.1]; exact hs)
    (ha.limb i hi).1 (ha.limb j hj).1 (hb.limb i hi).1 (hb.limb j hj).1 ho


/-- Register snapshots follow the six direct/mixed products in scratch. -/
@[expose] def partials (s : ByteArray) (r : Regs) (x y : GF192Word) : ByteArray :=
  let s := save s r
  let s := write s (scratch+0) (gf64MulExec x.w0 y.w0)
  let s := write s (scratch+8) (gf64MulExec x.w1 y.w1)
  let s := write s (scratch+16) (gf64MulExec x.w2 y.w2)
  let s := write s (scratch+24) (gf64MulExec (x.w0 ^^^ x.w1) (y.w0 ^^^ y.w1))
  let s := write s (scratch+32) (gf64MulExec (x.w0 ^^^ x.w2) (y.w0 ^^^ y.w2))
  write s (scratch+40) (gf64MulExec (x.w1 ^^^ x.w2) (y.w1 ^^^ y.w2))

private def gather (a b : UInt16) : List SbpfInsn :=
  setup ++ (direct a b 0 64 ++ (direct (a+8) (b+8) 8 64 ++ (direct (a+16) (b+16) 16 64 ++
    (mixed a b 0 8 24 ++ (mixed a b 0 16 32 ++ mixed a b 8 16 40)))))

private theorem gather_runs (a b : UInt16) (r : Regs) (s : ByteArray)
    (base : r 10 = stackRegionStart+4096) (hs : 4096 ≤ s.size)
    (ha : fieldBase a) (hb : fieldBase b) :
    Block (gather a b) 4655 r s (partials s r (readField s a) (readField s b)) (Ready r) := by
  have ha0 : operand a := by simpa only [UInt16.add_zero] using ha.limb 0 (by decide)
  have hb0 : operand b := by simpa only [UInt16.add_zero] using hb.limb 0 (by decide)
  let x := readField s a
  let y := readField s b
  have k := keep_save s r
  have k0 := k.after 0 (gf64MulExec x.w0 y.w0) (by decide)
  have k1 := k0.after 8 (gf64MulExec x.w1 y.w1) (by decide)
  have k2 := k1.after 16 (gf64MulExec x.w2 y.w2) (by decide)
  have k3 := k2.after 24 (gf64MulExec (x.w0 ^^^ x.w1) (y.w0 ^^^ y.w1)) (by decide)
  have k4 := k3.after 32 (gf64MulExec (x.w0 ^^^ x.w2) (y.w0 ^^^ y.w2)) (by decide)
  unfold gather
  refine Block.append (m := 4650) (setup_runs r s base hs) ?_
  intro u hu
  refine Block.append (m := 3877) (capture a b 0 base hu hs k ha0 hb0 ⟨by decide, by decide⟩) ?_
  intro v hv
  refine Block.append (m := 3104) (capture _ _ 8 base hv hs k0 (ha.limb 8 (by decide))
    (hb.limb 8 (by decide)) ⟨by decide, by decide⟩) ?_
  intro z hz
  refine Block.append (m := 2331) (capture _ _ 16 base hz hs k1 (ha.limb 16 (by decide))
    (hb.limb 16 (by decide)) ⟨by decide, by decide⟩) ?_
  intro w hw
  have p := cross a b 0 8 24 base hw hs k2 ha hb (by decide) (by decide) ⟨by decide, by decide⟩
  simp only [UInt16.add_zero] at p
  refine Block.append (m := 1554) p ?_
  intro y' hy
  have p' := cross a b 0 16 32 base hy hs k3 ha hb (by decide) (by decide) ⟨by decide, by decide⟩
  simp only [UInt16.add_zero] at p'
  refine Block.append (m := 777) p' ?_
  intro x' hx
  exact cross a b 8 16 40 base hx hs k4 ha hb (by decide) (by decide) ⟨by decide, by decide⟩

private theorem saved_values (s : ByteArray) (r : Regs) (x y : GF192Word) (hs : 4096 ≤ s.size) :
    let w := partials s r x y
    restXor w (read w (scratch+0)) [40,8,16] = (gf192MulExec x y).w0 ∧
    restXor w (read w (scratch+24)) [0,40] = (gf192MulExec x y).w1 ∧
    restXor w (read w (scratch+32)) [0,8] = (gf192MulExec x y).w2 ∧
    read w (scratch+48) = r 6 ∧ read w (scratch+56) = r 7 := by
  intro w
  simp only [restXor, List.foldl_cons, List.foldl_nil, w, partials, save]
  simp (disch := decide) only [read_other]
  simp (disch := first | simp only [size_write]; exact hs | exact hs | unfold mapped; decide)
    only [read_same]
  simp only [gf192MulExec, reducedProductLoop_correct, gf64MulExec, clmul64, and_self]

private abbrev Selection := UInt16 × List UInt16

private def Selects (sel : Selection) : Prop := ∀ i ∈ sel.1 :: sel.2, i.toNat ≤ 56

private def selected (w : ByteArray) (sel : Selection) : UInt64 :=
  restXor w (read w (scratch+sel.1)) sel.2

private theorem restored (dst : UInt16) (p : GF192Word) (r : Regs) (s : ByteArray)
    (hd : fieldBase dst) (h6 : read s (scratch+48) = r 6) (h7 : read s (scratch+56) = r 7) :
    read (writeField s dst p) (scratch+48) = r 6 ∧
    read (writeField s dst p) (scratch+56) = r 7 := by
  have d0 : operand dst := by simpa only [UInt16.add_zero] using hd.limb 0 (by decide)
  have d1 := hd.limb 8 (by decide)
  have d2 := hd.limb 16 (by decide)
  simp (disch := decide) only [writeField, read_data _ _ _ _ d0, read_data _ _ _ _ d1,
    read_data _ _ _ _ d2, h6, h7, and_self]

private theorem selected_write (s : ByteArray) (dst : UInt16) (v : UInt64)
    (sel : Selection) (hd : operand dst) (hsel : Selects sel) :
    selected (write s dst v) sel = selected s sel := by
  have rest (acc : UInt64) (os : List UInt16) (ho : ∀ i ∈ os, i.toNat ≤ 56) :
      restXor (write s dst v) acc os = restXor s acc os := by
    induction os generalizing acc with
    | nil => simp only [restXor, List.foldl_nil]
    | cons i os ih =>
      unfold restXor
      rw [List.foldl_cons, List.foldl_cons, read_data _ _ _ _ hd (ho _ (.head _))]
      exact ih (acc ^^^ read s (scratch+i)) (fun j hj => ho j (.tail _ hj))
  rw [selected, read_data _ _ _ _ hd (hsel _ (.head _)), rest _ _ (fun j hj => hsel j (.tail _ hj))]
  rfl

private def selectCost (sel : Selection) := sel.2.length * 2 + 2

private theorem write_result (dst : UInt16) (sel : Selection) (v : UInt64)
    (base : r 10 = stackRegionStart+4096) (hu : Ready r u)
    (hw : 4096 ≤ w.size) (hd : operand dst) (hok : Selects sel)
    (h : selected w sel = v) :
    Block (combine dst sel.1 sel.2) (selectCost sel) u w (write w dst v) (Ready r) := by
  have ok (i : UInt16) (hi : i.toNat ≤ 56) : mapped (scratch+i) := by
    unfold mapped
    rw [UInt16.toNat_add, show scratch.toNat = 62536 by decide]
    omega
  rw [← h]
  exact combine_runs dst sel.1 sel.2 base hu hw hd.1 (ok _ (hok _ (.head _)))
    (fun i hi => ok i (hok i (.tail _ hi)))

private def reduce (dst : UInt16) (i j k : Selection) : List SbpfInsn :=
  combine dst i.1 i.2 ++ (combine (dst+8) j.1 j.2 ++
    (combine (dst+16) k.1 k.2 ++ restore))

private theorem reduce_runs (dst : UInt16) (p : GF192Word) (i j k : Selection)
    (base : r 10 = stackRegionStart+4096) (hu : Ready r u)
    (hw : 4096 ≤ w.size) (hd : fieldBase dst)
    (hi : Selects i) (hj : Selects j) (hk : Selects k)
    (spec : selected w i = p.w0 ∧ selected w j = p.w1 ∧ selected w k = p.w2 ∧
      read w (scratch+48) = r 6 ∧ read w (scratch+56) = r 7) :
    Block (reduce dst i j k) (selectCost i + (selectCost j + (selectCost k + 2))) u w
      (writeField w dst p) (fun v => ∀ i : SvmReg, 6 ≤ i.val → v i = r i) := by
  have d0 : operand dst := by simpa only [UInt16.add_zero] using hd.limb 0 (by decide)
  have d1 := hd.limb 8 (by decide)
  have d2 := hd.limb 16 (by decide)
  obtain ⟨h0,h1,h2,h6,h7⟩ := spec
  unfold reduce
  refine (write_result _ i _ base hu hw d0 hi h0).append ?_
  intro u1 hu1
  have e1 : 4096 ≤ (write w dst p.w0).size := by rw [size_write]; exact hw
  refine (write_result _ j _ base hu1 e1 d1 hj ((selected_write _ _ _ _ d0 hj).trans h1)).append ?_
  intro u2 hu2
  have e2 : 4096 ≤ (write (write w dst p.w0) (dst+8) p.w1).size := by
    rw [size_write]; exact e1
  refine (write_result _ k p.w2 base hu2 e2 d2 hk ?_).append ?_
  · rw [selected_write _ _ _ _ d1 hk, selected_write _ _ _ _ d0 hk, h2]
  · intro u3 hu3
    have good := restored dst p r w hd h6 h7
    exact restore_runs base hu3 (by simp only [size_write]; exact hw) good.1 good.2

private theorem select_four (a b c d : UInt16)
    (ha : a.toNat ≤ 56) (hb : b.toNat ≤ 56) (hc : c.toNat ≤ 56) (hd : d.toNat ≤ 56) :
    Selects (a,[b,c,d]) := by
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> assumption

private theorem select_three (a b c : UInt16)
    (ha : a.toNat ≤ 56) (hb : b.toNat ≤ 56) (hc : c.toNat ≤ 56) :
    Selects (a,[b,c]) := by
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl <;> assumption

private theorem select_one (a : UInt16) (ha : a.toNat ≤ 56) : Selects (a,[]) := by
  intro i hi
  rw [List.mem_singleton] at hi
  exact hi.symm ▸ ha

theorem multiply_runs (dst a b : UInt16) (r : Regs) (s : ByteArray)
    (base : r 10 = stackRegionStart+4096) (hs : 4096 ≤ s.size)
    (hd : fieldBase dst) (ha : fieldBase a) (hb : fieldBase b) :
    let x := readField s a
    let y := readField s b
    Block (gfMulCode dst a b) 4677 r s
      (writeField (partials s r x y) dst (gf192MulExec x y))
      (fun v => ∀ i : SvmReg, 6 ≤ i.val → v i = r i) := by
  have h := Block.append (m := 22) (gather_runs a b r s base hs ha hb)
    (fun _ hu => reduce_runs dst (gf192MulExec (readField s a) (readField s b))
      (0,[40,8,16]) (24,[0,40]) (32,[0,8]) base hu
      (by simp only [partials, save, size_write]; exact hs) hd
      (select_four _ _ _ _ (by decide) (by decide) (by decide) (by decide))
      (select_three _ _ _ (by decide) (by decide) (by decide))
      (select_three _ _ _ (by decide) (by decide) (by decide))
      (saved_values s r (readField s a) (readField s b) hs))
  simp only [gfMulCode, gather, reduce, List.append_assoc] at h ⊢
  exact h

@[simp] theorem partials_size (s : ByteArray) (r : Regs) (x y : GF192Word) :
    (partials s r x y).size = s.size := by simp only [partials, save, size_write]

@[simp] theorem writeField_size (s : ByteArray) (dst : UInt16) (p : GF192Word) :
    (writeField s dst p).size = s.size := by simp only [writeField, size_write]

private theorem read_outside (s : ByteArray) (o : UInt16) (v : UInt64) (i : Nat)
    (h : i < o.toNat - 61440 ∨ o.toNat - 61440 + 8 ≤ i) :
    (write s o v).get! i = s.get! i :=
  get_storeLE_other s _ _ _ _ h

private theorem outside_partials (s : ByteArray) (r : Regs) (x y : GF192Word) (i : Nat)
    (h : i < 1096 ∨ 1160 ≤ i) : (partials s r x y).get! i = s.get! i := by
  have he (k : UInt16) (h₀ : k.toNat ≤ 56) (b : ByteArray) (v : UInt64) :
      (write b (scratch+k) v).get! i = b.get! i := by
    apply read_outside
    rw [UInt16.toNat_add, show scratch.toNat = 62536 by decide]
    omega
  simp (disch := decide) only [partials, save, he]

private theorem outside_field (s : ByteArray) (dst : UInt16) (v : GF192Word) (i : Nat)
    (hd : fieldBase dst) (h : i < dst.toNat - 61440 ∨ dst.toNat - 61440 + 24 ≤ i) :
    (writeField s dst v).get! i = s.get! i := by
  have he (k : UInt16) (hk : k.toNat ≤ 16) (b : ByteArray) (w : UInt64) :
      (write b (dst+k) w).get! i = b.get! i := by
    apply read_outside
    obtain ⟨lo,hi,_⟩ := hd
    rw [UInt16.toNat_add, Nat.mod_eq_of_lt (by omega)]
    rcases h with h|h
    · exact Or.inl (Nat.lt_of_lt_of_le h (Nat.sub_le_sub_right (Nat.le_add_right _ _) _))
    · exact Or.inr (Nat.le_trans (by omega) h)
  rw [writeField, he 16 (by decide), he 8 (by decide), read_outside _ _ _ i (by omega)]

/-- Complete field product on the actual instruction stream. The placement
checks allow both whole and partial aliases. Stack bytes outside the destination
and the 64-byte private spill region are unchanged. The ABI input buffer and
the register bank starting at r6 survive the full metered block. -/
theorem gfMulCode_mounted (dst a b : UInt16) (r : Regs) (s input : ByteArray)
    (t : Array UInt64) (pc cu : Nat)
    (base : r 10 = stackRegionStart+4096) (hs : 4096 ≤ s.size)
    (hd : fieldBase dst) (ha : fieldBase a) (hb : fieldBase b)
    (good : pc + 141 ≤ 2^64) (hit : EncodedAt t pc (gfMulCode dst a b)) :
    ∃ u out, runMachineSteps svmV3Machine 4677 (vaultState t pc (cu+4677) r input s) =
        some (vaultState t (pc+141) cu u input out) ∧
      readField out dst = gf192MulExec (readField s a) (readField s b) ∧
      out.size = s.size ∧
      (∀ i : SvmReg, 6 ≤ i.val → u i = r i) ∧
      ∀ i, (i < 1096 ∨ 1160 ≤ i) →
        (i < dst.toNat - 61440 ∨ dst.toNat - 61440 + 24 ≤ i) → out.get! i = s.get! i := by
  have hlen := gfMulCode_length dst a b
  obtain ⟨u,hu,reg⟩ := multiply_runs dst a b r s base hs hd ha hb input t pc cu
    (by rw [hlen]; exact good) hit
  rw [hlen] at hu
  refine ⟨u, _, hu, readField_writeField _ _ _ (by rw [partials_size]; exact hs) hd,
    ?_, reg, ?_⟩
  · rw [writeField_size, partials_size]
  · intro i h1 h2
    rw [outside_field _ _ _ _ hd h2, outside_partials _ _ _ _ _ h1]

theorem fieldBase_witness : fieldBase (0 - 24) ∧ operand (0 - 8) := by
  unfold fieldBase operand mapped
  decide

/-- Three component products serve both scalar multiplication and squaring. -/
@[expose] def three (s : ByteArray) (r : Regs) (p : GF192Word) :=
  write (write (write (save s r) (scratch+0) p.w0) (scratch+8) p.w1) (scratch+16) p.w2

private def gatherThree (a₀ a₁ a₂ b : UInt16) (bits : Nat) :=
  setup ++ (direct a₀ b 0 bits ++ (direct a₁ (b+8) 8 bits ++ direct a₂ (b+16) 16 bits))

private theorem direct_limb (a b out : UInt16) (bits : Nat)
    (base : r 10 = stackRegionStart+4096) (h : Ready r u) (hs : 4096 ≤ s.size)
    (hw : Keeps s w) (ha : operand a) (hb : operand b) (ho : mapped (scratch+out)) :
    Block (direct a b out bits) (productCost bits + 3) u w
      (write w (scratch+out) (gf64MulExec
        (UInt64.ofNat ((read s a).toNat % 2^(min bits 64))) (read s b))) (Ready r) := by
  rw [← accumulate_truncated, ← hw.2 _ ha, ← hw.2 _ hb]
  exact direct_runs a b out bits base h (by rw [hw.1]; exact hs) ha.1 hb.1 ho

private def lanes (s : ByteArray) (a₀ a₁ a₂ b : UInt16) (bits : Nat) : GF192Word :=
  let f := fun a c => gf64MulExec (UInt64.ofNat ((read s a).toNat % 2^(min bits 64))) (read s c)
  ⟨f a₀ b, f a₁ (b+8), f a₂ (b+16)⟩

private theorem gatherThree_runs (a₀ a₁ a₂ b : UInt16) (bits : Nat) (r : Regs) (s : ByteArray)
    (base : r 10 = stackRegionStart+4096) (hs : 4096 ≤ s.size)
    (h₀ : operand a₀) (h₁ : operand a₁) (h₂ : operand a₂) (hb : fieldBase b) :
    let k := productCost bits + 3
    Block (gatherThree a₀ a₁ a₂ b bits) (5 + (k + (k+k))) r s
      (three s r (lanes s a₀ a₁ a₂ b bits)) (Ready r) := by
  intro k
  have hb0 : operand b := by simpa only [UInt16.add_zero] using hb.limb 0 (by decide)
  let x := lanes s a₀ a₁ a₂ b bits
  have h := keep_save s r
  have k0 := h.after 0 x.w0 (by decide)
  have k1 := k0.after 8 x.w1 (by decide)
  unfold gatherThree
  refine (setup_runs r s base hs).append ?_
  intro u hu
  refine (direct_limb a₀ b 0 bits base hu hs h h₀ hb0 ⟨by decide,by decide⟩).append ?_
  intro v hv
  refine (direct_limb a₁ _ 8 bits base hv hs k0 h₁ (hb.limb 8 (by decide))
    ⟨by decide,by decide⟩).append ?_
  intro z hz
  exact direct_limb a₂ _ 16 bits base hz hs k1 h₂ (hb.limb 16 (by decide)) ⟨by decide,by decide⟩

private theorem read_three (s : ByteArray) (r : Regs) (p : GF192Word) (hs : 4096 ≤ s.size) :
    let w := three s r p
    read w (scratch+0) = p.w0 ∧ read w (scratch+8) = p.w1 ∧ read w (scratch+16) = p.w2 ∧
      read w (scratch+48) = r 6 ∧ read w (scratch+56) = r 7 := by
  simp only [three, save]
  simp (disch := decide) only [read_other]
  simp (disch := first | simp only [size_write]; exact hs | exact hs | unfold mapped; decide)
    only [read_same, and_self]

private theorem full_square (s : ByteArray) (a : UInt16) :
    let x := readField s a
    lanes s a (a+8) (a+16) a 64 = ⟨gf64SqExec x.w0, gf64SqExec x.w1, gf64SqExec x.w2⟩ := by
  have trunc (x : UInt64) : UInt64.ofNat (x.toNat % 2^(min 64 64)) = x := by
    rw [show min 64 64 = 64 by rfl, Nat.mod_eq_of_lt x.toNat_lt, UInt64.ofNat_toNat]
  simp only [lanes, readField, trunc, gf64SqExec_eq_mul_self]

theorem gfSquareCode_mounted (dst a : UInt16) (r : Regs) (s : ByteArray)
    (base : r 10 = stackRegionStart+4096) (hs : 4096 ≤ s.size)
    (hd : fieldBase dst) (ha : fieldBase a) :
    let x := readField s a
    let p : GF192Word := ⟨gf64SqExec x.w0, gf64SqExec x.w1, gf64SqExec x.w2⟩
    Block (gfSquareCode dst a) 2334 r s
      (writeField (three s r p) dst (gf192SqExec x))
      (fun v => ∀ i : SvmReg, 6 ≤ i.val → v i = r i) := by
  intro x p
  have h₀ : operand a := by simpa only [UInt16.add_zero] using ha.limb 0 (by decide)
  have h := gatherThree_runs a (a+8) (a+16) a 64 r s base hs h₀
    (ha.limb 8 (by decide)) (ha.limb 16 (by decide)) ha
  dsimp only at h
  rw [full_square] at h
  have haux : Selects (8,[16]) := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl|rfl <;> decide
  have g := Block.append (m := 10) h (fun _ hu =>
    reduce_runs dst (gf192SqExec x) (0,[]) (16,[]) (8,[16]) base hu
      (by simp only [three, save, size_write]; exact hs) hd
      (select_one _ (by decide)) (select_one _ (by decide)) haux (by
        obtain ⟨h0,h1,h2,h6,h7⟩ := read_three s r p hs
        exact ⟨h0, h2, (congrArg (· ^^^ read (three s r p) (scratch+16)) h1).trans
          (congrArg (p.w1 ^^^ ·) h2), h6, h7⟩))
  simp only [gfSquareCode, gatherThree, reduce, List.append_assoc] at g ⊢
  exact g

theorem gfScaleCode_mounted (dst a scalar : UInt16) (bits : Nat) (r : Regs) (s : ByteArray)
    (base : r 10 = stackRegionStart+4096) (hs : 4096 ≤ s.size)
    (hd : fieldBase dst) (ha : fieldBase a) (hc : operand scalar) :
    let p := gf192ScaleGF64Exec (UInt64.ofNat ((read s scalar).toNat % 2^(min bits 64))) (readField s a)
    Block (gfScaleCode dst a scalar bits) (22 + 3 * productCost bits) r s
      (writeField (three s r p) dst p) (fun v => ∀ i : SvmReg, 6 ≤ i.val → v i = r i) := by
  intro p
  have h := gatherThree_runs scalar scalar scalar a bits r s base hs hc hc hc ha
  have g := Block.append (m := 8) h (fun _ hu =>
    reduce_runs dst p (0,[]) (8,[]) (16,[]) base hu
      (by simp only [three, save, size_write]; exact hs) hd
      (select_one _ (by decide)) (select_one _ (by decide)) (select_one _ (by decide))
      (read_three s r p hs))
  simp only [gfScaleCode, gatherThree, reduce, List.append_assoc] at g ⊢
  have e : 22 + 3 * productCost bits =
      (5 + ((productCost bits+3) + ((productCost bits+3) + (productCost bits+3)))) + 8 := by omega
  rw [e]
  exact g

/-- A left-to-right in-place XOR is safe when the destination begins at or
before the source, or when it lies entirely after the source. -/
@[expose] def forwardSafe (dst src : UInt16) : Prop :=
  dst.toNat ≤ src.toNat ∨ src.toNat + 24 ≤ dst.toNat

private theorem later_limb (s : ByteArray) (x y : UInt16) (v : UInt64) (i j : UInt16)
    (hx : fieldBase x) (hy : fieldBase y) (safe : forwardSafe x y)
    (before : i.toNat + 8 ≤ j.toNat) (top : j.toNat ≤ 16) :
    read (write s (x+i) v) (y+j) = read s (y+j) := by
  apply read_other
  obtain ⟨xlo,xhi,_⟩ := hx
  obtain ⟨ylo,yhi,_⟩ := hy
  rw [UInt16.toNat_add, UInt16.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rcases safe with h|h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem limbAfter (s : ByteArray) (dst a b : UInt16) (v : UInt64)
    (ha : fieldBase a) (hb : fieldBase b) (hd : fieldBase dst)
    (sa : forwardSafe dst a) (sb : forwardSafe dst b) :
    (read (write s dst v) (a+8) ^^^ read (write s dst v) (b+8)) =
      read s (a+8) ^^^ read s (b+8) := by
  have e₁ := later_limb s dst a v 0 8 hd ha sa (by decide) (by decide)
  have e₂ := later_limb s dst b v 0 8 hd hb sb (by decide) (by decide)
  rw [UInt16.add_zero] at e₁ e₂
  rw [e₁, e₂]

private theorem limbLast (s : ByteArray) (dst a : UInt16) (u v : UInt64)
    (ha : fieldBase a) (hd : fieldBase dst) (sa : forwardSafe dst a) :
    read (write (write s dst u) (dst+8) v) (a+16) = read s (a+16) := by
  have e := later_limb s dst a u 0 16 hd ha sa (by decide) (by decide)
  rw [UInt16.add_zero] at e
  rw [later_limb _ _ _ _ _ _ hd ha sa (by decide) (by decide), e]

theorem gfAddCode_mounted (dst a b : UInt16) (r : Regs) (s : ByteArray)
    (base : r 10 = stackRegionStart+4096) (hs : 4096 ≤ s.size)
    (hd : fieldBase dst) (ha : fieldBase a) (hb : fieldBase b)
    (sa : forwardSafe dst a) (sb : forwardSafe dst b) :
    Block (gfAddCode dst a b) 12 r s
      (writeField s dst (gf192AddExec (readField s a) (readField s b)))
      (fun v => ∀ i : SvmReg, i ≠ 1 → i ≠ 2 → v i = r i) := by
  have d0 : mapped dst := by simpa only [UInt16.add_zero] using (hd.limb 0 (by decide)).1
  have a0 : mapped a := by simpa only [UInt16.add_zero] using (ha.limb 0 (by decide)).1
  have b0 : mapped b := by simpa only [UInt16.add_zero] using (hb.limb 0 (by decide)).1
  have splitAdd : gfAddCode dst a b =
      limbAdd dst a b ++ (limbAdd (dst+8) (a+8) (b+8) ++ limbAdd (dst+16) (a+16) (b+16)) := by
    simp only [gfAddCode, List.range_succ, List.range_zero, List.flatMap_cons, List.flatMap_nil,
      List.nil_append, List.cons_append, Nat.mul_zero, show UInt16.ofNat 0 = 0 by rfl, UInt16.add_zero]
    rfl
  rw [splitAdd]
  let p := gf192AddExec (readField s a) (readField s b)
  refine Block.append (m := 8) (limbAdd_runs dst a b r s base hs d0 a0 b0) ?_
  intro u hu
  have h1 := limbAdd_runs (dst+8) (a+8) (b+8) u (write s dst p.w0)
    ((hu 10 (by decide) (by decide)).trans base)
    (by rw [size_write]; exact hs) (hd.limb 8 (by decide)).1
    (ha.limb 8 (by decide)).1 (hb.limb 8 (by decide)).1
  rw [limbAfter _ _ _ _ _ ha hb hd sa sb] at h1
  refine Block.append (m := 4) h1 ?_
  intro v hv
  have keep (i : SvmReg) (h : i ≠ 1) (h' : i ≠ 2) := (hv i h h').trans (hu i h h')
  have h2 := limbAdd_runs (dst+16) (a+16) (b+16) v
    (write (write s dst p.w0) (dst+8) p.w1)
    ((keep 10 (by decide) (by decide)).trans base)
    (by rw [size_write, size_write]; exact hs) (hd.limb 16 (by decide)).1
    (ha.limb 16 (by decide)).1 (hb.limb 16 (by decide)).1
  rw [limbLast _ _ _ _ _ ha hd sa, limbLast _ _ _ _ _ hb hd sb] at h2
  intro input t pc cu good hit
  obtain ⟨z,hz,same⟩ := h2 input t pc cu good hit
  exact ⟨z,hz,fun i h h' => (same i h h').trans (keep i h h')⟩

private theorem keeps_witness :
    let s := zeroBytes 4096
    let r : Regs := fun i => UInt64.ofNat i.val
    Keeps s (save s r) ∧ forwardSafe (0-24) (0-24) :=
  ⟨keep_save _ _, .inl (Nat.le_refl _)⟩

/-- An in-place run at the upper end of the first frame. Both high coefficients
are live. The next instruction is a real exit in the same containing image. -/
private theorem in_place :
    let o : UInt16 := 0 - 24
    let p : GF192Word := ⟨0x8000000000000000, 2, 1⟩
    let r : Regs := fun _ => stackRegionStart+4096
    let s := writeField (zeroBytes 4096) o p
    let code := gfMulCode o o o
    let t := ((code ++ [SbpfInsn.exit]).map encodeInsnWord).toArray
    Selects (0,[40,8,16]) ∧ EncodedAt t 0 code ∧
      ∃ u out, runMachineSteps svmV3Machine 4677 (vaultState t 0 4678 r .empty s) =
        some (vaultState t 141 1 u .empty out) ∧
        readField out o = gf192MulExec p p ∧ Returns [.exit] u .empty out (u 0, .empty) := by
  intro o p r s code t
  have hit : EncodedAt t 0 code := by
    intro j i hj
    unfold t
    rw [Nat.zero_add, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).choose, hj]
    rfl
  have sz : 4096 ≤ (zeroBytes 4096).size := Nat.le_of_eq Array.size_replicate.symm
  have so : 4096 ≤ s.size := by unfold s; rw [writeField_size]; exact sz
  have ho := fieldBase_witness.1
  have he : readField s o = p := readField_writeField _ _ _ sz ho
  obtain ⟨u,out,hu,hval,_⟩ :=
    gfMulCode_mounted o o o r s .empty t 0 1 rfl so ho ho ho (by decide) hit
  rw [he] at hval
  exact ⟨select_four _ _ _ _ (by decide) (by decide) (by decide) (by decide), hit,
    u, out, hu, hval, returns_exit⟩
end GfKernel

end Aurora.Target.ChainPackage
end
