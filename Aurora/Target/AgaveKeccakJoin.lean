module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveAprofHash
public import Aurora.Target.AgaveKeccakLoop

/-! The same six-word compression emitted for the Steiner schedule and
the WHIR384 verifier. The final six stores may alias either input because
both sources are copied into the sponge before the permutation. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage.Aprof
open Aurora.Prelude Aurora.Mounts.SvmMount Aurora.Target.SbpfV3 KeccakF

@[expose] def digestAt (s : ByteArray) (i : Nat) (d : Digest384) : Prop :=
  ∀ j, j < 6 → rd s (i+j) = [d.w0,d.w1,d.w2,d.w3,d.w4,d.w5].getD j 0

theorem stack_add (i j : Nat) : keccakFStack i + UInt16.ofNat (8*j) = keccakFStack (i+j) := by
  rw [keccakFStack, keccakFStack, Nat.mul_add, ← Nat.add_assoc, UInt16.ofNat_add (61440 + 8*i) (8*j)]

theorem saveWords_exec (b s : ByteArray) (r : Regs) (dst src n : Nat)
    (hs : s.size = 4096) (hf : r 10 = stackRegionStart+4096)
    (hd : dst+n ≤ 512) (hr : src+n ≤ 512) (disjoint : dst+n ≤ src ∨ src+n ≤ dst) :
    ∃ u t, Executes (saveWords (keccakFStack dst) (keccakFStack src) n) (2*n) (2*n) b r s u t ∧
      Saves 3 r u ∧ t.size = 4096 ∧
      (∀ j, j < dst ∨ dst + n ≤ j → rd t j = rd s j) ∧
      ∀ i, i < n → rd t (dst+i) = rd s (src+i) := by
  unfold saveWords
  apply write_range b s r _ (fun i => rd s (src+i)) dst n 2 hd hs
  intro i hi x hx keep q saved
  have h10 := (saved 10 (by decide)).trans hf
  have first := load_exec b x q .r1 (src+i) hx h10 (by omega)
  have second := first.append (store_exec _ _ _ (dst+i) .r1 hx (by exact h10) (by omega))
  rw [← keep (src+i) (by omega)]
  simp only [stack_add]
  refine ⟨_,second,?_⟩
  intro j hj
  have ne : j ≠ SbpfReg.r1.mounted := by intro h; rw [h] at hj; exact absurd hj (by decide)
  simp only [setRegFn, decide_eq_true_eq, ne, ↓reduceIte]

private theorem clear_exec (b s : ByteArray) (r : Regs) (n : Nat)
    (hs : s.size = 4096) (hf : r 10 = stackRegionStart+4096) (hz : r 1 = 0) (hn : n ≤ 12) :
    ∃ t, Executes ((List.range n).map fun i => storeLane (13+i) .r1) n n b r s r t ∧
      t.size = 4096 ∧ (∀ i, i < 13 ∨ 13+n ≤ i → rd t i = rd s i) ∧
      (∀ i, i < n → rd t (13+i) = 0) := by
  have step := write_range_saves 0 b s r (fun i => [storeLane (13+i) .r1])
    (fun _ => 0) 13 n 1 (by omega) hs
  have h := step fun i hi x hx _ q saved => by
    have heq : q = r := funext fun j => saved j (Nat.zero_le _)
    subst q
    have h := store_exec b x r (13+i) .r1 hx hf (by omega)
    rw [show SbpfReg.r1.mounted = 1 by rfl,hz] at h
    exact ⟨r,h,fun _ _ => rfl⟩
  obtain ⟨u,t,run,keep,sz,frame,clear⟩ := h
  have hr : u = r := funext fun j => keep j (Nat.zero_le _)
  subst u
  rw [Nat.one_mul] at run
  rw [List.map_eq_flatMap]
  exact ⟨t,run,sz,frame,clear⟩

private def padding : List SbpfInsn :=
  emitLoadImm64 .r1 .r2 0x8000000000000001 ++
    [storeLane 12 .r1, .mov32Imm .r1 0] ++
    ((List.range 12).map fun i => storeLane (13+i) .r1)

private theorem pad_exec (b s : ByteArray) (r : Regs) (hs : s.size = 4096)
    (hf : r 10 = stackRegionStart+4096) :
    ∃ u t, Executes padding 19 19 b r s u t ∧ Saves 3 r u ∧ t.size = 4096 ∧
      (∀ i, i < 12 ∨ 25 ≤ i → rd t i = rd s i) ∧
      rd t 12 = 0x8000000000000001 ∧ (∀ i, i < 12 → rd t (13+i) = 0) := by
  obtain ⟨v,hv,val,hp⟩ := Executes.imm64 b s r .r1 .r2 0x8000000000000001 (by decide)
  have sv : Saves 3 r v := by
    intro j hj
    exact hp j (by intro h; rw [h] at hj; exact absurd hj (by decide))
      (by intro h; rw [h] at hj; exact absurd hj (by decide))
  have h10 := (sv 10 (by decide)).trans hf
  have st := store_exec b s v 12 .r1 hs h10 (by decide)
  rw [val] at st
  have pre := (hv.append st).append (Executes.mov32 _ _ _ .r1 0)
  obtain ⟨t,clear,ht,keep,zeros⟩ :=
    clear_exec b (wr s 12 0x8000000000000001) (setRegFn v 1 0) 12
      ((size_wr ..).trans hs) h10 rfl (by decide)
  refine ⟨_,t,pre.append clear,?_,ht,?_,?_,zeros⟩
  · intro j hj
    have n1 : j ≠ 1 := by intro h; rw [h] at hj; exact absurd hj (by decide)
    change setRegFn v 1 0 j = _
    simp only [setRegFn,decide_eq_true_eq,n1,↓reduceIte,sv j hj]
  · intro i h
    rw [keep _ (by omega), read_other _ _ _ _ (by omega)]
  · rw [keep 12 (by decide), read_wr _ _ _ hs (by decide)]

private def padInput (l r : Digest384) : KState :=
  { zeroKState with
    a00 := l.w0, a01 := l.w1, a02 := l.w2, a03 := l.w3, a04 := l.w4, a05 := l.w5
    a06 := r.w0, a07 := r.w1, a08 := r.w2, a09 := r.w3, a10 := r.w4, a11 := r.w5
    a12 := 0x8000000000000001 }

private def firstSix (a : KState) : Digest384 :=
  ⟨a.a00,a.a01,a.a02,a.a03,a.a04,a.a05⟩

private theorem padded (s : ByteArray) (l h : Digest384) (hl : digestAt s 0 l)
    (hr : digestAt s 6 h) (tag : rd s 12 = 0x8000000000000001)
    (rest : ∀ i, i < 12 → rd s (13+i) = 0) :
    holds s (padInput l h) := by
  have lane : KeccakSchedule.lanes (padInput l h) =
      [l.w0,l.w1,l.w2,l.w3,l.w4,l.w5] ++
      ([h.w0,h.w1,h.w2,h.w3,h.w4,h.w5] ++
       (0x8000000000000001 :: List.replicate 12 0)) := rfl
  intro i hi
  rw [lane, List.getD_eq_getElem?_getD]
  by_cases e : i < 6
  · rw [List.getElem?_append_left e, ← List.getD_eq_getElem?_getD]
    simpa only [Nat.zero_add] using hl i e
  rw [List.getElem?_append_right (by exact Nat.le_of_not_lt e)]
  simp only [List.length_cons,List.length_nil]
  by_cases f : i-6 < 6
  · rw [List.getElem?_append_left f, ← List.getD_eq_getElem?_getD]
    have z := hr (i-6) f
    rw [show 6 + (i-6) = i by omega] at z
    exact z
  rw [List.getElem?_append_right (by exact Nat.le_of_not_lt f)]
  simp only [List.length_cons,List.length_nil]
  by_cases g : i = 12
  · subst i; exact tag
  have z := rest (i-13) (by omega)
  rw [show 13 + (i-13) = i by omega] at z
  rw [z,show i-6-6 = (i-13)+1 by omega,List.getElem?_cons_succ,List.getElem?_replicate]
  simp [show i-13 < 12 by omega]

private theorem output (s : ByteArray) (a : KState) (ha : holds s a) :
    digestAt s 0 (firstSix a) := by
  intro i hi
  rw [Nat.zero_add, ha i (by omega)]
  have h : [a.a00,a.a01,a.a02,a.a03,a.a04,a.a05] =
      (KeccakSchedule.lanes a).take 6 := rfl
  change _ = [a.a00,a.a01,a.a02,a.a03,a.a04,a.a05].getD i 0
  rw [h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]

private theorem join_eq (d l r : UInt16) :
    join384 d l r = saveWords (keccakFStack 0) l 6 ++ saveWords (keccakFStack 6) r 6 ++
      padding ++ keccakFCode ++ saveWords d (keccakFStack 0) 6 := by
  simp only [join384, padding, storeLane, List.append_assoc]

/-- The destination can be either child. Both copies precede permutation,
and every aligned word outside the scratch and output ranges is preserved. -/
theorem join384_exec (b s : ByteArray) (r : Regs) (dst left right : Nat) (l h : Digest384)
    (hs : s.size = 4096) (hf : r 10 = stackRegionStart + 4096)
    (hd : 79 ≤ dst ∧ dst+6 ≤ 512) (hl : 79 ≤ left ∧ left+6 ≤ 512)
    (hr : 79 ≤ right ∧ right+6 ≤ 512) (ha : digestAt s left l) (hb : digestAt s right h) :
    ∃ u t, Executes (join384 (keccakFStack dst) (keccakFStack left) (keccakFStack right))
      12072 12072 b r s u t ∧ Saves 6 r u ∧ t.size = 4096 ∧
      (∀ i, 79 ≤ i → i < dst ∨ dst+6 ≤ i → rd t i = rd s i) ∧
      digestAt t dst (defaultCompress384 l h) := by
  obtain ⟨r₁,s₁,first,rs₁,hs₁,mem₁,ls⟩ :=
    saveWords_exec b s r 0 left 6 hs hf (by decide) hl.2 (by omega)
  have hf₁ := (rs₁ 10 (by decide)).trans hf
  obtain ⟨r₂,s₂,second,rs₂,hs₂,mem₂,rs⟩ :=
    saveWords_exec b s₁ r₁ 6 right 6 hs₁ hf₁ (by decide) hr.2 (by omega)
  have hf₂ := (rs₂ 10 (by decide)).trans hf₁
  obtain ⟨r₃,s₃,pad,rs₃,hs₃,mem₃,tag,rest⟩ := pad_exec b s₂ r₂ hs₂ hf₂
  have hf₃ := (rs₃ 10 (by decide)).trans hf₂
  have input : holds s₃ (padInput l h) := by
    refine padded s₃ l h ?_ ?_ tag rest
    · intro j hj
      rw [mem₃ _ (by omega), mem₂ _ (by omega),ls j hj,ha j hj]
    · intro j hj
      rw [mem₃ _ (by omega),rs j hj,mem₁ _ (by omega),hb j hj]
  obtain ⟨r₄,s₄,perm,rs₄,hs₄,mem₄,ans,_⟩ := keccakFCode_exec b s₃ r₃ _ hs₃ hf₃ input
  have hf₄ := (rs₄ 10 (by decide)).trans hf₃
  obtain ⟨u,t,copy,saved,size,mem,done⟩ :=
    saveWords_exec b s₄ r₄ dst 0 6 hs₄ hf₄ hd.2 (by decide) (by omega)
  have result : digestAt s₄ 0 (defaultCompress384 l h) := output _ _ ans
  rw [layout.2.2.2] at perm
  rw [join_eq]
  refine ⟨u,t,(((first.append second).append pad).append perm).append copy,?_,size,?_,?_⟩
  · intro j hj
    have h3 : 3 ≤ j.val := by omega
    exact (saved _ h3).trans ((rs₄ _ hj).trans
      ((rs₃ _ h3).trans ((rs₂ _ h3).trans (rs₁ _ h3))))
  · intro i hi ho
    rw [mem i ho,mem₄ i hi,mem₃ i (by omega),mem₂ i (by omega),mem₁ i (by omega)]
  · exact fun j hj => (done j hj).trans (result j hj)

@[expose] def readSix (s : ByteArray) (i : Nat) : Digest384 :=
  ⟨rd s (i+0), rd s (i+1), rd s (i+2), rd s (i+3), rd s (i+4), rd s (i+5)⟩

theorem readSix_holds (s : ByteArray) (i : Nat) : digestAt s i (readSix s i) := by
  have e : [(readSix s i).w0, (readSix s i).w1, (readSix s i).w2,
    (readSix s i).w3, (readSix s i).w4, (readSix s i).w5] =
      (List.range 6).map (fun j => rd s (i+j)) := rfl
  intro j hj
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

/-- The overlapping placement used by the Steiner reduction consumes
both digests of the frontier, even at the first allowed output slot. -/
theorem join384_alias :
    let b := ByteArray.empty
    let s := wr (zeroBytes 4096) 90 0x8000000000000001
    let r : Regs := fun _ => stackRegionStart + 4096
    digestAt s 79 (readSix s 79) ∧ digestAt s 85 (readSix s 85) ∧
    ∃ u t, Executes (join384 (keccakFStack 79) (keccakFStack 79) (keccakFStack 85))
      12072 12072 b r s u t ∧
      digestAt t 79 (defaultCompress384 (readSix s 79) (readSix s 85)) := by
  intro b s r
  have hs : s.size = 4096 := (size_wr ..).trans Array.size_replicate
  obtain ⟨u,t,he,_,_,_,hd⟩ := join384_exec b s r 79 79 85 _ _ hs rfl
    (by decide) (by decide) (by decide) (readSix_holds _ _) (readSix_holds _ _)
  exact ⟨readSix_holds _ _, readSix_holds _ _, u, t, he, hd⟩

end Aurora.Target.ChainPackage.Aprof
end
