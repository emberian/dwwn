module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Target.AgaveKeccakSound

/-! The five parity reductions write disjoint slots next to the original
state. The 25 chi updates read only the rotated state and do not disturb
their neighbours. Both proofs use the metered instruction semantics. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Prelude Aurora.Mounts.SvmMount Aurora.Target.SbpfV3

namespace KeccakF
open KeccakSchedule

private theorem xor01 (b s : ByteArray) (r : Regs) :
    Executes [.xor64 .r0 .r1] 1 1 b r s (setRegFn r 0 (r 0 ^^^ r 1)) s :=
  Executes.alu b s r _ .w64 .xor 0 (.reg 1) _ rfl rfl

private theorem preserved_set {r : Regs} {j d : SvmReg} {v : UInt64}
    (hj : 2 < j.val) (hd : d.val ≤ 2) : setRegFn r d v j = r j := by
  have ne : j ≠ d := by intro he; rw [he] at hj; exact Nat.not_lt.mpr hd hj
  simp only [setRegFn, decide_eq_true_eq, ne, ↓reduceIte]

private theorem parity_one (b s : ByteArray) (r : Regs) (a : KState) (i : Nat)
    (hs : s.size = 4096) (hf : r 10 = stackRegionStart+4096)
    (ha : holds s a) (hi : i < 5) :
    ∃ u, Executes (parity i) 10 10 b r s u (wr s (25+i) (parityOf a i)) ∧
      Saves 3 r u := by
  have p := (load_exec b s r .r0 i hs hf (by omega)).append
    (load_exec b s _ .r1 (i+5) hs (by exact hf) (by omega))
  have q := (p.append (xor01 _ _ _)).append (load_exec b s _ .r1 (i+10) hs (by exact hf) (by omega))
  have w := (q.append (xor01 _ _ _)).append (load_exec b s _ .r1 (i+15) hs (by exact hf) (by omega))
  have x := (w.append (xor01 _ _ _)).append (load_exec b s _ .r1 (i+20) hs (by exact hf) (by omega))
  have f := (x.append (xor01 _ _ _)).append (store_exec b s _ (25+i) .r0 hs (by exact hf) (by omega))
  have e : parityOf a i =
      rd s i ^^^ rd s (i+5) ^^^ rd s (i+10) ^^^ rd s (i+15) ^^^ rd s (i+20) := by
    rw [ha _ (by omega), ha _ (by omega), ha _ (by omega), ha _ (by omega), ha _ (by omega)]
    rfl
  rw [e]
  refine ⟨_, f, ?_⟩
  intro j hj
  simp only [preserved_set hj (d := 0) (by decide),
    preserved_set hj (d := SbpfReg.r0.mounted) (by decide),
    preserved_set hj (d := SbpfReg.r1.mounted) (by decide)]

private def chiResult (a : KState) (i : Nat) : UInt64 :=
  let w := (lanes a).getD
  let row := 5 * (i / 5)
  w i 0 ^^^ (~~~(w (row+(i+1)%5) 0) &&& w (row+(i+2)%5) 0)

private theorem chiResult_eq (a : KState) (i : Nat) (hi : i < 25) :
    (lanes (chiS a)).getD i 0 = chiResult a i := by
  have e : (List.range 25).map (chiResult a) = lanes (chiS a) := rfl
  rw [← e, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

private theorem chi_one (b s : ByteArray) (r : Regs) (a : KState) (i : Nat)
    (hs : s.size = 4096) (hf : r 10 = stackRegionStart+4096)
    (hm : r 4 = -1) (ha : holdsAt 30 s a) (hi : i < 25) :
    ∃ u, Executes (chi i) 7 7 b r s u
      (wr s i ((lanes (chiS a)).getD i 0)) ∧ Saves 3 r u := by
  have neg (q : Regs) : Executes [.xor64 .r1 .r4] 1 1 b q s
      (setRegFn q 1 (q 1 ^^^ q 4)) s := Executes.alu b s q _ .w64 .xor 1 (.reg 4) _ rfl rfl
  have band (q : Regs) : Executes [.and64 .r1 .r2] 1 1 b q s
      (setRegFn q 1 (q 1 &&& q 2)) s := Executes.alu b s q _ .w64 .and 1 (.reg 2) _ rfl rfl
  let y := 5 * (i / 5)
  let i₁ := (i+1)%5
  let i₂ := (i+2)%5
  have h₁ : y + i₁ < 25 := by unfold y i₁; omega
  have h₂ : y + i₂ < 25 := by unfold y i₂; omega
  have p := (load_exec b s r .r1 (30+y+i₁) hs hf (by omega)).append
    (load_exec b s _ .r2 (30+y+i₂) hs (by exact hf) (by omega))
  have q := (p.append (neg _)).append (band _)
  have x := (q.append (load_exec b s _ .r0 (30+i) hs (by exact hf) (by omega))).append (xor01 _ _ _)
  have f := x.append (store_exec b s _ i .r0 hs (by exact hf) (by omega))
  have e : (lanes (chiS a)).getD i 0 = rd s (30+i) ^^^
      ((rd s (30+y+i₁) ^^^ r 4) &&& rd s (30+y+i₂)) := by
    rw [chiResult_eq a i hi, Nat.add_assoc 30 y i₁, Nat.add_assoc 30 y i₂, ha i hi,
      ha _ h₁, ha _ h₂, hm, UInt64.xor_neg_one]
    rfl
  rw [e]
  refine ⟨_, f, ?_⟩
  intro j hj
  simp only [preserved_set hj (d := 0) (by decide),
    preserved_set hj (d := 1) (by decide), preserved_set hj (d := SbpfReg.r0.mounted) (by decide),
    preserved_set hj (d := SbpfReg.r1.mounted) (by decide),
    preserved_set hj (d := SbpfReg.r2.mounted) (by decide)]

/-- Fold a disjoint range of writes. Each instruction fragment reads
only regions captured by the invariant, which must hold after any
preceding writes. All unwritten words keep their original values. -/
theorem write_range_saves (lo : Nat) (b s : ByteArray) (r : Regs)
    (code : Nat → List SbpfInsn) (value : Nat → UInt64) (start len cost : Nat)
    (fit : start + len ≤ 512) (hs : s.size = 4096)
    (step : ∀ i, i < len → ∀ x : ByteArray, x.size = 4096 →
      (∀ j, j < start ∨ start + len ≤ j → rd x j = rd s j) →
      ∀ q, Saves lo r q → ∃ u, Executes (code i) cost cost b q x u (wr x (start+i) (value i)) ∧
        Saves lo q u) :
    ∃ u t, Executes ((List.range len).flatMap code) (cost*len) (cost*len) b r s u t ∧
      Saves lo r u ∧ t.size = 4096 ∧
      (∀ j, j < start ∨ start + len ≤ j → rd t j = rd s j) ∧
      (∀ i, i < len → rd t (start+i) = value i) := by
  suffices ∀ n, n ≤ len → ∃ u t, Executes ((List.range n).flatMap code) (cost*n) (cost*n) b r s u t ∧
      Saves lo r u ∧ t.size = 4096 ∧
      (∀ j, j < start ∨ start + len ≤ j → rd t j = rd s j) ∧
      (∀ i, i < n → rd t (start+i) = value i) from this len (Nat.le_refl _)
  intro n hn
  induction n with
  | zero =>
    exact ⟨r, s, Executes.nil, fun _ _ => rfl, hs, fun _ _ => rfl,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨q,x,hq,saved,sx,unchanged,written⟩ := ih (by omega)
    obtain ⟨u,hu,save⟩ := step n hn x sx unchanged q saved
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Nat.mul_succ]
    refine ⟨u, _, hq.append hu, fun j hj => (save j hj).trans (saved j hj),
      (size_wr ..).trans sx, ?_, ?_⟩
    · intro j hj
      rw [read_other _ _ _ _ (by omega), unchanged j hj]
    · intro i hi
      by_cases e : i = n
      · subst i
        exact read_wr _ _ _ sx (by omega)
      · rw [read_other _ _ _ _ (by omega), written i (by omega)]

/-- Permutation round fragments use r0 through r2 as scratch registers. -/
theorem write_range (b s : ByteArray) (r : Regs)
    (code : Nat → List SbpfInsn) (value : Nat → UInt64) (start len cost : Nat)
    (fit : start + len ≤ 512) (hs : s.size = 4096)
    (step : ∀ i, i < len → ∀ x : ByteArray, x.size = 4096 →
      (∀ j, j < start ∨ start + len ≤ j → rd x j = rd s j) →
      ∀ q, Saves 3 r q → ∃ u, Executes (code i) cost cost b q x u (wr x (start+i) (value i)) ∧
        Saves 3 q u) :
    ∃ u t, Executes ((List.range len).flatMap code) (cost*len) (cost*len) b r s u t ∧
      Saves 3 r u ∧ t.size = 4096 ∧
      (∀ j, j < start ∨ start + len ≤ j → rd t j = rd s j) ∧
      (∀ i, i < len → rd t (start+i) = value i) :=
  write_range_saves 3 b s r code value start len cost fit hs step

theorem parity_exec (b s : ByteArray) (r : Regs) (a : KState)
    (hs : s.size = 4096) (hf : r 10 = stackRegionStart+4096) (ha : holds s a) :
    ∃ u t, Executes ((List.range 5).flatMap parity) 50 50 b r s u t ∧
      Saves 5 r u ∧ t.size = 4096 ∧ Keeps 30 s t ∧ holds t a ∧
      (∀ i, i < 5 → rd t (25+i) = parityOf a i) := by
  have step := write_range b s r parity (parityOf a) 25 5 10 (by decide) hs
  have all := step fun i hi x sx unchanged q saved =>
    parity_one b x q a i sx ((saved 10 (by decide)).trans hf)
      (fun j hj => (unchanged j (.inl hj)).trans (ha j hj)) hi
  obtain ⟨u,t,exec,save,size,kept,written⟩ := all
  exact ⟨u,t,exec,fun j hj => save j (by omega),size,fun j hj => kept j (.inr hj),
    fun j hj => (kept j (.inl hj)).trans (ha j hj),written⟩

theorem chi_exec (b s : ByteArray) (r : Regs) (a : KState)
    (hs : s.size = 4096) (hf : r 10 = stackRegionStart+4096) (ha : holdsAt 30 s a) :
    ∃ u t, Executes ([.mov64Imm .r4 0xffffffff] ++ (List.range 25).flatMap chi) 176 176 b r s u t ∧
      Saves 5 r u ∧ t.size = 4096 ∧ Keeps 25 s t ∧ holds t (chiS a) := by
  let v := setRegFn r 4 (-1)
  have init : Executes [.mov64Imm .r4 0xffffffff] 1 1 b r s v s :=
    Executes.alu _ _ _ _ .w64 .mov 4 (.imm 0xffffffff) (-1) rfl rfl
  have step := write_range b s v chi (fun i => (lanes (chiS a)).getD i 0) 0 25 7 (by decide) hs
  have all := step fun i hi x sx unchanged q saved => by
    rw [Nat.zero_add]
    exact chi_one b x q a i sx ((saved 10 (by decide)).trans hf) (saved 4 (by decide))
      (fun j hj => (unchanged (30+j) (.inr (by omega))).trans (ha j hj)) hi
  obtain ⟨u,t,exec,save,size,kept,written⟩ := all
  refine ⟨u,t,init.append exec,?_,size,fun j hj => kept j (.inr hj),?_⟩
  · intro j hj
    have ne : j ≠ 4 := by intro h; rw [h] at hj; exact absurd hj (by decide)
    rw [save j (by omega)]
    simp only [v, setRegFn, decide_eq_true_eq, ne, ↓reduceIte]
  · intro i hi
    simpa only [Nat.zero_add] using written i hi

/-- Read a physical 5×5 block in lane order, including when it occupies
the temporary B slots instead of the primary state. -/
@[expose] def readState (s : ByteArray) (offset : Nat) : KState :=
  let atWord := fun i => rd s (offset+i)
  ⟨atWord 0, atWord 1, atWord 2, atWord 3, atWord 4,
   atWord 5, atWord 6, atWord 7, atWord 8, atWord 9,
   atWord 10, atWord 11, atWord 12, atWord 13, atWord 14,
   atWord 15, atWord 16, atWord 17, atWord 18, atWord 19,
   atWord 20, atWord 21, atWord 22, atWord 23, atWord 24⟩

theorem readState_holds (s : ByteArray) (offset : Nat) :
    holdsAt offset s (readState s offset) := by
  have e : lanes (readState s offset) = (List.range 25).map (fun i => rd s (offset+i)) := rfl
  intro i hi
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- Only the third temporary lane has its high bit set. The concrete chi
computation must propagate it to the first output word. -/
theorem chi_frame_witness :
    let b := ByteArray.empty
    let r : Regs := fun _ => stackRegionStart+4096
    let s := wr (wr (wr (zeroBytes 4096) 30 0) 31 0) 32 0x8000000000000000
    let a := readState s 30
    holdsAt 30 s a ∧
    ∃ u t, Executes ([.mov64Imm .r4 0xffffffff] ++ (List.range 25).flatMap chi) 176 176 b r s u t ∧
      Saves 5 r u ∧ t.size = 4096 ∧ Keeps 25 s t ∧ holds t (chiS a) ∧ rd t 0 = 0x8000000000000000 := by
  intro b r s a
  have h := readState_holds s 30
  have hs : (zeroBytes 4096).size = 4096 := Array.size_replicate
  have hw : s.size = 4096 := by simp only [s, size_wr, hs]
  obtain ⟨u,t,he,save,size,kept,hout⟩ := chi_exec b s r a hw rfl h
  refine ⟨h,u,t,he,save,size,kept,hout,?_⟩
  have v₀ : a.a00 = 0 := by
    change rd s 30 = _
    unfold s
    rw [read_other _ 32 30 _ (by decide), read_other _ 31 30 _ (by decide),
      read_wr _ _ _ hs (by decide)]
  have v₁ : a.a01 = 0 := by
    change rd s 31 = _
    unfold s
    rw [read_other _ 32 31 _ (by decide), read_wr _ _ _ ((size_wr ..).trans hs) (by decide)]
  have v₂ : a.a02 = 0x8000000000000000 :=
    read_wr _ 32 _ (by simp only [size_wr, hs]) (by decide)
  rw [hout 0 (by decide)]
  change a.a00 ^^^ (~~~a.a01 &&& a.a02) = _
  rw [v₀,v₁,v₂]
  rfl

end KeccakF
end Aurora.Target.ChainPackage
end
