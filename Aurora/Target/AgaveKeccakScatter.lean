module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveKeccakSound

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Prelude Aurora.Mounts.SvmMount Aurora.Target.SbpfV3 KeccakSchedule

namespace KeccakF

abbrev Row := (Nat × Nat) × Nat
@[expose] def rows : List Row := rhoPiSchedule.zipIdx
@[expose] def col (p : Row) := p.1.1 % 5
@[expose] def slot (p : Row) := 30 + p.2

@[expose] def correction (a : KState) (x : Nat) :=
  parityOf a ((x+4)%5) ^^^ rotl64 (parityOf a ((x+1)%5)) 1 63

@[expose] def value (a : KState) (p : Row) :=
  let n := p.1.2.toUInt32
  let v := (lanes a).getD p.1.1 0 ^^^ correction a (col p)
  if n = 0 then v else rotl64 v n.toUInt64 (64-n).toUInt64

@[expose] def entry (p : Row) : List SbpfInsn :=
  [loadLane .r0 p.1.1, .xor64 .r0 .r4] ++ rotate p.1.2.toUInt32 ++ [storeLane (slot p) .r0]

@[expose] def group (x : Nat) (ps : List Row) : List SbpfInsn :=
  ps.flatMap fun p => if col p = x then entry p else []

@[expose] def prepare (x : Nat) : List SbpfInsn :=
  [loadLane .r0 (25+(x+1)%5)] ++ rotate 1 ++
  [loadLane .r4 (25+(x+4)%5), .xor64 .r4 .r0]

theorem scatter_eq (x : Nat) : scatter x = prepare x ++ group x rows := by
  rfl

private theorem schedule :
    ∀ p ∈ rows, p.1.1 < 25 ∧ p.1.2.toUInt32.toNat < 64 ∧ p.2 < 25 ∧
      rows[p.2]? = some p := by decide +kernel

private theorem entry_eq (a : KState) :
    rows.map (value a) = lanes (rhoPiS (thetaS a)) := by rfl

variable {b s : ByteArray} {r : Regs} {a : KState}

private theorem prep_exec (x : Nat) (b : ByteArray)
    (hs : s.size = 4096) (hf : r 10 = stackRegionStart + 4096)
    (hc : ∀ i, i < 5 → rd s (25+i) = parityOf a i) :
    ∃ u, Executes (prepare x) 9 9 b r s u s ∧ Saves 5 r u ∧ u 4 = correction a x := by
  have l := load_exec b s r .r0 (25+(x+1)%5) hs hf (by omega)
  obtain ⟨u,he,hsave,hkeep⟩ := rotate_executes b s
    (setRegFn r SbpfReg.r0.mounted (rd s (25+(x+1)%5))) 1 (by decide)
  have u10 : u 10 = stackRegionStart+4096 := (hkeep 10 (by decide)).trans hf
  have right := load_exec b s u .r4 (25+(x+4)%5) hs u10 (by omega)
  have hxor (q : Regs) : Executes [.xor64 .r4 .r0] 1 1 b q s
      (setRegFn q 4 (q 4 ^^^ q 0)) s :=
    Executes.alu _ _ _ _ .w64 .xor 4 (.reg 0) _ rfl rfl
  refine ⟨_,((l.append he).append right).append (hxor _), ?_, ?_⟩
  · intro j hj
    have h4 : j ≠ 4 := by intro eq; rw [eq] at hj; exact absurd hj (by decide)
    have h0 : j ≠ 0 := by intro eq; rw [eq] at hj; exact absurd hj (by decide)
    have h := hkeep j (by omega)
    simp only [setRegFn, show SbpfReg.r0.mounted = 0 by rfl, show SbpfReg.r4.mounted = 4 by rfl,
      decide_eq_true_eq, h0, h4, ↓reduceIte] at h ⊢
    exact h
  · change u 0 = rotl64 (rd s (25+(x+1)%5)) 1 63 at hsave
    change rd s (25+(x+4)%5) ^^^ u 0 = correction a x
    rw [hsave, hc _ (by omega), hc _ (by omega)]
    rfl

private theorem single_entry (p : Row) (b : ByteArray)
    (hs : s.size = 4096) (hf : r 10 = stackRegionStart+4096)
    (ha : holds s a) (hp : p ∈ rows) (hc : r 4 = correction a (col p)) :
    ∃ u, Executes (entry p) (entry p).length (entry p).length b r s u
      (wr s (slot p) (value a p)) ∧ Saves 4 r u := by
  obtain ⟨source,shift,dest,_⟩ := schedule p hp
  have l := load_exec b s r .r0 p.1.1 hs hf (by omega)
  have hxor (q : Regs) : Executes [.xor64 .r0 .r4] 1 1 b q s
      (setRegFn q 0 (q 0 ^^^ q 4)) s :=
    Executes.alu _ _ _ _ .w64 .xor 0 (.reg 4) _ rfl rfl
  let v := rd s p.1.1 ^^^ r 4
  let q := setRegFn (setRegFn r 0 (rd s p.1.1)) 0 v
  obtain ⟨u,he,hval,hkeep⟩ := rotate_executes b s q p.1.2.toUInt32 shift
  have u10 : u 10 = stackRegionStart+4096 := (hkeep 10 (by decide)).trans hf
  have store := store_exec b s u (slot p) .r0 hs u10 (by unfold slot; omega)
  have equal : u SbpfReg.r0.mounted = value a p := by
    change u 0 = _
    rw [hval]
    unfold value
    rw [← ha _ source, ← hc]
    rfl
  rw [equal] at store
  have e : Executes ([loadLane .r0 p.1.1, .xor64 .r0 .r4]) 2 2 b r s q s := l.append (hxor _)
  refine ⟨u, ?_, ?_⟩
  · simp only [entry, List.length_append, List.length_cons, List.length_nil]
    exact (e.append he).append store
  · intro j hj
    have h0 : j ≠ 0 := by intro eq; rw [eq] at hj; exact absurd hj (by decide)
    rw [hkeep j (by omega)]
    simp only [q, setRegFn, decide_eq_true_eq, h0, ↓reduceIte]

private theorem slot_unique (p q : Row) (hp : p ∈ rows) (hq : q ∈ rows) (e : slot p = slot q) :
    p = q := by
  have hi : p.2 = q.2 := Nat.add_left_cancel e
  have hp' := (schedule p hp).2.2.2
  rw [hi, (schedule q hq).2.2.2] at hp'
  exact (Option.some.inj hp').symm

private theorem group_exec (x : Nat) (b : ByteArray) (ps : List Row) (valid : ps ⊆ rows)
    (hs : s.size = 4096) (hf : r 10 = stackRegionStart+4096)
    (ha : holds s a) (hc : r 4 = correction a x) :
    ∃ u t, Executes (group x ps) (group x ps).length (group x ps).length b r s u t ∧
      Saves 4 r u ∧ t.size = 4096 ∧ Keeps 55 s t ∧
      (∀ i, i < 30 → rd t i = rd s i) ∧
      ∀ p ∈ rows, rd t (slot p) =
        if col p = x ∧ p ∈ ps then value a p else rd s (slot p) := by
  induction ps generalizing s r with
  | nil =>
    refine ⟨r,s,Executes.nil,fun _ _ => rfl,hs,fun _ _ => rfl,fun _ _ => rfl,?_⟩
    intro p _
    simp
  | cons p ps ih =>
    have hp := valid (List.mem_cons_self ..)
    have hp' : ps ⊆ rows := fun _ h => valid (List.mem_cons_of_mem _ h)
    by_cases hit : col p = x
    · obtain ⟨q,hq,hkeep⟩ := single_entry p b hs hf ha hp (hit.symm ▸ hc)
      let st := wr s (slot p) (value a p)
      have small : ∀ i, i < 30 → rd st i = rd s i :=
        fun i hi => read_other _ _ _ _ (by unfold slot; omega)
      have hst : holds st a := fun i hi => (small i (by omega)).trans (ha i hi)
      have size : st.size = 4096 := (size_wr ..).trans hs
      obtain ⟨u,t,he,hu,ht,hhigh,hlow,hval⟩ :=
        ih hp' size ((hkeep 10 (by decide)).trans hf) hst ((hkeep 4 (by decide)).trans hc)
      have grp : group x (p :: ps) = entry p ++ group x ps := by
        simp only [group, List.flatMap_cons, hit, ↓reduceIte]
      rw [grp, List.length_append]
      have bound : slot p < 55 := by
        have := (schedule p hp).2.2.1
        unfold slot
        omega
      refine ⟨u,t,hq.append he,fun j hj => (hu j hj).trans (hkeep j hj),ht,?_,?_,?_⟩
      · intro i hi
        exact (hhigh i hi).trans (read_other _ _ _ _ (by omega))
      · exact fun i hi => (hlow i hi).trans (small i hi)
      · intro v hv
        simp only [hval _ hv, List.mem_cons]
        by_cases h : v = p
        · subst v
          have same : rd st (slot p) = value a p := read_wr _ _ _ hs (by omega)
          simp only [hit, true_and, true_or, ↓reduceIte, same, ite_self]
        · have ne : slot p ≠ slot v := fun he => h (slot_unique _ _ hv hp he.symm)
          have keep : rd st (slot v) = rd s (slot v) := read_other _ _ _ _ ne
          simp only [h, false_or, keep]
    · have grp : group x (p :: ps) = group x ps := by
        simp only [group, List.flatMap_cons, hit, ↓reduceIte, List.nil_append]
      rw [grp]
      obtain ⟨u,t,he,hu,ht,hhigh,hlow,hval⟩ := ih hp' hs hf ha hc
      refine ⟨u,t,he,hu,ht,hhigh,hlow,?_⟩
      intro v hv
      simp only [hval _ hv, List.mem_cons]
      by_cases h : v = p
      · subst v; simp [hit]
      · simp [h]

private theorem columns (n : Nat) (b : ByteArray) (hs : s.size = 4096)
    (hf : r 10 = stackRegionStart+4096) (ha : holds s a)
    (hc : ∀ i, i < 5 → rd s (25+i) = parityOf a i) :
    let code := (List.range n).flatMap scatter
    ∃ u t, Executes code code.length code.length b r s u t ∧ Saves 5 r u ∧
      t.size = 4096 ∧ Keeps 55 s t ∧ (∀ i, i < 30 → rd t i = rd s i) ∧
      ∀ p ∈ rows, col p < n → rd t (slot p) = value a p := by
  induction n with
  | zero =>
    exact ⟨r,s,Executes.nil,fun _ _ => rfl,hs,fun _ _ => rfl,fun _ _ => rfl,
      fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨u,t,he,hu,ht,hupper,hlower,hval⟩ := ih
    have ht10 := (hu 10 (by decide)).trans hf
    have hta : holds t a := fun i hi => (hlower _ (by omega)).trans (ha i hi)
    have htc : ∀ i, i < 5 → rd t (25+i) = parityOf a i :=
      fun i hi => (hlower _ (by omega)).trans (hc i hi)
    obtain ⟨v,hprep,hv,h4⟩ := prep_exec n b ht ht10 htc
    have hv10 := (hv 10 (by decide)).trans ht10
    obtain ⟨w,y,hgroup,hw,hy,high,low,value'⟩ :=
      group_exec n b rows (fun _ h => h) ht hv10 hta h4
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, scatter_eq n, List.length_append]
    refine ⟨w,y,he.append (hprep.append hgroup),?_,hy,?_,?_,?_⟩
    · exact fun j hj => (hw j (by omega)).trans ((hv j hj).trans (hu j hj))
    · exact fun i hi => (high i hi).trans (hupper i hi)
    · exact fun i hi => (low i hi).trans (hlower i hi)
    · intro p hp h
      simp only [value' p hp, hp, and_true]
      split
      · rfl
      · exact hval _ hp (by omega)

theorem scatter_exec (b s : ByteArray) (r : Regs) (a : KState)
    (hs : s.size = 4096) (hf : r 10 = stackRegionStart+4096) (ha : holds s a)
    (hc : ∀ i, i < 5 → rd s (25+i) = parityOf a i) :
    ∃ u t, Executes ((List.range 5).flatMap scatter) 264 264 b r s u t ∧
      Saves 5 r u ∧ t.size = 4096 ∧ Keeps 55 s t ∧ holdsAt 30 t (rhoPiS (thetaS a)) := by
  obtain ⟨u,t,he,hu,ht,hhigh,_,hval⟩ := columns 5 b hs hf ha hc
  have length : ((List.range 5).flatMap scatter).length = 264 := by decide +kernel
  rw [length] at he
  refine ⟨u,t,he,hu,ht,hhigh,?_⟩
  intro i hi
  have h : i < rows.length := hi
  let p := rows[i]
  have hp : p ∈ rows := List.getElem_mem _
  have eq : p.2 = i := by simp [p, rows, List.getElem_zipIdx]
  have result := hval p hp (Nat.mod_lt _ (by decide))
  rw [slot, eq] at result
  rw [result, ← entry_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  rfl

end KeccakF
end Aurora.Target.ChainPackage
end
