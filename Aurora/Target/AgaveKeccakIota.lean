module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveKeccakSound

/-! Installation and use of the 24 Keccak round constants in the sBPF
stack frame. The table starts at byte 440, immediately after B[24]. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage.KeccakF
open Aurora.Prelude Aurora.Target.SbpfV3 Aurora.Mounts.SvmMount KeccakSchedule


private def installConstant (p : UInt64 × Nat) : List SbpfInsn :=
  let (c,i) := p
  [.mov32Imm .r0 c.toUInt32] ++
    (if c >>> 63 == 0 then [] else [.xor64 .r0 .r3]) ++
    [storeLane (55+i) .r0]

private def reconstructed (c : UInt64) : UInt64 :=
  if c >>> 63 == 0 then c.toUInt32.toUInt64 else c.toUInt32.toUInt64 ^^^ 0x8000000000000000

private theorem oneConstant (b s : ByteArray) (r : Regs) (c : UInt64) (i : Nat)
    (hs : s.size = 4096) (hf : r 10 = stackRegionStart+4096)
    (hi : i < 24) (h3 : r 3 = 0x8000000000000000) (hc : reconstructed c = c) :
    let code := installConstant (c,i)
    ∃ u, Executes code code.length code.length b r s u (wr s (55+i) c) ∧
      Saves 1 r u := by
  have h := Executes.mov32 b s r .r0 c.toUInt32
  intro code
  have e (q : Regs) (v : UInt64) (j : SvmReg) (hj : 1 ≤ j.val) :
      setRegFn q 0 v j = q j := by
    have ne : j ≠ 0 := by intro h; rw [h] at hj; exact absurd hj (by decide)
    simp only [setRegFn, decide_eq_true_eq, ne, ↓reduceIte]
  unfold code installConstant
  unfold reconstructed at hc
  split at hc <;> rename_i test
  · simp only [test, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
    let p := setRegFn r 0 c.toUInt32.toUInt64
    have st := store_exec b s p (55+i) .r0 hs hf (by omega)
    rw [show p SbpfReg.r0.mounted = c from hc] at st
    exact ⟨p, h.append st, e r _⟩
  · simp only [test, List.cons_append, List.nil_append]
    let p := setRegFn r 0 c.toUInt32.toUInt64
    let q := setRegFn p 0 (p 0 ^^^ p 3)
    have xor : Executes [.xor64 .r0 .r3] 1 1 b p s q s :=
      Executes.alu _ _ _ _ .w64 .xor 0 (.reg 3) _ rfl rfl
    have st := store_exec b s q (55+i) .r0 hs hf (by omega)
    have val : q SbpfReg.r0.mounted = c := by
      change c.toUInt32.toUInt64 ^^^ r 3 = c
      rw [h3, hc]
    rw [val] at st
    exact ⟨q, (h.append xor).append st, fun j hj => (e p _ j hj).trans (e r _ j hj)⟩

/-- Execute the variable-size constant loads independently of the surrounding
program. Each row touches exactly one word, and later rows preserve it. -/
private theorem installRows (b s : ByteArray) (r : Regs) (cs : List UInt64) (i : Nat)
    (hs : s.size = 4096) (hf : r 10 = stackRegionStart+4096)
    (fit : i + cs.length ≤ 24) (h3 : r 3 = 0x8000000000000000)
    (shape : ∀ c ∈ cs, reconstructed c = c) :
    let code := (cs.zipIdx i).flatMap installConstant
    ∃ u t, Executes code code.length code.length b r s u t ∧
      Saves 1 r u ∧ t.size = 4096 ∧
      (∀ j, j < 55+i ∨ 55+i+cs.length ≤ j → rd t j = rd s j) ∧
      (∀ j, j < cs.length → rd t (55+i+j) = cs.getD j 0) := by
  induction cs generalizing s r i with
  | nil =>
    refine ⟨r, s, Executes.nil, fun _ _ => rfl, hs, fun _ _ => rfl, ?_⟩
    exact fun j hj => (Nat.not_lt_zero j hj).elim
  | cons c cs ih =>
    rw [List.length_cons] at fit
    obtain ⟨u, run, saved⟩ := oneConstant b s r c i hs hf (by omega) h3 (shape c (.head _))
    obtain ⟨v, t, run', saved', ht, same, stored⟩ :=
      ih (wr s (55+i) c) u (i+1) (by rw [size_wr, hs]) ((saved 10 (by decide)).trans hf)
        (by omega) ((saved 3 (by decide)).trans h3) (fun x hx => shape x (.tail _ hx))
    simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.length_cons]
    refine ⟨v,t,run.append run',fun j hj => (saved' j hj).trans (saved j hj),ht,?_,?_⟩
    · intro j hj
      rw [same j (by omega), read_other _ _ _ _ (by omega)]
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero, same _ (by omega), read_wr _ _ _ hs (by omega)]
        rfl
      | succ j =>
        rw [show 55+i+(j+1) = 55+(i+1)+j by omega, stored _ (by omega)]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]

private theorem schedule_ok : ∀ c ∈ roundConstants, reconstructed c = c := by
  have clean : roundConstants.all (fun c => reconstructed c == c) = true := by decide +kernel
  exact fun c hc => eq_of_beq (List.all_eq_true.mp clean c hc)

private theorem setup_eq : setup =
    [.mov32Imm .r3 1, .mov32Imm .r2 63, .lsh64 .r3 .r2] ++
      roundConstants.zipIdx.flatMap installConstant := by
  unfold setup
  apply congrArg (List.append _)
  apply congrArg (fun f => roundConstants.zipIdx.flatMap f)
  funext p
  cases p
  rfl

private theorem rows_size : (roundConstants.zipIdx.flatMap installConstant).length = 61 := by
  have h := layout.1
  rw [setup_eq, List.length_append] at h
  simp only [List.length_cons,List.length_nil] at h
  omega

theorem setup_exec (b s : ByteArray) (r : Regs) (a : KState)
    (hs : s.size = 4096) (hf : r 10 = stackRegionStart+4096) (ha : holds s a) :
    ∃ u t, Executes setup 64 64 b r s u t ∧ Saves 6 r u ∧ t.size = 4096 ∧
      Keeps 79 s t ∧ holds t a ∧ table t := by
  let pre := (Executes.mov32 b s r .r3 1).append (Executes.mov32 _ _ _ .r2 63)
  have shift (q : Regs) : Executes [.lsh64 .r3 .r2] 1 1 b q s
      (setRegFn q 3 (q 3 <<< (q 2 % 64))) s :=
    Executes.alu _ _ _ _ .w64 .lsh 3 (.reg 2) _ rfl rfl
  let p₀ := setRegFn (setRegFn r 3 1) 2 63
  let p := setRegFn p₀ 3 (p₀ 3 <<< (p₀ 2 % 64))
  have hpre : Executes [.mov32Imm .r3 1, .mov32Imm .r2 63, .lsh64 .r3 .r2] 3 3 b r s p s :=
    pre.append (shift _)
  have top : p 3 = 0x8000000000000000 := by
    change (1 : UInt64) <<< (63 % 64) = _
    decide
  have len : roundConstants.length = 24 := rfl
  obtain ⟨u,t,run,saved,ht,same,stored⟩ :=
    installRows b s p roundConstants 0 hs hf (by omega) top schedule_ok
  refine ⟨u,t,?_,?_,ht,?_,?_,?_⟩
  · rw [rows_size] at run
    rw [setup_eq]
    exact hpre.append run
  · intro j hj
    rw [saved _ (by omega)]
    have ne₂ : j ≠ 2 := by intro e; rw [e] at hj; exact absurd hj (by decide)
    have ne₃ : j ≠ 3 := by intro e; rw [e] at hj; exact absurd hj (by decide)
    simp only [p, p₀, setRegFn, decide_eq_true_eq, ne₂, ne₃, ↓reduceIte]
  · exact fun i hi => same i (.inr hi)
  · intro i hi
    rw [same i (by omega), ha i hi]
  · intro i hi
    exact stored i (len.symm ▸ hi)

/-- Add the round's byte cursor before applying the signed displacement
from the load. The destination ranges over stack words 55 through 78. -/
private theorem round_load (b s : ByteArray) (r : Regs) (i : Nat)
    (hs : s.size = 4096) (hi : i < 24)
    (hr : r 1 = stackRegionStart + 4096 + UInt64.ofNat (8*i)) :
    Executes [.ldxdw .r1 .r1 (keccakFStack 55)] 1 1 b r s
      (setRegFn r 1 (rd s (55+i))) s := by
  have addr : ∀ k : Fin 24,
      stackRegionStart + 4096 + UInt64.ofNat (8*k.val) + sx16 (keccakFStack 55) =
      stackRegionStart + 4096 + sx16 (keccakFStack (55+k.val)) := by decide +kernel
  have ho : (keccakFStack (55+i)).toNat = 61440 + 8*(55+i) := by
    rw [keccakFStack, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have tr := vault_stack_translate b s (keccakFStack (55+i)) false (by omega) (by omega) (by omega)
  rw [show (keccakFStack (55+i)).toNat - 61440 = 8*(55+i) by omega] at tr
  refine Executes.load _ _ _ .r1 .r1 _ ⟨.stack,8*(55+i)⟩ ?_
  change (vaultMem b s).translate {} (r 1 + sx16 (keccakFStack 55)) 8 false = _
  rw [hr]
  exact (addr ⟨i,hi⟩).symm ▸ tr

theorem iota_exec (b s : ByteArray) (r : Regs) (a : KState) (i : Nat)
    (hs : s.size = 4096) (hf : r 10 = stackRegionStart+4096)
    (ha : holds s a) (ht : table s) (hi : i < 24) (hr : r 5 = UInt64.ofNat (8*i)) :
    ∃ u t, Executes iotaCode 7 7 b r s u t ∧ Saves 6 r u ∧
      t.size = 4096 ∧ Keeps 1 s t ∧ u 5 = UInt64.ofNat (8*(i+1)) ∧
      holds t (iotaS a (roundConstants.getD i 0)) := by
  have add (q : Regs) : Executes [.add64 .r1 .r5] 1 1 b q s (setRegFn q 1 (q 1 + q 5)) s :=
    Executes.alu _ _ _ _ .w64 .add 1 (.reg 5) _ rfl rfl
  have xor (q : Regs) : Executes [.xor64 .r0 .r1] 1 1 b q s (setRegFn q 0 (q 0 ^^^ q 1)) s :=
    Executes.alu _ _ _ _ .w64 .xor 0 (.reg 1) _ rfl rfl
  have p := (Executes.mov b s r .r1 .r10).append (add _)
  have q := p.append (round_load b s _ i hs hi (by change r 10 + r 5 = _; rw [hf,hr]))
  have z := (q.append (load_exec b s _ .r0 0 hs hf (by decide))).append (xor _)
  have w := z.append (store_exec b s _ 0 .r0 hs hf (by decide))
  refine ⟨_, _, w.append (Executes.addImm _ _ _ .r5 8), ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have ne₀ : j ≠ 0 := by intro e; rw [e] at hj; exact absurd hj (by decide)
    have ne₁ : j ≠ 1 := by intro e; rw [e] at hj; exact absurd hj (by decide)
    have ne₅ : j ≠ 5 := by intro e; rw [e] at hj; exact absurd hj (by decide)
    simp only [setRegFn, show SbpfReg.r0.mounted = 0 by rfl, show SbpfReg.r1.mounted = 1 by rfl,
      show SbpfReg.r5.mounted = 5 by rfl, decide_eq_true_eq, ne₀, ne₁, ne₅, ↓reduceIte]
  · rw [size_wr, hs]
  · exact fun j hj => read_other _ _ _ _ (by omega)
  · change r 5 + 8 = _
    rw [hr, Nat.mul_succ, UInt64.ofNat_add]
    rfl
  · change holds (wr s 0 (rd s 0 ^^^ rd s (55+i))) _
    intro j hj
    cases j with
    | zero =>
      rw [read_wr _ _ _ hs (by decide), ha 0 (by decide), ht i hi]
      rfl
    | succ j =>
      rw [read_other _ _ _ _ (by omega), ha _ hj]
      simp only [lanes, iotaS, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]

end Aurora.Target.ChainPackage.KeccakF
end
