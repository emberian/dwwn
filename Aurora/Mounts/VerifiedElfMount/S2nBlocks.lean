module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
Instruction bytes from Amazon s2n-bignum, MIT-0.
-/
public import Aurora.Mounts.VerifiedElfMount.MachineAndTable

/-!
Cut points from the x86 SysV objects at awslabs/s2n-bignum
662afc22c16f59e8c75d58b126958dc07be496a3. The offsets include ENDBR64.
The register facts at each cut are explicit. The HOL Light proofs of the
surrounding routines are not axioms of these theorems.
-/
public section
namespace Aurora.Mounts.VerifiedElfMount
open Aurora.Lift Aurora.Link

@[expose] def p256SelectBytes : ByteArray :=
  ⟨#[0x4c,0x0f,0x42,0xe1, 0x4c,0x0f,0x42,0xea, 0x4d,0x0f,0x42,0xf1, 0x4d,0x0f,0x42,0xfb]⟩

@[expose] def p256SelectOps : List (X86Instr × Nat) :=
  [(.cmovb 12 1, 4), (.cmovb 13 2, 4), (.cmovb 14 9, 4), (.cmovb 15 11, 4)]

@[expose] def divstepXorBytes : ByteArray := ⟨#[0x4d,0x31,0xc1, 0x4c,0x31,0xc6]⟩

@[expose] def divstepXorOps : List (X86Instr × Nat) := [(.xorRR 9 8, 3), (.xorRR 6 8, 3)]

theorem p256Select_decode : fetchBlock p256SelectBytes 0 p256SelectOps = p256SelectOps.map some :=
  by decide +kernel

theorem divstepXor_decode : fetchBlock divstepXorBytes 0 divstepXorOps = divstepXorOps.map some :=
  by decide +kernel

/-- Reversing the condition of just the first CMOV must invalidate the block. -/
theorem p256Select_reject_carry_inversion :
    fetchBlock ⟨#[0x4c,0x0f,0x43,0xe1, 0x4c,0x0f,0x42,0xea,
                   0x4d,0x0f,0x42,0xf1, 0x4d,0x0f,0x42,0xfb]⟩ 0 p256SelectOps ≠
      p256SelectOps.map some := by decide +kernel

theorem divstepXor_reject_truncation :
    fetchBlock ⟨#[0x4d,0x31,0xc1, 0x4c,0x31]⟩ 0 divstepXorOps ≠
      divstepXorOps.map some := by decide +kernel

@[expose] def p256Selected (s : X86MachineState) : X86MachineState :=
  let pick := fun d src => if s.cf then s.gpr src else s.gpr d
  { s with
    rip := s.rip + 16, meter := s.meter - 4,
    gpr := setFin16 (setFin16 (setFin16 (setFin16 s.gpr 12 (pick 12 1))
      13 (pick 13 2)) 14 (pick 14 9)) 15 (pick 15 11) }

/-- Both the slice at zero and the actual symbol at offset 541. -/
theorem p256Select_run (code : ByteArray) (s : X86MachineState)
    (pc : s.rip = 0 ∨ s.rip = 541) (budget : 4 ≤ s.meter)
    (decode : fetchBlock code s.rip p256SelectOps = p256SelectOps.map some) :
    runTracedSteps (x86ElfTable code) 4 s = some (p256Selected s,
      [s.rip, s.rip+4, s.rip+8, s.rip+12].map IsaStepObs.silent) := by
  rcases s with ⟨g, y, c, o, z, m, i, h, k⟩
  dsimp only at pc budget decode ⊢
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le budget
  rw [Nat.add_comm] at hf
  subst k
  refine runStraightLineSlice_sound _ _ _ decode _ _ _ ?_
  rcases pc with rfl | rfl <;> rfl

@[expose] def p256Prime : Nat := 2^256 - 2^224 + 2^192 + 2^96 - 1

@[expose] def s2nFourWords (a b c d : UInt64) : Nat :=
  a.toNat + 2^64 * (b.toNat + 2^64 * (c.toNat + 2^64 * d.toNat))

@[expose] def p256Candidate (s : X86MachineState) : Nat :=
  s2nFourWords (s.gpr 12) (s.gpr 13) (s.gpr 14) (s.gpr 15)

/-- For a pre-reduced five-word value below twice the prime, the carry
from adding 2^320 - p selects the unique canonical residue. -/
theorem p256Select_mod (s : X86MachineState) (t : Nat)
    (bound : t < 2 * p256Prime)
    (low : p256Candidate s = t % 2^256)
    (carry : s.cf = decide (p256Prime ≤ t))
    (sub : p256Prime ≤ t →
      s2nFourWords (s.gpr 1) (s.gpr 2) (s.gpr 9) (s.gpr 11) = t - p256Prime) :
    p256Candidate (p256Selected s) = t % p256Prime := by
  by_cases ht : p256Prime ≤ t
  · have hc := carry.trans (decide_eq_true ht)
    have e : p256Candidate (p256Selected s) =
        s2nFourWords (s.gpr 1) (s.gpr 2) (s.gpr 9) (s.gpr 11) := by
      simp only [p256Candidate, p256Selected, hc, ↓reduceIte]
      rfl
    rw [e, sub ht, Nat.mod_eq_sub_mod ht, Nat.mod_eq_of_lt (show t - p256Prime < p256Prime by omega)]
  · have hc := carry.trans (decide_eq_false ht)
    have e : p256Candidate (p256Selected s) = p256Candidate s := by
      simp only [p256Candidate, p256Selected, hc, Bool.false_eq_true, ↓reduceIte]
      rfl
    have hp : p256Prime < 2^256 := by decide +kernel
    rw [e, low, Nat.mod_eq_of_lt (show t < 2^256 by omega), Nat.mod_eq_of_lt (Nat.lt_of_not_ge ht)]

@[expose] def divstepMasked (s : X86MachineState) : X86MachineState :=
  let d := s.gpr 6 ^^^ s.gpr 8
  { s with
    rip := s.rip + 6, meter := s.meter - 2, cf := false, ofFlag := false, zf := d == 0,
    gpr := setFin16 (setFin16 s.gpr 9 (s.gpr 9 ^^^ s.gpr 8)) 6 d }

private theorem advance3 (pc : Nat) (h : pc + 3 < 2^64) :
    (UInt64.ofNat pc + UInt64.ofNat 3).toNat = pc + 3 := by
  rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (show pc < 2^64 by omega),
      UInt64.toNat_ofNat_of_lt' (by decide)]
  exact Nat.mod_eq_of_lt h

/-- No data-dependent control or memory access in the two XORs at any
of the 59 cuts. No restriction on the incoming mask is needed for the trace. -/
theorem divstepXor_run (code : ByteArray) (s : X86MachineState)
    (pc : s.rip + 6 < 2^64) (budget : 2 ≤ s.meter)
    (decode : fetchBlock code s.rip divstepXorOps = divstepXorOps.map some) :
    runTracedSteps (x86ElfTable code) 2 s = some (divstepMasked s,
      [s.rip, s.rip+3].map IsaStepObs.silent) := by
  rcases s with ⟨g, y, c, o, z, m, i, h, k⟩
  dsimp only at pc budget decode ⊢
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le budget
  rw [Nat.add_comm] at hf
  subst k
  let init : X86MachineState := ⟨g, y, c, o, z, m, i, h, f+2⟩
  let mid : X86MachineState := { init with
    rip := i+3, meter := f+1, cf := false, ofFlag := false,
    zf := (g 9 ^^^ g 8) == 0, gpr := setFin16 g 9 (g 9 ^^^ g 8) }
  refine runStraightLineSlice_sound _ _ _ decode init _ _ ?_
  refine replay_cons mid rfl ?_ rfl (replay_cons (divstepMasked init) rfl ?_ rfl rfl)
  · unfold mid
    rw [← advance3 i (by omega)]
    rfl
  · unfold divstepMasked
    change _ = IsaStepOutcome.next (EnvReq := Unit) { init with
      rip := i + 3 + 3, meter := f, cf := false, ofFlag := false,
      zf := (g 6 ^^^ g 8) == 0, gpr := setFin16 mid.gpr 6 (g 6 ^^^ g 8) }
    rw [← advance3 (i+3) pc]
    rfl

/-- For the odd delta encoding used by word_divstep59, masking by -2
negates delta. The following ADD of 2 therefore computes 2 - delta. -/
theorem divstepXor_negates_delta (s : X86MachineState)
    (odd : (s.gpr 6).toNat % 2 = 1) (mask : s.gpr 8 = -2) :
    (divstepMasked s).gpr 6 = -(s.gpr 6) := by
  change s.gpr 6 ^^^ s.gpr 8 = -(s.gpr 6)
  rw [mask, show (-2 : UInt64) = ~~~1 by decide, UInt64.xor_not]
  have half := Nat.xor_div_two (a := (s.gpr 6).toNat) (b := 1)
  have bit := Nat.xor_mod_two_eq_one (a := (s.gpr 6).toNat) (b := 1)
  simp only [Nat.reduceDiv, Nat.xor_zero, Nat.reduceMod, odd, not_true_eq_false] at half bit
  have even : ((s.gpr 6).toNat ^^^ 1) % 2 ≠ 1 := fun hh => bit.mp hh
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_not, UInt64.toNat_xor, UInt64.toNat_neg]
  change UInt64.size - 1 - ((s.gpr 6).toNat ^^^ 1) =
    (UInt64.size - (s.gpr 6).toNat) % UInt64.size
  have h : (s.gpr 6).toNat < 2^64 := (s.gpr 6).toNat_lt
  rw [show UInt64.size = 2^64 by rfl, Nat.mod_eq_of_lt (show 2^64 - (s.gpr 6).toNat < 2^64 by omega)]
  omega

/-- All 59 unrolled copies. The three packed passes have 20, 20 and 19 rounds. -/
@[expose] def divstepXorPcs : List Nat :=
  let offsets := fun n start => (List.range n).map (fun i => start + 46 * i)
  offsets 20 101 ++ offsets 20 1189 ++ offsets 19 2347

theorem divstepXorPcs_valid :
    divstepXorPcs.length = 59 ∧ divstepXorPcs.all (fun i => decide (i + 6 < 2^64)) = true :=
  by decide +kernel

/-- Check the exact bytes as well as their decoded shape. In particular the
decoder must see the same block in the unsliced function, with its suffix. -/
@[expose] def s2nBlockAt (fn : ElfSlicedFunc) (pc : Nat) (literal : ByteArray)
    (ops : List (X86Instr × Nat)) : Bool :=
  (fn.bytes.extract pc (pc + literal.size)).data == literal.data &&
    decide (fetchBlock fn.bytes pc ops = ops.map some)

/-- Run from the cut in the actual ELF symbol. The script checks the full
symbol against the HOL Light literal independently of these local contracts. -/
theorem p256Select_elf (elf : ByteArray) (fn : ElfSlicedFunc) (s : X86MachineState)
    (symbol : extractElf64FuncBytes elf "bignum_montmul_p256" = some fn)
    (block : s2nBlockAt fn 541 p256SelectBytes p256SelectOps = true)
    (pc : s.rip = 541) (budget : 4 ≤ s.meter) :
    runTracedSteps (x86ElfTable (baSliceBytes elf fn.fileOffset fn.symSize)) 4 s =
      some (p256Selected s, [541,545,549,553].map IsaStepObs.silent) := by
  rw [← (extractElf64FuncBytes_mapped elf _ fn symbol).1]
  have h := p256Select_run fn.bytes s (.inr pc) budget (by
    rw [pc]
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp block).2)
  rw [pc] at h
  exact h

theorem divstepXor_elf (elf : ByteArray) (fn : ElfSlicedFunc) (s : X86MachineState)
    (symbol : extractElf64FuncBytes elf "word_divstep59" = some fn)
    (blocks : divstepXorPcs.all (fun pc => s2nBlockAt fn pc divstepXorBytes divstepXorOps) = true)
    (pc : s.rip ∈ divstepXorPcs) (budget : 2 ≤ s.meter) :
    runTracedSteps (x86ElfTable (baSliceBytes elf fn.fileOffset fn.symSize)) 2 s =
      some (divstepMasked s, [s.rip, s.rip + 3].map IsaStepObs.silent) := by
  rw [← (extractElf64FuncBytes_mapped elf _ fn symbol).1]
  refine divstepXor_run _ _ ?_ budget ?_
  · exact of_decide_eq_true (List.all_eq_true.mp divstepXorPcs_valid.2 _ pc)
  · exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp blocks _ pc)).2

end Aurora.Mounts.VerifiedElfMount
