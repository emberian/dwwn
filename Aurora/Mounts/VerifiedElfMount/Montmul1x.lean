module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.VerifiedElfMount.Gf64Vpclmul

/-! One-word Montgomery powering. The entry check, loop body and cleanup
are instruction slices of the same extracted symbol. Only the trip count
and the return slot are visible in the observation schedule. -/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 900000

public section

namespace Aurora.Mounts.VerifiedElfMount

open Aurora.Core
open Aurora.Core.Umem
open Aurora.Core.Syntax
open Aurora.Lift
open Aurora.Link

private theorem carry_nat (c : Bool) : c.toNat = if c then 1 else 0 := by cases c <;> rfl

theorem adc_balance (a b : UInt64) (c : Bool) :
    (adcWord a b c).1.toNat + 18446744073709551616 * (adcWord a b c).2.toNat =
      a.toNat + b.toNat + c.toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  cases c <;> simp only [adcWord, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_add,
    UInt64.toNat_one, carry_nat, decide_eq_true_eq] <;> split <;> omega

theorem sbb_balance (a b : UInt64) (c : Bool) :
    (sbbWord a b c).1.toNat + b.toNat + c.toNat =
      a.toNat + 18446744073709551616 * (sbbWord a b c).2.toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  cases c <;> simp only [sbbWord, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_sub,
    UInt64.toNat_one, carry_nat, decide_eq_true_eq] <;> split <;> omega

theorem mul_balance (a b : UInt64) :
    (mulLo64 a b).toNat + 18446744073709551616 * (mulHi64 a b).toNat = a.toNat * b.toNat := by
  have h : a.toNat * b.toNat < 18446744073709551616 * 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt b.toNat_lt))
      (Nat.mul_lt_mul_of_pos_right a.toNat_lt (by decide))
  change a.toNat * b.toNat % 18446744073709551616 % 18446744073709551616 +
      18446744073709551616 * (a.toNat * b.toNat / 18446744073709551616 % 18446744073709551616) = _
  rw [Nat.mod_mod, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul h), Nat.mod_add_div]

/-- Correction digit shared by one- and two-word Montgomery reduction. -/
@[expose] def montCorrection (v : Nat) (inv : UInt64) : Nat :=
  v % 18446744073709551616 * inv.toNat % 18446744073709551616

theorem low_cancel (v m : Nat) (inv : UInt64)
    (h : (m * inv.toNat + 1) % 18446744073709551616 = 0) :
    (v + montCorrection v inv * m) % 18446744073709551616 = 0 := by
  unfold montCorrection
  have e : v + v * inv.toNat * m = v * (m * inv.toNat + 1) := by
    rw [Nat.mul_assoc, Nat.mul_comm inv.toNat m, Nat.mul_add, Nat.mul_one, Nat.add_comm]
  calc
    _ = (v + v * inv.toNat * m) % 18446744073709551616 := by
      rw [Nat.add_mod, Nat.add_mod v (v * inv.toNat * m),
        Nat.mod_mul_mod, Nat.mul_assoc, Nat.mod_mul_mod, Nat.mul_assoc]
    _ = 0 := by rw [e, Nat.mul_mod, h, Nat.mul_zero, Nat.zero_mod]

/-- Exact 1-limb Aurora Montgomery reduction step `(a * b + q * m) / 2^64` with conditional
subtraction of `m`, matching the hardware `MULX`/`ADCX`/`ADOX`/`SUB`/`SBB`/`CMOVB` sequence. -/
@[expose] def montStepSpec (acc b m mNegInv : UInt64) : UInt64 :=
  let prod := acc.toNat * b.toNat
  let tLo := UInt64.ofNat (prod % 0x10000000000000000)
  let q := UInt64.ofNat ((tLo.toNat * mNegInv.toNat) % 0x10000000000000000)
  let u := (prod + q.toNat * m.toNat) / 0x10000000000000000
  if decide (u < m.toNat) then UInt64.ofNat u else UInt64.ofNat (u - m.toNat)

/-- Valid Montgomery modulus invariant: `0 < m` and `m * mNegInv ≡ -1 (mod 2^64)`. -/
@[expose] def MontgomeryModSpec (m mNegInv : UInt64) : Prop :=
  0 < m.toNat ∧ (m.toNat * mNegInv.toNat + 1) % 0x10000000000000000 = 0

/-- Closed Gate-4 witness for `MontgomeryModSpec` on the Goldilocks prime $p = 2^{64} - 2^{32} + 1$. -/
theorem montgomeryModSpec_goldilocks_witness :
    MontgomeryModSpec 0xffffffff00000001 0xfffffffeffffffff := by
  unfold MontgomeryModSpec
  decide

/-- **1-Limb Montgomery Modular Correctness (`montStepSpec_modular_correct`):**
Whenever `MontgomeryModSpec m mNegInv`, `acc < m`, and `b < m`:
1. `(montStepSpec acc b m mNegInv).toNat < m.toNat`, and
2. `((montStepSpec acc b m mNegInv).toNat * 2^64) % m.toNat = (acc.toNat * b.toNat) % m.toNat`. -/
theorem montStepSpec_modular_correct (acc b m mNegInv : UInt64)
    (hMod : MontgomeryModSpec m mNegInv)
    (hAcc : acc.toNat < m.toNat) (_hB : b.toNat < m.toNat) :
    (montStepSpec acc b m mNegInv).toNat < m.toNat ∧
    ((montStepSpec acc b m mNegInv).toNat * 0x10000000000000000) % m.toNat =
      (acc.toNat * b.toNat) % m.toNat := by
  rcases hMod with ⟨hMPos, hInv⟩
  have hMLtR : m.toNat < 0x10000000000000000 := m.toNat_lt
  let R : Nat := 0x10000000000000000
  let prod : Nat := acc.toNat * b.toNat
  have hTLo : (UInt64.ofNat (prod % R)).toNat = prod % R := by
    change (prod % R) % R = prod % R
    exact Nat.mod_mod prod R
  let qNat := montCorrection prod mNegInv
  have hQ : (UInt64.ofNat (((UInt64.ofNat (prod % R)).toNat * mNegInv.toNat) % R)).toNat = qNat := by
    rw [hTLo]
    change (((prod % R) * mNegInv.toNat) % R) % R = qNat
    exact Nat.mod_mod _ R
  have hDivZero : (prod + qNat * m.toNat) % R = 0 :=
    low_cancel prod m.toNat mNegInv hInv
  let u : Nat := (prod + qNat * m.toNat) / R
  have hUR : u * R = prod + qNat * m.toNat := by
    have hD := Nat.div_add_mod (prod + qNat * m.toNat) R
    rw [hDivZero, Nat.add_zero, Nat.mul_comm] at hD
    exact hD
  have hProdLt : prod < m.toNat * R := by
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt b.toNat_lt))
      (Nat.mul_lt_mul_of_pos_right hAcc (by decide))
  have hQLt : qNat * m.toNat < m.toNat * R := by
    rw [Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (by decide)) hMPos
  have hULt : u < 2 * m.toNat := by
    have hSum : u * R < (2 * m.toNat) * R := by
      rw [hUR, Nat.two_mul, Nat.add_mul]
      exact Nat.add_lt_add hProdLt hQLt
    exact Nat.lt_of_mul_lt_mul_right hSum
  unfold montStepSpec
  dsimp only
  rw [hQ]
  change (if decide (u < m.toNat) = true then UInt64.ofNat u else UInt64.ofNat (u - m.toNat)).toNat < m.toNat ∧
         ((if decide (u < m.toNat) = true then UInt64.ofNat u else UInt64.ofNat (u - m.toNat)).toNat * R) % m.toNat =
           prod % m.toNat
  by_cases hu : u < m.toNat
  · simp only [hu, decide_true, ↓reduceIte]
    have hULtR : u < R := Nat.lt_trans hu hMLtR
    have hModEq : (UInt64.ofNat u).toNat = u := Nat.mod_eq_of_lt hULtR
    rw [hModEq, hUR, Nat.add_mul_mod_self_right]
    exact ⟨hu, rfl⟩
  · simp only [hu, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hSubLtM : u - m.toNat < m.toNat := by omega
    have hSubLtR : u - m.toNat < R := Nat.lt_trans hSubLtM hMLtR
    have hModEq : (UInt64.ofNat (u - m.toNat)).toNat = u - m.toNat := Nat.mod_eq_of_lt hSubLtR
    rw [hModEq]
    refine ⟨hSubLtM, ?_⟩
    have hExpand : u * R = (u - m.toNat) * R + m.toNat * R := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_not_lt hu)]
    have hModStep : ((u - m.toNat) * R) % m.toNat = (u * R) % m.toNat := by
      rw [hExpand, Nat.mul_comm m.toNat R, Nat.add_mul_mod_self_right]
    rw [hModStep, hUR, Nat.add_mul_mod_self_right]

/-- **Iterated `n`-Round Montgomery Powering Invariant (`iterMontSpec_modular_correct`):**
After `n` rounds of `montStepSpec _ b m mNegInv` starting from `a < m`:
`(acc_n * (2^64)^n) % m = (a * b^n) % m` and `acc_n < m`. -/
theorem iterMontSpec_modular_correct (a b m mNegInv : UInt64)
    (hMod : MontgomeryModSpec m mNegInv)
    (hA : a.toNat < m.toNat) (hB : b.toNat < m.toNat) :
    (n : Nat) →
    let res := iterSpec (fun x => montStepSpec x b m mNegInv) n a
    res.toNat < m.toNat ∧
    (res.toNat * (0x10000000000000000 ^ n)) % m.toNat = (a.toNat * b.toNat ^ n) % m.toNat
  | 0 => by
    simp only [iterSpec, Nat.pow_zero, Nat.mul_one]
    exact ⟨hA, trivial⟩
  | n + 1 => by
    obtain ⟨hLtPrev, hModPrev⟩ := iterMontSpec_modular_correct a b m mNegInv hMod hA hB n
    let prev := iterSpec (fun x => montStepSpec x b m mNegInv) n a
    obtain ⟨hLtNext, hModNext⟩ := montStepSpec_modular_correct prev b m mNegInv hMod hLtPrev hB
    refine ⟨hLtNext, ?_⟩
    change ((montStepSpec prev b m mNegInv).toNat * (0x10000000000000000 ^ (n + 1))) % m.toNat =
      (a.toNat * b.toNat ^ (n + 1)) % m.toNat
    rw [Nat.pow_succ, Nat.pow_succ]
    calc
      ((montStepSpec prev b m mNegInv).toNat * (0x10000000000000000 ^ n * 0x10000000000000000)) % m.toNat
          = (((montStepSpec prev b m mNegInv).toNat * 0x10000000000000000) * 0x10000000000000000 ^ n) % m.toNat := by
            congr 1; rw [Nat.mul_comm (0x10000000000000000 ^ n), Nat.mul_assoc]
      _ = (((montStepSpec prev b m mNegInv).toNat * 0x10000000000000000) % m.toNat *
            (0x10000000000000000 ^ n % m.toNat)) % m.toNat := Nat.mul_mod _ _ _
      _ = (((prev.toNat * b.toNat) % m.toNat) * (0x10000000000000000 ^ n % m.toNat)) % m.toNat := by
            rw [hModNext]
      _ = ((prev.toNat * b.toNat) * 0x10000000000000000 ^ n) % m.toNat := (Nat.mul_mod _ _ _).symm
      _ = ((prev.toNat * 0x10000000000000000 ^ n) * b.toNat) % m.toNat := by
            congr 1; rw [Nat.mul_assoc, Nat.mul_comm b.toNat, ← Nat.mul_assoc]
      _ = ((prev.toNat * 0x10000000000000000 ^ n) % m.toNat * (b.toNat % m.toNat)) % m.toNat := Nat.mul_mod _ _ _
      _ = ((a.toNat * b.toNat ^ n) % m.toNat * (b.toNat % m.toNat)) % m.toNat := by rw [hModPrev]
      _ = ((a.toNat * b.toNat ^ n) * b.toNat) % m.toNat := (Nat.mul_mod _ _ _).symm
      _ = (a.toNat * (b.toNat ^ n * b.toNat)) % m.toNat := by rw [Nat.mul_assoc]

/-! ### Hardware `MULX`/`ADCX`/`ADOX`/`SUB`/`SBB`/`CMOVB` Exact Equivalence Lemma -/

private theorem adx_dual_carry_eq_montStepSpec (acc b m mNegInv : UInt64) :
    let p := mulLo64 acc b
    let q := mulLo64 p mNegInv
    let c := adcWord p (mulLo64 q m) false
    let o := adcWord (mulHi64 acc b) (mulHi64 q m) false
    let l := adcWord o.1 0 c.2
    let h := adcWord (adcWord 0 0 o.2).1 0 l.2
    let sub := sbbWord l.1 m false
    (if (sbbWord h.1 0 sub.2).2 then l.1 else sub.1) = montStepSpec acc b m mNegInv := by
  let p := mulLo64 acc b
  let q := mulLo64 p mNegInv
  let c := adcWord p (mulLo64 q m) false
  let o := adcWord (mulHi64 acc b) (mulHi64 q m) false
  let l := adcWord o.1 0 c.2
  let h := adcWord (adcWord 0 0 o.2).1 0 l.2
  let sub := sbbWord l.1 m false
  let fin := sbbWord h.1 0 sub.2
  let u := (acc.toNat * b.toNat + q.toNat * m.toNat) / 2^64
  have hp := mul_balance acc b
  have hq := mul_balance q m
  have hc := adc_balance p (mulLo64 q m) false
  have ho := adc_balance (mulHi64 acc b) (mulHi64 q m) false
  have hl := adc_balance o.1 0 c.2
  have high : h.1.toNat = o.2.toNat + l.2.toNat := by
    change (adcWord (adcWord 0 0 o.2).1 0 l.2).1.toNat = _
    cases o.2 <;> cases l.2 <;> rfl
  have f0 : false.toNat = 0 := rfl
  have f1 : true.toNat = 1 := rfl
  have wz : (0 : UInt64).toNat = 0 := rfl
  have rem := c.1.toNat_lt
  have hu : u = l.1.toNat + 18446744073709551616 * h.1.toNat := by
    dsimp only [u, p, c, o, l] at *
    omega
  have lo := l.1.toNat_lt
  have hs : sub.1.toNat + m.toNat + 0 = l.1.toNat + 18446744073709551616 * sub.2.toNat :=
    sbb_balance l.1 m false
  have hf : fin.1.toNat + 0 + sub.2.toNat = h.1.toNat + 18446744073709551616 * fin.2.toNat :=
    sbb_balance h.1 0 sub.2
  have hf' := fin.1.toNat_lt
  have hs' := sub.1.toNat_lt
  have hm := m.toNat_lt
  change (if fin.2 then l.1 else sub.1) =
    (if decide (u < m.toNat) then UInt64.ofNat u else UInt64.ofNat (u - m.toNat))
  apply UInt64.toNat_inj.mp
  cases hb : fin.2 <;> rw [hb] at hf <;>
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] <;>
    split <;> simp only [UInt64.toNat_ofNat'] <;> omega

/-! ### Decoded instruction blocks for the variable-trip loop -/

private def powEntry : List (X86Instr × Nat) := [
  (.movRR 9 2, 3), (.movRR 0 7, 3), (.testRR 1 1, 3),
  (.jzRel8 0x4a, 2)]

private theorem powEntry_valid : fetchBlock s2nMontmulCode 0 powEntry = powEntry.map some := by decide +kernel

private def powBody : List (X86Instr × Nat) := [
  (.movRR 2 0, 3), (.mulx 10 7 6, 5), (.movRR 2 7, 3),
  (.mulx 11 0 8, 5), (.movRR 2 0, 3), (.mulx 11 0 9, 5),
  (.xorRR 2 2, 3), (.adcx 7 0, 6), (.adox 10 11, 6),
  (.adcx 10 2, 6), (.adox 2 2, 6), (.movRR 0 10, 3),
  (.adcImm8 2 0, 4), (.subRR 0 9, 3), (.sbbImm8 2 0, 4),
  (.cmovb 0 10, 4), (.decR 1, 3), (.jnzRel8 0xb6, 2)]

private theorem powBody_valid : fetchBlock s2nMontmulCode 11 powBody = powBody.map some := by decide +kernel

private def powWipe : List (X86Instr × Nat) := [
  (.xorRR 7 7, 3), (.xorRR 6 6, 3), (.xorRR 2 2, 3),
  (.xorRR 1 1, 3), (.xorRR 8 8, 3), (.xorRR 9 9, 3),
  (.xorRR 10 10, 3), (.xorRR 11 11, 3), (.vzeroall, 3)]

/-- Deterministic public `IsaStepObs` schedules for `"aurora_s2n_montmul_x86_64"`. -/
@[expose] def montPrologueObs : List (IsaStepObs Nat) :=
  [0, 3, 6, 9].map IsaStepObs.silent

@[expose] def montBodyObs : List (IsaStepObs Nat) :=
  [11, 14, 19, 22, 27, 30, 35, 38, 44, 50, 56, 62, 65, 69, 72, 76, 80, 83].map IsaStepObs.silent

@[expose] def montEpilogueObs (rsp0 : UInt64) : List (IsaStepObs Nat) :=
  [85, 88, 91, 94, 97, 100, 103, 106, 109].map IsaStepObs.silent ++
  [{ pc := 112, memAccesses := [(rsp0.toNat, 8)], isDoitSafe := true, specCapSafe := true, committedCells := 0 }]

/-- Exact step count of `"aurora_s2n_montmul_x86_64"` for `n` loop iterations (`14 + 18 * n`). -/
@[expose] def montStepCount (n : Nat) : Nat :=
  14 + 18 * n

/-- Cut-point body runner for `s2nMontmulLoopCert`: runs 22 steps (`4` prologue + `18` body) from
`rip = 0`, and `18` body steps from `rip = 11`. -/
@[expose] def montBodyCut (s : X86MachineState) : Option (X86MachineState × List (IsaStepObs Nat)) :=
  if s.rip == 0 then
    runTracedSteps (x86ElfTable s2nMontmulSliced.bytes) 22 s
  else
    runTracedSteps (x86ElfTable s2nMontmulSliced.bytes) 18 s

private theorem u64_and_self (x : UInt64) : x &&& x = x := by
  apply UInt64.toBitVec_inj.mp
  exact BitVec.and_self

private theorem u64_ofNat_pos_ne_zero (k : Nat) (hPos : 0 < k) (hLt : k < 2 ^ 64) :
    (UInt64.ofNat k == 0) = false := by
  cases h : (UInt64.ofNat k == 0)
  · rfl
  · have hEq := beq_iff_eq.mp h
    have hN := congrArg UInt64.toNat hEq
    change k % 2 ^ 64 = 0 at hN
    rw [Nat.mod_eq_of_lt hLt] at hN
    omega

private theorem u64_ofNat_sub_one (k : Nat) (hPos : 0 < k) (hLt : k < 2 ^ 64) :
    UInt64.ofNat k - 1 = UInt64.ofNat (k - 1) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub, UInt64.toNat_one, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt hLt, show 2^64 - 1 + k = k - 1 + 2^64 by omega, Nat.add_mod_right]

/-- 4-step prologue execution from `rip = 0`:
- when `rcx = 0`, takes `JZ +74` directly to `rip = 85` (exit epilogue);
- when `rcx = UInt64.ofNat k` with `0 < k < 2^64`, falls through to `rip = 11` (loop head). -/
private theorem s2nMontmul_prologue_steps (s : X86MachineState)
    (hRip : s.rip = 0) (hM : 4 ≤ s.meter) :
    let nextRip := if (s.gpr 1 == 0) then 85 else 11
    let sP := { s with
      gpr := setFin16 (setFin16 s.gpr 9 (s.gpr 2)) 0 (s.gpr 7),
      cf := false, ofFlag := false, zf := s.gpr 1 == 0, rip := nextRip, meter := s.meter - 4 }
    runTracedSteps (x86ElfTable s2nMontmulCode) 4 s = some (sP, montPrologueObs) := by
  rcases s with ⟨g, y, cf, ofl, zf, mem, pc, halted, meter⟩
  dsimp only at hRip hM ⊢
  subst pc
  obtain ⟨fuel, hf⟩ := Nat.exists_eq_add_of_le hM
  rw [Nat.add_comm] at hf
  subst meter
  have eq : (g 1 &&& g 1) = g 1 := u64_and_self _
  let s : X86MachineState := ⟨g, y, cf, ofl, zf, mem, 0, halted, fuel + 4⟩
  let p : X86MachineState :=
    { s with gpr := setFin16 (setFin16 g 9 (g 2)) 0 (g 7), cf := false, ofFlag := false,
             zf := (g 1 &&& g 1) == 0, rip := if (g 1 &&& g 1) == 0 then 85 else 11, meter := fuel }
  have run : runTracedSteps (x86ElfTable s2nMontmulCode) 4 s = some (p, montPrologueObs) :=
    runStraightLineSlice_sound _ _ _ powEntry_valid s p montPrologueObs rfl
  unfold p at run
  rw [eq] at run
  exact run

/-- 18-step Montgomery BMI2/ADX loop-body execution from `rip = 11`:
updates `rax := montStepSpec (s.gpr 0) (s.gpr 6) (s.gpr 9) (s.gpr 8)`, decrements `rcx`,
jumps back to `rip = 11` if `rcx - 1 ≠ 0` or falls through to `rip = 85` if `rcx - 1 = 0`,
preserving `rsi (6)`, `r8 (8)`, `r9 (9)`, `rsp (4)`, all callee-saved GPRs, `ymm`, and `mem`. -/
private theorem s2nMontmul_body_steps (s : X86MachineState)
    (hRip : s.rip = 11) (hM : 18 ≤ s.meter) :
    ∃ (gpr' : Fin 16 → UInt64) (cf' of' : Bool),
      runTracedSteps (x86ElfTable s2nMontmulCode) 18 s =
        some ({ s with
                gpr := gpr', cf := cf', ofFlag := of',
                zf := (s.gpr 1 - 1) == 0, rip := if (s.gpr 1 - 1) == 0 then 85 else 11,
                meter := s.meter - 18 }, montBodyObs) ∧
      gpr' 0 = montStepSpec (s.gpr 0) (s.gpr 6) (s.gpr 9) (s.gpr 8) ∧
      gpr' 1 = s.gpr 1 - 1 ∧
      gpr' 4 = s.gpr 4 ∧
      gpr' 6 = s.gpr 6 ∧
      gpr' 8 = s.gpr 8 ∧
      gpr' 9 = s.gpr 9 ∧
      (∀ r : Fin 16, r = 3 ∨ r = 5 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 → gpr' r = s.gpr r) := by
  rcases s with ⟨g, y, cf, ofl, zf, mem, pc, halted, meter⟩
  dsimp only at hRip hM ⊢
  subst pc
  obtain ⟨fuel, hf⟩ := Nat.exists_eq_add_of_le hM
  rw [Nat.add_comm] at hf
  subst meter
  let start : X86MachineState := ⟨g, y, cf, ofl, zf, mem, 11, halted, fuel + 18⟩
  let out := ((replay 11 powBody start).getD (start, [])).1
  refine ⟨out.gpr, out.cf, out.ofFlag, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · refine runStraightLineSlice_sound _ _ _ powBody_valid start _ _ ?_
    have back : (UInt64.ofNat 83 + UInt64.ofNat 2 + signExt8ToU64 0xb6).toNat = 11 := by decide +kernel
    conv => rhs; rw [← back]
    rfl
  · exact adx_dual_carry_eq_montStepSpec (g 0) (g 6) (g 9) (g 8)
  · intro r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private def loopReturn (s : X86MachineState) : X86MachineState :=
    let gprWiped :=
      setFin16 (setFin16 (setFin16 (setFin16 (setFin16 (setFin16 (setFin16 (setFin16 (setFin16 s.gpr
        7 0) 6 0) 2 0) 1 0) 8 0) 9 0) 10 0) 11 0) 4 (s.gpr 4 + 8)
    { s with
      gpr := gprWiped, ymm := fun _ => Ymm256.zero,
      cf := false, ofFlag := false, zf := true,
      rip := (readMem64 s.mem (UInt64.ofNat (s.gpr 4).toNat)).toNat,
      halted := true, meter := s.meter - 10 }

private theorem run_wipe_epilogue (s : X86MachineState) (hRip : s.rip = 85) (hM : 10 ≤ s.meter)
    (hsp : stackOk (s.gpr 4) = true) :
    runTracedSteps (x86ElfTable s2nMontmulCode) 10 s = some (loopReturn s, montEpilogueObs (s.gpr 4)) := by
  rcases s with ⟨g, y, cf, ofl, zf, mem, pc, halted, meter⟩
  dsimp only at hRip hM ⊢
  subst pc
  obtain ⟨fuel, hf⟩ := Nat.exists_eq_add_of_le hM
  rw [Nat.add_comm] at hf
  subst meter
  let start : X86MachineState := ⟨g, y, cf, ofl, zf, mem, 85, halted, fuel + 10⟩
  let clean := ((replay 85 powWipe start).getD (start, [])).1
  have wipe := runStraightLineSlice_sound s2nMontmulCode 85 powWipe (by decide +kernel) start clean
    ([85, 88, 91, 94, 97, 100, 103, 106, 109].map IsaStepObs.silent) rfl
  have ret := runStraightLineSlice_sound s2nMontmulCode 112 [(.ret, 1)] (by decide +kernel) clean _ _
    (replay_ret (s := clean) (fuel := fuel) rfl rfl hsp)
  exact runTracedSteps_append (x86ElfTable s2nMontmulCode) 9 1 start clean _ _ _ wipe ret

/-- Specification state carried through `s2nMontmulLoopCert` (`TableLoopCert`). -/
structure MontLoopSpecState where
  acc      : UInt64
  b        : UInt64
  m        : UInt64
  mNegInv  : UInt64
  initMem  : UInt64 → UInt8
  initRsp  : UInt64
  initCallee : Fin 16 → UInt64

/-- Spec step of `s2nMontmulLoopCert`: advances `acc := montStepSpec acc b m mNegInv` while
remembering the loop invariants `(b, m, mNegInv, initMem, initRsp, initCallee)`. -/
@[expose] def montLoopSpecStep (ms : MontLoopSpecState) : MontLoopSpecState :=
  { ms with acc := montStepSpec ms.acc ms.b ms.m ms.mNegInv }

private theorem iterSpec_montLoopSpecStep (ms : MontLoopSpecState) :
    (n : Nat) →
    iterSpec montLoopSpecStep n ms =
      { ms with acc := iterSpec (fun x => montStepSpec x ms.b ms.m ms.mNegInv) n ms.acc }
  | 0 => rfl
  | n + 1 => by
    simp only [iterSpec, iterSpec_montLoopSpecStep ms n, montLoopSpecStep]

/-- Cut-point invariant relation for `s2nMontmulLoopCert`. -/
@[expose] def montLoopRel (rsp0 : UInt64) (exitPc : Nat)
    (bound i : Nat) (s : X86MachineState) (ms : MontLoopSpecState) : Prop :=
  stackOk rsp0 = true ∧ bound < 2 ^ 64 ∧ i ≤ bound ∧
  ms.initRsp = rsp0 ∧
  s.mem = ms.initMem ∧
  s.gpr 4 = rsp0 ∧
  (readMem64 s.mem (UInt64.ofNat rsp0.toNat)).toNat = exitPc ∧
  s.gpr 6 = ms.b ∧
  s.gpr 8 = ms.mNegInv ∧
  s.gpr 1 = UInt64.ofNat (bound - i) ∧
  (∀ r : Fin 16, r = 3 ∨ r = 5 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 → s.gpr r = ms.initCallee r) ∧
  (if i == 0 then
    s.rip = 0 ∧ s.gpr 7 = ms.acc ∧ s.gpr 2 = ms.m ∧ 14 + 18 * bound ≤ s.meter
  else if i < bound then
    s.rip = 11 ∧ s.gpr 0 = ms.acc ∧ s.gpr 9 = ms.m ∧ 10 + 18 * (bound - i) ≤ s.meter
  else
    s.rip = 85 ∧ s.gpr 0 = ms.acc ∧ s.gpr 9 = ms.m ∧ 10 ≤ s.meter)

theorem montLoopRel_body_step (rsp0 : UInt64) (exitPc bound i : Nat)
    (s : X86MachineState) (ms : MontLoopSpecState)
    (hLt : i < bound) (hRel : montLoopRel rsp0 exitPc bound i s ms) :
    ∃ s',
      montBodyCut s = some (s', if i == 0 then montPrologueObs ++ montBodyObs else montBodyObs) ∧
      montLoopRel rsp0 exitPc bound (i + 1) s' (montLoopSpecStep ms) := by
  rcases hRel with ⟨hsp, hBound, hILe, hRspEq, hMemEq, hG4, hRetPc, hB, hMInv, hRcx, hCallee, hStage⟩
  cases i with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte, Nat.sub_zero] at hStage hRcx ⊢
    rcases hStage with ⟨hRip0, hG7, hG2, hMeter⟩
    have hPro := s2nMontmul_prologue_steps s hRip0 (by omega)
    have hNe0 : (s.gpr 1 == 0) = false := by
      rw [hRcx]; exact u64_ofNat_pos_ne_zero bound (by omega) hBound
    rw [hNe0] at hPro
    dsimp only [Bool.false_eq_true, ↓reduceIte] at hPro
    obtain ⟨gpr', cf', of', hBody, hRax', hRcx', hG4', hG6', hG8', hG9', hCallee'⟩ :=
      s2nMontmul_body_steps
        { s with gpr := setFin16 (setFin16 s.gpr 9 (s.gpr 2)) 0 (s.gpr 7),
                 cf := false, ofFlag := false, zf := false, rip := 11, meter := s.meter - 4 } rfl (by dsimp only; omega)
    have hComb := runTracedSteps_append (x86ElfTable s2nMontmulCode) 4 18 s _ _ _ _ hPro hBody
    have hDec : s.gpr 1 - 1 = UInt64.ofNat (bound - 1) := by
      rw [hRcx]; exact u64_ofNat_sub_one bound (by omega) hBound
    let after := { s with
      gpr := gpr', cf := cf', ofFlag := of', zf := (s.gpr 1 - 1) == 0,
      rip := if (s.gpr 1 - 1) == 0 then 85 else 11, meter := s.meter - 22 }
    refine ⟨after, ?_, hsp, hBound, by omega, hRspEq, hMemEq, ?_, hRetPc, ?_, ?_, ?_, ?_, ?_⟩
    · unfold montBodyCut
      rw [hRip0]
      exact hComb
    · exact hG4'.trans hG4
    · exact hG6'.trans hB
    · exact hG8'.trans hMInv
    · exact hRcx'.trans hDec
    · intro r hr
      refine (hCallee' r hr).trans (Eq.trans ?_ (hCallee r hr))
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · dsimp only [after, montLoopSpecStep]
      simp only [show (1 == (0 : Nat)) = false by decide, Bool.false_eq_true, ↓reduceIte]
      by_cases h1Lt : 1 < bound
      · have hNotZ : ((s.gpr 1 - 1) == 0) = false := by
          rw [hDec]; exact u64_ofNat_pos_ne_zero (bound - 1) (by omega) (by omega)
        simp only [h1Lt, ↓reduceIte, hNotZ, Bool.false_eq_true]
        refine ⟨trivial, ?_, ?_, by omega⟩
        · dsimp only [setFin16] at hRax'
          rw [hG7, hB, hG2, hMInv] at hRax'; exact hRax'
        · exact hG9'.trans hG2
      · have hB1 : bound = 1 := by omega
        have hIsZ : ((s.gpr 1 - 1) == 0) = true := by rw [hDec, hB1]; rfl
        simp only [h1Lt, ↓reduceIte, hIsZ]
        refine ⟨trivial, ?_, ?_, by omega⟩
        · dsimp only [setFin16] at hRax'
          rw [hG7, hB, hG2, hMInv] at hRax'; exact hRax'
        · exact hG9'.trans hG2
  | succ i' =>
    have hNe0 : (i' + 1 == 0) = false := rfl
    simp only [hNe0, Bool.false_eq_true, ↓reduceIte, hLt] at hStage ⊢
    rcases hStage with ⟨hRip11, hG0, hG9, hMeter⟩
    obtain ⟨gpr', cf', of', hBody, hRax', hRcx', hG4', hG6', hG8', hG9', hCallee'⟩ :=
      s2nMontmul_body_steps s hRip11 (by omega)
    have hDec : s.gpr 1 - 1 = UInt64.ofNat (bound - (i' + 2)) := by
      rw [hRcx, u64_ofNat_sub_one (bound - (i' + 1)) (by omega) (by omega)]
      congr 1
    let after := { s with
      gpr := gpr', cf := cf', ofFlag := of', zf := (s.gpr 1 - 1) == 0,
      rip := if (s.gpr 1 - 1) == 0 then 85 else 11, meter := s.meter - 18 }
    refine ⟨after, ?_, hsp, hBound, by omega, hRspEq, hMemEq, ?_, hRetPc, ?_, ?_, ?_, ?_, ?_⟩
    · unfold montBodyCut
      rw [hRip11]
      exact hBody
    · exact hG4'.trans hG4
    · exact hG6'.trans hB
    · exact hG8'.trans hMInv
    · exact hRcx'.trans hDec
    · intro r hr; exact (hCallee' r hr).trans (hCallee r hr)
    · have hNe0' : (i' + 2 == 0) = false := rfl
      dsimp only [after, montLoopSpecStep]
      simp only [hNe0', Bool.false_eq_true, ↓reduceIte]
      by_cases hNextLt : i' + 2 < bound
      · have hNotZ : ((s.gpr 1 - 1) == 0) = false := by
          rw [hDec]; exact u64_ofNat_pos_ne_zero (bound - (i' + 2)) (by omega) (by omega)
        simp only [hNextLt, ↓reduceIte, hNotZ, Bool.false_eq_true]
        refine ⟨trivial, ?_, ?_, by omega⟩
        · rw [hG0, hB, hG9, hMInv] at hRax'; exact hRax'
        · exact hG9'.trans hG9
      · have hEndEq : bound - (i' + 2) = 0 := by omega
        have hIsZ : ((s.gpr 1 - 1) == 0) = true := by rw [hDec, hEndEq]; rfl
        simp only [hNextLt, ↓reduceIte, hIsZ]
        refine ⟨trivial, ?_, ?_, by omega⟩
        · rw [hG0, hB, hG9, hMInv] at hRax'; exact hRax'
        · exact hG9'.trans hG9

private theorem runTableCuts_mont_tail_eq_traced (rsp0 : UInt64) (exitPc bound : Nat) :
    (rem idx : Nat) → (s sEnd : X86MachineState) → (ms : MontLoopSpecState) →
    (tr : List (IsaStepObs Nat)) →
    0 < idx → idx + rem = bound →
    montLoopRel rsp0 exitPc bound idx s ms →
    runTableCuts montBodyCut rem s = some (sEnd, tr) →
    runTracedSteps (x86ElfTable s2nMontmulSliced.bytes) (18 * rem) s = some (sEnd, tr)
  | 0, _, s, sEnd, _, tr, _, _, _, hRun => hRun
  | rem + 1, idx, s, sEnd, ms, tr, hPos, hSum, hRel, hRun => by
    have hLt : idx < bound := by omega
    have hRip11 : s.rip = 11 := by
      rcases hRel with ⟨_, _, _, _, _, _, _, _, _, _, _, hStage⟩
      have hNe0 : (idx == 0) = false := by cases idx with | zero => omega | succ _ => rfl
      simp only [hNe0, Bool.false_eq_true, ↓reduceIte, hLt] at hStage
      exact hStage.1
    obtain ⟨s1, hCut1, hRel1⟩ := montLoopRel_body_step rsp0 exitPc bound idx s ms hLt hRel
    unfold runTableCuts at hRun
    rw [hCut1] at hRun
    dsimp only at hRun
    cases hTail : runTableCuts montBodyCut rem s1 with
    | none => rw [hTail] at hRun; cases hRun
    | some pTail =>
      rcases pTail with ⟨s2, tr2⟩
      rw [hTail] at hRun
      injection hRun with hEq
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      have hStep1 : runTracedSteps (x86ElfTable s2nMontmulSliced.bytes) 18 s =
          some (s1, if idx == 0 then montPrologueObs ++ montBodyObs else montBodyObs) := by
        unfold montBodyCut at hCut1
        rw [hRip11] at hCut1
        exact hCut1
      have hStepRest := runTableCuts_mont_tail_eq_traced rsp0 exitPc bound rem (idx + 1)
        s1 s2 (montLoopSpecStep ms) tr2 (by omega) (by omega) hRel1 hTail
      have hComb := runTracedSteps_append (x86ElfTable s2nMontmulSliced.bytes) 18 (18 * rem)
        s s1 s2 _ tr2 hStep1 hStepRest
      rw [show 18 * (rem + 1) = 18 + 18 * rem by omega]
      exact hComb

private theorem runTableCuts_mont_full_eq_traced (rsp0 : UInt64) (exitPc k : Nat)
    (s₀ sLoopEnd : X86MachineState) (m₀ : MontLoopSpecState) (trLoop : List (IsaStepObs Nat))
    (hRel : montLoopRel rsp0 exitPc (k + 1) 0 s₀ m₀)
    (hRun : runTableCuts montBodyCut (k + 1) s₀ = some (sLoopEnd, trLoop)) :
    runTracedSteps (x86ElfTable s2nMontmulSliced.bytes) (4 + 18 * (k + 1)) s₀ = some (sLoopEnd, trLoop) := by
  have hRip0 : s₀.rip = 0 := by
    rcases hRel with ⟨_, _, _, _, _, _, _, _, _, _, _, hStage⟩
    simp only [beq_self_eq_true, ↓reduceIte] at hStage
    exact hStage.1
  obtain ⟨s1, hCut1, hRel1⟩ := montLoopRel_body_step rsp0 exitPc (k + 1) 0 s₀ m₀ (by omega) hRel
  unfold runTableCuts at hRun
  rw [hCut1] at hRun
  dsimp only at hRun
  cases hTail : runTableCuts montBodyCut k s1 with
  | none => rw [hTail] at hRun; cases hRun
  | some pTail =>
    rcases pTail with ⟨s2, tr2⟩
    rw [hTail] at hRun
    injection hRun with hEq
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    have hStep0 : runTracedSteps (x86ElfTable s2nMontmulSliced.bytes) 22 s₀ =
        some (s1, montPrologueObs ++ montBodyObs) := by
      unfold montBodyCut at hCut1
      rw [hRip0] at hCut1
      exact hCut1
    have hStepRest := runTableCuts_mont_tail_eq_traced rsp0 exitPc (k + 1) k 1
      s1 s2 (montLoopSpecStep m₀) tr2 (by decide) (by omega) hRel1 hTail
    have hComb := runTracedSteps_append (x86ElfTable s2nMontmulSliced.bytes) 22 (18 * k)
      s₀ s1 s2 _ tr2 hStep0 hStepRest
    rw [show 4 + 18 * (k + 1) = 22 + 18 * k by omega]
    exact hComb

private theorem loopReturn_saved (s : X86MachineState) (saved : Fin 16 → UInt64)
    (h : ∀ r : Fin 16, r = 3 ∨ r = 5 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 → s.gpr r = saved r) :
    ∀ r, r ∈ sysvAmd64Cc.calleeSaved →
    (encodeX86State (loopReturn s)).regs r = saved (match r with | .gpr i => i | _ => 0) := by
  intro r hr
  simp only [sysvAmd64Cc, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h 3 (by decide)
  · exact h 5 (by decide)
  · exact h 12 (by decide)
  · exact h 13 (by decide)
  · exact h 14 (by decide)
  · exact h 15 (by decide)

private theorem loopReturn_wipe (s : X86MachineState) (r : X86ElfReg)
    (hr : r ∈ sysvAmd64Cc.scratchZero) : (encodeX86State (loopReturn s)).regs r = 0 := by
  rcases List.mem_append.mp hr with hGpr | hYmm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hGpr
    rcases hGpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · obtain ⟨i, _, hl⟩ := List.mem_flatMap.mp hYmm
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hl
    rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl

/-- **Unrestricted `Aurora.Lift.TableLoopCert` for `"aurora_s2n_montmul_x86_64"` (`s2nMontmulLoopCert`):**
Covers **both** `n = 0` (`JZ +74` early exit, 14 steps) and ALL `n = k + 1 < 2^64` (prologue +
`n` iterations of `MULX`/`ADCX`/`ADOX`/`SUB`/`SBB`/`CMOVB`/`DEC`/`JNZ` + epilogue, `14 + 18 * n`
steps), directly over the sliced ELF64 `.text` bytes `s2nMontmulSliced.bytes`! -/
@[expose] def s2nMontmulLoopCert (rsp0 : UInt64) (exitPc : Nat) :
    TableLoopCert X86MachineState MontLoopSpecState Nat
      (fun trips s => runTracedSteps (x86ElfTable s2nMontmulSliced.bytes) (montStepCount trips) s)
      montBodyCut
      montLoopSpecStep
      (fun _ sF ms =>
        sF.halted = true ∧
        sF.rip = exitPc ∧
        sF.gpr 0 = ms.acc ∧
        sF.gpr 4 = rsp0 + 8 ∧
        sF.mem = ms.initMem ∧
        (∀ r, r ∈ sysvAmd64Cc.calleeSaved → (encodeX86State sF).regs r = ms.initCallee (match r with | .gpr i => i | _ => 0)) ∧
        (∀ r, r ∈ sysvAmd64Cc.scratchZero → (encodeX86State sF).regs r = 0)) where
  zeroSched   := montPrologueObs ++ montEpilogueObs rsp0
  entrySched  := []
  bodySched   := fun i => if i == 0 then montPrologueObs ++ montBodyObs else montBodyObs
  exitSched   := montEpilogueObs rsp0
  zeroClean   := rfl
  entryClean  := rfl
  bodyClean   := fun i => by cases i <;> rfl
  exitClean   := rfl
  LoopRel     := montLoopRel rsp0 exitPc
  zero_cut := by
    intro s₀ m₀ hRel
    rcases hRel with ⟨hsp, _, _, _, hMemEq, hG4, hRetPc, _, _, hRcx, hCallee, hStage⟩
    simp only [beq_self_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at hStage
    rcases hStage with ⟨hRip0, hG7, _, hMeter⟩
    have hRcx0 : (s₀.gpr 1 == 0) = true := by rw [hRcx]; rfl
    have hPro := s2nMontmul_prologue_steps s₀ hRip0 (by omega)
    rw [hRcx0] at hPro
    dsimp only [↓reduceIte] at hPro
    let entry : X86MachineState := { s₀ with gpr := setFin16 (setFin16 s₀.gpr 9 (s₀.gpr 2)) 0 (s₀.gpr 7), cf := false, ofFlag := false, zf := true, rip := 85, meter := s₀.meter - 4 }
    have esp : entry.gpr 4 = rsp0 := hG4
    have hEpi := run_wipe_epilogue entry rfl (by dsimp only [entry]; omega) (by rw [esp]; exact hsp)
    have hFull := runTracedSteps_append (x86ElfTable s2nMontmulCode) 4 10 s₀ _ _ _ _ hPro hEpi
    refine ⟨loopReturn entry, ?_, rfl, ?_, ?_, ?_, hMemEq, ?_, ?_⟩
    · rw [esp] at hFull
      exact hFull
    · change (readMem64 s₀.mem (UInt64.ofNat (s₀.gpr 4).toNat)).toNat = exitPc
      rw [hG4]; exact hRetPc
    · exact hG7
    · exact congrArg (· + 8) hG4
    · apply loopReturn_saved
      intro r hr
      refine Eq.trans ?_ (hCallee r hr)
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · exact loopReturn_wipe entry
  pos_entry := by
    intro k s₀ m₀ hRel
    refine ⟨s₀, hRel, ?_⟩
    intro sLoopEnd trLoop hLoopRun hRelEnd
    have hLoopTraced := runTableCuts_mont_full_eq_traced rsp0 exitPc k s₀ sLoopEnd m₀ trLoop hRel hLoopRun
    rcases hRelEnd with ⟨hsp, _, _, _, hMemE, hG4_E, hRetE, _, _, _, hCalleeE, hStageE⟩
    have hNe0 : (k + 1 == 0) = false := rfl
    have hNotLt : ¬ (k + 1 < k + 1) := Nat.lt_irrefl _
    simp only [hNe0, Bool.false_eq_true, ↓reduceIte, hNotLt] at hStageE
    rcases hStageE with ⟨hRip85, hAccE, _, hMeterE⟩
    have hEpi := run_wipe_epilogue sLoopEnd hRip85 hMeterE (by rw [hG4_E]; exact hsp)
    have hComb := runTracedSteps_append (x86ElfTable s2nMontmulCode) (4 + 18 * (k + 1)) 10
      s₀ sLoopEnd _ trLoop _ hLoopTraced hEpi
    have hStepsEq : montStepCount (k + 1) = (4 + 18 * (k + 1)) + 10 := by
      unfold montStepCount; omega
    refine ⟨loopReturn sLoopEnd, ?_, rfl, ?_, ?_, ?_, hMemE, ?_, ?_⟩
    · rw [hStepsEq, List.nil_append]
      rw [hG4_E] at hComb
      exact hComb
    · change (readMem64 sLoopEnd.mem (UInt64.ofNat (sLoopEnd.gpr 4).toNat)).toNat = exitPc
      rw [hG4_E]; exact hRetE
    · exact hAccE
    · exact congrArg (· + 8) hG4_E
    · exact loopReturn_saved sLoopEnd _ hCalleeE
    · exact loopReturn_wipe sLoopEnd
  pos_body := fun bound i s ms hLt hRel =>
    montLoopRel_body_step rsp0 exitPc bound i s ms hLt hRel

private theorem totalObsAccesses_loopSchedule_zero :
    (rem idx : Nat) →
    totalObsAccesses
      (loopObsSchedule (fun i => if i == 0 then montPrologueObs ++ montBodyObs else montBodyObs) rem idx) = 0
  | 0, _ => rfl
  | rem + 1, idx => by
    unfold loopObsSchedule
    rw [totalObsAccesses_append, totalObsAccesses_loopSchedule_zero rem (idx + 1), Nat.add_zero]
    cases idx <;> rfl

private theorem totalObsCommits_loopSchedule_zero :
    (rem idx : Nat) →
    totalObsCommits
      (loopObsSchedule (fun i => if i == 0 then montPrologueObs ++ montBodyObs else montBodyObs) rem idx) = 0
  | 0, _ => rfl
  | rem + 1, idx => by
    unfold loopObsSchedule
    rw [totalObsCommits_append, totalObsCommits_loopSchedule_zero rem (idx + 1), Nat.add_zero]
    cases idx <;> rfl

private theorem mont_schedule_cost (rsp0 : UInt64) (exitPc n : Nat) :
    let cert := s2nMontmulLoopCert rsp0 exitPc
    let tr := fullLoopSchedule cert.zeroSched cert.entrySched cert.bodySched cert.exitSched n
    totalObsAccesses tr = 1 ∧ totalObsCommits tr = 0 := by
  cases n with
  | zero =>
    dsimp only [fullLoopSchedule, s2nMontmulLoopCert, montPrologueObs, montEpilogueObs]
    rw [(silent_counts _ _).1, (silent_counts _ _).2, (silent_counts _ _).1, (silent_counts _ _).2]
    exact ⟨rfl, rfl⟩
  | succ k =>
    dsimp only [fullLoopSchedule, s2nMontmulLoopCert]
    rw [List.nil_append, totalObsAccesses_append, totalObsCommits_append,
      totalObsAccesses_loopSchedule_zero (k + 1) 0, totalObsCommits_loopSchedule_zero (k + 1) 0]
    unfold montEpilogueObs
    rw [(silent_counts _ _).1, (silent_counts _ _).2]
    exact ⟨rfl, rfl⟩

/-- `@Hid` input semantic type for `"aurora_s2n_montmul_x86_64"`:
relates arbitrary distinct secret tuples `(a₁, b₁, m₁, mNegInv₁)` and `(a₂, b₂, m₂, mNegInv₂)`
with public loop count `n < 2^64` in `rcx`, a valid public return slot at `rsp0`, return address `exitPc`, and meter
`14 + 18 * n ≤ meter`. -/
@[expose] def s2nMontmulInSpec (a₁ b₁ m₁ mInv₁ a₂ b₂ m₂ mInv₂ rsp0 : UInt64)
    (n exitPc : Nat) (cellTag : ByteArray) : SemTypeSpec x86ElfSig.Val where
  fipGrade := .uniq
  secrecy  := .hid
  ViewRel  := fun Δ v₁ v₂ =>
    Δ = .exclLeaf (.anchoredCell cellTag) ∧
    stackOk rsp0 = true ∧ n < 2 ^ 64 ∧
    montStepCount n ≤ v₁.meter ∧ montStepCount n ≤ v₂.meter ∧
    v₁.regs (.gpr 7) = a₁ ∧ v₁.regs (.gpr 6) = b₁ ∧ v₁.regs (.gpr 2) = m₁ ∧ v₁.regs (.gpr 8) = mInv₁ ∧
    v₂.regs (.gpr 7) = a₂ ∧ v₂.regs (.gpr 6) = b₂ ∧ v₂.regs (.gpr 2) = m₂ ∧ v₂.regs (.gpr 8) = mInv₂ ∧
    v₁.regs (.gpr 1) = UInt64.ofNat n ∧ v₂.regs (.gpr 1) = UInt64.ofNat n ∧
    v₁.regs (.gpr 4) = rsp0 ∧ v₂.regs (.gpr 4) = rsp0 ∧
    (readMem64 v₁.mem (UInt64.ofNat rsp0.toNat)).toNat = exitPc ∧
    (readMem64 v₂.mem (UInt64.ofNat rsp0.toNat)).toNat = exitPc
  pub_agrees := by intro h; cases h
  closure_lock_sound := by
    rintro (h | h) <;> cases h

/-- `@Hid` output semantic type for `"aurora_s2n_montmul_x86_64"`:
certifies both executions halt with `rax = iterSpec (montStepSpec _ bᵢ mᵢ mInvᵢ) n aᵢ`,
popped `rsp = rsp0 + 8`, and `flagHalted = 1`. -/
@[expose] def s2nMontmulOutSpec (a₁ b₁ m₁ mInv₁ a₂ b₂ m₂ mInv₂ rsp0 : UInt64)
    (n : Nat) (cellTag : ByteArray) : SemTypeSpec x86ElfSig.Val where
  fipGrade := .uniq
  secrecy  := .hid
  ViewRel  := fun Δ v₁ v₂ =>
    Δ = .exclLeaf (.anchoredCell cellTag) ∧
    v₁.regs (.gpr 0) = iterSpec (fun x => montStepSpec x b₁ m₁ mInv₁) n a₁ ∧
    v₂.regs (.gpr 0) = iterSpec (fun x => montStepSpec x b₂ m₂ mInv₂) n a₂ ∧
    v₁.regs (.gpr 4) = rsp0 + 8 ∧ v₂.regs (.gpr 4) = rsp0 + 8 ∧
    v₁.regs .flagHalted = 1 ∧ v₂.regs .flagHalted = 1
  pub_agrees := by intro h; cases h
  closure_lock_sound := by
    rintro (h | h) <;> cases h

/-- **ELF64 Aurora BMI2/ADX Montgomery Semantic Membership (`elf_x86_s2n_montmul_inhabits_semFn`):**
Lifts `s2nMontmulLoopCert` directly via **`Aurora.Link.sydtv_cert_inhabits_semFn`** to prove the
real 113-byte `.text` slice `"aurora_s2n_montmul_x86_64"` from `verifiedCryptoElf64Image` inhabits
**`Aurora.Link.InhabitsSemFn`** at `@Hid` secrecy for **all** `n < 2^64` (both `n = 0` and `n > 0`),
with `AllObsClean`, secret-independent `IsaStepObs` trace, System-V AMD64 callee-saved & memory
frame preservation, full volatile GPR + `VZEROALL` zeroization, and exact `WcetBudget`. -/
theorem elf_x86_s2n_montmul_inhabits_semFn
    (a₁ b₁ m₁ mInv₁ a₂ b₂ m₂ mInv₂ rsp0 : UInt64)
    (n exitPc : Nat) (cellTag : ByteArray) :
    InhabitsSemFn (x86ElfTable s2nMontmulSliced.bytes) sysvAmd64Cc 0 exitPc
      True
      (s2nMontmulInSpec a₁ b₁ m₁ mInv₁ a₂ b₂ m₂ mInv₂ rsp0 n exitPc cellTag)
      (s2nMontmulOutSpec a₁ b₁ m₁ mInv₁ a₂ b₂ m₂ mInv₂ rsp0 n cellTag)
      { maxSteps := montStepCount n, maxMemAccesses := 1, maxCoins := 0 } := by
  refine sydtv_cert_inhabits_semFn
    (x86ElfTable s2nMontmulSliced.bytes) sysvAmd64Cc 0 exitPc n montStepCount
    montBodyCut montLoopSpecStep _
    (s2nMontmulLoopCert rsp0 exitPc)
    True
    (s2nMontmulInSpec a₁ b₁ m₁ mInv₁ a₂ b₂ m₂ mInv₂ rsp0 n exitPc cellTag)
    (s2nMontmulOutSpec a₁ b₁ m₁ mInv₁ a₂ b₂ m₂ mInv₂ rsp0 n cellTag)
    { maxSteps := montStepCount n, maxMemAccesses := 1, maxCoins := 0 }
    rfl
    (Nat.le_refl _)
    (Nat.le_of_eq (mont_schedule_cost rsp0 exitPc n).1)
    (Nat.le_of_eq (mont_schedule_cost rsp0 exitPc n).2)
    ?_
  intro s₁ s₂ Δ_in _ hPc₁ hPc₂ hIn
  rcases hIn with ⟨hΔ, hsp, hNLt, hM₁, hM₂, hA₁, hB₁, hMod₁, hInv₁, hA₂, hB₂, hMod₂, hInv₂,
    hRcx₁, hRcx₂, hRsp₁, hRsp₂, hRet₁, hRet₂⟩
  change s₁.rip = 0 at hPc₁; change s₂.rip = 0 at hPc₂
  let ms₁ : MontLoopSpecState :=
    { acc := a₁, b := b₁, m := m₁, mNegInv := mInv₁,
      initMem := s₁.mem, initRsp := rsp0, initCallee := s₁.gpr }
  let ms₂ : MontLoopSpecState :=
    { acc := a₂, b := b₂, m := m₂, mNegInv := mInv₂,
      initMem := s₂.mem, initRsp := rsp0, initCallee := s₂.gpr }
  have hL₁ : (s2nMontmulLoopCert rsp0 exitPc).LoopRel n 0 s₁ ms₁ := by
    refine ⟨hsp, hNLt, Nat.zero_le n, rfl, rfl, hRsp₁, hRet₁, hB₁, hInv₁, ?_, fun _ _ => rfl, ?_⟩
    · rw [Nat.sub_zero]; exact hRcx₁
    · simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨hPc₁, hA₁, hMod₁, hM₁⟩
  have hL₂ : (s2nMontmulLoopCert rsp0 exitPc).LoopRel n 0 s₂ ms₂ := by
    refine ⟨hsp, hNLt, Nat.zero_le n, rfl, rfl, hRsp₂, hRet₂, hB₂, hInv₂, ?_, fun _ _ => rfl, ?_⟩
    · rw [Nat.sub_zero]; exact hRcx₂
    · simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨hPc₂, hA₂, hMod₂, hM₂⟩
  refine ⟨ms₁, ms₂, hL₁, hL₂, ?_⟩
  intro s₁' s₂' Δ_frame Δ_tot hSplit _ hPost₁ hPost₂
  rcases hPost₁ with ⟨hHalt₁, hRip₁, hRax₁, hRsp1', hMem₁, hCallee₁, hScratch₁⟩
  rcases hPost₂ with ⟨hHalt₂, hRip₂, hRax₂, hRsp2', hMem₂, hCallee₂, hScratch₂⟩
  rw [iterSpec_montLoopSpecStep] at hRax₁ hRax₂ hCallee₁ hCallee₂ hMem₁ hMem₂
  dsimp only [ms₁, ms₂] at hRax₁ hRax₂ hCallee₁ hCallee₂ hMem₁ hMem₂
  refine ⟨hRip₁, hRip₂, hMem₁, hMem₂, ⟨Δ_in, Δ_tot, hSplit, ?_⟩, ?_, ?_⟩
  · refine ⟨hΔ, hRax₁, hRax₂, hRsp1', hRsp2', ?_, ?_⟩
    · change (if s₁'.halted then (1 : UInt64) else 0) = 1; rw [hHalt₁]; rfl
    · change (if s₂'.halted then (1 : UInt64) else 0) = 1; rw [hHalt₂]; rfl
  · intro r hr
    have pair := And.intro (hCallee₁ r hr) (hCallee₂ r hr)
    cases r with
    | gpr _ => exact pair
    | _ => simp [sysvAmd64Cc] at hr
  · intro r hr
    exact ⟨hScratch₁ r hr, hScratch₂ r hr⟩

/-! ## Example with two iterations -/

/-- Concrete initial x86-64 state at `rip = 0` with Goldilocks prime modulus, `rsp = 0x1000`,
return address `0x4000`, and `n = 2` iterations. -/
@[expose] def witnessMontInitState : X86MachineState where
  gpr    := fun i =>
    match i.val with
    | 1 => 2                  -- rcx = n = 2
    | 2 => 0xffffffff00000001 -- rdx = Goldilocks prime p
    | 4 => 0x1000             -- rsp = 0x1000
    | 6 => 7                  -- rsi = b = 7
    | 7 => 5                  -- rdi = a = 5
    | 8 => 0xfffffffeffffffff -- r8  = -p^{-1} mod 2^64
    | _ => 0
  ymm    := fun _ => Ymm256.zero
  cf     := false
  ofFlag := false
  zf     := false
  mem    := writeMem64 (fun _ => 0) 0x1000 0x4000
  rip    := 0
  halted := false
  meter  := 64

/-- Closed zero-premise Gate-4 witness establishing `montLoopRel` (and `s2nMontmulLoopCert.LoopRel`)
and `MontgomeryModSpec` on concrete Goldilocks inputs (`n = 2`). -/
theorem verifiedElfMount_predicates_witnessed :
    MontgomeryModSpec 0xffffffff00000001 0xfffffffeffffffff ∧
    montLoopRel 0x1000 0x4000 2 0 witnessMontInitState
      { acc := 5, b := 7, m := 0xffffffff00000001, mNegInv := 0xfffffffeffffffff,
        initMem := witnessMontInitState.mem, initRsp := 0x1000,
        initCallee := witnessMontInitState.gpr } := by
  refine ⟨montgomeryModSpec_goldilocks_witness, ?_⟩
  refine ⟨rfl, by decide, by decide, rfl, rfl, rfl, by decide, rfl, rfl, rfl, fun _ _ => rfl, ?_⟩
  simp only [beq_self_eq_true, ↓reduceIte]
  exact ⟨rfl, rfl, rfl, by decide⟩

/-- Every public word count, including zero, admits two independent secret
operand tuples at the exact meter bound with the same valid return slot. -/
theorem s2nMontmulInSpec_witness (n a b m inv a' b' m' inv' : UInt64) (tag : ByteArray) :
    let init := fun (x y p q : UInt64) =>
      { witnessMontInitState with
        meter := montStepCount n.toNat,
        gpr := fun i => match i.val with
          | 1 => UInt64.ofNat n.toNat
          | 2 => p
          | 4 => 0x1000
          | 6 => y
          | 7 => x
          | 8 => q
          | _ => 0 }
    (s2nMontmulInSpec a b m inv a' b' m' inv' 0x1000 n.toNat 0x4000 tag).ViewRel
      (.exclLeaf (.anchoredCell tag)) (encodeX86State (init a b m inv))
      (encodeX86State (init a' b' m' inv')) := by
  have ret : (readMem64 witnessMontInitState.mem 0x1000).toNat = 0x4000 := by decide
  exact ⟨rfl, rfl, n.toNat_lt, Nat.le_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ret, ret⟩

end Aurora.Mounts.VerifiedElfMount
