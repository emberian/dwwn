module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.VerifiedElfMount.Montmul1x

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 990000

public section

namespace Aurora.Mounts.VerifiedElfMount

open Aurora.Core
open Aurora.Core.Umem
open Aurora.Core.Syntax
open Aurora.Lift
open Aurora.Link

/-! ## 7. Two-word coarsely integrated operand scanning (CIOS)

The four accumulator words below are RAX, RCX, R8, R9 in increasing order.
The extra word holds both outgoing carry chains until the word shift. -/

abbrev MontAcc := UInt64 × UInt64 × UInt64 × UInt64

@[expose] def value4 (t : MontAcc) : Nat :=
  t.1.toNat + 18446744073709551616 * (t.2.1.toNat + 18446744073709551616 * (t.2.2.1.toNat + 18446744073709551616 * t.2.2.2.toNat))

@[expose] def limb0 (x : BitVec 128) := UInt64.ofNat x.toNat
@[expose] def limb1 (x : BitVec 128) := UInt64.ofNat (x.toNat / 18446744073709551616)

private theorem limbs (x : BitVec 128) :
    (limb0 x).toNat + 18446744073709551616 * (limb1 x).toNat = x.toNat := by
  have hx : x.toNat < 18446744073709551616 * 18446744073709551616 := x.isLt
  change x.toNat % 18446744073709551616 + 18446744073709551616 * (x.toNat / 18446744073709551616 % 18446744073709551616) = x.toNat
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hx), Nat.mod_add_div]

-- Low products enter on CF, high products on OF. The top two ADCs
-- propagate into word three even when word two has already wrapped.
@[expose] def addMul (t : MontAcc) (d x y : UInt64) : MontAcc :=
  let c0 := adcWord t.1 (mulLo64 d x) false
  let o1 := adcWord t.2.1 (mulHi64 d x) false
  let c1 := adcWord o1.1 (mulLo64 d y) c0.2
  let o2 := adcWord t.2.2.1 (mulHi64 d y) o1.2
  let c2 := adcWord o2.1 0 c1.2
  let o3 := adcWord t.2.2.2 0 o2.2
  let c3 := adcWord o3.1 0 c2.2
  (c0.1, c1.1, c2.1, c3.1)

private theorem addMul_exact (t : MontAcc) (d x y : UInt64)
    (bound : value4 t + d.toNat * (x.toNat + 18446744073709551616 * y.toNat) < 18446744073709551616^4) :
    value4 (addMul t d x y) = value4 t + d.toNat * (x.toNat + 18446744073709551616 * y.toNat) := by
  have p := mul_balance d x
  have q := mul_balance d y
  have c0 := adc_balance t.1 (mulLo64 d x) false
  have o1 := adc_balance t.2.1 (mulHi64 d x) false
  have c1 := adc_balance (adcWord t.2.1 (mulHi64 d x) false).1 (mulLo64 d y)
    (adcWord t.1 (mulLo64 d x) false).2
  have o2 := adc_balance t.2.2.1 (mulHi64 d y) (adcWord t.2.1 (mulHi64 d x) false).2
  let cf := (adcWord (adcWord t.2.1 (mulHi64 d x) false).1 (mulLo64 d y)
    (adcWord t.1 (mulLo64 d x) false).2).2
  let v := adcWord t.2.2.1 (mulHi64 d y) (adcWord t.2.1 (mulHi64 d x) false).2
  have c2 := adc_balance v.1 0 cf
  have o3 := adc_balance t.2.2.2 0 v.2
  have c3 := adc_balance (adcWord t.2.2.2 0 v.2).1 0 (adcWord v.1 0 cf).2
  rw [Nat.mul_add, Nat.mul_left_comm d.toNat 18446744073709551616] at bound ⊢
  dsimp only [value4, addMul, cf, v] at *
  have f0 : false.toNat = 0 := rfl
  have w0 : (0 : UInt64).toNat = 0 := rfl
  omega

@[expose] def ciosRoundWords (t : MontAcc) (a₀ a₁ m₀ m₁ inv d : UInt64) : MontAcc :=
  let p := addMul t d a₀ a₁
  let q := mulLo64 p.1 inv
  let v := addMul p q m₀ m₁
  (v.2.1, v.2.2.1, v.2.2.2, 0)

@[expose] def ciosRound (t : MontAcc) (a m : BitVec 128) (inv d : UInt64) : MontAcc :=
  ciosRoundWords t (limb0 a) (limb1 a) (limb0 m) (limb1 m) inv d

@[expose] def ciosFinishWords (t : MontAcc) (m₀ m₁ : UInt64) : UInt64 × UInt64 :=
  let lo := sbbWord t.1 m₀ false
  let hi := sbbWord t.2.1 m₁ lo.2
  let borrow := (sbbWord t.2.2.1 0 hi.2).2
  (if borrow then t.1 else lo.1, if borrow then t.2.1 else hi.1)

@[expose] def ciosFinish (t : MontAcc) (m : BitVec 128) : UInt64 × UInt64 :=
  ciosFinishWords t (limb0 m) (limb1 m)

@[expose] def pack128 (lo hi : UInt64) : BitVec 128 :=
  BitVec.ofNat 128 (lo.toNat + 18446744073709551616 * hi.toNat)

private theorem pack128_nat (lo hi : UInt64) :
    (pack128 lo hi).toNat = lo.toNat + 18446744073709551616 * hi.toNat := by
  have hl := lo.toNat_lt
  have hh := hi.toNat_lt
  exact Nat.mod_eq_of_lt (by omega : lo.toNat + 18446744073709551616 * hi.toNat < 2^128)

/-- Register result for two unrolled CIOS rounds, including the 129th-bit comparison. -/
@[expose] def montmul2 (a b m : BitVec 128) (inv : UInt64) : BitVec 128 :=
  let t := ciosRound (0,0,0,0) a m inv (limb0 b)
  let u := ciosRound t a m inv (limb1 b)
  let z := ciosFinish u m
  pack128 z.1 z.2

private theorem round_exact (t : MontAcc) (a m : BitVec 128) (inv d : UInt64)
    (hinv : (m.toNat * inv.toNat + 1) % 18446744073709551616 = 0)
    (ht : value4 t < 2 * 18446744073709551616^2) :
    ∃ q : UInt64, value4 (ciosRound t a m inv d) * 18446744073709551616 =
      value4 t + d.toNat * a.toNat + q.toNat * m.toNat ∧
      value4 (ciosRound t a m inv d) < 2 * 18446744073709551616^2 := by
  let p := addMul t d (limb0 a) (limb1 a)
  let q := mulLo64 p.1 inv
  let v := addMul p q (limb0 m) (limb1 m)
  have prodBound (x : BitVec 128) (r : UInt64) : r.toNat * x.toNat ≤ 18446744073709551616^2 * (18446744073709551616 - 1) := by
    have hx : x.toNat < 18446744073709551616^2 := x.isLt
    have hr := r.toNat_lt
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  have da := prodBound a d
  have qm := prodBound m q
  have hp : value4 p = value4 t + d.toNat * a.toNat := by
    rw [← limbs a]
    exact addMul_exact t d _ _ (by rw [limbs]; omega)
  have hv : value4 v = value4 p + q.toNat * m.toNat := by
    rw [← limbs m]
    exact addMul_exact p q _ _ (by rw [limbs]; omega)
  have hq : q.toNat = value4 p % 18446744073709551616 * inv.toNat % 18446744073709551616 := by
    have hlo : value4 p % 18446744073709551616 = p.1.toNat := by
      unfold value4
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.toNat_lt]
    rw [hlo]
    exact Nat.mod_mod _ _
  have hz : value4 v % 18446744073709551616 = 0 := by
    rw [hv, hq]
    exact low_cancel _ _ inv hinv
  have shift : value4 (ciosRound t a m inv d) * 18446744073709551616 = value4 v := by
    change value4 (v.2.1, v.2.2.1, v.2.2.2, 0) * 18446744073709551616 = value4 v
    have hl := v.1.toNat_lt
    have w0 : (0 : UInt64).toNat = 0 := rfl
    dsimp only [value4] at hz ⊢
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl] at hz
    omega
  exact ⟨q, by rw [shift, hv, hp], by omega⟩

private theorem finish_exact (t : MontAcc) (m : BitVec 128)
    (bound : value4 t < 18446744073709551616^2 + m.toNat) :
    (pack128 (ciosFinish t m).1 (ciosFinish t m).2).toNat =
      if value4 t < m.toNat then value4 t else value4 t - m.toNat := by
  let lo := sbbWord t.1 (limb0 m) false
  let hi := sbbWord t.2.1 (limb1 m) lo.2
  let last := sbbWord t.2.2.1 0 hi.2
  have h0 := sbb_balance t.1 (limb0 m) false
  have h1 := sbb_balance t.2.1 (limb1 m) lo.2
  have h2 := sbb_balance t.2.2.1 0 hi.2
  have h3 := last.1.toNat_lt
  have hm := limbs m
  have mb : m.toNat < 18446744073709551616^2 := m.isLt
  have b0 := lo.1.toNat_lt
  have b1 := hi.1.toNat_lt
  have b2 := t.1.toNat_lt
  have b3 := t.2.1.toNat_lt
  rw [pack128_nat]
  change (if last.2 then t.1 else lo.1).toNat +
      18446744073709551616 * (if last.2 then t.2.1 else hi.1).toNat = _
  change lo.1.toNat + (limb0 m).toNat + 0 = t.1.toNat + 18446744073709551616 * lo.2.toNat at h0
  change hi.1.toNat + (limb1 m).toNat + lo.2.toNat = t.2.1.toNat + 18446744073709551616 * hi.2.toNat at h1
  change last.1.toNat + 0 + hi.2.toNat = t.2.2.1.toNat + 18446744073709551616 * last.2.toNat at h2
  unfold value4 at bound ⊢
  have f0 : false.toNat = 0 := rfl
  have f1 : true.toNat = 1 := rfl
  cases h : last.2 <;> rw [h] at h2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    split <;> omega

theorem montmul2_correct (a b m : BitVec 128) (inv : UInt64)
    (hinv : (m.toNat * inv.toNat + 1) % 2^64 = 0) :
    ((montmul2 a b m inv).toNat * 2^128) % m.toNat = (a.toNat * b.toNat) % m.toNat ∧
    (a.toNat < m.toNat ∧ b.toNat < m.toNat → (montmul2 a b m inv).toNat < m.toNat) := by
  let t := ciosRound (0,0,0,0) a m inv (limb0 b)
  let u := ciosRound t a m inv (limb1 b)
  obtain ⟨q, hq, ht⟩ := round_exact (0,0,0,0) a m inv (limb0 b) hinv (by decide)
  obtain ⟨r, hr, _⟩ := round_exact t a m inv (limb1 b) hinv ht
  let Q := q.toNat + 18446744073709551616 * r.toNat
  have hQ : Q < 18446744073709551616^2 := by
    have h := q.toNat_lt
    have k := r.toNat_lt
    unfold Q; omega
  have main : value4 u * 2^128 = a.toNat * b.toNat + Q * m.toNat := by
    have hz : value4 (0,0,0,0) = 0 := rfl
    rw [hz, Nat.zero_add] at hq
    rw [Nat.mul_comm a.toNat, ← limbs b, Nat.add_mul, Nat.mul_assoc 18446744073709551616,
      show Q = q.toNat + 18446744073709551616 * r.toNat from rfl, Nat.add_mul, Nat.mul_assoc 18446744073709551616]
    change value4 t * 18446744073709551616 = _ at hq
    change value4 u * 18446744073709551616 = value4 t +
      (limb1 b).toNat * a.toNat + r.toNat * m.toNat at hr
    rw [show (2:Nat)^128 = 18446744073709551616 * 18446744073709551616 from rfl,
        ← Nat.mul_assoc (value4 u), hr, Nat.add_mul, Nat.add_mul, hq]
    ac_rfl
  have qm : Q * m.toNat ≤ 2^128 * m.toNat := Nat.mul_le_mul_right _ (Nat.le_of_lt hQ)
  have less (n : Nat) (ha : a.toNat < n) : value4 u < n + m.toNat := by
    have hb : b.toNat < 2^128 := b.isLt
    have hp : a.toNat * b.toNat < n * 2^128 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt hb))
        (Nat.mul_lt_mul_of_pos_right ha (by decide))
    rw [Nat.mul_comm (2^128) m.toNat] at qm
    omega
  have fin : (montmul2 a b m inv).toNat =
      if value4 u < m.toNat then value4 u else value4 u - m.toNat :=
    finish_exact u m (less (2^128) a.isLt)
  rw [fin]
  constructor
  · have red : (value4 u * 2^128) % m.toNat = (a.toNat * b.toNat) % m.toNat := by
      rw [main, Nat.add_mul_mod_self_right]
    split
    · exact red
    · rename_i h
      have eq := Nat.sub_add_cancel (Nat.le_of_not_lt h)
      have e := congrArg (fun k => k * 2^128 % m.toNat) eq
      rw [Nat.add_mul, Nat.mul_comm m.toNat, Nat.add_mul_mod_self_right] at e
      exact e.trans red
  · intro h
    have hu := less m.toNat h.1
    split <;> omega

/-- The private register ABI extends SysV with the seventh argument in R10.
    RDX is the high return word. Every other volatile register is wiped. -/
@[expose] def montmul2Cc : CallingConv x86ElfSig :=
  { sysvAmd64Cc with
    scratchZero := [.gpr 1, .gpr 6, .gpr 7, .gpr 8, .gpr 9, .gpr 10, .gpr 11] ++ allYmmLaneRegs }

/- The four blocks follow the assembly macros. Both rounds share one proof.
   No instruction is postulated at a cut. The decoder checks the concatenation. -/
private def ciosSetup : List (X86Instr × Nat) := [
  (.vmovqGprToXmm 0 7, 5), (.vmovqGprToXmm 1 6, 5), (.vmovqGprToXmm 2 2, 5),
  (.vmovqGprToXmm 3 1, 5), (.vmovqGprToXmm 4 8, 5), (.vmovqGprToXmm 5 9, 5),
  (.vmovqGprToXmm 6 10, 5), (.xorRR 0 0, 3), (.xorRR 1 1, 3),
  (.xorRR 8 8, 3), (.xorRR 9 9, 3)]

private def ciosAddMul (lo hi : Fin 16) : List (X86Instr × Nat) := [
  (.xorRR 11 11, 3), (.vmovqXmmToGpr 10 lo, 5), (.mulx 7 6 10, 5),
  (.adcx 0 6, 6), (.adox 1 7, 6), (.vmovqXmmToGpr 10 hi, 5),
  (.mulx 7 6 10, 5), (.adcx 1 6, 6), (.adox 8 7, 6),
  (.adcx 8 11, 6), (.adox 9 11, 6), (.adcx 9 11, 6)]

private def ciosPass (digit : Fin 16) : List (X86Instr × Nat) :=
  [(.vmovqXmmToGpr 2 digit, 5)] ++ ciosAddMul 0 1 ++
  [(.movRR 2 0, 3), (.vmovqXmmToGpr 10 6, 5), (.mulx 7 2 10, 5)] ++
  ciosAddMul 4 5 ++ [(.movRR 0 1, 3), (.movRR 1 8, 3), (.movRR 8 9, 3), (.movRR 9 11, 3)]

private def ciosCleanup : List (X86Instr × Nat) := [
  (.vmovqXmmToGpr 10 4, 5), (.vmovqXmmToGpr 11 5, 5), (.movRR 6 0, 3),
  (.movRR 7 1, 3), (.subRR 0 10, 3), (.sbbRR 1 11, 3),
  (.sbbImm8 8 0, 4), (.cmovb 0 6, 4), (.cmovb 1 7, 4),
  (.movRR 2 1, 3), (.xorRR 7 7, 3), (.xorRR 6 6, 3),
  (.xorRR 1 1, 3), (.xorRR 8 8, 3), (.xorRR 9 9, 3),
  (.xorRR 10 10, 3), (.xorRR 11 11, 3), (.vzeroall, 3)]

private def ciosCore := ciosSetup ++ ciosPass 2 ++ ciosPass 3 ++ ciosCleanup
private def ciosBlock : List (X86Instr × Nat) := ciosCore ++ [(.ret, 1)]

private theorem ciosBlock_valid : fetchBlock s2nMontmul2Code 0 ciosBlock = ciosBlock.map some := by decide +kernel

-- One replay reduction per cut proves both the trace and the complete tuple
-- of live outputs. A fault yields none, so it cannot supply a cut witness.
private theorem readback {α : Type} {pc : Nat} {ops : List (X86Instr × Nat)} {s : X86MachineState}
    {tr : List (IsaStepObs Nat)} (read : X86MachineState → α) (v : α)
    (ok : (replay pc ops s).map (fun p => (p.2, read p.1)) = some (tr, v)) :
    ∃ t, replay pc ops s = some (t, tr) ∧ read t = v := by
  cases h : replay pc ops s with
  | none => rw [h] at ok; cases ok
  | some p =>
    obtain ⟨t, l⟩ := p
    rw [h] at ok
    obtain ⟨rfl, eq⟩ := Prod.mk.inj (Option.some.inj ok)
    exact ⟨t, rfl, eq⟩

private def savedFrame (s : X86MachineState) :=
  (s.gpr 4, s.mem, s.gpr 3, s.gpr 5, s.gpr 12, s.gpr 13, s.gpr 14, s.gpr 15)

private def accRegs (s : X86MachineState) : MontAcc := (s.gpr 0, s.gpr 1, s.gpr 8, s.gpr 9)
private def spills (s : X86MachineState) (i : Fin 16) := (s.ymm i).w0

private def setupTrace : List (IsaStepObs Nat) :=
  [0, 5, 10, 15, 20, 25, 30, 35, 38, 41, 44].map IsaStepObs.silent

private theorem runSetup (s : X86MachineState) (fuel : Nat)
    (hp : s.rip = 0) (hm : s.meter = fuel + 11) :
    ∃ t, replay 0 ciosSetup s = some (t, setupTrace) ∧ t.rip = 47 ∧ t.meter = fuel ∧
      savedFrame t = savedFrame s ∧ accRegs t = (0,0,0,0) ∧
      spills t 0 = s.gpr 7 ∧ spills t 1 = s.gpr 6 ∧ spills t 2 = s.gpr 2 ∧
      spills t 3 = s.gpr 1 ∧ spills t 4 = s.gpr 8 ∧ spills t 5 = s.gpr 9 ∧
      spills t 6 = s.gpr 10 := by
  let read := fun t : X86MachineState =>
    (t.rip, t.meter, savedFrame t, accRegs t, spills t 0, spills t 1, spills t 2,
      spills t 3, spills t 4, spills t 5, spills t 6)
  let expected := (47, fuel, savedFrame s, ((0,0,0,0) : MontAcc), s.gpr 7, s.gpr 6, s.gpr 2,
    s.gpr 1, s.gpr 8, s.gpr 9, s.gpr 10)
  obtain ⟨t, h, e⟩ := readback (pc := 0) (s := s) (ops := ciosSetup) (tr := setupTrace)
    read expected (by
      rcases s with ⟨g, y, cf, ofl, zf, mem, pc, halted, meter⟩
      dsimp only at hp hm
      subst pc meter
      rfl)
  simp only [read, expected, Prod.mk.injEq] at e
  exact ⟨t, h, e⟩

private def passTrace (pc : Nat) : List (IsaStepObs Nat) :=
  [0,5,8,13,18,24,30,35,40,46,52,58,64,70,73,78,83,86,91,96,102,108,113,118,
   124,130,136,142,148,151,154,157].map (fun off => IsaStepObs.silent (pc + off))

-- The digit contribution and low cancellation factor are computed in the
-- first half. The second half adds that multiple of M and shifts by one limb.
private def addHalf (digit : Fin 16) := (ciosPass digit).take 16
private def reduceHalf := (ciosPass 2).drop 16

private theorem runAddHalf (s : X86MachineState) (fuel : Nat) (high : Bool) (digit : Fin 16)
    (hp : s.rip = if high then 207 else 47) (hm : s.meter = fuel + 16) :
    ∃ t, replay s.rip (addHalf digit) s = some (t, (passTrace s.rip).take 16) ∧
      t.rip = s.rip + 83 ∧ t.meter = fuel ∧ savedFrame t = savedFrame s ∧
      spills t = spills s ∧ accRegs t = addMul (accRegs s) (spills s digit) (spills s 0) (spills s 1) ∧
      t.gpr 2 = mulLo64 (t.gpr 0) (spills t 6) := by
  let read := fun t : X86MachineState =>
    (t.rip, t.meter, savedFrame t, spills t, accRegs t, t.gpr 2)
  let v := addMul (accRegs s) (spills s digit) (spills s 0) (spills s 1)
  let expected := (s.rip + 83, fuel, savedFrame s, spills s, v, mulLo64 v.1 (spills s 6))
  obtain ⟨t, h, e⟩ := readback (pc := s.rip) (s := s) (ops := addHalf digit)
      (tr := (passTrace s.rip).take 16) read expected (by
    rcases s with ⟨g, y, cf, ofl, zf, mem, pc, halted, meter⟩
    dsimp only at hp hm
    subst pc meter
    cases high <;> rfl)
  simp only [read, expected, Prod.mk.injEq] at e
  obtain ⟨pc, k, f, sp, a, q⟩ := e
  refine ⟨t, h, pc, k, f, sp, a, ?_⟩
  change t.gpr 2 = mulLo64 (accRegs t).1 (spills t 6)
  rw [a, sp]
  exact q

private theorem runReduceHalf (s : X86MachineState) (fuel : Nat) (high : Bool)
    (hp : s.rip = if high then 290 else 130) (hm : s.meter = fuel + 16) :
    ∃ t, replay s.rip reduceHalf s = some (t, (passTrace (s.rip - 83)).drop 16) ∧
      t.rip = s.rip + 77 ∧ t.meter = fuel ∧ savedFrame t = savedFrame s ∧
      spills t = spills s ∧
      let v := addMul (accRegs s) (s.gpr 2) (spills s 4) (spills s 5)
      accRegs t = (v.2.1, v.2.2.1, v.2.2.2, 0) := by
  let read := fun t : X86MachineState => (t.rip, t.meter, savedFrame t, spills t, accRegs t)
  let v := addMul (accRegs s) (s.gpr 2) (spills s 4) (spills s 5)
  let expected := (s.rip + 77, fuel, savedFrame s, spills s, (v.2.1, v.2.2.1, v.2.2.2, (0:UInt64)))
  obtain ⟨t, h, e⟩ := readback (pc := s.rip) (s := s) (ops := reduceHalf)
      (tr := (passTrace (s.rip - 83)).drop 16) read expected (by
    rcases s with ⟨g, y, cf, ofl, zf, mem, pc, halted, meter⟩
    dsimp only at hp hm
    subst pc meter
    cases high <;> rfl)
  simp only [read, expected, Prod.mk.injEq] at e
  exact ⟨t, h, e⟩

private theorem runPass (s : X86MachineState) (fuel : Nat) (high : Bool) (digit : Fin 16)
    (hp : s.rip = if high then 207 else 47) (hm : s.meter = fuel + 32) :
    ∃ t, replay s.rip (ciosPass digit) s = some (t, passTrace s.rip) ∧
      t.rip = s.rip + 160 ∧ t.meter = fuel ∧ savedFrame t = savedFrame s ∧
      spills t = spills s ∧ accRegs t = ciosRoundWords (accRegs s)
        (spills s 0) (spills s 1) (spills s 4) (spills s 5) (spills s 6) (spills s digit) := by
  obtain ⟨u, hu, pu, fu, ku, su, au, qu⟩ := runAddHalf s (fuel + 16) high digit hp hm
  obtain ⟨t, ht, pt, ft, kt, st, at'⟩ :=
    runReduceHalf u fuel high (by rw [pu, hp]; cases high <;> rfl) fu
  refine ⟨t, ?_, by rw [pt, pu], ft, kt.trans ku, st.trans su, ?_⟩
  · rw [pu, Nat.add_sub_cancel] at ht
    exact replay_append hu ht
  · change u.gpr 2 = mulLo64 (accRegs u).1 (spills u 6) at qu
    rw [qu, su, au] at at'
    exact at'

private def cleanupTrace : List (IsaStepObs Nat) :=
  [367,372,377,380,383,386,389,393,397,401,404,407,410,413,416,419,422,425].map IsaStepObs.silent

private theorem runCleanup (s : X86MachineState) (fuel : Nat)
    (hp : s.rip = 367) (hm : s.meter = fuel + 18) :
    ∃ t, replay 367 ciosCleanup s = some (t, cleanupTrace) ∧ t.rip = 428 ∧ t.meter = fuel ∧
      savedFrame t = savedFrame s ∧
      (t.gpr 0, t.gpr 2) = ciosFinishWords (accRegs s) (spills s 4) (spills s 5) ∧
      t.ymm = (fun _ => Ymm256.zero) ∧ t.gpr 1 = 0 ∧ t.gpr 6 = 0 ∧ t.gpr 7 = 0 ∧
      t.gpr 8 = 0 ∧ t.gpr 9 = 0 ∧ t.gpr 10 = 0 ∧ t.gpr 11 = 0 := by
  let read := fun t : X86MachineState =>
    (t.rip, t.meter, savedFrame t, (t.gpr 0, t.gpr 2), t.ymm, t.gpr 1, t.gpr 6, t.gpr 7,
      t.gpr 8, t.gpr 9, t.gpr 10, t.gpr 11)
  let expected := (428, fuel, savedFrame s, ciosFinishWords (accRegs s) (spills s 4) (spills s 5),
    (fun _ : Fin 16 => Ymm256.zero), (0 : UInt64), (0 : UInt64), (0 : UInt64),
    (0 : UInt64), (0 : UInt64), (0 : UInt64), (0 : UInt64))
  obtain ⟨t, h, e⟩ := readback (pc := 367) (s := s) (ops := ciosCleanup) (tr := cleanupTrace)
    read expected (by
      rcases s with ⟨g, y, cf, ofl, zf, mem, pc, halted, meter⟩
      dsimp only at hp hm
      subst pc meter
      rfl)
  simp only [read, expected, Prod.mk.injEq] at e
  exact ⟨t, h, e⟩

@[expose] def montmul2Schedule (sp : UInt64) : List (IsaStepObs Nat) :=
  [0, 5, 10, 15, 20, 25, 30, 35, 38, 41, 44, 47, 52, 55, 60, 65,
   71, 77, 82, 87, 93, 99, 105, 111, 117, 120, 125, 130, 133, 138, 143, 149,
   155, 160, 165, 171, 177, 183, 189, 195, 198, 201, 204, 207, 212, 215, 220, 225,
   231, 237, 242, 247, 253, 259, 265, 271, 277, 280, 285, 290, 293, 298, 303, 309,
   315, 320, 325, 331, 337, 343, 349, 355, 358, 361, 364, 367, 372, 377, 380, 383,
   386, 389, 393, 397, 401, 404, 407, 410, 413, 416, 419, 422, 425].map IsaStepObs.silent ++
    [{ pc := 428, memAccesses := [(sp.toNat, 8)], isDoitSafe := true, specCapSafe := true }]

@[expose] def ciosCoreSchedule := (montmul2Schedule 0).take 93

/-- The common 93-instruction prefix, before the caller chooses its return sequence. -/
private theorem ciosCore_run (s : X86MachineState) (a b m : BitVec 128) (inv : UInt64)
    (hp : s.rip = 0) (hm : 93 ≤ s.meter)
    (a0 : s.gpr 7 = limb0 a) (a1 : s.gpr 6 = limb1 a)
    (b0 : s.gpr 2 = limb0 b) (b1 : s.gpr 1 = limb1 b)
    (m0 : s.gpr 8 = limb0 m) (m1 : s.gpr 9 = limb1 m) (iv : s.gpr 10 = inv) :
    ∃ t : X86MachineState,
      replay 0 ciosCore s = some (t, ciosCoreSchedule) ∧ t.rip = 428 ∧
      t.meter = s.meter - 93 ∧ pack128 (t.gpr 0) (t.gpr 2) = montmul2 a b m inv ∧
      t.gpr 4 = s.gpr 4 ∧ t.mem = s.mem ∧
      (∀ r, r ∈ montmul2Cc.calleeSaved → (encodeX86State t).regs r = (encodeX86State s).regs r) ∧
      (∀ r, r ∈ montmul2Cc.scratchZero → (encodeX86State t).regs r = 0) := by
  let fuel := s.meter - 93
  obtain ⟨x, ex, px, fx, kx, ax, hx0, hx1, hx2, hx3, hx4, hx5, hx6⟩ :=
    runSetup s (fuel + 82) hp (by unfold fuel; omega)
  obtain ⟨y, ey, py, fy, ky, sy, ay⟩ := runPass x (fuel + 50) false 2 px fx
  rw [px] at ey py
  obtain ⟨z, ez, pz, fz, kz, sz, az⟩ := runPass y (fuel + 18) true 3 py fy
  rw [py] at ez pz
  obtain ⟨t, et, pt, ft, kt, out, wz, w1, w6, w7, w8, w9, w10, w11⟩ := runCleanup z fuel pz fz
  have kept := kt.trans (kz.trans (ky.trans kx))
  simp only [savedFrame, Prod.mk.injEq] at kept
  obtain ⟨rsp, mem, r3, r5, r12, r13, r14, r15⟩ := kept
  refine ⟨t, replay_append (replay_append (replay_append ex ey) ez) et, pt, ft, ?_, rsp, mem, ?_, ?_⟩
  · rw [sz, az, sy, ay, ax, hx0, hx1, hx2, hx3, hx4, hx5, hx6, a0, a1, b0, b1, m0, m1, iv] at out
    exact congrArg (fun w : UInt64 × UInt64 => pack128 w.1 w.2) out
  · intro r hr
    simp only [montmul2Cc, sysvAmd64Cc, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact r3
    · exact r5
    · exact r12
    · exact r13
    · exact r14
    · exact r15
  · intro r hr
    rcases List.mem_append.mp hr with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact w1
      · exact w6
      · exact w7
      · exact w8
      · exact w9
      · exact w10
      · exact w11
    · obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp h
      rcases lane_cases l with rfl | rfl | rfl | rfl
      · exact congrArg (fun f : Fin 16 → Ymm256 => (f i).w0) wz
      · exact congrArg (fun f : Fin 16 → Ymm256 => (f i).w1) wz
      · exact congrArg (fun f : Fin 16 → Ymm256 => (f i).w2) wz
      · exact congrArg (fun f : Fin 16 → Ymm256 => (f i).w3) wz

/-- The final RET makes one eight-byte probe at the public stack pointer. -/
theorem montmul2_runTracedSteps (s : X86MachineState) (a b m : BitVec 128) (inv : UInt64)
    (hp : s.rip = 0) (hm : 94 ≤ s.meter)
    (a0 : s.gpr 7 = limb0 a) (a1 : s.gpr 6 = limb1 a)
    (b0 : s.gpr 2 = limb0 b) (b1 : s.gpr 1 = limb1 b)
    (m0 : s.gpr 8 = limb0 m) (m1 : s.gpr 9 = limb1 m) (iv : s.gpr 10 = inv)
    (hsp : stackOk (s.gpr 4) = true) :
    ∃ t : X86MachineState,
      runTracedSteps (x86ElfTable s2nMontmul2Sliced.bytes) 94 s = some (t, montmul2Schedule (s.gpr 4)) ∧
      t.halted = true ∧ t.rip = (readMem64 s.mem (UInt64.ofNat (s.gpr 4).toNat)).toNat ∧
      pack128 (t.gpr 0) (t.gpr 2) = montmul2 a b m inv ∧ t.gpr 4 = s.gpr 4 + 8 ∧
      t.mem = s.mem ∧
      (∀ r, r ∈ montmul2Cc.calleeSaved → (encodeX86State t).regs r = (encodeX86State s).regs r) ∧
      (∀ r, r ∈ montmul2Cc.scratchZero → (encodeX86State t).regs r = 0) := by
  obtain ⟨t, trace, pc, fuel, out, rsp, mem, saved, wipe⟩ :=
    ciosCore_run s a b m inv hp (by omega) a0 a1 b0 b1 m0 m1 iv
  have last := replay_ret (s := t) (fuel := s.meter - 94) pc (by omega) (by rw [rsp]; exact hsp)
  have full := runStraightLineSlice_sound _ _ _ ciosBlock_valid s _ _ (replay_append trace last)
  let u := { t with
    rip := (readMem64 t.mem (UInt64.ofNat (t.gpr 4).toNat)).toNat,
    meter := s.meter - 94, gpr := setFin16 t.gpr 4 (t.gpr 4 + 8), halted := true }
  have run : runTracedSteps (x86ElfTable s2nMontmul2Sliced.bytes) 94 s =
      some (u, montmul2Schedule (t.gpr 4)) := full
  rw [rsp] at run
  refine ⟨u, run, rfl, ?_, out, congrArg (· + 8) rsp, mem, ?_, ?_⟩
  · change (readMem64 t.mem (UInt64.ofNat (t.gpr 4).toNat)).toNat = _
    rw [mem, rsp]
  · intro r hr
    refine Eq.trans ?_ (saved r hr)
    simp only [montmul2Cc, sysvAmd64Cc, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro r hr
    refine Eq.trans ?_ (wipe r hr)
    rcases List.mem_append.mp hr with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp h
      rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl

@[expose] def montmul2In (a b m : BitVec 128) (inv sp : UInt64) (exitPc : Nat)
    (v : x86ElfSig.Val) : Prop :=
  stackOk sp = true ∧ 94 ≤ v.meter ∧ v.regs (.gpr 7) = limb0 a ∧ v.regs (.gpr 6) = limb1 a ∧
  v.regs (.gpr 2) = limb0 b ∧ v.regs (.gpr 1) = limb1 b ∧
  v.regs (.gpr 8) = limb0 m ∧ v.regs (.gpr 9) = limb1 m ∧ v.regs (.gpr 10) = inv ∧
  v.regs (.gpr 4) = sp ∧ (readMem64 v.mem (UInt64.ofNat sp.toNat)).toNat = exitPc

@[expose] def montmul2Out (a b m : BitVec 128) (inv sp : UInt64) (v : x86ElfSig.Val) : Prop :=
  let z := pack128 (v.regs (.gpr 0)) (v.regs (.gpr 2))
  z = montmul2 a b m inv ∧ v.regs (.gpr 4) = sp + 8 ∧ v.regs .flagHalted = 1 ∧
    ((m.toNat * inv.toNat + 1) % 2^64 = 0 →
      (z.toNat * 2^128) % m.toNat = (a.toNat * b.toNat) % m.toNat ∧
      (a.toNat < m.toNat ∧ b.toNat < m.toNat → z.toNat < m.toNat))

@[expose] def montmul2Spec (left right : x86ElfSig.Val → Prop) (tag : ByteArray) :
    SemTypeSpec x86ElfSig.Val where
  fipGrade := .uniq
  secrecy := .hid
  ViewRel := fun Δ v w => Δ = .exclLeaf (.anchoredCell tag) ∧ left v ∧ right w
  pub_agrees := by intro h; cases h
  closure_lock_sound := by rintro (h | h) <;> cases h

private theorem montmul2_one (s : X86MachineState) (a b m : BitVec 128)
    (inv sp : UInt64) (exitPc : Nat) (hp : s.rip = 0)
    (input : montmul2In a b m inv sp exitPc (encodeX86State s)) :
    ∃ t : X86MachineState,
      runTracedSteps (x86ElfTable s2nMontmul2Sliced.bytes) 94 s = some (t, montmul2Schedule sp) ∧
      t.rip = exitPc ∧ t.mem = s.mem ∧ montmul2Out a b m inv sp (encodeX86State t) ∧
      (∀ r, r ∈ montmul2Cc.calleeSaved → (encodeX86State t).regs r = (encodeX86State s).regs r) ∧
      (∀ r, r ∈ montmul2Cc.scratchZero → (encodeX86State t).regs r = 0) := by
  obtain ⟨ok, h, a0, a1, b0, b1, m0, m1, iv, rsp, ret⟩ := input
  change s.gpr 4 = sp at rsp
  obtain ⟨t, run, halt, pc, res, stack, mem, saved, wipe⟩ :=
    montmul2_runTracedSteps s a b m inv hp h a0 a1 b0 b1 m0 m1 iv (by rw [rsp]; exact ok)
  rw [rsp] at run pc stack
  refine ⟨t, run, pc.trans ret, mem, ⟨res, stack, ?_, ?_⟩, saved, wipe⟩
  · change (if t.halted then (1 : UInt64) else 0) = 1
    rw [halt]; rfl
  · intro hinv
    dsimp only [encodeX86State]
    rw [res]
    exact montmul2_correct a b m inv hinv

/-- The output predicate states both modular congruence and the conditional
    range bound on the returned register pair, independently for each run. -/
theorem elf_x86_s2n_montmul2_inhabits_semFn
    (a b m a' b' m' : BitVec 128) (inv inv' sp : UInt64) (exitPc : Nat) (tag : ByteArray) :
    extractElf64FuncBytes verifiedCryptoElf64Image "aurora_s2n_montmul2_x86_64" = some s2nMontmul2Sliced ∧
    ((m.toNat * inv.toNat + 1) % 2^64 = 0 →
      ((montmul2 a b m inv).toNat * 2^128) % m.toNat = (a.toNat * b.toNat) % m.toNat ∧
      (a.toNat < m.toNat ∧ b.toNat < m.toNat → (montmul2 a b m inv).toNat < m.toNat)) ∧
    AllObsClean (montmul2Schedule sp) = true ∧
    InhabitsSemFn (x86ElfTable s2nMontmul2Sliced.bytes) montmul2Cc 0 exitPc True
      (montmul2Spec (montmul2In a b m inv sp exitPc) (montmul2In a' b' m' inv' sp exitPc) tag)
      (montmul2Spec (montmul2Out a b m inv sp) (montmul2Out a' b' m' inv' sp) tag)
      { maxSteps := 94, maxMemAccesses := 1, maxCoins := 0 } := by
  refine ⟨verifiedCryptoElf64_extract_both.2.2.1, montmul2_correct a b m inv, rfl, rfl, ?_⟩
  intro s t Δ frame tot _ splitView hs ht input _
  obtain ⟨tagEq, ls, rt⟩ := input
  obtain ⟨s', es, ps, fs, os, cs, ws⟩ := montmul2_one s a b m inv sp exitPc hs ls
  obtain ⟨t', et, pt, ft, ot, ct, wt⟩ := montmul2_one t a' b' m' inv' sp exitPc ht rt
  have access : totalObsAccesses (montmul2Schedule sp) = 1 := by
    unfold montmul2Schedule
    rw [(silent_counts _ _).1]; rfl
  have coins : totalObsCommits (montmul2Schedule sp) = 0 := by
    unfold montmul2Schedule
    rw [(silent_counts _ _).2]; rfl
  exact ⟨94, s', t', montmul2Schedule sp, Δ, tot, es, et, Nat.le_refl _, Nat.le_of_eq access,
    Nat.le_of_eq coins, rfl, ps, pt, splitView, fs, ft, ⟨tagEq, os, ot⟩,
    fun r h => ⟨cs r h, ct r h⟩, fun r h => ⟨ws r h, wt r h⟩⟩


/-- A concrete entry with both high operand words nonzero and an odd
    two-word modulus. Its low limb is −1, so the negative inverse is 1. -/
theorem montmul2_entry_witness :
    montmul2In 0x10000000000000001 0x10000000000000002 0xffffffffffffffffffffffffffffffff
      1 0x1000 0x4000 (encodeX86State
        { witnessMontInitState with meter := 94, gpr := fun i =>
          match i.val with
          | 7 | 6 | 1 | 10 => 1
          | 2 => 2
          | 4 => 0x1000
          | 8 | 9 => 0xffffffffffffffff
          | _ => 0 }) := by
  exact ⟨rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A caller can retain the arguments in seven words above the return slot.
    This is ghost state for the specification. The code reads only the return slot.
    Each run can have different operands, modulus, and inverse. -/
structure Montmul2Env where
  a : BitVec 128
  b : BitVec 128
  m : BitVec 128
  inv : UInt64

@[expose] def montmul2Env (sp : UInt64) (mem : UInt64 → UInt8) : Montmul2Env :=
  let word := fun n : UInt64 => readMem64 mem (sp + n)
  ⟨pack128 (word 8) (word 16), pack128 (word 24) (word 32), pack128 (word 40) (word 48), word 56⟩

@[expose] def montmul2InRel (sp : UInt64) (exitPc : Nat) (v : x86ElfSig.Val) : Prop :=
  let e := montmul2Env sp v.mem
  sp.toNat + 64 ≤ 2^48 ∧ montmul2In e.a e.b e.m e.inv sp exitPc v

@[expose] def montmul2OutRel (sp : UInt64) (v : x86ElfSig.Val) : Prop :=
  let e := montmul2Env sp v.mem
  montmul2Out e.a e.b e.m e.inv sp v

/-- The output depends on the very inputs supplied at entry. Frame preservation
    keeps the argument words fixed even after all volatile inputs have been wiped. -/
theorem elf_x86_s2n_montmul2_inhabits_semFn_rel (sp : UInt64) (exitPc : Nat) (tag : ByteArray) :
    InhabitsSemFn (x86ElfTable s2nMontmul2Sliced.bytes) montmul2Cc 0 exitPc True
      (montmul2Spec (montmul2InRel sp exitPc) (montmul2InRel sp exitPc) tag)
      (montmul2Spec (montmul2OutRel sp) (montmul2OutRel sp) tag)
      { maxSteps := 94, maxMemAccesses := 1, maxCoins := 0 } := by
  refine ⟨rfl, ?_⟩
  intro s t Δ frame tot phi split hs ht input saved
  obtain ⟨tagEq, ⟨_, left⟩, _, right⟩ := input
  let e := montmul2Env sp s.mem
  let f := montmul2Env sp t.mem
  have cert := (elf_x86_s2n_montmul2_inhabits_semFn e.a e.b e.m f.a f.b f.m
    e.inv f.inv sp exitPc tag).2.2.2
  obtain ⟨k, u, v, tr, δ, tot', us, vt, steps, probes, coins, clean, pu, pv, sep, fu, fv,
    ⟨tagOut, lu, rv⟩, cs, wz⟩ :=
    cert.2 s t Δ frame tot phi split hs ht ⟨tagEq, left, right⟩ saved
  refine ⟨k, u, v, tr, δ, tot', us, vt, steps, probes, coins, clean, pu, pv, sep, fu, fv,
    ⟨tagOut, ?_, ?_⟩, cs, wz⟩
  · change u.mem = s.mem at fu
    change montmul2Out (montmul2Env sp u.mem).a (montmul2Env sp u.mem).b
      (montmul2Env sp u.mem).m (montmul2Env sp u.mem).inv sp (encodeX86State u)
    rw [fu]
    exact lu
  · change v.mem = t.mem at fv
    change montmul2Out (montmul2Env sp v.mem).a (montmul2Env sp v.mem).b
      (montmul2Env sp v.mem).m (montmul2Env sp v.mem).inv sp (encodeX86State v)
    rw [fv]
    exact rv

/-- Two callers with different low limbs agree on the public stack slot
    and callee-saved registers and inhabit the very same input relation. -/
theorem montmul2_rel_entry_witness (tag : ByteArray) :
    ∃ s t : X86MachineState,
      s.rip = 0 ∧ t.rip = 0 ∧ s.gpr 7 ≠ t.gpr 7 ∧
      (montmul2Spec (montmul2InRel 0x10 0x4000) (montmul2InRel 0x10 0x4000) tag).ViewRel
        (.exclLeaf (.anchoredCell tag)) (encodeX86State s) (encodeX86State t) ∧
      ∀ r, r ∈ montmul2Cc.calleeSaved → (encodeX86State s).regs r = (encodeX86State t).regs r := by
  let init := fun x : UInt8 =>
    { witnessMontInitState with
      meter := 94, gpr := fun i =>
        match i.val with
        | 7 => x.toUInt64
        | 6 | 1 | 10 => 1
        | 2 => 2
        | 4 => 0x10
        | 8 | 9 => 0xffffffffffffffff
        | _ => 0
      mem := fun a => match a.toNat with
        | 0x11 => 0x40
        | 0x18 => x
        | 0x20 | 0x30 | 0x48 => 1
        | 0x28 => 2
        | n => if 0x38 ≤ n ∧ n < 0x48 then 255 else 0 }
  refine ⟨init 1, init 3, rfl, rfl, by decide, ⟨rfl, ?_, ?_⟩, ?_⟩
  · unfold montmul2InRel montmul2In; decide +kernel
  · unfold montmul2InRel montmul2In; decide +kernel
  · intro r hr
    simp only [montmul2Cc, sysvAmd64Cc, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/- A framed variant spills the low result through an eight-byte local slot.
   Neither the return address nor the caller's other memory is in that slot. -/

private theorem prependByte_shift {x w : UInt64} (hw : w = x >>> 8) :
    prependByte x.toUInt8 w = x := by
  apply UInt64.toNat.inj
  rw [prependByte, hw, UInt64.toUInt64_toUInt8, UInt64.toNat_add, UInt64.toNat_mod,
    UInt64.toNat_mul, Nat.add_mod_mod]
  change (x.toNat % 256 + 256 * (x.toNat >>> 8)) % 2^64 = x.toNat
  rw [Nat.shiftRight_eq_div_pow, show 2^8 = (256 : Nat) from rfl,
    Nat.mod_add_div, Nat.mod_eq_of_lt x.toNat_lt]

private theorem plus_ne (a b : UInt64) (h : b ≠ 0) : a + b ≠ a := by
  rw [← UInt64.add_zero a] at *
  simpa using h

theorem readMem64_writeMem64 (m : UInt64 → UInt8) (a v : UInt64) :
    readMem64 (writeMem64 m a v) a = v := by
  simp +decide only [readMem64, writeMem64, beq_iff_eq, UInt64.add_right_inj, plus_ne, ↓reduceIte]
  iterate 8 apply prependByte_shift
  apply UInt64.toNat.inj
  exact (Nat.shiftRight_eq_zero v.toNat 64 v.toNat_lt).symm

theorem readMem64_after_slot (m : UInt64 → UInt8) (a v : UInt64) :
    readMem64 (writeMem64 m a v) (a + 8) = readMem64 m (a + 8) := by
  simp +decide only [readMem64, writeMem64, beq_iff_eq, UInt64.add_assoc,
    UInt64.add_right_inj, plus_ne, ↓reduceIte]

private theorem ea_zero (a : UInt64) : effectiveAddr a 0 = a := by
  unfold effectiveAddr
  change UInt64.ofNat (((a.toNat : Int) + 0) % ((2^64 : Nat) : Int)).toNat = a
  rw [Int.add_zero, Int.emod_eq_of_lt (by omega) (by have := a.toNat_lt; omega)]
  exact UInt64.ofNat_toNat

private theorem belowStack (sp : UInt64) (lo : 8 ≤ sp.toNat) (ok : stackOk sp = true) :
    pushOk sp = true ∧ addressOk (sp - 8) 0 = true ∧ stackOk (sp - 8) = true := by
  have hi := (stackOk_bounds _ ok).1
  have h : (8 : UInt64) ≤ sp := lo
  simp only [pushOk, stackOk, addressOk, UInt64.toNat_sub_of_le _ _ h, decide_eq_true_eq]
  change (8 ≤ sp.toNat ∧ sp.toNat < 2^48) ∧
    (0 ≤ ((sp.toNat - 8 : Nat) : Int) + 0 ∧ ((sp.toNat - 8 : Nat) : Int) + 0 + 8 ≤ 2^48) ∧
    sp.toNat - 8 + 8 ≤ 2^48
  omega

private theorem overwrite_slot (m : UInt64 → UInt8) (a v w : UInt64) :
    writeMem64 (writeMem64 m a v) a w = writeMem64 m a w := by
  funext i
  unfold writeMem64
  simp (config := {contextual := true})

private def frameOps : List (X86Instr × Nat) :=
  [(.push 11, 2), (.store 0 4 0, 4), (.pop 0, 1), (.ret, 1)]

@[expose] def montmul2FramedCode : ByteArray :=
  ⟨(s2nMontmul2Code.data.toList.take 428 ++ [0x41,0x53,0x48,0x89,0x04,0x24,0x58,0xc3]).toArray⟩

private theorem framed_valid :
    fetchBlock montmul2FramedCode 0 (ciosCore ++ frameOps) = (ciosCore ++ frameOps).map some := by decide +kernel

@[expose] def frameTrace (sp : UInt64) : List (IsaStepObs Nat) :=
  let slot := [((sp-8).toNat,8)]
  [{ pc := 428, memAccesses := slot, writeCount := 1, isDoitSafe := true, specCapSafe := true },
   { pc := 430, memAccesses := slot, writeCount := 1, isDoitSafe := true, specCapSafe := true },
   { pc := 434, memAccesses := slot, isDoitSafe := true, specCapSafe := true },
   { pc := 435, memAccesses := [(sp.toNat,8)], isDoitSafe := true, specCapSafe := true }]

private def framedResult (s : X86MachineState) (fuel : Nat) : X86MachineState :=
  { s with
    rip := (readMem64 s.mem (s.gpr 4)).toNat
    halted := true
    meter := fuel
    gpr := setFin16 s.gpr 4 (s.gpr 4 + 8)
    mem := writeMem64 s.mem (s.gpr 4 - 8) (s.gpr 0) }

private theorem frame_run (s : X86MachineState) (fuel : Nat)
    (hp : s.rip = 428) (hm : s.meter = fuel + 4)
    (lo : 8 ≤ (s.gpr 4).toNat) (ok : stackOk (s.gpr 4) = true) :
    replay 428 frameOps s = some (framedResult s fuel, frameTrace (s.gpr 4)) := by
  rcases s with ⟨g, y, cf, ofl, zf, mem, rip, halted, meter⟩
  dsimp only at hp hm lo ok
  subst rip meter
  obtain ⟨push, store, pop⟩ := belowStack _ lo ok
  have old : readMem64 (writeMem64 mem (g 4 - 8) (g 0)) (g 4) = readMem64 mem (g 4) := by
    simpa only [UInt64.sub_add_cancel] using readMem64_after_slot mem (g 4 - 8) (g 0)
  have restore :
      setFin16 (setFin16 (setFin16 g 4 (g 4 - 8)) 4 (g 4)) 0 (g 0) = g := by
    funext i
    by_cases hi : i = 0 <;> by_cases hj : i = 4 <;> simp [setFin16, hi, hj]
  let slot := g 4 - 8
  let p : X86MachineState :=
    ⟨setFin16 g 4 slot, y, cf, ofl, zf, writeMem64 mem slot (g 11), 430, halted, fuel + 3⟩
  let q : X86MachineState :=
    ⟨setFin16 g 4 slot, y, cf, ofl, zf, writeMem64 mem slot (g 0), 434, halted, fuel + 2⟩
  let r : X86MachineState :=
    ⟨g, y, cf, ofl, zf, writeMem64 mem slot (g 0), 435, halted, fuel + 1⟩
  have hs : p.gpr 4 = slot := rfl
  have hq : q.gpr 4 = slot := rfl
  refine replay_cons p rfl ?_ ?_ (replay_cons q rfl ?_ ?_ (replay_cons r rfl ?_ ?_ ?_))
  · simp only [stepX86State, push, ↓reduceIte, UInt64.ofNat_toNat]; rfl
  · simp only [x86InstrSem, checkedMem, evalStepRegion, evalStepRegionAux, evalPred, evalTerm,
      encodeX86State, x86ElfSig, push, ↓reduceIte]; rfl
  · have ok' : addressOk slot 0 = true := store
    have eq : p.mem = writeMem64 mem slot (g 11) := rfl
    simp only [stepX86State, hs, eq, ok', ↓reduceIte, ea_zero, UInt64.ofNat_toNat, overwrite_slot]
    rfl
  · have ok' : addressOk slot 0 = true := store
    simp only [x86InstrSem, checkedMem, evalStepRegion, evalStepRegionAux, evalPred, evalTerm,
      encodeX86State, x86ElfSig, hs, ok', ↓reduceIte, evalCommitStores, ea_zero]; rfl
  · have ok' : stackOk slot = true := pop
    have eq : q.mem = writeMem64 mem slot (g 0) := rfl
    have inc : slot + 8 = g 4 := UInt64.sub_add_cancel _ _
    have regs : setFin16 (setFin16 q.gpr 4 (g 4)) 0 (g 0) = g := restore
    simp only [stepX86State, hq, eq, ok', ↓reduceIte, UInt64.ofNat_toNat, readMem64_writeMem64, inc, regs]
    rfl
  · have ok' : stackOk slot = true := pop
    simp only [x86InstrSem, checkedMem, evalStepRegion, evalStepRegionAux, evalPred, evalTerm,
      encodeX86State, x86ElfSig, hq, ok', ↓reduceIte]; rfl
  · have last := replay_ret (s := r) (pc := 435) (fuel := fuel) rfl rfl ok
    have ret : readMem64 r.mem (UInt64.ofNat (r.gpr 4).toNat) = readMem64 mem (g 4) := by
      rw [UInt64.ofNat_toNat]; exact old
    rw [ret] at last
    exact last

/-- The same two CIOS rounds with a stack spill in place of the leaf RET.
The only modified memory is the eight bytes just below the incoming stack pointer. -/
theorem montmul2_framed_run (s : X86MachineState) (a b m : BitVec 128) (inv : UInt64)
    (hp : s.rip = 0) (hm : 97 ≤ s.meter)
    (a0 : s.gpr 7 = limb0 a) (a1 : s.gpr 6 = limb1 a)
    (b0 : s.gpr 2 = limb0 b) (b1 : s.gpr 1 = limb1 b)
    (m0 : s.gpr 8 = limb0 m) (m1 : s.gpr 9 = limb1 m) (iv : s.gpr 10 = inv)
    (lo : 8 ≤ (s.gpr 4).toNat) (ok : stackOk (s.gpr 4) = true) :
    ∃ u : X86MachineState,
      runTracedSteps (x86ElfTable montmul2FramedCode) 97 s =
        some (u, ciosCoreSchedule ++ frameTrace (s.gpr 4)) ∧
      u.halted = true ∧ u.rip = (readMem64 s.mem (s.gpr 4)).toNat ∧
      pack128 (u.gpr 0) (u.gpr 2) = montmul2 a b m inv ∧ u.gpr 4 = s.gpr 4 + 8 ∧
      u.mem = writeMem64 s.mem (s.gpr 4 - 8) (u.gpr 0) ∧
      (∀ r, r ∈ montmul2Cc.calleeSaved → (encodeX86State u).regs r = (encodeX86State s).regs r) ∧
      (∀ r, r ∈ montmul2Cc.scratchZero → (encodeX86State u).regs r = 0) := by
  obtain ⟨t, trace, pc, fuel, out, rsp, mem, saved, wipe⟩ :=
    ciosCore_run s a b m inv hp (by omega) a0 a1 b0 b1 m0 m1 iv
  have last := frame_run t (s.meter - 97) pc (by omega) (by rw [rsp]; exact lo) (by rw [rsp]; exact ok)
  have run := runStraightLineSlice_sound _ _ _ framed_valid s _ _ (replay_append trace last)
  rw [rsp] at run
  refine ⟨framedResult t _, run, rfl, ?_, out, congrArg (· + 8) rsp, ?_, ?_, ?_⟩
  · change (readMem64 t.mem (t.gpr 4)).toNat = _
    rw [mem, rsp]
  · change writeMem64 t.mem (t.gpr 4 - 8) (t.gpr 0) = writeMem64 _ _ (t.gpr 0)
    rw [mem, rsp]
  · intro r hr
    refine Eq.trans ?_ (saved r hr)
    simp only [montmul2Cc, sysvAmd64Cc, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro r hr
    refine Eq.trans ?_ (wipe r hr)
    rcases List.mem_append.mp hr with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp h
      rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl

end Aurora.Mounts.VerifiedElfMount
