module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveGf192
public import Aurora.Target.AgaveRun
public import Aurora.Exec.FieldsSoA.GF64AndGF192

/-! Metered refinement of the binary-field loop, including its backward
conditional branch. The loop runs in arbitrary surrounding text and leaves
all memory unchanged. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Target.SbpfV3
open Aurora.Mounts.SvmMount Aurora.Core.Syntax Aurora.Exec.FieldsSoA Aurora.Lift

namespace GfKernel

/-- The low bit is used as a 0/1 mask. -/
private theorem bit_zero (a : UInt64) :
    (a &&& 1) = if a.toBitVec.getLsbD 0 then 1 else 0 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and]
  change a.toNat &&& (2^1 - 1) = (if a.toNat.testBit 0 then 1 else 0 : UInt64).toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_zero]
  split <;> simp only [UInt64.toNat_one, UInt64.toNat_zero, decide_eq_true_eq] at * <;> omega

/-- Multiplying by X in GF(2⁶⁴) shifts and conditionally reduces the high bit. -/
private theorem shift_x (b : UInt64) :
    ((b <<< 1) ^^^ ((b >>> 63) * 0x1b)).toBitVec = GF2_64.mulX b.toBitVec := by
  have h : b >>> 63 = if b.toBitVec.msb then 1 else 0 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    change b.toNat / 2^63 = _
    have hb := b.toNat_lt
    split <;> simp only [BitVec.msb_eq_true_iff_two_mul_ge, UInt64.toNat_toBitVec,
      UInt64.toNat_one, UInt64.toNat_zero] at * <;> omega
  rw [h, GF2_64.mulX]
  split
  · rw [UInt64.one_mul, UInt64.toBitVec_xor]; rfl
  · rw [UInt64.zero_mul, UInt64.xor_zero]; rfl

/-- Specification of the accumulator after processing n multiplier bits. -/
@[expose] def accumulate : Nat → UInt64 → UInt64 → UInt64 → UInt64
  | 0, acc, _, _ => acc
  | n+1, acc, a, b =>
    accumulate n (acc ^^^ ((a &&& 1) * b)) (a >>> 1)
      ((b <<< 1) ^^^ ((b >>> 63) * 0x1b))

theorem accumulate_eq (n : Nat) (acc a b : UInt64) :
    (accumulate n acc a b).toBitVec =
      acc.toBitVec ^^^ GF2_64.mulAux n a.toBitVec b.toBitVec := by
  induction n generalizing acc a b with
  | zero => simp only [accumulate, GF2_64.mulAux, BitVec.xor_zero]
  | succ n ih =>
    rw [accumulate, ih, shift_x, GF2_64.mulAux, bit_zero, UInt64.toBitVec_xor]
    have hr : (a >>> 1).toBitVec = a.toBitVec >>> 1 := rfl
    rw [hr]
    split
    · rw [UInt64.one_mul, BitVec.xor_assoc]
    · rw [UInt64.zero_mul, UInt64.toBitVec_zero, BitVec.xor_zero]

theorem accumulate_64 (a b : UInt64) : accumulate 64 0 a b = gf64MulExec a b := by
  apply UInt64.toBitVec_inj.mp
  rw [accumulate_eq, UInt64.toBitVec_zero, BitVec.zero_xor]
  exact congrArg GF2_64.val (gf64MulExec_eq_syntax a b)

open VaultPredicate

private def aluOnly (i : SbpfInsn) : Bool :=
  match decoded i with
  | .alu _ .div _ _ | .alu _ .mod _ _ => false
  | .alu .. => true
  | _ => false

private def effect (r : Regs) (i : SbpfInsn) : Regs :=
  match decoded i with
  | .alu w op d s => setRegFn r d (svmAluVal .v3 w op s.isImm (r d) (s.evalSx r))
  | _ => r

private theorem fetch (t : Array UInt64) (pc cu : Nat) (r : Regs)
    (b stack : ByteArray) (i : SbpfInsn)
    (pcValid : pc < 2^64) (hit : t[pc]? = some (encodeInsnWord i)) :
    svmV3Machine.step (vaultState t pc cu r b stack) =
      svmV3RefExec (vaultState t pc cu r b stack) (decoded i) := by
  change svmV3RefStep _ = _
  have hi := decoded_eq i
  unfold decodeSvmV3 at hi
  have hw : (UInt64.ofNat pc).toNat = pc := UInt64.toNat_ofNat_of_lt' pcValid
  simp only [svmV3RefStep, vaultState, SvmProgram.instrAt, hw, hit, hi]

private theorem runAlu (i : SbpfInsn) (t : Array UInt64) (pc cu : Nat) (r : Regs)
    (b stack : ByteArray) (ha : aluOnly i = true) :
    svmV3RefExec (vaultState t pc (cu+1) r b stack) (decoded i) =
      .next (vaultState t (pc+1) cu (effect r i) b stack) := by
  unfold aluOnly at ha
  unfold effect
  cases hi : decoded i <;> rw [hi] at ha
  case' alu w op d s =>
    have hv : svmAluEval .v3 w op s.isImm (r d) (s.evalSx r) =
        .ok (svmAluVal .v3 w op s.isImm (r d) (s.evalSx r)) := by
      cases w <;> cases op <;> first | rfl | contradiction
    simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff, Nat.zero_le,
      decide_true, ↓reduceIte, hv, UInt64.ofNat_add]
    rfl
  all_goals contradiction

private theorem straight (code : List SbpfInsn) (t : Array UInt64) (pc cu extra : Nat)
    (r : Regs) (b stack : ByteArray)
    (ha : code.all aluOnly = true) (pcValid : pc + code.length ≤ 2^64)
    (hit : EncodedAt t pc code) :
    runMachineSteps svmV3Machine (code.length + extra)
      (vaultState t pc (cu + code.length) r b stack) =
    runMachineSteps svmV3Machine extra
      (vaultState t (pc + code.length) cu (code.foldl effect r) b stack) := by
  induction code generalizing pc r with
  | nil => simp
  | cons i js ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ha
    simp only [List.length_cons] at pcValid
    have next : EncodedAt t (pc+1) js := by
      intro j x h
      rw [Nat.add_assoc, Nat.add_comm 1]
      exact hit (j+1) x h
    rw [List.length_cons, Nat.succ_add, runMachineSteps,
      fetch t pc _ _ _ _ i (by omega) (hit 0 i rfl),
      ← Nat.add_assoc cu, runAlu _ _ _ _ _ _ _ ha.1, List.foldl_cons,
      show pc + (js.length+1) = pc + 1 + js.length by omega]
    exact ih (pc+1) _ ha.2 (by omega) next

private def headOps : List SbpfInsn := cycle.take 11

private def below8 (i : SbpfInsn) : Bool :=
  match decoded i with
  | .alu _ _ d _ => decide (d.val < 8)
  | _ => false

private theorem high_unchanged (ops : List SbpfInsn) (r : Regs) (i : SvmReg)
    (hi : 8 ≤ i.val) (ho : ops.all below8 = true) :
    ops.foldl effect r i = r i := by
  induction ops generalizing r with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at ho
    rw [List.foldl_cons, ih _ ho.2]
    have hx := ho.1
    unfold below8 at hx
    unfold effect
    cases hd : decoded x <;> rw [hd] at hx
    case alu w op d s =>
      have hd : d.val < 8 := of_decide_eq_true hx
      have hn : i ≠ d := fun e => by subst d; omega
      simp only [setRegFn, decide_eq_true_eq, hn, ↓reduceIte]
    all_goals contradiction

private theorem state_equations (r : Regs) (x : UInt64)
    (h4 : r 4 = 63) (h5 : r 5 = 1) (h6 : r 6 = x + 1) (h7 : r 7 = 0x1b) :
    let r' := headOps.foldl effect r
    r' 0 = r 0 ^^^ ((r 1 &&& 1) * r 2) ∧
    r' 1 = r 1 >>> 1 ∧
    r' 2 = (r 2 <<< 1) ^^^ ((r 2 >>> 63) * 0x1b) ∧
    r' 4 = 63 ∧ r' 5 = 1 ∧ r' 6 = x ∧ r' 7 = 0x1b ∧
    ∀ i : SvmReg, 8 ≤ i.val → r' i = r i := by
  intro r'
  refine ⟨?_, ?_, ?_, h4, h5, ?_, h7, ?_⟩
  · change r 0 ^^^ ((r 1 &&& r 5) * r 2) = _
    rw [h5]
  · change r 1 >>> (r 5 % 64) = _
    rw [h5]; rfl
  · change (r 2 <<< (r 5 % 64)) ^^^ ((r 2 >>> (r 4 % 64)) * r 7) = _
    rw [h5,h4,h7]; rfl
  · change r 6 + sx32 0xffffffff = _
    rw [h6, UInt64.add_assoc, show 1 + sx32 0xffffffff = 0 by decide, UInt64.add_zero]
  · intro i hi
    exact high_unchanged headOps _ _ hi rfl

private theorem branch_target (pc : Nat) :
    UInt64.ofNat (svmJumpTarget (UInt64.ofNat (pc+11)).toNat (0 - 12)) = UInt64.ofNat pc := by
  rw [svmJumpTarget, UInt64.ofNat_toNat, UInt64.ofNat_toNat, UInt64.ofNat_add,
    UInt64.add_assoc, UInt64.add_assoc, ← UInt64.add_assoc (UInt64.ofNat 11),
    show UInt64.ofNat 11 + sx16 (0-12) + 1 = 0 by decide, UInt64.add_zero]

private theorem branch (t : Array UInt64) (pc cu : Nat) (r : Regs) (b stack : ByteArray) :
    svmV3RefExec (vaultState t (pc+11) (cu+1) r b stack)
        (decoded (.jneImm .r6 0 (0 - 12))) =
      .next (vaultState t (if r 6 = 0 then pc+12 else pc) cu r b stack) := by
  have he : (if r 6 != 0 then UInt64.ofNat (svmJumpTarget (UInt64.ofNat (pc+11)).toNat (0 - 12))
      else UInt64.ofNat (pc+11) + 1) = UInt64.ofNat (if r 6 = 0 then pc+12 else pc) := by
    rw [branch_target]
    by_cases h : r 6 = 0
    · rw [h, ite_eq_left rfl, ite_eq_right (by decide : ¬ ((0 : UInt64) != 0) = true)]
      exact (UInt64.ofNat_add (pc+11) 1).symm
    · simp only [bne_iff_ne, h, ne_eq, not_false_eq_true, ↓reduceIte]
  exact congrArg (fun q => IsaStepOutcome.next ({vaultState t pc cu r b stack with pc := q})) he

private theorem step_cycle (t : Array UInt64) (pc cu extra : Nat) (r : Regs)
    (b stack : ByteArray)
    (pcValid : pc + 12 ≤ 2^64) (hit : EncodedAt t pc cycle) :
    let u := headOps.foldl effect r
    runMachineSteps svmV3Machine (12 + extra) (vaultState t pc (cu+12) r b stack) =
      runMachineSteps svmV3Machine extra
        (vaultState t (if u 6 = 0 then pc+12 else pc) cu u b stack) := by
  intro u
  have hh : EncodedAt t pc headOps := by
    intro j x hj
    have hx := List.getElem?_eq_some_iff.mp hj
    have hn : j < 11 := hx.choose
    exact hit j x (by simpa only [headOps, List.getElem?_take, hn, ↓reduceIte] using hj)
  have h := straight headOps t pc (cu+1) (extra+1) r b stack rfl (by rw [show headOps.length = 11 by rfl]; omega) hh
  rw [show headOps.length = 11 by rfl, show 11 + (extra+1) = 12 + extra by omega] at h
  rw [h, runMachineSteps, fetch t (pc+11) _ _ _ _ (.jneImm .r6 0 (0-12)) (by omega)
    (hit 11 _ rfl), branch]

private theorem loop_cycles (t : Array UInt64) (pc cu : Nat) (b stack : ByteArray)
    (pcValid : pc + 12 ≤ 2^64) (hit : EncodedAt t pc cycle)
    (n : Nat) (hn : n+1 ≤ 64) (r : Regs)
    (h4 : r 4 = 63) (h5 : r 5 = 1) (h6 : r 6 = UInt64.ofNat (n+1)) (h7 : r 7 = 0x1b) :
    ∃ u : Regs, runMachineSteps svmV3Machine (12*(n+1))
        (vaultState t pc (cu+12*(n+1)) r b stack) =
      some (vaultState t (pc+12) cu u b stack) ∧
      u 0 = accumulate (n+1) (r 0) (r 1) (r 2) ∧ u 4 = 63 ∧ u 5 = 1 ∧ u 6 = 0 ∧ u 7 = 0x1b ∧
      ∀ i : SvmReg, 8 ≤ i.val → u i = r i := by
  induction n generalizing r with
  | zero =>
    obtain ⟨ha,hb,hc,h4',h5',h6',h7',rest⟩ := state_equations r 0 h4 h5 h6 h7
    have step := step_cycle t pc cu 0 r b stack pcValid hit
    dsimp only at step
    rw [ite_eq_left h6'] at step
    exact ⟨_, step, ha, h4', h5', h6', h7', rest⟩
  | succ n ih =>
    rw [UInt64.ofNat_add] at h6
    obtain ⟨ha,hb,hc,h4',h5',h6',h7',rest⟩ :=
      state_equations r (UInt64.ofNat (n+1)) h4 h5 h6 h7
    obtain ⟨u,hu,ha',h4'',h5'',h6'',h7'',rest'⟩ :=
      ih (by omega) _ h4' h5' h6' h7'
    have step := step_cycle t pc (cu+12*(n+1)) (12*(n+1)) r b stack pcValid hit
    dsimp only at step
    have ne : UInt64.ofNat (n+1) ≠ 0 := by
      rw [Ne, ← UInt64.toNat_inj, UInt64.toNat_ofNat_of_lt' (by change _ < 2^64; omega),
        UInt64.toNat_zero]
      omega
    rw [h6', ite_eq_right ne, hu] at step
    refine ⟨u, ?_, ?_, h4'', h5'', h6'', h7'', fun i hi => (rest' i hi).trans (rest i hi)⟩
    · rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_comm (12*(n+1))]
      exact step
    · rw [ha', ha, hb, hc]
      rfl

private theorem accumulate_zero (n : Nat) (acc b : UInt64) : accumulate n acc 0 b = acc := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [accumulate, show (0 : UInt64) &&& 1 = 0 by decide, UInt64.zero_mul,
      UInt64.xor_zero, show (0 : UInt64) >>> 1 = 0 by decide, ih]

private theorem truncate_toNat (k : Nat) (h : k ≤ 64) (a : UInt64) :
    (UInt64.ofNat (a.toNat % 2^k)).toNat = a.toNat % 2^k :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le
    (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.pow_le_pow_right (by decide) h))

private theorem accumulate_low (n tail : Nat) (h : n ≤ 64) (acc a b : UInt64) :
    accumulate (n+tail) acc (UInt64.ofNat (a.toNat % 2^n)) b =
      accumulate n acc a b := by
  induction n generalizing acc a b with
  | zero => rw [Nat.zero_add, Nat.pow_zero, Nat.mod_one, show UInt64.ofNat 0 = 0 by decide,
      accumulate_zero, accumulate]
  | succ n ih =>
    have hb : UInt64.ofNat (a.toNat % 2^(n+1)) &&& 1 = a &&& 1 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_and, UInt64.toNat_and, truncate_toNat _ h]
      change a.toNat % 2^(n+1) &&& (2^1-1) = a.toNat &&& (2^1-1)
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (Nat.succ_le_succ (Nat.zero_le _)))]
    have hs : UInt64.ofNat (a.toNat % 2^(n+1)) >>> 1 =
        UInt64.ofNat ((a >>> 1).toNat % 2^n) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_shiftRight, truncate_toNat _ h, truncate_toNat _ (by omega),
        UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.pow_succ']
      exact Nat.mod_mul_right_div_self _ 2 _
    conv => rhs; rw [accumulate]
    rw [Nat.succ_add, accumulate, hb, hs]
    exact ih (by omega) _ _ _

theorem accumulate_truncated (bits : Nat) (a b : UInt64) :
    accumulate (min bits 64) 0 a b = gf64MulExec (UInt64.ofNat (a.toNat % 2^(min bits 64))) b := by
  have h := accumulate_low (min bits 64) (64 - min bits 64) (Nat.min_le_right _ _) 0 a b
  rw [Nat.add_sub_of_le (Nat.min_le_right _ _), accumulate_64] at h
  exact h.symm

@[expose] def productCost (bits : Nat) : Nat :=
  if bits = 0 then 1 else 2 + 12 * min bits 64

private theorem init_register (r : Regs) (n : Nat) (hn : n ≤ 64) :
    effect r (.mov32Imm .r6 (UInt32.ofNat n)) 6 = UInt64.ofNat n := by
  have truncate (v : UInt32) : (sx32 v).toUInt32 = v := by
    apply UInt32.eq_of_toBitVec_eq
    change (v.toBitVec.signExtend 64).setWidth 32 = _
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi' : i < 64 := Nat.lt_trans hi (by decide)
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, hi', decide_true,
      Bool.true_and, ↓reduceIte]
  change (sx32 (UInt32.ofNat n)).toUInt32.toUInt64 = _
  rw [truncate, ← UInt64.toNat_inj, UInt32.toNat_toUInt64, UInt32.toNat_ofNat_of_lt'
    (by change n < 2^32; omega), UInt64.toNat_ofNat_of_lt' (by change n < 2^64; omega)]

private theorem product_succ (n : Nat) (hn : n+1 ≤ 64)
    (t : Array UInt64) (pc cu : Nat) (r : Regs) (b stack : ByteArray)
    (h4 : r 4 = 63) (h5 : r 5 = 1) (h7 : r 7 = 0x1b)
    (pcValid : pc + 14 ≤ 2^64)
    (hit : EncodedAt t pc (.mov32Imm .r0 0 :: .mov32Imm .r6 (UInt32.ofNat (n+1)) :: cycle)) :
    ∃ u : Regs, runMachineSteps svmV3Machine (2 + 12*(n+1))
        (vaultState t pc (cu + (2 + 12*(n+1))) r b stack) =
      some (vaultState t (pc+14) cu u b stack) ∧
      u 0 = accumulate (n+1) 0 (r 1) (r 2) ∧ u 4 = 63 ∧ u 5 = 1 ∧ u 7 = 0x1b ∧
      ∀ i : SvmReg, 8 ≤ i.val → u i = r i := by
  let init : List SbpfInsn := [.mov32Imm .r0 0, .mov32Imm .r6 (UInt32.ofNat (n+1))]
  have hinit : EncodedAt t pc init := by
    intro j i hj
    have hj' : j < init.length := (List.getElem?_eq_some_iff.mp hj).choose
    exact hit j i (show (init ++ cycle)[j]? = some i by
      rw [List.getElem?_append_left hj', hj])
  have hc : EncodedAt t (pc+2) cycle := by
    intro j i hj
    rw [Nat.add_assoc]
    exact hit (2+j) i (show (init ++ cycle)[2+j]? = some i by
      rw [List.getElem?_append_right (by change 2 ≤ 2+j; omega),
        show init.length = 2 by rfl, Nat.add_sub_cancel_left]; exact hj)
  have start := straight init t pc (cu+12*(n+1)) (12*(n+1)) r b stack rfl
    (by change pc + 2 ≤ _; omega) hinit
  have count : init.foldl effect r 6 = UInt64.ofNat (n+1) :=
    init_register (effect r (.mov32Imm .r0 0)) _ hn
  obtain ⟨u, hu, ha, h4', h5', _, h7', rest⟩ :=
    loop_cycles t (pc+2) cu b stack (by omega) hc n hn (init.foldl effect r) h4 h5 count h7
  refine ⟨u, ?_, ha, h4', h5', h7', fun i hi =>
    (rest i hi).trans (high_unchanged init r i hi rfl)⟩
  rw [show cu + (2 + 12 * (n+1)) = cu + 12 * (n+1) + 2 by omega]
  exact start.trans hu

/-- The encoded loop installed in any enclosing v3 program computes the actual
binary-field product of the masked scalar and the multiplicand. No assumption
of a successful machine step, sufficient memory or aligned buffer is needed. -/
theorem product_mounted (bits : Nat) (t : Array UInt64) (pc cu : Nat) (r : Regs)
    (b stack : ByteArray) (h4 : r 4 = 63) (h5 : r 5 = 1) (h7 : r 7 = 0x1b)
    (pcValid : pc + (product bits).length ≤ 2^64) (hit : EncodedAt t pc (product bits)) :
    ∃ u : Regs,
      runMachineSteps svmV3Machine (productCost bits)
        (vaultState t pc (cu + productCost bits) r b stack) =
      some (vaultState t (pc + (product bits).length) cu u b stack) ∧
      u 0 = gf64MulExec (UInt64.ofNat ((r 1).toNat % 2^(min bits 64))) (r 2) ∧
      u 4 = 63 ∧ u 5 = 1 ∧ u 7 = 0x1b ∧
      ∀ i : SvmReg, 8 ≤ i.val → u i = r i := by
  rw [← accumulate_truncated]
  by_cases zero : bits = 0
  · subst bits
    have step := straight (product 0) t pc cu 0 r b stack rfl pcValid hit
    exact ⟨_, step, rfl, h4, h5, h7, fun i hi => high_unchanged (product 0) r i hi rfl⟩
  · simp only [product, productCost, zero, ↓reduceIte] at hit pcValid ⊢
    have bound : min bits 64 ≤ 64 := Nat.min_le_right _ _
    cases h : min bits 64 with
    | zero => omega
    | succ n =>
      rw [h] at hit
      exact product_succ n (by omega) t pc cu r b stack h4 h5 h7 pcValid hit

/-- Full-width multiplication used by all six Karatsuba terms. -/
theorem product64_mounted (t : Array UInt64) (pc cu : Nat) (r : Regs) (b stack : ByteArray)
    (h4 : r 4 = 63) (h5 : r 5 = 1) (h7 : r 7 = 0x1b)
    (pcValid : pc + 14 ≤ 2^64) (hit : EncodedAt t pc (product 64)) :
    ∃ u : Regs,
      runMachineSteps svmV3Machine 770 (vaultState t pc (cu+770) r b stack) =
      some (vaultState t (pc+14) cu u b stack) ∧
      u 0 = gf64MulExec (r 1) (r 2) ∧ u 4 = 63 ∧ u 5 = 1 ∧ u 7 = 0x1b ∧
      ∀ i : SvmReg, 8 ≤ i.val → u i = r i := by
  have h := product_mounted 64 t pc cu r b stack h4 h5 h7 pcValid hit
  rw [← accumulate_truncated, show min 64 64 = 64 by rfl, accumulate_64] at h
  exact h

/-- A high coefficient times X exercises reduction by 0x1b after a full
64-iteration run. This uses neither a predicted final state nor a trace. -/
theorem product64_high_bit :
    let t := ((product 64 ++ [SbpfInsn.exit]).map encodeInsnWord).toArray
    let r : Regs := fun i => match i.val with
      | 1 => 2
      | 2 => 0x8000000000000000
      | 4 => 63
      | 5 => 1
      | 7 => 0x1b
      | _ => 0
    ∃ u : Regs, runMachineSteps svmV3Machine 770 (vaultState t 0 771 r .empty .empty) =
      some (vaultState t 14 1 u .empty .empty) ∧ u 0 = 0x1b := by
  intro t r
  have hit : EncodedAt t 0 (product 64) := by
    intro j i hj
    rw [Nat.zero_add]
    unfold t
    rw [List.getElem?_toArray, List.getElem?_map,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).choose, hj]
    rfl
  obtain ⟨u,hu,hv,_⟩ := product64_mounted t 0 1 r .empty .empty rfl rfl rfl (by decide) hit
  refine ⟨u,hu,hv.trans ?_⟩
  change gf64MulExec 2 0x8000000000000000 = 0x1b
  rw [← accumulate_64, accumulate, accumulate]
  exact accumulate_zero 62 _ _
end GfKernel

end Aurora.Target.ChainPackage
end
