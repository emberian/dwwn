module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.CancunMerkle
public import Aurora.Target.CancunNonpayable

/-! Straight-line read-only guard composition on mounted raw bytes.
Only stack data flows between guard blocks. Keccak scratch memory and warm
storage slots are threaded existentially, preserving their real gas effects. -/

set_option autoImplicit false
set_option maxRecDepth 4096
public section
namespace Aurora.Target.ChainPackage
open Aurora.Core.Syntax Aurora.Prelude Aurora.Mounts.JauneEvmMount
open Aurora.Lift CancunShell

namespace BoundPortal

abbrev Bytes := List UInt8
abbrev Stack := List EvmWord
abbrev Warm := EvmWord → Bool

@[expose] def atStack (w : CancunWorld) (xs : Stack) (m : EvmMem) (warm : Warm) : CancunWorld :=
  {w with stack := xs, mem := m, warmSlots := warm}

/-- A relocatable slice of code preserves every persistent field, consumes at
most a budget and produces a specified stack in exactly n instructions. -/
@[expose] def Runs (w : CancunWorld) (xs ys : Stack) (code : Bytes) (n cost : Nat) : Prop :=
  ∀ pc gas tail m warm, w.code.drop pc = code ++ tail → cost ≤ gas →
    ∃ m' warm' rem, runCancunFuel n ⟨atStack w xs m warm, gas, pc⟩ =
      .next ⟨atStack w ys m' warm', rem, pc + code.length⟩ ∧ gas - cost ≤ rem

variable {w : CancunWorld} {xs ys zs : Stack} {a b : Bytes} {n n' g g' : Nat}

theorem Runs.seq (fst : Runs w xs ys a n g) (snd : Runs w ys zs b n' g') :
    Runs w xs zs (a ++ b) (n+n') (g+g') := by
  intro pc gas tail m warm h hg
  rw [List.append_assoc] at h
  obtain ⟨m₁,u₁,r₁,s₁,f₁⟩ := fst pc gas (b ++ tail) m warm h (by omega)
  have h₂ : w.code.drop (pc + a.length) = b ++ tail := by
    rw [← List.drop_drop, h, List.drop_append_of_le_length (Nat.le_refl _)]
    simp
  obtain ⟨m₂,u₂,r₂,s₂,f₂⟩ := snd _ _ tail m₁ u₁ h₂ (by omega : g' ≤ r₁)
  refine ⟨m₂,u₂,r₂,?_,by omega⟩
  rw [runCancunFuel_add _ _ _ _ s₁, List.length_append, ← Nat.add_assoc, s₂]

theorem decode_at {code front tail : Bytes} {pc : Nat} (h : code.drop pc = front ++ tail)
    (hn : front ≠ []) (k : Nat) :
    decodeCancunAt code (pc+k) = decodeCancunAt (front ++ tail) k := by
  have hpc : pc ≤ code.length := by
    have hx := congrArg List.length h
    rw [List.length_drop,List.length_append] at hx
    have nz := List.length_pos_iff.mpr hn
    omega
  have d := decodeCancunAt_append (code.take pc) (code.drop pc) k
  rw [List.take_append_drop, List.length_take_of_le hpc, h] at d
  exact d

theorem Runs.one (front : Bytes) (fuel : Nat) (hn : front ≠ []) (op : CancunOp)
    (dec : ∀ tail, decodeCancunAt (front ++ tail) 0 = op)
    (step : ∀ pc gas m warm, decodeCancunAt w.code pc = op → fuel ≤ gas →
       jauneCancunStep ⟨atStack w xs m warm,gas,pc⟩ =
        .next ⟨atStack w ys m warm,gas-fuel,pc+front.length⟩) :
    Runs w xs ys front 1 fuel := by
  intro pc gas tail m warm h hg
  refine ⟨m,warm,gas-fuel,?_, Nat.le_refl _⟩
  have d : decodeCancunAt w.code pc = op := (decode_at h hn 0).trans (dec tail)
  rw [runCancunFuel,step _ _ _ _ d hg]
  rfl

theorem runEq (x y : EvmWord) : Runs w (x::y::xs) (evmEq x y::xs) [0x14] 1 3 := by
  refine Runs.one _ _ (by decide) .eq (fun _ => rfl) ?_
  intro pc gas m u hd hg
  simp only [jauneCancunStep, atStack, hd, cancunApplyOp, gasVeryLow,
    decide_eq_true_eq, hg, ↓reduceIte]
  rfl

theorem runAnd (x y : EvmWord) : Runs w (x::y::xs) ((x &&& y)::xs) [0x16] 1 3 := by
  refine Runs.one _ _ (by decide) .andOp (fun _ => rfl) ?_
  intro pc gas m u hd hg
  simp only [jauneCancunStep, atStack, hd, cancunApplyOp, gasVeryLow,
    decide_eq_true_eq, hg, ↓reduceIte]
  rfl

theorem runIsZero (x : EvmWord) : Runs w (x::xs) (evmIsZero x::xs) [0x15] 1 3 := by
  refine Runs.one _ _ (by decide) .iszero (fun _ => rfl) ?_
  intro pc gas m u hd hg
  simp only [jauneCancunStep, atStack, hd, cancunApplyOp, gasVeryLow,
    decide_eq_true_eq, hg, ↓reduceIte]
  rfl

theorem runAdd (x y : EvmWord) : Runs w (x::y::xs) ((x+y)::xs) [0x01] 1 3 := by
  refine Runs.one _ _ (by decide) .add (fun _ => rfl) ?_
  intro pc gas m u hd hg
  simp only [jauneCancunStep, atStack, hd, cancunApplyOp, gasVeryLow,
    decide_eq_true_eq, hg, ↓reduceIte]
  rfl

theorem runAddmod (x y z : EvmWord) :
    Runs w (x::y::z::xs) (evmAddmod x y z::xs) [0x08] 1 8 := by
  refine Runs.one _ _ (by decide) .addmod (fun _ => rfl) ?_
  intro pc gas m u hd hg
  simp only [jauneCancunStep, atStack, hd, cancunApplyOp, gasMid,
    decide_eq_true_eq, hg, ↓reduceIte]
  rfl

theorem runMulmod (x y z : EvmWord) :
    Runs w (x::y::z::xs) (evmMulmod x y z::xs) [0x09] 1 8 := by
  refine Runs.one _ _ (by decide) .mulmod (fun _ => rfl) ?_
  intro pc gas m u hd hg
  simp only [jauneCancunStep, atStack, hd, cancunApplyOp, gasMid,
    decide_eq_true_eq, hg, ↓reduceIte]
  rfl

theorem runPush (i : UInt8) (h : xs.length ≤ 16) :
    Runs w xs (BitVec.ofNat 256 i.toNat :: xs) [0x60, i] 1 3 := by
  refine Runs.one _ _ (by simp) (.push 1 (BitVec.ofNat 256 i.toNat)) ?_ ?_
  · intro tail
    change CancunOp.push 1 (BitVec.ofNat 256 (i.toNat * 1 + 0)) = _
    simp
  intro pc gas m u hd hg
  exact jauneCancunStep_push ⟨atStack w xs m u, gas, pc⟩ 1 (BitVec.ofNat 256 i.toNat) hd (Nat.lt_of_le_of_lt h (by decide : 16 < maxStackDepth)) hg

theorem runModulus (p : EvmWord) (h : xs.length ≤ 16) :
    Runs w xs (p :: xs) (emitPush32 p) 1 3 := by
  refine Runs.one _ _ (by simp [← List.length_pos_iff,emitPush32_length]) (.push 32 p) ?_ ?_
  · exact fun tail => decodeCancunAt_push32 [] tail p
  intro pc gas m u hd hg
  rw [emitPush32_length]
  exact jauneCancunStep_push ⟨atStack w xs m u, gas, pc⟩ 32 p hd (Nat.lt_of_le_of_lt h (by decide : 16 < maxStackDepth)) hg

theorem runLoadSize (h : xs.length ≤ 16) :
    Runs w xs (BitVec.ofNat 256 w.calldata.length :: xs) [0x36] 1 2 := by
  refine Runs.one _ _ (by decide) .calldatasize (fun _ => rfl) ?_
  intro pc gas m u hd hg
  have hm : xs.length < maxStackDepth := Nat.lt_of_le_of_lt h (by decide)
  simp only [jauneCancunStep, atStack, hd, cancunApplyOp, gasBase, decide_eq_true_eq, hm,
    decide_eq_true_eq, hg, ↓reduceIte]
  rfl

theorem runCaller (h : xs.length ≤ 16) :
    Runs w xs (BitVec.ofNat 256 w.caller.toNat :: xs) [0x33] 1 2 := by
  refine Runs.one _ _ (by decide) .caller (fun _ => rfl) ?_
  intro pc gas m u hd hg
  have hm : xs.length < maxStackDepth := Nat.lt_of_le_of_lt h (by decide)
  simp only [jauneCancunStep, atStack, hd, cancunApplyOp, gasBase, decide_eq_true_eq, hm,
    decide_eq_true_eq, hg, ↓reduceIte]
  rfl

theorem runDup (i : Nat) (x : EvmWord) (h : xs.length ≤ 16) (get : xs[i]? = some x)
    (code : UInt8) (dec : ∀ tail, decodeCancunAt ([code] ++ tail) 0 = .dup (i+1)) :
    Runs w xs (x :: xs) [code] 1 3 := by
  refine Runs.one _ _ (by simp) _ dec ?_
  intro pc gas m u hd hg
  have hm : xs.length < maxStackDepth := Nat.lt_of_le_of_lt h (by decide)
  simp only [jauneCancunStep, atStack, hd, cancunApplyOp, gasVeryLow, decide_eq_true_eq, hm,
    show (i+1 == 0) = false by simp, Bool.false_eq_true, Nat.succ_sub_one,
    get, decide_eq_true_eq, hg, ↓reduceIte]
  rfl

theorem runSload (k : EvmWord) : Runs w (k::xs) (w.storage k::xs) [0x54] 1 2100 := by
  intro pc gas tail m u h hg
  have hd : decodeCancunAt w.code pc = .sload := decode_at h (by decide) 0
  have hfee : sloadGas (u k) ≤ 2100 := by unfold sloadGas; split <;> decide
  refine ⟨m,warmSlotAdd u k, gas - sloadGas (u k), ?_, by omega⟩
  simp only [runCancunFuel, jauneCancunStep, atStack, hd, cancunApplyOp,
    decide_eq_true (Nat.le_trans hfee hg), ↓reduceIte]
  rfl

end BoundPortal
end Aurora.Target.ChainPackage
end
