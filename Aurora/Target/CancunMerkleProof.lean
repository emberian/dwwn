module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.CancunTagged
public import Aurora.Target.CancunLimb

/-! Execute a packed little-endian calldata lane or a Fiat–Shamir challenge
from the same leaf. All helpers are relocatable within a larger runtime. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage.CancunShell
open Aurora.Prelude Aurora.Mounts.JauneEvmMount Aurora.Exec.KeccakDuplexMerkle

theorem run_limb (w : CancunWorld) (pc gas i : Nat) (j : Fin 4)
    (hidx : i < 8) (prog : ∃ tail, w.code.drop pc = limb i j ++ tail)
    (depth : w.stack.length ≤ 16) (budget : 500 ≤ gas) :
    ∃ rem, runCancunFuel (limbSteps i j) ⟨w,gas,pc⟩ =
      .next ⟨{w with stack := limbValue (cdValue w.calldata i) j :: w.stack},
        rem,pc + (limb i j).length⟩ ∧ gas - 500 ≤ rem := by
  obtain ⟨tail, h⟩ := prog
  rw [limb, List.append_assoc] at h
  have load := run_cLoad w pc gas i hidx ⟨_,h⟩ (by omega) (by omega)
  have he : w.code.drop (pc + (cLoad i).length) = extractLane j ++ tail := by
    rw [← List.drop_drop, h, List.drop_left]
  refine ⟨gas - 6 - 151, ?_, by omega⟩
  rw [show limbSteps i j = 2 + 51 by rfl, runCancunFuel_add 2 51 _ _ load,
    limb, List.length_append, ← Nat.add_assoc]
  exact run_extractLane _ _ _ j _ _ ⟨tail,he⟩ rfl depth (by omega)

private theorem run_prefix (w : CancunWorld) (pc gas : Nat) (tail : List UInt8)
    (h : w.code.drop pc = emitPush32 squeezePrefix ++ tail)
    (depth : w.stack.length ≤ 16) (budget : 3 ≤ gas) :
    runCancunFuel 1 ⟨w,gas,pc⟩ =
      .next ⟨{w with stack := squeezePrefix :: w.stack},gas-3,pc+33⟩ := by
  have hpc : pc ≤ w.code.length := by
    apply Nat.le_of_not_gt
    intro gt
    rw [List.drop_eq_nil_of_le (Nat.le_of_lt gt), emitPush32] at h
    contradiction
  have hd := decodeCancunAt_push32 (w.code.take pc) tail squeezePrefix
  rw [List.append_assoc, ← h, List.take_append_drop, List.length_take, Nat.min_eq_left hpc] at hd
  have hs : w.stack.length < maxStackDepth := by unfold maxStackDepth; omega
  simp only [runCancunFuel, jauneCancunStep, hd, cancunApplyOp, hs, decide_true, ↓reduceIte,
    Nat.reduceBEq, Bool.false_eq_true, gasVeryLow, decide_eq_true budget]

theorem run_squeezeLeaf (w : CancunWorld) (pc gas i : Nat)
    (hidx : i < 8) (prog : ∃ tail, w.code.drop pc = squeezeLeaf i ++ tail)
    (depth : w.stack.length ≤ 16) (budget : 500 ≤ gas) :
    ∃ m rem, runCancunFuel (squeezeSteps i) ⟨w,gas,pc⟩ =
      .next ⟨{w with stack := squeezeValue (cdValue w.calldata i) :: w.stack, mem := m},
        rem,pc + (squeezeLeaf i).length⟩ ∧ gas - 500 ≤ rem := by
  obtain ⟨tail,h⟩ := prog
  simp only [squeezeLeaf, List.append_assoc] at h
  have hp := run_prefix w pc gas _ h depth (by omega)
  have h₁ := congrArg (List.drop (emitPush32 squeezePrefix).length) h
  rw [List.drop_drop, List.drop_left, emitPush32_length] at h₁
  let w₁ := {w with stack := squeezePrefix :: w.stack}
  have hl := run_cLoad w₁ (pc+33) (gas-3) i hidx ⟨_,h₁⟩
    (by change w.stack.length + 1 ≤ 24; omega) (by omega)
  let w₂ := {w₁ with stack := cdValue w.calldata i :: w₁.stack}
  have h₂ := congrArg (List.drop (cLoad i).length) h₁
  rw [List.drop_drop, List.drop_left] at h₂
  obtain ⟨m, rem, hrun, cost⟩ := run_hashTagged w₂ _ (gas-3-6) squeezePrefix
    (cdValue w.calldata i) w.stack ⟨_,h₂⟩ rfl depth (by omega)
  have h₃ := congrArg (List.drop hashTagged.length) h₂
  rw [List.drop_drop, List.drop_left] at h₃
  refine ⟨m,rem-151,?_,by omega⟩
  rw [show squeezeSteps i = 1+(2+(12+51)) by rfl, runCancunFuel_add 1 _ _ _ hp,
    runCancunFuel_add 2 _ _ _ hl, runCancunFuel_add 12 _ _ _ hrun]
  simp only [squeezeLeaf, List.length_append, emitPush32_length, ← Nat.add_assoc]
  exact run_extractLane _ _ _ 0 _ _ ⟨tail,h₃⟩ rfl depth (by omega)
end Aurora.Target.ChainPackage.CancunShell
end
