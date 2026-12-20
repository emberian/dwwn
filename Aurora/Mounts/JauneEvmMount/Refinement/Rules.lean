module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Refinement.TableEncoding

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace Aurora.Mounts.JauneEvmMount

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift

open Regions

namespace StepRules

theorem word_zero (x : EvmWord) : (x.toNat == 0) = (x == 0#256) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_zero]

theorem roundtrip (w : EvmWord) : BitVec.ofNat 256 w.toNat = w := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem move_fee (size dst src n : Nat) :
    moveGas size dst src n = gasVeryLow + gasCopy * ceilDiv n 32 +
      memoryExpansionCost size (if decide (dst < src) then src else dst) n := rfl

end StepRules

/-- A single decoded instruction, including all fault and halt outcomes. -/
@[expose] def StepSound (op : CancunOp) : Prop :=
  ∀ s : CancunState, decodeCancunAt s.world.code s.pc = op →
    (jauneCancunStep s).mapState jauneCancunEnc =
      (evalStepRegion (jauneCancunTableSem op) (jauneCancunEnc s)).1

inductive StepFamily where
  | arith | bitwise | memKeccak | storage | ctrlStack

set_option backward.match.sparseCases false in
@[expose] def stepFamily : CancunOp → StepFamily
  | .add | .mul | .sub | .div | .sdiv | .mod | .smod | .exp | .signextend | .addmod | .mulmod | .mulfield => .arith
  | .lt | .gt | .slt | .sgt | .eq | .iszero | .andOp | .orOp | .xorOp | .notOp | .byteOp | .shl | .shr | .sar => .bitwise
  | .keccak256 | .calldataload | .calldatacopy | .codecopy | .mload | .mstore | .mstore8 | .mcopy | .ret | .revert => .memKeccak
  | .sload | .sstore | .tload | .tstore => .storage
  | _ => .ctrlStack

namespace StepRules

/-- Replace the decoder once with the fetched opcode. -/
scoped macro "decodeCancunStep " s:ident : tactic =>
  `(tactic| (intro $s hFetch; unfold jauneCancunStep; rw [hFetch]; clear hFetch))

/-- Reduce the finite region skeleton after exposing the stack shape.
One shared rule handles meter, branch and simultaneous-commit semantics.
The data operations on 256-bit words remain symbolic. -/
scoped macro "normalizeCancunStep" : tactic =>
  `(tactic| (
  all_goals
    simp_all only [jauneCancunTableSem, bin, alu, operands, room, produce, validJump, writeSlot,
      copy, Regions.exit, expansion, pay, finish, advance, pop, push, bad, pair, k, b,
      Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append,
      evalStepRegion, evalStepRegionAux, evalPred, evalCommitStores, evalTerm,
      jauneCancunEnc, jauneCancunSig, load, store, unary, binary, pred, word, bv, num,
      flag, show ∀ x : Bool, (x.toNat == 1) = x by intro x; cases x <;> rfl,
      List.map, updateRegs, listGetD, id_eq, Nat.zero_add, Nat.add_zero,
      Nat.zero_le, decide_true, roundtrip, word_zero, cancunApplyOp, move_fee,
      show (2 == (1 : Nat)) = false by decide, EvmMem.loadWord, EvmMem.readSlice, IsaStepOutcome.mapState,
      stackSwapAt, CancunWorld.rollback, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.getElem?_nil, Option.isSome_some, Option.isSome_none,
      Option.getD_some, List.drop_succ_cons, List.drop_zero,
      Nat.succ_sub_one, Nat.reduceAdd, beq_self_eq_true,
      show ∀ d : Nat, (d + 1 == 0) = false by intro d; simp]
  all_goals
    first
    | rfl
    | simp_all only [decide_eq_true_eq, decide_eq_false_iff_not, ↓reduceIte] <;> rfl
  ))

end StepRules

end Aurora.Mounts.JauneEvmMount
