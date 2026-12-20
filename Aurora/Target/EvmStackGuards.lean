module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.EvmStackSched

/-!
# Exact calldata guards on the Cancun operand stack

The running Boolean sits above the modulus. After each range check the two
slots are restored, even for missing bytes, whose zero padding cannot undo a
failed length check.
-/

set_option autoImplicit false
public section

namespace Aurora.Target.JauneEvm.StackSched

open Aurora.Mounts.JauneEvmMount (boolToWord evmLt readWordBE)
open StackMount

private theorem guard_length (modulusP arity : Nat) (data : List UInt8)
    (ha : 32 * arity < evmWordMod) (hd : data.length < evmWordMod) :
    stackRun data [] [push modulusP, .calldatasize, push (32 * arity), .eq] =
      some [boolToWord (decide (data.length = 32 * arity)), BitVec.ofNat 256 modulusP] := by
  unfold evmWordMod at ha hd
  have h : (BitVec.ofNat 256 (32 * arity) == BitVec.ofNat 256 data.length) =
      decide (data.length = 32 * arity) := by
    rw [Bool.beq_eq_decide_eq, decide_eq_decide, BitVec.toNat_eq, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hd]
    exact eq_comm
  change some [boolToWord (BitVec.ofNat 256 (32 * arity) == BitVec.ofNat 256 data.length),
    BitVec.ofNat 256 modulusP] = _
  rw [h]

private theorem guard_word (modulusP : Nat) (hm : modulusP < evmWordMod)
    (data : List UInt8) (i : Nat)
    (hi : 32 * i < evmWordMod) (acc : Bool) :
    stackRun data [boolToWord acc, BitVec.ofNat 256 modulusP]
        [.dup 2, push (32 * i), .calldataload, .lt, .andOp] =
      some [boolToWord (acc && decide (readInput data i < modulusP)), BitVec.ofNat 256 modulusP] := by
  have bits (a b : Bool) : (boolToWord a &&& boolToWord b) = boolToWord (b && a) := by
    cases a <;> cases b <;> rfl
  have off : (BitVec.ofNat 256 (32 * i)).toNat = 32 * i := Nat.mod_eq_of_lt hi
  change some [evmLt (readWordBE (fun j => data.getD j 0) (BitVec.ofNat 256 (32 * i)).toNat)
    (BitVec.ofNat 256 modulusP) &&& boolToWord acc, BitVec.ofNat 256 modulusP] = _
  have hv : (BitVec.ofNat 256 modulusP).toNat = modulusP := Nat.mod_eq_of_lt hm
  rw [off, evmLt, bits, hv]
  rfl

private theorem guard_words (modulusP : Nat) (hm : modulusP < evmWordMod)
    (data : List UInt8) (indices : List Nat)
    (hs : ∀ i ∈ indices, 32 * i < evmWordMod) (acc : Bool) :
    stackRun data [boolToWord acc, BitVec.ofNat 256 modulusP]
        (indices.flatMap fun i => [.dup 2, push (32 * i), .calldataload, .lt, .andOp]) =
      some [boolToWord (acc && (indices.map (readInput data)).all (fun x => decide (x < modulusP))),
        BitVec.ofNat 256 modulusP] := by
  induction indices generalizing acc with
  | nil => rw [List.map_nil, List.all_nil, Bool.and_true]; rfl
  | cons i is ih =>
    rw [List.flatMap_cons, run_append (guard_word modulusP hm data i (hs i (.head _)) acc),
      ih (fun j hj => hs j (.tail _ hj)), List.map_cons, List.all_cons, Bool.and_assoc]

/-- No arity or range violation is lost by combining rejection sites. -/
theorem guards_sound (arity : Nat) (data : List UInt8)
    (ha : 32 * arity < evmWordMod) (hd : data.length < evmWordMod)
    (modulusP : Nat := p251) (hm : modulusP < evmWordMod := by decide) :
    stackRun data [] (guards arity modulusP) =
      some [boolToWord (canonical arity data modulusP), BitVec.ofNat 256 modulusP] := by
  rw [guards, run_append (guard_length modulusP arity data ha hd)]
  apply guard_words modulusP hm
  intro i hi
  exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (List.mem_range.mp hi) (by decide)) ha

/-- The guard and the source evaluator use the same user-supplied bound.
Sixteen squared is one modulo seventeen, while seventeen itself must be
rejected before arithmetic reduction. Also exercise the 192-bit ABI cut. -/
theorem modulus_guard_regression :
    let sq := [Aurora.Core.Syntax.VOp.loadInput 0, .mulWires 0 0, .loadConst 1,
      .subWires 1 2, .assertZero 3]
    let ok := List.replicate 31 (0 : UInt8) ++ [16]
    let bad := List.replicate 31 (0 : UInt8) ++ [17]
    accepts 1 sq ok 17 = true ∧ accepts 1 sq ok = false ∧
    stackRun bad [] (guards 1 17) = some [0, 17] ∧
    canonical 1 (List.replicate 8 0 ++ List.replicate 24 255) (2^192) = true ∧
    canonical 1 (List.replicate 7 0 ++ [1] ++ List.replicate 24 0) (2^192) = false := by
  decide +kernel

end Aurora.Target.JauneEvm.StackSched
end
