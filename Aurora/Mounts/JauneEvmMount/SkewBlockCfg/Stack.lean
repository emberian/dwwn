module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Runtime.StepAndFrame

/-!
An entry stack of height `pop + k` leaves `push + k` words at the exit.
The block may touch the top `pop` words and may grow by `peak` words at any
intermediate point. Compute this signature before any operand values are known.
-/

set_option autoImplicit false
public section
namespace Aurora.Mounts.JauneEvmMount.SkewBlockCfg

structure StackEffect where
  pop : Nat
  push : Nat
  peak : Nat
  deriving DecidableEq, Repr

@[expose] def StackEffect.Fits (e : StackEffect) (n : Nat) : Prop :=
  e.pop ≤ n ∧ n + e.peak ≤ maxStackDepth

instance (e : StackEffect) (n : Nat) : Decidable (e.Fits n) :=
  inferInstanceAs (Decidable (e.pop ≤ n ∧ n + e.peak ≤ maxStackDepth))

@[expose] def StackEffect.after (e : StackEffect) (n : Nat) : Nat :=
  n - e.pop + e.push

/-- Internal outputs satisfy the next block's demand first. Translate the
second peak back to the entry height before taking the maximum. -/
@[expose] def StackEffect.seq (a b : StackEffect) : StackEffect where
  pop := a.pop + (b.pop - a.push)
  push := b.push + (a.push - b.pop)
  peak := max a.peak (a.push + b.peak - a.pop)

theorem StackEffect.fits_seq {a b : StackEffect} {n : Nat} :
    (a.seq b).Fits n ↔ a.Fits n ∧ b.Fits (a.after n) := by
  simp only [Fits, seq, after]
  omega

theorem StackEffect.after_seq {a b : StackEffect} {n : Nat} (h : (a.seq b).Fits n) :
    (a.seq b).after n = b.after (a.after n) := by
  have hpop := h.1
  simp only [seq, after] at hpop ⊢
  omega

/-- DUP reads down to its one-based depth. SWAP exchanges the top and the
word at that depth below it. Opcode validity is checked by the decoder. -/
@[expose] def opEffect : CancunOp → StackEffect
  | .stop | .jumpdest | .invalid => ⟨0, 0, 0⟩
  | .push .. | .caller | .callvalue | .calldatasize | .pc | .msize | .gas => ⟨0, 1, 1⟩
  | .dup d => ⟨d, d+1, 1⟩
  | .swap d => ⟨d+1, d+1, 0⟩
  | .pop | .jump => ⟨1, 0, 0⟩
  | .iszero | .notOp | .calldataload | .mload | .sload | .tload => ⟨1, 1, 0⟩
  | .mstore | .mstore8 | .sstore | .tstore | .jumpi | .ret | .revert => ⟨2, 0, 0⟩
  | .add | .mul | .sub | .div | .sdiv | .mod | .smod | .exp | .signextend
  | .lt | .gt | .slt | .sgt | .eq | .andOp | .orOp | .xorOp | .byteOp
  | .shl | .shr | .sar | .mulfield | .keccak256 => ⟨2, 1, 0⟩
  | .addmod | .mulmod => ⟨3, 1, 0⟩
  | .calldatacopy | .codecopy | .mcopy => ⟨3, 0, 0⟩

@[expose] def stackEffect : List CancunOp → StackEffect
  | [] => ⟨0, 0, 0⟩
  | op :: ops => (opEffect op).seq (stackEffect ops)

/-- Peel a single instruction's bounds and pass the remainder through a
proof argument. The recursive evaluator need not check the height again. -/
theorem fits_cons {op : CancunOp} {ops : List CancunOp} {n : Nat} :
    (stackEffect (op :: ops)).Fits n ↔
      (opEffect op).Fits n ∧ (stackEffect ops).Fits ((opEffect op).after n) :=
  StackEffect.fits_seq

theorem after_cons {op : CancunOp} {ops : List CancunOp} {n : Nat}
    (h : (stackEffect (op :: ops)).Fits n) :
    (stackEffect (op :: ops)).after n = (stackEffect ops).after ((opEffect op).after n) :=
  StackEffect.after_seq (a := opEffect op) (b := stackEffect ops) h

/-- Exact bounds at any cut, including a diamond arm's entry or exit. -/
theorem fits_append {xs ys : List CancunOp} {n : Nat} :
    (stackEffect (xs ++ ys)).Fits n ↔
      (stackEffect xs).Fits n ∧ (stackEffect ys).Fits ((stackEffect xs).after n) := by
  induction xs generalizing n with
  | nil =>
    simp only [List.nil_append, stackEffect, StackEffect.Fits, StackEffect.after]
    omega
  | cons op xs ih =>
    rw [List.cons_append, fits_cons, ih, fits_cons]
    constructor
    · rintro ⟨ho, hx, hy⟩
      have h := fits_cons.mpr ⟨ho, hx⟩
      exact ⟨⟨ho, hx⟩, by rw [after_cons h]; exact hy⟩
    · rintro ⟨⟨ho, hx⟩, hy⟩
      rw [after_cons (fits_cons.mpr ⟨ho, hx⟩)] at hy
      exact ⟨ho, hx, hy⟩

theorem after_append {xs ys : List CancunOp} {n : Nat} (h : (stackEffect (xs ++ ys)).Fits n) :
    (stackEffect (xs ++ ys)).after n = (stackEffect ys).after ((stackEffect xs).after n) := by
  induction xs generalizing n with
  | nil => rfl
  | cons op xs ih =>
    have ha := (fits_append.mp h).1
    rw [List.cons_append] at h ⊢
    rw [after_cons h, ih (fits_cons.mp h).2, after_cons ha]

private theorem swap_depth {xs ys : List EvmWord} {d : Nat} (h : stackSwapAt xs d = some ys) :
    d + 1 ≤ xs.length := by
  cases xs with
  | nil => cases h
  | cons top rest =>
    cases hget : rest[d - 1]? with
    | none => simp [stackSwapAt, hget] at h
    | some target =>
      obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hget
      rw [List.length_cons]
      omega

set_option maxHeartbeats 750000 in
/-- The height prediction is exact for every successful operation in the
mounted interpreter, including shuffles and memory/storage operations. -/
theorem apply_height {op : CancunOp} {w w' : CancunWorld} {pc gas : Nat}
    {spans : List (Nat × Nat)} {cost nextPc : Nat}
    (h : cancunApplyOp op w pc gas = some (w', spans, cost, nextPc)) :
    w'.stack.length = (opEffect op).after w.stack.length := by
  cases op <;> unfold cancunApplyOp at h <;> dsimp only at h
  all_goals
    repeat' first | split at h | contradiction
  all_goals
    injection h with he
    cases he
    simp only [opEffect, StackEffect.after]
  all_goals
    first
    | rfl
    | (rename_i hs; have hd := swap_depth hs; rw [stackSwapAt_length hs]; omega)
    | (rename_i hg; obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hg;
       rw [List.length_cons]; omega)
    | (simp_all only [List.length_cons] <;> omega)

/-- The lock leaves one word on the stack, but needs two slots en route. -/
theorem transient_lock_peak :
    let e := stackEffect [.push 1 1, .push 0 0, .tstore, .push 0 0, .tload]
    e = ⟨0, 1, 2⟩ ∧ e.Fits 1022 ∧ ¬ e.Fits 1023 := by
  decide

end Aurora.Mounts.JauneEvmMount.SkewBlockCfg
