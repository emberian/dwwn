module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Surface.VerifierBase
public import Aurora.Surface.WordEval

/-!
# Topological wire correctness

A successful traversal emits one instruction per arena node. Wire indices
are exactly arena indices, including when arbitrarily many parents share a
child. The prefix invariant quantifies over all successful readbacks, so
recursive evaluation of an edge may use a smaller fuel than the root.
-/

public section

namespace Aurora.Surface.Core

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Core.ABT
open Aurora.Target.Receiver
open HomoiconicArena

private def PrefixCorrect (A : HomoiconicArena) (inputs tape : List UInt64) : Prop :=
  ∀ i, i < tape.length → ∀ f e, A.readAt f i = some e →
    vTapeGet u64RingModel tape i = evalWordABT inputs e

private theorem wire_last (tape : List UInt64) (v : UInt64) :
    vTapeGet u64RingModel (tape ++ [v]) tape.length = v := by
  simp [vTapeGet]

private theorem wire_earlier {tape : List UInt64} {i : Nat} (hi : i < tape.length) (v : UInt64) :
    vTapeGet u64RingModel (tape ++ [v]) i = vTapeGet u64RingModel tape i := by
  unfold vTapeGet
  rw [List.getElem?_append_left hi]

private theorem push_wire {A : HomoiconicArena} {inputs tape : List UInt64} {v : UInt64}
    (prev : PrefixCorrect A inputs tape)
    (next : ∀ f e, A.readAt (f+1) tape.length = some e → v = evalWordABT inputs e) :
    PrefixCorrect A inputs (tape ++ [v]) := by
  intro i hi f e read
  simp only [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
  · rw [wire_earlier h, prev i h f e read]
  · rw [wire_last]
    cases f with
    | zero => cases read
    | succ f => exact next f e read

/-- The first input is read from slot zero and copied onto the wire tape. -/
private theorem first_input_wire :
    let A := (empty.internNode24 (.bvar 0 false)).1
    A.Valid ∧ A.readAt 1 0 = some (.bvar 0) ∧ PrefixCorrect A [37] [37] := by
  refine ⟨(internNode24_spec empty empty_valid (.bvar 0 false) trivial (by decide)).1,
    rfl, push_wire (tape := []) (v := 37) (by intro i hi; cases hi) ?_⟩
  intro f e he
  change some (.bvar 0 : ABT) = some e at he
  cases he
  rfl

private theorem binary_wire {A : HomoiconicArena} {inputs tape : List UInt64}
    {b : BinPrim64} {l r : Nat}
    (prev : PrefixCorrect A inputs tape)
    (node : A.nodes[tape.length]? =
      some (.opNode (.kernel (.Prim64 (.bin b))) [(0,l), (0,r)] 1 false))
    (hl : l < tape.length) (hr : r < tape.length) :
    PrefixCorrect A inputs (tape ++
      [b.eval (vTapeGet u64RingModel tape l) (vTapeGet u64RingModel tape r)]) := by
  apply push_wire prev
  intro f e read
  rw [readAt, node] at read
  change (readKids (readAt A f) [0,0] [(0,l), (0,r)]).map
      (ABT.node (.Prim64 (.bin b))) = some e at read
  cases h₁ : A.readAt f l <;> cases h₂ : A.readAt f r <;>
    simp [readKids, h₁, h₂] at read <;> cases read
  rw [prev _ hl _ _ h₁, prev _ hr _ _ h₂, evalWordABT_bin]

private theorem emit_wire {A : HomoiconicArena} {n : ArenaNode24} {op : VOp UInt64}
    {inputs tape : List UInt64} (valid : A.Valid) (prev : PrefixCorrect A inputs tape)
    (node : A.nodes[tape.length]? = some n) (compile : wordNodeOp n = some op) :
    ∃ v, evalVOp u64RingModel inputs (tape, true) op = (tape ++ [v], true) ∧
      PrefixCorrect A inputs (tape ++ [v]) := by
  have scope : ScopedBelow tape.length n := by
    obtain ⟨hi, eq⟩ := Array.getElem?_eq_some_iff.mp node
    exact eq ▸ valid.scopes tape.length hi
  unfold wordNodeOp at compile
  split at compile
  · cases compile
    refine ⟨_, rfl, push_wire prev ?_⟩
    intro f e read
    rw [readAt, node] at read
    cases read
    rfl
  · cases compile
    refine ⟨_, rfl, push_wire prev ?_⟩
    intro f e read
    rw [readAt, node] at read
    cases read
    rfl
  · rename_i b l r
    have left : l < tape.length := scope.2 (0,l) (by simp)
    have right : r < tape.length := scope.2 (0,r) (by simp)
    have inv := binary_wire prev node left right
    cases b <;> cases compile
    · exact ⟨_, rfl, inv⟩
    · simp only [BinPrim64.eval, UInt64.sub_eq_add_neg] at inv
      exact ⟨_, rfl, inv⟩
    · exact ⟨_, rfl, inv⟩
  · cases compile

private theorem emit_suffix {A : HomoiconicArena} {inputs : List UInt64}
    (valid : A.Valid) (ns : List ArenaNode24) (ops : List (VOp UInt64))
    (compiled : ns.mapM wordNodeOp = some ops) (tape : List UInt64)
    (prev : PrefixCorrect A inputs tape)
    (pos : ∀ j, A.nodes[tape.length + j]? = ns[j]?) :
    ∃ out, ops.foldl (evalVOp u64RingModel inputs) (tape, true) = (out, true) ∧
      out.length = tape.length + ops.length ∧ ops.length = ns.length ∧
      PrefixCorrect A inputs out := by
  induction ns generalizing ops tape with
  | nil =>
    change some [] = some ops at compiled
    cases compiled
    exact ⟨tape, rfl, rfl, rfl, prev⟩
  | cons n ns ih =>
    rw [List.mapM_cons] at compiled
    cases h : wordNodeOp n with
    | none => rw [h] at compiled; contradiction
    | some op =>
      rw [h] at compiled
      cases rest : ns.mapM wordNodeOp with
      | none => rw [rest] at compiled; contradiction
      | some tail =>
        rw [rest] at compiled
        change some (op :: tail) = some ops at compiled
        cases compiled
        obtain ⟨v, step, next⟩ := emit_wire valid prev (pos 0) h
        have pos' : ∀ j, A.nodes[(tape ++ [v]).length + j]? = ns[j]? := by
          intro j
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using pos (j+1)
        obtain ⟨out, run, size, len, correct⟩ := ih tail rest _ next pos'
        refine ⟨out, ?_, ?_, congrArg Nat.succ len, correct⟩
        · rw [List.foldl_cons, step, run]
        · simp only [size, List.length_append, List.length_cons, List.length_nil]
          omega

private theorem read_bounded {A : HomoiconicArena} {i f : Nat} {e : ABT}
    (read : A.readAt f i = some e) : i < A.nodes.size := by
  by_cases hi : i < A.nodes.size
  · exact hi
  have noneAt : A.nodes[i]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hi)
  cases f <;> simp [readAt, noneAt] at read

/-- Every decoded slot is realized by its wire. The tape length equals the
program length, including for shared DAGs and empty arenas. -/
theorem wordWires_correct {A : HomoiconicArena} {ops : List (VOp UInt64)}
    (valid : A.Valid) (compiled : A.nodes.toList.mapM wordNodeOp = some ops)
    (inputs : List UInt64) :
    ∃ tape, evalVProg u64RingModel inputs ops = (tape, true) ∧
      tape.length = ops.length ∧
      ∀ i f e, A.readAt f i = some e →
        i < tape.length ∧ vTapeGet u64RingModel tape i = evalWordABT inputs e := by
  obtain ⟨tape, run, size, len, correct⟩ :=
    emit_suffix (inputs := inputs) valid _ _ compiled []
      (by intro i hi; cases hi) (by intro j; simp)
  simp only [List.length_nil, Nat.zero_add] at size
  refine ⟨tape, run, size, ?_⟩
  intro i f e read
  have hi : i < tape.length := by
    rw [size, len, Array.length_toList]
    exact read_bounded read
  exact ⟨hi, correct i hi f e read⟩

private theorem check_claim (inputs tape : List UInt64) (i : Nat) (hi : i < tape.length)
    (claim : UInt64) :
    (List.foldl (evalVOp u64RingModel inputs) (tape, true)
      [.loadConst claim, .subWires i tape.length, .assertZero (tape.length + 1)]).2 = true ↔
      vTapeGet u64RingModel tape i = claim := by
  simp only [List.foldl, evalVOp, wire_last, wire_earlier hi, Bool.true_and]
  rw [show tape.length + 1 = (tape ++ [claim]).length by simp, wire_last, decide_eq_true_eq]
  exact ⟨Aurora.Choreo.CommRingAlgebra.eq_of_sub_eq_zero u64RingModel,
    fun h => h ▸ Aurora.Choreo.CommRingAlgebra.sub_self u64RingModel _⟩

/-- The final assertion accepts exactly the projected arithmetic value. -/
theorem wordWires_sound {A : HomoiconicArena} {root : CamHandle} {e : ABT}
    {ops : List (VOp UInt64)} (valid : A.Valid)
    (read : A.uninternABT A.nodes.size root = some e)
    (compiled : A.nodes.toList.mapM wordNodeOp = some ops)
    (inputs : List UInt64) (claim : UInt64) :
    (evalVProg u64RingModel inputs (ops ++
      [.loadConst claim, .subWires root.toNat ops.length, .assertZero (ops.length + 1)])).2 = true ↔
      evalWordABT inputs e = claim := by
  obtain ⟨tape, run, size, correct⟩ := wordWires_correct valid compiled inputs
  obtain ⟨hi, val⟩ := correct root.toNat A.nodes.size e read
  unfold evalVProg at run ⊢
  rw [List.foldl_append, run, ← size, check_claim _ _ _ hi, val]

end Aurora.Surface.Core
