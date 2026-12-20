module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.ZkBook.Constraints

/-! # Direct word execution of the compiled CSR regions

A residual block reads three public input words, executes its two binary
instructions in order and exports one residual. The consumer checks the
complete five-wire layout before using it, including the types and source
and target indices of both instructions. Operators are read from the CSR.
No row, replay result or proof is passed to the graph interpreter. -/

set_option backward.match.sparseCases false

public section
namespace Aurora.Lithium.ZkCircuit

open Aurora.Core Aurora.Core.Syntax Aurora.Core.OpenHypergraph

@[expose] def serializeWords : List Row → List Nat
  | [] => []
  | r :: rest => r.left :: r.slack :: r.right :: serializeWords rest

variable {Sig : AlgSig}

/-- Run the operations from a pair of edges. Both use the same word type.
Refuse unrepresentable inputs instead of reducing them modulo the port size. -/
@[expose] def wordBlock (a b : HOp Sig) (ds : List (WireDecl Sig))
    (x y z : Nat) : Bool :=
  match a, b with
  | .bvPrim w op, .bvPrim v op' =>
    decide (w = v ∧ 0 < w ∧ ds = List.replicate 5 ⟨.word w, .linExact, .pub⟩ ∧
      x < 2^w ∧ y < 2^w ∧ z < 2^w) &&
    let tmp := evalBvBin op (BitVec.ofNat w x) (BitVec.ofNat w y)
    decide (evalBvBin op' tmp (BitVec.ofNat w z) = 0#w)
  | _, _ => false

/-- A streaming evaluator for SSA chains of independent residuals. No
intermediate array is needed because each temporary has one immediate use. -/
@[expose] def runWords (i : Nat) (ws : List (WireDecl Sig))
    (es : List (HEdge Sig)) (ins outs : List Nat) : List Nat → Bool
  | [] => ws.isEmpty && es.isEmpty && ins.isEmpty && outs.isEmpty
  | x :: y :: z :: rest =>
    match es with
    | e :: f :: tail =>
      decide (ins.take 3 = [i,i+1,i+2] ∧ outs.head? = some (i+4) ∧
        e.srcs = [i,i+1] ∧ e.tgts = [i+3] ∧ f.srcs = [i+3,i+2] ∧ f.tgts = [i+4]) &&
      wordBlock e.op f.op (ws.take 5) x y z &&
      runWords (i+5) (ws.drop 5) tail (ins.drop 3) (outs.drop 1) rest
    | _ => false
  | _ => false

@[expose] def runCsr (g : HHg Sig) (inputs : List Nat) : Bool :=
  match ofHg g with
  | none => false
  | some n => n.padInputs.isEmpty && runWords 0 n.wires n.edges n.inputs n.outputs inputs

private theorem block_iff (r : Row) :
    wordBlock (Sig := stdAlgSig) (.bvPrim r.width .add) (.bvPrim r.width .bitXor)
      (List.replicate 5 ⟨.word r.width, .linExact, .pub⟩) r.left r.slack r.right = true ↔
      r.Valid := by
  have fits : max (r.left + r.slack) r.right < 2 ^ r.width := Nat.lt_log2_self
  have h := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) fits
  have hx := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
  have hy := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h
  have hz := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) fits
  have pos : 0 < r.width := Nat.succ_pos _
  simp only [wordBlock, Bool.and_eq_true, decide_eq_true_eq, hx, hy, hz, pos,
    and_self, true_and]
  try rw [evalBvBin_bitXor]
  exact r.residual_zero_iff

private theorem runWords_iff (rs : List Row) (i : Nat) :
    let n := netAt rs i
    runWords i n.wires n.edges n.inputs n.outputs (serializeWords rs) = true ↔ Valid rs := by
  induction rs generalizing i with
  | nil => exact iff_of_true rfl valid_nil
  | cons r rs ih =>
    simp only [serializeWords, netAt, runWords, List.take_succ_cons, List.take_zero,
      List.head?_cons, List.drop_succ_cons, List.drop_zero, decide_eq_true_eq,
      Bool.and_eq_true, and_self, true_and, valid_cons]
    exact and_congr (block_iff r) (ih (i+5))

theorem runCsr_iff (rs : List Row) (st : MachineState) :
    runCsr (csr rs) (serializeWords rs) = true ↔
      (evalSem (serialize rs) .nil st (compile rs)).1 = .ok true st := by
  have pads : (net rs).padInputs = [] := by cases rs <;> rfl
  rw [runCsr, csr_preserves_net, evalSem_iff]
  simp only [pads, List.isEmpty_nil, Bool.true_and]
  exact runWords_iff rs 0

end Aurora.Lithium.ZkCircuit
end
