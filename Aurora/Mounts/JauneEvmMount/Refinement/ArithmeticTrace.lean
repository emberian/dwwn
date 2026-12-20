module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Refinement.TableEncoding

/-! Fixed schedules for straight-line Cancun arithmetic. The instruction region
itself indexes each rule, so a schedule can only be used at a matching decode.
The costs and probes below are checked against the table evaluator. -/

set_option autoImplicit false
set_option maxRecDepth 4096

public section
namespace Aurora.Mounts.JauneEvmMount
open Aurora.Lift Regions

namespace Arithmetic

abbrev Stack := List EvmWord
abbrev Obs := IsaStepObs CancunValue

/-- Public state at a block boundary. The operands may differ between runs. -/
structure Boundary where
  pc : Nat
  gas : Nat
  depth : Nat

@[expose] def Boundary.state (p : Boundary) (w : CancunWorld) : CancunState :=
  ⟨w, p.gas, p.pc⟩

@[expose] def observation (pc fee : Nat) (reads : List Nat) (writes commits : Nat)
    (safe : Bool := true) : Obs where
  pc := num pc
  memAccesses := (reads.map fun i => (num i, 32)) ++ List.replicate writes (num 0, 32)
  isDoitSafe := safe
  specCapSafe := true
  committedCells := commits
  stepCycles := fee
  writeCount := writes

@[expose] def onTwo (op : CancunBinary) : Stack → Stack
  | x :: y :: xs => bv (binary op (word x) (word y)) :: xs
  | _ => []

@[expose] def onOne (op : CancunUnary) : Stack → Stack
  | x :: xs => bv (unary op (word x)) :: xs
  | _ => []

/-- A local, syntactic rule for a fixed-cost region. Only the public height,
gas and instruction plus its immediate are inspected. -/
inductive FixedStep : R → Boundary → Boundary → (Stack → Stack) → Obs → Prop where
  | binary {pc g n fee : Nat} (op : CancunBinary)
      (safe : doitBinary op = true) (paid : fee ≤ g) :
      FixedStep (bin op (k fee)) ⟨pc, g, n+2⟩ ⟨pc+1, g-fee, n+1⟩
        (onTwo op) (observation pc fee [0, 1] 1 1)
  | unary {pc g n fee : Nat} (op : CancunUnary)
      (safe : doitUnary op = true) (paid : fee ≤ g) :
      FixedStep (alu 1 (k fee) (.un op (b 2))) ⟨pc, g, n+1⟩ ⟨pc+1, g-fee, n+1⟩
        (onOne op) (observation pc fee [0] 1 1)
  | push {pc g n : Nat} (width : Nat) (x : EvmWord)
      (room : n < maxStackDepth) (paid : (if width == 0 then gasBase else gasVeryLow) ≤ g) :
      FixedStep (jauneCancunTableSem (.push width x)) ⟨pc, g, n⟩
        ⟨pc+1+width, g-(if width == 0 then gasBase else gasVeryLow), n+1⟩
        (List.cons x) (observation pc (if width == 0 then gasBase else gasVeryLow) [] 1 0)
  | pop {pc g n : Nat} (paid : gasBase ≤ g) :
      FixedStep (jauneCancunTableSem .pop) ⟨pc, g, n+1⟩ ⟨pc+1, g-gasBase, n⟩
        List.tail (observation pc gasBase [0] 0 0)

private theorem evalTwo (w : CancunWorld) (x y : EvmWord) (xs : Stack)
    (pc g fee : Nat) (op : CancunBinary) (paid : fee ≤ g) :
    evalStepRegion (bin op (k fee))
      (jauneCancunEnc ⟨{w with stack := x :: y :: xs}, g, pc⟩) =
    (.next (jauneCancunEnc ⟨{w with stack := onTwo op (x :: y :: xs)}, g-fee, pc+1⟩),
      observation pc fee [0, 1] 1 1 (doitBinary op)) := by
  have hp := decide_eq_true paid
  simp only [bin, alu, operands, pay, finish, advance, pop, push, k, b,
    evalStepRegion, evalStepRegionAux, evalPred, evalCommitStores, evalTerm,
    jauneCancunEnc, jauneCancunSig, load, store, pred, num, flag,
    listGetD, id_eq, Nat.zero_add, Nat.add_zero,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.isSome_some,
    Bool.toNat_true, beq_self_eq_true, hp, ↓reduceIte, List.nil_append,
    List.cons_append, termDoitSafe, predDoitSafe, doitPred, Bool.and_true]
  simp only [decide_eq_true_eq, paid, ↓reduceIte, List.all_nil, Bool.and_true, doitBinary]
  rfl

private theorem evalOne (w : CancunWorld) (x : EvmWord) (xs : Stack)
    (pc g fee : Nat) (op : CancunUnary) (paid : fee ≤ g) :
    evalStepRegion (alu 1 (k fee) (.un op (b 2)))
      (jauneCancunEnc ⟨{w with stack := x :: xs}, g, pc⟩) =
    (.next (jauneCancunEnc ⟨{w with stack := onOne op (x :: xs)}, g-fee, pc+1⟩),
      observation pc fee [0] 1 1 (doitUnary op)) := by
  have hp := decide_eq_true paid
  simp only [alu, operands, pay, finish, advance, pop, push, k, b,
    evalStepRegion, evalStepRegionAux, evalPred, evalCommitStores, evalTerm,
    jauneCancunEnc, jauneCancunSig, load, store, pred, num, flag,
    listGetD, id_eq, Nat.zero_add, Nat.add_zero,
    hp, ↓reduceIte, List.nil_append,
    List.cons_append, termDoitSafe, predDoitSafe, doitPred, Bool.and_true]
  simp only [decide_eq_true_eq, paid, ↓reduceIte, List.all_nil, Bool.and_true, doitBinary]
  rfl

private theorem evalPush (w : CancunWorld) (x : EvmWord) (pc g width : Nat)
    (hr : w.stack.length < maxStackDepth)
    (paid : (if width == 0 then gasBase else gasVeryLow) ≤ g) :
    let fee := if width == 0 then gasBase else gasVeryLow
    evalStepRegion (jauneCancunTableSem (.push width x)) (jauneCancunEnc ⟨w, g, pc⟩) =
    (.next (jauneCancunEnc ⟨{w with stack := x :: w.stack}, g-fee, pc+1+width⟩),
      observation pc fee [] 1 0) := by
  dsimp only
  have hp := decide_eq_true paid
  have hx : bv (word x) = x := by simp [bv, word, num]
  simp only [jauneCancunTableSem, room, pay, finish, push, k, b,
    evalStepRegion, evalStepRegionAux, evalPred, evalCommitStores, evalTerm,
    jauneCancunEnc, jauneCancunSig, load, store, pred, num,
    listGetD, id_eq, Nat.zero_add, Nat.add_zero, hp,
    ↓reduceIte, List.nil_append, List.cons_append, hx]
  simp only [decide_eq_true_eq, hr, paid, ↓reduceIte]
  rfl

private theorem evalPop (w : CancunWorld) (x : EvmWord) (xs : Stack)
    (pc g : Nat) (paid : gasBase ≤ g) :
    evalStepRegion (jauneCancunTableSem .pop)
      (jauneCancunEnc ⟨{w with stack := x :: xs}, g, pc⟩) =
    (.next (jauneCancunEnc ⟨{w with stack := xs}, g-gasBase, pc+1⟩),
      observation pc gasBase [0] 0 0) := by
  have hp := decide_eq_true paid
  simp only [jauneCancunTableSem, operands, pay, finish, advance, pop, k, b,
    evalStepRegion, evalStepRegionAux, evalPred, evalCommitStores, evalTerm,
    jauneCancunEnc, jauneCancunSig, load, store, pred, num, flag,
    listGetD, id_eq, Nat.zero_add, Nat.add_zero,
    hp, ↓reduceIte, List.nil_append]
  simp only [decide_eq_true_eq, paid, ↓reduceIte]
  rfl

theorem FixedStep.eval {r : R} {p q : Boundary} {f : Stack → Stack} {o : Obs}
    (h : FixedStep r p q f o) (w : CancunWorld) (len : w.stack.length = p.depth) :
    evalStepRegion r (jauneCancunEnc (p.state w)) =
      (.next (jauneCancunEnc (q.state {w with stack := f w.stack})), o) ∧
    (f w.stack).length = q.depth ∧ o.isClean = true := by
  cases h with
  | @binary pc g n fee op safe paid =>
    rcases hs : w.stack with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;>
      simp only [hs, List.length_nil, List.length_cons] at len
    · contradiction
    · omega
    have eq := evalTwo w x y xs pc g fee op paid
    rw [safe, ← hs, show {w with stack := w.stack} = w from rfl] at eq
    refine ⟨?_, ?_, rfl⟩
    · rw [← hs]; exact eq
    · simp only [onTwo, List.length_cons]; omega
  | @unary pc g n fee op safe paid =>
    rcases hs : w.stack with _ | ⟨x, xs⟩ <;>
      simp only [hs, List.length_nil, List.length_cons] at len
    · contradiction
    have eq := evalOne w x xs pc g fee op paid
    rw [safe, ← hs, show {w with stack := w.stack} = w from rfl] at eq
    refine ⟨?_, len, rfl⟩
    rw [← hs]; exact eq
  | @push pc g n width x hr paid =>
    exact ⟨evalPush w x pc g width (len.symm ▸ hr) paid, congrArg Nat.succ len, rfl⟩
  | @pop pc g n paid =>
    rcases hs : w.stack with _ | ⟨x, xs⟩ <;>
      simp only [hs, List.length_nil, List.length_cons] at len
    · contradiction
    have eq := evalPop w x xs pc g paid
    rw [← hs, show {w with stack := w.stack} = w from rfl] at eq
    exact ⟨eq, Nat.succ.inj len, rfl⟩

/-- A static derivation over the actual bytes, with one fixed observation per
instruction and a stack transformer independent of the environment. -/
inductive Block (code : List UInt8) :
    Boundary → Boundary → (Stack → Stack) → List Obs → Prop where
  | nil (p : Boundary) : Block code p p id []
  | cons {p q r : Boundary} {f g : Stack → Stack} {o : Obs} {tr : List Obs}
      (step : FixedStep (jauneCancunTableSem (decodeCancunAt code p.pc)) p q f o)
      (rest : Block code q r g tr) : Block code p r (g ∘ f) (o :: tr)

end Arithmetic

open Arithmetic

/-- The successful DIV region records a non-DOIT operation for all operands,
including zero divisors. -/
theorem evm_div_violates_doitSafe (w : CancunWorld) (x y : EvmWord) (xs : Stack)
    (pc g : Nat) (paid : gasLow ≤ g) :
    AllObsClean [(evalStepRegion (jauneCancunTableSem .div)
      (jauneCancunEnc ⟨{w with stack := x :: y :: xs}, g, pc⟩)).2] = false := by
  rw [jauneCancunTableSem, Arithmetic.evalTwo w x y xs pc g gasLow .div paid]
  rfl

/-- EXP already exposes the exponent-dependent charge when checking for
sufficient gas. Both the paid and the out-of-gas paths fail the check. -/
theorem evm_exp_violates_doitSafe (w : CancunWorld) (x y : EvmWord) (xs : Stack)
    (pc g : Nat) :
    AllObsClean [(evalStepRegion (jauneCancunTableSem .exp)
      (jauneCancunEnc ⟨{w with stack := x :: y :: xs}, g, pc⟩)).2] = false := by
  simp only [jauneCancunTableSem, bin, alu, operands, pay, finish, advance, pop, push, k, b,
    evalStepRegion, evalStepRegionAux, evalPred, evalCommitStores, evalTerm,
    jauneCancunEnc, jauneCancunSig, load, store, pred, num, flag,
    listGetD, id_eq, Nat.zero_add, Nat.add_zero, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.isSome_some, Bool.toNat_true, beq_self_eq_true,
    ↓reduceIte, List.nil_append, List.cons_append]
  split <;> first | rfl | split <;> rfl

end Aurora.Mounts.JauneEvmMount
