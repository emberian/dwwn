module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.CutAssign
public import Aurora.Rewrite.Supercompile

public section

namespace Aurora.Rewrite.CutDp

open Aurora.Prelude
open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Meta.Stage
open Aurora.Proof.MBP
open Aurora.Proof.FoldCore
open Aurora.Choreo
open Aurora.Rewrite
open Aurora.Rewrite.Supercompile
open Aurora.Rewrite.CutAssign

/-! ## Guard-preserving affine loop folding

The accumulator is ring variable zero. An invariant control register chooses
one of two translations. Resolve the guard in each direction, then keep the
choice of increment in the output graph. -/

/-- Normalize a driven body to the coefficients (a,b) of a*x+b.
A product is affine if either factor is constant. Reject residual tests
and unbound ring variables rather than fabricating a value for them. -/
@[expose] def affineCoeffs? {R : Type} [DecidableEq R] (C : CommRingModel R) :
    SymExpr R → Option (R × R)
  | .const b => some (C.zero, b)
  | .var 0 => some (C.one, C.zero)
  | .add l r => do
    let x ← affineCoeffs? C l
    let y ← affineCoeffs? C r
    return (C.add x.1 y.1, C.add x.2 y.2)
  | .mul l r => do
    let x ← affineCoeffs? C l
    let y ← affineCoeffs? C r
    if x.1 = C.zero then some (C.mul x.2 y.1, C.mul x.2 y.2)
    else if y.1 = C.zero then some (C.mul y.2 x.1, C.mul y.2 x.2)
    else none
  | .var (_+1) => none

theorem affineCoeffs?_sound {R : Type} [DecidableEq R] (C : CommRingModel R)
    (ρ : Nat → R) {e : SymExpr R} {ab : R × R}
    (h : affineCoeffs? C e = some ab) :
    evalSymExpr C ρ e = C.add (C.mul ab.1 (ρ 0)) ab.2 := by
  induction e generalizing ab with
  | const b =>
    cases h
    rw [C.zero_mul, C.zero_add]
    rfl
  | var i =>
    cases i with
    | zero =>
      cases h
      rw [C.one_mul, C.add_zero]
      rfl
    | succ => cases h
  | add l r ihl ihr =>
    simp only [affineCoeffs?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, he⟩ := h
    cases he
    simp only [evalSymExpr, ihl hx, ihr hy, C.right_distrib, C.add_assoc]
    rw [← C.add_assoc x.2, C.add_comm x.2, C.add_assoc]
  | mul l r ihl ihr =>
    simp only [affineCoeffs?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, he⟩ := h
    rw [evalSymExpr, ihl hx, ihr hy]
    split at he
    · rename_i hz
      cases he
      simp only [hz, C.zero_mul, C.zero_add, C.left_distrib, C.mul_assoc]
    · split at he
      · rename_i hz
        cases he
        rw [hz, C.zero_mul, C.zero_add, C.mul_comm, C.left_distrib, ← C.mul_assoc]
      · cases he

/-- The bounded translation rule requires a unit coefficient, including
when normalization discovers it through cancellation or distributivity. -/
@[expose] def extractAffineStep? {R : Type} [DecidableEq R] (C : CommRingModel R)
    (body : DriveExpr R) : Option R := do
  let a ← arithmeticArm? body
  let p ← affineCoeffs? C a
  if p.1 = C.one then some p.2 else none

theorem extractAffineStep?_sound {R : Type} [DecidableEq R] (C : CommRingModel R)
    (ρ : Nat → R) (u : Nat → UInt64) {e : DriveExpr R} {d : R}
    (h : extractAffineStep? C e = some d) :
    evalDriveExpr C ρ u e = C.add (ρ 0) d := by
  cases e with
  | ite => cases h
  | arm a =>
    simp only [extractAffineStep?, arithmeticArm?, Option.bind_eq_bind, Option.bind_some,
      Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, he⟩ := h
    split at he
    · rename_i h1
      cases he
      rw [evalDriveExpr, affineCoeffs?_sound C ρ hp, h1, C.one_mul]
    · cases he

theorem extractAffineStep?_driven_sound {R : Type} [DecidableEq R] (C : CommRingModel R)
    (ρ : Nat → R) (u : Nat → UInt64) (facts : Restrictions) (body : DriveExpr R)
    (d : R) (h : facts.Holds u)
    (ok : extractAffineStep? C (driveWithRestrictions facts body) = some d) :
    sourceStep C u body ρ = fun x => C.add x d := by
  funext x
  unfold sourceStep
  rw [← driveWithRestrictions_sound C _ u facts body h]
  exact extractAffineStep?_sound C _ u ok

/-- Repeated guard tests exercise propagation of both positive and
negative path facts through the driver. -/
@[expose] def guardedStep {R : Type} (δ bad : R) : DriveExpr R :=
  let step := DriveExpr.ite 0 1 (.add (.var 0) (.const δ)) (.add (.var 0) (.const bad))
  .ite 0 1 step step

/-- Select the accumulated increment at run time, then add it once.
The two constant inputs of the mux keep the raw degree at one. -/
@[expose] def foldedDag {R : Type} (yes no : R) : PolDag R :=
  ⟨[⟨.input 0, .neg⟩, ⟨.const yes, .neg⟩, ⟨.const no, .neg⟩, ⟨.mux 0 1 2, .neg⟩,
    ⟨.add 0 3, .pos⟩], [4]⟩

@[expose] def guardedIncrements? {R : Type} [DecidableEq R] (C : CommRingModel R)
    (body : DriveExpr R) : Option (R × R) := do
  let yes ← extractAffineStep? C (driveWithRestrictions (Restrictions.empty.addEq 0 1) body)
  let no ← extractAffineStep? C (driveWithRestrictions (Restrictions.empty.addNe 0 1) body)
  return (yes, no)

@[expose] def foldGuardedLoop? {R : Type} [DecidableEq R] (C : CommRingModel R)
    (body : DriveExpr R) (n : Nat) : Option (PolDag R) := do
  let (yes, no) ← guardedIncrements? C body
  return foldedDag (ringNatScale C n yes) (ringNatScale C n no)

private theorem extract_add {R : Type} [DecidableEq R] (C : CommRingModel R) (v : R) :
    extractAffineStep? C (.add (.var 0) (.const v)) = some v := by
  change (do
    let p ← affineCoeffs? C (.add (.var 0) (.const v))
    if p.1 = C.one then some p.2 else none) = some v
  simp [affineCoeffs?, C.add_zero, C.zero_add]

theorem guardedIncrements?_step {R : Type} [DecidableEq R] (C : CommRingModel R)
    (δ bad : R) : guardedIncrements? C (guardedStep δ bad) = some (δ, bad) := by
  have pos : driveWithRestrictions (Restrictions.empty.addEq 0 1) (guardedStep δ bad) =
      .add (.var 0) (.const δ) := rfl
  have neg : driveWithRestrictions (Restrictions.empty.addNe 0 1) (guardedStep δ bad) =
      .add (.var 0) (.const bad) := rfl
  rw [guardedIncrements?, pos, neg, extract_add, extract_add]
  rfl

theorem foldGuardedLoop?_step {R : Type} [DecidableEq R] (C : CommRingModel R)
    (δ bad : R) (n : Nat) :
    foldGuardedLoop? C (guardedStep δ bad) n =
      some (foldedDag (ringNatScale C n δ) (ringNatScale C n bad)) := by
  rw [foldGuardedLoop?, guardedIncrements?_step]
  rfl

/-- The Boolean port denotes the actual test on the invariant register. -/
theorem foldGuardedLoop?_sound {R : Type} [DecidableEq R] (C : CommRingModel R)
    (body : DriveExpr R) (n : Nat) (d : PolDag R)
    (ok : foldGuardedLoop? C body n = some d)
    (env : Nat → R) (condEnv : Nat → Bool) (u : Nat → UInt64)
    (flag : condEnv 0 = (u 0 == 1)) :
    evalPolDag C env condEnv d = [iterLoop (sourceStep C u body env) n (env 0)] := by
  simp only [foldGuardedLoop?, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨⟨yes, no⟩, hinc, hd⟩ := ok
  simp only [guardedIncrements?, Option.bind_eq_bind, Option.bind_eq_some_iff] at hinc
  obtain ⟨_, hy, _, hn, h⟩ := hinc
  cases h
  cases hd
  change [C.add (env 0) (if condEnv 0 then ringNatScale C n yes else ringNatScale C n no)] = _
  rw [flag]
  cases hh : (u 0 == 1) with
  | true =>
    have holds : (Restrictions.empty.addEq 0 1).Holds u := by
      intro c h
      rcases List.mem_cons.mp h with rfl | h
      · exact beq_iff_eq.mp hh
      · cases h
    rw [extractAffineStep?_driven_sound C env u _ body yes holds hy, affAccumLoop_folded_eq]
    rfl
  | false =>
    have holds : (Restrictions.empty.addNe 0 1).Holds u := by
      intro c h
      rcases List.mem_cons.mp h with rfl | h
      · exact beq_eq_false_iff_ne.mp hh
      · cases h
    rw [extractAffineStep?_driven_sound C env u _ body no holds hn, affAccumLoop_folded_eq]
    rfl

/-- Select a normalized increment with the checked public bit in slot 1,
then scale in the target ring. Delaying the scale until after lowering
avoids narrowing n·d to the host word before field evaluation. -/
@[expose] def guardedLoopVops? {R : Type} [DecidableEq R] (C : CommRingModel R)
    (body : DriveExpr R) (factor : R) : Option (List (VOp R)) := do
  let (a, b) ← guardedIncrements? C body
  return [.loadInput 0, .loadInput 1, .loadInput 2, .loadConst C.one,
    .subWires 1 3, .mulWires 1 4, .assertZero 5,
    .loadConst a, .loadConst b, .subWires 6 7, .mulWires 1 8,
    .addWires 7 9, .scaleWire factor 10,
    .addWires 0 11, .subWires 12 2, .assertZero 13]

private theorem scale_multiple {R : Type} (C : CommRingModel R) (n : Nat) (d : R) :
    C.mul (ringNatScale C n C.one) d = ringNatScale C n d := by
  induction n with
  | zero => exact C.zero_mul d
  | succ n ih => rw [ringNatScale, C.right_distrib, ih, C.one_mul, ringNatScale]

/-- No input at slot 1 bypasses the Booleanity equation. -/
theorem guardedLoopVops?_checkedBit {R : Type} [DecidableEq R] (C : CommRingModel R)
    (body : DriveExpr R) (k : R) (ops : List (VOp R))
    (ok : guardedLoopVops? C body k = some ops)
    (x sel claim : R) (accept : (evalVProg C [x, sel, claim] ops).2 = true) :
    C.mul sel (C.add sel (C.neg C.one)) = C.zero := by
  simp only [guardedLoopVops?, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨⟨a,b⟩, _, h⟩ := ok
  cases h
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp accept).1

/-- The dynamic verifier accepts exactly the claimed result of n steps on
the original guarded expression. The selector is the same bit as the
Boolean port in the Core lowering. -/
theorem guardedLoopVops?_sound {R : Type} [DecidableEq R] (C : CommRingModel R)
    (body : DriveExpr R) (n : Nat) (ops : List (VOp R))
    (ok : guardedLoopVops? C body (ringNatScale C n C.one) = some ops)
    (env : Nat → R) (u : Nat → UInt64) (claim : R) :
    (evalVProg C [env 0, C.ofBool (u 0 == 1), claim] ops).2 = true ↔
      iterLoop (sourceStep C u body env) n (env 0) = claim := by
  simp only [guardedLoopVops?, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨⟨a,b⟩, hab, h⟩ := ok
  cases h
  have folded : foldGuardedLoop? C body n =
      some (foldedDag (ringNatScale C n a) (ringNatScale C n b)) := by
    rw [foldGuardedLoop?, hab]
    rfl
  have corr := List.cons.inj (foldGuardedLoop?_sound C body n _ folded env
    (fun _ => (u 0 == 1)) u rfl :
    [C.add (env 0) (if u 0 == 1 then ringNatScale C n a else ringNatScale C n b)] = _)
  have value : C.add (env 0) (if u 0 == 1 then ringNatScale C n a else ringNatScale C n b) =
      iterLoop (sourceStep C u body env) n (env 0) := corr.1
  rw [← value]
  let sel := C.ofBool (u 0 == 1)
  have bit : C.mul sel (C.add sel (C.neg C.one)) = C.zero := by
    unfold sel CommRingModel.ofBool
    cases (u 0 == 1) <;> simp only [Bool.false_eq_true, ↓reduceIte, C.zero_mul, C.add_right_neg, C.one_mul]
  have pick : C.add b (C.mul sel (C.add a (C.neg b))) = (if u 0 == 1 then a else b) := by
    unfold sel CommRingModel.ofBool
    cases (u 0 == 1)
    · exact (congrArg (C.add b) (C.zero_mul _)).trans (C.add_zero _)
    · simp only [↓reduceIte, C.one_mul]
      rw [C.add_comm, C.add_assoc, C.add_left_neg, C.add_zero]
  simp only [evalVProg, List.foldl_cons, List.foldl_nil, evalVOp, vTapeGet,
    List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Bool.true_and]
  change (decide (C.mul sel (C.add sel (C.neg C.one)) = C.zero) &&
      decide (C.add (C.add (env 0) (C.mul (ringNatScale C n C.one)
        (C.add b (C.mul sel (C.add a (C.neg b)))))) (C.neg claim) = C.zero)) = true ↔ _
  have eq (v : R) : C.add v (C.neg claim) = C.zero ↔ v = claim :=
    ⟨fun h => (C.neg_unique h).trans (C.neg_neg _), fun h => h ▸ C.add_right_neg claim⟩
  rw [decide_eq_true bit, Bool.true_and, decide_eq_true_eq, eq, pick, scale_multiple]
  cases (u 0 == 1) <;> rfl

/-- Coefficients can cancel across both summands. Fail closed on
quadratic updates, non-unit slopes, or an unsupported alternative. -/
theorem affine_extraction_regressions :
    extractAffineStep? intRingModel
      (.add (.mul (.const 3) (.var 0))
        (.add (.mul (.var 0) (.const (-2))) (.mul (.const 2) (.const 7)))) = some 14 ∧
    extractAffineStep? intRingModel (.mul (.var 0) (.var 0)) = none ∧
    extractAffineStep? intRingModel (.add (.var 0) (.var 0)) = none ∧
    (foldGuardedLoop? intRingModel (.ite 0 1 (.var 0) (.var 1)) 7).isNone = true := by
  decide +kernel


end Aurora.Rewrite.CutDp
end
