module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Rewrite.FutamuraDrive

/-! # Checked lowering of a folded RV64-H loop

The emitted terms use only words and structural operators, so the compiler
works over any algebraic signature. Both scopes share a compiler. The only difference is how a free name
becomes a typed variable. Failure propagates from either arm of the BEQ
and from either operand of any arithmetic operation. The evaluation proof
relates the emitted Core term to the descriptor at every fuel, including
early exit and exhaustion.
-/

public section
namespace Aurora.Rewrite.Futamura
open Aurora.Prelude Aurora.Core Aurora.Core.Syntax Aurora.Rewrite

/-- Ambient persistent context `Φ = [initAcc : word 64, limit : word 64]` for the residual term. -/
abbrev FutamuraPhi (Sig : AlgSig) : List (Ty Sig × SecrecyLabel) :=
  [(.word 64, .pub), (.word 64, .pub)]

/-- The loop body binds two reusable words. The consumed product remains
in the tail of the split context at grade zero. -/
abbrev FutamuraLoopDelta (Sig : AlgSig) : List (BindEntry Sig) :=
  [⟨.word 64, .omega, .pub⟩, ⟨.word 64, .omega, .pub⟩,
   ⟨.prod (.word 64) (.word 64), .zero, .pub⟩]

@[expose] def unusedLoopDelta (Sig : AlgSig) : UnusedCtx (FutamuraLoopDelta Sig) :=
  .cons rfl (.cons rfl (.cons rfl .nil))

@[expose] def splitLoopDelta (Sig : AlgSig) :
    SplitCtx (FutamuraLoopDelta Sig) (FutamuraLoopDelta Sig) (FutamuraLoopDelta Sig) :=
  .cons (g₁ := .omega) (g₂ := .omega) (g := .omega) (by decide) (by decide)
    (.cons (g₁ := .omega) (g₂ := .omega) (g := .omega) (by decide) (by decide)
      (.cons (g₁ := .zero) (g₂ := .zero) (g := .zero) (by decide) (by decide) .nil))

@[expose] def loopCounterExpr (Sig : AlgSig) : Expr Sig (FutamuraPhi Sig) (FutamuraLoopDelta Sig) (.word 64) .pub :=
  .deltaVar (.here (by decide) rfl (.cons rfl (.cons rfl .nil)))

abbrev WordExpr (Sig : AlgSig) (Δ : List (BindEntry Sig)) :=
  Expr Sig (FutamuraPhi Sig) Δ (.word 64) .pub

@[expose] def compileSymExpr (Sig : AlgSig) {Δ} (unused : UnusedCtx Δ) (sp : SplitCtx Δ Δ Δ)
    (lookup : Nat → Option (WordExpr Sig Δ)) : SymExpr UInt64 → Option (WordExpr Sig Δ)
  | .const w => some (.litWord w.toBitVec unused)
  | .var x => lookup x
  | .add a b => do
    let lhs ← compileSymExpr Sig unused sp lookup a
    let rhs ← compileSymExpr Sig unused sp lookup b
    return .bvBin .add sp lhs rhs
  | .mul a b => do
    let lhs ← compileSymExpr Sig unused sp lookup a
    let rhs ← compileSymExpr Sig unused sp lookup b
    return .bvBin .mul sp lhs rhs

@[expose] def persistentWord (Sig : AlgSig) {Δ} (unused : UnusedCtx Δ) (x : Nat) : Option (WordExpr Sig Δ) :=
  if x = 0 then some (.phiVar (.here rfl) unused)
  else if x = 1 then some (.phiVar (.there (.here rfl)) unused)
  else none

@[expose] def compileSymExprEntry (Sig : AlgSig) : SymExpr UInt64 → Option (WordExpr Sig []) :=
  compileSymExpr Sig .nil .nil (persistentWord Sig .nil)

@[expose] def compileSymExprInLoop (Sig : AlgSig) (counterVar accVar : Nat) :
    SymExpr UInt64 → Option (WordExpr Sig (FutamuraLoopDelta Sig)) :=
  compileSymExpr Sig (unusedLoopDelta Sig) (splitLoopDelta Sig) fun x =>
    if x = counterVar then some (loopCounterExpr Sig)
    else if x = accVar then some (.deltaVar (.there rfl (.here (by decide) rfl (.cons rfl .nil))))
    else persistentWord Sig (unusedLoopDelta Sig) x

/-- Even a variable that occurs under arithmetic must be bound. In
particular a fresh name from a failed rollback cannot become a zero word. -/
theorem unbound_word_refused (Sig : AlgSig) (x cv av : Nat) (h₀ : x ≠ 0) (h₁ : x ≠ 1)
    (hc : x ≠ cv) (ha : x ≠ av) :
    compileSymExprEntry Sig (.var x) = none ∧
      compileSymExprInLoop Sig cv av (.add (.const 1) (.var x)) = none := by
  simp [compileSymExprEntry, compileSymExprInLoop, compileSymExpr, persistentWord, h₀, h₁, hc, ha]

abbrev LoopStepTerm (Sig : AlgSig) :=
  Term Sig (FutamuraPhi Sig) [⟨.prod (.word 64) (.word 64), .lin, .pub⟩] 0 0
    (.sum (.prod (.word 64) (.word 64)) (.word 64)) .pub

/-- BEQ exits exactly when neither unsigned strict comparison holds. -/
@[expose] def emitStep (Sig : AlgSig) (lhs rhs nextI nextA out : WordExpr Sig (FutamuraLoopDelta Sig)) : (LoopStepTerm Sig) :=
  let stateTy : Ty Sig := .prod (.word 64) (.word 64)
  let cont : Term Sig (FutamuraPhi Sig) (FutamuraLoopDelta Sig) 0 0 (.sum stateTy (.word 64)) .pub :=
    .ret (Nat.le_refl 0) (.inl (.pair (splitLoopDelta Sig) nextI nextA))
  let doneBr : Term Sig (FutamuraPhi Sig) (FutamuraLoopDelta Sig) 0 0 (.sum stateTy (.word 64)) .pub :=
    .ret (Nat.le_refl 0) (.inr out)
  .letPair (secP := .pub) .omega .omega (by decide) (by decide)
    (.cons (g₁ := .lin) (g₂ := .zero) (g := .lin) (by decide) (by decide) .nil)
    (.deltaVar (.here (by decide) rfl .nil))
    (.gammaMux (splitLoopDelta Sig) (.bvUlt (splitLoopDelta Sig) lhs rhs) cont
      (.gammaMux (splitLoopDelta Sig) (.bvUlt (splitLoopDelta Sig) rhs lhs) cont doneBr))

@[expose] def lowerResidualStep (Sig : AlgSig) (res : FoldedResidualLoop) : Option (LoopStepTerm Sig) := do
  let word := compileSymExprInLoop Sig res.counterVar res.accVar
  let lhs ← word res.guardLhs
  let rhs ← word res.guardRhs
  let nextI ← word res.nextCounter
  let nextA ← word res.nextAcc
  let out ← word res.exitResult
  return emitStep Sig lhs rhs nextI nextA out

@[expose] def lowerResidualLoopToTheta (Sig : AlgSig) (fuel : Nat) (res : FoldedResidualLoop) :
    Option (Term Sig (FutamuraPhi Sig) [] 0 0 (.word 64) .pub) := do
  let i ← compileSymExprEntry Sig res.initCounter
  let a ← compileSymExprEntry Sig res.initAcc
  let step ← lowerResidualStep Sig res
  let cont : Term Sig (FutamuraPhi Sig) [⟨.word 64, .lin, .pub⟩] (0 + fuel * 0) 0 (.word 64) .pub :=
    .ret (Nat.le_refl 0) (.deltaVar (.here (by decide) rfl .nil))
  return .thetaLoop (phaseStride := 0) fuel .nil (.pair .nil i a) step cont

@[expose] def loopPhi (Sig : AlgSig) (init limit : UInt64) : PhiEnv (FutamuraPhi Sig) :=
  .cons (ty := .word 64) (sec := .pub) init.toBitVec
    (.cons (ty := .word 64) (sec := .pub) limit.toBitVec .nil)

/-- Descriptor semantics. Each unit of fuel permits one guard test, and a
failed test transfers both computed arguments simultaneously. -/
@[expose] def residualRun (res : FoldedResidualLoop) (init limit : UInt64) (st : MachineState) :
    Nat → UInt64 → UInt64 → Aurora.Core.Syntax.StepOutcome (BitVec 64)
  | 0, _, _ => .trapped .outOfFuel st
  | k + 1, i, a =>
    let ρ := loopEnv res init limit i a
    if evalSymExpr u64RingModel ρ res.guardLhs = evalSymExpr u64RingModel ρ res.guardRhs then
      .ok (evalSymExpr u64RingModel ρ res.exitResult).toBitVec st
    else
      residualRun res init limit st k (evalSymExpr u64RingModel ρ res.nextCounter)
        (evalSymExpr u64RingModel ρ res.nextAcc)

private theorem compile_eval (Sig : AlgSig) {Δ} (unused : UnusedCtx Δ) (sp : SplitCtx Δ Δ Δ)
    (lookup : Nat → Option (WordExpr Sig Δ)) (φ : PhiEnv (FutamuraPhi Sig)) (δ : DeltaEnv Δ)
    (ρ : Nat → UInt64) (dup : splitDeltaEnv sp δ = (δ, δ))
    (read : ∀ x e, lookup x = some e → evalExpr φ δ e = (ρ x).toBitVec)
    {s e} (ok : compileSymExpr Sig unused sp lookup s = some e) :
    evalExpr φ δ e = (evalSymExpr u64RingModel ρ s).toBitVec := by
  induction s generalizing e with
  | var x => exact read x e ok
  | const w =>
    simp only [compileSymExpr, Option.some.injEq] at ok
    subst e
    rfl
  | add a b iha ihb | mul a b iha ihb =>
    simp only [compileSymExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
    obtain ⟨_, ha, _, hb, rfl⟩ := ok
    simp only [evalExpr, dup, iha ha, ihb hb]
    rfl

private theorem entry_eval (Sig : AlgSig) (init limit : UInt64) {s e} (ok : compileSymExprEntry Sig s = some e) :
    evalExpr (loopPhi Sig init limit) .nil e =
      (evalSymExpr u64RingModel (fun x => if x = 0 then init else limit) s).toBitVec := by
  refine compile_eval Sig .nil .nil (persistentWord Sig .nil) _ _ _ rfl ?_ ok
  intro x t ht
  simp only [persistentWord] at ht
  split at ht <;> rename_i hx
  · cases ht
    rw [ite_eq_left hx]
    rfl
  · rw [ite_eq_right hx]
    split at ht <;> cases ht
    rfl

private def loopDelta (Sig : AlgSig) (i a : UInt64) : DeltaEnv (FutamuraLoopDelta Sig) :=
  .cons (mkEntryVal (Sig := Sig) (ty := .word 64) (sec := .pub) .omega i.toBitVec)
    (.cons (mkEntryVal (Sig := Sig) (ty := .word 64) (sec := .pub) .omega a.toBitVec)
      (.cons (mkEntryVal (Sig := Sig) (ty := .prod (.word 64) (.word 64)) (sec := .pub)
        .zero (i.toBitVec, a.toBitVec)) .nil))

private theorem word_eval (Sig : AlgSig) (res : FoldedResidualLoop) (init limit i a : UInt64) {s e}
    (ok : compileSymExprInLoop Sig res.counterVar res.accVar s = some e) :
    evalExpr (loopPhi Sig init limit) (loopDelta Sig i a) e =
      (evalSymExpr u64RingModel (loopEnv res init limit i a) s).toBitVec := by
  unfold compileSymExprInLoop at ok
  refine compile_eval Sig (unusedLoopDelta Sig) (splitLoopDelta Sig) _ _ _ _ rfl ?_ ok
  intro x t ht
  simp only [persistentWord] at ht
  unfold loopEnv
  split at ht <;> rename_i hx
  · cases ht
    rw [ite_eq_left hx]
    rfl
  rw [ite_eq_right hx]
  split at ht <;> rename_i hy
  · cases ht
    rw [ite_eq_left hy]
    rfl
  rw [ite_eq_right hy]
  split at ht <;> rename_i hz
  · cases ht
    rw [ite_eq_left hz]
    rfl
  rw [ite_eq_right hz]
  split at ht <;> cases ht
  rfl

private abbrev StatePair := BitVec 64 × BitVec 64
private abbrev StepResult :=
  Aurora.Core.Syntax.StepOutcome (Sum StatePair (BitVec 64)) × Aurora.Prelude.StepObs

private def stepAt (Sig : AlgSig) (body : (LoopStepTerm Sig)) (init limit : UInt64) (p : StatePair)
    (st : MachineState) : StepResult :=
  evalSem (loopPhi Sig init limit)
    (.cons (mkEntryVal (Sig := Sig) (ty := .prod (.word 64) (.word 64)) (sec := .pub) .lin p) .nil)
    st body

private def mux (b : Bool) (yes no : StepResult) : StepResult :=
  let r := if b then yes else no
  (r.1, Aurora.Prelude.StepObs.append .empty r.2)

private theorem test_eq (x y : UInt64) (next : StatePair) (out : BitVec 64)
    (st : MachineState) :
    let cont : StepResult := (.ok (.inl next) st, .empty)
    let stop : StepResult := (.ok (.inr out) st, .empty)
    mux (x.toBitVec.ult y.toBitVec) cont (mux (y.toBitVec.ult x.toBitVec) cont stop) =
      if x = y then stop else cont := by
  dsimp only
  by_cases h : x = y
  · subst y
    simp only [mux, BitVec.ult, Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [ite_eq_right h]
  have ne : x.toBitVec.toNat ≠ y.toBitVec.toNat :=
    fun e => h (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq e))
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · simp only [mux, BitVec.ult, lt, decide_true, ↓reduceIte]
    rfl
  · simp only [mux, BitVec.ult, gt, Nat.not_lt_of_ge (Nat.le_of_lt gt), decide_true,
      decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem emit_eval (Sig : AlgSig) (lhs rhs nextI nextA out : WordExpr Sig (FutamuraLoopDelta Sig))
    (init limit i a : UInt64) (st : MachineState) :
    let ev := fun e : WordExpr Sig (FutamuraLoopDelta Sig) =>
      (evalExpr (loopPhi Sig init limit) (loopDelta Sig i a) e : BitVec 64)
    let cont : StepResult := (.ok (.inl (ev nextI, ev nextA)) st, .empty)
    let doneBr : StepResult := (.ok (.inr (ev out)) st, .empty)
    stepAt Sig (emitStep Sig lhs rhs nextI nextA out) init limit (i.toBitVec, a.toBitVec) st =
      mux ((ev lhs).ult (ev rhs)) cont (mux ((ev rhs).ult (ev lhs)) cont doneBr) := by
  rfl

private theorem step_eval (Sig : AlgSig) {res step} (ok : lowerResidualStep Sig res = some step)
    (init limit i a : UInt64) (st : MachineState) :
    let ev := evalSymExpr u64RingModel (loopEnv res init limit i a)
    stepAt Sig step init limit (i.toBitVec, a.toBitVec) st =
      if ev res.guardLhs = ev res.guardRhs then
        (.ok (.inr (ev res.exitResult).toBitVec) st, .empty)
      else
        (.ok (.inl ((ev res.nextCounter).toBitVec, (ev res.nextAcc).toBitVec)) st, .empty) := by
  simp only [lowerResidualStep, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
  obtain ⟨lhs, hl, rhs, hr, nextI, hi, nextA, ha, out, ho, rfl⟩ := ok
  dsimp only
  rw [emit_eval Sig]
  dsimp only
  rw [word_eval Sig res init limit i a hl, word_eval Sig res init limit i a hr,
      word_eval Sig res init limit i a hi, word_eval Sig res init limit i a ha,
      word_eval Sig res init limit i a ho]
  exact test_eq _ _ _ _ _

private theorem run_eval (Sig : AlgSig) {res step} (ok : lowerResidualStep Sig res = some step)
    (init limit : UInt64) (st : MachineState) (fuel : Nat) (i a : UInt64) :
    (runThetaLoop (stepAt Sig step init limit)
      (fun out s => (.ok out s, .empty)) fuel (i.toBitVec, a.toBitVec) st).1 =
        residualRun res init limit st fuel i a := by
  induction fuel generalizing i a with
  | zero => rfl
  | succ k ih =>
    rw [runThetaLoop, step_eval Sig ok, residualRun]
    dsimp only
    by_cases h : evalSymExpr u64RingModel (loopEnv res init limit i a) res.guardLhs =
        evalSymExpr u64RingModel (loopEnv res init limit i a) res.guardRhs
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      exact ih _ _

/-- Every successfully lowered term implements the folded descriptor for
arbitrary inputs and machine state, including the out-of-fuel result. -/
theorem lower_eval (Sig : AlgSig) {fuel res theta} (ok : lowerResidualLoopToTheta Sig fuel res = some theta)
    (init limit : UInt64) (st : MachineState) :
    (evalSem (loopPhi Sig init limit) .nil st theta).1 =
      residualRun res init limit st fuel
        (evalSymExpr u64RingModel (fun x => if x = 0 then init else limit) res.initCounter)
        (evalSymExpr u64RingModel (fun x => if x = 0 then init else limit) res.initAcc) := by
  simp only [lowerResidualLoopToTheta, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
  obtain ⟨i, hi, a, ha, step, hs, rfl⟩ := ok
  change (runThetaLoop (stepAt Sig step init limit)
    (fun out s => (.ok out s, .empty)) fuel
    (evalExpr (loopPhi Sig init limit) .nil i, evalExpr (loopPhi Sig init limit) .nil a) st).1 = _
  rw [entry_eval Sig init limit hi, entry_eval Sig init limit ha]
  exact run_eval Sig hs init limit st fuel _ _

end Aurora.Rewrite.Futamura

end
