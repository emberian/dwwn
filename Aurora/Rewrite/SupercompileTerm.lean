module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Rewrite.FutamuraLower

/-! # Supercompiling word loops written as `Syntax.Term`

A front end from `Syntax.Term` to the supercompiler's symbolic language and a
way back, for closed loops over two public 64-bit parameters whose state is a
pair of words (a counter and an accumulator).

* `raiseBody?` reads a word expression of a loop step as a `SymExpr UInt64`.
* `raiseTree?` reads the control skeleton of a step, any nest of unsigned
  comparisons whose leaves continue with a new state or exit with a word, as a
  `StepTree`.
* `raiseLoop?` reads a whole `thetaLoop`. Every reader returns its result
  together with the equation relating it to `evalSem`, so acceptance of a term
  is its own soundness proof.
* `affineIncrement?` proposes a constant accumulator increment and accepts it
  only if `Supercompile.checkResidualGraph` accepts the one-node residual
  cycle for the accumulator update.
* `supercompileLoop?` replaces an accepted counting loop by its closed form:
  one comparison of the trip count against the fuel, the exit expression at
  the final state, and a zero-fuel loop that reproduces the `outOfFuel` trap.

`supercompileLoop?_sound` states that the residual term and the original have
the same `evalSem` result for every parameter environment and machine state:
the same value or trap, the same final machine state (so the same meter,
memory, registers and transcript) and the same observation record.

The fragment is fixed by typing: the loop context is the one
`lowerResidualLoopToTheta` emits. Loops whose accumulator update is not a
constant increment, or whose counter does not count up by one to the second
parameter, are read by the front end and left unchanged by the transformer.
-/

public section
namespace Aurora.Rewrite.Futamura
open Aurora.Prelude Aurora.Core Aurora.Core.Syntax Aurora.Rewrite Aurora.Rewrite.Supercompile

set_option backward.match.sparseCases false

/-! ## Environments -/

/-- Runtime environment of a loop step after its state pair has been opened:
the counter, the accumulator, and the consumed pair at grade zero. -/
@[expose] def loopBodyDelta (Sig : AlgSig) (i a : UInt64) : DeltaEnv (FutamuraLoopDelta Sig) :=
  .cons (mkEntryVal (Sig := Sig) (ty := .word 64) (sec := .pub) .omega i.toBitVec)
    (.cons (mkEntryVal (Sig := Sig) (ty := .word 64) (sec := .pub) .omega a.toBitVec)
      (.cons (mkEntryVal (Sig := Sig) (ty := .prod (.word 64) (.word 64)) (sec := .pub)
        .zero (i.toBitVec, a.toBitVec)) .nil))

/-- Symbolic variables of a loop step: 0 and 1 are the two parameters,
2 is the counter and 3 the accumulator. -/
@[expose] def bodyEnv (init limit i a : UInt64) (x : Nat) : UInt64 :=
  if x = 2 then i else if x = 3 then a else if x = 0 then init else limit

/-- Every split of the loop context into two copies of itself hands the
same environment to both sides. -/
theorem splitDeltaEnv_loopBody (Sig : AlgSig) (i a : UInt64)
    (sp : SplitCtx (FutamuraLoopDelta Sig) (FutamuraLoopDelta Sig) (FutamuraLoopDelta Sig)) :
    splitDeltaEnv sp (loopBodyDelta Sig i a) = (loopBodyDelta Sig i a, loopBodyDelta Sig i a) := by
  cases sp with
  | cons _ _ r₁ =>
    cases r₁ with
    | cons _ _ r₂ =>
      cases r₂ with
      | cons _ _ r₃ =>
        cases r₃
        rfl

/-! ## Reading word expressions -/

/-- A symbolic reading of a step expression with its evaluation equation. -/
abbrev RaisedBody (Sig : AlgSig) (e : WordExpr Sig (FutamuraLoopDelta Sig)) :=
  { s : SymExpr UInt64 // ∀ init limit i a : UInt64,
      evalExpr (loopPhi Sig init limit) (loopBodyDelta Sig i a) e =
        (evalSymExpr u64RingModel (bodyEnv init limit i a) s).toBitVec }

/-- Nesting depth of sums and products in an expression. -/
@[expose] def wordExprDepth {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {ty : Ty Sig} {sec : SecrecyLabel} : Expr Sig Φ Δ ty sec → Nat
  | .bvBin _ _ x y => 1 + Nat.max (wordExprDepth x) (wordExprDepth y)
  | _ => 1

/-- Read a word expression in the loop context, descending at most `depth`
levels. Sums and products must split the context into two full copies.
Anything else is refused. -/
@[expose] def raiseBodyAux (Sig : AlgSig) :
    Nat → (e : WordExpr Sig (FutamuraLoopDelta Sig)) → Option (RaisedBody Sig e)
  | 0, _ => none
  | _ + 1, .litWord v _ => some ⟨.const (UInt64.ofBitVec v), fun _ _ _ _ => rfl⟩
  | _ + 1, .phiVar (.here _) _ => some ⟨.var 0, fun _ _ _ _ => rfl⟩
  | _ + 1, .phiVar (.there (.here _)) _ => some ⟨.var 1, fun _ _ _ _ => rfl⟩
  | _ + 1, .deltaVar (.here _ _ _) => some ⟨.var 2, fun _ _ _ _ => rfl⟩
  | _ + 1, .deltaVar (.there _ (.here _ _ _)) => some ⟨.var 3, fun _ _ _ _ => rfl⟩
  | n + 1, .bvBin .add
      (.cons (g₁ := .omega) (g₂ := .omega) _ _
        (.cons (g₁ := .omega) (g₂ := .omega) _ _
          (.cons (g₁ := .zero) (g₂ := .zero) _ _ .nil))) x y =>
    (raiseBodyAux Sig n x).bind fun sx => (raiseBodyAux Sig n y).map fun sy =>
      ⟨.add sx.1 sy.1, fun init limit i a => by
        simp only [evalExpr, splitDeltaEnv_loopBody, sx.2 init limit i a, sy.2 init limit i a]
        rfl⟩
  | n + 1, .bvBin .mul
      (.cons (g₁ := .omega) (g₂ := .omega) _ _
        (.cons (g₁ := .omega) (g₂ := .omega) _ _
          (.cons (g₁ := .zero) (g₂ := .zero) _ _ .nil))) x y =>
    (raiseBodyAux Sig n x).bind fun sx => (raiseBodyAux Sig n y).map fun sy =>
      ⟨.mul sx.1 sy.1, fun init limit i a => by
        simp only [evalExpr, splitDeltaEnv_loopBody, sx.2 init limit i a, sy.2 init limit i a]
        rfl⟩
  | _ + 1, _ => none

/-- Read a word expression in the loop context. -/
@[expose] def raiseBody? (Sig : AlgSig) (e : WordExpr Sig (FutamuraLoopDelta Sig)) :
    Option (RaisedBody Sig e) :=
  raiseBodyAux Sig (wordExprDepth e) e

/-! ## Reading the control skeleton of a step -/

abbrev LoopState := BitVec 64 × BitVec 64
abbrev StepResult :=
  Aurora.Core.Syntax.StepOutcome (Sum LoopState (BitVec 64)) × Aurora.Prelude.StepObs

/-- Control skeleton of a loop step over symbolic words. -/
inductive StepTree where
  | next (counter acc : SymExpr UInt64)
  | exit (result : SymExpr UInt64)
  | ult (lhs rhs : SymExpr UInt64) (yes no : StepTree)
  deriving DecidableEq

/-- Observation of a public two-way choice, as `evalSem` records it. -/
@[expose] def muxObs {α : Type}
    (r : Aurora.Core.Syntax.StepOutcome α × Aurora.Prelude.StepObs) :
    Aurora.Core.Syntax.StepOutcome α × Aurora.Prelude.StepObs :=
  (r.1, Aurora.Prelude.StepObs.append
    { Aurora.Prelude.StepObs.empty with secretDepBranch := false } r.2)

@[expose] def StepTree.run (ρ : Nat → UInt64) (st : MachineState) : StepTree → StepResult
  | .next c x => (.ok (.inl ((evalSymExpr u64RingModel ρ c).toBitVec,
      (evalSymExpr u64RingModel ρ x).toBitVec)) st, Aurora.Prelude.StepObs.empty)
  | .exit r => (.ok (.inr (evalSymExpr u64RingModel ρ r).toBitVec) st,
      Aurora.Prelude.StepObs.empty)
  | .ult l r yes no =>
    muxObs (if (evalSymExpr u64RingModel ρ l).toBitVec.ult (evalSymExpr u64RingModel ρ r).toBitVec
      then yes.run ρ st else no.run ρ st)

abbrev LoopBodyTerm (Sig : AlgSig) :=
  Term Sig (FutamuraPhi Sig) (FutamuraLoopDelta Sig) 0 0
    (.sum (.prod (.word 64) (.word 64)) (.word 64)) .pub

abbrev RaisedTree (Sig : AlgSig) (t : LoopBodyTerm Sig) :=
  { tr : StepTree // ∀ (init limit i a : UInt64) (st : MachineState),
      evalSem (loopPhi Sig init limit) (loopBodyDelta Sig i a) st t =
        tr.run (bodyEnv init limit i a) st }

/-- Nesting depth of two-way choices in a term. -/
@[expose] def muxDepth {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {p q : Nat} {ty : Ty Sig} {sec : SecrecyLabel} :
    Term Sig Φ Δ p q ty sec → Nat
  | .gammaMux _ _ yes no => 1 + Nat.max (muxDepth yes) (muxDepth no)
  | _ => 1

/-- Read the opened step, descending at most `depth` choices: public unsigned
comparisons of 64-bit words at the nodes, and at the leaves either the next
state pair or the exit word. -/
@[expose] def raiseTreeAux (Sig : AlgSig) :
    Nat → (t : LoopBodyTerm Sig) → Option (RaisedTree Sig t)
  | 0, _ => none
  | _ + 1, .ret _ (.inl (.pair
      (.cons (g₁ := .omega) (g₂ := .omega) _ _
        (.cons (g₁ := .omega) (g₂ := .omega) _ _
          (.cons (g₁ := .zero) (g₂ := .zero) _ _ .nil))) c x)) =>
    (raiseBody? Sig c).bind fun sc => (raiseBody? Sig x).map fun sx =>
      ⟨.next sc.1 sx.1, fun init limit i a st => by
        simp only [evalSem, evalExpr, splitDeltaEnv_loopBody, sc.2 init limit i a,
          sx.2 init limit i a, StepTree.run]
        rfl⟩
  | _ + 1, .ret _ (.inr r) =>
    (raiseBody? Sig r).map fun sr =>
      ⟨.exit sr.1, fun init limit i a st => by
        simp only [evalSem, evalExpr, sr.2 init limit i a, StepTree.run]
        rfl⟩
  | n + 1, .gammaMux (secCond := .pub)
      (.cons (g₁ := .omega) (g₂ := .omega) _ _
        (.cons (g₁ := .omega) (g₂ := .omega) _ _
          (.cons (g₁ := .zero) (g₂ := .zero) _ _ .nil)))
      (@Expr.bvUlt _ _ _ _ _ w _
        (.cons (g₁ := .omega) (g₂ := .omega) _ _
          (.cons (g₁ := .omega) (g₂ := .omega) _ _
            (.cons (g₁ := .zero) (g₂ := .zero) _ _ .nil))) l r) yes no =>
    if hw : w = 64 then
      (raiseTreeAux Sig n yes).bind fun ty => (raiseTreeAux Sig n no).bind fun tn => by
        subst hw
        exact (raiseBody? Sig l).bind fun sl => (raiseBody? Sig r).map fun sr =>
          ⟨.ult sl.1 sr.1 ty.1 tn.1, fun init limit i a st => by
            simp only [evalSem, evalExpr, splitDeltaEnv_loopBody, sl.2 init limit i a,
              sr.2 init limit i a, ty.2 init limit i a st, tn.2 init limit i a st,
              StepTree.run, muxObs]
            rfl⟩
    else none
  | _ + 1, _ => none

/-- Read the opened step of a loop. -/
@[expose] def raiseTree? (Sig : AlgSig) (t : LoopBodyTerm Sig) : Option (RaisedTree Sig t) :=
  raiseTreeAux Sig (muxDepth t) t

/-! ## The equality-exit shape -/

/-- A step that exits when two words are equal and otherwise continues. -/
structure StepShape where
  guardLhs : SymExpr UInt64
  guardRhs : SymExpr UInt64
  nextCounter : SymExpr UInt64
  nextAcc : SymExpr UInt64
  exitResult : SymExpr UInt64
  deriving DecidableEq

@[expose] def StepShape.run (sh : StepShape) (ρ : Nat → UInt64) (st : MachineState) : StepResult :=
  if evalSymExpr u64RingModel ρ sh.guardLhs = evalSymExpr u64RingModel ρ sh.guardRhs then
    (.ok (.inr (evalSymExpr u64RingModel ρ sh.exitResult).toBitVec) st,
      Aurora.Prelude.StepObs.empty)
  else
    (.ok (.inl ((evalSymExpr u64RingModel ρ sh.nextCounter).toBitVec,
      (evalSymExpr u64RingModel ρ sh.nextAcc).toBitVec)) st, Aurora.Prelude.StepObs.empty)

theorem ult_pair (x y : UInt64) (cont stop : StepResult)
    (hc : cont.2 = Aurora.Prelude.StepObs.empty) (hs : stop.2 = Aurora.Prelude.StepObs.empty) :
    muxObs (if x.toBitVec.ult y.toBitVec then cont
      else muxObs (if y.toBitVec.ult x.toBitVec then cont else stop)) =
      if x = y then stop else cont := by
  obtain ⟨c₁, c₂⟩ := cont
  obtain ⟨s₁, s₂⟩ := stop
  cases hc
  cases hs
  by_cases h : x = y
  · subst y
    simp only [BitVec.ult, Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  · rw [ite_eq_right h]
    have ne : x.toBitVec.toNat ≠ y.toBitVec.toNat :=
      fun e => h (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq e))
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · simp only [BitVec.ult, lt, decide_true, ↓reduceIte]
      rfl
    · simp only [BitVec.ult, gt, Nat.not_lt_of_ge (Nat.le_of_lt gt), decide_true,
        decide_false, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- Two strict comparisons with the same continuation on both strict
outcomes are one equality test. The result carries its run equation. -/
@[expose] def StepTree.equalityExit? (tr : StepTree) :
    Option { sh : StepShape // ∀ (ρ : Nat → UInt64) (st : MachineState),
      tr.run ρ st = sh.run ρ st } :=
  match tr with
  | .ult l r (.next c x) (.ult r' l' (.next c' x') (.exit out)) =>
    if h : l = l' ∧ r = r' ∧ c = c' ∧ x = x' then
      some ⟨⟨l, r, c, x, out⟩, fun ρ st => by
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        simp only [StepTree.run, StepShape.run]
        exact ult_pair _ _ _ _ rfl rfl⟩
    else none
  | _ => none

/-- The shape read from the tree that the loop lowering emits. -/
theorem StepTree.equalityExit?_emitted (l r c x out : SymExpr UInt64) :
    ((StepTree.ult l r (.next c x) (.ult r l (.next c x) (.exit out))).equalityExit?).map
      (fun sh => sh.1) = some ⟨l, r, c, x, out⟩ := by
  simp [StepTree.equalityExit?]

/-! ## Reading a whole loop -/

/-- Reference run of an equality-exit loop. One unit of fuel pays for one
test of the guard. -/
@[expose] def wordLoopRun (sh : StepShape) (init limit : UInt64) (st : MachineState) :
    Nat → UInt64 → UInt64 → Aurora.Core.Syntax.StepOutcome (BitVec 64)
  | 0, _, _ => .trapped .outOfFuel st
  | k + 1, i, a =>
    let ρ := bodyEnv init limit i a
    if evalSymExpr u64RingModel ρ sh.guardLhs = evalSymExpr u64RingModel ρ sh.guardRhs then
      .ok (evalSymExpr u64RingModel ρ sh.exitResult).toBitVec st
    else
      wordLoopRun sh init limit st k (evalSymExpr u64RingModel ρ sh.nextCounter)
        (evalSymExpr u64RingModel ρ sh.nextAcc)

theorem loop_run (sh : StepShape) (init limit : UInt64)
    (stepFn : LoopState → MachineState → StepResult)
    (hstep : ∀ (i a : UInt64) (st : MachineState),
      stepFn (i.toBitVec, a.toBitVec) st = sh.run (bodyEnv init limit i a) st)
    (st : MachineState) (fuel : Nat) (i a : UInt64) :
    runThetaLoop stepFn (fun out s => (.ok out s, Aurora.Prelude.StepObs.empty)) fuel
        (i.toBitVec, a.toBitVec) st =
      (wordLoopRun sh init limit st fuel i a, Aurora.Prelude.StepObs.empty) := by
  induction fuel generalizing i a with
  | zero => rfl
  | succ k ih =>
    rw [runThetaLoop, hstep, wordLoopRun]
    by_cases g : evalSymExpr u64RingModel (bodyEnv init limit i a) sh.guardLhs =
        evalSymExpr u64RingModel (bodyEnv init limit i a) sh.guardRhs
    · simp only [StepShape.run, g, ↓reduceIte]
      rfl
    · simp only [StepShape.run, g, ↓reduceIte]
      rw [ih]
      rfl

abbrev WordLoopTerm (Sig : AlgSig) := Term Sig (FutamuraPhi Sig) [] 0 0 (.word 64) .pub

/-- A read loop: its fuel, the two typed initial expressions, the step
shape, and the equation relating the term to the reference run. -/
structure RaisedLoop (Sig : AlgSig) (t : WordLoopTerm Sig) where
  fuel : Nat
  initCounter : WordExpr Sig []
  initAcc : WordExpr Sig []
  shape : StepShape
  sound : ∀ (init limit : UInt64) (st : MachineState),
    evalSem (loopPhi Sig init limit) .nil st t =
      (wordLoopRun shape init limit st fuel
        (UInt64.ofBitVec (evalExpr (loopPhi Sig init limit) .nil initCounter))
        (UInt64.ofBitVec (evalExpr (loopPhi Sig init limit) .nil initAcc)),
       Aurora.Prelude.StepObs.empty)

/-- Read a step: it must open its state pair into two reusable words. -/
@[expose] def raiseStep? (Sig : AlgSig) (step : LoopStepTerm Sig) :
    Option { sh : StepShape // ∀ (init limit i a : UInt64) (st : MachineState),
      evalSem (loopPhi Sig init limit)
        (.cons (mkEntryVal (Sig := Sig) (ty := .prod (.word 64) (.word 64)) (sec := .pub)
          .lin (i.toBitVec, a.toBitVec)) .nil) st step =
        sh.run (bodyEnv init limit i a) st } :=
  match step with
  | .letPair (secP := .pub) .omega .omega _ _
      (.cons (g₁ := .lin) (g₂ := .zero) _ _ .nil) (.deltaVar (.here _ _ _)) body =>
    (raiseTree? Sig body).bind fun tr =>
      tr.1.equalityExit?.map fun sh =>
        ⟨sh.1, fun init limit i a st => (tr.2 init limit i a st).trans (sh.2 _ st)⟩
  | _ => none

/-- The shape read from a step is the shape of its opened body. -/
theorem raiseStep?_of_tree (Sig : AlgSig) {hg₁ hg₂ hNb hSub hLin hSec u} (body : LoopBodyTerm Sig)
    (tr : RaisedTree Sig body) (h : raiseTree? Sig body = some tr) :
    (raiseStep? Sig (.letPair (secP := .pub) .omega .omega hg₁ hg₂
        (.cons (g₁ := .lin) (g₂ := .zero) hNb hSub .nil)
        (.deltaVar (.here hLin hSec u)) body)).map (fun sh => sh.1) =
      tr.1.equalityExit?.map (fun sh => sh.1) := by
  show Option.map _ (Option.bind (raiseTree? Sig body) _) = _
  rw [h, Option.bind_some, Option.map_map]
  rfl

/-- Read a closed loop over a pair of words that returns its exit word. -/
@[expose] def raiseLoopCore (Sig : AlgSig) (fuel : Nat) {Δ₁ Δ₂ : List (BindEntry Sig)}
    (sp : SplitCtx Δ₁ Δ₂ [])
    (init : Expr Sig (FutamuraPhi Sig) Δ₁ (.prod (.word 64) (.word 64)) .pub)
    (step : LoopStepTerm Sig)
    (cont : Term Sig (FutamuraPhi Sig) (⟨.word 64, .lin, .pub⟩ :: Δ₂) (0 + fuel * 0) 0
      (.word 64) .pub) :
    Option (RaisedLoop Sig (.thetaLoop (phaseStride := 0) fuel sp init step cont)) :=
  match sp, init, cont with
  | .nil, .pair .nil ci ca, .ret _ (.deltaVar (.here _ _ _)) =>
    (raiseStep? Sig step).map fun sh =>
      { fuel := fuel, initCounter := ci, initAcc := ca, shape := sh.1
        sound := fun init limit st => by
          show runThetaLoop
            (fun (acc : LoopState) cur => evalSem (loopPhi Sig init limit)
              (.cons (mkEntryVal (Sig := Sig) (ty := .prod (.word 64) (.word 64)) (sec := .pub)
                .lin acc) .nil) cur step)
            (fun out s => (.ok out s, Aurora.Prelude.StepObs.empty)) fuel
            ((UInt64.ofBitVec (evalExpr (loopPhi Sig init limit) .nil ci)).toBitVec,
              (UInt64.ofBitVec (evalExpr (loopPhi Sig init limit) .nil ca)).toBitVec) st = _
          exact loop_run sh.1 init limit _ (fun i a s => sh.2 init limit i a s) st fuel _ _ }
  | _, _, _ => none

/-- Recognize the pair-of-words state type with a proof. The derived
equality test on types is not unfolded outside its module, so the front end
uses this structural test and stays evaluable by reduction. -/
@[expose] def asWordPair? {Sig : AlgSig} :
    (a : Ty Sig) → Option (PLift (a = .prod (.word 64) (.word 64)))
  | .prod (.word w₁) (.word w₂) =>
    if h : w₁ = 64 ∧ w₂ = 64 then some ⟨by obtain ⟨rfl, rfl⟩ := h; rfl⟩ else none
  | _ => none

/-- Recognize the 64-bit word type with a proof. -/
@[expose] def asWord64? {Sig : AlgSig} : (b : Ty Sig) → Option (PLift (b = .word 64))
  | .word w => if h : w = 64 then some ⟨by subst h; rfl⟩ else none
  | _ => none

/-- Front end: read a `Syntax.Term` as a word loop, or refuse. -/
@[expose] def raiseLoop? (Sig : AlgSig) : (t : WordLoopTerm Sig) → Option (RaisedLoop Sig t)
  | @Term.thetaLoop _ _ _ _ _ _ _ a b _ _ stride fuel sp init step cont =>
    match asWordPair? a, asWord64? b with
    | some ⟨ha⟩, some ⟨hb⟩ =>
      if hs : stride = 0 then by
        subst ha hb hs
        exact raiseLoopCore Sig fuel sp init step cont
      else none
    | _, _ => none
  | _ => none

/-- The shape read from a loop is the shape of its step. -/
theorem raiseLoop?_shape (Sig : AlgSig) (fuel : Nat) (ci ca : WordExpr Sig [])
    (step : LoopStepTerm Sig) {hp hLin hSec u} :
    (raiseLoop? Sig (.thetaLoop (phaseStride := 0) fuel .nil (.pair .nil ci ca) step
        (.ret hp (.deltaVar (.here hLin hSec u))))).map (fun r => r.shape) =
      (raiseStep? Sig step).map (fun sh => sh.1) := by
  show Option.map _ (Option.map _ (raiseStep? Sig step)) = _
  rw [Option.map_map]
  rfl

/-! ## Constant increments, checked as a residual cycle -/

/-- Exchange the accumulator with driver variable zero. -/
@[expose] def accSwap (k : Nat) : SymExpr UInt64 :=
  if k = 3 then .var 0 else if k = 0 then .var 3 else .var k

/-- The accumulator update as a driver program over accumulator variable 0. -/
@[expose] def accBody (sh : StepShape) : DriveExpr UInt64 :=
  .arm (substSymExpr accSwap sh.nextAcc)

/-- An untrusted guess for the increment. Only the residual graph check
below decides whether it is used. -/
@[expose] def guessIncrement : SymExpr UInt64 → Option UInt64
  | .add _ (.const d) => some d
  | .add (.const d) _ => some d
  | _ => none

/-- Accept a counting loop: the counter runs from its start up by one until
it equals the second parameter, and the one-node residual cycle
`acc ↦ acc + d` passes the supercompiler's graph checker. -/
@[expose] def affineIncrement? (sh : StepShape) : Option UInt64 :=
  if sh.guardLhs = .var 2 ∧ sh.guardRhs = .var 1 ∧
      sh.nextCounter = .add (.var 2) (.const 1) then
    (guessIncrement sh.nextAcc).bind fun d =>
      if checkResidualGraph (affineCycle (accBody sh) .empty d) then some d else none
  else none

/-- A counter that runs up by one to the second parameter, with a constant
accumulator increment, passes the check. -/
theorem affineIncrement?_counting (d : UInt64) (out : SymExpr UInt64) :
    affineIncrement? ⟨.var 2, .var 1, .add (.var 2) (.const 1), .add (.var 3) (.const d), out⟩ =
      some d := by
  simp [affineIncrement?, guessIncrement, checkResidualGraph, affineCycle, accBody, accSwap,
    substSymExpr, hasContraction, ResidualGraph.nodes, checkNode, checkEdge, ResidualEdge.dest,
    ResidualEdge.subst, preservesParams, preservesArm, driveWithRestrictions, plugAcc,
    DriveExpr.mapArms, Restrictions.empty]

private theorem accBody_step (sh : StepShape) (init limit i x : UInt64) (u : Nat → UInt64) :
    sourceStep u64RingModel u (accBody sh)
        (fun k => if k = 3 then init else bodyEnv init limit i x k) x =
      evalSymExpr u64RingModel (bodyEnv init limit i x) sh.nextAcc := by
  unfold sourceStep accBody
  rw [evalDriveExpr, symRun_subst]
  congr 1
  funext k
  unfold accSwap bodyEnv
  by_cases h3 : k = 3
  · subst h3; rfl
  · by_cases h0 : k = 0
    · subst h0; rfl
    · simp only [h3, h0, ↓reduceIte, evalSymExpr]

/-- A checked cycle fixes the accumulator update for every counter value. -/
theorem affineIncrement?_step {sh : StepShape} {d : UInt64} (h : affineIncrement? sh = some d) :
    sh.guardLhs = .var 2 ∧ sh.guardRhs = .var 1 ∧ sh.nextCounter = .add (.var 2) (.const 1) ∧
      ∀ init limit i x : UInt64,
        evalSymExpr u64RingModel (bodyEnv init limit i x) sh.nextAcc = x + d := by
  unfold affineIncrement? at h
  split at h
  · rename_i shape
    obtain ⟨g, hg, checked⟩ := Option.bind_eq_some_iff.mp h
    split at checked
    · rename_i ok
      cases checked
      refine ⟨shape.1, shape.2.1, shape.2.2, fun init limit i x => ?_⟩
      let ρ : Nat → UInt64 := fun k => if k = 3 then init else bodyEnv init limit i x k
      let ρ' : Nat → UInt64 := fun k => if k = 0 then x else ρ k
      have run := checkResidualGraph_simulates_steps u64RingModel _ ok (fun _ => 0)
        (fun _ hc => by cases hc) ρ' 1
      obtain ⟨_, rel⟩ := checkResidualGraph_to_loopRelationCert u64RingModel (accBody sh)
        .empty d ok (fun _ => 0) (fun _ hc => by cases hc) ρ'
      have closed := (rel 1).2
      rw [closed] at run
      have step : sourceStep u64RingModel (fun _ => 0) (accBody sh) ρ' x = x + d := by
        have e := (Option.some.inj run).symm
        simpa [iterLoop, ringNatScale, affineCycle, evalSymExpr, ρ', u64RingModel,
          Aurora.Target.Receiver.u64RingModel] using e
      have same : sourceStep u64RingModel (fun _ => 0) (accBody sh) ρ' x =
          sourceStep u64RingModel (fun _ => 0) (accBody sh) ρ x := by
        unfold sourceStep
        congr 1
        funext k
        by_cases hk : k = 0 <;> simp [ρ', hk]
      rw [← accBody_step sh init limit i x (fun _ => 0), ← same, step]
    · cases checked
  · cases h

/-! ## Closed form of a counting loop -/

private theorem trip_step (i limit : UInt64) (ne : i ≠ limit) :
    (limit - (i + 1)).toNat + 1 = (limit - i).toNat := by
  have hne : i.toBitVec ≠ limit.toBitVec := fun e => ne (UInt64.toBitVec_inj.1 e)
  show (limit.toBitVec - (i.toBitVec + 1#64)).toNat + 1 = (limit.toBitVec - i.toBitVec).toNat
  bv_omega

private theorem ringNatScale_u64 (n : Nat) (d : UInt64) :
    ringNatScale u64RingModel n d = UInt64.ofNat n * d := by
  induction n with
  | zero => exact UInt64.zero_mul.symm
  | succ n ih =>
    show ringNatScale u64RingModel n d + d = _
    rw [ih, UInt64.ofNat_add, UInt64.add_mul]
    congr 1
    exact (UInt64.one_mul d).symm

/-- A counting loop with a constant increment `d` exits after the wrapped
difference `limit - i` further steps, provided that many steps and the
final test fit in the fuel, with the accumulator advanced by that many
increments. Otherwise it runs out of fuel in the starting state. -/
theorem wordLoopRun_counting (sh : StepShape) (d init limit : UInt64) (st : MachineState)
    (hl : sh.guardLhs = .var 2) (hr : sh.guardRhs = .var 1)
    (hc : sh.nextCounter = .add (.var 2) (.const 1))
    (hacc : ∀ init limit i x : UInt64,
      evalSymExpr u64RingModel (bodyEnv init limit i x) sh.nextAcc = x + d)
    (fuel : Nat) (i a : UInt64) :
    wordLoopRun sh init limit st fuel i a =
      if (limit - i).toNat < fuel then
        .ok (evalSymExpr u64RingModel
          (bodyEnv init limit limit (a + (limit - i) * d)) sh.exitResult).toBitVec st
      else .trapped .outOfFuel st := by
  have iterated : ∀ (fuel : Nat) (i a : UInt64),
      wordLoopRun sh init limit st fuel i a =
        if (limit - i).toNat < fuel then
          .ok (evalSymExpr u64RingModel (bodyEnv init limit limit
            (iterLoop (fun x => x + d) (limit - i).toNat a)) sh.exitResult).toBitVec st
        else .trapped .outOfFuel st := by
    intro fuel
    induction fuel with
    | zero =>
      intro i a
      rw [wordLoopRun, ite_eq_right (Nat.not_lt_zero _)]
    | succ k ih =>
      intro i a
      rw [wordLoopRun]
      simp only [hl, hr, hc, hacc, evalSymExpr]
      have hi : bodyEnv init limit i a 2 = i := rfl
      have hlim : bodyEnv init limit i a 1 = limit := rfl
      rw [hi, hlim]
      have addu : ∀ x y : UInt64, u64RingModel.add x y = x + y := fun _ _ => rfl
      by_cases e : i = limit
      · subst e
        simp [iterLoop]
      · rw [ite_eq_right e, ih]
        have trip := trip_step i limit e
        rw [← trip, ← iterLoop_step_first]
        simp only [Nat.add_lt_add_iff_right, addu]
  rw [iterated]
  have closed : iterLoop (fun x => x + d) (limit - i).toNat a = a + (limit - i) * d := by
    have cert := (turchin_loopRelation_sound (affAccumLoopCert u64RingModel d)
      (limit - i).toNat a).2
    have scale := ringNatScale_u64 (limit - i).toNat d
    have back : UInt64.ofNat (limit - i).toNat = limit - i := by simp
    rw [back] at scale
    exact cert.trans (congrArg (fun z => a + z) scale)
  rw [closed]

/-! ## Emitting the residual term -/

/-- Compile the exit expression at the final state: the counter has reached
the second parameter and the accumulator is the given expression. -/
@[expose] def compileExit (Sig : AlgSig) (acc : WordExpr Sig []) : SymExpr UInt64 → WordExpr Sig []
  | .const w => .litWord w.toBitVec .nil
  | .var k =>
    if k = 3 then acc
    else if k = 0 then .phiVar (.here rfl) .nil
    else .phiVar (.there (.here rfl)) .nil
  | .add x y => .bvBin .add .nil (compileExit Sig acc x) (compileExit Sig acc y)
  | .mul x y => .bvBin .mul .nil (compileExit Sig acc x) (compileExit Sig acc y)

theorem compileExit_eval (Sig : AlgSig) (acc : WordExpr Sig []) (init limit a : UInt64)
    (hacc : evalExpr (loopPhi Sig init limit) .nil acc = a.toBitVec) (s : SymExpr UInt64) :
    evalExpr (loopPhi Sig init limit) .nil (compileExit Sig acc s) =
      (evalSymExpr u64RingModel (bodyEnv init limit limit a) s).toBitVec := by
  induction s with
  | const w => rfl
  | var k =>
    unfold compileExit bodyEnv
    by_cases h3 : k = 3
    · subst h3; simpa [evalSymExpr] using hacc
    · by_cases h0 : k = 0
      · subst h0; rfl
      · by_cases h2 : k = 2
        · subst h2; rfl
        · simp only [h3, h0, h2, ↓reduceIte, evalSymExpr]
          rfl
  | add x y ihx ihy =>
    simp only [compileExit, evalExpr, splitDeltaEnv, ihx, ihy]
    rfl
  | mul x y ihx ihy =>
    simp only [compileExit, evalExpr, splitDeltaEnv, ihx, ihy]
    rfl

/-- A loop with no fuel. It traps with `outOfFuel` in the state it is given. -/
@[expose] def fuelTrap (Sig : AlgSig) : WordLoopTerm Sig :=
  .thetaLoop (a := .unit) (b := .word 64) (phaseStride := 0) 0 .nil (.litUnit .nil)
    (.ret (Nat.le_refl 0) (.inl (.deltaVar (.here (by decide) rfl .nil))))
    (.ret (Nat.le_refl 0) (.deltaVar (.here (by decide) rfl .nil)))

theorem fuelTrap_eval (Sig : AlgSig) (φ : PhiEnv (FutamuraPhi Sig)) (st : MachineState) :
    evalSem φ .nil st (fuelTrap Sig) = (.trapped .outOfFuel st, Aurora.Prelude.StepObs.empty) :=
  rfl

/-- Wrapped trip count `limit - initCounter` as a word expression. -/
@[expose] def tripCount (Sig : AlgSig) (ci : WordExpr Sig []) : WordExpr Sig [] :=
  .bvBin .sub .nil (.phiVar (.there (.here rfl)) .nil) ci

/-- Accumulator after the whole trip: `initAcc + tripCount * d`. -/
@[expose] def finalAcc (Sig : AlgSig) (ci ca : WordExpr Sig []) (d : UInt64) : WordExpr Sig [] :=
  .bvBin .add .nil ca (.bvBin .mul .nil (tripCount Sig ci) (.litWord d.toBitVec .nil))

/-- Residual term of a counting loop. The comparison is omitted when the
fuel exceeds every 64-bit trip count. -/
@[expose] def emitClosed (Sig : AlgSig) (fuel : Nat) (ci ca : WordExpr Sig []) (d : UInt64)
    (exit : SymExpr UInt64) : WordLoopTerm Sig :=
  let done : WordLoopTerm Sig :=
    .ret (Nat.le_refl 0) (compileExit Sig (finalAcc Sig ci ca d) exit)
  if fuel < 2 ^ 64 then
    .gammaMux .nil (.bvUlt .nil (tripCount Sig ci) (.litWord (BitVec.ofNat 64 fuel) .nil))
      done (fuelTrap Sig)
  else done

theorem ret_eval (Sig : AlgSig) (φ : PhiEnv (FutamuraPhi Sig)) (st : MachineState)
    (e : WordExpr Sig []) :
    evalSem φ .nil st (.ret (Nat.le_refl 0) e : WordLoopTerm Sig) =
      (.ok (evalExpr φ .nil e) st, Aurora.Prelude.StepObs.empty) :=
  rfl

theorem mux_eval (Sig : AlgSig) (φ : PhiEnv (FutamuraPhi Sig)) (st : MachineState)
    (cond : Expr Sig (FutamuraPhi Sig) [] .bool .pub) (yes no : WordLoopTerm Sig) :
    evalSem φ .nil st (.gammaMux .nil cond yes no) =
      muxObs (@ite _ (@Eq Bool (evalExpr φ .nil cond) true) (instDecidableEqBool _ _)
        (evalSem φ .nil st yes) (evalSem φ .nil st no)) :=
  rfl

theorem tripTest_eval (Sig : AlgSig) (fuel : Nat) (small : fuel < 2 ^ 64) (ci : WordExpr Sig [])
    (init limit : UInt64) :
    evalExpr (loopPhi Sig init limit) .nil
        (.bvUlt .nil (tripCount Sig ci) (.litWord (BitVec.ofNat 64 fuel) .nil)) =
      decide ((limit - UInt64.ofBitVec (evalExpr (loopPhi Sig init limit) .nil ci)).toNat < fuel) := by
  show BitVec.ult (BitVec.sub limit.toBitVec (evalExpr (loopPhi Sig init limit) .nil ci))
    (BitVec.ofNat 64 fuel) = _
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  rfl

theorem emitClosed_eval (Sig : AlgSig) (fuel : Nat) (ci ca : WordExpr Sig []) (d : UInt64)
    (exit : SymExpr UInt64) (init limit : UInt64) (st : MachineState) :
    evalSem (loopPhi Sig init limit) .nil st (emitClosed Sig fuel ci ca d exit) =
      (if (limit - UInt64.ofBitVec (evalExpr (loopPhi Sig init limit) .nil ci)).toNat < fuel then
        .ok (evalSymExpr u64RingModel
          (bodyEnv init limit limit
            (UInt64.ofBitVec (evalExpr (loopPhi Sig init limit) .nil ca) +
              (limit - UInt64.ofBitVec (evalExpr (loopPhi Sig init limit) .nil ci)) * d))
          exit).toBitVec st
       else .trapped .outOfFuel st, Aurora.Prelude.StepObs.empty) := by
  have hacc : evalExpr (loopPhi Sig init limit) .nil (finalAcc Sig ci ca d) =
      (UInt64.ofBitVec (evalExpr (loopPhi Sig init limit) .nil ca) +
        (limit - UInt64.ofBitVec (evalExpr (loopPhi Sig init limit) .nil ci)) * d).toBitVec := rfl
  have hdone := compileExit_eval Sig (finalAcc Sig ci ca d) init limit _ hacc exit
  unfold emitClosed
  by_cases small : fuel < 2 ^ 64
  · rw [ite_eq_left small, mux_eval, tripTest_eval Sig fuel small, ret_eval, hdone, fuelTrap_eval]
    by_cases enough :
        (limit - UInt64.ofBitVec (evalExpr (loopPhi Sig init limit) .nil ci)).toNat < fuel
    · simp only [enough, decide_true, ↓reduceIte]
      rfl
    · simp only [enough, decide_false, Bool.false_eq_true, ↓reduceIte]
      rfl
  · have enough :
        (limit - UInt64.ofBitVec (evalExpr (loopPhi Sig init limit) .nil ci)).toNat < fuel :=
      Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.le_of_not_lt small)
    rw [ite_eq_right small, ret_eval, hdone, ite_eq_left enough]

/-! ## The transformer -/

/-- Replace an accepted counting loop by its closed form. `none` means the
term is not in the fragment or its accumulator update is not a checked
constant increment; the caller keeps the original term. -/
@[expose] def supercompileLoop? (Sig : AlgSig) (t : WordLoopTerm Sig) : Option (WordLoopTerm Sig) :=
  (raiseLoop? Sig t).bind fun r =>
    (affineIncrement? r.shape).map fun d =>
      emitClosed Sig r.fuel r.initCounter r.initAcc d r.shape.exitResult

/-- Acceptance in terms of the shape the front end reads. -/
theorem supercompileLoop?_of_shape (Sig : AlgSig) {t : WordLoopTerm Sig} {sh : StepShape}
    {d : UInt64} (hs : (raiseLoop? Sig t).map (fun r => r.shape) = some sh)
    (hd : affineIncrement? sh = some d) : ∃ t', supercompileLoop? Sig t = some t' := by
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hs
  exact ⟨_, by rw [supercompileLoop?, hr, Option.bind_some, hd, Option.map_some]⟩

/-- The residual term has the same result, final machine state and
observations as the loop, for all parameters and all states. -/
theorem supercompileLoop?_sound (Sig : AlgSig) {t t' : WordLoopTerm Sig}
    (h : supercompileLoop? Sig t = some t') (init limit : UInt64) (st : MachineState) :
    evalSem (loopPhi Sig init limit) .nil st t' = evalSem (loopPhi Sig init limit) .nil st t := by
  obtain ⟨r, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hl, hr, hc, hacc⟩ := affineIncrement?_step hd
  rw [r.sound init limit st, emitClosed_eval,
    wordLoopRun_counting r.shape d init limit st hl hr hc hacc]
  rfl

/-- The same statement for an arbitrary parameter environment. -/
theorem supercompileLoop?_sound_env (Sig : AlgSig) {t t' : WordLoopTerm Sig}
    (h : supercompileLoop? Sig t = some t') (φ : PhiEnv (FutamuraPhi Sig)) (st : MachineState) :
    evalSem φ .nil st t' = evalSem φ .nil st t := by
  cases φ with
  | cons x rest =>
    cases rest with
    | cons y rest =>
      cases rest
      exact supercompileLoop?_sound Sig h (UInt64.ofBitVec x) (UInt64.ofBitVec y) st

/-- The residual term is straight-line: its static cost does not depend on
the fuel of the loop it replaces. -/
theorem supercompileLoop?_cost (Sig : AlgSig) {t t' : WordLoopTerm Sig}
    (h : supercompileLoop? Sig t = some t') : costDynamicWcet t' ≤ 2 := by
  obtain ⟨r, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold emitClosed
  split <;> simp [costDynamicWcet, fuelTrap]

end Aurora.Rewrite.Futamura

end
