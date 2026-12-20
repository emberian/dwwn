module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.PolarizedReduction
public import Aurora.Core.ExactBindings

/-!
# Compiling the value and shift fragment to System D

This is an environment-specialized CPS translation. Aurora primitives run
at specialization time in their typed expression environments. System D
executes the control, including sum elimination for the two residual
branches of a mux. The only terminal in System D is `done : Nat → CmdD`.
The client therefore supplies an arbitrary observation of the *whole*
result (including final state and trace), without a fixed serialization
or an assumption on the carrier of an algebraic regime.
-/

public section
namespace Aurora.Meta.PolarizedMetatheory
open Aurora.Core Aurora.Core.Syntax

set_option backward.match.sparseCases false

/-- Closed compiled code can be inserted underneath either sort of binder.
Each instruction attaches its reduction budget at construction. During
CPS translation, `uses` carries one path-specific count back to each
enclosing linear binder. All counters are discharged before execution. -/
structure ClosedCodeD where
  cmd : CmdD
  fuel : Nat
  uses : List Nat
  typed : ∀ Γ Δ, SysDCmdTyped Γ Δ cmd
  closed : ∀ σ, substCmdD σ cmd = cmd

namespace ClosedCodeD

@[expose] def halt (n : Nat) : ClosedCodeD :=
  ⟨.done n, 0, [], fun _ _ => .done, fun _ => rfl⟩

/-- Observe the budgeted execution and the pending multiplicities. -/
@[expose] def result (c : ClosedCodeD) : CmdD × List Nat :=
  ((runCuts c.fuel c.cmd).1, c.uses)

/-- Data-dependent control is a positive sum cut. Both branches remain in
the command until the principal reduction chooses one of them. -/
@[expose] def branch (b : Bool) (x y : ClosedCodeD) : ClosedCodeD where
  cmd := .cut (if b then .inlVal .unitVal else .inrVal .unitVal)
    (.plus .unitPos .unitPos) .pos (.casePlus x.cmd y.cmd)
  fuel := (if b then x.fuel else y.fuel) + 1
  uses := if b then x.uses else y.uses
  typed _ _ := .cut (.plus .unitPos .unitPos)
    (by cases b; exact .inrR .unitR; exact .inlR .unitR)
    (.plusL (x.typed _ _) (y.typed _ _))
  closed σ := by
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, substCmdD,
      substProdD, substConsD, x.closed, y.closed]

theorem branch_result (b : Bool) (x y : ClosedCodeD) :
    (branch b x y).result = (if b then x.result else y.result) := by
  cases b
  · change ((runCuts y.fuel (substVarCmdD 0 .unitVal y.cmd)).1, y.uses) = y.result
    unfold substVarCmdD
    rw [y.closed]
    rfl
  · change ((runCuts x.fuel (substVarCmdD 0 .unitVal x.cmd)).1, x.uses) = x.result
    unfold substVarCmdD
    rw [x.closed]
    rfl

/-- A negative continuation packaged as positive data. Consuming the
down-shift substitutes the thunk for the bound variable before forcing it. -/
@[expose] def shift (k : ClosedCodeD) : ClosedCodeD where
  cmd := .cut (.downVal (.lamBot k.cmd)) (.downShift .neg .botNeg) .pos
    (.lamDown (.cut (.var 0) .botNeg .neg .botObs))
  fuel := k.fuel + 2
  uses := k.uses
  typed _ _ := .cut (.downShift .botNeg) (.downR (.botR (k.typed _ _)))
    (.downL (.cut .botNeg (.varR rfl) .botL))
  closed σ := by simp only [substCmdD, substProdD, substConsD, k.closed]; rfl

theorem shift_result (k : ClosedCodeD) : k.shift.result = k.result := rfl

/-- Eliminate the tensor of a sequencing token and the delayed continuation.
Both fields of the binary pattern are used at their de Bruijn indices. -/
@[expose] def unpair (k : ClosedCodeD) : ClosedCodeD where
  cmd := .cut (.pairVal .unitVal (.downVal (.lamBot k.cmd)))
    (.tensor .unitPos (.downShift .neg .botNeg)) .pos
    (.lamPair (.cut (.var 0) .unitPos .pos
      (.lamUnit (.cut (.var 1) (.downShift .neg .botNeg) .pos
        (.lamDown (.cut (.var 0) .botNeg .neg .botObs))))))
  fuel := k.fuel + 4
  uses := k.uses
  typed _ _ := .cut (.tensor .unitPos (.downShift .botNeg))
    (.pairR .unitR (.downR (.botR (k.typed _ _))))
    (.pairL (.cut .unitPos (.varR rfl) (.unitL (.cut (.downShift .botNeg) (.varR rfl)
      (.downL (.cut .botNeg (.varR rfl) .botL))))))
  closed σ := by simp only [substCmdD, substProdD, substConsD, k.closed]; rfl

theorem unpair_result (k : ClosedCodeD) : k.unpair.result = k.result := rfl

/-- A positive administrative cut for a persistent let. The producer
returns through the outer covariable. Its lift binds a different covariable
used by the inner thunk. -/
@[expose] def bindCut (k : CmdD) : CmdD :=
  let A := SysDTy.liftNeg .pos .botNeg
  .cut (.mu (.cut (.lamLift (.cut (.lamBot k) .botNeg .neg (.covar 0))) A .pos (.covar 0)))
    A .pos (.muTilde (.cut (.var 0) A .pos (.liftObs .botObs)))

@[expose] def bind (k : ClosedCodeD) : ClosedCodeD where
  cmd := bindCut k.cmd
  fuel := k.fuel + 4
  uses := k.uses
  typed _ _ := .cut (.liftNeg .botNeg)
    (.actR (.cut (.liftNeg .botNeg) (.liftNegR
      (.cut .botNeg (.botR (k.typed _ _)) (.covarL rfl))) (.covarL rfl)))
    (.actL (.cut (.liftNeg .botNeg) (.varR rfl) (.liftNegL .botL)))
  closed σ := congrArg bindCut (k.closed σ.right.right)

theorem bind_result (k : ClosedCodeD) : k.bind.result = k.result := by
  let A := SysDTy.liftNeg .pos .botNeg
  let e := ConsD.muTilde (.cut (.var 0) A .pos (.liftObs .botObs))
  change ((runCuts k.fuel (substCovarCmdD 0 .botObs
    (substCmdD (DSub.singleCovar 0 e).right k.cmd))).1, k.uses) = k.result
  unfold substCovarCmdD
  rw [k.closed, k.closed]
  rfl

/-- At a specialized sum input only one payload is available. The sum
carries the corresponding suspended computation to its elimination site. -/
@[expose] def sum (b : Bool) (k : ClosedCodeD) : ClosedCodeD where
  cmd :=
    let A := SysDTy.downShift .neg .botNeg
    let v := ProdD.downVal (.lamBot k.cmd)
    let force := CmdD.cut (.var 0) A .pos (.lamDown (.cut (.var 0) .botNeg .neg .botObs))
    .cut (if b then .inlVal v else .inrVal v) (.plus A A) .pos (.casePlus force force)
  fuel := k.fuel + 3
  uses := k.uses
  typed _ _ := .cut (.plus (.downShift .botNeg) (.downShift .botNeg))
    (by cases b
        · exact .inrR (.downR (.botR (k.typed _ _)))
        · exact .inlR (.downR (.botR (k.typed _ _))))
    (by apply SysDConsTyped.plusL <;> exact .cut (.downShift .botNeg) (.varR rfl)
          (.downL (.cut .botNeg (.varR rfl) .botL)))
  closed σ := by
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, substCmdD,
      substProdD, substConsD, k.closed] <;> rfl

theorem sum_result (b : Bool) (k : ClosedCodeD) : (sum b k).result = k.result := by
  cases b <;> rfl

/-! ## Linear let demand

The pure data are static. Their dynamic availability is represented by
a suspended lifted unit. Emit one demand per pathwise use at increasing
de Bruijn indices, with the residual body under the final pattern. The
single unit elimination marks entry to this producer, independently of
the number of subsequent reads. A statically dead binding disappears.
-/

private theorem readLifts_sub (k : ClosedCodeD) (n : Nat) {i : Nat} {σ : DSub}
    (fixed : σ.var i = .var i) :
    substCmdD σ (readLiftsD k.cmd n i) = readLiftsD k.cmd n i := by
  induction n generalizing i σ with
  | zero => exact k.closed σ
  | succ n ih =>
    have next : σ.left.var (i+1) = .var (i+1) := congrArg (renProdD Nat.succ id) fixed
    rw [readLiftsD, substCmdD, substProdD, fixed, substConsD, ih next]

@[expose] def share (n : Nat) (k : ClosedCodeD) : ClosedCodeD where
  cmd :=
    let A := SysDTy.liftPos .need .unitPos
    .cut (.mu (workD 1 (.cut (.liftVal .unitVal) A .need (.covar 0))))
      A .need (.muTilde (readLiftsD k.cmd (n+1) 0))
  fuel := 1 + (k.fuel + (n+1) + 1) + 1
  uses := k.uses
  typed _ _ := .cut (.liftPos .unitPos)
    (.actR (workD_typed (.cut (.liftPos .unitPos) (.liftPosR .unitR) (.covarL rfl)) 1))
    (.actL (readLiftsD_typed k.cmd (n+1) k.typed rfl))
  closed σ := by
    simp only [substCmdD, substProdD, substConsD, workD_sub]
    rw [readLifts_sub k (n+1) (σ := σ.left) (i := 0) rfl]
    rfl

theorem share_trace (n : Nat) (k : ClosedCodeD) :
    runCuts (share n k).fuel (share n k).cmd =
      ((runCuts k.fuel k.cmd).1, 1 + (runCuts k.fuel k.cmd).2) := by
  have demand : heapDemandD (.input 0) (readLiftsD k.cmd (n+1) 0) = true := by
    simp only [readLiftsD, heapDemandD, DTarget.atVar, decide_true]
  have h := need_shared_once (.liftPos .need .unitPos) _ 1 (k.fuel + (n+1)) _
    (.lift .unit) rfl demand
  have lookup : (DSub.singleVar 0 (.liftVal .unitVal)).var 0 = .liftVal .unitVal := rfl
  unfold substVarCmdD at h
  rw [readLiftsD_install _ _ k.closed lookup, installedD_run _ _ _ k.closed] at h
  exact h

@[expose] def push (n : Nat) (k : ClosedCodeD) : ClosedCodeD :=
  { k with uses := n :: k.uses }

@[expose] def discharge (k : ClosedCodeD) : ClosedCodeD :=
  let out := match k.uses.headD 0 with
    | 0 => k
    | n+1 => share n k
  { out with uses := k.uses.tail }

theorem discharge_trace (k : ClosedCodeD) :
    runCuts k.discharge.fuel k.discharge.cmd =
      ((runCuts k.fuel k.cmd).1, (if k.uses.headD 0 = 0 then 0 else 1) +
        (runCuts k.fuel k.cmd).2) := by
  unfold discharge
  cases k.uses.headD 0 with
  | zero => simp only [ite_true, Nat.zero_add]
  | succ n => exact share_trace n k

theorem discharge_result (k : ClosedCodeD) :
    k.discharge.result = (k.result.1, k.result.2.tail) :=
  by unfold result; rw [discharge_trace]; rfl

theorem push_result (n : Nat) (k : ClosedCodeD) :
    (push n k).result = (k.result.1, n :: k.result.2) := rfl

end ClosedCodeD

variable {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)} {Δ : List (BindEntry S)}
  {p q : Nat} {a : Ty S} {s : SecrecyLabel}

/-- A structural check of the source fragment. All pure expression forms
are admissible, including virtual wires and reads of committed cells. -/
@[expose] def CompilableD {Φ Δ p q a s} (t : Term S Φ Δ p q a s) : Prop :=
  match t with
  | .ret .. => True
  | .letNeed _ _ _ _ k => CompilableD k
  | .letPhi _ x k => CompilableD x ∧ CompilableD k
  | .letPair _ _ _ _ _ _ k => CompilableD k
  | .shiftCommit _ _ _ _ _ _ k => CompilableD k
  | .gammaMux _ _ x y => CompilableD x ∧ CompilableD y
  | .caseSum _ _ _ _ _ _ x y => CompilableD x ∧ CompilableD y
  | _ => False
termination_by structural t

/-- The path convention is that of `Term.deltaPathReads`. The left and
right sides of a persistent let have disjoint subtrees. -/
@[expose] def seqPathD (x y : ControlPath) : ControlPath
  | [] => 0
  | 0 :: w => x w
  | _ :: w => y w

@[expose] def armPathD (b : Bool) (x : ControlPath) : ControlPath
  | [] => if b then 0 else 1
  | _ :: w => x w

abbrev KontD (a : Ty S) := a.denote → MachineState → StepObs → ControlPath → ClosedCodeD

/-- Specializing a shift produces the new slot, the updated state and the
observable amount of transcript traffic. -/
@[expose] def prepareCommitD (ty : Ty S) (l : SecrecyLabel) (g : FIPGrade)
    (st : MachineState) (p : Nat) (holder : CommitHolder) (tag : UInt64) (v : ty.denote) :
    EntryDenote ⟨.downPos ty, g, l⟩ × MachineState × StepObs :=
  let phase := p + st.phaseOffset
  let z := mkEntryVal (ty := .downPos ty) (sec := l) g ⟨v, phase⟩
  let absorbed := if l == .pub && holder == .localProver then
      tag :: UInt64.ofNat phase :: ty.encodeWords v
    else st.blindCommit tag phase holder (ty.encodeWords v) (st.padTape st.blindNonce)
  let mid := if l == .pub && holder == .localProver then
      { st with transcript := st.transcript ++ absorbed }
    else { st with transcript := st.transcript ++ absorbed, blindNonce := st.blindNonce + 1 }
  (z, mid, { StepObs.empty with transcriptCount := absorbed.length })

/-- Compile in CPS. The right-hand side of a persistent let is compiled
with the translation of the body as its continuation. A mux retains both
compilations. At a shift, update the static machine environment using
the same holder, phase offset and pad discipline as the source. -/
@[expose] def lowerD {Φ Δ p q a s} (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)
    (t : Term S Φ Δ p q a s) (h : CompilableD t) (k : KontD a) : ClosedCodeD :=
  match t, h with
  | .ret _ x, _ => k (evalExpr φ δ x) st .empty (fun _ => 0)
  | .letNeed (a := ty) (secA := l) g _ sp x body, h =>
    let (dl, dr) := splitDeltaEnv sp δ
    let z := mkEntryVal (ty := ty) (sec := l) g (evalExpr φ dl x)
    .discharge (lowerD φ (.cons z dr) st body h fun y final obs path =>
      .push (body.deltaPathReads 0 path) (k y final obs path))
  | .letPhi (a := ty) sp x body, h =>
    let (dl, dr) := splitDeltaEnv sp δ
    lowerD φ dl st x h.1 fun v mid obs px =>
      .bind (lowerD (.cons (ty := ty) (sec := .pub) v φ) dr mid body h.2
        (fun y final obs' py => k y final (obs.append obs') (seqPathD px py)))
  | .letPair (a₁ := t₁) (a₂ := t₂) (secP := l) g j _ _ sp x body, h =>
    let (dl, dr) := splitDeltaEnv sp δ
    let (v,w) := evalExpr φ dl x
    let z := mkEntryVal (ty := t₁) (sec := l) g v
    let u := mkEntryVal (ty := t₂) (sec := l) j w
    .unpair (lowerD φ (.cons z (.cons u dr)) st body h k)
  | .shiftCommit (a := ty) (secA := l) holder tag g _ sp x body, h =>
    let (dl, dr) := splitDeltaEnv sp δ
    let (z, mid, obs) := prepareCommitD ty l g st p holder tag (evalExpr φ dl x)
    .shift (lowerD φ (.cons z dr) mid body h (fun y final obs' => k y final (obs.append obs')))
  | .gammaMux (secCond := l) sp cond x y, h =>
    let (dl, dr) := splitDeltaEnv sp δ
    let obs := { StepObs.empty with secretDepBranch := (l == SecrecyLabel.hid) }
    let next (b : Bool) : KontD a := fun v final obs' path =>
      k v final (obs.append obs') (armPathD b path)
    .branch (evalExpr φ dl cond) (lowerD φ dr st x h.1 (next true)) (lowerD φ dr st y h.2 (next false))
  | .caseSum (a₁ := t₁) (a₂ := t₂) (secP := l) g j _ _ sp scrut x y, h =>
    let (dl, dr) := splitDeltaEnv sp δ
    let obs := { StepObs.empty with secretDepBranch := (l == SecrecyLabel.hid) }
    let next (b : Bool) : KontD a := fun v final obs' path =>
      k v final (obs.append obs') (armPathD b path)
    Sum.elim
      (fun v =>
        let z := mkEntryVal (ty := t₁) (sec := l) g v
        .sum true (lowerD φ (.cons z dr) st x h.1 (next true)))
      (fun v =>
        let z := mkEntryVal (ty := t₂) (sec := l) j v
        .sum false (lowerD φ (.cons z dr) st y h.2 (next false)))
      (evalExpr φ dl scrut)
  | .squeezeChallenge .., h | .readReg .., h | .readPc .., h | .memLoad .., h
  | .memStore .., h | .specCapCheck .., h | .parCommit .., h | .thetaLoop .., h
  | .bridgeCut .., h | .parkCut .., h | .fillCut .., h => False.elim h
termination_by structural t

/-- The stronger induction invariant quantifies over arbitrary closed
continuations and shows that this fragment never traps. -/
theorem lowerD_sound (t : Term S Φ Δ p q a s) (h : CompilableD t)
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) :
    ∃ v final obs, evalSem φ δ st t = (.ok v final, obs) ∧
      ∃ path, ∀ k, (lowerD φ δ st t h k).result = (k v final obs path).result := by
  induction t generalizing st with
  | ret _ x => exact ⟨evalExpr φ δ x, st, .empty, rfl, fun _ => 0, fun _ => rfl⟩
  | @letNeed _ _ _ _ _ _ ty _ l _ g _ sp x body ih =>
    let z := mkEntryVal (ty := ty) (sec := l) g (evalExpr φ (splitDeltaEnv sp δ).1 x)
    obtain ⟨v,m,o,he,path,hk⟩ := ih h φ (.cons z (splitDeltaEnv sp δ).2) st
    refine ⟨v,m,o,he,path,?_⟩
    intro k
    change (ClosedCodeD.discharge _).result = _
    rw [ClosedCodeD.discharge_result, hk]
    rfl
  | @letPair _ _ _ _ _ _ t₁ t₂ _ l _ g j _ _ sp x body ih =>
    let pair := evalExpr φ (splitDeltaEnv sp δ).1 x
    let z := mkEntryVal (ty := t₁) (sec := l) g pair.1
    let u := mkEntryVal (ty := t₂) (sec := l) j pair.2
    obtain ⟨v,m,o,he,path,hk⟩ := ih h φ (.cons z (.cons u (splitDeltaEnv sp δ).2)) st
    exact ⟨v,m,o,he,path,fun k => (ClosedCodeD.unpair_result _).trans (hk k)⟩
  | @letPhi _ _ _ _ _ _ _ ty _ _ sp x body ix ib =>
    obtain ⟨u,mid,o₁,he₁,px,hk₁⟩ := ix h.1 φ (splitDeltaEnv sp δ).1 st
    obtain ⟨v,m,o₂,he₂,py,hk₂⟩ := ib h.2 (.cons (ty := ty) (sec := .pub) u φ)
      (splitDeltaEnv sp δ).2 mid
    refine ⟨v,m,o₁.append o₂,?_,seqPathD px py,?_⟩
    · simp only [evalSem, he₁, he₂]
    · intro k
      exact (hk₁ _).trans ((ClosedCodeD.bind_result _).trans (hk₂ _))
  | @shiftCommit _ _ _ _ p _ ty _ l _ holder tag g _ sp x body ih =>
    let commit := prepareCommitD ty l g st p holder tag (evalExpr φ (splitDeltaEnv sp δ).1 x)
    obtain ⟨v,m,o,he,path,hk⟩ := ih h φ (.cons commit.1 (splitDeltaEnv sp δ).2) commit.2.1
    refine ⟨v,m,commit.2.2.append o,?_,path,?_⟩
    · exact congrArg (fun r => (r.1, commit.2.2.append r.2)) he
    · intro k
      exact (ClosedCodeD.shift_result _).trans (hk _)
  | @gammaMux _ _ _ _ _ _ ty l _ sp c x y ix iy =>
    let event := { StepObs.empty with secretDepBranch := l == SecrecyLabel.hid }
    cases hc : evalExpr φ (splitDeltaEnv sp δ).1 c
    · obtain ⟨v,m,o,he,path,hk⟩ := iy h.2 φ (splitDeltaEnv sp δ).2 st
      refine ⟨v,m,event.append o,?_,armPathD false path,?_⟩
      · simp only [evalSem, hc, Bool.false_eq_true, ite_false, he, event]
      · intro k
        change (ClosedCodeD.branch _ _ _).result = _
        simp only [hc, ClosedCodeD.branch_result, Bool.false_eq_true, ite_false, hk, event]
    · obtain ⟨v,m,o,he,path,hk⟩ := ix h.1 φ (splitDeltaEnv sp δ).2 st
      refine ⟨v,m,event.append o,?_,armPathD true path,?_⟩
      · simp only [evalSem, hc, ite_true, he, event]
      · intro k
        change (ClosedCodeD.branch _ _ _).result = _
        simp only [hc, ClosedCodeD.branch_result, ite_true, hk, event]
  | @caseSum _ _ _ _ _ _ t₁ t₂ _ l _ g j _ _ sp scrut x y ix iy =>
    let event := { StepObs.empty with secretDepBranch := l == SecrecyLabel.hid }
    cases hc : evalExpr φ (splitDeltaEnv sp δ).1 scrut with
    | inl u =>
      let z := mkEntryVal (ty := t₁) (sec := l) g u
      obtain ⟨v,m,o,he,path,hk⟩ := ix h.1 φ (.cons z (splitDeltaEnv sp δ).2) st
      refine ⟨v,m,event.append o,?_,armPathD true path,?_⟩
      · simp only [evalSem, hc]
        exact congrArg (fun r => (r.1, event.append r.2)) he
      · intro k
        change ClosedCodeD.result (Sum.elim _ _ (evalExpr φ (splitDeltaEnv sp δ).1 scrut)) = _
        simp only [hc, Sum.elim, ClosedCodeD.sum_result]
        rw [hk]
    | inr u =>
      let z := mkEntryVal (ty := t₂) (sec := l) j u
      obtain ⟨v,m,o,he,path,hk⟩ := iy h.2 φ (.cons z (splitDeltaEnv sp δ).2) st
      refine ⟨v,m,event.append o,?_,armPathD false path,?_⟩
      · simp only [evalSem, hc]
        exact congrArg (fun r => (r.1, event.append r.2)) he
      · intro k
        change ClosedCodeD.result (Sum.elim _ _ (evalExpr φ (splitDeltaEnv sp δ).1 scrut)) = _
        simp only [hc, Sum.elim, ClosedCodeD.sum_result]
        rw [hk]
  | _ => exact False.elim h

/-- Specialize the typed CPS translation to a terminal observation. -/
@[expose] def compileCodeD (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)
    (t : Term S Φ Δ p q a s) (h : CompilableD t)
    (observe : StepOutcome a.denote × StepObs → Nat) : ClosedCodeD :=
  lowerD φ δ st t h (fun v m o _ => .halt (observe (.ok v m, o)))

/-- Project the executable syntax from the compiled package. -/
@[expose] def compileTermToCmdD (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)
    (t : Term S Φ Δ p q a s) (h : CompilableD t)
    (observe : StepOutcome a.denote × StepObs → Nat) : CmdD :=
  (compileCodeD φ δ st t h observe).cmd

theorem compileTermToCmdD_typed (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)
    (t : Term S Φ Δ p q a s) (h : CompilableD t) (observe : StepOutcome a.denote × StepObs → Nat) :
    SysDCmdTyped [] [] (compileTermToCmdD φ δ st t h observe) :=
  (compileCodeD φ δ st t h observe).typed [] []

theorem compileTermToCmdD_focalized (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)
    (t : Term S Φ Δ p q a s) (h : CompilableD t) (observe : StepOutcome a.denote × StepObs → Nat) :
    IsFocalizedD (compileTermToCmdD φ δ st t h observe) :=
  sysD_focalization (compileTermToCmdD_typed φ δ st t h observe)

/-- A structural budget computed by the compiler itself, without
executing the target stepper. No pending count escapes a closed client. -/
theorem compileTermToCmdD_normalizes (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)
    (t : Term S Φ Δ p q a s) (h : CompilableD t) (observe : StepOutcome a.denote × StepObs → Nat) :
    let c := compileCodeD φ δ st t h observe
    (runCuts c.fuel (compileTermToCmdD φ δ st t h observe)).1 =
      .done (observe (evalSem φ δ st t)) ∧ c.uses = [] := by
  obtain ⟨_,_,_,he,_,hk⟩ := lowerD_sound t h φ δ st
  rw [he]
  have result := hk (fun v m o _ => .halt (observe (.ok v m, o)))
  exact ⟨congrArg Prod.fst result, congrArg Prod.snd result⟩

/-- No fuel hypothesis. Every observation of the full source result is
the terminal tag reached by the executable System D reduction. -/
theorem compileTermToCmdD_sound (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)
    (t : Term S Φ Δ p q a s) (h : CompilableD t) (observe : StepOutcome a.denote × StepObs → Nat) :
    StepsD (compileTermToCmdD φ δ st t h observe) (.done (observe (evalSem φ δ st t))) := by
  rw [← (compileTermToCmdD_normalizes φ δ st t h observe).1]
  exact runCuts_steps _ _

theorem compileTermToCmdD_iff (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)
    (t : Term S Φ Δ p q a s) (h : CompilableD t)
    (observe : StepOutcome a.denote × StepObs → Nat) (n : Nat) :
    StepsD (compileTermToCmdD φ δ st t h observe) (.done n) ↔
      n = observe (evalSem φ δ st t) := by
  have hs := compileTermToCmdD_sound φ δ st t h observe
  exact ⟨fun hn => CmdD.done.inj (hn.unique hs ⟨_,rfl⟩ ⟨_,rfl⟩), fun e => e.symm ▸ hs⟩

/-- A path-sensitive client. The selector comes from the environment.
The left arm reads the linear context slot twice, the right arm ignores
it. Commit the selected public word and read it back through the shift. -/
@[expose] def chooseCommitD (x y : BitVec 64) :
    Term stdAlgSig [(.bool,.pub)] [] 0 0 (.word 64) .pub :=
  let read : Expr stdAlgSig [(.bool,.pub)] [⟨.word 64,.lin,.pub⟩] (.word 64) .pub :=
    .deltaVar (.here (by decide) rfl .nil)
  .letPhi (a := .word 64) .nil
    (.letNeed .uniq ⟨by decide, rfl⟩ .nil (.litWord (sec := .pub) x .nil)
      (.gammaMux (.cons (g₁ := .zero) (g₂ := .uniq) (by decide) (by decide) .nil)
        (.phiVar (sec := .pub) (.here rfl) (.cons (by decide) .nil))
        (.ret (Nat.le_refl 0) (.bvBin .add (.cons (by decide) (by decide) .nil) read read))
        (.ret (Nat.le_refl 0) (.litWord y (.cons (by decide) .nil)))))
    (.shiftCommit .localProver 17 .lin (by decide) .nil
      (.phiVar (sec := .pub) (.here rfl) .nil)
      (.ret (Nat.le_refl 0) (.readCommitted (.deltaVar (.here (by decide) rfl .nil)))))

theorem chooseCommitD_supported (x y : BitVec 64) : CompilableD (chooseCommitD x y) :=
  ⟨⟨True.intro, True.intro⟩, True.intro⟩

theorem compilableD_witness : CompilableD (chooseCommitD 0 1) := chooseCommitD_supported 0 1

@[expose] def observeWordD (r : StepOutcome (BitVec 64) × StepObs) : Nat :=
  match r.1 with
  | .ok v _ => v.toNat
  | .trapped _ _ => 2^64

theorem compile_chooseCommitD (st : MachineState) (b : Bool) (x y : BitVec 64) :
    StepsD (compileTermToCmdD
      (PhiEnv.cons (Sig := stdAlgSig) (ty := .bool) (sec := .pub) b .nil) .nil st
      (chooseCommitD x y) (chooseCommitD_supported x y) observeWordD)
      (.done (if b then (BitVec.add x x).toNat else y.toNat)) := by
  have hs := compileTermToCmdD_sound
    (PhiEnv.cons (Sig := stdAlgSig) (ty := .bool) (sec := .pub) b .nil) .nil st
    (chooseCommitD x y) (chooseCommitD_supported x y) observeWordD
  cases b <;> exact hs

/-- The read count changes the residual command and its cost. The
two-read path enters the producer once. The zero-read path erases it. -/
theorem chooseCommitD_trace (st : MachineState) (b : Bool) (x y : BitVec 64) :
    let c := compileCodeD
      (PhiEnv.cons (Sig := stdAlgSig) (ty := .bool) (sec := .pub) b .nil) .nil st
      (chooseCommitD x y) (chooseCommitD_supported x y) observeWordD
    c.fuel = (if b then 12 else 7) ∧
      (runCuts c.fuel c.cmd).2 = (if b then 1 else 0) := by
  cases b
  · exact ⟨rfl,rfl⟩
  · refine ⟨rfl,?_⟩
    let k := ClosedCodeD.branch true
      (ClosedCodeD.push 2 (ClosedCodeD.bind (ClosedCodeD.shift
        (ClosedCodeD.halt (BitVec.add x x).toNat))))
      (ClosedCodeD.push 0 (ClosedCodeD.bind (ClosedCodeD.shift (ClosedCodeD.halt y.toNat))))
    exact (congrArg Prod.snd (ClosedCodeD.share_trace 1 k)).trans rfl

end Aurora.Meta.PolarizedMetatheory
end
