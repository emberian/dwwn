module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public meta import Lean
public import Std.Tactic.BVDecide
public import Aurora.Core.SpatialCompiler
public import Aurora.Core.ScopedFoldEngine
public import Aurora.Prelude.BoundedXor
public import Aurora.Tactic.SymWpClients
public import Aurora.Proof.FoldCore.SealAndHotwire

/-!
# Symbolic verification conditions and kernel replay

* `aurora_sym_vc` preprocesses a goal in SymM, introduces binders, simplifies
  the goal and internalizes the local context before Grind discharge.
* `aurora_checked` requires its diagnostic to close the focused goal inside
  `withoutModifyingEnv`. It restores the original state and runs an independent
  proof. `aurora_check_bv` uses Grind congruence and a BV solver as the
  diagnostic, or a structure-pinned BV solver with `types`. Only the replay
  enters the theorem. The final declarations have separate axiom checks.
* `aurora_spatial_vc` splits higher-order spatial clauses and simplifies
  supported branch, join and word obligations.
-/

public section

namespace Aurora.Tactic.SymWp

/-! ## 1. Lean 4.37 `SymM` + `Grind.Goal` Symbolic VC Discharger -/

meta section

open Lean Meta Elab Tactic

/-- Lean 4.37 implements `Grind.GrindM.run` with `Sym.SymM.run`. Keep
preprocessing and simplification inside that single sharing context.
`mkGoalCore` takes the preprocessed metavariable directly. -/
public def runSymVc (mvarId : MVarId) : MetaM Unit := do
  let params ← Grind.mkDefaultParams {}
  Grind.GrindM.run (params := params) do
    let shared ← Sym.preprocessMVar mvarId
    let goal ← Grind.mkGoalCore shared
    let goal ← match (← Grind.Goal.intros goal #[] (hygienic := true)) with
      | .goal _ g => pure g
      | .failed   => pure goal
    let goal ← match ← goal.simp { post := Sym.Simp.evalGround } with
      | .closed => return
      | .noProgress => pure goal
      | .goal g => pure g
    let goal ← Grind.Goal.internalizeAll goal
    match (← Grind.Goal.grind goal) with
    | .closed => pure ()
    | .failed rem =>
      throwError "`aurora_sym_vc` could not close symbolic VC:\n{rem.mvarId}"

/-- Assert at elaboration time that `declName` uses zero `Classical.choice`, zero `sorryAx`,
and zero compiler-trust hooks (`Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`). -/
public def assertZeroChoiceAndPureKernel (declName : Name) : CoreM Unit := do
  let axs ← Lean.collectAxioms declName
  let forbidden : Array Name := #[
    ``Classical.choice,
    ``sorryAx,
    `Lean.ofReduceBool,
    `Lean.ofReduceNat,
    `Lean.trustCompiler
  ]
  for ax in axs do
    if forbidden.contains ax then
      throwError "axiom gate failed on `{declName}`: found forbidden axiom `{ax}` (all axioms: {axs.toList})"

end

/-- Symbolic VC discharger built directly on Lean 4.37 `Lean.Meta.Sym.SymM` + `Grind.Goal`. -/
syntax (name := auroraSymVcTactic) "aurora_sym_vc" : tactic

meta section
open Lean Elab Tactic in
@[tactic auroraSymVcTactic]
public def evalAuroraSymVc : Tactic := fun _ => do
  liftMetaFinishingTactic fun mvarId => runSymVc mvarId
end

/-- Structure-pinning bitvector SAT solver wrapper (`bv_decide [types [...]]`). -/
macro "aurora_bv" types:(Lean.Parser.Tactic.bvTypes)? : tactic =>
  `(tactic| bv_decide $[$types]?)

/-- Apply the bitvector normalizer directly. Use the axiom gate to audit the resulting proof. -/
macro "aurora_bv_norm" types:(Lean.Parser.Tactic.bvTypes)? : tactic =>
  `(tactic| bv_normalize $[$types]?)

/-- E-graph congruence + CaDiCaL bit-blasting (`grind => bv_decide [types [...]]`). -/
macro "aurora_grind_bv" types:(Lean.Parser.Tactic.bvTypes)? : tactic =>
  `(tactic| grind => bv_decide $[$types]?)

/-- Compile-time command verifying that a theorem uses `0 Classical.choice`, `0 sorryAx`, and
`0` compiler-trust hooks via `Lean.collectAxioms`. -/
syntax (name := assertPureAxiomsCmd) "#aurora_assert_zero_choice " ident : command

meta section
open Lean Elab Command in
@[command_elab assertPureAxiomsCmd]
public def elabAssertPureAxioms : CommandElab := fun stx => do
  let id := stx[1]
  let declName ← liftCoreM <| realizeGlobalConstNoOverload id
  liftCoreM <| assertZeroChoiceAndPureKernel declName
end

open Lean Elab Tactic in
/-- Require a successful diagnostic on the focused goal. Discard its
proof and any temporary declarations, including native LRAT checks.
Replay must independently close the original goal. -/
elab "aurora_checked " diagnostic:tactic " replay " proof:tacticSeq : tactic => do
  let saved ← Tactic.saveState
  try
    withoutModifyingEnv do
      withoutRecover <| focusAndDone <| evalTactic diagnostic
  finally
    saved.restore
  withoutRecover <| focusAndDone <| evalTactic proof

macro "aurora_check_bv " types:(Lean.Parser.Tactic.bvTypes)? proof:tacticSeq : tactic => do
  if types.isSome then
    `(tactic| aurora_checked (bv_decide $[$types]?) replay $proof)
  else
    `(tactic| aurora_checked (grind => all_goals bv_decide) replay $proof)

/-! ## Page aliases -/

/-- A generic mask calculation for an uninterpreted lookup. First diagnose
and replay the VPN equality, then use it in a separate permission check.
The exported proof uses shift distribution and mask identities. -/
theorem pte_lookup_congruence_bv
    (pteLookup : BitVec 64 → BitVec 64)
    (va1 va2 : BitVec 64)
    (hSamePage : (va1 &&& (~~~0xFFF#64)) = (va2 &&& (~~~0xFFF#64)))
    (hValidWrite : ((pteLookup (va1 >>> 12)) &&& 0x5#64) = 0x5#64) :
    ((pteLookup (va2 >>> 12)) &&& 0x1#64) = 0x1#64 := by
  have hShiftEq : (va1 >>> 12) = (va2 >>> 12) := by
    aurora_check_bv
      have h := congrArg (fun v : BitVec 64 => v >>> 12) hSamePage
      simp only [BitVec.ushiftRight_and_distrib, show ((~~~0xFFF#64) >>> 12) =
        BitVec.allOnes 64 >>> 12 by decide] at h
      simp only [← BitVec.ushiftRight_and_distrib, BitVec.and_allOnes] at h
      exact h
  aurora_check_bv
    rw [← hShiftEq]
    have h := congrArg (fun v => v &&& 1#64) hValidWrite
    simp only [BitVec.and_assoc, show 5#64 &&& 1#64 = 1#64 by decide] at h
    exact h

/-- The stronger mask fact is shared across the two permission checks. -/
theorem pte_incremental_push_checks
    (pteLookup : BitVec 64 → BitVec 64)
    (vpn1 vpn2 mask : BitVec 64)
    (hEq : vpn1 = vpn2)
    (hMask : (mask &&& 0x7#64) = 0x7#64)
    (hPte : ((pteLookup vpn1) &&& mask) = mask) :
    ((pteLookup vpn2) &&& 0x5#64) = 0x5#64 ∧
    (((pteLookup vpn2) ||| 0x2#64) &&& 0x7#64) = 0x7#64 := by
  rw [← hEq]
  have h := congrArg (fun v => v &&& 7#64) hPte
  simp only [BitVec.and_assoc, hMask] at h
  constructor
  · aurora_check_bv
      have hm := congrArg (fun v => v &&& 5#64) h
      simp only [BitVec.and_assoc, show 7#64 &&& 5#64 = 5#64 by decide] at hm
      exact hm
  · aurora_check_bv
      rw [BitVec.and_or_distrib_right, h]
      decide

open Aul4

/-- The same two six-bit steps as the alias client select both the same
VS/G translation and the same PTE read trace, faults included. -/
theorem sv39_alias_walk (a b : BitVec 64) (vs g : Nat) (mem : PhysMem)
    (same : (a >>> 6) >>> 6 = b >>> 12) :
    walkTwoStagePageTrace sv39Spec sv39x4Spec vs g mem (a.toNat / 4096) =
    walkTwoStagePageTrace sv39Spec sv39x4Spec vs g mem (b.toNat / 4096) := by
  have alias : a.toNat / 4096 = b.toNat / 4096 := Aurora.Tactic.SymWpClients.page_alias a b same
  aurora_checked aurora_sym_vc replay
    exact congrArg (walkTwoStagePageTrace sv39Spec sv39x4Spec vs g mem) alias

#aurora_assert_zero_choice sv39_alias_walk

open Aurora.Core.Syntax

theorem cbv_cap_eval :
    (attenuate ⟨3,7,255,0x12345678,12⟩ 15).rightsBits = 15 := by
  cbv

theorem sym_cbv_cap_eval :
    (attenuate ⟨3,7,255,0x12345678,12⟩ 15).guardBits = 0x12345678 := by
  sym => cbv

/-! ## Binary tower addition and opening masks -/

open Aurora.Proof.FoldCore

/-- Lift the evaluator's word operation to the three coordinates in
encoder order. The native field operation uses Lean's Nat bitwise API,
whose transitive dependencies include choice. Keep the structural proofs
on the evaluated limbs separate from the native refinement step. -/
@[expose] def evalXor192 (a b : GF2_192) : GF2_192 :=
  ⟨⟨evalBvBin .bitXor a.c0.val b.c0.val⟩,
   ⟨evalBvBin .bitXor a.c1.val b.c1.val⟩,
   ⟨evalBvBin .bitXor a.c2.val b.c2.val⟩⟩

theorem xor_linear (a b : GF2_192) : GF2_192.add a b = evalXor192 a b := by
  rw [evalXor192, evalBvBin_bitXor, evalBvBin_bitXor, evalBvBin_bitXor]
  rfl

open Aurora.Prelude.BoundedXor (bvXor_assoc bvXor_comm bvXor_shift_shift)

theorem eval_shift_shift (w pad : GF2_192) : evalXor192 (evalXor192 w pad) pad = w := by
  simp only [evalXor192, evalBvBin, bvXor_shift_shift]

theorem eval_xor_comm_assoc (a b c : GF2_192) :
    evalXor192 a b = evalXor192 b a ∧
    evalXor192 (evalXor192 a b) c = evalXor192 a (evalXor192 b c) := by
  constructor
  · simp only [evalXor192,evalBvBin]
    rw [bvXor_comm a.c0.val, bvXor_comm a.c1.val, bvXor_comm a.c2.val]
  · simp only [evalXor192,evalBvBin,bvXor_assoc]

theorem eval_xor_mask_cancel (a b pad : GF2_192) :
    evalXor192 (evalXor192 a pad) (evalXor192 b pad) = evalXor192 a b := by
  rw [← (eval_xor_comm_assoc _ _ _).2, (eval_xor_comm_assoc a pad b).2,
    (eval_xor_comm_assoc pad b a).1, ← (eval_xor_comm_assoc a b pad).2, eval_shift_shift]

#aurora_assert_zero_choice Aurora.Prelude.BoundedXor.bvXor_comm
#aurora_assert_zero_choice Aurora.Prelude.BoundedXor.bvXor_assoc
#aurora_assert_zero_choice Aurora.Prelude.BoundedXor.bvXor_shift_shift
#aurora_assert_zero_choice eval_xor_comm_assoc
#aurora_assert_zero_choice eval_shift_shift
#aurora_assert_zero_choice eval_xor_mask_cancel

theorem shift_shift (w pad : GF2_192) :
    GF2_192.add (GF2_192.add w pad) pad = w := by
  rw [xor_linear, xor_linear, eval_shift_shift]

theorem xor_mask_cancel (a b pad : GF2_192) :
    GF2_192.add (GF2_192.add a pad) (GF2_192.add b pad) = GF2_192.add a b := by
  simp only [xor_linear, eval_xor_mask_cancel]

/-- At every index of the shipped opening the second shift restores
the input and a common mask cancels from a pairwise sum. -/
theorem opening_mask_laws {I : Type} (a b pad : I → GF2_192) :
    let shift := (codewordMaskedOpening GF2_192.ringModel).maskShift pad
    shift (shift a) = a ∧
      ∀ i, GF2_192.add (shift a i) (shift b i) = GF2_192.add (a i) (b i) := by
  exact ⟨funext fun i => shift_shift (a i) (pad i), fun i => xor_mask_cancel (a i) (b i) (pad i)⟩

#aurora_assert_zero_choice sv39_alias_entry

/-! ## Branching spatial VCs -/

theorem okCongr {A State : Type} {a b : A} {s t : State}
    (v : a = b) (st : s = t) :
    Aurora.Prelude.StepOutcome.ok a s = .ok b t := by
  cases v
  cases st
  rfl

meta section
open Lean Meta Elab Tactic

/-- Internalize the common prefix *before* forking. Goal.apply carries the
shared e-graph to both children, including its cursor into the local context.
Each child's implication introduces only that child's guard. Keep BV leaves
for proof-producing replay outside SymM. -/
private def spatialLeaves (fuel : Nat) (split okEq : Sym.BackwardRule)
    (g : Grind.Goal) : Grind.GrindM (List MVarId) := do
  match fuel with
  | 0 => throwError "spatial VC nesting exceeds maxRecDepth"
  | n + 1 =>
    let g ← match (← g.intros #[]) with
      | .goal _ next => pure next
      | .failed => pure g
    let g ← g.internalizeAll
    if let .goals children ← g.apply split then
      return (← children.mapM (spatialLeaves n split okEq)).flatten
    if let .goals children ← g.apply okEq then
      return (← children.mapM (spatialLeaves n split okEq)).flatten
    if ← g.assumption then return []
    let t ← g.mvarId.getType
    if let some (_, lhs, rhs) := t.eq? then
      if ← g.mvarId.withContext (isDefEq lhs rhs) then
        g.mvarId.refl
        return []
    if t.isConstOf ``True then
      g.mvarId.assign (mkConst ``True.intro)
      return []
    return [g.mvarId]

open Lean Elab Tactic in
elab "aurora_fork_vcs" : tactic => liftMetaTactic fun m => do
  let params ← Grind.mkDefaultParams {}
  let split ← Sym.mkBackwardRuleFromDecl ``And.intro
  let okEq ← Sym.mkBackwardRuleFromDecl ``okCongr
  Grind.GrindM.run (params := params) do
    spatialLeaves (maxRecDepth.get (← getOptions)) split okEq (← Grind.mkGoal m)

/-- Preserve the actual unsolved spatial goal on an unsupported rule. -/
elab "aurora_guard_bv" : tactic => withMainContext do
  let goal ← getMainGoal
  if let some (ty, _, _) := (← goal.getType).eq? then
    if (← whnf ty).isAppOf ``BitVec then return
  throwError "residual spatial VC:\n{goal}"

elab "aurora_reduce_env" : tactic => liftMetaTactic1 fun m => do
  let target ← Meta.transform (← m.getType) (post := fun t => do
    if t.isAppOfArity ``Aurora.Core.Syntax.lookupPhi 6 then
      if let some rhs ← unfoldDefinition? t then
        return .done (← withTransparency .reducible <| whnf rhs)
    return .continue)
  m.change target

end

open Aurora.Core Aurora.Core.Syntax Aurora.Core.Umem Aurora.Core.Spatial Aurora.Core.ScopedFoldEngine

theorem wpOfHolds {S : AlgSig} {Φ Δ p n a l} {t : Term S Φ Δ p n a l}
    {φ : PhiEnv Φ} {δ : DeltaEnv Δ} {s : MachineState} {w : UmemView} {Q : Post a.denote}
    (h : Holds (compile t).vcs ⟨(φ,δ),s,w,Q⟩) :
    LocalWP concreteUmemHeapModel (fun st => evalSem φ δ st t) Q s w :=
  (compile t).sound ⟨(φ,δ),s,w,Q⟩ h

/-- Summarize two returning predecessors by their incoming value. This is a
single rewrite at the join, independent of the size of the continuation. -/
theorem muxReturn {S : AlgSig} {Φ Δ₁ Δ₂ Δ p n a sec l}
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (s : MachineState) (sp : SplitCtx Δ₁ Δ₂ Δ)
    (b : Expr S Φ Δ₁ .bool sec) (x y : Expr S Φ Δ₂ a l) (h : p ≤ n) :
    evalSem φ δ s (.gammaMux sp b (.ret h x) (.ret h y)) =
      (.ok (if (show Bool from evalExpr φ (splitDeltaEnv sp δ).1 b) then evalExpr φ (splitDeltaEnv sp δ).2 x
            else evalExpr φ (splitDeltaEnv sp δ).2 y) s,
       { StepObs.empty with secretDepBranch := (sec == .hid) }) := by
  rw [evalSem]
  cases splitDeltaEnv sp δ with
  | mk l r =>
    dsimp only
    cases evalExpr φ l b <;> cases sec <;> rfl

/-- Discharge the word rule once, before instantiating it with arbitrary
joined expressions. SAT preprocessing can otherwise treat an evaluator
conditional and its definitionally equal Boolean conditional as unrelated. -/
theorem commuteWordAdd (x y : BitVec 64) : BitVec.add x y = y + x := by
  change x + y = y + x
  aurora_check_bv exact BitVec.add_comm _ _

/-- Accept a pointwise LocalWP, a contract triple or open Holds clauses.
The list names the client definitions and pure facts to simplify.
The first pass emits guarded clauses. The second reduces each summarized
join without expanding the interpreter inside its predecessors. -/
macro "aurora_spatial_vc" "[" defs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic|
    (first
       | refine vcgen_sound _ _ _ ?_
         apply emit_valid.mpr
       | simp (config := { failIfUnchanged := false }) only
           [frameRenameSim, PhiRenamingSim, ZeroFrameWeakeningSim]
         apply wpOfHolds
       | skip
     simp only [$[$defs],*, compile, Recipe.transport, bindAt, holds_tail, substitute,
       branch, pureResult, gate, advance, withSlot, effect, holds_guard, holds_subst,
       holds_append, holds_single, false_implies, Bool.false_eq_true, not_false_eq_true, true_implies]
     simp (config := { failIfUnchanged := false }) only [holds_subst, holds_guard,
       holds_append, holds_single, runTerm, muxReturn, joinPost, tailObligation,
       splitDeltaEnv, evalExpr, lookupPhi, evalBvBin, ite_self, Term.isIfcSafe, Term.justReturns]
     aurora_reduce_env
     aurora_fork_vcs
     all_goals
       first
       | rfl
       | assumption
       | exact ite_self _
       | solve | symm; apply ite_self
       | solve | apply unchanged_heap <;> rfl
       | solve | symm; apply ite_eq_left; assumption
       | solve | symm; apply ite_eq_right; assumption
       | exact commuteWordAdd _ _
       | aurora_guard_bv
         aurora_check_bv
           first
           | exact BitVec.add_comm _ _
           | exact BitVec.mul_comm _ _
           | decide))

/-! The programs are uniform in the algebraic signature. This keeps the
word proofs independent of ring dictionaries and their proof dependencies.
The standard instance also exercises the general spatial compiler. -/
abbrev CondScope (S : AlgSig) := [(Ty.bool (Sig := S),SecrecyLabel.pub)]
@[expose] def selectWord (S : AlgSig) (x y : BitVec 64) : Term S (CondScope S) [] 0 0 (.word 64) .pub :=
  .gammaMux (secCond := .pub) .nil (.phiVar (.here rfl) .nil)
    (.ret (Nat.le_refl _) (.litWord x .nil))
    (.ret (Nat.le_refl _) (.litWord y .nil))

theorem selectWord_wp (S : AlgSig) (b : Bool) (s : MachineState) (w : UmemView) (x y : BitVec 64) :
    LocalWP concreteUmemHeapModel
      (fun st => evalSem (PhiEnv.cons (ty := .bool) (sec := .pub) b .nil) .nil st (selectWord S x y))
      (fun z obs u => z = .ok (if b then x else y) s ∧ obs = .empty ∧ u = w) s w := by
  aurora_checked (aurora_spatial_vc [selectWord, CondScope]) replay
    intro f z split real
    cases b <;> exact ⟨w,z,split,real,concrete_intact_refl f s,rfl,rfl,rfl⟩

@[expose] def joinedAdd (S : AlgSig) (x y k : BitVec 64) : Term S (CondScope S) [] 0 0 (.word 64) .pub :=
  .letPhi .nil (selectWord S x y)
    (.ret (Nat.le_refl _) (.bvBin .add .nil (.phiVar (.here rfl) .nil) (.litWord k .nil)))

theorem joinedAdd_wp (S : AlgSig) (b : Bool) (s : MachineState) (w : UmemView) (x y k : BitVec 64) :
    LocalWP concreteUmemHeapModel
      (fun st => evalSem (PhiEnv.cons (ty := .bool) (sec := .pub) b .nil) .nil st (joinedAdd S x y k))
      (fun z obs u => z = .ok (k + if b then x else y) s ∧ obs = .empty ∧ u = w) s w := by
  aurora_checked (aurora_spatial_vc [joinedAdd, selectWord, CondScope]) replay
    intro f z split real
    cases b
    · exact ⟨w,z,split,real,concrete_intact_refl f s,okCongr (commuteWordAdd y k) rfl,rfl,rfl⟩
    · exact ⟨w,z,split,real,concrete_intact_refl f s,okCongr (commuteWordAdd x k) rfl,rfl,rfl⟩

theorem sharedSelection (b : Bool) (x y : BitVec 64) :
    (b = true → x = if b then x else y) ∧ (b ≠ true → y = if b then x else y) := by
  aurora_fork_vcs
  all_goals
    first
    | solve | symm; apply ite_eq_left; assumption
    | solve | symm; apply ite_eq_right; assumption

abbrev selectScope (S : AlgSig) : ArenaDecoder.Scope S := ⟨CondScope S,[],0,0,.word 64,.pub⟩

/-- A selection owns no memory. Every initial machine can back its
contract with a caller-owned aligned word at address 16. -/
@[expose] def selectionContract (S : AlgSig) (seed : MachineState) (x y : BitVec 64) :
    Contract concreteUmemHeapModel (selectScope S) where
  pre _ _ _ _ := True
  post φ _ s w z obs u :=
    z = .ok (if (show Bool from lookupPhi φ (PhiVar.here (sUse := .pub) rfl)) then x else y) s ∧
    obs = .empty ∧ u = w
  live := by
    let frame := singleton (wordPath 0 16) (.rwTwistPage 0)
    refine ⟨.cons true .nil,.nil,seed,.hole,frame,frame,True.intro,?_,
      viewOp_hole_left _,realizes_singleton (.mutableWord 0 16 rfl)⟩
    intro h
    change singleton (wordPath 0 16) (.rwTwistPage 0) = .hole at h
    have e := focus_singleton (wordPath 0 16) (.rwTwistPage 0)
    rw [h] at e
    cases e

theorem selection_contract_valid (S : AlgSig) (seed : MachineState) (x y : BitVec 64) :
    ∀ φ δ s w, (selectionContract S seed x y).pre φ δ s w →
      LocalWP concreteUmemHeapModel (fun st => evalSem φ δ st (selectWord S x y))
        ((selectionContract S seed x y).post φ δ s w) s w := by
  aurora_checked (aurora_spatial_vc [selectWord, selectionContract, selectScope, CondScope]) replay
    intro φ δ s w _
    cases φ with
    | cons b tail =>
      cases tail
      cases δ
      exact selectWord_wp S b s w x y

/-- The shared branch proof also discharges the compiler's emitted
propositions at the production signature. -/
theorem selection_emitted (x y : BitVec 64) :
    ∀ v ∈ emit (selectScope stdAlgSig) (selectWord stdAlgSig x y)
      (selectionContract stdAlgSig ipcInitial x y), SpatialVC.HoldsProp v := by
  apply emit_valid.mpr
  intro φ δ s w _
  aurora_spatial_vc [selectWord, selectionContract, selectScope, CondScope]

@[expose] def readOrDefault (S : AlgSig) (a d : BitVec 64) : Term S (CondScope S) [] 0 0 (.word 64) .pub :=
  .gammaMux (secCond := .pub) .nil (.phiVar (.here rfl) .nil)
    (.memLoad 0 .b8 .lin ⟨by decide, by decide⟩ .nil (.litAddr a .nil)
      (.ret (Nat.le_refl _) (.deltaVar (.here rfl rfl .nil))))
    (.ret (Nat.le_refl _) (.litWord d .nil))

theorem readOrDefault_wp (S : AlgSig) (b : Bool) (s : MachineState) (w : UmemView) (a d : BitVec 64)
    (fuel : (s.meter == 0) = false) (auth : CanRead w 0 a .b8) :
    LocalWP concreteUmemHeapModel
      (fun st => evalSem (PhiEnv.cons (ty := .bool) (sec := .pub) b .nil) .nil st (readOrDefault S a d))
      (fun z obs u =>
        z = (if b then .ok (s.mem 0 a) { s with meter := s.meter - 1 } else .ok d s) ∧
        obs = (if b then { StepObs.empty with memAccesses := [⟨0,a,8,false⟩] } else .empty) ∧
        u = w ∧ CanRead u 0 a .b8) s w := by
  aurora_checked (aurora_spatial_vc [readOrDefault, CondScope, fuel]) replay
    intro f z split real
    cases b with
    | false => exact ⟨w,z,split,real,concrete_intact_refl f s,rfl,rfl,rfl,auth⟩
    | true =>
      obtain ⟨z',split',real',intact⟩ :=
        unchanged_heap (s := s) (t := {s with meter := s.meter - 1}) w rfl rfl rfl f z split real
      dsimp only
      simp only [readOrDefault, evalSem, splitDeltaEnv, evalExpr, lookupPhi, fuel,
        Bool.false_eq_true, ↓reduceIte]
      exact ⟨w,z',split',real',intact,rfl,rfl,rfl,auth⟩

#aurora_assert_zero_choice selectWord_wp
#aurora_assert_zero_choice joinedAdd_wp
#aurora_assert_zero_choice selection_contract_valid
#aurora_assert_zero_choice readOrDefault_wp
#aurora_assert_zero_choice Aurora.Tactic.SymWp.commuteWordAdd

#aurora_assert_zero_choice Aurora.Tactic.SymWp.okCongr
#aurora_assert_zero_choice Aurora.Tactic.SymWp.sharedSelection

#aurora_assert_zero_choice Aurora.Tactic.SymWpClients.page_alias
#aurora_assert_zero_choice Aurora.Tactic.SymWpClients.alias_store_denied
#aurora_assert_zero_choice Aurora.Tactic.SymWpClients.interrupt_fields
#aurora_assert_zero_choice Aurora.Tactic.SymWpClients.retry_fields
#aurora_assert_zero_choice Aurora.Tactic.SymWpClients.stale_keeps_ownership
#aurora_assert_zero_choice Aurora.Tactic.SymWpClients.attenuated_guard

end Aurora.Tactic.SymWp

end
