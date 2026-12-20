module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Lithium.ProgExec

/-!
# Framed program verification

The continuation consumes the postcondition on every control path. A success
on a canonical pre-view transfers to every concrete layout satisfying the
precondition. The runner sees neither the postcondition nor the search budget.
-/
public section
namespace Aurora.Lithium
open Aurora.Core.Umem Aurora.Core.Syntax Aurora.Surface.Core ObligationCone

/-- Variable i names load i, in execution order. Unbound indices stay universal. -/
@[expose] def LiAssertion.atLoads (loads : Array UInt64) : LiAssertion → LiAssertion
  | .pureRel c => .pureRel (c.bindLoads loads)
  | .sep p q => .sep (atLoads loads p) (atLoads loads q)
  | .wand p q => .wand (atLoads loads p) (atLoads loads q)
  | p => p

@[expose] def checkExit (budget : Nat) (post : LiAssertion) (out : SpatialExit)
    (v : UmemView) : LiResult :=
  if out.trace.steps ≤ budget then
    evalLiNoExclDrop (budget - out.trace.steps) v (post.atLoads out.trace.loads)
  else none

@[expose] def wpProgLi (budget : Nat) (body : SurfTerm) (pre post : LiAssertion) : LiResult :=
  (synthCheckedPreView budget pre).bind fun v => (progAction pre body).wp v (checkExit budget post)

@[expose] def checkProg (budget : Nat) (program : Option SurfTerm)
    (pre post : LiAssertion) : LiResult :=
  match program with
  | some body => wpProgLi budget body pre post
  | none => (synthCheckedPreView budget pre).bind fun v => evalLiNoExclDrop budget v post

/-- Spatial machine execution. Owned bytes provide the loads and store effects
are written through to the machine. The meter saturates at zero. For an
independently supplied backing store, use execChecked to require agreement. -/
@[expose] def execProg (pre : LiAssertion) (body : SurfTerm) (st : MachineState)
    (v : UmemView) : Option (SpatialExit × MachineState × UmemView) :=
  ((progAction pre body).run v).map fun z => (z.1, z.1.trace.apply st, z.2)

@[expose] def execChecked (pre : LiAssertion) (body : SurfTerm) (st : MachineState)
    (v : UmemView) : Option (SpatialExit × MachineState × UmemView) := do
  let (out, heap) ← (progAction pre body).run v
  let final ← out.trace.replay st
  return (out, final, heap)

/-- The same execution occurs in isolation and in the larger heap. Every
exclusive resource is accounted for. Persistent leftovers may be forgotten
while the caller's frame remains literally unchanged. -/
@[expose] def ProgHoare (body : SurfTerm) (pre post : LiAssertion) : Prop :=
  ∀ (st : MachineState) (own frame total : UmemView),
    viewOp own frame = some total → LiSat own pre →
    ∃ (out : SpatialExit) (st' : MachineState) (own' total' used kept residual : UmemView),
      execProg pre body st own = some (out, st', own') ∧
      execProg pre body st total = some (out, st', total') ∧
      viewOp own' frame = some total' ∧
      viewOp used residual = some own' ∧ hasExcl residual = false ∧
      viewOp used frame = some kept ∧ viewOp kept residual = some total' ∧
      LiSat used (post.atLoads out.trace.loads) ∧
      (∀ machine, out.trace.replay st = some machine →
        execChecked pre body st total = some (out, machine, total'))

@[expose] def ProgEntails (program : Option SurfTerm) (pre post : LiAssertion) : Prop :=
  match program with
  | none => ∀ v, LiSat v pre → ∃ owned frame, viewOp owned frame = some v ∧
      LiSat owned post ∧ hasExcl frame = false
  | some body => ProgHoare body pre post

private theorem permuteResidual {used residual own frame total : UmemView}
    (hu : viewOp used residual = some own) (hf : viewOp own frame = some total) :
    ∃ kept, viewOp used frame = some kept ∧ viewOp kept residual = some total := by
  have h := viewOp_assoc used residual frame
  rw [hu, Option.bind_some, hf, viewOp_comm residual frame, ← viewOp_assoc] at h
  exact Option.bind_eq_some_iff.mp h.symm

theorem wpProgLi_sound (budget : Nat) (body : SurfTerm) (pre post : LiAssertion)
    (left : UmemView) (rem : Nat) (h : wpProgLi budget body pre post = some (left, rem)) :
    ProgHoare body pre post := by
  intro st own frame total hop hpre
  obtain ⟨s, hsyn, hw⟩ := Option.bind_eq_some_iff.mp h
  have hs := (synthCheckedPreView_sound budget pre s hsyn).1
  have sim : HeapSim s own frame total :=
    ⟨synthPreView_exact pre own s hpre hs, synthPreView_banks pre own s hpre hs, hop⟩
  obtain ⟨out, s', own', total', runOwn, runTotal, sim', hpost⟩ :=
    (progAction pre body).sound sim hw
  unfold checkExit at hpost
  split at hpost
  · obtain ⟨used, residual, hu, hsat, hdrop⟩ := evalLiNoExclDrop_subsumes
      (post.atLoads out.trace.loads) (budget - out.trace.steps) own' s' left rem
      sim'.sub sim'.rev hpost
    obtain ⟨kept, hk, ht⟩ := permuteResidual hu sim'.op
    refine ⟨out, out.trace.apply st, own', total', used, kept, residual, ?_, ?_,
      sim'.op, hu, hdrop, hk, ht, hsat, ?_⟩
    · unfold execProg
      rw [runOwn]
      rfl
    · unfold execProg
      rw [runTotal]
      rfl
    · intro machine hm
      unfold execChecked
      rw [runTotal]
      change (out.trace.replay st).bind (fun m => some (out, m, total')) = _
      rw [hm]
      rfl
  · cases hpost

/-- A successful automatic judgment always has a concrete pre-state.
Even false arithmetic premises cannot produce a vacuous success. -/
theorem checkProg_inhabited (budget : Nat) (program : Option SurfTerm)
    (pre post : LiAssertion) (left : UmemView) (rem : Nat)
    (h : checkProg budget program pre post = some (left, rem)) :
    ∃ v, LiSat v pre := by
  cases program <;>
    obtain ⟨s, hs, _⟩ := Option.bind_eq_some_iff.mp h <;>
    exact ⟨s, (synthCheckedPreView_sound budget pre s hs).2⟩

theorem checkProg_sound (budget : Nat) (program : Option SurfTerm)
    (pre post : LiAssertion) (left : UmemView) (rem : Nat)
    (h : checkProg budget program pre post = some (left, rem)) :
    ProgEntails program pre post := by
  cases program with
  | some body => exact wpProgLi_sound budget body pre post left rem h
  | none =>
    obtain ⟨s, hs, hv⟩ := Option.bind_eq_some_iff.mp h
    exact evalLiNoExclDrop_transfer pre post budget s left rem
      (synthCheckedPreView_sound budget pre s hs).1 hv


/-- Clients admitting only globally unique resource IDs must check the
whole heap. Ordinary path separation alone cannot establish this: an
unrelated path may already carry the next generation of a slot. -/
@[expose] def execUnique (pre : LiAssertion) (body : SurfTerm) (st : MachineState)
    (v : UmemView) : Option (SpatialExit × MachineState × UmemView) :=
  if uniqueResourceIds v then
    (execChecked pre body st v).filter fun r => uniqueResourceIds r.2.2
  else none

/-- A verified source always has a well-typed, exact-use core elaboration. -/
theorem wpProgLi_admitted {budget body pre post r}
    (accepted : wpProgLi budget body pre post = some r) :
    ∃ term, elabSurfTerm [] body = .ok term ∧ term.term.exactBindings = true ∧
      (term.sec = .pub → term.term.isIfcSafe = true) := by
  cases h : elabSurfTerm [] body with
  | error msg =>
    obtain ⟨v, _, hv⟩ := Option.bind_eq_some_iff.mp accepted
    unfold progAction at hv
    rw [h] at hv
    cases hv
  | ok e =>
    exact ⟨e, rfl, elabSurfTerm_exact h, fun hp => elabSurfTerm_ifc h hp⟩

end Aurora.Lithium
