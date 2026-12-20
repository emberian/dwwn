module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.ConeSoundness
public import Aurora.Lithium.ProgDigest
public import Aurora.Lithium.Replay

/-!
# Program obligations and incremental reuse

Program and static obligations inhabit the same telescope. The program theorem
uses the exact source term and the same transitive contract lookup as discharge.
An implementation edit clears its own evidence, whereas a specification edit
uses the recorded read log and preserves disjoint certificates.
-/
public section
namespace Aurora.Lithium.ObligationCone
open Aurora.Core.Umem Aurora.Core.Syntax Aurora.Surface.Core

/-- The result exposed to the author of a specific implementation. -/
@[expose] def ProgOutlineValid (env : SpecEnv) (o : RefineOutline) (body : SurfTerm) : Prop :=
  o.program = some body ∧ ∃ budget goal,
    resolveTargetGoal env (o.coneFuel budget) o.targetSpecIds o.ensures = some goal ∧
    ProgHoare body (o.owns.sep o.requires) goal

theorem OutlineEntailsIn.program {env : SpecEnv} {o : RefineOutline} {body : SurfTerm}
    (h : OutlineEntailsIn env o) (impl : o.program = some body) :
    ProgOutlineValid env o body := by
  obtain ⟨b, g, hr, hp⟩ := h
  rw [impl] at hp
  exact ⟨impl, b, g, hr, hp⟩

/-- A successful automatic attempt has an inhabited precondition. Its program
runs on every satisfying heap and every disjoint extension of that heap. -/
theorem dischargeProgOutline_sound (env : SpecEnv) (budget : Nat) (o : RefineOutline)
    (body : SurfTerm) (frame : UmemView) (cone : List Nat)
    (impl : o.program = some body)
    (ok : (dischargeOutline env budget o).status = .discharged budget frame cone) :
    (∃ v, LiSat v (o.owns.sep o.requires)) ∧
    ∃ goal, resolveTargetGoal env (o.coneFuel budget) o.targetSpecIds o.ensures = some goal ∧
      ProgHoare body (o.owns.sep o.requires) goal := by
  obtain ⟨rem, cert⟩ := (dischargeOutline_certified env budget o frame cone ok).1
  have same : checkOutlineResProj budget (dischargeOutline env budget o) =
      checkOutlineResProj budget o := by
    unfold dischargeOutline
    cases (checkOutlineResProj budget o).evalWithLog env with
    | mk res log =>
      cases res with
      | none => cases o.status <;> rfl
      | some pair => cases pair; rfl
  rw [same] at cert
  obtain ⟨goal, resolved, wp⟩ := resolve_prog_cert env budget o frame rem cone cert
  rw [impl] at wp
  exact ⟨checkProg_inhabited budget (some body) _ _ _ _ wp,
    goal, resolved, wpProgLi_sound budget body _ _ _ _ wp⟩

/-- No search is performed by the update. This applies to a semantic proof
and to an automatically verified implementation alike. -/
theorem mixin_override_preserves_disjoint_prog_cones
    (env : SpecEnv) (m : SpecMixinLayer) (tele : ProofTelescope)
    (valid : ValidProofTelescope env tele) (o : RefineOutline) (mem : o ∈ tele)
    (body : SurfTerm) (impl : o.program = some body) (budget : Nat)
    (frame : UmemView) (cone : List Nat) (ok : o.status = .discharged budget frame cone)
    (disjoint : coneDisjoint cone
      (changedSpecIdsByDigest env (applySpecMixinLayer env m) m.allModifiedIds) = true) :
    let env' := applySpecMixinLayer env m
    let changes := changedSpecIdsByDigest env env' m.allModifiedIds
    o ∈ reopenAffectedObligations changes tele ∧ ProgOutlineValid env' o body := by
  obtain ⟨preserved, stays⟩ := reopenAffectedObligations_incremental_sound env
    (applySpecMixinLayer env m) _ tele valid (changedSpecIdsByDigest_agree env m)
  have kept := stays o mem budget frame cone ok disjoint
  exact ⟨kept, (preserved o kept budget frame cone ok).2.program impl⟩

/-! ## Closed programs and negative checks -/

@[expose] def renewSlot : SurfTerm :=
  .letPhi "ticket" (.coCut .word64 .word64) (.parkCut 7 1 0 .word64 (.litWord64 40))
    (.letNeed "handle" .linExact .pub (.coCut .word64 .word64) (.var "ticket")
      (.fillCut (.var "handle") (.litWord64 2) "a" "b" .lin .lin
        (.parkCut 7 2 0 .word64 (.add64 (.var "a") (.var "b")))))

@[expose] def storeThenRead (rights : UInt8) (value : UInt64) : SurfTerm :=
  .capStore 7 7 (.litCap 3 7 rights) (.litAddr 24) (.litWord64 value) 8
    (.capLoad 7 7 (.litCap 3 7 1) (.litAddr 24) 8 "loaded" .lin (.ret (.var "loaded")))

@[expose] def renewal : RefineOutline :=
  { nodeId := 1, name := "Renew", program := some renewSlot
    owns := .ownsSoonSlot [3] 7 1, requires := .emp, ensures := .ownsSoonSlot [3] 7 2
    targetSpecIds := [], status := .openHole "renew" (.ownsSoonSlot [3] 7 2) }

@[expose] def cellUpdate : RefineOutline :=
  { nodeId := 2, name := "Update", program := some (storeThenRead 3 42)
    owns := .ownsBankAnchor 7 [3] 40, requires := .emp
    ensures := .sep (.ownsBankAnchor 7 [3] 42) (.pureRel (.eqExpr (.var 0) (.const 42)))
    targetSpecIds := [], status := .openHole "store" (.ownsBankAnchor 7 [3] 42) }

theorem heapSim_witness : HeapSim .hole .hole .hole .hole :=
  ⟨fun _ => rfl, fun _ _ => rfl, rfl⟩

set_option maxRecDepth 4096 in
/-- Removing the store implementation retains the checked
renewal, including its exact frame and transitive read log. -/
theorem renewal_survives_store_edit :
    let checked := dischargeOutline SpecEnv.empty 64 renewal
    let store := dischargeOutline SpecEnv.empty 64 cellUpdate
    let patched := patchProgramById 2 none [checked, store]
    TelescopeDischargedValid SpecEnv.empty [checked, store] ∧
    ValidProofTelescope SpecEnv.empty patched ∧
    checked ∈ patched ∧
    (∃ f, checked.status = .discharged 64 f [] ∧
      OutlineCertificate SpecEnv.empty checked 64 f [] ∧ OutlineEntailsIn SpecEnv.empty checked) := by
  intro checked store patched
  have initial := validProofTelescope_cons (dischargeOutline_valid SpecEnv.empty 64 renewal)
    (dischargeOutline_valid SpecEnv.empty 64 cellUpdate)
  have valid := patchProgramById_valid SpecEnv.empty 2 none [checked, store] initial
  have kept : checked ∈ patched :=
    patchProgramById_retains 2 none _ checked (.head _) (.inl (by change (1 : Nat) ≠ 2; decide))
  have ok : ∃ f, checked.status = .discharged 64 f [] := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ := ok
  exact ⟨initial, valid, kept, f, hf, valid checked kept 64 f [] hf⟩

set_option maxRecDepth 4096 in
theorem fill_park_renews_generation :
    (∃ v, LiSat v (renewal.owns.sep renewal.requires)) ∧
    ProgHoare renewSlot (renewal.owns.sep renewal.requires) (.ownsSoonSlot [3] 7 2) := by
  obtain ⟨f, hf, _⟩ := renewal_survives_store_edit.2.2.2
  obtain ⟨pre, goal, hg, run⟩ :=
    dischargeProgOutline_sound SpecEnv.empty 64 renewal renewSlot f [] rfl hf
  change some (LiAssertion.ownsSoonSlot [3] 7 2) = some goal at hg
  cases hg
  exact ⟨pre, run⟩

set_option maxRecDepth 4096 in
theorem store_40_to_42 :
    (∃ v, LiSat v (cellUpdate.owns.sep cellUpdate.requires)) ∧
    ProgOutlineValid SpecEnv.empty cellUpdate (storeThenRead 3 42) := by
  have ok : ∃ f, (dischargeOutline SpecEnv.empty 64 cellUpdate).status =
      .discharged 64 f [] := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ := ok
  obtain ⟨pre, goal, hg, run⟩ :=
    dischargeProgOutline_sound SpecEnv.empty 64 cellUpdate _ f [] rfl hf
  exact ⟨pre, rfl, 64, goal, hg, run⟩

/- At a real core boundary this same source gives the same updated cell,
return value and meter for every initial register file and backing memory. -/
set_option maxRecDepth 4096 in
theorem store_core_agreement (st : MachineState) :
    let s := {st with meter := 2}
    let v := mkBankPathView 7 [3] (.exclLeaf (.anchoredCell (u64ToBytes8 40)))
    let prog := storeThenRead 3 42
    match execChecked cellUpdate.owns prog s v, evalPublicSurfWord? [] prog .nil s with
    | some (out, a, heap), some (.ok w b, _) =>
      out.result = .word (UInt64.ofBitVec w) ∧ w = 42#64 ∧
      a.mem = b.mem ∧ a.meter = b.meter ∧ a.mem 7 24#64 = 42#64 ∧
      guardedExclAt [3] heap = some (.anchoredCell (u64ToBytes8 42))
    | _, _ => False :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 4096 in
theorem bad_programs_rejected :
    let cell := cellUpdate.owns
    let expected := cellUpdate.ensures
    let good := storeThenRead 3 42
    let bad := storeThenRead 3 41
    let accepted := fun program => (wpProgLi 64 program cell expected).isSome
    accepted (.ifMux (.litBool true) good good) = true ∧
    accepted (.ifMux (.litBool true) good bad) = false ∧
    accepted (storeThenRead 1 42) = false ∧
    wpProgLi 64 good (.ownsBankAnchor 8 [3] 40) expected = none ∧
    wpProgLi 64 renewSlot (.ownsSoonSlot [3] 7 0) renewal.ensures = none ∧
    wpProgLi 64 (.ret .litUnit) renewal.owns renewal.ensures = none ∧
    wpProgLi 1 good cell expected = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/- The frame holds the next generation at another path. A geometric split
exists but committing this particular renewal would alias a global identity. -/
set_option maxRecDepth 4096 in
theorem renewal_alias_rejected :
    let whole := UmemView.capNode 0 0 0 fun i =>
      if i = 3 then .exclLeaf (.soonSlot 7 1)
      else if i = 4 then .exclLeaf (.soonSlot 7 2) else .hole
    uniqueResourceIds whole = true ∧
    (execChecked renewal.owns renewSlot ProgTrace.replayExampleMachine whole).isSome = true ∧
    execUnique renewal.owns renewSlot ProgTrace.replayExampleMachine whole = none :=
  ⟨rfl, rfl, rfl⟩

/-- A read-modify-write program over an arbitrary increment. -/
@[expose] def loadAdd (increment : UInt64) : SurfTerm :=
  .capLoad 1 1 (.litCap 3 1 1) (.litAddr 24) 8 "w" .lin
    (.capStore 1 1 (.litCap 3 1 3) (.litAddr 24) (.add64 (.var "w") (.litWord64 increment))
      8 (.ret .litUnit))

/- Name the type-indexed result of elaboration to expose the two capability
checks to rewriting without normalizing the elaborator in every proof. -/
private def loadAddTerm (inc : UInt64) : Term stdAlgSig [] [] 0 0 .unit .pub :=
  .specCapCheck 1 1 .nil (.litCap ⟨3,1,1,0,0⟩ .nil)
    (.memLoad 1 .b8 .lin (by decide) .nil (.litAddr 24 .nil)
      (.specCapCheck 1 3 (.cons (g := .lin) (g₁ := .zero) (g₂ := .lin) (by decide) rfl .nil)
        (.litCap ⟨3,1,3,0,0⟩ (.cons rfl .nil))
        (.memStore 1 .b8
          (.cons (g := .lin) (g₁ := .zero) (g₂ := .lin) (by decide) rfl .nil)
          (.cons (g := .lin) (g₁ := .lin) (g₂ := .zero) (by decide) rfl .nil)
          (.litAddr 24 (.cons rfl .nil))
          (.bvBin .add (.cons (g := .lin) (g₁ := .lin) (g₂ := .zero) (by decide) rfl .nil)
            (.weakenSec (s₁ := .pub) rfl (.deltaVar (.here rfl rfl .nil)))
            (.weakenSec (s₁ := .pub) rfl (.litWord inc.toBitVec (.cons rfl .nil))))
          (.ret (Nat.le_refl _) (.litUnit (.cons rfl .nil))))))

set_option maxRecDepth 4096 in
private theorem loadAdd_elab (inc : UInt64) :
    elabSurfTerm [] (loadAdd inc) = .ok ⟨.unit, .pub, 0, 0, Nat.le_refl _, loadAddTerm inc⟩ := rfl

private theorem loadAddTerm_run (st : MachineState) (inc : UInt64) (fuel : Nat) :
    let start := {st with meter := fuel + 2, mem := fun sp a =>
      if sp == 1 && a == 24#64 then 40#64 else st.mem sp a}
    (evalSem .nil .nil start (loadAddTerm inc)).1 =
      .ok () {start with meter := fuel, mem := fun sp a =>
        if sp == 1 && a == 24#64 then 40#64 + inc.toBitVec else start.mem sp a} := by
  simp only [loadAddTerm, evalSem, evalExpr, show u8And 1 1 = 1 from rfl,
    show u8And 3 3 = 3 from rfl, beq_self_eq_true]
  rfl

/- Compare all machine effects and the source load for any register file,
increment, excess meter and backing memory outside the owned address. -/
set_option maxRecDepth 4096 in
theorem loadAdd_core_agreement (st : MachineState) (increment : UInt64) (fuel : Nat) :
    let start := {st with meter := fuel + 2, mem := fun sp a =>
      if sp == 1 && a == 24#64 then 40#64 else st.mem sp a}
    let v := mkBankPathView 1 [3] (.exclLeaf (.anchoredCell (u64ToBytes8 40)))
    let body := loadAdd increment
    let expected := {start with meter := fuel, mem := fun sp a =>
      if sp == 1 && a == 24#64 then 40#64 + increment.toBitVec else start.mem sp a}
    (∃ out heap, execChecked (.ownsBankAnchor 1 [3] 40) body start v =
      some (out, expected, heap) ∧ out.trace.loads = #[40]) ∧
    (∃ term, elabSurfTerm [] body = .ok term ∧
      ∃ val, (evalSem .nil .nil start term.term).1 = .ok val expected) := by
  intro start v body expected
  refine ⟨?_, _, loadAdd_elab increment, (), loadAddTerm_run st increment fuel⟩
  have raw : ∃ out heap, execProg (.ownsBankAnchor 1 [3] 40) body start v =
      some (out, expected, heap) ∧ out.trace.loads = #[40] ∧
      out.trace.accesses.size ≤ start.meter ∧ ProgTrace.ReadsAgree start out.trace.accesses.toList :=
    ⟨_, _, rfl, rfl, Nat.le_add_left 2 fuel,
      ⟨by change accessAllowed 1 24 false = true; decide, rfl⟩,
      ⟨by change accessAllowed 1 24 true = true; decide, rfl⟩, trivial⟩
  obtain ⟨out, heap, run, loads, ok⟩ := raw
  exact ⟨out, heap, (execChecked_iff_of_execProg run).mpr ok, loads⟩

end Aurora.Lithium.ObligationCone
