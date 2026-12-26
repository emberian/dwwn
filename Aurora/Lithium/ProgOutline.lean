module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.ConeSoundness
public import Aurora.Lithium.ProgDigest

/-!
# Program obligations and incremental reuse

Program and static obligations inhabit the same telescope. The program theorem
uses the exact source term and the same transitive contract lookup as discharge.
An implementation edit clears its own evidence, whereas a specification edit
uses the recorded read log and preserves disjoint certificates.
-/
public section
namespace Aurora.Lithium.ObligationCone
open Aurora.Core Aurora.Core.Umem Aurora.Core.Syntax Aurora.Core.Spatial Aurora.Surface.Core Sym

/-- The result exposed to the author of a specific implementation. -/
@[expose] def ProgOutlineValid (env : SpecEnv) (o : RefineOutline) (body : SurfTerm) : Prop :=
  o.program = some body ∧ ∃ budget goal,
    resolveTargetGoal env (o.coneFuel budget) o.targetSpecIds o.ensures = some goal ∧
    ProgHoare budget body (o.owns.sep o.requires) goal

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
    PreInhabited (some body) (o.owns.sep o.requires) ∧
    ∃ goal, resolveTargetGoal env (o.coneFuel budget) o.targetSpecIds o.ensures = some goal ∧
      ProgHoare budget body (o.owns.sep o.requires) goal := by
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
    goal, resolved, checkProg_sound budget (some body) _ _ _ _ wp⟩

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

/-- Park `40` in slot 7, resume it with `2`, park the sum in `slot` at `gen`. -/
@[expose] def resumeThenPark (slot gen : Nat) : SurfTerm :=
  .letPhi "ticket" (.coCut .word64 .word64) (.parkCut 7 1 0 .word64 (.litWord64 40))
    (.letNeed "handle" .linExact .pub (.coCut .word64 .word64) (.var "ticket")
      (.fillCut (.var "handle") (.litWord64 2) "a" "b" .lin .lin
        (.parkCut slot gen 0 .word64 (.add64 (.var "a") (.var "b")))))

@[expose] def storeThenRead (rights : UInt8) (value : UInt64) : SurfTerm :=
  .capStore 7 7 (.litCap 3 7 rights) (.litAddr 24) (.litWord64 value) 8
    (.capLoad 7 7 (.litCap 3 7 1) (.litAddr 24) 8 "loaded" .lin (.ret (.var "loaded")))

@[expose] def handoff : RefineOutline :=
  { nodeId := 1, name := "Handoff", program := some (resumeThenPark 8 1)
    owns := .sep (.ownsSoonSlot [0, 7] 7 1) (.ownsSoonSlot (slotPath 8) 8 1), requires := .emp
    ensures := .sep (.ownsLease [0, 7] 7 1) (.ownsParked (slotPath 8) 8 1)
    targetSpecIds := [], status := .openHole "handoff" .emp }

@[expose] def cellUpdate : RefineOutline :=
  { nodeId := 2, name := "Update", program := some (storeThenRead 3 42)
    owns := .ownsBankAnchor 7 [3] 40, requires := .emp
    ensures := .sep (.ownsBankAnchor 7 [3] 42) (.pureRel (.eqExpr (.var 0) (.const 42)))
    targetSpecIds := [], status := .openHole "store" (.ownsBankAnchor 7 [3] 42) }

set_option maxRecDepth 16384 in
theorem handoff_checked :
    checkBody 64 (resumeThenPark 8 1) (handoff.owns.sep handoff.requires) handoff.ensures =
      some [] := by decide +kernel

set_option maxRecDepth 16384 in
theorem cellUpdate_checked :
    checkBody 64 (storeThenRead 3 42) (cellUpdate.owns.sep cellUpdate.requires)
      cellUpdate.ensures = some [] := by decide +kernel

set_option maxRecDepth 16384 in
/-- Removing the store implementation retains the checked handoff, including
its transitive read log. -/
theorem handoff_survives_store_edit :
    let checked := dischargeOutline SpecEnv.empty 64 handoff
    let store := dischargeOutline SpecEnv.empty 64 cellUpdate
    let patched := patchProgramById 2 none [checked, store]
    TelescopeDischargedValid SpecEnv.empty [checked, store] ∧
    ValidProofTelescope SpecEnv.empty patched ∧
    checked ∈ patched ∧
    (∃ f, checked.status = .discharged 64 f [] ∧
      OutlineCertificate SpecEnv.empty checked 64 f [] ∧ OutlineEntailsIn SpecEnv.empty checked) := by
  intro checked store patched
  have initial := validProofTelescope_cons (dischargeOutline_valid SpecEnv.empty 64 handoff)
    (dischargeOutline_valid SpecEnv.empty 64 cellUpdate)
  have valid := patchProgramById_valid SpecEnv.empty 2 none [checked, store] initial
  obtain ⟨f, hf⟩ : ∃ f, checked.status = .discharged 64 f [] :=
    ObligationStatus.discharged_of_certified (by decide +kernel)
  have id : checked.nodeId ≠ 2 := by
    show (dischargeOutline SpecEnv.empty 64 handoff).nodeId ≠ 2
    unfold dischargeOutline
    split
    split
    · exact (by decide : (1 : Nat) ≠ 2)
    · split <;> exact (by decide : (1 : Nat) ≠ 2)
  have kept : checked ∈ patched := patchProgramById_retains 2 none _ checked (.head _) (.inl id)
  exact ⟨initial, valid, kept, f, hf, valid checked kept 64 f [] hf⟩

/-- Resuming slot 7 leaves its lease taken, and the sum waits in slot 8. -/
theorem fill_then_park :
    PreInhabited (some (resumeThenPark 8 1)) (handoff.owns.sep handoff.requires) ∧
    ProgHoare 64 (resumeThenPark 8 1) (handoff.owns.sep handoff.requires) handoff.ensures :=
  checkBody_sound handoff_checked

@[expose] def storeSpec : Spec (phiCtxOf []) where
  nvars := 1
  params := .nil
  pre := [⟨7, .lit 24, .var 0⟩]
  post := [⟨7, .lit 24, .lit 42⟩]
  ret := ⟨.word 64, .word (.lit 42)⟩
  meter := 2

set_option maxRecDepth 16384 in
theorem store_checked : lithiumCheck [] storeSpec (storeThenRead 3 42) = some [] := by
  decide +kernel

/-- For every machine and every word at address 24 of bank 7, the program
returns 42, leaves 42 there and does not touch the frame. -/
theorem store_run (s : MachineState) (old : BitVec 64) (own frame total : UmemView)
    (cell : CellsSat [⟨7, 24, old⟩] own) (meter : 2 ≤ s.meter)
    (split : viewOp own frame = some total) (real : concreteUmemHeapModel.realizes s total) :
    ∃ s', runProg [] (storeThenRead 3 42) (.word 64) .nil s = some (.ok (42 : BitVec 64) s') ∧
      s'.mem 7 24 = 42 ∧ concreteUmemHeapModel.intact frame s s' := by
  obtain ⟨s', own', total', run, split', real', intact, _, cells⟩ :=
    lithium_run [] storeSpec (storeThenRead 3 42) (.word 64) (.word (.lit 42)) [] store_checked
      allHold_nil rfl (by decide) (fun _ => old) [] s own frame total cell
      (fun _ h => nomatch h) meter split real
  exact ⟨s', run, cells.mem_eq split' real' (c := ⟨7, 24, 42⟩) (List.mem_cons_self ..), intact⟩

/-- The evaluator never advances a slot's generation. A body that parks slot 7,
resumes it and parks generation 2 in it ends on a machine whose slot 7 is still
at generation 1, so it cannot leave the free slot of generation 2 behind. That
step belongs to the kernel, when it takes the lease back. -/
theorem renewal_needs_the_kernel (s : MachineState) (own frame total : UmemView)
    (slot : Owns [.slot ⟨7, 1, .free⟩] own) (split : viewOp own frame = some total)
    (real : concreteUmemHeapModel.realizes s total) :
    ∃ e, elabSurfTerm [] (resumeThenPark 7 2) = .ok e ∧
      ∃ v, (evalSem .nil .nil s e.term).1 = .ok v s ∧
        ∀ own' total', viewOp own' frame = some total' →
          concreteUmemHeapModel.realizes s total' → ¬Owns [.slot ⟨7, 2, .free⟩] own' := by
  refine ⟨_, rfl, _, rfl, fun own' total' split' real' slot' => ?_⟩
  have gen {o t : UmemView} {g : Nat} (h : Owns [.slot ⟨7, g, .free⟩] o)
      (op : viewOp o frame = some t) (r : concreteUmemHeapModel.realizes s t) :
      (s.regs 14).toNat = g := by
    have f := (exclusive_focus op (h.owned (List.mem_cons_self ..)).2).2
    have m := r (slotPath 7)
    rw [show focus (slotPath 7) t = .exclLeaf (.soonSlot 7 g) from f] at m
    generalize slotPath 7 = p at m
    cases m with
    | soon _ _ gen _ => exact gen
  exact absurd ((gen slot split real).symm.trans (gen slot' split' real')) (by decide)

set_option maxRecDepth 16384 in
theorem bad_programs_rejected :
    let cell := cellUpdate.owns
    let expected := cellUpdate.ensures
    let good := storeThenRead 3 42
    let accepted := fun budget program pre post => checkBody budget program pre post = some []
    accepted 64 (.ifMux (.litBool true) good good) cell expected ∧
    -- both arms are checked, even when one is dead
    ¬accepted 64 (.ifMux (.litBool true) good (storeThenRead 3 41)) cell expected ∧
    -- a capability without the write right
    ¬accepted 64 (storeThenRead 1 42) cell expected ∧
    -- the wrong bank, and too little meter for two accesses
    ¬accepted 64 good (.ownsBankAnchor 8 [3] 40) expected ∧
    ¬accepted 1 good cell expected ∧
    -- an address inside an owned word, and a hidden region
    ¬accepted 64 (.capLoad 7 7 (.litCap 3 7 1) (.litAddr 25) 1 "x" .lin (.ret .litUnit)) cell cell ∧
    ¬accepted 64 (.capLoad (2^63) (2^63) (.litCap 3 (2^63) 1) (.litAddr 24) 8 "x" .lin
      (.ret .litUnit)) (.ownsBankAnchor (2^63) [3] 40) (.ownsBankAnchor (2^63) [3] 40) ∧
    -- a slot of another generation, a slot that is dropped, one slot used twice
    ¬accepted 64 (resumeThenPark 8 1)
      (.sep (.ownsSoonSlot [0, 7] 7 0) (.ownsSoonSlot (slotPath 8) 8 1)) handoff.ensures ∧
    ¬accepted 64 (.ret .litUnit) (.ownsSoonSlot [0, 7] 7 1) .emp ∧
    ¬accepted 64 (.ret .litUnit) (.sep (.ownsSoonSlot [0, 7] 7 1) (.ownsSoonSlot [0, 7] 7 2))
      (.sep (.ownsSoonSlot [0, 7] 7 1) (.ownsSoonSlot [0, 7] 7 2)) ∧
    ¬accepted 64 (resumeThenPark 7 2) (.ownsSoonSlot [0, 7] 7 1) (.ownsSoonSlot [0, 7] 7 2) := by
  decide +kernel

/-! ## A read-modify-write for every increment -/

@[expose] def loadAdd : SurfTerm :=
  .capLoad 1 1 (.litCap 3 1 1) (.litAddr 24) 8 "w" .lin
    (.capStore 1 1 (.litCap 3 1 3) (.litAddr 24) (.add64 (.var "w") (.var "increment"))
      8 (.ret .litUnit))

@[expose] def incrementScope : PhiScope := [("increment", .word64, .pub)]

@[expose] def loadAddSpec : Spec (phiCtxOf incrementScope) where
  nvars := 2
  params := .cons (.word (.var 0)) .nil
  pre := [⟨1, .lit 24, .var 1⟩]
  post := [⟨1, .lit 24, .bin .add (.var 1) (.var 0)⟩]
  ret := ⟨.unit, .unit⟩
  meter := 2

set_option maxRecDepth 16384 in
theorem loadAdd_checked : lithiumCheck incrementScope loadAddSpec loadAdd = some [] := by
  decide +kernel

/-- For any register file, increment, old word and memory outside the cell. -/
theorem loadAdd_run (s : MachineState) (increment old : BitVec 64) (own frame total : UmemView)
    (cell : CellsSat [⟨1, 24, old⟩] own) (meter : 2 ≤ s.meter)
    (split : viewOp own frame = some total) (real : concreteUmemHeapModel.realizes s total) :
    ∃ s', runProg incrementScope loadAdd .unit
        (.cons (ty := .word 64) (sec := .pub) increment .nil) s = some (.ok () s') ∧
      s'.mem 1 24 = old + increment ∧ concreteUmemHeapModel.intact frame s s' := by
  obtain ⟨s', own', total', run, split', real', intact, _, cells⟩ :=
    lithium_run incrementScope loadAddSpec loadAdd .unit .unit [] loadAdd_checked allHold_nil rfl
      (by decide) (fun | 0 => increment | _ => old) [] s own frame total cell
      (fun _ h => nomatch h) meter split real
  exact ⟨s', run, cells.mem_eq split' real' (c := ⟨1, 24, old + increment⟩)
    (List.mem_cons_self ..), intact⟩

end Aurora.Lithium.ObligationCone
