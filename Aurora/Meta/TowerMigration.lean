module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Meta.TowerHandlers
public import Aurora.Meta.LinearFrame
public import Aurora.OS.Kernel.SoonSlot

/-!
# Changing the membrane of a live, one-shot schedule

A successful prefix yields the current journal together with its exact lease.
The ticket demands the original capability. The replacement body receives
the current machine PC and the captured journal, and seals the final pair.
Only the suffix is specialized again.

This is a software slot. The scheduler charges the new continuation's full
allowance and replenishes its meter. Its generation advances once, including
when the new policy rejects the first operation in the suffix.
-/

public section
namespace Aurora.Meta.TowerCollapse

open Aurora.Core Aurora.Core.Syntax Aurora.Core.Umem Aurora.OS Aurora.Meta.HigherOrderNbe
open MachineTableStepInterp HandlerLayer
open Aurora.Meta.ContextualDeLaM (PhiRen frameTerm eval_frameTerm walk copy copy_sound walk_sound)

set_option autoImplicit false
set_option backward.match.sparseCases false

namespace Migration

abbrev Pair : SortTy := .prod W W
abbrev Ticket : SortTy := .coCut Pair .cap
abbrev Guest := Term stdAlgSig turtlePhiCtx L 0 0 Pair .pub
abbrev Host : Ctx := [(.cap, .pub), (W, .pub)]
abbrev Dispatch := Under Ticket Host
abbrev Continuation := Term stdAlgSig Dispatch [] 0 0 Pair .pub
abbrev Slot := SoonSlotCell stdAlgSig Host 0 0 Pair Ticket
abbrev Suspended := DelimitedResumption stdAlgSig Host 0 0 Pair Ticket

@[expose] def hostEnv (c : CapVal) (pc : Word) : PhiEnv Host := .cons c (.cons pc .nil)

/-- The capability is an input to the resumed program only after the
negative demand has matched it. -/
@[expose] def ticket (idx gen : Nat) (c : CapVal) (lease j : Word) : Ticket.denote :=
  { slotIdx := idx, gen, payload := (lease, j), demandTag := c.bankId,
    expectedPlug := some c, demandWords := none }

/-- No seal at the suspension boundary. Prefix effects survive even if
a later dispatch fails. -/
@[expose] def yieldAfter (idx gen : Nat) (c : CapVal) (layers : List HandlerLayer)
    (before : AddrProgram) : Term stdAlgSig turtlePhiCtx L 0 0 Ticket .pub :=
  .letPhi (splitZeroLinToken stdAlgSig 0)
    (addrProgram (fuse layers base) top (.there top) (.there (.there top)) before)
    (.parkCut idx gen c.bankId .cap (some c) none (Nat.le_refl 0)
      (.pair (splitLinZeroToken stdAlgSig 0) (.deltaVar (linTokenDeltaVar stdAlgSig 0)) (get top)))

private theorem append_nil (o : StepObs) : StepObs.append o StepObs.empty = o := by
  cases o
  simp only [StepObs.append, StepObs.empty, Prelude.StepObs.append, Prelude.StepObs.empty,
    List.append_nil, Nat.add_zero, Bool.or_false]

private theorem nil_append (o : StepObs) : StepObs.append StepObs.empty o = o := by
  cases o
  simp only [StepObs.append, StepObs.empty, Prelude.StepObs.append, Prelude.StepObs.empty,
    List.nil_append, Nat.zero_add, Bool.false_or]

theorem yieldAfter_sound (idx gen : Nat) (p : CapPolicy) (c : CapVal) (layers : List HandlerLayer)
    (e : EffectEq (fuse layers base) (handlers p)) (before : AddrProgram)
    (lease j : Word) (st : MachineState) :
    evalSem (inputs c st.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease) st
        (yieldAfter idx gen c layers before) =
      seq (addrProgramRef p c before j st) (fun w => ok (ticket idx gen c lease w)) := by
  let x := addrProgram (fuse layers base) (Φ := turtlePhiCtx) top
    (.there top) (.there (.there top)) before
  have hx : run (inputs c st.pc j) st x = addrProgramRef p c before j st := by
    unfold x
    rw [e.addr_congr _ _ _ _ _ _, run_addrProgram]
    change scheduled p c before (true, st.pc, j) st = _
    rw [scheduled_eq, ite_eq_left rfl]
  rw [yieldAfter, evalSem, show splitDeltaEnv (splitZeroLinToken stdAlgSig 0)
    (mkLinTokenDeltaEnv stdAlgSig 0 lease) = (erased, mkLinTokenDeltaEnv stdAlgSig 0 lease) from rfl]
  dsimp only
  unfold run x at hx
  rw [hx]
  cases addrProgramRef p c before j st with
  | mk out obs => cases out <;> rfl

abbrev D (v j c : FIPGrade) : LinCtx stdAlgSig :=
  [⟨W,v,.pub⟩, ⟨W,j,.pub⟩, ⟨Pair,.zero,.pub⟩, ⟨.cap,c,.pub⟩]

abbrev Padding : LinCtx stdAlgSig := [⟨W,.zero,.pub⟩, ⟨Pair,.zero,.pub⟩, ⟨.cap,.zero,.pub⟩]

abbrev After := Under .cap (Under W (Under W Dispatch))

@[expose] def dropHost : PhiRen turtlePhiCtx After :=
  let ρ : PhiRen (Sig := stdAlgSig) [] Dispatch :=
    { var := fun v => nomatch v
      pull := fun _ => .nil
      lookup := by intro a s v; cases v }
  ρ.lift.lift.lift

/-- The exact pair splits into the lease and journal. The only live Δ slot
at entry to the new suffix is the lease. The suffix cannot access the
persistent ticket or any of the temporary slots. -/
@[expose] def restore (t : Guest) :
    Term stdAlgSig Dispatch [⟨Pair,.linExact,.pub⟩, ⟨.cap,.linExact,.pub⟩] 0 0 Pair .pub :=
  .letPair (a₁ := W) (a₂ := W) (secP := .pub)
    (Δ₁ := [⟨Pair,.linExact,.pub⟩, ⟨.cap,.zero,.pub⟩])
    (Δ₂ := [⟨Pair,.zero,.pub⟩, ⟨.cap,.linExact,.pub⟩])
    .linExact .linExact (by decide) (by decide)
    (.cons (by decide) rfl (.cons (by decide) rfl .nil))
    (.deltaVar (.here (by decide) rfl (.cons rfl .nil)))
    (.letPhi (a := W) (Δ₁ := D .zero .linExact .zero) (Δ₂ := D .linExact .zero .linExact)
      (.cons (by decide) rfl (.cons (by decide) rfl (.cons (by decide) rfl (.cons (by decide) rfl .nil))))
      (.ret (Nat.le_refl 0) (.deltaVar (.there rfl (.here (by decide) rfl (.cons rfl (.cons rfl .nil))))))
      (.letPhi (a := W) (Δ₁ := D .zero .zero .zero) (Δ₂ := D .linExact .zero .linExact)
        (.cons (by decide) rfl (.cons (by decide) rfl (.cons (by decide) rfl (.cons (by decide) rfl .nil))))
        (.ret (Nat.le_refl 0) (.phiVar (.there (.there (.there top))) (unusedOfZeroized (D .zero .zero .zero))))
        (.letPhi (a := .cap) (Δ₁ := D .zero .zero .linExact) (Δ₂ := D .linExact .zero .zero)
          (.cons (by decide) rfl (.cons (by decide) rfl (.cons (by decide) rfl (.cons (by decide) rfl .nil))))
          (.ret (Nat.le_refl 0) (.deltaVar (.there rfl (.there rfl (.there rfl (.here (by decide) rfl .nil))))))
          (frameTerm Padding (walk copy dropHost t)))))

@[expose] def fill (t : Guest) : Continuation :=
  .fillCut (posA := Pair) (negB := .cap) .linExact .linExact (by decide) (by decide)
    .nil .nil (.phiVar top .nil) (.phiVar (.there top) .nil) (restore t)

private theorem run_restore (t : Guest) (tk : Ticket.denote) (c : CapVal)
    (lease j : Word) (st : MachineState) :
    evalSem (.cons tk (hostEnv c st.pc)) (.cons (e := ⟨Pair,.linExact,.pub⟩) (lease,j)
      (.cons (e := ⟨.cap,.linExact,.pub⟩) c .nil)) st (restore t) =
      evalSem (inputs c st.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease) st t := by
  let φ : PhiEnv After := .cons c (.cons st.pc (.cons j (.cons tk (hostEnv c st.pc))))
  let δ : DeltaEnv (L ++ zeroizeCtx Padding) := .cons lease (.cons () (.cons () (.cons () .nil)))
  let z := evalSem φ δ st (frameTerm Padding (walk copy dropHost t))
  change (z.1, StepObs.append StepObs.empty
    (StepObs.append StepObs.empty (StepObs.append StepObs.empty z.2))) = _
  rw [nil_append, nil_append, nil_append]
  change z = _
  unfold z
  rw [eval_frameTerm, walk_sound copy_sound]
  rfl

theorem fill_sound (idx gen : Nat) (t : Guest) (c : CapVal) (lease j : Word) (st : MachineState) :
    evalSem (.cons (ticket idx gen c lease j) (hostEnv c st.pc)) .nil st (fill t) =
      evalSem (inputs c st.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease) st t := by
  have hit : PendingCutVal.satisfiesDemand (posA := Pair) (negB := .cap)
      (ticket idx gen c lease j) c = true := by
    simp only [PendingCutVal.satisfiesDemand, ticket, decide_true, Bool.true_and]
  rw [fill, evalSem]
  change (if PendingCutVal.satisfiesDemand (posA := Pair) (negB := .cap)
       (ticket idx gen c lease j) c then _ else _) = _
  rw [ite_eq_left hit]
  exact run_restore _ _ _ _ _ _

theorem fill_rejects_wrong_cap (idx gen : Nat) (t : Guest) (c other : CapVal) (lease j : Word)
    (st : MachineState)
    (h : (Ty.cap (Sig := stdAlgSig)).encodeWords other ≠ (Ty.cap (Sig := stdAlgSig)).encodeWords c) :
    evalSem (.cons (ticket idx gen c lease j) (hostEnv other st.pc)) .nil st (fill t) =
      trap .cutDemandMismatch st := by
  have miss : PendingCutVal.satisfiesDemand (posA := Pair) (negB := .cap)
      (ticket idx gen c lease j) other = false := by
    simp only [PendingCutVal.satisfiesDemand, ticket, decide_eq_false h, Bool.true_and]
  rw [fill, evalSem]
  change (if PendingCutVal.satisfiesDemand (posA := Pair) (negB := .cap)
       (ticket idx gen c lease j) other then _ else _) = _
  rw [miss, ite_eq_right (by decide)]
  rfl

/-- A non-DMA reservation in the existing generational slot allocator. -/
structure Reservation where
  idx : Nat
  gen : Nat
  bank : Nat
  bankGen : Nat
  budget : Nat

namespace Reservation

variable (r : Reservation)

@[expose] def held : UmemView := .exclLeaf (.soonSlot r.idx r.gen)

@[expose] def idle (sc : SchedCtx) (last : Nat) : Slot :=
  { lease := ⟨false, .idle r.gen⟩, pending := none, schedule := sc, lastRun := last }

@[expose] def released (sc : SchedCtx) (now : Nat) : Slot :=
  { lease := ⟨false, .idle (r.gen + 1)⟩, pending := none, schedule := sc, lastRun := now }

@[expose] def save (t : Guest) (fallback : Word × Word) : Suspended :=
  { slotIdx := r.idx, gen := r.gen, ownerBank := r.bank, ownerGeneration := r.bankGen,
    continuationBudget := r.budget, hasDmaInFlight := false, pReleased := .hole,
    pHeld := r.held, resumeTerm := fill t, abortState := fallback }

/-- Allocate the slot holding the *old* continuation. The exclusive footprint
matches the index and generation recorded by the guest's parkCut. -/
@[expose] def park (banks : SpaceBankTable) (slot : Slot)
    (t : Guest) (fallback : Word × Word) : Option (Slot × Nat) :=
  if slot.lease.curGen == r.gen then
    parkSoonSlot banks slot r.idx r.bank r.bankGen r.budget false
      .hole r.held r.held rfl (fill t) fallback
  else none

/-- The patch only replaces the first-order code. A stale generation,
foreign ticket, pending drain or larger-than-reserved WCET cannot migrate. -/
@[expose] def replace (slot : Slot) (tk : Ticket.denote) (t : Guest) : Option Slot :=
  match slot.pending with
  | none => none
  | some saved =>
    if slotInFlightAt slot.lease tk.gen && !slot.deferred.isSome &&
        !saved.hasDmaInFlight && !slot.lease.needsDrainFence &&
        saved.slotIdx == tk.slotIdx && saved.gen == tk.gen &&
        decide ((dynamicCostProfile (fill t)).wcetSteps ≤ saved.continuationBudget) then
      some { slot with pending := some { saved with resumeTerm := fill t } }
    else none

@[expose] def Fits (t : Guest) : Prop :=
  (dynamicCostProfile (fill t)).wcetSteps ≤ r.budget

theorem park_ok (banks : SpaceBankTable) (sc : SchedCtx) (last : Nat)
    (t : Guest) (fallback : Word × Word)
    (live : isBankGenerationLive banks r.bank r.bankGen = true)
    (pos : (r.budget == 0) = false) (wf : SchedCtxWellFormed sc) (cost : r.Fits t) :
    r.park banks (r.idle sc last) t fallback = some ((r.save t fallback).liveSlot sc last, r.gen) := by
  have hw := Nat.not_lt.mpr cost
  simp [park, parkSoonSlot, idle, held, GenLeaseSlot.curGen, GenLeaseSlot.acquire, uniqueResourceIds, resourceIds,
    live, pos, wf, hw, save, DelimitedResumption.liveSlot]

theorem replace_ok (sc : SchedCtx) (last : Nat) (old new : Guest)
    (c : CapVal) (lease j : Word) (cost : r.Fits new) :
    replace ((r.save old (lease,j)).liveSlot sc last)
      (ticket r.idx r.gen c lease j) new =
      some ((r.save new (lease,j)).liveSlot sc last) := by
  unfold Fits at cost
  simp [replace, DelimitedResumption.liveSlot, slotInFlightAt, save, ticket, cost]

theorem resume_ok (banks : SpaceBankTable) (sc charged : SchedCtx) (last now : Nat)
    (new : Guest) (c : CapVal) (lease j : Word) (st : MachineState)
    (live : isBankGenerationLive banks r.bank r.bankGen = true)
    (pos : (r.budget == 0) = false) (wf : SchedCtxWellFormed sc) (cost : r.Fits new)
    (mono : last ≤ now) (charge : consumeWcet sc now r.budget = some charged) :
    resumeSoonSlot banks ((r.save new (lease,j)).liveSlot sc last) r.gen now
      (ticket r.idx r.gen c lease j) (hostEnv c st.pc) st =
      .finished (r.released charged now) r.held
        (evalSem (inputs c st.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease)
          { st with meter := r.budget } new) := by
  have hw := Nat.not_lt.mpr cost
  have filled := fill_sound r.idx r.gen new c lease j { st with meter := r.budget }
  rw [← filled]
  simp [resumeSoonSlot, slotInFlightAt, DelimitedResumption.liveSlot, save, live, pos, hw,
    wf, Nat.not_lt.mpr mono, charge, SoonSlotCell.finish, resumptionGrade, held, hasExcl,
    GenLeaseSlot.cancel, GenLeaseSlot.isReleased, released]

end Reservation

/-- Reserve for either version of the suffix. This bound is computed
before the first instruction runs and does not depend on the inputs. -/
@[expose] def provision (idx gen bank bankGen : Nat) (old new : Guest) : Reservation :=
  ⟨idx, gen, bank, bankGen, (max (dynamicCostProfile (fill old)).wcetSteps
    (dynamicCostProfile (fill new)).wcetSteps) + 1⟩

theorem provision_sufficient (idx gen bank bankGen : Nat) (old new : Guest) :
    let r := provision idx gen bank bankGen old new
    (r.budget == 0) = false ∧ r.Fits old ∧ r.Fits new :=
  ⟨rfl, Nat.le_succ_of_le (Nat.le_max_left _ _), Nat.le_succ_of_le (Nat.le_max_right _ _)⟩

/-- Two different membranes with optimization beneath the journal.
Both suffixes fit the same continuation budget. -/
theorem provision_upgrade_witness :
    let p : CapPolicy := ⟨7,1,2,16,31,0x90⟩
    let q := { p with lastByte := 23 }
    let rs : AddrProgram := [(1, .commit [] [(7, .const 24, .reg 0)] 0 (.jump (.const 2)))]
    let old := collapseHandlers p (policyStack p 1) rs
    let new := collapseHandlers q (policyStack q 1) rs
    let r := provision 0 1 0 3 old new
    CodeEq (specialize (base.readReg (Φ := turtlePhiCtx) 0)) (base.readReg 0) ∧
    EffectEq (fuse (policyStack p 1) base) (handlers p) ∧
    EffectEq (fuse (policyStack q 1) base) (handlers q) ∧
    (r.budget == 0) = false ∧ r.Fits old ∧ r.Fits new := by
  intro p q rs old new r
  exact ⟨specialize_sound _, policyStack_correct p 1, policyStack_correct q 1,
    provision_sufficient 0 1 0 3 old new⟩


/-- A dispatch is a separate operation from running the prefix. No input
to this function contains the prefix or the machine's entry state. -/
@[expose] def dispatch (banks : SpaceBankTable) (slot : Slot)
    (now : Nat) (new : Guest) (c : CapVal) (tk : Ticket.denote) (mid : MachineState) :
    Option (Slot × Result (Word × Word)) :=
  match Reservation.replace slot tk new with
  | none => none
  | some migrated =>
    match resumeSoonSlot banks migrated tk.gen now tk (hostEnv c mid.pc) mid with
    | .finished next _ answer => some (next, answer)
    | _ => none

theorem dispatch_sound (r : Reservation) (banks : SpaceBankTable) (sc charged : SchedCtx)
    (last now : Nat) (old new : Guest) (c : CapVal) (lease j : Word) (mid : MachineState)
    (live : isBankGenerationLive banks r.bank r.bankGen = true)
    (pos : (r.budget == 0) = false) (wf : SchedCtxWellFormed sc)
    (newFits : r.Fits new)
    (mono : last ≤ now) (charge : consumeWcet sc now r.budget = some charged) :
    dispatch banks ((r.save old (lease,j)).liveSlot sc last)
      now new c (ticket r.idx r.gen c lease j) mid =
      some (r.released charged now,
        evalSem (inputs c mid.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease)
          { mid with meter := r.budget } new) := by
  rw [dispatch, r.replace_ok sc last old new c lease j newFits]
  dsimp only
  erw [r.resume_ok banks sc charged last now new c lease j mid live pos wf newFits mono charge]
  rfl

/-- Thread the returned slot through a second attempt, including a different
patch, payload and time. Neither dispatch nor re-parking at the old generation
can replenish a spent continuation. -/
theorem dispatch_one_shot (r : Reservation) (banks : SpaceBankTable) (sc charged : SchedCtx)
    (last now : Nat) (old new : Guest) (c : CapVal) (lease j : Word) (mid : MachineState)
    (live : isBankGenerationLive banks r.bank r.bankGen = true)
    (pos : (r.budget == 0) = false) (wf : SchedCtxWellFormed sc)
    (newFits : r.Fits new)
    (mono : last ≤ now) (charge : consumeWcet sc now r.budget = some charged)
    (later : Nat) (patch : Guest) (tk : Ticket.denote) (st : MachineState) :
    match dispatch banks ((r.save old (lease,j)).liveSlot sc last)
        now new c (ticket r.idx r.gen c lease j) mid with
    | none => False
    | some (next, _) =>
      dispatch banks next later patch c tk st = none ∧
      r.park banks next patch (lease,j) = none ∧
      resumeSoonSlot banks next r.gen later tk (hostEnv c st.pc) st = .staleGeneration := by
  rw [dispatch_sound r banks sc charged last now old new c lease j mid
    live pos wf newFits mono charge]
  refine ⟨rfl, ?_, rfl⟩
  simp only [Reservation.park, Reservation.released, GenLeaseSlot.curGen, beq_iff_eq,
    Nat.succ_ne_self, ite_false]

/-- Failures of admission and failures of dispatch retain different slots.
The ticket, prefix state and its observation stream survive both. -/
inductive Progress where
  | finished (z : Slot × Result (Word × Word))
  | awaitingSlot (initial : Slot) (tk : Ticket.denote) (mid : MachineState) (obs : StepObs)
  | suspended (live : Slot) (tk : Ticket.denote) (mid : MachineState) (obs : StepObs)

/-- Dispatch may be retried with a later tick, without access to the prefix.
A refused patch leaves the previous continuation available, including its
abort state, budget and accounting information. -/
@[expose] def continueAt (banks : SpaceBankTable) (slot : Slot) (now : Nat)
    (new : Guest) (c : CapVal) (tk : Ticket.denote) (mid : MachineState) (obs : StepObs) :
    Progress :=
  match dispatch banks slot now new c tk mid with
  | none => .suspended slot tk mid obs
  | some z => .finished (z.1, z.2.1, StepObs.append obs z.2.2)

@[expose] def reserveAndContinue (r : Reservation) (banks : SpaceBankTable)
    (slot : Slot) (now : Nat) (old new : Guest) (c : CapVal)
    (tk : Ticket.denote) (mid : MachineState) (obs : StepObs) : Progress :=
  match r.park banks slot old tk.payload with
  | none => .awaitingSlot slot tk mid obs
  | some (live, _) => continueAt banks live now new c tk mid obs

theorem reservation_refused (r : Reservation) (banks : SpaceBankTable)
    (slot : Slot) (now : Nat) (old new : Guest) (c : CapVal)
    (tk : Ticket.denote) (mid : MachineState) (obs : StepObs)
    (denied : r.park banks slot old tk.payload = none) :
    reserveAndContinue r banks slot now old new c tk mid obs = .awaitingSlot slot tk mid obs := by
  rw [reserveAndContinue, denied]

/-- A failed server charge followed by an admitted one runs the suffix once.
The second dispatch uses only the data returned by the refused attempt. -/
theorem overdraw_then_resume (r : Reservation) (banks : SpaceBankTable) (sc charged : SchedCtx)
    (last now later : Nat) (old new : Guest) (c : CapVal) (lease j : Word)
    (mid : MachineState) (obs : StepObs)
    (live : isBankGenerationLive banks r.bank r.bankGen = true)
    (pos : (r.budget == 0) = false) (wf : SchedCtxWellFormed sc)
    (newFits : r.Fits new) (mono : last ≤ now) (next : now ≤ later)
    (empty : consumeWcet sc now r.budget = none)
    (charge : consumeWcet sc later r.budget = some charged) :
    match continueAt banks ((r.save old (lease,j)).liveSlot sc last)
        now new c (ticket r.idx r.gen c lease j) mid obs with
    | .suspended slot tk saved log =>
      let z := evalSem (inputs c mid.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease)
        { mid with meter := r.budget } new
      continueAt banks slot later new c tk saved log =
        .finished (r.released charged later, z.1, StepObs.append obs z.2)
    | _ => False := by
  have hold : dispatch banks ((r.save old (lease,j)).liveSlot sc last)
      now new c (ticket r.idx r.gen c lease j) mid = none := by
    rw [dispatch, r.replace_ok sc last old new c lease j newFits]
    dsimp only
    erw [resumeSoonSlot_rejects_overdraw banks (r.save new (lease,j)) sc last now
      live mono empty (ticket r.idx r.gen c lease j) (hostEnv c mid.pc) mid]
  rw [continueAt, hold]
  dsimp only
  rw [continueAt, dispatch_sound r banks sc charged last later old new c lease j mid
    live pos wf newFits (Nat.le_trans mono next) charge]

/-- Return the post-dispatch slot as well as the concatenated observations.
A prefix trap yields no ticket. Scheduler refusal is distinct from a guest trap. -/
@[expose] def runAcrossYield (r : Reservation) (banks : SpaceBankTable)
    (slot : Slot) (now : Nat) (p q : CapPolicy)
    (old new : List HandlerLayer) (before after : AddrProgram)
    (c : CapVal) (lease j : Word) (st : MachineState) : Progress :=
  match evalSem (inputs c st.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease) st
      (yieldAfter r.idx r.gen c old before) with
  | (.trapped reason failed, obs) => .finished (slot, (.trapped reason failed, obs))
  | (.ok tk mid, obs) =>
    reserveAndContinue r banks slot now (collapseHandlers p old after)
      (collapseHandlers q new after) c tk mid obs

/-- Independent operational specification. A continuing prefix transmits its
machine, journal and trace, while the server supplies the next allowance. -/
@[expose] def upgradedRef (r : Reservation) (sc charged : SchedCtx) (last now : Nat)
    (p q : CapPolicy) (before after : AddrProgram) (c : CapVal)
    (lease j : Word) (st : MachineState) : Slot × Result (Word × Word) :=
  match addrProgramRef p c before j st with
  | (.trapped reason failed, obs) => (r.idle sc last, (.trapped reason failed, obs))
  | (.ok w mid, obs) =>
    let z := seq (addrProgramRef q c after w { mid with meter := r.budget }) (sealRef q lease)
    (r.released charged now, z.1, StepObs.append obs z.2)

end Migration

open Migration

/-- Mid-execution replacement for arbitrary stacks, schedules and initial
machines. The prefix runs under p. The upgraded suffix runs under q even
when q denies an operation that p would have accepted. -/
theorem tower_yield_handler_upgrade_sound (r : Reservation)
    (banks : SpaceBankTable) (sc charged : SchedCtx) (last now : Nat)
    (p q : CapPolicy) (old new : List HandlerLayer) (before after : AddrProgram)
    (c : CapVal) (lease j : Word) (st : MachineState)
    (oldOk : EffectEq (fuse old base) (handlers p))
    (newOk : EffectEq (fuse new base) (handlers q))
    (live : isBankGenerationLive banks r.bank r.bankGen = true)
    (pos : (r.budget == 0) = false) (wf : SchedCtxWellFormed sc)
    (oldFits : r.Fits (collapseHandlers p old after))
    (newFits : r.Fits (collapseHandlers q new after))
    (mono : last ≤ now) (charge : consumeWcet sc now r.budget = some charged) :
    runAcrossYield r banks (r.idle sc last) now p q old new before after c lease j st =
      .finished (upgradedRef r sc charged last now p q before after c lease j st) := by
  rw [runAcrossYield, yieldAfter_sound _ _ p _ _ oldOk, upgradedRef]
  cases addrProgramRef p c before j st with
  | mk out obs =>
    cases out with
    | trapped => rfl
    | ok w mid =>
      dsimp only [seq, ok]
      erw [reserveAndContinue, r.park_ok banks sc last _ (lease,w) live pos wf oldFits]
      dsimp only
      rw [continueAt, dispatch_sound r banks sc charged last now _ _ c lease w mid live pos wf
        newFits mono charge]
      have run := tower_handler_collapse_sound q new newOk after c lease w
        { mid with meter := r.budget }
      rw [run, append_nil]
      rfl

end Aurora.Meta.TowerCollapse
end
