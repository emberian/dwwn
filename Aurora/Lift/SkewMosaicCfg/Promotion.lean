module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Evolution.SkewRatchet

/-!
Promotion at a region boundary. The cold escape continues at the same suspended
ISA state. Only a cursor and a slot cross the runtime interface. The abstract
continuation, proof of the strict drop and migration diagram are erased.
-/

@[expose] public section

set_option autoImplicit false

namespace Aurora.Lift.SkewMosaicCfg

open Aurora.Core Aurora.Core.Syntax Aurora.OS Aurora.OS.Evolution
open Aurora.Meta.SkewTower Aurora.Proof.SkewPresBridge

/-- The key consumed by the fast lookup. Its index refers to the candidate
array in the same code book. -/
structure HotTicket where
  entry : Nat
  slot : Nat
  deriving DecidableEq, Repr

namespace Promotion

/-- Materialize the next PC without executing another guest instruction. -/
def flushTerm : Term stdAlgSig [] [] 0 0 .addr .pub :=
  .readPc .linExact ⟨by decide, by decide⟩
    (.ret (Nat.le_refl 0) (.deltaVar (.here (by decide) rfl .nil)))

/-- Synthesize the fast dispatch witness from the flushed PC and candidate index. -/
def realizeTerm :
    Term stdAlgSig [(.addr, .pub), (.word 64, .pub)] [] 0 0 (.prod .addr (.word 64)) .pub :=
  .ret (Nat.le_refl 0) (.pair .nil
    (.phiVar (sec := .pub) (.here rfl) .nil)
    (.phiVar (sec := .pub) (.there (.here rfl)) .nil))

def preparationCost : Nat :=
  (dynamicCostProfile flushTerm).wcetSteps + (dynamicCostProfile realizeTerm).wcetSteps

/-- Both terms have a fixed expression tree as well as a fixed dynamic bound. -/
theorem preparation_profile :
    preparationCost = 3 ∧ termNodeCount flushTerm + termNodeCount realizeTerm = 7 ∧
    isObsSilentTerm flushTerm = true ∧ isObsSilentTerm realizeTerm = true :=
  ⟨rfl, rfl, rfl, rfl⟩

def prepare (st : MachineState) (slot : BitVec 64) :
    Syntax.StepOutcome (BitVec 64 × BitVec 64) × StepObs :=
  let (res, obs) := evalSem .nil .nil st flushTerm
  match res with
  | .trapped reason st' => (.trapped reason st', obs)
  | .ok cursor st' =>
    let env : PhiEnv (Sig := stdAlgSig) [(.addr, .pub), (.word 64, .pub)] :=
      .cons (ty := .addr) cursor (.cons (ty := .word 64) slot .nil)
    let (w, obs') := evalSem env .nil st' realizeTerm
    (w, Syntax.StepObs.append obs obs')

/-- All the other fields are framed, including the meter, transcript and memory. -/
theorem prepare_exact (st : MachineState) (slot : BitVec 64) (prior : StepObs) :
    prepare st slot = (.ok (st.pc, slot) st, Syntax.StepObs.empty) ∧
    Syntax.StepObs.append prior (prepare st slot).2 = prior :=
  ⟨rfl, stepObs_append_silent _ _ rfl⟩

/-- The read-only term needs just the PC projection. `prepare_exact` holds for
every extension of this projection to a full machine. -/
def cursorFrame (entry : Nat) : MachineState where
  pc := BitVec.ofNat 64 entry
  regs := fun _ => 0
  mem := fun _ _ => 0
  transcript := []
  squeezeCursor := 0
  meter := 0

/-- The only transition allowed while switching is release to the interpreter.
The whole suspended machine and the chosen slot are invariant. -/
structure Cursor (S : Type) where
  suspended : S
  slot : BitVec 64
  released : Bool

abbrev cursorCat (S : Type) : CompCat where
  State := Cursor S
  Hom x y := PLift (x.suspended = y.suspended ∧ x.slot = y.slot ∧
    (x.released = true → y.released = true))
  id _ := ⟨⟨rfl, rfl, fun h => h⟩⟩
  comp f g := ⟨⟨f.down.1.trans g.down.1, f.down.2.1.trans g.down.2.1,
    fun h => g.down.2.2 (f.down.2.2 h)⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {S : Type}

/-- A holder can always release the original continuation at its own PC. -/
abbrev resumeSpec (s : S) (slot : BitVec 64) : AbstractFloorSpec (cursorCat S) where
  FloorInv x := x.suspended = s ∧ x.slot = slot
  WitA := {
    Wit _ := BitVec 64
    Valid x w := w = x.slot
    stepWit _ w := w
    stepWit_valid f _ h := h.trans f.down.2.1
  }
  ExitTarget x := x.released = true
  floor_step h f := ⟨f.down.1.symm.trans h.1, f.down.2.1.symm.trans h.2⟩
  exitStep x h := ⟨{ x with released := true }, ⟨⟨rfl, rfl, fun _ => rfl⟩⟩, ⟨⟨h, rfl⟩⟩⟩

/-- Warm dispatch may still have an unmaterialized or stale cached PC. -/
abbrev pendingCat (S : Type) : CompCat where
  State := Cursor S × Option (BitVec 64)
  Hom x y := (cursorCat S).Hom x.1 y.1
  id x := (cursorCat S).id x.1
  comp {x y z} f g := (cursorCat S).comp (x := x.1) (y := y.1) (z := z.1) f g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev pendingImpl (pc : S → Nat) : SkewImpl (cursorCat S) (pendingCat S) where
  bridge := {
    B := pendingCat S
    abstractLeg := {
      mapState x := x.1
      mapHom f := f
      map_id _ := rfl
      map_comp _ _ := rfl
    }
    concreteLeg := CompFunctor.id (pendingCat S)
  }
  RealizationPoint := Cursor S
  ObservationPoint := Cursor S
  realizeAt x := (x, none)
  observeAt x := (x, some (BitVec.ofNat 64 (pc x.suspended)))

/-- Cost counts warm dispatches on the planned path, including repeated trips.
Early exits may require fewer dispatches.
The WCET fields measure local cursor preparation. Guest instruction costs
are conserved separately in the ISA trace. -/
abbrev warm (pc : S → Nat) (parts : Nat) : ConcreteSkewBundle (cursorCat S) (pendingCat S) where
  impl := pendingImpl pc
  measureCost := parts
  wcetCeiling := (dynamicCostProfile flushTerm).wcetSteps
  obsSlackWcet := (dynamicCostProfile flushTerm).wcetSteps
  WitC := {
    Wit _ := BitVec 64
    Valid x w := w = x.1.slot
    stepWit _ w := w
    stepWit_valid f _ h := h.trans f.down.2.1
  }
  allowC := fun {x y} _ =>
    let st := cursorFrame (pc x.1.suspended)
    PLift (y.1 = x.1 ∧ y.2 = some st.pc ∧
      evalSem .nil .nil st flushTerm = (.ok st.pc st, Syntax.StepObs.empty))

def warmLive (pc : S → Nat) (s : S) (slot : BitVec 64) (parts : Nat) :
    SkewFloorLiveCert (resumeSpec s slot) (warm pc parts) where
  allowA := noSlack (cursorCat S)
  allowA_preserves_exit _ hk h := hk.stateEq ▸ h
  observe _ {z} f := ⟨z.1, f, (cursorCat S).id z.1, ⟨⟨rfl, rfl, rfl⟩⟩, rfl⟩
  interp := { lift := fun _ _ f => ⟨f, rfl⟩, agree := fun _ _ h => h }
  realize _ {z} f := ⟨z, f, (cursorCat S).id z, ⟨rfl, rfl⟩, rfl⟩
  seedObs a := ⟨a, ⟨rfl⟩⟩
  witBridge := SkewWitnessBridge.ofTotal
    (fun _ w => w) (fun _ _ h => h) (fun _ w => w) (fun _ _ h => h)

abbrev hot (pc : S → Nat) : ConcreteSkewBundle (cursorCat S) (cursorCat S) where
  impl := SkewImpl.fromStraight (Bridge.idBridge (cursorCat S))
  measureCost := 1
  wcetCeiling := (dynamicCostProfile realizeTerm).wcetSteps
  obsSlackWcet := 0
  WitC := {
    Wit _ := BitVec 64 × BitVec 64
    Valid x w := w = (BitVec.ofNat 64 (pc x.suspended), x.slot)
    stepWit _ w := w
    stepWit_valid {x y} f w h := by
      change w = (BitVec.ofNat 64 (pc x.suspended), x.slot) at h
      change w = (BitVec.ofNat 64 (pc y.suspended), y.slot)
      rw [h, f.down.1, f.down.2.1]
  }
  allowC := noSlack (cursorCat S)

/-- Replace a multi-slab dispatch with one fused entry. The witness changes
from a slot to a PC-bound slot. Recovery needs no pending read at the new end. -/
def ratchet (pc : S → Nat) (s : S) (slot : BitVec 64) (parts : Nat) (drop : 1 < parts) :
    SkewParetoRatchet (resumeSpec s slot) (warm pc parts) (hot pc) where
  requiredDrop := parts - 1
  drop_pos := Nat.sub_pos_of_lt drop
  cost_strict := by
    change 1 + (parts - 1) ≤ parts
    exact Nat.le_of_eq (Nat.add_sub_of_le (Nat.le_of_lt drop))
  wcet_noninc := by
    change 1 ≤ 2
    decide
  obsSlack_noninc := Nat.zero_le _
  allowA := noSlack (cursorCat S)
  allowA_preserves_exit _ hk h := hk.stateEq ▸ h
  observeNew _ {z} f := ⟨z, f, (cursorCat S).id z, ⟨rfl, rfl⟩, rfl⟩
  interpNew := { lift := fun _ _ f => ⟨f, rfl⟩, agree := fun _ _ h => h }
  realizeNew _ {z} f := ⟨z, f, (cursorCat S).id z, ⟨rfl, rfl⟩, rfl⟩
  seedObsNew a := ⟨a, ⟨rfl⟩⟩
  witBridgeNew := SkewWitnessBridge.ofTotal
    (fun x w => (BitVec.ofNat 64 (pc x.suspended), w))
    (fun x _ h => congrArg (fun t => (BitVec.ofNat 64 (pc x.suspended), t)) h)
    (fun _ w => w.2)
    (fun _ _ h => congrArg Prod.snd h)

/-- Compare the direct word computation with a live migration from an
arbitrary stale cursor. The concrete slot is the pre-existing warm witness. -/
def migrate (pc : S → Nat) (s : S) (slot : BitVec 64) (parts : Nat)
    (cert : SkewParetoRatchet (resumeSpec s slot) (warm pc parts) (hot pc))
    (cached : Option (BitVec 64)) :=
  let r : Cursor S := ⟨s, slot, false⟩
  migrateAcrossSkew (warmLive pc s slot parts) cert r (cOld := (r, cached))
    ((cursorCat S).id r) slot

/-- Proof component of an admitted dispatch key. The reference migration
ranges over any machine with the given entry PC, even when the old cached
cursor is stale. No abstract value or conversion closure is in the ticket. -/
structure Certified (entry slot parts budget : Nat) (t : HotTicket) : Prop where
  entryEq : t.entry = entry
  slotEq : t.slot = slot
  entryBound : entry < 2 ^ 64
  slotBound : slot < 2 ^ 64
  fused : 1 < parts
  time : preparationCost ≤ budget
  silent : ∀ (st : MachineState) (prior : StepObs),
    st.pc = BitVec.ofNat 64 entry →
    let out := prepare st (BitVec.ofNat 64 slot)
    out.1 = .ok (BitVec.ofNat 64 t.entry, BitVec.ofNat 64 t.slot) st ∧
    StepObsSilent out.2 ∧ Syntax.StepObs.append prior out.2 = prior
  simulation : ∀ {State : Type} (pc : State → Nat) (s : State), pc s = entry →
    ∃ cert : SkewParetoRatchet (resumeSpec s (BitVec.ofNat 64 slot)) (warm pc parts) (hot pc),
    ∀ cached : Option (BitVec 64),
      let m := migrate pc s (BitVec.ofNat 64 slot) parts cert cached
      let words := (BitVec.ofNat 64 t.entry, BitVec.ofNat 64 t.slot)
      ((warm pc parts).impl.oConcreteState m.oOld).2 = some words.1 ∧
      m.rNew.suspended = s ∧ m.rNew.released = false ∧
      m.wcNew? = some words ∧ (hot pc).WitC.Valid m.rNew words

def prepareTicket (entry slot : Nat) : HotTicket :=
  match h : (prepare (cursorFrame entry) (BitVec.ofNat 64 slot)).1 with
  | .ok (p, i) _ => ⟨p.toNat, i.toNat⟩
  | .trapped _ _ => False.elim (by cases h)

theorem ticket_exact {entry slot : Nat} (he : entry < 2 ^ 64) (hi : slot < 2 ^ 64) :
    prepareTicket entry slot = ⟨entry, slot⟩ := by
  change HotTicket.mk (BitVec.ofNat 64 entry).toNat (BitVec.ofNat 64 slot).toNat = _
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hi]

theorem certify {entry slot parts budget : Nat} (he : entry < 2 ^ 64) (hi : slot < 2 ^ 64)
    (hp : 1 < parts) (hb : preparationCost ≤ budget) :
    Certified entry slot parts budget (prepareTicket entry slot) := by
  rw [ticket_exact he hi]
  refine ⟨rfl, rfl, he, hi, hp, hb, ?_, ?_⟩
  · intro st prior hpc out
    refine ⟨?_, rfl, (prepare_exact st (BitVec.ofNat 64 slot) prior).2⟩
    exact congrArg (fun p => Aurora.Prelude.StepOutcome.ok (p, BitVec.ofNat 64 slot) st) hpc
  · intro State pc s hpc
    subst entry
    exact ⟨ratchet pc s (BitVec.ofNat 64 slot) parts hp, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The subtype erases the simulation and ratchet certificate in compiled code. -/
def admit? (entry slot parts budget : Nat) :
    Option { t : HotTicket // Certified entry slot parts budget t } :=
  if h : entry < 2 ^ 64 ∧ slot < 2 ^ 64 ∧ 1 < parts ∧ preparationCost ≤ budget then
    some ⟨prepareTicket entry slot, certify h.1 h.2.1 h.2.2.1 h.2.2.2⟩
  else none

end Promotion

/-- A rejected promotion leaves the dispatcher free to use the warm or cold gear. -/
def installHot? (entry slot parts budget : Nat) : Option HotTicket :=
  (Promotion.admit? entry slot parts budget).map Subtype.val

theorem installHot?_sound {entry slot parts budget : Nat} {t : HotTicket}
    (h : installHot? entry slot parts budget = some t) :
    Promotion.Certified entry slot parts budget t := by
  unfold installHot? at h
  obtain ⟨w, _, hw⟩ := Option.map_eq_some_iff.mp h
  exact hw ▸ w.property

theorem installHot?_of_bounds {entry slot parts budget : Nat}
    (he : entry < 2 ^ 64) (hi : slot < 2 ^ 64) (hp : 1 < parts) (hb : 3 ≤ budget) :
    installHot? entry slot parts budget = some ⟨entry, slot⟩ := by
  unfold installHot? Promotion.admit?
  have h : entry < 2 ^ 64 ∧ slot < 2 ^ 64 ∧ 1 < parts ∧ Promotion.preparationCost ≤ budget :=
    ⟨he, hi, hp, hb⟩
  rw [dite_eq_left h]
  exact congrArg some (Promotion.ticket_exact he hi)

/-- The high PC bit survives promotion. Oversized words, a single slab
and a budget that pays only for the flush all fail admission. -/
theorem promotion_boundaries :
    installHot? (2 ^ 64 - 1) 9 2 3 = some ⟨2 ^ 64 - 1, 9⟩ ∧
    installHot? (2 ^ 64) 9 2 3 = none ∧
    installHot? 11 (2 ^ 64) 2 3 = none ∧
    installHot? 11 9 1 3 = none ∧
    installHot? 11 9 2 2 = none :=
  ⟨installHot?_of_bounds (by decide) (by decide) (by decide) (by decide), rfl, rfl, rfl, rfl⟩

end Aurora.Lift.SkewMosaicCfg
end
