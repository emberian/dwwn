module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lift.SkewMosaicCfg.Stitch
public import Aurora.Mounts.JauneEvmMount.Refinement.SoundnessAndLink
public import Aurora.Mounts.JauneEvmMount.SkewBlockCfg.Meter

/-!
The fast machine can publish an in-flight block but cannot settle the frame.
The base machine can run any remaining fuel, including a faulting instruction.
The bridge keeps the original refund snapshot across the change of representation.
-/

@[expose] public section

set_option autoImplicit false

namespace Aurora.Mounts.JauneEvmMount.SkewBlockCfg

open Aurora.Meta.SkewTower Aurora.Lift Aurora.Lift.SkewMosaicCfg
open Aurora.Prelude (StepObs)

namespace Handover

/-- Keep terminal outcomes as objects so composition also covers an early exit. -/
structure Cursor where
  result : Result
  entryRefund : Int

def running (s : Metered) : Cursor :=
  ⟨(.next s.state, s.refund), s.entryRefund⟩

/-- No instruction runs after the frame has exited. -/
def resume (fuel : Nat) (x : Cursor) : Cursor :=
  match x.result.1 with
  | .next s => ⟨exec fuel ⟨s, x.result.2, x.entryRefund⟩, x.entryRefund⟩
  | _ => x

theorem resume_zero (x : Cursor) : resume 0 x = x := by
  rcases x with ⟨⟨out, _⟩, _⟩
  cases out <;> rfl

theorem resume_succ (n : Nat) (x : Cursor) :
    resume (n + 1) x = resume n (resume 1 x) := by
  rcases x with ⟨⟨out, rc⟩, entry⟩
  cases out with
  | next s =>
    cases h : jauneCancunStep s <;> simp only [resume, exec, h, settleFault, Metered.advance]
  | _ => rfl

theorem resume_add (a b : Nat) (x : Cursor) :
    resume (a + b) x = resume b (resume a x) := by
  induction a generalizing x with
  | zero => rw [Nat.zero_add, resume_zero]
  | succ a ih => rw [Nat.succ_add, resume_succ, ih, resume_succ a]

def tableObs (s : CancunState) : IsaStepObs CancunValue :=
  let op := decodeCancunAt s.world.code s.pc
  (evalStepRegion (jauneCancunTableSem op) (jauneCancunEnc s)).2

/-- Charges of the executed instructions, taken from the table's actual
observations. The theorem below concerns prefixes ending in a running frame. -/
def charges : Nat → CancunState → List Nat
  | 0, _ => []
  | n + 1, s =>
    (tableObs s).stepCycles :: match jauneCancunStep s with
      | .next t => charges n t
      | _ => []

theorem charges_exact (n : Nat) (s t : CancunState) (h : runCancunFuel n s = .next t) :
    t.gasRem + (charges n s).sum = s.gasRem := by
  induction n generalizing s with
  | zero => cases h; rfl
  | succ n ih =>
    rw [runCancunFuel] at h
    cases e : jauneCancunStep s <;> rw [e] at h
    case next u =>
      have fee : u.gasRem + (tableObs s).stepCycles = s.gasRem :=
        table_step_meter jauneCancunTable s u (decodeCancunAt s.world.code s.pc) rfl e
      rw [charges, e, List.sum_cons, Nat.add_comm (tableObs s).stepCycles, ← Nat.add_assoc]
      exact (congrArg (· + (tableObs s).stepCycles) (ih u h)).trans fee
    all_goals cases h

/-- The reference observation of one attempted instruction, including its stack
and memory accesses. The 64-bit projection is for the standard leakage interface
only. Execution and the bridge retain the full-width keys and offsets. -/
def stepEffect (x : Cursor) : StepObs :=
  match x.result.1 with
  | .next s => (tableObs s).toCoreStepObs (fun a => BitVec.ofNat 64 a.1)
  | _ => .empty

/-- A semantic projection of a receipt. Computing the fast result does not
evaluate this reference trace. -/
def history : Nat → Cursor → StepObs
  | 0, _ => .empty
  | n + 1, x => (stepEffect x).append (history n (resume 1 x))

theorem history_add (a b : Nat) (x : Cursor) :
    history (a + b) x = (history a x).append (history b (resume a x)) := by
  induction a generalizing x with
  | zero => rw [Nat.zero_add, resume_zero, history, stepObs_empty_append]
  | succ a ih =>
    rw [Nat.succ_add, history, ih, history, resume_succ a, stepObs_append_assoc]

/-- A morphism carries its instruction budget and an exact endpoint certificate.
After a terminal outcome the remaining budget stutters with empty observations. -/
abbrev frames : CompCat where
  State := Cursor
  Hom x y := { n : Nat // resume n x = y }
  id x := ⟨0, resume_zero x⟩
  comp f g := ⟨f.1 + g.1, (resume_add _ _ _).trans
    ((congrArg (resume g.1) f.2).trans g.2)⟩
  id_comp f := Subtype.ext (Nat.zero_add f.1)
  comp_id f := Subtype.ext (Nat.add_zero f.1)
  assoc f g h := Subtype.ext (Nat.add_assoc f.1 g.1 h.1)

abbrev base : SkewImpl frames frames := SkewImpl.fromStraight (Bridge.idBridge frames)

def baseObs : base.Observability (noSlack frames) :=
  fun _ {z} f => ⟨z, f, frames.id z, ⟨rfl, rfl⟩, (frames.comp_id f).symm⟩

def baseEffect {x y : frames.State} (f : frames.Hom x y) : StepObs := history f.1 x

theorem baseEffect_comp {x y z : frames.State} (f : frames.Hom x y) (g : frames.Hom y z) :
    baseEffect (frames.comp f g) = (baseEffect f).append (baseEffect g) := by
  change history (f.1 + g.1) x = (history f.1 x).append (history g.1 y)
  rw [history_add, f.2]

variable {D : Type} (flush : D → Metered)

/-- Left states are canonical frames. Right states still hold deferred writes. -/
def materialize : Metered ⊕ D → Metered := Sum.elim id flush

/-- A fast path contains only successful blocks and publication of their
deferred effects. In particular a halt or a fault cannot be a block endpoint. -/
inductive FastEdge (publishFrame : D → Metered) : Metered ⊕ D → Nat → Metered ⊕ D → Prop where
  | block (s : Metered) (d : D) (n : Nat)
      (step : exec n s = (.next (publishFrame d).state, (publishFrame d).refund))
      (snapshot : (publishFrame d).entryRefund = s.entryRefund) :
      FastEdge publishFrame (.inl s) n (.inr d)
  | publish (d : D) : FastEdge publishFrame (.inr d) 0 (.inl (publishFrame d))

theorem edge_sound {x y : Metered ⊕ D} {n : Nat} (p : FastEdge flush x n y) :
    resume n (running (materialize flush x)) = running (materialize flush y) := by
  cases p with
  | block s d n h he =>
    change Cursor.mk (exec n s) s.entryRefund = running (flush d)
    rw [h, ← he]
    rfl
  | publish => exact resume_zero _

theorem path_sound {x y : Metered ⊕ D} {ns : List Nat} (p : Path (FastEdge flush) x ns y) :
    resume ns.sum (running (materialize flush x)) = running (materialize flush y) := by
  induction p with
  | nil => exact resume_zero _
  | cons h _ ih => rw [List.sum_cons, resume_add, edge_sound flush h, ih]

abbrev pending := pathCat (FastEdge flush)

def fast : SkewImpl frames (pending flush) where
  bridge := {
    B := pending flush
    abstractLeg := {
      mapState x := running (materialize flush x)
      mapHom f := ⟨f.1.sum, path_sound flush f.2⟩
      map_id _ := rfl
      map_comp _ _ := Subtype.ext List.sum_append
    }
    concreteLeg := CompFunctor.id (pending flush)
  }
  RealizationPoint := Metered
  ObservationPoint := Metered
  realizeAt := Sum.inl
  observeAt := Sum.inl

def fastEffect {x y : (pending flush).State} (f : (pending flush).Hom x y) : StepObs :=
  history f.1.sum (running (materialize flush x))

theorem fastEffect_comp {x y z : (pending flush).State}
    (f : (pending flush).Hom x y) (g : (pending flush).Hom y z) :
    fastEffect flush ((pending flush).comp f g) =
      (fastEffect flush f).append (fastEffect flush g) := by
  change history (f.1 ++ g.1).sum (running (materialize flush x)) =
    (history f.1.sum (running (materialize flush x))).append
      (history g.1.sum (running (materialize flush y)))
  rw [List.sum_append, history_add, path_sound flush f.2]

def publish (x : (pending flush).State) :
    (pending flush).Hom x (.inl (materialize flush x)) :=
  match x with
  | .inl s => ⟨[], Path.nil (edge := FastEdge flush) (Sum.inl s)⟩
  | .inr d => ⟨[0], Path.cons (FastEdge.publish (publishFrame := flush) d) (.nil _)⟩

def silent : Test (pending flush) :=
  SilentFlushTest (C := pending flush) (fastEffect flush)

def fastObs : (fast flush).Observability (silent flush) :=
  fun _ {z} f =>
    ⟨materialize flush z, (pending flush).comp f (publish flush z), publish flush z,
      ⟨by cases z <;> rfl⟩, rfl⟩

/-- A STOP immediately requires an endpoint outside the partial machine. -/
theorem fast_partial : (fast flush).Realizability (noSlack frames) → False := by
  intro realize
  let s : Metered := ⟨startFrame [0] [] 1 (fun _ => 0) (fun _ => 0), 0, 0⟩
  let t := realize s (z := resume 1 (running s)) ⟨1, rfl⟩
  have eq : resume 1 (running s) = running t.target := t.slackOk.stateEq
  have bad : false = true := congrArg (fun x : Cursor =>
    match x.result.1 with | .next _ => true | _ => false) eq
  exact Bool.false_ne_true bad

def combined := stitchPartialSkewImpl (fast flush) base

/-- Every fast, base or mixed execution admits an observation. -/
def combinedObs : (combined flush).Observability
    (handoverTest (fast flush) base (silent flush) (noSlack frames)) :=
  stitchedObservability (fast flush) base (fun _ _ f => ⟨f, rfl⟩) (fastObs flush) baseObs

/-- Any request, including a terminal one, can be completed without overshoot. -/
def combinedReal : (combined flush).Realizability (noSlack frames) :=
  stitchedRealizability (fast flush) base
    (fun s {z} f => ⟨running s, ⟨rfl⟩, ⟨z, f, frames.id z, ⟨rfl, rfl⟩, (frames.comp_id f).symm⟩⟩)
    (fun _ {z} f => ⟨z, f, frames.id z, ⟨rfl, rfl⟩, (frames.comp_id f).symm⟩)

end Handover

open Handover

variable {D : Type} (flush : D → Metered) (s : Metered) (d : D) (n fuel : Nat)
  (h : exec n s = (.next (flush d).state, (flush d).refund))
  (he : (flush d).entryRefund = s.entryRefund)

/-- The first trip ends in the pending representation, the second begins
in the materialized frame. Only the base run executes the remaining fuel. -/
def handover : DirectStitchedRun (fast flush) base (silent flush) (noSlack frames) s
    (z_fast := .inr d) ⟨[n], .cons (.block s d n h he) (.nil _)⟩ :=
  stitchSkewExact (fast flush) base s (z_fast := .inr d)
    ⟨[n], .cons (.block s d n h he) (.nil _)⟩
    (fastObs flush s) (fun m => ⟨running m, ⟨rfl⟩⟩)
    (fun x => ⟨resume fuel x, ⟨fuel, rfl⟩⟩) baseObs

include h he in
/-- Read the exact endpoint certificate off the composed abstract morphism.
It includes the signed refund as well as all fields of the machine outcome. -/
theorem handover_exact :
    exec fuel (flush d) = exec (n + fuel) s := by
  have finish : resume (n + fuel) (running s) = resume fuel (running (flush d)) :=
    (handover flush s d n fuel h he).totalAbstract.2
  exact congrArg Cursor.result finish.symm

/-- Observation accounting is separate from instruction-budget accounting.
The flush itself changes representation, with no extra PC or memory event. -/
theorem handover_silent :
    let r := handover flush s d n fuel h he
    r.baseStart = running (flush d) ∧
    r.totalAbstract.1 = n + fuel ∧
    fastEffect flush r.fastTrip.slack = StepObs.empty ∧
    history (n + fuel) (running s) =
      (history n (running s)).append (history fuel (running (flush d))) := by
  intro r
  obtain ⟨silentFlush, _, _, _, silentBase⟩ :=
    stitchSkewExact_silent_flush_preserves_stepObs (fast flush) base
      (fastEffect flush) (fastEffect_comp flush) baseEffect baseEffect_comp
      baseEffect baseEffect_comp (fun _ => rfl) (fun _ => rfl) s _ r
  exact ⟨rfl, rfl, silentFlush, silentBase rfl⟩

include h in
/-- The gas at publication plus the table charges exactly recovers the
initial gas. Refund credits cannot be spent while executing a block. -/
theorem handover_meter :
    (flush d).state.gasRem + (charges n s.state).sum = s.state.gasRem :=
  charges_exact n s.state (flush d).state ((exec_project n s).symm.trans (congrArg Prod.fst h))

include h he in
/-- A failed suffix restores the original frame's two stores, access set and
refund. It cannot use the publication boundary as a new rollback snapshot. -/
theorem handover_failed (code data : List UInt8) (gas : Nat) (st ts : EvmWord → EvmWord)
    (start : s.state = startFrame code data gas st ts)
    (t : CancunState) (k : Nat) (hk : k ≠ 0) (failed : (exec fuel (flush d)).1 = .halted t k) :
    (t.world.storage = st ∧ t.world.tstorage = ts ∧ t.world.warmSlots = (fun _ => false)) ∧
      (exec fuel (flush d)).2 = s.entryRefund := by
  rw [handover_exact flush s d n fuel h he] at failed ⊢
  refine ⟨?_, exec_failed _ _ _ _ hk failed⟩
  rw [exec_project, start] at failed
  exact evm_failed_frame_restores_storage _ _ _ _ _ _ _ _ hk failed

end Aurora.Mounts.JauneEvmMount.SkewBlockCfg

end
