module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.DependentTyping.Preservation
public import Aurora.Core.SpatialHeap
public import Aurora.Meta.PolarizedReduction
import all Aurora.Core.DependentTyping.Grades
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades

/-!
# A continuation over a frozen observation

The index is inert data. System D runs before the choice of fiber. The
resource obligation is interpreted in the physical heap model, and the
selected fiber sets the actual binder grade in the ABT co-application.
Only a consumer certified at this fiber reaches substitution.
-/

public section

namespace Aurora.Core.DependentTyping
open Aurora.Core Aurora.Core.ABT Aurora.Core.Umem Aurora.Core.Spatial
open Aurora.Core.FIPGrade (SubFIP linExact_neither_droppable_nor_duplicable)
open Aurora.Core.Judge (mkPrimLit)
open Aurora.Core.Syntax (CmdD MachineState stepCmdD)
open Aurora.Meta.PolarizedMetatheory (runCuts runCuts_stable StepsD runCuts_steps)

inductive ObsIdx where
  | read
  | transfer
  deriving DecidableEq

@[expose] def ObsIdx.tag : ObsIdx → Nat
  | .read => 0
  | .transfer => 1

@[expose] def ObsIdx.grade : ObsIdx → FIPGrade
  | .read => .omega
  | .transfer => .linExact

theorem ObsIdx.grade_live (i : ObsIdx) : i.grade ≠ .bot := by
  cases i <;> intro h <;> cases h

/-- An aligned word in a sensory page and a DMA slot in the same snapshot. -/
structure PageLease where
  state : MachineState
  space : Nat
  address : BitVec 64
  aligned : address.toNat % 8 = 0
  slot : Nat

@[expose] def PageLease.lease (w : PageLease) : GenLeaseSlot :=
  leaseAt w.state w.slot true

@[expose] def PageLease.generation (w : PageLease) := (w.state.regs (2*w.slot)).toNat

/-- A read cannot supply an empty core. A transfer cannot substitute a
different slot, a stale generation or an arbitrary next state. -/
structure CoObligation (i : ObsIdx) (w : PageLease) where
  view : UmemView
  next : GenLeaseSlot
  valid : match i with
    | .read =>
      view = .roSensory (bytesLE (w.state.mem w.space w.address)) ∧
      pcmCore view = view ∧ next = w.lease
    | .transfer =>
      view = .exclLeaf (.inFlightLease w.slot w.generation) ∧
      w.state.regs (2*w.slot+1) = 1 ∧
      w.lease.complete w.generation = some next

namespace CoDepTelescope

@[expose] def readPage (w : PageLease) : CoObligation .read w :=
  ⟨.roSensory (bytesLE (w.state.mem w.space w.address)), w.lease, rfl, rfl, rfl⟩

@[expose] def transferTicket (w : PageLease) (live : w.state.regs (2*w.slot+1) = 1) :
    CoObligation .transfer w :=
  ⟨.exclLeaf (.inFlightLease w.slot w.generation), ⟨true, .canceling w.generation⟩,
    rfl, live, by
      simp [PageLease.lease, PageLease.generation, leaseAt, live,
        GenLeaseSlot.complete, GenLeaseSlot.cancel]⟩

theorem physical_formation {i : ObsIdx} {w : PageLease} (p : CoObligation i w) :
    Models w.state (match i with
      | .read => wordPath w.space w.address
      | .transfer => slotPath w.slot) p.view := by
  cases i with
  | read =>
    rw [p.valid.1]
    exact .sensory _ _ w.aligned
  | transfer =>
    rw [p.valid.1]
    exact .dma _ _ rfl (.inl p.valid.2.1)

theorem persistent_read {w : PageLease} (p : CoObligation .read w) :
    hasExcl p.view = false ∧ viewOp p.view p.view = some p.view ∧ p.next = w.lease := by
  have dup := viewOp_self_pcmCore p.view
  rw [p.valid.2.1] at dup
  exact ⟨(pcmCore_eq_self_iff_no_excl _).mp p.valid.2.1, dup, p.valid.2.2⟩

/-- Neither spatial duplication nor replay in the successor lease is possible. -/
theorem exclusive_transfer {w : PageLease} (p : CoObligation .transfer w) :
    hasExcl p.view = true ∧ viewOp p.view p.view = none ∧
    p.next.state = .canceling w.lease.curGen ∧
    (∀ g, p.next.complete g = none) ∧
    ¬ SubFIP .zero ObsIdx.transfer.grade ∧ ¬ SubFIP .omega ObsIdx.transfer.grade := by
  have drain := (genLeaseSlot_complete_dma_never_releases w.lease p.next w.generation rfl p.valid.2.2).2.1
  refine ⟨?_, ?_, drain, ?_, linExact_neither_droppable_nor_duplicable.1,
    linExact_neither_droppable_nor_duplicable.2.1⟩
  · rw [p.valid.1] <;> rfl
  · rw [p.valid.1] <;> rfl
  · intro g
    simp only [GenLeaseSlot.complete, GenLeaseSlot.cancel, drain]

theorem read_cannot_supply_transfer {w : PageLease} (p : CoObligation .read w)
    (t : CoObligation .transfer w) : p.view ≠ t.view := by
  intro h
  have no := (persistent_read p).1
  rw [h, (exclusive_transfer t).1] at no
  cases no

/-- Only terminal observations 0 and 1 are protocol events. Running out of
fuel at a cut leaves the observation undefined. -/
@[expose] def decode : CmdD → Option ObsIdx
  | .done 0 => some .read
  | .done 1 => some .transfer
  | _ => none

@[expose] def freeze (fuel : Nat) (c : CmdD) := decode (runCuts fuel c).1

theorem freeze_iff (n : Nat) (c : CmdD) (i : ObsIdx) :
    freeze n c = some i ↔ (runCuts n c).1 = .done i.tag := by
  unfold freeze
  cases (runCuts n c).1 with
  | cut => simp [decode]
  | done k =>
    match k with
    | 0 | 1 | .succ (.succ _) => cases i <;> simp [decode, ObsIdx.tag]

/-- Observing a fiber is equivalent to reaching its terminal System D
command. No conversion rule forces, or even mentions, the process. -/
theorem freeze_iff_reduces (c : CmdD) (i : ObsIdx) :
    (∃ n, freeze n c = some i) ↔ StepsD c (.done i.tag) := by
  constructor
  · rintro ⟨n, h⟩
    rw [← (freeze_iff n c i).mp h]
    exact runCuts_steps n c
  · intro h
    obtain ⟨n, eq⟩ := h.realize
    exact ⟨n, (freeze_iff n c i).mpr eq⟩

theorem freeze_stable {n : Nat} {c : CmdD} {i : ObsIdx} (h : freeze n c = some i)
    (extra : Nat) : freeze (n + extra) c = some i := by
  have stop : stepCmdD (runCuts n c).1 = none := by
    rw [(freeze_iff n c i).mp h] <;> rfl
  unfold freeze
  rw [runCuts_stable n extra c stop]
  exact h

/-- A section of the observation telescope may depend on both the index
and the underlying snapshot. -/
abbrev Section (Γ : Type) (i : Γ → ObsIdx) (w : Γ → PageLease) :=
  (x : Γ) → CoObligation (i x) (w x)

@[expose] def reindex {Γ Δ : Type} {i : Γ → ObsIdx} {w : Γ → PageLease}
    (σ : Δ → Γ) (p : Section Γ i w) : Section Δ (i ∘ σ) (w ∘ σ) :=
  fun x => p (σ x)

theorem reindex_comp {Γ Δ Θ : Type} {i : Γ → ObsIdx} {w : Γ → PageLease}
    (σ : Δ → Γ) (τ : Θ → Δ) (p : Section Γ i w) :
    reindex τ (reindex σ p) = reindex (σ ∘ τ) p := rfl

/-- The residual B and body are open ABTs. In particular, B may refer
to the suspended consumer at de Bruijn index zero. -/
abbrev fiberCtx (i : ObsIdx) : DepCtx :=
  [.valVar (mkCoThunkTy mkWord64Ty) .M0 i.grade]

structure Server (i : ObsIdx) where
  B : ABT
  body : ABT
  levelB : Nat
  demand : FIPGrade
  permitted : headDemandOk .one demand i.grade = true
  formation : HasType emptyGlobalEnv emptyUnfoldSet (fiberCtx i) .zero .M0 [.zero]
    B (mkUniv levelB false)
  typed : HasType emptyGlobalEnv emptyUnfoldSet (fiberCtx i) .one .M0 [demand] body B

theorem transfer_demand (s : Server .transfer) :
    s.demand = .lin ∨ s.demand = .linExact := by
  have h := s.permitted
  change (s.demand == FIPGrade.lin || s.demand == FIPGrade.linExact) = true at h
  simpa only [Bool.or_eq_true, beq_iff_eq] using h

abbrev Consumer := { c : ABT // HasKConsumer emptyGlobalEnv emptyUnfoldSet [] .one [] c mkWord64Ty }
abbrev Client (w : PageLease) := (i : ObsIdx) → CoObligation i w → Consumer

theorem word_formation :
    HasType emptyGlobalEnv emptyUnfoldSet [] .zero .M0 [] mkWord64Ty (mkUniv 0 false) :=
  .word64Ty trivial (by decide)

variable {i : ObsIdx} {w : PageLease}

theorem formation (s : Server i) :
    HasType emptyGlobalEnv emptyUnfoldSet [] .zero .M0 []
      (mkCoPi i.grade mkWord64Ty s.B) (mkUniv (Nat.max 0 s.levelB) false) :=
  .coPi i.grade_live word_formation s.formation

@[expose] def argument (k : Client w) (p : CoObligation i w) :=
  mkCoThunk (k i p).val

theorem argument_typed (k : Client w) (p : CoObligation i w) :
    HasType emptyGlobalEnv emptyUnfoldSet [] (argStratum .one i.grade) .M0 []
      (argument k p) (mkCoThunkTy mkWord64Ty) := by
  have hg : argStratum .one i.grade = .one := by cases i <;> rfl
  rw [hg]
  exact .coThunk trivial word_formation (k i p).property

@[expose] def cut (s : Server i) (k : Client w) (p : CoObligation i w) :=
  mkCoApp i.grade (mkCoLam i.grade mkWord64Ty s.body) (argument k p)

@[expose] def reduce (s : Server i) (k : Client w) (p : CoObligation i w) :=
  substAt 0 (argument k p) s.body

@[expose] def residual (s : Server i) (k : Client w) (p : CoObligation i w) :=
  substAt 0 (argument k p) s.B

theorem reindex_substitution {Γ Δ : Type} {j : Γ → ObsIdx} {v : Γ → PageLease}
    (σ : Δ → Γ) (p : Section Γ j v) (s : (x : Γ) → Server (j x))
    (k : (x : Γ) → Client (v x)) (y : Δ) :
    residual (s (σ y)) (k (σ y)) (reindex σ p y) =
      (fun x => residual (s x) (k x) (p x)) (σ y) ∧
    HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 []
      (reduce (s (σ y)) (k (σ y)) (reindex σ p y))
      (residual (s (σ y)) (k (σ y)) (reindex σ p y)) :=
  ⟨rfl, subst0_hasType (γ_body := []) (γ_arg := []) (Ξ := [])
    (s (σ y)).permitted (s (σ y)).typed (argument_typed (k (σ y)) (reindex σ p y)) .nil⟩

theorem cut_typed (s : Server i) (k : Client w) (p : CoObligation i w) :
    HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 [] (cut s k p) (residual s k p) :=
  .coApp (γ₁ := []) (γ₂ := []) i.grade_live
    (.coLam (γ := []) i.grade_live s.permitted word_formation s.formation s.typed)
    (argument_typed k p) .nil .nil

theorem cut_reduction (s : Server i) (k : Client w) (p : CoObligation i w) :
    StepABT emptyGlobalEnv emptyUnfoldSet (cut s k p) (reduce s k p) :=
  .betaCoApp i.grade mkWord64Ty s.body (argument k p)
    (hasType_isSubstSafe (argument_typed k p))

theorem subject_reduction (s : Server i) (k : Client w) (p : CoObligation i w) {t : ABT}
    (step : StepABT emptyGlobalEnv emptyUnfoldSet (cut s k p) t) :
    HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 [] t (residual s k p) :=
  stepABT_preserves_hasType step (cut_typed s k p)

/-- Force once, then compare the packet's tag to the frozen observation.
A mismatch returns no successor and does not enter the continuation. -/
@[expose] def execute (fuel : Nat) (cmd : CmdD) (s : (j : ObsIdx) → Server j)
    (k : Client w) (packet : (j : ObsIdx) × CoObligation j w) :
    Option (GenLeaseSlot × ABT) :=
  match freeze fuel cmd with
  | none => none
  | some j =>
    if h : packet.1 = j then
      let p : CoObligation j w := h ▸ packet.2
      some (p.next, reduce (s j) k p)
    else none

theorem reject_read_at_transfer {fuel : Nat} {cmd : CmdD}
    (obs : freeze fuel cmd = some .transfer) (s : (j : ObsIdx) → Server j)
    (k : Client w) (p : CoObligation .read w) :
    execute fuel cmd s k ⟨.read, p⟩ = none := by
  rw [execute, obs] <;> rfl

theorem frozen_instantiation {fuel : Nat} {cmd : CmdD}
    (obs : freeze fuel cmd = some i) (s : (j : ObsIdx) → Server j)
    (k : Client w) (p : CoObligation i w) :
    execute fuel cmd s k ⟨i, p⟩ = some (p.next, reduce (s i) k p) ∧
    HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 []
      (reduce (s i) k p) (residual (s i) k p) := by
  refine ⟨?_, subject_reduction (s i) k p (cut_reduction (s i) k p)⟩
  simp [execute, obs]

theorem execute_sound {fuel : Nat} {cmd : CmdD} (s : (j : ObsIdx) → Server j)
    (k : Client w) (p : CoObligation i w) {next : GenLeaseSlot} {t : ABT}
    (ok : execute fuel cmd s k ⟨i, p⟩ = some (next, t)) :
    freeze fuel cmd = some i ∧ next = p.next ∧
    StepABT emptyGlobalEnv emptyUnfoldSet (cut (s i) k p) t ∧
    HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 [] t (residual (s i) k p) := by
  cases obs : freeze fuel cmd with
  | none => rw [execute, obs] at ok; cases ok
  | some j =>
    by_cases e : i = j
    · subst j
      obtain ⟨result, ht⟩ := frozen_instantiation obs s k p
      rw [result] at ok
      cases ok
      exact ⟨rfl, rfl, cut_reduction _ _ _, ht⟩
    · simp [execute, obs, e] at ok

/-- A single live use returns the suspended consumer. The erased component
of the dependent pair names that very consumer in its type. -/
@[expose] def receipt (i : ObsIdx) : Server i := by
  let T := mkCoThunkTy mkWord64Ty
  let P := mkEq T (.bvar 0) (.bvar 0)
  have hT : HasType emptyGlobalEnv emptyUnfoldSet (fiberCtx i) .zero .M0 [.zero]
      T (mkUniv 0 false) :=
    .coThunkTy (.word64Ty (Ξ := fiberCtx i) (m := .M0) trivial (by decide))
  have x : HasType emptyGlobalEnv emptyUnfoldSet (fiberCtx i) .one .M0 [.lin] (.bvar 0) T :=
    .var (Ξ := fiberCtx i) (σ := .one) (i := 0) (m := .M0) (m₀ := .M0)
      (q₀ := i.grade) (A₀ := T) (g := .lin) trivial (by decide) rfl rfl rfl i.grade_live
      (by cases i <;> rfl) hT
  have hP : HasType emptyGlobalEnv emptyUnfoldSet (fiberCtx i) .zero .M0 [.zero]
      P (mkUniv 0 false) := .eqTy hT (demote_to_zero x) (demote_to_zero x)
  have hT' : HasType emptyGlobalEnv emptyUnfoldSet
      (.valVar P .M0 .zero :: fiberCtx i) .zero .M0 [.zero, .zero] T (mkUniv 0 false) :=
    .coThunkTy (.word64Ty (Ξ := .valVar P .M0 .zero :: fiberCtx i) (m := .M0)
      trivial (by decide))
  refine ⟨mkSigma .zero P T, mkPair .zero P T (mkRefl T (.bvar 0)) (.bvar 0), 0,
    .lin, by cases i <;> rfl, .sigma (q := .zero) (by decide) hP hT', ?_⟩
  exact .pair (γ₁ := [.zero]) (γ₂ := [.lin]) (q := .zero) (by decide) hP hT'
    (.refl hT (demote_to_zero x)) x (.cons rfl .nil) (.cons rfl .nil)

@[expose] def report (v : UInt64) : Consumer :=
  ⟨mkMuTilde mkWord64Ty (mkKCmdHalt (mkPrimLit v)),
    .muTilde (q := .omega) (d := .zero) (by decide) rfl word_formation
      (.haltCmd (.valToK (Or.inr rfl)
        (.primLit (Ξ := [.valVar mkWord64Ty .M0 .omega]) (m := .M0) trivial (by decide) v)))⟩

@[expose] def pageClient (w : PageLease) : Client w
  | .read, _ => report (w.state.mem w.space w.address).toNat.toUInt64
  | .transfer, p => report p.next.curGen.toUInt64

/-- Same page, same slot, same client. One positive System D cut selects a
read or a transfer, and only the transfer places the slot in drain. -/
theorem page_protocol (w : PageLease) (live : w.state.regs (2*w.slot+1) = 1) :
    let ask := fun n => CmdD.cut .unitVal .unitPos .pos (.lamUnit (.done n))
    let run := fun n => execute 1 (ask n) receipt (pageClient w)
    let r := readPage w
    let t := transferTicket w live
    run 0 ⟨.read, r⟩ = some (w.lease, reduce (receipt .read) (pageClient w) r) ∧
    run 1 ⟨.transfer, t⟩ =
      some (⟨true, .canceling w.generation⟩, reduce (receipt .transfer) (pageClient w) t) ∧
    run 1 ⟨.read, r⟩ = none := by
  intro ask run r t
  have hr : freeze 1 (ask 0) = some .read := rfl
  have ht : freeze 1 (ask 1) = some .transfer := rfl
  exact ⟨(frozen_instantiation hr receipt (pageClient w) r).1,
    (frozen_instantiation ht receipt (pageClient w) t).1,
    reject_read_at_transfer ht receipt (pageClient w) r⟩

/-- Both fibers are inhabited at a common physical input. The transfer
uses that input in the same step and typing judgments as the general cut. -/
theorem live_page :
    ∃ w : PageLease, ∃ r : CoObligation .read w, ∃ t : CoObligation .transfer w,
      let s := receipt .transfer
      let k := pageClient w
      Models w.state (wordPath w.space w.address) r.view ∧
      Models w.state (slotPath w.slot) t.view ∧
      StepABT emptyGlobalEnv emptyUnfoldSet (cut s k t) (reduce s k t) ∧
      HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 [] (cut s k t) (residual s k t) := by
  let w : PageLease := ⟨ipcInitial, 0, 0, rfl, 0⟩
  let t := transferTicket w rfl
  exact ⟨w, readPage w, t, physical_formation (readPage w), physical_formation t,
    cut_reduction (receipt .transfer) (pageClient w) t,
    cut_typed (receipt .transfer) (pageClient w) t⟩

end CoDepTelescope
end Aurora.Core.DependentTyping
end
