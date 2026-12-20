module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Lithium.GuardedWrite
public import Aurora.Lithium.PreView

/-!
A continuation checker and a concrete runner share the same primitive operations.
The simulation relates the canonical search heap to an arbitrary guarded layout,
and executes on both the owned heap and the full heap. Only reads of *present*
resources are allowed, so adding a frame cannot change control flow.
-/
public section
namespace Aurora.Lithium
open Aurora.Core.Umem
open ObligationCone

structure HeapSim (syn own frame total : UmemView) : Prop where
  reads : ∀ p, guardedReads p own = guardedReads p syn
  banks : ∀ p, banked (guardedReads p syn) = true → rootBank own = rootBank syn
  op : viewOp own frame = some total

namespace HeapSim
variable {s v f t : UmemView}

theorem sub (h : HeapSim s v f t) : ViewSubsumes v s :=
  fun p _ => ⟨h.reads p, h.banks p⟩

theorem rev (h : HeapSim s v f t) : ViewSubsumes s v :=
  fun p _ => ⟨(h.reads p).symm, fun hp => (h.banks p (h.reads p ▸ hp)).symm⟩

theorem replace (h : HeapSim s v f t) (p : NibPath) (old new : ExclKind)
    (atPath : guardedExclAt p s = some old)
    (safe : banked (some new, none) = true → banked (some old, none) = true) :
    HeapSim (writeExcl p (some new) s) (writeExcl p (some new) v) f
      (writeExcl p (some new) t) := by
  have hv : guardedExclAt p v = some old :=
    (congrArg Prod.fst (h.reads p)).trans atPath
  refine ⟨?_, ?_, viewOp_writeExcl p (some new) v f t old hv h.op⟩
  · intro q
    rw [guardedReads_writeExcl p _ v old hv, guardedReads_writeExcl p _ s old atPath, h.reads q]
  · intro q hq
    rw [rootBank_writeExcl, rootBank_writeExcl]
    rw [guardedReads_writeExcl p _ s old atPath] at hq
    split at hq
    · apply h.banks p
      rw [guardedReads_excl atPath]
      exact safe hq
    · exact h.banks q hq

end HeapSim

abbrev LiResult := Option (UmemView × Nat)

/-- The return value and chosen execution path must agree, even for framed runs.
The checker may additionally require other continuations (both arms of a mux). -/
structure SpatialAction (α : Type) where
  run : UmemView → Option (α × UmemView)
  wp : UmemView → (α → UmemView → LiResult) → LiResult
  sound : ∀ {s v f t k r}, HeapSim s v f t → wp s k = some r →
    ∃ a s' v' t', run v = some (a, v') ∧ run t = some (a, t') ∧
      HeapSim s' v' f t' ∧ k a s' = some r

namespace SpatialAction
variable {α β : Type}

@[expose] def lift (x : Option α) : SpatialAction α where
  run v := x.map fun a => (a, v)
  wp s k := x.bind fun a => k a s
  sound := by
    intro s v f t k r h hw
    cases x with
    | none => cases hw
    | some a => exact ⟨a, s, v, t, rfl, rfl, h, hw⟩

@[expose] def bind (x : SpatialAction α) (g : α → SpatialAction β) : SpatialAction β where
  run v := (x.run v).bind fun z => (g z.1).run z.2
  wp s k := x.wp s fun a s' => (g a).wp s' k
  sound := by
    intro s v f t k r h hw
    obtain ⟨a, s', v', t', hv, ht, h', hk⟩ := x.sound h hw
    rw [hv, ht]
    exact (g a).sound h' hk

instance : Monad SpatialAction where
  pure a := lift (some a)
  bind := bind

/-- Both postconditions are checked regardless of the runtime guard. -/
@[expose] def mux (c : Bool) (yes no : SpatialAction α) : SpatialAction α where
  run v := if c then yes.run v else no.run v
  wp s k := do
    let a ← yes.wp s k
    let b ← no.wp s k
    some (if c then a else b)
  sound := by
    intro s v f t k r h hw
    obtain ⟨a, ha, hrest⟩ := Option.bind_eq_some_iff.mp hw
    obtain ⟨b, hb, hr⟩ := Option.bind_eq_some_iff.mp hrest
    cases c
    · cases hr
      exact no.sound h hb
    · cases hr
      exact yes.sound h ha

abbrev Observed := (Option ExclKind × Option ByteArray) × Nat

@[expose] def observe (p : NibPath) (v : UmemView) : Option Observed :=
  let leaf := guardedReads p v
  if leaf = (none, none) then none
  else some (leaf, if banked leaf then rootBank v else 0)

theorem observe_frame {s v f t : UmemView} (h : HeapSim s v f t)
    (p : NibPath) (a : Observed) (ha : observe p s = some a) :
    observe p v = some a ∧ observe p t = some a := by
  have hs : guardedReads p s ≠ (none, none) := by
    intro he
    simp only [observe, he, ↓reduceIte, reduceCtorEq] at ha
  have hv : v ≠ .hole := by
    intro e
    apply hs
    rw [← h.reads p, e]
    rfl
  have ht : guardedReads p t = guardedReads p s := by
    rw [guardedReads_merge p v f t h.op, h.reads p, ite_eq_right hs]
  simp only [observe, h.reads p, ht, ite_eq_right hs] at ha ⊢
  cases hb : banked (guardedReads p s) with
  | false =>
    rw [hb] at ha
    exact ⟨ha, ha⟩
  | true =>
    rw [hb] at ha
    rw [rootBank_merged h.op hv, h.banks p hb]
    exact ⟨ha, ha⟩

@[expose] def read (p : NibPath) : SpatialAction Observed where
  run v := (observe p v).map fun a => (a, v)
  wp s k := (observe p s).bind fun a => k a s
  sound := by
    intro s v f t k r h hw
    obtain ⟨a, ha, hk⟩ := Option.bind_eq_some_iff.mp hw
    obtain ⟨hv, ht⟩ := observe_frame h p a ha
    rw [hv, ht]
    exact ⟨a, s, v, t, rfl, rfl, h, hk⟩

/-- A compare-and-replace step cannot introduce banked data at an unbanked key. -/
@[expose] def exchange (p : NibPath) (old new : ExclKind)
    (safe : banked (some new, none) = true → banked (some old, none) = true) :
    SpatialAction Unit where
  run v := if guardedExclAt p v = some old then some ((), writeExcl p (some new) v) else none
  wp s k := if guardedExclAt p s = some old then k () (writeExcl p (some new) s) else none
  sound := by
    intro s v f t k r h hw
    split at hw
    · rename_i hs
      have hv : guardedExclAt p v = some old :=
        (congrArg Prod.fst (h.reads p)).trans hs
      have ht : guardedExclAt p t = some old := by
        have eq := guardedReads_merge p v f t h.op
        rw [guardedReads_excl hv, ite_eq_right (by intro e; cases e)] at eq
        exact congrArg Prod.fst eq
      rw [ite_eq_left hv, ite_eq_left ht]
      exact ⟨(), _, _, _, rfl, rfl, h.replace p old new hs safe, hw⟩
    · cases hw

end SpatialAction
end Aurora.Lithium
