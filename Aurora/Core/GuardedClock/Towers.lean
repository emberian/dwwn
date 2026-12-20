module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.GuardedClock.Metric
public import Aurora.Core.GuardedClock.CapStore

public section

namespace Aurora.Core.GuardedClock

/-- Pack a concrete finite map `FinMap CapId (▷ SemPred CapStore)` directly into a `CapStore`. -/
@[expose] def packCapStore
    (m : FinMap CapId (Tower (LaterFamily semPredCapStoreFamily))) : CapStore :=
  foldCapStore
    { atStage  := fun n => m.mapVal (fun t => t.atStage n)
      coherent := fun n => by
        dsimp only [finMapStratFamily]
        rw [FinMap.mapVal_comp]
        have hEq : (fun t : Tower (LaterFamily semPredCapStoreFamily) =>
            (LaterFamily semPredCapStoreFamily).restrict (t.atStage (n + 1))) =
            (fun t => t.atStage n) :=
          funext (fun t => t.coherent n)
        rw [hEq] }

/-- Look up the guarded semantic predicate `▷ SemPred CapStore` at `cid` inside `s : CapStore`
when `cid` is present at stage `1` (hence at every stage `n + 1` by coherence). -/
theorem lookup_packCapStore_eq
    (m : FinMap CapId (Tower (LaterFamily semPredCapStoreFamily)))
    (cid : CapId) (n : Nat) :
    ((unfoldCapStore (packCapStore m)).atStage n).lookup? cid =
      (m.lookup? cid).map (fun t => t.atStage n) := by
  have hUnf := (capStore_iso_roundtrip.2
    { atStage  := fun k => m.mapVal (fun t => t.atStage k)
      coherent := fun k => by
        dsimp only [finMapStratFamily]
        rw [FinMap.mapVal_comp]
        have hEq : (fun t : Tower (LaterFamily semPredCapStoreFamily) =>
            (LaterFamily semPredCapStoreFamily).restrict (t.atStage (k + 1))) =
            (fun t => t.atStage k) :=
          funext (fun t => t.coherent k)
        rw [hEq] })
  unfold packCapStore
  rw [hUnf]
  exact FinMap.lookup?_mapVal (fun t => t.atStage n) m cid

/-- Evaluate a `SemPredCapStore` on a `CapStore` at step index `n`. -/
@[expose] def SemPredCapStore.evalAt (P : SemPredCapStore) (n : Nat) (s : CapStore) : Prop :=
  (capStage n).holdsAt (P.atStage n) (s.atStage n)

/-- Global satisfaction across all step indices (`∀ n, P.evalAt n s`). -/
@[expose] def SemPredCapStore.HoldsAll (P : SemPredCapStore) (s : CapStore) : Prop :=
  ∀ n : Nat, P.evalAt n s

/-- **Downward Step-Index Heredity (`semPredCapStore_hereditary`):**
Truth of any `P : SemPredCapStore` on `s : CapStore` at step `n + 1` entails truth at step `n`. -/
theorem semPredCapStore_hereditary (P : SemPredCapStore) (s : CapStore) (n : Nat)
    (hSucc : P.evalAt (n + 1) s) :
    P.evalAt n s := by
  unfold SemPredCapStore.evalAt at hSucc ⊢
  have hHer := (P.atStage (n + 1)).hereditary (s.atStage (n + 1)) hSucc
  have hPCoh : (P.atStage (n + 1)).prevPred = P.atStage n := by
    have hc := P.coherent n
    cases n <;> exact hc
  have hSCoh : (s.atStage (n + 1)).mapVal (capStage n).restLater = s.atStage n :=
    s.coherent n
  rw [hPCoh, hSCoh] at hHer
  exact hHer

/-- Construct the predicate and its lookup law simultaneously. Restriction
changes the stored predicates but preserves exactly the keys. -/
@[expose] def liftKeyStage (cid : CapId) : (n : Nat) →
    {p : (capStage n).SemPred // ∀ m, (capStage n).holdsAt p m ↔ (m.lookup? cid).isSome = true}
  | 0 => ⟨fun m => (m.lookup? cid).isSome = true, fun _ => Iff.rfl⟩
  | n + 1 =>
    let prev := liftKeyStage cid n
    ⟨{ holdsNow := fun m => (m.lookup? cid).isSome = true
       prevPred := prev.val
       hereditary := fun m h =>
         (prev.property _).mpr ((FinMap.key_mapVal (capStage n).restLater m cid).trans h) },
     fun _ => Iff.rfl⟩

@[expose] def liftKeyPredAux (hasCap : CapId) (n : Nat) : (capStage n).SemPred :=
  (liftKeyStage hasCap n).val

@[expose] def hasCapSemPred (reqCap : CapId) : SemPredCapStore where
  atStage := liftKeyPredAux reqCap
  coherent := fun _ => rfl

theorem hasCapSemPred_evalAt (cid : CapId) (s : CapStore) (n : Nat) :
    (hasCapSemPred cid).evalAt n s ↔ ((s.atStage n).lookup? cid).isSome = true :=
  (liftKeyStage cid n).property (s.atStage n)

/-- Empty `CapStore` containing zero capabilities. -/
@[expose] def emptyCapStore : CapStore :=
  packCapStore FinMap.empty

/-- **Self-Referential Capability Store Witness (`reentrantSelfCapStore`):**
Stores `nextTower (hasCapSemPred 7)` *at capability ID `7` inside itself*, so capability `7`'s
guarded contract requires capability `7` itself to be present in the store! -/
@[expose] def reentrantSelfCapStore : CapStore :=
  packCapStore (FinMap.empty.insert 7 (nextTower (hasCapSemPred 7)))

theorem reentrantSelfCapStore_self_valid :
    (hasCapSemPred 7).HoldsAll reentrantSelfCapStore ∧
    ¬ (hasCapSemPred 7).HoldsAll emptyCapStore ∧
    ((unfoldCapStore reentrantSelfCapStore).atStage 1).lookup? 7 =
      some ((hasCapSemPred 7).atStage 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact (hasCapSemPred_evalAt 7 reentrantSelfCapStore n).mpr rfl
  · intro hAll
    have h0 := (hasCapSemPred_evalAt 7 emptyCapStore 0).mp (hAll 0)
    cases h0
  · exact lookup_packCapStore_eq
      (FinMap.empty.insert 7 (nextTower (hasCapSemPred 7))) 7 1

end Aurora.Core.GuardedClock

end
