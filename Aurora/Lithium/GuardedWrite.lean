module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax
public import Aurora.Lithium.EvalLi

/-!
# Guarded writes for spatial execution

A verified update must start with an exclusive leaf. In particular a hole in
the owned view is not permission to allocate there, since the frame can own
that address. Replacement changes one payload without rebuilding the radix
tree in a canonical layout. Deletion agrees with the single-path complement
used by the core cut semantics.
-/

public section

namespace Aurora.Lithium

open Aurora.Core.Umem

export Aurora.Core.Umem (writeExcl guardedReads_writeExcl viewOp_writeExcl writeExcl_none)

theorem rootBank_writeExcl (p : NibPath) (k : Option ExclKind) (v : UmemView) :
    rootBank (writeExcl p k v) = rootBank v := by
  cases v with
  | hole | roSensory => rfl
  | exclLeaf => cases p <;> cases k <;> rfl
  | capNode gb gl bank slots =>
    rw [writeExcl]
    cases stripGuardNibs (guardBitsToNibs gb gl) p with
    | none => rfl
    | some rest => cases rest <;> rfl

/-- Overwriting a reservation at the very same key does not depend on its
intermediate payload. This also covers paths which miss the radix tree. -/
theorem writeExcl_writeExcl (p : NibPath) (intermediate : ExclKind)
    (final : Option ExclKind) (v : UmemView) :
    writeExcl p final (writeExcl p (some intermediate) v) = writeExcl p final v := by
  induction v generalizing p with
  | hole | roSensory => rfl
  | exclLeaf => cases p <;> rfl
  | capNode gb gl bank slots ih =>
    cases hp : stripGuardNibs (guardBitsToNibs gb gl) p with
    | none => simp only [writeExcl, hp]
    | some r =>
      cases r with
      | nil => simp only [writeExcl, hp]
      | cons i rest =>
        simp only [writeExcl, hp]
        apply congrArg (UmemView.capNode gb gl bank)
        funext j
        if same : j = i then
          subst j
          simp only [↓reduceIte]
          exact ih i rest
        else
          simp only [same, ↓reduceIte]

open Aurora.Core.Syntax in
/-- For every successful core fill, releasing the intermediate lease after
slot consumption produces exactly the core's post-fill view. The equality is
structural, so no choice of guard compression is lost in this comparison. -/
theorem fillCoSubUmem_lease {Sig : AlgSig} {posA negB : Ty Sig}
    (v after : UmemView) (ticket : CoSubHole Sig posA negB)
    (plug : negB.denote) (result : posA.denote × negB.denote)
    (h : fillCoSubUmem v ticket plug = some (result, after)) :
    guardedExclAt ticket.slotPath v = some (.soonSlot ticket.slotIdx ticket.gen) ∧
    writeExcl ticket.slotPath none v = after ∧
    writeExcl ticket.slotPath none
      (writeExcl ticket.slotPath (some (.inFlightLease ticket.slotIdx ticket.gen)) v) = after := by
  unfold fillCoSubUmem at h
  split at h
  · rename_i accepted
    simp only [Bool.and_eq_true, beq_iff_eq] at accepted
    have owned := accepted.1
    have consumed := (writeExcl_none _ _ _ owned).trans (Prod.mk.inj (Option.some.inj h)).2
    rw [writeExcl_writeExcl]
    exact ⟨owned, consumed, consumed⟩
  · cases h

/-- A compressed two-nibble guard routes a write past a persistent sibling.
A guard mismatch cannot overwrite that sibling or allocate a new leaf. -/
theorem guardedWrite_witness :
    let v := UmemView.capNode 0xA3 2 7 fun i =>
      if i = 5 then .exclLeaf (.soonSlot 7 1) else .roSensory (u64ToBytes8 40)
    let w := writeExcl [10, 3, 5] (some (.soonSlot 7 2)) v
    guardedExclAt [10, 3, 5] w = some (.soonSlot 7 2) ∧
    guardedSensoryAt [10, 3, 6] w = some (u64ToBytes8 40) ∧
    writeExcl [10, 4, 5] none w = w ∧
    rootBank w = 7 :=
  ⟨rfl, rfl, rfl, rfl⟩

end Aurora.Lithium
