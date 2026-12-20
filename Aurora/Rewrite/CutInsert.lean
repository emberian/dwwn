module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.CutSearch

/-!
# Dominance through frontier merging

Insertion can drop a prefix only in favor of one with identical live
degrees, identical historical peak and no more committed cells. Neither
the future choices nor the peak used in backend pricing change when the
cheaper prefix replaces it.
-/

public section
namespace Aurora.Rewrite.CutDp

open Aurora.Meta.Stage Aurora.Rewrite.CutAssign

/-- Every candidate, including the incoming one, has a representative.
No uniqueness assumption on the old table is needed. -/
theorem insertDpEntry_keeps (e : DpEntry) (table : List DpEntry) (c : DpEntry)
    (hc : c ∈ e :: table) :
    ∃ r ∈ insertDpEntry e table,
      r.frontier = c.frontier ∧ r.maxRaw = c.maxRaw ∧ r.cells ≤ c.cells := by
  induction table with
  | nil => exact ⟨c, hc, rfl, rfl, Nat.le_refl _⟩
  | cons a as ih =>
    rw [insertDpEntry]
    split
    · rename_i h
      obtain ⟨peak, front⟩ := Bool.and_eq_true_iff.mp h
      have hp := beq_iff_eq.mp peak
      have hf := beq_iff_eq.mp front
      split
      · rename_i less
        rcases List.mem_cons.mp hc with rfl | rest
        · exact ⟨c, .head _, rfl, rfl, Nat.le_refl _⟩
        rcases List.mem_cons.mp rest with rfl | tail
        · exact ⟨e, .head _, hf.symm, hp.symm, Nat.le_of_lt less⟩
        · exact ⟨c, .tail _ tail, rfl, rfl, Nat.le_refl _⟩
      · rename_i ge
        rcases List.mem_cons.mp hc with rfl | rest
        · exact ⟨a, .head _, hf, hp, Nat.le_of_not_gt ge⟩
        · exact ⟨c, rest, rfl, rfl, Nat.le_refl _⟩
    · rcases List.mem_cons.mp hc with eq | rest
      · obtain ⟨r, hr, key⟩ := ih (List.mem_cons.mpr (.inl eq))
        exact ⟨r, .tail _ hr, key⟩
      rcases List.mem_cons.mp rest with rfl | tail
      · exact ⟨c, .head _, rfl, rfl, Nat.le_refl _⟩
      · obtain ⟨r, hr, key⟩ := ih (.tail _ tail)
        exact ⟨r, .tail _ hr, key⟩

private theorem insertPrior (e : DpEntry) {table : List DpEntry} {c : DpEntry}
    (h : ∃ r ∈ table, r.frontier = c.frontier ∧ r.maxRaw = c.maxRaw ∧ r.cells ≤ c.cells) :
    ∃ r ∈ insertDpEntry e table,
      r.frontier = c.frontier ∧ r.maxRaw = c.maxRaw ∧ r.cells ≤ c.cells := by
  obtain ⟨r, hr, hf, hp, hc⟩ := h
  obtain ⟨t, ht, tf, tp, tc⟩ := insertDpEntry_keeps e table r (.tail _ hr)
  exact ⟨t, ht, tf.trans hf, tp.trans hp, Nat.le_trans tc hc⟩

variable {R : Type} (nodes : Array (PolNode R)) (lastUse : Array Nat)
    (idx cap : Nat) (nd : PolNode R) (force : Bool)

private theorem keepPrefix (rest : List DpEntry) (c : DpEntry) (seed : List DpEntry)
    (h : ∃ r ∈ seed, r.frontier = c.frontier ∧ r.maxRaw = c.maxRaw ∧ r.cells ≤ c.cells) :
    ∃ r ∈ rest.foldl (dpStep nodes lastUse idx cap nd force) seed,
      r.frontier = c.frontier ∧ r.maxRaw = c.maxRaw ∧ r.cells ≤ c.cells := by
  induction rest generalizing seed with
  | nil => exact h
  | cons a rest ih =>
    rw [List.foldl_cons]
    apply ih
    unfold dpStep
    dsimp only
    split
    · split
      · exact insertPrior _ h
      · split
        · exact insertPrior _ (insertPrior _ h)
        · exact insertPrior _ h
    · exact h

/-- Every legal extension of a reachable prefix is covered after all
siblings are merged, even when it loses the tie on committed cells. -/
theorem dp_step_keeps (table : List DpEntry) (e : DpEntry) (he : e ∈ table)
    (cut : Bool)
    (hc : if force then cut = true else cut = false ∨ 1 < rawDegFromFrontier nodes e.frontier nd.op)
    (ok : cutGateDegree force (rawDegFromFrontier nodes e.frontier nd.op) ≤ cap) :
    let c := extendEntry lastUse idx nd.op force e (rawDegFromFrontier nodes e.frontier nd.op) cut
    ∃ r ∈ table.foldl (dpStep nodes lastUse idx cap nd force) [],
      r.frontier = c.frontier ∧ r.maxRaw = c.maxRaw ∧ r.cells ≤ c.cells := by
  suffices all : ∀ seed : List DpEntry,
      let c := extendEntry lastUse idx nd.op force e (rawDegFromFrontier nodes e.frontier nd.op) cut
      ∃ r ∈ table.foldl (dpStep nodes lastUse idx cap nd force) seed,
        r.frontier = c.frontier ∧ r.maxRaw = c.maxRaw ∧ r.cells ≤ c.cells from all []
  induction table with
  | nil => contradiction
  | cons a rest ih =>
    intro seed
    rw [List.foldl_cons]
    rcases List.mem_cons.mp he with rfl | tail
    · apply keepPrefix
      simp only [dpStep, ok, ↓reduceIte]
      cases force with
      | true =>
        have ht : cut = true := hc
        subst cut
        exact insertDpEntry_keeps _ _ _ (.head _)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
        split
        · cases cut
          · exact insertPrior _ (insertDpEntry_keeps _ _ _ (.head _))
          · exact insertDpEntry_keeps _ _ _ (.head _)
        · rename_i small
          have hf := hc.resolve_right small
          subst cut
          exact insertDpEntry_keeps _ _ _ (.head _)
    · exact ih tail _

end Aurora.Rewrite.CutDp
end
