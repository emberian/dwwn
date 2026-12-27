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
theorem mergeDpEntry_keeps (e : DpEntry) (table : List DpEntry) (c : DpEntry)
    (hc : c ∈ e :: table) :
    ∃ r ∈ mergeDpEntry e table,
      r.frontier = c.frontier ∧ r.maxRaw = c.maxRaw ∧ r.cells ≤ c.cells := by
  induction table with
  | nil => exact ⟨c, hc, rfl, rfl, Nat.le_refl _⟩
  | cons a as ih =>
    rw [mergeDpEntry]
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

private def Represents (c : DpEntry) (xs : List DpEntry) : Prop :=
  ∃ r ∈ xs, r.frontier = c.frontier ∧ r.maxRaw = c.maxRaw ∧ r.cells ≤ c.cells

private theorem insert_keeps (t : DpBuckets) (pos : 0 < t.size) (e c : DpEntry)
    (h : c = e ∨ Represents c (t.getD (dpBucket c t.size) [])) :
    Represents c ((insertDpEntry t e).getD (dpBucket c (insertDpEntry t e).size) []) := by
  have lt : dpBucket c t.size < t.size := Nat.mod_lt _ pos
  simp only [insertDpEntry, Array.size_modify, Array.getD_eq_getD_getElem?,
    Array.getElem?_modify, getElem?_pos t (dpBucket c t.size) lt, Option.getD_some] at h ⊢
  split
  · rcases h with rfl | ⟨r,hr,hf,hp,hc⟩
    · exact mergeDpEntry_keeps _ _ _ (.head _)
    · obtain ⟨u,hu,uf,up,uc⟩ := mergeDpEntry_keeps e _ r (.tail _ hr)
      exact ⟨u, hu, uf.trans hf, up.trans hp, Nat.le_trans uc hc⟩
  · rename_i ne
    exact h.resolve_left (fun eq => ne (congrArg (fun x => dpBucket x t.size) eq.symm))

private theorem fold_keeps (xs : List DpEntry) (t : DpBuckets) (pos : 0 < t.size) (c : DpEntry)
    (h : c ∈ xs ∨ Represents c (t.getD (dpBucket c t.size) [])) :
    Represents c (xs.foldl insertDpEntry t).toList.flatten := by
  induction xs generalizing t with
  | nil =>
    obtain ⟨r,hr,rest⟩ := h.resolve_left (List.not_mem_nil)
    have lt : dpBucket c t.size < t.size := Nat.mod_lt _ pos
    rw [Array.getD_eq_getD_getElem?, getElem?_pos t (dpBucket c t.size) lt,
      Option.getD_some] at hr
    exact ⟨r, List.mem_flatten.mpr ⟨_, Array.getElem_mem_toList lt, hr⟩, rest⟩
  | cons e xs ih =>
    rw [List.foldl_cons]
    apply ih (insertDpEntry t e) (by simpa only [insertDpEntry, Array.size_modify] using pos)
    rcases h with mem | old
    · rcases List.mem_cons.mp mem with eq | tail
      · exact .inr (insert_keeps t pos e c (.inl eq))
      · exact .inl tail
    · exact .inr (insert_keeps t pos e c (.inr old))

private theorem merge_mem {c e : DpEntry} {xs : List DpEntry}
    (h : c ∈ mergeDpEntry e xs) : c = e ∨ c ∈ xs := by
  induction xs with
  | nil => exact List.mem_cons.mp h
  | cons a xs ih =>
    rw [mergeDpEntry] at h
    split at h
    · split at h
      · rcases List.mem_cons.mp h with eq | rest
        · exact .inl eq
        · exact .inr (.tail _ rest)
      · exact .inr h
    · rcases List.mem_cons.mp h with eq | rest
      · exact .inr (List.mem_cons.mpr (.inl eq))
      · exact (ih rest).imp_right (.tail _)

private theorem insert_mem {c e : DpEntry} {t : DpBuckets}
    (h : c ∈ (insertDpEntry t e).toList.flatten) : c = e ∨ c ∈ t.toList.flatten := by
  obtain ⟨xs,hxs,hc⟩ := List.mem_flatten.mp h
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hxs
  simp only [insertDpEntry, Array.getElem?_toList, Array.getElem?_modify] at hi
  have prior {ys : List DpEntry} (hy : t[i]? = some ys) (h : c ∈ ys) :
      c ∈ t.toList.flatten :=
    List.mem_flatten.mpr ⟨ys, List.mem_iff_getElem?.mpr ⟨i, Array.getElem?_toList.trans hy⟩, h⟩
  split at hi
  · obtain ⟨ys,hy,rfl⟩ := Option.map_eq_some_iff.mp hi
    exact (merge_mem hc).imp_right (prior hy)
  · exact .inr (prior hi hc)

private theorem coalesce_mem {c : DpEntry} {xs : List DpEntry}
    (h : c ∈ coalesceDp xs) : c ∈ xs := by
  suffices go : ∀ t : DpBuckets, c ∈ (xs.foldl insertDpEntry t).toList.flatten →
      c ∈ xs ∨ c ∈ t.toList.flatten by
    rcases go _ h with mem | bad
    · exact mem
    · obtain ⟨ys,hys,hc⟩ := List.mem_flatten.mp bad
      simp only [Array.toList_replicate, List.mem_replicate] at hys
      rw [hys.2] at hc
      contradiction
  clear h
  induction xs with
  | nil => exact fun _ h => .inr h
  | cons e xs ih =>
    intro t h
    rw [List.foldl_cons] at h
    rcases ih _ h with mem | old
    · exact .inl (.tail _ mem)
    · rcases insert_mem old with rfl | prior
      · exact .inl (.head _)
      · exact .inr prior

variable {R : Type} (nodes : Array (PolNode R)) (lastUse : Array Nat)
    (idx cap : Nat) (nd : PolNode R) (force : Bool)

/-- Every legal extension of a reachable prefix is covered after all
siblings are merged, even when it loses the tie on committed cells. -/
theorem dp_step_keeps (table : List DpEntry) (e : DpEntry) (he : e ∈ table)
    (cut : Bool)
    (hc : if force then cut = true else cut = false ∨ 1 < rawDegFromFrontier nodes e.frontier nd.op)
    (ok : cutGateDegree force (rawDegFromFrontier nodes e.frontier nd.op) ≤ cap) :
    let c := extendEntry lastUse idx nd.op force e (rawDegFromFrontier nodes e.frontier nd.op) cut
    ∃ r ∈ dpLayer nodes lastUse idx cap nd force table,
      r.frontier = c.frontier ∧ r.maxRaw = c.maxRaw ∧ r.cells ≤ c.cells := by
  intro c
  apply fold_keeps _ _ (by simp)
  refine .inl (List.mem_flatMap.mpr ⟨e,he,?_⟩)
  simp only [dpStep, ok, ↓reduceIte, c]
  cases force with
  | true =>
    have ht : cut = true := hc
    subst cut
    exact .head _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
    split
    · cases cut
      · exact .head _
      · exact .tail _ (.head _)
    · rename_i small
      rw [hc.resolve_right small]
      exact .head _

/-- Merging cannot invent a prefix. The retained mask is an actual
extension, and the degree bound applies to its own choice of cut. -/
theorem dp_step_origin (table : List DpEntry) (r : DpEntry)
    (hr : r ∈ dpLayer nodes lastUse idx cap nd force table) :
    ∃ e ∈ table, ∃ b : Bool,
      let raw := rawDegFromFrontier nodes e.frontier nd.op
      r = extendEntry lastUse idx nd.op force e raw b ∧
      (force = true → b = true) ∧ (b = true → force = true ∨ 1 < raw) ∧
      cutGateDegree b raw ≤ cap := by
  obtain ⟨e,he,branch⟩ := List.mem_flatMap.mp (coalesce_mem hr)
  refine ⟨e,he,?_⟩
  simp only [dpStep] at branch
  split at branch
  · rename_i ok
    cases force with
    | true => exact ⟨true,List.mem_singleton.mp branch, id, fun _ => .inl rfl,ok⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at branch
      split at branch
      · rename_i big
        rcases List.mem_cons.mp branch with first | second
        · exact ⟨false,first,id,fun h => Bool.noConfusion h,ok⟩
        · refine ⟨true,List.mem_singleton.mp second,fun _ => rfl,fun _ => .inr big,?_⟩
          exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_of_lt big) ok,ok⟩
      · exact ⟨false,List.mem_singleton.mp branch,id,fun h => Bool.noConfusion h,ok⟩
  · contradiction

end Aurora.Rewrite.CutDp
end
