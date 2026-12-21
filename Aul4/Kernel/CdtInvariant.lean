module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aul4.Kernel.IpcMcsAndCdt

public section
namespace Aul4

/-- A cached path must be justified by actual untyped parents in the table.
Every link descends into an interval contained in the preceding parent. -/
inductive CdtLineage (root : Nat) (t : CapTable) : UntypedChild → Prop where
  | direct {c : UntypedChild} (atRoot : c.parentId = root) (path : c.ancestors = []) :
      CdtLineage root t c
  | nested {p c : UntypedChild} (above : CdtLineage root t p)
      (live : p ∈ t) (untyped : p.isUntyped = true) (id : p.childId = c.parentId)
      (path : c.ancestors = p.path) (lo : p.range.base ≤ c.range.base)
      (hi : c.range.base + c.range.size ≤ p.range.base + p.range.size) :
      CdtLineage root t c

private theorem CdtLineage.extend {root : Nat} {t : CapTable} {c : UntypedChild}
    (link : CdtLineage root t c) (entry : UntypedChild) : CdtLineage root (entry :: t) c := by
  induction link with
  | direct atRoot path => exact .direct atRoot path
  | nested _ live untyped id path lo hi ih =>
    exact .nested ih (.tail entry live) untyped id path lo hi

/-- The cursor describes exactly the directly allocated siblings in the live table.
Nested allocations are descendants of these siblings. They may share a range
with an ancestor, and must disappear when that ancestor is revoked. -/
structure CdtInvariant (u : UntypedCap) (t : CapTable) : Prop where
  wf : UntypedWellFormed u
  direct : u.children = t.filter (fun c => c.parentId == u.capId)
  covers : CdtCovers u t
  rootFresh : ∀ c ∈ t, c.childId ≠ u.capId
  unique : t.Pairwise (fun a b => a.childId ≠ b.childId)
  siblings : t.Pairwise (fun a b => a.parentId = b.parentId → a.range.Disjoint b.range)
  below : ∀ c ∈ t, u.capId ∈ c.path →
    0 < c.range.size ∧ u.baseAddr ≤ c.range.base ∧
    c.range.base + c.range.size ≤ u.limitAddr ∧ CdtLineage u.capId t c

theorem sampleRoot_invariant : CdtInvariant sampleRoot [] :=
  ⟨⟨Nat.le_refl _, by decide, (fun _ h => by cases h), List.Pairwise.nil⟩, rfl,
    (fun _ h => by cases h), (fun _ h => by cases h), .nil, .nil, fun _ h => by cases h⟩

namespace CdtInvariant

private theorem mark_stable (mark : Nat) (cs : List UntypedChild)
    (bounds : ∀ c ∈ cs, c.range.base + c.range.size ≤ mark) :
    cs.foldl (fun a c => max a (c.range.base + c.range.size)) mark = mark := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons, Nat.max_eq_left (bounds c (.head _))]
    exact ih (fun x hx => bounds x (.tail c hx))

/-- Flagging a freshly allocated direct child as an untyped object does not
change its physical footprint or place in the derivation tree. -/
private theorem with_kind (u : UntypedCap) (c : UntypedChild) (sub : Bool)
    (h : UntypedWellFormed { u with children := c :: u.children }) :
    UntypedWellFormed { u with children := { c with isUntyped := sub } :: u.children } := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | old
    · exact h.2.2.1 c (.head _)
    · exact h.2.2.1 x (.tail c old)
  · obtain ⟨head, tail⟩ := List.pairwise_cons.mp h.2.2.2
    exact List.Pairwise.cons (fun x hx => head x hx) tail

private theorem mark_dominates (start : Nat) (cs : List UntypedChild) :
    let mark := cs.foldl (fun a c => max a (c.range.base + c.range.size)) start
    start ≤ mark ∧ ∀ c ∈ cs, c.range.base + c.range.size ≤ mark := by
  induction cs generalizing start with
  | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | cons c cs ih =>
    obtain ⟨incr, bounds⟩ := ih (max start (c.range.base + c.range.size))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) incr, ?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | old
    · exact Nat.le_trans (Nat.le_max_right _ _) incr
    · exact bounds d old

/-- Publication checks the metadata of the new entry against the prior table.
Existing paths remain valid when that entry is installed. -/
private structure Publication (u : UntypedCap) (t : CapTable) (entry : UntypedChild) : Prop where
  fresh : entry.childId ≠ u.capId
  unused : ∀ c ∈ t, entry.childId ≠ c.childId
  after : ∀ c ∈ t, entry.parentId = c.parentId → c.range.base + c.range.size ≤ entry.range.base
  positive : 0 < entry.range.size
  lo : u.baseAddr ≤ entry.range.base
  hi : entry.range.base + entry.range.size ≤ u.limitAddr
  lineage : CdtLineage u.capId t entry

private theorem publish_carve {u next : UntypedCap} {t : CapTable} {entry : UntypedChild}
    {parent child size : Nat} {sub : Bool} (h : CdtInvariant u t)
    (hr : carveInTable t u parent child size sub = some (next,entry)) :
    Publication u t entry ∧ UntypedWellFormed { u with
      watermark := if parent = u.capId then next.watermark else u.watermark
      children := (entry :: t).filter (fun c => c.parentId == u.capId) } := by
  simp only [carveInTable, bind, Option.bind_eq_some_iff] at hr
  obtain ⟨_, fresh, hr⟩ := hr
  simp [guard] at fresh
  by_cases hp : parent = u.capId
  · subst parent
    have hm := mark_stable u.watermark u.children (fun c hc => (h.wf.2.2.1 c hc).2.2)
    simp only [↓reduceIte, ← h.direct, hm, Option.bind_some, Option.bind_eq_some_iff] at hr
    obtain ⟨⟨cursor, carved⟩, alloc, eq⟩ := hr
    cases eq
    have wf := (retypeUntyped_produces_disjoint_child_ranges u cursor carved child size h.wf alloc).1
    unfold retypeUntyped at alloc
    split at alloc
    · rename_i ok
      cases alloc
      refine ⟨⟨fresh.1, (fun c hc => Ne.symm (fresh.2 c hc)), ?_, ok.1,
          h.wf.1, ok.2, .direct rfl rfl⟩, ?_⟩
      · intro c hc he
        have mem : c ∈ u.children := h.direct.symm ▸
          List.mem_filter.mpr ⟨hc, beq_iff_eq.mpr he.symm⟩
        exact (h.wf.2.2.1 c mem).2.2
      simp only [List.filter_cons, beq_iff_eq, ↓reduceIte, ← h.direct]
      exact with_kind { u with watermark := u.watermark + size }
        ⟨child, u.capId, ⟨u.watermark, size⟩, [], false⟩ sub wf
    · cases alloc
  · simp only [ite_eq_right hp, Option.bind_some, Option.bind_eq_some_iff] at hr
    obtain ⟨p, found, ⟨cursor, carved⟩, alloc, eq⟩ := hr
    cases eq
    unfold retypeUntyped at alloc
    split at alloc
    · rename_i ok
      cases alloc
      have live := List.mem_of_find?_eq_some found
      have info := List.find?_some found
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at info
      obtain ⟨_, lo, hi, above⟩ := h.below p live info.2
      have bounds := mark_dominates p.range.base (t.filter fun c => c.parentId == parent)
      refine ⟨⟨fresh.1, (fun c hc => Ne.symm (fresh.2 c hc)), ?_, ok.1,
          Nat.le_trans lo bounds.1, Nat.le_trans ok.2 hi,
          .nested above live info.1.2 info.1.1 rfl bounds.1 ok.2⟩, ?_⟩
      · intro c hc he
        exact bounds.2 c (List.mem_filter.mpr ⟨hc, beq_iff_eq.mpr he.symm⟩)
      simp only [List.filter_cons, beq_iff_eq, hp, ↓reduceIte, ← h.direct]
      exact h.wf
    · cases alloc

/-- Retyping through a nested untyped preserves the root cursor, while a
direct allocation advances it and extends its list of disjoint siblings. -/
theorem retype {u v : UntypedCap} {t t' : CapTable} {parent child size : Nat} {sub : Bool}
    (h : CdtInvariant u t) (hr : retypeInTable t u parent child size sub = some (v,t')) :
    CdtInvariant v t' := by
  have covers := retypeInTable_preserves_coverage u v t t' parent child size sub h.covers hr
  unfold retypeInTable at hr
  split at hr
  · cases hr
  · rename_i next entry hc
    split at hr
    · cases hr
      obtain ⟨pub, wf⟩ := publish_carve h hc
      refine ⟨wf, rfl, covers, ?_, .cons pub.unused h.unique,
        .cons (fun c hm he => Or.inr (pub.after c hm he)) h.siblings, ?_⟩
      · intro c hm
        rcases List.mem_cons.mp hm with rfl | old
        · exact pub.fresh
        · exact h.rootFresh c old
      · intro c hm path
        rcases List.mem_cons.mp hm with rfl | old
        · exact ⟨pub.positive, pub.lo, pub.hi, pub.lineage.extend _⟩
        · obtain ⟨positive, lo, hi, link⟩ := h.below c old path
          exact ⟨positive, lo, hi, link.extend _⟩
    · cases hr

/-- The empty cursor can be reused because every surviving table entry is
outside the revoked root and none of its direct children remain installed. -/
theorem revoke {u : UntypedCap} {t : CapTable} (h : CdtInvariant u t) :
    CdtInvariant (revokeUntyped u t).1 (revokeUntyped u t).2 := by
  refine ⟨(revokeUntypedChildren_restores_full_capacity u h.wf).1, ?_, ?_, ?_,
    h.unique.filter _, h.siblings.filter _, ?_⟩
  · apply Eq.symm
    apply List.filter_eq_nil_iff.mpr
    intro c hc hp
    have hp' : c.parentId = u.capId := beq_iff_eq.mp hp
    apply ((revokeUntyped_removes_descendants u t c).mp hc).2
    rw [UntypedChild.path, hp']
    exact .head _
  · exact fun c hc _ => revokeUntyped_no_live_overlap u t h.covers c hc
  · exact fun c hc => h.rootFresh c ((revokeUntyped_removes_descendants u t c).mp hc).1
  · exact fun c hc path => False.elim (((revokeUntyped_removes_descendants u t c).mp hc).2 path)

private theorem filter_filter_of_imp {α : Type} (p q : α → Bool) (l : List α)
    (imp : ∀ a ∈ l, p a = true → q a = true) : (l.filter q).filter p = l.filter p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have tail := ih (fun b hb => imp b (.tail a hb))
    by_cases hp : p a = true
    · have hq := imp a (.head l) hp
      simp [hq, hp, tail]
    · by_cases hq : q a = true
      · simp [hq, hp, tail]
      · simp [hq, hp, tail]

private theorem lineage_restrict {root p : Nat} {t : CapTable} {c : UntypedChild}
    (link : CdtLineage root t c) (out : p ∉ c.path) :
    CdtLineage root (t.filter fun c => !c.path.contains p) c := by
  induction link with
  | direct atRoot path => exact .direct atRoot path
  | @nested q c _ live untyped id path lo hi ih =>
    have inner : p ∉ q.path := fun mem => out (by
      rw [UntypedChild.path, path]
      exact .tail _ mem)
    refine .nested (ih inner) ?_ untyped id path lo hi
    apply List.mem_filter.mpr
    refine ⟨live, ?_⟩
    simpa [List.contains_iff_mem] using inner

/-- Revoking a nested untyped region removes exactly the entries whose cached
path passes through it. The boot cursor and every entry outside the region are
untouched, and the invariant of the boot region still holds. -/
theorem revokeNested {u : UntypedCap} {t : CapTable} (h : CdtInvariant u t) (p : Nat)
    (ne : p ≠ u.capId) :
    CdtInvariant u (t.filter fun c => !c.path.contains p) := by
  have sub : ∀ c, c ∈ t.filter (fun c => !c.path.contains p) → c ∈ t ∧ p ∉ c.path := by
    intro c hc
    obtain ⟨mem, keep⟩ := List.mem_filter.mp hc
    exact ⟨mem, by simpa [List.contains_iff_mem] using keep⟩
  refine ⟨h.wf, ?_, ?_, ?_, h.unique.filter _, h.siblings.filter _, ?_⟩
  · rw [h.direct]
    apply Eq.symm
    apply filter_filter_of_imp
    intro c hc hp
    have parent : c.parentId = u.capId := beq_iff_eq.mp hp
    have under : u.capId ∈ c.path := by
      rw [UntypedChild.path, parent]
      exact .head _
    have link := (h.below c hc under).2.2.2
    have clean : c.ancestors = [] := by
      cases link with
      | direct _ path => exact path
      | nested _ live _ id _ _ _ =>
        exact absurd (id.trans parent) (h.rootFresh _ live)
    have : p ∉ c.path := by
      rw [UntypedChild.path, parent, clean]
      intro mem
      rcases List.mem_cons.mp mem with eq | bad
      · exact ne eq
      · cases bad
    simpa [List.contains_iff_mem] using this
  · exact fun c hc out => h.covers c (sub c hc).1 out
  · exact fun c hc => h.rootFresh c (sub c hc).1
  · intro c hc under
    obtain ⟨mem, out⟩ := sub c hc
    obtain ⟨positive, lo, hi, link⟩ := h.below c mem under
    exact ⟨positive, lo, hi, lineage_restrict link out⟩

/-- A nested allocation may use its untyped parent's entire physical range. -/
theorem nested_witness :
    let parent : UntypedChild := ⟨2,1,⟨0,32⟩,[],true⟩
    let leaf : UntypedChild := ⟨3,2,⟨0,32⟩,[1],false⟩
    let u := { sampleRoot with watermark := 32, children := [parent] }
    CdtInvariant u [leaf,parent] ∧ CdtLineage 1 [leaf,parent] leaf := by
  intro parent leaf u
  have first : CdtInvariant u [parent] :=
    sampleRoot_invariant.retype (parent := 1) (child := 2) (size := 32) (sub := true) rfl
  have second : CdtInvariant u [leaf,parent] :=
    first.retype (parent := 2) (child := 3) (size := 32) (sub := false) rfl
  exact ⟨second, (second.below leaf (.head _) (.tail _ (.head _))).2.2.2⟩

/-- An invented ancestor list cannot authorize a detached untyped object,
even when its bytes lie entirely within the root. -/
theorem orphan_rejected (base : Nat) :
    ¬ CdtInvariant sampleRoot [⟨8,7,⟨base,4096⟩,[1],true⟩] := by
  intro bad
  have link := (bad.below _ (.head _) (.tail _ (.head _))).2.2.2
  cases link with
  | direct atRoot => cases atRoot
  | nested _ live _ id =>
    rw [List.mem_singleton] at live
    subst_vars
    cases id

end CdtInvariant

/-- Remove everything carved below region `p`. Revoking the boot region also
resets its cursor; a nested region computes its cursor from the table. -/
@[expose] def revokeRegion (u : UntypedCap) (table : CapTable) (p : Nat) : UntypedCap × CapTable :=
  if p = u.capId then revokeUntyped u table
  else (u, table.filter fun c => !c.path.contains p)

theorem CdtInvariant.revokeRegion {u : UntypedCap} {t : CapTable} (h : CdtInvariant u t)
    (p : Nat) : CdtInvariant (Aul4.revokeRegion u t p).1 (Aul4.revokeRegion u t p).2 := by
  unfold Aul4.revokeRegion
  split
  · exact h.revoke
  · rename_i ne
    exact h.revokeNested p ne

/-- An entry survives revocation of `p` exactly when its path avoids `p`. -/
theorem revokeRegion_mem (u : UntypedCap) (t : CapTable) (p : Nat) (c : UntypedChild) :
    c ∈ (revokeRegion u t p).2 ↔ c ∈ t ∧ p ∉ c.path := by
  unfold revokeRegion
  split
  · rename_i eq
    subst eq
    exact revokeUntyped_removes_descendants u t c
  · simp

end Aul4
end
