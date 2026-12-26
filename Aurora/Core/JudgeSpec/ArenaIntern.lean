module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec.ArenaView

/-!
# Sharing-preserving checked interning

Word projection substitutes pointers to earlier terms. Count the occurrences
required by the original admission check, then build the same arena in
left-to-right postorder. Both traversals use addresses only as hints. Every
hit checks structural equality, and only the verified answer can escape.
-/

public section
namespace Aurora.Core.ABT.HomoiconicArena
open Aurora.Core.Judge (sharedChildEq)

private abbrev Exact {α : Type} (x : α) := {y : α // y = x}

private theorem uniqueExact {α : Type} (x : α) : Subsingleton (Exact x) :=
  ⟨fun a b => Subtype.ext (a.property.trans b.property.symm)⟩

private abbrev Counts := NatIndex ((t : ABT) × Exact (nodeCount t))

mutual
  private def countTerm {R : Type} [Subsingleton R] (t : ABT) (c : Counts)
      (k : Counts → Exact (nodeCount t) → R) : R :=
    withPtrAddr t (fun addr =>
      let key := addr.toNat
      let hit : Option (Exact (nodeCount t)) :=
        match c[key]? with
        | some e =>
          if he : sharedChildEq e.1 t then
            some ⟨e.2.val, e.2.property.trans (congrArg nodeCount (eq_of_abtEq he))⟩
          else none
        | none => none
      match hit with
      | some n => k c n
      | none =>
        let save := fun (m : Counts) (n : Exact (nodeCount t)) => k (m.insert key ⟨t, n⟩) n
        match t, save with
        | .bvar _, put => put c ⟨1, rfl⟩
        | .node _ xs, put =>
          countKids xs c fun m n => put m ⟨n.val + 1, congrArg Nat.succ n.property⟩)
      (fun _ _ => Subsingleton.elim _ _)
  termination_by structural t

  private def countKids {R : Type} [Subsingleton R] {ks : List Nat} (xs : ScopedKids ks) (c : Counts)
      (k : Counts → Exact (kidsCount xs) → R) : R :=
    match xs, k with
    | .nil, done => done c ⟨0, rfl⟩
    | .cons _ t ts, done =>
      countTerm t c fun m a =>
        countKids ts m fun m' b => done m' ⟨a.val + b.val, by rw [a.property, b.property]; rfl⟩
  termination_by structural xs
end

private def counted (t : ABT) : Exact (nodeCount t) :=
  letI := uniqueExact (nodeCount t)
  countTerm t ∅ fun _ n => n

/-- Count each incoming occurrence even when the child has a cached size. -/
def nodeCountFast (t : ABT) := (counted t).val

@[csimp] theorem nodeCount_csimp : @nodeCount = @nodeCountFast :=
  funext fun t => (counted t).property.symm

/-! ## Replaying an existing handle -/

private theorem replayKids {A : HomoiconicArena} {f : Nat}
    (v : A.Valid)
    (ih : ∀ i t, A.readAt f i = some t → A.internABTWith none t = (A, CamHandle.ofNat i)) :
    ∀ (ks : List Nat) (refs : List (Nat × Nat)) (xs : ScopedKids ks),
      readKids (A.readAt f) ks refs = some xs → A.internKidsWith none xs = (A, refs)
  | [], [], .nil, _ => rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | k :: ks, (b, i) :: refs, xs, h => by
    obtain ⟨rfl, t, ts, ht, hts, rfl⟩ := readKids_cons_eq_some.mp h
    have hi : (CamHandle.ofNat i).toNat = i := by
      exact UInt32.toNat_ofNat_of_lt' (Nat.lt_trans (Nat.lt_trans (readAt_lt ht) v.capacity) (by decide))
    simp only [internKidsWith, Option.map_none, ih i t ht, replayKids v ih ks refs ts hts, hi]

/-- A successful read in a valid arena can be replayed without allocating
any nodes. This also preserves the complete bucket, summary and digest arrays. -/
private theorem replayTerm {A : HomoiconicArena} (v : A.Valid) :
    ∀ f i t, A.readAt f i = some t → A.internABTWith none t = (A, CamHandle.ofNat i) := by
  intro f
  induction f with
  | zero => intro _ _ h; cases h
  | succ f ih =>
    intro i t h
    obtain ⟨nd, slot, reads⟩ := readAt_succ_eq_some.mp h
    have hit : A.internNode24 nd = (A, CamHandle.ofNat i) := by
      have found := (findExactAux_iff A v nd _ i (Nat.le_refl _)).mpr ⟨readAt_lt h, slot⟩
      simp only [internNode24, found]
    cases reads with
    | var => exact hit
    | op op hk =>
      rw [internABTWith, replayKids v ih _ _ _ hk]
      exact hit

private abbrev Handles (A : HomoiconicArena) :=
  {c : NatIndex (ABT × CamHandle) // ∀ (key : Nat) (e : ABT × CamHandle), c[key]? = some e →
    ∃ f, A.readAt f e.2.toNat = some e.1}

private def advance {A B : HomoiconicArena} (c : Handles A) (ext : A.Extends B) : Handles B :=
  ⟨c.val, by
    intro key e h
    obtain ⟨f, hf⟩ := c.property key e h
    exact ⟨f, readAt_extends ext f f _ _ (Nat.le_refl _) hf⟩⟩

private def remember {A : HomoiconicArena} (c : Handles A) (key : Nat) (t : ABT) (h : CamHandle)
    (read : A.uninternABT A.nodes.size h = some t) : Handles A :=
  ⟨c.val.insert key (t, h), by
    intro j e he
    rw [NatIndex.getElem?_insert] at he
    split at he
    · cases Option.some.inj he
      exact ⟨A.nodes.size, read⟩
    · exact c.property j e he⟩

private def reuse {A : HomoiconicArena} (v : A.Valid) (c : Handles A) (key : Nat) (t : ABT) :
    Option { h : CamHandle // A.internABTWith none t = (A, h) } :=
  match found : c.val[key]? with
  | none => none
  | some e =>
    if same : sharedChildEq e.1 t then
      some ⟨e.2, by
        obtain ⟨f, hf⟩ := c.property key e found
        rw [eq_of_abtEq same] at hf
        rw [replayTerm v _ _ _ hf]
        exact congrArg (Prod.mk A) (CamHandle.ext UInt32.ofNat_toNat)⟩
    else none

/-! ## Postorder traversal

Only the continuation's argument contains the cache. Moving it past a
new node needs just the prefix invariant. A successful visit certifies
both the exact interning result and the remaining allocation headroom.
-/

mutual
  private def visitTerm {R : Type} [Subsingleton R] (t : ABT) (A : HomoiconicArena)
      (v : A.Valid) (cap : A.nodes.size + nodeCount t < 2147483648) (c : Handles A)
      (k : ∀ (B : HomoiconicArena) (h : CamHandle), Handles B → B.Valid →
        B.nodes.size ≤ A.nodes.size + nodeCount t → A.internABTWith none t = (B, h) → R) : R :=
    withPtrAddr t (fun addr =>
      let key := addr.toNat
      match reuse v c key t with
      | some hit => k A hit.val c v (Nat.le_add_right _ _) hit.property
      | none =>
        let save := fun (B : HomoiconicArena) (h : CamHandle) (m : Handles B)
            (bound : B.nodes.size ≤ A.nodes.size + nodeCount t)
            (eq : A.internABTWith none t = (B, h)) =>
          have spec := uninternABT_internABT_roundtrip A v t cap
          have ok : B.Valid ∧ B.uninternABT B.nodes.size h = some t := by
            unfold internABT at spec
            rw [eq] at spec
            exact ⟨spec.1, spec.2.1⟩
          k B h (remember m key t h ok.2) ok.1 bound eq
        match t, cap, save with
        | .bvar i, _, put =>
          let n := ArenaNode24.bvar i false
          let r := A.internNode24 n
          put r.1 r.2 (advance c (internNode24_extends A n)) (intern_bounds A n).2 rfl
        | .node op xs, room, put =>
          visitKids xs A v (by rw [nodeCount] at room; omega) c fun B refs m bound eq =>
            let n := ArenaNode24.opNode (.kernel op) refs
            let r := B.internNode24 n
            put r.1 r.2 (advance m (internNode24_extends B n))
              (Nat.le_trans (intern_bounds B n).2 (by rw [nodeCount, ← Nat.add_assoc]; exact Nat.succ_le_succ bound))
              (by rw [internABTWith, eq]))
      (fun _ _ => Subsingleton.elim _ _)
  termination_by structural t

  private def visitKids {R : Type} [Subsingleton R] {ks : List Nat} (xs : ScopedKids ks)
      (A : HomoiconicArena) (v : A.Valid) (cap : A.nodes.size + kidsCount xs < 2147483648)
      (c : Handles A)
      (k : ∀ (B : HomoiconicArena) (refs : List (Nat × Nat)), Handles B →
        B.nodes.size ≤ A.nodes.size + kidsCount xs → A.internKidsWith none xs = (B, refs) → R) : R :=
    match xs, cap, k with
    | .nil, _, done => done A [] c (Nat.le_refl _) rfl
    | .cons n t ts, room, done =>
      visitTerm t A v (by rw [kidsCount] at room; omega) c fun B h m vb bound eq =>
        visitKids ts B vb (by rw [kidsCount] at room; omega) m fun D refs m' bound' eq' =>
          done D ((n, h.toNat) :: refs) m' (by rw [kidsCount]; omega)
            (by simp only [internKidsWith, Option.map_none, eq, eq'])
  termination_by structural xs
end

private def internVerified (A : HomoiconicArena) (t : ABT) (v : A.Valid)
    (cap : A.nodes.size + nodeCount t < 2147483648) : Exact (A.internABT t) :=
  letI := uniqueExact (A.internABT t)
  visitTerm t A v cap ⟨∅, by intro key e h; simp at h⟩ fun B h _ _ _ eq => ⟨(B, h), eq.symm⟩

/-- Empty word arenas and small existing arenas benefit from postorder
memoization. Avoid revalidating a large existing arena for a small term.
Raw invalid states retain the original traversal. -/
def internABTCheckedFast (A : HomoiconicArena) (t : ABT) : Option (HomoiconicArena × CamHandle) :=
  let count := nodeCount t
  if cap : A.nodes.size + count < 2147483648 then
    if ok : A.nodes.size < count && A.checkHomoiconicArenaValid then
      some (internVerified A t ((checkHomoiconicArenaValid_iff A).mp ((Bool.and_eq_true _ _).mp ok).2) cap).val
    else some (A.internABT t)
  else none

@[csimp] theorem internABTChecked_csimp : @internABT? = @internABTCheckedFast := by
  funext A t
  unfold internABT? internABTCheckedFast
  dsimp only
  split
  · rename_i cap
    split
    · rename_i ok
      have v := (checkHomoiconicArenaValid_iff A).mp ((Bool.and_eq_true _ _).mp ok).2
      exact congrArg some (internVerified A t v cap).property.symm
    · rfl
  · rfl

end Aurora.Core.ABT.HomoiconicArena
end
