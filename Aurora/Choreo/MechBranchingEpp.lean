module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public section

namespace Aurora.Choreo

-- Avoid the sparse matcher’s bitset dependency in executable endpoint code.
set_option backward.match.sparseCases false

/-! ## Mech §5.1. Sorted finite branch tables and total process merge. -/

/-- Strictly increasing labels, shared by receive tables and finite networks. -/
structure BranchKeys where
  keys : List Nat
  sorted : keys.Pairwise (· < ·)

namespace BranchKeys

/-- Structural recursion in each list. Consuming the left head invokes the
already-built continuation for the left tail. -/
@[expose] def mergeHead (x : Nat) (xs : List Nat) (next : List Nat → List Nat) :
    List Nat → List Nat
  | [] => x :: xs
  | y :: ys =>
    if x < y then x :: next (y :: ys)
    else if y < x then y :: mergeHead x xs next ys
    else x :: next ys

@[expose] def mergeKeys : List Nat → List Nat → List Nat
  | [] => id
  | x :: xs => mergeHead x xs (mergeKeys xs)

theorem mem_mergeKeys (i : Nat) (xs ys : List Nat) :
    i ∈ mergeKeys xs ys ↔ i ∈ xs ∨ i ∈ ys := by
  induction xs generalizing ys with
  | nil => simp only [mergeKeys, id_eq, List.not_mem_nil, false_or]
  | cons x xs ih =>
    rw [mergeKeys]
    induction ys with
    | nil => simp only [mergeHead, List.not_mem_nil, or_false]
    | cons y ys tail =>
      rw [mergeHead]
      split
      · simp only [List.mem_cons, ih, or_assoc]
      next nx =>
        split
        · simp only [List.mem_cons, tail]
          exact or_left_comm
        next ny =>
          have e := Nat.le_antisymm (Nat.le_of_not_gt ny) (Nat.le_of_not_gt nx)
          subst y
          simp only [List.mem_cons, ih]
          constructor
          · rintro (h|h|h)
            · exact .inl (.inl h)
            · exact .inl (.inr h)
            · exact .inr (.inr h)
          · rintro ((h|h)|(h|h))
            · exact .inl h
            · exact .inr (.inl h)
            · exact .inl h
            · exact .inr (.inr h)

theorem sorted_mergeKeys (xs ys : List Nat)
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·)) :
    (mergeKeys xs ys).Pairwise (· < ·) := by
  induction xs generalizing ys with
  | nil => exact hy
  | cons x xs ih =>
    obtain ⟨left,sl⟩ := List.pairwise_cons.mp hx
    induction ys with
    | nil => exact List.pairwise_cons.mpr ⟨left,sl⟩
    | cons y ys tail =>
      obtain ⟨right,sr⟩ := List.pairwise_cons.mp hy
      rw [mergeKeys, mergeHead]
      split
      next xy =>
        refine List.pairwise_cons.mpr ⟨?_,ih _ sl hy⟩
        intro i hi
        rcases (mem_mergeKeys _ _ _).mp hi with h|h
        · exact left i h
        · rcases List.mem_cons.mp h with rfl|h
          · exact xy
          · exact Nat.lt_trans xy (right i h)
      next nx =>
        split
        next yx =>
          refine List.pairwise_cons.mpr ⟨?_,tail sr⟩
          intro i hi
          rcases (mem_mergeKeys i (x :: xs) ys).mp hi with h|h
          · rcases List.mem_cons.mp h with rfl|h
            · exact yx
            · exact Nat.lt_trans yx (left i h)
          · exact right i h
        next ny =>
          have e := Nat.le_antisymm (Nat.le_of_not_gt ny) (Nat.le_of_not_gt nx)
          subst y
          refine List.pairwise_cons.mpr ⟨?_,ih _ sl sr⟩
          intro i hi
          exact ((mem_mergeKeys i xs ys).mp hi).elim (left i) (right i)

@[expose] def union (a b : BranchKeys) : BranchKeys :=
  ⟨mergeKeys a.keys b.keys, sorted_mergeKeys _ _ a.sorted b.sorted⟩

theorem ext {a b : BranchKeys} (h : ∀ i, i ∈ a.keys ↔ i ∈ b.keys) : a = b := by
  have pa := a.sorted
  have pb := b.sorted
  have perm := (List.perm_ext_iff_of_nodup
    (pa.imp Nat.ne_of_lt) (pb.imp Nat.ne_of_lt)).mpr h
  have eq := perm.eq_of_pairwise (fun _ _ _ _ ab ba => (Nat.lt_asymm ab ba).elim) pa pb
  cases a; cases b; cases eq; rfl

end BranchKeys

/-- Use constructive Nat equality for finite support, independently of
the order typeclass selected for generic list membership. -/
@[expose] def branchMember (i : Nat) : (xs : List Nat) → Decidable (i ∈ xs)
  | [] => isFalse (fun h => nomatch h)
  | x :: xs =>
    if he : i = x then isTrue (he.symm ▸ List.mem_cons_self)
    else
      match branchMember i xs with
      | isTrue h => isTrue (.tail _ h)
      | isFalse h => isFalse fun hi => h ((List.mem_cons.mp hi).resolve_left he)

local instance (priority := high) (i : Nat) (xs : List Nat) : Decidable (i ∈ xs) :=
  branchMember i xs


/-- Evaluate once per key, stopping on failure. The resulting lookup is total on the support. -/
@[expose] def collectBranches {α : Type} (f : Nat → Option α) :
    (xs : List Nat) → Option ((x : Nat) → x ∈ xs → α)
  | [] => some fun _ h => nomatch h
  | x :: xs => do
    let a ← f x
    let tail ← collectBranches f xs
    return fun i hi => if he : i = x then a else tail i ((List.mem_cons.mp hi).resolve_left he)

private theorem collect_spec {α : Type} (f : Nat → Option α) (xs : List Nat)
    (k : (i : Nat) → i ∈ xs → α) :
    collectBranches f xs = some k ↔ ∀ i h, f i = some (k i h) := by
  induction xs with
  | nil =>
    constructor
    · intro i j hj; cases hj
    · intro
      apply congrArg some
      funext i hi; cases hi
  | cons x xs ih =>
    constructor
    · intro eq
      rw [collectBranches] at eq
      cases hx : f x <;> rw [hx] at eq
      · cases eq
      cases ht : collectBranches f xs <;> rw [ht] at eq
      · cases eq
      injection eq with he
      subst k
      intro i hi
      dsimp only
      split
      next h => subst i; exact hx
      next h => exact (ih _).mp ht i ((List.mem_cons.mp hi).resolve_left h)
    · intro all
      have tail := (ih (fun i h => k i (.tail x h))).mpr (fun i h => all i (.tail x h))
      rw [collectBranches, all x (.head _), tail]
      apply congrArg some
      funext i hi
      dsimp only
      split
      next h => subst i; rfl
      next => rfl

/-- A dependent table is a sorted association list with its keys factored out.
This representation makes duplicate labels unrepresentable and gives structural
induction hypotheses for every continuation. -/
inductive BranchLocalProc where
  | endProc
  | actProc (instr : Nat) (cont : BranchLocalProc)
  | ifProc (guard : Nat) (pThen pElse : BranchLocalProc)
  | sendChoice (peer lbl : Nat) (cont : BranchLocalProc)
  | receive (sender : Nat) (labels : BranchKeys)
      (cont : (l : Nat) → l ∈ labels.keys → BranchLocalProc)

namespace BranchLocalProc

@[expose] def branchAt : (bs : List (Nat × BranchLocalProc)) →
    (i : Nat) → i ∈ bs.map Prod.fst → BranchLocalProc
  | [], _, h => nomatch h
  | (l,p) :: bs, i, h =>
    if he : i = l then p else branchAt bs i ((List.mem_cons.mp h).resolve_left he)

@[expose] def recvBranch (sender : Nat) (branches : List (Nat × BranchLocalProc))
    (sorted : (branches.map Prod.fst).Pairwise (· < ·) := by decide) : BranchLocalProc :=
  .receive sender ⟨branches.map Prod.fst, sorted⟩ (branchAt branches)

/-- Fig. 12. Common labels must merge recursively. A label present on only one side
retains that side's continuation. -/
@[expose] def merge : BranchLocalProc → BranchLocalProc → Option BranchLocalProc
  | .endProc, .endProc => some .endProc
  | .actProc u a, .actProc v b =>
    if u = v then (merge a b).map (.actProc u) else none
  | .ifProc u a b, .ifProc v c d =>
    if u = v then (merge a c).bind fun x => (merge b d).map (.ifProc u x) else none
  | .sendChoice u l a, .sendChoice v k b =>
    if u = v ∧ l = k then (merge a b).map (.sendChoice u l) else none
  | .receive u xs f, .receive v ys g =>
    if u = v then
      let entry := fun i =>
        if hx : i ∈ xs.keys then
          if hy : i ∈ ys.keys then merge (f i hx) (g i hy) else some (f i hx)
        else if hy : i ∈ ys.keys then some (g i hy) else none
      (collectBranches entry (xs.union ys).keys).map (.receive u (xs.union ys))
    else none
  | _, _ => none
termination_by structural p _ => p

/-- A successful endpoint can follow the left process with additional receive arms. -/
@[expose] def Included : BranchLocalProc → BranchLocalProc → Prop
  | .endProc, .endProc => True
  | .actProc u p, .actProc v q => u = v ∧ Included p q
  | .ifProc u a b, .ifProc v c d => u = v ∧ Included a c ∧ Included b d
  | .sendChoice u l p, .sendChoice v k q => u = v ∧ l = k ∧ Included p q
  | .receive u xs f, .receive v ys g =>
    u = v ∧ ∀ i (hx : i ∈ xs.keys), ∃ hy : i ∈ ys.keys, Included (f i hx) (g i hy)
  | _, _ => False
termination_by structural p _ => p

theorem included_witness :
    Included (.recvBranch 1 [(2,.endProc)]) (.recvBranch 1 [(2,.endProc),(4,.endProc)]) := by
  refine ⟨rfl, ?_⟩
  intro i hi
  have : i = 2 := List.mem_singleton.mp hi
  subst i
  exact ⟨.head _, by simp [branchAt, Included]⟩

theorem included_refl (p : BranchLocalProc) : Included p p := by
  induction p with
  | receive u xs f ih => exact ⟨rfl, fun i h => ⟨h,ih i h⟩⟩
  | _ => simp_all [Included]

theorem included_antisymm (p q : BranchLocalProc) (h : Included p q) (k : Included q p) :
    p = q := by
  induction p generalizing q with
  | receive u xs f ih =>
    cases q <;> simp only [Included] at h k <;> first | contradiction | skip
    rename_i v ys g
    obtain ⟨rfl,h⟩ := h
    have e : xs = ys := BranchKeys.ext fun i => ⟨fun a => (h i a).elim fun b _ => b,
      fun b => (k.2 i b).elim fun a _ => a⟩
    subst ys
    have fg : f = g := by
      funext i a
      obtain ⟨b,hb⟩ := h i a
      obtain ⟨c,hc⟩ := k.2 i a
      exact ih i a _ hb hc
    rw [fg]
  | _ => cases q <;> simp only [Included] at h k <;> grind

end BranchLocalProc

open BranchLocalProc

@[expose] def mergeProcOpt : Option BranchLocalProc → Option BranchLocalProc → Option BranchLocalProc
  | some p, some q => p.merge q
  | _, _ => none

/-- A test against a concrete upper bound. Failure has no concrete upper bound. -/
@[expose] def Fits (p : Option BranchLocalProc) (t : BranchLocalProc) : Prop :=
  ∃ x, p = some x ∧ Included x t

theorem fits_witness : Fits (some .endProc) .endProc :=
  ⟨_, rfl, included_refl _⟩

private theorem collect_exists {α : Type} (f : Nat → Option α) (xs : List Nat)
    (h : ∀ i ∈ xs, ∃ a, f i = some a) :
    ∃ k, collectBranches f xs = some k := by
  induction xs with
  | nil => exact ⟨_,rfl⟩
  | cons x xs ih =>
    obtain ⟨a,ha⟩ := h x (.head _)
    obtain ⟨k,hk⟩ := ih fun i hi => h i (.tail _ hi)
    rw [collectBranches, ha, hk]
    exact ⟨_, rfl⟩

private theorem fits_table (u v : Nat) (xs ys : BranchKeys)
    (entry : Nat → Option BranchLocalProc) (t : (i : Nat) → i ∈ ys.keys → BranchLocalProc) :
    Fits ((collectBranches entry xs.keys).map (.receive u xs)) (.receive v ys t) ↔
    u = v ∧ ∀ i ∈ xs.keys, ∃ ht : i ∈ ys.keys, Fits (entry i) (t i ht) := by
  constructor
  · rintro ⟨p,hp,inc⟩
    obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp hp
    rw [Included] at inc
    refine ⟨inc.1, ?_⟩
    intro i hi
    obtain ⟨ht,hinc⟩ := inc.2 i hi
    exact ⟨ht,_, (collect_spec entry _ k).mp hk i hi, hinc⟩
  · rintro ⟨rfl,h⟩
    have ok (i) (hi : i ∈ xs.keys) : ∃ a, entry i = some a := by
      obtain ⟨_,a,ha,_⟩ := h i hi
      exact ⟨a,ha⟩
    obtain ⟨k,hk⟩ := collect_exists entry _ ok
    refine ⟨.receive u xs k, by rw [hk]; rfl, ?_⟩
    rw [Included]
    refine ⟨rfl, ?_⟩
    intro i hi
    obtain ⟨ht,a,ha,hinc⟩ := h i hi
    rw [(collect_spec entry _ k).mp hk i hi] at ha
    cases ha
    exact ⟨ht,hinc⟩

private theorem fits_merge_receive (u v w : Nat) (xs ys zs : BranchKeys)
    (f : ∀ i, i ∈ xs.keys → BranchLocalProc) (g : ∀ i, i ∈ ys.keys → BranchLocalProc)
    (t : ∀ i, i ∈ zs.keys → BranchLocalProc)
    (ih : ∀ i hx b d, Fits ((f i hx).merge b) d ↔ Included (f i hx) d ∧ Included b d) :
    Fits ((receive u xs f).merge (receive v ys g)) (receive w zs t) ↔
      Included (receive u xs f) (receive w zs t) ∧ Included (receive v ys g) (receive w zs t) := by
  rw [merge, Included, Included]
  by_cases eq : u = v
  · subst v
    rw [ite_eq_left rfl, fits_table]
    constructor
    · rintro ⟨eq,h⟩
      refine ⟨⟨eq,?_⟩,⟨eq,?_⟩⟩
      · intro i hx
        obtain ⟨ht,hinc⟩ := h i ((BranchKeys.mem_mergeKeys i _ _).mpr (.inl hx))
        refine ⟨ht,?_⟩
        rw [dite_eq_left hx] at hinc
        split at hinc
        · exact ((ih i hx _ _).mp hinc).1
        · simpa only [Fits, Option.some.injEq, exists_eq_left'] using hinc
      · intro i hy
        obtain ⟨ht,hinc⟩ := h i ((BranchKeys.mem_mergeKeys i _ _).mpr (.inr hy))
        refine ⟨ht,?_⟩
        by_cases hx : i ∈ xs.keys
        · rw [dite_eq_left hx, dite_eq_left hy] at hinc
          exact ((ih i hx _ _).mp hinc).2
        · simpa only [dite_eq_right hx, dite_eq_left hy, Fits, Option.some.injEq, exists_eq_left'] using hinc
    · rintro ⟨⟨eq,hf⟩,⟨_,hg⟩⟩
      refine ⟨eq,?_⟩
      intro i hi
      by_cases hx : i ∈ xs.keys
      · obtain ⟨ht,hft⟩ := hf i hx
        refine ⟨ht,?_⟩
        rw [dite_eq_left hx]
        split
        next hy =>
          obtain ⟨_,hgt⟩ := hg i hy
          exact (ih i hx _ _).mpr ⟨hft,hgt⟩
        next => exact ⟨_,rfl,hft⟩
      · have hy := ((BranchKeys.mem_mergeKeys i _ _).mp hi).resolve_left hx
        obtain ⟨ht,hgt⟩ := hg i hy
        rw [dite_eq_right hx, dite_eq_left hy]
        exact ⟨ht,_,rfl,hgt⟩
  · rw [ite_eq_right eq]
    simp only [Fits, reduceCtorEq, false_and, exists_false, false_iff]
    exact fun h => eq (h.1.1.trans h.2.1.symm)

private theorem fits_map {α : Type} (o : Option α) (f : α → BranchLocalProc) (t : BranchLocalProc) :
    Fits (o.map f) t ↔ ∃ a, o = some a ∧ Included (f a) t := by
  cases o <;> simp [Fits]

private theorem fits_bind (o : Option BranchLocalProc)
    (f : BranchLocalProc → Option BranchLocalProc) (t : BranchLocalProc) :
    Fits (o.bind f) t ↔ ∃ a, o = some a ∧ Fits (f a) t := by
  cases o <;> simp [Fits]

private theorem fits_none (t : BranchLocalProc) : ¬ Fits none t := by simp [Fits]

private theorem fits_some (p t : BranchLocalProc) : Fits (some p) t ↔ Included p t := by simp [Fits]

private theorem fits_ite (b : Prop) [Decidable b] (p : Option BranchLocalProc) (t : BranchLocalProc) :
    Fits (if b then p else none) t ↔ b ∧ Fits p t := by split <;> simp_all [fits_none]

private theorem fits_act (u v : Nat) (a : Option BranchLocalProc) (t : BranchLocalProc) :
    Fits (a.map (.actProc u)) (.actProc v t) ↔ u = v ∧ Fits a t := by
  cases a <;> simp [fits_some, fits_none, Included]

private theorem fits_send (u v l k : Nat) (a : Option BranchLocalProc) (t : BranchLocalProc) :
    Fits (a.map (.sendChoice u l)) (.sendChoice v k t) ↔ u = v ∧ l = k ∧ Fits a t := by
  cases a <;> simp [fits_some, fits_none, Included]

private theorem fits_if (u v : Nat) (a b : Option BranchLocalProc) (t s : BranchLocalProc) :
    Fits (a.bind fun x => b.map (.ifProc u x)) (.ifProc v t s) ↔ u = v ∧ Fits a t ∧ Fits b s := by
  cases a <;> cases b <;> simp [fits_some, fits_none, Included]

/-- A concrete upper bound of the merge is exactly a common upper bound.
This includes failed merges, for which there can be no common upper bound. -/
private theorem fits_merge (p q t : BranchLocalProc) :
    Fits (p.merge q) t ↔ Included p t ∧ Included q t := by
  induction p generalizing q t with
  | receive u xs f ih =>
    cases q <;> cases t
    all_goals
      first
      | exact fits_merge_receive _ _ _ _ _ _ _ _ _ ih
      | simp [merge, fits_ite, fits_map, fits_none, Included]
  | endProc => cases q <;> cases t <;> simp [merge, Included, fits_none, fits_some]
  | actProc u a ih =>
    cases q <;> cases t <;>
      simp only [merge, fits_ite, fits_act, ih, Included, fits_none, false_and, and_false] <;>
      first | grind | simp [fits_map, Included]
  | sendChoice u l a ih =>
    cases q <;> cases t <;>
      simp only [merge, fits_ite, fits_send, ih, Included, fits_none, false_and, and_false] <;>
      first | grind | simp [fits_map, Included]
  | ifProc u a b ia ib =>
    cases q <;> cases t <;>
      simp only [merge, fits_ite, fits_if, ia, ib, Included, fits_none, false_and, and_false] <;>
      first | grind | simp [fits_bind, fits_map, Included]

theorem fits_mergeProcOpt (p q : Option BranchLocalProc) (t : BranchLocalProc) :
    Fits (mergeProcOpt p q) t ↔ Fits p t ∧ Fits q t := by
  cases p <;> cases q <;> simp [mergeProcOpt, fits_merge, fits_some, fits_none]

private theorem fits_ext {p q : Option BranchLocalProc}
    (h : ∀ t, Fits p t ↔ Fits q t) : p = q := by
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some b => obtain ⟨_,e,_⟩ := (h b).mpr ⟨b,rfl,included_refl b⟩; cases e
  | some a =>
    obtain ⟨b,rfl,ba⟩ := (h a).mp ⟨a,rfl,included_refl a⟩
    obtain ⟨c,he,ab⟩ := (h b).mpr ⟨b,rfl,included_refl b⟩
    cases he
    exact congrArg some (included_antisymm _ _ ab ba)

theorem mergeProcOpt_idem (p : Option BranchLocalProc) : mergeProcOpt p p = p :=
  fits_ext fun t => by simp only [fits_mergeProcOpt, and_self]

theorem mergeProcOpt_comm (p q : Option BranchLocalProc) : mergeProcOpt p q = mergeProcOpt q p :=
  fits_ext fun t => by simp only [fits_mergeProcOpt, and_comm]

theorem mergeProcOpt_assoc (p q s : Option BranchLocalProc) :
    mergeProcOpt (mergeProcOpt p q) s = mergeProcOpt p (mergeProcOpt q s) :=
  fits_ext fun t => by simp only [fits_mergeProcOpt, and_assoc]

@[expose] def MoreBranches (p q : Option BranchLocalProc) : Prop := mergeProcOpt p q = p

theorem moreBranches_iff (p q : Option BranchLocalProc) :
    MoreBranches p q ↔ mergeProcOpt p q = p := Iff.rfl

theorem MoreBranches.refl (p : Option BranchLocalProc) : MoreBranches p p := mergeProcOpt_idem p

theorem MoreBranches.antisymm {p q : Option BranchLocalProc}
    (h : MoreBranches p q) (k : MoreBranches q p) : p = q :=
  Eq.trans (Eq.symm h) ((mergeProcOpt_comm p q).trans k)

theorem MoreBranches.trans {p q s : Option BranchLocalProc}
    (h : MoreBranches p q) (k : MoreBranches q s) : MoreBranches p s := by
  unfold MoreBranches at *
  calc mergeProcOpt p s = mergeProcOpt (mergeProcOpt p q) s := by rw [h]
       _ = p := by rw [mergeProcOpt_assoc, k, h]

theorem moreBranches_witness : MoreBranches (some (.recvBranch 7 [(1,.endProc),(2,.endProc)]))
    (some (.recvBranch 7 [(2,.endProc)])) := by
  apply fits_ext
  intro t
  rw [fits_mergeProcOpt]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  obtain ⟨_,he,inc⟩ := h
  cases he
  cases t <;> simp only [recvBranch, Included] at inc <;> first | contradiction | skip
  refine ⟨_,rfl,inc.1,?_⟩
  intro i hi
  have : i = 2 := List.mem_singleton.mp hi
  subst i
  exact inc.2 2 (.tail _ (.head _))

/-! ### Finite networks and branching projection (Mech Fig. 13) -/

structure FinNet (α : Type) where
  support : BranchKeys
  atRole : ∀ i, i ∈ support.keys → α

@[expose] def FinNet.get? {α : Type} (n : FinNet α) (i : Nat) : Option α :=
  if h : i ∈ n.support.keys then some (n.atRole i h) else none

@[expose] def tabulateNet {α : Type} (support : BranchKeys) (atRole : Nat → Option α) :
    Option (FinNet α) :=
  (collectBranches atRole support.keys).map (.mk support)

theorem tabulateNet_sound {α : Type} {support : BranchKeys} {f : Nat → Option α}
    {net : FinNet α} (h : tabulateNet support f = some net) :
    net.support = support ∧ ∀ i ∈ support.keys, ∃ a, net.get? i = some a ∧ f i = some a := by
  obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨rfl, fun i hi => ⟨k i hi, ?_, (collect_spec _ _ _).mp hk i hi⟩⟩
  exact dite_eq_left hi

/-- A control choreography. Continuations of tests are inside the arms, so tests can
nest freely. Selection is directed between distinct roles. -/
inductive BranchChoreo where
  | done
  | act (owner instr : Nat) (next : BranchChoreo)
  | select (src dst label : Nat) (distinct : src ≠ dst) (next : BranchChoreo)
  | test (owner guard : Nat) (yes no : BranchChoreo)

inductive BranchEvent where
  | act (owner instr : Nat)
  | select (src dst label : Nat)
  | test (owner guard : Nat) (outcome : Bool)

@[expose] def BranchKeys.singleton (i : Nat) : BranchKeys := ⟨[i], by simp⟩

@[expose] def BranchChoreo.roles : BranchChoreo → BranchKeys
  | .done => ⟨[], by simp⟩
  | .act i _ c => (BranchKeys.singleton i).union c.roles
  | .select i j _ _ c => (BranchKeys.singleton i).union ((BranchKeys.singleton j).union c.roles)
  | .test i _ a b => (BranchKeys.singleton i).union (a.roles.union b.roles)

@[expose] def BranchChoreo.project (role : Nat) : BranchChoreo → Option BranchLocalProc
  | .done => some .endProc
  | .act i u c =>
    if role = i then (c.project role).map (.actProc u) else c.project role
  | .select i j l _ c =>
    if role = i then (c.project role).map (.sendChoice j l)
    else if role = j then (c.project role).map fun p => .recvBranch i [(l,p)] (by simp)
    else c.project role
  | .test i g a b =>
    if role = i then (a.project role).bind fun x => (b.project role).map (.ifProc g x)
    else mergeProcOpt (a.project role) (b.project role)

@[expose] def eppBranching (c : BranchChoreo) : Option (FinNet BranchLocalProc) :=
  tabulateNet c.roles (fun i => c.project i)

/-- Pointwise projectability suffices to construct the finite endpoint network. -/
theorem eppBranching_of_project (c : BranchChoreo)
    (ok : ∀ i, ∃ p, c.project i = some p) : ∃ m, eppBranching c = some m := by
  obtain ⟨k,hk⟩ := collect_exists (fun i => c.project i) c.roles.keys (fun i _ => ok i)
  exact ⟨⟨_,k⟩, by rw [eppBranching, tabulateNet, hk]; rfl⟩

/-- One global event stream per sequence of guard outcomes. A selection produces
one synchronized event for its sender and receiver. -/
@[expose] def BranchChoreo.trace : BranchChoreo → List Bool → List BranchEvent
  | .done, _ => []
  | .act i u c, bs => .act i u :: c.trace bs
  | .select i j l _ c, bs => .select i j l :: c.trace bs
  | .test i g a b, bs =>
    let bit := bs.head?.getD false
    .test i g bit :: (if bit then a.trace bs.tail else b.trace bs.tail)

/-- Endpoint replay consumes exactly the events addressed to this role. Only the
guard owner can take a conditional step. A receiver must have the selected label. -/
@[expose] def replayBranch (role : Nat) : List BranchEvent → BranchLocalProc → Bool
  | [], .endProc => true
  | [], _ => false
  | .act i u :: es, p =>
    if role = i then
      match p with
      | .actProc v k => u == v && replayBranch role es k
      | _ => false
    else replayBranch role es p
  | .select i j l :: es, p =>
    if role = i then
      match p with
      | .sendChoice dst label k => j == dst && l == label && replayBranch role es k
      | _ => false
    else if role = j then
      match p with
      | .receive src xs f =>
        if h : l ∈ xs.keys then i == src && replayBranch role es (f l h) else false
      | _ => false
    else replayBranch role es p
  | .test i g bit :: es, p =>
    if role = i then
      match p with
      | .ifProc v a b => g == v && replayBranch role es (if bit then a else b)
      | _ => false
    else replayBranch role es p

theorem BranchLocalProc.included_trans (p q t : BranchLocalProc)
    (a : Included p q) (b : Included q t) : Included p t := by
  induction p generalizing q t with
  | receive u xs f ih =>
    cases q <;> cases t <;> simp only [Included] at a b ⊢ <;> first | contradiction | skip
    refine ⟨a.1.trans b.1, ?_⟩
    intro i hi
    obtain ⟨hq,aq⟩ := a.2 i hi
    obtain ⟨ht,bt⟩ := b.2 i hq
    exact ⟨ht,ih i hi _ _ aq bt⟩
  | _ => cases q <;> cases t <;> simp only [Included] at a b ⊢ <;> grind

theorem moreBranches_of_fits {p q : BranchLocalProc} (h : Fits (some q) p) :
    MoreBranches (some p) (some q) := by
  apply fits_ext
  intro t
  rw [fits_mergeProcOpt, fits_some, fits_some]
  exact ⟨And.left,fun ht => ⟨ht,included_trans q p t ((fits_some _ _).mp h) ht⟩⟩

/-! ### Single-step EPP soundness for the branching control fragment (Mech §6.1) -/

/-- A single event is shared by every endpoint. Both sides of a selection must
step on that very event. Roles outside the event must stay put. -/
@[expose] def BranchEvent.touches : BranchEvent → Nat → Bool
  | .act i _, r | .test i _ _, r => r == i
  | .select i j _, r => r == i || r == j

inductive EndpointStep : Nat → BranchEvent → BranchLocalProc → BranchLocalProc → Prop where
  | idle {r e p} : BranchEvent.touches e r = false → EndpointStep r e p p
  | act {r u p} : EndpointStep r (.act r u) (.actProc u p) p
  | choose {r g b p q} : EndpointStep r (.test r g b) (.ifProc g p q) (if b then p else q)
  | send {r j l p} : r ≠ j → EndpointStep r (.select r j l) (.sendChoice j l p) p
  | recv {r i l xs f} (h : l ∈ BranchKeys.keys xs) :
    i ≠ r → EndpointStep r (.select i r l) (.receive i xs f) (f l h)

/-- Independent actions may overtake an earlier instruction. A move before
resolution of a test must be possible in both alternatives. -/
inductive ChoreoStep : BranchChoreo → BranchEvent → BranchChoreo → Prop where
  | act {i u c} : ChoreoStep (.act i u c) (.act i u) c
  | select {i j l c} (ne : i ≠ j) : ChoreoStep (.select i j l ne c) (.select i j l) c
  | test {i g a b} (bit : Bool) :
    ChoreoStep (.test i g a b) (.test i g bit) (if bit then a else b)
  | delayAct {i u c d e} : BranchEvent.touches e i = false → ChoreoStep c e d →
    ChoreoStep (.act i u c) e (.act i u d)
  | delaySelect {i j l c d e} {ne : i ≠ j} :
    BranchEvent.touches e i = false → BranchEvent.touches e j = false → ChoreoStep c e d →
    ChoreoStep (.select i j l ne c) e (.select i j l ne d)
  | delayTest {i g a b c d e} : BranchEvent.touches e i = false →
    ChoreoStep a e c → ChoreoStep b e d → ChoreoStep (.test i g a b) e (.test i g c d)

theorem endpointStep_witness : EndpointStep 0 (.select 0 1 3) (.sendChoice 1 3 .endProc) .endProc :=
  .send (by decide)

theorem choreoStep_witness : ChoreoStep (.act 1 2 .done) (.act 1 2) .done := .act

private theorem fits_act_inv {u : Nat} {p : Option BranchLocalProc} {t : BranchLocalProc}
    (h : Fits (p.map (.actProc u)) t) : ∃ q, t = .actProc u q ∧ Fits p q := by
  cases t <;> simp [fits_map, Included] at h
  obtain ⟨a,ha,rfl,inc⟩ := h
  exact ⟨_,rfl,a,ha,inc⟩

private theorem fits_send_inv {u l : Nat} {p : Option BranchLocalProc} {t : BranchLocalProc}
    (h : Fits (p.map (.sendChoice u l)) t) : ∃ q, t = .sendChoice u l q ∧ Fits p q := by
  cases t <;> simp [fits_map, Included] at h
  obtain ⟨a,ha,rfl,rfl,inc⟩ := h
  exact ⟨_,rfl,a,ha,inc⟩

private theorem fits_recv_inv {u l : Nat} {p : Option BranchLocalProc} {t : BranchLocalProc}
    (h : Fits (p.map fun x => recvBranch u [(l,x)] (by simp)) t) :
    ∃ (xs : BranchKeys) (f : ∀ i, i ∈ xs.keys → BranchLocalProc) (hl : l ∈ xs.keys),
      t = .receive u xs f ∧ Fits p (f l hl) := by
  obtain ⟨a,ha,inc⟩ := (fits_map _ _ _).mp h
  cases t <;> simp only [recvBranch, Included] at inc <;> first | contradiction | skip
  obtain ⟨rfl,rest⟩ := inc
  obtain ⟨hit,sub⟩ := rest l (.head _)
  exact ⟨_,_,hit,rfl,a,ha,by simpa [branchAt] using sub⟩

private theorem fits_if_inv {g : Nat} {a b : Option BranchLocalProc} {t : BranchLocalProc}
    (h : Fits (a.bind fun x => b.map (.ifProc g x)) t) :
    ∃ p q, t = .ifProc g p q ∧ Fits a p ∧ Fits b q := by
  obtain ⟨x,hx,hb⟩ := (fits_bind _ _ _).mp h
  obtain ⟨y,hy,inc⟩ := (fits_map _ _ _).mp hb
  cases t <;> simp only [Included] at inc <;> first | contradiction | skip
  obtain ⟨rfl,ix,iy⟩ := inc
  exact ⟨_,_,rfl,⟨x,hx,ix⟩,⟨y,hy,iy⟩⟩

/-- Inversion only needs the projections of the roles participating in this move. -/
private theorem prescribe_step (c : BranchChoreo) (e : BranchEvent)
    (n n' : Nat → BranchLocalProc) (moves : ∀ r, EndpointStep r e (n r) (n' r))
    (fit : ∀ r, e.touches r = true → Fits (c.project r) (n r)) :
    ∃ d, ChoreoStep c e d := by
  induction c with
  | done =>
    have stuck (r) (hr : e.touches r = true) : False := by
      have h := fit r hr
      have eq : n r = .endProc := by
        cases hn : n r <;> simp [BranchChoreo.project, hn, fits_some, Included] at h ⊢
      have m := moves r
      generalize n' r = result at m
      rw [eq] at m
      cases m with | idle h => rw [h] at hr; cases hr
    cases e with
    | act i _ | test i _ _ | select i _ _ => exact (stuck i (by simp [BranchEvent.touches])).elim
  | act i u c ih =>
    cases hi : e.touches i with
    | false =>
      obtain ⟨d,hd⟩ := ih fun r hr => by
        have ne : r ≠ i := by intro eq; subst r; simp [hi] at hr
        simpa only [BranchChoreo.project, ite_eq_right ne] using fit r hr
      exact ⟨_,.delayAct hi hd⟩
    | true =>
      have h := fit i hi
      rw [BranchChoreo.project, ite_eq_left rfl] at h
      obtain ⟨q,hq,_⟩ := fits_act_inv h
      have m := moves i
      generalize n' i = result at m
      rw [hq] at m
      cases m with
      | idle no => simp [hi] at no
      | act => exact ⟨_,.act⟩
  | select i j l ne c ih =>
    cases hi : e.touches i with
    | true =>
      have h := fit i hi
      rw [BranchChoreo.project, ite_eq_left rfl] at h
      obtain ⟨q,hq,_⟩ := fits_send_inv h
      have m := moves i
      generalize n' i = result at m
      rw [hq] at m
      cases m with
      | idle no => simp [hi] at no
      | send => exact ⟨_,.select ne⟩
    | false =>
      cases hj : e.touches j with
      | true =>
        have h := fit j hj
        rw [BranchChoreo.project, ite_eq_right (Ne.symm ne), ite_eq_left rfl] at h
        obtain ⟨xs,f,hl,hq,_⟩ := fits_recv_inv h
        have m := moves j
        generalize n' j = result at m
        rw [hq] at m
        cases m with
        | idle no => simp [hj] at no
        | recv => simp [BranchEvent.touches] at hi
      | false =>
        obtain ⟨d,hd⟩ := ih fun r hr => by
          have ni : r ≠ i := by intro eq; subst r; simp [hi] at hr
          have nj : r ≠ j := by intro eq; subst r; simp [hj] at hr
          simpa only [BranchChoreo.project, ite_eq_right ni, ite_eq_right nj] using fit r hr
        exact ⟨_,.delaySelect hi hj hd⟩
  | test i g a b ia ib =>
    cases hi : e.touches i with
    | true =>
      have h := fit i hi
      rw [BranchChoreo.project, ite_eq_left rfl] at h
      obtain ⟨p,q,hq,_⟩ := fits_if_inv h
      have m := moves i
      generalize n' i = result at m
      rw [hq] at m
      cases m with
      | idle no => simp [hi] at no
      | choose => exact ⟨_,.test _⟩
    | false =>
      have both (r) (hr : e.touches r = true) : Fits (a.project r) (n r) ∧ Fits (b.project r) (n r) := by
        have ne : r ≠ i := by intro eq; subst r; simp [hi] at hr
        simpa only [BranchChoreo.project, ite_eq_right ne, fits_mergeProcOpt] using fit r hr
      obtain ⟨x,hx⟩ := ia fun r hr => (both r hr).1
      obtain ⟨y,hy⟩ := ib fun r hr => (both r hr).2
      exact ⟨_,.delayTest hi hx hy⟩

private theorem idle_eq {r e p q} (no : BranchEvent.touches e r = false)
    (st : EndpointStep r e p q) : p = q := by
  cases st <;> simp [BranchEvent.touches] at no ⊢

private theorem project_after {c d e} (move : ChoreoStep c e d)
    {r p q} (st : EndpointStep r e p q) (h : Fits (c.project r) p) : Fits (d.project r) q := by
  induction move generalizing p q with
  | @act i u c =>
    rw [BranchChoreo.project] at h
    by_cases eq : r = i
    · subst r
      rw [ite_eq_left rfl] at h
      obtain ⟨x,rfl,hx⟩ := fits_act_inv h
      cases st with
      | idle no => simp [BranchEvent.touches] at no
      | act => exact hx
    · rw [ite_eq_right eq] at h
      rwa [← idle_eq (by simp [BranchEvent.touches,eq]) st]
  | @select i j l c ne =>
    rw [BranchChoreo.project] at h
    by_cases si : r = i
    · subst r
      rw [ite_eq_left rfl] at h
      obtain ⟨x,rfl,hx⟩ := fits_send_inv h
      cases st with
      | idle no => simp [BranchEvent.touches] at no
      | send => exact hx
    · rw [ite_eq_right si] at h
      by_cases sj : r = j
      · subst r
        rw [ite_eq_left rfl] at h
        obtain ⟨xs,f,hit,rfl,hx⟩ := fits_recv_inv h
        cases st with
        | idle no => simp [BranchEvent.touches] at no
        | recv => exact hx
      · rw [ite_eq_right sj] at h
        rwa [← idle_eq (by simp [BranchEvent.touches,si,sj]) st]
  | @test i g a b bit =>
    rw [BranchChoreo.project] at h
    by_cases eq : r = i
    · subst r
      rw [ite_eq_left rfl] at h
      obtain ⟨x,y,rfl,hx,hy⟩ := fits_if_inv h
      cases st with
      | idle no => simp [BranchEvent.touches] at no
      | choose => cases bit <;> assumption
    · rw [ite_eq_right eq, fits_mergeProcOpt] at h
      rw [← idle_eq (by simp [BranchEvent.touches,eq]) st]
      cases bit
      · exact h.2
      · exact h.1
  | @delayAct i u a b e no m ih =>
    rw [BranchChoreo.project] at h ⊢
    by_cases eq : r = i
    · subst r
      rw [ite_eq_left rfl] at h ⊢
      obtain ⟨x,hx,inc⟩ := fits_act_inv h
      -- The prefix stays in place, but its continuation also projects after the move.
      rw [← idle_eq no st, hx, fits_act]
      exact ⟨rfl, ih (.idle no) inc⟩
    · rw [ite_eq_right eq] at h ⊢
      exact ih st h
  | @delaySelect i j l a b e ne ni nj m ih =>
    rw [BranchChoreo.project] at h ⊢
    by_cases si : r = i
    · subst r
      rw [ite_eq_left rfl] at h ⊢
      obtain ⟨x,hx,inc⟩ := fits_send_inv h
      rw [← idle_eq ni st, hx, fits_send]
      exact ⟨rfl,rfl,ih (.idle ni) inc⟩
    · rw [ite_eq_right si] at h ⊢
      by_cases sj : r = j
      · subst r
        rw [ite_eq_left rfl] at h ⊢
        obtain ⟨xs,f,hit,hx,inc⟩ := fits_recv_inv h
        rw [← idle_eq nj st, hx, fits_map]
        obtain ⟨p',hp',inc'⟩ := ih (.idle nj) inc
        refine ⟨_,hp',rfl,?_⟩
        intro k hk
        have eq : k = l := List.mem_singleton.mp hk
        subst k
        exact ⟨hit,by simpa [branchAt] using inc'⟩
      · rw [ite_eq_right sj] at h ⊢
        exact ih st h
  | @delayTest i g a b c d e no ma mb ia ib =>
    rw [BranchChoreo.project] at h ⊢
    by_cases eq : r = i
    · subst r
      rw [ite_eq_left rfl] at h ⊢
      obtain ⟨x,y,hxy,hx,hy⟩ := fits_if_inv h
      rw [← idle_eq no st, hxy, fits_if]
      exact ⟨rfl,ia (.idle no) hx,ib (.idle no) hy⟩
    · rw [ite_eq_right eq, fits_mergeProcOpt] at h ⊢
      exact ⟨ia st h.1,ib st h.2⟩

@[expose] def FinNet.endpoint (n : FinNet BranchLocalProc) (i : Nat) : BranchLocalProc :=
  (n.get? i).getD .endProc

private theorem project_outside (c : BranchChoreo) (i : Nat) (h : i ∉ c.roles.keys) :
    c.project i = some .endProc := by
  induction c <;>
    simp only [BranchChoreo.roles, BranchKeys.union, BranchKeys.singleton, BranchKeys.mem_mergeKeys,
      List.mem_singleton, not_or] at h <;>
    simp_all [BranchChoreo.project, mergeProcOpt_idem]

private theorem exactProj {a : BranchChoreo} {net : FinNet BranchLocalProc}
    (ha : eppBranching a = some net) (i : Nat) : a.project i = some (net.endpoint i) := by
  obtain ⟨eq,tab⟩ := tabulateNet_sound ha
  by_cases hi : i ∈ a.roles.keys
  · obtain ⟨p,hp,hproj⟩ := tab i hi
    rw [hproj, FinNet.endpoint, hp]; rfl
  · rw [project_outside a i hi, FinNet.endpoint, FinNet.get?, dite_eq_right (by rw [eq]; exact hi)]
    rfl

private theorem project_residual {c d : BranchChoreo} {e : BranchEvent}
    {n n' : FinNet BranchLocalProc} (hd : ChoreoStep c e d)
    (moves : ∀ i, EndpointStep i e (n.endpoint i) (n'.endpoint i))
    (fit : ∀ i, Fits (c.project i) (n.endpoint i)) :
    ∃ m', eppBranching d = some m' ∧
      ∀ i, MoreBranches (some (n'.endpoint i)) (some (m'.endpoint i)) := by
  have after (i) := project_after hd (moves i) (fit i)
  obtain ⟨k,hk⟩ := collect_exists (fun i => d.project i) d.roles.keys
    (fun i _ => (after i).elim fun p hp => ⟨p,hp.1⟩)
  let m' : FinNet BranchLocalProc := ⟨d.roles,k⟩
  have out : eppBranching d = some m' := by rw [eppBranching,tabulateNet,hk]; rfl
  refine ⟨m',out,?_⟩
  intro i
  have sub := after i
  rw [exactProj out] at sub
  exact moreBranches_of_fits sub

private theorem fits_of_projection {c : BranchChoreo} {m n : FinNet BranchLocalProc}
    (proj : eppBranching c = some m)
    (more : ∀ i, MoreBranches (some (n.endpoint i)) (some (m.endpoint i))) :
    ∀ i, Fits (c.project i) (n.endpoint i) := by
  intro i
  rw [exactProj proj]
  have ok : Fits (mergeProcOpt (some (n.endpoint i)) (some (m.endpoint i))) (n.endpoint i) := by
    rw [show mergeProcOpt (some (n.endpoint i)) (some (m.endpoint i)) = some (n.endpoint i) from more i]
    exact ⟨_,rfl,included_refl _⟩
  exact ((fits_mergeProcOpt _ _ _).mp ok).2

/-- Mech Theorem 6.2 for actions, selections and tests. Any synchronized step
of a network with at least the projected branches is prescribed, even out of
order. The residual network again contains the residual projection. -/
theorem eppBranching_sound {c : BranchChoreo} {m n n' : FinNet BranchLocalProc}
    (proj : eppBranching c = some m) (e : BranchEvent)
    (more : ∀ i, MoreBranches (some (n.endpoint i)) (some (m.endpoint i)))
    (moves : ∀ i, EndpointStep i e (n.endpoint i) (n'.endpoint i)) :
    ∃ d m', ChoreoStep c e d ∧ eppBranching d = some m' ∧
      ∀ i, MoreBranches (some (n'.endpoint i)) (some (m'.endpoint i)) := by
  have fit := fits_of_projection proj more
  obtain ⟨d,hd⟩ := prescribe_step c e _ _ moves (fun i _ => fit i)
  obtain ⟨m',out,rest⟩ := project_residual hd moves fit
  exact ⟨d,m',hd,out,rest⟩

private theorem step_enabled {c d e} (move : ChoreoStep c e d) {r p}
    (fit : Fits (c.project r) p) : ∃ q, EndpointStep r e p q := by
  induction move generalizing p with
  | @act i u c =>
    by_cases eq : r = i
    · subst r
      rw [BranchChoreo.project, ite_eq_left rfl] at fit
      obtain ⟨q,rfl,_⟩ := fits_act_inv fit
      exact ⟨_,.act⟩
    · exact ⟨_,.idle (by simp [BranchEvent.touches,eq])⟩
  | @select i j l c ne =>
    rw [BranchChoreo.project] at fit
    by_cases si : r = i
    · subst r
      rw [ite_eq_left rfl] at fit
      obtain ⟨q,rfl,_⟩ := fits_send_inv fit
      exact ⟨_,.send ne⟩
    · by_cases sj : r = j
      · subst r
        rw [ite_eq_right si, ite_eq_left rfl] at fit
        obtain ⟨xs,f,hit,rfl,_⟩ := fits_recv_inv fit
        exact ⟨_,.recv hit ne⟩
      · exact ⟨_,.idle (by simp [BranchEvent.touches,si,sj])⟩
  | @test i g a b bit =>
    by_cases eq : r = i
    · subst r
      rw [BranchChoreo.project, ite_eq_left rfl] at fit
      obtain ⟨x,y,rfl,_⟩ := fits_if_inv fit
      exact ⟨_,.choose⟩
    · exact ⟨_,.idle (by simp [BranchEvent.touches,eq])⟩
  | @delayAct i u a b e no m ih =>
    by_cases eq : r = i
    · subst r; exact ⟨_,.idle no⟩
    · rw [BranchChoreo.project, ite_eq_right eq] at fit
      exact ih fit
  | @delaySelect i j l a b e ne ni nj m ih =>
    by_cases si : r = i
    · subst r; exact ⟨_,.idle ni⟩
    · by_cases sj : r = j
      · subst r; exact ⟨_,.idle nj⟩
      · rw [BranchChoreo.project, ite_eq_right si, ite_eq_right sj] at fit
        exact ih fit
  | @delayTest i g a b c d e no ma mb ia ib =>
    by_cases eq : r = i
    · subst r; exact ⟨_,.idle no⟩
    · rw [BranchChoreo.project, ite_eq_right eq, fits_mergeProcOpt] at fit
      exact ia fit.1

/-- Finite assembly of a synchronized successor from the local moves. -/
private theorem assemble_steps (m : FinNet BranchLocalProc) (e : BranchEvent)
    (ok : ∀ i, ∃ p, EndpointStep i e (m.endpoint i) p) :
    ∃ n : FinNet BranchLocalProc, ∀ i, EndpointStep i e (m.endpoint i) (n.endpoint i) := by
  have tab (xs : List Nat) : ∃ f : ∀ i, i ∈ xs → BranchLocalProc,
      ∀ i (h : i ∈ xs), EndpointStep i e (m.endpoint i) (f i h) := by
    induction xs with
    | nil => exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    | cons x xs ih =>
      obtain ⟨a,ha⟩ := ok x
      obtain ⟨f,hf⟩ := ih
      refine ⟨fun i hi => if he : i = x then a else f i ((List.mem_cons.mp hi).resolve_left he),?_⟩
      intro i hi
      dsimp only
      split
      · rename_i he
        subst i
        exact ha
      · exact hf i _
  obtain ⟨f,hf⟩ := tab m.support.keys
  refine ⟨⟨m.support,f⟩,fun i => ?_⟩
  by_cases hi : i ∈ m.support.keys
  · simpa only [FinNet.endpoint, FinNet.get?, dite_eq_left hi, Option.getD_some] using hf i hi
  · obtain ⟨p,hp⟩ := ok i
    simp only [FinNet.endpoint, FinNet.get?, dite_eq_right hi, Option.getD_none] at hp ⊢
    cases hp with | idle h => exact .idle h

/-- The forward single-step simulation includes the independent, out-of-order
moves of ChoreoStep. The successor can retain additional receive labels. -/
theorem eppBranching_step_complete {c d : BranchChoreo} {m : FinNet BranchLocalProc}
    {e : BranchEvent} (proj : eppBranching c = some m) (move : ChoreoStep c e d) :
    ∃ n m' : FinNet BranchLocalProc, (∀ i, EndpointStep i e (m.endpoint i) (n.endpoint i)) ∧
      eppBranching d = some m' ∧
      ∀ i, MoreBranches (some (n.endpoint i)) (some (m'.endpoint i)) := by
  have fit (i : Nat) : Fits (c.project i) (m.endpoint i) := by
    rw [exactProj proj]
    exact ⟨_,rfl,included_refl _⟩
  obtain ⟨n,moves⟩ := assemble_steps m e fun i => step_enabled move (fit i)
  obtain ⟨m',hm',more⟩ := project_residual move moves fit
  exact ⟨n,m',moves,hm',more⟩

/-- Every event is a synchronized step of the entire network, with idle
steps at the other roles. Independent events may occur in either order. -/
inductive EndpointReachable (start : FinNet BranchLocalProc) : FinNet BranchLocalProc → Prop where
  | refl : EndpointReachable start start
  | step {n n' : FinNet BranchLocalProc} (e : BranchEvent) :
      EndpointReachable start n →
      (∀ i, EndpointStep i e (n.endpoint i) (n'.endpoint i)) → EndpointReachable start n'

/-- After every finite execution the network is finished or can take a joint step. -/
@[expose] def DeadlockFree (start : FinNet BranchLocalProc) : Prop :=
  ∀ n, EndpointReachable start n →
    (∀ i, n.endpoint i = .endProc) ∨
      ∃ (e : BranchEvent) (n' : FinNet BranchLocalProc),
        ∀ i, EndpointStep i e (n.endpoint i) (n'.endpoint i)

/-- Mech §7.2 for the finite branching fragment. Residual processes may
retain receive alternatives that the residual choreography has discarded. -/
theorem eppBranching_deadlockFree {c : BranchChoreo} {m : FinNet BranchLocalProc}
    (proj : eppBranching c = some m) : DeadlockFree m := by
  intro n reach
  have residual : ∃ d m', eppBranching d = some m' ∧
      ∀ i, MoreBranches (some (n.endpoint i)) (some (m'.endpoint i)) := by
    induction reach with
    | refl => exact ⟨c,m,proj,fun _ => MoreBranches.refl _⟩
    | step e _ moves ih =>
      obtain ⟨_,_,hd,more⟩ := ih
      obtain ⟨d,m',_,pr,le⟩ := eppBranching_sound hd e more moves
      exact ⟨d,m',pr,le⟩
  obtain ⟨d,_,pr,le⟩ := residual
  have fit := fits_of_projection pr le
  have progress : d = .done ∨ ∃ e d', ChoreoStep d e d' := by
    cases d with
    | done => exact .inl rfl
    | act => exact .inr ⟨_,_,.act⟩
    | select _ _ _ ne _ => exact .inr ⟨_,_,.select ne⟩
    | test => exact .inr ⟨_,_,.test true⟩
  rcases progress with done | ⟨e,_,move⟩
  · subst d
    left
    intro i
    have h := (fits_some .endProc _).mp (fit i)
    cases he : n.endpoint i <;> simp [he, Included] at h ⊢
  · exact .inr ⟨e, assemble_steps n e fun i => step_enabled move (fit i)⟩

private theorem project_replay (c : BranchChoreo) (role : Nat) (p : BranchLocalProc)
    (bs : List Bool) (h : Fits (c.project role) p) : replayBranch role (c.trace bs) p = true := by
  induction c generalizing p bs with
  | done =>
    cases p <;> simp [BranchChoreo.project, fits_some, Included, BranchChoreo.trace, replayBranch] at h ⊢
  | act i u c ih =>
    rw [BranchChoreo.project] at h
    by_cases eq : role = i
    · rw [ite_eq_left eq] at h
      obtain ⟨x,rfl,hx⟩ := fits_act_inv h
      simpa [BranchChoreo.trace, replayBranch, eq] using ih x bs hx
    · rw [ite_eq_right eq] at h
      cases p <;> simpa [BranchChoreo.trace, replayBranch, eq] using ih _ bs h
  | select i j l distinct c ih =>
    rw [BranchChoreo.project] at h
    by_cases recv : role = j
    · subst role
      rw [ite_eq_right (Ne.symm distinct), ite_eq_left rfl] at h
      obtain ⟨xs,f,hit,rfl,hx⟩ := fits_recv_inv h
      simpa [BranchChoreo.trace, replayBranch, Ne.symm distinct, hit] using ih _ bs hx
    · by_cases send : role = i
      · rw [ite_eq_left send] at h
        obtain ⟨x,rfl,hx⟩ := fits_send_inv h
        simpa [BranchChoreo.trace, replayBranch, send] using ih x bs hx
      · rw [ite_eq_right send, ite_eq_right recv] at h
        cases p <;> simpa [BranchChoreo.trace, replayBranch, send, recv] using ih _ bs h
  | test i g a b ia ib =>
    rw [BranchChoreo.project] at h
    by_cases eq : role = i
    · rw [ite_eq_left eq] at h
      obtain ⟨x,y,rfl,hx,hy⟩ := fits_if_inv h
      cases bit : bs.head?.getD false
      · simpa [BranchChoreo.trace, replayBranch, eq, bit] using ib y bs.tail hy
      · simpa [BranchChoreo.trace, replayBranch, eq, bit] using ia x bs.tail hx
    · rw [ite_eq_right eq, fits_mergeProcOpt] at h
      cases bit : bs.head?.getD false
      · cases p <;> simpa [BranchChoreo.trace, replayBranch, eq, bit] using ib _ bs.tail h.2
      · cases p <;> simpa [BranchChoreo.trace, replayBranch, eq, bit] using ia _ bs.tail h.1

/-- Successful projection implements every branch trace at every participant,
including roles that learned the choice only through relayed selections. -/
theorem eppBranching_complete {c : BranchChoreo} {net : FinNet BranchLocalProc}
    (h : eppBranching c = some net) :
    net.support = c.roles ∧ ∀ role ∈ c.roles.keys, ∃ p, net.get? role = some p ∧
      ∀ bs, replayBranch role (c.trace bs) p = true := by
  obtain ⟨support,all⟩ := tabulateNet_sound h
  refine ⟨support,?_⟩
  intro role hr
  obtain ⟨p,hp,proj⟩ := all role hr
  exact ⟨p,hp,fun bs => project_replay c role p bs ⟨p,proj,included_refl p⟩⟩

/-- Role 0 tells 1 the outcome. Only 1 tells 2, whose local actions differ. -/
@[expose] def goodKoCChoreo : BranchChoreo :=
  .test 0 9
    (.select 0 1 10 (by decide) (.select 1 2 7 (by decide) (.act 2 41 .done)))
    (.select 0 1 11 (by decide) (.select 1 2 8 (by decide) (.act 2 42 .done)))

/-- Without the relay, role 2 would have to guess which local action to execute. -/
@[expose] def badKoCChoreo : BranchChoreo :=
  .test 0 9
    (.select 0 1 10 (by decide) (.act 2 41 .done))
    (.select 0 1 11 (by decide) (.act 2 42 .done))

/-- Distinct selections need no compatibility assumption on their continuations.
Exhibit a common upper bound, without reducing a dependent finite map. -/
theorem merge_two_selections (sender l k : Nat) (a b : BranchLocalProc) (lt : l < k) :
    ∃ p, mergeProcOpt (some (recvBranch sender [(l,a)] (by simp)))
        (some (recvBranch sender [(k,b)] (by simp))) = some p := by
  let keys : BranchKeys := ⟨[l,k], by simp [lt]⟩
  let t := receive sender keys (fun i _ => if i = l then a else b)
  have h : Fits (mergeProcOpt (some (recvBranch sender [(l,a)] (by simp)))
      (some (recvBranch sender [(k,b)] (by simp)))) t := by
    rw [fits_mergeProcOpt, fits_some, fits_some]
    constructor
    · refine ⟨rfl,?_⟩
      intro i hi
      have : i = l := List.mem_singleton.mp hi
      subst i
      refine ⟨.head _,?_⟩
      simpa [branchAt] using included_refl a
    · refine ⟨rfl,?_⟩
      intro i hi
      have : i = k := List.mem_singleton.mp hi
      subst i
      refine ⟨.tail _ (.head _),?_⟩
      have hne : k ≠ l := Nat.ne_of_gt lt
      simpa [branchAt, hne] using included_refl b
  exact h.elim fun p hp => ⟨p,hp.1⟩

theorem eppBranching_goodKoC :
    ∃ net, eppBranching goodKoCChoreo = some net ∧ net.support.keys = [0,1,2] := by
  have roles : goodKoCChoreo.roles.keys = [0,1,2] := by cbv
  have ok (i : Nat) (hi : i ∈ goodKoCChoreo.roles.keys) :
      ∃ p, goodKoCChoreo.project i = some p := by
    rw [roles] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact ⟨_,rfl⟩
    · exact merge_two_selections 0 10 11 (.sendChoice 2 7 .endProc)
        (.sendChoice 2 8 .endProc) (by decide)
    · exact merge_two_selections 1 7 8 (.actProc 41 .endProc)
        (.actProc 42 .endProc) (by decide)
  obtain ⟨k,hk⟩ := collect_exists (fun i => goodKoCChoreo.project i) goodKoCChoreo.roles.keys ok
  refine ⟨⟨_,k⟩,?_,roles⟩
  rw [eppBranching,tabulateNet,hk]; rfl

theorem eppBranching_badKoC : eppBranching badKoCChoreo = none := by
  cases h : eppBranching badKoCChoreo with
  | none => rfl
  | some n =>
    have mem : 2 ∈ badKoCChoreo.roles.keys := by
      simp [badKoCChoreo, BranchChoreo.roles, BranchKeys.union, BranchKeys.mem_mergeKeys, BranchKeys.singleton]
    obtain ⟨p,_,hp⟩ := (tabulateNet_sound h).2 2 mem
    have no : badKoCChoreo.project 2 = none := rfl
    rw [no] at hp; cases hp

end Aurora.Choreo

end
