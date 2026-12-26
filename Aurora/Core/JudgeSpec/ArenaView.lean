module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec.ConvTapeSound
import all Aurora.Core.JudgeSpec.ConvTape
import all Aurora.Prelude.ArrayInduction

/-!
# The conversion arena is a reading of the interning arena

`HomoiconicArena` stores one `ArenaNode24` per handle and identifies nodes
exactly. `CamArena` assigns a term to every handle and demands that distinct
handles hold distinct terms. This module reads the first as the second:
`camView` keeps the handle numbering and returns at every handle the term
`readAt` returns. Injectivity follows from node uniqueness, so a handle
obtained from interning is the handle a conversion tape names.

`readAt` accepts kernel nodes only. `KernelOnly` says that every slot holds
one; the view is defined for valid arenas with that property, and interning
kernel terms preserves it.
-/

public section

namespace Aurora.Core.ABT
namespace HomoiconicArena

/-! ## Reading -/

theorem readKids_cons_eq_some {read : Nat → Option ABT} {k b i : Nat} {ks : List Nat}
    {refs : List (Nat × Nat)} {K : ScopedKids (k :: ks)} :
    readKids read (k :: ks) ((b, i) :: refs) = some K ↔
      k = b ∧ ∃ t ts, read i = some t ∧ readKids read ks refs = some ts ∧ K = .cons k t ts := by
  by_cases hb : k = b
  · subst hb
    cases h₁ : read i <;> cases h₂ : readKids read ks refs <;> simp [readKids, h₁, h₂, eq_comm]
  · simp [readKids, hb]

/-- A node reads when its binder counts match the scopes and every child reads. -/
theorem readKids_isSome {read : Nat → Option ABT} :
    (ks : List Nat) → (refs : List (Nat × Nat)) → refs.map Prod.fst = ks →
      (∀ p ∈ refs, ∃ t, read p.2 = some t) → ∃ K, readKids read ks refs = some K
  | [], [], _, _ => ⟨.nil, rfl⟩
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | k :: ks, (b, i) :: refs, h, all => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨t, ht⟩ := all (b, i) List.mem_cons_self
    obtain ⟨ts, hts⟩ := readKids_isSome ks refs h.2
      (fun p hp => all p (List.mem_cons_of_mem _ hp))
    exact ⟨.cons k t ts, readKids_cons_eq_some.mpr ⟨h.1.symm, t, ts, ht, hts, rfl⟩⟩

/-- Only the children named by the node are consulted. -/
theorem readKids_mono {read read' : Nat → Option ABT} :
    (ks : List Nat) → (refs : List (Nat × Nat)) → (K : ScopedKids ks) →
      (∀ p ∈ refs, ∀ t, read p.2 = some t → read' p.2 = some t) →
      readKids read ks refs = some K → readKids read' ks refs = some K
  | [], [], _, _, h => h
  | [], _ :: _, _, _, h => by simp [readKids] at h
  | _ :: _, [], _, _, h => by simp [readKids] at h
  | k :: ks, (b, i) :: refs, K, le, h => by
    obtain ⟨hb, t, ts, ht, hts, rfl⟩ := readKids_cons_eq_some.mp h
    exact readKids_cons_eq_some.mpr
      ⟨hb, t, ts, le (b, i) List.mem_cons_self t ht,
        readKids_mono ks refs ts (fun p hp => le p (List.mem_cons_of_mem _ hp)) hts, rfl⟩

/-- Child lists that read to the same terms through injective readers are equal. -/
theorem readKids_inj {read read' : Nat → Option ABT}
    (inj : ∀ i j t, read i = some t → read' j = some t → i = j) :
    (ks : List Nat) → (refs refs' : List (Nat × Nat)) → (K : ScopedKids ks) →
      readKids read ks refs = some K → readKids read' ks refs' = some K → refs = refs'
  | [], [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp [readKids] at h
  | [], [], _ :: _, _, _, h => by simp [readKids] at h
  | _ :: _, [], _, _, h, _ => by simp [readKids] at h
  | _ :: _, _ :: _, [], _, _, h => by simp [readKids] at h
  | k :: ks, (b, i) :: refs, (b', j) :: refs', K, h, h' => by
    obtain ⟨hb, t, ts, ht, hts, rfl⟩ := readKids_cons_eq_some.mp h
    obtain ⟨hb', t', ts', ht', hts', eq⟩ := readKids_cons_eq_some.mp h'
    cases eq
    rw [← hb, ← hb', inj i j t ht ht', readKids_inj inj ks refs refs' ts hts hts']

/-- The term a kernel node denotes when `read` supplies its children: a
visible variable is itself, and a kernel operator at unit weight heads the
terms of its children. No other node denotes a term. -/
inductive ReadsNode (read : Nat → Option ABT) : ArenaNode24 → ABT → Prop where
  | var (n : Nat) : ReadsNode read (.bvar n false) (.bvar n)
  | op (op : KernelOp) {refs : List (Nat × Nat)} {K : ScopedKids op.valence} :
      readKids read op.valence refs = some K →
      ReadsNode read (.opNode (.kernel op) refs 1 false) (.node op K)

theorem readsNode_iff {read : Nat → Option ABT} {nd : ArenaNode24} {t : ABT} :
    ReadsNode read nd t ↔
      (∃ n, nd = .bvar n false ∧ t = .bvar n) ∨
      ∃ op refs K, nd = .opNode (.kernel op) refs 1 false ∧
        readKids read op.valence refs = some K ∧ t = .node op K := by
  constructor
  · intro h
    cases h with
    | var n => exact .inl ⟨n, rfl, rfl⟩
    | op op hk => exact .inr ⟨op, _, _, rfl, hk, rfl⟩
  · rintro (⟨n, rfl, rfl⟩ | ⟨op, refs, K, rfl, hk, rfl⟩)
    · exact .var n
    · exact .op op hk

theorem ReadsNode.unique {read : Nat → Option ABT} {nd : ArenaNode24} {t u : ABT}
    (ht : ReadsNode read nd t) (hu : ReadsNode read nd u) : t = u := by
  rcases readsNode_iff.mp ht with ⟨_, rfl, rfl⟩ | ⟨_, _, _, rfl, hk, rfl⟩ <;>
    rcases readsNode_iff.mp hu with ⟨_, eq, rfl⟩ | ⟨_, _, _, eq, hk', rfl⟩ <;> cases eq
  · rfl
  · cases Option.some.inj (hk.symm.trans hk')
    rfl

/-- A read is one layer over reads with less fuel. -/
theorem readAt_succ_eq_some {A : HomoiconicArena} {fuel i : Nat} {t : ABT} :
    A.readAt (fuel + 1) i = some t ↔
      ∃ nd, A.nodes[i]? = some nd ∧ ReadsNode (A.readAt fuel) nd t := by
  constructor
  · intro h
    rw [readAt] at h
    split at h
    · next n hn => exact ⟨_, hn, readsNode_iff.mpr (.inl ⟨n, rfl, (Option.some.inj h).symm⟩)⟩
    · next op refs w hn =>
      split at h
      · next hw =>
        subst hw
        cases hk : readKids (A.readAt fuel) op.valence refs with
        | none => rw [hk] at h; cases h
        | some K =>
          rw [hk] at h
          exact ⟨_, hn, readsNode_iff.mpr (.inr ⟨op, refs, K, rfl, hk, (Option.some.inj h).symm⟩)⟩
      · cases h
    · cases h
  · rintro ⟨_, hn, reads⟩
    rcases readsNode_iff.mp reads with ⟨n, rfl, rfl⟩ | ⟨op, refs, K, rfl, hk, rfl⟩
    · rw [readAt, hn]
    · rw [readAt, hn]
      simp [hk]

theorem readAt_lt {A : HomoiconicArena} {fuel i : Nat} {t : ABT}
    (h : A.readAt fuel i = some t) : i < A.nodes.size := by
  cases fuel with
  | zero => cases h
  | succ fuel =>
    obtain ⟨_, hn, _⟩ := readAt_succ_eq_some.mp h
    exact (Array.getElem?_eq_some_iff.mp hn).choose

/-- A read survives more fuel and any extension of the arena. -/
theorem readAt_extends {A B : HomoiconicArena} (ext : A.Extends B) :
    ∀ (fuel fuel' i : Nat) (t : ABT), fuel ≤ fuel' →
      A.readAt fuel i = some t → B.readAt fuel' i = some t := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ fuel ih =>
    intro fuel' i t le h
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel' = f + 1 := ⟨fuel' - 1, by omega⟩
    have slot := ext.slots i (readAt_lt h)
    obtain ⟨nd, hn, reads⟩ := readAt_succ_eq_some.mp h
    refine readAt_succ_eq_some.mpr ⟨nd, slot.trans hn, ?_⟩
    rcases readsNode_iff.mp reads with ⟨n, rfl, rfl⟩ | ⟨op, refs, K, rfl, hk, rfl⟩
    · exact .var n
    · exact .op op (readKids_mono _ _ _ (fun p _ u hu => ih fuel' p.2 u (by omega) hu) hk)

theorem Extends.refl (A : HomoiconicArena) : A.Extends A := ⟨Nat.le_refl _, fun _ _ => rfl⟩

private theorem slot_unique {A : HomoiconicArena} (v : A.Valid) {i j : Nat} {n : ArenaNode24}
    (hi : A.nodes[i]? = some n) (hj : A.nodes[j]? = some n) : i = j := by
  obtain ⟨li, ei⟩ := Array.getElem?_eq_some_iff.mp hi
  obtain ⟨lj, ej⟩ := Array.getElem?_eq_some_iff.mp hj
  exact v.unique i j li lj (ei.trans ej.symm)

/-- **Handle identity for terms.** In a valid arena two handles that read
back the same term are the same handle, whatever fuel either read used. -/
theorem readAt_inj {A : HomoiconicArena} (v : A.Valid) :
    ∀ (fuel fuel' i j : Nat) (t : ABT),
      A.readAt fuel i = some t → A.readAt fuel' j = some t → i = j := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ fuel ih =>
    intro fuel' i j t hi hj
    cases fuel' with
    | zero => cases hj
    | succ fuel' =>
      obtain ⟨_, hn, ri⟩ := readAt_succ_eq_some.mp hi
      obtain ⟨_, hm, rj⟩ := readAt_succ_eq_some.mp hj
      rcases readsNode_iff.mp ri with ⟨n, rfl, rfl⟩ | ⟨op, refs, K, rfl, hk, rfl⟩
      · rcases readsNode_iff.mp rj with ⟨m, rfl, eq⟩ | ⟨_, _, _, rfl, _, eq⟩
        · cases eq
          exact slot_unique v hn hm
        · cases eq
      · rcases readsNode_iff.mp rj with ⟨_, rfl, eq⟩ | ⟨op', refs', K', rfl, hk', eq⟩
        · cases eq
        · cases eq
          have same := readKids_inj (fun a b u ha hb => ih fuel' a b u ha hb) _ refs refs' K hk hk'
          subst same
          exact slot_unique v hn hm

/-! ## The kernel fragment of the arena -/

/-- The nodes `readAt` accepts at the root: a visible variable, or a kernel
operator at unit weight that is not marked hidden. -/
@[expose] def isKernelNode : ArenaNode24 → Bool
  | .bvar _ hid => !hid
  | .opNode (.kernel _) _ w hid => w == 1 && !hid
  | .opNode _ _ _ _ => false

theorem isKernelNode_iff (n : ArenaNode24) :
    isKernelNode n = true ↔
      (∃ i, n = .bvar i false) ∨ ∃ op refs, n = .opNode (.kernel op) refs 1 false := by
  constructor
  · intro h
    unfold isKernelNode at h
    split at h
    · next i hid => cases hid <;> simp_all
    · next op refs w hid =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr ⟨op, refs, rfl⟩
    · cases h
  · rintro (⟨i, rfl⟩ | ⟨op, refs, rfl⟩) <;> rfl

/-- Every slot holds a kernel node. -/
@[expose] def KernelOnly (A : HomoiconicArena) : Prop :=
  ∀ i (hi : i < A.nodes.size), isKernelNode A.nodes[i] = true

@[expose] def checkKernelOnly (A : HomoiconicArena) : Bool := A.nodes.all isKernelNode

theorem checkKernelOnly_iff (A : HomoiconicArena) : A.checkKernelOnly = true ↔ A.KernelOnly := by
  simp only [checkKernelOnly, Array.all_eq_true, KernelOnly]

theorem empty_kernelOnly : KernelOnly empty := by
  intro i hi; cases hi

/-- In a valid arena of kernel nodes every handle reads, with fuel one past
the handle. -/
theorem readAt_total {A : HomoiconicArena} (v : A.Valid) (k : A.KernelOnly) :
    ∀ (i fuel : Nat), i < A.nodes.size → i < fuel → ∃ t, A.readAt fuel i = some t := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro fuel hi hf
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have slot : A.nodes[i]? = some A.nodes[i] := Array.getElem?_eq_getElem hi
    have scope := v.scopes i hi
    rcases (isKernelNode_iff _).mp (k i hi) with ⟨n, hn⟩ | ⟨op, refs, hn⟩
    · exact ⟨_, readAt_succ_eq_some.mpr ⟨_, slot, readsNode_iff.mpr (.inl ⟨n, hn, rfl⟩)⟩⟩
    · rw [hn] at scope
      obtain ⟨K, hK⟩ := readKids_isSome op.valence refs scope.1 (fun p hp =>
        ih p.2 (scope.2 p hp) fuel (Nat.lt_trans (scope.2 p hp) hi) (by have := scope.2 p hp; omega))
      exact ⟨_, readAt_succ_eq_some.mpr
        ⟨_, slot, readsNode_iff.mpr (.inr ⟨op, refs, K, hn, hK, rfl⟩)⟩⟩

/-- In such an arena the fuel of a successful read is immaterial. -/
theorem readAt_fuel {A : HomoiconicArena} (v : A.Valid) (k : A.KernelOnly) {fuel fuel' i : Nat}
    {t : ABT} (h : A.readAt fuel i = some t) (enough : i < fuel') :
    A.readAt fuel' i = some t := by
  obtain ⟨u, hu⟩ := readAt_total v k i fuel' (readAt_lt h) enough
  have a := readAt_extends (Extends.refl A) fuel (max fuel fuel') i t (Nat.le_max_left _ _) h
  have b := readAt_extends (Extends.refl A) fuel' (max fuel fuel') i u (Nat.le_max_right _ _) hu
  rw [hu, Option.some.inj (b.symm.trans a)]

/-- **A lowering table agrees with reads.** Let an array hold, at every
handle whose node is a kernel node, a term that node denotes over the array.
Then wherever the arena reads a term, the array holds that term. Nothing is
assumed about the other handles, so the array may assign them anything, and
the arena need not be valid. -/
theorem readAt_table {A : HomoiconicArena} {ts : Array ABT}
    (step : ∀ (i : Nat) (nd : ArenaNode24), A.nodes[i]? = some nd → isKernelNode nd = true →
      ∃ t, ts[i]? = some t ∧ ReadsNode (fun j => ts[j]?) nd t) :
    ∀ (fuel i : Nat) (t : ABT), A.readAt fuel i = some t → ts[i]? = some t := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; cases h
  | succ fuel ih =>
    intro i t h
    obtain ⟨nd, hn, reads⟩ := readAt_succ_eq_some.mp h
    have lifted : ReadsNode (fun j => ts[j]?) nd t := by
      rcases readsNode_iff.mp reads with ⟨n, rfl, rfl⟩ | ⟨op, refs, K, rfl, hk, rfl⟩
      · exact .var n
      · exact .op op (readKids_mono _ _ _ (fun p _ u hu => ih p.2 u hu) hk)
    have kernel : isKernelNode nd = true := (isKernelNode_iff nd).mpr (by
      rcases readsNode_iff.mp reads with ⟨n, hn, _⟩ | ⟨op, refs, _, hn, _⟩
      · exact .inl ⟨n, hn⟩
      · exact .inr ⟨op, refs, hn⟩)
    obtain ⟨u, hu, reads'⟩ := step i nd hn kernel
    rw [hu, reads'.unique lifted]

/-! ## Interning keeps the fragment and the numbering -/

/-- Interning one node either finds it or appends it. -/
theorem internNode24_nodes (A : HomoiconicArena) (n : ArenaNode24) :
    (A.internNode24 n).1.nodes = A.nodes ∨ (A.internNode24 n).1.nodes = A.nodes.push n := by
  unfold internNode24
  dsimp only
  split
  · exact .inl rfl
  · exact .inr rfl

theorem internNode24_extends (A : HomoiconicArena) (n : ArenaNode24) :
    A.Extends (A.internNode24 n).1 := by
  rcases internNode24_nodes A n with h | h
  · exact ⟨by rw [h]; exact Nat.le_refl _, fun i _ => by rw [h]⟩
  · exact ⟨by rw [h, Array.size_push]; exact Nat.le_succ _,
      fun i hi => by rw [h, Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]⟩

theorem internNode24_kernelOnly {A : HomoiconicArena} (k : A.KernelOnly) {n : ArenaNode24}
    (kn : isKernelNode n = true) : (A.internNode24 n).1.KernelOnly := by
  intro i hi
  rcases internNode24_nodes A n with h | h
  · simp only [h] at hi ⊢
    exact k i hi
  · simp only [h] at hi ⊢
    rw [Array.getElem_push]
    split
    · exact k i _
    · exact kn

mutual
  /-- Interning a kernel term appends kernel nodes and moves no handle. -/
  theorem internABT_grows (t : ABT) (A : HomoiconicArena) :
      A.Extends (A.internABTWith none t).1 ∧
        (A.KernelOnly → (A.internABTWith none t).1.KernelOnly) := by
    cases t with
    | bvar i =>
      simp only [internABTWith, Option.any_none]
      exact ⟨internNode24_extends A _, fun k => internNode24_kernelOnly k rfl⟩
    | node op kids =>
      simp only [internABTWith]
      obtain ⟨ext, ker⟩ := internKids_grows kids A
      exact ⟨ext.trans (internNode24_extends _ _), fun k => internNode24_kernelOnly (ker k) rfl⟩

  theorem internKids_grows {ks : List Nat} (ts : ScopedKids ks) (A : HomoiconicArena) :
      A.Extends (internKidsWith A none ts).1 ∧
        (A.KernelOnly → (internKidsWith A none ts).1.KernelOnly) := by
    cases ts with
    | nil => exact ⟨Extends.refl A, id⟩
    | cons k t ts =>
      simp only [internKidsWith, Option.map_none]
      obtain ⟨ext, ker⟩ := internABT_grows t A
      obtain ⟨ext', ker'⟩ := internKids_grows ts (A.internABTWith none t).1
      exact ⟨ext.trans ext', fun k => ker' (ker k)⟩
end

/-! ## The arena a bare node array denotes -/

/-- Intern the nodes in order. This recomputes both caches and the index, so
a node array that arrived without them becomes an interning arena. -/
@[expose] def ofNodes (ns : Array ArenaNode24) : HomoiconicArena :=
  ns.foldl (fun A n => (A.internNode24 n).1) empty

private theorem replay_spec : ∀ (rest : List ArenaNode24) (A : HomoiconicArena), A.Valid →
    (∀ k (hk : k < rest.length), ScopedBelow (A.nodes.size + k) rest[k]) →
    (A.nodes.toList ++ rest).Nodup → A.nodes.size + rest.length < 2147483648 →
    (rest.foldl (fun A n => (A.internNode24 n).1) A).Valid ∧
      (rest.foldl (fun A n => (A.internNode24 n).1) A).nodes.toList = A.nodes.toList ++ rest
  | [], A, v, _, _, _ => ⟨v, by simp⟩
  | n :: rest, A, v, edges, nodup, cap => by
    have fresh : n ∉ A.nodes := fun mem =>
      (List.nodup_append.mp nodup).2.2 n (Array.mem_def.mp mem) n List.mem_cons_self rfl
    have nodes := internNode24_nodes_of_fresh A n fresh
    have closed : NodeClosedIn A n := edges 0 (Nat.zero_lt_succ _)
    have len : (n :: rest).length = rest.length + 1 := rfl
    obtain ⟨v', _, _, _⟩ := internNode24_spec A v n closed (by omega)
    have ih := replay_spec rest (A.internNode24 n).1 v'
      (by
        intro k hk
        rw [nodes, Array.size_push, Nat.add_assoc, Nat.add_comm 1 k]
        exact edges (k + 1) (Nat.succ_lt_succ hk))
      (by rw [nodes, Array.toList_push, List.append_assoc]; exact nodup)
      (by rw [nodes, Array.size_push]; omega)
    rw [nodes, Array.toList_push, List.append_assoc] at ih
    exact ih

/-- **Completeness of replay.** A node array with strict, well-scoped back
edges and no repeated node is the node array of a valid interning arena, at
the same handles. -/
theorem ofNodes_spec (ns : Array ArenaNode24)
    (edges : ∀ i (hi : i < ns.size), ScopedBelow i ns[i])
    (unique : ∀ i j (hi : i < ns.size) (hj : j < ns.size), ns[i] = ns[j] → i = j)
    (cap : ns.size < 2147483648) : (ofNodes ns).Valid ∧ (ofNodes ns).nodes = ns := by
  have nodup : ns.toList.Nodup := by
    rw [List.nodup_iff_eq_of_getElem_eq]
    simpa only [Array.length_toList, Array.getElem_toList] using unique
  have h := replay_spec ns.toList empty empty_valid
    (by intro k hk; simpa [empty] using edges k (by simpa using hk))
    (by simpa [empty] using nodup) (by simpa [empty] using cap)
  rw [ofNodes, ← Array.foldl_toList]
  exact ⟨h.1, Array.toList_inj.mp (by simpa [empty] using h.2)⟩

end HomoiconicArena

/-! ## The view -/

/-- A valid interning arena all of whose slots hold kernel nodes. This is the
arena conversion tapes and typing rules index. -/
structure KernelArena where
  arena : HomoiconicArena
  valid : arena.Valid
  kernel : arena.KernelOnly

namespace KernelArena

open Aurora.Proof.PresSquares

@[expose] def empty : KernelArena := ⟨.empty, HomoiconicArena.empty_valid, HomoiconicArena.empty_kernelOnly⟩

/-- Decide both invariants of an arena received from elsewhere. -/
@[expose] def ofArena? (A : HomoiconicArena) : Option KernelArena :=
  if ok : A.checkHomoiconicArenaValid = true ∧ A.checkKernelOnly = true then
    some ⟨A, (HomoiconicArena.checkHomoiconicArenaValid_iff A).mp ok.1,
      (HomoiconicArena.checkKernelOnly_iff A).mp ok.2⟩
  else none

/-- The decision is exact: it accepts the valid arenas of kernel nodes and
returns the arena it was given. -/
theorem ofArena?_isSome_iff (A : HomoiconicArena) :
    (∃ K, ofArena? A = some K ∧ K.arena = A) ↔ A.Valid ∧ A.KernelOnly := by
  unfold ofArena?
  constructor
  · rintro ⟨K, hit, _⟩
    split at hit
    · next ok =>
      exact ⟨(HomoiconicArena.checkHomoiconicArenaValid_iff A).mp ok.1,
        (HomoiconicArena.checkKernelOnly_iff A).mp ok.2⟩
    · cases hit
  · rintro ⟨v, k⟩
    have ok : A.checkHomoiconicArenaValid = true ∧ A.checkKernelOnly = true :=
      ⟨(HomoiconicArena.checkHomoiconicArenaValid_iff A).mpr v,
        (HomoiconicArena.checkKernelOnly_iff A).mpr k⟩
    exact ⟨_, dite_eq_left ok, rfl⟩

/-- The arena read as a `CamArena`: the same handles, and at each handle
the term `readAt` returns. -/
@[expose] def cam (K : KernelArena) : CamArena where
  size := K.arena.nodes.size
  nodeAt i := (K.arena.readAt K.arena.nodes.size i.val).get (by
    obtain ⟨t, ht⟩ := HomoiconicArena.readAt_total K.valid K.kernel i.val _ i.isLt i.isLt
    rw [ht]; rfl)
  noDupNodes i j h := Fin.ext (HomoiconicArena.readAt_inj K.valid _ _ i.val j.val _
    (Option.some_get _).symm ((Option.some_get _).symm.trans (congrArg some h.symm)))

end KernelArena
end Aurora.Core.ABT

namespace Aurora.Core.Judge

open Aurora.Core.ABT Aurora.Proof.PresSquares

/-- The view and the arena agree at every handle, in range or not. -/
theorem arenaGet?_cam (K : KernelArena) (i : Nat) :
    arenaGet? K.cam i = K.arena.readAt K.arena.nodes.size i := by
  unfold arenaGet?
  split
  · exact Option.some_get _
  · next hi =>
    cases h : K.arena.readAt K.arena.nodes.size i with
    | none => rfl
    | some t => exact absurd (HomoiconicArena.readAt_lt h) hi

/-- A handle of the view denotes a term exactly when some read of the arena
returns it. Fuel plays no part. -/
theorem arenaGet?_cam_eq_some {K : KernelArena} {i : Nat} {t : ABT} :
    arenaGet? K.cam i = some t ↔ ∃ fuel, K.arena.readAt fuel i = some t := by
  rw [arenaGet?_cam]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ =>
    HomoiconicArena.readAt_fuel K.valid K.kernel h (HomoiconicArena.readAt_lt h)⟩

/-- **One handle per term.** Two handles of the view that hold the same term
are equal; this is `CamArena`'s own field, restated for reads of the arena. -/
theorem cam_handle_unique {K : KernelArena} {i j : Nat} {t : ABT}
    (hi : arenaGet? K.cam i = some t) (hj : arenaGet? K.cam j = some t) : i = j := by
  rw [arenaGet?_cam] at hi hj
  exact HomoiconicArena.readAt_inj K.valid _ _ i j t hi hj

/-- **Handles are stable.** Whatever is added to the arena, every handle of
the smaller view holds the same term in the larger one. -/
theorem cam_extends {K L : KernelArena} (ext : K.arena.Extends L.arena) {i : Nat} {t : ABT}
    (h : arenaGet? K.cam i = some t) : arenaGet? L.cam i = some t := by
  rw [arenaGet?_cam] at h ⊢
  exact HomoiconicArena.readAt_extends ext _ _ i t ext.size h

/-- **Any table of reads is the view.** Suppose an array holds, at every
handle of the arena, a term that the node there denotes over the array
itself. Then it holds what the view holds, at every handle. A decoder that
lowers a node array in one pass therefore computes this view, whatever order
or sharing it uses. -/
theorem cam_eq_table (K : KernelArena) (ts : Array ABT) (size : ts.size = K.arena.nodes.size)
    (step : ∀ (i : Nat) (nd : ArenaNode24), K.arena.nodes[i]? = some nd →
      ∃ t, ts[i]? = some t ∧ HomoiconicArena.ReadsNode (fun j => ts[j]?) nd t) :
    ∀ i, arenaGet? K.cam i = ts[i]? := by
  intro i
  rw [arenaGet?_cam]
  cases h : K.arena.readAt K.arena.nodes.size i with
  | some t => exact (HomoiconicArena.readAt_table (fun i nd hn _ => step i nd hn) _ i t h).symm
  | none =>
    by_cases hi : i < K.arena.nodes.size
    · obtain ⟨t, ht⟩ := HomoiconicArena.readAt_total K.valid K.kernel i _ hi hi
      rw [ht] at h
      cases h
    · exact (Array.getElem?_eq_none (by omega)).symm

/-- **A decoded node array and the arena it denotes agree.** Take a bare
array of kernel nodes with strict, well-scoped back edges, and any table that
holds at each handle a term the node there denotes over the table. If the
table never repeats a term, the node array is the node array of a valid
interning arena (`ofNodes`), and the view of that arena is the table. So a
decoder that lowers such an array and checks its terms distinct has computed
the view of the arena it was sent. -/
theorem cam_ofNodes_eq_table (ns : Array ArenaNode24) (ts : Array ABT)
    (size : ts.size = ns.size) (cap : ns.size < 2147483648)
    (step : ∀ (i : Nat) (nd : ArenaNode24), ns[i]? = some nd →
      HomoiconicArena.ScopedBelow i nd ∧
        ∃ t, ts[i]? = some t ∧ HomoiconicArena.ReadsNode (fun j => ts[j]?) nd t)
    (distinct : ∀ (i j : Nat) (t : ABT), ts[i]? = some t → ts[j]? = some t → i = j) :
    ∃ K : KernelArena, K.arena = HomoiconicArena.ofNodes ns ∧ K.arena.nodes = ns ∧
      ∀ i, arenaGet? K.cam i = ts[i]? := by
  have slot (i : Nat) (hi : i < ns.size) : ns[i]? = some ns[i] := Array.getElem?_eq_getElem hi
  obtain ⟨valid, nodes⟩ := HomoiconicArena.ofNodes_spec ns
    (fun i hi => (step i _ (slot i hi)).1)
    (fun i j hi hj eq => by
      obtain ⟨_, t, ht, rt⟩ := step i _ (slot i hi)
      obtain ⟨_, u, hu, ru⟩ := step j _ (slot j hj)
      rw [← eq] at ru
      exact distinct i j t ht (ru.unique rt ▸ hu))
    cap
  have kernel : (HomoiconicArena.ofNodes ns).KernelOnly := by
    intro i hi
    have hi' : i < ns.size := by rw [← nodes]; exact hi
    have same : (HomoiconicArena.ofNodes ns).nodes[i] = ns[i] := by simp only [nodes]
    rw [same]
    obtain ⟨_, _, _, reads⟩ := step i _ (slot i hi')
    exact (HomoiconicArena.isKernelNode_iff _).mpr (by
      rcases HomoiconicArena.readsNode_iff.mp reads with ⟨n, hn, _⟩ | ⟨op, refs, _, hn, _⟩
      · exact .inl ⟨n, hn⟩
      · exact .inr ⟨op, refs, hn⟩)
  refine ⟨⟨_, valid, kernel⟩, rfl, nodes, ?_⟩
  exact cam_eq_table ⟨_, valid, kernel⟩ ts (by rw [size, nodes])
    (fun i nd h => (step i nd (by rw [← nodes]; exact h)).2)

end Aurora.Core.Judge

namespace Aurora.Core.ABT.KernelArena

open Aurora.Core.Judge Aurora.Proof.PresSquares

/-! ## Sharing-preserving readback

The kernel specification reads recursively from the requested handle.
For the executable view, strict back edges let us allocate each term once.
Repeated children refer to the very same term in the accumulated prefix. -/

private def camLayer (ts : Array ABT) : ArenaNode24 → Option ABT
  | .bvar n false => some (.bvar n)
  | .opNode (.kernel op) refs w false =>
    if w = 1 then
      (HomoiconicArena.readKids (fun j => ts[j]?) op.valence refs).map (ABT.node op)
    else none
  | _ => none

private theorem camLayer_eq (K : KernelArena) (i : Fin K.arena.nodes.size) (ts : Array ABT)
    (prior : ∀ j, j < i.val → ts[j]? = arenaGet? K.cam j) :
    camLayer ts K.arena.nodes[i.val] = arenaGet? K.cam i.val := by
  obtain ⟨t, ht⟩ := HomoiconicArena.readAt_total K.valid K.kernel i.val (i.val + 1)
    i.isLt (Nat.lt_succ_self _)
  have here : arenaGet? K.cam i.val = some t := arenaGet?_cam_eq_some.mpr ⟨_, ht⟩
  obtain ⟨nd, hn, rel⟩ := HomoiconicArena.readAt_succ_eq_some.mp ht
  have eq : K.arena.nodes[i.val] = nd :=
    Option.some.inj ((Array.getElem?_eq_getElem i.isLt).symm.trans hn)
  have scope := K.valid.scopes i.val i.isLt
  rw [eq] at scope
  rw [eq, here]
  cases rel with
  | var => rfl
  | op op hk =>
    have hr := HomoiconicArena.readKids_mono (read := K.arena.readAt i.val)
      (read' := fun j => ts[j]?) _ _ _
      (fun p hp _ hu => (prior p.2 (scope.2 p hp)).trans
        (arenaGet?_cam_eq_some.mpr ⟨_, hu⟩)) hk
    simp only [camLayer, ↓reduceIte, hr, Option.map_some]

private def camTerms? (K : KernelArena) : Option (Array ABT) :=
  K.arena.nodes.foldl (fun acc nd =>
    acc.bind fun ts => (camLayer ts nd).map ts.push) (some #[])

private theorem camTerms_spec (K : KernelArena) :
    ∃ ts : Array ABT, K.camTerms? = some ts ∧ ts.size = K.arena.nodes.size ∧
      ∀ j, j < K.arena.nodes.size → ts[j]? = arenaGet? K.cam j := by
  unfold camTerms?
  refine Aurora.Prelude.arrayFoldlInduction (as := K.arena.nodes)
    (fun n (acc : Option (Array ABT)) =>
      ∃ ts : Array ABT, acc = some ts ∧ ts.size = n ∧ ∀ j, j < n → ts[j]? = arenaGet? K.cam j)
    ⟨#[], rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_
  intro i acc h
  obtain ⟨ts, run, sz, prior⟩ := h
  have hi : i.val < K.cam.size := i.isLt
  have here : arenaGet? K.cam i.val = some (K.cam.nodeAt i) := by
    unfold arenaGet?
    exact dite_eq_left hi
  refine ⟨ts.push (K.cam.nodeAt i), ?_, by rw [Array.size_push, sz], ?_⟩
  · simp only [run, Option.bind_some, camLayer_eq K i ts prior, here, Option.map_some]
  · intro j hj
    rw [prefix_lookup sz hj]
    split
    · next eq => subst j; exact here.symm
    · next ne => exact prior j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) ne)

private def camWithReader (K : KernelArena) (get : Fin K.arena.nodes.size → ABT)
    (same : K.cam.nodeAt = get) : {A : CamArena // K.cam = A} :=
  ⟨⟨K.arena.nodes.size, get, fun i j h => K.cam.noDupNodes i j
    ((congrFun same i).trans (h.trans (congrFun same j).symm))⟩,
    by subst get; rfl⟩

/-- Materialize the table outside the lookup closure. The successful read
of every slot follows from the invariants of the source arena. -/
private def sharedCam (K : KernelArena) : {A : CamArena // K.cam = A} :=
  have canRead : K.camTerms?.isSome = true := by
    obtain ⟨_, hit, _⟩ := camTerms_spec K
    rw [hit]
    rfl
  let ts := K.camTerms?.get canRead
  have ok : ts.size = K.arena.nodes.size ∧
      ∀ j, j < K.arena.nodes.size → ts[j]? = arenaGet? K.cam j := by
    obtain ⟨us, hit, spec⟩ := camTerms_spec K
    have same : ts = us := Option.some.inj ((Option.some_get canRead).trans hit)
    rw [same]
    exact spec
  have inside (i : Fin K.arena.nodes.size) : i.val < ts.size := Nat.lt_of_lt_of_eq i.isLt ok.1.symm
  camWithReader K (fun i => ts[i.val]'(inside i)) (by
    funext i
    have e := ok.2 i.val i.isLt
    have hi : i.val < K.cam.size := i.isLt
    unfold arenaGet? at e
    rw [Array.getElem?_eq_getElem (inside i), dite_eq_left hi] at e
    exact (Option.some.inj e).symm)

/-- One pass over the nodes followed by constant-time handle reads. -/
def camFast (K : KernelArena) : CamArena := (sharedCam K).val

@[csimp] theorem cam_csimp : cam = camFast := funext fun K => (sharedCam K).property

/-- Intern a kernel term. The result is `internABT`'s arena and handle,
carried with the two invariants. -/
@[expose] def intern (K : KernelArena) (t : ABT)
    (cap : K.arena.nodes.size + HomoiconicArena.nodeCount t < 2147483648) : KernelArena × Nat :=
  (⟨(K.arena.internABT t).1,
      (HomoiconicArena.uninternABT_internABT_roundtrip K.arena K.valid t cap).1,
      (HomoiconicArena.internABT_grows t K.arena).2 K.kernel⟩,
    (K.arena.internABT t).2.toNat)

/-- The same, refusing when the 31-bit handle space could overflow. -/
@[expose] def intern? (K : KernelArena) (t : ABT) : Option (KernelArena × Nat) :=
  if cap : K.arena.nodes.size + HomoiconicArena.nodeCount t < 2147483648 then
    some (K.intern t cap)
  else none

/-- **The interning handle is the conversion handle.** The handle that
`internABT` returns names the interned term in the view of the arena that
`internABT` returns, and every earlier handle keeps its term. -/
theorem intern_spec (K : KernelArena) (t : ABT)
    (cap : K.arena.nodes.size + HomoiconicArena.nodeCount t < 2147483648) :
    (K.intern t cap).1.arena = (K.arena.internABT t).1 ∧
      (K.intern t cap).2 = (K.arena.internABT t).2.toNat ∧
      arenaGet? (K.intern t cap).1.cam (K.intern t cap).2 = some t ∧
      ∀ i u, arenaGet? K.cam i = some u → arenaGet? (K.intern t cap).1.cam i = some u := by
  refine ⟨rfl, rfl, ?_, fun i u hu => cam_extends (HomoiconicArena.internABT_grows t K.arena).1 hu⟩
  rw [arenaGet?_cam]
  exact (HomoiconicArena.uninternABT_internABT_roundtrip K.arena K.valid t cap).2.1

/-- Interning a term already present returns the handle that holds it. -/
theorem intern_present (K : KernelArena) (t : ABT)
    (cap : K.arena.nodes.size + HomoiconicArena.nodeCount t < 2147483648) {i : Nat}
    (present : arenaGet? K.cam i = some t) : (K.intern t cap).2 = i :=
  cam_handle_unique (intern_spec K t cap).2.2.1 ((intern_spec K t cap).2.2.2 i t present)

theorem intern?_eq_some {K L : KernelArena} {t : ABT} {h : Nat} :
    K.intern? t = some (L, h) ↔
      ∃ cap : K.arena.nodes.size + HomoiconicArena.nodeCount t < 2147483648,
        K.intern t cap = (L, h) := by
  unfold intern?
  split
  · next cap => exact ⟨fun ok => ⟨cap, Option.some.inj ok⟩, fun ⟨_, ok⟩ => congrArg some ok⟩
  · next no => exact ⟨fun ok => (by cases ok), fun ⟨cap, _⟩ => absurd cap no⟩

/-- **A tape over the interning arena.** A conversion tape accepted over
the view relates the terms the arena reads back at the returned handles. -/
theorem checkConvTape_cam_sound (K : KernelArena) (E : GlobalEnv) (U : UnfoldSet)
    (tape : Array ConvTapeStep) {i j : Nat}
    (ok : checkConvTape K.cam E U tape = some (i, j)) :
    ∃ x y, K.arena.readAt K.arena.nodes.size i = some x ∧
      K.arena.readAt K.arena.nodes.size j = some y ∧ ConvRel E U x y := by
  obtain ⟨x, y, hx, hy, conv⟩ := checkConvTape_sound K.cam E U tape ok
  exact ⟨x, y, (arenaGet?_cam K i).symm.trans hx, (arenaGet?_cam K j).symm.trans hy, conv⟩

end Aurora.Core.ABT.KernelArena

end
