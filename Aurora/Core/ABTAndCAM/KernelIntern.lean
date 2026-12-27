module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ABTAndCAM.Intern

public section
namespace Aurora.Core.ABT
open Aurora.Prelude
namespace HomoiconicArena

/-! ## 8. Interning and decoding the typed kernel fragment -/

mutual
  /-- A conservative allocation bound counting occurrences, independent of payload size. -/
  @[expose] def nodeCount : ABT → Nat
    | .bvar _ => 1
    | .node _ kids => kidsCount kids + 1

  @[expose] def kidsCount : {ks : List Nat} → ScopedKids ks → Nat
    | _, .nil => 0
    | _, .cons _ t ts => nodeCount t + kidsCount ts
end

mutual
  @[expose] def internABTWith (A : HomoiconicArena) (hidden : Option (Nat → Bool)) : ABT → HomoiconicArena × CamHandle
    | .bvar i => A.internNode24 (.bvar i (hidden.any (fun f => f i)))
    | .node op kids =>
      let (B, refs) := internKidsWith A hidden kids
      B.internNode24 (.opNode (.kernel op) refs)

  @[expose] def internKidsWith (A : HomoiconicArena) (hidden : Option (Nat → Bool)) :
      {ks : List Nat} → ScopedKids ks → HomoiconicArena × List (Nat × Nat)
    | _, .nil => (A, [])
    | _, .cons k t ts =>
      let inner := hidden.map fun f i => k ≤ i && f (i - k)
      let (B, h) := internABTWith A inner t
      let (C, refs) := internKidsWith B hidden ts
      (C, (k, h.toNat) :: refs)
end

@[expose] def internABT (A : HomoiconicArena) (t : ABT) : HomoiconicArena × CamHandle :=
  internABTWith A none t

@[expose] def internKids (A : HomoiconicArena) {ks : List Nat} (ts : ScopedKids ks) :=
  internKidsWith A none ts

/-- Checked entry for callers without a static 31-bit allocation budget. -/
@[expose] def internABT? (A : HomoiconicArena) (t : ABT) : Option (HomoiconicArena × CamHandle) :=
  if A.nodes.size + nodeCount t < 2147483648 then some (internABT A t) else none

@[expose] def readKids (read : Nat → Option ABT) :
    (ks : List Nat) → List (Nat × Nat) → Option (ScopedKids ks)
  | [], [] => some .nil
  | k :: ks, (b, i) :: refs =>
    if k = b then do
      let t ← read i
      let ts ← readKids read ks refs
      return .cons k t ts
    else none
  | _, _ => none

/-- Reject non-kernel operators, annotated leaves, non-unit weights, dangling
edges, malformed scopes and exhausted fuel. No type coercion is needed. -/
@[expose] def readAt (A : HomoiconicArena) : Nat → Nat → Option ABT
  | 0, _ => none
  | fuel + 1, i =>
    match A.nodes[i]? with
    | some (.bvar n false) => some (.bvar n)
    | some (.opNode (.kernel op) refs w false) =>
      if w = 1 then (readKids (readAt A fuel) op.valence refs).map (ABT.node op) else none
    | _ => none

/-- Even invalid arenas can be queried with arbitrary depth fuel. Cache
both failures and successes at the exact (remaining fuel, handle) pair. -/
private abbrev ReadMemo (A : HomoiconicArena) :=
  NatIndex (NatIndex ((f : Nat) × (i : Nat) × {x // x = A.readAt f i}))

private def readMemoKids {A : HomoiconicArena} {f : Nat}
    (get : (i : Nat) → ReadMemo A → ReadMemo A × {x // x = A.readAt f i}) :
    (ks : List Nat) → (refs : List (Nat × Nat)) → ReadMemo A →
      ReadMemo A × {x // x = readKids (A.readAt f) ks refs}
  | [], [], m => (m, ⟨some .nil, rfl⟩)
  | [], _ :: _, m | _ :: _, [], m => (m, ⟨none, rfl⟩)
  | k :: ks, (b,i) :: refs, m =>
    if h : k = b then
      let (m,x) := get i m
      match hx : x.val with
      | none => (m, ⟨none, by rw [readKids, ite_eq_left h, ← x.property, hx]; rfl⟩)
      | some t =>
        let (m,ts) := readMemoKids get ks refs m
        (m, ⟨ts.val.map (.cons k t), by
          rw [readKids, ite_eq_left h, ← x.property, hx, ts.property]
          cases readKids (A.readAt f) ks refs <;> rfl⟩)
    else (m, ⟨none, by rw [readKids, ite_eq_right h]⟩)

private def readMemoStep {A : HomoiconicArena} {f : Nat}
    (get : (i : Nat) → ReadMemo A → ReadMemo A × {x // x = A.readAt f i})
    (i : Nat) (m : ReadMemo A) : ReadMemo A × {x // x = A.readAt (f+1) i} :=
  match e : A.nodes[i]? with
  | some (.bvar j false) => (m, ⟨some (.bvar j), by rw [readAt, e]⟩)
  | some (.opNode (.kernel op) refs w false) =>
    if hw : w = 1 then
      let (m,x) := readMemoKids get op.valence refs m
      (m, ⟨x.val.map (ABT.node op), by rw [readAt,e,x.property]; exact (ite_eq_left hw).symm⟩)
    else (m, ⟨none, by rw [readAt,e]; exact (ite_eq_right hw).symm⟩)
  | _ => (m, ⟨A.readAt (f+1) i, rfl⟩)

private def readMemo (A : HomoiconicArena) : (f i : Nat) → ReadMemo A →
    ReadMemo A × {x // x = A.readAt f i}
  | 0, _, m => (m, ⟨none,rfl⟩)
  | f+1, i, m =>
    let hit := do
      let row ← m[f]?
      let ⟨d,j,x⟩ ← row[i]?
      if h : d = f+1 ∧ j = i then
        return (⟨x.val, by rw [x.property,h.1,h.2]⟩ : {x // x = A.readAt (f+1) i})
      none
    match hit with
    | some x => (m,x)
    | none =>
      let (m,x) := readMemoStep (readMemo A f) i m
      let row := m[f]?.getD ∅
      (m.insert f (row.insert i ⟨f+1,i,x⟩),x)

def readAtFast (A : HomoiconicArena) (fuel i : Nat) : Option ABT :=
  (readMemo A fuel i ∅).2.val

@[csimp] theorem readAt_csimp : @readAt = @readAtFast := by
  funext A f i
  exact (readMemo A f i ∅).2.property.symm

@[expose] def uninternABT (A : HomoiconicArena) (fuel : Nat) (h : CamHandle) : Option ABT :=
  readAt A fuel h.toNat

/-- Existing node references are stable through all later siblings and parents. -/
structure Extends (A B : HomoiconicArena) : Prop where
  size : A.nodes.size ≤ B.nodes.size
  slots : ∀ i < A.nodes.size, B.nodes[i]? = A.nodes[i]?

theorem extends_empty : Extends empty empty := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Extends.trans {A B C : HomoiconicArena} (ab : Extends A B) (bc : Extends B C) :
    Extends A C :=
  ⟨Nat.le_trans ab.size bc.size, fun i hi =>
    (bc.slots i (Nat.lt_of_lt_of_le hi ab.size)).trans (ab.slots i hi)⟩

theorem intern_bounds (A : HomoiconicArena) (n : ArenaNode24) :
    A.nodes.size ≤ (internNode24 A n).1.nodes.size ∧
    (internNode24 A n).1.nodes.size ≤ A.nodes.size + 1 := by
  unfold internNode24
  dsimp only
  split <;> simp

theorem stored_at {A B : HomoiconicArena} {i : Nat} {n : ArenaNode24}
    (v : B.Valid) (ext : A.Extends B) (hi : i < A.nodes.size) (hn : A.nodes[i]? = some n) :
    B.nodes[i]? = some n ∧ ScopedBelow i n ∧
    B.summaries[i]? = some (computeNodeSummaryV2 B.summaries n) := by
  have hi' := Nat.lt_of_lt_of_le hi ext.size
  have he := (ext.slots i hi).trans hn
  have hn' := Option.some.inj ((Array.getElem?_eq_getElem hi').symm.trans he)
  exact ⟨he, hn' ▸ v.scopes i hi', by rw [← hn']; exact v.summary i hi'⟩

private def lookupPairs (B : HomoiconicArena) (refs : List (Nat × Nat)) :=
  refs.map fun (k, idx) =>
    match B.summaries[idx]? with
    | some s => (k, s)
    | none => (k, CamSummary64v2.ofBVar 0 false)

mutual
  private theorem intern_realizes (t : ABT) (A : HomoiconicArena) (v : A.Valid)
      (cap : A.nodes.size + nodeCount t < 2147483648) :
      let (B, h) := A.internABTWith none t
      B.Valid ∧ A.Extends B ∧ B.nodes.size ≤ A.nodes.size + nodeCount t ∧
      h.toNat < B.nodes.size ∧
      ∀ C : HomoiconicArena, C.Valid → B.Extends C →
        C.summaries[h.toNat]? = some (summaryV2Of t) ∧
        ∀ fuel, h.toNat < fuel → readAt C fuel h.toNat = some t := by
    cases t with
    | bvar i =>
      simp only [internABTWith, nodeCount, Option.any_none] at cap ⊢
      obtain ⟨vb, lt, atB, old⟩ := internNode24_spec A v (.bvar i) trivial cap
      obtain ⟨lo, up⟩ := intern_bounds A (.bvar i)
      refine ⟨vb, ⟨lo, old⟩, up, lt, ?_⟩
      intro C vc bc
      obtain ⟨atC, _, hs⟩ := stored_at vc bc lt atB
      refine ⟨hs, ?_⟩
      intro fuel hf
      cases fuel with
      | zero => cases hf
      | succ => rw [readAt, atC]
    | node op kids =>
      simp only [internABTWith, nodeCount] at cap ⊢
      have childCap : A.nodes.size + kidsCount kids < 2147483648 := by omega
      obtain ⟨vb, ab, sizeB, val, closed, realize⟩ := kids_realize kids A v childCap
      let B := (internKidsWith A none kids).1
      let refs := (internKidsWith A none kids).2
      let n := ArenaNode24.opNode (.kernel op) refs
      have hc : NodeClosedIn B n := ⟨val, closed⟩
      have room : B.nodes.size + 1 < 2147483648 := by
        dsimp only [B]; omega
      obtain ⟨vd, lt, atD, old⟩ := internNode24_spec B vb n hc room
      obtain ⟨lo, up⟩ := intern_bounds B n
      have bd : B.Extends (B.internNode24 n).1 := ⟨lo, old⟩
      refine ⟨vd, ab.trans bd, Nat.le_trans up ?_, lt, ?_⟩
      · rw [← Nat.add_assoc]; exact Nat.add_le_add_right sizeB 1
      · intro C vc dc
        obtain ⟨atC, scope, hs⟩ := stored_at vc dc lt atD
        obtain ⟨pairs, decode⟩ := realize C vc (bd.trans dc)
        constructor
        · rw [hs]
          change some (CamSummary64v2.ofKernelNode op (lookupPairs C refs)) = _
          rw [show lookupPairs C refs = _ from pairs]
          rfl
        · intro fuel hf
          cases fuel with
          | zero => cases hf
          | succ fuel =>
            rw [readAt, atC]
            have ok : ∀ p ∈ refs, p.2 < fuel := fun p hp =>
              Nat.lt_of_lt_of_le (scope.2 p hp) (Nat.le_of_lt_succ hf)
            change (readKids (readAt C fuel) op.valence refs).map (ABT.node op) = _
            rw [show readKids (readAt C fuel) op.valence refs = _ from decode fuel ok]
            rfl

  private theorem kids_realize {ks : List Nat} (ts : ScopedKids ks) (A : HomoiconicArena)
      (v : A.Valid) (cap : A.nodes.size + kidsCount ts < 2147483648) :
      let (B, refs) := internKidsWith A none ts
      B.Valid ∧ A.Extends B ∧ B.nodes.size ≤ A.nodes.size + kidsCount ts ∧
      refs.map Prod.fst = ks ∧ (∀ p ∈ refs, p.2 < B.nodes.size) ∧
      ∀ C : HomoiconicArena, C.Valid → B.Extends C →
        lookupPairs C refs = summaryV2Kids ts ∧
        ∀ fuel, (∀ p ∈ refs, p.2 < fuel) → readKids (readAt C fuel) ks refs = some ts := by
    cases ts with
    | nil =>
      exact ⟨v, ⟨Nat.le_refl _, fun _ _ => rfl⟩, Nat.le_refl _, rfl, by simp,
        fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩⟩
    | cons k t ts =>
      simp only [kidsCount, internKidsWith, Option.map_none] at cap ⊢
      obtain ⟨vb, ab, sizeB, lt, first⟩ := intern_realizes t A v (by omega)
      obtain ⟨vc, bc, sizeC, val, closed, rest⟩ :=
        kids_realize ts (A.internABTWith none t).1 vb (by omega)
      refine ⟨vc, ab.trans bc, by omega, ?_, ?_, ?_⟩
      · simp only [List.map_cons, val]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact Nat.lt_of_lt_of_le lt bc.size
        · exact closed p hp
      · intro D vd cd
        obtain ⟨hs, hr⟩ := first D vd (bc.trans cd)
        obtain ⟨hs', hr'⟩ := rest D vd cd
        constructor
        · simp only [lookupPairs, List.map_cons, hs, summaryV2Kids] at hs' ⊢
          rw [hs']
        · intro fuel hf
          have left := hr fuel (hf _ List.mem_cons_self)
          have right := hr' fuel (fun p hp => hf p (List.mem_cons_of_mem _ hp))
          simp [readKids, left, right]
end

/-- Decoding with one unit of fuel per possible slot always suffices, even
when interning reuses an existing root. The cached summary is exact too. -/
theorem uninternABT_internABT_roundtrip (A : HomoiconicArena) (v : A.Valid) (t : ABT)
    (cap : A.nodes.size + nodeCount t < 2147483648) :
    let (B, h) := A.internABT t
    B.Valid ∧ B.uninternABT B.nodes.size h = some t ∧
      B.summaries[h.toNat]? = some (summaryV2Of t) := by
  obtain ⟨vb, _, _, lt, realize⟩ := intern_realizes t A v cap
  obtain ⟨hs, hr⟩ := realize _ vb ⟨Nat.le_refl _, fun _ _ => rfl⟩
  exact ⟨vb, hr _ lt, hs⟩

/-- The same comparison now applies to the resident summary without walking the tree. -/
theorem interned_subst_bypass (A : HomoiconicArena) (v : A.Valid) (t arg : ABT)
    (cap : A.nodes.size + nodeCount t < 2147483648) (cutoff : Nat) (s : CamSummary64v2)
    (hs : (A.internABT t).1.summaries[(A.internABT t).2.toNat]? = some s)
    (safe : s.freeDepth16 ≤ cutoff) (small : cutoff < 65535) : substAt cutoff arg t = t := by
  have he := (uninternABT_internABT_roundtrip A v t cap).2.2
  have eq := Option.some.inj (hs.symm.trans he)
  subst s
  apply camSummary64v2_single_cmp_subst_bypass
  · rw [summaryV2Of_pack_unpack]; exact Nat.lt_of_le_of_lt safe small
  · rw [summaryV2Of_pack_unpack]; exact safe

/-- Exact success criterion. Arity, binder counts, strict back-edges and
allocation headroom are checked before returning the canonical handle. -/
theorem internNode24?_spec (A : HomoiconicArena) (n : ArenaNode24) (r : HomoiconicArena × CamHandle) :
    A.internNode24? n = some r ↔
      (A.NodeClosedIn n ∧ A.nodes.size + 1 < 2147483648) ∧ A.internNode24 n = r := by
  have check (b : Bool) (x : HomoiconicArena × CamHandle) :
      (if b then some x else none) = some r ↔ b = true ∧ x = r := by
    cases b <;> simp
  unfold internNode24?
  rw [check]
  simp only [Bool.and_eq_true, checkScopedBelow_iff, decide_eq_true_eq, NodeClosedIn]

theorem internABT?_spec (A : HomoiconicArena) (t : ABT) (r : HomoiconicArena × CamHandle) :
    A.internABT? t = some r ↔
      A.nodes.size + nodeCount t < 2147483648 ∧ A.internABT t = r := by
  unfold internABT?
  by_cases h : A.nodes.size + nodeCount t < 2147483648 <;> simp [h]

theorem internABT_checked_roundtrip (A : HomoiconicArena) (v : A.Valid) (t : ABT)
    (B : HomoiconicArena) (h : CamHandle) (ok : A.internABT? t = some (B, h)) :
    B.Valid ∧ B.uninternABT B.nodes.size h = some t ∧ B.summaries[h.toNat]? = some (summaryV2Of t) := by
  unfold internABT? at ok
  split at ok
  · rename_i cap
    have spec := uninternABT_internABT_roundtrip A v t cap
    rw [Option.some.inj ok] at spec
    exact spec
  · cases ok

/-! ## 9. Content addressing across interning calls

A handle names its tree for the rest of the arena's life. Interning a tree
that the arena already holds allocates nothing and returns the old handle. -/

/-- A node already stored at `h` in some earlier arena is found again in
place, whatever was interned since. -/
theorem internNode24_resident (C : HomoiconicArena) (vc : C.Valid) {B : HomoiconicArena}
    (ext : B.Extends C) {h : CamHandle} {n : ArenaNode24} (lt : h.toNat < B.nodes.size)
    (stored : B.nodes[h.toNat]? = some n) : C.internNode24 n = (C, h) := by
  have hit := (findExactAux_iff C vc n C.nodes.size h.toNat (Nat.le_refl _)).mpr
    ⟨Nat.lt_of_lt_of_le lt ext.size, (ext.slots _ lt).trans stored⟩
  unfold internNode24
  simp only [hit]
  cases h
  simp [CamHandle.ofNat, CamHandle.toNat]

mutual
  private theorem intern_resident (t : ABT) (A : HomoiconicArena) (v : A.Valid)
      (cap : A.nodes.size + nodeCount t < 2147483648) (C : HomoiconicArena) (vc : C.Valid)
      (ext : (A.internABTWith none t).1.Extends C) :
      C.internABTWith none t = (C, (A.internABTWith none t).2) := by
    cases t with
    | bvar i =>
      simp only [internABTWith, nodeCount, Option.any_none] at cap ext ⊢
      obtain ⟨_, lt, atB, _⟩ := internNode24_spec A v (.bvar i) trivial cap
      exact internNode24_resident C vc ext lt atB
    | node op kids =>
      simp only [internABTWith, nodeCount] at cap ext ⊢
      have childCap : A.nodes.size + kidsCount kids < 2147483648 := by omega
      obtain ⟨vb, _, sizeB, val, closed, _⟩ := kids_realize kids A v childCap
      let n := ArenaNode24.opNode (.kernel op) (internKidsWith A none kids).2
      have room : (internKidsWith A none kids).1.nodes.size + 1 < 2147483648 := by omega
      obtain ⟨_, lt, atD, old⟩ := internNode24_spec _ vb n ⟨val, closed⟩ room
      obtain ⟨lo, _⟩ := intern_bounds (internKidsWith A none kids).1 n
      rw [kids_resident kids A v childCap C vc (Extends.trans ⟨lo, old⟩ ext)]
      exact internNode24_resident C vc ext lt atD

  private theorem kids_resident {ks : List Nat} (ts : ScopedKids ks) (A : HomoiconicArena)
      (v : A.Valid) (cap : A.nodes.size + kidsCount ts < 2147483648) (C : HomoiconicArena)
      (vc : C.Valid) (ext : (internKidsWith A none ts).1.Extends C) :
      internKidsWith C none ts = (C, (internKidsWith A none ts).2) := by
    cases ts with
    | nil => rfl
    | cons k t ts =>
      simp only [kidsCount, internKidsWith, Option.map_none] at cap ext ⊢
      obtain ⟨vb, _, _, _, _⟩ := intern_realizes t A v (by omega)
      obtain ⟨_, bc, _, _, _, _⟩ := kids_realize ts (A.internABTWith none t).1 vb (by omega)
      rw [intern_resident t A v (by omega) C vc (bc.trans ext),
        kids_resident ts (A.internABTWith none t).1 vb (by omega) C vc ext]
end

/-- A successful interning call validates and extends its arena, and its
handle is a slot of the result. -/
theorem internABT?_extends {A B : HomoiconicArena} {t : ABT} {h : CamHandle} (v : A.Valid)
    (ok : A.internABT? t = some (B, h)) : B.Valid ∧ A.Extends B ∧ h.toNat < B.nodes.size := by
  obtain ⟨cap, run⟩ := (internABT?_spec A t (B, h)).mp ok
  obtain ⟨vb, ab, _, lt, _⟩ := intern_realizes t A v cap
  change A.internABTWith none t = (B, h) at run
  rw [run] at vb ab lt
  exact ⟨vb, ab, lt⟩

/-- Later interning never changes the tree an earlier handle decodes to. -/
theorem internABT?_stable {A B : HomoiconicArena} {t : ABT} {h : CamHandle} (v : A.Valid)
    (ok : A.internABT? t = some (B, h)) (C : HomoiconicArena) (vc : C.Valid) (ext : B.Extends C) :
    C.uninternABT C.nodes.size h = some t := by
  obtain ⟨cap, run⟩ := (internABT?_spec A t (B, h)).mp ok
  obtain ⟨_, _, _, lt, realize⟩ := intern_realizes t A v cap
  change A.internABTWith none t = (B, h) at run
  rw [run] at lt realize
  exact (realize C vc ext).2 _ (Nat.lt_of_lt_of_le lt ext.size)

/-- **Content addressing.** Intern `s` and then `t` into a valid arena. The two
handles are equal exactly when the two trees are, and an equal second tree
allocates no node: the arena is returned unchanged. -/
theorem internABT?_twice {A₀ A₁ A₂ : HomoiconicArena} {s t : ABT} {h₁ h₂ : CamHandle}
    (v : A₀.Valid) (first : A₀.internABT? s = some (A₁, h₁))
    (second : A₁.internABT? t = some (A₂, h₂)) :
    (h₁ = h₂ ↔ s = t) ∧ (s = t → A₂ = A₁) := by
  obtain ⟨v₁, _, _⟩ := internABT?_extends v first
  obtain ⟨v₂, ext, _⟩ := internABT?_extends v₁ second
  have again (same : s = t) : A₂ = A₁ ∧ h₂ = h₁ := by
    subst same
    obtain ⟨cap, run⟩ := (internABT?_spec A₀ s (A₁, h₁)).mp first
    have stay := intern_resident s A₀ v cap A₁ v₁ (by
      change (A₀.internABT s).1.Extends A₁
      rw [run]; exact ⟨Nat.le_refl _, fun _ _ => rfl⟩)
    change A₁.internABT s = (A₁, (A₀.internABT s).2) at stay
    rw [run] at stay
    have := ((internABT?_spec A₁ s (A₂, h₂)).mp second).2
    rw [stay] at this
    exact ⟨(Prod.mk.inj this).1.symm, (Prod.mk.inj this).2.symm⟩
  refine ⟨⟨fun same => ?_, fun same => (again same).2.symm⟩, fun same => (again same).1⟩
  have old := internABT?_stable v first A₂ v₂ ext
  have new := (internABT_checked_roundtrip A₁ v₁ t A₂ h₂ second).2.1
  rw [same] at old
  exact Option.some.inj (old.symm.trans new)

/-- Compatibility alias. This is a syntactic fact about marked nodes only. -/
theorem camSummary64v2_hasHid_fast_noninterference (A : HomoiconicArena) (hV : A.Valid) :
    (fuel idx : Nat) → idx < A.nodes.size →
    (match A.summaries[idx]? with | some s => s.hasHid = false | none => False) →
    arenaSubDagHasHid A fuel idx = false :=
  camSummary64v2_no_marked_hidden_descendants A hV

end HomoiconicArena
end Aurora.Core.ABT
end
