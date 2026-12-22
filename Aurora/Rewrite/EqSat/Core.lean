module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec

/-!
# Evidence-carrying e-graph over kernel terms

A term bank with a union-find. Every identifier names exactly one `ABT`
(`term_eq`), and every parent link joins two terms related by the kernel's
conversion relation (`parent_conv`). The only operation that writes a parent
link is `unionEv`, which takes a `ConvRel` proof between the two terms. The
proof is erased at run time; the invariant it maintains is not optional.

Congruence closure, matching, scheduling, cost and extraction choices are
computed by code that carries no proof obligations. They can only propose:
`congUnion` rechecks that two nodes have the same operator and pairwise
equivalent children before it merges them, and `extract` rechecks that the
chosen member belongs to the requested class.

Variables are de Bruijn indices of the ambient term. A class therefore
contains open terms, and congruence under a binder is the `congNode` rule of
`ConvRel`, which places no condition on binder counts.
-/

public section

namespace Aurora.Rewrite.EqSat

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge

/-- An operator applied to identifiers of the term bank, or a variable. -/
inductive ENode where
  | bvar (i : Nat)
  | app (op : KernelOp) (kids : List Nat)
  deriving DecidableEq, Repr, Inhabited

@[expose] def ENode.kids : ENode → List Nat
  | .bvar _ => []
  | .app _ ks => ks

/-- Read a child spine of the operator's valence. A short list is padded
and a long one truncated, so the function is total; the bank never stores
such a node, and the same convention is used by pattern instantiation. -/
@[expose] def kidsOf (f : Nat → ABT) : (ks : List Nat) → List Nat → ScopedKids ks
  | [], _ => .nil
  | k :: ks, [] => .cons k (.bvar 0) (kidsOf f ks [])
  | k :: ks, i :: is => .cons k (f i) (kidsOf f ks is)

@[expose] def nodeTerm (f : Nat → ABT) : ENode → ABT
  | .bvar i => .bvar i
  | .app op kids => .node op (kidsOf f op.valence kids)

theorem kidsOf_congr {f g : Nat → ABT} : (ks is : List Nat) →
    (∀ i ∈ is, f i = g i) → kidsOf f ks is = kidsOf g ks is
  | [], _, _ => rfl
  | k :: ks, [], _ => by
    simp only [kidsOf]
    rw [kidsOf_congr ks [] (by intro i hi; cases hi)]
  | k :: ks, i :: is, h => by
    simp only [kidsOf]
    rw [h i (List.mem_cons_self), kidsOf_congr ks is (fun j hj => h j (List.mem_cons_of_mem _ hj))]

theorem nodeTerm_congr {f g : Nat → ABT} (n : ENode) (h : ∀ i ∈ n.kids, f i = g i) :
    nodeTerm f n = nodeTerm g n := by
  cases n with
  | bvar i => rfl
  | app op kids => simp only [nodeTerm]; rw [kidsOf_congr op.valence kids h]

theorem convRelKids_refl (E : Judge.GlobalEnv) (U : UnfoldSet) :
    {ks : List Nat} → (xs : ScopedKids ks) → ConvRelKids E U xs xs
  | _, .nil => .nil
  | _, .cons k b r => .cons k (.refl b) (convRelKids_refl E U r)

/-- Two child lists with the same class representatives give convertible spines. -/
theorem kidsOf_conv {E : Judge.GlobalEnv} {U : UnfoldSet} {f : Nat → ABT} {r : Nat → Nat}
    (h : ∀ i, ConvRel E U (f i) (f (r i))) :
    (ks is js : List Nat) → is.map r = js.map r →
      ConvRelKids E U (kidsOf f ks is) (kidsOf f ks js)
  | [], _, _, _ => .nil
  | k :: ks, [], [], _ => convRelKids_refl E U _
  | k :: ks, [], j :: js, e => by cases e
  | k :: ks, i :: is, [], e => by cases e
  | k :: ks, i :: is, j :: js, e => by
    simp only [List.map_cons, List.cons.injEq] at e
    simp only [kidsOf]
    refine .cons k ?_ (kidsOf_conv h ks is js e.2)
    have hj := h j
    rw [← e.1] at hj
    exact .trans (h i) (.symm hj)

/-! ## The bank -/

/-- What justified a merge. Read only by the certificate emitter. -/
inductive EvKind where
  | ring
  | fold
  | beta
  | delta
  | cong
  | other
  deriving DecidableEq, Repr, Inhabited

structure Event where
  kind : EvKind
  a : Nat
  b : Nat
  deriving Repr, Inhabited

@[expose] def termAt (terms : Array ABT) (i : Nat) : ABT := (terms[i]?).getD (.bvar 0)
@[expose] def nodeAt (nodes : Array ENode) (i : Nat) : ENode := (nodes[i]?).getD (.bvar 0)
@[expose] def parentAt (parent : Array Nat) (i : Nat) : Nat := (parent[i]?).getD i

theorem termAt_push (terms : Array ABT) (t : ABT) (i : Nat) :
    termAt (terms.push t) i = if i = terms.size then t else termAt terms i := by
  unfold termAt
  rw [Array.getElem?_push]
  split <;> rfl

theorem nodeAt_push (nodes : Array ENode) (n : ENode) (i : Nat) :
    nodeAt (nodes.push n) i = if i = nodes.size then n else nodeAt nodes i := by
  unfold nodeAt
  rw [Array.getElem?_push]
  split <;> rfl

theorem parentAt_push (parent : Array Nat) (p i : Nat) :
    parentAt (parent.push p) i = if i = parent.size then p else parentAt parent i := by
  unfold parentAt
  rw [Array.getElem?_push]
  split <;> rfl

theorem termAt_push_ne (terms : Array ABT) (t : ABT) {i : Nat} (h : i ≠ terms.size) :
    termAt (terms.push t) i = termAt terms i := by
  rw [termAt_push]
  split
  · contradiction
  · rfl

theorem termAt_push_self (terms : Array ABT) (t : ABT) :
    termAt (terms.push t) terms.size = t := by
  rw [termAt_push]
  split
  · rfl
  · contradiction

theorem termAt_ge {terms : Array ABT} {i : Nat} (h : terms.size ≤ i) : termAt terms i = .bvar 0 := by
  unfold termAt
  rw [Array.getElem?_eq_none h]
  rfl

theorem nodeAt_ge {nodes : Array ENode} {i : Nat} (h : nodes.size ≤ i) : nodeAt nodes i = .bvar 0 := by
  unfold nodeAt
  rw [Array.getElem?_eq_none h]
  rfl

theorem parentAt_ge {parent : Array Nat} {i : Nat} (h : parent.size ≤ i) : parentAt parent i = i := by
  unfold parentAt
  rw [Array.getElem?_eq_none h]
  rfl

theorem parentAt_set {parent : Array Nat} {a : Nat} (v i : Nat) (h : a < parent.size) :
    parentAt (parent.setIfInBounds a v) i = if i = a then v else parentAt parent i := by
  unfold parentAt
  split
  · rename_i e
    subst e
    rw [Array.getElem?_setIfInBounds_self_of_lt h]
    rfl
  · rename_i ne
    rw [Array.getElem?_setIfInBounds_ne (fun e => ne e.symm)]

/-- The term bank. `buckets`, `log` and `fired` are indexes with no invariant. -/
structure EGraph (E : Judge.GlobalEnv) (U : UnfoldSet) where
  nodes : Array ENode
  terms : Array ABT
  parent : Array Nat
  buckets : Array (List Nat)
  log : Array Event
  fired : Array (List (UInt64 × List Nat))
  size_t : terms.size = nodes.size
  size_p : parent.size = nodes.size
  kids_lt : ∀ i, ∀ k ∈ (nodeAt nodes i).kids, k < i
  term_eq : ∀ i, termAt terms i = nodeTerm (termAt terms) (nodeAt nodes i)
  parent_lt : ∀ i, i < nodes.size → parentAt parent i < nodes.size
  parent_conv : ∀ i, ConvRel E U (termAt terms i) (termAt terms (parentAt parent i))

namespace EGraph

variable {E : Judge.GlobalEnv} {U : UnfoldSet}

@[expose] def bucketCount : Nat := 1021

@[expose] def empty : EGraph E U where
  nodes := #[]
  terms := #[]
  parent := #[]
  buckets := Array.replicate bucketCount []
  log := #[]
  fired := Array.replicate bucketCount []
  size_t := rfl
  size_p := rfl
  kids_lt := by intro i k hk; rw [nodeAt_ge (Nat.zero_le _)] at hk; cases hk
  term_eq := by intro i; rw [termAt_ge (Nat.zero_le _), nodeAt_ge (Nat.zero_le _)]; rfl
  parent_lt := by intro i h; cases h
  parent_conv := by intro i; rw [parentAt_ge (Nat.zero_le _)]; exact .refl _

@[expose] def size (g : EGraph E U) : Nat := g.nodes.size
@[expose] def termOf (g : EGraph E U) (i : Nat) : ABT := termAt g.terms i
@[expose] def nodeOf (g : EGraph E U) (i : Nat) : ENode := nodeAt g.nodes i

theorem termOf_eq (g : EGraph E U) (i : Nat) : g.termOf i = nodeTerm g.termOf (g.nodeOf i) :=
  g.term_eq i

theorem kid_lt_size (g : EGraph E U) {i k : Nat} (hk : k ∈ (g.nodeOf i).kids) : k < g.size := by
  have hi : i < g.nodes.size := by
    apply Nat.lt_of_not_le
    intro ge
    unfold nodeOf at hk
    rw [nodeAt_ge ge] at hk
    cases hk
  exact Nat.lt_trans (g.kids_lt i k hk) hi

/-! ### Union-find -/

@[expose] def findAux (parent : Array Nat) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    let p := parentAt parent i
    if p = i then i else findAux parent fuel p

@[expose] def find (g : EGraph E U) (i : Nat) : Nat := findAux g.parent g.parent.size i

theorem findAux_conv (g : EGraph E U) : (fuel i : Nat) →
    ConvRel E U (g.termOf i) (g.termOf (findAux g.parent fuel i))
  | 0, i => .refl _
  | fuel + 1, i => by
    simp only [findAux]
    split
    · exact .refl _
    · exact .trans (g.parent_conv i) (findAux_conv g fuel _)

theorem find_conv (g : EGraph E U) (i : Nat) : ConvRel E U (g.termOf i) (g.termOf (g.find i)) :=
  findAux_conv g _ i

/-- Two identifiers with the same representative name convertible terms. -/
theorem conv_of_find_eq (g : EGraph E U) {i j : Nat} (h : g.find i = g.find j) :
    ConvRel E U (g.termOf i) (g.termOf j) := by
  have hj := g.find_conv j
  rw [← h] at hj
  exact .trans (g.find_conv i) (.symm hj)

theorem findAux_lt (g : EGraph E U) : (fuel i : Nat) → i < g.nodes.size →
    findAux g.parent fuel i < g.nodes.size
  | 0, _, h => h
  | fuel + 1, i, h => by
    simp only [findAux]
    split
    · exact h
    · exact findAux_lt g fuel _ (g.parent_lt i h)

/-! ### Merging requires evidence -/

/-- The only writer of parent links. The proof argument relates the two
named terms; nothing else can extend the equivalence. -/
@[expose] def unionEv (g : EGraph E U) (a b : Nat)
    (ev : ConvRel E U (g.termOf a) (g.termOf b)) (kind : EvKind) : EGraph E U :=
  if h : g.find a ≠ g.find b ∧ g.find a < g.nodes.size ∧ g.find b < g.nodes.size then
    { g with
      parent := g.parent.setIfInBounds (g.find a) (g.find b)
      log := g.log.push ⟨kind, a, b⟩
      size_p := by rw [Array.size_setIfInBounds]; exact g.size_p
      parent_lt := by
        intro i hi
        rw [parentAt_set _ _ (by rw [g.size_p]; exact h.2.1)]
        split
        · exact h.2.2
        · exact g.parent_lt i hi
      parent_conv := by
        intro i
        rw [parentAt_set _ _ (by rw [g.size_p]; exact h.2.1)]
        split
        · rename_i e
          subst e
          exact .trans (.symm (g.find_conv a)) (.trans ev (g.find_conv b))
        · exact g.parent_conv i }
  else g

theorem unionEv_nodes (g : EGraph E U) (a b : Nat) (ev) (kind : EvKind) :
    (g.unionEv a b ev kind).nodes = g.nodes ∧ (g.unionEv a b ev kind).terms = g.terms := by
  unfold unionEv
  split <;> exact ⟨rfl, rfl⟩

/-- Merge two identifiers whose nodes carry the same operator and children
with pairwise equal representatives. A failed check leaves the bank unchanged. -/
@[expose] def congUnion (g : EGraph E U) (i j : Nat) : EGraph E U :=
  match hi : g.nodeOf i, hj : g.nodeOf j with
  | .app op is, .app op' js =>
    if h : op = op' ∧ is.map g.find = js.map g.find then
      g.unionEv i j (by
        rw [g.termOf_eq i, g.termOf_eq j, hi, hj]
        obtain ⟨rfl, e⟩ := h
        exact .congNode op (kidsOf_conv g.find_conv op.valence is js e)) .cong
    else g
  | _, _ => g

theorem congUnion_nodes (g : EGraph E U) (i j : Nat) :
    (g.congUnion i j).nodes = g.nodes ∧ (g.congUnion i j).terms = g.terms := by
  unfold congUnion
  split
  · split
    · exact unionEv_nodes ..
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-! ### Adding terms -/

@[expose] def hashNode : ENode → Nat
  | .bvar i => i
  | .app op kids => kids.foldl (fun h k => h * 31 + k + 1) (KernelOp.payloadMix op).toNat

/-- Append a node whose children already exist. -/
@[expose] def push (g : EGraph E U) (n : ENode) (hk : ∀ k ∈ n.kids, k < g.nodes.size) :
    EGraph E U where
  nodes := g.nodes.push n
  terms := g.terms.push (nodeTerm g.termOf n)
  parent := g.parent.push g.nodes.size
  buckets := g.buckets.modify (hashNode n % bucketCount) (g.nodes.size :: ·)
  log := g.log
  fired := g.fired
  size_t := by rw [Array.size_push, Array.size_push, g.size_t]
  size_p := by rw [Array.size_push, Array.size_push, g.size_p]
  kids_lt := by
    intro i k hin
    rw [nodeAt_push] at hin
    split at hin
    · rename_i e
      subst e
      exact hk k hin
    · exact g.kids_lt i k hin
  term_eq := by
    intro i
    rw [termAt_push, nodeAt_push, g.size_t]
    have stable : ∀ k, k < g.nodes.size →
        termAt (g.terms.push (nodeTerm g.termOf n)) k = termAt g.terms k := by
      intro k hlt
      exact termAt_push_ne _ _ (by rw [g.size_t]; exact Nat.ne_of_lt hlt)
    split
    · exact nodeTerm_congr n (fun k hin => (stable k (hk k hin)).symm)
    · rw [g.term_eq i]
      exact nodeTerm_congr _ (fun k hin => (stable k (g.kid_lt_size hin)).symm)
  parent_lt := by
    intro i hi
    rw [Array.size_push] at hi ⊢
    rw [parentAt_push, g.size_p]
    split
    · exact Nat.lt_succ_self _
    · rename_i ne
      exact Nat.lt_succ_of_lt (g.parent_lt i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) ne))
  parent_conv := by
    intro i
    rw [parentAt_push, g.size_p]
    split
    · rename_i e
      rw [e]
      exact .refl _
    · rename_i ne
      have keep : ∀ k, k ≠ g.nodes.size →
          termAt (g.terms.push (nodeTerm g.termOf n)) k = termAt g.terms k := by
        intro k hne
        exact termAt_push_ne _ _ (by rw [g.size_t]; exact hne)
      have pne : parentAt g.parent i ≠ g.nodes.size := by
        rcases Nat.lt_or_ge i g.nodes.size with lt | ge
        · exact Nat.ne_of_lt (g.parent_lt i lt)
        · rw [parentAt_ge (by rw [g.size_p]; exact ge)]
          exact ne
      rw [keep i ne, keep _ pne]
      exact g.parent_conv i

@[expose] def lookup (g : EGraph E U) (n : ENode) : Option Nat :=
  ((g.buckets[hashNode n % bucketCount]?).getD []).find? (fun c => decide (g.nodes[c]? = some n))

theorem lookup_spec {g : EGraph E U} {n : ENode} {c : Nat} (h : g.lookup n = some c) :
    g.nodes[c]? = some n := by
  unfold lookup at h
  have found := List.find?_some h
  exact of_decide_eq_true found

/-- Exact hash-consing: an existing identifier is returned only after its
stored node has been compared with the requested one. -/
@[expose] def addNode (g : EGraph E U) (n : ENode) : EGraph E U × Nat :=
  match g.lookup n with
  | some c => (g, c)
  | none =>
    if hk : ∀ k ∈ n.kids, k < g.nodes.size then (g.push n hk, g.nodes.size) else (g, 0)

/-- `g'` has every identifier of `g` with the same term. -/
structure Ext (g g' : EGraph E U) : Prop where
  size_le : g.nodes.size ≤ g'.nodes.size
  term : ∀ i, i < g.nodes.size → g'.termOf i = g.termOf i

theorem Ext.refl (g : EGraph E U) : Ext g g := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Ext.trans {g₁ g₂ g₃ : EGraph E U} (a : Ext g₁ g₂) (b : Ext g₂ g₃) : Ext g₁ g₃ :=
  ⟨Nat.le_trans a.size_le b.size_le, fun i hi =>
    (b.term i (Nat.lt_of_lt_of_le hi a.size_le)).trans (a.term i hi)⟩

theorem Ext.of_same {g g' : EGraph E U} (h : g'.nodes = g.nodes ∧ g'.terms = g.terms) : Ext g g' :=
  ⟨by rw [h.1]; exact Nat.le_refl _, fun i _ => by unfold termOf; rw [h.2]⟩

theorem unionEv_ext (g : EGraph E U) (a b : Nat) (ev) (kind : EvKind) :
    Ext g (g.unionEv a b ev kind) := Ext.of_same (unionEv_nodes ..)

theorem congUnion_ext (g : EGraph E U) (i j : Nat) : Ext g (g.congUnion i j) :=
  Ext.of_same (congUnion_nodes ..)

theorem push_ext (g : EGraph E U) (n : ENode) (hk : ∀ k ∈ n.kids, k < g.nodes.size) :
    Ext g (g.push n hk) ∧ (g.push n hk).termOf g.nodes.size = nodeTerm g.termOf n := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change g.nodes.size ≤ (g.nodes.push n).size
    rw [Array.size_push]
    exact Nat.le_succ _
  · intro i hi
    change termAt (g.terms.push _) i = termAt g.terms i
    exact termAt_push_ne _ _ (by rw [g.size_t]; exact Nat.ne_of_lt hi)
  · change termAt (g.terms.push _) g.nodes.size = _
    rw [← g.size_t]
    exact termAt_push_self _ _

theorem addNode_spec (g : EGraph E U) (n : ENode) (hk : ∀ k ∈ n.kids, k < g.nodes.size) :
    Ext g (g.addNode n).1 ∧ (g.addNode n).2 < (g.addNode n).1.nodes.size ∧
      (g.addNode n).1.termOf (g.addNode n).2 = nodeTerm g.termOf n := by
  unfold addNode
  cases hl : g.lookup n with
  | some c =>
    have at_c := lookup_spec hl
    have lt : c < g.nodes.size := (Array.getElem?_eq_some_iff.mp at_c).choose
    refine ⟨Ext.refl g, lt, ?_⟩
    change g.termOf c = _
    rw [g.termOf_eq c]
    unfold nodeOf nodeAt
    rw [at_c]
    rfl
  | none =>
    dsimp only
    split
    · rename_i hk'
      refine ⟨(push_ext g n hk').1, ?_, (push_ext g n hk').2⟩
      change g.nodes.size < (g.nodes.push n).size
      rw [Array.size_push]
      exact Nat.lt_succ_self _
    · rename_i no
      exact absurd hk no

mutual
  /-- Intern a term bottom-up. The returned identifier names exactly that term. -/
  @[expose] def addTerm (g : EGraph E U) : ABT → EGraph E U × Nat
    | .bvar i => g.addNode (.bvar i)
    | .node op kids =>
      let r := addKids g kids
      r.1.addNode (.app op r.2)

  @[expose] def addKids (g : EGraph E U) : {ks : List Nat} → ScopedKids ks → EGraph E U × List Nat
    | _, .nil => (g, [])
    | _, .cons _ t rest =>
      let r₁ := addTerm g t
      let r₂ := addKids r₁.1 rest
      (r₂.1, r₁.2 :: r₂.2)
end

mutual
  theorem addTerm_spec (g : EGraph E U) : (t : ABT) →
      Ext g (addTerm g t).1 ∧ (addTerm g t).2 < (addTerm g t).1.nodes.size ∧
        (addTerm g t).1.termOf (addTerm g t).2 = t
    | .bvar i => by
      have h := addNode_spec g (.bvar i) (by intro k hk; cases hk)
      exact ⟨h.1, h.2.1, h.2.2⟩
    | .node op kids => by
      have hk := addKids_spec g kids
      have hn := addNode_spec (addKids g kids).1 (.app op (addKids g kids).2) hk.2.1
      refine ⟨hk.1.trans hn.1, hn.2.1, ?_⟩
      simp only [addTerm]
      rw [hn.2.2]
      simp only [nodeTerm]
      rw [hk.2.2]

  theorem addKids_spec (g : EGraph E U) : {ks : List Nat} → (kids : ScopedKids ks) →
      Ext g (addKids g kids).1 ∧ (∀ k ∈ (addKids g kids).2, k < (addKids g kids).1.nodes.size) ∧
        kidsOf (addKids g kids).1.termOf ks (addKids g kids).2 = kids
    | _, .nil => ⟨Ext.refl g, (fun k hk => by cases hk), rfl⟩
    | _, .cons k t rest => by
      have h₁ := addTerm_spec g t
      have h₂ := addKids_spec (addTerm g t).1 rest
      refine ⟨h₁.1.trans h₂.1, ?_, ?_⟩
      · intro j hj
        simp only [addKids, List.mem_cons] at hj
        rcases hj with rfl | hj
        · exact Nat.lt_of_lt_of_le h₁.2.1 h₂.1.size_le
        · exact h₂.2.1 j hj
      · simp only [addKids, kidsOf]
        rw [h₂.1.term _ h₁.2.1, h₁.2.2, h₂.2.2]
end

/-! ### Memo of attempted rule instances

A rule's right side is a function of the terms bound to its metavariables,
and an identifier's term never changes. Retrying an instance is therefore
pointless, and the planner consults this table to skip it. -/

@[expose] def firedSlot (key : UInt64) (ids : List Nat) : Nat :=
  (ids.foldl (fun h i => h * 31 + i + 1) key.toNat) % bucketCount

@[expose] def wasFired (g : EGraph E U) (key : UInt64) (ids : List Nat) : Bool :=
  ((g.fired[firedSlot key ids]?).getD []).contains (key, ids)

@[expose] def markFired (g : EGraph E U) (key : UInt64) (ids : List Nat) : EGraph E U :=
  { g with fired := g.fired.modify (firedSlot key ids) ((key, ids) :: ·) }

theorem markFired_ext (g : EGraph E U) (key : UInt64) (ids : List Nat) :
    Ext g (g.markFired key ids) := Ext.of_same ⟨rfl, rfl⟩

/-! ### Extraction -/

/-- Read children through a caller-supplied partial reader, with the padding
convention of `kidsOf`. -/
@[expose] def extractKidsWith (ex : Nat → Option ABT) : (ks : List Nat) → List Nat → Option (ScopedKids ks)
  | [], _ => some .nil
  | k :: ks, [] => (extractKidsWith ex ks []).map (.cons k (.bvar 0))
  | k :: ks, i :: is =>
    match ex i, extractKidsWith ex ks is with
    | some t, some r => some (.cons k t r)
    | _, _ => none

/-- Build a term for the class of `c` from the member proposed by `choice`.
The member is used only if it has the same representative as `c`. -/
@[expose] def extract (g : EGraph E U) (choice : Nat → Nat) : Nat → Nat → Option ABT
  | 0, _ => none
  | fuel + 1, c =>
    let m := choice (g.find c)
    if g.find m = g.find c then
      match g.nodeOf m with
      | .bvar i => some (.bvar i)
      | .app op is => (extractKidsWith (fun k => extract g choice fuel k) op.valence is).map (.node op)
    else none

theorem extractKidsWith_conv {f : Nat → ABT} {ex : Nat → Option ABT}
    (h : ∀ i t, ex i = some t → ConvRel E U t (f i)) :
    (ks is : List Nat) → {kids : ScopedKids ks} → extractKidsWith ex ks is = some kids →
      ConvRelKids E U kids (kidsOf f ks is)
  | [], _, _, e => by
    simp only [extractKidsWith] at e
    cases e
    exact .nil
  | k :: ks, [], _, e => by
    simp only [extractKidsWith, Option.map_eq_some_iff] at e
    obtain ⟨r, hr, rfl⟩ := e
    exact .cons k (.refl _) (extractKidsWith_conv h ks [] hr)
  | k :: ks, i :: is, _, e => by
    simp only [extractKidsWith] at e
    cases hx : ex i with
    | none => rw [hx] at e; cases e
    | some t =>
      cases hr : extractKidsWith ex ks is with
      | none => rw [hx, hr] at e; cases e
      | some r =>
        rw [hx, hr] at e
        cases e
        exact .cons k (h i t hx) (extractKidsWith_conv h ks is hr)

/-- Whatever the choice function and fuel, an extracted term is convertible
with the term named by the requested identifier. -/
theorem extract_conv (g : EGraph E U) (choice : Nat → Nat) : (fuel c : Nat) → {t : ABT} →
    extract g choice fuel c = some t → ConvRel E U t (g.termOf c)
  | 0, _, _, e => by cases e
  | fuel + 1, c, t, e => by
    simp only [extract] at e
    split at e
    · rename_i same
      have member : ConvRel E U (g.termOf (choice (g.find c))) (g.termOf c) :=
        g.conv_of_find_eq same
      rw [g.termOf_eq (choice (g.find c))] at member
      cases hn : g.nodeOf (choice (g.find c)) with
      | bvar i =>
        rw [hn] at e member
        cases e
        exact member
      | app op is =>
        rw [hn] at e member
        simp only [Option.map_eq_some_iff] at e
        obtain ⟨kids, hk, rfl⟩ := e
        exact .trans (.congNode op (extractKidsWith_conv
          (fun i u hu => extract_conv g choice fuel i hu) op.valence is hk)) member
    · cases e

end EGraph

end Aurora.Rewrite.EqSat
end
