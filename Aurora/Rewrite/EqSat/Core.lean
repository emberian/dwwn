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
link is `link`, reached only through `unionEv`, which takes a `ConvRel` proof
between the two terms. The proof is erased at run time; the invariant it
maintains is not optional. A link always points from a larger identifier to
a smaller one (`parent_le`), so `find` reaches a root (`find_root`).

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

/-- What justified a merge. Read only by the certificate emitter. The first
five have a conversion-tape step the kernel replays. `proofOnly` marks a
merge whose only justification is a Lean proof of the rule's equation: it
extends the equivalence soundly and has no kernel form. -/
inductive EvKind where
  | ring
  | fold
  | beta
  | delta
  | cong
  | proofOnly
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
  parent_le : ∀ i, parentAt parent i ≤ i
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
  parent_le := by intro i; rw [parentAt_ge (Nat.zero_le _)]; exact Nat.le_refl _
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

theorem findAux_step (parent : Array Nat) (fuel i : Nat) :
    findAux parent (fuel + 1) i =
      if parentAt parent i = i then i else findAux parent fuel (parentAt parent i) := by
  simp only [findAux]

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

theorem find_lt (g : EGraph E U) {i : Nat} (h : i < g.nodes.size) : g.find i < g.nodes.size :=
  findAux_lt g _ i h

/-- Links point downwards, so one more unit of fuel changes nothing once the
fuel exceeds the identifier. -/
theorem findAux_succ (g : EGraph E U) : (fuel i : Nat) → i < fuel →
    findAux g.parent (fuel + 1) i = findAux g.parent fuel i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, i, h => by
    rw [findAux_step g.parent (fuel + 1) i, findAux_step g.parent fuel i]
    by_cases hp : parentAt g.parent i = i
    · rw [ite_eq_left hp, ite_eq_left hp]
    · rw [ite_eq_right hp, ite_eq_right hp]
      have lt : parentAt g.parent i < i := Nat.lt_of_le_of_ne (g.parent_le i) hp
      exact findAux_succ g fuel _ (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ h))

/-- `find` satisfies its recursion equation: the fuel never runs out. -/
theorem find_eq (g : EGraph E U) (i : Nat) :
    g.find i = if parentAt g.parent i = i then i else g.find (parentAt g.parent i) := by
  unfold find
  rcases Nat.lt_or_ge i g.parent.size with lt | ge
  · obtain ⟨n, hn⟩ : ∃ n, g.parent.size = n + 1 := ⟨g.parent.size - 1, by omega⟩
    rw [hn, findAux_step]
    by_cases hp : parentAt g.parent i = i
    · rw [ite_eq_left hp, ite_eq_left hp]
    · rw [ite_eq_right hp, ite_eq_right hp]
      have plt : parentAt g.parent i < i := Nat.lt_of_le_of_ne (g.parent_le i) hp
      exact (findAux_succ g n _ (by omega)).symm
  · have self := parentAt_ge ge
    rw [ite_eq_left self]
    cases hs : g.parent.size with
    | zero => rfl
    | succ n => rw [findAux_step, ite_eq_left self]

/-- The representative is its own parent. -/
theorem find_root (g : EGraph E U) (i : Nat) : parentAt g.parent (g.find i) = g.find i := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    rw [g.find_eq i]
    by_cases hp : parentAt g.parent i = i
    · rw [ite_eq_left hp]; exact hp
    · rw [ite_eq_right hp]
      exact ih _ (Nat.lt_of_le_of_ne (g.parent_le i) hp)

theorem find_find (g : EGraph E U) (i : Nat) : g.find (g.find i) = g.find i := by
  rw [g.find_eq (g.find i), ite_eq_left (g.find_root i)]

theorem find_ge (g : EGraph E U) {i : Nat} (h : g.nodes.size ≤ i) : g.find i = i := by
  rw [g.find_eq i, ite_eq_left (parentAt_ge (by rw [g.size_p]; exact h))]

/-! ### Merging requires evidence -/

/-- The only writer of parent links: from a larger identifier to a smaller
one whose term is convertible with it. -/
@[expose] def link (g : EGraph E U) (hi lo : Nat) (lt : lo < hi) (inb : hi < g.nodes.size)
    (ev : ConvRel E U (g.termOf hi) (g.termOf lo)) (event : Event) : EGraph E U :=
  { g with
    parent := g.parent.setIfInBounds hi lo
    log := g.log.push event
    size_p := by rw [Array.size_setIfInBounds]; exact g.size_p
    parent_lt := by
      intro i hlt
      rw [parentAt_set _ _ (by rw [g.size_p]; exact inb)]
      split
      · exact Nat.lt_trans lt inb
      · exact g.parent_lt i hlt
    parent_le := by
      intro i
      rw [parentAt_set _ _ (by rw [g.size_p]; exact inb)]
      split
      · rename_i e
        rw [e]
        exact Nat.le_of_lt lt
      · exact g.parent_le i
    parent_conv := by
      intro i
      rw [parentAt_set _ _ (by rw [g.size_p]; exact inb)]
      split
      · rename_i e
        rw [e]
        exact ev
      · exact g.parent_conv i }

/-- Merge the classes of two identifiers. The proof argument relates the two
named terms; nothing else can extend the equivalence. The larger of the two
representatives is linked to the smaller, and the event is logged only when
the classes were distinct. -/
@[expose] def unionEv (g : EGraph E U) (a b : Nat)
    (ev : ConvRel E U (g.termOf a) (g.termOf b)) (kind : EvKind) : EGraph E U :=
  if h : g.find a < g.find b ∧ g.find b < g.nodes.size then
    g.link (g.find b) (g.find a) h.1 h.2
      (.trans (.symm (g.find_conv b)) (.trans (.symm ev) (g.find_conv a))) ⟨kind, a, b⟩
  else if h : g.find b < g.find a ∧ g.find a < g.nodes.size then
    g.link (g.find a) (g.find b) h.1 h.2
      (.trans (.symm (g.find_conv a)) (.trans ev (g.find_conv b))) ⟨kind, a, b⟩
  else g

theorem unionEv_nodes (g : EGraph E U) (a b : Nat) (ev) (kind : EvKind) :
    (g.unionEv a b ev kind).nodes = g.nodes ∧ (g.unionEv a b ev kind).terms = g.terms := by
  unfold unionEv
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

/-! ### Congruence -/

/-- A node with its children replaced by their class representatives. -/
@[expose] def sigOf (root : Nat → Nat) : ENode → ENode
  | .bvar i => .bvar i
  | .app op is => .app op (is.map root)

/-- Two identifiers whose nodes agree up to child representatives name
convertible terms. -/
theorem conv_of_sig_eq (g : EGraph E U) {i j : Nat}
    (h : sigOf g.find (g.nodeOf i) = sigOf g.find (g.nodeOf j)) :
    ConvRel E U (g.termOf i) (g.termOf j) := by
  rw [g.termOf_eq i, g.termOf_eq j]
  cases hi : g.nodeOf i with
  | bvar v =>
    cases hj : g.nodeOf j with
    | bvar w =>
      rw [hi, hj] at h
      simp only [sigOf, ENode.bvar.injEq] at h
      rw [h]
      exact .refl _
    | app op js =>
      rw [hi, hj] at h
      change ENode.bvar v = ENode.app op (js.map g.find) at h
      cases h
  | app op is =>
    cases hj : g.nodeOf j with
    | bvar w =>
      rw [hi, hj] at h
      change ENode.app op (is.map g.find) = ENode.bvar w at h
      cases h
    | app op' js =>
      rw [hi, hj] at h
      simp only [sigOf, ENode.app.injEq] at h
      obtain ⟨rfl, e⟩ := h
      exact .congNode op (kidsOf_conv g.find_conv op.valence is js e)

/-- Merge two identifiers whose nodes carry the same operator and children
with pairwise equal representatives. A failed check leaves the bank unchanged. -/
@[expose] def congUnion (g : EGraph E U) (i j : Nat) : EGraph E U :=
  if h : sigOf g.find (g.nodeOf i) = sigOf g.find (g.nodeOf j) then
    g.unionEv i j (g.conv_of_sig_eq h) .cong
  else g

theorem congUnion_nodes (g : EGraph E U) (i j : Nat) :
    (g.congUnion i j).nodes = g.nodes ∧ (g.congUnion i j).terms = g.terms := by
  unfold congUnion
  split
  · exact unionEv_nodes ..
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
  parent_le := by
    intro i
    rw [parentAt_push, g.size_p]
    split
    · rename_i e
      rw [e]
      exact Nat.le_refl _
    · exact g.parent_le i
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

/-! ### What a class represents -/

mutual
  /-- The class of `c` has a member with the term's operator whose child
  classes represent the term's children, recursively. A missing child reads
  as `.bvar 0`, the convention of `kidsOf`. -/
  @[expose] def Represents (g : EGraph E U) : ABT → Nat → Prop
    | .bvar i, c => ∃ m, m < g.nodes.size ∧ g.find m = g.find c ∧ g.nodeOf m = .bvar i
    | .node op kids, c => ∃ m is, m < g.nodes.size ∧ g.find m = g.find c ∧
        g.nodeOf m = .app op is ∧ RepresentsKids g kids is

  @[expose] def RepresentsKids (g : EGraph E U) : {ks : List Nat} → ScopedKids ks → List Nat → Prop
    | _, .nil, _ => True
    | _, .cons _ t rest, [] => t = .bvar 0 ∧ RepresentsKids g rest []
    | _, .cons _ t rest, i :: is => Represents g t i ∧ RepresentsKids g rest is
end

theorem representsKids_kidsOf (g : EGraph E U) : (ks is : List Nat) →
    (∀ k ∈ is, g.Represents (g.termOf k) k) → g.RepresentsKids (kidsOf g.termOf ks is) is
  | [], _, _ => by
    simp only [kidsOf, RepresentsKids]
  | k :: ks, [], _ => by
    simp only [kidsOf, RepresentsKids]
    exact ⟨trivial, representsKids_kidsOf g ks [] (fun _ hk => by cases hk)⟩
  | k :: ks, i :: is, h => by
    simp only [kidsOf, RepresentsKids]
    exact ⟨h i List.mem_cons_self,
      representsKids_kidsOf g ks is (fun j hj => h j (List.mem_cons_of_mem _ hj))⟩

/-- Every identifier's own term is represented by its class. -/
theorem represents_termOf (g : EGraph E U) (i : Nat) :
    i < g.nodes.size → g.Represents (g.termOf i) i := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro lt
    rw [g.termOf_eq i]
    cases hn : g.nodeOf i with
    | bvar v =>
      simp only [nodeTerm, Represents]
      exact ⟨i, lt, rfl, hn⟩
    | app op is =>
      simp only [nodeTerm, Represents]
      refine ⟨i, is, lt, rfl, hn, representsKids_kidsOf g _ _ ?_⟩
      intro k hk
      have mem : k ∈ (g.nodeOf i).kids := by rw [hn]; exact hk
      have klt : k < i := g.kids_lt i k mem
      exact ih k klt (Nat.lt_trans klt lt)

mutual
  /-- Everything a class represents is convertible with the term of any of
  its identifiers. -/
  theorem represents_conv (g : EGraph E U) : (t : ABT) → (c : Nat) → g.Represents t c →
      ConvRel E U t (g.termOf c)
    | .bvar i, c, h => by
      simp only [Represents] at h
      obtain ⟨m, _, same, hn⟩ := h
      have member := g.conv_of_find_eq same
      rw [g.termOf_eq m, hn] at member
      exact member
    | .node op kids, c, h => by
      simp only [Represents] at h
      obtain ⟨m, is, _, same, hn, hk⟩ := h
      have member := g.conv_of_find_eq same
      rw [g.termOf_eq m, hn] at member
      exact .trans (.congNode op (representsKids_conv g kids is hk)) member

  theorem representsKids_conv (g : EGraph E U) : {ks : List Nat} → (kids : ScopedKids ks) →
      (is : List Nat) → g.RepresentsKids kids is → ConvRelKids E U kids (kidsOf g.termOf ks is)
    | _, .nil, _, _ => .nil
    | _, .cons k t rest, [], h => by
      simp only [RepresentsKids] at h
      obtain ⟨rfl, hr⟩ := h
      simp only [kidsOf]
      exact .cons k (.refl _) (representsKids_conv g rest [] hr)
    | _, .cons k t rest, i :: is, h => by
      simp only [RepresentsKids] at h
      simp only [kidsOf]
      exact .cons k (represents_conv g t i h.1) (representsKids_conv g rest is h.2)
end

/-! ### Shared input subterms

A cached result has to replay without changing the bank, including after
other children have been added. Only successful lookups must be stable.
Even a stale bucket entry naming the next free index can start matching
only the new node, which had no previous hit.
-/

private structure Keeps (g u : EGraph E U) : Prop where
  size : g.buckets.size = u.buckets.size
  hit : ∀ n i, g.lookup n = some i → u.lookup n = some i

private theorem Keeps.refl (g : EGraph E U) : Keeps g g := ⟨rfl, fun _ _ e => e⟩

private theorem Keeps.trans {g u v : EGraph E U} (a : Keeps g u) (b : Keeps u v) : Keeps g v :=
  ⟨a.size.trans b.size, fun n i e => b.hit n i (a.hit n i e)⟩

private theorem lookup_push (g : EGraph E U) (n q : ENode) (hk : ∀ k ∈ n.kids, k < g.nodes.size)
    (wide : bucketCount ≤ g.buckets.size) :
    (g.push n hk).lookup q = if n = q then some g.nodes.size else g.lookup q := by
  have lt : hashNode q % bucketCount < g.buckets.size :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) wide
  simp only [lookup, push, Array.getElem?_modify, Array.getElem?_eq_getElem lt]
  by_cases eq : n = q
  · subst q
    simp
  · have pred :
        (fun c : Nat => decide ((g.nodes.push n)[c]? = some q)) =
          (fun c : Nat => decide (g.nodes[c]? = some q)) := by
      funext c
      rw [Array.getElem?_push]
      split
      · next same => subst c; simp [eq]
      · rfl
    erw [pred, ite_eq_right eq]
    split
    · simp
    · rfl

private def Cached {α : Type} (f : EGraph E U → EGraph E U × α) (u : EGraph E U) (x : α) : Prop :=
  ∀ v, Keeps u v → f v = (v, x)

private structure Imported {α : Type} (f : EGraph E U → EGraph E U × α)
    (g u : EGraph E U) (x : α) : Prop where
  result : f g = (u, x)
  keeps : Keeps g u
  cached : Cached f u x

private theorem imported_node (g : EGraph E U) (n : ENode) (hk : ∀ k ∈ n.kids, k < g.nodes.size)
    (wide : bucketCount ≤ g.buckets.size) :
    Imported (fun s => s.addNode n) g (g.addNode n).1 (g.addNode n).2 := by
  have hits : Keeps g (g.addNode n).1 ∧ (g.addNode n).1.lookup n = some (g.addNode n).2 := by
    unfold addNode
    cases e : g.lookup n with
    | some i => exact ⟨.refl g, e⟩
    | none =>
      simp only [dite_eq_left hk]
      refine ⟨⟨by simp [push], ?_⟩, by rw [lookup_push g n n hk wide, ite_eq_left rfl]⟩
      intro q i h
      have ne : n ≠ q := by rintro rfl; rw [e] at h; contradiction
      rw [lookup_push g n q hk wide, ite_eq_right ne, h]
  refine ⟨rfl, hits.1, ?_⟩
  intro v hv
  simp only [addNode, hv.hit _ _ hits.2]

private abbrev ImportCache (g : EGraph E U) :=
  { c : NatIndex (ABT × Nat) // ∀ (key : Nat) (e : ABT × Nat), c[key]? = some e → Cached (fun s => s.addTerm e.1) g e.2 }

private def carry {g u : EGraph E U} (c : ImportCache g) (h : Keeps g u) : ImportCache u :=
  ⟨c.val, fun key e found v hv => c.property key e found v (h.trans hv)⟩

private def remember {g : EGraph E U} (c : ImportCache g) (key : Nat) (t : ABT) (i : Nat)
    (h : Cached (fun s => s.addTerm t) g i) : ImportCache g :=
  ⟨c.val.insert key (t,i), by
    intro k e he
    rw [NatIndex.getElem?_insert] at he
    split at he
    · cases Option.some.inj he; exact h
    · exact c.property k e he⟩

private def reuse (g : EGraph E U) (c : ImportCache g) (key : Nat) (t : ABT) :
    Option {i : Nat // Imported (fun s => s.addTerm t) g g i} :=
  match found : c.val[key]? with
  | none => none
  | some e =>
    if eq : sharedChildEq e.1 t then
      some ⟨e.2, by
        have ok := c.property key e found
        rw [eq_of_abtEq eq] at ok
        exact ⟨ok g (.refl g), .refl g, ok⟩⟩
    else none

/- The address selects a candidate only. A hit requires ABT equality and
the continuation returns a unique answer, so no address leaks into the bank. -/
mutual
  private def importTerm {R : Type} [Subsingleton R] (t : ABT) (g : EGraph E U)
      (wide : bucketCount ≤ g.buckets.size) (c : ImportCache g)
      (k : ∀ u i, ImportCache u → Imported (fun s => s.addTerm t) g u i → R) : R :=
    withPtrAddr t (fun addr =>
      let key := addr.toNat
      match reuse g c key t with
      | some hit => k g hit.val c hit.property
      | none =>
        let save := fun u i (mem : ImportCache u) (d : Imported (fun s => s.addTerm t) g u i) =>
          k u i (remember mem key t i d.cached) d
        match t, save with
        | .bvar i, put =>
          let r := g.addNode (.bvar i)
          have d := imported_node g (.bvar i) (by intro j hj; cases hj) wide
          put r.1 r.2 (carry c d.keeps) ⟨rfl, d.keeps, fun v hv => d.cached v hv⟩
        | .node op xs, put =>
          importKids xs g wide c fun u ids mem a =>
            let r := u.addNode (.app op ids)
            have hk : ∀ j ∈ ids, j < u.nodes.size := by
              have h := (addKids_spec g xs).2.1
              rw [a.result] at h
              exact h
            have d := imported_node u (.app op ids) hk (a.keeps.size ▸ wide)
            put r.1 r.2 (carry mem d.keeps) ⟨by rw [addTerm, a.result],
              a.keeps.trans d.keeps, by
                intro v hv
                simp only [addTerm, a.cached v (d.keeps.trans hv)]
                exact d.cached v hv⟩)
      (fun _ _ => Subsingleton.elim _ _)
  termination_by structural t

  private def importKids {R : Type} [Subsingleton R] {ns : List Nat} (xs : ScopedKids ns)
      (g : EGraph E U) (wide : bucketCount ≤ g.buckets.size) (c : ImportCache g)
      (k : ∀ u ids, ImportCache u → Imported (fun s => s.addKids xs) g u ids → R) : R :=
    match xs, k with
    | .nil, done => done g [] c ⟨rfl, .refl g, fun _ _ => rfl⟩
    | .cons _ t ts, done =>
      importTerm t g wide c fun u i mem a =>
        importKids ts u (a.keeps.size ▸ wide) mem fun v ids mem' b =>
          done v (i :: ids) mem' ⟨by simp only [addKids, a.result, b.result],
            a.keeps.trans b.keeps, by
              intro w hw
              simp only [addKids, a.cached w (b.keeps.trans hw), b.cached w hw]⟩
  termination_by structural xs
end

private def importRoot (g : EGraph E U) (t : ABT) : {r // r = g.addTerm t} :=
  if wide : bucketCount ≤ g.buckets.size then
    letI : Subsingleton {r // r = g.addTerm t} :=
      ⟨fun a b => Subtype.ext (a.property.trans b.property.symm)⟩
    importTerm t g wide ⟨∅, by intro k e h; simp at h⟩ fun u i _ d => ⟨(u,i), d.result.symm⟩
  else
    -- A short bucket array can force the same term to be inserted twice.
    ⟨g.addTerm t, rfl⟩

/-- Reuse already interned subterms, preserving the full bank and allocation order. -/
def addTermFast (g : EGraph E U) (t : ABT) : EGraph E U × Nat := (importRoot g t).val

@[csimp] theorem addTerm_csimp : @addTerm = @addTermFast := by
  funext E U g t
  exact (importRoot g t).property.symm

/-! ### Shared extraction

A selected class can occur at different depths. Cache its tree together
with the *least* fuel that produces it. This preserves failures when a
shallower branch reaches that class first. The first failed child aborts
the extraction, so even an invalid or cyclic choice cannot duplicate work
by repeatedly following a failing sibling.
-/

private def atHeight {α : Type} (x : α) (height fuel : Nat) : Option α :=
  if height ≤ fuel then some x else none

private inductive Built {α : Type} (f : Nat → Option α) (fuel : Nat) where
  | fail (h : f fuel = none)
  | ready (x : α) (height : Nat) (h : ∀ n, f n = atHeight x height n)

private def Built.read {α : Type} {f : Nat → Option α} {fuel : Nat}
    (r : Built f fuel) : {x // x = f fuel} :=
  match r with
  | .fail h => ⟨none, h.symm⟩
  | .ready x d h => ⟨atHeight x d fuel, (h fuel).symm⟩

private abbrev ReadCache (g : EGraph E U) (choice : Nat → Nat) :=
  {m : NatIndex (ABT × Nat) // ∀ (i : Nat) (p : ABT × Nat), m[i]? = some p →
    ∀ f, g.extract choice f i = atHeight p.1 p.2 f}

private theorem extract_root (g : EGraph E U) (choice : Nat → Nat) (i f : Nat) :
    g.extract choice f (g.find i) = g.extract choice f i := by
  cases f with
  | zero => rfl
  | succ f => simp only [extract, g.find_find]

private def saveRead {g : EGraph E U} {choice : Nat → Nat}
    (c : ReadCache g choice) (i : Nat) (t : ABT) (d : Nat)
    (h : ∀ n, g.extract choice n i = atHeight t d n) : ReadCache g choice :=
  ⟨c.val.insert (g.find i) (t,d), by
    intro j p hj
    simp only [NatIndex.getElem?_insert, beq_iff_eq] at hj
    split at hj
    · next e =>
      subst j
      cases Option.some.inj hj
      intro f
      rw [extract_root]
      exact h f
    · exact c.property j p hj⟩

private def buildKids {g : EGraph E U} {choice : Nat → Nat} (fuel : Nat)
    (visit : ∀ i, ReadCache g choice →
      ReadCache g choice × Built (fun n => g.extract choice n i) fuel) :
    (ks is : List Nat) → ReadCache g choice → ReadCache g choice ×
      Built (fun n => extractKidsWith (g.extract choice n) ks is) fuel
  | [], _, c => (c, .ready .nil 0 (fun n => by simp [extractKidsWith, atHeight]))
  | k :: ks, [], c =>
    match buildKids fuel visit ks [] c with
    | (mem, .fail h) => (mem, .fail (by simp only [extractKidsWith, h, Option.map_none]))
    | (mem, .ready ts d h) =>
      (mem, .ready (.cons k (.bvar 0) ts) d (fun n => by
        rw [extractKidsWith, h]
        unfold atHeight
        split <;> rfl))
  | k :: ks, i :: is, c =>
    match visit i c with
    | (mem, .fail h) => (mem, .fail (by rw [extractKidsWith, h]))
    | (mem, .ready t d h) =>
      match buildKids fuel visit ks is mem with
      | (mem', .fail h') => (mem', .fail (by
        rw [extractKidsWith, h']
        cases g.extract choice fuel i <;> rfl))
      | (mem', .ready ts e h') =>
        (mem', .ready (.cons k t ts) (max d e) (fun n => by
          rw [extractKidsWith, h, h']
          simp only [atHeight, Nat.max_le]
          by_cases hd : d ≤ n <;> by_cases he : e ≤ n <;> simp [hd, he]))

private def buildClass (g : EGraph E U) (choice : Nat → Nat) :
    (fuel i : Nat) → ReadCache g choice →
      ReadCache g choice × Built (fun n => g.extract choice n i) fuel
  | 0, _, c => (c, .fail rfl)
  | fuel+1, i, c =>
    match hit : c.val[g.find i]? with
    | some p => (c, .ready p.1 p.2 (fun n => (extract_root g choice i n).symm.trans
        (c.property _ _ hit n)))
    | none =>
      let save := fun (mem : ReadCache g choice) (t : ABT) (d : Nat)
          (h : ∀ n, g.extract choice n i = atHeight t d n) =>
        (saveRead mem i t d h, Built.ready (f := fun n => g.extract choice n i)
          (fuel := fuel + 1) t d h)
      if same : g.find (choice (g.find i)) = g.find i then
        match node : g.nodeOf (choice (g.find i)) with
        | .bvar j => save c (.bvar j) 1 (by
          intro n
          cases n with
          | zero => rfl
          | succ n => simp only [extract, same, node, ↓reduceIte, atHeight, Nat.succ_le_succ_iff,
              Nat.zero_le])
        | .app op is =>
          match buildKids fuel (buildClass g choice fuel) op.valence is c with
          | (mem, .fail h) => (mem, .fail (by
            simp only [extract, same, node, ↓reduceIte, h, Option.map_none]))
          | (mem, .ready ts d h) => save mem (.node op ts) (d+1) (by
            intro n
            cases n with
            | zero => simp [extract, atHeight]
            | succ n =>
              simp only [extract, same, node, ↓reduceIte, h, atHeight, Nat.succ_le_succ_iff]
              split <;> rfl)
      else (c, .fail (by simp only [extract, same, ↓reduceIte]))

/-- Share the ABT for each representative across all successful child reads. -/
def extractFast (g : EGraph E U) (choice : Nat → Nat) (fuel i : Nat) : Option ABT :=
  (buildClass g choice fuel i ⟨∅, by intro k p h; simp at h⟩).2.read.val

@[csimp] theorem extract_csimp : @extract = @extractFast := by
  funext E U g choice fuel i
  exact (buildClass g choice fuel i ⟨∅, by intro k p h; simp at h⟩).2.read.property.symm

end EGraph

mutual
  /-- Tree cost: a variable costs one, an operator its own cost plus its children's. -/
  @[expose] def treeCost (opCost : KernelOp → Nat) : ABT → Nat
    | .bvar _ => 1
    | .node op kids => opCost op + kidsCost opCost kids

  @[expose] def kidsCost (opCost : KernelOp → Nat) : {ks : List Nat} → ScopedKids ks → Nat
    | _, .nil => 0
    | _, .cons _ t rest => treeCost opCost t + kidsCost opCost rest
end

/-- `f 0 + … + f (k - 1)`: the measure used by the two loops that must end. -/
@[expose] def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumTo f k + f k

theorem sumTo_le {f f' : Nat → Nat} (h : ∀ i, f' i ≤ f i) : ∀ k, sumTo f' k ≤ sumTo f k
  | 0 => Nat.le_refl _
  | k + 1 => Nat.add_le_add (sumTo_le h k) (h k)

theorem sumTo_lt {f f' : Nat → Nat} (h : ∀ i, f' i ≤ f i) {x : Nat} (hx : f' x < f x) :
    ∀ k, x < k → sumTo f' k < sumTo f k
  | 0, lt => absurd lt (Nat.not_lt_zero _)
  | k + 1, lt => by
    simp only [sumTo]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | e
    · exact Nat.add_lt_add_of_lt_of_le (sumTo_lt h hx k l) (h k)
    · subst e
      exact Nat.add_lt_add_of_le_of_lt (sumTo_le h x) hx

end Aurora.Rewrite.EqSat
end
