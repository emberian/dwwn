module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ABTAndCAM.Operators
import all Aurora.Core.ABTAndCAM.Node
import all Aurora.Core.ABTAndCAM.Validation
import all Aurora.Core.ModesAndGrades
import Std.Data.HashMap.Basic
public import Aurora.MicroKernel.AurmHead

/-!
# The arena of a node array

A `CamArena` needs distinct handles to hold distinct terms. The check is made
on the nodes: every node fits the wire with the scopes of its operator, and no
two handles carry the same node record. No term is compared.

That this is enough is `Readback.injective`. A term determines the header of
the node that denotes it and the terms of that node's children
(`NodeAt.termHead`). So two handles with one term have nodes with one header
and, by induction on the handle order, the same child handles. Those nodes are
equal, and equal nodes sit at one handle.
-/

public section

-- Keep generated case dispatch independent of the bit-mask library.
set_option backward.match.sparseCases false

namespace Aurora.MicroKernel.AuroracMicro

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

open Aurora.Proof.PresSquares

/-! ## No two equal nodes -/

/-- A word per node that is equal for equal nodes. It only selects which
pairs are compared in full. -/
@[expose] def nodeKey : AurmCamNode → Nat
  | .bvar i hid => (i * 2 + hid.toNat) % 4294967296
  | .opNode op kids w hid =>
    (op.fields ++ kids.map Prod.snd).foldl (fun k x => (k * 16777619 + x) % 4294967296)
      (w.toNat % 4294967296 + hid.toNat)

/-- The key of every node, in order. -/
@[expose] def nodeKeys (nodes : Array AurmCamNode) : Array Nat :=
  (nodes.toList.map nodeKey).toArray

/-- No handle below `i` carries `nd`. -/
@[expose] def freshBelow (nodes : Array AurmCamNode) (keys : Array Nat) (nd : AurmCamNode)
    (key : Nat) : Nat → Bool
  | 0 => true
  | i + 1 => (keys[i]? != some key || nodes[i]? != some nd) && freshBelow nodes keys nd key i

/-- Each of the first `j` nodes differs from every node before it. -/
@[expose] def distinctBelow (nodes : Array AurmCamNode) (keys : Array Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    (match nodes[j]?, keys[j]? with
     | some nd, some key => freshBelow nodes keys nd key j
     | _, _ => false) && distinctBelow nodes keys j

/-- No two handles carry the same node. The specification compares each
node with its predecessors. Compiled callers use `nodesDistinctFast`. -/
@[expose] def nodesDistinct (nodes : Array AurmCamNode) : Bool :=
  distinctBelow nodes (nodeKeys nodes) nodes.size

private theorem list_getElem_nodeKey :
    (xs : List AurmCamNode) → (i : Nat) → (hi : i < xs.length) →
    (xs.map nodeKey)[i]'(by rw [List.length_map]; exact hi) = nodeKey (xs[i]'hi)
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, hi => list_getElem_nodeKey xs i (Nat.lt_of_succ_lt_succ hi)

theorem nodeKeys_get {nodes : Array AurmCamNode} {i : Nat} {nd : AurmCamNode}
    (h : nodes[i]? = some nd) : (nodeKeys nodes)[i]? = some (nodeKey nd) := by
  obtain ⟨lt, rfl⟩ := Array.getElem?_eq_some_iff.mp h
  have lt' : i < (nodeKeys nodes).size := by
    show i < (nodes.toList.map nodeKey).length
    rw [List.length_map]
    exact lt
  rw [Array.getElem?_eq_getElem lt']
  exact congrArg some (list_getElem_nodeKey nodes.toList i lt)

theorem freshBelow_spec {nodes : Array AurmCamNode} {nd : AurmCamNode} :
    ∀ (j : Nat), freshBelow nodes (nodeKeys nodes) nd (nodeKey nd) j = true →
      ∀ i, i < j → nodes[i]? ≠ some nd
  | 0, _, i, lt, _ => False.elim (Nat.not_lt_zero i lt)
  | j + 1, h, i, lt, hi => by
    simp only [freshBelow, Bool.and_eq_true] at h
    by_cases e : i = j
    · subst e
      simp [nodeKeys_get hi, hi] at h
    · exact freshBelow_spec j h.2 i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) e) hi

theorem distinctBelow_spec {nodes : Array AurmCamNode} :
    ∀ (n : Nat), distinctBelow nodes (nodeKeys nodes) n = true →
      ∀ (j : Nat) (nd : AurmCamNode), j < n → nodes[j]? = some nd → ∀ i, i < j → nodes[i]? ≠ some nd
  | 0, _, j, _, lt, _ => False.elim (Nat.not_lt_zero j lt)
  | n + 1, h, j, nd, lt, hj => by
    simp only [distinctBelow, Bool.and_eq_true] at h
    by_cases e : j = n
    · subst e
      have h1 := h.1
      rw [hj, nodeKeys_get hj] at h1
      exact freshBelow_spec j h1
    · exact distinctBelow_spec n h.2 j nd (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) e) hj

/-- A node array that passes the check has each node at one handle only. -/
theorem nodesDistinct_spec {nodes : Array AurmCamNode} (h : nodesDistinct nodes = true)
    {i j : Nat} {nd : AurmCamNode} (hi : nodes[i]? = some nd) (hj : nodes[j]? = some nd) : i = j := by
  obtain ⟨li, _⟩ := Array.getElem?_eq_some_iff.mp hi
  obtain ⟨lj, _⟩ := Array.getElem?_eq_some_iff.mp hj
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact absurd hi (distinctBelow_spec nodes.size h j nd lj hj i lt)
  · exact eq
  · exact absurd hj (distinctBelow_spec nodes.size h i nd li hi j gt)

theorem nodesDistinct_of {nodes : Array AurmCamNode}
    (unique : ∀ (i j : Nat) (nd : AurmCamNode), nodes[i]? = some nd → nodes[j]? = some nd → i = j) :
    nodesDistinct nodes = true := by
  have fresh : ∀ (j n : Nat) (nd : AurmCamNode) (key : Nat), nodes[n]? = some nd → j ≤ n →
      freshBelow nodes (nodeKeys nodes) nd key j = true := by
    intro j
    induction j with
    | zero => intros; rfl
    | succ j ih =>
      intro n nd key hn le
      rw [freshBelow, ih n nd key hn (by omega), Bool.and_true, Bool.or_eq_true]
      refine .inr (bne_iff_ne.mpr (fun same => ?_))
      have := unique j n nd same hn
      omega
  have go : ∀ n, n ≤ nodes.size → distinctBelow nodes (nodeKeys nodes) n = true := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro le
      have hn : nodes[n]? = some nodes[n] := Array.getElem?_eq_getElem (by omega)
      rw [distinctBelow, hn, nodeKeys_get hn, ih (by omega), Bool.and_true]
      exact fresh n n _ _ hn (Nat.le_refl n)
  exact go nodes.size (Nat.le_refl _)

/-- Sort full structural keys once and compare neighbors. This takes
`O(n log n)` key comparisons even when every `nodeKey` agrees. -/
@[expose] def nodesDistinctFast (nodes : Array AurmCamNode) : Bool :=
  HomoiconicArena.checkUniqueNodes nodes

@[csimp] theorem nodesDistinct_csimp : nodesDistinct = nodesDistinctFast := by
  funext nodes
  rw [Bool.eq_iff_iff, nodesDistinctFast, HomoiconicArena.checkUniqueNodes_iff]
  constructor
  · intro h i j hi hj same
    exact nodesDistinct_spec h (nd := nodes[j])
      (Array.getElem?_eq_some_iff.mpr ⟨hi, same⟩) (Array.getElem?_eq_getElem hj)
  · intro unique
    apply nodesDistinct_of
    intro i j nd hi hj
    obtain ⟨li, ei⟩ := Array.getElem?_eq_some_iff.mp hi
    obtain ⟨lj, ej⟩ := Array.getElem?_eq_some_iff.mp hj
    exact unique i j li lj (ei.trans ej.symm)

/-! ## Distinct nodes read back as distinct terms -/

/-- Representable nodes with one header bind the same variables in each child. -/
theorem scopes_of_head {a b : AurmCamNode} (fa : camFits a = true) (fb : camFits b = true)
    (head : camHead a = camHead b) : (camKids a).map Prod.fst = (camKids b).map Prod.fst := by
  have words : (camFrame a).1 = (camFrame b).1 := congrArg WireHead.words head
  cases a with
  | bvar i hi =>
    cases b with
    | bvar j hj => rfl
    | opNode op ks w h =>
      simp only [camFits, camWidthFits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        beq_iff_eq] at fb
      obtain ⟨⟨⟨⟨_, hf⟩, _⟩, _⟩, hv, _⟩ := fb
      have e := opOfWords_fields op hf hv
      change [0, i.toUInt64] = op.fields.map Nat.toUInt64 at words
      rw [← words, opOfWords_var] at e
      cases e
  | opNode op ks w h =>
    simp only [camFits, camWidthFits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      beq_iff_eq] at fa
    obtain ⟨⟨⟨⟨_, hf⟩, _⟩, _⟩, hv, he⟩ := fa
    have e := opOfWords_fields op hf hv
    cases b with
    | bvar j hj =>
      change op.fields.map Nat.toUInt64 = [0, j.toUInt64] at words
      rw [words, opOfWords_var] at e
      cases e
    | opNode op' ks' w' h' =>
      simp only [camFits, camWidthFits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        beq_iff_eq] at fb
      obtain ⟨⟨⟨⟨_, hf'⟩, _⟩, _⟩, hv', he'⟩ := fb
      have e' := opOfWords_fields op' hf' hv'
      change op.fields.map Nat.toUInt64 = op'.fields.map Nat.toUInt64 at words
      rw [words, e'] at e
      cases Option.some.inj e
      exact he.symm.trans he'

/-- Children with the same scopes and the same terms have the same handles,
when a term below sits at one handle only. -/
theorem kids_eq_of_terms {ts : Array ABT} :
    ∀ (k₁ k₂ : List (Nat × Nat)), k₁.map Prod.fst = k₂.map Prod.fst →
      k₁.map (fun e => ts[e.2]?) = k₂.map (fun e => ts[e.2]?) →
      (∀ x ∈ k₁, x.2 < ts.size) →
      (∀ x ∈ k₁, ∀ y ∈ k₂, ∀ u, ts[x.2]? = some u → ts[y.2]? = some u → x.2 = y.2) → k₁ = k₂
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | (s₁, x) :: k₁, (s₂, y) :: k₂, hs, ht, lt, inj => by
    simp only [List.map_cons, List.cons.injEq] at hs ht
    obtain ⟨rfl, hs⟩ := hs
    have hx : x < ts.size := lt (s₁, x) List.mem_cons_self
    have e : x = y := inj (s₁, x) List.mem_cons_self (s₁, y) List.mem_cons_self ts[x]
      (Array.getElem?_eq_getElem hx) (by rw [← ht.1]; exact Array.getElem?_eq_getElem hx)
    subst e
    rw [kids_eq_of_terms k₁ k₂ hs ht.2 (fun x hx => lt x (List.mem_cons_of_mem _ hx))
      (fun x hx y hy => inj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))]

/-- No handle of a representable arena holds a nullary constructor whose tag
is outside the wire range. Lowering uses such a term as the marker of an
extension node. -/
theorem Readback.no_marker {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    (fits : ∀ (i : Nat) (nd : AurmCamNode), nodes[i]? = some nd → camFits nd = true)
    (h key : Nat) (K : ScopedKids (KernelOp.Con key 0).valence)
    (big : 18446744073709551616 ≤ key) : ts[h]? ≠ some (.node (.Con key 0) K) := by
  intro ht
  have lt : h < nodes.size := by
    rw [← rb.size]
    obtain ⟨hLt, _⟩ := Array.getElem?_eq_some_iff.mp ht
    exact hLt
  obtain ⟨nd, hnd⟩ : ∃ nd, nodes[h]? = some nd := ⟨_, Array.getElem?_eq_getElem lt⟩
  obtain ⟨t, ht', hn, _⟩ := rb.node h nd hnd
  have e : t = .node (.Con key 0) K := Option.some.inj (ht'.symm.trans ht)
  have fit := fits h nd hnd
  cases hn with
  | var i => cases e
  | hid i =>
    unfold hiddenVar at e
    injection e with e₁ _
    injection e₁ with _ e₃
    exact absurd e₃ (by decide)
  | plain op hk =>
    injection e with e₁ _
    subst e₁
    simp only [camFits, camWidthFits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      beq_iff_eq] at fit
    obtain ⟨⟨⟨⟨_, hf⟩, _⟩, _⟩, _, _⟩ := fit
    have hlt : key < 18446744073709551616 := hf key (by simp [AuroraOp.fields, AuroraOp.kernelFields])
    exact absurd hlt (Nat.not_lt_of_le big)
  | ext op kids w hid hp hk =>
    injection e with e₁ _
    cases e₁

/-- In a readback of representable nodes with no node repeated, a term sits
at one handle only. -/
theorem Readback.injective {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    (fits : ∀ (i : Nat) (nd : AurmCamNode), nodes[i]? = some nd → camFits nd = true)
    (distinct : ∀ (i j : Nat) (nd : AurmCamNode), nodes[i]? = some nd → nodes[j]? = some nd → i = j) :
    ∀ (i j : Nat) (t : ABT), ts[i]? = some t → ts[j]? = some t → i = j := by
  have key : ∀ (n i j : Nat) (t : ABT), i < n → j < n → ts[i]? = some t → ts[j]? = some t → i = j := by
    intro n
    induction n with
    | zero => intro i _ _ li _ _ _; exact False.elim (Nat.not_lt_zero i li)
    | succ n ih =>
      intro i j t li lj hi hj
      have si : i < nodes.size := by
        rw [← rb.size]
        obtain ⟨hLt, _⟩ := Array.getElem?_eq_some_iff.mp hi
        exact hLt
      have sj : j < nodes.size := by
        rw [← rb.size]
        obtain ⟨hLt, _⟩ := Array.getElem?_eq_some_iff.mp hj
        exact hLt
      have ni := Array.getElem?_eq_getElem si
      have nj := Array.getElem?_eq_getElem sj
      obtain ⟨ta, hta, na, ka⟩ := rb.node i _ ni
      obtain ⟨tb, htb, nb, kb⟩ := rb.node j _ nj
      cases Option.some.inj (hta.symm.trans hi)
      cases Option.some.inj (htb.symm.trans hj)
      have fa := fits i _ ni
      have fb := fits j _ nj
      obtain ⟨ha, ta⟩ := na.termHead fa (fun e _ key K big => rb.no_marker fits e.2 key K big)
      obtain ⟨hb, tb⟩ := nb.termHead fb (fun e _ key K big => rb.no_marker fits e.2 key K big)
      have head : camHead nodes[i] = camHead nodes[j] := Option.some.inj (ha.symm.trans hb)
      have kids : camKids nodes[i] = camKids nodes[j] :=
        kids_eq_of_terms _ _ (scopes_of_head fa fb head) (ta.trans tb.symm) na.lt
          (fun x hx y hy u ux uy => ih x.2 y.2 u
            (Nat.lt_of_lt_of_le (ka x hx) (Nat.le_of_lt_succ li))
            (Nat.lt_of_lt_of_le (kb y hy) (Nat.le_of_lt_succ lj)) ux uy)
      exact distinct i j _ ni (by rw [nj, camNode_ext fa fb head kids])
  intro i j t hi hj
  obtain ⟨li, _⟩ := Array.getElem?_eq_some_iff.mp hi
  obtain ⟨lj, _⟩ := Array.getElem?_eq_some_iff.mp hj
  exact key (ts.size) i j t li lj hi hj

/-! ## The arena -/

/-- Read a node array as an arena of terms. Every node must fit the wire with
the scopes of its operator, and no two handles may carry the same node. Both
are decided on the nodes. Injectivity of the terms follows. -/
@[expose] def toCamArena? (nodes : Array AurmCamNode) : Option CamArena :=
  match lowered : lowerTerms nodes with
  | none => none
  | some ts =>
    if ok : (nodes.toList.all camFits && nodesDistinct nodes) = true then
      some ⟨ts.size, (fun i => ts[i.val]'i.isLt), by
        intro i j he
        have ok' := Bool.and_eq_true_iff.mp ok
        exact Fin.ext ((lowerTerms_readback lowered).injective
          (fun k nd hk => List.all_eq_true.mp ok'.1 nd
            (Array.mem_def.mp (Array.mem_iff_getElem?.mpr ⟨k, hk⟩)))
          (fun _ _ _ hi hj => nodesDistinct_spec ok'.2 hi hj) i.val j.val _
          (Array.getElem?_eq_getElem i.isLt) (he ▸ Array.getElem?_eq_getElem j.isLt))⟩
    else none

/-- Pure Boolean test for whether `nodes` denotes a `CamArena` (carries zero
proof terms so executable verifiers remain completely free of proof axioms). -/
@[expose] def isCamArenaNodes (nodes : Array AurmCamNode) : Bool :=
  (lowerTerms nodes).isSome && nodes.toList.all camFits && nodesDistinct nodes

theorem isCamArenaNodes_eq_isSome (nodes : Array AurmCamNode) :
    isCamArenaNodes nodes = (toCamArena? nodes).isSome := by
  unfold isCamArenaNodes toCamArena?
  split
  · rename_i h
    rw [h]
    rfl
  · rename_i ts h
    have hs : (lowerTerms nodes).isSome = true := by rw [h]; rfl
    rw [hs, Bool.true_and]
    by_cases ok : (nodes.toList.all camFits && nodesDistinct nodes) = true
    · rw [dite_eq_left ok, ok]
      rfl
    · rw [dite_eq_right ok, Bool.eq_false_iff.mpr ok]
      rfl

@[expose] def decodeCamAt (nodes : Array AurmCamNode) (h : Nat) : Option ABT :=
  (toCamArena? nodes).bind fun a => arenaGet? a h

@[expose] def AurmBundle.envAt (b : AurmBundle) (a : CamArena) : Aurora.Core.Judge.GlobalEnv :=
  fun id => do
    let e ← findEnvEntry b.envEntries id
    return (← arenaGet? a e.bodyH, e.envSealed)

@[expose] def AurmBundle.toGlobalEnv (b : AurmBundle) : Aurora.Core.Judge.GlobalEnv :=
  fun id => (toCamArena? b.camNodes).bind fun a => b.envAt a id

/-- What an accepted node array is: its lowering, checked on the nodes. -/
theorem toCamArena?_spec {nodes : Array AurmCamNode} {a : CamArena}
    (ha : toCamArena? nodes = some a) :
    ∃ ts, lowerTerms nodes = some ts ∧ nodes.toList.all camFits = true ∧
      nodesDistinct nodes = true ∧
      a.size = ts.size ∧ ∀ i, arenaGet? a i = ts[i]? := by
  unfold toCamArena? at ha
  split at ha
  · cases ha
  · rename_i ts hl
    split at ha
    · rename_i ok
      cases ha
      have ok' := Bool.and_eq_true_iff.mp ok
      refine ⟨ts, hl, ok'.1, ok'.2, rfl, ?_⟩
      intro i
      unfold arenaGet?
      by_cases lt : i < ts.size
      · simp only [lt, ↓reduceDIte, Array.getElem?_eq_getElem lt]
      · simp only [lt, ↓reduceDIte]
        exact (Array.getElem?_eq_none (Nat.le_of_not_lt lt)).symm
    · cases ha

/-- The arena exposes exactly the lowered terms. -/
theorem toCamArena?_readback {nodes : Array AurmCamNode} {a : CamArena}
    (ha : toCamArena? nodes = some a) :
    ∃ ts, Readback nodes ts ∧ a.size = nodes.size ∧ ∀ i, arenaGet? a i = ts[i]? := by
  obtain ⟨ts, hl, _, _, size, get⟩ := toCamArena?_spec ha
  have rb := lowerTerms_readback hl
  exact ⟨ts, rb, size.trans rb.size, get⟩

/-- Every node of an accepted array fits the wire with the scopes of its operator. -/
theorem toCamArena?_fits {nodes : Array AurmCamNode} {a : CamArena}
    (ha : toCamArena? nodes = some a) : ∀ nd ∈ nodes, camFits nd = true := by
  obtain ⟨_, _, fits, _⟩ := toCamArena?_spec ha
  exact fun nd h => List.all_eq_true.mp fits nd (Array.mem_def.mp h)

/-- No two handles of an accepted array carry the same node. -/
theorem toCamArena?_distinct {nodes : Array AurmCamNode} {a : CamArena}
    (ha : toCamArena? nodes = some a) {i j : Nat} {nd : AurmCamNode}
    (hi : nodes[i]? = some nd) (hj : nodes[j]? = some nd) : i = j := by
  obtain ⟨_, _, _, distinct, _⟩ := toCamArena?_spec ha
  exact nodesDistinct_spec distinct hi hj

/-! ## Comparing an external term with the bottom-up readback

The array built by `lowerTerms` already shares every child handle. The caller
may use a different sharing pattern. Cache successful comparisons of *pairs*
so two occurrences of one handle cannot hide different caller terms. Addresses
only select candidates. Every hit checks both objects with `sharedChildEq`.
The continuation returns a certified bit independent of all cache keys. -/

private structure MatchedTerms where
  left : ABT
  right : ABT
  same : left = right

private abbrev Matches := Std.HashMap (USize × USize) MatchedTerms
private abbrev ExactBit (b : Bool) := {v : Bool // v = b}

private def cachedPair {R : Type} [Subsingleton R] (a b : ABT) (seen : Matches)
    (k : Matches → ExactBit (abtEq a b) → R)
    (miss : (Matches → ExactBit (abtEq a b) → R) → R) : R :=
  withPtrAddr a (fun i => withPtrAddr b (fun j =>
    let hit : Option (ExactBit (abtEq a b)) := match seen[(i,j)]? with
      | some pair =>
        if h : sharedChildEq pair.left a && sharedChildEq pair.right b then
          let ok := Bool.and_eq_true_iff.mp h
          have eq := (eq_of_abtEq ok.1).symm.trans (pair.same.trans (eq_of_abtEq ok.2))
          some ⟨true, by rw [eq, abtEq_refl]⟩
        else none
      | none => none
    match hit with
    | some answer => k seen answer
    | none => miss fun memo result =>
      if h : result.val then
        let eq := eq_of_abtEq (result.property.symm.trans h)
        k (memo.insert (i,j) ⟨a,b,eq⟩) result
      else k memo result) (fun _ _ => Subsingleton.elim _ _))
    (fun _ _ => Subsingleton.elim _ _)

mutual
  private def compareTerms {R : Type} [Subsingleton R] (a b : ABT) (seen : Matches)
      (k : Matches → ExactBit (abtEq a b) → R) : R :=
    cachedPair a b seen k fun save =>
      match a, b, save with
      | .node op xs, .node op' ys, put =>
        if h : op = op' then
          compareChildren xs (h.symm ▸ ys) seen fun memo v =>
            put memo ⟨v.val, by subst op'; simp only [abtEq, ↓reduceDIte]; exact v.property⟩
        else put seen ⟨false, by simp only [abtEq, h, ↓reduceDIte]⟩
      | .bvar i, .bvar j, put => put seen ⟨i == j, rfl⟩
      | .bvar _, .node .., put | .node .., .bvar _, put => put seen ⟨false, rfl⟩
  termination_by structural a

  private def compareChildren {R : Type} [Subsingleton R] {ks : List Nat}
      (xs ys : ScopedKids ks) (seen : Matches)
      (k : Matches → ExactBit (scopedKidsEq xs ys) → R) : R :=
    match xs, ys, k with
    | .nil, .nil, done => done seen ⟨true, rfl⟩
    | .cons _ a as, .cons _ b bs, done =>
      compareTerms a b seen fun memo head =>
        if h : head.val then
          compareChildren as bs memo fun rest tail =>
            done rest ⟨tail.val, by
              rw [scopedKidsEq, ← head.property, h, Bool.true_and, tail.property]⟩
        else done memo ⟨false, by
          rw [scopedKidsEq, ← head.property, Bool.eq_false_iff.mpr h, Bool.false_and]⟩
  termination_by structural xs
end

/-- Reuse the structural equality specification for the exact goal check. -/
@[expose] def readbackEq : DecidableEq ABT := inferInstance

def readbackEqFast (a b : ABT) : Decidable (a = b) :=
  letI : Subsingleton (ExactBit (abtEq a b)) :=
    ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩
  let result : ExactBit (abtEq a b) := compareTerms a b ∅ fun _ v => v
  if h : result.val then isTrue (eq_of_abtEq (result.property.symm.trans h))
  else isFalse (fun eq => h (result.property.trans (by rw [eq, abtEq_refl])))

@[csimp] theorem readbackEq_csimp : readbackEq = readbackEqFast := by
  funext a b
  exact Subsingleton.elim _ _

end Aurora.MicroKernel.AuroracMicro

end
