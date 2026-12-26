module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec.ConvDag
import all Aurora.Prelude.ArrayInduction
public import Aurora.Core.ABTAndCAM.Radix

set_option backward.match.sparseCases false

public section

namespace Aurora.Core.Judge

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Proof.PresSquares

/-! ## 5. Bottom-Up `Array`-Backed Memoized `ConvTape` Checker -/

/-- One instruction in a bottom-up memoized conversion tape (`ConvTape`).
Every back-reference `prevIdx` / `leftIdx` / `rightIdx` / `childTapeIdxs` may ONLY address
strictly earlier verified tape entries `j < i` (`0` fuel required, $O(1)$ `Array` lookup
`verified[j]?`, and $O(1)$ `CamArena` handle equality in `.trans`), eliminating $\Omega(2^D)$
exponential diamond-DAG re-traversal. Also supports `300×` collapse opcodes:
- `.sweepCong lhsH rhsH`: indexed worklist congruence closure over the arena
  seeded from all earlier verified pairs (`0` `.refl` / `0` `.congKids` boilerplate);
- `.normEval lhsH rhsH fuel`: reflective closed `Prim64` ground tree evaluator;
- `.normPolyEq lhsH rhsH`: reflective `Prim64` commutative-ring polynomial normalizer. -/
inductive ConvTapeStep where
  | refl (nodeH : Nat)
  | symm (prevIdx : Nat)
  | trans (leftIdx rightIdx : Nat)
  | congKids (op : KernelOp) (lhsH rhsH : Nat) (childTapeIdxs : List Nat)
  | betaCut (pol : SysDPolarity) (lhsH rhsH prodH tyH consBodyH : Nat)
  | deltaUnfold (sym : SymRef) (lhsH rhsH : Nat)
  | prim64Bin (op : BinPrim64) (w₁ w₂ : UInt64) (lhsH rhsH : Nat)
  | sweepCong (lhsH rhsH : Nat)
  | normEval (lhsH rhsH fuel : Nat)
  | normPolyEq (lhsH rhsH : Nat)
  deriving DecidableEq, Repr

/-! ### 5a. Shared union-find operations -/

/-- Initialize a union-find parent table of length `n` with `parent[i] = i`
(pure structural recursion on `n` so kernel `rfl` reduces cleanly). -/
@[expose] def ufInit : Nat → Array Nat
  | 0 => #[]
  | n + 1 => (ufInit n).push n

theorem ufInit_size : (n : Nat) → (ufInit n).size = n
  | 0 => rfl
  | n + 1 => by simp [ufInit, ufInit_size n]

theorem ufInit_getElem? : (n h : Nat) → h < n → (ufInit n)[h]? = some h
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, hLt => by
    unfold ufInit
    by_cases hN : h < n
    · rw [Array.getElem?_push_lt (by rw [ufInit_size]; exact hN),
          ← Array.getElem?_eq_getElem (by rw [ufInit_size]; exact hN)]
      exact ufInit_getElem? n h hN
    · have hEq : h = n := by omega
      subst hEq
      have hSz : (ufInit h).size = h := ufInit_size h
      simpa [hSz] using (Array.getElem?_push_size (xs := ufInit h) (x := h))

/-- Bounded root lookup in a union-find parent table (structurally recursive on `fuel`). -/
@[expose] def ufFind (parent : Array Nat) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x =>
    match parent[x]? with
    | none => x
    | some p => if p == x then x else ufFind parent fuel p

/-- Union the equivalence classes of `x` and `y` in `parent` (linking `root(x) ↦ root(y)`). -/
@[expose] def ufUnion (parent : Array Nat) (fuel x y : Nat) : Array Nat :=
  let rx := ufFind parent fuel x
  let ry := ufFind parent fuel y
  if rx == ry then
    parent
  else if hRx : rx < parent.size then
    if ry < parent.size then
      parent.set rx ry hRx
    else
      parent
  else
    parent

/-! ### Congruence closure over the subterms of a conversion arena -/

/-- Pointer equality short-circuits on actual sharing. The fallback is full
structural comparison, which is also the kernel meaning of `withPtrEq`. -/
@[expose] def sharedChildEq (a b : ABT) : Bool :=
  withPtrEq a b (fun _ => abtEq a b) (fun h => by subst b; exact abtEq_refl a)

namespace Sweep

abbrev Key := List Nat × List Nat

/-- Use the arena radix index for signature buckets. Collisions are
resolved by the entire operator and ordered operand list. -/
abbrev Signatures := NatIndex (List (Key × Nat))

@[expose] def probe (k : Key) : List (Key × Nat) → Option Nat
  | [] => none
  | (key, i) :: rest => if key = k then some i else probe k rest

@[expose] def path (k : Key) : List Bool :=
  let slot := (hash k).toNat
  NatIndex.bits slot slot

@[expose] def lookup (m : Signatures) (k : Key) : Option Nat :=
  probe k ((m.lookup (path k)).getD [])

@[expose] def record (m : Signatures) (k : Key) (i : Nat) : Signatures :=
  let slot := path k
  m.put slot ((k, i) :: (m.lookup slot).getD [])

private theorem lookup_record (m : Signatures) (k q : Key) (i : Nat) :
    lookup (record m k i) q = if k = q then some i else lookup m q := by
  unfold record lookup
  dsimp only
  rw [NatIndex.lookup_put]
  by_cases eq : k = q
  · subst q
    rw [ite_eq_left rfl, ite_eq_left rfl]
    change probe k ((k, i) :: _) = some i
    rw [probe, ite_eq_left rfl]
  · rw [ite_eq_right eq]
    by_cases same : path k = path q
    · rw [ite_eq_left same, same]
      change probe q ((k, i) :: _) = _
      rw [probe, ite_eq_right eq]
    · rw [ite_eq_right same]

/-- Child handles are local to this sweep. A partial view need not contain
a public handle for every subterm. -/
structure Row where
  term : ABT
  kids : List Nat

@[expose] def head : ABT → List Nat
  | .bvar i => [0, i]
  | .node op _ => AuroraOp.kernelFields op

/- A CamArena can omit children, and its handles need not be topological.
Intern all subterms in postorder. Signatures, including the binder spine
in the operator fields, are independent of physical sharing. -/
private structure PostState where
  rows : Array Row
  ids : Signatures

private def insertRow (t : ABT) (kids : List Nat) (s : PostState) : PostState × Nat :=
  let key : Key := (head t, kids)
  match lookup s.ids key with
  | some i => (s, i)
  | none =>
    let i := s.rows.size
    (⟨s.rows.push ⟨t, kids⟩, record s.ids key i⟩, i)

mutual
  private def postTerm : ABT → PostState → PostState × Nat
    | .bvar i, s => insertRow (.bvar i) [] s
    | .node op xs, s =>
      let r := postKids xs s
      insertRow (.node op xs) r.2 r.1

  private def postKids : {ks : List Nat} → ScopedKids ks → PostState → PostState × List Nat
    | _, .nil, s => (s, [])
    | _, .cons _ t ts, s =>
      let a := postTerm t s
      let b := postKids ts a.1
      (b.1, a.2 :: b.2)
end

/-- Only the signature table is needed to justify skipping a shared subtree.
A second traversal in any extension must return the old IDs with no writes. -/
private def ExtendsIds (s u : PostState) : Prop :=
  ∀ (key : Key) (i : Nat), lookup s.ids key = some i → lookup u.ids key = some i

private theorem ExtendsIds.trans {s u v : PostState} (h : ExtendsIds s u) (g : ExtendsIds u v) :
    ExtendsIds s v := fun k i e => g k i (h k i e)

private def Stored {α : Type} (f : PostState → PostState × α) (s : PostState) (x : α) : Prop :=
  ∀ u, ExtendsIds s u → f u = (u, x)

private structure Posted {α : Type} (f : PostState → PostState × α) (s u : PostState) (x : α) : Prop where
  result : f s = (u, x)
  grows : ExtendsIds s u
  stored : Stored f u x

private theorem insertRow_extends (t : ABT) (kids : List Nat) (s : PostState) :
    ExtendsIds s (insertRow t kids s).1 := by
  intro k i old
  simp only [insertRow]
  cases h : lookup s.ids (head t, kids) with
  | some => exact old
  | none =>
    change lookup (record s.ids (head t, kids) s.rows.size) k = some i
    rw [lookup_record]
    split
    · next he =>
      subst k
      rw [h] at old
      contradiction
    · exact old

private theorem insertRow_posted (t : ABT) (kids : List Nat) (s : PostState) :
    Posted (insertRow t kids) s (insertRow t kids s).1 (insertRow t kids s).2 := by
  have ok : lookup (insertRow t kids s).1.ids (head t, kids) = some (insertRow t kids s).2 := by
    simp only [insertRow]
    cases h : lookup s.ids (head t, kids) with
    | some => exact h
    | none =>
      change lookup (record s.ids (head t, kids) s.rows.size) (head t, kids) = some s.rows.size
      rw [lookup_record, ite_eq_left rfl]
  refine ⟨rfl, insertRow_extends t kids s, ?_⟩
  intro u hu
  have hit := hu _ _ ok
  rw [insertRow]
  dsimp only
  rw [hit]

private theorem node_posted (op : KernelOp) {xs : ScopedKids op.valence}
    {s u v : PostState} {ids : List Nat} {i : Nat}
    (a : Posted (postKids xs) s u ids) (b : Posted (insertRow (.node op xs) ids) u v i) :
    Posted (postTerm (.node op xs)) s v i := by
  refine ⟨?_, a.grows.trans b.grows, ?_⟩
  · rw [postTerm, a.result]
    exact b.result
  · intro w hw
    rw [postTerm, a.stored w (b.grows.trans hw)]
    exact b.stored w hw

private theorem cons_posted (n : Nat) {ns : List Nat} {t : ABT} {ts : ScopedKids ns}
    {s u v : PostState} {i : Nat} {ids : List Nat}
    (a : Posted (postTerm t) s u i) (b : Posted (postKids ts) u v ids) :
    Posted (postKids (.cons n t ts)) s v (i :: ids) := by
  refine ⟨?_, a.grows.trans b.grows, ?_⟩
  · simp only [postKids, a.result, b.result]
  · intro w hw
    simp only [postKids, a.stored w (b.grows.trans hw), b.stored w hw]

private abbrev Hints (s : PostState) :=
  { h : NatIndex (ABT × Nat) // ∀ (k : Nat) (e : ABT × Nat), h[k]? = some e → Stored (postTerm e.1) s e.2 }

private def advanceHints {s u : PostState} (c : Hints s) (h : ExtendsIds s u) : Hints u :=
  ⟨c.val, fun k e he w hw => c.property k e he w (h.trans hw)⟩

private def saveHint {s : PostState} (c : Hints s) (key : Nat) (t : ABT) (i : Nat)
    (h : Stored (postTerm t) s i) : Hints s :=
  ⟨c.val.insert key (t, i), by
    intro k e he
    change (c.val.put (NatIndex.bits key key) (t, i)).lookup (NatIndex.bits k k) = some e at he
    rw [NatIndex.lookup_put] at he
    split at he
    · cases Option.some.inj he
      exact h
    · exact c.property k e he⟩

private def findHint (s : PostState) (c : Hints s) (key : Nat) (t : ABT) :
    Option { i : Nat // Posted (postTerm t) s s i } :=
  match h : c.val[key]? with
  | none => none
  | some e =>
    if same : sharedChildEq e.1 t then
      some ⟨e.2, by
        have ok := c.property key e h
        rw [eq_of_abtEq same] at ok
        exact ⟨ok s (fun _ _ e => e), fun _ _ e => e, ok⟩⟩
    else none

/- Only the exact final answer escapes the continuation. Pointers select
candidates, and a validated hit carries the same postorder computation as
a miss. The proofs and the reference traversal erase at runtime. -/
mutual
  private def visitTerm {R : Type} [Subsingleton R] (t : ABT) (s : PostState) (c : Hints s)
      (k : ∀ (u : PostState) (i : Nat), Hints u → Posted (postTerm t) s u i → R) : R :=
    withPtrAddr t (fun addr =>
      let key := addr.toNat
      match findHint s c key t with
      | some hit => k s hit.val c hit.property
      | none =>
        let save := fun (u : PostState) (i : Nat) (memo : Hints u) (d : Posted (postTerm t) s u i) =>
          k u i (saveHint memo key t i d.stored) d
        match t, save with
        | .bvar i, put =>
          let r := insertRow (.bvar i) [] s
          have d := insertRow_posted (.bvar i) [] s
          put r.1 r.2 (advanceHints c d.grows) ⟨rfl, d.grows, fun u hu => d.stored u hu⟩
        | .node op xs, put =>
          visitKids xs s c fun u ids memo a =>
            let r := insertRow (.node op xs) ids u
            have b := insertRow_posted (.node op xs) ids u
            put r.1 r.2 (advanceHints memo b.grows) (node_posted op a b))
      (fun _ _ => Subsingleton.elim _ _)
  termination_by structural t

  private def visitKids {R : Type} [Subsingleton R] {ns : List Nat} (xs : ScopedKids ns)
      (s : PostState) (c : Hints s)
      (k : ∀ (u : PostState) (ids : List Nat), Hints u → Posted (postKids xs) s u ids → R) : R :=
    match xs, k with
    | .nil, done => done s [] c ⟨rfl, fun _ _ e => e, fun _ _ => rfl⟩
    | .cons n t ts, done =>
      visitTerm t s c fun u i memo a =>
        visitKids ts u memo fun v ids memo' b =>
          done v (i :: ids) memo' (cons_posted n a b)
  termination_by structural xs
end

private def postArena (A : CamArena) :
    (n : Nat) → n ≤ A.size → PostState → Array Nat → Array Row × Array Nat
  | 0, _, s, roots => (s.rows, roots)
  | n + 1, h, s, roots =>
    let r := postTerm (A.nodeAt ⟨A.size - (n + 1), Nat.sub_lt (Nat.zero_lt_of_lt h) (Nat.succ_pos n)⟩) s
    postArena A n (Nat.le_of_succ_le h) r.1 (roots.push r.2)

private def visitArena (A : CamArena) :
    (n : Nat) → (h : n ≤ A.size) → (s : PostState) → (roots : Array Nat) → Hints s →
    { v : Array Row × Array Nat // v = postArena A n h s roots }
  | 0, _, s, roots, _ => ⟨(s.rows, roots), rfl⟩
  | n + 1, h, s, roots, c =>
    letI : Subsingleton { v : Array Row × Array Nat // v = postArena A (n + 1) h s roots } :=
      ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩
    visitTerm (A.nodeAt ⟨A.size - (n + 1), Nat.sub_lt (Nat.zero_lt_of_lt h) (Nat.succ_pos n)⟩) s c fun u i memo d =>
      let r := visitArena A n (Nat.le_of_succ_le h) u (roots.push i) memo
      ⟨r.val, by simp only [postArena, d.result]; exact r.property⟩

/-- Deduplicated rows in postorder and the corresponding row for each
original handle. Missing intermediate children get ordinary rows too. -/
def index (A : CamArena) : Array Row × Array Nat :=
  (visitArena A A.size (Nat.le_refl _) ⟨#[], ∅⟩ #[] ⟨∅, by
    intro k e h
    simp at h⟩).val


abbrev Rows := Array Row

@[expose] def term (rows : Rows) (i : Nat) : ABT :=
  match rows[i]? with
  | some row => row.term
  | none => .bvar i

/-- A flat partition. Only members of the smaller class are relabelled,
so an element moves at most logarithmically often. -/
@[expose] def leader (roots : Array Nat) (i : Nat) : Nat := roots[i]?.getD i

structure Class where
  weight : Nat
  members : List Nat
  users : List Nat

structure State where
  roots : Array Nat
  classes : Array Class
  signatures : Signatures

@[expose] def start (rows : Rows) : State :=
  let classes := Array.ofFn fun i : Fin rows.size => Class.mk 1 [i.val] []
  let cs := rows.foldl (init := (0, classes)) fun (i, cs) row =>
    (i + 1, row.kids.foldl (fun a j => a.modify j fun c => { c with users := i :: c.users }) cs)
  ⟨Array.range rows.size, cs.2, ∅⟩

/-- Check references against the actual scoped spine before accepting
a signature hit. Soundness is independent of the indexing algorithm. -/
@[expose] def kidsMatch (rows : Rows) (roots : Array Nat) :
    {ns : List Nat} → ScopedKids ns → ScopedKids ns → List Nat → List Nat → Bool
  | _, .nil, .nil, [], [] => true
  | _, .cons _ x xs, .cons _ y ys, i :: is, j :: js =>
    sharedChildEq (term rows i) x && sharedChildEq (term rows j) y &&
      leader roots i == leader roots j && kidsMatch rows roots xs ys is js
  | _, _, _, _, _ => false

@[expose] def congruent (rows : Rows) (roots : Array Nat)
    (xs ys : List Nat) : ABT → ABT → Bool
  | .node op as, .node op' bs =>
    if eq : op = op' then kidsMatch rows roots (eq ▸ as) bs xs ys else false
  | .bvar i, .bvar j => i == j
  | _, _ => false

@[expose] def relabel (src dst : Nat) : List Nat → Array Nat → Array Nat
  | [], roots => roots
  | i :: rest, roots =>
    let next := if leader roots i == src then roots.setIfInBounds i dst else roots
    relabel src dst rest next

/-- Move precisely the uses of the retiring representative to the worklist.
Every old signature mentioning it becomes unreachable, since class names
are never recycled. -/
@[expose] def link (s : State) (todo : List Nat) (src dst : Nat) (a b : Class) :
    State × List Nat :=
  let moved : Class := ⟨a.weight + b.weight, a.members ++ b.members, a.users ++ b.users⟩
  let classes := (s.classes.setIfInBounds src ⟨0, [], []⟩).setIfInBounds dst moved
  (⟨relabel src dst a.members s.roots, classes, s.signatures⟩, a.users ++ todo)

@[expose] def merge (s : State) (todo : List Nat) (i j : Nat) : State × List Nat :=
  let x := leader s.roots i
  let y := leader s.roots j
  if x == y then (s, todo) else
  match s.classes[x]?, s.classes[y]? with
  | some a, some b =>
    if a.weight ≤ b.weight then link s todo x y a b else link s todo y x b a
  | _, _ => (s, todo)

@[expose] def seed (A : CamArena) (rows : Rows) (ids : Array Nat)
    (verified : Array (Nat × Nat)) : Nat → State → State
  | 0, s => s
  | n+1, s =>
    let next :=
      match verified[n]? with
      | none => s
      | some (l, r) =>
        match arenaGet? A l, arenaGet? A r, ids[l]?, ids[r]? with
        | some a, some b, some i, some j =>
          if sharedChildEq (term rows i) a && sharedChildEq (term rows j) b then
            (merge s [] i j).1
          else s
        | _, _, _, _ => s
    seed A rows ids verified n next

@[expose] def visit (rows : Rows) (s : State) (i : Nat) (todo : List Nat) : State × List Nat :=
  match rows[i]? with
  | none => (s, todo)
  | some a =>
    let key := (head a.term, a.kids.map (leader s.roots))
    match lookup s.signatures key with
    | none => ({ s with signatures := record s.signatures key i }, todo)
    | some j =>
      match rows[j]? with
      | none => (s, todo)
      | some b =>
        if congruent rows s.roots a.kids b.kids a.term b.term then merge s todo i j
        else (s, todo)

@[expose] def drain (rows : Rows) : Nat → State → List Nat → State
  | 0, s, _ | _ + 1, s, [] => s
  | n + 1, s, i :: todo =>
    let (next, rest) := visit rows s i todo
    drain rows n next rest

/-- Every union retires a representative and can requeue at most one use
per edge. This loose structural bound is never iterated after the queue
drains. Seed merges precede the initial visit of every row. -/
@[expose] def close (A : CamArena) (rows : Rows) (ids : Array Nat)
    (verified : Array (Nat × Nat)) : Array Nat :=
  let edges := rows.foldl (fun n row => n + row.kids.length) 0
  let s := seed A rows ids verified verified.size (start rows)
  (drain rows (rows.size * (edges + 1)) s (List.range rows.size)).roots

@[expose] def test (A : CamArena) (verified : Array (Nat × Nat)) (l r : Nat)
    (lhs rhs : ABT) (data : Rows × Array Nat) : Bool :=
  let (rows, ids) := data
  match ids[l]?, ids[r]? with
  | some i, some j =>
    let roots := close A rows ids verified
    sharedChildEq (term rows i) lhs && sharedChildEq (term rows j) rhs &&
      leader roots i == leader roots j
  | _, _ => false

end Sweep

/-- Each supplied child index discharges one pair against an earlier tape slot.
An omitted suffix must be structurally reflexive, independently of binder counts. -/
@[expose] def checkConvTapeKids (A : CamArena) (verified : Array (Nat × Nat)) :
    {ks : List Nat} → ScopedKids ks → ScopedKids ks → List Nat → Bool
  | _, .nil, .nil, idxs => idxs.isEmpty
  | _, .cons _ b₁ r₁, .cons _ b₂ r₂, idxs =>
    match idxs with
    | [] => abtEq b₁ b₂ && checkConvTapeKids A verified r₁ r₂ []
    | idx :: restIdxs =>
      match verified[idx]? with
      | none => false
      | some (cL, cR) =>
        match arenaGet? A cL, arenaGet? A cR with
        | some tL, some tR =>
          sharedChildEq tL b₁ && sharedChildEq tR b₂ && checkConvTapeKids A verified r₁ r₂ restIdxs
        | _, _ => false

/-- Omitting child proofs checks precisely structural equality of the entire
remaining spine, for every binder shape. -/
theorem checkConvTapeKids_omitted (A : CamArena) (verified : Array (Nat × Nat)) :
    {ks : List Nat} → (xs ys : ScopedKids ks) →
      checkConvTapeKids A verified xs ys [] = scopedKidsEq xs ys
  | _, .nil, .nil => rfl
  | _, .cons _ a xs, .cons _ b ys =>
    congrArg (fun ok => abtEq a b && ok) (checkConvTapeKids_omitted A verified xs ys)

/-- A repeated edge often lifts the last verified pair directly through
one parent. In that case no arena-wide index is needed. -/
@[expose] def lastCong (A : CamArena) (verified : Array (Nat × Nat)) : ABT → ABT → Bool
  | .node op xs, .node op' ys =>
    if eq : op = op' then
      checkConvTapeKids A verified (eq ▸ xs) ys
        (List.replicate op'.valence.length (verified.size - 1))
    else false
  | _, _ => false

/-- Saturate all structural signatures, including nested terms absent from
the public view. Seed pairs affect classes but never mask signature hits. -/
@[expose] def checkSweepCong (A : CamArena) (verified : Array (Nat × Nat))
    (lhsH rhsH : Nat) : Bool :=
  match arenaGet? A lhsH, arenaGet? A rhsH with
  | some lhs, some rhs =>
    lastCong A verified lhs rhs || Sweep.test A verified lhsH rhsH lhs rhs (Sweep.index A)
  | _, _ => false

/-! ### 5b. Reflective Closed `Prim64` Evaluator (`.normEval`) -/

/-- Structurally recursive evaluator for closed ground `Prim64` expression trees. -/
@[expose] def evalPrim64 : Nat → ABT → Option UInt64
  | 0, _ => none
  | fuel + 1, t =>
    match t with
    | .bvar _ => none
    | .node op ks =>
      match op with
      | .Prim64 p =>
        match p, ks with
        | .lit w, .nil => some w
        | .bin bop, .cons _ a (.cons _ b .nil) =>
          match evalPrim64 fuel a, evalPrim64 fuel b with
          | some w₁, some w₂ => some (bop.eval w₁ w₂)
          | _, _ => none
      | _ => none

/-! ### Sharing-preserving arithmetic evaluation

A result stores the minimum fuel alongside the optional word. Reusing just
the word would accept a shared child reached later with insufficient fuel.
The term layer may contain shared subterms without their own arena handles,
so the same postorder traversal serves both a single root and a whole tape. -/

private abbrev PrimRow := Nat × Option UInt64

private def primCombine (op : BinPrim64) (a b : PrimRow) : PrimRow :=
  (max a.1 b.1 + 1, match a.2, b.2 with
    | some x, some y => some (op.eval x y)
    | _, _ => none)

private def primRead (p : PrimRow) (fuel : Nat) : Option UInt64 :=
  if p.1 ≤ fuel then p.2 else none

private theorem primRead_bin (op : BinPrim64) (a b : PrimRow) (f : Nat) :
    primRead (primCombine op a b) (f + 1) =
      (match primRead a f, primRead b f with
       | some x, some y => some (op.eval x y)
       | _, _ => none) := by
  simp only [primRead, primCombine, Nat.succ_le_succ_iff, Nat.max_le]
  by_cases ha : a.1 ≤ f <;> by_cases hb : b.1 ≤ f <;>
    simp [ha, hb] <;> cases a.2 <;> rfl

/-- Specification for the erased equality certificates carried by the cache. -/
private def primRow : ABT → PrimRow
  | .node (.Prim64 (.lit w)) .nil => (1, some w)
  | .node (.Prim64 (.bin op)) (.cons _ a (.cons _ b .nil)) =>
    primCombine op (primRow a) (primRow b)
  | _ => (0, none)

private theorem primRead_eq : (t : ABT) → (f : Nat) → primRead (primRow t) f = evalPrim64 f t
  | .node (.Prim64 (.lit _)) .nil, f => by cases f <;> rfl
  | .node (.Prim64 (.bin op)) (.cons _ a (.cons _ b .nil)), f => by
    cases f with
    | zero => rfl
    | succ f =>
      change primRead (primCombine op (primRow a) (primRow b)) (f + 1) = _
      rw [primRead_bin, primRead_eq a f, primRead_eq b f]
      rfl
  | .bvar _, f | .node (.Univ ..) _, f | .node .Hom _, f | .node (.Coh _) _, f
  | .node (.Data ..) _, f | .node (.Con ..) _, f | .node (.ElimPos ..) _, f
  | .node (.Codata ..) _, f | .node (.Cocase _) _, f | .node (.Obs ..) _, f
  | .node (.Isect _) _, f | .node (.Shift _) _, f | .node (.Cut _) _, f
  | .node (.Const _) _, f | .node (.CertCut _) _, f => by cases f <;> rfl

private abbrev PrimExact {α : Type} (x : α) := {y : α // y = x}

private theorem primUnique {α : Type} (x : α) : Subsingleton (PrimExact x) :=
  ⟨fun a b => Subtype.ext (a.property.trans b.property.symm)⟩

private abbrev PrimCache := NatIndex ((t : ABT) × PrimExact (primRow t))

/-- An address is only a lookup hint. Validate hits by term equality and
keep the inserted term alive. The continuation has a unique result, so no
address, collision or cache contents can affect the returned data. -/
private def primVisit {R : Type} [Subsingleton R] (t : ABT) (cache : PrimCache)
    (k : PrimCache → PrimExact (primRow t) → R) : R :=
  withPtrAddr t (fun addr =>
    let key := addr.toNat
    let hit : Option (PrimExact (primRow t)) :=
      match cache[key]? with
      | some e =>
        if he : sharedChildEq e.1 t then
          some ⟨e.2.val, e.2.property.trans (congrArg primRow (eq_of_abtEq he))⟩
        else none
      | none => none
    match hit with
    | some x => k cache x
    | none =>
      let save := fun (c : PrimCache) (x : PrimExact (primRow t)) => k (c.insert key ⟨t, x⟩) x
      match t, save with
      | .node (.Prim64 (.lit w)) .nil, put => put cache ⟨(1, some w), rfl⟩
      | .node (.Prim64 (.bin op)) (.cons _ a (.cons _ b .nil)), put =>
        primVisit a cache fun ca x =>
          primVisit b ca fun cb y =>
            put cb ⟨primCombine op x.val y.val, by rw [x.property, y.property]; rfl⟩
      | .bvar _, put | .node (.Univ ..) _, put | .node .Hom _, put | .node (.Coh _) _, put
      | .node (.Data ..) _, put | .node (.Con ..) _, put | .node (.ElimPos ..) _, put
      | .node (.Codata ..) _, put | .node (.Cocase _) _, put | .node (.Obs ..) _, put
      | .node (.Isect _) _, put | .node (.Shift _) _, put | .node (.Cut _) _, put
      | .node (.Const _) _, put | .node (.CertCut _) _, put => put cache ⟨(0, none), rfl⟩)
    (fun _ _ => Subsingleton.elim _ _)
termination_by structural t

private def primRoot (t : ABT) : PrimExact (primRow t) :=
  letI := primUnique (primRow t)
  primVisit t ∅ fun _ x => x

/-- Single-root evaluator for callers without a tape. -/
def evalPrim64Fast : Nat → ABT → Option UInt64
  | 0, _ => none
  | f + 1, t => primRead (primRoot t).val (f + 1)

@[csimp] theorem evalPrim64_csimp : evalPrim64 = evalPrim64Fast := by
  funext f t
  cases f with
  | zero => rfl
  | succ f => rw [evalPrim64Fast, (primRoot t).property, primRead_eq]

/-- The conversion tape shares this table across all arithmetic instructions. -/
structure PrimTable where
  values : Array (Option UInt64)
  heights : Array Nat

@[expose] def PrimTable.read (p : PrimTable) (i fuel : Nat) : Option UInt64 :=
  match p.heights[i]?, p.values[i]? with
  | some h, some v => if h ≤ fuel then v else none
  | _, _ => none

private def PrimTable.push (p : PrimTable) (x : PrimRow) : PrimTable :=
  ⟨p.values.push x.2, p.heights.push x.1⟩

private def primPrefix (A : CamArena) : (n : Nat) → n ≤ A.size → PrimTable
  | 0, _ => ⟨#[], #[]⟩
  | n + 1, h =>
    (primPrefix A n (Nat.le_of_succ_le h)).push (primRow (A.nodeAt ⟨n, h⟩))

/-- Lookup in a growing table only needs the old prefix or its newly
appended slot. No decision about out-of-range entries is required. -/
private theorem prefix_lookup {α : Type} {xs : Array α} {n i : Nat} (size : xs.size = n)
    (lt : i < n + 1) (x : α) :
    (xs.push x)[i]? = if i = n then some x else xs[i]? := by
  subst n
  split
  · next eq => subst i; exact Array.getElem?_push_size
  · next ne =>
    have valid := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) ne
    rw [Array.getElem?_push_lt valid, Array.getElem?_eq_getElem valid]

private theorem primPrefix_spec (A : CamArena) : (n : Nat) → (h : n ≤ A.size) →
    (primPrefix A n h).values.size = n ∧ (primPrefix A n h).heights.size = n ∧
    ∀ (i : Fin A.size), i.val < n → ∀ f,
      (primPrefix A n h).read i.val f = evalPrim64 f (A.nodeAt i)
  | 0, _ => ⟨rfl, rfl, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
  | n + 1, h => by
    obtain ⟨hv, hh, ih⟩ := primPrefix_spec A n (Nat.le_of_succ_le h)
    refine ⟨by simp only [primPrefix, PrimTable.push, Array.size_push, hv],
      by simp only [primPrefix, PrimTable.push, Array.size_push, hh], ?_⟩
    intro i hi f
    rw [primPrefix]
    dsimp only [PrimTable.push, PrimTable.read]
    rw [prefix_lookup hh hi, prefix_lookup hv hi]
    by_cases eq : i.val = n
    · rw [ite_eq_left eq, ite_eq_left eq]
      have ei : i = ⟨n, h⟩ := Fin.ext eq
      subst i
      exact primRead_eq _ _
    · rw [ite_eq_right eq, ite_eq_right eq]
      exact ih i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) eq) f

private def primFill (A : CamArena) :
    (rem i : Nat) → (h : i + rem = A.size) → PrimCache →
    PrimExact (primPrefix A i (Nat.le_trans (Nat.le_add_right i rem) (Nat.le_of_eq h))) → PrimExact (primPrefix A A.size (Nat.le_refl _))
  | 0, i, h, _, rows => ⟨rows.val, by
      have hi : i = A.size := h
      subst i
      exact rows.property⟩
  | rem + 1, i, h, cache, rows =>
    letI := primUnique (primPrefix A A.size (Nat.le_refl _))
    have next : i + 1 + rem = A.size := (Nat.succ_add i rem).trans h
    have lt : i < A.size := Nat.le_trans (Nat.le_add_right (i+1) rem) (Nat.le_of_eq next)
    primVisit (A.nodeAt ⟨i, lt⟩) cache fun c x =>
      primFill A rem (i + 1) next c
        ⟨rows.val.push x.val, by rw [rows.property, x.property]; rfl⟩

def primTable (A : CamArena) : PrimTable :=
  (primFill A A.size 0 (Nat.zero_add _) ∅ ⟨⟨#[], #[]⟩, rfl⟩).val

/-- Exact at every handle and fuel, including open terms and insufficient fuel. -/
theorem primTable_read (A : CamArena) (i : Fin A.size) (fuel : Nat) :
    (primTable A).read i.val fuel = evalPrim64 fuel (A.nodeAt i) := by
  unfold primTable
  rw [(primFill A A.size 0 (Nat.zero_add _) ∅ ⟨⟨#[], #[]⟩, rfl⟩).property]
  exact (primPrefix_spec A _ (Nat.le_refl _)).2.2 i i.isLt fuel

/-! ### 5c. Reflective `Prim64` Commutative-Ring Polynomial Normalizer (`.normPolyEq`) -/

/-- Lexicographic order of the full operator fields. An explicit list
recursion avoids pulling the general list order instance into the checker. -/
@[expose] def compareFields : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys =>
    match compare a b with
    | .eq => compareFields xs ys
    | o => o

mutual
  /-- Deterministic structural comparator on `ABT` atoms used to canonicalize monomials and sums. -/
  @[expose] def abtCmp : ABT → ABT → Ordering
    | .bvar i, .bvar j => compare i j
    | .bvar _, .node _ _ => .lt
    | .node _ _, .bvar _ => .gt
    | .node op₁ ks₁, .node op₂ ks₂ =>
      -- Distinct atoms can share a 64-bit mix. Compare the full fields,
      -- including binder counts and arbitrarily large constructor IDs.
      match compareFields (AuroraOp.kernelFields op₁) (AuroraOp.kernelFields op₂) with
      | .eq => scopedKidsCmp ks₁ ks₂
      | o => o

  @[expose] def scopedKidsCmp :
      {ks₁ ks₂ : List Nat} → ScopedKids ks₁ → ScopedKids ks₂ → Ordering
    | _, _, .nil, .nil => .eq
    | _, _, .nil, .cons _ _ _ => .lt
    | _, _, .cons _ _ _, .nil => .gt
    | _, _, .cons _ b₁ r₁, .cons _ b₂ r₂ =>
      match abtCmp b₁ b₂ with
      | .eq => scopedKidsCmp r₁ r₂
      | o => o
end

/-- Purity survives polynomial expansion and cancellation by construction.
The proof field is erased by the compiler. -/
structure PrimAtom where
  term : ABT
  isPure : isPurePrim64Term term = true

@[expose] def PrimAtom.bvar (i : Nat) : PrimAtom := ⟨.bvar i, rfl⟩

/-- Monomial equality (`List PrimAtom`) using constructive `abtEq`. -/
@[expose] def monoEq : List PrimAtom → List PrimAtom → Bool
  | [], [] => true
  | a :: as, b :: bs => abtEq a.term b.term && monoEq as bs
  | _, _ => false

/-- Lexicographic monomial ordering for canonical polynomial sorting. -/
@[expose] def monoLt : List PrimAtom → List PrimAtom → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    match abtCmp a.term b.term with
    | .lt => true
    | .gt => false
    | .eq => monoLt as bs

/-- Insert an atom into a sorted monomial product list. -/
@[expose] def insertMonoAtom (a : PrimAtom) : List PrimAtom → List PrimAtom
  | [] => [a]
  | b :: bs =>
    match abtCmp a.term b.term with
    | .gt => b :: insertMonoAtom a bs
    | _ => a :: b :: bs

/-- Multiply two canonical monomials by sorted insertion. -/
@[expose] def mulMono : List PrimAtom → List PrimAtom → List PrimAtom
  | [], m₂ => m₂
  | a :: as, m₂ => insertMonoAtom a (mulMono as m₂)

/-- Canonical ring polynomial: list of `(coeff : UInt64, monomial : List PrimAtom)` terms. -/
abbrev PrimPoly := List (UInt64 × List PrimAtom)

/-- Add a single term `(c, m)` into a canonical polynomial, coalescing equal monomials and
dropping zero-coefficient terms. -/
@[expose] def addPolyTerm (c : UInt64) (m : List PrimAtom) : PrimPoly → PrimPoly
  | [] => if decide (c = 0) then [] else [(c, m)]
  | (c₀, m₀) :: rest =>
    if decide (c = 0) then
      (c₀, m₀) :: rest
    else if monoEq m m₀ then
      let c' := c + c₀
      if decide (c' = 0) then rest else (c', m₀) :: rest
    else if monoLt m m₀ then
      (c, m) :: (c₀, m₀) :: rest
    else
      (c₀, m₀) :: addPolyTerm c m rest

/-- Add two canonical polynomials. -/
@[expose] def addPoly : PrimPoly → PrimPoly → PrimPoly
  | [], p₂ => p₂
  | (c, m) :: rest, p₂ => addPolyTerm c m (addPoly rest p₂)

/-- Multiply a canonical polynomial by a single term `(c, m)`. -/
@[expose] def mulPolyTerm (c : UInt64) (m : List PrimAtom) : PrimPoly → PrimPoly
  | [] => []
  | (c₀, m₀) :: rest => addPolyTerm (c * c₀) (mulMono m m₀) (mulPolyTerm c m rest)

/-- Multiply two canonical polynomials. -/
@[expose] def mulPoly : PrimPoly → PrimPoly → PrimPoly
  | [], _ => []
  | (c, m) :: rest, p₂ => addPoly (mulPolyTerm c m p₂) (mulPoly rest p₂)

/-- Reify a monomial back into a `Prim64` product `ABT`. -/
@[expose] def monoToABT : List PrimAtom → ABT
  | [] => mkPrimLit 1
  | a :: ms => mkPrimBin .mul a.term (monoToABT ms)

/-- Reify a polynomial term `(c, m)` into `c * monoToABT m`. -/
@[expose] def polyTermToABT (c : UInt64) (m : List PrimAtom) : ABT :=
  mkPrimBin .mul (mkPrimLit c) (monoToABT m)

/-- Reify a canonical polynomial back into a `Prim64` sum-of-products `ABT`. -/
@[expose] def polyToABT : PrimPoly → ABT
  | [] => mkPrimLit 0
  | (c, m) :: rest => mkPrimBin .add (polyTermToABT c m) (polyToABT rest)

/-- Normalize a scalar word whose entire syntax has passed the purity check. -/
@[expose] def normPolyOfPure : (t : ABT) → isPurePrim64Term t = true → PrimPoly
  | .bvar i, _ => [(1, [.bvar i])]
  | .node op ks, ht =>
    match op with
    | .Prim64 (.lit w) => addPolyTerm w [] []
    | .Prim64 (.bin .add) =>
      match ks with
      | .cons _ a (.cons _ b .nil) =>
        addPoly (normPolyOfPure a (Bool.left_eq_true_of_and_eq_true ht))
          (normPolyOfPure b (Bool.right_eq_true_of_and_eq_true ht))
    | .Prim64 (.bin .mul) =>
      match ks with
      | .cons _ a (.cons _ b .nil) =>
        mulPoly (normPolyOfPure a (Bool.left_eq_true_of_and_eq_true ht))
          (normPolyOfPure b (Bool.right_eq_true_of_and_eq_true ht))
    | .Prim64 (.bin .sub) =>
      match ks with
      | .cons _ a (.cons _ b .nil) =>
        addPoly (normPolyOfPure a (Bool.left_eq_true_of_and_eq_true ht))
          (mulPolyTerm (0 - 1) [] (normPolyOfPure b (Bool.right_eq_true_of_and_eq_true ht)))
    | other => [(1, [⟨.node other ks, ht⟩])]

/-- Reject a non-word before evaluating any ring operations on it, including
cases where a zero coefficient would otherwise hide a forbidden operand. -/
@[expose] def normPoly (t : ABT) : Option PrimPoly :=
  if h : isPurePrim64Term t then some (normPolyOfPure t h) else none

/-- The acceptance domain is exactly the public scalar syntax. -/
theorem normPoly_isSome (t : ABT) : (normPoly t).isSome = isPurePrim64Term t := by
  unfold normPoly
  split
  · rename_i hp
    exact hp.symm
  · rename_i hp
    exact (Bool.eq_false_iff.mpr hp).symm

/-- Decidable equality on canonical `PrimPoly` values. -/
@[expose] def polyEq : PrimPoly → PrimPoly → Bool
  | [], [] => true
  | (c₁, m₁) :: p₁, (c₂, m₂) :: p₂ => decide (c₁ = c₂) && monoEq m₁ m₂ && polyEq p₁ p₂
  | _, _ => false

/-- Reflection succeeds only for a pair of normalized public words. -/
@[expose] def normPolyEq (lhs rhs : ABT) : Bool :=
  match normPoly lhs, normPoly rhs with
  | some p, some q => polyEq p q
  | _, _ => false

/-! ### Lazy scope projection for the zero-cutoff β fast path

Only the saturated depth field is observed. Compute that projection of the
packed summary directly, avoiding both hash computation and temporary child
lists. The same lift keeps overflow sticky under arbitrarily many binders. -/

mutual
  @[expose] def convDepth : ABT → Nat
    | .bvar i => CamSummary64v2.capFreeDepth16 (i + 1)
    | .node _ ks => convDepthKids ks

  @[expose] def convDepthKids : {ns : List Nat} → ScopedKids ns → Nat
    | _, .nil => 0
    | _, .cons k b rest =>
      CamSummary64.natMax (CamSummary64v2.liftFreeDepth k (convDepth b)) (convDepthKids rest)
end

mutual
  theorem convDepth_eq : (t : ABT) → convDepth t = (summaryV2Of t).freeDepth16
    | .bvar _ => rfl
    | .node _ ks => convDepthKids_eq ks

  theorem convDepthKids_eq : {ns : List Nat} → (ks : ScopedKids ns) →
      convDepthKids ks = (CamSummary64v2.foldChildrenV2 (summaryV2Kids ks)).1
    | _, .nil => rfl
    | _, .cons k b rest => by
      rw [convDepthKids, convDepth_eq b, convDepthKids_eq rest]
      rfl
end

/-- A certified lazy depth field per collision-resolved arena handle. -/
structure ConvHeaderBank (A : CamArena) where
  arithmetic : Thunk PrimTable
  arithmetic_eq : ∀ i : Fin A.size, ∀ f, arithmetic.get.read i.val f = evalPrim64 f (A.nodeAt i)
  slots : Thunk (Array (Thunk Nat))
  size_eq : slots.get.size = A.size
  correct : ∀ i : Fin A.size,
    (slots.get[i.val]'(Nat.lt_of_lt_of_eq i.isLt size_eq.symm)).get = convDepth (A.nodeAt i)

/-- Allocate the shared array on the first β step. Each demanded slot is
filled once, even when many conversion steps reuse the same body. -/
@[expose] def convHeaders (A : CamArena) : ConvHeaderBank A :=
  let pack := fun i : Fin A.size => Thunk.mk fun _ => convDepth (A.nodeAt i)
  ⟨Thunk.mk (fun _ => primTable A), primTable_read A,
    Thunk.mk (fun _ => Array.ofFn pack), Array.size_ofFn, by
    intro i
    change ((Array.ofFn pack)[i.val]'(by rw [Array.size_ofFn]; exact i.isLt)).get = _
    rw [Aurora.Prelude.arrayGetOfFn]
    rfl⟩

/-- Read the arithmetic cache by handle, rejecting out-of-range operands. -/
@[expose] def primAt (A : CamArena) (bank : Option (ConvHeaderBank A)) (h fuel : Nat) :
    Option UInt64 :=
  if hi : h < A.size then
    match bank with
    | some b => b.arithmetic.get.read h fuel
    | none => evalPrim64 fuel (A.nodeAt ⟨h, hi⟩)
  else none

theorem primAt_eq (A : CamArena) (bank : Option (ConvHeaderBank A)) (h fuel : Nat) :
    primAt A bank h fuel = (arenaGet? A h).bind (evalPrim64 fuel) := by
  unfold primAt arenaGet?
  split
  · rename_i hi
    cases bank with
    | none => rfl
    | some b => exact b.arithmetic_eq ⟨h, hi⟩ fuel
  · rfl

/-- Compare the three child slots directly. Reconstructing a fresh outer node
would obscure the pointer identities supplied by the arena. -/
@[expose] def checkBetaInput (lhs : ABT) (pol : SysDPolarity) (prod ty body : ABT) : Bool :=
  match lhs with
  | .node (.Cut p) ks =>
    let (a, b, c) := unpackCutKids ks
    decide (p = pol) && sharedChildEq a prod && sharedChildEq b ty && sharedChildEq c body
  | _ => false

theorem checkBetaInput_iff (lhs : ABT) (pol : SysDPolarity) (prod ty body : ABT) :
    checkBetaInput lhs pol prod ty body = true ↔
      lhs = .node (.Cut pol) (.cons 0 prod (.cons 0 ty (.cons 1 body .nil))) := by
  constructor
  · intro h
    cases lhs with
    | bvar => cases h
    | node op ks =>
      cases op with
      | Cut p =>
        match ks with
        | .cons _ a (.cons _ b (.cons _ c .nil)) =>
          simp only [checkBetaInput, unpackCutKids, Bool.and_eq_true, decide_eq_true_eq] at h
          rw [h.1.1.1, eq_of_abtEq h.1.1.2, eq_of_abtEq h.1.2, eq_of_abtEq h.2]
      | _ => cases h
  · rintro rfl
    simp only [checkBetaInput, unpackCutKids, sharedChildEq, withPtrEq, abtEq_refl,
      decide_true, Bool.and_self]

private theorem handle_beq (A : CamArena) (rhsH h : Nat) (rhs : ABT)
    (ok : arenaGet? A rhsH = some rhs) (hi : h < A.size) :
    (rhsH == h) = (rhs == A.nodeAt ⟨h, hi⟩) := by
  unfold arenaGet? at ok
  split at ok
  · rename_i hr
    cases Option.some.inj ok
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq]
    constructor
    · rintro rfl
      exact abtEq_refl _
    · intro eq
      exact congrArg Fin.val (A.noDupNodes ⟨rhsH, hr⟩ ⟨h, hi⟩ (eq_of_abtEq eq))
  · cases ok

/-- The zero cutoff reduces the packed test to a single zero comparison.
A closed result is the old handle itself. Open and saturated slots take
the ordinary substitution path with no second summary traversal. -/
@[expose] def checkBetaResult (A : CamArena) (bank : Option (ConvHeaderBank A))
    (h rhsH : Nat) (prod rhs : ABT) : Bool :=
  if hi : h < A.size then
    let i : Fin A.size := ⟨h, hi⟩
    match bank with
    | none => rhs == substAt 0 prod (A.nodeAt i)
    | some headers =>
      let depth := (headers.slots.get[i.val]'(Nat.lt_of_lt_of_eq i.isLt headers.size_eq.symm)).get
      if depth = 0 then rhsH == h
      else rhs == substAt 0 prod (A.nodeAt i)
  else false

theorem checkBetaResult_eq (A : CamArena) (bank : Option (ConvHeaderBank A))
    (h rhsH : Nat) (prod rhs body : ABT) (ok : arenaGet? A h = some body)
    (hr : arenaGet? A rhsH = some rhs) :
    checkBetaResult A bank h rhsH prod rhs = (rhs == substAt 0 prod body) := by
  unfold arenaGet? at ok
  split at ok
  · rename_i hi
    cases Option.some.inj ok
    cases bank with
    | none => simp only [checkBetaResult, hi, ↓reduceDIte]
    | some headers =>
      have hw : (headers.slots.get[h]'(Nat.lt_of_lt_of_eq hi headers.size_eq.symm)).get =
          convDepth (A.nodeAt ⟨h, hi⟩) := headers.correct ⟨h, hi⟩
      simp only [checkBetaResult, hi, ↓reduceDIte, hw]
      split
      · rename_i hz
        rw [convDepth_eq] at hz
        have closed := ((camSummary64v2_closed_iff_freeDepth_zero _).mp hz).1
        rw [substAt, closed_subst_bypass _ _ closed]
        exact handle_beq A rhsH h rhs hr hi
      · rfl
  · cases ok

/-- Check one `ConvTapeStep` in a single bottom-up pass against previously verified handles `verified`.
Note `.trans` compares intermediate `CamArena` handles `b1H == b2H` in $O(1)$ without deep `abtEq`,
`.sweepCong` saturates indexed signatures, `.normEval` evaluates closed
`Prim64` trees reflectively, and `.normPolyEq` checks commutative-ring polynomial normal forms. -/
@[expose] def checkConvTapeStep (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (verified : Array (Nat × Nat)) (step : ConvTapeStep)
    (bank : Option (ConvHeaderBank A) := none) : Option (Nat × Nat) :=
  match step with
  | .refl nodeH =>
    match arenaGet? A nodeH with
    | some _ => some (nodeH, nodeH)
    | none => none
  | .symm prevIdx =>
    match verified[prevIdx]? with
    | some (aH, bH) => some (bH, aH)
    | none => none
  | .trans leftIdx rightIdx =>
    match verified[leftIdx]?, verified[rightIdx]? with
    | some (aH, b1H), some (b2H, cH) =>
      if b1H == b2H then some (aH, cH) else none
    | _, _ => none
  | .congKids op lhsH rhsH childTapeIdxs =>
    match arenaGet? A lhsH, arenaGet? A rhsH with
    | some (.node op₁ ks₁), some (.node op₂ ks₂) =>
      if h1 : op₁ = op then
        if h2 : op₂ = op then
          if checkConvTapeKids A verified (h1 ▸ ks₁) (h2 ▸ ks₂) childTapeIdxs then
            some (lhsH, rhsH)
          else
            none
        else none
      else none
    | _, _ => none
  | .betaCut pol lhsH rhsH prodH tyH consBodyH =>
    match arenaGet? A prodH, arenaGet? A tyH, arenaGet? A consBodyH,
          arenaGet? A lhsH, arenaGet? A rhsH with
    | some prod, some ty, some consBody, some lhs, some rhs =>
      if betaCutAllowed pol prod && checkBetaInput lhs pol prod ty consBody &&
          checkBetaResult A bank consBodyH rhsH prod rhs then
        some (lhsH, rhsH)
      else none
    | _, _, _, _, _ => none
  | .deltaUnfold sym lhsH rhsH =>
    match E sym.id, arenaGet? A lhsH, arenaGet? A rhsH with
    | some (body, envSealed), some lhs, some rhs =>
      let allowed := if envSealed then U sym.id else true
      if allowed && (lhs == .node (.Const sym) .nil) && (rhs == body) then
        some (lhsH, rhsH)
      else
        none
    | _, _, _ => none
  | .prim64Bin op w₁ w₂ lhsH rhsH =>
    match arenaGet? A lhsH, arenaGet? A rhsH with
    | some lhs, some rhs =>
      let expL : ABT :=
        .node (.Prim64 (.bin op))
          (.cons 0 (.node (.Prim64 (.lit w₁)) .nil)
            (.cons 0 (.node (.Prim64 (.lit w₂)) .nil) .nil))
      let expR : ABT := .node (.Prim64 (.lit (op.eval w₁ w₂))) .nil
      if (lhs == expL) && (rhs == expR) then some (lhsH, rhsH) else none
    | _, _ => none
  | .sweepCong lhsH rhsH =>
    if checkSweepCong A verified lhsH rhsH then some (lhsH, rhsH) else none
  | .normEval lhsH rhsH fuel =>
    match primAt A bank lhsH fuel, primAt A bank rhsH fuel with
    | some w₁, some w₂ => if decide (w₁ = w₂) then some (lhsH, rhsH) else none
    | _, _ => none
  | .normPolyEq lhsH rhsH =>
    match arenaGet? A lhsH, arenaGet? A rhsH with
    | some lhs, some rhs =>
      if normPolyEq lhs rhs then some (lhsH, rhsH) else none
    | _, _ => none

/-- Single-pass bottom-up loop over `tape : Array ConvTapeStep`, verifying step `i` once
and pushing its validated `(lhsH, rhsH)` handle pair onto `verified` (`0` fuel parameter). -/
@[expose] def runConvTapeCached (A : CamArena) (E : GlobalEnv) (U : UnfoldSet) (bank : ConvHeaderBank A)
    (tape : Array ConvTapeStep) : Nat → Array (Nat × Nat) → Option (Array (Nat × Nat))
  | 0, verified => some verified
  | rem + 1, verified =>
    let idx := tape.size - (rem + 1)
    match tape[idx]? with
    | none => none
    | some step =>
      match checkConvTapeStep A E U verified step (some bank) with
      | none => none
      | some pair => runConvTapeCached A E U bank tape rem (verified.push pair)

@[expose] def runConvTapeLoop (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (tape : Array ConvTapeStep) : Nat → Array (Nat × Nat) → Option (Array (Nat × Nat)) :=
  runConvTapeCached A E U (convHeaders A) tape

/-- **Bottom-Up Memoized `Array` Conversion Tape Checker (`checkConvTape`):**
Verifies every tape instruction exactly once in bottom-up topological order (`j < i`), returning
the final `(lhsH, rhsH)` `CamArena` handle pair on acceptance. -/
@[expose] def checkConvTape (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (tape : Array ConvTapeStep) : Option (Nat × Nat) :=
  match runConvTapeLoop A E U tape tape.size #[] with
  | none => none
  | some verified => verified.back?

end Aurora.Core.Judge

end
