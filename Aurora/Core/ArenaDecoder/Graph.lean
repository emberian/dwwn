module
public import Aurora.Core.ArenaDecoder.Intern

/-! # Exact agreement with a resident arena subgraph

GraphAt relates an actual slot to a fully annotated tree. GraphKids
checks edges in order, including every binder count and strict back-edge.
Shared slots can be used at multiple edges.
-/

public section
namespace Aurora.Core.ArenaDecoder
open Aurora.Core.ABT
open Aurora.Core.ABT.HomoiconicArena

mutual
  inductive GraphAt (a : HomoiconicArena) : Nat → UnfoldedNode24 → Prop where
    | bvar {i j : Nat} {b : Bool} (hit : a.nodes[i]? = some (.bvar j b)) :
        GraphAt a i (.bvar j b)
    | opNode {i : Nat} {op : AuroraOp} {refs : List (Nat × Nat)}
        {ts : List (Nat × UnfoldedNode24)} {w : UInt64} {b : Bool}
        (hit : a.nodes[i]? = some (.opNode op refs w b)) (kids : GraphKids a i refs ts) :
        GraphAt a i (.opNode op ts w b)

  inductive GraphKids (a : HomoiconicArena) :
      Nat → List (Nat × Nat) → List (Nat × UnfoldedNode24) → Prop where
    | nil {i : Nat} : GraphKids a i [] []
    | cons {i k j : Nat} {t : UnfoldedNode24} {refs : List (Nat × Nat)}
        {ts : List (Nat × UnfoldedNode24)} (earlier : j < i)
        (child : GraphAt a j t) (tail : GraphKids a i refs ts) :
        GraphKids a i ((k,j) :: refs) ((k,t) :: ts)
end

private theorem graphKids_iff {a : HomoiconicArena} {i : Nat}
    (get : Nat → Option UnfoldedNode24)
    (child : ∀ j, j < i → ∀ t, GraphAt a j t ↔ get j = some t)
    (refs : List (Nat × Nat)) (order : ∀ p ∈ refs, p.2 < i)
    (ts : List (Nat × UnfoldedNode24)) :
    GraphKids a i refs ts ↔
      gatherKids24 (refs.map fun (k,j) => (k, get j)) = some ts := by
  induction refs generalizing ts with
  | nil =>
    constructor
    · intro h; cases h; rfl
    · intro h
      change some [] = some ts at h
      cases h
      exact .nil
  | cons p refs ih =>
    rcases p with ⟨k,j⟩
    have sub := ih fun q hq => order q (List.mem_cons_of_mem _ hq)
    have lt : j < i := order _ List.mem_cons_self
    constructor
    · intro h
      cases h with
      | cons _ first rest =>
        simp only [List.map_cons, (child j lt _).mp first, gatherKids24,
          (sub _).mp rest, Option.map_some]
    · intro h
      cases e : get j with
      | none => simp [e, gatherKids24] at h
      | some t =>
        simp only [List.map_cons, e, gatherKids24, Option.map_eq_some_iff] at h
        obtain ⟨us, tail, rfl⟩ := h
        exact .cons lt ((child j lt _).mpr e) ((sub us).mpr tail)

private theorem graphAt_fuel {a : HomoiconicArena} (v : a.Valid) (fuel i : Nat)
    (hi : i < a.nodes.size) (hf : i < fuel) (t : UnfoldedNode24) :
    GraphAt a i t ↔ a.unfoldNode24 fuel i = some t := by
  induction fuel generalizing i t with
  | zero => cases hf
  | succ fuel ih =>
    have hit := Array.getElem?_eq_getElem hi
    have scopeOk := v.scopes i hi
    cases e : a.nodes[i] with
    | bvar j b =>
      rw [e] at hit
      rw [unfoldNode24, hit, Option.bind_some]
      change GraphAt a i t ↔ some (UnfoldedNode24.bvar j b) = some t
      constructor
      · intro h
        cases h with
        | bvar found => rw [hit] at found; cases found; rfl
        | opNode found _ => rw [hit] at found; cases found
      · intro h; cases h; exact .bvar hit
    | opNode op refs w b =>
      rw [e] at hit scopeOk
      have kids := graphKids_iff (a := a) (i := i) (a.unfoldNode24 fuel)
        (fun j hj => ih j (Nat.lt_trans hj hi) (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hf)))
        refs scopeOk.2
      simp only [unfoldNode24, hit, Option.bind_some, unfoldLayer24, mapLayer24,
        Option.map_eq_some_iff]
      constructor
      · intro h
        cases h with
        | bvar found => rw [hit] at found; cases found
        | opNode found children =>
          rw [hit] at found
          cases found
          exact ⟨_, (kids _).mp children, rfl⟩
      · rintro ⟨ts, ok, rfl⟩
        exact .opNode hit ((kids ts).mpr ok)

/-- The arena's slot count suffices to unfold every reachable node. -/
theorem graphAt_iff {a : HomoiconicArena} (v : a.Valid) {i : Nat}
    (hi : i < a.nodes.size) (t : UnfoldedNode24) :
    GraphAt a i t ↔ a.unfoldNode24 a.nodes.size i = some t :=
  graphAt_fuel v _ _ hi hi t

/-- Quotation supplies the independent graph derivation even when the
interner shares child references or reuses an existing root. -/
theorem Tree.intern_graph (t : Tree) {a : HomoiconicArena} (v : a.Valid)
    (room : a.nodes.size + nodeCount24 t.val < 2147483648) :
    ∃ b h, a.internAnnotatedNode t.val = some (b,h) ∧ b.Valid ∧ a.Extends b ∧
      h.toNat < b.nodes.size ∧ GraphAt b h.toNat t.val := by
  obtain ⟨b,h,ok,vb,ext,lt,read⟩ := t.intern_roundtrip v room
  exact ⟨b,h,ok,vb,ext,lt,(graphAt_iff vb lt _).mpr read⟩

mutual
  /-- Compare every annotated field. A summary hit cannot establish equality. -/
  @[expose] def sameTree : UnfoldedNode24 → UnfoldedNode24 → Bool
    | .bvar i b, .bvar j c => i == j && b == c
    | .opNode op xs w b, .opNode op' ys w' c =>
      decide (op = op') && sameKids xs ys && w == w' && b == c
    | _, _ => false

  @[expose] def sameKids :
      List (Nat × UnfoldedNode24) → List (Nat × UnfoldedNode24) → Bool
    | [], [] => true
    | (k,t) :: ts, (j,u) :: us => k == j && sameTree t u && sameKids ts us
    | _, _ => false
end

mutual
  @[simp] theorem sameTree_iff (x y : UnfoldedNode24) : sameTree x y = true ↔ x = y := by
    cases x with
    | bvar => cases y <;> simp [sameTree]
    | opNode op xs w b =>
      cases y with
      | bvar => simp [sameTree]
      | opNode op' ys w' c =>
        simp [sameTree, sameKids_iff xs ys, and_assoc]

  @[simp] theorem sameKids_iff (xs ys : List (Nat × UnfoldedNode24)) :
      sameKids xs ys = true ↔ xs = ys := by
    cases xs with
    | nil => cases ys <;> simp [sameKids]
    | cons p ps =>
      rcases p with ⟨k,t⟩
      cases ys with
      | nil => simp [sameKids]
      | cons q qs =>
        rcases q with ⟨j,u⟩
        simp [sameKids, sameTree_iff t u, sameKids_iff ps qs, and_assoc]
end

end Aurora.Core.ArenaDecoder
end
