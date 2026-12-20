module
public import Aurora.Core.ABTAndCAM

/-! # Total interning of valence-correct annotated arena trees

Valence is a property of the actual annotated tree. A node may still have
open variables. Typing those variables is the decoder's responsibility.
-/

public section
namespace Aurora.Core.ArenaDecoder
open Aurora.Core.ABT
open Aurora.Core.ABT.HomoiconicArena

mutual
  @[expose] def Valenced : UnfoldedNode24 → Prop
    | .bvar .. => True
    | .opNode op kids _ _ => kids.map Prod.fst = op.valence ∧ KidsValenced kids

  @[expose] def KidsValenced : List (Nat × UnfoldedNode24) → Prop
    | [] => True
    | (_, t) :: ts => Valenced t ∧ KidsValenced ts
end

mutual
  /-- A sufficient upper bound for new slots, counting each occurrence. -/
  @[expose] def nodeCount24 : UnfoldedNode24 → Nat
    | .bvar .. => 1
    | .opNode _ kids _ _ => kidsCount24 kids + 1

  @[expose] def kidsCount24 : List (Nat × UnfoldedNode24) → Nat
    | [] => 0
    | (_, t) :: ts => nodeCount24 t + kidsCount24 ts
end

abbrev Tree := {t : UnfoldedNode24 // Valenced t}

namespace Tree

@[expose] def var (i : Nat) (hidden : Bool := false) : Tree :=
  ⟨.bvar i hidden, trivial⟩

@[simp] theorem var_val (i : Nat) (hidden : Bool) :
    (var i hidden).val = .bvar i hidden := rfl

theorem kids_valenced (kids : List (Nat × Tree)) :
    KidsValenced (kids.map fun p => (p.1, p.2.val)) := by
  induction kids with
  | nil => trivial
  | cons p _ ih => exact ⟨p.2.property, ih⟩

@[expose] def node (op : AuroraOp) (kids : List (Nat × Tree))
    (arity : kids.map Prod.fst = op.valence := by rfl)
    (hidden : Bool := false) (weight : UInt64 := 1) : Tree :=
  ⟨.opNode op (kids.map fun p => (p.1, p.2.val)) weight hidden,
    ⟨by rw [List.map_map]; exact arity, kids_valenced kids⟩⟩

@[simp] theorem node_val (op : AuroraOp) (kids : List (Nat × Tree))
    (arity : kids.map Prod.fst = op.valence) (hidden : Bool) (weight : UInt64) :
    (node op kids arity hidden weight).val =
      .opNode op (kids.map fun p => (p.1, p.2.val)) weight hidden := rfl

end Tree

private theorem internLayer_total (A : HomoiconicArena) (n : ArenaNode24)
    (sc : A.NodeClosedIn n) (room : A.nodes.size + 1 < 2147483648) :
    ∃ B h, A.internNode24? n = some (B,h) ∧ B.nodes.size ≤ A.nodes.size + 1 := by
  refine ⟨(A.internNode24 n).1, (A.internNode24 n).2,
    (internNode24?_spec _ _ _).mpr ⟨⟨sc, room⟩, rfl⟩, ?_⟩
  unfold internNode24
  dsimp only
  split <;> simp

mutual
  private theorem internNode_bounded (t : UnfoldedNode24) {A : HomoiconicArena}
      (v : A.Valid) (ht : Valenced t)
      (room : A.nodes.size + nodeCount24 t < 2147483648) :
      ∃ B h, A.internAnnotatedNode t = some (B,h) ∧
        B.nodes.size ≤ A.nodes.size + nodeCount24 t := by
    cases t with
    | bvar i b => exact internLayer_total A (.bvar i b) trivial room
    | opNode op ts w b =>
      rw [Valenced] at ht
      rw [nodeCount24] at room ⊢
      obtain ⟨D, refs, ok, _, _, bound, arity, edges⟩ :=
        internKids_bounded ts v ht.2 (by omega)
      have sc : D.NodeClosedIn (.opNode op refs w b) :=
        ⟨arity.trans ht.1, edges⟩
      obtain ⟨B,h,top,up⟩ := internLayer_total D _ sc (by omega)
      refine ⟨B, h, ?_, by omega⟩
      rw [internAnnotatedNode, ok]
      exact top

  private theorem internKids_bounded (ts : List (Nat × UnfoldedNode24)) {A : HomoiconicArena}
      (v : A.Valid) (ht : KidsValenced ts)
      (room : A.nodes.size + kidsCount24 ts < 2147483648) :
      ∃ B refs, internAnnotatedKids A ts = some (B,refs) ∧ B.Valid ∧
        A.nodes.size ≤ B.nodes.size ∧ B.nodes.size ≤ A.nodes.size + kidsCount24 ts ∧
        refs.map Prod.fst = ts.map Prod.fst ∧ ∀ p ∈ refs, p.2 < B.nodes.size := by
    cases ts with
    | nil => exact ⟨A, [], rfl, v, Nat.le_refl _, Nat.le_refl _, rfl, by simp⟩
    | cons p ts =>
      rcases p with ⟨k,t⟩
      rw [KidsValenced] at ht
      rw [kidsCount24] at room ⊢
      obtain ⟨D,h,first,up⟩ := internNode_bounded t v ht.1 (by omega)
      obtain ⟨vd, ad, lt, _⟩ := internAnnotatedNode_roundtrip t v first
      obtain ⟨B,refs,rest,vb,db,upper,arity,edges⟩ :=
        internKids_bounded ts vd ht.2 (by omega)
      refine ⟨B, (k,h.toNat) :: refs, ?_, vb, Nat.le_trans ad.size db, by omega, ?_, ?_⟩
      · simp only [internAnnotatedKids, first, Option.bind_some, rest, Option.map_some]
      · simp only [List.map_cons, arity]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact Nat.lt_of_lt_of_le lt db
        · exact edges p hp
end

/-- A valid base and room for one slot per occurrence suffice, even if
the interner cannot reuse a single slot. -/
theorem internAnnotatedNode_total {A : HomoiconicArena} (v : A.Valid)
    (t : UnfoldedNode24) (ht : Valenced t)
    (room : A.nodes.size + nodeCount24 t < 2147483648) :
    ∃ B h, A.internAnnotatedNode t = some (B,h) := by
  obtain ⟨B,h,ok,_⟩ := internNode_bounded t v ht room
  exact ⟨B,h,ok⟩

/-- Readback recovers every operator payload, edge binder and visibility bit. -/
theorem Tree.intern_roundtrip (t : Tree) {A : HomoiconicArena} (v : A.Valid)
    (room : A.nodes.size + nodeCount24 t.val < 2147483648) :
    ∃ B h, A.internAnnotatedNode t.val = some (B,h) ∧ B.Valid ∧ A.Extends B ∧
      h.toNat < B.nodes.size ∧ B.unfoldNode24 B.nodes.size h.toNat = some t.val := by
  obtain ⟨B,h,ok⟩ := internAnnotatedNode_total v t.val t.property room
  exact ⟨B,h,ok,internAnnotatedNode_roundtrip t.val v ok⟩

/-- The fill edge binds two names. A repeated leaf below it may share the
same slot as the first operand, so occurrence count remains an upper bound. -/
theorem fill_layout :
    let kids : List (Nat × UnfoldedNode24) := [(0, .bvar 0), (0, .bvar 1), (2, .bvar 0)]
    let t := UnfoldedNode24.opNode (.coSubCut 3 2 7 true) kids
    KidsValenced kids ∧ Valenced t ∧ nodeCount24 t = 4 ∧
      ∃ B h, empty.internAnnotatedNode t = some (B,h) ∧ B.Valid ∧
        B.unfoldNode24 B.nodes.size h.toNat = some t := by
  intro kids t
  have hk : KidsValenced kids := ⟨trivial, trivial, trivial, trivial⟩
  have ht : Valenced t := ⟨rfl, hk⟩
  have count : nodeCount24 t = 4 := rfl
  obtain ⟨B,h,ok,v,_,_,read⟩ := Tree.intern_roundtrip ⟨t, ht⟩ empty_valid
    (by change 0 + nodeCount24 t < 2147483648; rw [count]; decide)
  exact ⟨hk,ht,count,B,h,ok,v,read⟩

end Aurora.Core.ArenaDecoder
end
