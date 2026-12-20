module
public import Aurora.Core.ArenaDecoder.Dag

/-! # Occurrence bounds for syntax consumers

A handle read produces a shared tree and its logical occurrence count in
one pass. Keep the occurrence limit for clients that subsequently visit
every occurrence (notably canonical re-quotation). Structural clients can
instead use the distinct-handle budget in `readDagBounded`.
-/

public section
namespace Aurora.Core.ArenaDecoder
open Aurora.Core.ABT
open Aurora.Core.ABT.HomoiconicArena

/-- Return the unspent occurrence allowance, failing on malformed edges,
insufficient depth, missing references or insufficient allowance. -/
@[expose] def visitBudget (a : HomoiconicArena) (depth i limit : Nat) : Option Nat :=
  (Dag.visit a (i+1) (limit+1) depth i ∅).bind fun r =>
    if r.2.2 ≤ limit then some (limit - r.2.2) else none

@[expose] def fitsBudget (a : HomoiconicArena) (i limit : Nat) : Bool :=
  (visitBudget a (i+1) i limit).isSome

@[expose] def readOccurrenceBounded (a : HomoiconicArena) (i limit : Nat) :
    Option UnfoldedNode24 :=
  (Dag.decode a i (i+1) (limit+1)).bind fun x => if x.2 ≤ limit then some x.1 else none

theorem readOccurrenceBounded_eq (a : HomoiconicArena) (i limit : Nat)
    (v : a.Valid) (hi : i < a.nodes.size) :
    readOccurrenceBounded a i limit =
      if fitsBudget a i limit then readDagBounded a i (i+1) else none := by
  obtain ⟨t,h⟩ := unfoldNode24_present a v _ _ hi hi
  have g := (graphAt_iff v hi _).mpr h
  obtain ⟨m,hv⟩ := Dag.visit_full (limit+1) g (Nat.lt_succ_self i)
  rw [readDagBounded_full v hi,h,readOccurrenceBounded,
    Dag.decode_complete _ g (Nat.lt_succ_self _),fitsBudget,visitBudget,hv]
  by_cases hc : min (limit+1) (nodeCount24 t) ≤ limit <;> simp [hc]

variable {a : HomoiconicArena} {i : Nat} {t : UnfoldedNode24}

theorem visitBudget_eq (g : GraphAt a i t) (depth : Nat) (hf : i < depth) :
    ∀ limit, visitBudget a depth i limit =
      if nodeCount24 t ≤ limit then some (limit - nodeCount24 t) else none := by
  intro limit
  obtain ⟨m,h⟩ := Dag.visit_full (limit+1) g hf
  rw [visitBudget,h, Option.bind_some]
  by_cases hc : nodeCount24 t ≤ limit
  · rw [Nat.min_eq_right (Nat.le_succ_of_le hc)]
  · simp [Nat.min_eq_left (Nat.lt_of_not_ge hc),hc]

theorem fitsBudget_iff (g : GraphAt a i t) (limit : Nat) :
    fitsBudget a i limit = true ↔ nodeCount24 t ≤ limit := by
  rw [fitsBudget, visitBudget_eq g _ (Nat.lt_succ_self _)]
  by_cases h : nodeCount24 t ≤ limit <;> simp [h]

/-- The fill requires four logical occurrences, even though a leaf is shared. -/
theorem shared_fill_budget :
    let kids : List (Nat × UnfoldedNode24) := [(0, .bvar 0), (0, .bvar 1), (2, .bvar 0)]
    let root := UnfoldedNode24.opNode (.coSubCut 3 2 7 true) kids
    ∃ (b : HomoiconicArena) (i : Nat) (refs : List (Nat × Nat)),
      b.Valid ∧ GraphAt b i root ∧ GraphKids b i refs kids ∧
      fitsBudget b i 3 = false ∧ fitsBudget b i 4 = true := by
  intro kids root
  obtain ⟨_,_,count,b,h,ok,v,read⟩ := fill_layout
  change nodeCount24 root = 4 at count
  have lt := (internAnnotatedNode_roundtrip _ empty_valid ok).2.2.1
  have graph : GraphAt b h.toNat root := (graphAt_iff v lt root).mpr read
  have low : fitsBudget b h.toNat 3 = false := by
    apply Bool.eq_false_iff.mpr
    intro small
    have bad := (fitsBudget_iff graph 3).mp small
    rw [count] at bad
    exact Nat.not_succ_le_self 3 bad
  have high : fitsBudget b h.toNat 4 = true := (fitsBudget_iff graph _).mpr (Nat.le_of_eq count)
  unfold root at graph
  cases graph with
  | opNode found children =>
    exact ⟨b,h.toNat,_,v,.opNode found children,children,low,high⟩

/-! A family of valid, hash-consed diamonds. Each new join takes the
previous result directly and through one unary edge. Counting occurrences
therefore doubles at every layer, while arena size increases by two. -/

namespace Diamond

@[expose] def tree : Nat → UnfoldedNode24
  | 0 => .opNode (.kernel (.Con 0 2)) [(0,.bvar 0),(0,.bvar 0)]
  | d+1 =>
    let prev := tree d
    .opNode (.kernel (.Con 0 2)) [(0,.opNode (.kernel (.Con 1 1)) [(0,prev)]),(0,prev)]

private theorem count (d : Nat) : 2^(d+1) ≤ nodeCount24 (tree d) := by
  induction d with
  | zero => decide
  | succ d ih =>
    simp only [tree, nodeCount24, kidsCount24, Nat.pow_succ _ (d+1)]
    omega

private theorem height (d : Nat) (g : GraphAt a i (tree d)) : 2*d+1 ≤ i := by
  induction d generalizing i with
  | zero =>
    rw [tree] at g
    cases g with
    | opNode _ kids =>
      cases kids with
      | cons lt _ _ => omega
  | succ d ih =>
    rw [tree] at g
    cases g with
    | opNode _ kids =>
      cases kids with
      | cons lt unary _ =>
        cases unary with
        | opNode _ inner =>
          cases inner with
          | cons sub g _ =>
            have smaller := ih g
            omega

private theorem insert (a : HomoiconicArena) (v : a.Valid) (node : ArenaNode24)
    (sc : a.NodeClosedIn node) (room : a.nodes.size + 1 < 2147483648) :
    ∃ b j, b.Valid ∧ a.Extends b ∧ j < b.nodes.size ∧ b.nodes.size ≤ a.nodes.size + 1 ∧
      b.unfoldNode24 b.nodes.size j = unfoldLayer24 (a.unfoldNode24 a.nodes.size) node := by
  obtain ⟨w,ext,lt,h⟩ := unfoldNode24_internNode24_roundtrip a v node sc room
  refine ⟨_,_,w,ext,lt,?_,h⟩
  change (a.internNode24 node).1.nodes.size ≤ a.nodes.size + 1
  unfold internNode24
  dsimp only
  split <;> simp

private theorem build (d : Nat) (room : 2*(d+1) < 2147483648) :
    ∃ a : HomoiconicArena, ∃ i, a.Valid ∧ i < a.nodes.size ∧ a.nodes.size ≤ 2*(d+1) ∧
      a.unfoldNode24 a.nodes.size i = some (tree d) := by
  induction d with
  | zero =>
    obtain ⟨a,i,v,_,lt,size,h⟩ := insert empty empty_valid (.bvar 0) trivial (by decide)
    change a.nodes.size ≤ 0 + 1 at size
    change a.unfoldNode24 a.nodes.size i = some (.bvar 0) at h
    obtain ⟨b,j,w,_,lj,sb,g⟩ :=
      insert a v (.opNode (.kernel (.Con 0 2)) [(0,i),(0,i)])
        ⟨rfl,by simp [lt]⟩ (by omega)
    exact ⟨b,j,w,lj,by omega,by
      rw [g]
      simp [unfoldLayer24,mapLayer24,h,gatherKids24,tree]⟩
  | succ d ih =>
    obtain ⟨a,i,v,lt,size,h⟩ := ih (by omega)
    obtain ⟨b,j,w,ext,lj,sb,g⟩ :=
      insert a v (.opNode (.kernel (.Con 1 1)) [(0,i)])
        ⟨rfl,by simp [lt]⟩ (by omega)
    have li := Nat.lt_of_lt_of_le lt ext.size
    have back := (unfoldNode24_extends v ext _ _ _ lt lt li).symm.trans h
    obtain ⟨c,k,u,_,lk,sc,z⟩ :=
      insert b w (.opNode (.kernel (.Con 0 2)) [(0,j),(0,i)])
        ⟨rfl,by simp [lj,li]⟩ (by omega)
    exact ⟨c,k,u,lk,by omega,by
      rw [z]
      simp only [unfoldLayer24,mapLayer24,List.map_cons,List.map_nil,g,back,h,gatherKids24,
        Option.map_some,tree]⟩

/-- Every positive depth fitting the arena capacity has a valid diamond
with exactly two handles per level and at least 2^depth logical nodes. -/
theorem linear_budget (depth : Nat) (pos : 0 < depth) (room : 2*depth < 2147483648) :
    ∃ a : HomoiconicArena, ∃ i t, a.Valid ∧ a.nodes.size = 2*depth ∧ GraphAt a i t ∧
      2^depth ≤ nodeCount24 t ∧ fitsDagBudget a i (2*depth) = true ∧
      readDagBounded a i (2*depth) = some t := by
  cases depth with
  | zero => cases pos
  | succ d =>
    obtain ⟨a,i,v,hi,size,h⟩ := build d room
    have g := (graphAt_iff v hi _).mpr h
    have ht := height d g
    have read : readDagBounded a i (2*(d+1)) = some (tree d) := by
      rw [readDagBounded, Dag.decode_complete 0 g (Nat.lt_of_lt_of_le hi size)]
      rfl
    exact ⟨a,i,tree d,v,by omega,g,count d,by rw [fitsDagBudget,read]; rfl,read⟩

end Diamond

end Aurora.Core.ArenaDecoder
end
