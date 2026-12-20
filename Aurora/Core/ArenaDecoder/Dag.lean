module
public import Aurora.Core.ArenaDecoder.Graph
public import Aurora.Core.ABTAndCAM.Radix

/-! # A bounded read of a shared arena

Reserve a slot before following its references. Each completed entry stores
the reconstructed node (shared by pointer) and its capped occurrence count.
Structural reads use cap zero. Occurrence-bounded consumers saturate at
one above their allowance, so a diamond never creates huge integers.
The latter protects subsequent consumers that recurse over syntax without
memoization. Neither allocation nor the handle budget charges repeated edges
as fresh nodes. Only reachable slots are consulted.
-/

public section
namespace Aurora.Core.ArenaDecoder
open Aurora.Core.ABT
open Aurora.Core.ABT.HomoiconicArena

/-- Interning a shared leaf gives a real ordered graph with nonempty
children and both zero and nonzero binder labels. -/
theorem shared_fill_graph :
    let kids : List (Nat × UnfoldedNode24) := [(0, .bvar 0), (0, .bvar 1), (2, .bvar 0)]
    let root := UnfoldedNode24.opNode (.coSubCut 3 2 7 true) kids
    ∃ (b : HomoiconicArena) (i : Nat) (refs : List (Nat × Nat)),
      b.Valid ∧ GraphAt b i root ∧ GraphKids b i refs kids := by
  intro kids root
  obtain ⟨_,_,_,b,h,ok,v,read⟩ := fill_layout
  have lt := (internAnnotatedNode_roundtrip _ empty_valid ok).2.2.1
  have graph : GraphAt b h.toNat root := (graphAt_iff v lt root).mpr read
  unfold root at graph
  cases graph with
  | opNode found children =>
    exact ⟨b,h.toNat,_,v,.opNode found children,children⟩

namespace Dag

abbrev Entry := UnfoldedNode24 × Nat
structure Memo where
  data : NatIndex (Option Entry)
  size : Nat

namespace Memo

instance : EmptyCollection Memo := ⟨⟨∅,0⟩⟩
instance : Membership Nat Memo := ⟨fun m i => i ∈ m.data⟩
instance (m : Memo) (i : Nat) : Decidable (i ∈ m) := inferInstanceAs (Decidable (i ∈ m.data))
instance : GetElem? Memo Nat (Option Entry) (fun m i => i ∈ m) where
  getElem m i h := m.data[i]'h
  getElem? m i := m.data[i]?

@[expose] def insert (m : Memo) (i : Nat) (x : Option Entry) : Memo :=
  ⟨m.data.insert i x, if i ∈ m then m.size else m.size+1⟩

variable {m : Memo} {i j : Nat} {x : Option Entry}

theorem mem_iff_isSome_getElem? : i ∈ m ↔ m[i]?.isSome := Iff.rfl
theorem mem_insert : j ∈ m.insert i x ↔ i == j ∨ j ∈ m := NatIndex.mem_insert
@[simp] theorem getElem?_empty : (∅ : Memo)[i]? = none := NatIndex.getElem?_empty
@[simp] theorem not_mem_empty : i ∉ (∅ : Memo) := NatIndex.not_mem_empty

theorem getElem?_insert :
    (m.insert i x)[j]? = if i == j then some x else m[j]? := NatIndex.getElem?_insert

@[simp] theorem getElem?_insert_self :
    (m.insert i x)[i]? = some x := NatIndex.getElem?_insert_self

theorem size_insert :
    (m.insert i x).size = if i ∈ m then m.size else m.size + 1 := rfl

/-- Ghost enumeration. No runtime list of visited handles is needed. -/
private def Cover (m : Memo) : Prop :=
  ∃ keys : List Nat, keys.Nodup ∧ keys.length = m.size ∧ ∀ j, j ∈ keys ↔ j ∈ m

@[simp] private theorem cover_empty : Cover ∅ := by
  exact ⟨[],.nil,rfl,by simp⟩

private theorem Cover.insert (h : Cover m) (i : Nat) (x : Option Entry) :
    Cover (m.insert i x) := by
  obtain ⟨ks,nd,sz,mem⟩ := h
  by_cases hi : i ∈ m
  · refine ⟨ks,nd,by rw [size_insert,ite_eq_left hi,sz],?_⟩
    intro j
    rw [mem,mem_insert,beq_iff_eq]
    exact ⟨Or.inr,fun h => h.elim (fun e => e ▸ hi) id⟩
  · refine ⟨i :: ks,List.nodup_cons.mpr ⟨fun h => hi ((mem i).mp h),nd⟩,?_,?_⟩
    · rw [List.length_cons, size_insert,ite_eq_right hi,sz]
    · intro j
      rw [List.mem_cons,mem,mem_insert,beq_iff_eq,eq_comm]

end Memo

abbrev Reader := Nat → Memo → Option (Memo × Entry)

@[expose] def children (cap : Nat) (get : Reader) (bound : Nat) :
    List (Nat × Nat) → Memo → Option (Memo × List (Nat × UnfoldedNode24) × Nat)
  | [], m => some (m, [], 0)
  | (k,j) :: refs, m =>
    if j < bound then do
      let (m, t, n) ← get j m
      let (m, ts, ns) ← children cap get bound refs m
      return (m, (k,t) :: ts, min cap (n + ns))
    else none

@[expose] def visit (a : HomoiconicArena) (limit cap : Nat) : Nat → Reader
  | 0, _, _ => none
  | d + 1, i, m =>
    match m[i]? with
    | some (some x) => some (m, x)
    | some none => none
    | none =>
      if m.size < limit then
        match a.nodes[i]? with
        | none => none
        | some (.bvar j b) =>
          let x : Entry := (.bvar j b, min cap 1)
          some (m.insert i (some x), x)
        | some (.opNode op refs w b) => do
          let (m, ts, n) ← children cap (visit a limit cap d) i refs (m.insert i none)
          let x : Entry := (.opNode op ts w b, min cap (n+1))
          return (m.insert i (some x), x)
      else none

@[expose] def decode (a : HomoiconicArena) (i limit cap : Nat) : Option Entry :=
  (visit a limit cap (i+1) i ∅).map Prod.snd

private theorem uniqueKids {a : HomoiconicArena} {i : Nat}
    (unique : ∀ j, j < i → ∀ x y, GraphAt a j x → GraphAt a j y → x = y)
    {refs : List (Nat × Nat)} {xs ys : List (Nat × UnfoldedNode24)}
    (x : GraphKids a i refs xs) (y : GraphKids a i refs ys) : xs = ys := by
  induction refs generalizing xs ys with
  | nil => cases x; cases y; rfl
  | cons p refs ih =>
    cases x with
    | cons lt x xs =>
      cases y with
      | cons _ y ys => rw [unique _ lt _ _ x y, ih xs ys]

private theorem unique {a : HomoiconicArena} {i : Nat} {x y : UnfoldedNode24}
    (hx : GraphAt a i x) (hy : GraphAt a i y) : x = y := by
  induction i using Nat.strongRecOn generalizing x y with
  | ind i ih =>
    cases hx with
    | bvar h =>
      cases hy with
      | bvar g => rw [h] at g; cases g; rfl
      | opNode g _ => rw [h] at g; cases g
    | opNode h xs =>
      cases hy with
      | bvar g => rw [h] at g; cases g
      | opNode g ys =>
        rw [h] at g
        cases g
        rw [uniqueKids (fun j lt _ _ => ih j lt) xs ys]

private structure Good (a : HomoiconicArena) (limit cap : Nat) (active : Nat → Prop)
    (m : Memo) : Prop where
  cover : m.Cover
  keys : ∀ j ∈ m, j < limit
  pending : ∀ j, m[j]? = some none → active j
  complete : ∀ j t n, m[j]? = some (some (t,n)) → GraphAt a j t ∧ n = min cap (nodeCount24 t)

variable {a : HomoiconicArena} {limit cap : Nat} {active : Nat → Prop} {m : Memo}
  {i : Nat} {t : UnfoldedNode24}

private theorem Good.room (ok : Good a limit cap active m) (hi : i < limit)
    (miss : m[i]? = none) : m.size < limit := by
  obtain ⟨ks,nd,sz,mem⟩ := ok.cover
  have fresh : i ∉ ks := by
    intro h
    have key := (mem _).mp h
    rw [Memo.mem_iff_isSome_getElem?, miss] at key
    cases key
  have distinct := List.nodup_cons.mpr ⟨fresh, nd⟩
  have bound : i :: ks ⊆ List.range limit := by
    intro j hj
    apply List.mem_range.mpr
    rcases List.mem_cons.mp hj with rfl | h
    · exact hi
    · exact ok.keys j ((mem _).mp h)
  change m.size + 1 ≤ limit
  simpa only [List.length_cons, sz, List.length_range] using
    distinct.length_le_of_subset bound

private theorem Good.reserve (ok : Good a limit cap active m) (hi : i < limit) :
    Good a limit cap (fun j => i = j ∨ active j) (m.insert i none) := by
  constructor
  · exact ok.cover.insert _ _
  · intro j h
    rcases Memo.mem_insert.mp h with eq | hj
    · exact (eq_of_beq eq) ▸ hi
    · exact ok.keys j hj
  · intro j h
    rw [Memo.getElem?_insert] at h
    split at h
    · exact .inl (eq_of_beq ‹_›)
    · exact .inr (ok.pending j h)
  · intro j t n h
    rw [Memo.getElem?_insert] at h
    split at h
    · cases h
    · exact ok.complete j t n h

private theorem Good.finish (ok : Good a limit cap (fun j => i = j ∨ active j) m)
    (hi : i < limit) (g : GraphAt a i t) :
    Good a limit cap active (m.insert i (some (t,min cap (nodeCount24 t)))) := by
  constructor
  · exact ok.cover.insert _ _
  · intro j h
    rcases Memo.mem_insert.mp h with eq | hj
    · exact (eq_of_beq eq) ▸ hi
    · exact ok.keys j hj
  · intro j h
    rw [Memo.getElem?_insert] at h
    split at h
    · cases h
    · rename_i ne
      exact (ok.pending j h).resolve_left (fun eq => ne (beq_iff_eq.mpr eq))
  · intro j t n h
    rw [Memo.getElem?_insert] at h
    split at h
    · rename_i eq
      cases h
      cases eq_of_beq eq
      exact ⟨g,rfl⟩
    · exact ok.complete j t n h

private theorem satAdd (c x y : Nat) :
    min c (min c x + min c y) = min c (x+y) := by omega

private theorem satSucc (c x : Nat) :
    min c (min c x + 1) = min c (x+1) := by omega

private theorem children_complete {get : Reader}
    (child : ∀ j, j < i → ∀ u, GraphAt a j u → ∀ m, Good a limit cap active m →
      ∃ m', get j m = some (m', u, min cap (nodeCount24 u)) ∧ Good a limit cap active m')
    {refs : List (Nat × Nat)} {ts : List (Nat × UnfoldedNode24)}
    (kids : GraphKids a i refs ts) (ok : Good a limit cap active m) :
    ∃ m', children cap get i refs m = some (m', ts, min cap (kidsCount24 ts)) ∧ Good a limit cap active m' := by
  induction refs generalizing ts m with
  | nil => cases kids; exact ⟨m,by simp [children,kidsCount24],ok⟩
  | cons p refs ih =>
    cases kids with
    | cons lt g rest =>
      obtain ⟨m₁,h₁,v₁⟩ := child _ lt _ g m ok
      obtain ⟨m₂,h₂,v₂⟩ := ih rest v₁
      exact ⟨m₂,by simp [children,lt,h₁,h₂,kidsCount24,satAdd],v₂⟩

private theorem visit_complete (g : GraphAt a i t) (hi : i < limit)
    (d : Nat) (hd : i < d) (ok : Good a limit cap active m)
    (clear : ∀ j, active j → i < j) :
    ∃ m', visit a limit cap d i m = some (m',t,min cap (nodeCount24 t)) ∧ Good a limit cap active m' := by
  induction d generalizing i t m active with
  | zero => cases hd
  | succ d ih =>
    rw [visit]
    cases h : m[i]? with
    | some x =>
      cases x with
      | none => exact False.elim (Nat.lt_irrefl _ (clear i (ok.pending _ h)))
      | some x =>
        obtain ⟨u,n⟩ := x
        obtain ⟨gu,rfl⟩ := ok.complete _ _ _ h
        have eq := unique g gu
        subst u
        exact ⟨m,rfl,ok⟩
    | none =>
      have room := ok.room hi h
      cases g with
      | bvar hit =>
        have lift : Good a limit cap (fun j => i = j ∨ active j) m :=
          ⟨ok.cover,ok.keys,fun j hp => .inr (ok.pending j hp),ok.complete⟩
        exact ⟨_,by simp [room,hit,nodeCount24],lift.finish hi (.bvar hit)⟩
      | opNode hit kids =>
        have sub := children_complete (get := visit a limit cap d) (fun j lt u gj m' ok' =>
          ih gj (Nat.lt_trans lt hi) (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ hd)) ok'
            (by
              intro k hk
              rcases hk with rfl | hk
              · exact lt
              · exact Nat.lt_trans lt (clear k hk))) kids (ok.reserve hi)
        obtain ⟨m',e,v⟩ := sub
        exact ⟨_,by simp [room,hit,e,nodeCount24,satSucc],v.finish hi (.opNode hit kids)⟩

theorem visit_full (cap : Nat) {d : Nat} (g : GraphAt a i t) (hd : i < d) :
    ∃ m, visit a (i+1) cap d i ∅ = some (m,t,min cap (nodeCount24 t)) := by
  have empty : Good a (i+1) cap (fun _ => False) ∅ := by
    constructor <;> simp
  obtain ⟨m,h,_⟩ := visit_complete g (Nat.lt_succ_self _) d hd empty
    (fun _ p => False.elim p)
  exact ⟨m,h⟩

theorem decode_complete (cap : Nat) (g : GraphAt a i t) (hi : i < limit) :
    decode a i limit cap = some (t,min cap (nodeCount24 t)) := by
  have empty : Good a limit cap (fun _ => False) ∅ := by
    constructor <;> simp
  obtain ⟨m,h,_⟩ := visit_complete g hi _ (Nat.lt_succ_self _) empty
    (fun _ p => False.elim p)
  rw [decode,h]
  rfl

/-- A successful subread never frees an occupied handle, including the
reservations of ancestors. Only a vacant lookup may consult the arena. -/
def Keeps (m m' : Memo) : Prop := ∀ j ∈ m, j ∈ m'

private structure Safe (a : HomoiconicArena) (limit : Nat) (m : Memo) : Prop where
  capacity : m.size ≤ limit
  correct : ∀ j x, m[j]? = some (some x) → GraphAt a j x.1

private theorem Safe.insert (ok : Safe a limit m) {x : Option Entry}
    (room : m.size < limit ∨ i ∈ m) (hit : ∀ y, x = some y → GraphAt a i y.1) :
    Safe a limit (m.insert i x) := by
  constructor
  · rw [Memo.size_insert]
    split
    · exact ok.capacity
    · rename_i miss
      exact room.resolve_right miss
  · intro j z h
    rw [Memo.getElem?_insert] at h
    split at h
    · rename_i eq
      cases eq_of_beq eq
      exact hit _ (Option.some.inj h)
    · exact ok.correct _ _ h

private theorem children_sound {get : Reader}
    (child : ∀ j m m' x, Safe a limit m → get j m = some (m', x) →
      Safe a limit m' ∧ Keeps m m' ∧ GraphAt a j x.1)
    {refs : List (Nat × Nat)} {ts : List (Nat × UnfoldedNode24)}
    {m' : Memo} {n : Nat} (ok : Safe a limit m)
    (hit : children cap get i refs m = some (m',ts,n)) :
    Safe a limit m' ∧ Keeps m m' ∧ GraphKids a i refs ts := by
  induction refs generalizing ts m n with
  | nil =>
    simp [children] at hit
    obtain ⟨rfl,rfl,rfl⟩ := hit
    exact ⟨ok,fun _ h => h,.nil⟩
  | cons p ps ih =>
    obtain ⟨k,j⟩ := p
    rw [children] at hit
    split at hit
    · rename_i lt
      cases first : get j m with
      | none => simp [first] at hit
      | some r =>
        obtain ⟨m₁,t,c⟩ := r
        obtain ⟨ok₁,keep₁,g⟩ := child _ _ _ _ ok first
        cases tail : children cap get i ps m₁ with
        | none => simp [first,tail] at hit
        | some s =>
          obtain ⟨m₂,us,c₂⟩ := s
          simp [first,tail] at hit
          obtain ⟨rfl,rfl,rfl⟩ := hit
          obtain ⟨ok₂,keep₂,gs⟩ := ih ok₁ tail
          exact ⟨ok₂,fun k h => keep₂ k (keep₁ k h),.cons lt g gs⟩
    · cases hit

private theorem visit_sound {m' : Memo} {x : Entry} {d : Nat}
    (ok : Safe a limit m) (hit : visit a limit cap d i m = some (m',x)) :
    Safe a limit m' ∧ Keeps m m' ∧ GraphAt a i x.1 ∧ m'[i]? = some (some x) := by
  induction d generalizing i m m' x with
  | zero => cases hit
  | succ d ih =>
    rw [visit] at hit
    cases key : m[i]? with
    | some old =>
      rw [key] at hit
      cases old with
      | none => cases hit
      | some val =>
        cases hit
        exact ⟨ok,fun _ h => h, ok.correct _ _ key,key⟩
    | none =>
      simp only [key] at hit
      split at hit
      · rename_i room
        cases slot : a.nodes[i]? with
        | none => simp [slot] at hit
        | some node =>
          cases node with
          | bvar j b =>
            rw [slot] at hit
            cases hit
            exact ⟨ok.insert (.inl room) (fun y eq => by cases eq; exact .bvar slot),
              fun _ h => Memo.mem_insert.mpr (.inr h),.bvar slot,
              Memo.getElem?_insert_self⟩
          | opNode op refs w b =>
            cases kids : children cap (visit a limit cap d) i refs (m.insert i none) with
            | none => simp [slot,kids] at hit
            | some r =>
              obtain ⟨m₂,ts,n⟩ := r
              simp [slot,kids] at hit
              obtain ⟨rfl,rfl⟩ := hit
              have sub := children_sound (fun _ _ _ _ v h =>
                let p := ih v h
                ⟨p.1,p.2.1,p.2.2.1⟩)
                (ok.insert (.inl room) (fun _ eq => by cases eq)) kids
              obtain ⟨done,keep,g⟩ := sub
              have reserved := keep i (Memo.mem_insert.mpr (.inl (by simp)))
              exact ⟨done.insert (.inr reserved)
                  (fun _ eq => by cases eq; exact .opNode slot g),
                fun j h => Memo.mem_insert.mpr
                  (.inr (keep j (Memo.mem_insert.mpr (.inr h)))),
                .opNode slot g,Memo.getElem?_insert_self⟩
      · cases hit

/-- A successful read occupies at most the requested number of handles
and leaves its result cached. Any subsequent visit to that handle is a hit. -/
theorem visit_cached {d : Nat} {x : Entry} (hit : visit a limit cap d i ∅ = some (m,x)) :
    m.size ≤ limit ∧ GraphAt a i x.1 ∧ ∀ fuel, visit a limit cap (fuel+1) i m = some (m,x) := by
  have empty : Safe a limit ∅ := ⟨Nat.zero_le _,by simp⟩
  obtain ⟨ok,_,g,key⟩ := visit_sound empty hit
  exact ⟨ok.capacity,g,fun _ => by rw [visit,key]⟩

/-- Both cache invariants hold after reading a graph with a shared leaf. -/
private theorem fill_memo_witness :
    ∃ (b : HomoiconicArena) (i : Nat) (m : Memo) (x : Entry),
      b.Valid ∧ visit b (i+1) 5 (i+1) i ∅ = some (m,x) ∧
      Good b (i+1) 5 (fun _ => False) m ∧ Safe b (i+1) m ∧ Keeps ∅ m ∧ m.Cover := by
  obtain ⟨b,i,_,v,g,_⟩ := shared_fill_graph
  have init : Good b (i+1) 5 (fun _ => False) ∅ := by constructor <;> simp
  obtain ⟨m,h,ok⟩ := visit_complete g (Nat.lt_succ_self _) _ (Nat.lt_succ_self _) init
    (fun _ p => False.elim p)
  have safe : Safe b (i+1) ∅ := ⟨Nat.zero_le _,by simp⟩
  obtain ⟨done,keep,_⟩ := visit_sound safe h
  exact ⟨b,i,m,_,v,h,ok,done,keep,ok.cover⟩

end Dag

/-- Decode a structural DAG. The budget measures reachable handles. The
result preserves sharing, binder counts, annotation weights and hidden bits.
Global validity and typed admission are checked separately. -/
@[expose] def readDagBounded (a : HomoiconicArena) (i limit : Nat) : Option UnfoldedNode24 :=
  (Dag.decode a i limit 0).map Prod.fst

@[expose] def fitsDagBudget (a : HomoiconicArena) (i limit : Nat) : Bool :=
  (readDagBounded a i limit).isSome

/-- Sound even for sparse budgets and without assuming global validity. -/
theorem readDagBounded_sound {a : HomoiconicArena} {i limit : Nat} {t : UnfoldedNode24}
    (hit : readDagBounded a i limit = some t) : GraphAt a i t := by
  obtain ⟨x,dx,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨⟨m,y⟩,hy,rfl⟩ := Option.map_eq_some_iff.mp dx
  exact (Dag.visit_cached hy).2.1

theorem readDagBounded_full {a : HomoiconicArena} {i : Nat} (v : a.Valid)
    (hi : i < a.nodes.size) :
    readDagBounded a i (i+1) = a.unfoldNode24 a.nodes.size i := by
  obtain ⟨t,h⟩ := unfoldNode24_present a v _ _ hi hi
  rw [readDagBounded, Dag.decode_complete 0 ((graphAt_iff v hi t).mpr h) (Nat.lt_succ_self _),h]
  rfl

end Aurora.Core.ArenaDecoder
end
