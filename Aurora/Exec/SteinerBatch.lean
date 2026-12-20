module

public import Aurora.Exec.FlatHeap256

/-!
# Cached Steiner openings for interleaved codewords

A prover caches the digest at every fork. A batch traverses just the union of
the requested paths. It emits one hash per maximal untouched subtree, ordered
depth first from the left. The query list stays in transcript order, so the
same index can be sampled more than once. All supplied hashes for such an
index must agree. This variant of `SteinerMultiproof256` uses `check` to read
the frontier in DFS order. The flat heap codec uses a bottom-up order.
-/

set_option autoImplicit false

public section

namespace Aurora.Exec.SteinerBatch

open Aurora.Prelude Aurora.Exec.KeccakDuplexMerkle

inductive Tree where
  | tip (digest : Hash256)
  | fork (height : Nat) (digest : Hash256) (left right : Tree)
  deriving Inhabited

@[inline, expose] def Tree.root : Tree → Hash256
  | .tip digest | .fork _ digest _ _ => digest

@[inline, expose] def Tree.height : Tree → Nat
  | .tip _ => 0
  | .fork h _ _ _ => h

@[expose] def buildFrom (leaf : Nat → Hash256) : Nat → Nat → Tree
  | 0, off => .tip (leaf off)
  | h+1, off =>
    let a := buildFrom leaf h off
    let b := buildFrom leaf h (off + 2^h)
    .fork (h+1) (keccakCompress256 a.root b.root) a b

@[expose] def build (height : Nat) (leaf : Nat → Hash256) : Tree :=
  buildFrom leaf height 0

@[expose] def emit : Tree → Nat → List Nat → List Hash256 → List Hash256
  | t, _, [], tail => t.root :: tail
  | .tip _, _, _::_, tail => tail
  | .fork h _ a b, off, i::is, tail =>
    let mid := off + 2^(h-1)
    emit a off ((i::is).filter (· < mid))
      (emit b mid ((i::is).filter (mid ≤ ·)) tail)

/-- Deduplicate both repeated queries and shared path prefixes. -/
@[expose] def pack (t : Tree) (indices : List Nat) : SteinerMultiproof256 :=
  ⟨t.height, indices.toArray, (emit t 0 indices []).toArray⟩

/-- Parse one subtree, returning its root and the unconsumed frontier. -/
@[expose] def consume : Nat → Nat → List (Nat × Hash256) → List Hash256 →
    Option (Hash256 × List Hash256)
  | _, _, [], [] => none
  | _, _, [], x::xs => some (x,xs)
  | 0, off, p::ps, aux =>
    if p.1 == off && ps.all (· == p) then some (p.2,aux) else none
  | h+1, off, p::ps, aux => do
    let mid := off + 2^h
    let (a,rest) ← consume h off ((p::ps).filter (·.1 < mid)) aux
    let (b,tail) ← consume h mid ((p::ps).filter (mid ≤ ·.1)) rest
    return (keccakCompress256 a b, tail)

/-- Check the entire frontier. With no queries the only canonical opening
is the root itself. A sampling protocol should require a positive budget. -/
@[expose] def check (height : Nat) (root : Hash256) (indices : List Nat)
    (leaves : List Hash256) (mp : SteinerMultiproof256) : Bool :=
  mp.height == height && mp.indices == indices.toArray &&
    indices.length == leaves.length && mp.auxHashes.size ≤ 1 + height * indices.length &&
    consume height 0 (indices.zip leaves) mp.auxHashes.toList == some (root, [])

private theorem split_count (is : List Nat) (mid : Nat) :
    (is.filter (· < mid)).length + (is.filter (mid ≤ ·)).length = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    by_cases hi : i < mid
    · simp only [List.filter_cons, hi, Nat.not_le_of_lt hi, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · simp only [List.filter_cons, hi, Nat.le_of_not_lt hi, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega

private theorem emit_size (height off : Nat) (leaf : Nat → Hash256) (is : List Nat)
    (tail : List Hash256) :
    (emit (buildFrom leaf height off) off is tail).length ≤ tail.length + 1 + height * is.length := by
  induction height generalizing off is tail with
  | zero =>
    cases is <;> simp only [buildFrom, emit, List.length_cons, Nat.zero_mul, Nat.add_zero] <;> omega
  | succ h ih =>
    cases is with
    | nil => simp only [emit, List.length_cons, List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.le_refl]
    | cons i is =>
      let mid := off + 2^h
      let l := (i::is).filter (· < mid)
      let r := (i::is).filter (mid ≤ ·)
      have sum : h * l.length + h * r.length = h * (i::is).length := by
        rw [← Nat.mul_add, split_count]
      rw [buildFrom, emit, Nat.add_sub_cancel, Nat.succ_mul]
      refine Nat.le_trans (ih off l (emit (buildFrom leaf h mid) mid r tail)) ?_
      have hr := ih mid r tail
      have hpos : 0 < (i::is).length := Nat.zero_lt_succ _
      omega

/-- Each queried path has at most one untouched sibling per level. The
single extra hash accommodates the special case of an empty query list. -/
theorem pack_size (height : Nat) (leaf : Nat → Hash256) (indices : List Nat) :
    (pack (build height leaf) indices).auxHashes.size ≤ 1 + height * indices.length := by
  simpa only [pack, build, List.size_toArray, List.length_nil, Nat.zero_add]
    using emit_size height 0 leaf indices []

private theorem build_height (height off : Nat) (leaf : Nat → Hash256) :
    (buildFrom leaf height off).height = height := by
  cases height <;> rfl

private theorem zip_map (is : List Nat) (f : Nat → Hash256) :
    is.zip (is.map f) = is.map (fun i => (i, f i)) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [List.map_cons, List.zip_cons_cons, ih]

private theorem filter_tag (is : List Nat) (f : Nat → Hash256) (p : Nat → Bool) :
    (is.map fun i => (i, f i)).filter (fun x => p x.1) =
      (is.filter p).map fun i => (i, f i) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, List.filter_cons, ih]
    cases p i <;> rfl

private theorem consume_emit (h off : Nat) (leaf : Nat → Hash256) (is : List Nat)
    (fit : ∀ i ∈ is, off ≤ i ∧ i < off + 2^h) (tail : List Hash256) :
    consume h off (is.map fun i => (i, leaf i)) (emit (buildFrom leaf h off) off is tail) =
      some ((buildFrom leaf h off).root, tail) := by
  induction h generalizing off is tail with
  | zero =>
    cases is with
    | nil => rfl
    | cons i is =>
      have hEq : ∀ j ∈ i::is, j = off := by
        intro j hj
        have := fit j hj
        rw [Nat.pow_zero] at this
        omega
      obtain rfl := hEq i (List.mem_cons_self ..)
      have hSame : (is.map fun j => (j, leaf j)).all (· == (i, leaf i)) = true := by
        rw [List.all_eq_true]
        intro p hp
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
        rw [hEq j (List.mem_cons_of_mem _ hj), beq_self_eq_true]
      simp only [List.map_cons, buildFrom, emit, consume, beq_self_eq_true,
        hSame, Bool.and_self, ↓reduceIte, Tree.root]
  | succ h ih =>
    cases is with
    | nil => rfl
    | cons i is =>
      let mid := off + 2^h
      have hl : ∀ j ∈ (i::is).filter (· < mid), off ≤ j ∧ j < off + 2^h := by
        intro j hj
        have ⟨hm,hu⟩ := List.mem_filter.mp hj
        exact ⟨(fit j hm).1, of_decide_eq_true hu⟩
      have hr : ∀ j ∈ (i::is).filter (mid ≤ ·), mid ≤ j ∧ j < mid + 2^h := by
        intro j hj
        have ⟨hm,hb⟩ := List.mem_filter.mp hj
        have hu := (fit j hm).2
        rw [Nat.pow_succ] at hu
        exact ⟨of_decide_eq_true hb, by unfold mid; omega⟩
      simp only [List.map_cons, consume, buildFrom, emit, Nat.add_sub_cancel, Tree.root]
      have hm : (i,leaf i) :: is.map (fun j => (j,leaf j)) =
          (i::is).map fun j => (j,leaf j) := rfl
      rw [hm, filter_tag _ leaf (· < mid), filter_tag _ leaf (mid ≤ ·), ih _ _ hl]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [ih _ _ hr]
      rfl

theorem check_pack (height : Nat) (leaf : Nat → Hash256) (indices : List Nat)
    (hi : ∀ i ∈ indices, i < 2^height) :
    check height (build height leaf).root indices (indices.map leaf)
      (pack (build height leaf) indices) = true := by
  have fit : ∀ i ∈ indices, 0 ≤ i ∧ i < 0 + 2^height := by
    intro i hi'
    exact ⟨Nat.zero_le _, Nat.zero_add _ ▸ hi i hi'⟩
  rw [check, decide_eq_true (pack_size height leaf indices)]
  simp only [build, pack, build_height, List.length_map, List.toList_toArray,
    zip_map, consume_emit _ _ _ _ fit, beq_self_eq_true, Bool.and_self]

/-- Sibling directions, read from leaf to root. -/
@[expose] def directions (i : Nat) : Nat → Nat → List Bool
  | 0, _ => []
  | h+1, off =>
    let mid := off + 2^h
    if i < mid then directions i h off ++ [true] else directions i h mid ++ [false]

private theorem fold_append (a : Hash256) (p q : List MerkleStep256) :
    computeMerkleRoot256 keccakCompress256 a (p ++ q) =
      computeMerkleRoot256 keccakCompress256 (computeMerkleRoot256 keccakCompress256 a p) q := by
  induction p generalizing a with
  | nil => rfl
  | cons s p ih =>
    simp only [List.cons_append, computeMerkleRoot256, computeMerkleRoot]
    exact ih _

private theorem consume_path (h off : Nat) (qs : List (Nat × Hash256))
    (aux tail : List Hash256) (root : Hash256)
    (ok : consume h off qs aux = some (root,tail))
    (i : Nat) (x : Hash256) (mem : (i, x) ∈ qs) :
    off ≤ i ∧ i < off + 2^h ∧ ∃ path : List MerkleStep256,
      path.map MerkleStep256.isRight = directions i h off ∧
      computeMerkleRoot256 keccakCompress256 x path = root := by
  induction h generalizing off qs aux tail root with
  | zero =>
    cases qs with
    | nil => cases mem
    | cons p ps =>
      rw [consume] at ok
      split at ok
      · rename_i hTest
        have ⟨hpos,hsame⟩ := Bool.and_eq_true_iff.mp hTest
        have eq : (i, x) = p := by
          rcases List.mem_cons.mp mem with heq | hmem
          · exact heq
          · exact beq_iff_eq.mp (List.all_eq_true.mp hsame _ hmem)
        subst p
        have hi : i = off := beq_iff_eq.mp hpos
        have hx : x = root := congrArg Prod.fst (Option.some.inj ok)
        exact ⟨Nat.le_of_eq hi.symm, by rw [hi]; exact Nat.lt_succ_self _, [], rfl, hx⟩
      · cases ok
  | succ h ih =>
    cases qs with
    | nil => cases mem
    | cons p ps =>
      let mid := off + 2^h
      simp only [consume, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at ok
      obtain ⟨⟨a, rest⟩, ha, ⟨b, final⟩, hb, hroot⟩ := ok
      have hresult : keccakCompress256 a b = root := congrArg Prod.fst hroot
      rw [Nat.pow_succ, directions, ← hresult]
      by_cases hc : i < mid
      · have hm : (i,x) ∈ (p::ps).filter (·.1 < mid) :=
          List.mem_filter.mpr ⟨mem, decide_eq_true hc⟩
        obtain ⟨hl,hu,path,hd,hx⟩ := ih _ _ _ _ _ ha hm
        refine ⟨hl, by omega, path ++ [⟨b,true⟩], ?_, ?_⟩
        · unfold mid at hc
          simp only [List.map_append, hd, List.map_cons, List.map_nil, hc, ↓reduceIte]
        · rw [fold_append, hx]; rfl
      · have hm : (i,x) ∈ (p::ps).filter (mid ≤ ·.1) :=
          List.mem_filter.mpr ⟨mem, decide_eq_true (Nat.le_of_not_lt hc)⟩
        obtain ⟨hl,hu,path,hd,hx⟩ := ih _ _ _ _ _ hb hm
        refine ⟨by omega, by omega, path ++ [⟨a,false⟩], ?_, ?_⟩
        · unfold mid at hc
          simp only [List.map_append, hd, List.map_cons, List.map_nil, hc, ↓reduceIte]
        · rw [fold_append, hx]; rfl

/-- Every accepted query has an ordinary authentication path at the requested
position, even when queries are unsorted or contain repeats. -/
theorem check_authenticates (height : Nat) (root : Hash256) (indices : List Nat)
    (leaves : List Hash256) (mp : SteinerMultiproof256)
    (ok : check height root indices leaves mp = true)
    (i : Nat) (x : Hash256) (mem : (i,x) ∈ indices.zip leaves) :
    i < 2^height ∧ ∃ path : List MerkleStep256,
      path.map MerkleStep256.isRight = directions i height 0 ∧
      verifyMerklePath256 keccakCompress256 x root path = true := by
  unfold check at ok
  have run := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨_,bound,path,hd,hx⟩ := consume_path _ _ _ _ _ _ run _ _ mem
  rw [Nat.zero_add] at bound
  exact ⟨bound, path, hd, beq_iff_eq.mpr hx⟩

end Aurora.Exec.SteinerBatch
