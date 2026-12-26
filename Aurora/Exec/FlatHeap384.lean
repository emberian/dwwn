module

public import Aurora.Exec.KeccakDuplexMerkle.Merkle384

/-!
# Cached 384-bit Merkle tree

Index zero is unused. The leaves occupy the upper half of a single array.
Descending through the internal indices writes each parent once, after
both children are final. An opening then reads just one sibling per level.
-/

set_option autoImplicit false

public section

namespace Aurora.Exec

open Aurora.Prelude Aurora.Exec.KeccakDuplexMerkle

structure FlatMerkleTree384 where
  height : Nat
  nodes : Array Digest384

namespace FlatMerkleTree384

@[inline, expose] def node (t : FlatMerkleTree384) (p : Nat) : Digest384 :=
  t.nodes.getD p default

@[inline, expose] def root (t : FlatMerkleTree384) : Digest384 := t.node 1

/-- Local parent equation at every internal heap position. -/
@[expose] def Valid (t : FlatMerkleTree384) (H : Digest384 → Digest384 → Digest384) : Prop :=
  ∀ p : Nat, 0 < p → p < 2^t.height →
    t.node p = H (t.node (2*p)) (t.node (2*p+1))

/-- Exactly one compression per successor, with ownership of the array
passed to the next iteration after each write. -/
@[expose] def fill : Nat → Array Digest384 → Array Digest384
  | 0, a => a
  | k+1, a =>
    let p := k+1
    let v := keccakCompress384 (a.getD (2*p) default) (a.getD (2*p+1) default)
    fill k (a.setIfInBounds p v)

@[inline, expose] def step (t : FlatMerkleTree384) (p : Nat) : MerkleStep384 :=
  if p % 2 = 0 then MerkleStep384.mk (t.node (p+1)) true
  else MerkleStep384.mk (t.node (p-1)) false

@[expose] def pathAux (t : FlatMerkleTree384) :
    Nat → Nat → List MerkleStep384 → List MerkleStep384
  | 0, _, acc => acc.reverse
  | h+1, p, acc => t.pathAux h (p/2) (t.step p :: acc)

@[expose] def path (t : FlatMerkleTree384) (h p : Nat) : List MerkleStep384 :=
  t.pathAux h p []

private theorem path_succ (t : FlatMerkleTree384) (h p : Nat) :
    t.path (h+1) p = t.step p :: t.path h (p/2) := by
  have aux (k i : Nat) (acc : List MerkleStep384) :
      t.pathAux k i acc = acc.reverse ++ t.pathAux k i [] := by
    induction k generalizing i acc with
    | zero => simp only [pathAux, List.reverse_nil, List.append_nil]
    | succ k ih =>
      rw [pathAux, pathAux, ih _ (_ :: acc), ih _ [_]]
      simp only [List.reverse_cons, List.reverse_nil, List.append_assoc, List.nil_append]
  rw [path, pathAux, aux]
  rfl

end FlatMerkleTree384

/-- Build a complete tree on a power-of-two leaf array. For an unchecked
input length, use `buildFlatMerkle384?` to reject incomplete levels. -/
@[expose] def buildFlatMerkle384 (leaves : Array Digest384) : FlatMerkleTree384 :=
  let n := leaves.size
  ⟨Nat.log2 n, FlatMerkleTree384.fill (n-1) (Array.replicate n default ++ leaves)⟩

/-- Allocate the whole heap once. The upper half is populated directly from
the source, so a computed leaf need never live in a separate leaf array. -/
@[specialize, expose] def buildFlatMerkle384From (n : Nat) (leaf : Fin n → Digest384) :
    FlatMerkleTree384 :=
  let heap := Array.ofFn fun i : Fin (n+n) =>
    if _h : i.val < n then default else leaf ⟨i.val-n, by omega⟩
  ⟨Nat.log2 n, FlatMerkleTree384.fill (n-1) heap⟩

theorem buildFlatMerkle384_ofFn (n : Nat) (leaf : Fin n → Digest384) :
    buildFlatMerkle384 (Array.ofFn leaf) = buildFlatMerkle384From n leaf := by
  unfold buildFlatMerkle384 buildFlatMerkle384From
  simp only [Array.size_ofFn]
  apply congrArg (fun heap => FlatMerkleTree384.mk (Nat.log2 n)
    (FlatMerkleTree384.fill (n-1) heap))
  apply Array.ext (by rw [Array.size_append, Array.size_replicate, Array.size_ofFn, Array.size_ofFn])
  intro i hi _
  rw [Array.getElem_ofFn]
  by_cases h : i < n
  · rw [Array.getElem_append_left (by rw [Array.size_replicate]; exact h),
      Array.getElem_replicate, dite_eq_left h]
  · rw [Array.getElem_append_right (by rw [Array.size_replicate]; omega),
      Array.getElem_ofFn, dite_eq_right h]
    congr 1
    exact Fin.ext (by simp)

@[expose] def buildFlatMerkle384Owned (leaves : Array Digest384) : FlatMerkleTree384 :=
  buildFlatMerkle384From leaves.size fun i => leaves[i.val]

@[csimp] theorem buildFlatMerkle384_eq_owned : buildFlatMerkle384 = buildFlatMerkle384Owned := by
  funext leaves
  rw [buildFlatMerkle384Owned, ← buildFlatMerkle384_ofFn, Array.ofFn_getElem]

@[expose] def buildFlatMerkle384? (leaves : Array Digest384) : Option FlatMerkleTree384 :=
  if leaves.size = 2^leaves.size.log2 then some (buildFlatMerkle384 leaves) else none

/-- Extract the authentication path in leaf-to-root order. -/
@[expose] def extractFlatPath384 (t : FlatMerkleTree384) (i : Nat) : List MerkleStep384 :=
  t.path t.height (2^t.height + i)

theorem extractFlatPath384_length (t : FlatMerkleTree384) (i : Nat) :
    (extractFlatPath384 t i).length = t.height := by
  -- Express both traversals with a length invariant, keeping this witness
  -- independent of propositional extensionality.
  have rev (xs ys : List MerkleStep384) :
      (List.reverseAux xs ys).length = xs.length + ys.length := by
    induction xs generalizing ys with
    | nil => exact (Nat.zero_add _).symm
    | cons x xs ih =>
      rw [List.reverseAux_cons, ih, List.length_cons, List.length_cons, Nat.succ_add]
      rfl
  have aux (h p : Nat) (acc : List MerkleStep384) :
      (t.pathAux h p acc).length = h + acc.length := by
    induction h generalizing p acc with
    | zero => exact (rev acc []).trans (Nat.zero_add _).symm
    | succ h ih =>
      rw [FlatMerkleTree384.pathAux, ih, List.length_cons, Nat.succ_add]
      rfl
  exact aux t.height (2^t.height + i) []

theorem buildFlatMerkle384_height (leaves : Array Digest384) (h : Nat) (sz : leaves.size = 2^h) :
    (buildFlatMerkle384 leaves).height = h := by
  simp only [buildFlatMerkle384, sz, Nat.log2_two_pow]

open FlatMerkleTree384

private theorem fill_above (k : Nat) (a : Array Digest384) (j : Nat) (hj : k < j) :
    (fill k a).getD j default = a.getD j default := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [fill, ih _ (by omega)]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne (Nat.ne_of_lt hj)]

/-- Each input pair in construction order, read directly from the final heap. -/
@[expose] def FlatMerkleTree384.calls (t : FlatMerkleTree384) : List (Digest384 × Digest384) :=
  (List.range' 1 (2^t.height - 1)).reverse.map fun p => (t.node (2*p), t.node (2*p+1))

/-- Instrumented specification of `fill`. Each recorded pair is read from
the array just before the corresponding write. No log is built by `fill`. -/
@[expose] def FlatMerkleTree384.fillTraceAux :
    Nat → Array Digest384 → List (Digest384 × Digest384) → List (Digest384 × Digest384)
  | 0, _, acc => acc.reverse
  | k+1, a, acc =>
    let p := k+1
    let x := a.getD (2*p) default
    let y := a.getD (2*p+1) default
    fillTraceAux k (a.setIfInBounds p (keccakCompress384 x y)) ((x,y) :: acc)

@[expose] def FlatMerkleTree384.fillTrace (k : Nat) (a : Array Digest384) :
    List (Digest384 × Digest384) := fillTraceAux k a []

private theorem fill_trace (k : Nat) (a : Array Digest384) (acc : List (Digest384 × Digest384)) :
    acc.reverse ++ (List.range' 1 k).reverse.map (fun p =>
      ((fill k a).getD (2*p) default, (fill k a).getD (2*p+1) default)) = fillTraceAux k a acc := by
  induction k generalizing a acc with
  | zero => exact List.append_nil _
  | succ k ih =>
    rw [List.range'_1_concat, Nat.add_comm 1 k, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_cons, fill_above _ _ (2*(k+1)) (by omega),
        fill_above _ _ (2*(k+1)+1) (by omega), fill, fillTraceAux, ← ih,
        List.reverse_cons, List.append_assoc, List.singleton_append]

theorem buildFlatMerkle384_calls (leaves : Array Digest384) (h : Nat) (sz : leaves.size = 2^h) :
    (buildFlatMerkle384 leaves).calls =
      fillTrace (leaves.size - 1) (Array.replicate leaves.size default ++ leaves) := by
  rw [FlatMerkleTree384.calls, buildFlatMerkle384_height leaves h sz, ← sz]
  exact fill_trace _ _ []

theorem buildFlatMerkle384_calls_length (leaves : Array Digest384) (h : Nat)
    (sz : leaves.size = 2^h) :
    (buildFlatMerkle384 leaves).calls.length = leaves.size - 1 := by
  rw [FlatMerkleTree384.calls, buildFlatMerkle384_height leaves h sz, ← sz,
      List.length_map, List.length_reverse, List.length_range']

private theorem fill_parent (k : Nat) (a : Array Digest384) (hk : k < a.size)
    (p : Nat) (hp : 0 < p) (hle : p ≤ k) :
    (fill k a).getD p default = keccakCompress384
      ((fill k a).getD (2*p) default) ((fill k a).getD (2*p+1) default) := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    rw [fill]
    by_cases h : p = k+1
    · subst p
      rw [fill_above k _ (k+1) (by omega),
          fill_above k _ (2*(k+1)) (by omega), fill_above k _ (2*(k+1)+1) (by omega)]
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_self_of_lt hk,
        Option.getD_some, Array.getElem?_setIfInBounds_ne (show k+1 ≠ 2*(k+1) by omega),
        Array.getElem?_setIfInBounds_ne (show k+1 ≠ 2*(k+1)+1 by omega)]
    · exact ih _ (by rw [Array.size_setIfInBounds]; omega) (by omega)

theorem buildFlatMerkle384_size (leaves : Array Digest384) :
    (buildFlatMerkle384 leaves).nodes.size = 2 * leaves.size := by
  have aux (k : Nat) (a : Array Digest384) : (fill k a).size = a.size := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih => rw [fill, ih, Array.size_setIfInBounds]
  simp only [buildFlatMerkle384, aux, Array.size_append, Array.size_replicate, Nat.two_mul]

theorem buildFlatMerkle384_valid (leaves : Array Digest384) (h : Nat) (sz : leaves.size = 2^h) :
    (buildFlatMerkle384 leaves).Valid keccakCompress384 := by
  intro p hp hlt
  rw [buildFlatMerkle384_height leaves h sz, ← sz] at hlt
  unfold FlatMerkleTree384.node buildFlatMerkle384
  apply fill_parent _ _ _ _ hp (by omega)
  rw [Array.size_append, Array.size_replicate]
  omega

/-- A closed tree with a genuine internal compression and two distinct leaves. -/
theorem buildFlatMerkle384_valid_witness :
    (buildFlatMerkle384 #[⟨1,2,3,4,5,6⟩, ⟨6,5,4,3,2,1⟩]).Valid keccakCompress384 :=
  buildFlatMerkle384_valid _ 1 rfl

theorem buildFlatMerkle384_leaf (leaves : Array Digest384) (h i : Nat)
    (sz : leaves.size = 2^h) (hi : i < leaves.size) :
    (buildFlatMerkle384 leaves).node (2^h+i) = leaves[i] := by
  rw [← sz]
  unfold FlatMerkleTree384.node buildFlatMerkle384
  rw [fill_above _ _ _ (by omega), Array.getD_eq_getD_getElem?,
      Array.getElem?_append_right (by rw [Array.size_replicate]; omega),
      Array.size_replicate, Nat.add_sub_cancel_left, getElem?_pos leaves i hi]
  rfl

/-- Pass an agreement on a full level up to its parent level. -/
private theorem parent_agrees (t : FlatMerkleTree384) (valid : t.Valid keccakCompress384)
    (k : Nat) (hk : k+1 ≤ t.height) (level : Nat → Digest384)
    (agree : ∀ i < 2^(k+1), t.node (2^(k+1) + i) = level i) :
    ∀ j < 2^k, t.node (2^k + j) = parent384 level j := by
  intro j hj
  have hle : 2^(k+1) ≤ 2^t.height := Nat.pow_le_pow_right (by decide) hk
  rw [Nat.pow_succ] at hle agree
  rw [valid _ (by omega) (by omega), parent384,
      show 2*(2^k+j) = 2^k*2 + 2*j by omega, Nat.add_assoc (2^k*2) (2*j) 1,
      agree _ (by omega), agree _ (by omega)]

private theorem flat_agrees (t : FlatMerkleTree384) (valid : t.Valid keccakCompress384)
    (k : Nat) (hk : k ≤ t.height) (level : Nat → Digest384)
    (agree : ∀ i < 2^k, t.node (2^k + i) = level i) :
    t.root = root384 k level ∧
    ∀ i < 2^k, t.path k (2^k + i) = path384 k level i := by
  induction k generalizing level with
  | zero => exact ⟨agree 0 (by decide), fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨er, ep⟩ := ih (by omega) (parent384 level) (parent_agrees t valid k hk level agree)
    refine ⟨er, ?_⟩
    intro i hi
    rw [Nat.pow_succ] at hi
    rw [FlatMerkleTree384.path_succ, FlatMerkleTree384.step, path384,
        show (2^(k+1) + i)/2 = 2^k + i/2 by rw [Nat.pow_succ]; omega,
        ep _ (by omega),
        show (2^(k+1) + i)%2 = i%2 by rw [Nat.pow_succ]; omega]
    by_cases even : i%2 = 0
    · rw [ite_eq_left even, ite_eq_left even, Nat.add_assoc, agree _ (by rw [Nat.pow_succ]; omega)]
    · rw [ite_eq_right even, ite_eq_right even,
          show 2^(k+1) + i - 1 = 2^(k+1) + (i - 1) by omega,
          agree _ (by rw [Nat.pow_succ]; omega)]

private theorem build_agrees (leaves : Array Digest384) (h : Nat) (sz : leaves.size = 2^h) :
    (buildFlatMerkle384 leaves).root = (buildMerkleTree384 leaves).root ∧
    ∀ i < leaves.size, extractFlatPath384 (buildFlatMerkle384 leaves) i =
      extractMerklePath384 (buildMerkleTree384 leaves) i := by
  unfold extractFlatPath384
  rw [buildFlatMerkle384_height leaves h sz]
  simp only [buildMerkleTree384, ExecMerkleTree384.root, extractMerklePath384,
    sz, Nat.log2_two_pow]
  apply flat_agrees _ (buildFlatMerkle384_valid leaves h sz) h
  · exact Nat.le_of_eq (buildFlatMerkle384_height leaves h sz).symm
  · intro i hi
    have hlt : i < leaves.size := by omega
    rw [buildFlatMerkle384_leaf leaves h i sz hlt]
    rw [Array.getD_eq_getD_getElem?, getElem?_pos leaves i hlt]
    rfl

theorem buildFlatMerkle384_root (leaves : Array Digest384) (h : Nat) (sz : leaves.size = 2^h) :
    (buildFlatMerkle384 leaves).root = (buildMerkleTree384 leaves).root :=
  (build_agrees leaves h sz).1

theorem extractFlatPath384_eq_extractMerklePath384 (leaves : Array Digest384) (h i : Nat)
    (sz : leaves.size = 2^h) (hi : i < leaves.size) :
    extractFlatPath384 (buildFlatMerkle384 leaves) i =
      extractMerklePath384 (buildMerkleTree384 leaves) i := by
  obtain ⟨_, paths⟩ := build_agrees leaves h sz
  exact paths i hi

theorem extractFlatPath384_verifies (leaves : Array Digest384) (h i : Nat)
    (sz : leaves.size = 2^h) (hi : i < leaves.size) :
    verifyMerklePath384 keccakCompress384 leaves[i] (buildFlatMerkle384 leaves).root
      (extractFlatPath384 (buildFlatMerkle384 leaves) i) = true := by
  rw [buildFlatMerkle384_root leaves h sz,
      extractFlatPath384_eq_extractMerklePath384 leaves h i sz hi]
  exact extractMerklePath384_verifies leaves h i sz hi

end Aurora.Exec

end
