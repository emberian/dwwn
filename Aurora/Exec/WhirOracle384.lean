module

public import Aurora.Exec.WhirOracle
public import Aurora.Exec.FlatMerkle384

/-!
# Interleaved WHIR on a disjoint additive coset

Logical positions 0 through 2^(n+rate)-1 address the upper half of an
additive FFT with one extra basis vector. The low k variables index columns.
The verifier uses the same shifted point to reduce an authenticated row to
a new evaluation constraint, as in WHIR §2.1.3. The public geometry fixes
the leaf shape, tree height and ordered distinct query positions.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false

public section
namespace Aurora.Exec.Scaled384

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.KeccakDuplexMerkle
open Aurora.Exec.Scaled (W Tab Payload limbs slices fits fits_iff answer mle weighted)

@[expose] def rowHash (row : Payload) : Digest384 :=
  keccakLeafHash384 (0x57485232 :: (row.flatMap fun vs => vs.flatMap limbs)).toArray

/-- Both the FFT reader and the verifier use this upper-half position. -/
@[expose] def cosetIndex (n rate : Nat) : Nat → Nat :=
  let half := 2^(n+rate)
  fun i => i+half

@[expose] def cosetPoint (n rate i : Nat) :=
  Scaled.codePoint n (rate+1) (cosetIndex n rate i)

theorem cosetPoint_length (n rate i : Nat) :
    (cosetPoint n rate i).length = n := Scaled.codePoint_length _ _ _

theorem coset_index (n rate i : Nat) (hi : i < 2^(n+rate)) :
    2^(n+rate) ≤ cosetIndex n rate i ∧ cosetIndex n rate i < 2^(n+(rate+1)) := by
  dsimp only [cosetIndex]
  rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_two]
  exact ⟨Nat.le_add_left _ _, Nat.add_lt_add_right hi _⟩

structure Oracle where
  row : Nat → Payload
  tree : FlatMerkleTree384

@[expose] def rowLeaves (h : Nat) (row : Nat → Payload) : Array Digest384 :=
  Array.ofFn fun i : Fin (2^h) => rowHash (row i.val)

theorem rowLeaves_size (h : Nat) (row : Nat → Payload) :
    (rowLeaves h row).size = 2^h := Array.size_ofFn

theorem rowLeaves_get (h : Nat) (row : Nat → Payload) (i : Nat) (hi : i < 2^h) :
    (rowLeaves h row).getD i default = rowHash (row i) := by
  have hit : i < (rowLeaves h row).size := by rw [rowLeaves_size]; exact hi
  rw [Array.getD, dite_eq_left hit]
  exact Array.getElem_ofFn _

/-- Materialize the interleaved code once. Only shifted rows enter the flat tree. -/
@[expose] def oracle (k n rate : Nat) (fs : List Tab) : Oracle :=
  let plan := Scaled.Lch.cosetPlan n rate
  let code := fs.map fun f => (slices k f).map plan.column
  let row := fun i => code.map fun cols => cols.map fun c => c.read i
  ⟨row, buildFlatMerkle384 (rowLeaves (n+rate) row)⟩

@[expose] def singleOracle (x : W) : Oracle :=
  ⟨fun _ => [[x]], ⟨0, #[default, rowHash [[x]]]⟩⟩

theorem singleOracle_root (x : W) : (singleOracle x).tree.root = rowHash [[x]] := rfl

theorem answer_eq (k n rate : Nat) (cs rs : List W) (fs : List Tab)
    (hk : rs.length = k) (i : Nat) (hi : i < 2^(n+rate)) :
    answer cs rs ((oracle k n rate fs).row i) =
    mle (cosetPoint n rate i) (rs.foldl (fun g x => Scaled.bind x g) (weighted cs fs)) :=
  by
    simpa only [oracle, Scaled.encode, Scaled.Lch.fft, Scaled.Lch.plan,
      Scaled.Lch.cosetPlan, Scaled.Lch.preparePlan,
      List.map_map, Function.comp_def, cosetPoint, cosetIndex] using
      Scaled.answer_eq k n (rate+1) cs rs fs hk _ (coset_index n rate i hi).2

structure Opening where
  rows : List Payload
  path : SteinerMultiproof384
  deriving Inhabited, Repr, DecidableEq

@[expose] def reveal (o : Oracle) (is : List Nat) : Opening :=
  ⟨is.map o.row, packSteiner384 o.tree is.toArray⟩

@[expose] def authentic (k h count : Nat) (root : Digest384) (is : List Nat) (a : Opening) : Bool :=
  (fits is.length a.rows &&
    a.rows.all fun vs => fits count vs && vs.all fun v => fits (2^k) v) &&
    checkSteiner384 h is.toArray root (a.rows.map rowHash).toArray a.path

private theorem ordered_lt {n lo : Nat} {xs : List Nat} (ok : Steiner384.ordered n lo xs = true) :
    ∀ i ∈ xs, i < n := by
  induction xs generalizing lo with
  | nil => exact fun _ h => nomatch h
  | cons x xs ih =>
    simp only [Steiner384.ordered, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact List.forall_mem_cons.mpr ⟨ok.1.2, ih ok.2⟩

private theorem rows_open (h : Nat) (row : Nat → Payload) (is : List Nat)
    (cap : h ≤ 64) (ne : 0 < is.length) (ord : Steiner384.ordered (2^h) 0 is = true) :
    let t := buildFlatMerkle384 (rowLeaves h row)
    checkSteiner384 h is.toArray t.root ((is.map row).map rowHash).toArray
      (packSteiner384 t is.toArray) = true := by
  let leaves := rowLeaves h row
  have size : leaves.size = 2^h := rowLeaves_size h row
  have map : ((is.map row).map rowHash).toArray =
      is.toArray.map (fun i => leaves.getD i default) := by
    apply Array.toList_inj.mp
    rw [List.toList_toArray, Array.toList_map, List.toList_toArray, List.map_map]
    exact List.map_congr_left fun i hi => (rowLeaves_get h row i (ordered_lt ord i hi)).symm
  intro t
  dsimp only [t]
  rw [map, buildFlatMerkle384_root _ h size]
  exact checkSteiner384_packSteiner384 leaves h size cap _
    (by rw [List.size_toArray]; exact ne) (by rw [size, List.toList_toArray]; exact ord)

theorem authentic_reveal (k n rate : Nat) (fs : List Tab) (is : List Nat)
    (cap : n+rate ≤ 64) (ne : 0 < is.length)
    (ord : Steiner384.ordered (2^(n+rate)) 0 is = true) :
    authentic k (n+rate) fs.length (oracle k n rate fs).tree.root is
      (reveal (oracle k n rate fs) is) = true := by
  unfold authentic reveal
  rw [Bool.and_eq_true]
  constructor
  · simp [fits_iff, oracle, slices]
  · exact rows_open _ (oracle k n rate fs).row is cap ne ord

/-! ## Authentication of the reduced evaluation -/

private theorem limb_size (xs : List W) :
    (xs.flatMap limbs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ,
      Nat.add_comm]
    rfl

private theorem limb_inj (xs ys : List W) (h : xs.flatMap limbs = ys.flatMap limbs) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      obtain ⟨x₀,x₁,x₂⟩ := x
      obtain ⟨y₀,y₁,y₂⟩ := y
      simp only [List.flatMap_cons, limbs, List.cons_append, List.nil_append, List.cons.injEq] at h
      rw [h.1,h.2.1,h.2.2.1,ih _ h.2.2.2]

/-- There are no length markers inside a row. Its checked column width and
column count make the concatenation of field limbs injective. -/
theorem row_encoding_inj (k : Nat) (a b : Payload)
    (size : a.length = b.length)
    (ha : ∀ u ∈ a, u.length = 2^k) (hb : ∀ u ∈ b, u.length = 2^k)
    (he : (a.flatMap fun u => u.flatMap limbs) = (b.flatMap fun u => u.flatMap limbs)) :
    a = b := by
  induction a generalizing b with
  | nil => exact (List.eq_nil_of_length_eq_zero size.symm).symm
  | cons x xs ih =>
    cases b with
    | nil => cases size
    | cons y ys =>
      rw [List.flatMap_cons, List.flatMap_cons] at he
      obtain ⟨first,rest⟩ := List.append_inj he (by
        rw [limb_size, limb_size, ha x (.head _), hb y (.head _)])
      exact congr (congrArg List.cons (limb_inj x y first))
        (ih ys (Nat.succ.inj size) (fun _ h => ha _ (.tail _ h)) (fun _ h => hb _ (.tail _ h)) rest)

private theorem ordered_of_check {h : Nat} {is : List Nat} {root : Digest384}
    {leaves : Array Digest384} {path : SteinerMultiproof384}
    (hp : checkSteiner384 h is.toArray root leaves path = true) :
    Steiner384.ordered (2^h) 0 is = true := by
  simp only [checkSteiner384, verifySteiner384SinglePass, Bool.and_eq_true, beq_iff_eq] at hp
  have ord := hp.2.1.2
  rwa [hp.1.1, hp.1.2, List.toList_toArray] at ord

/-- An answer at a queried position is an evaluation of the folded table,
or two specific leaf preimages or two recorded compression inputs collide.
The transcript determines the root, proof, row and address in each branch.
Here `fs` can be any candidate table list giving that same root. -/
theorem authentic_answer (k n rate : Nat) (cs rs : List W) (fs : List Tab)
    (hk : rs.length = k) (is : List Nat) (a : Opening)
    (ok : authentic k (n+rate) fs.length (oracle k n rate fs).tree.root is a = true)
    (i : Nat) (r : Payload) (mem : (i,r) ∈ is.zip a.rows) :
    let o := oracle k n rate fs
    answer cs rs r = mle (cosetPoint n rate i)
      (rs.foldl (fun g x => Scaled.bind x g) (weighted cs fs)) ∨
    ((r.flatMap fun u => u.flatMap limbs) ≠ ((o.row i).flatMap fun u => u.flatMap limbs) ∧
      rowHash r = rowHash (o.row i)) ∨
    CollisionBetween keccakCompress384 o.tree.calls
      (steiner384Calls keccakCompress384 o.tree.root (a.rows.map rowHash).toArray a.path) := by
  intro o
  obtain ⟨shape,path⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨j, hj, eq⟩ := List.getElem_of_mem mem
  rw [List.getElem_zip, Prod.mk.injEq] at eq
  rw [List.length_zip, Nat.lt_min] at hj
  obtain ⟨rsize,hrow⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp shape).2 _ (eq.2 ▸ List.getElem_mem hj.2))
  have hi := ordered_lt (ordered_of_check path) i (eq.1 ▸ List.getElem_mem hj.1)
  cases e : decide (rowHash r = rowHash (o.row i)) with
  | false =>
    right; right
    let t := rowLeaves (n+rate) o.row
    have pos : j < is.toArray.size := by rw [List.size_toArray]; exact hj.1
    refine checkSteiner384_binding_pointed t (a.rows.map rowHash).toArray (n+rate) is.toArray
      a.path (rowLeaves_size _ _) path j pos ?_
    have hit : j < (a.rows.map rowHash).toArray.size := by
      rw [List.size_toArray, List.length_map]; exact hj.2
    rw [show (a.rows.map rowHash).toArray.getD j default = (a.rows.map rowHash).toArray[j] by rw [Array.getD, dite_eq_left hit]; rfl, List.getElem_toArray, List.getElem_map, eq.2,
        List.getElem_toArray, eq.1]
    rw [show t.getD i default = rowHash (o.row i) from rowLeaves_get _ _ _ hi]
    exact of_decide_eq_false e
  | true =>
    cases h : decide (r = o.row i) with
    | true =>
      left
      rw [of_decide_eq_true h]
      exact answer_eq k n rate cs rs fs hk i hi
    | false =>
      refine .inr (.inl ⟨fun bad => of_decide_eq_false h ?_, of_decide_eq_true e⟩)
      apply row_encoding_inj k _ _ _ _ _ bad
      · rw [(fits_iff _ _).mp rsize]
        simp only [o, oracle, List.length_map]
      · exact fun u hu => (fits_iff _ _).mp (List.all_eq_true.mp hrow u hu)
      · simp [o, oracle, slices]

end Aurora.Exec.Scaled384
end
