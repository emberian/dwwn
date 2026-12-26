module

public import Aurora.Exec.WhirOracle
public import Aurora.Exec.FlatMerkle384

/-!
# Interleaved WHIR on a disjoint additive coset

Logical positions 0 through 2^(n+rate)-1 address the upper half of an
additive FFT with one extra basis vector. The low k variables index columns.
The verifier uses the same shifted point to reduce an authenticated row to
a new evaluation constraint, as in WHIR §2.1.3. The public geometry fixes
the leaf shape, tree height and ordered distinct query positions. Each leaf
is salted with a 384-bit per-row salt (`0x57485233`).
-/

set_option autoImplicit false
set_option backward.match.sparseCases false

public section
namespace Aurora.Exec.Scaled384

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.KeccakDuplexMerkle
open Aurora.Exec.Scaled (W Tab Payload limbs slices fits fits_iff answer mle weighted)

@[inline, expose] def limbsDigest (d : Digest384) : List UInt64 :=
  [d.w0, d.w1, d.w2, d.w3, d.w4, d.w5]

@[expose] def rowHashSalted (salt : Digest384) (row : Payload) : Digest384 :=
  keccakLeafHash384
    (0x57485233 :: (limbsDigest salt ++ (row.flatMap fun vs => vs.flatMap limbs))).toArray

@[expose] def rowHash (row : Payload) : Digest384 :=
  keccakLeafHash384 (0x57485232 :: (row.flatMap fun vs => vs.flatMap limbs)).toArray

/-- Absorb a row in wire order, including the tag and all six salt words.
A prepared column can feed the fold directly, without allocating the row. -/
@[specialize, expose] def hashRowBy {α : Type} (salt : Digest384)
    (read : α → W) (rows : List (List α)) : Digest384 :=
  let st := leafStep384 (zeroKState, 0) 0x57485233
  let st := leafStep384 (leafStep384 (leafStep384 st salt.w0) salt.w1) salt.w2
  let st := leafStep384 (leafStep384 (leafStep384 st salt.w3) salt.w4) salt.w5
  finishLeaf384 (rows.foldl (fun s vs => vs.foldl (fun a v =>
    let w := read v
    leafStep384 (leafStep384 (leafStep384 a w.w0) w.w1) w.w2) s) st)

@[expose] def rowHashSaltedStream (salt : Digest384) (row : Payload) : Digest384 :=
  hashRowBy salt id row

@[csimp] theorem rowHashSalted_eq_stream : rowHashSalted = rowHashSaltedStream := by
  funext salt row
  simp only [rowHashSalted, keccakLeafHash384, List.foldl_toArray, List.foldl_cons,
    List.foldl_append, List.foldl_flatMap, limbsDigest, limbs, List.foldl_nil,
    rowHashSaltedStream, hashRowBy, id]

private theorem hashRowBy_map {α : Type} (salt : Digest384)
    (read : α → W) (rows : List (List α)) :
    rowHashSalted salt (rows.map (fun vs => vs.map read)) = hashRowBy salt read rows := by
  rw [rowHashSalted_eq_stream]
  simp only [rowHashSaltedStream, hashRowBy, List.foldl_map, id]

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
  salt : Nat → Digest384 := fun _ => default
  tree : FlatMerkleTree384

@[expose] def rowLeavesSalted (h : Nat) (salt : Nat → Digest384) (row : Nat → Payload) :
    Array Digest384 :=
  Array.ofFn fun i : Fin (2^h) => rowHashSalted (salt i.val) (row i.val)

theorem rowLeavesSalted_size (h : Nat) (salt : Nat → Digest384) (row : Nat → Payload) :
    (rowLeavesSalted h salt row).size = 2^h := Array.size_ofFn

theorem rowLeavesSalted_get (h : Nat) (salt : Nat → Digest384) (row : Nat → Payload)
    (i : Nat) (hi : i < 2^h) :
    (rowLeavesSalted h salt row).getD i default = rowHashSalted (salt i) (row i) := by
  have hit : i < (rowLeavesSalted h salt row).size := by rw [rowLeavesSalted_size]; exact hi
  rw [Array.getD, dite_eq_left hit]
  exact Array.getElem_ofFn _

@[expose] def rowLeaves (h : Nat) (row : Nat → Payload) : Array Digest384 :=
  Array.ofFn fun i : Fin (2^h) => rowHash (row i.val)

theorem rowLeaves_size (h : Nat) (row : Nat → Payload) :
    (rowLeaves h row).size = 2^h := Array.size_ofFn

theorem rowLeaves_get (h : Nat) (row : Nat → Payload) (i : Nat) (hi : i < 2^h) :
    (rowLeaves h row).getD i default = rowHash (row i) := by
  have hit : i < (rowLeaves h row).size := by rw [rowLeaves_size]; exact hi
  rw [Array.getD, dite_eq_left hit]
  exact Array.getElem_ofFn _

/-- Materialize the interleaved code once with per-row 384-bit salts.
Only shifted rows enter the flat tree. -/
@[expose] def oracleSalted (k n rate : Nat) (salt : Nat → Digest384) (fs : List Tab) : Oracle :=
  let plan := Scaled.Lch.cosetPlan n rate
  let code := fs.map fun f => (slices k f).map plan.column
  let row := fun i => code.map fun cols => cols.map fun c => c.read i
  ⟨row, salt, buildFlatMerkle384 (rowLeavesSalted (n+rate) salt row)⟩

/-- The shared plan and encoded columns still back the row reader. Write
each salted digest straight to the leaf half of the cached heap. -/
@[expose] def oracleSaltedOwned (k n rate : Nat) (salt : Nat → Digest384) (fs : List Tab) : Oracle :=
  let plan := Scaled.Lch.cosetPlan n rate
  let code := fs.map fun f => (slices k f).map plan.column
  let row := fun i => code.map fun cols => cols.map fun c => c.read i
  ⟨row, salt, buildFlatMerkle384From (2^(n+rate)) fun i =>
    hashRowBy (salt i.val) (fun c => c.read i.val) code⟩

@[csimp] theorem oracleSalted_eq_owned : oracleSalted = oracleSaltedOwned := by
  funext k n rate salt fs
  simp only [oracleSalted, oracleSaltedOwned, rowLeavesSalted, buildFlatMerkle384_ofFn,
    hashRowBy_map]

@[expose] def oracle (k n rate : Nat) (fs : List Tab) : Oracle :=
  oracleSalted k n rate (fun _ => default) fs

@[expose] def singleOracle (x : W) : Oracle :=
  ⟨fun _ => [[x]], fun _ => default, ⟨0, #[default, rowHash [[x]]]⟩⟩

theorem singleOracle_root (x : W) : (singleOracle x).tree.root = rowHash [[x]] := rfl

theorem oracleSalted_row_eq (k n rate : Nat) (s₁ s₂ : Nat → Digest384) (fs : List Tab) :
    (oracleSalted k n rate s₁ fs).row = (oracleSalted k n rate s₂ fs).row := rfl

theorem answer_eq_salted (k n rate : Nat) (salt : Nat → Digest384) (cs rs : List W)
    (fs : List Tab) (hk : rs.length = k) (i : Nat) (hi : i < 2^(n+rate)) :
    answer cs rs ((oracleSalted k n rate salt fs).row i) =
    mle (cosetPoint n rate i) (rs.foldl (fun g x => Scaled.bind x g) (weighted cs fs)) :=
  by
    simpa only [oracleSalted, Scaled.encode, Scaled.Lch.fft, Scaled.Lch.plan,
      Scaled.Lch.cosetPlan, Scaled.Lch.preparePlan,
      List.map_map, Function.comp_def, cosetPoint, cosetIndex] using
      Scaled.answer_eq k n (rate+1) cs rs fs hk _ (coset_index n rate i hi).2

theorem answer_eq (k n rate : Nat) (cs rs : List W) (fs : List Tab)
    (hk : rs.length = k) (i : Nat) (hi : i < 2^(n+rate)) :
    answer cs rs ((oracle k n rate fs).row i) =
    mle (cosetPoint n rate i) (rs.foldl (fun g x => Scaled.bind x g) (weighted cs fs)) :=
  answer_eq_salted k n rate (fun _ => default) cs rs fs hk i hi

structure Opening where
  rows : List Payload
  salts : List Digest384
  path : SteinerMultiproof384
  deriving Inhabited, Repr, DecidableEq

@[expose] def reveal (o : Oracle) (is : List Nat) : Opening :=
  ⟨is.map o.row, is.map o.salt, packSteiner384 o.tree is.toArray⟩

@[expose] def leafDigests (a : Opening) : Array Digest384 :=
  (a.salts.zipWith rowHashSalted a.rows).toArray

@[expose] def authentic (k h count : Nat) (root : Digest384) (is : List Nat) (a : Opening) : Bool :=
  (fits is.length a.rows && fits is.length a.salts &&
    a.rows.all fun vs => fits count vs && vs.all fun v => fits (2^k) v) &&
    checkSteiner384 h is.toArray root (leafDigests a) a.path

private theorem ordered_lt {n lo : Nat} {xs : List Nat} (ok : Steiner384.ordered n lo xs = true) :
    ∀ i ∈ xs, i < n := by
  induction xs generalizing lo with
  | nil => exact fun _ h => nomatch h
  | cons x xs ih =>
    simp only [Steiner384.ordered, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact List.forall_mem_cons.mpr ⟨ok.1.2, ih ok.2⟩

private theorem zipWith_map_map {α β γ δ : Type} (f : β → γ → δ) (g : α → β) (k : α → γ)
    (xs : List α) :
    (xs.map g).zipWith f (xs.map k) = xs.map (fun x => f (g x) (k x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.map_cons, List.zipWith_cons_cons, ih, List.map_cons]

private theorem rows_open (h : Nat) (salt : Nat → Digest384) (row : Nat → Payload) (is : List Nat)
    (cap : h ≤ 64) (ne : 0 < is.length) (ord : Steiner384.ordered (2^h) 0 is = true) :
    let t := buildFlatMerkle384 (rowLeavesSalted h salt row)
    checkSteiner384 h is.toArray t.root ((is.map salt).zipWith rowHashSalted (is.map row)).toArray
      (packSteiner384 t is.toArray) = true := by
  let leaves := rowLeavesSalted h salt row
  have size : leaves.size = 2^h := rowLeavesSalted_size h salt row
  have map : ((is.map salt).zipWith rowHashSalted (is.map row)).toArray =
      is.toArray.map (fun i => leaves.getD i default) := by
    apply Array.toList_inj.mp
    rw [List.toList_toArray, Array.toList_map, List.toList_toArray, zipWith_map_map]
    exact List.map_congr_left fun i hi => (rowLeavesSalted_get h salt row i (ordered_lt ord i hi)).symm
  intro t
  dsimp only [t]
  rw [map, buildFlatMerkle384_root _ h size]
  exact checkSteiner384_packSteiner384 leaves h size cap _
    (by rw [List.size_toArray]; exact ne) (by rw [size, List.toList_toArray]; exact ord)

theorem authentic_reveal_salted (k n rate : Nat) (salt : Nat → Digest384) (fs : List Tab)
    (is : List Nat) (cap : n+rate ≤ 64) (ne : 0 < is.length)
    (ord : Steiner384.ordered (2^(n+rate)) 0 is = true) :
    let o := oracleSalted k n rate salt fs
    authentic k (n+rate) fs.length o.tree.root is (reveal o is) = true := by
  intro o
  unfold authentic reveal leafDigests
  rw [Bool.and_eq_true]
  constructor
  · simp [fits_iff, o, oracleSalted, slices]
  · exact rows_open _ o.salt o.row is cap ne ord

theorem authentic_reveal (k n rate : Nat) (fs : List Tab) (is : List Nat)
    (cap : n+rate ≤ 64) (ne : 0 < is.length)
    (ord : Steiner384.ordered (2^(n+rate)) 0 is = true) :
    authentic k (n+rate) fs.length (oracle k n rate fs).tree.root is
      (reveal (oracle k n rate fs) is) = true :=
  authentic_reveal_salted k n rate (fun _ => default) fs is cap ne ord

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

private theorem limbsDigest_inj (a b : Digest384) (h : limbsDigest a = limbsDigest b) : a = b := by
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := a
  obtain ⟨b0,b1,b2,b3,b4,b5⟩ := b
  simp only [limbsDigest, List.cons.injEq, and_true] at h
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2]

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

theorem salted_row_encoding_inj (k : Nat) (sa sb : Digest384) (a b : Payload)
    (size : a.length = b.length)
    (ha : ∀ u ∈ a, u.length = 2^k) (hb : ∀ u ∈ b, u.length = 2^k)
    (he : limbsDigest sa ++ (a.flatMap fun u => u.flatMap limbs) =
          limbsDigest sb ++ (b.flatMap fun u => u.flatMap limbs)) :
    sa = sb ∧ a = b := by
  obtain ⟨hSalt, hRow⟩ := List.append_inj he (by simp [limbsDigest])
  exact ⟨limbsDigest_inj sa sb hSalt, row_encoding_inj k a b size ha hb hRow⟩

private theorem ordered_of_check {h : Nat} {is : List Nat} {root : Digest384}
    {leaves : Array Digest384} {path : SteinerMultiproof384}
    (hp : checkSteiner384 h is.toArray root leaves path = true) :
    Steiner384.ordered (2^h) 0 is = true := by
  simp only [checkSteiner384, verifySteiner384SinglePass, Bool.and_eq_true, beq_iff_eq] at hp
  have ord := hp.2.1.2
  rwa [hp.1.1, hp.1.2, List.toList_toArray] at ord

/-- An answer at a queried position is an evaluation of the folded table,
or two specific salted leaf preimages or two recorded compression inputs collide.
The transcript determines the root, proof, salt, row and address in each branch.
Here `(salt, fs)` can be any candidate salt schedule and table list giving that same root. -/
theorem authentic_answer_salted (k n rate : Nat) (salt : Nat → Digest384) (cs rs : List W)
    (fs : List Tab) (hk : rs.length = k) (is : List Nat) (a : Opening)
    (ok : authentic k (n+rate) fs.length (oracleSalted k n rate salt fs).tree.root is a = true)
    (i : Nat) (r : Payload) (mem : (i,r) ∈ is.zip a.rows) :
    let o := oracleSalted k n rate salt fs
    answer cs rs r = mle (cosetPoint n rate i)
      (rs.foldl (fun g x => Scaled.bind x g) (weighted cs fs)) ∨
    (∃ s ∈ a.salts,
      (limbsDigest s ++ (r.flatMap fun u => u.flatMap limbs)) ≠
        (limbsDigest (o.salt i) ++ ((o.row i).flatMap fun u => u.flatMap limbs)) ∧
      rowHashSalted s r = rowHashSalted (o.salt i) (o.row i)) ∨
    CollisionBetween keccakCompress384 o.tree.calls
      (steiner384Calls keccakCompress384 o.tree.root (leafDigests a) a.path) := by
  intro o
  obtain ⟨shape,path⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨lens,rowsOk⟩ := Bool.and_eq_true_iff.mp shape
  obtain ⟨lenRows,lenSalts⟩ := Bool.and_eq_true_iff.mp lens
  have hSaltsLen : a.salts.length = is.length := (fits_iff _ _).mp lenSalts
  obtain ⟨j, hj, eq⟩ := List.getElem_of_mem mem
  rw [List.getElem_zip, Prod.mk.injEq] at eq
  rw [List.length_zip, Nat.lt_min] at hj
  have hjSalt : j < a.salts.length := by rw [hSaltsLen]; exact hj.1
  let s := a.salts[j]
  obtain ⟨rsize,hrow⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp rowsOk _ (eq.2 ▸ List.getElem_mem hj.2))
  have hi := ordered_lt (ordered_of_check path) i (eq.1 ▸ List.getElem_mem hj.1)
  cases e : decide (rowHashSalted s r = rowHashSalted (o.salt i) (o.row i)) with
  | false =>
    right; right
    let t := rowLeavesSalted (n+rate) o.salt o.row
    have pos : j < is.toArray.size := by rw [List.size_toArray]; exact hj.1
    refine checkSteiner384_binding_pointed t (leafDigests a) (n+rate) is.toArray
      a.path (rowLeavesSalted_size _ _ _) path j pos ?_
    have hit : j < (leafDigests a).size := by
      simp only [leafDigests, List.size_toArray, List.length_zipWith]
      exact Nat.lt_min.mpr ⟨hjSalt, hj.2⟩
    rw [show (leafDigests a).getD j default = (leafDigests a)[j] by rw [Array.getD, dite_eq_left hit]; rfl]
    simp only [leafDigests, List.getElem_toArray, List.getElem_zipWith]
    rw [eq.2, eq.1]
    rw [show t.getD i default = rowHashSalted (o.salt i) (o.row i) from rowLeavesSalted_get _ _ _ _ hi]
    exact of_decide_eq_false e
  | true =>
    cases h : decide (r = o.row i) with
    | true =>
      left
      rw [of_decide_eq_true h]
      exact answer_eq_salted k n rate salt cs rs fs hk i hi
    | false =>
      refine .inr (.inl ⟨s, List.getElem_mem hjSalt, fun bad => of_decide_eq_false h ?_, of_decide_eq_true e⟩)
      apply (salted_row_encoding_inj k s (o.salt i) r (o.row i) _ _ _ bad).2
      · rw [(fits_iff _ _).mp rsize]
        simp only [o, oracleSalted, List.length_map]
      · exact fun u hu => (fits_iff _ _).mp (List.all_eq_true.mp hrow u hu)
      · simp [o, oracleSalted, slices]

theorem authentic_answer (k n rate : Nat) (cs rs : List W) (fs : List Tab)
    (hk : rs.length = k) (is : List Nat) (a : Opening)
    (ok : authentic k (n+rate) fs.length (oracle k n rate fs).tree.root is a = true)
    (i : Nat) (r : Payload) (mem : (i,r) ∈ is.zip a.rows) :
    let o := oracle k n rate fs
    answer cs rs r = mle (cosetPoint n rate i)
      (rs.foldl (fun g x => Scaled.bind x g) (weighted cs fs)) ∨
    (∃ s ∈ a.salts,
      (limbsDigest s ++ (r.flatMap fun u => u.flatMap limbs)) ≠
        (limbsDigest (o.salt i) ++ ((o.row i).flatMap fun u => u.flatMap limbs)) ∧
      rowHashSalted s r = rowHashSalted (o.salt i) (o.row i)) ∨
    CollisionBetween keccakCompress384 o.tree.calls
      (steiner384Calls keccakCompress384 o.tree.root (leafDigests a) a.path) :=
  authentic_answer_salted k n rate (fun _ => default) cs rs fs hk is a ok i r mem

end Aurora.Exec.Scaled384
end
