module
/- Released under the GNU Affero General Public License v3.0. -/

public import Aurora.Proof.Fp61Cancel
public import Aurora.Proof.WordDuplex
public import Aurora.Proof.ProvableCircuit.Separation
public import Aurora.Proof.SableMoeBlock.Field

/-!
# Seven-column Sable lookups with natural multiplicities

Sable §§6.1 and 7.2–3 combine heterogeneous rows using a tag and compress
columns before evaluating the rational identity. The clear checker uses the characteristic
product variant. Each table factor occurs exactly as many times as its
claimed count. No division, derivative, or reduction of a count modulo p
occurs. The table, queries and counts are fixed before drawing γ.

An arbitrary tuple of integers cannot inject into a single field element.
For a bound in γ alone, check the chosen β on the actual support. The 61-bit
radix partition checks all cached packed keys in O(61 N) work. Equal
rows with repeated queries are allowed. A bad β requires a fresh packing.

The succinct verifier uses committed quotient columns, a rank-one opening
oracle, and quadratic sumchecks. The packing and pole bounds count independent
field draws for the public-coin game. Duplex instantiation is deterministic.
An FS security reduction and binding of the opening oracle are separate
obligations.
-/

public section

namespace Aurora.Proof.SableMoeBlock

open Aurora.Core.Syntax Aurora.Proof.JaggedRound

local notation "F" => Fp61.ringModel

@[expose] section
structure SableTaggedRow where
  tag : Fin 8
  col1 : Int
  col2 : Int
  col3 : Int
  col4 : Int
  col5 : Int
  col6 : Int
  deriving DecidableEq, Repr
end

abbrev SableTaggedLookupTable := List SableTaggedRow

/-- Horner packing with successive powers of β and the tag as constant. -/
@[expose] def SableTaggedRow.pack (row : SableTaggedRow) (β : Fp61) : Fp61 :=
  let step := fun z y => (F).add (toFp61Signed z) ((F).mul β y)
  step row.tag.val (step row.col1 (step row.col2 (step row.col3
    (step row.col4 (step row.col5 (toFp61Signed row.col6))))))

/-- Equal keys always descend into the same partition. Stop early on tiny
buckets, comparing directly. At depth zero every field bit has been used,
so a whole bucket of repeated queries needs only a single linear scan. -/
@[expose] def packedRadix : Nat → List (Nat × SableTaggedRow) → Bool
  | 0, [] => true
  | 0, r :: rs => rs.all fun t => decide (t = r)
  | k+1, rs =>
    if rs.length < 16 then
      rs.all fun a => rs.all fun b => decide (a.1 = b.1 → a.2 = b.2)
    else
      let buckets := rs.partition fun a => (a.1 / 2^k) % 2 == 0
      packedRadix k buckets.1 && packedRadix k buckets.2

private theorem packedRadix_inj (k : Nat) (rs : List (Nat × SableTaggedRow))
    (h : packedRadix k rs = true) {a b : Nat × SableTaggedRow}
    (ha : a ∈ rs) (hb : b ∈ rs) (eq : a.1 = b.1) : a.2 = b.2 := by
  induction k generalizing rs with
  | zero =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      simp only [packedRadix, List.all_eq_true, decide_eq_true_eq] at h
      have allSame : ∀ x ∈ r :: rs, x = r := fun x hx =>
        (List.mem_cons.mp hx).elim id (h x)
      exact congrArg Prod.snd ((allSame a ha).trans (allSame b hb).symm)
  | succ k ih =>
    rw [packedRadix] at h
    split at h
    · simp only [List.all_eq_true, decide_eq_true_eq] at h
      exact h a ha b hb eq
    · simp only [List.partition_eq_filter_filter, Bool.and_eq_true] at h
      cases bit : (b.1 / 2^k) % 2 == 0 with
      | false =>
        apply ih _ h.2
        · refine List.mem_filter.mpr ⟨ha, ?_⟩
          change (! ((a.1 / 2^k) % 2 == 0)) = true
          rw [eq, bit]
          rfl
        · refine List.mem_filter.mpr ⟨hb, ?_⟩
          change (! ((b.1 / 2^k) % 2 == 0)) = true
          rw [bit]
          rfl
      | true =>
        apply ih _ h.1
        · exact List.mem_filter.mpr ⟨ha, by rw [eq]; exact bit⟩
        · exact List.mem_filter.mpr ⟨hb, bit⟩

@[expose] def checkTaggedPacking (rows : SableTaggedLookupTable) (β : Fp61) : Bool :=
  packedRadix 61 (rows.map (fun r => ((r.pack β).val, r)))

theorem checkTaggedPacking_inj (rows : SableTaggedLookupTable) (β : Fp61)
    (h : checkTaggedPacking rows β = true) {a b : SableTaggedRow}
    (ha : a ∈ rows) (hb : b ∈ rows) (eq : a.pack β = b.pack β) : a = b :=
  packedRadix_inj 61 _ h (List.mem_map_of_mem ha) (List.mem_map_of_mem hb)
    (congrArg ModRing.val eq)

private theorem packedRadix_complete (k : Nat) (rs : List (Nat × SableTaggedRow))
    (inj : ∀ a ∈ rs, ∀ b ∈ rs, a.1 = b.1 → a.2 = b.2)
    (high : ∀ a ∈ rs, ∀ b ∈ rs, a.1 / 2^k = b.1 / 2^k) :
    packedRadix k rs = true := by
  induction k generalizing rs with
  | zero =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      rw [packedRadix, List.all_eq_true]
      intro x hx
      have mem := List.mem_cons_of_mem r hx
      have eq := high x mem r List.mem_cons_self
      rw [Nat.pow_zero, Nat.div_one, Nat.div_one] at eq
      exact decide_eq_true (Prod.ext eq (inj x mem r List.mem_cons_self eq))
  | succ k ih =>
    rw [packedRadix]
    split
    · simpa only [List.all_eq_true, decide_eq_true_eq] using inj
    · simp only [List.partition_eq_filter_filter, Bool.and_eq_true]
      have filtered (p : Nat × SableTaggedRow → Bool) :
          ∀ a ∈ rs.filter p, ∀ b ∈ rs.filter p, a.1 = b.1 → a.2 = b.2 :=
        fun a ha b hb => inj a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1
      constructor
      all_goals
        apply ih _ (filtered _)
        intro a ha b hb
        obtain ⟨ha, ba⟩ := List.mem_filter.mp ha
        obtain ⟨hb, bb⟩ := List.mem_filter.mp hb
        have same := high a ha b hb
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at same
        simp at ba bb
        omega

/-- The packing guard rejects exactly the choices of β that actually
identify two distinct rows, even for arbitrarily repeated queries. -/
theorem checkTaggedPacking_iff (rows : SableTaggedLookupTable) (β : Fp61) :
    checkTaggedPacking rows β = true ↔
      ∀ a ∈ rows, ∀ b ∈ rows, a.pack β = b.pack β → a = b := by
  refine ⟨fun h _ ha _ hb => checkTaggedPacking_inj rows β h ha hb, ?_⟩
  intro inj
  apply packedRadix_complete
  · intro a ha b hb eq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact inj x hx y hy (ModRing.mk_eq eq)
  · intro a ha b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    have lt : fp61Mod < 2^61 := by decide
    exact (Nat.div_eq_of_lt (Nat.lt_trans (x.pack β).lt lt)).trans
      (Nat.div_eq_of_lt (Nat.lt_trans (y.pack β).lt lt)).symm

/-- Reading an accepted packed row recovers every original integer,
including the last auxiliary column and the tag. -/
theorem packed_columns_iff (rows : SableTaggedLookupTable) (β : Fp61)
    (h : checkTaggedPacking rows β = true) {a b : SableTaggedRow}
    (ha : a ∈ rows) (hb : b ∈ rows) :
    a.pack β = b.pack β ↔
      a.tag = b.tag ∧ a.col1 = b.col1 ∧ a.col2 = b.col2 ∧ a.col3 = b.col3 ∧
      a.col4 = b.col4 ∧ a.col5 = b.col5 ∧ a.col6 = b.col6 := by
  constructor
  · intro eq
    rw [checkTaggedPacking_inj rows β h ha hb eq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨t, c₁, c₂, c₃, c₄, c₅, c₆⟩
    unfold SableTaggedRow.pack
    rw [t, c₁, c₂, c₃, c₄, c₅, c₆]

/-- Ghost expansion used for the permutation specification. -/
@[expose] def expandTagged (table : SableTaggedLookupTable) (mult : List Nat) :=
  (table.zip mult).flatMap (fun t => List.replicate t.2 t.1)

private theorem expand_length (table : SableTaggedLookupTable) (mult : List Nat)
    (h : table.length = mult.length) :
    (expandTagged table mult).length = mult.sum := by
  induction table generalizing mult with
  | nil => cases mult <;> simp_all [expandTagged]
  | cons a table ih =>
    cases mult with
    | nil => contradiction
    | cons n mult =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      change (List.replicate n a ++ expandTagged table mult).length = _
      rw [List.length_append, List.length_replicate, ih _ h, List.sum_cons]

private theorem expand_subset (table : SableTaggedLookupTable) (mult : List Nat) :
    expandTagged table mult ⊆ table := by
  intro r hr
  obtain ⟨⟨a, n⟩, h, h'⟩ := List.mem_flatMap.mp hr
  have eq : r = a := List.eq_of_mem_replicate h'
  exact eq.symm ▸ (List.of_mem_zip h).1

@[expose] def taggedFactor (β γ : Fp61) (r : SableTaggedRow) : Fp61 → Fp61 :=
  (F).mul ((F).ringSub γ (r.pack β))

@[expose] def taggedProduct (β : Fp61) (rs : SableTaggedLookupTable) (γ : Fp61) : Fp61 :=
  rs.foldr (taggedFactor β γ) (F).one

/-- Evaluate on the table without allocating a copy per query. -/
@[expose] def taggedTableProduct (β : Fp61) (ts : List (SableTaggedRow × Nat))
    (γ : Fp61) : Fp61 :=
  ts.foldr (fun t => Nat.repeat (taggedFactor β γ t.1) t.2) (F).one

private theorem table_eq (β : Fp61) (ts : List (SableTaggedRow × Nat)) (γ : Fp61) :
    taggedTableProduct β ts γ =
      taggedProduct β (ts.flatMap (fun t => List.replicate t.2 t.1)) γ := by
  have rep (r : SableTaggedRow) (n : Nat) (z : Fp61) :
      Nat.repeat (taggedFactor β γ r) n z =
      (List.replicate n r).foldr (taggedFactor β γ) z := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.repeat, List.replicate_succ, List.foldr_cons, ih]
  unfold taggedProduct taggedTableProduct
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldr_cons, List.flatMap_cons, List.foldr_append, rep, ih]

/-- Counts are non-negative by type. Check dimensions and total mass before
iterating, so even a malformed count cannot force an unbounded expansion. -/
@[expose] def checkTaggedLookupPolyEq (table queries : SableTaggedLookupTable)
    (mult : List Nat) (β γ : Fp61) : Bool :=
  decide (table.length = mult.length) &&
  decide (mult.sum = queries.length) &&
  checkTaggedPacking (table ++ queries) β &&
  decide (taggedProduct β queries γ = taggedTableProduct β (table.zip mult) γ)

theorem checkTaggedLookupPolyEq_complete (table queries : SableTaggedLookupTable)
    (mult : List Nat) (β γ : Fp61) (shape : table.length = mult.length)
    (packing : checkTaggedPacking (table ++ queries) β = true)
    (perm : queries.Perm (expandTagged table mult)) :
    checkTaggedLookupPolyEq table queries mult β γ = true := by
  have mass := (expand_length table mult shape).symm.trans perm.length_eq.symm
  simp only [checkTaggedLookupPolyEq, Bool.and_eq_true, decide_eq_true_eq, table_eq]
  refine ⟨⟨⟨shape, mass⟩, packing⟩, ?_⟩
  apply perm.foldr_eq' (f := taggedFactor β γ)
  intro x _ y _ z
  unfold taggedFactor
  rw [← (F).mul_assoc, ← (F).mul_assoc, (F).mul_comm _ ((F).ringSub γ (x.pack β))]

private theorem degree_shift {R : Type} (C : Aurora.Prelude.CommRingModel R)
    (a : R) {d : Nat} {p : R → R} (hp : DegreeAtMost C d p) :
    DegreeAtMost C d (fun x => C.add a (p x)) := by
  cases d with
  | zero => exact fun x y => congrArg (C.add a) (hp x y)
  | succ d =>
    obtain ⟨b, q, hq, h⟩ := hp
    refine ⟨C.add a b, q, hq, ?_⟩
    intro x
    dsimp only
    rw [h, C.add_assoc]

private theorem degree_factor {R : Type} (C : Aurora.Prelude.CommRingModel R)
    (b : R) {d : Nat} {p : R → R} (hp : DegreeAtMost C d p) :
    DegreeAtMost C (d+1) (fun x => C.mul (C.ringSub x b) (p x)) := by
  have affine (x a : R) :
      C.mul (C.ringSub x b) a = C.add (C.mul (C.neg b) a) (C.mul a x) := by
    rw [Aurora.Prelude.CommRingModel.ringSub, C.add_comm, C.right_distrib, C.mul_comm x a]
  induction d generalizing p with
  | zero =>
    refine ⟨C.mul (C.neg b) (p C.zero), fun _ => p C.zero, fun _ _ => rfl, ?_⟩
    intro x
    dsimp only
    rw [hp x C.zero, affine]
  | succ d ih =>
    obtain ⟨a, q, hq, eq⟩ := hp
    refine ⟨C.mul (C.neg b) a, fun x => C.add a (C.mul (C.ringSub x b) (q x)),
      degree_shift C a (ih hq), ?_⟩
    intro x
    dsimp only
    rw [eq, C.left_distrib, affine x a, ← C.mul_assoc _ (q x), C.right_distrib, C.add_assoc]

private theorem taggedProduct_cons (β γ : Fp61) (r : SableTaggedRow)
    (rs : SableTaggedLookupTable) :
    taggedProduct β (r :: rs) γ =
      (F).mul ((F).ringSub γ (r.pack β)) (taggedProduct β rs γ) := rfl

theorem taggedProduct_degree (β : Fp61) (rs : SableTaggedLookupTable) :
    DegreeAtMost F rs.length (taggedProduct β rs) := by
  induction rs with
  | nil =>
    rw [List.length_nil, DegreeAtMost]
    intro x y
    simp only [taggedProduct, List.foldr_nil]
  | cons r rs ih =>
    rw [List.length_cons, show taggedProduct β (r :: rs) =
      fun γ => (F).mul ((F).ringSub γ (r.pack β)) (taggedProduct β rs γ)
        from funext (fun γ => taggedProduct_cons β γ r rs)]
    exact degree_factor F (r.pack β) ih

theorem taggedProduct_roots (β γ : Fp61) (rs : SableTaggedLookupTable) :
    taggedProduct β rs γ = (F).zero ↔ ∃ r ∈ rs, γ = r.pack β := by
  induction rs with
  | nil =>
    constructor
    · exact fun h => False.elim ((show Fp61.one ≠ Fp61.zero by decide) h)
    · rintro ⟨_, hm, _⟩
      contradiction
  | cons r rs ih =>
    rw [taggedProduct_cons]
    constructor
    · intro h
      by_cases he : (F).ringSub γ (r.pack β) = (F).zero
      · exact ⟨r, List.mem_cons_self, ((F).neg_unique he).trans ((F).neg_neg _)⟩
      have hz : taggedProduct β rs γ = (F).zero := by
        by_cases hz : taggedProduct β rs γ = (F).zero
        · exact hz
        · exact False.elim (fp61_mul_ne_zero he hz h)
      obtain ⟨q, hq, e⟩ := ih.mp hz
      exact ⟨q, List.mem_cons_of_mem _ hq, e⟩
    · rintro ⟨q, hq, e⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · rw [e, (F).ringSub_self, (F).zero_mul]
      · rw [ih.mpr ⟨q,hq,e⟩, (F).mul_zero]

/-- For any fixed trace, counts and packing parameter, a missing row permits
at most Q accepting challenges in any duplicate-free subset of Fp61.
Packing failure, malformed dimensions and bad total counts produce no
accepting challenges. -/
theorem checkTaggedLookupPolyEq_sound (table queries : SableTaggedLookupTable)
    (mult : List Nat) (β : Fp61) (coins : List Fp61) (nd : coins.Nodup)
    {q : SableTaggedRow} (hq : q ∈ queries) (bad : q ∉ table) :
    (coins.filter (checkTaggedLookupPolyEq table queries mult β)).length ≤ queries.length := by
  change (coins.filter (fun γ => checkTaggedLookupPolyEq table queries mult β γ)).length ≤ _
  have empty : (coins.filter fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
  by_cases shape : table.length = mult.length
  · by_cases mass : mult.sum = queries.length
    · by_cases packing : checkTaggedPacking (table ++ queries) β = true
      · let ts := expandTagged table mult
        have len : ts.length = queries.length := (expand_length table mult shape).trans mass
        have deg : DegreeAtMost F queries.length (taggedProduct β ts) :=
          len ▸ taggedProduct_degree β ts
        have ne : taggedProduct β queries ≠ taggedProduct β ts := by
          intro e
          have h0 := (taggedProduct_roots β (q.pack β) queries).mpr ⟨q, hq, rfl⟩
          rw [e] at h0
          obtain ⟨r, hr, eq⟩ := (taggedProduct_roots β (q.pack β) ts).mp h0
          have ht := expand_subset table mult hr
          have same := checkTaggedPacking_inj _ β packing (List.mem_append_right _ hq)
            (List.mem_append_left _ ht) eq
          exact bad (same.symm ▸ ht)
        refine agreement_le F cancel_fp61 (taggedProduct_degree β queries) deg ne _
          (nd.filter _) ?_
        intro γ h
        have ok := (List.mem_filter.mp h).2
        rw [checkTaggedLookupPolyEq, Bool.and_eq_true, decide_eq_true_eq, table_eq] at ok
        exact ok.2
      · simp [checkTaggedLookupPolyEq, packing, empty]
    · simp [checkTaggedLookupPolyEq, mass, empty]
  · simp [checkTaggedLookupPolyEq, shape, empty]

/-- Checking at more distinct points than the degree removes the γ error. -/
theorem checkTaggedLookupPolyEq_exact (table queries : SableTaggedLookupTable)
    (mult : List Nat) (β : Fp61) (coins : List Fp61) (nd : coins.Nodup)
    (size : queries.length < coins.length)
    (ok : coins.all (checkTaggedLookupPolyEq table queries mult β) = true) :
    queries ⊆ table := by
  intro q hq
  by_cases h : q ∈ table
  · exact h
  · have err := checkTaggedLookupPolyEq_sound table queries mult β coins nd hq h
    rw [List.filter_eq_self.mpr (List.all_eq_true.mp ok)] at err
    exact False.elim ((Nat.not_le_of_gt size) err)

theorem taggedLookup_witness :
    let a : SableTaggedRow := ⟨1, -1, 2, 0, 0, 0, 0⟩
    let b : SableTaggedRow := ⟨1, -1, 3, 0, 0, 0, 0⟩
    let β := Fp61.ofNat 7
    let γ := Fp61.ofNat 11
    checkTaggedLookupPolyEq [a,b] [b,a,a] [2,1] β γ = true ∧
    checkTaggedLookupPolyEq [a,b] [b,a,a] [1,2] β γ = false ∧
    checkTaggedLookupPolyEq [a] [b] [1] Fp61.zero γ = false ∧
    checkTaggedLookupPolyEq [a] [b] [1] β γ = false ∧
    checkTaggedLookupPolyEq [a] [a] [2] β γ = false := by
  decide

/-- A shared root really can pass a false query multiset. This fixture
exercises the bad-event bound with one accepting challenge. -/
theorem taggedLookup_bad_root_witness :
    let a : SableTaggedRow := ⟨2, 0, 8, 0, 0, 0, 0⟩
    let b : SableTaggedRow := ⟨2, 1, 9, 0, 0, 0, 0⟩
    let β := Fp61.ofNat 17
    let coins := [a.pack β, b.pack β, Fp61.zero]
    coins.Nodup ∧ b ∉ [a] ∧
      coins.filter (checkTaggedLookupPolyEq [a] [a,b] [2] β) = [a.pack β] := by
  decide

/-- Concrete calls to both directions. A wrong last column makes a
different key even when every earlier coefficient agrees. -/
theorem taggedLookup_certified_witness :
    let a : SableTaggedRow := ⟨3, 1, -2, 0, 0, 0, 1⟩
    let b : SableTaggedRow := ⟨3, 1, -2, 0, 0, 0, 2⟩
    let β := Fp61.ofNat 3
    let coins := [a.pack β, b.pack β]
    checkTaggedLookupPolyEq [a,b] [a] [1,0] β Fp61.zero = true ∧
    [a] ⊆ [a,b] ∧
    (coins.filter (checkTaggedLookupPolyEq [a] [b] [1] β)).length ≤ [b].length ∧
    a.pack β ≠ b.pack β ∧
    ∀ q ∈ [a,b], q.pack β = b.pack β → q = b := by
  intro a b β coins
  refine ⟨checkTaggedLookupPolyEq_complete _ _ _ _ _ rfl (by decide) (List.Perm.refl [a]),
    checkTaggedLookupPolyEq_exact _ _ [1,0] β coins (by decide) (by decide) (by decide),
    checkTaggedLookupPolyEq_sound _ _ _ _ _ (by decide) (q := b) List.mem_cons_self
      (by decide), ?_⟩
  have h : checkTaggedPacking [a,b] β = true := by decide
  have read := packed_columns_iff [a,b] β h (a := a) (b := b) (by decide) (by decide)
  have ne : a.col6 ≠ b.col6 := by decide
  refine ⟨fun eq => ne (read.mp eq).2.2.2.2.2.2, ?_⟩
  exact fun q hq => checkTaggedPacking_inj [a,b] β h hq (by decide)

/-! ## Post-commit fractional lookup reduction

Both sides commit the pointwise quotients *after* β, γ. The verifier
checks their totals and runs two product sumchecks on the pointwise
equations times an equality basis. Moving the basis onto the quotient
keeps each round quadratic. The final opening against a product of
two equality bases is still a rank-one functional. No denominator
inversion, table, multiplicity vector, or query scan occurs here.
-/

open Aurora.Proof.QromDuplex Aurora.Proof.MBP Aurora.Proof.JaggedLayout
open Aurora.Proof.ProvableCircuit
open Aurora.Prelude (Digest384)

abbrev LogUpPerm := PermState25 → PermState25

@[expose] section
structure LogUpStatement where
  contextRoot : Digest384
  tableRoot : Digest384
  queryRoot : Digest384
  multRoot : Digest384
  tableBits : Nat
  queryBits : Nat

structure LogUpProof where
  queryQuot : Digest384
  tableQuot : Digest384
  queryMsgs : List (Fp61 × Fp61)
  tableMsgs : List (Fp61 × Fp61)

/-- Authenticated evaluation interface. A total is the contraction
against all ones. A weighted opening contracts against eq(τ)·eq(r).
The row opening returns the MLE of γ minus the packed row. -/
structure LogUpOracle where
  total : Digest384 → Nat → Fp61
  scalar : {n : Nat} → Digest384 → (Fin n → Fp61) → Fp61
  weighted : {n : Nat} → Digest384 → (Fin n → Fp61) → (Fin n → Fp61) → Fp61
  denominator : {n : Nat} → Digest384 → Fp61 → Fp61 → (Fin n → Fp61) → Fp61

structure LogUpDomain (n : Nat) where
  rows : Table SableTaggedRow n
  numer : Table Fp61 n
  quotient : Table Fp61 n
end

namespace LogUp

@[expose] def frame (perm : LogUpPerm) (s : WordDuplexState)
    (tag : UInt64) (payload : List UInt64) : WordDuplexState :=
  runDuplex perm s (.absorb tag :: (payload.map DuplexOp.absorb ++ [.squeeze]))

@[expose] def lanes (d : Digest384) := List.ofFn (ofDigest384 d)

/-- Reduce three words per field challenge, keeping the modulo bias
below 2⁻¹³¹ in total variation for independent uniform words. -/
@[expose] def sample (s : WordDuplexState) (hi : Bool) : Fp61 :=
  let d := squeezeDigest384 s.permState
  let a := if hi then d 3 else d 0
  let b := if hi then d 4 else d 1
  let c := if hi then d 5 else d 2
  Fp61.ofNat (a.toNat + 2^64 * (b.toNat + 2^64 * c.toNat))

@[expose] def initial (perm : LogUpPerm) (s : LogUpStatement) : WordDuplexState :=
  frame perm initDuplexState 0x4c4f47555001
    ([UInt64.ofNat s.tableBits, UInt64.ofNat s.queryBits] ++ lanes s.contextRoot ++
      lanes s.tableRoot ++ lanes s.queryRoot ++ lanes s.multRoot)

@[expose] def draw (perm : LogUpPerm) : Nat → WordDuplexState → List Fp61 × WordDuplexState
  | 0, st => ([], st)
  | n+1, st =>
    let u := frame perm st 0x4c4f47555003 []
    let rest := draw perm n u
    (sample u false :: rest.1, rest.2)

@[expose] def replay (perm : LogUpPerm) : List (Fp61 × Fp61) → WordDuplexState → Transcript Fp61
  | [], _ => []
  | msg :: msgs, st =>
    let u := frame perm st 0x4c4f47555004 (Fp61.encodeWords msg.1 ++ Fp61.encodeWords msg.2)
    (msg, sample u false) :: replay perm msgs u

@[expose] section
structure Coins (n : Nat) where
  β : Fp61
  γ : Fp61
  tau : List Fp61
  rounds : Transcript Fp61
end

@[expose] def coins (perm : LogUpPerm) (s : LogUpStatement) (p : LogUpProof)
    (table : Bool) : Coins (if table then s.tableBits else s.queryBits) :=
  let v := initial perm s
  let st := frame perm v 0x4c4f47555002
    (lanes p.queryQuot ++ lanes p.tableQuot ++ [if table then 1 else 0])
  let t := draw perm (if table then s.tableBits else s.queryBits) st
  ⟨sample v false, sample v true, t.1,
    replay perm (if table then p.tableMsgs else p.queryMsgs) t.2⟩

variable {n : Nat}

@[expose] def Coins.τ (c : Coins n) : Fin n → Fp61 := tauPoint F c.tau

@[expose] def check (o : LogUpOracle) (c : Coins n) (rows quot : Digest384)
    (num : Option Digest384) : Bool :=
  let v := num.elim (F).one (fun d => o.scalar d c.τ)
  checkProduct F v (o.denominator rows c.β c.γ (n := n)) c.rounds
    (o.weighted quot c.τ (point F c.rounds))

@[expose] def denom (d : LogUpDomain n) (β γ : Fp61) : Table Fp61 n :=
  fun i => (F).ringSub γ ((d.rows i).pack β)

@[expose] def scaled (d : LogUpDomain n) (τ : Fin n → Fp61) : Table Fp61 n :=
  fun i => (F).mul (eqBasis F τ i) (d.quotient i)

/-- Only the actual openings used by the verifier require binding. -/
@[expose] def Bound (o : LogUpOracle) (c : Coins n) (rows quot : Digest384)
    (num : Option Digest384) (d : LogUpDomain n) : Prop :=
  let r : Fin n → Fp61 := point F c.rounds
  o.total quot n = cubeSum1 F d.quotient ∧
  o.weighted quot c.τ r = mle F (scaled d c.τ) r ∧
  o.denominator rows c.β c.γ r = mle F (denom d c.β c.γ) r ∧
  (match num with
   | none => d.numer = (fun _ => (F).one)
   | some k => o.scalar k c.τ = mle F d.numer c.τ)

@[expose] def defect (d : LogUpDomain n) (β γ : Fp61) : Table Fp61 n :=
  fun i => (F).ringSub ((F).mul (d.quotient i) (denom d β γ i)) (d.numer i)

/-- A false weighted sum surviving its quadratic rounds, or a nonzero
residual table vanishing under the equality challenge. -/
@[expose] def Bad (c : Coins n) (d : LogUpDomain n) : Prop :=
  let f := scaled d c.τ
  let g := denom d c.β c.γ
  let v := mle F d.numer c.τ
  (productSum F f g ≠ v ∧
    checkProduct F v (mle F g) c.rounds (mle F f (point F c.rounds)) = true) ∨
  ((∃ i, defect d c.β c.γ i ≠ (F).zero) ∧ mle F (defect d c.β c.γ) c.τ = (F).zero)

private theorem ones (r : Fin n → Fp61) :
    mle F (fun _ => (F).one) r = (F).one := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← consFin_eta r, ← mle_bindFirst]
    have eq : bindFirst F (m := n) (fun _ => (F).one) (headFin r) = fun _ => (F).one := by
      funext i
      simp only [bindFirst, Aurora.Prelude.CommRingModel.eq1, (F).mul_one,
        (F).add_assoc, (F).add_left_neg, (F).add_zero]
    rw [eq, ih]

theorem defect_eq (d : LogUpDomain n) (c : Coins n) :
    mle F (defect d c.β c.γ) c.τ =
      (F).ringSub (productSum F (scaled d c.τ) (denom d c.β c.γ)) (mle F d.numer c.τ) := by
  have neg (m : Nat) (f : Table Fp61 m) :
      cubeSum1 F (fun i => (F).neg (f i)) = (F).neg (cubeSum1 F f) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [cubeSum1, cubeSum1, ih, ih, (F).ringNeg_add_distrib]
  simp only [mle_eq_cubeSum1, productSum, scaled, defect, Aurora.Prelude.CommRingModel.ringSub,
    (F).left_distrib, (F).ringMul_neg_right, (F).mul_assoc, cube_add, neg]

/-- The check after substituting the actual openings. -/
@[expose] def opened (c : Coins n) (d : LogUpDomain n) : Bool :=
  checkProduct F (mle F d.numer c.τ) (mle F (denom d c.β c.γ)) c.rounds
    (mle F (scaled d c.τ) (point F c.rounds))

theorem opened_of_check (o : LogUpOracle) (c : Coins n) (rows quot : Digest384)
    (num : Option Digest384) (d : LogUpDomain n) (h : Bound o c rows quot num d)
    (ok : check o c rows quot num = true) :
    opened c d = true := by
  obtain ⟨_, hw, hd, hn⟩ := h
  have eq : num.elim (F).one (fun k => o.scalar k c.τ) = mle F d.numer c.τ := by
    cases num with
    | some k => exact hn
    | none =>
      change d.numer = _ at hn
      change (F).one = _
      rw [hn, ones]
  simp only [check, eq, checkProduct, decide_eq_true_eq, hw, hd] at ok
  exact decide_eq_true ok

theorem check_sound (o : LogUpOracle) (c : Coins n) (rows quot : Digest384)
    (num : Option Digest384) (d : LogUpDomain n) (h : Bound o c rows quot num d)
    (ok : check o c rows quot num = true) :
    (∀ i, (F).mul (d.quotient i) (denom d c.β c.γ i) = d.numer i) ∨ Bad c d := by
  have openedOK := opened_of_check o c rows quot num d h ok
  by_cases e : productSum F (scaled d c.τ) (denom d c.β c.γ) = mle F d.numer c.τ
  · have z := defect_eq d c
    rw [e, (F).ringSub_self] at z
    by_cases ex : ∃ i, defect d c.β c.γ i ≠ (F).zero
    · exact .inr (.inr ⟨ex, z⟩)
    · left
      intro i
      have h0 : defect d c.β c.γ i = (F).zero :=
        Decidable.of_not_not (fun ne => ex ⟨i, ne⟩)
      exact ((F).neg_unique h0).trans ((F).neg_neg _)
  · exact .inr (.inl ⟨e, openedOK⟩)

end LogUp

@[expose] def verifyLogUp (perm : LogUpPerm) (o : LogUpOracle) (s : LogUpStatement)
    (p : LogUpProof) : Bool :=
  decide (s.queryBits ≤ 60 ∧ s.tableBits ≤ 60 ∧
    p.queryMsgs.length = s.queryBits ∧ p.tableMsgs.length = s.tableBits) &&
  decide (o.total p.queryQuot s.queryBits = o.total p.tableQuot s.tableBits) &&
  LogUp.check o (LogUp.coins perm s p false) s.queryRoot p.queryQuot none &&
  LogUp.check o (LogUp.coins perm s p true) s.tableRoot p.tableQuot (some s.multRoot)

@[expose] def LogUpBound (perm : LogUpPerm) (o : LogUpOracle) (s : LogUpStatement)
    (p : LogUpProof) (q : LogUpDomain s.queryBits) (t : LogUpDomain s.tableBits) : Prop :=
  LogUp.Bound o (LogUp.coins perm s p false) s.queryRoot p.queryQuot none q ∧
  LogUp.Bound o (LogUp.coins perm s p true) s.tableRoot p.tableQuot (some s.multRoot) t


namespace LogUp

variable {n m : Nat}

@[expose] def flatten : {k : Nat} → Table SableTaggedRow k → List SableTaggedRow
  | 0, f => [f emptyFinVec]
  | k+1, f => flatten (k := k) (fun i => f (consFin false i)) ++
    flatten (k := k) (fun i => f (consFin true i))

theorem mem_flatten (f : Table SableTaggedRow n) (i : Fin n → Bool) : f i ∈ flatten f := by
  induction n with
  | zero =>
    rw [show i = emptyFinVec from funext (fun j => Fin.elim0 j)]
    exact List.mem_cons_self
  | succ n ih =>
    rw [flatten, ← consFin_eta i]
    cases headFin i
    · exact List.mem_append_left _ (ih _ (tailFin i))
    · exact List.mem_append_right _ (ih _ (tailFin i))

theorem flatten_length (f : Table SableTaggedRow n) : (flatten f).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [flatten, List.length_append, ih, ih, Nat.pow_succ, Nat.mul_two]

/-- Keep just one occurrence of a distinguished missing row. All other
rows can be repeated. This avoids cancellation at a repeated pole. -/
@[expose] def others (q : LogUpDomain n) (t : LogUpDomain m) (a : SableTaggedRow) :=
  (flatten q.rows ++ flatten t.rows).filter (fun b => decide (a ≠ b))

private theorem support_mem (a b : SableTaggedRow) (ls : List SableTaggedRow)
    (h : b ∈ ls) : b ∈ a :: ls.filter (fun b => decide (a ≠ b)) := by
  by_cases e : a = b
  · exact e ▸ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h, decide_eq_true e⟩)

@[expose] def cleared (d : LogUpDomain n) (s : List SableTaggedRow) (β γ : Fp61) :=
  cubeSum1 F (fun i => (F).mul (d.numer i) (taggedProduct β (s.erase (d.rows i)) γ))

private theorem clear_eq (d : LogUpDomain n) (s : List SableTaggedRow) (β γ : Fp61)
    (hs : ∀ i, d.rows i ∈ s)
    (h : ∀ i, (F).mul (d.quotient i) (denom d β γ i) = d.numer i) :
    cleared d s β γ = (F).mul (cubeSum1 F d.quotient) (taggedProduct β s γ) := by
  rw [cleared, ← cube_mul]
  apply congrArg (cubeSum1 F)
  funext i
  have fac : taggedProduct β s γ = taggedProduct β (d.rows i :: s.erase (d.rows i)) γ := by
    apply (List.perm_cons_erase (hs i)).foldr_eq' (f := taggedFactor β γ)
    intro x _ y _ z
    unfold taggedFactor
    rw [← (F).mul_assoc, ← (F).mul_assoc, (F).mul_comm _ ((F).ringSub γ (x.pack β))]
  rw [fac, taggedProduct_cons, ← h, (F).mul_assoc]
  rfl

private theorem degree_times {k : Nat} {p : Fp61 → Fp61} (c : Fp61)
    (hp : DegreeAtMost F k p) : DegreeAtMost F k (fun x => (F).mul c (p x)) := by
  induction k generalizing p with
  | zero => exact fun x y => congrArg ((F).mul c) (hp x y)
  | succ k ih =>
    obtain ⟨a, q, hq, eq⟩ := hp
    exact ⟨(F).mul c a, _, ih hq, fun x => by
      dsimp only
      rw [eq, (F).left_distrib, (F).mul_assoc]⟩

private theorem degree_plus {k : Nat} {p q : Fp61 → Fp61}
    (hp : DegreeAtMost F k p) (hq : DegreeAtMost F k q) :
    DegreeAtMost F k (fun x => (F).add (p x) (q x)) := by
  induction k generalizing p q with
  | zero => exact fun x y => by dsimp only; rw [hp x y, hq x y]
  | succ k ih =>
    obtain ⟨a, p', hp', ep⟩ := hp
    obtain ⟨b, q', hq', eq⟩ := hq
    exact ⟨(F).add a b, _, ih hp' hq', fun x => by
      dsimp only
      rw [ep, eq, (F).right_distrib, (F).add_four_interchange]⟩

private theorem degree_sum {k : Nat} (f : (Fin n → Bool) → Fp61 → Fp61)
    (h : ∀ i, DegreeAtMost F k (f i)) :
    DegreeAtMost F k (fun x => cubeSum1 F (fun i => f i x)) := by
  induction n with
  | zero => exact h emptyFinVec
  | succ n ih =>
    exact degree_plus (ih (fun i => f (consFin false i)) (fun i => h _))
      (ih (fun i => f (consFin true i)) (fun i => h _))

private theorem cleared_degree (d : LogUpDomain n) (s : List SableTaggedRow) (β : Fp61)
    (hs : ∀ i, d.rows i ∈ s) : DegreeAtMost F (s.length-1) (cleared d s β) := by
  apply degree_sum (fun i x => (F).mul (d.numer i) (taggedProduct β (s.erase (d.rows i)) x))
  intro i
  apply degree_times
  rw [← List.length_erase_of_mem (hs i)]
  exact taggedProduct_degree _ _

/-- The exceptional γ values have at most Q + T elements, for fixed
commitments and β. No condition on the two quotient vectors is used. -/
theorem gamma_bound (q : LogUpDomain n) (t : LogUpDomain m) (a : SableTaggedRow)
    (β : Fp61) (coins : List Fp61) (nd : coins.Nodup)
    (hne : cleared q (a :: others q t a) β ≠ cleared t (a :: others q t a) β) :
    (coins.filter fun γ => decide (cleared q (a :: others q t a) β γ =
      cleared t (a :: others q t a) β γ)).length ≤ 2^n + 2^m := by
  have l : (others q t a).length ≤ 2^n + 2^m := by
    unfold others
    refine Nat.le_trans (List.length_filter_le _ _) ?_
    rw [List.length_append, flatten_length, flatten_length]
    exact Nat.le_refl _
  apply Nat.le_trans _ l
  exact agreement_le F cancel_fp61
    (cleared_degree q (a :: others q t a) β (fun i =>
      support_mem a _ _ (List.mem_append_left _ (mem_flatten _ i))))
    (cleared_degree t (a :: others q t a) β (fun i =>
      support_mem a _ _ (List.mem_append_right _ (mem_flatten _ i)))) hne _
    (nd.filter _) (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

private theorem count_hits (f : Table SableTaggedRow n) (a : SableTaggedRow) (v : Fp61) :
    ∃ k ≤ 2^n, (∀ i, a = f i → 0 < k) ∧
      cubeSum1 F (fun i => if a = f i then v else (F).zero) = (F).mul (Fp61.ofNat k) v := by
  induction n with
  | zero =>
    by_cases e : a = f emptyFinVec
    · refine ⟨1, Nat.le_refl _, fun _ _ => Nat.zero_lt_one, ?_⟩
      rw [cubeSum1, ite_eq_left e]
      exact ((F).one_mul _).symm
    · refine ⟨0, Nat.zero_le _, fun i h => ?_, ?_⟩
      · rw [show i = emptyFinVec from funext fun j => Fin.elim0 j] at h
        exact False.elim (e h)
      · rw [cubeSum1, ite_eq_right e]
        exact ((F).zero_mul _).symm
  | succ n ih =>
    obtain ⟨k, lk, pk, ek⟩ := ih (fun i => f (consFin false i))
    obtain ⟨l, ll, pl, el⟩ := ih (fun i => f (consFin true i))
    refine ⟨k+l, by rw [Nat.pow_succ, Nat.mul_two]; exact Nat.add_le_add lk ll, ?_, ?_⟩
    · intro i h
      rw [← consFin_eta i] at h
      cases he : headFin i with
      | false => rw [he] at h; exact Nat.lt_of_lt_of_le (pk _ h) (Nat.le_add_right _ _)
      | true => rw [he] at h; exact Nat.lt_of_lt_of_le (pl _ h) (Nat.le_add_left _ _)
    · have add : Fp61.ofNat (k+l) = (F).add (Fp61.ofNat k) (Fp61.ofNat l) :=
        ModRing.mk_eq (Nat.add_mod k l fp61Mod)
      rw [cubeSum1, ek, el, add, (F).right_distrib]

private theorem pole_ne (q : LogUpDomain n) (t : LogUpDomain m) (i : Fin n → Bool)
    (β : Fp61) (small : n ≤ 60) (one : q.numer = fun _ => (F).one)
    (missing : ∀ j, q.rows i ≠ t.rows j)
    (sep : ∀ b ∈ others q t (q.rows i), (q.rows i).pack β ≠ b.pack β) :
    cleared q (q.rows i :: others q t (q.rows i)) β ≠
      cleared t (q.rows i :: others q t (q.rows i)) β := by
  let a := q.rows i
  let os := others q t a
  let v := taggedProduct β os (a.pack β)
  have nv : v ≠ (F).zero := by
    intro e
    obtain ⟨b, hb, eq⟩ := (taggedProduct_roots β _ os).mp e
    exact sep b hb eq
  have vanish (b : SableTaggedRow) (h : a ≠ b) :
      taggedProduct β ((a :: os).erase b) (a.pack β) = (F).zero :=
    (taggedProduct_roots _ _ _).mpr ⟨a, (List.mem_erase_of_ne h).mpr List.mem_cons_self, rfl⟩
  have eq : (fun j => (F).mul (q.numer j)
        (taggedProduct β ((a :: os).erase (q.rows j)) (a.pack β))) =
      fun j => if a = q.rows j then v else (F).zero := by
    funext j
    rw [one, (F).one_mul]
    split
    · rename_i e; rw [← e, List.erase_cons_head]
    · exact vanish _ ‹_›
  have et : (fun j => (F).mul (t.numer j)
        (taggedProduct β ((a :: os).erase (t.rows j)) (a.pack β))) = fun _ => (F).zero := by
    funext j
    rw [vanish _ (missing j), (F).mul_zero]
  have zeros (k : Nat) : cubeSum1 F (fun _ : Fin k → Bool => (F).zero) = (F).zero := by
    induction k with
    | zero => rfl
    | succ k ih => rw [cubeSum1, ih, (F).add_zero]
  obtain ⟨k, hk, pos, e⟩ := count_hits q.rows a v
  have lt : k < fp61Mod := Nat.lt_of_le_of_lt
    (Nat.le_trans hk (Nat.pow_le_pow_right (by decide : 0 < 2) small)) (by decide)
  have nz : Fp61.ofNat k ≠ (F).zero := by
    intro h
    have h' : k % fp61Mod = 0 := congrArg ModRing.val h
    rw [Nat.mod_eq_of_lt lt] at h'
    exact Nat.ne_of_gt (pos i rfl) h'
  intro bad
  have hit := congrFun bad (a.pack β)
  change cleared q (a :: os) β (a.pack β) = cleared t (a :: os) β (a.pack β) at hit
  rw [cleared, cleared, eq, et, zeros, e] at hit
  exact fp61_mul_ne_zero nz nv hit

/-- For each fixed missing key, acceptance requires either a β
collision with that key, or a root of a nontrivial cleared identity.
The index can be chosen before any challenge or quotient is known. -/
@[expose] def PoleBad (q : LogUpDomain n) (t : LogUpDomain m) (β γ : Fp61) : Prop :=
  (∃ i, ∀ j, q.rows i ≠ t.rows j) ∧
  ∀ i, (∀ j, q.rows i ≠ t.rows j) →
    let a := q.rows i
    let os := others q t a
    (∃ b ∈ os, a.pack β = b.pack β) ∨
    (cleared q (a :: os) β ≠ cleared t (a :: os) β ∧
     cleared q (a :: os) β γ = cleared t (a :: os) β γ)

end LogUp

@[expose] def LogUpBad (perm : LogUpPerm) (s : LogUpStatement)
    (p : LogUpProof) (q : LogUpDomain s.queryBits) (t : LogUpDomain s.tableBits) : Prop :=
  let cq := LogUp.coins perm s p false
  LogUp.Bad cq q ∨ LogUp.Bad (LogUp.coins perm s p true) t ∨ LogUp.PoleBad q t cq.β cq.γ

open LogUp in
theorem LogUp.fractions_sound {n m : Nat} (q : LogUpDomain n) (t : LogUpDomain m)
    (β γ : Fp61) (small : n ≤ 60) (one : q.numer = fun _ => (F).one)
    (eq : cubeSum1 F q.quotient = cubeSum1 F t.quotient)
    (hq : ∀ i, (F).mul (q.quotient i) (denom q β γ i) = q.numer i)
    (ht : ∀ i, (F).mul (t.quotient i) (denom t β γ i) = t.numer i) :
    (∀ i, ∃ j, q.rows i = t.rows j) ∨ PoleBad q t β γ := by
  by_cases missed : ∃ i, ∀ j, q.rows i ≠ t.rows j
  · right
    refine ⟨missed, ?_⟩
    intro i missing
    let a := q.rows i
    let os := others q t a
    by_cases collision : ∃ b ∈ os, a.pack β = b.pack β
    · exact .inl collision
    refine .inr ⟨pole_ne q t i β small one missing
      (fun b hb eq => collision ⟨b, hb, eq⟩), ?_⟩
    exact (clear_eq q (a :: os) β γ (fun j =>
      support_mem a _ _ (List.mem_append_left _ (mem_flatten _ j))) hq).trans
      ((congrArg (fun z => (F).mul z (taggedProduct β (a :: os) γ)) eq).trans
        (clear_eq t (a :: os) β γ (fun j =>
          support_mem a _ _ (List.mem_append_right _ (mem_flatten _ j))) ht).symm)
  · left
    intro i
    by_cases found : ∃ j, q.rows i = t.rows j
    · exact found
    · exact False.elim (missed ⟨i, fun j e => found ⟨j, e⟩⟩)

open LogUp in
theorem verifyLogUp_sound (perm : LogUpPerm) (o : LogUpOracle) (s : LogUpStatement)
    (p : LogUpProof) (q : LogUpDomain s.queryBits) (t : LogUpDomain s.tableBits)
    (binding : LogUpBound perm o s p q t) (ok : verifyLogUp perm o s p = true) :
    (∀ i, ∃ j, q.rows i = t.rows j) ∨ LogUpBad perm s p q t := by
  simp only [verifyLogUp, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨size, totals⟩, queries⟩, table⟩ := ok
  rcases check_sound _ _ _ _ _ _ binding.1 queries with hq | bad
  · rcases check_sound _ _ _ _ _ _ binding.2 table with ht | bad
    · let c := coins perm s p false
      exact (fractions_sound q t c.β c.γ size.1 binding.1.2.2.2
        (binding.1.1.symm.trans (totals.trans binding.2.1)) hq ht).imp_right
          (fun bad => .inr (.inr bad))
    · exact .inr (.inr (.inl bad))
  · exact .inr (.inl bad)

namespace LogUp

open Aurora.Proof.PresSquares

private theorem packing_degree (a : SableTaggedRow) : DegreeAtMost F 6 a.pack := by
  have step {d : Nat} (z : Int) {p : Fp61 → Fp61} (hp : DegreeAtMost F d p) :
      DegreeAtMost F (d+1) (fun x => (F).add (toFp61Signed z) ((F).mul x (p x))) :=
    ⟨_, p, hp, fun x => congrArg ((F).add _) ((F).mul_comm _ _)⟩
  exact step a.tag.val (step a.col1 (step a.col2 (step a.col3 (step a.col4
    (step a.col5 (p := fun _ => toFp61Signed a.col6) (d := 0) (fun _ _ => rfl))))))

private theorem count_or (p q : Fp61 → Bool) (xs : List Fp61) :
    (xs.filter fun x => p x || q x).length ≤ (xs.filter p).length + (xs.filter q).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;>
      simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons,
        Bool.false_or, Bool.true_or] <;> omega

/-- Only distinct packing *polynomials* can be separated. This condition
is essential for integer inputs that could differ by a field modulus.
It is a property of the committed support, independent of β and γ. -/
theorem beta_bound (a : SableTaggedRow) (os : List SableTaggedRow)
    (inj : ∀ b ∈ os, a.pack ≠ b.pack) (xs : List Fp61) (nd : xs.Nodup) :
    (xs.filter fun β => os.any (fun b => decide (a.pack β = b.pack β))).length ≤ 6 * os.length := by
  induction os with
  | nil => simp
  | cons b bs ih =>
    simp only [List.any_cons, List.length_cons, Nat.mul_succ, Nat.add_comm (6 * bs.length) 6]
    apply Nat.le_trans (count_or _ _ _)
    exact Nat.add_le_add (agreement_le F cancel_fp61 (packing_degree a) (packing_degree b)
      (inj b List.mem_cons_self) _ (nd.filter _)
      (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2))
      (ih (fun y hy => inj y (List.mem_cons_of_mem b hy)))

/-- Count any subset of the packing or cleared-identity event on
independent β and γ draws. The missing key is fixed by the committed
rows alone, even for an adaptive sender choosing quotients later. -/
theorem pole_bound {n m : Nat} (q : LogUpDomain n) (t : LogUpDomain m)
    (small : n ≤ 60) (one : q.numer = fun _ => (F).one)
    (inj : ∀ i, ∀ b ∈ others q t (q.rows i), (q.rows i).pack ≠ b.pack)
    (xs : List Fp61) (nd : xs.Nodup) (test : Fp61 → Fp61 → Bool)
    (inside : ∀ β γ, test β γ = true → PoleBad q t β γ) :
    countPairs xs xs test * xs.length ≤
      (6 * (2^n + 2^m) + (2^n + 2^m)) * (xs.length * xs.length) := by
  by_cases miss : ∃ i, ∀ j, q.rows i ≠ t.rows j
  · obtain ⟨i, hi⟩ := miss
    let a := q.rows i
    let os := others q t a
    have size : os.length ≤ 2^n + 2^m := by
      refine Nat.le_trans (List.length_filter_le _ _) ?_
      rw [List.length_append, flatten_length, flatten_length]
      exact Nat.le_refl _
    refine conditional_count_rows xs xs
      (fun β => os.any fun b => decide (a.pack β = b.pack β)) test _ _ _
      (Nat.mul_le_mul_right _ (Nat.le_trans (beta_bound a os (inj i) xs nd)
        (Nat.mul_le_mul_left _ size))) ?_
    intro β _ clean
    have sep : ∀ b ∈ os, a.pack β ≠ b.pack β := by
      intro b hb eq
      exact Bool.noConfusion (clean.symm.trans
        (List.any_eq_true.mpr ⟨b, hb, decide_eq_true eq⟩))
    apply Nat.mul_le_mul_right
    apply Nat.le_trans _ size
    refine agreement_le F cancel_fp61
      (cleared_degree q (a :: os) β (fun j =>
        support_mem a _ _ (List.mem_append_left _ (mem_flatten _ j))))
      (cleared_degree t (a :: os) β (fun j =>
        support_mem a _ _ (List.mem_append_right _ (mem_flatten _ j))))
      (pole_ne q t i β small one hi sep) _ (nd.filter _) ?_
    intro γ h
    rcases (inside β γ (List.mem_filter.mp h).2).2 i hi with ⟨b, hb, e⟩ | ⟨_, e⟩
    · exact False.elim (sep b hb e)
    · exact e
  · have empty (β : Fp61) : xs.filter (test β) = [] :=
      List.filter_eq_nil_iff.mpr (fun γ _ h => miss (inside β γ h).1)
    unfold countPairs
    rw [List.flatMap_eq_nil_iff.mpr (fun β _ => empty β), List.length_nil, Nat.zero_mul]
    exact Nat.zero_le _

/-- The zero-dimensional PCS obligations, before testing any equation. -/
theorem logUpBinding_witness :
    let z : Aurora.Prelude.Digest384 := ⟨0,0,0,0,0,0⟩
    let s : LogUpStatement := ⟨z, z, z, z, 0, 0⟩
    let p : LogUpProof := ⟨z, z, [], []⟩
    let a : SableTaggedRow := ⟨1,1,1,1,1,1,1⟩
    let d : LogUpDomain 0 := ⟨fun _ => a, fun _ => Fp61.one, fun _ => Fp61.zero⟩
    let o : LogUpOracle := ⟨fun _ _ => Fp61.zero, fun _ _ => Fp61.one,
      fun _ _ _ => Fp61.zero, fun _ β γ _ => (F).ringSub γ (a.pack β)⟩
    LogUpBound id o s p d d ∧ LogUp.Bound o (coins id s p false) z z none d := by
  intro z s p a d o
  have h : ∀ (c : Coins 0), Bound o c z z none d ∧ Bound o c z z (some z) d :=
    fun _ => ⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩
  exact ⟨⟨(h _).1, (h _).2⟩, (h _).1⟩

/-- At β = 0 different payloads of the same tag collide. -/
theorem poleBad_witness :
    let q : LogUpDomain 0 := ⟨fun _ => ⟨1,0,0,0,0,0,0⟩, fun _ => Fp61.one, fun _ => Fp61.one⟩
    let t : LogUpDomain 0 := ⟨fun _ => ⟨1,1,0,0,0,0,0⟩, fun _ => Fp61.one, fun _ => Fp61.one⟩
    PoleBad q t Fp61.zero Fp61.zero := by
  intro q t
  exact ⟨⟨emptyFinVec, fun _ => by dsimp only [q,t]; decide⟩,
    fun _ _ => .inl ⟨t.rows emptyFinVec, by dsimp only [q,t]; decide, rfl⟩⟩

end LogUp

end Aurora.Proof.SableMoeBlock
