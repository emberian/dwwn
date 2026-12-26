module
public import Aurora.Exec.WhirStages384
public import Aurora.Proof.Soundcalc

/-!
# Stratified query charge at a power-of-two budget

Fix the old word and the candidate *before* the draw. At a budget of `2^k`
queries the schedule opens `2^j` rows with `j = min k (n+rate)`: one uniform
canonical residue in each of `2^j` equal strata, or every row once the folded
domain is smaller than the budget. The probability that all opened rows agree
is at most the `2^j`-th power of the overall agreement, by the
arithmetic-geometric mean inequality along the binary tree of strata. This
covers unevenly distributed disagreements. A saturated stage reads the whole
word and has no exceptional tape under the same agreement cap, so the charge
`(5/8)^(2^k)` holds at every stage. No distributional assumption is made about
a particular deterministic transcript.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.Scaled384

open Aurora.Proof.Soundcalc

private theorem pair_ordered (x y : Nat) (h : x ≤ y) :
    4*(x*y) ≤ (x+y)^2 := by
  have split (u v : Nat) : (u+v)^2 = u^2 + 2*u*v + v^2 := by
    rw [Nat.pow_two, Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add,
      Nat.mul_comm v u, Nat.two_mul, Nat.add_mul, Nat.add_assoc (u*u)]
    simp only [Nat.add_assoc]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← Nat.add_assoc, ← Nat.two_mul, split, Nat.mul_pow, Nat.mul_add x x k,
    Nat.mul_add 4, Nat.pow_two x, ← Nat.mul_assoc 2 2 x, ← Nat.mul_assoc 4 x k]
  exact Nat.le_add_right _ _

private theorem pair_bound (x y : Nat) : 4*(x*y) ≤ (x+y)^2 := by
  rcases Nat.le_total x y with h | h
  · exact pair_ordered x y h
  · rw [Nat.mul_comm x y, Nat.add_comm x y]
    exact pair_ordered y x h

@[expose] def stratum (block i : Nat) : List Nat :=
  (List.range block).map fun residue => pick block (fun _ => residue) i

theorem stratum_range (block i : Nat) :
    stratum block i = List.range' (i * block) block := by
  rw [stratum, List.range'_eq_map_range]
  apply List.map_congr_left
  intro j hj
  rw [pick, Nat.mod_eq_of_lt (List.mem_range.mp hj)]

private theorem split_at (a b c : Nat) :
    List.range' a (b+c) = List.range' a b ++ List.range' (a+b) c := by
  rw [← List.range'_append (s := a) (m := b) (n := c) (step := 1), Nat.one_mul]

@[expose] def pairs {X Y : Type} (xs : List X) (ys : List Y) :=
  xs.flatMap fun x => ys.map (fun y => (x,y))

private theorem pair_length {X Y : Type} (xs : List X) (ys : List Y) :
    (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => exact (Nat.zero_mul _).symm
  | cons x xs ih =>
    rw [pairs, List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
      Nat.succ_mul, Nat.add_comm, ← ih]
    rfl

@[expose] def both {X Y : Type} (f : X → Bool) (g : Y → Bool) (t : X × Y) :=
  f t.1 && g t.2

private theorem no_hits {X : Type} (xs : List X) : xs.filter (fun _ => false) = [] := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.filter_cons_of_neg Bool.false_ne_true, ih]

private theorem pair_hits {X Y : Type} (xs : List X) (ys : List Y)
    (f : X → Bool) (g : Y → Bool) :
    ((pairs xs ys).filter (both f g)).length =
      (xs.filter f).length * (ys.filter g).length := by
  induction xs with
  | nil => exact (Nat.zero_mul _).symm
  | cons x xs ih =>
    unfold pairs at *
    rw [List.flatMap_cons, List.filter_append, List.length_append, List.filter_map,
      List.length_map, ih, List.filter_cons]
    cases h : f x
    · simp only [Function.comp_def, both, h, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [no_hits, List.length_nil, Nat.zero_add]
    · simp only [Function.comp_def, both, h, Bool.true_and, ↓reduceIte, List.length_cons, Nat.succ_mul]
      exact Nat.add_comm _ _

private theorem mem_pairs {X Y : Type} {x : X} {y : Y} {xs : List X} {ys : List Y}
    (hx : x ∈ xs) (hy : y ∈ ys) : (x,y) ∈ pairs xs ys :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

private theorem pairs_mem {X Y : Type} {t : X × Y} {xs : List X} {ys : List Y}
    (h : t ∈ pairs xs ys) : t.1 ∈ xs ∧ t.2 ∈ ys := by
  obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp h
  obtain ⟨y,hy',rfl⟩ := List.mem_map.mp hy
  exact ⟨hx,hy'⟩

@[expose] def join (t : List Nat × List Nat) : List Nat := t.1 ++ t.2

/-- Every selection of one position from each of `2^k` consecutive strata of
width `block`, the first stratum starting at `off`. Positions are increasing.
This enumeration defines the finite experiment. The receiver never builds it. -/
@[expose] def tapes (block : Nat) : Nat → Nat → List (List Nat)
  | 0, off => (List.range' off block).map fun i => [i]
  | k+1, off => (pairs (tapes block k off) (tapes block k (off + 2^k*block))).map join

theorem tapes_length (block k off : Nat) : (tapes block k off).length = block^(2^k) := by
  induction k generalizing off with
  | zero => rw [tapes, List.length_map, List.length_range', Nat.pow_zero, Nat.pow_one]
  | succ k ih =>
    rw [tapes, List.length_map, pair_length, ih, ih, Nat.pow_succ, Nat.pow_mul, Nat.pow_two]

@[expose] def allHits (agree : Nat → Bool) (t : List Nat) : Bool := t.all agree

private theorem missed (agree : Nat → Bool) (t : List Nat) (no : allHits agree t = false) :
    ∃ i ∈ t, agree i = false := by
  induction t with
  | nil => cases no
  | cons x xs ih =>
    cases hx : agree x with
    | false => exact ⟨x,.head _,hx⟩
    | true =>
      have rest : allHits agree xs = false := by
        simpa only [allHits, List.all_cons, hx, Bool.true_and] using no
      obtain ⟨i,hi,m⟩ := ih rest
      exact ⟨i,.tail _ hi,m⟩

/-- Count the successful tapes in a single pass over each stratum instead of
enumerating the `2^k`-th power sample space. -/
@[expose] def hitTuples (block : Nat) (agree : Nat → Bool) : Nat → Nat → Nat
  | 0, off => ((List.range' off block).filter agree).length
  | k+1, off => hitTuples block agree k off * hitTuples block agree k (off + 2^k * block)

theorem hitTuples_eq_tapes (block k off : Nat) (agree : Nat → Bool) :
    ((tapes block k off).filter (allHits agree)).length = hitTuples block agree k off := by
  induction k generalizing off with
  | zero =>
    have e : (allHits agree ∘ fun i : Nat => [i]) = agree := by
      funext i
      simp only [Function.comp_def, allHits, List.all_cons, List.all_nil, Bool.and_true]
    rw [tapes, hitTuples, List.filter_map, List.length_map, e]
  | succ k ih =>
    have e : (allHits agree ∘ join) = both (allHits agree) (allHits agree) := by
      funext t
      simp only [Function.comp_def, allHits, join, List.all_append, both]
    rw [tapes, hitTuples, List.filter_map, List.length_map, e, pair_hits, ih, ih]

/-- The arithmetic-geometric mean inequality along the binary tree of strata.
Each leaf covers exactly one contiguous stratum. No assumption of equal
agreement in each stratum. -/
theorem geometric (k block off : Nat) (agree : Nat → Bool) :
    (2^k)^(2^k) * hitTuples block agree k off ≤
    ((List.range' off (2^k*block)).filter agree).length^(2^k) := by
  induction k generalizing off with
  | zero => simp only [hitTuples, Nat.pow_zero, Nat.pow_one, Nat.one_mul, Nat.le_refl]
  | succ k ih =>
    let d := 2^k
    let a := ((List.range' off (d*block)).filter agree).length
    let b := ((List.range' (off+d*block) (d*block)).filter agree).length
    have h := Nat.mul_le_mul (ih off) (ih (off+d*block))
    rw [Nat.mul_mul_mul_comm, ← Nat.mul_pow a b] at h
    have hs := Nat.pow_le_pow_left (pair_bound a b) d
    rw [Nat.mul_pow, ← Nat.pow_mul] at hs
    have hb := Nat.le_trans (Nat.mul_le_mul_left (4^d) h) hs
    rw [← Nat.mul_assoc, ← Nat.mul_pow, ← Nat.mul_pow] at hb
    have eq : 4 * (d*d) = (2*d)^2 := by rw [Nat.mul_pow,Nat.pow_two d]
    rw [eq, ← Nat.pow_mul] at hb
    rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, hitTuples,
      show 2*2^k*block = 2^k*block + 2^k*block by rw [Nat.mul_assoc,Nat.two_mul],
      split_at, List.filter_append, List.length_append]
    exact hb

/-- Exact mass of the all-agree event for independent uniform residues. -/
@[expose] def queryMass (block : Nat) (pos : 0 < block) (k : Nat) (agree : Nat → Bool) : ExactRat :=
  ⟨hitTuples block agree k 0, block^(2^k), Nat.pow_pos pos⟩

theorem queryMass_eq_tapes (block : Nat) (pos : 0 < block) (k : Nat) (agree : Nat → Bool) :
    queryMass block pos k agree =
      ExactRat.mkPos (((tapes block k 0).filter (allHits agree)).length)
        ((tapes block k 0).length) (by rw [tapes_length]; exact Nat.pow_pos pos) := by
  simp only [queryMass, ExactRat.mkPos, hitTuples_eq_tapes, tapes_length]

/-- The charge for `2^k` stratified queries at overall agreement `rho`. -/
@[expose] def queryError (k : Nat) (rho : ExactRat) := rho.pow (2^k)

theorem query_bound (block : Nat) (pos : 0 < block) (k : Nat) (agree : Nat → Bool)
    (rho : ExactRat)
    (bound : (ExactRat.mkPos (((List.range (2^k*block)).filter agree).length)
      (2^k*block) (Nat.mul_pos (Nat.pow_pos (by decide)) pos)).le rho) :
    (queryMass block pos k agree).le (queryError k rho) := by
  unfold ExactRat.le ExactRat.mkPos at bound
  dsimp only at bound
  rw [List.range_eq_range'] at bound
  have b := Nat.pow_le_pow_left bound (2^k)
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_left_comm (rho.num^(2^k))] at b
  change hitTuples block agree k 0 * rho.den^(2^k) ≤ rho.num^(2^k) * block^(2^k)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.pow_pos (by decide)) : 0 < (2^k)^(2^k))
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (geometric k block 0 agree)) b

/-- The unique-decoding agreement cap 5/8 at rate 1/4. Later stages have
lower rate and a smaller cap, so the same charge covers them. -/
theorem hit_bound (block : Nat) (pos : 0 < block) (k : Nat) (agree : Nat → Bool)
    (small : ((List.range (2^k*block)).filter agree).length * 8 ≤ 5 * (2^k*block)) :
    hitTuples block agree k 0 * 8^(2^k) ≤ 5^(2^k) * block^(2^k) :=
  query_bound block pos k agree (ExactRat.mkPos 5 8) small

/-- A saturated stage reads every row. Under the agreement cap no tape
passes, so such a stage contributes no sampling error at all. -/
theorem saturated_no_hits (k : Nat) (agree : Nat → Bool)
    (small : ((List.range (2^k)).filter agree).length * 8 ≤ 5 * 2^k) :
    hitTuples 1 agree k 0 = 0 := by
  have h := hit_bound 1 Nat.zero_lt_one k agree (by rw [Nat.mul_one]; exact small)
  rw [Nat.one_pow, Nat.mul_one] at h
  rcases Nat.eq_zero_or_pos (hitTuples 1 agree k 0) with z | p
  · exact z
  · have lt : 5^(2^k) < 8^(2^k) :=
      Nat.pow_lt_pow_left (by decide) (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide)))
    exact absurd (Nat.le_trans (Nat.le_mul_of_pos_left _ p) h) (Nat.not_le.mpr lt)

/-- The real selector, including repeated words and arbitrary hash outputs,
always realizes one of the canonical independent-residue tapes. -/
theorem picked_mem (block k i : Nat) (pos : 0 < block) (f : Nat → Nat) :
    (List.range' i (2^k)).map (pick block f) ∈ tapes block k (i*block) := by
  induction k generalizing i with
  | zero =>
    obtain ⟨lo,hi⟩ := pick_stratum block f i pos
    rw [Nat.succ_mul] at hi
    exact List.mem_map.mpr ⟨pick block f i, List.mem_range'_1.mpr ⟨lo,hi⟩, rfl⟩
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two, split_at, List.map_append, tapes]
    refine List.mem_map.mpr ⟨(_,_), mem_pairs (ih i) ?_, rfl⟩
    have second := ih (i + 2^k)
    rw [Nat.add_mul] at second
    exact second

open Aurora.Prelude
open Aurora.Exec.Scaled (Payload Tab Weights W answer mle remain)

/-- Compare the fold of a pre-query word with one candidate g. An unknown
position does not count as agreement, even if a later proof supplies it. -/
@[expose] def foldAgreement (n rate : Nat) (cs rs : List W)
    (rows : Nat → Option Payload) (g : Tab) (i : Nat) : Bool :=
  match rows i with
  | none => false
  | some row => decide (answer cs rs row = mle (cosetPoint n rate i) g)

/-- At a terminal step the candidate is the constant in the proof. At
other steps a decoder supplies the candidate before drawing the queries. -/
@[expose] def nextTable (n : Nat) (ood : W) (candidate : Tab) : Tab :=
  if n = 0 then fun _ => ood else candidate

private theorem zip_position {X Y : Type} (xs : List X) (ys : List Y)
    (same : xs.length = ys.length) (x : X) (mem : x ∈ xs) :
    ∃ y, (x,y) ∈ xs.zip ys := by
  obtain ⟨i, lt, eq⟩ := List.getElem_of_mem mem
  have right : i < ys.length := same ▸ lt
  have fit : i < (xs.zip ys).length := by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨lt,right⟩
  refine ⟨ys[i],List.mem_iff_getElem.mpr ⟨i,fit,?_⟩⟩
  rw [List.getElem_zip, eq]

/-! ## Stage geometry at a budget of `2^k` queries -/

/-- Logarithm of the number of rows the schedule opens at a stage. -/
@[expose] def queryLog (n rate k : Nat) := min k (n+rate)

/-- Number of admissible positions per stratum. One on a saturated stage. -/
@[expose] def queryBlock (n rate k : Nat) := 2^(n+rate - queryLog n rate k)

theorem pos_block (n rate k : Nat) : 0 < queryBlock n rate k := Nat.pow_pos (by decide)

theorem block_domain (n rate k : Nat) :
    2^(queryLog n rate k) * queryBlock n rate k = 2^(n+rate) := by
  rw [queryBlock, ← Nat.pow_add,
    Nat.add_sub_cancel' (show queryLog n rate k ≤ n+rate from Nat.min_le_right _ _)]

theorem stageCount_log (n rate k : Nat) :
    stageCount n rate (2^k) = 2^(queryLog n rate k) := stageCount_pow n rate k

/-- The rows read by the receiver are one `pick` per stratum, in order. -/
theorem stage_indices (n rate k : Nat) (s root : Digest384) (ood : W) :
    indices n rate (stageCount n rate (2^k)) s root ood =
      (List.range' 0 (2^(queryLog n rate k))).map
        (pick (queryBlock n rate k) (queryWord (querySeed s root ood))) := by
  have power : 2^(queryLog n rate k) = 2^(2^(queryLog n rate k)).log2 := by
    rw [Nat.log2_two_pow]
  rw [stageCount_log, indices, selectRow, ite_eq_left power, List.range_eq_range', queryBlock,
    Nat.pow_div (show queryLog n rate k ≤ n+rate from Nat.min_le_right _ _) (by decide)]

theorem stage_tape (n rate k : Nat) (s root : Digest384) (ood : W) :
    indices n rate (stageCount n rate (2^k)) s root ood ∈
      tapes (queryBlock n rate k) (queryLog n rate k) 0 := by
  have h := picked_mem (queryBlock n rate k) (queryLog n rate k) 0 (pos_block n rate k)
    (queryWord (querySeed s root ood))
  rw [Nat.zero_mul] at h
  rw [stage_indices]
  exact h

/-- The charged mass at any stage of a `2^k` budget never exceeds the
full-budget error, although a saturated stage opens fewer rows. The caller
still has to prove the fixed candidate's agreement bound. -/
theorem stage_query_udr (n rate k : Nat) (agree : Nat → Bool)
    (small : ((List.range (2^(n+rate))).filter agree).length * 8 ≤ 5 * 2^(n+rate)) :
    (queryMass (queryBlock n rate k) (pos_block n rate k) (queryLog n rate k) agree).le
      (queryError k (ExactRat.mkPos 5 8)) := by
  change hitTuples (queryBlock n rate k) agree (queryLog n rate k) 0 * 8^(2^k) ≤
    5^(2^k) * (queryBlock n rate k)^(2^(queryLog n rate k))
  rcases Nat.le_total k (n+rate) with le | ge
  · have j : queryLog n rate k = k := Nat.min_eq_left le
    have dom := block_domain n rate k
    rw [j] at dom ⊢
    exact hit_bound (queryBlock n rate k) (pos_block n rate k) k agree (by rw [dom]; exact small)
  · have j : queryLog n rate k = n+rate := Nat.min_eq_right ge
    have b : queryBlock n rate k = 1 := by rw [queryBlock, j, Nat.sub_self, Nat.pow_zero]
    rw [b, j, saturated_no_hits (n+rate) agree small, Nat.zero_mul]
    exact Nat.zero_le _

/-- A decoder can use this count on any fixed word. It only needs an
agreement cap on the whole domain. In particular it need not establish
a separate cap within each stratum. -/
theorem stage_hit_count (n rate k : Nat)
    (cs rs : List W) (rows : Nat → Option Payload) (g : Tab)
    (small : ((List.range (2^(n+rate))).filter (foldAgreement n rate cs rs rows g)).length
      * 8 ≤ 5 * 2^(n+rate)) :
    let ts := tapes (queryBlock n rate k) (queryLog n rate k) 0
    let event := allHits (foldAgreement n rate cs rs rows g)
    (ts.filter event).length * 8^(2^k) ≤ 5^(2^k) * ts.length := by
  have h := stage_query_udr n rate k _ small
  rw [queryMass_eq_tapes] at h
  exact h

private theorem shifted_terminal {n rate count i : Nat} {s : Digest384} {cs rs : List W}
    {a : Stage} {y : W} (hn : n = 0)
    (h : (cosetPoint n rate i, y) ∈ shifted n rate count s cs rs a) :
    (cosetPoint 0 rate i, y) ∈ shifted 0 rate count s cs rs a := by
  subst hn
  exact h

/-- Concrete replay for one accepted stage. Either an observed opening is
missing or inconsistent with the prefix word, or one of the constraints
passed to the next round disagrees with the proposed candidate, or the
selected tape belongs to the exact all-agree event. In the last stage the
middle possibility is excluded by checking the constant against every row. -/
theorem verifyScheduled_query_cover (fuel m rate k : Nat) (seed : Digest384) (ws : Weights)
    (v : W) (cs : List W) (root : Digest384) (a : Stage) (rest : List Stage)
    (rows : Nat → Option Payload) (candidate : Tab)
    (ok : verifyScheduled fuel m rate (2^k) seed ws v cs root (a::rest) = true) :
    let n := remain m
    let count := stageCount n rate (2^k)
    let ts := tapes (queryBlock n rate k) (queryLog n rate k) 0
    let s := a.messages.foldl scNext seed
    let rs := (a.messages.scanl scNext seed).tail.map CircuitFS.sample
    let qs := indices n rate count s a.root a.ood
    let g := nextTable n a.ood candidate
    let agree := foldAgreement n rate cs rs rows g
    a.opening.path.indices = qs.toArray ∧
    qs ∈ ts ∧
    checkSteiner384 (n+rate) qs.toArray root
      (leafDigests a.opening) a.opening.path = true ∧
    ((∃ i r, (i,r) ∈ qs.zip a.opening.rows ∧ rows i ≠ some r) ∨
     (n ≠ 0 ∧ ∃ z ∈ shifted n rate count s cs rs a, z.2 ≠ mle z.1 g) ∨
     qs ∈ ts.filter (allHits agree)) := by
  intro n count ts s rs qs g agree
  have tr := verifyScheduled_trace _ _ _ _ _ _ _ _ _ _ ok
  rw [StageTrace] at tr
  obtain ⟨_,len,_slen,idx,auth,ws',v',_,tail⟩ := tr
  have picked : qs ∈ ts := stage_tape n rate k s a.root a.ood
  refine ⟨idx,picked,auth,?_⟩
  cases hits : allHits agree qs with
  | true => exact Or.inr (Or.inr (List.mem_filter.mpr ⟨picked,hits⟩))
  | false =>
    obtain ⟨i,hi,miss⟩ := missed agree qs hits
    have lengths : qs.length = a.opening.rows.length := (indices_length _ _ _ _ _ _).trans len.symm
    obtain ⟨r,mem⟩ := zip_position qs a.opening.rows lengths i hi
    cases found : decide (rows i = some r) with
    | false => exact Or.inl ⟨i,r,mem,of_decide_eq_false found⟩
    | true =>
      unfold agree foldAgreement at miss
      rw [of_decide_eq_true found] at miss
      have bad : answer cs rs r ≠ mle (cosetPoint n rate i) g := of_decide_eq_false miss
      have observed : (cosetPoint n rate i, answer cs rs r) ∈ shifted n rate count s cs rs a :=
        List.mem_map.mpr ⟨(i,r),mem,rfl⟩
      cases test : decide (n = 0) with
      | true =>
        have hn : remain m = 0 := of_decide_eq_true test
        rw [ite_eq_left hn] at tail
        have value : answer cs rs r = a.ood := tail.2.2.2 _ (shifted_terminal hn observed)
        refine False.elim (bad ?_)
        unfold g nextTable n
        rw [hn]
        exact value
      | false => exact Or.inr (Or.inl ⟨of_decide_eq_false test,(cosetPoint n rate i,answer cs rs r),observed,bad⟩)

/-- A receiver-level cover of the sampled positions. The charged set
depends only on the old word, the fixed new candidate and the pre-query
messages. The actual tape includes the OOD response in its seed.
Deterministic membership does not assert uniform Fiat–Shamir sampling. -/
theorem verifyScheduled_sample_charge (fuel m rate k : Nat) (seed : Digest384) (ws : Weights)
    (v : W) (cs : List W) (root : Digest384) (a : Stage) (rest : List Stage)
    (rows : Nat → Option Payload) (candidate : Tab)
    (ok : verifyScheduled fuel m rate (2^k) seed ws v cs root (a::rest) = true) :
    let n := remain m
    let count := stageCount n rate (2^k)
    let s := a.messages.foldl scNext seed
    let rs := (a.messages.scanl scNext seed).tail.map CircuitFS.sample
    let qs := indices n rate count s a.root a.ood
    let g := nextTable n a.ood candidate
    let agree := foldAgreement n rate cs rs rows g
    let ts := tapes (queryBlock n rate k) (queryLog n rate k) 0
    let exceptional := ts.filter (allHits agree)
    ((List.range (2^(n+rate))).filter agree).length * 8 ≤ 5 * 2^(n+rate) →
    exceptional.length * 8^(2^k) ≤ 5^(2^k) * ts.length ∧
      ((∃ i r, (i,r) ∈ qs.zip a.opening.rows ∧ rows i ≠ some r) ∨
       (n ≠ 0 ∧ ∃ z ∈ shifted n rate count s cs rs a, z.2 ≠ mle z.1 g) ∨
       ∃ t ∈ exceptional, a.opening.path.indices = t.toArray ∧
         checkSteiner384 (n+rate) t.toArray root
           (leafDigests a.opening) a.opening.path = true) := by
  intro n count s rs qs g agree ts exceptional small
  refine ⟨stage_hit_count n rate k cs rs rows g small, ?_⟩
  obtain ⟨idx,_,path,alt⟩ := verifyScheduled_query_cover _ _ _ _ _ _ _ _ _ _ _ rows candidate ok
  exact alt.imp_right (fun tail => tail.imp_right fun hit => ⟨_,hit,idx,path⟩)

/-- Equal agreement in all four strata attains the upper bound.
The same number of good positions, arranged in a prefix, gives zero. -/
theorem stratified_witness :
    let agree := fun i : Nat => decide (i % 8 < 5)
    (queryMass 8 (by decide) 2 agree).eq (ExactRat.mkPos 625 4096) ∧
    (queryMass 8 (by decide) 2 agree).le (queryError 2 (ExactRat.mkPos 5 8)) ∧
    (queryMass 8 (by decide) 2 (fun i => decide (i < 20))).num = 0 := by
  exact ⟨by decide, query_bound 8 (by decide) 2 (fun i => decide (i % 8 < 5)) _ (by decide),
    by decide⟩

/-- Endpoint regression for every salt-derived seed and every old table.
A one-variable final step at a budget of four has four strata of one point each. -/
@[expose] def terminalStep (seed : Digest384) (f : Tab) : Stage :=
  let out := runSCFolded 1 1 seed [] f
  makeStage 0 2 (stageCount 0 2 (2^2)) (out.1.foldl scNext seed) out.1 (commit 1 2 [f]) out.2
    (child 0 2 out.2).tree.root

theorem terminalStep_accepts (seed : Digest384) (f : Tab) :
    verifyScheduled 1 1 2 (2^2) seed [] FieldsSoA.gf192Zero [FieldsSoA.gf192One]
      (commit 1 2 [f]).tree.root [terminalStep seed f] = true := by
  have ok := steps_complete 1 1 2 (2^2) seed [] [FieldsSoA.gf192One] [f]
    (by decide) (by decide) rfl (fun _ h => nomatch h) (by decide) (by decide)
  obtain ⟨s,w,rs,_,_,run⟩ := replaySC_runSCFolded 1 1 seed [] f
  obtain ⟨_,state,_⟩ := replaySC_trace run
  dsimp only at ok
  rw [Scaled.weighted_one, proveScheduled, proveScheduledSalted, show Scaled.width 1 = 1 from rfl] at ok
  simp only [run, state, show remain 1 = 0 from rfl, ↓reduceIte] at ok
  exact ok

/-- An accepted, complete, one-variable terminal step witnesses a real
loss if observation starts only after the commitment. With an empty
prefix even an honest frame must charge a missing row, not a sampling
error. -/
theorem empty_prefix_miss (seed : Digest384) (f : Tab) :
    let a := terminalStep seed f
    let qs := indices 0 2 (stageCount 0 2 (2^2)) (a.messages.foldl scNext seed) a.root a.ood
    a.opening.path.indices = qs.toArray ∧
    ∃ i r, (i,r) ∈ qs.zip a.opening.rows ∧ (none : Option Payload) ≠ some r := by
  intro a qs
  have cover := verifyScheduled_query_cover 1 1 2 2 seed [] FieldsSoA.gf192Zero [FieldsSoA.gf192One]
    (commit 1 2 [f]).tree.root (terminalStep seed f) [] (fun _ => none) f
    (terminalStep_accepts seed f)
  refine ⟨cover.1,?_⟩
  rcases cover.2.2.2 with miss | more | hit
  · exact miss
  · exact False.elim (more.1 rfl)
  · have all := List.all_eq_true.mp (List.mem_filter.mp hit).2
    have size : qs.length = stageCount 0 2 (2^2) := indices_length _ _ _ _ _ _
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (size ▸ (by decide : 0 < stageCount 0 2 (2^2)))
    exact False.elim (Bool.false_ne_true (all x hx))

/-- Concrete conditional charge for a 32-point oracle with one fixed
subset in each of the four strata. The selected query itself is arbitrary. -/
theorem four_draws_witness (draws : Nat → Nat) :
    0 < queryBlock 3 2 2 ∧ (List.range' 0 (2^2)).map (pick 8 draws) ∈ tapes 8 2 0 ∧
    (queryMass 8 (by decide) 2 (fun i => decide (i % 8 < 5))).le
      (queryError 2 (ExactRat.mkPos 5 8)) ∧
    (queryMass 8 (by decide) 2 (fun i => decide (i % 8 < 5))).num =
      ((tapes 8 2 0).filter (allHits (fun i => decide (i % 8 < 5)))).length := by
  refine ⟨pos_block 3 2 2, picked_mem 8 2 0 (by decide) draws,
    query_bound 8 (by decide) 2 (fun i => decide (i % 8 < 5)) (ExactRat.mkPos 5 8)
      (by decide), ?_⟩
  exact (hitTuples_eq_tapes 8 2 0 _).symm

private theorem partial_count :
    ((List.range 4).filter (foldAgreement 0 2 [] []
      (fun i => if i % 2 = 0 then some [[]] else none)
      (fun _ => FieldsSoA.gf192Zero))).length = 2 := by
  have h : foldAgreement 0 2 [] []
      (fun i => if i % 2 = 0 then some [[]] else none)
      (fun _ => FieldsSoA.gf192Zero) = (fun i => decide (i % 2 = 0)) := by
    funext i
    simp only [foldAgreement]
    cases e : decide (i % 2 = 0) with
    | false => simp only [of_decide_eq_false e, ↓reduceIte]
    | true =>
      simp only [of_decide_eq_true e, ↓reduceIte]
      exact decide_eq_true rfl
  rw [h]
  decide

/-- Missing rows cannot inflate the agreement count. Take a terminal
oracle where only the two even positions of the four were logged. -/
theorem partial_word_witness :
    let rows := fun i : Nat => if i % 2 = 0 then some [[]] else none
    let a := foldAgreement 0 2 [] [] rows (fun _ => FieldsSoA.gf192Zero)
    ((List.range 4).filter a).length = 2 ∧
    let ts := tapes (queryBlock 0 2 2) (queryLog 0 2 2) 0
    (ts.filter (allHits a)).length * 8^(2^2) ≤ 5^(2^2) * ts.length := by
  exact ⟨partial_count, stage_hit_count 0 2 2 [] []
    (fun i => if i % 2 = 0 then some [[]] else none) (fun _ => FieldsSoA.gf192Zero)
    (Nat.le_trans (Nat.mul_le_mul_right 8 (Nat.le_of_eq partial_count)) (by decide))⟩

/-! ## Exact fibers of the verifier's word sampler

For a power-of-two domain, each stratum size divides the size of the
64-bit input alphabet. Enumerating all raw tapes here defines the finite
experiment. The executable receiver only uses `pick` and `indices`. -/

@[expose] def rawStratum (card block i : Nat) :=
  (List.range card).map fun w => pick block (fun _ => w) i

/-- All `2^k`-tuples of raw words, mapped to strata `i` through `i + 2^k - 1`. -/
@[expose] def rawTapes (card block : Nat) : Nat → Nat → List (List Nat)
  | 0, i => (rawStratum card block i).map fun x => [x]
  | k+1, i => (pairs (rawTapes card block k i) (rawTapes card block k (i + 2^k))).map join

theorem rawTapes_length (card block k i : Nat) :
    (rawTapes card block k i).length = card^(2^k) := by
  induction k generalizing i with
  | zero =>
    rw [rawTapes, List.length_map, rawStratum, List.length_map, List.length_range,
      Nat.pow_zero, Nat.pow_one]
  | succ k ih =>
    rw [rawTapes, List.length_map, pair_length, ih, ih, Nat.pow_succ, Nat.pow_mul, Nat.pow_two]

private theorem rawTapes_size (card block k i : Nat) :
    ∀ t ∈ rawTapes card block k i, t.length = 2^k := by
  induction k generalizing i with
  | zero =>
    intro t ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    rfl
  | succ k ih =>
    intro t ht
    rw [rawTapes] at ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    obtain ⟨l,r⟩ := pairs_mem hp
    rw [join, List.length_append, ih _ _ l, ih _ _ r, Nat.pow_succ, Nat.mul_two]

private theorem raw_hits (block copies i : Nat) (test : Nat → Bool) :
    ((rawStratum (copies*block) block i).filter test).length =
      copies * ((stratum block i).filter test).length := by
  induction copies with
  | zero => simp only [Nat.zero_mul, rawStratum]; rfl
  | succ copies ih =>
    have step : rawStratum ((copies+1)*block) block i =
        rawStratum (copies*block) block i ++ stratum block i := by
      rw [rawStratum, Nat.succ_mul, List.range_add, List.map_append, List.map_map]
      unfold rawStratum stratum
      simp only [Function.comp_def, pick, Nat.mul_comm copies block, Nat.mul_add_mod]
    rw [step, List.filter_append, List.length_append, ih, Nat.succ_mul]

private theorem one_coord (start n j : Nat) (h : start ≤ j) (lt : j < start+n) :
    ((List.range' start n).filter (fun x => decide (x = j))).length = 1 := by
  induction n generalizing start with
  | zero => exact False.elim (Nat.not_le_of_gt lt h)
  | succ n ih =>
    rw [List.range'_succ]
    rcases Nat.eq_or_lt_of_le h with eq | strict
    · subst j
      rw [List.filter_cons_of_pos (p := fun x => decide (x = start)) (a := start) (decide_eq_true rfl), List.length_cons]
      have prior (k : Nat) (hk : start < k) (m : Nat) :
          (List.range' k m).filter (fun x => decide (x = start)) = [] := by
        induction m generalizing k with
        | zero => rfl
        | succ m ih =>
          rw [List.range'_succ, List.filter_cons_of_neg, ih _ (Nat.lt_succ_of_lt hk)]
          exact fun bad => (Nat.ne_of_gt hk) (of_decide_eq_true bad)
      rw [prior _ (Nat.lt_succ_self _) n]
      rfl
    · have hi : j < start+1+n := by rw [Nat.add_right_comm start 1 n]; exact lt
      rw [List.filter_cons_of_neg, ih _ strict hi]
      exact fun bad => (Nat.ne_of_lt strict) (of_decide_eq_true bad)

/-- Exactly the same number of raw draws maps to each position selected
by the executable `pick`, regardless of the particular supplied word. -/
theorem pick_fiber (card block i : Nat) (draws : Nat → Nat) (pos : 0 < block)
    (divide : block ∣ card) :
    ((rawStratum card block i).filter (fun x => decide (x = pick block draws i))).length =
      card / block := by
  have h := raw_hits block (card/block) i (fun x => decide (x = pick block draws i))
  obtain ⟨a,b⟩ := pick_stratum block draws i pos
  rw [Nat.succ_mul] at b
  rw [Nat.div_mul_cancel divide, stratum_range, one_coord _ _ _ a b, Nat.mul_one] at h
  exact h

/-- Joint fiber equality for arbitrary word suppliers. Each combination
of canonical positions has exactly `(card / block)^(2^k)` preimages. -/
theorem picked_fiber (card block k i : Nat) (draws : Nat → Nat) (pos : 0 < block)
    (divide : block ∣ card) :
    ((rawTapes card block k i).filter
      (fun t => decide (t = (List.range' i (2^k)).map (pick block draws)))).length =
      (card/block)^(2^k) := by
  induction k generalizing i with
  | zero =>
    have e : ((fun t : List Nat => decide (t = (List.range' i (2^0)).map (pick block draws))) ∘
        fun x : Nat => [x]) = fun x => decide (x = pick block draws i) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_def, Nat.pow_zero, List.range'_one, List.map_cons, List.map_nil,
        decide_eq_true_eq, List.cons.injEq, and_true]
    rw [rawTapes, List.filter_map, List.length_map, e, pick_fiber card block i draws pos divide,
      Nat.pow_zero, Nat.pow_one]
  | succ k ih =>
    let left := (List.range' i (2^k)).map (pick block draws)
    let right := (List.range' (i+2^k) (2^k)).map (pick block draws)
    have whole : (List.range' i (2^(k+1))).map (pick block draws) = left ++ right := by
      rw [Nat.pow_succ, Nat.mul_two, split_at, List.map_append]
    have same : (pairs (rawTapes card block k i) (rawTapes card block k (i+2^k))).filter
        ((fun t : List Nat => decide (t = (List.range' i (2^(k+1))).map (pick block draws))) ∘ join) =
        (pairs (rawTapes card block k i) (rawTapes card block k (i+2^k))).filter
          (both (fun t => decide (t = left)) (fun t => decide (t = right))) := by
      apply List.filter_congr
      intro p hp
      obtain ⟨l,r⟩ := pairs_mem hp
      have size : p.1.length = left.length := by
        rw [rawTapes_size _ _ _ _ _ l, List.length_map, List.length_range']
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_apply]
      rw [whole, decide_eq_true_eq, both, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      constructor
      · intro h
        exact List.append_inj h size
      · rintro ⟨a,b⟩
        show p.1 ++ p.2 = left ++ right
        rw [a,b]
    rw [rawTapes, List.filter_map, List.length_map, same, pair_hits, ih i, ih (i+2^k),
      Nat.pow_succ, Nat.pow_mul, Nat.pow_two]

/-- Lift the canonical test to arbitrary independent uniform input words
when every stratum has size dividing the word alphabet. -/
theorem raw_agreement (card block k i : Nat) (divide : block ∣ card)
    (agree : Nat → Bool) :
    ((rawTapes card block k i).filter (allHits agree)).length =
      (card/block)^(2^k) * hitTuples block agree k (i*block) := by
  induction k generalizing i with
  | zero =>
    have e : (allHits agree ∘ fun x : Nat => [x]) = agree := by
      funext x
      simp only [Function.comp_def, allHits, List.all_cons, List.all_nil, Bool.and_true]
    have h := raw_hits block (card/block) i agree
    rw [Nat.div_mul_cancel divide, stratum_range] at h
    rw [rawTapes, List.filter_map, List.length_map, e, h, hitTuples, Nat.pow_zero, Nat.pow_one]
  | succ k ih =>
    have e : (allHits agree ∘ join) = both (allHits agree) (allHits agree) := by
      funext t
      simp only [Function.comp_def, allHits, join, List.all_append, both]
    rw [rawTapes, List.filter_map, List.length_map, e, pair_hits, ih i, ih (i+2^k),
      hitTuples, Nat.add_mul, Nat.mul_mul_mul_comm, Nat.pow_succ, Nat.pow_mul, Nat.pow_two]

theorem queryBlock_divides (n rate k : Nat) (cap : n+rate ≤ 64) :
    queryBlock n rate k ∣ 2^64 :=
  Nat.pow_dvd_pow 2 (Nat.le_trans (Nat.sub_le _ _) cap)

/-- The addresses checked by the byte verifier have the same joint
fiber as every other tape. This is an exact counting fact about the
map from words. A reduction to independent uniform words is separate. -/
theorem indices_fiber (n rate k : Nat) (s root : Digest384) (ood : W) (cap : n+rate ≤ 64) :
    let block := queryBlock n rate k
    ((rawTapes (2^64) block (queryLog n rate k) 0).filter
      (fun t => decide (t = indices n rate (stageCount n rate (2^k)) s root ood))).length =
      (2^64 / block)^(2^(queryLog n rate k)) := by
  intro block
  rw [stage_indices]
  exact picked_fiber (2^64) _ _ 0 (queryWord (querySeed s root ood))
    (pos_block n rate k) (queryBlock_divides n rate k cap)

/-- With independent uniform 64-bit words the all-agree event keeps the
full-budget charge. No rounding loss: every stratum size divides `2^64`. -/
theorem word_agreement_bound (n rate k : Nat)
    (cap : n+rate ≤ 64) (agree : Nat → Bool)
    (small : ((List.range (2^(n+rate))).filter agree).length * 8 ≤ 5 * 2^(n+rate)) :
    let raw := rawTapes (2^64) (queryBlock n rate k) (queryLog n rate k) 0
    (raw.filter (allHits agree)).length * 8^(2^k) ≤ 5^(2^k) * raw.length := by
  intro raw
  let b := queryBlock n rate k
  let j := queryLog n rate k
  have count : hitTuples b agree j 0 * 8^(2^k) ≤ 5^(2^k) * b^(2^j) :=
    stage_query_udr n rate k agree small
  let copies := 2^64/b
  have eq : copies^(2^j) * b^(2^j) = raw.length := by
    rw [← Nat.mul_pow, rawTapes_length]
    exact congrArg (· ^ (2^j)) (Nat.div_mul_cancel (queryBlock_divides n rate k cap))
  unfold raw
  rw [raw_agreement _ _ _ _ (queryBlock_divides n rate k cap), Nat.zero_mul, Nat.mul_assoc, ← eq,
    Nat.mul_left_comm (5^(2^k))]
  exact Nat.mul_le_mul_left _ count

/-- Repeated preimages occur once per complete cycle, with no rounding
loss for any input width satisfying the divisibility condition. -/
theorem fiber_witness (f : Nat → Nat) :
    ((rawStratum 4 2 2).filter (fun x => decide (x = pick 2 f 2))).length = 2 ∧
    ((rawTapes 4 2 2 0).filter
      (fun t => decide (t = (List.range' 0 (2^2)).map (pick 2 f)))).length = 16 ∧
    ((rawTapes 4 2 2 0).filter (allHits (fun i => decide (i % 2 < 1)))).length =
      2^4 * hitTuples 2 (fun i => decide (i % 2 < 1)) 2 0 :=
  ⟨pick_fiber 4 2 2 f (by decide) (by decide), picked_fiber 4 2 2 0 f (by decide) (by decide),
   raw_agreement 4 2 2 0 (by decide) _⟩

/-- Every realized transcript at a three-variable, rate-four step of the
256-query schedule opens all 32 rows; at a budget of four it selects one
tape with the exact fiber size, regardless of the supplied OOD value. The
last clause tests a subset with 5/8 agreement. -/
theorem sampled_frame_witness (s root : Digest384) (ood : W) :
    indices 3 2 (stageCount 3 2 (2^8)) s root ood = List.range 32 ∧
    queryBlock 3 2 2 ∣ 2^64 ∧
    ((rawTapes (2^64) (queryBlock 3 2 2) (queryLog 3 2 2) 0).filter
      (fun t => decide (t = indices 3 2 (stageCount 3 2 (2^2)) s root ood))).length =
      (2^64 / queryBlock 3 2 2)^(2^(queryLog 3 2 2)) ∧
    (let raw := rawTapes (2^64) (queryBlock 3 2 2) (queryLog 3 2 2) 0
     (raw.filter (allHits (fun i => decide (i%8 < 5)))).length * 8^(2^2) ≤ 5^(2^2) * raw.length) :=
  ⟨indices_full (by decide) s root ood, queryBlock_divides 3 2 2 (by decide),
    indices_fiber 3 2 2 s root ood (by decide),
    word_agreement_bound 3 2 2 (by decide) (fun i => decide (i%8 < 5)) (by decide)⟩

end Aurora.Exec.Scaled384
end
