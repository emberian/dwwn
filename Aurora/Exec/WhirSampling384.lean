module
public import Aurora.Exec.WhirStages384
public import Aurora.Proof.Soundcalc

/-!
# Four-stratum query charge

Fix the two words *before* the draw. Within each quarter independently draw
a uniform canonical residue. The probability all four queries agree is at
most the fourth power of the overall agreement. This covers unevenly
distributed disagreements. It makes no distributional assumption about a
particular deterministic transcript.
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

private theorem four_bound (a b c d : Nat) :
    4^4*((a*b)*(c*d)) ≤ ((a+b)+(c+d))^4 := by
  have first := Nat.mul_le_mul (pair_bound a b) (pair_bound c d)
  rw [Nat.mul_mul_mul_comm 4 (a*b) 4 (c*d)] at first
  have second := Nat.pow_le_pow_left (pair_bound (a+b) (c+d)) 2
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul] at second
  have step := Nat.mul_le_mul_left (4^2) first
  rw [← Nat.mul_assoc] at step
  exact Nat.le_trans step second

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

theorem four_strata (block : Nat) :
    List.range (4*block) =
      (stratum block 0 ++ stratum block 1) ++ (stratum block 2 ++ stratum block 3) := by
  rw [List.range_eq_range', show (4:Nat) = 2+2 from rfl, Nat.add_mul, split_at,
    Nat.zero_add, Nat.two_mul, split_at, split_at (block+block)]
  simp only [stratum_range, Nat.zero_mul, Nat.one_mul, Nat.two_mul,
    show (3:Nat) = 2+1 from rfl, Nat.add_mul, Nat.zero_add]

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

@[expose] def fourTapes (block : Nat) :=
  pairs (pairs (stratum block 0) (stratum block 1)) (pairs (stratum block 2) (stratum block 3))

theorem fourTapes_length (block : Nat) : (fourTapes block).length = block^4 := by
  simp only [fourTapes, pair_length, stratum, List.length_map, List.length_range]
  rw [show (4:Nat) = 2*2 from rfl, Nat.pow_mul, Nat.pow_two, Nat.pow_two]

abbrev Quartet := (Nat × Nat) × (Nat × Nat)

@[expose] def fourHits (agree : Nat → Bool) : Quartet → Bool :=
  both (both agree agree) (both agree agree)

/-- Evaluate the exact mass in a single pass over each stratum instead of
enumerating the fourth-power sample space. -/
@[expose] def fourQueryMass (block : Nat) (pos : 0 < block) (agree : Nat → Bool) : ExactRat :=
  let count := fun i => (stratum block i).countP agree
  ⟨(count 0 * count 1) * (count 2 * count 3), block^4, Nat.pow_pos pos⟩

theorem fourQueryMass_eq_tapes (block : Nat) (pos : 0 < block) (agree : Nat → Bool) :
    fourQueryMass block pos agree =
      ExactRat.mkPos (((fourTapes block).filter (fourHits agree)).length)
        ((fourTapes block).length) (by rw [fourTapes_length]; exact Nat.pow_pos pos) := by
  simp only [fourQueryMass, ExactRat.mkPos, fourTapes, fourHits, pair_hits,
    pair_length, List.countP_eq_length_filter]
  congr 1
  simpa only [fourTapes, pair_length] using (fourTapes_length block).symm

@[expose] def fourQueryError (rho : ExactRat) := rho.pow 4

theorem four_query_bound (block : Nat) (pos : 0 < block) (agree : Nat → Bool)
    (rho : ExactRat)
    (bound : (ExactRat.mkPos (((List.range (4*block)).filter agree).length)
      (4*block) (Nat.mul_pos (by decide) pos)).le rho) :
    (fourQueryMass block pos agree).le (fourQueryError rho) := by
  unfold ExactRat.le ExactRat.mkPos at bound
  dsimp only at bound
  rw [four_strata, List.filter_append, List.filter_append, List.filter_append,
    List.length_append, List.length_append, List.length_append] at bound
  have b := Nat.pow_le_pow_left bound 4
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_left_comm (rho.num^4)] at b
  unfold fourQueryMass fourQueryError ExactRat.le ExactRat.pow
  dsimp only
  simp only [List.countP_eq_length_filter]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^4 by decide)
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (four_bound _ _ _ _)) b

/-- The real selector, including repeated words and arbitrary hash outputs,
always realizes one of these canonical independent-residue tapes. -/
@[expose] def pickedFour (block : Nat) (f : Nat → Nat) : Quartet :=
  let p := pick block f
  ((p 0,p 1),(p 2,p 3))

@[expose] def positions (t : Quartet) : List Nat := [t.1.1,t.1.2,t.2.1,t.2.2]

private theorem mem_pairs {X Y : Type} {x : X} {y : Y} {xs : List X} {ys : List Y}
    (hx : x ∈ xs) (hy : y ∈ ys) : (x,y) ∈ pairs xs ys :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

theorem pickedFour_mem (block : Nat) (pos : 0 < block) (f : Nat → Nat) :
    pickedFour block f ∈ fourTapes block := by
  have h (i : Nat) : pick block f i ∈ stratum block i := by
    refine List.mem_map.mpr ⟨f i % block,List.mem_range.mpr (Nat.mod_lt _ pos),?_⟩
    simp only [pick, Nat.mod_mod]
  exact mem_pairs (mem_pairs (h 0) (h 1)) (mem_pairs (h 2) (h 3))

theorem fourHits_iff (agree : Nat → Bool) (t : Quartet) :
    fourHits agree t = true ↔ ∀ i ∈ positions t, agree i = true := by
  simp only [fourHits, both, positions, Bool.and_eq_true, List.forall_mem_cons, and_assoc,
    List.not_mem_nil, false_implies, implies_true, and_true]

private theorem missed (agree : Nat → Bool) (t : Quartet) (no : fourHits agree t = false) :
    ∃ i ∈ positions t, agree i = false := by
  cases h₀ : agree t.1.1 with
  | false => exact ⟨_,.head _,h₀⟩
  | true =>
    cases h₁ : agree t.1.2 with
    | false => exact ⟨_,.tail _ (.head _),h₁⟩
    | true =>
      cases h₂ : agree t.2.1 with
      | false => exact ⟨_,.tail _ (.tail _ (.head _)),h₂⟩
      | true =>
        simp only [fourHits, both, h₀, h₁, h₂, Bool.true_and] at no
        exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),no⟩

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

/-- Number of admissible positions per stratum at a stage. -/
@[expose] def queryBlock (n rate : Nat) := 2^(n+rate)/4

theorem pos_block (n rate : Nat) (div : 4 ∣ 2^rate) :
    0 < queryBlock n rate :=
  Nat.div_pos (Nat.le_of_dvd Nat.one_le_two_pow
    (Nat.dvd_trans div (Nat.pow_dvd_pow _ (Nat.le_add_left _ _)))) (by decide)

/-- Concrete replay for one accepted stage. Either an observed opening is
missing or inconsistent with the prefix word, or one of the constraints
passed to the next round disagrees with the proposed candidate, or the
selected tape belongs to the exact four-hit event. In the last stage the
middle possibility is excluded by checking the constant against every row. -/
theorem verifySteps_query_cover (fuel m rate : Nat) (seed : Digest384) (ws : Weights)
    (v : W) (cs : List W) (root : Digest384) (a : Stage) (rest : List Stage)
    (rows : Nat → Option Payload) (candidate : Tab)
    (div : 4 ∣ 2^rate)
    (ok : verifySteps fuel m rate 4 seed ws v cs root (a::rest) = true) :
    let n := remain m
    let block := queryBlock n rate
    let s := a.messages.foldl scNext seed
    let rs := (a.messages.scanl scNext seed).tail.map CircuitFS.sample
    let qs := indices n rate 4 s a.root a.ood
    let t := pickedFour block (queryWord (querySeed s a.root a.ood))
    let g := nextTable n a.ood candidate
    let agree := foldAgreement n rate cs rs rows g
    a.opening.path.indices = (positions t).toArray ∧
    t ∈ fourTapes block ∧
    checkSteiner384 (n+rate) (positions t).toArray root
      (a.opening.rows.map rowHash).toArray a.opening.path = true ∧
    ((∃ i r, (i,r) ∈ qs.zip a.opening.rows ∧ rows i ≠ some r) ∨
     (n ≠ 0 ∧ ∃ z ∈ shifted n rate 4 s cs rs a, z.2 ≠ mle z.1 g) ∨
     t ∈ (fourTapes block).filter (fourHits agree)) := by
  intro n block s rs qs t g agree
  have tr := verifySteps_trace _ _ _ _ _ _ _ _ _ _ ok
  rw [StageTrace] at tr
  obtain ⟨_,len,idx,auth,ws',v',_,tail⟩ := tr
  have picked : t ∈ fourTapes block := pickedFour_mem block (pos_block _ _ div) _
  refine ⟨idx,picked,auth,?_⟩
  cases hits : fourHits agree t with
  | true => exact Or.inr (Or.inr (List.mem_filter.mpr ⟨picked,hits⟩))
  | false =>
    obtain ⟨i,hi,miss⟩ := missed agree t hits
    have lengths : qs.length = a.opening.rows.length := (indices_length _ _ _ _ _ _).trans len.symm
    obtain ⟨r,mem⟩ := zip_position qs a.opening.rows lengths i hi
    cases found : decide (rows i = some r) with
    | false => exact Or.inl ⟨i,r,mem,of_decide_eq_false found⟩
    | true =>
      unfold agree foldAgreement at miss
      rw [of_decide_eq_true found] at miss
      have bad : answer cs rs r ≠ mle (cosetPoint n rate i) g := of_decide_eq_false miss
      have observed : (cosetPoint n rate i, answer cs rs r) ∈ shifted n rate 4 s cs rs a :=
        List.mem_map.mpr ⟨(i,r),mem,rfl⟩
      cases test : decide (n = 0) with
      | true =>
        have hn : remain m = 0 := of_decide_eq_true test
        rw [hn,ite_eq_left rfl] at tail
        change (cosetPoint (remain m) rate i, answer cs rs r) ∈ shifted (remain m) rate 4 s cs rs a at observed
        rw [hn] at observed
        have value : answer cs rs r = a.ood := tail.2.2.2 _ observed
        refine False.elim (bad ?_)
        unfold g nextTable n
        rw [hn]
        exact value
      | false => exact Or.inr (Or.inl ⟨of_decide_eq_false test,(cosetPoint n rate i,answer cs rs r),observed,bad⟩)

/-- No growth of the query loss for later rate increases. The caller
still has to prove the fixed candidate's agreement bound. -/
theorem four_query_udr (n rate : Nat) (div : 4 ∣ 2^rate)
    (agree : Nat → Bool)
    (small : ((List.range (2^(n+rate))).filter agree).length * 8 ≤ 5 * 2^(n+rate)) :
    (fourQueryMass (queryBlock n rate) (pos_block n rate div) agree).le
      (fourQueryError (ExactRat.mkPos 5 8)) := by
  apply four_query_bound
  change ((List.range (4*(2^(n+rate)/4))).filter agree).length * 8 ≤ 5 * (4*(2^(n+rate)/4))
  rw [Nat.mul_div_cancel' (Nat.dvd_trans div (Nat.pow_dvd_pow _ (Nat.le_add_left _ _)))]
  exact small

/-- A decoder can use this count on any fixed word. It only needs an
agreement cap on the whole domain. In particular it need not establish
a separate cap within each quarter. -/
theorem stage_hit_count (n rate : Nat) (div : 4 ∣ 2^rate)
    (cs rs : List W) (rows : Nat → Option Payload) (g : Tab)
    (small : ((List.range (2^(n+rate))).filter (foldAgreement n rate cs rs rows g)).length
      * 8 ≤ 5 * 2^(n+rate)) :
    let tapes := fourTapes (queryBlock n rate)
    let event := fourHits (foldAgreement n rate cs rs rows g)
    (tapes.filter event).length * 4096 ≤ 625 * tapes.length := by
  have h := four_query_udr n rate div _ small
  rw [fourQueryMass_eq_tapes] at h
  exact h

/-- A receiver-level cover of the four sampled positions. The charged set
depends only on the old word, the fixed new candidate and the pre-query
messages. The actual quartet includes the OOD response in its seed.
Deterministic membership does not assert uniform Fiat–Shamir sampling. -/
theorem verifySteps_sample_charge (fuel m rate : Nat) (seed : Digest384) (ws : Weights)
    (v : W) (cs : List W) (root : Digest384) (a : Stage) (rest : List Stage)
    (rows : Nat → Option Payload) (candidate : Tab)
    (div : 4 ∣ 2^rate)
    (ok : verifySteps fuel m rate 4 seed ws v cs root (a::rest) = true) :
    let n := remain m
    let s := a.messages.foldl scNext seed
    let rs := (a.messages.scanl scNext seed).tail.map CircuitFS.sample
    let qs := indices n rate 4 s a.root a.ood
    let g := nextTable n a.ood candidate
    let agree := foldAgreement n rate cs rs rows g
    let tapes := fourTapes (queryBlock n rate)
    let exceptional := tapes.filter (fourHits agree)
    ((List.range (2^(n+rate))).filter agree).length * 8 ≤ 5 * 2^(n+rate) →
    exceptional.length * 4096 ≤ 625 * tapes.length ∧
      ((∃ i r, (i,r) ∈ qs.zip a.opening.rows ∧ rows i ≠ some r) ∨
       (n ≠ 0 ∧ ∃ z ∈ shifted n rate 4 s cs rs a, z.2 ≠ mle z.1 g) ∨
       ∃ t ∈ exceptional, a.opening.path.indices = (positions t).toArray ∧
         checkSteiner384 (n+rate) (positions t).toArray root
           (a.opening.rows.map rowHash).toArray a.opening.path = true) := by
  intro n s rs qs g agree tapes exceptional small
  refine ⟨stage_hit_count n rate div cs rs rows g small, ?_⟩
  obtain ⟨idx,_,path,alt⟩ := verifySteps_query_cover _ _ _ _ _ _ _ _ _ _ rows candidate div ok
  exact alt.imp_right (fun tail => tail.imp_right fun hit => ⟨_,hit,idx,path⟩)

/-- Equal agreement in all four quarters attains the upper bound.
The same number of good positions, arranged in a prefix, gives zero. -/
theorem stratified_witness :
    let agree := fun i : Nat => decide (i % 8 < 5)
    (fourQueryMass 8 (by decide) agree).eq (ExactRat.mkPos 625 4096) ∧
    (fourQueryMass 8 (by decide) agree).le (fourQueryError (ExactRat.mkPos 5 8)) ∧
    (fourQueryMass 8 (by decide) (fun i => decide (i < 20))).num = 0 := by
  exact ⟨by decide, four_query_udr 3 2 (by decide) (fun i => decide (i % 8 < 5)) (by decide), by decide⟩


/-- Endpoint regression for every salt-derived seed and every old table.
A one-variable final step has four strata of one point each. -/
@[expose] def terminalStep (seed : Digest384) (f : Tab) : Stage :=
  let out := runSCFolded 1 1 seed [] f
  makeStage 0 2 4 (out.1.foldl scNext seed) out.1 (commit 1 2 [f]) out.2
    (child 0 2 out.2).tree.root

theorem terminalStep_accepts (seed : Digest384) (f : Tab) :
    verifySteps 1 1 2 4 seed [] FieldsSoA.gf192Zero [FieldsSoA.gf192One]
      (commit 1 2 [f]).tree.root [terminalStep seed f] = true := by
  have ok := steps_complete 1 1 2 4 seed [] [FieldsSoA.gf192One] [f]
    (by decide) (by decide) rfl (fun _ h => nomatch h) (by decide) (by decide) (by decide)
  obtain ⟨s,w,rs,_,_,run⟩ := replaySC_runSCFolded 1 1 seed [] f
  obtain ⟨_,state,_⟩ := replaySC_trace run
  dsimp only at ok
  rw [Scaled.weighted_one, proveSteps, proveScheduled, show Scaled.width 1 = 1 from rfl] at ok
  simp only [run, state, show remain 1 = 0 from rfl, ↓reduceIte] at ok
  exact ok

/-- An accepted, complete, one-variable terminal step witnesses a real
loss if observation starts only after the commitment. With an empty
prefix even an honest frame must charge a missing row, not a sampling
error. -/
theorem empty_prefix_miss (seed : Digest384) (f : Tab) :
    let a := terminalStep seed f
    let qs := indices 0 2 4 (a.messages.foldl scNext seed) a.root a.ood
    a.opening.path.indices = qs.toArray ∧
    ∃ i r, (i,r) ∈ qs.zip a.opening.rows ∧ (none : Option Payload) ≠ some r := by
  have cover := verifySteps_query_cover 1 1 2 seed [] FieldsSoA.gf192Zero [FieldsSoA.gf192One]
    (commit 1 2 [f]).tree.root (terminalStep seed f) [] (fun _ => none) f (by decide)
    (terminalStep_accepts seed f)
  have charge := verifySteps_sample_charge 1 1 2 seed [] FieldsSoA.gf192Zero [FieldsSoA.gf192One]
    (commit 1 2 [f]).tree.root (terminalStep seed f) [] (fun _ => none) f (by decide)
    (terminalStep_accepts seed f) (show 0 * 8 ≤ 5 * 4 by decide)
  refine ⟨cover.1,?_⟩
  rcases charge.2 with miss | more | ⟨t,hit,_⟩
  · exact miss
  · exact False.elim (more.1 rfl)
  · have h := (List.mem_filter.mp hit).2
    contradiction

/-- Concrete conditional charge for a 32-point oracle with one fixed
subset in each of the four strata. The selected query itself is arbitrary. -/
theorem four_draws_witness (draws : Nat → Nat) :
    0 < queryBlock 3 2 ∧ pickedFour 8 draws ∈ fourTapes 8 ∧
    (fourQueryMass 8 (by decide) (fun i => decide (i % 8 < 5))).le
      (fourQueryError (ExactRat.mkPos 5 8)) ∧
    (fourQueryMass 8 (by decide) (fun i => decide (i % 8 < 5))).num =
      ((fourTapes 8).filter (fourHits (fun i => decide (i % 8 < 5)))).length := by
  refine ⟨pos_block 3 2 (by decide), pickedFour_mem 8 (by decide) draws,
    four_query_bound 8 (by decide) (fun i => decide (i % 8 < 5)) (ExactRat.mkPos 5 8)
      (by decide), ?_⟩
  exact congrArg ExactRat.num (fourQueryMass_eq_tapes 8 (by decide)
    (fun i => decide (i % 8 < 5)))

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
    let tapes := fourTapes (queryBlock 0 2)
    (tapes.filter (fourHits a)).length * 4096 ≤ 625 * tapes.length := by
  exact ⟨partial_count, stage_hit_count 0 2 (by decide) [] []
    (fun i => if i % 2 = 0 then some [[]] else none) (fun _ => FieldsSoA.gf192Zero)
    (Nat.le_trans (Nat.mul_le_mul_right 8 (Nat.le_of_eq partial_count)) (by decide))⟩

/-! ## Exact fibers of the verifier's four-word sampler

For a power-of-two domain, each stratum size divides the size of the
64-bit input alphabet. Enumerating all raw tapes here defines the finite
experiment. The executable receiver only uses `pick` and `indices`. -/

@[expose] def rawStratum (card block i : Nat) :=
  (List.range card).map fun w => pick block (fun _ => w) i

@[expose] def rawTapes (card block : Nat) :=
  let s := rawStratum card block
  pairs (pairs (s 0) (s 1)) (pairs (s 2) (s 3))

theorem rawTapes_length (card block : Nat) : (rawTapes card block).length = card^4 := by
  simp only [rawTapes, pair_length, rawStratum, List.length_map, List.length_range]
  rw [show (4:Nat) = 2*2 from rfl, Nat.pow_mul, Nat.pow_two, Nat.pow_two]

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
of canonical positions has exactly (card / block)^4 preimages. -/
theorem pickedFour_fiber (card block : Nat) (draws : Nat → Nat) (pos : 0 < block)
    (divide : block ∣ card) :
    ((rawTapes card block).filter (fun t => decide (positions t = positions (pickedFour block draws)))).length =
      (card/block)^4 := by
  let coord := fun i x => decide (x = pick block draws i)
  have F : (fun t => decide (positions t = positions (pickedFour block draws))) =
      both (both (coord 0) (coord 1)) (both (coord 2) (coord 3)) := by
    funext t
    apply Bool.eq_iff_iff.mpr
    simp only [positions, pickedFour, decide_eq_true_eq, List.cons.injEq, and_true,
      both, coord, Bool.and_eq_true, and_assoc]
  rw [F, rawTapes]
  simp only [pair_hits, coord, pick_fiber card block _ draws pos divide]
  rw [show (4:Nat) = 2*2 from rfl, Nat.pow_mul, Nat.pow_two, Nat.pow_two]

theorem queryBlock_divides (n rate : Nat) (div : 4 ∣ 2^rate) (cap : n+rate ≤ 64) :
    queryBlock n rate ∣ 2^64 :=
  Nat.dvd_trans (Nat.div_dvd_of_dvd
    (Nat.dvd_trans div (Nat.pow_dvd_pow _ (Nat.le_add_left _ _)))) (Nat.pow_dvd_pow _ cap)

/-- The addresses checked by the byte verifier have the same joint
fiber as every other quartet. This is an exact counting fact about the
map from words. A reduction to independent uniform words is separate. -/
theorem indices_fiber (n rate : Nat) (s root : Digest384) (ood : W)
    (div : 4 ∣ 2^rate) (cap : n+rate ≤ 64) :
    let block := queryBlock n rate
    ((rawTapes (2^64) block).filter (fun t => decide (positions t = indices n rate 4 s root ood))).length =
      (2^64 / block)^4 :=
  pickedFour_fiber (2^64) _ (queryWord (querySeed s root ood))
    (pos_block n rate div) (queryBlock_divides n rate div cap)

/-- Lift the canonical test to arbitrary independent uniform input words
when every stratum has size dividing the word alphabet. -/
theorem raw_agreement (card block : Nat) (divide : block ∣ card)
    (agree : Nat → Bool) :
    ((rawTapes card block).filter (fourHits agree)).length =
      (card/block)^4 * ((fourTapes block).filter (fourHits agree)).length := by
  have h (i : Nat) := raw_hits block (card/block) i agree
  simp only [Nat.div_mul_cancel divide] at h
  simp only [rawTapes, fourHits, pair_hits, h, fourTapes]
  let c := card/block
  rw [Nat.mul_mul_mul_comm c _ c _, Nat.mul_mul_mul_comm c _ c _,
    Nat.mul_mul_mul_comm (c*c) _ (c*c) _, show (4:Nat) = 2*2 from rfl,
    Nat.pow_mul, Nat.pow_two, Nat.pow_two]

theorem word_agreement_bound (n rate : Nat) (div : 4 ∣ 2^rate)
    (cap : n+rate ≤ 64) (agree : Nat → Bool)
    (small : ((List.range (2^(n+rate))).filter agree).length * 8 ≤ 5 * 2^(n+rate)) :
    let raw := rawTapes (2^64) (queryBlock n rate)
    (raw.filter (fourHits agree)).length * 4096 ≤ 625 * raw.length := by
  intro raw
  have h := four_query_udr n rate div agree small
  rw [fourQueryMass_eq_tapes] at h
  let b := queryBlock n rate
  have count : ((fourTapes b).filter (fourHits agree)).length * 4096 ≤
      625 * (fourTapes b).length := h
  let copies := 2^64/b
  have eq : copies^4 * (fourTapes b).length = raw.length := by
    rw [fourTapes_length, ← Nat.mul_pow, rawTapes_length]
    exact congrArg (· ^ 4) (Nat.div_mul_cancel (queryBlock_divides n rate div cap))
  unfold raw
  rw [raw_agreement _ _ (queryBlock_divides n rate div cap), Nat.mul_assoc, ← eq,
    Nat.mul_left_comm 625]
  exact Nat.mul_le_mul_left _ count

/-- Repeated preimages occur once per complete cycle, with no rounding
loss for any input width satisfying the divisibility condition. -/
theorem fiber_witness (f : Nat → Nat) :
    ((rawStratum 4 2 2).filter (fun x => decide (x = pick 2 f 2))).length = 2 ∧
    ((rawTapes 4 2).filter (fun t => decide (positions t = positions (pickedFour 2 f)))).length =
      16 ∧
    ((rawTapes 4 2).filter (fourHits (fun i => decide (i % 2 < 1)))).length =
      2^4 * ((fourTapes 2).filter (fourHits (fun i => decide (i % 2 < 1)))).length :=
  ⟨pick_fiber 4 2 2 f (by decide) (by decide), pickedFour_fiber 4 2 f (by decide) (by decide),
   raw_agreement 4 2 (by decide) _⟩

/-- Every realized transcript at a three-variable, rate-four step selects
one quartet with the exact fiber size, regardless of the supplied OOD
value. The second clause tests a subset with 5/8 agreement. -/
theorem sampled_frame_witness (s root : Digest384) (ood : W) :
    let b := queryBlock 3 2
    let raw := rawTapes (2^64) b
    b ∣ 2^64 ∧
    (raw.filter (fun t => decide (positions t = indices 3 2 4 s root ood))).length =
      (2^64 / b)^4 ∧
    (raw.filter (fourHits (fun i => decide (i%8 < 5)))).length * 4096 ≤ 625 * raw.length :=
  ⟨queryBlock_divides 3 2 (by decide) (by decide),
    indices_fiber 3 2 s root ood (by decide) (by decide),
    word_agreement_bound 3 2 (by decide) (by decide) (fun i => decide (i%8 < 5)) (by decide)⟩

end Aurora.Exec.Scaled384
end
