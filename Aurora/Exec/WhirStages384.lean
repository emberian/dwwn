module
public import Aurora.Exec.WhirStages
import all Aurora.Exec.WhirStages
public import Aurora.Exec.WhirOracle384
import all Aurora.Exec.WhirOracle384
public import Aurora.Exec.WhirSumcheck384

/-!
# Constrained WHIR recursion with 384-bit salted commitments

At a stage boundary the new commitment fixes the folded oracle before
the DEEP challenge. The OOD response then fixes the query seed. One
sample per stratum selects distinct rows of the previous commitment.
They contribute equality constraints to the next sumcheck, or must
agree with the terminal constant on the last stage (WHIR §2.1.3).
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.Scaled384

open Aurora.Prelude Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W Tab Weights Rounds Answers limbs weighted weighted_one total mle
  width remain grow extend extend_ok zip_mem deepPoint deepPoint_length answer)

/-- Per-(stage, row) 384-bit leaf salt supply. `stage = 0` salts the initial
committed oracle; `stage = 1, 2, ...` salts the intermediate folded commitments. -/
abbrev SaltSource := Nat → Nat → Digest384

@[expose] def zeroSaltSource : SaltSource := fun _ _ => default

/-- Deterministic domain-separated per-(stage, row) 384-bit leaf salts derived
from a 384-bit master hiding salt. -/
@[expose] def deriveSaltSource (master : Digest384) : SaltSource :=
  fun stage row => CircuitFS.step master 0x534c5433 [UInt64.ofNat stage, UInt64.ofNat row]

@[expose] def commitSalted (m rate : Nat) (salt : Nat → Digest384) (fs : List Tab) : Oracle :=
  oracleSalted (width m) (remain m) rate salt fs

@[expose] def commit (m rate : Nat) (fs : List Tab) : Oracle :=
  commitSalted m rate (fun _ => default) fs

/-- A distinct stratum per challenge avoids sorting and deduplication.
When the query count divides the domain each stratum has equal width. -/
@[expose] def pick (block : Nat) (draw : Nat → Nat) (i : Nat) :=
  i * block + draw i % block

theorem pick_stratum (block : Nat) (draw : Nat → Nat) (i : Nat) (pos : 0 < block) :
    i * block ≤ pick block draw i ∧ pick block draw i < (i+1) * block := by
  rw [pick, Nat.succ_mul]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ pos) _⟩

private theorem ordered_of_intervals (size q : Nat) (edge select : Nat → Nat)
    (bound : ∀ i, i ≤ q → edge i ≤ size)
    (inside : ∀ i, edge i ≤ select i ∧ select i < edge (i+1)) :
    Steiner384.ordered size 0 ((List.range q).map select) = true := by
  suffices ∀ len start lo, start + len = q → lo ≤ edge start →
      Steiner384.ordered size lo ((List.range' start len).map select) = true by
    rw [List.range_eq_range']
    exact this q 0 0 (Nat.zero_add _) (Nat.zero_le _)
  intro len
  induction len with
  | zero => intros; rfl
  | succ len ih =>
    intro start lo sum prior
    have rest : start + 1 + len = q := (Nat.add_right_comm start 1 len).trans sum
    have limit := bound (start+1) (Nat.le_trans (Nat.le_add_right _ len) (Nat.le_of_eq rest))
    obtain ⟨small,big⟩ := inside start
    rw [List.range'_succ, List.map_cons, Steiner384.ordered]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (Nat.le_trans prior small),decide_eq_true (Nat.lt_of_lt_of_le big limit)⟩,
      ih _ _ rest big⟩

theorem strata_ordered (h q : Nat) (draw : Nat → Nat)
    (hq : 0 < q) (div : q ∣ 2^h) :
    Steiner384.ordered (2^h) 0 ((List.range q).map (pick (2^h/q) draw)) = true := by
  have pos := Nat.div_pos (Nat.le_of_dvd Nat.one_le_two_pow div) hq
  exact ordered_of_intervals _ _ (fun i => i * (2^h/q)) _
    (fun _ hi => Nat.le_trans (Nat.mul_le_mul_right _ hi) (Nat.mul_div_le _ _))
    (fun i => pick_stratum _ draw i pos)

theorem strata_fit (h q : Nat) (draw : Nat → Nat) (hq : 0 < q) (div : q ∣ 2^h) :
    ∀ i ∈ (List.range q).map (pick (2^h/q) draw), i < 2^h := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  have lt := (pick_stratum _ draw j (Nat.div_pos (Nat.le_of_dvd Nat.one_le_two_pow div) hq)).2
  exact Nat.lt_of_lt_of_le lt (Nat.le_trans
    (Nat.mul_le_mul_right _ (List.mem_range.mp hj)) (Nat.mul_div_le _ _))

theorem remain_lt {m : Nat} (hm : 0 < m) : remain m < m :=
  Nat.sub_lt hm (Nat.le_min.mpr ⟨by decide, hm⟩)

theorem folded_cap {m rate : Nat} (hm : 0 < m) (cap : m+rate ≤ 63) :
    remain m + grow rate ≤ 63 := by
  have lt := Nat.add_le_add_right (remain_lt hm) rate
  rw [Nat.succ_add] at lt
  exact Nat.le_trans lt cap


/-- The next oracle is committed before this extension-field draw. -/
@[expose] def draw (s root : Digest384) :=
  CircuitFS.step s 0x4f4f44 (CircuitFS.words root)

@[expose] def outside (s : Digest384) : W :=
  ⟨s.w0,s.w1,if s.w2 = 0 then 1 else s.w2⟩

theorem outside_w2_ne_zero (s : Digest384) : (outside s).w2 ≠ 0 := by
  dsimp only [outside]
  split
  · decide
  · assumption

theorem outside_ne_zero (s : Digest384) : outside s ≠ gf192Zero :=
  fun h => outside_w2_ne_zero s (congrArg GF192Word.w2 h)

theorem deep_ne_coset (s : Digest384) (n rate i : Nat) :
    deepPoint (n+1) (outside s) ≠ cosetPoint (n+1) rate i := by
  apply Scaled.deepPoint_ne_codePoint
  exact outside_w2_ne_zero s

/-- The query seed contains the entire digest and all three limbs of the OOD response. -/
@[expose] def querySeed (s root : Digest384) (ood : W) :=
  CircuitFS.step (draw s root) 0x594f4f44 (limbs ood)

@[expose] def queryWord (seed : Digest384) (i : Nat) :=
  (CircuitFS.step seed 0x515259 [UInt64.ofNat i]).w0.toNat

/-- Distribute any remainder among the first strata. The usual power-of-two
case uses the same equal-width sampler as the four-query circuit protocol.
An uneven override has a small modulus bias and is for measurements only. -/
@[inline, expose] def stratumEdge (size q i : Nat) :=
  i * (size / q) + min i (size % q)

@[expose] def selectRow (size q : Nat) (word : Nat → Nat) : Nat → Nat :=
  if q = 2^q.log2 then pick (size / q) word else
    fun i =>
      let lo := stratumEdge size q i
      lo + word i % (stratumEdge size q (i+1) - lo)

theorem stratumEdge_end {size q : Nat} (hq : 0 < q) : stratumEdge size q q = size := by
  rw [stratumEdge, Nat.min_eq_right (Nat.le_of_lt (Nat.mod_lt _ hq)), Nat.add_comm,
    Nat.mod_add_div]

@[expose] def indices (n rate q : Nat) (s root : Digest384) (ood : W) : List Nat :=
  (List.range q).map (selectRow (2^(n+rate)) q (queryWord (querySeed s root ood)))

theorem indices_length (n rate q : Nat) (s root : Digest384) (ood : W) :
    (indices n rate q s root ood).length = q := by
  rw [indices, List.length_map, List.length_range]

theorem indices_ordered_le {n rate q : Nat} (hq : 0 < q) (fit : q ≤ 2^(n+rate))
    (s root : Digest384) (ood : W) :
    Steiner384.ordered (2^(n+rate)) 0 (indices n rate q s root ood) = true := by
  unfold indices selectRow
  split
  · rename_i p
    apply strata_ordered _ _ _ hq
    rw [p] at fit ⊢
    exact Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp fit)
  · let size := 2^(n+rate)
    have pos : 0 < size / q := Nat.div_pos fit hq
    apply ordered_of_intervals _ _ (stratumEdge size q)
    · intro i hi
      exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right (size/q) hi)
        (Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) hi, Nat.min_le_right _ _⟩)) (Nat.le_of_eq (stratumEdge_end hq))
    · intro i
      have inc : stratumEdge size q i < stratumEdge size q (i+1) := by
        unfold stratumEdge
        rw [Nat.succ_mul]
        exact Nat.add_lt_add_of_lt_of_le (Nat.lt_add_of_pos_right pos)
          (Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.le_succ _), Nat.min_le_right _ _⟩)
      refine ⟨Nat.le_add_right _ _, ?_⟩
      exact Nat.lt_of_lt_of_eq (Nat.add_lt_add_left (Nat.mod_lt _ (Nat.sub_pos_of_lt inc)) _)
        (Nat.add_sub_of_le (Nat.le_of_lt inc))

theorem indices_ordered {q rate : Nat} (hq : 0 < q) (div : q ∣ 2^rate)
    (n : Nat) (s root : Digest384) (ood : W) :
    Steiner384.ordered (2^(n+rate)) 0 (indices n rate q s root ood) = true :=
  indices_ordered_le hq (Nat.le_of_dvd Nat.one_le_two_pow
    (Nat.dvd_trans div (Nat.pow_dvd_pow _ (Nat.le_add_left _ _)))) s root ood

theorem indices_fit {q rate : Nat} (hq : 0 < q) (div : q ∣ 2^rate)
    (n : Nat) (s root : Digest384) (ood : W) :
    ∀ i ∈ indices n rate q s root ood, i < 2^(n+rate) :=
  ordered_lt (indices_ordered hq div n s root ood)

/-- Saturate oversized requests at a complete opening of the current oracle. -/
@[expose] def stageCount (n rate q : Nat) := min q (2^(n+rate))

theorem stageCount_le (n rate q : Nat) : stageCount n rate q ≤ q :=
  Nat.min_le_left _ _

theorem stageCount_fit {q : Nat} (hq : 0 < q) (n rate : Nat) :
    0 < stageCount n rate q ∧ stageCount n rate q ≤ 2^(n+rate) :=
  ⟨Nat.lt_min.mpr ⟨hq, Nat.one_le_two_pow⟩, Nat.min_le_right _ _⟩

/-- Saturating the domain opens every row in canonical order, independently
of the transcript. This case needs no sampling-error charge. -/
theorem indices_full {n rate q : Nat} (full : 2^(n+rate) ≤ q)
    (s root : Digest384) (ood : W) :
    indices n rate (stageCount n rate q) s root ood = List.range (2^(n+rate)) := by
  have power : 2^(n+rate) = 2^(2^(n+rate)).log2 := by rw [Nat.log2_two_pow]
  have single (word : Nat → Nat) : pick 1 word = id := by
    funext i
    simp [pick, Nat.mod_one]
  rw [stageCount, Nat.min_eq_right full, indices, selectRow, ite_eq_left power,
    Nat.div_self Nat.one_le_two_pow, single, List.map_id]

structure Stage where
  messages : Rounds
  root : Digest384
  ood : W
  opening : Opening
  deriving Inhabited, Repr, DecidableEq

@[expose] def shifted (n rate q : Nat) (s : Digest384) (cs rs : List W) (a : Stage) : Answers :=
  ((indices n rate q s a.root a.ood).zip a.opening.rows).map fun (i,row) =>
    (cosetPoint n rate i, answer cs rs row)

@[expose] def fresh (n rate q : Nat) (s : Digest384) (cs rs : List W) (a : Stage) : Answers :=
  (deepPoint n (outside (draw s a.root)), a.ood) :: shifted n rate q s cs rs a

@[expose] def continueWith (n rate q : Nat) (s : Digest384) (cs rs : List W)
    (a : Stage) (ws : Weights) (v : W) : Digest384 × Weights × W :=
  let responses := fresh n rate q s cs rs a
  let seed := CircuitFS.step (querySeed s a.root a.ood) 0x424154
    (responses.tail.flatMap fun z => limbs z.2)
  let beta := CircuitFS.sample seed
  (seed, extend beta beta responses ws v)

@[expose] def childSalted (n rate : Nat) (salt : Nat → Digest384) (g : Tab) : Oracle :=
  if n = 0 then singleOracle (g 0)
  else commitSalted n (grow rate) salt [g]

@[expose] def child (n rate : Nat) (g : Tab) : Oracle :=
  childSalted n rate (fun _ => default) g

@[expose] def makeStage (n rate q : Nat) (s : Digest384) (msgs : Rounds)
    (o : Oracle) (g : Tab) (root : Digest384) : Stage :=
  let v := mle (deepPoint n (outside (draw s root))) g
  ⟨msgs, root, v, reveal o (indices n rate q s root v)⟩

/-- The same equations handle the OOD response and every sampled code coordinate. -/
theorem fresh_exact_le_salted (k n rate q : Nat) (salt : Nat → Digest384) (s : Digest384)
    (cs rs : List W) (msgs : Rounds) (fs : List Tab) (g : Tab) (root : Digest384)
    (hq : 0 < q) (fit : q ≤ 2^(n+rate)) (hk : rs.length = k)
    (hg : g = rs.foldl (fun f x => Scaled.bind x f) (weighted cs fs)) :
    let a := makeStage n rate q s msgs (oracleSalted k n rate salt fs) g root
    ∀ t ∈ fresh n rate q s cs rs a, t.1.length = n ∧ t.2 = mle t.1 g := by
  intro a t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact ⟨deepPoint_length _ _, rfl⟩
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    have h := zip_mem (oracleSalted k n rate salt fs).row (indices n rate q s root a.ood) u hu
    refine ⟨cosetPoint_length _ _ _, ?_⟩
    change answer cs rs u.2 = mle (cosetPoint n rate u.1) g
    rw [h.2, answer_eq_salted k n rate salt cs rs fs hk _
      (ordered_lt (indices_ordered_le hq fit s root a.ood) _ h.1), hg]

theorem fresh_exact_le (k n rate q : Nat) (s : Digest384) (cs rs : List W) (msgs : Rounds)
    (fs : List Tab) (g : Tab) (root : Digest384) (hq : 0 < q) (fit : q ≤ 2^(n+rate))
    (hk : rs.length = k) (hg : g = rs.foldl (fun f x => Scaled.bind x f) (weighted cs fs)) :
    let a := makeStage n rate q s msgs (oracle k n rate fs) g root
    ∀ t ∈ fresh n rate q s cs rs a, t.1.length = n ∧ t.2 = mle t.1 g :=
  fresh_exact_le_salted k n rate q (fun _ => default) s cs rs msgs fs g root hq fit hk hg

theorem fresh_exact (k n rate q : Nat) (s : Digest384) (cs rs : List W) (msgs : Rounds)
    (fs : List Tab) (g : Tab) (root : Digest384) (hq : 0 < q) (div : q ∣ 2^rate)
    (hk : rs.length = k) (hg : g = rs.foldl (fun f x => Scaled.bind x f) (weighted cs fs)) :
    let a := makeStage n rate q s msgs (oracle k n rate fs) g root
    ∀ t ∈ fresh n rate q s cs rs a, t.1.length = n ∧ t.2 = mle t.1 g :=
  fresh_exact_le k n rate q s cs rs msgs fs g root hq
    (Nat.le_of_dvd Nat.one_le_two_pow (Nat.dvd_trans div (Nat.pow_dvd_pow _ (Nat.le_add_left _ _)))) hk hg

private theorem continue_ok_salted (k n rate q : Nat) (salt : Nat → Digest384) (s : Digest384)
    (cs rs : List W) (msgs : Rounds) (fs : List Tab) (g : Tab) (root : Digest384) (ws : Weights)
    (hq : 0 < q) (fit : q ≤ 2^(n+rate))
    (hk : rs.length = k) (hg : g = rs.foldl (fun f x => Scaled.bind x f) (weighted cs fs))
    (hw : ∀ t ∈ ws, t.2.length = n) :
    let a := makeStage n rate q s msgs (oracleSalted k n rate salt fs) g root
    let z := continueWith n rate q s cs rs a ws (total ws g)
    (∀ t ∈ z.2.1, t.2.length = n) ∧ z.2.2 = total z.2.1 g := by
  apply extend_ok _ _ _ _ _ _ hw
  exact fresh_exact_le_salted k n rate q salt s cs rs msgs fs g root hq fit hk hg

/-- Check every shift once all variables have been eliminated. -/
@[expose] def finish (rate q : Nat) (s : Digest384) (cs rs : List W) (a : Stage)
    (ws : Weights) (v : W) : Bool :=
  digest384Eq a.root (rowHash [[a.ood]]) &&
    v == Scaled.Gruen.fastTotal ws (fun _ => a.ood) &&
    (fresh 0 rate q s cs rs a).all fun t => t.2 == a.ood

private theorem finish_ok_salted (k rate q : Nat) (salt childSalt : Nat → Digest384)
    (s : Digest384) (cs rs : List W) (msgs : Rounds) (fs : List Tab) (g : Tab) (ws : Weights)
    (hq : 0 < q) (fit : q ≤ 2^(0+rate))
    (hk : rs.length = k) (hg : g = rs.foldl (fun f x => Scaled.bind x f) (weighted cs fs))
    (hw : ∀ t ∈ ws, t.2.length = 0) :
    finish rate q s cs rs
      (makeStage 0 rate q s msgs (oracleSalted k 0 rate salt fs) g
        (childSalted 0 rate childSalt g).tree.root)
      ws (total ws g) = true := by
  have he : total ws g = total ws (fun _ => g 0) := by
    induction ws with
    | nil => rfl
    | cons t ts ih =>
      obtain ⟨c,x⟩ := t
      have hx : x = [] := List.eq_nil_of_length_eq_zero (hw _ (.head _))
      subst x
      rw [total, total, ih (fun t h => hw t (.tail _ h))]
      rfl
  simp only [finish, Scaled.Gruen.fastTotal_eq, Bool.and_eq_true, digest384Eq_eq_true_iff, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨singleOracle_root _,he⟩,?_⟩
  intro t ht
  obtain ⟨l,value⟩ := fresh_exact_le_salted k 0 rate q salt s cs rs msgs fs g
    (childSalted 0 rate childSalt g).tree.root hq fit hk hg t ht
  rw [value, List.eq_nil_of_length_eq_zero l]
  rfl

/-- Salted WHIR schedule: stage index `stageIdx` selects `salts (stageIdx + 1)`
for the next folded commitment (`salts 0` salted the initial commitment `o`). -/
@[expose] def proveScheduledSalted (salts : SaltSource) :
    Nat → Nat → Nat → Nat → Nat → Digest384 → Weights → W → List W → Oracle → Tab → List Stage
  | 0, _, _, _, _, _, _, _, _, _, _ => []
  | fuel+1, stageIdx, m, rate, q, seed, ws, v, cs, o, f =>
    let out := runSCFolded (width m) m seed ws f
    match replaySC (width m) seed ws v out.1 with
    | none => []
    | some (s,ws',v',rs) =>
      let n := remain m
      let count := stageCount n rate q
      let next := childSalted n rate (salts (stageIdx + 1)) out.2
      let a := makeStage n rate count s out.1 o out.2 next.tree.root
      if n = 0 then [a] else
        let z := continueWith n rate count s cs rs a ws' v'
        a :: proveScheduledSalted salts fuel (stageIdx + 1) n (grow rate) q
          z.1 z.2.1 z.2.2 [gf192One] next out.2

/-- One schedule for every opening in the tree. The prover keeps the committed
oracle between rounds. Only the openings are retained in the transcript. -/
@[expose] def proveScheduled (fuel m rate q : Nat) (seed : Digest384) (ws : Weights)
    (v : W) (cs : List W) (o : Oracle) (f : Tab) : List Stage :=
  proveScheduledSalted zeroSaltSource fuel 0 m rate q seed ws v cs o f

/-- Witness-free replay. No message specifies the expected height, width,
query count, commitment addressed by an opening or recursion depth. The
query budget `q` is the caller's; the proof cannot lower it. -/
@[expose] def verifyScheduled : Nat → Nat → Nat → Nat → Digest384 → Weights → W →
    List W → Digest384 → List Stage → Bool
  | 0, _, _, _, _, _, _, _, _, _ => false
  | _+1, _, _, _, _, _, _, _, _, [] => false
  | fuel+1, m, rate, q, seed, ws, v, cs, root, a::rest =>
    match replaySC (width m) seed ws v a.messages with
    | none => false
    | some (s,ws',v',rs) =>
      let n := remain m
      let count := stageCount n rate q
      let is := indices n rate count s a.root a.ood
      authentic (width m) (n+rate) cs.length root is a.opening &&
        if n = 0 then rest.isEmpty && finish rate count s cs rs a ws' v'
        else
          let z := continueWith n rate count s cs rs a ws' v'
          verifyScheduled fuel n (grow rate) q z.1 z.2.1 z.2.2 [gf192One] a.root rest

set_option maxHeartbeats 800000 in
/-- Completeness at every positive budget, every expansion rate, and every
384-bit per-leaf salt supply. -/
theorem steps_complete_salted (salts : SaltSource) (fuel stageIdx m rate q : Nat)
    (seed : Digest384) (ws : Weights) (cs : List W) (fs : List Tab)
    (hm : 0 < m) (hf : m ≤ fuel) (hc : cs.length = fs.length)
    (hw : ∀ t ∈ ws, t.2.length = m)
    (cap : m + rate ≤ 63) (hq : 0 < q) :
    let f := weighted cs fs
    let o := commitSalted m rate (salts stageIdx) fs
    verifyScheduled fuel m rate q seed ws (total ws f) cs o.tree.root
      (proveScheduledSalted salts fuel stageIdx m rate q seed ws (total ws f) cs o f) = true := by
  induction fuel generalizing stageIdx m rate seed ws cs fs with
  | zero => exact False.elim (Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hm hf))
  | succ fuel ih =>
    let f := weighted cs fs
    let o := commitSalted m rate (salts stageIdx) fs
    let out := runSCFolded (width m) m seed ws f
    obtain ⟨s, w, rs, hk, hg, hr⟩ := replaySC_runSCFolded (width m) m seed ws f
    have hw' : ∀ t ∈ w, t.2.length = remain m := replaySC_lengths hw hr
    let n := remain m
    let count := stageCount n rate q
    obtain ⟨pos,bound⟩ := stageCount_fit hq n rate
    let nx := childSalted n rate (salts (stageIdx + 1)) out.2
    let a := makeStage n rate count s out.1 o out.2 nx.tree.root
    have ha : authentic (width m) (n+rate) cs.length o.tree.root
        (indices n rate count s a.root a.ood) a.opening = true := by
      rw [hc]
      have hcap : n + rate ≤ 64 := Nat.le_trans
        (Nat.add_le_add_right (Nat.le_of_lt (remain_lt hm)) rate) (Nat.le_trans cap (by decide))
      exact authentic_reveal_salted _ _ _ _ _ _ hcap
        (by rw [indices_length]; exact pos) (indices_ordered_le pos bound _ _ _)
    dsimp only
    dsimp only [f] at hr
    simp only [proveScheduledSalted, hr]
    by_cases h : remain m = 0
    · simp only [h, ↓reduceIte, verifyScheduled, makeStage, hr, List.isEmpty_nil, Bool.true_and]
      dsimp only [a, nx, count, n, makeStage, o, commitSalted] at ha
      rw [h] at ha hw'
      simp only [commitSalted, h]
      exact Bool.and_eq_true_iff.mpr ⟨ha, finish_ok_salted (width m) rate _
        (salts stageIdx) (salts (stageIdx + 1)) s cs rs out.1 fs out.2 w
        (stageCount_fit hq 0 rate).1 (stageCount_fit hq 0 rate).2 hk hg hw'⟩
    · simp only [h, ↓reduceIte, verifyScheduled, makeStage, hr]
      refine Bool.and_eq_true_iff.mpr ⟨ha, ?_⟩
      let z := continueWith n rate count s cs rs a w (total w out.2)
      obtain ⟨hlen,hv⟩ := continue_ok_salted (width m) n rate count (salts stageIdx)
        s cs rs out.1 fs out.2 nx.tree.root w pos bound hk hg hw'
      have hlt := remain_lt hm
      have indStep := ih (stageIdx + 1) n (grow rate) z.1 z.2.1 [gf192One] [out.2]
        (Nat.pos_of_ne_zero h) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hf)) rfl hlen
        (folded_cap hm cap)
      dsimp only at indStep
      change z.2.2 = total z.2.1 out.2 at hv
      rw [weighted_one, ← hv] at indStep
      have en : nx = commitSalted n (grow rate) (salts (stageIdx + 1)) [out.2] := by
        unfold nx childSalted
        exact ite_eq_right h
      rw [← en] at indStep
      exact indStep

theorem steps_complete (fuel m rate q : Nat) (seed : Digest384) (ws : Weights)
    (cs : List W) (fs : List Tab) (hm : 0 < m) (hf : m ≤ fuel) (hc : cs.length = fs.length)
    (hw : ∀ t ∈ ws, t.2.length = m)
    (cap : m + rate ≤ 63) (hq : 0 < q) :
    let f := weighted cs fs
    let o := commit m rate fs
    verifyScheduled fuel m rate q seed ws (total ws f) cs o.tree.root
      (proveScheduled fuel m rate q seed ws (total ws f) cs o f) = true :=
  steps_complete_salted zeroSaltSource fuel 0 m rate q seed ws cs fs hm hf hc hw cap hq

/-- At every successful stage the whole compression input is fixed before
sampling indices. The claimed terminal value agrees with the running
sum and all the corresponding folds of authenticated responses. The number
of opened rows is the schedule's, never the sender's. -/
@[expose] def StageTrace (q : Nat) : Nat → Nat → Digest384 → Weights → W →
    List W → Digest384 → List Stage → Prop
  | _, _, _, _, _, _, _, [] => False
  | m, rate, seed, ws, v, cs, root, a::rest =>
    let n := remain m
    let count := stageCount n rate q
    let s := a.messages.foldl scNext seed
    let rs := (a.messages.scanl scNext seed).tail.map CircuitFS.sample
    let qs := indices n rate count s a.root a.ood
    let mp := a.opening.path
    a.messages.length = width m ∧
    a.opening.rows.length = count ∧
    a.opening.salts.length = count ∧
    mp.indices = qs.toArray ∧
    checkSteiner384 (n+rate) qs.toArray root (leafDigests a.opening) mp = true ∧
    ∃ ws' v', replaySC (width m) seed ws v a.messages = some (s,ws',v',rs) ∧
      if n = 0 then
        rest = [] ∧ a.root = rowHash [[a.ood]] ∧ v' = total ws' (fun _ => a.ood) ∧
        ∀ z ∈ shifted 0 rate count s cs rs a, z.2 = a.ood
      else
        let z := continueWith n rate count s cs rs a ws' v'
        StageTrace q n (grow rate) z.1 z.2.1 z.2.2 [gf192One] a.root rest

theorem verifyScheduled_trace (fuel m rate q : Nat) (seed : Digest384) (ws : Weights)
    (v : W) (cs : List W) (root : Digest384) (stages : List Stage)
    (ok : verifyScheduled fuel m rate q seed ws v cs root stages = true) :
    StageTrace q m rate seed ws v cs root stages := by
  induction fuel generalizing m rate seed ws v cs root stages with
  | zero => cases ok
  | succ fuel ih =>
    cases stages with
    | nil => cases ok
    | cons a rest =>
      rw [verifyScheduled] at ok
      cases he : replaySC (width m) seed ws v a.messages with
      | none => rw [he] at ok; cases ok
      | some out =>
        obtain ⟨s,w,x,rs⟩ := out
        obtain ⟨count,hseed,hcoins⟩ := replaySC_trace he
        subst s rs
        rw [he] at ok
        obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨shapes,valid⟩ := Bool.and_eq_true_iff.mp ha
        obtain ⟨lens,_⟩ := Bool.and_eq_true_iff.mp shapes
        obtain ⟨lenR,lenS⟩ := Bool.and_eq_true_iff.mp lens
        have len := (Scaled.fits_iff _ _).mp lenR
        have slen := (Scaled.fits_iff _ _).mp lenS
        rw [indices_length] at len slen
        have idx := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2
        rw [StageTrace]
        refine ⟨count,len,slen,idx,valid,w,x,he,?_⟩
        dsimp only at hb ⊢
        split at hb
        · rename_i last
          rw [ite_eq_left last]
          simp only [finish, Scaled.Gruen.fastTotal_eq, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq,
            digest384Eq_eq_true_iff, List.all_eq_true] at hb
          exact ⟨hb.1,hb.2.1.1,hb.2.1.2, fun z hz => hb.2.2 z (.tail _ hz)⟩
        · rename_i more
          rw [ite_eq_right more]
          exact ih _ _ _ _ _ _ _ _ hb

/-- The schedule's row count at a power-of-two budget is itself a power of two:
the full budget, or the whole domain. -/
theorem stageCount_pow (n rate k : Nat) :
    stageCount n rate (2^k) = 2^(min k (n+rate)) := by
  rw [stageCount]
  rcases Nat.le_total k (n+rate) with h | h
  · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.pow_le_pow_right (by decide) h)]
  · rw [Nat.min_eq_right h, Nat.min_eq_right (Nat.pow_le_pow_right (by decide) h)]

end Aurora.Exec.Scaled384
end
