module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.CircuitAlphabet
public import Aurora.Exec.CircuitWholeViewZk
import all Aurora.Exec.CircuitWholeViewZk
public import Aurora.Prob.OwlAgility.SaltedRows
import all Aurora.Prob.OwlAgility.Emulation

/-!
# Salted Stage-0 commitments in the classical random-oracle model

`Scaled384.rowHashSalted salt row` hashes a tag, the salt and the row, with no row index.
In the real experiment `realRo` one uniform table answers both the prover's leaf hashes,
at the keys `leafKey` (the salt and the encoded row), and the observer's direct queries.
A second table answers statement and root challenges, whose frames carry another tag
(`Rom.frame_ne_salted_leaf_preimage`). The observer receives the whole proof built from
the leaf digests it reads there, Fiat–Shamir query set included. In `idealRo` the leaf
digests are fresh, the proof is the other witness's proof under the translation of
`CircuitWholeViewZk`, and the table holds only the opened leaves, read from the proof.

`whole_view_tv` bounds the distance by `(N(N-1)/2 + n·q)/2^384` for `N` leaves, `n` of
them unopened, and `q` direct queries. The first term pays for salt collisions: two
leaves with equal salts and equal rows have equal digests in the real experiment. With
distinct salts the leaf keys are distinct, and reading them from a uniform table is the
same as installing fresh digests there (`SaltedRows.salts_swap_at_keys_tv_zero`). The
transcript reads the salts of opened leaves only (`transcript_agree`), so the hidden
salts can be drawn afresh once the query set is fixed, and each hidden leaf then costs
`q/2^384` (`program_tv`).

Salts are uniform in the model. The prover derives them from one master salt by a Keccak
expansion (`Scaled384.deriveSaltSource`); no pseudorandomness claim is made for that
expansion or for Keccak.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.Circuit384.Stage0Rom
open Aurora.Prelude Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (Tab Payload remain)
open Aurora.Proof.ProvableCircuit
open Aurora.Proof.MBP
open Aurora.Prob.OwlAgility Aurora.Prob.FinProb

section
set_option exponentiation.threshold 384

/-- Interpret a uniform oracle reply as six little-endian words, in the
same order as the two successive three-word circuit alphabet symbols. -/
@[expose] def digestOf (i : Fin (2^384)) : Digest384 :=
  let lo := challengeWord (i.val % 2^192)
  let hi := challengeWord (i.val / 2^192)
  ⟨lo.w0, lo.w1, lo.w2, hi.w0, hi.w1, hi.w2⟩

@[expose] def digestCode (x : Digest384) : Fin (2^384) :=
  let lo := challengeNat (CircuitFS.sample x)
  let hi := challengeNat ⟨x.w3, x.w4, x.w5⟩
  ⟨lo + 2^192 * hi, by
    have step : lo + 2^192 * hi < 2^192 * (hi + 1) := by
      rw [Nat.mul_succ, Nat.add_comm]
      exact Nat.add_lt_add_left (challengeNat_lt _) _
    exact Nat.lt_of_lt_of_le step (Nat.mul_le_mul_left _ (challengeNat_lt _))⟩

@[simp] theorem digestOf_digestCode (x : Digest384) : digestOf (digestCode x) = x := by
  have pos : 0 < 2^192 := Nat.pow_pos (by decide)
  simp only [digestOf, digestCode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (challengeNat_lt _),
    Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt (challengeNat_lt _), Nat.zero_add,
    challengeWord_challengeNat, CircuitFS.sample]

@[simp] theorem digestCode_digestOf (i : Fin (2^384)) : digestCode (digestOf i) = i := by
  have pos : 0 < 2^192 := Nat.pow_pos (by decide)
  have hi : i.val / 2^192 < 2^192 := (Nat.div_lt_iff_lt_mul pos).mpr i.isLt
  apply Fin.ext
  change challengeNat (challengeWord (i.val % 2^192)) +
    2^192 * challengeNat (challengeWord (i.val / 2^192)) = i.val
  rw [challengeNat_challengeWord _ (Nat.mod_lt _ pos), challengeNat_challengeWord _ hi,
    Nat.mod_add_div]

end

section Programming
variable {s d r : Nat}

abbrev Test (s d r : Nat) := OracleComp (PrfRoIn s d) (PrfRoOut s d r) Bool
abbrev Table (s d r : Nat) := Fin (s * d) → Fin r

@[expose] def install (H : Table s d r) (k : Fin s) (x : Fin d) (y : Fin r) :
    Table s d r :=
  fun i => if i = packSeedDom k x then y else H i

/-- Install each output at an independently sampled salt. -/
@[expose] def program (hs : 0 < s) (F : Fin d → Fin r) (t : Test s d r) :
    Table s d r → List (Fin d × Fin r) → SampleDist Bool
  | H, [] => .pure (runPrfOnTables F H t)
  | H, (x,y) :: xs => (uniformFin s hs).bind fun k => program hs F t (install H k x y) xs

private theorem offTrace (F : Fin d → Fin r) (H : Table s d r) (k : Fin s)
    (x : Fin d) (y : Fin r) (t : Test s d r)
    (miss : k ∉ tracePrfInrSeeds F H t) :
    runPrfOnTables F (install H k x y) t = runPrfOnTables F H t := by
  induction t with
  | pure => rfl
  | query op cont ih =>
    cases op with
    | inl z => exact ih (F z) miss
    | inr p =>
      obtain ⟨a,b⟩ := p
      rw [tracePrfInrSeeds, List.mem_cons, not_or] at miss
      have ne : packSeedDom a b ≠ packSeedDom k x :=
        fun e => miss.1 (packSeedDom_inj (Nat.zero_lt_of_lt b.isLt) e).1.symm
      have eq : install H k x y (packSeedDom a b) = H (packSeedDom a b) := ite_eq_right ne
      rw [runPrfOnTables, runPrfOnTables, eq]
      exact ih _ miss.2

private theorem bindPure {α : Type} (D : SampleDist α) (f : α → Bool) :
    (SampleDist.tv (D.map f) (D.bind fun a => .pure (f a))).num = 0 := by
  rw [tv_zero_iff_forall_mass]
  intro obs
  rw [mass_map_local, bind_mass_local]
  simp only [show ∀ b : Bool, (SampleDist.pure b).card = 1 from fun _ => rfl,
    Nat.div_one, SampleDist.mass, listSumNat_map_mul_right]
  change _ * (D.card * _) = _ * D.card
  ac_rfl

private theorem countMiss (p : Fin s → Bool) (xs : List (Fin s))
    (h : ∀ k, p k = true → k ∈ xs) :
    ((finRange s).filter p).length ≤ xs.length := by
  rw [filter_length_eq_sum]
  induction xs generalizing p with
  | nil =>
    exact Nat.le_of_eq (listSumNat_map_eq_zero _ _ fun k _ => ite_eq_right (fun e => nomatch h k e))
  | cons x xs ih =>
    let q := fun k => p k && !(x == k)
    have hq : ∀ k, q k = true → k ∈ xs := by
      intro k hk
      simp only [q, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hk
      exact (List.mem_cons.mp (h k hk.1)).resolve_left (Ne.symm hk.2)
    refine Nat.le_trans (listSumNat_map_le _ _ (fun k =>
      (if x = k then 1 else 0) + (if q k then 1 else 0)) ?_) ?_
    · intro k _
      by_cases he : x = k <;> simp [he, q] <;> split <;> decide
    rw [listSumNat_map_add, listSumNat_map_single _ (nodup_finRange s) x (mem_finRange x) 1,
      Nat.add_comm 1, List.length_cons]
    exact Nat.succ_le_succ (ih q hq)

private theorem oneProgram (hs : 0 < s) (F : Fin d → Fin r) (H : Table s d r)
    (x : Fin d) (y : Fin r) (t : Test s d r) {B : OracleBudget} (ht : WithinBudget B t) :
    QProb.le (SampleDist.tv
      ((uniformFin s hs).bind fun k => .pure (runPrfOnTables F (install H k x y) t))
      (.pure (runPrfOnTables F H t))) (roPrfAdvBound B.qRight s hs) := by
  let a := fun k => runPrfOnTables F (install H k x y) t
  let b := runPrfOnTables F H t
  apply approxCoupling_eq_tv_le
  refine ⟨(uniformFin s hs).map (fun k => (a k,b)), bindPure _ a, ?_, ?_⟩
  · rw [tv_zero_iff_forall_mass]
    intro obs
    rw [mass_map_local, mass_map_local]
    dsimp only
    rw [mass_const_local]
    have hb : (SampleDist.pure b).mass obs = obs b := by
      simp [SampleDist.mass, SampleDist.vals, SampleDist.pure, finRange, listSumNat]
    change _ * 1 = (SampleDist.pure b).mass obs * (uniformFin s hs).card
    rw [hb, Nat.mul_one, Nat.mul_comm]
  · change ((finRange s).filter (fun k => !(a k == b))).length * s ≤ B.qRight * s
    refine Nat.mul_le_mul_right s (Nat.le_trans (countMiss _ _ ?_)
      (tracePrfInrSeeds_length_le ht F H))
    intro k hk
    by_cases hit : k ∈ tracePrfInrSeeds F H t
    · exact hit
    · simp [a, b, offTrace F H k x y t hit] at hk

/-- Conditional game hop. The rows to be hidden can depend on all outputs
and public coins. No resampling of the query set or conditioning loss occurs. -/
theorem program_tv (hs : 0 < s) (F : Fin d → Fin r) (H : Table s d r)
    (xs : List (Fin d × Fin r)) (t : Test s d r) {B : OracleBudget} (ht : WithinBudget B t) :
    QProb.le (SampleDist.tv (program hs F t H xs) (.pure (runPrfOnTables F H t)))
      (roPrfAdvBound (xs.length * B.qRight) s hs) := by
  induction xs generalizing H with
  | nil => exact sampleDist_tv_zero_le (sampleDist_tv_self _)
  | cons xy xs ih =>
    obtain ⟨x,y⟩ := xy
    rw [program]
    let mid := (uniformFin s hs).bind fun k => SampleDist.pure (runPrfOnTables F (install H k x y) t)
    refine QProb.le_trans (sampleDistTv_triangle _ mid _) ?_
    refine QProb.le_trans (QProb.add_le_add
      (sampleDist_tv_bind_le_of_pointwise _ _ _ _ (fun k _ => ih (install H k x y)))
      (oneProgram hs F H x y t ht)) ?_
    unfold QProb.le QProb.add Aurora.Proof.Soundcalc.ExactRat.le Aurora.Proof.Soundcalc.ExactRat.add
    simp only [roPrfAdvBound, List.length_cons, Nat.succ_mul]
    rw [← Nat.add_mul, Nat.mul_assoc]
    exact Nat.le_refl _

/-- A fold of writes keeps an entry that no write changes. -/
theorem foldl_keep {α : Type} (step : Table s d r → α → Table s d r) (idx : Fin (s * d))
    (c : Fin r) : ∀ (es : List α) (H : Table s d r),
      (∀ e ∈ es, ∀ h : Table s d r, h idx = c → step h e idx = c) →
      H idx = c → es.foldl step H idx = c
  | [], _, _, h0 => h0
  | e :: es, H, hs, h0 =>
    foldl_keep step idx c es (step H e) (fun e' he' => hs e' (List.mem_cons.mpr (Or.inr he')))
      (hs e (List.mem_cons.mpr (Or.inl rfl)) H h0)

/-- A fold of writes ends with `c` at `idx` once some write puts it there and
no write changes it. -/
theorem foldl_hit {α : Type} (step : Table s d r → α → Table s d r) (idx : Fin (s * d))
    (c : Fin r) : ∀ (es : List α) (H : Table s d r) (e₀ : α), e₀ ∈ es →
      (∀ h, step h e₀ idx = c) →
      (∀ e ∈ es, ∀ h : Table s d r, h idx = c → step h e idx = c) →
      es.foldl step H idx = c
  | [], _, _, he, _, _ => nomatch he
  | e :: es, H, e₀, he, hw, hs => by
    rcases List.mem_cons.mp he with rfl | he'
    · exact foldl_keep step idx c es (step H e₀)
        (fun e' he' => hs e' (List.mem_cons.mpr (Or.inr he'))) (hw H)
    · exact foldl_hit step idx c es (step H e) e₀ he' hw
        (fun e' he'' => hs e' (List.mem_cons.mpr (Or.inr he'')))

theorem install_apply (H : Table s d r) (k : Fin s) (x : Fin d) (y : Fin r) (idx : Fin (s * d)) :
    install H k x y idx = if idx = packSeedDom k x then y else H idx := rfl

/-- Writing at the salts of `js` ignores the salt of a leaf outside `js`. -/
theorem fold_update {n : Nat} (xs : Fin n → Fin d) (ys : Fin n → Fin r) (j : Fin n) (y : Fin s) :
    ∀ (js : List (Fin n)) (R : Fin n → Fin s) (H : Table s d r), j ∉ js →
      js.foldl (fun h i => install h (SaltedRows.updateTable R j y i) (xs i) (ys i)) H =
        js.foldl (fun h i => install h (R i) (xs i) (ys i)) H
  | [], _, _, _ => rfl
  | i :: js, R, H, hj => by
    have hij : i ≠ j := fun e => hj (List.mem_cons.mpr (Or.inl e.symm))
    have hR : SaltedRows.updateTable R j y i = R i := by
      simp [SaltedRows.updateTable, hij]
    simp only [List.foldl_cons, hR]
    exact fold_update xs ys j y js R _ (fun h => hj (List.mem_cons.mpr (Or.inr h)))

/-- Draw the salts of the leaves `js` afresh. When neither the table nor the
observer reads those salts, writing the leaves at the salts of a uniform
vector is the same as `program`, which draws a new salt for each. -/
theorem resample {n : Nat} (hs : 0 < s) (F : Fin d → Fin r) (xs : Fin n → Fin d)
    (ys : Fin n → Fin r) : ∀ (js : List (Fin n)), js.Nodup →
    ∀ (Φ : (Fin n → Fin s) → Table s d r × Test s d r),
      (∀ R j y, j ∈ js → Φ (SaltedRows.updateTable R j y) = Φ R) →
      (SampleDist.tv
        ((SaltedRows.salts hs n).bind fun R =>
          .pure (runPrfOnTables F
            (js.foldl (fun h i => install h (R i) (xs i) (ys i)) (Φ R).1) (Φ R).2))
        ((SaltedRows.salts hs n).bind fun R =>
          program hs F (Φ R).2 (Φ R).1 (js.map fun i => (xs i, ys i)))).num = 0
  | [], _, _, _ => sampleDist_tv_self _
  | j :: js, hnd, Φ, hinv => by
    have hj : j ∉ js := (List.nodup_cons.mp hnd).1
    have hnd' : js.Nodup := (List.nodup_cons.mp hnd).2
    have h1 := SaltedRows.salts_swap_one_tv_zero hs n j
      (fun y R => SampleDist.pure (runPrfOnTables F
        (js.foldl (fun h i => install h (R i) (xs i) (ys i)) (install (Φ R).1 y (xs j) (ys j)))
        (Φ R).2))
    have h2 : (SampleDist.tv
        ((SaltedRows.salts hs n).bind fun R => (uniformFin s hs).bind fun y =>
          SampleDist.pure (runPrfOnTables F
            (js.foldl (fun h i => install h (SaltedRows.updateTable R j y i) (xs i) (ys i))
              (install (Φ (SaltedRows.updateTable R j y)).1 y (xs j) (ys j)))
            (Φ (SaltedRows.updateTable R j y)).2))
        ((SaltedRows.salts hs n).bind fun R => (uniformFin s hs).bind fun y =>
          SampleDist.pure (runPrfOnTables F
            (js.foldl (fun h i => install h (R i) (xs i) (ys i)) (install (Φ R).1 y (xs j) (ys j)))
            (Φ R).2))).num = 0 := by
      refine sampleDist_bind_inner_congr_tv_zero _ fun R _ =>
        sampleDist_bind_inner_congr_tv_zero _ fun y _ => ?_
      rw [hinv R j y (List.mem_cons.mpr (Or.inl rfl)), fold_update xs ys j y js R _ hj]
      exact sampleDist_tv_self _
    refine tv_zero_trans h1 (tv_zero_trans h2 ?_)
    refine tv_zero_trans (sampleDist_bind_comm_tv_zero _ _ _) ?_
    refine tv_zero_trans (sampleDist_bind_inner_congr_tv_zero _ fun y _ =>
      resample hs F xs ys js hnd' (fun R => (install (Φ R).1 y (xs j) (ys j), (Φ R).2))
        (fun R i y' hi => by
          simp only [hinv R i y' (List.mem_cons.mpr (Or.inr hi))])) ?_
    exact sampleDist_bind_comm_tv_zero _ _ _

end Programming

open Aurora.Exec.Scaled384 (SaltSource commitSalted)
set_option exponentiation.threshold 384

/-- The two tables share one leaf per coset row at rate 2. -/
@[expose] def count (s : CircuitDynamicStatement) := 2^(remain s.depth + 2)

abbrev Alphabet := Fin (2^384)
abbrev Leaves (s : CircuitDynamicStatement) := Fin (count s) → Alphabet

@[expose] def tree {s : CircuitDynamicStatement} (v : Leaves s) : FlatMerkleTree384 :=
  buildFlatMerkle384 (Array.ofFn fun i => digestOf (v i))

/-- The original prover with the post-commitment seed supplied by the ROM. -/
@[expose] def atSeed (s : CircuitDynamicStatement) (a : CircuitDynamicWitness)
    (salts : SaltSource) (u : Tab × Tab) (init : Digest384) : CircuitProof384 :=
  let o := commitSalted s.depth 2 (salts 0) [u.1, u.2]
  let τ := separation s.circuit.depth init
  let ms := sendRounds (pads s.numWires s.circuit.depth u.1) s.circuit.depth
    (0, ⟨s.circuit.depth, columns gf192RingModel s.circuit s.pubInputs a.privWires τ⟩) init
  let log := replayRounds init ms
  finishProof s a.privWires u.1 u.2 salts o τ ms log.1 log.2

/-- Replace the two commitment-dependent fields, retaining the actual opened
rows, salts and query indices. The entire remaining proof goes to the observer. -/
@[expose] def withTree (tr : FlatMerkleTree384) (p : CircuitProof384) : CircuitProof384 :=
  let st := p.stages.head?.getD default
  let path := packSteiner384 tr st.opening.path.indices
  let opening : Scaled384.Opening := ⟨st.opening.rows, st.opening.salts, path⟩
  ⟨tr.root, p.messages, p.opening, p.response, p.maskEval,
    ⟨st.messages, st.root, st.ood, opening⟩ :: p.stages.tail⟩

private theorem withTree_eq (tr : FlatMerkleTree384) (p q : CircuitProof384)
    (a b : Scaled384.Stage)
    (ha : p.stages.head? = some a) (hb : q.stages.head? = some b)
    (hm : q.messages = p.messages) (ho : q.opening = p.opening)
    (hr : q.response = p.response) (hk : q.maskEval = p.maskEval)
    (ht : q.stages.tail = p.stages.tail)
    (hm0 : b.messages = a.messages) (hr0 : b.root = a.root) (hd : b.ood = a.ood)
    (hrows : b.opening.rows = a.opening.rows) (hsalts : b.opening.salts = a.opening.salts)
    (hi : b.opening.path.indices = a.opening.path.indices) :
    withTree tr q = withTree tr p := by
  simp only [withTree, ha, hb, Option.getD_some, hm, ho, hr, hk, ht, hm0, hr0, hd, hrows, hsalts, hi]

/-- Equality now includes the root and every auxiliary hash in the Steiner path. -/
theorem shared_tree_view (s : CircuitDynamicStatement) (a b : CircuitDynamicWitness)
    (ha : ValidCircuitWitness s a = true) (hb : ValidCircuitWitness s b = true)
    (salts : SaltSource) (u : Tab × Tab)
    (hw : ∀ i < s.numWires, u.1 i = a.privWires[i]?.getD gf192Zero)
    (init : Digest384) (tr : FlatMerkleTree384) :
    let z := translateWholeView s a b init salts u
    (∀ i < s.numWires, z.1 i = b.privWires[i]?.getD gf192Zero) ∧
    translateWholeView s b a init salts z = u ∧
    withTree tr (atSeed s b salts z init) = withTree tr (atSeed s a salts u init) := by
  intro z
  obtain ⟨wires, _, inv, _, hm, ho, hr, hk, _, ht, a₀, b₀, hA, hB,
    hm0, hr0, hd, hrows, hsalts, _, hi, _⟩ :=
    blinded_whole_circuit_view s a b ha hb init salts u.1 u.2 hw
  exact ⟨wires, inv, withTree_eq tr (atSeed s a salts u init) (atSeed s b salts z init)
    a₀ b₀ hA hB hm ho hr hk ht hm0 hr0 hd hrows hsalts hi⟩

/-! ## Oracle keys -/

/-- Challenge keys take the first `2^384 * 2^384` positions and payload codes the rest. -/
@[expose] def domain (_s : CircuitDynamicStatement) (d : Nat) := 2^384 * 2^384 + d

abbrev Challenges (s : CircuitDynamicStatement) (d : Nat) := Fin (domain s d) → Alphabet
abbrev Oracle (s : CircuitDynamicStatement) (d : Nat) := Table (2^384) (domain s d) (2^384)
abbrev Distinguisher (s : CircuitDynamicStatement) (d : Nat) :=
  Digest384 → CircuitProof384 → Test (2^384) (domain s d) (2^384)

variable {d : Nat}

theorem domain_pos (s : CircuitDynamicStatement) : 0 < domain s d :=
  Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    (Nat.le_add_right _ _)

@[expose] def challenge (s : CircuitDynamicStatement) (F : Challenges s d)
    (root : Digest384) : Digest384 :=
  digestOf (F (Fin.castAdd d (packSeedDom (digestCode s.digest) (digestCode root))))

/-- The payload part of a leaf key. -/
@[expose] def address (s : CircuitDynamicStatement) (x : Fin d) : Fin (domain s d) :=
  Fin.natAdd (2^384 * 2^384) x

theorem address_inj (s : CircuitDynamicStatement) (x y : Fin d)
    (h : address s x = address s y) : x = y :=
  Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

/-- The Stage-0 rows. They do not depend on the salts (`rows_salted`). -/
@[expose] def rows (s : CircuitDynamicStatement) (u : Tab × Tab) : Nat → Payload :=
  (commitSalted s.depth 2 (fun _ => default) [u.1, u.2]).row

theorem rows_salted (s : CircuitDynamicStatement) (u : Tab × Tab) (salt : Nat → Digest384) :
    (commitSalted s.depth 2 salt [u.1, u.2]).row = rows s u := rfl

/-- The key at which `rowHashSalted` reads leaf `i`: its salt and its encoded row. -/
@[expose] def leafKey (s : CircuitDynamicStatement) (u : Tab × Tab) (encode : Payload → Fin d)
    (r : Leaves s) (i : Fin (count s)) : Fin (2^384 * domain s d) :=
  packSeedDom (r i) (address s (encode (rows s u i.val)))

/-- Distinct salts give distinct keys, whatever the rows. -/
theorem leafKey_inj (s : CircuitDynamicStatement) (u : Tab × Tab) (encode : Payload → Fin d)
    (r : Leaves s) (hr : SaltedRows.hasDupSalt r = false) (i j : Fin (count s))
    (h : leafKey s u encode r i = leafKey s u encode r j) : i = j :=
  SaltedRows.hasDupSalt_false_inj r hr i j (packSeedDom_inj (domain_pos s) h).1

@[expose] def firstOpening (p : CircuitProof384) :=
  (p.stages.head?.getD default).opening

@[expose] def unopened (s : CircuitDynamicStatement) (qs : Array Nat) : List (Fin (count s)) :=
  (List.finRange (count s)).filter fun i => !(qs.contains i.val)

theorem mem_unopened (s : CircuitDynamicStatement) (qs : Array Nat) (i : Fin (count s)) :
    i ∈ unopened s qs ↔ i.val ∉ qs := by
  simp [unopened]

theorem unopened_nodup (s : CircuitDynamicStatement) (qs : Array Nat) :
    (unopened s qs).Nodup :=
  List.Nodup.sublist (List.filter_sublist ..) (List.nodup_finRange _)

/-- Install one opened leaf, read from the proof: index, salt and row. -/
@[expose] def openStep (s : CircuitDynamicStatement) (encode : Payload → Fin d) (v : Leaves s)
    (h : Oracle s d) (e : Nat × Digest384 × Payload) : Oracle s d :=
  if hi : e.1 < count s then install h (digestCode e.2.1) (address s (encode e.2.2)) (v ⟨e.1, hi⟩)
  else h

/-- Public openings are programmed in both experiments. The only data
consulted here are the public opening and the leaf digests. -/
@[expose] def openedTable (s : CircuitDynamicStatement) (encode : Payload → Fin d)
    (v : Leaves s) (p : CircuitProof384) (H : Oracle s d) : Oracle s d :=
  let o := firstOpening p
  (o.path.indices.toList.zip (o.salts.zip o.rows)).foldl (openStep s encode v) H

/-- Install the leaves `js` at the salts `r` gives them. -/
@[expose] def hideRows (s : CircuitDynamicStatement) (u : Tab × Tab) (encode : Payload → Fin d)
    (r v : Leaves s) (H : Oracle s d) (js : List (Fin (count s))) : Oracle s d :=
  js.foldl (fun h j => install h (r j) (address s (encode (rows s u j.val))) (v j)) H

/-- The hidden preimages are the rows of the very same interleaved code as
the prover's. Query selection comes from the generated proof. -/
@[expose] def hiddenInputs (s : CircuitDynamicStatement) (encode : Payload → Fin d)
    (u : Tab × Tab) (v : Leaves s) (p : CircuitProof384) :=
  (unopened s (firstOpening p).path.indices).map fun i =>
    (address s (encode (rows s u i.val)), v i)

@[expose] def transcript (s : CircuitDynamicStatement) (a : CircuitDynamicWitness)
    (salts : SaltSource) (u : Tab × Tab) (F : Challenges s d) (v : Leaves s) :=
  let init := challenge s F (tree v).root
  withTree (tree v) (atSeed s a salts u init)

abbrev digestCard := 2^384

theorem positive : 0 < digestCard := Nat.pow_pos (by decide)

/-- Conditional on the leaves and the rest of the oracle, the hidden entries
sit at independent salts on top of the opened ones. -/
@[expose] def programmed (s : CircuitDynamicStatement) (a : CircuitDynamicWitness)
    (salts : SaltSource) (u : Tab × Tab) (encode : Payload → Fin d)
    (A : Distinguisher s d) (F : Challenges s d) (H : Oracle s d) (v : Leaves s) :
    SampleDist Bool :=
  let init := challenge s F (tree v).root
  let p := transcript s a salts u F v
  program positive F (A init p) (openedTable s encode v p H) (hiddenInputs s encode u v p)

/-- Only revealed preimages are installed. No private payload is read by
the table simulation. -/
@[expose] def ideal (s : CircuitDynamicStatement) (a : CircuitDynamicWitness)
    (salts : SaltSource) (u : Tab × Tab) (encode : Payload → Fin d)
    (A : Distinguisher s d) (F : Challenges s d) (H : Oracle s d) (v : Leaves s) :
    SampleDist Bool :=
  let init := challenge s F (tree v).root
  let p := transcript s a salts u F v
  .pure (runPrfOnTables F (openedTable s encode v p H) (A init p))

/-- The conditional hop at fixed tables, leaves and salts. The query set can
depend on every leaf through the root and the Fiat–Shamir challenge. The
proof is the same for the translated other witness, whose ideal experiment
reads no unopened payload of either. -/
theorem blinded_stage0_rom (s : CircuitDynamicStatement) (a b : CircuitDynamicWitness)
    (ha : ValidCircuitWitness s a = true) (hb : ValidCircuitWitness s b = true)
    (salts : SaltSource) (u : Tab × Tab)
    (hw : ∀ i < s.numWires, u.1 i = a.privWires[i]?.getD gf192Zero)
    (encode : Payload → Fin d) (A : Distinguisher s d) {qInit qRo : Nat}
    (budget : ∀ init p, WithinBudget ⟨qInit,qRo⟩ (A init p))
    (F : Challenges s d) (H : Oracle s d) (v : Leaves s) :
    let init := challenge s F (tree v).root
    let z := translateWholeView s a b init salts u
    let p := transcript s a salts u F v
    let qs := (firstOpening p).path.indices
    (∀ i < s.numWires, z.1 i = b.privWires[i]?.getD gf192Zero) ∧
    translateWholeView s b a init salts z = u ∧
    transcript s b salts z F v = p ∧
    QProb.le (SampleDist.tv (programmed s a salts u encode A F H v)
      (ideal s b salts z encode A F H v))
      (roPrfAdvBound ((unopened s qs).length * qRo) (2^384) positive) := by
  intro init z p qs
  obtain ⟨w, inv, same⟩ := shared_tree_view s a b ha hb salts u hw init (tree v)
  have eq : transcript s b salts z F v = p := same
  refine ⟨w, inv, eq, ?_⟩
  have h := program_tv positive F (openedTable s encode v p H)
    (hiddenInputs s encode u v p) (A init p) (budget init p)
  have len : (hiddenInputs s encode u v p).length = (unopened s qs).length :=
    List.length_map _
  rw [len] at h
  unfold ideal
  rw [eq]
  exact h

/-- Stage-0 salts from a leaf vector; later stages keep `rest`. -/
@[expose] def stageSalts (s : CircuitDynamicStatement) (rest : SaltSource)
    (r : Leaves s) : SaltSource
  | 0, i => if hi : i < count s then digestOf (r ⟨i,hi⟩) else default
  | j+1, i => rest (j+1) i

/-! ## Direct lazy sampling with a specified opening set

These bounds access the actual interleaved payloads through the lazy oracle.
The observer can recompute a root, any Steiner path, and the next challenge.
The untagged variant corresponds to the salt/payload input of `rowHashSalted`.
It must also account for equal salts on equal payloads.
-/

@[expose] def payloads (s : CircuitDynamicStatement) (qs : Array Nat)
    (u : Tab × Tab) (encode : Payload → Fin d) :
    Fin (unopened s qs).length → Fin d :=
  fun j => encode (rows s u ((unopened s qs).get j).val)

theorem lazy_rows_tv (s : CircuitDynamicStatement) (qs : Array Nat)
    (u : Tab × Tab) (encode : Payload → Fin d) (hd : 0 < d)
    (inj : ∀ i j, payloads s qs u encode i = payloads s qs u encode j → i = j)
    (A : SaltedRows.Test (unopened s qs).length (2^384) d (2^384))
    {qLeaf qRo : Nat} (budget : WithinBudget ⟨qLeaf,qRo⟩ A) :
    QProb.le (SampleDist.tv
      (SaltedRows.real positive positive (payloads s qs u encode) A)
      (SaltedRows.ideal positive A))
      (roPrfAdvBound ((unopened s qs).length * qRo) (2^384) positive) :=
  SaltedRows.tv_le positive hd positive _ inj A budget

theorem lazy_rows_tv_with_repetitions (s : CircuitDynamicStatement) (qs : Array Nat)
    (u : Tab × Tab) (encode : Payload → Fin d) (hd : 0 < d)
    (A : SaltedRows.Observer (unopened s qs).length (2^384) d (2^384))
    {qRo : Nat} (budget : ∀ v, WithinBudget ⟨0,qRo⟩ (A v)) :
    let n := (unopened s qs).length
    QProb.le (SampleDist.tv
      (SaltedRows.realAll positive positive (payloads s qs u encode) A)
      (SaltedRows.idealAll positive A))
      (roPrfAdvBound (n*qRo + n*(n-1)/2) (2^384) positive) :=
  SaltedRows.tv_le_untagged positive hd positive _ A budget

/-! ## Counting the actual Stage-0 openings -/

private theorem complement_size (s : CircuitDynamicStatement) (qs : List Nat)
    (ord : Steiner384.ordered (count s) 0 qs = true) :
    (unopened s qs.toArray).length = count s - qs.length := by
  obtain ⟨bounds, nd⟩ := CosetPad.ordered_nodup ord
  let us := unopened s qs.toArray
  have hu : us.Nodup := List.Nodup.sublist (List.filter_sublist ..) (List.nodup_finRange _)
  have hu' : (us.map Fin.val).Nodup :=
    CosetPad.nodup_map_of_injOn _ _ hu (fun _ _ _ _ => Fin.ext)
  have both : (qs ++ us.map Fin.val).Nodup := by
    refine List.nodup_append.mpr ⟨nd,hu',?_⟩
    intro x hx y hy he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact (mem_unopened _ _ _).mp hi (by simpa [← he] using hx)
  have mem (j : Nat) : j ∈ qs ++ us.map Fin.val ↔ j ∈ List.range (count s) := by
    rw [List.mem_append, List.mem_range]
    constructor
    · rintro (hj|hj)
      · exact (bounds _ hj).2
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
        exact i.isLt
    · intro hj
      by_cases h : j ∈ qs
      · exact Or.inl h
      · exact Or.inr (List.mem_map.mpr ⟨⟨j,hj⟩, (mem_unopened _ _ _).mpr (by simpa), rfl⟩)
  have eq := Nat.le_antisymm
    (both.length_le_of_subset (l₂ := List.range (count s)) (fun {j} => (mem j).mp))
    ((List.nodup_range).length_le_of_subset (fun {j} => (mem j).mpr))
  rw [List.length_append, List.length_map, List.length_range] at eq
  change us.length = _
  omega

private theorem head_indices (salts : SaltSource) (fuel m q : Nat) (seed : Digest384)
    (ws : Scaled.Weights) (val : Scaled.W) (cs : List Scaled.W)
    (o : Scaled384.Oracle) (f : Tab) (st : Scaled384.Stage)
    (h : (Scaled384.proveScheduledSalted salts fuel 0 m 2 q seed ws val cs o f).head? = some st) :
    ∃ x, st.opening.path.indices =
      (Scaled384.indices (remain m) 2 (Scaled384.stageCount (remain m) 2 q) x st.root st.ood).toArray := by
  cases fuel with
  | zero => simp [Scaled384.proveScheduledSalted] at h
  | succ k =>
    rw [Scaled384.proveScheduledSalted] at h
    dsimp only at h
    split at h
    · contradiction
    · next x _ _ _ _ =>
      split at h <;> simp only [List.head?_cons, Option.some.injEq] at h <;>
        subst st <;> exact ⟨x,rfl⟩

/-- The schedule opens exactly the advertised number of distinct positions,
including when it saturates the domain. -/
theorem hidden_count (s : CircuitDynamicStatement) (a : CircuitDynamicWitness)
    (ha : ValidCircuitWitness s a = true) (salts : SaltSource) (u : Tab × Tab)
    (hw : ∀ i < s.numWires, u.1 i = a.privWires[i]?.getD gf192Zero)
    (F : Challenges s d) (v : Leaves s) :
    (unopened s (firstOpening (transcript s a salts u F v)).path.indices).length =
      count s - Scaled384.stageCount (remain s.depth) 2 s.queries := by
  let init := challenge s F (tree v).root
  obtain ⟨_, _, _, _, _, _, _, _, _, _, st, _, hst, _⟩ :=
    blinded_whole_circuit_view s a a ha ha init salts u.1 u.2 hw
  have hh : (atSeed s a salts u init).stages.head? = some st := hst
  change (unopened s ((atSeed s a salts u init).stages.head?.getD default).opening.path.indices).length = _
  rw [hh, Option.getD_some]
  dsimp only [atSeed, finishProof] at hh
  obtain ⟨x, hx⟩ := head_indices _ _ _ _ _ _ _ _ _ _ _ hh
  obtain ⟨pos, fit⟩ := Scaled384.stageCount_fit s.queries_pos (remain s.depth) 2
  rw [hx, complement_size s _ (Scaled384.indices_ordered_le pos fit x st.root st.ood),
    Scaled384.indices_length]

/-! ## The transcript reads the salts of opened leaves only -/

private theorem schedule_congr : ∀ (fuel idx : Nat) (salts salts' : SaltSource),
    (∀ j, idx < j → salts' j = salts j) →
    ∀ (m rate q : Nat) (seed : Digest384) (ws : Scaled.Weights) (val : Scaled.W)
      (cs : List Scaled.W) (o : Scaled384.Oracle) (f : Tab),
      Scaled384.proveScheduledSalted salts' fuel idx m rate q seed ws val cs o f =
        Scaled384.proveScheduledSalted salts fuel idx m rate q seed ws val cs o f
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, idx, salts, salts', h, m, rate, q, seed, ws, val, cs, o, f => by
    have h1 : salts' (idx + 1) = salts (idx + 1) := h (idx + 1) (Nat.lt_succ_self idx)
    have ih := schedule_congr fuel (idx + 1) salts salts'
      (fun j hj => h j (Nat.lt_of_succ_lt hj))
    simp only [Scaled384.proveScheduledSalted, h1, ih]

/-- Replacing the Stage-0 oracle by one with the same rows changes only the
opening of the first stage. -/
private theorem schedule_relabel (fuel : Nat) (salts salts' : SaltSource)
    (h : ∀ j, 0 < j → salts' j = salts j) (m rate q : Nat) (seed : Digest384)
    (ws : Scaled.Weights) (val : Scaled.W) (cs : List Scaled.W) (o o' : Scaled384.Oracle)
    (hrow : o'.row = o.row) (f : Tab) :
    Scaled384.proveScheduledSalted salts' fuel 0 m rate q seed ws val cs o' f =
      (Scaled384.proveScheduledSalted salts fuel 0 m rate q seed ws val cs o f).modifyHead
        fun st => { st with opening := Scaled384.reveal o' st.opening.path.indices.toList } := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    have h1 : salts' 1 = salts 1 := h 1 Nat.zero_lt_one
    have ht := schedule_congr fuel 1 salts salts'
      (fun j hj => h j (Nat.lt_trans Nat.zero_lt_one hj))
    simp only [Scaled384.proveScheduledSalted, Nat.zero_add, h1, ht]
    split
    · simp only [List.modifyHead]
    · split <;> rename_i hn <;> simp [hn, List.modifyHead, Scaled384.makeStage, Scaled384.reveal,
        packSteiner384, Scaled384.continueWith, Scaled384.fresh, Scaled384.shifted, hrow]

private theorem atSeed_stages (s : CircuitDynamicStatement) (a : CircuitDynamicWitness)
    (u : Tab × Tab) (init : Digest384) (salts salts' : SaltSource)
    (h : ∀ j, 0 < j → salts' j = salts j) :
    (atSeed s a salts' u init).stages = (atSeed s a salts u init).stages.modifyHead fun st =>
      { st with opening := (Scaled384.reveal (commitSalted s.depth 2 (salts' 0) [u.1, u.2])
          st.opening.path.indices.toList) } :=
  schedule_relabel _ salts salts' h _ _ _ _ _ _ _ (commitSalted s.depth 2 (salts 0) [u.1, u.2])
    (commitSalted s.depth 2 (salts' 0) [u.1, u.2]) rfl _

private theorem atSeed_head (s : CircuitDynamicStatement) (a : CircuitDynamicWitness)
    (u : Tab × Tab) (init : Digest384) (salts : SaltSource) :
    ∀ st, (atSeed s a salts u init).stages.head? = some st →
      st.opening = Scaled384.reveal (commitSalted s.depth 2 (salts 0) [u.1, u.2])
        st.opening.path.indices.toList := by
  intro st hst
  have e := atSeed_stages s a u init salts salts (fun _ _ => rfl)
  revert hst e
  cases (atSeed s a salts u init).stages with
  | nil => intro hst; cases hst
  | cons st₀ t =>
    intro hst e
    simp only [List.head?_cons, Option.some.injEq] at hst
    subst hst
    exact congrArg Scaled384.Stage.opening (List.cons.inj e).1

private theorem withTree_opening (tr : FlatMerkleTree384) (p : CircuitProof384)
    (o : Scaled384.Oracle)
    (hform : ∀ st, p.stages.head? = some st →
      st.opening = Scaled384.reveal o st.opening.path.indices.toList) :
    (firstOpening (withTree tr p)).rows =
        (firstOpening (withTree tr p)).path.indices.toList.map o.row ∧
      (firstOpening (withTree tr p)).salts =
        (firstOpening (withTree tr p)).path.indices.toList.map o.salt := by
  obtain ⟨root, ms, op, z, sg, L⟩ := p
  simp only at hform
  cases L with
  | nil => exact ⟨rfl, rfl⟩
  | cons st t =>
    have hst := hform st rfl
    obtain ⟨msgs, rt, ood, ⟨rws, sls, pth⟩⟩ := st
    simp only [Scaled384.reveal, Scaled384.Opening.mk.injEq] at hst
    obtain ⟨hrws, hsls, -⟩ := hst
    simp [withTree, firstOpening, packSteiner384, hrws, hsls]

private theorem withTree_relabel (tr : FlatMerkleTree384) (p p' : CircuitProof384)
    (o o' : Scaled384.Oracle) (hrow : o'.row = o.row)
    (hm : p'.messages = p.messages) (ho : p'.opening = p.opening)
    (hr : p'.response = p.response) (hk : p'.maskEval = p.maskEval)
    (hs : p'.stages = p.stages.modifyHead fun st =>
      { st with opening := Scaled384.reveal o' st.opening.path.indices.toList })
    (hform : ∀ st, p.stages.head? = some st →
      st.opening = Scaled384.reveal o st.opening.path.indices.toList) :
    (firstOpening (withTree tr p')).path.indices = (firstOpening (withTree tr p)).path.indices ∧
    ((∀ i ∈ (firstOpening (withTree tr p)).path.indices.toList, o'.salt i = o.salt i) →
      withTree tr p' = withTree tr p) := by
  obtain ⟨root', ms', op', z', sg', L'⟩ := p'
  obtain ⟨root, ms, op, z, sg, L⟩ := p
  simp only at hm ho hr hk hs hform
  subst hm ho hr hk hs
  cases L with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons st t =>
    have hst := hform st rfl
    obtain ⟨msgs, rt, ood, ⟨rws, sls, pth⟩⟩ := st
    simp only [Scaled384.reveal, Scaled384.Opening.mk.injEq] at hst
    obtain ⟨hrws, hsls, -⟩ := hst
    refine ⟨?_, fun hagree => ?_⟩
    · simp [withTree, firstOpening, List.modifyHead, Scaled384.reveal, packSteiner384]
    · have hsalt : pth.indices.toList.map o'.salt = pth.indices.toList.map o.salt :=
        List.map_congr_left fun i hi => hagree i (by
          simpa [withTree, firstOpening, packSteiner384] using hi)
      simp [withTree, List.modifyHead, Scaled384.reveal, packSteiner384, hrws, hsls, hrow, hsalt]

/-- The salts of later stages are those of `rest`, whatever the leaf vector. -/
theorem stageSalts_succ (s : CircuitDynamicStatement) (rest : SaltSource) (r r' : Leaves s) :
    ∀ j, 0 < j → stageSalts s rest r' j = stageSalts s rest r j
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | _ + 1, _ => rfl

private theorem transcript_relabel (s : CircuitDynamicStatement) (a : CircuitDynamicWitness)
    (u : Tab × Tab) (F : Challenges s d) (v : Leaves s) (salts salts' : SaltSource)
    (h : ∀ j, 0 < j → salts' j = salts j) :
    (firstOpening (transcript s a salts' u F v)).path.indices =
      (firstOpening (transcript s a salts u F v)).path.indices ∧
    ((∀ i ∈ (firstOpening (transcript s a salts u F v)).path.indices.toList,
        salts' 0 i = salts 0 i) →
      transcript s a salts' u F v = transcript s a salts u F v) :=
  withTree_relabel (tree v) (atSeed s a salts u (challenge s F (tree v).root))
    (atSeed s a salts' u (challenge s F (tree v).root))
    (commitSalted s.depth 2 (salts 0) [u.1, u.2]) (commitSalted s.depth 2 (salts' 0) [u.1, u.2])
    rfl rfl rfl rfl rfl (atSeed_stages s a u _ salts salts' h) (atSeed_head s a u _ salts)

/-- The query set does not depend on the Stage-0 salts. -/
theorem transcript_indices (s : CircuitDynamicStatement) (a : CircuitDynamicWitness)
    (u : Tab × Tab) (F : Challenges s d) (v : Leaves s) (rest : SaltSource) (r r' : Leaves s) :
    (firstOpening (transcript s a (stageSalts s rest r') u F v)).path.indices =
      (firstOpening (transcript s a (stageSalts s rest r) u F v)).path.indices :=
  (transcript_relabel s a u F v _ _ (stageSalts_succ s rest r r')).1

/-- The whole transcript reads the salts of opened leaves only. -/
theorem transcript_agree (s : CircuitDynamicStatement) (a : CircuitDynamicWitness)
    (u : Tab × Tab) (F : Challenges s d) (v : Leaves s) (rest : SaltSource) (r r' : Leaves s)
    (h : ∀ i : Fin (count s), i.val ∈
      (firstOpening (transcript s a (stageSalts s rest r) u F v)).path.indices.toList →
        r' i = r i) :
    transcript s a (stageSalts s rest r') u F v = transcript s a (stageSalts s rest r) u F v :=
  (transcript_relabel s a u F v _ _ (stageSalts_succ s rest r r')).2 fun i hi => by
    by_cases hlt : i < count s
    · simp [stageSalts, hlt, h ⟨i, hlt⟩ hi]
    · simp [stageSalts, hlt]

/-- The opened rows and salts are those of the indices the proof names. -/
theorem transcript_opening (s : CircuitDynamicStatement) (a : CircuitDynamicWitness)
    (salts : SaltSource) (u : Tab × Tab) (F : Challenges s d) (v : Leaves s) :
    (firstOpening (transcript s a salts u F v)).rows =
        (firstOpening (transcript s a salts u F v)).path.indices.toList.map (rows s u) ∧
      (firstOpening (transcript s a salts u F v)).salts =
        (firstOpening (transcript s a salts u F v)).path.indices.toList.map (salts 0) :=
  withTree_opening (tree v) _ _ (atSeed_head s a u _ salts)

/-! ## Tables at distinct salts -/

private theorem zip_maps {α β γ : Type} (f : α → β) (g : α → γ) :
    ∀ l : List α, l.zip ((l.map f).zip (l.map g)) = l.map fun i => (i, f i, g i)
  | [] => rfl
  | i :: l => by simp only [List.map_cons, List.zip_cons_cons, zip_maps f g l]

private theorem openStep_salt (s : CircuitDynamicStatement) (rest : SaltSource)
    (encode : Payload → Fin d) (v r : Leaves s) (u : Tab × Tab) (h : Oracle s d)
    (i : Fin (count s)) :
    openStep s encode v h (i.val, stageSalts s rest r 0 i.val, rows s u i.val) =
      install h (r i) (address s (encode (rows s u i.val))) (v i) := by
  simp [openStep, stageSalts, i.isLt]

/-- With distinct salts, the table with every leaf digest at its key is the
opened leaves, read from the proof, with the hidden ones on top. -/
theorem table_eq (s : CircuitDynamicStatement) (a : CircuitDynamicWitness) (rest : SaltSource)
    (u : Tab × Tab) (encode : Payload → Fin d) (F : Challenges s d) (v : Leaves s)
    (H : Oracle s d) (r : Leaves s) (hr : SaltedRows.hasDupSalt r = false) :
    SaltedRows.installKeys H (leafKey s u encode r) v =
      hideRows s u encode r v
        (openedTable s encode v (transcript s a (stageSalts s rest r) u F v) H)
        (unopened s (firstOpening (transcript s a (stageSalts s rest r) u F v)).path.indices) := by
  have hK := leafKey_inj s u encode r hr
  obtain ⟨hrows, hsalts⟩ := transcript_opening s a (stageSalts s rest r) u F v
  generalize hp : transcript s a (stageSalts s rest r) u F v = p at hrows hsalts ⊢
  generalize hQ : (firstOpening p).path.indices = Q at hrows hsalts ⊢
  have hlist : Q.toList.zip ((firstOpening p).salts.zip (firstOpening p).rows) =
      Q.toList.map fun i => (i, stageSalts s rest r 0 i, rows s u i) := by
    rw [hrows, hsalts]; exact zip_maps _ _ _
  have hopen : openedTable s encode v p H =
      (Q.toList.map fun i => (i, stageSalts s rest r 0 i, rows s u i)).foldl
        (openStep s encode v) H := by
    simp only [openedTable, hQ, hlist]
  rw [hopen]
  let hide := fun (h : Oracle s d) (j : Fin (count s)) =>
    install h (r j) (address s (encode (rows s u j.val))) (v j)
  change _ = (unopened s Q).foldl hide _
  -- every write of either fold puts leaf `i`'s digest at leaf `i`'s key
  have hHide : ∀ (idx : Fin (2^384 * domain s d)) (c : Fin (2^384)),
      (∀ i, leafKey s u encode r i = idx → v i = c) →
      ∀ e ∈ unopened s Q, ∀ h : Oracle s d, h idx = c → hide h e idx = c := by
    intro idx c hc e _ h h0
    show install h (r e) _ (v e) idx = c
    rw [install_apply]
    split
    · next he => exact hc e he.symm
    · exact h0
  have hOpen : ∀ (idx : Fin (2^384 * domain s d)) (c : Fin (2^384)),
      (∀ i, leafKey s u encode r i = idx → v i = c) →
      ∀ e ∈ Q.toList.map (fun i => (i, stageSalts s rest r 0 i, rows s u i)),
        ∀ h : Oracle s d, h idx = c → openStep s encode v h e idx = c := by
    intro idx c hc e he h h0
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    by_cases hi : i < count s
    · have e₀ := openStep_salt s rest encode v r u h ⟨i, hi⟩
      simp only at e₀
      rw [e₀, install_apply]
      split
      · next he' => exact hc _ he'.symm
      · exact h0
    · simp [openStep, hi, h0]
  funext idx
  by_cases hit : ∃ i, leafKey s u encode r i = idx
  · obtain ⟨i, rfl⟩ := hit
    rw [SaltedRows.installKeys_at H _ v hK i]
    have hc : ∀ j, leafKey s u encode r j = leafKey s u encode r i → v j = v i :=
      fun j hj => congrArg v (hK j i hj)
    by_cases hi : i ∈ unopened s Q
    · exact (foldl_hit hide _ _ _ _ i hi
        (fun h => by show install h (r i) _ (v i) _ = v i; exact ite_eq_left rfl)
        (hHide _ _ hc)).symm
    · refine (foldl_keep hide _ _ _ _ (hHide _ _ hc) ?_).symm
      have hiQ : i.val ∈ Q.toList := by
        have hnn : ¬ (i.val ∉ Q) := fun h => hi ((mem_unopened s Q i).mpr h)
        exact Array.mem_def.mp (Classical.not_not.mp hnn)
      refine foldl_hit _ _ _ _ _ (i.val, stageSalts s rest r 0 i.val, rows s u i.val)
        (List.mem_map.mpr ⟨i.val, hiQ, rfl⟩) (fun h => ?_) (hOpen _ _ hc)
      rw [openStep_salt]
      exact ite_eq_left rfl
  · have hmiss : ∀ j, leafKey s u encode r j = idx → v j = H idx :=
      fun j hj => absurd ⟨j, hj⟩ hit
    rw [SaltedRows.installKeys_miss H _ v idx (fun j hj => hit ⟨j, hj.symm⟩)]
    exact (foldl_keep hide _ _ _ _ (hHide _ _ hmiss)
      (foldl_keep _ _ _ _ _ (hOpen _ _ hmiss) rfl)).symm

/-! ## The real and ideal experiments -/

/-- The prover's leaf digests are read from the table at the leaf keys, and the
same table answers the observer's direct queries. -/
@[expose] def realRo (s : CircuitDynamicStatement) (a : CircuitDynamicWitness)
    (rest : SaltSource) (u : Tab × Tab) (encode : Payload → Fin d) (A : Distinguisher s d) :
    SampleDist Bool :=
  (SaltedRows.salts positive (domain s d)).bind fun F =>
  (SaltedRows.salts positive (count s)).bind fun r =>
  (SaltedRows.salts positive (2^384 * domain s d)).bind fun H =>
    let v : Leaves s := fun i => H (leafKey s u encode r i)
    .pure (runPrfOnTables F H
      (A (challenge s F (tree v).root) (transcript s a (stageSalts s rest r) u F v)))

/-- Fresh leaf digests, installed at the leaf keys: opened leaves from the proof,
hidden ones at their own salts. -/
@[expose] def swapped (s : CircuitDynamicStatement) (a : CircuitDynamicWitness)
    (rest : SaltSource) (u : Tab × Tab) (encode : Payload → Fin d) (A : Distinguisher s d) :
    SampleDist Bool :=
  (SaltedRows.salts positive (domain s d)).bind fun F =>
  (SaltedRows.salts positive (count s)).bind fun r =>
  (SaltedRows.salts positive (2^384 * domain s d)).bind fun H =>
  (SaltedRows.salts positive (count s)).bind fun v =>
    let p := transcript s a (stageSalts s rest r) u F v
    .pure (runPrfOnTables F
      (hideRows s u encode r v (openedTable s encode v p H) (unopened s (firstOpening p).path.indices))
      (A (challenge s F (tree v).root) p))

/-- The hidden leaves at salts drawn afresh after the query set is fixed. -/
@[expose] def programmedRo (s : CircuitDynamicStatement) (a : CircuitDynamicWitness)
    (rest : SaltSource) (u : Tab × Tab) (encode : Payload → Fin d) (A : Distinguisher s d) :
    SampleDist Bool :=
  (SaltedRows.salts positive (domain s d)).bind fun F =>
  (SaltedRows.salts positive (2^384 * domain s d)).bind fun H =>
  (SaltedRows.salts positive (count s)).bind fun v =>
  (SaltedRows.salts positive (count s)).bind fun r =>
    programmed s a (stageSalts s rest r) u encode A F H v

/-- Fresh leaf digests, the translated proof of the other witness, and only the
opened leaves in the table. -/
@[expose] def idealRo (s : CircuitDynamicStatement) (a b : CircuitDynamicWitness)
    (rest : SaltSource) (u : Tab × Tab) (encode : Payload → Fin d) (A : Distinguisher s d) :
    SampleDist Bool :=
  (SaltedRows.salts positive (domain s d)).bind fun F =>
  (SaltedRows.salts positive (2^384 * domain s d)).bind fun H =>
  (SaltedRows.salts positive (count s)).bind fun v =>
  (SaltedRows.salts positive (count s)).bind fun r =>
    let salts := stageSalts s rest r
    let z := translateWholeView s a b (challenge s F (tree v).root) salts u
    ideal s b salts z encode A F H v

/-- Salt collisions. With distinct salts the leaf keys are distinct, so reading
the digests from a uniform table equals installing fresh digests there. -/
theorem real_swapped_tv (s : CircuitDynamicStatement) (a : CircuitDynamicWitness)
    (rest : SaltSource) (u : Tab × Tab) (encode : Payload → Fin d) (A : Distinguisher s d) :
    QProb.le (SampleDist.tv (realRo s a rest u encode A) (swapped s a rest u encode A))
      (roPrfAdvBound (count s * (count s - 1) / 2) (2^384) positive) := by
  unfold realRo swapped
  refine sampleDist_tv_bind_le_of_pointwise _ _ _ _ fun F _ => ?_
  refine SaltedRows.salts_bind_tv_of_nodup positive (count s) _ _ fun r hr => ?_
  refine tv_zero_trans (SaltedRows.salts_swap_at_keys_tv_zero positive (leafKey s u encode r)
    (leafKey_inj s u encode r hr) (fun v H => SampleDist.pure (runPrfOnTables F H
      (A (challenge s F (tree v).root) (transcript s a (stageSalts s rest r) u F v))))) ?_
  refine sampleDist_bind_inner_congr_tv_zero _ fun H _ =>
    sampleDist_bind_inner_congr_tv_zero _ fun v _ => ?_
  dsimp only
  rw [table_eq s a rest u encode F v H r hr]
  exact sampleDist_tv_self _

/-- The transcript does not read the hidden salts, so they can be drawn after
the leaf digests and the query set. -/
theorem swapped_programmed (s : CircuitDynamicStatement) (a : CircuitDynamicWitness)
    (rest : SaltSource) (u : Tab × Tab) (encode : Payload → Fin d) (A : Distinguisher s d) :
    (SampleDist.tv (swapped s a rest u encode A) (programmedRo s a rest u encode A)).num = 0 := by
  unfold swapped programmedRo
  refine sampleDist_bind_inner_congr_tv_zero _ fun F _ => ?_
  refine tv_zero_trans (sampleDist_bind_comm_tv_zero _ _ _) ?_
  refine sampleDist_bind_inner_congr_tv_zero _ fun H _ => ?_
  refine tv_zero_trans (sampleDist_bind_comm_tv_zero _ _ _) ?_
  refine sampleDist_bind_inner_congr_tv_zero _ fun v _ => ?_
  let r₀ : Leaves s := fun _ => ⟨0, positive⟩
  let Q₀ := (firstOpening (transcript s a (stageSalts s rest r₀) u F v)).path.indices
  have hQ : ∀ r : Leaves s,
      (firstOpening (transcript s a (stageSalts s rest r) u F v)).path.indices = Q₀ :=
    fun r => transcript_indices s a u F v rest r₀ r
  let Φ : Leaves s → Oracle s d × Test (2^384) (domain s d) (2^384) := fun r =>
    (openedTable s encode v (transcript s a (stageSalts s rest r) u F v) H,
     A (challenge s F (tree v).root) (transcript s a (stageSalts s rest r) u F v))
  have hinv : ∀ R j y, j ∈ unopened s Q₀ → Φ (SaltedRows.updateTable R j y) = Φ R := by
    intro R j y hj
    have hjQ : j.val ∉ Q₀ := (mem_unopened s Q₀ j).mp hj
    have e : transcript s a (stageSalts s rest (SaltedRows.updateTable R j y)) u F v =
        transcript s a (stageSalts s rest R) u F v := by
      refine transcript_agree s a u F v rest R _ fun i hi => ?_
      have hne : i ≠ j := by
        rintro rfl
        exact hjQ (by rw [← hQ R]; exact Array.mem_def.mpr hi)
      simp [SaltedRows.updateTable, hne]
    simp only [Φ, e]
  refine tv_zero_trans (sampleDist_bind_inner_congr_tv_zero _ fun R _ => ?_)
    (tv_zero_trans (resample positive F (fun i => address s (encode (rows s u i.val))) v
      (unopened s Q₀) (unopened_nodup s Q₀) Φ hinv)
      (sampleDist_bind_inner_congr_tv_zero _ fun R _ => ?_))
  · simp only [hideRows, Φ, hQ R]
    exact sampleDist_tv_self _
  · simp only [programmed, hiddenInputs, Φ, hQ R]
    exact sampleDist_tv_self _

/-- Each hidden leaf costs the observer's direct-query budget over `2^384`. -/
theorem programmed_ideal_tv (s : CircuitDynamicStatement) (a b : CircuitDynamicWitness)
    (ha : ValidCircuitWitness s a = true) (hb : ValidCircuitWitness s b = true)
    (rest : SaltSource) (u : Tab × Tab)
    (hw : ∀ i < s.numWires, u.1 i = a.privWires[i]?.getD gf192Zero)
    (encode : Payload → Fin d) (A : Distinguisher s d) {qInit qRo : Nat}
    (budget : ∀ init p, WithinBudget ⟨qInit,qRo⟩ (A init p)) :
    QProb.le (SampleDist.tv (programmedRo s a rest u encode A) (idealRo s a b rest u encode A))
      (roPrfAdvBound ((count s - Scaled384.stageCount (remain s.depth) 2 s.queries) * qRo)
        (2^384) positive) := by
  unfold programmedRo idealRo
  refine sampleDist_tv_bind_le_of_pointwise _ _ _ _ fun F _ => ?_
  refine sampleDist_tv_bind_le_of_pointwise _ _ _ _ fun H _ => ?_
  refine sampleDist_tv_bind_le_of_pointwise _ _ _ _ fun v _ => ?_
  refine sampleDist_tv_bind_le_of_pointwise _ _ _ _ fun r _ => ?_
  have h := (blinded_stage0_rom s a b ha hb (stageSalts s rest r) u hw encode A budget F H v).2.2.2
  rw [hidden_count s a ha (stageSalts s rest r) u hw F v] at h
  exact h

private theorem bound_add (x y : Nat) :
    QProb.le (QProb.add (roPrfAdvBound x (2^384) positive) (roPrfAdvBound y (2^384) positive))
      (roPrfAdvBound (x + y) (2^384) positive) := by
  unfold QProb.le QProb.add Aurora.Proof.Soundcalc.ExactRat.le Aurora.Proof.Soundcalc.ExactRat.add
  simp only [roPrfAdvBound]
  rw [← Nat.add_mul, Nat.mul_assoc]
  exact Nat.le_refl _

/-- The observer receives the whole proof and queries the leaf table directly.
Telling the real prover for `a` from the ideal experiment for `b` succeeds with
advantage at most `(N(N-1)/2 + n·q)/2^384`, for `N = count s` leaves, `n` of
them unopened, and `q` direct queries. -/
theorem whole_view_tv (s : CircuitDynamicStatement) (a b : CircuitDynamicWitness)
    (ha : ValidCircuitWitness s a = true) (hb : ValidCircuitWitness s b = true)
    (rest : SaltSource) (u : Tab × Tab)
    (hw : ∀ i < s.numWires, u.1 i = a.privWires[i]?.getD gf192Zero)
    (encode : Payload → Fin d) (A : Distinguisher s d) {qInit qRo : Nat}
    (budget : ∀ init p, WithinBudget ⟨qInit,qRo⟩ (A init p)) :
    QProb.le (SampleDist.tv (realRo s a rest u encode A) (idealRo s a b rest u encode A))
      (roPrfAdvBound (count s * (count s - 1) / 2 +
        (count s - Scaled384.stageCount (remain s.depth) 2 s.queries) * qRo) (2^384) positive) := by
  refine QProb.le_trans (sampleDistTv_triangle _ (swapped s a rest u encode A) _) ?_
  refine QProb.le_trans (QProb.add_le_add (real_swapped_tv s a rest u encode A)
    (sampleDist_tv_le_of_zero_left (swapped_programmed s a rest u encode A)
      (programmed_ideal_tv s a b ha hb rest u hw encode A budget))) ?_
  exact bound_add _ _

/-! ## Canonical injective Stage-0 row encoder matching `Scaled384.rowHashSalted` -/

/-- Exact shape of a committed Stage-0 2-table row of column width `2^k`:
two table slices (`[f_wit, f_mask]`), each holding `2^k` `GF192Word` cells. -/
@[expose] def IsStage0Row (k : Nat) (row : Payload) : Prop :=
  row.length = 2 ∧ ∀ vs ∈ row, vs.length = 2 ^ k

/-- Little-endian base-`2^64` integer encoding of a `UInt64` word list. -/
@[expose] def encodeU64s : List UInt64 → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 64 * encodeU64s ws

theorem encodeU64s_lt (ws : List UInt64) : encodeU64s ws < (2 ^ 64) ^ ws.length := by
  induction ws with
  | nil => simp [encodeU64s]
  | cons w ws ih =>
    have hPow : (2 ^ 64) ^ (ws.length + 1) = 2 ^ 64 * (2 ^ 64) ^ ws.length := Nat.pow_succ'
    rw [encodeU64s, List.length_cons, hPow]
    have hStep : w.toNat + 2 ^ 64 * encodeU64s ws < 2 ^ 64 * (encodeU64s ws + 1) := by
      rw [Nat.mul_succ, Nat.add_comm]
      exact Nat.add_lt_add_left w.toNat_lt _
    exact Nat.lt_of_lt_of_le hStep (Nat.mul_le_mul_left (2 ^ 64) ih)

theorem encodeU64s_inj : ∀ (xs ys : List UInt64),
    xs.length = ys.length → encodeU64s xs = encodeU64s ys → xs = ys
  | [], [], _, _ => rfl
  | _ :: _, [], hLen, _ => absurd hLen (Nat.succ_ne_zero _)
  | [], _ :: _, hLen, _ => absurd hLen.symm (Nat.succ_ne_zero _)
  | x :: xs, y :: ys, hLen, hEq => by
    have hPos : 0 < 2 ^ 64 := Nat.pow_pos (by decide)
    have hMod := congrArg (· % 2 ^ 64) hEq
    have hDiv := congrArg (· / 2 ^ 64) hEq
    simp only [encodeU64s, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.toNat_lt,
      Nat.mod_eq_of_lt y.toNat_lt, Nat.add_mul_div_left _ _ hPos,
      Nat.div_eq_of_lt x.toNat_lt, Nat.div_eq_of_lt y.toNat_lt, Nat.zero_add] at hMod hDiv
    exact congr (congrArg List.cons (UInt64.toNat_inj.mp hMod))
      (encodeU64s_inj xs ys (Nat.succ.inj hLen) hDiv)

/-- Exact `UInt64` limb stream of a row, identical to the payload suffix hashed by
`Scaled384.rowHashSalted`. -/
@[expose] def payloadLimbs (row : Payload) : List UInt64 :=
  row.flatMap fun vs => vs.flatMap Scaled.limbs

theorem payloadLimbs_length_of_stage0 {k : Nat} {row : Payload} (h : IsStage0Row k row) :
    (payloadLimbs row).length = 6 * 2 ^ k := by
  obtain ⟨hLen, hCols⟩ := h
  match row, hLen with
  | [r₀, r₁], _ =>
    have h0 : r₀.length = 2 ^ k := hCols r₀ (.head _)
    have h1 : r₁.length = 2 ^ k := hCols r₁ (.tail _ (.head _))
    simp only [payloadLimbs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, flatMap_limbs_length, h0, h1]
    omega

/-- Cardinality `(2^64)^(6 * 2^k)` covering all `2 * 2^k` `GF192Word` Stage-0 payloads
without collapsing any limb. -/
@[expose] def stage0RowCard (k : Nat) : Nat := (2 ^ 64) ^ (6 * 2 ^ k)

theorem stage0RowCard_pos (k : Nat) : 0 < stage0RowCard k :=
  Nat.pow_pos (Nat.pow_pos (by decide))

/-- Canonical injective encoder from Stage-0 2-table rows (`2 * 2^k` `GF192Word`s)
into `Fin (stage0RowCard k)`, encoding the exact `List UInt64` limb vector hashed by
`Scaled384.rowHashSalted`. -/
@[expose] def encodeStage0Row (k : Nat) (row : Payload) : Fin (stage0RowCard k) :=
  let ws := payloadLimbs row
  if h : ws.length = 6 * 2 ^ k then
    ⟨encodeU64s ws, by unfold stage0RowCard; rw [← h]; exact encodeU64s_lt ws⟩
  else
    ⟨0, stage0RowCard_pos k⟩

theorem rows_isStage0Row (s : CircuitDynamicStatement) (u : Tab × Tab) (i : Nat) :
    IsStage0Row (Scaled.width s.depth) (rows s u i) := by
  refine ⟨rfl, ?_⟩
  intro vs hvs
  simp only [rows, commitSalted, Scaled384.oracleSalted, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hvs
  rcases hvs with rfl | rfl <;> simp [Scaled.slices]

/-- `encodeStage0Row k` is injective on all Stage-0 2-table rows of width `2^k`:
no two distinct `2 * 2^k` `GF192Word` rows ever collide in the modeled oracle key. -/
theorem encodeStage0Row_inj (k : Nat) (a b : Payload)
    (ha : IsStage0Row k a) (hb : IsStage0Row k b)
    (hEq : encodeStage0Row k a = encodeStage0Row k b) : a = b := by
  have hLenA : (payloadLimbs a).length = 6 * 2 ^ k := payloadLimbs_length_of_stage0 ha
  have hLenB : (payloadLimbs b).length = 6 * 2 ^ k := payloadLimbs_length_of_stage0 hb
  have hVal : encodeU64s (payloadLimbs a) = encodeU64s (payloadLimbs b) := by
    have h := congrArg Fin.val hEq
    simpa only [encodeStage0Row, hLenA, hLenB, ↓reduceDIte] using h
  have hLimbs : payloadLimbs a = payloadLimbs b :=
    encodeU64s_inj _ _ (hLenA.trans hLenB.symm) hVal
  exact Scaled384.row_encoding_inj k a b (ha.1.trans hb.1.symm) ha.2 hb.2 hLimbs

/-- Joint injectivity of the modeled oracle key `(salt, encodeStage0Row row)` on all
Stage-0 rows, matching `Scaled384.salted_row_encoding_inj` with zero free `encode` gap. -/
theorem saltedKey_encodeStage0Row_inj (s : CircuitDynamicStatement)
    (sa sb : Digest384) (ra rb : Payload)
    (ha : IsStage0Row (Scaled.width s.depth) ra)
    (hb : IsStage0Row (Scaled.width s.depth) rb)
    (hKey : packSeedDom (digestCode sa) (address s (encodeStage0Row (Scaled.width s.depth) ra)) =
            packSeedDom (digestCode sb) (address s (encodeStage0Row (Scaled.width s.depth) rb))) :
    sa = sb ∧ ra = rb := by
  obtain ⟨hSaltCode, hAddr⟩ := packSeedDom_inj (domain_pos s) hKey
  have hSalt : sa = sb := by
    have h := congrArg digestOf hSaltCode
    simpa only [digestOf_digestCode] using h
  have hRow : ra = rb :=
    encodeStage0Row_inj (Scaled.width s.depth) ra rb ha hb (address_inj s _ _ hAddr)
  exact ⟨hSalt, hRow⟩

/-- Concrete sensitivity check on full width-16 (`k = 4`, `32` `GF192Word`s = `96` `UInt64` limbs)
Stage-0 rows: flipping only the final `w2` limb of table 1's last cell produces a distinct
`encodeStage0Row 4` key. -/
theorem encodeStage0Row_width4_separates_last_limb :
    let zeros := List.replicate 16 gf192Zero
    let tailOne := List.replicate 15 gf192Zero ++ [⟨0, 0, 1⟩]
    let row0 : Payload := [zeros, zeros]
    let row1 : Payload := [zeros, tailOne]
    IsStage0Row 4 row0 ∧ IsStage0Row 4 row1 ∧
      encodeStage0Row 4 row0 ≠ encodeStage0Row 4 row1 := by
  intro zeros tailOne row0 row1
  have h0 : IsStage0Row 4 row0 := ⟨rfl, fun vs hvs => by
    rcases List.mem_cons.mp hvs with rfl | hvs
    · rfl
    · rcases List.mem_singleton.mp hvs with rfl; rfl⟩
  have h1 : IsStage0Row 4 row1 := ⟨rfl, fun vs hvs => by
    rcases List.mem_cons.mp hvs with rfl | hvs
    · rfl
    · rcases List.mem_singleton.mp hvs with rfl; rfl⟩
  refine ⟨h0, h1, fun hEq => ?_⟩
  have hRowEq := encodeStage0Row_inj 4 row0 row1 h0 h1 hEq
  have hCell := congrArg (fun r : Payload => ((r[1]?.getD [])[15]?.getD gf192Zero).w2) hRowEq
  exact (show (0 : UInt64) ≠ 1 by decide) hCell

/-- `whole_view_tv` instantiated with the canonical injective `encodeStage0Row (width s.depth)`,
eliminating any unconstrained caller-supplied `encode` parameter. -/
theorem whole_view_tv_stage0Row (s : CircuitDynamicStatement) (a b : CircuitDynamicWitness)
    (ha : ValidCircuitWitness s a = true) (hb : ValidCircuitWitness s b = true)
    (rest : SaltSource) (u : Tab × Tab)
    (hw : ∀ i < s.numWires, u.1 i = a.privWires[i]?.getD gf192Zero)
    (A : Distinguisher s (stage0RowCard (Scaled.width s.depth))) {qInit qRo : Nat}
    (budget : ∀ init p, WithinBudget ⟨qInit, qRo⟩ (A init p)) :
    QProb.le
      (SampleDist.tv
        (realRo s a rest u (encodeStage0Row (Scaled.width s.depth)) A)
        (idealRo s a b rest u (encodeStage0Row (Scaled.width s.depth)) A))
      (roPrfAdvBound (count s * (count s - 1) / 2 +
        (count s - Scaled384.stageCount (remain s.depth) 2 s.queries) * qRo) (2^384) positive) :=
  whole_view_tv s a b ha hb rest u hw (encodeStage0Row (Scaled.width s.depth)) A budget

end Aurora.Exec.Circuit384.Stage0Rom

end
