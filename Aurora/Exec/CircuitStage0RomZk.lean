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

There are two different sampling questions. For a fixed set of hidden rows,
`SaltedRows` samples independent salts and looks up actual payloads in one
lazy oracle. For Fiat–Shamir, the opened set itself depends on the commitment.
In the row-separated model we can first draw *all* leaf outputs, compute the
tree, squeeze the statement/root challenge, and only then learn the queried
positions. Each leaf lives at its own address, so its salt is still uniform
conditional on its digest. The real table has the digest installed there.
The ideal table retains these entries only at opened positions.

The conditional bound below is pointwise in the public coins and remaining
table. It allows arbitrary adaptive direct queries, even with the entire
leaf vector available. It makes no pseudorandomness claim for Keccak or for
the deterministic expansion of the prover's hiding salt.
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

/-- Distinct namespaces for statement/root challenges and indexed row payloads.
The bound is uniform in the finite encoding of each payload. -/
@[expose] def domain (s : CircuitDynamicStatement) (d : Nat) :=
  2^384 * 2^384 + count s * d

abbrev Challenges (s : CircuitDynamicStatement) (d : Nat) := Fin (domain s d) → Alphabet
abbrev Oracle (s : CircuitDynamicStatement) (d : Nat) := Table (2^384) (domain s d) (2^384)
abbrev Distinguisher (s : CircuitDynamicStatement) (d : Nat) :=
  Digest384 → CircuitProof384 → Test (2^384) (domain s d) (2^384)

variable {d : Nat}

@[expose] def challenge (s : CircuitDynamicStatement) (F : Challenges s d)
    (root : Digest384) : Digest384 :=
  digestOf (F (Fin.castAdd (count s * d) (packSeedDom (digestCode s.digest) (digestCode root))))

@[expose] def address (s : CircuitDynamicStatement) (i : Fin (count s)) (x : Fin d) :
    Fin (domain s d) :=
  Fin.natAdd (2^384 * 2^384) (packSeedDom i x)

theorem address_inj (s : CircuitDynamicStatement) (i j : Fin (count s)) (x y : Fin d)
    (h : address s i x = address s j y) : i = j ∧ x = y := by
  apply packSeedDom_inj (Nat.zero_lt_of_lt x.isLt)
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

@[expose] def firstOpening (p : CircuitProof384) :=
  (p.stages.head?.getD default).opening

@[expose] def unopened (s : CircuitDynamicStatement) (qs : Array Nat) : List (Fin (count s)) :=
  (List.finRange (count s)).filter fun i => !(qs.contains i.val)

theorem mem_unopened (s : CircuitDynamicStatement) (qs : Array Nat) (i : Fin (count s)) :
    i ∈ unopened s qs ↔ i.val ∉ qs := by
  simp [unopened]

/-- Public openings are programmed in *both* experiments. The only data
consulted here are the public opening and the sampled digest vector. -/
@[expose] def openedTable (s : CircuitDynamicStatement) (encode : Payload → Fin d)
    (v : Leaves s) (p : CircuitProof384) (H : Oracle s d) : Oracle s d :=
  let o := firstOpening p
  (o.path.indices.toList.zip (o.salts.zip o.rows)).foldl (fun h e =>
    if hi : e.1 < count s then
      let i : Fin (count s) := ⟨e.1, hi⟩
      install h (digestCode e.2.1) (address s i (encode e.2.2)) (v i)
    else h) H

/-- The hidden preimages are computed from the very same interleaved code
as the prover. Query selection comes from the generated proof. -/
@[expose] def hiddenInputs (s : CircuitDynamicStatement) (encode : Payload → Fin d)
    (salts : SaltSource) (u : Tab × Tab) (v : Leaves s) (p : CircuitProof384) :=
  let o := commitSalted s.depth 2 (salts 0) [u.1, u.2]
  (unopened s (firstOpening p).path.indices).map fun i =>
    (address s i (encode (o.row i.val)), v i)

@[expose] def transcript (s : CircuitDynamicStatement) (a : CircuitDynamicWitness)
    (salts : SaltSource) (u : Tab × Tab) (F : Challenges s d) (v : Leaves s) :=
  let init := challenge s F (tree v).root
  withTree (tree v) (atSeed s a salts u init)

abbrev digestCard := 2^384

theorem positive : 0 < digestCard := Nat.pow_pos (by decide)

/-- Conditional on the sampled leaves and the rest of the oracle, place the
hidden entries at independent salts. Only the leaves in the actual path
have been exposed. -/
@[expose] def real (s : CircuitDynamicStatement) (a : CircuitDynamicWitness)
    (salts : SaltSource) (u : Tab × Tab) (encode : Payload → Fin d)
    (A : Distinguisher s d) (F : Challenges s d) (H : Oracle s d) (v : Leaves s) :
    SampleDist Bool :=
  let init := challenge s F (tree v).root
  let p := transcript s a salts u F v
  program positive F (A init p) (openedTable s encode v p H) (hiddenInputs s encode salts u v p)

/-- Only revealed preimages are installed. No private payload is read by
the table simulation. -/
@[expose] def ideal (s : CircuitDynamicStatement) (a : CircuitDynamicWitness)
    (salts : SaltSource) (u : Tab × Tab) (encode : Payload → Fin d)
    (A : Distinguisher s d) (F : Challenges s d) (H : Oracle s d) (v : Leaves s) :
    SampleDist Bool :=
  let init := challenge s F (tree v).root
  let p := transcript s a salts u F v
  .pure (runPrfOnTables F (openedTable s encode v p H) (A init p))

/-- The query set can depend on the whole vector of sampled leaves through
the root and the actual Fiat–Shamir challenge. Equality is of entire proofs,
including both the root and the auxiliary hashes. The ideal experiment uses
the translated *other* witness and needs no unopened payloads from either. -/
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
    QProb.le (SampleDist.tv (real s a salts u encode A F H v)
      (ideal s b salts z encode A F H v))
      (roPrfAdvBound ((unopened s qs).length * qRo) (2^384) positive) := by
  intro init z p qs
  obtain ⟨w, inv, same⟩ := shared_tree_view s a b ha hb salts u hw init (tree v)
  have eq : transcript s b salts z F v = p := same
  refine ⟨w, inv, eq, ?_⟩
  have h := program_tv positive F (openedTable s encode v p H)
    (hiddenInputs s encode salts u v p) (A init p) (budget init p)
  have len : (hiddenInputs s encode salts u v p).length = (unopened s qs).length :=
    List.length_map _
  rw [len] at h
  unfold ideal
  rw [eq]
  exact h

/-- Full independent tables for the two RO namespaces, leaf digests and
revealed salts. The same distribution of coins works for both witnesses. -/
abbrev Coins (s : CircuitDynamicStatement) (d : Nat) :=
  Challenges s d × Oracle s d × Leaves s × Leaves s

@[expose] def coins (s : CircuitDynamicStatement) (d : Nat) : SampleDist (Coins s d) :=
  (SaltedRows.salts positive (domain s d)).product
    ((SaltedRows.salts positive (2^384 * domain s d)).product
      ((SaltedRows.salts positive (count s)).product (SaltedRows.salts positive (count s))))

@[expose] def stageSalts (s : CircuitDynamicStatement) (rest : SaltSource)
    (r : Leaves s) : SaltSource
  | 0, i => if hi : i < count s then digestOf (r ⟨i,hi⟩) else default
  | j+1, i => rest (j+1) i

/-- Average the conditional bound over fresh oracle tables, digests and
salts. Any uniform cap on the number of hidden rows suffices. -/
theorem whole_view_tv (s : CircuitDynamicStatement) (a b : CircuitDynamicWitness)
    (ha : ValidCircuitWitness s a = true) (hb : ValidCircuitWitness s b = true)
    (rest : SaltSource) (u : Tab × Tab)
    (hw : ∀ i < s.numWires, u.1 i = a.privWires[i]?.getD gf192Zero)
    (encode : Payload → Fin d) (A : Distinguisher s d) {qInit qRo n : Nat}
    (budget : ∀ init p, WithinBudget ⟨qInit,qRo⟩ (A init p))
    (cap : ∀ (F : Challenges s d) v r, (unopened s (firstOpening
      (transcript s a (stageSalts s rest r) u F v)).path.indices).length ≤ n) :
    QProb.le (SampleDist.tv
      ((coins s d).bind fun (F,H,v,r) =>
        real s a (stageSalts s rest r) u encode A F H v)
      ((coins s d).bind fun (F,H,v,r) =>
        let salts := stageSalts s rest r
        let z := translateWholeView s a b (challenge s F (tree v).root) salts u
        ideal s b salts z encode A F H v))
      (roPrfAdvBound (n * qRo) (2^384) positive) := by
  apply sampleDist_tv_bind_le_of_pointwise
  rintro ⟨F,H,v,r⟩ _
  have h := blinded_stage0_rom s a b ha hb (stageSalts s rest r) u hw encode A budget F H v
  exact QProb.le_trans h.2.2.2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right qRo (cap F v r)))

/-- The full leaf count always supplies a cap, including for failed or empty paths. -/
theorem unopened_le (s : CircuitDynamicStatement) (qs : Array Nat) :
    (unopened s qs).length ≤ count s :=
  Nat.le_trans (List.length_filter_le _ _) (by simp)

/-! ## Direct lazy sampling with a specified opening set

These bounds access the actual interleaved payloads through the lazy oracle.
The observer can recompute a root, any Steiner path, and the next challenge.
The untagged variant corresponds to the salt/payload input of `rowHashSalted`.
It must also account for equal salts on equal payloads.
-/

@[expose] def payloads (s : CircuitDynamicStatement) (qs : Array Nat)
    (u : Tab × Tab) (encode : Payload → Fin d) :
    Fin (unopened s qs).length → Fin d :=
  let o := commitSalted s.depth 2 (fun _ => default) [u.1, u.2]
  fun j => encode (o.row ((unopened s qs).get j).val)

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

end Aurora.Exec.Circuit384.Stage0Rom

end
