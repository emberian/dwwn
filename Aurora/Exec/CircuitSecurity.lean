module

public import Aurora.Exec.CircuitReplay
public import Aurora.Exec.CircuitSigmaProfile

/-!
# From pre-challenge observations to the byte verifier

The reference game fixes the oracle log, strategy and root before sampling.
Every failed extraction on accepted bytes gives either a public mismatch or
a member of a counted set of tapes. We keep the change of measure explicit.
The finite estimate works even if the observed tapes have arbitrary bias.
The separate compiler estimate requires quantitative transfer hypotheses.
A digest-width calculation cannot supply those hypotheses.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section

namespace Aurora.Exec.Circuit384
open Aurora.Prelude (Digest384)
open Aurora.Exec.Scaled (W Tab limbs)
open Aurora.Proof.ProvableCircuit
open Aurora.Proof.Soundcalc
open Aurora.Prob.FinProb (QProb)

/-- Unamplified algebraic loss of d separation, d cubic, two mask draws and the
companion-mask combiner γ (`4d + 8`). -/
@[expose] def algebraBudget (s : CircuitDynamicStatement) :=
  ExactRat.mkPos (s.circuit.depth + 3*s.circuit.depth + 8) (2^192)

/-- Keep the cardinality of the challenge alphabet symbolic in executable
definitions. Only proof statements instantiate the full field. -/
@[expose] def referenceBudget (s : CircuitDynamicStatement) (proximity : ExactRat) :=
  (algebraBudget s).add proximity

/-- Observed tapes in excess of a k-fold density bound, plus the mass of
public transcripts inconsistent with the selected strategy or root. -/
@[expose] def replayCost (s : CircuitDynamicStatement) (root : Digest384) (a : CircuitStrategy384)
    (xs : List ByteArray) (px : 0 < xs.length) (coins : List W) (pos : 0 < coins.length) (k : Nat) :=
  (excess xs px (grid384 s.circuit.depth coins) (grid384_pos _ coins pos)
    (project384 s) k).add (empirical xs px (replayMiss s root a))

attribute [local irreducible] fieldRange

/-- Sharper reference experiment. A decoded table satisfying the linear
claim on every tape pays no proximity loss. The evidence for the decoder, independent
reference count and the resampling discrepancy stays in the statement. -/
theorem reference_measured (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) (candidate : StageDecoder384) :
    (interactiveMass s a fieldCoins fieldCoins_pos (knowledgeFailure384 s root log a)).le
      (referenceBudget s (measuredProximity384 s root log a fieldCoins fieldCoins_pos candidate)) := by
  have h := interactive_measured384 s root log a fieldCoins
    ((Aurora.Proof.JaggedRound.nodup_iff _).mpr fieldCoins_nodup) fieldCoins_pos candidate
  rw [algebraError384_full] at h
  exact h

/-- For an arbitrary observed population with multiplicities. No replacement
of a Keccak output by a uniform random variable is implicit in this result. -/
theorem measured_wire_bound384 (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) (candidate : StageDecoder384)
    (xs : List ByteArray) (px : 0 < xs.length) (k : Nat) :
    let proximity := measuredProximity384 s root log a fieldCoins fieldCoins_pos candidate
    (empirical xs px (wireFailure s log)).le
      (((referenceBudget s proximity).mul (ExactRat.ofNat k)).add
        (replayCost s root a xs px fieldCoins fieldCoins_pos k)) := by
  intro proximity
  have h := transport_le xs px (grid384 s.circuit.depth fieldCoins)
    (grid384_pos _ _ fieldCoins_pos) (project384 s) k (wireFailure s log)
    (replayMiss s root a) (onTape a (knowledgeFailure384 s root log a))
    (replay_cover s root log a)
  rw [grid384_mass s a fieldCoins fieldCoins_pos] at h
  exact ExactRat.le_trans h (QProb.add_le_add
    (ExactRat.mul_le_mul (reference_measured s root log a candidate)
      (ExactRat.le_refl _)) (ExactRat.le_refl _))

/-- For any chosen proof, failure lies on its chronological branch.
The bound on that set is for a fixed strategy, with the reference tape law.
The observed tape law is handled by verifyCircuitDynamic384_measured. -/
theorem verified_branch384 (s : CircuitDynamicStatement) (raw : ByteArray)
    (log : PreChallenge384) (candidate : StageDecoder384)
    (ok : verifyCircuitBytes384 s raw = true) :
    ∃ p, decodeCircuit384 s raw = some p ∧
      let a := replayStrategy p
      let bad := onTape a (knowledgeFailure384 s p.root log a)
      let draws := grid384 s.circuit.depth fieldCoins
      let loss := proximityError384 s p.root log a fieldCoins fieldCoins_pos candidate
      (empirical draws (grid384_pos _ _ fieldCoins_pos) bad).le (referenceBudget s loss) ∧
      ((∃ w, extractCircuitWitness384 s p.root log = some w ∧ ValidCircuitWitness s w = true) ∨
       circuitTape s p ∈ draws.filter bad) := by
  obtain ⟨p,rd,h⟩ := (verifyCircuitBytes384_iff s raw).mp ok
  refine ⟨p,rd,?_⟩
  intro a bad draws loss
  refine ⟨?_,?_⟩
  · unfold draws bad
    rw [grid384_mass s a fieldCoins fieldCoins_pos]
    exact interactive_knowledge384_full _ _ _ _ _
  · cases good : (Option.getD ((extractCircuitWitness384 s p.root log).map
        (ValidCircuitWitness s)) false) with
    | true =>
      left
      cases he : extractCircuitWitness384 s p.root log with
      | none => rw [he] at good; contradiction
      | some w => rw [he] at good; exact ⟨w,rfl,good⟩
    | false =>
      right
      apply List.mem_filter.mpr
      refine ⟨tape_in_grid s p (verifyCircuitDynamic384_opening s p h).2.1,?_⟩
      unfold bad a
      rw [← replay_failure_at s p.root log _ raw p rd (aligned_replay s p)]
      rw [wireFailure,rd]
      exact Bool.and_eq_true_iff.mpr ⟨ok,congrArg Bool.not good⟩

/-- Separate 512-bit duplex and 384-bit commitment budgets. As with the
calculator these are admission targets for a compiler, not a proof that
any concrete permutation or quantum emulation realizes those targets. -/
@[expose] def compilerLoss384 (logQ : Nat) :=
  (cdhz25MerkleErr 512 logQ).add (cdhz25MerkleErr 384 logQ)

@[expose] def εTotal (s : CircuitDynamicStatement) (proximity : ExactRat) (logQ : Nat) :=
  (cdhz25StateRestorErr (referenceBudget s proximity) logQ).add (compilerLoss384 logQ)

theorem εTotal_positive (s : CircuitDynamicStatement) (p : ExactRat) (logQ : Nat) :
    0 < (εTotal s p logQ).num := by
  have h : 0 < (cdhz25MerkleErr 384 logQ).num :=
    Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hl : 0 < (compilerLoss384 logQ).num :=
    Nat.lt_of_lt_of_le (Nat.mul_pos h (cdhz25MerkleErr 512 logQ).denPos) (Nat.le_add_left _ _)
  exact Nat.lt_of_lt_of_le (Nat.mul_pos hl
    (cdhz25StateRestorErr (referenceBudget s p) logQ).denPos) (Nat.le_add_left _ _)

/-- With no emulation hypothesis, every excess unit over the two
compiler budgets is retained. In particular a fixed-root, deterministic
transcript need not have small replay cost. The result is for finite samples
with multiplicity, not a quantum random-oracle theorem. -/
theorem measured_extraction384 (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) (candidate : StageDecoder384)
    (xs : List ByteArray) (px : 0 < xs.length) (logQ : Nat) :
    let proximity := measuredProximity384 s root log a fieldCoins fieldCoins_pos candidate
    let cost := replayCost s root a xs px fieldCoins fieldCoins_pos (340 * 2^(2*logQ))
    let missing := Proximity.excess cost (compilerLoss384 logQ)
    0 < (εTotal s proximity logQ).num ∧
    (empirical xs px (wireFailure s log)).le
      ((cdhz25StateRestorErr (referenceBudget s proximity) logQ).add
        ((compilerLoss384 logQ).add missing)) := by
  intro proximity cost missing
  exact ⟨εTotal_positive _ _ _, ExactRat.le_trans
    (measured_wire_bound384 s root log a candidate xs px (340 * 2^(2*logQ)))
    (QProb.add_le_add (ExactRat.le_refl _) (Proximity.excess_charge cost _))⟩

/-- Worst-case stratified-query envelope, obtained from the actual conditional
expectation. This direction of the inequality is important when budgeting
for arbitrary messages. -/
theorem verifyCircuitDynamic384_measured (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) (candidate : StageDecoder384)
    (xs : List ByteArray) (px : 0 < xs.length) (k : Nat) :
    let proximity := proximityError384 s root log a fieldCoins fieldCoins_pos candidate
    (empirical xs px (wireFailure s log)).le
      (((referenceBudget s proximity).mul (ExactRat.ofNat k)).add
        (replayCost s root a xs px fieldCoins fieldCoins_pos k)) := by
  intro proximity
  have hp := measured_le_proximity384 s root log a fieldCoins fieldCoins_pos candidate
  exact ExactRat.le_trans (measured_wire_bound384 s root log a candidate xs px k)
    (QProb.add_le_add (ExactRat.mul_le_mul
      (QProb.add_le_add (ExactRat.le_refl (algebraBudget s)) hp)
      (ExactRat.le_refl _)) (ExactRat.le_refl _))

/-- Conditional finite-transcript specialization. The premise bounds
*density excess and replay misses*, independent of extraction and of the
success bit. It must be discharged for the actual adversary experiment.
For arbitrary distributions use verifyCircuitDynamic384_measured above.

The multiplier `340 * 2^(2*logQ)` is the calculator's post-quantum
state-restoration factor. A classical adversary against a random transcript
oracle needs no such premise for the circuit rounds:
`Rom.circuit_rounds_rom_knowledge` in `CircuitRom` bounds the same failure by
a term linear in the number of queries plus the mass of WHIR losses. -/
theorem verifyCircuitDynamic384_knowledge (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) (candidate : StageDecoder384)
    (xs : List ByteArray) (px : 0 < xs.length) (logQ : Nat)
    (transfer : (replayCost s root a xs px fieldCoins fieldCoins_pos
      (340 * 2^(2*logQ))).le (compilerLoss384 logQ)) :
    let proximity := proximityError384 s root log a fieldCoins fieldCoins_pos candidate
    0 < (εTotal s proximity logQ).num ∧
    (empirical xs px (wireFailure s log)).le (εTotal s proximity logQ) := by
  intro proximity
  exact ⟨εTotal_positive _ _ _, ExactRat.le_trans
    (verifyCircuitDynamic384_measured s root log a candidate xs px (340 * 2^(2*logQ)))
    (QProb.add_le_add (ExactRat.le_refl _) transfer)⟩

/-- The fixed-buffer profile retains its sharper bound. -/
theorem algebraBudget_transport_le (s : CircuitDynamicStatement)
    (small : s.circuit.rows.length ≤ CircuitDynamicStatement.transportBank) :
    (algebraBudget s).le (ExactRat.mkPos 64 (2^192)) := by
  have d : s.circuit.depth ≤ 14 := circuitDepth_minimal small
  change (s.circuit.depth + 3*s.circuit.depth + 8) * 2^192 ≤ 64 * 2^192
  exact Nat.mul_le_mul_right _ (by omega)

/-- At most 21 circuit variables give an algebra numerator of at most `4·21 + 8 = 92`. -/
theorem algebraBudget_le (s : CircuitDynamicStatement) (ok : s.admitted = true) :
    (algebraBudget s).le (ExactRat.mkPos 92 (2^192)) := by
  obtain ⟨d,_,_⟩ := s.bounds ok
  change (s.circuit.depth + 3*s.circuit.depth + 8) * 2^192 ≤ 92 * 2^192
  exact Nat.mul_le_mul_right _ (by omega)

set_option exponentiation.threshold 1024 in
/-- Exact charges of the shipped profile. 256 stratified queries at the 5/8
agreement cap cost at most `2^-173` per stage. With the worst-case algebra
term (`92 / 2^192`) the reference budget stays below `2^-172`.
The digest floor is a separate conclusion. -/
theorem shippedProfile_charges :
    (Scaled384.queryError shippedLogQueries (ExactRat.mkPos 5 8)).le (ExactRat.mkPos 1 (2^173)) ∧
    ((ExactRat.mkPos 92 (2^192)).add
      (Scaled384.queryError shippedLogQueries (ExactRat.mkPos 5 8))).le
        (ExactRat.mkPos 1 (2^172)) ∧
    (compilerLoss384 64).le (ExactRat.mkPos 1 (2^128)) := by
  decide

/-- Every admitted statement on the shipped profile: the interactive,
ideal-coin reference budget with the query term at its cap is below `2^-172`.
This is a round-by-round level. It contains neither the measured bias and
residual terms of `proximityError384` nor any Fiat–Shamir loss. -/
theorem shipped_reference_budget (s : CircuitDynamicStatement) (ok : s.admitted = true)
    (profile : s.logQueries = shippedLogQueries) :
    (referenceBudget s (Scaled384.queryError s.logQueries (ExactRat.mkPos 5 8))).le
      (ExactRat.mkPos 1 (2^172)) := by
  rw [profile]
  exact ExactRat.le_trans (QProb.add_le_add (algebraBudget_le s ok) (ExactRat.le_refl _))
    shippedProfile_charges.2.1

set_option exponentiation.threshold 1024 in
/-- What each Fiat–Shamir budget makes of a `2^-172` reference bound. The
quadratic `340·Q²` factor is the calculator's post-quantum [CDHZ25]
state-restoration loss: it leaves `2^-99` at `Q = 2^32` hash queries and only
`2^-35` at `Q = 2^64`. A loss linear in `Q`, the classical shape, leaves
`2^-107` at `Q = 2^64`. The four-query test profile has no margin at all: its
query term is exactly 625/4096 and exceeds one after the quadratic loss. -/
theorem profile384_budgets :
    (cdhz25StateRestorErr (ExactRat.mkPos 1 (2^172)) 32).le (ExactRat.mkPos 1 (2^99)) ∧
    (cdhz25StateRestorErr (ExactRat.mkPos 1 (2^172)) 64).le (ExactRat.mkPos 1 (2^35)) ∧
    ((ExactRat.mkPos 1 (2^172)).mul (ExactRat.ofNat (2^64 + 1))).le (ExactRat.mkPos 1 (2^107)) ∧
    (Scaled384.queryError testLogQueries (ExactRat.mkPos 5 8)).eq (ExactRat.mkPos 625 4096) ∧
    ExactRat.one.lt
      (cdhz25StateRestorErr (Scaled384.queryError testLogQueries (ExactRat.mkPos 5 8)) 64) := by
  decide

private theorem grid_singleton {X Y : Type} [DecidableEq Y] (x : X)
    (ys : List Y) (py : 0 < ys.length) (f : X → Option Y) (k : Nat)
    (hit : ∃ y ∈ ys, f x = some y) (space : 2*k ≤ ys.length) :
    (ExactRat.mkPos 1 2).le (excess [x] Nat.zero_lt_one ys py f k) := by
  obtain ⟨y,hy,e⟩ := hit
  let fee := fun z => [x].countP (fun t => decide (f t = some z)) * ys.length - k * [x].length
  have bound : ∀ l : List Y, y ∈ l → fee y ≤ (l.map fee).sum := by
    intro l
    induction l with
    | nil => intro mem; cases mem
    | cons z zs ih =>
      intro mem
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp mem with rfl | old
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih old) (Nat.le_add_left _ _)
  have cost : fee y = ys.length - k := by
    simp only [fee,List.countP_cons, e, decide_true, List.countP_nil, ↓reduceIte,
      List.length_singleton, Nat.zero_add, Nat.one_mul, Nat.mul_one]
  have half : ys.length ≤ (ys.length - k) * 2 := by
    rw [Nat.two_mul] at space
    have h := Nat.le_sub_of_add_le space
    have hk := Nat.le_trans (Nat.le_add_left _ _) space
    rw [Nat.mul_two]
    exact Nat.le_trans (Nat.le_of_eq (Nat.sub_add_cancel hk).symm)
      (Nat.add_le_add_left h _)
  change 1 * (1 * ys.length) ≤ (ys.map fee).sum * 2
  rw [Nat.one_mul,Nat.one_mul]
  exact Nat.le_trans half (Nat.mul_le_mul_right 2
    (Nat.le_trans (Nat.le_of_eq cost.symm) (bound _ hy)))

/-- One successful test vector cannot validate the sampling law. Its
observed tape alone already spends at least half a unit of replay cost. -/
theorem single_proof_replay_cost (s : CircuitDynamicStatement) (root : Digest384)
    (a : CircuitStrategy384) (raw : ByteArray) (ok : verifyCircuitBytes384 s raw = true) :
    (ExactRat.mkPos 1 2).le
      (replayCost s root a [raw] Nat.zero_lt_one fieldCoins fieldCoins_pos (340 * 2^(2*64))) := by
  obtain ⟨p,hd,h⟩ := (verifyCircuitBytes384_iff s raw).mp ok
  apply ExactRat.le_trans _ (ExactRat.le_add_left _ _)
  refine grid_singleton raw _ _ _ _ ⟨circuitTape s p,
    tape_in_grid s p (verifyCircuitDynamic384_opening s p h).2.1,?_⟩ ?_
  · rw [project384, hd, Option.map_some]
  · simp only [grid384,List.length_flatMap,List.length_map,List.map_const',
      List.sum_replicate_nat,draws₂_card,draws₃_card,
      Aurora.Proof.PresSquares.coinDraws_card,fieldCoins_length]
    exact Nat.le_trans (show 2 * (340 * 2^(2*64)) ≤ 2^192 * (2^192 * 2^192) by decide)
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide)))
        (Nat.pow_pos (Nat.pow_pos (by decide)))))

end Aurora.Exec.Circuit384

end
