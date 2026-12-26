module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/

public import Aurora.Exec.CircuitAlphabet
public import Aurora.Exec.CircuitProximity

/-!
# Full GF(2^192) challenge experiment

Specialize the masked product and circuit receiver to all three limbs.
The cardinality and no-duplication proofs are for the independent uniform
experiment. Applicability to a deterministic transcript requires a separate
reduction. The full-field lists below appear only in propositions.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.Circuit384

open Aurora.Prelude (Digest384)
open Aurora.Proof.Soundcalc (ExactRat)
open Aurora.Proof.JaggedRound (nodup_iff)
open Aurora.Proof.ProvableCircuit
open Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W Tab)

/-- Separate the two charges at any realized prefix. The prover has seen the
line challenge when choosing its response, but has not yet seen the final
batching scalar. -/
theorem sigma_counts384 (s : CircuitDynamicStatement) (a : CircuitStrategy384)
    (ts : List W) (tr : RoundLog W) (f : Tab) (e : W) :
    let τ := tauPoint gf192RingModel (m := s.circuit.depth) ts
    let x := atPoint gf192RingModel (m := s.circuit.depth) tr
    let v := linearColumns s.depth s.numWires s.circuit s.pubInputs x
    let mask := linearPadClaim s.depth s.numWires (tr.map Prod.snd)
    let w := eqAt gf192RingModel τ x
    let o := a.opening ts tr
    let wrong := decide (o ≠ expectedSeal s.base v.1 v.2.1 v.2.2 mask w f)
    let holds := fun r => allSix s.depth s.base v.1 v.2.1 v.2.2 mask w r o (responseAt a ts tr r) f
    ((fieldCoins).filter fun r => wrong && holds r).length ≤ 2 ∧
    ((fieldCoins).filter fun β =>
      !(holds e) && decide ((claimAt s a ts tr e β).eval f = gf192Zero)).length ≤ 5 ∧
    countPairs fieldCoins fieldCoins (fun r β =>
      wrong && decide ((claimAt s a ts tr r β).eval f = gf192Zero)) ≤ 7 * 2^192 := by
  intro τ x v mask w o wrong holds
  let k := a.k ts tr
  refine ⟨response_false_le gf192_cancel s.depth s.base v.1 v.2.1 v.2.2 mask w o
    k.1 k.2 (a.answer ts tr) f s.capacity fieldCoins fieldCoins_nodup,
    batch_false_le gf192_cancel s.depth s.base v.1 v.2.1 v.2.2 mask w e o
      (responseAt a ts tr e) f fieldCoins fieldCoins_nodup, ?_⟩
  have h := sigma_false_le gf192_cancel s.depth s.base v.1 v.2.1 v.2.2 mask w o
    k.1 k.2 (a.answer ts tr) f s.capacity fieldCoins fieldCoins_nodup
  rw [← Nat.mul_assoc 7] at h
  exact Nat.le_trans (Nat.le_of_mul_le_mul_right h fieldCoins_pos)
    (Nat.le_of_eq (congrArg (7 * ·) fieldCoins_length))

/-- On the exact claim passed to WHIR the algebraic loss is at most 7/2^192. -/
theorem sigma_probability384 (s : CircuitDynamicStatement) (a : CircuitStrategy384)
    (ts : List W) (tr : RoundLog W) (f : Tab) :
    let τ := tauPoint gf192RingModel (m := s.circuit.depth) ts
    let x := atPoint gf192RingModel (m := s.circuit.depth) tr
    let v := linearColumns s.depth s.numWires s.circuit s.pubInputs x
    let mask := linearPadClaim s.depth s.numWires (tr.map Prod.snd)
    let w := eqAt gf192RingModel τ x
    (sigmaMass fieldCoins fieldCoins_pos fun e β =>
      decide (a.opening ts tr ≠ expectedSeal s.base v.1 v.2.1 v.2.2 mask w f) &&
      decide ((claimAt s a ts tr e β).eval f = gf192Zero)).le
        (ExactRat.mkPos 7 (2^192)) := by
  intro τ x v mask w
  let k := a.k ts tr
  have h := sigma_false_probability gf192_cancel s.depth s.base v.1 v.2.1 v.2.2 mask w
    (a.opening ts tr) k.1 k.2 (a.answer ts tr) f s.capacity fieldCoins fieldCoins_nodup fieldCoins_pos
  have eq : ExactRat.mkPos 7 (fieldCoins).length fieldCoins_pos = ExactRat.mkPos 7 (2^192) := by
    simp only [ExactRat.mkPos,fieldCoins_length]
  rw [eq] at h
  exact h

theorem algebraError384_full (s : CircuitDynamicStatement) :
    algebraError384 s fieldCoins fieldCoins_pos =
      ExactRat.mkPos (s.circuit.depth + 3*s.circuit.depth + 8) (2^192) := by
  simp only [algebraError384, ExactRat.mkPos, fieldCoins_length]

-- Keep the finite experiment symbolic during elaboration of ListNodup.
attribute [local irreducible] fieldRange

/-- Full-field specialization of the interactive experiment. The concrete
WHIR error remains visible, including any prefix extraction failure and
discrepancy between observed and independently sampled query positions. -/
theorem interactive_knowledge384_full (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) (candidate : StageDecoder384) :
    (interactiveMass s a fieldCoins fieldCoins_pos (knowledgeFailure384 s root log a)).le
      ((ExactRat.mkPos (s.circuit.depth + 3*s.circuit.depth + 8) (2^192)).add
        (proximityError384 s root log a fieldCoins fieldCoins_pos candidate)) := by
  have h := interactive_proximity384 s root log a fieldCoins
    ((nodup_iff fieldCoins).mpr fieldCoins_nodup) fieldCoins_pos candidate
  rw [algebraError384_full] at h
  exact h

end Aurora.Exec.Circuit384
end
