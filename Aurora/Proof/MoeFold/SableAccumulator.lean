module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.SableMoeBlock
public import Aurora.Proof.FoldCore.RamAndAccumulator
public import Aurora.Proof.MoeFold.BackendRotation

/-! # Checked integer layers in the local folding accumulator

The local transcript contains the actual activation and active-weight claims.
It is for the transparent prover. It provides neither a hiding commitment nor
a sampler for the challenge schedule.
-/

public section
namespace Aurora.Proof.MoeFold

open Aurora.Core.Syntax Aurora.Proof.FoldCore Aurora.Proof.SableMoeBlock

variable {d h e : Nat}

/-- Three canonical field words per layer in forward order. -/
@[expose] def sableLayerWords (l : MoeLayerSpec Fp61 e) : List UInt64 :=
  Fp61.encodeWords l.actIn ++ Fp61.encodeWords l.weightClaim ++ Fp61.encodeWords l.actOut

/-- Keep the phase index global when extending a nonempty accumulator.
The deterministic integer verifier uses no openings or RAM deltas. -/
@[expose] def appendSableLayers (coins : Nat → Fp61 × Fp61) :
    List (MoeLayerSpec Fp61 e) → FoldAcc Fp61 → Option (FoldAcc Fp61)
  | [], acc => some acc
  | l :: ls, acc =>
    (foldAccStep Fp61.ringModel .localProver acc
      ⟨coins acc.phaseCount, [], 0, sableLayerWords l, [], none, [], 0⟩).bind
      (appendSableLayers coins ls)

theorem appendSableLayers_exact (coins : Nat → Fp61 × Fp61)
    (ls : List (MoeLayerSpec Fp61 e)) (acc : FoldAcc Fp61)
    (sorted : StrictlySortedRamSlots acc.ramBoundary = true) :
    ∃ out, appendSableLayers coins ls acc = some out ∧
      out.phaseCount = acc.phaseCount + ls.length ∧
      out.transcriptDigest = acc.transcriptDigest ++ ls.flatMap sableLayerWords ∧
      out.ramBoundary = acc.ramBoundary ∧ out.deferredWordClaims = acc.deferredWordClaims := by
  induction ls generalizing acc with
  | nil => exact ⟨acc, rfl, rfl, by simp, rfl, rfl⟩
  | cons l ls ih =>
    have merge : mergeSparseRamSlots acc.ramBoundary [] = some acc.ramBoundary := by
      cases acc.ramBoundary <;> rfl
    let next := { acc with
      phaseCount := acc.phaseCount + 1
      cwyzPhases := coins acc.phaseCount :: acc.cwyzPhases
      transcriptDigest := acc.transcriptDigest ++ sableLayerWords l }
    have step : appendSableLayers coins (l :: ls) acc = appendSableLayers coins ls next := by
      rw [appendSableLayers, foldAccStep, sorted]
      simp only [StrictlySortedRamSlots, Bool.and_self, ↓reduceIte, merge, combineHilbertSquare_none]
      rfl
    obtain ⟨out, run, count, words, ram, claims⟩ := ih next sorted
    refine ⟨out, step.trans run, ?_, ?_, ram, claims⟩
    · rw [count, List.length_cons]
      dsimp only [next]
      omega
    · rw [words, List.flatMap_cons, ← List.append_assoc]

/-- Run the *same* receipt projection through the Horner fold and the open
accumulator. A malformed receipt or RAM boundary fails closed. -/
@[expose] def runSableAccumulator (ch : Fp61) (coins : Nat → Fp61 × Fp61)
    (ls : List (SableLayerReceipt d h e)) (x : SableVec d) (acc : FoldAcc Fp61) :
    Option (MoeLayerFoldState Fp61 × FoldAcc Fp61) :=
  if verifySableChain ls x then
    let rows := receiptLayers ch ls x
    let st := runMoeForwardL2 Fp61.ringModel ch rows ⟨0, Fp61.zero, activationClaim ch x, 0, 0⟩
    (appendSableLayers coins rows acc).map (st, ·)
  else none

theorem projectSableChain_length (ch : Fp61) (ps : List (SableMoeLayerSpec d h e))
    (x : SableVec d) : (projectSableChain ch ps x).length = ps.length := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih => rw [projectSableChain, List.length_cons, ih, List.length_cons]

/-- From checked vector steps, derive all scalar claims from integer
execution, including each layer's active weights in the exact same order. -/
theorem runSableAccumulator_exact (ch : Fp61) (coins : Nat → Fp61 × Fp61)
    (ls : List (SableLayerReceipt d h e)) (x : SableVec d) (acc : FoldAcc Fp61)
    (sorted : StrictlySortedRamSlots acc.ramBoundary = true)
    (ok : verifySableChain ls x = true) :
    let ps := ls.map (·.params)
    let rows := projectSableChain ch ps x
    ∃ st out, runSableAccumulator ch coins ls x acc = some (st, out) ∧
      st.curAct = activationClaim ch (evalSableChain ps x) ∧
      st.foldedWeightAcc = hornerClaims Fp61.ringModel ch Fp61.zero (rows.map (·.weightClaim)) ∧
      st.layersProcessed = ls.length ∧
      out.phaseCount = acc.phaseCount + ls.length ∧
      out.transcriptDigest = acc.transcriptDigest ++ rows.flatMap sableLayerWords := by
  intro ps rows
  have len : rows.length = ls.length := (projectSableChain_length ch ps x).trans (List.length_map ..)
  obtain ⟨out, run, count, words, _, _⟩ := appendSableLayers_exact coins rows acc sorted
  obtain ⟨conn, last⟩ := projectSableChain_connected ch ps x
  let init : MoeLayerFoldState Fp61 := ⟨0, Fp61.zero, activationClaim ch x, 0, 0⟩
  have fold := forwardL2_moe_chain_sound Fp61.ringModel ch rows init conn
  refine ⟨runMoeForwardL2 Fp61.ringModel ch rows init, out, ?_, fold.2.2.trans last,
    fold.2.1, fold.1.trans ((Nat.zero_add _).trans len), count.trans (congrArg _ len), words⟩
  simp only [runSableAccumulator, ok, ↓reduceIte, receiptLayers_exact ch ls x ok]
  rw [show appendSableLayers coins (projectSableChain ch (ls.map (·.params)) x) acc = some out from run]
  rfl

theorem runSableAccumulator_verified (ch : Fp61) (coins : Nat → Fp61 × Fp61)
    (ls : List (SableLayerReceipt d h e)) (x : SableVec d) (acc : FoldAcc Fp61)
    {result} (ok : runSableAccumulator ch coins ls x acc = some result) :
    verifySableChain ls x = true := by
  unfold runSableAccumulator at ok
  split at ok
  · assumption
  · contradiction

end Aurora.Proof.MoeFold
end
