module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.CircuitDynamic
public import Aurora.Exec.CircuitSigmaSound
public import Aurora.Proof.PresSquares.Sampling

/-!
# The circuit experiment

The root and the two prefix logs are fixed before drawing the separation tape.
A strategy chooses a cubic message from that tape and the preceding rounds,
the opening and the two masked coefficients before the line challenge,
the two responses before the batching challenge `β`, the companion-mask
evaluation `maskEval` after `β` and before the companion-mask challenge `γ`,
and its WHIR proof after seeing `γ`. WHIR still runs its actual framed
verifier, so the probability of accepting a false linear claim is charged
separately.

The replay theorem below identifies one realized transcript of this experiment
with the deterministic receiver. It makes no distributional assertion about
Fiat–Shamir outputs.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false

public section

namespace Aurora.Exec.Circuit384

open Aurora.Prelude (Digest384)
open Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W Tab)
open Aurora.Proof.ProvableCircuit Aurora.Proof.PresSquares
open Aurora.Proof.Soundcalc (ExactRat)

structure CircuitStrategy384 where
  send : List W → RoundLog W → Words W
  opening : List W → RoundLog W → Opening W
  k : List W → RoundLog W → W × W
  answer : List W → RoundLog W → W → W × W
  maskEval : List W → RoundLog W → W → W → W
  stages : List W → RoundLog W → W → W → W → List Scaled384.Stage

abbrev CircuitEvent384 := List W → RoundLog W → W → W → W → Bool

@[expose] def responseAt (a : CircuitStrategy384) (ts : List W) (tr : RoundLog W) (e : W) :=
  let k := a.k ts tr
  answered k.1 k.2 (a.answer ts tr) e

/-- The actual six-equation batch, with the two coins made explicit. -/
@[expose] def claimAt (s : CircuitDynamicStatement) (a : CircuitStrategy384)
    (ts : List W) (tr : RoundLog W) (e β : W) : Lin :=
  let τ := tauPoint gf192RingModel (m := s.circuit.depth) ts
  let x := atPoint gf192RingModel (m := s.circuit.depth) tr
  let l := linearColumns s.depth s.numWires s.circuit s.pubInputs x
  batch s.depth s.base l.1 l.2.1 l.2.2 (linearPadClaim s.depth s.numWires (tr.map Prod.snd))
    (eqAt gf192RingModel τ x) e β (a.opening ts tr) (responseAt a ts tr e)

@[expose] def stageSeed (s : CircuitDynamicStatement) (root : Digest384)
    (a : CircuitStrategy384) (ts : List W) (tr : RoundLog W) (e β : W) :=
  let seed := (tr.map Prod.fst).foldl nextRound (beginProof s root)
  maskBatchSeed seed (a.opening ts tr) (responseAt a ts tr e) (a.maskEval ts tr e β)

/-- In the WHIR seed both coefficient commitments come from the prefix
before the line draw, the two response coordinates may depend on `e`,
and `maskEval` may depend on both `e` and `β`. The companion-mask
combiner `γ` is not an input to this transition. -/
theorem stageSeed_chronology (s : CircuitDynamicStatement) (root : Digest384)
    (a : CircuitStrategy384) (ts : List W) (tr : RoundLog W) (e β : W) :
    let seed := (tr.map Prod.fst).foldl nextRound (beginProof s root)
    let committed := maskSeed seed (a.opening ts tr) (a.k ts tr).1 (a.k ts tr).2
    let response := a.answer ts tr e
    let batched := CircuitFS.step committed 0x42415443
      (Scaled.limbs response.1 ++ Scaled.limbs response.2)
    stageSeed s root a ts tr e β =
      CircuitFS.step batched 0x4d534b (Scaled.limbs (a.maskEval ts tr e β)) := by
  rfl

@[expose] def whirPass384 (s : CircuitDynamicStatement) (root : Digest384)
    (a : CircuitStrategy384) : CircuitEvent384 := fun ts tr e β γ =>
  let l := claimAt s a ts tr e β
  Scaled384.verifyScheduled s.depth s.depth 2 s.queries (stageSeed s root a ts tr e β)
    l.terms (maskedTarget l.offset γ (a.maskEval ts tr e β)) [gf192One, γ] root
    (a.stages ts tr e β γ)

@[expose] def interactivePass384 (s : CircuitDynamicStatement) (root : Digest384)
    (a : CircuitStrategy384) : CircuitEvent384 := fun ts tr e β γ =>
  s.admitted && decide (tr.length = s.circuit.depth) &&
    verifyCircuitZerocheck gf192RingModel s.circuit s.pubInputs (tauPoint gf192RingModel ts)
      (tr.map Prod.snd) (fun _ _ _ _ _ => whirPass384 s root a ts tr e β γ)
      ⟨tr, a.opening ts tr⟩

/-- All ordered pairs, retaining multiplicity. -/
@[expose] def draws₂ {X : Type} (xs : List X) : List (X × X) :=
  xs.flatMap fun x => xs.map (x, ·)

theorem draws₂_card {X : Type} (xs : List X) :
    (draws₂ xs).length = xs.length * xs.length := by
  simp only [draws₂, List.length_flatMap, List.length_map, List.map_const', List.sum_replicate_nat]

theorem draws₂_count {X : Type} (xs : List X) (p : X → X → Bool) :
    ((draws₂ xs).filter fun t => p t.1 t.2).length =
      (xs.flatMap fun x => xs.filter (p x)).length := by
  simp only [draws₂, List.filter_flatMap, List.filter_map, Function.comp_def, List.length_flatMap,
    List.length_map]

/-- All ordered triples, retaining multiplicity. -/
@[expose] def draws₃ {X : Type} (xs : List X) : List (X × X × X) :=
  xs.flatMap fun x => (draws₂ xs).map (x, ·)

theorem draws₃_card {X : Type} (xs : List X) :
    (draws₃ xs).length = xs.length * (xs.length * xs.length) := by
  simp only [draws₃, List.length_flatMap, List.length_map, List.map_const',
    List.sum_replicate_nat, draws₂_card]

theorem draws₃_count {X : Type} (xs : List X) (p : X → X → X → Bool) :
    ((draws₃ xs).filter fun t => p t.1 t.2.1 t.2.2).length =
      (xs.flatMap fun x => (draws₂ xs).filter fun t => p x t.1 t.2).length := by
  simp only [draws₃, List.filter_flatMap, List.filter_map, Function.comp_def,
    List.length_flatMap, List.length_map]

@[expose] def stageMass {A B : Type} (xs : List A) (ys : List B)
    (hx : 0 < xs.length) (hy : 0 < ys.length) (test : A → B → Bool) : ExactRat :=
  ⟨countPairs xs ys test, xs.length * ys.length, Nat.mul_pos hx hy⟩

/-- Independent, uniform τ, cubic, line, batching (`β`) and companion-mask (`γ`) coins. -/
@[expose] def interactiveMass (s : CircuitDynamicStatement) (a : CircuitStrategy384)
    (coins : List W) (pos : 0 < coins.length) (event : CircuitEvent384) : ExactRat :=
  stageMass (draws₂ (coinDraws coins s.circuit.depth)) (draws₃ coins)
    (by rw [draws₂_card,coinDraws_card]; exact Nat.mul_pos (Nat.pow_pos pos) (Nat.pow_pos pos))
    (by rw [draws₃_card]; exact Nat.mul_pos pos (Nat.mul_pos pos pos))
    (fun tapes triple => event tapes.1 (play (a.send tapes.1) tapes.2)
      triple.1 triple.2.1 triple.2.2)

/-- `d` separation + `3d` cubic + `7` line/batching + `1` companion-mask (`γ`) challenges. -/
@[expose] def algebraError384 (s : CircuitDynamicStatement) (coins : List W)
    (pos : 0 < coins.length) : ExactRat :=
  ExactRat.mkPos (s.circuit.depth + 3*s.circuit.depth + 8) coins.length pos

theorem algebraError384_positive (s : CircuitDynamicStatement) (coins : List W)
    (pos : 0 < coins.length) : 0 < (algebraError384 s coins pos).num :=
  Nat.zero_lt_succ _

/-! ## Exact chronological embedding of the byte verifier's transcript -/

@[expose] def replayStrategy (p : CircuitProof384) : CircuitStrategy384 where
  send _ tr := p.messages[tr.length]?.getD (gf192Zero,gf192Zero,gf192Zero)
  opening _ _ := p.opening
  k _ _ := (p.response.k0,p.response.k1)
  answer _ _ _ := (p.response.ra,p.response.rb)
  maskEval _ _ _ _ := p.maskEval
  stages _ _ _ _ _ := p.stages

@[expose] def separationTape (s : CircuitDynamicStatement) (root : Digest384) : List W :=
  (List.range s.circuit.depth).map fun i =>
    CircuitFS.sample (CircuitFS.step (beginProof s root) 0x544155 [UInt64.ofNat i])

@[expose] def proofLog (s : CircuitDynamicStatement) (p : CircuitProof384) :=
  (replayRounds (beginProof s p.root) p.messages).2

@[expose] def lineCoin (s : CircuitDynamicStatement) (p : CircuitProof384) :=
  let seed := (replayRounds (beginProof s p.root) p.messages).1
  CircuitFS.sample (maskSeed seed p.opening p.response.k0 p.response.k1)

@[expose] def batchCoin (s : CircuitDynamicStatement) (p : CircuitProof384) :=
  let seed := (replayRounds (beginProof s p.root) p.messages).1
  CircuitFS.sample (batchSeed seed p.opening p.response)

@[expose] def maskCoin (s : CircuitDynamicStatement) (p : CircuitProof384) :=
  let seed := (replayRounds (beginProof s p.root) p.messages).1
  maskGamma seed p.opening p.response p.maskEval

private theorem replay_fold (seed : Digest384) (ms : List (Words W)) :
    ms.foldl nextRound seed = (replayRounds seed ms).1 := by
  induction ms generalizing seed with
  | nil => rfl
  | cons msg ms ih => rw [List.foldl_cons, replayRounds, ih]

private theorem play_replay (p : CircuitProof384) (ts : List W) (pre tail : RoundLog W)
    (hm : p.messages = (pre ++ tail).map Prod.fst) :
    playFrom ((replayStrategy p).send ts) pre (tail.map Prod.snd) = pre ++ tail := by
  induction tail generalizing pre with
  | nil => rw [List.map_nil, playFrom_nil, List.append_nil]
  | cons z tail ih =>
    obtain ⟨msg,x⟩ := z
    have step : (replayStrategy p).send ts pre = msg := by
      simp only [replayStrategy, hm, List.map_append, List.map_cons]
      rw [List.getElem?_append_right (by rw [List.length_map]; exact Nat.le_refl _), List.length_map, Nat.sub_self]
      rfl
    rw [List.map_cons, playFrom_cons, step, ih]
    · rw [List.append_assoc, List.singleton_append]
    · rw [List.append_assoc, List.singleton_append, hm]

theorem replayStrategy_play (s : CircuitDynamicStatement) (p : CircuitProof384) :
    play ((replayStrategy p).send (separationTape s p.root)) ((proofLog s p).map Prod.snd) =
      proofLog s p :=
  play_replay p _ [] (proofLog s p) (replay_messages _ _).symm

theorem verifyCircuitDynamic384_eq_interactive (s : CircuitDynamicStatement) (p : CircuitProof384) :
    verifyCircuitDynamic384 s p = interactivePass384 s p.root (replayStrategy p)
      (separationTape s p.root) (proofLog s p) (lineCoin s p) (batchCoin s p) (maskCoin s p) := by
  have hlen : (proofLog s p).length = p.messages.length := by
    have h := congrArg List.length (replay_messages (beginProof s p.root) p.messages)
    rw [List.length_map] at h
    exact h
  have hseed : stageSeed s p.root (replayStrategy p) (separationTape s p.root)
      (proofLog s p) (lineCoin s p) (batchCoin s p) =
      maskBatchSeed (replayRounds (beginProof s p.root) p.messages).1
        p.opening p.response p.maskEval := by
    rw [stageSeed_chronology]
    rw [proofLog, replay_messages, replay_fold]
    rfl
  rw [interactivePass384, hlen]
  unfold verifyCircuitDynamic384 checkAt verifyCircuitZerocheck checkTerminal whirPass384
  dsimp only
  rw [hseed]
  rfl

end Aurora.Exec.Circuit384
end
