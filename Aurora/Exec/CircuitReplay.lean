module

public import Aurora.Exec.CircuitKnowledgeWire
public import Aurora.Exec.CircuitAlphabet
public import Aurora.Exec.CircuitTransport

set_option autoImplicit false
set_option backward.match.sparseCases false
public section

namespace Aurora.Exec.Circuit384
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.KeccakDuplexMerkle
open Aurora.Exec.Scaled (W Tab limbs)
open Aurora.Proof.ProvableCircuit
open Aurora.Proof.PresSquares Aurora.Proof.Soundcalc

/-! Transfer is measured on complete challenge tapes, without assuming that
deterministic Fiat–Shamir outputs are independent uniform field samples.
The projection and the missed-transcript test use only public data. -/

abbrev Tape384 := (List W × List W) × (W × W × W)

@[expose] def grid384 (d : Nat) (coins : List W) : List Tape384 :=
  (draws₂ (coinDraws coins d)).flatMap fun t => (draws₃ coins).map (t, ·)

theorem grid384_pos (d : Nat) (coins : List W) (pos : 0 < coins.length) :
    0 < (grid384 d coins).length := by
  simp only [grid384, List.length_flatMap, List.length_map, List.map_const',
    List.sum_replicate_nat, draws₂_card, draws₃_card, coinDraws_card]
  exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos pos) (Nat.pow_pos pos))
    (Nat.mul_pos pos (Nat.mul_pos pos pos))

@[expose] def onTape (a : CircuitStrategy384) (event : CircuitEvent384) (t : Tape384) : Bool :=
  event t.1.1 (play (a.send t.1.1) t.1.2) t.2.1 t.2.2.1 t.2.2.2

theorem grid384_mass (s : CircuitDynamicStatement) (a : CircuitStrategy384)
    (coins : List W) (pos : 0 < coins.length) (event : CircuitEvent384) :
    empirical (grid384 s.circuit.depth coins) (grid384_pos _ _ pos) (onTape a event) =
      interactiveMass s a coins pos event := by
  unfold empirical interactiveMass stageMass
  congr 1
  · simp only [countPairs, grid384, List.filter_flatMap, List.filter_map,
      List.length_flatMap, List.length_map, onTape, Function.comp_def]
  · simp only [grid384, List.length_flatMap, List.length_map, List.map_const', List.sum_replicate_nat]

@[expose] def circuitTape (s : CircuitDynamicStatement) (p : CircuitProof384) : Tape384 :=
  ((separationTape s p.root, (proofLog s p).map Prod.snd),
   (lineCoin s p, batchCoin s p, maskCoin s p))

private theorem draws_mem {X : Type} (x y : X) (xs : List X) (hx : x ∈ xs) (hy : y ∈ xs) :
    (x,y) ∈ draws₂ xs :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

private theorem draws₃_mem {X : Type} (x y z : X) (xs : List X)
    (hx : x ∈ xs) (hy : y ∈ xs) (hz : z ∈ xs) :
    (x, y, z) ∈ draws₃ xs :=
  List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨(y, z), draws_mem y z xs hy hz, rfl⟩⟩

private theorem full_tapes (d : Nat) (xs : List W) (len : xs.length = d) :
    xs ∈ coinDraws fieldCoins d := by
  subst d
  induction xs with
  | nil => exact .head _
  | cons x xs ih =>
    rw [List.length_cons, coinDraws, List.ofFn, Fin.foldr_succ, List.foldr_cons]
    exact List.mem_flatMap.mpr ⟨x,mem_fieldCoins _,List.mem_map.mpr ⟨xs,ih,rfl⟩⟩

theorem tape_in_grid (s : CircuitDynamicStatement) (p : CircuitProof384)
    (len : p.messages.length = s.circuit.depth) :
    circuitTape s p ∈ grid384 s.circuit.depth fieldCoins := by
  have ts : (separationTape s p.root).length = s.circuit.depth := by
    rw [separationTape,List.length_map,List.length_range]
  have cs : ((proofLog s p).map Prod.snd).length = s.circuit.depth := by
    rw [List.length_map,proofLog,← List.length_map (f := Prod.fst),replay_messages,len]
  exact List.mem_flatMap.mpr ⟨_,draws_mem _ _ _ (full_tapes _ _ ts) (full_tapes _ _ cs),
    List.mem_map.mpr ⟨_,draws₃_mem _ _ _ _ (mem_fieldCoins _) (mem_fieldCoins _) (mem_fieldCoins _),rfl⟩⟩

/-- Check message provenance without reference to the success bit or to
the extractor. A purported strategy cannot select a new prefix retrospectively. -/
@[expose] def aligned384 (s : CircuitDynamicStatement) (root : Digest384)
    (a : CircuitStrategy384) (p : CircuitProof384) : Bool :=
  let ts := separationTape s p.root
  let tr := proofLog s p
  let e := lineCoin s p
  let β := batchCoin s p
  decide (p.root = root ∧ play (a.send ts) (tr.map Prod.snd) = tr ∧
    a.opening ts tr = p.opening ∧ responseAt a ts tr e = p.response ∧
    a.maskEval ts tr e β = p.maskEval ∧
    a.stages ts tr e β (maskCoin s p) = p.stages)

theorem aligned_replay (s : CircuitDynamicStatement) (p : CircuitProof384) :
    aligned384 s p.root (replayStrategy p) p = true :=
  decide_eq_true ⟨rfl,replayStrategy_play s p,rfl,rfl,rfl,rfl⟩

/-- This tests exactly the actual receiver and extraction against the root
parsed from the proof. The prefix log is fixed before the first draw. -/
@[expose] def wireFailure (s : CircuitDynamicStatement) (log : PreChallenge384)
    (raw : ByteArray) : Bool :=
  match decodeCircuit384 s raw with
  | none => false
  | some p => verifyCircuitBytes384 s raw &&
      !(Option.getD ((extractCircuitWitness384 s p.root log).map (ValidCircuitWitness s)) false)

@[expose] def project384 (s : CircuitDynamicStatement) (raw : ByteArray) :=
  (decodeCircuit384 s raw).map (circuitTape s)

@[expose] def replayMiss (s : CircuitDynamicStatement) (root : Digest384)
    (a : CircuitStrategy384) (raw : ByteArray) : Bool :=
  match decodeCircuit384 s raw with
  | none => false
  | some p => !(aligned384 s root a p)

theorem replay_failure_at (s : CircuitDynamicStatement) (root : Digest384) (log : PreChallenge384)
    (a : CircuitStrategy384) (raw : ByteArray) (p : CircuitProof384)
    (hd : decodeCircuit384 s raw = some p) (ha : aligned384 s root a p = true) :
    wireFailure s log raw = onTape a (knowledgeFailure384 s root log a) (circuitTape s p) := by
  obtain ⟨rfl,htr,ho,hz,hm,hh⟩ := of_decide_eq_true ha
  rw [wireFailure,hd]
  dsimp only
  rw [wire_replay_failure s raw p log hd]
  simp only [onTape,circuitTape,htr,knowledgeFailure384,interactivePass384,whirPass384,
    stageSeed, claimAt, ho, hz, hm, hh]
  rfl

/-- The precise chronological tape of every failed extraction belongs to
the charged interactive set, or there is a public replay discrepancy. -/
theorem replay_cover (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) (raw : ByteArray)
    (fail : wireFailure s log raw = true) :
    replayMiss s root a raw = true ∨ ∃ y ∈ grid384 s.circuit.depth fieldCoins,
      project384 s raw = some y ∧ onTape a (knowledgeFailure384 s root log a) y = true := by
  cases hd : decodeCircuit384 s raw with
  | none => simp only [wireFailure,hd] at fail; contradiction
  | some p =>
    cases ha : aligned384 s root a p with
    | false => exact .inl (by rw [replayMiss,hd]; exact congrArg Bool.not ha)
    | true =>
      have hit := (replay_failure_at s root log a raw p hd ha).symm.trans fail
      rw [wireFailure,hd] at fail
      have ok := (Bool.and_eq_true_iff.mp fail).1
      rw [verifyCircuitBytes384,hd] at ok
      have len := (verifyCircuitDynamic384_opening s p ok).2.1
      exact .inr ⟨_,tape_in_grid s p len,by rw [project384,hd,Option.map_some],hit⟩

end Aurora.Exec.Circuit384

end
