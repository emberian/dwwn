module

public import Aurora.Exec.CircuitKnowledge
public import Aurora.Exec.CircuitWire
public import Aurora.Exec.ScalableWhirBench

set_option autoImplicit false
public section

namespace Aurora.Exec.Circuit384
open Aurora.Prelude (Digest384)
open Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W Tab mle remain)
open Aurora.Exec.Scaled384

/-- Pointwise identity for any prefix log, including one with erasures.
A distributional comparison with fresh coins is a separate obligation. -/
theorem wire_replay_failure (s : CircuitDynamicStatement) (raw : ByteArray)
    (p : CircuitProof384) (log : PreChallenge384)
    (parsed : decodeCircuit384 s raw = some p) :
    (verifyCircuitBytes384 s raw && !(Option.getD
      ((extractCircuitWitness384 s p.root log).map (ValidCircuitWitness s)) false)) =
    knowledgeFailure384 s p.root log (replayStrategy p) (separationTape s p.root)
      (proofLog s p) (lineCoin s p) (batchCoin s p) := by
  rw [verifyCircuitBytes384, parsed]
  exact congrArg (fun b => b && !(Option.getD
    ((extractCircuitWitness384 s p.root log).map (ValidCircuitWitness s)) false))
    (verifyCircuitDynamic384_eq_interactive s p)

/-- Either the prefix has no decodable table, or we can exhibit the failed
linear relation on the same table as the extracted candidate. Both alternatives
concern the queried root and the exact evaluation recovered from these bytes. -/
@[expose] def FailedTable384 (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (l : Lin) : Prop :=
  extractTable384 s.depth root log = none ∨
  ∃ t, extractTable384 s.depth root log = some t ∧
    extractCircuitWitness384 s root log = some (witnessOfTable s t) ∧
    2 * (Decode.erased s.depth root log t).length + 2^remain s.depth ≤ 2^Decode.height s.depth ∧
    l.eval (Decode.tab t) ≠ gf192Zero

theorem pcs_decoded_failure (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) (ts : List W)
    (tr : Aurora.Proof.ProvableCircuit.RoundLog W) (e β : W)
    (bad : pcsFailure384 s root log a ts tr e β = true) :
    FailedTable384 s root log (claimAt s a ts tr e β) := by
  unfold FailedTable384
  cases hd : extractTable384 s.depth root log with
  | none => exact Or.inl rfl
  | some t =>
    have wrong := (Bool.and_eq_true_iff.mp bad).2
    rw [hd, Option.map_some, Option.getD_some, Bool.not_eq_true'] at wrong
    refine Or.inr ⟨t, rfl, ?_, (extractTable384_agreement _ _ _ _ hd).2, of_decide_eq_false wrong⟩
    rw [extractCircuitWitness384, hd]
    rfl

/-- Inspect the actual first-stage query after decoding a charged wire proof.
The candidate is fixed by the child root before revealing any row. The
agreement alternative is explicit because the sampler theorem by itself
cannot establish proximity or low degree of an arbitrary committed word. -/
theorem wire_pcs_charge (s : CircuitDynamicStatement) (raw : ByteArray) (p : CircuitProof384)
    (log : PreChallenge384) (candidate : Digest384 → Tab)
    (parsed : decodeCircuit384 s raw = some p)
    (accepted : verifyCircuitBytes384 s raw = true)
    (bad : pcsFailure384 s p.root log (replayStrategy p) (separationTape s p.root)
      (proofLog s p) (lineCoin s p) (batchCoin s p) = true) :
    let ts := separationTape s p.root
    let tr := proofLog s p
    let e := lineCoin s p
    let β := batchCoin s p
    let l := claimAt s (replayStrategy p) ts tr e β
    let seed := stageSeed s p.root (replayStrategy p) ts tr e
    let n := remain s.depth
    let rows := log.rowAt p.root (Decode.height s.depth)
    s.admitted = true ∧ p.messages.length = s.circuit.depth ∧
    StageTrace 4 s.depth 2 seed l.terms l.offset [gf192One] p.root p.stages ∧
    FailedTable384 s p.root log l ∧
    ∃ u rest, p.stages = u::rest ∧
      let seed' := u.messages.foldl scNext seed
      let rs := (u.messages.scanl scNext seed).tail.map CircuitFS.sample
      let qs := indices n 2 4 seed' u.root u.ood
      let g := nextTable n u.ood (candidate u.root)
      let agree := foldAgreement n 2 [gf192One] rs rows g
      let tapes := fourTapes (queryBlock n 2)
      let exceptional := tapes.filter (fourHits agree)
      (5 * 2^(n+2) < ((List.range (2^(n+2))).filter agree).length * 8) ∨
      exceptional.length * 4096 ≤ 625 * tapes.length ∧
        ((∃ i r, (i,r) ∈ qs.zip u.opening.rows ∧ rows i ≠ some r) ∨
         (n ≠ 0 ∧ ∃ z ∈ shifted n 2 4 seed' [gf192One] rs u, z.2 ≠ mle z.1 g) ∨
         ∃ t ∈ exceptional, u.opening.path.indices = (positions t).toArray ∧
           checkSteiner384 (n+2) (positions t).toArray p.root
             (u.opening.rows.map rowHash).toArray u.opening.path = true) := by
  intro ts tr e β l seed n rows
  rw [verifyCircuitBytes384, parsed] at accepted
  obtain ⟨adm,len⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1
  have h : verifySteps s.depth s.depth 2 4 seed l.terms l.offset [gf192One] p.root p.stages = true :=
    (Bool.and_eq_true_iff.mp bad).1
  have trace := verifySteps_trace _ _ _ _ _ _ _ _ _ _ h
  refine ⟨adm,of_decide_eq_true len,trace,pcs_decoded_failure _ _ _ _ _ _ _ _ bad,?_⟩
  cases stages : p.stages with
  | nil => rw [stages, StageTrace] at trace; contradiction
  | cons u rest =>
    refine ⟨u,rest,rfl,?_⟩
    dsimp only
    apply Decidable.or_iff_not_imp_left.mpr
    intro small
    exact pcsFailure384_charge _ _ _ _ _ _ _ _ u rest (candidate u.root) stages bad
      (Nat.le_of_not_lt small)

/-! ## Locating a failure across the complete recursion -/

/-- At rate at least two, four queries fit even in the final domain. Hence
the fixed circuit schedule agrees at every recursive call with the schedule
used by the variable-size opening theorem. -/
private theorem scheduled_four (fuel m rate : Nat) (seed : Digest384)
    (ws : Scaled.Weights) (v : W) (cs : List W) (root : Digest384)
    (stages : List Stage) (lo : 2 ≤ rate) :
    verifySteps fuel m rate 4 seed ws v cs root stages =
      verifyScheduled stageCount fuel m rate 4 seed ws v cs root stages := by
  unfold verifySteps
  induction fuel generalizing m rate seed ws v cs root stages with
  | zero => rfl
  | succ fuel ih =>
    cases stages with
    | nil => rfl
    | cons a rest =>
      have count : stageCount (remain m) rate 4 = 4 :=
        Nat.min_eq_left (Nat.pow_le_pow_right (by decide : 0 < 2)
          (Nat.le_trans lo (Nat.le_add_left _ _)))
      simp only [verifyScheduled, count]
      split
      · rfl
      · have next := ih (remain m) (Scaled.grow rate) (lo := Nat.le_trans lo (Nat.le_add_right _ _))
        simp only [next]

/-- Every stage uses the wire root and authenticated frontier of that stage.
After a successful prefix decode a false linear claim must cause an actual
sumcheck/transition hit or a collision between explicit oracle calls.
The recursive decoder is fixed as a function of dimension and child root. -/
@[expose] def RecursiveCharge (s : CircuitDynamicStatement) (p : CircuitProof384)
    (log : PreChallenge384) (decoder : Decoder) : Prop :=
  let a := replayStrategy p
  let ts := separationTape s p.root
  let tr := proofLog s p
  let e := lineCoin s p
  let l := claimAt s a ts tr e (batchCoin s p)
  let seed := stageSeed s p.root a ts tr e
  let hit := fun collision t => StageEvent collision decoder 4 s.depth 2 seed l.terms l.offset
    [gf192One] [Decode.tab t] p.root p.stages
  s.admitted = true ∧ p.messages.length = s.circuit.depth ∧
    StageTrace 4 s.depth 2 seed l.terms l.offset [gf192One] p.root p.stages ∧
    (extractTable384 s.depth p.root log = none ∨
      ∃ t, extractTable384 s.depth p.root log = some t ∧
        extractCircuitWitness384 s p.root log = some (witnessOfTable s t) ∧
        2 * (Decode.erased s.depth p.root log t).length + 2^remain s.depth ≤ 2^Decode.height s.depth ∧
        l.eval (Decode.tab t) ≠ gf192Zero ∧ (hit false t ∨ hit true t))

theorem wire_pcs_event (s : CircuitDynamicStatement) (raw : ByteArray) (p : CircuitProof384)
    (log : PreChallenge384) (decoder : Decoder)
    (parsed : decodeCircuit384 s raw = some p)
    (accepted : verifyCircuitBytes384 s raw = true)
    (bad : pcsFailure384 s p.root log (replayStrategy p) (separationTape s p.root)
      (proofLog s p) (lineCoin s p) (batchCoin s p) = true) :
    RecursiveCharge s p log decoder := by
  unfold RecursiveCharge
  intro a ts tr e l seed hit
  have checked : verifySteps s.depth s.depth 2 4 seed l.terms l.offset [gf192One] p.root p.stages = true :=
    (Bool.and_eq_true_iff.mp bad).1
  obtain ⟨adm,len,trace,failed,_⟩ := wire_pcs_charge s raw p log (decoder (remain s.depth))
    parsed accepted bad
  refine ⟨adm,len,trace,?_⟩
  rcases failed with miss | ⟨t,ht,hw,close,ne⟩
  · exact .inl miss
  · refine .inr ⟨t,ht,hw,close,ne,?_⟩
    rw [scheduled_four _ _ _ _ _ _ _ _ _ (Nat.le_refl _)] at checked
    apply steps_sound s.depth s.depth 2 4 seed l.terms l.offset [gf192One] [Decode.tab t]
      p.root p.stages decoder rfl checked
    rw [Scaled.weighted_one]
    intro eq
    apply ne
    change gf192AddExec l.offset (Scaled.total l.terms (Decode.tab t)) = gf192Zero
    rw [eq]
    exact gf192RingModel.add_left_neg _

open Aurora.Proof.ProvableCircuit

/-- The first phase can hide a false assignment only at a separation root,
at a cubic round that restores the correct masked sum, or when the batch
vanishes on the decoded table despite an incorrect opening. -/
@[expose] def AlgebraicCharge (s : CircuitDynamicStatement) (p : CircuitProof384)
    (log : PreChallenge384) : Prop :=
  let ts := separationTape s p.root
  let tr := proofLog s p
  let l := claimAt s (replayStrategy p) ts tr (lineCoin s p) (batchCoin s p)
  ∃ t, extractTable384 s.depth p.root log = some t ∧
    let w := (witnessOfTable s t).privWires
    let bank := pads s.numWires s.circuit.depth (Decode.tab t)
    let f := columns gf192RingModel s.circuit s.pubInputs w (tauPoint gf192RingModel ts)
    s.circuit.evalClear gf192RingModel s.pubInputs w = false ∧
    l.eval (Decode.tab t) = gf192Zero ∧
    (p.opening ≠ Decoded.opening s t ts tr ∨
      total gf192RingModel f = gf192Zero ∨
      ∃ pref msg x suffix, tr = pref ++ (msg,x) :: suffix ∧ pref.length < s.circuit.depth ∧
        replay gf192RingModel gf192Zero pref ≠ maskedSum gf192RingModel f bank pref ∧
        replay gf192RingModel gf192Zero (pref ++ [(msg,x)]) =
          maskedSum gf192RingModel f bank (pref ++ [(msg,x)]))

private theorem algebraic_hit (s : CircuitDynamicStatement) (p : CircuitProof384)
    (log : PreChallenge384)
    (fail : knowledgeFailure384 s p.root log (replayStrategy p) (separationTape s p.root)
      (proofLog s p) (lineCoin s p) (batchCoin s p) = true)
    (clean : pcsFailure384 s p.root log (replayStrategy p) (separationTape s p.root)
      (proofLog s p) (lineCoin s p) (batchCoin s p) = false) :
    AlgebraicCharge s p log := by
  obtain ⟨pass,invalid⟩ := Bool.and_eq_true_iff.mp fail
  obtain ⟨statement,verified⟩ := Bool.and_eq_true_iff.mp pass
  have adm := (Bool.and_eq_true_iff.mp statement).1
  obtain ⟨head,terminal⟩ := Bool.and_eq_true_iff.mp verified
  obtain ⟨round,whir⟩ := Bool.and_eq_true_iff.mp head
  let ts := separationTape s p.root
  let tr := proofLog s p
  change whirPass384 s p.root (replayStrategy p) ts tr (lineCoin s p) (batchCoin s p) = true at whir
  rw [pcsFailure384, whir, Bool.true_and, Bool.not_eq_false'] at clean
  cases decoded : extractTable384 s.depth p.root log with
  | none => rw [decoded] at clean; contradiction
  | some t =>
    rw [decoded, Option.map_some, Option.getD_some] at clean
    have hs := witnessOfTable_size s t (extractTable384_size _ _ _ _ decoded)
    simp only [extractCircuitWitness384,decoded,Option.map_some,Option.getD_some,
      ValidCircuitWitness,adm,hs,decide_true,Bool.true_and,Bool.not_eq_true'] at invalid
    refine ⟨t,decoded,invalid,of_decide_eq_true clean,?_⟩
    cases same : decide (p.opening = Decoded.opening s t ts tr) with
    | false => exact .inl (of_decide_eq_false same)
    | true =>
      let w := (witnessOfTable s t).privWires
      let τ := tauPoint gf192RingModel (m := s.circuit.depth) ts
      let bank := pads s.numWires s.circuit.depth (Decode.tab t)
      let auth := matchOpening s.circuit s.pubInputs τ (tr.map Prod.snd) (Decoded.opening s t ts tr)
      right
      apply acceptance_collision gf192RingModel s.circuit s.pubInputs w τ bank auth
        (matchOpening_bound gf192RingModel s.circuit s.pubInputs w τ (tr.map Prod.snd) bank τ)
        (tr.map Prod.snd) ⟨tr,p.opening⟩
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨round,decide_eq_true ⟨rfl,rfl,rfl,rfl,of_decide_eq_true same⟩⟩,terminal⟩

/-- Inspect an accepted byte stream at its actual challenge tape. This
locates an explicit charge, without a probability or uniformity premise. -/
theorem verifyCircuitBytes384_cover (s : CircuitDynamicStatement) (raw : ByteArray)
    (log : PreChallenge384) (decoder : Decoder)
    (ok : verifyCircuitBytes384 s raw = true) :
    ∃ p, decodeCircuit384 s raw = some p ∧
      ((∃ w, extractCircuitWitness384 s p.root log = some w ∧ ValidCircuitWitness s w = true) ∨
       AlgebraicCharge s p log ∨ RecursiveCharge s p log decoder) := by
  obtain ⟨p,parsed,_⟩ := (verifyCircuitBytes384_iff s raw).mp ok
  refine ⟨p,parsed,?_⟩
  cases valid : Option.getD ((extractCircuitWitness384 s p.root log).map (ValidCircuitWitness s)) false with
  | true =>
    left
    cases hw : extractCircuitWitness384 s p.root log with
    | none => rw [hw] at valid; contradiction
    | some w => rw [hw] at valid; exact ⟨w,rfl,valid⟩
  | false =>
    have fail := wire_replay_failure s raw p log parsed
    rw [ok,valid,Bool.not_false,Bool.true_and] at fail
    right
    cases bad : pcsFailure384 s p.root log (replayStrategy p) (separationTape s p.root)
        (proofLog s p) (lineCoin s p) (batchCoin s p) with
    | false => exact .inl (algebraic_hit s p log fail.symm bad)
    | true => exact .inr (wire_pcs_event s raw p log decoder parsed ok bad)

end Aurora.Exec.Circuit384
end
