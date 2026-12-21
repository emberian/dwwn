module

public import Aurora.Exec.CircuitExperiment
public import Aurora.Exec.CircuitExtraction
public import Aurora.Exec.CircuitRbr
public import Aurora.Exec.CircuitField
public import Aurora.Exec.WhirSampling384

set_option autoImplicit false
set_option backward.match.sparseCases false

public section

namespace Aurora.Exec.Circuit384

open Aurora.Prelude (Digest384)
open Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W Tab)
open Aurora.Proof.ProvableCircuit Aurora.Proof.PresSquares
open Aurora.Proof.Soundcalc (ExactRat)
open Aurora.Proof.JaggedRound (Cancel nodup_iff)

/-! # From prefix extraction to accepted linear claims

First charge the event that the verifier accepts despite the prefix decoder
failing or the checked WHIR functional being false on the recovered table.
Off this event, a wrong masked opening costs at most seven line or batching
challenges. With the correct opening the knowledge ghost charges at most
four separation or cubic challenges for each circuit variable. The prefix
is fixed before all of these draws. Its recovered wire vector is the one
evaluated by the circuit, and its remaining entries supply the masks.
-/

@[expose] def knowledgeFailure384 (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) : CircuitEvent384 := fun ts tr e β =>
  interactivePass384 s root a ts tr e β &&
    !(Option.getD ((extractCircuitWitness384 s root log).map (ValidCircuitWitness s)) false)

/-- A terminal WHIR failure includes an erasure when the pre-challenge log
does not yield a table. A successful decoding is tested at the very same
linear claim and table against which the interactive checker is evaluated. -/
@[expose] def pcsFailure384 (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) : CircuitEvent384 := fun ts tr e β =>
  whirPass384 s root a ts tr e β &&
    !(Option.getD ((extractTable384 s.depth root log).map
      (fun t => decide ((claimAt s a ts tr e β).eval (Decode.tab t) = gf192Zero))) false)

/-- Lifting two successive conditional counts with an additional loss event.
No independence of that event from either draw is required. -/
private theorem charge_product {X Y : Type} (xs : List X) (ys : List Y)
    (px : 0 < xs.length) (py : 0 < ys.length) (k : Nat) (pos : 0 < k)
    (a b : Nat) (bad : X → Bool) (failure loss : X → Y → Bool)
    (early : (xs.filter bad).length * k ≤ a * xs.length)
    (later : ∀ x ∈ xs, bad x = false →
      (ys.filter fun y => failure x y && !loss x y).length * k ≤ b * ys.length) :
    (stageMass xs ys px py failure).le
      ((ExactRat.mkPos (a + b) k pos).add (stageMass xs ys px py loss)) := by
  have clean := conditional_count_rows xs ys bad _ k a b early later
  have split := CircuitRbr.pair_split xs ys failure loss
  simp only [stageMass, ExactRat.le, ExactRat.mkPos, ExactRat.add]
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  refine Nat.le_trans (Nat.mul_le_mul_right k split) ?_
  rw [Nat.add_mul]
  exact Nat.add_le_add_right clean _

private theorem remove_empty (a b c : ExactRat) (h : a.le (b.add c)) (empty : c.num = 0) :
    a.le b := by
  simp only [ExactRat.le, ExactRat.add, empty, Nat.zero_mul, Nat.add_zero] at h
  rw [← Nat.mul_assoc, Nat.mul_right_comm b.num] at h
  exact Nat.le_of_mul_le_mul_right h c.denPos

private theorem filter_empty {X : Type} {xs : List X} {test : X → Bool}
    (no : ∀ x ∈ xs, test x ≠ true) : xs.filter test = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons_of_neg (no x (.head _)), ih (fun y h => no y (.tail _ h))]

namespace Decoded

/-- Oracle response for the mathematically fixed decoded table. Only used
in the proof, never sent to the verifier. -/
@[expose] def opening (s : CircuitDynamicStatement) (t : Array W)
    (ts : List W) (tr : RoundLog W) :=
  oracleOpening gf192RingModel
    (columns gf192RingModel s.circuit s.pubInputs (witnessOfTable s t).privWires
      (tauPoint gf192RingModel ts))
    (pads s.numWires s.circuit.depth (Decode.tab t)) (tr.map Prod.snd)

private def reference (s : CircuitDynamicStatement) (t : Array W)
    (ts : List W) (tr : RoundLog W) : Authenticate W :=
  fun _ _ _ _ o => decide (o = opening s t ts tr)

/-- This intermediate verifier uses exactly one oracle response. A loss of
agreement with this response is charged separately by the terminal checks. -/
private def early (s : CircuitDynamicStatement) (t : Array W)
    (a : CircuitStrategy384) (ts : List W) (tr : RoundLog W) :=
  circuitPlayPass gf192RingModel s.circuit s.pubInputs (reference s t) a.opening ts tr &&
    !s.circuit.evalClear gf192RingModel s.pubInputs (witnessOfTable s t).privWires

private theorem early_count (dom : Cancel gf192RingModel) (s : CircuitDynamicStatement)
    (t : Array W) (a : CircuitStrategy384) (coins : List W) (nd : ListNodup coins)
    (pos : 0 < coins.length) :
    let tapes := draws₂ (coinDraws coins s.circuit.depth)
    (tapes.filter fun x => early s t a x.1 (play (a.send x.1) x.2)).length * coins.length ≤
      (s.circuit.depth + 3*s.circuit.depth) * tapes.length := by
  let wires := (witnessOfTable s t).privWires
  let bank := pads s.numWires s.circuit.depth (Decode.tab t)
  let pass := circuitPlayPass gf192RingModel s.circuit s.pubInputs (reference s t) a.opening
  let mismatch := fun ts tr => pass ts tr && decide (a.opening ts tr ≠ opening s t ts tr)
  have noLoss : (circuitMass coins pos s.circuit.depth a.send mismatch).num = 0 := by
    let draws := coinDraws coins s.circuit.depth
    change (draws.flatMap fun ts => draws.filter fun cs =>
      mismatch ts (play (a.send ts) cs)).length = 0
    apply List.length_eq_zero_iff.mpr
    apply List.flatMap_eq_nil_iff.mpr
    intro ts _
    apply filter_empty
    intro cs _ conflict
    obtain ⟨ok,bad⟩ := Bool.and_eq_true_iff.mp conflict
    have auth := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    exact of_decide_eq_true bad (of_decide_eq_true auth)
  have bound := remove_empty _ _ _
    (circuit_rbr_knowledge gf192RingModel dom s.circuit s.pubInputs wires bank
      (reference s t) a.send a.opening coins nd pos) noLoss
  dsimp only
  rw [draws₂_card, draws₂_count _ (fun ts cs => early s t a ts (play (a.send ts) cs))]
  exact bound

/-- Match every linear-form address to the original commitment layout,
including the complete cubic pad bank. -/
private theorem opening_eq (s : CircuitDynamicStatement) (t : Array W)
    (size : t.size = 2^s.depth) (ts : List W) (tr : RoundLog W)
    (len : tr.length = s.circuit.depth) :
    let τ := tauPoint gf192RingModel (m := s.circuit.depth) ts
    let x := atPoint gf192RingModel (m := s.circuit.depth) tr
    let v := linearColumns s.depth s.numWires s.circuit s.pubInputs x
    opening s t ts tr = expectedSeal s.base v.1 v.2.1 v.2.2
      (linearPadClaim s.depth s.numWires (tr.map Prod.snd))
      (eqAt gf192RingModel τ x) (Decode.tab t) := by
  intro τ x v
  let wit := (witnessOfTable s t).privWires
  let f := Decode.tab t
  have n : wit.size = s.numWires := witnessOfTable_size s t size
  have fits : wit.size ≤ 2^s.depth := by
    rw [n]
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) s.capacity
  have vals : evalWords v f = atColumns gf192RingModel
      (columns gf192RingModel s.circuit s.pubInputs wit τ) x := by
    have h := eval_linearColumns s.depth s.circuit s.pubInputs wit τ x f fits
      (fun i hi => (witnessOfTable_wire s t i (n ▸ hi)).symm)
    rw [n] at h
    exact h
  have length : (tr.map Prod.snd).length = s.circuit.depth := (List.length_map _).trans len
  change _ = sealOpening gf192RingModel (eqAt gf192RingModel τ x)
    ((linearPadClaim s.depth s.numWires (tr.map Prod.snd)).eval f) (evalWords v f)
    (f s.base,f (s.base+1),f (s.base+2))
  rw [vals, linearPadClaim_eval _ _ _ _ _ length s.capacity, ← eqAt_exact]
  rfl

/-- Off a linear-claim failure and the early event the checked response
must be a false masked opening accepted by the six-way batching test. -/
private theorem late_cover (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) (t : Array W)
    (decoded : extractTable384 s.depth root log = some t) (ts : List W) (tr : RoundLog W)
    (clean : early s t a ts tr = false) (e β : W)
    (fail : knowledgeFailure384 s root log a ts tr e β = true)
    (good : pcsFailure384 s root log a ts tr e β = false) :
    tr.length = s.circuit.depth ∧ a.opening ts tr ≠ opening s t ts tr ∧
      (claimAt s a ts tr e β).eval (Decode.tab t) = gf192Zero := by
  obtain ⟨pass,invalid⟩ := Bool.and_eq_true_iff.mp fail
  obtain ⟨statement,verified⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨adm,len⟩ := Bool.and_eq_true_iff.mp statement
  obtain ⟨head,terminal⟩ := Bool.and_eq_true_iff.mp verified
  obtain ⟨round,whir⟩ := Bool.and_eq_true_iff.mp head
  have hs := witnessOfTable_size s t (extractTable384_size _ _ _ _ decoded)
  simp only [extractCircuitWitness384, decoded, Option.map_some, Option.getD_some,
    ValidCircuitWitness, adm, hs, decide_true, Bool.true_and] at invalid
  change whirPass384 s root a ts tr e β = true at whir
  simp only [pcsFailure384, whir, Bool.true_and, decoded, Option.map_some, Option.getD_some,
    Bool.not_eq_false', decide_eq_true_eq] at good
  refine ⟨of_decide_eq_true len,?_,good⟩
  intro same
  apply Bool.false_ne_true (clean.symm.trans ?_)
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨round,decide_eq_true same⟩,terminal⟩,invalid⟩

private theorem late_count (dom : Cancel gf192RingModel) (s : CircuitDynamicStatement)
    (root : Digest384) (log : PreChallenge384) (a : CircuitStrategy384) (t : Array W)
    (decoded : extractTable384 s.depth root log = some t) (ts : List W) (tr : RoundLog W)
    (clean : early s t a ts tr = false) (coins : List W) (nd : ListNodup coins) :
    ((draws₂ coins).filter fun pair => knowledgeFailure384 s root log a ts tr pair.1 pair.2 &&
      !pcsFailure384 s root log a ts tr pair.1 pair.2).length * coins.length ≤
        7 * (draws₂ coins).length := by
  let τ := tauPoint gf192RingModel (m := s.circuit.depth) ts
  let x := atPoint gf192RingModel (m := s.circuit.depth) tr
  let l := linearColumns s.depth s.numWires s.circuit s.pubInputs x
  let weight := eqAt gf192RingModel τ x
  let k := a.k ts tr
  let m := linearPadClaim s.depth s.numWires (tr.map Prod.snd)
  let wrong := fun e β => decide (a.opening ts tr ≠
      expectedSeal s.base l.1 l.2.1 l.2.2 m weight (Decode.tab t)) &&
      decide ((claimAt s a ts tr e β).eval (Decode.tab t) = gf192Zero)
  have count : ((draws₂ coins).filter fun pair => wrong pair.1 pair.2).length * coins.length ≤
      7 * (draws₂ coins).length := by
    rw [draws₂_count _ wrong, draws₂_card]
    exact sigma_false_le dom s.depth s.base l.1 l.2.1 l.2.2 m weight (a.opening ts tr)
      k.1 k.2 (a.answer ts tr) (Decode.tab t) s.capacity coins ((nodup_iff _).mp nd)
  apply Nat.le_trans _ count
  apply Nat.mul_le_mul_right
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro pair _ h
  obtain ⟨bad,good⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨len,ne,eq⟩ := late_cover s root log a t decoded ts tr clean _ _
    bad ((Bool.not_eq_true' _).mp good)
  rw [opening_eq s t (extractTable384_size _ _ _ _ decoded) ts tr len] at ne
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ne,decide_eq_true eq⟩

end Decoded

/-- A completely missing commitment can only contribute at a terminal
WHIR acceptance. No algebraic indication of validity is inferred from
the absence of a table. -/
private theorem missing_cover (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384)
    (miss : extractTable384 s.depth root log = none)
    (ts : List W) (tr : RoundLog W) (e β : W)
    (fail : knowledgeFailure384 s root log a ts tr e β = true) :
    pcsFailure384 s root log a ts tr e β = true := by
  have checked := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fail).1).2
  have whir := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  rw [pcsFailure384, miss]
  exact Bool.and_eq_true_iff.mpr ⟨whir,rfl⟩

/-- Interactive knowledge for the committed assignment. This includes
satisfiable circuits where the decoded candidate assignment is invalid.
An arbitrary adaptive sender chooses the responses under the dependencies
of CircuitStrategy384. There is no hypothesis of successful decoding or
that the WHIR authenticator is already sound. -/
theorem interactive_knowledge384_of_cancel (dom : Cancel gf192RingModel)
    (s : CircuitDynamicStatement) (root : Digest384) (log : PreChallenge384)
    (a : CircuitStrategy384) (coins : List W) (nd : ListNodup coins) (pos : 0 < coins.length) :
    (interactiveMass s a coins pos (knowledgeFailure384 s root log a)).le
      ((algebraError384 s coins pos).add
        (interactiveMass s a coins pos (pcsFailure384 s root log a))) := by
  unfold interactiveMass algebraError384
  cases decoded : extractTable384 s.depth root log with
  | some t =>
    refine charge_product (draws₂ (coinDraws coins s.circuit.depth)) (draws₂ coins)
      _ _ coins.length pos (s.circuit.depth + 3*s.circuit.depth) 7
      (fun tapes => Decoded.early s t a tapes.1 (play (a.send tapes.1) tapes.2)) _ _
      (Decoded.early_count dom s t a coins nd pos) ?_
    intro tapes _ clean
    exact Decoded.late_count dom s root log a t decoded _ _ clean coins nd
  | none =>
    refine charge_product (draws₂ (coinDraws coins s.circuit.depth)) (draws₂ coins)
      _ _ coins.length pos (s.circuit.depth + 3*s.circuit.depth) 7 (fun _ => false) _ _ ?_ ?_
    · rw [filter_empty (fun _ _ => Bool.false_ne_true), List.length_nil, Nat.zero_mul]
      exact Nat.zero_le _
    · intro tapes _ _
      apply Nat.le_trans _ (Nat.zero_le _)
      rw [Nat.le_zero, Nat.mul_eq_zero]
      left
      apply List.length_eq_zero_iff.mpr
      apply filter_empty
      intro pair _ h
      obtain ⟨bad,good⟩ := Bool.and_eq_true_iff.mp h
      have lost := missing_cover s root log a decoded _ _ _ _ bad
      exact Bool.false_ne_true (((Bool.not_eq_true' _).mp good).symm.trans lost)

/-- The finite-field cancellation premise is discharged for the exact
executable GF(2^192) multiplication. -/
theorem interactive_knowledge384 (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) (coins : List W)
    (nd : ListNodup coins) (pos : 0 < coins.length) :
    (interactiveMass s a coins pos (knowledgeFailure384 s root log a)).le
      ((algebraError384 s coins pos).add
        (interactiveMass s a coins pos (pcsFailure384 s root log a))) :=
  interactive_knowledge384_of_cancel gf192_cancel s root log a coins nd pos

open Aurora.Exec.Scaled (mle remain)
open Aurora.Exec.Scaled384

/-- In a charged PCS execution the authentic query set is fixed by the
announced root, the folded commitment and the OOD answer. The old word
is recovered from the same pre-challenge log as the circuit witness.
For each fixed new candidate of at most 5/8 agreement, a successful stage
either contains a discrepancy or lies in the stated exceptional set, whose
density is at most `(5/8)^(2^k)` at the statement's budget of `2^k` rows. -/
theorem pcsFailure384_charge (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) (ts : List W) (tr : RoundLog W)
    (e β : W) (u : Stage) (rest : List Stage) (candidate : Tab)
    (stages : a.stages ts tr e β = u::rest)
    (bad : pcsFailure384 s root log a ts tr e β = true) :
    let n := remain s.depth
    let k := s.logQueries
    let count := stageCount n 2 (2^k)
    let rows := log.rowAt root (Decode.height s.depth)
    let seed := stageSeed s root a ts tr e
    let seed' := u.messages.foldl scNext seed
    let rs := (u.messages.scanl scNext seed).tail.map CircuitFS.sample
    let qs := indices n 2 count seed' u.root u.ood
    let g := nextTable n u.ood candidate
    let agree := foldAgreement n 2 [gf192One] rs rows g
    let space := tapes (queryBlock n 2 k) (queryLog n 2 k) 0
    let exceptional := space.filter (allHits agree)
    ((List.range (2^(n+2))).filter agree).length * 8 ≤ 5 * 2^(n+2) →
    exceptional.length * 8^(2^k) ≤ 5^(2^k) * space.length ∧
      ((∃ i r, (i,r) ∈ qs.zip u.opening.rows ∧ rows i ≠ some r) ∨
       (n ≠ 0 ∧ ∃ z ∈ shifted n 2 count seed' [gf192One] rs u, z.2 ≠ mle z.1 g) ∨
       ∃ t ∈ exceptional, u.opening.path.indices = t.toArray ∧
         checkSteiner384 (n+2) t.toArray root
           (u.opening.rows.map rowHash).toArray u.opening.path = true) := by
  have whir := (Bool.and_eq_true_iff.mp bad).1
  rw [whirPass384, stages] at whir
  exact verifyScheduled_sample_charge s.depth s.depth 2 s.logQueries (stageSeed s root a ts tr e)
    (claimAt s a ts tr e β).terms (claimAt s a ts tr e β).offset [gf192One] root u rest
    (log.rowAt root (Decode.height s.depth)) candidate whir

end Aurora.Exec.Circuit384
end
