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
open Aurora.Exec.Scaled (W Tab weighted total)
open Aurora.Proof.ProvableCircuit Aurora.Proof.PresSquares
open Aurora.Proof.Soundcalc (ExactRat)
open Aurora.Proof.JaggedRound (Cancel nodup_iff)

/-! # From prefix extraction to accepted linear claims

First charge the event that the verifier accepts despite the prefix decoder
failing or the checked `[1, γ]` WHIR functional being false on the recovered
table pair `(f_wit, f_mask)`. Off this event:
- if `l.eval f_wit ≠ 0`, at most one `γ` can annihilate
  `(l.eval f_wit) + γ * (l.terms(f_mask) + σ)`;
- if `l.eval f_wit = 0`, a wrong masked opening costs at most seven line or
  batching challenges (`e`, `β`);
- with the correct opening the knowledge ghost charges at most four separation
  or cubic challenges for each circuit variable (`4d`).
Total algebraic charge: `(4d + 8) / |F|`.
-/

@[expose] def knowledgeFailure384 (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) : CircuitEvent384 := fun ts tr e β γ =>
  interactivePass384 s root a ts tr e β γ &&
    !(Option.getD ((extractCircuitWitness384 s root log).map (ValidCircuitWitness s)) false)

/-- Combined `[1, γ]` linear check against a decoded table pair `(t_wit, t_mask)`. -/
@[expose] def combinedClaimHolds (l : Lin) (sigma γ : W) (t : Array W × Array W) : Bool :=
  let comb := weighted [gf192One, γ] [Decode.tab t.1, Decode.tab t.2]
  decide (total l.terms comb = maskedTarget l.offset γ sigma)

/-- A terminal WHIR failure includes an erasure when the pre-challenge log
does not yield a table pair. A successful decoding is tested at the exact
`[1, γ]` linear claim against which `verifyScheduled` is evaluated. -/
@[expose] def pcsFailure384 (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) : CircuitEvent384 := fun ts tr e β γ =>
  whirPass384 s root a ts tr e β γ &&
    !(Option.getD ((extractTables384 s.depth root log).map
      (combinedClaimHolds (claimAt s a ts tr e β) (a.maskEval ts tr e β) γ)) false)

/-- Lifting two successive conditional counts with an additional loss event. -/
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

/-- At most one challenge `γ` in a duplicate-free list can satisfy
`total l.terms (f_wit + γ • f_mask) = l.offset + γ * σ` when `l.eval f_wit ≠ 0`. -/
theorem gamma_false_le (dom : Cancel gf192RingModel) (l : Lin) (sigma : W)
    (t : Array W × Array W) (coins : List W) (nd : coins.Nodup) :
    (coins.filter fun γ =>
      decide (l.eval (Decode.tab t.1) ≠ gf192Zero) &&
      combinedClaimHolds l sigma γ t).length ≤ 1 := by
  let C := gf192RingModel
  let dWit := l.eval (Decode.tab t.1)
  let dMask := C.add (total l.terms (Decode.tab t.2)) sigma
  have hEq : ∀ γ : W, combinedClaimHolds l sigma γ t = true →
      C.mul γ dMask = dWit := by
    intro γ h
    have h0 : total l.terms (weighted [gf192One, γ] [Decode.tab t.1, Decode.tab t.2]) =
        maskedTarget l.offset γ sigma := of_decide_eq_true h
    rw [total_weighted_two] at h0
    change C.add (total l.terms (Decode.tab t.1)) (C.mul γ (total l.terms (Decode.tab t.2))) =
      C.add l.offset (C.mul γ sigma) at h0
    have h1 := congrArg (fun z => C.add l.offset (C.add z (C.mul γ sigma))) h0
    have hL : C.add l.offset (C.add (C.add (total l.terms (Decode.tab t.1))
        (C.mul γ (total l.terms (Decode.tab t.2)))) (C.mul γ sigma)) =
        C.add dWit (C.mul γ dMask) := by
      unfold dWit dMask Lin.eval
      change C.add l.offset (C.add (C.add (total l.terms (Decode.tab t.1))
          (C.mul γ (total l.terms (Decode.tab t.2)))) (C.mul γ sigma)) =
        C.add (C.add l.offset (total l.terms (Decode.tab t.1)))
          (C.mul γ (C.add (total l.terms (Decode.tab t.2)) sigma))
      rw [C.left_distrib, C.add_assoc, C.add_assoc]
    have hR : C.add l.offset (C.add (C.add l.offset (C.mul γ sigma)) (C.mul γ sigma)) = C.zero := by
      have hSelf (x : W) : C.add x x = C.zero := C.add_left_neg x
      rw [C.add_assoc l.offset (C.mul γ sigma), hSelf, C.add_zero, hSelf]
    rw [hL, hR] at h1
    exact (C.neg_unique h1).symm
  let test := fun γ => decide (dWit ≠ gf192Zero) && combinedClaimHolds l sigma γ t
  cases hlist : coins.filter test with
  | nil => exact Nat.zero_le 1
  | cons g0 rest =>
    cases rest with
    | nil => exact Nat.le_refl 1
    | cons g1 tail =>
      have ndF : (coins.filter test).Nodup := nd.filter test
      rw [hlist] at ndF
      have hne : g0 ≠ g1 := fun h => (List.nodup_cons.mp ndF).1 (h ▸ List.mem_cons_self)
      have m0 : g0 ∈ coins.filter test := by rw [hlist]; exact .head _
      have m1 : g1 ∈ coins.filter test := by rw [hlist]; exact .tail _ (.head _)
      obtain ⟨nz0, ok0⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp m0).2
      obtain ⟨_, ok1⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp m1).2
      have eq0 := hEq g0 ok0
      have eq1 := hEq g1 ok1
      have hMaskNz : dMask ≠ C.zero := by
        intro hz
        rw [hz, C.mul_zero] at eq0
        exact of_decide_eq_true nz0 eq0.symm
      have same := dom g0 g1 dMask hMaskNz (eq0.trans eq1.symm)
      exact False.elim (hne same)

namespace Decoded

/-- Oracle response for the mathematically fixed decoded witness table. -/
@[expose] def opening (s : CircuitDynamicStatement) (t : Array W)
    (ts : List W) (tr : RoundLog W) :=
  oracleOpening gf192RingModel
    (columns gf192RingModel s.circuit s.pubInputs (witnessOfTable s t).privWires
      (tauPoint gf192RingModel ts))
    (pads s.numWires s.circuit.depth (Decode.tab t)) (tr.map Prod.snd)

private def reference (s : CircuitDynamicStatement) (t : Array W)
    (ts : List W) (tr : RoundLog W) : Authenticate W :=
  fun _ _ _ _ o => decide (o = opening s t ts tr)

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

private theorem late_cover (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) (t : Array W × Array W)
    (decoded : extractTables384 s.depth root log = some t) (ts : List W) (tr : RoundLog W)
    (clean : early s t.1 a ts tr = false) (e β γ : W)
    (fail : knowledgeFailure384 s root log a ts tr e β γ = true)
    (good : pcsFailure384 s root log a ts tr e β γ = false) :
    tr.length = s.circuit.depth ∧ a.opening ts tr ≠ opening s t.1 ts tr ∧
      combinedClaimHolds (claimAt s a ts tr e β) (a.maskEval ts tr e β) γ t = true := by
  obtain ⟨pass,invalid⟩ := Bool.and_eq_true_iff.mp fail
  obtain ⟨statement,verified⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨adm,len⟩ := Bool.and_eq_true_iff.mp statement
  obtain ⟨head,terminal⟩ := Bool.and_eq_true_iff.mp verified
  obtain ⟨round,whir⟩ := Bool.and_eq_true_iff.mp head
  have hs := witnessOfTable_size s t.1 (extractTables384_size _ _ _ _ decoded).1
  simp only [extractCircuitWitness384, extractTable384, decoded, Option.map_some, Option.getD_some,
    ValidCircuitWitness, adm, hs, decide_true, Bool.true_and] at invalid
  change whirPass384 s root a ts tr e β γ = true at whir
  simp only [pcsFailure384, whir, Bool.true_and, decoded, Option.map_some, Option.getD_some,
    Bool.not_eq_false'] at good
  refine ⟨of_decide_eq_true len,?_,good⟩
  intro same
  apply Bool.false_ne_true (clean.symm.trans ?_)
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨round,decide_eq_true same⟩,terminal⟩,invalid⟩

private theorem flatMap_comp {α β γ : Type} :
    (xs : List α) → (f : α → List β) → (g : β → List γ) →
    (xs.flatMap f).flatMap g = xs.flatMap (fun x => (f x).flatMap g)
  | [], _, _ => rfl
  | x :: xs, f, g => by
    simp only [List.flatMap_cons, List.flatMap_append, flatMap_comp xs f g]

private theorem draws₃_eq_pairs {X : Type} (xs : List X) (p : X × X → X → Bool) :
    ((draws₃ xs).filter fun t => p (t.1, t.2.1) t.2.2).length =
      ((draws₂ xs).flatMap fun pair => xs.filter (p pair)).length := by
  simp only [draws₃, draws₂, List.filter_flatMap, List.filter_map, flatMap_comp,
    List.flatMap_map, Function.comp_def, List.length_flatMap, List.length_map]

private theorem late_count (dom : Cancel gf192RingModel) (s : CircuitDynamicStatement)
    (root : Digest384) (log : PreChallenge384) (a : CircuitStrategy384) (t : Array W × Array W)
    (decoded : extractTables384 s.depth root log = some t) (ts : List W) (tr : RoundLog W)
    (clean : early s t.1 a ts tr = false) (coins : List W) (nd : ListNodup coins) :
    ((draws₃ coins).filter fun triple =>
      knowledgeFailure384 s root log a ts tr triple.1 triple.2.1 triple.2.2 &&
      !pcsFailure384 s root log a ts tr triple.1 triple.2.1 triple.2.2).length * coins.length ≤
        8 * (draws₃ coins).length := by
  let τ := tauPoint gf192RingModel (m := s.circuit.depth) ts
  let x := atPoint gf192RingModel (m := s.circuit.depth) tr
  let l := linearColumns s.depth s.numWires s.circuit s.pubInputs x
  let weight := eqAt gf192RingModel τ x
  let k := a.k ts tr
  let m := linearPadClaim s.depth s.numWires (tr.map Prod.snd)
  let wrongSigma := fun (pair : W × W) =>
    decide (a.opening ts tr ≠ expectedSeal s.base l.1 l.2.1 l.2.2 m weight (Decode.tab t.1)) &&
    decide ((claimAt s a ts tr pair.1 pair.2).eval (Decode.tab t.1) = gf192Zero)
  let wrongAll := fun (pair : W × W) (γ : W) =>
    decide (a.opening ts tr ≠ expectedSeal s.base l.1 l.2.1 l.2.2 m weight (Decode.tab t.1)) &&
    combinedClaimHolds (claimAt s a ts tr pair.1 pair.2) (a.maskEval ts tr pair.1 pair.2) γ t
  have countSigma : ((draws₂ coins).filter wrongSigma).length * coins.length ≤
      7 * (draws₂ coins).length := by
    rw [draws₂_count _ (fun e β => wrongSigma (e, β)), draws₂_card]
    exact sigma_false_le dom s.depth s.base l.1 l.2.1 l.2.2 m weight (a.opening ts tr)
      k.1 k.2 (a.answer ts tr) (Decode.tab t.1) s.capacity coins ((nodup_iff _).mp nd)
  have countGamma : ∀ pair ∈ draws₂ coins, wrongSigma pair = false →
      (coins.filter (wrongAll pair)).length * coins.length ≤ 1 * coins.length := by
    intro pair _ hNotSigma
    apply Nat.mul_le_mul_right
    have hBound := gamma_false_le dom (claimAt s a ts tr pair.1 pair.2)
      (a.maskEval ts tr pair.1 pair.2) t coins ((nodup_iff _).mp nd)
    refine Nat.le_trans ?_ hBound
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    apply List.countP_mono_left
    intro γ _ hOk
    obtain ⟨hNe, hComb⟩ := Bool.and_eq_true_iff.mp hOk
    have hEvalNe : decide ((claimAt s a ts tr pair.1 pair.2).eval (Decode.tab t.1) ≠ gf192Zero) = true := by
      apply decide_eq_true
      intro hZero
      have : wrongSigma pair = true :=
        Bool.and_eq_true_iff.mpr ⟨hNe, decide_eq_true hZero⟩
      exact Bool.false_ne_true (hNotSigma.symm.trans this)
    exact Bool.and_eq_true_iff.mpr ⟨hEvalNe, hComb⟩
  have combined := conditional_count_rows (draws₂ coins) coins wrongSigma wrongAll
    coins.length 7 1 countSigma countGamma
  have hCard : (draws₂ coins).length * coins.length = (draws₃ coins).length := by
    rw [draws₂_card, draws₃_card, Nat.mul_comm (coins.length * coins.length) coins.length]
  rw [hCard] at combined
  unfold countPairs at combined
  rw [← draws₃_eq_pairs coins wrongAll] at combined
  apply Nat.le_trans _ combined
  apply Nat.mul_le_mul_right
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro triple _ h
  obtain ⟨bad,good⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨len,ne,eq⟩ := late_cover s root log a t decoded ts tr clean _ _ _
    bad ((Bool.not_eq_true' _).mp good)
  rw [opening_eq s t.1 (extractTables384_size _ _ _ _ decoded).1 ts tr len] at ne
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ne, eq⟩

end Decoded

private theorem missing_cover (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384)
    (miss : extractTables384 s.depth root log = none)
    (ts : List W) (tr : RoundLog W) (e β γ : W)
    (fail : knowledgeFailure384 s root log a ts tr e β γ = true) :
    pcsFailure384 s root log a ts tr e β γ = true := by
  have checked := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fail).1).2
  have whir := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  rw [pcsFailure384, miss]
  exact Bool.and_eq_true_iff.mpr ⟨whir,rfl⟩

/-- Interactive knowledge for the committed assignment (`(4d + 8) / |coins|`
algebraic error + concrete WHIR loss). -/
theorem interactive_knowledge384_of_cancel (dom : Cancel gf192RingModel)
    (s : CircuitDynamicStatement) (root : Digest384) (log : PreChallenge384)
    (a : CircuitStrategy384) (coins : List W) (nd : ListNodup coins) (pos : 0 < coins.length) :
    (interactiveMass s a coins pos (knowledgeFailure384 s root log a)).le
      ((algebraError384 s coins pos).add
        (interactiveMass s a coins pos (pcsFailure384 s root log a))) := by
  unfold interactiveMass algebraError384
  cases decoded : extractTables384 s.depth root log with
  | some t =>
    refine charge_product (draws₂ (coinDraws coins s.circuit.depth)) (draws₃ coins)
      _ _ coins.length pos (s.circuit.depth + 3*s.circuit.depth) 8
      (fun tapes => Decoded.early s t.1 a tapes.1 (play (a.send tapes.1) tapes.2)) _ _
      (Decoded.early_count dom s t.1 a coins nd pos) ?_
    intro tapes _ clean
    exact Decoded.late_count dom s root log a t decoded _ _ clean coins nd
  | none =>
    refine charge_product (draws₂ (coinDraws coins s.circuit.depth)) (draws₃ coins)
      _ _ coins.length pos (s.circuit.depth + 3*s.circuit.depth) 8 (fun _ => false) _ _ ?_ ?_
    · rw [filter_empty (fun _ _ => Bool.false_ne_true), List.length_nil, Nat.zero_mul]
      exact Nat.zero_le _
    · intro tapes _ _
      apply Nat.le_trans _ (Nat.zero_le _)
      rw [Nat.le_zero, Nat.mul_eq_zero]
      left
      apply List.length_eq_zero_iff.mpr
      apply filter_empty
      intro triple _ h
      obtain ⟨bad,good⟩ := Bool.and_eq_true_iff.mp h
      have lost := missing_cover s root log a decoded _ _ _ _ _ bad
      exact Bool.false_ne_true (((Bool.not_eq_true' _).mp good).symm.trans lost)

theorem interactive_knowledge384 (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) (coins : List W)
    (nd : ListNodup coins) (pos : 0 < coins.length) :
    (interactiveMass s a coins pos (knowledgeFailure384 s root log a)).le
      ((algebraError384 s coins pos).add
        (interactiveMass s a coins pos (pcsFailure384 s root log a))) :=
  interactive_knowledge384_of_cancel gf192_cancel s root log a coins nd pos

open Aurora.Exec.Scaled (mle remain)
open Aurora.Exec.Scaled384

theorem pcsFailure384_charge (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (a : CircuitStrategy384) (ts : List W) (tr : RoundLog W)
    (e β γ : W) (u : Stage) (rest : List Stage) (candidate : Tab)
    (stages : a.stages ts tr e β γ = u::rest)
    (bad : pcsFailure384 s root log a ts tr e β γ = true) :
    let n := remain s.depth
    let k := s.logQueries
    let count := stageCount n 2 (2^k)
    let rows := log.rowAt root (Decode.height s.depth)
    let seed := stageSeed s root a ts tr e β
    let seed' := u.messages.foldl scNext seed
    let rs := (u.messages.scanl scNext seed).tail.map CircuitFS.sample
    let qs := indices n 2 count seed' u.root u.ood
    let g := nextTable n u.ood candidate
    let agree := foldAgreement n 2 [gf192One, γ] rs rows g
    let space := tapes (queryBlock n 2 k) (queryLog n 2 k) 0
    let exceptional := space.filter (allHits agree)
    ((List.range (2^(n+2))).filter agree).length * 8 ≤ 5 * 2^(n+2) →
    exceptional.length * 8^(2^k) ≤ 5^(2^k) * space.length ∧
      ((∃ i r, (i,r) ∈ qs.zip u.opening.rows ∧ rows i ≠ some r) ∨
       (n ≠ 0 ∧ ∃ z ∈ shifted n 2 count seed' [gf192One, γ] rs u, z.2 ≠ mle z.1 g) ∨
       ∃ t ∈ exceptional, u.opening.path.indices = t.toArray ∧
         checkSteiner384 (n+2) t.toArray root
           (leafDigests u.opening) u.opening.path = true) := by
  have whir := (Bool.and_eq_true_iff.mp bad).1
  rw [whirPass384, stages] at whir
  exact verifyScheduled_sample_charge s.depth s.depth 2 s.logQueries (stageSeed s root a ts tr e β)
    (claimAt s a ts tr e β).terms
    (maskedTarget (claimAt s a ts tr e β).offset γ (a.maskEval ts tr e β))
    [gf192One, γ] root u rest (log.rowAt root (Decode.height s.depth)) candidate whir

end Aurora.Exec.Circuit384
end
