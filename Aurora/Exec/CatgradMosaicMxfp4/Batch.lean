module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.MosaicHolography

set_option autoImplicit false

public section
namespace Aurora.Exec.CatgradMosaicMxfp4

section MosaicBatch

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Proof.MBP
open Aurora.Proof.JaggedLayout (cubeSum1 mul_cubeSum1 mle_eq_cubeSum1)
open Aurora.Proof.JaggedRound Aurora.Proof.MosaicHolography Aurora.Proof.PresSquares

local notation "Fₘ" => gf192RingModel

/-! ## One product sumcheck for the requested Mosaic openings

The receiver returns a weighted evaluation. The caller opens its value
at the final challenge point. The caller constructs the segment indices and points.
Only the batching coefficients and the sumcheck coins are verifier challenges.
-/

@[expose] def verifyAt (L : MosaicSubcubeLayout) (value : GF192Word)
    (claims : List (MosaicSegmentClaim GF192Word)) (tr : Transcript GF192Word) : Bool :=
  match (batchMosaicClaims Fₘ L claims).run (batchMosaicTarget Fₘ L claims) tr with
  | none => false
  | some (_, w, a) => decide ((Fₘ).mul value w = a)

@[expose] def verifyBatch (L : MosaicSubcubeLayout) (G : Table GF192Word L.ambientVars)
    (claims : List (MosaicSegmentClaim GF192Word)) (tr : Transcript GF192Word) : Bool :=
  verifyAt L (mle Fₘ G (point Fₘ tr)) claims tr

@[expose] def BatchExact (L : MosaicSubcubeLayout) (G : Table GF192Word L.ambientVars)
    (claims : List (MosaicSegmentClaim GF192Word)) : Prop :=
  ∀ c ∈ claims, ∀ s, L.segments[c.segIdx]? = some s →
    mle Fₘ G (liftMosaicEvalPoint Fₘ L.ambientVars s c.point) = c.value

private theorem verifyBatch_iff (L : MosaicSubcubeLayout) (G : Table GF192Word L.ambientVars)
    (claims : List (MosaicSegmentClaim GF192Word)) (tr : Transcript GF192Word) :
    verifyBatch L G claims tr = true ↔ tr.length = L.ambientVars ∧
      (Fₘ).mul (mle Fₘ G (point Fₘ tr)) (mosaicBatchEqFast Fₘ L claims (point Fₘ tr)) =
        claim Fₘ (batchMosaicTarget Fₘ L claims) tr := by
  by_cases h : tr.length = L.ambientVars <;>
    simp [verifyBatch, verifyAt, batchMosaicClaims, productReceiver, h]

/-- Contribution of a single lifted point, for arbitrary prover values. -/
private theorem batch_cons_sum {R : Type} (C : CommRingModel R)
    (L : MosaicSubcubeLayout) (G : Table R L.ambientVars)
    (c : MosaicSegmentClaim R) (cs : List (MosaicSegmentClaim R)) :
    productSum C G (mosaicBatchEqWeight C L (c :: cs)) =
      match L.segments[c.segIdx]? with
      | none => productSum C G (mosaicBatchEqWeight C L cs)
      | some s => C.add (C.mul c.alpha (mle C G (liftMosaicEvalPoint C L.ambientVars s c.point)))
          (productSum C G (mosaicBatchEqWeight C L cs)) := by
  cases hs : L.segments[c.segIdx]? with
  | none => simp only [productSum, mosaicBatchEqWeight, hs]
  | some s =>
    let r := liftMosaicEvalPoint C L.ambientVars s c.point
    have splitSum :
        (fun y => C.mul (G y) (mosaicBatchEqWeight C L (c :: cs) y)) =
        (fun y => C.add (C.mul c.alpha (C.mul (eqBasis C r y) (G y)))
          (C.mul (G y) (mosaicBatchEqWeight C L cs y))) := by
      funext y
      simp only [mosaicBatchEqWeight, hs, r]
      rw [C.left_distrib, ← C.mul_assoc, C.mul_comm (G y) c.alpha,
          C.mul_assoc c.alpha (G y), C.mul_comm (G y)]
    unfold productSum
    rw [splitSum, cube_add, ← mul_cubeSum1, ← mle_eq_cubeSum1]

private theorem batch_exact_sum (L : MosaicSubcubeLayout) (G : Table GF192Word L.ambientVars)
    (claims : List (MosaicSegmentClaim GF192Word)) (valid : BatchExact L G claims) :
    productSum Fₘ G (mosaicBatchEqWeight Fₘ L claims) = batchMosaicTarget Fₘ L claims := by
  induction claims with
  | nil =>
    have zero : ∀ n, cubeSum1 Fₘ (fun _ : Fin n → Bool => (Fₘ).zero) = (Fₘ).zero := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [cubeSum1, ih, (Fₘ).add_zero]
    simp only [productSum, mosaicBatchEqWeight, (Fₘ).mul_zero, zero, batchMosaicTarget]
  | cons c cs ih =>
    have tail := ih (fun d hd => valid d (List.mem_cons_of_mem c hd))
    rw [batch_cons_sum, batchMosaicTarget]
    cases hs : L.segments[c.segIdx]? with
    | none => exact tail
    | some s => simp only [valid c List.mem_cons_self s hs, tail]

theorem verifyBatch_complete (L : MosaicSubcubeLayout) (G : Table GF192Word L.ambientVars)
    (claims : List (MosaicSegmentClaim GF192Word)) (valid : BatchExact L G claims)
    (cs : List GF192Word) (len : cs.length = L.ambientVars) :
    verifyBatch L G claims (play (honest Fₘ G (mosaicBatchEqWeight Fₘ L claims)) cs) = true := by
  have h := jaggedPcs_sumcheck_complete Fₘ G (mosaicBatchEqWeight Fₘ L claims)
    (mosaicBatchEqFast Fₘ L claims) (mosaicBatchEqFast_eq_mle Fₘ L claims) cs len
  rw [batch_exact_sum L G claims valid] at h
  exact (verifyBatch_iff _ _ _ _).mpr (of_decide_eq_true h)

/-- Freeze all but one coefficient, including coefficients of any other
incorrect claims. The two affine functions have the true and reported
evaluations as slopes. -/
private theorem batch_affine {R : Type} (C : CommRingModel R)
    (L : MosaicSubcubeLayout) (G : Table R L.ambientVars)
    (pre post : List (MosaicSegmentClaim R)) (c : MosaicSegmentClaim R)
    (s : MosaicSegmentSpec) (hs : L.segments[c.segIdx]? = some s) :
    ∃ u v, ∀ a : R,
      productSum C G (mosaicBatchEqWeight C L (pre ++ { c with alpha := a } :: post)) =
        C.add u (C.mul (mle C G (liftMosaicEvalPoint C L.ambientVars s c.point)) a) ∧
      batchMosaicTarget C L (pre ++ { c with alpha := a } :: post) =
        C.add v (C.mul c.value a) := by
  induction pre with
  | nil =>
    refine ⟨productSum C G (mosaicBatchEqWeight C L post), batchMosaicTarget C L post, ?_⟩
    intro a
    simp only [List.nil_append, batch_cons_sum, batchMosaicTarget, hs]
    constructor <;> rw [C.add_comm, C.mul_comm a]
  | cons d ds ih =>
    obtain ⟨u, v, eq⟩ := ih
    cases hd : L.segments[d.segIdx]? with
    | none =>
      refine ⟨u, v, fun a => ?_⟩
      rw [List.cons_append, batch_cons_sum, batchMosaicTarget, hd]
      exact eq a
    | some t =>
      refine ⟨C.add (C.mul d.alpha (mle C G (liftMosaicEvalPoint C L.ambientVars t d.point))) u,
        C.add (C.mul d.alpha d.value) v, fun a => ?_⟩
      rw [List.cons_append, batch_cons_sum, batchMosaicTarget, hd]
      simp only [(eq a).1, (eq a).2, C.add_assoc, and_self]

private theorem batch_bad_alpha_le_one {R : Type} [DecidableEq R] (C : CommRingModel R)
    (dom : Cancel C) (L : MosaicSubcubeLayout) (G : Table R L.ambientVars)
    (pre post : List (MosaicSegmentClaim R)) (c : MosaicSegmentClaim R)
    (s : MosaicSegmentSpec) (hs : L.segments[c.segIdx]? = some s)
    (wrong : mle C G (liftMosaicEvalPoint C L.ambientVars s c.point) ≠ c.value)
    (coins : List R) (nd : coins.Nodup) :
    (coins.filter fun a =>
      let qs := pre ++ { c with alpha := a } :: post
      decide (productSum C G (mosaicBatchEqWeight C L qs) = batchMosaicTarget C L qs)).length ≤ 1 := by
  obtain ⟨u, v, eq⟩ := batch_affine C L G pre post c s hs
  let m := mle C G (liftMosaicEvalPoint C L.ambientVars s c.point)
  let p := fun a => C.add u (C.mul m a)
  let q := fun a => C.add v (C.mul c.value a)
  have hp : DegreeAtMost C 1 p := ⟨u, fun _ => m, fun _ _ => rfl, fun _ => rfl⟩
  have hq : DegreeAtMost C 1 q := ⟨v, fun _ => c.value, fun _ _ => rfl, fun _ => rfl⟩
  have ne : p ≠ q := by
    intro e
    have h0 := congrFun e C.zero
    have h1 := congrFun e C.one
    simp only [p, q, C.mul_zero, C.add_zero] at h0
    simp only [p, q, C.mul_one, h0] at h1
    have diff := congrArg (C.add (C.neg v)) h1
    rw [← C.add_assoc, ← C.add_assoc, C.add_left_neg, C.zero_add, C.zero_add] at diff
    exact wrong diff
  refine agreement_le C dom hp hq ne _ (nd.filter _) ?_
  intro a ha
  have h := of_decide_eq_true (List.mem_filter.mp ha).2
  exact (eq a).1.symm.trans (h.trans (eq a).2)

/-- A false aggregate must pass through a dead-to-live round (two bad
coins per prefix). A true aggregate with a false opening requires a
coefficient collision, with at most one bad choice at that occurrence. -/
@[expose] def BatchError (L : MosaicSubcubeLayout) (G : Table GF192Word L.ambientVars)
    (claims : List (MosaicSegmentClaim GF192Word)) (tr : Transcript GF192Word) : Prop :=
  let ghost := mosaic_batch_rbrGhost Fₘ Aurora.Exec.Circuit384.gf192_cancel L G claims
  let target := batchMosaicTarget Fₘ L claims
  (¬ ghost.Live target [] ∧ ghost.Live target tr ∧
    ¬ NoRbrRoundFlip (ghost.Live target) tr) ∨
  (productSum Fₘ G (mosaicBatchEqWeight Fₘ L claims) = target ∧
    ∃ (pre post : List (MosaicSegmentClaim GF192Word)) (c : MosaicSegmentClaim GF192Word)
      (s : MosaicSegmentSpec), claims = pre ++ c :: post ∧ L.segments[c.segIdx]? = some s ∧
      mle Fₘ G (liftMosaicEvalPoint Fₘ L.ambientVars s c.point) ≠ c.value ∧
      ∀ coins : List GF192Word, coins.Nodup →
        (coins.filter fun a =>
          let qs := pre ++ { c with alpha := a } :: post
          decide (productSum Fₘ G (mosaicBatchEqWeight Fₘ L qs) =
            batchMosaicTarget Fₘ L qs)).length ≤ 1)

theorem verifyBatch_sound (L : MosaicSubcubeLayout) (G : Table GF192Word L.ambientVars)
    (claims : List (MosaicSegmentClaim GF192Word)) (tr : Transcript GF192Word)
    (ok : verifyBatch L G claims tr = true) :
    BatchExact L G claims ∨ BatchError L G claims tr := by
  let ghost := mosaic_batch_rbrGhost Fₘ Aurora.Exec.Circuit384.gf192_cancel L G claims
  let target := batchMosaicTarget Fₘ L claims
  by_cases h : productSum Fₘ G (mosaicBatchEqWeight Fₘ L claims) = target
  · let valid := fun c : MosaicSegmentClaim GF192Word =>
      match L.segments[c.segIdx]? with
      | none => true
      | some s => decide (mle Fₘ G (liftMosaicEvalPoint Fₘ L.ambientVars s c.point) = c.value)
    cases hv : claims.all valid with
    | true =>
      left
      intro c hc s hs
      have eq := List.all_eq_true.mp hv c hc
      unfold valid at eq
      rw [hs] at eq
      exact of_decide_eq_true eq
    | false =>
      obtain ⟨c, hc, bad⟩ := List.all_eq_false.mp hv
      obtain ⟨pre, post, decomp⟩ := List.append_of_mem hc
      unfold valid at bad
      cases hs : L.segments[c.segIdx]? with
      | none =>
        rw [hs] at bad
        exact False.elim (bad rfl)
      | some s =>
        rw [hs] at bad
        have wrong : mle Fₘ G (liftMosaicEvalPoint Fₘ L.ambientVars s c.point) ≠ c.value :=
          fun e => bad (decide_eq_true e)
        exact .inr (.inr ⟨h, pre, post, c, s, decomp, hs, wrong,
          batch_bad_alpha_le_one Fₘ Aurora.Exec.Circuit384.gf192_cancel L G pre post c s hs wrong⟩)
  · obtain ⟨len, terminal⟩ := (verifyBatch_iff L G claims tr).mp ok
    have dead := ghost.doomed_init target h
    have live := ghost.accept_live target tr
      (point Fₘ tr, mosaicBatchEqFast Fₘ L claims (point Fₘ tr), claim Fₘ target tr)
      len (ite_eq_left len) terminal
    exact .inr (.inl ⟨dead, live,
      fun good => dead (live_nil_of_noRbrRoundFlip (ghost.Live target) tr good live)⟩)

/-- Every claim in `claims` targets an in-range segment of `L` with matching point arity,
preventing `BatchExact` and `batchMosaicTarget` from vacuously ignoring out-of-range `segIdx` claims. -/
@[expose] def BatchClaimsInBounds (L : MosaicSubcubeLayout)
    (claims : List (MosaicSegmentClaim GF192Word)) : Prop :=
  ∀ c ∈ claims, ∃ s, L.segments[c.segIdx]? = some s ∧ c.point.size = s.numVars

/-- Transcripts of the wrong round count are unconditionally rejected by `verifyAt` and `verifyBatch`. -/
theorem verifyAt_rejects_wrong_length (L : MosaicSubcubeLayout) (value : GF192Word)
    (G : Table GF192Word L.ambientVars) (claims : List (MosaicSegmentClaim GF192Word))
    (tr : Transcript GF192Word) (hlen : tr.length ≠ L.ambientVars) :
    verifyAt L value claims tr = false ∧ verifyBatch L G claims tr = false := by
  have hAt : verifyAt L value claims tr = false := by
    simp [verifyAt, batchMosaicClaims, productReceiver, hlen]
  exact ⟨hAt, by unfold verifyBatch; simp [verifyAt, batchMosaicClaims, productReceiver, hlen]⟩

/-- Any accepted batch proof carrying a false evaluation claim on an in-bounds segment `s`
exhibits an explicit `BatchError` (either a dead-to-live round-by-round sumcheck flip or at most
one bad batching scalar `c.alpha` per duplicate-free pool). -/
theorem verifyBatch_rejects_false_claim (L : MosaicSubcubeLayout)
    (G : Table GF192Word L.ambientVars) (claims : List (MosaicSegmentClaim GF192Word))
    (tr : Transcript GF192Word)
    (ok : verifyBatch L G claims tr = true)
    (badClaim : ∃ c ∈ claims, ∃ s, L.segments[c.segIdx]? = some s ∧
      mle Fₘ G (liftMosaicEvalPoint Fₘ L.ambientVars s c.point) ≠ c.value) :
    BatchError L G claims tr := by
  rcases verifyBatch_sound L G claims tr ok with exact | err
  · obtain ⟨c, hc, s, hs, hne⟩ := badClaim
    exact False.elim (hne (exact c hc s hs))
  · exact err

end MosaicBatch
end Aurora.Exec.CatgradMosaicMxfp4
end
