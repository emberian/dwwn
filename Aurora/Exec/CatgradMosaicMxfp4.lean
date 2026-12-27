module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Exec.CatgradMosaicMxfp4.Trace
public import Aurora.Proof.MosaicOpening

/-!
# Sparse MXFP4 inference and its tiled pullback

A model address is `(expert, block)`. A Mosaic address is `(active slot, word)`.
`SteinerBatch.check` authenticates the selected expert rows against the model root
`(modelTree r model).root`. Only the `k` selected rows enter the second commitment
`commitMosaic384`; unused slots read zero (`activeLift_unused_slot_zero`) and nothing outside
`r.ids` affects the decision (`verify_active_only`).

## What `verify` reads in the clear

`verify r root coins p` receives the request `r` (router scores, mask, pivot, `k`, tile width,
activation blocks `xs`, output cotangent `seed`), the model root, the coins (batching scalars and
sumcheck rounds) and the receipt `p`: the active weight blocks `p.bank`, the active tile results
`p.result`, the Steiner multiproof, the Mosaic commitment and salt, the sumcheck transcript and the
opening bytes. Active weights, scores and cotangents are therefore not hidden. The private variant
over secret 32-weight blocks is `Aurora.Exec.w3Statement` (`Aurora.Exec.PrivateWorkloads.w3Mxfp4Circuit`).

`verify` recomputes the packed table `packed r p.toTrace` and its commitment from the clear trace.
The product sumcheck and the opening therefore check a table the verifier already holds: the
verifier's work is at least that of replaying the active tiles, and the events of
`catgradMosaic_forward_and_pullback_sound` other than `ModelCollision` are failure modes of checks
that the verifier could replace by direct evaluation.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.CatgradMosaicMxfp4

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.KeccakDuplexMerkle
open Aurora.Proof.MBP Aurora.Proof.MosaicHolography Aurora.Proof.OcpMxfp4AndTopK
open Aurora.Proof.ProvableCircuit Aurora.Proof.PresSquares Aurora.Proof.JaggedRound
open Aurora.Proof.VirtualSpartanMosaic
local notation "F" => gf192RingModel

/-- The lift is uniform over all local field points, including points
outside the Boolean cube. The bound includes all padding. -/
structure MosaicExact (r : Request) (model : Bank) (t : Trace) : Prop where
  route : RoutingExact r.scores r.mask r.pivot r.k
  authentic : Authenticated r model t.bank
  disjoint : checkDisjointMosaic (layout r) = true
  slots : (layout r).segments.size = r.k
  footprint : 2 ^ (layout r).ambientVars = 2 ^ payloadBits r * 2 ^ circuitDepth r.k ∧
    2 ^ payloadBits r * r.k ≤ 2 ^ (layout r).ambientVars ∧
    2 ^ (layout r).ambientVars < 2 ^ payloadBits r * (2 * r.k)
  fits : ∀ i ∈ r.ids, (rows r t i).size ≤ 2 ^ payloadBits r
  lift : ∀ (s : Fin r.ids.length) (z : Array GF192Word), z.size = payloadBits r →
    mle F (packed r t) (liftMosaicEvalPoint F (layout r).ambientVars
      (activeSegment (payloadBits r) r.k s.val) z) =
    mle F (fun x : Fin (payloadBits r) → Bool => (rows r t r.ids[s]).getD (toNatBits x) gf192Zero)
      (vecOfArray F (payloadBits r) z)
  weight : ∀ (s : Fin r.ids.length) (j : Fin r.xs.size),
    let cl := weightClaim r (modelTree r model).root t.bank r.ids[s] j
    mle F (packed r t) (liftMosaicEvalPoint F (layout r).ambientVars
      (activeSegment (payloadBits r) r.k s.val)
      (Array.ofFn (gf192RingModel.ofBoolVec (addressBits (payloadBits r) (2 + r.xs.size + j.val))))) =
      cl.gamma

private theorem readWeight (r : Request) (t : Trace) (i : Fin r.scores.size)
    (j : Fin r.xs.size) :
    (rows r t i).getD (2 + r.xs.size + j.val) gf192Zero =
      blockWord (t.bank (i.val * r.xs.size + j.val)) := by
  let leftPart := fun z => #[z, (⟨(t.result i.val).bits.toUInt64, 0, 0⟩ : GF192Word)] ++ r.xs.map blockWord
  have read (z : GF192Word) :
      (tileWords r t i z).getD (2 + r.xs.size + j.val) gf192Zero =
      blockWord (t.bank (i.val * r.xs.size + j.val)) := by
    have size : (leftPart z).size = 2 + r.xs.size := by
      unfold leftPart
      rw [Array.size_append, Array.size_map]; rfl
    change (leftPart z ++ (weights r t.bank i.val).map blockWord).getD _ _ = _
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_append_right (by rw [size]; omega),
      size, Nat.add_sub_cancel_left, Array.getElem?_map, weights, Array.getElem?_ofFn,
      dite_eq_left j.isLt]
    rfl
  exact read _

theorem activeMoeMosaic_lift_exact (r : Request) (model : Bank) (t : Trace)
    (mp : SteinerMultiproof256) (route : checkTopK r.scores r.mask r.pivot r.k = true)
    (auth : checkModel r (modelTree r model).root t.bank mp = true) :
    MosaicExact r model t ∨ ModelCollision r model t.bank := by
  rcases checkModel_sound r model t.bank mp auth with h | col
  · left
    have routing := routing_exact _ _ _ _ route
    refine ⟨routing, h, activeLayout_valid _ _, activeLayout_size _ _,
      activeLayout_words _ _ routing.positive, fun i _ => (rows_fit r t i).2,
      fun s z hz => activeLift F _ _ r.ids _ routing.count s.val s.isLt z hz, ?_⟩
    intro s j
    have fit : 2 + r.xs.size + j.val < 2 ^ payloadBits r :=
      Nat.lt_of_lt_of_le (show 2 + r.xs.size + j.val < 2 + 2*r.xs.size by omega)
        (circuitDepth_fits _)
    exact (liftWord r t routing.count s _ fit).trans (readWeight r t r.ids[s] j)
  · exact .inr col

/-- Caller supplies the model root and verifier challenges separately.
The clear trace contains only observations made at the selected addresses. -/
structure Receipt extends Trace where
  opening : SteinerMultiproof256
  commitment : Digest384
  salt : Nat → Digest384
  tr : Transcript GF192Word
  value : GF192Word
  raw : ByteArray

@[expose] def runTrace (r : Request) (b : Bank) : Trace :=
  ⟨b, fun i => (compute r b i).getD default⟩

@[expose] def prove (r : Request) (b : Bank) (coins : Coins)
    (salts : Scaled384.SaltSource) : Receipt :=
  let t := runTrace r b
  let G := packed r t
  let root := commitMosaic384 G (salts 0)
  let cs := claims r t coins
  let tr := play (honest F G (mosaicBatchEqWeight F (layout r) cs)) coins.rounds
  let z := point F (m := (layout r).ambientVars) tr
  { toTrace := t, opening := SteinerBatch.pack (modelTree r b) (addresses r)
    commitment := root, salt := salts 0, tr := tr, value := mle F G z
    raw := proveMosaicOpening384 G salts z }

/-- Fail closed on an empty tile, a malformed route or a message with
coins different from the verifier's tape. -/
@[expose] def verify (r : Request) (root : Hash256) (coins : Coins) (p : Receipt) : Bool :=
  decide (0 < r.xs.size) &&
  (checkTopK r.scores r.mask r.pivot r.k &&
  (checkModel r root p.bank p.opening &&
  (decide (p.tr.map Prod.snd = coins.rounds) &&
  (digest384Eq p.commitment (commitMosaic384 (packed r p.toTrace) p.salt) &&
  (verifyAt (layout r) p.value (claims r p.toTrace coins) p.tr &&
   verifyMosaicOpening384 p.raw p.commitment
     (point F (m := (layout r).ambientVars) p.tr) p.value)))))

/-- A statement about the actual model, without a correctness premise
on the prover's claimed bits or either gradient. -/
structure Exact (r : Request) (model : Bank) (coins : Coins) (p : Receipt) : Prop where
  mosaic : MosaicExact r model p.toTrace
  nonempty : 0 < r.xs.size
  tape : p.tr.map Prod.snd = coins.rounds
  root : p.commitment = commitMosaic384 (packed r p.toTrace) p.salt
  terminal : p.value = mle F (packed r p.toTrace) (point F p.tr)
  openings : BatchExact (layout r) (packed r p.toTrace) (claims r p.toTrace coins)
  tiles : ∀ i ∈ r.ids, TileExact r model i.val (p.result i.val)

/-- Public-coin reduction. The alternatives name the disputed authentication
paths, the precise batching or round event, or an event of the scheduled
opening on the received bytes. -/
theorem catgradMosaic_forward_and_pullback_sound (r : Request) (model : Bank)
    (coins : Coins) (p : Receipt) (decode : Scaled384.Decoder)
    (decodeSalt : Nat → Digest384 → Nat → Digest384)
    (ok : verify r (modelTree r model).root coins p = true) :
    let G := packed r p.toTrace
    let z := point F (m := (layout r).ambientVars) p.tr
    Exact r model coins p ∨ ModelCollision r model p.bank ∨
      BatchError (layout r) G (claims r p.toTrace coins) p.tr ∨
      MosaicOpeningEvent false p.raw G p.salt z p.value decode decodeSalt ∨
      MosaicOpeningEvent true p.raw G p.salt z p.value decode decodeSalt := by
  intro G z
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, digest384Eq_eq_true_iff] at ok
  obtain ⟨ne, route, auth, tape, root, batch, whir⟩ := ok
  rcases activeMoeMosaic_lift_exact r model p.toTrace p.opening route auth with lift | col
  · rw [root] at whir
    rcases verifyMosaicOpening384_sound p.raw G p.salt z p.value decode decodeSalt whir with val | event
    · rw [val] at batch
      rcases verifyBatch_sound (layout r) G (claims r p.toTrace coins) p.tr batch with good | bad
      · refine .inl ⟨lift, ne, tape, root, val, good, ?_⟩
        intro i hi
        have valid := (all_claims_iff r p.toTrace coins lift.route.count).mp good i hi
        have run := of_decide_eq_true (Bool.and_eq_true_iff.mp valid).2
        apply compute_sound
        unfold compute at run ⊢
        rw [lift.authentic.same i hi] at run
        exact run
      · exact .inr (.inr (.inl bad))
    · exact .inr (.inr (.inr event))
  · exact .inr (.inl col)

/-- Every unpadded word output by the executor has the intended opening,
for all batching coefficients. -/
theorem honest_openings (r : Request) (model : Bank) (coins : Coins)
    (route : checkTopK r.scores r.mask r.pivot r.k = true)
    (runs : ∀ i ∈ r.ids, (compute r model i.val).isSome = true) :
    BatchExact (layout r) (packed r (runTrace r model)) (claims r (runTrace r model) coins) := by
  apply (all_claims_iff r _ coins (routing_exact _ _ _ _ route).count).mpr
  intro i hi
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (runs i hi)
  simp only [matchesTile, runTrace, route, ha, Option.getD_some, decide_true, Bool.and_self]

/-- The honest prover realizes the full semantic statement for every
salt source. This construction does not need to exclude any bad coins
or assume injectivity of the model commitment. -/
theorem honest_exact (r : Request) (model : Bank) (coins : Coins)
    (salts : Scaled384.SaltSource) (nonempty : 0 < r.xs.size)
    (route : checkTopK r.scores r.mask r.pivot r.k = true)
    (runs : ∀ i ∈ r.ids, (compute r model i.val).isSome = true) :
    Exact r model coins (prove r model coins salts) := by
  let t := runTrace r model
  let G := packed r t
  let cs := claims r t coins
  let send := honest F G (mosaicBatchEqWeight F (layout r) cs)
  obtain ⟨auth, consistent⟩ := binding_complete (height r) (modelLeaf r model)
    (addresses r) (addresses_fit r)
  have lift := (activeMoeMosaic_lift_exact r model t
    (SteinerBatch.pack (modelTree r model) (addresses r)) route auth).resolve_right consistent
  have tape : (play send coins.rounds).map Prod.snd = coins.rounds :=
    playFrom_coins send [] coins.rounds
  dsimp only [prove]
  refine ⟨lift, nonempty, tape, rfl, rfl, honest_openings r model coins route runs, ?_⟩
  intro i hi
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (runs i hi)
  change TileExact r model i.val ((compute r model i.val).getD default)
  rw [ha, Option.getD_some]
  exact compute_sound r model i.val a ha

/-- Honest execution succeeds for every tape of the prescribed length
and any salts, within the scheduled opening codec's dimension bound. -/
theorem verify_complete (r : Request) (model : Bank) (coins : Coins)
    (salts : Scaled384.SaltSource)
    (nonempty : 0 < r.xs.size)
    (route : checkTopK r.scores r.mask r.pivot r.k = true)
    (runs : ∀ i ∈ r.ids, (compute r model i.val).isSome = true)
    (len : coins.rounds.length = (layout r).ambientVars)
    (lo : 0 < (layout r).ambientVars) (hi : (layout r).ambientVars ≤ 18) :
    verify r (modelTree r model).root coins (prove r model coins salts) = true := by
  let t := runTrace r model
  let G := packed r t
  let cs := claims r t coins
  let send := honest F G (mosaicBatchEqWeight F (layout r) cs)
  let z := point F (m := (layout r).ambientVars) (play send coins.rounds)
  have sem := honest_exact r model coins salts nonempty route runs
  have valid : BatchExact (layout r) G cs := sem.openings
  have tape : (play send coins.rounds).map Prod.snd = coins.rounds := sem.tape
  have auth := SteinerBatch.check_pack (height r) (modelLeaf r model) (addresses r) (addresses_fit r)
  have batch := verifyBatch_complete (layout r) G cs valid coins.rounds len
  have whir := verifyMosaicOpening384_complete G salts z lo hi
  dsimp only [verify, prove]
  simp only [Bool.and_eq_true, digest384Eq_eq_true_iff, decide_eq_true_eq]
  exact ⟨nonempty, route, auth, tape, True.intro, batch, whir⟩

/-- Exact receipts carry the executor's own result on every active tile. -/
theorem Exact.result_eq_compute {r : Request} {model : Bank} {coins : Coins} {p : Receipt}
    (h : Exact r model coins p) (i : Fin r.scores.size) (hi : i ∈ r.ids) (a : Result)
    (run : compute r model i.val = some a) : p.result i.val = a :=
  (h.tiles i hi).unique (compute_sound r model i.val a run)

/-- Two exact receipts agree on every active tile, for any two coin tapes. -/
theorem Exact.results_unique {r : Request} {model : Bank} {c d : Coins} {p q : Receipt}
    (hp : Exact r model c p) (hq : Exact r model d q) (i : Fin r.scores.size) (hi : i ∈ r.ids) :
    p.result i.val = q.result i.val :=
  (hp.tiles i hi).unique (hq.tiles i hi)

/-- An accepted receipt which changes an output bit, the contraction or a
cotangent lane of an active tile exhibits a model collision, a batching or
round event, or an event of the scheduled opening. -/
theorem catgradMosaic_tamper_rejected (r : Request) (model : Bank)
    (coins : Coins) (p : Receipt) (decode : Scaled384.Decoder)
    (decodeSalt : Nat → Digest384 → Nat → Digest384)
    (i : Fin r.scores.size) (hi : i ∈ r.ids) (a : Result)
    (run : compute r model i.val = some a) (changed : p.result i.val ≠ a)
    (ok : verify r (modelTree r model).root coins p = true) :
    let G := packed r p.toTrace
    let z := point F (m := (layout r).ambientVars) p.tr
    ModelCollision r model p.bank ∨
      BatchError (layout r) G (claims r p.toTrace coins) p.tr ∨
      MosaicOpeningEvent false p.raw G p.salt z p.value decode decodeSalt ∨
      MosaicOpeningEvent true p.raw G p.salt z p.value decode decodeSalt := by
  intro G z
  rcases catgradMosaic_forward_and_pullback_sound r model coins p decode decodeSalt ok with
    exact | event
  · exact absurd (exact.result_eq_compute i hi a run) changed
  · exact event

/-- `verify` does not read unselected experts: changing `p.bank` or `p.result` outside `r.ids`
(to NaN scales or anything else) does not change its answer. -/
theorem verify_active_only (r : Request) (root : Hash256) (coins : Coins) (p q : Receipt)
    (hOpen : p.opening = q.opening) (hCom : p.commitment = q.commitment)
    (hSalt : p.salt = q.salt) (hTr : p.tr = q.tr) (hVal : p.value = q.value) (hRaw : p.raw = q.raw)
    (same : ∀ i ∈ r.ids, weights r p.bank i.val = weights r q.bank i.val ∧
      p.result i.val = q.result i.val) :
    verify r root coins p = verify r root coins q := by
  have hModel := checkModel_active_only r root p.bank q.bank p.opening (fun i hi => (same i hi).1)
  have hPack := packed_active_only r p.toTrace q.toTrace same
  have hClaims := claims_active_only r p.toTrace q.toTrace coins same
  unfold verify
  rw [hModel, hOpen, hCom, hSalt, hTr, hVal, hRaw, hPack, hClaims]

/-- If an activation block or a block of an active expert in `model` has the `E8M0` NaN scale
`255`, no receipt is `Exact`, and any accepted receipt exhibits a `ModelCollision`, a `BatchError`
or a `MosaicOpeningEvent`. -/
theorem catgradMosaic_active_nan_rejected (r : Request) (model : Bank)
    (coins : Coins) (p : Receipt) (decode : Scaled384.Decoder)
    (decodeSalt : Nat → Digest384 → Nat → Digest384)
    (nan : (∃ x ∈ r.xs, x.scale = 255) ∨
      (∃ i ∈ r.ids, ∃ j : Fin r.xs.size, (model (i.val * r.xs.size + j.val)).scale = 255)) :
    ¬ Exact r model coins p ∧
    (verify r (modelTree r model).root coins p = true →
      let G := packed r p.toTrace
      let z := point F (m := (layout r).ambientVars) p.tr
      ModelCollision r model p.bank ∨
        BatchError (layout r) G (claims r p.toTrace coins) p.tr ∨
        MosaicOpeningEvent false p.raw G p.salt z p.value decode decodeSalt ∨
        MosaicOpeningEvent true p.raw G p.salt z p.value decode decodeSalt) := by
  have hNotExact : ¬ Exact r model coins p := by
    intro hEx
    rcases nan with ⟨x, hx, hNan⟩ | ⟨i, hi, j, hNan⟩
    · have hCount : r.ids.length = r.k := hEx.mosaic.route.count
      have hPos : 0 < r.ids.length := by
        rw [hCount]; exact hEx.mosaic.route.positive
      let i0 := r.ids[0]'hPos
      have hNoNan := (hEx.tiles i0 (List.getElem_mem hPos)).no_nan_scales
      exact hNoNan.1 x hx hNan
    · exact (hEx.tiles i hi).no_nan_scales.2 j hNan
  refine ⟨hNotExact, fun ok => ?_⟩
  rcases catgradMosaic_forward_and_pullback_sound r model coins p decode decodeSalt ok with
    exact | event
  · exact False.elim (hNotExact exact)
  · exact event

open Aurora.Proof.MoeFold

/-- Apply the caller's output coterm to the active, unrounded contractions.
The same coterm seeds the reverse pass. -/
@[expose] def objective (r : Request) (t : Trace) : Int :=
  moeActiveSum intRingModel (fun i => r.seed i.val) (fun i => (t.result i.val).pull.value) r.ids

/-- Cotangents from the expert branches add at the shared token. -/
@[expose] def tokenGradient (r : Request) (t : Trace) : Array Int :=
  Array.ofFn fun j : Fin (r.xs.size * 32) =>
    moeActiveSum intRingModel (fun _ => 1)
      (fun i => (t.result i.val).pull.gradX.getD j.val 0) r.ids

/-- A dense specification of the same scalar and of every input
cotangent, in terms of the model alone. Unselected rows can even
contain an invalid scale. -/
theorem Exact.merge {r : Request} {model : Bank} {coins : Coins} {p : Receipt}
    (h : Exact r model coins p) :
    let gate := fun i : Fin r.scores.size =>
      if (stableTopK r.scores r.k).getD i.val false then r.seed i.val else 0
    objective r p.toTrace = moeFullSum intRingModel gate
      (fun i => exactDyadicDotVal r.xs (weights r model i.val)) ∧
    ∀ j : Fin (r.xs.size * 32),
      (tokenGradient r p.toTrace)[j.val]? = some (moeFullSum intRingModel gate
        (fun i => (mxLanes (weights r model i.val)).toArray.getD j.val 0)) := by
  intro gate
  have reduce := h.mosaic.route.merge intRingModel (fun i => r.seed i.val)
  constructor
  · refine Eq.trans ?_ (reduce _ r.ids (.refl _))
    apply sparseMoe_inactive_zero_reads
    intro i hi
    have dot := (h.tiles i hi).raw
    unfold exactDyadicDot at dot
    split at dot
    · exact (Option.some.inj dot).symm
    · contradiction
  · intro j
    rw [tokenGradient, Array.getElem?_ofFn, dite_eq_left j.isLt]
    apply congrArg some
    refine Eq.trans ?_ (reduce _ r.ids (.refl _))
    suffices ∀ ids : List (Fin r.scores.size), (∀ i ∈ ids, i ∈ r.ids) →
        moeActiveSum intRingModel (fun _ => 1) (fun i => (p.result i.val).pull.gradX.getD j.val 0) ids =
        moeActiveSum intRingModel (fun i => r.seed i.val)
          (fun i => (mxLanes (weights r model i.val)).toArray.getD j.val 0) ids
        from this _ (fun _ hi => hi)
    intro ids
    induction ids with
    | nil => intro _; rfl
    | cons i ids ih =>
      intro sub
      have hi := sub i List.mem_cons_self
      have fit : j.val < (mxLanes (weights r model i.val)).toArray.size := by
        simp only [List.size_toArray, length_mxLanes, weights, Array.size_ofFn]
        exact j.isLt
      rw [moeActiveSum, moeActiveSum, ih (fun a ha => sub a (List.mem_cons_of_mem _ ha)),
        (h.tiles i hi).gradX]
      change 1 * _ + _ = r.seed i.val * _ + _
      rw [Int.one_mul, Array.getD_eq_getD_getElem?, Array.getElem?_map,
        Array.getElem?_eq_getElem fit, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem fit]
      rfl

/-- The second use of Catgrad is over the proof field itself. Differentiate
the actual batching functional, with its public coefficients, with respect
to the opened field words. Signed MX arithmetic stays in the integer graph. -/
@[expose] def batchValues (L : MosaicSubcubeLayout) (cs : List (MosaicSegmentClaim GF192Word)) :=
  cs.map fun c => if L.segments[c.segIdx]?.isSome then c.value else gf192Zero

@[expose] def batchPullback (tile : Nat) (L : MosaicSubcubeLayout)
    (cs : List (MosaicSegmentClaim GF192Word)) : Option (DotPullback GF192Word) :=
  tiledDot F tile (batchValues L cs).toArray (cs.map (·.alpha)).toArray gf192One

theorem batchPullback_sound (tile : Nat) (L : MosaicSubcubeLayout)
    (cs : List (MosaicSegmentClaim GF192Word)) (out : DotPullback GF192Word)
    (ok : batchPullback tile L cs = some out) :
    out.value = batchMosaicTarget F L cs ∧ out.gradX = (cs.map (·.alpha)).toArray ∧
      out.gradW = (batchValues L cs).toArray := by
  obtain ⟨val, adj⟩ := tiledDot_sound F _ _ _ _ _ ok
  obtain ⟨gx, gw⟩ := DotAdjoint.gradients F adj
  have scale (xs : Array GF192Word) : xs.map (gf192RingModel.mul gf192One) = xs := by
    have e : gf192RingModel.mul gf192One = id := funext gf192RingModel.one_mul
    rw [e, Array.map_id]
  refine ⟨val.trans ?_, gx.trans (scale _), gw.trans (scale _)⟩
  rw [List.toList_toArray, List.toList_toArray]
  clear ok val adj gx gw
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change gf192RingModel.add
      (gf192RingModel.mul (if L.segments[c.segIdx]?.isSome then c.value else gf192Zero) c.alpha)
      (OpenHypergraph.hgDot F (batchValues L cs) (cs.map (·.alpha))) = _
    rw [ih, batchMosaicTarget]
    cases L.segments[c.segIdx]? with
    | some _ => rw [gf192RingModel.mul_comm]; rfl
    | none => exact (congrArg (fun z => gf192RingModel.add z (batchMosaicTarget F L cs))
        (gf192RingModel.zero_mul c.alpha)).trans (gf192RingModel.zero_add _)

namespace Fixture

open Aurora.Proof.OcpMxfp4AndTopK Aurora.Proof.SableMoeBlock
open Aurora.Exec.FieldsSoA Aurora.Proof.MosaicHolography

/-- The low nibble comes first. The final two lanes put both results at
BF16 midpoints, with opposite parities at the lower magnitude endpoint. -/
@[expose] def block (body last scale : UInt8) : OcpMxBlock17 :=
  ⟨Vector.ofFn (fun j => if j.val = 15 then last else body), scale⟩

@[expose] def activation : OcpMxBlock17 := block 0xf7 0xb1 128

@[expose] def weight : Bank := fun id =>
  if id = 3 then block 0xb2 0x11 126
  else if id = 11 then block 0x3a 0x11 127
  else uniformBlock (UInt8.ofNat (id + 1)) 127

/-- Expert 11 wins. Expert 3 wins the tie against 14 at the cutoff. -/
@[expose] def req : Request where
  scores := #[0, -8, 3, 9, -1, 2, -3, 6, 0, 8, 4, 12, -2, 7, 9, 1]
  mask := #[false, false, false, true, false, false, false, false,
    false, false, false, true, false, false, false, false]
  pivot := 3
  k := 2
  tile := 8
  xs := #[activation]
  seed := fun i => if i = 3 then 3 else -5

@[expose] def wrongTie : Request :=
  { req with
    mask := #[false, false, false, false, false, false, false, false,
      false, false, false, true, false, false, true, false]
    pivot := 14 }

/-- A dense comparison on the same input tile and the same model. -/
@[expose] def dense : Request :=
  { req with mask := Array.replicate 16 true, pivot := 1, k := 16 }

/-- Fixed non-Boolean test points for repeatable execution. -/
@[expose] def coins : Coins where
  alpha := fun i => ⟨UInt64.ofNat (2*i+3), UInt64.ofNat (i+7), 11⟩
  rounds := (List.range (layout req).ambientVars).map fun i =>
    ⟨UInt64.ofNat (3*i+17), UInt64.ofNat (5*i+19), UInt64.ofNat (7*i+23)⟩

theorem route_checked :
    checkTopK req.scores req.mask req.pivot req.k = true ∧
    (selected req.scores.size req.mask).map Fin.val = [3, 11] ∧
    checkTopK wrongTie.scores wrongTie.mask wrongTie.pivot wrongTie.k = false ∧
    checkTopK dense.scores dense.mask dense.pivot dense.k = true := by decide

theorem table_dimensions :
    checkDisjointMosaic (layout req) = true ∧
    (layout req).segments.size = 2 ∧ (layout dense).segments.size = 16 ∧
    2 ^ (layout req).ambientVars = 8 ∧ 2 ^ (layout dense).ambientVars = 64 ∧
    coins.rounds.length = (layout req).ambientVars := by decide

set_option exponentiation.threshold 576 in
set_option maxRecDepth 2048 in
/-- 898/4 rounds to 224, while −902/2 rounds to −452. -/
theorem forward_midpoints :
    dot32Unscaled activation (weight 3) = 898 ∧
    dot32Unscaled activation (weight 11) = -902 ∧
    dotWithFallback req.xs #[weight 3] = some 0x4360 ∧
    dotWithFallback req.xs #[weight 11] = some 0xc3e2 := by
  simp only [dotWithFallback_eq_roundRef, exactDyadicDot, validBlocks,
    ← Array.all_toList, exactDyadicDotVal, products, alignedSum,
    ← Array.foldl_toList, Array.toList_zipWith]
  decide

/-- Model bank identical to `weight` on active experts `[3, 11]` while every unselected expert
carries an `E8M0` NaN scale (`255`). -/
@[expose] def weightWithInactiveNan : Bank := fun id =>
  if id = 3 then block 0xb2 0x11 126
  else if id = 11 then block 0x3a 0x11 127
  else uniformBlock 0 255

/-- On the fixture: a bank of NaN-scaled blocks makes an active tile fail, a NaN block on an
unselected expert makes that expert's own tile fail, and the claims the verifier builds are in
bounds. -/
theorem nan_rejection_witness :
    compute req (fun _ => uniformBlock 0 255) 3 = none ∧
    compute req weightWithInactiveNan 1 = none ∧
    BatchClaimsInBounds (layout req) (claims req (runTrace req weight) coins) := by
  have hCount : req.ids.length = req.k := (routing_exact _ _ _ _ route_checked.1).count
  exact ⟨compute_rejects_nan_or_zero_tile req _ 3 (.inr (.inr ⟨⟨0, by decide⟩, rfl⟩)),
    compute_rejects_nan_or_zero_tile req _ 1 (.inr (.inr ⟨⟨0, by decide⟩, rfl⟩)),
    claims_inBounds req (runTrace req weight) coins hCount⟩

end Fixture

/-! ## Prefix-free Fiat–Shamir `CircuitFS` verifier and prover

Derives all batching scalars and causal round-by-round sumcheck challenges deterministically
from a single length-delimited `CircuitFS.step` sponge seed over the routing configuration,
model commitment, active expert weights/results/cotangents, and Mosaic polynomial commitment.
-/

section FiatShamir

open Aurora.Exec
open Aurora.Exec.JaggedOpening (natWords natWords_append_inj nextRound sendRounds)

@[expose] def catgradFsDomain : UInt64 := 0x434154474d584650
@[expose] def catgradFsAlphaDomain : UInt64 := 0x43415447414c5048

/-- Prefix-free encoding of an arbitrary-precision signed integer: sign bit word followed by
prefix-free 63-bit magnitude chunks. -/
@[expose] def intWords (z : Int) : List UInt64 :=
  (if z < 0 then (1 : UInt64) else 0) :: natWords z.natAbs

@[expose] def blockWords (b : OcpMxBlock17) : List UInt64 :=
  Scaled.limbs (blockWord b)

@[expose] def resultWords (res : Result) : List UInt64 :=
  natWords res.bits.toNat ++
  intWords res.pull.value ++
  natWords res.pull.gradX.size ++ res.pull.gradX.toList.flatMap intWords ++
  natWords res.pull.gradW.size ++ res.pull.gradW.toList.flatMap intWords

/-- Canonical prefix-free Fiat–Shamir statement/header frame absorbing:
- routing dimensions, scores, mask, pivot, `k`, tile width;
- activation blocks `r.xs`;
- model commitment `modelRoot`;
- active Top-`k` expert indices, cotangent seeds, active weight blocks, and claimed tile results;
- Mosaic polynomial commitment `commitment`. -/
@[expose] def catgradFsFrame (r : Request) (modelRoot : Hash256) (t : Trace)
    (commitment : Digest384) : List UInt64 :=
  natWords r.scores.size ++ r.scores.toList.flatMap intWords ++
  natWords r.mask.size ++ r.mask.toList.map (fun b => if b then (1 : UInt64) else 0) ++
  natWords r.pivot ++ natWords r.k ++ natWords r.tile ++
  natWords r.xs.size ++ r.xs.toList.flatMap blockWords ++
  [modelRoot.w0, modelRoot.w1, modelRoot.w2, modelRoot.w3] ++
  natWords r.ids.length ++
  (r.ids.flatMap fun i =>
    natWords i.val ++ intWords (r.seed i.val) ++
    (weights r t.bank i.val).toList.flatMap blockWords ++
    resultWords (t.result i.val)) ++
  CircuitFS.words commitment

private theorem intWords_append_inj (a b : Int) (xs ys : List UInt64)
    (h : intWords a ++ xs = intWords b ++ ys) : a = b ∧ xs = ys := by
  simp only [intWords, List.cons_append, List.cons.injEq] at h
  obtain ⟨hSign, hRest⟩ := h
  obtain ⟨hAbs, hTail⟩ := natWords_append_inj a.natAbs b.natAbs xs ys hRest
  have hEq : a = b := by
    by_cases ha : a < 0 <;> by_cases hb : b < 0
    · omega
    · simp [ha, hb] at hSign
    · simp [ha, hb] at hSign
    · omega
  exact ⟨hEq, hTail⟩

private theorem limbs_append_inj (a b : GF192Word) (xs ys : List UInt64)
    (h : Scaled.limbs a ++ xs = Scaled.limbs b ++ ys) : a = b ∧ xs = ys := by
  rcases a with ⟨a0, a1, a2⟩
  rcases b with ⟨b0, b1, b2⟩
  simp only [Scaled.limbs, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

private theorem blockWords_append_inj (a b : OcpMxBlock17) (xs ys : List UInt64)
    (h : blockWords a ++ xs = blockWords b ++ ys) : a = b ∧ xs = ys := by
  obtain ⟨hw, hTail⟩ := limbs_append_inj (blockWord a) (blockWord b) xs ys h
  exact ⟨(blockWord_injective a b).mp hw, hTail⟩

private theorem flatMap_append_inj {α : Type} (f : α → List UInt64)
    (inj : ∀ a b xs ys, f a ++ xs = f b ++ ys → a = b ∧ xs = ys) :
    ∀ (as bs : List α) (xs ys : List UInt64), as.length = bs.length →
      as.flatMap f ++ xs = bs.flatMap f ++ ys → as = bs ∧ xs = ys
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, len, _ => by simp at len
  | _ :: _, [], _, _, len, _ => by simp at len
  | a :: as, b :: bs, xs, ys, len, h => by
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc] at h
    obtain ⟨head, tail⟩ := inj a b _ _ h
    obtain ⟨rest, out⟩ := flatMap_append_inj f inj as bs xs ys (Nat.succ.inj len) tail
    exact ⟨by rw [head, rest], out⟩

private theorem boolWords_append_inj :
    ∀ (as bs : List Bool) (xs ys : List UInt64), as.length = bs.length →
      as.map (fun b => if b then (1 : UInt64) else 0) ++ xs =
      bs.map (fun b => if b then (1 : UInt64) else 0) ++ ys → as = bs ∧ xs = ys
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, len, _ => by simp at len
  | _ :: _, [], _, _, len, _ => by simp at len
  | a :: as, b :: bs, xs, ys, len, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    have hab : a = b := by cases a <;> cases b <;> first | rfl | simp at h
    obtain ⟨rest, out⟩ := boolWords_append_inj as bs xs ys (Nat.succ.inj len) h.2
    exact ⟨by rw [hab, rest], out⟩

private theorem resultWords_append_inj (a b : Result) (xs ys : List UInt64)
    (h : resultWords a ++ xs = resultWords b ++ ys) : a = b ∧ xs = ys := by
  rcases a with ⟨abits, ⟨aval, agx, agw⟩⟩
  rcases b with ⟨bbits, ⟨bval, bgx, bgw⟩⟩
  simp only [resultWords, List.append_assoc] at h
  obtain ⟨hBitsNat, h⟩ := natWords_append_inj _ _ _ _ h
  obtain ⟨hVal, h⟩ := intWords_append_inj _ _ _ _ h
  obtain ⟨hGxSz, h⟩ := natWords_append_inj _ _ _ _ h
  obtain ⟨hGxList, h⟩ := flatMap_append_inj intWords intWords_append_inj agx.toList bgx.toList _ _
    (by rw [Array.length_toList, Array.length_toList]; exact hGxSz) h
  obtain ⟨hGwSz, h⟩ := natWords_append_inj _ _ _ _ h
  obtain ⟨hGwList, hRest⟩ := flatMap_append_inj intWords intWords_append_inj agw.toList bgw.toList _ _
    (by rw [Array.length_toList, Array.length_toList]; exact hGwSz) h
  have hBits : abits = bbits := by
    cases abits with
    | ofBitVec av =>
      cases bbits with
      | ofBitVec bv =>
        congr 1
        exact BitVec.eq_of_toNat_eq hBitsNat
  have hGx : agx = bgx := Array.toList_inj.mp hGxList
  have hGw : agw = bgw := Array.toList_inj.mp hGwList
  subst hBits hVal hGx hGw
  exact ⟨rfl, hRest⟩

private theorem digestWords_eq_iff (a b : Digest384)
    (h : CircuitFS.words a = CircuitFS.words b) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5⟩
  simp only [CircuitFS.words, List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

private theorem list_flatMap_congr {α β : Type} {f g : α → List β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      list_flatMap_congr (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem activeEntry_append_inj {k : Nat}
    (a b : Nat × Int × List OcpMxBlock17 × Result)
    (ha : a.2.2.1.length = k) (hb : b.2.2.1.length = k)
    (xs ys : List UInt64)
    (h : (natWords a.1 ++ intWords a.2.1 ++ a.2.2.1.flatMap blockWords ++ resultWords a.2.2.2) ++ xs =
         (natWords b.1 ++ intWords b.2.1 ++ b.2.2.1.flatMap blockWords ++ resultWords b.2.2.2) ++ ys) :
    a = b ∧ xs = ys := by
  rcases a with ⟨ai, aseed, aw, ares⟩
  rcases b with ⟨bi, bseed, bw, bres⟩
  dsimp only at ha hb h
  simp only [List.append_assoc] at h
  obtain ⟨hi, h⟩ := natWords_append_inj _ _ _ _ h
  obtain ⟨hseed, h⟩ := intWords_append_inj _ _ _ _ h
  obtain ⟨hw, h⟩ := flatMap_append_inj blockWords blockWords_append_inj aw bw _ _ (ha.trans hb.symm) h
  obtain ⟨hres, hRest⟩ := resultWords_append_inj ares bres xs ys h
  subst hi hseed hw hres
  exact ⟨rfl, hRest⟩

/-- Full injectivity of `catgradFsFrame`: equal frame word lists force identical routing config
(`scores`, `mask`, `pivot`, `k`, `tile`, `xs`), `modelRoot`, active expert indices, active seeds,
active weights, claimed active-tile results, and Mosaic `commitment`. -/
theorem catgradFsFrame_injective (r₁ r₂ : Request) (root₁ root₂ : Hash256)
    (t₁ t₂ : Trace) (com₁ com₂ : Digest384)
    (h : catgradFsFrame r₁ root₁ t₁ com₁ = catgradFsFrame r₂ root₂ t₂ com₂) :
    r₁.scores = r₂.scores ∧ r₁.mask = r₂.mask ∧ r₁.pivot = r₂.pivot ∧
    r₁.k = r₂.k ∧ r₁.tile = r₂.tile ∧ r₁.xs = r₂.xs ∧
    root₁ = root₂ ∧ com₁ = com₂ ∧
    r₁.ids.map Fin.val = r₂.ids.map Fin.val ∧
    (∀ i ∈ r₁.ids,
      r₁.seed i.val = r₂.seed i.val ∧
      weights r₁ t₁.bank i.val = weights r₂ t₂.bank i.val ∧
      t₁.result i.val = t₂.result i.val) := by
  have hRaw := h
  simp only [catgradFsFrame, List.append_assoc, List.cons_append, List.nil_append] at hRaw
  obtain ⟨hScoresSz, hRaw⟩ := natWords_append_inj _ _ _ _ hRaw
  obtain ⟨hScoresList, hRaw⟩ := flatMap_append_inj intWords intWords_append_inj
    r₁.scores.toList r₂.scores.toList _ _
    (by rw [Array.length_toList, Array.length_toList]; exact hScoresSz) hRaw
  have hScores : r₁.scores = r₂.scores := Array.toList_inj.mp hScoresList
  obtain ⟨hMaskSz, hRaw⟩ := natWords_append_inj _ _ _ _ hRaw
  obtain ⟨hMaskList, hRaw⟩ := boolWords_append_inj r₁.mask.toList r₂.mask.toList _ _
    (by rw [Array.length_toList, Array.length_toList]; exact hMaskSz) hRaw
  have hMask : r₁.mask = r₂.mask := Array.toList_inj.mp hMaskList
  obtain ⟨hPivot, hRaw⟩ := natWords_append_inj _ _ _ _ hRaw
  obtain ⟨hK, hRaw⟩ := natWords_append_inj _ _ _ _ hRaw
  obtain ⟨hTile, hRaw⟩ := natWords_append_inj _ _ _ _ hRaw
  obtain ⟨hXsSz, hRaw⟩ := natWords_append_inj _ _ _ _ hRaw
  obtain ⟨hXsList, hRaw⟩ := flatMap_append_inj blockWords blockWords_append_inj
    r₁.xs.toList r₂.xs.toList _ _
    (by rw [Array.length_toList, Array.length_toList]; exact hXsSz) hRaw
  have hXs : r₁.xs = r₂.xs := Array.toList_inj.mp hXsList
  simp only [List.cons.injEq] at hRaw
  obtain ⟨hw0, hw1, hw2, hw3, hRaw⟩ := hRaw
  have hRoot : root₁ = root₂ := by
    cases root₁; cases root₂
    simp only [Hash256.mk.injEq]
    exact ⟨hw0, hw1, hw2, hw3⟩
  obtain ⟨hIdsLen, hRaw⟩ := natWords_append_inj _ _ _ _ hRaw
  let encodeEntry (r : Request) (t : Trace) (i : Fin r.scores.size) :
      Nat × Int × List OcpMxBlock17 × Result :=
    (i.val, r.seed i.val, (weights r t.bank i.val).toList, t.result i.val)
  let entryWords (e : Nat × Int × List OcpMxBlock17 × Result) : List UInt64 :=
    natWords e.1 ++ intWords e.2.1 ++ e.2.2.1.flatMap blockWords ++ resultWords e.2.2.2
  have hFlatMapEq (r : Request) (t : Trace) :
      (r.ids.flatMap fun i =>
        natWords i.val ++ (intWords (r.seed i.val) ++
          ((weights r t.bank i.val).toList.flatMap blockWords ++
            resultWords (t.result i.val)))) =
      (r.ids.map (encodeEntry r t)).flatMap entryWords := by
    rw [List.flatMap_map]
    apply list_flatMap_congr
    intro i _
    simp only [encodeEntry, entryWords, List.append_assoc]
  rw [hFlatMapEq r₁ t₁, hFlatMapEq r₂ t₂] at hRaw
  have hEntriesEq :
      ∀ (as bs : List (Nat × Int × List OcpMxBlock17 × Result)) (xs ys : List UInt64),
        as.length = bs.length →
        (∀ a ∈ as, a.2.2.1.length = r₁.xs.size) →
        (∀ b ∈ bs, b.2.2.1.length = r₁.xs.size) →
        as.flatMap entryWords ++ xs = bs.flatMap entryWords ++ ys →
        as = bs ∧ xs = ys := by
    intro as
    induction as with
    | nil =>
      intro bs xs ys hLen _ _ hEq
      cases bs with
      | nil => exact ⟨rfl, hEq⟩
      | cons _ _ => simp at hLen
    | cons a as ih =>
      intro bs xs ys hLen ha hb hEq
      cases bs with
      | nil => simp at hLen
      | cons b bs =>
        rw [List.flatMap_cons, List.flatMap_cons,
          List.append_assoc (entryWords a), List.append_assoc (entryWords b)] at hEq
        obtain ⟨hHead, hTail⟩ := activeEntry_append_inj a b
          (ha a List.mem_cons_self) (hb b List.mem_cons_self) _ _ hEq
        obtain ⟨hRest, hOut⟩ := ih bs xs ys (Nat.succ.inj hLen)
          (fun x hx => ha x (List.mem_cons_of_mem _ hx))
          (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hTail
        exact ⟨by rw [hHead, hRest], hOut⟩
  obtain ⟨hEntries, hComWords⟩ := hEntriesEq
    (r₁.ids.map (encodeEntry r₁ t₁)) (r₂.ids.map (encodeEntry r₂ t₂))
    (CircuitFS.words com₁) (CircuitFS.words com₂)
    (by rw [List.length_map, List.length_map]; exact hIdsLen)
    (by
      intro a ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      simp [encodeEntry, weights])
    (by
      intro b hb
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      simp [encodeEntry, weights, hXs])
    hRaw
  have hCom : com₁ = com₂ := digestWords_eq_iff com₁ com₂ hComWords
  have hIdsVal : r₁.ids.map Fin.val = r₂.ids.map Fin.val := by
    have hFst := congrArg (List.map Prod.fst) hEntries
    simpa [List.map_map, Function.comp_def, encodeEntry] using hFst
  refine ⟨hScores, hMask, hPivot, hK, hTile, hXs, hRoot, hCom, hIdsVal, ?_⟩
  intro i hi
  obtain ⟨idx, hIdx, rfl⟩ := List.mem_iff_getElem.mp hi
  have hIdx₂ : idx < r₂.ids.length := hIdsLen ▸ hIdx
  have hAt := congrArg (fun l => l[idx]?) hEntries
  simp only [List.getElem?_map, List.getElem?_eq_getElem hIdx, List.getElem?_eq_getElem hIdx₂,
    Option.map_some, Option.some.injEq, encodeEntry, Prod.mk.injEq] at hAt
  obtain ⟨hValEq, hSeedEq, hWList, hResEq⟩ := hAt
  rw [← hValEq] at hSeedEq hWList hResEq
  exact ⟨hSeedEq, Array.toList_inj.mp hWList, hResEq⟩

/-- `catgradFsFrame` reads only active experts `r.ids`: mutating unselected experts in `t.bank`
or `t.result` leaves the Fiat–Shamir frame identically unchanged. -/
theorem catgradFsFrame_active_only (r : Request) (root : Hash256) (t u : Trace)
    (com : Digest384)
    (same : ∀ i ∈ r.ids, weights r t.bank i.val = weights r u.bank i.val ∧
      t.result i.val = u.result i.val) :
    catgradFsFrame r root t com = catgradFsFrame r root u com := by
  unfold catgradFsFrame
  congr 1
  congr 1
  apply list_flatMap_congr
  intro i hi
  rw [(same i hi).1, (same i hi).2]

@[expose] def catgradFsSeed (r : Request) (modelRoot : Hash256) (t : Trace)
    (commitment : Digest384) : Digest384 :=
  CircuitFS.step default catgradFsDomain (catgradFsFrame r modelRoot t commitment)

/-- Equal Fiat–Shamir seeds force identical statement/header parameters, active weights/results,
and commitment, unless `CircuitFS.step` collided on two distinct frames. -/
theorem catgradFsSeed_binding (r₁ r₂ : Request) (root₁ root₂ : Hash256)
    (t₁ t₂ : Trace) (com₁ com₂ : Digest384)
    (h : catgradFsSeed r₁ root₁ t₁ com₁ = catgradFsSeed r₂ root₂ t₂ com₂) :
    (r₁.scores = r₂.scores ∧ r₁.mask = r₂.mask ∧ r₁.pivot = r₂.pivot ∧
      r₁.k = r₂.k ∧ r₁.tile = r₂.tile ∧ r₁.xs = r₂.xs ∧
      root₁ = root₂ ∧ com₁ = com₂ ∧
      r₁.ids.map Fin.val = r₂.ids.map Fin.val ∧
      (∀ i ∈ r₁.ids,
        r₁.seed i.val = r₂.seed i.val ∧
        weights r₁ t₁.bank i.val = weights r₂ t₂.bank i.val ∧
        t₁.result i.val = t₂.result i.val)) ∨
    (catgradFsFrame r₁ root₁ t₁ com₁ ≠ catgradFsFrame r₂ root₂ t₂ com₂ ∧
      CircuitFS.step default catgradFsDomain (catgradFsFrame r₁ root₁ t₁ com₁) =
        CircuitFS.step default catgradFsDomain (catgradFsFrame r₂ root₂ t₂ com₂)) := by
  by_cases hEq : catgradFsFrame r₁ root₁ t₁ com₁ = catgradFsFrame r₂ root₂ t₂ com₂
  · exact .inl (catgradFsFrame_injective r₁ r₂ root₁ root₂ t₁ t₂ com₁ com₂ hEq)
  · exact .inr ⟨hEq, h⟩

@[expose] def catgradFsAlpha (seed : Digest384) (i : Nat) : GF192Word :=
  CircuitFS.sample (CircuitFS.step seed catgradFsAlphaDomain (natWords i))

/-- Derive all batching scalars and causal round-by-round sumcheck challenges from
`CircuitFS.step default 0x434154474d584650 (catgradFsFrame ...)`, absorbing each prover round
message before squeezing its round challenge via `JaggedOpening.replay`. -/
@[expose] def deriveCatgradCoinsFS384 (r : Request) (modelRoot : Hash256) (t : Trace)
    (commitment : Digest384) (msgs : List (GF192Word × GF192Word)) : Coins :=
  let seed := catgradFsSeed r modelRoot t commitment
  { alpha := catgradFsAlpha seed
    rounds := (JaggedOpening.replay seed msgs).map Prod.snd }

/-- Non-interactive Fiat–Shamir prover taking zero caller-supplied `Coins`. -/
@[expose] def proveCatgradFS384 (r : Request) (b : Bank)
    (salts : Scaled384.SaltSource) : Receipt :=
  let t := runTrace r b
  let G := packed r t
  let com := commitMosaic384 G (salts 0)
  let seed := catgradFsSeed r (modelTree r b).root t com
  let cs := claims r t ⟨catgradFsAlpha seed, []⟩
  let send := honest F G (mosaicBatchEqWeight F (layout r) cs)
  let ms := sendRounds send (layout r).ambientVars seed []
  let tr := JaggedOpening.replay seed ms
  let z := point F (m := (layout r).ambientVars) tr
  { toTrace := t
    opening := SteinerBatch.pack (modelTree r b) (addresses r)
    commitment := com
    salt := salts 0
    tr := tr
    value := mle F G z
    raw := proveMosaicOpening384 G salts z }

/-- Non-interactive Fiat–Shamir verifier taking zero caller-supplied `Coins`. -/
@[expose] def verifyCatgradFS384 (r : Request) (root : Hash256) (p : Receipt) : Bool :=
  verify r root (deriveCatgradCoinsFS384 r root p.toTrace p.commitment (p.tr.map Prod.fst)) p

private theorem replay_map_fst (seed : Digest384) (ms : List (GF192Word × GF192Word)) :
    (JaggedOpening.replay seed ms).map Prod.fst = ms := by
  induction ms generalizing seed with
  | nil => rfl
  | cons m ms ih =>
    simp only [JaggedOpening.replay, List.map_cons, ih]

private theorem replay_send_eq (send : Transcript GF192Word → GF192Word × GF192Word)
    (n : Nat) (seed : Digest384) (p : Transcript GF192Word) :
    let tr := JaggedOpening.replay seed (sendRounds send n seed p)
    tr.length = n ∧ playFrom send p (tr.map Prod.snd) = p ++ tr := by
  induction n generalizing seed p with
  | zero =>
    simp only [sendRounds, JaggedOpening.replay, List.length_nil, List.map_nil, playFrom_nil,
      List.append_nil, and_self]
  | succ n ih =>
    obtain ⟨len, eq⟩ := ih (nextRound seed (send p))
      (p ++ [(send p, CircuitFS.sample (nextRound seed (send p)))])
    simp only [sendRounds, JaggedOpening.replay, List.length_cons, len, List.map_cons, playFrom_cons,
      eq, List.append_assoc, List.cons_append, List.nil_append, and_self]

private theorem claims_eq_of_alpha (r : Request) (t : Trace) (c₁ c₂ : Coins)
    (h : c₁.alpha = c₂.alpha) : claims r t c₁ = claims r t c₂ := by
  unfold claims slotClaims wordClaim
  simp only [h]

private theorem list_prod_ext {α β : Type} :
    ∀ (xs ys : List (α × β)),
      xs.map Prod.fst = ys.map Prod.fst → xs.map Prod.snd = ys.map Prod.snd → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | (a, b) :: xs, (c, d) :: ys, h1, h2 => by
    simp only [List.map_cons, List.cons.injEq] at h1 h2
    rw [h1.1, h2.1, list_prod_ext xs ys h1.2 h2.2]

private theorem fs_transcript_causal (r : Request) (root : Hash256) (p : Receipt)
    (ok : verifyCatgradFS384 r root p = true) :
    p.tr = JaggedOpening.replay (catgradFsSeed r root p.toTrace p.commitment) (p.tr.map Prod.fst) := by
  unfold verifyCatgradFS384 verify deriveCatgradCoinsFS384 at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  have hSnd := ok.2.2.2.1
  exact list_prod_ext p.tr
    (JaggedOpening.replay (catgradFsSeed r root p.toTrace p.commitment) (p.tr.map Prod.fst))
    (replay_map_fst _ _).symm hSnd

/-- Honest non-interactive proving on a valid active-only Top-`k` MoE trace is accepted by
`verifyCatgradFS384` for every salt source within the scheduled opening dimension bound. -/
theorem proveCatgradFS384_complete (r : Request) (model : Bank)
    (salts : Scaled384.SaltSource)
    (nonempty : 0 < r.xs.size)
    (route : checkTopK r.scores r.mask r.pivot r.k = true)
    (runs : ∀ i ∈ r.ids, (compute r model i.val).isSome = true)
    (lo : 0 < (layout r).ambientVars) (hi : (layout r).ambientVars ≤ 18) :
    verifyCatgradFS384 r (modelTree r model).root (proveCatgradFS384 r model salts) = true := by
  let t := runTrace r model
  let G := packed r t
  let com := commitMosaic384 G (salts 0)
  let root := (modelTree r model).root
  let seed := catgradFsSeed r root t com
  let cs := claims r t ⟨catgradFsAlpha seed, []⟩
  let send := honest F G (mosaicBatchEqWeight F (layout r) cs)
  let ms := sendRounds send (layout r).ambientVars seed []
  let tr := JaggedOpening.replay seed ms
  let coins := deriveCatgradCoinsFS384 r root t com ms
  obtain ⟨hLen, hPlay⟩ := replay_send_eq send (layout r).ambientVars seed []
  rw [List.nil_append] at hPlay
  have hCoinsLen : coins.rounds.length = (layout r).ambientVars := by
    change (tr.map Prod.snd).length = (layout r).ambientVars
    rw [List.length_map, hLen]
  have hClaimsEq : claims r t coins = cs :=
    claims_eq_of_alpha r t coins ⟨catgradFsAlpha seed, []⟩ rfl
  have hProveEq : proveCatgradFS384 r model salts = prove r model coins salts := by
    unfold proveCatgradFS384 prove
    dsimp only [t, G, com, root, seed, cs, send, ms, tr, coins]
    rw [hClaimsEq]
    have hTrEq : tr = play send coins.rounds := hPlay.symm
    change ({ toTrace := t, opening := SteinerBatch.pack (modelTree r model) (addresses r),
              commitment := com, salt := salts 0, tr := tr,
              value := mle F G (point F tr), raw := proveMosaicOpening384 G salts (point F tr) } : Receipt) =
           { toTrace := t, opening := SteinerBatch.pack (modelTree r model) (addresses r),
             commitment := com, salt := salts 0, tr := play send coins.rounds,
             value := mle F G (point F (play send coins.rounds)),
             raw := proveMosaicOpening384 G salts (point F (play send coins.rounds)) }
    rw [hTrEq]
  have hFst : (proveCatgradFS384 r model salts).tr.map Prod.fst = ms :=
    replay_map_fst seed ms
  have hDerive : deriveCatgradCoinsFS384 r root
      (proveCatgradFS384 r model salts).toTrace
      (proveCatgradFS384 r model salts).commitment
      ((proveCatgradFS384 r model salts).tr.map Prod.fst) = coins := by
    rw [hFst]
    rfl
  unfold verifyCatgradFS384
  change verify r root
    (deriveCatgradCoinsFS384 r root (proveCatgradFS384 r model salts).toTrace
      (proveCatgradFS384 r model salts).commitment
      ((proveCatgradFS384 r model salts).tr.map Prod.fst))
    (proveCatgradFS384 r model salts) = true
  rw [hDerive, hProveEq]
  exact verify_complete r model coins salts nonempty route runs hCoinsLen lo hi

/-- Non-interactive soundness: every receipt accepted by `verifyCatgradFS384` carries a causal
Fiat–Shamir transcript and either realizes `Exact` on the derived coins or exhibits a
`ModelCollision`, `BatchError`, or `MosaicOpeningEvent` on that exact Fiat–Shamir transcript. -/
theorem verifyCatgradFS384_sound (r : Request) (model : Bank)
    (p : Receipt) (decode : Scaled384.Decoder)
    (decodeSalt : Nat → Digest384 → Nat → Digest384)
    (ok : verifyCatgradFS384 r (modelTree r model).root p = true) :
    let root := (modelTree r model).root
    let coins := deriveCatgradCoinsFS384 r root p.toTrace p.commitment (p.tr.map Prod.fst)
    let G := packed r p.toTrace
    let z := point F (m := (layout r).ambientVars) p.tr
    p.tr = JaggedOpening.replay (catgradFsSeed r root p.toTrace p.commitment) (p.tr.map Prod.fst) ∧
    (Exact r model coins p ∨ ModelCollision r model p.bank ∨
      BatchError (layout r) G (claims r p.toTrace coins) p.tr ∨
      MosaicOpeningEvent false p.raw G p.salt z p.value decode decodeSalt ∨
      MosaicOpeningEvent true p.raw G p.salt z p.value decode decodeSalt) :=
  ⟨fs_transcript_causal r (modelTree r model).root p ok,
   catgradMosaic_forward_and_pullback_sound r model _ p decode decodeSalt ok⟩

/-- Non-interactive tamper rejection: if `verifyCatgradFS384` accepts against `(modelTree r model).root`
and `compute r model i.val = some a` on an active tile `i ∈ r.ids`, then `p.result i.val = a`
unless `ModelCollision ∨ BatchError ∨ MosaicOpeningEvent` occurred on the Fiat–Shamir-derived
`deriveCatgradCoinsFS384` transcript. -/
theorem verifyCatgradFS384_tamper_rejected (r : Request) (model : Bank)
    (p : Receipt) (decode : Scaled384.Decoder)
    (decodeSalt : Nat → Digest384 → Nat → Digest384)
    (i : Fin r.scores.size) (hi : i ∈ r.ids) (a : Result)
    (run : compute r model i.val = some a)
    (ok : verifyCatgradFS384 r (modelTree r model).root p = true) :
    let root := (modelTree r model).root
    let coins := deriveCatgradCoinsFS384 r root p.toTrace p.commitment (p.tr.map Prod.fst)
    let G := packed r p.toTrace
    let z := point F (m := (layout r).ambientVars) p.tr
    p.result i.val = a ∨
      ModelCollision r model p.bank ∨
      BatchError (layout r) G (claims r p.toTrace coins) p.tr ∨
      MosaicOpeningEvent false p.raw G p.salt z p.value decode decodeSalt ∨
      MosaicOpeningEvent true p.raw G p.salt z p.value decode decodeSalt := by
  intro root coins G z
  rcases catgradMosaic_forward_and_pullback_sound r model coins p decode decodeSalt ok with
    exact | event
  · exact .inl (exact.result_eq_compute i hi a run)
  · exact .inr event

/-- `verifyCatgradFS384` reads only active experts `r.ids`: mutating unselected experts in
`p.bank` or `p.result` leaves the Fiat–Shamir verifier's answer unchanged. -/
theorem verifyCatgradFS384_active_only (r : Request) (root : Hash256) (p q : Receipt)
    (hOpen : p.opening = q.opening) (hCom : p.commitment = q.commitment)
    (hSalt : p.salt = q.salt) (hTr : p.tr = q.tr) (hVal : p.value = q.value) (hRaw : p.raw = q.raw)
    (same : ∀ i ∈ r.ids, weights r p.bank i.val = weights r q.bank i.val ∧
      p.result i.val = q.result i.val) :
    verifyCatgradFS384 r root p = verifyCatgradFS384 r root q := by
  have hCoins : deriveCatgradCoinsFS384 r root p.toTrace p.commitment (p.tr.map Prod.fst) =
      deriveCatgradCoinsFS384 r root q.toTrace q.commitment (q.tr.map Prod.fst) := by
    unfold deriveCatgradCoinsFS384 catgradFsSeed
    rw [hCom, hTr, catgradFsFrame_active_only r root p.toTrace q.toTrace q.commitment same]
  unfold verifyCatgradFS384
  rw [hCoins]
  exact verify_active_only r root _ p q hOpen hCom hSalt hTr hVal hRaw same

/-- Executable non-interactive Fiat–Shamir check on the MXFP4 fixture: honest proof accepted,
inactive-expert NaN mutation accepted (active-only), and tampered active BF16 bit, tampered
cotangent value, and tampered active weight block all rejected. -/
@[expose] def catgradFS384AuditCheck : Bool :=
  let r := Fixture.req
  let model := Fixture.weight
  let root := (modelTree r model).root
  let salts : Scaled384.SaltSource := fun s i =>
    ⟨UInt64.ofNat (s + 1), UInt64.ofNat (i + 3), 0x11, 0x22, 0x33, 0x44⟩
  let p := proveCatgradFS384 r model salts
  let badBits : Receipt :=
    { p with result := fun id =>
        if id == 3 then { p.result id with bits := (p.result id).bits ^^^ 1 } else p.result id }
  let badPull : Receipt :=
    { p with result := fun id =>
        if id == 3 then
          let res := p.result id
          { res with pull := { res.pull with value := res.pull.value + 1 } }
        else p.result id }
  let badBank : Receipt :=
    { p with bank := fun id =>
        if id == 3 then Fixture.block 0xb3 0x11 126 else p.bank id }
  let inactiveNan : Receipt :=
    { p with bank := Fixture.weightWithInactiveNan }
  verifyCatgradFS384 r root p &&
  verifyCatgradFS384 r root inactiveNan &&
  !verifyCatgradFS384 r root badBits &&
  !verifyCatgradFS384 r root badPull &&
  !verifyCatgradFS384 r root badBank

end FiatShamir

end Aurora.Exec.CatgradMosaicMxfp4
end
