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

end Aurora.Exec.CatgradMosaicMxfp4
end
