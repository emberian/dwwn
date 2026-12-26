module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Proof.VirtualReduction
public import Aurora.Proof.TensorCarryKeyWeight
public import Aurora.Proof.MosaicOpening

/-!
# A virtual router with one Mosaic opening

The public statement fixes the routing progression, layout, coefficients,
evaluation claim, and commitment to the packed inputs. The wire format
contains pairs of field elements followed by a single scheduled opening.
Each pair is absorbed before its challenge is used. The matrix and input
tables occur only in the specification and prover.
-/

set_option autoImplicit false
public section
namespace Aurora.Proof.VirtualSpartanMosaic

open Aurora.Prelude Aurora.Exec Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W limbs)
open Aurora.Proof.MBP Aurora.Proof.JaggedRound Aurora.Proof.MosaicHolography
open Aurora.Proof.TensorCarryKeyWeight
open Aurora.Exec.JaggedOpening (natWords replay)
open Aurora.Exec.Circuit384 (gf192_cancel)

variable {L : MosaicSubcubeLayout} {k : Nat}
local notation "F" => gf192RingModel

/-- The key and all relation parameters come from the verifier. -/
structure RootStatement (L : MosaicSubcubeLayout) (k : Nat) where
  segment : VirtualDerivedSegment W L k
  off : Nat
  base : Nat
  count : Nat
  strideX : Nat
  strideY : Nat
  mono : Bool
  α : Fin k → W
  value : W

namespace RootStatement

variable (s : RootStatement L k)

@[expose] def router : Matrix W k :=
  progressionMatrix F k s.off s.base s.count s.strideX s.strideY s.mono

@[expose] def checkHolo (h : HoloStructureClaim W k) : Bool :=
  hash256EqB h.vk s.segment.vk &&
  decide (evalStridedCarryFast F h.alpha h.beta s.off s.base s.count
    s.strideX s.strideY s.mono = h.gamma)

theorem checkHolo_iff (h : HoloStructureClaim W k) :
    s.checkHolo h = true ↔ h.vk = s.segment.vk ∧ h.Holds F s.router := by
  rw [checkHolo, Bool.and_eq_true, hash256EqB_eq_true_iff, decide_eq_true_eq,
    evalStridedCarryFast_eq_mle2 F h.alpha h.beta s.off s.base s.count s.strideX s.strideY s.mono]
  rfl

/-- The frame binds every coordinate, including offsets and counts
that exceed a machine word. -/
@[expose] def seed (root : Digest384) : Digest384 :=
  let vk := s.segment.vk
  let layout := L.segments.toList.flatMap fun a =>
    natWords a.numVars ++ natWords a.suffix.size ++
      a.suffix.toList.map fun b => (if b then 1 else 0 : UInt64)
  let sources := s.segment.sources.flatMap fun a => natWords a.i.val ++ limbs a.coeff
  CircuitFS.step root 0x4d4f535649525431
    ([vk.w0,vk.w1,vk.w2,vk.w3] ++ natWords L.ambientVars ++ natWords L.segments.size ++
     layout ++ natWords s.segment.sources.length ++ sources ++
     [k, s.off, s.base, s.count, s.strideX, s.strideY].flatMap natWords ++
     [if s.mono then 1 else 0] ++ (List.ofFn s.α).flatMap limbs ++ limbs s.value)

@[expose] def receiver := reduceVirtualToMosaicAndHolo F s.segment s.α

/-- The receiver determines the header length. -/
@[expose] def readProof (raw : ByteArray) : Option (List (W × W) × ByteArray) := do
  let n := s.receiver.N
  if k ≤ 18 ∧ 0 < L.ambientVars ∧ L.ambientVars ≤ 18 ∧ s.strideX ≤ 32 ∧
      s.strideY ≤ 32 ∧ 48*n ≤ raw.size ∧ raw.size ≤ 48*n + mosaicOpeningByteCap then
    let header ← WitnessFree.bytesToWordsLEArray (raw.extract 0 (48*n))
    let (pairs, []) ← Circuit384.Wire.many Circuit384.Wire.readPair n header | none
    return (pairs, raw.extract (48*n) raw.size)
  else none

@[expose] def verifyPairs (root : Digest384) (pairs : List (W × W)) (opening : ByteArray) : Bool :=
  let tr := replay (s.seed root) pairs
  if tr.length = s.receiver.N then
    match s.receiver.run s.value tr with
    | none => false
    | some out =>
      s.checkHolo out.holo && verifyMosaicOpening384 opening root out.pointG out.valueG
  else false

end RootStatement

/-- No witness tables, claimed challenges or external callbacks enter the verifier. -/
@[expose] def verifyRootMosaicDecider384 (raw : ByteArray) (root : Digest384)
    (s : RootStatement L k) : Bool :=
  match s.readProof raw with
  | some (pairs, opening) => s.verifyPairs root pairs opening
  | none => false

/-- An accepting byte stream pins both evaluations to the same replay. -/
theorem verifyRootMosaicDecider384_replay (raw : ByteArray) (root : Digest384)
    (s : RootStatement L k) (ok : verifyRootMosaicDecider384 raw root s = true) :
    ∃ pairs opening out, s.readProof raw = some (pairs, opening) ∧
      (replay (s.seed root) pairs).length = s.receiver.N ∧
      s.receiver.run s.value (replay (s.seed root) pairs) = some out ∧
      out.holo.vk = s.segment.vk ∧ out.holo.Holds F s.router ∧
      verifyMosaicOpening384 opening root out.pointG out.valueG = true := by
  unfold verifyRootMosaicDecider384 at ok
  cases read : s.readProof raw with
  | none => rw [read] at ok; contradiction
  | some pair =>
    obtain ⟨pairs,opening⟩ := pair
    rw [read] at ok
    dsimp only [RootStatement.verifyPairs] at ok
    split at ok
    · rename_i len
      cases ran : s.receiver.run s.value (replay (s.seed root) pairs) with
      | none => rw [ran] at ok; contradiction
      | some out =>
        rw [ran, Bool.and_eq_true, s.checkHolo_iff] at ok
        exact ⟨pairs, opening, out, rfl, len, ran, ok.1.1, ok.1.2, ok.2⟩
    · contradiction


/-- One dead-to-live transition at a challenge sampled from the actual
prefix. For any fixed prefix and message, at most two distinct coins
can revive the assertion, and neither value-only message can do so. -/
@[expose] def RootFlip (s : RootStatement L k) (tables : Tables W)
    (root : Digest384) (pairs : List (W × W)) : Prop :=
  let g := virtualSpartan_rbrGhost F gf192_cancel s.segment s.α tables s.router
  ∃ (p : Transcript W) (msg : W × W) (coin : W) (rest : Transcript W),
    replay (s.seed root) pairs = p ++ (msg,coin) :: rest ∧
    coin = CircuitFS.sample (JaggedOpening.nextRound
      ((p.map Prod.fst).foldl JaggedOpening.nextRound (s.seed root)) msg) ∧
    p.length < s.receiver.N ∧ ¬ g.Live s.value p ∧ g.Live s.value (p ++ [(msg,coin)]) ∧
    ∀ cs : List W, PresSquares.ListNodup cs →
      (∀ c ∈ cs, g.Live s.value (p ++ [(msg,c)])) →
      cs.length ≤ g.badCard p.length ∧ g.badCard p.length ≤ 2

private theorem flip_of_not_clean (s : RootStatement L k) (tables : Tables W)
    (root : Digest384) (pairs : List (W × W))
    (len : (replay (s.seed root) pairs).length = s.receiver.N)
    (bad : ¬ NoRbrRoundFlip
      ((virtualSpartan_rbrGhost F gf192_cancel s.segment s.α tables s.router).Live s.value)
      (replay (s.seed root) pairs)) : RootFlip s tables root pairs := by
  let g := virtualSpartan_rbrGhost F gf192_cancel s.segment s.α tables s.router
  apply Classical.byContradiction
  intro no
  apply bad
  intro p mc rest cut live
  obtain ⟨msg,c⟩ := mc
  apply Classical.byContradiction
  intro dead
  have lt : p.length < s.receiver.N := by
    rw [cut, List.length_append, List.length_cons] at len
    omega
  refine no ⟨p, msg, c, rest, cut, JaggedOpening.replay_at _ _ _ _ _ _ cut,
    lt, dead, live, ?_⟩
  intro cs nd revive
  refine ⟨g.flip_bound s.value p msg lt dead cs nd (fun x hx h => h (revive x hx)), ?_⟩
  change BridgeCut.cospanBadCard (k+1) (fun i => if i < k then 2 else 0)
    (BridgeCut.cospanBadCard L.ambientVars (fun _ => 2)
      (fun i => if i < k+k then 2 else 0)) p.length ≤ 2
  simp only [BridgeCut.cospanBadCard]
  split <;> split <;> first | decide | split <;> decide

/-- An accepted false statement entails a charged transition on the actual
Fiat–Shamir replay, a WHIR event, or a pointed collision on the parsed opening.
The table, salts and child decoders below are quantified for the theorem.
The verifier has only the public commitment and the statement. -/
theorem verifyRootMosaicDecider384_sound (raw : ByteArray) (s : RootStatement L k)
    (tables : Tables W) (salt : Nat → Digest384) (decode : Scaled384.Decoder)
    (decodeSalt : Nat → Digest384 → Nat → Digest384)
    (ok : verifyRootMosaicDecider384 raw
      (commitMosaic384 (packMosaicTable F L tables) salt) s = true) :
    let G := packMosaicTable F L tables
    let root := commitMosaic384 G salt
    mle F (derived F s.segment tables s.router) s.α = s.value ∨
      ∃ pairs opening out, s.readProof raw = some (pairs, opening) ∧
        s.receiver.run s.value (replay (s.seed root) pairs) = some out ∧
        (RootFlip s tables root pairs ∨
         MosaicOpeningEvent false opening G salt out.pointG out.valueG decode decodeSalt ∨
         MosaicOpeningEvent true opening G salt out.pointG out.valueG decode decodeSalt) := by
  intro G root
  obtain ⟨pairs, opening, out, read, len, ran, key, hm, opened⟩ :=
    verifyRootMosaicDecider384_replay raw root s ok
  rcases verifyMosaicOpening384_sound opening G salt out.pointG out.valueG decode decodeSalt
      opened with eq | event
  · by_cases correct : mle F (derived F s.segment tables s.router) s.α = s.value
    · exact .inl correct
    · refine .inr ⟨pairs, opening, out, read, ran, .inl
        (flip_of_not_clean s tables root pairs len ?_)⟩
      exact fun clean => correct (reduceVirtual_sound F gf192_cancel s.segment s.α tables
        s.router s.value _ out len ran eq.symm key hm clean)
  · exact .inr ⟨pairs, opening, out, read, ran, .inr event⟩


/-- Reference sender for exercising the entire wire format. It enumerates
Boolean tables for the sumcheck messages. The verifier does no such work.
As with the underlying fold, zero terminal weights require a fresh commitment
with fresh salts. -/
@[expose] def proveRootMosaic384 (s : RootStatement L k) (tables : Tables W)
    (salts : Scaled384.SaltSource) : ByteArray :=
  let G := packMosaicTable F L tables
  let X := mixture F s.segment tables
  let seed := s.seed (commitMosaic384 G (salts 0))
  let ps := JaggedOpening.sendRounds (honest F X (rowWeight F s.router s.α)) k seed []
  let β := point F (m := k) (replay seed ps)
  let γ := evalStridedCarryFast F s.α β s.off s.base s.count s.strideX s.strideY s.mono
  let split := (mle F X β, γ)
  let sg := JaggedOpening.nextRound (ps.foldl JaggedOpening.nextRound seed) split
  let qs := JaggedOpening.sendRounds (honest F G
    (mosaicBatchEqWeight F L (lifted F s.segment β))) L.ambientVars sg []
  let z := point F (m := L.ambientVars) (replay sg qs)
  let sh := qs.foldl JaggedOpening.nextRound sg
  let cl : HoloStructureClaim W k := ⟨s.segment.vk, s.α, β, γ⟩
  let hs := JaggedOpening.sendRounds (honest F (flattenHoloMatrix s.router)
    (holoBatchEqWeight F s.segment.vk [(gf192One, cl)])) (k+k) sh []
  let w := point F (m := k+k) (replay sh hs)
  let val := evalStridedCarryFast F (splitHoloAlpha w) (splitHoloBeta w)
    s.off s.base s.count s.strideX s.strideY s.mono
  let messages := ps ++ [split] ++ qs ++ hs ++ [(mle F G z, val)]
  (wordsLE (messages.flatMap Circuit384.Wire.pairWords)).toByteArray ++
    proveMosaicOpening384 G salts z

end Aurora.Proof.VirtualSpartanMosaic
end
