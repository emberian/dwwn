module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.FoldCore.BackendAndBinaryTowers

set_option autoImplicit false

public section
namespace Aurora.Target.Receiver

open Aurora.Core.Syntax Aurora.Proof.FoldCore

/-- Norm and rank parameters verified by the receiver header for `.latticeAjtaiFold` proofs. -/
structure LatticeCheckParams where
  rankKappa       : Nat
  modulusQ        : Nat
  responseInfNorm : Nat
  responseL2Sq    : Nat
  betaSisSq       : Nat
  deriving DecidableEq, Repr, Inhabited

/-- First-class crypto-agile proof envelope supporting all four `PcsBackendFamily` citizens
(`.clearWitness`, `.voleInTheHead`, `.hashCodewordBcs`, and `.latticeAjtaiFold`). -/
structure AgileProofEnvelope where
  backend          : ProofBackendSpec
  secrecy          : SecrecyLabel
  witnessBytes     : Nat
  clearBypassFloor : Nat
  headerWords      : Nat
  numShellOps      : Nat
  numVOps          : Nat
  merkleDepth      : Nat
  numQueries       : Nat
  voleTagOk        : Bool
  latticeParams    : Option LatticeCheckParams
  statementDigest  : Hash256
  payloadDigest    : Hash256
  deriving DecidableEq, Repr, Inhabited

/-- Verify the crypto-agile backend envelope header across all four `PcsBackendFamily` citizens:
- `.clearWitness` (`SlbcCheckC` small-witness bypass): requires `secrecy == .pub` and
  `witnessBytes ≤ clearBypassFloor`;
- `.voleInTheHead`: degree-2 QuickSilver tag check (`voleTagOk = true`) with `0` Merkle paths;
- `.hashCodewordBcs`: positive proximity query count (`0 < numQueries`) and width check;
- `.latticeAjtaiFold`: rank `κ ≥ 2`, `2 * responseInfNorm < modulusQ`, `responseL2Sq ≤ betaSisSq`,
  and `.whiteoutStatHiding`/`.mpcSecretShared` whenever `secrecy == .hid`. -/
@[expose] def verifyEnvelopeHeader (env : AgileProofEnvelope) : Bool :=
  let widthOk := decide (env.backend.tierRbrBits ≤ env.backend.challengeBits)
  if !widthOk then
    false
  else
    match env.backend.family with
    | .clearWitness =>
      (env.secrecy == .pub) && decide (env.witnessBytes ≤ env.clearBypassFloor)
    | .voleInTheHead =>
      env.voleTagOk && decide (env.merkleDepth = 0)
    | .hashCodewordBcs _ =>
      decide (0 < env.numQueries)
    | .latticeAjtaiFold _ hidingMode =>
      match env.latticeParams with
      | none => false
      | some lp =>
        let hidingOk :=
          match env.secrecy with
          | .pub => true
          | .hid => (hidingMode == .whiteoutStatHiding) || (hidingMode == .mpcSecretShared)
        decide (2 ≤ lp.rankKappa) &&
        decide (2 * lp.responseInfNorm < lp.modulusQ) &&
        decide (lp.responseL2Sq ≤ lp.betaSisSq) &&
        hidingOk

/-- **`SlbcCheckC` Small-Witness Bypass Rejects Secrets (`clearBypass_rejects_hid`):**
A `.clearWitness` envelope with `.hid` secrecy is unconditionally rejected by `verifyEnvelopeHeader`. -/
theorem clearBypass_rejects_hid (env : AgileProofEnvelope)
    (hClear : env.backend.family = .clearWitness)
    (hHid : env.secrecy = .hid) :
    verifyEnvelopeHeader env = false := by
  unfold verifyEnvelopeHeader
  by_cases hW : env.backend.tierRbrBits ≤ env.backend.challengeBits
  · simp only [hW, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hClear, hHid]
    rfl
  · simp only [hW, decide_false, Bool.not_false, ↓reduceIte]

/-- **VOLE-in-the-Head Zero-Merkle Guarantee (`voleInTheHead_zero_merkle`):**
Any accepted `.voleInTheHead` envelope carries `0` Merkle depth and a valid QuickSilver tag. -/
theorem voleInTheHead_zero_merkle (env : AgileProofEnvelope)
    (hVole : env.backend.family = .voleInTheHead)
    (hOk : verifyEnvelopeHeader env = true) :
    env.merkleDepth = 0 ∧ env.voleTagOk = true := by
  unfold verifyEnvelopeHeader at hOk
  by_cases hW : env.backend.tierRbrBits ≤ env.backend.challengeBits
  · simp only [hW, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hVole,
      Bool.and_eq_true, decide_eq_true_eq] at hOk
    exact ⟨hOk.2, hOk.1⟩
  · simp only [hW, decide_false, Bool.not_false, ↓reduceIte] at hOk
    cases hOk

/-- **First-Class Lattice Receiver Soundness Guard (`latticeReceiver_sound_guard`):**
Any accepted `.latticeAjtaiFold` envelope certifies rank `κ ≥ 2`, non-wrapping infinity norm
`2 * responseInfNorm < modulusQ`, Module-SIS `ℓ₂` bound `responseL2Sq ≤ betaSisSq`, and
statistical/MPC hiding whenever `secrecy = .hid`. -/
theorem latticeReceiver_sound_guard (env : AgileProofEnvelope)
    (v : LatticeVariety) (hm : LatticeHidingMode)
    (hLat : env.backend.family = .latticeAjtaiFold v hm)
    (hOk : verifyEnvelopeHeader env = true) :
    ∃ lp : LatticeCheckParams,
      env.latticeParams = some lp ∧
      2 ≤ lp.rankKappa ∧
      2 * lp.responseInfNorm < lp.modulusQ ∧
      lp.responseL2Sq ≤ lp.betaSisSq ∧
      (env.secrecy = .hid → hm = .whiteoutStatHiding ∨ hm = .mpcSecretShared) := by
  unfold verifyEnvelopeHeader at hOk
  by_cases hW : env.backend.tierRbrBits ≤ env.backend.challengeBits
  · simp only [hW, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLat] at hOk
    cases hLp : env.latticeParams with
    | none =>
      rw [hLp] at hOk
      cases hOk
    | some lp =>
      rw [hLp] at hOk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
      refine ⟨lp, rfl, hOk.1.1.1, hOk.1.1.2, hOk.1.2, ?_⟩
      intro hHid
      have hH := hOk.2
      rw [hHid] at hH
      simp only [Bool.or_eq_true, beq_iff_eq] at hH
      exact hH
  · simp only [hW, decide_false, Bool.not_false, ↓reduceIte] at hOk
    cases hOk

/-! ## Canonical envelope wire format

The six fixed words carry a versioned domain, family, assumption, extractor,
secrecy and VOLE verdict. Two counted vectors separate the backend parameters
and payload layout. All naturals use the shared arbitrary-width ABT encoding.
The final eight words are the complete statement and payload digests.
The serialized lengths describe this envelope only. Payloads travel separately.
-/

namespace AgileProofEnvelope

/-- Family codes include every hash variety and lattice hiding mode. -/
@[expose] def familyTag : PcsBackendFamily → UInt64
  | .clearWitness => 0x01
  | .voleInTheHead => 0x02
  | .hashCodewordBcs .binPcsCwyz26 => 0x31
  | .hashCodewordBcs .whirLiftWhir => 0x32
  | .hashCodewordBcs .tensorZoda => 0x33
  | .latticeAjtaiFold .akitaWhiteout .unblindedRaw => 0x411
  | .latticeAjtaiFold .akitaWhiteout .whiteoutStatHiding => 0x412
  | .latticeAjtaiFold .akitaWhiteout .mpcSecretShared => 0x413
  | .latticeAjtaiFold .payPerSupportAjtai .unblindedRaw => 0x421
  | .latticeAjtaiFold .payPerSupportAjtai .whiteoutStatHiding => 0x422
  | .latticeAjtaiFold .payPerSupportAjtai .mpcSecretShared => 0x423
  | .latticeAjtaiFold .coLatticeThresholdMpc .unblindedRaw => 0x431
  | .latticeAjtaiFold .coLatticeThresholdMpc .whiteoutStatHiding => 0x432
  | .latticeAjtaiFold .coLatticeThresholdMpc .mpcSecretShared => 0x433

@[expose] def readFamily : UInt64 → Option PcsBackendFamily
  | 0x01 => some .clearWitness
  | 0x02 => some .voleInTheHead
  | 0x31 => some (.hashCodewordBcs .binPcsCwyz26)
  | 0x32 => some (.hashCodewordBcs .whirLiftWhir)
  | 0x33 => some (.hashCodewordBcs .tensorZoda)
  | 0x411 => some (.latticeAjtaiFold .akitaWhiteout .unblindedRaw)
  | 0x412 => some (.latticeAjtaiFold .akitaWhiteout .whiteoutStatHiding)
  | 0x413 => some (.latticeAjtaiFold .akitaWhiteout .mpcSecretShared)
  | 0x421 => some (.latticeAjtaiFold .payPerSupportAjtai .unblindedRaw)
  | 0x422 => some (.latticeAjtaiFold .payPerSupportAjtai .whiteoutStatHiding)
  | 0x423 => some (.latticeAjtaiFold .payPerSupportAjtai .mpcSecretShared)
  | 0x431 => some (.latticeAjtaiFold .coLatticeThresholdMpc .unblindedRaw)
  | 0x432 => some (.latticeAjtaiFold .coLatticeThresholdMpc .whiteoutStatHiding)
  | 0x433 => some (.latticeAjtaiFold .coLatticeThresholdMpc .mpcSecretShared)
  | _ => none

theorem readFamily_tag (f : PcsBackendFamily) : readFamily (familyTag f) = some f := by
  cases f with
  | hashCodewordBcs v => cases v <;> rfl
  | latticeAjtaiFold v h => cases v <;> cases h <;> rfl
  | _ => rfl

@[expose] def assumption : AssumptionCone → UInt64 × List Nat
  | .clearExact => (0, [])
  | .hashRomQrom n => (1, [n])
  | .voleSymmetric n => (2, [n])
  | .moduleSis k b q => (3, [k,b,q])

@[expose] def extractor : ExtractorRegime → UInt64
  | .exactWitness => 0
  | .straightLineQrom => 1
  | .straightLineVole => 2
  | .rewindingRomMsis => 3

@[expose] def visibility : SecrecyLabel → UInt64
  | .pub => 0
  | .hid => 1

/-- No trailing fields denotes absence. Presence adds exactly five fields,
including when all five are zero. -/
@[expose] def lattice : Option LatticeCheckParams → List Nat
  | none => []
  | some p => [p.rankKappa, p.modulusQ, p.responseInfNorm, p.responseL2Sq, p.betaSisSq]

@[expose] def parameters (b : ProofBackendSpec) : List Nat :=
  b.challengeBits :: b.tierRbrBits :: b.latticeRingDimD :: (assumption b.assumption).2

@[expose] def layout (e : AgileProofEnvelope) : List Nat :=
  e.witnessBytes :: e.clearBypassFloor :: e.headerWords :: e.numShellOps ::
  e.numVOps :: e.merkleDepth :: e.numQueries :: lattice e.latticeParams

@[expose] def digestPair (s p : Hash256) : List UInt64 :=
  [s.w0, s.w1, s.w2, s.w3, p.w0, p.w1, p.w2, p.w3]

private theorem backend_unique {a b : ProofBackendSpec}
    (hf : familyTag a.family = familyTag b.family)
    (ha : (assumption a.assumption).1 = (assumption b.assumption).1)
    (he : extractor a.extractor = extractor b.extractor)
    (hp : parameters a = parameters b) : a = b := by
  have f := congrArg readFamily hf
  rw [readFamily_tag, readFamily_tag] at f
  simp only [parameters, List.cons.injEq] at hp
  have extEq : a.extractor = b.extractor := by
    generalize a.extractor = x, b.extractor = y at he ⊢
    cases x <;> cases y <;> first | rfl | contradiction
  have asEq : a.assumption = b.assumption := by
    have hs := hp.2.2.2
    generalize a.assumption = x, b.assumption = y at ha hs ⊢
    cases x <;> cases y <;> simp [assumption] at ha hs ⊢
    all_goals exact hs
  cases a; cases b
  simp only [ProofBackendSpec.mk.injEq]
  exact ⟨Option.some.inj f, asEq, extEq, hp.1, hp.2.1, hp.2.2.1⟩

private theorem lattice_unique {a b : Option LatticeCheckParams}
    (h : lattice a = lattice b) : a = b := by
  cases a <;> cases b <;> try contradiction
  · rfl
  rename_i x y
  cases x; cases y
  simp only [lattice, List.cons.injEq, and_true] at h
  simp only [Option.some.injEq, LatticeCheckParams.mk.injEq]
  exact h

private theorem digest_unique {s p s' p' : Hash256}
    (h : digestPair s p = digestPair s' p') : s = s' ∧ p = p' := by
  cases s; cases p; cases s'; cases p'
  simp only [digestPair, List.cons.injEq, and_true] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
  exact ⟨rfl,rfl⟩

@[expose] def magic : UInt64 := 0x313030564e455541

end AgileProofEnvelope

open AgileProofEnvelope
open Aurora.Core.ABT (encodeNatList encodeNatList_append_injective)

/-- The receiver binds the original layout before reducing any widths. -/
@[expose] def encodeEnvelopePrefix (env : AgileProofEnvelope) : List UInt64 :=
  magic :: familyTag env.backend.family :: (assumption env.backend.assumption).1 ::
    extractor env.backend.extractor :: visibility env.secrecy ::
    (if env.voleTagOk then 1 else 0) ::
    (encodeNatList (parameters env.backend) ++ encodeNatList env.layout)

@[expose] def encodeEnvelopeWords (env : AgileProofEnvelope) : List UInt64 :=
  encodeEnvelopePrefix env ++ digestPair env.statementDigest env.payloadDigest

/-- Equality of serialized envelopes determines every field. No collision-resistance hypothesis on the digests is used. -/
theorem encodeEnvelopeWords_injective {a b : AgileProofEnvelope}
    (h : encodeEnvelopeWords a = encodeEnvelopeWords b) : a = b := by
  simp only [encodeEnvelopeWords, encodeEnvelopePrefix, List.cons_append, List.append_assoc,
    List.cons.injEq, true_and] at h
  obtain ⟨hf, ha, he, hs, hv, h⟩ := h
  obtain ⟨params, h⟩ := encodeNatList_append_injective h
  obtain ⟨fields, h⟩ := encodeNatList_append_injective h
  have hidden : a.secrecy = b.secrecy := by
    generalize a.secrecy = x, b.secrecy = y at hs ⊢
    cases x <;> cases y <;> first | rfl | contradiction
  have tag : a.voleTagOk = b.voleTagOk := by
    generalize a.voleTagOk = x, b.voleTagOk = y at hv ⊢
    cases x <;> cases y <;> first | rfl | contradiction
  obtain ⟨s, p⟩ := digest_unique h
  simp only [layout, List.cons.injEq] at fields
  obtain ⟨f1,f2,f3,f4,f5,f6,f7,lp⟩ := fields
  have backend := backend_unique hf ha he params
  cases a; cases b
  simp only [AgileProofEnvelope.mk.injEq]
  exact ⟨backend, hidden, f1,f2,f3,f4,f5,f6,f7,tag,lattice_unique lp,s,p⟩

/-- Size accounting counts limbs without constructing either serialized
vector. Each limb count uses the ABT continuation convention. -/
@[expose] def envelopeScalarSize (n : Nat) : Nat :=
  let k := (Aurora.Core.ABT.natLimbs n).length
  k / Aurora.Core.ABT.countBase + 1 + k

@[expose] def envelopeVectorSize (xs : List Nat) : Nat :=
  envelopeScalarSize xs.length + (xs.map envelopeScalarSize).sum

private theorem scalarSize (n : Nat) :
    (Aurora.Core.ABT.encodeNatLimbs n).length = envelopeScalarSize n := by
  simp only [Aurora.Core.ABT.encodeNatLimbs, Aurora.Core.ABT.encodeCount, envelopeScalarSize,
    List.length_append, List.length_replicate, List.length_cons, List.length_nil]

private theorem vectorSize (xs : List Nat) :
    (encodeNatList xs).length = envelopeVectorSize xs := by
  rw [encodeNatList, List.length_append, scalarSize, envelopeVectorSize]
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, scalarSize, ih, List.map_cons, List.sum_cons]

@[expose] def envelopeWordLen (env : AgileProofEnvelope) : Nat :=
  6 + (envelopeVectorSize (parameters env.backend) + (envelopeVectorSize env.layout + 8))

@[expose] def envelopeByteLen (env : AgileProofEnvelope) : Nat :=
  8 * envelopeWordLen env

theorem encodeEnvelopeWords_length_eq (env : AgileProofEnvelope) :
    (encodeEnvelopeWords env).length = envelopeWordLen env := by
  unfold envelopeWordLen
  rw [Nat.add_comm 6]
  simp only [encodeEnvelopeWords, encodeEnvelopePrefix, List.cons_append, List.append_assoc,
    List.length_cons, List.length_append, vectorSize]
  rfl

theorem encodeEnvelopeWords_byteLen_eq (env : AgileProofEnvelope) :
    8 * (encodeEnvelopeWords env).length = envelopeByteLen env := by
  rw [encodeEnvelopeWords_length_eq]
  rfl

/-- An untrusted family hint is meaningful only after binding the entire
envelope. This projection can select the corresponding parser. -/
@[expose] def envelopeFamily? : List UInt64 → Option PcsBackendFamily
  | m :: tag :: _ => if m = magic then readFamily tag else none
  | [] | [_] => none

theorem envelopeFamily_encode (e : AgileProofEnvelope) :
    envelopeFamily? (encodeEnvelopeWords e) = some e.backend.family := by
  simp only [encodeEnvelopeWords, encodeEnvelopePrefix, List.cons_append, envelopeFamily?,
    ↓reduceIte, readFamily_tag]

/-- Domain-separated preimage for the payload digest. The four root words have
a fixed width. The lengths of all three variable sections are explicit, so
neither moving a word across a boundary nor dropping a leading zero is silent. -/
@[expose] def envelopePayloadDomain : UInt64 := 0x3130305941505541

@[expose] def payloadFrame (words rest : List UInt64) : List UInt64 :=
  Aurora.Core.ABT.encodeNatLimbs words.length ++ (words ++ rest)

private theorem payloadFrame_cancel {xs ys us vs : List UInt64}
    (h : payloadFrame xs us = payloadFrame ys vs) : xs = ys ∧ us = vs := by
  obtain ⟨hl, ht⟩ := Aurora.Core.ABT.encodeNatLimbs_append_injective h
  exact List.append_inj ht hl

@[expose] def envelopePayloadWords (root : Hash256) (opening round sealWords : List UInt64) :=
  envelopePayloadDomain :: root.w0 :: root.w1 :: root.w2 :: root.w3 ::
    payloadFrame opening (payloadFrame round (payloadFrame sealWords []))

theorem envelopePayloadWords_injective {a b : Hash256}
    {o r s o' r' s' : List UInt64}
    (h : envelopePayloadWords a o r s = envelopePayloadWords b o' r' s') :
    a = b ∧ o = o' ∧ r = r' ∧ s = s' := by
  cases a; cases b
  simp only [envelopePayloadWords, List.cons.injEq, true_and] at h
  obtain ⟨rfl,rfl,rfl,rfl,h⟩ := h
  obtain ⟨ho,h₁⟩ := payloadFrame_cancel h
  obtain ⟨hr,h₂⟩ := payloadFrame_cancel h₁
  exact ⟨rfl, ho, hr, (payloadFrame_cancel h₂).1⟩


/-! ## 6. Closed Inhabitedness & Concrete Acceptance Witnesses (`aurora-lint` Gate 4) -/

@[expose] def sampleAkitaEnvelope : AgileProofEnvelope :=
  { backend :=
      { family          := .latticeAjtaiFold .akitaWhiteout .whiteoutStatHiding
        assumption      := .moduleSis 2 1024 12289
        extractor       := .rewindingRomMsis
        challengeBits   := 256
        tierRbrBits     := 128
        latticeRingDimD := 512 }
    secrecy          := .hid
    witnessBytes     := 4096
    clearBypassFloor := 256
    headerWords      := 8
    numShellOps      := 4
    numVOps          := 12
    merkleDepth      := 0
    numQueries       := 0
    voleTagOk        := true
    statementDigest := ⟨1, 2, 3, 4⟩
    payloadDigest   := ⟨11, 12, 13, 14⟩
    latticeParams    := some
      { rankKappa       := 2
        modulusQ        := 12289
        responseInfNorm := 512
        responseL2Sq    := 65536
        betaSisSq       := 1048576 } }

/-- Closed acceptance and symbolic wire-length witness for `sampleAkitaEnvelope`. -/
theorem twoStratumReceiver_predicates_witnessed :
    verifyEnvelopeHeader sampleAkitaEnvelope = true ∧
    (encodeEnvelopeWords sampleAkitaEnvelope).length = 52 := by
  refine ⟨by decide, ?_⟩
  rw [encodeEnvelopeWords_length_eq]
  simp [envelopeWordLen, parameters, layout, sampleAkitaEnvelope, lattice, assumption,
    envelopeVectorSize, envelopeScalarSize, Aurora.Core.ABT.natLimbs, Aurora.Core.ABT.countBase]

/-- Changing a single discriminant, a high limb or one digest word must
change the exact emitted stream, even when the payload lengths agree. -/
theorem envelope_wire_regressions :
    let e := sampleAkitaEnvelope
    encodeEnvelopeWords {e with secrecy := .pub} ≠ encodeEnvelopeWords e ∧
    encodeEnvelopeWords {e with backend.family := .clearWitness} ≠ encodeEnvelopeWords e ∧
    encodeEnvelopeWords {e with backend.challengeBits := 18446744073709551872} ≠
      encodeEnvelopeWords e ∧
    encodeEnvelopeWords {e with payloadDigest.w3 := 15} ≠ encodeEnvelopeWords e ∧
    envelopePayloadWords e.payloadDigest [1] [2] [] ≠
      envelopePayloadWords e.payloadDigest [1,2] [] [] := by
  intro e
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro h
    have bad := congrArg AgileProofEnvelope.secrecy (encodeEnvelopeWords_injective h)
    contradiction
  · intro h
    have bad := congrArg (fun x => x.backend.family) (encodeEnvelopeWords_injective h)
    contradiction
  · intro h
    exact (by decide : (18446744073709551872 : Nat) ≠ 256)
      (congrArg (fun x => x.backend.challengeBits) (encodeEnvelopeWords_injective h))
  · intro h
    exact (by decide : (15 : UInt64) ≠ 14)
      (congrArg (fun x => x.payloadDigest.w3) (encodeEnvelopeWords_injective h))
  · intro h
    exact (by decide : [(1 : UInt64)] ≠ [1,2]) (envelopePayloadWords_injective h).2.1

/-- Fixed wire vector for interoperability. Unknown domains and unassigned
family tags cannot select a backend, including on a truncated stream. -/
theorem envelope_known_answer :
    encodeEnvelopeWords sampleAkitaEnvelope =
      [0x313030564e455541, 0x412, 3, 3, 1, 1,
       1, 6, 1, 256, 1, 128, 1, 512, 1, 2, 1, 1024, 1, 12289,
       1, 12, 1, 4096, 1, 256, 1, 8, 1, 4, 1, 12, 0, 0, 1, 2, 1, 12289,
       1, 512, 1, 65536, 1, 1048576, 1, 2, 3, 4, 11, 12, 13, 14] ∧
    envelopeFamily? [0, 0x412] = none ∧
    envelopeFamily? [0x313030564e455541, 0xffff] = none ∧
    envelopeFamily? [0x313030564e455541] = none := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp [encodeEnvelopeWords, encodeEnvelopePrefix, sampleAkitaEnvelope, magic, familyTag,
    assumption, visibility, extractor, parameters, layout, lattice, digestPair,
    encodeNatList, Aurora.Core.ABT.encodeNatLimbs, Aurora.Core.ABT.natLimbs,
    Aurora.Core.ABT.encodeCount, Aurora.Core.ABT.countBase]

end Aurora.Target.Receiver

end
