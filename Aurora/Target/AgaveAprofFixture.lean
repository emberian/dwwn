module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveAprofLayout
public import Aurora.Target.AgaveAprofProtocol

/-! Prover-side construction of a vault APRF v1 packet. The receiver needs
only the signed transfer statement, expected claim and proof bytes. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Prelude Aurora.Exec Aurora.Exec.FieldsSoA Aurora.Exec.WitnessFree


namespace Aprof

/-- Observe precisely the three header bytes and payload words addressed by
one emitted directory entry. Offsets are measured from the proof pointer. -/
@[expose] def readEntry (bs : List UInt8) (row : Nat × UInt8 × Nat × Nat) :
    Option (Nat × List UInt64) := do
  let (offset, tag, dst, count) := row
  let frame := bs.drop offset
  let n := 8 * count
  guard (frame.take 3 == [tag, UInt8.ofNat n, UInt8.ofNat (n/256)])
  let words ← bytesToWordsLE ((frame.drop 3).take n)
  return (dst, words)

private theorem read_frame (xs : List UInt64) (count dst : Nat)
    {bs rest : List UInt8} {offset : Nat} {tag : UInt8}
    (frame : bs.drop offset = aprofFrame tag (wireField xs) rest)
    (size : xs.length = count) (cap : count ≤ 512) :
    readEntry bs (offset,tag,dst,count) = some (dst,xs) ∧
    bs.drop (offset + (3 + 8*count)) = rest := by
  have limit := Nat.le_trans (Nat.le_of_eq size) cap
  have bytes : (wireField xs).length = 8*count := by
    rw [wireField, List.take_of_length_le limit, wordsLE_len, size, Nat.mul_comm]
  constructor
  · simp only [readEntry, frame, aprofFrame, bytes, List.take_succ_cons,
      List.take_zero, List.drop_succ_cons, List.drop_zero, beq_self_eq_true, guard, ↓reduceIte,
      List.take_left' bytes, bytesToWordsLE_wireField _ limit, Option.bind_eq_bind, Option.bind_some]
    rfl
  · rw [← List.drop_drop, frame, ← List.drop_drop]
    exact List.drop_left' bytes

/-- Every directory input to the sBPF parser reaches the corresponding
APRF field, including the two unaligned 136-word and 58-word frames. -/
theorem directory_payload (p : Payload) (st : Hash256)
    (hop : p.op.length = 136) (hps : p.projections.length = 48) :
    let raw := encodeAprof (p.bundle st)
    raw.size = agaveAprofBytes ∧
    raw.data.toList.take 10 = [65,80,82,70,1,1,2,0,0xd1,1] ∧
    directory.map (readEntry raw.data.toList) =
      [some (2,hashWords st), some (6,hashWords p.root), some (10,p.msg.round),
       some (22,p.msg.sealWords), some (32,p.op), some (168,p.tail st)] := by
  intro raw
  have tail : (p.tail st).length = 58 := by
    rw [Payload.tail, List.length_append, List.length_append, hps]
    rfl
  let bs := raw.data.toList
  have start : bs.drop 10 =
      aprofFrame 2 (wireField (hashWords st)) (aprofFrame 3 (wireField (hashWords p.root))
      (aprofFrame 4 (wireField p.msg.round) (aprofFrame 5 (wireField p.msg.sealWords)
      (aprofFrame 6 (wireField p.op) (aprofFrame 7 (wireField (p.tail st)) []))))) := by
    simp only [bs, raw, encodeAprof, encodeFrames, List.toList_toArray]
    rfl
  obtain ⟨h2, a⟩ := read_frame _ 4 2 start rfl (by decide)
  obtain ⟨h3, b⟩ := read_frame _ 4 6 a rfl (by decide)
  obtain ⟨h4, c⟩ := read_frame _ 12 10 b rfl (by decide)
  obtain ⟨h5, d⟩ := read_frame _ 9 22 c rfl (by decide)
  obtain ⟨h6, e⟩ := read_frame _ 136 32 d hop (by decide)
  obtain ⟨h7, _⟩ := read_frame _ 58 168 e tail (by decide)
  refine ⟨?_, ?_, ?_⟩
  · have field (xs : List UInt64) (n : Nat) (len : xs.length = n) (cap : n ≤ 512) :
        (wireField xs).length = n * 8 := by
      rw [wireField, List.take_of_length_le (Nat.le_trans (Nat.le_of_eq len) cap), wordsLE_len, len]
    simp only [raw, encodeAprof, encodeFrames, ByteArray.size, List.size_toArray, aprofFrame,
      List.length_cons, List.length_append, List.length_nil, Payload.bundle,
      field (hashWords st) 4 rfl (by decide), field (hashWords p.root) 4 rfl (by decide),
      field p.msg.round 12 rfl (by decide), field p.msg.sealWords 9 rfl (by decide),
      field _ 136 hop (by decide), field _ 58 tail (by decide)]
    rfl
  · simp only [raw, encodeAprof, encodeFrames, List.toList_toArray, aprofFrame, Payload.bundle,
      List.cons_append, List.nil_append, List.take_zero, List.take_succ_cons]
    rfl
  · simp only [directory, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact ⟨h2,h3,h4,h5,h6,h7⟩

private theorem shape_of_opening (stmt : DynamicStatement) (p : Payload)
    (ok : p.checkOpening stmt = true) : p.op.length = 136 ∧ p.projections.length = 48 := by
  simp only [Payload.checkOpening, Payload.checkOpeningAt, checkWhir, Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨ok.1.1.1.1.1.1.1.1, ok.1.1.1.1.1.1.1.2⟩

/-- Every successful proof generated from arbitrary input cells has this
exact layout. The sender needs no post-hoc proof-size filter. -/
theorem directory_generated (stmt : DynamicStatement) (wit : DynamicWitness)
    (b : AprofBundle) (produced : proveDynamic stmt wit = some b) :
    let raw := encodeAprof b
    raw.size = agaveAprofBytes ∧
    raw.data.toList.take 10 = [65,80,82,70,1,1,2,0,0xd1,1] ∧
    ∃ p : Payload, b = p.bundle stmt.digest ∧ directory.map (readEntry raw.data.toList) =
      [some (2,hashWords stmt.digest), some (6,hashWords p.root), some (10,p.msg.round),
       some (22,p.msg.sealWords), some (32,p.op), some (168,p.tail stmt.digest)] := by
  unfold proveDynamic at produced
  split at produced
  · dsimp only at produced
    split at produced
    · rename_i checks
      let p := prepare stmt wit (openDynamic stmt wit)
      have h := shape_of_opening stmt p (Bool.and_eq_true_iff.mp checks).2
      have eq : p.bundle stmt.digest = b := Option.some.inj produced
      rw [← eq]
      obtain ⟨size, header, read⟩ := directory_payload p stmt.digest h.1 h.2
      exact ⟨size, header, p, rfl, read⟩
    · contradiction
  · contradiction

end Aprof

/-- The ten public words are amount, decimals, the four current root limbs
and the four proposed portfolio limbs. The expected claim is independent
of the APRF bytes presented to the verifier. -/
@[expose] def vaultStatement (publicWords : List UInt64) (claim : GF192Word) : DynamicStatement :=
  ⟨0x424f4e534149, publicWords, claim⟩

/-- Reject malformed transaction descriptors before committing to any rows.
The public claim is returned separately so the signer can pin it. -/
@[expose] def makeVaultProof (publicWords cells : List UInt64) (salt : Hash256) :
    Option (GF192Word × ByteArray) :=
  if publicWords.length ≠ 10 ∨ (255 : UInt64) < publicWords[1]?.getD 0 then none else do
    let wit : DynamicWitness := ⟨cells, salt⟩
    let derived ← deriveStatement (vaultStatement publicWords gf192Zero) wit
    let stmt := vaultStatement publicWords derived.expectedClaim
    let bundle ← proveDynamic stmt wit
    return (derived.expectedClaim, encodeAprof bundle)

/-- Generation fixes both public inputs and the actual witness commitment.
The conclusion invokes the independently implemented byte receiver. -/
theorem makeVaultProof_sound (publicWords cells : List UInt64) (salt : Hash256)
    (claim : GF192Word) (raw : ByteArray) (ok : makeVaultProof publicWords cells salt = some (claim, raw)) :
    let stmt := vaultStatement publicWords claim
    let wit : DynamicWitness := ⟨cells, salt⟩
    let root := commitRoot wit
    publicWords.length = 10 ∧ publicWords[1]?.getD 0 ≤ 255 ∧ raw.size = 1812 ∧
    ValidDynamicOpening stmt wit root = true ∧ verifyWitnessFree stmt raw = true ∧
    ∃ b, decodeAprof raw = some b ∧
      b.statementDigest = wireField (hashWords stmt.digest) ∧
      b.commitmentRoot = wireField (hashWords root) := by
  unfold makeVaultProof at ok
  split at ok
  · contradiction
  rename_i args
  simp only [not_or, Decidable.not_not, UInt64.not_lt] at args
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨derived, _, b, produced, encoded⟩ := ok
  obtain ⟨_, _⟩ := Prod.mk.inj (Option.some.inj encoded)
  subst claim raw
  obtain ⟨opening, statement, root, verified⟩ := proveDynamic_sound _ _ _ produced
  have size := (Aprof.directory_generated _ _ _ produced).1
  exact ⟨args.1, args.2, size, opening, verified, b, decodeAprof_encodeAprof b, statement, root⟩

/-- Packet uploaded by clients. The claim is three little-endian field limbs,
followed immediately by the unmodified APRF proof. -/
@[expose] def vaultProofPacket (claim : GF192Word) (raw : ByteArray) : ByteArray :=
  ByteArray.mk (wordsLE (word192 claim)).toArray ++ raw

theorem vaultProofPacket_size (claim : GF192Word) (raw : ByteArray) :
    (vaultProofPacket claim raw).size = 24 + raw.size := by
  rw [vaultProofPacket, ByteArray.size_append]
  change (wordsLE (word192 claim)).toArray.size + raw.size = _
  rw [List.size_toArray, wordsLE_len]
  rfl

/-- The exact uploaded packet exposes a claim that matches the public
statement. A different claim cannot validate the same APRF body. -/
theorem vaultProofPacket_sound (publicWords cells : List UInt64) (salt : Hash256)
    (claim : GF192Word) (raw : ByteArray)
    (ok : makeVaultProof publicWords cells salt = some (claim, raw)) :
    let packet := vaultProofPacket claim raw
    packet.size = 1836 ∧
    bytesToWordsLEArray (packet.extract 0 24) = some (word192 claim) ∧
    packet.extract 24 1836 = raw ∧
    verifyWitnessFree (vaultStatement publicWords claim) (packet.extract 24 1836) = true ∧
    ∀ other, other ≠ claim →
      verifyWitnessFree (vaultStatement publicWords other) (packet.extract 24 1836) = false := by
  obtain ⟨_, _, size, _, valid, _⟩ := makeVaultProof_sound _ _ _ _ _ ok
  intro packet
  let prefixBytes := ByteArray.mk (wordsLE (word192 claim)).toArray
  have n : prefixBytes.size = 24 := by
    change (wordsLE (word192 claim)).toArray.size = _
    rw [List.size_toArray, wordsLE_len]
    rfl
  have suffix : packet.extract 24 1836 = raw :=
    ByteArray.extract_append_eq_right (a := prefixBytes) n.symm (by rw [n, size])
  have pre : packet.extract 0 24 = prefixBytes :=
    ByteArray.extract_append_eq_left (a := prefixBytes) (b := raw) n.symm
  rw [suffix, pre]
  refine ⟨?_, ?_, rfl, valid, ?_⟩
  · rw [vaultProofPacket_size, size]
  · exact bytesToWordsLE_wireField (word192 claim) (show 3 ≤ 512 by decide)
  · intro other ne
    exact reject_statement_change _ _ _ valid (.inr (Ne.symm ne))

theorem vaultProof_rejects_bad_descriptor (cells : List UInt64) (salt : Hash256) :
    makeVaultProof [] cells salt = none ∧
    makeVaultProof [1,256,0,0,0,0,0,0,0,0] cells salt = none := ⟨rfl, rfl⟩

end Aurora.Target.ChainPackage
end
