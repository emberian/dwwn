module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.AprofWords
public import Aurora.Exec.CircuitStageCodec
public import Aurora.Exec.JaggedOpening

/-!
# A single WHIR opening of the Mosaic polynomial

The root is a 384-bit digest. Evaluation points and values use the same
three-limb binary field as the circuit verifier. Only the stage section of
the circuit wire format is transmitted. Its geometry, the root, the point,
and the value come from the caller, which can therefore use the output of
the Mosaic sumcheck directly. The first oracle contains exactly one table.

The soundness statement isolates the two events of the scheduled WHIR
receiver. It makes no assumption that a particular digest uniquely determines
a table or that the transcript is a sequence of independent random coins.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section
namespace Aurora.Proof.VirtualSpartanMosaic

open Aurora.Prelude Aurora.Exec Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W Tab)
open Aurora.Exec.Scaled384 (Stage SaltSource Decoder)
open Aurora.Proof.JaggedRound (Table)

variable {k : Nat}

/-- Convert one Boolean table into the low-coordinate-first oracle consumed by WHIR. -/
@[expose] def mosaicOracleTable (G : Table W k) : Tab :=
  fun i => G (fun j => JaggedLayout.testBitNat i j.val)

theorem mosaicOracleTable_cube (G : Table W k) :
    JaggedPcsReduction.asCube k (mosaicOracleTable G) = G := by
  funext x
  change G (fun j => JaggedLayout.testBitNat (MBP.toNatBits x) j.val) = G x
  apply congrArg G
  funext j
  rw [JaggedLayout.testBitNat_toNatBits, dite_eq_left j.isLt]

/-- Every field point uses precisely the natural coordinate order of the packed table. -/
theorem mosaicOracleTable_total (G : Table W k) (z : Fin k → W) :
    Scaled.total [(gf192One, List.ofFn z)] (mosaicOracleTable G) =
      MBP.mle gf192RingModel G z := by
  have single : Scaled.total [(gf192One, List.ofFn z)] (mosaicOracleTable G) =
      Scaled.mle (List.ofFn z) (mosaicOracleTable G) :=
    (gf192RingModel.add_zero _).trans (gf192RingModel.one_mul _)
  rw [single, JaggedOpening.mle_eq, mosaicOracleTable_cube]

@[expose] def commitMosaic384 (G : Table W k) (salt : Nat → Digest384) : Digest384 :=
  (Scaled384.commitSalted k 2 salt [mosaicOracleTable G]).tree.root

/-- Up to five groups of four variables, with at most 256 rows and
depth at most 16 in each Merkle frontier. -/
@[expose] def mosaicOpeningByteCap : Nat := ((34 + 151 * defaultQueries128b) * 5) * 8

@[expose] def decodeMosaicOpening384 (k : Nat) (raw : ByteArray) : Option (List Stage) :=
  if 0 < k ∧ k ≤ 18 ∧ raw.size ≤ mosaicOpeningByteCap then
    match (WitnessFree.bytesToWordsLEArray raw).bind
        (Circuit384.Wire.readStages defaultQueries128b k k 2) with
    | some (stages, []) => some stages
    | _ => none
  else none

/-- Mode one opens one table, matching the single-table WHIR transcript. -/
@[expose] def mosaicOpeningSeed (root : Digest384) (z : Fin k → W) (v : W) : Digest384 :=
  Scaled.statement k defaultQueries128b 1 root (List.ofFn z) v

@[expose] def verifyMosaicOpening384 (raw : ByteArray) (root : Digest384)
    (z : Fin k → W) (v : W) : Bool :=
  match decodeMosaicOpening384 k raw with
  | none => false
  | some stages =>
    Scaled384.verifyScheduled k k 2 defaultQueries128b (mosaicOpeningSeed root z v)
      [(gf192One, List.ofFn z)] v [gf192One] root stages

theorem verifyMosaicOpening384_stages (raw : ByteArray) (root : Digest384)
    (z : Fin k → W) (v : W) (ok : verifyMosaicOpening384 raw root z v = true) :
    ∃ stages, decodeMosaicOpening384 k raw = some stages ∧
      Scaled384.verifyScheduled k k 2 defaultQueries128b (mosaicOpeningSeed root z v)
        [(gf192One, List.ofFn z)] v [gf192One] root stages = true := by
  unfold verifyMosaicOpening384 at ok
  cases h : decodeMosaicOpening384 k raw with
  | none => rw [h] at ok; contradiction
  | some stages =>
    rw [h] at ok
    exact ⟨stages, rfl, ok⟩

/-- The exact indices, path authentication, sampled folds and terminal equations of
the accepted byte stream, even for a root without a known preimage. -/
theorem verifyMosaicOpening384_trace (raw : ByteArray) (root : Digest384)
    (z : Fin k → W) (v : W) (ok : verifyMosaicOpening384 raw root z v = true) :
    ∃ stages, decodeMosaicOpening384 k raw = some stages ∧
      Scaled384.StageTrace defaultQueries128b k 2 (mosaicOpeningSeed root z v)
        [(gf192One, List.ofFn z)] v [gf192One] root stages := by
  obtain ⟨stages, read, checked⟩ := verifyMosaicOpening384_stages raw root z v ok
  exact ⟨stages, read, Scaled384.verifyScheduled_trace _ _ _ _ _ _ _ _ _ _ checked⟩

/-- A decoder for each child oracle and its salts is fixed throughout replay.
The event is on the proof actually parsed from the input bytes. -/
@[expose] def MosaicOpeningEvent (collision : Bool) (raw : ByteArray) (G : Table W k)
    (salt : Nat → Digest384) (z : Fin k → W) (v : W) (decode : Decoder)
    (decodeSalt : Nat → Digest384 → Nat → Digest384) : Prop :=
  let root := commitMosaic384 G salt
  ∃ stages, decodeMosaicOpening384 k raw = some stages ∧
    Scaled384.StageEventSalted collision decode decodeSalt defaultQueries128b k 2 salt
      (mosaicOpeningSeed root z v) [(gf192One, List.ofFn z)] v [gf192One]
      [mosaicOracleTable G] root stages

/-- Pointed soundness for every candidate table and leaf salt supply. -/
theorem verifyMosaicOpening384_sound (raw : ByteArray) (G : Table W k)
    (salt : Nat → Digest384) (z : Fin k → W) (v : W) (decode : Decoder)
    (decodeSalt : Nat → Digest384 → Nat → Digest384)
    (ok : verifyMosaicOpening384 raw (commitMosaic384 G salt) z v = true) :
    v = MBP.mle gf192RingModel G z ∨
      MosaicOpeningEvent false raw G salt z v decode decodeSalt ∨
      MosaicOpeningEvent true raw G salt z v decode decodeSalt := by
  obtain ⟨stages, read, checked⟩ := verifyMosaicOpening384_stages raw _ z v ok
  by_cases eq : v = MBP.mle gf192RingModel G z
  · exact .inl eq
  · have wrong : v ≠ Scaled.total [(gf192One, List.ofFn z)]
        (Scaled.weighted [gf192One] [mosaicOracleTable G]) := by
      rw [Scaled.weighted_one, mosaicOracleTable_total]
      exact eq
    have ev := Scaled384.steps_sound_salted k k 2 defaultQueries128b salt
      (mosaicOpeningSeed (commitMosaic384 G salt) z v) [(gf192One, List.ofFn z)]
      v [gf192One] [mosaicOracleTable G] (commitMosaic384 G salt) stages
      decode decodeSalt rfl checked wrong
    exact .inr (ev.imp (fun h => ⟨stages, read, h⟩) (fun h => ⟨stages, read, h⟩))

/-- Serialize an opening without duplicating the root, point, or claim. -/
@[expose] def proveMosaicOpening384 (G : Table W k) (salts : SaltSource)
    (z : Fin k → W) : ByteArray :=
  let f := mosaicOracleTable G
  let tree := Scaled384.commitSalted k 2 (salts 0) [f]
  let ws := [(gf192One, List.ofFn z)]
  let v := Scaled.total ws f
  let stages := Scaled384.proveScheduledSalted salts k 0 k 2 defaultQueries128b
    (mosaicOpeningSeed tree.tree.root z v) ws v [gf192One] tree f
  (wordsLE (stages.flatMap Circuit384.Wire.stageWords)).toByteArray

/-- Honest openings fit the byte budget, round-trip through the stage codec,
and verify against the original Boolean table's MLE. -/
theorem verifyMosaicOpening384_complete (G : Table W k) (salts : SaltSource)
    (z : Fin k → W) (lo : 0 < k) (hi : k ≤ 18) :
    verifyMosaicOpening384 (proveMosaicOpening384 G salts z) (commitMosaic384 G (salts 0))
      z (MBP.mle gf192RingModel G z) = true := by
  let f := mosaicOracleTable G
  let tree := Scaled384.commitSalted k 2 (salts 0) [f]
  let ws := [(gf192One, List.ofFn z)]
  let v := Scaled.total ws f
  let seed := mosaicOpeningSeed tree.tree.root z v
  let stages := Scaled384.proveScheduledSalted salts k 0 k 2 defaultQueries128b seed
    ws v [gf192One] tree f
  have lengths : ∀ t ∈ ws, t.2.length = k := by
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    change (List.ofFn z).length = k
    rw [List.length_ofFn]
  have ok := Scaled384.steps_complete_salted salts k 0 k 2 defaultQueries128b seed
    ws [gf192One] [f] lo (Nat.le_refl _) rfl lengths (by omega) (by decide)
  dsimp only at ok
  rw [Scaled.weighted_one] at ok
  have height : Scaled.remain k + 2 ≤ 16 := by
    change k - min 4 k + 2 ≤ 16
    omega
  obtain ⟨read, size⟩ := Circuit384.Wire.read_stages defaultQueries128b k k 2 5 seed ws v
    tree.tree.root stages lo (by omega) height (by decide) ok
  let raw := (wordsLE (stages.flatMap Circuit384.Wire.stageWords)).toByteArray
  have cap : raw.size ≤ mosaicOpeningByteCap := by
    unfold raw
    rw [List.size_toByteArray, wordsLE_len]
    exact Nat.mul_le_mul_right 8 size
  have parsed : decodeMosaicOpening384 k raw = some stages := by
    unfold raw
    rw [decodeMosaicOpening384, ite_eq_left (And.intro lo (And.intro hi cap)),
      WitnessFree.bytesToWordsLEArray_wordsLE, Option.bind_some, read]
  rw [← mosaicOracleTable_total G z]
  change verifyMosaicOpening384 raw tree.tree.root z v = true
  rw [verifyMosaicOpening384, parsed]
  exact ok

end Aurora.Proof.VirtualSpartanMosaic
end
