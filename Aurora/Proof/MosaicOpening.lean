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

/-- The words absorbed after the root: dimension, table count (one), query count, the claimed
value and the point. -/
@[expose] def mosaicOpeningFrame (z : Fin k → W) (v : W) : List UInt64 :=
  [UInt64.ofNat k, UInt64.ofNat 1, UInt64.ofNat defaultQueries128b] ++
    (v :: List.ofFn z).flatMap Scaled.limbs

/-- Mode one opens one table, matching the single-table WHIR transcript. -/
@[expose] def mosaicOpeningSeed (root : Digest384) (z : Fin k → W) (v : W) : Digest384 :=
  Scaled.statement k defaultQueries128b 1 root (List.ofFn z) v

theorem mosaicOpeningSeed_eq_step (root : Digest384) (z : Fin k → W) (v : W) :
    mosaicOpeningSeed root z v =
      CircuitFS.step root 0x57484952 (mosaicOpeningFrame z v) := rfl

private theorem digestWords_append_inj (a b : Digest384) (xs ys : List UInt64)
    (h : CircuitFS.words a ++ xs = CircuitFS.words b ++ ys) : a = b ∧ xs = ys := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5⟩
  simp only [CircuitFS.words, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

private theorem limbs_list_inj :
    ∀ (as bs : List W),
      as.length = bs.length →
      as.flatMap Scaled.limbs = bs.flatMap Scaled.limbs →
      as = bs
  | [], [], _, _ => rfl
  | [], _ :: _, hLen, _ => by cases hLen
  | _ :: _, [], hLen, _ => by cases hLen
  | ⟨a0, a1, a2⟩ :: as, ⟨b0, b1, b2⟩ :: bs, hLen, hEq => by
    simp only [List.flatMap_cons, Scaled.limbs, List.cons_append, List.nil_append,
      List.cons.injEq] at hEq
    obtain ⟨rfl, rfl, rfl, hTail⟩ := hEq
    rw [limbs_list_inj as bs (Nat.succ.inj hLen) hTail]

/-- The duplex sponge input `(CircuitFS.words root ++ mosaicOpeningFrame z v)` uniquely
determines the root digest, the ambient dimension `k` (via word-list length `12 + 3 * k`,
with no `k ≤ 18` cap needed), the claimed value `v`, and every evaluation coordinate `z`. -/
theorem mosaicOpeningFrame_full_injective {k₁ k₂ : Nat}
    (root₁ root₂ : Digest384) (z₁ : Fin k₁ → W) (z₂ : Fin k₂ → W) (v₁ v₂ : W)
    (h : CircuitFS.words root₁ ++ mosaicOpeningFrame z₁ v₁ =
         CircuitFS.words root₂ ++ mosaicOpeningFrame z₂ v₂) :
    root₁ = root₂ ∧ k₁ = k₂ ∧ v₁ = v₂ ∧ HEq z₁ z₂ := by
  obtain ⟨hRoot, hFrame⟩ := digestWords_append_inj root₁ root₂ _ _ h
  have hLen₁ : (mosaicOpeningFrame z₁ v₁).length = 3 + 3 * (1 + k₁) := by
    unfold mosaicOpeningFrame
    rw [List.length_append, Circuit384.Wire.flat_size Scaled.limbs 3 _ (fun _ _ => rfl)]
    simp only [List.length_cons, List.length_nil, List.length_ofFn] <;> omega
  have hLen₂ : (mosaicOpeningFrame z₂ v₂).length = 3 + 3 * (1 + k₂) := by
    unfold mosaicOpeningFrame
    rw [List.length_append, Circuit384.Wire.flat_size Scaled.limbs 3 _ (fun _ _ => rfl)]
    simp only [List.length_cons, List.length_nil, List.length_ofFn] <;> omega
  have hLenEq := congrArg List.length hFrame
  rw [hLen₁, hLen₂] at hLenEq
  have hk : k₁ = k₂ := by omega
  subst hk
  unfold mosaicOpeningFrame at hFrame
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hFrame
  have hVals := limbs_list_inj (v₁ :: List.ofFn z₁) (v₂ :: List.ofFn z₂)
    (by simp only [List.length_cons, List.length_ofFn]) hFrame.2.2.2
  obtain ⟨hv, hzList⟩ := List.cons.inj hVals
  have hz : z₁ = z₂ := by
    funext i
    have e := congrArg (fun l : List W => l[i.val]?) hzList
    simpa only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] using e
  exact ⟨hRoot, rfl, hv, heq_of_eq hz⟩

/-- Any two distinct `(root, k, z, v)` Mosaic opening statements yield distinct Fiat–Shamir
initial seeds unless `CircuitFS.step` collides on two distinct duplex sponge frames. -/
theorem mosaicOpeningSeed_binding {k₁ k₂ : Nat}
    (root₁ root₂ : Digest384) (z₁ : Fin k₁ → W) (z₂ : Fin k₂ → W) (v₁ v₂ : W)
    (h : mosaicOpeningSeed root₁ z₁ v₁ = mosaicOpeningSeed root₂ z₂ v₂) :
    (root₁ = root₂ ∧ k₁ = k₂ ∧ v₁ = v₂ ∧ HEq z₁ z₂) ∨
    (CircuitFS.words root₁ ++ mosaicOpeningFrame z₁ v₁ ≠
      CircuitFS.words root₂ ++ mosaicOpeningFrame z₂ v₂ ∧
     CircuitFS.step root₁ 0x57484952 (mosaicOpeningFrame z₁ v₁) =
      CircuitFS.step root₂ 0x57484952 (mosaicOpeningFrame z₂ v₂)) := by
  by_cases hSame :
      CircuitFS.words root₁ ++ mosaicOpeningFrame z₁ v₁ =
      CircuitFS.words root₂ ++ mosaicOpeningFrame z₂ v₂
  · exact .inl (mosaicOpeningFrame_full_injective root₁ root₂ z₁ z₂ v₁ v₂ hSame)
  · exact .inr ⟨hSame, h⟩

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

/-- Explicit malformed-wire and out-of-range geometry rejection: `verifyMosaicOpening384`
unconditionally rejects dimension `k = 0`, dimensions `k > 18`, proofs exceeding
`mosaicOpeningByteCap`, and unaligned byte streams (`raw.size % 8 ≠ 0`). -/
theorem verifyMosaicOpening384_rejects_malformed (raw : ByteArray) (root : Digest384)
    (z : Fin k → W) (v : W)
    (hBad : k = 0 ∨ 18 < k ∨ mosaicOpeningByteCap < raw.size ∨ raw.size % 8 ≠ 0) :
    verifyMosaicOpening384 raw root z v = false := by
  unfold verifyMosaicOpening384 decodeMosaicOpening384
  rcases hBad with hk0 | hkHi | hCap | hAlign
  · rw [ite_eq_right (fun h => by omega)]
  · rw [ite_eq_right (fun h => by omega)]
  · rw [ite_eq_right (fun h => by omega)]
  · by_cases hBounds : 0 < k ∧ k ≤ 18 ∧ raw.size ≤ mosaicOpeningByteCap
    · rw [ite_eq_left hBounds, (WitnessFree.bytesToWordsLEArray_none raw).mpr hAlign]
      rfl
    · rw [ite_eq_right hBounds]

/-- Statement-bound soundness for `verifyMosaicOpening384`: acceptance guarantees
1. `0 < k ∧ k ≤ 18 ∧ raw.size ≤ mosaicOpeningByteCap ∧ raw.size % 8 = 0`;
2. `StageTrace` seeded from `CircuitFS.step root 0x57484952 (mosaicOpeningFrame z v)`;
3. Cross-statement seed binding against every `(k₀, root₀, z₀, v₀)` up to an explicit
   `CircuitFS.step` duplex sponge collision; and
4. Pointed evaluation truth `v = MBP.mle gf192RingModel G z` or a `MosaicOpeningEvent`
   on the parsed stage stream. -/
theorem verifyMosaicOpening384_statement_bound_sound (raw : ByteArray) (G : Table W k)
    (salt : Nat → Digest384) (z : Fin k → W) (v : W) (decode : Decoder)
    (decodeSalt : Nat → Digest384 → Nat → Digest384)
    (ok : verifyMosaicOpening384 raw (commitMosaic384 G salt) z v = true) :
    let root := commitMosaic384 G salt
    (0 < k ∧ k ≤ 18 ∧ raw.size ≤ mosaicOpeningByteCap ∧ raw.size % 8 = 0) ∧
    (∃ stages, decodeMosaicOpening384 k raw = some stages ∧
      Scaled384.StageTrace defaultQueries128b k 2
        (CircuitFS.step root 0x57484952 (mosaicOpeningFrame z v))
        [(gf192One, List.ofFn z)] v [gf192One] root stages) ∧
    (∀ {k₀ : Nat} (root₀ : Digest384) (z₀ : Fin k₀ → W) (v₀ : W),
      mosaicOpeningSeed root₀ z₀ v₀ = mosaicOpeningSeed root z v →
      (root₀ = root ∧ k₀ = k ∧ v₀ = v ∧ HEq z₀ z) ∨
      (CircuitFS.words root₀ ++ mosaicOpeningFrame z₀ v₀ ≠
        CircuitFS.words root ++ mosaicOpeningFrame z v ∧
       CircuitFS.step root₀ 0x57484952 (mosaicOpeningFrame z₀ v₀) =
        CircuitFS.step root 0x57484952 (mosaicOpeningFrame z v))) ∧
    (v = MBP.mle gf192RingModel G z ∨
      MosaicOpeningEvent false raw G salt z v decode decodeSalt ∨
      MosaicOpeningEvent true raw G salt z v decode decodeSalt) := by
  intro root
  have hBounds : 0 < k ∧ k ≤ 18 ∧ raw.size ≤ mosaicOpeningByteCap ∧ raw.size % 8 = 0 := by
    obtain ⟨stages, hRead, _⟩ := verifyMosaicOpening384_stages raw root z v ok
    unfold decodeMosaicOpening384 at hRead
    by_cases hB : 0 < k ∧ k ≤ 18 ∧ raw.size ≤ mosaicOpeningByteCap
    · rw [ite_eq_left hB] at hRead
      have hAlign : raw.size % 8 = 0 := by
        apply Decidable.byContradiction
        intro hNe
        rw [(WitnessFree.bytesToWordsLEArray_none raw).mpr hNe] at hRead
        cases hRead
      exact ⟨hB.1, hB.2.1, hB.2.2, hAlign⟩
    · rw [ite_eq_right hB] at hRead
      cases hRead
  exact ⟨hBounds,
    verifyMosaicOpening384_trace raw root z v ok,
    fun root₀ z₀ v₀ hSeed => mosaicOpeningSeed_binding root₀ root z₀ z v₀ v hSeed,
    verifyMosaicOpening384_sound raw G salt z v decode decodeSalt ok⟩

/-- Closed `GF192Word` non-vacuity witness at `k = 2` verifying `proveMosaicOpening384`,
`verifyMosaicOpening384_complete`, `verifyMosaicOpening384_trace`, `mosaicOracleTable_cube`,
`mosaicOracleTable_total`, malformed-wire rejections, and distinct statement frames. -/
theorem mosaicOpening384_gf192_witness :
    let G : Table W 2 := fun x =>
      if x ⟨0, by decide⟩ then
        (if x ⟨1, by decide⟩ then ⟨13, 2, 0⟩ else ⟨7, 1, 0⟩)
      else
        (if x ⟨1, by decide⟩ then ⟨5, 0, 1⟩ else ⟨3, 0, 0⟩)
    let salts : SaltSource := fun s r =>
      ⟨UInt64.ofNat (s + 1), UInt64.ofNat (r + 10), 3, 4, 5, 6⟩
    let z : Fin 2 → W := fun i => if i.val = 0 then ⟨2, 1, 0⟩ else ⟨9, 0, 1⟩
    let zAlt : Fin 2 → W := fun _ => gf192Zero
    let v := MBP.mle gf192RingModel G z
    let root := commitMosaic384 G (salts 0)
    let raw := proveMosaicOpening384 G salts z
    JaggedPcsReduction.asCube 2 (mosaicOracleTable G) = G ∧
    Scaled.total [(gf192One, List.ofFn z)] (mosaicOracleTable G) = v ∧
    v ≠ gf192Zero ∧
    verifyMosaicOpening384 raw root z v = true ∧
    (∃ stages, decodeMosaicOpening384 2 raw = some stages ∧
      Scaled384.StageTrace defaultQueries128b 2 2 (mosaicOpeningSeed root z v)
        [(gf192One, List.ofFn z)] v [gf192One] root stages) ∧
    verifyMosaicOpening384 (k := 0) raw root Fin.elim0 v = false ∧
    verifyMosaicOpening384 (k := 19) raw root (fun _ => gf192One) v = false ∧
    verifyMosaicOpening384 (ByteArray.mk #[1, 2, 3]) root z v = false ∧
    mosaicOpeningFrame z v ≠ mosaicOpeningFrame zAlt v ∧
    mosaicOpeningFrame z v ≠ mosaicOpeningFrame z gf192Zero := by
  intro G salts z zAlt v root raw
  have hOk : verifyMosaicOpening384 raw root z v = true :=
    verifyMosaicOpening384_complete G salts z (by decide) (by decide)
  have hVNe : v ≠ gf192Zero := by
    intro hZero
    have hW0 : v.w0 = 0 := congrArg GF192Word.w0 hZero
    revert hW0
    decide
  have hFramePt : mosaicOpeningFrame z v ≠ mosaicOpeningFrame zAlt v := by
    intro hEq
    have hInj := mosaicOpeningFrame_full_injective root root z zAlt v v
      (congrArg (CircuitFS.words root ++ ·) hEq)
    have hz0 : z ⟨0, by decide⟩ = zAlt ⟨0, by decide⟩ :=
      congrFun (eq_of_heq hInj.2.2.2) ⟨0, by decide⟩
    exact absurd (congrArg GF192Word.w0 hz0) (by decide)
  have hFrameVal : mosaicOpeningFrame z v ≠ mosaicOpeningFrame z gf192Zero := by
    intro hEq
    have hInj := mosaicOpeningFrame_full_injective root root z z v gf192Zero
      (congrArg (CircuitFS.words root ++ ·) hEq)
    exact hVNe hInj.2.2.1
  exact ⟨mosaicOracleTable_cube G,
    mosaicOracleTable_total G z,
    hVNe,
    hOk,
    verifyMosaicOpening384_trace raw root z v hOk,
    verifyMosaicOpening384_rejects_malformed raw root Fin.elim0 v (.inl rfl),
    verifyMosaicOpening384_rejects_malformed raw root (fun _ => gf192One) v (.inr (.inl (by decide))),
    verifyMosaicOpening384_rejects_malformed (ByteArray.mk #[1, 2, 3]) root z v
      (.inr (.inr (.inr (by decide)))),
    hFramePt,
    hFrameVal⟩

end Aurora.Proof.VirtualSpartanMosaic
end
