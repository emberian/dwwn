module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.KeccakBytes
public import Aurora.Core.Syntax

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

public section

namespace Aurora.Exec.KeccakDuplexMerkle

open Aurora.Core.Syntax

/-- Constructive pointed collision extractor scanning two aligned Merkle paths bottom-up and
returning the exact first colliding compression input pair `(in₁, in₂)` (`in₁ ≠ in₂`,
`H in₁.1 in₁.2 = H in₂.1 in₂.2`). Eliminates pigeonhole-vacuous `∃ x₁ y₁ x₂ y₂` existential
disjuncts on finite 256-bit and 384-bit digest types (`0 Classical.choice`). -/
@[expose] def extractMerkleCollision {D S : Type} (side : S → Bool) (sibling : S → D)
    (eq : D → D → Bool) (H : D → D → D) :
    D → D → List S → List S → Option ((D × D) × (D × D))
  | _, _, [], _ => none
  | _, _, _, [] => none
  | l₁, l₂, s₁ :: r₁, s₂ :: r₂ =>
    let in₁ := if side s₁ then (l₁, sibling s₁) else (sibling s₁, l₁)
    let in₂ := if side s₂ then (l₂, sibling s₂) else (sibling s₂, l₂)
    let n₁ := H in₁.1 in₁.2
    let n₂ := H in₂.1 in₂.2
    if !(eq in₁.1 in₂.1 && eq in₁.2 in₂.2) && eq n₁ n₂ then
      some (in₁, in₂)
    else
      extractMerkleCollision side sibling eq H n₁ n₂ r₁ r₂

theorem extractMerkleCollision_complete {D S : Type}
    (side : S → Bool) (sibling : S → D) (eq : D → D → Bool)
    (correct : ∀ a b, eq a b = true ↔ a = b) (H : D → D → D) :
    ∀ (p₁ p₂ : List S) (l₁ l₂ : D),
      p₁.map side = p₂.map side →
      Aurora.Prelude.computeMerkleRoot side sibling H l₁ p₁ =
        Aurora.Prelude.computeMerkleRoot side sibling H l₂ p₂ →
      l₁ ≠ l₂ →
      ∃ c₁ c₂ : D × D,
        extractMerkleCollision side sibling eq H l₁ l₂ p₁ p₂ = some (c₁, c₂) ∧
        c₁ ∈ Aurora.Prelude.merkleInputs side sibling H l₁ p₁ ∧
        c₂ ∈ Aurora.Prelude.merkleInputs side sibling H l₂ p₂ ∧
        c₁ ≠ c₂ ∧
        H c₁.1 c₁.2 = H c₂.1 c₂.2
  | [], [], _, _, _, hRoot, hNe => absurd hRoot hNe
  | [], _ :: _, _, _, hDirs, _, _ => by cases hDirs
  | _ :: _, [], _, _, hDirs, _, _ => by cases hDirs
  | s₁ :: r₁, s₂ :: r₂, l₁, l₂, hDirs, hRoot, hNe => by
    simp only [List.map, List.cons.injEq] at hDirs
    obtain ⟨hDirEq, hRestDirs⟩ := hDirs
    let in₁ : D × D := if side s₁ then (l₁, sibling s₁) else (sibling s₁, l₁)
    let in₂ : D × D := if side s₂ then (l₂, sibling s₂) else (sibling s₂, l₂)
    have hInNe : in₁ ≠ in₂ := by
      intro hEqIn
      cases hS₂ : side s₂ with
      | true =>
        have hS₁ : side s₁ = true := hDirEq.trans hS₂
        have : l₁ = l₂ := by simpa [in₁, in₂, hS₁, hS₂] using congrArg Prod.fst hEqIn
        exact hNe this
      | false =>
        have hS₁ : side s₁ = false := hDirEq.trans hS₂
        have : l₁ = l₂ := by simpa [in₁, in₂, hS₁, hS₂] using congrArg Prod.snd hEqIn
        exact hNe this
    have hPairEqFalse : (eq in₁.1 in₂.1 && eq in₁.2 in₂.2) = false := by
      cases hB : (eq in₁.1 in₂.1 && eq in₁.2 in₂.2) with
      | false => rfl
      | true =>
        rw [Bool.and_eq_true] at hB
        exact False.elim (hInNe (Prod.ext ((correct _ _).mp hB.1) ((correct _ _).mp hB.2)))
    have hStep₁ : (if side s₁ then H l₁ (sibling s₁) else H (sibling s₁) l₁) = H in₁.1 in₁.2 := by
      unfold in₁
      cases side s₁ <;> rfl
    have hStep₂ : (if side s₂ then H l₂ (sibling s₂) else H (sibling s₂) l₂) = H in₂.1 in₂.2 := by
      unfold in₂
      cases side s₂ <;> rfl
    simp only [Aurora.Prelude.computeMerkleRoot, hStep₁, hStep₂] at hRoot
    simp only [extractMerkleCollision]
    change ∃ c₁ c₂,
      (if (!(eq in₁.1 in₂.1 && eq in₁.2 in₂.2) && eq (H in₁.1 in₁.2) (H in₂.1 in₂.2)) = true then
        some (in₁, in₂)
       else extractMerkleCollision side sibling eq H (H in₁.1 in₁.2) (H in₂.1 in₂.2) r₁ r₂) =
        some (c₁, c₂) ∧ _
    rw [hPairEqFalse]
    cases hNext : eq (H in₁.1 in₁.2) (H in₂.1 in₂.2) with
    | true =>
      refine ⟨in₁, in₂, rfl, ?_, ?_, hInNe, (correct _ _).mp hNext⟩ <;>
        simp [Aurora.Prelude.merkleInputs, in₁, in₂]
    | false =>
      have hNextNe : H in₁.1 in₁.2 ≠ H in₂.1 in₂.2 :=
        fun hEqN => Bool.noConfusion (hNext.symm.trans ((correct _ _).mpr hEqN))
      obtain ⟨c₁, c₂, hEx, hMem₁, hMem₂, hCNe, hCEq⟩ :=
        extractMerkleCollision_complete side sibling eq correct H r₁ r₂
          (H in₁.1 in₁.2) (H in₂.1 in₂.2) hRestDirs hRoot hNextNe
      refine ⟨c₁, c₂, hEx, ?_, ?_, hCNe, hCEq⟩ <;>
        simp [Aurora.Prelude.merkleInputs, in₁, in₂, hMem₁, hMem₂]

open Aurora.Prelude (Digest384 MerkleStep384 verifyMerklePath384 Digest384Collision)

abbrev keccakCompress384 := Aurora.Prelude.defaultCompress384

/-- A full thirteen-word block is permuted without a capacity tag.
Only the final block uses the leaf tag in lane thirteen. -/
@[inline, expose] def leafFinal384 (st : KState) (pos : Nat) : KState :=
  let padded := xorRateLaneK st pos 0x0100
  let closed := xorRateLaneK padded 12 0x8000000000000000
  { closed with a13 := st.a13 ^^^ 0x0100 }

/-- The final rate and capacity lanes for any tail position. -/
theorem leafFinal384.markers (s : KState) (pos : Nat) :
    (leafFinal384 s pos).a12 = (xorRateLaneK s pos 0x0100).a12 ^^^ 0x8000000000000000 ∧
    (leafFinal384 s pos).a13 = s.a13 ^^^ 0x0100 :=
  ⟨rfl,rfl⟩

theorem leafFinal384_ne_absorb (st : KState) (w : UInt64) :
    leafFinal384 st 12 ≠ xorRateLaneK st 12 w := by
  intro eq
  have cap := (leafFinal384.markers st 12).2.symm.trans (congrArg (fun x : KState => x.a13) eq)
  change st.a13 ^^^ 0x0100 = st.a13 at cap
  have h := congrArg (fun x => st.a13 ^^^ x) cap
  simp only [← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor] at h
  exact (show (0x0100 : UInt64) ≠ 0 by decide) h

/-- The word transition shared by materialized and streaming leaves. -/
@[expose] def leafStep384 (state : KState × Nat) (w : UInt64) : KState × Nat :=
  let (s, i) := state
  let t := xorRateLaneK s i w
  if i = 12 then (keccakF1600 t, 0) else (t, i+1)

@[expose] def finishLeaf384 (state : KState × Nat) : Digest384 :=
  let (st, pos) := state
  let out := keccakF1600 (leafFinal384 st pos)
  ⟨out.a00, out.a01, out.a02, out.a03, out.a04, out.a05⟩

/-- Word-aligned leaves use the 13-word Keccak-384 rate and a zero domain
byte. The extra capacity tag distinguishes finalization from continuation.
Internal nodes remain standard Keccak-384 of two child digests. -/
@[expose] def keccakLeafHash384 (words : Array UInt64) : Digest384 :=
  finishLeaf384 (words.foldl leafStep384 (zeroKState, 0))

/-- Independent byte-oriented reference with the same finalization tag.
It only changes the capacity after all full message blocks have been absorbed. -/
@[expose] def framed384Bytes (msg : ByteArray) : Digest384 :=
  let off := (msg.size / 104) * 104
  let st := absorbTailBytesLoop msg off 0 (msg.size - off)
    ((List.range (msg.size / 104)).foldl (fun s i =>
      keccakF1600 (absorbTailBytesLoop msg (104*i) 0 104 s)) zeroKState)
  let rem := msg.size - off
  let padded := xorRateLaneK st (rem / 8) (1 <<< UInt64.ofNat (8 * (rem % 8)))
  let closed := xorRateLaneK padded 12 0x8000000000000000
  let out := keccakF1600 { closed with a13 := st.a13 ^^^ 0x0100 }
  ⟨out.a00, out.a01, out.a02, out.a03, out.a04, out.a05⟩

/-- Byte conformance at the rate boundary. Internal nodes contain two
48-byte digests. The leaf domain byte can share the last rate lane with
the closing bit or start the next block after a full 13-word block. -/
theorem keccak384_merkle_bytes :
    let bytes := hash256ToBytes ⟨1,2,3,4⟩ ++ hash256ToBytes ⟨5,6,7,8⟩ ++
      hash256ToBytes ⟨9,10,11,12⟩
    let payload : Array UInt64 := #[1,2,3,4,5,6,7,8,9,10,11,12]
    keccakCompress384 ⟨1,2,3,4,5,6⟩ ⟨7,8,9,10,11,12⟩ = keccak384Bytes bytes ∧
    keccakLeafHash384 payload = framed384Bytes (bytes.push 0) ∧
    keccakLeafHash384 (payload.push 13) =
      framed384Bytes ((bytes ++ ByteArray.mk #[13,0,0,0,0,0,0,0]).push 0) := by
  simp only [← Aurora.Prelude.digest384Eq_eq_true_iff]
  decide +kernel

structure ExecMerkleTree384 where
  height : Nat
  leaves : Array Digest384

@[expose] def buildMerkleTree384 (leaves : Array Digest384) : ExecMerkleTree384 :=
  ⟨Nat.log2 leaves.size, leaves⟩

@[expose] def parent384 (level : Nat → Digest384) (i : Nat) : Digest384 :=
  keccakCompress384 (level (2*i)) (level (2*i+1))

@[expose] def root384 : Nat → (Nat → Digest384) → Digest384
  | 0, level => level 0
  | h+1, level => root384 h (parent384 level)

@[expose] def ExecMerkleTree384.root (t : ExecMerkleTree384) : Digest384 :=
  root384 t.height (fun i => t.leaves.getD i default)

@[expose] def path384 : Nat → (Nat → Digest384) → Nat → List MerkleStep384
  | 0, _, _ => []
  | h+1, level, i =>
    (if i % 2 = 0 then MerkleStep384.mk (level (i+1)) true
     else MerkleStep384.mk (level (i-1)) false) :: path384 h (parent384 level) (i/2)

@[expose] def extractMerklePath384 (t : ExecMerkleTree384) (i : Nat) : List MerkleStep384 :=
  path384 t.height (fun j => t.leaves.getD j default) i

private theorem root384_path (h : Nat) (level : Nat → Digest384) (i : Nat) (hi : i < 2^h) :
    Aurora.Prelude.computeMerkleRoot384 keccakCompress384 (level i) (path384 h level i) =
      root384 h level := by
  induction h generalizing level i with
  | zero =>
    have : i = 0 := by omega
    subst i; rfl
  | succ h ih =>
    rw [Nat.pow_succ] at hi
    rw [root384, ← ih (parent384 level) (i/2) (by omega), path384]
    by_cases even : i % 2 = 0
    · rw [ite_eq_left even, show parent384 level (i/2) = keccakCompress384 (level i) (level (i+1)) from
        by unfold parent384; rw [show 2*(i/2) = i by omega]]
      rfl
    · rw [ite_eq_right even, show parent384 level (i/2) = keccakCompress384 (level (i-1)) (level i) from
        by unfold parent384; rw [show 2*(i/2)+1 = i by omega, show 2*(i/2) = i-1 by omega]]
      rfl

theorem extractMerklePath384_verifies (leaves : Array Digest384) (h i : Nat)
    (sz : leaves.size = 2^h) (hi : i < leaves.size) :
    verifyMerklePath384 keccakCompress384 leaves[i] (buildMerkleTree384 leaves).root
      (extractMerklePath384 (buildMerkleTree384 leaves) i) = true := by
  apply (Aurora.Prelude.digest384Eq_eq_true_iff _ _).mpr
  have he := root384_path h (fun j => leaves.getD j default) i (by omega)
  have hg : leaves.getD i default = leaves[i] := by simp [Array.getD, hi]
  rw [hg] at he
  simp only [buildMerkleTree384, ExecMerkleTree384.root, extractMerklePath384, sz, Nat.log2_two_pow]
  exact he

/-- Pointed non-vacuous 384-bit QROM Merkle binding theorem (`board#108` P0):
distinct verified leaves yield a concrete colliding input pair `(c₁, c₂)` computed by
`extractMerkleCollision` along the actual paths `p` and `q`. -/
theorem verifyPath384_binding_pointed (a b root : Digest384) (p q : List MerkleStep384)
    (dirs : p.map MerkleStep384.isRight = q.map MerkleStep384.isRight)
    (ha : verifyMerklePath384 keccakCompress384 a root p = true)
    (hb : verifyMerklePath384 keccakCompress384 b root q = true) :
    a = b ∨
      ∃ c₁ c₂ : Digest384 × Digest384,
        extractMerkleCollision MerkleStep384.isRight MerkleStep384.sibling
          Aurora.Prelude.digest384Eq keccakCompress384 a b p q = some (c₁, c₂) ∧
        c₁ ∈ Aurora.Prelude.merkleInputs MerkleStep384.isRight MerkleStep384.sibling
          keccakCompress384 a p ∧
        c₂ ∈ Aurora.Prelude.merkleInputs MerkleStep384.isRight MerkleStep384.sibling
          keccakCompress384 b q ∧
        c₁ ≠ c₂ ∧
        keccakCompress384 c₁.1 c₁.2 = keccakCompress384 c₂.1 c₂.2 := by
  by_cases hEq : a = b
  · exact Or.inl hEq
  · right
    have hRootEq :
        Aurora.Prelude.computeMerkleRoot MerkleStep384.isRight MerkleStep384.sibling
            keccakCompress384 a p =
          Aurora.Prelude.computeMerkleRoot MerkleStep384.isRight MerkleStep384.sibling
            keccakCompress384 b q :=
      ((Aurora.Prelude.digest384Eq_eq_true_iff _ _).mp ha).trans
        ((Aurora.Prelude.digest384Eq_eq_true_iff _ _).mp hb).symm
    exact extractMerkleCollision_complete MerkleStep384.isRight MerkleStep384.sibling
      Aurora.Prelude.digest384Eq Aurora.Prelude.digest384Eq_eq_true_iff
      keccakCompress384 p q a b dirs hRootEq hEq

theorem verifyPath384_binding (a b root : Digest384) (p q : List MerkleStep384)
    (dirs : p.map MerkleStep384.isRight = q.map MerkleStep384.isRight)
    (ha : verifyMerklePath384 keccakCompress384 a root p = true)
    (hb : verifyMerklePath384 keccakCompress384 b root q = true) :
    a = b ∨ Digest384Collision keccakCompress384 := by
  rcases verifyPath384_binding_pointed a b root p q dirs ha hb with hEq | ⟨c₁, c₂, _, _, _, hNe, hCol⟩
  · exact Or.inl hEq
  · refine Or.inr ⟨c₁.1, c₁.2, c₂.1, c₂.2, ?_, hCol⟩
    by_cases h1 : c₁.1 = c₂.1
    · exact Or.inr fun h2 => hNe (Prod.ext h1 h2)
    · exact Or.inl h1


end Aurora.Exec.KeccakDuplexMerkle
