module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.KeccakDuplexMerkle.DuplexSponge

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

public section

namespace Aurora.Exec.KeccakDuplexMerkle

open Aurora.Core.Syntax

/-! ## 3. Domain-Separated `keccakCompress256`, Flat `ExecMerkleTree256`, & `SteinerMultiproof256` -/

/-- Canonical all-zero 256-bit sentinel digest. -/
@[inline, expose] def zeroHash256 : Hash256 := ⟨0, 0, 0, 0⟩

/-- The rate carries the zero domain byte followed by Keccak pad10*1.
Tag the first capacity lane too, so that a final block has a different
permutation input from an ordinary full block at the same prefix. -/
@[inline, expose] def leafFinal256 (d : ExecDuplex) : KState :=
  let s := xorRateLaneK d.st d.pos 0x0100
  { s with a16 := s.a16 ^^^ 0x8000000000000000, a17 := (framed d 0x0100).st.a17 }

/-- The final rate and capacity lanes for any tail position. -/
theorem leafFinal256.markers (d : ExecDuplex) :
    (leafFinal256 d).a16 = (xorRateLaneK d.st d.pos 0x0100).a16 ^^^ 0x8000000000000000 ∧
    (leafFinal256 d).a17 = d.st.a17 ^^^ 0x0100 :=
  ⟨rfl,rfl⟩

/-- Even when both padding bytes fit in the last lane, no seventeenth
data word can give the same permutation input as finalizing the prefix. -/
theorem leafFinal256_ne_absorb (s : KState) (w : UInt64) :
    leafFinal256 ⟨s,16⟩ ≠ xorRateLaneK s 16 w := by
  intro eq
  have cap := (leafFinal256.markers ⟨s,16⟩).2.symm.trans (congrArg (fun x : KState => x.a17) eq)
  apply framed_capacity_distinct ⟨s,16⟩ 0x0100 0 (by decide)
  change s.a17 ^^^ 0x0100 = s.a17 ^^^ 0
  rw [UInt64.xor_zero]
  exact cap

/-- Word-aligned leaf input for both the scalar and packet permutations. -/
@[inline, expose] def leafInput256 (words : Array UInt64) : KState :=
  leafFinal256 (execDuplexAbsorbWords execDuplexInit words)

@[expose] def keccakLeafHash256 (words : Array UInt64) : Hash256 :=
  let out := keccakF1600 (leafInput256 words)
  ⟨out.a00, out.a01, out.a02, out.a03⟩

/-- Domain-separated (`0x01`) 2-to-1 Merkle compression executing a single 1-block `keccakF1600`
over `left (32 B) || right (32 B) || 0x01 (domain) || 0x01 (Keccak pad) || 0x00* || 0x80`. -/
@[inline, expose] def keccakCompress256 (left right : Hash256) : Hash256 :=
  Aurora.Prelude.defaultCompress256 left right

/-- Flat 1-indexed binary heap Merkle tree (`nodes.size = 2 * 2^height`, root at `nodes[1]`,
leaf `i` at `nodes[2^height + i]`). -/
structure ExecMerkleTree256 where
  height : Nat
  nodes  : Array Hash256
  deriving DecidableEq, Repr, Inhabited

/-- Root digest of an `ExecMerkleTree256` (`nodes[1]`). -/
@[inline, expose] def ExecMerkleTree256.root (tree : ExecMerkleTree256) : Hash256 :=
  tree.nodes.getD 1 zeroHash256

/-- Top-level root accessor matching the Brick C-Prove API. -/
@[inline, expose] def merkleRoot (tree : ExecMerkleTree256) : Hash256 :=
  tree.root

/-- Fill internal heap nodes `p` from `k` down to `1`: `nodes[p] := keccakCompress256 nodes[2*p] nodes[2*p+1]`. -/
@[expose] def fillMerkleInternal : Nat → Array Hash256 → Array Hash256
  | 0, nodes => nodes
  | p + 1, nodes =>
    let idx := p + 1
    let left := nodes.getD (2 * idx) zeroHash256
    let right := nodes.getD (2 * idx + 1) zeroHash256
    let nodes' := nodes.setIfInBounds idx (keccakCompress256 left right)
    fillMerkleInternal p nodes'

/-- Copy `n` leaves into positions `n .. 2*n - 1` of a flat `2*n`-element heap array. -/
@[expose] def initMerkleNodesLoop (leaves : Array Hash256) (n i : Nat)
    (nodes : Array Hash256) : Array Hash256 :=
  if _ : i < n then
    initMerkleNodesLoop leaves n (i + 1) (nodes.push (leaves.getD i zeroHash256))
  else
    nodes
termination_by n - i

/-- Build a flat `Array Hash256` Merkle tree from `leaves` (`leaves.size = 2^h`). -/
@[expose] def buildMerkleTree256 (leaves : Array Hash256) : ExecMerkleTree256 :=
  if leaves.size == 0 then
    ⟨0, #[zeroHash256, zeroHash256]⟩
  else
    let h := Nat.log2 leaves.size
    let n := 2 ^ h
    let prefixArr := Array.replicate n zeroHash256
    let withLeaves := initMerkleNodesLoop leaves n 0 prefixArr
    let filled := fillMerkleInternal (n - 1) withLeaves
    ⟨h, filled⟩

/-- Extract `rem` Merkle sibling steps climbing from heap position `pos` to `pos / 2^rem`.
Follows `Syntax.lean`'s convention: `isRight = true` means sibling is on the RIGHT (`pos % 2 == 0`). -/
@[expose] def extractPathAux (nodes : Array Hash256) : Nat → Nat → List MerkleStep256
  | 0, _ => []
  | rem + 1, pos =>
    let isRight := (pos % 2 == 0)
    let sibPos := if isRight then pos + 1 else pos - 1
    { sibling := nodes.getD sibPos zeroHash256, isRight := isRight } ::
      extractPathAux nodes rem (pos / 2)

/-- Extract the binary Merkle authentication path for leaf `idx` from `tree`. -/
@[expose] def extractMerklePath256 (tree : ExecMerkleTree256) (idx : Nat) : List MerkleStep256 :=
  extractPathAux tree.nodes tree.height (2 ^ tree.height + idx)

/-! ### Proof of `extractMerklePath256_verifies` -/

private theorem array_getD_eq_getElem (a : Array Hash256) (i : Nat) (h : i < a.size) :
    a.getD i zeroHash256 = a[i] := by
  simp [Array.getD, h]

private theorem array_setIfInBounds_size (a : Array Hash256) (i : Nat) (v : Hash256) :
    (a.setIfInBounds i v).size = a.size := by
  simp [Array.size_setIfInBounds]

private theorem array_getD_setIfInBounds_self (a : Array Hash256) (i : Nat) (v : Hash256)
    (hi : i < a.size) :
    (a.setIfInBounds i v).getD i zeroHash256 = v := by
  have hSize : i < (a.setIfInBounds i v).size := by rw [array_setIfInBounds_size]; exact hi
  rw [array_getD_eq_getElem _ _ hSize, Array.getElem_setIfInBounds_self]

private theorem array_getD_setIfInBounds_ne (a : Array Hash256) (i j : Nat) (v : Hash256)
    (hNe : i ≠ j) :
    (a.setIfInBounds i v).getD j zeroHash256 = a.getD j zeroHash256 := by
  by_cases hj : j < a.size
  · have hj' : j < (a.setIfInBounds i v).size := by rw [array_setIfInBounds_size]; exact hj
    rw [array_getD_eq_getElem _ _ hj', array_getD_eq_getElem _ _ hj,
        Array.getElem_setIfInBounds_ne hj hNe]
  · simp [Array.getD, hj]

private theorem initMerkleNodesLoop_size (leaves : Array Hash256) (n : Nat) :
    ∀ (i : Nat) (acc : Array Hash256), i ≤ n →
    (initMerkleNodesLoop leaves n i acc).size = acc.size + (n - i) := by
  intro i acc hi
  unfold initMerkleNodesLoop
  split
  · rename_i hlt
    have ih := initMerkleNodesLoop_size leaves n (i + 1) (acc.push (leaves.getD i zeroHash256)) (by omega)
    rw [ih, Array.size_push]
    omega
  · omega
termination_by i => n - i

private theorem initMerkleNodesLoop_getD (leaves : Array Hash256) (n : Nat) :
    ∀ (i : Nat) (acc : Array Hash256), i ≤ n →
    (∀ j : Nat, j < i → acc.getD (n + j) zeroHash256 = leaves.getD j zeroHash256) →
    acc.size = n + i →
    ∀ j : Nat, j < n →
      (initMerkleNodesLoop leaves n i acc).getD (n + j) zeroHash256 = leaves.getD j zeroHash256 := by
  intro i acc hi hPrev hSize j hj
  unfold initMerkleNodesLoop
  split
  · rename_i hlt
    apply initMerkleNodesLoop_getD leaves n (i + 1) (acc.push (leaves.getD i zeroHash256)) (by omega)
    · intro k hk
      by_cases hki : k = i
      · subst hki
        have hLt : n + k < (acc.push (leaves.getD k zeroHash256)).size := by
          rw [Array.size_push]; omega
        rw [array_getD_eq_getElem _ _ hLt]
        simp [Array.getElem_push, hSize]
      · have hLtOld : n + k < acc.size := by omega
        have hLtNew : n + k < (acc.push (leaves.getD i zeroHash256)).size := by
          rw [Array.size_push]; omega
        rw [array_getD_eq_getElem _ _ hLtNew, Array.getElem_push_lt hLtOld,
            ← array_getD_eq_getElem _ _ hLtOld]
        exact hPrev k (by omega)
    · rw [Array.size_push]; omega
    · exact hj
  · exact hPrev j (by omega)
termination_by i => n - i

private theorem fillMerkleInternal_size :
    ∀ (k : Nat) (nodes : Array Hash256),
    (fillMerkleInternal k nodes).size = nodes.size
  | 0, _ => rfl
  | p + 1, nodes => by
    unfold fillMerkleInternal
    dsimp only
    rw [fillMerkleInternal_size p, array_setIfInBounds_size]

private theorem fillMerkleInternal_gt_unchanged :
    ∀ (k : Nat) (nodes : Array Hash256) (j : Nat), k < j →
    (fillMerkleInternal k nodes).getD j zeroHash256 = nodes.getD j zeroHash256
  | 0, _, _, _ => rfl
  | p + 1, nodes, j, hkj => by
    unfold fillMerkleInternal
    dsimp only
    rw [fillMerkleInternal_gt_unchanged p _ j (by omega),
        array_getD_setIfInBounds_ne _ (p + 1) j _ (by omega)]

private theorem fillMerkleInternal_inv :
    ∀ (k : Nat) (nodes : Array Hash256),
    k < nodes.size →
    ∀ p : Nat, 1 ≤ p → p ≤ k →
      (fillMerkleInternal k nodes).getD p zeroHash256 =
        keccakCompress256
          ((fillMerkleInternal k nodes).getD (2 * p) zeroHash256)
          ((fillMerkleInternal k nodes).getD (2 * p + 1) zeroHash256)
  | 0, _, _, p, h1, h2 => by omega
  | k + 1, nodes, hkLt, p, hp1, hpk => by
    unfold fillMerkleInternal
    dsimp only
    let idx := k + 1
    let v := keccakCompress256 (nodes.getD (2 * idx) zeroHash256) (nodes.getD (2 * idx + 1) zeroHash256)
    let nodes' := nodes.setIfInBounds idx v
    by_cases hEq : p = idx
    · subst hEq
      have hLeft : (fillMerkleInternal k nodes').getD (2 * idx) zeroHash256 =
          nodes.getD (2 * idx) zeroHash256 := by
        rw [fillMerkleInternal_gt_unchanged k nodes' (2 * idx) (by omega),
            array_getD_setIfInBounds_ne nodes idx (2 * idx) v (by omega)]
      have hRight : (fillMerkleInternal k nodes').getD (2 * idx + 1) zeroHash256 =
          nodes.getD (2 * idx + 1) zeroHash256 := by
        rw [fillMerkleInternal_gt_unchanged k nodes' (2 * idx + 1) (by omega),
            array_getD_setIfInBounds_ne nodes idx (2 * idx + 1) v (by omega)]
      rw [fillMerkleInternal_gt_unchanged k nodes' idx (by omega),
          array_getD_setIfInBounds_self nodes idx v hkLt, hLeft, hRight]
    · have hk' : k < nodes'.size := by rw [array_setIfInBounds_size]; omega
      exact fillMerkleInternal_inv k nodes' hk' p hp1 (by omega)

private theorem computeMerkleRoot256_extractPathAux (nodes : Array Hash256) (n : Nat)
    (hHeap : ∀ p : Nat, 1 ≤ p → p < n →
      nodes.getD p zeroHash256 =
        keccakCompress256 (nodes.getD (2 * p) zeroHash256) (nodes.getD (2 * p + 1) zeroHash256)) :
    ∀ (rem pos : Nat), 2 ^ rem ≤ pos → pos < 2 * n →
      computeMerkleRoot256 keccakCompress256 (nodes.getD pos zeroHash256)
        (extractPathAux nodes rem pos) =
      nodes.getD (pos / 2 ^ rem) zeroHash256
  | 0, pos, _, _ => by
    simp [extractPathAux, computeMerkleRoot256, Aurora.Prelude.computeMerkleRoot]
  | rem + 1, pos, hGe, hLt => by
    unfold extractPathAux computeMerkleRoot256 Aurora.Prelude.computeMerkleRoot
    dsimp only
    have hPowPos : 0 < 2 ^ rem := Nat.two_pow_pos rem
    have hParGe1 : 1 ≤ pos / 2 := by
      have : 2 * 2 ^ rem ≤ pos := by
        calc 2 * 2 ^ rem = 2 ^ (rem + 1) := by rw [Nat.pow_succ]; omega
          _ ≤ pos := hGe
      omega
    have hParLt : pos / 2 < n := by omega
    have hParEq := hHeap (pos / 2) hParGe1 hParLt
    have parent :
        (if (pos % 2 == 0) = true then
          keccakCompress256 (nodes.getD pos zeroHash256)
            (nodes.getD (if (pos % 2 == 0) = true then pos+1 else pos-1) zeroHash256)
        else keccakCompress256
          (nodes.getD (if (pos % 2 == 0) = true then pos+1 else pos-1) zeroHash256)
          (nodes.getD pos zeroHash256)) = nodes.getD (pos / 2) zeroHash256 := by
      rw [hParEq]
      split <;> rename_i hc
      · have e := beq_iff_eq.mp hc
        rw [show 2 * (pos / 2) = pos by omega]
      · have e : pos % 2 ≠ 0 := fun he => hc (beq_iff_eq.mpr he)
        rw [show 2 * (pos / 2) + 1 = pos by omega, show 2 * (pos / 2) = pos - 1 by omega]
    rw [parent]
    have hRecGe : 2 ^ rem ≤ pos / 2 := by
      have : 2 * 2 ^ rem ≤ pos := by
        calc 2 * 2 ^ rem = 2 ^ (rem + 1) := by rw [Nat.pow_succ]; omega
          _ ≤ pos := hGe
      omega
    have hRecLt : pos / 2 < 2 * n := by omega
    rw [← show computeMerkleRoot256 keccakCompress256 = Aurora.Prelude.computeMerkleRoot Aurora.Prelude.MerkleStep256.isRight Aurora.Prelude.MerkleStep256.sibling keccakCompress256 by rfl,
        computeMerkleRoot256_extractPathAux nodes n hHeap rem (pos / 2) hRecGe hRecLt,
        Nat.div_div_eq_div_mul, Nat.mul_comm 2 (2 ^ rem), ← Nat.pow_succ]

private theorem log2_two_pow (h : Nat) : Nat.log2 (2 ^ h) = h := by
  exact Nat.log2_two_pow

/-- A single invariant shared by ordinary paths and deduplicated openings. -/
theorem buildMerkleTree256_spec (leaves : Array Hash256) (h : Nat) (hSize : leaves.size = 2^h) :
    let tree := buildMerkleTree256 leaves
    tree.height = h ∧
    (∀ idx, idx < leaves.size → tree.nodes.getD (2^h + idx) zeroHash256 = leaves.getD idx zeroHash256) ∧
    (∀ p, 1 ≤ p → p < 2^h → tree.nodes.getD p zeroHash256 =
      keccakCompress256 (tree.nodes.getD (2*p) zeroHash256) (tree.nodes.getD (2*p+1) zeroHash256)) := by
  have hPowPos : 0 < 2 ^ h := Nat.two_pow_pos h
  have hNe0 : (leaves.size == 0) = false := by
    cases hb : (leaves.size == 0)
    · rfl
    · exfalso; have := beq_iff_eq.mp hb; omega
  unfold buildMerkleTree256
  rw [hNe0]
  simp only [Bool.false_eq_true, ↓reduceIte, hSize, log2_two_pow]
  let n := 2 ^ h
  let withLeaves := initMerkleNodesLoop leaves n 0 (Array.replicate n zeroHash256)
  let filled := fillMerkleInternal (n - 1) withLeaves
  have hWithSize : withLeaves.size = 2 * n := by
    have hs := initMerkleNodesLoop_size leaves n 0 (Array.replicate n zeroHash256) (Nat.zero_le n)
    rw [Array.size_replicate] at hs
    unfold withLeaves
    omega
  refine ⟨trivial, ?_, ?_⟩
  · intro idx hi
    change filled.getD (n + idx) zeroHash256 = _
    have hUnch := fillMerkleInternal_gt_unchanged (n - 1) withLeaves (n + idx) (by omega)
    have hInit := initMerkleNodesLoop_getD leaves n 0 (Array.replicate n zeroHash256)
      (Nat.zero_le n) (fun _ hk => by omega) (by rw [Array.size_replicate]; omega) idx (by omega)
    exact hUnch.trans hInit
  · intro p hp1 hpn
    exact fillMerkleInternal_inv (n - 1) withLeaves (by omega) p hp1 (by omega)

/-- **Flat Merkle Path Verification Soundness (`extractMerklePath256_verifies`):**
For any power-of-two `leaves` (`leaves.size = 2 ^ h`) and any `idx < leaves.size`, the path
extracted from `buildMerkleTree256 leaves` verifies against `(buildMerkleTree256 leaves).root`
under `Aurora.Core.Syntax.verifyMerklePath256 keccakCompress256`. -/
theorem extractMerklePath256_verifies (leaves : Array Hash256) (h idx : Nat)
    (hSize : leaves.size = 2 ^ h) (hIdx : idx < leaves.size) :
    verifyMerklePath256 keccakCompress256 leaves[idx]
      (buildMerkleTree256 leaves).root
      (extractMerklePath256 (buildMerkleTree256 leaves) idx) = true := by
  obtain ⟨height, leaf, heap⟩ := buildMerkleTree256_spec leaves h hSize
  have hPowPos := Nat.two_pow_pos h
  let n := 2 ^ h
  have hLeafEq := (leaf idx hIdx).trans (array_getD_eq_getElem leaves idx hIdx)
  unfold verifyMerklePath256 Aurora.Prelude.verifyMerklePath extractMerklePath256 ExecMerkleTree256.root
  rw [height, ← hLeafEq]
  have hComp := computeMerkleRoot256_extractPathAux (buildMerkleTree256 leaves).nodes n heap h (n + idx)
    (by omega) (by omega)
  have hDiv1 : (n + idx) / 2 ^ h = 1 := by
    rw [Nat.add_comm, Nat.add_div_right idx (show 0 < n from hPowPos), Nat.div_eq_of_lt (by omega)]
  rw [hDiv1] at hComp
  exact beq_iff_eq.mpr hComp

/-! ## 4. Compact Steiner-Deduplicated Merkle Multiproof (`SteinerMultiproof256`) -/

/-- Compact multi-query Merkle multiproof deduplicating shared ancestor siblings across sorted
distinct leaf indices (Steiner tree pruning). -/
structure SteinerMultiproof256 where
  height    : Nat
  indices   : Array Nat
  auxHashes : Array Hash256
  deriving DecidableEq, Repr, Inhabited

/-- Single bottom-up Steiner scan across sorted active node positions `layer`:
- Pairs of adjacent siblings `(2p, 2p+1)` merge into `p` with `0` auxiliary hashes;
- Unpaired active nodes emit their sibling `nodes[sib]` into `aux` and emit parent `p`. -/
@[expose] def steinerPackLayerLoop (nodes : Array Hash256) (layer : Array Nat) (k : Nat)
    (nextLayer : Array Nat) (aux : Array Hash256) : Array Nat × Array Hash256 :=
  if h : k < layer.size then
    let p := layer[k]
    let par := p / 2
    if hPair : p % 2 == 0 && k + 1 < layer.size && layer.getD (k + 1) 0 == p + 1 then
      steinerPackLayerLoop nodes layer (k + 2) (nextLayer.push par) aux
    else
      let sib := if p % 2 == 0 then p + 1 else p - 1
      steinerPackLayerLoop nodes layer (k + 1) (nextLayer.push par)
        (aux.push (nodes.getD sib zeroHash256))
  else
    (nextLayer, aux)
termination_by layer.size - k

@[expose] def steinerPackLevels (nodes : Array Hash256) :
    Nat → Array Nat → Array Hash256 → Array Hash256
  | 0, _, aux => aux
  | rem + 1, layer, aux =>
    let (nextLayer, aux') :=
      steinerPackLayerLoop nodes layer 0 (Array.emptyWithCapacity layer.size) aux
    steinerPackLevels nodes rem nextLayer aux'

/-- Pack a Steiner-deduplicated Merkle multiproof for strictly sorted distinct `indices`. -/
@[expose] def packMultiproof256 (tree : ExecMerkleTree256) (sortedUniqueIndices : Array Nat) :
    SteinerMultiproof256 :=
  let base := 2 ^ tree.height
  let layer0 := sortedUniqueIndices.map (fun idx => base + idx)
  let aux := steinerPackLevels tree.nodes tree.height layer0 #[]
  ⟨tree.height, sortedUniqueIndices, aux⟩

/-! ### Exact Steiner Sibling-Deduplication Accounting & Bound (`MergedFrame` Law) -/

/-- Exact conservation identity for one Steiner scan layer:
`(emittedAux) + (consumedNodes) = 2 * (producedParents)` and `producedParents ≤ consumedNodes`. -/
theorem steinerPackLayerLoop_balance (nodes : Array Hash256) (layer : Array Nat) :
    ∀ (k : Nat) (nextLayer : Array Nat) (aux : Array Hash256), k ≤ layer.size →
    let res := steinerPackLayerLoop nodes layer k nextLayer aux
    (res.2.size - aux.size) + (layer.size - k) = 2 * (res.1.size - nextLayer.size) ∧
    aux.size ≤ res.2.size ∧
    nextLayer.size ≤ res.1.size ∧
    (res.1.size - nextLayer.size) ≤ (layer.size - k) := by
  intro k nextLayer aux hk
  unfold steinerPackLayerLoop
  split
  · rename_i hlt
    dsimp only
    split
    · rename_i hPair
      have hK2 : k + 2 ≤ layer.size := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hPair
        omega
      have ih := steinerPackLayerLoop_balance nodes layer (k + 2)
        (nextLayer.push (layer[k] / 2)) aux hK2
      dsimp only at ih ⊢
      rw [Array.size_push] at ih
      omega
    · have ih := steinerPackLayerLoop_balance nodes layer (k + 1)
        (nextLayer.push (layer[k] / 2))
        (aux.push (nodes.getD (if (layer[k] % 2 == 0) = true then layer[k] + 1 else layer[k] - 1) zeroHash256))
        (by omega)
      dsimp only at ih ⊢
      rw [Array.size_push, Array.size_push] at ih
      omega
  · dsimp only; omega
termination_by k => layer.size - k

/-- Sharp Steiner multiproof maximum sibling count for height `h`, `q` distinct queries, and
split depth `k ≤ h` (`MergedFrame.maximum`: $2^k - q + (h - k) \cdot q$). -/
@[expose] def steinerMaxSiblings (h q k : Nat) : Nat :=
  2 ^ k + (h - k) * q - q

/-- The same order and range invariant controls proof size and root uniqueness. -/
theorem steinerPackLayer_shape (nodes : Array Hash256) (r : Nat) (layer : Array Nat)
    (aux : Array Hash256)
    (hRange : ∀ i : Nat, i < layer.size → 2 ^ (r+1) ≤ layer[i]! ∧ layer[i]! < 2 ^ (r+2))
    (hStrict : ∀ i j : Nat, i < j → j < layer.size → layer[i]! < layer[j]!) :
    let out := (steinerPackLayerLoop nodes layer 0 (Array.emptyWithCapacity layer.size) aux).1
    (∀ i : Nat, i < out.size → 2 ^ r ≤ out[i]! ∧ out[i]! < 2 ^ (r + 1)) ∧
    (∀ i j : Nat, i < j → j < out.size → out[i]! < out[j]!) := by
  let rec hStepProps (idx : Nat) (nxt : Array Nat) (ax : Array Hash256) : idx ≤ layer.size →
      (∀ i : Nat, i < nxt.size → 2 ^ r ≤ nxt[i]! ∧ nxt[i]! < 2 ^ (r + 1)) →
      (∀ i j : Nat, i < j → j < nxt.size → nxt[i]! < nxt[j]!) →
      (∀ i : Nat, i < nxt.size → ∀ j : Nat, idx ≤ j → j < layer.size → nxt[i]! < layer[j]! / 2) →
      let out := (steinerPackLayerLoop nodes layer idx nxt ax).1
      (∀ i : Nat, i < out.size → 2 ^ r ≤ out[i]! ∧ out[i]! < 2 ^ (r + 1)) ∧
      (∀ i j : Nat, i < j → j < out.size → out[i]! < out[j]!) := by
    intro hIdx hNR hNS hNLt
    unfold steinerPackLayerLoop
    split
    · rename_i hlt
      dsimp only
      have hCurB := hRange idx hlt
      have hCurEq : layer[idx]! = layer[idx] := by simp [hlt]
      have hParB : 2 ^ r ≤ layer[idx] / 2 ∧ layer[idx] / 2 < 2 ^ (r + 1) := by
        rw [hCurEq] at hCurB
        have h1 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; omega
        have h2 : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
        omega
      have hPushRange : ∀ i : Nat, i < (nxt.push (layer[idx] / 2)).size →
          2 ^ r ≤ (nxt.push (layer[idx] / 2))[i]! ∧ (nxt.push (layer[idx] / 2))[i]! < 2 ^ (r + 1) := by
        intro i hi
        rw [Array.size_push] at hi
        have hGet : (nxt.push (layer[idx] / 2))[i]! = (nxt.push (layer[idx] / 2))[i]'(by rw [Array.size_push]; exact hi) := by
          simp [Array.size_push, hi]
        rw [hGet]
        by_cases hEq : i = nxt.size
        · subst hEq; simp [Array.getElem_push, hParB]
        · have hOld : i < nxt.size := by omega
          rw [Array.getElem_push_lt hOld]
          have hGetOld : nxt[i]! = nxt[i] := by simp [hOld]
          rw [← hGetOld]; exact hNR i hOld
      have hPushStrict : ∀ i j : Nat, i < j → j < (nxt.push (layer[idx] / 2)).size →
          (nxt.push (layer[idx] / 2))[i]! < (nxt.push (layer[idx] / 2))[j]! := by
        intro i j hij hj
        rw [Array.size_push] at hj
        have hiLt : i < (nxt.push (layer[idx] / 2)).size := by rw [Array.size_push]; omega
        have hjLt : j < (nxt.push (layer[idx] / 2)).size := by rw [Array.size_push]; exact hj
        have hGi : (nxt.push (layer[idx] / 2))[i]! = (nxt.push (layer[idx] / 2))[i] := getElem!_pos (nxt.push (layer[idx] / 2)) i hiLt
        have hGj : (nxt.push (layer[idx] / 2))[j]! = (nxt.push (layer[idx] / 2))[j] := getElem!_pos (nxt.push (layer[idx] / 2)) j hjLt
        rw [hGi, hGj]
        have hiOld : i < nxt.size := by omega
        rw [Array.getElem_push_lt hiOld]
        have hGiOld : nxt[i]! = nxt[i] := by simp [hiOld]
        by_cases hEq : j = nxt.size
        · subst hEq
          rw [Array.getElem_push_eq, ← hGiOld, ← hCurEq]
          exact hNLt i hiOld idx (Nat.le_refl _) hlt
        · have hjOld : j < nxt.size := by omega
          rw [Array.getElem_push_lt hjOld]
          have hGjOld : nxt[j]! = nxt[j] := by simp [hjOld]
          rw [← hGiOld, ← hGjOld]
          exact hNS i j hij hjOld
      split
      · rename_i hPair
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hPair
        obtain ⟨⟨hEven, hK1⟩, hNextEq⟩ := hPair
        have hGetD : layer.getD (idx + 1) 0 = layer[idx + 1] := by simp [Array.getD, hK1]
        rw [hGetD] at hNextEq
        apply hStepProps (idx + 2) (nxt.push (layer[idx] / 2)) ax (by omega) hPushRange hPushStrict
        intro i hi j hj hjLt
        rw [Array.size_push] at hi
        have hGi : (nxt.push (layer[idx] / 2))[i]! = (nxt.push (layer[idx] / 2))[i]'(by rw [Array.size_push]; exact hi) := by
          simp [Array.size_push, hi]
        rw [hGi]
        by_cases hEq : i = nxt.size
        · subst hEq
          rw [Array.getElem_push_eq]
          have hGt1 := hStrict (idx + 1) j (by omega) hjLt
          have hE1 : layer[idx + 1]! = layer[idx + 1] := by simp [hK1]
          rw [hE1, hNextEq] at hGt1
          omega
        · have hiOld : i < nxt.size := by omega
          rw [Array.getElem_push_lt hiOld]
          have hGiOld : nxt[i]! = nxt[i] := by simp [hiOld]
          rw [← hGiOld]
          exact hNLt i hiOld j (by omega) hjLt
      · rename_i hNotPair
        apply hStepProps (idx + 1) (nxt.push (layer[idx] / 2)) _ (by omega) hPushRange hPushStrict
        intro i hi j hj hjLt
        rw [Array.size_push] at hi
        have hGi : (nxt.push (layer[idx] / 2))[i]! = (nxt.push (layer[idx] / 2))[i]'(by rw [Array.size_push]; exact hi) := by
          simp [Array.size_push, hi]
        rw [hGi]
        by_cases hEq : i = nxt.size
        · subst hEq
          rw [Array.getElem_push_eq]
          have hGt := hStrict idx j (by omega) hjLt
          rw [hCurEq] at hGt
          by_cases hEven : layer[idx] % 2 = 0
          · by_cases hEq1 : layer[j]! = layer[idx] + 1
            · exfalso
              apply hNotPair
              have hj1 : idx + 1 < layer.size := by omega
              have hLe1 : layer[idx] < layer[idx + 1]! := by
                rw [← hCurEq]; exact hStrict idx (idx + 1) (by omega) hj1
              have hLe2 : layer[idx + 1]! ≤ layer[j]! := by
                by_cases hje : idx + 1 = j
                · subst hje; exact Nat.le_refl _
                · exact Nat.le_of_lt (hStrict (idx + 1) j (by omega) hjLt)
              have hGet1 : layer.getD (idx + 1) 0 = layer[idx + 1]! := by
                simp [Array.getD, hj1]
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
              refine ⟨⟨hEven, hj1⟩, ?_⟩
              rw [hGet1]; omega
            · omega
          · omega
        · have hiOld : i < nxt.size := by omega
          rw [Array.getElem_push_lt hiOld]
          have hGiOld : nxt[i]! = nxt[i] := by simp [hiOld]
          rw [← hGiOld]
          exact hNLt i hiOld j (by omega) hjLt
    · exact ⟨hNR, hNS⟩
  termination_by layer.size - idx
  exact hStepProps 0 (Array.emptyWithCapacity layer.size) aux (Nat.zero_le _)
      (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
      (fun _ _ _ hj => False.elim (Nat.not_lt_zero _ hj))
      (fun _ hi => False.elim (Nat.not_lt_zero _ hi))

/-- Helper: trace of active-layer sizes generated by `steinerPackLevels`. -/
private theorem steinerPackLevels_aux_le_layer_cap (nodes : Array Hash256) :
    ∀ (rem : Nat) (layer : Array Nat) (aux : Array Hash256),
    (∀ i : Nat, i < layer.size → 2 ^ rem ≤ layer[i]! ∧ layer[i]! < 2 ^ (rem + 1)) →
    (∀ i j : Nat, i < j → j < layer.size → layer[i]! < layer[j]!) →
    ∀ k : Nat, k ≤ rem →
      (steinerPackLevels nodes rem layer aux).size - aux.size + layer.size ≤
        2 ^ k + (rem - k) * layer.size ∧
      aux.size ≤ (steinerPackLevels nodes rem layer aux).size := by
  intro rem
  induction rem with
  | zero =>
    intro layer aux hRange hStrict k hk
    have hk0 : k = 0 := by omega
    subst hk0
    unfold steinerPackLevels
    have hSizeLe1 : layer.size ≤ 1 := by
      apply Decidable.byContradiction
      intro hGt
      have h0 : 0 < layer.size := by omega
      have h1 : 1 < layer.size := by omega
      have hb0 := hRange 0 h0
      have hb1 := hRange 1 h1
      have hlt := hStrict 0 1 (by decide) h1
      omega
    omega
  | succ r ih =>
    intro layer aux hRange hStrict k hk
    unfold steinerPackLevels
    dsimp only
    let step := steinerPackLayerLoop nodes layer 0 (Array.emptyWithCapacity layer.size) aux
    have hBal := steinerPackLayerLoop_balance nodes layer 0 (Array.emptyWithCapacity layer.size) aux (Nat.zero_le _)
    have hEmp : (Array.emptyWithCapacity layer.size : Array Nat).size = 0 := by
      rfl
    simp only [hEmp, Nat.sub_zero] at hBal
    have ⟨hNextRange, hNextStrict⟩ := steinerPackLayer_shape nodes r layer aux hRange hStrict
    by_cases hkR : k ≤ r
    · have hRec := ih step.1 step.2 hNextRange hNextStrict k hkR
      have hSub : r + 1 - k = (r - k) + 1 := by omega
      have hMul : (r + 1 - k) * layer.size = (r - k) * layer.size + layer.size := by
        rw [hSub, Nat.add_mul, Nat.one_mul]
      have hMulLe : (r - k) * step.1.size ≤ (r - k) * layer.size :=
        Nat.mul_le_mul_left (r - k) hBal.2.2.2
      unfold step at hRec hMulLe
      omega
    · have hkEq : k = r + 1 := by omega
      subst hkEq
      have hRec := ih step.1 step.2 hNextRange hNextStrict r (Nat.le_refl r)
      -- Since step.1 has strictly increasing elements in [2^r, 2^(r+1)), step.1.size ≤ 2^r
      have hStrictCap : ∀ (a : Array Nat) (lo hi : Nat),
          (∀ i : Nat, i < a.size → lo ≤ a[i]! ∧ a[i]! < hi) →
          (∀ i j : Nat, i < j → j < a.size → a[i]! < a[j]!) →
          a.size ≤ hi - lo := by
        intro a lo hi hB hS
        have hStep : ∀ m : Nat, m < a.size → lo + m ≤ a[m]! := by
          intro m
          induction m with
          | zero => intro h0; have := (hB 0 h0).1; omega
          | succ m ihm =>
            intro hm
            have hPrev := ihm (by omega)
            have hLt := hS m (m + 1) (by omega) hm
            omega
        cases hsz : a.size with
        | zero => omega
        | succ m =>
          have hmLt : m < a.size := by omega
          have h1 := hStep m hmLt
          have h2 := (hB m hmLt).2
          omega
      have hNextLePow : step.1.size ≤ 2 ^ r := by
        have h := hStrictCap step.1 (2 ^ r) (2 ^ (r + 1)) hNextRange hNextStrict
        have hPow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; omega
        omega
      have hPowSucc : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
      simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hRec ⊢
      unfold step at hRec hNextLePow
      omega

/-- **Sharp Steiner Sibling-Deduplication Bound (`packMultiproof256_aux_bound`):**
For any Merkle tree of height `h`, any strictly increasing query list `indices` (`< 2^h`) of
length `q`, and ANY split depth `k ≤ h`:
`(packMultiproof256 tree indices).auxHashes.size + q ≤ 2^k + (h - k) * q`. -/
theorem packMultiproof256_aux_bound (tree : ExecMerkleTree256) (indices : Array Nat) (k : Nat)
    (hBound : ∀ i : Nat, i < indices.size → indices[i]! < 2 ^ tree.height)
    (hStrict : ∀ i j : Nat, i < j → j < indices.size → indices[i]! < indices[j]!)
    (hk : k ≤ tree.height) :
    (packMultiproof256 tree indices).auxHashes.size + indices.size ≤
      2 ^ k + (tree.height - k) * indices.size := by
  unfold packMultiproof256
  dsimp only
  let layer0 := indices.map (fun idx => 2 ^ tree.height + idx)
  have hSize0 : layer0.size = indices.size := Array.size_map
  have hRange0 : ∀ i : Nat, i < layer0.size →
      2 ^ tree.height ≤ layer0[i]! ∧ layer0[i]! < 2 ^ (tree.height + 1) := by
    intro i hi
    have hi' : i < indices.size := by rw [← hSize0]; exact hi
    have hGet0 : layer0[i]! = layer0[i] := by simp [hi]
    have hGetI : indices[i]! = indices[i] := by simp [hi']
    rw [hGet0]
    simp only [layer0, Array.getElem_map]
    have hb := hBound i hi'
    rw [hGetI] at hb
    have hPow : 2 ^ (tree.height + 1) = 2 * 2 ^ tree.height := by rw [Nat.pow_succ]; omega
    omega
  have hStrict0 : ∀ i j : Nat, i < j → j < layer0.size → layer0[i]! < layer0[j]! := by
    intro i j hij hj
    have hi' : i < indices.size := by rw [← hSize0]; omega
    have hj' : j < indices.size := by rw [← hSize0]; exact hj
    have hi : i < layer0.size := by omega
    have hGi : layer0[i]! = layer0[i] := by simp [hi]
    have hGj : layer0[j]! = layer0[j] := by simp [hj]
    have hIi : indices[i]! = indices[i] := by simp [hi']
    have hIj : indices[j]! = indices[j] := by simp [hj']
    rw [hGi, hGj]
    simp only [layer0, Array.getElem_map]
    have hs := hStrict i j hij hj'
    rw [hIi, hIj] at hs
    omega
  have hRes := steinerPackLevels_aux_le_layer_cap tree.nodes tree.height layer0 #[] hRange0 hStrict0 k hk
  simp only [Array.size_empty, Nat.sub_zero, hSize0] at hRes
  exact hRes.1

/-- The executable sibling budget bounds the actual compressed proof, even
when the query count exceeds the width at the chosen split depth. -/
theorem packMultiproof256_le_max (tree : ExecMerkleTree256) (indices : Array Nat) (k : Nat)
    (bounds : ∀ i, i < indices.size → indices[i]! < 2 ^ tree.height)
    (strict : ∀ i j, i < j → j < indices.size → indices[i]! < indices[j]!)
    (hk : k ≤ tree.height) :
    (packMultiproof256 tree indices).auxHashes.size ≤ steinerMaxSiblings tree.height indices.size k := by
  have h := packMultiproof256_aux_bound tree indices k bounds strict hk
  unfold steinerMaxSiblings
  omega

/-- Concrete Steiner byte-budget theorem: for `h = 16`, both `q = 24` and `q = 32` queries have
Steiner-pruned sibling bytes strictly below `15 KiB` (`15360` bytes). -/
theorem steinerMaxSiblings_under_15KiB :
    steinerMaxSiblings 16 24 5 * 32 = 8704 ∧
    steinerMaxSiblings 16 32 5 * 32 = 11264 ∧
    steinerMaxSiblings 16 32 5 * 32 < 15360 := by
  decide +kernel

theorem steinerSiblingBytes :
    steinerMaxSiblings 16 24 5 * 48 = 13056 ∧
    steinerMaxSiblings 16 32 5 * 48 = 16896 := by decide

end Aurora.Exec.KeccakDuplexMerkle
