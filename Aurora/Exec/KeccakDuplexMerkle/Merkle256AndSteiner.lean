module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.FlatHeap256
public import Aurora.Exec.KeccakDuplexMerkle.Merkle384

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

public section

namespace Aurora.Exec.KeccakDuplexMerkle

open Aurora.Core.Syntax

/-! The verifier and path decoder share a scan. The verifier omits the node log.
A pair consumes the next node. A singleton consumes exactly one auxiliary hash. -/

@[inline, expose] def steinerSibling (p : Nat) : Nat :=
  if p % 2 == 0 then p+1 else p-1

@[inline, expose] def steinerCombine (H : Hash256 → Hash256 → Hash256) (p : Nat)
    (x y : Hash256) : Hash256 :=
  if p % 2 == 0 then H x y else H y x

@[inline, expose] def steinerRecord (keep : Bool) (log : Array (Nat × Hash256))
    (p : Nat) (x y : Hash256) : Array (Nat × Hash256) :=
  if keep then (log.push (p,x)).push (steinerSibling p,y) else log

@[expose] def steinerReadLayer (keep : Bool) (H : Hash256 → Hash256 → Hash256)
    (layer : Array (Nat × Hash256)) (aux : Array Hash256)
    (k cur : Nat) (next log : Array (Nat × Hash256)) :
    Option (Array (Nat × Hash256) × Nat × Array (Nat × Hash256)) :=
  if h : k < layer.size then
    let p := layer[k].1
    let x := layer[k].2
    let other := layer.getD (k+1) (0,zeroHash256)
    if p % 2 == 0 && k+1 < layer.size && other.1 == p+1 then
      steinerReadLayer keep H layer aux (k+2) cur
        (next.push (p/2,steinerCombine H p x other.2)) (steinerRecord keep log p x other.2)
    else if ha : cur < aux.size then
      steinerReadLayer keep H layer aux (k+1) (cur+1)
        (next.push (p/2,steinerCombine H p x aux[cur])) (steinerRecord keep log p x aux[cur])
    else none
  else some (next,cur,log)
termination_by layer.size - k

/-- Single bottom-up Steiner verification step consuming `auxHashes` starting at cursor `auxIdx`. -/
@[expose] def steinerVerifyLayerLoop (H : Hash256 → Hash256 → Hash256)
    (layer : Array (Nat × Hash256)) (auxHashes : Array Hash256)
    (k auxIdx : Nat) (nextLayer : Array (Nat × Hash256)) :
    Option (Array (Nat × Hash256) × Nat) :=
  (steinerReadLayer false H layer auxHashes k auxIdx nextLayer #[]).map fun (out, i, _) => (out, i)

@[expose] def steinerVerifyLevels (H : Hash256 → Hash256 → Hash256) (auxHashes : Array Hash256) :
    Nat → Array (Nat × Hash256) → Nat → Option (Array (Nat × Hash256) × Nat)
  | 0, layer, auxIdx => some (layer, auxIdx)
  | rem + 1, layer, auxIdx =>
    match steinerVerifyLayerLoop H layer auxHashes 0 auxIdx (Array.emptyWithCapacity layer.size) with
    | none => none
    | some (nextLayer, auxIdx') => steinerVerifyLevels H auxHashes rem nextLayer auxIdx'

@[expose] def steinerZipLeavesLoop (base : Nat) (indices : Array Nat) (leafHashes : Array Hash256)
    (n i : Nat) (acc : Array (Nat × Hash256)) : Array (Nat × Hash256) :=
  if _ : i < n then
    steinerZipLeavesLoop base indices leafHashes n (i + 1)
      (acc.push (base + indices.getD i 0, leafHashes.getD i zeroHash256))
  else acc
termination_by n - i

/-- Verify a `SteinerMultiproof256` against `root` and `leafHashes` (parallel to `mp.indices`). -/
@[expose] def verifySteinerFrontier (H : Hash256 → Hash256 → Hash256)
    (root : Hash256) (leafHashes : Array Hash256) (mp : SteinerMultiproof256) : Bool :=
  if mp.indices.size != leafHashes.size || mp.indices.size == 0 then
    false
  else
    let base := 2 ^ mp.height
    let layer0 := steinerZipLeavesLoop base mp.indices leafHashes mp.indices.size 0
      (Array.emptyWithCapacity mp.indices.size)
    match steinerVerifyLevels H mp.auxHashes mp.height layer0 0 with
    | none => false
    | some (topLayer, used) =>
      used == mp.auxHashes.size &&
      topLayer.size == 1 &&
      (topLayer.getD 0 (0, zeroHash256)).1 == 1 &&
      (topLayer.getD 0 (0, zeroHash256)).2 == root

/-- Record every level's `(pos, hash)` plus every consumed auxiliary sibling `(sibPos, sibHash)`
during Steiner reconstruction so individual `List MerkleStep256` paths can be unpacked. -/
@[expose] def steinerUnpackLayerLoop (H : Hash256 → Hash256 → Hash256)
    (layer : Array (Nat × Hash256)) (auxHashes : Array Hash256)
    (k auxIdx : Nat) (nextLayer allNodes : Array (Nat × Hash256)) :
    Option (Array (Nat × Hash256) × Nat × Array (Nat × Hash256)) :=
  steinerReadLayer true H layer auxHashes k auxIdx nextLayer allNodes

@[expose] def steinerUnpackLevels (H : Hash256 → Hash256 → Hash256) (auxHashes : Array Hash256) :
    Nat → Array (Nat × Hash256) → Nat → Array (Nat × Hash256) → Option (Array (Nat × Hash256))
  | 0, layer, _, allNodes =>
    some (layer.foldl (fun acc x => acc.push x) allNodes)
  | rem + 1, layer, auxIdx, allNodes =>
    match steinerUnpackLayerLoop H layer auxHashes 0 auxIdx
        (Array.emptyWithCapacity layer.size) allNodes with
    | none => none
    | some (nextLayer, auxIdx', allNodes') =>
      steinerUnpackLevels H auxHashes rem nextLayer auxIdx' allNodes'

@[expose] def lookupNodeHashLoop (allNodes : Array (Nat × Hash256)) (target i : Nat) : Hash256 :=
  if h : i < allNodes.size then
    let entry := allNodes[i]
    if entry.1 == target then entry.2 else lookupNodeHashLoop allNodes target (i + 1)
  else zeroHash256
termination_by allNodes.size - i

@[inline, expose] def lookupNodeHash (allNodes : Array (Nat × Hash256)) (target : Nat) : Hash256 :=
  lookupNodeHashLoop allNodes target 0

@[expose] def reconstructPathFromNodes (allNodes : Array (Nat × Hash256)) :
    Nat → Nat → List MerkleStep256
  | 0, _ => []
  | rem + 1, pos =>
    let isRight := (pos % 2 == 0)
    let sibPos := if isRight then pos + 1 else pos - 1
    { sibling := lookupNodeHash allNodes sibPos, isRight := isRight } ::
      reconstructPathFromNodes allNodes rem (pos / 2)

/-- Unpack a `SteinerMultiproof256` into individual `List MerkleStep256` authentication paths
compatible with `Aurora.Core.Syntax.verifyMerklePath256`. -/
@[expose] def unpackMultiproof256 (H : Hash256 → Hash256 → Hash256)
    (leafHashes : Array Hash256) (mp : SteinerMultiproof256) : Array (List MerkleStep256) :=
  if mp.indices.size != leafHashes.size || mp.indices.size == 0 then
    #[]
  else
    let base := 2 ^ mp.height
    let layer0 := steinerZipLeavesLoop base mp.indices leafHashes mp.indices.size 0
      (Array.emptyWithCapacity mp.indices.size)
    match steinerUnpackLevels H mp.auxHashes mp.height layer0 0 #[] with
    | none => #[]
    | some allNodes =>
      mp.indices.map (fun idx => reconstructPathFromNodes allNodes mp.height (base + idx))

/-- Directions are fixed by the heap position and height, independent of hashes. -/
@[expose] def heapDirections : Nat → Nat → List Bool
  | 0, _ => []
  | h+1, p => (p % 2 == 0) :: heapDirections h (p / 2)

private theorem extractDirections (nodes : Array Hash256) (h p : Nat) :
    (extractPathAux nodes h p).map Aurora.Prelude.MerkleStep256.isRight = heapDirections h p := by
  induction h generalizing p with
  | zero => rfl
  | succ h ih => simp only [extractPathAux, List.map, heapDirections, ih]

/-- Verify the consumed frontier and authenticate each path returned to the caller. -/
@[expose] def verifySteinerMultiproof256 (H : Hash256 → Hash256 → Hash256)
    (root : Hash256) (leafHashes : Array Hash256) (mp : SteinerMultiproof256) : Bool :=
  mp.height ≤ 64 && verifySteinerFrontier H root leafHashes mp &&
    let paths := unpackMultiproof256 H leafHashes mp
    (List.range mp.indices.size).all fun j =>
      let idx := mp.indices.getD j 0
      let path := paths.getD j []
      j < leafHashes.size && idx < 2 ^ mp.height &&
      path.map Aurora.Prelude.MerkleStep256.isRight == heapDirections mp.height (2 ^ mp.height + idx) &&
      verifyMerklePath256 H (leafHashes.getD j zeroHash256) root path

theorem verifySteinerMultiproof256_sound (H : Hash256 → Hash256 → Hash256)
    (root : Hash256) (leaves : Array Hash256) (mp : SteinerMultiproof256)
    (ok : verifySteinerMultiproof256 H root leaves mp = true) (j : Nat) (hj : j < mp.indices.size) :
    let idx := mp.indices.getD j 0
    let path := (unpackMultiproof256 H leaves mp).getD j []
    j < leaves.size ∧ idx < 2 ^ mp.height ∧
      path.map Aurora.Prelude.MerkleStep256.isRight = heapDirections mp.height (2 ^ mp.height + idx) ∧
      verifyMerklePath256 H (leaves.getD j zeroHash256) root path = true := by
  unfold verifySteinerMultiproof256 at ok
  rw [Bool.and_eq_true] at ok
  have hs := List.all_eq_true.mp ok.2 j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  exact ⟨hs.1.1.1, hs.1.1.2, hs.1.2, hs.2⟩

/-- Pointed non-vacuous Steiner multiproof binding theorem (`board#108` P0):
distinct authenticated leaves produce a concrete colliding input pair `(c₁, c₂)` computed by
`extractMerkleCollision` along the actual multiproof and tree compression paths. -/
theorem verifySteinerMultiproof256_binding_pointed (treeLeaves leaves : Array Hash256)
    (mp : SteinerMultiproof256) (sz : treeLeaves.size = 2 ^ mp.height)
    (ok : verifySteinerMultiproof256 keccakCompress256
      (buildMerkleTree256 treeLeaves).root leaves mp = true)
    (j : Nat) (hj : j < mp.indices.size) :
    let idx := mp.indices.getD j 0
    let claimed := leaves.getD j zeroHash256
    let committed := treeLeaves.getD idx zeroHash256
    let mpPath := (unpackMultiproof256 keccakCompress256 leaves mp).getD j []
    let treePath := extractMerklePath256 (buildMerkleTree256 treeLeaves) idx
    claimed = committed ∨
      ∃ c₁ c₂ : Hash256 × Hash256,
        extractMerkleCollision Aurora.Prelude.MerkleStep256.isRight
          Aurora.Prelude.MerkleStep256.sibling (· == ·) keccakCompress256
          claimed committed mpPath treePath = some (c₁, c₂) ∧
        c₁ ∈ Aurora.Prelude.merkleInputs Aurora.Prelude.MerkleStep256.isRight
          Aurora.Prelude.MerkleStep256.sibling keccakCompress256 claimed mpPath ∧
        c₂ ∈ Aurora.Prelude.merkleInputs Aurora.Prelude.MerkleStep256.isRight
          Aurora.Prelude.MerkleStep256.sibling keccakCompress256 committed treePath ∧
        c₁ ≠ c₂ ∧
        keccakCompress256 c₁.1 c₁.2 = keccakCompress256 c₂.1 c₂.2 := by
  dsimp only
  by_cases hEq : leaves.getD j zeroHash256 = treeLeaves.getD (mp.indices.getD j 0) zeroHash256
  · exact Or.inl hEq
  · right
    obtain ⟨_, hi, dirs, valid⟩ := verifySteinerMultiproof256_sound _ _ _ _ ok j hj
    have lt : mp.indices.getD j 0 < treeLeaves.size := sz.symm ▸ hi
    have hTreeEq : treeLeaves.getD (mp.indices.getD j 0) zeroHash256 = treeLeaves[mp.indices.getD j 0] :=
      by rw [Array.getD, dite_eq_left lt]; rfl
    have hTreeVer : verifyMerklePath256 keccakCompress256
        (treeLeaves.getD (mp.indices.getD j 0) zeroHash256)
        (buildMerkleTree256 treeLeaves).root
        (extractMerklePath256 (buildMerkleTree256 treeLeaves) (mp.indices.getD j 0)) = true := by
      rw [hTreeEq]
      exact extractMerklePath256_verifies treeLeaves mp.height _ sz lt
    have height : (buildMerkleTree256 treeLeaves).height = mp.height := by
      simp [buildMerkleTree256, sz]
    have hDirsEq :
        ((unpackMultiproof256 keccakCompress256 leaves mp).getD j []).map
            Aurora.Prelude.MerkleStep256.isRight =
          (extractMerklePath256 (buildMerkleTree256 treeLeaves) (mp.indices.getD j 0)).map
            Aurora.Prelude.MerkleStep256.isRight := by
      rw [dirs, extractMerklePath256, extractDirections, height]
    have hRootEq :
        Aurora.Prelude.computeMerkleRoot Aurora.Prelude.MerkleStep256.isRight
            Aurora.Prelude.MerkleStep256.sibling keccakCompress256
            (leaves.getD j zeroHash256)
            ((unpackMultiproof256 keccakCompress256 leaves mp).getD j []) =
          Aurora.Prelude.computeMerkleRoot Aurora.Prelude.MerkleStep256.isRight
            Aurora.Prelude.MerkleStep256.sibling keccakCompress256
            (treeLeaves.getD (mp.indices.getD j 0) zeroHash256)
            (extractMerklePath256 (buildMerkleTree256 treeLeaves) (mp.indices.getD j 0)) :=
      (beq_iff_eq.mp valid).trans (beq_iff_eq.mp hTreeVer).symm
    exact extractMerkleCollision_complete
      Aurora.Prelude.MerkleStep256.isRight Aurora.Prelude.MerkleStep256.sibling
      (· == ·) (fun _ _ => beq_iff_eq) keccakCompress256 _ _ _ _ hDirsEq hRootEq hEq

theorem verifySteinerMultiproof256_binding (treeLeaves leaves : Array Hash256)
    (mp : SteinerMultiproof256) (sz : treeLeaves.size = 2 ^ mp.height)
    (ok : verifySteinerMultiproof256 keccakCompress256
      (buildMerkleTree256 treeLeaves).root leaves mp = true)
    (j : Nat) (hj : j < mp.indices.size) :
    leaves.getD j zeroHash256 = treeLeaves.getD (mp.indices.getD j 0) zeroHash256 ∨
      Aurora.Prelude.Hash256Collision keccakCompress256 := by
  rcases verifySteinerMultiproof256_binding_pointed treeLeaves leaves mp sz ok j hj with hEq | ⟨c₁, c₂, _, _, _, hNe, hCol⟩
  · exact Or.inl hEq
  · refine Or.inr ⟨c₁.1, c₁.2, c₂.1, c₂.2, ?_, hCol⟩
    by_cases h1 : c₁.1 = c₂.1
    · exact Or.inr fun h2 => hNe (Prod.ext h1 h2)
    · exact Or.inl h1

/-! ## Completeness of bottom-up packing

The proof tracks heap indices rather than symbolic digests. Every entry in the
decoder's log is the tag of a real index. For each active index the next layer
contains its parent and the log contains its sibling, including paired queries.
-/

private def tag (nodes : Array Hash256) (p : Nat) := (p, nodes.getD p zeroHash256)
private def logged (keep : Bool) (nodes : Array Hash256) (seen : Array Nat) :=
  if keep then seen.map (tag nodes) else #[]

private theorem record_tag (keep : Bool) (nodes : Array Hash256) (seen : Array Nat) (p : Nat) :
    steinerRecord keep (logged keep nodes seen) p (nodes.getD p zeroHash256)
      (nodes.getD (steinerSibling p) zeroHash256) =
    logged keep nodes ((seen.push p).push (steinerSibling p)) := by
  cases keep <;> simp [steinerRecord, logged, tag]

private def Extends (a b : Array Hash256) : Prop :=
  ∀ i, i < a.size → i < b.size ∧ b.getD i zeroHash256 = a.getD i zeroHash256

private theorem Extends.trans {a b c} (ab : Extends a b) (bc : Extends b c) : Extends a c := by
  intro i hi
  have ⟨lt, eq⟩ := ab i hi
  exact ⟨(bc i lt).1, (bc i lt).2.trans eq⟩

private theorem push_extends (a : Array Hash256) (x : Hash256) : Extends a (a.push x) := by
  intro i hi
  have hi' : i < (a.push x).size := by simp; omega
  exact ⟨hi', by simp [Array.getD, hi, show i < a.size + 1 by omega, Array.getElem_push_lt hi]⟩

private def Sub (a b : Array Nat) : Prop := ∀ p, p ∈ a → p ∈ b
private theorem Sub.push {a b : Array Nat} {p : Nat} (h : Sub (a.push p) b) : Sub a b :=
  fun _ mem => h _ (Array.mem_push_of_mem _ mem)

private theorem Sub.last {a b : Array Nat} {p : Nat} (h : Sub (a.push p) b) : p ∈ b :=
  h _ Array.mem_push_self

/-- The singleton frontier at heap position 2 records its sibling at position 3. -/
private theorem replay_prefix_witness :
    Extends #[zeroHash256] #[zeroHash256,zeroHash256] ∧ Sub #[2] #[2,3] :=
  ⟨push_extends #[zeroHash256] zeroHash256,
    fun _ h => Array.mem_push_of_mem 3 (xs := #[2]) h⟩

private def Covered (next log : Array Nat) (p : Nat) : Prop :=
  p / 2 ∈ next ∧ steinerSibling p ∈ log

private theorem sibling_pair (p : Nat) (he : p % 2 = 0) :
    steinerSibling p = p + 1 ∧ steinerSibling (p + 1) = p ∧ (p+1)/2 = p/2 := by
  have ho : (p+1) % 2 ≠ 0 := by omega
  simp [steinerSibling, he, ho]
  omega

private theorem other_tag (nodes : Array Hash256) (layer : Array Nat) (i : Nat) :
    ((layer.map (tag nodes)).getD i (0,zeroHash256)).1 = layer.getD i 0 := by
  by_cases h : i < layer.size <;> simp [Array.getD, tag, h]

private theorem replay_layer (nodes : Array Hash256) (layer : Array Nat)
    (join : ∀ i (hi : i < layer.size),
      steinerCombine keccakCompress256 layer[i] (nodes.getD layer[i] zeroHash256)
        (nodes.getD (steinerSibling layer[i]) zeroHash256) = nodes.getD (layer[i]/2) zeroHash256) :
    ∀ (k : Nat) (next seen : Array Nat) (aux : Array Hash256),
    let out := steinerPackLayerLoop nodes layer k next aux
    Extends aux out.2 ∧ Sub next out.1 ∧
    ∃ log, Sub seen log ∧
      (∀ i (hi : i < layer.size), k ≤ i → Covered out.1 log layer[i]) ∧
      ∀ wire, Extends out.2 wire → ∀ keep,
        steinerReadLayer keep keccakCompress256 (layer.map (tag nodes)) wire k aux.size
          (next.map (tag nodes)) (logged keep nodes seen) =
        some (out.1.map (tag nodes), out.2.size, logged keep nodes log) := by
  intro k next seen aux
  unfold steinerPackLayerLoop
  split
  · rename_i hk
    let p := layer[k]
    let seen' := (seen.push p).push (steinerSibling p)
    let next' := next.push (p/2)
    have hm : k < (layer.map (tag nodes)).size := by simpa
    dsimp only
    split
    · rename_i hp
      have hp' := hp
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp'
      obtain ⟨⟨even, lt⟩, succ⟩ := hp'
      have ⟨sib,back,par⟩ := sibling_pair p even
      have eq : layer[k+1] = p+1 := by simpa [Array.getD, lt] using succ
      have oth : ((layer.map (tag nodes)).getD (k+1) (0,zeroHash256)).2 =
          nodes.getD (steinerSibling p) zeroHash256 := by simp [Array.getD, lt, tag, eq, sib]
      obtain ⟨ext, nx, log, sub, cov, read⟩ := replay_layer nodes layer join (k+2) next' seen' aux
      refine ⟨ext, nx.push, log, sub.push.push, ?_, ?_⟩
      · intro i hi lo
        by_cases ek : i = k
        · subst i; exact ⟨nx.last, sub.last⟩
        by_cases ek' : i = k+1
        · subst i; rw [eq]; unfold Covered; rw [par, back]; exact ⟨nx.last, sub.push.last⟩
        exact cov i hi (by omega)
      · intro wire hw keep
        rw [steinerReadLayer, dite_eq_left hm]
        simp only [Array.getElem_map, other_tag, Array.size_map, tag, hp, ↓reduceIte]
        rw [oth, record_tag, join k hk]
        simpa only [next', seen', Array.map_push, tag] using read wire hw keep
    · rename_i hp
      let x := nodes.getD (steinerSibling p) zeroHash256
      obtain ⟨ext, nx, log, sub, cov, read⟩ :=
        replay_layer nodes layer join (k+1) next' seen' (aux.push x)
      refine ⟨(push_extends aux x).trans ext, nx.push, log, sub.push.push, ?_, ?_⟩
      · intro i hi lo
        by_cases ek : i = k
        · subst i; exact ⟨nx.last, sub.last⟩
        exact cov i hi (by omega)
      · intro wire hw keep
        have ⟨lt, eq⟩ := (ext.trans hw) aux.size (by simp)
        have hit : wire[aux.size] = nodes.getD (steinerSibling p) zeroHash256 := by
          change wire[aux.size] = x
          simpa [Array.getD, lt] using eq
        rw [steinerReadLayer, dite_eq_left hm]
        simp only [Array.getElem_map, other_tag, Array.size_map, tag, ite_eq_right hp, dite_eq_left lt]
        rw [hit, record_tag, join k hk]
        simpa only [next', seen', Array.map_push, tag, Array.size_push, x, steinerSibling, p] using read wire hw keep
  · rename_i hk
    refine ⟨fun _ hi => ⟨hi, rfl⟩, fun _ h => h, seen, fun _ h => h, ?_, ?_⟩
    · intro i hi lo; omega
    · intro wire hw keep
      rw [steinerReadLayer, dite_eq_right (by simpa using hk)]
termination_by k => layer.size - k

private theorem lookup_tag (nodes : Array Hash256) (log : Array Nat) (target : Nat)
    (mem : target ∈ log) :
    lookupNodeHash (log.map (tag nodes)) target = nodes.getD target zeroHash256 := by
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp mem
  let rec find (i : Nat) (le : i ≤ j) :
      lookupNodeHashLoop (log.map (tag nodes)) log[j] i = nodes.getD log[j] zeroHash256 := by
    have hi : i < (log.map (tag nodes)).size := by rw [Array.size_map]; omega
    rw [lookupNodeHashLoop, dite_eq_left hi]
    simp only [Array.getElem_map, tag]
    split
    · rename_i equal; rw [beq_iff_eq.mp equal]
    · rename_i ne
      have : i ≠ j := by intro e; subst i; exact ne (beq_iff_eq.mpr rfl)
      exact find (i+1) (by omega)
  termination_by j - i
  exact find 0 (Nat.zero_le _)

private theorem combine_tag (nodes : Array Hash256) (n p : Nat)
    (heap : ∀ q, 1 ≤ q → q < n → nodes.getD q zeroHash256 =
      keccakCompress256 (nodes.getD (2*q) zeroHash256) (nodes.getD (2*q+1) zeroHash256))
    (lo : 2 ≤ p) (hi : p < 2*n) :
    steinerCombine keccakCompress256 p (nodes.getD p zeroHash256)
      (nodes.getD (steinerSibling p) zeroHash256) = nodes.getD (p/2) zeroHash256 := by
  rw [heap (p/2) (by omega) (by omega)]
  unfold steinerCombine steinerSibling
  split
  · rename_i e
    have := beq_iff_eq.mp e
    rw [show 2*(p/2) = p by omega]
  · rename_i e
    have : p % 2 ≠ 0 := fun h => e (beq_iff_eq.mpr h)
    rw [show 2*(p/2)+1 = p by omega, show 2*(p/2) = p-1 by omega]

private theorem replay_levels (nodes : Array Hash256) (n : Nat)
    (heap : ∀ q, 1 ≤ q → q < n → nodes.getD q zeroHash256 =
      keccakCompress256 (nodes.getD (2*q) zeroHash256) (nodes.getD (2*q+1) zeroHash256))
    (r : Nat) (layer seen : Array Nat) (aux : Array Hash256)
    (le : 2^r ≤ n) (ne : 0 < layer.size)
    (bounds : ∀ i, i < layer.size → 2^r ≤ layer[i]! ∧ layer[i]! < 2^(r+1))
    (strict : ∀ i j, i < j → j < layer.size → layer[i]! < layer[j]!) :
    let wire := steinerPackLevels nodes r layer aux
    Extends aux wire ∧
    steinerVerifyLevels keccakCompress256 wire r (layer.map (tag nodes)) aux.size =
      some (#[tag nodes 1], wire.size) ∧
    ∃ log, Sub seen log ∧
      steinerUnpackLevels keccakCompress256 wire r (layer.map (tag nodes)) aux.size
        (seen.map (tag nodes)) = some (log.map (tag nodes)) ∧
      ∀ p ∈ layer, reconstructPathFromNodes (log.map (tag nodes)) r p = extractPathAux nodes r p := by
  induction r generalizing layer seen aux with
  | zero =>
    have one : layer.size = 1 := by
      by_cases h : 1 < layer.size
      · have := strict 0 1 (by decide) h
        have := bounds 0 ne
        have := bounds 1 h
        omega
      · omega
    have top : layer = #[1] := by
      obtain ⟨p, rfl⟩ := Array.size_eq_one_iff.mp one
      have hb := bounds 0 ne
      simp at hb
      rw [show p = 1 by omega]
    subst layer
    refine ⟨fun _ hi => ⟨hi,rfl⟩, ?_, seen.push 1, fun _ h => Array.mem_push_of_mem _ h, ?_,
      fun _ _ => rfl⟩
    · simp [steinerVerifyLevels, steinerPackLevels]
    · simp [steinerUnpackLevels]
  | succ r ih =>
    have join : ∀ i (hi : i < layer.size),
        steinerCombine keccakCompress256 layer[i] (nodes.getD layer[i] zeroHash256)
          (nodes.getD (steinerSibling layer[i]) zeroHash256) = nodes.getD (layer[i]/2) zeroHash256 := by
      intro i hi
      have h := bounds i hi
      rw [getElem!_pos layer i hi, Nat.pow_succ 2 (r+1)] at h
      have := Nat.two_pow_pos r
      have pow := Nat.pow_succ 2 r
      exact combine_tag nodes n _ heap (by omega) (by omega)
    let step := steinerPackLayerLoop nodes layer 0 #[] aux
    let wire := steinerPackLevels nodes r step.1 step.2
    obtain ⟨ext, _, mid, prev, cov, read⟩ := replay_layer nodes layer join 0 #[] seen aux
    obtain ⟨b, s⟩ := steinerPackLayer_shape nodes r layer aux bounds strict
    have pos : 0 < step.1.size :=
      Array.size_pos_iff_exists_mem.mpr ⟨_, (cov 0 ne (Nat.zero_le _)).1⟩
    obtain ⟨ext', root, log, more, dec, paths⟩ :=
      ih step.1 mid step.2 (by rw [Nat.pow_succ] at le; omega) pos b s
    refine ⟨ext.trans ext', ?_, log, fun p hp => more p (prev p hp), ?_, ?_⟩
    · have v : steinerVerifyLayerLoop keccakCompress256 (layer.map (tag nodes)) wire 0 aux.size #[] =
          some (step.1.map (tag nodes), step.2.size) := by
        have eq := read wire ext' false
        simp only [logged, Bool.false_eq_true, ↓reduceIte, Array.map_empty] at eq
        rw [steinerVerifyLayerLoop, eq]
        rfl
      rw [steinerPackLevels, steinerVerifyLevels]
      change (match steinerVerifyLayerLoop keccakCompress256 (layer.map (tag nodes)) wire 0 aux.size #[] with
        | none => none | some (out,i) => steinerVerifyLevels keccakCompress256 wire r out i) = _
      rw [v]
      exact root
    · have u : steinerUnpackLayerLoop keccakCompress256 (layer.map (tag nodes)) wire 0 aux.size #[]
          (seen.map (tag nodes)) = some (step.1.map (tag nodes), step.2.size, mid.map (tag nodes)) := by
        simpa only [steinerUnpackLayerLoop, logged, ↓reduceIte, Array.map_empty] using read wire ext' true
      rw [steinerPackLevels, steinerUnpackLevels]
      change (match steinerUnpackLayerLoop keccakCompress256 (layer.map (tag nodes)) wire
          0 aux.size #[] (seen.map (tag nodes)) with
        | none => none
        | some (out,i,acc) => steinerUnpackLevels keccakCompress256 wire r out i acc) = _
      rw [u]
      exact dec
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hp
      have ⟨parent, sibling⟩ := cov i hi (Nat.zero_le _)
      rw [reconstructPathFromNodes, extractPathAux]
      dsimp only
      rw [paths _ parent]
      have eq := lookup_tag nodes log _ (more _ sibling)
      unfold steinerSibling at eq
      rw [eq]

private theorem zip_tags (nodes leaves : Array Hash256) (base : Nat) (qs : Array Nat)
    (hits : ∀ i (hi : i < qs.size), nodes.getD (base + qs[i]) zeroHash256 =
        leaves.getD qs[i] zeroHash256) :
    steinerZipLeavesLoop base qs (qs.map fun i => leaves.getD i zeroHash256) qs.size 0 #[] =
      (qs.map (base + ·)).map (tag nodes) := by
  let tags := (qs.map (base + ·)).map (tag nodes)
  have sz : tags.size = qs.size := by simp [tags]
  let rec go (i : Nat) (le : i ≤ qs.size) :
      steinerZipLeavesLoop base qs (qs.map fun j => leaves.getD j zeroHash256)
        qs.size i (tags.extract 0 i) = tags := by
    rw [steinerZipLeavesLoop]
    split
    · rename_i hi
      have lt : i < tags.size := by omega
      have ih := go (i+1) hi
      rw [Array.extract_succ_right (Nat.zero_lt_succ _) lt] at ih
      have eq : tags[i] =
          (base + qs.getD i 0, (qs.map fun j => leaves.getD j zeroHash256).getD i zeroHash256) := by
        simp only [tags, Array.getElem_map, tag, hits i hi]
        simp [Array.getD, hi]
      rw [eq, ← Array.getElem_eq_getD (h := hi) 0] at ih
      exact ih
    · exact Array.extract_eq_self_of_le (by omega)
  termination_by qs.size - i
  simpa only [Array.extract_zero] using go 0 (Nat.zero_le _)

/-- The reconstruction consumes precisely the packed frontier and recovers all paths. -/
theorem steinerFrontier_and_paths (leaves : Array Hash256) (h : Nat)
    (qs : Array Nat) (sz : leaves.size = 2^h) (ne : 0 < qs.size)
    (bounds : ∀ i, i < qs.size → qs[i]! < leaves.size)
    (strict : ∀ i j, i < j → j < qs.size → qs[i]! < qs[j]!) :
    let tree := buildMerkleTree256 leaves
    verifySteinerFrontier keccakCompress256 tree.root (qs.map fun i => leaves.getD i zeroHash256)
      (packMultiproof256 tree qs) = true ∧
    unpackMultiproof256 keccakCompress256 (qs.map fun i => leaves.getD i zeroHash256)
      (packMultiproof256 tree qs) = qs.map (extractMerklePath256 tree) := by
  let tree := buildMerkleTree256 leaves
  obtain ⟨height, leaf, heap⟩ := buildMerkleTree256_spec leaves h sz
  let layer := qs.map (2^h + ·)
  have size : layer.size = qs.size := Array.size_map
  have bound : ∀ i (hi : i < qs.size), qs[i] < leaves.size := by
    intro i hi
    simpa only [getElem!_pos qs i hi] using bounds i hi
  have range : ∀ i, i < layer.size → 2^h ≤ layer[i]! ∧ layer[i]! < 2^(h+1) := by
    intro i hi
    have hq : i < qs.size := by omega
    have := bound i hq
    rw [getElem!_pos layer i hi, Nat.pow_succ]
    simp only [layer, Array.getElem_map]
    omega
  have ord : ∀ i j, i < j → j < layer.size → layer[i]! < layer[j]! := by
    intro i j ij hj
    have hi : i < layer.size := by omega
    have hs := strict i j ij (by omega)
    rw [getElem!_pos qs i (by omega), getElem!_pos qs j (by omega)] at hs
    rw [getElem!_pos layer i hi, getElem!_pos layer j hj]
    simp only [layer, Array.getElem_map]
    omega
  have zip := zip_tags tree.nodes leaves (2^h) qs (fun i hi => leaf _ (bound i hi))
  obtain ⟨_, root, log, _, dec, paths⟩ := replay_levels tree.nodes (2^h) heap h layer #[] #[]
    (Nat.le_refl _) (by omega) range ord
  have rej : (qs.size == 0) = false := by simp [Nat.ne_of_gt ne]
  simp only [Array.map_empty, Array.size_empty] at root dec
  simp only [packMultiproof256, height, verifySteinerFrontier, unpackMultiproof256,
    Array.size_map, bne_self_eq_false, rej, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    Array.emptyWithCapacity_eq, zip]
  rw [root, dec]
  constructor
  · simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩
  · apply Array.map_congr_left
    intro i hi
    rw [extractMerklePath256, height]
    exact paths _ (Array.mem_map_of_mem hi)

/-- Unpacking an honest proof gives every original sibling path in query order. -/
theorem unpackMultiproof256_packMultiproof256 (leaves : Array Hash256) (h : Nat)
    (qs : Array Nat) (sz : leaves.size = 2^h) (ne : 0 < qs.size)
    (bounds : ∀ i, i < qs.size → qs[i]! < leaves.size)
    (strict : ∀ i j, i < j → j < qs.size → qs[i]! < qs[j]!) :
    let tree := buildMerkleTree256 leaves
    unpackMultiproof256 keccakCompress256 (qs.map fun i => leaves.getD i zeroHash256)
      (packMultiproof256 tree qs) = qs.map (extractMerklePath256 tree) :=
  (steinerFrontier_and_paths leaves h qs sz ne bounds strict).2

/-- The public verifier accepts every packed opening on its supported domain.
The nonempty and height premises are the verifier's own wire-format guards. -/
theorem verifySteinerMultiproof256_packMultiproof256 (leaves : Array Hash256) (h : Nat)
    (qs : Array Nat) (sz : leaves.size = 2^h) (cap : h ≤ 64) (ne : 0 < qs.size)
    (bounds : ∀ i, i < qs.size → qs[i]! < leaves.size)
    (strict : ∀ i j, i < j → j < qs.size → qs[i]! < qs[j]!) :
    let tree := buildMerkleTree256 leaves
    verifySteinerMultiproof256 keccakCompress256 tree.root
      (qs.map fun i => leaves.getD i zeroHash256) (packMultiproof256 tree qs) = true := by
  obtain ⟨front, unpack⟩ := steinerFrontier_and_paths leaves h qs sz ne bounds strict
  have height := (buildMerkleTree256_spec leaves h sz).1
  dsimp only [verifySteinerMultiproof256]
  rw [front, unpack]
  simp only [packMultiproof256, height, cap, decide_true, Bool.true_and, Array.size_map]
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  have hi := bounds j hj'
  rw [getElem!_pos qs j hj'] at hi
  have ok := extractMerklePath256_verifies leaves h qs[j] sz hi
  rw [extractMerklePath256, height] at ok
  have get {α} (f : Nat → α) (d : α) : (qs.map f).getD j d = f qs[j] := by
    simp [Array.getD, hj']
  rw [← Array.getElem_eq_getD (h := hj') 0, get, get, extractMerklePath256, height,
    ← Array.getElem_eq_getD (h := hi) zeroHash256, extractDirections]
  simp only [hj', show qs[j] < 2^h by omega, decide_true, beq_self_eq_true, Bool.true_and]
  exact ok


end Aurora.Exec.KeccakDuplexMerkle
