module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ABTAndCAM.Node

public section
namespace Aurora.Core.ABT
open Aurora.Prelude

/-- Rate-12 Keccak sponge. Domain and total word count precede the payload.
A full block is permuted immediately, so padding gets a new block at the boundary. -/
@[expose] def foldWordsDigest384 (domain : UInt64) (ws : List UInt64) : Digest384 :=
  let framed := domain :: (encodeCount ws.length ++ ws)
  let (s, pos) := framed.foldl (fun (s, pos) w =>
    let next := xorRateLaneK s pos w
    if pos == 11 then (keccakF1600 next, 0) else (next, pos + 1)) (zeroKState, 0)
  let out := keccakF1600 (xorRateLaneK (xorRateLaneK s pos 0x06) 11 0x8000000000000000)
  ⟨out.a00, out.a01, out.a02, out.a03, out.a04, out.a05⟩

/-- The first lane is the number of live payload lanes. Five means another
block follows. A final block with count zero distinguishes exact multiples. -/
@[expose] def wordBlock (xs : List UInt64) : Digest384 :=
  ⟨UInt64.ofNat (xs.take 5).length, xs[0]?.getD 0, xs[1]?.getD 0,
    xs[2]?.getD 0, xs[3]?.getD 0, xs[4]?.getD 0⟩

private def unpackBlock (d : Digest384) : List UInt64 :=
  [d.w1, d.w2, d.w3, d.w4, d.w5].take d.w0.toNat

private theorem unpackBlock_wordBlock (xs : List UInt64) :
    unpackBlock (wordBlock xs) = xs.take 5 := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> rfl

theorem wordBlock_eq_take {xs ys : List UInt64} (h : wordBlock xs = wordBlock ys) :
    xs.take 5 = ys.take 5 := by
  simpa only [unpackBlock_wordBlock] using congrArg unpackBlock h

/-- Bind the source blocks to the sponge output under H. This extra pass
permits a reduction to a binary H collision, without an assumption that
Keccak's truncated sponge output determines its input. -/
@[expose] def bindWordBlocks (H : Digest384 → Digest384 → Digest384)
    (finish : Digest384) (xs : List UInt64) : Digest384 :=
  H (wordBlock xs)
    (if 5 ≤ xs.length then bindWordBlocks H finish (xs.drop 5) else finish)
termination_by xs.length
decreasing_by simp only [List.length_drop]; omega

/-- Collect full blocks newest first. The short block is always present, even
when the payload is empty or the last full block ends at the boundary. -/
private def bindBlocksRev (H : Digest384 → Digest384 → Digest384) (finish : Digest384) :
    List UInt64 → List Digest384 → Digest384
  | x₀ :: x₁ :: x₂ :: x₃ :: x₄ :: rest, acc =>
    bindBlocksRev H finish rest (⟨5, x₀, x₁, x₂, x₃, x₄⟩ :: acc)
  | tail, acc => acc.foldl (fun d b => H b d) (H (wordBlock tail) finish)

private theorem bindBlocksRev_eq (H : Digest384 → Digest384 → Digest384) (finish : Digest384)
    (xs : List UInt64) (acc : List Digest384) :
    bindBlocksRev H finish xs acc = acc.foldl (fun d b => H b d) (bindWordBlocks H finish xs) := by
  rw [bindWordBlocks]
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, rest⟩⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [bindBlocksRev, bindBlocksRev_eq H finish rest, ite_eq_left (by simp only [List.length_cons]; omega)]
    rfl
termination_by xs.length
decreasing_by simp only [List.length_cons]; omega

/-- Linear traversal with a tail call per complete block and a final left fold. -/
def bindWordBlocksFast (H : Digest384 → Digest384 → Digest384)
    (finish : Digest384) (xs : List UInt64) : Digest384 :=
  bindBlocksRev H finish xs []

@[csimp] theorem bindWordBlocks_csimp : bindWordBlocks = bindWordBlocksFast := by
  funext H finish xs
  rw [bindWordBlocksFast, bindBlocksRev_eq, List.foldl_nil]

/-- Exact calls in the binary binding pass, from the outermost call down
to the terminal short block. The right operand is the actual chained digest. -/
@[expose] def blockInputs (H : Digest384 → Digest384 → Digest384)
    (finish : Digest384) (xs : List UInt64) : List (Digest384 × Digest384) :=
  (wordBlock xs, if 5 ≤ xs.length then bindWordBlocks H finish (xs.drop 5) else finish) ::
    (if 5 ≤ xs.length then blockInputs H finish (xs.drop 5) else [])
termination_by xs.length
decreasing_by simp only [List.length_drop]; omega

/-- Evidence from the two evaluations being compared. Membership proofs
are erased, while both ordered input pairs are retained at runtime. -/
structure CompressionWitness384 (H : Digest384 → Digest384 → Digest384)
    (left right : List (Digest384 × Digest384)) where
  pre₁ : Digest384 × Digest384
  pre₂ : Digest384 × Digest384
  left_mem : pre₁ ∈ left
  right_mem : pre₂ ∈ right
  distinct : pre₁ ≠ pre₂
  same : H pre₁.1 pre₁.2 = H pre₂.1 pre₂.2

@[expose] def CompressionWitness384.lift {H : Digest384 → Digest384 → Digest384}
    {xs ys xs' ys' : List (Digest384 × Digest384)} (c : CompressionWitness384 H xs ys)
    (l : ∀ p ∈ xs, p ∈ xs') (r : ∀ p ∈ ys, p ∈ ys') : CompressionWitness384 H xs' ys' :=
  ⟨c.pre₁, c.pre₂, l _ c.left_mem, r _ c.right_mem, c.distinct, c.same⟩

theorem CompressionWitness384.pointed {H : Digest384 → Digest384 → Digest384}
    {xs ys : List (Digest384 × Digest384)} (c : CompressionWitness384 H xs ys) :
    CollisionBetween H xs ys := by
  refine ⟨c.pre₁.1, c.pre₁.2, c.pre₂.1, c.pre₂.2, c.left_mem, c.right_mem, ?_, c.same⟩
  if h : c.pre₁.1 = c.pre₂.1 then exact .inr (fun h' => c.distinct (Prod.ext h h'))
  else exact .inl h

@[expose] def compareBlock24 (H : Digest384 → Digest384 → Digest384)
    (l r : Digest384) (xs ys : List UInt64)
    (h : bindWordBlocks H l xs = bindWordBlocks H r ys)
    (next : 5 ≤ xs.length → bindWordBlocks H l (xs.drop 5) = bindWordBlocks H r (ys.drop 5) →
      PSum (xs.drop 5 = ys.drop 5)
        (CompressionWitness384 H (blockInputs H l (xs.drop 5)) (blockInputs H r (ys.drop 5)))) :
    PSum (xs = ys) (CompressionWitness384 H (blockInputs H l xs) (blockInputs H r ys)) := by
  unfold blockInputs
  unfold bindWordBlocks at h
  if hb : wordBlock xs = wordBlock ys then
    have ht := wordBlock_eq_take hb
    have hl := congrArg List.length ht
    simp only [List.length_take] at hl
    if hx : 5 ≤ xs.length then
      have hy : 5 ≤ ys.length := by omega
      simp only [hx, hy, ↓reduceIte] at h ⊢
      if he : bindWordBlocks H l (xs.drop 5) = bindWordBlocks H r (ys.drop 5) then
        match next hx he with
        | .inl hd =>
          exact .inl (by
            calc xs = xs.take 5 ++ xs.drop 5 := (List.take_append_drop _ _).symm
                 _ = ys := by rw [ht, hd, List.take_append_drop])
        | .inr c => exact .inr (c.lift (fun _ hm => List.mem_cons_of_mem _ hm)
            (fun _ hm => List.mem_cons_of_mem _ hm))
      else
        exact .inr ⟨_, _, List.mem_cons_self, List.mem_cons_self, fun eq => he (congrArg Prod.snd eq), h⟩
    else
      rw [List.take_of_length_le (by omega : xs.length ≤ 5),
          List.take_of_length_le (by omega : ys.length ≤ 5)] at ht
      exact .inl ht
  else
    exact .inr ⟨_, _, List.mem_cons_self, List.mem_cons_self, fun eq => hb (congrArg Prod.fst eq), h⟩

/-- Compare aligned calls under a supplied digest equality. A mismatch
is reported at the first pair of distinct inputs with equal output. -/
@[expose] def bindWordBlocks_evidence (H : Digest384 → Digest384 → Digest384)
    (l r : Digest384) (xs ys : List UInt64)
    (h : bindWordBlocks H l xs = bindWordBlocks H r ys) :
    PSum (xs = ys) (CompressionWitness384 H (blockInputs H l xs) (blockInputs H r ys)) :=
  compareBlock24 H l r xs ys h (fun _ he => bindWordBlocks_evidence H l r _ _ he)
termination_by xs.length
decreasing_by simp only [List.length_drop]; omega

@[expose] def digestAt (ds : Array Digest384) (i : Nat) : Digest384 :=
  ds[i]?.getD ⟨0, 0, 0, 0, 0, 0⟩

@[expose] def childWords (ds : Array Digest384) : List (Nat × Nat) → List UInt64
  | [] => []
  | (k, i) :: rest =>
    let d := digestAt ds i
    encodeNatLimbs k ++ (d.w0 :: d.w1 :: d.w2 :: d.w3 :: d.w4 :: d.w5 :: childWords ds rest)

/-- Only child digests enter the preimage. Allocation order and sharing
are independent of the term. Every variable-length field is delimited. -/
@[expose] def nodePreimage384 (ds : Array Digest384) : ArenaNode24 → List UInt64
  | .bvar idx secret => 0 :: (if secret then 1 else 0) :: encodeNatLimbs idx
  | .opNode op kids weight secret =>
    1 :: (if secret then 1 else 0) :: weight ::
      (encodeNatLimbs kids.length ++ (op.encodeWords ++ childWords ds kids))

theorem bvar_preimage_no_wrap :
    nodePreimage384 #[] (.bvar 0) ≠ nodePreimage384 #[] (.bvar (2^64)) := by
  intro h
  have he := encodeNatLimbs_injective (List.cons.inj (List.cons.inj h).2).2
  exact absurd he (by decide)

@[expose] def computeNodeDigest384 (H : Digest384 → Digest384 → Digest384)
    (digests : Array Digest384) (node : ArenaNode24) : Digest384 :=
  let ws := nodePreimage384 digests node
  bindWordBlocks H (foldWordsDigest384 0xA024 ws) ws

/-- Compute the `CamSummary64v2` of an `ArenaNode24` from already-interned child summaries. -/
@[expose] def computeNodeSummaryV2 (summaries : Array CamSummary64v2) (node : ArenaNode24) :
    CamSummary64v2 :=
  match node with
  | .bvar idx isHid => CamSummary64v2.ofBVar idx isHid
  | .opNode op kids weight isHid =>
    let childPairs : List (Nat × CamSummary64v2) :=
      kids.map fun (k, idx) =>
        match summaries[idx]? with
        | some s => (k, s)
        | none   => (k, CamSummary64v2.ofBVar 0 false)
    CamSummary64v2.ofOp op childPairs weight isHid

end Aurora.Core.ABT
end
