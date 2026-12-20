module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax

public section

namespace Aurora.Proof.QromDuplex

open Aurora.Core.Syntax
open Aurora.Proof.MBP

/-! ## 3. Bridge 3 — Causal Query-Log Merkle Multi-Opening Extraction -/

/-- Input pair `(left, right)` to a 2-to-1 256-bit Merkle compression function. -/
structure HashInput where
  left  : Hash256
  right : Hash256
  deriving DecidableEq, Repr, Inhabited

/-- Time-ordered hash query log recording `(input, output)` evaluations of `H`. -/
abbrev HashLog := List (HashInput × Hash256)

/-- Every logged entry in `log` is a truthful evaluation of `H`. -/
@[expose] def HashLogConsistent (H : Hash256 → Hash256 → Hash256) (log : HashLog) : Prop :=
  ∀ e ∈ log, H e.1.left e.1.right = e.2

/-- Explicit hash collision witness inside `log`. -/
@[expose] def LogCollision (log : HashLog) : Prop :=
  ∃ e₁ ∈ log, ∃ e₂ ∈ log, e₁.1 ≠ e₂.1 ∧ e₁.2 = e₂.2

/-- Any collision in a consistent `HashLog` immediately yields a `Hash256Collision H`. -/
theorem logCollision_implies_hash256Collision (H : Hash256 → Hash256 → Hash256) (log : HashLog)
    (hCons : HashLogConsistent H log) (hCol : LogCollision log) : Hash256Collision H := by
  obtain ⟨e₁, he₁, e₂, he₂, hNe, hOutEq⟩ := hCol
  have h1 : H e₁.1.left e₁.1.right = e₁.2 := hCons e₁ he₁
  have h2 : H e₂.1.left e₂.1.right = e₂.2 := hCons e₂ he₂
  have hDiff : e₁.1.left ≠ e₂.1.left ∨ e₁.1.right ≠ e₂.1.right := by
    by_cases hL : e₁.1.left = e₂.1.left
    · right
      intro hR
      apply hNe
      rcases e₁ with ⟨⟨l₁, r₁⟩, o₁⟩
      rcases e₂ with ⟨⟨l₂, r₂⟩, o₂⟩
      dsimp only at hL hR
      rw [hL, hR]
    · exact Or.inl hL
  exact ⟨e₁.1.left, e₁.1.right, e₂.1.left, e₂.1.right, hDiff, h1.trans (hOutEq.trans h2.symm)⟩

/-- Scan `preLog` backwards for the most recent preimage of `digest`. -/
@[expose] def findPreimageAux : HashLog → Hash256 → Option HashInput
  | [], _ => none
  | (inp, out) :: rest, d => if out == d then some inp else findPreimageAux rest d

@[expose] def findPreimage (preLog : HashLog) (digest : Hash256) : Option HashInput :=
  findPreimageAux preLog.reverse digest

private theorem findPreimageAux_mem {log : HashLog} {d : Hash256} {inp : HashInput} :
    findPreimageAux log d = some inp → (inp, d) ∈ log := by
  induction log with
  | nil => intro h; cases h
  | cons hd tl ih =>
    cases hd with
    | mk hi ho =>
      unfold findPreimageAux
      cases hEq : (ho == d) with
      | true =>
        simp only [↓reduceIte]
        intro hSome
        injection hSome with hInp
        have hdEq : ho = d := beq_iff_eq.mp hEq
        subst hInp; subst hdEq
        exact .head _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        intro hSome
        exact .tail _ (ih hSome)

private theorem findPreimage_mem {preLog : HashLog} {d : Hash256} {inp : HashInput}
    (h : findPreimage preLog d = some inp) : (inp, d) ∈ preLog :=
  List.mem_reverse.mp (findPreimageAux_mem h)

/-- Canonical leaf index encoded by a bottom-up Merkle sibling path (`step.isRight = true` means
current node is left child, contributing bit `0`; `false` means right child, contributing bit `1`). -/
@[expose] def pathIndex : List MerkleStep256 → Nat
  | [] => 0
  | step :: rest => (if step.isRight then 0 else 1) + 2 * pathIndex rest

/-- **Computable Straight-Line Pre-Challenge Merkle Tree Extractor (`extractPreChallengeLeaf`):**
Walks top-down from `root` for `depth` steps along bit index `idx`, looking up each internal
node's preimage strictly in `preLog = log.take commitIdx`. -/
@[expose] def extractPreChallengeLeaf (preLog : HashLog) :
    Nat → Hash256 → Nat → Option Hash256
  | 0, cur, _ => some cur
  | d + 1, cur, idx =>
    match findPreimage preLog cur with
    | none => none
    | some inp =>
      let goLeft := (idx / (2 ^ d)) % 2 == 0
      let child := if goLeft then inp.left else inp.right
      extractPreChallengeLeaf preLog d child (idx % (2 ^ d))

/-- Check that every Merkle compression step along `path` from `cur` was logged in `log`. -/
@[expose] def pathStepsLogged (H : Hash256 → Hash256 → Hash256) (log : HashLog) :
    Hash256 → List MerkleStep256 → Bool
  | _, [] => true
  | cur, step :: rest =>
    let inp : HashInput :=
      if step.isRight then ⟨cur, step.sibling⟩ else ⟨step.sibling, cur⟩
    let next := H inp.left inp.right
    memBool (inp, next) log && pathStepsLogged H log next rest

/-- Full logged Merkle opening verification against `root` using `HashLog` evaluations. -/
@[expose] def verifyMerkleLog (H : Hash256 → Hash256 → Hash256) (log : HashLog)
    (leaf root : Hash256) (sibs : List MerkleStep256) : Bool :=
  verifyMerklePath256 H leaf root sibs && pathStepsLogged H log leaf sibs

/-- Predicate witnessing that some internal node along the verifying path from `leaf` to `root`
lacks ANY preimage in `preLog` (a post-challenge preimage/root guess!). -/
@[expose] def UnpreimagedInPrefix (preLog : HashLog) (H : Hash256 → Hash256 → Hash256) :
    Hash256 → List MerkleStep256 → Prop
  | _, [] => False
  | cur, step :: rest =>
    let next := if step.isRight then H cur step.sibling else H step.sibling cur
    findPreimage preLog next = none ∨ UnpreimagedInPrefix preLog H next rest

private theorem mem_take_imp_mem {α : Type} {x : α} :
    {n : Nat} → {l : List α} → x ∈ l.take n → x ∈ l
  | 0, _, h => by cases h
  | _ + 1, [], h => by cases h
  | n + 1, y :: ys, h => by
    simp only [List.take] at h
    cases List.mem_cons.mp h with
    | inl hEq => exact hEq ▸ .head _
    | inr hTl => exact .tail _ (mem_take_imp_mem hTl)

private theorem pathIndex_lt_pow2 : (sibs : List MerkleStep256) → pathIndex sibs < 2 ^ sibs.length
  | [] => by decide
  | step :: rest => by
    have ih := pathIndex_lt_pow2 rest
    unfold pathIndex
    simp only [List.length_cons, Nat.pow_succ]
    have bound := Nat.mul_le_mul_left 2 ih
    rw [Nat.mul_succ, Nat.mul_comm 2 (2 ^ rest.length)] at bound
    have bit : (if step.isRight then 0 else 1) < 2 := by split <;> decide
    rw [Nat.add_comm]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left bit _) bound

private theorem pathIndex_append_singleton (sibs : List MerkleStep256) (top : MerkleStep256) :
    pathIndex (sibs ++ [top]) =
      pathIndex sibs + (if top.isRight then 0 else 1) * 2 ^ sibs.length := by
  induction sibs with
  | nil =>
    simp [pathIndex]
  | cons s rest ih =>
    simp only [List.cons_append, pathIndex, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.add_assoc, Nat.mul_comm 2 (_ * _), Nat.mul_assoc]

private theorem computeMerkleRoot_append_singleton (H : Hash256 → Hash256 → Hash256)
    (leaf : Hash256) (sibs : List MerkleStep256) (top : MerkleStep256) :
    computeMerkleRoot256 H leaf (sibs ++ [top]) =
      let mid := computeMerkleRoot256 H leaf sibs
      if top.isRight then H mid top.sibling else H top.sibling mid := by
  induction sibs generalizing leaf with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.cons_append, computeMerkleRoot256, Aurora.Prelude.computeMerkleRoot]
    exact ih _

private theorem pathStepsLogged_append_singleton (H : Hash256 → Hash256 → Hash256) (log : HashLog)
    (leaf : Hash256) (sibs : List MerkleStep256) (top : MerkleStep256) :
    pathStepsLogged H log leaf (sibs ++ [top]) = true ↔
      pathStepsLogged H log leaf sibs = true ∧
      (let mid := computeMerkleRoot256 H leaf sibs
       let inp : HashInput := if top.isRight then ⟨mid, top.sibling⟩ else ⟨top.sibling, mid⟩
       (inp, H inp.left inp.right) ∈ log) := by
  induction sibs generalizing leaf with
  | nil =>
    simp only [List.nil_append, pathStepsLogged, computeMerkleRoot256, Aurora.Prelude.computeMerkleRoot, Bool.and_true, true_and]
    exact memBool_eq_true_iff _ log
  | cons s rest ih =>
    simp only [List.cons_append, pathStepsLogged, computeMerkleRoot256, Aurora.Prelude.computeMerkleRoot, Bool.and_eq_true]
    have hNextEq :
        H (if s.isRight then (⟨leaf, s.sibling⟩ : HashInput) else ⟨s.sibling, leaf⟩).left
          (if s.isRight then (⟨leaf, s.sibling⟩ : HashInput) else ⟨s.sibling, leaf⟩).right =
        (if s.isRight then H leaf s.sibling else H s.sibling leaf) := by
      cases s.isRight <;> rfl
    rw [hNextEq, ih]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩

private theorem unpreimaged_append_singleton (preLog : HashLog) (H : Hash256 → Hash256 → Hash256)
    (leaf : Hash256) (sibs : List MerkleStep256) (top : MerkleStep256) :
    UnpreimagedInPrefix preLog H leaf (sibs ++ [top]) ↔
      UnpreimagedInPrefix preLog H leaf sibs ∨
      findPreimage preLog
        (let mid := computeMerkleRoot256 H leaf sibs
         if top.isRight then H mid top.sibling else H top.sibling mid) = none := by
  induction sibs generalizing leaf with
  | nil =>
    simp only [List.nil_append, UnpreimagedInPrefix, computeMerkleRoot256, Aurora.Prelude.computeMerkleRoot, false_or, or_false]
  | cons s rest ih =>
    simp only [List.cons_append, UnpreimagedInPrefix, computeMerkleRoot256, Aurora.Prelude.computeMerkleRoot, ih]
    exact ⟨fun h => by rcases h with h1 | h2 | h3; exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2); exact Or.inr h3,
           fun h => by rcases h with (h1 | h2) | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3)⟩

private theorem causalLog_extract_aux (H : Hash256 → Hash256 → Hash256)
    (log : HashLog) (commitIdx : Nat) :
    (d : Nat) → (sibs : List MerkleStep256) → sibs.length = d →
    (leaf : Hash256) →
    pathStepsLogged H log leaf sibs = true →
    extractPreChallengeLeaf (log.take commitIdx) d
      (computeMerkleRoot256 H leaf sibs) (pathIndex sibs) = some leaf ∨
    LogCollision log ∨
    UnpreimagedInPrefix (log.take commitIdx) H leaf sibs
  | 0, [], _, leaf, _ => Or.inl rfl
  | 0, _ :: _, hLen, _, _ => by cases hLen
  | d + 1, [], hLen, _, _ => by cases hLen
  | d + 1, s :: rest, hLen, leaf, hLogged => by
    -- Split `s :: rest` into `init ++ [top]` where `init.length = d`.
    have hSplit : ∃ (init : List MerkleStep256) (top : MerkleStep256), s :: rest = init ++ [top] := by
      cases hRev : (s :: rest).reverse with
      | nil =>
        have hLen0 := congrArg List.length hRev
        simp at hLen0
      | cons top initRev =>
        refine ⟨initRev.reverse, top, ?_⟩
        have hBack := congrArg List.reverse hRev
        rw [List.reverse_reverse, List.reverse_cons] at hBack
        exact hBack
    obtain ⟨init, top, hEqList⟩ := hSplit
    rw [hEqList] at hLen hLogged ⊢
    have hInitLen : init.length = d := by
      simp only [List.length_append, List.length_singleton] at hLen
      exact Nat.succ.inj hLen
    obtain ⟨hInitLog, hTopLog⟩ := (pathStepsLogged_append_singleton H log leaf init top).mp hLogged
    rw [computeMerkleRoot_append_singleton, pathIndex_append_singleton, unpreimaged_append_singleton]
    let mid := computeMerkleRoot256 H leaf init
    let topInp : HashInput := if top.isRight then ⟨mid, top.sibling⟩ else ⟨top.sibling, mid⟩
    let rootVal : Hash256 := if top.isRight then H mid top.sibling else H top.sibling mid
    have hTopOut : H topInp.left topInp.right = rootVal := by
      dsimp only [topInp, rootVal]
      cases top.isRight <;> rfl
    have hTopInLog : (topInp, rootVal) ∈ log := hTopOut ▸ hTopLog
    unfold extractPreChallengeLeaf
    cases hFind : findPreimage (log.take commitIdx) rootVal with
    | none =>
      exact Or.inr (Or.inr (Or.inr rfl))
    | some preInp =>
      have hPreInLog : (preInp, rootVal) ∈ log := mem_take_imp_mem (findPreimage_mem hFind)
      by_cases hInpEq : preInp = topInp
      · subst hInpEq
        -- Compute top bit and remainder of `pathIndex init + bit * 2^d`.
        have hLtPow : pathIndex init < 2 ^ d := hInitLen ▸ pathIndex_lt_pow2 init
        have hPowPos : 0 < 2 ^ d := Nat.pow_pos (by decide : 0 < 2)
        have hDiv : (pathIndex init + (if top.isRight then 0 else 1) * 2 ^ init.length) / 2 ^ d =
            (if top.isRight then 0 else 1) := by
          rw [hInitLen, Nat.add_mul_div_right _ _ hPowPos, Nat.div_eq_of_lt hLtPow, Nat.zero_add]
        have hMod : (pathIndex init + (if top.isRight then 0 else 1) * 2 ^ init.length) % 2 ^ d =
            pathIndex init := by
          rw [hInitLen, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hLtPow]
        have hChild :
            (if (((pathIndex init + (if top.isRight then 0 else 1) * 2 ^ init.length) / 2 ^ d) % 2 == 0)
             then topInp.left else topInp.right) = mid := by
          rw [hDiv]
          dsimp only [topInp, mid]
          cases top.isRight <;> rfl
        dsimp only
        rw [hChild, hMod]
        cases causalLog_extract_aux H log commitIdx d init hInitLen leaf hInitLog with
        | inl hExt => exact Or.inl hExt
        | inr hOr =>
          cases hOr with
          | inl hCol => exact Or.inr (Or.inl hCol)
          | inr hUnp => exact Or.inr (Or.inr (Or.inl hUnp))
      · exact Or.inr (Or.inl ⟨(preInp, rootVal), hPreInLog, (topInp, rootVal), hTopInLog, hInpEq, rfl⟩)

/-- **Bridge 3 — Causal Query-Log Merkle Extraction or Collision
(`causalLog_merkle_extract_or_collision`):**
For ANY post-challenge Merkle opening `(leaf, sibs)` verifying against `root` under `verifyMerkleLog`:
1. `extractPreChallengeLeaf (log.take commitIdx) sibs.length root (pathIndex sibs) = some leaf`
   (the prover already committed that exact leaf *before* squeezing challenges), OR
2. `LogCollision log` (an explicit hash collision pair in `log`, implying `Hash256Collision H`), OR
3. `UnpreimagedInPrefix (log.take commitIdx) H leaf sibs` (an unlogged/unpreimaged post-challenge
   node or root guess). -/
theorem causalLog_merkle_extract_or_collision (H : Hash256 → Hash256 → Hash256)
    (log : HashLog) (commitIdx : Nat) (leaf root : Hash256) (sibs : List MerkleStep256)
    (hVer : verifyMerkleLog H log leaf root sibs = true) :
    extractPreChallengeLeaf (log.take commitIdx) sibs.length root (pathIndex sibs) = some leaf ∨
    LogCollision log ∨
    UnpreimagedInPrefix (log.take commitIdx) H leaf sibs := by
  unfold verifyMerkleLog verifyMerklePath256 Aurora.Prelude.verifyMerklePath at hVer
  rw [Bool.and_eq_true] at hVer
  obtain ⟨hRootEqB, hLogged⟩ := hVer
  have hRootEq : computeMerkleRoot256 H leaf sibs = root := beq_iff_eq.mp hRootEqB
  rw [← hRootEq]
  exact causalLog_extract_aux H log commitIdx sibs.length sibs rfl leaf hLogged

/-! ### 3.1 Concrete Depth-2 Inhabited Closed Extraction Witness -/

@[expose] def wLeaf0 : Hash256 := ⟨10, 0, 0, 0⟩
@[expose] def wLeaf1 : Hash256 := ⟨11, 0, 0, 0⟩
@[expose] def wLeaf2 : Hash256 := ⟨12, 0, 0, 0⟩
@[expose] def wLeaf3 : Hash256 := ⟨13, 0, 0, 0⟩
@[expose] def wNode0 : Hash256 := defaultCompress256 wLeaf0 wLeaf1
@[expose] def wNode1 : Hash256 := defaultCompress256 wLeaf2 wLeaf3
@[expose] def wRoot  : Hash256 := defaultCompress256 wNode0 wNode1

/-- Depth-2 query log with 3 pre-challenge tree hashes (`commitIdx = 3`) + 1 post-challenge entry. -/
@[expose] def depth2WitnessLog : HashLog :=
  [ (⟨wLeaf0, wLeaf1⟩, wNode0),
    (⟨wLeaf2, wLeaf3⟩, wNode1),
    (⟨wNode0, wNode1⟩, wRoot),
    (⟨wLeaf0, wLeaf2⟩, defaultCompress256 wLeaf0 wLeaf2) ]

/-- Sibling path for leaf index `2` (`wLeaf2`: left child of `wNode1`, `wNode1` right child of `wRoot`). -/
@[expose] def depth2WitnessPath : List MerkleStep256 :=
  [ ⟨wLeaf3, true⟩, ⟨wNode0, false⟩ ]

set_option maxRecDepth 16384 in
/-- Closed depth-2 inhabited witness certifying `HashLogConsistent`, `verifyMerkleLog = true`,
and exact straight-line pre-challenge extraction `extractPreChallengeLeaf ... = some wLeaf2`,
plus a closed `LogCollision` witness. -/
theorem depth2_merkle_extraction_witness :
    HashLogConsistent defaultCompress256 depth2WitnessLog ∧
    verifyMerkleLog defaultCompress256 depth2WitnessLog wLeaf2 wRoot depth2WitnessPath = true ∧
    extractPreChallengeLeaf (depth2WitnessLog.take 3) 2 wRoot (pathIndex depth2WitnessPath) = some wLeaf2 ∧
    LogCollision [(⟨wLeaf0, wLeaf1⟩, wLeaf0), (⟨wLeaf1, wLeaf0⟩, wLeaf0)] := by
  have hNeRootNode1 : wRoot ≠ wNode1 := by
    intro h
    have hw : wRoot.w0 = wNode1.w0 := congrArg (fun x : Hash256 => x.w0) h
    exact absurd hw (by decide)
  have hNeLeaf01 : wLeaf0 ≠ wLeaf1 := by
    intro h
    have hw : wLeaf0.w0 = wLeaf1.w0 := congrArg (fun x : Hash256 => x.w0) h
    exact absurd hw (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    cases List.mem_cons.mp he with
    | inl h0 => subst h0; rfl
    | inr h1 =>
      cases List.mem_cons.mp h1 with
      | inl h1' => subst h1'; rfl
      | inr h2 =>
        cases List.mem_cons.mp h2 with
        | inl h2' => subst h2'; rfl
        | inr h3 =>
          cases List.mem_cons.mp h3 with
          | inl h3' => subst h3'; rfl
          | inr h4 => cases h4
  · rw [verifyMerkleLog, Bool.and_eq_true]
    refine ⟨beq_iff_eq.mpr (show computeMerkleRoot256 defaultCompress256 wLeaf2
      depth2WitnessPath = wRoot from rfl), ?_⟩
    change (memBool (HashInput.mk wLeaf2 wLeaf3, wNode1) depth2WitnessLog &&
      (memBool (HashInput.mk wNode0 wNode1, wRoot) depth2WitnessLog && true)) = true
    rw [Bool.and_eq_true, Bool.and_true, memBool_eq_true_iff, memBool_eq_true_iff]
    exact ⟨.tail _ (.head _), .tail _ (.tail _ (.head _))⟩
  · have hBeqF : (wRoot == wNode1) = false := beq_eq_false_iff_ne.mpr hNeRootNode1
    have hIdx : pathIndex depth2WitnessPath = 2 := rfl
    rw [hIdx]
    have hFindRoot : findPreimage (depth2WitnessLog.take 3) wRoot = some (HashInput.mk wNode0 wNode1) := by
      unfold findPreimage depth2WitnessLog
      simp only [List.take, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        findPreimageAux, beq_self_eq_true, ↓reduceIte]
    have hFindNode1 : findPreimage (depth2WitnessLog.take 3) wNode1 = some (HashInput.mk wLeaf2 wLeaf3) := by
      unfold findPreimage depth2WitnessLog
      simp only [List.take, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        findPreimageAux, hBeqF, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rw [extractPreChallengeLeaf, hFindRoot]
    change extractPreChallengeLeaf (depth2WitnessLog.take 3) 1 wNode1 0 = some wLeaf2
    rw [extractPreChallengeLeaf, hFindNode1]
    rfl
  · refine ⟨(⟨wLeaf0, wLeaf1⟩, wLeaf0), .head _,
            (⟨wLeaf1, wLeaf0⟩, wLeaf0), .tail _ (.head _), ?_, rfl⟩
    intro h
    exact hNeLeaf01 (congrArg HashInput.left h)

/-! ### 3.2 Full-width prefix extraction

The log contains compression inputs. Recomputing their images under the
verifier's H rules out inconsistent claimed outputs. Directions go from
leaf to root, so the recursive call finds the parent before either child.
Only the committed prefix is available to this algorithm. -/

section Causal384

/-- Use the transparent wire comparison in the prefix scan and its replay. -/
@[expose, instance_reducible] def decideDigest384 : DecidableEq Digest384 :=
  fun a b => decidable_of_iff
    (a.w0 = b.w0 ∧ a.w1 = b.w1 ∧ a.w2 = b.w2 ∧ a.w3 = b.w3 ∧ a.w4 = b.w4 ∧ a.w5 = b.w5)
    ⟨fun h => by cases a; cases b; rw [Aurora.Prelude.Digest384.mk.injEq]; exact h,
     fun h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

attribute [local instance] decideDigest384

abbrev HashLog384 := List (Digest384 × Digest384)

@[expose] def extractPrefixOpening {D S : Type} [DecidableEq D]
    (step : D → Bool → S) (H : D → D → D) (pre : List (D × D)) (root : D) :
    List Bool → Option (D × List S)
  | [] => some (root, [])
  | b :: bs => do
    let (parent, path) ← extractPrefixOpening step H pre root bs
    let (l, r) ← pre.find? (fun pair => decide (H pair.1 pair.2 = parent))
    if b then some (l, step r true :: path) else some (r, step l false :: path)

private theorem prefixOpening_correct {D S : Type} [DecidableEq D]
    (step : D → Bool → S) (side : S → Bool) (sib : S → D)
    (hSide : ∀ d b, side (step d b) = b) (hSib : ∀ d b, sib (step d b) = d)
    (H : D → D → D) (pre : List (D × D)) (root : D) (bits : List Bool)
    (leaf : D) (path : List S)
    (h : extractPrefixOpening step H pre root bits = some (leaf, path)) :
    path.map side = bits ∧ Aurora.Prelude.computeMerkleRoot side sib H leaf path = root := by
  induction bits generalizing leaf path with
  | nil =>
    simp only [extractPrefixOpening, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    cases up : extractPrefixOpening step H pre root bs with
    | none => simp [extractPrefixOpening, up] at h
    | some pair =>
      obtain ⟨parent, tail⟩ := pair
      obtain ⟨dirs, valid⟩ := ih parent tail up
      cases hit : pre.find? (fun pair => decide (H pair.1 pair.2 = parent)) with
      | none => simp [extractPrefixOpening, up, hit] at h
      | some pair =>
        obtain ⟨l, r⟩ := pair
        have he := List.find?_some hit
        have eq : H l r = parent := of_decide_eq_true he
        cases b <;> simp [extractPrefixOpening, up, hit] at h <;>
          obtain ⟨rfl, rfl⟩ := h <;>
          simp only [List.map, hSide, dirs, Aurora.Prelude.computeMerkleRoot, hSib,
            Bool.false_eq_true, ↓reduceIte, eq, valid, and_self]

private theorem prefixOpening_inputs_mem {D S : Type} [DecidableEq D]
    (step : D → Bool → S) (side : S → Bool) (sib : S → D)
    (hSide : ∀ d b, side (step d b) = b) (hSib : ∀ d b, sib (step d b) = d)
    (H : D → D → D) (pre : List (D × D)) (root : D) (bits : List Bool)
    (leaf : D) (path : List S)
    (h : extractPrefixOpening step H pre root bits = some (leaf, path)) :
    ∀ q ∈ Aurora.Prelude.merkleInputs side sib H leaf path, q ∈ pre := by
  induction bits generalizing leaf path with
  | nil =>
    simp only [extractPrefixOpening, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro q hq; cases hq
  | cons b bs ih =>
    cases up : extractPrefixOpening step H pre root bs with
    | none => simp [extractPrefixOpening, up] at h
    | some pair =>
      obtain ⟨parent, tail⟩ := pair
      cases hit : pre.find? (fun pair => decide (H pair.1 pair.2 = parent)) with
      | none => simp [extractPrefixOpening, up, hit] at h
      | some pair =>
        have hMem : pair ∈ pre := List.mem_of_find?_eq_some hit
        have found := List.find?_some hit
        have eq : H pair.1 pair.2 = parent := of_decide_eq_true found
        obtain ⟨l, r⟩ := pair
        cases b <;> simp [extractPrefixOpening, up, hit] at h <;>
          obtain ⟨rfl, rfl⟩ := h <;>
          intro q hq <;>
          simp only [Aurora.Prelude.merkleInputs, hSide, hSib, Bool.false_eq_true,
            ↓reduceIte, eq, List.mem_cons] at hq <;>
          rcases hq with rfl | hTail
        · exact hMem
        · exact ih parent tail up q hTail
        · exact hMem
        · exact ih parent tail up q hTail

/-- A failed walk identifies a particular reachable ancestor with no logged
compression input, possibly the root itself. -/
theorem prefixOpening_missing {D S : Type} [DecidableEq D]
    (step : D → Bool → S) (H : D → D → D) (pre : List (D × D)) (root : D)
    (bits : List Bool) (h : extractPrefixOpening step H pre root bits = none) :
    ∃ lower b upper parent path, bits = lower ++ b :: upper ∧
      extractPrefixOpening step H pre root upper = some (parent, path) ∧
      ∀ e ∈ pre, H e.1 e.2 ≠ parent := by
  induction bits with
  | nil => cases h
  | cons b bs ih =>
    cases up : extractPrefixOpening step H pre root bs with
    | none =>
      obtain ⟨lo, bit, hi, p, path, eq, ep, miss⟩ := ih up
      exact ⟨b :: lo, bit, hi, p, path, congrArg (b :: ·) eq, ep, miss⟩
    | some pair =>
      obtain ⟨p, path⟩ := pair
      cases hit : pre.find? (fun e => decide (H e.1 e.2 = p)) with
      | none =>
        exact ⟨[], b, bs, p, path, rfl, up, fun e he eq =>
          List.find?_eq_none.mp hit e he (decide_eq_true eq)⟩
      | some pair =>
        obtain ⟨l, r⟩ := pair
        cases b <;> simp [extractPrefixOpening, up, hit] at h

@[expose] def extractPreChallengeLeaf384 (H : Digest384 → Digest384 → Digest384)
    (pre : HashLog384) (root : Digest384) (bits : List Bool) : Option Digest384 :=
  (extractPrefixOpening Aurora.Prelude.MerkleStep384.mk H pre root bits).map Prod.fst

@[expose] def merklePathInputs384 (H : Digest384 → Digest384 → Digest384)
    (leaf : Digest384) (path : List MerkleStep384) : List (Digest384 × Digest384) :=
  Aurora.Prelude.merkleInputs Aurora.Prelude.MerkleStep384.isRight
    Aurora.Prelude.MerkleStep384.sibling H leaf path

/-- Verification uses the actual Prelude path verifier. The recovered path
is independently reconstructed from the root and directions alone, and any
mismatch localizes a concrete `CollisionBetween` pair between the pre-challenge
query log `log.take commitIdx` and `merklePathInputs384 H leaf path` (rather
than a pigeonhole-true existential over all 384-bit pairs). -/
theorem causalLog_merkle384_extract_or_collision (H : Digest384 → Digest384 → Digest384)
    (log : HashLog384) (commitIdx : Nat) (leaf root : Digest384) (path : List MerkleStep384)
    (h : verifyMerklePath384 H leaf root path = true) :
    extractPreChallengeLeaf384 H (log.take commitIdx) root (path.map Aurora.Prelude.MerkleStep384.isRight) =
        some leaf ∨
    Aurora.Prelude.CollisionBetween H (log.take commitIdx) (merklePathInputs384 H leaf path) ∨
    extractPrefixOpening Aurora.Prelude.MerkleStep384.mk H (log.take commitIdx) root
      (path.map Aurora.Prelude.MerkleStep384.isRight) = none := by
  unfold extractPreChallengeLeaf384
  cases ex : extractPrefixOpening Aurora.Prelude.MerkleStep384.mk H (log.take commitIdx) root
      (path.map Aurora.Prelude.MerkleStep384.isRight) with
  | none => exact Or.inr (Or.inr rfl)
  | some pair =>
    obtain ⟨l, p⟩ := pair
    obtain ⟨dirs, ok⟩ := prefixOpening_correct Aurora.Prelude.MerkleStep384.mk Aurora.Prelude.MerkleStep384.isRight
      Aurora.Prelude.MerkleStep384.sibling (fun _ _ => rfl) (fun _ _ => rfl) H _ root _ l p ex
    have hInPre := prefixOpening_inputs_mem Aurora.Prelude.MerkleStep384.mk Aurora.Prelude.MerkleStep384.isRight
      Aurora.Prelude.MerkleStep384.sibling (fun _ _ => rfl) (fun _ _ => rfl) H _ root _ l p ex
    have hv : verifyMerklePath384 H l root p = true :=
      (digest384Eq_eq_true_iff _ root).mpr ok
    rcases Aurora.Prelude.verifyMerklePath_binding_on_paths Aurora.Prelude.MerkleStep384.isRight
        Aurora.Prelude.MerkleStep384.sibling digest384Eq digest384Eq_eq_true_iff
        H l leaf root p path dirs hv h with eq | col
    · exact Or.inl (congrArg some eq)
    · exact Or.inr (Or.inl (col.mono hInPre (fun _ hq => hq)))

set_option maxRecDepth 16384 in
/-- Both orientations, with a later entry excluded. Removing the root
query from the allowed prefix makes the same walk fail. -/
theorem depth2_merkle384_extraction_witness :
    let a : Digest384 := ⟨1,2,3,4,5,6⟩
    let b : Digest384 := ⟨7,8,9,10,11,12⟩
    let c : Digest384 := ⟨13,14,15,16,17,18⟩
    let d := defaultCompress384 a b
    let root := defaultCompress384 c d
    let log : HashLog384 := [(a,b),(c,d),(b,c)]
    let path : List MerkleStep384 := [⟨b,true⟩, ⟨c,false⟩]
    verifyMerklePath384 defaultCompress384 a root path = true ∧
    extractPreChallengeLeaf384 defaultCompress384 (log.take 2) root [true,false] = some a ∧
    extractPreChallengeLeaf384 defaultCompress384 (log.take 1) root [true,false] = none := by
  intro a b c d root log path
  have ne : d ≠ root := by
    intro eq
    exact absurd (congrArg Aurora.Prelude.Digest384.w0 eq) (by decide)
  refine ⟨(digest384Eq_eq_true_iff root root).mpr rfl, ?_⟩
  change defaultCompress384 a b ≠ defaultCompress384 c (defaultCompress384 a b) at ne
  simp [extractPreChallengeLeaf384, extractPrefixOpening, log, d, root, List.find?, ne]

end Causal384

end Aurora.Proof.QromDuplex

end
