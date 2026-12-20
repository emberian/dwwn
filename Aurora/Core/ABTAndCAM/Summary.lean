module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ABTAndCAM.Substitution

public section
namespace Aurora.Core.ABT
open Aurora.Core

/-! ## 4. Packed 64-Bit `CamSummary64` Metadata & Fast-Filter Bypass Theorems -/

/-- Packed 64-bit metadata header for `AuroraCAM` 128-bit DAG nodes:
`tag(6b) | grade(3b) | looseB(1b) | hasGhost(1b) | sealSym(1b) | maxLooseBVar(16b) | hash36(36b)`. -/
structure CamSummary64 where
  tag          : UInt8   -- 6 bits [0..5]
  gradeBits    : UInt8   -- 3 bits [6..8]
  looseB       : Bool    -- 1 bit  [9]
  hasGhost     : Bool    -- 1 bit  [10]
  sealSym      : Bool    -- 1 bit  [11]
  maxLooseBVar : Nat     -- 16 bits [12..27] (exact unclipped Nat kept in algebraic model)
  hash36       : UInt64  -- 36 bits [28..63]
  deriving DecidableEq, Repr, Inhabited

namespace CamSummary64

/-- Saturating 16-bit de Bruijn ceiling (`Nat.min m 65535`: `65535 = 0xFFFF` acts as the sticky
overflow sentinel so indices `≥ 65535` never wrap modulo `65536` to a smaller index in hardware headers). -/
@[expose] def capMaxLoose16 (m : Nat) : Nat :=
  Nat.min m 65535

theorem capMaxLoose16_le (m : Nat) : capMaxLoose16 m ≤ 65535 :=
  Nat.min_le_right m 65535

theorem capMaxLoose16_eq_of_lt {m : Nat} (h : m < 65535) : capMaxLoose16 m = m :=
  Nat.min_eq_left (Nat.le_of_lt h)

/-- Pack `CamSummary64` into one 64-bit hardware header word
(`tag(6b) | grade(3b) | looseB(1b) | hasGhost(1b) | sealSym(1b) | maxLooseBVar(16b, saturated at 65535) | hash36(36b)`). -/
@[expose] def toWord64 (s : CamSummary64) : UInt64 :=
  let nTag   : Nat := s.tag.toNat % 64
  let nGrade : Nat := (s.gradeBits.toNat % 8) * 64
  let nLoose : Nat := (if s.looseB then 1 else 0) * 512
  let nGhost : Nat := (if s.hasGhost then 1 else 0) * 1024
  let nSeal  : Nat := (if s.sealSym then 1 else 0) * 2048
  let nMaxB  : Nat := capMaxLoose16 s.maxLooseBVar * 4096
  let nHash  : Nat := (s.hash36.toNat % 68719476736) * 268435456
  UInt64.ofNat (nTag + nGrade + nLoose + nGhost + nSeal + nMaxB + nHash)

/-- Unpack a 64-bit hardware header word into `CamSummary64`. -/
@[expose] def ofWord64 (w : UInt64) : CamSummary64 :=
  let n := w.toNat
  { tag          := UInt8.ofNat (n % 64)
    gradeBits    := UInt8.ofNat ((n / 64) % 8)
    looseB       := decide (((n / 512) % 2) = 1)
    hasGhost     := decide (((n / 1024) % 2) = 1)
    sealSym      := decide (((n / 2048) % 2) = 1)
    maxLooseBVar := (n / 4096) % 65536
    hash36       := UInt64.ofNat ((n / 268435456) % 68719476736) }

/-- Concrete roundtrip verification for `toWord64` / `ofWord64` across all seven bitfields. -/
theorem ofWord64_toWord64_sample :
    let s : CamSummary64 :=
      { tag := 13, gradeBits := 5, looseB := true, hasGhost := false,
        sealSym := true, maxLooseBVar := 1029, hash36 := 0x123456789 }
    ofWord64 (toWord64 s) = s := by
  decide

/-- Full 64-bit SplitMix64 bijective avalanche mixer (replaces mod-`2^36`-collapsed FNV prime
`1099511628211 = 2^40 + 435` whose truncation collapsed upper-bit entropy to multiplier `435`). -/
@[expose] def splitMix64 (x : UInt64) : UInt64 :=
  let z1 := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94d049bb133111eb
  z2 ^^^ (z2 >>> 31)

/-- Summary of a de Bruijn variable `.bvar idx`. -/
@[expose] def ofBVar (idx : Nat) : CamSummary64 where
  tag          := 0
  gradeBits    := 0
  looseB       := true
  hasGhost     := false
  sealSym      := false
  maxLooseBVar := idx
  hash36       := splitMix64 (UInt64.ofNat idx + 0x9e3779b97f4a7c15) &&& 0xFFFFFFFFF

/-- Indices `≥ 65535` saturate cleanly at the sticky sentinel `65535` instead of wrapping mod `65536` to `0`. -/
theorem saturated_bvar65536_not_wrapped :
    let s := ofBVar 65536
    (ofWord64 (toWord64 s)).maxLooseBVar = 65535 := by
  decide

/-- Adjust a child's `(looseB, maxLooseBVar)` pair when crossing `k` binders into its parent. -/
@[expose] def liftBinderScope (k : Nat) (child : CamSummary64) : Bool × Nat :=
  if child.looseB && decide (k ≤ child.maxLooseBVar) then
    (true, child.maxLooseBVar - k)
  else
    (false, 0)

/-- Constructive maximum of two `Nat`s (avoiding `Std`/`Grind` classical order instances). -/
@[expose] def natMax (a b : Nat) : Nat :=
  if a ≤ b then b else a

theorem le_natMax_left (a b : Nat) : a ≤ natMax a b := by
  unfold natMax
  if h : a ≤ b then
    simp only [h, ↓reduceIte]
  else
    simp only [h, ↓reduceIte]
    exact Nat.le_refl a

theorem le_natMax_right (a b : Nat) : b ≤ natMax a b := by
  unfold natMax
  if h : a ≤ b then
    simp only [h, ↓reduceIte]
    exact Nat.le_refl b
  else
    simp only [h, ↓reduceIte]
    exact Nat.le_of_lt (Nat.lt_of_not_le h)

/-- Fold homomorphically over `(binderCount, childSummary)` pairs to compute a parent node's summary,
accumulating the full 64-bit SplitMix64 state without premature mod-`2^36` truncation. -/
@[expose] def foldChildSummaries :
    List (Nat × CamSummary64) → Bool × Nat × Bool × Bool × UInt64
  | [] => (false, 0, false, false, 0x9e3779b97f4a7c15)
  | (k, cs) :: rest =>
    let (rLoose, rMax, rGhost, rSeal, rHash) := foldChildSummaries rest
    let (cLoose, cMax) := liftBinderScope k cs
    let loose' := cLoose || rLoose
    let max' :=
      if cLoose && rLoose then natMax cMax rMax
      else if cLoose then cMax
      else rMax
    let ghost' := cs.hasGhost || rGhost
    let seal'  := cs.sealSym || rSeal
    let childMix := splitMix64 (cs.hash36 + UInt64.ofNat k * 0x9e3779b97f4a7c15 + 0x517cc1b727220a95)
    let hash'    := splitMix64 (rHash ^^^ childMix)
    (loose', max', ghost', seal', hash')

/-- Homomorphic node-construction summary combinator (`O(arity)` word ops, zero subtree traversal),
accumulating `op.tag6`, `op.payloadMix`, and child summaries in full 64-bit SplitMix64 and masking
to 36 bits (`&&& 0xFFFFFFFFF`) ONLY at final `CamSummary64` packing. -/
@[expose] def ofNode (op : KernelOp) (children : List (Nat × CamSummary64)) : CamSummary64 :=
  let (cLoose, cMax, cGhost, cSeal, cHash) := foldChildSummaries children
  let opMix := splitMix64 (UInt64.ofNat op.tag6.toNat * 0x9e3779b97f4a7c15 + op.payloadMix)
  let rawHash := splitMix64 (cHash ^^^ opMix)
  { tag          := op.tag6
    gradeBits    := 0
    looseB       := cLoose
    hasGhost     := op.hasGhostHead || cGhost
    sealSym      := op.hasSealedHead || cSeal
    maxLooseBVar := cMax
    hash36       := rawHash &&& 0xFFFFFFFFF }

end CamSummary64

mutual
  /-- Homomorphic `CamSummary64` of an `ABT` term. -/
  @[expose] def summaryOf : ABT → CamSummary64
    | .bvar idx => CamSummary64.ofBVar idx
    | .node op kids => CamSummary64.ofNode op (summaryKids kids)

  @[expose] def summaryKids :
      {ks : List Nat} → ScopedKids ks → List (Nat × CamSummary64)
    | _, .nil => []
    | _, .cons k body rest => (k, summaryOf body) :: summaryKids rest
end

private theorem foldChildSummaries_escape_bound
    (children : List (Nat × CamSummary64)) :
    ∀ {k : Nat} {cs : CamSummary64},
      (k, cs) ∈ children →
      cs.looseB = true →
      k ≤ cs.maxLooseBVar →
      (CamSummary64.foldChildSummaries children).1 = true ∧
      cs.maxLooseBVar - k ≤ (CamSummary64.foldChildSummaries children).2.1 := by
  induction children with
  | nil => intro _ _ hmem; cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨k₀, cs₀⟩
    intro k cs hmem hloose hle
    cases List.mem_cons.mp hmem with
    | inl heq =>
      cases heq
      unfold CamSummary64.foldChildSummaries
      rcases hRec : CamSummary64.foldChildSummaries tl with ⟨rLoose, rMax, rGhost, rSeal, rHash⟩
      simp only [CamSummary64.liftBinderScope, hloose, hle, decide_true, Bool.and_self,
        ↓reduceIte, Bool.true_or, Bool.true_and]
      cases rLoose with
      | false => exact ⟨trivial, Nat.le_refl _⟩
      | true => exact ⟨trivial, CamSummary64.le_natMax_left _ _⟩
    | inr htl =>
      obtain ⟨hTlLoose, hTlBound⟩ := ih htl hloose hle
      unfold CamSummary64.foldChildSummaries
      rcases hRec : CamSummary64.foldChildSummaries tl with ⟨rLoose, rMax, rGhost, rSeal, rHash⟩
      rcases hLift : CamSummary64.liftBinderScope k₀ cs₀ with ⟨cLoose, cMax⟩
      rw [hRec] at hTlLoose hTlBound
      dsimp only at hTlLoose hTlBound ⊢
      subst hTlLoose
      cases cLoose with
      | false =>
        exact ⟨rfl, hTlBound⟩
      | true =>
        exact ⟨rfl, Nat.le_trans hTlBound (CamSummary64.le_natMax_right _ _)⟩

mutual
  /-- Master bounded-agreement theorem driving both `closed_subst_bypass` and
  `open_cutoff_substAt_bypass`: if `σ` fixes every de Bruijn variable up to `maxLooseBVar`
  (when `looseB = true`), then `subst σ t = t`. -/
  theorem subst_eq_self_of_agree_below (σ : Nat → ABT) :
      (t : ABT) →
      (∀ i : Nat, (summaryOf t).looseB = true → i ≤ (summaryOf t).maxLooseBVar → σ i = .bvar i) →
      subst σ t = t
    | .bvar idx, hAgree =>
      hAgree idx rfl (Nat.le_refl idx)
    | .node op kids, hAgree => by
      refine congrArg (ABT.node op)
        (substKids_eq_self_of_agree_below σ (summaryKids kids) kids ?_ (fun _ hp => hp))
      intro k cs hmem hloose hle i hi
      obtain ⟨hNodeLoose, hNodeBound⟩ :=
        foldChildSummaries_escape_bound (summaryKids kids) hmem hloose hle
      exact hAgree i hNodeLoose (Nat.le_trans hi hNodeBound)

  theorem substKids_eq_self_of_agree_below (σ : Nat → ABT)
      (allSummaries : List (Nat × CamSummary64)) :
      {ks : List Nat} → (kids : ScopedKids ks) →
      (∀ k cs, (k, cs) ∈ allSummaries → cs.looseB = true → k ≤ cs.maxLooseBVar →
        ∀ i, i ≤ cs.maxLooseBVar - k → σ i = .bvar i) →
      (∀ p, p ∈ summaryKids kids → p ∈ allSummaries) →
      substKids σ kids = kids
    | _, .nil, _, _ => rfl
    | _, .cons k body rest, hParent, hSub => by
      have hHeadMem : (k, summaryOf body) ∈ allSummaries :=
        hSub (k, summaryOf body) (.head _)
      have hBody : subst (liftSubst k σ) body = body := by
        apply subst_eq_self_of_agree_below (liftSubst k σ) body
        intro j hBodyLoose hjMax
        unfold liftSubst
        by_cases hjk : j < k
        · simp [hjk]
        · have hkj : k ≤ j := Nat.le_of_not_lt hjk
          have hkMax : k ≤ (summaryOf body).maxLooseBVar := Nat.le_trans hkj hjMax
          have hjb : j - k ≤ (summaryOf body).maxLooseBVar - k := Nat.sub_le_sub_right hjMax k
          have hσ : σ (j - k) = .bvar (j - k) :=
            hParent k (summaryOf body) hHeadMem hBodyLoose hkMax (j - k) hjb
          simp only [hjk, ↓reduceIte, hσ, rename]
          exact congrArg ABT.bvar (Nat.sub_add_cancel hkj)
      have hRest : substKids σ rest = rest :=
        substKids_eq_self_of_agree_below σ allSummaries rest hParent
          (fun p hp => hSub p (.tail _ hp))
      simp only [substKids, hBody, hRest]
end

/-- **Fast-Filter Theorem 1 (`closed_subst_bypass`):**
Any term with `(summaryOf t).looseB = false` is invariant under arbitrary parallel substitution `σ`,
licensing an $O(1)$ 1-cycle substitution bypass in `AuroraCAM`. -/
theorem closed_subst_bypass (σ : Nat → ABT) (t : ABT)
    (hClosed : (summaryOf t).looseB = false) :
    subst σ t = t := by
  apply subst_eq_self_of_agree_below σ t
  intro _ hTrue _
  rw [hClosed] at hTrue
  cases hTrue

/-- **Fast-Filter Theorem 2 (`open_cutoff_substAt_bypass`):**
Even on an *open* term `t`, single-binder instantiation `substAt cutoff arg t` is a no-op whenever
`cutoff > (summaryOf t).maxLooseBVar`, licensing an $O(1)$ open-term bypass without variable shifts! -/
theorem open_cutoff_substAt_bypass (cutoff : Nat) (arg t : ABT)
    (hGt : cutoff > (summaryOf t).maxLooseBVar) :
    substAt cutoff arg t = t := by
  unfold substAt
  apply subst_eq_self_of_agree_below (substAtEnv cutoff arg) t
  intro i _ hi
  have hilt : i < cutoff := Nat.lt_of_le_of_lt hi hGt
  simp [substAtEnv, hilt]

/-- The filter is constant time given a summary. Raw trees still require a
summary traversal. On a hit, the original tree is reused without rebuilding it. -/
@[expose] def substAtFast (cutoff : Nat) (arg t : ABT) : ABT :=
  let s := summaryOf t
  if !s.looseB || decide (cutoff > s.maxLooseBVar) then
    t
  else
    substAt cutoff arg t

theorem substAtFast_eq_substAt (cutoff : Nat) (arg t : ABT) :
    substAtFast cutoff arg t = substAt cutoff arg t := by
  unfold substAtFast
  by_cases hClosed : (summaryOf t).looseB = false
  · simp [hClosed, closed_subst_bypass (substAtEnv cutoff arg) t hClosed, substAt]
  · have hLoose : (summaryOf t).looseB = true := by
      cases h : (summaryOf t).looseB
      · exact absurd h hClosed
      · rfl
    by_cases hCut : cutoff > (summaryOf t).maxLooseBVar
    · simp [hLoose, hCut, open_cutoff_substAt_bypass cutoff arg t hCut]
    · simp [hLoose, hCut]

/-- Distinct ground 64-bit literals produce distinct 36-bit fast-filter hashes (`payloadMix`). -/
theorem primLit_distinct_hash36 :
    (summaryOf (.node (.Prim64 (.lit 1)) .nil)).hash36 ≠
    (summaryOf (.node (.Prim64 (.lit 2)) .nil)).hash36 := by
  decide

/-- **Upper-Bit Avalanche Witness (`splitMix64_upper_bit_avalanche`):**
Distinct high-bit `Prim64` literals above `2^36` (`1 <<< 40` vs `2 <<< 40` vs `1 <<< 56`)
avalanche cleanly into distinct 36-bit `hash36` digests both at leaf nodes and under compound
`Prim64 (.bin .add)` child folds (eliminating the mod-`2^36` FNV prime collapse). -/
theorem splitMix64_upper_bit_avalanche :
    let tA : ABT := .node (.Prim64 (.lit ((1 : UInt64) <<< 40))) .nil
    let tB : ABT := .node (.Prim64 (.lit ((2 : UInt64) <<< 40))) .nil
    let tC : ABT := .node (.Prim64 (.lit ((1 : UInt64) <<< 56))) .nil
    let pA : ABT := .node (.Prim64 (.bin .add)) (.cons 0 tA (.cons 0 tC .nil))
    let pB : ABT := .node (.Prim64 (.bin .add)) (.cons 0 tB (.cons 0 tC .nil))
    (summaryOf tA).hash36 ≠ (summaryOf tB).hash36 ∧
    (summaryOf tA).hash36 ≠ (summaryOf tC).hash36 ∧
    (summaryOf pA).hash36 ≠ (summaryOf pB).hash36 := by
  decide

/-- Distinct global symbol IDs produce distinct 36-bit fast-filter hashes (`payloadMix`). -/
theorem constSym_distinct_hash36 :
    (summaryOf (.node (.Const { id := 1, isSealed := false, mode := .L }) .nil)).hash36 ≠
    (summaryOf (.node (.Const { id := 2, isSealed := false, mode := .L }) .nil)).hash36 := by
  decide

end Aurora.Core.ABT
end
