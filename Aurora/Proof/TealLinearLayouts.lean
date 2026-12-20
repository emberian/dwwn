module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.JaggedLayout

/-!
# `Aurora.Proof.TealLinearLayouts` — Labeled Rectangular $\mathbb{F}_2$ Linear Layouts & Teal Instruction-Centric Lifting

Implements labeled distributed linear layout operations (`2505.23819`, §§4.1–4.3, 5.1–5.4,
Appendix 9.2, single-phase synthesis) and instruction-centric lifting / chain loop-fusion / placement-compressed token
synchronization automata (`2611.41077`, §§2.4.2, 3.1–3.2, 4.1–4.2) with **zero Mathlib**,
**zero `Classical.choice` in `Type` definitions**, and **zero compiler-trusted tactics**:

1. **Labeled Rectangular `F2DistributedLayout` (`2505.23819` Defs. 4.1, 4.5, 4.10):**
   - `F2DistributedLayout (r t w b d : Nat)` storing labeled `Reg × Thr × Wrp × Blk → Logical`
     column blocks over $\mathbb{F}_2$ (`regCols`, `thrCols`, `wrpCols`, `blkCols`).
   - Zero-column thread broadcast detection (`hasThreadBroadcast`,
     `hasThreadBroadcast_implies_dup_threads`) and surjectivity gate (`isSurjectiveLayout`),
     separating surjective broadcast layouts (`rank = d`, `det = 0` on square thread slices).
   - Contiguity / coalesced vectorization width $2^u$ (`contiguityBits`, `contiguityWidth`,
     `contiguityBits_spec`) and exact bank-conflict wavefront multiplicity $2^{\mathrm{rank}(W)-\mathrm{rank}(U)}$
     (`phaseBankConflictWavefronts`, `wavefronts_eq_one_iff_conflictFree`,
     `wavefronts_gt_one_of_conflict` — `2505.23819` Lemma 9.4).
   - Sliced projection, exact intrinsic left division and segment-to-bank XOR synthesis.
   - Constructive RREF $\mathbb{F}_2$ linear system solver `f2SolveRect` solving $B X = A$ with
     free slack variables set to `0` (`f2SolveRect_sound`), plus the intra-warp shuffle lowering
     criterion `canLowerViaWarpShuffle` (`canLowerViaWarpShuffle_sound`, `2505.23819` §5.4).

2. **`Teal` Instruction-Centric Lifting, Chain Prefix Fusion, & Token Automata (`2611.41077`):**
   - Teal’s six schemas (`move | unary | linear | reduce | scan | contract`) plus Aurora’s `foldTap`,
     fixed-tile instruction specification `TileSpec` with `partitionExtent > 0`, symbolic lifting
     bounds checker `checkTealLiftInBounds` (`checkTealLiftInBounds_sound`, Eq. 1 & Fig. 7), and
     distributed `(owner, slot)` materialization `tealMaterialize` (`tealMaterialize_injective_sound`,
     Figs. 5 & 8).
   - Chain prefix loop-fusion legality (`checkChainFusionLegal`, `checkChainFusionLegal_sound`,
     `checkChainFusionLegal_mono_prefix`, §3.2 Eq. 3 & Fig. 9 sharpness separating K-panel vs
     32-row fusion).
   - Placement-compressed token synchronization automaton (`TokenSyncOp`: `commit n`, `waitRemain r`,
     `waitAll`; `TokenState`, `stepTokenState`, `runTokenOps`) proving **`tokenAutomaton_read_safe`**
     and **`tokenAutomaton_waitAll_drains_all`** (completion bounds for in-order FIFO flight counters).
-/

public section

namespace Aurora.Proof.TealLayout

open Aurora.Prelude
open Aurora.Proof.MBP
open Aurora.Proof.JaggedLayout

universe u

/-! ## 1. Labeled Rectangular $\mathbb{F}_2$ Distributed Layouts (`2505.23819` §§4.1–4.3, 5.1–5.4) -/

/-- Horizontal concatenation $[A \mid B] \in \mathbb{F}_2^{d \times (c_1 + c_2)}$. -/
@[expose] def f2RectHStack {d c₁ c₂ : Nat} (A : F2Rect d c₁) (B : F2Rect d c₂) :
    F2Rect d (c₁ + c₂) :=
  fun i j =>
    if h : j.val < c₁ then
      A i ⟨j.val, h⟩
    else
      B i ⟨j.val - c₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩

/-- Concatenate two bitvectors `u : Fin c₁ → Bool` and `v : Fin c₂ → Bool` into `Fin (c₁ + c₂) → Bool`. -/
@[expose] def f2VecConcat {c₁ c₂ : Nat} (u : Fin c₁ → Bool) (v : Fin c₂ → Bool) :
    Fin (c₁ + c₂) → Bool :=
  fun j =>
    if h : j.val < c₁ then
      u ⟨j.val, h⟩
    else
      v ⟨j.val - c₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩

/-- Labeled rectangular $\mathbb{F}_2$ distributed layout (`2505.23819` Defs. 4.1 & 4.10):
maps `Reg × Thr × Wrp × Blk` ($\mathbb{F}_2^r \times \mathbb{F}_2^t \times \mathbb{F}_2^w \times \mathbb{F}_2^b$)
to logical tensor coordinates $\mathbb{F}_2^d$. -/
structure F2DistributedLayout (r t w b d : Nat) where
  regCols : F2Rect d r
  thrCols : F2Rect d t
  wrpCols : F2Rect d w
  blkCols : F2Rect d b

namespace F2DistributedLayout

/-- Concatenate all four labeled hardware column blocks into $L \in \mathbb{F}_2^{d \times (((r+t)+w)+b)}$. -/
@[expose] def toMat {r t w b d : Nat} (L : F2DistributedLayout r t w b d) :
    F2Rect d (((r + t) + w) + b) :=
  f2RectHStack (f2RectHStack (f2RectHStack L.regCols L.thrCols) L.wrpCols) L.blkCols

/-- Pack four labeled hardware coordinate bitvectors `(vReg, vThr, vWrp, vBlk)`. -/
@[expose] def packCoords {r t w b : Nat}
    (vReg : Fin r → Bool) (vThr : Fin t → Bool)
    (vWrp : Fin w → Bool) (vBlk : Fin b → Bool) :
    Fin (((r + t) + w) + b) → Bool :=
  f2VecConcat (f2VecConcat (f2VecConcat vReg vThr) vWrp) vBlk

/-- Evaluate a labeled distributed layout by XORing the register, thread, warp, and block images. -/
@[expose] def apply {r t w b d : Nat} (L : F2DistributedLayout r t w b d)
    (vReg : Fin r → Bool) (vThr : Fin t → Bool)
    (vWrp : Fin w → Bool) (vBlk : Fin b → Bool) : Fin d → Bool :=
  fun i =>
    xor (xor (xor (f2MatVec L.regCols vReg i) (f2MatVec L.thrCols vThr i))
             (f2MatVec L.wrpCols vWrp i))
        (f2MatVec L.blkCols vBlk i)

end F2DistributedLayout

private theorem finSum_gf2_add_split :
    (c₁ : Nat) → {c₂ : Nat} → (f : Fin (c₁ + c₂) → Bool) →
      finSum gf2RingModel f =
        xor (finSum gf2RingModel (fun j : Fin c₁ => f ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right c₁ c₂)⟩))
            (finSum gf2RingModel (fun j : Fin c₂ => f ⟨c₁ + j.val, Nat.add_lt_add_left j.isLt c₁⟩)) := by
  intro c₁
  induction c₁ with
  | zero =>
    intro c₂ f
    have hZ : finSum gf2RingModel (fun j : Fin 0 =>
        f ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right 0 c₂)⟩) = false := rfl
    rw [hZ, Bool.false_xor]
    have hGen : ∀ (n : Nat) (hn : n = c₂) (g : Fin n → Bool),
        finSum gf2RingModel g =
          finSum gf2RingModel (fun j : Fin c₂ => g ⟨j.val, hn ▸ j.isLt⟩) := by
      intro n hn g; subst hn; rfl
    rw [hGen (0 + c₂) (Nat.zero_add c₂) f]
    refine congrArg (finSum gf2RingModel) ?_
    funext j
    exact congrArg f (Fin.ext (Nat.zero_add j.val).symm)
  | succ c₁' ih =>
    intro c₂ f
    have hSucc : (c₁' + 1) + c₂ = (c₁' + c₂) + 1 := Nat.succ_add c₁' c₂
    have hPeel : ∀ (n : Nat) (hn : n = (c₁' + c₂) + 1) (g : Fin n → Bool),
        finSum gf2RingModel g =
          xor (g ⟨0, by omega⟩)
              (finSum gf2RingModel (fun t : Fin (c₁' + c₂) => g ⟨t.val + 1, by omega⟩)) := by
      intro n hn g; subst hn; rfl
    rw [hPeel ((c₁' + 1) + c₂) hSucc f, ih (fun t => f ⟨t.val + 1, by omega⟩)]
    change xor (f ⟨0, _⟩)
        (xor (finSum gf2RingModel (fun j : Fin c₁' => f ⟨j.val + 1, by omega⟩))
             (finSum gf2RingModel (fun j : Fin c₂ => f ⟨(c₁' + j.val) + 1, by omega⟩))) =
      xor (xor (f ⟨0, _⟩)
               (finSum gf2RingModel (fun j : Fin c₁' => f ⟨j.val + 1, by omega⟩)))
          (finSum gf2RingModel (fun j : Fin c₂ => f ⟨(c₁' + 1) + j.val, by omega⟩))
    rw [Bool.xor_assoc]
    congr 1
    congr 1
    refine congrArg (finSum gf2RingModel) ?_
    funext j
    exact congrArg f (Fin.ext (by dsimp only; omega))

private theorem f2MatVec_hstack {d c₁ c₂ : Nat}
    (A : F2Rect d c₁) (B : F2Rect d c₂)
    (u : Fin c₁ → Bool) (v : Fin c₂ → Bool) (i : Fin d) :
    f2MatVec (f2RectHStack A B) (f2VecConcat u v) i =
      xor (f2MatVec A u i) (f2MatVec B v i) := by
  unfold f2MatVec
  rw [finSum_gf2_add_split c₁]
  congr 1
  · refine congrArg (finSum gf2RingModel) ?_
    funext j
    unfold f2RectHStack f2VecConcat
    simp only [j.isLt, ↓reduceDIte]
  · refine congrArg (finSum gf2RingModel) ?_
    funext j
    unfold f2RectHStack f2VecConcat
    have hNot : ¬ (c₁ + j.val < c₁) := Nat.not_lt.mpr (Nat.le_add_right c₁ j.val)
    simp only [hNot, ↓reduceDIte]
    have hSub : (c₁ + j.val) - c₁ = j.val := by rw [Nat.add_comm]; exact Nat.add_sub_cancel j.val c₁
    have hEq : (⟨(c₁ + j.val) - c₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hNot)
        (Nat.add_lt_add_left j.isLt c₁)⟩ : Fin c₂) = j := Fin.ext hSub
    rw [hEq]

/-- Labeled XOR evaluation agrees identically with matrix-vector product on the concatenated matrix `toMat`. -/
theorem F2DistributedLayout.apply_eq_toMat {r t w b d : Nat}
    (L : F2DistributedLayout r t w b d)
    (vReg : Fin r → Bool) (vThr : Fin t → Bool)
    (vWrp : Fin w → Bool) (vBlk : Fin b → Bool) :
    L.apply vReg vThr vWrp vBlk =
      f2MatVec L.toMat (F2DistributedLayout.packCoords vReg vThr vWrp vBlk) := by
  funext i
  unfold F2DistributedLayout.apply F2DistributedLayout.toMat F2DistributedLayout.packCoords
  rw [f2MatVec_hstack, f2MatVec_hstack, f2MatVec_hstack]

/-! ### 1.1 Zero-Column Broadcast Detection & Surjectivity (`2505.23819` §§4.1, 4.3, 5.1) -/

/-- Decidable check that column `col` of `M : F2Rect d c` is identically zero. -/
@[expose] def isZeroCol {d c : Nat} (M : F2Rect d c) (col : Fin c) : Bool :=
  (finRange d).all fun row => !(M row col)

/-- Decidable check that `M : F2Rect d c` contains at least one zero column (broadcast dimension). -/
@[expose] def hasZeroCol {d c : Nat} (M : F2Rect d c) : Bool :=
  (finRange c).any (isZeroCol M)

/-- Detect whether a distributed layout broadcasts elements across distinct threads
(`∃` zero column in `L.thrCols`, `2505.23819` §5.1). -/
@[expose] def hasThreadBroadcast {r t w b d : Nat} (L : F2DistributedLayout r t w b d) : Bool :=
  hasZeroCol L.thrCols

/-- Decidable surjectivity check on a labeled distributed layout: `rank_F2(L.toMat) == d`
(`2505.23819` §4.2 Def. 4.5 & §4.3). -/
@[expose] def isSurjectiveLayout {r t w b d : Nat} (L : F2DistributedLayout r t w b d) : Bool :=
  f2MatRank d (((r + t) + w) + b) (f2RectToList L.toMat) == d

private theorem list_all_true_iff {α : Type} (p : α → Bool) :
    (l : List α) → (l.all p = true ↔ ∀ a ∈ l, p a = true)
  | [] => ⟨(fun _ _ h => by cases h), (fun _ => rfl)⟩
  | x :: xs => by
    simp only [List.all, Bool.and_eq_true, list_all_true_iff p xs]
    constructor
    · rintro ⟨hx, hxs⟩ a ha
      rcases List.mem_cons.mp ha with rfl | hTl
      · exact hx
      · exact hxs a hTl
    · intro hAll
      exact ⟨hAll x (.head _), fun a ha => hAll a (.tail _ ha)⟩

private theorem list_any_true_iff {α : Type} (p : α → Bool) :
    (l : List α) → (l.any p = true ↔ ∃ a ∈ l, p a = true)
  | [] => ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by cases h)⟩
  | x :: xs => by
    simp only [List.any, Bool.or_eq_true, list_any_true_iff p xs]
    constructor
    · rintro (hx | ⟨a, ha, hpa⟩)
      · exact ⟨x, .head _, hx⟩
      · exact ⟨a, .tail _ ha, hpa⟩
    · rintro ⟨a, ha, hpa⟩
      rcases List.mem_cons.mp ha with rfl | hTl
      · exact .inl hpa
      · exact .inr ⟨a, hTl, hpa⟩

/-- **Zero-Column Thread Broadcast Theorem (`hasThreadBroadcast_implies_dup_threads`):**
Whenever `hasThreadBroadcast L = true`, there exist two distinct threads `t₁ ≠ t₂` that map to
the **exact same logical tensor coordinates** for every `(vReg, vWrp, vBlk)`. -/
theorem hasThreadBroadcast_implies_dup_threads {r t w b d : Nat}
    (L : F2DistributedLayout r t w b d) (hBc : hasThreadBroadcast L = true) :
    ∃ t₁ t₂ : Fin t → Bool, t₁ ≠ t₂ ∧
      ∀ (vReg : Fin r → Bool) (vWrp : Fin w → Bool) (vBlk : Fin b → Bool),
        L.apply vReg t₁ vWrp vBlk = L.apply vReg t₂ vWrp vBlk := by
  unfold hasThreadBroadcast hasZeroCol at hBc
  obtain ⟨c, _, hcZero⟩ := (list_any_true_iff (isZeroCol L.thrCols) (finRange t)).mp hBc
  have hColZero : ∀ i : Fin d, L.thrCols i c = false := by
    intro i
    have hNot := (list_all_true_iff (fun row => !(L.thrCols row c)) (finRange d)).mp hcZero i (mem_finRange i)
    cases h : L.thrCols i c <;> simp_all
  let t₁ : Fin t → Bool := fun _ => false
  let t₂ : Fin t → Bool := fun j => decide (j = c)
  have hNe : t₁ ≠ t₂ := by
    intro hEq
    have hc := congrFun hEq c
    simp [t₁, t₂] at hc
  have hImg2 : f2MatVec L.thrCols t₂ = fun _ => false := by
    funext i
    unfold f2MatVec
    have hAllF : (fun j : Fin t => L.thrCols i j && t₂ j) = fun _ => false := by
      funext j
      by_cases hjc : j = c
      · subst hjc; simp [t₂, hColZero i]
      · simp [t₂, hjc]
    rw [hAllF]
    have hZeroSum : ∀ {n : Nat}, finSum gf2RingModel (fun _ : Fin n => false) = false := by
      intro n
      induction n with
      | zero => rfl
      | succ _ ih => unfold finSum headFin tailFin; rw [ih]; rfl
    exact hZeroSum
  refine ⟨t₁, t₂, hNe, ?_⟩
  intro vReg vWrp vBlk
  unfold F2DistributedLayout.apply
  have hImg1 : f2MatVec L.thrCols t₁ = fun _ => false := f2MatVec_zero L.thrCols
  rw [hImg1, hImg2]

/-! ### 1.2 Contiguity / Vectorization Width $2^u$ (§5.1) & Exact Wavefront Multiplicity (Lemma 9.4) -/

/-- Check that column `j` of `M : F2Rect d r` equals the standard unit basis vector $e_j$. -/
@[expose] def isUnitCol {d r : Nat} (M : F2Rect d r) (j : Fin r) : Bool :=
  (finRange d).all fun i => M i j == decide (i.val = j.val)

/-- Compute the largest contiguous prefix `u ≤ min r d` of unit basis columns $e_0, \dots, e_{u-1}$
in `L.regCols` (`2505.23819` §5.1 — certifies $2^u$-element coalesced vectorization width). -/
@[expose] def contiguityBits {r t w b d : Nat} (L : F2DistributedLayout r t w b d) : Nat :=
  let rec go (rem cur : Nat) : Nat :=
    match rem with
    | 0 => cur
    | rem' + 1 =>
      if h : cur < r ∧ cur < d then
        if isUnitCol L.regCols ⟨cur, h.1⟩ then
          go rem' (cur + 1)
        else
          cur
      else
        cur
  go r 0

/-- Coalesced vectorization width $2^u$ elements per thread (`2505.23819` §5.1). -/
@[expose] def contiguityWidth {r t w b d : Nat} (L : F2DistributedLayout r t w b d) : Nat :=
  2 ^ contiguityBits L

private theorem contiguityBits_go_spec {r t w b d : Nat} (L : F2DistributedLayout r t w b d) :
    (rem cur : Nat) →
    cur ≤ r → cur ≤ d →
    (∀ (j : Fin r), j.val < cur → ∀ i : Fin d, L.regCols i j = decide (i.val = j.val)) →
      let u := contiguityBits.go L rem cur
      u ≤ r ∧ u ≤ d ∧
      ∀ (j : Fin r), j.val < u → ∀ i : Fin d, L.regCols i j = decide (i.val = j.val)
  | 0, cur, hCr, hCd, hPrev => ⟨hCr, hCd, hPrev⟩
  | rem' + 1, cur, hCr, hCd, hPrev => by
    dsimp only
    unfold contiguityBits.go
    by_cases h : cur < r ∧ cur < d
    · rw [dite_eq_left h]
      cases hUnit : isUnitCol L.regCols ⟨cur, h.1⟩ with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hCr, hCd, hPrev⟩
      | true =>
        simp only [↓reduceIte]
        apply contiguityBits_go_spec L rem' (cur + 1) (Nat.succ_le_of_lt h.1) (Nat.succ_le_of_lt h.2)
        intro j hj i
        if hjEq : j.val = cur then
          have hjFin : j = ⟨cur, h.1⟩ := Fin.ext hjEq
          subst hjFin
          have hAll := (list_all_true_iff _ (finRange d)).mp hUnit i (mem_finRange i)
          exact beq_iff_eq.mp hAll
        else
          exact hPrev j (by omega) i
    · rw [dite_eq_right h]
      exact ⟨hCr, hCd, hPrev⟩

/-- **Contiguity Vectorization Soundness (`contiguityBits_spec`):**
Every register bit `j < contiguityBits L` maps to the standard basis vector $e_j$ in $\mathbb{F}_2^d$,
certifying $2^{\text{contiguityBits } L}$ contiguous logical elements per thread. -/
theorem contiguityBits_spec {r t w b d : Nat} (L : F2DistributedLayout r t w b d) :
    contiguityBits L ≤ r ∧
    contiguityBits L ≤ d ∧
    ∀ (j : Fin r), j.val < contiguityBits L →
      ∀ i : Fin d, L.regCols i j = decide (i.val = j.val) :=
  contiguityBits_go_spec L r 0 (Nat.zero_le r) (Nat.zero_le d)
    (fun _ h => absurd h (Nat.not_lt_zero _))

/-- **Exact Bank-Conflict Wavefront Multiplicity (`2505.23819` Appendix 9.2, single-phase synthesis):**
Number of serialized SRAM wavefronts $2^{\mathrm{rank}_{\mathbb{F}_2}(W) - \mathrm{rank}_{\mathbb{F}_2}(U)}$
for bank map $U \in \mathbb{F}_2^{b \times m}$ and stacked bank+segment map $W \in \mathbb{F}_2^{(b+s)\times m}$. -/
@[expose] def phaseBankConflictWavefronts {b s m : Nat}
    (U : F2Rect b m) (W : F2Rect (b + s) m) : Nat :=
  2 ^ (f2MatRank (b + s) m (f2RectToList W) - f2MatRank b m (f2RectToList U))

private theorem two_pow_eq_one_iff (n : Nat) : 2 ^ n = 1 ↔ n = 0 := by
  cases n with
  | zero => simp
  | succ k =>
    have hPos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
    have hGe2 : 2 ≤ 2 ^ (k + 1) := by
      rw [Nat.pow_succ]
      omega
    constructor
    · intro h; omega
    · intro h; cases h

/-- **Exact Wavefront Multiplicity Equivalence (`wavefronts_eq_one_iff_conflictFree`, `2505.23819` Lemma 9.4):**
The phase bank-conflict wavefront count equals `1` iff `checkPhaseVectorizedBankConflict = true`! -/
theorem wavefronts_eq_one_iff_conflictFree {b s k m : Nat}
    (bankProj : F2Rect b k) (segProj : F2Rect s k)
    (swizInv : F2Rect k k) (vecPhase : F2Rect k m) :
    let phys := f2MatMul swizInv vecPhase
    let U := f2MatMul bankProj phys
    let W := f2MatMul (f2RectVStack bankProj segProj) phys
    phaseBankConflictWavefronts U W = 1 ↔
      checkPhaseVectorizedBankConflict bankProj segProj swizInv vecPhase = true := by
  dsimp only
  unfold phaseBankConflictWavefronts checkPhaseVectorizedBankConflict
  dsimp only
  rw [two_pow_eq_one_iff, beq_iff_eq]
  have hLe : f2MatRank b m (f2RectToList (f2MatMul bankProj (f2MatMul swizInv vecPhase))) ≤
      f2MatRank (b + s) m (f2RectToList (f2MatMul (f2RectVStack bankProj segProj) (f2MatMul swizInv vecPhase))) := by
    rw [f2MatMul_vstack_left]
    exact f2MatRank_le_vstack _ _
  omega

/-- A checked word layout uses one bank-service wavefront in the given phase.
The unguarded rank equation alone also admits collapsed word addresses. -/
theorem safeSwizzle_one_wavefront {b s k m : Nat}
    (B : F2Rect b k) (S : F2Rect s k) (M : F2Rect k k) (A : F2Rect k m)
    (h : checkSafeSwizzledBankConflict B S M A = true) :
    let phys := f2MatMul M A
    phaseBankConflictWavefronts (f2MatMul B phys) (f2MatMul (f2RectVStack B S) phys) = 1 :=
  (wavefronts_eq_one_iff_conflictFree B S M A).mpr
    ((checkSafeSwizzledBankConflict_iff B S M A).mp h).2.2

/-- Whenever `checkPhaseVectorizedBankConflict` rejects, `phaseBankConflictWavefronts` equals
$2^k > 1$ for $k = \mathrm{rank}(W) - \mathrm{rank}(U) > 0$ (exact $2^k$-way bank serialization!). -/
theorem wavefronts_gt_one_of_conflict {b s k m : Nat}
    (bankProj : F2Rect b k) (segProj : F2Rect s k)
    (swizInv : F2Rect k k) (vecPhase : F2Rect k m)
    (hFail : checkPhaseVectorizedBankConflict bankProj segProj swizInv vecPhase = false) :
    let phys := f2MatMul swizInv vecPhase
    let U := f2MatMul bankProj phys
    let W := f2MatMul (f2RectVStack bankProj segProj) phys
    let diff := f2MatRank (b + s) m (f2RectToList W) - f2MatRank b m (f2RectToList U)
    0 < diff ∧ phaseBankConflictWavefronts U W = 2 ^ diff ∧ 1 < phaseBankConflictWavefronts U W := by
  dsimp only
  have hLe : f2MatRank b m (f2RectToList (f2MatMul bankProj (f2MatMul swizInv vecPhase))) ≤
      f2MatRank (b + s) m (f2RectToList (f2MatMul (f2RectVStack bankProj segProj) (f2MatMul swizInv vecPhase))) := by
    rw [f2MatMul_vstack_left]
    exact f2MatRank_le_vstack _ _
  have hNe : f2MatRank b m (f2RectToList (f2MatMul bankProj (f2MatMul swizInv vecPhase))) ≠
      f2MatRank (b + s) m (f2RectToList (f2MatMul (f2RectVStack bankProj segProj) (f2MatMul swizInv vecPhase))) := by
    intro hEq
    have hT : checkPhaseVectorizedBankConflict bankProj segProj swizInv vecPhase = true := by
      unfold checkPhaseVectorizedBankConflict
      dsimp only
      exact beq_iff_eq.mpr hEq
    rw [hT] at hFail
    cases hFail
  have hDiffPos : 0 < f2MatRank (b + s) m (f2RectToList (f2MatMul (f2RectVStack bankProj segProj) (f2MatMul swizInv vecPhase))) -
      f2MatRank b m (f2RectToList (f2MatMul bankProj (f2MatMul swizInv vecPhase))) := by omega
  refine ⟨hDiffPos, rfl, ?_⟩
  unfold phaseBankConflictWavefronts
  cases hD : (f2MatRank (b + s) m (f2RectToList (f2MatMul (f2RectVStack bankProj segProj) (f2MatMul swizInv vecPhase))) -
      f2MatRank b m (f2RectToList (f2MatMul bankProj (f2MatMul swizInv vecPhase)))) with
  | zero => rw [hD] at hDiffPos; cases hDiffPos
  | succ d' =>
    have hPos : 1 ≤ 2 ^ d' := Nat.pow_pos (by decide : 0 < 2)
    rw [Nat.pow_succ]
    omega

/-! ### 1.3 Generalized Rectangular Solver `f2SolveRect` ($B X = A$) & Intra-Warp Shuffle Criterion (`2505.23819` §4.2 & §5.4) -/

/-- Decidable matrix equality check on `F2Rect r c` (`0 Classical.choice`). -/
@[expose] def f2RectEqB {r c : Nat} (A B : F2Rect r c) : Bool :=
  (finRange r).all fun i => (finRange c).all fun j => A i j == B i j

private theorem f2RectEqB_eq_true_iff {r c : Nat} (A B : F2Rect r c) :
    f2RectEqB A B = true ↔ A = B := by
  unfold f2RectEqB
  rw [list_all_true_iff]
  constructor
  · intro hAll
    funext i j
    have hRow := (list_all_true_iff _ (finRange c)).mp (hAll i (mem_finRange i)) j (mem_finRange j)
    exact beq_iff_eq.mp hRow
  · intro hEq i _
    rw [hEq]
    apply (list_all_true_iff _ (finRange c)).mpr
    intro j _
    cases B i j <;> rfl

/-- Reduce an augmented row `(bRow, aRow)` against an RREF basis `List (Nat × List Bool × List Bool)`. -/
@[expose] def f2RrefReduceAug (basis : List (Nat × List Bool × List Bool))
    (bRow aRow : List Bool) : List Bool × List Bool :=
  basis.foldl (fun (curB, curA) (p, bp, ap) =>
    if listGetBool curB p then (xorBoolList curB bp, xorBoolList curA ap) else (curB, curA))
    (bRow, aRow)

/-- Insert one augmented row `(bRow, aRow)` into an RREF basis, performing upward elimination
so every existing pivot row becomes `false` in the new pivot column `q`. -/
@[expose] def f2RrefInsertAug (m n : Nat) (basis : List (Nat × List Bool × List Bool))
    (bRow aRow : List Bool) : List (Nat × List Bool × List Bool) :=
  let (redB, redA) := f2RrefReduceAug basis (normBoolRow m bRow) (normBoolRow n aRow)
  match firstTrueIdx redB with
  | none => basis
  | some q =>
    let basisElim := basis.map fun (p, bp, ap) =>
      if listGetBool bp q then (p, xorBoolList bp redB, xorBoolList ap redA) else (p, bp, ap)
    (q, redB, redA) :: basisElim

/-- Look up the RHS row associated with pivot column `col` in an RREF basis. -/
@[expose] def f2RrefLookupPivot (col : Nat) :
    List (Nat × List Bool × List Bool) → Option (List Bool)
  | [] => none
  | (p, _, ap) :: rest => if p == col then some ap else f2RrefLookupPivot col rest

/-- Keep the echelon basis outside the matrix accessor. -/
@[expose] def f2SolveRows {d m n : Nat} (B : F2Rect d m) (A : F2Rect d n) :
    List (Nat × List Bool × List Bool) :=
  let augRows := (finRange d).map fun i =>
    ((finRange m).map fun j => B i j, (finRange n).map fun k => A i k)
  augRows.foldl (fun bas (br, ar) => f2RrefInsertAug m n bas br ar) []

@[expose] def f2Solution {m n : Nat} (rref : List (Nat × List Bool × List Bool)) : F2Rect m n :=
  fun i j =>
    match f2RrefLookupPivot i.val rref with
    | some aRow => listGetBool aRow j.val
    | none => false

/-- Build the candidate slack-zero RREF solution `X : F2Rect m n` to $B X = A$:
every pivot variable takes its reduced RHS entry; every free/slack variable is set to `false`
(`2505.23819` §5.4 minimum-Hamming-weight broadcast rule). -/
@[expose] def f2SolveRectRaw {d m n : Nat} (B : F2Rect d m) (A : F2Rect d n) : F2Rect m n :=
  f2Solution (f2SolveRows B A)

/-- **Constructive Rectangular $\mathbb{F}_2$ Linear System Solver (`f2SolveRect`, `2505.23819` Def. 4.5 & §5.4):**
Computes the canonical slack-zero RREF solution `X : F2Rect m n` to $B X = A$ (setting free slack
variables to `0`) and certifies exact satisfaction `B * X = A` before returning `some X`. -/
@[expose] def f2SolveRect {d m n : Nat} (B : F2Rect d m) (A : F2Rect d n) :
    Option (F2Rect m n) :=
  let X := f2SolveRectRaw B A
  if f2RectEqB (f2MatMul B X) A then some X else none

/-- **Soundness of `f2SolveRect` (`f2SolveRect_sound`):**
Whenever `f2SolveRect B A = some X`, `X` satisfies the exact matrix equation $B X = A$ over $\mathbb{F}_2$. -/
theorem f2SolveRect_sound {d m n : Nat} (B : F2Rect d m) (A : F2Rect d n) (X : F2Rect m n)
    (hSolve : f2SolveRect B A = some X) :
    f2MatMul B X = A := by
  unfold f2SolveRect at hSolve
  dsimp only at hSolve
  cases hEq : f2RectEqB (f2MatMul B (f2SolveRectRaw B A)) A with
  | false => rw [hEq] at hSolve; simp at hSolve
  | true =>
    rw [hEq] at hSolve
    simp only [↓reduceIte, Option.some.injEq] at hSolve
    subst hSolve
    exact (f2RectEqB_eq_true_iff _ _).mp hEq

/-- Check that a conversion matrix `X` over `(((r + t) + w) + b)` preserves both the `Wrp` and
`Blk` coordinate blocks identically (`X_wrp_to_other = 0`, `X_other_to_wrp = 0`, `X_wrp = I_w`, `X_blk = I_b`),
so data exchange stays strictly within `(Reg × Thr)` inside each warp (`2505.23819` §5.4). -/
@[expose] def preservesWarpAndBlock {r t w b : Nat}
    (X : F2Rect (((r + t) + w) + b) (((r + t) + w) + b)) : Bool :=
  (finRange (((r + t) + w) + b)).all fun i =>
    (finRange (((r + t) + w) + b)).all fun j =>
      if r + t ≤ i.val ∨ r + t ≤ j.val then
        X i j == decide (i.val = j.val)
      else
        true

/-- **Intra-Warp Shuffle Lowering Criterion (`canLowerViaWarpShuffle`, `2505.23819` §5.4):**
Returns `true` iff `B * X = A` is solvable via `f2SolveRect` with `X` preserving both `Wrp` and
`Blk` blocks identically (zero shared-memory round-trip!). -/
@[expose] def canLowerViaWarpShuffle {r t w b d : Nat}
    (A B : F2DistributedLayout r t w b d) : Bool :=
  match f2SolveRect B.toMat A.toMat with
  | none => false
  | some X => preservesWarpAndBlock X

/-- **Soundness of Intra-Warp Shuffle Lowering (`canLowerViaWarpShuffle_sound`):**
Whenever `canLowerViaWarpShuffle A B = true`, there exists a conversion matrix `X` satisfying
`B.toMat * X = A.toMat` whose action on every labeled input `(vReg, vThr, vWrp, vBlk)` leaves
every `Wrp` and `Blk` coordinate strictly invariant! -/
theorem canLowerViaWarpShuffle_sound {r t w b d : Nat}
    (A B : F2DistributedLayout r t w b d)
    (hShuf : canLowerViaWarpShuffle A B = true) :
    ∃ X : F2Rect (((r + t) + w) + b) (((r + t) + w) + b),
      f2MatMul B.toMat X = A.toMat ∧
      ∀ (v : Fin (((r + t) + w) + b) → Bool) (i : Fin (((r + t) + w) + b)),
        r + t ≤ i.val → f2MatVec X v i = v i := by
  unfold canLowerViaWarpShuffle at hShuf
  cases hSol : f2SolveRect B.toMat A.toMat with
  | none => rw [hSol] at hShuf; cases hShuf
  | some X =>
    rw [hSol] at hShuf
    refine ⟨X, f2SolveRect_sound B.toMat A.toMat X hSol, ?_⟩
    intro v i hiGe
    have hRow : ∀ j : Fin (((r + t) + w) + b), X i j = decide (i.val = j.val) := by
      intro j
      unfold preservesWarpAndBlock at hShuf
      have hI := (list_all_true_iff _ _).mp hShuf i (mem_finRange i)
      have hJ := (list_all_true_iff _ _).mp hI j (mem_finRange j)
      have hOr : r + t ≤ i.val ∨ r + t ≤ j.val := Or.inl hiGe
      simp only [hOr, ↓reduceIte] at hJ
      exact beq_iff_eq.mp hJ
    unfold f2MatVec
    have hFn : (fun j : Fin (((r + t) + w) + b) => X i j && v j) =
        (fun j : Fin (((r + t) + w) + b) => decide (i = j) && v j) := by
      funext j
      rw [hRow j]
      by_cases hij : i = j
      · subst hij; simp
      · have hNeVal : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
        simp [hij, hNeVal]
    rw [hFn]
    exact congrFun (f2MatVec_id v) i

/-! ### 1.4 Reduction and intrinsic lowering (Linear Layouts, Prop. 4.8 and Thm. 5.1) -/

/-- A reduction keeps the indicated logical rows in order, including any reordering
needed for the result. Hardware coordinates stay in their original label blocks. -/
@[expose] def F2DistributedLayout.sliced {r t w b d e : Nat}
    (L : F2DistributedLayout r t w b d) (keep : Fin e → Fin d) :
    F2DistributedLayout r t w b e :=
  ⟨fun i => L.regCols (keep i), fun i => L.thrCols (keep i),
   fun i => L.wrpCols (keep i), fun i => L.blkCols (keep i)⟩

theorem F2DistributedLayout.sliced_apply {r t w b d e : Nat}
    (L : F2DistributedLayout r t w b d) (keep : Fin e → Fin d)
    (reg : Fin r → Bool) (thr : Fin t → Bool) (warp : Fin w → Bool) (blk : Fin b → Bool) :
    (L.sliced keep).apply reg thr warp blk = fun i => L.apply reg thr warp blk (keep i) := rfl

/-- A right inverse of the parent restricts to a right inverse of any genuine slice.
Repeated rows would break this property, so the selector must be injective. -/
theorem F2DistributedLayout.sliced_rightInverse {r t w b d e : Nat}
    (L : F2DistributedLayout r t w b d) (keep : Fin e → Fin d)
    (hinj : ∀ i j, keep i = keep j → i = j)
    (R : F2Rect (((r + t) + w) + b) d) (hR : f2MatMul L.toMat R = f2Identity d) :
    f2MatMul (L.sliced keep).toMat (fun i (j : Fin e) => R i (keep j)) = f2Identity e := by
  have rows : ∀ i, (L.sliced keep).toMat i = L.toMat (keep i) := by
    intro i
    funext j
    unfold toMat f2RectHStack sliced
    split
    · split
      · split <;> rfl
      · rfl
    · rfl
  funext i j
  unfold f2MatMul
  rw [rows]
  change f2MatMul L.toMat R (keep i) (keep j) = _
  rw [hR]
  unfold f2Identity
  by_cases h : i = j
  · subst j
    simp
  · have hne : keep i ≠ keep j := fun he => h (hinj i j he)
    simp only [h, hne, decide_false]

/-- Direct product in tile-first order within the chosen input and output labels. -/
@[expose] def tileProduct {a b c d : Nat} (T : F2Rect a b) (Q : F2Rect c d) :
    F2Rect (a + c) (b + d) :=
  f2RectVStack (f2RectHStack T (fun _ (_ : Fin d) => false))
    (f2RectHStack (fun _ (_ : Fin b) => false) Q)

@[expose] def tileRemainder {a b c d : Nat} (L : F2Rect (a + c) (b + d)) :
    F2Rect c d :=
  fun i j => L (Fin.natAdd a i) (Fin.natAdd b j)

/-- Exact left division. Checking reconstruction tests both off-diagonal
blocks and every bit of the instruction tile, including rectangular tiles. -/
@[expose] def leftDivideTile {a b c d : Nat}
    (L : F2Rect (a + c) (b + d)) (T : F2Rect a b) : Option (F2Rect c d) :=
  let Q := tileRemainder (a := a) (b := b) L
  if f2RectEqB L (tileProduct T Q) then some Q else none

theorem leftDivideTile_iff {a b c d : Nat}
    (L : F2Rect (a + c) (b + d)) (T : F2Rect a b) (Q : F2Rect c d) :
    leftDivideTile L T = some Q ↔ L = tileProduct T Q := by
  have get : tileRemainder (a := a) (b := b) (tileProduct T Q) = Q := by
    funext i j
    simp only [tileRemainder, tileProduct, f2RectVStack, f2RectHStack, Fin.val_natAdd,
      Nat.not_lt.mpr (Nat.le_add_right a i.val), Nat.not_lt.mpr (Nat.le_add_right b j.val),
      ↓reduceDIte, Nat.add_sub_cancel_left]
  unfold leftDivideTile
  dsimp only
  constructor
  · split
    · intro h
      have eq := Option.some.inj h
      subst Q
      exact (f2RectEqB_eq_true_iff _ _).mp (by assumption)
    · intro h
      cases h
  · intro h
    rw [h, get, ite_eq_left ((f2RectEqB_eq_true_iff _ _).mpr rfl)]

private theorem zeroTimesVec {a b : Nat} (x : Fin b → Bool) :
    f2MatVec (fun (_ : Fin a) _ => false) x = fun _ => false := by
  funext i
  have h := congrFun (f2MatVec_zero (fun (_ : Fin a) (_ : Fin b) => false)) i
  simp only [f2MatVec, Bool.false_and] at h ⊢
  exact h

/-- Execute the intrinsic on local bits and the quotient on placement bits.
There are no cross terms, for every possible input. -/
theorem leftDivideTile_lower {a b c d : Nat}
    (L : F2Rect (a + c) (b + d)) (T : F2Rect a b) (Q : F2Rect c d)
    (h : leftDivideTile L T = some Q) (x : Fin b → Bool) (y : Fin d → Bool) :
    f2MatVec L (f2VecConcat x y) = f2VecConcat (f2MatVec T x) (f2MatVec Q y) := by
  rw [(leftDivideTile_iff L T Q).mp h]
  have stack : ∀ {m n p : Nat} (A : F2Rect m p) (B : F2Rect n p) (v : Fin p → Bool),
      f2MatVec (f2RectVStack A B) v = f2VecConcat (f2MatVec A v) (f2MatVec B v) := by
    intro m n p A B v
    funext i
    by_cases hi : i.val < m <;> simp only [f2MatVec, f2RectVStack, f2VecConcat, hi, ↓reduceDIte]
  unfold tileProduct
  rw [stack]
  congr 1
  · funext i
    rw [f2MatVec_hstack, zeroTimesVec, Bool.xor_false]
  · funext i
    rw [f2MatVec_hstack, zeroTimesVec, Bool.false_xor]

/-- Direct product within each input label. For a multidimensional result,
group the retained tile rows first with `sliced` and a row permutation. -/
@[expose] def F2DistributedLayout.product {r t w b d R T W B D : Nat}
    (tile : F2DistributedLayout r t w b d) (outer : F2DistributedLayout R T W B D) :
    F2DistributedLayout (r+R) (t+T) (w+W) (b+B) (d+D) :=
  ⟨tileProduct tile.regCols outer.regCols, tileProduct tile.thrCols outer.thrCols,
   tileProduct tile.wrpCols outer.wrpCols, tileProduct tile.blkCols outer.blkCols⟩

/-- Factor all four labels separately, so a residual register bit does
not displace the first thread bit in the instruction. -/
@[expose] def F2DistributedLayout.leftDivideTile {r t w b d R T W B D : Nat}
    (L : F2DistributedLayout (r+R) (t+T) (w+W) (b+B) (d+D))
    (tile : F2DistributedLayout r t w b d) : Option (F2DistributedLayout R T W B D) :=
  (TealLayout.leftDivideTile L.regCols tile.regCols).bind fun reg =>
  (TealLayout.leftDivideTile L.thrCols tile.thrCols).bind fun thr =>
  (TealLayout.leftDivideTile L.wrpCols tile.wrpCols).bind fun wrp =>
  (TealLayout.leftDivideTile L.blkCols tile.blkCols).bind fun blk =>
  some ⟨reg, thr, wrp, blk⟩

theorem F2DistributedLayout.leftDivideTile_iff {r t w b d R T W B D : Nat}
    (L : F2DistributedLayout (r+R) (t+T) (w+W) (b+B) (d+D))
    (tile : F2DistributedLayout r t w b d) (outer : F2DistributedLayout R T W B D) :
    L.leftDivideTile tile = some outer ↔ L = tile.product outer := by
  cases L
  cases outer
  simp only [leftDivideTile, Option.bind_eq_some_iff,
    Option.some.injEq, F2DistributedLayout.mk.injEq, TealLayout.leftDivideTile_iff, product]
  constructor
  · rintro ⟨_, e₁, _, e₂, _, e₃, _, e₄, rfl, rfl, rfl, rfl⟩
    exact ⟨e₁, e₂, e₃, e₄⟩
  · rintro ⟨e₁, e₂, e₃, e₄⟩
    exact ⟨_, e₁, _, e₂, _, e₃, _, e₄, rfl, rfl, rfl, rfl⟩

/-- The bf16 ldmatrix tile uses Reg[0] and Thr[0:2]. Reg[1] belongs
to the outer quotient, even though it precedes both thread columns. -/
theorem ldmatrix_label_division_witness :
    let tile : F2DistributedLayout 1 2 0 0 3 :=
      ⟨fun i _ => i.val == 0, fun i j => i.val == j.val + 1, fun _ _ => false, fun _ _ => false⟩
    let outer : F2DistributedLayout 1 0 0 0 1 :=
      ⟨f2Identity 1, fun _ _ => false, fun _ _ => false, fun _ _ => false⟩
    let L := tile.product outer
    L.leftDivideTile tile = some outer ∧
      (leftDivideTile (c := 1) (d := 1) L.toMat (f2Identity 3)).isSome = false := by
  dsimp only
  exact ⟨(F2DistributedLayout.leftDivideTile_iff _ _ _).mpr rfl, by decide⟩

/-- One more row can add at most one echelon pivot. -/
theorem f2MatRank_snoc_le {b m : Nat} (U : F2Rect b m) (V : F2Rect 1 m) :
    f2MatRank (b+1) m (f2RectToList (f2RectVStack U V)) ≤
      f2MatRank b m (f2RectToList U) + 1 := by
  unfold f2MatRank
  rw [List.take_of_length_le (Nat.le_of_eq (f2RectToList_length _)),
      List.take_of_length_le (Nat.le_of_eq (f2RectToList_length U)),
      f2RectToList_vstack]
  unfold f2InsertRows
  rw [List.foldl_append]
  let bas := (f2RectToList U).foldl (f2InsertRow m) []
  change (f2InsertRow m bas ((finRange m).map (V 0))).length ≤ bas.length + 1
  unfold f2InsertRow
  dsimp only
  split
  · exact Nat.le_succ _
  · rw [f2InsertPivotSorted_length]
    exact Nat.le_refl _


/-! ### 1.5 Optimal segment-to-bank shear for one phase (Linear Layouts, Appendix 9.2)

Keep a basis of bank rows. Pair dependent bank rows with segment rows which
extend that basis, using each at most once. Removing all dependent bank rows
preserves the original span. Adding a distinct new basis row to each of those
slots thus gains one dimension per pair. This is the single-phase objective.
Two independent read/write phases require the joint complement of Lemma 9.5.
-/

/-- Keep the original indices of rows that either grow the echelon basis
or leave it unchanged. One elimination pass suffices for each block. -/
@[expose] def selectPhaseRows {n m : Nat} (A : F2Rect n m) (grow : Bool)
    (initial : List (Nat × List Bool)) : List (Nat × List Bool) × List (Fin n) :=
  let step := fun (st : List (Nat × List Bool) × List (Fin n)) (i : Fin n) =>
    let next := f2InsertRow m st.1 ((finRange m).map (A i))
    let picked := if decide (st.1.length < next.length) = grow then i :: st.2 else st.2
    (next, picked)
  let result := (finRange n).foldl step (initial, [])
  (result.1, result.2.reverse)

/-- The matching uses the physical labels only through their projections. -/
@[expose] def xorSwizzlePairs {b s m : Nat} (U : F2Rect b m) (V : F2Rect s m) : List (Fin b × Fin s) :=
  let (basis, holes) := selectPhaseRows U false []
  let (_, extra) := selectPhaseRows V true basis
  holes.zip extra

@[expose] def xorPairMask {b s : Nat} (pairs : List (Fin b × Fin s)) : F2Rect b s :=
  fun i j => pairs.any fun p => p.1 == i && p.2 == j

@[expose] def xorSwizzleMask {b s m : Nat} (U : F2Rect b m) (V : F2Rect s m) : F2Rect b s :=
  xorPairMask (xorSwizzlePairs U V)

/-- A shear in address coordinates. When segment bits are fixed this is a
unitriangular map in bank/segment coordinates and is its own inverse. -/
@[expose] def segmentShear {s k : Nat} (D : F2Rect k s) (S : F2Rect s k) : F2Rect k k :=
  let delta := f2MatMul D S
  fun i j => xor (f2Identity k i j) (delta i j)

/-- Lift the bank XORs through the projections by solving [B; S] D = [C; 0].
This also handles reordered or non-coordinate independent projections.
Dependent labels can make this system inconsistent (e.g. B = 0). In that
case retain the identity. Always validate the projected actions. -/
@[expose] def synthesizeXorLayout (b s k m : Nat)
    (bankProj : F2Rect b k) (segProj : F2Rect s k) (vecPhase : F2Rect k m) : F2LinearLayout k :=
  let pairs := xorSwizzlePairs (f2MatMul bankProj vecPhase) (f2MatMul segProj vecPhase)
  let C := xorPairMask pairs
  let basis := f2SolveRows (f2RectVStack bankProj segProj)
    (f2RectVStack C (fun (_ : Fin s) _ => false))
  let D : F2Rect k s := f2Solution basis
  let M := segmentShear D segProj
  let delta := f2MatMul C segProj
  if f2RectEqB (f2MatMul segProj M) segProj &&
      f2RectEqB (f2MatMul bankProj M) (fun i j => xor (bankProj i j) (delta i j)) then
    ⟨M⟩
  else ⟨f2Identity k⟩

/-- Matrix view of the synthesized layout. Consumers building a whole
table should bind the layout once, before indexing its matrix. -/
@[expose] def synthesizeXorSwizzle (b s k m : Nat)
    (bankProj : F2Rect b k) (segProj : F2Rect s k) (vecPhase : F2Rect k m) : F2Rect k k :=
  (synthesizeXorLayout b s k m bankProj segProj vecPhase).mat

private theorem segmentShear_involutive {k s : Nat} (D : F2Rect k s) (S : F2Rect s k)
    (h : f2MatMul S (segmentShear D S) = S) :
    f2MatMul (segmentShear D S) (segmentShear D S) = f2Identity k := by
  let M := segmentShear D S
  let A := f2MatMul D S
  have fixed : f2MatMul A M = A := by
    unfold A M
    rw [f2MatMul_assoc, h]
  funext i j
  have distrib : f2MatMul M M i j =
      xor (f2MatMul (f2Identity k) M i j) (f2MatMul A M i j) := by
    unfold f2MatMul
    have hd : (fun t => M i t && M t j) =
        fun t => gf2RingModel.add (f2Identity k i t && M t j) (A i t && M t j) := by
      funext t
      exact gf2RingModel.right_distrib (f2Identity k i t) (A i t) (M t j)
    rw [hd]
    exact finSum_add gf2RingModel _ _
  rw [f2MatMul_id_left, fixed] at distrib
  apply distrib.trans
  change xor (xor (f2Identity k i j) (A i j)) (A i j) = _
  cases f2Identity k i j <;> cases A i j <;> rfl

/-- Even malformed projection pairs cannot produce a singular address map.
The same matrix encodes and decodes and leaves segment addresses invariant. -/
theorem synthesizeXorSwizzle_invertible {b s k m : Nat}
    (B : F2Rect b k) (S : F2Rect s k) (A : F2Rect k m) :
    let M := synthesizeXorSwizzle b s k m B S A
    f2MatMul S M = S ∧ f2MatMul M M = f2Identity k ∧ detF2 M = true := by
  unfold synthesizeXorSwizzle synthesizeXorLayout
  dsimp only
  split
  · next h =>
      simp only [Bool.and_eq_true] at h
      have fixed := (f2RectEqB_eq_true_iff _ _).mp h.1
      have inv := segmentShear_involutive _ _ fixed
      exact ⟨fixed, inv, detF2_of_involution _ inv⟩
  · exact ⟨f2MatMul_id_right S, f2MatMul_id_left _, detF2_of_involution _ (f2MatMul_id_left _)⟩

/-- The inverse produced by elimination is the synthesized shear itself.
The reverse gather can therefore reuse its forward bank certificate when
it uses the same phase. -/
theorem synthesizeXorSwizzle_compile {b s k m : Nat}
    (B : F2Rect b k) (S : F2Rect s k) (A : F2Rect k m) :
    let M := synthesizeXorSwizzle b s k m B S A
    ∃ P : F2HypercubePerm k, compileF2LinearLayoutToPerm ⟨M⟩ = some P ∧
      P.fwdMat = M ∧ P.invMat = M := by
  let M := synthesizeXorSwizzle b s k m B S A
  obtain ⟨_, inv, det⟩ := synthesizeXorSwizzle_invertible B S A
  obtain ⟨P, comp, fwd, left, _⟩ := f2LinearLayout_bijective_of_detF2 ⟨M⟩ det
  refine ⟨P, comp, fwd, ?_⟩
  have pointwise (x : Fin k → Bool) : f2MatVec P.invMat x = f2MatVec M x := by
    have h : f2MatVec M (f2MatVec M x) = x := by rw [← f2MatVec_mul, inv, f2MatVec_id]
    exact (congrArg (f2MatVec P.invMat) h.symm).trans (left (f2MatVec M x))
  change P.invMat = M
  rw [← f2MatMul_id_right P.invMat, ← f2MatMul_id_right M]
  funext i j
  exact congrFun (pointwise (fun t => f2Identity k t j)) i

/-- The bank dimension and the number of independent word-address bits are
both upper bounds for bank XORs sourced only from segment bits.
Arbitrary mixing of unobserved address bits is outside this objective. -/
@[expose] def xorSwizzleTarget {b s k m : Nat}
    (B : F2Rect b k) (S : F2Rect s k) (A : F2Rect k m) : Nat :=
  min b (f2MatRank (b + s) m (f2RectToList (f2MatMul (f2RectVStack B S) A)))

/-- Check target rank explicitly, including when projections are not independent. -/
@[expose] def checkXorSwizzleOptimal {b s k m : Nat}
    (B : F2Rect b k) (S : F2Rect s k) (A : F2Rect k m) : Bool :=
  let M := synthesizeXorSwizzle b s k m B S A
  f2MatRank b m (f2RectToList (f2MatMul B (f2MatMul M A))) == xorSwizzleTarget B S A

theorem checkXorSwizzleOptimal_sound {b s k m : Nat}
    (B : F2Rect b k) (S : F2Rect s k) (A : F2Rect k m)
    (h : checkXorSwizzleOptimal B S A = true) :
    let M := synthesizeXorSwizzle b s k m B S A
    detF2 M = true ∧ f2MatMul S M = S ∧
      f2MatRank b m (f2RectToList (f2MatMul B (f2MatMul M A))) = xorSwizzleTarget B S A :=
  let spec := synthesizeXorSwizzle_invertible B S A
  ⟨spec.2.2, spec.1, beq_iff_eq.mp h⟩

/-! ## 2. `Teal` Instruction-Centric Lifting, Chain Fusion, & Token Automata (`2611.41077`) -/

/-- The 7 lifted operator schemas: Teal's 6 machine-independent schemas (`2611.41077` §3.1) plus
Aurora's in-SRAM accumulator tap `foldTap`. -/
inductive TealSchema where
  | move
  | unary
  | linear
  | reduce
  | scan
  | contract
  | foldTap
  deriving DecidableEq, Repr

/-- Architectural storage spaces (`2611.41077` §2.4.2). -/
inductive TealMemSpace where
  | global
  | lds
  | smem
  | tmem
  | vgpr
  | agpr
  deriving DecidableEq, Repr

/-- Fixed-tile instruction operand specification (`2611.41077` §2.4.2):
`tileExtents` is the fixed instruction tile geometry, `memSpace` the architectural storage space,
and `partitionExtent > 0` the number of cooperating owners `P_h` (`1` when undistributed, `64` for
wave64 VGPR/AGPR). -/
structure TileSpec where
  tileExtents     : List Nat
  memSpace        : TealMemSpace
  partitionExtent : Nat
  hPartPos        : 0 < partitionExtent

/-- Constructive `0 Classical.choice` list lookup returning `0` out of bounds. -/
@[expose] def listGetNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, j + 1 => listGetNat xs j

/-- **Symbolic Bounds Lifting Checker (`checkTealLiftInBounds`, `2611.41077` §3.1 Eq. 1 & §4.1.1 Fig. 7):**
Checks that `tileExtents`, `placeExtents`, and `domainExtents` have identical rank and for every
axis `a`, `0 < tileExtents[a]`, `0 < placeExtents[a]`, and
`placeExtents[a] * tileExtents[a] ≤ domainExtents[a]`. -/
@[expose] def checkTealLiftInBounds (spec : TileSpec)
    (placeExtents domainExtents : List Nat) : Bool :=
  let rec go : List Nat → List Nat → List Nat → Bool
    | [], [], [] => true
    | t :: ts, p :: ps, d :: ds =>
      decide (0 < t ∧ 0 < p ∧ p * t ≤ d) && go ts ps ds
    | _, _, _ => false
  go spec.tileExtents placeExtents domainExtents

private theorem checkTealLiftInBounds_go_sound :
    (ts ps ds : List Nat) →
    checkTealLiftInBounds.go ts ps ds = true →
      ts.length = ps.length ∧ ps.length = ds.length ∧
      ∀ a < ts.length,
        0 < listGetNat ts a ∧ 0 < listGetNat ps a ∧
        listGetNat ps a * listGetNat ts a ≤ listGetNat ds a
  | [], [], [], _ => ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | [], [], _ :: _, h => by cases h
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | _ :: _, _ :: _, [], h => by cases h
  | t :: ts, p :: ps, d :: ds, h => by
    unfold checkTealLiftInBounds.go at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ht, hp, hMul⟩, hRest⟩ := h
    obtain ⟨hL1, hL2, hAx⟩ := checkTealLiftInBounds_go_sound ts ps ds hRest
    refine ⟨congrArg Nat.succ hL1, congrArg Nat.succ hL2, ?_⟩
    intro a ha
    cases a with
    | zero => exact ⟨ht, hp, hMul⟩
    | succ a' => exact hAx a' (Nat.lt_of_succ_lt_succ ha)

/-- **Symbolic Bounds Soundness (`checkTealLiftInBounds_sound`, `2611.41077` Eq. 1 & Fig. 7):**
Whenever `checkTealLiftInBounds spec placeExtents domainExtents = true`, for every axis `a`,
every placement coordinate `p < placeExtents[a]`, and every instruction-local coordinate
`u < tileExtents[a]`, the lifted access coordinate `p * tileExtents[a] + u` stays strictly inside
`[0, domainExtents[a])`. -/
theorem checkTealLiftInBounds_sound (spec : TileSpec) (placeExtents domainExtents : List Nat)
    (hOk : checkTealLiftInBounds spec placeExtents domainExtents = true) :
    spec.tileExtents.length = placeExtents.length ∧
    placeExtents.length = domainExtents.length ∧
    ∀ a < spec.tileExtents.length,
      ∀ (p u : Nat),
        p < listGetNat placeExtents a →
        u < listGetNat spec.tileExtents a →
        p * listGetNat spec.tileExtents a + u < listGetNat domainExtents a := by
  obtain ⟨hL1, hL2, hAx⟩ := checkTealLiftInBounds_go_sound spec.tileExtents placeExtents domainExtents hOk
  refine ⟨hL1, hL2, ?_⟩
  intro a ha p u hp hu
  obtain ⟨_, _, hMul⟩ := hAx a ha
  let t := listGetNat spec.tileExtents a
  let P := listGetNat placeExtents a
  have h1 : p * t + u < p * t + t := Nat.add_lt_add_left hu (p * t)
  have h2 : p * t + t = (p + 1) * t := by rw [Nat.add_mul, Nat.one_mul]
  have h3 : (p + 1) * t ≤ P * t := Nat.mul_le_mul_right t (Nat.succ_le_of_lt hp)
  exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.le_trans h3 hMul)

/-- **Distributed `(owner, slot)` Materialization (`2611.41077` §2.4.2 Figs. 5 & 8):**
Maps a packed instruction physical index `physIdx` in a state space partitioned across
`P_h = spec.partitionExtent` owners to `(owner := physIdx % P_h, slot := baseOffset + physIdx / P_h)`. -/
@[expose] def tealMaterialize (spec : TileSpec) (baseOffset physIdx : Nat) : Nat × Nat :=
  (physIdx % spec.partitionExtent, baseOffset + physIdx / spec.partitionExtent)

/-- **Materialization Injectivity & Owner Bounds (`tealMaterialize_injective_sound`):**
Distinct physical indices always map to distinct `(owner, slot)` pairs, and every materialized
owner index is strictly less than `spec.partitionExtent`. -/
theorem tealMaterialize_injective_sound (spec : TileSpec) (baseOffset : Nat) :
    (∀ idx : Nat, (tealMaterialize spec baseOffset idx).1 < spec.partitionExtent) ∧
    (∀ idx₁ idx₂ : Nat,
      tealMaterialize spec baseOffset idx₁ = tealMaterialize spec baseOffset idx₂ →
      idx₁ = idx₂) := by
  refine ⟨fun idx => Nat.mod_lt idx spec.hPartPos, ?_⟩
  intro idx₁ idx₂ hEq
  unfold tealMaterialize at hEq
  have hMod : idx₁ % spec.partitionExtent = idx₂ % spec.partitionExtent := congrArg Prod.fst hEq
  have hSlot : baseOffset + idx₁ / spec.partitionExtent = baseOffset + idx₂ / spec.partitionExtent :=
    congrArg Prod.snd hEq
  have hDiv : idx₁ / spec.partitionExtent = idx₂ / spec.partitionExtent :=
    Nat.add_left_cancel hSlot
  calc idx₁ = spec.partitionExtent * (idx₁ / spec.partitionExtent) + idx₁ % spec.partitionExtent :=
          (Nat.div_add_mod idx₁ spec.partitionExtent).symm
     _ = spec.partitionExtent * (idx₂ / spec.partitionExtent) + idx₂ % spec.partitionExtent := by
          rw [hDiv, hMod]
     _ = idx₂ := Nat.div_add_mod idx₂ spec.partitionExtent

/-! ### 2.1 Chain Prefix Loop-Fusion Legality (`2611.41077` §3.2 Eq. 3 & §4.2.1 Fig. 9) -/

/-- One lifted operator step inside a Teal `Chain(...)` schedule (`2611.41077` §3.2 Eq. 3). -/
structure ChainStepSpec where
  schema        : TealSchema
  placeExtents  : List Nat
  reducedAxes   : List Nat
  crossReadAxes : List Nat
  deriving DecidableEq, Repr

/-- Constructive `Bool` equality on `List Nat`. -/
@[expose] def natListEq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && natListEq xs ys
  | _, _ => false

private theorem natListEq_eq_true_iff : (a b : List Nat) → (natListEq a b = true ↔ a = b)
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | _ :: _, [] => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | x :: xs, y :: ys => by
    unfold natListEq
    simp only [Bool.and_eq_true, Nat.beq_eq, List.cons.injEq, natListEq_eq_true_iff xs ys]

/-- **Chain Prefix Loop-Fusion Legality Gate (`checkChainFusionLegal`, `2611.41077` §3.2 Eq. 3 & Fig. 9):**
Verifies that candidate shared prefix depth `d` is legal across `steps`:
1. Every step has at least `d` placement dimensions (`d ≤ step.placeExtents.length`),
2. All steps share the exact same outer placement prefix `Q_d := hd.placeExtents.take d`,
3. No step has a reduced-axis or cross-iteration read-after-write hazard on any fused axis `a < d`. -/
@[expose] def checkChainFusionLegal (d : Nat) : List ChainStepSpec → Bool
  | [] => false
  | hd :: rest =>
    let qPrefix := hd.placeExtents.take d
    (hd :: rest).all fun st =>
      decide (d ≤ st.placeExtents.length) &&
      natListEq (st.placeExtents.take d) qPrefix &&
      st.reducedAxes.all (fun a => decide (d ≤ a)) &&
      st.crossReadAxes.all (fun a => decide (d ≤ a))

/-- **Chain Prefix Fusion Soundness (`checkChainFusionLegal_sound`):**
Whenever `checkChainFusionLegal d steps = true`, `steps` is non-empty, every step shares the
identical outer placement prefix `Q_d` of length `d`, and no step has a reduced-axis or
cross-iteration RAW hazard on any fused axis `< d`. -/
theorem checkChainFusionLegal_sound (d : Nat) (steps : List ChainStepSpec)
    (hOk : checkChainFusionLegal d steps = true) :
    ∃ (qPrefix : List Nat),
      qPrefix.length = d ∧
      steps ≠ [] ∧
      ∀ st ∈ steps,
        st.placeExtents.take d = qPrefix ∧
        (∀ a ∈ st.reducedAxes, d ≤ a) ∧
        (∀ a ∈ st.crossReadAxes, d ≤ a) := by
  cases steps with
  | nil => cases hOk
  | cons hd rest =>
    unfold checkChainFusionLegal at hOk
    dsimp only at hOk
    have hAll := (list_all_true_iff _ (hd :: rest)).mp hOk
    have hHd := hAll hd (.head _)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hHd
    refine ⟨hd.placeExtents.take d, ?_, (by intro h; cases h), ?_⟩
    · rw [List.length_take]
      exact Nat.min_eq_left hHd.1.1.1
    · intro st hst
      have hSt := hAll st hst
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hSt
      refine ⟨(natListEq_eq_true_iff _ _).mp hSt.1.1.2, ?_, ?_⟩
      · intro a ha
        exact decide_eq_true_eq.mp ((list_all_true_iff _ st.reducedAxes).mp hSt.1.2 a ha)
      · intro a ha
        exact decide_eq_true_eq.mp ((list_all_true_iff _ st.crossReadAxes).mp hSt.2 a ha)

/-- **Monotonicity of Legal Fusion Depth (`checkChainFusionLegal_mono_prefix`):**
If depth `d₂` is fusion-legal, every shallower prefix depth `d₁ ≤ d₂` is also fusion-legal
(justifying `2611.41077` §4.2.1's greedy deepest-to-shallowest search). -/
theorem checkChainFusionLegal_mono_prefix {d₁ d₂ : Nat} (hLe : d₁ ≤ d₂)
    (steps : List ChainStepSpec) (hOk : checkChainFusionLegal d₂ steps = true) :
    checkChainFusionLegal d₁ steps = true := by
  cases steps with
  | nil => cases hOk
  | cons hd rest =>
    unfold checkChainFusionLegal at hOk ⊢
    dsimp only at hOk ⊢
    have hAll := (list_all_true_iff _ (hd :: rest)).mp hOk
    apply (list_all_true_iff _ (hd :: rest)).mpr
    intro st hst
    have hSt := hAll st hst
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hSt ⊢
    have hTakeEq : st.placeExtents.take d₂ = hd.placeExtents.take d₂ :=
      (natListEq_eq_true_iff _ _).mp hSt.1.1.2
    have hTake1 : st.placeExtents.take d₁ = hd.placeExtents.take d₁ := by
      have h1 : (st.placeExtents.take d₂).take d₁ = st.placeExtents.take d₁ := by
        rw [List.take_take, Nat.min_eq_left hLe]
      have h2 : (hd.placeExtents.take d₂).take d₁ = hd.placeExtents.take d₁ := by
        rw [List.take_take, Nat.min_eq_left hLe]
      rw [← h1, ← h2, hTakeEq]
    refine ⟨⟨⟨Nat.le_trans hLe hSt.1.1.1, (natListEq_eq_true_iff _ _).mpr hTake1⟩, ?_⟩, ?_⟩
    · apply (list_all_true_iff _ st.reducedAxes).mpr
      intro a ha
      have haGe := decide_eq_true_eq.mp ((list_all_true_iff _ st.reducedAxes).mp hSt.1.2 a ha)
      exact decide_eq_true (Nat.le_trans hLe haGe)
    · apply (list_all_true_iff _ st.crossReadAxes).mpr
      intro a ha
      have haGe := decide_eq_true_eq.mp ((list_all_true_iff _ st.crossReadAxes).mp hSt.2 a ha)
      exact decide_eq_true (Nat.le_trans hLe haGe)

/-! ### 2.2 Placement-Compressed Token Synchronization Automaton (`2611.41077` §§2.4.2, 4.1.2, 4.2.2) -/

/-- Placement-compressed hardware flight-counter synchronization operations (`vmcnt` / `lgkmcnt` /
`mbarrier` / `TCU`, `2611.41077` §2.4.2 Fig. 6b & §4.2.2). -/
inductive TokenSyncOp where
  | commit (n : Nat)
  | waitRemain (r : Nat)
  | waitAll
  deriving DecidableEq, Repr

/-- Symbolic state of an in-order FIFO flight-counter token resource (`issued` cumulative tokens,
`completed` drained tokens, with `inFlight := issued - completed`). -/
structure TokenState where
  issued    : Nat
  completed : Nat
  deriving DecidableEq, Repr

namespace TokenState

/-- Number of currently in-flight (issued but not yet confirmed completed) asynchronous operations. -/
@[expose] def inFlight (st : TokenState) : Nat :=
  st.issued - st.completed

end TokenState

/-- Single transition of the placement-compressed token synchronization automaton. -/
@[expose] def stepTokenState (st : TokenState) : TokenSyncOp → TokenState
  | .commit n =>
    { issued := st.issued + n, completed := st.completed }
  | .waitRemain r =>
    let floor := st.issued - r
    { issued := st.issued, completed := if st.completed ≤ floor then floor else st.completed }
  | .waitAll =>
    { issued := st.issued, completed := if st.completed ≤ st.issued then st.issued else st.completed }

/-- Execute a sequence of compressed token transitions. -/
@[expose] def runTokenOps (st : TokenState) (ops : List TokenSyncOp) : TokenState :=
  ops.foldl stepTokenState st

/-- Total number of tokens committed across a list of `TokenSyncOp`s. -/
@[expose] def totalCommitted : List TokenSyncOp → Nat
  | [] => 0
  | .commit n :: rest => n + totalCommitted rest
  | .waitRemain _ :: rest => totalCommitted rest
  | .waitAll :: rest => totalCommitted rest

/-- The flight-counter invariant `completed ≤ issued` is preserved by every `TokenSyncOp`. -/
theorem stepTokenState_inv (st : TokenState) (hInv : st.completed ≤ st.issued) (op : TokenSyncOp) :
    (stepTokenState st op).completed ≤ (stepTokenState st op).issued := by
  cases op with
  | commit n =>
    dsimp only [stepTokenState]
    omega
  | waitRemain r =>
    dsimp only [stepTokenState]
    by_cases h : st.completed ≤ st.issued - r <;> simp only [h, ↓reduceIte] <;> omega
  | waitAll =>
    dsimp only [stepTokenState]
    simp only [hInv, ↓reduceIte]
    exact Nat.le_refl st.issued

/-- The flight-counter invariant `completed ≤ issued` holds across arbitrary traces. -/
theorem tokenAutomaton_invariant (st : TokenState) (hInv : st.completed ≤ st.issued) :
    (ops : List TokenSyncOp) →
      (runTokenOps st ops).completed ≤ (runTokenOps st ops).issued
  | [] => hInv
  | op :: rest =>
    tokenAutomaton_invariant (stepTokenState st op) (stepTokenState_inv st hInv op) rest

/-- Cumulative `issued` count increases by `totalCommitted ops`. -/
theorem tokenAutomaton_issued_eq :
    (ops : List TokenSyncOp) → (st : TokenState) →
      (runTokenOps st ops).issued = st.issued + totalCommitted ops
  | [], st => (Nat.add_zero st.issued).symm
  | op :: rest, st => by
    unfold runTokenOps
    dsimp only [List.foldl]
    change (runTokenOps (stepTokenState st op) rest).issued = _
    rw [tokenAutomaton_issued_eq rest (stepTokenState st op)]
    cases op with
    | commit n =>
      dsimp only [stepTokenState, totalCommitted]
      omega
    | waitRemain r =>
      dsimp only [stepTokenState, totalCommitted]
    | waitAll =>
      dsimp only [stepTokenState, totalCommitted]

/-- Completed count is monotonically non-decreasing across every `TokenSyncOp` trace. -/
theorem tokenAutomaton_completed_mono :
    (ops : List TokenSyncOp) → (st : TokenState) →
      st.completed ≤ (runTokenOps st ops).completed
  | [], st => Nat.le_refl st.completed
  | op :: rest, st => by
    unfold runTokenOps
    dsimp only [List.foldl]
    change st.completed ≤ (runTokenOps (stepTokenState st op) rest).completed
    have hStep : st.completed ≤ (stepTokenState st op).completed := by
      cases op with
      | commit _ => exact Nat.le_refl st.completed
      | waitRemain r =>
        dsimp only [stepTokenState]
        by_cases h : st.completed ≤ st.issued - r
        · simp only [h, ↓reduceIte]
        · simp only [h, ↓reduceIte]; exact Nat.le_refl st.completed
      | waitAll =>
        dsimp only [stepTokenState]
        by_cases h : st.completed ≤ st.issued
        · simp only [h, ↓reduceIte]
        · simp only [h, ↓reduceIte]; exact Nat.le_refl st.completed
    exact Nat.le_trans hStep (tokenAutomaton_completed_mono rest (stepTokenState st op))

/-- **`waitAll` Drains Every In-Flight Operation (`tokenAutomaton_waitAll_drains_all`):**
After executing `waitAll` from any valid state, `completed = issued` and `inFlight = 0`. -/
theorem tokenAutomaton_waitAll_drains_all (st : TokenState) (hInv : st.completed ≤ st.issued) :
    let st' := stepTokenState st .waitAll
    st'.completed = st'.issued ∧ st'.inFlight = 0 := by
  dsimp only [stepTokenState, TokenState.inFlight]
  simp only [hInv, ↓reduceIte, Nat.sub_self, and_self]

/-- **FIFO completion bound (`tokenAutomaton_read_safe`, `2611.41077` §§2.4.2, 4.1.2, 4.2.2):**
If producer write batch `k` commits `batchSize` tokens starting from valid state `st0`, subsequent
pipelined operations `laterOps` commit `M = totalCommitted laterOps` newer tokens, and the consumer
executes `waitRemain r` with `r ≤ M` (e.g., `wait_vmcnt<M>()` keeping `M` newer loads in flight, or
`wait_vmcnt<0>()`), then **all `batchSize` tokens of batch `k` have drained**
(`st0.issued + batchSize ≤ stAfterWait.completed`) and `inFlight ≤ r`, assuming the hardware drains in FIFO order. -/
theorem tokenAutomaton_read_safe (st0 : TokenState) (hInv : st0.completed ≤ st0.issued)
    (batchSize : Nat) (laterOps : List TokenSyncOp) (r : Nat)
    (hWait : r ≤ totalCommitted laterOps) :
    let stAfterBatch := stepTokenState st0 (.commit batchSize)
    let stBeforeWait := runTokenOps stAfterBatch laterOps
    let stAfterWait  := stepTokenState stBeforeWait (.waitRemain r)
    st0.issued + batchSize ≤ stAfterWait.completed ∧
    stAfterWait.completed ≤ stAfterWait.issued ∧
    stAfterWait.inFlight ≤ r := by
  dsimp only
  let stAfterBatch := stepTokenState st0 (.commit batchSize)
  let stBeforeWait := runTokenOps stAfterBatch laterOps
  let stAfterWait  := stepTokenState stBeforeWait (.waitRemain r)
  have hInv1 : stAfterBatch.completed ≤ stAfterBatch.issued :=
    stepTokenState_inv st0 hInv (.commit batchSize)
  have hInv2 : stBeforeWait.completed ≤ stBeforeWait.issued :=
    tokenAutomaton_invariant stAfterBatch hInv1 laterOps
  have hInv3 : stAfterWait.completed ≤ stAfterWait.issued :=
    stepTokenState_inv stBeforeWait hInv2 (.waitRemain r)
  have hIss2 : stBeforeWait.issued = st0.issued + batchSize + totalCommitted laterOps :=
    tokenAutomaton_issued_eq laterOps stAfterBatch
  have hDrained : st0.issued + batchSize ≤ stAfterWait.completed := by
    dsimp only [stAfterWait, stepTokenState]
    by_cases hCmp : stBeforeWait.completed ≤ stBeforeWait.issued - r
    · simp only [hCmp, ↓reduceIte]
      omega
    · simp only [hCmp, ↓reduceIte]
      omega
  have hFlight : stAfterWait.inFlight ≤ r := by
    dsimp only [stAfterWait, TokenState.inFlight, stepTokenState]
    by_cases hCmp : stBeforeWait.completed ≤ stBeforeWait.issued - r
    · simp only [hCmp, ↓reduceIte]
      omega
    · simp only [hCmp, ↓reduceIte]
      omega
  exact ⟨hDrained, hInv3, hFlight⟩

/-! ## 3. Concrete Primary-Paper Sharpness & Closed 0-Argument Witnesses -/

/-- Concrete surjective 4D distributed layout (`r = 2, t = 2, w = 1, b = 0, d = 4`) with a zero
broadcast column in `thrCols` (`hasThreadBroadcast = true`, square thread slice `detF2 = false`),
yet `isSurjectiveLayout = true` (`rank = 4 = d`) and `contiguityBits = 2` (4-element vector width!). -/
@[expose] def broadcastSurjectiveDemoLayout : F2DistributedLayout 2 2 1 0 4 where
  regCols := fun i j => decide (i.val = j.val)
  thrCols := fun i j => decide (j.val = 0 ∧ i.val = 2)
  wrpCols := fun i _ => decide (i.val = 3)
  blkCols := fun _ j => Fin.elim0 j

/-- Closed witness: `broadcastSurjectiveDemoLayout` has a zero thread column (`hasThreadBroadcast = true`),
is surjective (`isSurjectiveLayout = true`), has `contiguityWidth = 4`, and `f2SolveRect` computes a
certified right inverse (`B * X = I_4`, `2505.23819` Def. 4.5 & §5.1)! -/
theorem broadcast_surjective_contiguity_witness :
    hasThreadBroadcast broadcastSurjectiveDemoLayout = true ∧
    isSurjectiveLayout broadcastSurjectiveDemoLayout = true ∧
    contiguityBits broadcastSurjectiveDemoLayout = 2 ∧
    contiguityWidth broadcastSurjectiveDemoLayout = 4 ∧
    (f2SolveRect broadcastSurjectiveDemoLayout.toMat (f2Identity 4)).isSome = true := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Two 3-bit layouts (`r = 1, t = 2, w = 1, b = 0, d = 4`) differing only by an intra-warp
`(Reg × Thr)` cyclic shift (`2505.23819` Fig. 4 lifted with 1 invariant warp bit). -/
@[expose] def warpShuffleSrcLayout : F2DistributedLayout 1 2 1 0 4 where
  regCols := fun i _ => decide (i.val = 0)
  thrCols := fun i j => decide (i.val = j.val + 1)
  wrpCols := fun i _ => decide (i.val = 3)
  blkCols := fun _ j => Fin.elim0 j

@[expose] def warpShuffleDstLayout : F2DistributedLayout 1 2 1 0 4 where
  regCols := fun i _ => decide (i.val = 2)
  thrCols := fun i j => decide ((j.val = 0 ∧ i.val = 0) ∨ (j.val = 1 ∧ i.val = 1))
  wrpCols := fun i _ => decide (i.val = 3)
  blkCols := fun _ j => Fin.elim0 j

/-- Layout swapping a thread bit with the warp bit (requires shared memory, NOT pure warp shuffle). -/
@[expose] def crossWarpDstLayout : F2DistributedLayout 1 2 1 0 4 where
  regCols := fun i _ => decide (i.val = 0)
  thrCols := fun i j => decide ((j.val = 0 ∧ i.val = 1) ∨ (j.val = 1 ∧ i.val = 3))
  wrpCols := fun i _ => decide (i.val = 2)
  blkCols := fun _ j => Fin.elim0 j

/-- Closed witness separating intra-warp shuffle (`canLowerViaWarpShuffle = true`) from cross-warp
exchange (`canLowerViaWarpShuffle = false`, `2505.23819` §5.4). -/
theorem warpShuffle_vs_crossWarp_witness :
    canLowerViaWarpShuffle warpShuffleSrcLayout warpShuffleDstLayout = true ∧
    canLowerViaWarpShuffle warpShuffleSrcLayout crossWarpDstLayout = false := by
  exact ⟨by decide, by decide⟩

/-- Closed witness verifying `phaseBankConflictWavefronts` gives `8` (8-way conflict) on unswizzled
AMD `wave64` transposed column read and `1` (conflict-free) with `gpuUpperTriSwiz8` (`2505.23819` Lemma 9.4). -/
theorem wave64_wavefront_multiplicity_witness :
    phaseBankConflictWavefronts
      (f2MatMul gpu32BankProj (f2MatMul (f2Identity 8) gpuWave64TransposedPhase))
      (f2MatMul (f2RectVStack gpu32BankProj gpu8SegProj) (f2MatMul (f2Identity 8) gpuWave64TransposedPhase)) = 8 ∧
    phaseBankConflictWavefronts
      (f2MatMul gpu32BankProj (f2MatMul gpuUpperTriSwiz8 gpuWave64TransposedPhase))
      (f2MatMul (f2RectVStack gpu32BankProj gpu8SegProj) (f2MatMul gpuUpperTriSwiz8 gpuWave64TransposedPhase)) = 1 := by
  exact ⟨by decide, by decide⟩

/-- Canonical AMD MI350X MFMA 32×32 AGPR tile specification (`P_h = 64`, `2611.41077` Figs. 5, 7, 8). -/
@[expose] def mfmaAgprTileSpec : TileSpec where
  tileExtents     := [32, 32]
  memSpace        := .agpr
  partitionExtent := 64
  hPartPos        := by decide

/-- Closed witness matching `2611.41077` Fig. 5, Fig. 7, & Fig. 8:
1. 2×2 placement of 32×32 MFMA tiles stays within 64×64 accumulator (`checkTealLiftInBounds = true`);
2. Packed index `581` at base offset `48` materializes to `(thread = 5, AGPR slot = 57)`! -/
theorem teal_mfma_bounds_and_materialize_witness :
    checkTealLiftInBounds mfmaAgprTileSpec [2, 2] [64, 64] = true ∧
    tealMaterialize mfmaAgprTileSpec 48 581 = (5, 57) := by
  exact ⟨by decide, rfl⟩

/-- Teal Fig. 9 GEMM chain (`2611.41077` §4.2.1):
axis `0` = `K`-panel (`TK = 4`), axis `1` = 32-row tile (`2`); MFMA reads `B_{1,0:3}` across
axis `1`, so `K`-panel fusion (`d = 1`) is legal while 32-row fusion (`d = 2`) is rejected! -/
@[expose] def tealFig9GemmChain : List ChainStepSpec :=
  let transfer : ChainStepSpec :=
    { schema := .move, placeExtents := [4, 2], reducedAxes := [], crossReadAxes := [] }
  -- Load A and B into LDS, read A and B into VGPR, then contract over r.
  [ transfer, transfer, transfer, transfer,
    { schema := .contract, placeExtents := [4, 2, 2, 4], reducedAxes := [3], crossReadAxes := [1] } ]

/-- Closed sharpness witness matching `2611.41077` Fig. 9: K-panel fusion (`d = 1`) passes while
32-row fusion (`d = 2`) is rejected due to the unread `B_{1,0:3}` cross-iteration RAW hazard. -/
theorem teal_fig9_kpanel_vs_32row_fusion_witness :
    checkChainFusionLegal 1 tealFig9GemmChain = true ∧
    checkChainFusionLegal 2 tealFig9GemmChain = false := by
  exact ⟨by decide, by decide⟩

/-- Closed witness of double-buffered MI350X `vmcnt` token automaton (`2611.41077` Fig. 6b & §4.2.2):
batch 0 commits 4 loads, batch 1 commits 4 loads, `waitRemain 4` drains all 4 batch-0 loads while
keeping 4 batch-1 loads in flight, then `waitAll` drains batch 1 to `inFlight = 0`. -/
theorem teal_double_buffer_token_witness :
    let st0 : TokenState := { issued := 0, completed := 0 }
    let stAfterP0Wait := runTokenOps st0 [.commit 4, .commit 4, .waitRemain 4]
    let stFinal := stepTokenState stAfterP0Wait .waitAll
    stAfterP0Wait.completed = 4 ∧ stAfterP0Wait.inFlight = 4 ∧
    stFinal.completed = 8 ∧ stFinal.inFlight = 0 := by
  decide

/-- Dropping the row carried by the first thread bit creates a broadcast.
The reduced three-row layout remains onto. -/
theorem sliced_reduction_witness :
    let L := warpShuffleSrcLayout.sliced (fun i : Fin 3 =>
      if i.val = 0 then (0 : Fin 4) else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    hasThreadBroadcast L = true ∧ isSurjectiveLayout L = true := by decide

/-- Teal Fig. 5. Local bits are ordered j[0:5], i[0:5]. The packed output
has six owner bits followed by four AGPR bits. -/
@[expose] def mfmaAgprIntrinsic : F2Rect 10 10 :=
  fun i j => decide (j.val =
    if i.val < 5 then i.val else if i.val = 5 then 7 else
    if i.val < 8 then i.val - 1 else i.val)

/-- Fig. 8. An independently specified 64×64 accumulator after blocking.
The high two output bits select one of four per-owner bases. -/
@[expose] def mfmaAgprBlocked : F2Rect 12 12 :=
  fun i j => decide ((i.val = 5 ∧ j.val = 7) ∨ (i.val = 6 ∧ j.val = 5) ∨
    (i.val = 7 ∧ j.val = 6) ∨ ((i.val < 5 ∨ 8 ≤ i.val) ∧ i.val = j.val))

theorem mfmaAgpr_division_witness :
    leftDivideTile mfmaAgprBlocked mfmaAgprIntrinsic = some (f2Identity 2) ∧
    (leftDivideTile (c := 2) (d := 2)
      (fun i j => mfmaAgprBlocked i j || (i.val == 5 && j.val == 10))
      mfmaAgprIntrinsic).isSome = false ∧
    (leftDivideTile (c := 2) (d := 2)
      (fun i j => mfmaAgprBlocked i j || (i.val == 10 && j.val == 5))
      mfmaAgprIntrinsic).isSome = false := by
  refine ⟨(leftDivideTile_iff _ _ _).mpr ((f2RectEqB_eq_true_iff _ _).mp ?_), ?_, ?_⟩ <;> decide

/-- Recompute the shear from the phase. The known hardware matrix serves
only as a compact reference for the kernel proof. -/
theorem wave64_synthesized_swizzle :
    let M := synthesizeXorSwizzle 5 3 8 6 gpu32BankProj gpu8SegProj gpuWave64TransposedPhase
    let phys := f2MatMul M gpuWave64TransposedPhase
    let U := f2MatMul gpu32BankProj phys
    let W := f2MatMul (f2RectVStack gpu32BankProj gpu8SegProj) phys
    phaseBankConflictWavefronts
      (f2MatMul gpu32BankProj (f2MatMul (f2Identity 8) gpuWave64TransposedPhase))
      (f2MatMul (f2RectVStack gpu32BankProj gpu8SegProj)
        (f2MatMul (f2Identity 8) gpuWave64TransposedPhase)) = 8 ∧
    f2MatRank 5 6 (f2RectToList U) = xorSwizzleTarget gpu32BankProj gpu8SegProj gpuWave64TransposedPhase ∧
    phaseBankConflictWavefronts U W = 1 ∧
    checkPhaseVectorizedBankConflict gpu32BankProj gpu8SegProj M gpuWave64TransposedPhase = true ∧
    detF2 M = true := by
  have h : synthesizeXorSwizzle 5 3 8 6 gpu32BankProj gpu8SegProj gpuWave64TransposedPhase =
      gpuUpperTriSwiz8 := (f2RectEqB_eq_true_iff _ _).mp (by decide)
  dsimp only
  rw [h]
  exact ⟨wave64_wavefront_multiplicity_witness.1, by decide,
    wave64_wavefront_multiplicity_witness.2, phaseVec_wave64_xorSwizzled_accepted.2⟩


/-- All eight physical word bits are covered. The broadcast of lane bit 5
is legal and does not hide any collision between distinct word addresses. -/
theorem wave64_synthesized_safe :
    checkSafeSwizzledBankConflict gpu32BankProj gpu8SegProj
      (synthesizeXorSwizzle 5 3 8 6 gpu32BankProj gpu8SegProj gpuWave64TransposedPhase)
      gpuWave64TransposedPhase = true := by
  obtain ⟨_, _, _, phase, det⟩ := wave64_synthesized_swizzle
  exact (checkSafeSwizzledBankConflict_iff _ _ _ _).mpr ⟨det, by decide, phase⟩

/-- An arbitrary permutation cannot reuse a phase certificate for its
inverse. Here the forward read visits words 0 and 3, whereas the reverse
read visits words 0 and 2, both in bank 0. -/
theorem inverse_phase_conflict_witness :
    let B : F2Rect 1 2 := fun _ j => j.val == 0
    let S : F2Rect 1 2 := fun _ j => j.val == 1
    let A : F2Rect 2 1 := fun i _ => i.val == 0
    let M : F2Rect 2 2 := fun i j => i.val == 0 || j.val == 0
    let N : F2Rect 2 2 := fun i j => i.val == 1 || j.val == 1
    let phys := f2MatMul N A
    f2MatMul M N = f2Identity 2 ∧
    checkSafeSwizzledBankConflict B S M A = true ∧
    checkSafeSwizzledBankConflict B S N A = false ∧
    phaseBankConflictWavefronts (f2MatMul B phys) (f2MatMul (f2RectVStack B S) phys) = 2 := by
  intro B S A M N phys
  have inv : f2MatMul M N = f2Identity 2 := by
    unfold M N
    exact (f2RectEqB_eq_true_iff _ _).mp (by decide)
  refine ⟨inv, ?_, ?_, ?_⟩
  · apply (checkSafeSwizzledBankConflict_iff _ _ _ _).mpr
    exact ⟨detF2_of_left_inverse N M (f2MatMul_right_inv_of_left_inv inv),
      by unfold B S; decide, by unfold B S M A; decide⟩
  · unfold checkSafeSwizzledBankConflict
    rw [detF2_of_left_inverse M N inv]
    unfold B S N A
    decide
  · unfold phys B S N A
    decide

/-- Equation 1 uses a shared reduction coordinate r for both input tiles.
The accumulator address depends on p and q alone. -/
@[expose] def mfmaPlacement (p q : Fin 2) (r : Fin 4) (u v : Fin 32) (k : Fin 16) :
    (Fin 64 × Fin 64) × (Fin 64 × Fin 64) × (Fin 64 × Fin 64) :=
  let row : Fin 64 := ⟨32 * p.val + u.val, by omega⟩
  let col : Fin 64 := ⟨32 * q.val + v.val, by omega⟩
  let red : Fin 64 := ⟨16 * r.val + k.val, by omega⟩
  ((row, red), (col, red), (row, col))

theorem mfma_same_accumulator (p q : Fin 2) (r r' : Fin 4) (u v : Fin 32) (k k' : Fin 16) :
    (mfmaPlacement p q r u v k).2.2 = (mfmaPlacement p q r' u v k').2.2 := rfl

/-- Form the physical index via the actual intrinsic matrix before projecting
the owner and slot. The tile quotient selects sixteen AGPRs per owner. -/
@[expose] def mfmaAgprLocation (p q : Fin 2) (u v : Fin 32) : Nat × Nat :=
  let bits := fun (n : Nat) (i : Fin 5) => decide ((n / 2 ^ i.val) % 2 = 1)
  let localBits := f2VecConcat (bits v.val) (bits u.val)
  let phys := toNatBits (f2MatVec mfmaAgprIntrinsic localBits)
  tealMaterialize mfmaAgprTileSpec (16 * (2 * p.val + q.val)) phys

/-- Figure 8 starts at instruction-local (17,5) and derives both locations. -/
theorem mfma_fig8_location :
    (mfmaPlacement 1 1 0 17 5 0).2.2 = (49, 37) ∧
    mfmaAgprLocation 0 0 17 5 = (5, 9) ∧ mfmaAgprLocation 1 1 17 5 = (5, 57) := by
  decide

/-- The first phase needs a nonzero dependent bank row repaired. In the
second, three independent word bits exceed the one-bit bank capacity. -/
theorem xorSwizzle_capacity_witness :
    let B : F2Rect 2 3 := fun i j => decide (i.val = j.val)
    let S : F2Rect 1 3 := fun _ j => decide (j.val = 2)
    let A : F2Rect 3 2 := fun i j => decide ((i.val < 2 ∧ j.val = 0) ∨
      (i.val = 2 ∧ j.val = 1))
    checkXorSwizzleOptimal B S A = true ∧
    checkXorSwizzleOptimal (fun (_ : Fin 1) (j : Fin 3) => decide (j.val = 0))
      (fun (i : Fin 2) (j : Fin 3) => decide (j.val = i.val + 1)) (f2Identity 3) = true := by
  decide


end Aurora.Proof.TealLayout

end
