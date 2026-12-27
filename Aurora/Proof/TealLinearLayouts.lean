module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.JaggedLayout

/-!
# `Aurora.Proof.TealLinearLayouts` — $\mathbb{F}_2$ linear layouts and Teal instruction-centric lifting

Labeled distributed layouts over $\mathbb{F}_2$ (Zhou et al., `2505.23819`) and the lifting,
fusion and synchronization checks of Teal (Chandran et al., `2611.41077`), with no Mathlib and
no `Classical.choice` in `Type`-valued definitions.

1. **Layouts (`2505.23819` §§4–5, Appendix 9.2).**
   - `F2DistributedLayout` with labeled `Reg × Thr × Wrp × Blk` column blocks; thread broadcast
     detection; `isSurjectiveLayout` (Def. 4.5) with `isSurjectiveLayout_iff_surjective` and
     `isSurjectiveLayout_iff_rightInverse`.
   - Contiguity (§5.1 with Def. 4.10): `contiguityBits` requires the low address bits to be
     written by the low register bits alone, and `contiguity_address` proves the addresses of a
     thread's low registers are `2^u` consecutive, aligned words.
   - Bank conflicts (Lemma 9.4): `phaseBankConflictWavefronts`, the transaction split factor
     `bankSplitFactor`, and `vectorizedWavefronts_eq_split_iff`.
   - The RREF solver `f2SolveRect` is sound and complete (`f2SolveRect_isSome_iff`). The layout
     conversion `f2Convert` follows §5.4 Rule 1 column by column and Rule 2 elsewhere;
     `canLowerViaWarpShuffle_refl` holds for every layout, broadcasting ones included.
     `shuffleRounds` counts the rounds of Fig. 4.
   - Single-phase segment shear `synthesizeXorSwizzle` and the two-phase complement
     `twoPhaseComplement` / `checkTwoPhaseComplement` of Lemma 9.5 (soundness and optimality of
     the latter are proved in `AuroraSoundness.HankelAndLayoutMathlib`).

2. **Teal (`2611.41077` App. C–F).**
   - Bounds lifting `checkTealLiftInBounds` (Eq. 1) and Eq. 5 operand admission
     `tealOperandBase` (sound, complete, base read off one coordinate as in Alg. 1).
   - Chain fusion legality `checkChainFusionLegal` from operand access maps (Def. D.1/D.6): the
     producer of each read and the live intervals of recycled slots are derived (Alg. 3, Eq. 6);
     `checkChainFusionLegal_sound` states the obligations. Fig. 9's `d = 1` / `d = 2` outcome,
     reversed chains and in-interval overwrites are decided from the access maps alone.
   - Flight counters with publication tickets (App. C, Table 4): `waitRemain r` drains to
     `issued - r`, a read is authorized when no pending ticket writes its buffer, and
     `tokenAutomaton_read_safe` proves the reads complete in every in-order hardware run.
     Fig. 22's grouped and interleaved orders are both decided. A split-phase
     `mbarrier` (Table 5) is modelled separately.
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

/-- Check that row `i` of `M : F2Rect d c` is identically zero. -/
@[expose] def isZeroRow {d c : Nat} (M : F2Rect d c) (i : Fin d) : Bool :=
  (finRange c).all fun j => !(M i j)

/-- Address bit `j` is contiguous (`2505.23819` §5.1, read with Def. 4.10): register column `j`
is $e_j$, and logical row `j` is touched by register `j` alone. A thread, warp or block bit
in row `j` would flip that address bit per thread, so a vector access would not be contiguous. -/
@[expose] def isContiguousBit {r t w b d : Nat} (L : F2DistributedLayout r t w b d)
    (j : Nat) (hr : j < r) (hd : j < d) : Bool :=
  isUnitCol L.regCols ⟨j, hr⟩ &&
    (finRange r).all (fun c => L.regCols ⟨j, hd⟩ c == decide (c.val = j)) &&
    isZeroRow L.thrCols ⟨j, hd⟩ && isZeroRow L.wrpCols ⟨j, hd⟩ && isZeroRow L.blkCols ⟨j, hd⟩

/-- The largest `u` such that address bits `0 … u-1` are all contiguous: the low `u` register
bits are the low `u` address bits, and nothing else writes those bits (`2505.23819` §5.1). -/
@[expose] def contiguityBits {r t w b d : Nat} (L : F2DistributedLayout r t w b d) : Nat :=
  let rec go (rem cur : Nat) : Nat :=
    match rem with
    | 0 => cur
    | rem' + 1 =>
      if h : cur < r ∧ cur < d then
        if isContiguousBit L cur h.1 h.2 then
          go rem' (cur + 1)
        else
          cur
      else
        cur
  go r 0

/-- Coalesced vectorization width $2^u$ elements per thread (`2505.23819` §5.1). -/
@[expose] def contiguityWidth {r t w b d : Nat} (L : F2DistributedLayout r t w b d) : Nat :=
  2 ^ contiguityBits L

/-- Semantic content of a contiguous prefix of length `u`. -/
@[expose] def ContiguousPrefix {r t w b d : Nat} (L : F2DistributedLayout r t w b d) (u : Nat) : Prop :=
  ∀ (j : Nat) (hr : j < r) (hd : j < d), j < u →
    (∀ i : Fin d, L.regCols i ⟨j, hr⟩ = decide (i.val = j)) ∧
    (∀ c : Fin r, L.regCols ⟨j, hd⟩ c = decide (c.val = j)) ∧
    (∀ c : Fin t, L.thrCols ⟨j, hd⟩ c = false) ∧
    (∀ c : Fin w, L.wrpCols ⟨j, hd⟩ c = false) ∧
    (∀ c : Fin b, L.blkCols ⟨j, hd⟩ c = false)

private theorem isZeroRow_spec {d c : Nat} (M : F2Rect d c) (i : Fin d)
    (h : isZeroRow M i = true) (j : Fin c) : M i j = false := by
  have hj := (list_all_true_iff _ (finRange c)).mp h j (mem_finRange j)
  cases hM : M i j
  · rfl
  · rw [hM] at hj; cases hj

private theorem isContiguousBit_spec {r t w b d : Nat} (L : F2DistributedLayout r t w b d)
    (j : Nat) (hr : j < r) (hd : j < d) (h : isContiguousBit L j hr hd = true) :
    (∀ i : Fin d, L.regCols i ⟨j, hr⟩ = decide (i.val = j)) ∧
    (∀ c : Fin r, L.regCols ⟨j, hd⟩ c = decide (c.val = j)) ∧
    (∀ c : Fin t, L.thrCols ⟨j, hd⟩ c = false) ∧
    (∀ c : Fin w, L.wrpCols ⟨j, hd⟩ c = false) ∧
    (∀ c : Fin b, L.blkCols ⟨j, hd⟩ c = false) := by
  unfold isContiguousBit at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hCol, hRow⟩, hT⟩, hW⟩, hB⟩ := h
  refine ⟨fun i => ?_, fun c => ?_, isZeroRow_spec _ _ hT, isZeroRow_spec _ _ hW,
    isZeroRow_spec _ _ hB⟩
  · exact beq_iff_eq.mp ((list_all_true_iff _ (finRange d)).mp hCol i (mem_finRange i))
  · exact beq_iff_eq.mp ((list_all_true_iff _ (finRange r)).mp hRow c (mem_finRange c))

private theorem contiguityBits_go_spec {r t w b d : Nat} (L : F2DistributedLayout r t w b d) :
    (rem cur : Nat) → cur ≤ r → cur ≤ d → ContiguousPrefix L cur →
      let u := contiguityBits.go L rem cur
      u ≤ r ∧ u ≤ d ∧ ContiguousPrefix L u
  | 0, cur, hCr, hCd, hPrev => ⟨hCr, hCd, hPrev⟩
  | rem' + 1, cur, hCr, hCd, hPrev => by
    dsimp only
    unfold contiguityBits.go
    by_cases h : cur < r ∧ cur < d
    · rw [dite_eq_left h]
      cases hBit : isContiguousBit L cur h.1 h.2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hCr, hCd, hPrev⟩
      | true =>
        simp only [↓reduceIte]
        apply contiguityBits_go_spec L rem' (cur + 1) (Nat.succ_le_of_lt h.1) (Nat.succ_le_of_lt h.2)
        intro j hr hd hj
        if hjEq : j = cur then
          subst hjEq
          exact isContiguousBit_spec L j hr hd hBit
        else
          exact hPrev j hr hd (by omega)
    · rw [dite_eq_right h]
      exact ⟨hCr, hCd, hPrev⟩

/-- **Contiguity soundness (`contiguityBits_spec`):** the computed prefix stays inside both the
register and logical dimensions and is contiguous in the sense of `ContiguousPrefix`. -/
theorem contiguityBits_spec {r t w b d : Nat} (L : F2DistributedLayout r t w b d) :
    contiguityBits L ≤ r ∧ contiguityBits L ≤ d ∧ ContiguousPrefix L (contiguityBits L) :=
  contiguityBits_go_spec L r 0 (Nat.zero_le r) (Nat.zero_le d)
    (fun _ _ _ h => absurd h (Nat.not_lt_zero _))

/-- Maximality matters for vectorization. Any prefix satisfying the row
and column conditions inside both dimensions survives the scan. -/
theorem contiguityBits_maximal {r t w b d : Nat} (L : F2DistributedLayout r t w b d)
    (u : Nat) (hr : u ≤ r) (hd : u ≤ d) (ok : ContiguousPrefix L u) :
    u ≤ contiguityBits L := by
  suffices go : ∀ rem cur, u ≤ cur + rem → u ≤ contiguityBits.go L rem cur by
    exact go r 0 (by omega)
  intro rem
  induction rem with
  | zero => intro cur h; exact h
  | succ rem ih =>
    intro cur bound
    rw [contiguityBits.go]
    split
    · rename_i inside
      split
      · exact ih _ (by omega)
      · rename_i failed
        apply Nat.le_of_not_lt
        intro lt
        obtain ⟨col,row,thr,wrp,blk⟩ := ok cur inside.1 inside.2 lt
        apply failed
        simp only [isContiguousBit, isUnitCol, isZeroRow, Bool.and_eq_true,
          List.all_eq_true, beq_iff_eq, Bool.not_eq_true']
        exact ⟨⟨⟨⟨fun i _ => col i, fun j _ => row j⟩, fun j _ => thr j⟩,
          fun j _ => wrp j⟩, fun j _ => blk j⟩
    · omega

private theorem finSum_gf2_allFalse : {n : Nat} → finSum gf2RingModel (fun _ : Fin n => false) = false
  | 0 => rfl
  | n + 1 => by
    change xor false (finSum gf2RingModel (fun _ : Fin n => false)) = false
    rw [finSum_gf2_allFalse]
    rfl

/-- A sum over $\mathbb{F}_2$ with a single possibly-nonzero term equals that term. -/
theorem finSum_gf2_single : {n : Nat} → (f : Fin n → Bool) → (c : Fin n) →
    (∀ j : Fin n, j ≠ c → f j = false) → finSum gf2RingModel f = f c
  | 0, _, c, _ => Fin.elim0 c
  | n + 1, f, c, h => by
    change xor (f ⟨0, Nat.zero_lt_succ n⟩) (finSum gf2RingModel (tailFin f)) = f c
    by_cases hc : c.val = 0
    · have hTail : tailFin f = fun _ => false := funext fun j =>
        h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Fin.ne_of_val_ne (show j.val + 1 ≠ c.val by omega))
      rw [hTail, finSum_gf2_allFalse, Bool.xor_false]
      exact congrArg f (Fin.ext hc.symm)
    · have hHead : f ⟨0, Nat.zero_lt_succ n⟩ = false :=
        h _ (Fin.ne_of_val_ne (show 0 ≠ c.val from fun he => hc he.symm))
      have hc1 : c.val - 1 < n := by have := c.isLt; omega
      rw [hHead, Bool.false_xor,
        finSum_gf2_single (tailFin f) ⟨c.val - 1, hc1⟩ (fun j hj => h _ (Fin.ne_of_val_ne
          (show j.val + 1 ≠ c.val from fun he => hj (Fin.ext (show j.val = c.val - 1 by omega)))))]
      exact congrArg f (Fin.ext (show c.val - 1 + 1 = c.val by omega))

/-- Zero the low `u` register bits, keeping the others. -/
@[expose] def clearLowBits {r : Nat} (u : Nat) (v : Fin r → Bool) : Fin r → Bool :=
  fun j => if j.val < u then false else v j

private theorem toNatBits_split : {d : Nat} → (u : Nat) → (hu : u ≤ d) → (x y : Fin d → Bool) →
    (∀ i : Fin d, u ≤ i.val → x i = y i) → (∀ i : Fin d, i.val < u → y i = false) →
    toNatBits x = toNatBits y + toNatBits (fun i : Fin u => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hu⟩) ∧
      2 ^ u ∣ toNatBits y
  | 0, 0, _, _, _, _, _ => ⟨rfl, by rw [Nat.pow_zero]; exact Nat.one_dvd _⟩
  | 0, _ + 1, hu, _, _, _, _ => absurd hu (by omega)
  | d + 1, 0, _, x, y, hxy, _ => by
    have hEq : x = y := funext fun i => hxy i (Nat.zero_le _)
    subst hEq
    exact ⟨rfl, by rw [Nat.pow_zero]; exact Nat.one_dvd _⟩
  | d + 1, u + 1, hu, x, y, hxy, hy => by
    have ih := toNatBits_split u (Nat.le_of_succ_le_succ hu) (tailFin x) (tailFin y)
      (fun i hi => hxy ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (Nat.succ_le_succ hi))
      (fun i hi => hy ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (Nat.succ_lt_succ hi))
    have hy0 : y ⟨0, Nat.zero_lt_succ d⟩ = false := hy ⟨0, Nat.zero_lt_succ d⟩ (Nat.zero_lt_succ u)
    have ex : toNatBits x =
        (if x ⟨0, Nat.zero_lt_succ d⟩ then 1 else 0) + 2 * toNatBits (tailFin x) := rfl
    have ey : toNatBits y = (if y ⟨0, Nat.zero_lt_succ d⟩ then 1 else 0) + 2 * toNatBits (tailFin y) :=
      rfl
    have el : toNatBits (fun i : Fin (u + 1) => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hu⟩) =
        (if x ⟨0, Nat.zero_lt_succ d⟩ then 1 else 0) +
          2 * toNatBits (fun i : Fin u =>
            tailFin x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le_succ hu)⟩) := rfl
    rw [ex, ey, el, ih.1, hy0]
    refine ⟨?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ u) 2]
      exact Nat.mul_dvd_mul_left 2 ih.2

private theorem f2MatVec_unitRow {d c : Nat} (M : F2Rect d c) (i : Fin d) (j : Fin c)
    (hRow : ∀ k : Fin c, M i k = decide (k = j)) (v : Fin c → Bool) :
    f2MatVec M v i = v j := by
  show finSum gf2RingModel (fun k => M i k && v k) = v j
  rw [finSum_gf2_single (fun k => M i k && v k) j (fun k hk => by
    show (M i k && v k) = false
    rw [hRow k, decide_eq_false hk, Bool.false_and])]
  show (M i j && v j) = v j
  rw [hRow j, decide_eq_true rfl, Bool.true_and]

private theorem f2MatVec_zeroRow {d c : Nat} (M : F2Rect d c) (i : Fin d)
    (hRow : ∀ k : Fin c, M i k = false) (v : Fin c → Bool) : f2MatVec M v i = false := by
  show finSum gf2RingModel (fun k => M i k && v k) = false
  rw [show (fun k => M i k && v k) = fun _ => false from funext fun k => by rw [hRow k, Bool.false_and]]
  exact finSum_gf2_allFalse

private theorem f2MatVec_congr_row {d c : Nat} (M : F2Rect d c) (i : Fin d) (v v' : Fin c → Bool)
    (h : ∀ k : Fin c, M i k = true → v k = v' k) : f2MatVec M v i = f2MatVec M v' i := by
  show finSum gf2RingModel (fun k => M i k && v k) = finSum gf2RingModel (fun k => M i k && v' k)
  exact congrArg _ (funext fun k => by
    cases hM : M i k
    · rfl
    · rw [h k hM])

private theorem contiguity_address_of_prefix {r t w b d : Nat} (L : F2DistributedLayout r t w b d)
    (u : Nat) (hur : u ≤ r) (hud : u ≤ d) (hPre : ContiguousPrefix L u)
    (vReg : Fin r → Bool) (vThr : Fin t → Bool) (vWrp : Fin w → Bool) (vBlk : Fin b → Bool) :
    2 ^ u ∣ toNatBits (L.apply (clearLowBits u vReg) vThr vWrp vBlk) ∧
      toNatBits (L.apply vReg vThr vWrp vBlk) =
        toNatBits (L.apply (clearLowBits u vReg) vThr vWrp vBlk) +
          toNatBits (fun i : Fin u => vReg ⟨i.val, Nat.lt_of_lt_of_le i.isLt hur⟩) := by
  have low : ∀ (v : Fin r → Bool) (i : Fin d) (hi : i.val < u),
      L.apply v vThr vWrp vBlk i = v ⟨i.val, Nat.lt_of_lt_of_le hi hur⟩ := by
    intro v i hi
    obtain ⟨_, hRow, hT, hW, hB⟩ := hPre i.val (Nat.lt_of_lt_of_le hi hur) i.isLt hi
    unfold F2DistributedLayout.apply
    rw [f2MatVec_unitRow L.regCols i ⟨i.val, Nat.lt_of_lt_of_le hi hur⟩
        (fun k => (hRow k).trans (decide_eq_decide.mpr ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩)),
      f2MatVec_zeroRow L.thrCols i hT, f2MatVec_zeroRow L.wrpCols i hW,
      f2MatVec_zeroRow L.blkCols i hB]
    simp only [Bool.xor_false]
  have high : ∀ i : Fin d, u ≤ i.val →
      L.apply vReg vThr vWrp vBlk i = L.apply (clearLowBits u vReg) vThr vWrp vBlk i := by
    intro i hi
    unfold F2DistributedLayout.apply
    rw [f2MatVec_congr_row L.regCols i vReg (clearLowBits u vReg) (fun k hk => by
      unfold clearLowBits
      by_cases hk' : k.val < u
      · obtain ⟨hCol, _⟩ := hPre k.val k.isLt (Nat.lt_of_lt_of_le hk' hud) hk'
        have hik : decide (i.val = k.val) = true := (hCol i).symm.trans hk
        have := of_decide_eq_true hik
        omega
      · rw [ite_eq_right hk'])]
  have split := toNatBits_split u hud (L.apply vReg vThr vWrp vBlk)
    (L.apply (clearLowBits u vReg) vThr vWrp vBlk) high
    (fun i hi => by
      rw [low _ i hi]
      unfold clearLowBits
      exact ite_eq_left hi)
  refine ⟨split.2, split.1.trans ?_⟩
  congr 1
  exact congrArg toNatBits (funext fun i => low vReg ⟨i.val, Nat.lt_of_lt_of_le i.isLt hud⟩ i.isLt)

/-- **Arithmetic address contiguity (`contiguity_address`, `2505.23819` §5.1).** Write
`u = contiguityBits L`. For every hardware coordinate, the address is a multiple of $2^u$
(the address with the low `u` register bits cleared) plus the value of those register bits.
So the $2^u$ elements a thread holds in its low registers are $2^u$ consecutive, aligned
addresses, whatever the thread, warp and block. -/
theorem contiguity_address {r t w b d : Nat} (L : F2DistributedLayout r t w b d)
    (vReg : Fin r → Bool) (vThr : Fin t → Bool) (vWrp : Fin w → Bool) (vBlk : Fin b → Bool) :
    2 ^ contiguityBits L ∣
        toNatBits (L.apply (clearLowBits (contiguityBits L) vReg) vThr vWrp vBlk) ∧
      toNatBits (L.apply vReg vThr vWrp vBlk) =
        toNatBits (L.apply (clearLowBits (contiguityBits L) vReg) vThr vWrp vBlk) +
          toNatBits (fun i : Fin (contiguityBits L) =>
            vReg ⟨i.val, Nat.lt_of_lt_of_le i.isLt (contiguityBits_spec L).1⟩) :=
  contiguity_address_of_prefix L _ (contiguityBits_spec L).1 (contiguityBits_spec L).2.1
    (contiguityBits_spec L).2.2 vReg vThr vWrp vBlk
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

/-- Lemma 9.4's transaction split factor. A vector of $2^v$ elements of `byteWidth` bytes
covers $n = 2^v \cdot \mathrm{byteWidth} / 4$ four-byte banks, and the access is issued as `n`
bank-wide transactions. Below one bank ($2^v \cdot \mathrm{byteWidth} < 4$) the lemma gives only
a lower bound, and one transaction is counted. -/
@[expose] def bankSplitFactor (v byteWidth : Nat) : Nat :=
  max 1 (2 ^ v * byteWidth / 4)

/-- Wavefronts of a vectorized phase (`2505.23819` Lemma 9.4): $n \cdot c$ with `n` the split
factor and $c = 2^{\mathrm{rank}(W) - \mathrm{rank}(U)}$ the conflict multiplicity. -/
@[expose] def vectorizedWavefronts {b s m : Nat} (v byteWidth : Nat)
    (U : F2Rect b m) (W : F2Rect (b + s) m) : Nat :=
  bankSplitFactor v byteWidth * phaseBankConflictWavefronts U W

theorem bankSplitFactor_pos (v byteWidth : Nat) : 0 < bankSplitFactor v byteWidth :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)

theorem bankSplitFactor_exact (v byteWidth : Nat) (h : 4 ≤ 2 ^ v * byteWidth) :
    bankSplitFactor v byteWidth = 2 ^ v * byteWidth / 4 :=
  Nat.max_eq_right ((Nat.le_div_iff_mul_le (by decide)).mpr (by rw [Nat.one_mul]; exact h))

/-- **Lemma 9.4 with vectorization (`vectorizedWavefronts_eq_split_iff`):** a vectorized phase
takes the minimum `n` wavefronts exactly when the bank map is conflict-free. Otherwise it takes
`n · 2^k` with `k > 0`. -/
theorem vectorizedWavefronts_eq_split_iff {b s k m : Nat}
    (bankProj : F2Rect b k) (segProj : F2Rect s k)
    (swizInv : F2Rect k k) (vecPhase : F2Rect k m) (v byteWidth : Nat) :
    let phys := f2MatMul swizInv vecPhase
    vectorizedWavefronts v byteWidth (f2MatMul bankProj phys)
        (f2MatMul (f2RectVStack bankProj segProj) phys) = bankSplitFactor v byteWidth ↔
      checkPhaseVectorizedBankConflict bankProj segProj swizInv vecPhase = true := by
  dsimp only
  have hw := wavefronts_eq_one_iff_conflictFree bankProj segProj swizInv vecPhase
  dsimp only at hw
  rw [← hw]
  unfold vectorizedWavefronts
  constructor
  · intro h
    exact Nat.eq_of_mul_eq_mul_left (bankSplitFactor_pos v byteWidth) (h.trans (Nat.mul_one _).symm)
  · intro h
    rw [h, Nat.mul_one]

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

/-- One reduction step: cancel the pivot of entry `e` from the current augmented row. -/
@[expose] def rrefReduceStep (cur : List Bool × List Bool) (e : Nat × List Bool × List Bool) :
    List Bool × List Bool :=
  if listGetBool cur.1 e.1 then (xorBoolList cur.1 e.2.1, xorBoolList cur.2 e.2.2) else cur

/-- Reduce an augmented row `(bRow, aRow)` against an RREF basis `List (Nat × List Bool × List Bool)`. -/
@[expose] def f2RrefReduceAug (basis : List (Nat × List Bool × List Bool))
    (bRow aRow : List Bool) : List Bool × List Bool :=
  basis.foldl rrefReduceStep (bRow, aRow)

/-- Upward elimination of a new pivot `q` from an existing basis entry. -/
@[expose] def rrefElim (q : Nat) (redB redA : List Bool) (e : Nat × List Bool × List Bool) :
    Nat × List Bool × List Bool :=
  if listGetBool e.2.1 q then (e.1, xorBoolList e.2.1 redB, xorBoolList e.2.2 redA) else e

/-- Insert one augmented row `(bRow, aRow)` into an RREF basis, performing upward elimination
so every existing pivot row becomes `false` in the new pivot column `q`. -/
@[expose] def f2RrefInsertAug (m n : Nat) (basis : List (Nat × List Bool × List Bool))
    (bRow aRow : List Bool) : List (Nat × List Bool × List Bool) :=
  let red := f2RrefReduceAug basis (normBoolRow m bRow) (normBoolRow n aRow)
  match firstTrueIdx red.1 with
  | none => basis
  | some q => (q, red.1, red.2) :: basis.map (rrefElim q red.1 red.2)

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
(`2505.23819` §5.4 Rule 2, minimum weight for Def. 4.10 layouts). -/
@[expose] def f2SolveRectRaw {d m n : Nat} (B : F2Rect d m) (A : F2Rect d n) : F2Rect m n :=
  f2Solution (f2SolveRows B A)

/-- **Constructive rectangular $\mathbb{F}_2$ solver (`f2SolveRect`, `2505.23819` Def. 4.5 & §5.4):**
the slack-zero RREF solution of $B X = A$, returned only after checking `B * X = A`. -/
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

/-! #### Completeness of the RREF solver

The basis kept by `f2SolveRows` is in reduced row echelon form: each entry has a pivot column
where it is `1`, and every other entry is `0` there. Every input row is a consequence of the
basis rows: a matrix satisfying the basis rows satisfies the input row. When `B X = A` has
some solution `Y`, a row reducing to zero on the `B` side must also be zero on the `A` side,
since `Y` satisfies it. The slack-zero matrix satisfies each basis row exactly at its pivot. -/

private theorem lgb_xor : (a b : List Bool) → (j : Nat) →
    listGetBool (xorBoolList a b) j = xor (listGetBool a j) (listGetBool b j)
  | [], b, j => by
    show listGetBool b j = xor false (listGetBool b j)
    rw [Bool.false_xor]
  | _ :: _, [], j => by
    show listGetBool _ j = xor _ false
    rw [Bool.xor_false]
    rfl
  | _ :: _, _ :: _, 0 => rfl
  | _ :: xs, _ :: ys, j + 1 => lgb_xor xs ys j

private theorem lgb_nil (j : Nat) : listGetBool [] j = false := by cases j <;> rfl

private theorem lgb_norm : (m : Nat) → (r : List Bool) → (j : Nat) →
    listGetBool (normBoolRow m r) j = (decide (j < m) && listGetBool r j)
  | 0, r, j => by
    show listGetBool [] j = _
    rw [lgb_nil, decide_eq_false (Nat.not_lt_zero j), Bool.false_and]
  | c + 1, [], 0 => by
    show false = (decide (0 < c + 1) && false)
    rw [Bool.and_false]
  | c + 1, [], j + 1 => by
    show listGetBool (normBoolRow c []) j = (decide (j + 1 < c + 1) && listGetBool [] (j + 1))
    rw [lgb_norm c [] j, lgb_nil, lgb_nil, Bool.and_false, Bool.and_false]
  | c + 1, b :: bs, 0 => by
    show b = (decide (0 < c + 1) && b)
    rw [decide_eq_true (Nat.zero_lt_succ c), Bool.true_and]
  | c + 1, b :: bs, j + 1 => by
    show listGetBool (normBoolRow c bs) j = (decide (j + 1 < c + 1) && listGetBool bs j)
    rw [lgb_norm c bs j]
    congr 1

private theorem ftiAux_none : (idx : Nat) → (r : List Bool) → firstTrueIdxAux idx r = none →
    ∀ j, listGetBool r j = false
  | _, [], _, j => lgb_nil j
  | _, true :: _, h, _ => by cases h
  | _, false :: _, _, 0 => rfl
  | idx, false :: rest, h, j + 1 => ftiAux_none (idx + 1) rest h j

private theorem ftiAux_some : (idx : Nat) → (r : List Bool) → (q : Nat) →
    firstTrueIdxAux idx r = some q → idx ≤ q ∧ listGetBool r (q - idx) = true
  | _, [], _, h => by cases h
  | idx, true :: _, q, h => by
    cases h
    exact ⟨Nat.le_refl _, by rw [Nat.sub_self]; rfl⟩
  | idx, false :: rest, q, h => by
    obtain ⟨h1, h2⟩ := ftiAux_some (idx + 1) rest q h
    refine ⟨Nat.le_of_succ_le h1, ?_⟩
    rw [show q - idx = (q - (idx + 1)) + 1 by omega]
    exact h2

private theorem lgb_map_finRange : (m : Nat) → (f : Fin m → Bool) → (j : Fin m) →
    listGetBool ((finRange m).map f) j.val = f j
  | 0, _, j => Fin.elim0 j
  | m + 1, f, ⟨0, _⟩ => rfl
  | m + 1, f, ⟨j + 1, hj⟩ => by
    show listGetBool (((finRange m).map fun i => (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m + 1))).map f) j = _
    rw [List.map_map]
    exact lgb_map_finRange m _ ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- `X` satisfies the augmented row `(rb, ra)`: `rb · X = ra` in every right-hand column. -/
private def SatRow {m n : Nat} (X : F2Rect m n) (rb ra : Nat → Bool) : Prop :=
  ∀ k : Fin n, finSum gf2RingModel (fun j : Fin m => rb j.val && X j k) = ra k.val

private theorem satRow_xor {m n : Nat} (X : F2Rect m n) {f g f' g' : Nat → Bool}
    (h : SatRow X f g) (h' : SatRow X f' g') :
    SatRow X (fun j => xor (f j) (f' j)) (fun k => xor (g k) (g' k)) := by
  intro k
  show finSum gf2RingModel (fun j : Fin m => xor (f j.val) (f' j.val) && X j k) = xor (g k.val) (g' k.val)
  rw [← h k, ← h' k]
  have hd : (fun j : Fin m => xor (f j.val) (f' j.val) && X j k) =
      fun j => gf2RingModel.add (f j.val && X j k) (f' j.val && X j k) := by
    funext j
    exact gf2RingModel.right_distrib _ _ _
  rw [hd]
  exact finSum_add gf2RingModel _ _

private theorem satRow_cancel {m n : Nat} (X : F2Rect m n) {f g f' g' : Nat → Bool}
    (h' : SatRow X f' g') (h : SatRow X (fun j => xor (f j) (f' j)) (fun k => xor (g k) (g' k))) :
    SatRow X f g := by
  have hx := satRow_xor X h h'
  have e1 : (fun j => xor (xor (f j) (f' j)) (f' j)) = f := funext fun j => by
    cases f j <;> cases f' j <;> rfl
  have e2 : (fun k => xor (xor (g k) (g' k)) (g' k)) = g := funext fun k => by
    cases g k <;> cases g' k <;> rfl
  rw [e1, e2] at hx
  exact hx

private theorem satRow_congr {m n : Nat} (X : F2Rect m n) {f g f' g' : Nat → Bool}
    (hf : ∀ j, j < m → f j = f' j) (hg : ∀ k, k < n → g k = g' k) :
    SatRow X f g ↔ SatRow X f' g' := by
  constructor <;> intro h k
  · rw [← hg k.val k.isLt, ← h k]
    exact congrArg _ (funext fun j => by rw [hf j.val j.isLt])
  · rw [hg k.val k.isLt, ← h k]
    exact congrArg _ (funext fun j => by rw [hf j.val j.isLt])

private theorem satRow_zero {m n : Nat} (X : F2Rect m n) {f g : Nat → Bool}
    (hf : ∀ j, j < m → f j = false) (hg : ∀ k, k < n → g k = false) : SatRow X f g := by
  intro k
  rw [hg k.val k.isLt]
  rw [show (fun j : Fin m => f j.val && X j k) = fun _ => false from
    funext fun j => by rw [hf j.val j.isLt, Bool.false_and]]
  exact finSum_gf2_allFalse

private abbrev RrefEntry := Nat × List Bool × List Bool

/-- Two basis entries have distinct pivots and each is zero at the other's pivot. -/
private def RrefApart (e e' : RrefEntry) : Prop :=
  e.1 ≠ e'.1 ∧ listGetBool e.2.1 e'.1 = false ∧ listGetBool e'.2.1 e.1 = false

/-- Reduced row echelon form of an augmented basis over `m` unknowns. -/
private def RrefInv (m : Nat) (bas : List RrefEntry) : Prop :=
  (∀ e ∈ bas, e.1 < m ∧ listGetBool e.2.1 e.1 = true ∧ ∀ j, m ≤ j → listGetBool e.2.1 j = false) ∧
    bas.Pairwise RrefApart

private def SatAll {m n : Nat} (X : F2Rect m n) (bas : List RrefEntry) : Prop :=
  ∀ e ∈ bas, SatRow X (listGetBool e.2.1) (listGetBool e.2.2)

private theorem rrefApart_of_mem {l : List RrefEntry} (hp : l.Pairwise RrefApart) :
    ∀ {a b : RrefEntry}, a ∈ l → b ∈ l → a.1 ≠ b.1 → RrefApart a b := by
  induction l with
  | nil => intro _ _ ha; cases ha
  | cons x xs ih =>
    intro a b ha hb hne
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · exact hp.1 b hb'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨h1, h2, h3⟩ := hp.1 a ha'
        exact ⟨fun h => h1 h.symm, h3, h2⟩
      · exact ih hp.2 ha' hb' hne

private theorem satRow_zeroB {m n : Nat} (X : F2Rect m n) {f g : Nat → Bool}
    (hs : SatRow X f g) (hf : ∀ j, j < m → f j = false) : ∀ k, k < n → g k = false := by
  intro k hk
  have h := hs ⟨k, hk⟩
  rw [show (fun j : Fin m => f j.val && X j ⟨k, hk⟩) = fun _ => false from
    funext fun j => by rw [hf j.val j.isLt, Bool.false_and], finSum_gf2_allFalse] at h
  exact h.symm

private theorem lgb_xor_fun (a b : List Bool) :
    listGetBool (xorBoolList a b) = fun j => xor (listGetBool a j) (listGetBool b j) :=
  funext (lgb_xor a b)

/-- Folding the reduction over basis entries keeps satisfaction equivalent for any `X`
satisfying those entries. -/
private theorem reduce_sat {m n : Nat} (X : F2Rect m n) : (l : List RrefEntry) →
    (cur : List Bool × List Bool) → SatAll X l →
    (SatRow X (listGetBool cur.1) (listGetBool cur.2) ↔
      SatRow X (listGetBool (l.foldl rrefReduceStep cur).1)
        (listGetBool (l.foldl rrefReduceStep cur).2))
  | [], _, _ => Iff.rfl
  | e :: rest, cur, hAll => by
    have hRest : SatAll X rest := fun e he => hAll e (.tail _ he)
    have hHead : SatRow X (listGetBool e.2.1) (listGetBool e.2.2) := hAll _ (.head _)
    rw [List.foldl_cons]
    refine Iff.trans ?_ (reduce_sat X rest (rrefReduceStep cur e) hRest)
    unfold rrefReduceStep
    split
    · dsimp only
      rw [lgb_xor_fun, lgb_xor_fun]
      exact ⟨fun h => satRow_xor X h hHead, fun h => satRow_cancel X hHead h⟩
    · exact Iff.rfl

/-- A position where every folded entry is zero is never changed by the reduction. -/
private theorem reduce_keep (j : Nat) : (l : List RrefEntry) → (cur : List Bool × List Bool) →
    (∀ e ∈ l, listGetBool e.2.1 j = false) →
    listGetBool (l.foldl rrefReduceStep cur).1 j = listGetBool cur.1 j
  | [], _, _ => rfl
  | e :: rest, cur, h => by
    rw [List.foldl_cons, reduce_keep j rest _ (fun e he => h e (.tail _ he))]
    unfold rrefReduceStep
    split
    · dsimp only
      rw [lgb_xor, h e (.head _), Bool.xor_false]
    · rfl

/-- After reducing against an RREF list, the row is zero at every pivot of the list. -/
private theorem reduce_zero_at_pivots : (l : List RrefEntry) → (cur : List Bool × List Bool) →
    (∀ e ∈ l, listGetBool e.2.1 e.1 = true) → l.Pairwise RrefApart →
    ∀ e ∈ l, listGetBool (l.foldl rrefReduceStep cur).1 e.1 = false
  | [], _, _, _, e, he => by cases he
  | e0 :: rest, cur, hPiv, hPw, e, he => by
    rw [List.pairwise_cons] at hPw
    rw [List.foldl_cons]
    rcases List.mem_cons.mp he with rfl | he'
    · rw [reduce_keep _ rest _ (fun e' he' => (hPw.1 e' he').2.2)]
      unfold rrefReduceStep
      split
      · next hc =>
        dsimp only
        rw [lgb_xor, hc, hPiv _ (.head _)]
        rfl
      · next hc => exact Bool.eq_false_iff.mpr hc
    · exact reduce_zero_at_pivots rest _ (fun e he => hPiv e (.tail _ he)) hPw.2 e he'

/-- Reduction keeps all bits at or beyond `m` zero. -/
private theorem reduce_high_zero (m : Nat) : (l : List RrefEntry) → (cur : List Bool × List Bool) →
    (∀ e ∈ l, ∀ j, m ≤ j → listGetBool e.2.1 j = false) →
    (∀ j, m ≤ j → listGetBool cur.1 j = false) →
    ∀ j, m ≤ j → listGetBool (l.foldl rrefReduceStep cur).1 j = false
  | [], _, _, hc => hc
  | e :: rest, cur, hl, hc => by
    rw [List.foldl_cons]
    refine reduce_high_zero m rest _ (fun e he => hl e (.tail _ he)) ?_
    intro j hj
    unfold rrefReduceStep
    split
    · dsimp only
      rw [lgb_xor, hc j hj, hl _ (.head _) j hj]
      rfl
    · exact hc j hj

private theorem rrefElim_piv (q : Nat) (redB redA : List Bool) (e : RrefEntry) :
    (rrefElim q redB redA e).1 = e.1 := by
  unfold rrefElim
  split <;> rfl

private theorem rrefElim_row (q : Nat) (redB redA : List Bool) (e : RrefEntry) (j : Nat) :
    listGetBool (rrefElim q redB redA e).2.1 j =
      xor (listGetBool e.2.1 j) (listGetBool e.2.1 q && listGetBool redB j) := by
  unfold rrefElim
  split
  · next h =>
    dsimp only
    rw [lgb_xor, h, Bool.true_and]
  · next h =>
    rw [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.xor_false]

/-- An entry is a consequence of its eliminated version and the reduced row, and conversely. -/
private theorem rrefElim_sat {m n : Nat} (X : F2Rect m n) (q : Nat) (redB redA : List Bool)
    (e : RrefEntry) (hRed : SatRow X (listGetBool redB) (listGetBool redA)) :
    SatRow X (listGetBool (rrefElim q redB redA e).2.1) (listGetBool (rrefElim q redB redA e).2.2) ↔
      SatRow X (listGetBool e.2.1) (listGetBool e.2.2) := by
  unfold rrefElim
  split
  · dsimp only
    rw [lgb_xor_fun, lgb_xor_fun]
    exact ⟨fun h => satRow_cancel X hRed h, fun h => satRow_xor X h hRed⟩
  · exact Iff.rfl

/-- One insertion step keeps RREF, and the new basis implies both the old basis and the
inserted row. Any solution `Y` of the inserted row and the old basis solves the new basis. -/
private theorem insert_step {m n : Nat} (Y : F2Rect m n) (bas : List RrefEntry)
    (br ar : List Bool) (hInv : RrefInv m bas) (hY : SatAll Y bas)
    (hYr : SatRow Y (listGetBool br) (listGetBool ar)) :
    RrefInv m (f2RrefInsertAug m n bas br ar) ∧
      (∀ X : F2Rect m n, SatAll X (f2RrefInsertAug m n bas br ar) →
        SatAll X bas ∧ SatRow X (listGetBool br) (listGetBool ar)) ∧
      SatAll Y (f2RrefInsertAug m n bas br ar) := by
  have rowEq : ∀ X : F2Rect m n, SatRow X (listGetBool (normBoolRow m br))
      (listGetBool (normBoolRow n ar)) ↔ SatRow X (listGetBool br) (listGetBool ar) := fun X =>
    satRow_congr X (fun j hj => by rw [lgb_norm, decide_eq_true hj, Bool.true_and])
      (fun k hk => by rw [lgb_norm, decide_eq_true hk, Bool.true_and])
  obtain ⟨hEnt, hPw⟩ := hInv
  unfold f2RrefInsertAug
  dsimp only
  generalize hred : f2RrefReduceAug bas (normBoolRow m br) (normBoolRow n ar) = red
  have hSatRed : ∀ X : F2Rect m n, SatAll X bas →
      (SatRow X (listGetBool br) (listGetBool ar) ↔
        SatRow X (listGetBool red.1) (listGetBool red.2)) := by
    intro X hX
    rw [← rowEq X, ← hred]
    exact reduce_sat X bas (normBoolRow m br, normBoolRow n ar) hX
  have hYred := (hSatRed Y hY).mp hYr
  have hZeroPiv : ∀ e ∈ bas, listGetBool red.1 e.1 = false := by
    rw [← hred]
    exact reduce_zero_at_pivots bas _ (fun e he => (hEnt e he).2.1) hPw
  have hHigh : ∀ j, m ≤ j → listGetBool red.1 j = false := by
    rw [← hred]
    exact reduce_high_zero m bas _ (fun e he => (hEnt e he).2.2) (fun j hj => by
      show listGetBool (normBoolRow m br) j = false
      rw [lgb_norm, decide_eq_false (Nat.not_lt.mpr hj), Bool.false_and])
  cases hq : firstTrueIdx red.1 with
  | none =>
    dsimp only
    have hBz : ∀ j, listGetBool red.1 j = false := ftiAux_none 0 red.1 hq
    have hAz := satRow_zeroB Y hYred (fun j _ => hBz j)
    exact ⟨⟨hEnt, hPw⟩, fun X hX => ⟨hX, (hSatRed X hX).mpr
      (satRow_zero X (fun j _ => hBz j) hAz)⟩, hY⟩
  | some q =>
    dsimp only
    obtain ⟨_, hqTrue⟩ := ftiAux_some 0 red.1 q hq
    rw [Nat.sub_zero] at hqTrue
    have hqm : q < m := Nat.lt_of_not_le fun h => by rw [hHigh q h] at hqTrue; cases hqTrue
    have hqNotPiv : ∀ e ∈ bas, e.1 ≠ q := fun e he hEq => by
      rw [← hEq, hZeroPiv e he] at hqTrue; cases hqTrue
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨hqm, hqTrue, hHigh⟩
      · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he'
        obtain ⟨hlt, hpiv, hhi⟩ := hEnt e0 he0
        refine ⟨by rw [rrefElim_piv]; exact hlt, ?_, fun j hj => ?_⟩
        · rw [rrefElim_piv, rrefElim_row, hpiv, hZeroPiv e0 he0, Bool.and_false, Bool.xor_false]
        · rw [rrefElim_row, hhi j hj, hHigh j hj, Bool.and_false, Bool.xor_false]
    · rw [List.pairwise_cons]
      refine ⟨fun e he => ?_, ?_⟩
      · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
        refine ⟨by rw [rrefElim_piv]; exact (hqNotPiv e0 he0).symm, ?_, ?_⟩
        · show listGetBool red.1 (rrefElim q red.1 red.2 e0).1 = false
          rw [rrefElim_piv]
          exact hZeroPiv e0 he0
        · show listGetBool (rrefElim q red.1 red.2 e0).2.1 q = false
          rw [rrefElim_row]
          cases hb : listGetBool e0.2.1 q
          · rfl
          · rw [Bool.true_and, hqTrue]
            rfl
      · rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem (fun {a b} ha hb h => ?_) hPw
        obtain ⟨h1, h2, h3⟩ := h
        refine ⟨by rw [rrefElim_piv, rrefElim_piv]; exact h1, ?_, ?_⟩
        · rw [rrefElim_piv, rrefElim_row, h2, hZeroPiv b hb, Bool.and_false, Bool.xor_false]
        · rw [rrefElim_piv, rrefElim_row, h3, hZeroPiv a ha, Bool.and_false, Bool.xor_false]
    · intro X hX
      have hXred : SatRow X (listGetBool red.1) (listGetBool red.2) := hX _ (.head _)
      have hXbas : SatAll X bas := fun e he =>
        (rrefElim_sat X q red.1 red.2 e hXred).mp (hX _ (.tail _ (List.mem_map.mpr ⟨e, he, rfl⟩)))
      exact ⟨hXbas, (hSatRed X hXbas).mpr hXred⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact hYred
      · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he'
        exact (rrefElim_sat Y q red.1 red.2 e0 hYred).mpr (hY e0 he0)

private theorem fold_insert {m n : Nat} (Y : F2Rect m n) :
    (rows : List (List Bool × List Bool)) → (bas : List RrefEntry) →
    RrefInv m bas → SatAll Y bas →
    (∀ ρ ∈ rows, SatRow Y (listGetBool ρ.1) (listGetBool ρ.2)) →
    let fin := rows.foldl (fun bas (br, ar) => f2RrefInsertAug m n bas br ar) bas
    RrefInv m fin ∧
      (∀ X : F2Rect m n, SatAll X fin →
        SatAll X bas ∧ ∀ ρ ∈ rows, SatRow X (listGetBool ρ.1) (listGetBool ρ.2))
  | [], bas, hInv, _, _ => ⟨hInv, fun _ hX => ⟨hX, fun _ h => by cases h⟩⟩
  | (br, ar) :: rest, bas, hInv, hY, hRows => by
    dsimp only
    rw [List.foldl_cons]
    obtain ⟨hInv1, hImp1, hY1⟩ := insert_step Y bas br ar hInv hY (hRows _ (.head _))
    obtain ⟨hInvF, hImpF⟩ := fold_insert Y rest _ hInv1 hY1 (fun ρ hρ => hRows ρ (.tail _ hρ))
    refine ⟨hInvF, fun X hX => ?_⟩
    obtain ⟨hX1, hXrest⟩ := hImpF X hX
    obtain ⟨hX0, hXρ⟩ := hImp1 X hX1
    exact ⟨hX0, fun ρ hρ => by
      rcases List.mem_cons.mp hρ with rfl | hρ'
      · exact hXρ
      · exact hXrest ρ hρ'⟩

private theorem lookup_of_mem : (bas : List RrefEntry) → bas.Pairwise RrefApart →
    ∀ e ∈ bas, f2RrefLookupPivot e.1 bas = some e.2.2
  | [], _, _, he => by cases he
  | (p, bp, ap) :: rest, hPw, e, he => by
    show (if p == e.1 then some ap else f2RrefLookupPivot e.1 rest) = some e.2.2
    rw [List.pairwise_cons] at hPw
    by_cases hp : p = e.1
    · rw [ite_eq_left (beq_iff_eq.mpr hp)]
      rcases List.mem_cons.mp he with rfl | he'
      · rfl
      · exact absurd hp (hPw.1 e he').1
    · rw [ite_eq_right (fun h => hp (beq_iff_eq.mp h))]
      rcases List.mem_cons.mp he with rfl | he'
      · exact absurd rfl hp
      · exact lookup_of_mem rest hPw.2 e he'

private theorem mem_of_lookup (j : Nat) (a : List Bool) : (bas : List RrefEntry) →
    f2RrefLookupPivot j bas = some a → ∃ e ∈ bas, e.1 = j ∧ e.2.2 = a
  | [], h => by cases h
  | (p, bp, ap) :: rest, h => by
    change (if p == j then some ap else f2RrefLookupPivot j rest) = some a at h
    by_cases hp : p = j
    · rw [ite_eq_left (beq_iff_eq.mpr hp)] at h
      exact ⟨(p, bp, ap), .head _, hp, Option.some.inj h⟩
    · rw [ite_eq_right (fun h => hp (beq_iff_eq.mp h))] at h
      obtain ⟨e, he, h1, h2⟩ := mem_of_lookup j a rest h
      exact ⟨e, .tail _ he, h1, h2⟩

/-- The slack-zero matrix of an RREF basis satisfies every basis row. -/
private theorem solution_satAll {m n : Nat} (bas : List RrefEntry) (hInv : RrefInv m bas) :
    SatAll (f2Solution (m := m) (n := n) bas) bas := by
  obtain ⟨hEnt, hPw⟩ := hInv
  intro e he k
  obtain ⟨hlt, hpiv, _⟩ := hEnt e he
  show finSum gf2RingModel (fun j : Fin m => listGetBool e.2.1 j.val && f2Solution bas j k) =
    listGetBool e.2.2 k.val
  rw [finSum_gf2_single (fun j : Fin m => listGetBool e.2.1 j.val && f2Solution bas j k)
    ⟨e.1, hlt⟩ (fun j hj => by
      show (listGetBool e.2.1 j.val && f2Solution bas j k) = false
      unfold f2Solution
      cases hl : f2RrefLookupPivot j.val bas with
      | none => simp only [Bool.and_false]
      | some a =>
        obtain ⟨e', he', h1, _⟩ := mem_of_lookup j.val a bas hl
        have hne : e.1 ≠ e'.1 := fun h => hj (Fin.ext (h.trans h1).symm)
        have hz := (rrefApart_of_mem hPw he he' hne).2.1
        simp only
        rw [← h1, hz, Bool.false_and])]
  show (listGetBool e.2.1 e.1 && f2Solution bas ⟨e.1, hlt⟩ k) = _
  unfold f2Solution
  simp only [lookup_of_mem bas hPw e he, hpiv, Bool.true_and]

/-- **Completeness of the RREF solver (`f2SolveRectRaw_complete`):** whenever `B Y = A` has any
solution, the slack-zero matrix is one. -/
theorem f2SolveRectRaw_complete {d m n : Nat} (B : F2Rect d m) (A : F2Rect d n) (Y : F2Rect m n)
    (hY : f2MatMul B Y = A) : f2MatMul B (f2SolveRectRaw B A) = A := by
  let rows := (finRange d).map fun i =>
    ((finRange m).map fun j => B i j, (finRange n).map fun k => A i k)
  have rowSat : ∀ (X : F2Rect m n) (i : Fin d),
      SatRow X (listGetBool ((finRange m).map fun j => B i j))
        (listGetBool ((finRange n).map fun k => A i k)) ↔
      ∀ k, f2MatMul B X i k = A i k := by
    intro X i
    have eB : ∀ j : Fin m, listGetBool ((finRange m).map fun j => B i j) j.val = B i j :=
      fun j => lgb_map_finRange m _ j
    have eA : ∀ k : Fin n, listGetBool ((finRange n).map fun k => A i k) k.val = A i k :=
      fun k => lgb_map_finRange n _ k
    have hsum : ∀ k : Fin n, finSum gf2RingModel
        (fun j : Fin m => listGetBool ((finRange m).map fun j => B i j) j.val && X j k) =
        f2MatMul B X i k := fun k =>
      congrArg _ (funext fun j => by rw [eB j])
    constructor
    · intro h k
      rw [← hsum k, h k, eA k]
    · intro h k
      rw [hsum k, h k, eA k]
  have hRows : ∀ ρ ∈ rows, SatRow Y (listGetBool ρ.1) (listGetBool ρ.2) := by
    intro ρ hρ
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hρ
    exact (rowSat Y i).mpr fun k => by rw [hY]
  obtain ⟨hInv, hImp⟩ := fold_insert Y rows [] ⟨(fun _ h => by cases h), List.Pairwise.nil⟩
    (fun _ h => by cases h) hRows
  have hSol := solution_satAll (m := m) (n := n) _ hInv
  have hAll := (hImp _ hSol).2
  funext i k
  exact (rowSat _ i).mp (hAll _ (List.mem_map.mpr ⟨i, mem_finRange i, rfl⟩)) k

/-- **Solver completeness (`f2SolveRect_isSome_iff`):** `f2SolveRect B A` succeeds exactly when
$B X = A$ is solvable over $\mathbb{F}_2$. -/
theorem f2SolveRect_isSome_iff {d m n : Nat} (B : F2Rect d m) (A : F2Rect d n) :
    (f2SolveRect B A).isSome = true ↔ ∃ Y : F2Rect m n, f2MatMul B Y = A := by
  constructor
  · intro h
    cases hS : f2SolveRect B A with
    | none => rw [hS] at h; cases h
    | some X => exact ⟨X, f2SolveRect_sound B A X hS⟩
  · rintro ⟨Y, hY⟩
    unfold f2SolveRect
    dsimp only
    rw [ite_eq_left ((f2RectEqB_eq_true_iff _ _).mpr (f2SolveRectRaw_complete B A Y hY))]
    rfl

/-! #### Surjectivity and right inverses (`2505.23819` Def. 4.5) -/

/-- Surjectivity gate: Gaussian elimination finds a right inverse of `L.toMat`
(`2505.23819` Def. 4.5). `isSurjectiveLayout_iff_surjective` shows this is surjectivity. -/
@[expose] def isSurjectiveLayout {r t w b d : Nat} (L : F2DistributedLayout r t w b d) : Bool :=
  (f2SolveRect L.toMat (f2Identity d)).isSome

theorem isSurjectiveLayout_iff_rightInverse {r t w b d : Nat} (L : F2DistributedLayout r t w b d) :
    isSurjectiveLayout L = true ↔ ∃ R : F2Rect (((r + t) + w) + b) d, f2MatMul L.toMat R = f2Identity d :=
  f2SolveRect_isSome_iff _ _

/-- First block of a concatenated bitvector. -/
@[expose] def f2VecLeft {c₁ c₂ : Nat} (x : Fin (c₁ + c₂) → Bool) : Fin c₁ → Bool :=
  fun j => x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right c₁ c₂)⟩

/-- Second block of a concatenated bitvector. -/
@[expose] def f2VecRight {c₁ c₂ : Nat} (x : Fin (c₁ + c₂) → Bool) : Fin c₂ → Bool :=
  fun j => x ⟨c₁ + j.val, Nat.add_lt_add_left j.isLt c₁⟩

theorem f2VecConcat_split {c₁ c₂ : Nat} (x : Fin (c₁ + c₂) → Bool) :
    f2VecConcat (f2VecLeft x) (f2VecRight x) = x := by
  funext j
  unfold f2VecConcat f2VecLeft f2VecRight
  by_cases h : j.val < c₁
  · rw [dite_eq_left h]
  · rw [dite_eq_right h]
    exact congrArg x (Fin.ext (show c₁ + (j.val - c₁) = j.val by omega))

/-- Split a packed hardware coordinate back into its register, thread, warp and block parts. -/
theorem packCoords_surjective {r t w b : Nat} (x : Fin (((r + t) + w) + b) → Bool) :
    ∃ (vReg : Fin r → Bool) (vThr : Fin t → Bool) (vWrp : Fin w → Bool) (vBlk : Fin b → Bool),
      F2DistributedLayout.packCoords vReg vThr vWrp vBlk = x :=
  ⟨f2VecLeft (f2VecLeft (f2VecLeft x)), f2VecRight (f2VecLeft (f2VecLeft x)),
    f2VecRight (f2VecLeft x), f2VecRight x, by
      unfold F2DistributedLayout.packCoords
      rw [f2VecConcat_split, f2VecConcat_split, f2VecConcat_split]⟩

/-- **Surjectivity (`isSurjectiveLayout_iff_surjective`, `2505.23819` Def. 4.5):** the gate
accepts exactly the layouts whose labeled evaluation reaches every logical coordinate. -/
theorem isSurjectiveLayout_iff_surjective {r t w b d : Nat} (L : F2DistributedLayout r t w b d) :
    isSurjectiveLayout L = true ↔
      ∀ y : Fin d → Bool, ∃ (vReg : Fin r → Bool) (vThr : Fin t → Bool) (vWrp : Fin w → Bool)
        (vBlk : Fin b → Bool), L.apply vReg vThr vWrp vBlk = y := by
  rw [isSurjectiveLayout_iff_rightInverse]
  constructor
  · rintro ⟨R, hR⟩ y
    obtain ⟨vReg, vThr, vWrp, vBlk, hx⟩ := packCoords_surjective (f2MatVec R y)
    refine ⟨vReg, vThr, vWrp, vBlk, ?_⟩
    rw [F2DistributedLayout.apply_eq_toMat, hx, ← f2MatVec_mul, hR, f2MatVec_id]
  · intro hSurj
    let pre : Fin d → Fin (((r + t) + w) + b) → Bool := fun i =>
      let h := hSurj (fun k => decide (k = i))
      let vReg := Classical.choose h
      let vThr := Classical.choose (Classical.choose_spec h)
      let vWrp := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      let vBlk := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))
      F2DistributedLayout.packCoords vReg vThr vWrp vBlk
    have hPre : ∀ i, f2MatVec L.toMat (pre i) = fun k => decide (k = i) := by
      intro i
      have h := hSurj (fun k => decide (k = i))
      have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec h)))
      rw [F2DistributedLayout.apply_eq_toMat] at hs
      exact hs
    refine ⟨fun j i => pre i j, ?_⟩
    funext k i
    exact congrFun (hPre i) k

/-! #### Layout conversion (`2505.23819` §5.4, Rules 1 and 2) -/

/-- Rule 1 applied column by column: a hardware column on which `A` and `B` agree is mapped to
itself; every other column takes the slack-zero solution (Rule 2). The paper states Rule 1 for
whole label blocks; a block on which `A` and `B` agree has all of its columns agreeing. -/
@[expose] def f2ConvertRaw {d m : Nat} (B A : F2Rect d m) : F2Rect m m :=
  let X := f2SolveRectRaw B A
  fun j c => if (finRange d).all (fun i => B i c == A i c) then decide (j = c) else X j c

/-- Checked conversion matrix `B⁻¹ ∘ A` of `2505.23819` §5.4. -/
@[expose] def f2Convert {d m : Nat} (B A : F2Rect d m) : Option (F2Rect m m) :=
  let X := f2ConvertRaw B A
  if f2RectEqB (f2MatMul B X) A then some X else none

theorem f2Convert_sound {d m : Nat} (B A : F2Rect d m) (X : F2Rect m m)
    (h : f2Convert B A = some X) : f2MatMul B X = A := by
  unfold f2Convert at h
  dsimp only at h
  by_cases hc : f2RectEqB (f2MatMul B (f2ConvertRaw B A)) A = true
  · rw [ite_eq_left hc] at h
    cases h
    exact (f2RectEqB_eq_true_iff _ _).mp hc
  · rw [ite_eq_right hc] at h
    cases h

private theorem colEq_spec {d m : Nat} (B A : F2Rect d m) (c : Fin m) :
    (finRange d).all (fun i => B i c == A i c) = true ↔ ∀ i, B i c = A i c := by
  rw [list_all_true_iff]
  exact ⟨fun h i => beq_iff_eq.mp (h i (mem_finRange i)), fun h i _ => beq_iff_eq.mpr (h i)⟩

/-- **Conversion completeness:** the checked conversion succeeds whenever `B X = A` is solvable. -/
theorem f2Convert_complete {d m : Nat} (B A : F2Rect d m) (Y : F2Rect m m)
    (hY : f2MatMul B Y = A) : f2Convert B A = some (f2ConvertRaw B A) := by
  have hRaw := f2SolveRectRaw_complete B A Y hY
  have hMul : f2MatMul B (f2ConvertRaw B A) = A := by
    funext i c
    unfold f2ConvertRaw
    dsimp only
    by_cases hc : (finRange d).all (fun i => B i c == A i c) = true
    · unfold f2MatMul
      simp only [hc, ↓reduceIte]
      rw [finSum_gf2_single _ c (fun j hj => by rw [decide_eq_false hj, Bool.and_false]),
        decide_eq_true rfl, Bool.and_true]
      exact (colEq_spec B A c).mp hc i
    · unfold f2MatMul
      simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact congrFun (congrFun hRaw i) c
  unfold f2Convert
  dsimp only
  rw [ite_eq_left ((f2RectEqB_eq_true_iff _ _).mpr hMul)]

/-- **Rule 1 (`f2Convert_matching_column`):** a hardware column on which the two layouts agree
is left in place by the conversion. -/
theorem f2Convert_matching_column {d m : Nat} (B A : F2Rect d m) (X : F2Rect m m)
    (h : f2Convert B A = some X) (c : Fin m) (hc : ∀ i, B i c = A i c) (j : Fin m) :
    X j c = decide (j = c) := by
  unfold f2Convert at h
  dsimp only at h
  by_cases hk : f2RectEqB (f2MatMul B (f2ConvertRaw B A)) A = true
  · rw [ite_eq_left hk] at h
    cases h
    simp only [f2ConvertRaw, (colEq_spec B A c).mpr hc, ↓reduceIte]
  · rw [ite_eq_right hk] at h
    cases h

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

/-- **Intra-warp shuffle lowering criterion (`canLowerViaWarpShuffle`, `2505.23819` §5.4):**
the conversion `B⁻¹ ∘ A` chosen by Rules 1 and 2 exists and is the identity on the warp and
block coordinates, so the exchange stays within `(Reg × Thr)` of each warp. -/
@[expose] def canLowerViaWarpShuffle {r t w b d : Nat}
    (A B : F2DistributedLayout r t w b d) : Bool :=
  match f2Convert B.toMat A.toMat with
  | none => false
  | some X => preservesWarpAndBlock X

/-- **Soundness of intra-warp shuffle lowering (`canLowerViaWarpShuffle_sound`):** a conversion
matrix exists, and it leaves every warp and block coordinate of every input unchanged. -/
theorem canLowerViaWarpShuffle_sound {r t w b d : Nat}
    (A B : F2DistributedLayout r t w b d)
    (hShuf : canLowerViaWarpShuffle A B = true) :
    ∃ X : F2Rect (((r + t) + w) + b) (((r + t) + w) + b),
      f2MatMul B.toMat X = A.toMat ∧
      ∀ (v : Fin (((r + t) + w) + b) → Bool) (i : Fin (((r + t) + w) + b)),
        r + t ≤ i.val → f2MatVec X v i = v i := by
  unfold canLowerViaWarpShuffle at hShuf
  cases hSol : f2Convert B.toMat A.toMat with
  | none => rw [hSol] at hShuf; cases hShuf
  | some X =>
    rw [hSol] at hShuf
    refine ⟨X, f2Convert_sound B.toMat A.toMat X hSol, ?_⟩
    intro v i hiGe
    have hRow : ∀ j : Fin (((r + t) + w) + b), X i j = decide (i = j) := by
      intro j
      unfold preservesWarpAndBlock at hShuf
      have hI := (list_all_true_iff _ _).mp hShuf i (mem_finRange i)
      have hJ := (list_all_true_iff _ _).mp hI j (mem_finRange j)
      have hOr : r + t ≤ i.val ∨ r + t ≤ j.val := Or.inl hiGe
      simp only [hOr, ↓reduceIte] at hJ
      rw [beq_iff_eq.mp hJ]
      exact decide_eq_decide.mpr ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    exact f2MatVec_unitRow X i i (fun j => (hRow j).trans
      (decide_eq_decide.mpr ⟨fun h => h.symm, fun h => h.symm⟩)) v

/-- **Reflexivity (`canLowerViaWarpShuffle_refl`):** converting any layout to itself is the
identity, so it lowers to (no) warp shuffles. This includes layouts that broadcast across warps,
where slack-zero solving alone sends a zero warp column to zero instead of to itself. -/
theorem canLowerViaWarpShuffle_refl {r t w b d : Nat} (L : F2DistributedLayout r t w b d) :
    canLowerViaWarpShuffle L L = true := by
  have hId : f2MatMul L.toMat (f2Identity _) = L.toMat := f2MatMul_id_right _
  have hConv := f2Convert_complete L.toMat L.toMat _ hId
  have hRaw : f2ConvertRaw L.toMat L.toMat = f2Identity _ := by
    funext j c
    have hc := (colEq_spec L.toMat L.toMat c).mpr (fun _ => rfl)
    simp only [f2ConvertRaw, hc, ↓reduceIte, f2Identity]
  unfold canLowerViaWarpShuffle
  rw [hConv, hRaw]
  unfold preservesWarpAndBlock
  apply (list_all_true_iff _ _).mpr
  intro i _
  apply (list_all_true_iff _ _).mpr
  intro j _
  split
  · exact beq_iff_eq.mpr (decide_eq_decide.mpr ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩)
  · rfl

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

/-! ### 1.6 Two-phase swizzle (Linear Layouts, Appendix 9.2, Lemmas 9.5 and 9.6)

A shared-memory tile is written in one layout and read in another. With `U` and `V` the
subspaces spanned by the vector and thread bits of the two phases, a bank-index subspace `H`
avoids conflicts in both phases when it meets `U` and `V` only in `0`. Lemma 9.5 constructs
`H = C ⊕ span{e_i ⊕ f_i}`: `E` spans a complement of `U ∩ V` in `U`, `F` one in `V`, the two are
paired, and `C` completes `U + V`. Its dimension is `d - max(dim U, dim V)`, the most possible.
The Mathlib stratum proves the checker below sound and the bound optimal. -/

/-- **Lemma 9.5 construction (`twoPhaseComplement`).** Rows of `U` that are independent of `V`
form `E`, rows of `V` independent of `U` form `F`, unit vectors independent of `U + V` form `C`;
the result lists `C` and the pairwise sums `e_i ⊕ f_i`. -/
@[expose] def twoPhaseComplement {a c d : Nat} (U : F2Rect a d) (V : F2Rect c d) :
    List (Fin d → Bool) :=
  let basisU := f2InsertRows d [] (f2RectToList U)
  let basisV := f2InsertRows d [] (f2RectToList V)
  let basisUV := f2InsertRows d basisU (f2RectToList V)
  let eIdx := (selectPhaseRows U true basisV).2
  let fIdx := (selectPhaseRows V true basisU).2
  let cIdx := (selectPhaseRows (f2Identity d) true basisUV).2
  cIdx.map (fun j => f2Identity d j) ++ (eIdx.zip fIdx).map fun (i, j) => fun k => xor (U i k) (V j k)

/-- Rows of a list of vectors, for the echelon rank. -/
@[expose] def vecRows {d : Nat} (H : List (Fin d → Bool)) : List (List Bool) :=
  H.map fun v => (finRange d).map v

/-- A list of vectors as the rows of a matrix. -/
@[expose] def listMat {d : Nat} (H : List (Fin d → Bool)) : F2Rect H.length d :=
  fun i => H.get i

/-- **Two-phase checker.** `H` is independent of `U` and of `V` (stacking adds `|H|` to each rank),
and `|H| = d - max(rank U, rank V)`. -/
@[expose] def checkTwoPhaseComplement {a c d : Nat} (U : F2Rect a d) (V : F2Rect c d)
    (H : List (Fin d → Bool)) : Bool :=
  let rU := f2MatRank a d (f2RectToList U)
  let rV := f2MatRank c d (f2RectToList V)
  f2MatRank (a + H.length) d (f2RectToList (f2RectVStack U (listMat H))) == rU + H.length &&
    f2MatRank (c + H.length) d (f2RectToList (f2RectVStack V (listMat H))) == rV + H.length &&
    H.length + max rU rV == d

/-- A transposed tile with four threads: the write phase moves address bits `0,1` across threads
and the read phase bits `2,3`. The single-phase complement of the write phase is the read
phase itself, so it would serialize every read; the two-phase complement `{e₀⊕e₂, e₁⊕e₃}`
meets neither phase and has the optimal dimension `4 - 2`. The second example is Fig. 4's pair
of thread subspaces. -/
theorem twoPhase_transpose_witness :
    let U : F2Rect 2 4 := fun i j => decide (j.val = i.val)
    let V : F2Rect 2 4 := fun i j => decide (j.val = i.val + 2)
    let U3 : F2Rect 2 3 := fun i j => decide (j.val = i.val + 1)
    let V3 : F2Rect 2 3 := fun i j => decide (j.val = i.val)
    (twoPhaseComplement U V).length = 2 ∧
    checkTwoPhaseComplement U V (twoPhaseComplement U V) = true ∧
    checkTwoPhaseComplement U V [fun j => decide (j.val = 2), fun j => decide (j.val = 3)] = false ∧
    vecRows (twoPhaseComplement U3 V3) = [[true, false, true]] ∧
    checkTwoPhaseComplement U3 V3 (twoPhaseComplement U3 V3) = true := by
  decide

/-! ### 1.7 Intra-warp shuffle rounds (Linear Layouts §5.4, Fig. 4) -/

/-- Columns of a matrix as bit lists. -/
@[expose] def colLists {d c : Nat} (M : F2Rect d c) : List (List Bool) :=
  (finRange c).map fun j => (finRange d).map fun i => M i j

/-- Number of shuffle rounds `2^|R|` for converting `A` to `B` inside a warp (§5.4): `V` is the
register intersection, `I` the thread intersection, `G` the pairing `e_i ⊕ f_i` of the remaining
thread columns, and `R` completes `V ∪ I ∪ G` to a basis of the logical space. -/
@[expose] def shuffleRounds {r t w b d : Nat} (A B : F2DistributedLayout r t w b d) : Nat :=
  let aReg := colLists A.regCols
  let bReg := colLists B.regCols
  let aThr := colLists A.thrCols
  let bThr := colLists B.thrCols
  let vSet := aReg.filter fun v => bReg.contains v
  let iSet := aThr.filter fun v => bThr.contains v
  let eSet := aThr.filter fun v => !bThr.contains v
  let fSet := bThr.filter fun v => !aThr.contains v
  let gSet := (eSet.zip fSet).map fun (x, y) => xorBoolList x y
  let rows := vSet ++ iSet ++ gSet
  2 ^ (d - f2MatRank rows.length d rows)

/-- Fig. 4: `A = (Reg e₀ | Thr e₁, e₂)`, `B = (Reg e₂ | Thr e₀, e₁)`. `I = {e₁}`, `G = {e₀ ⊕ e₂}`,
and two rounds suffice. -/
theorem shuffleRounds_fig4 :
    let A : F2DistributedLayout 1 2 0 0 3 :=
      ⟨fun i _ => decide (i.val = 0), fun i j => decide (i.val = j.val + 1),
        fun _ j => Fin.elim0 j, fun _ j => Fin.elim0 j⟩
    let B : F2DistributedLayout 1 2 0 0 3 :=
      ⟨fun i _ => decide (i.val = 2), fun i j => decide (i.val = j.val),
        fun _ j => Fin.elim0 j, fun _ j => Fin.elim0 j⟩
    shuffleRounds A B = 2 := by
  decide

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

/-- Buffer identity of a storage space in dialects that keep one tensor per space. -/
@[expose] def TealMemSpace.id : TealMemSpace → Nat
  | .global => 0
  | .lds => 1
  | .smem => 2
  | .tmem => 3
  | .vgpr => 4
  | .agpr => 5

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

/-! ### 2.1 Operand compatibility (`2611.41077` Def. F.2, Eq. 5, Alg. 1) -/

/-- **Operand admission (`tealOperandBase`, Alg. 1 with Eq. 5).** `alloc u` is the packed index
of the allocation element that operand coordinate `u` reads (access map composed with the
storage layout), and `instr u` is the instruction layout $\Psi(u)$. Equation 5 asks for one base
`b`, independent of `u`, with owner and slot of `alloc u` equal to $(\omega_\Psi(u), b + \lambda_\Psi(u))$,
that is `tealMaterialize spec 0 (alloc u) = tealMaterialize spec b (instr u)`. As in Alg. 1 the
base is read off the first coordinate and then checked on every coordinate. -/
@[expose] def tealOperandBase (spec : TileSpec) (alloc instr : Nat → Nat) (size : Nat) : Option Nat :=
  match size with
  | 0 => some 0
  | _ + 1 =>
    let b := alloc 0 / spec.partitionExtent - instr 0 / spec.partitionExtent
    if (List.range size).all (fun u => tealMaterialize spec 0 (alloc u) == tealMaterialize spec b (instr u))
    then some b else none

private theorem list_range_all_iff (p : Nat → Bool) (n : Nat) :
    (List.range n).all p = true ↔ ∀ u, u < n → p u = true := by
  rw [List.all_eq_true]
  exact ⟨fun h u hu => h u (List.mem_range.mpr hu), fun h u hu => h u (List.mem_range.mp hu)⟩

/-- **Soundness of admission:** an admitted base satisfies Eq. 5 at every operand coordinate. -/
theorem tealOperandBase_sound (spec : TileSpec) (alloc instr : Nat → Nat) (size b : Nat)
    (h : tealOperandBase spec alloc instr size = some b) :
    ∀ u, u < size → tealMaterialize spec 0 (alloc u) = tealMaterialize spec b (instr u) := by
  cases size with
  | zero => intro u hu; exact absurd hu (Nat.not_lt_zero u)
  | succ n =>
    unfold tealOperandBase at h
    dsimp only at h
    split at h
    · next hc =>
      cases h
      intro u hu
      exact beq_iff_eq.mp ((list_range_all_iff _ _).mp hc u hu)
    · cases h

/-- **Completeness of admission:** if some base satisfies Eq. 5 on a nonempty operand, admission
returns exactly that base. Any one coordinate determines the base. -/
theorem tealOperandBase_complete (spec : TileSpec) (alloc instr : Nat → Nat) (size b : Nat)
    (hpos : 0 < size)
    (h : ∀ u, u < size → tealMaterialize spec 0 (alloc u) = tealMaterialize spec b (instr u)) :
    tealOperandBase spec alloc instr size = some b := by
  cases size with
  | zero => exact absurd hpos (Nat.lt_irrefl 0)
  | succ n =>
    have h0 := congrArg Prod.snd (h 0 (Nat.zero_lt_succ n))
    unfold tealMaterialize at h0
    dsimp only at h0
    have hb : alloc 0 / spec.partitionExtent - instr 0 / spec.partitionExtent = b := by
      rw [Nat.zero_add] at h0; rw [h0]; exact Nat.add_sub_cancel _ _
    unfold tealOperandBase
    dsimp only
    rw [hb, ite_eq_left ((list_range_all_iff _ _).mpr fun u hu => beq_iff_eq.mpr (h u hu))]

/-- The allocation that stores instruction element `Ψ u` at owner `Ψ u mod P_h`, slot `b + Ψ u / P_h`. -/
@[expose] def tealPackedAlloc (spec : TileSpec) (b : Nat) (instr : Nat → Nat) (u : Nat) : Nat :=
  spec.partitionExtent * (b + instr u / spec.partitionExtent) + instr u % spec.partitionExtent

/-- Every instruction layout is admitted against its own packed allocation, at its base. -/
theorem tealPackedAlloc_admitted (spec : TileSpec) (b : Nat) (instr : Nat → Nat) (size : Nat)
    (hpos : 0 < size) :
    tealOperandBase spec (tealPackedAlloc spec b instr) instr size = some b := by
  apply tealOperandBase_complete spec _ instr size b hpos
  intro u _
  have hP := spec.hPartPos
  have hmod : instr u % spec.partitionExtent < spec.partitionExtent := Nat.mod_lt _ hP
  unfold tealMaterialize tealPackedAlloc
  rw [Nat.zero_add, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod, Nat.mul_add_div hP,
    Nat.div_eq_of_lt hmod, Nat.add_zero]

/-! ### 2.2 Chain loop fusion from access maps (`2611.41077` App. D, Alg. 3, Eq. 6) -/

/-- One operand access map (`2611.41077` Def. D.1, rectangular embedding of Def. D.6): at
placement `π` the operand touches the block of `tensor` whose coordinates are
`π[axes[0]] + offsets[0], π[axes[1]] + offsets[1], …`.
The tensor lives in allocation `buffer`; distinct tensors may share an allocation. -/
structure TealAccess where
  tensor  : Nat
  buffer  : Nat
  axes    : List Nat
  write   : Bool
  /-- Constant shift of each block coordinate (Scan's second port, Def. D.8). -/
  offsets : List Nat
  deriving DecidableEq, Repr

/-- One lifted application inside a Teal `Chain(...)` (`2611.41077` §3.2 Eq. 3): its schema, its
placement grid, and the access maps of its operands. Nothing about hazards is supplied by the
caller; producer-consumer edges and live intervals are derived from the access maps. -/
structure ChainStepSpec where
  schema       : TealSchema
  placeExtents : List Nat
  access       : List TealAccess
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

/-- Lexicographic strict order on placements. -/
@[expose] def natListLt : List Nat → List Nat → Bool
  | [], _ :: _ => true
  | x :: xs, y :: ys => decide (x < y) || (Nat.beq x y && natListLt xs ys)
  | _, _ => false

/-- All placements of a grid, in lexicographic order. -/
@[expose] def gridPoints : List Nat → List (List Nat)
  | [] => [[]]
  | e :: es => (List.range e).flatMap fun i => (gridPoints es).map (i :: ·)

/-- The block of the accessed tensor at placement `π`. -/
@[expose] def accessBlock (a : TealAccess) (π : List Nat) : List Nat :=
  a.axes.zipIdx.map fun (ax, j) => listGetNat π ax + listGetNat a.offsets j

/-- An instruction event of a chain: step index, placement and one of its operand accesses. -/
abbrev ChainEvent := Nat × List Nat × TealAccess

/-- **Traversal order at sharing depth `d` (`2611.41077` §4.2.1, Def. E.3).** The shared
prefix loop runs over the first `d` placement axes; inside one shared iteration the steps run in
source order, each over its own remaining axes. Depth `0` is the source order `≺*`. -/
@[expose] def chainBefore (d : Nat) (s₁ : Nat) (π₁ : List Nat) (s₂ : Nat) (π₂ : List Nat) : Bool :=
  natListLt (π₁.take d) (π₂.take d) ||
    (natListEq (π₁.take d) (π₂.take d) &&
      (decide (s₁ < s₂) || (Nat.beq s₁ s₂ && natListLt (π₁.drop d) (π₂.drop d))))

@[expose] def sameEvent (x y : ChainEvent) : Bool :=
  Nat.beq x.1 y.1 && natListEq x.2.1 y.2.1

/-- All write (or read) events of a chain, in source order. -/
@[expose] def chainEvents (wantWrite : Bool) (steps : List ChainStepSpec) : List ChainEvent :=
  steps.zipIdx.flatMap fun (st, s) =>
    (gridPoints st.placeExtents).flatMap fun π =>
      (st.access.filter fun a => a.write == wantWrite).map fun a => (s, π, a)

/-- The first access in the chain that writes `tensor`. -/
@[expose] def firstWriter (tensor : Nat) : List ChainStepSpec → Option TealAccess
  | [] => none
  | st :: rest =>
    match st.access.find? (fun a => a.write && a.tensor == tensor) with
    | some a => some a
    | none => firstWriter tensor rest

/-- Chain-private storage at depth `d` is sized to the producer's residual tile: block
coordinates that the producer takes from the shared prefix are recycled across outer iterations.
Retained tensors (existing caller storage, Def. D.2) and tensors with no writer in the chain
keep their logical addresses. -/
@[expose] def recycleMask (retained : List Nat) (d : Nat) (steps : List ChainStepSpec) (tensor : Nat) :
    List Bool :=
  if retained.contains tensor then []
  else match firstWriter tensor steps with
    | some a => a.axes.map fun ax => decide (ax < d)
    | none => []

@[expose] def dropRecycled : List Bool → List Nat → List Nat
  | _, [] => []
  | [], xs => xs
  | m :: ms, x :: xs => if m then dropRecycled ms xs else x :: dropRecycled ms xs

/-- Physical location `ploc_d` of an access (`2611.41077` §F.4): allocation and slot block. -/
@[expose] def tealPloc (retained : List Nat) (d : Nat) (steps : List ChainStepSpec) (e : ChainEvent) :
    Nat × List Nat :=
  (e.2.2.buffer, dropRecycled (recycleMask retained d steps e.2.2.tensor) (accessBlock e.2.2 e.2.1))

@[expose] def plocEq (x y : Nat × List Nat) : Bool :=
  Nat.beq x.1 y.1 && natListEq x.2 y.2

/-- Same logical element, earlier in source order: a candidate definition (`Cand(p, c)`). -/
@[expose] def isCandidate (c w : ChainEvent) : Bool :=
  Nat.beq w.2.2.tensor c.2.2.tensor && natListEq (accessBlock w.2.2 w.2.1) (accessBlock c.2.2 c.2.1) &&
    chainBefore 0 w.1 w.2.1 c.1 c.2.1

/-- Filtering the source-ordered event list preserves order. Keep the last
definition, including when earlier placements wrote the same accumulator. -/
@[expose] def latestWrite (cands : List ChainEvent) : Option ChainEvent :=
  cands.getLast?

/-- Projections must name actual axes. Distinct simultaneous output ports
must also remain distinct after recycling the shared prefix. -/
@[expose] def checkStepAccess (retained : List Nat) (d : Nat) (steps : List ChainStepSpec)
    (st : ChainStepSpec) : Bool :=
  st.access.all (fun a => decide (a.offsets.length ≤ a.axes.length) &&
    a.axes.all (fun ax => decide (ax < st.placeExtents.length))) &&
  (gridPoints st.placeExtents).all fun π =>
    let outputs : List TealAccess := st.access.filter (·.write)
    let logical : List (Nat × List Nat) := outputs.map fun a => (a.tensor, accessBlock a π)
    let slots : List (Nat × List Nat) := outputs.map fun a => tealPloc retained d steps (0, π, a)
    decide logical.Nodup && decide slots.Nodup

/-- **Liveness of one read at depth `d` (`2611.41077` Alg. 3 line 12, Eq. 6).**
With a definition `p`: same physical slot, `p ≺_d c`, and every other write `z` to that slot
lies outside the live interval (`z ≺_d p` or `c ≺_d z`). Without one, the read observes incoming
storage: the tensor must be retained or never written in the chain (fresh chain-private storage
has no contents), and every write to the slot comes after the read. -/
@[expose] def readLive (retained : List Nat) (d : Nat) (steps : List ChainStepSpec)
    (writes : List ChainEvent) (c : ChainEvent) : Bool :=
  let loc := tealPloc retained d steps c
  let clobbers := writes.filter fun z => plocEq (tealPloc retained d steps z) loc
  match latestWrite (writes.filter (isCandidate c)) with
  | none =>
    (retained.contains c.2.2.tensor || (firstWriter c.2.2.tensor steps).isNone) &&
      clobbers.all fun z => sameEvent z c || chainBefore d c.1 c.2.1 z.1 z.2.1
  | some p =>
    plocEq (tealPloc retained d steps p) loc && chainBefore d p.1 p.2.1 c.1 c.2.1 &&
      clobbers.all fun z => decide (z = p) || sameEvent z c ||
        chainBefore d z.1 z.2.1 p.1 p.2.1 || chainBefore d c.1 c.2.1 z.1 z.2.1

/-- **Chain fusion legality at depth `d` (`2611.41077` Alg. 3).** Every step shares the outer
placement prefix of length `d` (the structural part of `d_max`), and every read of the fused
traversal is live in the sense of Eq. 6, with producers and live intervals derived from the
access maps. `retained` lists the tensors backed by existing caller storage. -/
@[expose] def checkChainFusionLegal (retained : List Nat) (d : Nat) : List ChainStepSpec → Bool
  | [] => false
  | hd :: rest =>
    let steps := hd :: rest
    let writes := chainEvents true steps
    steps.all (fun st => decide (d ≤ st.placeExtents.length) &&
      natListEq (st.placeExtents.take d) (hd.placeExtents.take d) &&
      checkStepAccess retained d steps st) &&
    (chainEvents false steps).all (readLive retained d steps writes)

/-- Each placement has at most one producer for each logical value and
one simultaneous write to each physical slot, even for unused outputs. -/
theorem fusion_outputs_distinct (retained : List Nat) (d : Nat) (steps : List ChainStepSpec)
    (ok : checkChainFusionLegal retained d steps = true)
    (st : ChainStepSpec) (mem : st ∈ steps) (π : List Nat) (point : π ∈ gridPoints st.placeExtents) :
    let outputs : List TealAccess := st.access.filter (·.write)
    (outputs.map fun a => (a.tensor, accessBlock a π)).Nodup ∧
    (outputs.map fun a => tealPloc retained d steps (0, π, a)).Nodup := by
  cases steps with
  | nil => cases mem
  | cons hd tail =>
    have step := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 st mem
    have check := (Bool.and_eq_true_iff.mp step).2
    unfold checkStepAccess at check
    have atPoint := List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).2 π point
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using atPoint

/-- Semantic content of `readLive` (Eq. 6 and the incoming-storage rule). -/
@[expose] def ChainReadLive (retained : List Nat) (d : Nat) (steps : List ChainStepSpec) (c : ChainEvent) : Prop :=
  let writes := chainEvents true steps
  let ploc := tealPloc retained d steps
  (∃ p ∈ writes, isCandidate c p = true ∧
      (∃ earlier, writes.filter (isCandidate c) = earlier ++ [p]) ∧
      ploc p = ploc c ∧ chainBefore d p.1 p.2.1 c.1 c.2.1 = true ∧
      ∀ z ∈ writes, ploc z = ploc c →
        z = p ∨ sameEvent z c = true ∨
          chainBefore d z.1 z.2.1 p.1 p.2.1 = true ∨ chainBefore d c.1 c.2.1 z.1 z.2.1 = true) ∨
    ((c.2.2.tensor ∈ retained ∨ firstWriter c.2.2.tensor steps = none) ∧
      (∀ w ∈ writes, isCandidate c w = false) ∧
      ∀ z ∈ writes, ploc z = ploc c → sameEvent z c = true ∨ chainBefore d c.1 c.2.1 z.1 z.2.1 = true)

private theorem plocEq_iff (x y : Nat × List Nat) : plocEq x y = true ↔ x = y := by
  unfold plocEq
  rw [Bool.and_eq_true, Nat.beq_eq, natListEq_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
  · rintro rfl; exact ⟨rfl, rfl⟩

/-- **Soundness of chain fusion legality (`checkChainFusionLegal_sound`).** A legal depth has a
common outer prefix of length `d`, and every read event of the fused traversal satisfies the
liveness obligations of Eq. 6 relative to producers found from the access maps. -/
theorem checkChainFusionLegal_sound (retained : List Nat) (d : Nat) (steps : List ChainStepSpec)
    (hOk : checkChainFusionLegal retained d steps = true) :
    steps ≠ [] ∧
      (∃ qPrefix : List Nat, qPrefix.length = d ∧ ∀ st ∈ steps, st.placeExtents.take d = qPrefix) ∧
      ∀ c ∈ chainEvents false steps, ChainReadLive retained d steps c := by
  cases steps with
  | nil => cases hOk
  | cons hd rest =>
    unfold checkChainFusionLegal at hOk
    dsimp only at hOk
    rw [Bool.and_eq_true] at hOk
    obtain ⟨hStruct, hReads⟩ := hOk
    have hAll := (list_all_true_iff _ (hd :: rest)).mp hStruct
    have hHd := hAll hd (.head _)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hHd
    refine ⟨(fun h => by cases h), ⟨hd.placeExtents.take d, ?_, fun st hst => ?_⟩, fun c hc => ?_⟩
    · rw [List.length_take]; exact Nat.min_eq_left hHd.1.1
    · have hSt := hAll st hst
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hSt
      exact (natListEq_eq_true_iff _ _).mp hSt.1.2
    · have hLive := (list_all_true_iff _ _).mp hReads c hc
      unfold readLive at hLive
      dsimp only at hLive
      unfold ChainReadLive
      dsimp only
      cases hL : latestWrite ((chainEvents true (hd :: rest)).filter (isCandidate c)) with
      | none =>
        rw [hL] at hLive
        dsimp only at hLive
        rw [Bool.and_eq_true, Bool.or_eq_true] at hLive
        obtain ⟨hKind, hClob⟩ := hLive
        refine Or.inr ⟨?_, fun w hw => ?_, fun z hz hzl => ?_⟩
        · rcases hKind with h | h
          · exact Or.inl (List.contains_iff_mem.mp h)
          · exact Or.inr (Option.isNone_iff_eq_none.mp h)
        · have hEmpty := List.getLast?_eq_none_iff.mp hL
          cases hcw : isCandidate c w
          · rfl
          · have : w ∈ (chainEvents true (hd :: rest)).filter (isCandidate c) :=
              List.mem_filter.mpr ⟨hw, hcw⟩
            rw [hEmpty] at this; cases this
        · have hzc := (list_all_true_iff _ _).mp hClob z
            (List.mem_filter.mpr ⟨hz, (plocEq_iff _ _).mpr hzl⟩)
          rw [Bool.or_eq_true] at hzc
          exact hzc
      | some p =>
        rw [hL] at hLive
        dsimp only at hLive
        simp only [Bool.and_eq_true] at hLive
        obtain ⟨⟨hLoc, hPrec⟩, hClob⟩ := hLive
        obtain ⟨earlier, last⟩ := List.getLast?_eq_some_iff.mp hL
        have hp : p ∈ (chainEvents true (hd :: rest)).filter (isCandidate c) := by
          rw [last]; simp
        have hpMem := List.mem_filter.mp hp
        refine Or.inl ⟨p, hpMem.1, hpMem.2, ⟨earlier, last⟩, (plocEq_iff _ _).mp hLoc, hPrec, fun z hz hzl => ?_⟩
        have hzc := (list_all_true_iff _ _).mp hClob z
          (List.mem_filter.mpr ⟨hz, (plocEq_iff _ _).mpr hzl⟩)
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hzc
        rcases hzc with ((h | h) | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))

/-! ### 2.3 Flight counters with publication tickets (`2611.41077` App. C, Table 4, Fig. 22) -/

/-- Flight-counter token actions on one resource (`vmcnt` or `lgkmcnt`): `commit bufs n` issues
`n` asynchronous requests that write the buffers `bufs`; `waitRemain r` is `s_waitcnt vmcnt(r)`;
`waitAll` is `waitRemain 0`. -/
inductive TokenSyncOp where
  | commit (bufs : List Nat) (n : Nat)
  | waitRemain (r : Nat)
  | waitAll
  deriving DecidableEq, Repr

/-- Ordered-prefix state of an in-order counter (`2611.41077` App. C). `issued` is `i`; request
`j` of a commit receives publication index `pub = issued + j + 1`. `front` is the guaranteed
completed prefix `r`: every request with `pub ≤ front` has completed. `pending` holds the
publication tickets above the front, each with the buffers its request writes. -/
structure TokenState where
  issued  : Nat
  front   : Nat
  pending : List (Nat × List Nat)
  deriving DecidableEq, Repr

namespace TokenState

/-- Requests issued and not yet guaranteed complete. -/
@[expose] def inFlight (st : TokenState) : Nat :=
  st.issued - st.front

/-- A read of `buf` is authorized when no ticket above the front writes `buf`. -/
@[expose] def ready (st : TokenState) (buf : Nat) : Bool :=
  st.pending.all fun q => !q.2.contains buf

end TokenState

/-- Publication tickets of `n` requests committed after `base` earlier requests. -/
@[expose] def commitTickets (base n : Nat) (bufs : List Nat) : List (Nat × List Nat) :=
  (List.range n).map fun j => (base + j + 1, bufs)

/-- Drain to the frontier `f`: tickets at or below it are guaranteed complete. -/
@[expose] def drainTo (st : TokenState) (f : Nat) : TokenState :=
  { issued := st.issued, front := f, pending := st.pending.filter fun q => f < q.1 }

/-- Single transition (Table 4, aggregated over `n` requests as in Def. F.11). A wait drains up to
`drainedFront := issued - r`. -/
@[expose] def stepTokenState (st : TokenState) : TokenSyncOp → TokenState
  | .commit bufs n =>
    { issued := st.issued + n, front := st.front,
      pending := st.pending ++ commitTickets st.issued n bufs }
  | .waitRemain r => drainTo st (max st.front (st.issued - r))
  | .waitAll => drainTo st (max st.front st.issued)

@[expose] def runTokenOps (st : TokenState) (ops : List TokenSyncOp) : TokenState :=
  ops.foldl stepTokenState st

/-- Tickets committed by one action. -/
@[expose] def opTickets (st : TokenState) : TokenSyncOp → List (Nat × List Nat)
  | .commit bufs n => commitTickets st.issued n bufs
  | _ => []

/-- Every ticket committed by a trace, with the requests' publication indices. -/
@[expose] def committedTickets : TokenState → List TokenSyncOp → List (Nat × List Nat)
  | _, [] => []
  | st, op :: rest => opTickets st op ++ committedTickets (stepTokenState st op) rest

/-- Counter invariant: `front ≤ issued`, and every pending ticket lies strictly above the
front and at most `issued`. -/
@[expose] def TokenInv (st : TokenState) : Prop :=
  st.front ≤ st.issued ∧ ∀ q ∈ st.pending, st.front < q.1 ∧ q.1 ≤ st.issued

theorem stepTokenState_inv (st : TokenState) (hInv : TokenInv st) (op : TokenSyncOp) :
    TokenInv (stepTokenState st op) := by
  obtain ⟨hFI, hPend⟩ := hInv
  cases op with
  | commit bufs n =>
    show TokenInv ⟨st.issued + n, st.front, st.pending ++ commitTickets st.issued n bufs⟩
    refine ⟨Nat.le_trans hFI (Nat.le_add_right _ _), fun q hq => ?_⟩
    rcases List.mem_append.mp hq with h | h
    · exact ⟨(hPend q h).1, Nat.le_trans (hPend q h).2 (Nat.le_add_right _ _)⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      have := List.mem_range.mp hj
      show st.front < st.issued + j + 1 ∧ st.issued + j + 1 ≤ st.issued + n
      omega
  | waitRemain r =>
    refine ⟨Nat.max_le.mpr ⟨hFI, Nat.sub_le _ _⟩, fun q hq => ?_⟩
    obtain ⟨hmem, hlt⟩ := List.mem_filter.mp hq
    exact ⟨of_decide_eq_true hlt, (hPend q hmem).2⟩
  | waitAll =>
    refine ⟨Nat.max_le.mpr ⟨hFI, Nat.le_refl _⟩, fun q hq => ?_⟩
    obtain ⟨hmem, hlt⟩ := List.mem_filter.mp hq
    exact ⟨of_decide_eq_true hlt, (hPend q hmem).2⟩

/-- The front never moves back. -/
theorem stepTokenState_front_mono (st : TokenState) (op : TokenSyncOp) :
    st.front ≤ (stepTokenState st op).front := by
  cases op with
  | commit => exact Nat.le_refl _
  | waitRemain r => exact Nat.le_max_left _ _
  | waitAll => exact Nat.le_max_left _ _

theorem runTokenOps_front_mono : (ops : List TokenSyncOp) → (st : TokenState) →
    st.front ≤ (runTokenOps st ops).front
  | [], _ => Nat.le_refl _
  | op :: rest, st =>
    Nat.le_trans (stepTokenState_front_mono st op) (runTokenOps_front_mono rest (stepTokenState st op))

private theorem step_tickets (st : TokenState) (op : TokenSyncOp) :
    ∀ q ∈ st.pending ++ opTickets st op,
      q.1 ≤ (stepTokenState st op).front ∨ q ∈ (stepTokenState st op).pending := by
  intro q hq
  cases op with
  | commit bufs n => exact Or.inr hq
  | waitRemain r =>
    simp only [opTickets, List.append_nil] at hq
    by_cases hlt : max st.front (st.issued - r) < q.1
    · exact Or.inr (List.mem_filter.mpr ⟨hq, decide_eq_true hlt⟩)
    · exact Or.inl (Nat.le_of_not_lt hlt)
  | waitAll =>
    simp only [opTickets, List.append_nil] at hq
    by_cases hlt : max st.front st.issued < q.1
    · exact Or.inr (List.mem_filter.mpr ⟨hq, decide_eq_true hlt⟩)
    · exact Or.inl (Nat.le_of_not_lt hlt)

/-- **Ticket accounting.** After any trace, each ticket that was pending at the start or was
committed by the trace is either at or below the front, or still pending. -/
theorem runTokenOps_tickets : (ops : List TokenSyncOp) → (st : TokenState) →
    ∀ q ∈ st.pending ++ committedTickets st ops,
      q.1 ≤ (runTokenOps st ops).front ∨ q ∈ (runTokenOps st ops).pending
  | [], st, q, hq => by
    rw [committedTickets, List.append_nil] at hq
    exact Or.inr hq
  | op :: rest, st, q, hq => by
    have ih := runTokenOps_tickets rest (stepTokenState st op)
    change q.1 ≤ (runTokenOps (stepTokenState st op) rest).front ∨
      q ∈ (runTokenOps (stepTokenState st op) rest).pending
    rw [committedTickets, ← List.append_assoc] at hq
    rcases List.mem_append.mp hq with h | h
    · rcases step_tickets st op q h with hle | hp
      · exact Or.inl (Nat.le_trans hle (runTokenOps_front_mono rest _))
      · exact ih q (List.mem_append_left _ hp)
    · exact ih q (List.mem_append_right _ h)

/-- An authorized read of `buf` comes after the front has passed every request that writes `buf`,
whether it was pending at the start or committed during the trace. -/
theorem tokenReady_covers (st : TokenState) (ops : List TokenSyncOp) (buf : Nat)
    (hReady : (runTokenOps st ops).ready buf = true) :
    ∀ q ∈ st.pending ++ committedTickets st ops, buf ∈ q.2 → q.1 ≤ (runTokenOps st ops).front := by
  intro q hq hb
  rcases runTokenOps_tickets ops st q hq with h | h
  · exact h
  · have hq' := (list_all_true_iff _ _).mp hReady q h
    rw [List.contains_iff_mem.mpr hb] at hq'
    cases hq'

/-- One hardware step of an in-order counter. `done` requests (the first `done` publications)
have completed when the action returns: completion is monotone, bounded by the issue count, and
a wait returns only once at most `r` requests remain outstanding. -/
@[expose] def HwStep (st : TokenState) (done : Nat) (op : TokenSyncOp) (done' : Nat) : Prop :=
  done ≤ done' ∧ done' ≤ (stepTokenState st op).issued ∧
    match op with
    | .waitRemain r => st.issued - done' ≤ r
    | .waitAll => st.issued ≤ done'
    | .commit _ _ => True

/-- A hardware execution of a token trace, from completion count `done` to `fin`. -/
inductive HwRun : TokenState → Nat → List TokenSyncOp → Nat → Prop where
  | nil (st : TokenState) (done : Nat) : HwRun st done [] done
  | cons {st : TokenState} {done done' fin : Nat} {op : TokenSyncOp} {rest : List TokenSyncOp} :
      HwStep st done op done' → HwRun (stepTokenState st op) done' rest fin →
      HwRun st done (op :: rest) fin

theorem hwRun_front_le {st : TokenState} {done fin : Nat} {ops : List TokenSyncOp}
    (h : HwRun st done ops fin) (h0 : st.front ≤ done) : (runTokenOps st ops).front ≤ fin := by
  induction h with
  | nil => exact h0
  | @cons st done done' fin op rest hStep _ ih =>
    apply ih
    obtain ⟨hMono, _, hWait⟩ := hStep
    cases op with
    | commit => exact Nat.le_trans h0 hMono
    | waitRemain r =>
      exact Nat.max_le.mpr ⟨Nat.le_trans h0 hMono, by simp only at hWait; omega⟩
    | waitAll =>
      exact Nat.max_le.mpr ⟨Nat.le_trans h0 hMono, hWait⟩

/-- **Read safety of the flight counter (`tokenAutomaton_read_safe`, `2611.41077` Lemma F.2 for
one in-order resource).** In every hardware execution that completes requests in publication
order, a read the automaton authorizes happens after every request writing that buffer has
completed: each such ticket lies within the first `fin` completions. -/
theorem tokenAutomaton_read_safe (st : TokenState) (ops : List TokenSyncOp) (buf done fin : Nat)
    (h0 : st.front ≤ done) (hRun : HwRun st done ops fin)
    (hReady : (runTokenOps st ops).ready buf = true) :
    ∀ q ∈ st.pending ++ committedTickets st ops, buf ∈ q.2 → q.1 ≤ fin :=
  fun q hq hb => Nat.le_trans (tokenReady_covers st ops buf hReady q hq hb) (hwRun_front_le hRun h0)

/-- The empty counter satisfies the invariant. -/
theorem tokenInv_init : TokenInv ⟨0, 0, []⟩ :=
  ⟨Nat.le_refl 0, fun _ h => by cases h⟩

/-- A hardware run: one load issued, then drained by `vmcnt(0)`. -/
theorem hwRun_witness : HwRun ⟨0, 0, []⟩ 0 [.commit [0] 1, .waitAll] 1 :=
  HwRun.cons (done' := 0) ⟨by decide, by decide, trivial⟩
    (HwRun.cons (done' := 1) ⟨by decide, by decide, by decide⟩ (.nil _ _))

/-- `waitAll` drains every pending ticket. -/
theorem tokenAutomaton_waitAll_drains_all (st : TokenState) (hInv : TokenInv st) :
    (stepTokenState st .waitAll).pending = [] ∧ (stepTokenState st .waitAll).inFlight = 0 := by
  obtain ⟨hFI, hPend⟩ := hInv
  have hmax : max st.front st.issued = st.issued := Nat.max_eq_right hFI
  refine ⟨?_, ?_⟩
  · show st.pending.filter (fun q => max st.front st.issued < q.1) = []
    rw [hmax, List.filter_eq_nil_iff]
    intro q hq
    simp only [decide_eq_true_eq, Nat.not_lt]
    exact (hPend q hq).2
  · show st.issued - max st.front st.issued = 0
    rw [hmax, Nat.sub_self]

/-! ### 2.4 Split-phase transfer barrier (`2611.41077` Table 5, Def. F.12 (3)) -/

/-- Blackwell `mbarrier` with a transaction count: the phase bit the next wait expects, the
bytes expected and arrived in the current cycle, and the monotonic epoch index. All transfers of
one cycle share publication index `epoch + 1`; a completed wait sets the front to the new epoch. -/
structure MBarrierState where
  phase    : Bool
  expected : Nat
  arrived  : Nat
  epoch    : Nat
  deriving DecidableEq, Repr

inductive MBarrierOp where
  | expectTx (bytes : Nat)
  | arrive (bytes : Nat)
  | wait (parity : Bool)
  deriving DecidableEq, Repr

/-- Protocol step. Arrivals may not exceed the expected bytes. A wait observes the incoming
parity, returns only when the cycle's bytes have all arrived, and flips the phase once,
whatever the number of transfers in the cycle. -/
@[expose] def stepMBarrier (st : MBarrierState) : MBarrierOp → Option MBarrierState
  | .expectTx n => some { st with expected := st.expected + n }
  | .arrive n => if st.arrived + n ≤ st.expected then some { st with arrived := st.arrived + n } else none
  | .wait p =>
    if p = st.phase ∧ st.arrived = st.expected then
      some { phase := !st.phase, expected := 0, arrived := 0, epoch := st.epoch + 1 }
    else none

@[expose] def runMBarrier (st : MBarrierState) : List MBarrierOp → Option MBarrierState
  | [] => some st
  | op :: rest => (stepMBarrier st op).bind fun st' => runMBarrier st' rest

/-- A successful wait certifies the whole cycle: the parity matched, every expected byte arrived,
the epoch (front) advanced by one and the phase flipped. -/
theorem mbarrier_wait_sound (st st' : MBarrierState) (p : Bool)
    (h : stepMBarrier st (.wait p) = some st') :
    p = st.phase ∧ st.arrived = st.expected ∧ st'.epoch = st.epoch + 1 ∧ st'.phase = !st.phase := by
  simp only [stepMBarrier] at h
  split at h
  · next hc =>
    cases h
    exact ⟨hc.1, hc.2, rfl, rfl⟩
  · cases h

/-- Reusing a barrier with the stale parity is rejected: after a completed wait the phase has
flipped, so a second wait on the same parity cannot return (`2611.41077` A.3, invariant 4). -/
theorem mbarrier_stale_parity_rejected (st st' : MBarrierState) (p : Bool)
    (h : stepMBarrier st (.wait p) = some st') : stepMBarrier st' (.wait p) = none := by
  obtain ⟨hp, _, _, hph⟩ := mbarrier_wait_sound st st' p h
  simp only [stepMBarrier]
  rw [ite_eq_right]
  rintro ⟨h1, _⟩
  rw [hph, hp] at h1
  cases hs : st.phase <;> rw [hs] at h1 <;> exact absurd h1 (by decide)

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

theorem broadcast_contiguousPrefix : ContiguousPrefix broadcastSurjectiveDemoLayout 2 := by
  have h := (contiguityBits_spec broadcastSurjectiveDemoLayout).2.2
  rwa [show contiguityBits broadcastSurjectiveDemoLayout = 2 by decide] at h

/-- The thread bit also flips address bit 0 (row 0 of `thrCols` is nonzero), so thread 1 holds
addresses `5, 4, 7, 6` in its four registers. A register-only test would report width 4;
`contiguityBits` reports no contiguous bit. -/
@[expose] def threadFlippedLayout : F2DistributedLayout 2 1 0 0 3 where
  regCols := fun i j => decide (i.val = j.val)
  thrCols := fun i _ => decide (i.val = 0 ∨ i.val = 2)
  wrpCols := fun _ j => Fin.elim0 j
  blkCols := fun _ j => Fin.elim0 j

theorem threadFlipped_not_contiguous :
    (List.range 4).map (fun k => toNatBits (threadFlippedLayout.apply
      (fun j : Fin 2 => decide ((k / 2 ^ j.val) % 2 = 1)) (fun _ => true) Fin.elim0 Fin.elim0)) =
      [5, 4, 7, 6] ∧
    contiguityBits threadFlippedLayout = 0 := by
  decide

/-- One register bit, one thread bit and a warp bit that broadcasts (zero warp column). -/
@[expose] def warpBroadcastLayout : F2DistributedLayout 1 1 1 0 2 where
  regCols := fun i _ => decide (i.val = 0)
  thrCols := fun i _ => decide (i.val = 1)
  wrpCols := fun _ _ => false
  blkCols := fun _ j => Fin.elim0 j

/-- Rule 1 at work: the slack-zero solution alone sends the zero warp column to zero, which is
not the identity on the warp coordinate; the conversion keeps it in place. -/
theorem warpBroadcast_rule1_witness :
    canLowerViaWarpShuffle warpBroadcastLayout warpBroadcastLayout = true ∧
    preservesWarpAndBlock (r := 1) (t := 1) (w := 1) (b := 0)
      (f2SolveRectRaw warpBroadcastLayout.toMat warpBroadcastLayout.toMat) = false :=
  ⟨canLowerViaWarpShuffle_refl _, by decide⟩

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

/-- Teal Fig. 9 GEMM chain (`2611.41077` §4.2.1, Fig. 6c) with two `K`-panels. Tensors:
`0,1` the inputs `A, B` in global memory, `2,3` their LDS tiles, `4,5` their VGPR fragments,
`6` the accumulator (existing caller storage). The loads and reads are indexed by `(t, p)` or
`(t, q)`; the MFMA step is indexed by `(t, p, q, r)` and reads `A` at `(t, p)`, `B` at `(t, q)`
and accumulates into `D(p, q)`. No hazard is written down by hand. -/
@[expose] def tealFig9GemmChain : List ChainStepSpec :=
  let mv (src dst : Nat) : ChainStepSpec :=
    { schema := .move, placeExtents := [2, 2],
      access := [⟨src, src, [0, 1], false, []⟩, ⟨dst, dst, [0, 1], true, []⟩] }
  [ mv 0 2, mv 1 3, mv 2 4, mv 3 5,
    { schema := .contract, placeExtents := [2, 2, 2, 4],
      access := [⟨4, 4, [0, 1], false, []⟩, ⟨5, 5, [0, 2], false, []⟩,
        ⟨6, 6, [1, 2], false, []⟩, ⟨6, 6, [1, 2], true, []⟩] } ]

/-- **Fig. 9 from the access maps alone.** Sharing the `K`-panel loop (`d = 1`) is legal; sharing
also the 32-row loop (`d = 2`) is rejected, because the MFMA at `(t, p = 0, q = 1)` runs before
the read of `B` for `q = 1` at that panel. The unfused order (`d = 0`) is legal. Running the
chain backwards (consumers before producers) is rejected at every depth: its reads of
chain-private tiles have no producer. -/
theorem teal_fig9_kpanel_vs_32row_fusion_witness :
    checkChainFusionLegal [6] 0 tealFig9GemmChain = true ∧
    checkChainFusionLegal [6] 1 tealFig9GemmChain = true ∧
    checkChainFusionLegal [6] 2 tealFig9GemmChain = false ∧
    (∀ d, d < 3 → checkChainFusionLegal [6] d tealFig9GemmChain.reverse = false) := by
  decide

/-- Two tensors share allocation `7`: `T1` (written by the first step) and `T2`. -/
@[expose] def recycledBufferChain (readFirst : Bool) : List ChainStepSpec :=
  let p : ChainStepSpec :=
    { schema := .move, placeExtents := [2], access := [⟨0, 9, [0], false, []⟩, ⟨1, 7, [0], true, []⟩] }
  let z : ChainStepSpec :=
    { schema := .move, placeExtents := [2], access := [⟨0, 9, [0], false, []⟩, ⟨2, 7, [0], true, []⟩] }
  let c : ChainStepSpec :=
    { schema := .unary, placeExtents := [2], access := [⟨1, 7, [0], false, []⟩] }
  if readFirst then [p, c, z] else [p, z, c]

/-- Overwriting a recycled slot inside a live interval is rejected (Eq. 6): writing `T2` into the
slot of `T1` between the write of `T1` and its read fails, while reading first passes. -/
theorem teal_recycled_buffer_witness :
    checkChainFusionLegal [] 0 (recycledBufferChain false) = false ∧
    checkChainFusionLegal [] 0 (recycledBufferChain true) = true ∧
    checkChainFusionLegal [] 1 (recycledBufferChain true) = true := by
  decide

/-- Sixteen loads on one `vmcnt` (`2611.41077` Fig. 22): eight to buffer `0` (`A`) and eight to
buffer `1` (`B`), grouped or alternating. -/
@[expose] def fig22Grouped : List TokenSyncOp :=
  List.replicate 8 (.commit [0] 1) ++ List.replicate 8 (.commit [1] 1)

@[expose] def fig22Alternating : List TokenSyncOp :=
  (List.replicate 8 [TokenSyncOp.commit [0] 1, .commit [1] 1]).flatten

/-- **Fig. 22.** In the grouped order `vmcnt(8)` makes all of `A` readable and keeps `B` in
flight. In the alternating order the same counter operation leaves `A` unready; the largest safe
threshold for `A` is `vmcnt(1)`. -/
theorem teal_fig22_witness :
    let st0 : TokenState := ⟨0, 0, []⟩
    (runTokenOps st0 (fig22Grouped ++ [.waitRemain 8])).ready 0 = true ∧
    (runTokenOps st0 (fig22Grouped ++ [.waitRemain 8])).ready 1 = false ∧
    (runTokenOps st0 (fig22Alternating ++ [.waitRemain 8])).ready 0 = false ∧
    (∀ r, r < 17 → (runTokenOps st0 (fig22Alternating ++ [.waitRemain r])).ready 0 = decide (r ≤ 1)) := by
  decide

/-- Double buffering (`2611.41077` Fig. 6b): two batches of four loads, `vmcnt(4)` releases the
first while the second stays in flight, and the final wait drains it. -/
theorem teal_double_buffer_token_witness :
    let st0 : TokenState := ⟨0, 0, []⟩
    let st1 := runTokenOps st0 [.commit [0] 4, .commit [1] 4, .waitRemain 4]
    st1.ready 0 = true ∧ st1.ready 1 = false ∧ st1.inFlight = 4 ∧
      (stepTokenState st1 .waitAll).ready 1 = true ∧ (stepTokenState st1 .waitAll).inFlight = 0 := by
  decide

/-- Two bf16 `64 × 64` transfers on one Blackwell barrier (`2611.41077` Table 5): `8192 + 8192`
expected bytes. Waiting after one arrival is not a completed cycle; after both, the wait returns
once and flips the phase, and the stale parity is then refused. -/
theorem teal_mbarrier_witness :
    let st0 : MBarrierState := ⟨false, 0, 0, 0⟩
    runMBarrier st0 [.expectTx 16384, .arrive 8192, .wait false] = none ∧
    runMBarrier st0 [.expectTx 16384, .arrive 8192, .arrive 8192, .wait false] =
      some ⟨true, 0, 0, 1⟩ ∧
    runMBarrier st0 [.expectTx 16384, .arrive 8192, .arrive 8192, .wait false, .wait false] = none := by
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
The accumulator address depends on p and q alone. The bounds are term-mode `Nat` order proofs,
so the `Type`-valued result carries no tactic-generated term. -/
@[expose] def mfmaPlacement (p q : Fin 2) (r : Fin 4) (u v : Fin 32) (k : Fin 16) :
    (Fin 64 × Fin 64) × (Fin 64 × Fin 64) × (Fin 64 × Fin 64) :=
  have tile : ∀ (n T : Nat) (a : Fin n) (b : Fin T), T * a.val + b.val < T * n := fun n T a b =>
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.isLt (T * a.val))
      ((Nat.mul_succ T a.val).symm.subst (motive := fun x => x ≤ T * n)
        (Nat.mul_le_mul_left T (Nat.succ_le_of_lt a.isLt)))
  let row : Fin 64 := ⟨32 * p.val + u.val, tile 2 32 p u⟩
  let col : Fin 64 := ⟨32 * q.val + v.val, tile 2 32 q v⟩
  let red : Fin 64 := ⟨16 * r.val + k.val, tile 4 16 r k⟩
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

/-- **Fig. 8 accumulator under Eq. 5.** With the MFMA layout of Fig. 5 as `Ψ`, the accumulator
allocation of tile `(p, q) = (1, 1)` is admitted at base `16 · (2p + q) = 48` over all `1024`
instruction coordinates, while an allocation shifted by one element is refused. -/
theorem teal_eq5_mfma_admission :
    let psi : Nat → Nat := fun u =>
      toNatBits (f2MatVec mfmaAgprIntrinsic (fun i : Fin 10 => decide ((u / 2 ^ i.val) % 2 = 1)))
    tealOperandBase mfmaAgprTileSpec (tealPackedAlloc mfmaAgprTileSpec 48 psi) psi 1024 = some 48 ∧
    tealOperandBase mfmaAgprTileSpec (fun u => u + 1) (fun u => u) 128 = none :=
  ⟨tealPackedAlloc_admitted _ _ _ _ (by decide), by decide⟩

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
