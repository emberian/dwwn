module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec.ConvTape

public section

namespace Aurora.Core.Judge

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Proof.PresSquares

/-! ### 5d. Soundness Proofs for `.sweepCong`, `.normEval`, and `.normPolyEq` -/

theorem arenaGet?_some_lt {A : CamArena} {h : Nat} {t : ABT}
    (hGet : arenaGet? A h = some t) :
    ∃ (hl : h < A.size), A.nodeAt ⟨h, hl⟩ = t := by
  unfold arenaGet? at hGet
  split at hGet
  · rename_i hl
    injection hGet with ht
    exact ⟨hl, ht⟩
  · cases hGet

private def UFSound (A : CamArena) (G : ConvGuard) (E : GlobalEnv) (U : UnfoldSet)
    (parent : Array Nat) : Prop :=
  parent.size = A.size ∧
  ∀ (h : Nat) (hl : h < A.size),
    ∃ (p : Nat) (hp : p < A.size),
      parent[h]? = some p ∧ ConvRelIn G E U (A.nodeAt ⟨h, hl⟩) (A.nodeAt ⟨p, hp⟩)

private theorem ufInit_sound (A : CamArena) {G : ConvGuard} (E : GlobalEnv) (U : UnfoldSet) :
    UFSound A G E U (ufInit A.size) := by
  refine ⟨ufInit_size A.size, ?_⟩
  intro h hl
  exact ⟨h, hl, ufInit_getElem? A.size h hl, .refl _⟩

private theorem ufFind_sound (A : CamArena) {G : ConvGuard} (E : GlobalEnv) (U : UnfoldSet)
    (parent : Array Nat) (hUF : UFSound A G E U parent) :
    (fuel h : Nat) → (hl : h < A.size) →
    ∃ (hr : ufFind parent fuel h < A.size),
      ConvRelIn G E U (A.nodeAt ⟨h, hl⟩) (A.nodeAt ⟨ufFind parent fuel h, hr⟩)
  | 0, h, hl => ⟨hl, .refl _⟩
  | fuel + 1, h, hl => by
    obtain ⟨p, hp, hGet, hRel⟩ := hUF.2 h hl
    have hStep : ufFind parent (fuel + 1) h =
        if (p == h) = true then h else ufFind parent fuel p := by
      conv => lhs; unfold ufFind
      rw [hGet]
    cases hEq : (p == h) with
    | true =>
      have hRes : ufFind parent (fuel + 1) h = h := by
        rw [hStep, hEq]; simp only [↓reduceIte]
      refine ⟨hRes.symm ▸ hl, ?_⟩
      have hNode : A.nodeAt ⟨ufFind parent (fuel + 1) h, hRes.symm ▸ hl⟩ = A.nodeAt ⟨h, hl⟩ := by
        congr 1; exact Fin.ext hRes
      rw [hNode]
      exact .refl _
    | false =>
      have hRes : ufFind parent (fuel + 1) h = ufFind parent fuel p := by
        rw [hStep, hEq]; simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hr, hRel2⟩ := ufFind_sound A E U parent hUF fuel p hp
      refine ⟨hRes.symm ▸ hr, ?_⟩
      have hNode : A.nodeAt ⟨ufFind parent (fuel + 1) h, hRes.symm ▸ hr⟩ =
          A.nodeAt ⟨ufFind parent fuel p, hr⟩ := by
        congr 1; exact Fin.ext hRes
      rw [hNode]
      exact .trans hRel hRel2

private theorem ufUnion_sound (A : CamArena) {G : ConvGuard} (E : GlobalEnv) (U : UnfoldSet)
    (parent : Array Nat) (hUF : UFSound A G E U parent)
    (fuel x y : Nat) (hx : x < A.size) (hy : y < A.size)
    (hRelXY : ConvRelIn G E U (A.nodeAt ⟨x, hx⟩) (A.nodeAt ⟨y, hy⟩)) :
    UFSound A G E U (ufUnion parent fuel x y) := by
  unfold ufUnion
  dsimp only
  cases hSame : (ufFind parent fuel x == ufFind parent fuel y) with
  | true => simp only [↓reduceIte]; exact hUF
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hRxA, hRelX⟩ := ufFind_sound A E U parent hUF fuel x hx
    obtain ⟨hRyA, hRelY⟩ := ufFind_sound A E U parent hUF fuel y hy
    have hRxP : ufFind parent fuel x < parent.size := hUF.1.symm ▸ hRxA
    have hRyP : ufFind parent fuel y < parent.size := hUF.1.symm ▸ hRyA
    simp only [hRxP, hRyP, ↓reduceDIte, ↓reduceIte]
    refine ⟨by rw [Array.size_set, hUF.1], ?_⟩
    intro h hl
    by_cases hEq : ufFind parent fuel x = h
    · refine ⟨ufFind parent fuel y, hRyA, ?_, ?_⟩
      · have hLt : h < (parent.set (ufFind parent fuel x) (ufFind parent fuel y) hRxP).size := by
          rw [Array.size_set]; exact hUF.1.symm ▸ hl
        rw [Array.getElem?_eq_getElem hLt]
        subst hEq
        rw [Array.getElem_set_self]
      · have hNode : A.nodeAt ⟨h, hl⟩ = A.nodeAt ⟨ufFind parent fuel x, hRxA⟩ := by
          congr 1; exact Fin.ext hEq.symm
        rw [hNode]
        exact .trans (.symm hRelX) (.trans hRelXY hRelY)
    · obtain ⟨p, hp, hGet, hRelH⟩ := hUF.2 h hl
      refine ⟨p, hp, ?_, hRelH⟩
      have hLt1 : h < parent.size := hUF.1.symm ▸ hl
      have hLt2 : h < (parent.set (ufFind parent fuel x) (ufFind parent fuel y) hRxP).size := by
        rw [Array.size_set]; exact hLt1
      rw [Array.getElem?_eq_getElem hLt2, Array.getElem_set_ne hRxP hLt1 hEq]
      rwa [Array.getElem?_eq_getElem hLt1] at hGet

private theorem ufSeedPairsLoop_sound (A : CamArena) {G : ConvGuard} (E : GlobalEnv) (U : UnfoldSet)
    (verified : Array (Nat × Nat))
    (hValid : ∀ (idx : Nat) (p : Nat × Nat), verified[idx]? = some p →
      ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧ ConvRelIn G E U lhs rhs) :
    (rem : Nat) → (parent : Array Nat) → UFSound A G E U parent →
    UFSound A G E U (ufSeedPairsLoop A verified rem parent)
  | 0, parent, hUF => hUF
  | rem + 1, parent, hUF => by
    unfold ufSeedPairsLoop
    dsimp only
    cases hV : verified[verified.size - (rem + 1)]? with
    | none => exact hUF
    | some pair =>
      rcases pair with ⟨hL, hR⟩
      dsimp only
      have hUF' : UFSound A G E U
          (if hL < A.size && hR < A.size then ufUnion parent A.size hL hR else parent) := by
        cases hIn : (decide (hL < A.size) && decide (hR < A.size)) with
        | true =>
          simp only [↓reduceIte]
          obtain ⟨lhs, rhs, hAL, hAR, hRel⟩ := hValid (verified.size - (rem + 1)) (hL, hR) hV
          obtain ⟨hLx, hEqL⟩ := arenaGet?_some_lt hAL
          obtain ⟨hRx, hEqR⟩ := arenaGet?_some_lt hAR
          rw [← hEqL, ← hEqR] at hRel
          exact ufUnion_sound A E U parent hUF A.size hL hR hLx hRx hRel
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; exact hUF
      exact ufSeedPairsLoop_sound A E U verified hValid rem _ hUF'

private theorem findArenaHandleLoop_sound (A : CamArena) (t : ABT) :
    (rem : Nat) → {h : Nat} → findArenaHandleLoop A t rem = some h →
    arenaGet? A h = some t
  | 0, _, hF => by cases hF
  | rem + 1, h, hF => by
    unfold findArenaHandleLoop at hF
    dsimp only at hF
    cases hGet : arenaGet? A (A.size - (rem + 1)) with
    | none =>
      rw [hGet] at hF
      exact findArenaHandleLoop_sound A t rem hF
    | some u =>
      rw [hGet] at hF
      dsimp only at hF
      unfold sharedChildEq withPtrEq at hF
      cases hEq : abtEq u t with
      | true =>
        simp only [hEq, ↓reduceIte, Option.some.injEq] at hF
        subst hF
        rw [eq_of_abtEq hEq] at hGet
        exact hGet
      | false =>
        simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hF
        exact findArenaHandleLoop_sound A t rem hF

mutual
  private theorem abtCongUnderUF_sound (A : CamArena) {G : ConvGuard} (E : GlobalEnv) (U : UnfoldSet)
      (parent : Array Nat) (hUF : UFSound A G E U parent) :
      (lhs rhs : ABT) → abtCongUnderUF A parent lhs rhs = true → ConvRelIn G E U lhs rhs
    | lhs, rhs, hOk => by
      unfold abtCongUnderUF at hOk
      cases hEq : abtEq lhs rhs with
      | true =>
        rw [eq_of_abtEq hEq]
        exact .refl rhs
      | false =>
        simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hOk
        cases hHit : ufHitCond A parent lhs rhs with
        | true =>
          unfold ufHitCond at hHit
          cases hFL : findArenaHandle A lhs with
          | none => rw [hFL] at hHit; cases hHit
          | some hL =>
            rw [hFL] at hHit
            cases hFR : findArenaHandle A rhs with
            | none => rw [hFR] at hHit; cases hHit
            | some hR =>
              rw [hFR] at hHit
              have hAL := findArenaHandleLoop_sound A lhs A.size hFL
              have hAR := findArenaHandleLoop_sound A rhs A.size hFR
              obtain ⟨hLx, hEqL⟩ := arenaGet?_some_lt hAL
              obtain ⟨hRx, hEqR⟩ := arenaGet?_some_lt hAR
              obtain ⟨hRL, hRelL⟩ := ufFind_sound A E U parent hUF A.size hL hLx
              obtain ⟨hRR, hRelR⟩ := ufFind_sound A E U parent hUF A.size hR hRx
              have hSameRoot : ufFind parent A.size hL = ufFind parent A.size hR := beq_iff_eq.mp hHit
              rw [hEqL] at hRelL
              rw [hEqR] at hRelR
              have hNodeEq : A.nodeAt ⟨ufFind parent A.size hL, hRL⟩ =
                  A.nodeAt ⟨ufFind parent A.size hR, hRR⟩ := by
                congr 1; exact Fin.ext hSameRoot
              rw [hNodeEq] at hRelL
              exact .trans hRelL (.symm hRelR)
        | false =>
          rw [hHit] at hOk
          simp only [Bool.false_eq_true, ↓reduceIte] at hOk
          cases lhs with
          | bvar _ => cases hOk
          | node op₁ ks₁ =>
            cases rhs with
            | bvar _ => cases hOk
            | node op₂ ks₂ =>
              dsimp only at hOk
              by_cases hOp : op₁ = op₂
              · subst hOp
                simp only [↓reduceDIte] at hOk
                exact .congNode op₁ (abtKidsCongUnderUF_sound A E U parent hUF ks₁ ks₂ hOk)
              · simp [hOp] at hOk

  private theorem abtKidsCongUnderUF_sound (A : CamArena) {G : ConvGuard} (E : GlobalEnv) (U : UnfoldSet)
      (parent : Array Nat) (hUF : UFSound A G E U parent) :
      {ks : List Nat} → (ks₁ ks₂ : ScopedKids ks) →
      abtKidsCongUnderUF A parent ks₁ ks₂ = true → ConvRelKidsIn G E U ks₁ ks₂
    | _, .nil, .nil, _ => .nil
    | _, .cons k b₁ r₁, .cons _ b₂ r₂, hOk => by
      unfold abtKidsCongUnderUF at hOk
      simp only [Bool.and_eq_true] at hOk
      exact .cons k (abtCongUnderUF_sound A E U parent hUF b₁ b₂ hOk.1)
        (abtKidsCongUnderUF_sound A E U parent hUF r₁ r₂ hOk.2)
end

private theorem findCongRepLoop_sound (A : CamArena) {G : ConvGuard} (E : GlobalEnv) (U : UnfoldSet)
    (parent : Array Nat) (hUF : UFSound A G E U parent) (t : ABT) :
    (limit : Nat) → {repIdx : Nat} → findCongRepLoop A parent t limit = some repIdx →
    ∃ u, arenaGet? A repIdx = some u ∧ ConvRelIn G E U u t
  | 0, _, hF => by cases hF
  | j + 1, repIdx, hF => by
    unfold findCongRepLoop at hF
    cases hGet : arenaGet? A j with
    | none =>
      rw [hGet] at hF
      exact findCongRepLoop_sound A E U parent hUF t j hF
    | some u =>
      rw [hGet] at hF
      dsimp only at hF
      cases hC : abtCongUnderUF A parent u t with
      | true =>
        simp only [hC, ↓reduceIte, Option.some.injEq] at hF
        subst hF
        exact ⟨u, hGet, abtCongUnderUF_sound A E U parent hUF u t hC⟩
      | false =>
        simp only [hC, Bool.false_eq_true, ↓reduceIte] at hF
        exact findCongRepLoop_sound A E U parent hUF t j hF

private theorem ufSweepArenaLoop_sound (A : CamArena) {G : ConvGuard} (E : GlobalEnv) (U : UnfoldSet) :
    (rem : Nat) → (parent : Array Nat) → UFSound A G E U parent →
    UFSound A G E U (ufSweepArenaLoop A rem parent)
  | 0, parent, hUF => hUF
  | rem + 1, parent, hUF => by
    unfold ufSweepArenaLoop
    dsimp only
    have hUF' : UFSound A G E U
        (match arenaGet? A (A.size - (rem + 1)) with
         | none => parent
         | some t =>
           match findCongRepLoop A parent t (A.size - (rem + 1)) with
           | some repIdx => ufUnion parent A.size (A.size - (rem + 1)) repIdx
           | none => parent) := by
      cases hGet : arenaGet? A (A.size - (rem + 1)) with
      | none => exact hUF
      | some t =>
        dsimp only
        cases hRep : findCongRepLoop A parent t (A.size - (rem + 1)) with
        | none => exact hUF
        | some repIdx =>
          dsimp only
          obtain ⟨u, hRepGet, hRelUT⟩ := findCongRepLoop_sound A E U parent hUF t _ hRep
          obtain ⟨hIx, hEqT⟩ := arenaGet?_some_lt hGet
          obtain ⟨hRx, hEqU⟩ := arenaGet?_some_lt hRepGet
          rw [← hEqU, ← hEqT] at hRelUT
          exact ufUnion_sound A E U parent hUF A.size _ repIdx hIx hRx (.symm hRelUT)
    exact ufSweepArenaLoop_sound A E U rem _ hUF'

/-- **1-Pass Bottom-Up Arena Congruence Soundness (`sweepCong_sound`):**
Every `(lhsH, rhsH)` pair accepted by `checkSweepCong` (with `0` `.refl` / `0` `.congKids` steps)
resolves in `A : CamArena` to terms satisfying `ConvRelIn G E U lhs rhs`. -/
theorem sweepCong_sound (A : CamArena) {G : ConvGuard} (E : GlobalEnv) (U : UnfoldSet)
    (verified : Array (Nat × Nat))
    (hValid : ∀ (idx : Nat) (p : Nat × Nat), verified[idx]? = some p →
      ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧ ConvRelIn G E U lhs rhs)
    (lhsH rhsH : Nat)
    (hOk : checkSweepCong A verified lhsH rhsH = true) :
    ∃ lhs rhs, arenaGet? A lhsH = some lhs ∧ arenaGet? A rhsH = some rhs ∧ ConvRelIn G E U lhs rhs := by
  unfold checkSweepCong at hOk
  cases hAL : arenaGet? A lhsH with
  | none => rw [hAL] at hOk; cases hOk
  | some lhs =>
    rw [hAL] at hOk
    cases hAR : arenaGet? A rhsH with
    | none => rw [hAR] at hOk; cases hOk
    | some rhs =>
      rw [hAR] at hOk
      dsimp only at hOk
      have hSeeded : UFSound A G E U (ufSeedPairs A verified) :=
        ufSeedPairsLoop_sound A E U verified hValid verified.size _ (ufInit_sound A E U)
      have hUF : UFSound A G E U (ufSweepArenaLoop A A.size (ufSeedPairs A verified)) :=
        ufSweepArenaLoop_sound A E U A.size _ hSeeded
      simp only [Bool.or_eq_true] at hOk
      refine ⟨lhs, rhs, rfl, rfl, ?_⟩
      cases hOk with
      | inl hOr1 =>
        cases hOr1 with
        | inl hRoot =>
          obtain ⟨hLx, hEqL⟩ := arenaGet?_some_lt hAL
          obtain ⟨hRx, hEqR⟩ := arenaGet?_some_lt hAR
          obtain ⟨hRL, hRelL⟩ := ufFind_sound A E U _ hUF A.size lhsH hLx
          obtain ⟨hRR, hRelR⟩ := ufFind_sound A E U _ hUF A.size rhsH hRx
          have hSame : ufFind (ufSweepArenaLoop A A.size (ufSeedPairs A verified)) A.size lhsH =
              ufFind (ufSweepArenaLoop A A.size (ufSeedPairs A verified)) A.size rhsH :=
            beq_iff_eq.mp hRoot
          rw [hEqL] at hRelL
          rw [hEqR] at hRelR
          have hNodeEq : A.nodeAt ⟨ufFind (ufSweepArenaLoop A A.size (ufSeedPairs A verified)) A.size lhsH, hRL⟩ =
              A.nodeAt ⟨ufFind (ufSweepArenaLoop A A.size (ufSeedPairs A verified)) A.size rhsH, hRR⟩ := by
            congr 1; exact Fin.ext hSame
          rw [hNodeEq] at hRelL
          exact .trans hRelL (.symm hRelR)
        | inr hCongSeed =>
          exact abtCongUnderUF_sound A E U _ hSeeded lhs rhs hCongSeed
      | inr hCong =>
        exact abtCongUnderUF_sound A E U _ hUF lhs rhs hCong

theorem checkSweepCong_sound (A : CamArena) {G : ConvGuard} (E : GlobalEnv) (U : UnfoldSet)
    (verified : Array (Nat × Nat))
    (hValid : ∀ (idx : Nat) (p : Nat × Nat), verified[idx]? = some p →
      ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧ ConvRelIn G E U lhs rhs)
    (lhsH rhsH : Nat)
    (hOk : checkSweepCong A verified lhsH rhsH = true) :
    ∃ lhs rhs, arenaGet? A lhsH = some lhs ∧ arenaGet? A rhsH = some rhs ∧ ConvRelIn G E U lhs rhs :=
  sweepCong_sound A E U verified hValid lhsH rhsH hOk

/-- 5-node concrete `CamArena` hosting a shared diamond conversion `(2 + 3) + (2 + 3) ↝ 5 + 5 ↝ 10`. -/
@[expose] def diamondConvArena : CamArena where
  size := 5
  nodeAt := fun i =>
    let lit2 : ABT := .node (.Prim64 (.lit 2)) .nil
    let lit3 : ABT := .node (.Prim64 (.lit 3)) .nil
    let lit5 : ABT := .node (.Prim64 (.lit 5)) .nil
    let lit10 : ABT := .node (.Prim64 (.lit 10)) .nil
    let add23 : ABT := .node (.Prim64 (.bin .add)) (.cons 0 lit2 (.cons 0 lit3 .nil))
    let add55 : ABT := .node (.Prim64 (.bin .add)) (.cons 0 lit5 (.cons 0 lit5 .nil))
    let addDiamond : ABT := .node (.Prim64 (.bin .add)) (.cons 0 add23 (.cons 0 add23 .nil))
    match i.val with
    | 0 => add23
    | 1 => lit5
    | 2 => addDiamond
    | 3 => add55
    | _ => lit10
  noDupNodes := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => rfl
    | 0, 1 | 0, 2 | 0, 3 | 0, 4
    | 1, 0 | 1, 2 | 1, 3 | 1, 4
    | 2, 0 | 2, 1 | 2, 3 | 2, 4
    | 3, 0 | 3, 1 | 3, 2 | 3, 4
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 => cases hEq
    | _ + 5, _ => omega
    | _, _ + 5 => omega

/-- The initial forest on a concrete, nonempty arena witnesses the sweep invariant. -/
private theorem ufSound_diamond_witness :
    UFSound diamondConvArena .kernel (fun _ => none) (fun _ => false) (ufInit diamondConvArena.size) :=
  ufInit_sound _ _ _

end Aurora.Core.Judge

end
