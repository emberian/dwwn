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

theorem checkConvTapeKids_sound (A : CamArena) {G : ConvGuard} (E : GlobalEnv) (U : UnfoldSet)
    (verified : Array (Nat × Nat))
    (hValid : ∀ (idx : Nat) (p : Nat × Nat), verified[idx]? = some p →
      ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧ ConvRelIn G E U lhs rhs) :
    {ks : List Nat} → (ks₁ ks₂ : ScopedKids ks) → (idxs : List Nat) →
    checkConvTapeKids A verified ks₁ ks₂ idxs = true →
    ConvRelKidsIn G E U ks₁ ks₂
  | _, .nil, .nil, [], _ => .nil
  | _, .nil, .nil, _ :: _, h => by cases h
  | _, .cons k b₁ r₁, .cons _ b₂ r₂, [], h => by
    change (abtEq b₁ b₂ && checkConvTapeKids A verified r₁ r₂ []) = true at h
    simp only [Bool.and_eq_true] at h
    rw [eq_of_abtEq h.1]
    exact .cons k (.refl _) (checkConvTapeKids_sound A E U verified hValid r₁ r₂ [] h.2)
  | _, .cons k b₁ r₁, .cons _ b₂ r₂, idx :: restIdxs, h => by
    simp only [checkConvTapeKids] at h
    cases hGet : verified[idx]? with
    | none => rw [hGet] at h; cases h
    | some pair =>
      rcases pair with ⟨cL, cR⟩
      rw [hGet] at h
      dsimp only at h
      cases hL : arenaGet? A cL with
      | none => rw [hL] at h; cases h
      | some tL =>
        rw [hL] at h
        cases hR : arenaGet? A cR with
        | none => rw [hR] at h; cases h
        | some tR =>
          rw [hR] at h
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hEqL, hEqR⟩, hTail⟩ := h
          obtain ⟨lhs, rhs, hAL, hAR, hRel⟩ := hValid idx (cL, cR) hGet
          rw [hL] at hAL; injection hAL with h1; subst h1
          rw [hR] at hAR; injection hAR with h2; subst h2
          rw [← eq_of_abtEq hEqL, ← eq_of_abtEq hEqR]
          exact .cons k hRel (checkConvTapeKids_sound A E U verified hValid r₁ r₂ restIdxs hTail)

namespace Sweep

variable {G : ConvGuard} {E : GlobalEnv} {U : UnfoldSet} {rows : Rows}

/-- Every slot is convertible to its label. Out-of-range labels default to
themselves, so this invariant also covers arbitrary candidate indices. -/
private def Sound (G : ConvGuard) (E : GlobalEnv) (U : UnfoldSet) (rows : Rows)
    (roots : Array Nat) : Prop :=
  ∀ i, ConvRelIn G E U (term rows i) (term rows (leader roots i))

private theorem start_sound (G : ConvGuard) (E : GlobalEnv) (U : UnfoldSet) (rows : Rows) :
    Sound G E U rows (start rows).roots := by
  intro i
  change ConvRelIn G E U _ (term rows ((Array.range rows.size)[i]?.getD i))
  rw [Array.getElem?_range]
  split <;> exact .refl _

private theorem Sound.same {p : Array Nat} (h : Sound G E U rows p) {i j : Nat}
    (same : (leader p i == leader p j) = true) :
    ConvRelIn G E U (term rows i) (term rows j) := by
  have left := h i
  rw [eq_of_beq same] at left
  exact .trans left (.symm (h j))

private theorem kidsMatch_sound {roots : Array Nat} (h : Sound G E U rows roots) :
    {ns : List Nat} → (xs ys : ScopedKids ns) → (ls rs : List Nat) →
    kidsMatch rows roots xs ys ls rs = true → ConvRelKidsIn G E U xs ys
  | _, .nil, .nil, _, _, _ => .nil
  | _, .cons _ _ _, .cons _ _ _, [], _, ok => by cases ok
  | _, .cons _ _ _, .cons _ _ _, _ :: _, [], ok => by cases ok
  | _, .cons k x xs, .cons _ y ys, i :: is, j :: js, ok => by
    change (sharedChildEq (term rows i) x && sharedChildEq (term rows j) y &&
      leader roots i == leader roots j && kidsMatch rows roots xs ys is js) = true at ok
    simp only [Bool.and_eq_true] at ok
    rw [← eq_of_abtEq ok.1.1.1, ← eq_of_abtEq ok.1.1.2]
    exact .cons k (h.same ok.1.2) (kidsMatch_sound h xs ys is js ok.2)

private theorem congruent_sound {roots : Array Nat} (h : Sound G E U rows roots)
    (xs ys : List Nat) (a b : ABT) (ok : congruent rows roots xs ys a b = true) :
    ConvRelIn G E U a b := by
  cases a with
  | bvar i =>
    cases b with
    | bvar j =>
      have eq : i = j := eq_of_beq ok
      subst j
      exact .refl _
    | node => cases ok
  | node op as =>
    cases b with
    | bvar => cases ok
    | node op' bs =>
      change (if eq : op = op' then kidsMatch rows roots (eq ▸ as) bs xs ys else false) = true at ok
      split at ok
      · next eq =>
        subst op'
        exact .congNode op (kidsMatch_sound h as bs xs ys ok)
      · cases ok

private theorem relabel_sound {src dst : Nat}
    (edge : ConvRelIn G E U (term rows src) (term rows dst)) :
    (xs : List Nat) → (p : Array Nat) → Sound G E U rows p →
      Sound G E U rows (relabel src dst xs p)
  | [], _, h => h
  | i :: rest, p, h => by
    rw [relabel]
    apply relabel_sound edge rest
    split
    · next hit =>
      intro j
      by_cases eq : i = j
      · subst j
        have hi := h i
        unfold leader
        rw [Array.getElem?_setIfInBounds_self]
        split
        · rw [eq_of_beq hit] at hi
          exact .trans hi edge
        · exact .refl _
      · unfold leader
        rw [Array.getElem?_setIfInBounds_ne eq]
        exact h j
    · exact h

private theorem merge_sound {s : State} (h : Sound G E U rows s.roots)
    (todo : List Nat) {i j : Nat} (eq : ConvRelIn G E U (term rows i) (term rows j)) :
    Sound G E U rows (merge s todo i j).1.roots := by
  have step := ConvRelIn.trans (.symm (h i)) (.trans eq (h j))
  unfold merge
  dsimp only
  split
  · exact h
  · split
    · next a b _ _ =>
      split
      · exact relabel_sound step a.members _ h
      · exact relabel_sound (.symm step) b.members _ h
    · exact h

private theorem seed_sound (A : CamArena) (ids : Array Nat) (verified : Array (Nat × Nat))
    (valid : ∀ (idx : Nat) (p : Nat × Nat), verified[idx]? = some p →
      ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧ ConvRelIn G E U lhs rhs) :
    (n : Nat) → (s : State) → Sound G E U rows s.roots →
      Sound G E U rows (seed A rows ids verified n s).roots
  | 0, _, h => h
  | n+1, s, h => by
    rw [seed]
    apply seed_sound A ids verified valid n
    split
    · exact h
    · next l r hit =>
      obtain ⟨a,b,ha,hb,eq⟩ := valid n (l,r) hit
      dsimp only at ha hb
      rw [ha, hb]
      cases li : ids[l]? with
      | none => exact h
      | some i =>
        cases rj : ids[r]? with
        | none => exact h
        | some j =>
          dsimp only
          split
          · next ok =>
            obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
            apply merge_sound h
            rw [eq_of_abtEq hl, eq_of_abtEq hr]
            exact eq
          · exact h

private theorem visit_sound {s : State} (h : Sound G E U rows s.roots) (i : Nat)
    (todo : List Nat) : Sound G E U rows (visit rows s i todo).1.roots := by
  unfold visit
  split
  · exact h
  · next a ha =>
    dsimp only
    split
    · exact h
    · next j _ =>
      split
      · exact h
      · next b hb =>
        split
        · next ok =>
          apply merge_sound h
          simp only [term, ha, hb]
          exact congruent_sound h _ _ _ _ ok
        · exact h

private theorem drain_sound :
    (n : Nat) → (s : State) → (todo : List Nat) → Sound G E U rows s.roots →
      Sound G E U rows (drain rows n s todo).roots
  | 0, _, _, h | _+1, _, [], h => h
  | n+1, s, i :: todo, h => by
    rw [drain]
    exact drain_sound n _ _ (visit_sound h i todo)

theorem test_sound (A : CamArena) (verified : Array (Nat × Nat))
    (valid : ∀ (idx : Nat) (p : Nat × Nat), verified[idx]? = some p →
      ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧ ConvRelIn G E U lhs rhs)
    (l r : Nat) (lhs rhs : ABT) (data : Rows × Array Nat)
    (ok : test A verified l r lhs rhs data = true) : ConvRelIn G E U lhs rhs := by
  obtain ⟨rs, ids⟩ := data
  have inv : Sound G E U rs (close A rs ids verified) :=
    drain_sound _ _ _ (seed_sound A ids verified valid _ _ (start_sound G E U rs))
  unfold test at ok
  dsimp only at ok
  split at ok
  · simp only [Bool.and_eq_true] at ok
    rw [← eq_of_abtEq ok.1.1, ← eq_of_abtEq ok.1.2]
    exact inv.same ok.2
  · cases ok

end Sweep

/-- A successful sweep relates its endpoints in the same guard profile
as the verified prefix. No ordering or child-closure premise on the arena. -/
theorem sweepCong_sound (A : CamArena) {G : ConvGuard} (E : GlobalEnv) (U : UnfoldSet)
    (verified : Array (Nat × Nat))
    (hValid : ∀ (idx : Nat) (p : Nat × Nat), verified[idx]? = some p →
      ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧ ConvRelIn G E U lhs rhs)
    (lhsH rhsH : Nat)
    (hOk : checkSweepCong A verified lhsH rhsH = true) :
    ∃ lhs rhs, arenaGet? A lhsH = some lhs ∧ arenaGet? A rhsH = some rhs ∧ ConvRelIn G E U lhs rhs := by
  unfold checkSweepCong at hOk
  split at hOk
  · next lhs rhs hl hr =>
    refine ⟨lhs, rhs, hl, hr, ?_⟩
    rcases Bool.or_eq_true_iff.mp hOk with direct | sweep
    · unfold lastCong at direct
      split at direct
      · next op xs op' ys =>
        split at direct
        · next eq =>
          subst op'
          exact .congNode op (checkConvTapeKids_sound A E U verified hValid _ _ _ direct)
        · cases direct
      · cases direct
    · exact Sweep.test_sound A verified hValid _ _ lhs rhs _ sweep
  · cases hOk

theorem checkSweepCong_sound (A : CamArena) {G : ConvGuard} (E : GlobalEnv) (U : UnfoldSet)
    (verified : Array (Nat × Nat))
    (hValid : ∀ (idx : Nat) (p : Nat × Nat), verified[idx]? = some p →
      ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧ ConvRelIn G E U lhs rhs)
    (lhsH rhsH : Nat)
    (hOk : checkSweepCong A verified lhsH rhsH = true) :
    ∃ lhs rhs, arenaGet? A lhsH = some lhs ∧ arenaGet? A rhsH = some rhs ∧ ConvRelIn G E U lhs rhs :=
  sweepCong_sound A E U verified hValid lhsH rhsH hOk

/-- 6-node concrete `CamArena` hosting a shared diamond conversion `(2 + 3) + (2 + 3) ↝ 5 + 5 ↝ 10`. -/
@[expose] def diamondConvArena : CamArena where
  size := 6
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
    | 4 => lit10
    | _ => lit2
  noDupNodes := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => rfl
    | 0, 1 | 0, 2 | 0, 3 | 0, 4
    | 1, 0 | 1, 2 | 1, 3 | 1, 4
    | 2, 0 | 2, 1 | 2, 3 | 2, 4
    | 3, 0 | 3, 1 | 3, 2 | 3, 4
    | 4, 0 | 4, 1 | 4, 2 | 4, 3
    | 0, 5 | 1, 5 | 2, 5 | 3, 5 | 4, 5
    | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 => cases hEq
    | _ + 6, _ => omega
    | _, _ + 6 => omega

end Aurora.Core.Judge

end
