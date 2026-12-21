module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec.SweepSound
public import Aurora.Core.JudgeSpec.PrimSound

-- Match the executable’s eliminators in the reduction proofs below.
set_option backward.match.sparseCases false

public section

namespace Aurora.Core.Judge

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Proof.PresSquares

/-- The side conditions of a guard profile, read off one tape instruction.
An instruction whose operands are absent is refused by the checker itself. -/
@[expose] def stepGuard (G : ConvGuard) (A : CamArena) (E : GlobalEnv) : ConvTapeStep → Bool
  | .betaCut _ _ _ prodH _ _ =>
    match arenaGet? A prodH with
    | some prod => G.beta prod
    | none => true
  | .deltaUnfold sym _ _ =>
    match E sym.id with
    | some (body, _) => G.delta body
    | none => true
  | .normPolyEq _ _ => G.ring
  | _ => true

/-- A tape stays inside a guard profile when every instruction does. -/
@[expose] def tapeGuard (G : ConvGuard) (A : CamArena) (E : GlobalEnv)
    (tape : Array ConvTapeStep) : Bool :=
  tape.all (stepGuard G A E)

theorem stepGuard_kernel (A : CamArena) (E : GlobalEnv) (step : ConvTapeStep) :
    stepGuard .kernel A E step = true := by
  cases step <;> simp only [stepGuard]
  · split <;> rfl
  · split <;> rfl
  · rfl

private theorem checkConvTapeKids_sound (A : CamArena) {G : ConvGuard} (E : GlobalEnv) (U : UnfoldSet)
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
    change (match verified[idx]? with
      | none => false
      | some (cL, cR) =>
        match arenaGet? A cL, arenaGet? A cR with
        | some tL, some tR =>
          (tL == b₁) && (tR == b₂) && checkConvTapeKids A verified r₁ r₂ restIdxs
        | _, _ => false) = true at h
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

/-- One accepted tape instruction that satisfies the side conditions of a guard
profile preserves the semantic invariant of the verified prefix in that profile. -/
theorem checkConvTapeStep_sound_in (A : CamArena) {G : ConvGuard} (E : GlobalEnv) (U : UnfoldSet)
    (verified : Array (Nat × Nat))
    (hValid : ∀ (idx : Nat) (p : Nat × Nat), verified[idx]? = some p →
      ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧ ConvRelIn G E U lhs rhs)
    (step : ConvTapeStep) {p : Nat × Nat}
    (bank : Option (ConvHeaderBank A))
    (hGuard : stepGuard G A E step = true)
    (hStep : checkConvTapeStep A E U verified step bank = some p) :
    ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧ ConvRelIn G E U lhs rhs := by
  cases step with
  | refl nodeH =>
    dsimp only [checkConvTapeStep] at hStep
    cases hGet : arenaGet? A nodeH with
    | none => rw [hGet] at hStep; cases hStep
    | some t =>
      rw [hGet] at hStep
      injection hStep with hp; subst hp
      exact ⟨t, t, hGet, hGet, .refl t⟩
  | symm prevIdx =>
    dsimp only [checkConvTapeStep] at hStep
    cases hGet : verified[prevIdx]? with
    | none => rw [hGet] at hStep; cases hStep
    | some q =>
      rcases q with ⟨aH, bH⟩
      rw [hGet] at hStep
      injection hStep with hp; subst hp
      obtain ⟨a, b, hA, hB, hRel⟩ := hValid prevIdx (aH, bH) hGet
      exact ⟨b, a, hB, hA, .symm hRel⟩
  | trans leftIdx rightIdx =>
    dsimp only [checkConvTapeStep] at hStep
    cases hL : verified[leftIdx]? with
    | none => rw [hL] at hStep; cases hStep
    | some qL =>
      rcases qL with ⟨aH, b1H⟩
      rw [hL] at hStep
      cases hR : verified[rightIdx]? with
      | none => rw [hR] at hStep; cases hStep
      | some qR =>
        rcases qR with ⟨b2H, cH⟩
        rw [hR] at hStep
        dsimp only at hStep
        cases hEq : (b1H == b2H) with
        | false => simp [hEq] at hStep
        | true =>
          simp only [hEq, ↓reduceIte, Option.some.injEq] at hStep
          subst hStep
          have hSameH : b1H = b2H := beq_iff_eq.mp hEq
          subst hSameH
          obtain ⟨a, b₁, hA, hB1, hRelL⟩ := hValid leftIdx (aH, b1H) hL
          obtain ⟨b₂, c, hB2, hC, hRelR⟩ := hValid rightIdx (b1H, cH) hR
          rw [hB1] at hB2; injection hB2 with hEqB; subst hEqB
          exact ⟨a, c, hA, hC, .trans hRelL hRelR⟩
  | congKids op lhsH rhsH childTapeIdxs =>
    dsimp only [checkConvTapeStep] at hStep
    cases hAL : arenaGet? A lhsH with
    | none => rw [hAL] at hStep; cases hStep
    | some tL =>
      rw [hAL] at hStep
      cases tL with
      | bvar _ => cases hStep
      | node op₁ ks₁ =>
        cases hAR : arenaGet? A rhsH with
        | none => rw [hAR] at hStep; cases hStep
        | some tR =>
          rw [hAR] at hStep
          cases tR with
          | bvar _ => cases hStep
          | node op₂ ks₂ =>
            dsimp only at hStep
            by_cases h1 : op₁ = op
            · subst op
              simp only [↓reduceDIte] at hStep
              by_cases h2 : op₂ = op₁
              · subst op₂
                simp only [↓reduceDIte] at hStep
                cases hKids : checkConvTapeKids A verified ks₁ ks₂ childTapeIdxs with
                | false => simp [hKids] at hStep
                | true =>
                  simp only [hKids, ↓reduceIte, Option.some.injEq] at hStep
                  subst hStep
                  exact ⟨.node op₁ ks₁, .node op₁ ks₂, hAL, hAR,
                    .congNode op₁ (checkConvTapeKids_sound A E U verified hValid ks₁ ks₂ childTapeIdxs hKids)⟩
              · simp [h2] at hStep
            · simp [h1] at hStep
  | betaCut pol lhsH rhsH prodH tyH consBodyH =>
    dsimp only [checkConvTapeStep] at hStep
    cases hP : arenaGet? A prodH with
    | none => rw [hP] at hStep; cases hStep
    | some prod =>
      rw [hP] at hStep
      cases hT : arenaGet? A tyH with
      | none => rw [hT] at hStep; cases hStep
      | some ty =>
        rw [hT] at hStep
        cases hC : arenaGet? A consBodyH with
        | none => rw [hC] at hStep; cases hStep
        | some consBody =>
          rw [hC] at hStep
          cases hAL : arenaGet? A lhsH with
          | none => rw [hAL] at hStep; cases hStep
          | some lhs =>
            rw [hAL] at hStep
            cases hAR : arenaGet? A rhsH with
            | none => rw [hAR] at hStep; cases hStep
            | some rhs =>
              rw [hAR] at hStep
              dsimp only at hStep
              simp only [stepGuard, hP] at hGuard
              rw [checkBetaResult_eq A bank consBodyH rhsH prod rhs consBody hC hAR] at hStep
              cases hEq : (betaCutAllowed pol prod &&
                  checkBetaInput lhs pol prod ty consBody &&
                  (rhs == substAt 0 prod consBody)) with
              | false => simp [hEq] at hStep
              | true =>
                simp only [hEq, ↓reduceIte, Option.some.injEq] at hStep
                subst hStep
                simp only [Bool.and_eq_true] at hEq
                rw [(checkBetaInput_iff _ _ _ _ _).mp hEq.1.2] at hAL
                rw [eq_of_abtEq hEq.2] at hAR
                exact ⟨_, _, hAL, hAR, .betaCut pol prod ty consBody hEq.1.1 hGuard⟩
  | deltaUnfold sym lhsH rhsH =>
    dsimp only [checkConvTapeStep] at hStep
    cases hDef : E sym.id with
    | none => rw [hDef] at hStep; cases hStep
    | some entry =>
      rcases entry with ⟨body, envSealed⟩
      rw [hDef] at hStep
      simp only [stepGuard, hDef] at hGuard
      cases hAL : arenaGet? A lhsH with
      | none => rw [hAL] at hStep; cases hStep
      | some lhs =>
        rw [hAL] at hStep
        cases hAR : arenaGet? A rhsH with
        | none => rw [hAR] at hStep; cases hStep
        | some rhs =>
          rw [hAR] at hStep
          dsimp only at hStep
          cases hCond : (((if envSealed then U sym.id else true) &&
                          (lhs == ABT.node (.Const sym) .nil)) && (rhs == body)) with
          | false => rw [hCond] at hStep; cases hStep
          | true =>
            simp only [hCond, ↓reduceIte, Option.some.injEq] at hStep
            subst hStep
            simp only [Bool.and_eq_true] at hCond
            obtain ⟨⟨hAllow, hEqL⟩, hEqR⟩ := hCond
            rw [eq_of_abtEq hEqL] at hAL
            rw [eq_of_abtEq hEqR] at hAR
            exact ⟨_, _, hAL, hAR, .deltaUnfold sym body envSealed hDef hAllow hGuard⟩
  | prim64Bin op w₁ w₂ lhsH rhsH =>
    dsimp only [checkConvTapeStep] at hStep
    cases hAL : arenaGet? A lhsH with
    | none => rw [hAL] at hStep; cases hStep
    | some lhs =>
      rw [hAL] at hStep
      cases hAR : arenaGet? A rhsH with
      | none => rw [hAR] at hStep; cases hStep
      | some rhs =>
        rw [hAR] at hStep
        dsimp only at hStep
        cases hEq : ((lhs == ABT.node (.Prim64 (.bin op))
                              (.cons 0 (.node (.Prim64 (.lit w₁)) .nil)
                                (.cons 0 (.node (.Prim64 (.lit w₂)) .nil) .nil))) &&
                     (rhs == ABT.node (.Prim64 (.lit (op.eval w₁ w₂))) .nil)) with
        | false => simp [hEq] at hStep
        | true =>
          simp only [hEq, ↓reduceIte, Option.some.injEq] at hStep
          subst hStep
          simp only [Bool.and_eq_true] at hEq
          rw [eq_of_abtEq hEq.1] at hAL
          rw [eq_of_abtEq hEq.2] at hAR
          exact ⟨_, _, hAL, hAR, .prim64Bin op w₁ w₂⟩
  | sweepCong lhsH rhsH =>
    dsimp only [checkConvTapeStep] at hStep
    cases hSw : checkSweepCong A verified lhsH rhsH with
    | false => simp [hSw] at hStep
    | true =>
      simp only [hSw, ↓reduceIte, Option.some.injEq] at hStep
      subst hStep
      exact sweepCong_sound A E U verified hValid lhsH rhsH hSw
  | normEval lhsH rhsH fuel =>
    dsimp only [checkConvTapeStep] at hStep
    cases hAL : arenaGet? A lhsH with
    | none => rw [hAL] at hStep; cases hStep
    | some lhs =>
      rw [hAL] at hStep
      cases hAR : arenaGet? A rhsH with
      | none => rw [hAR] at hStep; cases hStep
      | some rhs =>
        rw [hAR] at hStep
        dsimp only at hStep
        cases hEL : evalPrim64 fuel lhs with
        | none => rw [hEL] at hStep; cases hStep
        | some w₁ =>
          rw [hEL] at hStep
          cases hER : evalPrim64 fuel rhs with
          | none => rw [hER] at hStep; cases hStep
          | some w₂ =>
            rw [hER] at hStep
            dsimp only at hStep
            cases hEq : decide (w₁ = w₂) with
            | false => simp [hEq] at hStep
            | true =>
              simp only [hEq, ↓reduceIte, Option.some.injEq] at hStep
              subst hStep
              exact ⟨lhs, rhs, hAL, hAR, normEval_sound (G := G) E U fuel lhs rhs hEL hER (of_decide_eq_true hEq)⟩
  | normPolyEq lhsH rhsH =>
    dsimp only [checkConvTapeStep] at hStep
    cases hAL : arenaGet? A lhsH with
    | none => rw [hAL] at hStep; cases hStep
    | some lhs =>
      rw [hAL] at hStep
      cases hAR : arenaGet? A rhsH with
      | none => rw [hAR] at hStep; cases hStep
      | some rhs =>
        rw [hAR] at hStep
        dsimp only at hStep
        cases hEq : normPolyEq lhs rhs with
        | false => simp [hEq] at hStep
        | true =>
          simp only [hEq, ↓reduceIte, Option.some.injEq] at hStep
          subst hStep
          exact ⟨lhs, rhs, hAL, hAR, normPolyEq_sound_in hGuard E U lhs rhs hEq⟩

/-- One accepted tape instruction preserves the semantic invariant of the verified prefix. -/
theorem checkConvTapeStep_sound (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (verified : Array (Nat × Nat))
    (hValid : ∀ (idx : Nat) (p : Nat × Nat), verified[idx]? = some p →
      ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧ ConvRel E U lhs rhs)
    (step : ConvTapeStep) {p : Nat × Nat}
    (bank : Option (ConvHeaderBank A))
    (hStep : checkConvTapeStep A E U verified step bank = some p) :
    ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧ ConvRel E U lhs rhs :=
  checkConvTapeStep_sound_in A E U verified hValid step bank (stepGuard_kernel A E step) hStep

private theorem runConvTapeCached_sound (A : CamArena) {G : ConvGuard} (E : GlobalEnv) (U : UnfoldSet)
    (bank : ConvHeaderBank A) (tape : Array ConvTapeStep)
    (hGuard : ∀ (i : Nat) (step : ConvTapeStep), tape[i]? = some step →
      stepGuard G A E step = true) :
    (rem : Nat) → (verified finalArr : Array (Nat × Nat)) →
    (∀ (idx : Nat) (p : Nat × Nat), verified[idx]? = some p →
      ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧ ConvRelIn G E U lhs rhs) →
    runConvTapeCached A E U bank tape rem verified = some finalArr →
    ∀ (idx : Nat) (p : Nat × Nat), finalArr[idx]? = some p →
      ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧ ConvRelIn G E U lhs rhs
  | 0, verified, finalArr, hValid, hRun => by
    unfold runConvTapeCached at hRun
    injection hRun with hEq; subst hEq
    exact hValid
  | rem + 1, verified, finalArr, hValid, hRun => by
    unfold runConvTapeCached at hRun
    dsimp only at hRun
    cases hTape : tape[tape.size - (rem + 1)]? with
    | none => rw [hTape] at hRun; cases hRun
    | some step =>
      rw [hTape] at hRun
      dsimp only at hRun
      cases hStep : checkConvTapeStep A E U verified step (some bank) with
      | none => rw [hStep] at hRun; cases hRun
      | some pair =>
        rw [hStep] at hRun
        have hPairSound := checkConvTapeStep_sound_in A E U verified hValid step (some bank)
          (hGuard _ step hTape) hStep
        have hPushValid : ∀ (idx : Nat) (p : Nat × Nat), (verified.push pair)[idx]? = some p →
            ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧ ConvRelIn G E U lhs rhs := by
          intro idx p hIdx
          by_cases hLt : idx < verified.size
          · rw [Array.getElem?_push_lt hLt, ← Array.getElem?_eq_getElem hLt] at hIdx
            exact hValid idx p hIdx
          · by_cases hEq : idx = verified.size
            · subst hEq
              rw [Array.getElem?_push_size] at hIdx
              injection hIdx with hp; subst hp
              exact hPairSound
            · have hGt : verified.size < idx := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hLt) (Ne.symm hEq)
              have hGe : (verified.push pair).size ≤ idx := by
                simp only [Array.size_push]; omega
              rw [Array.getElem?_eq_none hGe] at hIdx
              cases hIdx
        exact runConvTapeCached_sound A E U bank tape hGuard rem (verified.push pair) finalArr hPushValid hRun

/-- Every handle pair accepted by `checkConvTape` on a tape that stays inside
a guard profile resolves in the arena to terms convertible in that profile. -/
theorem checkConvTape_sound_in (A : CamArena) {G : ConvGuard} (E : GlobalEnv) (U : UnfoldSet)
    (tape : Array ConvTapeStep) (hGuard : tapeGuard G A E tape = true) {lhsH rhsH : Nat}
    (hOk : checkConvTape A E U tape = some (lhsH, rhsH)) :
    ∃ lhs rhs,
      arenaGet? A lhsH = some lhs ∧
      arenaGet? A rhsH = some rhs ∧
      ConvRelIn G E U lhs rhs := by
  have steps : ∀ (i : Nat) (step : ConvTapeStep), tape[i]? = some step →
      stepGuard G A E step = true := by
    intro i step hi
    obtain ⟨lt, eq⟩ := Array.getElem?_eq_some_iff.mp hi
    rw [← eq]
    exact Array.all_eq_true.mp hGuard i lt
  unfold checkConvTape at hOk
  cases hLoop : runConvTapeLoop A E U tape tape.size #[] with
  | none => rw [hLoop] at hOk; cases hOk
  | some finalArr =>
    rw [hLoop] at hOk
    have hEmptyValid : ∀ (idx : Nat) (p : Nat × Nat), (#[] : Array (Nat × Nat))[idx]? = some p →
        ∃ lhs rhs, arenaGet? A p.1 = some lhs ∧ arenaGet? A p.2 = some rhs ∧
          ConvRelIn G E U lhs rhs := by
      intro idx p h; cases h
    have hAll := runConvTapeCached_sound A E U (convHeaders A) tape steps tape.size #[] finalArr
      hEmptyValid hLoop
    unfold Array.back? at hOk
    exact hAll (finalArr.size - 1) (lhsH, rhsH) hOk

theorem tapeGuard_kernel (A : CamArena) (E : GlobalEnv) (tape : Array ConvTapeStep) :
    tapeGuard .kernel A E tape = true :=
  Array.all_eq_true.mpr fun _ _ => stepGuard_kernel A E _

/-- **$O(|C|)$ Bottom-Up Conversion Tape Soundness (`checkConvTape_sound`):**
Every `(lhsH, rhsH)` handle pair accepted by `checkConvTape` resolves in `A : CamArena` to
valid terms `(lhs, rhs)` satisfying `ConvRel E U lhs rhs`. -/
theorem checkConvTape_sound (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (tape : Array ConvTapeStep) {lhsH rhsH : Nat}
    (hOk : checkConvTape A E U tape = some (lhsH, rhsH)) :
    ∃ lhs rhs,
      arenaGet? A lhsH = some lhs ∧
      arenaGet? A rhsH = some rhs ∧
      ConvRel E U lhs rhs :=
  checkConvTape_sound_in A E U tape (tapeGuard_kernel A E tape) hOk

end Aurora.Core.Judge

end
