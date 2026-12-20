module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec.ConvTapeSound

public section

namespace Aurora.Core.Judge

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Proof.PresSquares

/-- A pending addition and its value occupy successive slots of the same
arena. Producer-focused cuts require evaluation first, while a negative
cut substitutes the original computation. -/
theorem betaCut_polarity_witness :
    let E : GlobalEnv := fun _ => none
    let U : UnfoldSet := fun _ => false
    let check := fun p i => checkConvDag diamondConvArena E U [.betaCut p i 1 4] 1 0
    check .pos 0 = none ∧ check .need 0 = none ∧
    (check .neg 0).isSome = true ∧
    (check .pos 1).isSome = true ∧ (check .need 1).isSome = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Closed Non-Degenerate Diamond-Sharing Witness (`convTape_diamond_sharing_witness`):**
Step 0 verifies `2 + 3 ↝ 5` ONCE; Step 1 reuses Step 0 **twice** (`[0, 0]`) via $O(1)$ array lookup
to prove `(2 + 3) + (2 + 3) ↝ 5 + 5`; Step 2 proves `5 + 5 ↝ 10`; Step 3 links them by $O(1)$
handle equality (`3 == 3`) to establish `ConvRel (fun _ => none) (fun _ => false) (2+3)+(2+3) 10`. -/
theorem convTape_diamond_sharing_witness :
    let tape : Array ConvTapeStep :=
      #[ .prim64Bin .add 2 3 0 1,
         .congKids (.Prim64 (.bin .add)) 2 3 [0, 0],
         .prim64Bin .add 5 5 3 4,
         .trans 1 2 ]
    checkConvTape diamondConvArena (fun _ => none) (fun _ => false) tape = some (2, 4) ∧
    ConvRel (fun _ => none) (fun _ => false)
      (diamondConvArena.nodeAt ⟨2, by decide⟩)
      (diamondConvArena.nodeAt ⟨4, by decide⟩) := by
  have h0 :
      checkConvTapeStep diamondConvArena (fun _ => none) (fun _ => false) #[]
        (.prim64Bin .add 2 3 0 1) (some (convHeaders diamondConvArena)) = some (0, 1) := by
    unfold checkConvTapeStep; dsimp only
    have hA0 : arenaGet? diamondConvArena 0 = some (diamondConvArena.nodeAt ⟨0, by decide⟩) := rfl
    have hA1 : arenaGet? diamondConvArena 1 = some (diamondConvArena.nodeAt ⟨1, by decide⟩) := rfl
    rw [hA0, hA1]; dsimp only
    have hEqL : (diamondConvArena.nodeAt ⟨0, by decide⟩ ==
      ABT.node (.Prim64 (.bin .add))
        (.cons 0 (.node (.Prim64 (.lit 2)) .nil) (.cons 0 (.node (.Prim64 (.lit 3)) .nil) .nil))) = true :=
      abtEq_refl _
    have hEqR : (diamondConvArena.nodeAt ⟨1, by decide⟩ ==
      ABT.node (.Prim64 (.lit (BinPrim64.add.eval 2 3))) .nil) = true :=
      abtEq_refl _
    simp only [hEqL, hEqR, Bool.and_self, ↓reduceIte]
  have h1 :
      checkConvTapeStep diamondConvArena (fun _ => none) (fun _ => false) #[(0, 1)]
        (.congKids (.Prim64 (.bin .add)) 2 3 [0, 0]) (some (convHeaders diamondConvArena)) = some (2, 3) := by
    unfold checkConvTapeStep; dsimp only
    let add23 : ABT := diamondConvArena.nodeAt ⟨0, by decide⟩
    let lit5  : ABT := diamondConvArena.nodeAt ⟨1, by decide⟩
    have hA2 : arenaGet? diamondConvArena 2 =
        some (ABT.node (.Prim64 (.bin .add)) (.cons 0 add23 (.cons 0 add23 .nil))) := rfl
    have hA3 : arenaGet? diamondConvArena 3 =
        some (ABT.node (.Prim64 (.bin .add)) (.cons 0 lit5 (.cons 0 lit5 .nil))) := rfl
    rw [hA2, hA3]
    simp only [↓reduceDIte]
    have hKids :
        checkConvTapeKids diamondConvArena #[(0, 1)]
          (.cons 0 add23 (.cons 0 add23 .nil))
          (.cons 0 lit5 (.cons 0 lit5 .nil))
          [0, 0] = true := by
      have hG0 : (#[(0, 1)] : Array (Nat × Nat))[0]? = some (0, 1) := rfl
      have hA0 : arenaGet? diamondConvArena 0 = some add23 := rfl
      have hA1 : arenaGet? diamondConvArena 1 = some lit5 := rfl
      have he0 : (add23 == add23) = true := abtEq_refl _
      have he1 : (lit5 == lit5) = true := abtEq_refl _
      change (match (#[(0, 1)] : Array (Nat × Nat))[0]? with
        | none => false
        | some (cL, cR) =>
          match arenaGet? diamondConvArena cL, arenaGet? diamondConvArena cR with
          | some tL, some tR =>
            (tL == add23) && (tR == lit5) &&
              checkConvTapeKids diamondConvArena #[(0, 1)] (.cons 0 add23 .nil) (.cons 0 lit5 .nil) [0]
          | _, _ => false) = true
      rw [hG0]; dsimp only; rw [hA0, hA1]; dsimp only; rw [he0, he1]
      simp only [Bool.and_self, Bool.true_and]
      change (match (#[(0, 1)] : Array (Nat × Nat))[0]? with
        | none => false
        | some (cL, cR) =>
          match arenaGet? diamondConvArena cL, arenaGet? diamondConvArena cR with
          | some tL, some tR =>
            (tL == add23) && (tR == lit5) &&
              checkConvTapeKids diamondConvArena #[(0, 1)] .nil .nil []
          | _, _ => false) = true
      rw [hG0]; dsimp only; rw [hA0, hA1]; dsimp only; rw [he0, he1]
      rfl
    exact ite_eq_left_iff.mpr (fun hF => absurd hKids hF)
  have h2 :
      checkConvTapeStep diamondConvArena (fun _ => none) (fun _ => false) #[(0, 1), (2, 3)]
        (.prim64Bin .add 5 5 3 4) (some (convHeaders diamondConvArena)) = some (3, 4) := by
    unfold checkConvTapeStep; dsimp only
    have hA3 : arenaGet? diamondConvArena 3 = some (diamondConvArena.nodeAt ⟨3, by decide⟩) := rfl
    have hA4 : arenaGet? diamondConvArena 4 = some (diamondConvArena.nodeAt ⟨4, by decide⟩) := rfl
    rw [hA3, hA4]; dsimp only
    have hEqL : (diamondConvArena.nodeAt ⟨3, by decide⟩ ==
      ABT.node (.Prim64 (.bin .add))
        (.cons 0 (.node (.Prim64 (.lit 5)) .nil) (.cons 0 (.node (.Prim64 (.lit 5)) .nil) .nil))) = true :=
      abtEq_refl _
    have hEqR : (diamondConvArena.nodeAt ⟨4, by decide⟩ ==
      ABT.node (.Prim64 (.lit (BinPrim64.add.eval 5 5))) .nil) = true :=
      abtEq_refl _
    simp only [hEqL, hEqR, Bool.and_self, ↓reduceIte]
  have h3 :
      checkConvTapeStep diamondConvArena (fun _ => none) (fun _ => false) #[(0, 1), (2, 3), (3, 4)]
        (.trans 1 2) (some (convHeaders diamondConvArena)) = some (2, 4) := rfl
  let tape : Array ConvTapeStep :=
    #[ .prim64Bin .add 2 3 0 1,
       .congKids (.Prim64 (.bin .add)) 2 3 [0, 0],
       .prim64Bin .add 5 5 3 4,
       .trans 1 2 ]
  have ht0 : tape[tape.size - 4]? = some (.prim64Bin .add 2 3 0 1) := rfl
  have ht1 : tape[tape.size - 3]? = some (.congKids (.Prim64 (.bin .add)) 2 3 [0, 0]) := rfl
  have ht2 : tape[tape.size - 2]? = some (.prim64Bin .add 5 5 3 4) := rfl
  have ht3 : tape[tape.size - 1]? = some (.trans 1 2) := rfl
  have hp1 : (#[] : Array (Nat × Nat)).push (0, 1) = #[(0, 1)] := rfl
  have hp2 : (#[(0, 1)] : Array (Nat × Nat)).push (2, 3) = #[(0, 1), (2, 3)] := rfl
  have hp3 : (#[(0, 1), (2, 3)] : Array (Nat × Nat)).push (3, 4) = #[(0, 1), (2, 3), (3, 4)] := rfl
  have hOk :
      checkConvTape diamondConvArena (fun _ => none) (fun _ => false) tape = some (2, 4) := by
    unfold checkConvTape
    change (match runConvTapeLoop diamondConvArena (fun _ => none) (fun _ => false) tape 4 #[] with
      | none => none
      | some verified => verified.back?) = some (2, 4)
    unfold runConvTapeLoop
    unfold runConvTapeCached; dsimp only; rw [ht0]; dsimp only; rw [h0]; dsimp only; rw [hp1]
    unfold runConvTapeCached; dsimp only; rw [ht1]; dsimp only; rw [h1]; dsimp only; rw [hp2]
    unfold runConvTapeCached; dsimp only; rw [ht2]; dsimp only; rw [h2]; dsimp only; rw [hp3]
    unfold runConvTapeCached; dsimp only; rw [ht3]; dsimp only; rw [h3]; dsimp only
    rfl
  refine ⟨hOk, ?_⟩
  obtain ⟨lhs, rhs, hL, hR, hRel⟩ :=
    checkConvTape_sound diamondConvArena (fun _ => none) (fun _ => false) _ hOk
  have hL2 : lhs = diamondConvArena.nodeAt ⟨2, by decide⟩ := by
    unfold arenaGet? at hL
    have hlt : 2 < diamondConvArena.size := by decide
    simp only [hlt, ↓reduceDIte, Option.some.injEq] at hL
    exact hL.symm
  have hR4 : rhs = diamondConvArena.nodeAt ⟨4, by decide⟩ := by
    unfold arenaGet? at hR
    have hlt : 4 < diamondConvArena.size := by decide
    simp only [hlt, ↓reduceDIte, Option.some.injEq] at hR
    exact hR.symm
  rw [← hL2, ← hR4]
  exact hRel

/-- **Closed `.sweepCong` Witness (`convTape_sweepCong_diamond_witness`):**
Replaces `.congKids` + `.refl` boilerplate on `diamondConvArena` with ONE `.sweepCong 2 3` opcode
after verifying `2 + 3 ↝ 5` once. -/
theorem convTape_sweepCong_diamond_witness :
    let tape : Array ConvTapeStep :=
      #[ .prim64Bin .add 2 3 0 1,
         .sweepCong 2 3,
         .prim64Bin .add 5 5 3 4,
         .trans 1 2 ]
    checkConvTape diamondConvArena (fun _ => none) (fun _ => false) tape = some (2, 4) ∧
    ConvRel (fun _ => none) (fun _ => false)
      (diamondConvArena.nodeAt ⟨2, by decide⟩)
      (diamondConvArena.nodeAt ⟨4, by decide⟩) := by
  have h0 :
      checkConvTapeStep diamondConvArena (fun _ => none) (fun _ => false) #[]
        (.prim64Bin .add 2 3 0 1) (some (convHeaders diamondConvArena)) = some (0, 1) := by
    unfold checkConvTapeStep; dsimp only
    have hA0 : arenaGet? diamondConvArena 0 = some (diamondConvArena.nodeAt ⟨0, by decide⟩) := rfl
    have hA1 : arenaGet? diamondConvArena 1 = some (diamondConvArena.nodeAt ⟨1, by decide⟩) := rfl
    rw [hA0, hA1]; dsimp only
    have hEqL : (diamondConvArena.nodeAt ⟨0, by decide⟩ ==
      ABT.node (.Prim64 (.bin .add))
        (.cons 0 (.node (.Prim64 (.lit 2)) .nil) (.cons 0 (.node (.Prim64 (.lit 3)) .nil) .nil))) = true :=
      abtEq_refl _
    have hEqR : (diamondConvArena.nodeAt ⟨1, by decide⟩ ==
      ABT.node (.Prim64 (.lit (BinPrim64.add.eval 2 3))) .nil) = true :=
      abtEq_refl _
    simp only [hEqL, hEqR, Bool.and_self, ↓reduceIte]
  have hSw : checkSweepCong diamondConvArena #[(0, 1)] 2 3 = true := by
    unfold checkSweepCong
    have hA2 : arenaGet? diamondConvArena 2 = some (diamondConvArena.nodeAt ⟨2, by decide⟩) := rfl
    have hA3 : arenaGet? diamondConvArena 3 = some (diamondConvArena.nodeAt ⟨3, by decide⟩) := rfl
    rw [hA2, hA3]; dsimp only
    have hCong23 : abtCongUnderUF diamondConvArena (ufSeedPairs diamondConvArena #[(0, 1)])
        (diamondConvArena.nodeAt ⟨2, by decide⟩) (diamondConvArena.nodeAt ⟨3, by decide⟩) = true := by
      have hSeed : ufSeedPairs diamondConvArena #[(0, 1)] = #[1, 1, 2, 3, 4] := rfl
      rw [hSeed]
      have hKid : abtCongUnderUF diamondConvArena #[1, 1, 2, 3, 4]
          (diamondConvArena.nodeAt ⟨0, by decide⟩) (diamondConvArena.nodeAt ⟨1, by decide⟩) = true := by
        unfold abtCongUnderUF
        have hNe : abtEq (diamondConvArena.nodeAt ⟨0, by decide⟩) (diamondConvArena.nodeAt ⟨1, by decide⟩) = false := by
          cases h : abtEq (diamondConvArena.nodeAt ⟨0, by decide⟩) (diamondConvArena.nodeAt ⟨1, by decide⟩) with
          | false => rfl
          | true => cases eq_of_abtEq h
        rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hF0 : findArenaHandle diamondConvArena (diamondConvArena.nodeAt ⟨0, by decide⟩) = some 0 := by
          change findArenaHandleLoop diamondConvArena (diamondConvArena.nodeAt ⟨0, by decide⟩) 5 = some 0
          unfold findArenaHandleLoop
          change (match arenaGet? diamondConvArena 0 with
            | some u => if abtEq u (diamondConvArena.nodeAt ⟨0, by decide⟩) = true then some 0
                        else findArenaHandleLoop diamondConvArena (diamondConvArena.nodeAt ⟨0, by decide⟩) 4
            | none => findArenaHandleLoop diamondConvArena (diamondConvArena.nodeAt ⟨0, by decide⟩) 4) = some 0
          have hA0 : arenaGet? diamondConvArena 0 = some (diamondConvArena.nodeAt ⟨0, by decide⟩) := rfl
          rw [hA0]; dsimp only; rw [abtEq_refl]; rfl
        have hF1 : findArenaHandle diamondConvArena (diamondConvArena.nodeAt ⟨1, by decide⟩) = some 1 := by
          change findArenaHandleLoop diamondConvArena (diamondConvArena.nodeAt ⟨1, by decide⟩) 5 = some 1
          unfold findArenaHandleLoop
          change (match arenaGet? diamondConvArena 0 with
            | some u => if abtEq u (diamondConvArena.nodeAt ⟨1, by decide⟩) = true then some 0
                        else findArenaHandleLoop diamondConvArena (diamondConvArena.nodeAt ⟨1, by decide⟩) 4
            | none => findArenaHandleLoop diamondConvArena (diamondConvArena.nodeAt ⟨1, by decide⟩) 4) = some 1
          have hA0 : arenaGet? diamondConvArena 0 = some (diamondConvArena.nodeAt ⟨0, by decide⟩) := rfl
          have hA1 : arenaGet? diamondConvArena 1 = some (diamondConvArena.nodeAt ⟨1, by decide⟩) := rfl
          rw [hA0]; dsimp only; rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
          unfold findArenaHandleLoop
          change (match arenaGet? diamondConvArena 1 with
            | some u => if abtEq u (diamondConvArena.nodeAt ⟨1, by decide⟩) = true then some 1
                        else findArenaHandleLoop diamondConvArena (diamondConvArena.nodeAt ⟨1, by decide⟩) 3
            | none => findArenaHandleLoop diamondConvArena (diamondConvArena.nodeAt ⟨1, by decide⟩) 3) = some 1
          rw [hA1]; dsimp only; rw [abtEq_refl]; rfl
        have hHit01 : ufHitCond diamondConvArena #[1, 1, 2, 3, 4]
            (diamondConvArena.nodeAt ⟨0, by decide⟩) (diamondConvArena.nodeAt ⟨1, by decide⟩) = true := by
          unfold ufHitCond; rw [hF0, hF1]; rfl
        rw [hHit01]; rfl
      unfold abtCongUnderUF
      have hNe23 : abtEq (diamondConvArena.nodeAt ⟨2, by decide⟩) (diamondConvArena.nodeAt ⟨3, by decide⟩) = false := by
        cases h : abtEq (diamondConvArena.nodeAt ⟨2, by decide⟩) (diamondConvArena.nodeAt ⟨3, by decide⟩) with
        | false => rfl
        | true => cases eq_of_abtEq h
      rw [hNe23]; simp only [Bool.false_eq_true, ↓reduceIte]
      cases ufHitCond diamondConvArena #[1, 1, 2, 3, 4]
          (diamondConvArena.nodeAt ⟨2, by decide⟩) (diamondConvArena.nodeAt ⟨3, by decide⟩) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hN2 : diamondConvArena.nodeAt ⟨2, by decide⟩ =
            ABT.node (.Prim64 (.bin .add))
              (.cons 0 (diamondConvArena.nodeAt ⟨0, by decide⟩)
                (.cons 0 (diamondConvArena.nodeAt ⟨0, by decide⟩) .nil)) := rfl
        have hN3 : diamondConvArena.nodeAt ⟨3, by decide⟩ =
            ABT.node (.Prim64 (.bin .add))
              (.cons 0 (diamondConvArena.nodeAt ⟨1, by decide⟩)
                (.cons 0 (diamondConvArena.nodeAt ⟨1, by decide⟩) .nil)) := rfl
        rw [hN2, hN3]
        simp only [↓reduceDIte]
        have hStep1 :
            ∀ {ks : List Nat} (k : Nat) (b₁ b₂ : ABT) (r₁ r₂ : ScopedKids ks),
              abtKidsCongUnderUF diamondConvArena #[1, 1, 2, 3, 4] (.cons k b₁ r₁) (.cons k b₂ r₂) =
                (abtCongUnderUF diamondConvArena #[1, 1, 2, 3, 4] b₁ b₂ &&
                 abtKidsCongUnderUF diamondConvArena #[1, 1, 2, 3, 4] r₁ r₂) := by
          intro ks k b₁ b₂ r₁ r₂; rfl
        have hStep0 : abtKidsCongUnderUF diamondConvArena #[1, 1, 2, 3, 4] .nil .nil = true := rfl
        exact (hStep1 0 _ _ _ _).trans
          (by rw [hKid, Bool.true_and]; exact (hStep1 0 _ _ _ _).trans (by rw [hKid, hStep0]; rfl))
    simp only [hCong23, Bool.or_true, Bool.true_or]
  have h1 :
      checkConvTapeStep diamondConvArena (fun _ => none) (fun _ => false) #[(0, 1)]
        (.sweepCong 2 3) (some (convHeaders diamondConvArena)) = some (2, 3) := by
    unfold checkConvTapeStep; dsimp only; rw [hSw]; rfl
  have h2 :
      checkConvTapeStep diamondConvArena (fun _ => none) (fun _ => false) #[(0, 1), (2, 3)]
        (.prim64Bin .add 5 5 3 4) (some (convHeaders diamondConvArena)) = some (3, 4) := by
    unfold checkConvTapeStep; dsimp only
    have hA3 : arenaGet? diamondConvArena 3 = some (diamondConvArena.nodeAt ⟨3, by decide⟩) := rfl
    have hA4 : arenaGet? diamondConvArena 4 = some (diamondConvArena.nodeAt ⟨4, by decide⟩) := rfl
    rw [hA3, hA4]; dsimp only
    have hEqL : (diamondConvArena.nodeAt ⟨3, by decide⟩ ==
      ABT.node (.Prim64 (.bin .add))
        (.cons 0 (.node (.Prim64 (.lit 5)) .nil) (.cons 0 (.node (.Prim64 (.lit 5)) .nil) .nil))) = true :=
      abtEq_refl _
    have hEqR : (diamondConvArena.nodeAt ⟨4, by decide⟩ ==
      ABT.node (.Prim64 (.lit (BinPrim64.add.eval 5 5))) .nil) = true :=
      abtEq_refl _
    simp only [hEqL, hEqR, Bool.and_self, ↓reduceIte]
  have h3 :
      checkConvTapeStep diamondConvArena (fun _ => none) (fun _ => false) #[(0, 1), (2, 3), (3, 4)]
        (.trans 1 2) (some (convHeaders diamondConvArena)) = some (2, 4) := rfl
  let tape : Array ConvTapeStep :=
    #[ .prim64Bin .add 2 3 0 1,
       .sweepCong 2 3,
       .prim64Bin .add 5 5 3 4,
       .trans 1 2 ]
  have ht0 : tape[tape.size - 4]? = some (.prim64Bin .add 2 3 0 1) := rfl
  have ht1 : tape[tape.size - 3]? = some (.sweepCong 2 3) := rfl
  have ht2 : tape[tape.size - 2]? = some (.prim64Bin .add 5 5 3 4) := rfl
  have ht3 : tape[tape.size - 1]? = some (.trans 1 2) := rfl
  have hp1 : (#[] : Array (Nat × Nat)).push (0, 1) = #[(0, 1)] := rfl
  have hp2 : (#[(0, 1)] : Array (Nat × Nat)).push (2, 3) = #[(0, 1), (2, 3)] := rfl
  have hp3 : (#[(0, 1), (2, 3)] : Array (Nat × Nat)).push (3, 4) = #[(0, 1), (2, 3), (3, 4)] := rfl
  have hOk :
      checkConvTape diamondConvArena (fun _ => none) (fun _ => false) tape = some (2, 4) := by
    unfold checkConvTape
    change (match runConvTapeLoop diamondConvArena (fun _ => none) (fun _ => false) tape 4 #[] with
      | none => none
      | some verified => verified.back?) = some (2, 4)
    unfold runConvTapeLoop
    unfold runConvTapeCached; dsimp only; rw [ht0]; dsimp only; rw [h0]; dsimp only; rw [hp1]
    unfold runConvTapeCached; dsimp only; rw [ht1]; dsimp only; rw [h1]; dsimp only; rw [hp2]
    unfold runConvTapeCached; dsimp only; rw [ht2]; dsimp only; rw [h2]; dsimp only; rw [hp3]
    unfold runConvTapeCached; dsimp only; rw [ht3]; dsimp only; rw [h3]; dsimp only
    rfl
  refine ⟨hOk, ?_⟩
  obtain ⟨lhs, rhs, hL, hR, hRel⟩ :=
    checkConvTape_sound diamondConvArena (fun _ => none) (fun _ => false) _ hOk
  obtain ⟨_, hL2⟩ := arenaGet?_some_lt hL
  obtain ⟨_, hR4⟩ := arenaGet?_some_lt hR
  rw [hL2, hR4]
  exact hRel

/-- **Closed 1-Step `.normEval` Collapse Witness (`convTape_normEval_witness`):**
Collapses the entire `(2 + 3) + (2 + 3) ↝ 10` diamond derivation into ONE `.normEval 2 4 4` step. -/
theorem convTape_normEval_witness :
    let tape : Array ConvTapeStep := #[ .normEval 2 4 4 ]
    checkConvTape diamondConvArena (fun _ => none) (fun _ => false) tape = some (2, 4) ∧
    ConvRel (fun _ => none) (fun _ => false)
      (diamondConvArena.nodeAt ⟨2, by decide⟩)
      (diamondConvArena.nodeAt ⟨4, by decide⟩) := by
  have hOk :
      checkConvTape diamondConvArena (fun _ => none) (fun _ => false) #[ .normEval 2 4 4 ] =
        some (2, 4) := by
    rfl
  refine ⟨hOk, ?_⟩
  obtain ⟨lhs, rhs, hL, hR, hRel⟩ :=
    checkConvTape_sound diamondConvArena (fun _ => none) (fun _ => false) _ hOk
  obtain ⟨_, hL2⟩ := arenaGet?_some_lt hL
  obtain ⟨_, hR4⟩ := arenaGet?_some_lt hR
  rw [hL2, hR4]
  exact hRel

/-- 2-node symbolic `CamArena` hosting open ring terms `(x + y) * z` and `z * y + z * x` over
opaque variables `.bvar 0, .bvar 1, .bvar 2`. -/
@[expose] def polyRingArena : CamArena where
  size := 2
  nodeAt := fun i =>
    let x : ABT := .bvar 0
    let y : ABT := .bvar 1
    let z : ABT := .bvar 2
    let lhs : ABT := mkPrimBin .mul (mkPrimBin .add x y) z
    let rhs : ABT := mkPrimBin .add (mkPrimBin .mul z y) (mkPrimBin .mul z x)
    match i.val with
    | 0 => lhs
    | _ => rhs
  noDupNodes := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
    match i, j with
    | 0, 0 | 1, 1 => rfl
    | 0, 1 | 1, 0 => cases hEq
    | _ + 2, _ => omega
    | _, _ + 2 => omega

/-- **Closed 1-Step `.normPolyEq` Ring Witness (`convTape_normPolyEq_witness`):**
Proves open symbolic ring identity `(x + y) * z ≡ z * y + z * x` in ONE `.normPolyEq 0 1` opcode. -/
theorem convTape_normPolyEq_witness :
    let tape : Array ConvTapeStep := #[ .normPolyEq 0 1 ]
    checkConvTape polyRingArena (fun _ => none) (fun _ => false) tape = some (0, 1) ∧
    ConvRel (fun _ => none) (fun _ => false)
      (polyRingArena.nodeAt ⟨0, by decide⟩)
      (polyRingArena.nodeAt ⟨1, by decide⟩) := by
  have hOk :
      checkConvTape polyRingArena (fun _ => none) (fun _ => false) #[ .normPolyEq 0 1 ] =
        some (0, 1) := by
    rfl
  refine ⟨hOk, ?_⟩
  obtain ⟨lhs, rhs, hL, hR, hRel⟩ :=
    checkConvTape_sound polyRingArena (fun _ => none) (fun _ => false) _ hOk
  obtain ⟨_, hL0⟩ := arenaGet?_some_lt hL
  obtain ⟨_, hR1⟩ := arenaGet?_some_lt hR
  rw [hL0, hR1]
  exact hRel

end Aurora.Core.Judge

end
