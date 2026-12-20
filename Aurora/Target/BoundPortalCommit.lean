module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.BoundPortalChecks

/-! Reject before any store, or atomically commit the verified root
and successor epoch. The two SSTOREs use the actual transaction-start
storage and slot temperatures of the incoming frame. -/

set_option autoImplicit false
set_option maxRecDepth 4096
public section
namespace Aurora.Target.ChainPackage
open Aurora.Core.Syntax Aurora.Prelude Aurora.Mounts.JauneEvmMount
open Aurora.Lift CancunShell

namespace BoundPortal

/-- PC of the final conditional block. -/
abbrev branchPC := 740

theorem validDest :
    isValidJumpDest boundPortalRuntime (branchPC+8) = true := by
  rw [isValidJumpDest, scanSuffix_eq, List.drop_zero, runtime_length, runtime_eq]
  decide +kernel

@[expose] def issued (w : CancunWorld) (ok : Bool) (gas : Nat) : CancunState :=
  ⟨{w with stack := [boolToWord ok,q]}, gas, branchPC⟩

private theorem atFinish (w : CancunWorld) (hc : w.code = boundPortalRuntime) :
    ∀ k, decodeCancunAt w.code (branchPC+k) = decodeCancunAt finish k := by
  have hd : w.code.drop branchPC = finish := by
    rw [hc,runtime_eq,← List.append_assoc]
    have h : branchPC = (nonpayableGuard ++ checks).length := by
      rw [List.length_append, nonpayableGuard_length, checks_length]
    rw [h, List.drop_left]
  have h : w.code.drop branchPC = finish ++ [] := by rw [hd,List.append_nil]
  simpa only [List.append_nil] using decode_at h (by decide)

private theorem branch (w : CancunWorld) (ok : Bool) (gas : Nat)
    (hc : w.code = boundPortalRuntime) (hg : 8 ≤ gas) :
    runCancunFuel 3 (issued w ok gas) =
      .next ⟨{w with stack := [748, boolToWord ok,q]},gas-8,744⟩ := by
  have hd := atFinish w hc
  have d0 : decodeCancunAt w.code 740 = .pc := hd 0
  have d1 : decodeCancunAt w.code 741 = .push 1 8 := hd 1
  have d3 : decodeCancunAt w.code 743 = .add := hd 3
  let s1 : CancunState := ⟨{w with stack := [740,boolToWord ok,q]},gas-2,741⟩
  let s2 : CancunState := ⟨{w with stack := [8,740,boolToWord ok,q]},gas-2-3,743⟩
  have h0 : jauneCancunStep (issued w ok gas) = .next s1 := by
    simp only [issued, branchPC, jauneCancunStep, d0]
    change (if decide (gasBase ≤ gas) then IsaStepOutcome.next s1 else IsaStepOutcome.fault faultOutOfMeter) =
      (IsaStepOutcome.next s1 : IsaStepOutcome CancunState Unit)
    exact ite_eq_left (decide_eq_true (by unfold gasBase; omega))
  have h1 : jauneCancunStep s1 = .next s2 :=
    jauneCancunStep_push s1 1 8 d1 (by change 3 < 1024; decide)
      (by change 3 ≤ gas-2; omega)
  have h2 : jauneCancunStep s2 = .next ⟨{w with stack := [748,boolToWord ok,q]},gas-2-3-3,744⟩ := by
    simp only [s2, jauneCancunStep,d3,cancunApplyOp]
    exact ite_eq_left (decide_eq_true (by unfold gasVeryLow; omega))
  simp only [runCancunFuel,h0,h1,h2,Nat.sub_sub]

theorem rejected (w : CancunWorld) (gas : Nat) (hc : w.code = boundPortalRuntime)
    (hg : 22 ≤ gas) :
    runCancunFuel 16 (issued w false gas) =
      .halted ⟨{w.rollback with stack := [q], returnData := []},gas-22,747⟩ 1 := by
  have hd := atFinish w hc
  have d4 : decodeCancunAt w.code 744 = .jumpi := hd 4
  have d5 : decodeCancunAt w.code 745 = .push 0 0 := hd 5
  have d6 : decodeCancunAt w.code 746 = .push 0 0 := hd 6
  have d7 : decodeCancunAt w.code 747 = .revert := hd 7
  let stage (pc gas : Nat) (s : Stack) : CancunState := ⟨{w with stack := s},gas,pc⟩
  have j : jauneCancunStep (stage 744 (gas-8) [748,boolToWord false,q]) =
      .next (stage 745 (gas-8-10) [q]) := by
    simp only [stage, jauneCancunStep,d4,cancunApplyOp,boolToWord,BEq.rfl,
      Bool.false_eq_true,↓reduceIte, gasHigh,decide_eq_true (show 10 ≤ gas-8 by omega)]
  have p := jauneCancunStep_push (stage 745 (gas-8-10) [q]) 0 0 d5
    (by change 1 < 1024; decide) (by change 2 ≤ gas-8-10; omega)
  have p' := jauneCancunStep_push (stage 746 (gas-8-10-2) [0,q]) 0 0 d6
    (by change 2 < 1024; decide) (by change 2 ≤ gas-8-10-2; omega)
  have r : jauneCancunStep (stage 747 (gas-22) [0,0,q]) =
      .halted ⟨{w.rollback with stack := [q],returnData := []},gas-22,747⟩ 1 := by
    have hm : memoryExpansionCost w.mem.activeSize 0 0 = 0 := by
      simp [memoryExpansionCost,memorySizeAfterAccess]
    simp only [stage, jauneCancunStep,d7,cancunApplyOp,show (0:EvmWord).toNat = 0 by rfl,
      hm, Nat.zero_le, decide_true, ↓reduceIte,Nat.sub_zero]
    rfl
  change jauneCancunStep _ = .next (stage 746 (gas-8-10-2) [0,q]) at p
  change jauneCancunStep _ = .next (stage 747 (gas-8-10-2-2) [0,0,q]) at p'
  rw [show gas-8-10-2-2 = gas-22 by simp only [Nat.sub_sub,Nat.reduceAdd]] at p'
  rw [runCancunFuel_add 3 13 _ _ (branch w false gas hc (by omega))]
  change runCancunFuel 13 (stage 744 (gas-8) [748,boolToWord false,q]) = _
  simp only [runCancunFuel,j,p,p',r]

private theorem accepted (w : CancunWorld) (gas : Nat) (hc : w.code = boundPortalRuntime)
    (hg : 19 ≤ gas) :
    runCancunFuel 5 (issued w true gas) =
      .next ⟨{w with stack := [q]},gas-19,749⟩ := by
  have hd := atFinish w hc
  have d4 : decodeCancunAt w.code 744 = .jumpi := hd 4
  have d8 : decodeCancunAt w.code 748 = .jumpdest := hd 8
  have hv : isValidJumpDest w.code 748 = true := by rw [hc]; exact validDest
  rw [runCancunFuel_add 3 2 _ _ (branch w true gas hc (by omega))]
  simp only [runCancunFuel, jauneCancunStep,d4,d8,cancunApplyOp, boolToWord,
    show (1#256 == 0#256) = false by decide, Bool.false_eq_true, ↓reduceIte,
    show (748:EvmWord).toNat = 748 by rfl, hv, gasHigh,gasJumpdest,Nat.sub_sub,Nat.reduceAdd,
    decide_eq_true (show 10 ≤ gas - 8 by omega), decide_eq_true (show 1 ≤ gas-18 by omega)]

private def written (w : CancunWorld) (k v : EvmWord) : CancunWorld :=
  {w with stack := [q], storage := storageSet w.storage k v, warmSlots := warmSlotAdd w.warmSlots k}

private theorem write (w : CancunWorld) (k v : EvmWord) (pc g : Nat)
    (hc : decodeCancunAt w.code pc = .sstore) (hs : w.isStatic = false) (hg : 22100 ≤ g) :
    ∃ rem, jauneCancunStep ⟨{w with stack := [k,v,q]},g,pc⟩ =
      .next ⟨written w k v,rem,pc+1⟩ ∧ g-22100 ≤ rem := by
  let cost := sstoreGas (w.warmSlots k) (w.origStorage k) (w.storage k) v
  have h : cost ≤ 22100 := by
    unfold cost sstoreGas
    cases w.warmSlots k <;> (repeat' split) <;> decide
  have sent : decide (g ≤ gasCallStipend) = false := decide_eq_false (by unfold gasCallStipend; omega)
  refine ⟨g-cost, ?_, by omega⟩
  simp only [jauneCancunStep, hc, cancunApplyOp, written, hs, sent, Bool.false_eq_true, ↓reduceIte]
  exact ite_eq_left (decide_eq_true (Nat.le_trans h hg))

private theorem root_budget (gas rem : Nat) (h : gas-6-3-22100 ≤ rem) : gas-22200 ≤ rem := by
  simp only [Nat.sub_sub] at h
  exact Nat.le_trans (Nat.sub_le_sub_left (by decide) gas) h
private theorem epoch_budget (gas rem : Nat) (h : gas-6-3-3-3-22100 ≤ rem) : gas-22200 ≤ rem := by
  simp only [Nat.sub_sub] at h
  exact Nat.le_trans (Nat.sub_le_sub_left (by decide) gas) h

private theorem rootStore (w : CancunWorld) (gas : Nat)
    (hc : w.code = boundPortalRuntime) (hs : w.isStatic = false) (hg : 22200 ≤ gas) :
    ∃ rem, runCancunFuel 4 ⟨{w with stack := [q]}, gas, 749⟩ =
      .next ⟨written w 0 (cdValue w.calldata 5),rem,755⟩ ∧ gas - 22200 ≤ rem := by
  have hd := atFinish w hc
  have d' : decodeCancunAt w.code 754 = .sstore := hd 14
  have load := run_cLoad {w with stack := [q]} 749 gas 5 (by decide) (by
    refine ⟨(finish.drop 12), ?_⟩
    change w.code.drop (740+9) = _
    rw [← List.drop_drop,hc,runtime_eq,← List.append_assoc,
      show 740 = (nonpayableGuard ++ checks).length by
        rw [List.length_append,nonpayableGuard_length,checks_length],List.drop_left]
    rfl) (by change 1 ≤ 24; decide) (by omega)
  let s : CancunState := ⟨{w with stack := [cdValue w.calldata 5,q]},gas-6,752⟩
  have hp := jauneCancunStep_push s 1 0 (show decodeCancunAt w.code 752 = _ from hd 12)
    (by change 2 < 1024; decide) (by change 3 ≤ gas-6; omega)
  obtain ⟨rem,wr,hw⟩ := write w 0 (cdValue w.calldata 5) 754 (gas-6-3) d' hs (by omega)
  refine ⟨rem, ?_, root_budget _ _ hw⟩
  change runCancunFuel 2 _ = .next s at load
  rw [runCancunFuel_add 2 2 _ _ load, runCancunFuel, hp]
  change runCancunFuel 1 ⟨{w with stack := [0,cdValue w.calldata 5,q]},gas-6-3,754⟩ = _
  rw [runCancunFuel,wr]
  rfl

private theorem epochStore (w : CancunWorld) (gas : Nat)
    (hc : w.code = boundPortalRuntime) (hs : w.isStatic = false) (hg : 22200 ≤ gas) :
    ∃ rem, runCancunFuel 6 ⟨{w with stack := [q]}, gas, 755⟩ =
      .next ⟨written w 2 (1 + cdValue w.calldata 4),rem,764⟩ ∧ gas - 22200 ≤ rem := by
  have hd := atFinish w hc
  have d : decodeCancunAt w.code 763 = .sstore := hd 23
  have load := run_cLoad {w with stack := [q]} 755 gas 4 (by decide) (by
    refine ⟨(finish.drop 18), ?_⟩
    change w.code.drop (740+15) = _
    rw [← List.drop_drop,hc,runtime_eq,← List.append_assoc,
      show 740 = (nonpayableGuard ++ checks).length by
        rw [List.length_append,nonpayableGuard_length,checks_length],List.drop_left]
    rfl) (by change 1 ≤ 24; decide) (by omega)
  let v := cdValue w.calldata 4
  let s : CancunState := ⟨{w with stack := [v,q]},gas-6,758⟩
  let t : CancunState := ⟨{w with stack := [1,v,q]},gas-6-3,760⟩
  let u : CancunState := ⟨{w with stack := [1+v,q]},gas-6-3-3,761⟩
  have hp : jauneCancunStep s = .next t := jauneCancunStep_push s 1 1 (hd 18)
    (by change 2 < 1024; decide) (by change 3 ≤ gas-6; omega)
  have dAdd : decodeCancunAt w.code 760 = .add := hd 20
  have ha : jauneCancunStep t = .next u := by
    simp only [t, jauneCancunStep,dAdd,cancunApplyOp]
    exact ite_eq_left (decide_eq_true (by unfold gasVeryLow; omega))
  have hk := jauneCancunStep_push u 1 2 (hd 21)
    (by change 2 < 1024; decide) (by change 3 ≤ gas-6-3-3; omega)
  obtain ⟨rem,wr,hw⟩ := write w 2 (1+v) 763 (gas-6-3-3-3) d hs (by omega)
  refine ⟨rem, ?_, epoch_budget _ _ hw⟩
  change runCancunFuel 2 _ = .next s at load
  rw [runCancunFuel_add 2 4 _ _ load]
  simp only [runCancunFuel, hp, ha, hk]
  change (match jauneCancunStep ⟨{w with stack := [2,1+v,q]},gas-6-3-3-3,763⟩ with
    | .next s' => runCancunFuel 0 s'
    | .fault reason => settleFault ⟨{w with stack := [2,1+v,q]},gas-6-3-3-3,763⟩ reason
    | z => z) = _
  rw [wr]
  rfl

/-- The exact persistent effect of an accepted call. No other slot changes. -/
@[expose] def rotate (st : EvmWord → EvmWord) (cd : Bytes) : EvmWord → EvmWord :=
  storageSet (storageSet st 0 (cdValue cd 5)) 2 (1 + cdValue cd 4)

private theorem enough (gas rem : Nat) (hg : 45000 ≤ gas)
    (hr : gas - 19 - 22200 ≤ rem) : 22200 ≤ rem := by
  rw [Nat.sub_sub] at hr
  exact Nat.le_trans (Nat.le_trans (by decide : 22200 ≤ 45000 - (19+22200))
    (Nat.sub_le_sub_right hg _)) hr

theorem committed (w : CancunWorld) (gas : Nat) (hc : w.code = boundPortalRuntime)
    (hs : w.isStatic = false) (hg : 45000 ≤ gas) :
    ∃ endState, runCancunFuel 16 (issued w true gas) = .halted endState 0 ∧
      endState.world.reverted = false ∧
      endState.world.storage = rotate w.storage w.calldata := by
  have branchRun := accepted w gas hc (Nat.le_trans (by decide) hg)
  have enough₀ : 22200 ≤ gas - 19 := Nat.le_trans (by decide : 22200 ≤ 45000 - 19)
    (Nat.sub_le_sub_right hg _)
  obtain ⟨g₁, r₁, f₁⟩ := rootStore w (gas-19) hc hs enough₀
  let w₁ := written w 0 (cdValue w.calldata 5)
  obtain ⟨g₂,r₂,_⟩ := epochStore w₁ g₁ hc hs (enough gas g₁ hg f₁)
  let w₂ := written w₁ 2 (1 + cdValue w.calldata 4)
  have hStop : decodeCancunAt w₂.code 764 = .stop := atFinish w hc 24
  have stop : runCancunFuel 1 ⟨w₂,g₂,764⟩ =
      .halted ⟨{w₂ with returnData := [], reverted := false}, g₂, 764⟩ 0 := by
    simp only [runCancunFuel,jauneCancunStep,hStop,cancunApplyOp,Nat.zero_le,
      decide_true,↓reduceIte,Nat.sub_zero]
  have c₂ := (runCancunFuel_add 6 1 _ _ r₂).trans stop
  have c₁ := (runCancunFuel_add 4 7 _ _ r₁).trans c₂
  have c₀ := (runCancunFuel_add 5 11 _ _ branchRun).trans c₁
  exact ⟨_,c₀,rfl,rfl⟩

end BoundPortal
end Aurora.Target.ChainPackage
end
