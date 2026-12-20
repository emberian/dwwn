module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lift.MachineTable.Loop
public import Aul4.Translation.RadixWalk

public section

namespace Aurora.Lift

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Umem
open Aul4

/-! ## 0. Native `BitVec 64` / `UInt64` Operations & Structural List Utilities -/

/-- Native 64-bit bitwise OR (`0` unary loops, `0` compiler-trust hooks). -/
@[expose] def u64Or (a b : UInt64) : UInt64 :=
  UInt64.ofBitVec (a.toBitVec ||| b.toBitVec)

/-- Native 64-bit bitwise XOR via `Aurora.Core.Syntax.bvXor`. -/
@[expose] def u64Xor (a b : UInt64) : UInt64 :=
  UInt64.ofBitVec (Aurora.Core.Syntax.bvXor a.toBitVec b.toBitVec)

/-- Native 64-bit bitwise AND via `Aurora.Core.Syntax.bvAnd`. -/
@[expose] def u64And (a b : UInt64) : UInt64 :=
  UInt64.ofBitVec (Aurora.Core.Syntax.bvAnd a.toBitVec b.toBitVec)

/-- Native 64-bit logical left shift masked to 6 bits (`shamt % 64`). -/
@[expose] def u64Shl (a : UInt64) (shamt : Nat) : UInt64 :=
  UInt64.ofBitVec (a.toBitVec <<< (shamt % 64))

/-- Native 64-bit logical right shift by 2 bits (`w >>> 2`). -/
@[expose] def u64Shr2 (w : UInt64) : UInt64 :=
  w >>> 2

/-- Native 64-bit unsigned division returning `0` on division by zero. -/
@[expose] def u64Div (a b : UInt64) : UInt64 :=
  if b == 0 then 0 else a / b

/-! ## 5. Reading (b): `AuroraIslaris` Weakest Precondition Over Bunched `(Φ ; Δ)` -/

/-- `AuroraIslaris` 1-step weakest precondition over `Table M Sig`. -/
@[expose] def wpStep {M : Machine} {Sig : MachineSig}
    (T : Table M Sig) (op : M.Op) (Post : Sig.Val → IsaStepObs Sig.Addr → Prop) (v : Sig.Val) : Prop :=
  ∃ v' obs,
    evalStepRegion (T.sem op) v = (.next v', obs) ∧
    obs.specCapSafe = true ∧
    Post v' obs

/-- **Reading (b1) — `AuroraIslaris` Machine Soundness (`wpStep_sound_on_machine`):**
Any `wpStep` established over `T.sem op` transfers immediately via `T.sound` to `M.step`. -/
theorem wpStep_sound_on_machine {M : Machine} {Sig : MachineSig}
    (T : Table M Sig) (s : M.State) (op : M.Op)
    (Post : Sig.Val → IsaStepObs Sig.Addr → Prop)
    (hFetch : M.fetch s = some op)
    (hWp : wpStep T op Post (T.enc s)) :
    ∃ s' obs,
      M.step s = .next s' ∧
      evalStepRegion (T.sem op) (T.enc s) = (.next (T.enc s'), obs) ∧
      obs.specCapSafe = true ∧
      Post (T.enc s') obs := by
  obtain ⟨v', obs, hEval, hCap, hPost⟩ := hWp
  have hSound := T.sound s op hFetch
  have hEval1 : (evalStepRegion (T.sem op) (T.enc s)).1 = .next v' := congrArg Prod.fst hEval
  rw [hEval1] at hSound
  cases hM : M.step s with
  | envCall _ _ | halted _ _ | fault _ =>
    rw [hM] at hSound; cases hSound
  | next s' =>
    rw [hM] at hSound
    injection hSound with hEncEq
    subst hEncEq
    exact ⟨s', obs, rfl, hEval, hCap, hPost⟩

/-- A frame may observe selected registers and a collection of physical cells.
The ISA-specific law concerns a single primitive store, independently of the
assertion or the enclosing instruction. The observer need only describe the
part of structured memory which the frame can name. -/
structure FrameFootprint (Sig : MachineSig) where
  reg : Sig.Reg → Prop
  cell : Sig.Addr → Prop
  base : Sig.Addr → Nat
  width : Nat
  read : Sig.Mem → Sig.Addr → Sig.Word
  store_local : ∀ op mem addr val mem' spans cost,
    Sig.evalStore op mem addr val = some (mem', spans, cost) →
    ∀ q, (∀ p, p ∈ spans → PhysRange.Disjoint ⟨base q, width⟩ ⟨base p.1, p.2⟩) →
      read mem' q = read mem q

/-- Locality is extensional and independent of the transition relation.
In particular, a frame cannot depend on the PC or remaining meter. -/
@[expose] def LocalAssertion {Sig : MachineSig} (R : Sig.Val → Prop)
    (F : FrameFootprint Sig) : Prop :=
  ∀ v w : Sig.Val, (∀ r, F.reg r → w.regs r = v.regs r) →
    (∀ q, F.cell q → F.read w.mem q = F.read v.mem q) → (R v ↔ R w)

/-- Static register support conservatively covers both arms of a mux. -/
@[expose] def StepRegion.writtenRegisters {Sig : MachineSig} {E : Type} :
    StepRegion Sig E → List Sig.Reg
  | .letVal _ _ b | .letLoad _ _ _ b | .specCapCheck _ b => b.writtenRegisters
  | .gammaMux _ t f => t.writtenRegisters ++ f.writtenRegisters
  | .commit ws _ _ _ => ws.map Prod.fst

/-- The interpreter emits all reads first and all writes at the commit leaf.
A frame may overlap reads. Disjointness covers the full half-open interval
of every write, even when the write starts before the protected cell. -/
@[expose] def FrameDisjoint {Sig : MachineSig} {E : Type} (F : FrameFootprint Sig)
    (region : StepRegion Sig E) (obs : IsaStepObs Sig.Addr) : Prop :=
  (∀ r, F.reg r → r ∉ region.writtenRegisters) ∧
  ∀ q, F.cell q → ∀ p, p ∈ obs.memAccesses.drop (obs.memAccesses.length - obs.writeCount) →
    PhysRange.Disjoint ⟨F.base q, F.width⟩ ⟨F.base p.1, p.2⟩

private theorem commitStores_preserve_cell {Sig : MachineSig} (F : FrameFootprint Sig)
    (v : Sig.Val) (env : List Sig.Word) (q : Sig.Addr)
    (stores : List (Sig.StoreOp × StepTerm Sig × StepTerm Sig))
    (m m' : Sig.Mem) (spans : List (Sig.Addr × Nat)) (cost : Nat) (safe : Bool)
    (h : evalCommitStores v env m stores = some (m', spans, cost, safe))
    (hd : ∀ p, p ∈ spans → PhysRange.Disjoint ⟨F.base q, F.width⟩ ⟨F.base p.1, p.2⟩) :
    F.read m' q = F.read m q := by
  induction stores generalizing m spans cost safe with
  | nil => cases h; rfl
  | cons entry rest ih =>
    obtain ⟨op, a, w⟩ := entry
    dsimp only [evalCommitStores] at h
    split at h
    · cases h
    · rename_i mid first c₁ hFirst
      split at h
      · cases h
      · rename_i last tail c₂ d hTail
        cases h
        exact (ih mid tail c₂ d hTail
          (fun p hp => hd p (List.mem_append.mpr (.inr hp)))).trans
          (F.store_local _ _ _ _ _ _ _ hFirst q
            (fun p hp => hd p (List.mem_append.mpr (.inl hp))))

theorem reverse_prependRev {α : Type} (xs ys : List α) :
    (prependRev xs ys).reverse = ys.reverse ++ xs := by
  induction xs generalizing ys with
  | nil => rw [prependRev, List.append_nil]
  | cons x xs ih =>
    rw [prependRev, ih, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem region_footprint {Sig : MachineSig} {E : Type} (F : FrameFootprint Sig)
    (v v' : Sig.Val) (obs : IsaStepObs Sig.Addr) (region : StepRegion Sig E)
    (env : List Sig.Word) (rev : List (Sig.Addr × Nat)) (cost commits : Nat) (safe : Bool)
    (ptes : List Sig.Addr)
    (h : evalStepRegionAux v env rev cost commits safe region ptes = (.next v', obs))
    (hd : FrameDisjoint F region obs) :
    (∀ r, F.reg r → v'.regs r = v.regs r) ∧
    (∀ q, F.cell q → F.read v'.mem q = F.read v.mem q) := by
  induction region generalizing env rev cost commits safe ptes with
  | letVal _ _ _ ih =>
    rw [evalStepRegionAux] at h
    exact ih _ _ _ _ _ _ h hd
  | letLoad _ _ _ _ ih =>
    dsimp only [evalStepRegionAux] at h
    split at h
    · cases h
    · exact ih _ _ _ _ _ _ h hd
  | specCapCheck _ _ ih =>
    rw [evalStepRegionAux] at h
    split at h
    · exact ih _ _ _ _ _ _ h hd
    · cases h
  | gammaMux _ _ _ ih₁ ih₂ =>
    rw [evalStepRegionAux] at h
    split at h
    · exact ih₁ _ _ _ _ _ _ h ⟨fun r hr hin =>
        hd.1 r hr (List.mem_append.mpr (.inl hin)), hd.2⟩
    · exact ih₂ _ _ _ _ _ _ h ⟨fun r hr hin =>
        hd.1 r hr (List.mem_append.mpr (.inr hin)), hd.2⟩
  | commit ws stores baseCost next =>
    dsimp only [evalStepRegionAux] at h
    split at h
    · cases h
    · rename_i m' spans c d hStore
      cases hBudget : decide (cost + baseCost + c ≤ v.meter) with
      | false =>
        rw [hBudget] at h
        cases h
      | true =>
        rw [hBudget] at h
        cases next <;> cases h
        constructor
        · intro r hr
          refine updateRegs_preserves_unwritten Sig v.regs r
            (ws.map fun p => (p.1, evalTerm v env p.2)) ?_
          intro p hp heq
          obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
          exact hd.1 r hr (List.mem_map.mpr ⟨p₀, hp₀, heq.symm⟩)
        · intro q hq
          have hsp := hd.2 q hq
          simp only [reverse_prependRev, List.length_append, Nat.add_sub_cancel, List.drop_left] at hsp
          exact commitStores_preserve_cell F v env q stores _ _ _ _ _ hStore hsp

/-- Frame an arbitrary table postcondition by a local assertion. The disjointness
test uses only the static destinations and the observation, never the result state. -/
theorem table_bunched_frame_rule {M : Machine} {Sig : MachineSig}
    (T : Table M Sig) (op : M.Op) (F : FrameFootprint Sig)
    (R : Sig.Val → Prop) (Post : Sig.Val → IsaStepObs Sig.Addr → Prop) (v : Sig.Val)
    (hR : LocalAssertion R F) (hFrame : R v)
    (hDisj : FrameDisjoint F (T.sem op) (evalStepRegion (T.sem op) v).2)
    (hWp : wpStep T op Post v) :
    wpStep T op (fun w obs => Post w obs ∧ R w) v := by
  obtain ⟨w, obs, hEval, hCap, hPost⟩ := hWp
  rw [hEval] at hDisj
  have he := region_footprint F v w obs (T.sem op) [] [] 0 0 true [] hEval hDisj
  exact ⟨w, obs, hEval, hCap, hPost, (hR v w he.1 he.2).mp hFrame⟩

/-- Spatial form. The active proof can release part of its own resources
(use `.hole` for no release). Associativity derives the output split. -/
theorem wpStep_bunched_frame {M : Machine} {Sig : MachineSig}
    (T : Table M Sig) (op : M.Op) (F : FrameFootprint Sig)
    (Interp : UmemView → Sig.Val → Prop)
    (Φ : Prop) (Δ Δ_act Δ_act' Δ_frame released : UmemView) (v : Sig.Val)
    (hΦ : Φ) (hSplitIn : SplitView Δ Δ_act Δ_frame)
    (hRelease : SplitView Δ_act released Δ_act')
    (hAct : Interp Δ_act v) (hFrame : Interp Δ_frame v)
    (hLocal : Φ → Interp Δ_act v → wpStep T op (fun w _ => Interp Δ_act' w) v)
    (hR : LocalAssertion (Interp Δ_frame) F)
    (hDisj : FrameDisjoint F (T.sem op) (evalStepRegion (T.sem op) v).2) :
    ∃ Δ', SplitView Δ released Δ' ∧ SplitView Δ' Δ_act' Δ_frame ∧
      wpStep T op (fun w _ => Interp Δ_act' w ∧ Interp Δ_frame w) v := by
  have ha := viewOp_assoc released Δ_act' Δ_frame
  unfold SplitView at hSplitIn hRelease
  rw [hRelease, Option.bind_some, hSplitIn] at ha
  cases hs : viewOp Δ_act' Δ_frame with
  | none => rw [hs] at ha; cases ha
  | some Δ' =>
    rw [hs, Option.bind_some] at ha
    exact ⟨Δ', ha.symm, hs, table_bunched_frame_rule T op F (Interp Δ_frame)
      (fun w _ => Interp Δ_act' w) v hR hFrame hDisj (hLocal hΦ hAct)⟩

end Aurora.Lift

end
