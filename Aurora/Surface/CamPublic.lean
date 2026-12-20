module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Surface.CamFlags

/-! # Executing a program with a clear packed root

The cached bit conservatively combines both sides of every choice, even
dead code. A clear bit suffices for public execution independence, including
the machine state, observations and traps. -/

public section
namespace Aurora.Surface.Core
open Aurora.Core Aurora.Core.Syntax Aurora.Core.ABT

private theorem visible_iff (s : SecrecyLabel) : (s == .hid) = false ↔ s = .pub := by
  cases s <;> decide

theorem camSecret_clear {Φ D i j a s} (t : Term stdAlgSig Φ D i j a s)
    (clear : camSecret t = false) : s = .pub ∧ t.isIfcSafe = true := by
  induction t with
  | ret | parkCut =>
    exact ⟨(visible_iff _).mp clear, rfl⟩
  | letNeed _ _ _ _ _ ih | letPair _ _ _ _ _ _ _ ih
  | bridgeCut _ _ _ _ _ _ _ _ _ ih =>
    exact ih (Bool.or_eq_false_iff.mp clear).2
  | shiftCommit _ _ _ _ _ _ _ ih =>
    obtain ⟨lbl, k⟩ := Bool.or_eq_false_iff.mp clear
    obtain ⟨pub, safe⟩ := ih k
    cases (visible_iff _).mp lbl
    exact ⟨pub, (Bool.and_eq_true _ _).mpr ⟨rfl,safe⟩⟩
  | letPhi _ _ _ il ir =>
    obtain ⟨l, r⟩ := Bool.or_eq_false_iff.mp clear
    exact ⟨(ir r).1, (Bool.and_eq_true _ _).mpr ⟨(il l).2, (ir r).2⟩⟩
  | gammaMux _ _ _ _ il ir | caseSum _ _ _ _ _ _ _ _ il ir =>
    simp only [camSecret, Bool.or_eq_false_iff, visible_iff] at clear
    obtain ⟨⟨lbl, l⟩, r⟩ := clear
    obtain ⟨pub, safe⟩ := il l
    refine ⟨pub, ?_⟩
    subst_vars
    rw [Term.isIfcSafe, safe, (ir r).2]
    rfl
  | thetaLoop _ _ _ _ _ il ir =>
    simp only [camSecret, Bool.or_eq_false_iff, visible_iff] at clear
    obtain ⟨⟨rfl, l⟩, r⟩ := clear
    exact ⟨rfl, by rw [Term.isIfcSafe, (il l).2, (ir r).2]; rfl⟩
  | fillCut _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨lbl, k⟩ := Bool.or_eq_false_iff.mp clear
    obtain ⟨rfl, safe⟩ := ih k
    exact ⟨rfl, by rw [Term.isIfcSafe, safe]; rfl⟩
  | parCommit _ _ w _ _ _ ih =>
    exact ⟨(ih clear).1, (Bool.and_eq_true _ _).mpr ⟨w.public, (ih clear).2⟩⟩
  | memStore _ _ _ _ _ _ _ ih =>
    exact ⟨(ih clear).1, (Bool.and_eq_true _ _).mpr ⟨rfl, (ih clear).2⟩⟩
  | squeezeChallenge _ _ _ _ ih | readPc _ _ _ ih | readReg _ _ _ _ ih
  | memLoad _ _ _ _ _ _ _ ih | specCapCheck _ _ _ _ _ ih => exact ih clear

/-- No assumption about IFC or the output label is needed. The packed
bit at the returned handle discharges both obligations. -/
theorem clearRoot_noninterference {Φ D i j a s} {t : Term stdAlgSig Φ D i j a s}
    {A B : HomoiconicArena} {h : CamHandle} {header : CamSummary64v2}
    (valid : A.Valid) (ins : internTermToCam A t = some (B,h))
    (hit : B.summaries[h.toNat]? = some header)
    (clear : (CamSummary64v2.ofWord64 header.toWord64).hasHid = false)
    (φ ψ : PhiEnv Φ) (hp : PhiPubEq φ ψ) (δ ε : DeltaEnv D) (hd : DeltaPubEq δ ε)
    (st : MachineState) :
    evalSem φ δ st t = evalSem ψ ε st t := by
  have flag := internTermToCam_flag valid ins
  rw [hit, Option.map_some, termCamTree, lowerCamTerm_hidden, Option.some.injEq] at flag
  rw [(CamSummary64v2.ofWord64_toWord64_fields header).2.1, flag] at clear
  obtain ⟨rfl, safe⟩ := camSecret_clear t clear
  exact evalSem_isIfcSafe_pub_noninterference t safe φ ψ hp δ ε hd st

end Aurora.Surface.Core
end
