module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveKeccakLayers
public import Aurora.Target.AgaveKeccakScatter
public import Aurora.Target.AgaveKeccakIota

/-! Compose the straight-line instructions for one arbitrary round. The
counter names the exact iota constant. The preserved high words include
the entire table and all caller scratch beyond the table. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Prelude Aurora.Mounts.SvmMount Aurora.Target.SbpfV3
namespace KeccakF

private theorem assembled :
    roundBody = ((List.range 5).flatMap parity ++ (List.range 5).flatMap scatter) ++
      ([.mov64Imm .r4 0xffffffff] ++ (List.range 25).flatMap chi) ++ iotaCode := by
  simp only [roundBody, iotaCode, List.append_assoc]

theorem round_exec (b s : ByteArray) (r : Regs) (a : KState) (i : Nat)
    (hs : s.size = 4096) (hf : r 10 = stackRegionStart+4096) (ha : holds s a)
    (ht : table s) (hi : i < 24) (hr : r 5 = UInt64.ofNat (8*i)) :
    ∃ u t, Executes roundBody 497 497 b r s u t ∧ Saves 6 r u ∧ t.size = 4096 ∧
      Keeps 55 s t ∧ u 5 = UInt64.ofNat (8*(i+1)) ∧
      holds t (roundS a (KeccakSchedule.roundConstants.getD i 0)) := by
  obtain ⟨r₁,s₁,parityRun,pReg,pSize,pMem,pa,pc⟩ := parity_exec b s r a hs hf ha
  have fp₁ := (pReg 10 (by decide)).trans hf
  obtain ⟨r₂,s₂,scatterRun,sReg,sSize,sMem,cols⟩ :=
    scatter_exec b s₁ r₁ a pSize fp₁ pa pc
  have fp₂ := (sReg 10 (by decide)).trans fp₁
  obtain ⟨r₃,s₃,chiRun,cReg,cSize,cMem,rows'⟩ :=
    chi_exec b s₂ r₂ _ sSize fp₂ cols
  have fp₃ := (cReg 10 (by decide)).trans fp₂
  have carry : Saves 5 r r₃ := fun j hj =>
    (cReg j hj).trans ((sReg j hj).trans (pReg j hj))
  have high : Keeps 55 s s₃ := fun j hj =>
    (cMem j (by omega)).trans ((sMem j hj).trans (pMem j (by omega)))
  have tab : table s₃ := fun j hj =>
    (high _ (Nat.le_add_right _ _)).trans (ht j hj)
  obtain ⟨u,t,iotaRun,iReg,iSize,iMem,iCursor,out⟩ :=
    iota_exec b s₃ r₃ _ i cSize fp₃ rows' tab hi ((carry 5 (by decide)).trans hr)
  rw [assembled]
  exact ⟨u,t,((parityRun.append scatterRun).append chiRun).append iotaRun,
    fun j hj => (iReg j hj).trans (carry j (by omega)),iSize,
    fun j hj => (iMem j (by omega)).trans (high j hj),iCursor,out⟩

end KeccakF
end Aurora.Target.ChainPackage
end
