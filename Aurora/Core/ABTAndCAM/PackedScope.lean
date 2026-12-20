module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ABTAndCAM.Summary

public section
namespace Aurora.Core.ABT
open Aurora.Core

private theorem packFields_extract (t g bLoose bGhost bSeal mCap hPart : Nat)
    (hTag : t < 64) (hGrade : g < 8)
    (hLoose : bLoose ≤ 1) (hGhost : bGhost ≤ 1) (hSeal : bSeal ≤ 1)
    (hCap : mCap ≤ 65535) (hHash : hPart < 68719476736) :
    let N := t + g * 64 + bLoose * 512 + bGhost * 1024 + bSeal * 2048 + mCap * 4096 + hPart * 268435456
    N < 18446744073709551616 ∧
    (N / 512) % 2 = bLoose ∧
    (N / 4096) % 65536 = mCap := by
  intro N
  have hLow9 : t + g * 64 < 512 := by
    have hg7 : g * 64 ≤ 7 * 64 := Nat.mul_le_mul_right 64 (Nat.le_of_lt_succ hGrade)
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hTag hg7) (by decide)
  have hLow12 : t + g * 64 + bLoose * 512 + bGhost * 1024 + bSeal * 2048 < 4096 := by
    have h1 : bLoose * 512 ≤ 512 := by simpa using Nat.mul_le_mul_right 512 hLoose
    have h2 : bGhost * 1024 ≤ 1024 := by simpa using Nat.mul_le_mul_right 1024 hGhost
    have h3 : bSeal * 2048 ≤ 2048 := by simpa using Nat.mul_le_mul_right 2048 hSeal
    have s1 : t + g * 64 + bLoose * 512 < 1024 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hLow9 h1) (by decide)
    have s2 : t + g * 64 + bLoose * 512 + bGhost * 1024 < 2048 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le s1 h2) (by decide)
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le s2 h3) (by decide)
  have hLow28 : t + g * 64 + bLoose * 512 + bGhost * 1024 + bSeal * 2048 + mCap * 4096 < 268435456 := by
    have hm : mCap * 4096 ≤ 65535 * 4096 := Nat.mul_le_mul_right 4096 hCap
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hLow12 hm) (by decide)
  have hNlt : N < 2 ^ 64 := by
    have hh : hPart * 268435456 ≤ 68719476735 * 268435456 :=
      Nat.mul_le_mul_right 268435456 (Nat.le_of_lt_succ hHash)
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hLow28 hh) (by decide)
  have hSplit512 : N = (t + g * 64) + (bLoose + 2 * (bGhost + bSeal * 2 + mCap * 4 + hPart * 262144)) * 512 := by
    dsimp [N]
    have c1024 : bGhost * 1024 = (2 * bGhost) * 512 := by
      change bGhost * (2 * 512) = (2 * bGhost) * 512
      rw [← Nat.mul_assoc, Nat.mul_comm bGhost 2]
    have c2048 : bSeal * 2048 = (2 * (bSeal * 2)) * 512 := by
      change bSeal * (2 * (2 * 512)) = (2 * (bSeal * 2)) * 512
      rw [← Nat.mul_assoc bSeal 2 (2 * 512), ← Nat.mul_assoc (bSeal * 2) 2 512, Nat.mul_comm (bSeal * 2) 2]
    have c4096 : mCap * 4096 = (2 * (mCap * 4)) * 512 := by
      change mCap * (4 * (2 * 512)) = (2 * (mCap * 4)) * 512
      rw [← Nat.mul_assoc mCap 4 (2 * 512), ← Nat.mul_assoc (mCap * 4) 2 512, Nat.mul_comm (mCap * 4) 2]
    have cHash : hPart * 268435456 = (2 * (hPart * 262144)) * 512 := by
      change hPart * (262144 * (2 * 512)) = (2 * (hPart * 262144)) * 512
      rw [← Nat.mul_assoc hPart 262144 (2 * 512), ← Nat.mul_assoc (hPart * 262144) 2 512, Nat.mul_comm (hPart * 262144) 2]
    rw [c1024, c2048, c4096, cHash]
    simp only [Nat.mul_add, Nat.add_mul, Nat.add_assoc]
  have hDiv512 : (N / 512) % 2 = bLoose := by
    rw [hSplit512, Nat.add_mul_div_right _ _ (by decide : 0 < 512),
      Nat.div_eq_of_lt hLow9, Nat.zero_add, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le hLoose)
  have hSplit4096 :
      N = (t + g * 64 + bLoose * 512 + bGhost * 1024 + bSeal * 2048) + (mCap + hPart * 65536) * 4096 := by
    dsimp [N]
    have cHash4 : hPart * 268435456 = (hPart * 65536) * 4096 := by
      change hPart * (65536 * 4096) = (hPart * 65536) * 4096
      rw [← Nat.mul_assoc]
    rw [cHash4, Nat.add_mul]
    simp only [Nat.add_assoc]
  have hDiv4096 : (N / 4096) % 65536 = mCap := by
    rw [hSplit4096, Nat.add_mul_div_right _ _ (by decide : 0 < 4096),
      Nat.div_eq_of_lt hLow12, Nat.zero_add, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hCap (by decide))
  exact ⟨hNlt, hDiv512, hDiv4096⟩

/-- Key bitfield extraction lemma for the packed 64-bit header word: unpacking `toWord64 s`
recovers the exact `looseB` bit and `capMaxLoose16 s.maxLooseBVar` field for **every** `s : CamSummary64`. -/
theorem CamSummary64.ofWord64_toWord64_loose_fields (s : CamSummary64) :
    (CamSummary64.ofWord64 (CamSummary64.toWord64 s)).looseB = s.looseB ∧
    (CamSummary64.ofWord64 (CamSummary64.toWord64 s)).maxLooseBVar = CamSummary64.capMaxLoose16 s.maxLooseBVar := by
  unfold CamSummary64.ofWord64 CamSummary64.toWord64
  obtain ⟨hNlt, hMod2, hMod65536⟩ :=
    packFields_extract
      (s.tag.toNat % 64)
      (s.gradeBits.toNat % 8)
      (if s.looseB then 1 else 0)
      (if s.hasGhost then 1 else 0)
      (if s.sealSym then 1 else 0)
      (CamSummary64.capMaxLoose16 s.maxLooseBVar)
      (s.hash36.toNat % 68719476736)
      (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide))
      (by cases s.looseB <;> decide)
      (by cases s.hasGhost <;> decide)
      (by cases s.sealSym <;> decide)
      (CamSummary64.capMaxLoose16_le s.maxLooseBVar)
      (Nat.mod_lt _ (by decide))
  let N :=
    s.tag.toNat % 64 + (s.gradeBits.toNat % 8) * 64 +
    (if s.looseB then 1 else 0) * 512 +
    (if s.hasGhost then 1 else 0) * 1024 +
    (if s.sealSym then 1 else 0) * 2048 +
    CamSummary64.capMaxLoose16 s.maxLooseBVar * 4096 +
    (s.hash36.toNat % 68719476736) * 268435456
  have hEqToNat : (UInt64.ofNat N).toNat = N := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt hNlt
  change decide (((UInt64.ofNat N).toNat / 512) % 2 = 1) = s.looseB ∧
    ((UInt64.ofNat N).toNat / 4096) % 65536 = CamSummary64.capMaxLoose16 s.maxLooseBVar
  rw [hEqToNat, hMod2, hMod65536]
  refine ⟨?_, rfl⟩
  cases s.looseB <;> rfl

/-- Hardware 64-bit word fast-path substitution: inspects ONLY the packed `UInt64` word
`toWord64 (summaryOf t)` and refuses the open-cutoff bypass whenever `maxLooseBVar` saturated at
the sticky `65535` sentinel, guaranteeing soundness for **arbitrary** de Bruijn depths! -/
@[expose] def substAtPackedWord (cutoff : Nat) (arg t : ABT) : ABT :=
  let hw := CamSummary64.ofWord64 (CamSummary64.toWord64 (summaryOf t))
  if !hw.looseB || (decide (hw.maxLooseBVar < 65535) && decide (cutoff > hw.maxLooseBVar)) then
    t
  else
    substAt cutoff arg t

theorem substAtPackedWord_eq_substAt (cutoff : Nat) (arg t : ABT) :
    substAtPackedWord cutoff arg t = substAt cutoff arg t := by
  unfold substAtPackedWord
  obtain ⟨hLooseEq, hMaxEq⟩ := CamSummary64.ofWord64_toWord64_loose_fields (summaryOf t)
  dsimp only
  rw [hLooseEq, hMaxEq]
  by_cases hClosed : (summaryOf t).looseB = false
  · simp [hClosed, closed_subst_bypass (substAtEnv cutoff arg) t hClosed, substAt]
  · have hLoose : (summaryOf t).looseB = true := by
      cases h : (summaryOf t).looseB
      · exact absurd h hClosed
      · rfl
    by_cases hLt : (summaryOf t).maxLooseBVar < 65535
    · rw [CamSummary64.capMaxLoose16_eq_of_lt hLt]
      by_cases hCut : cutoff > (summaryOf t).maxLooseBVar
      · simp [hLoose, hLt, hCut, open_cutoff_substAt_bypass cutoff arg t hCut]
      · simp [hLoose, hLt, hCut]
    · have hCap65535 : CamSummary64.capMaxLoose16 (summaryOf t).maxLooseBVar = 65535 := by
        unfold CamSummary64.capMaxLoose16
        exact Nat.min_eq_right (Nat.le_of_not_lt hLt)
      simp [hLoose, hCap65535]

end Aurora.Core.ABT
end
