module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.SvmMount.Core

/-! The hash ABI preflights every descriptor before writing the result.
A stack destination never requests account growth, including under direct
account mapping, and all message slices use the original memory. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Mounts.SvmMount

private theorem scan_ready (cfg : SvmMemCfg) (m : SvmMemory) (out : SvmLoc)
    (raw : ByteArray) (budget : Option Nat) (n i fee : Nat)
    (reads : List (UInt64 × Nat)) (parts : List (SvmLoc × Nat))
    (f : Nat) (rs : List (UInt64 × Nat)) (mem : SvmMemory) (loc : SvmLoc)
    (ps : List (SvmLoc × Nat))
    (h : scanHashSlices cfg m out raw budget n i fee reads parts = .ready f rs mem loc ps) :
    mem = m ∧ loc = out := by
  induction n generalizing i fee reads parts with
  | zero =>
    simp only [scanHashSlices, HashPlan.ready.injEq] at h
    exact ⟨h.2.2.1.symm, h.2.2.2.1.symm⟩
  | succ n ih =>
    rw [scanHashSlices] at h
    dsimp only at h
    generalize loadLE64 raw i 8 = addr at h
    generalize (loadLE64 raw (i+8) 8).toNat = len at h
    split at h
    · split at h
      · exact ih _ _ _ _ h
      · contradiction
    · split at h
      · contradiction
      · split at h
        · contradiction
        · split at h
          · exact ih _ _ _ _ h
          · contradiction

private theorem translate_stack (cfg : SvmMemCfg) (m : SvmMemory) (a : UInt64)
    (l : SvmLoc) (dest : (a >>> 32).toNat = 2)
    (ok : m.translate cfg a 32 true = some l) : l.region = .stack := by
  simp only [SvmMemory.translate, dest] at ok
  split at ok
  · split at ok
    · contradiction
    · split at ok
      · cases ok; rfl
      · contradiction
  · split at ok
    · cases ok; rfl
    · contradiction

theorem hashPlan_stack (cfg : SvmMemCfg) (m : SvmMemory) (ptr count dst : UInt64)
    (budget : Option Nat) (fee : Nat) (reads : List (UInt64 × Nat))
    (mem : SvmMemory) (out : SvmLoc) (parts : List (SvmLoc × Nat))
    (dest : (dst >>> 32).toNat = 2)
    (ok : planHash cfg m ptr count dst budget = .ready fee reads mem out parts) :
    mem = m ∧ out.region = .stack := by
  have noGrow : m.growForWrite cfg dst 32 = m := by
    have ne : dst >>> 32 ≠ 4 := by
      intro h
      rw [h] at dest
      contradiction
    simp only [SvmMemory.growForWrite, decide_eq_true ne, Bool.or_true, ↓reduceIte]
  simp only [planHash, noGrow] at ok
  split at ok
  · contradiction
  split at ok
  · split at ok
    · contradiction
    · rename_i loc tr
      have h := translate_stack cfg m dst loc dest tr
      split at ok
      · cases ok; exact ⟨rfl,h⟩
      · split at ok
        · contradiction
        · split at ok
          · contradiction
          · obtain ⟨em, el⟩ := scan_ready _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok
            exact ⟨em, el ▸ h⟩
  · contradiction

/-- Successful Keccak-256 and BLAKE3 syscalls to stack memory leave the
account array untouched, irrespective of descriptor aliasing or mapping mode. -/
theorem runHash_frame (alg : SvmHash) (s t : SvmV3State)
    (dest : (s.regs 3 >>> 32).toNat = 2) (ok : runHash alg s = .next t) :
    t.prog = s.prog ∧ t.pc = s.pc + 1 ∧ t.regs 10 = s.regs 10 ∧
    t.mem.inputs = s.mem.inputs ∧ t.frames = s.frames := by
  unfold runHash at ok
  split at ok
  · split at ok <;> contradiction
  · rename_i f reads m loc parts plan
    obtain ⟨rfl, region⟩ := hashPlan_stack _ _ _ _ _ _ _ _ _ _ _ dest plan
    split at ok
    · cases ok
      refine ⟨rfl, rfl, rfl, ?_, rfl⟩
      simp only [writeDigest, region, SvmMemory.setBytes]
    · contradiction

end Aurora.Target.ChainPackage
end
