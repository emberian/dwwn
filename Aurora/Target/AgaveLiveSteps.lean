module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveLiveInput

/-! Relocated live-slot operations execute in the caller's frame. A block can
be composed with any suffix and does not change the serialized input, the
account pointers, or any register except r0, r1 and r2. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Core.Syntax Aurora.Target.Receiver Aurora.Mounts.SvmMount Aurora.Target.SbpfV3

namespace VaultLive

/-- Any continuation established at the poststate can be entered from the
prestate by executing these exact instructions. -/
structure Transfer (b : ByteArray) (code : List SbpfInsn)
    (r : Regs) (s : ByteArray) (r' : Regs) (s' : ByteArray) : Prop where
  same : ∀ j : SvmReg, 3 ≤ j.val → r' j = r j
  run : ∀ (tail : List SbpfInsn) (out : UInt64 × ByteArray),
    Returns tail r' b s' out → Returns (code ++ tail) r b s out

namespace Transfer

variable {b s t u : ByteArray} {r a z : Regs}
  {code₁ code₂ : List SbpfInsn}

theorem append (h : Transfer b code₁ r s a t) (k : Transfer b code₂ a t z u) :
    Transfer b (code₁ ++ code₂) r s z u := by
  refine ⟨fun j hj => (k.same j hj).trans (h.same j hj), ?_⟩
  intro tail out htail
  rw [List.append_assoc]
  exact h.run _ _ (k.run _ _ htail)

theorem nil (b : ByteArray) (r : Regs) (s : ByteArray) :
    Transfer b [] r s r s := ⟨fun _ _ => rfl, fun _ _ h => h⟩

private theorem savedReg {d : SvmReg} {v : UInt64} (hd : d.val < 3)
    (j : SvmReg) (hj : 3 ≤ j.val) :
    setRegFn r d v j = r j := by
  have ne : j ≠ d := by intro eq; rw [eq] at hj; omega
  simp only [setRegFn, decide_eq_true_eq, ne, ↓reduceIte]

theorem mov (b s : ByteArray) (r : Regs) (d : SbpfReg) (v : UInt32)
    (hd : d.mounted.val < 3) :
    Transfer b [.mov32Imm d v] r s (setRegFn r d.mounted v.toUInt64) s :=
  ⟨savedReg hd, fun _ _ => returns_mov32 d v⟩

private theorem alu (b s : ByteArray) (r : Regs) (i : SbpfInsn)
    (op : SvmAluOp) (v : UInt64)
    (hd : VaultPredicate.decoded i = .alu .w64 op 1 (.reg 2))
    (hv : svmAluEval .v3 .w64 op false (r 1) (r 2) = .ok v) :
    Transfer b [i] r s (setRegFn r 1 v) s :=
  ⟨savedReg (by decide), fun _ _ => returns_alu i .w64 op 1 (.reg 2) v hd hv⟩

theorem add (b s : ByteArray) (r : Regs) :
    Transfer b [.add64 .r1 .r2] r s (setRegFn r 1 (r 1 + r 2)) s :=
  alu _ _ _ _ .add _ rfl rfl

theorem sub (b s : ByteArray) (r : Regs) :
    Transfer b [.sub64 .r1 .r2] r s (setRegFn r 1 (r 1 - r 2)) s :=
  alu _ _ _ _ .sub _ rfl rfl

theorem mul (b s : ByteArray) (r : Regs) :
    Transfer b [.mul64 .r1 .r2] r s (setRegFn r 1 (r 1 * r 2)) s :=
  alu _ _ _ _ .mul _ rfl rfl

theorem imm (b s : ByteArray) (r : Regs) (v : UInt64) :
    ∃ a, Transfer b (emitLoadImm64 .r1 .r2 v) r s a s ∧ a 0 = r 0 ∧ a 1 = v := by
  have shift (q : Regs) : Transfer b [.lsh64 .r1 .r2] q s
      (setRegFn q 1 (q 1 <<< (q 2 % 64))) s := alu _ _ _ _ .lsh _ rfl rfl
  have xor (q : Regs) : Transfer b [.xor64 .r1 .r2] q s
      (setRegFn q 1 (q 1 ^^^ q 2)) s := alu _ _ _ _ .xor _ rfl rfl
  have m₁ := mov b s r .r1 (v >>> 32).toUInt32 (by decide)
  have m₂ := m₁.append (mov _ _ _ .r2 32 (by decide))
  have m₃ := (m₂.append (shift _)).append (mov _ _ _ .r2 v.toUInt32 (by decide))
  exact ⟨_, m₃.append (xor _), rfl, loadImm64_reconstruct v⟩

theorem assertZero (b s : ByteArray) (r : Regs) :
    ∃ a, Transfer b [.jeqImm .r1 0 1, .mov32Imm .r0 0] r s a s ∧
      a 0 = if r 1 = 0 then r 0 else 0 := by
  by_cases h : r 1 = 0
  · refine ⟨r, ⟨fun _ _ => rfl, ?_⟩, (ite_eq_left h).symm⟩
    intro tail out k
    apply returns_jeq_one
    rw [ite_eq_left (show (r SbpfReg.r1.mounted == sx32 0) = true from beq_iff_eq.mpr h)]
    exact k
  · refine ⟨setRegFn r 0 0, ⟨savedReg (by decide), ?_⟩, ?_⟩
    · intro tail out k
      apply returns_jeq_one
      rw [ite_eq_right (show ¬(r SbpfReg.r1.mounted == sx32 0) = true from fun e => h (beq_iff_eq.mp e))]
      exact returns_mov32 _ _ k
    · rw [ite_eq_right h]
      rfl

theorem loadReg (d src : SbpfReg) (off : UInt16) (loc : SvmLoc)
    (hd : d.mounted.val < 3)
    (hm : (vaultMem b s).translate {} (r src.mounted + sx16 off) 8 false = some loc) :
    Transfer b [.ldxdw d src off] r s
      (setRegFn r d.mounted ((vaultMem b s).load loc 8)) s := by
  refine ⟨savedReg hd, ?_⟩
  intro tail out k
  refine returns_step ?_ k
  intro text pc cu
  have cfg : ({text} : SvmProgram).memCfg = {} := rfl
  rw [svmV3RefStepAt, VaultPredicate.decoded_eq, VaultPredicate.decoded]
  simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff,
    Nat.zero_le, decide_true, ↓reduceIte, cfg, SvmMemSz.bytes, hm, UInt64.ofNat_add]
  rfl

theorem input (base : SbpfReg) {keep i : Nat} {xs : List UInt64}
    (args : Inputs keep (r base.mounted) b s xs)
    (hs : t.size = 4096) (saved : Saved keep s t)
    (hi : i < xs.length) (fit : i < 4096) :
    Transfer b [.ldxdw .r1 base (slotOff i)] r t
      (setRegFn r 1 (vTapeGet u64RingModel xs i)) t := by
  obtain ⟨loc, hm, hv⟩ := args t hs saved i hi fit
  rw [← hv]
  exact loadReg .r1 base _ loc (by decide) hm

/-- Byte offset below the caller's saved area, measured from frame start. -/
@[expose] def addr (keep slot : Nat) : Nat := 8 * (511 - (keep + slot))

private theorem raw_off (slot : Nat) (h : slot < 512) :
    (liveOff slot).toNat = 65528 - 8*slot := by
  rw [liveOff, UInt16.toNat_sub, slotOff, UInt16.toNat_ofNat', physicalSlot]
  change (2^16 - 4096 + 8*(511 - slot) % 2^16) % 2^16 = _
  omega

private theorem stack_offset (keep slot : Nat) (h : keep + slot < 512) :
    (liveOff slot - slotOff keep).toNat = 61440 + addr keep slot := by
  rw [UInt16.toNat_sub, raw_off _ (by omega), slotOff, UInt16.toNat_ofNat', addr]
  omega

theorem store_fits {keep slot : Nat} (hs : slot < 512)
    (fit : fits keep (.stxdw .r10 .r1 (liveOff slot)) = true) :
    keep + slot < 512 := by
  have h := of_decide_eq_true (p := 61440 + 8*keep ≤ (liveOff slot).toNat) fit
  rw [raw_off slot hs] at h
  omega

private theorem scratch_translate (keep slot : Nat) (w : Bool) (h : keep + slot < 512)
    (hp : r 10 = stackRegionStart + 4096) (hs : s.size = 4096) :
    (vaultMem b s).translate {} (r 10 + sx16 (liveOff slot - slotOff keep)) 8 w =
      some ⟨.stack, addr keep slot⟩ := by
  rw [hp, vault_stack_translate _ _ _ _ (by rw [stack_offset keep slot h]; omega)
    (by rw [stack_offset keep slot h, addr]; omega) (Nat.le_of_eq hs.symm),
    stack_offset keep slot h, Nat.add_sub_cancel_left]

theorem read (keep slot : Nat) (d : SbpfReg) (hd : d.mounted.val < 3)
    (h : keep + slot < 512) (hp : r 10 = stackRegionStart + 4096) (hs : s.size = 4096) :
    Transfer b [.ldxdw d .r10 (liveOff slot - slotOff keep)] r s
      (setRegFn r d.mounted (loadLE64 s (addr keep slot) 8)) s := by
    have hm := scratch_translate (b := b) keep slot false h hp hs
    have hh := loadReg (r := r) (b := b) (s := s) d .r10 (liveOff slot - slotOff keep)
      ⟨.stack, addr keep slot⟩ hd hm
    rw [vault_stack_load] at hh
    exact hh

theorem storeReg (off : UInt16) (dest : Nat)
    (ht : (vaultMem b s).translate {} (r 10 + sx16 off) 8 true = some ⟨.stack,dest⟩) :
    Transfer b [.stxdw .r10 .r1 off] r s r (storeLE64 s dest (r 1) 8) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro tail out k
  refine returns_step ?_ k
  intro text pc cu
  have cfg : ({text} : SvmProgram).memCfg = {} := rfl
  have hg (a : UInt64) : (vaultMem b s).growForWrite {} a 8 = vaultMem b s := rfl
  rw [svmV3RefStepAt, VaultPredicate.decoded_eq, VaultPredicate.decoded]
  change svmV3RefExec _ (.store .q 10 _ (.reg 1)) = _
  simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff,
    Nat.zero_le, decide_true, ↓reduceIte, cfg, SvmMemSz.bytes, hg, ht,
    SvmOperand.evalSx, vault_stack_store, UInt64.ofNat_add]
  rfl

theorem write (keep slot : Nat) (h : keep + slot < 512)
    (hp : r 10 = stackRegionStart + 4096) (hs : s.size = 4096) :
    Transfer b [.stxdw .r10 .r1 (liveOff slot - slotOff keep)] r s r
      (storeLE64 s (addr keep slot) (r 1) 8) :=
  storeReg _ _ (scratch_translate keep slot true h hp hs)

/-- Nine owner slots and the lowest word of the remaining frame can coexist.
The write and subsequent read both start at byte zero. -/
theorem frame_edge :
    let top := stackRegionStart + 4096
    let r : Regs := fun j => if j = 10 then top else 7
    let s := zeroBytes 4096
    let t := storeLE64 s 0 7 8
    let off := liveOff 502 - slotOff 9
    off = 61440 ∧ Transfer .empty [.stxdw .r10 .r1 off, .ldxdw .r1 .r10 off]
      r s (setRegFn r 1 7) t := by
  intro top r s t off
  have hs : s.size = 4096 := Array.size_replicate
  have ht : t.size = 4096 := by unfold t; rw [size_storeLE64, hs]
  have first := write (b := .empty) (r := r) 9 502 (by decide) rfl hs
  have last := read (b := .empty) (r := r) 9 502 .r1 (by decide) (by decide) rfl ht
  have hv : loadLE64 t (addr 9 502) 8 = 7 :=
    loadLE64_storeLE64_same s 0 7 (by rw [hs]; decide)
  rw [hv] at last
  exact ⟨rfl, first.append last⟩

end Transfer
end VaultLive

end Aurora.Target.ChainPackage
end
