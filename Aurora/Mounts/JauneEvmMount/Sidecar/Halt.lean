module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Sidecar.CompilerAndLayout

/-! The deployed sidecar branches on the accumulated flag. The jump target must
be a boundary in the *entire* bytecode, even when the body embeds arbitrary
bytes, including 0x5b, in immediates. -/

set_option autoImplicit false

public section

namespace Aurora.Mounts.JauneEvmMount

open Aurora.Core.Syntax Aurora.Lift

/-- The three-byte flag test precedes the nine-byte terminal branch. -/
theorem sidecarHalt_length (n : Nat) : (sidecarHalt n).length = 12 := rfl

theorem emitCompleteSidecarBytecode_length (prog : List (VOp Fp251)) :
    (emitCompleteSidecarBytecode prog).length = (compileVProgP251Bytes prog).length + 12 := by
  simp only [emitCompleteSidecarBytecode, List.length_append, sidecarHalt_length]

/-- Checking the EIP-170 byte limit on the final program also guarantees that
the JUMPDEST address round-trips through the two-byte immediate. -/
theorem sidecar_target_fits (prog : List (VOp Fp251))
    (h : (emitCompleteSidecarBytecode prog).length ≤ 24576) :
    (compileVProgP251Bytes prog).length + 10 < 2 ^ 16 := by
  rw [emitCompleteSidecarBytecode_length] at h
  omega

/-- A fragment of whole instructions. The scanner can traverse this fragment,
leaving enough fuel to reach a later jump target. -/
private def Whole (chunk : List UInt8) : Prop :=
  ∀ (pre post code : List UInt8) (target fuel : Nat),
    code = pre ++ chunk ++ post →
    (pre ++ chunk).length ≤ target →
    target < pre.length + fuel →
    (∀ left, target < (pre ++ chunk).length + left →
      scanJumpDestsAux code target (pre ++ chunk).length left = true) →
    scanJumpDestsAux code target pre.length fuel = true

private theorem whole_nil : Whole [] := by
  intro pre _ _ _ fuel _ _ hf k
  simpa only [List.append_nil] using k fuel (by simpa only [List.append_nil] using hf)

private theorem whole_append {a b : List UInt8} (ha : Whole a) (hb : Whole b) :
    Whole (a ++ b) := by
  intro pre post code target fuel hc ht hf k
  rw [← List.append_assoc pre a b] at hc ht k
  refine ha pre (b ++ post) code target fuel (by rw [hc, List.append_assoc (pre ++ a)]) ?_ hf ?_
  · rw [List.length_append] at ht
    omega
  · intro left hleft
    exact hb (pre ++ a) post code target left hc ht hleft k

private theorem whole_instruction (b : UInt8) (payload : List UInt8)
    (h : (if 0x60 ≤ b.toNat ∧ b.toNat ≤ 0x7f then 1 + (b.toNat - 0x5f) else 1)
      = payload.length + 1) : Whole (b :: payload) := by
  intro pre post code target fuel hc ht hf k
  have hlen : (pre ++ b :: payload).length = pre.length + (payload.length + 1) := by
    rw [List.length_append, List.length_cons]
  rw [hlen] at ht k
  have hget : code.getD pre.length 0 = b := by simp [hc]
  have hpc : ¬ code.length ≤ pre.length := by
    rw [hc, List.length_append, hlen]
    omega
  cases fuel with
  | zero => omega
  | succ left =>
    rw [scanJumpDestsAux, ite_eq_right hpc, ite_eq_right (by omega),
      ite_eq_right (by simp only [beq_iff_eq]; omega), hget]
    simpa only [h] using k left (by omega)

private theorem whole_byte {b : UInt8} {bs : List UInt8}
    (h : ¬ (0x60 ≤ b.toNat ∧ b.toNat ≤ 0x7f)) (hs : Whole bs) : Whole (b :: bs) :=
  whole_append (a := [b]) (whole_instruction b [] (ite_eq_right h)) hs

private theorem whole_push32 (v : EvmWord) : Whole (emitPush32 v) := by
  apply whole_instruction 0x7f (wordToBytes32BE v)
  rw [wordToBytes32BE_length]
  decide

private theorem whole_vop (dst : Nat) (op : VOp Fp251) :
    Whole (compileVOpP251Bytes dst op) := by
  cases op <;> simp only [compileVOpP251Bytes]
  -- Match the fragment constructors before reducing any PUSH payloads.
  all_goals
    with_reducible repeat' first
      | exact whole_nil
      | exact whole_push32 _
      | apply whole_append
      | refine whole_byte (by decide) ?_

private theorem whole_body (ops : List (VOp Fp251)) (dst : Nat) :
    Whole (compileVProgP251Body dst ops) := by
  induction ops generalizing dst with
  | nil => exact whole_nil
  | cons op ops ih =>
    rw [compileVProgP251Body]
    exact whole_append (whole_vop dst op) (ih _)

private theorem whole_dest {chunk : List UInt8} (h : Whole chunk) :
    isValidJumpDest (chunk ++ [0x5b, 0]) chunk.length = true := by
  unfold isValidJumpDest
  refine h [] [0x5b, 0] _ _ _ rfl (Nat.le_refl _) (by simp; omega) ?_
  intro left hleft
  simp only [List.nil_append] at hleft ⊢
  cases left with
  | zero => omega
  | succ left =>
    rw [scanJumpDestsAux, ite_eq_right (by simp), ite_eq_right (by omega), ite_eq_left (by simp)]
    simp

/-- The branch skips exactly three failure instructions and lands on a genuine
JUMPDEST, for every possible encoding of every wire and constant. -/
theorem sidecarJumpDest (prog : List (VOp Fp251)) :
    isValidJumpDest (emitCompleteSidecarBytecode prog)
      ((compileVProgP251Bytes prog).length + 10) = true := by
  let body := compileVProgP251Bytes prog
  let dest := body.length + 10
  let payload := [UInt8.ofNat (dest / 256), UInt8.ofNat dest]
  let lead : List UInt8 := [0x5f, 0x51, 0x15] ++ (0x61 :: payload) ++ [0x57, 0x5f, 0x5f, 0xfd]
  have hlead : Whole lead := by
    refine whole_append (whole_append ?_ (whole_instruction 0x61 payload rfl)) ?_
    all_goals with_reducible repeat' first | exact whole_nil | refine whole_byte (by decide) ?_
  have h := whole_dest (whole_append (a := body) (whole_body prog 0) hlead)
  rw [List.append_assoc, List.length_append] at h
  exact h

set_option maxRecDepth 8192 in
private theorem decode_target (body : List UInt8) (h : body.length + 10 < 2 ^ 16) :
    decodeCancunAt (body ++ sidecarHalt body.length) (body.length + 3) =
      .push 2 (BitVec.ofNat 256 (body.length + 10)) := by
  rw [decodeCancunAt_append]
  change CancunOp.push 2 (BitVec.ofNat 256
    ((UInt8.ofNat ((body.length + 10) / 256)).toNat * 256 +
      ((UInt8.ofNat (body.length + 10)).toNat * 1 + 0))) = _
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  congr 2
  omega

private theorem slot_zero_expansion (m : Nat) :
    memoryExpansionCost m 0 32 ≤ 3 := by
  unfold memoryExpansionCost calcMemoryGasCost
  rw [show memorySizeAfterAccess m 0 32 = 32 * Nat.max (ceilDiv m 32) 1 by rfl,
    ceilDiv_32_mul]
  cases ceilDiv m 32 with
  | zero => decide
  | succ k =>
    rw [show Nat.max (k + 1) 1 = k + 1 from Nat.max_eq_left (by omega), Nat.sub_self]
    decide

private theorem consume_halt_step {s t : CancunState}
    (h : jauneCancunStep s = .next t) (n : Nat) :
    runCancunFuel (n+1) s = runCancunFuel n t := by
  rw [runCancunFuel, h]

/-- Run from the two PUSH0s through REVERT, with zero-length return data. -/
private theorem reject_halt (body : List UInt8) (w : CancunWorld) (g : Nat)
    (hc : w.code = body ++ sidecarHalt body.length) (hs : w.stack = []) (hg : 4 ≤ g) :
    ∃ t, runCancunFuel 3 ⟨w, g, body.length + 7⟩ = .halted t 1 ∧
      t.world.reverted = true ∧ t.world.returnData = [] := by
  have d7 : decodeCancunAt w.code (body.length + 7) = .push 0 0#256 := by
    rw [hc, decodeCancunAt_append]; rfl
  have d8 : decodeCancunAt w.code (body.length + 8) = .push 0 0#256 := by
    rw [hc, decodeCancunAt_append]; rfl
  have d9 : decodeCancunAt w.code (body.length + 9) = .revert := by
    rw [hc, decodeCancunAt_append]; rfl
  let s₀ : CancunState := ⟨w, g, body.length + 7⟩
  let s₁ : CancunState := ⟨{ w with stack := [0#256] }, g - 2, body.length + 8⟩
  let s₂ : CancunState := ⟨{ w with stack := [0#256, 0#256] }, g - 2 - 2, body.length + 9⟩
  have p₀ : jauneCancunStep s₀ = .next s₁ := by
    have h := jauneCancunStep_push s₀ 0 0#256 d7
      (by change w.stack.length < maxStackDepth; rw [hs]; decide) (by change 2 ≤ g; omega)
    simp only [s₀, hs] at h
    exact h
  have p₁ : jauneCancunStep s₁ = .next s₂ :=
    jauneCancunStep_push s₁ 0 0#256 d8 (by change 1 < maxStackDepth; decide) (by change 2 ≤ g - 2; omega)
  have empty : memoryExpansionCost w.mem.activeSize 0 0 = 0 := Nat.sub_self _
  have p₂ : jauneCancunStep s₂ =
      .halted ⟨{ w.rollback with stack := [], returnData := [] }, g - 2 - 2, body.length + 9⟩ 1 := by
    simp only [s₂, jauneCancunStep, d9, cancunApplyOp, BitVec.toNat_zero, empty,
      Nat.zero_le, decide_true, ↓reduceIte, Nat.sub_zero]
    rfl
  rw [consume_halt_step p₀ 2, consume_halt_step p₁ 1, runCancunFuel, p₂]
  exact ⟨_, rfl, rfl, rfl⟩

/-- The success branch lands on JUMPDEST and executes an explicit STOP. -/
private theorem accept_halt (body : List UInt8) (w : CancunWorld) (g : Nat)
    (hc : w.code = body ++ sidecarHalt body.length) (hg : 1 ≤ g) :
    ∃ t, runCancunFuel 3 ⟨w, g, body.length + 10⟩ = .halted t 0 ∧
      t.world.reverted = false ∧ t.world.returnData = [] := by
  have d10 : decodeCancunAt w.code (body.length + 10) = .jumpdest := by
    rw [hc, decodeCancunAt_append]; rfl
  have d11 : decodeCancunAt w.code (body.length + 11) = .stop := by
    rw [hc, decodeCancunAt_append]; rfl
  have j : jauneCancunStep ⟨w, g, body.length + 10⟩ = .next ⟨w, g - 1, body.length + 11⟩ := by
    simp only [jauneCancunStep, d10, cancunApplyOp, gasJumpdest, decide_eq_true hg, ↓reduceIte]
  have stop : jauneCancunStep ⟨w, g - 1, body.length + 11⟩ =
      .halted ⟨{ w with returnData := [], reverted := false }, g - 1, body.length + 11⟩ 0 := by
    simp only [jauneCancunStep, d11, cancunApplyOp, Nat.zero_le, decide_true, ↓reduceIte, Nat.sub_zero]
  rw [consume_halt_step j 2, runCancunFuel, stop]
  exact ⟨_, rfl, rfl, rfl⟩

private theorem jump_halt (body : List UInt8) (w : CancunWorld) (ok : Bool) (g : Nat)
    (hc : w.code = body ++ sidecarHalt body.length)
    (hv : isValidJumpDest w.code (body.length + 10) = true)
    (hd : body.length + 10 < 2 ^ 16) (hg : 14 ≤ g) :
    ∃ t, runCancunFuel 4
      ⟨{ w with stack := [BitVec.ofNat 256 (body.length + 10), boolToWord ok] },
       g, body.length + 6⟩ = .halted t (if ok then 0 else 1) ∧
      t.world.reverted = !ok ∧ t.world.returnData = [] := by
  have d6 : decodeCancunAt w.code (body.length + 6) = .jumpi := by
    rw [hc, decodeCancunAt_append]; rfl
  have hword : (BitVec.ofNat 256 (body.length + 10)).toNat = body.length + 10 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hj : jauneCancunStep
      ⟨{ w with stack := [BitVec.ofNat 256 (body.length + 10), boolToWord ok] },
       g, body.length + 6⟩ =
      .next ⟨{ w with stack := [] }, g - 10, body.length + (if ok then 10 else 7)⟩ := by
    have hfee := decide_eq_true (show gasHigh ≤ g by unfold gasHigh; omega)
    cases ok
    · simp only [jauneCancunStep, d6, cancunApplyOp,
        show (boolToWord false == 0#256) = true by decide, hfee, Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [jauneCancunStep, d6, cancunApplyOp, hword, hv,
        show (boolToWord true == 0#256) = false by decide, hfee, Bool.false_eq_true, ↓reduceIte]
      rfl
  rw [consume_halt_step hj 3]
  cases ok
  · exact reject_halt body _ (g - 10) hc rfl (by omega)
  · exact accept_halt body _ (g - 10) hc (by omega)

/-- The last eight instructions suffice even for the longer REVERT path.
The 28 gas reserve includes a first access to empty memory. -/
theorem execSidecarHalt (prog : List (VOp Fp251)) (s : CancunState) (ok : Bool)
    (hCode : s.world.code = emitCompleteSidecarBytecode prog)
    (hPc : s.pc = (compileVProgP251Bytes prog).length)
    (hStack : s.world.stack = [])
    (hFlag : (readWordBE s.world.mem.bytes 0 == 0#256) = ok)
    (hDest : (compileVProgP251Bytes prog).length + 10 < 2 ^ 16)
    (hGas : 28 ≤ s.gasRem) :
    ∃ t, runCancunFuel 8 s = .halted t (if ok then 0 else 1) ∧
      t.world.reverted = !ok ∧ t.world.returnData = [] := by
  let body := compileVProgP251Bytes prog
  change s.world.code = body ++ sidecarHalt body.length at hCode
  have d0 : decodeCancunAt s.world.code s.pc = .push 0 0#256 := by
    rw [hCode, hPc]
    exact decodeCancunAt_append body (sidecarHalt body.length) 0
  have d1 : decodeCancunAt s.world.code (body.length + 1) = .mload := by
    rw [hCode, decodeCancunAt_append]; rfl
  have d2 : decodeCancunAt s.world.code (body.length + 2) = .iszero := by
    rw [hCode, decodeCancunAt_append]; rfl
  have d3 : decodeCancunAt s.world.code (body.length + 3) =
      .push 2 (BitVec.ofNat 256 (body.length + 10)) := by
    rw [hCode]
    exact decode_target body hDest
  let s₁ : CancunState := ⟨{ s.world with stack := [0#256] }, s.gasRem - 2, body.length + 1⟩
  let w := { s.world with mem := (s.world.mem.loadWord 0).2 }
  let g := s.gasRem - 2 - (3 + memoryExpansionCost s.world.mem.activeSize 0 32)
  let s₂ : CancunState := ⟨{ w with stack := [readWordBE s.world.mem.bytes 0] }, g, body.length + 2⟩
  let s₃ : CancunState := ⟨{ w with stack := [boolToWord ok] }, g - 3, body.length + 3⟩
  have hExp := slot_zero_expansion s.world.mem.activeSize
  have hg : 20 ≤ g := by unfold g; omega
  have p₀ : jauneCancunStep s = .next s₁ := by
    have h := jauneCancunStep_push s 0 0#256 d0
      (by rw [hStack]; decide) (by change 2 ≤ s.gasRem; omega)
    rw [hStack, hPc] at h
    exact h
  have p₁ : jauneCancunStep s₁ = .next s₂ := by
    have hfee : gasVeryLow + memoryExpansionCost s.world.mem.activeSize 0 32 ≤ s.gasRem - 2 := by
      unfold gasVeryLow
      omega
    simp only [s₁, jauneCancunStep, d1, cancunApplyOp, BitVec.toNat_zero,
      decide_eq_true hfee, ↓reduceIte]
    rfl
  have p₂ : jauneCancunStep s₂ = .next s₃ := by
    have hfee : gasVeryLow ≤ g := by unfold gasVeryLow; omega
    simp only [s₂, w, jauneCancunStep, d2, cancunApplyOp, evmIsZero, hFlag,
      decide_eq_true hfee, ↓reduceIte]
    rfl
  have p₃ := jauneCancunStep_push s₃ 2 (BitVec.ofNat 256 (body.length + 10)) d3
    (by change 1 < maxStackDepth; decide) (by change 3 ≤ g - 3; omega)
  rw [consume_halt_step p₀ 7, consume_halt_step p₁ 6, consume_halt_step p₂ 5, consume_halt_step p₃ 4]
  have hv : isValidJumpDest s.world.code (body.length + 10) = true := by
    rw [hCode]
    exact sidecarJumpDest prog
  exact jump_halt body w ok (g - 3 - 3) hCode hv hDest (by omega)

end Aurora.Mounts.JauneEvmMount
