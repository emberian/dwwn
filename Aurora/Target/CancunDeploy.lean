module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Push32
public import Aurora.Target.ChainPackageDefs
public import Aurora.Target.EvmBytecode

public import Aurora.Target.CancunNonpayable

/-! Cancun creation. The prologue rejects value before executing the initializer.
The copier returns the runtime verbatim. Only successful code deposit installs
the resulting image and storage. Intrinsic transaction and initcode word costs
are paid by the enclosing transaction, outside the creation frame. -/

set_option autoImplicit false
set_option maxRecDepth 4096

public section

namespace Aurora.Target.ChainPackage

open Aurora.Lift
open Aurora.Target.JauneEvm
open Aurora.Mounts.JauneEvmMount

/-- PUSH2 size, DUP1, PUSH2 offset, PUSH0, CODECOPY, PUSH0, RETURN. -/
@[expose] def deployHeader (offset size : Nat) : List UInt8 :=
  [0x61, UInt8.ofNat (size / 256), UInt8.ofNat size, 0x80,
   0x61, UInt8.ofNat (offset / 256), UInt8.ofNat offset, 0x5f, 0x39, 0x5f, 0xf3]

theorem deployHeader_length (offset size : Nat) :
    (deployHeader offset size).length = 11 := rfl

/-- EIP-170 includes 24,576 bytes. EIP-3541 permits an empty program
and forbids the reserved first byte even for an otherwise valid length. -/
@[expose] def validCancunRuntimeCode (runtime : List UInt8) : Bool :=
  checkEip170ByteLength runtime.length && runtime.head? != some 0xef

theorem validCancunRuntimeCode_iff (runtime : List UInt8) :
    validCancunRuntimeCode runtime = true ↔
      runtime.length ≤ eip170MaxBytes ∧ runtime.head? ≠ some 0xef := by
  simp [validCancunRuntimeCode, checkEip170ByteLength]

/-- A storage initializer may follow the nonpayable guard. The initcode
limit also ensures that the relocated source offset fits PUSH2. -/
@[expose] def emitCancunDeployWithPrefix (preamble runtime : List UInt8) :
    Option (List UInt8) :=
  let offset := 20 + preamble.length
  if validCancunRuntimeCode runtime && decide (offset + runtime.length ≤ eip3860MaxInitcodeBytes) then
    some (nonpayableGuard ++ preamble ++ (deployHeader offset runtime.length ++ runtime))
  else none

@[expose] def emitCancunDeployInitcode (runtimeBytes : List UInt8) : Option (List UInt8) :=
  emitCancunDeployWithPrefix [] runtimeBytes

theorem emitCancunDeployWithPrefix_eq (preamble runtime : List UInt8) :
    emitCancunDeployWithPrefix preamble runtime =
      if validCancunRuntimeCode runtime = true ∧
          20 + preamble.length + runtime.length ≤ eip3860MaxInitcodeBytes then
        some (nonpayableGuard ++ preamble ++ (deployHeader (20 + preamble.length)
          runtime.length ++ runtime))
      else none := by
  simp only [emitCancunDeployWithPrefix, Bool.and_eq_true, decide_eq_true_eq]

theorem emitCancunDeployInitcode_eq (runtime : List UInt8) :
    emitCancunDeployInitcode runtime =
      if validCancunRuntimeCode runtime then
        some (nonpayableGuard ++ (deployHeader 20 runtime.length ++ runtime))
      else none := by
  rw [emitCancunDeployInitcode, emitCancunDeployWithPrefix_eq, List.length_nil,
    Nat.add_zero, List.append_nil]
  by_cases h : validCancunRuntimeCode runtime = true
  · have hi : 20 + runtime.length ≤ eip3860MaxInitcodeBytes := by
      have hn := ((validCancunRuntimeCode_iff _).mp h).1
      unfold eip170MaxBytes at hn
      unfold eip3860MaxInitcodeBytes
      omega
    rw [ite_eq_left (And.intro h hi), ite_eq_left h]
  · rw [ite_eq_right (fun hhi => h hhi.1), ite_eq_right h]

/-- No symbolic instruction begins with the code-deposit sentinel. The
sentinel is legal in an immediate, so looking for 0xef anywhere would be wrong. -/
theorem emitted_head_valid (ops : List CancunOp) : ((emitEvmBytes ops).head? != some 0xef) = true := by
  cases ops with
  | nil => rfl
  | cons i _ =>
    cases i <;> try rfl
    all_goals
      simp only [emitEvmBytes, List.flatMap_cons, StackSched.encode, List.cons_append,
        List.head?_cons, bne_iff_ne, ne_eq, Option.some.injEq]
      split
      · intro h
        have hv := congrArg UInt8.toNat h
        rw [UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)] at hv
        change _ = 239 at hv
        omega
      · decide

theorem deployInitcode_isSome_eq_checkEip170Fits (ops : List CancunOp) :
    (emitCancunDeployInitcode (emitEvmBytes ops)).isSome = checkEip170Fits ops := by
  rw [emitCancunDeployInitcode_eq, validCancunRuntimeCode, emitted_head_valid,
    Bool.and_true, emitEvmBytes_length_eq]
  unfold checkEip170Fits
  cases checkEip170ByteLength (evmByteLen ops) <;> rfl

/-- EIP-2 charges code deposit after the frame returns. -/
@[expose] def codeDepositGas (n : Nat) : Nat := 200 * n

/-- Output of successful contract creation. The storage and remaining gas are
taken from the very frame that returned the code. No partially initialized
contract is published on rejection or insufficient deposit gas. -/
@[expose] def settleCancunCreate : IsaStepOutcome CancunState Unit →
    Option (List UInt8 × (EvmWord → EvmWord) × Nat)
  | .halted u 0 =>
    let bytes := u.world.returnData
    let deposit := codeDepositGas bytes.length
    if !u.world.reverted && validCancunRuntimeCode bytes && decide (deposit ≤ u.gasRem) then
      some (bytes, u.world.storage, u.gasRem - deposit)
    else none
  | _ => none

theorem settleCancunCreate_iff (u : CancunState) :
    (settleCancunCreate (.halted u 0)).isSome = true ↔
      u.world.reverted = false ∧ validCancunRuntimeCode u.world.returnData = true ∧
      codeDepositGas u.world.returnData.length ≤ u.gasRem := by
  simp [settleCancunCreate, and_assoc]

/-- The first two pushes and DUP1 cost nine, the two PUSH0s four.
CODECOPY pays the expansion exactly once, and RETURN costs zero. -/
@[expose] def deployCopyGas (n : Nat) : Nat :=
  13 + (gasVeryLow + gasCopy * ceilDiv n 32 + memoryExpansionCost 0 0 n)

@[expose] def deployFrameGas (n : Nat) : Nat := 19 + deployCopyGas n

@[expose] def deployInitcodeGas (n : Nat) : Nat := deployFrameGas n + codeDepositGas n

private theorem decode_u16 (n : Nat) (h : n < 65536) :
    (UInt8.ofNat (n / 256)).toNat * 256 + ((UInt8.ofNat n).toNat * 1 + 0) = n := by
  change ((n / 256) % 256) * 256 + (n % 256 * 1 + 0) = n
  have hi : n / 256 < 256 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr h
  rw [Nat.mod_eq_of_lt hi, Nat.mul_one, Nat.add_zero, Nat.mul_comm]
  exact Nat.div_add_mod n 256

private theorem slice_of_getD (xs : List UInt8) (r : Nat → UInt8) (off : Nat)
    (h : ∀ i, i < xs.length → r (off + i) = xs.getD i 0) :
    sliceBytes r off xs.length = xs := by
  induction xs generalizing off with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, sliceBytes, show r off = x from h 0 (Nat.succ_pos _)]
    refine congrArg (List.cons x) (ih (off + 1) ?_)
    intro i hi
    rw [Nat.add_assoc, Nat.add_comm 1 i]
    exact h (i + 1) (Nat.succ_lt_succ hi)

/-- CODECOPY of the suffix followed by RETURN of exactly that interval gives
the original bytes. The initial contents outside the interval are arbitrary. -/
private theorem copy_slice (pre runtime : List UInt8) (m : EvmMem) :
    ((m.copyFrom 0 (fun i => (pre ++ runtime).getD i 0) pre.length runtime.length).readSlice
      0 runtime.length).1 = runtime := by
  apply slice_of_getD
  intro i hi
  have hn : (runtime.length == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp only [EvmMem.copyFrom, hn, Bool.false_eq_true, ↓reduceIte, copyBytes, Nat.zero_add,
    Nat.sub_zero, Nat.zero_le, hi, and_self, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem copy_return_gas (m : EvmMem) (r : Nat → UInt8) (src n : Nat)
    (hm : m.activeSize = 0) :
    memoryExpansionCost (m.copyFrom 0 r src n).activeSize 0 n = 0 := by
  by_cases hn : n = 0
  · simp [memoryExpansionCost, memorySizeAfterAccess, hn]
  have h : (n == 0) = false := beq_eq_false_iff_ne.mpr hn
  have hzero : ceilDiv 0 32 = 0 := rfl
  simp only [EvmMem.copyFrom, h, Bool.false_eq_true, ↓reduceIte, hm, memoryExpansionCost,
    memorySizeAfterAccess, Nat.zero_add, hzero, Nat.max_eq_right (Nat.zero_le _),
    ceilDiv_32_mul, Nat.max_self, Nat.sub_self]

private theorem decode_deployHeader (pre runtime : List UInt8)
    (hn : runtime.length < 65536) (ho : pre.length + 11 < 65536) :
    let code := pre ++ (deployHeader (pre.length + 11) runtime.length ++ runtime)
    decodeCancunAt code (pre.length + 0) = .push 2 (BitVec.ofNat 256 runtime.length) ∧
    decodeCancunAt code (pre.length + 3) = .dup 1 ∧
    decodeCancunAt code (pre.length + 4) = .push 2 (BitVec.ofNat 256 (pre.length + 11)) ∧
    decodeCancunAt code (pre.length + 7) = .push 0 0 ∧
    decodeCancunAt code (pre.length + 8) = .codecopy ∧
    decodeCancunAt code (pre.length + 9) = .push 0 0 ∧
    decodeCancunAt code (pre.length + 10) = .ret := by
  simp only [decodeCancunAt_append]
  refine ⟨?_, rfl, ?_, rfl, rfl, rfl, rfl⟩
  · exact congrArg (CancunOp.push 2 ∘ BitVec.ofNat 256) (decode_u16 _ hn)
  · exact congrArg (CancunOp.push 2 ∘ BitVec.ofNat 256) (decode_u16 _ ho)

private theorem paid (s : CancunState) (k g : Nat) (h : k ≤ g) :
    (if decide (k ≤ g) then IsaStepOutcome.next (EnvReq := Unit) s
     else .fault faultOutOfMeter) = .next s := by
  rw [ite_eq_left (decide_eq_true h)]

private theorem deploy_budget (gas fee : Nat) (hg : 13 + fee ≤ gas) :
    3 ≤ gas ∧ 3 ≤ gas - 3 ∧ 3 ≤ gas - 3 - 3 ∧ 2 ≤ gas - 3 - 3 - 3 ∧
    fee ≤ gas - 3 - 3 - 3 - 2 ∧ 2 ≤ gas - 3 - 3 - 3 - 2 - fee ∧
    gas - 3 - 3 - 3 - 2 - fee - 2 = gas - (13 + fee) := by
  simp only [Nat.sub_sub, Nat.reduceAdd]
  refine ⟨by omega, Nat.le_sub_of_add_le ?_, Nat.le_sub_of_add_le ?_,
    Nat.le_sub_of_add_le ?_, Nat.le_sub_of_add_le ?_, Nat.le_sub_of_add_le ?_, ?_⟩ <;> omega

/-- Run the installer at the boundary immediately after an initializer.
Storage, caller and transaction context may be arbitrary. The initializer
must leave the operand stack empty and have paid no memory expansion. -/
theorem deployWithPrefix_returns_exact_runtime
    (pre runtime : List UInt8) (w : CancunWorld) (gas : Nat)
    (hcode : pre ++ (deployHeader (pre.length + 11) runtime.length ++ runtime) = w.code)
    (hsize : runtime.length ≤ eip170MaxBytes)
    (bound : pre.length + 11 + runtime.length ≤ eip3860MaxInitcodeBytes)
    (hstack : w.stack = []) (hmem : w.mem.activeSize = 0)
    (hgas : deployCopyGas runtime.length ≤ gas) :
    ∃ u, runCancunFuel 7 ⟨w, gas, pre.length⟩ = .halted u 0 ∧
      u.world.returnData = runtime ∧ u.world.reverted = false ∧
      u.world.storage = w.storage ∧ u.world.tstorage = w.tstorage ∧
      u.gasRem = gas - deployCopyGas runtime.length := by
  unfold eip170MaxBytes at hsize
  unfold eip3860MaxInitcodeBytes at bound
  have hd := decode_deployHeader pre runtime (by omega) (by omega)
  dsimp only [Nat.add_zero] at hd
  rw [hcode] at hd
  obtain ⟨d0, d3, d4, d7, d8, d9, d10⟩ := hd
  let n := BitVec.ofNat 256 runtime.length
  let src := BitVec.ofNat 256 (pre.length + 11)
  have hn : n.toNat = runtime.length := Nat.mod_eq_of_lt (by omega)
  have ho : src.toNat = pre.length + 11 := Nat.mod_eq_of_lt (by omega)
  let fee := gasVeryLow + gasCopy * ceilDiv runtime.length 32 +
    memoryExpansionCost w.mem.activeSize 0 runtime.length
  have hcost : deployCopyGas runtime.length = 13 + fee := by
    simp only [deployCopyGas, fee, hmem]
  rw [hcost] at hgas ⊢
  let copied := w.mem.copyFrom 0 (fun i => w.code.getD i 0) (pre.length + 11) runtime.length
  let stage (pc gas : Nat) (stk : List EvmWord) (m : EvmMem) : CancunState :=
    ⟨{w with stack := stk, mem := m}, gas, pre.length + pc⟩
  let g₁ := gas - 3
  let g₂ := g₁ - 3
  let g₃ := g₂ - 3
  let g₄ := g₃ - 2
  let g₅ := g₄ - fee
  let g₆ := g₅ - 2
  let s₁ := stage 3 g₁ [n] w.mem
  let s₂ := stage 4 g₂ [n, n] w.mem
  let s₃ := stage 7 g₃ [src, n, n] w.mem
  let s₄ := stage 8 g₄ [0, src, n, n] w.mem
  let s₅ := stage 9 g₅ [n] copied
  let s₆ := stage 10 g₆ [0, n] copied
  let out : CancunState :=
    ⟨{ w with
        stack := []
        mem := (copied.readSlice 0 runtime.length).2
        returnData := (copied.readSlice 0 runtime.length).1
        reverted := false },
     g₆, pre.length + 10⟩
  obtain ⟨p₀,p₁,p₂,p₃,p₄,p₅,p₆⟩ := deploy_budget gas fee hgas
  have h₀ : jauneCancunStep ⟨w, gas, pre.length⟩ = .next s₁ := by
    have hp := jauneCancunStep_push ⟨w, gas, pre.length⟩ 2 n d0
      (show w.stack.length < maxStackDepth by rw [hstack]; decide) p₀
    simp only [hstack] at hp
    exact hp
  have h₁ : jauneCancunStep s₁ = .next s₂ := by
    simp only [jauneCancunStep, s₁, stage, d3, cancunApplyOp]
    exact paid s₂ 3 g₁ p₁
  have h₂ : jauneCancunStep s₂ = .next s₃ := by
    exact jauneCancunStep_push s₂ 2 src d4 (show 2 < maxStackDepth by decide) p₂
  have h₃ : jauneCancunStep s₃ = .next s₄ := by
    exact jauneCancunStep_push s₃ 0 0 d7 (show 3 < maxStackDepth by decide) p₃
  have h₄ : jauneCancunStep s₄ = .next s₅ := by
    simp only [jauneCancunStep, s₄, stage, d8, cancunApplyOp, hn, ho]
    exact paid s₅ fee g₄ p₄
  have h₅ : jauneCancunStep s₅ = .next s₆ := by
    exact jauneCancunStep_push s₅ 0 0 d9 (show 1 < maxStackDepth by decide) p₅
  have hfree : memoryExpansionCost copied.activeSize 0 runtime.length = 0 :=
    copy_return_gas _ _ _ _ hmem
  have h₆ : jauneCancunStep s₆ = .halted out 0 := by
    simp only [jauneCancunStep, s₆, stage, d10, cancunApplyOp, hn, show (0 : EvmWord).toNat = 0 by rfl,
      hfree, Nat.zero_le, decide_true, ↓reduceIte, Nat.sub_zero]
    rfl
  refine ⟨out, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · simp only [runCancunFuel, h₀, h₁, h₂, h₃, h₄, h₅, h₆]
  · let init := pre ++ deployHeader (pre.length + 11) runtime.length
    have hc : w.code = init ++ runtime := by
      rw [← hcode, ← List.append_assoc]
    have hi : pre.length + 11 = init.length := by
      simp only [init, List.length_append, deployHeader_length]
    change (copied.readSlice 0 runtime.length).1 = runtime
    unfold copied
    rw [hc, hi]
    exact copy_slice _ _ _
  · exact p₆

/-- Nonzero endowment reverts before any initializer runs, for every emitted
constructor and every incoming storage snapshot. -/
theorem deployWithPrefix_rejects_value (pre runtime : List UInt8) (w : CancunWorld)
    (gas : Nat) (hemitted : emitCancunDeployWithPrefix pre runtime = some w.code)
    (hs : w.stack = []) (hv : w.callvalue ≠ 0) (hg : 22 ≤ gas) :
    runCancunFuel 7 ⟨w,gas,0⟩ =
      .halted ⟨{w.rollback with stack := [], returnData := []},gas-22,7⟩ 1 := by
  rw [emitCancunDeployWithPrefix_eq] at hemitted
  split at hemitted
  case isFalse => contradiction
  have code := (Option.some.inj hemitted).symm
  rw [List.append_assoc] at code
  exact run_nonpayable_revert w _ gas code hs hv hg

/-- Exact frame output for any runtime accepted by the two code limits.
This theorem stops at RETURN, so it also applies when the deposit will fail. -/
theorem deployFrame_returns_exact_runtime (runtime : List UInt8)
    (gas : Nat) (st ts : EvmWord → EvmWord)
    (valid : validCancunRuntimeCode runtime = true)
    (hgas : deployFrameGas runtime.length ≤ gas) :
    ∃ init u, emitCancunDeployInitcode runtime = some init ∧
      init.length = 20 + runtime.length ∧ init.length ≤ eip3860MaxInitcodeBytes ∧
      runCancunFuel 12 (startFrame init [] gas st ts) = .halted u 0 ∧
      u.world.returnData = runtime ∧ u.world.reverted = false ∧
      u.world.storage = st ∧ u.world.tstorage = ts ∧
      u.gasRem = gas - deployFrameGas runtime.length := by
  let tail := deployHeader 20 runtime.length ++ runtime
  let init := nonpayableGuard ++ tail
  have emit : emitCancunDeployInitcode runtime = some init := by
    rw [emitCancunDeployInitcode_eq, ite_eq_left valid]
  have len : init.length = 20 + runtime.length := by
    simp only [init, tail, List.length_append, deployHeader_length, nonpayableGuard_length,
      ← Nat.add_assoc]
  have size := ((validCancunRuntimeCode_iff _).mp valid).1
  have bound : init.length ≤ eip3860MaxInitcodeBytes := by
    unfold eip170MaxBytes at size
    unfold eip3860MaxInitcodeBytes
    omega
  let w := (startFrame init [] gas st ts).world
  unfold deployFrameGas at hgas ⊢
  have guard := run_nonpayable_zero w tail gas rfl rfl rfl (by omega)
  obtain ⟨u, run, bytes, ok, slots, temp, left⟩ :=
    deployWithPrefix_returns_exact_runtime nonpayableGuard runtime w (gas-19)
      rfl size (len ▸ bound : 20 + runtime.length ≤ eip3860MaxInitcodeBytes)
      rfl rfl (by omega)
  refine ⟨init, u, emit, len, bound, ?_, bytes, ok, slots, temp, ?_⟩
  · exact (runCancunFuel_add 5 7 _ _ guard).trans run
  · rw [left, Nat.sub_sub]

/-- Both the exact code returned at pc 19 and successful post-RETURN deposit
are proved. Gas is the frame allotment after transaction-level costs. -/
theorem deployInitcode_returns_exact_runtime (runtime : List UInt8)
    (gas : Nat) (st ts : EvmWord → EvmWord)
    (valid : validCancunRuntimeCode runtime = true)
    (hgas : deployInitcodeGas runtime.length ≤ gas) :
    ∃ init u, emitCancunDeployInitcode runtime = some init ∧
      init.length = 20 + runtime.length ∧ init.length ≤ eip3860MaxInitcodeBytes ∧
      runCancunFuel 12 (startFrame init [] gas st ts) = .halted u 0 ∧
      u.world.returnData = runtime ∧ u.world.reverted = false ∧
      u.world.storage = st ∧ u.world.tstorage = ts ∧
      u.gasRem = gas - deployFrameGas runtime.length ∧
      settleCancunCreate (.halted u 0) = some (runtime, st, gas - deployInitcodeGas runtime.length) := by
  unfold deployInitcodeGas at hgas ⊢
  obtain ⟨init,u,emit,len,bound,run,bytes,ok,slots,temp,left⟩ :=
    deployFrame_returns_exact_runtime runtime gas st ts valid (by omega)
  refine ⟨init,u,emit,len,bound,run,bytes,ok,slots,temp,left,?_⟩
  have fee : codeDepositGas runtime.length ≤ gas - deployFrameGas runtime.length := by omega
  simp only [settleCancunCreate, bytes, ok, slots, left, valid, decide_eq_true fee,
    Bool.not_false, Bool.true_and, ↓reduceIte, Nat.sub_sub]

/-- At one gas short of the code deposit a nonempty runtime is still copied
and returned, but no code or storage is installed. -/
theorem deployInitcode_short_deposit (runtime : List UInt8) (st ts : EvmWord → EvmWord)
    (valid : validCancunRuntimeCode runtime = true) (hne : runtime ≠ []) :
    let gas := deployInitcodeGas runtime.length - 1
    ∃ init u, emitCancunDeployInitcode runtime = some init ∧
      runCancunFuel 12 (startFrame init [] gas st ts) = .halted u 0 ∧
      u.world.returnData = runtime ∧ settleCancunCreate (.halted u 0) = none := by
  intro gas
  have len := List.length_pos_iff.mpr hne
  have low : deployFrameGas runtime.length ≤ gas := by
    unfold gas deployInitcodeGas codeDepositGas
    omega
  have short : ¬codeDepositGas runtime.length ≤ gas - deployFrameGas runtime.length := by
    unfold gas deployInitcodeGas codeDepositGas
    omega
  obtain ⟨init,u,emit,_,_,run,bytes,ok,_,_,left⟩ :=
    deployFrame_returns_exact_runtime runtime gas st ts valid low
  refine ⟨init,u,emit,run,bytes,?_⟩
  simp only [settleCancunCreate, bytes, ok, left, valid, decide_eq_false short,
    Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]

theorem deployInitcode_EF_rejected (tail : List UInt8) :
    emitCancunDeployInitcode (0xef :: tail) = none := by
  simp [emitCancunDeployInitcode_eq, validCancunRuntimeCode]

end Aurora.Target.ChainPackage

end
