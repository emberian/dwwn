module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Sidecar.MicroBlock
public import Aurora.Mounts.JauneEvmMount.Sidecar.Halt

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace Aurora.Mounts.JauneEvmMount

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift

namespace Sidecar

open execSidecarMicroBlock

private abbrev word (v : Fp251) := BitVec.ofNat 256 v.val

private abbrev wire (tape : List Fp251) (i : Nat) := vTapeGet fp251Ring tape i

private def represents (m : Nat → UInt8) (tape : List Fp251) (ok : Bool) : Prop :=
  (readWordBE m 0 == 0#256) = ok ∧
    ∀ i, readWordBE m (32 * (i + 1)) = word (wire tape i)

private theorem p251Word_toNat : p251Word.toNat = p251 := by
  unfold p251Word
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt p251_lt_word]

private theorem p251Word_ne_zero : (p251Word == 0#256) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro h
  have hNat := congrArg BitVec.toNat h
  rw [p251Word_toNat] at hNat
  have hGt := p251_gt_one
  change p251 = 0 at hNat
  omega

private theorem bitvec_or_eq_zero_iff (a b : EvmWord) :
    ((a ||| b) == 0#256) = ((a == 0#256) && (b == 0#256)) := by
  cases hA : (a == 0#256) <;> cases hB : (b == 0#256)
  · simp only [Bool.false_and]
    apply beq_eq_false_iff_ne.mpr
    intro hOr
    have hNe : a ≠ 0#256 := beq_eq_false_iff_ne.mp hA
    apply hNe
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hBit := congrArg (fun x : EvmWord => x.getLsbD i) hOr
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hBit
    simpa only [BitVec.getLsbD_zero] using hBit.1
  · simp only [Bool.false_and]
    have hB0 : b = 0#256 := eq_of_beq hB
    subst hB0
    simpa using hA
  · simp only [Bool.true_and]
    have hA0 : a = 0#256 := eq_of_beq hA
    subst hA0
    simpa using hB
  · have hA0 : a = 0#256 := eq_of_beq hA
    have hB0 : b = 0#256 := eq_of_beq hB
    subst hA0; subst hB0
    rfl

private theorem p251_sub_word_toNat (v : Nat) (hv : v < p251) :
    (p251Word - BitVec.ofNat 256 v).toNat = p251 - v := by
  have hp := p251_lt_word
  have hvLt : v < 2 ^ 256 := Nat.lt_trans hv p251_lt_word
  rw [BitVec.toNat_sub, p251Word_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvLt]
  have hEq : 2 ^ 256 - v + p251 = (p251 - v) + 2 ^ 256 := by omega
  rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem vTapeGet_append_single (tape : List Fp251) (v : Fp251) (k : Nat) :
    vTapeGet fp251Ring (tape ++ [v]) k =
      if k = tape.length then v else vTapeGet fp251Ring tape k := by
  unfold vTapeGet
  by_cases hEq : k = tape.length
  · subst hEq; simp
  · simp only [hEq, ↓reduceIte]
    by_cases hLt : k < tape.length
    · rw [List.getElem?_append_left hLt]
    · have h1 : (tape ++ [v])[k]? = none :=
        List.getElem?_eq_none (by simp only [List.length_append, List.length_singleton]; omega)
      have h2 : tape[k]? = none := List.getElem?_eq_none (by omega)
      rw [h1, h2]

private theorem mem_store_tape_inv {ok : Bool} (bytes : Nat → UInt8) (tape : List Fp251) (v : Fp251)
    (hSlot0 : (readWordBE bytes 0 == 0#256) = ok)
    (hWires : ∀ k, readWordBE bytes (32 * (k + 1)) = BitVec.ofNat 256 (vTapeGet fp251Ring tape k).val) :
    (readWordBE (writeWordBE bytes (32 * (tape.length + 1)) (BitVec.ofNat 256 v.val)) 0 == 0#256) = ok ∧
    (∀ k, readWordBE (writeWordBE bytes (32 * (tape.length + 1)) (BitVec.ofNat 256 v.val)) (32 * (k + 1)) =
      BitVec.ofNat 256 (vTapeGet fp251Ring (tape ++ [v]) k).val) := by
  constructor
  · rw [readWordBE_writeWordBE_disjoint bytes (32 * (tape.length + 1)) 0 _ (Or.inl (by omega))]
    exact hSlot0
  · intro k
    rw [vTapeGet_append_single]
    by_cases hEq : k = tape.length
    · subst hEq
      simp only [↓reduceIte]
      exact readWordBE_writeWordBE_eq bytes (32 * (tape.length + 1)) _
    · simp only [hEq, ↓reduceIte]
      rw [readWordBE_writeWordBE_disjoint bytes (32 * (tape.length + 1)) (32 * (k + 1)) _ (by omega)]
      exact hWires k

private theorem word_toNat (x : Fp251) : (word x).toNat = x.val := by
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans x.lt p251_lt_word)]

private theorem add_word (x y : Fp251) :
    evmAddmod (word x) (word y) p251Word = word (fp251Ring.add x y) := by
  unfold evmAddmod
  rw [p251Word_ne_zero, p251Word_toNat, word_toNat, word_toNat]
  rfl

private theorem mul_word (x y : Fp251) :
    evmMulmod (word x) (word y) p251Word = word (fp251Ring.mul x y) := by
  unfold evmMulmod
  rw [p251Word_ne_zero, p251Word_toNat, word_toNat, word_toNat]
  rfl

private theorem sub_word (x y : Fp251) :
    evmAddmod (word x) (p251Word - word y) p251Word =
      word (fp251Ring.add x (fp251Ring.neg y)) := by
  unfold evmAddmod
  rw [p251Word_ne_zero, p251Word_toNat, word_toNat, p251_sub_word_toNat y.val y.lt]
  change BitVec.ofNat 256 ((x.val + (p251 - y.val)) % p251) =
    BitVec.ofNat 256 ((x.val + (p251 - y.val) % p251) % p251)
  rw [Nat.add_mod_mod]

private theorem neg_word (x : Fp251) :
    evmAddmod (p251Word - word x) 0#256 p251Word = word (fp251Ring.neg x) := by
  unfold evmAddmod
  rw [p251Word_ne_zero, p251Word_toNat, p251_sub_word_toNat x.val x.lt]
  rfl

private theorem zero_word (x : Fp251) :
    (word x == 0#256) = decide (x = fp251Ring.zero) := by
  cases h : decide (x = fp251Ring.zero) with
  | true =>
    rw [of_decide_eq_true h]
    rfl
  | false =>
    apply beq_eq_false_iff_ne.mpr
    intro hz
    apply of_decide_eq_false h
    apply ModRing.mk_eq
    rw [← word_toNat x, hz]
    rfl

variable {inputs tape : List Fp251} {limit : Nat} {ok : Bool} {m : Nat → UInt8}

private theorem readWire (hm : represents m tape ok) (hl : 32 * limit < 2 ^ 256)
    (i : Nat) (hi : i + 2 ≤ limit) {s : List EvmWord} (hs : s.length < maxStackDepth) :
    execSidecarMicroBlock inputs limit (emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51])
      2 6 m s m (word (wire tape i) :: s) := by
  rw [← hm.2 i]
  exact (push _ hs).seq (load _ (by omega) (by omega))

private theorem writeWire (hm : represents m tape ok) (hl : 32 * limit < 2 ^ 256)
    (hd : tape.length + 2 ≤ limit) (v : Fp251) {code : List UInt8} {n fee : Nat}
    (run : execSidecarMicroBlock inputs limit code n fee m [] m [word v]) (hg : fee + 6 ≤ 45) :
    ∃ m', execSidecarMicroBlock inputs limit
      (code ++ emitPush32 (BitVec.ofNat 256 (32 * (tape.length + 1))) ++ [0x52])
      (n + 2) 45 m [] m' [] ∧ represents m' (tape ++ [v]) ok := by
  let off := 32 * (tape.length + 1)
  have place := run.seq (push (BitVec.ofNat 256 off) (by simp [maxStackDepth]))
  have finish := place.seq (store off (word v) (by unfold off; omega) (by unfold off; omega))
  exact ⟨_, finish.budget hg, mem_store_tape_inv m tape v hm.1 hm.2⟩

/-- Assertion failure is persistent. The OR operation updates exactly slot zero. -/
private theorem assertZero (hm : represents m tape ok) (hl : 32 * limit < 2 ^ 256)
    (i : Nat) (hi : i + 2 ≤ limit) :
    ∃ m', execSidecarMicroBlock inputs limit (compileVOpP251Bytes tape.length (.assertZero i))
      7 45 m [] m' [] ∧ represents m' tape (ok && decide (wire tape i = fp251Ring.zero)) := by
  have beginRead := pushZero (inputs := inputs) (limit := limit) (m := m) (s := []) (by decide)
  have acc := beginRead.seq (load 0 (by omega) (by decide))
  have pair := acc.seq (readWire hm hl i hi (by simp [maxStackDepth]))
  have flag := pair.seq (bitOr _ _)
  have slot := flag.seq (pushZero (by simp [maxStackDepth]))
  let value := word (wire tape i) ||| readWordBE m 0
  have write := slot.seq (store 0 value (by omega) (by decide))
  refine ⟨writeWordBE m 0 value, ?_, ?_, ?_⟩
  · simpa only [compileVOpP251Bytes, List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append] using write.budget (g := 45) (by decide)
  · unfold value
    rw [readWordBE_writeWordBE_eq, bitvec_or_eq_zero_iff, zero_word, hm.1, Bool.and_comm]
  · intro k
    rw [readWordBE_writeWordBE_disjoint m 0 (32 * (k + 1)) value (Or.inr (by omega))]
    exact hm.2 k

/-- Each block consumes an empty stack and leaves an empty stack. Wire writes
    and the error accumulator implement the two effects of `evalVOp`. -/
private theorem exec_single_vop_p251 (inputs : List Fp251)
    (hm : represents m tape ok) (hl : 32 * limit < 2 ^ 256) (op : VOp Fp251)
    (hi : match op with | .loadInput i => 32 * i < 2 ^ 256 | _ => True)
    (hs : vopMaxMemSlot tape.length op ≤ limit) :
    let out := evalVOp fp251Ring inputs (tape, ok) op
    ∃ m', execSidecarMicroBlock inputs limit (compileVOpP251Bytes tape.length op)
      (vopP251StepCount op) 45 m [] m' [] ∧ represents m' out.1 out.2 := by
  have start := push (inputs := inputs) (limit := limit) (m := m) (s := []) p251Word (by decide)
  cases op with
  | loadConst c =>
    simp only [vopMaxMemSlot] at hs
    exact writeWire hm hl hs c (push _ (by decide)) (by decide)
  | loadInput i =>
    simp only [vopMaxMemSlot] at hs
    exact writeWire hm hl hs (wire inputs i) ((push _ (by decide)).seq (calldata i hi)) (by decide)
  | addWires i j =>
    simp only [vopMaxMemSlot, Nat.max_le] at hs
    have r := start.seq (readWire hm hl j hs.2.2 (by simp [maxStackDepth]))
    have a := (r.seq (readWire hm hl i hs.2.1 (by simp [maxStackDepth]))).seq (addmod _ _ _)
    rw [add_word] at a
    simpa only [compileVOpP251Bytes, vopP251StepCount, evalVOp, List.append_assoc] using
      writeWire hm hl hs.1 _ a (by decide)
  | subWires i j =>
    simp only [vopMaxMemSlot, Nat.max_le] at hs
    have r := start.seq (readWire hm hl j hs.2.2 (by simp [maxStackDepth]))
    have neg := (r.seq (push p251Word (by simp [maxStackDepth]))).seq (sub _ _)
    have a := (neg.seq (readWire hm hl i hs.2.1 (by simp [maxStackDepth]))).seq (addmod _ _ _)
    rw [sub_word] at a
    simpa only [compileVOpP251Bytes, vopP251StepCount, evalVOp, List.append_assoc] using
      writeWire hm hl hs.1 _ a (by decide)
  | mulWires i j =>
    simp only [vopMaxMemSlot, Nat.max_le] at hs
    have r := start.seq (readWire hm hl j hs.2.2 (by simp [maxStackDepth]))
    have a := (r.seq (readWire hm hl i hs.2.1 (by simp [maxStackDepth]))).seq (mulmod _ _ _)
    rw [mul_word] at a
    simpa only [compileVOpP251Bytes, vopP251StepCount, evalVOp, List.append_assoc] using
      writeWire hm hl hs.1 _ a (by decide)
  | negWire i =>
    simp only [vopMaxMemSlot, Nat.max_le] at hs
    have r := (start.seq (pushZero (by simp [maxStackDepth]))).seq (readWire hm hl i hs.2 (by simp [maxStackDepth]))
    have neg := (r.seq (push p251Word (by simp [maxStackDepth]))).seq (sub _ _)
    have a := neg.seq (addmod _ _ _)
    rw [neg_word] at a
    simpa only [compileVOpP251Bytes, vopP251StepCount, evalVOp, List.append_assoc] using
      writeWire hm hl hs.1 _ a (by decide)
  | scaleWire k i =>
    simp only [vopMaxMemSlot, Nat.max_le] at hs
    have r := start.seq (readWire hm hl i hs.2 (by simp [maxStackDepth]))
    have a := (r.seq (push (word k) (by simp [maxStackDepth]))).seq (mulmod _ _ _)
    rw [mul_word] at a
    simpa only [compileVOpP251Bytes, vopP251StepCount, evalVOp, List.append_assoc] using
      writeWire hm hl hs.1 _ a (by decide)
  | assertZero i =>
    simp only [vopMaxMemSlot, Nat.max_le] at hs
    exact assertZero hm hl i hs.2

private theorem exec_vprog_p251_body (inputs : List Fp251) (ops : List (VOp Fp251))
    (hm : represents m tape ok) (hl : 32 * limit < 2 ^ 256)
    (hs : vprogMaxMemSlotAux tape.length ops ≤ limit)
    (hi : ∀ op ∈ ops, match op with | .loadInput i => 32 * i < 2 ^ 256 | _ => True) :
    let out := ops.foldl (evalVOp fp251Ring inputs) (tape, ok)
    ∃ m', execSidecarMicroBlock inputs limit (compileVProgP251Body tape.length ops)
      (vprogP251StepCount ops) (45 * ops.length) m [] m' [] ∧ represents m' out.1 out.2 := by
  induction ops generalizing tape ok m with
  | nil => exact ⟨_, execSidecarMicroBlock.empty, hm⟩
  | cons op rest ih =>
    simp only [vprogMaxMemSlotAux, Nat.max_le] at hs
    obtain ⟨m₁, r₁, hm₁⟩ := exec_single_vop_p251 inputs hm hl op (hi op (.head _)) hs.1
    have len : (evalVOp fp251Ring inputs (tape, ok) op).1.length = vopNextDst tape.length op := by
      cases op <;> simp [evalVOp, vopNextDst]
    obtain ⟨m₂, r₂, hm₂⟩ := ih hm₁ (by rw [len]; exact hs.2)
      (fun o ho => hi o (.tail _ ho))
    rw [len] at r₂
    refine ⟨m₂, ?_, hm₂⟩
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm _ 45]
    exact r₁.seq r₂

private theorem initially : represents (fun _ => 0) [] true := by
  have hz (off : Nat) : readWordBE (fun _ => 0) off = 0#256 := by
    have h : readBytesBE (fun _ => 0) off 32 = 0 := by
      apply readBytesBE_nat_eq _ 32 off 0 (by decide)
      intro j _
      simp
    rw [readWordBE, h]
  refine ⟨by rw [hz]; rfl, ?_⟩
  intro k
  rw [hz]
  simp [word, wire, vTapeGet, fp251Ring, ModRing.ringModel, ModRing.zero]

/-- The body proof is independent of the terminal continuation. The residual
    gas bound lets a caller supply a separately proved frame. -/
private theorem runBody (inputs : List Fp251) (prog : List (VOp Fp251)) (post : List UInt8)
    (gas reserve : Nat) (hAddr : VProgP251AddrValid prog)
    (hGas : p251GasBudget prog + reserve ≤ gas) :
    let out := evalVProg fp251Ring inputs prog
    let body := compileVProgP251Bytes prog
    ∃ m' size' gas', reserve ≤ gas' ∧ represents m' out.1 out.2 ∧
      runCancunFuel (vprogP251StepCount prog)
        (sidecarAt inputs (body ++ post) 0 gas (fun _ => 0) 0 []) =
      .next (sidecarAt inputs (body ++ post) body.length gas' m' size' []) := by
  obtain ⟨m', block, hm⟩ := exec_vprog_p251_body inputs prog initially hAddr.1 (Nat.le_refl _) hAddr.2
  obtain ⟨size', gas', _, hg, hr⟩ := block [] post 0 gas reserve (Nat.zero_le _) hGas
  exact ⟨m', size', gas', by omega, hm, hr⟩

end Sidecar

/-- Executing the body for its exact step count realizes every output wire of
    `evalVProg`. Slot zero is clear exactly when all assertions succeeded. -/
theorem p251_mulmod_sidecar_sound (inputs : List Fp251) (prog : List (VOp Fp251))
    (gas : Nat)
    (hAddr : VProgP251AddrValid prog)
    (hGas : p251GasBudget prog ≤ gas) :
    let (tape, ok) := evalVProg fp251Ring inputs prog
    ∃ sFinal : CancunState,
      runCancunFuel (vprogP251StepCount prog) (initP251CancunState inputs prog gas) = .next sFinal ∧
      (readWordBE sFinal.world.mem.bytes 0 == 0#256) = ok ∧
      (∀ k, readWordBE sFinal.world.mem.bytes (32 * (k + 1)) =
        BitVec.ofNat 256 (vTapeGet fp251Ring tape k).val) := by
  obtain ⟨m, size, g, _, inv, run⟩ := Sidecar.runBody inputs prog [] gas 0 hAddr hGas
  rw [List.append_nil] at run
  exact ⟨_, run, inv.1, inv.2⟩

/-- From frame entry the complete program takes STOP exactly on success and
    REVERT exactly on failure. Both paths return no data. The PUSH2 target
    bound is checked on byte length, independently of the memory bounds. -/
theorem p251_mulmod_sidecar_halted_iff (inputs : List Fp251) (prog : List (VOp Fp251))
    (gas : Nat) (hAddr : VProgP251AddrValid prog)
    (hDest : (compileVProgP251Bytes prog).length + 10 < 2 ^ 16)
    (hGas : p251GasBudget prog + 28 ≤ gas) :
    let ok := (evalVProg fp251Ring inputs prog).2
    let result := runCancunFuel (vprogP251StepCount prog + 8) (initCompleteSidecar inputs prog gas)
    ∃ t : CancunState, t.world.returnData = [] ∧ t.world.reverted = !ok ∧
      (result = .halted t 0 ↔ ok = true) ∧ (result = .halted t 1 ↔ ok = false) := by
  let body := compileVProgP251Bytes prog
  obtain ⟨m, size, g, hg, inv, run⟩ :=
    Sidecar.runBody inputs prog (sidecarHalt body.length) gas 28 hAddr hGas
  let cut := sidecarAt inputs (emitCompleteSidecarBytecode prog) body.length g m size []
  let ok := (evalVProg fp251Ring inputs prog).2
  obtain ⟨t, halt, rev, ret⟩ := execSidecarHalt prog cut ok rfl rfl rfl inv.1 hDest hg
  have full : runCancunFuel (vprogP251StepCount prog + 8) (initCompleteSidecar inputs prog gas) =
      .halted t (if ok then 0 else 1) :=
    (runCancunFuel_add (vprogP251StepCount prog) 8 _ cut run).trans halt
  refine ⟨t, ret, rev, ?_⟩
  rw [full]
  unfold ok
  cases (evalVProg fp251Ring inputs prog).2 <;> simp


/-! ## Typed STOP/REVERT ABI

Here the caller supplies authenticated `Fp251` values. Success uses STOP
with empty output. ABI 1 instead uses RETURN of the word one. This entry
implements the total `evalVProg` convention, including zero for absent inputs
and undefined wires. Address checks prevent wrapping such a read onto an
unrelated word. They do not establish source well-scopedness. -/

set_option backward.match.sparseCases false in
@[expose] def checkVProgP251Addr (prog : List (VOp Fp251)) : Bool :=
  decide (32 * vprogMaxMemSlot prog < 2 ^ 256) &&
    prog.all (fun op => match op with
      | .loadInput i => decide (32 * i < 2 ^ 256)
      | _ => true)

theorem checkVProgP251Addr_iff (prog : List (VOp Fp251)) :
    checkVProgP251Addr prog = true ↔ VProgP251AddrValid prog := by
  simp only [checkVProgP251Addr, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, VProgP251AddrValid]
  constructor
  · rintro ⟨h, r⟩
    refine ⟨h, fun op ho => ?_⟩
    specialize r op ho
    cases op <;> simp_all only [decide_eq_true_eq]
  · rintro ⟨h, r⟩
    refine ⟨h, fun op ho => ?_⟩
    specialize r op ho
    cases op <;> simp_all only [decide_eq_true_eq]

/-- Check every word address and the PUSH2 JUMPDEST before publishing code. -/
@[expose] def checkedTypedSidecarBytecode (prog : List (VOp Fp251)) : Option (List UInt8) :=
  if checkVProgP251Addr prog && decide ((compileVProgP251Bytes prog).length + 10 < 2 ^ 16)
  then some (emitCompleteSidecarBytecode prog)
  else none

theorem checkedTypedSidecarBytecode_iff (prog : List (VOp Fp251)) (code : List UInt8) :
    checkedTypedSidecarBytecode prog = some code ↔
      VProgP251AddrValid prog ∧ (compileVProgP251Bytes prog).length + 10 < 2 ^ 16 ∧
        emitCompleteSidecarBytecode prog = code := by
  simp [checkedTypedSidecarBytecode, checkVProgP251Addr_iff, and_assoc]

set_option backward.match.sparseCases false in
/-- Interpret the exit code, revert bit and buffer of a typed sidecar frame.
    Executing arbitrary bytecode requires a separate ABI decoder. -/
@[expose] def typedSidecarVerdict : IsaStepOutcome CancunState Unit → Option Bool
  | .halted s 0 => if !s.world.reverted && s.world.returnData.isEmpty then some true else none
  | .halted s 1 => if s.world.reverted && s.world.returnData.isEmpty then some false else none
  | _ => none

/-- Execute only the checked bytecode, with the body budget and terminal reserve.
    A rejected encoding produces `none`. A failed assertion produces `some false`. -/
@[expose] def runTypedSidecar (inputs : List Fp251) (prog : List (VOp Fp251)) : Option Bool := do
  let code ← checkedTypedSidecarBytecode prog
  let s := startFrame code (encodeFp251Calldata inputs) (p251GasBudget prog + 28)
    (fun _ => 0#256) (fun _ => 0#256)
  typedSidecarVerdict (runCancunFuel (vprogP251StepCount prog + 8) s)

/-- Exact verdict, including unavailable bytecode when an address does not fit. -/
theorem runTypedSidecar_verdict (inputs : List Fp251) (prog : List (VOp Fp251)) :
    runTypedSidecar inputs prog =
      (checkedTypedSidecarBytecode prog).map (fun _ => (evalVProg fp251Ring inputs prog).2) := by
  unfold runTypedSidecar
  cases h : checkedTypedSidecarBytecode prog with
  | none => rfl
  | some code =>
    obtain ⟨ha, hd, rfl⟩ := (checkedTypedSidecarBytecode_iff prog code).mp h
    obtain ⟨t, ret, rev, yes, no⟩ :=
      p251_mulmod_sidecar_halted_iff inputs prog _ ha hd (Nat.le_refl _)
    change typedSidecarVerdict (runCancunFuel (vprogP251StepCount prog + 8)
      (initCompleteSidecar inputs prog (p251GasBudget prog + 28))) =
        some (evalVProg fp251Ring inputs prog).2
    cases hv : (evalVProg fp251Ring inputs prog).2 with
    | true => rw [yes.mpr hv, typedSidecarVerdict, rev, ret, hv]; rfl
    | false => rw [no.mpr hv, typedSidecarVerdict, rev, ret, hv]; rfl

/-- The same typed program can stop or revert depending on its input.
    Overflowing byte offsets are rejected before execution. -/
theorem runTypedSidecar_examples :
    runTypedSidecar [fp251Ring.zero] [.loadInput 0, .assertZero 0] = some true ∧
    runTypedSidecar [fp251Ring.one] [.loadInput 0, .assertZero 0] = some false ∧
    runTypedSidecar [] [.loadInput (2 ^ 251)] = none := by
  simp only [runTypedSidecar_verdict]
  decide

end Aurora.Mounts.JauneEvmMount
