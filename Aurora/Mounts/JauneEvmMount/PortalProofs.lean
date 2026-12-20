module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.PortalRuntime

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

public section

namespace Aurora.Mounts.JauneEvmMount

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift

private abbrev guardSteps := 222
private abbrev guardGas := 16005

theorem portal_jumpdest_valid :
    isValidJumpDest portalRotateCode portalCommitJumpDest = true ∧
    decodeCancunAt portalRotateCode branchPc = .jumpi ∧
    decodeCancunAt portalRotateCode (branchPc + 3) = .revert := by
  exact ⟨by decide +kernel, rfl, rfl⟩

/- The guard is straight-line and its cost is independent of the stack words
and initial balances. Only use this rule on instructions whose transition
does not inspect the incoming gas or terminate execution. -/
private def linearOp : CancunOp → Bool
  | .stop | .ret | .revert | .invalid | .gas | .sstore => false
  | _ => true

private def linearStep (s : CancunState) : Option CancunState :=
  let op := decodeCancunAt s.world.code s.pc
  if linearOp op then
    match cancunApplyOp op s.world s.pc 0 with
    | some (w, _, cost, pc) =>
      if decide (cost ≤ s.gasRem) then some ⟨w, s.gasRem - cost, pc⟩ else none
    | none => none
  else none

private def linearRun : Nat → CancunState → Option CancunState
  | 0, s => some s
  | n + 1, s => (linearStep s).bind (linearRun n)

private def topUp (s : CancunState) (extra : Nat) : CancunState :=
  { s with gasRem := s.gasRem + extra }

private theorem linear_step_paid (s t : CancunState) (extra : Nat) (h : linearStep s = some t) :
    jauneCancunStep (topUp s extra) = .next (topUp t extra) := by
  let op := decodeCancunAt s.world.code s.pc
  unfold linearStep at h
  dsimp only at h
  split at h
  · rename_i hl
    change linearOp op = true at hl
    change (match cancunApplyOp op s.world s.pc 0 with
      | some (w, _, cost, pc) => if decide (cost ≤ s.gasRem) then some (CancunState.mk w (s.gasRem-cost) pc) else none
      | none => none) = some t at h
    have he : cancunApplyOp op s.world s.pc (s.gasRem + extra) =
        cancunApplyOp op s.world s.pc 0 := by
      cases heq : op <;> rw [heq] at hl <;> first | rfl | contradiction
    have hs : jauneCancunStep (topUp s extra) =
        match cancunApplyOp op s.world s.pc (s.gasRem + extra) with
        | none => .fault faultMemAccess
        | some (w, _, cost, pc) =>
          if decide (cost ≤ s.gasRem + extra) then .next ⟨w, s.gasRem + extra - cost, pc⟩
          else .fault faultOutOfMeter := by
      unfold jauneCancunStep
      dsimp only [topUp]
      change linearOp (decodeCancunAt s.world.code s.pc) = true at hl
      unfold op
      cases heq : decodeCancunAt s.world.code s.pc <;> rw [heq] at hl <;>
        first | rfl | contradiction
    rw [hs, he]
    cases ha : cancunApplyOp op s.world s.pc 0 with
    | none => rw [ha] at h; cases h
    | some tuple =>
      rcases tuple with ⟨w, spans, cost, pc⟩
      rw [ha] at h
      simp only [decide_eq_true_eq] at h ⊢
      split at h
      · rename_i hc
        injection h with ht
        rw [← ht, ite_eq_left (by omega : cost ≤ s.gasRem + extra)]
        simp only [topUp, show s.gasRem + extra - cost = s.gasRem - cost + extra by omega]
      · cases h
  · cases h

private theorem linear_run_paid (n : Nat) (s t : CancunState) (extra : Nat)
    (h : linearRun n s = some t) :
    runCancunFuel n (topUp s extra) = .next (topUp t extra) := by
  induction n generalizing s with
  | zero =>
    have e : s = t := Option.some.inj h
    rw [e, runCancunFuel]
  | succ n ih =>
    rw [linearRun] at h
    cases hs : linearStep s with
    | none => rw [hs] at h; cases h
    | some u =>
      rw [hs] at h
      rw [runCancunFuel, linear_step_paid s u extra hs]
      exact ih u h

private def cdWord (cd : List UInt8) (i : Nat) : EvmWord :=
  readWordBE (fun k => cd.getD k 0) (32 * i)

private def cdStep (cd : List UInt8) : RotateNext :=
  let a := cdWord cd
  ⟨⟨a 0, a 1, a 2, a 3⟩, a 4, a 5, a 6⟩

private def cdReceipt (cd : List UInt8) : PortalReceipt :=
  let a := cdWord cd
  ⟨a 7, a 8, a 9, a 10, a 11, a 12, a 13⟩

private theorem wordToBytes32BE_length (x : EvmWord) : (wordToBytes32BE x).length = 32 := by
  simp [wordToBytes32BE]

private theorem cd_read (xs : List EvmWord) (i : Nat) (x : EvmWord) (hx : xs[i]? = some x) :
    cdWord (xs.flatMap wordToBytes32BE) i = x := by
  induction xs generalizing i with
  | nil => simp at hx
  | cons y ys ih =>
    cases i with
    | zero =>
      have he : y = x := Option.some.inj hx
      subst y
      exact readWordBE_writeWordBE_eq (fun _ => 0) 0 x
    | succ i =>
      rw [← ih i hx]
      unfold cdWord readWordBE
      apply congrArg (BitVec.ofNat 256)
      apply readBytesBE_shift
      intro j _
      simp only [List.flatMap_cons, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [wordToBytes32BE_length]; omega),
        wordToBytes32BE_length, show 32 * (i+1) + j - 32 = 32 * i + j by omega]

private theorem cd_roundtrip (step : RotateNext) (p : PortalReceipt) :
    let cd := encodePortalCalldata step p
    cdStep cd = step ∧ cdReceipt cd = p ∧ cd.length = 448 := by
  let xs := [step.next.era, step.next.stateRoot, step.next.gapRoot, step.next.wheelRoot,
    step.batchDaRoot, step.outboxRoot, step.reserveDelta, p.digest, p.x, p.y,
    p.c0, p.c1, p.c2, p.sibling]
  let a := cdWord (encodePortalCalldata step p)
  have h0 : a 0 = step.next.era := cd_read xs 0 _ rfl
  have h1 : a 1 = step.next.stateRoot := cd_read xs 1 _ rfl
  have h2 : a 2 = step.next.gapRoot := cd_read xs 2 _ rfl
  have h3 : a 3 = step.next.wheelRoot := cd_read xs 3 _ rfl
  have h4 : a 4 = step.batchDaRoot := cd_read xs 4 _ rfl
  have h5 : a 5 = step.outboxRoot := cd_read xs 5 _ rfl
  have h6 : a 6 = step.reserveDelta := cd_read xs 6 _ rfl
  have h7 : a 7 = p.digest := cd_read xs 7 _ rfl
  have h8 : a 8 = p.x := cd_read xs 8 _ rfl
  have h9 : a 9 = p.y := cd_read xs 9 _ rfl
  have h10 : a 10 = p.c0 := cd_read xs 10 _ rfl
  have h11 : a 11 = p.c1 := cd_read xs 11 _ rfl
  have h12 : a 12 = p.c2 := cd_read xs 12 _ rfl
  have h13 : a 13 = p.sibling := cd_read xs 13 _ rfl
  refine ⟨?_, ?_, rfl⟩
  · change RotateNext.mk ⟨a 0, a 1, a 2, a 3⟩ (a 4) (a 5) (a 6) = step
    rw [h0,h1,h2,h3,h4,h5,h6]
  · change PortalReceipt.mk (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) = p
    rw [h7,h8,h9,h10,h11,h12,h13]

private theorem and_word (x y : Bool) :
    (boolToWord x &&& boolToWord y) = boolToWord (x && y) := by
  cases x <;> cases y <;> rfl

private theorem or_word (x y : Bool) :
    (boolToWord x ||| boolToWord y) = boolToWord (x || y) := by
  cases x <;> cases y <;> rfl

private theorem iszero_word (x : Bool) : evmIsZero (boolToWord x) = boolToWord (!x) := by
  cases x <;> rfl

private def storedWord (r : EvmWord) := readWordBE (writeWordBE (fun _ => 0) 0 r) 0

/-- Guard word before the final conditional jump, in EVM stack order. -/
private def guardWord (st : Slots) (step : RotateNext) (p : PortalReceipt) (len : Nat) : EvmWord :=
  let root := st slotReceipts
  let r := storedWord (receiptChallenge root p)
  let g := evmEq 448 (BitVec.ofNat 256 len)
  let g := evmIsZero (evmLt step.next.era (st slotEra)) &&& g
  let g := evmIsZero (evmIsZero step.next.stateRoot) &&& g
  let g := evmEq (portalStmtDigest (portalStatement st step)) p.digest &&& g
  let g := evmLt p.x receiptModulus &&& g
  let g := evmLt p.y receiptModulus &&& g
  let g := evmLt p.c0 receiptModulus &&& g
  let g := evmLt p.c1 receiptModulus &&& g
  let g := evmLt p.c2 receiptModulus &&& g
  let g := (evmEq (receiptHash [p.sibling, receiptLeaf p]) root |||
    evmEq (receiptHash [receiptLeaf p, p.sibling]) root) &&& g
  let g := evmEq (receiptSum p) step.reserveDelta &&& g
  boolToWord (receiptEval p r) &&& g

private theorem guard_spec (st : Slots) (step : RotateNext) (p : PortalReceipt) :
    guardWord st step p 448 = boolToWord (portalAccept st step p) := by
  have hNz : evmIsZero (evmIsZero step.next.stateRoot) =
      boolToWord (decide (step.next.stateRoot ≠ 0#256)) := by
    change evmIsZero (boolToWord (step.next.stateRoot == 0#256)) = _
    rw [iszero_word]
    congr 1
  have hEra : evmIsZero (evmLt step.next.era (st slotEra)) =
      boolToWord (decide ((st slotEra).toNat ≤ step.next.era.toNat)) := by
    rw [evmLt, iszero_word]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp
  unfold guardWord
  rw [hNz, hEra]
  simp only [storedWord, readWordBE_writeWordBE_eq, evmEq, evmLt,
    portalAccept, verifyReceipt, receiptPath, and_word, or_word, Bool.and_assoc,
    show ((448 : EvmWord) == BitVec.ofNat 256 448) = true by decide, Bool.and_true]

private def guardState (st : Slots) (cd : List UInt8) (mem : EvmMem) (gas : Nat)
    (test : EvmWord) : CancunState :=
  let s := startFrame portalRotateCode cd gas st (fun _ => 0)
  let warm := ([0,4,5,0,1,2,3,6,6,6] : List EvmWord).foldl warmSlotAdd (fun _ => false)
  let w := { s.world with
    stack := [BitVec.ofNat 256 portalCommitJumpDest, test]
    mem := mem
    warmSlots := warm }
  { s with world := w, pc := branchPc }

/- Compare the stack, frame, gas and pc. The commit block reads only calldata
and the rejection block returns zero bytes so neither needs scratch memory. -/
private def eraseScratch (s : CancunState) : CancunState :=
  { s with world := { s.world with mem := EvmMem.empty } }

/-- The guard lays out words in order before passing the corresponding byte slice to Keccak. -/
private def layPortalWords (bytes : Nat → UInt8) (base : Nat) : List EvmWord → Nat → UInt8
  | [] => bytes
  | w :: ws => layPortalWords (writeWordBE bytes base w) (base + 32) ws

private theorem layPortalWords_before (bytes : Nat → UInt8) (base : Nat) (ws : List EvmWord)
    (i : Nat) (hi : i < base) : layPortalWords bytes base ws i = bytes i := by
  induction ws generalizing bytes base with
  | nil => rfl
  | cons w ws ih =>
    rw [layPortalWords, ih _ _ (by omega)]
    simp only [writeWordBE, Nat.not_le_of_lt hi, false_and, ↓reduceIte]

private theorem slice_append_portal (bytes : Nat → UInt8) (base n k : Nat) :
    sliceBytes bytes base (n+k) =
      sliceBytes bytes base n ++ sliceBytes bytes (base+n) k := by
  induction n generalizing base with
  | zero => rw [Nat.zero_add, Nat.add_zero, sliceBytes, List.nil_append]
  | succ n ih =>
    rw [Nat.succ_add, sliceBytes, sliceBytes, ih, List.cons_append,
      show base+1+n = base+(n+1) by omega]

private theorem slice_word_portal (bytes : Nat → UInt8) (base : Nat) (w : EvmWord)
    (ws : List EvmWord) :
    sliceBytes (layPortalWords (writeWordBE bytes base w) (base + 32) ws) base 32 =
      wordToBytes32BE w := by
  let out := layPortalWords (writeWordBE bytes base w) (base + 32) ws
  have h : ∀ (n i : Nat), i + n ≤ 32 →
      sliceBytes out (base + i) n = sliceBytes (wordByteBE w) i n := by
    intro n
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro i hi
      rw [sliceBytes, sliceBytes, Nat.add_assoc, ih (i+1) (by omega)]
      congr 1
      unfold out
      rw [layPortalWords_before _ _ _ _ (by omega)]
      simp only [writeWordBE, show base ≤ base + i ∧ base + i < base + 32 by omega,
        true_and, ↓reduceIte, Nat.add_sub_cancel_left]
  exact (h 32 0 (by decide)).trans (by rfl)

private theorem slicePortalWords (bytes : Nat → UInt8) (base : Nat) (ws : List EvmWord) :
    sliceBytes (layPortalWords bytes base ws) base (ws.length * 32) =
      ws.flatMap wordToBytes32BE := by
  induction ws generalizing bytes base with
  | nil => rfl
  | cons w ws ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, layPortalWords,
      slice_append_portal, slice_word_portal, ih, List.flatMap_cons]


/-- A cut in the guard tracks PC, cumulative gas, warmed storage keys,
active memory size, memory bytes and the stack. Each row below is checked
against both the decoder and the runtime operation. -/
private def guardCut (st : Slots) (cd : List UInt8) (pc spent warm size : Nat)
    (bytes : Nat → UInt8) (stack : List EvmWord) : CancunState :=
  let w := (startFrame portalRotateCode cd guardGas st (fun _ => 0)).world
  let warmFn := (([0,4,5,0,1,2,3,6,6,6] : List EvmWord).take warm).foldl warmSlotAdd (fun _ => false)
  ⟨{ w with stack := stack, mem := ⟨bytes, size⟩, warmSlots := warmFn }, guardGas - spent, pc⟩

/-- Each row is checked against the bytecode decoder, the semantic step and
the gas balance. Only the post-state needs to be written at the call site. -/
private theorem guardRow {st : Slots} {cd : List UInt8} {n : Nat}
    {pc spent warm size : Nat} {bytes : Nat → UInt8} {stack : List EvmWord}
    {out : Option CancunState}
    (pc' spent' warm' size' : Nat) (bytes' : Nat → UInt8) (stack' : List EvmWord)
    (op : CancunOp) (fee : Nat) (accesses : List (Nat × Nat))
    (next : (linearRun n (guardCut st cd pc' spent' warm' size' bytes' stack')).map eraseScratch = out)
    (he : cancunApplyOp op (guardCut st cd pc spent warm size bytes stack).world pc 0 =
      some ((guardCut st cd pc' spent' warm' size' bytes' stack').world, accesses, fee, pc') := by rfl)
    (hd : decodeCancunAt portalRotateCode pc = op := by rfl)
    (hl : linearOp op = true := by rfl)
    (hc : fee ≤ guardGas - spent ∧ spent' = spent + fee := by decide +kernel) :
    (linearRun (n+1) (guardCut st cd pc spent warm size bytes stack)).map eraseScratch = out := by
  have hs : linearStep (guardCut st cd pc spent warm size bytes stack) =
      some (guardCut st cd pc' spent' warm' size' bytes' stack') := by
    unfold linearStep
    have hd' : decodeCancunAt (guardCut st cd pc spent warm size bytes stack).world.code
        (guardCut st cd pc spent warm size bytes stack).pc = op := hd
    simp only [hd', hl, ↓reduceIte]
    dsimp only [guardCut] at he ⊢
    rw [he]
    simp only [decide_eq_true_eq, hc.1, ↓reduceIte, hc.2, Nat.sub_sub]
  rw [linearRun, hs]
  exact next


private theorem orderWords (b : Nat → UInt8) (i j : Nat) (a v : EvmWord)
    (h : i + 32 ≤ j) :
    writeWordBE (writeWordBE b j v) i a = writeWordBE (writeWordBE b i a) j v := by
  funext k
  unfold writeWordBE
  split
  · rw [ite_eq_right (by omega : ¬ (j ≤ k ∧ k < j + 32))]
  · split <;> rfl

private theorem hashWord (b : Nat → UInt8) (off len : Nat) (ws : List EvmWord)
    (hl : len = ws.length * 32) :
    keccakSlice (sliceBytes (layPortalWords b off ws) off len) = receiptHash ws := by
  rw [hl, slicePortalWords]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem guard_execution (st : Slots) (cd : List UInt8) :
    (linearRun guardSteps (startFrame portalRotateCode cd guardGas st (fun _ => 0))).map
      eraseScratch =
    some (guardState st cd EvmMem.empty 0 (guardWord st (cdStep cd) (cdReceipt cd) cd.length)) := by
  let b0 : Nat → UInt8 := (fun _ : Nat => (0 : UInt8))
  let a := cdWord cd
  let p := cdReceipt cd
  let q := receiptModulus
  let root := st slotReceipts
  change (linearRun 222 (guardCut st cd 0 0 0 0 b0 [])).map eraseScratch = _
  refine guardRow 1 2 0 0 b0 [BitVec.ofNat 256 cd.length] .calldatasize 2 [] ?_
  refine guardRow 4 5 0 0 b0 [448, BitVec.ofNat 256 cd.length] (.push 2 448) 3 [] ?_
  let v3 := evmEq 448 (BitVec.ofNat 256 cd.length)
  refine guardRow 5 8 0 0 b0 [v3] .eq 3 [] ?_
  refine guardRow 6 10 0 0 b0 [0, v3] (.push 0 0) 2 [] ?_
  refine guardRow 7 2110 1 0 b0 [st 0, v3] .sload 2100 [(0,32)] ?_
  refine guardRow 8 2112 1 0 b0 [0, st 0, v3] (.push 0 0) 2 [] ?_
  refine guardRow 9 2115 1 0 b0 [a 0, st 0, v3] .calldataload 3 [] ?_
  let v8 := evmLt (a 0) (st 0)
  refine guardRow 10 2118 1 0 b0 [v8, v3] .lt 3 [] ?_
  refine guardRow 11 2121 1 0 b0 [evmIsZero v8, v3] .iszero 3 [] ?_
  let v10 := (evmIsZero v8) &&& v3
  refine guardRow 12 2124 1 0 b0 [v10] .andOp 3 [] ?_
  refine guardRow 14 2127 1 0 b0 [32, v10] (.push 1 32) 3 [] ?_
  refine guardRow 15 2130 1 0 b0 [a 1, v10] .calldataload 3 [] ?_
  refine guardRow 16 2133 1 0 b0 [evmIsZero (a 1), v10] .iszero 3 [] ?_
  refine guardRow 17 2136 1 0 b0 [evmIsZero (evmIsZero (a 1)), v10] .iszero 3 [] ?_
  let v15 := (evmIsZero (evmIsZero (a 1))) &&& v10
  refine guardRow 18 2139 1 0 b0 [v15] .andOp 3 [] ?_

  refine guardRow 20 2142 1 0 b0 [4, v15] (.push 1 4) 3 [] ?_
  refine guardRow 21 4242 2 0 b0 [st 4, v15] .sload 2100 [(4,32)] ?_
  refine guardRow 22 4244 2 0 b0 [0, st 4, v15] (.push 0 0) 2 [] ?_
  let b19 := writeWordBE b0 0 (st 4)
  refine guardRow 23 4250 2 32 b19 [v15] .mstore 6 [(0,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)
  refine guardRow 25 4253 2 32 b19 [5, v15] (.push 1 5) 3 [] ?_
  refine guardRow 26 6353 3 32 b19 [st 5, v15] .sload 2100 [(5,32)] ?_
  refine guardRow 28 6356 3 32 b19 [32, st 5, v15] (.push 1 32) 3 [] ?_
  let b23 := writeWordBE b19 32 (st 5)
  refine guardRow 29 6362 3 64 b23 [v15] .mstore 6 [(32,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)
  refine guardRow 30 6364 3 64 b23 [0, v15] (.push 0 0) 2 [] ?_
  refine guardRow 31 6464 4 64 b23 [st 0, v15] .sload 100 [(0,32)] ?_
  refine guardRow 33 6467 4 64 b23 [64, st 0, v15] (.push 1 64) 3 [] ?_
  let b27 := writeWordBE b23 64 (st 0)
  refine guardRow 34 6473 4 96 b27 [v15] .mstore 6 [(64,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)
  refine guardRow 36 6476 4 96 b27 [1, v15] (.push 1 1) 3 [] ?_
  refine guardRow 37 8576 5 96 b27 [st 1, v15] .sload 2100 [(1,32)] ?_
  refine guardRow 39 8579 5 96 b27 [96, st 1, v15] (.push 1 96) 3 [] ?_
  let b31 := writeWordBE b27 96 (st 1)
  refine guardRow 40 8585 5 128 b31 [v15] .mstore 6 [(96,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)
  refine guardRow 42 8588 5 128 b31 [2, v15] (.push 1 2) 3 [] ?_
  refine guardRow 43 10688 6 128 b31 [st 2, v15] .sload 2100 [(2,32)] ?_
  refine guardRow 45 10691 6 128 b31 [128, st 2, v15] (.push 1 128) 3 [] ?_
  let b35 := writeWordBE b31 128 (st 2)
  refine guardRow 46 10697 6 160 b35 [v15] .mstore 6 [(128,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)
  refine guardRow 48 10700 6 160 b35 [3, v15] (.push 1 3) 3 [] ?_
  refine guardRow 49 12800 7 160 b35 [st 3, v15] .sload 2100 [(3,32)] ?_
  refine guardRow 51 12803 7 160 b35 [160, st 3, v15] (.push 1 160) 3 [] ?_
  let b39 := writeWordBE b35 160 (st 3)
  refine guardRow 52 12809 7 192 b39 [v15] .mstore 6 [(160,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)

  refine guardRow 53 12811 7 192 b39 [0, v15] (.push 0 0) 2 [] ?_
  refine guardRow 54 12814 7 192 b39 [a 0, v15] .calldataload 3 [] ?_
  refine guardRow 56 12817 7 192 b39 [192, a 0, v15] (.push 1 192) 3 [] ?_
  let b43 := writeWordBE b39 192 (a 0)
  refine guardRow 57 12823 7 224 b43 [v15] .mstore 6 [(192,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)
  refine guardRow 59 12826 7 224 b43 [32, v15] (.push 1 32) 3 [] ?_
  refine guardRow 60 12829 7 224 b43 [a 1, v15] .calldataload 3 [] ?_
  refine guardRow 62 12832 7 224 b43 [224, a 1, v15] (.push 1 224) 3 [] ?_
  let b47 := writeWordBE b43 224 (a 1)
  refine guardRow 63 12838 7 256 b47 [v15] .mstore 6 [(224,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)
  refine guardRow 65 12841 7 256 b47 [64, v15] (.push 1 64) 3 [] ?_
  refine guardRow 66 12844 7 256 b47 [a 2, v15] .calldataload 3 [] ?_
  refine guardRow 69 12847 7 256 b47 [256, a 2, v15] (.push 2 256) 3 [] ?_
  let b51 := writeWordBE b47 256 (a 2)
  refine guardRow 70 12853 7 288 b51 [v15] .mstore 6 [(256,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)
  refine guardRow 72 12856 7 288 b51 [96, v15] (.push 1 96) 3 [] ?_
  refine guardRow 73 12859 7 288 b51 [a 3, v15] .calldataload 3 [] ?_
  refine guardRow 76 12862 7 288 b51 [288, a 3, v15] (.push 2 288) 3 [] ?_
  let b55 := writeWordBE b51 288 (a 3)
  refine guardRow 77 12868 7 320 b55 [v15] .mstore 6 [(288,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)
  refine guardRow 79 12871 7 320 b55 [128, v15] (.push 1 128) 3 [] ?_
  refine guardRow 80 12874 7 320 b55 [a 4, v15] .calldataload 3 [] ?_
  refine guardRow 83 12877 7 320 b55 [320, a 4, v15] (.push 2 320) 3 [] ?_
  let b59 := writeWordBE b55 320 (a 4)
  refine guardRow 84 12883 7 352 b59 [v15] .mstore 6 [(320,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)
  refine guardRow 86 12886 7 352 b59 [160, v15] (.push 1 160) 3 [] ?_
  refine guardRow 87 12889 7 352 b59 [a 5, v15] .calldataload 3 [] ?_
  refine guardRow 90 12892 7 352 b59 [352, a 5, v15] (.push 2 352) 3 [] ?_
  let b63 := writeWordBE b59 352 (a 5)
  refine guardRow 91 12898 7 384 b63 [v15] .mstore 6 [(352,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)
  refine guardRow 93 12901 7 384 b63 [192, v15] (.push 1 192) 3 [] ?_
  refine guardRow 94 12904 7 384 b63 [a 6, v15] .calldataload 3 [] ?_
  refine guardRow 97 12907 7 384 b63 [384, a 6, v15] (.push 2 384) 3 [] ?_
  let b67 := writeWordBE b63 384 (a 6)
  refine guardRow 98 12913 7 416 b67 [v15] .mstore 6 [(384,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)

  refine guardRow 100 12916 7 416 b67 [224, v15] (.push 1 224) 3 [] ?_
  refine guardRow 101 12919 7 416 b67 [a 7, v15] .calldataload 3 [] ?_
  refine guardRow 104 12922 7 416 b67 [416, a 7, v15] (.push 2 416) 3 [] ?_
  refine guardRow 105 12924 7 416 b67 [0, 416, a 7, v15] (.push 0 0) 2 [] ?_
  have h72 : keccakSlice (sliceBytes b67 0 416) =
      portalStmtDigest (portalStatement st (cdStep cd)) := by
    refine (hashWord b0 0 416 [st 4, st 5, st 0, st 1, st 2, st 3,
      a 0, a 1, a 2, a 3, a 4, a 5, a 6] rfl).trans ?_
    simp only [portalStmtDigest, portalStatement, readPortalRoots, encodeRotateStmtBytes, cdStep,
      receiptHash, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rfl
  refine guardRow 106 13032 7 416 b67 [portalStmtDigest (portalStatement st (cdStep cd)), a 7, v15] .keccak256 108 [(0,416)] ?_ (by
      dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.readSlice]
      rw [h72]
      rfl)
  let v73 := evmEq (portalStmtDigest (portalStatement st (cdStep cd))) (a 7)
  refine guardRow 107 13035 7 416 b67 [v73, v15] .eq 3 [] ?_
  let v74 := v73 &&& v15
  refine guardRow 108 13038 7 416 b67 [v74] .andOp 3 [] ?_

  refine guardRow 117 13041 7 416 b67 [q, v74] (.push 8 q) 3 [] ?_
  refine guardRow 120 13044 7 416 b67 [256, q, v74] (.push 2 256) 3 [] ?_
  refine guardRow 121 13047 7 416 b67 [a 8, q, v74] .calldataload 3 [] ?_
  let v78 := evmLt (a 8) q
  refine guardRow 122 13050 7 416 b67 [v78, v74] .lt 3 [] ?_
  let v79 := v78 &&& v74
  refine guardRow 123 13053 7 416 b67 [v79] .andOp 3 [] ?_
  refine guardRow 132 13056 7 416 b67 [q, v79] (.push 8 q) 3 [] ?_
  refine guardRow 135 13059 7 416 b67 [288, q, v79] (.push 2 288) 3 [] ?_
  refine guardRow 136 13062 7 416 b67 [a 9, q, v79] .calldataload 3 [] ?_
  let v83 := evmLt (a 9) q
  refine guardRow 137 13065 7 416 b67 [v83, v79] .lt 3 [] ?_
  let v84 := v83 &&& v79
  refine guardRow 138 13068 7 416 b67 [v84] .andOp 3 [] ?_
  refine guardRow 147 13071 7 416 b67 [q, v84] (.push 8 q) 3 [] ?_
  refine guardRow 150 13074 7 416 b67 [320, q, v84] (.push 2 320) 3 [] ?_
  refine guardRow 151 13077 7 416 b67 [a 10, q, v84] .calldataload 3 [] ?_
  let v88 := evmLt (a 10) q
  refine guardRow 152 13080 7 416 b67 [v88, v84] .lt 3 [] ?_
  let v89 := v88 &&& v84
  refine guardRow 153 13083 7 416 b67 [v89] .andOp 3 [] ?_
  refine guardRow 162 13086 7 416 b67 [q, v89] (.push 8 q) 3 [] ?_
  refine guardRow 165 13089 7 416 b67 [352, q, v89] (.push 2 352) 3 [] ?_
  refine guardRow 166 13092 7 416 b67 [a 11, q, v89] .calldataload 3 [] ?_
  let v93 := evmLt (a 11) q
  refine guardRow 167 13095 7 416 b67 [v93, v89] .lt 3 [] ?_
  let v94 := v93 &&& v89
  refine guardRow 168 13098 7 416 b67 [v94] .andOp 3 [] ?_
  refine guardRow 177 13101 7 416 b67 [q, v94] (.push 8 q) 3 [] ?_
  refine guardRow 180 13104 7 416 b67 [384, q, v94] (.push 2 384) 3 [] ?_
  refine guardRow 181 13107 7 416 b67 [a 12, q, v94] .calldataload 3 [] ?_
  let v98 := evmLt (a 12) q
  refine guardRow 182 13110 7 416 b67 [v98, v94] .lt 3 [] ?_
  let v99 := v98 &&& v94
  refine guardRow 183 13113 7 416 b67 [v99] .andOp 3 [] ?_

  refine guardRow 185 13116 7 416 b67 [224, v99] (.push 1 224) 3 [] ?_
  refine guardRow 186 13119 7 416 b67 [a 7, v99] .calldataload 3 [] ?_
  refine guardRow 187 13121 7 416 b67 [0, a 7, v99] (.push 0 0) 2 [] ?_
  let b103 := writeWordBE b67 0 (a 7)
  refine guardRow 188 13124 7 416 b103 [v99] .mstore 3 [(0,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)
  refine guardRow 191 13127 7 416 b103 [256, v99] (.push 2 256) 3 [] ?_
  refine guardRow 192 13130 7 416 b103 [a 8, v99] .calldataload 3 [] ?_
  refine guardRow 194 13133 7 416 b103 [32, a 8, v99] (.push 1 32) 3 [] ?_
  let b107 := writeWordBE b103 32 (a 8)
  refine guardRow 195 13136 7 416 b107 [v99] .mstore 3 [(32,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)
  refine guardRow 198 13139 7 416 b107 [288, v99] (.push 2 288) 3 [] ?_
  refine guardRow 199 13142 7 416 b107 [a 9, v99] .calldataload 3 [] ?_
  refine guardRow 201 13145 7 416 b107 [64, a 9, v99] (.push 1 64) 3 [] ?_
  let b111 := writeWordBE b107 64 (a 9)
  refine guardRow 202 13148 7 416 b111 [v99] .mstore 3 [(64,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)
  refine guardRow 204 13151 7 416 b111 [96, v99] (.push 1 96) 3 [] ?_
  refine guardRow 205 13153 7 416 b111 [0, 96, v99] (.push 0 0) 2 [] ?_
  have h114 : keccakSlice (sliceBytes b111 0 96) = receiptLeaf p :=
    hashWord b67 0 96 [p.digest, p.x, p.y] rfl
  refine guardRow 206 13201 7 416 b111 [receiptLeaf p, v99] .keccak256 48 [(0,96)] ?_ (by
      dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.readSlice]
      rw [h114]
      rfl)
  refine guardRow 208 13204 7 416 b111 [32, receiptLeaf p, v99] (.push 1 32) 3 [] ?_
  let b116 := writeWordBE b111 32 (receiptLeaf p)
  refine guardRow 209 13207 7 416 b116 [v99] .mstore 3 [(32,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)
  refine guardRow 212 13210 7 416 b116 [416, v99] (.push 2 416) 3 [] ?_
  refine guardRow 213 13213 7 416 b116 [a 13, v99] .calldataload 3 [] ?_
  refine guardRow 214 13216 7 416 b116 [a 13, a 13, v99] (.dup 1) 3 [] ?_
  refine guardRow 215 13218 7 416 b116 [0, a 13, a 13, v99] (.push 0 0) 2 [] ?_
  let b121 := writeWordBE b116 0 (a 13)
  refine guardRow 216 13221 7 416 b121 [a 13, v99] .mstore 3 [(0,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)
  refine guardRow 218 13224 7 416 b121 [64, a 13, v99] (.push 1 64) 3 [] ?_
  let b123 := writeWordBE b121 64 (a 13)
  refine guardRow 219 13227 7 416 b123 [v99] .mstore 3 [(64,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)

  refine guardRow 221 13230 7 416 b123 [6, v99] (.push 1 6) 3 [] ?_
  refine guardRow 222 15330 8 416 b123 [st 6, v99] .sload 2100 [(6,32)] ?_
  refine guardRow 224 15333 8 416 b123 [64, st 6, v99] (.push 1 64) 3 [] ?_
  refine guardRow 226 15336 8 416 b123 [32, 64, st 6, v99] (.push 1 32) 3 [] ?_
  have h128 : keccakSlice (sliceBytes b123 32 64) = receiptHash [receiptLeaf p, p.sibling] := by
    change keccakSlice (sliceBytes
      (writeWordBE (writeWordBE (writeWordBE b111 32 (receiptLeaf p)) 0 p.sibling) 64 p.sibling)
      32 64) = _
    rw [orderWords _ 0 32 _ _ (by decide)]
    exact hashWord (writeWordBE b111 0 p.sibling) 32 64 [receiptLeaf p, p.sibling] rfl
  refine guardRow 227 15378 8 416 b123 [receiptHash [receiptLeaf p, p.sibling], st 6, v99] .keccak256 42 [(32,64)] ?_ (by
      dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.readSlice]
      rw [h128]
      rfl)
  let v129 := evmEq (receiptHash [receiptLeaf p, p.sibling]) (st 6)
  refine guardRow 228 15381 8 416 b123 [v129, v99] .eq 3 [] ?_
  refine guardRow 230 15384 8 416 b123 [6, v129, v99] (.push 1 6) 3 [] ?_
  refine guardRow 231 15484 9 416 b123 [st 6, v129, v99] .sload 100 [(6,32)] ?_
  refine guardRow 233 15487 9 416 b123 [64, st 6, v129, v99] (.push 1 64) 3 [] ?_
  refine guardRow 234 15489 9 416 b123 [0, 64, st 6, v129, v99] (.push 0 0) 2 [] ?_
  have h134 : keccakSlice (sliceBytes b123 0 64) = receiptHash [p.sibling, receiptLeaf p] := by
    change keccakSlice (sliceBytes
      (writeWordBE (writeWordBE (writeWordBE b111 32 (receiptLeaf p)) 0 p.sibling) 64 p.sibling)
      0 64) = _
    rw [← orderWords _ 0 64 _ _ (by decide), ← orderWords _ 32 64 _ _ (by decide),
        orderWords _ 0 32 _ _ (by decide)]
    exact hashWord (writeWordBE b111 64 p.sibling) 0 64 [p.sibling, receiptLeaf p] rfl
  refine guardRow 235 15531 9 416 b123 [receiptHash [p.sibling, receiptLeaf p], st 6, v129, v99] .keccak256 42 [(0,64)] ?_ (by
      dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.readSlice]
      rw [h134]
      rfl)
  let v135 := evmEq (receiptHash [p.sibling, receiptLeaf p]) (st 6)
  refine guardRow 236 15534 9 416 b123 [v135, v129, v99] .eq 3 [] ?_
  let v136 := v135 ||| v129
  refine guardRow 237 15537 9 416 b123 [v136, v99] .orOp 3 [] ?_
  let v137 := v136 &&& v99
  refine guardRow 238 15540 9 416 b123 [v137] .andOp 3 [] ?_

  refine guardRow 240 15543 9 416 b123 [192, v137] (.push 1 192) 3 [] ?_
  refine guardRow 241 15546 9 416 b123 [a 6, v137] .calldataload 3 [] ?_
  refine guardRow 250 15549 9 416 b123 [q, a 6, v137] (.push 8 q) 3 [] ?_
  refine guardRow 253 15552 9 416 b123 [320, q, a 6, v137] (.push 2 320) 3 [] ?_
  refine guardRow 254 15555 9 416 b123 [a 10, q, a 6, v137] .calldataload 3 [] ?_
  refine guardRow 263 15558 9 416 b123 [q, a 10, q, a 6, v137] (.push 8 q) 3 [] ?_
  refine guardRow 266 15561 9 416 b123 [384, q, a 10, q, a 6, v137] (.push 2 384) 3 [] ?_
  refine guardRow 267 15564 9 416 b123 [a 12, q, a 10, q, a 6, v137] .calldataload 3 [] ?_
  refine guardRow 276 15567 9 416 b123 [q, a 12, q, a 10, q, a 6, v137] (.push 8 q) 3 [] ?_
  refine guardRow 279 15570 9 416 b123 [352, q, a 12, q, a 10, q, a 6, v137] (.push 2 352) 3 [] ?_
  refine guardRow 280 15573 9 416 b123 [a 11, q, a 12, q, a 10, q, a 6, v137] .calldataload 3 [] ?_
  refine guardRow 283 15576 9 416 b123 [320, a 11, q, a 12, q, a 10, q, a 6, v137] (.push 2 320) 3 [] ?_
  refine guardRow 284 15579 9 416 b123 [a 10, a 11, q, a 12, q, a 10, q, a 6, v137] .calldataload 3 [] ?_
  let v151 := evmAddmod (a 10) (a 11) q
  refine guardRow 285 15587 9 416 b123 [v151, a 12, q, a 10, q, a 6, v137] .addmod 8 [] ?_
  let v152 := evmAddmod v151 (a 12) q
  refine guardRow 286 15595 9 416 b123 [v152, a 10, q, a 6, v137] .addmod 8 [] ?_
  let v153 := evmAddmod v152 (a 10) q
  refine guardRow 287 15603 9 416 b123 [v153, a 6, v137] .addmod 8 [] ?_
  let v154 := evmEq v153 (a 6)
  refine guardRow 288 15606 9 416 b123 [v154, v137] .eq 3 [] ?_
  let v155 := v154 &&& v137
  refine guardRow 289 15609 9 416 b123 [v155] .andOp 3 [] ?_

  refine guardRow 291 15612 9 416 b123 [224, v155] (.push 1 224) 3 [] ?_
  refine guardRow 292 15615 9 416 b123 [a 7, v155] .calldataload 3 [] ?_
  refine guardRow 293 15617 9 416 b123 [0, a 7, v155] (.push 0 0) 2 [] ?_
  let b159 := writeWordBE b123 0 (a 7)
  refine guardRow 294 15620 9 416 b159 [v155] .mstore 3 [(0,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)
  refine guardRow 297 15623 9 416 b159 [256, v155] (.push 2 256) 3 [] ?_
  refine guardRow 298 15626 9 416 b159 [a 8, v155] .calldataload 3 [] ?_
  refine guardRow 300 15629 9 416 b159 [32, a 8, v155] (.push 1 32) 3 [] ?_
  let b163 := writeWordBE b159 32 (a 8)
  refine guardRow 301 15632 9 416 b163 [v155] .mstore 3 [(32,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)
  refine guardRow 304 15635 9 416 b163 [288, v155] (.push 2 288) 3 [] ?_
  refine guardRow 305 15638 9 416 b163 [a 9, v155] .calldataload 3 [] ?_
  refine guardRow 307 15641 9 416 b163 [64, a 9, v155] (.push 1 64) 3 [] ?_
  let b167 := writeWordBE b163 64 (a 9)
  refine guardRow 308 15644 9 416 b167 [v155] .mstore 3 [(64,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)
  refine guardRow 311 15647 9 416 b167 [320, v155] (.push 2 320) 3 [] ?_
  refine guardRow 312 15650 9 416 b167 [a 10, v155] .calldataload 3 [] ?_
  refine guardRow 314 15653 9 416 b167 [96, a 10, v155] (.push 1 96) 3 [] ?_
  let b171 := writeWordBE b167 96 (a 10)
  refine guardRow 315 15656 9 416 b171 [v155] .mstore 3 [(96,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)
  refine guardRow 318 15659 9 416 b171 [352, v155] (.push 2 352) 3 [] ?_
  refine guardRow 319 15662 9 416 b171 [a 11, v155] .calldataload 3 [] ?_
  refine guardRow 321 15665 9 416 b171 [128, a 11, v155] (.push 1 128) 3 [] ?_
  let b175 := writeWordBE b171 128 (a 11)
  refine guardRow 322 15668 9 416 b175 [v155] .mstore 3 [(128,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)
  refine guardRow 325 15671 9 416 b175 [384, v155] (.push 2 384) 3 [] ?_
  refine guardRow 326 15674 9 416 b175 [a 12, v155] .calldataload 3 [] ?_
  refine guardRow 328 15677 9 416 b175 [160, a 12, v155] (.push 1 160) 3 [] ?_
  let b179 := writeWordBE b175 160 (a 12)
  refine guardRow 329 15680 9 416 b179 [v155] .mstore 3 [(160,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)
  refine guardRow 331 15683 9 416 b179 [6, v155] (.push 1 6) 3 [] ?_
  refine guardRow 332 15783 10 416 b179 [st 6, v155] .sload 100 [(6,32)] ?_
  refine guardRow 334 15786 10 416 b179 [192, st 6, v155] (.push 1 192) 3 [] ?_
  let b183 := writeWordBE b179 192 (st 6)
  refine guardRow 335 15789 10 416 b183 [v155] .mstore 3 [(192,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)

  refine guardRow 337 15792 10 416 b183 [224, v155] (.push 1 224) 3 [] ?_
  refine guardRow 338 15794 10 416 b183 [0, 224, v155] (.push 0 0) 2 [] ?_
  have h186 : keccakSlice (sliceBytes b183 0 224) = receiptChallenge root p :=
    hashWord b123 0 224 [p.digest, p.x, p.y, p.c0, p.c1, p.c2, root] rfl
  refine guardRow 339 15866 10 416 b183 [receiptChallenge root p, v155] .keccak256 72 [(0,224)] ?_ (by
      dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.readSlice]
      rw [h186]
      rfl)
  refine guardRow 340 15868 10 416 b183 [0, receiptChallenge root p, v155] (.push 0 0) 2 [] ?_
  let b188 := writeWordBE b183 0 (receiptChallenge root p)
  refine guardRow 341 15871 10 416 b188 [v155] .mstore 3 [(0,32)] ?_ (by dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.storeWord]; rfl)

  refine guardRow 350 15874 10 416 b188 [q, v155] (.push 8 q) 3 [] ?_
  refine guardRow 359 15877 10 416 b188 [q, q, v155] (.push 8 q) 3 [] ?_
  refine guardRow 362 15880 10 416 b188 [256, q, q, v155] (.push 2 256) 3 [] ?_
  refine guardRow 363 15883 10 416 b188 [a 8, q, q, v155] .calldataload 3 [] ?_
  refine guardRow 372 15886 10 416 b188 [q, a 8, q, q, v155] (.push 8 q) 3 [] ?_
  refine guardRow 375 15889 10 416 b188 [288, q, a 8, q, q, v155] (.push 2 288) 3 [] ?_
  refine guardRow 376 15892 10 416 b188 [a 9, q, a 8, q, q, v155] .calldataload 3 [] ?_
  refine guardRow 377 15894 10 416 b188 [0, a 9, q, a 8, q, q, v155] (.push 0 0) 2 [] ?_
  refine guardRow 378 15897 10 416 b188 [storedWord (receiptChallenge root p), a 9, q, a 8, q, q, v155] .mload 3 [(0,32)] ?_ (by
      dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.loadWord, b188, storedWord]
      simp only [readWordBE_writeWordBE_eq]
      <;> rfl)
  let v198 := evmMulmod (storedWord (receiptChallenge root p)) (a 9) q
  refine guardRow 379 15905 10 416 b188 [v198, a 8, q, q, v155] .mulmod 8 [] ?_
  let v199 := evmAddmod v198 (a 8) q
  refine guardRow 380 15913 10 416 b188 [v199, q, v155] .addmod 8 [] ?_
  refine guardRow 381 15916 10 416 b188 [v199, v199, q, v155] (.dup 1) 3 [] ?_
  let v201 := evmMulmod v199 v199 q
  refine guardRow 382 15924 10 416 b188 [v201, v155] .mulmod 8 [] ?_

  refine guardRow 391 15927 10 416 b188 [q, v201, v155] (.push 8 q) 3 [] ?_
  refine guardRow 394 15930 10 416 b188 [320, q, v201, v155] (.push 2 320) 3 [] ?_
  refine guardRow 395 15933 10 416 b188 [a 10, q, v201, v155] .calldataload 3 [] ?_
  refine guardRow 404 15936 10 416 b188 [q, a 10, q, v201, v155] (.push 8 q) 3 [] ?_
  refine guardRow 405 15938 10 416 b188 [0, q, a 10, q, v201, v155] (.push 0 0) 2 [] ?_
  refine guardRow 406 15941 10 416 b188 [storedWord (receiptChallenge root p), q, a 10, q, v201, v155] .mload 3 [(0,32)] ?_ (by
      dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.loadWord, b188, storedWord]
      simp only [readWordBE_writeWordBE_eq]
      <;> rfl)
  refine guardRow 415 15944 10 416 b188 [q, storedWord (receiptChallenge root p), q, a 10, q, v201, v155] (.push 8 q) 3 [] ?_
  refine guardRow 418 15947 10 416 b188 [352, q, storedWord (receiptChallenge root p), q, a 10, q, v201, v155] (.push 2 352) 3 [] ?_
  refine guardRow 419 15950 10 416 b188 [a 11, q, storedWord (receiptChallenge root p), q, a 10, q, v201, v155] .calldataload 3 [] ?_
  refine guardRow 428 15953 10 416 b188 [q, a 11, q, storedWord (receiptChallenge root p), q, a 10, q, v201, v155] (.push 8 q) 3 [] ?_
  refine guardRow 431 15956 10 416 b188 [384, q, a 11, q, storedWord (receiptChallenge root p), q, a 10, q, v201, v155] (.push 2 384) 3 [] ?_
  refine guardRow 432 15959 10 416 b188 [a 12, q, a 11, q, storedWord (receiptChallenge root p), q, a 10, q, v201, v155] .calldataload 3 [] ?_
  refine guardRow 433 15961 10 416 b188 [0, a 12, q, a 11, q, storedWord (receiptChallenge root p), q, a 10, q, v201, v155] (.push 0 0) 2 [] ?_
  refine guardRow 434 15964 10 416 b188 [storedWord (receiptChallenge root p), a 12, q, a 11, q, storedWord (receiptChallenge root p), q, a 10, q, v201, v155] .mload 3 [(0,32)] ?_ (by
      dsimp only [guardCut, cancunApplyOp, BitVec.reduceToNat, EvmMem.loadWord, b188, storedWord]
      simp only [readWordBE_writeWordBE_eq]
      <;> rfl)
  let v216 := evmMulmod (storedWord (receiptChallenge root p)) (a 12) q
  refine guardRow 435 15972 10 416 b188 [v216, a 11, q, storedWord (receiptChallenge root p), q, a 10, q, v201, v155] .mulmod 8 [] ?_
  let v217 := evmAddmod v216 (a 11) q
  refine guardRow 436 15980 10 416 b188 [v217, storedWord (receiptChallenge root p), q, a 10, q, v201, v155] .addmod 8 [] ?_
  let v218 := evmMulmod v217 (storedWord (receiptChallenge root p)) q
  refine guardRow 437 15988 10 416 b188 [v218, a 10, q, v201, v155] .mulmod 8 [] ?_
  let v219 := evmAddmod v218 (a 10) q
  refine guardRow 438 15996 10 416 b188 [v219, v201, v155] .addmod 8 [] ?_
  let v220 := evmEq v219 v201
  refine guardRow 439 15999 10 416 b188 [v220, v155] .eq 3 [] ?_
  let v221 := v220 &&& v155
  refine guardRow 440 16002 10 416 b188 [v221] .andOp 3 [] ?_
  refine guardRow 443 16005 10 416 b188 [447, v221] (.push 2 447) 3 [] ?_

  rfl


private theorem run_guard (st : Slots) (step : RotateNext) (p : PortalReceipt)
    (gas : Nat) (hg : portalRotateGasBudget ≤ gas) :
    ∃ m, runCancunFuel guardSteps (initPortalState st step p gas) =
      .next (guardState st (encodePortalCalldata step p) m (gas - guardGas)
        (boolToWord (portalAccept st step p))) := by
  let cd := encodePortalCalldata step p
  let s := startFrame portalRotateCode cd guardGas st (fun _ => 0)
  have h := guard_execution st cd
  cases hx : linearRun guardSteps s with
  | none => rw [hx] at h; cases h
  | some u =>
    rw [hx] at h
    have he := Option.some.inj h
    obtain ⟨hstep, hp, hlen⟩ := cd_roundtrip step p
    rw [show cdStep cd = step from hstep, show cdReceipt cd = p from hp,
        show cd.length = 448 from hlen, guard_spec] at he
    have hstart : topUp s (gas - guardGas) = initPortalState st step p gas := by
      have hbudget : guardGas ≤ gas := Nat.le_trans (by decide : guardGas ≤ portalRotateGasBudget) hg
      change startFrame portalRotateCode cd (guardGas + (gas - guardGas)) st (fun _ => 0) = _
      rw [Nat.add_sub_of_le hbudget]
      rfl
    refine ⟨u.world.mem, ?_⟩
    rw [← hstart, linear_run_paid _ _ _ _ hx]
    have hr := congrArg (fun v : CancunState =>
      topUp { v with world := { v.world with mem := u.world.mem } } (gas - guardGas)) he
    simp only [eraseScratch, topUp, guardState, startFrame, Nat.zero_add] at hr
    exact congrArg IsaStepOutcome.next hr

private theorem boundedStore (warm : Bool) (a b c : EvmWord) :
    sstoreGas warm a b c ≤ 22100 := by
  unfold sstoreGas
  cases warm <;> (repeat' split) <;> decide

private def ready (w : CancunWorld) (pc gas : Nat) : CancunState :=
  ⟨{ w with stack := [], code := portalRotateCode, isStatic := false }, gas, pc⟩

private def written (w : CancunWorld) (key value : EvmWord) : CancunWorld :=
  { w with storage := storageSet w.storage key value, warmSlots := warmSlotAdd w.warmSlots key }

/-- Each commit row consists of the three instructions that fetch value and
key, followed by SSTORE. The cost bound also covers cold and dirty slots. -/
private theorem commitRow (w : CancunWorld) (pc target gas fee : Nat) (k x : EvmWord)
    (hg : 23000 ≤ gas) (hf : fee ≤ 9)
    (prefixRun : linearRun 3 (ready w pc fee) = some
      ⟨{ (ready w pc fee).world with stack := [k,x] }, 0, target⟩)
    (dest : decodeCancunAt portalRotateCode target = .sstore) :
    ∃ left, runCancunFuel 4 (ready w pc gas) =
      .next (ready (written w k x) (target+1) left) ∧ gas - 22109 ≤ left := by
  let cost := sstoreGas (w.warmSlots k) (w.origStorage k) (w.storage k) x
  have hc : cost ≤ 22100 := boundedStore _ _ _ _
  have h := linear_run_paid _ _ _ (gas - fee) prefixRun
  have hstart : topUp (ready w pc fee) (gas-fee) = ready w pc gas := by
    simp only [topUp, ready, Nat.add_sub_of_le (by omega : fee ≤ gas)]
  rw [hstart] at h
  refine ⟨gas - fee - cost, ?_, by omega⟩
  rw [runCancunFuel_add 3 1 _ _ h, runCancunFuel]
  have hsent : decide (gas - fee ≤ gasCallStipend) = false := by
    unfold gasCallStipend
    exact decide_eq_false (by omega)
  have hpay : decide (cost ≤ gas - fee) = true := decide_eq_true (by omega)
  simp only [topUp, ready, Nat.zero_add, jauneCancunStep, dest, cancunApplyOp,
    Bool.false_eq_true, ↓reduceIte, hsent, show decide (sstoreGas (w.warmSlots k)
      (w.origStorage k) (w.storage k) x ≤ gas - fee) = true from hpay, runCancunFuel, written, cost]

private theorem jump_commit (st : Slots) (cd : List UInt8) (m : EvmMem) :
    let z := guardState st cd m 11 1
    linearRun 2 z = some (ready z.world 448 0) := by
  have hj : isValidJumpDest portalRotateCode 447 = true := portal_jumpdest_valid.1
  simp only [linearRun, linearStep, guardState, startFrame, portal_jumpdest_valid.2.1,
    linearOp, cancunApplyOp, ready, portalCommitJumpDest, show (BitVec.ofNat 256 447).toNat = 447 by rfl,
    hj, ↓reduceIte, show ((1 : EvmWord) == 0#256) = false by decide,
    Bool.false_eq_true, gasHigh, gasJumpdest] <;> rfl

private theorem commitPrefix0 (w : CancunWorld) :
    linearRun 3 (ready w 448 7) = some
      ⟨{ (ready w 448 7).world with stack := [0, cdWord w.calldata 0] }, 0, 451⟩ := by
  rfl

private theorem commitDest0 : decodeCancunAt portalRotateCode 451 = .sstore := rfl

private theorem commitPrefix1 (w : CancunWorld) :
    linearRun 3 (ready w 452 9) = some
      ⟨{ (ready w 452 9).world with stack := [1, cdWord w.calldata 1] }, 0, 457⟩ := by
  rfl

private theorem commitDest1 : decodeCancunAt portalRotateCode 457 = .sstore := rfl

private theorem commitPrefix2 (w : CancunWorld) :
    linearRun 3 (ready w 458 9) = some
      ⟨{ (ready w 458 9).world with stack := [2, cdWord w.calldata 2] }, 0, 463⟩ := by
  rfl

private theorem commitDest2 : decodeCancunAt portalRotateCode 463 = .sstore := rfl

private theorem commitPrefix3 (w : CancunWorld) :
    linearRun 3 (ready w 464 9) = some
      ⟨{ (ready w 464 9).world with stack := [3, cdWord w.calldata 3] }, 0, 469⟩ := by
  rfl

private theorem commitDest3 : decodeCancunAt portalRotateCode 469 = .sstore := rfl

private theorem stop_row (s : CancunState) (h : decodeCancunAt s.world.code s.pc = .stop) :
    runCancunFuel 1 s =
      .halted { s with world := { s.world with returnData := [], reverted := false } } 0 := by
  simp only [runCancunFuel, jauneCancunStep, h, cancunApplyOp, Nat.zero_le, decide_true,
    ↓reduceIte, Nat.sub_zero]

private theorem run_commit (w : CancunWorld) (gas : Nat) (hg : 100000 ≤ gas) :
    ∃ u, runCancunFuel 17 (ready w 448 gas) = .halted u 0 ∧ u.world.reverted = false ∧
      u.world.storage = commitRoots w.storage (cdStep w.calldata).next := by
  let a := cdWord w.calldata
  let w1 := written w 0 (a 0)
  let w2 := written w1 1 (a 1)
  let w3 := written w2 2 (a 2)
  obtain ⟨g1,h1,b1⟩ := commitRow w 448 451 gas 7 0 (a 0) (by omega) (by decide) (commitPrefix0 w) commitDest0
  obtain ⟨g2,h2,b2⟩ := commitRow w1 452 457 g1 9 1 (a 1) (by omega) (by decide) (commitPrefix1 w1) commitDest1
  obtain ⟨g3,h3,b3⟩ := commitRow w2 458 463 g2 9 2 (a 2) (by omega) (by decide) (commitPrefix2 w2) commitDest2
  obtain ⟨g4,h4,_⟩ := commitRow w3 464 469 g3 9 3 (a 3) (by omega) (by decide) (commitPrefix3 w3) commitDest3
  let z := ready (written w3 3 (a 3)) 470 g4
  have hd : decodeCancunAt portalRotateCode 470 = .stop := rfl
  have stop := stop_row z hd
  have r4 := (runCancunFuel_add 4 1 _ _ h4).trans stop
  have r3 := (runCancunFuel_add 4 5 _ _ h3).trans r4
  have r2 := (runCancunFuel_add 4 9 _ _ h2).trans r3
  have r1 := (runCancunFuel_add 4 13 _ _ h1).trans r2
  exact ⟨_, r1, rfl, rfl⟩

/-- Exact acceptance and rejection on the concrete runtime, including equality
of the entire storage function. Only the four root slots can be changed. -/
theorem portalRotate_evm_iff (st : Slots) (step : RotateNext) (p : PortalReceipt)
    (gas : Nat) (hg : portalRotateGasBudget ≤ gas) :
    let accept := portalAccept st step p
    ∃ u, runCancunFuel portalRotateFuel (initPortalState st step p gas) =
        .halted u (if accept then 0 else 1) ∧
      u.world.reverted = !accept ∧
      u.world.storage = (if accept then commitRoots st step.next else st) := by
  obtain ⟨m,hm⟩ := run_guard st step p gas hg
  dsimp only
  rw [show portalRotateFuel = guardSteps + 19 by decide, runCancunFuel_add _ _ _ _ hm]
  let cd := encodePortalCalldata step p
  let g := gas - guardGas
  have h : 100011 ≤ g := by
    change 120000 ≤ gas at hg
    unfold g guardGas
    omega
  cases hv : portalAccept st step p with
  | false =>
    let z := guardState st cd m 14 0
    have hu : linearRun 3 z = some
        ⟨{ z.world with stack := [0,0] }, 0, branchPc + 3⟩ := rfl
    have hp := linear_run_paid _ _ _ (g - 14) hu
    have hz : topUp z (g - 14) = guardState st cd m g (boolToWord false) := by
      simp only [z, guardState, startFrame, topUp, Nat.add_sub_of_le (by omega : 14 ≤ g)]
      rfl
    rw [hz] at hp
    rw [runCancunFuel_add 3 16 _ _ hp]
    have hz0 : memoryExpansionCost m.activeSize 0 0 = 0 := by
      simp [memoryExpansionCost, memorySizeAfterAccess]
    let final : CancunState :=
      { world := { z.world.rollback with stack := [], returnData := [] }
        gasRem := g - 14
        pc := branchPc + 3 }
    refine ⟨final, ?_, rfl, rfl⟩
    simp only [runCancunFuel, topUp, jauneCancunStep, z, guardState, startFrame,
      portal_jumpdest_valid.2.2, cancunApplyOp, EvmMem.readSlice, show (0 : EvmWord).toNat = 0 by rfl, hz0, Nat.zero_le,
      decide_true, ↓reduceIte, final, Nat.zero_add, Nat.sub_zero, sliceBytes] <;> rfl
  | true =>
    let z := guardState st cd m 11 1
    have jump : linearRun 2 z = some (ready z.world 448 0) := jump_commit st cd m
    have hp := linear_run_paid _ _ _ (g - 11) jump
    have hz : topUp z (g - 11) = guardState st cd m g (boolToWord true) := by
      simp only [z, guardState, startFrame, topUp, Nat.add_sub_of_le (by omega : 11 ≤ g)]
      rfl
    rw [hz] at hp
    rw [runCancunFuel_add 2 17 _ _ hp]
    have hpc : topUp (ready z.world 448 0) (g - 11) = ready z.world 448 (g - 11) := by
      simp only [topUp, ready, Nat.zero_add]
    rw [hpc]
    obtain ⟨u,hu,hr,hs⟩ := run_commit z.world (g-11) (by omega)
    have he : cdStep z.world.calldata = step := (cd_roundtrip step p).1
    rw [he] at hs
    exact ⟨u, hu, hr, hs⟩

end Aurora.Mounts.JauneEvmMount
