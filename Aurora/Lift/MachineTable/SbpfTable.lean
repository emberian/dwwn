module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lift.MachineTable.WpAndFrame
public import Aurora.Exec.KeccakBytes
public import Aurora.Exec.Blake3

public section

namespace Aurora.Lift

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Umem

/-! ## 8. ISA Table 2: `SvmSbpfV3` (`svmSbpfTable`) — 64-Frame Stack, 4-Region Mem, Murmur3 Syscalls -/

/-- The entry frame counts toward the 64-frame limit, leaving at most 63 saved frames. -/
@[expose] def svmMaxCallDepth : Nat := 64

/-- Call frame saved on `.callFrame` and popped on `.exit`. -/
structure SvmFrame where
  retPc    : Nat
  savedR6  : UInt64
  savedR7  : UInt64
  savedR8  : UInt64
  savedR9  : UInt64
  framePtr : UInt64
  deriving DecidableEq, Repr

/-- Recognized Solana runtime syscalls resolved from 32-bit Murmur3 hashes via `pchashInverse`. -/
inductive SvmSyscall where
  | solKeccak256
  | solBlake3
  | solPoseidon
  deriving DecidableEq, Repr

/-- Inverse Murmur3-32 hash table (`pchashInverse`) resolving sBPF syscall imm32 identifiers. -/
@[expose] def pchashInverse (hash32 : UInt32) : Option SvmSyscall :=
  if hash32 == 0xd7793abb then some .solKeccak256
  else if hash32 == 0x174c5122 then some .solBlake3
  else if hash32 == 0xc4947c21 then some .solPoseidon
  else none

/-- Base compute-unit charge, before the per-slice hash charges. -/
@[expose] def svmSyscallCuCost : SvmSyscall → Nat
  | .solKeccak256 => 85
  | .solBlake3    => 85
  | .solPoseidon  => 61

/-- Region selector encoded in the upper 32 bits of an sBPF virtual address:
`0x1` = ROM (read-only), `0x2` = Stack, `0x3` = Heap, `0x4` = Input. -/
@[expose] def svmAddrRegion (addr : Nat) : Nat := addr / 4294967296
@[expose] def svmAddrOffset (addr : Nat) : Nat := addr % 4294967296

@[expose] def svmRegionReadable (regId : Nat) : Bool :=
  regId == 1 || regId == 2 || regId == 3 || regId == 4

@[expose] def svmRegionWritable (regId : Nat) : Bool :=
  regId == 2 || regId == 3 || regId == 4

/-- Regions store little-endian words at aligned byte offsets. The same
byte view serves scalar memory operations, slice descriptors and digests. -/
abbrev SvmRegions := Nat → Nat → UInt64

@[expose] def svmReadable (a n : Nat) : Bool :=
  svmRegionReadable (svmAddrRegion a) && decide (svmAddrOffset a + n ≤ 2^32)

@[expose] def svmWritable (a n : Nat) : Bool :=
  svmRegionWritable (svmAddrRegion a) && decide (svmAddrOffset a + n ≤ 2^32)

@[expose] def svmReadByte (mem : SvmRegions) (a : Nat) : UInt8 :=
  let off := svmAddrOffset a
  let w := mem (svmAddrRegion a) (off - off % 8)
  (w >>> UInt64.ofNat (8 * (off % 8))).toUInt8

@[expose] def svmReadDw (mem : SvmRegions) (a : Nat) : UInt64 :=
  if a % 8 = 0 then mem (svmAddrRegion a) (svmAddrOffset a)
  else (List.range 8).foldl (fun w i =>
    w ||| ((svmReadByte mem (a+i)).toUInt64 <<< UInt64.ofNat (8*i))) 0

@[expose] def svmWriteBytes (mem : SvmRegions) (a : Nat) (bytes : List UInt8) : SvmRegions :=
  bytes.zipIdx.foldl (fun m (b, i) =>
    let off := svmAddrOffset (a+i)
    let base := off - off % 8
    let sh := UInt64.ofNat (8 * (off % 8))
    fun r o =>
      let old := m r o
      if r = svmAddrRegion (a+i) ∧ o = base then
        (old &&& ~~~((0xff : UInt64) <<< sh)) ||| (b.toUInt64 <<< sh)
      else old) mem

@[expose] def svmWriteDw (mem : SvmRegions) (a : Nat) (w : UInt64) : SvmRegions :=
  svmWriteBytes mem a ((List.range 8).map fun i => (w >>> UInt64.ofNat (8*i)).toUInt8)

/-- Solana hash ABI. Read the entire vector before writing the result, so
overlapping the destination with an input cannot change the hash. The
Poseidon parameter ABI is outside this fragment and fails closed. -/
@[expose] def svmHashCall (sc : SvmSyscall) (mem : SvmRegions) (ptr count dest : Nat) :
    Option (SvmRegions × Nat) := do
  guard (count ≤ 20000 && svmWritable dest 32)
  guard (count == 0 || (ptr % 8 == 0 && svmReadable ptr (count * 16)))
  let slices ← (List.range count).mapM fun i => do
    let a := (svmReadDw mem (ptr + 16*i)).toNat
    let n := (svmReadDw mem (ptr + 16*i + 8)).toNat
    guard (n == 0 || svmReadable a n)
    return (a, n)
  let hash : List UInt8 → List UInt8 ← match sc with
    | .solBlake3 => some Aurora.Exec.Blake3.hash
    | .solKeccak256 => some fun msg =>
      let h := Aurora.Exec.KeccakDuplexMerkle.keccak256Bytes ⟨msg.toArray⟩
      (Aurora.Exec.KeccakDuplexMerkle.hash256ToBytes h).data.toList
    | .solPoseidon => none
  -- Agave charges max(10, floor(len / 2)) for each slice in addition to
  -- the base fee. Delay gathering and hashing until the meter permits use.
  let cost := svmSyscallCuCost sc + (slices.map fun p => max 10 (p.2 / 2)).sum
  let output : Thunk SvmRegions := Thunk.mk fun _ =>
    let msg := slices.flatMap fun (a, n) => (List.range n).map fun j => svmReadByte mem (a+j)
    svmWriteBytes mem dest (hash msg)
  return ((fun r o => output.get r o), cost)

/-- Decoded SVM sBPF v3 instruction set (`8` instructions). -/
inductive SbpfOp where
  | add64          (dst src : Fin 11)
  | xor64          (dst src : Fin 11)
  | ldxdw          (dst src : Fin 11) (off : Nat)
  | stxdw          (dst src : Fin 11) (off : Nat)
  | jeq            (lhs rhs : Fin 11) (target : Nat)
  | callFrame      (target : Nat)
  | syscallMurmur3 (hash32 : UInt32)
  | exit
  deriving DecidableEq, Repr

/-- Structured SVM memory + 64-frame call stack carried in `svmSbpfSig.Mem`. -/
structure SvmMem where
  regions    : Nat → Nat → UInt64
  callFrames : List SvmFrame
  /-- Extra operands of the current atomic commit. Never live between steps. -/
  pending    : List UInt64 := []

/-- Reference concrete SVM sBPF v3 state. -/
structure SvmState where
  regs       : Fin 11 → UInt64
  pc         : Nat
  callFrames : List SvmFrame
  mem        : Nat → Nat → UInt64
  cuMeter    : Nat
  code       : Nat → Option SbpfOp

inductive SbpfOp1 where
  /-- The descriptor walk is data dependent, so a hash call cannot
  certify a DOIT-clean schedule from its output span alone. -/
  | hashDescriptor
  | add1
  | addImm (imm : Nat)
  deriving DecidableEq, Repr

inductive SbpfOp2 where
  | add
  | bitXor
  deriving DecidableEq, Repr

inductive SbpfPred where
  | eqWord
  deriving DecidableEq, Repr

inductive SavedField where
  | retPc | r6 | r7 | r8 | r9 | r10
  deriving DecidableEq, Repr

inductive SbpfLoadOp where
  | regionDw
  | hasFrame
  | canPushFrame
  | topFrame (field : SavedField)
  deriving DecidableEq, Repr

inductive SbpfStoreOp where
  | regionDw
  | stageOperand
  | pushFrame
  | popFrame
  | invokeSyscall (hash32 : UInt32)
  deriving DecidableEq, Repr

/-- Concrete `MachineSig` for SVM sBPF v3. -/
abbrev svmSbpfSig : MachineSig where
  Reg        := Fin 11
  Word       := UInt64
  Addr       := Nat
  Mem        := SvmMem
  Op1        := SbpfOp1
  Op2        := SbpfOp2
  PredOp     := SbpfPred
  LoadOp     := SbpfLoadOp
  StoreOp    := SbpfStoreOp
  regEq      := fun a b => decide (a = b)
  regEq_iff  := fun _ _ => decide_eq_true_iff
  addrEq     := fun a b => decide (a = b)
  addrEq_iff := fun _ _ => decide_eq_true_iff
  zeroWord   := 0
  addrOfWord := UInt64.toNat
  wordOfAddr := UInt64.ofNat
  evalOp1    := fun op w =>
    match op with
    | .hashDescriptor => w
    | .add1       => w + 1
    | .addImm imm => w + UInt64.ofNat imm
  evalOp2    := fun op a b =>
    match op with
    | .add    => a + b
    | .bitXor => u64Xor a b
  doitOp1    := fun op => match op with | .hashDescriptor => false | _ => true
  doitOp2    := fun _ => true
  evalPred   := fun _ a b => decide (a.toNat = b.toNat)
  doitPred   := fun _ => true
  evalLoad   := fun lop m addr =>
    match lop with
    | .regionDw =>
      if svmReadable addr 8 then some (svmReadDw m.regions addr, [(addr, 8)], 1) else none
    | .canPushFrame => some (if decide (m.callFrames.length + 1 < svmMaxCallDepth) then 1 else 0, [], 0)
    | .hasFrame => some (if m.callFrames.isEmpty then 0 else 1, [], 0)
    | .topFrame field =>
      match m.callFrames with
      | [] => none
      | f :: _ =>
        let v := match field with
          | .retPc => UInt64.ofNat f.retPc
          | .r6 => f.savedR6
          | .r7 => f.savedR7
          | .r8 => f.savedR8
          | .r9 => f.savedR9
          | .r10 => f.framePtr
        some (v, [], 0)
  evalStore  := fun sop m addr val =>
    match sop with
    | .regionDw =>
      if svmWritable addr 8 then
        some ({ m with regions := svmWriteDw m.regions addr val }, [(addr, 8)], 1)
      else none
    | .stageOperand => some ({ m with pending := val :: m.pending }, [], 0)
    | .pushFrame =>
      match m.pending with
      | [r9, r8, r7, r6] =>
        if decide (m.callFrames.length + 1 < svmMaxCallDepth) then
          let fr : SvmFrame := ⟨addr, r6, r7, r8, r9, val⟩
          some ({ m with callFrames := fr :: m.callFrames, pending := [] }, [], 0)
        else none
      | _ => none
    | .popFrame =>
      match m.callFrames with
      | [] => none
      | _ :: rest => some ({ m with callFrames := rest }, [], 0)
    | .invokeSyscall hash32 =>
      match pchashInverse hash32, m.pending with
      | some sc, [count] =>
        match svmHashCall sc m.regions addr count.toNat val.toNat with
        | some (mem, cost) =>
          some ({ m with regions := mem, pending := [] }, [(val.toNat, 32)], cost)
        | none => none
      | _, _ => none

/-- Reflected `StepRegion` for every `SbpfOp`. -/
@[expose] def svmSbpfSem : SbpfOp → StepRegion svmSbpfSig Unit
  | .add64 dst src =>
    .commit [(dst, .bin .add (.reg dst) (.reg src))] [] 1 (.jump (.un .add1 .pc))
  | .xor64 dst src =>
    .commit [(dst, .bin .bitXor (.reg dst) (.reg src))] [] 1 (.jump (.un .add1 .pc))
  | .ldxdw dst src off =>
    .letLoad .pos .regionDw (.un (.addImm off) (.reg src))
      (.commit [(dst, .bvar 0)] [] 1 (.jump (.un .add1 .pc)))
  | .stxdw dst src off =>
    .commit [] [(.regionDw, .un (.addImm off) (.reg dst), .reg src)] 1 (.jump (.un .add1 .pc))
  | .jeq lhs rhs target =>
    .gammaMux (.cmp .eqWord (.reg lhs) (.reg rhs))
      (.commit [] [] 1 (.jump (.const (UInt64.ofNat target))))
      (.commit [] [] 1 (.jump (.un .add1 .pc)))
  | .callFrame target =>
    -- A failed store can only report a memory fault. Check the stack before
    -- staging the callee-saved registers, and preserve the precise fault tag.
    .letLoad .neg .canPushFrame .pc <|
    .gammaMux (.cmp .eqWord (.bvar 0) (.const 1))
      (.commit [(10, .un (.addImm 4096) (.reg 10))]
        [(.stageOperand, .pc, .reg 6), (.stageOperand, .pc, .reg 7),
         (.stageOperand, .pc, .reg 8), (.stageOperand, .pc, .reg 9),
         (.pushFrame, .un .add1 .pc, .reg 10)] 1 (.jump (.const (UInt64.ofNat target))))
      -- Both paths charge exactly the pre-instruction CU. At zero CU
      -- the evaluator raises the meter fault before the depth fault.
      (.commit [] [] 1 (.fault faultCallDepth))
  | .syscallMurmur3 hash32 =>
    .commit [(0, .const 0)]
      [(.stageOperand, .pc, .reg 2), (.invokeSyscall hash32, .un .hashDescriptor (.reg 1), .reg 3)]
      1 (.jump (.un .add1 .pc))
  | .exit =>
    .letLoad .neg .hasFrame .pc <|
    .gammaMux (.cmp .eqWord (.bvar 0) (.const 0))
      (.commit [] [] 1 (.haltWord (.reg 0) UInt64.toNat)) <|
    .letLoad .neg (.topFrame .retPc) .pc <|
    .letLoad .neg (.topFrame .r6) .pc <|
    .letLoad .neg (.topFrame .r7) .pc <|
    .letLoad .neg (.topFrame .r8) .pc <|
    .letLoad .neg (.topFrame .r9) .pc <|
    .letLoad .neg (.topFrame .r10) .pc <|
    .commit [(6, .bvar 4), (7, .bvar 3), (8, .bvar 2), (9, .bvar 1), (10, .bvar 0)]
      [(.popFrame, .pc, .const 0)] 1 (.jump (.bvar 5))

/-- Authoritative reference `step` for `SvmState`. -/
@[expose] def svmSbpfRefStep (s : SvmState) : IsaStepOutcome SvmState Unit :=
  match s.code s.pc with
  | none => .fault 99
  | some (.add64 dst src) =>
    if decide (1 ≤ s.cuMeter) then
      .next { s with
        pc := (UInt64.ofNat s.pc + 1).toNat
        regs := updateRegs svmSbpfSig s.regs [(dst, s.regs dst + s.regs src)]
        cuMeter := s.cuMeter - 1 }
    else .fault faultOutOfMeter
  | some (.xor64 dst src) =>
    if decide (1 ≤ s.cuMeter) then
      .next { s with
        pc := (UInt64.ofNat s.pc + 1).toNat
        regs := updateRegs svmSbpfSig s.regs [(dst, u64Xor (s.regs dst) (s.regs src))]
        cuMeter := s.cuMeter - 1 }
    else .fault faultOutOfMeter
  | some (.ldxdw dst src off) =>
    let addr := (s.regs src + UInt64.ofNat off).toNat
    if svmReadable addr 8 then
      if decide (2 ≤ s.cuMeter) then
        .next { s with
          pc := (UInt64.ofNat s.pc + 1).toNat
          regs := updateRegs svmSbpfSig s.regs [(dst, svmReadDw s.mem addr)]
          cuMeter := s.cuMeter - 2 }
      else .fault faultOutOfMeter
    else .fault faultMemAccess
  | some (.stxdw dst src off) =>
    let addr := (s.regs dst + UInt64.ofNat off).toNat
    if svmWritable addr 8 then
      if decide (2 ≤ s.cuMeter) then
        let mem' := svmWriteDw s.mem addr (s.regs src)
        .next { s with
          pc := (UInt64.ofNat s.pc + 1).toNat
          mem := mem'
          cuMeter := s.cuMeter - 2 }
      else .fault faultOutOfMeter
    else .fault faultMemAccess
  | some (.jeq lhs rhs target) =>
    if decide (1 ≤ s.cuMeter) then
      let nextPc :=
        if decide ((s.regs lhs).toNat = (s.regs rhs).toNat) then (UInt64.ofNat target).toNat
        else (UInt64.ofNat s.pc + 1).toNat
      .next { s with pc := nextPc, cuMeter := s.cuMeter - 1 }
    else .fault faultOutOfMeter
  | some (.callFrame target) =>
    if decide (1 ≤ s.cuMeter) then
      if decide (s.callFrames.length + 1 < svmMaxCallDepth) then
        let fr : SvmFrame :=
          { retPc := (UInt64.ofNat s.pc + 1).toNat
            savedR6 := s.regs 6, savedR7 := s.regs 7, savedR8 := s.regs 8, savedR9 := s.regs 9
            framePtr := s.regs 10 }
        .next { s with
          pc := (UInt64.ofNat target).toNat
          regs := updateRegs svmSbpfSig s.regs [(10, s.regs 10 + 4096)]
          callFrames := fr :: s.callFrames
          cuMeter := s.cuMeter - 1 }
      else .fault faultCallDepth
    else .fault faultOutOfMeter
  | some (.syscallMurmur3 hash32) =>
    match pchashInverse hash32 with
    | none => .fault faultMemAccess
    | some sc =>
      match svmHashCall sc s.mem (s.regs 1).toNat (s.regs 2).toNat (s.regs 3).toNat with
      | none => .fault faultMemAccess
      | some (mem, charge) =>
        let cost := 1 + charge
        if decide (cost ≤ s.cuMeter) then
          .next { s with
            pc := (UInt64.ofNat s.pc + 1).toNat
            regs := updateRegs svmSbpfSig s.regs [(0, 0)]
            mem := mem
            cuMeter := s.cuMeter - cost }
        else .fault faultOutOfMeter
  | some .exit =>
    match s.callFrames with
    | [] =>
      if decide (1 ≤ s.cuMeter) then
        .halted { s with cuMeter := s.cuMeter - 1 } (s.regs 0).toNat
      else .fault faultOutOfMeter
    | f :: rest =>
      if decide (1 ≤ s.cuMeter) then
        .next { s with
          pc := (UInt64.ofNat f.retPc).toNat
          regs := updateRegs svmSbpfSig s.regs
            [(6, f.savedR6), (7, f.savedR7), (8, f.savedR8), (9, f.savedR9), (10, f.framePtr)]
          callFrames := rest
          cuMeter := s.cuMeter - 1 }
      else .fault faultOutOfMeter

abbrev svmSbpfMachine : Machine where
  State  := SvmState
  Op     := SbpfOp
  EnvReq := Unit
  fetch  := fun s => s.code s.pc
  step   := svmSbpfRefStep

/-- Certified Stage-1 `Table` for `SvmSbpfV3` (`sound` proved across all 8 opcodes). -/
@[expose] def svmSbpfTable : Table svmSbpfMachine svmSbpfSig where
  enc := fun s =>
    { pc := s.pc, regs := s.regs, mem := { regions := s.mem, callFrames := s.callFrames }, meter := s.cuMeter }
  sem := svmSbpfSem
  sound := by
    intro s op hFetch
    change s.code s.pc = some op at hFetch
    change (svmSbpfRefStep s).mapState _ = (evalStepRegion (svmSbpfSem op) _).1
    unfold svmSbpfRefStep
    rw [hFetch]
    cases op with
    | add64 dst src =>
      unfold svmSbpfSem evalStepRegion evalStepRegionAux
      cases hM : decide (1 ≤ s.cuMeter) <;>
        simp only [hM, Bool.false_eq_true, ↓reduceIte, IsaStepOutcome.mapState,
          evalCommitStores, Nat.zero_add, evalTerm, svmSbpfSig, List.map]
    | xor64 dst src =>
      unfold svmSbpfSem evalStepRegion evalStepRegionAux
      cases hM : decide (1 ≤ s.cuMeter) <;>
        simp only [hM, Bool.false_eq_true, ↓reduceIte, IsaStepOutcome.mapState,
          evalCommitStores, Nat.zero_add, evalTerm, svmSbpfSig, List.map]
    | ldxdw dst src off =>
      unfold svmSbpfSem evalStepRegion evalStepRegionAux
      dsimp only [evalTerm, svmSbpfSig]
      cases hR : svmReadable (s.regs src + UInt64.ofNat off).toNat 8 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, IsaStepOutcome.mapState]
      | true =>
        simp only [↓reduceIte, evalStepRegionAux, evalCommitStores, Nat.zero_add,
          evalTerm, listGetD, List.map]
        cases hM : decide (2 ≤ s.cuMeter) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, IsaStepOutcome.mapState]
    | stxdw dst src off =>
      unfold svmSbpfSem evalStepRegion evalStepRegionAux
      dsimp only [evalCommitStores, evalTerm, svmSbpfSig]
      cases hW : svmWritable (s.regs dst + UInt64.ofNat off).toNat 8 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, IsaStepOutcome.mapState]
      | true =>
        simp only [↓reduceIte, Nat.zero_add, List.map, updateRegs]
        cases hM : decide (2 ≤ s.cuMeter) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, IsaStepOutcome.mapState]
    | jeq lhs rhs target =>
      unfold svmSbpfSem evalStepRegion evalStepRegionAux
      change _ =
        (if decide ((s.regs lhs).toNat = (s.regs rhs).toNat) = true then
          evalStepRegionAux _ [] [] 0 0 _ _
        else
          evalStepRegionAux _ [] [] 0 0 _ _).1
      cases hEq : decide ((s.regs lhs).toNat = (s.regs rhs).toNat) <;>
        cases hM : decide (1 ≤ s.cuMeter) <;>
        simp only [hEq, hM, Bool.false_eq_true, ↓reduceIte, IsaStepOutcome.mapState,
          evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, evalTerm, svmSbpfSig,
          List.map, updateRegs]
    | callFrame target =>
      dsimp only [svmSbpfSem, evalStepRegion, evalStepRegionAux, evalCommitStores, evalTerm,
        evalPred, listGetD, svmSbpfSig, Nat.zero_add, Nat.add_zero, List.map]
      cases decide (s.callFrames.length + 1 < svmMaxCallDepth) with
      | false => cases decide (1 ≤ s.cuMeter) <;> rfl
      | true =>
        simp only [↓reduceIte, Nat.zero_add]
        cases decide (1 ≤ s.cuMeter) <;> rfl
    | syscallMurmur3 hash32 =>
      dsimp only [svmSbpfSem, evalStepRegion, evalStepRegionAux, evalCommitStores, evalTerm,
        svmSbpfSig, Nat.zero_add, Nat.add_zero, List.map]
      cases hSc : pchashInverse hash32 with
      | none => rfl
      | some sc =>
        dsimp only
        cases hv : svmHashCall sc s.mem (s.regs 1).toNat (s.regs 2).toNat (s.regs 3).toNat with
        | none => rfl
        | some pair =>
          rcases pair with ⟨mem, charge⟩
          simp only [Nat.zero_add]
          cases hM : decide (1 + charge ≤ s.cuMeter) <;> rfl
    | exit =>
      cases hF : s.callFrames <;> cases hM : decide (1 ≤ s.cuMeter) <;>
        simp only [svmSbpfSem, evalStepRegion, evalStepRegionAux, evalPred, evalTerm, listGetD,
          svmSbpfSig, evalCommitStores, List.isEmpty, Nat.zero_add, Nat.add_zero,
          hM, List.map, IsaStepOutcome.mapState, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- A funded instruction attempting the 64th nested call faults. -/
theorem svmSbpf_call_depth_overflow_traps (s : SvmState) (target : Nat)
    (hFetch : s.code s.pc = some (.callFrame target))
    (hFull : svmMaxCallDepth ≤ s.callFrames.length + 1)
    (hFunded : 1 ≤ s.cuMeter) :
    svmSbpfMachine.step s = .fault faultCallDepth := by
  change svmSbpfRefStep s = _
  unfold svmSbpfRefStep
  rw [hFetch, decide_eq_true hFunded, decide_eq_false (Nat.not_lt_of_ge hFull)]
  rfl

/-- Exact boundary on reflected calls, for arbitrary stacks, targets and meters. -/
theorem svmSbpf_call_depth_fault_iff (s : SvmState) (target : Nat)
    (hFetch : s.code s.pc = some (.callFrame target)) :
    (evalStepRegion (svmSbpfTable.sem (.callFrame target)) (svmSbpfTable.enc s)).1 =
        .fault faultCallDepth ↔ 1 ≤ s.cuMeter ∧ svmMaxCallDepth ≤ s.callFrames.length + 1 := by
  rw [← svmSbpfTable.sound s (.callFrame target) hFetch]
  constructor
  · intro h
    change (svmSbpfRefStep s).mapState _ = _ at h
    unfold svmSbpfRefStep at h
    rw [hFetch] at h
    cases hm : decide (1 ≤ s.cuMeter) with
    | false => rw [hm] at h; cases h
    | true =>
      refine ⟨of_decide_eq_true hm, Nat.le_of_not_gt ?_⟩
      intro hCan
      rw [hm, decide_eq_true hCan] at h
      cases h
  · rintro ⟨hm, hFull⟩
    rw [svmSbpf_call_depth_overflow_traps s target hFetch hFull hm]
    rfl

/-- Pre-instruction metering takes priority even when the call would overflow. -/
theorem svmSbpf_call_zero_meter (s : SvmState) (target : Nat)
    (hFetch : s.code s.pc = some (.callFrame target)) (hZero : s.cuMeter = 0) :
    (evalStepRegion (svmSbpfTable.sem (.callFrame target)) (svmSbpfTable.enc s)).1 =
      .fault faultOutOfMeter := by
  rw [← svmSbpfTable.sound s (.callFrame target) hFetch]
  change (svmSbpfRefStep s).mapState _ = _
  unfold svmSbpfRefStep
  rw [hFetch, hZero]
  rfl

/-- Pushing a frame is part of the call, so one CU suffices. -/
theorem svmSbpf_call_funded (s : SvmState) (target : Nat)
    (hFetch : s.code s.pc = some (.callFrame target))
    (hRoom : s.callFrames.length + 1 < svmMaxCallDepth) (hFunded : 1 ≤ s.cuMeter) :
    ∃ t, (evalStepRegion (svmSbpfTable.sem (.callFrame target)) (svmSbpfTable.enc s)).1 = .next t ∧
      t.meter = s.cuMeter - 1 ∧ t.mem.callFrames.length = s.callFrames.length + 1 ∧
      t.pc = (UInt64.ofNat target).toNat ∧ t.regs 10 = s.regs 10 + 4096 := by
  rw [← svmSbpfTable.sound s (.callFrame target) hFetch]
  change ∃ t, (svmSbpfRefStep s).mapState _ = .next t ∧ _
  unfold svmSbpfRefStep
  rw [hFetch, decide_eq_true hFunded, decide_eq_true hRoom]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- One CU takes the last legal call. The next call has no budget. Giving
it one more CU instead exposes the depth fault. -/
theorem svmSbpf_last_legal_call :
    let s : SvmState :=
      { regs := fun _ => 0, pc := 0, mem := fun _ _ => 0, cuMeter := 1,
        code := fun _ => some (.callFrame 9),
        callFrames := List.replicate 62 ⟨0,0,0,0,0,0⟩ }
    let run := evalStepRegion (svmSbpfTable.sem (.callFrame 9))
    match (run (svmSbpfTable.enc s)).1 with
    | .next t => t.mem.callFrames.length = 63 ∧ t.pc = 9 ∧ t.meter = 0 ∧
        (run t).1 = .fault faultOutOfMeter ∧
        (run { t with meter := 1 }).1 = .fault faultCallDepth
    | _ => False := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **SVM Compute-Unit (CU) Meter Monotonicity (`svmSbpf_cu_meter_monotone`):**
Every successful architectural `.next` transition strictly decreases `cuMeter` (`s'.cuMeter < s.cuMeter`). -/
theorem svmSbpf_cu_meter_monotone (s s' : SvmState)
    (hStep : svmSbpfMachine.step s = .next s') :
    s'.cuMeter < s.cuMeter := by
  change svmSbpfRefStep s = .next s' at hStep
  unfold svmSbpfRefStep at hStep
  cases hC : s.code s.pc with
  | none => rw [hC] at hStep; cases hStep
  | some op =>
    rw [hC] at hStep
    cases op with
    | add64 dst src | xor64 dst src | jeq lhs rhs target =>
      dsimp only at hStep
      cases hM : decide (1 ≤ s.cuMeter) with
      | false => rw [hM] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
      | true =>
        rw [hM] at hStep; simp only [↓reduceIte] at hStep
        injection hStep with hEq; subst hEq
        have hGe : 1 ≤ s.cuMeter := of_decide_eq_true hM
        dsimp only; omega
    | ldxdw dst src off =>
      dsimp only at hStep
      cases hR : svmReadable (s.regs src + UInt64.ofNat off).toNat 8 with
      | false => rw [hR] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
      | true =>
        rw [hR] at hStep; simp only [↓reduceIte] at hStep
        cases hM : decide (2 ≤ s.cuMeter) with
        | false => rw [hM] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
        | true =>
          rw [hM] at hStep; simp only [↓reduceIte] at hStep
          injection hStep with hEq; subst hEq
          have hGe : 2 ≤ s.cuMeter := of_decide_eq_true hM
          dsimp only; omega
    | stxdw dst src off =>
      dsimp only at hStep
      cases hW : svmWritable (s.regs dst + UInt64.ofNat off).toNat 8 with
      | false => rw [hW] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
      | true =>
        rw [hW] at hStep; simp only [↓reduceIte] at hStep
        cases hM : decide (2 ≤ s.cuMeter) with
        | false => rw [hM] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
        | true =>
          rw [hM] at hStep; simp only [↓reduceIte] at hStep
          injection hStep with hEq; subst hEq
          have hGe : 2 ≤ s.cuMeter := of_decide_eq_true hM
          dsimp only; omega
    | callFrame target =>
      dsimp only at hStep
      cases hm : decide (1 ≤ s.cuMeter) with
      | false => rw [hm] at hStep; cases hStep
      | true =>
        rw [hm] at hStep
        cases hd : decide (s.callFrames.length + 1 < svmMaxCallDepth) with
        | false => rw [hd] at hStep; cases hStep
        | true =>
          rw [hd] at hStep
          injection hStep with he
          subst he
          exact Nat.sub_lt (of_decide_eq_true hm) (Nat.le_refl 1)
    | syscallMurmur3 hash32 =>
      dsimp only at hStep
      cases hSc : pchashInverse hash32 with
      | none => rw [hSc] at hStep; cases hStep
      | some sc =>
        rw [hSc] at hStep
        dsimp only at hStep
        cases hv : svmHashCall sc s.mem (s.regs 1).toNat (s.regs 2).toNat (s.regs 3).toNat with
        | none => rw [hv] at hStep; cases hStep
        | some pair =>
          rcases pair with ⟨mem, charge⟩
          rw [hv] at hStep
          dsimp only at hStep
          cases hM : decide (1 + charge ≤ s.cuMeter) with
          | false => rw [hM] at hStep; cases hStep
          | true =>
            rw [hM] at hStep
            injection hStep with hEq
            subst hEq
            have hGe := of_decide_eq_true hM
            dsimp only; omega
    | exit =>
      dsimp only at hStep
      cases hF : s.callFrames with
      | nil =>
        rw [hF] at hStep
        cases hM : decide (1 ≤ s.cuMeter) <;>
          (rw [hM] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep)
      | cons f rest =>
        rw [hF] at hStep
        cases hM : decide (1 ≤ s.cuMeter) with
        | false => rw [hM] at hStep; cases hStep
        | true =>
          rw [hM] at hStep
          injection hStep with hEq
          subst hEq
          have hGe := of_decide_eq_true hM
          dsimp only; omega

/-- A call at slot 0 resumes at 1. Explicitly clobber all five saved
registers while inside the callee and propagate a nonzero top-level result. -/
theorem svmSbpf_call_exit_roundtrip (rc : UInt64) :
    let s : SvmState :=
      { regs := fun r => if r = 0 then rc else UInt64.ofNat r.val
        pc := 0, callFrames := [], mem := fun _ _ => 0, cuMeter := 3
        code := fun pc => match pc with
          | 0 => some (.callFrame 5)
          | 1 | 5 => some .exit
          | _ => none }
    match svmSbpfMachine.step s with
    | .next t =>
      t.pc = 5 ∧ t.regs 10 = 4106 ∧
      match svmSbpfMachine.step { t with regs := fun r => if r = 0 then rc else 0 } with
      | .next u =>
        u.pc = 1 ∧ u.callFrames = [] ∧ u.regs 6 = 6 ∧ u.regs 7 = 7 ∧
        u.regs 8 = 8 ∧ u.regs 9 = 9 ∧ u.regs 10 = 10 ∧
        svmSbpfMachine.step u = .halted { u with cuMeter := 0 } rc.toNat
      | _ => False
    | _ => False :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem svmSbpf_nonempty_zero_return_pc_resumes :
    let s : SvmState :=
      { regs := fun _ => 1, pc := 5, callFrames := [⟨0,6,7,8,9,10⟩],
        mem := fun _ _ => 0, cuMeter := 1, code := fun _ => some .exit }
    match (evalStepRegion (svmSbpfSem .exit) (svmSbpfTable.enc s)).1 with
    | .next t => t.pc = 0 ∧ t.mem.callFrames = [] ∧ t.regs 9 = 9
    | _ => False := ⟨rfl, rfl, rfl⟩

@[expose] def svmHashFixture : SvmRegions
  | 2, 0 => 0x100000000
  | 2, 8 => 2
  | 2, 16 => 0x100000002
  | 2, 24 => 1
  | 1, 0 => 0x636261
  | _, _ => 0

/-- Hash outputs must stay inside a single writable region. -/
theorem svmSbpf_hash_invalid_buffers_fault :
    svmHashCall .solBlake3 svmHashFixture 0x200000000 2 0x100000000 = none ∧
    svmHashCall .solKeccak256 svmHashFixture 0x200000000 2 0x3fffffff0 = none ∧
    svmHashCall .solBlake3 svmHashFixture 0x200000004 2 0x300000000 = none :=
  ⟨rfl, rfl, rfl⟩

/-- Two slices "ab" and "c" exercise the descriptor count, byte order and
both ends of the output buffer on the reflected table. -/
theorem svmSbpf_blake3_writes_digest :
    let s : SvmState :=
      { pc := 0, callFrames := [], cuMeter := 106
        regs := fun r => match r.val with
          | 1 => 0x200000000 | 2 => 2 | 3 => 0x300000000 | _ => 9
        code := fun _ => some (.syscallMurmur3 0x174c5122)
        mem := svmHashFixture }
    let res := evalStepRegion (svmSbpfSem (.syscallMurmur3 0x174c5122)) (svmSbpfTable.enc s)
    match res.1 with
    | .next t =>
      t.regs 0 = 0 ∧ t.meter = 0 ∧ res.2.stepCycles = 106 ∧
      res.2.memAccesses = [(0x300000000, 32)] ∧ res.2.isWrite 0 = true ∧
      t.mem.regions 3 0 = 0x33514638acb33764 ∧ t.mem.regions 3 24 = 0x859dbdd56c9c35fd ∧
      t.mem.regions 3 32 = 0
    | _ => False := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  let m := svmWriteBytes svmHashFixture 0x300000000 (Aurora.Exec.Blake3.hash [0x61, 0x62, 0x63])
  change m 3 0 = 0x33514638acb33764 ∧ m 3 24 = 0x859dbdd56c9c35fd ∧ m 3 32 = 0
  unfold m
  rw [Aurora.Exec.Blake3.blake3_abc]
  exact ⟨rfl, rfl, rfl⟩

/-- Concrete witness verifying Murmur3 `pchashInverse` lookup for `sol_keccak256` and `sol_blake3`. -/
theorem svmSbpf_pchashInverse_witness :
    pchashInverse 0xd7793abb = some .solKeccak256 ∧
    pchashInverse 0x174c5122 = some .solBlake3 ∧
    pchashInverse 0x17e40350 = none ∧
    pchashInverse 0x00000000 = none := by
  decide

end Aurora.Lift

end
