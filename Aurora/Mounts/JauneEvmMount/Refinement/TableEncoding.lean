module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Runtime

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace Aurora.Mounts.JauneEvmMount

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift

/-! ## 4. Certified `jauneCancunSig` & `jauneCancunTable` (`Table.sound` Over All Opcodes) -/

/-- Exact gas charge of `op` in world `w` (independent of `gasBefore` for every `CancunOp`). -/
@[expose] def cancunOpGasOnly (op : CancunOp) (w : CancunWorld) : Nat :=
  match op with
  | .stop => 0
  | .add | .sub | .lt | .gt | .slt | .sgt | .eq | .iszero
  | .andOp | .orOp | .xorOp | .notOp | .byteOp | .shl | .shr | .sar
  | .calldataload | .dup _ | .swap _ => gasVeryLow
  | .mul | .div | .sdiv | .mod | .smod | .signextend => gasLow
  | .exp =>
    match w.stack with
    | _ :: e :: _ => expGas e
    | _ => 0
  | .mcopy =>
    match w.stack with
    | d :: a :: n :: _ => moveGas w.mem.activeSize d.toNat a.toNat n.toNat
    | _ => 0
  | .addmod | .mulmod | .jump => gasMid
  | .jumpi => gasHigh
  | .mulfield => gasEip8288Mulfield
  | .caller | .callvalue | .calldatasize | .pop | .pc | .msize | .gas => gasBase
  | .jumpdest => gasJumpdest
  | .tload | .tstore => gasWarmStorageRead
  | .push width _ => if width == 0 then gasBase else gasVeryLow
  | .keccak256 =>
    match w.stack with
    | offW :: szW :: _ =>
      gasKeccak256 + gasKeccak256Word * ceilDiv szW.toNat 32 +
        memoryExpansionCost w.mem.activeSize offW.toNat szW.toNat
    | _ => 0
  | .calldatacopy | .codecopy =>
    match w.stack with
    | dstW :: _ :: szW :: _ =>
      gasVeryLow + gasCopy * ceilDiv szW.toNat 32 +
        memoryExpansionCost w.mem.activeSize dstW.toNat szW.toNat
    | _ => 0
  | .mload =>
    match w.stack with
    | offW :: _ => gasVeryLow + memoryExpansionCost w.mem.activeSize offW.toNat 32
    | _ => 0
  | .mstore =>
    match w.stack with
    | offW :: _ :: _ => gasVeryLow + memoryExpansionCost w.mem.activeSize offW.toNat 32
    | _ => 0
  | .mstore8 =>
    match w.stack with
    | offW :: _ :: _ => gasVeryLow + memoryExpansionCost w.mem.activeSize offW.toNat 1
    | _ => 0
  | .sload =>
    match w.stack with
    | key :: _ => sloadGas (w.warmSlots key)
    | _ => 0
  | .sstore =>
    match w.stack with
    | key :: newVal :: _ =>
      sstoreGas (w.warmSlots key) (w.origStorage key) (w.storage key) newVal
    | _ => 0
  | .ret | .revert =>
    match w.stack with
    | offW :: szW :: _ => memoryExpansionCost w.mem.activeSize offW.toNat szW.toNat
    | _ => 0
  | .invalid => 0

/-- Next-PC predictor for any `CancunOp` (independent of `gasBefore`!). -/
@[expose] def cancunNextPc (op : CancunOp) (w : CancunWorld) (pc : Nat) : Nat :=
  match op with
  | .jump =>
    match w.stack with
    | dest :: _ => dest.toNat
    | _ => pc
  | .jumpi =>
    match w.stack with
    | dest :: cond :: _ => if cond == 0#256 then pc + 1 else dest.toNat
    | _ => pc
  | .push width _ => pc + 1 + width
  | .stop | .ret | .revert | .invalid => pc
  | _ => pc + 1

/-- The second component carries a byte count or a second operand to an exact
ternary primitive. Intermediate products, offsets and gas stay unbounded. -/
abbrev CancunValue := Nat × Nat

inductive CancunLoad where
  | gas | height | stack | existsAt | active | memWord | digest | caller | callvalue | calldata | calldataSize
  | storage | original | transient | warm | staticMode | jumpdest | sourceSpan

inductive CancunStore where
  | charge | drop | push | swap | expand | word | byte | copyData | copyCode | move
  | storage | transient | warm | output | rollback

inductive CancunUnary where
  | notOp | iszero | expCost | copyCost | hashCost | loadCost | externalAddr

inductive CancunBinary where
  | pair | plus | minus | expansion | storeCost
  | add | mul | sub | div | sdiv | mod | smod | exp | signextend | addmod | mulmod
  | lt | gt | slt | sgt | eq | andOp | orOp | xorOp | byteOp | shl | shr | sar | mulfield

inductive CancunPred where
  | eq | le | lt | branchEq

namespace Regions

@[expose] def num (n : Nat) : CancunValue := (n, 0)
@[expose] def word (w : EvmWord) : CancunValue := num w.toNat
@[expose] def bv (x : CancunValue) : EvmWord := BitVec.ofNat 256 x.1
@[expose] def flag (b : Bool) : CancunValue := num b.toNat

@[expose] def unary (op : CancunUnary) (x : CancunValue) : CancunValue :=
  match op with
  | .externalAddr => x
  | .notOp => word (~~~(bv x))
  | .iszero => word (evmIsZero (bv x))
  | .expCost => num (expGas (bv x))
  | .copyCost => num (gasVeryLow + gasCopy * ceilDiv x.1 32)
  | .hashCost => num (gasKeccak256 + gasKeccak256Word * ceilDiv x.1 32)
  | .loadCost => num (sloadGas (x.1 == 1))

@[expose] def binary (op : CancunBinary) (x y : CancunValue) : CancunValue :=
  let a := bv x
  let b := bv y
  match op with
  | .pair => (x.1, y.1)
  | .plus => num (x.1 + y.1)
  | .minus => num (x.1 - y.1)
  | .expansion => num (memoryExpansionCost x.1 y.1 y.2)
  | .storeCost => num (sstoreGas (x.1 == 1) (BitVec.ofNat 256 x.2) b (BitVec.ofNat 256 y.2))
  | .add => word (a + b)
  | .mul => word (a * b)
  | .sub => word (a - b)
  | .div => word (evmDiv a b)
  | .sdiv => word (evmSdiv a b)
  | .mod => word (evmMod a b)
  | .smod => word (evmSmod a b)
  | .exp => word (evmExp a b)
  | .signextend => word (evmSignextend a b)
  | .addmod => word (evmAddmod a (BitVec.ofNat 256 x.2) b)
  | .mulmod => word (evmMulmod a (BitVec.ofNat 256 x.2) b)
  | .lt => word (evmLt a b)
  | .gt => word (evmGt a b)
  | .slt => word (evmSlt a b)
  | .sgt => word (evmSgt a b)
  | .eq => word (evmEq a b)
  | .andOp => word (a &&& b)
  | .orOp => word (a ||| b)
  | .xorOp => word (a ^^^ b)
  | .byteOp => word (evmByte a b)
  | .shl => word (evmShl a b)
  | .shr => word (evmShr a b)
  | .sar => word (evmSar a b)
  | .mulfield => word (gf192ToWord256 (GF2_192.mul (word256ToGf192 a) (word256ToGf192 b)))

@[expose] def pred (op : CancunPred) (x y : CancunValue) : Bool :=
  match op with
  | .eq | .branchEq => x.1 == y.1
  | .le => decide (x.1 ≤ y.1)
  | .lt => decide (x.1 < y.1)

abbrev Frame := CancunWorld × Nat
abbrev Spans := List (CancunValue × Nat)

@[expose] def load (op : CancunLoad) (m : Frame) (p : CancunValue) :
    Option (CancunValue × Spans × Nat) :=
  let w := m.1
  let a := p.1
  let get (x : CancunValue) : Option (CancunValue × Spans × Nat) := some (x, [], 0)
  match op with
  | .gas => get (num m.2)
  | .height => get (num w.stack.length)
  | .existsAt => get (flag w.stack[a]?.isSome)
  | .stack => some (word (w.stack.getD a 0#256), [(p, 32)], 0)
  | .active => get (num w.mem.activeSize)
  -- Carry the source range to the bulk operation. Only the destination
  -- belongs to the trailing writes counted by evalCommitStores.
  | .sourceSpan => some (p, [(num a, p.2)], 0)
  | .memWord => some (word (readWordBE w.mem.bytes a), [(p, 32)], 0)
  | .digest => some (word (keccakSlice (sliceBytes w.mem.bytes a p.2)), [(num a, p.2)], 0)
  | .calldata => some (word (readWordBE (fun i => w.calldata.getD i 0) a), [(p, 32)], 0)
  | .callvalue => get (word w.callvalue)
  | .caller => get (num w.caller.toNat)
  | .calldataSize => get (num w.calldata.length)
  | .storage => some (word (w.storage (bv p)), [(p, 32)], 0)
  | .original => get (word (w.origStorage (bv p)))
  | .transient => some (word (w.tstorage (bv p)), [(p, 32)], 0)
  | .warm => get (flag (w.warmSlots (bv p)))
  | .staticMode => get (flag w.isStatic)
  | .jumpdest => get (flag (isValidJumpDest w.code a))

/-- Each store has one effect. In particular charge only debits the meter
and its readable mirror. No store decodes or executes an instruction. -/
@[expose] def store (op : CancunStore) (m : Frame) (p x : CancunValue) :
    Option (Frame × Spans × Nat) :=
  let w := m.1
  let a := p.1
  let put (u : CancunWorld) (spans : Spans) : Option (Frame × Spans × Nat) :=
    some ((u, m.2), spans, 0)
  match op with
  | .charge => some ((w, m.2 - x.1), [], x.1)
  | .drop => put { w with stack := w.stack.drop a } []
  | .push => put { w with stack := bv x :: w.stack } [(num 0, 32)]
  | .swap =>
    match stackSwapAt w.stack a with
    | none => none
    | some stack => put { w with stack } [(num 0, 32), (p, 32)]
  | .expand => put { w with mem := { w.mem with
      activeSize := memorySizeAfterAccess w.mem.activeSize a x.1 } } []
  | .word => put { w with mem := w.mem.storeWord a (bv x) } [(p, 32)]
  | .byte => put { w with mem := w.mem.storeByte a (UInt8.ofNat (x.1 % 256)) } [(p, 1)]
  | .copyData => put { w with mem := w.mem.copyFrom a (fun i => w.calldata.getD i 0) x.1 x.2 }
      [(p, x.2)]
  | .copyCode => put { w with mem := w.mem.copyFrom a (fun i => w.code.getD i 0) x.1 x.2 }
      [(p, x.2)]
  | .move => put { w with mem := w.mem.move a x.1 x.2 } [(p, x.2)]
  | .storage => put { w with storage := storageSet w.storage (bv p) (bv x) } [(p, 32)]
  | .transient => put { w with tstorage := storageSet w.tstorage (bv p) (bv x) } [(p, 32)]
  | .warm => put { w with warmSlots := warmSlotAdd w.warmSlots (bv p) } []
  | .output => put { w with returnData := sliceBytes w.mem.bytes a x.1, reverted := false } []
  | .rollback => put w.rollback []

/-- Timing contract of the abstract Cancun ALU. Fixed-width operations are
charged at their public opcode rates. Dynamic gas and external addresses
remain visible to the trace checker. -/
@[expose] def doitUnary : CancunUnary → Bool
  | .notOp | .iszero => true
  | .expCost | .copyCost | .hashCost | .loadCost | .externalAddr => false

@[expose] def doitBinary : CancunBinary → Bool
  | .pair | .plus | .minus
  | .add | .mul | .sub | .signextend | .lt | .gt | .slt | .sgt | .eq
  | .andOp | .orOp | .xorOp | .byteOp | .shl | .shr | .sar | .mulfield => true
  | .div | .sdiv | .mod | .smod | .exp | .addmod | .mulmod
  | .expansion | .storeCost => false

/-- Public arity and gas checks use ordinary comparisons. A control decision
on a stack word or a target validity bit uses the separate branch predicate. -/
@[expose] def doitPred : CancunPred → Bool
  | .branchEq => false
  | .eq | .lt | .le => true

end Regions

abbrev jauneCancunSig : MachineSig where
  Reg        := Empty
  Word       := CancunValue
  Addr       := CancunValue
  Mem        := Regions.Frame
  Op1        := CancunUnary
  Op2        := CancunBinary
  PredOp     := CancunPred
  LoadOp     := CancunLoad
  StoreOp    := CancunStore
  regEq      := fun _ _ => true
  regEq_iff  := fun a => nomatch a
  addrEq     := fun a b => decide (a = b)
  addrEq_iff := fun _ _ => decide_eq_true_iff
  zeroWord   := (0, 0)
  addrOfWord := id
  wordOfAddr := id
  evalOp1    := Regions.unary
  evalOp2    := Regions.binary
  doitOp1    := Regions.doitUnary
  doitOp2    := Regions.doitBinary
  evalPred   := Regions.pred
  doitPred   := Regions.doitPred
  evalLoad   := Regions.load
  evalStore  := Regions.store

@[expose] def jauneCancunEnc (s : CancunState) : jauneCancunSig.Val where
  pc := Regions.num s.pc
  regs := Empty.elim
  mem := (s.world, s.gasRem)
  meter := s.gasRem

namespace Regions

abbrev T := StepTerm jauneCancunSig
abbrev R := StepRegion jauneCancunSig Unit
abbrev W := CancunStore × T × T
abbrev C := NextCtrl jauneCancunSig Unit
abbrev b (i : Nat) : T := .bvar i
abbrev k (i : Nat) : T := .const (num i)
abbrev pair (x y : T) : T := .bin .pair x y
abbrev advance : C := .jump (.bin .plus .pc (k 1))
abbrev bad : R := .commit [] [] 0 (.fault faultMemAccess)
abbrev pop (n : Nat) : W := (.drop, k n, k 0)
abbrev push (v : T) : W := (.push, k 0, v)

/-- The stack is top-first. After the arity check and loads the last
operand is b0. The entry snapshot is never read through a pending write. -/
@[expose] def operands (n : Nat) (body : R) : R :=
  let loads : R := match n with
    | 1 => StepRegion.letLoad .need .stack (k 0) body
    | 2 => .letLoad .need .stack (k 0) (.letLoad .need .stack (k 1) body)
    | _ => .letLoad .need .stack (k 0) (.letLoad .need .stack (k 1)
          (.letLoad .need .stack (k 2) body))
  .letLoad .neg .existsAt (k (n - 1)) (.gammaMux (.cmp .eq (b 0) (k 1)) loads bad)

@[expose] def room (body : R) : R :=
  .letLoad .neg .height (k 0) (.gammaMux (.cmp .lt (b 0) (k maxStackDepth)) body bad)

/-- Inside the paid arm, b0 is available gas and b1 is the charge.
The dynamic charge flows to the StepRegion meter through a debit store. -/
@[expose] def pay (cost : T) (body : R) : R :=
  .letVal .need cost (.letLoad .need .gas (k 0)
    (.gammaMux (.cmp .le (b 1) (b 0)) body (.commit [] [] 0 (.fault faultOutOfMeter))))

@[expose] def finish (extra : Nat) (writes : List W) (ctrl : C := advance) : R :=
  .commit [] ((.charge, k 0, b (extra + 1)) :: writes) 0 ctrl

@[expose] def alu (n : Nat) (cost value : T) : R :=
  operands n (pay cost (.letVal .pos value (finish 1 [pop n, push (b 0)])))

@[expose] def bin (op : CancunBinary) (cost : T := k gasVeryLow) : R :=
  alu 2 cost (.bin op (b 3) (b 2))

@[expose] def produce (value : T) : R :=
  room (pay (k gasBase) (.letVal .pos value (finish 1 [push (b 0)])))

@[expose] def validJump (dest : T) (n : Nat) : R :=
  .letLoad .neg .jumpdest dest (.gammaMux (.cmp .branchEq (b 0) (k 1))
    (pay (k (if n == 1 then gasMid else gasHigh)) (finish 0 [pop n] (.jump (b (n + 2))))) bad)

@[expose] def writeSlot (persistent : Bool) : R :=
  operands 2 (.letLoad .neg .staticMode (k 0) (.gammaMux (.cmp .eq (b 0) (k 1)) bad
    (if persistent then
      .letLoad .neg .gas (k 0) (.gammaMux (.cmp .le (b 0) (k gasCallStipend)) bad
        (.letLoad .need .warm (b 3) (.letLoad .need .original (b 4)
          (.letLoad .need .storage (b 5)
            (pay (.bin .storeCost (pair (b 2) (b 1)) (pair (b 0) (b 5)))
              (finish 0 [pop 2, (.storage, b 8, b 7), (.warm, b 8, k 0)]))))))
    else pay (k gasWarmStorageRead) (finish 0 [pop 2, (.transient, .un .externalAddr (b 4), b 3)]))))

@[expose] def expansion (size off len : T) : T := .bin .expansion size (pair off len)

@[expose] def copy (move : Bool) (source : CancunStore := .copyData) : R :=
  operands 3 (.letLoad .need .active (k 0)
    (pay (.bin .plus (.un .copyCost (b 1))
      (expansion (b 0) (if move then .select .lt (b 3) (b 2) (b 2) (b 3) else b 3) (b 1)))
      (.letLoad .neg .sourceSpan (pair (b 4) (b 3))
        (finish 1 [pop 3, (if move then .move else source, b 6, b 0)]))))

@[expose] def exit (revert : Bool) : R :=
  operands 2 (.letLoad .need .active (k 0)
    (pay (expansion (b 0) (b 2) (b 1))
      (.letLoad .neg .sourceSpan (pair (b 4) (b 3))
        (finish 1 ([pop 2, (.expand, b 5, b 4), (.output, b 0, b 4)] ++
          if revert then [(.rollback, k 0, k 0)] else []) (.halt revert.toNat)))))

end Regions

open Regions in
@[expose] def jauneCancunTableSem : CancunOp → StepRegion jauneCancunSig Unit
  | .stop => pay (k 0) (finish 0 [(.output, k 0, k 0)] (.halt 0))
  | .invalid => bad
  | .add => bin .add
  | .mul => bin .mul (k gasLow)
  | .sub => bin .sub
  | .div => bin .div (k gasLow)
  | .sdiv => bin .sdiv (k gasLow)
  | .mod => bin .mod (k gasLow)
  | .smod => bin .smod (k gasLow)
  | .exp => bin .exp (.un .expCost (b 0))
  | .signextend => bin .signextend (k gasLow)
  | .addmod => alu 3 (k gasMid) (.bin .addmod (pair (b 4) (b 3)) (b 2))
  | .mulmod => alu 3 (k gasMid) (.bin .mulmod (pair (b 4) (b 3)) (b 2))
  | .lt => bin .lt
  | .gt => bin .gt
  | .slt => bin .slt
  | .sgt => bin .sgt
  | .eq => bin .eq
  | .iszero => alu 1 (k gasVeryLow) (.un .iszero (b 2))
  | .andOp => bin .andOp
  | .orOp => bin .orOp
  | .xorOp => bin .xorOp
  | .notOp => alu 1 (k gasVeryLow) (.un .notOp (b 2))
  | .byteOp => bin .byteOp
  | .shl => bin .shl
  | .shr => bin .shr
  | .sar => bin .sar
  | .mulfield => bin .mulfield (k gasEip8288Mulfield)
  | .callvalue => .letLoad .need .callvalue (k 0) (produce (b 3))
  | .caller => .letLoad .need .caller (k 0) (produce (b 3))
  | .calldatasize => .letLoad .need .calldataSize (k 0) (produce (b 3))
  | .pc => produce .pc
  | .gas => produce (.bin .minus (b 0) (b 1))
  | .msize => .letLoad .need .active (k 0) (produce (b 3))
  | .push width value => room (pay (k (if width == 0 then gasBase else gasVeryLow))
      (finish 0 [push (.const (word value))] (.jump (.bin .plus (.bin .plus .pc (k 1)) (k width)))))
  | .dup d => if d == 0 then bad else room (.letLoad .neg .existsAt (k (d - 1))
      (.gammaMux (.cmp .eq (b 0) (k 1))
        (.letLoad .need .stack (k (d - 1)) (pay (k gasVeryLow) (finish 0 [push (b 2)]))) bad))
  | .swap d => .letLoad .neg .existsAt (k d) (.gammaMux (.cmp .eq (b 0) (k 1))
      (if d == 0 then bad else pay (k gasVeryLow) (finish 0 [(.swap, k d, k 0)])) bad)
  | .pop => operands 1 (pay (k gasBase) (finish 0 [pop 1]))
  | .jumpdest => pay (k gasJumpdest) (finish 0 [])
  | .jump => operands 1 (validJump (b 0) 1)
  | .jumpi => operands 2 (.gammaMux (.cmp .branchEq (b 0) (k 0))
      (pay (k gasHigh) (finish 0 [pop 2])) (validJump (b 1) 2))
  | .calldataload => operands 1 (pay (k gasVeryLow)
      (.letLoad .pos .calldata (.un .externalAddr (b 2)) (finish 1 [pop 1, push (b 0)])))
  | .sload => operands 1 (.letLoad .need .warm (b 0) (pay (.un .loadCost (b 0))
      (.letLoad .pos .storage (b 3) (finish 1 [pop 1, push (b 0), (.warm, b 4, k 0)]))))
  | .tload => operands 1 (pay (k gasWarmStorageRead)
      (.letLoad .pos .transient (.un .externalAddr (b 2)) (finish 1 [pop 1, push (b 0)])))
  | .sstore => writeSlot true
  | .tstore => writeSlot false
  | .mload => operands 1 (.letLoad .need .active (k 0)
      (pay (.bin .plus (k gasVeryLow) (expansion (b 0) (b 1) (k 32)))
        (.letLoad .pos .memWord (b 3) (finish 1 [pop 1, push (b 0), (.expand, b 4, k 32)]))))
  | .mstore => operands 2 (.letLoad .need .active (k 0)
      (pay (.bin .plus (k gasVeryLow) (expansion (b 0) (b 2) (k 32)))
        (finish 0 [pop 2, (.word, b 4, b 3)])))
  | .mstore8 => operands 2 (.letLoad .need .active (k 0)
      (pay (.bin .plus (k gasVeryLow) (expansion (b 0) (b 2) (k 1)))
        (finish 0 [pop 2, (.byte, b 4, b 3)])))
  | .keccak256 => operands 2 (.letLoad .need .active (k 0)
      (pay (.bin .plus (.un .hashCost (b 1)) (expansion (b 0) (b 2) (b 1)))
        (.letLoad .pos .digest (pair (b 4) (b 3))
          (finish 1 [pop 2, push (b 0), (.expand, b 5, b 4)]))))
  | .calldatacopy => copy false
  | .codecopy => copy false .copyCode
  | .mcopy => copy true
  | .ret => Regions.exit false
  | .revert => Regions.exit true

/-- Exercise actual successful regions, including fixed-fee operations that
still depend on data for timing, address selection or control flow. The top
zero selects the sole valid JUMPDEST, the second zero falls through JUMPI,
and the third supplies the modulus for ternary arithmetic. -/
theorem cancun_region_doit_regression :
    let start := startFrame [0x5b] [] 500000 (fun _ => 0#256) (fun _ => 0#256)
    let s := { start with world := { start.world with stack := [0, 0, 0] } }
    let run := fun op => evalStepRegion (jauneCancunTableSem op) (jauneCancunEnc s)
    let next := fun op => match (run op).1 with | .next _ => true | _ => false
    let fixed : List CancunOp :=
      [.add, .sub, .mul, .andOp, .orOp, .xorOp, .notOp, .shl, .shr, .sar,
       .byteOp, .signextend, .iszero, .eq, .lt, .gt, .slt, .sgt, .mulfield]
    let dynamic : List CancunOp :=
      [.div, .sdiv, .mod, .smod, .addmod, .mulmod, .exp, .keccak256, .jumpi, .jump,
       .mload, .mstore, .mstore8, .mcopy, .sload, .sstore, .tload, .tstore,
       .calldataload, .calldatacopy, .codecopy]
    (fixed ++ dynamic).all next = true ∧
    AllObsClean (fixed.map (fun op => (run op).2)) = true ∧
    dynamic.all (fun op => !(run op).2.isDoitSafe) = true := by
  decide +kernel

/-- Check distinct source and destination ranges through the actual evaluator.
The read of a returned buffer never constitutes an EVM memory write. -/
theorem cancun_bulk_access_regression :
    let start := startFrame [] [] 1000 (fun _ => 0#256) (fun _ => 0#256)
    let s := { start with world := { start.world with stack := [9, 2, 7] } }
    let obs := fun op => (evalStepRegion (jauneCancunTableSem op) (jauneCancunEnc s)).2
    let copies : List CancunOp := [.calldatacopy, .codecopy, .mcopy]
    let exits : List CancunOp := [.ret, .revert]
    copies.all (fun op =>
      (obs op).memAccesses == [((0,0),32), ((1,0),32), ((2,0),32), ((2,0),7), ((9,0),7)] &&
      (obs op).writeCount == 1) = true ∧
    exits.all (fun op =>
      (obs op).memAccesses == [((0,0),32), ((1,0),32), ((9,0),2)] &&
      (obs op).writeCount == 0) = true ∧
    (obs .stop).memAccesses = [] := by
  decide +kernel

end Aurora.Mounts.JauneEvmMount
