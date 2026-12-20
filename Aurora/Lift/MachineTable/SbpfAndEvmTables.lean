module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lift.MachineTable.SbpfTable
public import Aurora.Lift.MachineTable.JauneBytes
public import Aurora.Mounts.JauneEvmMount.Runtime

public section

namespace Aurora.Lift

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Umem

/-! ## 9. ISA Table 3: `JauneEvm` (`jauneEvmTable`) — Bounded Stack, Byte-Addressed Slices, EIP-1153 & Draft MULFIELD -/

/-- Maximum EVM operand stack depth (`1024`). -/
@[expose] def jauneMaxStack : Nat := 1024

/-- Convert a `BitVec 256` word to a `4 × UInt64` `Hash256` block for aligned hashing. -/
@[expose] def word256ToHash256 (w : BitVec 256) : Aurora.Core.Syntax.Hash256 where
  w0 := UInt64.ofBitVec (w.extractLsb' 0 64)
  w1 := UInt64.ofBitVec (w.extractLsb' 64 64)
  w2 := UInt64.ofBitVec (w.extractLsb' 128 64)
  w3 := UInt64.ofBitVec (w.extractLsb' 192 64)

/-- Pack a `Hash256` digest back into a `BitVec 256` word. -/
@[expose] def hash256ToWord256 (h : Aurora.Core.Syntax.Hash256) : BitVec 256 :=
  BitVec.ofNat 256
    (h.w0.toNat + h.w1.toNat * (2 ^ 64) + h.w2.toNat * (2 ^ 128) + h.w3.toNat * (2 ^ 192))

/-- Decoded `JauneEvm` instruction set (`11` instructions, including EIP-1153 and draft `MULFIELD`). -/
inductive JauneOp where
  | push             (imm : BitVec 256)
  | addMod256
  | mulMod
  | keccak256Aligned
  | codecopy (image : Array UInt8)
  | sload
  | sstore
  | tload
  | tstore
  | mulFieldGf192
  | stop
  deriving DecidableEq, Repr

/-- The compact table fetches decoded operations. Capture the original immutable
image at decode time so CODECOPY also sees PUSH payloads and trailing data. -/
@[expose] def jauneDecodeCodecopy (image : List UInt8) (pc : Nat) : Option JauneOp :=
  match Aurora.Mounts.JauneEvmMount.decodeCancunAt image pc with
  | .codecopy => some (.codecopy image.toArray)
  | _ => none

/-- KECCAK256 and CODECOPY also charge per word and for memory growth. -/
@[expose] def jauneOpGas : JauneOp → Nat
  | .push _           => 3
  | .addMod256        => 3
  | .mulMod           => 8
  | .keccak256Aligned => 30
  | .codecopy _       => 3
  | .sload            => 100
  | .sstore           => 100
  | .tload            => 100
  | .tstore           => 100
  | .mulFieldGf192    => 5
  | .stop             => 0

/-- Structured EVM world state carried inside `jauneEvmSig.Mem`:
bounded 1024-word operand stack, word-aligned vectorized memory (`wordIdx → BitVec 256`),
persistent `storage`, and EIP-1153 `tstorage`. -/
structure JauneMem where
  stack    : List (BitVec 256)
  mem      : Nat → BitVec 256
  storage  : BitVec 256 → BitVec 256
  tstorage : BitVec 256 → BitVec 256
  activeWords : Nat := 0

/-- Concrete reference `JauneEvm` machine state. -/
structure JauneState where
  stack    : List (BitVec 256)
  mem      : Nat → BitVec 256
  storage  : BitVec 256 → BitVec 256
  tstorage : BitVec 256 → BitVec 256
  gasRem   : Nat
  pc       : Nat
  code     : Nat → Option JauneOp
  activeWords : Nat := 0

@[expose] def jauneExpandedWords (words off len : Nat) : Nat :=
  if len == 0 then words else max words ((off + len + 31) / 32)

@[expose] def jauneHashGas (words off len : Nat) : Nat :=
  let cost := fun w : Nat => 3 * w + w * w / 512
  30 + 6 * ((len + 31) / 32) + (cost (jauneExpandedWords words off len) - cost words)

open Aurora.Mounts.JauneEvmMount in
@[expose] def jauneCopyGas (words dst len : Nat) : Nat :=
  gasVeryLow + gasCopy * ceilDiv len 32 + memoryExpansionCost (32 * words) dst len

open Aurora.Mounts.JauneEvmMount in
/-- Use the mounted Cancun byte copy with STOP padding. Repack a touched word
only when read, retaining every byte outside the destination interval. -/
@[expose] def jauneCopyCode (image : Array UInt8) (mem : Nat → BitVec 256)
    (dst src len : Nat) : Nat → BitVec 256 :=
  let read := fun a : Nat => wordByteBE (mem (a / 32)) (a % 32)
  let copied := copyBytes read dst (fun i => image.getD i 0) src len
  fun i =>
    if len == 0 || 32 * i + 32 ≤ dst || dst + len ≤ 32 * i then mem i
    else readWordBE copied (32 * i)

/-- An absent operand faults before a digest or copy can be requested. -/
@[expose] def jauneStepGas (s : JauneState) (op : JauneOp) : Nat :=
  match op with
  | .keccak256Aligned =>
    match s.stack with
    | off :: len :: _ => jauneHashGas s.activeWords off.toNat len.toNat
    | _ => 0
  | .codecopy _ =>
    match s.stack with
    | dst :: _ :: len :: _ => jauneCopyGas s.activeWords dst.toNat len.toNat
    | _ => 0
  | _ => jauneOpGas op

/-- Execute one pure `JauneOp` state transition over `JauneMem` (returns `none` on stack error). -/
@[expose] def jauneApplyMemOp (op : JauneOp) (m : JauneMem) : Option (JauneMem × List (Nat × Nat)) :=
  match op with
  | .push imm =>
    if decide (jauneMaxStack ≤ m.stack.length) then none
    else some ({ m with stack := imm :: m.stack }, [])
  | .addMod256 =>
    match m.stack with
    | a :: b :: rest => some ({ m with stack := (a + b) :: rest }, [])
    | _ => none
  | .mulMod =>
    match m.stack with
    | a :: b :: n :: rest =>
      let res := if n.toNat == 0 then 0#256 else BitVec.ofNat 256 ((a.toNat * b.toNat) % n.toNat)
      some ({ m with stack := res :: rest }, [])
    | _ => none
  | .keccak256Aligned =>
    match m.stack with
    | off :: len :: rest =>
      let digest := jauneDigest m.mem off.toNat len.toNat
      some ({ m with
        stack := digest :: rest
        activeWords := jauneExpandedWords m.activeWords off.toNat len.toNat }, [(off.toNat, len.toNat)])
    | _ => none
  | .codecopy image =>
    match m.stack with
    | dst :: src :: len :: rest =>
      some ({ m with
        stack := rest
        mem := jauneCopyCode image m.mem dst.toNat src.toNat len.toNat
        activeWords := jauneExpandedWords m.activeWords dst.toNat len.toNat }, [(dst.toNat, len.toNat)])
    | _ => none
  | .sload =>
    match m.stack with
    | key :: rest =>
      some ({ m with stack := m.storage key :: rest }, [(key.toNat, 32)])
    | _ => none
  | .sstore =>
    match m.stack with
    | key :: val :: rest =>
      let st' : BitVec 256 → BitVec 256 := fun k => if k = key then val else m.storage k
      some ({ m with stack := rest, storage := st' }, [(key.toNat, 32)])
    | _ => none
  | .tload =>
    match m.stack with
    | key :: rest =>
      some ({ m with stack := m.tstorage key :: rest }, [(key.toNat, 32)])
    | _ => none
  | .tstore =>
    match m.stack with
    | key :: val :: rest =>
      let ts' : BitVec 256 → BitVec 256 := fun k => if k = key then val else m.tstorage k
      some ({ m with stack := rest, tstorage := ts' }, [(key.toNat, 32)])
    | _ => none
  | .mulFieldGf192 =>
    match m.stack with
    | a :: b :: rest =>
      let prod := gf192ToWord256 (Aurora.Core.Syntax.GF2_192.mul (word256ToGf192 a) (word256ToGf192 b))
      some ({ m with stack := prod :: rest }, [])
    | _ => none
  | .stop =>
    some (m, [])

/-- The second coordinate carries the byte count of a slice, never part
of a 256-bit arithmetic operand. PC and ordinary addresses have length zero. -/
abbrev JauneValue := Nat × Nat

inductive JauneLoad where
  | stack | storage | transient | digest | active | gas | height
inductive JauneStore where
  | pop | push | storage | transient | expand | charge
  | copyCode (image : Array UInt8)
inductive JauneBinary where
  | add | mul | mod | mulField | pair | hashCost | copyCost

namespace JauneRegion

abbrev num (x : Nat) : JauneValue := (x, 0)
abbrev word (v : BitVec 256) : JauneValue := num v.toNat
abbrev bv (x : JauneValue) : BitVec 256 := BitVec.ofNat 256 x.1
abbrev Frame := JauneMem × Nat
abbrev Spans := List (JauneValue × Nat)

@[expose] def binary (op : JauneBinary) (x y : JauneValue) : JauneValue :=
  match op with
  | .add => word (bv x + bv y)
  | .mul => num (x.1 * y.1)
  | .mod => word (if y.1 == 0 then 0 else BitVec.ofNat 256 (x.1 % y.1))
  | .mulField => word (gf192ToWord256
      (Aurora.Core.Syntax.GF2_192.mul (word256ToGf192 (bv x)) (word256ToGf192 (bv y))))
  | .pair => (x.1, y.1)
  | .hashCost => num (jauneHashGas x.1 y.1 y.2)
  | .copyCost => num (jauneCopyGas x.1 y.1 y.2)

/-- Stack accesses are internal to the VM. Data memory reads record their
actual byte span. -/
@[expose] def load (op : JauneLoad) (m : Frame) (a : JauneValue) :
    Option (JauneValue × Spans × Nat) :=
  match op with
  | .stack =>
    match m.1.stack[a.1]? with
    | some v => some (word v, [], 0)
    | none => none
  | .storage => some (word (m.1.storage (bv a)), [(a, 32)], 0)
  | .transient => some (word (m.1.tstorage (bv a)), [(a, 32)], 0)
  | .active => some (num m.1.activeWords, [], 0)
  | .gas => some (num m.2, [], 0)
  | .height => some (num m.1.stack.length, [], 0)
  | .digest => some (word (jauneDigest m.1.mem a.1 a.2), [(num a.1, a.2)], 0)

/-- Each primitive affects a single component. The gas mirror makes the
preflight check possible before constructing a potentially very large slice. -/
@[expose] def store (op : JauneStore) (m : Frame) (a x : JauneValue) :
    Option (Frame × Spans × Nat) :=
  let w := m.1
  match op with
  | .pop => some (({ w with stack := w.stack.drop a.1 }, m.2), [], 0)
  | .push => some (({ w with stack := bv x :: w.stack }, m.2), [], 0)
  | .storage =>
    some (({ w with storage := fun k => if k = bv a then bv x else w.storage k }, m.2), [(a, 32)], 0)
  | .transient =>
    some (({ w with tstorage := fun k => if k = bv a then bv x else w.tstorage k }, m.2), [(a, 32)], 0)
  | .expand =>
    some (({ w with activeWords := jauneExpandedWords w.activeWords a.1 x.1 }, m.2), [], 0)
  | .copyCode image =>
    some (({ w with mem := jauneCopyCode image w.mem a.1 x.1 x.2 }, m.2), [(a, x.2)], 0)
  | .charge => some ((w, m.2 - x.1), [], x.1)

end JauneRegion

abbrev jauneEvmSig : MachineSig where
  Reg        := Unit
  Word       := JauneValue
  Addr       := JauneValue
  Mem        := JauneRegion.Frame
  Op1        := Unit
  Op2        := JauneBinary
  PredOp     := Unit
  LoadOp     := JauneLoad
  StoreOp    := JauneStore
  regEq      := fun _ _ => true
  regEq_iff  := fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
  addrEq     := fun a b => decide (a = b)
  addrEq_iff := fun _ _ => decide_eq_true_iff
  zeroWord   := (0, 0)
  addrOfWord := id
  wordOfAddr := id
  evalOp1    := fun _ w => (w.1 + 1, 0)
  evalOp2    := JauneRegion.binary
  doitOp1    := fun _ => true
  doitOp2    := fun _ => false
  evalPred   := fun _ a b => decide (a.1 ≤ b.1)
  doitPred   := fun _ => false
  evalLoad   := JauneRegion.load
  evalStore  := JauneRegion.store

namespace JauneRegion

abbrev T := StepTerm jauneEvmSig
abbrev R := StepRegion jauneEvmSig Unit
abbrev W := JauneStore × T × T
abbrev k (i : Nat) : T := .const (num i)
abbrev b (i : Nat) : T := .bvar i
abbrev pop (n : Nat) : W := (.pop, k n, k 0)
abbrev push (t : T) : W := (.push, k 0, t)
abbrev finish (cost : T) (writes : List W) : R :=
  .commit [] ((.charge, k 0, cost) :: writes) 0 (.jump (.un () .pc))
abbrev one (r : R) : R := .letLoad .need .stack (k 0) r
abbrev two (r : R) : R := one (.letLoad .need .stack (k 1) r)
abbrev three (r : R) : R := two (.letLoad .need .stack (k 2) r)

end JauneRegion

open JauneRegion in
/-- The reflected interpreter only composes operand loads, arithmetic, data
access and commit primitives. Its stores do not dispatch Jaune instructions. -/
@[expose] def jauneEvmSem : JauneOp → StepRegion jauneEvmSig Unit
  | .stop => .commit [] [] 0 (.halt 0)
  | .push v =>
    .letLoad .need .height (k 0)
      (.gammaMux (.cmp () (k jauneMaxStack) (b 0)) (.commit [] [] 0 (.fault faultMemAccess))
        (finish (k 3) [push (.const (word v))]))
  | .addMod256 => two (finish (k 3) [pop 2, push (.bin .add (b 1) (b 0))])
  | .mulMod => three (finish (k 8) [pop 3, push (.bin .mod (.bin .mul (b 2) (b 1)) (b 0))])
  | .mulFieldGf192 => two (finish (k 5) [pop 2, push (.bin .mulField (b 1) (b 0))])
  | .sload => one (.letLoad .need .storage (b 0) (finish (k 100) [pop 1, push (b 0)]))
  | .tload => one (.letLoad .need .transient (b 0) (finish (k 100) [pop 1, push (b 0)]))
  | .sstore => two (finish (k 100) [pop 2, (.storage, b 1, b 0)])
  | .tstore => two (finish (k 100) [pop 2, (.transient, b 1, b 0)])
  | .codecopy image =>
    three (.letLoad .need .active (k 0)
      (.letVal .need (.bin .copyCost (b 0) (.bin .pair (b 3) (b 1)))
        (.letLoad .need .gas (k 0)
          (.gammaMux (.cmp () (b 1) (b 0))
            (finish (b 1) [pop 3, (.copyCode image, b 5, .bin .pair (b 4) (b 3)),
              (.expand, b 5, b 3)])
            (.commit [] [] 0 (.fault faultOutOfMeter))))))
  | .keccak256Aligned =>
    two (.letLoad .need .active (k 0)
      (.letVal .need (.bin .hashCost (b 0) (.bin .pair (b 2) (b 1)))
        (.letLoad .need .gas (k 0)
          (.gammaMux (.cmp () (b 1) (b 0))
            (.letLoad .need .digest (.bin .pair (b 4) (b 3))
              (finish (b 2) [pop 2, push (b 0), (.expand, b 5, b 4)]))
            (.commit [] [] 0 (.fault faultOutOfMeter))))))

/-- Authoritative reference `step` for `JauneState`. -/
@[expose] def jauneEvmRefStep (s : JauneState) : IsaStepOutcome JauneState Unit :=
  match s.code s.pc with
  | none => .fault 99
  | some .stop => .halted s 0
  | some op =>
    let jm : JauneMem := ⟨s.stack, s.mem, s.storage, s.tstorage, s.activeWords⟩
    let gas := jauneStepGas s op
    if decide ((match op with | .keccak256Aligned | .codecopy _ => gas | _ => 0) ≤ s.gasRem) then
      match jauneApplyMemOp op jm with
      | none => .fault faultMemAccess
      | some (jm', _) =>
        if decide (gas ≤ s.gasRem) then
          .next { s with
            stack := jm'.stack
            mem := jm'.mem
            storage := jm'.storage
            tstorage := jm'.tstorage
            activeWords := jm'.activeWords
            gasRem := s.gasRem - gas
            pc := s.pc + 1 }
        else .fault faultOutOfMeter
    else .fault faultOutOfMeter

abbrev jauneEvmMachine : Machine where
  State  := JauneState
  Op     := JauneOp
  EnvReq := Unit
  fetch  := fun s => s.code s.pc
  step   := jauneEvmRefStep

@[expose] def jauneEnc (s : JauneState) : jauneEvmSig.Val where
  pc := (s.pc, 0)
  regs := fun _ => (0, 0)
  mem := (⟨s.stack, s.mem, s.storage, s.tstorage, s.activeWords⟩, s.gasRem)
  meter := s.gasRem

private theorem jaune_word_roundtrip (w : BitVec 256) : BitVec.ofNat 256 w.toNat = w := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

open JauneRegion in
theorem jauneEvm_sound_step (s : JauneState) (op : JauneOp)
    (hFetch : s.code s.pc = some op) :
    (jauneEvmRefStep s).mapState jauneEnc =
      (evalStepRegion (jauneEvmSem op) (jauneEnc s)).1 := by
  unfold jauneEvmRefStep
  rw [hFetch]
  cases op
  case' push =>
    cases hs : decide (jauneMaxStack ≤ s.stack.length) <;> cases hg : decide (3 ≤ s.gasRem)
  case' sload => cases hs : s.stack <;> cases hg : decide (100 ≤ s.gasRem)
  case' tload => cases hs : s.stack <;> cases hg : decide (100 ≤ s.gasRem)
  case' addMod256 =>
    rcases hs : s.stack with _ | ⟨a, _ | ⟨v, rest⟩⟩ <;> cases hg : decide (3 ≤ s.gasRem)
  case' mulFieldGf192 =>
    rcases hs : s.stack with _ | ⟨a, _ | ⟨v, rest⟩⟩ <;> cases hg : decide (5 ≤ s.gasRem)
  case' sstore =>
    rcases hs : s.stack with _ | ⟨a, _ | ⟨v, rest⟩⟩ <;> cases hg : decide (100 ≤ s.gasRem)
  case' tstore =>
    rcases hs : s.stack with _ | ⟨a, _ | ⟨v, rest⟩⟩ <;> cases hg : decide (100 ≤ s.gasRem)
  case' keccak256Aligned =>
    rcases hs : s.stack with _ | ⟨a, _ | ⟨v, rest⟩⟩
    case' cons.cons => cases hg : decide (jauneHashGas s.activeWords a.toNat v.toNat ≤ s.gasRem)
  case' codecopy =>
    rcases hs : s.stack with _ | ⟨d, _ | ⟨v, _ | ⟨n, rest⟩⟩⟩
    case' cons.cons.cons => cases hg : decide (jauneCopyGas s.activeWords d.toNat n.toNat ≤ s.gasRem)
  case' mulMod =>
    rcases hs : s.stack with _ | ⟨a, _ | ⟨v, _ | ⟨n, rest⟩⟩⟩ <;> cases hg : decide (8 ≤ s.gasRem)
  all_goals
    simp_all only [jauneEvmSem, jauneEnc, one, two, three, finish, pop, push, b, k,
      evalStepRegion, evalStepRegionAux, evalCommitStores, evalTerm, evalPred, listGetD,
      jauneEvmSig, load, store, binary, word, bv, num, jaune_word_roundtrip,
      jauneApplyMemOp, jauneStepGas, jauneOpGas, List.map, updateRegs, id_eq,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      List.drop_succ_cons, List.drop_zero, Nat.zero_add, Nat.add_zero, Nat.zero_le,
      decide_true, ↓reduceIte, Bool.false_eq_true, IsaStepOutcome.mapState]
  all_goals
    first
    | rfl
    | simp_all only [decide_eq_true_eq, decide_eq_false_iff_not, ↓reduceIte] <;> rfl

@[expose] def jauneEvmTable : Table jauneEvmMachine jauneEvmSig where
  enc := jauneEnc
  sem := jauneEvmSem
  sound := jauneEvm_sound_step

/-- Account for the actual evaluated charge, including hash length and memory growth. -/
theorem jauneEvm_gas_accounting (s s' : JauneState) (op : JauneOp)
    (hFetch : s.code s.pc = some op)
    (hStep : jauneEvmMachine.step s = .next s') :
    s'.gasRem + jauneStepGas s op = s.gasRem := by
  change jauneEvmRefStep s = .next s' at hStep
  unfold jauneEvmRefStep at hStep
  rw [hFetch] at hStep
  cases op with
  | stop => cases hStep
  | push _ | addMod256 | mulMod | keccak256Aligned | codecopy _ | sload | sstore | tload | tstore | mulFieldGf192 =>
    dsimp only at hStep
    repeat' split at hStep
    all_goals cases hStep
    all_goals exact Nat.sub_add_cancel (of_decide_eq_true (by assumption))

/-- Three stack operands specify the destination, source and byte count.
The certified region updates only memory, active size, operand stack, PC and gas. -/
theorem jauneEvm_codecopy_exact (s : JauneState) (image : Array UInt8)
    (dst src len : BitVec 256) (rest : List (BitVec 256))
    (hFetch : s.code s.pc = some (.codecopy image))
    (hStack : s.stack = dst :: src :: len :: rest)
    (hGas : jauneCopyGas s.activeWords dst.toNat len.toNat ≤ s.gasRem) :
    (evalStepRegion (jauneEvmSem (.codecopy image)) (jauneEnc s)).1 =
      .next (jauneEnc { s with
        stack := rest
        mem := jauneCopyCode image s.mem dst.toNat src.toNat len.toNat
        activeWords := jauneExpandedWords s.activeWords dst.toNat len.toNat
        pc := s.pc + 1
        gasRem := s.gasRem - jauneCopyGas s.activeWords dst.toNat len.toNat }) := by
  rw [← jauneEvm_sound_step s (.codecopy image) hFetch]
  unfold jauneEvmRefStep
  rw [hFetch]
  simp only [jauneStepGas, jauneApplyMemOp, hStack, decide_eq_true hGas, ↓reduceIte,
    IsaStepOutcome.mapState]

open JauneRegion in
/-- On success CODECOPY reports the precise destination write. No extra
memory access is charged for the immutable code image or operand stack. -/
theorem jauneEvm_codecopy_observation (s : JauneState) (image : Array UInt8)
    (dst src len : BitVec 256) (rest : List (BitVec 256))
    (hStack : s.stack = dst :: src :: len :: rest)
    (hGas : jauneCopyGas s.activeWords dst.toNat len.toNat ≤ s.gasRem) :
    let obs := (evalStepRegion (jauneEvmSem (.codecopy image)) (jauneEnc s)).2
    obs.memAccesses = [((dst.toNat, 0), len.toNat)] ∧ obs.isWrite 0 = true ∧
    obs.stepCycles = jauneCopyGas s.activeWords dst.toNat len.toNat := by
  simp only [jauneEvmSem, jauneEnc, one, two, three, finish, pop, b, k,
      evalStepRegion, evalStepRegionAux, evalCommitStores, evalTerm, evalPred, listGetD,
      jauneEvmSig, load, store, binary, word, num, hStack, id_eq,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.zero_add, Nat.add_zero,
      decide_eq_true_eq, hGas, ↓reduceIte]
  exact ⟨rfl, rfl, trivial⟩

/-- The region consumes two operands and leaves the tail intact. Both
memory expansion and hash cost use the same unrounded size as the digest. -/
theorem jauneEvm_keccak_exact (s : JauneState) (off len : BitVec 256)
    (rest : List (BitVec 256)) (hFetch : s.code s.pc = some .keccak256Aligned)
    (hStack : s.stack = off :: len :: rest)
    (hGas : jauneHashGas s.activeWords off.toNat len.toNat ≤ s.gasRem) :
    (evalStepRegion (jauneEvmSem .keccak256Aligned) (jauneEnc s)).1 =
      .next (jauneEnc { s with
        stack := jauneDigest s.mem off.toNat len.toNat :: rest
        activeWords := jauneExpandedWords s.activeWords off.toNat len.toNat
        pc := s.pc + 1
        gasRem := s.gasRem - jauneHashGas s.activeWords off.toNat len.toNat }) := by
  rw [← jauneEvm_sound_step s .keccak256Aligned hFetch]
  unfold jauneEvmRefStep
  rw [hFetch]
  simp only [jauneStepGas, jauneApplyMemOp, hStack, decide_eq_true hGas, ↓reduceIte,
    IsaStepOutcome.mapState]

/-- A slice starting at byte 31 crosses a word boundary. Its first three
bytes are abc, the fourth byte must not be absorbed. -/
@[expose] def jauneHashFixture (len gas : Nat) : JauneState where
  stack := [31, BitVec.ofNat 256 len, 17]
  mem := jauneFixtureMem
  storage := fun _ => 0
  tstorage := fun _ => 0
  gasRem := gas
  pc := 0
  code := fun _ => some .keccak256Aligned

@[expose] def jauneHashResult (len gas : Nat) : Option (List (BitVec 256) × Nat) :=
  match (evalStepRegion (jauneEvmSem .keccak256Aligned) (jauneEnc (jauneHashFixture len gas))).1 with
  | .next v => some (v.mem.1.stack, v.meter)
  | _ => none

/-- Copy across a word boundary, zero-fill a missing third source byte,
and preserve the byte after the destination. The gas includes two new words. -/
theorem jauneEvm_codecopy_crossing :
    let image : Array UInt8 := #[0x39, 0xfe, 0x7f]
    let s := { jauneHashFixture 0 12 with stack := [31, 1, 3, 17], code := jauneDecodeCodecopy image.toList }
    let run := evalStepRegion (jauneEvmSem (.codecopy image)) (jauneEnc s)
    jauneEvmMachine.fetch s = some (.codecopy image) ∧
    run.2.memAccesses = [((31, 0), 3)] ∧ run.2.isWrite 0 = true ∧
    run.2.stepCycles = 12 ∧
    (match run.1 with
      | .next v => v.mem.1.stack = [17] ∧ v.mem.1.activeWords = 2 ∧
          v.mem.1.mem 0 = 0xfe ∧ v.mem.1.mem 1 = 0x7f00ff <<< 232
      | _ => False) ∧
    (evalStepRegion (jauneEvmSem (.codecopy image)) (jauneEnc {s with gasRem := 11})).1 =
      .fault faultOutOfMeter := by
  exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem jauneHashResult_exact (len gas : Nat)
    (cost : jauneHashGas 0 31 (BitVec.ofNat 256 len).toNat = gas) :
    jauneHashResult len gas =
      some ([jauneDigest jauneFixtureMem 31 (BitVec.ofNat 256 len).toNat, 17], 0) := by
  unfold jauneHashResult
  rw [jauneEvm_keccak_exact (jauneHashFixture len gas) 31 (BitVec.ofNat 256 len) [17]
    rfl rfl (Nat.le_of_eq cost)]
  change some ([jauneDigest jauneFixtureMem 31 (BitVec.ofNat 256 len).toNat, 17],
    gas - jauneHashGas 0 31 (BitVec.ofNat 256 len).toNat) = _
  rw [cost, Nat.sub_self]

theorem jauneEvm_keccak_slice_vectors :
    jauneHashResult 3 42 =
      some ([0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45#256, 17], 0) ∧
    jauneHashResult 0 30 =
      some ([0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470#256, 17], 0) := by
  rw [jauneHashResult_exact 3 42 rfl, jauneHashResult_exact 0 30 rfl]
  exact ⟨congrArg (fun x => some ([x, 17], 0)) jauneDigest_abc,
    congrArg (fun x => some ([x, 17], 0)) jauneDigest_empty⟩

/- Byte 137 belongs to the next sponge block. Changing the input length
across the 136-byte boundary must not silently truncate the payload. -/
theorem jauneEvm_keccak_multiblock :
    jauneHashResult 137 78 =
      some ([0x1d21d9b3fed99b89d7490a7986d6d7aa608e30b8c6688a976f54355f7fcf2912#256, 17], 0) := by
  rw [jauneHashResult_exact 137 78 rfl]
  exact congrArg (fun x => some ([x, 17], 0)) jauneDigest_twoBlocks

theorem jauneEvm_keccak_observation :
    let obs := (evalStepRegion (jauneEvmSem .keccak256Aligned)
      (jauneEnc (jauneHashFixture 3 42))).2
    obs.memAccesses = [((31, 0), 3)] ∧ obs.stepCycles = 42 ∧ obs.isWrite 0 = false :=
  ⟨rfl, rfl, rfl⟩

theorem jauneEvm_keccak_preflight :
    (evalStepRegion (jauneEvmSem .keccak256Aligned)
      (jauneEnc (jauneHashFixture (2^256 - 1) 42))).1 = .fault faultOutOfMeter ∧
    (evalStepRegion (jauneEvmSem .keccak256Aligned)
      (jauneEnc { jauneHashFixture 3 42 with stack := [31] })).1 = .fault faultMemAccess :=
  ⟨rfl, rfl⟩

/-- **Draft `MULFIELD 0x1f` Exactness (`jauneEvm_mulFieldGf192_exact`):**
Executing `.mulFieldGf192` pops `(a, b)` and pushes `gf192ToWord256 (GF2_192.mul (word256ToGf192 a) (word256ToGf192 b))`
at exact gas cost `5`. -/
theorem jauneEvm_mulFieldGf192_exact (s : JauneState) (a b : BitVec 256) (rest : List (BitVec 256))
    (hFetch : s.code s.pc = some .mulFieldGf192)
    (hStack : s.stack = a :: b :: rest)
    (hGas : 5 ≤ s.gasRem) :
    ∃ s',
      jauneEvmMachine.step s = .next s' ∧
      s'.stack = gf192ToWord256
        (Aurora.Core.Syntax.GF2_192.mul (word256ToGf192 a) (word256ToGf192 b)) :: rest ∧
      s'.gasRem = s.gasRem - 5 := by
  change ∃ s', jauneEvmRefStep s = .next s' ∧ _
  refine ⟨{ s with
    stack := gf192ToWord256
      (Aurora.Core.Syntax.GF2_192.mul (word256ToGf192 a) (word256ToGf192 b)) :: rest
    gasRem := s.gasRem - 5
    pc := s.pc + 1 }, ?_, rfl, rfl⟩
  unfold jauneEvmRefStep
  rw [hFetch]
  simp only [jauneApplyMemOp, jauneStepGas, jauneOpGas, Nat.zero_le, decide_true, ↓reduceIte, hStack]
  simp only [decide_eq_true_eq, hGas, ↓reduceIte]

end Aurora.Lift

end
