module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lift.MachineTable.WpAndFrame
public import Aurora.Lift.MachineTable.DuplexRoundCheck
public import Aul4.Translation.RadixWalk

public section

namespace Aurora.Lift

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Umem

/-! ## 10. ISA Table 4: `ElfNativeVerify` (`parseElf64Header`, `elfNativeTable`, `SpirvSimtKernel`) -/

/-- Decode a little-endian 16-bit integer from `bytes` at `off`. -/
@[expose] def readLe16 (bytes : List UInt8) (off : Nat) : Nat :=
  (listGetD bytes off 0).toNat + (listGetD bytes (off + 1) 0).toNat * 256

/-- Decode a little-endian 64-bit integer from `bytes` at `off`. -/
@[expose] def readLe64 (bytes : List UInt8) (off : Nat) : Nat :=
  (listGetD bytes off 0).toNat +
  (listGetD bytes (off + 1) 0).toNat * (2 ^ 8) +
  (listGetD bytes (off + 2) 0).toNat * (2 ^ 16) +
  (listGetD bytes (off + 3) 0).toNat * (2 ^ 24) +
  (listGetD bytes (off + 4) 0).toNat * (2 ^ 32) +
  (listGetD bytes (off + 5) 0).toNat * (2 ^ 40) +
  (listGetD bytes (off + 6) 0).toNat * (2 ^ 48) +
  (listGetD bytes (off + 7) 0).toNat * (2 ^ 56)

/-- Parsed and validated ELF64 object/executable header with `.text` bounds metadata. -/
structure Elf64Header where
  eClass     : UInt8
  eData      : UInt8
  eMachine   : Nat     -- 62 = x86-64, 183 = AArch64, 243 = RISC-V
  eEntry     : Nat
  textOffset : Nat
  textSize   : Nat
  fileSize   : Nat
  deriving DecidableEq, Repr

/-- Indexed access keeps the section walk linear in the number of headers. -/
@[expose] def elfLE (get : Nat → UInt8) (off : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (get off).toNat + 256 * elfLE get (off + 1) n

@[expose] def textSection (get : Nat → UInt8) (size : Nat) : Option (Nat × Nat) := do
  let sh := elfLE get 40 8
  let stride := elfLE get 58 2
  let count := elfLE get 60 2
  let names := elfLE get 62 2
  guard (sh ≥ 64 && stride ≥ 64 && names > 0 && names < count && sh + stride * count ≤ size)
  let str := sh + stride * names
  let start := elfLE get (str + 24) 8
  let len := elfLE get (str + 32) 8
  guard (elfLE get (str + 4) 4 == 3 && start + len ≤ size)
  let i ← (List.range count).find? fun i =>
    let h := sh + stride * i
    let name := elfLE get h 4
    let a := start + name
    i != 0 && elfLE get (h + 4) 4 == 1 && name + 6 ≤ len &&
      get a == 46 && get (a+1) == 116 && get (a+2) == 101 &&
      get (a+3) == 120 && get (a+4) == 116 && get (a+5) == 0
  let h := sh + stride * i
  return (elfLE get (h + 24) 8, elfLE get (h + 32) 8)

/-- ELF64 little-endian, ordinary section numbering. Both table and section
bounds are checked with unbounded arithmetic before accessing their data. -/
@[expose] def parseElf64Indexed (size : Nat) (get : Nat → UInt8) : Option Elf64Header :=
  if 64 ≤ size ∧ get 0 = 0x7f ∧ get 1 = 0x45 ∧ get 2 = 0x4c ∧ get 3 = 0x46 ∧
      get 4 = 2 ∧ get 5 = 1 then
    match textSection get size with
    | none => none
    | some (off, len) =>
      if off + len ≤ size then
        some ⟨2, 1, elfLE get 18 2, elfLE get 24 8, off, len, size⟩
      else none
  else none

@[expose] def parseElf64Header (bytes : List UInt8) : Option Elf64Header :=
  let raw := bytes.toArray
  parseElf64Indexed bytes.length (fun i => raw[i]?.getD 0)

theorem parseElf64Header_sound (bytes : List UInt8) (hdr : Elf64Header)
    (hOk : parseElf64Header bytes = some hdr) :
    listGetD bytes 0 0 = 0x7f ∧ listGetD bytes 1 0 = 0x45 ∧
    listGetD bytes 2 0 = 0x4c ∧ listGetD bytes 3 0 = 0x46 ∧
    hdr.eClass = 2 ∧ hdr.eData = 1 ∧ hdr.textOffset + hdr.textSize ≤ bytes.length := by
  have hget : ∀ (xs : List UInt8) i, xs.toArray[i]?.getD 0 = listGetD xs i 0 := by
    intro xs i
    rw [List.getElem?_toArray]
    induction xs generalizing i with
    | nil => rfl
    | cons x xs ih => cases i with
      | zero => rfl
      | succ i => exact ih i
  dsimp only [parseElf64Header, parseElf64Indexed] at hOk
  split at hOk
  · rename_i hm
    obtain ⟨_, h0, h1, h2, h3, _⟩ := hm
    split at hOk
    · cases hOk
    · split at hOk
      · rename_i hb
        cases hOk
        simp only [hget] at h0 h1 h2 h3
        exact ⟨h0, h1, h2, h3, rfl, rfl, hb⟩
      · cases hOk
  · cases hOk

/-- Header at 0, program header at 64, names at 128, three section
headers (null, .shstrtab and .text). -/
@[expose] def elfFixture (sh off : Nat) (i : Nat) : UInt8 :=
  let byte := fun (n k : Nat) => UInt8.ofNat (n >>> (8*k))
  if i < 64 then
    match i with
    | 0 => 127 | 1 => 69 | 2 => 76 | 3 => 70 | 4 => 2 | 5 | 6 | 20 | 56 => 1
    | 16 => 2 | 18 => 62 | 32 | 52 | 58 => 64 | 54 => 56 | 60 => 3 | 62 => 1
    | 40 | 41 => byte sh (i - 40)
    | _ => 0
  else if 128 ≤ i && i < 145 then
    listGetD [0,46,115,104,115,116,114,116,97,98,0,46,116,101,120,116,0] (i-128) 0
  else if sh ≤ i then
    match i - sh with
    | 64 => 1 | 68 => 3 | 88 => 128 | 96 => 17
    | 128 => 11 | 132 => 1 | 136 => 6 | 152 | 153 => byte off (i-sh-152)
    | 160 => 8
    | _ => 0
  else 0

@[expose] def sampleValidElf64Bytes : List UInt8 := (List.range 352).map (elfFixture 160 152)

theorem elf64_header_parse_witness :
    (parseElf64Header sampleValidElf64Bytes).map Elf64Header.eMachine = some 62 ∧
    parseElf64Header [0x00, 0x45, 0x4c, 0x46] = none := by decide +kernel

/-- At offset 9990 only ten bytes remain. Even a single header cannot fit. -/
theorem elf64_text_bounds_regression :
    parseElf64Indexed 10000 (elfFixture 9808 999) = some ⟨2, 1, 62, 0, 999, 8, 10000⟩ ∧
    parseElf64Indexed 10000 (fun i =>
      if i = 32 then 0 else if i = 33 then 1 else elfFixture 9808 999 i) =
        some ⟨2, 1, 62, 0, 999, 8, 10000⟩ ∧
    parseElf64Indexed 10000 (elfFixture 9808 9996) = none ∧
    parseElf64Indexed 10000 (elfFixture 9990 999) = none := by decide +kernel

/-- Decoded register primitives in the native table. A vector holds four
64-bit lanes. VPCLMUL returns two full polynomial products before reduction.
The G and iota macros each occupy a single logical slot in this table. -/
inductive ElfNativeOp where
  | vpclmulqdqGf192 (dst src1 src2 : Fin 8) (imm : UInt8)
  | gf2p8affineqb (dst src mat : Fin 8) (imm : UInt8)
  | keccak4xIotaXor (dst src : Fin 8) (round : Fin 24)
  | blake3GQuarter (dst src msg : Fin 8)
  | s2nBignumAdcx (dst src : Fin 8)
  | libjadeSctXor (dst src1 src2 : Fin 8)
  | varTimeDivUnsafe (dst src1 src2 : Fin 8)
  deriving DecidableEq, Repr

inductive ElfNativeReg where
  | gpr (r : Fin 8)
  | vec (r : Fin 8) (lane : Fin 4)
  | cf
  deriving DecidableEq, Repr

inductive ElfNativeOp2 where
  | clmulLo | clmulHi
  | gfniAffine (imm : UInt8)
  | xor64
  | add32
  | xorRor32 (n : UInt32)
  | add (cin : UInt64)
  | carry (cin : UInt64)
  | varTimeDiv
  deriving DecidableEq, Repr

namespace Native

/-- Fixed 64-step carryless multiply, retaining both halves. -/
@[expose] def polyProduct (a b : UInt64) : BitVec 128 :=
  (List.range 64).foldl (fun acc i =>
    let bit := (a.toBitVec >>> i) &&& 1#64
    let mask := 0#128 - bit.setWidth 128
    acc ^^^ ((b.toBitVec.setWidth 128 <<< i) &&& mask)) 0#128

/-- GFNI row zero occupies the most significant matrix byte. The
immediate is applied independently to every byte in the input lane. -/
@[expose] def gfniLane (src mat : UInt64) (imm : UInt8) : UInt64 :=
  (List.range 8).foldl (fun out i =>
    let sh := UInt64.ofNat (8 * i)
    let x := (src >>> sh).toUInt8
    let y := (List.range 8).foldl (fun byte j =>
      let row := (mat >>> UInt64.ofNat (8 * (7 - j))).toUInt8
      let p := row &&& x
      let p := p ^^^ (p >>> 4)
      let p := p ^^^ (p >>> 2)
      byte ^^^ (((p ^^^ (p >>> 1)) &&& 1) <<< UInt8.ofNat j)) imm
    out ||| (y.toUInt64 <<< sh)) 0

/-- Keccak-f[1600] constants in the order used by `Aurora.Prelude.keccakF1600`. -/
@[expose] def roundConstant (i : Fin 24) : UInt64 :=
  let rc : Array UInt64 := #[
    0x1, 0x8082, 0x800000000000808a, 0x8000000080008000,
    0x808b, 0x80000001, 0x8000000080008081, 0x8000000000008009,
    0x8a, 0x88, 0x80008009, 0x8000000a,
    0x8000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x80000001, 0x8000000080008008]
  rc[i.val]'(show i.val < 24 from i.isLt)

@[expose] def rotXor (x y n : UInt32) : UInt32 :=
  let z := x ^^^ y
  (z >>> n) ||| (z <<< (32 - n))

@[expose] def lanes {α : Type} (d : Fin 8) (a b c e : α) : List (ElfNativeReg × α) :=
  [(.vec d 0, a), (.vec d 1, b), (.vec d 2, c), (.vec d 3, e)]

end Native

abbrev elfNativeSig : MachineSig where
  Reg        := ElfNativeReg
  Word       := UInt64
  Addr       := Nat
  Mem        := Nat → UInt64
  Op1        := Unit
  Op2        := ElfNativeOp2
  PredOp     := Unit
  LoadOp     := Unit
  StoreOp    := Unit
  regEq      := fun a b => decide (a = b)
  regEq_iff  := fun _ _ => decide_eq_true_iff
  addrEq     := fun a b => decide (a = b)
  addrEq_iff := fun _ _ => decide_eq_true_iff
  zeroWord   := 0
  addrOfWord := UInt64.toNat
  wordOfAddr := UInt64.ofNat
  evalOp1    := fun _ w => w + 4
  evalOp2    := fun op a b =>
    match op with
    | .clmulLo => UInt64.ofBitVec ((Native.polyProduct a b).setWidth 64)
    | .clmulHi => UInt64.ofBitVec (((Native.polyProduct a b) >>> 64).setWidth 64)
    | .gfniAffine imm => Native.gfniLane a b imm
    | .xor64 => a ^^^ b
    | .add32 => (a.toUInt32 + b.toUInt32).toUInt64
    | .xorRor32 n => (Native.rotXor a.toUInt32 b.toUInt32 n).toUInt64
    | .add c => a + b + c
    | .carry c => if a.toNat + b.toNat + c.toNat ≥ 2^64 then 1 else 0
    | .varTimeDiv => u64Div a b
  doitOp1    := fun _ => true
  doitOp2    := fun op => match op with
    | .varTimeDiv => false
    | _ => true
  evalPred   := fun _ a b => a != b
  doitPred   := fun _ => true
  evalLoad   := fun _ mem addr => some (mem addr, [(addr, 8)], 1)
  evalStore  := fun _ mem addr val => some (Aul4.writeMem mem addr val, [(addr, 8)], 1)

structure ElfNativeState where
  val  : elfNativeSig.Val
  code : Nat → Option ElfNativeOp

/-- Parallel destinations read the entry state, even when a destination
aliases a source. The ADCX select consumes the incoming CF on both paths. -/
@[expose] def elfNativeSem : ElfNativeOp → StepRegion elfNativeSig Unit
  | .vpclmulqdqGf192 d x y imm =>
    let a : StepTerm elfNativeSig := .reg (.vec x (if imm &&& 1 == 0 then 0 else 1))
    let b : StepTerm elfNativeSig := .reg (.vec y (if imm &&& 16 == 0 then 0 else 1))
    let c : StepTerm elfNativeSig := .reg (.vec x (if imm &&& 1 == 0 then 2 else 3))
    let e : StepTerm elfNativeSig := .reg (.vec y (if imm &&& 16 == 0 then 2 else 3))
    .commit (Native.lanes d (.bin .clmulLo a b) (.bin .clmulHi a b)
      (.bin .clmulLo c e) (.bin .clmulHi c e)) [] 1 (.jump (.un () .pc))
  | .gf2p8affineqb d x y imm =>
    let lane := fun i : Fin 4 => StepTerm.bin (Sig := elfNativeSig) (.gfniAffine imm)
      (.reg (.vec x i)) (.reg (.vec y i))
    .commit (Native.lanes d (lane 0) (lane 1) (lane 2) (lane 3)) [] 1 (.jump (.un () .pc))
  | .keccak4xIotaXor d src round =>
    let lane := fun i : Fin 4 => StepTerm.bin (Sig := elfNativeSig) .xor64
      (.reg (.vec src i)) (.const (Native.roundConstant round))
    .commit (Native.lanes d (lane 0) (lane 1) (lane 2) (lane 3)) [] 1 (.jump (.un () .pc))
  | .blake3GQuarter d src msg =>
    let lane := fun i : Fin 4 => StepTerm.reg (Sig := elfNativeSig) (.vec src i)
    let a : StepTerm elfNativeSig := .bin .add32 (.bin .add32 (lane 0) (lane 1)) (.reg (.vec msg 0))
    let e : StepTerm elfNativeSig := .bin (.xorRor32 16) (lane 3) a
    let c : StepTerm elfNativeSig := .bin .add32 (lane 2) e
    let b : StepTerm elfNativeSig := .bin (.xorRor32 12) (lane 1) c
    let a' : StepTerm elfNativeSig := .bin .add32 (.bin .add32 a b) (.reg (.vec msg 1))
    let e' : StepTerm elfNativeSig := .bin (.xorRor32 8) e a'
    let c' : StepTerm elfNativeSig := .bin .add32 c e'
    let b' : StepTerm elfNativeSig := .bin (.xorRor32 7) b c'
    .commit (Native.lanes d a' b' c' e') [] 1 (.jump (.un () .pc))
  | .s2nBignumAdcx d src =>
    let x : StepTerm elfNativeSig := .reg (.gpr d)
    let y : StepTerm elfNativeSig := .reg (.gpr src)
    let carrySelect := fun op : UInt64 → ElfNativeOp2 =>
      StepTerm.select (Sig := elfNativeSig) () (.reg .cf) (.const 0)
        (.bin (op 1) x y) (.bin (op 0) x y)
    .commit [(.gpr d, carrySelect .add), (.cf, carrySelect .carry)] [] 1 (.jump (.un () .pc))
  | .libjadeSctXor d x y =>
    .commit [(.gpr d, .bin .xor64 (.reg (.gpr x)) (.reg (.gpr y)))] [] 1 (.jump (.un () .pc))
  | .varTimeDivUnsafe d x y =>
    .commit [(.gpr d, .bin .varTimeDiv (.reg (.gpr x)) (.reg (.gpr y)))] [] 1 (.jump (.un () .pc))

/-- Independent valuation-level updates for the decoded operations.
The BLAKE3 G inputs are six 32-bit words in the low halves of six lanes.
The four Keccak operands are lane (0,0) of four independent states. -/
@[expose] def nativeUpdates (r : ElfNativeReg → UInt64) :
    ElfNativeOp → List (ElfNativeReg × UInt64)
  | .vpclmulqdqGf192 d x y imm =>
    let lo := Native.polyProduct (r (.vec x (if imm &&& 1 == 0 then 0 else 1)))
      (r (.vec y (if imm &&& 16 == 0 then 0 else 1)))
    let hi := Native.polyProduct (r (.vec x (if imm &&& 1 == 0 then 2 else 3)))
      (r (.vec y (if imm &&& 16 == 0 then 2 else 3)))
    Native.lanes d (UInt64.ofBitVec (lo.setWidth 64)) (UInt64.ofBitVec ((lo >>> 64).setWidth 64))
      (UInt64.ofBitVec (hi.setWidth 64)) (UInt64.ofBitVec ((hi >>> 64).setWidth 64))
  | .gf2p8affineqb d x y imm =>
    let f := fun i => Native.gfniLane (r (.vec x i)) (r (.vec y i)) imm
    Native.lanes d (f 0) (f 1) (f 2) (f 3)
  | .keccak4xIotaXor d src round =>
    let f := fun i => (Aurora.Prelude.iotaS
      { Aurora.Prelude.zeroKState with a00 := r (.vec src i) } (Native.roundConstant round)).a00
    Native.lanes d (f 0) (f 1) (f 2) (f 3)
  | .blake3GQuarter d src msg =>
    let x := fun i => (r (.vec src i)).toUInt32
    let a := x 0 + x 1 + (r (.vec msg 0)).toUInt32
    let e := Native.rotXor (x 3) a 16
    let c := x 2 + e
    let b := Native.rotXor (x 1) c 12
    let a' := a + b + (r (.vec msg 1)).toUInt32
    let e' := Native.rotXor e a' 8
    let c' := c + e'
    let b' := Native.rotXor b c' 7
    Native.lanes d a'.toUInt64 b'.toUInt64 c'.toUInt64 e'.toUInt64
  | .s2nBignumAdcx d src =>
    let a := r (.gpr d)
    let b := r (.gpr src)
    let cf : UInt64 → UInt64 := fun c => if a.toNat + b.toNat + c.toNat ≥ 2^64 then 1 else 0
    [(.gpr d, if r .cf != 0 then a + b + 1 else a + b + 0),
     (.cf, if r .cf != 0 then cf 1 else cf 0)]
  | .libjadeSctXor d x y => [(.gpr d, r (.gpr x) ^^^ r (.gpr y))]
  | .varTimeDivUnsafe d x y => [(.gpr d, u64Div (r (.gpr x)) (r (.gpr y)))]

@[expose] def elfNativeRefStep (s : ElfNativeState) : IsaStepOutcome ElfNativeState Unit :=
  match s.code s.val.pc with
  | none => .fault 99
  | some op =>
    if decide (1 ≤ s.val.meter) then
      .next { s with val :=
        { pc := (UInt64.ofNat s.val.pc + 4).toNat
          regs := updateRegs elfNativeSig s.val.regs (nativeUpdates s.val.regs op)
          mem := s.val.mem
          meter := s.val.meter - 1 } }
    else .fault faultOutOfMeter

abbrev elfNativeMachine : Machine where
  State  := ElfNativeState
  Op     := ElfNativeOp
  EnvReq := Unit
  fetch  := fun s => s.code s.val.pc
  step   := elfNativeRefStep

@[expose] def elfNativeTable : Table elfNativeMachine elfNativeSig where
  enc := fun s => s.val
  sem := elfNativeSem
  sound := by
    intro s op hFetch
    change s.code s.val.pc = some op at hFetch
    change (elfNativeRefStep s).mapState (fun st => st.val) = (evalStepRegion (elfNativeSem op) s.val).1
    unfold elfNativeRefStep
    rw [hFetch]
    cases op <;>
      dsimp only [elfNativeSem, evalStepRegion, evalStepRegionAux, evalCommitStores,
        Nat.zero_add, Nat.add_zero, Native.lanes, List.map, evalTerm, elfNativeSig] <;>
      cases hm : decide (1 ≤ s.val.meter) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, IsaStepOutcome.mapState, nativeUpdates,
        Native.lanes, UInt32.toUInt32_toUInt64, Aurora.Prelude.iotaS] <;> rfl

private theorem native_commit_obs (v : elfNativeSig.Val)
    (writes : List (ElfNativeReg × StepTerm elfNativeSig)) :
    (evalStepRegion (Sig := elfNativeSig) (EnvReq := Unit)
      (.commit writes [] 1 (.jump (.un () .pc))) v).2 =
      { IsaStepObs.silent v.pc with isDoitSafe := writes.all (fun p => termDoitSafe p.2) } := by
  have ht : termDoitSafe (Sig := elfNativeSig) (.un () .pc) = true := rfl
  dsimp only [evalStepRegion, evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero]
  cases hm : decide (1 ≤ v.meter) <;>
    simp only [↓reduceIte, Bool.false_eq_true, ht, Bool.true_and, Bool.and_true] <;> rfl

/-- Two runs agree on the complete observation including PC, access direction
and charged cycles for every register bank and memory. The safety bit also
rejects division. These are logical slot costs, not host timing measurements. -/
theorem elfNative_crown_jewels_ct_safe (op : ElfNativeOp) (pc : Nat)
    (regs₁ regs₂ : ElfNativeReg → UInt64) (mem₁ mem₂ : Nat → UInt64) (meter : Nat) :
    let obs := fun r m => (evalStepRegion (elfNativeTable.sem op)
      { pc := pc, regs := r, mem := m, meter := meter }).2
    obs regs₁ mem₁ = obs regs₂ mem₂ ∧
    obs regs₁ mem₁ = { IsaStepObs.silent pc with
      isDoitSafe := match op with | .varTimeDivUnsafe _ _ _ => false | _ => true } := by
  cases op <;>
    dsimp only [elfNativeTable, elfNativeSem] <;>
    rw [native_commit_obs, native_commit_obs] <;>
    exact ⟨rfl, rfl⟩

/-- Test a destination that aliases both inputs. The second ADCX consumes
the previous carry and clears CF. -/
theorem elfNative_adcx_carry_chain :
    let start : elfNativeSig.Val :=
      { pc := 0, regs := fun r => if r = .cf then 1 else if r = .gpr 0 then 0xffffffffffffffff else 0,
        mem := fun _ => 0, meter := 2 }
    ∃ mid last,
      (evalStepRegion (elfNativeSem (.s2nBignumAdcx 0 0)) start).1 = .next mid ∧
      mid.regs (.gpr 0) = 0xffffffffffffffff ∧ mid.regs .cf = 1 ∧
      (evalStepRegion (elfNativeSem (.s2nBignumAdcx 1 2)) mid).1 = .next last ∧
      last.regs (.gpr 1) = 1 ∧ last.regs .cf = 0 :=
  ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Iota round 1 broadcasts 0x8082 to all four independent lane-zero words.
G exercises all four modular additions and both message words. -/
theorem elfNative_vector_regressions :
    let r : ElfNativeReg → UInt64 := fun reg =>
      match reg with
      | .vec i j => UInt64.ofNat (4 * i.val + j.val + 1)
      | _ => 0
    nativeUpdates r (.keccak4xIotaXor 0 0 1) = Native.lanes 0 0x8083 0x8080 0x8081 0x8086 ∧
    nativeUpdates r (.blake3GQuarter 0 0 1) = Native.lanes 0 0x1000ce 0x879c3839 0xce0c1c03 0xce001c00 ∧
    Native.gfniLane 0x0123456789abcdef 0x0102040810204080 0x55 = 0x54761032dcfe98ba ∧
    Native.polyProduct 0x8000000000000000 2 = 0x10000000000000000#128 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Aurora.Lift

end
