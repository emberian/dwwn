module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Link.SemanticType.Core
public import Aurora.Mounts.VerifiedElfMount.X86Codec

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

public section

namespace Aurora.Mounts.VerifiedElfMount

open Aurora.Core Aurora.Lift Aurora.Link

/-- Check the entire eight-byte range in unbounded arithmetic. -/
@[expose] def stackOk (sp : UInt64) : Bool :=
  decide (sp.toNat + 8 ≤ 2^48)

@[expose] def pushOk (sp : UInt64) : Bool :=
  decide (8 ≤ sp.toNat ∧ sp.toNat < 2^48)

/-- Validate before truncation. A signed displacement must not wrap at either end. -/
@[expose] def addressOk (base : UInt64) (d : Int32) : Bool :=
  let a := Int.ofNat base.toNat + d.toInt
  decide (0 ≤ a ∧ a + 8 ≤ 2^48)

@[expose] def effectiveAddr (base : UInt64) (d : Int32) : UInt64 :=
  UInt64.ofNat ((Int.ofNat base.toNat + d.toInt) % 2^64).toNat

theorem stackOk_bounds (sp : UInt64) (h : stackOk sp = true) :
    sp.toNat < 2^48 ∧ sp.toNat + 8 ≤ 2^48 := by
  have b := of_decide_eq_true (show decide (sp.toNat + 8 ≤ 2^48) = true from h)
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) b, b⟩

/-- Independent wrapping 16-bit lanes. A carry cannot enter a neighbouring coefficient. -/
@[expose] def packedWord16 (sub : Bool) (a b : UInt64) : UInt64 :=
  let lane := fun (k : UInt64) =>
    let x := (a >>> k).toUInt16
    let y := (b >>> k).toUInt16
    (if sub then x - y else x + y).toUInt64 <<< k
  lane 0 ||| lane 16 ||| lane 32 ||| lane 48

/-- The high half is signed (VPMULHW), the low half agrees for both signs. -/
@[expose] def packedMul16 (hi : Bool) (a b : UInt64) : UInt64 :=
  let lane := fun (k : UInt64) =>
    let x := (a >>> k).toUInt16.toInt16.toInt
    let y := (b >>> k).toUInt16.toInt16.toInt
    let product := if hi then (x * y) / 65536 else x * y
    (UInt16.ofNat (product % 65536).toNat).toUInt64 <<< k
  lane 0 ||| lane 16 ||| lane 32 ||| lane 48

/-- Concrete `Aurora.Lift.MachineSig` for real byte-decoded x86-64 ELF64 `.text` execution. -/
abbrev x86ElfSig : MachineSig where
  Reg        := X86ElfReg
  Word       := UInt64
  Addr       := Nat
  Mem        := UInt64 → UInt8
  Op1        := X86Op1
  Op2        := X86Op2
  PredOp     := X86PredOp
  LoadOp     := Unit
  StoreOp    := Unit
  regEq      := fun a b => decide (a = b)
  regEq_iff  := fun _ _ => decide_eq_true_iff
  addrEq     := fun a b => decide (a = b)
  addrEq_iff := fun _ _ => decide_eq_true_iff
  zeroWord   := 0
  addrOfWord := UInt64.toNat
  wordOfAddr := UInt64.ofNat
  evalOp1    := fun op w =>
    match op with
    | .stack => if stackOk w then 1 else 0
    | .push => if pushOk w then 1 else 0
    | .address d => if addressOk w d then 1 else 0
    | .addr d => effectiveAddr w d
    | .vshr cnt    => vshr64 cnt w
    | .vshl cnt    => vshl64 cnt w
    | .gprShr cnt  => w >>> UInt64.ofNat (cnt % 64)
    | .gprShl cnt  => w <<< UInt64.ofNat (cnt % 64)
    | .shrdqHi imm => shrdqHi64 imm w
    | .shldqLo imm => shldqLo64 imm w
    | .dec64       => w - 1
    | .decOverflow => if w == 0x8000000000000000 then 1 else 0
    | .shiftedOut left k => if shiftCarry left k w then 1 else 0
    | .shiftOf left k => if shiftOverflow left k w then 1 else 0
    | .isZero64    => if w == 0 then 1 else 0
  evalOp2    := fun op a b =>
    match op with
    | .clmulLo     => clmulLo64 a b
    | .clmulHi     => clmulHi64 a b
    | .shrdqLo imm => shrdqLo64 imm a b
    | .shldqHi imm => shldqHi64 imm a b
    | .mulLo       => mulLo64 a b
    | .mulHi       => mulHi64 a b
    | .add0        => a + b
    | .add1        => a + b + 1
    | .add0Carry   => addCarryBit a b 0
    | .add1Carry   => addCarryBit a b 1
    | .sub0        => a - b
    | .sub1        => a - b - 1
    | .sub0Borrow  => subBorrowBit a b 0
    | .sub1Borrow  => subBorrowBit a b 1
    | .mul16 hi => packedMul16 hi a b
    | .packed16 sub => packedWord16 sub a b
    | .andnot64    => (~~~a) &&& b
    | .xor64       => a ^^^ b
    | .and64       => a &&& b
    | .overflow sub c =>
      let ov := if sub then subOverflow a b (if c then a - b - 1 else a - b)
                else addOverflow a b (if c then a + b + 1 else a + b)
      if ov then 1 else 0
    | .divHigh => UInt64.ofNat (a.toNat * 2^64 / b.toNat)
    | .remHigh => UInt64.ofNat (a.toNat * 2^64 % b.toNat)
    | .divU64 => UInt64.ofNat (a.toNat / b.toNat)
    | .remU64 => UInt64.ofNat (a.toNat % b.toNat)
  doitOp1    := fun _ => true
  doitOp2    := fun op =>
    match op with
    | .divU64 | .remU64 | .divHigh | .remHigh => false
    | _ => true
  evalPred   := fun op a b => match op with
    | .isNonZero => a != 0
    | .divFault | .geU => decide (b.toNat ≤ a.toNat)
  doitPred   := fun op => match op with
    | .divFault => false
    | _ => true
  evalLoad   := fun _ mem addr => some (readMem64 mem (UInt64.ofNat addr), [(addr, 8)], 0)
  evalStore  := fun _ mem addr val => some (writeMem64 mem (UInt64.ofNat addr) val, [(addr, 8)], 0)

abbrev YmmLane := Fin 4

@[expose] def Ymm256.get (v : Ymm256) : YmmLane → UInt64
  | 0 => v.w0 | 1 => v.w1 | 2 => v.w2 | 3 => v.w3

@[expose] def encodeX86State (s : X86MachineState) : x86ElfSig.Val where
  pc    := s.rip
  regs  := fun r =>
    match r with
    | .gpr i        => s.gpr i
    | .ymmLane i l  => (s.ymm i).get l
    | .flagCf       => if s.cf then 1 else 0
    | .flagOf       => if s.ofFlag then 1 else 0
    | .flagZf       => if s.zf then 1 else 0
    | .flagHalted   => if s.halted then 1 else 0
  mem   := s.mem
  meter := s.meter

/-- All 64 `ymm0..ymm15` 64-bit lane registers (for `VZEROALL` and `CallingConv.scratchZero`). -/
@[expose] def allYmmLaneRegs : List X86ElfReg :=
  (List.finRange 16).flatMap (fun i => (List.finRange 4).map (fun (l : YmmLane) => .ymmLane i l))

/-- Zero-write list clearing upper lanes `[255:128]` of `ymm0..ymm15` (`VZEROUPPER`). -/
@[expose] def vzeroupperWrites : List (X86ElfReg × StepTerm x86ElfSig) :=
  ((List.finRange 16).flatMap fun i => [X86ElfReg.ymmLane i 2, .ymmLane i 3]).map
    fun r => (r, .const 0)

/-- Zero-write list clearing all 64 lanes of `ymm0..ymm15` (`VZEROALL`). -/
@[expose] def vzeroallWrites : List (X86ElfReg × StepTerm x86ElfSig) :=
  allYmmLaneRegs.map (fun r => (r, .const 0))

/-- Next-PC term `pc + len` (exact 64-bit wrapping RIP arithmetic). -/
@[expose] def nextRipTerm (len : Nat) : StepTerm x86ElfSig :=
  .bin .add0 .pc (.const (UInt64.ofNat len))

abbrev XTerm := StepTerm x86ElfSig
abbrev XRegion := StepRegion x86ElfSig Unit

@[expose] def checkedMem (pred : X86Op1) (base : X86Reg) (body : XRegion) : XRegion :=
  .gammaMux (.cmp .isNonZero (.un pred (.reg (.gpr base))) (.const 0)) body
    (.commit [] [] 1 (.fault faultMemAccess))

@[expose] def adxRegion (d src : X86Reg) (flag : X86ElfReg) (len : Nat) : XRegion :=
  let select := fun (one zero : X86Op2) => StepTerm.select (Sig := x86ElfSig) .isNonZero (.reg flag) (.const 0)
    (.bin one (.reg (.gpr d)) (.reg (.gpr src))) (.bin zero (.reg (.gpr d)) (.reg (.gpr src)))
  .commit [(.gpr d, select .add1 .add0), (flag, select .add1Carry .add0Carry)] [] 1 (.jump (nextRipTerm len))

@[expose] def aluRegion (d : X86Reg) (b : XTerm) (sub carry : Bool) (len : Nat) : XRegion :=
  let select := fun (one zero : X86Op2) =>
    let off := StepTerm.bin (Sig := x86ElfSig) zero (.reg (.gpr d)) b
    if carry then StepTerm.select (Sig := x86ElfSig) .isNonZero (.reg .flagCf) (.const 0) (.bin one (.reg (.gpr d)) b) off
    else off
  let res := if sub then select .sub1 .sub0 else select .add1 .add0
  let cf := if sub then select .sub1Borrow .sub0Borrow else select .add1Carry .add0Carry
  .commit [(.gpr d, res), (.flagCf, cf), (.flagOf, select (.overflow sub true) (.overflow sub false)),
    (.flagZf, .un .isZero64 res)] [] 1 (.jump (nextRipTerm len))

/-- VEX binary operations read both source banks before committing any lane. -/
@[expose] def packedRegion (op : X86Op2) (is256 : Bool) (d s1 s2 : X86Reg) (len : Nat) : XRegion :=
    .commit
      [(.ymmLane d 0, .bin op (.reg (.ymmLane s1 0)) (.reg (.ymmLane s2 0))),
       (.ymmLane d 1, .bin op (.reg (.ymmLane s1 1)) (.reg (.ymmLane s2 1))),
       (.ymmLane d 2, if is256 then .bin op (.reg (.ymmLane s1 2)) (.reg (.ymmLane s2 2)) else .const 0),
       (.ymmLane d 3, if is256 then .bin op (.reg (.ymmLane s1 3)) (.reg (.ymmLane s2 3)) else .const 0)]
      [] 1 (.jump (nextRipTerm len))

@[expose] def x86InstrSem : (X86Instr × Nat) → StepRegion x86ElfSig Unit
  | (.vmovqGprToXmm d s, len) =>
    .commit
      [(.ymmLane d 0, .reg (.gpr s)), (.ymmLane d 1, .const 0),
       (.ymmLane d 2, .const 0), (.ymmLane d 3, .const 0)]
      [] 1 (.jump (nextRipTerm len))
  | (.vmovqXmmToGpr d s, len) =>
    .commit [(.gpr d, .reg (.ymmLane s 0))] [] 1 (.jump (nextRipTerm len))
  | (.pclmulqdq d src imm, len) =>
    let x : XTerm :=
      if (imm.toNat % 2) == 0 then .reg (.ymmLane d 0) else .reg (.ymmLane d 1)
    let y : XTerm :=
      if (imm.toNat / 16 % 2) == 0 then .reg (.ymmLane src 0) else .reg (.ymmLane src 1)
    .commit [(.ymmLane d 0, .bin .clmulLo x y), (.ymmLane d 1, .bin .clmulHi x y),
      (.ymmLane d 2, .reg (.ymmLane d 2)), (.ymmLane d 3, .reg (.ymmLane d 3))]
      [] 1 (.jump (nextRipTerm len))
  | (.vpclmulqdq is256 d s1 s2 imm8, len) =>
    let lo1 : XTerm :=
      if (imm8.toNat % 2) == 0 then .reg (.ymmLane s1 0) else .reg (.ymmLane s1 1)
    let lo2 : XTerm :=
      if (imm8.toNat / 16 % 2) == 0 then .reg (.ymmLane s2 0) else .reg (.ymmLane s2 1)
    let hi1 : XTerm :=
      if (imm8.toNat % 2) == 0 then .reg (.ymmLane s1 2) else .reg (.ymmLane s1 3)
    let hi2 : XTerm :=
      if (imm8.toNat / 16 % 2) == 0 then .reg (.ymmLane s2 2) else .reg (.ymmLane s2 3)
    .commit
      [(.ymmLane d 0, .bin .clmulLo lo1 lo2),
       (.ymmLane d 1, .bin .clmulHi lo1 lo2),
       (.ymmLane d 2, if is256 then .bin .clmulLo hi1 hi2 else .const 0),
       (.ymmLane d 3, if is256 then .bin .clmulHi hi1 hi2 else .const 0)]
      [] 1 (.jump (nextRipTerm len))
  | (.lfence, len) => .commit [] [] 1 (.jump (nextRipTerm len))
  | (.vpmullw w d a b, len) => packedRegion (.mul16 false) w d a b len
  | (.vpmulhw w d a b, len) => packedRegion (.mul16 true) w d a b len
  | (.vpaddw w d a b, len) => packedRegion (.packed16 false) w d a b len
  | (.vpsubw w d a b, len) => packedRegion (.packed16 true) w d a b len
  | (.vpandn w d a b, len) => packedRegion .andnot64 w d a b len
  | (.vpxor w d a b, len) => packedRegion .xor64 w d a b len
  | (.vpsrlq is256 d s imm8, len) =>
    let c := imm8.toNat
    .commit
      [(.ymmLane d 0, .un (.vshr c) (.reg (.ymmLane s 0))),
       (.ymmLane d 1, .un (.vshr c) (.reg (.ymmLane s 1))),
       (.ymmLane d 2, if is256 then .un (.vshr c) (.reg (.ymmLane s 2)) else .const 0),
       (.ymmLane d 3, if is256 then .un (.vshr c) (.reg (.ymmLane s 3)) else .const 0)]
      [] 1 (.jump (nextRipTerm len))
  | (.vpsllq is256 d s imm8, len) =>
    let c := imm8.toNat
    .commit
      [(.ymmLane d 0, .un (.vshl c) (.reg (.ymmLane s 0))),
       (.ymmLane d 1, .un (.vshl c) (.reg (.ymmLane s 1))),
       (.ymmLane d 2, if is256 then .un (.vshl c) (.reg (.ymmLane s 2)) else .const 0),
       (.ymmLane d 3, if is256 then .un (.vshl c) (.reg (.ymmLane s 3)) else .const 0)]
      [] 1 (.jump (nextRipTerm len))
  | (.vpsrldq is256 d s imm8, len) =>
    let c := imm8.toNat
    .commit
      [(.ymmLane d 0, .bin (.shrdqLo c) (.reg (.ymmLane s 0)) (.reg (.ymmLane s 1))),
       (.ymmLane d 1, .un (.shrdqHi c) (.reg (.ymmLane s 1))),
       (.ymmLane d 2, if is256 then .bin (.shrdqLo c) (.reg (.ymmLane s 2)) (.reg (.ymmLane s 3)) else .const 0),
       (.ymmLane d 3, if is256 then .un (.shrdqHi c) (.reg (.ymmLane s 3)) else .const 0)]
      [] 1 (.jump (nextRipTerm len))
  | (.vpslldq is256 d s imm8, len) =>
    let c := imm8.toNat
    .commit
      [(.ymmLane d 0, .un (.shldqLo c) (.reg (.ymmLane s 0))),
       (.ymmLane d 1, .bin (.shldqHi c) (.reg (.ymmLane s 0)) (.reg (.ymmLane s 1))),
       (.ymmLane d 2, if is256 then .un (.shldqLo c) (.reg (.ymmLane s 2)) else .const 0),
       (.ymmLane d 3, if is256 then .bin (.shldqHi c) (.reg (.ymmLane s 2)) (.reg (.ymmLane s 3)) else .const 0)]
      [] 1 (.jump (nextRipTerm len))
  | (.vzeroupper, len) =>
    .commit vzeroupperWrites [] 1 (.jump (nextRipTerm len))
  | (.vzeroall, len) =>
    .commit vzeroallWrites [] 1 (.jump (nextRipTerm len))
  | (.mulx hiDst loDst src, len) =>
    .commit
      [(.gpr hiDst, .bin .mulHi (.reg (.gpr 2)) (.reg (.gpr src))),
       (.gpr loDst, .bin .mulLo (.reg (.gpr 2)) (.reg (.gpr src)))]
      [] 1 (.jump (nextRipTerm len))
  | (.adcx d s, len) => adxRegion d s .flagCf len
  | (.adox d s, len) => adxRegion d s .flagOf len
  | (.movRR d s, len) =>
    .commit [(.gpr d, .reg (.gpr s))] [] 1 (.jump (nextRipTerm len))
  | (.movImm64 d imm, len) =>
    .commit [(.gpr d, .const imm)] [] 1 (.jump (nextRipTerm len))
  | (.xorRR d s, len) =>
    let res : XTerm := .bin .xor64 (.reg (.gpr d)) (.reg (.gpr s))
    .commit
      [(.gpr d, res), (.flagCf, .const 0), (.flagOf, .const 0), (.flagZf, .un .isZero64 res)]
      [] 1 (.jump (nextRipTerm len))
  | (.addImm8 d v, len) => aluRegion d (.const v) false false len
  | (.addRR d s, len) => aluRegion d (.reg (.gpr s)) false false len
  | (.adcRR d s, len) => aluRegion d (.reg (.gpr s)) false true len
  | (.adcImm8 d v, len) => aluRegion d (.const v) false true len
  | (.subRR d s, len) => aluRegion d (.reg (.gpr s)) true false len
  | (.sbbRR d s, len) => aluRegion d (.reg (.gpr s)) true true len
  | (.sbbImm8 d v, len) => aluRegion d (.const v) true true len
  | (.andRR d s, len) =>
    let res : XTerm := .bin .and64 (.reg (.gpr d)) (.reg (.gpr s))
    .commit
      [(.gpr d, res), (.flagCf, .const 0), (.flagOf, .const 0), (.flagZf, .un .isZero64 res)]
      [] 1 (.jump (nextRipTerm len))
  | (.shrImm8 d imm8, len) =>
    let k := imm8.toNat % 64
    let a : XTerm := .reg (.gpr d)
    let res : XTerm := .un (.gprShr imm8.toNat) a
    let writes : List (X86ElfReg × StepTerm x86ElfSig) :=
      if k = 0 then [] else
        [(.gpr d, res), (.flagCf, .un (.shiftedOut false k) a),
         (.flagOf, .un (.shiftOf false k) a), (.flagZf, .un .isZero64 res)]
    .commit writes [] 1 (.jump (nextRipTerm len))
  | (.shlImm8 d imm8, len) =>
    let k := imm8.toNat % 64
    let a : XTerm := .reg (.gpr d)
    let res : XTerm := .un (.gprShl imm8.toNat) a
    let writes : List (X86ElfReg × StepTerm x86ElfSig) :=
      if k = 0 then [] else
        [(.gpr d, res), (.flagCf, .un (.shiftedOut true k) a),
         (.flagOf, .un (.shiftOf true k) a), (.flagZf, .un .isZero64 res)]
    .commit writes [] 1 (.jump (nextRipTerm len))
  | (.testRR r1 r2, len) =>
    let res : XTerm := .bin .and64 (.reg (.gpr r1)) (.reg (.gpr r2))
    .commit
      [(.flagCf, .const 0), (.flagOf, .const 0), (.flagZf, .un .isZero64 res)]
      [] 1 (.jump (nextRipTerm len))
  | (.cmovb d s, len) =>
    let chosen : XTerm :=
      .select .isNonZero (.reg .flagCf) (.const 0) (.reg (.gpr s)) (.reg (.gpr d))
    .commit [(.gpr d, chosen)] [] 1 (.jump (nextRipTerm len))
  | (.cmovae d s, len) =>
    let chosen : XTerm :=
      .select .isNonZero (.reg .flagCf) (.const 0) (.reg (.gpr d)) (.reg (.gpr s))
    .commit [(.gpr d, chosen)] [] 1 (.jump (nextRipTerm len))
  | (.decR d, len) =>
    let res : XTerm := .un .dec64 (.reg (.gpr d))
    .commit [(.gpr d, res), (.flagOf, .un .decOverflow (.reg (.gpr d))),
      (.flagZf, .un .isZero64 res)] [] 1 (.jump (nextRipTerm len))
  | (.jnzRel8 rel8, len) =>
    let fall : XTerm := nextRipTerm len
    let tgt : XTerm := .bin .add0 fall (.const (signExt8ToU64 rel8))
    .commit [] [] 1 (.jump (.select .isNonZero (.reg .flagZf) (.const 0) fall tgt))
  | (.jzRel8 rel8, len) =>
    let fall : XTerm := nextRipTerm len
    let tgt : XTerm := .bin .add0 fall (.const (signExt8ToU64 rel8))
    .commit [] [] 1 (.jump (.select .isNonZero (.reg .flagZf) (.const 0) tgt fall))
  | (.lea d base disp, len) =>
    .commit [(.gpr d, .un (.addr disp) (.reg (.gpr base)))] [] 1 (.jump (nextRipTerm len))
  | (.load d base disp, len) =>
    checkedMem (.address disp) base <| .letLoad .neg () (.un (.addr disp) (.reg (.gpr base)))
      (.commit [(.gpr d, .bvar 0)] [] 1 (.jump (nextRipTerm len)))
  | (.store src base disp, len) =>
    checkedMem (.address disp) base <| .commit []
      [((), .un (.addr disp) (.reg (.gpr base)), .reg (.gpr src))] 1 (.jump (nextRipTerm len))
  | (.push src, len) =>
    let sp : XTerm := .bin .sub0 (.reg (.gpr 4)) (.const 8)
    checkedMem .push 4 <| .commit [(.gpr 4, sp)] [((), sp, .reg (.gpr src))] 1 (.jump (nextRipTerm len))
  | (.pop d, len) =>
    checkedMem .stack 4 <| .letLoad .neg () (.reg (.gpr 4))
      (.commit [(.gpr d, .bvar 0), (.gpr 4, .bin .add0 (.reg (.gpr 4)) (.const 8))]
        [] 1 (.jump (nextRipTerm len)))
  | (.ret, _) =>
    checkedMem .stack 4 <| .letLoad .neg () (.reg (.gpr 4))
      (.commit [(.gpr 4, .bin .add0 (.reg (.gpr 4)) (.const 8)), (.flagHalted, .const 1)]
        [] 1 (.jump (.bvar 0)))
  | (.divR src, len) =>
    let hi : XTerm := .reg (.gpr 2)
    let lo : XTerm := .reg (.gpr 0)
    let d : XTerm := .reg (.gpr src)
    let q : XTerm := .bin .add0 (.bin .divHigh hi d) (.bin .divU64 lo d)
    let rh : XTerm := .bin .remHigh hi d
    let rl : XTerm := .bin .remU64 lo d
    let gap : XTerm := .bin .sub0 d rh
    .gammaMux (.cmp .divFault hi d) (.commit [] [] 1 (.fault faultDivideError))
      (.commit [(.gpr 0, .select .geU rl gap (.bin .add0 q (.const 1)) q),
                (.gpr 2, .select .geU rl gap (.bin .sub0 rl gap) (.bin .add0 rh rl))]
        [] 1 (.jump (nextRipTerm len)))

@[expose] def adcWord (a b : UInt64) (c : Bool) : UInt64 × Bool :=
  (if c then a + b + 1 else a + b,
   if c then decide (a.toNat + b.toNat + 1 ≥ 18446744073709551616) else decide (a.toNat + b.toNat ≥ 18446744073709551616))

@[expose] def sbbWord (a b : UInt64) (c : Bool) : UInt64 × Bool :=
  (if c then a - b - 1 else a - b,
   if c then decide (a.toNat < b.toNat + 1) else decide (a.toNat < b.toNat))

/-- Normalize the zero idiom without reducing either symbolic operand. -/
@[expose] def xorGpr (g : Fin 16 → UInt64) (d src : Fin 16) : UInt64 :=
  if d == src then 0 else g d ^^^ g src

private theorem xorGpr_eq (g : Fin 16 → UInt64) (d src : Fin 16) :
    xorGpr g d src = g d ^^^ g src := by
  unfold xorGpr
  split
  · rename_i h
    rw [eq_of_beq h]
    exact UInt64.toBitVec_inj.mp BitVec.xor_self.symm
  · rfl

/-- Architectural 1-step operational semantics of `X86MachineState` for one decoded `(ins, len)`. -/
@[expose] def stepX86State (s : X86MachineState) (ins : X86Instr) (len : Nat) :
    IsaStepOutcome X86MachineState Unit :=
  if decide (1 ≤ s.meter) then
    let nextRip : Nat := (UInt64.ofNat s.rip + UInt64.ofNat len).toNat
    let meter' : Nat := s.meter - 1
    let add := fun (d : X86Reg) (b : UInt64) (c : Bool) =>
      let w := adcWord (s.gpr d) b c
      IsaStepOutcome.next (EnvReq := Unit)
        { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d w.1,
                 cf := w.2, ofFlag := addOverflow (s.gpr d) b w.1, zf := w.1 == 0 }
    let sub := fun (d : X86Reg) (b : UInt64) (c : Bool) =>
      let w := sbbWord (s.gpr d) b c
      IsaStepOutcome.next (EnvReq := Unit)
        { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d w.1,
                 cf := w.2, ofFlag := subOverflow (s.gpr d) b w.1, zf := w.1 == 0 }
    let packed := fun (f : UInt64 → UInt64 → UInt64) (is256 : Bool) (d s1 s2 : X86Reg) =>
      let v1 := s.ymm s1
      let v2 := s.ymm s2
      let res : Ymm256 :=
        ⟨f v1.w0 v2.w0, f v1.w1 v2.w1,
         if is256 then f v1.w2 v2.w2 else 0,
         if is256 then f v1.w3 v2.w3 else 0⟩
      IsaStepOutcome.next (EnvReq := Unit) { s with rip := nextRip, meter := meter', ymm := setFin16 s.ymm d res }
    match ins with
    | .vmovqGprToXmm d src =>
      .next { s with rip := nextRip, meter := meter',
                     ymm := setFin16 s.ymm d ⟨s.gpr src, 0, 0, 0⟩ }
    | .vmovqXmmToGpr d src =>
      .next { s with rip := nextRip, meter := meter',
                     gpr := setFin16 s.gpr d (s.ymm src).w0 }
    | .pclmulqdq d src imm =>
      let old := s.ymm d
      let x := if (imm.toNat % 2) == 0 then old.w0 else old.w1
      let y := if (imm.toNat / 16 % 2) == 0 then (s.ymm src).w0 else (s.ymm src).w1
      let out := { old with w0 := clmulLo64 x y, w1 := clmulHi64 x y }
      .next { s with rip := nextRip, meter := meter', ymm := setFin16 s.ymm d out }
    | .vpclmulqdq is256 d s1 s2 imm8 =>
      let v1 := s.ymm s1
      let v2 := s.ymm s2
      let lo1 := if (imm8.toNat % 2) == 0 then v1.w0 else v1.w1
      let lo2 := if (imm8.toNat / 16 % 2) == 0 then v2.w0 else v2.w1
      let hi1 := if (imm8.toNat % 2) == 0 then v1.w2 else v1.w3
      let hi2 := if (imm8.toNat / 16 % 2) == 0 then v2.w2 else v2.w3
      let res : Ymm256 :=
        ⟨clmulLo64 lo1 lo2, clmulHi64 lo1 lo2,
         if is256 then clmulLo64 hi1 hi2 else 0,
         if is256 then clmulHi64 hi1 hi2 else 0⟩
      .next { s with rip := nextRip, meter := meter', ymm := setFin16 s.ymm d res }
    | .lfence => .next { s with rip := nextRip, meter := meter' }
    | .vpmullw w d a b => packed (packedMul16 false) w d a b
    | .vpmulhw w d a b => packed (packedMul16 true) w d a b
    | .vpaddw w d a b => packed (packedWord16 false) w d a b
    | .vpsubw w d a b => packed (packedWord16 true) w d a b
    | .vpandn w d a b => packed (fun a b => (~~~a) &&& b) w d a b
    | .vpxor w d a b => packed (· ^^^ ·) w d a b
    | .vpsrlq is256 d src imm8 =>
      let v := s.ymm src
      let c := imm8.toNat
      let res : Ymm256 :=
        ⟨vshr64 c v.w0, vshr64 c v.w1,
         if is256 then vshr64 c v.w2 else 0,
         if is256 then vshr64 c v.w3 else 0⟩
      .next { s with rip := nextRip, meter := meter', ymm := setFin16 s.ymm d res }
    | .vpsllq is256 d src imm8 =>
      let v := s.ymm src
      let c := imm8.toNat
      let res : Ymm256 :=
        ⟨vshl64 c v.w0, vshl64 c v.w1,
         if is256 then vshl64 c v.w2 else 0,
         if is256 then vshl64 c v.w3 else 0⟩
      .next { s with rip := nextRip, meter := meter', ymm := setFin16 s.ymm d res }
    | .vpsrldq is256 d src imm8 =>
      let v := s.ymm src
      let c := imm8.toNat
      let res : Ymm256 :=
        ⟨shrdqLo64 c v.w0 v.w1, shrdqHi64 c v.w1,
         if is256 then shrdqLo64 c v.w2 v.w3 else 0,
         if is256 then shrdqHi64 c v.w3 else 0⟩
      .next { s with rip := nextRip, meter := meter', ymm := setFin16 s.ymm d res }
    | .vpslldq is256 d src imm8 =>
      let v := s.ymm src
      let c := imm8.toNat
      let res : Ymm256 :=
        ⟨shldqLo64 c v.w0, shldqHi64 c v.w0 v.w1,
         if is256 then shldqLo64 c v.w2 else 0,
         if is256 then shldqHi64 c v.w2 v.w3 else 0⟩
      .next { s with rip := nextRip, meter := meter', ymm := setFin16 s.ymm d res }
    | .vzeroupper =>
      .next { s with rip := nextRip, meter := meter',
                     ymm := fun i => ⟨(s.ymm i).w0, (s.ymm i).w1, 0, 0⟩ }
    | .vzeroall =>
      .next { s with rip := nextRip, meter := meter',
                     ymm := fun _ => Ymm256.zero }
    | .mulx hiDst loDst src =>
      let lo := mulLo64 (s.gpr 2) (s.gpr src)
      let hi := mulHi64 (s.gpr 2) (s.gpr src)
      let gpr' := setFin16 (setFin16 s.gpr loDst lo) hiDst hi
      .next { s with rip := nextRip, meter := meter', gpr := gpr' }
    | .adcx d src =>
      let w := adcWord (s.gpr d) (s.gpr src) s.cf
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d w.1, cf := w.2 }
    | .adox d src =>
      let w := adcWord (s.gpr d) (s.gpr src) s.ofFlag
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d w.1, ofFlag := w.2 }
    | .movRR d src =>
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d (s.gpr src) }
    | .movImm64 d imm =>
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d imm }
    | .xorRR d src =>
      let res := xorGpr s.gpr d src
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d res,
                     cf := false, ofFlag := false, zf := res == 0 }
    | .addImm8 d v => add d v false
    | .addRR d src => add d (s.gpr src) false
    | .adcRR d src => add d (s.gpr src) s.cf
    | .adcImm8 d v => add d v s.cf
    | .subRR d src => sub d (s.gpr src) false
    | .sbbRR d src => sub d (s.gpr src) s.cf
    | .sbbImm8 d v => sub d v s.cf
    | .andRR d src =>
      let res := s.gpr d &&& s.gpr src
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d res,
                     cf := false, ofFlag := false, zf := res == 0 }
    | .shrImm8 d imm8 =>
      let k := imm8.toNat % 64
      let a := s.gpr d
      let res := a >>> UInt64.ofNat k
      if k = 0 then .next { s with rip := nextRip, meter := meter' }
      else .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d res,
                          cf := shiftCarry false k a, ofFlag := shiftOverflow false k a, zf := res == 0 }
    | .shlImm8 d imm8 =>
      let k := imm8.toNat % 64
      let a := s.gpr d
      let res := a <<< UInt64.ofNat k
      if k = 0 then .next { s with rip := nextRip, meter := meter' }
      else .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d res,
                          cf := shiftCarry true k a, ofFlag := shiftOverflow true k a, zf := res == 0 }
    | .testRR r1 r2 =>
      let res := s.gpr r1 &&& s.gpr r2
      .next { s with rip := nextRip, meter := meter',
                     cf := false, ofFlag := false, zf := res == 0 }
    | .cmovb d src =>
      let chosen := if s.cf then s.gpr src else s.gpr d
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d chosen }
    | .cmovae d src =>
      let chosen := if s.cf then s.gpr d else s.gpr src
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d chosen }
    | .decR d =>
      let res := s.gpr d - 1
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d res,
                     ofFlag := s.gpr d == 0x8000000000000000, zf := res == 0 }
    | .jnzRel8 rel8 =>
      let fallW := UInt64.ofNat s.rip + UInt64.ofNat len
      let tgtW := fallW + signExt8ToU64 rel8
      let rip' := if s.zf then fallW.toNat else tgtW.toNat
      .next { s with rip := rip', meter := meter' }
    | .jzRel8 rel8 =>
      let fallW := UInt64.ofNat s.rip + UInt64.ofNat len
      let tgtW := fallW + signExt8ToU64 rel8
      let rip' := if s.zf then tgtW.toNat else fallW.toNat
      .next { s with rip := rip', meter := meter' }
    | .lea d base disp =>
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d (effectiveAddr (s.gpr base) disp) }
    | .load d base disp =>
      if addressOk (s.gpr base) disp then
        let addr := effectiveAddr (s.gpr base) disp
        .next { s with rip := nextRip, meter := meter',
                       gpr := setFin16 s.gpr d (readMem64 s.mem (UInt64.ofNat addr.toNat)) }
      else .fault faultMemAccess
    | .store src base disp =>
      if addressOk (s.gpr base) disp then
        let addr := effectiveAddr (s.gpr base) disp
        .next { s with rip := nextRip, meter := meter',
                       mem := writeMem64 s.mem (UInt64.ofNat addr.toNat) (s.gpr src) }
      else .fault faultMemAccess
    | .push src =>
      if pushOk (s.gpr 4) then
        let sp := s.gpr 4 - 8
        .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr 4 sp,
                       mem := writeMem64 s.mem (UInt64.ofNat sp.toNat) (s.gpr src) }
      else .fault faultMemAccess
    | .pop d =>
      if stackOk (s.gpr 4) then
        let v := readMem64 s.mem (UInt64.ofNat (s.gpr 4).toNat)
        .next { s with rip := nextRip, meter := meter',
                            gpr := setFin16 (setFin16 s.gpr 4 (s.gpr 4 + 8)) d v }
      else .fault faultMemAccess
    | .ret =>
      if stackOk (s.gpr 4) then
        let sp := s.gpr 4
        let retAddr := readMem64 s.mem (UInt64.ofNat sp.toNat)
        .next { s with rip := retAddr.toNat, meter := meter',
                       gpr := setFin16 s.gpr 4 (sp + 8), halted := true }
      else .fault faultMemAccess
    | .divR src =>
      let hi := s.gpr 2
      let d := s.gpr src
      if d.toNat ≤ hi.toNat then .fault faultDivideError else
        let qr := divParts hi (s.gpr 0) d
        let gpr' := setFin16 (setFin16 s.gpr 2 qr.2) 0 qr.1
        .next { s with rip := nextRip, meter := meter', gpr := gpr' }
  else
    .fault faultOutOfMeter

abbrev x86RefStep := stepX86State

/-- The lifting profile assumes DOIT mode for CMOV. The halted bit records a RET
boundary. Fixed-count runs can resume in caller code at the popped PC. -/
abbrev x86CodeMachine (text : ByteArray) : Machine where
  State  := X86MachineState
  Op     := X86Instr × Nat
  EnvReq := Unit
  fetch  := fun s => decodeX86At text s.rip
  step   := fun s =>
    match decodeX86At text s.rip with
    | none => .fault 99
    | some (ins, len) => stepX86State s ins len

theorem lane_cases : ∀ l : YmmLane, l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by decide +kernel

/-- A uniform zero write depends only on membership, even with duplicate destinations. -/
private theorem updateRegs_zeros (s : X86MachineState) (rs : List X86ElfReg) (r : X86ElfReg) :
    updateRegs x86ElfSig (encodeX86State s).regs
      ((rs.map fun q => (q, (StepTerm.const 0 : StepTerm x86ElfSig))).map
        (fun p => (p.1, evalTerm (encodeX86State s) [] p.2))) r =
    if r ∈ rs then 0 else (encodeX86State s).regs r := by
  induction rs with
  | nil => simp [updateRegs]
  | cons q qs ih =>
    simp only [List.map_cons, updateRegs, ih]
    change (if decide (r = q) then (0 : UInt64) else _) = _
    by_cases h : r = q <;> simp [h]

private theorem updateRegs_vzeroupper_eq (base : X86ElfReg → UInt64) (s : X86MachineState)
    (hBase : base = (encodeX86State s).regs) (r : X86ElfReg) :
    updateRegs x86ElfSig base
      (vzeroupperWrites.map (fun p => (p.1, evalTerm (encodeX86State s) [] p.2))) r =
    (encodeX86State { s with ymm := fun i => ⟨(s.ymm i).w0, (s.ymm i).w1, 0, 0⟩ }).regs r := by
  rw [hBase, vzeroupperWrites, updateRegs_zeros]
  cases r
  case' ymmLane i l => rcases lane_cases l with rfl | rfl | rfl | rfl
  all_goals simp +decide [encodeX86State, Ymm256.get]

private theorem updateRegs_vzeroall_eq (base : X86ElfReg → UInt64) (s : X86MachineState)
    (hBase : base = (encodeX86State s).regs) (r : X86ElfReg) :
    updateRegs x86ElfSig base
      (vzeroallWrites.map (fun p => (p.1, evalTerm (encodeX86State s) [] p.2))) r =
    (encodeX86State { s with ymm := fun _ => Ymm256.zero }).regs r := by
  rw [hBase, vzeroallWrites, updateRegs_zeros]
  cases r
  case ymmLane i l =>
    have h : X86ElfReg.ymmLane i l ∈ allYmmLaneRegs :=
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩⟩
    rw [ite_eq_left h]
    rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl
  all_goals simp [allYmmLaneRegs, encodeX86State]

private theorem bool_to_u64_bne_zero (b : Bool) :
    ((if b then (1 : UInt64) else 0) != 0) = b := by
  cases b <;> rfl

private theorem encode_setYmm_eq (s : X86MachineState) (d : Fin 16) (y : Ymm256) :
    (encodeX86State { s with ymm := setFin16 s.ymm d y }).regs =
      updateRegs x86ElfSig (encodeX86State s).regs
        [(.ymmLane d 0, y.w0), (.ymmLane d 1, y.w1),
         (.ymmLane d 2, y.w2), (.ymmLane d 3, y.w3)] := by
  funext r
  cases r with
  | gpr i => rfl
  | flagCf | flagOf | flagZf | flagHalted => rfl
  | ymmLane i l =>
    rcases lane_cases l with rfl | rfl | rfl | rfl <;>
    · simp only [encodeX86State, Ymm256.get, setFin16, updateRegs, x86ElfSig, X86ElfReg.ymmLane.injEq,
        decide_eq_true_eq]
      by_cases h : i = d
      · subst h; simp
      · simp [h]

/-- Independent operational semantics agrees with the lifting table, including faults. -/
theorem x86Elf_table_refines_ref (s : X86MachineState) (ins : X86Instr) (len : Nat) :
    (stepX86State s ins len).mapState encodeX86State =
      (evalStepRegion (x86InstrSem (ins, len)) (encodeX86State s)).1 := by
  unfold stepX86State
  cases hM : decide (1 ≤ s.meter) with
  | false =>
    rcases s with ⟨g, y, cf, ofl, zf, mem, pc, halted, meter⟩
    have hm : meter = 0 := by change decide (1 ≤ meter) = false at hM; simp at hM; omega
    subst meter; cases ins <;> first | rfl | skip
    all_goals
      simp only [hM, Bool.false_eq_true, ↓reduceIte, IsaStepOutcome.mapState, checkedMem,
        x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores,
        Nat.zero_add, Nat.add_zero, x86ElfSig, evalPred, evalTerm, encodeX86State]
    all_goals simp only [apply_ite Prod.fst, ite_self]
  | true =>
    cases ins
    case vzeroupper | vzeroall =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, evalTerm, nextRipTerm,
        x86ElfSig, encodeX86State]
      congr 1
      apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      funext r
      first | exact (updateRegs_vzeroupper_eq _ s rfl r).symm | exact (updateRegs_vzeroall_eq _ s rfl r).symm
    case' shrImm8 d k | shlImm8 d k => by_cases hk : k.toNat % 64 = 0
    case' divR src => by_cases hd : (s.gpr src).toNat ≤ (s.gpr 2).toNat
    case' ret | pop => cases hs : stackOk (s.gpr 4)
    case' push => cases hs : pushOk (s.gpr 4)
    case' load d b k | store d b k => cases hs : addressOk (s.gpr b) k
    all_goals
      simp only [*, ↓reduceIte, Bool.false_eq_true, IsaStepOutcome.mapState, x86InstrSem,
        adxRegion, aluRegion, packedRegion, checkedMem, evalStepRegion, evalStepRegionAux, evalCommitStores,
        Nat.zero_add, Nat.add_zero, List.map, evalPred, evalTerm, listGetD, nextRipTerm,
        x86ElfSig, encodeX86State, bool_to_u64_bne_zero, adcWord, sbbWord, xorGpr_eq,
        addCarryBit, subBorrowBit, divParts, apply_ite Prod.fst, apply_ite Prod.snd]
    case jnzRel8 | jzRel8 => cases s.zf <;> rfl
    all_goals first | rfl | (congr 1; apply congrArg (fun regs =>
      ({ pc := _, regs := regs, mem := _, meter := s.meter - 1 } : x86ElfSig.Val)))
    case' pclmulqdq d src imm => cases (imm.toNat % 2 == 0) <;> cases (imm.toNat / 16 % 2 == 0)
    case' vpclmulqdq w d a b imm =>
      cases (imm.toNat % 2 == 0) <;> cases (imm.toNat / 16 % 2 == 0) <;> cases w
    case' vpmullw w _ _ _ | vpmulhw w _ _ _ | vpaddw w _ _ _ | vpsubw w _ _ _ | vpandn w _ _ _ | vpxor w _ _ _ | vpsrlq w _ _ _ | vpsllq w _ _ _ | vpsrldq w _ _ _ | vpslldq w _ _ _ => cases w
    all_goals first | exact encode_setYmm_eq s _ _ | skip
    case' adcRR | adcImm8 | adcx | sbbRR | sbbImm8 => cases s.cf
    case' adox => cases s.ofFlag
    all_goals
      funext r
      cases r <;> first | rfl | simp [setFin16, updateRegs, Ymm256.get]
/-- **Certified Stage-1 `Aurora.Lift.Table` over raw x86-64 `.text` bytes (`x86ElfTable`):**
`Table.sound` holds unconditionally for every decoded x86-64 instruction in `text`. -/
@[expose] def x86ElfTable (text : ByteArray) : Table (x86CodeMachine text) x86ElfSig where
  enc   := encodeX86State
  sem   := x86InstrSem
  sound := by
    intro s op hFetch
    rcases op with ⟨ins, len⟩
    change decodeX86At text s.rip = some (ins, len) at hFetch
    change (match decodeX86At text s.rip with
      | none => IsaStepOutcome.fault (State := X86MachineState) (EnvReq := Unit) 99
      | some (i, l) => stepX86State s i l).mapState encodeX86State =
      (evalStepRegion (x86InstrSem (ins, len)) (encodeX86State s)).1
    rw [hFetch]
    exact x86Elf_table_refines_ref s ins len

/-- DIV is variable-time even in the DOIT-enabled profile. -/
theorem x86_div_violates_doitSafe (s : X86MachineState) :
    let divBytes : ByteArray := ByteArray.mk #[0x48, 0xF7, 0xF6]
    let obs := (evalStepRegion ((x86ElfTable divBytes).sem (.divR 6, 3)) (encodeX86State s)).2
    decodeX86At divBytes 0 = some (.divR 6, 3) ∧
    obs.isDoitSafe = false ∧
    obs.isClean = false ∧
    AllObsClean [obs] = false := by
  intro divBytes obs
  have h : obs.isDoitSafe = false := by
    by_cases fault : (s.gpr 6).toNat ≤ (s.gpr 2).toNat <;>
      by_cases meter : 1 ≤ s.meter <;>
      simp [obs, x86ElfTable, x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores,
        evalPred, predDoitSafe, termDoitSafe, evalTerm, encodeX86State, x86ElfSig, fault, meter]
  exact ⟨by unfold divBytes; decide +kernel, h, by simp [IsaStepObs.isClean, h], by simp [AllObsClean, IsaStepObs.isClean, h]⟩

theorem x86_legacy_pclmul_preserves_upper_ymm (s : X86MachineState)
    (d src : Fin 16) (imm : UInt8) (len : Nat) (hm : 1 ≤ s.meter) :
    ∃ t, stepX86State s (.pclmulqdq d src imm) len = .next t ∧
      (t.ymm d).w2 = (s.ymm d).w2 ∧ (t.ymm d).w3 = (s.ymm d).w3 := by
  simp [stepX86State, hm, setFin16]

theorem x86_vex128_pclmul_zeroes_upper_ymm (s : X86MachineState)
    (d a b : Fin 16) (imm : UInt8) (len : Nat) (hm : 1 ≤ s.meter) :
    ∃ t, stepX86State s (.vpclmulqdq false d a b imm) len = .next t ∧
      (t.ymm d).w2 = 0 ∧ (t.ymm d).w3 = 0 := by
  simp [stepX86State, hm, setFin16]

theorem x86_pclmul_encoding_distinction :
    decodeX86At ⟨#[0x66,0x0f,0x3a,0x44,0xca,0]⟩ 0 = some (.pclmulqdq 1 2 0, 6) ∧
    decodeX86At ⟨#[0xc4,0xe3,0x71,0x44,0xca,0]⟩ 0 =
      some (.vpclmulqdq false 1 1 2 0, 6) := ⟨rfl, rfl⟩

theorem x86_add_signed_overflow_feeds_adox (s : X86MachineState)
    (ha : s.gpr 0 = 0x7fffffffffffffff) (ho : s.ofFlag = false) (hm : 2 ≤ s.meter) :
    let code : ByteArray := ⟨#[0x48,0x83,0xc0,1,0xf3,0x48,0x0f,0x38,0xf6,0xca]⟩
    decodeX86At code 0 = some (.addImm8 0 1, 4) ∧ decodeX86At code 4 = some (.adox 1 2, 6) ∧
    ∃ t u, stepX86State s (.addImm8 0 1) 4 = .next t ∧
      t.gpr 0 = 0x8000000000000000 ∧ t.ofFlag = !s.ofFlag ∧ t.ofFlag = true ∧ t.cf = false ∧
      stepX86State t (.adox 1 2) 6 = .next u ∧ u.gpr 1 = s.gpr 1 + s.gpr 2 + 1 ∧ u.cf = false := by
  refine ⟨rfl, rfl, ?_⟩
  have m : 1 ≤ s.meter := by omega
  have n : 1 ≤ s.meter - 1 := by omega
  let t : X86MachineState :=
    { s with gpr := setFin16 s.gpr 0 0x8000000000000000, cf := false, ofFlag := true, zf := false,
             meter := s.meter - 1, rip := (UInt64.ofNat s.rip + 4).toNat }
  let u : X86MachineState :=
    { t with gpr := setFin16 t.gpr 1 (s.gpr 1 + s.gpr 2 + 1),
             ofFlag := decide ((s.gpr 1).toNat + (s.gpr 2).toNat + 1 ≥ 2^64),
             meter := t.meter - 1, rip := (UInt64.ofNat t.rip + 6).toNat }
  refine ⟨t, u, ?_, rfl, by rw [ho]; rfl, rfl, rfl, ?_, rfl, rfl⟩
  · simp only [stepX86State, adcWord, m, decide_true, ↓reduceIte, ha]
    rfl
  · have m' : 1 ≤ t.meter := n
    simp only [stepX86State, m', decide_true, ↓reduceIte]
    rfl

theorem x86_div_fault (s : X86MachineState) (src : Fin 16) (len : Nat)
    (hm : 1 ≤ s.meter) (h : s.gpr src = 0 ∨ (s.gpr src).toNat ≤ (s.gpr 2).toNat) :
    stepX86State s (.divR src) len = .fault faultDivideError ∧
    (evalStepRegion (x86InstrSem (.divR src, len)) (encodeX86State s)).2.isDoitSafe = false := by
  have bad : (s.gpr src).toNat ≤ (s.gpr 2).toNat := by
    rcases h with h | h
    · rw [h]; exact Nat.zero_le _
    · exact h
  simp [stepX86State, hm, bad, x86InstrSem, evalStepRegion, evalStepRegionAux,
    evalCommitStores, evalPred, predDoitSafe, evalTerm, encodeX86State, x86ElfSig]

private theorem div_write (s : X86MachineState) (len : Nat) (qr : UInt64 × UInt64)
    (q r : Nat) (spec : qr.1.toNat = q ∧ qr.2.toNat = r) :
    ∃ t : X86MachineState,
      IsaStepOutcome.next (EnvReq := Unit)
        { s with rip := (UInt64.ofNat s.rip + UInt64.ofNat len).toNat, meter := s.meter - 1,
                 gpr := setFin16 (setFin16 s.gpr 2 qr.2) 0 qr.1 } = .next t ∧
      (t.gpr 0).toNat = q ∧ (t.gpr 2).toNat = r :=
  ⟨_, rfl, spec⟩

theorem x86_div_success (s : X86MachineState) (src : Fin 16) (len : Nat)
    (hm : 1 ≤ s.meter) (h : (s.gpr 2).toNat < (s.gpr src).toNat) :
    let dividend := (s.gpr 2).toNat * 2^64 + (s.gpr 0).toNat
    ∃ t, stepX86State s (.divR src) len = .next t ∧
      (t.gpr 0).toNat = dividend / (s.gpr src).toNat ∧
      (t.gpr 2).toNat = dividend % (s.gpr src).toNat := by
  simp only [stepX86State, hm, decide_true, Nat.not_le_of_lt h, ↓reduceIte]
  exact div_write s len _ _ _ (divParts_spec (s.gpr 2) (s.gpr 0) (s.gpr src) h)

/- System V AMD64. The caller memory frame is preserved exactly. -/
@[expose] def sysvAmd64Cc : CallingConv x86ElfSig where
  calleeSaved    := [.gpr 3, .gpr 5, .gpr 12, .gpr 13, .gpr 14, .gpr 15]
  scratchZero    := [.gpr 1, .gpr 2, .gpr 6, .gpr 7, .gpr 8, .gpr 9, .gpr 10, .gpr 11] ++ allYmmLaneRegs
  frameRel       := fun _ vPre vPost => vPost.mem = vPre.mem
  frameRel_refl  := fun _ _ => rfl
  frameRel_trans := fun _ _ _ _ h1 h2 => h2.trans h1
-- Check an instruction block once, independently of all symbolic register
-- values. Each element has the same type as an actual decoder result.
@[expose] def fetchBlock (code : ByteArray) : Nat → List (X86Instr × Nat) →
    List (Option (X86Instr × Nat))
  | _, [] => []
  | pc, op :: ops => decodeX86At code pc :: fetchBlock code (pc + op.2) ops

-- A branch may terminate a block. A branch into the middle of the wrong
-- block cannot succeed, since each instruction checks the actual RIP.
@[expose] def replay : Nat → List (X86Instr × Nat) → X86MachineState →
    Option (X86MachineState × List (IsaStepObs Nat))
  | _, [], s => some (s, [])
  | pc, op :: ops, s =>
    if s.rip = pc then do
      let s := {s with rip := pc}  -- Reuse the checked PC when reducing the suffix.
      let .next t := stepX86State s op.1 op.2 | none
      let (u, tr) ← replay (pc + op.2) ops t
      pure (u, (evalStepRegion (x86InstrSem op) (encodeX86State s)).2 :: tr)
    else none

theorem replay_cons {pc : Nat} {op : X86Instr × Nat} {ops : List (X86Instr × Nat)}
    {s t : X86MachineState} {o : IsaStepObs Nat} {tr : List (IsaStepObs Nat)}
    (u : X86MachineState) (hpc : s.rip = pc)
    (hs : stepX86State s op.1 op.2 = .next u)
    (ho : (evalStepRegion (x86InstrSem op) (encodeX86State s)).2 = o)
    (hr : replay (pc + op.2) ops u = some (t, tr)) :
    replay pc (op :: ops) s = some (t, o :: tr) := by
  subst pc; simp [replay, hs, ho, hr]

theorem runStraightLineSlice_sound (code : ByteArray) (pc : Nat) (ops : List (X86Instr × Nat))
    (valid : fetchBlock code pc ops = ops.map some) (s t : X86MachineState) (tr : List (IsaStepObs Nat))
    (run : replay pc ops s = some (t, tr)) :
    runTracedSteps (x86ElfTable code) ops.length s = some (t, tr) := by
  induction ops generalizing pc s tr with
  | nil =>
    rw [List.length_nil, runTracedSteps]
    exact run
  | cons op ops ih =>
    obtain ⟨i,l⟩ := op
    simp only [fetchBlock, List.map, List.cons.injEq] at valid
    obtain ⟨hd, rest⟩ := valid
    have hp : s.rip = pc := by
      by_cases h : s.rip = pc
      · exact h
      · simp [replay, h] at run
    subst pc
    have hf : (x86CodeMachine code).fetch s = some (i,l) := hd
    have hs : (x86CodeMachine code).step s = stepX86State s i l := by
      simp only [x86CodeMachine, hd]
    rw [List.length_cons, runTracedSteps, hf, hs]
    cases h : stepX86State s i l with
    | next u =>
      cases hr : replay (s.rip+l) ops u with
      | none => simp [replay, h, hr] at run
      | some result =>
        obtain ⟨v, tail⟩ := result
        simp [replay, h, hr] at run
        obtain ⟨rfl, rfl⟩ := run
        have ht := ih _ rest u tail hr
        simp only [ht]
        rfl
    | _ => simp [replay, h] at run

abbrev runStraightLineSlice := replay

theorem x86_ret_wrapping_rsp_faults (s : X86MachineState)
    (hm : 1 ≤ s.meter) (h : s.gpr 4 = 0xffffffffffffffff) :
    stepX86State s .ret 1 = .fault faultMemAccess := by
  simp only [stepX86State, hm, decide_true, ↓reduceIte, h]
  rfl

theorem replay_ret {pc : Nat} {s : X86MachineState} {fuel : Nat}
    (hp : s.rip = pc) (hm : s.meter = fuel + 1) (hsp : stackOk (s.gpr 4) = true) :
    replay pc [(.ret, 1)] s = some
      ({s with rip := (readMem64 s.mem (UInt64.ofNat (s.gpr 4).toNat)).toNat, meter := fuel,
               gpr := setFin16 s.gpr 4 (s.gpr 4 + 8), halted := true},
       [{pc, memAccesses := [((s.gpr 4).toNat, 8)], isDoitSafe := true, specCapSafe := true}]) := by
  refine replay_cons _ hp ?_ ?_ rfl
  · simp only [stepX86State, hm, hsp, ↓reduceIte]; rfl
  · simp only [x86InstrSem, checkedMem, evalStepRegion, evalStepRegionAux, evalPred, evalTerm,
      encodeX86State, x86ElfSig, hsp, hm, hp, ↓reduceIte]; rfl

theorem replay_pop (dst : Fin 16) {pc : Nat} {s : X86MachineState} {fuel : Nat}
    (hp : s.rip = pc) (hm : s.meter = fuel + 1) (hsp : stackOk (s.gpr 4) = true) :
    replay pc [(.pop dst, 1)] s = some
      ({s with rip := (UInt64.ofNat s.rip + 1).toNat, meter := fuel,
               gpr := setFin16 (setFin16 s.gpr 4 (s.gpr 4 + 8)) dst (readMem64 s.mem (UInt64.ofNat (s.gpr 4).toNat))},
       [{pc, memAccesses := [((s.gpr 4).toNat, 8)], isDoitSafe := true, specCapSafe := true}]) := by
  refine replay_cons _ hp ?_ ?_ rfl
  · simp only [stepX86State, hm, hsp, ↓reduceIte]; rfl
  · simp only [x86InstrSem, checkedMem, evalStepRegion, evalStepRegionAux, evalPred, evalTerm,
      encodeX86State, x86ElfSig, hsp, hm, hp, ↓reduceIte]; rfl

end Aurora.Mounts.VerifiedElfMount
