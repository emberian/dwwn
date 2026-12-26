module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.SvmMount.IsaAndMem

set_option autoImplicit false

public section

namespace Aurora.Mounts.SvmMount

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift

/-! ## 3. ALU, PQR, Endian, & Branch Semantics (Exact Fault Semantics) -/

/-- sBPF architectural fault tags mapped cleanly into `Aurora.Lift` fault codes. -/
@[expose] def faultDivByZero        : Nat := 10
@[expose] def faultDivOverflow      : Nat := 11
@[expose] def faultExecutionOverrun : Nat := 12
abbrev faultExecOverrun := faultExecutionOverrun
@[expose] def faultUnsupportedInstr : Nat := 13
@[expose] def faultInvalidInstr     : Nat := 14
@[expose] def faultCallOutsideText  : Nat := 15

/-- Pure 64-bit / 32-bit legacy ALU evaluation (`none` = divide-by-zero). -/
@[expose] def svmAluEval (v : SvmVersion) (w : SvmWidth) (op : SvmAluOp)
    (isImm : Bool) (d s : UInt64) : Except Nat UInt64 :=
  match w with
  | .w64 =>
    match op with
    | .add  => .ok (d + s)
    | .sub  => .ok (if isImm && v.swapSubRegImmOperands then s - d else d - s)
    | .mul  => .ok (d * s)
    | .div  => if s == 0 then .error faultDivByZero else .ok (d / s)
    | .or   => .ok (d ||| s)
    | .and  => .ok (d &&& s)
    | .lsh  => .ok (d <<< (s % 64))
    | .rsh  => .ok (d >>> (s % 64))
    | .mod  => if s == 0 then .error faultDivByZero else .ok (d % s)
    | .xor  => .ok (d ^^^ s)
    | .mov  => .ok s
    | .arsh => .ok (d.toInt64 >>> (s % 64).toInt64).toUInt64
  | .w32 =>
    let a := lo32 d
    let b := lo32 s
    let ext (x : UInt32) : UInt64 := if v.explicitSignExtensionOfResults then zx32 x else sx32 x
    match op with
    | .add  => .ok (ext (a + b))
    | .sub  => .ok (ext (if isImm && v.swapSubRegImmOperands then b - a else a - b))
    | .mul  => .ok (sx32 (a * b))
    | .div  => if b == 0 then .error faultDivByZero else .ok (zx32 (a / b))
    | .or   => .ok (zx32 (a ||| b))
    | .and  => .ok (zx32 (a &&& b))
    | .lsh  => .ok (zx32 (a <<< (b % 32)))
    | .rsh  => .ok (zx32 (a >>> (b % 32)))
    | .mod  => if b == 0 then .error faultDivByZero else .ok (zx32 (a % b))
    | .xor  => .ok (zx32 (a ^^^ b))
    | .mov  => .ok (if !isImm && v.explicitSignExtensionOfResults then sx32 b else zx32 b)
    | .arsh => .ok (zx32 (a.toInt32 >>> (b % 32).toInt32).toUInt32)

/-- `neg` evaluation (`0x84` 32-bit, `0x87` 64-bit). -/
@[expose] def svmNegEval (w : SvmWidth) (d : UInt64) : UInt64 :=
  match w with
  | .w32 => zx32 (-(lo32 d))
  | .w64 => -d

/-- Total ALU value helper returning `0` on fault (used after `gammaMux` fault checks). -/
@[expose] def svmAluVal (v : SvmVersion) (w : SvmWidth) (op : SvmAluOp)
    (isImm : Bool) (d s : UInt64) : UInt64 :=
  match svmAluEval v w op isImm d s with
  | .ok x => x
  | .error _ => 0

/-- Signed 64-bit division/remainder guarding both divide-by-zero and `INT64_MIN / -1`. -/
@[expose] def signedDiv64 (op : Int64 → Int64 → Int64) (a b : Int64) : Except Nat Int64 :=
  if b == 0 then .error faultDivByZero
  else if a == Int64.minValue && b == (-1 : Int64) then .error faultDivOverflow
  else .ok (op a b)

/-- Signed 32-bit division/remainder guarding both divide-by-zero and `INT32_MIN / -1`. -/
@[expose] def signedDiv32 (op : Int32 → Int32 → Int32) (a b : Int32) : Except Nat Int32 :=
  if b == 0 then .error faultDivByZero
  else if a == Int32.minValue && b == (-1 : Int32) then .error faultDivOverflow
  else .ok (op a b)

/-- Full `PqrOp` evaluation (`lmul, uhmul, udiv, urem, shmul, sdiv, srem`) with exact
divide-by-zero and `INT64_MIN / -1` / `INT32_MIN / -1` signed overflow fault semantics. -/
@[expose] def svmPqrEval (w : SvmWidth) (op : SvmPqrOp) (d ss sz : UInt64) : Except Nat UInt64 :=
  match w with
  | .w64 =>
    match op with
    | .lmul  => .ok (d * ss)
    | .uhmul => .ok (umulHi d sz)
    | .udiv  => if sz == 0 then .error faultDivByZero else .ok (d / sz)
    | .urem  => if sz == 0 then .error faultDivByZero else .ok (d % sz)
    | .shmul => .ok (smulHi d ss)
    | .sdiv  =>
      match signedDiv64 (· / ·) d.toInt64 ss.toInt64 with
      | .ok q => .ok q.toUInt64
      | .error e => .error e
    | .srem  =>
      match signedDiv64 (· % ·) d.toInt64 ss.toInt64 with
      | .ok r => .ok r.toUInt64
      | .error e => .error e
  | .w32 =>
    let a := lo32 d
    let b := lo32 ss
    match op with
    | .lmul  => .ok (zx32 (a * b))
    | .udiv  => if b == 0 then .error faultDivByZero else .ok (zx32 (a / b))
    | .urem  => if b == 0 then .error faultDivByZero else .ok (zx32 (a % b))
    | .sdiv  =>
      match signedDiv32 (· / ·) a.toInt32 b.toInt32 with
      | .ok q => .ok (zx32 q.toUInt32)
      | .error e => .error e
    | .srem  =>
      match signedDiv32 (· % ·) a.toInt32 b.toInt32 with
      | .ok r => .ok (zx32 r.toUInt32)
      | .error e => .error e
    | .uhmul | .shmul => .error faultUnsupportedInstr

/-- Exact `INT64_MIN / -1` signed overflow fault theorem for `PqrOp.sdiv` and `PqrOp.srem`. -/
theorem svmPqrEval_int64Min_div_neg1_faults :
    svmPqrEval .w64 .sdiv Int64.minValue.toUInt64 ((-1 : Int64).toUInt64) ((-1 : Int64).toUInt64) =
      .error faultDivOverflow ∧
    svmPqrEval .w64 .srem Int64.minValue.toUInt64 ((-1 : Int64).toUInt64) ((-1 : Int64).toUInt64) =
      .error faultDivOverflow ∧
    svmPqrEval .w64 .udiv 42 0 0 = .error faultDivByZero ∧
    svmPqrEval .w64 .sdiv 42 0 0 = .error faultDivByZero :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Byte-swap / endianness instruction evaluation (`0xd4`, `0xdc`). -/
@[expose] def svmEndianEval (big : Bool) (bits : UInt32) (d : UInt64) : Except Nat UInt64 :=
  match bits.toNat with
  | 16 => .ok (if big then bswap16 d.toUInt16 else d.toUInt16).toUInt64
  | 32 => .ok (if big then bswap32 d.toUInt32 else d.toUInt32).toUInt64
  | 64 => .ok (if big then bswap64 d else d)
  | _  => .error faultInvalidInstr

/-- Evaluate all 11 branch conditions on 64-bit operands. -/
@[expose] def svmCondEval64 (c : SvmCond) (a b : UInt64) : Bool :=
  match c with
  | .eq  => a == b
  | .gt  => b < a
  | .ge  => b ≤ a
  | .set => (a &&& b) != 0
  | .ne  => a != b
  | .sgt => b.toInt64 < a.toInt64
  | .sge => b.toInt64 ≤ a.toInt64
  | .lt  => a < b
  | .le  => a ≤ b
  | .slt => a.toInt64 < b.toInt64
  | .sle => a.toInt64 ≤ b.toInt64

/-- Evaluate all 11 branch conditions on 32-bit operands (SIMD-0377 JMP32). -/
@[expose] def svmCondEval32 (c : SvmCond) (a b : UInt32) : Bool :=
  match c with
  | .eq  => a == b
  | .gt  => b < a
  | .ge  => b ≤ a
  | .set => (a &&& b) != 0
  | .ne  => a != b
  | .sgt => b.toInt32 < a.toInt32
  | .sge => b.toInt32 ≤ a.toInt32
  | .lt  => a < b
  | .le  => a ≤ b
  | .slt => a.toInt32 < b.toInt32
  | .sle => a.toInt32 ≤ b.toInt32

/-- Evaluate branch condition at width `w`. -/
@[expose] def svmCondEval (w : SvmWidth) (c : SvmCond) (a b : UInt64) : Bool :=
  match w with
  | .w64 => svmCondEval64 c a b
  | .w32 => svmCondEval32 c (lo32 a) (lo32 b)

/-- Target PC of a relative branch (`(pc + sx16 off + 1).toNat`). -/
@[expose] def svmJumpTarget (pc : Nat) (off : UInt16) : Nat :=
  (UInt64.ofNat pc + sx16 off + 1).toNat

@[expose] def SvmOperand.evalSx (o : SvmOperand) (regs : SvmReg → UInt64) : UInt64 :=
  match o with
  | .reg r => regs r
  | .imm i => sx32 i

@[expose] def SvmOperand.evalZx (o : SvmOperand) (regs : SvmReg → UInt64) : UInt64 :=
  match o with
  | .reg r => regs r
  | .imm i => zx32 i

@[expose] def SvmOperand.isImm : SvmOperand → Bool
  | .imm _ => true
  | .reg _ => false

/-- Push a callee-saved frame (`r6..r10`, `pc`), advancing `r10` by `p.stackBump`, or fault
`faultCallDepth` once `frames.length + 1 ≥ maxCallDepth` (`64`). -/
@[expose] def pushFrame (p : SvmProgram) (regs : SvmReg → UInt64) (pc : Nat)
    (frames : List SvmFrame) : Except Nat ((SvmReg → UInt64) × List SvmFrame) :=
  if frames.length + 1 ≥ maxCallDepth then .error faultCallDepth
  else
    let fr : SvmFrame :=
      { r6 := regs ⟨6, by decide⟩, r7 := regs ⟨7, by decide⟩,
        r8 := regs ⟨8, by decide⟩, r9 := regs ⟨9, by decide⟩,
        r10 := regs ⟨10, by decide⟩, retPc := pc }
    let regs' := setRegFn regs ⟨10, by decide⟩ (regs ⟨10, by decide⟩ + UInt64.ofNat p.stackBump)
    .ok (regs', fr :: frames)

/-- Push-frame call-depth overflow theorem: depth `63` (64th nested call) faults `faultCallDepth`. -/
theorem pushFrame_faults_at_maxCallDepth (p : SvmProgram) (regs : SvmReg → UInt64)
    (pc : Nat) (frames : List SvmFrame) (hDepth : frames.length + 1 ≥ maxCallDepth) :
    pushFrame p regs pc frames = .error faultCallDepth := by
  unfold pushFrame
  simp [hDepth]

/-- Entrypoint hash (`murmur3 "entrypoint"` = `0x71e3cf81`). -/
@[expose] def entrypointKey : UInt32 := 0x71e3cf81

/-- Resolution classification of `call src imm` (SIMD-0178 static syscalls in v3 + pre-v3 `pchashInverse`). -/
inductive CallResolution where
  | syscall      (req : SvmSyscallReq)
  | internalCall (target : Nat)
  | fault        (code : Nat)
  deriving DecidableEq, Repr

@[expose] def resolveCall (p : SvmProgram) (pc : Nat) (framesLen : Nat)
    (src : SvmReg) (imm : UInt32) : CallResolution :=
  if p.version.staticSyscalls then
    if src.val == 0 then
      if p.isSyscall imm then .syscall (mkSyscallReq imm)
      else .fault faultUnsupportedInstr
    else if src.val == 1 then
      let target : Int := (pc : Int) + imm.toInt32.toInt + 1
      if target < 0 || target ≥ (p.text.size : Int) then .fault faultUnsupportedInstr
      else if framesLen + 1 ≥ maxCallDepth then .fault faultCallDepth
      else .internalCall target.toNat
    else .fault faultUnsupportedInstr
  else if p.isSyscall imm then .syscall (mkSyscallReq imm)
  else if imm == entrypointKey then
    if framesLen + 1 ≥ maxCallDepth then .fault faultCallDepth
    else .internalCall p.entryPc
  else
    let target := (pchashInverse imm).toNat
    if target ≥ p.text.size || !p.isCalldest target then .fault faultUnsupportedInstr
    else if framesLen + 1 ≥ maxCallDepth then .fault faultCallDepth
    else .internalCall target

/-- Resolution of `callx dst src imm` target register & bounds check. -/
@[expose] def resolveCallxTarget (p : SvmProgram) (regs : SvmReg → UInt64)
    (dst src : SvmReg) (imm : UInt32) : Option Nat :=
  let vaddr :=
    if p.version.callxUsesSrcReg then regs src
    else if p.version.callxUsesDstReg then regs dst
    else regs ⟨imm.toNat % 16, Nat.mod_lt _ (by decide)⟩
  let region := (vaddr >>> 32).toNat
  let target := ((vaddr &&& 0xffffffff) - UInt64.ofNat p.textOff).toNat / 8
  if region ≠ 1 || target ≥ p.text.size then none else some target

/-! ## 6. `svmV3Sig : MachineSig` & Certified `svmV3Table : Table svmV3Machine svmV3Sig` -/

/-- Structured memory carrier inside `svmV3Sig.Mem` (bundles bounded 5-region `SvmMemory`,
64-frame call stack, immutable `SvmProgram`, and transient frame-staging slot). -/
structure SvmExecMem where
  mem          : SvmMemory
  frames       : List SvmFrame
  prog         : SvmProgram
  scratchFrame : SvmFrame := SvmFrame.zero

inductive SvmOp1 where
  | add1
  | add2
  | addOff       (off : UInt16)
  | neg          (w : SvmWidth)
  | hor64        (imm : UInt32)
  | lddwCombine  (lo : UInt32)
  | endian       (big : Bool) (bits : UInt32)
  | jumpTarget   (off : UInt16)
  | aluImm       (w : SvmWidth) (op : SvmAluOp) (imm : UInt32)
  | pqrImm       (w : SvmWidth) (op : SvmPqrOp) (imm : UInt32)
  | sx16Add      (off : UInt16)
  | u64Id
  deriving DecidableEq, Repr

inductive SvmOp2 where
  | addRaw
  | aluReg       (w : SvmWidth) (op : SvmAluOp)
  | aluRegV2     (w : SvmWidth) (op : SvmAluOp)
  | pqrReg       (w : SvmWidth) (op : SvmPqrOp)
  | aluVerImm    (w : SvmWidth) (op : SvmAluOp) (imm : UInt32)
  deriving DecidableEq, Repr

inductive SvmPredOp where
  | eqWord
  | neWord
  | cond          (w : SvmWidth) (c : SvmCond)
  | divByZero     (w : SvmWidth)
  | signedDivOvf  (w : SvmWidth)
  | endianValid
  deriving DecidableEq, Repr

inductive SvmFrameField where
  | r6 | r7 | r8 | r9 | r10 | retPcPlus1
  deriving DecidableEq, Repr

/-- Successful preflight proves affordability and determines the unique
commit plan. The replay pass needs no access to the entry meter. -/
private theorem scanHashSlices_charge (cfg : SvmMemCfg) (m : SvmMemory) (out : SvmLoc)
    (raw : ByteArray) (fee : Nat) (rs : List (UInt64 × Nat)) (m' : SvmMemory) (out' : SvmLoc)
    (ps : List (SvmLoc × Nat)) (n i start : Nat)
    (reads : List (UInt64 × Nat)) (parts : List (SvmLoc × Nat)) (cu : Nat)
    (paid : start + 1 ≤ cu)
    (h : scanHashSlices cfg m out raw (some cu) n i start reads parts = .ready fee rs m' out' ps) :
    fee + hashExtra parts = start + n * 10 + hashExtra ps ∧ fee + 1 ≤ cu ∧
    scanHashSlices cfg m out raw none n i start reads parts = .ready fee rs m' out' ps := by
  induction n generalizing i start reads parts with
  | zero =>
    rw [scanHashSlices] at h ⊢
    cases h
    exact ⟨by simp [hashExtra], paid, rfl⟩
  | succ n ih =>
    simp only [scanHashSlices, canPayHash, decide_eq_true_eq, ↓reduceIte] at h ⊢
    split
    · rename_i hz
      rw [ite_eq_left hz] at h
      split at h
      · rename_i hc
        obtain ⟨hFee,hCu,hPlan⟩ := ih _ _ _ _ hc h
        exact ⟨by omega, hCu, hPlan⟩
      · cases h
    · rename_i hz
      rw [ite_eq_right hz] at h
      split at h
      · cases h
      · rename_i hLen
        rw [ite_eq_right hLen]
        split at h
        · cases h
        · rename_i loc hLoc
          split at h
          · rename_i hc
            obtain ⟨step,hCu,hPlan⟩ := ih _ _ _ _ hc h
            refine ⟨?_, hCu, hPlan⟩
            simp only [hashExtra, List.map_cons, List.sum_cons] at step ⊢
            omega
          · cases h

/-- Exact Agave fee and agreement of the validated read and commit passes. -/
theorem planHash_ready_charge (cfg : SvmMemCfg) (mem : SvmMemory) (ptr count dest : UInt64)
    (fee : Nat) (reads : List (UInt64 × Nat)) (m : SvmMemory) (out : SvmLoc)
    (parts : List (SvmLoc × Nat)) (cu : Nat)
    (h : planHash cfg mem ptr count dest (some cu) = .ready fee reads m out parts) :
    fee = hashCharge count parts ∧ fee + 1 ≤ cu ∧
    planHash cfg mem ptr count dest none = .ready fee reads m out parts := by
  simp only [planHash, canPayHash, decide_eq_true_eq, ↓reduceIte] at h ⊢
  split at h
  · cases h
  · rename_i hCount
    rw [ite_eq_right hCount]
    split at h
    · rename_i paid
      split at h
      · cases h
      · rename_i o ho
        split at h
        · rename_i hz
          subst count
          cases h
          exact ⟨rfl, paid, rfl⟩
        · rename_i hz
          simp only [hz, ↓reduceIte]
          split at h
          · cases h
          · rename_i l hl
            split at h
            · cases h
            · rename_i ha
              simp only [ha, ↓reduceIte]
              exact scanHashSlices_charge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ paid h
    · cases h

inductive SvmLoadOp where
  | hashPreflight
  | hashArgs (count dest : UInt64) (cu : Nat)
  | memCanLoad   (sz : SvmMemSz)
  | memLoad      (sz : SvmMemSz)
  | memCanStore  (sz : SvmMemSz)
  | hasNextWord
  | readNextWord
  | readVersionFlag
  | readStackBump
  | callStatus   (src : SvmReg) (imm : UInt32)
  | callTarget   (src : SvmReg) (imm : UInt32)
  | callxCanPush
  | callxTarget  (dst src : SvmReg) (imm : UInt32) (usesUpdatedR10 : Bool)
  | callxTargetValid (dst src : SvmReg) (imm : UInt32) (usesUpdatedR10 : Bool)
  | callxUsesSrc
  | hasFrame
  | topFrame     (f : SvmFrameField)
  deriving DecidableEq, Repr

inductive SvmStoreOp where
  | stageCount
  | hashCommit (alg : SvmHash)
  | memStore     (sz : SvmMemSz)
  | stageR6
  | stageR7
  | stageR8
  | stageR9
  | commitPushFrame
  | popFrame
  deriving DecidableEq, Repr

@[expose] def encodeVersionTag (v : SvmVersion) : UInt64 :=
  match v with
  | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3 | .v4 => 4

@[expose] def decodeVersionTag (w : UInt64) : SvmVersion :=
  match w.toNat with
  | 0 => .v0 | 1 => .v1 | 2 => .v2 | 4 => .v4 | _ => .v3

/-- Helper encoding `callx` target check given candidate register value `cand`. -/
@[expose] def callxTargetOfAddr (p : SvmProgram) (vaddr : UInt64) : Option Nat :=
  let region := (vaddr >>> 32).toNat
  let target := ((vaddr &&& 0xffffffff) - UInt64.ofNat p.textOff).toNat / 8
  if region ≠ 1 || target ≥ p.text.size then none else some target

@[expose] def svmEvalOp1 :
    SvmOp1 → UInt64 → UInt64 :=
  fun op w =>
    match op with
    | .add1              => w + 1
    | .add2              => w + 2
    | .addOff off        => w + sx16 off
    | .neg wd            => svmNegEval wd w
    | .hor64 imm         => w ||| (zx32 imm <<< 32)
    | .lddwCombine lo    => zx32 lo ||| (zx32 (RawSvmInstr.ofWord w).imm <<< 32)
    | .endian big bits   =>
      match svmEndianEval big bits w with
      | .ok x => x | .error _ => 0
    | .jumpTarget off    => UInt64.ofNat (svmJumpTarget w.toNat off)
    | .aluImm wd aop imm => svmAluVal .v3 wd aop true w (sx32 imm)
    | .pqrImm wd pop imm =>
      match svmPqrEval wd pop w (sx32 imm) (zx32 imm) with
      | .ok x => x | .error _ => 0
    | .sx16Add off       => w + sx16 off
    | .u64Id             => w

@[expose] def svmEvalOp2 :
    SvmOp2 → UInt64 → UInt64 → UInt64 :=
  fun op a b =>
    match op with
    | .addRaw               => a + b
    | .aluReg wd aop        => svmAluVal .v3 wd aop false a b
    | .aluRegV2 wd aop      => svmAluVal .v2 wd aop false a b
    | .pqrReg wd pop        =>
      match svmPqrEval wd pop a b b with
      | .ok x => x | .error _ => 0
    | .aluVerImm wd aop imm => svmAluVal (decodeVersionTag b) wd aop true a (sx32 imm)

@[expose] def svmDoitOp1 :
    SvmOp1 → Bool :=
  fun op =>
    match op with
    | .aluImm _ .div _ | .aluImm _ .mod _ | .pqrImm _ .udiv _ | .pqrImm _ .urem _
    | .pqrImm _ .sdiv _ | .pqrImm _ .srem _ => false
    | _ => true

@[expose] def svmDoitOp2 :
    SvmOp2 → Bool :=
  fun op =>
    match op with
    | .aluReg _ .div | .aluReg _ .mod | .aluRegV2 _ .div | .aluRegV2 _ .mod
    | .pqrReg _ .udiv | .pqrReg _ .urem | .pqrReg _ .sdiv | .pqrReg _ .srem
    | .aluVerImm _ .div _ | .aluVerImm _ .mod _ => false
    | _ => true

@[expose] def svmEvalPred :
    SvmPredOp → UInt64 → UInt64 → Bool :=
  fun p a b =>
    match p with
    | .eqWord        => a == b
    | .neWord        => a != b
    | .cond wd c     => svmCondEval wd c a b
    | .divByZero wd  =>
      match wd with
      | .w64 => b == 0
      | .w32 => lo32 b == 0
    | .signedDivOvf wd =>
      match wd with
      | .w64 => a.toInt64 == Int64.minValue && b.toInt64 == (-1 : Int64)
      | .w32 => (lo32 a).toInt32 == Int32.minValue && (lo32 b).toInt32 == (-1 : Int32)
    | .endianValid   =>
      a.toNat == 16 || a.toNat == 32 || a.toNat == 64

@[expose] def svmDoitPred :
    SvmPredOp → Bool
  | .divByZero _ | .signedDivOvf _ => false
  | _ => true

/-- Bind the extra ABI arguments only during preflight. This context-sensitive
load is always marked DOIT-unsafe by the table interpreter. -/
@[expose] def svmBindLoad :
    SvmLoadOp → Option ((SvmReg → UInt64) → Nat → SvmLoadOp)
  | .hashPreflight => some (fun regs cu => .hashArgs (regs 2) (regs 3) cu)
  | _ => none

@[expose] def svmEvalLoad :
    SvmLoadOp → SvmExecMem → UInt64 → Option (UInt64 × List (UInt64 × Nat) × Nat) :=
  fun lop m addr =>
    match lop with
    | .hashPreflight => none
    | .hashArgs count dest cu =>
      match planHash m.prog.memCfg m.mem addr count dest (some cu) with
      | .invalid fee reads => some (0, reads, fee)
      | .ready fee reads _ _ _ => some (if decide (fee + 1 ≤ cu) then 1 else 0, reads, fee)
    | .memCanLoad sz =>
      match m.mem.translate m.prog.memCfg addr sz.bytes false with
      | some _ => some (1, [], 0)
      | none   => some (0, [], 0)
    | .memLoad sz =>
      match m.mem.translate m.prog.memCfg addr sz.bytes false with
      | none     => none
      | some loc => some (m.mem.load loc sz.bytes, [(addr, sz.bytes)], 0)
    | .memCanStore sz =>
      let mem1 := m.mem.growForWrite m.prog.memCfg addr sz.bytes
      match mem1.translate m.prog.memCfg addr sz.bytes true with
      | some _ => some (1, [], 0)
      | none   => some (0, [], 0)
    | .hasNextWord =>
      match m.prog.text[addr.toNat + 1]? with
      | some _ => some (1, [], 0)
      | none   => some (0, [], 0)
    | .readNextWord =>
      match m.prog.text[addr.toNat + 1]? with
      | some w => some (w, [], 0)
      | none   => some (0, [], 0)
    | .readVersionFlag =>
      some (encodeVersionTag m.prog.version, [], 0)
    | .readStackBump =>
      some (UInt64.ofNat m.prog.stackBump, [], 0)
    | .callStatus src imm =>
      let code : UInt64 :=
        match resolveCall m.prog addr.toNat m.frames.length src imm with
        | .syscall _      => 1
        | .internalCall _ => 2
        | .fault f        => if f == faultCallDepth then 3 else 0
      some (code, [], 0)
    | .callTarget src imm =>
      let tgt : UInt64 :=
        match resolveCall m.prog addr.toNat m.frames.length src imm with
        | .internalCall t => UInt64.ofNat t
        | _ => 0
      some (tgt, [], 0)
    | .callxCanPush =>
      some (if m.frames.length + 1 ≥ maxCallDepth then 0 else 1, [], 0)
    | .callxUsesSrc =>
      some (if m.prog.version.callxUsesSrcReg then 1 else if m.prog.version.callxUsesDstReg then 2 else 3, [], 0)
    | .callxTargetValid _ _ _ _ =>
      match callxTargetOfAddr m.prog addr with
      | some _ => some (1, [], 0)
      | none   => some (0, [], 0)
    | .callxTarget _ _ _ _ =>
      match callxTargetOfAddr m.prog addr with
      | some t => some (UInt64.ofNat t, [], 0)
      | none   => some (0, [], 0)
    | .hasFrame =>
      match m.frames with
      | [] => some (0, [], 0)
      | _ :: _ => some (1, [], 0)
    | .topFrame f =>
      match m.frames with
      | [] => some (0, [], 0)
      | fr :: _ =>
        let val :=
          match f with
          | .r6 => fr.r6 | .r7 => fr.r7 | .r8 => fr.r8 | .r9 => fr.r9
          | .r10 => fr.r10 | .retPcPlus1 => UInt64.ofNat (fr.retPc + 1)
        some (val, [], 0)

@[expose] def svmEvalStore :
    SvmStoreOp → SvmExecMem → UInt64 → UInt64 → Option (SvmExecMem × List (UInt64 × Nat) × Nat) :=
  fun sop m addr val =>
    match sop with
    | .stageCount =>
      some ({ m with scratchFrame := { SvmFrame.zero with r6 := val } }, [], 0)
    | .hashCommit alg =>
      match planHash m.prog.memCfg m.mem addr m.scratchFrame.r6 val none with
      | .invalid _ _ => none
      | .ready _ _ mem out parts =>
        let mem' := writeDigest mem out (alg.digest (hashMessage mem parts))
        some ({ m with mem := mem', scratchFrame := SvmFrame.zero }, [(val, 32)], 0)
    | .memStore sz =>
      let mem1 := m.mem.growForWrite m.prog.memCfg addr sz.bytes
      match mem1.translate m.prog.memCfg addr sz.bytes true with
      | none => none
      | some loc =>
        let mem2 := mem1.store loc sz.bytes val
        some ({ m with mem := mem2 }, [(addr, sz.bytes)], 0)
    | .stageR6 =>
      some ({ m with scratchFrame := { m.scratchFrame with r6 := val } }, [], 0)
    | .stageR7 =>
      some ({ m with scratchFrame := { m.scratchFrame with r7 := val } }, [], 0)
    | .stageR8 =>
      some ({ m with scratchFrame := { m.scratchFrame with r8 := val } }, [], 0)
    | .stageR9 =>
      some ({ m with scratchFrame := { m.scratchFrame with r9 := val } }, [], 0)
    | .commitPushFrame =>
      let fr : SvmFrame :=
        { r6 := m.scratchFrame.r6, r7 := m.scratchFrame.r7,
          r8 := m.scratchFrame.r8, r9 := m.scratchFrame.r9,
          r10 := val, retPc := addr.toNat }
      some ({ m with frames := fr :: m.frames, scratchFrame := SvmFrame.zero }, [], 0)
    | .popFrame =>
      match m.frames with
      | [] => none
      | _ :: rest => some ({ m with frames := rest }, [], 0)

/-- Concrete `Aurora.Lift.MachineSig` for full `SBPFv3`. -/
abbrev svmV3Sig : Aurora.Lift.MachineSig where
  Reg        := SvmReg
  Word       := UInt64
  Addr       := UInt64
  Mem        := SvmExecMem
  Op1        := SvmOp1
  Op2        := SvmOp2
  PredOp     := SvmPredOp
  LoadOp     := SvmLoadOp
  StoreOp    := SvmStoreOp
  regEq      := fun a b => decide (a = b)
  regEq_iff  := fun _ _ => decide_eq_true_iff
  addrEq     := fun a b => decide (a = b)
  addrEq_iff := fun _ _ => decide_eq_true_iff
  zeroWord   := 0
  addrOfWord := id
  wordOfAddr := id
  evalOp1    := svmEvalOp1
  evalOp2    := svmEvalOp2
  doitOp1    := svmDoitOp1
  doitOp2    := svmDoitOp2
  evalPred   := svmEvalPred
  doitPred   := svmDoitPred
  evalLoad   := svmEvalLoad
  evalStore  := svmEvalStore
  bindLoad   := svmBindLoad

/-- Helper converting `SvmOperand` to a `StepTerm svmV3Sig` (sign-extended). -/
@[expose] def operandSxTerm : SvmOperand → StepTerm svmV3Sig
  | .reg r => .reg r
  | .imm i => .const (sx32 i)

/-- Helper converting `SvmOperand` to a `StepTerm svmV3Sig` (zero-extended). -/
@[expose] def operandZxTerm : SvmOperand → StepTerm svmV3Sig
  | .reg r => .reg r
  | .imm i => .const (zx32 i)

/-- Store batch staging `r6..r9` and pushing `(r6..r10, pc)` onto `frames`. -/
@[expose] def pushFrameStores : List (SvmStoreOp × StepTerm svmV3Sig × StepTerm svmV3Sig) :=
  [ (.stageR6, .pc, .reg ⟨6, by decide⟩),
    (.stageR7, .pc, .reg ⟨7, by decide⟩),
    (.stageR8, .pc, .reg ⟨8, by decide⟩),
    (.stageR9, .pc, .reg ⟨9, by decide⟩),
    (.commitPushFrame, .pc, .reg ⟨10, by decide⟩) ]

/-- Helper `StepRegion` for `callx` once the candidate target address term `candTerm` is computed
in environment `[mode, bump, canPush]`. -/
@[expose] def callxWithCandRegion (dst src : SvmReg) (imm : UInt32) (usesUpd : Bool)
    (candTerm : StepTerm svmV3Sig) : StepRegion svmV3Sig SvmSyscallReq :=
  .letVal .neg candTerm
    (.letLoad .neg (.callxTargetValid dst src imm usesUpd) (.bvar 0)
      (.gammaMux (.cmp .neWord (.bvar 0) (.const 0))
        (.letLoad .neg (.callxTarget dst src imm usesUpd) (.bvar 1)
          (.commit [(⟨10, by decide⟩, .bin .addRaw (.reg ⟨10, by decide⟩) (.bvar 4))]
            pushFrameStores 1 (.jump (.bvar 0))))
        (.commit [] [] 1 (.fault faultCallOutsideText))))


/-- All reads and CU charges occur in the preflight load. A charge over
budget faults before the commit. The success branch performs one guest write. -/
@[expose] def svmHashRegion (alg : SvmHash) : StepRegion svmV3Sig SvmSyscallReq :=
  .letLoad .neg .hashPreflight (.reg 1)
    (.gammaMux (.cmp .eqWord (.bvar 0) (.const 1))
      (.commit [(0, .const 0)]
        [(.stageCount, .pc, .reg 2), (.hashCommit alg, .reg 1, .reg 3)] 1
        (.jump (.un .add1 .pc)))
      (.commit [] [] 1 (.fault faultMemAccess)))

@[expose] def svmSyscallRegion (req : SvmSyscallReq) : StepRegion svmV3Sig SvmSyscallReq :=
  match req.kind with
  | .solKeccak256 => svmHashRegion .keccak256
  | .solBlake3 => svmHashRegion .blake3
  | .custom _ => .commit [] [] 1 (.envCall req (.un .add1 .pc))

end Aurora.Mounts.SvmMount

end
