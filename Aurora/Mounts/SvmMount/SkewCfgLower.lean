module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lift.SkewMosaicCfg
import all Aurora.Lift.SkewMosaicCfg.Program
import all Aurora.Lift.SkewMosaicCfg.Promotion
import all Aurora.Lift.SkewMosaicCfg.Ports
import all Aurora.Mounts.SvmMount.IsaAndMem
public import Aurora.Mounts.SvmMount.Refinement
public import Aurora.Mounts.SvmMount.Run
public import Aurora.Target.AgaveMemory

/-! Mapped sBPF regions. The decoder, CU charges, backing buffers and faults
all come from the mounted program and its reflected instruction table. -/

set_option autoImplicit false
@[expose] public section

namespace Aurora.Mounts.SvmMount

open Aurora.Lift Aurora.Lift.SkewMosaicCfg
open Aurora.Target.ChainPackage (loadLE64_storeLE64_same size_storeLE64)

/-- A row includes the version which selects the opcode map. Both raw words
of an LDDW are bound even though its decoded operation contains only the low
immediate. A missing continuation therefore has a distinct row. -/
def svmSkewCode (p : SvmProgram) (pc : Nat) : Array UInt64 :=
  let tag := encodeVersionTag p.version
  match p.text[pc]? with
  | none => #[tag]
  | some w =>
    match p.instrAt pc with
    | some (.lddw ..) =>
      match p.text[pc+1]? with
      | none => #[tag, w]
      | some hi => #[tag, w, hi]
    | _ => #[tag, w]

/-- The optional second LDDW word is consumed by the first instruction.
Retain every word address in the image, including any malformed entries.
Dynamic calls and potentially exceptional division go through single-step dispatch. -/
def svmSkewDecode (p : SvmProgram) (pc : Nat) : DecodedInsn :=
  let next (op : SvmInstr) := (svmFallthrough (UInt64.ofNat pc) op).toNat
  let flow : Flow := match (svmBlockImage p).lookup (UInt64.ofNat pc) with
    | none | some (.call ..) | some (.callx ..) | some .exit
    | some (.alu _ .div _ _) | some (.alu _ .mod _ _)
    | some (.pqr _ .udiv _ _) | some (.pqr _ .urem _ _)
    | some (.pqr _ .sdiv _ _) | some (.pqr _ .srem _ _) => .fallback
    | some (.ja off) => .jump (svmJumpTarget pc off)
    | some (.jmp _ _ _ _ off) => .branch (UInt64.ofNat pc + 1).toNat (svmJumpTarget pc off)
    | some op => .linear (next op)
  { pc, words := svmSkewCode p pc, flow }

def svmSkewProgram (p : SvmProgram) : Array DecodedInsn :=
  ((List.range p.text.size).map (svmSkewDecode p)).toArray

def svmSkewBook (p : SvmProgram) : SkewMosaicCfgBook :=
  partitionProgramToSkewBook (svmSkewProgram p)

/-- A mapped word may straddle account buffers or end in an unmapped tail.
Use the byte view in this case. Zero padding is only for the word observer.
The actual access must still pass the whole-range translation in svmV3Sem. -/
def svmSkewBytes (cfg : SvmMemCfg) (m : SvmMemory) : UInt64 → Nat → UInt64
  | _, 0 => 0
  | a, n+1 =>
    let lo := match m.translate cfg a 1 false with
      | some loc => m.load loc 1
      | none => 0
    lo ||| (svmSkewBytes cfg m (a + 1) n <<< 8)

def svmSkewMemory (s : SvmV3State) : WordMemory := fun i =>
  let a := UInt64.ofNat (8 * i)
  match s.mem.translate s.prog.memCfg a 8 false with
  | some loc => s.mem.load loc 8
  | none => svmSkewBytes s.prog.memCfg s.mem a 8

/-- Only an instruction explicitly relative to the active frame pointer
and addressing the stack region is eligible for symbolic forwarding. -/
def svmSkewStackBase (s : SvmV3State) : Option UInt64 :=
  match s.prog.instrAt s.pc.toNat with
  | some (.load _ _ base off) | some (.store _ base off _) =>
    if base == 10 && ((s.regs base + sx16 off) >>> 32) == 2 then some (s.regs base)
    else none
  | _ => none

/-- The mounted environment-call outcome is a request, before any external
handler result exists. In-band syscalls return their status in r0. -/
def svmSkewCalls (s : SvmV3State) (op : SvmInstr) (t : SvmV3State) : List CallRecord :=
  match op with
  | .call src imm =>
    match resolveCall s.prog s.pc.toNat s.frames.length src imm with
    | .syscall req =>
      let results := match req.kind with
        | .custom _ => []
        | .solKeccak256 | .solBlake3 => [t.regs 0]
      [{ tag := req.key.toNat, args := [s.regs 1, s.regs 2, s.regs 3, s.regs 4, s.regs 5], results }]
    | _ => []
  | _ => []

def svmSkewIsa : Isa svmV3Machine svmV3Sig where
  table := svmV3Table
  registers := List.finRange 16
  addr := UInt64.toBitVec
  word := UInt64.toNat
  memory := svmSkewMemory
  stackBase := svmSkewStackBase
  calls := svmSkewCalls
  code := fun s => svmSkewCode s.prog s.pc.toNat

theorem svmSkewProgram_row (p : SvmProgram) (pc : Nat) (h : pc < p.text.size) :
    (svmSkewProgram p)[pc]? = some (svmSkewDecode p pc) := by
  simp [svmSkewProgram, h]

/-- Eight bytes in the first frame have the same virtual displacement in
the contiguous and gapped stack layouts. No account growth can occur here. -/
private theorem firstFrame (cfg : SvmMemCfg) (m : SvmMemory) (off : Nat)
    (inside : off + 8 ≤ stackFrameSize) (room : off + 8 ≤ m.stack.size) :
    let a := stackRegionStart + UInt64.ofNat off
    m.growForWrite cfg a 8 = m ∧
      ∀ w, m.translate cfg a 8 w = some ⟨.stack, off⟩ := by
  intro a
  unfold stackFrameSize at inside
  have num : a.toNat = 0x200000000 + off := by
    unfold a
    rw [UInt64.toNat_add, UInt64.toNat_ofNat']
    change (0x200000000 + off % 2^64) % 2^64 = _
    omega
  have high : (a >>> 32).toNat = 2 := by
    rw [UInt64.toNat_shiftRight, num, Nat.shiftRight_eq_div_pow]
    change (0x200000000 + off) / 2^32 = 2
    omega
  have low : (a &&& 0xffffffff).toNat = off := by
    rw [UInt64.toNat_and, num]
    change (0x200000000 + off) &&& (2^32 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have nonInput : a >>> 32 ≠ 4 := by
    intro h
    rw [h] at high
    contradiction
  have ok : 8 ≤ min m.stack.size stackMax - min off (min m.stack.size stackMax) := by
    unfold stackMax stackFrameSize maxCallDepth
    omega
  refine ⟨by simp [SvmMemory.growForWrite, nonInput], ?_⟩
  intro w
  have first : off < 0x1000 := by omega
  cases gaps : cfg.stackGaps <;>
    simp only [SvmMemory.translate, high, low, gaps, Nat.div_eq_of_lt first,
      Nat.mod_eq_of_lt first, Nat.zero_mod, Nat.zero_ne_one, Nat.zero_mul, Nat.zero_add,
      ok, Bool.false_eq_true, ↓reduceIte]

-- Keep the width symbolic while projecting the stack update, so these
-- identities do not require reducing a chain of byte operations.
private theorem stackStoreFacts (m : SvmMemory) (off n : Nat) (value : UInt64) :
    let out := m.store ⟨.stack, off⟩ n value
    out.stack.size = m.stack.size ∧ out.inputs = m.inputs ∧
    out.load ⟨.stack, off⟩ n = loadLE64 (storeLE64 m.stack off value n) off n :=
  ⟨size_storeLE64 m.stack off value n, rfl, rfl⟩

private theorem stackWordLoad (m : SvmExecMem) (off : Nat) (value : UInt64)
    (inside : off + 8 ≤ stackFrameSize) (room : off + 8 ≤ m.mem.stack.size)
    (read : m.mem.load ⟨.stack, off⟩ 8 = value) :
    let a := stackRegionStart + UInt64.ofNat off
    svmEvalLoad (.memLoad .q) m a = some (value, [(a, 8)], 0) := by
  have ht := (firstFrame m.prog.memCfg m.mem off inside room).2 false
  simp only [svmEvalLoad, SvmMemSz.bytes, ht, read]

/-- Readback on the actual table primitives for all version flags, byte
buffers and 64-bit values. Forwarding preserves input accounts and frames. -/
theorem svmSkew_forward_stack (m : SvmExecMem) (off : Nat) (value : UInt64)
    (inside : off + 8 ≤ stackFrameSize) (room : off + 8 ≤ m.mem.stack.size) :
    let a := stackRegionStart + UInt64.ofNat off
    let m' := { m with mem := m.mem.store ⟨.stack, off⟩ 8 value }
    svmEvalStore (.memStore .q) m a value = some (m', [(a, 8)], 0) ∧
    svmEvalLoad (.memLoad .q) m' a = some (value, [(a, 8)], 0) ∧
    m'.mem.inputs = m.mem.inputs ∧ m'.frames = m.frames := by
  intro a m'
  have facts := stackStoreFacts m.mem off 8 value
  refine ⟨?_, ?_, facts.2.1, rfl⟩
  · have head := firstFrame m.prog.memCfg m.mem off inside room
    unfold a m'
    simp only [svmEvalStore, SvmMemSz.bytes, head.1, head.2 true]
  · refine stackWordLoad m' off value inside ?_ ?_
    · exact Nat.le_trans room (Nat.le_of_eq facts.1.symm)
    · exact facts.2.2.trans (loadLE64_storeLE64_same m.mem.stack off value room)

/-- Every accepted trace, including repeated visits to a block, executes
on the byte-decoded machine and its register-snapshot runner. If the next
step returns to the host, the same fuel bound certifies the final state. -/
theorem svmSkewMosaic_refines_exec (s t : SvmV3State) (ws : List Witness)
    (sat : Satisfied svmSkewIsa (svmSkewBook s.prog) s t ws)
    (mem : verifyGlobalMemAndSpans (svmSkewMemory s) (svmSkewMemory t) (portGroups ws) = true) :
    Refinement svmSkewIsa (svmSkewBook s.prog) s t ws ∧
    runSvmSteps (events ws).length s = some t ∧
    t.cu + ((events ws).map StepEffect.charge).sum = s.cu ∧
    ∀ final, terminal svmSkewIsa t = .halted final (final.regs 0).toNat →
      runSvmUntilHalt ((events ws).length + 1) s = some final := by
  have h := skewMosaicTrace_refines_isa svmSkewIsa (svmSkewBook s.prog) s t ws sat mem
  refine ⟨h, (runSvmSteps_eq _ _).trans h.exec, h.meter, ?_⟩
  intro final hh
  exact (runSvmUntilHalt_iff _ _ _).mpr
    ⟨(events ws).length, Nat.lt_succ_self _, t, h.exec, hh⟩

/-- Extension to undecodable and out-of-range rows, preserving the fault
code from the mounted operational semantics. -/
theorem svmSkew_terminal_table (s : SvmV3State) :
    (terminal svmSkewIsa s).mapState svmV3Enc =
      (evalStepRegion (svmV3FetchRegion s) (svmV3Enc s)).1 :=
  svmV3_fetch_region_sound s

theorem svmSkew_terminal_faults :
    let start := fun v w => ({
      regs := fun _ => 0x8000000000000000, pc := 0, frames := [], mem := .empty, cu := 1
      prog := { version := v, text := #[w] } } : SvmV3State)
    terminal svmSkewIsa (start .v0 0x37) = .fault faultDivByZero ∧
    terminal svmSkewIsa (start .v1 0x18) = .fault faultExecutionOverrun ∧
    terminal svmSkewIsa (start .v2 0xffffffff000000d6) = .fault faultDivOverflow ∧
    terminal svmSkewIsa { start .v3 0x95 with pc := 1 } = .fault faultExecutionOverrun ∧
    terminal svmSkewIsa { start .v3 0x37 with cu := 0 } = .fault faultOutOfMeter :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem svmSkew_terminal_call :
    let s : SvmV3State := {
      regs := fun r => UInt64.ofNat r.val, pc := 0, frames := [], mem := .empty, cu := 2
      prog := { text := #[0x0000000700000085], isSyscall := fun k => k == 7 } }
    terminal svmSkewIsa s = .envCall (mkSyscallReq 7) { s with pc := 1, cu := 1 } ∧
    terminalCalls svmSkewIsa s = [{ tag := 7, args := [1, 2, 3, 4, 5], results := [] }] :=
  ⟨rfl, rfl⟩

/-- The true arm initializes two iterations. The false arm initializes one.
r1 points to a writable account. The first negatively displaced word at r10
is mapped, and the transfer to r0 occurs before the diamond rejoins. -/
def svmSkewExample : SvmV3State where
  regs := fun r => match r.val with
    | 1 => inputRegionStart
    | 10 => stackRegionStart + 4096
    | _ => 0
  pc := 0
  frames := []
  cu := 11
  mem := { SvmMemory.empty with
    stack := zeroBytes 8
    inputs := #[{ vaddrOffset := 0, data := zeroBytes 8, addressSpaceReserved := 8, writable := true }] }
  prog := { version := .v3, text := #[
    0x0000002af0000a7a, -- stq [r10 - 4096], 42
    0x00000000f000a079, -- ldq r0, [r10 - 4096]
    0x0000002a00020015, -- jeq r0, 42, +2
    0x00000001000002b7, -- mov r2, 1
    0x0000000000010005, -- ja +1
    0x00000002000002b7, -- mov r2, 2
    0x0000000100000217, -- sub r2, 1
    0x00000000fffe0255, -- jne r2, 0, -2
    0x0000000200000037, -- div r0, 2
    0x000000000000017b, -- stxq [r1], r0
    0x0000000000000095] }

def svmSkewExampleRun :=
  synthesize svmSkewIsa (svmSkewBook svmSkewExample.prog)
    [.hot 3, .hot 3, .hot 3, .warm] svmSkewExample

/-- One projection suffices to check the concrete routing, forward count,
account and stack contents, remaining CU and result, without deciding
equality of function-valued machine states. -/
def svmSkewExampleCheck (result : SvmV3State × List Witness) : Bool :=
  let (t, ws) := result
  let mem := svmSkewMemory svmSkewExample
  let groups := portGroups ws
  verifyGlobalMemAndSpans mem (svmSkewMemory t) groups &&
    decide (ws.map Witness.tier = [.fast, .fast, .fallback, .base]) &&
    decide ((events ws).map StepEffect.pc = [0, 1, 2, 5, 6, 7, 6, 7, 8, 9]) &&
    decide (forwardCount mem groups = 1) &&
    decide (t.mem.load ⟨.stack, 0⟩ 8 = 42) &&
    decide (t.mem.load ⟨.input 0, 0⟩ 8 = 21) &&
    decide (t.regs 0 = 21) && decide (t.pc = 10) && decide (t.cu = 1) &&
    decide (t.frames = []) && decide (t.prog.instrAt t.pc.toNat = some .exit)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem svmSkewExample_checked :
    (svmSkewExampleRun.map svmSkewExampleCheck).getD false = true := by decide +kernel

/-- Closed witness for the same hypotheses consumed by the universal
refinement theorem. A write to the mapped account survives the handover. -/
theorem svmSkewMosaic_witness :
    ∃ t ws, svmSkewExampleRun = some (t, ws) ∧
      Satisfied svmSkewIsa (svmSkewBook svmSkewExample.prog) svmSkewExample t ws ∧
      verifyGlobalMemAndSpans (svmSkewMemory svmSkewExample) (svmSkewMemory t) (portGroups ws) = true ∧
      ws.map Witness.tier = [.fast, .fast, .fallback, .base] ∧
      (events ws).map StepEffect.pc = [0, 1, 2, 5, 6, 7, 6, 7, 8, 9] ∧
      forwardCount (svmSkewMemory svmSkewExample) (portGroups ws) = 1 ∧
      t.mem.load ⟨.stack, 0⟩ 8 = 42 ∧ t.mem.load ⟨.input 0, 0⟩ 8 = 21 ∧
      t.regs 0 = 21 ∧ t.pc = 10 ∧ t.cu = 1 ∧ runSvmSteps 10 svmSkewExample = some t ∧
      runSvmUntilHalt 11 svmSkewExample = some { t with cu := 0 } := by
  have hc := svmSkewExample_checked
  cases hr : svmSkewExampleRun with
  | none => rw [hr] at hc; cases hc
  | some pair =>
    obtain ⟨t, ws⟩ := pair
    rw [hr] at hc
    have ok : svmSkewExampleCheck (t, ws) = true := hc
    simp only [svmSkewExampleCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨mem, tiers⟩, pcs⟩, fwd⟩, stack⟩, account⟩, reg⟩, pc⟩, cu⟩, fr⟩, op⟩ := ok
    have sat := synthesize_sat svmSkewIsa (svmSkewBook svmSkewExample.prog)
      [.hot 3, .hot 3, .hot 3, .warm] svmSkewExample t ws hr
    have sound := svmSkewMosaic_refines_exec svmSkewExample t ws sat mem
    have exit : terminal svmSkewIsa t = .halted { t with cu := 0 } (t.regs 0).toNat := by
      change svmV3RefStep t = _
      rw [svmV3RefStep, op]
      have h := svmV3_exit_depth0_returns_r0 t fr (by omega)
      rw [cu] at h
      exact h
    have run := sound.2.1
    have halt := sound.2.2.2 { t with cu := 0 } exit
    have len : (events ws).length = 10 := by rw [← List.length_map (f := StepEffect.pc), pcs]; rfl
    rw [len] at run halt
    exact ⟨t, ws, rfl, sat, mem, tiers, pcs, fwd, stack, account, reg, pc, cu, run, halt⟩

end Aurora.Mounts.SvmMount
end
