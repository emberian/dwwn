module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lift.SkewMosaicCfg
import all Aurora.Lift.SkewMosaicCfg.Program
import all Aurora.Lift.SkewMosaicCfg.Promotion
import all Aurora.Lift.SkewMosaicCfg.Ports
public import Aurora.Mounts.Rv64SailMount.Blocks
public import Aurora.Mounts.Rv64SailMount.CoreLower
public import Aurora.Mounts.Rv64SailMount.Doubleword

/-!
# RV64 control flow over the Sail mount

The book proposes code at byte PCs. Its instruction words are compared to
the current executable image, including translation, before execution.
An aligned stack access uses x2 as its symbolic base only in physical mode.
The global replay addresses stay physical even under translation.
-/

set_option autoImplicit false
@[expose] public section
namespace Aurora.Mounts.Rv64SailMount

open Aurora.Lift Aurora.Lift.SkewMosaicCfg

/-- Read the same bytes as the architectural decoder. Keep the original
encoding, including the bits ignored by the decoder for FENCE. -/
def rv64SkewFetchWord (s : Rv64SailState) : Option UInt32 :=
  if aligned4 s.pc then
    match s.code with
    | .unified => fetchPhysWord s
    | .rom lookup => lookup s.pc
  else none

theorem rv64SkewFetchWord_decodes (s : Rv64SailState) :
    (rv64SkewFetchWord s).bind decodeRv64Word = rv64SailFetch s := by
  unfold rv64SkewFetchWord rv64SailFetch
  split
  · cases s.code with
    | unified => rfl
    | rom lookup =>
      dsimp only
      cases lookup s.pc <;> rfl
  · rfl

/-- ECALL delivers the syscall number and argument bank to the trap
handler. No host return value has been produced at trap entry. -/
def rv64SkewCalls (s : Rv64SailState) (op : Rv64SailInstr) : List CallRecord :=
  match op with
  | .ecall =>
    [{ tag := (readGpr s.regs 17).toNat
       args := ([10, 11, 12, 13, 14, 15] : List Rv64Gpr).map fun i =>
         UInt64.ofBitVec (readGpr s.regs i)
       results := [] }]
  | _ => []

def rv64SkewIsa : Isa rv64SailMachine rv64SailSig where
  table := rv64SailTable
  registers := (List.range 50).map sailRegOfIdx
  addr := id
  word := fun w => w.toNat
  memory := fun s i => s.mem.phys (8 * i)
  stackBase := fun s =>
    match rv64SailFetch s, accessMode s.regs with
    | some (.load _ _ 2 _), .physical
    | some (.store _ 2 _ _), .physical => some (UInt64.ofBitVec (readGpr s.regs 2))
    | _, _ => none
  calls := fun s op _ => rv64SkewCalls s op
  code := fun s => match rv64SkewFetchWord s with
    | some w => #[w.toUInt64]
    | none => #[]

theorem rv64SkewIsa_register (r : Rv64SailReg) : r ∈ rv64SkewIsa.registers := by
  change r ∈ (List.range 50).map sailRegOfIdx
  exact List.mem_map.mpr ⟨sailRegIdx r, List.mem_range.mpr (sailRegIdx_lt r), sailRegOfIdx_idx r⟩

/-- The Core lowering's unsupported M operations and indirect control
transfers are interpreted at the current PC. Direct targets wrap at XLEN. -/
def rv64SkewFlow (pc : Rv64Word) (op : Rv64SailInstr) : Flow :=
  if coreRefused op then .fallback else
  match op with
  | .branch _ _ _ off => .branch (pc + 4).toNat (pc + off.signExtend 64).toNat
  | .jal _ off => .jump (pc + off.signExtend 64).toNat
  | .jalr .. | .ecall | .sret | .vsToHsTrap .. => .fallback
  | _ => .linear (pc + 4).toNat

theorem rv64SkewFlow_lowerable (pc : Rv64Word) (op : Rv64SailInstr)
    (h : rv64SkewFlow pc op ≠ .fallback) :
    lowerableRegion (rv64SailSem op) = true := by
  rw [sem_lowerable_iff]
  cases hr : coreRefused op with
  | false => rfl
  | true => exact False.elim (h (by simp only [rv64SkewFlow, hr, ↓reduceIte]))

/-- A malformed word retains its slot. Neither gaps nor branch targets
are renumbered when the decoder rejects an instruction. -/
def rv64SkewProgram (text : Array UInt32) (start : Rv64Word := 0) : Array DecodedInsn :=
  (text.toList.zipIdx.map fun (w, i) =>
    let pc := start + BitVec.ofNat 64 (4 * i)
    ({ pc := pc.toNat
       words := #[w.toUInt64]
       flow := match decodeRv64Word w with
        | some op => rv64SkewFlow pc op
        | none => .fallback } : DecodedInsn)).toArray

def rv64SkewBook (text : Array UInt32) (start : Rv64Word := 0) : SkewMosaicCfgBook :=
  partitionProgramToSkewBook (rv64SkewProgram text start)

/-- For every aligned, nonwrapping physical slot the forwarded value is
the one produced by the architectural byte writes and the subsequent LD. -/
theorem rv64SkewForward (m : Aul4.PhysMem) (base off : Rv64Word)
    (h : Cell (base + off).toNat) (value : UInt64) :
    let a := (base + off).toNat
    loadSubwordPhys .ld (storeSubwordPhys .sd m a value.toBitVec) a = value.toBitVec := by
  intro a
  simp only [store_cell m a h, load_cell _ a h, Aul4.writeMem, ↓reduceIte]

/-- An executed step fetched one architectural word at its pre-state, that word decodes to the
instruction Sail executed there, and the step's committed words are that word. -/
private theorem rv64Skew_step_fetch {m u : Rv64SailState} {e : StepEffect}
    (step : stepIsa rv64SkewIsa m = some (u, e)) :
    ∃ w op, rv64SkewFetchWord m = some w ∧ decodeRv64Word w = some op ∧
      rv64SailFetch m = some op ∧ e.pc = m.pc.toNat ∧ e.words = #[w.toUInt64] := by
  have code := stepIsa_code rv64SkewIsa step
  unfold stepIsa at step
  cases hf : rv64SailMachine.fetch m with
  | none => rw [hf] at step; cases step
  | some op =>
    have fetch : rv64SailFetch m = some op := hf
    have dec := rv64SkewFetchWord_decodes m
    rw [fetch] at dec
    cases hw : rv64SkewFetchWord m with
    | none => rw [hw] at dec; cases dec
    | some w =>
      rw [hw] at dec
      refine ⟨w, op, rfl, dec, fetch, code.1, ?_⟩
      rw [code.2]
      simp only [rv64SkewIsa, hw]

/-- The full Sail transition system, including translated and unified execution. An accepted
trace is a run of the Sail reference step (traps included) that spends exactly the charged meter.
Each executed step's committed word is the word the architectural fetch reads at that pre-state,
it decodes to the instruction Sail executed, and the book's image holds it at that PC. Fetch
evidence comes from the trace checker at each actual pre-state, so no program immutability
hypothesis is needed. -/
theorem rv64SkewMosaic_refines_exec (b : SkewMosaicCfgBook) (s t : Rv64SailState)
    (ws : List Witness) (h : Satisfied rv64SkewIsa b s t ws)
    (hm : verifyGlobalMemAndSpans (rv64SkewIsa.memory s) (rv64SkewIsa.memory t)
      (portGroups ws) = true) :
    Refinement rv64SkewIsa b s t ws ∧
    runMachineSteps rv64SailMachine (events ws).length s = some t ∧
    t.meter + ((events ws).map StepEffect.charge).sum = s.meter ∧
    ∀ e ∈ events ws, ∃ m w op, rv64SkewFetchWord m = some w ∧ decodeRv64Word w = some op ∧
      rv64SailFetch m = some op ∧ e.pc = m.pc.toNat ∧ e.words = #[w.toUInt64] ∧
      ∃ row ∈ b.image, row.pc = m.pc.toNat ∧ row.words = #[w.toUInt64] := by
  have ref := skewMosaicTrace_refines_isa rv64SkewIsa b s t ws h hm
  refine ⟨ref, ref.exec, ref.meter, ?_⟩
  intro e he
  obtain ⟨⟨row, mem, rpc, rwords⟩, _, m, u, step, _, _⟩ := Refinement.fetched rv64SkewIsa b ref e he
  obtain ⟨w, op, fw, dec, fetch, pc, words⟩ := rv64Skew_step_fetch step
  exact ⟨m, w, op, fw, dec, fetch, pc, words, row, mem, rpc.trans pc, rwords.trans words⟩

/-! ## A unified-memory program with two arms, a counted loop and a quotient -/

/-- PC 8 tests the forwarded value. Both paths join at PC 24.
The final DIVU has no Core lowering. -/
def rv64SkewDiamondText : Array UInt32 :=
  (#[.store .sd 2 6 8, .load .ld 7 2 8,
     .branch .beq 7 0 12, .itype .addi 8 7 1, .jal 0 8, .itype .addi 8 7 2,
     .itype .addi 5 5 0xfff, .branch .bne 5 0 0x1ffc,
     .mul .divu 9 8 7] : Array Rv64SailInstr).map encodeRv64Word

/-- Pack pairs into aligned cells in the unified physical image. -/
def rv64SkewTextMem (text : Array UInt32) (a : Nat) : UInt64 :=
  let lo := (text.getD (a / 4) 0).toUInt64
  let hi := (text.getD (a / 4 + 1) 0).toUInt64
  lo ||| (hi <<< 32)

def rv64SkewDiamondStart (x : Rv64Word) (budget : Nat) : Rv64SailState where
  pc := 0
  meter := budget
  regs := fun r => match r with
    | .priv => 3
    | .gpr 2 => 256
    | .gpr 5 => 2
    | .gpr 6 => x
    | _ => 0
  mem := { phys := Aul4.writeMem (rv64SkewTextMem rv64SkewDiamondText) 264 0xdeadbeef }

def rv64SkewDiamondBook := rv64SkewBook rv64SkewDiamondText

def rv64SkewDiamondSchedule : List Gear := [.hot 3, .hot 3, .hot 3]

/-- The visible result includes the region order, the dynamic path and the
exact number of loads forwarded before the first handover. -/
def rv64SkewDiamondResult (x : Rv64Word) (budget : Nat) (pcs : List Nat)
    (arm quotient : Rv64Word) (tiers : List Tier) (t : Rv64SailState) (ws : List Witness) : Prop :=
  let s := rv64SkewDiamondStart x budget
  verifyGlobalMemAndSpans (rv64SkewIsa.memory s) (rv64SkewIsa.memory t) (portGroups ws) = true ∧
  ws.map Witness.tier = tiers ∧
  (events ws).map StepEffect.pc = pcs ∧
  forwardCount (rv64SkewIsa.memory s) (portGroups ws) = 1 ∧
  t.pc = 36 ∧ t.meter = 0 ∧ t.mem.phys 264 = UInt64.ofBitVec x ∧
  t.regs (.gpr 5) = 0 ∧ t.regs (.gpr 7) = x ∧ t.regs (.gpr 8) = arm ∧
  t.regs (.gpr 9) = quotient

def rv64SkewDiamondRun (x : Rv64Word) (budget : Nat) (pcs : List Nat)
    (arm quotient : Rv64Word) (gears : List Gear := rv64SkewDiamondSchedule)
    (tiers : List Tier := [.fast, .fast, .fallback]) : Prop :=
  let s := rv64SkewDiamondStart x budget
  ∃ (t : Rv64SailState) (ws : List Witness),
    synthesize rv64SkewIsa rv64SkewDiamondBook gears s = some (t, ws) ∧
    Satisfied rv64SkewIsa rv64SkewDiamondBook s t ws ∧
    rv64SkewDiamondResult x budget pcs arm quotient tiers t ws ∧
    Refinement rv64SkewIsa rv64SkewDiamondBook s t ws ∧
    runMachineSteps rv64SailMachine pcs.length s = some t ∧
    ((events ws).map StepEffect.charge).sum = budget

local instance diamondResultDecidable (x : Rv64Word) (budget : Nat) (pcs : List Nat)
    (arm quotient : Rv64Word) (tiers : List Tier) (t : Rv64SailState) (ws : List Witness) :
    Decidable (rv64SkewDiamondResult x budget pcs arm quotient tiers t ws) := by
  dsimp only [rv64SkewDiamondResult]
  infer_instance

private def checkDiamond (x : Rv64Word) (budget : Nat) (pcs : List Nat)
    (arm quotient : Rv64Word) (tiers : List Tier) (out : Rv64SailState × List Witness) : Bool :=
  decide (rv64SkewDiamondResult x budget pcs arm quotient tiers out.1 out.2)

private theorem diamond_run (x : Rv64Word) (budget : Nat) (pcs : List Nat)
    (arm quotient : Rv64Word) (gears : List Gear) (tiers : List Tier)
    (hc : (synthesize rv64SkewIsa rv64SkewDiamondBook gears
        (rv64SkewDiamondStart x budget)).map
          (checkDiamond x budget pcs arm quotient tiers) =
      some true) :
    rv64SkewDiamondRun x budget pcs arm quotient gears tiers := by
  let s := rv64SkewDiamondStart x budget
  cases hs : synthesize rv64SkewIsa rv64SkewDiamondBook gears (rv64SkewDiamondStart x budget) with
  | none => rw [hs] at hc; cases hc
  | some out =>
    obtain ⟨t, ws⟩ := out
    rw [hs] at hc
    have h : rv64SkewDiamondResult x budget pcs arm quotient tiers t ws :=
      of_decide_eq_true (Option.some.inj hc)
    have sat := synthesize_sat rv64SkewIsa rv64SkewDiamondBook gears s t ws hs
    have ref := (rv64SkewMosaic_refines_exec rv64SkewDiamondBook s t ws sat h.1).1
    refine ⟨t, ws, hs, sat, h, ref, ?_, ?_⟩
    · rw [← h.2.2.1, List.length_map]
      exact ref.exec
    · have hm : t.meter + ((events ws).map StepEffect.charge).sum = budget := ref.meter
      rw [h.2.2.2.2.2.1, Nat.zero_add] at hm
      exact hm

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
/-- Nonzero follows the fallthrough and JAL. Zero takes the other arm
and exercises the architectural DIVU-by-zero result at the fallback boundary. -/
theorem rv64SkewMosaic_diamond_loop_forward :
    rv64SkewDiamondRun 7 12 [0,4,8,12,16,24,28,24,28,32] 8 1 ∧
    rv64SkewDiamondRun 0 11 [0,4,8,20,24,28,24,28,32] 2 (BitVec.allOnes 64) := by
  constructor <;> apply diamond_run <;>
    decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- The same taken arm can switch tiers at PC 20, installing the
two-trip candidate only at PC 24, with the same endpoint and charge. -/
theorem rv64SkewMosaic_three_gears :
    rv64SkewDiamondRun 0 11 [0,4,8,20,24,28,24,28,32] 2 (BitVec.allOnes 64)
      [.warm, .cold, .hot 3, .hot 3] [.base, .fallback, .fast, .fallback] := by
  apply diamond_run
  decide +kernel

end Aurora.Mounts.Rv64SailMount
end
