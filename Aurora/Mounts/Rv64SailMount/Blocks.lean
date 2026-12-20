module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.Rv64SailMount.TableAndRefinement
public import Aurora.Mounts.MountSemBridge

/-!
# Linking unified-memory RV64 blocks

The legacy ROM selector is deliberately absent from the machine valuation.
Fix it at the machine boundary so that a caller cannot change code without
changing the valuation. All instruction reads observe the current physical
memory, including updates made by previous instructions in the same block.
-/

set_option autoImplicit false
@[expose] public section
namespace Aurora.Mounts.Rv64SailMount

open Aurora.Link Aurora.Lift Aurora.Mounts.MountSemBridge

abbrev rv64UnifiedMachine : Machine where
  State := Rv64SailState
  Op := Rv64SailInstr
  EnvReq := Unit
  fetch := fun s => rv64SailFetch { s with code := .unified }
  step := fun s => rv64SailRefStep { s with code := .unified }

def rv64UnifiedTable : Table rv64UnifiedMachine rv64SailSig where
  enc := rv64SailTable.enc
  sem := rv64SailTable.sem
  sound := fun s op h => rv64SailTable.sound { s with code := .unified } op h

def rv64UnifiedFetch (v : rv64SailSig.Val) : Option Rv64SailInstr :=
  rv64SailFetch { pc := v.pc, regs := v.regs, mem := v.mem, meter := v.meter }

/-- Normalizing x0 when encoding a machine state preserves the full fetch
result, including instruction translation and permission failures. -/
theorem rv64UnifiedFetch_eq (s : Rv64SailState) :
    rv64UnifiedMachine.fetch s = rv64UnifiedFetch (rv64UnifiedTable.enc s) := rfl

theorem rv64UnifiedFetch_refines : TableRefinesRef rv64UnifiedTable rv64UnifiedFetch :=
  fun s _ h => (rv64UnifiedFetch_eq s).trans h

/-- The static image proposes instructions only. Validation uses the
architectural fetch function, with both translation and X permission. -/
def lowerRv64SailBlock (image : Rv64Word → Option UInt32) (entry : Rv64Word) (n : Nat) :=
  lowerIsaSteps { lookup := fun pc => (image pc).bind decodeRv64Word }
    (fun pc _ => pc + 4) n entry

theorem rv64SailBlock_inhabits_semFn (image : Rv64Word → Option UInt32)
    (entry exit : Rv64Word) (n : Nat)
    {cc : CallingConv rv64SailSig} {Φ : Prop} {τ σ : SemTypeSpec rv64SailSig.Val} {B : WcetBudget}
    (cert : match lowerRv64SailBlock image entry n with
      | none => False
      | some (ops, stop) => stop = exit ∧
        StagedBlockSpec rv64UnifiedTable rv64UnifiedFetch ops cc entry exit Φ τ σ B) :
    InhabitsSemFn rv64UnifiedTable cc entry exit Φ τ σ B := by
  split at cert
  · contradiction
  · exact stagedIsaBlock_inhabitsSemFn rv64UnifiedTable rv64UnifiedFetch
      rv64UnifiedFetch_refines _ cert.2

/-! A machine-mode block increments a secret operand and wipes t0. The
two instructions occupy the low and high halves of one physical word. -/

def rv64IncImage (pc : Rv64Word) : Option UInt32 :=
  if pc = 0 then some 0x00158513 else if pc = 4 then some 0x00000293 else none

def rv64IncCc : CallingConv rv64SailSig where
  calleeSaved := [.gpr 8]
  scratchZero := [.gpr 5]
  frameRel := fun _ v w => v.mem = w.mem
  frameRel_refl := fun _ _ => rfl
  frameRel_trans := fun _ _ _ _ h k => h.trans k

def rv64IncReady (v : rv64SailSig.Val) : Prop :=
  v.regs .priv = 3 ∧ v.mem.phys 0 = 0x0000029300158513 ∧ 2 ≤ v.meter

def rv64IncInput : SemTypeSpec rv64SailSig.Val where
  fipGrade := .lin
  secrecy := .hid
  ViewRel := fun _ v w => rv64IncReady v ∧ rv64IncReady w
  pub_agrees := by intro h; cases h
  closure_lock_sound := by rintro (h | h) <;> cases h

def rv64IncOutput : SemTypeSpec rv64SailSig.Val where
  fipGrade := .lin
  secrecy := .hid
  ViewRel := fun _ v w =>
    v.regs (.gpr 10) = v.regs (.gpr 11) + 1 ∧ w.regs (.gpr 10) = w.regs (.gpr 11) + 1
  pub_agrees := by intro h; cases h
  closure_lock_sound := by rintro (h | h) <;> cases h

def rv64IncRows : List (Rv64Word × Rv64SailInstr) :=
  [(0, .itype .addi 10 11 1), (4, .itype .addi 5 0 0)]

private theorem rv64Inc_run (v : rv64SailSig.Val) (pc : v.pc = 0) (ready : rv64IncReady v) :
    ∃ a, runStepList rv64UnifiedTable rv64UnifiedFetch rv64IncRows v =
        some (a, [.silent 0, .silent 4]) ∧
      a.pc = 8 ∧ v.mem = a.mem ∧ a.regs (.gpr 10) = a.regs (.gpr 11) + 1 ∧
      a.regs (.gpr 8) = v.regs (.gpr 8) ∧ a.regs (.gpr 5) = 0 := by
  obtain ⟨priv, mem, hm⟩ := ready
  let mid : rv64SailSig.Val := { v with
    pc := 4, meter := v.meter - 1,
    regs := writeGpr v.regs 10 (v.regs (.gpr 11) + 1) }
  let out : rv64SailSig.Val := { mid with
    pc := 8, meter := mid.meter - 1,
    regs := writeGpr mid.regs 5 0 }
  have fetch (a : rv64SailSig.Val) (ha : a.regs .priv = 3)
      (hc : a.mem.phys 0 = 0x0000029300158513) (hp : a.pc = 0 ∨ a.pc = 4) :
      rv64UnifiedFetch a = (rv64IncImage a.pc).bind decodeRv64Word := by
    have read (i : Nat) (hi : i = 0 ∨ i = 4) :
        readPhysBytes a.mem.phys i 4 = readPhysBytes (fun _ => 0x0000029300158513) i 4 := by
      rw [← hc]
      rcases hi with rfl | rfl <;> rfl
    rcases hp with hp | hp
    · simp only [rv64UnifiedFetch, rv64SailFetch, fetchPhysWord, translateExecAddr, accessMode, ha, hp]
      change (some (UInt32.ofBitVec (lo32 (readPhysBytes a.mem.phys 0 4)))).bind decodeRv64Word = _
      rw [read 0 (.inl rfl)]
      rfl
    · simp only [rv64UnifiedFetch, rv64SailFetch, fetchPhysWord, translateExecAddr, accessMode, ha, hp]
      change (some (UInt32.ofBitVec (lo32 (readPhysBytes a.mem.phys 4 4)))).bind decodeRv64Word = _
      rw [read 4 (.inr rfl)]
      rfl
  have f₁ : rv64UnifiedFetch v = some (.itype .addi 10 11 1) := by
    rw [fetch v priv mem (.inl pc), pc]; rfl
  have f₂ : rv64UnifiedFetch mid = some (.itype .addi 5 0 0) := by
    rw [fetch mid priv mem (.inr rfl)]; rfl
  have e₁ : evalStepRegion (rv64UnifiedTable.sem (.itype .addi 10 11 1)) v =
      (.next mid, .silent 0) := by
    have h : decide (1 ≤ v.meter) = true := decide_eq_true (by omega)
    dsimp only [rv64UnifiedTable, rv64SailTable, rv64SailSem, evalStepRegion, evalStepRegionAux,
      evalCommitStores, Nat.zero_add, Nat.add_zero]
    dsimp only [evalTerm, id]
    rw [h, pc]; rfl
  have e₂ : evalStepRegion (rv64UnifiedTable.sem (.itype .addi 5 0 0)) mid =
      (.next out, .silent 4) := by
    have h : decide (1 ≤ mid.meter) = true := decide_eq_true (by change 1 ≤ v.meter - 1; omega)
    dsimp only [rv64UnifiedTable, rv64SailTable, rv64SailSem, evalStepRegion, evalStepRegionAux,
      evalCommitStores, Nat.zero_add, Nat.add_zero]
    rw [h]; rfl
  exact ⟨out, runStepList_cons _ _ pc f₁ e₁ rfl
    (runStepList_cons _ _ rfl f₂ e₂ rfl rfl), rfl, rfl, rfl, rfl, rfl⟩

/-- Real inputs to the two-run contract, with unequal secret operands. -/
theorem rv64Inc_ready_witness :
    let val := fun (secret : Rv64Word) => (show rv64SailSig.Val from {
      pc := 0, regs := fun r => if r == .priv then 3 else if r == .gpr 11 then secret else 0
      mem := { phys := fun _ => 0x0000029300158513 }, meter := 2 })
    rv64IncReady (val 7) ∧ rv64IncReady (val 19) ∧
    rv64IncInput.ViewRel .hole (val 7) (val 19) ∧
    (val 7).regs (.gpr 11) ≠ (val 19).regs (.gpr 11) := by
  intro val
  have ready (x : Rv64Word) : rv64IncReady (val x) := ⟨rfl, rfl, Nat.le_refl 2⟩
  exact ⟨ready 7, ready 19, ⟨ready 7, ready 19⟩, by decide +kernel⟩

theorem rv64Inc_spec :
    StagedBlockSpec rv64UnifiedTable rv64UnifiedFetch rv64IncRows rv64IncCc 0 8
      True rv64IncInput rv64IncOutput ⟨2, 0, 0⟩ := by
  refine ⟨rfl, Nat.le_refl 2, ?_⟩
  rintro Δ frame total v w ⟨_, split, pv, pw, ⟨iv, iw⟩, _⟩
  obtain ⟨a, ra, pa, ma, oa, sa, za⟩ := rv64Inc_run v pv iv
  obtain ⟨b, rb, pb, mb, ob, sb, zb⟩ := rv64Inc_run w pw iw
  refine ⟨a, b, _, ra, rb, Nat.le_refl 0, Nat.le_refl 0,
    Δ, total, pa, pb, split, ma, mb, ⟨oa, ob⟩, ?_, ?_⟩
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨sa, sb⟩
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨za, zb⟩

theorem rv64Inc_inhabits_semFn :
    InhabitsSemFn rv64UnifiedTable rv64IncCc 0 8 True rv64IncInput rv64IncOutput ⟨2, 0, 0⟩ := by
  apply rv64SailBlock_inhabits_semFn rv64IncImage 0 8 2
  exact And.intro (Eq.refl (8 : Rv64Word)) rv64Inc_spec

end Aurora.Mounts.Rv64SailMount
end
