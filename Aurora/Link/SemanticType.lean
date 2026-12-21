module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Link.BiCTree
public import Aurora.Link.SemanticType.Core
public import Aurora.Link.SemanticType.Sail
public import Aurora.Link.SemanticType.Rv64Bridge
public import Aurora.Link.SemanticType.KnoxIpr
public import Aurora.Mounts.ExternalCryptoFfi

/-! # Semantic linking

Public entry point for relational code membership, machine bridges, interactive
choice trees and information-preserving refinement in `Aurora.Link`.
-/

public section
namespace Aurora.Link

open Aurora.Core.Umem Aurora.Lift Aurora.Mounts.VerifiedElfMount
open Aurora.Mounts.ExternalCryptoFfi

@[expose] def replaySlice (k : Nat) (s : X86MachineState) :
    Option ElfSlicedFunc → Option (X86MachineState × List (IsaStepObs Nat))
  | some f => runTracedSteps (x86ElfTable f.bytes) k s
  | none => none

/-- Execute an exact instruction prefix from the linked object. The import
index excludes unapproved providers and the extracted bytes are the only
source of instructions. Callers can observe both the state and the trace. -/
@[expose] def replayCryptoImport {library name : String} (i : Import library name)
    (k : Nat) (s : X86MachineState) : Option (X86MachineState × List (IsaStepObs Nat)) :=
  replaySlice k s (extractElf64FuncBytes image (symbol i.block))

/-- Recover a concrete return value for a single caller from the two-run
ELF contract. Scratch registers are cleared even on the zero-trip path. -/
theorem replayCryptoImport_returns {library name : String} (i : Import library name)
    (env : Env) (n sp : UInt64) (ret : Nat) (s : X86MachineState) (entry : s.rip = 0)
    (args : input env i.block n sp ret (encodeX86State s)) :
    ∃ k t tr, replayCryptoImport i k s = some (t,tr) ∧
      k ≤ steps i.block (n == 0) ∧ AllObsClean tr = true ∧
      t.rip = ret ∧ t.mem = s.mem ∧ sysvSaved s t ∧ sysvWiped t ∧
      t.gpr 0 = (if n == 0 then 0 else result i.block (env s.mem)) := by
  obtain ⟨f, found, _, cert⟩ := mount i env n sp ret ByteArray.empty
  let Δ := UmemView.exclLeaf (.anchoredCell ByteArray.empty)
  obtain ⟨k, t, _, tr, _, _, exec, _, cost, _, _, clean, pc, _, _, frame, _, post, save, wipe⟩ :=
    cert.2 s s Δ .hole Δ trivial rfl entry entry ⟨rfl,args,args⟩ (fun _ _ => rfl)
  refine ⟨k, t, tr, ?_, cost, clean, pc, frame, fun r h => (save r h).1,
    fun r h => (wipe r h).1, ?_⟩
  · have fromImage := congrArg (replaySlice k s) found
    exact fromImage.trans exec
  · have value : t.gpr 0 = (if n == 0 then 0 else result i.block (env t.mem)) := post.2.1.1
    change t.mem = s.mem at frame
    rw [frame] at value
    exact value

/-- A nonzero-trip call with a real return address and the exact budget.
The same construction works for every admitted block and trip count. -/
theorem replayCryptoImport_input (b : Block) (n : UInt64) :
    let s := caller b n 1
    s.rip = 0 ∧ input (fun _ => (encodeX86State s).regs) b n 0x1000 0x40 (encodeX86State s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem p256_select_input :
    let s := caller .montmulP256Select 1 1
    s.rip = 0 ∧ input (fun _ => (encodeX86State s).regs)
      .montmulP256Select 1 0x1000 0x40 (encodeX86State s) :=
  replayCryptoImport_input _ _

end Aurora.Link
end
