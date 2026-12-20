module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.ArenaResidues
public import Aurora.Rewrite.CircuitCuts
public import Aurora.Rewrite.GuardedVerifier
public import Aurora.Target.BoundReceiver
public import Aurora.Target.LiveSlotSound
public import Aurora.Target.JauneEvmRuntime

/-!
# Statement lowering through the mounted ABIs

The cut plan and image are independently checked. These equalities cross the
arena pass, so their right-hand sides refer to the input of that pass. The
modular analogue is `compileArenaCuts_cancun` in ArenaResidues.
-/

set_option autoImplicit false
public section
namespace Aurora.Rewrite.ArenaCuts

open Aurora.Core.Syntax Aurora.Target.Receiver Aurora.Proof.FoldCore
open Aurora.Target.SbpfV3 Aurora.Target.JauneEvm

open Aurora.Target.ChainPackage

/-- Replace only the checked arithmetic tape. Every public/proof offset,
path direction and transcript tag stays with the statement. -/
@[expose] def Plan.bindShell (plan : Plan) (p : BoundTwoStratumProg UInt64) :
    BoundTwoStratumProg UInt64 :=
  {p with prog := {p.prog with vops := plan.ops}}

/-- This also covers failed opens and malformed packets. Only well-scoped
programs can produce a plan, and the same resolution result feeds both tapes. -/
theorem compileArenaCuts_bound (p : BoundTwoStratumProg UInt64) {cap width : Nat}
    {spec : ProofBackendSpec} {plan : Plan}
    (h : compileArenaCuts p.sources.length p.prog.vops cap width spec = .ok plan)
    (pub proof : List UInt64) :
    (evalTwoStratumBound id (fun _ => none) (plainReceiverAlg u64RingModel)
      pub proof (plan.bindShell p)).accepted =
    (evalTwoStratumBound id (fun _ => none) (plainReceiverAlg u64RingModel)
      pub proof p).accepted := by
  obtain ⟨source, target, _⟩ := compileArenaCuts_checked h
  have eq : resolveBoundInputs id (fun _ => none) pub proof (plan.bindShell p) =
      resolveBoundInputs id (fun _ => none) pub proof p := by
    simp only [resolveBoundInputs, checkDynShell, Plan.bindShell, source, target] <;> rfl
  unfold evalTwoStratumBound
  rw [eq]
  cases resolveBoundInputs id (fun _ => none) pub proof p with
  | none => rfl
  | some pair =>
    obtain ⟨_,ws⟩ := pair
    dsimp only [Plan.bindShell]
    rw [evalVProgAlg_plain_eq, evalVProgAlg_plain_eq, compileArenaCuts_sound h]

theorem compileArenaCuts_sbpf {n cap width : Nat} {ops : List Op} {spec : ProofBackendSpec}
    {plan : Plan} (h : compileArenaCuts n ops cap width spec = .ok plan)
    {code : List SbpfInsn} (compiled : compileVProgLiveSlots n plan.ops = some code)
    (xs : List UInt64) :
    runMountedSbpf (code.map encodeInsnWord) xs =
      some (if xs.length = n ∧ (evalVProg u64RingModel xs ops).2 = true then 1 else 0) := by
  rw [compileVProgLiveSlots_exact compiled, compileArenaCuts_sound h]

/-- The actual CLI binary-field branch. Preserve all three coefficient limbs
and the canonical input guard on arbitrary byte strings. -/
theorem compileCircuitCuts_mounted {n cap width : Nat} {source ops : List (VOp GF2_192)}
    {price : Nat} {mask : List Bool}
    (h : Aurora.DynamicCli.compileCircuitCuts n source cap width = .ok (ops, price, mask))
    (data code : List UInt8) (gas : Nat)
    (compiled : compileEip8288 n ops = some code) (hd : data.length < evmWordMod)
    (hg : StackSched.successGas (StackSched.fieldPlan n ops) ≤ gas) :
    runMountedEvm code data gas = some (StackSched.acceptsField n source data) := by
  rw [compileGF192VProgEip8288_sound _ _ _ _ _ compiled hd hg]
  unfold StackSched.acceptsField
  rw [(Aurora.DynamicCli.compileCircuitCuts_sound _ _ _ _ _ _ _ h _).2]

end Aurora.Rewrite.ArenaCuts
end
