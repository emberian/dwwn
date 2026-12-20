module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.JauneEvmRuntime

/-! Known-answer tests for both arithmetic profiles on the same byte machine. -/

public section
namespace Aurora.Target.JauneEvm

set_option maxRecDepth 8192 in
theorem emittedFieldAgreement (data : List UInt8) (hd : data.length < evmWordMod) :
    runMountedEvm mulfieldVerifierBytes data mulfieldVerifierGas =
      some (StackSched.acceptsField 4 demoVopsGF192 data) := by
  exact compileGF192VProgEip8288_sound 4 demoVopsGF192 data mulfieldVerifierBytes mulfieldVerifierGas (by decide +kernel) hd (Nat.le_refl _)

set_option maxRecDepth 8192 in
theorem emittedJauneEvm_executes_in_JauneEvmMount :
    runMountedEvm cancunVerifierBytes (encodeCalldata [7,11,77,76]) = some true ∧
    runMountedEvm cancunVerifierBytes (encodeCalldata [7,11,76,76]) = some false ∧
    runMountedEvm mulfieldVerifierBytes (encodeCalldata [7,11,49,46]) mulfieldVerifierGas = some true ∧
    runMountedEvm mulfieldVerifierBytes (encodeCalldata [7,11,48,46]) = some false := by
  decide +kernel

/-- A genuine shared product feeds a cancellation and a square. The product
is materialized once and the square reuses its top-of-stack operand. -/
@[expose] def sharedFieldChecks : List (Aurora.Core.Syntax.VOp Aurora.Core.Syntax.GF2_192) :=
  [.loadInput 0, .loadInput 1, .mulWires 0 1, .negWire 2, .addWires 3 2,
    .assertZero 4, .mulWires 2 2, .loadInput 2, .subWires 5 6, .assertZero 7]

set_option maxRecDepth 8192 in
theorem sharedFieldChecks_execute :
    0 < (StackSched.fieldPlan 3 sharedFieldChecks).slots ∧
    ∃ code, compileEip8288 3 sharedFieldChecks = some code ∧
      ∀ data, data.length < evmWordMod →
        runMountedEvm code data (StackSched.successGas (StackSched.fieldPlan 3 sharedFieldChecks)) =
          some (StackSched.acceptsField 3 sharedFieldChecks data) := by
  have compiled : compileEip8288 3 sharedFieldChecks =
      some (StackSched.runtime (StackSched.fieldPlan 3 sharedFieldChecks)) := by decide +kernel
  exact ⟨by decide +kernel, _, compiled, fun data hd =>
    compileGF192VProgEip8288_sound _ _ _ _ _ compiled hd (Nat.le_refl _)⟩

set_option maxRecDepth 8192 in
theorem field_rejects_noncanonical :
    runMountedEvm mulfieldVerifierBytes (encodeCalldata [2^192+7,11,49,46]) mulfieldVerifierGas =
      some false ∧
    runMountedEvm mulfieldVerifierBytes (List.replicate 127 0) mulfieldVerifierGas = some false := by
  constructor <;> rw [emittedFieldAgreement _ (by decide)] <;> decide +kernel

end Aurora.Target.JauneEvm
end
