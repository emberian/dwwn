module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

/-!
# `Aurora.Gate.NoScar` — Trust-Base Policy Metadata

Pure zero-`Lean`-import policy constants documenting the two-stratum verification discipline
enforced whole-environment by the standalone `aurora-lint` executable (`Aurora.LintMain`):

1. **Zero Trust Bypasses**: `0 sorryAx`, `0` custom `axiom`s, `0` compiler-trust hooks
   (`Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`), `0 unsafe`, `0 partial`,
   `0` unpinned `extern`/`implemented_by`/`csimp`.
2. **Two-Stratum Constructivity**:
   - `Prop` theorems may use kernel axioms `⊆ {propext, Classical.choice, Quot.sound}`;
   - `Type`-valued computational definitions must be computable (`!Lean.isNoncomputable`).
3. **Anti-Vacuity, Anti-Sticker, & Unwitnessed-Premise Gates**: enforced globally over every
   declaration in `Aurora.*` and `Aul4.*` by `aurora-lint` (including `.olean.private`).

This module intentionally imports **no** `Lean.*` modules and installs **no** instance overrides
or `attribute [-instance]` mutations, keeping `grind` and standard `Init` instances intact.
-/

public section

namespace Aurora.Gate

/-- Kernel axioms permitted in `Prop` proofs by `aurora-lint`. -/
@[expose] def allowedPropAxiomNames : List String :=
  ["propext", "Classical.choice", "Quot.sound"]

/-- Trust-bypass hooks unconditionally rejected by `aurora-lint`. -/
@[expose] def rejectedTrustAxiomNames : List String :=
  ["sorryAx", "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler"]

end Aurora.Gate

end
