module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax

/-!
# Context of committed algebraic wires

The affine and polynomial passes use the same context of shareable
committed values. Splitting it for a binary operation duplicates only
references to the existing wires.
-/

public section
namespace Aurora.Meta.HigherOrderNbe

open Aurora.Core Aurora.Core.Syntax

@[expose] def mkCellDeltaCtxSec (Sig : AlgSig) (r : Sig.Regime) (sec : SecrecyLabel) :
    Nat → List (BindEntry Sig)
  | 0 => []
  | k + 1 => ⟨.downPos (.alg r), .omega, sec⟩ :: mkCellDeltaCtxSec Sig r sec k

@[expose] def omegaUnusedCtxSec (Sig : AlgSig) (r : Sig.Regime) (sec : SecrecyLabel) :
    (k : Nat) → UnusedCtx (mkCellDeltaCtxSec Sig r sec k)
  | 0 => .nil
  | k + 1 => .cons rfl (omegaUnusedCtxSec Sig r sec k)

@[expose] def omegaSplitCtxSec (Sig : AlgSig) (r : Sig.Regime) (sec : SecrecyLabel) :
    (k : Nat) →
    SplitCtx (mkCellDeltaCtxSec Sig r sec k)
             (mkCellDeltaCtxSec Sig r sec k)
             (mkCellDeltaCtxSec Sig r sec k)
  | 0 => .nil
  | k + 1 => .cons (by decide) (by decide) (omegaSplitCtxSec Sig r sec k)

theorem splitDeltaEnv_omegaSplitCtxSec (Sig : AlgSig) (r : Sig.Regime) (sec : SecrecyLabel) :
    (k : Nat) → (δ : DeltaEnv (mkCellDeltaCtxSec Sig r sec k)) →
    splitDeltaEnv (omegaSplitCtxSec Sig r sec k) δ = (δ, δ)
  | 0, .nil => rfl
  | k + 1, .cons v rest => by
    have ih := splitDeltaEnv_omegaSplitCtxSec Sig r sec k rest
    change
      (let (v₁, v₂) := splitEntryVal (Sig := Sig) (ty := .downPos (.alg r))
         (g₁ := .omega) (g₂ := .omega) (g := .omega) (sec := sec) (by decide) (by decide) v
       let (e₁, e₂) := splitDeltaEnv (omegaSplitCtxSec Sig r sec k) rest
       (DeltaEnv.cons v₁ e₁, DeltaEnv.cons v₂ e₂)) = (DeltaEnv.cons v rest, DeltaEnv.cons v rest)
    rw [ih]
    rfl

end Aurora.Meta.HigherOrderNbe
end
