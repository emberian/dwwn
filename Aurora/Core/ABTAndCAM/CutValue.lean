module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ABTAndCAM.Kernel

/-! ## Value discipline for polarized cuts -/

set_option backward.match.sparseCases false

public section
namespace Aurora.Core.Judge

open Aurora.Core.ABT

/-- Value discipline for the producer of a cut. An inert type, literal or
delayed abstraction is a value by its head. A constructor or intersection
pair requires its fields to be values as well (`none`). In particular, the
activation shapes `Cocase [0, 1]` and `Cocase [1, 0]` are not lambdas. -/
@[expose] def cutValueHead : KernelOp → Option Bool
  | .Con .. | .Isect .ipair => none
  | .Univ .. | .Hom | .Coh _ | .Data .. | .Codata .. | .Isect .ty
  | .Prim64 (.lit _) | .Shift .upM0K | .Shift .upM0L | .Shift .upGM0
  | .Cocase [0, 0, 1] => some true
  | _ => some false

mutual
  @[expose] def isCutValue : ABT → Bool
    | .bvar _ => true
    | .node op kids =>
      match cutValueHead op with
      | some v => v
      | none => areCutValues kids

  @[expose] def areCutValues : {ks : List Nat} → ScopedKids ks → Bool
    | _, .nil => true
    | _, .cons _ body rest => isCutValue body && areCutValues rest
end

/-- System D (Downen–Ariola, Fig. 12) uses weak-head values at both
producer-focused signs. Use the same polarity split as the ABT step rules. -/
@[expose] def betaCutAllowed (pol : SysDPolarity) (prod : ABT) : Bool :=
  if pol.isProducerFocused then isCutValue prod else true

end Aurora.Core.Judge
end
