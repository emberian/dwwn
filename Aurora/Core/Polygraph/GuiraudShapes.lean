module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Polygraph.CaTT

@[expose] public section

namespace Aurora.Core.Polygraph

open Aurora.Core
open Aurora.Core.GIDesc
open Aurora.Proof.Soundcalc

/-! ## 2. Monogamous Directed Acyclic Open Hypergraphs (`MDACospan`) & Guiraud Current-and-Heat -/

/-- One row of a monotone affine map. Weights follow the opposite port list
in order. Unspecified coefficients are zero. -/
structure PortRow where
  bias : Nat
  weights : List Nat
  deriving DecidableEq, Repr

/-- The default gate sends the same amplified sum to each output. Matrix rows
allow a different affine transfer at every port, in both directions. -/
inductive PortAction where
  | gate
  | affine (forward backward : List PortRow)
  deriving DecidableEq, Repr

/-- Heat depends on the port values available at this box. The polynomial
has two linear terms and a product of two linear forms. The last case
evaluates the formal sum of §6.1 at generator n ↦ n. -/
inductive GuiraudHeatLaw where
  | product
  | polynomial (constant : Nat) (inputs outputs crossIn crossOut : List Nat)
  | resourceCrossing
  deriving DecidableEq, Repr

structure PolyOpBox where
  id          : Nat
  inPorts     : List Nat
  outPorts    : List Nat
  localHeat   : Nat := 0
  currentGain : Nat := 1
  demandBias  : Nat := 0
  action      : PortAction := .gate
  heatLaw     : GuiraudHeatLaw := .product
  deriving DecidableEq, Repr

abbrev HyperBox := PolyOpBox

end Aurora.Core.Polygraph
end
