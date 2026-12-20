module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Polygraph.GuiraudSchedule

public section

namespace Aurora.Core.Polygraph

open Aurora.Core
open Aurora.Core.GIDesc
open Aurora.Proof.Soundcalc

/-! ### Guiraud's natural-number interpretation on topologically ordered boxes

A wire valuation is the state of a scan. The backward scan starts with the
external loads (zero on internal wires). It clears each definition and sums
contributions from *all* occurrences of each input, even within one box. -/

abbrev Wires := Nat → Nat

-- Exhaustive clauses avoid a sparse matcher. The structural row lookup
-- below also keeps the executable heat scan independent of choice.
@[expose] def weightedPorts (x : Wires) : List Nat → List Nat → Nat
  | [], _ => 0
  | _::_, [] => 0
  | p::ps, a::as => a * x p + weightedPorts x ps as

@[simp] theorem weightedPorts_nil (x : Wires) (ps : List Nat) :
    weightedPorts x ps [] = 0 := by
  cases ps <;> rfl

@[expose] def rowValue (x : Wires) (ports : List Nat) (rows : List PortRow) (i : Nat) : Nat :=
  let r := (rows.drop i).head?.getD ⟨0,[]⟩
  weightedPorts x ports r.weights + r.bias

@[expose] def boxIncomingCurrent (x : Wires) (b : PolyOpBox) : Nat :=
  1 + sumListNat (b.inPorts.map x)

@[expose] def boxOutgoingDemand (y : Wires) (b : PolyOpBox) : Nat :=
  sumListNat (b.outPorts.map y)

@[expose] def boxOutgoingCurrent (x : Wires) (b : PolyOpBox) (i : Nat) : Nat :=
  match b.action with
  | .gate => boxIncomingCurrent x b * b.currentGain
  | .affine f _ => rowValue x b.inPorts f i

@[expose] def boxIncomingDemand (y : Wires) (b : PolyOpBox) (i : Nat) : Nat :=
  match b.action with
  | .gate => boxOutgoingDemand y b + b.demandBias
  | .affine _ g => rowValue y b.outPorts g i

@[expose] def stepCurrents (x : Wires) (b : PolyOpBox) (w : Nat) : Nat :=
  if w ∈ b.outPorts then boxOutgoingCurrent x b (b.outPorts.idxOf w) else x w

@[expose] def collectDemand (d : Wires) (w : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | p::ps, i => (if w = p then d i else 0) + collectDemand d w ps (i+1)

@[expose] def stepDemands (y : Wires) (b : PolyOpBox) (w : Nat) : Nat :=
  let load := if w ∈ b.outPorts then 0 else y w
  if w ∈ b.inPorts then collectDemand (boxIncomingDemand y b) w b.inPorts 0 + load else load

@[expose] def boxHeat (x y : Wires) (b : PolyOpBox) : Nat :=
  match b.heatLaw with
  | .product => boxIncomingCurrent x b * (1 + boxOutgoingDemand y b) * b.localHeat
  | .polynomial c u v p q =>
    c + weightedPorts x b.inPorts u + weightedPorts y b.outPorts v +
      weightedPorts x b.inPorts p * weightedPorts y b.outPorts q
  | .resourceCrossing =>
    let i := weightedPorts x b.inPorts [1]
    let j := weightedPorts x b.inPorts [0,1]
    let l := weightedPorts y b.outPorts [0,1]
    i*j*l + l*i + j

@[expose] def propagateCurrents (x : Wires) : List PolyOpBox → Wires
  | [] => x
  | b::bs => propagateCurrents (stepCurrents x b) bs

@[expose] def propagateDemands (y : Wires) : List PolyOpBox → Wires
  | [] => y
  | b::bs => stepDemands (propagateDemands y bs) b

end Aurora.Core.Polygraph
end
