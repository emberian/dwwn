module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.HypergraphRule
import all Aurora.Core.OpenHypergraph.Net

/-! # Scalar and dead-edge rules on graded open hypergraphs

The primal interpreter projects scalar actions to their declared regime.
Addition, by contrast, routes both sources even when observing a different
regime. Consequently replacing a bare sum with a unary copy is valid for a
single regime. The version with a preceding scalar action is valid for every
signature. A dead result is internal to the left side; the dangling condition
of a match prevents its removal if any surviving edge or output needs it.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false

public section
namespace Aurora.Rewrite
open Aurora.Core.Syntax Aurora.Core.OpenHypergraph

variable {Sig : AlgSig}

@[expose] def scalarFragment (r : Sig.Regime) (count : Nat) (edges : List (HEdge Sig))
    (ins outs : List Nat) : HNet Sig :=
  ⟨List.replicate count ⟨.alg r, .omega, .pub⟩, edges, ins, [], outs⟩

private theorem constRow (s : Sig.Regime) (c : Sig.Carrier s) (w : Nat) :
    rows (Sig := Sig) ⟨.const s c, [], [w]⟩ = some [(w,[.lit s c])] := rfl

private theorem copyRow (s : Sig.Regime) (x w : Nat) :
    rows (Sig := Sig) ⟨.copy s 1, [x], [w]⟩ =
      some [(w,[.lin s (Sig.ring s).one x])] := rfl

/-- Compose the inner action first. The multiplication order is outer times inner. -/
@[expose] def scaleFusionRule (s : Sig.Regime) (outer inner : Sig.Carrier s) :
    SmcRewriteRule Sig :=
  SmcRewriteRule.ofLocal
    (scalarFragment s 3 [⟨.scale s inner, [0], [1]⟩, ⟨.scale s outer, [1], [2]⟩] [0] [2])
    (scalarFragment s 3 [⟨.scale s ((Sig.ring s).mul outer inner), [0], [2]⟩] [0] [2])
    1 (by
      simp only [ruleShape, ruleSide, scalarFragment, wfGraded, ofHg_toHg,
        List.cons_append, List.nil_append, List.all_cons, List.all_nil, eq_self, decide_true]
      rfl) (by
      intro r v d
      cases Sig.decEqRegime s r with
      | isTrue h =>
        subst r
        simp [observe, scalarFragment, tangent, clearTargets, step, slopes, differential,
          Monomial.value, shear, Slope.atPoint, List.foldlM_cons, (Sig.ring s).mul_assoc,
          (Sig.ring s).zero_add, (Sig.ring s).add_zero]
      | isFalse h =>
        simp [observe, scalarFragment, tangent, clearTargets, step, slopes, differential,
          Monomial.value, shear, Slope.atPoint, List.foldlM_cons, h, (Sig.ring r).zero_mul,
          (Sig.ring r).zero_add, (Sig.ring r).add_zero])

/-- Eliminate both the additive zero and its defining literal in a homogeneous net. -/
@[expose] def addZeroRule [Subsingleton Sig.Regime] (s : Sig.Regime) : SmcRewriteRule Sig :=
  SmcRewriteRule.ofLocal
    (scalarFragment s 3 [⟨.const s (Sig.ring s).zero, [], [1]⟩, ⟨.add s, [0,1], [2]⟩] [0] [2])
    (scalarFragment s 3 [⟨.copy s 1, [0], [2]⟩] [0] [2])
    1 (by
      simp only [ruleShape, ruleSide, scalarFragment, wfGraded, ofHg_toHg,
        List.cons_append, List.nil_append, List.all_cons, List.all_nil, eq_self, decide_true]
      rfl) (by
      intro r v d
      obtain rfl := Subsingleton.elim r s
      simp [observe, scalarFragment, tangent, clearTargets, step, slopes, differential,
        Monomial.value, shear, Slope.atPoint, List.foldlM_cons, constRow, copyRow,
        (Sig.ring r).one_mul, (Sig.ring r).zero_add, (Sig.ring r).add_zero])

/-- The scalar producer itself enforces the projection for a heterogeneous signature. -/
@[expose] def scaledAddZeroRule (s : Sig.Regime) (c : Sig.Carrier s) : SmcRewriteRule Sig :=
  SmcRewriteRule.ofLocal
    (scalarFragment s 4 [⟨.scale s c, [0], [1]⟩, ⟨.const s (Sig.ring s).zero, [], [2]⟩,
      ⟨.add s, [1,2], [3]⟩] [0] [3])
    (scalarFragment s 4 [⟨.scale s c, [0], [3]⟩] [0] [3])
    1 (by
      simp only [ruleShape, ruleSide, scalarFragment, wfGraded, ofHg_toHg,
        List.cons_append, List.nil_append, List.all_cons, List.all_nil, eq_self, decide_true]
      rfl) (by
      intro r v d
      cases Sig.decEqRegime s r with
      | isTrue h =>
        subst r
        simp [observe, scalarFragment, tangent, clearTargets, step, slopes, differential,
          Monomial.value, shear, Slope.atPoint, List.foldlM_cons, constRow, (Sig.ring s).one_mul,
          (Sig.ring s).zero_add, (Sig.ring s).add_zero]
      | isFalse h =>
        simp [observe, scalarFragment, tangent, clearTargets, step, slopes, differential,
          Monomial.value, shear, Slope.atPoint, List.foldlM_cons, constRow, h, (Sig.ring r).zero_mul,
          (Sig.ring r).one_mul, (Sig.ring r).zero_add, (Sig.ring r).add_zero])

/-- Remove the product and its literal. Copy has the same projection to foreign regimes. -/
@[expose] def mulUnitRule (s : Sig.Regime) : SmcRewriteRule Sig :=
  SmcRewriteRule.ofLocal
    (scalarFragment s 3 [⟨.const s (Sig.ring s).one, [], [1]⟩, ⟨.mul s, [0,1], [2]⟩] [0] [2])
    (scalarFragment s 3 [⟨.copy s 1, [0], [2]⟩] [0] [2])
    1 (by
      simp only [ruleShape, ruleSide, scalarFragment, wfGraded, ofHg_toHg,
        List.cons_append, List.nil_append, List.all_cons, List.all_nil, eq_self, decide_true]
      rfl) (by
      intro r v d
      cases Sig.decEqRegime s r with
      | isTrue h =>
        subst r
        simp [observe, scalarFragment, tangent, clearTargets, step, slopes, differential,
          Monomial.value, shear, Slope.atPoint, List.foldlM_cons, constRow, copyRow,
          (Sig.ring s).mul_zero, (Sig.ring s).one_mul, (Sig.ring s).mul_one,
          (Sig.ring s).zero_add, (Sig.ring s).add_zero]
      | isFalse h =>
        simp [observe, scalarFragment, tangent, clearTargets, step, slopes, differential,
          Monomial.value, shear, Slope.atPoint, List.foldlM_cons, constRow, copyRow, h,
          (Sig.ring r).zero_mul, (Sig.ring r).zero_add, (Sig.ring r).add_zero])

/-- Delete an arbitrary polynomial edge if no result escapes the match.
The two sides have no pad ports and the graded check in `ruleShape`
therefore excludes blind commitments. Requiring rows rules out partial,
memory and challenge operations. -/
@[expose] def deadPureEdgeRule (ws : List (WireDecl Sig)) (e : HEdge Sig)
    (valid : ruleShape ⟨ws, [e], e.srcs, [], []⟩ ⟨ws, [], e.srcs, [], []⟩ = true)
    (total : (rows e).isSome = true) : SmcRewriteRule Sig :=
  SmcRewriteRule.ofLocal ⟨ws, [e], e.srcs, [], []⟩ ⟨ws, [], e.srcs, [], []⟩ 1 valid (by
    intro r v d
    obtain ⟨rs, h⟩ := Option.isSome_iff_exists.mp total
    simp [observe, List.foldlM_cons, step, h])

/-- A pure one-input edge with neither boundary nor context consumers. -/
@[expose] def deadScaleRule (s : Sig.Regime) (c : Sig.Carrier s) : SmcRewriteRule Sig :=
  deadPureEdgeRule (List.replicate 2 ⟨.alg s, .omega, .pub⟩) ⟨.scale s c, [0], [1]⟩
    (by simp only [ruleShape, ruleSide, wfGraded, ofHg_toHg, List.cons_append, List.nil_append,
      List.all_cons, List.all_nil, eq_self, decide_true]; rfl) rfl

/-- Deleting a dead multiplication also frees its two input tape requests. -/
@[expose] def deadProductRule (s : Sig.Regime) : SmcRewriteRule Sig :=
  deadPureEdgeRule (List.replicate 3 ⟨.alg s, .omega, .pub⟩) ⟨.mul s, [0,1], [2]⟩
    (by simp only [ruleShape, ruleSide, wfGraded, ofHg_toHg, List.cons_append, List.nil_append,
      List.all_cons, List.all_nil, eq_self, decide_true]; rfl) rfl

private theorem eraseTape (n m : HNet Sig)
    (old : (slopes n).filterMap OSt.resW = [1,0])
    (new : (slopes m).filterMap OSt.resW = []) :
    (toOptic #[] n).residuals = [1,0] ∧ (toOptic #[] m).residuals = [] := by
  change OSt.tape #[] n = [1,0] ∧ OSt.tape #[] m = []
  simp only [OSt.tape, old, new]
  exact ⟨rfl, rfl⟩

theorem deadProduct_tape (s : Sig.Regime) :
    (toOptic #[] (deadProductRule (Sig := Sig) s).lhs).residuals = [1,0] ∧
    (toOptic #[] (deadProductRule (Sig := Sig) s).rhs).residuals = [] :=
  eraseTape _ _ rfl rfl

theorem mulUnit_tape (s : Sig.Regime) :
    (toOptic #[] (mulUnitRule (Sig := Sig) s).lhs).residuals = [1,0] ∧
    (toOptic #[] (mulUnitRule (Sig := Sig) s).rhs).residuals = [] :=
  eraseTape _ _ rfl rfl

end Aurora.Rewrite
end
