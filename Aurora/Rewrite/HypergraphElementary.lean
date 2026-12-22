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

Each unit law comes in four forms. `swap` puts the literal at the first
port of the commutative operation. `shared` keeps the literal as an output
of both sides, so the law applies when the literal has other readers; the
form without it removes a literal that only the match reads. The sides are
written over unrestricted public wires. `SmcRewriteRule.redeclare` moves a
rule to the declarations of a host.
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

/-- The two ports of a commutative operation in either order. -/
@[expose] def ports (swap : Bool) (a b : Nat) : List Nat := bif swap then [b,a] else [a,b]

/-- The literal stays on both sides exactly when it is shared. -/
@[expose] def kept (shared : Bool) (lit : HEdge Sig) : List (HEdge Sig) :=
  bif shared then [lit] else []

@[expose] def exits (shared : Bool) (out lit : Nat) : List Nat :=
  bif shared then [out,lit] else [out]

/-- A sum with a literal zero is a copy of the other summand, in a
homogeneous net. -/
@[expose] def addZeroRule [Subsingleton Sig.Regime] (s : Sig.Regime) (swap shared : Bool) :
    SmcRewriteRule Sig :=
  SmcRewriteRule.ofLocal
    (scalarFragment s 3 [⟨.const s (Sig.ring s).zero, [], [1]⟩, ⟨.add s, ports swap 0 1, [2]⟩]
      [0] (exits shared 2 1))
    (scalarFragment s 3 (kept shared ⟨.const s (Sig.ring s).zero, [], [1]⟩ ++
      [⟨.copy s 1, [0], [2]⟩]) [0] (exits shared 2 1))
    1 (by
      cases swap <;> cases shared <;>
      · simp only [ruleShape, ruleSide, scalarFragment, wfGraded, ofHg_toHg, ports, kept, exits,
          Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
          eq_self, decide_true]
        rfl) (by
      intro r v d
      obtain rfl := Subsingleton.elim r s
      cases swap <;> cases shared <;>
      simp [observe, scalarFragment, ports, kept, exits, tangent, clearTargets, step, slopes,
        differential, Monomial.value, shear, Slope.atPoint, List.foldlM_cons, constRow, copyRow,
        (Sig.ring r).one_mul, (Sig.ring r).zero_add, (Sig.ring r).add_zero])

set_option maxHeartbeats 1600000 in
/-- The scalar producer itself enforces the projection for a heterogeneous signature. -/
@[expose] def scaledAddZeroRule (s : Sig.Regime) (c : Sig.Carrier s) (swap shared : Bool) :
    SmcRewriteRule Sig :=
  SmcRewriteRule.ofLocal
    (scalarFragment s 4 [⟨.scale s c, [0], [1]⟩, ⟨.const s (Sig.ring s).zero, [], [2]⟩,
      ⟨.add s, ports swap 1 2, [3]⟩] [0] (exits shared 3 2))
    (scalarFragment s 4 (kept shared ⟨.const s (Sig.ring s).zero, [], [2]⟩ ++
      [⟨.scale s c, [0], [3]⟩]) [0] (exits shared 3 2))
    1 (by
      cases swap <;> cases shared <;>
      · simp only [ruleShape, ruleSide, scalarFragment, wfGraded, ofHg_toHg, ports, kept, exits,
          Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
          eq_self, decide_true]
        rfl) (by
      intro r v d
      cases Sig.decEqRegime s r with
      | isTrue h =>
        subst r
        cases swap <;> cases shared <;>
        simp [observe, scalarFragment, ports, kept, exits, tangent, clearTargets, step, slopes,
          differential, Monomial.value, shear, Slope.atPoint, List.foldlM_cons, constRow,
          (Sig.ring s).one_mul, (Sig.ring s).zero_add, (Sig.ring s).add_zero]
      | isFalse h =>
        cases swap <;> cases shared <;>
        simp [observe, scalarFragment, ports, kept, exits, tangent, clearTargets, step, slopes,
          differential, Monomial.value, shear, Slope.atPoint, List.foldlM_cons, constRow, h,
          (Sig.ring r).zero_mul, (Sig.ring r).one_mul, (Sig.ring r).zero_add,
          (Sig.ring r).add_zero])

/-- A product with a literal one is a copy of the other factor. Copy has
the same projection to foreign regimes. -/
@[expose] def mulUnitRule (s : Sig.Regime) (swap shared : Bool) : SmcRewriteRule Sig :=
  SmcRewriteRule.ofLocal
    (scalarFragment s 3 [⟨.const s (Sig.ring s).one, [], [1]⟩, ⟨.mul s, ports swap 0 1, [2]⟩]
      [0] (exits shared 2 1))
    (scalarFragment s 3 (kept shared ⟨.const s (Sig.ring s).one, [], [1]⟩ ++
      [⟨.copy s 1, [0], [2]⟩]) [0] (exits shared 2 1))
    1 (by
      cases swap <;> cases shared <;>
      · simp only [ruleShape, ruleSide, scalarFragment, wfGraded, ofHg_toHg, ports, kept, exits,
          Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
          eq_self, decide_true]
        rfl) (by
      intro r v d
      cases Sig.decEqRegime s r with
      | isTrue h =>
        subst r
        cases swap <;> cases shared <;>
        simp [observe, scalarFragment, ports, kept, exits, tangent, clearTargets, step, slopes,
          differential, Monomial.value, shear, Slope.atPoint, List.foldlM_cons, constRow, copyRow,
          (Sig.ring s).mul_zero, (Sig.ring s).one_mul,
          (Sig.ring s).mul_one, (Sig.ring s).zero_add, (Sig.ring s).add_zero]
      | isFalse h =>
        cases swap <;> cases shared <;>
        simp [observe, scalarFragment, ports, kept, exits, tangent, clearTargets, step, slopes,
          differential, Monomial.value, shear, Slope.atPoint, List.foldlM_cons, constRow, copyRow,
          h, (Sig.ring r).zero_mul, (Sig.ring r).zero_add,
          (Sig.ring r).add_zero])

/-- A product with a literal zero is a literal zero, and the other factor
loses this reader. Over declarations that forbid dropping it, the shape check
of `redeclare` refuses the instance. -/
@[expose] def mulZeroRule (s : Sig.Regime) (swap shared : Bool) : SmcRewriteRule Sig :=
  SmcRewriteRule.ofLocal
    (scalarFragment s 3 [⟨.const s (Sig.ring s).zero, [], [1]⟩, ⟨.mul s, ports swap 0 1, [2]⟩]
      [0] (exits shared 2 1))
    (scalarFragment s 3 (kept shared ⟨.const s (Sig.ring s).zero, [], [1]⟩ ++
      [⟨.const s (Sig.ring s).zero, [], [2]⟩]) [0] (exits shared 2 1))
    1 (by
      cases swap <;> cases shared <;>
      · simp only [ruleShape, ruleSide, scalarFragment, wfGraded, ofHg_toHg, ports, kept, exits,
          Bool.cond_true, Bool.cond_false, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
          eq_self, decide_true]
        rfl) (by
      intro r v d
      cases Sig.decEqRegime s r with
      | isTrue h =>
        subst r
        cases swap <;> cases shared <;>
        simp [observe, scalarFragment, ports, kept, exits, tangent, clearTargets, step, slopes,
          differential, Monomial.value, shear, Slope.atPoint, List.foldlM_cons, constRow,
          (Sig.ring s).mul_zero, (Sig.ring s).zero_mul, (Sig.ring s).zero_add,
          (Sig.ring s).add_zero]
      | isFalse h =>
        cases swap <;> cases shared <;>
        simp [observe, scalarFragment, ports, kept, exits, tangent, clearTargets, step, slopes,
          differential, Monomial.value, shear, Slope.atPoint, List.foldlM_cons, constRow, h,
          (Sig.ring r).zero_mul, (Sig.ring r).zero_add,
          (Sig.ring r).add_zero])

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

/-- A literal nobody reads. -/
@[expose] def deadConstRule (s : Sig.Regime) (c : Sig.Carrier s) : SmcRewriteRule Sig :=
  deadPureEdgeRule (List.replicate 1 ⟨.alg s, .omega, .pub⟩) ⟨.const s c, [], [0]⟩
    (by simp only [ruleShape, ruleSide, wfGraded, ofHg_toHg, List.nil_append, List.all_nil,
      eq_self, decide_true]; rfl) rfl

/-- A unary copy nobody reads. -/
@[expose] def deadCopyRule (s : Sig.Regime) : SmcRewriteRule Sig :=
  deadPureEdgeRule (List.replicate 2 ⟨.alg s, .omega, .pub⟩) ⟨.copy s 1, [0], [1]⟩
    (by simp only [ruleShape, ruleSide, wfGraded, ofHg_toHg, List.cons_append, List.nil_append,
      List.all_cons, List.all_nil, eq_self, decide_true]; rfl) rfl

@[expose] def deadNegRule (s : Sig.Regime) : SmcRewriteRule Sig :=
  deadPureEdgeRule (List.replicate 2 ⟨.alg s, .omega, .pub⟩) ⟨.neg s, [0], [1]⟩
    (by simp only [ruleShape, ruleSide, wfGraded, ofHg_toHg, List.cons_append, List.nil_append,
      List.all_cons, List.all_nil, eq_self, decide_true]; rfl) rfl

@[expose] def deadAddRule (s : Sig.Regime) : SmcRewriteRule Sig :=
  deadPureEdgeRule (List.replicate 3 ⟨.alg s, .omega, .pub⟩) ⟨.add s, [0,1], [2]⟩
    (by simp only [ruleShape, ruleSide, wfGraded, ofHg_toHg, List.cons_append, List.nil_append,
      List.all_cons, List.all_nil, eq_self, decide_true]; rfl) rfl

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
    (toOptic #[] (mulUnitRule (Sig := Sig) s false false).lhs).residuals = [1,0] ∧
    (toOptic #[] (mulUnitRule (Sig := Sig) s false false).rhs).residuals = [] :=
  eraseTape _ _ rfl rfl

end Aurora.Rewrite
end
