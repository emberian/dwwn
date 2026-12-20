module
public import Aurora.Core.OpenHypergraph.Optic
public import Aurora.Rewrite.Cert

/-! # Local equations for graded hypergraph replacement

The environment gives arbitrary incoming primal and tangent registers. Only the
fresh destinations start with zero tangent. Observing a block also observes
failure, so an unsupported primitive cannot disappear by dead-code removal.
-/
set_option backward.match.sparseCases false
public section
namespace Aurora.Rewrite
open Aurora.Core Aurora.Core.Syntax Aurora.Core.OpenHypergraph Aurora.Choreo
variable {Sig : AlgSig}

@[expose] def tangent (r : Sig.Regime) (es : List (HEdge Sig))
    (u d : RegimeAssign Sig r) : RegimeAssign Sig r :=
  ((slopes ⟨[], es, [], [], []⟩).map (Slope.atPoint r u)).foldl (shear (Sig.ring r)) d

@[expose] def clearTargets (r : Sig.Regime) (es : List (HEdge Sig))
    (d : RegimeAssign Sig r) : RegimeAssign Sig r :=
  fun w => if w ∈ es.flatMap HEdge.tgts then (Sig.ring r).zero else d w

@[expose] def observe (r : Sig.Regime) (n : HNet Sig) (v d : RegimeAssign Sig r) :=
  (n.edges.foldlM (step r) v).map fun u =>
    (n.outputs.map u, n.outputs.map (tangent r n.edges u (clearTargets r n.edges d)))

/-- Only active SSA addresses are vertices. A retired slot has neither a
definition nor a use. Grading and ordering ensure that every read belongs to
a definition. Equal port counts and injectivity then give one consumer per
definition, including the two external legs. -/
@[expose] def balanced (n : HNet Sig) : Bool :=
  n.inputs.length + (n.edges.flatMap HEdge.tgts).length == (readPorts n).length

/-- The affine exception to strict monogamy erases one dead polynomial edge
with no pad or output. -/
@[expose] def deadRemoval (a b : HNet Sig) : Bool :=
  match a.edges, b.edges with
  | [e], [] => a.outputs.isEmpty && a.padInputs.isEmpty && a.inputs == e.srcs && (rows e).isSome
  | _, _ => false

/-- Fan-out requires explicit copying. -/
@[expose] def ruleSide (n : HNet Sig) : Bool :=
  decide n.inputs.Nodup && decide (readPorts n).Nodup &&
  orderedFrom n.edges n.inputs && wfGraded (toHg n)

@[expose] def ruleShape (a b : HNet Sig) : Bool :=
  let left := a.wires.toArray
  let right := b.wires.toArray
  a.inputs == b.inputs && a.outputs == b.outputs && a.padInputs == b.padInputs &&
  a.inputs.all (· ∉ a.outputs) &&
  (a.inputs ++ a.outputs).all (fun w => decide (left[w]? = right[w]?)) &&
  ruleSide a && ruleSide b && ((balanced a && balanced b) || deadRemoval a b)

/-- The witness is a boundary valuation and its observable primal and tangent
trace. Transport keeps that trace, including the regime and failure flag. -/
@[expose] def netRewriteObj (Sig : AlgSig) : RewriteObj where
  ExprTy := HNet Sig
  Env := (r : Sig.Regime) × RegimeAssign Sig r × RegimeAssign Sig r
  Out := (r : Sig.Regime) × Option (List (Sig.Carrier r) × List (Sig.Carrier r))
  Wit _ := (r : Sig.Regime) × RegimeAssign Sig r × RegimeAssign Sig r ×
    Option (List (Sig.Carrier r) × List (Sig.Carrier r))
  eval n env := ⟨env.1, observe env.1 n env.2.1 env.2.2⟩
  ValidW n w := observe w.1 n w.2.1 w.2.2.1 = w.2.2.2
  costOf n := ⟨n.edges.length, ((slopes n).filterMap OSt.resW).length / 2,
    (slopes n).length + n.edges.length⟩

structure SmcRewriteRule (Sig : AlgSig) where
  lhs : HNet Sig
  rhs : HNet Sig
  valid : ruleShape lhs rhs = true
  cert : EquivCert3 (netRewriteObj Sig) lhs rhs

@[expose] def SmcRewriteRule.ofLocal (lhs rhs : HNet Sig) (deg : Nat)
    (valid : ruleShape lhs rhs = true)
    (eq : ∀ (r : Sig.Regime) (v d : RegimeAssign Sig r),
      observe r lhs v d = observe r rhs v d) : SmcRewriteRule Sig :=
  ⟨lhs, rhs, valid, {
    sem_eq := fun env => congrArg (Sigma.mk env.1) (eq env.1 env.2.1 env.2.2)
    pushWit := id
    pullWit := id
    pushWit_valid := fun w h => (eq w.1 w.2.1 w.2.2.1).symm.trans h
    pullWit_valid := fun w h => (eq w.1 w.2.1 w.2.2.1).trans h
    rbrDelta := RatBound.zero
    degOut := deg }⟩

theorem SmcRewriteRule.local_eq (rule : SmcRewriteRule Sig) (r : Sig.Regime)
    (v d : RegimeAssign Sig r) : observe r rule.lhs v d = observe r rule.rhs v d := by
  have h : (⟨r, observe r rule.lhs v d⟩ :
    (t : Sig.Regime) × Option (List (Sig.Carrier t) × List (Sig.Carrier t))) =
      ⟨r, observe r rule.rhs v d⟩ := rule.cert.sem_eq ⟨r,v,d⟩
  exact eq_of_heq (Sigma.mk.inj h).2

end Aurora.Rewrite
end
