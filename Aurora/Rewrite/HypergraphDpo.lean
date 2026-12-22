module
public import Aurora.Rewrite.HypergraphMatch
public import Aurora.Rewrite.HypergraphRename
public import Aurora.Rewrite.HypergraphOrder
public import Aurora.Rewrite.HypergraphSplice
public import Aurora.Core.OpenHypergraph.OpticSound

/-! # Convex replacement of graded open hypergraphs

We use a sparse representative of the two pushouts. The complement keeps
host wire addresses stable. The interface is identified pointwise, private
slots are recycled only within the hole and any excess RHS slots are fresh.
Unreferenced slots remain allocated, preserving external mask indices.
-/
set_option backward.match.sparseCases false
public section
namespace Aurora.Rewrite
open Aurora.Core.Syntax Aurora.Core.OpenHypergraph
variable {Sig : AlgSig}

structure SmcRewriteMatch where
  w : List Nat
  x : List Nat

namespace Dpo

@[expose] def embedding (host : HNet Sig) (m : SmcRewriteMatch) : Nat → Nat :=
  let ws := m.w.toArray
  fun i => ws.getD i (host.wires.length + (i - ws.size))

@[expose] def glue (host : HNet Sig) (m : SmcRewriteMatch) (rhs : HNet Sig)
    (a c : List (HEdge Sig)) : HNet Sig :=
  { host with
    wires := host.wires ++ rhs.wires.drop m.w.length
    edges := a ++ (renameBlock rhs (embedding host m)).edges ++ c }

/-- The context may mention only interface wires of the image. The
complement includes both outer legs and every surviving incidence. -/
@[expose] def contextOK (host : HNet Sig) (m : SmcRewriteMatch) (l : HNet Sig)
    (a c : List (HEdge Sig)) : Bool :=
  let boundary := l.inputs ++ l.outputs
  let kept := host.inputs ++ host.outputs ++ host.padInputs ++
    (a ++ c).flatMap (fun e => e.srcs ++ e.tgts)
  kept.all (fun w => decide (w ∉ m.w ∨ w ∈ boundary))

/-- One consumer per definition around the hole, before and after. This is
the monogamy of an explicit-copy diagram. A net that reads an unrestricted
wire at several ports fails it and is still rewritten: the replacement
theorem needs the frame conditions, and the grades of the result are
checked again. -/
@[expose] def monogamousContext (host out l : HNet Sig) (a c : List (HEdge Sig)) : Bool :=
  decide (host.inputs ++ l.outputs).Nodup &&
  decide (host.outputs ++ l.inputs ++ (a ++ c).flatMap HEdge.srcs).Nodup &&
  decide (readPorts host).Nodup && decide (readPorts out).Nodup

@[expose] def admissible (host : HNet Sig) (rule : SmcRewriteRule Sig)
    (m : SmcRewriteMatch) (a mid c : List (HEdge Sig)) : Bool :=
  let f := embedding host m
  let l := renameBlock rule.lhs f
  let b := renameBlock rule.rhs f
  let out := glue host m rule.rhs a c
  wfGraded (toHg host) && isConvexSubgraphMorphism rule.lhs host m.w m.x &&
    contextOK host m l a c &&
    (List.range rule.rhs.wires.length).all (fun i =>
      decide (out.wires.toArray[f i]? = rule.rhs.wires.toArray[i]?)) &&
    checkedRenaming rule.lhs f && checkedRenaming rule.rhs f &&
    decide (mid = l.edges) &&
    frame a c host.inputs host.outputs l && frame a c host.inputs host.outputs b &&
    wfGraded (toHg out)

end Dpo
open Dpo

/-- Match IDs refer to the original schedule, before commuting independent
edges. A rejected match never publishes a partially rewritten net. -/
@[expose] def applySmcRewrite (host : HNet Sig) (rule : SmcRewriteRule Sig)
    (m : SmcRewriteMatch) : Option (HNet Sig) := do
  let (a,mid,c) ← groupMatch host.edges m.x
  if admissible host rule m a mid c then some (glue host m rule.rhs a c) else none

/-- The same step in a diagram with explicit copying only. -/
@[expose] def monogamousStep (host : HNet Sig) (rule : SmcRewriteRule Sig)
    (m : SmcRewriteMatch) : Bool :=
  match groupMatch host.edges m.x with
  | some (a,_,c) =>
    monogamousContext host (glue host m rule.rhs a c)
      (renameBlock rule.lhs (embedding host m)) a c
  | none => false

namespace Dpo

/-- Exact allocation on each leg of the span. Old slots are never
renumbered. The private tail occupies consecutive fresh addresses. -/
theorem embedding_spec (host : HNet Sig) (m : SmcRewriteMatch) :
    (∀ i (h : i < m.w.length), embedding host m i = m.w[i]) ∧
    (∀ j, embedding host m (m.w.length + j) = host.wires.length + j) := by
  constructor
  · intro i h
    simp [embedding, Array.getD_eq_getD_getElem?, h]
  · intro j
    simp [embedding, Array.getD_eq_getD_getElem?]

/-- Every occurrence in the complement survives, including multiple
equal operations. An address in the matched image can appear in the context
only through the interface. -/
theorem complement {host out : HNet Sig} {rule : SmcRewriteRule Sig} {m : SmcRewriteMatch}
    (ok : applySmcRewrite host rule m = some out) :
    let f := embedding host m
    let l := renameBlock rule.lhs f
    out.wires = host.wires ++ rule.rhs.wires.drop m.w.length ∧
    (∀ i, i < rule.rhs.wires.length → out.wires[f i]? = rule.rhs.wires[i]?) ∧
    ((host.edges.zipIdx.filter (fun p => m.x.contains p.2)).map Prod.fst).Perm l.edges ∧
    checkedRenaming rule.lhs f = true ∧ checkedRenaming rule.rhs f = true ∧
    ∃ a c, groupMatch host.edges m.x = some (a,l.edges,c) ∧
      out.edges = a ++ (rule.rhs.edges.map (rewire f)) ++ c ∧
      ((host.edges.zipIdx.filter (fun p => !m.x.contains p.2)).map Prod.fst).Perm (a ++ c) ∧
      ∀ i ∈ host.inputs ++ host.outputs ++ host.padInputs ++
          (a ++ c).flatMap (fun e => e.srcs ++ e.tgts),
        i ∈ m.w → i ∈ l.inputs ++ l.outputs := by
  unfold applySmcRewrite at ok
  obtain ⟨⟨a,mid,c⟩,group,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok
  · next valid =>
    cases ok
    simp only [admissible, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,ctx⟩,typed⟩,hl⟩,hb⟩,same⟩,_⟩,_⟩,_⟩ := valid
    subst mid
    obtain ⟨inside,rest⟩ := groupMatch_partition group
    simp only [contextOK, List.all_eq_true, decide_eq_true_eq] at ctx
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, List.getElem?_toArray] at typed
    exact ⟨rfl,typed,inside,hl,hb,a,c,group,rfl,rest,
      fun i hi mem => (ctx i hi).resolve_left (fun missing => missing mem)⟩
  · contradiction

/-- For an explicit-copy step both legs of the context are injective and
each definition keeps one consumer. -/
theorem complement_monogamous {host out : HNet Sig} {rule : SmcRewriteRule Sig}
    {m : SmcRewriteMatch} (ok : applySmcRewrite host rule m = some out)
    (mono : monogamousStep host rule m = true) :
    let l := renameBlock rule.lhs (embedding host m)
    ∃ a c, groupMatch host.edges m.x = some (a,l.edges,c) ∧
      (host.inputs ++ l.outputs).Nodup ∧
      (host.outputs ++ l.inputs ++ (a ++ c).flatMap HEdge.srcs).Nodup ∧
      (readPorts host).Nodup ∧ (readPorts out).Nodup := by
  obtain ⟨_,_,_,_,_,a,c,group,edges,_⟩ := complement ok
  have glued : out = glue host m rule.rhs a c := by
    unfold applySmcRewrite at ok
    rw [group] at ok
    simp only [Option.bind_eq_bind, Option.bind_some] at ok
    split at ok
    · exact (Option.some.inj ok).symm
    · contradiction
  simp only [monogamousStep, group, monogamousContext, Bool.and_eq_true,
    decide_eq_true_eq, ← glued] at mono
  exact ⟨a,c,group,mono.1.1.1,mono.1.1.2,mono.1.2,mono.2⟩

/-- Observe the whole output boundary, including evaluation failure. -/
@[expose] def result (r : Sig.Regime) (net : HNet Sig) (x : List (Sig.Carrier r))
    (dx : RegimeAssign Sig r) :=
  (evalRegime r net x).map fun u =>
    (net.outputs.map u, net.outputs.map (jvpRegime r net u dx))

theorem replay_result {host out : HNet Sig} {rule : SmcRewriteRule Sig} {m : SmcRewriteMatch}
    (ok : applySmcRewrite host rule m = some out) :
    out.inputs = host.inputs ∧ out.outputs = host.outputs ∧ out.padInputs = host.padInputs ∧
    wfGraded (toHg out) = true ∧ isConvexSubgraphMorphism rule.lhs host m.w m.x = true ∧
    wfGraded (toHg host) = true ∧
    ∀ (r : Sig.Regime) (x : List (Sig.Carrier r)) (dx : RegimeAssign Sig r),
      result r out x dx = result r host x dx := by
  unfold applySmcRewrite at ok
  obtain ⟨⟨a,mid,c⟩,group,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok
  · next valid =>
    cases ok
    simp only [admissible, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨grade,convex⟩, _⟩, _⟩, hl⟩, hb⟩, same⟩, fl⟩, fb⟩, wf⟩ := valid
    subst mid
    refine ⟨rfl,rfl,rfl,wf,convex,grade,?_⟩
    intro r x dx
    let f := embedding host m
    let l := renameBlock rule.lhs f
    let b := renameBlock rule.rhs f
    have outs : l.outputs = b.outputs := by
      have shape := rule.valid
      simp only [ruleShape, Bool.and_eq_true, beq_iff_eq] at shape
      exact congrArg (List.map f) shape.1.1.1.1.1.1.2
    have eq (u d : RegimeAssign Sig r) : observe r l u d = observe r b u d :=
      (observe_rename hl r u d).trans
        ((rule.local_eq r _ _).trans (observe_rename hb r u d).symm)
    let start := scatter (Sig.ring r) host.inputs x
    let seed := scatter (Sig.ring r) host.inputs (host.inputs.map dx)
    by_cases len : x.length = host.inputs.length
    · simp only [result, evalRegime, glue, len, ↓reduceIte]
      rw [(groupMatch_sound group r start dx).1]
      cases ev : (a ++ l.edges ++ c).foldlM (step r) start with
      | none =>
        cases run : (a ++ b.edges ++ c).foldlM (step r) start with
        | none => rfl
        | some u =>
          obtain ⟨v,hv,_⟩ := splice fb fl outs.symm (fun p q => (eq p q).symm) start u dx run
          cases ev.symm.trans hv
      | some v =>
        obtain ⟨u,hu,same⟩ := splice fl fb outs eq start v dx ev
        rw [hu]
        refine congrArg some (Prod.ext (List.map_congr_left ?_) (List.map_congr_left ?_))
        · exact fun i hi => (same i hi).1.symm
        · intro i hi
          exact (same i hi).2.symm.trans (congrFun (groupMatch_sound group r v seed).2.symm i)
    · simp only [result, evalRegime, glue, len, ↓reduceIte, Option.map_none]
  · contradiction

/-- Pointwise readback for clients that already have a successful
execution. This is derived from the stronger equality including failures. -/
theorem replay {host out : HNet Sig} {rule : SmcRewriteRule Sig} {m : SmcRewriteMatch}
    (ok : applySmcRewrite host rule m = some out) :
    out.inputs = host.inputs ∧ out.outputs = host.outputs ∧ out.padInputs = host.padInputs ∧
    wfGraded (toHg out) = true ∧ isConvexSubgraphMorphism rule.lhs host m.w m.x = true ∧
    ∀ (r : Sig.Regime) (x : List (Sig.Carrier r)) (v dx : RegimeAssign Sig r),
      evalRegime r host x = some v →
      ∃ v', evalRegime r out x = some v' ∧ ∀ i ∈ host.outputs,
        v i = v' i ∧ jvpRegime r host v dx i = jvpRegime r out v' dx i := by
  obtain ⟨ins,outs,pads,wf,convex,_,run⟩ := replay_result ok
  refine ⟨ins,outs,pads,wf,convex,?_⟩
  intro r x v dx ev
  have eq := run r x dx
  simp only [result, ev, Option.map_some, outs] at eq
  obtain ⟨u,hu,e⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨primal,tan⟩ := Prod.mk.inj e
  exact ⟨u,hu,fun i hi => ⟨List.map_inj_left.mp primal.symm i hi,
    List.map_inj_left.mp tan.symm i hi⟩⟩

end Dpo

/-- Successful replacement preserves the original input, output and pad
legs, every observed primal value and every output derivative. Each
surviving blind pad has exactly one read, including external reads. -/
theorem applySmcRewrite_sound {host out : HNet Sig} {rule : SmcRewriteRule Sig}
    {m : SmcRewriteMatch} (source : wfGraded (toHg host) = true)
    (ok : applySmcRewrite host rule m = some out) :
    wfGraded (toHg out) = true ∧ out.inputs = host.inputs ∧ out.outputs = host.outputs ∧
    out.padInputs = host.padInputs ∧ out.padInputs.Nodup ∧
    (∀ e ∈ out.edges, ∀ r holder tag ph, e.op = .blindCommit r holder tag ph →
      ∃ msg pad, e.srcs = [msg,pad] ∧ pad ∈ out.padInputs ∧
        out.wires[pad]? = some ⟨.alg r, .linExact, .hid⟩ ∧ (readPorts out).count pad = 1) ∧
    ∀ (r : Sig.Regime) (x : List (Sig.Carrier r)) (v dx : RegimeAssign Sig r),
      evalRegime r host x = some v →
      ∃ v', evalRegime r out x = some v' ∧ out.outputs.map v' = host.outputs.map v ∧
        out.outputs.map (jvpRegime r out v' dx) = host.outputs.map (jvpRegime r host v dx) := by
  obtain ⟨ins,outs,pads,wf,_,run⟩ := replay ok
  have nd : out.padInputs.Nodup := pads.symm ▸ (blindPads_linExact_once host source).1
  have each := (blindPads_count out wf).2
  refine ⟨wf,ins,outs,pads,nd,each,?_⟩
  intro r x v dx ev
  obtain ⟨u,hu,agree⟩ := run r x v dx ev
  rw [outs]
  exact ⟨u, hu, List.map_congr_left (fun i hi => (agree i hi).1.symm),
    List.map_congr_left (fun i hi => (agree i hi).2.symm)⟩

/-- Two actual executions of the emitted reverse programs. Each mask may
choose a different tape layout and a different tape length. -/
theorem applySmcRewrite_optic_vjp_sound {host out : HNet Sig} {rule : SmcRewriteRule Sig}
    {m : SmcRewriteMatch} (wf : wfGraded (toHg host) = true)
    (ok : applySmcRewrite host rule m = some out) (r : Sig.Regime)
    (mask mask' : CutMask) (x : List (Sig.Carrier r)) (v dx q : RegimeAssign Sig r)
    (ev : evalRegime r host x = some v) :
    ∃ u g g', evalRegime r out x = some u ∧
      evalRegime r (toOptic mask host).rev
        (((toOptic mask host).residuals.map v) ++ host.outputs.map q) = some g ∧
      evalRegime r (toOptic mask' out).rev
        (((toOptic mask' out).residuals.map u) ++ out.outputs.map q) = some g' ∧
      dotPorts r host.inputs g dx = dotPorts r host.inputs g' dx := by
  obtain ⟨_,ins,outs,_,_,_,run⟩ := applySmcRewrite_sound wf ok
  obtain ⟨u,hu,_,eq⟩ := run r x v dx ev
  obtain ⟨g,hg,h⟩ := reverse_correct r mask host v dx q
  obtain ⟨g',hg',h'⟩ := reverse_correct r mask' out u dx q
  refine ⟨u,g,g',hu,hg,hg',?_⟩
  rw [ins, outs] at h'
  rw [outs] at eq
  rw [← h, ← h']
  simp only [dotPorts]
  generalize (Sig.ring r).zero = z
  generalize host.outputs = ws at eq ⊢
  induction ws generalizing z with
  | nil => rfl
  | cons i ws ih =>
    simp only [List.map_cons, List.cons.injEq] at eq
    rw [List.foldl_cons, List.foldl_cons, eq.1]
    exact ih _ eq.2

end Aurora.Rewrite
end
