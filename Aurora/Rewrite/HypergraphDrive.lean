module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0).
-/

public import Aurora.Rewrite.HypergraphFind
public import Aurora.Rewrite.HypergraphElementary
public import Aurora.Rewrite.HypergraphKaratsuba

/-! # Driving rules to a normal form

A step is a rule together with the match the finder returned for it. The
driver records its steps, and the record replays through `applySmcRewrite`
alone, so a trace is a certificate independent of the search.

Termination uses a heat in the sense of Guiraud, "Termination orders for
3-dimensional rewriting", section 5, with one-point current sets: each edge
produces a constant heat in the monoid `Nat × Nat` under the lexicographic
order, namely its number of tape references and one. Addition there is
strictly monotone, which is all that section asks of the heat monoid. No
rule of this development duplicates or permutes its context, so currents are
not needed to orient them. A single natural number would not do: the
convolution rules trade one edge for many while removing multiplications.
-/

set_option backward.match.sparseCases false
public section
namespace Aurora.Rewrite
open Aurora.Core.Syntax Aurora.Core.OpenHypergraph Dpo
variable {Sig : AlgSig}

/-! ## Observational equality of two nets -/

/-- The same three boundary legs, and for every regime, input list and
direction the same primal outputs and output tangents, failure included. -/
structure SameObservation (a b : HNet Sig) : Prop where
  inputs : b.inputs = a.inputs
  outputs : b.outputs = a.outputs
  pads : b.padInputs = a.padInputs
  result : ∀ (r : Sig.Regime) (x : List (Sig.Carrier r)) (dx : RegimeAssign Sig r),
    result r b x dx = result r a x dx

theorem SameObservation.refl (a : HNet Sig) : SameObservation a a :=
  ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩

theorem SameObservation.trans {a b c : HNet Sig} (h : SameObservation a b)
    (k : SameObservation b c) : SameObservation a c :=
  ⟨k.inputs.trans h.inputs, k.outputs.trans h.outputs, k.pads.trans h.pads,
    fun r x dx => (k.result r x dx).trans (h.result r x dx)⟩

theorem applySmcRewrite_observation {host out : HNet Sig} {rule : SmcRewriteRule Sig}
    {m : SmcRewriteMatch} (ok : applySmcRewrite host rule m = some out) :
    SameObservation host out := by
  obtain ⟨ins,outs,pads,_,_,_,run⟩ := replay_result ok
  exact ⟨ins,outs,pads,run⟩

/-- Every successful primal run of the first net is a run of the second
with the same outputs and the same output tangent in every direction. -/
theorem SameObservation.forward {host out : HNet Sig} (same : SameObservation host out)
    {r : Sig.Regime} {x : List (Sig.Carrier r)} {v : RegimeAssign Sig r}
    (dx : RegimeAssign Sig r) (ev : evalRegime r host x = some v) :
    ∃ v', evalRegime r out x = some v' ∧ out.outputs.map v' = host.outputs.map v ∧
      out.outputs.map (jvpRegime r out v' dx) = host.outputs.map (jvpRegime r host v dx) := by
  have eq := same.result r x dx
  simp only [Dpo.result, ev, Option.map_some] at eq
  obtain ⟨u,hu,e⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨primal,tan⟩ := Prod.mk.inj e
  exact ⟨u,hu,primal,tan⟩

/-- The two emitted reverse programs, each under its own cut mask and tape
layout, pair identically with every input direction. -/
theorem SameObservation.vjp {host out : HNet Sig} (same : SameObservation host out)
    (r : Sig.Regime) (mask mask' : CutMask) (x : List (Sig.Carrier r))
    (v dx q : RegimeAssign Sig r) (ev : evalRegime r host x = some v) :
    ∃ u g g', evalRegime r out x = some u ∧
      evalRegime r (toOptic mask host).rev
        (((toOptic mask host).residuals.map v) ++ host.outputs.map q) = some g ∧
      evalRegime r (toOptic mask' out).rev
        (((toOptic mask' out).residuals.map u) ++ out.outputs.map q) = some g' ∧
      dotPorts r host.inputs g dx = dotPorts r host.inputs g' dx := by
  obtain ⟨u,hu,_,eq⟩ := same.forward dx ev
  obtain ⟨g,hg,h⟩ := reverse_correct r mask host v dx q
  obtain ⟨g',hg',h'⟩ := reverse_correct r mask' out u dx q
  refine ⟨u,g,g',hu,hg,hg',?_⟩
  rw [same.inputs, same.outputs] at h'
  rw [same.outputs] at eq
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

/-! ## Recorded steps -/

structure RewriteStep (Sig : AlgSig) where
  rule : SmcRewriteRule Sig
  site : SmcRewriteMatch

@[expose] def replaySteps (host : HNet Sig) (steps : List (RewriteStep Sig)) :
    Option (HNet Sig) :=
  steps.foldlM (fun n s => applySmcRewrite n s.rule s.site) host

theorem replaySteps_observation {host out : HNet Sig} {steps : List (RewriteStep Sig)}
    (ok : replaySteps host steps = some out) : SameObservation host out := by
  induction steps generalizing host with
  | nil => cases ok; exact .refl _
  | cons s steps ih =>
    rw [replaySteps, List.foldlM_cons] at ok
    obtain ⟨mid,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    exact (applySmcRewrite_observation first).trans (ih rest)

theorem replaySteps_graded {host out : HNet Sig} {steps : List (RewriteStep Sig)}
    (wf : wfGraded (toHg host) = true) (ok : replaySteps host steps = some out) :
    wfGraded (toHg out) = true := by
  induction steps generalizing host with
  | nil => cases ok; exact wf
  | cons s steps ih =>
    rw [replaySteps, List.foldlM_cons] at ok
    obtain ⟨mid,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    exact ih (replay_result first).2.2.2.1 rest

/-! ## One step and the bounded driver -/

/-- The first rule, in list order, with a match the replacement accepts. -/
@[expose] def firstStep (rules : List (SmcRewriteRule Sig)) (host : HNet Sig) :
    Option (RewriteStep Sig × HNet Sig) :=
  rules.findSome? fun rule =>
    match findMatch? host rule with
    | none => none
    | some m => (applySmcRewrite host rule m).map fun out => (⟨rule,m⟩, out)

theorem firstStep_spec {rules : List (SmcRewriteRule Sig)} {host out : HNet Sig}
    {s : RewriteStep Sig} (h : firstStep rules host = some (s,out)) :
    s.rule ∈ rules ∧ applySmcRewrite host s.rule s.site = some out := by
  obtain ⟨rule,mem,hit⟩ := List.exists_of_findSome?_eq_some h
  split at hit
  · cases hit
  · obtain ⟨o,ok,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    exact ⟨mem,ok⟩

theorem firstStep_none {rules : List (SmcRewriteRule Sig)} {host : HNet Sig}
    (h : firstStep rules host = none) : ∀ rule ∈ rules, findMatch? host rule = none := by
  intro rule mem
  have miss := List.findSome?_eq_none_iff.mp h rule mem
  split at miss
  · assumption
  · next m found =>
    obtain ⟨out,ok⟩ := findMatch?_sound found
    simp [ok] at miss

/-- Rules may depend on the net, since a rule fixes its constants. -/
abbrev RuleSource (Sig : AlgSig) := HNet Sig → List (SmcRewriteRule Sig)

/-- At most `fuel` steps. Returns the last net and the steps in order. -/
@[expose] def drive (rules : RuleSource Sig) : Nat → HNet Sig → HNet Sig × List (RewriteStep Sig)
  | 0, host => (host, [])
  | fuel+1, host =>
    match firstStep (rules host) host with
    | none => (host, [])
    | some (s,out) =>
      let r := drive rules fuel out
      (r.1, s :: r.2)

theorem drive_replays (rules : RuleSource Sig) (fuel : Nat) (host : HNet Sig) :
    replaySteps host (drive rules fuel host).2 = some (drive rules fuel host).1 := by
  induction fuel generalizing host with
  | zero => rfl
  | succ fuel ih =>
    rw [drive]
    split
    · rfl
    · next s out found =>
      simp only [replaySteps, List.foldlM_cons, (firstStep_spec found).2]
      exact ih out

/-- The driver preserves the observable semantics of every net, under every
rule source and every budget: boundary, values, tangents and failure. -/
theorem drive_observation (rules : RuleSource Sig) (fuel : Nat) (host : HNet Sig) :
    SameObservation host (drive rules fuel host).1 :=
  replaySteps_observation (drive_replays rules fuel host)

theorem drive_graded (rules : RuleSource Sig) (fuel : Nat) {host : HNet Sig}
    (wf : wfGraded (toHg host) = true) : wfGraded (toHg (drive rules fuel host).1) = true :=
  replaySteps_graded wf (drive_replays rules fuel host)

/-- The statement of `applySmcRewrite_sound` for a whole run. -/
theorem drive_sound (rules : RuleSource Sig) (fuel : Nat) {host : HNet Sig}
    (wf : wfGraded (toHg host) = true) :
    let out := (drive rules fuel host).1
    wfGraded (toHg out) = true ∧ out.inputs = host.inputs ∧ out.outputs = host.outputs ∧
    out.padInputs = host.padInputs ∧
    ∀ (r : Sig.Regime) (x : List (Sig.Carrier r)) (v dx : RegimeAssign Sig r),
      evalRegime r host x = some v →
      ∃ v', evalRegime r out x = some v' ∧ out.outputs.map v' = host.outputs.map v ∧
        out.outputs.map (jvpRegime r out v' dx) = host.outputs.map (jvpRegime r host v dx) :=
  have same := drive_observation rules fuel host
  ⟨drive_graded rules fuel wf, same.inputs, same.outputs, same.pads,
    fun _ _ _ dx ev => same.forward dx ev⟩

theorem drive_vjp_sound (rules : RuleSource Sig) (fuel : Nat) (host : HNet Sig)
    (r : Sig.Regime) (mask mask' : CutMask) (x : List (Sig.Carrier r))
    (v dx q : RegimeAssign Sig r) (ev : evalRegime r host x = some v) :
    let out := (drive rules fuel host).1
    ∃ u g g', evalRegime r out x = some u ∧
      evalRegime r (toOptic mask host).rev
        (((toOptic mask host).residuals.map v) ++ host.outputs.map q) = some g ∧
      evalRegime r (toOptic mask' out).rev
        (((toOptic mask' out).residuals.map u) ++ out.outputs.map q) = some g' ∧
      dotPorts r host.inputs g dx = dotPorts r host.inputs g' dx :=
  (drive_observation rules fuel host).vjp r mask mask' x v dx q ev

/-! ## Heat -/

/-- Twice the number of scalar multiplications, as tape references of the
tangent program. -/
@[expose] def tapeReads (es : List (HEdge Sig)) : Nat :=
  ((ss es).filterMap OSt.resW).length

/-- Tape references first, then edges. -/
@[expose] def heat (n : HNet Sig) : Nat × Nat := (tapeReads n.edges, n.edges.length)

/-- The right-hand side is strictly cooler in the lexicographic order. -/
@[expose] def cools (rule : SmcRewriteRule Sig) : Bool :=
  let l := heat rule.lhs
  let r := heat rule.rhs
  decide (r.1 < l.1) || (r.1 == l.1 && decide (r.2 < l.2))

theorem tapeReads_append (a b : List (HEdge Sig)) :
    tapeReads (a ++ b) = tapeReads a + tapeReads b := by
  simp only [tapeReads, ss, slopes, List.flatMap_append, List.filterMap_append,
    List.length_append]

theorem tapeReads_perm {a b : List (HEdge Sig)} (h : a.Perm b) : tapeReads a = tapeReads b :=
  ((h.flatMap_right _).filterMap _).length_eq

private theorem reads_term (f : Nat → Nat) (t : Nat) (m : Monomial Sig) :
    ((differential (f t) (Reindex.term f m)).filterMap OSt.resW).length =
      ((differential t m).filterMap OSt.resW).length := by
  cases m <;> rfl

private theorem reads_row (f : Nat → Nat) (t : Nat) (ms : List (Monomial Sig)) :
    (((ms.map (Reindex.term f)).flatMap (differential (f t))).filterMap OSt.resW).length =
      ((ms.flatMap (differential t)).filterMap OSt.resW).length := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, List.flatMap_cons, List.filterMap_append, List.length_append,
      reads_term, ih]

private theorem reads_rows (f : Nat → Nat) (rs : List (Nat × List (Monomial Sig))) :
    (((rs.map (Reindex.row f)).flatMap fun p => p.2.flatMap (differential p.1)).filterMap
        OSt.resW).length =
      ((rs.flatMap fun p => p.2.flatMap (differential p.1)).filterMap OSt.resW).length := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    simp only [List.map_cons, List.flatMap_cons, List.filterMap_append, List.length_append,
      Reindex.row, reads_row, ih]

/-- A checked renaming moves wire names and keeps every monomial's shape. -/
theorem tapeReads_rename {n : HNet Sig} {f : Nat → Nat} (h : checkedRenaming n f = true) :
    tapeReads (n.edges.map (rewire f)) = tapeReads n.edges := by
  simp only [checkedRenaming, Bool.and_eq_true, List.all_eq_true] at h
  have each := h.2
  generalize n.edges = es at each
  induction es with
  | nil => rfl
  | cons e es ih =>
    have ok := each e List.mem_cons_self
    simp only [Reindex.edgeOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    have tail := ih (fun x hx => each x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons, ← List.singleton_append, tapeReads_append, tail,
      ← List.singleton_append (l := es), tapeReads_append]
    congr 1
    simp only [tapeReads, ss, slopes, List.flatMap_cons, List.flatMap_nil, List.append_nil, ok.1]
    cases rows e with
    | none => rfl
    | some rs => exact reads_rows f rs

private theorem split_perm (es : List (HEdge Sig)) (x : List Nat) :
    (((es.zipIdx.filter (fun p => x.contains p.2)).map Prod.fst) ++
      ((es.zipIdx.filter (fun p => !x.contains p.2)).map Prod.fst)).Perm es := by
  have h := (List.filter_append_perm (fun p : HEdge Sig × Nat => x.contains p.2) es.zipIdx).map
    Prod.fst
  rw [List.map_append] at h
  have fst : es.zipIdx.map Prod.fst = es := by
    simp [List.zipIdx_map_fst]
  rwa [fst] at h

/-- Replacement exchanges exactly the heat of the two rule sides. -/
theorem applySmcRewrite_heat {host out : HNet Sig} {rule : SmcRewriteRule Sig}
    {m : SmcRewriteMatch} (ok : applySmcRewrite host rule m = some out) :
    (heat out).1 + (heat rule.lhs).1 = (heat host).1 + (heat rule.rhs).1 ∧
    (heat out).2 + (heat rule.lhs).2 = (heat host).2 + (heat rule.rhs).2 := by
  obtain ⟨_,_,inside,hl,hb,a,c,_,edges,rest,_⟩ := complement ok
  have whole := (split_perm host.edges m.x).symm.trans (inside.append rest)
  simp only [renameBlock] at whole
  constructor
  · simp only [heat]
    rw [edges, tapeReads_perm whole]
    simp only [tapeReads_append, tapeReads_rename hl, tapeReads_rename hb]
    omega
  · simp only [heat]
    rw [edges, whole.length_eq]
    simp only [List.length_append, List.length_map]
    omega

theorem applySmcRewrite_cools {host out : HNet Sig} {rule : SmcRewriteRule Sig}
    {m : SmcRewriteMatch} (cool : cools rule = true)
    (ok : applySmcRewrite host rule m = some out) :
    Prod.Lex (· < ·) (· < ·) (heat out) (heat host) := by
  obtain ⟨first,second⟩ := applySmcRewrite_heat ok
  simp only [cools, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at cool
  rw [Prod.lex_def]
  rcases cool with lt | ⟨eq,lt⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega⟩

/-! ## The unbounded driver -/

/-- Every rule the source can offer is cooling. -/
@[expose] def Cooling (rules : RuleSource Sig) : Prop :=
  ∀ host, ∀ rule ∈ rules host, cools rule = true

set_option linter.unusedVariables false in
/-- Rewrite until no rule of the source has an accepted match. -/
def normalize (rules : RuleSource Sig) (cool : Cooling rules) (host : HNet Sig) :
    HNet Sig × List (RewriteStep Sig) :=
  match h : firstStep (rules host) host with
  | none => (host, [])
  | some (s,out) =>
    let r := normalize rules cool out
    (r.1, s :: r.2)
termination_by heat host
decreasing_by
  exact applySmcRewrite_cools (cool host s.rule (firstStep_spec h).1) (firstStep_spec h).2

theorem normalize_none {rules : RuleSource Sig} (cool : Cooling rules) {host : HNet Sig}
    (h : firstStep (rules host) host = none) : normalize rules cool host = (host, []) := by
  rw [normalize]
  split
  · rfl
  · next eq => rw [h] at eq; cases eq

theorem normalize_some {rules : RuleSource Sig} (cool : Cooling rules) {host out : HNet Sig}
    {s : RewriteStep Sig} (h : firstStep (rules host) host = some (s,out)) :
    normalize rules cool host =
      ((normalize rules cool out).1, s :: (normalize rules cool out).2) := by
  rw [normalize]
  split
  · next eq => rw [h] at eq; cases eq
  · next eq =>
    rw [h] at eq
    cases eq
    rfl

private theorem cooler_wf :
    WellFounded (fun a b : HNet Sig => Prod.Lex (· < ·) (· < ·) (heat a) (heat b)) :=
  InvImage.wf heat (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

/-- The unbounded driver is the bounded one at every sufficiently large
budget, and it stops only at a net where no rule of the source has an
accepted match. Termination is by heat and uses no budget. -/
theorem normalize_spec (rules : RuleSource Sig) (cool : Cooling rules) (host : HNet Sig) :
    firstStep (rules (normalize rules cool host).1) (normalize rules cool host).1 = none ∧
    ∃ fuel, ∀ more, drive rules (fuel + more) host = normalize rules cool host := by
  induction host using cooler_wf.induction with
  | h host ih =>
    cases found : firstStep (rules host) host with
    | none =>
      rw [normalize_none cool found]
      refine ⟨found, 0, fun more => ?_⟩
      cases more with
      | zero => rfl
      | succ k => simp only [drive, found]
    | some p =>
      obtain ⟨s,out⟩ := p
      have lower := applySmcRewrite_cools (cool host s.rule (firstStep_spec found).1)
        (firstStep_spec found).2
      obtain ⟨normal,fuel,run⟩ := ih out lower
      rw [normalize_some cool found]
      refine ⟨normal, fuel+1, fun more => ?_⟩
      rw [show fuel + 1 + more = (fuel + more) + 1 by omega]
      simp only [drive, found, run more]

theorem normalize_observation (rules : RuleSource Sig) (cool : Cooling rules)
    (host : HNet Sig) : SameObservation host (normalize rules cool host).1 := by
  obtain ⟨_,fuel,run⟩ := normalize_spec rules cool host
  rw [← run 0]
  exact drive_observation rules _ host

theorem normalize_replays (rules : RuleSource Sig) (cool : Cooling rules) (host : HNet Sig) :
    replaySteps host (normalize rules cool host).2 = some (normalize rules cool host).1 := by
  obtain ⟨_,fuel,run⟩ := normalize_spec rules cool host
  rw [← run 0]
  exact drive_replays rules _ host

/-- At the normal form no rule with a covered left-hand side applies at any
match whatever, found or not. -/
theorem normalize_irreducible (rules : RuleSource Sig) (cool : Cooling rules)
    (host : HNet Sig) :
    let out := (normalize rules cool host).1
    ∀ rule ∈ rules out, Find.covered rule.lhs = true →
      ∀ m, applySmcRewrite out rule m = none :=
  fun rule mem cov m =>
    findMatch?_eq_none cov (firstStep_none (normalize_spec rules cool host).1 rule mem) m

/-! ## The nine rules cool -/

theorem scaleFusionRule_cools (s : Sig.Regime) (outer inner : Sig.Carrier s) :
    cools (scaleFusionRule s outer inner) = true := rfl

theorem addZeroRule_cools [Subsingleton Sig.Regime] (s : Sig.Regime) :
    cools (addZeroRule (Sig := Sig) s) = true := rfl

theorem scaledAddZeroRule_cools (s : Sig.Regime) (c : Sig.Carrier s) :
    cools (scaledAddZeroRule s c) = true := rfl

theorem mulUnitRule_cools (s : Sig.Regime) : cools (mulUnitRule (Sig := Sig) s) = true := rfl

/-- Deleting an edge removes its tape references and one edge. -/
theorem deadPureEdgeRule_cools (ws : List (WireDecl Sig)) (e : HEdge Sig)
    (valid : ruleShape ⟨ws, [e], e.srcs, [], []⟩ ⟨ws, [], e.srcs, [], []⟩ = true)
    (total : (rows e).isSome = true) : cools (deadPureEdgeRule ws e valid total) = true := by
  have lhs : heat (deadPureEdgeRule ws e valid total).lhs = (tapeReads [e], 1) := rfl
  have rhs : heat (deadPureEdgeRule ws e valid total).rhs = (0, 0) := rfl
  simp only [cools, lhs, rhs, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

theorem deadScaleRule_cools (s : Sig.Regime) (c : Sig.Carrier s) :
    cools (deadScaleRule s c) = true := deadPureEdgeRule_cools ..

theorem deadProductRule_cools (s : Sig.Regime) :
    cools (deadProductRule (Sig := Sig) s) = true := deadPureEdgeRule_cools ..

theorem karatsuba2Rule_cools (s : Sig.Regime) :
    cools (karatsuba2Rule (Sig := Sig) s) = true := by cbv

theorem karatsuba3Rule_cools (s : Sig.Regime) :
    cools (karatsuba3Rule (Sig := Sig) s) = true := by cbv

/-- The heats behind the two convolution orientations: fewer tape
references, more edges. -/
theorem karatsuba_heats (s : Sig.Regime) :
    heat (Karatsuba.school2 (Sig := Sig) s) = (8, 2) ∧
    heat (Karatsuba.fast2 (Sig := Sig) s) = (6, 15) ∧
    heat (Karatsuba.school3 (Sig := Sig) s) = (18, 5) ∧
    heat (Karatsuba.fast3 (Sig := Sig) s) = (12, 34) := by cbv

/-! ## Rule instances for a given net -/

/-- The operation that defines each declared wire, when it has one target. -/
@[expose] def producerOps (host : HNet Sig) : Array (Option (HOp Sig)) :=
  host.edges.foldl (fun a e =>
    match e.tgts with
    | [t] => a.setIfInBounds t (some e.op)
    | _ => a) (Array.replicate host.wires.length none)

@[expose] def fusionRule : HOp Sig × HOp Sig → Option (SmcRewriteRule Sig)
  | (.scale s outer, .scale s' inner) =>
    if h : s' = s then some (scaleFusionRule s outer (h ▸ inner)) else none
  | _ => none

@[expose] def opRules : HOp Sig → List (SmcRewriteRule Sig)
  | .scale s c => [scaledAddZeroRule s c, deadScaleRule s c]
  | .mul s => [mulUnitRule s, deadProductRule s]
  | .outer s 2 2 => [karatsuba2Rule s]
  | .outer s 3 3 => [karatsuba3Rule s]
  | _ => []

/-- Scale fusion for each adjacent pair of scalar actions that occurs, then
the rules keyed by a single operation, each instance once. -/
@[expose] def scalarRules : RuleSource Sig := fun host =>
  let producer := producerOps host
  let pairs := host.edges.filterMap fun e =>
    match e.srcs with
    | [a] => (producer.getD a none).map fun p => (e.op, p)
    | _ => none
  pairs.eraseDups.filterMap fusionRule ++ (host.edges.map HEdge.op).eraseDups.flatMap opRules

/-- In a single-regime signature a bare addition of zero is also a copy. -/
@[expose] def homogeneousRules [Subsingleton Sig.Regime] : RuleSource Sig := fun host =>
  ((host.edges.map HEdge.op).eraseDups.flatMap fun
    | .add s => [addZeroRule s]
    | _ => []) ++ scalarRules host

theorem scalarRules_cooling : Cooling (scalarRules (Sig := Sig)) := by
  intro host rule mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨p,_,hit⟩ := List.mem_filterMap.mp mem
    unfold fusionRule at hit
    split at hit
    · split at hit
      · cases hit
        exact scaleFusionRule_cools ..
      · cases hit
    · cases hit
  · obtain ⟨op,_,hit⟩ := List.mem_flatMap.mp mem
    unfold opRules at hit
    split at hit
    · rcases List.mem_cons.mp hit with rfl | hit
      · exact scaledAddZeroRule_cools ..
      · cases List.mem_singleton.mp hit
        exact deadScaleRule_cools ..
    · rcases List.mem_cons.mp hit with rfl | hit
      · exact mulUnitRule_cools ..
      · cases List.mem_singleton.mp hit
        exact deadProductRule_cools ..
    · cases List.mem_singleton.mp hit
      exact karatsuba2Rule_cools ..
    · cases List.mem_singleton.mp hit
      exact karatsuba3Rule_cools ..
    · cases hit

theorem homogeneousRules_cooling [Subsingleton Sig.Regime] :
    Cooling (homogeneousRules (Sig := Sig)) := by
  intro host rule mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨op,_,hit⟩ := List.mem_flatMap.mp mem
    split at hit
    · cases List.mem_singleton.mp hit
      exact addZeroRule_cools ..
    · cases hit
  · exact scalarRules_cooling host rule mem

/-- Every offered rule has all its left-hand wires on edges, so the finder is
complete for it and a normal form admits no step of it at all. -/
theorem scalarRules_covered (host : HNet Sig) :
    ∀ rule ∈ scalarRules host, Find.covered rule.lhs = true := by
  intro rule mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨p,_,hit⟩ := List.mem_filterMap.mp mem
    unfold fusionRule at hit
    split at hit
    · split at hit
      · cases hit
        rfl
      · cases hit
    · cases hit
  · obtain ⟨op,_,hit⟩ := List.mem_flatMap.mp mem
    unfold opRules at hit
    split at hit
    · rcases List.mem_cons.mp hit with rfl | hit
      · rfl
      · cases List.mem_singleton.mp hit
        rfl
    · rcases List.mem_cons.mp hit with rfl | hit
      · rfl
      · cases List.mem_singleton.mp hit
        rfl
    · cases List.mem_singleton.mp hit
      rfl
    · cases List.mem_singleton.mp hit
      rfl
    · cases hit

theorem homogeneousRules_covered [Subsingleton Sig.Regime] (host : HNet Sig) :
    ∀ rule ∈ homogeneousRules host, Find.covered rule.lhs = true := by
  intro rule mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨op,_,hit⟩ := List.mem_flatMap.mp mem
    split at hit
    · cases List.mem_singleton.mp hit
      rfl
    · cases hit
  · exact scalarRules_covered host rule mem

/-- With the standard rule sources the normal form is irreducible outright. -/
theorem normalize_scalar_irreducible (host : HNet Sig) :
    let out := (normalize scalarRules scalarRules_cooling host).1
    ∀ rule ∈ scalarRules out, ∀ m, applySmcRewrite out rule m = none :=
  fun rule mem m => normalize_irreducible scalarRules scalarRules_cooling host rule mem
    (scalarRules_covered _ rule mem) m

theorem normalize_homogeneous_irreducible [Subsingleton Sig.Regime] (host : HNet Sig) :
    let out := (normalize homogeneousRules homogeneousRules_cooling host).1
    ∀ rule ∈ homogeneousRules out, ∀ m, applySmcRewrite out rule m = none :=
  fun rule mem m => normalize_irreducible homogeneousRules homogeneousRules_cooling host rule mem
    (homogeneousRules_covered _ rule mem) m

end Aurora.Rewrite
end
