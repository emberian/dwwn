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

Termination uses a weight in `Nat × Nat` under the lexicographic order:
the tape references of a net, then the sum of a constant per edge, one for
a unary copy and two for anything else. Replacement exchanges exactly the
weights of the two rule sides, so a rule whose right side is lighter makes
every host lighter. A constant per edge cannot orient a rule that duplicates
or permutes its context; none here does. A single natural number would not
do either: the convolution rules trade one edge for many while removing
multiplications.

The rules are written over unrestricted public wires. A rule source offers,
for each rule, its instances over the declarations found under the
structural candidates of its left side in the net at hand, so a rule
applies wherever the declared grades supply the reads of both sides.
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

/-- The first accepted match already computed the replacement. Keep that
net with its site instead of replaying the accepted DPO a second time. -/
private def trySite (host : HNet Sig) (rule : SmcRewriteRule Sig) (m : SmcRewriteMatch) :
    Option (RewriteStep Sig × HNet Sig) :=
  (applySmcRewrite host rule m).map fun out => (⟨rule, m⟩, out)

def firstStepFast (rules : List (SmcRewriteRule Sig)) (host : HNet Sig) :
    Option (RewriteStep Sig × HNet Sig) :=
  let ctx := Find.context host
  rules.findSome? fun rule =>
    Find.run host rule.lhs (fun ks f => ks.findSome? f) fun inc m =>
      m.bind fun site =>
        if Find.fits ctx inc rule.lhs site then trySite host rule site else none

@[csimp] theorem firstStep_csimp : @firstStep = @firstStepFast := by
  funext Sig rules host
  simp only [firstStepFast, firstStep]
  apply congrArg (List.findSome? · rules)
  funext rule
  rw [Find.run_eq host rule.lhs _ _ (fun ms => ms.findSome? (trySite host rule))]
  · unfold findMatch?
    generalize matchCandidates host rule.lhs = ms
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      rw [List.find?_cons, List.findSome?_cons]
      cases h : applySmcRewrite host rule m with
      | none => simpa only [trySite, h, Option.map_none, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte] using ih
      | some out => simp [trySite, h]
  · intro m
    cases m with
    | none => rfl
    | some m =>
      have ok := congrFun (Find.accepts_eq host rule) m
      cases h : applySmcRewrite host rule m with
      | none => simp [trySite, h]
      | some out =>
        simp only [Find.accepts, h, Option.isSome_some, Bool.and_true] at ok
        simp [ok, trySite, h]
  · intro ks f
    rw [← Array.findSome?_toList]
    generalize ks.toList = xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.findSome?_cons, List.flatMap_cons, List.findSome?_append, ih]
      cases (f x).findSome? (trySite host rule) <;> rfl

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

/-! ## Weight -/

/-- Twice the number of scalar multiplications, as tape references of the
tangent program. -/
@[expose] def tapeReads (es : List (HEdge Sig)) : Nat :=
  ((ss es).filterMap OSt.resW).length

/-- A unary copy weighs one and every other edge two, so trading an
operation for a copy is progress. -/
@[expose] def opWeight : HOp Sig → Nat
  | .copy _ 1 => 1
  | _ => 2

@[expose] def edgeWeight (es : List (HEdge Sig)) : Nat :=
  es.foldr (fun e n => opWeight e.op + n) 0

/-- Tape references first, then edge weight. -/
@[expose] def weight (n : HNet Sig) : Nat × Nat := (tapeReads n.edges, edgeWeight n.edges)

/-- The right-hand side is strictly lighter in the lexicographic order. -/
@[expose] def lighter (rule : SmcRewriteRule Sig) : Bool :=
  let l := weight rule.lhs
  let r := weight rule.rhs
  decide (r.1 < l.1) || (r.1 == l.1 && decide (r.2 < l.2))

theorem tapeReads_append (a b : List (HEdge Sig)) :
    tapeReads (a ++ b) = tapeReads a + tapeReads b := by
  simp only [tapeReads, ss, slopes, List.flatMap_append, List.filterMap_append,
    List.length_append]

theorem tapeReads_perm {a b : List (HEdge Sig)} (h : a.Perm b) : tapeReads a = tapeReads b :=
  ((h.flatMap_right _).filterMap _).length_eq

theorem edgeWeight_append (a b : List (HEdge Sig)) :
    edgeWeight (a ++ b) = edgeWeight a + edgeWeight b := by
  induction a with
  | nil => simp [edgeWeight]
  | cons e a ih =>
    simp only [edgeWeight, List.cons_append, List.foldr_cons] at ih ⊢
    omega

theorem edgeWeight_perm {a b : List (HEdge Sig)} (h : a.Perm b) : edgeWeight a = edgeWeight b := by
  induction h with
  | nil => rfl
  | cons e _ ih =>
    simp only [edgeWeight, List.foldr_cons] at ih ⊢
    omega
  | swap x y l =>
    simp only [edgeWeight, List.foldr_cons]
    omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem edgeWeight_rewire (f : Nat → Nat) (es : List (HEdge Sig)) :
    edgeWeight (es.map (rewire f)) = edgeWeight es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [edgeWeight, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih]
    rfl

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

/-- Replacement exchanges exactly the weights of the two rule sides. -/
theorem applySmcRewrite_weight {host out : HNet Sig} {rule : SmcRewriteRule Sig}
    {m : SmcRewriteMatch} (ok : applySmcRewrite host rule m = some out) :
    (weight out).1 + (weight rule.lhs).1 = (weight host).1 + (weight rule.rhs).1 ∧
    (weight out).2 + (weight rule.lhs).2 = (weight host).2 + (weight rule.rhs).2 := by
  obtain ⟨_,_,inside,hl,hb,a,c,_,edges,rest,_⟩ := complement ok
  have whole := (split_perm host.edges m.x).symm.trans (inside.append rest)
  simp only [renameBlock] at whole
  constructor
  · simp only [weight]
    rw [edges, tapeReads_perm whole]
    simp only [tapeReads_append, tapeReads_rename hl, tapeReads_rename hb]
    omega
  · simp only [weight]
    rw [edges, edgeWeight_perm whole]
    simp only [edgeWeight_append, edgeWeight_rewire]
    omega

theorem applySmcRewrite_lighter {host out : HNet Sig} {rule : SmcRewriteRule Sig}
    {m : SmcRewriteMatch} (light : lighter rule = true)
    (ok : applySmcRewrite host rule m = some out) :
    Prod.Lex (· < ·) (· < ·) (weight out) (weight host) := by
  obtain ⟨first,second⟩ := applySmcRewrite_weight ok
  simp only [lighter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at light
  rw [Prod.lex_def]
  rcases light with lt | ⟨eq,lt⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega⟩

/-! ## The unbounded driver -/

/-- Every rule the source can offer has a lighter right-hand side. -/
@[expose] def Lightening (rules : RuleSource Sig) : Prop :=
  ∀ host, ∀ rule ∈ rules host, lighter rule = true

set_option linter.unusedVariables false in
/-- Rewrite until no rule of the source has an accepted match. -/
def normalize (rules : RuleSource Sig) (light : Lightening rules) (host : HNet Sig) :
    HNet Sig × List (RewriteStep Sig) :=
  match h : firstStep (rules host) host with
  | none => (host, [])
  | some (s,out) =>
    let r := normalize rules light out
    (r.1, s :: r.2)
termination_by weight host
decreasing_by
  exact applySmcRewrite_lighter (light host s.rule (firstStep_spec h).1) (firstStep_spec h).2

theorem normalize_none {rules : RuleSource Sig} (light : Lightening rules) {host : HNet Sig}
    (h : firstStep (rules host) host = none) : normalize rules light host = (host, []) := by
  rw [normalize]
  split
  · rfl
  · next eq => rw [h] at eq; cases eq

theorem normalize_some {rules : RuleSource Sig} (light : Lightening rules) {host out : HNet Sig}
    {s : RewriteStep Sig} (h : firstStep (rules host) host = some (s,out)) :
    normalize rules light host =
      ((normalize rules light out).1, s :: (normalize rules light out).2) := by
  rw [normalize]
  split
  · next eq => rw [h] at eq; cases eq
  · next eq =>
    rw [h] at eq
    cases eq
    rfl

private theorem lighter_wf :
    WellFounded (fun a b : HNet Sig => Prod.Lex (· < ·) (· < ·) (weight a) (weight b)) :=
  InvImage.wf weight (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

/-- The unbounded driver is the bounded one at every sufficiently large
budget, and it stops only at a net where no rule of the source has an
accepted match. Termination is by weight and uses no budget. -/
theorem normalize_spec (rules : RuleSource Sig) (light : Lightening rules) (host : HNet Sig) :
    firstStep (rules (normalize rules light host).1) (normalize rules light host).1 = none ∧
    ∃ fuel, ∀ more, drive rules (fuel + more) host = normalize rules light host := by
  induction host using lighter_wf.induction with
  | h host ih =>
    cases found : firstStep (rules host) host with
    | none =>
      rw [normalize_none light found]
      refine ⟨found, 0, fun more => ?_⟩
      cases more with
      | zero => rfl
      | succ k => simp only [drive, found]
    | some p =>
      obtain ⟨s,out⟩ := p
      have lower := applySmcRewrite_lighter (light host s.rule (firstStep_spec found).1)
        (firstStep_spec found).2
      obtain ⟨normal,fuel,run⟩ := ih out lower
      rw [normalize_some light found]
      refine ⟨normal, fuel+1, fun more => ?_⟩
      rw [show fuel + 1 + more = (fuel + more) + 1 by omega]
      simp only [drive, found, run more]

theorem normalize_observation (rules : RuleSource Sig) (light : Lightening rules)
    (host : HNet Sig) : SameObservation host (normalize rules light host).1 := by
  obtain ⟨_,fuel,run⟩ := normalize_spec rules light host
  rw [← run 0]
  exact drive_observation rules _ host

theorem normalize_replays (rules : RuleSource Sig) (light : Lightening rules) (host : HNet Sig) :
    replaySteps host (normalize rules light host).2 = some (normalize rules light host).1 := by
  obtain ⟨_,fuel,run⟩ := normalize_spec rules light host
  rw [← run 0]
  exact drive_replays rules _ host

/-- At the normal form no rule with a covered left-hand side applies at any
match whatever, found or not. -/
theorem normalize_irreducible (rules : RuleSource Sig) (light : Lightening rules)
    (host : HNet Sig) :
    let out := (normalize rules light host).1
    ∀ rule ∈ rules out, Find.covered rule.lhs = true →
      ∀ m, applySmcRewrite out rule m = none :=
  fun rule mem cov m =>
    findMatch?_eq_none cov (firstStep_none (normalize_spec rules light host).1 rule mem) m

/-! ## Oriented rules and their instances over a net's declarations -/

/-- A rule the unbounded driver may use: its right side is lighter, and the
finder is complete for its left side. -/
structure OrientedRule (Sig : AlgSig) where
  rule : SmcRewriteRule Sig
  light : lighter rule = true
  cover : Find.covered rule.lhs = true

/-- Move an oriented rule to declarations for the wires of its left side.
Weight and coverage do not read declarations. -/
@[expose] def OrientedRule.redeclare (t : OrientedRule Sig) (left right : List (WireDecl Sig)) :
    Option (OrientedRule Sig) :=
  if len : left.length = t.rule.lhs.wires.length then
    match h : t.rule.redeclare left right with
    | some out =>
      have sides := SmcRewriteRule.redeclare_sides h
      some ⟨out, by
        have l := t.light
        simp only [lighter, weight] at l ⊢
        rw [sides.1, sides.2]
        exact l, by
        have c := t.cover
        simp only [Find.covered] at c ⊢
        rw [sides.1]
        simp only [len]
        exact c⟩
    | none => none
  else none

theorem OrientedRule.redeclare_rule {t out : OrientedRule Sig} {left right : List (WireDecl Sig)}
    (h : t.redeclare left right = some out) :
    left.length = t.rule.lhs.wires.length ∧ t.rule.redeclare left right = some out.rule := by
  unfold redeclare at h
  split at h
  · next len =>
    split at h
    · next r eq =>
      cases h
      exact ⟨len, eq⟩
    · cases h
  · cases h

theorem OrientedRule.redeclare_some {t : OrientedRule Sig} {left right : List (WireDecl Sig)}
    {rule : SmcRewriteRule Sig} (len : left.length = t.rule.lhs.wires.length)
    (h : t.rule.redeclare left right = some rule) :
    ∃ out, t.redeclare left right = some out ∧ out.rule = rule := by
  unfold redeclare
  split
  · split
    · next r eq =>
      cases h.symm.trans eq
      exact ⟨_, rfl, rfl⟩
    · next eq => rw [h] at eq; cases eq
  · contradiction

/-- The declarations the host gives to the wires under each structural
candidate of the left side, each list once. -/
@[expose] def declsAt (host lhs : HNet Sig) : List (List (WireDecl Sig)) :=
  ((matchCandidates host lhs).map fun m => m.w.filterMap fun i => host.wires[i]?).eraseDups

/-- Consume complete matches immediately, retaining only the different
declaration lists in reverse encounter order. Each occurrence reads a
single array built for the whole search. -/
private def collectDecls (ds : Array (WireDecl Sig)) (acc : List (List (WireDecl Sig)))
    (m : SmcRewriteMatch) : List (List (WireDecl Sig)) :=
  let row := m.w.filterMap fun i => ds[i]?
  match acc.any (row == ·) with
  | true => acc
  | false => row :: acc

def declsAtFast (host lhs : HNet Sig) : List (List (WireDecl Sig)) :=
  let ds := host.wires.toArray
  let visit := fun (ks : Array Nat)
      (f : Nat → List (List (WireDecl Sig)) → List (List (WireDecl Sig))) acc =>
    ks.foldl (fun out k => f k out) acc
  (Find.run host lhs visit (fun _ m acc =>
    match m with
    | none => acc
    | some site => collectDecls ds acc site) []).reverse

private theorem collectDecls_eq (ds : List (WireDecl Sig)) (ms : List SmcRewriteMatch)
    (acc : List (List (WireDecl Sig))) :
    (ms.foldl (collectDecls ds.toArray) acc).reverse =
      List.eraseDupsBy.loop (· == ·) (ms.map fun m => m.w.filterMap (fun i => ds[i]?)) acc := by
  induction ms generalizing acc with
  | nil => rfl
  | cons m ms ih =>
    rw [List.foldl_cons, List.map_cons, List.eraseDupsBy.loop, ih]
    simp only [collectDecls, List.getElem?_toArray]
    cases acc.any (fun x => (m.w.filterMap fun i => ds[i]?) == x) <;> rfl

@[csimp] theorem declsAt_csimp : @declsAt = @declsAtFast := by
  funext Sig host lhs
  simp only [declsAtFast]
  rw [Find.run_eq (β := List (List (WireDecl Sig)) → List (List (WireDecl Sig))) host lhs _ _ (fun ms acc => ms.foldl (collectDecls host.wires.toArray) acc)]
  · exact (collectDecls_eq _ _ _).symm
  · intro m
    cases m <;> rfl
  · intro ks f
    funext acc
    simp [List.foldl_flatMap]

/-- Declarations for the right side: the left ones, then one per private
wire the right side adds. A private wire keeps the type and grade of the
written rule, and is hidden as soon as one input of the match is. -/
@[expose] def rightDecls (rule : SmcRewriteRule Sig) (left : List (WireDecl Sig)) :
    List (WireDecl Sig) :=
  let sec := (rule.lhs.inputs.filterMap fun i => left[i]?).foldl (fun s d => s.join d.sec) .pub
  left ++ (rule.rhs.wires.drop left.length).map fun d => { d with sec := sec }

@[expose] def OrientedRule.instances (host : HNet Sig) (t : OrientedRule Sig) :
    List (OrientedRule Sig) :=
  (declsAt host t.rule.lhs).filterMap fun left => t.redeclare left (rightDecls t.rule left)

/-- The rule source of a family of written rules: all their instances over
the declarations of the net at hand. -/
@[expose] def instanced (written : HNet Sig → List (OrientedRule Sig)) : RuleSource Sig :=
  fun host => ((written host).flatMap (OrientedRule.instances host)).map OrientedRule.rule

theorem instanced_lightening (written : HNet Sig → List (OrientedRule Sig)) :
    Lightening (instanced written) := by
  intro host rule mem
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp mem
  exact t.light

theorem instanced_covered (written : HNet Sig → List (OrientedRule Sig)) (host : HNet Sig) :
    ∀ rule ∈ instanced written host, Find.covered rule.lhs = true := by
  intro rule mem
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp mem
  exact t.cover

private theorem filterMap_of_map_some {α β : Type} (f : α → Option β) (l : List α) (r : List β)
    (h : l.map f = r.map some) : l.filterMap f = r := by
  have a : l.filterMap f = (l.map f).filterMap id := by
    rw [List.filterMap_map]
    rfl
  rw [a, h, List.filterMap_map]
  exact List.filterMap_some

/-- An instance that applies anywhere is one the source offers: the
declarations of an accepted match are those under a structural candidate. -/
theorem instanced_complete (written : HNet Sig → List (OrientedRule Sig)) {host out : HNet Sig}
    {t : OrientedRule Sig} (mem : t ∈ written host) {left : List (WireDecl Sig)}
    (len : left.length = t.rule.lhs.wires.length) {rule : SmcRewriteRule Sig}
    (inst : t.rule.redeclare left (rightDecls t.rule left) = some rule) {m : SmcRewriteMatch}
    (ok : applySmcRewrite host rule m = some out) : rule ∈ instanced written host := by
  obtain ⟨o,ho,rfl⟩ := OrientedRule.redeclare_some len inst
  have sides := SmcRewriteRule.redeclare_sides inst
  have valid := ((isConvexSubgraphMorphism_iff ..).mp (replay_result ok).2.2.2.2.1).1
  have cand : m ∈ matchCandidates host t.rule.lhs := by
    rw [← matchCandidates_redeclare host t.rule.lhs left len, ← sides.1]
    exact mem_matchCandidates o.cover valid
  have decls : (m.w.filterMap fun i => host.wires[i]?) = left := by
    apply filterMap_of_map_some
    have h := ((validateHypergraphMorphism_iff ..).mp valid).1
    rw [sides.1] at h
    exact h
  refine List.mem_map.mpr ⟨o, List.mem_flatMap.mpr ⟨t, mem, List.mem_filterMap.mpr ⟨left, ?_, ho⟩⟩,
    rfl⟩
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨m, cand, decls⟩)

/-- The normal form of an instanced source is irreducible outright: no
offered instance applies at any match. -/
theorem normalize_instanced_irreducible (written : HNet Sig → List (OrientedRule Sig))
    (host : HNet Sig) :
    let out := (normalize (instanced written) (instanced_lightening written) host).1
    ∀ rule ∈ instanced written out, ∀ m, applySmcRewrite out rule m = none :=
  fun rule mem m => normalize_irreducible _ (instanced_lightening written) host rule mem
    (instanced_covered written _ rule mem) m

/-- At the normal form no written rule applies over any declarations of its
left wires. -/
theorem normalize_written_irreducible (written : HNet Sig → List (OrientedRule Sig))
    (host : HNet Sig) :
    let out := (normalize (instanced written) (instanced_lightening written) host).1
    ∀ t ∈ written out, ∀ (left : List (WireDecl Sig)) (rule : SmcRewriteRule Sig),
      left.length = t.rule.lhs.wires.length →
      t.rule.redeclare left (rightDecls t.rule left) = some rule →
      ∀ m, applySmcRewrite out rule m = none := by
  intro out t mem left rule len inst m
  cases ok : applySmcRewrite out rule m with
  | none => rfl
  | some o =>
    have offered := instanced_complete written mem len inst ok
    rw [normalize_instanced_irreducible written host rule offered m] at ok
    cases ok

/-! ## The written rules -/

@[expose] def scaleFusion (s : Sig.Regime) (outer inner : Sig.Carrier s) : OrientedRule Sig :=
  ⟨scaleFusionRule s outer inner, rfl, rfl⟩

@[expose] def addZero [Subsingleton Sig.Regime] (s : Sig.Regime) (swap shared : Bool) :
    OrientedRule Sig :=
  ⟨addZeroRule s swap shared, by cases swap <;> cases shared <;> rfl,
    by cases swap <;> cases shared <;> rfl⟩

@[expose] def scaledAddZero (s : Sig.Regime) (c : Sig.Carrier s) (swap shared : Bool) :
    OrientedRule Sig :=
  ⟨scaledAddZeroRule s c swap shared, by cases swap <;> cases shared <;> rfl,
    by cases swap <;> cases shared <;> rfl⟩

@[expose] def mulUnit (s : Sig.Regime) (swap shared : Bool) : OrientedRule Sig :=
  ⟨mulUnitRule s swap shared, by cases swap <;> cases shared <;> rfl,
    by cases swap <;> cases shared <;> rfl⟩

@[expose] def mulZero (s : Sig.Regime) (swap shared : Bool) : OrientedRule Sig :=
  ⟨mulZeroRule s swap shared, by cases swap <;> cases shared <;> rfl,
    by cases swap <;> cases shared <;> rfl⟩

/-- Deleting an edge removes its tape references and its own weight. -/
theorem deadPureEdgeRule_lighter (ws : List (WireDecl Sig)) (e : HEdge Sig)
    (valid : ruleShape ⟨ws, [e], e.srcs, [], []⟩ ⟨ws, [], e.srcs, [], []⟩ = true)
    (total : (rows e).isSome = true) : lighter (deadPureEdgeRule ws e valid total) = true := by
  have lhs : weight (deadPureEdgeRule ws e valid total).lhs =
      (tapeReads [e], opWeight e.op + 0) := rfl
  have rhs : weight (deadPureEdgeRule ws e valid total).rhs = (0, 0) := rfl
  have pos : 0 < opWeight e.op := by
    unfold opWeight
    split <;> omega
  simp only [lighter, lhs, rhs, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

@[expose] def deadConst (s : Sig.Regime) (c : Sig.Carrier s) : OrientedRule Sig :=
  ⟨deadConstRule s c, deadPureEdgeRule_lighter .., rfl⟩

@[expose] def deadCopy (s : Sig.Regime) : OrientedRule Sig :=
  ⟨deadCopyRule s, deadPureEdgeRule_lighter .., rfl⟩

@[expose] def deadNeg (s : Sig.Regime) : OrientedRule Sig :=
  ⟨deadNegRule s, deadPureEdgeRule_lighter .., rfl⟩

@[expose] def deadAdd (s : Sig.Regime) : OrientedRule Sig :=
  ⟨deadAddRule s, deadPureEdgeRule_lighter .., rfl⟩

@[expose] def deadScale (s : Sig.Regime) (c : Sig.Carrier s) : OrientedRule Sig :=
  ⟨deadScaleRule s c, deadPureEdgeRule_lighter .., rfl⟩

@[expose] def deadProduct (s : Sig.Regime) : OrientedRule Sig :=
  ⟨deadProductRule s, deadPureEdgeRule_lighter .., rfl⟩

@[expose] def karatsuba2 (s : Sig.Regime) : OrientedRule Sig :=
  ⟨karatsuba2Rule s, by cbv, by cbv⟩

@[expose] def karatsuba3 (s : Sig.Regime) : OrientedRule Sig :=
  ⟨karatsuba3Rule s, by cbv, by cbv⟩

/-- The weights behind the two convolution orientations: fewer tape
references, more edges. -/
theorem karatsuba_weights (s : Sig.Regime) :
    weight (Karatsuba.school2 (Sig := Sig) s) = (8, 4) ∧
    weight (Karatsuba.fast2 (Sig := Sig) s) = (6, 30) ∧
    weight (Karatsuba.school3 (Sig := Sig) s) = (18, 10) ∧
    weight (Karatsuba.fast3 (Sig := Sig) s) = (12, 68) := by cbv

/-! ## Rules for a given net -/

/-- The operation that defines each declared wire, when it has one target. -/
@[expose] def producerOps (host : HNet Sig) : Array (Option (HOp Sig)) :=
  host.edges.foldl (fun a e =>
    match e.tgts with
    | [t] => a.setIfInBounds t (some e.op)
    | _ => a) (Array.replicate host.wires.length none)

@[expose] def fusionRule : HOp Sig × HOp Sig → Option (OrientedRule Sig)
  | (.scale s outer, .scale s' inner) =>
    if h : s' = s then some (scaleFusion s outer (h ▸ inner)) else none
  | _ => none

/-- The unit and annihilation laws in both argument orders and with a
private or a shared literal, then removal of the dead edge. -/
@[expose] def opRules : HOp Sig → List (OrientedRule Sig)
  | .const s c => [deadConst s c]
  | .copy s 1 => [deadCopy s]
  | .neg s => [deadNeg s]
  | .add s => [deadAdd s]
  | .scale s c => [scaledAddZero s c false false, scaledAddZero s c true false,
      scaledAddZero s c false true, scaledAddZero s c true true, deadScale s c]
  | .mul s => [mulUnit s false false, mulUnit s true false, mulUnit s false true,
      mulUnit s true true, mulZero s false false, mulZero s true false, mulZero s false true,
      mulZero s true true, deadProduct s]
  | .outer s 2 2 => [karatsuba2 s]
  | .outer s 3 3 => [karatsuba3 s]
  | _ => []

/-- Scale fusion for each adjacent pair of scalar actions that occurs, then
the rules keyed by a single operation, each written rule once. -/
@[expose] def scalarWritten (host : HNet Sig) : List (OrientedRule Sig) :=
  let producer := producerOps host
  let pairs := host.edges.filterMap fun e =>
    match e.srcs with
    | [a] => (producer.getD a none).map fun p => (e.op, p)
    | _ => none
  pairs.eraseDups.filterMap fusionRule ++ (host.edges.map HEdge.op).eraseDups.flatMap opRules

/-- In a single-regime signature a bare addition of zero is also a copy. -/
@[expose] def homogeneousWritten [Subsingleton Sig.Regime] (host : HNet Sig) :
    List (OrientedRule Sig) :=
  ((host.edges.map HEdge.op).eraseDups.flatMap fun
    | .add s => [addZero s false false, addZero s true false, addZero s false true,
        addZero s true true]
    | _ => []) ++ scalarWritten host

@[expose] def scalarRules : RuleSource Sig := instanced scalarWritten

@[expose] def homogeneousRules [Subsingleton Sig.Regime] : RuleSource Sig :=
  instanced homogeneousWritten

theorem scalarRules_lightening : Lightening (scalarRules (Sig := Sig)) :=
  instanced_lightening _

theorem homogeneousRules_lightening [Subsingleton Sig.Regime] :
    Lightening (homogeneousRules (Sig := Sig)) :=
  instanced_lightening _

theorem scalarRules_covered (host : HNet Sig) :
    ∀ rule ∈ scalarRules host, Find.covered rule.lhs = true :=
  instanced_covered _ host

theorem homogeneousRules_covered [Subsingleton Sig.Regime] (host : HNet Sig) :
    ∀ rule ∈ homogeneousRules host, Find.covered rule.lhs = true :=
  instanced_covered _ host

/-- With the standard rule sources the normal form is irreducible outright. -/
theorem normalize_scalar_irreducible (host : HNet Sig) :
    let out := (normalize scalarRules scalarRules_lightening host).1
    ∀ rule ∈ scalarRules out, ∀ m, applySmcRewrite out rule m = none :=
  normalize_instanced_irreducible scalarWritten host

theorem normalize_homogeneous_irreducible [Subsingleton Sig.Regime] (host : HNet Sig) :
    let out := (normalize homogeneousRules homogeneousRules_lightening host).1
    ∀ rule ∈ homogeneousRules out, ∀ m, applySmcRewrite out rule m = none :=
  normalize_instanced_irreducible homogeneousWritten host

end Aurora.Rewrite
end
