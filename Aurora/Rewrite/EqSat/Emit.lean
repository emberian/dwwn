module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.EqSat.Plan
public import Aurora.Rewrite.AurmCertEmit.Core
public import Aurora.MicroKernel.AurmGoal

/-!
# Kernel certificates from saturation evidence, and the certified optimizer

Every merge the bank performed is logged with the two identifiers it joined
and what justified it. Merges only happen between distinct classes, so the
log is a forest over identifiers, and the equality of two identifiers has a
unique path in it. The emitter walks the path between the input and the
extracted term, pulls in the paths that justify each congruence step, and
writes one conversion-tape step per event:

* a ring instance becomes `normPolyEq`, an evaluation `normEval`, a cut
  contraction `betaCut`, an unfolding `deltaUnfold`, each on the exact pair
  of terms the rule related;
* a congruence becomes `congKids`, citing for every child a tape slot whose
  pair is exactly that child pair, built from earlier slots by `symm`/`trans`;
* a `proofOnly` merge has no step, and a path through one has no tape.

The arena holds the terms of the identifiers involved, one node each, and
the bodies of the caller's definitions. Nothing here is proved about the
emitter: bytes count as evidence only after the goal check accepted them
for the caller's two terms and definitions, and the result type records
which of three things the caller got (`Evidence`).

`optimizeAndCertifyAurm` at the end is the certified optimizer of the
empty environment: saturation with the word rules and the fixed normalizer's
Horner form as one more rule source.
-/

public section

namespace Aurora.Rewrite.EqSat

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge
open Aurora.MicroKernel.AuroracMicro Aurora.Rewrite.AurmCertEmit

variable {E : Judge.GlobalEnv} {U : UnfoldSet}

/-- Neighbours in the merge forest: `(other end, event index, forward?)`. -/
@[expose] def forestAdj (n : Nat) (log : Array Event) : Array (List (Nat × Nat × Bool)) :=
  (List.range log.size).foldl (fun adj e =>
    match log[e]? with
    | some ev =>
      (adj.modify ev.a ((ev.b, e, true) :: ·)).modify ev.b ((ev.a, e, false) :: ·)
    | none => adj) (Array.replicate n [])

/-- Depth-first search for the forest path from `x` to `y`. Each identifier
is entered once, from its predecessor, so the fuel bounds the path length. -/
@[expose] def forestPath (adj : Array (List (Nat × Nat × Bool))) (y : Nat) :
    Nat → Nat → Nat → Option (List (Nat × Bool))
  | 0, _, _ => none
  | fuel + 1, prev, x =>
    if x == y then some [] else
      ((adj[x]?).getD []).findSome? fun (z, e, fwd) =>
        if z == prev then none
        else (forestPath adj y fuel x z).map ((e, fwd) :: ·)

/-- Close a set of events under the paths needed by its congruence steps.
An event's children were joined by strictly earlier events. -/
@[expose] def neededEvents (g : EGraph E U) (adj : Array (List (Nat × Nat × Bool))) :
    Nat → List Nat → Array Bool → Option (Array Bool)
  | _, [], marks => some marks
  | 0, _ :: _, _ => none
  | fuel + 1, e :: rest, marks =>
    if (marks[e]?).getD false then neededEvents g adj fuel rest marks else
      let marks := marks.setIfInBounds e true
      match g.log[e]? with
      | some ⟨.cong, a, b⟩ =>
        match g.nodeOf a, g.nodeOf b with
        | .app _ is, .app _ js =>
          let more := (is.zip js).foldl (fun (acc : Option (List Nat)) (p : Nat × Nat) =>
            match acc, forestPath adj p.2 (g.nodes.size + 1) g.nodes.size p.1 with
            | some xs, some path => some (path.map (·.1) ++ xs)
            | _, _ => none) (some [])
          match more with
          | some xs => neededEvents g adj fuel (xs ++ rest) marks
          | none => none
        | _, _ => none
      | _ => neededEvents g adj fuel rest marks

/-- Mark the identifiers of the selected events and everything below them. -/
@[expose] def neededIds (g : EGraph E U) (seeds : List Nat) : Array Bool :=
  let start := seeds.foldl (fun m i => m.setIfInBounds i true) (Array.replicate g.nodes.size false)
  (List.range g.nodes.size).foldr (fun i m =>
    if (m[i]?).getD false then (g.nodeOf i).kids.foldl (fun m k => m.setIfInBounds k true) m
    else m) start

/-- Copy the marked identifiers into an arena extending `base`, in order.
Interning returns the existing handle of a node `base` already holds. -/
@[expose] def buildArena (base : HomoiconicArena) (g : EGraph E U) (used : Array Bool) :
    Option (HomoiconicArena × Array (Option Nat)) :=
  (List.range g.nodes.size).foldlM (fun (st : HomoiconicArena × Array (Option Nat)) i =>
    if (used[i]?).getD false then do
      let node : ArenaNode24 ← match g.nodeOf i with
        | .bvar v => some (.bvar v false)
        | .app op is => do
          let kids ← is.mapM fun k => (st.2[k]?).join
          guard (kids.length == op.valence.length)
          some (.opNode (.kernel op) (op.valence.zip kids) 1 false)
      let (arena, h) ← st.1.internNode24? node
      some (arena, st.2.push (some h.toNat))
    else some (st.1, st.2.push none)) (base, #[])

/-- Tape under construction, with the slot of every emitted event. -/
structure TapeState where
  tape : Array AurmConvStep
  slotOf : Array (Option Nat)

/-- A slot whose pair is exactly `(x, y)`, following the forest path. -/
@[expose] def chainSlot (g : EGraph E U) (adj : Array (List (Nat × Nat × Bool)))
    (handle : Nat → Option Nat) (st : TapeState) (x y : Nat) : Option (TapeState × Nat) := do
  if x == y then
    let h ← handle x
    return ({ st with tape := st.tape.push (.refl h) }, st.tape.size)
  let path ← forestPath adj y (g.nodes.size + 1) g.nodes.size x
  let (st, acc) ← path.foldlM (fun (cur : TapeState × Option Nat) (step : Nat × Bool) => do
    let s ← (cur.1.slotOf[step.1]?).join
    let (st, oriented) :=
      if step.2 then (cur.1, s)
      else ({ cur.1 with tape := cur.1.tape.push (.symm s) }, cur.1.tape.size)
    match cur.2 with
    | none => some (st, some oriented)
    | some prev => some ({ st with tape := st.tape.push (.trans prev oriented) }, some st.tape.size))
    (st, none)
  return (st, ← acc)

/-- One tape step for one logged merge. A `proofOnly` merge has none. -/
@[expose] def emitEvent (g : EGraph E U) (adj : Array (List (Nat × Nat × Bool)))
    (handle : Nat → Option Nat) (st : TapeState) (e : Nat) : Option TapeState := do
  let ev ← g.log[e]?
  let l ← handle ev.a
  let r ← handle ev.b
  let finish := fun (st : TapeState) (step : AurmConvStep) =>
    ({ tape := st.tape.push step, slotOf := st.slotOf.setIfInBounds e (some st.tape.size) } : TapeState)
  match ev.kind with
  | .ring => return finish st (.normPolyEq l r)
  | .fold => return finish st (.normEval l r 4)
  | .beta => return finish st (.betaCut l r)
  | .delta => return finish st (.deltaUnfold l r)
  | .cong =>
    match g.nodeOf ev.a, g.nodeOf ev.b with
    | .app _ is, .app _ js =>
      let (st, slots) ← (is.zip js).foldlM (fun (cur : TapeState × List Nat) (p : Nat × Nat) => do
        let (st, s) ← chainSlot g adj handle cur.1 p.1 p.2
        return (st, cur.2 ++ [s])) (st, [])
      return finish st (.congKids l r slots)
    | _, _ => none
  | .proofOnly => none

/-- The whole bundle for the equality of identifiers `i` and `j`, on an
arena extending `base`, with one environment entry per definition; each
definition comes with the identifier of its body. -/
@[expose] def evidenceBundle (g : EGraph E U) (i j : Nat)
    (base : HomoiconicArena := HomoiconicArena.empty) (defs : List (GoalDef × Nat) := []) :
    Option AurmBundle := do
  let adj := forestAdj g.nodes.size g.log
  let top ← forestPath adj j (g.nodes.size + 1) g.nodes.size i
  let marks ← neededEvents g adj (g.log.size * 64 + 64) (top.map (·.1))
    (Array.replicate g.log.size false)
  let events := (List.range g.log.size).filter fun e => (marks[e]?).getD false
  let seeds := events.foldl (fun acc e =>
    match g.log[e]? with
    | some ev => ev.a :: ev.b :: acc
    | none => acc) (i :: j :: defs.map (·.2))
  let (arena, handles) ← buildArena base g (neededIds g seeds)
  guard (arena.nodes.size ≤ MAX_CAM_NODES)
  let handle := fun k => (handles[k]?).join
  let st ← events.foldlM (emitEvent g adj handle) ⟨#[], Array.replicate g.log.size none⟩
  let (st, last) ← chainSlot g adj handle st i j
  -- The target pair must be the final entry of the tape.
  let tape ← if last + 1 == st.tape.size then some st.tape else do
    let h ← handle j
    some ((st.tape.push (.refl h)).push (.trans last st.tape.size))
  guard (tape.size ≤ MAX_CONV_STEPS)
  let env ← defs.mapM fun d =>
    (handle d.2).map fun h => (⟨d.1.symId, h, d.1.envSealed, d.1.unfoldAllowed⟩ : AurmEnvEntry)
  return { closeTape arena (← handle i) (← handle j) tape with envEntries := env.toArray }

/-! ## One saturation run -/

/-- What one run produced: the extracted term, the bank with that term
interned and congruence closed again (so input and output are two
identifiers of one class), and the fact that the term is `optimize`'s. -/
structure Run (rules : List (Rule E U)) (fuel budget : Nat) (opCost : KernelOp → Nat)
    (t : ABT) where
  term : ABT
  bank : EGraph E U
  input : Nat
  output : Nat
  optimized : optimize rules fuel budget opCost t = some term

@[expose] def saturateFor (rules : List (Rule E U)) (fuel budget : Nat) (opCost : KernelOp → Nat)
    (t : ABT) : Option (Run rules fuel budget opCost t) :=
  match h : (saturateTerm (plan rules budget) fuel t).1.extractBest opCost
      (saturateTerm (plan rules budget) fuel t).2 with
  | none => none
  | some t' =>
    let s := saturateTerm (plan rules budget) fuel t
    let r := s.1.addTerm t'
    some ⟨t', r.1.rebuild, s.2, r.2, h⟩

/-- With positive operator costs a run always produces a term. -/
theorem saturateFor_isSome (rules : List (Rule E U)) (fuel budget : Nat) {opCost : KernelOp → Nat}
    (pos : ∀ op, 0 < opCost op) (t : ABT) : (saturateFor rules fuel budget opCost t).isSome = true := by
  obtain ⟨u, hu⟩ := optimize_total rules fuel budget pos t
  unfold saturateFor
  split
  · rename_i no
    exact absurd (no.symm.trans hu) (by intro e; cases e)
  · rfl

/-! ## Evidence -/

/-- The goal check a tape must pass. With no definitions it is the
empty-environment check `verifyAurmGoal`; with definitions it is the
term-level goal check, which also reads the definitions back. -/
@[expose] def goalAccepts (defs : List GoalDef) (lhs rhs : ABT) (bytes : ByteArray) : Bool :=
  match defs with
  | [] => verifyAurmGoal lhs rhs bytes
  | _ :: _ => verifyAurmGoalTerms defs lhs rhs .kernelOnly bytes

theorem goalAccepts_sound {defs : List GoalDef} {lhs rhs : ABT} {bytes : ByteArray}
    (ok : goalAccepts defs lhs rhs bytes = true) :
    ConvRel (defsEnv defs) (defsUnfold defs) lhs rhs := by
  cases defs with
  | nil =>
    have conv : ConvRel Judge.GlobalEnv.empty (fun _ => false) lhs rhs :=
      (verifyAurmGoal_sound ok).2.1
    exact conv
  | cons d rest => exact (verifyAurmGoalTerms_sound ok).1

/-- How the equation between the input and the output of a run is backed.
A caller reads the constructor to know which of the three it holds. -/
inductive Evidence (defs : List GoalDef) (lhs rhs : ABT) where
  /-- A conversion tape built from the merge log alone, accepted by the
  goal check for exactly these terms and definitions. -/
  | tape (bytes : ByteArray) (accepted : goalAccepts defs lhs rhs bytes = true)
  /-- The merge log has no replayable path (a `proofOnly` merge, or a tape
  or arena beyond the kernel's bounds), and the pair certifier found bytes
  for the two terms by its own normalization. Empty environment only. -/
  | joined (bytes : ByteArray) (accepted : CertifiedRewrite lhs rhs bytes)
  /-- No bytes. The equation holds by the rules' own proofs. -/
  | proofOnly

@[expose] def Evidence.bytes? {defs : List GoalDef} {lhs rhs : ABT} :
    Evidence defs lhs rhs → Option ByteArray
  | .tape bytes _ => some bytes
  | .joined bytes _ => some bytes
  | .proofOnly => none

/-- Bytes of either kind, at the empty environment, satisfy the existing
certificate predicate for exactly this pair. -/
theorem Evidence.certified {lhs rhs : ABT} (e : Evidence [] lhs rhs) {bytes : ByteArray}
    (h : e.bytes? = some bytes) : CertifiedRewrite lhs rhs bytes := by
  cases e with
  | tape b acc =>
    change some b = some bytes at h
    cases h
    exact verifyAurmGoal_sound acc
  | joined b acc =>
    change some b = some bytes at h
    cases h
    exact acc
  | proofOnly => cases h

/-- Intern the bodies of the definitions; each gets its identifier. -/
@[expose] def internDefs (g : EGraph E U) : List GoalDef → EGraph E U × List (GoalDef × Nat)
  | [] => (g, [])
  | d :: rest =>
    let r := g.addTerm d.body
    let s := internDefs r.1 rest
    (s.1, (d, r.2) :: s.2)

/-- The pair certifier, where it applies: the empty environment. -/
@[expose] def pairEvidence (defs : List GoalDef) (lhs rhs : ABT) : Evidence defs lhs rhs :=
  if defs.isEmpty then
    match h : certifyRewriteToAurm lhs rhs with
    | some bytes => .joined bytes (certifyRewriteToAurm_sound h)
    | none => .proofOnly
  else .proofOnly

/-- Evidence for the equality of two identifiers naming `lhs` and `rhs`:
the merge-log tape if the goal check accepts it, else the pair certifier. -/
@[expose] def evidenceOf (defs : List GoalDef) (g : EGraph E U) (i j : Nat) (lhs rhs : ABT) :
    Evidence defs lhs rhs :=
  let r := internDefs g defs
  match (evidenceBundle r.1 i j HomoiconicArena.empty r.2).map encodeAurm with
  | some bytes =>
    if h : goalAccepts defs lhs rhs bytes = true then .tape bytes h else pairEvidence defs lhs rhs
  | none => pairEvidence defs lhs rhs

/-! ## Saturate, extract, certify -/

/-- A result of the certified pipeline over the caller's definitions: the
term, the proof that it is convertible with the input, and the evidence. -/
structure Certified (defs : List GoalDef) (t : ABT) where
  term : ABT
  conv : ConvRel (defsEnv defs) (defsUnfold defs) t term
  evidence : Evidence defs t term

/-- Saturate with the given rules over the caller's definitions, extract a
cheapest term, and back the equation with the strongest evidence available.
The conversion proof never depends on the evidence. -/
@[expose] def saturateAndCertify (defs : List GoalDef)
    (rules : List (Rule (defsEnv defs) (defsUnfold defs))) (fuel budget : Nat)
    (opCost : KernelOp → Nat) (t : ABT) : Option (Certified defs t) :=
  (saturateFor rules fuel budget opCost t).map fun r =>
    ⟨r.term, optimize_sound rules fuel budget opCost r.optimized,
      evidenceOf defs r.bank r.input r.output t r.term⟩

/-- The certified term is the one `optimize` returns, so `optimize_minimal`
and `optimize_cost_le` are statements about it. -/
theorem saturateAndCertify_optimize {defs : List GoalDef}
    {rules : List (Rule (defsEnv defs) (defsUnfold defs))} {fuel budget : Nat}
    {opCost : KernelOp → Nat} {t : ABT} {c : Certified defs t}
    (ok : saturateAndCertify defs rules fuel budget opCost t = some c) :
    optimize rules fuel budget opCost t = some c.term := by
  unfold saturateAndCertify at ok
  obtain ⟨r, _, made⟩ := Option.map_eq_some_iff.mp ok
  cases made
  exact r.optimized

/-- With positive operator costs the pipeline returns a result for every
input, rule list, fuel and budget. -/
theorem saturateAndCertify_isSome (defs : List GoalDef)
    (rules : List (Rule (defsEnv defs) (defsUnfold defs))) (fuel budget : Nat)
    {opCost : KernelOp → Nat} (pos : ∀ op, 0 < opCost op) (t : ABT) :
    (saturateAndCertify defs rules fuel budget opCost t).isSome = true := by
  unfold saturateAndCertify
  rw [Option.isSome_map]
  exact saturateFor_isSome rules fuel budget pos t

/-! ## Rule sources from the kernel's own normalizer and environment -/

/-- The fixed normalizer as a rule source: a word term of at most `limit`
nodes is offered the Horner form of its polynomial, when that is a
different term and no larger. The instance is decided by `normPolyEq`. -/
@[expose] def hornerRule (limit : Nat) : Rule E U where
  name := "horner"
  kind := .ring
  lhs := .var 0
  rhs := fun τ =>
    if HomoiconicArena.nodeCount (τ 0) ≤ limit then
      match normPoly (τ 0) with
      | some p =>
        let u := horner (p.length + 16) p
        if u ≠ τ 0 ∧ HomoiconicArena.nodeCount u ≤ HomoiconicArena.nodeCount (τ 0) ∧
            normPolyEq (τ 0) u = true then some (.term u) else none
      | none => none
    else none
  sound := by
    intro τ p e
    split at e
    · split at e
      · dsimp only at e
        split at e
        · rename_i ok
          cases e
          exact normPolyEq_sound E U _ _ ok.2.2
        · cases e
      · cases e
    · cases e

mutual
  /-- The constants a term mentions. -/
  @[expose] def constsOf : ABT → List SymRef
    | .bvar _ => []
    | .node (.Const sym) _ => [sym]
    | .node _ kids => constsOfKids kids

  @[expose] def constsOfKids : {ks : List Nat} → ScopedKids ks → List SymRef
    | _, .nil => []
    | _, .cons _ t rest => constsOf t ++ constsOfKids rest
end

/-- The unfolding rule of one constant, when the definitions define it and
permit unfolding it. -/
@[expose] def deltaRule? (defs : List GoalDef) (sym : SymRef) :
    Option (Rule (defsEnv defs) (defsUnfold defs)) :=
  match h : defsEnv defs sym.id with
  | some (body, envSealed) =>
    if allowed : (if envSealed then defsUnfold defs sym.id else true) = true then
      some (Rule.delta sym body envSealed h allowed)
    else none
  | none => none

/-- Unfolding rules for every constant of the term and of the definitions'
bodies that may be unfolded. -/
@[expose] def deltaRules (defs : List GoalDef) (t : ABT) :
    List (Rule (defsEnv defs) (defsUnfold defs)) :=
  ((constsOf t ++ defs.flatMap fun d => constsOf d.body).eraseDups).filterMap (deltaRule? defs)

end Aurora.Rewrite.EqSat

/-! ## The certified optimizer of the empty environment -/

namespace Aurora.Rewrite.AurmCertEmit

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge
open Aurora.MicroKernel.AuroracMicro Aurora.Rewrite.EqSat

/-- Word rules and the normalizer's Horner form. -/
@[expose] def kernelRules : List (Rule (defsEnv []) (defsUnfold [])) :=
  wordRules ++ [hornerRule 256]

/-- Node budget of a run: room to explore around the input. -/
@[expose] def saturationBudget (t : ABT) : Nat := 256 + 8 * HomoiconicArena.nodeCount t

/-- Every operator and every variable costs one: the node count. -/
@[expose] def unitCost : KernelOp → Nat := fun _ => 1

@[expose] def saturationFuel : Nat := 12

/-- The certified optimizer: equality saturation with `kernelRules`,
extraction of a cheapest term by node count, and kernel-checked bytes for
exactly the pair (input, result). An unchanged term and a result without
bytes are both refused. -/
@[expose] def optimizeAndCertifyAurm (t : ABT) : Option (ABT × ByteArray) :=
  (saturateAndCertify [] kernelRules saturationFuel (saturationBudget t) unitCost t).bind fun c =>
    if c.term = t then none else c.evidence.bytes?.map fun bytes => (c.term, bytes)

theorem optimizeAndCertifyAurm_spec {t tOpt : ABT} {bytes : ByteArray}
    (ok : optimizeAndCertifyAurm t = some (tOpt, bytes)) :
    CertifiedRewrite t tOpt bytes ∧ tOpt ≠ t ∧
      optimize kernelRules saturationFuel (saturationBudget t) unitCost t = some tOpt := by
  unfold optimizeAndCertifyAurm at ok
  obtain ⟨c, made, rest⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at rest
  split at rest
  · cases rest
  · rename_i changed
    obtain ⟨b, hb, eq⟩ := Option.map_eq_some_iff.mp rest
    cases eq
    exact ⟨c.evidence.certified hb, changed, saturateAndCertify_optimize made⟩

/-- The bytes verify, only for this pair, and the two terms are convertible
in the empty environment. -/
theorem optimizeAndCertifyAurm_sound {t tOpt : ABT} {bytes : ByteArray}
    (ok : optimizeAndCertifyAurm t = some (tOpt, bytes)) : CertifiedRewrite t tOpt bytes :=
  (optimizeAndCertifyAurm_spec ok).1

/-- The result has at most as many nodes as the input, and no term its
class represents in the saturated bank has fewer. -/
theorem optimizeAndCertifyAurm_cost_le {t tOpt : ABT} {bytes : ByteArray}
    (ok : optimizeAndCertifyAurm t = some (tOpt, bytes)) :
    treeCost unitCost tOpt ≤ treeCost unitCost t :=
  optimize_cost_le _ _ _ (fun _ => Nat.one_pos) (optimizeAndCertifyAurm_spec ok).2.2

end Aurora.Rewrite.AurmCertEmit
end
