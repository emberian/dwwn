module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.EqSat.Plan
public import Aurora.Rewrite.AurmCertEmit.Core

/-!
# Kernel certificates from saturation evidence

Every merge the bank performed is logged with the two identifiers it joined
and what justified it. Merges only happen between distinct classes, so the
log is a forest over identifiers, and the equality of two identifiers has a
unique path in it. The emitter walks the path between the input and the
extracted term, pulls in the paths that justify each congruence step, and
writes one conversion-tape step per event:

* a ring instance becomes `normPolyEq`, an evaluation `normEval`, a cut
  contraction `betaCut`, each on the exact pair of terms the rule related;
* a congruence becomes `congKids`, citing for every child a tape slot whose
  pair is exactly that child pair, built from earlier slots by `symm`/`trans`.

The arena holds the terms of the identifiers involved, one node each. The
bytes are returned only after `verifyAurmGoal` accepted them for the caller's
two terms, so the emitter itself carries no proof.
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

/-- Copy the marked identifiers into a fresh arena, in order. -/
@[expose] def buildArena (g : EGraph E U) (used : Array Bool) :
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
    else some (st.1, st.2.push none)) (HomoiconicArena.empty, #[])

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
  | .cong =>
    match g.nodeOf ev.a, g.nodeOf ev.b with
    | .app _ is, .app _ js =>
      let (st, slots) ← (is.zip js).foldlM (fun (cur : TapeState × List Nat) (p : Nat × Nat) => do
        let (st, s) ← chainSlot g adj handle cur.1 p.1 p.2
        return (st, cur.2 ++ [s])) (st, [])
      return finish st (.congKids l r slots)
    | _, _ => none
  | .delta | .other => none

/-- The whole bundle for the equality of identifiers `i` and `j`. -/
@[expose] def evidenceBundle (g : EGraph E U) (i j : Nat) : Option AurmBundle := do
  let adj := forestAdj g.nodes.size g.log
  let top ← forestPath adj j (g.nodes.size + 1) g.nodes.size i
  let marks ← neededEvents g adj (g.log.size * 64 + 64) (top.map (·.1))
    (Array.replicate g.log.size false)
  let events := (List.range g.log.size).filter fun e => (marks[e]?).getD false
  let seeds := events.foldl (fun acc e =>
    match g.log[e]? with
    | some ev => ev.a :: ev.b :: acc
    | none => acc) [i, j]
  let (arena, handles) ← buildArena g (neededIds g seeds)
  guard (arena.nodes.size ≤ MAX_CAM_NODES)
  let handle := fun k => (handles[k]?).join
  let st ← events.foldlM (emitEvent g adj handle) ⟨#[], Array.replicate g.log.size none⟩
  let (st, last) ← chainSlot g adj handle st i j
  -- The target pair must be the final entry of the tape.
  let tape ← if last + 1 == st.tape.size then some st.tape else do
    let h ← handle j
    some ((st.tape.push (.refl h)).push (.trans last st.tape.size))
  guard (tape.size ≤ MAX_CONV_STEPS)
  return closeTape arena (← handle i) (← handle j) tape

/-- What a run did, for reports. -/
structure RunStats where
  inputNodes : Nat
  outputNodes : Nat
  bankNodes : Nat
  merges : Nat
  ruleMerges : Nat
  tapeSteps : Nat
  arenaNodes : Nat
  bytes : Nat
  fromEvidence : Bool
  deriving Repr

/-- The saturated bank with the extracted term interned and congruence
closed again, so that input and output are two identifiers of one class. -/
@[expose] def saturateFor (rules : List (Rule E U)) (fuel budget : Nat) (opCost : KernelOp → Nat)
    (t : ABT) : Option (ABT × EGraph E U × Nat × Nat) := do
  let r := (EGraph.empty : EGraph E U).addTerm t
  let g := saturate (plan rules budget) fuel r.1
  let table := bestChoice (nodeCost opCost) g
  let t' ← g.extract (choiceOf table) (g.nodes.size + 1) r.2
  let r' := g.addTerm t'
  let closed := saturate (plan [] 0) (r'.1.nodes.size + 1) r'.1
  return (t', closed, r.2, r'.2)

abbrev KernelRule := Rule Judge.GlobalEnv.empty (fun _ => false)

/-- Saturate, extract, and publish kernel-checked bytes for exactly the
pair (input, extracted term). The evidence tape is tried first; if the
kernel's resource bounds refuse it, the pair is offered to the normalizing
certifier. Unchanged terms and unverified bytes are never returned. -/
@[expose] def saturateAndCertifyAurm (rules : List KernelRule) (fuel budget : Nat)
    (opCost : KernelOp → Nat) (t : ABT) : Option (ABT × ByteArray) :=
  match saturateFor rules fuel budget opCost t with
  | none => none
  | some (t', g, i, j) =>
    match (evidenceBundle g i j).bind (checkedBytes t t') <|> certifyRewriteToAurm t t' with
    | some bytes => some (t', bytes)
    | none => none

/-- Soundness of the published pair: the bytes verify, only for this pair,
and the two terms are convertible in the empty environment. -/
theorem saturateAndCertifyAurm_sound {rules : List KernelRule} {fuel budget : Nat}
    {opCost : KernelOp → Nat} {t t' : ABT} {bytes : ByteArray}
    (ok : saturateAndCertifyAurm rules fuel budget opCost t = some (t', bytes)) :
    CertifiedRewrite t t' bytes := by
  unfold saturateAndCertifyAurm at ok
  cases hs : saturateFor rules fuel budget opCost t with
  | none => rw [hs] at ok; cases ok
  | some out =>
    obtain ⟨u, g, i, j⟩ := out
    rw [hs] at ok
    dsimp only at ok
    cases he : (evidenceBundle g i j).bind (checkedBytes t u) with
    | some bs =>
      rw [he] at ok
      cases ok
      obtain ⟨b, _, eq⟩ := Option.bind_eq_some_iff.mp he
      exact checkedBytes_sound eq
    | none =>
      rw [he] at ok
      cases hc : certifyRewriteToAurm t u with
      | none =>
        change (match certifyRewriteToAurm t u with
          | some bytes => some (u, bytes) | none => none) = some (t', bytes) at ok
        rw [hc] at ok
        cases ok
      | some bs =>
        change (match certifyRewriteToAurm t u with
          | some bytes => some (u, bytes) | none => none) = some (t', bytes) at ok
        rw [hc] at ok
        cases ok
        exact certifyRewriteToAurm_sound hc

/-- Run report for one term. -/
@[expose] def runStats (rules : List KernelRule) (fuel budget : Nat) (opCost : KernelOp → Nat)
    (t : ABT) : Option RunStats := do
  let (t', g, i, j) ← saturateFor rules fuel budget opCost t
  let ev := (evidenceBundle g i j).bind fun b => (checkedBytes t t' b).map fun bs => (b, bs)
  let ruleMerges := g.log.foldl (fun n e => if e.kind == .cong then n else n + 1) 0
  let base : RunStats :=
    { inputNodes := HomoiconicArena.nodeCount t, outputNodes := HomoiconicArena.nodeCount t'
      bankNodes := g.nodes.size, merges := g.log.size, ruleMerges
      tapeSteps := 0, arenaNodes := 0, bytes := 0, fromEvidence := false }
  match ev with
  | some (b, bs) =>
    return { base with tapeSteps := b.convSteps.size, arenaNodes := b.camNodes.size,
                       bytes := bs.size, fromEvidence := true }
  | none =>
    let bs ← certifyRewriteToAurm t t'
    return { base with bytes := bs.size }

end Aurora.Rewrite.EqSat
end
