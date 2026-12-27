module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.CutAssign

/-!
# Checked cut search on a fixed topological order

Each key records the live degrees and the largest raw degree already
incurred by the prefix. The width limit bounds the live frontier for
the chosen ordering. The backend price also depends on the raw maximum.
Every selected mask is independently replayed at the caller's degree cap
and backend price. Exceeding the width or exhausting the table yields no
mask and makes no claim of infeasibility.
-/

public section

namespace Aurora.Rewrite.CutDp

open Aurora.Prelude
open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Meta.Stage
open Aurora.Proof.MBP
open Aurora.Proof.FoldCore
open Aurora.Choreo
open Aurora.Rewrite
open Aurora.Rewrite.CutAssign

/-! ## 1. Executable FPT Bounded-Frontier ($w \le 6$) Cut-Placement Dynamic Program -/

/-- Sweep topologically, so each write replaces an earlier consumer.
The accumulator is exclusively owned and malformed references are ignored
here, then rejected by source replay. -/
@[expose] def computeLastUse {R : Type} (dag : PolDag R) : Array Nat :=
  let rec go (idx : Nat) (acc : Array Nat) : List (PolNode R) → Array Nat
    | [] => acc
    | nd :: rest =>
      let a := match nd.op with
        | .input _ | .const _ => acc
        | .add u v | .sub u v | .mul u v | .mux _ u v =>
          (acc.setIfInBounds u idx).setIfInBounds v idx
        | .scale _ u => acc.setIfInBounds u idx
      go (idx+1) a rest
  go 0 (Array.replicate dag.nodes.length 0) dag.nodes

set_option backward.match.sparseCases false in
/-- Check whether an operation is a non-base (compound) wire whose degree can exceed `1`. -/
@[expose] def isCompoundOp {R : Type} : PolNodeOp R → Bool
  | .input _ => false
  | .const _ => false
  | _        => true

set_option backward.match.sparseCases false in
/-- Base degree for input/const wires not stored in the live compound frontier. -/
@[expose] def baseWireDeg {R : Type} (nodes : Array (PolNode R)) (u : Nat) : Nat :=
  match nodes.getD u { op := .input 0, pol := .neg } with
  | { op := .const _, .. } => 0
  | _                      => 1

/-- Look up the current outgoing degree of wire `u` in a live DP frontier. -/
@[expose] def lookupFrontierDeg {R : Type} (nodes : Array (PolNode R))
    (frontier : List (Nat × Nat)) (u : Nat) : Nat :=
  let rec go : List (Nat × Nat) → Option Nat
    | [] => none
    | (k, d) :: rest => if k == u then some d else go rest
  match go frontier with
  | some d => d
  | none   => baseWireDeg nodes u

/-- Raw degree of `op` evaluated against a live DP frontier. -/
@[expose, inline] def rawDegFromFrontier {R : Type} (nodes : Array (PolNode R))
    (frontier : List (Nat × Nat)) : PolNodeOp R → Nat :=
  rawDegWith (lookupFrontierDeg nodes frontier)

/-- One dynamic-programming state over the active frontier (`maskRev` stored reversed for $O(1)$ cons). -/
structure DpEntry where
  frontier : List (Nat × Nat)
  cells    : Nat
  maxRaw   : Nat
  maskRev  : List Bool
  deriving DecidableEq, Repr

/-- Keep the cheapest prefix for each (frontier, maximum raw degree).
Even after a wire dies, its raw degree contributes to the final price.
At most `maxDeg + 1` alternatives remain per live tuple. -/
@[expose] def mergeDpEntry (e : DpEntry) : List DpEntry → List DpEntry
  | [] => [e]
  | hd :: tl =>
      if hd.maxRaw == e.maxRaw && hd.frontier == e.frontier then
        if e.cells < hd.cells then e :: tl else hd :: tl
      else
        hd :: mergeDpEntry e tl

/-- Each layer has the same live indices, so hash their degrees and the
historical peak. A collision only selects a bucket. The merge compares the
entire frontier, including indices, before replacing a representative. -/
@[expose] def dpBucket (e : DpEntry) (n : Nat) : Nat :=
  (e.frontier.foldl (fun h p => (h * 65599 + p.2) % 2147483647) e.maxRaw) % n

abbrev DpBuckets := Array (List DpEntry)

@[expose] def insertDpEntry (t : DpBuckets) (e : DpEntry) : DpBuckets :=
  t.modify (dpBucket e t.size) (mergeDpEntry e)

/-- Even a fully colliding layer retains all distinct keys. -/
@[expose] def coalesceDp (xs : List DpEntry) : List DpEntry :=
  (xs.foldl insertDpEntry (Array.replicate (xs.length + 1) [])).toList.flatten

/-- Default transparent `BinPcs` backend specification used for superoptimizer certification. -/
@[expose] def defaultBinPcsSpec : ProofBackendSpec where
  family        := .hashCodewordBcs .binPcsCwyz26
  assumption    := .hashRomQrom 384
  extractor     := .straightLineQrom
  challengeBits := 192
  tierRbrBits   := 128

/-- Rank terminal masks by the same backend function used by the checker.
The ordinary input polarities are irrelevant to the objective. -/
@[expose] def DpEntry.price {R : Type} (dag : PolDag R) (spec : ProofBackendSpec) (e : DpEntry) :
    Nat := priceMetricsForBackend spec
      (dagMetricsOfSweep {initSweepState with committedCells := e.cells, maxRawDeg := e.maxRaw})
      (dagWcet dag)

@[expose] def cheaperEntry {R : Type} (dag : PolDag R) (spec : ProofBackendSpec)
    (a b : DpEntry) : DpEntry :=
  let p := a.price dag spec
  let q := b.price dag spec
  if q < p ∨ (q = p ∧ (b.cells < a.cells ∨ (b.cells = a.cells ∧ b.maxRaw < a.maxRaw)))
    then b else a

@[expose] def bestDpEntry {R : Type} (dag : PolDag R) (spec : ProofBackendSpec) :
    List DpEntry → Option DpEntry
  | [] => none
  | hd :: tl => some (tl.foldl (cheaperEntry dag spec) hd)

private theorem price_min {R : Type} (dag : PolDag R) (spec : ProofBackendSpec)
    (a b : DpEntry) :
    (cheaperEntry dag spec a b).price dag spec ≤ a.price dag spec ∧
    (cheaperEntry dag spec a b).price dag spec ≤ b.price dag spec := by
  unfold cheaperEntry
  dsimp only
  split
  · rename_i h
    exact ⟨h.elim Nat.le_of_lt (fun e => Nat.le_of_eq e.1), Nat.le_refl _⟩
  · rename_i h
    exact ⟨Nat.le_refl _, Nat.le_of_not_gt (fun lt => h (Or.inl lt))⟩

/-- No terminal tradeoff has lower backend price. Ties may be resolved by
the number of cells but never at the expense of a higher price. -/
theorem bestDpEntry_min {R : Type} (dag : PolDag R) (spec : ProofBackendSpec)
    (table : List DpEntry) (best : DpEntry) (found : bestDpEntry dag spec table = some best) :
    ∀ other ∈ table, best.price dag spec ≤ other.price dag spec := by
  cases table with
  | nil => contradiction
  | cons first rest =>
    have eq : rest.foldl (cheaperEntry dag spec) first = best := Option.some.inj found
    rw [← eq]
    clear eq found
    induction rest generalizing first with
    | nil =>
      intro e he
      rw [List.mem_singleton.mp he]
      exact Nat.le_refl _
    | cons b bs ih =>
      rw [List.foldl_cons]
      intro e he
      have low := ih (cheaperEntry dag spec first b) _ (.head _)
      rcases List.mem_cons.mp he with rfl | he
      · exact Nat.le_trans low (price_min dag spec _ _).1
      rcases List.mem_cons.mp he with rfl | he
      · exact Nat.le_trans low (price_min dag spec _ _).2
      exact ih _ _ (.tail _ he)

inductive CutSearchFailure where
  | widthExceeded
  | emptyFrontier
  | replayFailed
  deriving DecidableEq, Repr

@[expose] def nextFront {R : Type} (lastUse : Array Nat) (idx : Nat)
    (front : List (Nat × Nat)) (op : PolNodeOp R) (force : Bool) (out : Nat) :
    List (Nat × Nat) :=
  let pruned := front.filter (fun p => decide (idx < lastUse.getD p.1 0))
  if decide (idx < lastUse.getD idx 0) && (isCompoundOp op || force)
    then pruned ++ [(idx, out)] else pruned

@[expose] def extendEntry {R : Type} (lastUse : Array Nat) (idx : Nat) (op : PolNodeOp R)
    (force : Bool) (e : DpEntry) (raw : Nat) (cut : Bool) : DpEntry :=
  { frontier := nextFront lastUse idx e.frontier op force (if cut then 1 else raw)
    cells := if cut then e.cells + 1 else e.cells
    maxRaw := Nat.max e.maxRaw raw
    maskRev := cut :: e.maskRev }

@[expose] def dpStep {R : Type} (nodes : Array (PolNode R)) (lastUse : Array Nat)
    (idx cap : Nat) (nd : PolNode R) (force : Bool) (e : DpEntry) : List DpEntry :=
  let raw := rawDegFromFrontier nodes e.frontier nd.op
  -- An optional cut never helps below degree two. A forced cut on a
  -- constant increases outgoing degree and must stay in the frontier.
  if cutGateDegree force raw ≤ cap then
    let addCand := extendEntry lastUse idx nd.op force e raw
    if force then [addCand true]
    else if 1 < raw then [addCand false, addCand true]
    else [addCand false]
  else []

@[expose] def dpLayer {R : Type} (nodes : Array (PolNode R)) (lastUse : Array Nat)
    (idx cap : Nat) (nd : PolNode R) (force : Bool) (table : List DpEntry) : List DpEntry :=
  coalesceDp (table.flatMap (dpStep nodes lastUse idx cap nd force))

@[expose] def dpLoop {R : Type} (nodes : Array (PolNode R)) (lastUse : Array Nat)
    (isOutput : Array Bool) (cap width : Nat) (commitOutputs : Bool)
    (idx : Nat) (table : List DpEntry) (peakW : Nat) :
    List (PolNode R) → Option (List DpEntry × Nat)
  | [] => some (table, peakW)
  | nd :: rest =>
    let force := commitOutputs && isOutput.getD idx false
    let nextTable := dpLayer nodes lastUse idx cap nd force table
    let curPeak := nextTable.foldl (fun mx e => Nat.max mx e.frontier.length) peakW
    if curPeak ≤ width then
      dpLoop nodes lastUse isOutput cap width commitOutputs (idx + 1) nextTable curPeak rest
    else none

@[expose] def outputFlags (outputs : List Nat) (n : Nat) : Array Bool :=
  outputs.foldl (fun a j => a.setIfInBounds j true) (Array.replicate n false)

/-- Build the bounded table. Only live degrees and the historical peak
can affect future degrees. Keeping the minimum cell count for a fixed key
uses monotonicity of every backend in its cell count. -/
@[expose] def terminalFrontier {R : Type} (dag : PolDag R) (maxDeg maxFrontierWidth : Nat)
    (commitOutputs : Bool) : Option (List DpEntry × Nat) :=
  let lastUse := computeLastUse dag
  let nodes := dag.nodes.toArray
  let isOutput := outputFlags dag.outputs nodes.size
  let initTable : List DpEntry := [{ frontier := [], cells := 0, maxRaw := 0, maskRev := [] }]
  dpLoop nodes lastUse isOutput maxDeg maxFrontierWidth commitOutputs 0 initTable 0 dag.nodes

@[expose] def frontierProposal {R : Type} (dag : PolDag R) (maxDeg maxFrontierWidth : Nat)
    (commitOutputs : Bool) (spec : ProofBackendSpec := defaultBinPcsSpec) :
    Except CutSearchFailure (List Bool × Nat) :=
  match terminalFrontier dag maxDeg maxFrontierWidth commitOutputs with
  | none => .error .widthExceeded
  | some (table, peak) =>
    match bestDpEntry dag spec table with
    | none => .error .emptyFrontier
    | some best =>
      let mask := best.maskRev.reverse
      if dagBackendCost spec (applyCutMask dag mask) = best.price dag spec then
        .ok (mask, peak)
      else .error .replayFailed

/-- Check all output commitments with one shared mask array, including
non-monotone output orders and repeated indices. -/
@[expose] def outputsCovered (force : Bool) (outputs : List Nat) (mask : List Bool) : Bool :=
  if force then
    let cuts := mask.toArray
    outputs.all fun o => cuts.getD o false
  else true

/-- Constant-time lookup has the same semantics as the head of the
corresponding suffix. This statement requires no out-of-bounds axiom. -/
private theorem arrayRead_drop {α : Type} (xs : List α) (i : Nat) (d : α) :
    xs.toArray.getD i d = (xs.drop i).head?.getD d := by
  induction xs generalizing i with
  | nil =>
    rw [List.drop_nil, Array.getD]
    split
    · rename_i h
      exact absurd h (Nat.not_lt_zero _)
    · rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.drop_succ_cons, ← ih, Array.getD, Array.getD]
      split <;> split
      · rfl
      · rename_i ok bad
        exact absurd (Nat.lt_of_succ_lt_succ ok) bad
      · rename_i bad ok
        exact absurd (Nat.succ_lt_succ ok) bad
      · rfl

theorem listGetD_drop {α : Type} (xs : List α) (i : Nat) (d : α) :
    listGetD xs i d = (xs.drop i).head?.getD d := by
  induction xs generalizing i with
  | nil => simp [listGetD]
  | cons x xs ih => cases i with
    | zero => rfl
    | succ j => exact ih j

theorem lookup_agrees {α : Type} (xs : List α) (i : Nat) (d : α) :
    xs.toArray.getD i d = listGetD xs i d := by
  rw [arrayRead_drop, listGetD_drop]

section
variable {R : Type} [DecidableEq R]

/-- A successful replay binds the requested output policy, degree cap,
backend price and exact mask. The candidate cannot substitute a larger cap. -/
structure CutReplay (dag : PolDag R) (cap : Nat) (force : Bool)
    (spec : ProofBackendSpec) (width : Nat) (mask : List Bool) where
  peak : Nat
  fits : peak ≤ width
  found : frontierProposal dag cap width force spec = .ok (mask, peak)
  outputs : outputsCovered force dag.outputs mask = true
  checked : checkCutFeasible dag (applyCutMask dag mask) ⟨mask, cap⟩ = true

/-- A legalizing cut can increase cost or degree, so account for its
degree drift even when there is no directed backend rewrite. -/
@[expose] def CutReplay.rbrDelta {dag : PolDag R} {cap : Nat} {force : Bool}
    {spec : ProofBackendSpec} {width : Nat} {mask : List Bool}
    (_cert : CutReplay dag cap force spec width mask) :=
  cutRbrDelta spec dag (applyCutMask dag mask)

inductive CutSearchResult (dag : PolDag R) (cap : Nat) (force : Bool)
    (spec : ProofBackendSpec) (width : Nat) where
  | verifiedCandidate (mask : List Bool) (cert : CutReplay dag cap force spec width mask)
  | unknown (reason : CutSearchFailure)

/-- Replay the winning entry, including commitments required by the caller.
In particular a cut *at* an over-cap node cannot repair its raw degree. -/
@[expose] def searchMinBackendCostCuts (dag : PolDag R)
    (maxDeg : Nat) (maxFrontierWidth : Nat := 6) (commitOutputs : Bool := true)
    (spec : ProofBackendSpec := defaultBinPcsSpec) :
    CutSearchResult dag maxDeg commitOutputs spec maxFrontierWidth :=
  match hp : frontierProposal dag maxDeg maxFrontierWidth commitOutputs spec with
  | .error why => .unknown why
  | .ok (mask, peak) =>
    if hw : peak ≤ maxFrontierWidth then
      if ho : outputsCovered commitOutputs dag.outputs mask = true then
        if hc : checkCutFeasible dag (applyCutMask dag mask) ⟨mask, maxDeg⟩ = true then
          .verifiedCandidate mask ⟨peak, hw, hp, ho, hc⟩
        else .unknown .replayFailed
      else .unknown .replayFailed
    else .unknown .widthExceeded

variable {dag : PolDag R} {cap : Nat} {force : Bool} {spec : ProofBackendSpec} {limit : Nat}

/-- Computable projection for comparing a closed search to a known plan.
It deliberately omits the failure case's reason, never supplying a default mask. -/
@[expose] def CutSearchResult.summary? :
    CutSearchResult dag cap force spec limit → Option (List Bool × Nat)
  | .verifiedCandidate mask cert => some (mask, cert.peak)
  | .unknown _ => none

/-- The exact failed branch is observable without weakening the result type. -/
@[expose] def CutSearchResult.failure? :
    CutSearchResult dag cap force spec limit → Option CutSearchFailure
  | .verifiedCandidate _ _ => none
  | .unknown why => some why

/-- A successful replay exposes exactly the mask and peak returned by the
frontier computation at the requested width. -/
theorem CutSearchResult.provenance (r : CutSearchResult dag cap force spec limit)
    {mask : List Bool} {peak : Nat} (h : r.summary? = some (mask, peak)) :
    frontierProposal dag cap limit force spec = .ok (mask, peak) ∧ peak ≤ limit := by
  cases r with
  | unknown _ => cases h
  | verifiedCandidate m cert =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h :
      (m, cert.peak) = (mask, peak))
    exact ⟨cert.found, cert.fits⟩

/-- Construct a successful search summary without redoing a symbolic replay. -/
theorem searchMinBackendCostCuts_summary {mask : List Bool} {peak : Nat}
    (hp : frontierProposal dag cap limit force spec = .ok (mask, peak)) (hw : peak ≤ limit)
    (ho : outputsCovered force dag.outputs mask = true)
    (hc : checkCutFeasible dag (applyCutMask dag mask) ⟨mask, cap⟩ = true) :
    (searchMinBackendCostCuts dag cap limit force spec).summary? = some (mask, peak) := by
  unfold searchMinBackendCostCuts
  split
  · rename_i _ h
    cases h.symm.trans hp
  · rename_i _ _ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (h.symm.trans hp))
    rw [dite_eq_left hw, dite_eq_left ho, dite_eq_left hc]
    rfl

theorem searchMinBackendCostCuts_checked (width : Nat) {mask : List Bool} {peak : Nat}
    (h : (searchMinBackendCostCuts dag cap width force spec).summary? = some (mask, peak)) :
    checkCutFeasible dag (applyCutMask dag mask) ⟨mask, cap⟩ = true ∧
      (force = true → ∀ o ∈ dag.outputs, listGetD mask o false = true) := by
  cases e : searchMinBackendCostCuts dag cap width force spec with
  | unknown _ => rw [e] at h; cases h
  | verifiedCandidate m cert =>
    rw [e] at h
    have hm : m = mask := congrArg Prod.fst (Option.some.inj h)
    subst mask
    refine ⟨cert.checked, ?_⟩
    intro hf
    have ho := cert.outputs
    simpa only [outputsCovered, hf, ↓reduceIte, List.all_eq_true, lookup_agrees] using ho

theorem searchMinBackendCostCuts_price (width : Nat)
    {mask : List Bool} {peak : Nat}
    (h : (searchMinBackendCostCuts dag cap width force spec).summary? = some (mask, peak)) :
    ∃ table, terminalFrontier dag cap width force = some (table, peak) ∧
      ∀ e ∈ table, dagBackendCost spec (applyCutMask dag mask) ≤ e.price dag spec := by
  have hp := (CutSearchResult.provenance _ h).1
  unfold frontierProposal at hp
  split at hp
  · contradiction
  · rename_i table w hw
    split at hp
    · contradiction
    · rename_i best hbest
      dsimp only at hp
      split at hp
      · rename_i verifiedPrice
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hp)
        exact ⟨table, hw, fun e he =>
          Nat.le_trans (Nat.le_of_eq verifiedPrice) (bestDpEntry_min _ _ _ _ hbest e he)⟩
      · contradiction

/-- A successful search is a legal placement for all valuations, including
graphs that originally exceeded the cap. It realizes the minimum price among
the terminal entries returned by the width-bounded search. -/
theorem searchMinBackendCostCuts_sound (C : CommRingModel R) (width : Nat)
    {mask : List Bool} {peak : Nat}
    (h : (searchMinBackendCostCuts dag cap width force spec).summary? = some (mask, peak)) :
    let after := applyCutMask dag mask
    (∀ env guards, evalPolDag C env guards after = evalPolDag C env guards dag) ∧
    (sweepDagChecked after.nodes ⟨mask, cap⟩).maxRawDeg ≤ cap ∧
    ∃ table, terminalFrontier dag cap width force = some (table, peak) ∧
      ∀ e ∈ table, dagBackendCost spec after ≤ e.price dag spec := by
  have hs := checkCutFeasible_sound C dag _ _ (searchMinBackendCostCuts_checked width h).1
  exact ⟨hs.1, hs.2.1, searchMinBackendCostCuts_price width h⟩

end

/-- Reporting data for downstream lowering and benchmarks. Verifiers consume
`CutSearchResult` and its replay proof, never a reported `usedExactFpt` flag. -/
structure CutDpResult (R : Type) where
  cert         : CutAssignCert
  optimizedDag : PolDag R
  committedCells : Nat
  usedExactFpt : Bool
  maxFrontier  : Nat
  deriving DecidableEq, Repr

section
variable {R : Type} [DecidableEq R] {dag : PolDag R} {cap : Nat} {force : Bool}
    {spec : ProofBackendSpec} {limit : Nat}

/-- Only a successful search can be materialized. Derive the cell count from
the returned mask rather than trusting the ranking accumulated by search. -/
@[expose] def CutSearchResult.get (r : CutSearchResult dag cap force spec limit)
    (ok : r.summary?.isSome = true) : CutDpResult R :=
  let p := r.summary?.get ok
  let c : CutAssignCert := ⟨p.1, cap⟩
  ⟨c, applyCutMask dag p.1, cutAssignCells c, true, p.2⟩

theorem CutSearchResult.get_eq (r : CutSearchResult dag cap force spec limit)
    (ok : r.summary?.isSome = true) {m : List Bool} {w : Nat}
    (h : r.summary? = some (m, w)) :
    r.get ok = ⟨⟨m, cap⟩, applyCutMask dag m, cutAssignCells ⟨m, cap⟩, true, w⟩ := by
  have hp : r.summary?.get ok = (m, w) := Option.get_of_eq_some ok h
  unfold get
  rw [hp]

theorem searchMinBackendCostCuts_applies_cert (r : CutSearchResult dag cap force spec limit)
    (ok : r.summary?.isSome = true) :
    (r.get ok).optimizedDag = applyCutMask dag (r.get ok).cert.cutMask := rfl

theorem erasePol_searchMinBackendCostCuts (r : CutSearchResult dag cap force spec limit)
    (ok : r.summary?.isSome = true) :
    erasePol (r.get ok).optimizedDag = erasePol dag :=
  erasePol_applyCutMask dag _

theorem evalPolDag_searchMinBackendCostCuts (C : CommRingModel R)
    (r : CutSearchResult dag cap force spec limit) (ok : r.summary?.isSome = true)
    (env : Nat → R) (condEnv : Nat → Bool) :
    evalPolDag C env condEnv (r.get ok).optimizedDag = evalPolDag C env condEnv dag :=
  evalPolDag_of_erasePol_eq C (erasePol_searchMinBackendCostCuts r ok).symm env condEnv

end

/-- A mandatory cut raises the constant's outgoing degree to one. Its
consumer therefore has raw degree two. Dropping the live slot would
misclassify this as a feasible width-zero, degree-one assignment. -/
@[expose] def forcedConstantDag : PolDag Int :=
  ⟨[⟨.const 0, .pos⟩, ⟨.input 0, .pos⟩, ⟨.mul 0 1, .pos⟩], [0, 2]⟩

theorem forced_constant_output_frontier :
    (searchMinBackendCostCuts forcedConstantDag 1 6 true).failure? = some .emptyFrontier ∧
    (searchMinBackendCostCuts forcedConstantDag 2 6 true).summary? = some ([true, false, true], 1) ∧
    (searchMinBackendCostCuts forcedConstantDag 1 6 false).summary? = some ([false, false, false], 0) ∧
    (sweepDagChecked forcedConstantDag.nodes ⟨[true, false, true], 1⟩).ok = false := by
  decide

/-- The terminal cut cannot make degree four fit under a cap of three.
One more frontier slot suffices to find the necessary predecessor cut. -/
@[expose] def squaredProductDag : PolDag Int :=
  ⟨[⟨.input 0, .pos⟩, ⟨.mul 0 0, .pos⟩, ⟨.mul 1 1, .pos⟩], [2]⟩

/-- Stop the frontier calculation itself at the width limit. Its caller also
rechecks the returned peak for defense in depth. A forced constant is live
at degree one even when its defining gate has degree zero. -/
theorem frontier_budget_regressions :
    frontierProposal squaredProductDag 3 0 true = .error .widthExceeded ∧
    frontierProposal forcedConstantDag 1 0 true = .error .widthExceeded ∧
    (searchMinBackendCostCuts (R := Int) ⟨[⟨.const 0, .pos⟩], [0]⟩ 0 6 true).failure? =
      some .emptyFrontier := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

theorem width_zero_no_unchecked_fallback :
    (searchMinBackendCostCuts squaredProductDag 3 0 true).failure? = some .widthExceeded ∧
    (searchMinBackendCostCuts squaredProductDag 3 0 true).summary? = none ∧
    (sweepDagChecked squaredProductDag.nodes ⟨[false, false, true], 3⟩).ok = false ∧
    (searchMinBackendCostCuts squaredProductDag 3 1 true).summary? = some ([false, true, true], 1) := by
  decide

theorem squaredProduct_checked :
    checkCutFeasible squaredProductDag (applyCutMask squaredProductDag [false, true, true])
      ⟨[false, true, true], 3⟩ = true ∧
    (∀ o ∈ squaredProductDag.outputs, listGetD [false, true, true] o false = true) := by
  have h := searchMinBackendCostCuts_checked 1 width_zero_no_unchecked_fallback.2.2.2
  exact ⟨h.1, h.2 rfl⟩

/-- Source shape is mandatory. An uncut input can require an output
commitment whose cost exceeds that of the original polarities. -/
theorem cut_search_replays_scope_and_cost :
    (searchMinBackendCostCuts (R := Int) ⟨[⟨.mul 0 0, .pos⟩], [0]⟩ 2).failure? =
      some .replayFailed ∧
    (searchMinBackendCostCuts (R := Int) ⟨[⟨.input 0, .neg⟩], [0]⟩ 1).summary? =
      some ([true], 0) := by
  decide

@[expose] def uncutProduct : PolDag Int :=
  ⟨[⟨.input 0, .neg⟩, ⟨.input 1, .neg⟩, ⟨.mul 0 1, .neg⟩, ⟨.mul 2 2, .neg⟩], [3]⟩

theorem uncut_product_legalized :
    (dagCircuitMetrics uncutProduct).maxDegree = 4 ∧
    (searchMinBackendCostCuts uncutProduct 2).summary? = some ([false,false,true,true], 1) ∧
    checkCutFeasible uncutProduct (applyCutMask uncutProduct [false,false,true,true])
      ⟨[false,false,true,true], 2⟩ = true ∧
    checkCutAssign uncutProduct (applyCutMask uncutProduct [false,false,true,true])
      ⟨[false,false,true,true], 2⟩ defaultBinPcsSpec = false := by decide

@[expose] def tensorTradeoff : PolDag Int :=
  ⟨uncutProduct.nodes ++ [⟨.mul 3 3, .neg⟩], [4]⟩

@[expose] def tensorSpec : ProofBackendSpec :=
  { defaultBinPcsSpec with family := .hashCodewordBcs .tensorZoda }

theorem choose_tensor_price :
    dagBackendCost tensorSpec (applyCutMask tensorTradeoff [false,false,false,false,true]) = 101 ∧
    dagBackendCost tensorSpec (applyCutMask tensorTradeoff [false,false,true,true,true]) = 73 ∧
    (searchMinBackendCostCuts tensorTradeoff 8 6 true tensorSpec).summary? =
      some ([false,false,true,true,true], 1) := by decide

/-- Equal cell counts can carry different historical raw degrees. Both
degree-four proposals meet the cap, but only the earlier cut meets the price. -/
@[expose] def priceTieDag : PolDag Int :=
  ⟨[⟨.input 0, .neg⟩, ⟨.mul 0 0, .pos⟩, ⟨.mul 1 1, .neg⟩, ⟨.mul 2 0, .pos⟩], [3]⟩

theorem frontier_remembers_raw_degree :
    dagBackendCost defaultBinPcsSpec priceTieDag = 70 ∧
    dagBackendCost defaultBinPcsSpec (applyCutMask priceTieDag [false, false, true, true]) = 76 ∧
    (searchMinBackendCostCuts priceTieDag 4 6 true).summary? = some ([false, true, false, true], 1) := by
  decide

/-- A second cut makes this degree-seventeen chain affordable. -/
@[expose] def priceTradeoffDag : PolDag Int :=
  ⟨[⟨.input 0, .neg⟩, ⟨.mul 0 0, .neg⟩, ⟨.mul 1 1, .neg⟩, ⟨.mul 2 2, .pos⟩,
    ⟨.mul 3 3, .neg⟩, ⟨.mul 4 0, .pos⟩], [5]⟩

theorem frontier_trades_cells_for_degree :
    dagBackendCost defaultBinPcsSpec priceTradeoffDag = 102 ∧
    dagBackendCost defaultBinPcsSpec
      (applyCutMask priceTradeoffDag [false, false, false, false, false, true]) = 132 ∧
    dagBackendCost defaultBinPcsSpec
      (applyCutMask priceTradeoffDag [false, false, true, false, false, true]) = 84 ∧
    (searchMinBackendCostCuts priceTradeoffDag 17 6 true).summary? =
      some ([false, false, true, false, false, true], 1) ∧
    (searchMinBackendCostCuts priceTradeoffDag 17 6 true
      { defaultBinPcsSpec with family := .clearWitness }).summary? =
      some ([false, false, false, false, false, true], 1) := by
  decide

end Aurora.Rewrite.CutDp

end
