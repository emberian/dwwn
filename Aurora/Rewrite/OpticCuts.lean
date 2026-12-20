module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.HypergraphFootprint
public import Aurora.Rewrite.CutOptimal
import all Aurora.Core.OpenHypergraph.Net
import all Aurora.Core.OpenHypergraph.Basic
import all Aurora.Core.Syntax
import all Aurora.Core.ModesAndGrades

/-! # Cut placement on the graded optic

Use the very same scalar rows that drive primal evaluation and differentiation.
There is one decision per scalar target, even inside a multi-output contraction.
Natural tape entries are mandatory but are not themselves commitment decisions.
A wire in both sets occupies only one residual port.
-/

set_option backward.match.sparseCases false

public section
namespace Aurora.Rewrite
open Aurora.Core.Syntax Aurora.Core.OpenHypergraph Aurora.Proof.FoldCore
open Aurora.Meta.Stage

variable {Sig : AlgSig}

namespace OpticCut

/-- The canonical row paired with the wires to release after this write. -/
abbrev Scheduled (Sig : AlgSig) := (Nat × List (Monomial Sig)) × List Nat

/-- Last reads are marked by overwriting an array in order. Unused targets
expire immediately. Unsupported operations fail just as in evalRegime. -/
@[expose] def schedule (net : HNet Sig) : Option (List (Scheduled Sig)) := do
  let rs := (← net.edges.mapM rows).flatten.zipIdx
  let lastUse := rs.foldl (fun (a : Array Nat) p =>
    (p.1.2.flatMap reads).foldl (fun t w => t.setIfInBounds w p.2) a)
    (Array.replicate net.wires.length 0)
  return rs.map fun p =>
    (p.1, (p.1.1 :: p.1.2.flatMap reads).filter fun w => lastUse.getD w 0 ≤ p.2)

/-- Empty slots read as independent inputs of degree one. -/
@[expose] def degree (ds : Array (Option Nat)) (w : Nat) : Nat :=
  (ds.getD w none).getD 1

@[expose] def termDegree (ds : Array (Option Nat)) : Monomial Sig → Nat
  | .lit .. => 0
  | .route _ w | .lin _ _ w => degree ds w
  | .bil _ a b => degree ds a + degree ds b

@[expose] def rowDegree (ds : Array (Option Nat)) (ms : List (Monomial Sig)) : Nat :=
  ms.foldl (fun d m => max d (termDegree ds m)) 0

structure State where
  live : Array (Option Nat)
  peak : Nat
  cells : Nat
  extra : Nat
  deriving DecidableEq

@[expose] def initial (net : HNet Sig) : State :=
  ⟨Array.replicate net.wires.length none, if net.inputs.isEmpty then 0 else 1, 0, 0⟩

@[expose] def mandatory (net : HNet Sig) : List Nat :=
  (slopes net).filterMap OSt.resW

@[expose] def advance (slots : Array (List Nat)) (s : State) (p : Scheduled Sig)
    (b : Bool) : State :=
  let w := p.1.1
  let d := rowDegree s.live p.1.2
  let next := s.live.setIfInBounds w (some (if b then 1 else d))
  ⟨p.2.foldl (fun a i => a.setIfInBounds i none) next,
   max s.peak (cutGateDegree b d),
   s.cells + (if b then 1 else 0),
   s.extra + (if b && !hasSlot slots w then 1 else 0)⟩

@[expose] def sweep (slots : Array (List Nat)) (mask : CutMask)
    (s : State) (ps : List (Scheduled Sig)) : State :=
  ps.foldl (fun a p => advance slots a p (mask.getD p.1.1 false)) s

@[expose] def selected (net : HNet Sig) (mask : CutMask) : List Nat :=
  (List.range (min mask.size net.wires.length)).filter (fun w => mask.getD w false)

@[expose] def backend (spec : ProofBackendSpec) (n peak cells : Nat) : Nat :=
  priceMetricsForBackend spec ⟨cells, max 1 peak, 0, 0, 0⟩ n

end OpticCut
open OpticCut

/-- One forward pass after scheduling. Time is linear in wires and the
incidences of the scalar polynomial rows (including matrix coefficients).
An over-cap product cannot be repaired by cutting its result. -/
@[expose] def checkOpticCutMask (net : HNet Sig) (cap : Nat) (spec : ProofBackendSpec)
    (mask : CutMask) : Option Nat :=
  let tape := OSt.tape mask net
  if wfGraded (toHg net) && wfGraded (toHg { net with outputs := net.outputs ++ tape }) then
    match schedule net with
    | none => none
    | some ps =>
      let st := sweep (markSlots (mandatory net)) mask (initial net) ps
      if st.peak ≤ cap then
        some (backend spec net.edges.length st.peak (selected net mask).length + tape.length)
      else none
  else none

namespace OpticCut

/-- Keep one reconstruction per exact state, including both statistics
which affect final price. The dead slots in live are all none. -/
abbrev Candidate := State × CutMask

@[expose] def merge (t : List Candidate) (c : Candidate) : List Candidate :=
  if t.any (fun e => decide (e.1 = c.1)) then t else c :: t

/-- Buckets only accelerate lookup. A collision can never discard a state:
merge checks equality of the entire key, including the historical peak.
Reduce the accumulator at each step to bound the integer size. -/
@[expose] def bucket (s : State) (n : Nat) : Nat :=
  let seed := (s.peak * 1000003 + s.cells) * 1000003 + s.extra
  let h := s.live.foldl (fun a d =>
    (a * 65599 + (d.map Nat.succ).getD 0) % 2147483647) seed
  h % n

abbrev Buckets := Array (List Candidate)

@[expose] def insertBucket (t : Buckets) (c : Candidate) : Buckets :=
  t.modify (bucket c.1 t.size) (fun xs => merge xs c)

@[expose] def coalesce (xs : List Candidate) : List Candidate :=
  (xs.foldl insertBucket (Array.replicate (xs.length + 1) [])).foldr (· ++ ·) []

@[expose] def extend (slots : Array (List Nat)) (p : Scheduled Sig)
    (c : Candidate) (b : Bool) : Candidate :=
  (advance slots c.1 p b, c.2.setIfInBounds p.1.1 b)

@[expose] def expand (slots : Array (List Nat)) (cap : Nat) (p : Scheduled Sig)
    (t : List Candidate) : List Candidate :=
  coalesce ((t.flatMap (fun c => [extend slots p c false, extend slots p c true])).filter
    (fun e => e.1.peak ≤ cap))

@[expose] def fits (width : Nat) (c : Candidate) : Bool :=
  decide (c.1.live.foldl (fun n d => if d.isSome then n + 1 else n) 0 ≤ width)

/-- At most (cap+1)^width live degree tuples for each choice of
peak and the two bounded counts. The live domain depends only on
the schedule, never on the decisions. Overflow aborts the entire
search, so no wider competitor is silently discarded. -/
@[expose] def run (slots : Array (List Nat)) (cap width : Nat) :
    List (Scheduled Sig) → List Candidate → Option (List Candidate)
  | [], t => some t
  | p :: ps, t =>
    let next := expand slots cap p t
    if next.all (fits width) then run slots cap width ps next else none

@[expose] def score (spec : ProofBackendSpec) (n base : Nat) (s : State) : Nat :=
  backend spec n s.peak s.cells + (base + s.extra)

@[expose] def cheaper (cost : State → Nat) (a b : Candidate) : Candidate :=
  if cost a.1 ≤ cost b.1 then a else b

@[expose] def cheapest (cost : State → Nat) : List Candidate → Option Candidate
  | [] => none
  | c :: cs => some (cs.foldl (cheaper cost) c)

end OpticCut

/-- Input commitments cannot reduce degree or tape. Search branches on
targets only and independently replays the winning full-size mask. -/
@[expose] def searchOpticCutMask (net : HNet Sig) (cap width : Nat) (spec : ProofBackendSpec) :
    Option CutMask := do
  let ps ← schedule net
  let ids := ps.map (fun p => p.1.1)
  if ids.Nodup ∧ ids.all (fun w => w < net.wires.length) = true then
    let must := mandatory net
    let t ← run (markSlots must) cap width ps [(initial net, Array.replicate net.wires.length false)]
    let cost := score spec net.edges.length (dedup must).length
    let best ← cheapest cost t
    if checkOpticCutMask net cap spec best.2 = some (cost best.1) then some best.2 else none
  else none

namespace OpticCut

private theorem merge_rep (t : List Candidate) (c : Candidate) (k : State)
    (h : ∃ d ∈ c :: t, d.1 = k) : ∃ d ∈ merge t c, d.1 = k := by
  unfold merge
  split
  · next hit =>
    obtain ⟨d, hd, eq⟩ := h
    rcases List.mem_cons.mp hd with rfl | hd
    · obtain ⟨r, hr, matchKey⟩ := List.any_eq_true.mp hit
      exact ⟨r, hr, (of_decide_eq_true matchKey).trans eq⟩
    · exact ⟨d, hd, eq⟩
  · exact h

private theorem bucket_lt (k : State) {n : Nat} (pos : 0 < n) : bucket k n < n :=
  Nat.mod_lt _ pos

private theorem insert_rep (t : Buckets) (pos : 0 < t.size) (c : Candidate) (k : State)
    (h : c.1 = k ∨ ∃ d ∈ t.getD (bucket k t.size) [], d.1 = k) :
    ∃ d ∈ (insertBucket t c).getD (bucket k (insertBucket t c).size) [], d.1 = k := by
  simp only [insertBucket, Array.size_modify, Array.getD_eq_getD_getElem?,
    Array.getElem?_modify, getElem?_pos t (bucket k t.size) (bucket_lt k pos), Option.getD_some] at h ⊢
  split
  · apply merge_rep
    rcases h with eq | ⟨d, hd, eq⟩
    · exact ⟨c, .head _, eq⟩
    · exact ⟨d, .tail _ hd, eq⟩
  · next ne =>
    exact h.resolve_left (fun eq => ne (congrArg (fun s => bucket s t.size) eq))

private theorem fold_rep (xs : List Candidate) (t : Buckets) (pos : 0 < t.size) (k : State)
    (h : (∃ c ∈ xs, c.1 = k) ∨ ∃ c ∈ t.getD (bucket k t.size) [], c.1 = k) :
    ∃ c ∈ (xs.foldl insertBucket t).toList.flatten, c.1 = k := by
  induction xs generalizing t with
  | nil =>
    obtain ⟨c,hc,eq⟩ := h.resolve_left (by simp)
    rw [Array.getD_eq_getD_getElem?, getElem?_pos t (bucket k t.size) (bucket_lt k pos),
      Option.getD_some] at hc
    exact ⟨c, List.mem_flatten.mpr
      ⟨_, Array.getElem_mem_toList (bucket_lt k pos), hc⟩, eq⟩
  | cons a xs ih =>
    rw [List.foldl_cons]
    apply ih (insertBucket t a) (by simpa only [insertBucket, Array.size_modify] using pos)
    rcases h with ⟨c, hc, eq⟩ | old
    · rcases List.mem_cons.mp hc with heq | hc
      · subst c
        exact .inr (insert_rep t pos a k (.inl eq))
      · exact .inl ⟨c, hc, eq⟩
    · exact .inr (insert_rep t pos a k (.inr old))

private theorem foldBuckets (t : Buckets) : t.foldr (· ++ ·) [] = t.toList.flatten := by
  rw [← Array.foldr_toList]
  induction t.toList with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons, List.flatten_cons, ih]

private theorem coalesce_rep (xs : List Candidate) (k : State)
    (h : ∃ c ∈ xs, c.1 = k) : ∃ c ∈ coalesce xs, c.1 = k := by
  rw [coalesce, foldBuckets]
  exact fold_rep xs (Array.replicate (xs.length + 1) []) (by simp) k (.inl h)

private theorem expand_rep (slots : Array (List Nat)) (cap : Nat) (p : Scheduled Sig)
    (t : List Candidate) (c : Candidate) (hc : c ∈ t) (b : Bool)
    (h : (advance slots c.1 p b).peak ≤ cap) :
    ∃ d ∈ expand slots cap p t, d.1 = advance slots c.1 p b := by
  unfold expand
  apply coalesce_rep
  refine ⟨extend slots p c b, List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨c, hc, ?_⟩, decide_eq_true h⟩, rfl⟩
  cases b
  · exact .head _
  · exact .tail _ (.head _)

private theorem sweep_peak (slots : Array (List Nat)) (mask : CutMask) (s : State)
    (ps : List (Scheduled Sig)) : s.peak ≤ (sweep slots mask s ps).peak := by
  induction ps generalizing s with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    exact Nat.le_trans (Nat.le_max_left _ _)
      (ih (advance slots s p (mask.getD p.1.1 false)))

/-- Follow any legal mask, including arbitrarily padded or short masks.
Merging only identifies states whose continuation is identical. -/
theorem run_covers (slots : Array (List Nat)) (cap width : Nat) (mask : CutMask)
    (ps : List (Scheduled Sig)) (t out : List Candidate) (c : Candidate) (hc : c ∈ t)
    (ok : (sweep slots mask c.1 ps).peak ≤ cap)
    (done : run slots cap width ps t = some out) :
    ∃ d ∈ out, d.1 = sweep slots mask c.1 ps := by
  induction ps generalizing t c with
  | nil =>
    rw [run] at done
    cases done
    exact ⟨c, hc, rfl⟩
  | cons p ps ih =>
    let s := advance slots c.1 p (mask.getD p.1.1 false)
    change (sweep slots mask s ps).peak ≤ cap at ok
    have le := Nat.le_trans (sweep_peak slots mask s ps) ok
    obtain ⟨d, hd, eq⟩ := expand_rep slots cap p t c hc (mask.getD p.1.1 false) le
    rw [run] at done
    dsimp only at done
    split at done
    · change ∃ e ∈ out, e.1 = sweep slots mask s ps
      change d.1 = s at eq
      rw [← eq] at ok ⊢
      exact ih _ d hd ok done
    · contradiction

private theorem cheapest_low (cost : State → Nat) (t : List Candidate) (best : Candidate)
    (found : cheapest cost t = some best) :
    ∀ c ∈ t, cost best.1 ≤ cost c.1 := by
  cases t with
  | nil => contradiction
  | cons a rest =>
    have eq : rest.foldl (cheaper cost) a = best := Option.some.inj found
    rw [← eq]
    clear eq found
    induction rest generalizing a with
    | nil =>
      intro c hc
      rw [List.mem_singleton.mp hc]
      exact Nat.le_refl _
    | cons b bs ih =>
      rw [List.foldl_cons]
      intro c hc
      have low := ih (cheaper cost a b) _ (.head _)
      have le : cost (cheaper cost a b).1 ≤ cost a.1 ∧
          cost (cheaper cost a b).1 ≤ cost b.1 := by
        unfold cheaper
        split
        · next h => exact ⟨Nat.le_refl _, h⟩
        · next h => exact ⟨Nat.le_of_not_ge h, Nat.le_refl _⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Nat.le_trans low le.1
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Nat.le_trans low le.2
      exact ih _ _ (.tail _ hc)

/-- Cell and residual increments are counted separately. -/
theorem sweep_counts (slots : Array (List Nat)) (mask : CutMask)
    (s : State) (ps : List (Scheduled Sig)) :
    let ids := ps.map fun p => p.1.1
    let out := sweep slots mask s ps
    out.cells = s.cells + (ids.filter fun w => mask.getD w false).length ∧
    out.extra = s.extra + (ids.filter fun w => mask.getD w false && !hasSlot slots w).length := by
  induction ps generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    let b := mask.getD p.1.1 false
    let t := advance slots s p b
    obtain ⟨a, e⟩ := ih t
    simp only [sweep, List.foldl_cons, List.map_cons] at a e ⊢
    rw [a, e]
    change (s.cells + (if b then 1 else 0)) + _ = _ ∧
      (s.extra + (if b && !hasSlot slots p.1.1 then 1 else 0)) + _ = _
    simp only [← List.countP_eq_length_filter, List.countP_cons, b]
    constructor <;> rw [Nat.add_assoc] <;> exact congrArg (Nat.add _) (Nat.add_comm _ _)

private theorem selected_mem (net : HNet Sig) (m : CutMask) {w : Nat}
    (lt : w < net.wires.length) (h : m.getD w false = true) : w ∈ selected net m := by
  have bound : w < m.size := by
    by_cases ok : w < m.size
    · exact ok
    · simp [Array.getD, ok] at h
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_min.mpr ⟨bound, lt⟩), h⟩

/-- The price includes each selected wire exactly once even if it has
many consumers. Short masks have an implicit false suffix. -/
theorem selected_iff (net : HNet Sig) (mask : CutMask) (w : Nat) :
    w ∈ selected net mask ↔ w < net.wires.length ∧ mask.getD w false = true := by
  constructor
  · intro h
    obtain ⟨bound, cut⟩ := List.mem_filter.mp h
    exact ⟨(Nat.lt_min.mp (List.mem_range.mp bound)).2, cut⟩
  · exact fun h => selected_mem net mask h.1 h.2

private theorem score_lower (net : HNet Sig) (spec : ProofBackendSpec) (mask : CutMask)
    (ps : List (Scheduled Sig))
    (nd : (ps.map (fun p => p.1.1)).Nodup)
    (valid : ∀ w ∈ ps.map (fun p => p.1.1), w < net.wires.length) :
    let st := sweep (markSlots (mandatory net)) mask (initial net) ps
    score spec net.edges.length (dedup (mandatory net)).length st ≤
      backend spec net.edges.length st.peak (selected net mask).length +
        (toOptic mask net).residuals.length := by
  let ids := ps.map fun p => p.1.1
  let must := mandatory net
  let extra := ids.filter fun w => mask.getD w false && !hasSlot (markSlots must) w
  let base := dedup must
  have more (w : Nat) (hw : w ∈ extra) : w ∈ selected net mask ∧ w ∉ base := by
    obtain ⟨hi, yes⟩ := List.mem_filter.mp hw
    obtain ⟨hm, no⟩ := Bool.and_eq_true_iff.mp yes
    refine ⟨selected_mem net mask (valid w hi) hm, ?_⟩
    intro hb
    have yes := (hasSlot_markSlots must w).mpr ((mem_dedup _ _).mp hb)
    simp [yes] at no
  have unique : (base ++ extra).Nodup := by
    refine List.nodup_append.mpr ⟨dedup_nd _, nd.sublist List.filter_sublist, ?_⟩
    intro i hi j hj eq
    exact (more j hj).2 (eq ▸ hi)
  have tapeLe : base.length + extra.length ≤ (toOptic mask net).residuals.length := by
    rw [← List.length_append]
    apply unique.length_le_of_subset
    intro w hw
    change w ∈ dedup (must ++ selected net mask)
    rw [mem_dedup]
    rcases List.mem_append.mp hw with hb | he
    · exact List.mem_append_left _ ((mem_dedup _ _).mp hb)
    · exact List.mem_append_right _ (more w he).1
  have cellsLe : (ids.filter fun w => mask.getD w false).length ≤
      (selected net mask).length := by
    apply (nd.sublist List.filter_sublist).length_le_of_subset
    intro w hw
    obtain ⟨hi, hm⟩ := List.mem_filter.mp hw
    exact selected_mem net mask (valid w hi) hm
  obtain ⟨cells, tape⟩ := sweep_counts (markSlots must) mask (initial net) ps
  simp only [initial, Nat.zero_add] at cells tape
  intro st
  unfold score backend
  apply Nat.add_le_add
  · exact priceMetricsForBackend_mono_committed spec ⟨0, max 1 st.peak, 0, 0, 0⟩ net.edges.length
      st.cells (selected net mask).length (Nat.le_trans (Nat.le_of_eq cells) cellsLe)
  · exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_eq tape) base.length) tapeLe

end OpticCut

/-- Replay exposes the graded input check, the exact product bound and the
actual residual size (including compulsory bilinear operand wires). -/
theorem checkOpticCutMask_sound {net : HNet Sig} {cap : Nat} {spec : ProofBackendSpec}
    {mask : CutMask} {price : Nat} (ok : checkOpticCutMask net cap spec mask = some price) :
    wfGraded (toHg net) = true ∧
    ∃ ps, schedule net = some ps ∧
      let s := sweep (markSlots (mandatory net)) mask (initial net) ps
      s.peak ≤ cap ∧ price =
        backend spec net.edges.length s.peak (selected net mask).length +
          (toOptic mask net).residuals.length := by
  simp only [checkOpticCutMask] at ok
  split at ok
  · next hg =>
    split at ok
    · contradiction
    · next ps hit =>
      change (if (sweep (markSlots (mandatory net)) mask (initial net) ps).peak ≤ cap
        then some _ else none) = some price at ok
      split at ok
      · next bound => exact ⟨(Bool.and_eq_true_iff.mp hg).1, ps, hit, bound, (Option.some.inj ok).symm⟩
      · contradiction
  · contradiction

/-- Sending a wire to the residual tape counts as an additional read. In
particular this cannot copy or export a one-time blinding pad. -/
theorem checkOpticCutMask_forward_graded {net : HNet Sig} {cap : Nat}
    {spec : ProofBackendSpec} {mask : CutMask} {price : Nat}
    (ok : checkOpticCutMask net cap spec mask = some price) :
    wfGraded (toHg (toOptic mask net).fwd) = true := by
  simp only [checkOpticCutMask] at ok
  split at ok
  · next hg => exact (Bool.and_eq_true_iff.mp hg).2
  · contradiction

/-- Conditional optimality against every degree-feasible mask, independent
of its size, and including commitments on inputs and unused wires. -/
theorem searchOpticCutMask_optimal {net : HNet Sig} {cap width : Nat}
    {spec : ProofBackendSpec} {winner : CutMask}
    (found : searchOpticCutMask net cap width spec = some winner) :
    ∃ price, checkOpticCutMask net cap spec winner = some price ∧
      ∀ other p, checkOpticCutMask net cap spec other = some p → price ≤ p := by
  unfold searchOpticCutMask at found
  obtain ⟨ps, scheduled, found⟩ := Option.bind_eq_some_iff.mp found
  dsimp only at found
  split at found
  · next good =>
    obtain ⟨t, terminal, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨best, opt, found⟩ := Option.bind_eq_some_iff.mp found
    split at found
    · next replay =>
      cases found
      refine ⟨_, replay, ?_⟩
      intro other price ok
      obtain ⟨_, qs, hq, bound, paid⟩ := checkOpticCutMask_sound ok
      rw [scheduled] at hq
      cases hq
      let start : Candidate := (initial net, Array.replicate net.wires.length false)
      obtain ⟨c, hc, eq⟩ := run_covers (markSlots (mandatory net)) cap width other ps
        [start] t start (.head _) bound terminal
      let cost := score spec net.edges.length (dedup (mandatory net)).length
      have low := cheapest_low cost t best opt c hc
      rw [eq] at low
      rw [paid]
      exact Nat.le_trans low (score_lower net spec other ps good.1
        (fun w hw => of_decide_eq_true (List.all_eq_true.mp good.2 w hw)))
    · contradiction
  · contradiction

/-- Bound each declared target both before and after the reset. The
quantification is over positions rather than row values to cover every
occurrence, including repeated terms of a contraction. -/
theorem checkOpticCutMask_bounds {net : HNet Sig} {cap : Nat} {spec : ProofBackendSpec}
    {mask : CutMask} {price : Nat} (ok : checkOpticCutMask net cap spec mask = some price)
    (left : List (Scheduled Sig)) (p : Scheduled Sig) (right : List (Scheduled Sig))
    (atRow : schedule net = some (left ++ p :: right)) :
    let prior := sweep (markSlots (mandatory net)) mask (initial net) left
    let raw := rowDegree prior.live p.1.2
    raw ≤ cap ∧ (if mask.getD p.1.1 false then 1 else raw) ≤ cap := by
  obtain ⟨_, ps, hs, bound, _⟩ := checkOpticCutMask_sound ok
  rw [atRow] at hs
  cases hs
  intro prior raw
  let slots := markSlots (mandatory net)
  let next := advance slots prior p (mask.getD p.1.1 false)
  rw [sweep, List.foldl_append, List.foldl_cons] at bound
  have le : next.peak ≤ cap := Nat.le_trans (sweep_peak slots mask next right) bound
  exact (cutGateDegree_bounds _ _ _).mp (Nat.le_trans (Nat.le_max_right prior.peak _) le)

/-- A selected wire must actually occur in the compiled optic, whether
it was already a product operand or only selected by the mask. -/
theorem optic_cut_materialized (net : HNet Sig) (mask : CutMask) (w : Nat)
    (bound : w < net.wires.length) (cut : mask.getD w false = true) :
    w ∈ (toOptic mask net).residuals := by
  change w ∈ dedup (mandatory net ++ selected net mask)
  exact (mem_dedup _ _).mpr (List.mem_append_right _ (selected_mem net mask bound cut))

/-- The square feeds another product, so the cut is necessary at cap two.
Both the input and intermediate wire are already compulsory tape slots. -/
@[expose] def OpticCut.cubic (r : Sig.Regime) : HNet Sig :=
  ⟨List.replicate 3 ⟨.alg r, .omega, .pub⟩,
    [⟨.mul r, [0,0], [1]⟩, ⟨.mul r, [1,0], [2]⟩], [0], [], [2]⟩

theorem optic_cubic_required :
    searchOpticCutMask (cubic (Sig := stdAlgSig) .intRing) 2 1 CutDp.defaultBinPcsSpec = some #[false,true,false] ∧
    checkOpticCutMask (cubic (Sig := stdAlgSig) .intRing) 2 CutDp.defaultBinPcsSpec #[] = none ∧
    checkOpticCutMask (cubic (Sig := stdAlgSig) .intRing) 2 CutDp.defaultBinPcsSpec #[false,true,false] = some 40 := by
  simp only [searchOpticCutMask, checkOpticCutMask, wfGraded, ofHg_toHg]
  exact ⟨rfl, rfl, rfl⟩

/-- A closed lower bound against every competing mask. The intermediate
cut shares its tape slot with the product rule and resets degree two to one. -/
theorem optic_cubic_minimum :
    wfGraded (toHg (cubic (Sig := stdAlgSig) .intRing)) = true ∧
    1 ∈ (toOptic #[false,true,false] (cubic (Sig := stdAlgSig) .intRing)).residuals ∧
    ∀ mask price, checkOpticCutMask (cubic (Sig := stdAlgSig) .intRing) 2 CutDp.defaultBinPcsSpec mask = some price →
      40 ≤ price := by
  obtain ⟨found, _, checked⟩ := optic_cubic_required
  obtain ⟨price, same, low⟩ := searchOpticCutMask_optimal found
  rw [checked] at same
  cases same
  exact ⟨(checkOpticCutMask_sound checked).1,
    optic_cut_materialized (cubic (Sig := stdAlgSig) .intRing) #[false,true,false] 1 (by decide) rfl, low⟩

/-- Exporting the pad of a valid commitment must fail even with a
permissive degree cap and a backend that can afford the commitment. -/
@[expose] def OpticCut.blinded (r : Sig.Regime) : HNet Sig :=
  ⟨[⟨.alg r, .omega, .hid⟩, ⟨.alg r, .linExact, .hid⟩,
    ⟨.alg r, .omega, .hid⟩],
   [⟨.blindCommit r .blindedTwoParty 7 0, [0,1], [2]⟩], [0,1], [1], [2]⟩

theorem optic_pad_cut_rejected :
    wfGraded (toHg (toOptic #[] (blinded (Sig := stdAlgSig) .intRing)).fwd) = true ∧
    checkOpticCutMask (blinded (Sig := stdAlgSig) .intRing) 2 CutDp.defaultBinPcsSpec #[false,true] = none := by
  have checked : checkOpticCutMask (blinded (Sig := stdAlgSig) .intRing) 2 CutDp.defaultBinPcsSpec #[] = some 7 := by
    simp only [checkOpticCutMask, wfGraded, ofHg_toHg]
    rfl
  refine ⟨checkOpticCutMask_forward_graded checked, ?_⟩
  simp only [checkOpticCutMask, wfGraded, ofHg_toHg]
  rfl

end Aurora.Rewrite
end
