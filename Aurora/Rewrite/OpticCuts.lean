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

/-! ## Residual permission

Every residual port adds one borrow to the original read demand. A wire
that is legal both before and after this read must supply shared reads.
This is a per-wire condition, so enforce it before merging candidates.
-/

open Aurora.Core
open Aurora.Exec.OpenHypergraph (hgValid ffValid ffValid_iff)

/-- Index the defined wires and grade declarations once per search. -/
@[expose] def permissions (net : HNet Sig) : Array Bool :=
  let known := markSlots (definedAfter net.edges net.inputs)
  let wires := net.wires.toArray
  Array.ofFn fun i : Fin wires.size =>
    hasSlot known i.val && FIPGrade.subB .omega wires[i].grade

@[expose] def exportable (net : HNet Sig) : Nat → Bool :=
  let allowed := permissions net
  fun w => allowed.getD w false

private theorem exportable_iff (net : HNet Sig) (w : Nat) :
    exportable net w = true ↔ w ∈ definedAfter net.edges net.inputs ∧
      ∃ h : w < net.wires.length, FIPGrade.SubFIP .omega net.wires[w].grade := by
  simp only [exportable, Array.getD_eq_getD_getElem?]
  have sz : (permissions net).size = net.wires.length := by
    rw [permissions, Array.size_ofFn, List.size_toArray]
  by_cases h : w < net.wires.length
  · rw [Array.getElem?_eq_getElem (show w < (permissions net).size by rwa [sz]), Option.getD_some]
    simp only [permissions, Array.getElem_ofFn, Bool.and_eq_true,
      hasSlot_markSlots]
    exact and_congr_right fun _ => ⟨fun ok => ⟨h,ok⟩,fun ok => ok.choose_spec⟩
  · rw [Array.getElem?_eq_none (by rw [sz]; exact Nat.le_of_not_gt h)]
    exact ⟨fun ok => by contradiction,fun ok => (h ok.2.choose).elim⟩

private theorem mark_size {ws : List Nat} {a b : Array Bool}
    (hit : markFresh ws a = some b) : b.size = a.size := by
  induction ws generalizing a with
  | nil => cases hit; rfl
  | cons w ws ih =>
    rw [markFresh] at hit
    split at hit
    · exact (ih hit).trans Array.size_modify
    · contradiction

private theorem schedule_append {out d more : List Nat} {es : List (HEdge Sig)} {a : Array Bool}
    (ma : Marks a d) (ok : checkSchedule out es a = true)
    (extra : ∀ w ∈ more, w ∈ definedAfter es d ∧ w < a.size) :
    checkSchedule (out ++ more) es a = true := by
  induction es generalizing a d with
  | nil =>
    rw [checkSchedule, List.all_append, Bool.and_eq_true]
    refine ⟨ok, List.all_eq_true.mpr ?_⟩
    intro w hw
    obtain ⟨defn, bound⟩ := extra w hw
    exact beq_iff_eq.mpr ((Array.getElem?_eq_getElem bound).trans
      (congrArg some ((ma _ _ (Array.getElem?_eq_getElem bound)).mpr defn)))
  | cons e es ih =>
    rw [checkSchedule, Bool.and_eq_true] at ok ⊢
    refine ⟨ok.1, ?_⟩
    cases h : markFresh e.tgts a with
    | none => simp only [h] at ok; cases ok.2
    | some b =>
      apply ih (markFresh_spec ma h).2.2
      · simpa only [h] using ok.2
      · rw [mark_size h]
        exact extra

/-- Adding one deduplicated output changes just that wire's demand. -/
private theorem demand_append (net : HNet Sig) (tape : List Nat) (nd : tape.Nodup)
    {i : Nat} (lt : i < net.wires.length) :
    (demands {net with outputs := net.outputs ++ tape})[i]? =
      some (if i ∈ tape then ((demands net).getD i .bot).add .lin
            else (demands net).getD i .bot) := by
  have here : (demands net)[i]? = some ((demands net).getD i .bot) := by
    have a := demands_aux i (readPorts net) (Array.replicate net.wires.length .zero) .zero
      (by simp [lt])
    rw [Array.getD_eq_getD_getElem?, demands, a]
    rfl
  have count : tape.count i = if i ∈ tape then 1 else 0 := by
    induction tape with
    | nil => rfl
    | cons j js ih =>
      have ⟨fresh,rest⟩ := List.nodup_cons.mp nd
      by_cases eq : j = i
      · subst j
        simp only [List.count_cons_self, List.count_eq_zero_of_not_mem fresh, List.mem_cons_self,
          ↓reduceIte]
      · rw [List.count_cons_of_ne eq, ih rest]
        simp only [List.mem_cons, Ne.symm eq, false_or]
  simp only [demands, readPorts, ← List.append_assoc, List.foldl_append] at here ⊢
  rw [demands_aux i tape _ _ here, count]
  split <;> simp only [readsGrade, FIPGrade.zero_add]

private theorem shared_supply (d g : FIPGrade)
    (a : d ≠ .bot ∧ FIPGrade.SubFIP d g)
    (b : d.add .lin ≠ .bot ∧ FIPGrade.SubFIP (d.add .lin) g) :
    FIPGrade.SubFIP .omega g := by
  cases d <;> cases g <;> revert a b <;> decide

private theorem extra_supply (d g : FIPGrade)
    (a : d ≠ .bot ∧ FIPGrade.SubFIP d g)
    (b : FIPGrade.SubFIP .omega g) (valid : d = .zero ∨ d = .lin ∨ d = .omega) :
    d.add .lin ≠ .bot ∧ FIPGrade.SubFIP (d.add .lin) g := by
  rcases valid with rfl | rfl | rfl <;> cases g <;> revert a b <;> decide

private theorem demand_cases (net : HNet Sig) {i : Nat} (lt : i < net.wires.length) :
    let d := (demands net).getD i .bot
    d = .zero ∨ d = .lin ∨ d = .omega := by
  have a := demands_aux i (readPorts net) (Array.replicate net.wires.length .zero) .zero
    (by simp [lt])
  simp only [Array.getD_eq_getD_getElem?, demands, a, Option.getD_some, FIPGrade.add_zero_left]
  generalize (readPorts net).count i = k
  induction k with
  | zero => exact .inl rfl
  | succ k ih =>
    rw [readsGrade]
    rcases ih with h | h | h <;> rw [h] <;> decide

private theorem exportable_of_graded {net : HNet Sig} (graded : wfGraded (toHg net) = true)
    {tape : List Nat} (nd : tape.Nodup)
    (fwd : wfGraded (toHg {net with outputs := net.outputs ++ tape}) = true)
    (w : Nat) (hw : w ∈ tape) : exportable net w = true := by
  have mem : w ∈ net.outputs ++ tape := List.mem_append_right _ hw
  have defn := (wfGraded_ordered fwd).2.2 w mem
  have hv := (Bool.and_eq_true_iff.mp fwd).1
  simp only [hgValid, Bool.and_eq_true] at hv
  have lt : w < net.wires.length :=
    ffValid_iff.mp hv.1.1.1.1.1.1.1.1.2 w (by simpa only [toHg, List.mem_toArray] using mem)
  refine (exportable_iff net w).mpr ⟨defn, lt,
    shared_supply _ _ (wfGraded_supply graded w lt) ?_⟩
  have supplied := wfGraded_supply fwd w lt
  simpa only [Array.getD_eq_getD_getElem?, demand_append net tape nd lt, hw, ↓reduceIte,
    Option.getD_some] using supplied

private theorem graded_of_exportable {net : HNet Sig} (graded : wfGraded (toHg net) = true)
    {tape : List Nat} (nd : tape.Nodup) (all : ∀ w ∈ tape, exportable net w = true) :
    wfGraded (toHg {net with outputs := net.outputs ++ tape}) = true := by
  have each := fun w hw => (exportable_iff net w).mp (all w hw)
  simp only [wfGraded, ofHg_toHg, Bool.and_eq_true] at graded ⊢
  obtain ⟨csr,base⟩ := graded
  constructor
  · simp only [hgValid, Bool.and_eq_true] at csr ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨s,t⟩,a⟩,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h⟩ := csr
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨s,ffValid_iff.mpr ?_⟩,a⟩,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h⟩
    intro w hw
    simp only [toHg, List.mem_toArray, List.mem_append] at hw
    rcases hw with orig | added
    · exact ffValid_iff.mp t w (by simpa only [toHg, List.mem_toArray] using orig)
    · exact (each w added).2.choose
  · simp only [checkNet] at base ⊢
    split at base
    · next inputs pads used hi hp hu =>
      simp only [Bool.and_eq_true, List.all_eq_true, List.size_toArray] at base ⊢
      obtain ⟨⟨⟨scheduleOk,padsOk⟩,edgeOk⟩,supply⟩ := base
      refine ⟨⟨⟨?_,padsOk⟩,?_⟩,?_⟩
      · have ma := (markFresh_spec (marks_empty _) hi).2.2
        rw [List.append_nil] at ma
        apply schedule_append ma scheduleOk
        rw [mark_size hi, Array.size_replicate, List.size_toArray]
        exact fun w hw => ⟨(each w hw).1,(each w hw).2.choose⟩
      · intro e he
        have old := edgeOk e he
        unfold padOk at old ⊢
        split at old
        · split at old
          · next _ w _ =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at old ⊢
            have atW := old.1.2
            rw [List.getElem?_toArray] at atW
            obtain ⟨lt,decl⟩ := List.getElem?_eq_some_iff.mp atW
            have absent : w ∉ tape := by
              intro hw
              obtain ⟨_,shared⟩ := (each w hw).2
              rw [decl] at shared
              contradiction
            rw [demand_append net tape nd lt, ite_eq_right absent,
              Array.getD_eq_getD_getElem?, old.2]
            exact ⟨old.1,rfl⟩
          · contradiction
        · rfl
      · intro w hw
        have lt := List.mem_range.mp hw
        have old := supply w hw
        simp only [List.getElem?_toArray, List.getElem?_eq_getElem lt, decide_eq_true_eq] at old ⊢
        rw [Array.getD_eq_getD_getElem?, demand_append net tape nd lt, Option.getD_some]
        split
        · next cut => exact extra_supply _ _ old (each w cut).2.choose_spec (demand_cases net lt)
        · exact old
    · contradiction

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

@[expose] def choices (allowed : Array Bool) (w : Nat) : List Bool :=
  if allowed.getD w false then [false,true] else [false]

private theorem choice_iff (allowed : Array Bool) (w : Nat) (b : Bool) :
    b ∈ choices allowed w ↔ (b = true → allowed.getD w false = true) := by
  unfold choices
  cases b <;> cases allowed.getD w false <;> decide

@[expose] def expand (allowed : Array Bool) (slots : Array (List Nat)) (cap : Nat)
    (p : Scheduled Sig) (t : List Candidate) : List Candidate :=
  let bits := choices allowed p.1.1
  coalesce ((t.flatMap (fun c => bits.map (extend slots p c))).filter (fun e => e.1.peak ≤ cap))

@[expose] def fits (width : Nat) (c : Candidate) : Bool :=
  decide (c.1.live.foldl (fun n d => if d.isSome then n + 1 else n) 0 ≤ width)

/-- At most (cap+1)^width live degree tuples for each choice of
peak and the two bounded counts. The live domain depends only on
the schedule, never on the decisions. Overflow aborts the entire
search, so no wider competitor is silently discarded. -/
@[expose] def run (allowed : Array Bool) (slots : Array (List Nat)) (cap width : Nat) :
    List (Scheduled Sig) → List Candidate → Option (List Candidate)
  | [], t => some t
  | p :: ps, t =>
    let next := expand allowed slots cap p t
    if next.all (fits width) then run allowed slots cap width ps next else none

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
    let t ← run (permissions net) (markSlots must) cap width ps [(initial net, Array.replicate net.wires.length false)]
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

private theorem expand_rep (allowed : Array Bool) (slots : Array (List Nat)) (cap : Nat) (p : Scheduled Sig)
    (t : List Candidate) (c : Candidate) (hc : c ∈ t) (b : Bool)
    (permit : b = true → allowed.getD p.1.1 false = true)
    (h : (advance slots c.1 p b).peak ≤ cap) :
    ∃ d ∈ expand allowed slots cap p t, d.1 = advance slots c.1 p b := by
  unfold expand
  apply coalesce_rep
  refine ⟨extend slots p c b, List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨c, hc, ?_⟩, decide_eq_true h⟩, rfl⟩
  exact List.mem_map.mpr ⟨b,(choice_iff ..).mpr permit,rfl⟩

private theorem sweep_peak (slots : Array (List Nat)) (mask : CutMask) (s : State)
    (ps : List (Scheduled Sig)) : s.peak ≤ (sweep slots mask s ps).peak := by
  induction ps generalizing s with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    exact Nat.le_trans (Nat.le_max_left _ _)
      (ih (advance slots s p (mask.getD p.1.1 false)))

/-- Follow any legal mask, including arbitrarily padded or short masks.
Merging only identifies states whose continuation is identical. -/
theorem run_covers (allowed : Array Bool) (slots : Array (List Nat)) (cap width : Nat) (mask : CutMask)
    (ps : List (Scheduled Sig)) (t out : List Candidate) (c : Candidate) (hc : c ∈ t)
    (ok : (sweep slots mask c.1 ps).peak ≤ cap)
    (permit : ∀ w ∈ ps.map (fun p => p.1.1), mask.getD w false = true → allowed.getD w false = true)
    (done : run allowed slots cap width ps t = some out) :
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
    obtain ⟨d, hd, eq⟩ := expand_rep allowed slots cap p t c hc (mask.getD p.1.1 false)
      (permit _ List.mem_cons_self) le
    rw [run] at done
    dsimp only at done
    split at done
    · change ∃ e ∈ out, e.1 = sweep slots mask s ps
      change d.1 = s at eq
      rw [← eq] at ok ⊢
      exact ih _ d hd ok (fun w hw => permit w (List.mem_cons_of_mem _ hw)) done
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

/-! ## Reconstructing the surviving candidates -/

private theorem coalesce_mem {c : Candidate} {xs : List Candidate}
    (h : c ∈ coalesce xs) : c ∈ xs := by
  rw [coalesce, foldBuckets] at h
  suffices ∀ (ys : List Candidate) (t : Buckets),
      c ∈ (ys.foldl insertBucket t).toList.flatten → c ∈ ys ∨ c ∈ t.toList.flatten by
    rcases this xs _ h with hit | old
    · exact hit
    · obtain ⟨l,hl,hc⟩ := List.mem_flatten.mp old
      cases (Array.mem_replicate.mp (Array.mem_def.mpr hl)).2
      contradiction
  intro ys
  induction ys with
  | nil => exact fun _ hit => .inr hit
  | cons a ys ih =>
    intro t hit
    rcases ih (insertBucket t a) hit with seen | prior
    · exact .inl (List.mem_cons_of_mem _ seen)
    obtain ⟨l,hl,hc⟩ := List.mem_flatten.mp prior
    obtain ⟨i,hi⟩ := Array.mem_iff_getElem?.mp (Array.mem_def.mpr hl)
    rw [insertBucket, Array.getElem?_modify] at hi
    split at hi
    · obtain ⟨old,atI,eq⟩ := Option.map_eq_some_iff.mp hi
      subst l
      have mem : c ∈ a :: old := by
        unfold merge at hc
        split at hc
        · exact List.mem_cons_of_mem _ hc
        · exact hc
      rcases List.mem_cons.mp mem with rfl | tail
      · exact .inl List.mem_cons_self
      · exact .inr (List.mem_flatten.mpr
          ⟨old, Array.mem_def.mp (Array.mem_iff_getElem?.mpr ⟨i,atI⟩), tail⟩)
    · exact .inr (List.mem_flatten.mpr
        ⟨l, Array.mem_def.mp (Array.mem_iff_getElem?.mpr ⟨i,hi⟩), hc⟩)

private theorem cheapest_mem (cost : State → Nat) {t : List Candidate} {best : Candidate}
    (found : cheapest cost t = some best) : best ∈ t := by
  cases t with
  | nil => contradiction
  | cons c cs =>
    rw [← show cs.foldl (cheaper cost) c = best from Option.some.inj found]
    clear found
    induction cs generalizing c with
    | nil => exact List.mem_cons_self
    | cons a cs ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp (ih (cheaper cost c a)) with hit | old
      · rw [hit]
        unfold cheaper
        split
        · exact .head _
        · exact .tail _ (.head _)
      · exact .tail _ (.tail _ old)

/-- The schedule alone fixes the occupied slots. Only the values of those
slots vary with the cut decisions. -/
private theorem same_shape (slots : Array (List Nat)) (a b : CutMask) (s t : State)
    (eq : s.live.map Option.isSome = t.live.map Option.isSome) (ps : List (Scheduled Sig)) :
    (sweep slots a s ps).live.map Option.isSome =
      (sweep slots b t ps).live.map Option.isSome := by
  induction ps generalizing s t with
  | nil => exact eq
  | cons p ps ih =>
    simp only [sweep, List.foldl_cons]
    apply ih
    have prune (xs : List Nat) (live : Array (Option Nat)) :
        (xs.foldl (fun v i => v.setIfInBounds i none) live).map Option.isSome =
          xs.foldl (fun v i => v.setIfInBounds i false) (live.map Option.isSome) := by
      induction xs generalizing live with
      | nil => rfl
      | cons x xs ih => rw [List.foldl_cons, List.foldl_cons, ih, Array.map_setIfInBounds]; rfl
    simp only [advance, prune, Array.map_setIfInBounds, eq, Option.isSome_some]

/-- The live width of every schedule prefix with no cuts. The width test
does not quantify over a search result or a ranked candidate. -/
@[expose] def WidthBound (net : HNet Sig) (ps : List (Scheduled Sig)) (width : Nat) : Prop :=
  ∀ i : Fin (ps.length + 1),
    (sweep (markSlots (mandatory net)) #[] (initial net) (ps.take i.val)).live.foldl
      (fun n d => if d.isSome then n + 1 else n) 0 ≤ width

private def Origin (net : HNet Sig) (cap : Nat) (ps : List (Scheduled Sig)) (c : Candidate) : Prop :=
  c.2.size = net.wires.length ∧ c.1.peak ≤ cap ∧
  c.1 = sweep (markSlots (mandatory net)) c.2 (initial net) ps ∧
  ∀ i, c.2.getD i false = true → i ∈ ps.map (fun p => p.1.1) ∧ exportable net i = true

private theorem sweep_agree {a b : CutMask} (slots : Array (List Nat)) (s : State)
    (ps : List (Scheduled Sig))
    (same : ∀ w ∈ ps.map (fun p => p.1.1), a.getD w false = b.getD w false) :
    sweep slots a s ps = sweep slots b s ps := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    simp only [sweep, List.foldl_cons, same p.1.1 List.mem_cons_self]
    exact ih _ fun w hw => same w (List.mem_cons_of_mem _ hw)

private theorem origin_extend {net : HNet Sig} {cap : Nat} {l : List (Scheduled Sig)}
    {t : List Candidate} {p : Scheduled Sig} (ok : ∀ c ∈ t, Origin net cap l c)
    (fresh : p.1.1 ∉ l.map (fun q => q.1.1)) (lt : p.1.1 < net.wires.length)
    {d : Candidate}
    (hd : d ∈ expand (permissions net) (markSlots (mandatory net)) cap p t) :
    Origin net cap (l ++ [p]) d := by
  obtain ⟨hit,peak⟩ := List.mem_filter.mp (coalesce_mem hd)
  obtain ⟨c,hc,bit⟩ := List.mem_flatMap.mp hit
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp bit
  obtain ⟨size,_,exactState,selected⟩ := ok c hc
  have bound : p.1.1 < c.2.size := by rwa [size]
  let m := c.2.setIfInBounds p.1.1 b
  have atP : m.getD p.1.1 false = b := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_self_of_lt bound]; rfl
  have other (w : Nat) (ne : p.1.1 ≠ w) : m.getD w false = c.2.getD w false := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne ne,
      Array.getD_eq_getD_getElem?]
  refine ⟨Array.size_setIfInBounds.trans size, of_decide_eq_true peak, ?_, ?_⟩
  · let slots := markSlots (mandatory net)
    have prior := sweep_agree (a := m) (b := c.2) slots (initial net) l
      (fun w hw => other w (fun eq => fresh (eq ▸ hw)))
    change advance slots c.1 p b = sweep slots m (initial net) (l ++ [p])
    rw [sweep, List.foldl_append]
    change _ = advance slots (sweep slots m (initial net) l) p (m.getD p.1.1 false)
    rw [prior, atP, exactState]
  · intro w
    change m.getD w false = true → _
    rw [List.map_append, List.mem_append]
    by_cases eq : p.1.1 = w
    · subst w
      rw [atP]
      exact fun yes => ⟨.inr List.mem_cons_self,(choice_iff ..).mp hb yes⟩
    · rw [other w eq]
      exact fun yes => ⟨.inl (selected w yes).1, (selected w yes).2⟩

private theorem run_total {net : HNet Sig} {cap width : Nat} {ps : List (Scheduled Sig)}
    (nd : (ps.map (fun p => p.1.1)).Nodup)
    (valid : ∀ w ∈ ps.map (fun p => p.1.1), w < net.wires.length)
    (fitsAll : WidthBound net ps width)
    (l r : List (Scheduled Sig)) (part : ps = l ++ r) (t : List Candidate)
    (ok : ∀ c ∈ t, Origin net cap l c) :
    ∃ out, run (permissions net) (markSlots (mandatory net)) cap width r t = some out ∧
      ∀ c ∈ out, Origin net cap ps c := by
  induction r generalizing l t with
  | nil =>
    rw [List.append_nil] at part
    exact ⟨t,rfl,part.symm ▸ ok⟩
  | cons p r ih =>
    have split : ps = (l ++ [p]) ++ r := by rw [List.append_assoc]; exact part
    have mem : p.1.1 ∈ ps.map (fun p => p.1.1) := by
      rw [part,List.map_append]
      exact List.mem_append_right _ List.mem_cons_self
    have fresh : p.1.1 ∉ l.map (fun p => p.1.1) := by
      rw [part, List.map_append] at nd
      exact fun bad => (List.nodup_append.mp nd).2.2 _ bad _ List.mem_cons_self rfl
    let slots := markSlots (mandatory net)
    let next := expand (permissions net) slots cap p t
    have nextOk : ∀ d ∈ next, Origin net cap (l ++ [p]) d :=
      fun _ hd => origin_extend ok fresh (valid _ mem) hd
    have fitsNext : next.all (fits width) = true := by
      apply List.all_eq_true.mpr
      intro d hd
      apply decide_eq_true
      have eq := same_shape slots d.2 #[] (initial net) (initial net) rfl (l ++ [p])
      have counts := congrArg
        (fun flags : Array Bool => flags.foldl (fun n b => if b then n+1 else n) 0) eq
      simp only [Array.foldl_map] at counts
      rw [(nextOk d hd).2.2.1, counts]
      have bound := fitsAll ⟨(l ++ [p]).length, by
        rw [split, List.length_append (as := l ++ [p]) (bs := r)]
        exact Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩
      simpa only [split, List.take_left] using bound
    rw [run, ite_eq_left fitsNext]
    exact ih _ split next nextOk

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

private theorem tape_exportable {net : HNet Sig} {cap : Nat} {spec : ProofBackendSpec}
    {mask : CutMask} {price : Nat} (ok : checkOpticCutMask net cap spec mask = some price)
    (w : Nat) (hw : w ∈ mandatory net ++ selected net mask) : exportable net w = true :=
  exportable_of_graded (checkOpticCutMask_sound ok).1 (dedup_nd _)
    (checkOpticCutMask_forward_graded ok) w ((mem_dedup _ _).mpr hw)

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
      have permit (w) (hw : w ∈ ps.map (fun p => p.1.1)) (yes : other.getD w false = true) :
          (permissions net).getD w false = true := by
        exact tape_exportable ok w (List.mem_append_right _
          (selected_mem net other (of_decide_eq_true (List.all_eq_true.mp good.2 w hw)) yes))
      obtain ⟨c, hc, eq⟩ := run_covers (permissions net) (markSlots (mandatory net))
        cap width other ps [start] t start (.head _) bound permit terminal
      let cost := score spec net.edges.length (dedup (mandatory net)).length
      have low := cheapest_low cost t best opt c hc
      rw [eq] at low
      rw [paid]
      exact Nat.le_trans low (score_lower net spec other ps good.1
        (fun w hw => of_decide_eq_true (List.all_eq_true.mp good.2 w hw)))
    · contradiction
  · contradiction

namespace OpticCut

/-- The score lower bound is exact on masks reconstructed by the search.
All selected wires occur among the row targets. Every tape entry is either
a mandatory residual or a selected target outside that mandatory set. -/
private theorem score_exact (net : HNet Sig) (spec : ProofBackendSpec) (mask : CutMask)
    (ps : List (Scheduled Sig))
    (nd : (ps.map (fun p => p.1.1)).Nodup)
    (valid : ∀ w ∈ ps.map (fun p => p.1.1), w < net.wires.length)
    (only : ∀ i, mask.getD i false = true → i ∈ ps.map (fun p => p.1.1)) :
    let st := sweep (markSlots (mandatory net)) mask (initial net) ps
    backend spec net.edges.length st.peak (selected net mask).length +
        (toOptic mask net).residuals.length =
      score spec net.edges.length (dedup (mandatory net)).length st := by
  intro st
  refine Nat.le_antisymm ?_ (score_lower net spec mask ps nd valid)
  let ids := ps.map fun p => p.1.1
  let must := mandatory net
  let extra := ids.filter fun w => mask.getD w false && !hasSlot (markSlots must) w
  have cellsLe : (selected net mask).length ≤ (ids.filter fun w => mask.getD w false).length := by
    have uniq : (selected net mask).Nodup := List.nodup_range.sublist List.filter_sublist
    apply uniq.length_le_of_subset
    intro w hw
    have yes := ((selected_iff _ _ _).mp hw).2
    exact List.mem_filter.mpr ⟨only w yes,yes⟩
  have tapeLe : (toOptic mask net).residuals.length ≤ (dedup must).length + extra.length := by
    rw [← List.length_append]
    apply (dedup_nd _).length_le_of_subset
    intro w hw
    by_cases h : w ∈ must
    · exact List.mem_append_left _ ((mem_dedup _ _).mpr h)
    · have selectedW := (List.mem_append.mp ((mem_dedup _ _).mp hw)).resolve_left h
      have yes := ((selected_iff net mask w).mp selectedW).2
      refine List.mem_append_right _ (List.mem_filter.mpr ⟨only w yes,?_⟩)
      rw [yes, Bool.true_and, Bool.not_eq_true', Bool.eq_false_iff]
      exact fun hit => h ((hasSlot_markSlots _ _).mp hit)
  obtain ⟨cells,tape⟩ := sweep_counts (markSlots must) mask (initial net) ps
  simp only [initial, Nat.zero_add] at cells tape
  refine Nat.add_le_add ?_ (Nat.le_trans tapeLe
    (Nat.add_le_add_left (Nat.le_of_eq tape.symm) (dedup must).length))
  exact priceMetricsForBackend_mono_committed spec ⟨0, max 1 st.peak, 0, 0, 0⟩ net.edges.length
    (selected net mask).length st.cells (Nat.le_trans cellsLe (Nat.le_of_eq cells.symm))

/-- Replay of any terminal candidate, including the exact backend and tape
price. The witness supplies permission for the compulsory tape alone. -/
private theorem origin_checked {net : HNet Sig} {cap : Nat} {spec : ProofBackendSpec}
    {ps : List (Scheduled Sig)} (scheduled : schedule net = some ps)
    (nd : (ps.map (fun p => p.1.1)).Nodup)
    (valid : ∀ w ∈ ps.map (fun p => p.1.1), w < net.wires.length)
    (graded : wfGraded (toHg net) = true)
    (must : ∀ w ∈ mandatory net, exportable net w = true)
    {c : Candidate} (ok : Origin net cap ps c) :
    checkOpticCutMask net cap spec c.2 =
      some (score spec net.edges.length (dedup (mandatory net)).length c.1) := by
  have fwd : wfGraded (toHg {net with outputs := net.outputs ++ OSt.tape c.2 net}) = true := by
    apply graded_of_exportable graded (dedup_nd _)
    intro w hw
    rcases List.mem_append.mp ((mem_dedup _ _).mp hw) with compulsory | cut
    · exact must w compulsory
    · exact (ok.2.2.2 w ((selected_iff net c.2 w).mp cut).2).2
  simp only [checkOpticCutMask, graded, fwd, Bool.true_and, ↓reduceIte, scheduled,
    ← ok.2.2.1, ok.2.1]
  rw [ok.2.2.1]
  exact congrArg some (score_exact net spec c.2 ps nd valid (fun i hi => (ok.2.2.2 i hi).1))

end OpticCut

/-- Completeness from an arbitrary feasible mask. Distinct, in-bounds
scheduled targets permit reconstruction. Only the live domain of the
fixed schedule is bounded, independently of the competitor and winner. -/
theorem searchOpticCutMask_complete {net : HNet Sig} {cap width : Nat}
    {spec : ProofBackendSpec} {ps : List (Scheduled Sig)} {mask : CutMask} {price : Nat}
    (scheduled : schedule net = some ps)
    (nd : (ps.map (fun p => p.1.1)).Nodup)
    (valid : ∀ w ∈ ps.map (fun p => p.1.1), w < net.wires.length)
    (widthOk : WidthBound net ps width)
    (feasible : checkOpticCutMask net cap spec mask = some price) :
    ∃ winner cost, searchOpticCutMask net cap width spec = some winner ∧
      checkOpticCutMask net cap spec winner = some cost ∧ cost ≤ price := by
  obtain ⟨graded,qs,hq,bound,_⟩ := checkOpticCutMask_sound feasible
  cases scheduled.symm.trans hq
  let start : Candidate := (initial net, Array.replicate net.wires.length false)
  let slots := markSlots (mandatory net)
  have seed : Origin net cap [] start := by
    refine ⟨Array.size_replicate, Nat.le_trans (sweep_peak slots mask (initial net) ps) bound,
      rfl, ?_⟩
    intro i yes
    simp only [start, Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at yes
    split at yes <;> contradiction
  obtain ⟨t,terminal,origin⟩ := run_total nd valid widthOk [] ps rfl [start]
    (fun c hc => (List.mem_singleton.mp hc).symm ▸ seed)
  have permit (w) (hw : w ∈ ps.map (fun p => p.1.1)) (yes : mask.getD w false = true) :
      (permissions net).getD w false = true :=
    tape_exportable feasible w (List.mem_append_right _ (selected_mem net mask (valid w hw) yes))
  obtain ⟨c,hc,_⟩ := run_covers (permissions net) slots cap width mask ps [start] t start
    (.head _) bound permit terminal
  let cost := score spec net.edges.length (dedup (mandatory net)).length
  obtain ⟨best,chosen⟩ : ∃ best, cheapest cost t = some best := by
    cases t with
    | nil => contradiction
    | cons a as => exact ⟨_,rfl⟩
  have check : checkOpticCutMask net cap spec best.2 = some (cost best.1) :=
    origin_checked scheduled nd valid graded
      (fun w hw => tape_exportable feasible w (List.mem_append_left _ hw))
      (origin best (cheapest_mem cost chosen))
  have hit : searchOpticCutMask net cap width spec = some best.2 := by
    have all := List.all_eq_true.mpr (fun w hw => decide_eq_true (valid w hw))
    simp only [searchOpticCutMask, scheduled, Bind.bind, Option.bind, nd, all,
      and_self, ↓reduceIte, terminal, chosen, check, cost, start]
  obtain ⟨p,hp,optimal⟩ := searchOpticCutMask_optimal hit
  exact ⟨best.2,p,hit,hp,optimal _ _ feasible⟩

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

/-- These are all the premises of bounded completeness on two live
multiplications, where the empty mask would exceed the degree cap. -/
theorem optic_cubic_feasible :
    let net := cubic (Sig := stdAlgSig) .intRing
    ∃ ps, schedule net = some ps ∧ (ps.map (fun p => p.1.1)).Nodup ∧
      (∀ w ∈ ps.map (fun p => p.1.1), w < net.wires.length) ∧ WidthBound net ps 1 ∧
      checkOpticCutMask net 2 CutDp.defaultBinPcsSpec #[false,true,false] = some 40 := by
  refine ⟨[((1,[.bil .intRing 0 0]),[]), ((2,[.bil .intRing 1 0]),[2,1,0])],
    rfl, by decide, ?_, ?_, optic_cubic_required.2.2⟩
  · intro w hw
    change w ∈ [1,2] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> decide
  · unfold WidthBound
    decide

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

/-- The square on wire 1 is borrowed exactly once. Cutting there would
overdraw that linear supply. Its negation on wire 2 can be exported and
resets degree for both products, saving a cut over committing 3 and 4. -/
theorem optic_linear_target_skipped :
    let shared : WireDecl stdAlgSig := ⟨.alg .intRing,.omega,.pub⟩
    let linear : WireDecl stdAlgSig := ⟨.alg .intRing,.lin,.pub⟩
    let net : HNet stdAlgSig :=
      ⟨[shared,linear,shared,shared,shared,linear,linear],
       [⟨.mul .intRing,[0,0],[1]⟩, ⟨.neg .intRing,[1],[2]⟩,
        ⟨.neg .intRing,[2],[3]⟩, ⟨.neg .intRing,[2],[4]⟩,
        ⟨.mul .intRing,[3,0],[5]⟩, ⟨.mul .intRing,[4,0],[6]⟩], [0], [], [5,6]⟩
    checkOpticCutMask net 2 CutDp.defaultBinPcsSpec #[false,true] = none ∧
      checkOpticCutMask net 2 CutDp.defaultBinPcsSpec #[] = none ∧
      searchOpticCutMask net 2 2 CutDp.defaultBinPcsSpec =
        some #[false,false,true,false,false,false,false] := by
  simp only [checkOpticCutMask, searchOpticCutMask, wfGraded, ofHg_toHg]
  decide +kernel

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
