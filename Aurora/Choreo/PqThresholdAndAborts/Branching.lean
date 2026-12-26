module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Choreo.MechBranchingEpp

public section

namespace Aurora.Choreo

set_option autoImplicit false
set_option backward.match.sparseCases false

/-- The order of the distinct active seats also specifies the order of adjudication. -/
structure Quorum (t N : Nat) where
  seats : List (Fin N)
  nodup : seats.Nodup
  positive : 0 < t
  enough : t ≤ seats.length
  capacity : seats.length ≤ N

inductive ThresholdVerdict (N : Nat) where
  | signed
  | retry
  | fault (j : Fin N)
  deriving DecidableEq, Repr

variable {t N : Nat}

/-- Selections 0 and 1 carry the commitment and challenge. Selections 2 and 3
distinguish a share from a payload-free rejection. Final selections start at 4. -/
@[expose] def ThresholdVerdict.label : ThresholdVerdict N → Nat
  | .signed => 4
  | .retry => 5
  | .fault j => j.val + 6

theorem ThresholdVerdict.label_injective {a b : ThresholdVerdict N}
    (h : a.label = b.label) : a = b := by
  cases a <;> cases b <;> simp only [label] at h ⊢ <;>
    first | rfl | exact congrArg _ (Fin.ext (Nat.add_right_cancel h)) | omega

namespace Quorum

open BranchLocalProc

variable (Q : Quorum t N)

@[expose] def firstBad (bad : Fin N → Bool) : Option (Fin N) :=
  Q.seats.find? bad

theorem firstBad_some {bad : Fin N → Bool} {j : Fin N}
    (h : Q.firstBad bad = some j) : j ∈ Q.seats ∧ bad j = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

theorem firstBad_none_iff (bad : Fin N → Bool) :
    Q.firstBad bad = none ↔ ∀ j ∈ Q.seats, bad j = false := by
  simp only [firstBad, List.find?_eq_none, Bool.not_eq_true]

/-- A publicly checkable fault takes precedence over an unrelated request to retry. -/
@[expose] def verdict (bad : Fin N → Bool) (ready : Bool) : ThresholdVerdict N :=
  match Q.firstBad bad with
  | some j => .fault j
  | none => if ready then .signed else .retry

theorem verdict_fault_iff (bad : Fin N → Bool) (ready : Bool) (j : Fin N) :
    Q.verdict bad ready = .fault j ↔ bad j = true ∧
      ∃ pre post, Q.seats = pre ++ j :: post ∧ ∀ i ∈ pre, bad i = false := by
  have eq : Q.verdict bad ready = .fault j ↔ Q.firstBad bad = some j := by
    unfold verdict
    cases Q.firstBad bad <;> cases ready <;> simp
  rw [eq, firstBad, List.find?_eq_some_iff_append]
  simp only [Bool.not_eq_true']

/-! ### Two signing rounds and a common verdict

The aggregator occupies role 0. Seat j occupies role j+1. The choreography
depends on the quorum alone. Each response guard belongs to its signer.
After all responses, the aggregator tests each share in the agreed order.
Each verdict informs every signer, including those outside the active set. -/

@[expose] def responseLabel (responds : Bool) : Nat := if responds then 2 else 3

@[expose] def broadcast (label : Nat) : Nat → BranchChoreo
  | 0 => .act 0 label .done
  | n + 1 => .select 0 (n + 1) label (Nat.zero_ne_add_one n) (broadcast label n)

@[expose] def adjudicate : List (Fin N) → BranchChoreo
  | [] => .test 0 0 (broadcast (ThresholdVerdict.signed (N := N)).label N)
      (broadcast (ThresholdVerdict.retry (N := N)).label N)
  | j :: js => .test 0 (j.val + 1) (broadcast (ThresholdVerdict.fault j).label N)
      (adjudicate js)

@[expose] def replies (k : BranchChoreo) : List (Fin N) → BranchChoreo
  | [] => k
  | j :: js =>
    let tail := replies k js
    .test (j.val + 1) 0
      (.select (j.val + 1) 0 (responseLabel true) (Nat.succ_ne_zero _) tail)
      (.select (j.val + 1) 0 (responseLabel false) (Nat.succ_ne_zero _) tail)

@[expose] def challenges (k : BranchChoreo) : List (Fin N) → BranchChoreo
  | [] => k
  | j :: js => .select 0 (j.val + 1) 1 (Nat.zero_ne_add_one _) (challenges k js)

@[expose] def commitments (k : BranchChoreo) : List (Fin N) → BranchChoreo
  | [] => k
  | j :: js => .select (j.val + 1) 0 0 (Nat.succ_ne_zero _) (commitments k js)

@[expose] def choreo : BranchChoreo :=
  commitments (.act 0 0
    (challenges (replies (adjudicate Q.seats) Q.seats) Q.seats)) Q.seats

/-- The tape stops at the first fault. No later guard can change the outcome. -/
@[expose] def checkBits (bad : Fin N → Bool) (ready : Bool) : List (Fin N) → List Bool
  | [] => [ready]
  | j :: js => bad j :: (if bad j then [] else checkBits bad ready js)

@[expose] def guards (responds bad : Fin N → Bool) (ready : Bool) : List Bool :=
  Q.seats.map responds ++ checkBits bad ready Q.seats

/-! ### Exact synchronization trace -/

@[expose] def notices (label : Nat) : Nat → List BranchEvent
  | 0 => [.act 0 label]
  | n + 1 => .select 0 (n + 1) label :: notices label n

@[expose] def checks (bad : Fin N → Bool) (ready : Bool) : List (Fin N) → List BranchEvent
  | [] => [.test 0 0 ready]
  | j :: js => .test 0 (j.val + 1) (bad j) :: (if bad j then [] else checks bad ready js)

@[expose] def replyEvents (responds : Fin N → Bool) (j : Fin N) : List BranchEvent :=
  [.test (j.val + 1) 0 (responds j), .select (j.val + 1) 0 (responseLabel (responds j))]

private theorem broadcast_trace (l n : Nat) :
    (broadcast l n).trace [] = notices l n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [broadcast, BranchChoreo.trace, ih, notices]

private theorem adjudicate_trace (bad : Fin N → Bool) (ready : Bool) (js : List (Fin N)) :
    (adjudicate js).trace (checkBits bad ready js) = checks bad ready js ++
      notices (match js.find? bad with
        | some j => (ThresholdVerdict.fault j).label
        | none => if ready then 4 else 5) N := by
  induction js with
  | nil =>
    cases ready <;> simp [adjudicate, checkBits, BranchChoreo.trace, checks, broadcast_trace,
      ThresholdVerdict.label]
  | cons j js ih =>
    cases h : bad j <;>
      simp [adjudicate, checkBits, BranchChoreo.trace, checks, h, broadcast_trace, ih]

private theorem replies_trace (responds : Fin N → Bool) (k : BranchChoreo)
    (js : List (Fin N)) (bs : List Bool) :
    (replies k js).trace (js.map responds ++ bs) =
      js.flatMap (replyEvents responds) ++ k.trace bs := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    cases h : responds j <;> simp [replies, BranchChoreo.trace, h, ih, replyEvents]

private theorem challenges_trace (k : BranchChoreo) (js : List (Fin N)) (bs : List Bool) :
    (challenges k js).trace bs =
      js.map (fun j => BranchEvent.select 0 (j.val + 1) 1) ++ k.trace bs := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [challenges, BranchChoreo.trace, ih, List.map_cons, List.cons_append]

private theorem commitments_trace (k : BranchChoreo) (js : List (Fin N)) (bs : List Bool) :
    (commitments k js).trace bs =
      js.map (fun j => BranchEvent.select (j.val + 1) 0 0) ++ k.trace bs := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [commitments, BranchChoreo.trace, ih, List.map_cons, List.cons_append]

theorem trace_eq (responds bad : Fin N → Bool) (ready : Bool) :
    Q.choreo.trace (Q.guards responds bad ready) =
      Q.seats.map (fun j => BranchEvent.select (j.val + 1) 0 0) ++
      [.act 0 0] ++ Q.seats.map (fun j => BranchEvent.select 0 (j.val + 1) 1) ++
      Q.seats.flatMap (replyEvents responds) ++ checks bad ready Q.seats ++
      notices (Q.verdict bad ready).label N := by
  rw [choreo, guards, commitments_trace, BranchChoreo.trace, challenges_trace,
    replies_trace, adjudicate_trace, verdict, firstBad]
  cases Q.seats.find? bad <;> cases ready <;>
    simp only [List.append_assoc, List.cons_append, List.nil_append, ThresholdVerdict.label,
      ↓reduceIte, Bool.false_eq_true]

theorem responded (responds bad : Fin N → Bool) (ready : Bool) {j : Fin N} (hj : j ∈ Q.seats) :
    BranchEvent.select (j.val + 1) 0 (responseLabel (responds j)) ∈
      Q.choreo.trace (Q.guards responds bad ready) := by
  rw [trace_eq]
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨j, hj, .tail _ (.head _)⟩

private theorem notice_mem (l : Nat) (i : Fin N) :
    BranchEvent.select 0 (i.val + 1) l ∈ notices l N := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [notices]
    by_cases h : i.val = n
    · rw [h]
      exact .head _
    · exact .tail _ (ih ⟨i.val, by omega⟩)

theorem announced (responds bad : Fin N → Bool) (ready : Bool) (i : Fin N) :
    BranchEvent.select 0 (i.val + 1) (Q.verdict bad ready).label ∈
      Q.choreo.trace (Q.guards responds bad ready) := by
  rw [trace_eq]
  exact List.mem_append_right _ (notice_mem _ i)

/-! ### Projectability

All decisions have one owner. A signer receives its final selection from
that owner, so all leaves of the fault search have a common upper bound
in the branching order of Mech §5.1. -/

private theorem broadcast_owner (l n : Nat) : ∃ p, (broadcast l n).project 0 = some p := by
  induction n with
  | zero => exact ⟨_, rfl⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    rw [broadcast, BranchChoreo.project, ite_eq_left rfl, hp]
    exact ⟨_, rfl⟩

private theorem broadcast_signer (l n r : Nat) (hr : r ≠ 0) :
    (broadcast l n).project r =
      if r ≤ n then some (recvBranch 0 [(l, .endProc)] (by simp)) else some .endProc := by
  induction n with
  | zero =>
    rw [broadcast, BranchChoreo.project, ite_eq_right hr, ite_eq_right (by omega)]
    rfl
  | succ n ih =>
    rw [broadcast, BranchChoreo.project, ite_eq_right hr, ih]
    by_cases h : r = n + 1
    · rw [ite_eq_left h, ite_eq_right (show ¬r ≤ n by omega), ite_eq_left (by omega)]
      rfl
    · rw [ite_eq_right h]
      by_cases le : r ≤ n
      · rw [ite_eq_left le, ite_eq_left (by omega)]
      · rw [ite_eq_right le, ite_eq_right (by omega)]

private def receiver (n r : Nat) : BranchLocalProc :=
  if r ≤ n then .receive 0 ⟨List.range (n + 6), List.pairwise_lt_range⟩ (fun _ _ => .endProc)
  else .endProc

private theorem broadcast_fits (v : ThresholdVerdict N) (r : Nat) (hr : r ≠ 0) :
    Fits ((broadcast v.label N).project r) (receiver N r) := by
  rw [broadcast_signer _ _ _ hr, receiver]
  by_cases h : r ≤ N
  · rw [ite_eq_left h, ite_eq_left h]
    refine ⟨_, rfl, rfl, ?_⟩
    intro i hi
    have eq : i = v.label := List.mem_singleton.mp hi
    subst i
    refine ⟨List.mem_range.mpr ?_, ?_⟩
    · cases v <;> simp only [ThresholdVerdict.label] <;> omega
    · simpa only [branchAt, ↓reduceDIte] using included_refl .endProc
  · rw [ite_eq_right h, ite_eq_right h]
    exact ⟨_, rfl, included_refl _⟩

private theorem adjudicate_projects (js : List (Fin N)) (r : Nat) :
    ∃ p, (adjudicate js).project r = some p := by
  by_cases h : r = 0
  · subst r
    induction js with
    | nil =>
      obtain ⟨_, hy⟩ := broadcast_owner (ThresholdVerdict.signed (N := N)).label N
      obtain ⟨_, hn⟩ := broadcast_owner (ThresholdVerdict.retry (N := N)).label N
      rw [adjudicate, BranchChoreo.project, ite_eq_left rfl, hy, hn]
      exact ⟨_, rfl⟩
    | cons j js ih =>
      obtain ⟨_, hy⟩ := broadcast_owner (ThresholdVerdict.fault j).label N
      obtain ⟨_, hn⟩ := ih
      rw [adjudicate, BranchChoreo.project, ite_eq_left rfl, hy, hn]
      exact ⟨_, rfl⟩
  · have fit : Fits ((adjudicate js).project r) (receiver N r) := by
      induction js with
      | nil =>
        rw [adjudicate, BranchChoreo.project, ite_eq_right h, fits_mergeProcOpt]
        exact ⟨broadcast_fits .signed r h, broadcast_fits .retry r h⟩
      | cons j js ih =>
        rw [adjudicate, BranchChoreo.project, ite_eq_right h, fits_mergeProcOpt]
        exact ⟨broadcast_fits (.fault j) r h, ih⟩
    obtain ⟨p, hp, _⟩ := fit
    exact ⟨p, hp⟩

private theorem replies_project (k : BranchChoreo) (js : List (Fin N)) (r : Nat)
    (hk : ∃ p, k.project r = some p) : ∃ p, (replies k js).project r = some p := by
  induction js with
  | nil => exact hk
  | cons j js ih =>
    obtain ⟨p, hp⟩ := ih
    by_cases h : r = j.val + 1
    · simp only [replies, BranchChoreo.project, ite_eq_left h, hp]
      exact ⟨_, rfl⟩
    · by_cases z : r = 0
      · simp only [replies, BranchChoreo.project, ite_eq_right h, ite_eq_left z, hp,
          Option.map_some]
        exact merge_two_selections (j.val + 1) (responseLabel true) (responseLabel false)
          p p (by decide)
      · simp only [replies, BranchChoreo.project, ite_eq_right h, ite_eq_right z,
          mergeProcOpt_idem]
        exact ⟨p, hp⟩

private theorem select_projects (a b l : Nat) (ne : a ≠ b) (k : BranchChoreo) (r : Nat)
    (hk : ∃ p, k.project r = some p) :
    ∃ p, (BranchChoreo.select a b l ne k).project r = some p := by
  obtain ⟨p, hp⟩ := hk
  rw [BranchChoreo.project, hp]
  split
  · exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩

private theorem projects (r : Nat) : ∃ p, Q.choreo.project r = some p := by
  let tail := replies (adjudicate Q.seats) Q.seats
  have reply : ∃ p, tail.project r = some p :=
    replies_project _ _ _ (adjudicate_projects _ _)
  have challenge (js : List (Fin N)) : ∃ p, (challenges tail js).project r = some p := by
    induction js with
    | nil => exact reply
    | cons j js ih => exact select_projects _ _ _ _ _ _ ih
  let k := BranchChoreo.act 0 0 (challenges tail Q.seats)
  have commit (js : List (Fin N)) : ∃ p, (commitments k js).project r = some p := by
    induction js with
    | nil =>
      obtain ⟨p, hp⟩ := challenge Q.seats
      change ∃ p, (BranchChoreo.act 0 0 (challenges tail Q.seats)).project r = some p
      rw [BranchChoreo.project, hp]
      split <;> exact ⟨_, rfl⟩
    | cons j js ih => exact select_projects _ _ _ _ _ _ ih
  exact commit Q.seats

private theorem broadcast_roles (l n r : Nat) :
    r ∈ (broadcast l n).roles.keys ↔ r ≤ n := by
  induction n with
  | zero =>
    simp only [broadcast, BranchChoreo.roles, BranchKeys.union, BranchKeys.mem_mergeKeys,
      BranchKeys.singleton, List.mem_singleton, List.not_mem_nil, or_false]
    omega
  | succ n ih =>
    rw [broadcast, BranchChoreo.roles]
    simp only [BranchKeys.union, BranchKeys.mem_mergeKeys, BranchKeys.singleton,
      List.mem_singleton, ih]
    omega

private theorem adjudicate_roles (js : List (Fin N)) (r : Nat) :
    r ∈ (adjudicate js).roles.keys ↔ r ≤ N := by
  induction js with
  | nil =>
    rw [adjudicate, BranchChoreo.roles]
    simp only [BranchKeys.union, BranchKeys.mem_mergeKeys, BranchKeys.singleton,
      List.mem_singleton, broadcast_roles]
    omega
  | cons j js ih =>
    rw [adjudicate, BranchChoreo.roles]
    simp only [BranchKeys.union, BranchKeys.mem_mergeKeys, BranchKeys.singleton,
      List.mem_singleton, broadcast_roles, ih]
    omega

theorem roles (r : Nat) : r ∈ Q.choreo.roles.keys ↔ r ≤ N := by
  have reply (js : List (Fin N)) :
      r ∈ (replies (adjudicate Q.seats) js).roles.keys ↔ r ≤ N := by
    induction js with
    | nil => exact adjudicate_roles _ _
    | cons j js ih =>
      simp only [replies, BranchChoreo.roles, BranchKeys.union, BranchKeys.mem_mergeKeys,
        BranchKeys.singleton, List.mem_singleton, ih]
      omega
  let tail := replies (adjudicate Q.seats) Q.seats
  have challenge (js : List (Fin N)) :
      r ∈ (challenges tail js).roles.keys ↔ r ≤ N := by
    induction js with
    | nil => exact reply Q.seats
    | cons j js ih =>
      simp only [challenges, BranchChoreo.roles, BranchKeys.union, BranchKeys.mem_mergeKeys,
        BranchKeys.singleton, List.mem_singleton, ih]
      omega
  let k := BranchChoreo.act 0 0 (challenges tail Q.seats)
  have commit (js : List (Fin N)) : r ∈ (commitments k js).roles.keys ↔ r ≤ N := by
    induction js with
    | nil =>
      simp only [commitments, k, BranchChoreo.roles, BranchKeys.union, BranchKeys.mem_mergeKeys,
        BranchKeys.singleton, List.mem_singleton, challenge]
      omega
    | cons j js ih =>
      simp only [commitments, BranchChoreo.roles, BranchKeys.union, BranchKeys.mem_mergeKeys,
        BranchKeys.singleton, List.mem_singleton, ih]
      omega
  exact commit Q.seats

/-
The two response labels share the continuation for all the remaining seats.
Projecting both copies recursively would double the work at each seat.
Project the tail once. Only the aggregator merges its two disjoint labels.
-/
@[expose] def projectReplies (r : Nat) (k : Option BranchLocalProc) :
    List (Fin N) → Option BranchLocalProc
  | [] => k
  | j :: js =>
    let next := projectReplies r k js
    if r = j.val + 1 then
      next.map fun p => .ifProc 0 (.sendChoice 0 (responseLabel true) p)
        (.sendChoice 0 (responseLabel false) p)
    else if r = 0 then
      let receiveAt := fun b => next.map fun p =>
        recvBranch (j.val + 1) [(responseLabel b, p)] (by simp)
      mergeProcOpt (receiveAt true) (receiveAt false)
    else next

private theorem projectReplies_eq (r : Nat) (k : BranchChoreo) (js : List (Fin N)) :
    projectReplies r (k.project r) js = (replies k js).project r := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [projectReplies, replies, BranchChoreo.project, ih]
    by_cases h : r = j.val + 1
    · simp only [ite_eq_left h]
      cases (replies k js).project r <;> rfl
    · by_cases z : r = 0
      · simp only [ite_eq_right h, ite_eq_left z]
      · simp only [ite_eq_right h, ite_eq_right z, mergeProcOpt_idem]

@[expose] def projectSelection (r src dst label : Nat) (k : Option BranchLocalProc) :
    Option BranchLocalProc :=
  if r = src then k.map (.sendChoice dst label)
  else if r = dst then k.map fun p => recvBranch src [(label, p)] (by simp)
  else k

private theorem fold_challenges (r : Nat) (k : BranchChoreo) (js : List (Fin N)) :
    js.foldr (fun j => projectSelection r 0 (j.val + 1) 1) (k.project r) =
      (challenges k js).project r := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [List.foldr_cons, ih, challenges, BranchChoreo.project, projectSelection]

private theorem fold_commitments (r : Nat) (k : BranchChoreo) (js : List (Fin N)) :
    js.foldr (fun j => projectSelection r (j.val + 1) 0 0) (k.project r) =
      (commitments k js).project r := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [List.foldr_cons, ih, commitments, BranchChoreo.project, projectSelection]

@[expose] def processAt (r : Nat) : Option BranchLocalProc :=
  let suffix := projectReplies r ((adjudicate Q.seats).project r) Q.seats
  let rest := Q.seats.foldr (fun j => projectSelection r 0 (j.val + 1) 1) suffix
  Q.seats.foldr (fun j => projectSelection r (j.val + 1) 0 0)
    (if r = 0 then rest.map (.actProc 0) else rest)

theorem processAt_eq (r : Nat) : Q.processAt r = Q.choreo.project r := by
  simp only [processAt, projectReplies_eq, fold_challenges, choreo]
  rw [← fold_commitments, BranchChoreo.project]

@[expose] def network : Option (FinNet BranchLocalProc) :=
  tabulateNet ⟨List.range (N + 1), List.pairwise_lt_range⟩ Q.processAt

theorem network_eq : Q.network = eppBranching Q.choreo := by
  have support : (⟨List.range (N + 1), List.pairwise_lt_range⟩ : BranchKeys) =
      Q.choreo.roles := by
    apply BranchKeys.ext
    intro i
    exact List.mem_range.trans (Nat.lt_succ_iff.trans (Q.roles i).symm)
  rw [network, support, eppBranching, funext Q.processAt_eq]

/-- Projection succeeds before the masks are chosen. Every branch trace can be
replayed through the same network of N signers and one aggregator. -/
theorem epp : ∃ net, eppBranching Q.choreo = some net ∧
    (∀ i, i ∈ net.support.keys ↔ i ≤ N) ∧
    ∀ i, i ≤ N → ∀ bs, replayBranch i (Q.choreo.trace bs) (net.endpoint i) = true := by
  obtain ⟨net, proj⟩ := eppBranching_of_project Q.choreo Q.projects
  obtain ⟨support, complete⟩ := eppBranching_complete proj
  refine ⟨net, proj, ?_, ?_⟩
  · rw [support]
    exact Q.roles
  · intro i hi
    obtain ⟨p, hp, replay⟩ := complete i ((Q.roles i).mpr hi)
    rw [FinNet.endpoint, hp]
    exact replay

end Quorum

end Aurora.Choreo

end
