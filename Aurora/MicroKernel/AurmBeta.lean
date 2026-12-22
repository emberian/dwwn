module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades
public import Aurora.MicroKernel.AurmLower

/-!
# One β step on handles

The check compares the claimed result of a cut against its body with the
producer substituted, walking the shared node array instead of the terms it
denotes. Three devices keep the walk short. A node whose free variables all
lie below the current binder depth is its own image, so the comparison is
handle equality. A node compared successfully at a depth remembers the handle
of its image. Every call spends one unit of an allowance fixed before the
step starts.

Soundness does not depend on the tables being complete or on the arena being
free of duplicates: every recorded entry is an equation between the terms read
back at two handles, and an answer from a table is used only when the handles
agree.
-/

public section

set_option backward.match.sparseCases false

namespace Aurora.MicroKernel.AuroracMicro

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

/-! ## Tables computed once per arena -/

@[expose] def kidsBound (prior : Array Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (k, h) :: rest => max ((prior[h]?).getD 0 - k) (kidsBound prior rest)

/-- One more than the greatest free index below a node. Zero means closed. -/
@[expose] def nodeBound (prior : Array Nat) : AurmCamNode → Nat
  | .bvar v _ => v + 1
  | .opNode _ kids _ _ => kidsBound prior kids

@[expose] def boundNodes (nodes : Array AurmCamNode) : Array Nat :=
  nodes.foldl (fun bs nd => bs.push (nodeBound bs nd)) #[]

/-- A lower bound on the free variables that escape the children. A child whose
variables are all bound by its own binders contributes nothing. -/
@[expose] def kidsLeast (bound least : Array Nat) : List (Nat × Nat) → Nat
  | [] => 18446744073709551615
  | (s, h) :: rest =>
    if (bound[h]?).getD 0 ≤ s then kidsLeast bound least rest
    else min ((least[h]?).getD 0 - s) (kidsLeast bound least rest)

/-- At most every free variable below a node. The largest word for a closed one. -/
@[expose] def nodeLeast (bound least : Array Nat) : AurmCamNode → Nat
  | .bvar v _ => v
  | .opNode _ kids _ _ => kidsLeast bound least kids

@[expose] def leastNodes (nodes : Array AurmCamNode) (bound : Array Nat) : Array Nat :=
  nodes.foldl (fun ls nd => ls.push (nodeLeast bound ls nd)) #[]

/-- Mirror of `Judge.isCutValue` on a node whose children are already classified. -/
@[expose] def nodeIsValue (prior : Array Bool) (nd : AurmCamNode) : Bool :=
  match nd with
  | .bvar _ _ => true
  | .opNode _ kids _ _ =>
    match plainOp? nd with
    | some op =>
      match cutValueHead op with
      | some v => v
      | none => kids.all fun e => prior[e.2]? == some true
    | none => false

@[expose] def valueNodes (nodes : Array AurmCamNode) : Array Bool :=
  nodes.foldl (fun vs nd => vs.push (nodeIsValue vs nd)) #[]

theorem freeBoundKids_appendMarker (key : Nat) :
    {ks : List Nat} → (K : ScopedKids ks) → freeBoundKids (appendMarker key K) = freeBoundKids K
  | _, .nil => by simp [appendMarker, freeBoundKids, freeBound]
  | _, .cons k t K => by
    simp only [appendMarker, freeBoundKids, freeBoundKids_appendMarker key K]

theorem KidsAt.bound {ts : Array ABT} {prior : Array Nat} {ks : List Nat}
    {kids : List (Nat × Nat)} {K : ScopedKids ks} (h : KidsAt ts ks kids K)
    (hp : ∀ e ∈ kids, ∀ t, ts[e.2]? = some t → freeBound t ≤ (prior[e.2]?).getD 0) :
    freeBoundKids K ≤ kidsBound prior kids := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hk _ ih =>
    simp only [freeBoundKids, kidsBound]
    have h1 := hp _ List.mem_cons_self _ hk
    have h2 := ih (fun e he => hp e (List.mem_cons_of_mem _ he))
    exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.sub_le_sub_right h1 _) (Nat.le_max_left _ _),
      Nat.le_trans h2 (Nat.le_max_right _ _)⟩

theorem NodeAt.bound {ts : Array ABT} {prior : Array Nat} {nd : AurmCamNode} {t : ABT}
    (h : NodeAt ts nd t)
    (hp : ∀ e ∈ camKids nd, ∀ t, ts[e.2]? = some t → freeBound t ≤ (prior[e.2]?).getD 0) :
    freeBound t ≤ nodeBound prior nd := by
  cases h with
  | var i => exact Nat.le_refl _
  | hid i => simp [hiddenVar, freeBound, freeBoundKids, nodeBound]
  | plain op hk => exact hk.bound hp
  | ext op kids w hid _ hk =>
    exact Nat.le_trans (Nat.le_of_eq (freeBoundKids_appendMarker _ _)) (hk.bound hp)

/-- Every entry bounds the free variables of the term at its handle. -/
theorem boundNodes_spec {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts) :
    (boundNodes nodes).size = nodes.size ∧
    ∀ (i b : Nat), (boundNodes nodes)[i]? = some b → ∃ t, ts[i]? = some t ∧ freeBound t ≤ b := by
  unfold boundNodes
  refine Array.foldl_induction (as := nodes)
    (fun n (acc : Array Nat) => acc.size = n ∧
      ∀ (i b : Nat), acc[i]? = some b → ∃ t, ts[i]? = some t ∧ freeBound t ≤ b)
    ⟨rfl, by intro i b h; simp at h⟩ ?_
  intro i acc ⟨hsz, hacc⟩
  refine ⟨by rw [Array.size_push, hsz], ?_⟩
  intro j b hj
  rw [Array.getElem?_push] at hj
  split at hj
  · rename_i heq
    cases Option.some.inj hj
    obtain ⟨t, ht, hn, hl⟩ := rb.node i.val nodes[i] (Array.getElem?_eq_getElem i.isLt)
    refine ⟨t, by rw [heq, hsz]; exact ht, hn.bound ?_⟩
    intro e he t' ht'
    have lt : e.2 < acc.size := by rw [hsz]; exact hl e he
    obtain ⟨t'', ht'', hb⟩ := hacc e.2 acc[e.2] (Array.getElem?_eq_getElem lt)
    cases Option.some.inj (ht''.symm.trans ht')
    rw [Array.getElem?_eq_getElem lt]
    exact hb
  · exact hacc j b hj

theorem allFreeKids_appendMarker (p : Nat → Prop) (key : Nat) :
    {ks : List Nat} → (K : ScopedKids ks) → AllFreeKids p K → AllFreeKids p (appendMarker key K)
  | _, .nil, _ => ⟨trivial, trivial⟩
  | _, .cons k t K, h => ⟨h.1, allFreeKids_appendMarker p key K h.2⟩

theorem KidsAt.least {ts : Array ABT} {bound least : Array Nat} {ks : List Nat}
    {kids : List (Nat × Nat)} {K : ScopedKids ks} (h : KidsAt ts ks kids K)
    (hb : ∀ e ∈ kids, ∀ t, ts[e.2]? = some t → freeBound t ≤ (bound[e.2]?).getD 0)
    (hl : ∀ e ∈ kids, ∀ t, ts[e.2]? = some t → AllFree (fun v => (least[e.2]?).getD 0 ≤ v) t) :
    AllFreeKids (fun v => kidsLeast bound least kids ≤ v) K := by
  induction h with
  | nil => trivial
  | cons hk _ ih =>
    have h1 := hb _ List.mem_cons_self _ hk
    have h2 := hl _ List.mem_cons_self _ hk
    dsimp only at h1 h2
    have rest := ih (fun e he => hb e (List.mem_cons_of_mem _ he))
      (fun e he => hl e (List.mem_cons_of_mem _ he))
    simp only [kidsLeast]
    split
    · rename_i hc
      exact ⟨AllFree.mono _ (fun j hj hk' => by omega) (allFree_below _ _ (Nat.le_trans h1 hc)), rest⟩
    · exact ⟨AllFree.mono _ (fun j hj hk' => Nat.le_trans (Nat.min_le_left _ _) (by omega)) h2,
        AllFreeKids.mono _ (fun j hj => Nat.le_trans (Nat.min_le_right _ _) hj) rest⟩

theorem NodeAt.least {ts : Array ABT} {bound least : Array Nat} {nd : AurmCamNode} {t : ABT}
    (h : NodeAt ts nd t)
    (hb : ∀ e ∈ camKids nd, ∀ t, ts[e.2]? = some t → freeBound t ≤ (bound[e.2]?).getD 0)
    (hl : ∀ e ∈ camKids nd, ∀ t, ts[e.2]? = some t →
      AllFree (fun v => (least[e.2]?).getD 0 ≤ v) t) :
    AllFree (fun v => nodeLeast bound least nd ≤ v) t := by
  cases h with
  | var i => exact Nat.le_refl _
  | hid i => exact ⟨fun _ => Nat.le_refl _, trivial⟩
  | plain op hk => exact hk.least hb hl
  | ext op kids w hid _ hk => exact allFreeKids_appendMarker _ _ _ (hk.least hb hl)

/-- Every entry is at most every free variable of the term at its handle. -/
theorem leastNodes_spec {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts) :
    ∀ (i L : Nat), (leastNodes nodes (boundNodes nodes))[i]? = some L →
      ∃ t, ts[i]? = some t ∧ AllFree (fun v => L ≤ v) t := by
  have bnd := boundNodes_spec rb
  have key : (leastNodes nodes (boundNodes nodes)).size = nodes.size ∧
      ∀ (i L : Nat), (leastNodes nodes (boundNodes nodes))[i]? = some L →
        ∃ t, ts[i]? = some t ∧ AllFree (fun v => L ≤ v) t := by
    unfold leastNodes
    refine Array.foldl_induction (as := nodes)
      (fun n (acc : Array Nat) => acc.size = n ∧
        ∀ (i L : Nat), acc[i]? = some L → ∃ t, ts[i]? = some t ∧ AllFree (fun v => L ≤ v) t)
      ⟨rfl, by intro i b h; simp at h⟩ ?_
    intro i acc ⟨hsz, hacc⟩
    refine ⟨by rw [Array.size_push, hsz], ?_⟩
    intro j b hj
    rw [Array.getElem?_push] at hj
    split at hj
    · rename_i heq
      cases Option.some.inj hj
      obtain ⟨t, ht, hn, hl⟩ := rb.node i.val nodes[i] (Array.getElem?_eq_getElem i.isLt)
      refine ⟨t, by rw [heq, hsz]; exact ht, hn.least ?_ ?_⟩
      · intro e he t' ht'
        have lt : e.2 < (boundNodes nodes).size := by
          rw [bnd.1]; exact Nat.lt_trans (hl e he) i.isLt
        obtain ⟨t'', ht'', hb⟩ := bnd.2 e.2 _ (Array.getElem?_eq_getElem lt)
        cases Option.some.inj (ht''.symm.trans ht')
        rw [Array.getElem?_eq_getElem lt]
        exact hb
      · intro e he t' ht'
        have lt : e.2 < acc.size := by rw [hsz]; exact hl e he
        obtain ⟨t'', ht'', hb⟩ := hacc e.2 acc[e.2] (Array.getElem?_eq_getElem lt)
        cases Option.some.inj (ht''.symm.trans ht')
        rw [Array.getElem?_eq_getElem lt]
        exact hb
    · exact hacc j b hj
  exact key.2

private theorem some_beq_true (b : Bool) : (some b == some true) = b := by cases b <;> rfl

theorem KidsAt.values {ts : Array ABT} {prior : Array Bool} {ks : List Nat}
    {kids : List (Nat × Nat)} {K : ScopedKids ks} (h : KidsAt ts ks kids K)
    (hp : ∀ e ∈ kids, ∀ t, ts[e.2]? = some t → prior[e.2]? = some (isCutValue t)) :
    areCutValues K = kids.all fun e => prior[e.2]? == some true := by
  induction h with
  | nil => rfl
  | cons hk _ ih =>
    have h1 := hp _ List.mem_cons_self _ hk
    simp only [areCutValues, List.all_cons, h1, some_beq_true,
      ih (fun e he => hp e (List.mem_cons_of_mem _ he))]

theorem cutValueHead_cocase (l : List Nat) (h : l ≠ [0, 0, 1]) :
    cutValueHead (.Cocase l) = some false := by
  match l, h with
  | [], _ => rfl
  | [a], _ => rcases a with _ | a <;> rfl
  | [a, b], _ => rcases a with _ | a <;> rcases b with _ | b <;> rfl
  | [a, b, c], h =>
    rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | _ | c <;>
      first | rfl | exact (h rfl).elim
  | a :: b :: c :: _ :: _, _ =>
    rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | _ | c <;> rfl

theorem NodeAt.values {ts : Array ABT} {prior : Array Bool} {nd : AurmCamNode} {t : ABT}
    (h : NodeAt ts nd t)
    (hp : ∀ e ∈ camKids nd, ∀ t, ts[e.2]? = some t → prior[e.2]? = some (isCutValue t)) :
    isCutValue t = nodeIsValue prior nd := by
  cases h with
  | var i => rfl
  | hid i => rfl
  | plain op hk =>
    cases hc : cutValueHead op with
    | some v => simp [isCutValue, nodeIsValue, plainOp?, hc]
    | none => simp [isCutValue, nodeIsValue, plainOp?, hc, hk.values hp]
  | ext op kids w hid hpl hk =>
    rename_i ks K
    simp only [isCutValue, nodeIsValue, hpl]
    rw [cutValueHead_cocase]
    intro he
    have := congrArg List.getLast? he
    simp at this

/-- Every entry is the value test of the term at its handle. -/
theorem valueNodes_spec {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts) :
    (valueNodes nodes).size = nodes.size ∧
    ∀ (i : Nat) (v : Bool), (valueNodes nodes)[i]? = some v →
      ∃ t, ts[i]? = some t ∧ isCutValue t = v := by
  unfold valueNodes
  refine Array.foldl_induction (as := nodes)
    (fun n (acc : Array Bool) => acc.size = n ∧
      ∀ (i : Nat) (v : Bool), acc[i]? = some v → ∃ t, ts[i]? = some t ∧ isCutValue t = v)
    ⟨rfl, by intro i b h; simp at h⟩ ?_
  intro i acc ⟨hsz, hacc⟩
  refine ⟨by rw [Array.size_push, hsz], ?_⟩
  intro j b hj
  rw [Array.getElem?_push] at hj
  split at hj
  · rename_i heq
    cases Option.some.inj hj
    obtain ⟨t, ht, hn, hl⟩ := rb.node i.val nodes[i] (Array.getElem?_eq_getElem i.isLt)
    refine ⟨t, by rw [heq, hsz]; exact ht, hn.values ?_⟩
    intro e he t' ht'
    have lt : e.2 < acc.size := by rw [hsz]; exact hl e he
    obtain ⟨t'', ht'', hb⟩ := hacc e.2 acc[e.2] (Array.getElem?_eq_getElem lt)
    cases Option.some.inj (ht''.symm.trans ht')
    rw [Array.getElem?_eq_getElem lt, hb]
  · exact hacc j b hj

/-! ## The state of one step -/

@[expose] def setAt {α : Type} (xs : Array α) (i : Nat) (v : α) : Array α :=
  if h : i < xs.size then xs.set i v h else xs

theorem getElem?_setAt {α : Type} (xs : Array α) (i : Nat) (v : α) (j : Nat) (w : α)
    (h : (setAt xs i v)[j]? = some w) : (j = i ∧ w = v) ∨ xs[j]? = some w := by
  unfold setAt at h
  split at h
  · rename_i hi
    have hj : j < (xs.set i v hi).size := (Array.getElem?_eq_some_iff.mp h).choose
    have hj' : j < xs.size := by rwa [Array.size_set] at hj
    rw [Array.getElem?_eq_getElem hj] at h
    by_cases e : i = j
    · subst e
      rw [Array.getElem_set_self] at h
      exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    · rw [Array.getElem_set_ne hi hj' e] at h
      right
      rw [Array.getElem?_eq_getElem hj']
      exact h
  · exact .inr h

/-- `work` is what remains of the allowance and `calls` what has been spent.
Each node has one slot per traversal: the binder depth of the last completed
visit and, for the two comparisons, the handle of the image found and whether
every free variable of the node lay beyond that depth. -/
structure BetaMemo where
  work : Nat
  calls : Nat
  spent : Bool
  inst : Array (Option (Nat × Nat × Bool))
  shift : Array (Option (Nat × Nat × Nat × Bool))
  absent : Array (Option Nat)
  absentIn : Array (Option Nat)

@[expose] def BetaMemo.init (n work : Nat) : BetaMemo :=
  ⟨work, 0, false, .replicate n none, .replicate n none, .replicate n none, .replicate n none⟩

/-- The first action of every traversal call. -/
@[expose] def BetaMemo.pay (s : BetaMemo) : Bool × BetaMemo :=
  if s.work = 0 then (false, { s with spent := true })
  else (true, { s with work := s.work - 1, calls := s.calls + 1 })

@[expose] def BetaMemo.total (s : BetaMemo) : Nat := s.work + s.calls

theorem BetaMemo.pay_total (s : BetaMemo) : s.pay.2.total = s.total := by
  unfold BetaMemo.pay BetaMemo.total
  split
  · rfl
  · simp only
    omega

/-- Do all free variables of `src` lie beyond the depth? Lifting moves a
variable equal to the depth. Instantiation replaces it. -/
@[expose] def beyondAt (least : Array Nat) (shifting : Bool) (src depth : Nat) : Bool :=
  if shifting then decide (depth ≤ (least[src]?).getD 0) else decide (depth < (least[src]?).getD 0)

/-- A recorded image answers a visit at the same depth, and also a visit
beyond which all free variables lie when the recorded one was of that kind:
instantiation lowers them all and lifting raises them all, whatever the depth. -/
@[expose] def BetaMemo.image? (s : BetaMemo) (shifting beyond : Bool) (src depth lift : Nat) :
    Option Nat :=
  if shifting then
    match s.shift[src]? with
    | some (some (d, l, im, fl)) =>
      if (d = depth ∨ (beyond = true ∧ fl = true)) ∧ l = lift then some im else none
    | _ => none
  else
    match s.inst[src]? with
    | some (some (d, im, fl)) => if d = depth ∨ (beyond = true ∧ fl = true) then some im else none
    | _ => none

@[expose] def BetaMemo.record (s : BetaMemo) (shifting beyond : Bool) (src depth lift target : Nat) :
    BetaMemo :=
  if shifting then { s with shift := setAt s.shift src (some (depth, lift, target, beyond)) }
  else { s with inst := setAt s.inst src (some (depth, target, beyond)) }

theorem BetaMemo.record_total (s : BetaMemo) (shifting beyond : Bool)
    (src depth lift target : Nat) :
    (s.record shifting beyond src depth lift target).total = s.total := by
  unfold BetaMemo.record
  split <;> rfl

/-! ## The occurrence search -/

@[expose] def anyKid (f : Nat → Nat → BetaMemo → Bool × BetaMemo) :
    List (Nat × Nat) → BetaMemo → Bool × BetaMemo
  | [], s => (false, s)
  | (d, h) :: rest, s =>
    match f h d s with
    | (true, s) => (true, s)
    | (false, s) => anyKid f rest s

/-- An arithmetic node of unit weight that is not hidden. -/
@[expose] def isScalarNode (op : AuroraOp) (w : UInt64) (hid : Bool) : Bool :=
  match op with
  | .kernel (.Prim64 (.bin _)) => !hid && decide (w = 1)
  | _ => false

/-- Descend into one child unless its binder depth leaves the 64-bit range,
where no variable can match. -/
@[expose] def usesKid (search : Nat → Nat → Bool → BetaMemo → Bool × BetaMemo) (depth : Nat)
    (inside : Bool) (c d : Nat) (s : BetaMemo) : Bool × BetaMemo :=
  if depth + d < 18446744073709551616 then search c (depth + d) inside s else (false, s)

@[expose] def BetaMemo.markAbsent (s : BetaMemo) (inside : Bool) (h depth : Nat) : BetaMemo :=
  if inside then { s with absentIn := setAt s.absentIn h (some depth) }
  else { s with absent := setAt s.absent h (some depth) }

/-- Does the public variable bound at this depth occur below `h`? With `inside`
unset only occurrences under an arithmetic node count. A node whose free
variables all lie below the depth, or all above it, cannot contain it. A node
already searched at the same depth without success is not searched again. -/
@[expose] def usesBound (nodes : Array AurmCamNode) (bound least : Array Nat) :
    Nat → Nat → Nat → Bool → BetaMemo → Bool × BetaMemo
  | 0, _, _, _, s => (false, { s with spent := true })
  | fuel + 1, h, depth, inside, s =>
    match s.pay with
    | (false, s) => (false, s)
    | (true, s) =>
      if (bound[h]?).getD 0 ≤ depth ∨ depth < (least[h]?).getD 0 then (false, s) else
      match nodes[h]? with
      | none => (false, s)
      | some (.bvar v hid) => (!hid && inside && v == depth, s)
      | some (.opNode op kids w hid) =>
        if (if inside then s.absentIn else s.absent)[h]? == some (some depth) then (false, s) else
        match anyKid (usesKid (usesBound nodes bound least fuel) depth
            (inside || isScalarNode op w hid)) kids s with
        | (true, s) => (true, s)
        | (false, s) => (false, s.markAbsent inside h depth)

/-! ## The comparison -/

@[expose] def stepKids (f : Nat → Nat → Nat → BetaMemo → Bool × BetaMemo) :
    List (Nat × Nat) → List (Nat × Nat) → BetaMemo → Bool × BetaMemo
  | [], [], s => (true, s)
  | (_, x) :: ts, (d, y) :: ss, s =>
    match f x y d s with
    | (true, s) => stepKids f ts ss s
    | (false, s) => (false, s)
  | [], _ :: _, s => (false, s)
  | _ :: _, [], s => (false, s)

/-- Equal operator, weight, hidden flag and binder counts. Child handles may differ. -/
@[expose] def sameHead : AurmCamNode → AurmCamNode → Bool
  | .bvar i h, .bvar j g => i == j && h == g
  | .opNode o ks w h, .opNode o' ks' w' h' =>
    decide (o = o') && decide (w = w') && decide (h = h') &&
      decide (ks.map Prod.fst = ks'.map Prod.fst)
  | _, _ => false

/-- A variable of the source that the step moves but does not replace by the
producer, or the hidden occurrence of the bound variable itself. -/
@[expose] def varOk (nodes : Array AurmCamNode) (prod : Nat) (shifting : Bool) (v : Nat) (hid : Bool)
    (depth lift : Nat) : AurmCamNode → Bool
  | .bvar tv thid =>
    if !shifting && v == depth then
      hid && thid &&
        (match nodes[prod]? with
         | some (.bvar pv false) => decide (pv + depth < 18446744073709551616) && tv == pv + depth
         | _ => false)
    else decide (thid = hid) && decide (depth ≤ v) &&
      (if shifting then decide (v + lift < 18446744073709551616) && tv == v + lift
       else tv + 1 == v)
  | _ => false

/-- An answer that needs no traversal: the source cannot be affected, or it was
compared at this depth before. -/
@[expose] def quick (bound least : Array Nat) (s : BetaMemo) (shifting : Bool)
    (target src depth lift : Nat) : Option Bool :=
  if (bound[src]?).getD 0 ≤ depth || (shifting && lift == 0) then
    some (target == src && decide (src < bound.size))
  else (s.image? shifting (beyondAt least shifting src depth) src depth lift).map (· == target)

@[expose] def finish (r : Bool × BetaMemo) (shifting beyond : Bool) (src depth lift target : Nat) :
    Bool × BetaMemo :=
  match r with
  | (true, s) => (true, s.record shifting beyond src depth lift target)
  | (false, s) => (false, s)

/-- Is the term at `target` the term at `src` with variable `depth` replaced by
the producer (lifted over `depth` binders) and greater variables lowered? When
shifting: with every variable from `depth` on raised by `lift`. -/
@[expose] def substEq (nodes : Array AurmCamNode) (bound least : Array Nat) (prod : Nat) :
    Nat → Bool → Nat → Nat → Nat → Nat → BetaMemo → Bool × BetaMemo
  | 0, _, _, _, _, _, s => (false, s)
  | fuel + 1, shifting, target, src, depth, lift, s =>
    match s.pay with
    | (false, s) => (false, s)
    | (true, s) =>
      match quick bound least s shifting target src depth lift with
      | some ans => (ans, s)
      | none =>
        match nodes[src]? with
        | none => (false, s)
        | some ns =>
          match nodes[target]? with
          | none => (false, s)
          | some nt =>
            match ns with
            | .bvar v hid =>
              if !shifting && v == depth && !hid then
                finish (substEq nodes bound least prod fuel true target prod 0 depth s)
                  shifting (beyondAt least shifting src depth) src depth lift target
              else if varOk nodes prod shifting v hid depth lift nt then
                (true, s.record shifting (beyondAt least shifting src depth) src depth lift target)
              else (false, s)
            | .opNode _ _ _ _ =>
              if sameHead nt ns then
                finish (stepKids (fun x y d s =>
                    if depth + d < 18446744073709551616 then
                      substEq nodes bound least prod fuel shifting x y (depth + d) lift s
                    else (x == y && decide ((bound[y]?).getD (depth + d + 1) ≤ depth + d), s))
                  (camKids nt) (camKids ns) s)
                  shifting (beyondAt least shifting src depth) src depth lift target
              else (false, s)

/-! ## Soundness of the comparison -/

/-- The term at `target` is the image of the term at `src`. -/
@[expose] def Holds (ts : Array ABT) (P : ABT) (shifting : Bool) (src target depth lift : Nat) : Prop :=
  ∃ S T, ts[src]? = some S ∧ ts[target]? = some T ∧ T = subst (stepSubst shifting P depth lift) S

/-- Every recorded slot is a true equation between two terms of the arena, and
a slot flagged as lying beyond its node's free variables does. -/
structure MemoOk (ts : Array ABT) (P : ABT) (least : Array Nat) (s : BetaMemo) : Prop where
  inst : ∀ (src d im : Nat) (fl : Bool), s.inst[src]? = some (some (d, im, fl)) →
    Holds ts P false src im d 0 ∧ (fl = true → d < (least[src]?).getD 0)
  shift : ∀ (src d l im : Nat) (fl : Bool), s.shift[src]? = some (some (d, l, im, fl)) →
    Holds ts P true src im d l ∧ (fl = true → d ≤ (least[src]?).getD 0)

/-- Each table entry bounds the free variables of the term at its handle. -/
@[expose] def BoundOk (ts : Array ABT) (bound : Array Nat) : Prop :=
  ∀ (i b : Nat), bound[i]? = some b → ∃ t, ts[i]? = some t ∧ freeBound t ≤ b

/-- Each table entry is at most every free variable of the term at its handle. -/
@[expose] def LeastOk (ts : Array ABT) (least : Array Nat) : Prop :=
  ∀ (i L : Nat), least[i]? = some L → ∃ t, ts[i]? = some t ∧ AllFree (fun v => L ≤ v) t

private theorem replicate_none {α : Type} (n i : Nat) (x : α) :
    (Array.replicate n (none : Option α))[i]? ≠ some (some x) := by
  intro h
  obtain ⟨_, e⟩ := Array.getElem?_eq_some_iff.mp h
  simp at e

theorem MemoOk.init (ts : Array ABT) (P : ABT) (least : Array Nat) (n w : Nat) :
    MemoOk ts P least (.init n w) :=
  ⟨fun _ _ _ _ h => (replicate_none _ _ _ h).elim, fun _ _ _ _ _ h => (replicate_none _ _ _ h).elim⟩

theorem MemoOk.pay {ts : Array ABT} {P : ABT} {least : Array Nat} {s : BetaMemo}
    (h : MemoOk ts P least s) : MemoOk ts P least s.pay.2 := by
  unfold BetaMemo.pay
  split <;> exact ⟨h.inst, h.shift⟩

theorem MemoOk.record {ts : Array ABT} {P : ABT} {least : Array Nat} {s : BetaMemo}
    (h : MemoOk ts P least s) {shifting : Bool} {src depth lift target : Nat}
    (hh : Holds ts P shifting src target depth lift) :
    MemoOk ts P least
      (s.record shifting (beyondAt least shifting src depth) src depth lift target) := by
  unfold BetaMemo.record
  cases shifting
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, h.shift⟩
    intro j d im fl hj
    rcases getElem?_setAt _ _ _ _ _ hj with ⟨rfl, e⟩ | old
    · cases e
      exact ⟨hh, fun hb => by simpa [beyondAt] using hb⟩
    · exact h.inst j d im fl old
  · simp only [↓reduceIte]
    refine ⟨h.inst, ?_⟩
    intro j d l im fl hj
    rcases getElem?_setAt _ _ _ _ _ hj with ⟨rfl, e⟩ | old
    · cases e
      exact ⟨hh, fun hb => by simpa [beyondAt] using hb⟩
    · exact h.shift j d l im fl old

/-- Two depths beyond which all free variables of a term lie give the same image. -/
theorem holds_beyond {ts : Array ABT} {P : ABT} {least : Array Nat} (lo : LeastOk ts least)
    {shifting : Bool} {src im d depth lift : Nat} (hh : Holds ts P shifting src im d lift)
    (hd : if shifting then d ≤ (least[src]?).getD 0 else d < (least[src]?).getD 0)
    (hdepth : beyondAt least shifting src depth = true) :
    Holds ts P shifting src im depth lift := by
  obtain ⟨S, T, hS, hT, e⟩ := hh
  refine ⟨S, T, hS, hT, ?_⟩
  cases hl : least[src]? with
  | none =>
    cases shifting
    · simp [beyondAt, hl] at hdepth
    · have h1 : depth = 0 := by simpa [beyondAt, hl] using hdepth
      have h2 : d = 0 := by simpa [hl] using hd
      rw [e, h1, h2]
  | some L =>
    obtain ⟨S', hS', free⟩ := lo src L hl
    cases Option.some.inj (hS'.symm.trans hS)
    rw [e]
    cases shifting
    · have h1 : depth < L := by simpa [beyondAt, hl] using hdepth
      have h2 : d < L := by simpa [hl] using hd
      exact subst_agree S (p := fun v => L ≤ v) (by
        intro i hi
        rw [stepSubst_above P d lift i (by omega), stepSubst_above P depth lift i (by omega)]) free
    · have h1 : depth ≤ L := by simpa [beyondAt, hl] using hdepth
      have h2 : d ≤ L := by simpa [hl] using hd
      exact subst_agree S (p := fun v => L ≤ v) (by
        intro i hi
        rw [stepSubst_raise P d lift i (by omega), stepSubst_raise P depth lift i (by omega)]) free

theorem MemoOk.image {ts : Array ABT} {P : ABT} {least : Array Nat} {s : BetaMemo}
    (h : MemoOk ts P least s) (lo : LeastOk ts least) {shifting : Bool} {src depth lift im : Nat}
    (hi : s.image? shifting (beyondAt least shifting src depth) src depth lift = some im) :
    Holds ts P shifting src im depth lift := by
  unfold BetaMemo.image? at hi
  cases shifting
  · simp only [Bool.false_eq_true, ↓reduceIte] at hi
    split at hi
    · rename_i d im' fl heq
      split at hi
      · rename_i hd
        cases hi
        obtain ⟨hh, hfl⟩ := h.inst _ _ _ _ heq
        rcases hd with rfl | ⟨hb, rfl⟩
        · exact hh
        · exact holds_beyond lo (lift := lift) hh (by simpa using hfl rfl) hb
      · cases hi
    · cases hi
  · simp only [↓reduceIte] at hi
    split at hi
    · rename_i d l im' fl heq
      split at hi
      · rename_i hd
        cases hi
        obtain ⟨hd, rfl⟩ := hd
        obtain ⟨hh, hfl⟩ := h.shift _ _ _ _ _ heq
        rcases hd with rfl | ⟨hb, rfl⟩
        · exact hh
        · exact holds_beyond lo hh (by simpa using hfl rfl) hb
      · cases hi
    · cases hi

theorem quick_sound {ts : Array ABT} {bound least : Array Nat} {P : ABT} (bnd : BoundOk ts bound)
    (lo : LeastOk ts least) {s : BetaMemo} (inv : MemoOk ts P least s) {shifting : Bool}
    {target src depth lift : Nat}
    (h : quick bound least s shifting target src depth lift = some true) :
    Holds ts P shifting src target depth lift := by
  unfold quick at h
  split at h
  · rename_i hp
    have h' := Option.some.inj h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
    obtain ⟨rfl, lt⟩ := h'
    obtain ⟨S, hS, hb⟩ := bnd target bound[target] (Array.getElem?_eq_getElem lt)
    refine ⟨S, S, hS, hS, ?_⟩
    rcases Bool.or_eq_true_iff.mp hp with a | b
    · rw [Array.getElem?_eq_getElem lt] at a
      have a' : bound[target] ≤ depth := by simpa using a
      exact (subst_fixes S depth _ (stepSubst_below shifting P depth lift) (Nat.le_trans hb a')).symm
    · have b' : shifting = true ∧ lift = 0 := by simpa using b
      obtain ⟨rfl, rfl⟩ := b'
      exact (subst_fixes S (freeBound S) _ (fun i _ => stepSubst_shift_zero P depth i)
        (Nat.le_refl _)).symm
  · cases hi : s.image? shifting (beyondAt least shifting src depth) src depth lift with
    | none => rw [hi] at h; cases h
    | some im =>
      rw [hi] at h
      have e : im = target := by simpa using h
      subst e
      exact inv.image lo hi

theorem far_sound {ts : Array ABT} {bound : Array Nat} {P : ABT} (bnd : BoundOk ts bound)
    {shifting : Bool} {x y depth lift : Nat}
    (h : (x == y && decide ((bound[y]?).getD (depth + 1) ≤ depth)) = true) :
    Holds ts P shifting y x depth lift := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨rfl, hb⟩ := h
  cases hy : bound[x]? with
  | none =>
    rw [hy] at hb
    exact absurd (show depth + 1 ≤ depth from hb) (by omega)
  | some b =>
    rw [hy] at hb
    obtain ⟨S, hS, hf⟩ := bnd x b hy
    exact ⟨S, S, hS, hS,
      (subst_fixes S depth _ (stepSubst_below shifting P depth lift) (Nat.le_trans hf hb)).symm⟩

/-- A variable node denotes a variable, wrapped when hidden. -/
@[expose] def varTerm (hid : Bool) (i : Nat) : ABT := if hid then hiddenVar i else .bvar i

theorem NodeAt.var_eq {ts : Array ABT} {v : Nat} {hid : Bool} {t : ABT}
    (h : NodeAt ts (.bvar v hid) t) : t = varTerm hid v := by
  cases h <;> rfl

theorem liftSubst_zero (σ : Nat → ABT) : liftSubst 0 σ = σ := by
  funext i
  unfold liftSubst
  simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
  exact rename_id (σ i)

theorem subst_varTerm {σ : Nat → ABT} {i j : Nat} (hid : Bool) (h : σ i = .bvar j) :
    subst σ (varTerm hid i) = varTerm hid j := by
  cases hid
  · simpa [varTerm, subst] using h
  · simp only [varTerm, ↓reduceIte, hiddenVar, subst, substKids, liftSubst_zero, h]

theorem varOk_sound {nodes : Array AurmCamNode} {ts : Array ABT} {prod : Nat} {P : ABT}
    (rb : Readback nodes ts) (hP : ts[prod]? = some P)
    {shifting : Bool} {src target v : Nat} {hid : Bool} {depth lift : Nat} {nt : AurmCamNode}
    (hs : nodes[src]? = some (.bvar v hid)) (ht : nodes[target]? = some nt)
    (ok : varOk nodes prod shifting v hid depth lift nt = true) :
    Holds ts P shifting src target depth lift := by
  obtain ⟨S, hS, nS, _⟩ := rb.node src _ hs
  obtain ⟨T, hT, nT, _⟩ := rb.node target _ ht
  cases nt with
  | opNode => simp [varOk] at ok
  | bvar tv thid =>
    have eS := nS.var_eq
    have eT := nT.var_eq
    subst eS eT
    refine ⟨_, _, hS, hT, ?_⟩
    unfold varOk at ok
    split at ok
    · rename_i hc
      have hc' : shifting = false ∧ v = depth := by simpa using hc
      obtain ⟨rfl, rfl⟩ := hc'
      simp only [Bool.and_eq_true] at ok
      obtain ⟨⟨rfl, rfl⟩, h3⟩ := ok
      split at h3
      · rename_i pv hp
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h3
        obtain ⟨_, rfl⟩ := h3
        obtain ⟨P', hP', nP, _⟩ := rb.node prod _ hp
        cases Option.some.inj (hP'.symm.trans hP)
        have eP := nP.var_eq
        subst eP
        refine (subst_varTerm true ?_).symm
        show stepSubst false (varTerm false pv) v 0 v = _
        rw [stepSubst_at]
        simp only [varTerm, Bool.false_eq_true, ↓reduceIte, subst]
        exact stepSubst_raise _ 0 v pv (Nat.zero_le _)
      · cases h3
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨rfl, hle⟩, h3⟩ := ok
      cases shifting
      · have hne : v ≠ depth := by simpa using hc
        have e : tv + 1 = v := by simpa using h3
        subst e
        refine (subst_varTerm _ ?_).symm
        rw [stepSubst_above P depth lift (tv + 1) (by omega)]
        rfl
      · have h3' : v + lift < 18446744073709551616 ∧ tv = v + lift := by simpa using h3
        obtain ⟨_, rfl⟩ := h3'
        exact (subst_varTerm _ (stepSubst_raise P depth lift v hle)).symm

theorem lift_sound {nodes : Array AurmCamNode} {ts : Array ABT} {prod : Nat} {P : ABT}
    (rb : Readback nodes ts) (hP : ts[prod]? = some P) {src target depth lift : Nat}
    (hs : nodes[src]? = some (.bvar depth false)) (hh : Holds ts P true prod target 0 depth) :
    Holds ts P false src target depth lift := by
  obtain ⟨S, hS, nS, _⟩ := rb.node src _ hs
  obtain ⟨P', T, hP', hT, e⟩ := hh
  cases Option.some.inj (hP'.symm.trans hP)
  cases nS
  refine ⟨_, T, hS, hT, ?_⟩
  show T = stepSubst false P depth 0 depth
  rw [stepSubst_at]
  exact e

/-- Children related pairwise: target handle, source handle, source binder count. -/
inductive KidsRel (R : Nat → Nat → Nat → Prop) : List (Nat × Nat) → List (Nat × Nat) → Prop where
  | nil : KidsRel R [] []
  | cons {kt x d y : Nat} {ts ss : List (Nat × Nat)} :
      R x y d → KidsRel R ts ss → KidsRel R ((kt, x) :: ts) ((d, y) :: ss)

theorem KidsAt.substImage {ts : Array ABT} {σ : Nat → ABT} {τ : Nat → Nat → ABT}
    (hτ : ∀ d, liftSubst d σ = τ d) {ks : List Nat} {kS : List (Nat × Nat)} {KS : ScopedKids ks}
    (hS : KidsAt ts ks kS KS) :
    ∀ (kT : List (Nat × Nat)) (KT : ScopedKids ks), KidsAt ts ks kT KT →
      KidsRel (fun x y d => ∃ S T, ts[y]? = some S ∧ ts[x]? = some T ∧ T = subst (τ d) S) kT kS →
      KT = substKids σ KS := by
  induction hS with
  | nil =>
    intro kT KT hT _
    cases hT
    rfl
  | cons hk _ ih =>
    intro kT KT hT hf
    cases hT with
    | cons hk' hT' =>
      cases hf with
      | cons hd tl =>
        obtain ⟨S, T, h1, h2, e⟩ := hd
        cases Option.some.inj (h1.symm.trans hk)
        cases Option.some.inj (h2.symm.trans hk')
        simp only [substKids, hτ, ← e, ← ih _ _ hT' tl]

theorem substKids_appendMarker (σ : Nat → ABT) (key : Nat) :
    {ks : List Nat} → (K : ScopedKids ks) →
      substKids σ (appendMarker key K) = appendMarker key (substKids σ K)
  | _, .nil => by simp [appendMarker, substKids, subst]
  | _, .cons k t K => by
    simp only [appendMarker, substKids, substKids_appendMarker σ key K]

theorem node_sound {nodes : Array AurmCamNode} {ts : Array ABT} {P : ABT} (rb : Readback nodes ts)
    {shifting : Bool} {src target depth lift : Nat}
    {o : AuroraOp} {ks : List (Nat × Nat)} {w : UInt64} {h : Bool} {nt : AurmCamNode}
    (hs : nodes[src]? = some (.opNode o ks w h)) (ht : nodes[target]? = some nt)
    (hh : sameHead nt (.opNode o ks w h) = true)
    (hk : KidsRel (fun x y d => Holds ts P shifting y x (depth + d) lift) (camKids nt) ks) :
    Holds ts P shifting src target depth lift := by
  obtain ⟨S, hS, nS, _⟩ := rb.node src _ hs
  obtain ⟨T, hT, nT, _⟩ := rb.node target _ ht
  refine ⟨S, T, hS, hT, ?_⟩
  cases nt with
  | bvar => simp [sameHead] at hh
  | opNode o' ks' w' h' =>
    simp only [sameHead, Bool.and_eq_true, decide_eq_true_eq] at hh
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hsc⟩ := hh
    have hτ : ∀ d, liftSubst d (stepSubst shifting P depth lift) =
        stepSubst shifting P (depth + d) lift := fun d => liftSubst_stepSubst d shifting P depth lift
    simp only [camKids] at hk
    cases nS with
    | plain op hkS =>
      cases nT with
      | plain _ hkT => exact congrArg (ABT.node op) (hkS.substImage hτ _ _ hkT hk)
      | ext _ _ _ _ hp _ => simp [plainOp?] at hp
    | ext _ _ _ _ hpS hkS =>
      cases nT with
      | plain op hkT => simp [plainOp?] at hpS
      | ext _ _ _ _ hpT hkT =>
        have e := hkT.scopes.symm.trans (hsc.trans hkS.scopes)
        subst e
        have e2 := hkS.substImage hτ _ _ hkT hk
        subst e2
        exact congrArg (ABT.node (.Cocase _)) (substKids_appendMarker _ _ _).symm

theorem stepKids_inv {Inv : BetaMemo → Prop} {R : Nat → Nat → Nat → Prop}
    {f : Nat → Nat → Nat → BetaMemo → Bool × BetaMemo}
    (hf : ∀ x y d s s', Inv s → f x y d s = (true, s') → Inv s' ∧ R x y d) :
    ∀ (kT kS : List (Nat × Nat)) (s s' : BetaMemo), Inv s → stepKids f kT kS s = (true, s') →
      Inv s' ∧ KidsRel R kT kS
  | [], [], s, s', inv, h => by
    simp only [stepKids] at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj h
    exact ⟨inv, .nil⟩
  | (kt, x) :: ts, (d, y) :: ss, s, s', inv, h => by
    simp only [stepKids] at h
    cases hr : f x y d s with
    | mk ok s1 =>
      rw [hr] at h
      cases ok with
      | false => cases h
      | true =>
        simp only at h
        obtain ⟨inv1, r⟩ := hf x y d s s1 inv hr
        obtain ⟨inv2, rest⟩ := stepKids_inv hf ts ss s1 s' inv1 h
        exact ⟨inv2, .cons r rest⟩
  | [], _ :: _, s, s', _, h => by simp [stepKids] at h
  | _ :: _, [], s, s', _, h => by simp [stepKids] at h

theorem finish_true {r : Bool × BetaMemo} {shifting beyond : Bool} {src depth lift target : Nat}
    {s' : BetaMemo} (h : finish r shifting beyond src depth lift target = (true, s')) :
    ∃ s2, r = (true, s2) ∧ s' = s2.record shifting beyond src depth lift target := by
  obtain ⟨ok, s2⟩ := r
  cases ok
  · simp [finish] at h
  · simp only [finish] at h
    exact ⟨s2, rfl, (Prod.mk.inj h).2.symm⟩

/-- A successful comparison establishes the equation it was asked about and
keeps every recorded slot true. -/
theorem substEq_sound {nodes : Array AurmCamNode} {ts : Array ABT} {bound least : Array Nat}
    {prod : Nat} {P : ABT} (rb : Readback nodes ts) (bnd : BoundOk ts bound)
    (lo : LeastOk ts least) (hP : ts[prod]? = some P) :
    ∀ (fuel : Nat) (shifting : Bool) (target src depth lift : Nat) (s s' : BetaMemo),
      MemoOk ts P least s →
      substEq nodes bound least prod fuel shifting target src depth lift s = (true, s') →
      MemoOk ts P least s' ∧ Holds ts P shifting src target depth lift := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ s s' _ h
    simp [substEq] at h
  | succ fuel ih =>
    intro shifting target src depth lift s s' inv h
    simp only [substEq] at h
    have inv1 : MemoOk ts P least s.pay.2 := inv.pay
    revert h inv1
    cases s.pay with
    | mk okp s1 =>
      cases okp with
      | false => intro h; cases h
      | true =>
        intro h inv1
        simp only at h
        cases hq : quick bound least s1 shifting target src depth lift with
        | some ans =>
          rw [hq] at h
          simp only at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact ⟨inv1, quick_sound bnd lo inv1 hq⟩
        | none =>
          rw [hq] at h
          simp only at h
          cases hs : nodes[src]? with
          | none => rw [hs] at h; cases h
          | some ns =>
            rw [hs] at h
            simp only at h
            cases ht : nodes[target]? with
            | none => rw [ht] at h; cases h
            | some nt =>
              rw [ht] at h
              simp only at h
              cases ns with
              | bvar v hid =>
                simp only at h
                split at h
                · rename_i hc
                  have hc' : (shifting = false ∧ v = depth) ∧ hid = false := by simpa using hc
                  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc'
                  obtain ⟨s2, hr, rfl⟩ := finish_true h
                  obtain ⟨inv2, hh⟩ := ih true target prod 0 v s1 s2 inv1 hr
                  have := lift_sound (lift := lift) rb hP hs hh
                  exact ⟨inv2.record this, this⟩
                · split at h
                  · rename_i hv
                    obtain ⟨_, rfl⟩ := Prod.mk.inj h
                    have := varOk_sound rb hP hs ht hv
                    exact ⟨inv1.record this, this⟩
                  · cases h
              | opNode o ks w hd =>
                simp only at h
                split at h
                · rename_i hsame
                  obtain ⟨s2, hr, rfl⟩ := finish_true h
                  have hf : ∀ x y d sa sb, MemoOk ts P least sa →
                      (if depth + d < 18446744073709551616 then
                        substEq nodes bound least prod fuel shifting x y (depth + d) lift sa
                      else (x == y && decide ((bound[y]?).getD (depth + d + 1) ≤ depth + d), sa)) =
                        (true, sb) →
                      MemoOk ts P least sb ∧ Holds ts P shifting y x (depth + d) lift := by
                    intro x y d sa sb inva hfa
                    split at hfa
                    · exact ih shifting x y (depth + d) lift sa sb inva hfa
                    · obtain ⟨hres, rfl⟩ := Prod.mk.inj hfa
                      exact ⟨inva, far_sound bnd hres⟩
                  obtain ⟨inv2, rel⟩ := stepKids_inv hf _ _ _ _ inv1 hr
                  have := node_sound rb hs ht hsame rel
                  exact ⟨inv2.record this, this⟩
                · cases h

/-! ## Work accounting

`total` is the allowance a step started with: what remains plus what was paid.
No traversal changes it, whatever its verdict. -/

/-- The occurrence search leaves the allowance total and both image tables alone. -/
@[expose] def Keeps (s s' : BetaMemo) : Prop :=
  s'.total = s.total ∧ s'.inst = s.inst ∧ s'.shift = s.shift

theorem Keeps.refl (s : BetaMemo) : Keeps s s := ⟨rfl, rfl, rfl⟩

theorem Keeps.trans {a b c : BetaMemo} (h1 : Keeps a b) (h2 : Keeps b c) : Keeps a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem BetaMemo.pay_keeps (s : BetaMemo) : Keeps s s.pay.2 := by
  refine ⟨s.pay_total, ?_, ?_⟩ <;> (unfold BetaMemo.pay; split <;> rfl)

theorem BetaMemo.markAbsent_keeps (s : BetaMemo) (inside : Bool) (h depth : Nat) :
    Keeps s (s.markAbsent inside h depth) := by
  unfold BetaMemo.markAbsent
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem anyKid_keeps {f : Nat → Nat → BetaMemo → Bool × BetaMemo}
    (hf : ∀ c d s, Keeps s (f c d s).2) :
    ∀ (kids : List (Nat × Nat)) (s : BetaMemo), Keeps s (anyKid f kids s).2
  | [], s => Keeps.refl s
  | (d, h) :: rest, s => by
    simp only [anyKid]
    have h1 := hf h d s
    revert h1
    cases f h d s with
    | mk ok s1 =>
      intro h1
      cases ok with
      | true => exact h1
      | false => exact h1.trans (anyKid_keeps hf rest s1)

theorem usesBound_keeps (nodes : Array AurmCamNode) (bound least : Array Nat) :
    ∀ (fuel h depth : Nat) (inside : Bool) (s : BetaMemo),
      Keeps s (usesBound nodes bound least fuel h depth inside s).2 := by
  intro fuel
  induction fuel with
  | zero => intro h depth inside s; exact ⟨rfl, rfl, rfl⟩
  | succ fuel ih =>
    intro h depth inside s
    simp only [usesBound]
    have hp := s.pay_keeps
    revert hp
    cases s.pay with
    | mk ok s1 =>
      intro hp
      cases ok with
      | false => exact hp
      | true =>
        have hp : Keeps s s1 := hp
        simp only
        by_cases hb : (bound[h]?).getD 0 ≤ depth ∨ depth < (least[h]?).getD 0
        · rw [if_pos hb]; exact hp
        · rw [if_neg hb]
          cases nodes[h]? with
          | none => exact hp
          | some nd =>
            cases nd with
            | bvar v hid => exact hp
            | opNode op kids w hid =>
              simp only
              by_cases ha : ((if inside then s1.absentIn else s1.absent)[h]? == some (some depth)) = true
              · rw [if_pos ha]; exact hp
              · rw [if_neg ha]
                have hk := anyKid_keeps
                  (f := usesKid (usesBound nodes bound least fuel) depth
                    (inside || isScalarNode op w hid))
                  (by intro c d sa
                      unfold usesKid
                      split
                      · exact ih _ _ _ _
                      · exact Keeps.refl sa) kids s1
                revert hk
                cases anyKid (usesKid (usesBound nodes bound least fuel) depth
                    (inside || isScalarNode op w hid)) kids s1 with
                | mk found s2 =>
                  intro hk
                  cases found with
                  | true => exact hp.trans hk
                  | false => exact (hp.trans hk).trans (s2.markAbsent_keeps _ _ _)

theorem stepKids_total {f : Nat → Nat → Nat → BetaMemo → Bool × BetaMemo}
    (hf : ∀ x y d s, (f x y d s).2.total = s.total) :
    ∀ (kT kS : List (Nat × Nat)) (s : BetaMemo), (stepKids f kT kS s).2.total = s.total
  | [], [], _ => rfl
  | (_, x) :: ts, (d, y) :: ss, s => by
    simp only [stepKids]
    have h1 := hf x y d s
    revert h1
    cases f x y d s with
    | mk ok s1 =>
      intro h1
      cases ok with
      | true => exact (stepKids_total hf ts ss s1).trans h1
      | false => exact h1
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl

theorem finish_total (r : Bool × BetaMemo) (shifting beyond : Bool)
    (src depth lift target : Nat) :
    (finish r shifting beyond src depth lift target).2.total = r.2.total := by
  obtain ⟨ok, s⟩ := r
  cases ok
  · rfl
  · exact s.record_total shifting beyond src depth lift target

theorem substEq_total (nodes : Array AurmCamNode) (bound least : Array Nat) (prod : Nat) :
    ∀ (fuel : Nat) (shifting : Bool) (target src depth lift : Nat) (s : BetaMemo),
      (substEq nodes bound least prod fuel shifting target src depth lift s).2.total = s.total := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ s; rfl
  | succ fuel ih =>
    intro shifting target src depth lift s
    simp only [substEq]
    have hp := s.pay_total
    revert hp
    cases s.pay with
    | mk ok s1 =>
      intro hp
      cases ok with
      | false => exact hp
      | true =>
        have hp : s1.total = s.total := hp
        simp only
        cases quick bound least s1 shifting target src depth lift with
        | some ans => exact hp
        | none =>
          simp only
          cases nodes[src]? with
          | none => exact hp
          | some ns =>
            simp only
            cases nodes[target]? with
            | none => exact hp
            | some nt =>
              simp only
              cases ns with
              | bvar v hid =>
                simp only
                split
                · rw [finish_total, ih]
                  exact hp
                · split
                  · exact (s1.record_total _ _ _ _ _ _).trans hp
                  · exact hp
              | opNode o ks w hd =>
                simp only
                split
                · rw [finish_total, stepKids_total]
                  · exact hp
                  · intro x y d sa
                    split
                    · exact ih _ _ _ _ _ _
                    · rfl
                · exact hp

/-! ## The step -/

@[expose] def cutParts? : AurmCamNode → Option (SysDPolarity × Nat × Nat × Nat)
  | .opNode (.kernel (.Cut pol)) [(_, p), (_, t), (_, c)] w hid =>
    if w = 1 ∧ hid = false then some (pol, p, t, c) else none
  | _ => none

theorem cutParts?_some {nd : AurmCamNode} {pol : SysDPolarity} {p t c : Nat}
    (h : cutParts? nd = some (pol, p, t, c)) :
    ∃ k1 k2 k3, nd = .opNode (.kernel (.Cut pol)) [(k1, p), (k2, t), (k3, c)] 1 false := by
  unfold cutParts? at h
  split at h
  · split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      cases h
      exact ⟨_, _, _, rfl⟩
    · cases h
  · cases h

/-- The allowance of one β step or one congruence sweep: four units per node
and per edge of the arena, plus sixteen. -/
@[expose] def stepWork (nodes : Array AurmCamNode) : Nat :=
  4 * (nodes.foldl (fun n t => n + (camKids t).length) 0 + nodes.size) + 16

/-- What is decided before any traversal: a producer-focused cut needs a value,
the discarded type holds no secret, and a secret in the cut survives in the result. -/
@[expose] def betaPolicy (values hidden : Array Bool) (pol : SysDPolarity) (p t l r : Nat) : Bool :=
  (!pol.isProducerFocused || values[p]? == some true) && hidden[t]? == some false &&
    (hidden[l]? != some true || hidden[r]? == some true)

/-- A hidden producer must be used by the body. -/
@[expose] def betaUse (nodes : Array AurmCamNode) (bound least : Array Nat) (hidden : Array Bool)
    (work p c : Nat) (s : BetaMemo) : Bool × BetaMemo :=
  if hidden[p]? == some true then usesBound nodes bound least (work + 1) c 0 true s else (true, s)

/-- Is a producer that is not a public word substituted under arithmetic? -/
@[expose] def betaScalar (nodes : Array AurmCamNode) (bound least : Array Nat) (trusted : Array Bool)
    (work p c : Nat) (s : BetaMemo) : Bool × BetaMemo :=
  if trusted[p]? == some true then (false, s)
  else usesBound nodes bound least (work + 1) c 0 false s

/-- Replay one β step `l ≡ r`. The first component is `none` for a refusal and
otherwise tells whether an effect was substituted for a variable that occurs
under arithmetic. The second is the final state, returned for every verdict. -/
@[expose] def betaRun (nodes : Array AurmCamNode) (bound least : Array Nat)
    (values hidden trusted : Array Bool) (work l r : Nat) : Option Bool × BetaMemo :=
  match (nodes[l]?).bind cutParts? with
  | none => (none, BetaMemo.init nodes.size work)
  | some (pol, p, t, c) =>
    match betaPolicy values hidden pol p t l r with
    | false => (none, BetaMemo.init nodes.size work)
    | true =>
      match betaUse nodes bound least hidden work p c (BetaMemo.init nodes.size work) with
      | (false, s1) => (none, s1)
      | (true, s1) =>
        match betaScalar nodes bound least trusted work p c s1 with
        | (scalar, s2) =>
          match s2.spent with
          | true => (none, s2)
          | false =>
            match substEq nodes bound least p (work + 1) false r c 0 0 s2 with
            | (true, s3) => (some scalar, s3)
            | (false, s3) => (none, s3)

/-- Every entry is the value test of the term at its handle. -/
@[expose] def ValuesOk (ts : Array ABT) (values : Array Bool) : Prop :=
  ∀ (i : Nat) (v : Bool), values[i]? = some v → ∃ t, ts[i]? = some t ∧ isCutValue t = v

theorem betaUse_keeps (nodes : Array AurmCamNode) (bound least : Array Nat) (hidden : Array Bool)
    (work p c : Nat) (s : BetaMemo) : Keeps s (betaUse nodes bound least hidden work p c s).2 := by
  unfold betaUse
  split
  · exact usesBound_keeps _ _ _ _ _ _ _ _
  · exact Keeps.refl s

theorem betaScalar_keeps (nodes : Array AurmCamNode) (bound least : Array Nat)
    (trusted : Array Bool) (work p c : Nat) (s : BetaMemo) :
    Keeps s (betaScalar nodes bound least trusted work p c s).2 := by
  unfold betaScalar
  split
  · exact Keeps.refl s
  · exact usesBound_keeps _ _ _ _ _ _ _ _

/-- For every arena, every pair of handles and every verdict, one β step makes
at most `work` paid traversal calls. -/
theorem betaRun_calls (nodes : Array AurmCamNode) (bound least : Array Nat)
    (values hidden trusted : Array Bool) (work l r : Nat) :
    (betaRun nodes bound least values hidden trusted work l r).2.calls ≤ work := by
  have h0 : (BetaMemo.init nodes.size work).total = work := rfl
  have key : (betaRun nodes bound least values hidden trusted work l r).2.total = work := by
    simp only [betaRun]
    cases (nodes[l]?).bind cutParts? with
    | none => exact h0
    | some parts =>
      obtain ⟨pol, p, t, c⟩ := parts
      simp only
      cases betaPolicy values hidden pol p t l r with
      | false => exact h0
      | true =>
        simp only
        have h1 := (betaUse_keeps nodes bound least hidden work p c (BetaMemo.init nodes.size work)).1
        revert h1
        cases betaUse nodes bound least hidden work p c (BetaMemo.init nodes.size work) with
        | mk u s1 =>
          intro h1
          have h1 : s1.total = work := h1.trans h0
          cases u with
          | false => exact h1
          | true =>
            simp only
            have h2 := (betaScalar_keeps nodes bound least trusted work p c s1).1
            revert h2
            cases betaScalar nodes bound least trusted work p c s1 with
            | mk scalar s2 =>
              intro h2
              have h2 : s2.total = work := h2.trans h1
              simp only
              cases s2.spent with
              | true => exact h2
              | false =>
                simp only
                have h3 := substEq_total nodes bound least p (work + 1) false r c 0 0 s2
                revert h3
                cases substEq nodes bound least p (work + 1) false r c 0 0 s2 with
                | mk ok s3 =>
                  intro h3
                  cases ok <;> exact h3.trans h2
  unfold BetaMemo.total at key
  omega

/-- An accepted β step is a β conversion between the terms at its two handles. -/
theorem betaRun_sound {nodes : Array AurmCamNode} {ts : Array ABT} {bound least : Array Nat}
    {values hidden trusted : Array Bool} (rb : Readback nodes ts) (bnd : BoundOk ts bound)
    (lo : LeastOk ts least) (vals : ValuesOk ts values) (E : Judge.GlobalEnv) (U : UnfoldSet) {work l r : Nat} {flag : Bool}
    (h : (betaRun nodes bound least values hidden trusted work l r).1 = some flag) :
    ∃ lhs rhs, ts[l]? = some lhs ∧ ts[r]? = some rhs ∧ ConvRel E U lhs rhs := by
  simp only [betaRun] at h
  cases hparts : (nodes[l]?).bind cutParts? with
  | none => rw [hparts] at h; cases h
  | some parts =>
    obtain ⟨pol, p, t, c⟩ := parts
    rw [hparts] at h
    simp only at h
    obtain ⟨nd, hl, hcut⟩ := Option.bind_eq_some_iff.mp hparts
    obtain ⟨k1, k2, k3, rfl⟩ := cutParts?_some hcut
    cases hpol : betaPolicy values hidden pol p t l r with
    | false => rw [hpol] at h; cases h
    | true =>
      rw [hpol] at h
      simp only at h
      have ku := betaUse_keeps nodes bound least hidden work p c (BetaMemo.init nodes.size work)
      revert ku h
      cases betaUse nodes bound least hidden work p c (BetaMemo.init nodes.size work) with
      | mk u s1 =>
        cases u with
        | false => intro h; cases h
        | true =>
          intro h ku
          simp only at h
          have ks := betaScalar_keeps nodes bound least trusted work p c s1
          revert ks h
          cases betaScalar nodes bound least trusted work p c s1 with
          | mk scalar s2 =>
            intro h ks
            simp only at h
            cases hsp : s2.spent with
            | true => rw [hsp] at h; cases h
            | false =>
              rw [hsp] at h
              simp only at h
              cases hsub : substEq nodes bound least p (work + 1) false r c 0 0 s2 with
              | mk ok s3 =>
                rw [hsub] at h
                cases ok with
                | false => cases h
                | true =>
                  obtain ⟨lhs, hlhs, nl, _⟩ := rb.node l _ hl
                  cases nl with
                  | ext _ _ _ _ hp _ => simp [plainOp?] at hp
                  | plain _ hk =>
                    cases hk with
                    | cons hP hk =>
                      cases hk with
                      | cons hT hk =>
                        cases hk with
                        | cons hB hk =>
                          cases hk
                          have k2 : Keeps (BetaMemo.init nodes.size work) s2 := ku.trans ks
                          obtain ⟨S, T, hS, hT', e⟩ :=
                            (substEq_sound rb bnd lo hP (work + 1) false r c 0 0 s2 s3
                              ⟨by rw [k2.2.1]; exact (MemoOk.init ts _ least nodes.size work).inst,
                               by rw [k2.2.2]; exact (MemoOk.init ts _ least nodes.size work).shift⟩
                              hsub).2
                          cases Option.some.inj (hS.symm.trans hB)
                          refine ⟨_, T, hlhs, hT', ?_⟩
                          rw [e]
                          refine ConvRelIn.betaCut (G := .kernel) pol _ _ _ ?_ rfl
                          unfold betaCutAllowed
                          split
                          · rename_i hf
                            have hv : values[p]? = some true := by
                              unfold betaPolicy at hpol
                              simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                                beq_iff_eq] at hpol
                              rcases hpol.1.1 with a | a
                              · rw [hf] at a; cases a
                              · exact a
                            obtain ⟨t', ht', hv'⟩ := vals p true hv
                            cases Option.some.inj (ht'.symm.trans hP)
                            exact hv'
                          · rfl

end Aurora.MicroKernel.AuroracMicro

end
