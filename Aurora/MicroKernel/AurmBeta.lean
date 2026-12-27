module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ABTAndCAM.Operators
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
    obtain ⟨hj, _⟩ := Array.getElem?_eq_some_iff.mp h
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
otherwise reports an untrusted producer at a public occurrence
under arithmetic in the wire arena. The second is the final state, returned for every verdict. -/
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

/-! ## The arithmetic occurrence test

An occurrence is a path in the arena, with the sum of binder counts
along it determining which variable it reaches. It exists independently
of any fuel, search order, memo state or free-variable analysis.
-/

/-- With `inside = false`, the path must cross a visible binary Prim64
operation. With `inside = true`, any public occurrence suffices. -/
inductive WordUse (nodes : Array AurmCamNode) : Nat → Nat → Bool → Prop where
  | var {h d : Nat} (node : nodes[h]? = some (.bvar d false)) :
      WordUse nodes h d true
  | child {h d : Nat} {inside : Bool} {op : AuroraOp} {kids : List (Nat × Nat)}
      {w : UInt64} {hid : Bool} {e : Nat × Nat}
      (node : nodes[h]? = some (.opNode op kids w hid)) (edge : e ∈ kids)
      (use : WordUse nodes e.2 (d + e.1) (inside || isScalarNode op w hid)) :
      WordUse nodes h d inside

section Search
variable {nodes : Array AurmCamNode} {ts : Array ABT} {bound least : Array Nat}
  {h d : Nat} {inside : Bool}

private theorem WordUse.depth_lt (fit : nodes.toList.all camFits = true)
    (u : WordUse nodes h d inside) : d < 18446744073709551616 := by
  induction u with
  | var node =>
    exact camFits_bvar (List.all_eq_true.mp fit _ (List.mem_of_getElem?
      (Array.getElem?_toList.trans node)))
  | child _ _ _ ih => exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) ih

private theorem stripMarkerFree (P : Nat → Prop) (key : Nat) :
    {ks : List Nat} → (K : ScopedKids ks) →
    AllFreeKids P (appendMarker key K) → AllFreeKids P K
  | _, .nil, _ => trivial
  | _, .cons _ _ K, p => ⟨p.1, stripMarkerFree P key K p.2⟩

private theorem KidsAt.freeAt {ks : List Nat} {kids : List (Nat × Nat)} {K : ScopedKids ks}
    (hk : KidsAt ts ks kids K) {P : Nat → Prop} (p : AllFreeKids P K)
    {e : Nat × Nat} (he : e ∈ kids) {t : ABT} (ht : ts[e.2]? = some t) :
    AllFree (fun j => e.1 ≤ j → P (j - e.1)) t := by
  induction hk with
  | nil => cases he
  | cons hx _ ih =>
    rcases List.mem_cons.mp he with rfl | he
    · cases Option.some.inj (hx.symm.trans ht)
      exact p.1
    · exact ih p.2 he

/-- An occurrence witnesses a free variable of the actual readback term,
also below opaque extension constructors. -/
theorem WordUse.free (rb : Readback nodes ts) (u : WordUse nodes h d inside) :
    ∃ t, ts[h]? = some t ∧ ∀ P, AllFree P t → P d := by
  induction u with
  | var node =>
    obtain ⟨t, ht, hn, _⟩ := rb.node _ _ node
    cases hn
    exact ⟨_, ht, fun _ v => v⟩
  | @child h d inside op kids w hid e node edge _ ih =>
    obtain ⟨t, ht, hn, _⟩ := rb.node _ _ node
    obtain ⟨a, ha, free⟩ := ih
    refine ⟨t, ht, fun P p => ?_⟩
    have sub : AllFree (fun j => e.1 ≤ j → P (j - e.1)) a := by
      cases hn with
      | plain _ hk => exact hk.freeAt (P := P) p edge ha
      | ext _ _ _ _ _ hk => exact hk.freeAt (stripMarkerFree P _ _ p) edge ha
    simpa only [Nat.add_sub_cancel] using (free _ sub (Nat.le_add_left _ _))

private theorem WordUse.interval (rb : Readback nodes ts) (bnd : BoundOk ts bound)
    (size : bound.size = nodes.size) (lo : LeastOk ts least) (u : WordUse nodes h d inside) :
    (least[h]?).getD 0 ≤ d ∧ d < (bound[h]?).getD 0 := by
  obtain ⟨t, ht, free⟩ := u.free rb
  constructor
  · cases hl : least[h]? with
    | none => exact Nat.zero_le _
    | some v =>
      obtain ⟨_, ht', ok⟩ := lo _ _ hl
      cases Option.some.inj (ht'.symm.trans ht)
      exact free (fun j => v ≤ j) ok
  · have lt : h < bound.size := by
      rw [size, ← rb.size]
      exact (Array.getElem?_eq_some_iff.mp ht).1
    obtain ⟨_, ht', ok⟩ := bnd h bound[h] (Array.getElem?_eq_getElem lt)
    cases Option.some.inj (ht'.symm.trans ht)
    rw [Array.getElem?_eq_getElem lt]
    exact free (fun j => j < bound[h]) (allFree_below _ _ ok)

private def AbsentOk (nodes : Array AurmCamNode) (s : BetaMemo) : Prop :=
  ∀ (b : Bool) (i depth : Nat), (if b then s.absentIn else s.absent)[i]? = some (some depth) →
    ¬ WordUse nodes i depth b

private theorem AbsentOk.init (nodes : Array AurmCamNode) (work : Nat) :
    AbsentOk nodes (.init nodes.size work) := by
  intro b i depth hit
  cases b <;> exact (replicate_none _ _ _ hit).elim

private theorem AbsentOk.mark {s : BetaMemo} (ok : AbsentOk nodes s)
    (miss : ¬ WordUse nodes h d inside) : AbsentOk nodes (s.markAbsent inside h d) := by
  intro b i depth hit
  cases inside <;> cases b
  · rcases getElem?_setAt _ _ _ _ _ hit with ⟨rfl, e⟩ | old
    · cases e
      exact miss
    · exact ok false i depth old
  · exact ok true i depth hit
  · exact ok false i depth hit
  · rcases getElem?_setAt _ _ _ _ _ hit with ⟨rfl, e⟩ | old
    · cases e
      exact miss
    · exact ok true i depth old

/-- Exhaustion is sticky. Only a completed traversal is required to justify
its negative entries, including entries kept across the two searches. -/
private def SearchSpec (nodes : Array AurmCamNode) (P : Prop)
    (s : BetaMemo) (r : Bool × BetaMemo) : Prop :=
  r.2.spent = false → s.spent = false ∧
    (AbsentOk nodes s → AbsentOk nodes r.2 ∧ (r.1 = true ↔ P))

private theorem anyKid_spec {f : Nat → Nat → BetaMemo → Bool × BetaMemo}
    {P : Nat × Nat → Prop}
    (hf : ∀ i k s, SearchSpec nodes (P (k, i)) s (f i k s)) :
    ∀ kids s, SearchSpec nodes (∃ e ∈ kids, P e) s (anyKid f kids s)
  | [], s => fun live => ⟨live, fun ok => ⟨ok, by simp [anyKid]⟩⟩
  | (k, i) :: rest, s => by
    rw [anyKid]
    have hd := hf i k s
    cases first : f i k s with
    | mk yes mid =>
      rw [first] at hd
      cases yes with
      | true =>
        intro live
        obtain ⟨before, step⟩ := hd live
        refine ⟨before, fun ok => ?_⟩
        obtain ⟨after, hit⟩ := step ok
        exact ⟨after, ⟨fun _ => ⟨_, .head _, hit.mp rfl⟩, fun _ => rfl⟩⟩
      | false =>
        intro live
        obtain ⟨midLive, tail⟩ := anyKid_spec hf rest mid live
        obtain ⟨before, step⟩ := hd midLive
        refine ⟨before, fun ok => ?_⟩
        obtain ⟨good, hit⟩ := step ok
        obtain ⟨after, found⟩ := tail good
        refine ⟨after, found.trans ?_⟩
        constructor
        · rintro ⟨e, mem, he⟩
          exact ⟨e, .tail _ mem, he⟩
        · rintro ⟨e, mem, he⟩
          rcases List.mem_cons.mp mem with rfl | mem
          · cases hit.mpr he
          · exact ⟨e, mem, he⟩

private theorem absent_answer {s : BetaMemo} {P : Prop} (miss : ¬ P) :
    SearchSpec nodes P s (false, s) :=
  fun live => ⟨live, fun ok => ⟨ok, ⟨(fun h => by cases h), fun hp => (miss hp).elim⟩⟩⟩

private theorem usesBound_spec (rb : Readback nodes ts) (bnd : BoundOk ts bound)
    (size : bound.size = nodes.size) (lo : LeastOk ts least) (fit : nodes.toList.all camFits = true) :
    ∀ fuel i depth b s, SearchSpec nodes (WordUse nodes i depth b) s
      (usesBound nodes bound least fuel i depth b s) := by
  intro fuel
  induction fuel with
  | zero => intro i depth b s live; cases live
  | succ fuel ih =>
    intro i depth b s
    rw [usesBound]
    by_cases hn : s.work = 0
    · simp only [BetaMemo.pay, hn, ↓reduceIte]
      intro live
      cases live
    simp only [BetaMemo.pay, hn, ↓reduceIte]
    let paid := { s with work := s.work - 1, calls := s.calls + 1 }
    split
    · rename_i excluded
      apply absent_answer (s := paid)
      intro u
      obtain ⟨le, lt⟩ := u.interval rb bnd size lo
      exact excluded.elim (Nat.not_le_of_lt lt) (Nat.not_lt_of_ge le)
    · cases node : nodes[i]? with
      | none =>
        apply absent_answer (s := paid)
        intro u
        cases u with
        | var get | child get => rw [node] at get; cases get
      | some nd =>
        cases nd with
        | bvar v hid =>
          intro live
          refine ⟨live, fun ok => ⟨ok, ?_⟩⟩
          change (!hid && b && v == depth) = true ↔ _
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
          constructor
          · rintro ⟨⟨rfl, rfl⟩, rfl⟩
            exact .var node
          · intro u
            cases u with
            | var get => cases Option.some.inj (node.symm.trans get); exact ⟨⟨rfl, rfl⟩, rfl⟩
            | child get => cases Option.some.inj (node.symm.trans get)
        | opNode op kids w hid =>
          simp only
          by_cases hit : ((if b then s.absentIn else s.absent)[i]? == some (some depth)) = true
          · rw [ite_eq_left hit]
            intro live
            refine ⟨live, fun ok => ⟨ok, ⟨(fun h => by cases h), fun u => ?_⟩⟩⟩
            exact (ok b i depth (beq_iff_eq.mp hit) u).elim
          · rw [ite_eq_right hit]
            let inner := b || isScalarNode op w hid
            let f := usesKid (usesBound nodes bound least fuel) depth inner
            let P := fun e : Nat × Nat => WordUse nodes e.2 (depth + e.1) inner
            have step : ∀ x k a, SearchSpec nodes (P (k, x)) a (f x k a) := by
              intro x k a
              unfold f usesKid
              split
              · exact ih _ _ _ _
              · rename_i tooFar
                exact absent_answer (fun u => tooFar (WordUse.depth_lt fit u))
            have edge : (∃ e ∈ kids, P e) ↔ WordUse nodes i depth b := by
              constructor
              · rintro ⟨e, he, found⟩
                exact .child node he found
              · intro u
                cases u with
                | var get => cases Option.some.inj (node.symm.trans get)
                | child get he found =>
                  cases Option.some.inj (node.symm.trans get)
                  exact ⟨_, he, found⟩
            have all := anyKid_spec (P := P) step kids paid
            change SearchSpec nodes _ s (match anyKid f kids paid with
              | (true, t) => (true, t)
              | (false, t) => (false, t.markAbsent b i depth))
            cases run : anyKid f kids paid with
            | mk yes t =>
              rw [run] at all
              cases yes with
              | true =>
                intro live
                refine ⟨(all live).1, fun ok => ?_⟩
                obtain ⟨after, found⟩ := (all live).2 ok
                exact ⟨after, found.trans edge⟩
              | false =>
                intro live
                have unspent : t.spent = false := by
                  cases b <;> exact live
                refine ⟨(all unspent).1, fun ok => ?_⟩
                obtain ⟨after, found⟩ := (all unspent).2 ok
                have final := found.trans edge
                exact ⟨after.mark (fun u => by cases final.mpr u), final⟩

end Search

private theorem betaRun_guarded {nodes : Array AurmCamNode} {ts : Array ABT} {bound least : Array Nat}
    {values hidden trusted : Array Bool} (rb : Readback nodes ts) (bnd : BoundOk ts bound)
    (lo : LeastOk ts least) (vals : ValuesOk ts values) (E : Judge.GlobalEnv) (U : UnfoldSet) {work l r : Nat} {flag : Bool}
    (h : (betaRun nodes bound least values hidden trusted work l r).1 = some flag) :
    ∀ G : ConvGuard, (∀ pol p t c P, (nodes[l]?).bind cutParts? = some (pol, p, t, c) →
      ts[p]? = some P → G.beta P = true) →
    ∃ lhs rhs, ts[l]? = some lhs ∧ ts[r]? = some rhs ∧ ConvRelIn G E U lhs rhs := by
  intro G guard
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
                          refine ConvRelIn.betaCut (G := G) pol _ _ _ ?_ (guard _ _ _ _ _ hparts hP)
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

/-- A successful β contraction is a conversion. For a guard stronger than
the kernel's, it is enough to check the producer of this very cut. With a
complete upper-bound table and wire-sized variables, the reported flag
characterizes untrusted substitutions at public arithmetic occurrences.
The producer's substitution-safety test is independent of this flag. -/
theorem betaRun_sound {nodes : Array AurmCamNode} {ts : Array ABT} {bound least : Array Nat}
    {values hidden trusted : Array Bool} (rb : Readback nodes ts) (bnd : BoundOk ts bound)
    (lo : LeastOk ts least) (vals : ValuesOk ts values) (E : Judge.GlobalEnv) (U : UnfoldSet)
    {work l r : Nat} {flag : Bool}
    (h : (betaRun nodes bound least values hidden trusted work l r).1 = some flag) :
    (∃ lhs rhs, ts[l]? = some lhs ∧ ts[r]? = some rhs ∧ ConvRel E U lhs rhs) ∧
    (∀ G : ConvGuard, (∀ pol p t c P, (nodes[l]?).bind cutParts? = some (pol, p, t, c) →
      ts[p]? = some P → G.beta P = true) →
      ∃ lhs rhs, ts[l]? = some lhs ∧ ts[r]? = some rhs ∧ ConvRelIn G E U lhs rhs) ∧
    (bound.size = nodes.size → nodes.toList.all camFits = true →
      ∀ pol p t c, (nodes[l]?).bind cutParts? = some (pol, p, t, c) →
      (flag = true ↔ trusted[p]? ≠ some true ∧ WordUse nodes c 0 false)) := by
  have guarded := betaRun_guarded rb bnd lo vals E U h
  refine ⟨guarded .kernel (fun _ _ _ _ _ _ _ => rfl), guarded, ?_⟩
  intro size fit pol p t c parts
  simp only [betaRun, parts] at h
  cases policy : betaPolicy values hidden pol p t l r with
  | false => rw [policy] at h; cases h
  | true =>
    rw [policy] at h
    cases hu : betaUse nodes bound least hidden work p c (.init nodes.size work) with
    | mk used s₁ =>
      rw [hu] at h
      cases used with
      | false => cases h
      | true =>
        simp only at h
        cases hs : betaScalar nodes bound least trusted work p c s₁ with
        | mk scalar s₂ =>
          rw [hs] at h
          simp only at h
          cases spent : s₂.spent with
          | true => rw [spent] at h; cases h
          | false =>
            rw [spent] at h
            simp only at h
            have eq : scalar = flag := by
              revert h
              cases substEq nodes bound least p (work + 1) false r c 0 0 s₂ with
              | mk b _ => cases b <;> intro h <;> cases h <;> rfl
            subst flag
            unfold betaScalar at hs
            split at hs
            · rename_i good
              cases hs
              simp only [beq_iff_eq.mp good, ne_eq, not_true_eq_false,
                false_and, Bool.false_eq_true]
            · rename_i bad
              have search := usesBound_spec rb bnd size lo fit (work + 1) c 0 false s₁
              rw [hs] at search
              obtain ⟨live, found⟩ := search spent
              have inv : AbsentOk nodes s₁ := by
                unfold betaUse at hu
                split at hu
                · have earlier := usesBound_spec rb bnd size lo fit (work + 1) c 0 true
                    (.init nodes.size work)
                  rw [hu] at earlier
                  exact ((earlier live).2 (.init nodes work)).1
                · cases hu
                  exact .init nodes work
              have no : trusted[p]? ≠ some true := fun e => bad (beq_iff_eq.mpr e)
              exact (found inv).2.trans ⟨fun u => ⟨no, u⟩, And.right⟩

/-! ## An independent sufficient allowance

Count occurrences of handles in the unfolded body, with one additional
producer traversal per possible substitution site. Compute the counts on
the DAG in one forward pass. This conservative bound needs no restriction
on binder depths. The executable checker still uses the smaller allowance
`stepWork`. Sharing can save much more than that allowance, but a slot
retains only its latest depth and can be replaced.
-/

namespace BetaMemo

@[expose] def keys {α : Type} (xs : Array (Option α)) : List Nat :=
  (List.range xs.size).filter fun i => (xs[i]?.join).isSome

theorem keys_spec {α : Type} (xs : Array (Option α)) (i : Nat) :
    i ∈ keys xs ↔ ∃ v, xs[i]? = some (some v) := by
  rw [keys, List.mem_filter, List.mem_range]
  cases h : xs[i]? with
  | none => simp
  | some v =>
    have lt := (Array.getElem?_eq_some_iff.mp h).1
    cases v <;> simp [lt]

theorem distinct_keys {α : Type} (xs : Array (Option α)) :
    (keys xs).Nodup ∧ (keys xs).length ≤ xs.size ∧ ∀ i ∈ keys xs, i < xs.size :=
  ⟨List.Pairwise.filter _ List.nodup_range, Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range),
    fun _ h => List.mem_range.mp (List.mem_filter.mp h).1⟩

/-- A write to a vacant slot adds exactly its key, once. A write at a
new depth to an occupied slot changes its contents and preserves the keys.
This applies uniformly to instantiation, shift and both absence tables. -/
theorem write_keys {α : Type} (xs : Array (Option α)) (i : Nat) (v : α)
    (valid : i < xs.size) :
    let ys := setAt xs i (some v)
    (ys[i]? = some (some v)) ∧
    (∀ j, j ∈ keys ys ↔ j = i ∨ j ∈ keys xs) ∧
    (i ∉ keys xs ↔ xs[i]? = some none) := by
  intro ys
  have size : ys.size = xs.size := by simp only [ys, setAt, valid, ↓reduceDIte, Array.size_set]
  have here : ys[i]? = some (some v) := by
    rw [Array.getElem?_eq_getElem (show i < ys.size by rwa [size])]
    simp only [ys, setAt, valid, ↓reduceDIte, Array.getElem_set_self]
  refine ⟨here, ?_, ?_⟩
  · intro j
    rw [keys_spec, keys_spec]
    constructor
    · rintro ⟨w, hw⟩
      rcases getElem?_setAt _ _ _ _ _ hw with h | h
      · exact .inl h.1
      · exact .inr ⟨w, h⟩
    · rintro (rfl | ⟨w, hw⟩)
      · exact ⟨v, here⟩
      · by_cases eq : i = j
        · subst j; exact ⟨v, here⟩
        have lt := (Array.getElem?_eq_some_iff.mp hw).1
        refine ⟨w, ?_⟩
        rw [Array.getElem?_eq_getElem (show j < ys.size by rwa [size])]
        rw [Array.getElem?_eq_getElem lt] at hw
        simp only [ys, setAt, valid, ↓reduceDIte, Array.getElem_set_ne valid lt eq, hw]
  · rw [keys_spec, Array.getElem?_eq_getElem valid]
    cases xs[i] <;> simp

/-- The index domain is preserved by the actual traversal, independently
of the current values of the counters. -/
@[expose] def Sized (s : BetaMemo) (n : Nat) : Prop :=
  s.inst.size = n ∧ s.shift.size = n ∧ s.absent.size = n ∧ s.absentIn.size = n

theorem Sized.entries {s : BetaMemo} {n : Nat} (ok : s.Sized n) :
    (keys s.inst).length + (keys s.shift).length +
      (keys s.absent).length + (keys s.absentIn).length ≤ 4 * n := by
  have a := (distinct_keys s.inst).2.1
  have b := (distinct_keys s.shift).2.1
  have c := (distinct_keys s.absent).2.1
  have d := (distinct_keys s.absentIn).2.1
  unfold Sized at ok
  omega


/-- A key in `inst` or `shift` records the most recent successful image
at the given source. The two absence tables have independent domains. -/
@[expose] def imageKeys (s : BetaMemo) (sh : Bool) : List Nat :=
  if sh then keys s.shift else keys s.inst

@[expose] def absenceKeys (s : BetaMemo) (inside : Bool) : List Nat :=
  if inside then keys s.absentIn else keys s.absent

/-- The only new key a successful comparison can install is its own
in-range source. It is fresh precisely on first insertion. -/
theorem Sized.record_keys {s : BetaMemo} {n i : Nat} (ok : s.Sized n)
    (lt : i < n) (sh beyond : Bool) (depth lift tgt : Nat) :
    let out := s.record sh beyond i depth lift tgt
    (∀ j, j ∈ out.imageKeys sh ↔ j = i ∨ j ∈ s.imageKeys sh) ∧
    (i ∉ s.imageKeys sh ↔ if sh then s.shift[i]? = some none else s.inst[i]? = some none) := by
  cases sh
  · have fit : i < s.inst.size := by rwa [ok.1]
    exact (write_keys s.inst i (depth,tgt,beyond) fit).2
  · have fit : i < s.shift.size := by rwa [ok.2.1]
    exact (write_keys s.shift i (depth,lift,tgt,beyond) fit).2

theorem Sized.absence_keys {s : BetaMemo} {n i : Nat} (ok : s.Sized n)
    (lt : i < n) (inside : Bool) (depth : Nat) :
    let out := s.markAbsent inside i depth
    (∀ j, j ∈ out.absenceKeys inside ↔ j = i ∨ j ∈ s.absenceKeys inside) ∧
    (i ∉ s.absenceKeys inside ↔ (if inside then s.absentIn else s.absent)[i]? = some none) := by
  cases inside
  · have fit : i < s.absent.size := by rwa [ok.2.2.1]
    exact (write_keys s.absent i depth fit).2
  · have fit : i < s.absentIn.size := by rwa [ok.2.2.2]
    exact (write_keys s.absentIn i depth fit).2

private theorem size_setAt {α : Type} (a : Array α) (i : Nat) (x : α) :
    (setAt a i x).size = a.size := by
  unfold setAt
  split
  · exact Array.size_set ..
  · rfl

/-- Slot capacity is unconditional. Only non-truncation and the remaining
allowance rely on the initial budget being sufficient. -/
private def Ready (s : BetaMemo) (P : Prop) (n k : Nat) : Prop :=
  (P → s.spent = false) ∧ (P → k ≤ s.work) ∧ s.Sized n

variable {s : BetaMemo} {n k j : Nat} {P : Prop}

private theorem Ready.weaken (ok : s.Ready P n k) (le : j ≤ k) :
    s.Ready P n j := ⟨ok.1, fun h => Nat.le_trans le (ok.2.1 h), ok.2.2⟩

private theorem Ready.allow (ok : s.Ready P n k) (le : P → j ≤ k) :
    s.Ready P n j := ⟨ok.1, fun h => Nat.le_trans (le h) (ok.2.1 h), ok.2.2⟩

private theorem Ready.pay (ok : s.Ready P n (k + 1)) :
    s.pay.2.Ready P n k := by
  unfold BetaMemo.pay
  split
  · refine ⟨?_, ?_, ok.2.2⟩ <;> intro h <;> (have := ok.2.1 h; omega)
  · refine ⟨ok.1, ?_, ok.2.2⟩
    intro h
    have := ok.2.1 h
    show k ≤ s.work - 1
    omega

private theorem Ready.mark (ok : s.Ready P n k) (inside : Bool) (i d : Nat) :
    (s.markAbsent inside i d).Ready P n k := by
  cases inside <;> simpa only [markAbsent, Ready, Sized, size_setAt, Bool.false_eq_true,
    ↓reduceIte] using ok

private theorem Ready.record (ok : s.Ready P n k) (sh beyond : Bool) (src d lift tgt : Nat) :
    (s.record sh beyond src d lift tgt).Ready P n k := by
  cases sh <;> simpa only [BetaMemo.record, Ready, Sized, size_setAt, Bool.false_eq_true,
    ↓reduceIte] using ok

private theorem Ready.finish {r : Bool × BetaMemo} (ok : r.2.Ready P n k)
    (sh beyond : Bool) (src d lift tgt : Nat) :
    (AuroracMicro.finish r sh beyond src d lift tgt).2.Ready P n k := by
  obtain ⟨b,t⟩ := r
  cases b
  · exact ok
  · exact ok.record _ _ _ _ _ _

@[expose] def childMass (w : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (_, h) :: rest => w h + childMass w rest

@[expose] def unfolding (nodes : Array AurmCamNode) : Nat → Nat :=
  let a := nodes.foldl (fun (ws : Array Nat) nd =>
    ws.push (childMass (fun j => (ws[j]?).getD 0) (camKids nd) + 1)) #[]
  fun h => (a[h]?).getD 0

private theorem childMass_push (ws : Array Nat) (v : Nat) :
    ∀ ks : List (Nat × Nat), (∀ e ∈ ks, e.2 < ws.size) →
      childMass (fun j => ((ws.push v)[j]?).getD 0) ks =
      childMass (fun j => (ws[j]?).getD 0) ks
  | [], _ => rfl
  | (d,h) :: ks, below => by
    have lt : h < ws.size := below _ List.mem_cons_self
    rw [childMass, childMass, Array.getElem?_push_lt lt, Array.getElem?_eq_getElem lt,
      childMass_push ws v ks (fun e he => below e (List.mem_cons_of_mem _ he))]

variable {nodes : Array AurmCamNode} {ts : Array ABT}

/-- Unfolding counts each child occurrence, even when the same handle
appears many times. The equation uses only topological readback. -/
theorem unfolding_eq (rb : Readback nodes ts) {i : Nat} {nd : AurmCamNode}
    (hi : nodes[i]? = some nd) :
    unfolding nodes i = childMass (unfolding nodes) (camKids nd) + 1 := by
  let step := fun (ws : Array Nat) (a : AurmCamNode) =>
    ws.push (childMass (fun j => (ws[j]?).getD 0) (camKids a) + 1)
  let inv := fun (m : Nat) (ws : Array Nat) => ws.size = m ∧
    ∀ h, h < m → ∀ a, nodes[h]? = some a →
      (ws[h]?).getD 0 = childMass (fun j => (ws[j]?).getD 0) (camKids a) + 1
  have all : inv nodes.size (nodes.foldl step #[]) := by
    refine Array.foldl_induction (as := nodes) inv ⟨rfl, by intro h lt; omega⟩ ?_
    intro j ws h
    refine ⟨by unfold step; rw [Array.size_push, h.1], ?_⟩
    intro k lt a ha
    obtain ⟨_, _, _, below⟩ := rb.node k a ha
    unfold step
    rw [childMass_push ws _ (camKids a) (fun e he => by
      rw [h.1]
      exact Nat.lt_of_lt_of_le (below e he) (Nat.le_of_lt_succ lt))]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | lt'
    · subst k
      cases Option.some.inj ((Array.getElem?_eq_getElem j.isLt).symm.trans ha)
      have idx : (ws.push (childMass (fun j => (ws[j]?).getD 0) (camKids nodes[j]) + 1))[j.val]? =
          some (childMass (fun j => (ws[j]?).getD 0) (camKids nodes[j]) + 1) :=
        (congrArg (fun i => (step ws nodes[j])[i]?) h.1.symm).trans Array.getElem?_push_size
      rw [idx]
      rfl
    · rw [Array.getElem?_push_lt (show k < ws.size by rwa [h.1])]
      have prev := h.2 k lt' a ha
      rwa [Array.getElem?_eq_getElem (show k < ws.size by rwa [h.1])] at prev
  exact all.2 i (Array.getElem?_eq_some_iff.mp hi).1 nd hi

private theorem anyKid_ready {f : Nat → Nat → BetaMemo → Bool × BetaMemo}
    {w : Nat → Nat} {kids : List (Nat × Nat)}
    (hf : ∀ e ∈ kids, ∀ t : BetaMemo, ∀ j, t.Ready P n (w e.2 + j) →
      (f e.2 e.1 t).2.Ready P n j) (ok : s.Ready P n (childMass w kids + k)) :
    (anyKid f kids s).2.Ready P n k := by
  induction kids generalizing s with
  | nil => exact ok.weaken (Nat.le_add_left _ _)
  | cons e ks ih =>
    obtain ⟨d,h⟩ := e
    rw [childMass, Nat.add_assoc] at ok
    have h1 := hf (d,h) List.mem_cons_self s _ ok
    rw [anyKid]
    cases run : f h d s with
    | mk b t =>
      change (f h d s).2.Ready P n _ at h1
      rw [run] at h1
      cases b with
      | true => exact h1.weaken (Nat.le_add_left _ _)
      | false => exact ih (fun a ha => hf a (List.mem_cons_of_mem _ ha)) h1

private theorem stepKids_ready {f : Nat → Nat → Nat → BetaMemo → Bool × BetaMemo}
    {w : Nat → Nat} {kids : List (Nat × Nat)} {c : Nat}
    (hf : ∀ e ∈ kids, ∀ x, ∀ t : BetaMemo, ∀ j, t.Ready P n (w e.2 * c + j) →
      (f x e.2 e.1 t).2.Ready P n j) (ok : s.Ready P n (childMass w kids * c + k))
    (targets : List (Nat × Nat)) :
    (stepKids f targets kids s).2.Ready P n k := by
  induction kids generalizing s targets with
  | nil => cases targets <;> exact ok.weaken (Nat.le_add_left _ _)
  | cons e ks ih =>
    obtain ⟨d,h⟩ := e
    cases targets with
    | nil => exact ok.weaken (Nat.le_add_left _ _)
    | cons a as =>
      obtain ⟨_,x⟩ := a
      rw [childMass, Nat.add_mul, Nat.add_assoc] at ok
      have h1 := hf (d,h) List.mem_cons_self x s _ ok
      rw [stepKids]
      cases run : f x h d s with
      | mk b t =>
        change (f x h d s).2.Ready P n _ at h1
        rw [run] at h1
        cases b with
        | false => exact h1.weaken (Nat.le_add_left _ _)
        | true => exact ih (fun a ha => hf a (List.mem_cons_of_mem _ ha)) h1 as

private theorem childMass_ge (w : Nat → Nat) (ks : List (Nat × Nat))
    (e : Nat × Nat) (he : e ∈ ks) : w e.2 ≤ childMass w ks := by
  induction ks with
  | nil => cases he
  | cons a ks ih =>
    obtain ⟨d,h⟩ := a
    rw [childMass]
    rcases List.mem_cons.mp he with rfl | hmem
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih hmem) (Nat.le_add_left _ _)

private theorem uses_ready (rb : Readback nodes ts) (bound least : Array Nat) :
    ∀ fuel i depth inside s k, i < nodes.size → (P → unfolding nodes i ≤ fuel) →
      Ready s P nodes.size (unfolding nodes i + k) →
      (usesBound nodes bound least fuel i depth inside s).2.Ready P nodes.size k := by
  intro fuel
  induction fuel with
  | zero =>
    intro i _ _ s k lt le ok
    refine ⟨?_, (ok.weaken (Nat.le_add_left _ _)).2⟩
    intro h
    have l := le h
    rw [unfolding_eq rb (Array.getElem?_eq_getElem lt)] at l
    omega
  | succ fuel ih =>
    intro i depth inside s k lt le ok
    have hi := Array.getElem?_eq_getElem lt
    obtain ⟨_, _, _, below⟩ := rb.node i _ hi
    rw [unfolding_eq rb hi] at le ok
    have room := fun h : P => Nat.le_of_succ_le_succ (le h)
    rw [Nat.add_right_comm] at ok
    have ready := ok.pay
    rw [usesBound]
    obtain ⟨b,t,pay⟩ : ∃ b t, s.pay = (b,t) := ⟨s.pay.1, s.pay.2, rfl⟩
    rw [pay] at ready ⊢
    have stop := ready.weaken (Nat.le_add_left _ _)
    cases b
    · exact stop
    simp only
    split
    · exact stop
    · rw [hi]
      generalize nodes[i] = nd at below room ready ⊢
      cases nd with
      | bvar => exact stop
      | opNode op kids w hid =>
        simp only
        by_cases hit : ((if inside then t.absentIn else t.absent)[i]? == some (some depth)) = true
        · rw [ite_eq_left hit]
          exact stop
        · rw [ite_eq_right hit]
          let f := usesKid (usesBound nodes bound least fuel) depth
            (inside || isScalarNode op w hid)
          have enough : (anyKid f kids t).2.Ready P nodes.size k := by
            refine anyKid_ready (w := unfolding nodes) (kids := kids) ?_ ready
            intro e he u j hu
            unfold f usesKid
            split
            · exact ih e.2 _ _ u j (Nat.lt_trans (below e he) lt)
                (fun h => Nat.le_trans (childMass_ge (unfolding nodes) kids e he) (room h)) hu
            · exact hu.weaken (Nat.le_add_left _ _)
          change (match anyKid f kids t with
            | (true,u) => (true,u)
            | (false,u) => (false,u.markAbsent inside i depth)).2.Ready P nodes.size k
          revert enough
          cases anyKid f kids t with
          | mk b u =>
            intro enough
            cases b
            · exact enough.mark _ _ _
            · exact enough

/-- A shift visits the producer once. An instantiation can start a shift
at each visited variable. -/
private def factor (w : Nat → Nat) (prod : Nat) (sh : Bool) : Nat :=
  if sh then 1 else w prod + 1

private theorem subst_ready (rb : Readback nodes ts) (bound least : Array Nat) (prod : Nat)
    (hp : prod < nodes.size) :
    ∀ fuel sh target i depth lift s k, i < nodes.size →
      (P → unfolding nodes i * factor (unfolding nodes) prod sh ≤ fuel) →
      Ready s P nodes.size (unfolding nodes i * factor (unfolding nodes) prod sh + k) →
      (substEq nodes bound least prod fuel sh target i depth lift s).2.Ready P nodes.size k := by
  intro fuel
  induction fuel with
  | zero =>
    intro sh _ i _ _ s k lt le ok
    refine ⟨?_, (ok.weaken (Nat.le_add_left _ _)).2⟩
    intro h
    specialize le h
    rw [unfolding_eq rb (Array.getElem?_eq_getElem lt), Nat.succ_mul] at le
    unfold factor at le
    split at le <;> omega
  | succ fuel ih =>
    intro sh target i depth lift s k lt le ok
    have hi := Array.getElem?_eq_getElem lt
    obtain ⟨_, _, _, below⟩ := rb.node i _ hi
    rw [unfolding_eq rb hi, Nat.succ_mul] at le ok
    have pos : 0 < factor (unfolding nodes) prod sh := by unfold factor; split <;> omega
    have room : P → childMass (unfolding nodes) (camKids nodes[i]) *
        factor (unfolding nodes) prod sh ≤ fuel := by intro h; specialize le h; omega
    have hwork := ok.2.1
    have full : s.Ready P nodes.size (s.work - 1 + 1) := by
      refine ⟨ok.1, ?_, ok.2.2⟩
      intro h
      specialize hwork h
      omega
    have ready := full.pay
    rw [substEq]
    obtain ⟨b,t,pay⟩ : ∃ b t, s.pay = (b,t) := ⟨s.pay.1, s.pay.2, rfl⟩
    rw [pay] at ready ⊢
    have stop := ready.allow (j := k) (by intro h; specialize hwork h; omega)
    cases b
    · exact stop
    simp only
    split
    · exact stop
    · rw [hi]
      cases nodes[target]? with
      | none => exact stop
      | some nt =>
        generalize nodes[i] = nd at hwork below le room ⊢
        cases nd with
        | bvar v hid =>
          simp only
          split
          · rename_i branch
            have eq : sh = false := by
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at branch
              exact branch.1.1
            subst sh
            simp only [factor, Bool.false_eq_true, ↓reduceIte] at hwork le
            apply Ready.finish
            apply ih true target prod 0 depth t k hp
            · simp only [factor, ↓reduceIte, Nat.mul_one]; intro h; specialize le h; omega
            · simp only [factor, ↓reduceIte, Nat.mul_one]
              exact ready.allow (by intro h; specialize hwork h; omega)
          · split
            · exact stop.record _ _ _ _ _ _
            · exact stop
        | opNode op kids w hid =>
          simp only
          split
          · apply Ready.finish
            refine stepKids_ready (w := unfolding nodes) (kids := kids)
              (c := factor (unfolding nodes) prod sh) ?_ ?_ _
            · intro e he x u j hu
              split
              · exact ih sh x e.2 _ lift u j (Nat.lt_trans (below e he) lt)
                  (fun h => Nat.le_trans (Nat.mul_le_mul_right _
                    (childMass_ge (unfolding nodes) kids e he)) (room h)) hu
              · exact hu.weaken (Nat.le_add_left _ _)
            · simp only [camKids] at hwork
              exact ready.allow (by intro h; specialize hwork h; omega)
          · exact stop

/-- Two occurrence searches, one instantiation, and at most one lifted
producer traversal per body occurrence. This bound is computed without
calling the checker or inspecting a work counter. -/
@[expose] def sufficient (nodes : Array AurmCamNode) (l : Nat) : Nat :=
  match (nodes[l]?).bind cutParts? with
  | none => 0
  | some (_, p, _, c) =>
    let w := unfolding nodes
    w c + (w c + (w c * (w p + 1)))

private theorem ready_init (n work : Nat) :
    (init n work).Ready P n work :=
  ⟨fun _ => rfl, fun _ => Nat.le_refl _, by simp only [Sized, init, Array.size_replicate, and_self]⟩

/-- Every read-back arena stays within its four fixed-size memo tables,
including truncations. An independent structural budget suffices for
non-truncation, even across repeated visits at different binder depths. -/
theorem betaRun_capacity (rb : Readback nodes ts) (bound least : Array Nat)
    (values hidden trusted : Array Bool) (work l r : Nat) :
    let s := (betaRun nodes bound least values hidden trusted work l r).2
    (sufficient nodes l ≤ work → s.spent = false) ∧ s.Sized nodes.size := by
  let P := sufficient nodes l ≤ work
  let post := fun s : BetaMemo => (P → s.spent = false) ∧ s.Sized nodes.size
  have done {s k} (ok : Ready s P nodes.size k) : post s := ⟨ok.1, ok.2.2⟩
  have start := ready_init (P := P) nodes.size work
  change post (betaRun nodes bound least values hidden trusted work l r).2
  unfold betaRun
  cases parts : (nodes[l]?).bind cutParts? with
  | none => exact done start
  | some args =>
    obtain ⟨pol,p,t,c⟩ := args
    obtain ⟨nd, hn, hc⟩ := Option.bind_eq_some_iff.mp parts
    obtain ⟨d₁,d₂,d₃,rfl⟩ := cutParts?_some hc
    obtain ⟨_, _, _, below⟩ := rb.node l _ hn
    have hl := (Array.getElem?_eq_some_iff.mp hn).1
    have hp := Nat.lt_trans (below (d₁,p) (.head _)) hl
    have body := Nat.lt_trans (below (d₃,c) (.tail _ (.tail _ (.head _)))) hl
    let w := unfolding nodes
    let cmp := w c * (w p + 1)
    have fits : P → w c + (w c + cmp) ≤ work := by
      intro h
      change sufficient nodes l ≤ work at h
      simp only [sufficient, parts] at h
      exact h
    have depth : P → w c ≤ work + 1 := by intro h; specialize fits h; omega
    simp only
    cases betaPolicy values hidden pol p t l r with
    | false => exact done start
    | true =>
      have h1 : (betaUse nodes bound least hidden work p c
          (init nodes.size work)).2.Ready P nodes.size (w c + cmp) := by
        unfold betaUse
        split
        · exact uses_ready rb bound least _ c _ _ _ _ body depth (start.allow fits)
        · exact (start.allow fits).weaken (Nat.le_add_left _ _)
      simp only
      revert h1
      cases betaUse nodes bound least hidden work p c (init nodes.size work) with
      | mk b u =>
        intro h1
        cases b with
        | false => exact done h1
        | true =>
          have h2 : (betaScalar nodes bound least trusted work p c u).2.Ready P nodes.size cmp := by
            unfold betaScalar
            split
            · exact h1.weaken (Nat.le_add_left _ _)
            · exact uses_ready rb bound least _ c _ _ _ _ body depth h1
          simp only
          revert h2
          cases betaScalar nodes bound least trusted work p c u with
          | mk flag v =>
            intro h2
            simp only
            cases v.spent
            case true => exact done h2
            simp only
            have hc : P → cmp ≤ work + 1 := by intro h; specialize fits h; omega
            have h3 := subst_ready rb bound least p hp (work+1) false r c 0 0 v 0 body hc h2
            revert h3
            cases substEq nodes bound least p (work+1) false r c 0 0 v with
            | mk yes z =>
              intro h3
              cases yes <;> exact done h3

theorem betaRun_entry_bound (rb : Readback nodes ts) (bound least : Array Nat)
    (values hidden trusted : Array Bool) (work l r : Nat) (fits : sufficient nodes l ≤ work) :
    let s := (betaRun nodes bound least values hidden trusted work l r).2
    s.spent = false ∧ (keys s.inst).length + (keys s.shift).length +
      (keys s.absent).length + (keys s.absentIn).length ≤ 4 * nodes.size := by
  have result := betaRun_capacity rb bound least values hidden trusted work l r
  exact ⟨result.1 fits, result.2.entries⟩
end BetaMemo

@[expose] def doubleAt (i : Nat) : AurmCamNode :=
  .opNode (.kernel (.Prim64 (.bin .add))) [(0, i), (0, i)] 1 false

/-- The even spine is the open expression. The odd spine replaces its
leaf by seven. Each parent shares its two child occurrences. -/
@[expose] def betaDiamondNodes : Array AurmCamNode :=
  #[.bvar 0 false, .opNode (.kernel (.Prim64 (.lit 7))) [] 1 false,
    doubleAt 0, doubleAt 1, doubleAt 2, doubleAt 3, doubleAt 4, doubleAt 5,
    doubleAt 6, doubleAt 7, doubleAt 8, doubleAt 9, doubleAt 10, doubleAt 11,
    doubleAt 12, doubleAt 13, doubleAt 14, doubleAt 15,
    .opNode (.kernel (.Cut .pos)) [(0, 1), (0, 1), (1, 16)] 1 false]

@[expose] def varyDepth (i : Nat) : AurmCamNode :=
  .opNode (.kernel (.Cocase [0,1,2,3])) [(0,i), (1,i), (2,i), (3,i)] 1 false

/-- The variable at index zero is replaced by itself or locally bound.
The other variable drops from eleven to ten at every reachable depth.
Consecutive visits at different depths overwrite a single memo slot. -/
@[expose] def betaDepthNodes : Array AurmCamNode :=
  #[.bvar 0 false, .bvar 11 false, .bvar 10 false,
    .opNode (.kernel (.Prim64 (.bin .add))) [(0,0), (0,1)] 1 false,
    .opNode (.kernel (.Prim64 (.bin .add))) [(0,0), (0,2)] 1 false,
    varyDepth 3, varyDepth 4, varyDepth 5, varyDepth 6, varyDepth 7, varyDepth 8,
    .opNode (.kernel (.Cut .pos)) [(0, 0), (0, 0), (1, 9)] 1 false]

/-- Both producers are public words and all nodes are public. -/
@[expose] def betaSharingRun (ns : Array AurmCamNode) (w : Nat) :=
  let bs := boundNodes ns
  betaRun ns bs (leastNodes ns bs) (valueNodes ns)
    (.replicate ns.size false) #[true,true] w (ns.size - 1) (ns.size - 2)

@[expose] def betaSharingCheck : Bool :=
  let dag := betaDiamondNodes
  let varied := betaDepthNodes
  let good := betaSharingRun dag (stepWork dag)
  let short := betaSharingRun varied (stepWork varied)
  let full := betaSharingRun varied 214
  (lowerTerms dag).isSome && (lowerTerms varied).isSome &&
    BetaMemo.unfolding dag 16 == 511 && stepWork dag == 232 &&
    good.1 == some false && !good.2.spent && good.2.calls == 18 &&
    stepWork varied == 188 && short.1.isNone && short.2.spent &&
    full.1 == some false && !full.2.spent && full.2.calls == 214

theorem beta_diamond :
    (∃ ts, Readback betaDiamondNodes ts) ∧
    stepWork betaDiamondNodes < BetaMemo.unfolding betaDiamondNodes 16 ∧
    let r := betaSharingRun betaDiamondNodes (stepWork betaDiamondNodes)
    r.1 = some false ∧ r.2.spent = false ∧ r.2.calls = 18 := by
  have h : (lowerTerms betaDiamondNodes).isSome = true := by decide +kernel
  obtain ⟨ts, hts⟩ := Option.isSome_iff_exists.mp h
  exact ⟨⟨ts, lowerTerms_readback hts⟩, by decide +kernel⟩

end Aurora.MicroKernel.AuroracMicro

end
