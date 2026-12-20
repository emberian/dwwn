module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.OpenHypergraph.Basic
public import Aurora.Exec.CatgradGraph


/-! # Typed CSR netlists and graded wire incidence

Use the same segmented rows as the executable Catgrad graph. The ordered
netlist view supports induction along the SSA schedule. Like the Dsig
hypergraph IR, its executable schedule check uses a bitmap of defined wires.
-/

-- Sparse wildcard matchers introduce choice into executable code.
set_option backward.match.sparseCases false

public section
namespace Aurora.Core.OpenHypergraph

open Aurora.Core Aurora.Core.Syntax
open Aurora.Exec.OpenHypergraph (packRows portRows portRows_pack)

variable {Sig : AlgSig}

/-- Preserve every row, including nullary operations and empty output lists. -/
@[expose] def toHg (net : HNet Sig) : HHg Sig :=
  let n := net.wires.length
  ⟨⟨⟨net.inputs.toArray, n⟩, ⟨net.outputs.toArray, n⟩,
     net.wires.toArray, (net.edges.map HEdge.op).toArray,
     packRows n (net.edges.map HEdge.srcs), packRows n (net.edges.map HEdge.tgts)⟩,
   net.padInputs.toArray⟩

@[expose] def joinRows (ops : List (HOp Sig)) (ss ts : List (List Nat)) : List (HEdge Sig) :=
  ops.zipWith (fun op p => ⟨op, p.1, p.2⟩) (ss.zip ts)

private theorem joinRows_map (es : List (HEdge Sig)) :
    joinRows (es.map HEdge.op) (es.map HEdge.srcs) (es.map HEdge.tgts) = es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [joinRows, List.map_cons, List.zip_cons_cons, List.zipWith_cons_cons] at *
    rw [ih]

/-- Read structurally canonical CSR data. Reject truncated rows, leftover
entries, missing operations and wrong codomains. Port bounds and typing
are checked separately, so even ill-graded netlists roundtrip. -/
@[expose] def ofHg (g : HHg Sig) : Option (HNet Sig) :=
  let c := g.core
  let n := c.w.size
  let ss := portRows c.hs
  let ts := portRows c.ht
  if c.s.target = n ∧ c.t.target = n ∧ ss.length = c.x.size ∧ ts.length = c.x.size ∧
      packRows n ss = c.hs ∧ packRows n ts = c.ht then
    some ⟨c.w.toList, joinRows c.x.toList ss ts, c.s.table.toList, g.padInputs.toList,
          c.t.table.toList⟩
  else none

@[simp] theorem ofHg_toHg (net : HNet Sig) : ofHg (toHg net) = some net := by
  simp [ofHg, toHg, portRows_pack, joinRows_map]

private theorem joinRows_parts (ops : List (HOp Sig)) (s t : List (List Nat))
    (hs : s.length = ops.length) (ht : t.length = ops.length) :
    (joinRows ops s t).map HEdge.op = ops ∧
    (joinRows ops s t).map HEdge.srcs = s ∧ (joinRows ops s t).map HEdge.tgts = t := by
  induction ops generalizing s t with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero hs
    obtain rfl := List.eq_nil_of_length_eq_zero ht
    exact ⟨rfl,rfl,rfl⟩
  | cons op ops ih =>
    cases s with
    | nil => contradiction
    | cons a ss =>
      cases t with
      | nil => contradiction
      | cons b ts =>
        obtain ⟨u,v,w⟩ := ih ss ts (Nat.succ.inj hs) (Nat.succ.inj ht)
        simp only [joinRows, List.zip_cons_cons, List.zipWith_cons_cons, List.map_cons] at *
        rw [u,v,w]
        exact ⟨rfl, rfl, rfl⟩

theorem toHg_ofHg {g : HHg Sig} {net : HNet Sig} (ok : ofHg g = some net) : toHg net = g := by
  simp only [ofHg] at ok
  split at ok
  · next h =>
      obtain ⟨hs, ht, ls, lt, ps, pt⟩ := h
      cases ok
      obtain ⟨a,b,c⟩ := joinRows_parts g.core.x.toList (portRows g.core.hs) (portRows g.core.ht)
        (by simpa using ls) (by simpa using lt)
      simp only [toHg, a, b, c, Array.toArray_toList, Array.length_toList, ps, pt]
      have sEq : (⟨g.core.s.table,g.core.w.size⟩ : FiniteFunction) = g.core.s := by rw [← hs]
      have tEq : (⟨g.core.t.table,g.core.w.size⟩ : FiniteFunction) = g.core.t := by rw [← ht]
      rw [sEq, tEq]
  · contradiction

/-- SSA data dependencies in source order. -/
@[expose] def orderedFrom : List (HEdge Sig) → List Nat → Bool
  | [], _ => true
  | ed :: es, d =>
    ed.srcs.all (· ∈ d) && ed.tgts.all (· ∉ d) && decide ed.tgts.Nodup &&
    orderedFrom es (ed.tgts ++ d)

/-- The wires available on leaving the schedule. -/
@[expose] def definedAfter : List (HEdge Sig) → List Nat → List Nat
  | [], d => d
  | ed :: es, d => definedAfter es (ed.tgts ++ d)

/-- Mark each index, failing at the first duplicate or out-of-range entry. -/
def markFresh : List Nat → Array Bool → Option (Array Bool)
  | [], a => some a
  | w :: ws, a =>
    if a[w]? == some false then markFresh ws (a.modify w (fun _ => true))
    else none

private def Marks (a : Array Bool) (d : List Nat) : Prop :=
  ∀ w b, a[w]? = some b → (b = true ↔ w ∈ d)

private theorem marks_empty (n : Nat) : Marks (Array.replicate n false) [] := by
  intro w b get
  rw [Array.getElem?_replicate] at get
  split at get
  · cases get
    simp
  · contradiction

private theorem markFresh_spec {ws d : List Nat} {a b : Array Bool} (ma : Marks a d)
    (ok : markFresh ws a = some b) :
    ws.Nodup ∧ (∀ i ∈ ws, i ∉ d) ∧ Marks b (ws ++ d) := by
  induction ws generalizing d a with
  | nil =>
    cases ok
    exact ⟨List.nodup_nil, by simp, ma⟩
  | cons w ws ih =>
    rw [markFresh] at ok
    split at ok
    · next fresh =>
      have hw := ma w false (beq_iff_eq.mp fresh)
      have hm : Marks (a.modify w (fun _ => true)) (w :: d) := by
        intro i v get
        rw [Array.getElem?_modify] at get
        by_cases h : w = i
        · subst i
          simp only [ite_true, beq_iff_eq.mp fresh, Option.map_some, Option.some.injEq] at get
          simp [← get]
        · rw [ite_eq_right h] at get
          simpa [Ne.symm h] using ma i v get
      obtain ⟨nd, disj, mb⟩ := ih hm ok
      refine ⟨List.nodup_cons.mpr ⟨fun h => disj _ h List.mem_cons_self, nd⟩, ?_, ?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact fun x => Bool.false_ne_true (hw.mpr x)
        · exact fun x => disj _ hi (List.mem_cons_of_mem _ x)
      · intro i v get
        rw [mb i v get]
        simp [or_left_comm]
    · contradiction

private theorem marked_inputs : Marks #[true,false,true] [0,2] :=
  (markFresh_spec (ws := [0,2]) (b := #[true,false,true]) (marks_empty 3) rfl).2.2

/-- Thread a bitmap of definitions through the schedule, testing reads
before writing fresh targets. -/
def checkSchedule (out : List Nat) : List (HEdge Sig) → Array Bool → Bool
  | [], a => out.all fun w => a[w]? == some true
  | ed :: es, a =>
    ed.srcs.all (fun w => a[w]? == some true) &&
    match markFresh ed.tgts a with
    | none => false
    | some b => checkSchedule out es b

private theorem checkSchedule_spec {out d : List Nat} {es : List (HEdge Sig)} {a : Array Bool}
    (ma : Marks a d) (ok : checkSchedule out es a = true) :
    orderedFrom es d = true ∧ ∀ w ∈ out, w ∈ definedAfter es d := by
  induction es generalizing d a with
  | nil =>
    simp only [checkSchedule, List.all_eq_true, beq_iff_eq] at ok
    exact ⟨rfl, fun w hw => (ma w true (ok w hw)).mp rfl⟩
  | cons ed es ih =>
    simp only [checkSchedule, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ok
    obtain ⟨src, ok⟩ := ok
    split at ok
    · contradiction
    · next b hit =>
      obtain ⟨nd, disj, mb⟩ := markFresh_spec ma hit
      obtain ⟨ord, ends⟩ := ih mb ok
      simp only [orderedFrom, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨fun w hw => (ma w true (src w hw)).mp rfl, disj⟩, nd⟩, ord⟩, ends⟩

/-- A read is a linear borrow. Repeated reads demand a shared supply.
An output is also a read, so an edge cannot spend a pad and export it. -/
@[expose] def readPorts (net : HNet Sig) : List Nat :=
  net.edges.flatMap HEdge.srcs ++ net.outputs

@[expose] def demands (net : HNet Sig) : Array FIPGrade :=
  (readPorts net).foldl (fun a w => a.modify w (fun d => d.add .lin))
    (Array.replicate net.wires.length .zero)

private def readsGrade : Nat → FIPGrade
  | 0 => .zero
  | k+1 => FIPGrade.add .lin (readsGrade k)

private theorem demands_aux (w : Nat) (ws : List Nat) (a : Array FIPGrade) (g : FIPGrade)
    (hw : a[w]? = some g) :
    (ws.foldl (fun a i => a.modify i (fun d => d.add .lin)) a)[w]? =
      some (g.add (readsGrade (ws.count w))) := by
  induction ws generalizing a g with
  | nil => simp [readsGrade, hw]
  | cons i ws ih =>
    rw [List.foldl_cons]
    by_cases hi : i = w
    · subst i
      rw [List.count_cons_self, readsGrade, ← FIPGrade.add_assoc]
      apply ih
      simp [Array.getElem?_modify, hw]
    · rw [List.count_cons_of_ne hi]
      apply ih
      simp [Array.getElem?_modify, hi, hw]

theorem demands_single_read {net : HNet Sig} {w : Nat}
    (hw : w < net.wires.length) (one : (demands net)[w]? = some .lin) :
    (readPorts net).count w = 1 := by
  have h := demands_aux w (readPorts net) (Array.replicate net.wires.length .zero) .zero
    (by simp [hw])
  rw [demands, h, FIPGrade.add_zero_left, Option.some.injEq] at one
  generalize (readPorts net).count w = k at one ⊢
  cases k with
  | zero => contradiction
  | succ k =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [readsGrade, readsGrade] at one
      generalize readsGrade k = d at one
      cases d <;> contradiction

/-- Return exactly the second source of a well-shaped blind commitment. -/
def padPort (e : HEdge Sig) : Option Nat :=
  match e.op, e.srcs with
  | .blindCommit .., [_,w] => some w
  | _, _ => none

def padOk (wires : Array (WireDecl Sig)) (pads : Array Bool)
    (ds : Array FIPGrade) (e : HEdge Sig) : Bool :=
  match e.op with
  | .blindCommit r _ _ _ =>
    match e.srcs with
    | [_,w] => pads[w]? == some true &&
        decide (wires[w]? = some ⟨.alg r, .linExact, .hid⟩) &&
        decide (ds[w]? = some .lin)
    | _ => false
  | _ => true

/-- Inputs are distinct SSA definitions. Multiple reads are legal only
when supplied by the wire's declared grade. Every declared pad must be
an actual input used by a blind commitment. -/
def checkNet (net : HNet Sig) : Bool :=
  let wires := net.wires.toArray
  let ds := demands net
  let blank := Array.replicate wires.size false
  match markFresh net.inputs blank, markFresh net.padInputs blank,
      markFresh (net.edges.filterMap padPort) blank with
  | some inputs, some pads, some used =>
    checkSchedule net.outputs net.edges inputs &&
    net.padInputs.all (fun w => inputs[w]? == some true && used[w]? == some true) &&
    net.edges.all (padOk wires pads ds) &&
    (List.range wires.size).all (fun i =>
      let d := ds.getD i .bot
      match wires[i]? with
      | some decl => decide (d ≠ .bot ∧ FIPGrade.SubFIP d decl.grade)
      | none => false)
  | _, _, _ => false

@[expose] def wfGraded (g : HHg Sig) : Bool :=
  Aurora.Exec.OpenHypergraph.hgValid g.core &&
  match ofHg g with
  | some net => checkNet net
  | none => false

theorem wfGraded_checkNet {net : HNet Sig} (h : wfGraded (toHg net) = true) :
    checkNet net = true := by
  simp only [wfGraded, ofHg_toHg, Bool.and_eq_true] at h
  exact h.2

theorem wfGraded_ordered {net : HNet Sig} (h : wfGraded (toHg net) = true) :
    net.inputs.Nodup ∧ orderedFrom net.edges net.inputs = true ∧
      ∀ w ∈ net.outputs, w ∈ definedAfter net.edges net.inputs := by
  have ok := wfGraded_checkNet h
  simp only [checkNet] at ok
  split at ok
  · next inputs pads used hi hp hu =>
    have mi := markFresh_spec (marks_empty _) hi
    simp only [Bool.and_eq_true, List.append_nil] at ok mi
    exact ⟨mi.1, checkSchedule_spec mi.2.2 ok.1.1.1⟩
  · contradiction

/-- Every declared wire meets the demand of all its consumer ports. -/
theorem wfGraded_supply {net : HNet Sig} (h : wfGraded (toHg net) = true)
    (w : Nat) (hw : w < net.wires.length) :
    let d := (demands net).getD w .bot
    d ≠ .bot ∧ FIPGrade.SubFIP d net.wires[w].grade := by
  have ok := wfGraded_checkNet h
  simp only [checkNet] at ok
  split at ok
  · simp only [Bool.and_eq_true, List.all_eq_true, List.size_toArray, List.mem_range] at ok
    simpa [hw] using ok.2 w hw
  · contradiction

private theorem wfGraded_pads {net : HNet Sig} (h : wfGraded (toHg net) = true) :
    net.padInputs.Nodup ∧ ∃ a, Marks a net.padInputs ∧
      ∀ e ∈ net.edges, padOk net.wires.toArray a (demands net) e = true := by
  have ok := wfGraded_checkNet h
  simp only [checkNet] at ok
  split at ok
  · next inputs pads used hi hp hu =>
    have mp := markFresh_spec (marks_empty _) hp
    simp only [Bool.and_eq_true, List.all_eq_true, List.append_nil] at ok mp
    exact ⟨mp.1, pads, mp.2.2, ok.1.2⟩
  · contradiction

/-- In addition to the spine signature, count every occurrence of the
pad wire, including duplicate sources in one row and output incidence. -/
theorem blindPads_count (net : HNet Sig) (h : wfGraded (toHg net) = true) :
    net.padInputs.Nodup ∧
    ∀ e ∈ net.edges, ∀ r holder tag ph,
      e.op = .blindCommit r holder tag ph →
      ∃ msgW padW, e.srcs = [msgW, padW] ∧ padW ∈ net.padInputs ∧
      net.wires[padW]? = some ⟨.alg r, .linExact, .hid⟩ ∧
      (readPorts net).count padW = 1 := by
  obtain ⟨nd, pads, mp, allPads⟩ := wfGraded_pads h
  refine ⟨nd, ?_⟩
  intro e he r holder tag ph hop
  have hp := allPads e he
  simp only [padOk, hop] at hp
  split at hp
  · next msgW padW shape =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.getElem?_toArray, decide_eq_true_eq] at hp
      obtain ⟨hw,_⟩ := List.getElem?_eq_some_iff.mp hp.1.2
      exact ⟨msgW, padW, shape, (mp padW true hp.1.1).mp rfl, hp.1.2, demands_single_read hw hp.2⟩
  · contradiction

theorem blindPads_linExact_once (net : HNet Sig) (h : wfGraded (toHg net) = true) :
    net.padInputs.Nodup ∧
    ∀ e ∈ net.edges, ∀ r holder tag ph msgW padW,
      e.op = .blindCommit r holder tag ph → e.srcs = [msgW, padW] →
      padW ∈ net.padInputs ∧
      net.wires[padW]? = some ⟨.alg r, .linExact, .hid⟩ := by
  obtain ⟨nd, each⟩ := blindPads_count net h
  refine ⟨nd, ?_⟩
  intro e he r holder tag ph msgW padW hop hsrc
  obtain ⟨m, p, eq, mem, wire, _⟩ := each e he r holder tag ph hop
  cases eq.symm.trans hsrc
  exact ⟨mem, wire⟩

/-! ## Stable residual allocation

The mask and slope list may name wires in arbitrary order. The bucket
table scales with the number of requests, even if an unvalidated wire
number is very large. We compare full wire indices inside each bucket.
-/

@[expose] def dedupGo : List Nat → Array (List Nat) → List Nat → Array (List Nat) × List Nat
  | [], slots, acc => (slots, acc)
  | w :: ws, slots, acc =>
    let k := w % slots.size
    if (slots.getD k []).contains w then dedupGo ws slots acc
    else dedupGo ws (slots.modify k (w :: ·)) (w :: acc)

private theorem dedupGo_spec (xs : List Nat) (a : Array (List Nat)) (acc : List Nat)
    (pos : 0 < a.size) (nd : acc.Nodup)
    (seen : ∀ w, w ∈ a.getD (w % a.size) [] ↔ w ∈ acc) :
    let (slots, ids) := dedupGo xs a acc
    ids.Nodup ∧ (∀ w, w ∈ ids ↔ w ∈ xs ∨ w ∈ acc) ∧
      (∀ w, w ∈ slots.getD (w % slots.size) [] ↔ w ∈ ids) := by
  induction xs generalizing a acc with
  | nil => exact ⟨nd, by simp, seen⟩
  | cons i xs ih =>
    simp only [dedupGo, List.contains_iff_mem, seen]
    split
    · next hi =>
      obtain ⟨nd', mem, lookup⟩ := ih a acc pos nd seen
      refine ⟨nd', fun w => ?_, lookup⟩
      rw [mem, List.mem_cons]
      by_cases eq : w = i
      · simp [eq, hi]
      · simp [eq]
    · next fresh =>
      have inv : ∀ w, w ∈ (a.modify (i % a.size) (i :: ·)).getD
          (w % (a.modify (i % a.size) (i :: ·)).size) [] ↔ w ∈ i :: acc := by
        intro w
        have hw := seen w
        simp only [Array.size_modify, Array.getD_eq_getD_getElem?, Array.getElem?_modify,
          getElem?_pos a (w % a.size) (Nat.mod_lt w pos), Option.getD_some] at hw ⊢
        split
        · simp [hw]
        · next ne =>
          have h : w ≠ i := fun eq => ne (by rw [eq])
          simp [hw, h]
      obtain ⟨nd', mem, lookup⟩ := ih _ _ (by simpa using pos) (List.nodup_cons.mpr ⟨fresh, nd⟩) inv
      refine ⟨nd', fun w => ?_, lookup⟩
      rw [mem]
      simp [or_left_comm, or_assoc]

@[expose] def dedup (ws : List Nat) : List Nat :=
  (dedupGo ws (Array.replicate (ws.length+1) []) []).2.reverse

@[expose] def markSlots (ws : List Nat) : Array (List Nat) :=
  (dedupGo ws (Array.replicate (ws.length+1) []) []).1

@[expose] def hasSlot (slots : Array (List Nat)) (w : Nat) : Bool :=
  (slots.getD (w % slots.size) []).contains w

private theorem dedup_spec (ws : List Nat) :
    let (slots, ids) := dedupGo ws (Array.replicate (ws.length+1) []) []
    ids.Nodup ∧ (∀ w, w ∈ ids ↔ w ∈ ws ∨ w ∈ ([] : List Nat)) ∧
      (∀ w, w ∈ slots.getD (w % slots.size) [] ↔ w ∈ ids) :=
  dedupGo_spec ws (Array.replicate (ws.length+1) []) []
    (by simp) List.nodup_nil (by
      intro w
      simp [Array.getD_eq_getD_getElem?, Nat.mod_lt w (Nat.zero_lt_succ ws.length)])

theorem dedup_nd (ws : List Nat) : (dedup ws).Nodup :=
  (List.reverse_perm _).symm.nodup (dedup_spec ws).1

@[simp] theorem mem_dedup (w : Nat) (ws : List Nat) : w ∈ dedup ws ↔ w ∈ ws := by
  simpa [dedup] using (dedup_spec ws).2.1 w

@[simp] theorem hasSlot_markSlots (ws : List Nat) (w : Nat) :
    hasSlot (markSlots ws) w = true ↔ w ∈ ws := by
  rw [hasSlot, List.contains_iff_mem]
  exact ((dedup_spec ws).2.2 w).trans (by simpa using (dedup_spec ws).2.1 w)

@[simp] theorem dedup_nil : dedup [] = [] := rfl

end Aurora.Core.OpenHypergraph
end
