module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.OpenHypergraph.Adjoint

/-! # Modal calls on the graded hypergraph

One scratch slot per wire above the caller watermark. Read all source values of
an edge before issuing any writes, including for overlapping sources and targets.
Return appends just the ordered result ports to the persistent arena. Resetting
the pointer retains capacity. Array.shrink describes the visible prefix in
theorems only (Lean's physical shrink loops over the discarded suffix).
-/

public section
namespace Aurora.Core.HypergraphStackEval
open Aurora.Core.Syntax Aurora.Core.OpenHypergraph
set_option autoImplicit false
set_option backward.match.sparseCases false

variable {Sig : AlgSig} {R : Type}

/-- Exact tickets, missing wires and all other nonpersistent ports fail this check. -/
@[expose] def persistent (wires : Array (WireDecl Sig)) (i : Nat) : Prop :=
  (wires[i]?).map WireDecl.grade = some .omega

instance (wires : Array (WireDecl Sig)) (i : Nat) : Decidable (persistent wires i) := by
  unfold persistent
  infer_instance

/-- No implicit pad arguments. Internal scratch wires can have stricter grades. -/
structure BoxedSubNet (Sig : AlgSig) where
  net : HNet Sig
  pads : net.padInputs = []
  ports : ∀ i ∈ net.inputs ++ net.outputs, persistent net.wires.toArray i
  bounded : ∀ e ∈ net.edges, ∀ p ∈ (rows e).getD [], p.1 < net.wires.length

@[expose] def box? (net : HNet Sig) : Option (BoxedSubNet Sig) :=
  let ws := net.wires.toArray
  let width := net.wires.length
  if h : net.padInputs = [] ∧ (∀ i ∈ net.inputs ++ net.outputs, persistent ws i) ∧
      (∀ e ∈ net.edges, ∀ p ∈ (rows e).getD [], p.1 < width) then
    some ⟨net, h.1, h.2.1, h.2.2⟩
  else none

theorem box?_net {net : HNet Sig} {box : BoxedSubNet Sig} (ok : box? net = some box) :
    box.net = net := by
  simp only [box?] at ok
  split at ok
  · cases ok; rfl
  · contradiction

theorem reject_linear_port (net : HNet Sig) (i : Nat) (hi : i ∈ net.inputs ++ net.outputs)
    (bad : (net.wires.toArray[i]?).map WireDecl.grade = some .linExact) : box? net = none := by
  simp only [box?]
  split
  · rename_i ok
    have h := ok.2.1 i hi
    unfold persistent at h
    rw [bad] at h
    contradiction
  · rfl

/-- Physical storage may be larger than the live stack after a call. -/
structure State (R : Type) where
  storage : Array R
  sp : Nat
  arena : Array R

@[expose] def State.base (st : State R) : Nat := min st.sp st.storage.size
@[expose] def State.stack (st : State R) : Array R := st.storage.shrink st.base

variable (r : Sig.Regime) (b n : Nat)

/-- Do not expose stale slots in a reused, larger buffer. -/
@[expose] def readSlot (a : Array (Sig.Carrier r)) : RegimeAssign Sig r :=
  fun i => if i < n then a.getD (b+i) (Sig.ring r).zero else (Sig.ring r).zero

@[expose] def clear : Nat → Array (Sig.Carrier r) → Array (Sig.Carrier r)
  | 0, a => a
  | k+1, a => clear k (a.setIfInBounds (b+k) (Sig.ring r).zero)

/-- Reuse the high-water space, growing only by the missing amount. -/
@[expose] def reserve (a : Array (Sig.Carrier r)) : Array (Sig.Carrier r) :=
  clear r b n (a ++ Array.replicate (b+n-a.size) (Sig.ring r).zero)

/-- Fold paired inputs from the right to preserve the order of additions on
aliased wires. The library fold runs iteratively even for wide boundaries. -/
@[expose] def load (a : Array (Sig.Carrier r)) (ports : List Nat) (xs : List (Sig.Carrier r)) :
    Array (Sig.Carrier r) :=
  (ports.zip xs).foldr (fun p tail =>
    let z := (Sig.ring r).add (readSlot r b n tail p.1) p.2
    tail.setIfInBounds (b+p.1) z) a

@[expose] def rowValues (v : RegimeAssign Sig r) (p : Nat × List (Monomial Sig)) :
    Nat × Sig.Carrier r :=
  let C := Sig.ring r
  (p.1, p.2.foldr (fun m acc => C.add (m.value r v) acc) C.zero)

@[expose] def issue (a : Array (Sig.Carrier r)) (e : HEdge Sig) :
    Option (Array (Sig.Carrier r)) := do
  let rs ← rows e
  let writes := rs.map (rowValues r (readSlot r b n a))
  return writes.foldl (fun s p => s.setIfInBounds (b+p.1) p.2) a

@[expose] def runFrame (box : BoxedSubNet Sig) (x : List (Sig.Carrier r))
    (st : State (Sig.Carrier r)) : Option (Array (Sig.Carrier r)) :=
  let sp₀ := st.base
  let width := box.net.wires.length
  if x.length = box.net.inputs.length then
    box.net.edges.foldlM (issue r sp₀ width)
      (load r sp₀ width (reserve r sp₀ width st.storage) box.net.inputs x)
  else none

@[expose] def evalBoxedSubNet (box : BoxedSubNet Sig) (x : List (Sig.Carrier r))
    (st : State (Sig.Carrier r)) : Option (State (Sig.Carrier r)) :=
  let sp₀ := st.base
  (runFrame r box x st).map fun a =>
    let y := box.net.outputs.map (readSlot r sp₀ box.net.wires.length a)
    ⟨a, sp₀, st.arena ++ y.toArray⟩

private structure Frame (caller : Array (Sig.Carrier r)) (a : Array (Sig.Carrier r))
    (v : RegimeAssign Sig r) : Prop where
  size : a.size = max caller.size (b+n)
  saved : ∀ j, j < b → a[j]? = caller[j]?
  values : readSlot r b n a = v

private theorem clear_spec (a : Array (Sig.Carrier r)) (h : b+n ≤ a.size) :
    (clear r b n a).size = a.size ∧
    (∀ j, j < b → (clear r b n a)[j]? = a[j]?) ∧
    (∀ i, i < n → (clear r b n a)[b+i]? = some (Sig.ring r).zero) ∧
    (∀ j, b+n ≤ j → (clear r b n a)[j]? = a[j]?) := by
  induction n generalizing a with
  | zero => simp [clear]
  | succ k ih =>
    rw [clear]
    have hk : b+k < a.size := by omega
    obtain ⟨sz, left, mid, right⟩ :=
      ih (a.setIfInBounds (b+k) (Sig.ring r).zero) (by simp; omega)
    refine ⟨sz.trans (by simp), ?_, ?_, ?_⟩
    · intro j hj
      exact (left j hj).trans (Array.getElem?_setIfInBounds_ne (by omega))
    · intro i hi
      by_cases eq : i = k
      · subst i
        exact (right _ (Nat.le_refl _)).trans (Array.getElem?_setIfInBounds_self_of_lt hk)
      · exact mid i (by omega)
    · intro j hj
      exact (right j (by omega)).trans (Array.getElem?_setIfInBounds_ne (by omega))

private theorem reserve_spec (a : Array (Sig.Carrier r)) (hb : b ≤ a.size) :
    Frame r b n a (reserve r b n a) (fun _ => (Sig.ring r).zero) := by
  unfold reserve
  have room : b+n ≤ (a ++ Array.replicate (b+n-a.size) (Sig.ring r).zero).size := by
    simp; omega
  obtain ⟨sz, left, mid, _⟩ := clear_spec r b n _ room
  refine ⟨by rw [sz, Array.size_append, Array.size_replicate]; omega, fun j hj => (left j hj).trans
    (Array.getElem?_append_left (by omega)), ?_⟩
  funext i
  by_cases hi : i < n
  · simp [readSlot, hi, mid i hi]
  · simp [readSlot, hi]

variable {r b n} {caller a : Array (Sig.Carrier r)} {v : RegimeAssign Sig r}

private theorem Frame.room (h : Frame r b n caller a v) : b+n ≤ a.size :=
  h.size.symm ▸ Nat.le_max_right _ _

private theorem Frame.write (h : Frame r b n caller a v) {i : Nat} (hi : i < n)
    (x : Sig.Carrier r) : Frame r b n caller (a.setIfInBounds (b+i) x)
      (fun j => if j = i then x else v j) := by
  refine ⟨by simpa using h.size, fun j hj =>
    (Array.getElem?_setIfInBounds_ne (by omega)).trans (h.saved j hj), ?_⟩
  funext j
  rw [← h.values]
  by_cases eq : j = i
  · subst j
    have lt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi b) h.room
    simp [readSlot, hi, lt]
  · have ne : b+i ≠ b+j := by omega
    simp only [readSlot, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne ne, ite_eq_right eq]

/-- Exercise a write over a live caller and stale scratch slot. -/
private theorem frame_witness :
    Frame (Sig := stdAlgSig) .intRing 1 1 #[(13 : Int), (7 : Int)]
      ((reserve (Sig := stdAlgSig) .intRing 1 1 #[(13 : Int), (7 : Int)]).setIfInBounds 1 (9 : Int))
      (fun i => if i = 0 then (9 : Int) else (stdAlgSig.ring .intRing).zero) :=
  (reserve_spec (Sig := stdAlgSig) .intRing 1 1 #[(13 : Int), (7 : Int)] (by decide)).write
    (i := 0) (by decide) (9 : Int)

private theorem load_spec (h : Frame r b n caller a (fun _ => (Sig.ring r).zero))
    (is : List Nat) (xs : List (Sig.Carrier r)) (ok : ∀ i ∈ is, i < n) :
    Frame r b n caller (load r b n a is xs) (scatter (Sig.ring r) is xs) := by
  induction is generalizing xs with
  | nil => cases xs <;> exact h
  | cons i is ih =>
    cases xs with
    | nil => exact h
    | cons x xs =>
      have ht := ih xs fun j hj => ok j (List.mem_cons_of_mem _ hj)
      change Frame r b n caller
        ((load r b n a is xs).setIfInBounds (b+i)
          ((Sig.ring r).add (readSlot r b n (load r b n a is xs) i) x))
        (scatter (Sig.ring r) (i :: is) (x :: xs))
      rw [ht.values]
      have hs : scatter (Sig.ring r) (i :: is) (x :: xs) =
          fun j => if j = i then (Sig.ring r).add (scatter (Sig.ring r) is xs i) x
            else scatter (Sig.ring r) is xs j := by
        funext j
        rw [scatter]
        by_cases eq : j = i <;> simp [eq]
      rw [hs]
      exact ht.write (ok i (by simp)) _

private theorem writes_spec (h : Frame r b n caller a v) (old : RegimeAssign Sig r)
    (rs : List (Nat × List (Monomial Sig))) (ok : ∀ p ∈ rs, p.1 < n) :
    Frame r b n caller
      ((rs.map (rowValues r old)).foldl (fun s p => s.setIfInBounds (b+p.1) p.2) a)
      (rs.foldl (fun u p i => if i = p.1 then (rowValues r old p).2 else u i) v) := by
  induction rs generalizing a v with
  | nil => exact h
  | cons p ps ih =>
    exact ih (h.write (ok p (by simp)) (rowValues r old p).2)
      (fun q hq => ok q (List.mem_cons_of_mem _ hq))

private theorem issue_spec (h : Frame r b n caller a v) (e : HEdge Sig)
    (ok : ∀ p ∈ (rows e).getD [], p.1 < n) :
    Option.Rel (Frame r b n caller) (issue r b n a e) (step r v e) := by
  unfold issue step
  cases hr : rows e with
  | none => exact .none
  | some rs =>
    rw [hr] at ok
    rw [h.values]
    exact .some (writes_spec h v rs ok)

private theorem run_spec (h : Frame r b n caller a v) (es : List (HEdge Sig))
    (ok : ∀ e ∈ es, ∀ p ∈ (rows e).getD [], p.1 < n) :
    Option.Rel (Frame r b n caller) (es.foldlM (issue r b n) a) (es.foldlM (step r) v) := by
  induction es generalizing a v with
  | nil => exact .some h
  | cons e es ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    have sim := issue_spec h e (ok e (by simp))
    generalize issue r b n a e = s at sim ⊢
    generalize step r v e = t at sim ⊢
    cases sim with
    | none => exact .none
    | some h' => exact ih h' fun f hf => ok f (List.mem_cons_of_mem _ hf)

private theorem read_result {s : Option (Array (Sig.Carrier r))} {t : Option (RegimeAssign Sig r)}
    (h : Option.Rel (Frame r b n caller) s t) :
    t = s.map (readSlot r b n) := by
  cases h with
  | none => rfl
  | some f => simp only [Option.map_some, f.values]

variable (r) (box : BoxedSubNet Sig) (x : List (Sig.Carrier r)) (st : State (Sig.Carrier r))

private theorem simulation :
    Option.Rel (Frame r st.base box.net.wires.length st.storage)
      (runFrame r box x st) (evalRegime r box.net x) := by
  simp only [runFrame, evalRegime]
  split
  · refine run_spec (load_spec (reserve_spec _ _ _ _ (Nat.min_le_right _ _)) _ _ ?_) _ box.bounded
    intro i hi
    have hh := box.ports i (List.mem_append_left _ hi)
    unfold persistent at hh
    obtain ⟨_, hw, _⟩ := Option.map_eq_some_iff.mp hh
    simpa only [List.size_toArray] using (Array.getElem?_eq_some_iff.mp hw).choose
  · exact .none

/-- Equality includes failure, result order and multiplicity, and all prior arena values. -/
theorem evalBoxedSubNet_eq_evalRegime :
    (evalBoxedSubNet r box x st).map State.arena =
    (evalRegime r box.net x).map fun v => st.arena ++ (box.net.outputs.map v).toArray := by
  unfold evalBoxedSubNet
  have sim := simulation r box x st
  generalize runFrame r box x st = s at sim ⊢
  generalize evalRegime r box.net x = t at sim ⊢
  cases sim with
  | none => rfl
  | some h => simp only [Option.map_some, h.values]

/-- The reserved slots are reused. Repetition at the same depth never increases
storage past the largest frame seen so far. -/
theorem evalBoxedSubNet_high_water {st' : State (Sig.Carrier r)}
    (run : evalBoxedSubNet r box x st = some st') :
    st'.storage.size = max st.storage.size (st.base + box.net.wires.length) := by
  obtain ⟨buf, hb, rfl⟩ := Option.map_eq_some_iff.mp run
  have sim := simulation r box x st
  rw [hb] at sim
  generalize evalRegime r box.net x = t at sim
  cases sim with
  | some h => exact h.size

/-- The active stack is exactly the entry stack, even when storage was reused. -/
theorem evalBoxedSubNet_restores_caller_stack {st' : State (Sig.Carrier r)}
    (run : evalBoxedSubNet r box x st = some st') :
    let sp₀ := st.base
    st'.sp = sp₀ ∧ st'.stack = st.stack ∧ st'.stack.shrink sp₀ = st.stack := by
  obtain ⟨buf, hb, rfl⟩ := Option.map_eq_some_iff.mp run
  have sim := simulation r box x st
  rw [hb] at sim
  generalize evalRegime r box.net x = t at sim
  cases sim with
  | some h =>
    have h₀ : st.base ≤ st.storage.size := Nat.min_le_right _ _
    have h₁ : st.base ≤ buf.size := Nat.le_trans (Nat.le_add_right _ _) h.room
    have eq : buf.shrink st.base = st.stack := by
      apply Array.ext_getElem?
      intro i
      simp only [State.stack, Array.shrink_eq_take, Array.take_eq_extract,
        Array.getElem?_extract, Nat.sub_zero, Nat.zero_add, Nat.min_eq_left h₀, Nat.min_eq_left h₁]
      split
      · exact h.saved i (by assumption)
      · rfl
    refine ⟨rfl, ?_, ?_⟩
    · exact (show buf.shrink (min st.base buf.size) = st.stack by rw [Nat.min_eq_left h₁, eq])
    · change (buf.shrink (min st.base buf.size)).shrink st.base = st.stack
      rw [Nat.min_eq_left h₁, eq]
      apply Array.toList_inj.mp
      simp only [State.stack, Array.toList_shrink, List.take_take, Nat.min_self]

end Aurora.Core.HypergraphStackEval

namespace Aurora.Core.OpenHypergraph
open Aurora.Core.Syntax Aurora.Core.HypergraphStackEval

/-- Reserve one slot per declared wire. The input scatter and all edge writes
must fit, while untouched sources outside the frame still read as zero.
An unbounded write keeps the original semantics without allocating up to
an arbitrary wire identifier. -/
@[expose] def evalRegimeArray {Sig : AlgSig} (r : Sig.Regime) (net : HNet Sig)
    (x : List (Sig.Carrier r)) : Option (RegimeAssign Sig r) :=
  if x.length = net.inputs.length then
    let n := net.wires.length
    if net.inputs.all (· < n) && net.edges.all (fun e => e.tgts.all (· < n)) then
      let a := load r 0 n (Array.replicate n (Sig.ring r).zero) net.inputs x
      (net.edges.foldlM (issue r 0 n) a).map (readSlot r 0 n)
    else net.edges.foldlM (step r) (scatter (Sig.ring r) net.inputs x)
  else none

/-- Equality of the complete optional assignment, including malformed shapes,
overlapping ports and repeated targets. -/
@[csimp] theorem evalRegime_csimp : @evalRegime = @evalRegimeArray := by
  funext S r net x
  simp only [evalRegime, evalRegimeArray]
  split
  · split
    · rename_i ok
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
      have fresh : Frame r 0 net.wires.length #[] (Array.replicate net.wires.length (S.ring r).zero)
          (fun _ => (S.ring r).zero) := by
        refine ⟨by simp, by simp, ?_⟩
        funext i
        by_cases hi : i < net.wires.length <;>
          simp only [readSlot, hi, ↓reduceIte, Nat.zero_add, Array.getD_eq_getD_getElem?,
            Array.getElem?_replicate, Option.getD_some]
      refine read_result (run_spec (load_spec fresh net.inputs x ok.1) net.edges ?_)
      intro e he p hp
      cases hr : rows e with
      | none => simp [hr] at hp
      | some rs =>
        rw [hr] at hp
        exact ok.2 e he p.1 (rows_targets e rs hr p hp)
    · rfl
  · rfl

end Aurora.Core.OpenHypergraph
end
