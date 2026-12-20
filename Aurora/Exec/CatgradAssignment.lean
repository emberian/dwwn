module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.OpenHypergraphCsrInterface

set_option autoImplicit false

public section

namespace Aurora.Exec.OpenHypergraph

variable {A R : Type}

namespace Assignment

/-- Fresh, bounded writes. Both lists must end together, even for nullary gates. -/
@[expose] def put : Array (Option R) → List Nat → List R → Option (Array (Option R))
  | s, [], [] => some s
  | _, [], _ :: _ => none
  | _, _ :: _, [] => none
  | s, w :: ws, x :: xs =>
    if h : w < s.size then
      if s[w].isNone then put (s.set w (some x) h) ws xs else none
    else none

/-- Consume each supplied edge index exactly once. A successful final scan certifies
coverage of the original edge table even if a gate has no targets. Wire values are
retained for downstream residual selection. Read multiplicity is checked at the
graph boundary by the incidence pass. -/
@[expose] def visit (z : R) (run : A → List R → List R) :
    Array (Option (A × List Nat × List Nat)) → Array (Option R) → List Nat → Option (Nat → R)
  | edges, s, [] =>
    if edges.toList.all Option.isNone then some (fun i => s[i]?.join.getD z) else none
  | edges, s, i :: is => do
    let e ← edges[i]?.join
    let args ← e.2.1.mapM (fun w => s[w]?.join)
    let next ← put s e.2.2 (run e.1 args)
    visit z run (edges.setIfInBounds i none) next is

/-- Any completion of the partially filled wire table. -/
@[expose] def Fits (v : Nat → R) (s : Array (Option R)) : Prop :=
  ∀ w x, s[w]?.join = some x → v w = x

/-- The order witness below, just before its last gate fires. -/
theorem fits_witness :
    Fits (fun i => 7 * (i + 1)) #[some 7, some 14, none] := by
  intro w x hx
  cases w with
  | zero => exact Option.some.inj hx
  | succ w =>
    cases w with
    | zero => exact Option.some.inj hx
    | succ w =>
      cases w with
      | zero => contradiction
      | succ w =>
        rw [Array.getElem?_eq_none (show 3 ≤ w + 3 from Nat.le_add_left _ _)] at hx
        contradiction

private theorem put_spec (s t : Array (Option R)) (ws : List Nat) (xs : List R)
    (v : Nat → R) (h : put s ws xs = some t) (ht : Fits v t) :
    Fits v s ∧ ws.map v = xs := by
  induction ws generalizing s xs with
  | nil =>
    cases xs with
    | nil =>
      have heq : s = t := Option.some.inj h
      exact ⟨heq.symm ▸ ht, rfl⟩
    | cons => contradiction
  | cons w ws ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [put] at h
      split at h
      · rename_i hw
        split at h
        · rename_i fresh
          obtain ⟨hs, hmap⟩ := ih _ _ h
          have head := hs w x (Option.join_eq_some_iff.mpr
            (Array.getElem?_set_self hw))
          refine ⟨?_, by rw [List.map_cons, head, hmap]⟩
          intro j y hy
          have ne : w ≠ j := by
            intro eq
            subst j
            rw [Array.getElem?_eq_getElem hw, Option.isNone_iff_eq_none.mp fresh] at hy
            contradiction
          exact hs j y (by rw [Array.getElem?_set_ne hw ne]; exact hy)
        · contradiction
      · contradiction

theorem get_spec (v : Nat → R) (s : Array (Option R)) (ws : List Nat)
    (xs : List R) (h : ws.mapM (fun w => s[w]?.join) = some xs)
    (hs : Fits v s) : ws.map v = xs := by
  induction ws generalizing xs with
  | nil => exact Option.some.inj h
  | cons w ws ih =>
    rw [List.mapM_cons] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys, hy, h⟩ := Option.bind_eq_some_iff.mp h
    rw [List.map_cons, hs w x hx, ih ys hy]
    exact Option.some.inj h

/-- An equation at the selected slot plus the remaining equations is the entire system. -/
private theorem consume {edges : Array (Option A)} {i : Nat} {e : A}
    (h : edges[i]?.join = some e) (P : A → Prop) :
    (∀ edge, some edge ∈ edges → P edge) ↔
      P e ∧ ∀ edge, some edge ∈ edges.setIfInBounds i none → P edge := by
  have hslot := Option.join_eq_some_iff.mp h
  obtain ⟨hi, _⟩ := Array.getElem?_eq_some_iff.mp hslot
  unfold Array.setIfInBounds
  rw [dite_eq_left hi]
  constructor
  · intro hall
    refine ⟨hall _ (Array.mem_iff_getElem?.mpr ⟨i, hslot⟩), ?_⟩
    intro edge hmem
    obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp hmem
    cases Nat.decEq i j with
    | isTrue eq =>
      subst j
      rw [Array.getElem?_set_self] at hj
      cases Option.some.inj hj
    | isFalse ne =>
      rw [Array.getElem?_set_ne hi ne] at hj
      exact hall _ (Array.mem_iff_getElem?.mpr ⟨j, hj⟩)
  · rintro ⟨head, tail⟩ edge hmem
    obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp hmem
    cases Nat.decEq i j with
    | isTrue eq =>
      subst j
      rw [hj] at h
      have eq : edge = e := Option.some.inj h
      exact eq.symm ▸ head
    | isFalse ne =>
      exact tail edge (Array.mem_iff_getElem?.mpr
        ⟨j, by rw [Array.getElem?_set_ne hi ne]; exact hj⟩)

private theorem visit_spec (z : R) (run : A → List R → List R)
    (edges : Array (Option (A × List Nat × List Nat))) (s : Array (Option R))
    (order : List Nat) (v : Nat → R) (h : visit z run edges s order = some v) :
    Fits v s ∧ ∀ e, some e ∈ edges → e.2.2.map v = run e.1 (e.2.1.map v) := by
  induction order generalizing edges s with
  | nil =>
    rw [visit] at h
    split at h
    · rename_i done
      cases Option.some.inj h
      constructor
      · intro w x hx
        change s[w]?.join.getD z = x
        rw [hx]
        rfl
      · intro e he
        have := List.all_eq_true.mp done _ (Array.mem_def.mp he)
        contradiction
    · contradiction
  | cons i is ih =>
    rw [visit] at h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨args, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨next, hn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hnext, hrest⟩ := ih _ _ h
    obtain ⟨hs, hout⟩ := put_spec _ _ _ _ _ hn hnext
    refine ⟨hs, (consume he _).mpr ⟨?_, hrest⟩⟩
    rw [get_spec v s _ _ ha hs]
    exact hout

/-- A solution of the input equations still agrees with a table after they are written. -/
private theorem put_fits (s t : Array (Option R)) (ws : List Nat) (xs : List R)
    (v : Nat → R) (h : put s ws xs = some t) (hs : Fits v s)
    (hval : ws.map v = xs) : Fits v t := by
  subst xs
  induction ws generalizing s with
  | nil => exact (show s = t from Option.some.inj h) ▸ hs
  | cons w ws ih =>
    rw [List.map_cons, put] at h
    split at h
    · rename_i hw
      split at h
      · refine ih _ ?_ h
        intro i y hy
        cases Nat.decEq w i with
        | isTrue eq =>
          subst i
          rw [Array.getElem?_set_self] at hy
          exact Option.some.inj hy
        | isFalse ne =>
          rw [Array.getElem?_set_ne hw ne] at hy
          exact hs i y hy
      · contradiction
    · contradiction

private theorem visit_unique (z : R) (run : A → List R → List R)
    (edges : Array (Option (A × List Nat × List Nat))) (s : Array (Option R))
    (order : List Nat) (v u : Nat → R) (h : visit z run edges s order = some v)
    (hu : Fits u s) (he : ∀ e, some e ∈ edges → e.2.2.map u = run e.1 (e.2.1.map u)) :
    ∀ e, some e ∈ edges → e.2.2.map v = e.2.2.map u := by
  induction order generalizing edges s with
  | nil =>
    rw [visit] at h
    split at h
    · rename_i done
      intro e hem
      have := List.all_eq_true.mp done _ (Array.mem_def.mp hem)
      contradiction
    · contradiction
  | cons i is ih =>
    obtain ⟨hv, ev⟩ := visit_spec _ _ _ _ _ _ h
    rw [visit] at h
    obtain ⟨e, slot, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨args, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨next, hn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨eu, rest⟩ := (consume slot _).mp he
    have head := ((consume slot _).mp ev).1
    rw [get_spec u s _ _ ha hu] at eu
    rw [get_spec v s _ _ ha hv] at head
    exact (consume slot _).mpr ⟨head.trans eu.symm,
      ih _ _ h (put_fits _ _ _ _ _ hn hu eu) rest⟩

end Assignment

/-- Evaluate in the proposed topological order. Unknown reads, repeated writes,
arity mismatches and incomplete or duplicated orders all fail. The default is used
only when querying a wire outside the assigned portion of the completed table. -/
@[expose] def solveHg (z : R) (run : A → List R → List R) (n : Nat)
    (ins : List Nat) (x : List R) (es : List (A × List Nat × List Nat))
    (order : List Nat) : Option (Nat → R) := do
  let initial ← Assignment.put (Array.replicate n none) ins x
  Assignment.visit z run (es.map some).toArray initial order

/-- Every accepted schedule satisfies the original (unordered) system of equations. -/
theorem solveHg_sound (z : R) (run : A → List R → List R) (n : Nat)
    (ins : List Nat) (x : List R) (es : List (A × List Nat × List Nat))
    (order : List Nat) (v : Nat → R) (h : solveHg z run n ins x es order = some v) :
    ins.map v = x ∧ ∀ e ∈ es, e.2.2.map v = run e.1 (e.2.1.map v) := by
  unfold solveHg at h
  obtain ⟨initial, hi, hv⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hs, hedges⟩ := Assignment.visit_spec _ _ _ _ _ _ hv
  exact ⟨(Assignment.put_spec _ _ _ _ _ hi hs).2,
    fun e he => hedges e (List.mem_toArray.mpr (List.mem_map_of_mem he))⟩

/-- Acceptance makes the values of every assigned wire unique among all solutions
of the unordered gate equations. This also compares runs with different schedules. -/
theorem solveHg_unique (z : R) (run : A → List R → List R) (n : Nat)
    (ins : List Nat) (x : List R) (es : List (A × List Nat × List Nat))
    (order : List Nat) (v u : Nat → R) (h : solveHg z run n ins x es order = some v)
    (hi : ins.map u = x) (he : ∀ e ∈ es, e.2.2.map u = run e.1 (e.2.1.map u))
    (w : Nat) (hw : w ∈ ins ++ es.flatMap (fun e => e.2.2)) : v w = u w := by
  rcases List.mem_append.mp hw with hw | hw
  · have eq := (solveHg_sound _ _ _ _ _ _ _ _ h).1
    exact List.map_eq_map_iff.mp (eq.trans hi.symm) _ hw
  obtain ⟨e, hem, hwt⟩ := List.mem_flatMap.mp hw
  unfold solveHg at h
  obtain ⟨initial, hinit, hv⟩ := Option.bind_eq_some_iff.mp h
  have empty : Assignment.Fits u (Array.replicate n none) := by
    intro i y hy
    rw [Array.getElem?_replicate] at hy
    split at hy <;> contradiction
  have hu := Assignment.put_fits _ _ _ _ _ hinit empty hi
  refine List.map_eq_map_iff.mp (Assignment.visit_unique _ _ _ _ _ _ _ hv hu ?_ e
    (List.mem_toArray.mpr (List.mem_map_of_mem hem))) w hwt
  intro a ha
  obtain ⟨b, hb, eq⟩ := List.mem_map.mp (List.mem_toArray.mp ha)
  cases Option.some.inj eq
  exact he _ hb

/-- Two gates stored in reverse dependency order. The second listed gate must run
first. Early reads, skipped gates, and a second visit to a sink all fail. -/
theorem solveHg_order_witness :
    let exec := solveHg (0 : Nat) (fun (k : Nat) args => args.map (· * k))
      3 [0] [7] [(3, [1], [2]), (2, [0], [1])]
    (exec [1, 0]).map (fun v => [v 0, v 1, v 2]) = some [7, 14, 42] ∧
      (exec [0, 1]).isNone ∧ (exec [1]).isNone ∧
      (solveHg (0 : Nat) (fun (_ : Unit) _ => [])
        1 [0] [7] [((), [0], [])] [0, 0]).isNone ∧
      (solveHg (0 : Nat) (fun (_ : Unit) x => x)
        1 [0] [7] [((), [0], [0])] [0]).isNone := by
  decide

namespace Assignment

/-! A schedule can be replayed with different wire and operation types. We
compare the two stores through a shared observation type. With observations
in Unit this tracks freshness and arities only. With observations in the
concrete ring it also gives correctness of symbolic evaluation. -/

variable {B S T : Type} {f : R → T} {g : S → T}
  {s : Array (Option R)} {t : Array (Option S)}

-- The library's generic indexed map lemma depends on choice.
private theorem read_map {a : Array R} {i : Nat} :
    (a.map f)[i]? = a[i]?.map f := by
  have read (l : List R) (j : Nat) (h : j < (l.map f).length) (h' : j < l.length) :
      (l.map f)[j] = f (l[j]) := by
    induction l generalizing j with
    | nil => exact False.elim (Nat.not_lt_zero j h')
    | cons x xs ih =>
      cases j with
      | zero => rfl
      | succ j => exact ih j (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')
  cases Nat.decLt i a.size with
  | isTrue hi =>
    have h : i < (a.map f).size := by rw [Array.size_map]; exact hi
    rw [Array.getElem?_eq_getElem h, Array.getElem?_eq_getElem hi, Option.map_some,
      ← Array.getElem_toList]
    simp only [Array.toList_map]
    exact congrArg some (read a.toList i (by rw [List.length_map]; exact hi) hi)
  | isFalse hi =>
    have h := Nat.le_of_not_lt hi
    rw [Array.getElem?_eq_none (by rw [Array.size_map]; exact h), Array.getElem?_eq_none h]
    rfl

private theorem read_obs (st : s.map (Option.map f) = t.map (Option.map g)) (i : Nat) :
    s[i]?.join.map f = t[i]?.join.map g := by
  have he := congrArg (fun a => a[i]?.join) st
  simpa only [read_map, Option.join_map_eq_map_join] using he

private theorem put_obs (st : s.map (Option.map f) = t.map (Option.map g))
    {ws : List Nat} {xs : List R} {ys : List S} {s' : Array (Option R)}
    (h : put s ws xs = some s') (vals : xs.map f = ys.map g) :
    ∃ t', put t ws ys = some t' ∧ s'.map (Option.map f) = t'.map (Option.map g) := by
  induction ws generalizing s t xs ys with
  | nil =>
    cases xs with
    | nil =>
      cases ys with
      | nil => cases Option.some.inj h; exact ⟨_, rfl, st⟩
      | cons => contradiction
    | cons => contradiction
  | cons i is ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        obtain ⟨xy, rest⟩ := List.cons.inj vals
        rw [put] at h
        split at h
        · rename_i hi
          split at h
          · rename_i fresh
            have ht : i < t.size := by
              have he := congrArg Array.size st
              rw [Array.size_map, Array.size_map] at he
              exact he ▸ hi
            have a := congrArg (fun u => u[i]?) st
            simp only [read_map, Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem ht,
              Option.isNone_iff_eq_none.mp fresh, Option.map_some, Option.map_none] at a
            have none := Option.map_eq_none_iff.mp (Option.some.inj a).symm
            rw [put, dite_eq_left ht, ite_eq_left (Option.isNone_iff_eq_none.mpr none)]
            apply ih _ h rest
            simp only [Array.map_set, Option.map_some, xy]
            congr 1
          · contradiction
        · contradiction

private theorem get_obs (st : s.map (Option.map f) = t.map (Option.map g))
    {ws : List Nat} {xs : List R}
    (h : ws.mapM (fun w => s[w]?.join) = some xs) :
    ∃ ys, ws.mapM (fun w => t[w]?.join) = some ys ∧ xs.map f = ys.map g := by
  induction ws generalizing xs with
  | nil => cases Option.some.inj h; exact ⟨[], rfl, rfl⟩
  | cons i is ih =>
    rw [List.mapM_cons] at h
    obtain ⟨x, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    have hi := (read_obs st i).symm
    rw [h₁, Option.map_some] at hi
    obtain ⟨y, hy, hyx⟩ := Option.map_eq_some_iff.mp hi
    obtain ⟨ys, hys, hzs⟩ := ih h₂
    refine ⟨y :: ys, ?_, ?_⟩
    · rw [List.mapM_cons]
      exact Option.bind_eq_some_iff.mpr ⟨_, hy, Option.bind_eq_some_iff.mpr ⟨_, hys, rfl⟩⟩
    · rw [List.map_cons, List.map_cons, hyx, hzs]

private theorem all_none_obs (st : s.map (Option.map f) = t.map (Option.map g))
    (h : s.toList.all Option.isNone = true) : t.toList.all Option.isNone = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hm : a.map g ∈ s.map (Option.map f) := st.symm ▸ Array.mem_map.mpr ⟨_, Array.mem_def.mpr ha, rfl⟩
  obtain ⟨b, hb, eq⟩ := Array.mem_map.mp hm
  have hn := List.all_eq_true.mp h b (Array.mem_def.mp hb)
  cases b <;> cases a <;> first | rfl | contradiction

private theorem visit_obs {z : R} {z' : S} {run : A → List R → List R}
    {run' : B → List S → List S} {v : Nat → R} {order : List Nat}
    {edges : Array (Option (A × List Nat × List Nat))}
    {edges' : Array (Option (B × List Nat × List Nat))}
    {K : Type} {left : A × List Nat × List Nat → K} {right : B × List Nat × List Nat → K}
    (st : s.map (Option.map f) = t.map (Option.map g))
    (zz : f z = g z')
    (law : ∀ e e', left e = right e' → e.2 = e'.2 ∧
      ∀ ys, (e.2.1.map v).map f = ys.map g →
      (run e.1 (e.2.1.map v)).map f = (run' e'.1 ys).map g)
    (eq : edges.map (Option.map left) = edges'.map (Option.map right))
    (h : visit z run edges s order = some v) :
    ∃ v', visit z' run' edges' t order = some v' ∧ f ∘ v = g ∘ v' := by
  induction order generalizing edges edges' s t with
  | nil =>
    rw [visit] at h
    split at h
    · rename_i done
      cases Option.some.inj h
      rw [visit, ite_eq_left (all_none_obs eq done)]
      refine ⟨_, rfl, ?_⟩
      funext i
      change f (s[i]?.join.getD z) = g (t[i]?.join.getD z')
      rw [← Option.getD_map f, ← Option.getD_map g, zz, read_obs st]
    · contradiction
  | cons i is ih =>
    have fits := (visit_spec _ _ _ _ _ _ h).1
    rw [visit] at h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨args, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨next, hn, h⟩ := Option.bind_eq_some_iff.mp h
    have hi := (read_obs eq i).symm
    rw [he, Option.map_some] at hi
    obtain ⟨e', he', eqe⟩ := Option.map_eq_some_iff.mp hi
    obtain ⟨ports, gates⟩ := law e e' eqe.symm
    obtain ⟨ys, hy, obs⟩ := get_obs st ha
    have hargs := get_spec _ _ _ _ ha fits
    rw [hargs] at gates
    obtain ⟨next', hn', sn⟩ := put_obs st hn (gates ys obs)
    have sides : (edges.setIfInBounds i none).map (Option.map left) =
        (edges'.setIfInBounds i none).map (Option.map right) := by
      rw [Array.map_setIfInBounds, Array.map_setIfInBounds, eq]
      rfl
    obtain ⟨v', hv, final⟩ := ih sn sides h
    refine ⟨v', ?_, final⟩
    rw [visit]
    rw [ports] at hy hn'
    exact Option.bind_eq_some_iff.mpr ⟨_, he', Option.bind_eq_some_iff.mpr
      ⟨_, hy, Option.bind_eq_some_iff.mpr ⟨_, hn', hv⟩⟩⟩

end Assignment

variable {B S : Type} {z : R} {run : A → List R → List R} {n : Nat} {ins : List Nat}
  {x : List R} {es : List (A × List Nat × List Nat)} {order : List Nat} {v : Nat → R}

private theorem solveHg_obs (h : solveHg z run n ins x es order = some v)
    {z' : S} {run' : B → List S → List S} {x' : List S} {es' : List (B × List Nat × List Nat)}
    {K T : Type} {left : A × List Nat × List Nat → K} {right : B × List Nat × List Nat → K}
    {f : R → T} {g : S → T}
    (zz : f z = g z') (xx : x.map f = x'.map g)
    (eq : es.map left = es'.map right)
    (law : ∀ e e', left e = right e' → e.2 = e'.2 ∧
      ∀ ys, (e.2.1.map v).map f = ys.map g →
      (run e.1 (e.2.1.map v)).map f = (run' e'.1 ys).map g) :
    ∃ v', solveHg z' run' n ins x' es' order = some v' ∧ f ∘ v = g ∘ v' := by
  unfold solveHg at h ⊢
  obtain ⟨initial, hi, hv⟩ := Option.bind_eq_some_iff.mp h
  have st : (Array.replicate n none).map (Option.map f) =
      (Array.replicate n none).map (Option.map g) := by
    apply Array.toList_inj.mp
    rw [Array.toList_map, Array.toList_map, Array.toList_replicate, Array.toList_replicate]
    clear h hi
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.replicate_succ, List.map_cons, List.map_cons, ih]
      rfl
  obtain ⟨initial', hi', st'⟩ := Assignment.put_obs st hi xx
  have edges : (es.map some).toArray.map (Option.map left) =
      (es'.map some).toArray.map (Option.map right) := by
    simpa only [List.map_toArray, List.map_map, Function.comp_def, Option.map_some] using congrArg
      (fun l : List K => (l.map some).toArray) eq
  obtain ⟨v', hv', he⟩ := Assignment.visit_obs st' zz law edges hv
  exact ⟨_, Option.bind_eq_some_iff.mpr ⟨_, hi', hv'⟩, he⟩

/-- Relabel edges and evaluate symbolic wires at a concrete assignment. It
suffices to preserve the local equations at the solved inputs to each gate. -/
theorem solveHg_map (h : solveHg z run n ins x es order = some v) (g : R → S)
    (run' : B → List S → List S) (es' : List (B × List Nat × List Nat))
    (law : es.map (fun e => (e.2, (run e.1 (e.2.1.map v)).map g)) =
      es'.map (fun e => (e.2, run' e.1 (e.2.1.map (g ∘ v))))) :
    solveHg (g z) run' n ins (x.map g) es' order = some (g ∘ v) := by
  obtain ⟨v', hv, eq⟩ := solveHg_obs (f := g) (g := id) (z' := g z) (run' := run')
    (x' := x.map g) h rfl (List.map_id _).symm law (by
      intro e e' he
      obtain ⟨ports, vals⟩ := Prod.mk.inj he
      refine ⟨ports, ?_⟩
      intro ys hs
      rw [List.map_id, List.map_map, ports] at hs
      rw [List.map_id, ← hs]
      exact vals)
  rw [eq]
  exact hv

/-- Fixed output arities suffice to replay a checked schedule over a
different carrier. No preservation of numerical gate values is required. -/
theorem solveHg_shape (h : solveHg z run n ins x es order = some v)
    (z' : S) (run' : B → List S → List S) (x' : List S) (es' : List (B × List Nat × List Nat))
    (hx : x'.length = x.length)
    (law : es.map (fun e => (e.2, (run e.1 (e.2.1.map v)).length)) =
      es'.map (fun e => (e.2, (run' e.1 []).length)))
    (arity : ∀ op args, (run' op args).length = (run' op []).length) :
    ∃ v', solveHg z' run' n ins x' es' order = some v' := by
  obtain ⟨v', hv, _⟩ := solveHg_obs (f := fun _ => ()) (g := fun _ => ())
    (z' := z') (run' := run') (x' := x') h rfl (by rw [List.map_const', List.map_const', hx])
    law (by
      intro e e' he
      obtain ⟨ports, size⟩ := Prod.mk.inj he
      refine ⟨ports, ?_⟩
      intro ys _
      rw [List.map_const', List.map_const', size, arity e'.1 ys])
  exact ⟨v', hv⟩

end Aurora.Exec.OpenHypergraph

end
