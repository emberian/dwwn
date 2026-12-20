module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.CatgradGraph
public import Aurora.Exec.CatgradWavefrontSsa
import all Aurora.Exec.OpenHypergraphCsr
import all Aurora.Exec.CatgradWavefrontSsa

set_option autoImplicit false

public section

namespace Aurora.Exec.OpenHypergraph

/-! ## Readback from SSA instructions to the original graph

The scheduler slices CSR arrays and attaches labels, whereas the polynomial
semantics walks the same tables by splitting lists. The two representations
agree at every emitted edge ID, including nullary and multi-output gates.
-/

private theorem collectRows (vs : Array Nat) (ks : List Nat) (p : Nat) (out : Array (Array Nat)) :
    ((ks.foldl (fun (acc : Nat × Array (Array Nat)) k =>
      (acc.1 + k, acc.2.push (vs.extract acc.1 (acc.1+k)))) (p, out)).2.toList.map Array.toList) =
    out.toList.map Array.toList ++ splitPorts ks (vs.toList.drop p) := by
  induction ks generalizing p out with
  | nil => simp only [List.foldl_nil, splitPorts, List.append_nil]
  | cons k ks ih =>
    rw [List.foldl_cons]
    dsimp only
    rw [ih, splitPorts]
    simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil,
      Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.drop_drop,
      List.append_assoc, List.cons_append, List.nil_append]

theorem icRows_toList (ic : IndexedCoproduct) :
    (icRows ic).toList.map Array.toList = portRows ic := by
  unfold icRows portRows
  rw [← Array.foldl_toList, collectRows]
  simp only [List.drop_zero, List.map_nil, List.nil_append]

private theorem readRow {ic : IndexedCoproduct} {i : Nat} {row : Array Nat}
    (h : (icRows ic)[i]? = some row) : (portRows ic)[i]? = some row.toList := by
  rw [← icRows_toList, List.getElem?_map, Array.getElem?_toList, h]
  rfl

private theorem toList_gather {α β : Type} {xs : Array α} {ys : Array β} {f : α → Option β}
    (h : xs.mapM f = some ys) : xs.toList.mapM f = some ys.toList := by
  rw [← Array.toList_mapM, h]
  rfl

private theorem gather_origin {α β : Type} {xs : Array α} {ys : Array β} {f : α → Option β}
    (h : xs.mapM f = some ys) {y : β} (hy : y ∈ ys.toList) : ∃ x, f x = some y := by
  suffices ∀ as bs, List.mapM f as = some bs → y ∈ bs → ∃ x, f x = some y from
    this _ _ (toList_gather h) hy
  intro as
  induction as with
  | nil =>
    intro bs hb hy
    cases Option.some.inj hb
    contradiction
  | cons a as ih =>
    intro bs hb hy
    rw [List.mapM_cons] at hb
    obtain ⟨b, hx, hb⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨tail, ht, hb⟩ := Option.bind_eq_some_iff.mp hb
    cases Option.some.inj hb
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, hx⟩
    · exact ih tail ht hy

private theorem portIds {O : Type} {labels : Array O} {ws : Array Nat} {ps : Array (Nat × O)}
    (h : ws.mapM (fun w => labels[w]?.map (w, ·)) = some ps) :
    ps.toList.map Prod.fst = ws.toList := by
  suffices ∀ (as : List Nat) (bs : List (Nat × O)),
      as.mapM (fun w => labels[w]?.map (w, ·)) = some bs → bs.map Prod.fst = as from
    this _ _ (toList_gather h)
  intro as
  induction as with
  | nil =>
    intro bs hb
    cases Option.some.inj hb
    rfl
  | cons a as ih =>
    intro bs hb
    rw [List.mapM_cons] at hb
    obtain ⟨b, hx, hb⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨tail, ht, hb⟩ := Option.bind_eq_some_iff.mp hb
    cases Option.some.inj hb
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hx
    rw [List.map_cons, ih tail ht]

variable {R : Type}

/-- Every emitted instruction retains its original operation and both lists
of port IDs in their exact order. The schedule may reorder entire edges. -/
theorem parallelSsa_readback (g : DiffGraph R) (ls : Array (Array (WavefrontSsa Unit (DiffHgOp R))))
    (hs : parallelSsa g = some ls) (e : WavefrontSsa Unit (DiffHgOp R))
    (he : e ∈ ls.toList.flatMap Array.toList) :
    (hgEdges g)[e.edgeId]? =
      some (e.op, e.sources.toList.map Prod.fst, e.targets.toList.map Prod.fst) := by
  have cand := (Option.filter_eq_some_iff.mp hs).1
  split at cand
  · obtain ⟨order, _, ha⟩ := Option.bind_eq_some_iff.mp cand
    obtain ⟨l, hl, he⟩ := List.mem_flatMap.mp he
    unfold ssaLayers at ha
    obtain ⟨ids, hl⟩ := gather_origin ha hl
    obtain ⟨i, hi⟩ := gather_origin hl he
    obtain ⟨op, hop, hi⟩ := Option.bind_eq_some_iff.mp hi
    obtain ⟨src, hsrc, hi⟩ := Option.bind_eq_some_iff.mp hi
    obtain ⟨tgt, htgt, hi⟩ := Option.bind_eq_some_iff.mp hi
    obtain ⟨inputs, hin, hi⟩ := Option.bind_eq_some_iff.mp hi
    obtain ⟨outputs, hout, hi⟩ := Option.bind_eq_some_iff.mp hi
    cases Option.some.inj hi
    simp only [hgEdges, List.getElem?_zip_eq_some, Array.getElem?_toList,
      portIds hin, portIds hout]
    exact ⟨hop, readRow hsrc, readRow htgt⟩
  · contradiction

theorem parallelSsa_mem (g : DiffGraph R) (ls : Array (Array (WavefrontSsa Unit (DiffHgOp R))))
    (hs : parallelSsa g = some ls) (e : WavefrontSsa Unit (DiffHgOp R))
    (he : e ∈ ls.toList.flatMap Array.toList) :
    (e.op, e.sources.toList.map Prod.fst, e.targets.toList.map Prod.fst) ∈ hgEdges g :=
  List.mem_of_getElem? (parallelSsa_readback g ls hs e he)

/-! ## Boundary-only routing

An injective gather transfers ownership by reindexing the output boundary.
It needs neither a copy gate nor a materialized matrix. The incidence check
still enforces a single read of each input, including at this boundary.
-/

private theorem gather_schedule (n : Nat) (g : Array Nat) (hg : ∀ i ∈ g, i < n)
    (nd : g.toList.Nodup) :
    parallelSsa (packHg (R := R) n (List.range n) g.toList []) = some #[] := by
  let G := packHg (R := R) n (List.range n) g.toList []
  have empty : icValid (packRows n []) = true := by rfl
  have valid : hgValid G = true := by
    simp only [G, hgValid, packHg, List.map_nil, empty, Bool.and_eq_true, ffValid_iff,
      Array.size_replicate, List.size_toArray, List.length_nil, beq_iff_eq,
      List.mem_toArray, List.mem_range, Array.mem_toList_iff]
    simp only [packRows, and_true, List.map_nil, List.size_toArray, List.length_nil]
    exact ⟨fun _ h => h, hg⟩
  have ok : monogamousHypergraphOk G = true := by
    refine Bool.and_eq_true_iff.mpr ⟨valid, ?_⟩
    apply (checkAll_spec _ _).mpr
    intro i hi
    have lt := range_mem.mp hi
    have h : i < n := by simpa [G, packHg] using lt
    rw [wireCounts_eq _ _ _ lt, wireCounts_eq _ _ _ lt]
    simp only [G, wireWriters, wireReaders, packHg, packRows, Array.toList_append,
      List.map_nil, List.flatten_nil, List.append_nil, List.nil_append,
      List.nodup_range.count_of_mem (List.mem_range.mpr h), linearIncidence,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨List.nodup_iff_count.mp nd _, Nat.le_refl _⟩
  have k : kahnLayering G = some #[] := by
    have h : G.x.size = 0 := rfl
    unfold kahnLayering
    rw [show guard (hgValid G) = (some () : Option Unit) by simp [guard, valid]]
    simp only [h, ↓reduceIte]
    rfl
  change parallelSsa G = _
  unfold parallelSsa
  simp only [ok, k, ↓reduceIte, Option.bind_some, ssaLayers, Array.mapM_empty]
  rfl

private theorem scatter_nodup_get (s : SsaStore R) (ws : List Nat) (f : Nat → R)
    (nd : ws.Nodup) (i : Nat) (hi : i < s.size) (mem : i ∈ ws) :
    (scatterSsa s (ws.zip ((ws.map f).map some)))[i]? = some (some (f i)) := by
  induction ws generalizing s with
  | nil => contradiction
  | cons w ws ih =>
    rw [List.map_cons, List.map_cons, List.zip_cons_cons]
    change (scatterSsa (s.setIfInBounds w (some (f w))) _)[i]? = _
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [scatterSsa_frame, Array.getElem?_setIfInBounds_self_of_lt hi]
      intro kv h eq
      exact fresh (eq ▸ (List.of_mem_zip h).1)
    · exact ih _ nd (by simpa using hi) mem

/-- A checked boundary reindexing is total for every array of the declared
width. Unused wires are legal, repeated output wires require explicit copies. -/
theorem evalSsaMimd_gather (run : DiffHgOp R → Array R → Option (Array R))
    (tile n : Nat) (g : Array Nat) (x : Array R) (zero : R) (ht : 0 < tile)
    (hx : x.size = n) (hg : ∀ i ∈ g, i < n) (nd : g.toList.Nodup) :
    evalSsaMimd run tile (packHg n (List.range n) g.toList []) x =
      some (g.map fun i => x[i]?.getD zero) := by
  let f := fun i : Nat => x[i]?.getD zero
  let s := scatterSsa (Array.replicate n none) ((List.range n).zip (x.toList.map some))
  have recov : x.toList = (List.range n).map f := by
    apply List.ext_getElem (by simp [hx])
    intro i hi _
    have lt : i < x.size := by simpa using hi
    simp [f, lt]
  have read : ∀ i ∈ g, s[i]?.join = some (f i) := by
    intro i hi
    have lt := hg i hi
    unfold s
    rw [recov, scatter_nodup_get _ _ _ List.nodup_range i (by simpa using lt)
      (List.mem_range.mpr lt)]
    rfl
  have args : ssaArguments s g.toList = some (g.map f) := by
    have go (ws : List Nat) (h : ∀ i ∈ ws, i ∈ g) :
        ws.mapM (fun i => s[i]?.join) = some (ws.map f) := by
      induction ws with
      | nil => rfl
      | cons i ws ih =>
        rw [List.mapM_cons, read i (h i List.mem_cons_self),
          ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
        rfl
    rw [ssaArguments, List.mapM_map]
    change (g.toList.mapM (fun i => s[i]?.join)).map List.toArray = _
    rw [go _ (fun _ h => Array.mem_toList_iff.mp h)]
    rw [Option.map_some, ← Array.toList_map, Array.toArray_toList]
  rw [evalSsaMimd_eq_evalSsaSeq _ _ _ _ ht, evalSsaSeq, gather_schedule n g hg nd]
  have init : ssaInit (packHg (R := R) n (List.range n) g.toList []) x = some s := by
    simp [ssaInit, packHg, guard, hx, s]
  rw [init]
  simpa [evalSeq, packHg] using args

end Aurora.Exec.OpenHypergraph

end
