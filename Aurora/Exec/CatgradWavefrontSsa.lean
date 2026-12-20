module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.OpenHypergraphCsr
public import Aurora.Exec.LoopFusionSimdMimd

set_option autoImplicit false

public section

namespace Aurora.Exec.OpenHypergraph

open Aurora.Exec.LoopOpt

variable {O A R : Type}

/-- Reading a wire consumes it. Updating the live store therefore touches *both*
sets of ports, including sources of operations with no outputs. -/
@[expose] def WavefrontSsa.footprint (e : WavefrontSsa O A) : List Nat :=
  e.sources.toList.map Prod.fst ++ e.targets.toList.map Prod.fst

/-- Linear wire store. An empty slot means uninitialized or already consumed. -/
abbrev SsaStore (R : Type) := Array (Option R)

/-- One independent worker's deletions and writes, in port order. -/
abbrev SsaPatch (R : Type) := List (Nat × Option R)

@[expose] def ssaArguments (s : SsaStore R) (ws : List Nat) : Option (Array R) :=
  ((ws.map fun w => s[w]?.join).mapM id).map List.toArray

/-- Reject out-of-bounds targets, overwrites, missing arguments and arity
mismatches before returning a patch. The kernel can inspect only its inputs. -/
@[expose] def ssaResults (run : A → Array R → Option (Array R)) (s : SsaStore R)
    (e : WavefrontSsa O A) : Option (Array R) := do
  let targets := (e.targets.toList.map Prod.fst).map fun w => s[w]?
  guard (targets.all fun slot => slot.any Option.isNone)
  let args ← ssaArguments s (e.sources.toList.map Prod.fst)
  let ys ← run e.op args
  guard (ys.size == e.targets.size)
  return ys

@[expose] def issueSsa (run : A → Array R → Option (Array R)) (s : SsaStore R)
    (e : WavefrontSsa O A) : Option (SsaPatch R) :=
  (ssaResults run s e).map fun ys =>
    e.footprint.zip (List.replicate e.sources.size none ++ ys.toList.map some)

@[expose] def scatterSsa (s : SsaStore R) (p : SsaPatch R) : SsaStore R :=
  p.foldl (fun acc kv => acc.setIfInBounds kv.1 kv.2) s

@[expose] def commitSsa (s : SsaStore R) (p : Option (SsaPatch R)) : Option (SsaStore R) :=
  p.map (scatterSsa s)

/-- Sequential SSA. Each edge sees the state committed by its predecessor. -/
@[expose] def evalSeq (run : A → Array R → Option (Array R)) (es : List (WavefrontSsa O A))
    (s : SsaStore R) : Option (SsaStore R) :=
  es.foldlM (fun acc e => commitSsa acc (issueSsa run acc e)) s

/-- Each SIMD lane issues an operation against the *same* entry snapshot.
The tile monoid appends actual computed patches. No kernel runs at commit time. -/
@[expose] def issueWave (run : A → Array R → Option (Array R)) (tileSize : Nat)
    (s : SsaStore R) (l : Array (WavefrontSsa O A)) : Array (Option (SsaPatch R)) :=
  parMimdTileReduce (· ++ ·) #[] l.size tileSize fun i => #[l[i]?.bind (issueSsa run s)]

@[expose] def evalWavefrontsMimd (run : A → Array R → Option (Array R)) (tileSize : Nat)
    (layers : Array (Array (WavefrontSsa O A))) (s : SsaStore R) : Option (SsaStore R) :=
  layers.toList.foldlM (fun acc l => (issueWave run tileSize acc l).toList.foldlM commitSsa acc) s

private theorem issueWave_eq (run : A → Array R → Option (Array R)) (tileSize : Nat)
    (ht : 0 < tileSize) (s : SsaStore R) (l : Array (WavefrontSsa O A)) :
    (issueWave run tileSize s l).toList = l.toList.map (issueSsa run s) := by
  rw [issueWave, parMimdTileReduce_eq _ _ (fun _ _ _ => Array.append_assoc)
    (fun _ => Array.empty_append) (fun _ => Array.append_empty) _ _ ht]
  simp only [Array.append_singleton, List.foldl_push_eq_append, Array.empty_append, List.toList_toArray]
  apply List.ext_getElem (by simp)
  intro i hi _
  have hi' : i < l.size := by simpa using hi
  simp only [List.getElem_map, List.getElem_range, Array.getElem?_eq_getElem hi',
    Option.bind_some, Array.getElem_toList]

private theorem scatterSsa_frame (s : SsaStore R) (p : SsaPatch R) (w : Nat)
    (h : ∀ kv ∈ p, kv.1 ≠ w) : (scatterSsa s p)[w]? = s[w]? := by
  unfold scatterSsa
  induction p generalizing s with
  | nil => rfl
  | cons kv ps ih =>
    rw [List.foldl_cons, ih _ (fun z hz => h z (List.mem_cons_of_mem _ hz)),
      Array.getElem?_setIfInBounds_ne (h kv List.mem_cons_self)]

/-- Frame rule for arbitrary kernels, including failed lookups. -/
private theorem issueSsa_frame (run : A → Array R → Option (Array R)) (s t : SsaStore R)
    (e : WavefrontSsa O A) (h : ∀ w ∈ e.footprint, s[w]? = t[w]?) :
    issueSsa run s e = issueSsa run t e := by
  have hs : ((e.sources.toList.map Prod.fst).map fun w => s[w]?.join) =
      ((e.sources.toList.map Prod.fst).map fun w => t[w]?.join) :=
    List.map_congr_left fun w hw => congrArg Option.join (h w (List.mem_append_left _ hw))
  have ht : ((e.targets.toList.map Prod.fst).map fun w => s[w]?) =
      ((e.targets.toList.map Prod.fst).map fun w => t[w]?) :=
    List.map_congr_left fun w hw => h w (List.mem_append_right _ hw)
  unfold issueSsa ssaResults ssaArguments
  rw [hs, ht]

private theorem independent_commit (run : A → Array R → Option (Array R))
    (es : List (WavefrontSsa O A)) (s : SsaStore R)
    (h : (es.flatMap WavefrontSsa.footprint).Nodup) :
    (es.map (issueSsa run s)).foldlM commitSsa s = evalSeq run es s := by
  unfold evalSeq
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.nodup_append] at h
    rw [List.map_cons, List.foldlM_cons, List.foldlM_cons]
    cases hp : issueSsa run s e with
    | none => rfl
    | some p =>
      have tail : es.map (issueSsa run s) = es.map (issueSsa run (scatterSsa s p)) := by
        apply List.map_congr_left
        intro f hf
        apply issueSsa_frame
        intro w hw
        symm
        apply scatterSsa_frame
        intro kv hk
        obtain ⟨ys, _, rfl⟩ := Option.map_eq_some_iff.mp hp
        exact h.2.2 _ (List.of_mem_zip (a := kv.1) (b := kv.2) hk).1 _
          (List.mem_flatMap.mpr ⟨f, hf, hw⟩)
      rw [tail]
      exact ih (scatterSsa s p) h.2.1

/-- The same equality holds without the scheduler for any independently
certified linear partition, with no assumptions about success of the kernel. -/
theorem evalIndependentLayers_eq_evalSeq (run : A → Array R → Option (Array R))
    (tileSize : Nat) (layers : Array (Array (WavefrontSsa O A))) (s : SsaStore R)
    (ht : 0 < tileSize)
    (h : ∀ l ∈ layers.toList, (l.toList.flatMap WavefrontSsa.footprint).Nodup) :
    evalWavefrontsMimd run tileSize layers s = evalSeq run (layers.toList.flatMap Array.toList) s := by
  unfold evalWavefrontsMimd evalSeq
  revert h
  induction layers.toList generalizing s with
  | nil => intro _; rfl
  | cons l ls ih =>
    intro h
    rw [List.foldlM_cons, issueWave_eq run tileSize ht, independent_commit run _ _ (h l List.mem_cons_self),
      List.flatMap_cons, List.foldlM_append]
    apply Option.bind_congr
    intro v _
    exact ih v (fun z hz => h z (List.mem_cons_of_mem _ hz))

/-! ## Sparse Kahn frontiers

Work in the operation multigraph: if two ports connect the same pair of
operations, that pair contributes *twice* to both indegree and decrements.
Only the initial zero search scans all operations. Subsequent frontiers are
built on the transition from one remaining input to zero. -/

/-- Canonical layer order follows the original edge IDs within a layer, as
inverting the layer assignment in the strict hypergraph implementation does. -/
@[expose] def kahnLayering (g : CsrOpenHypergraph O A) : Option (Array (Array Nat)) := do
  guard (hgValid g)
  -- Pure boundary permutations have no dependencies or instruction rows.
  if g.x.size = 0 then return #[]
  let adj ← icFlatmap g.ht (icConverse g.hs)
  let successors := icRows adj
  let n := g.x.size
  let mut indegree := wireCounts n adj.values.table
  let mut frontier := (Array.range n).filter fun i => indegree[i]? == some 0
  let mut rank := Array.replicate n 0
  let mut depth := 0
  let mut visited := 0
  for _ in g.x do
    if frontier.isEmpty then break
    visited := visited + frontier.size
    let mut next := #[]
    for i in frontier do
      rank := rank.setIfInBounds i depth
      for j in successors.getD i #[] do
        let d := indegree.getD j 0
        indegree := indegree.setIfInBounds j (d - 1)
        if d == 1 then next := next.push j
    frontier := next
    depth := depth + 1
  guard (visited == n)
  return icRows (icConverse ⟨Array.replicate n 1, ⟨rank, depth⟩⟩)

/-- Gather an edge and all port labels, using precomputed CSR rows. -/
@[expose] def ssaLayers (g : CsrOpenHypergraph O A) (order : Array (Array Nat)) :
    Option (Array (Array (WavefrontSsa O A))) :=
  let src := icRows g.hs
  let tgt := icRows g.ht
  let ports := fun (row : Array Nat) => row.mapM fun w => (g.w[w]?).map (w, ·)
  order.mapM fun ids => ids.mapM fun i => do
    let op ← g.x[i]?
    let xs ← src[i]?
    let ys ← tgt[i]?
    return ⟨i, op, ← ports xs, ← ports ys⟩

/-- Stamp each accessed wire. The first occurrence in a wave must see a
different stamp. A single dense array is reused across all waves, so even
adversarial wire numbering costs linear time in the number of ports. -/
@[expose] def stampWave (tag : Nat) : Array Nat → List Nat → Option (Array Nat)
  | seen, [] => some seen
  | seen, w :: ws =>
    if h : w < seen.size then
      if seen[w] = tag then none else stampWave tag (seen.set w tag) ws
    else none

@[expose] def certifyWaves : Nat → Array Nat → List (Array (WavefrontSsa O A)) → Bool
  | _, _, [] => true
  | tag, seen, l :: ls =>
    match stampWave tag seen (l.toList.flatMap WavefrontSsa.footprint) with
    | none => false
    | some next => certifyWaves (tag + 1) next ls

private theorem stampWave_sound (tag : Nat) (seen : Array Nat) (ws : List Nat)
    (done : Array Nat) (h : stampWave tag seen ws = some done) :
    ws.Nodup ∧ ∀ i ∈ ws, seen[i]? ≠ some tag := by
  induction ws generalizing seen with
  | nil => exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | cons w ws ih =>
    rw [stampWave] at h
    split at h
    next hw =>
      split at h
      · contradiction
      next fresh =>
        obtain ⟨nd, hrest⟩ := ih _ h
        have absent : w ∉ ws := fun mem => hrest w mem (Array.getElem?_set_self hw)
        refine ⟨List.nodup_cons.mpr ⟨absent, nd⟩, ?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · rw [Array.getElem?_eq_getElem hw]
          exact fun eq => fresh (Option.some.inj eq)
        · have ne : w ≠ i := fun eq => absent (eq.symm ▸ hi)
          rw [← Array.getElem?_set_ne hw (v := tag) ne]
          exact hrest _ hi
    · contradiction

private theorem certifyWaves_sound (tag : Nat) (seen : Array Nat)
    (ls : List (Array (WavefrontSsa O A))) (h : certifyWaves tag seen ls = true) :
    ∀ l ∈ ls, (l.toList.flatMap WavefrontSsa.footprint).Nodup := by
  induction ls generalizing tag seen with
  | nil => exact fun _ h => nomatch h
  | cons l ls ih =>
    rw [certifyWaves] at h
    split at h
    · contradiction
    next next hstamp =>
      intro wave hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact (stampWave_sound _ _ _ next hstamp).1
      · exact ih _ _ h _ hw

/-- Certify the actual emitted SSA ports. A single duplicate check per layer
covers RAW, WAW and use-after-move, even within one instruction. -/
@[expose] def parallelSsa (g : CsrOpenHypergraph O A) :
    Option (Array (Array (WavefrontSsa O A))) :=
  let candidate := if monogamousHypergraphOk g then (kahnLayering g).bind (ssaLayers g) else none
  candidate.filter fun ls => certifyWaves 1 (Array.replicate g.w.size 0) ls.toList

theorem parallelSsa_independent (g : CsrOpenHypergraph O A)
    (layers : Array (Array (WavefrontSsa O A))) (h : parallelSsa g = some layers) :
    ∀ l ∈ layers.toList, (l.toList.flatMap WavefrontSsa.footprint).Nodup := by
  exact certifyWaves_sound _ _ _ (Option.filter_eq_some_iff.mp h).2

theorem parallelSsa_wavefront_hazard_free (g : CsrOpenHypergraph O A)
    (layers : Array (Array (WavefrontSsa O A))) (h : parallelSsa g = some layers) :
    ∀ l ∈ layers.toList, ∀ e₁ ∈ l.toList, ∀ e₂ ∈ l.toList,
      e₁.edgeId ≠ e₂.edgeId →
      (∀ w, w ∈ (e₁.targets.toList.map Prod.fst) → w ∉ (e₂.targets.toList.map Prod.fst)) ∧
      (∀ w, w ∈ (e₁.targets.toList.map Prod.fst) → w ∉ (e₂.sources.toList.map Prod.fst)) := by
  intro l hl e₁ h₁ e₂ h₂ ne
  have pw := (List.pairwise_flatMap.mp (parallelSsa_independent g layers h l hl)).2
  let apart := fun (a b : WavefrontSsa O A) =>
    a.edgeId ≠ b.edgeId → ∀ w ∈ a.footprint, w ∉ b.footprint
  have fwd : l.toList.Pairwise apart :=
    pw.imp fun h' _ w hw hw' => h' w hw w hw' rfl
  have rev : l.toList.Pairwise (flip apart) :=
    pw.imp fun h' _ w hw hw' => h' w hw' w hw rfl
  have disj := List.Pairwise.forall_of_forall_of_flip (fun _ _ hn => (hn rfl).elim)
    fwd rev h₁ h₂ ne
  exact ⟨fun w hw hw' => disj w (List.mem_append_right _ hw) (List.mem_append_right _ hw'),
    fun w hw hw' => disj w (List.mem_append_right _ hw) (List.mem_append_left _ hw')⟩

/-- Even for partial kernels, any positive tile width gives exactly sequential
execution, including the state of dropped and consumed wires. -/
theorem evalWavefrontsMimd_eq_evalSeq (run : A → Array R → Option (Array R))
    (tileSize : Nat) (g : CsrOpenHypergraph O A) (layers : Array (Array (WavefrontSsa O A)))
    (s : SsaStore R) (ht : 0 < tileSize) (h : parallelSsa g = some layers) :
    evalWavefrontsMimd run tileSize layers s = evalSeq run (layers.toList.flatMap Array.toList) s :=
  evalIndependentLayers_eq_evalSeq run tileSize layers s ht (parallelSsa_independent g layers h)

/-- Boundary initialization follows the order of the cospan's source leg. -/
@[expose] def ssaInit (g : CsrOpenHypergraph O A) (inputs : Array R) : Option (SsaStore R) := do
  guard (inputs.size == g.s.table.size)
  return scatterSsa (Array.replicate g.w.size none) (g.s.table.toList.zip (inputs.toList.map some))

@[expose] def evalSsaMimd (run : A → Array R → Option (Array R)) (tileSize : Nat)
    (g : CsrOpenHypergraph O A) (inputs : Array R) : Option (Array R) := do
  guard (0 < tileSize)
  let ls ← parallelSsa g
  let s ← ssaInit g inputs
  let out ← evalWavefrontsMimd run tileSize ls s
  ssaArguments out g.t.table.toList

@[expose] def evalSsaSeq (run : A → Array R → Option (Array R))
    (g : CsrOpenHypergraph O A) (inputs : Array R) : Option (Array R) := do
  let ls ← parallelSsa g
  let s ← ssaInit g inputs
  let out ← evalSeq run (ls.toList.flatMap Array.toList) s
  ssaArguments out g.t.table.toList

theorem evalSsaMimd_eq_evalSsaSeq (run : A → Array R → Option (Array R)) (tileSize : Nat)
    (g : CsrOpenHypergraph O A) (inputs : Array R) (ht : 0 < tileSize) :
    evalSsaMimd run tileSize g inputs = evalSsaSeq run g inputs := by
  unfold evalSsaMimd evalSsaSeq
  have ok : (guard (0 < tileSize) : Option Unit) = some () := by simp [guard, ht]
  rw [ok]
  cases he : parallelSsa g with
  | none => rfl
  | some ls =>
    cases hs : ssaInit g inputs with
    | none => rfl
    | some s =>
      exact congrArg (fun x : Option (SsaStore R) => x.bind fun out => ssaArguments out g.t.table.toList)
        (evalWavefrontsMimd_eq_evalSeq run tileSize g ls s ht he)

end Aurora.Exec.OpenHypergraph

end
