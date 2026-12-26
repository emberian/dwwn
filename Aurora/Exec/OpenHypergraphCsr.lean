module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Exec.OpenHypergraphCsrInterface
import all Aurora.Prelude.ArrayInduction

set_option autoImplicit false

@[expose] public section
namespace Aurora.Exec.OpenHypergraph

open Aurora.Core

/-!
Finite tables, segmented relations and cospans following Wilson and Zanasi
(arXiv:2305.01041, Propositions 2.20 and 4.16). Boundaries and incidence
share one wire index space. Only this space is quotiented by composition.
-/

def checkAll (p : Nat → Bool) (a : Array Nat) : Bool :=
  a.foldl (fun acc x => acc && p x) true

def ffValid (f : FiniteFunction) : Bool :=
  checkAll (fun i => decide (i < f.target)) f.table

def ffRange (n : Nat) := Array.ofFn (fun i : Fin n => i.val)

theorem size_ffRange {n : Nat} : (ffRange n).size = n := Array.size_ofFn

def ffId (n : Nat) : FiniteFunction := ⟨ffRange n, n⟩

def ffGather (f g : FiniteFunction) : FiniteFunction :=
  ⟨f.table.map (fun i => g.table.getD i 0), g.target⟩

/-- Checked left-to-right composition. Reject malformed tables even when
the gather would only read their valid entries. -/
def ffComp (f g : FiniteFunction) : Option FiniteFunction :=
  if ffValid f && ffValid g && f.target == g.table.size then some (ffGather f g) else none

def ffInject0 (f : FiniteFunction) (n : Nat) : FiniteFunction :=
  ⟨f.table, f.target + n⟩

def ffInject1 (n : Nat) (f : FiniteFunction) : FiniteFunction :=
  ⟨f.table.map (n + ·), n + f.target⟩

def ffTensor (f g : FiniteFunction) : FiniteFunction :=
  ⟨f.table ++ (ffInject1 f.target g).table, f.target + g.target⟩

def ffCoproduct (f g : FiniteFunction) : Option FiniteFunction :=
  if ffValid f && ffValid g && f.target == g.target then
    some ⟨f.table ++ g.table, f.target⟩
  else none

/-- Destination of each row-major element after matrix transposition. -/
def ffTranspose (cols rows : Nat) : FiniteFunction :=
  ⟨(ffRange (cols * rows)).map (fun i => i % cols * rows + i / cols), cols * rows⟩

/-! ### Union by rank with path halving and first-occurrence component numbering -/

/-- The forest has at most `parent.size` links on any path. -/
def ffFind : Nat → Array Nat → Nat → Array Nat × Nat
  | 0, p, i => (p, i)
  | fuel+1, p, i =>
    let j := p.getD i i
    if j == i then (p, i)
    else
      let k := p.getD j j
      ffFind fuel (p.setIfInBounds i k) k

def ffCoequalizer (f g : FiniteFunction) : Option FiniteFunction := do
  guard (ffValid f && ffValid g && f.target == g.target && f.table.size == g.table.size)
  let n := f.target
  let mut p := ffRange n
  let mut rank := Array.replicate n 0
  for i in f.table, j in g.table do
    let (pi, a) := ffFind n p i
    let (pj, b) := ffFind n pi j
    p := pj
    if a != b then
      let ra := rank.getD a 0
      let rb := rank.getD b 0
      if ra < rb then
        p := p.setIfInBounds a b
      else
        p := p.setIfInBounds b a
        if ra == rb then rank := rank.setIfInBounds a (ra+1)
  let mut ids := Array.replicate n n
  let mut target := 0
  let mut table := Array.emptyWithCapacity n
  for i in ffRange n do
    let (pi, a) := ffFind n p i
    p := pi
    if ids.getD a n == n then
      ids := ids.setIfInBounds a target
      target := target + 1
    table := table.push (ids.getD a n)
  return ⟨table, target⟩

/-! ### Segmented multirelations -/

def icValid (r : IndexedCoproduct) : Bool :=
  ffValid r.values && r.lengths.sum == r.values.table.size

/-- Includes the final offset so empty rows require no special case. -/
def icOffsets (r : IndexedCoproduct) : Array Nat :=
  r.lengths.foldl (fun p len => p.push (p.back?.getD 0 + len)) #[0]

def icRows (r : IndexedCoproduct) : Array (Array Nat) :=
  (r.lengths.foldl (fun (acc : Nat × Array (Array Nat)) len =>
    (acc.1 + len, acc.2.push (r.values.table.extract acc.1 (acc.1+len)))) (0,#[])).2

/-- Substitute rows of `s` at all occurrences of their indices in `r`,
preserving multiplicity and order. -/
def icFlatmap (r s : IndexedCoproduct) : Option IndexedCoproduct := do
  guard (icValid r && icValid s && r.values.target == s.lengths.size)
  let p := icOffsets s
  let mut lengths := Array.emptyWithCapacity r.lengths.size
  let mut values := #[]
  let mut start := 0
  for len in r.lengths do
    let base := values.size
    values := r.values.table.foldl (fun acc j =>
      s.values.table.foldl Array.push acc (p.getD j 0) (p.getD (j+1) 0))
      values start (start+len)
    lengths := lengths.push (values.size - base)
    start := start + len
  return ⟨lengths, ⟨values, s.values.target⟩⟩

/-- A histogram for dense wire indices. -/
def wireCounts (n : Nat) (ids : Array Nat) : Array Nat :=
  ids.foldl (fun a i => a.modify i Nat.succ) (Array.replicate n 0)

/-- Stable counting scatter for the converse multirelation. The caller
checks `icValid` at the enclosing graph or flatmap boundary. -/
def icConverse (r : IndexedCoproduct) : IndexedCoproduct := Id.run do
  let lengths := wireCounts r.values.target r.values.table
  let mut cursor := icOffsets ⟨lengths, r.values⟩
  let mut values := Array.replicate r.values.table.size 0
  let mut start := 0
  let mut i := 0
  for len in r.lengths do
    for j in r.values.table.extract start (start+len) do
      let next := cursor.getD j 0
      values := values.setIfInBounds next i
      cursor := cursor.setIfInBounds j (next+1)
    start := start + len
    i := i + 1
  return ⟨lengths, ⟨values, r.lengths.size⟩⟩

def icTensor (r s : IndexedCoproduct) : IndexedCoproduct :=
  ⟨r.lengths ++ s.lengths, ffTensor r.values s.values⟩

/-! ### Strict cospans -/

variable {O A : Type}

def hgValid (g : CsrOpenHypergraph O A) : Bool :=
  ffValid g.s && ffValid g.t && icValid g.hs && icValid g.ht &&
  g.s.target == g.w.size && g.t.target == g.w.size &&
  g.hs.values.target == g.w.size && g.ht.values.target == g.w.size &&
  g.hs.lengths.size == g.x.size && g.ht.lengths.size == g.x.size

def hgId (w : Array O) : CsrOpenHypergraph O A :=
  let empty : IndexedCoproduct := ⟨#[], ⟨#[], w.size⟩⟩
  ⟨ffId w.size, ffId w.size, w, #[], empty, empty⟩

def hgTensor (f g : CsrOpenHypergraph O A) : CsrOpenHypergraph O A :=
  ⟨ffTensor f.s g.s, ffTensor f.t g.t, f.w ++ g.w, f.x ++ g.x,
   icTensor f.hs g.hs, icTensor f.ht g.ht⟩

/-- Factor the wire labels through the quotient, rejecting any disagreement
in a glued component. No default value for the label type is needed. -/
def hgQuotientLabels [DecidableEq O] (q : FiniteFunction) (w : Array O) :
    Option (Array O) := do
  guard (q.table.size == w.size)
  let mut labels := Array.emptyWithCapacity q.target
  for i in q.table, x in w do
    if i == labels.size then
      labels := labels.push x
    else
      guard (decide (labels[i]? = some x))
  guard (labels.size == q.target)
  return labels

def hgComp [DecidableEq O] (f g : CsrOpenHypergraph O A) :
    Option (CsrOpenHypergraph O A) := do
  guard (hgValid f && hgValid g)
  let q ← ffCoequalizer (ffInject0 f.t g.w.size) (ffInject1 f.w.size g.s)
  let s ← ffComp (ffInject0 f.s g.w.size) q
  let t ← ffComp (ffInject1 f.w.size g.t) q
  let h := hgTensor f g
  let w ← hgQuotientLabels q h.w
  let hs ← ffComp h.hs.values q
  let ht ← ffComp h.ht.values q
  return ⟨s, t, w, h.x, { h.hs with values := hs }, { h.ht with values := ht }⟩

/-! ### Linear ownership, including external ports -/

def wireWriters (g : CsrOpenHypergraph O A) : Array Nat :=
  g.s.table ++ g.ht.values.table

def wireReaders (g : CsrOpenHypergraph O A) : Array Nat :=
  g.hs.values.table ++ g.t.table

def checkIncidence (g : CsrOpenHypergraph O A) (ok : Nat → Nat → Bool) : Bool :=
  hgValid g &&
    let writes := wireCounts g.w.size (wireWriters g)
    let reads := wireCounts g.w.size (wireReaders g)
    checkAll (fun i => ok (writes.getD i 0) (reads.getD i 0)) (ffRange g.w.size)

/-- Strict open-hypergraph monogamy includes the boundary legs in both
degrees and requires every wire to be written and read exactly once. -/
def strictMonogamous (g : CsrOpenHypergraph O A) : Bool :=
  checkIncidence g fun w r => w == 1 && r == 1

def linearIncidence (writes reads : Nat) : Bool :=
  decide (reads ≤ writes) && decide (writes ≤ 1)

/-- Execution permits weakening. Every read has a producer, while unused
and isolated wires have zero demand. A copy reads *one* wire and writes
distinct new wires. Cycles are an independent scheduler check. -/
def monogamousHypergraphOk (g : CsrOpenHypergraph O A) : Bool :=
  checkIncidence g linearIncidence

/-- The demand on a physical wire is shared only when its single consumer
is a fan-out spider. Repetition of a wire ID never implements copying. -/
def spiderDemand {R : Type} (op : DiffHgOp R) (len out : Nat) : FIPGrade :=
  match op with
  | .copy k =>
    if len != 1 || out != k then .bot
    else if k > 1 then .omega else .linExact
  | .const _ | .scale _ | .mul | .add | .matVec _ _ _ => .linExact

private theorem spiderDemand_omega {R : Type} (op : DiffHgOp R) (len out : Nat)
    (h : spiderDemand op len out = .omega) :
    ∃ k, op = .copy k ∧ 1 < k ∧ len = 1 ∧ out = k := by
  cases op with
  | copy k =>
    simp only [spiderDemand] at h
    split at h
    · contradiction
    next hk =>
      split at h
      · rename_i hl
        simp only [Bool.or_eq_true, bne_iff_ne, not_or] at hk
        exact ⟨k, rfl, hl, Decidable.not_not.mp hk.1, Decidable.not_not.mp hk.2⟩
      · contradiction
  | const | scale | mul | matVec | add => contradiction

def rowContains (r : IndexedCoproduct) (offsets : Array Nat) (j i : Nat) : Bool :=
  r.values.table.any (· == i) (offsets.getD j 0) (offsets.getD (j+1) 0)

/-- After the incidence check there is at most one consumer. When the
consumer is an output port the demand is also exact. -/
def consumerDemand {R : Type} (g : CsrOpenHypergraph Unit (DiffHgOp R)) (i : Nat)
    (offsets : Array Nat) : Nat → FIPGrade
  | 0 => .linExact
  | j+1 =>
    if rowContains g.hs offsets j i then
      match g.x[j]? with
      | none => .bot
      | some op => spiderDemand op (g.hs.lengths.getD j 0) (g.ht.lengths.getD j 0)
    else consumerDemand g i offsets j

def wireFipGrade {R : Type} (g : CsrOpenHypergraph Unit (DiffHgOp R)) (i : Nat) :
    FIPGrade :=
  let nw := (wireWriters g).toList.count i
  let nr := (wireReaders g).toList.count i
  if hgValid g && decide (i < g.w.size) && linearIncidence nw nr then
    if nr == 0 then .zero else consumerDemand g i (icOffsets g.hs) g.x.size
  else .bot

/-- Duplication is legal only at a declared copy with one input, the
declared number of outputs, and a fan-out of at least two. -/
theorem wireFipGrade_omega_requires_copy {R : Type} (g : CsrOpenHypergraph Unit (DiffHgOp R))
    (i : Nat) (h : wireFipGrade g i = .omega) :
    (wireReaders g).toList.count i = 1 ∧ (wireWriters g).toList.count i = 1 ∧
    ∃ j k, g.x[j]? = some (.copy k) ∧ 1 < k ∧
      g.hs.lengths.getD j 0 = 1 ∧ g.ht.lengths.getD j 0 = k ∧
      rowContains g.hs (icOffsets g.hs) j i = true := by
  unfold wireFipGrade at h
  dsimp only at h
  split at h
  · rename_i hg
    split at h
    · contradiction
    next hn =>
      simp only [Bool.and_eq_true, linearIncidence, decide_eq_true_eq] at hg
      have hn' : 1 ≤ (wireReaders g).toList.count i :=
        Nat.pos_of_ne_zero (fun e => hn (by rw [e]; rfl))
      refine ⟨Nat.le_antisymm (Nat.le_trans hg.2.1 hg.2.2) hn',
        Nat.le_antisymm hg.2.2 (Nat.le_trans hn' hg.2.1), ?_⟩
      generalize g.x.size = n at h
      induction n with
      | zero => contradiction
      | succ n ih =>
        rw [consumerDemand] at h
        split at h
        · rename_i hr
          split at h
          · contradiction
          next op he =>
            obtain ⟨k, rfl, hl, hlen, hout⟩ := spiderDemand_omega _ _ _ h
            exact ⟨n, k, he, hl, hlen, hout, hr⟩
        · exact ih h
  · contradiction

/-! ### Finite-function category and symmetric monoidal interchange -/

private theorem checkAll_spec (p : Nat → Bool) (a : Array Nat) :
    checkAll p a = true ↔ ∀ x ∈ a, p x = true := by
  have h (xs : List Nat) (b : Bool) :
      xs.foldl (fun acc x => acc && p x) b = true ↔ b = true ∧ ∀ x ∈ xs, p x = true := by
    induction xs generalizing b with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons, ih, Bool.and_eq_true, and_assoc]
      simp only [List.forall_mem_cons]
  rw [checkAll, ← Array.foldl_toList, h]
  simp only [Array.mem_toList_iff, eq_self, true_and]

private theorem range_at {i n : Nat} (hi : i < (ffRange n).size) :
    (ffRange n)[i] = i := by
  exact Aurora.Prelude.arrayGetOfFn (f := fun j : Fin n => j.val) hi

private theorem range_mem {i n : Nat} : i ∈ ffRange n ↔ i < n := by
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp h
    rw [range_at]
    rwa [size_ffRange] at hj
  · intro h
    have hi : i < (ffRange n).size := by rwa [size_ffRange]
    exact Array.mem_iff_getElem.mpr ⟨i, hi, range_at hi⟩

/-- Keep map indexing constructive even when a proof is packed into a
runtime contract. -/
private theorem map_at (f : Nat → Nat) (xs : Array Nat) (i : Nat)
    (hi : i < (xs.map f).size) (hx : i < xs.size) : (xs.map f)[i] = f xs[i] := by
  have h (l : List Nat) (j : Nat) (hj : j < (l.map f).length) (hk : j < l.length) :
      (l.map f)[j] = f l[j] := by
    induction l generalizing j with
    | nil => exact (Nat.not_lt_zero _ hk).elim
    | cons x xs ih =>
      cases j with
      | zero => rfl
      | succ j => exact ih j (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hk)
  exact (List.get_of_eq (Array.toList_map (f := f) (xs := xs)) ⟨i, hi⟩).trans (h xs.toList i _ hx)

private theorem map_at_getD (f : Nat → Nat) (xs : Array Nat) (i : Nat) (hi : i < xs.size) :
    (xs.map f).getD i 0 = f (xs.getD i 0) := by
  have hs : i < (xs.map f).size := by rwa [Array.size_map]
  rw [← Array.getElem_eq_getD (h := hs), map_at f xs i hs hi, Array.getElem_eq_getD 0]

theorem ffValid_iff {f : FiniteFunction} :
    ffValid f = true ↔ ∀ i ∈ f.table, i < f.target := by
  simp only [ffValid, checkAll_spec, decide_eq_true_eq]

theorem ffId_valid (n : Nat) : ffValid (ffId n) = true :=
  ffValid_iff.mpr fun _ h => range_mem.mp h

theorem ffComp_iff {f g h : FiniteFunction} :
    ffComp f g = some h ↔
      ffValid f = true ∧ ffValid g = true ∧ f.target = g.table.size ∧ ffGather f g = h := by
  simp only [ffComp, Bool.and_eq_true, beq_iff_eq]
  split <;> simp_all

theorem ffGather_valid {f g : FiniteFunction} (hf : ffValid f = true) (hg : ffValid g = true)
    (size : f.target = g.table.size) : ffValid (ffGather f g) = true := by
  apply ffValid_iff.mpr
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp hy
  have h : x < g.table.size := size ▸ ffValid_iff.mp hf x hx
  apply ffValid_iff.mp hg
  rw [← Array.getElem_eq_getD (h := h)]
  exact Array.getElem_mem h

theorem ffComp_assoc (f g h fg gh : FiniteFunction)
    (hf : ffValid f = true) (hg : ffValid g = true) (hh : ffValid h = true)
    (hfg : ffComp f g = some fg) (hgh : ffComp g h = some gh) :
    ffComp fg h = ffComp f gh := by
  obtain ⟨_, _, s, rfl⟩ := ffComp_iff.mp hfg
  obtain ⟨_, _, t, rfl⟩ := ffComp_iff.mp hgh
  have d : f.target = (ffGather g h).table.size := by simp [ffGather, s]
  refine Eq.trans (ffComp_iff.mpr ⟨ffGather_valid hf hg s, hh, t, rfl⟩)
    (ffComp_iff.mpr ⟨hf, ffGather_valid hg hh t, d, ?_⟩).symm
  unfold ffGather
  simp only [FiniteFunction.mk.injEq, and_true, Array.map_map]
  apply Array.map_congr_left
  intro i hi
  have lt : i < g.table.size := s ▸ ffValid_iff.mp hf i hi
  exact map_at_getD _ _ _ lt

theorem ffComp_id_left (f : FiniteFunction) (hf : ffValid f = true) :
    ffComp (ffId f.table.size) f = some f := by
  refine ffComp_iff.mpr ⟨ffId_valid _, hf, rfl, ?_⟩
  suffices h : (ffRange f.table.size).map (fun i => f.table.getD i 0) = f.table from
    congrArg (fun t => FiniteFunction.mk t f.target) h
  apply Array.ext
  · rw [Array.size_map, size_ffRange]
  intro i hm hi
  have hr : i < (ffRange f.table.size).size := by rwa [size_ffRange]
  rw [map_at _ _ i hm hr, range_at, ← Array.getElem_eq_getD (h := hi)]

theorem ffComp_id_right (f : FiniteFunction) (hf : ffValid f = true) :
    ffComp f (ffId f.target) = some f := by
  refine ffComp_iff.mpr ⟨hf, ffId_valid _, (size_ffRange).symm, ?_⟩
  suffices h : f.table.map (fun i => (ffRange f.target).getD i 0) = f.table from
    congrArg (fun t => FiniteFunction.mk t f.target) h
  refine Eq.trans (Array.map_congr_left ?_) (Array.map_id f.table)
  intro i hi
  have lt : i < (ffRange f.target).size := by rw [size_ffRange]; exact ffValid_iff.mp hf i hi
  rw [← Array.getElem_eq_getD (h := lt), range_at, id_eq]

theorem ffTensor_valid {f g : FiniteFunction} (hf : ffValid f = true) (hg : ffValid g = true) :
    ffValid (ffTensor f g) = true := by
  apply ffValid_iff.mpr
  intro i h
  rcases Array.mem_append.mp h with h | h
  · exact Nat.lt_add_right _ (ffValid_iff.mp hf i h)
  · obtain ⟨j, hj, rfl⟩ := Array.mem_map.mp h
    exact Nat.add_lt_add_left (ffValid_iff.mp hg j hj) _

theorem ffTensor_id (m n : Nat) : ffTensor (ffId m) (ffId n) = ffId (m+n) := by
  suffices eq : ffRange m ++ (ffRange n).map (m + ·) = ffRange (m+n) from
    congrArg (fun a => FiniteFunction.mk a (m+n)) eq
  apply Array.ext
  · rw [Array.size_append, Array.size_map, size_ffRange, size_ffRange, size_ffRange]
  intro i h _
  rw [range_at]
  cases Nat.lt_or_ge i (ffRange m).size with
  | inl lt => rw [Array.getElem_append_left lt, range_at]
  | inr ge =>
    rw [Array.getElem_append_right ge]
    have hi := Nat.sub_lt_left_of_lt_add ge (Array.size_append .. ▸ h)
    have lt : i - (ffRange m).size < (ffRange n).size := by rwa [Array.size_map] at hi
    rw [map_at _ _ _ hi lt, range_at]
    rw [size_ffRange] at ge ⊢
    exact Nat.add_sub_of_le ge

theorem ffTensor_functoriality (f g h k fg hk : FiniteFunction)
    (hfg : ffComp f g = some fg) (hhk : ffComp h k = some hk) :
    ffComp (ffTensor f h) (ffTensor g k) = some (ffTensor fg hk) := by
  obtain ⟨hf, hg, s, rfl⟩ := ffComp_iff.mp hfg
  obtain ⟨hh, hkv, t, rfl⟩ := ffComp_iff.mp hhk
  refine ffComp_iff.mpr ⟨ffTensor_valid hf hh, ffTensor_valid hg hkv, ?_, ?_⟩
  · simp only [ffTensor, ffInject1, Array.size_append, Array.size_map, s, t]
  simp only [ffGather, ffTensor, ffInject1, FiniteFunction.mk.injEq, and_true, Array.map_append,
    Array.map_map]
  refine congr (congrArg (fun a : Array Nat => (a ++ ·) : Array Nat → Array Nat → Array Nat) ?_) ?_
  · apply Array.map_congr_left
    intro i hi
    have lt : i < g.table.size := s ▸ ffValid_iff.mp hf i hi
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append_left lt]
  · apply Array.map_congr_left
    intro i hi
    have lt : i < k.table.size := t ▸ ffValid_iff.mp hh i hi
    simp only [Function.comp_apply, s]
    let a := k.table.map (g.target + ·)
    have h : g.table.size + i < (g.table ++ a).size := by
      rw [Array.size_append, show a.size = k.table.size from Array.size_map]
      exact Nat.add_lt_add_left lt _
    have ha : i < a.size := by rw [show a.size = k.table.size from Array.size_map]; exact lt
    rw [← Array.getElem_eq_getD (h := h), Array.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    exact (map_at _ _ i ha lt).trans (congrArg (g.target + ·) (Array.getElem_eq_getD 0))

/-! ### Histogram soundness and wire access budgets -/

private theorem count_fold (xs : List Nat) (i : Nat) (a : Array Nat) (hi : i < a.size) :
    (xs.foldl (fun b j => b.modify j Nat.succ) a).getD i 0 =
      a.getD i 0 + xs.count i := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih _ (by simpa only [Array.size_modify] using hi)]
    by_cases hx : x = i
    · subst x
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, ite_true,
        getElem?_pos a i hi, Option.map_some, Option.getD_some, List.count_cons_self,
        Nat.succ_add, Nat.add_succ]
    · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, ite_eq_right hx,
        List.count_cons_of_ne hx]

theorem wireCounts_eq (n : Nat) (ids : Array Nat) (i : Nat) (hi : i < n) :
    (wireCounts n ids).getD i 0 = ids.toList.count i := by
  unfold wireCounts
  rw [← Array.foldl_toList, count_fold _ _ _ (by simpa using hi)]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate,
    ite_eq_left hi, Option.getD_some, Nat.zero_add]

/-- Linear-time certificate of port cancellation, including repeated ports.
Both lists must be in bounds to prevent an out-of-range wire disappearing. -/
def wirePerm (n : Nat) (xs ys : List Nat) : Bool :=
  let a := wireCounts n xs.toArray
  let b := wireCounts n ys.toArray
  xs.all (· < n) && ys.all (· < n) &&
    checkAll (fun i => a.getD i 0 == b.getD i 0) (ffRange n)

private theorem hgPerm_to_front (x : Nat) {ys : List Nat} (h : x ∈ ys) :
    ∃ zs, ys.Perm (x :: zs) := by
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    cases List.mem_cons.mp h with
    | inl he => subst y; exact ⟨ys, .refl _⟩
    | inr hm =>
      obtain ⟨zs, hp⟩ := ih hm
      exact ⟨y :: zs, (hp.cons y).trans (.swap _ _ _)⟩

private theorem hgPerm_of_count {xs ys : List Nat} (h : ∀ n, xs.count n = ys.count n) : xs.Perm ys := by
  letI : LawfulBEq Nat := {
    rfl := by intro x; exact decide_eq_true (rfl : x = x)
    eq_of_beq := by intro x y h; exact of_decide_eq_true h
  }
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons y ys =>
      have hzero := h y
      rw [List.count_nil, List.count_cons_self] at hzero
      exact False.elim (Nat.zero_ne_add_one _ hzero)
  | cons x xs ih =>
    have hx : x ∈ ys := List.count_pos_iff.mp (by rw [← h x, List.count_cons_self]; exact Nat.zero_lt_succ _)
    obtain ⟨zs, hp⟩ := hgPerm_to_front x hx
    refine ((ih (ys := zs) ?_).cons x).trans hp.symm
    intro n
    have hn := (h n).trans (hp.count_eq n)
    rw [List.count_cons, List.count_cons] at hn
    exact Nat.add_right_cancel hn

theorem wirePerm_sound (n : Nat) (xs ys : List Nat) (ok : wirePerm n xs ys = true) :
    xs.Perm ys := by
  letI : LawfulBEq Nat := {
    rfl := by intro x; exact decide_eq_true (rfl : x = x)
    eq_of_beq := by intro x y h; exact of_decide_eq_true h
  }
  simp only [wirePerm, Bool.and_eq_true, List.all_eq_true, checkAll_spec, range_mem,
    decide_eq_true_eq, beq_iff_eq] at ok
  refine hgPerm_of_count fun i => ?_
  by_cases hi : i < n
  · have h := ok.2 i hi
    simpa only [wireCounts_eq _ _ _ hi, List.toList_toArray] using h
  · rw [List.count_eq_zero_of_not_mem (fun h => hi (ok.1.1 i h)),
        List.count_eq_zero_of_not_mem (fun h => hi (ok.1.2 i h))]

theorem hgValid_wire_bounds (g : CsrOpenHypergraph O A) (ok : hgValid g = true) :
    (∀ i ∈ wireWriters g, i < g.w.size) ∧ (∀ i ∈ wireReaders g, i < g.w.size) := by
  simp only [hgValid, icValid, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, ht⟩, hsrc, _⟩, hout, _⟩, s⟩, t⟩, src⟩, out⟩, _⟩, _⟩ := ok
  constructor
  · intro i h
    rcases Array.mem_append.mp h with h | h
    · exact s ▸ ffValid_iff.mp hs _ h
    · exact out ▸ ffValid_iff.mp hout _ h
  · intro i h
    rcases Array.mem_append.mp h with h | h
    · exact src ▸ ffValid_iff.mp hsrc _ h
    · exact t ▸ ffValid_iff.mp ht _ h

/-- Access counts include every port occurrence, so two uses by the same
operation count twice, as does a read followed by a boundary extraction. -/
theorem monogamous_incidence (g : CsrOpenHypergraph O A) (ok : monogamousHypergraphOk g = true)
    (i : Nat) : (wireReaders g).toList.count i ≤ (wireWriters g).toList.count i ∧
      (wireWriters g).toList.count i ≤ 1 := by
  simp only [monogamousHypergraphOk, checkIncidence, linearIncidence, Bool.and_eq_true, checkAll_spec,
    range_mem, decide_eq_true_eq] at ok
  cases Nat.lt_or_ge i g.w.size with
  | inl hi =>
    rw [← wireCounts_eq _ _ _ hi, ← wireCounts_eq _ _ _ hi]
    exact ok.2 i hi
  | inr ge =>
    obtain ⟨hw, hr⟩ := hgValid_wire_bounds g ok.1
    have w : i ∉ (wireWriters g).toList :=
      fun hi => Nat.not_lt_of_ge ge (hw i (Array.mem_toList_iff.mp hi))
    have r : i ∉ (wireReaders g).toList :=
      fun hi => Nat.not_lt_of_ge ge (hr i (Array.mem_toList_iff.mp hi))
    rw [List.count_eq_zero_of_not_mem w, List.count_eq_zero_of_not_mem r]
    exact ⟨Nat.le_refl _, Nat.zero_le _⟩

/-- In any ordering of the operation rows, no wire can be popped twice or
assigned twice. Fan-out is therefore possible only by producing fresh
physical wires, including the outputs of an explicit `copy`. -/
theorem monogamous_no_double_read_or_write (g : CsrOpenHypergraph O A)
    (ok : monogamousHypergraphOk g = true) :
    (wireReaders g).toList.Nodup ∧ (wireWriters g).toList.Nodup := by
  constructor
  · refine List.nodup_iff_count.mpr fun i => ?_
    obtain ⟨h, k⟩ := monogamous_incidence g ok i
    exact Nat.le_trans h k
  · exact List.nodup_iff_count.mpr fun i => (monogamous_incidence g ok i).2

theorem strictMonogamous_implies_monogamous (g : CsrOpenHypergraph O A)
    (ok : strictMonogamous g = true) : monogamousHypergraphOk g = true := by
  simp only [strictMonogamous, monogamousHypergraphOk, checkIncidence, linearIncidence, Bool.and_eq_true,
    checkAll_spec, beq_iff_eq, decide_eq_true_eq] at ok ⊢
  refine ⟨ok.1, fun i hi => ?_⟩
  obtain ⟨hw, hr⟩ := ok.2 i hi
  rw [hw, hr]
  exact ⟨Nat.le_refl _, Nat.le_refl _⟩

end Aurora.Exec.OpenHypergraph
end
