module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.OS.Blender.SceneAndAffordance

/-!
A first-order push machine following the clock split of Bahr, §4.2, and
the indexed prefix of Graulund et al., §2. The frame callback is the
workspace's existing widget update. The only captured data surviving
scheduling are immutable words. Cached masks avoid a discovery walk.

Projection ranks are topological numbers, not layers. A change to two
parents is therefore seen by their child in one call to its read tree.
-/
public section

namespace Aurora.OS.BlenderGrove

open Aurora.Core Aurora.Core.Umem

/-- Existential arrival. The payload's type can depend on the firing channel. -/
abbrev LaterChan (Ch : Type) (A : Ch → Type) := Sigma A

abbrev ClockId := Fin 64

structure ClockInput where
  tick : Nat
  delta : UInt64

abbrev Arrival := LaterChan ClockId (fun _ => ClockInput)

abbrev OwnedPane := {w : WidgetSurface // w.grade = .uniq}

/-- A clock subscription mask is computed once when a pane is mounted.
Branch indices are unions by construction. -/
inductive WidgetTree : BitVec 64 → Type where
  | pane (channels : BitVec 64) (w : OwnedPane) : WidgetTree channels
  | split {a b : BitVec 64} (left : WidgetTree a) (right : WidgetTree b) :
      WidgetTree (a ||| b)

/-- The prefix records the boundary of the previous frame at the event.
It carries no reference to the previous mutable surface. -/
structure FramePrefix where
  surfaceId : Nat
  throughRevision : Nat
  tick : Nat

structure PaneStep (mask : BitVec 64) where
  next : WidgetTree mask
  prefixes : List FramePrefix
  visited : Nat

@[expose] def advancePane (w : OwnedPane) (input : ClockInput) : OwnedPane :=
  ⟨applyWidgetEvent w.val ⟨w.val.surfaceId, input.delta⟩, by
    rw [applyWidgetEvent_spec, ite_eq_left ⟨w.property, rfl⟩]
    exact w.property⟩

theorem advancePane_advances (w : OwnedPane) (input : ClockInput) :
    (advancePane w input).val.stepsExecuted = w.val.stepsExecuted + 1 ∧
    (advancePane w input).val.frameRevision = w.val.frameRevision + 1 ∧
    (advancePane w input).val.surfaceId = w.val.surfaceId := by
  simp only [advancePane, applyWidgetEvent_spec, w.property, and_self, ↓reduceIte]

/-- On a miss only the cached mask is tested. No child is visited.
The split result preserves the subscription index for subsequent pushes. -/
@[expose] def splitWidgetAtClock (ev : Arrival) :
    {mask : BitVec 64} → WidgetTree mask → PaneStep mask
  | _, .pane cs w =>
      if cs.getLsbD ev.fst.val then
        ⟨.pane cs (advancePane w ev.snd),
          [⟨w.val.surfaceId, w.val.frameRevision, ev.snd.tick⟩], 1⟩
      else ⟨.pane cs w, [], 0⟩
  | _, .split (a := a) (b := b) l r =>
      if (a ||| b).getLsbD ev.fst.val then
        let x := splitWidgetAtClock ev l
        let y := splitWidgetAtClock ev r
        ⟨.split x.next y.next, x.prefixes ++ y.prefixes, 1 + x.visited + y.visited⟩
      else ⟨.split l r, [], 0⟩

theorem unsubscribed_pane_zero_steps {mask : BitVec 64} (t : WidgetTree mask)
    (ev : Arrival) (miss : mask.getLsbD ev.fst.val = false) :
    splitWidgetAtClock ev t = ⟨t, [], 0⟩ := by
  cases t <;> simp only [splitWidgetAtClock, miss, Bool.false_eq_true, ↓reduceIte]

/-- The reference traversal inspects every leaf. It is used only for specifying
the implementation, including leaves below skipped branches. -/
@[expose] def WidgetTree.updated (ev : Arrival) :
    {mask : BitVec 64} → WidgetTree mask → WidgetTree mask
  | _, .pane m w => .pane m (if m.getLsbD ev.fst.val then advancePane w ev.snd else w)
  | _, .split l r => .split (l.updated ev) (r.updated ev)

theorem splitWidgetAtClock_exact {mask : BitVec 64} (t : WidgetTree mask) (ev : Arrival) :
    (splitWidgetAtClock ev t).next = t.updated ev := by
  induction t with
  | pane m w =>
    cases h : m.getLsbD ev.fst.val <;>
      simp only [splitWidgetAtClock, WidgetTree.updated, h, Bool.false_eq_true, ↓reduceIte]
  | @split a b l r il ir =>
    cases h : (a ||| b).getLsbD ev.fst.val with
    | true => simp only [splitWidgetAtClock, WidgetTree.updated, h, ↓reduceIte, il, ir]
    | false =>
      rw [unsubscribed_pane_zero_steps _ _ h, WidgetTree.updated, ← il, ← ir]
      rw [BitVec.getLsbD_or, Bool.or_eq_false_iff] at h
      rw [unsubscribed_pane_zero_steps _ _ h.1, unsubscribed_pane_zero_steps _ _ h.2]

/-- Source environments may mention a frame from any epoch. A boxed
environment contains just the stable data accepted by the closure lock. -/
inductive FrameCapture where
  | stable (bias : UInt64)
  | mutableFrame (epoch : Nat) (surface : OwnedPane)

structure LaterBox where
  clock : ClockId
  bias : UInt64
  deriving DecidableEq

@[expose] def laterBox (clock : ClockId) : FrameCapture → Option LaterBox
  | .stable bias => some ⟨clock, bias⟩
  | .mutableFrame _ w =>
      if FIPGrade.omega.mul w.val.grade = .bot then none
      else some ⟨clock, w.val.pixelChecksum⟩

theorem later_box_rejects_unboxed_past_heap_capture (clock : ClockId) (epoch : Nat)
    (w : OwnedPane) : laterBox clock (.mutableFrame epoch w) = none := by
  rw [laterBox, ite_eq_left (lambdaWidget_uniq_surface_closure_locked w.val w.property)]

/-- Each clock owns a queue. Output consumes its now-heap and creates
no references back into that heap. Other queues stay asleep. -/
abbrev ClockHeap := Vector (List UInt64) 64

@[expose] def LaterBox.schedule (b : LaterBox) (heap : ClockHeap) : ClockHeap :=
  heap.set b.clock.val (b.bias :: heap[b.clock.val]) b.clock.isLt

@[expose] def fireClock {m : BitVec 64} (ev : Arrival) (heap : ClockHeap)
    (t : WidgetTree m) : PaneStep m × ClockHeap :=
  let input := { ev.snd with delta := heap[ev.fst.val].foldl (· + ·) ev.snd.delta }
  (splitWidgetAtClock ⟨ev.fst, input⟩ t, heap.set ev.fst.val [] ev.fst.isLt)

/-- Queueing one stable value on the firing clock is observationally
equivalent to adding it to the incoming event before the whole turn. -/
theorem scheduled_bias_consumed {m : BitVec 64} (c : ClockId) (input : ClockInput)
    (bias : UInt64) (heap : ClockHeap) (t : WidgetTree m) :
    let box : LaterBox := ⟨c, bias⟩
    laterBox c (.stable bias) = some box ∧
    fireClock ⟨c, input⟩ (box.schedule heap) t =
      fireClock ⟨c, {input with delta := input.delta + bias}⟩ heap t := by
  refine ⟨rfl, ?_⟩
  simp [fireClock, LaterBox.schedule]

theorem fireClock_collects_only_now {m : BitVec 64} (ev : Arrival) (heap : ClockHeap)
    (t : WidgetTree m) (c : ClockId) :
    (fireClock ev heap t).2[c.val] = if c.val = ev.fst.val then [] else heap[c.val] := by
  simp only [fireClock, Vector.getElem_set, eq_comm]

/-! ## Ranked incremental evaluation -/

/-- Raw reads are nibble paths. Derived reads refer to earlier projection IDs. -/
abbrev ViewKey := Sum NibPath Nat
abbrev ViewEntry := EvalProjectionEntry ViewKey UInt64 UInt64
abbrev ViewGraph := EvalDepGraph ViewKey UInt64 UInt64
abbrev ViewState := ViewKey → UInt64

@[expose] def RankedRead (e : ViewEntry) : Prop :=
  ∀ (s : ViewState) (j : Nat), Sum.inr j ∈ (e.spec.evalWithLog s).2 → j < e.projId

@[expose] def Current (s : ViewState) (e : ViewEntry) : Prop :=
  (e.cachedOut, e.readKeys) = e.spec.evalWithLog s ∧ s (.inr e.projId) = e.cachedOut

structure SupportSheaf where
  graph : ViewGraph
  sorted : graph.evalCache.Pairwise (fun x y => x.projId < y.projId)
  ranked : ∀ e ∈ graph.evalCache, RankedRead e
  current : ∀ e ∈ graph.evalCache, Current graph.origGraph e

namespace SupportSheaf

/-- A dirty parent can change which branch a child reads. Rebuild *both*
the value and log. A clean hit executes no projection code. -/
@[expose] def dirty (old fresh : ViewState) (e : ViewEntry) : Bool :=
  e.readKeys.any (fun k => old k != fresh k)

@[expose] def refresh (old fresh : ViewState) (e : ViewEntry) : ViewEntry :=
  if dirty old fresh e then
    let (out, log) := e.spec.evalWithLog fresh
    { e with cachedOut := out, readKeys := log }
  else e

theorem refresh_spec (old fresh : ViewState) (e : ViewEntry) (h : Current old e) :
    let n := refresh old fresh e
    n.projId = e.projId ∧ n.spec = e.spec ∧
      (n.cachedOut, n.readKeys) = e.spec.evalWithLog fresh := by
  dsimp only [refresh]
  split
  · exact ⟨rfl, rfl, rfl⟩
  · rename_i clean
    refine ⟨rfl, rfl, h.1.trans (recordedProjection_frame_invariance _ _ _ ?_)⟩
    intro k hk
    rw [← h.1] at hk
    by_cases eq : old k = fresh k
    · exact eq
    · exact False.elim (clean (List.any_eq_true.mpr ⟨k, hk, bne_iff_ne.mpr eq⟩))

structure Turn where
  graph : ViewGraph
  executed : List Nat

@[expose] def propagate (old : ViewState) : List ViewEntry → ViewState → Turn
  | [], s => ⟨⟨s, []⟩, []⟩
  | e :: es, s =>
      let n := refresh old s e
      let tail := propagate old es (Aurora.Prelude.updateKey s (.inr e.projId) n.cachedOut)
      ⟨⟨tail.graph.origGraph, n :: tail.graph.evalCache⟩,
        if dirty old s e then e.projId :: tail.executed else tail.executed⟩

@[expose] def turn (s : SupportSheaf) (mutated : SupportSet) (fresh : NibPath → UInt64) : Turn :=
  propagate s.graph.origGraph s.graph.evalCache fun k =>
    match k with
    | .inl p => if pathSelected mutated p then fresh p else s.graph.origGraph k
    | .inr _ => s.graph.origGraph k

/-- Later nodes cannot overwrite a raw read or a previous projection. -/
theorem propagate_frame (old : ViewState) (es : List ViewEntry) (s : ViewState) (k : ViewKey)
    (free : ∀ e ∈ es, k ≠ .inr e.projId) :
    (propagate old es s).graph.origGraph k = s k := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [propagate]
    dsimp only
    rw [ih _ (fun f hf => free f (.tail _ hf)), Aurora.Prelude.updateKey, ite_eq_right (free e (.head _))]

theorem propagate_trace (old : ViewState) (es : List ViewEntry) (s : ViewState) :
    (propagate old es s).executed.Sublist (es.map (·.projId)) := by
  induction es generalizing s with
  | nil => exact .slnil
  | cons e es ih =>
    rw [propagate, List.map_cons]
    dsimp only
    split
    · exact .cons_cons _ (ih _)
    · exact .cons _ (ih _)

theorem propagate_current (old : ViewState) (es : List ViewEntry) (s : ViewState)
    (sorted : es.Pairwise (fun x y => x.projId < y.projId))
    (ranked : ∀ e ∈ es, RankedRead e) (current : ∀ e ∈ es, Current old e) :
    let g := (propagate old es s).graph
    ∀ e ∈ g.evalCache, Current g.origGraph e := by
  induction es generalizing s with
  | nil => simp only [propagate, List.not_mem_nil, false_implies, implies_true]
  | cons e es ih =>
    obtain ⟨lt, tail⟩ := List.pairwise_cons.mp sorted
    let n := refresh old s e
    let next := Aurora.Prelude.updateKey s (Sum.inr e.projId) n.cachedOut
    let final := (propagate old es next).graph.origGraph
    obtain ⟨idEq, specEq, exactLog⟩ := refresh_spec old s e (current e (.head _))
    intro g f hf
    change f ∈ n :: (propagate old es next).graph.evalCache at hf
    rcases List.mem_cons.mp hf with he | he
    · subst f
      change Current final n
      unfold Current
      rw [show n.projId = _ from idEq, show n.spec = _ from specEq]
      constructor
      · refine exactLog.trans (recordedProjection_frame_invariance _ _ _ ?_)
        intro k hk
        have diff : ∀ i, e.projId ≤ i → k ≠ .inr i := by
          intro i hi he
          subst k
          exact Nat.not_lt_of_ge hi (ranked e (.head _) s i hk)
        unfold final
        rw [propagate_frame _ _ _ _ (fun x hx => diff _ (Nat.le_of_lt (lt x hx)))]
        exact (ite_eq_right (diff _ (Nat.le_refl _))).symm
      · unfold final
        rw [propagate_frame _ _ _ _ (fun x hx h => Nat.ne_of_lt (lt x hx) (Sum.inr.inj h))]
        exact ite_eq_left rfl
    · exact ih next tail (fun x hx => ranked x (.tail _ hx))
        (fun x hx => current x (.tail _ hx)) _ he

end SupportSheaf

/-- The trace is strictly increasing, hence duplicate-free, and each
cached output and dynamic footprint agrees with *the final state*, even
when two parents in a diamond were invalidated together. -/
theorem supportSheaf_diamond_glitch_free_single_eval (s : SupportSheaf) (mutated : SupportSet)
    (fresh : NibPath → UInt64) :
    let t := s.turn mutated fresh
    t.executed.Pairwise (· < ·) ∧ t.executed.Nodup ∧
      ∀ e ∈ t.graph.evalCache, Current t.graph.origGraph e := by
  intro t
  have strict : t.executed.Pairwise (· < ·) :=
    (List.pairwise_map.mpr s.sorted).sublist (SupportSheaf.propagate_trace _ _ _)
  exact ⟨strict, strict.imp Nat.ne_of_lt,
    SupportSheaf.propagate_current _ _ _ s.sorted s.ranked s.current⟩

namespace SupportSheaf

/-- A push cannot discard a projection or substitute a different program.
Consequently the resulting cache is itself ready for the next turn. -/
theorem propagate_plan (old : ViewState) (es : List ViewEntry) (s : ViewState)
    (current : ∀ e ∈ es, Current old e) :
    let cache := (propagate old es s).graph.evalCache
    cache.map (·.projId) = es.map (·.projId) ∧
      ∀ n ∈ cache, ∃ e ∈ es, n.projId = e.projId ∧ n.spec = e.spec := by
  induction es generalizing s with
  | nil => exact ⟨rfl, fun _ h => nomatch h⟩
  | cons e es ih =>
    let next := Aurora.Prelude.updateKey s (Sum.inr e.projId) (refresh old s e).cachedOut
    obtain ⟨ids, same⟩ := ih next (fun x hx => current x (.tail _ hx))
    obtain ⟨idEq, specEq, _⟩ := refresh_spec old s e (current e (.head _))
    constructor
    · change (refresh old s e).projId :: (propagate old es next).graph.evalCache.map (·.projId) =
        e.projId :: es.map (·.projId)
      rw [idEq, ids]
    · intro n hn
      change n ∈ refresh old s e :: (propagate old es next).graph.evalCache at hn
      rcases List.mem_cons.mp hn with eq | mem
      · subst n
        exact ⟨e, .head _, idEq, specEq⟩
      · obtain ⟨x, hx, h⟩ := same n mem
        exact ⟨x, .tail _ hx, h⟩

@[expose] def advance (s : SupportSheaf) (mutated : SupportSet) (fresh : NibPath → UInt64) :
    SupportSheaf where
  graph := (s.turn mutated fresh).graph
  sorted := by
    apply (List.pairwise_map (f := fun e : ViewEntry => e.projId) (R := (· < ·))).mp
    unfold turn
    rw [(propagate_plan _ _ _ s.current).1]
    exact List.pairwise_map.mpr s.sorted
  ranked := by
    unfold turn
    intro n hn
    obtain ⟨e, he, eid, spec⟩ := (propagate_plan _ _ _ s.current).2 n hn
    unfold RankedRead
    rw [eid, spec]
    exact s.ranked e he
  current := (supportSheaf_diamond_glitch_free_single_eval s mutated fresh).2.2

/-- Materialize the current derived layer over a standalone snapshot.
Only the latest cache and snapshot survive this call. In particular the
returned function does not reference the sequence of earlier patches. -/
@[expose] def materialize (base : ViewState) : List ViewEntry → ViewState
  | [] => base
  | e :: es => Aurora.Prelude.updateKey (materialize base es) (.inr e.projId) e.cachedOut

/-- The complete snapshot supplies the raw scene and any externally managed
keys. It need not provide any of the derived cells being materialized. -/
theorem materialize_eq (base s : ViewState) (es : List ViewEntry)
    (current : ∀ e ∈ es, Current s e) (k : ViewKey)
    (outside : (∀ e ∈ es, k ≠ .inr e.projId) → base k = s k) :
    materialize base es k = s k := by
  induction es with
  | nil => exact outside (by simp)
  | cons e es ih =>
    rw [materialize, Aurora.Prelude.updateKey]
    split
    · next eq => rw [eq]; exact (current e (.head _)).2.symm
    · next ne =>
      apply ih (fun x hx => current x (.tail _ hx))
      intro free
      apply outside
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · subst x; exact ne
      · exact free x h

/-- Use on the turn boundary after installing a complete immutable snapshot.
Keeping a chain of temporary functional updates would instead retain all
past snapshots. The snapshot and projection programs must themselves own
no references to retired snapshots. -/
@[expose] def rebase (s : SupportSheaf) (base : ViewState)
    (h : ∀ k, (∀ e ∈ s.graph.evalCache, k ≠ .inr e.projId) → base k = s.graph.origGraph k) :
    SupportSheaf where
  graph := ⟨materialize base s.graph.evalCache, s.graph.evalCache⟩
  sorted := s.sorted
  ranked := s.ranked
  current := by
    change ∀ e ∈ s.graph.evalCache, Current (materialize base s.graph.evalCache) e
    rw [show materialize base s.graph.evalCache = s.graph.origGraph from
      funext (fun k => materialize_eq base _ _ s.current k (h k))]
    exact s.current

/-- A diamond rooted at one scene cell. Both parents change together.
The join computes their sum and exposes a mixed-state glitch if refreshed
before both branches. -/
@[expose] def diamond : SupportSheaf where
  graph := ⟨fun _ => 0, [
    ⟨1, [.inl [4]], 0, ⟨.read (.inl [4]) .ret⟩⟩,
    ⟨2, [.inl [4]], 0, ⟨.read (.inl [4]) fun x => .ret (2 * x)⟩⟩,
    ⟨3, [.inr 1, .inr 2], 0,
      ⟨.read (.inr 1) fun x => .read (.inr 2) fun y => .ret (x + y)⟩⟩]⟩
  sorted := by simp [List.pairwise_cons]
  ranked := by
    intro e he s j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;>
      simp [MonotoneRecordedProjection.evalWithLog, ReadTree.evalWithLog] at hj
    rcases hj with rfl | rfl <;> decide
  current := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- Both scheduler preconditions hold simultaneously for the diamond join. -/
theorem diamond_join_witness :
    ∃ e : ViewEntry, e.projId = 3 ∧ e.readKeys = [.inr 1, .inr 2] ∧
      RankedRead e ∧ Current diamond.graph.origGraph e := by
  have join : 2 < diamond.graph.evalCache.length := by decide
  have present := List.getElem_mem join
  exact ⟨diamond.graph.evalCache[2], rfl, rfl, diamond.ranked _ present, diamond.current _ present⟩

theorem two_turn_diamond :
    let first := diamond.turn [[4]] (fun _ => 7)
    let next := diamond.advance [[4]] (fun _ => 7)
    first.executed = [1, 2, 3] ∧ first.graph.origGraph (.inr 3) = 21 ∧
    (next.turn [[5]] (fun _ => 42)).executed = [] ∧
    (next.turn [[]] (fun _ => 9)).graph.origGraph (.inr 3) = 27 := by
  decide

end SupportSheaf

/-! ## Thin-client replay

The logical support index commits raw scene words and the ranked view
cache in separate namespaces. Its binary paths are distinct from the
physical guarded radix tree. The host must publish a consistent index for
the scene. The combined stamp binds both roots, while replay checks the
projection computation over the indexed observations. The verifier takes a trusted projection
program and ID, never a purported program from the receipt. It consumes the
ordered openings as it executes the program, so switching an adaptive branch
also changes which leaf must be authenticated next.
-/

open Aurora.Prelude (Digest384 MerkleStep384 verifyMerklePath384 CollisionBetween
  merkleInputs verifyMerklePath_binding_on_paths digest384Eq digest384Eq_eq_true_iff)

structure ViewOpening where
  word : UInt64
  path : List MerkleStep384

structure DerivedCell where
  projId : Nat
  rendered : UInt64
  inputs : List ViewOpening

namespace DerivedCell

abbrev Compressor := Digest384 → Digest384 → Digest384

/-- Prefix-free addresses. The root distinguishes scene from view cache;
each address element carries a continuation bit, terminated by false.
Merkle steps run from the leaf back to the root. -/
@[expose] def directions : ViewKey → List Bool
  | .inl p =>
    (false :: (p.flatMap fun i =>
      [true, i.val.testBit 3, i.val.testBit 2, i.val.testBit 1, i.val.testBit 0]) ++ [false]).reverse
  | .inr i =>
    (true :: ((List.range (i.log2 + 1)).flatMap fun j => [true, i.testBit j]) ++ [false]).reverse

@[expose] def leaf (v : UInt64) : Digest384 := ⟨v, 0, 0, 0, 0, 0x56494557⟩

@[expose] def opens (H : Compressor) (supportIndex : Digest384) (k : ViewKey) (o : ViewOpening) :
    Bool :=
  decide (o.path.map MerkleStep384.isRight = directions k) &&
    verifyMerklePath384 H (leaf o.word) supportIndex o.path

@[expose] def replay (H : Compressor) (supportIndex : Digest384) :
    ReadTree ViewKey UInt64 UInt64 → List ViewOpening → Option UInt64
  | .ret out, [] => some out
  | .ret _, _ :: _ => none
  | .read _ _, [] => none
  | .read k cont, o :: os =>
      if opens H supportIndex k o then replay H supportIndex (cont o.word) os else none

@[expose] def verify (H : Compressor) (supportIndex : Digest384) (id : Nat)
    (program : ReadTree ViewKey UInt64 UInt64) (r : DerivedCell) : Bool :=
  decide (r.projId = id) && decide (replay H supportIndex program r.inputs = some r.rendered)

/-- Emission uses the cached read log, with no second projection evaluation. -/
@[expose] def emit (s : ViewState) (proof : ViewKey → List MerkleStep384)
    (e : ViewEntry) : DerivedCell :=
  ⟨e.projId, e.cachedOut, e.readKeys.map (fun k => ⟨s k, proof k⟩)⟩

theorem replay_complete (H : Compressor) (root : Digest384)
    (s : ViewState) (proof : ViewKey → List MerkleStep384) (t : ReadTree ViewKey UInt64 UInt64)
    (ok : ∀ k ∈ (t.evalWithLog s).2, opens H root k ⟨s k, proof k⟩ = true) :
    replay H root t ((t.evalWithLog s).2.map (fun k => ⟨s k, proof k⟩)) =
      some (t.evalWithLog s).1 := by
  induction t with
  | ret => rfl
  | read k cont ih =>
    simp only [ReadTree.evalWithLog, List.map_cons, replay, ok k (.head _), ↓reduceIte]
    exact ih (s k) (fun j hj => ok j (.tail _ hj))

/-- Any cell refreshed or reused by the scheduler can be sent to a thin
client. Only the paths actually recorded need to be available. -/
theorem turn_emits_verified_cell (H : Compressor) (root : Digest384)
    (s : SupportSheaf) (mutated : SupportSet) (fresh : NibPath → UInt64)
    (proof : ViewKey → List MerkleStep384) (e : ViewEntry)
    (he : e ∈ (s.turn mutated fresh).graph.evalCache)
    (ok : ∀ k ∈ e.readKeys,
      opens H root k ⟨(s.turn mutated fresh).graph.origGraph k, proof k⟩ = true) :
    verify H root e.projId e.spec.tree (emit (s.turn mutated fresh).graph.origGraph proof e) = true := by
  have h := ((supportSheaf_diamond_glitch_free_single_eval s mutated fresh).2.2 e he).1
  have log := congrArg Prod.snd h
  have val := congrArg Prod.fst h
  simp only [MonotoneRecordedProjection.evalWithLog] at log val
  unfold verify
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  refine ⟨rfl, ?_⟩
  dsimp only [emit]
  rw [log, val]
  rw [log] at ok
  exact replay_complete H root _ proof e.spec.tree ok

@[expose] def inputsFor (H : Compressor) (o : ViewOpening) : List (Digest384 × Digest384) :=
  merkleInputs MerkleStep384.isRight MerkleStep384.sibling H (leaf o.word) o.path

/-- The collision witness is localized to two actual receipt paths. -/
@[expose] def Clashing (H : Compressor) (xs ys : List ViewOpening) : Prop :=
  ∃ x ∈ xs, ∃ y ∈ ys, CollisionBetween H (inputsFor H x) (inputsFor H y)

theorem replay_binding (H : Compressor) (root : Digest384)
    (t : ReadTree ViewKey UInt64 UInt64) (xs ys : List ViewOpening) (a b : UInt64)
    (hx : replay H root t xs = some a) (hy : replay H root t ys = some b) :
    a = b ∨ Clashing H xs ys := by
  induction t generalizing xs ys with
  | ret out =>
    cases xs <;> cases ys <;> simp only [replay, Option.some.injEq] at hx hy
    · exact .inl (hx.symm.trans hy)
    all_goals contradiction
  | read k cont ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        rw [replay] at hx hy
        split at hx
        case isFalse => contradiction
        split at hy
        case isFalse => contradiction
        rename_i ox oy
        simp only [opens, Bool.and_eq_true, decide_eq_true_eq] at ox oy
        rcases verifyMerklePath_binding_on_paths MerkleStep384.isRight MerkleStep384.sibling
            digest384Eq digest384Eq_eq_true_iff H (leaf x.word) (leaf y.word) root x.path y.path
            (ox.1.trans oy.1.symm) ox.2 oy.2 with eq | col
        · have same : x.word = y.word := congrArg Digest384.w0 eq
          rw [← same] at hy
          rcases ih x.word xs ys hx hy with equal | ⟨p, hp, q, hq, collision⟩
          · exact .inl equal
          · exact .inr ⟨p, .tail _ hp, q, .tail _ hq, collision⟩
        · exact .inr ⟨x, .head _, y, .head _, col⟩

theorem verified_cell_binding (H : Compressor) (root : Digest384) (id : Nat)
    (program : ReadTree ViewKey UInt64 UInt64) (x y : DerivedCell)
    (hx : verify H root id program x = true) (hy : verify H root id program y = true) :
    x.projId = y.projId ∧ (x.rendered = y.rendered ∨ Clashing H x.inputs y.inputs) := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hx hy
  exact ⟨hx.1.trans hy.1.symm, replay_binding H root program _ _ _ _ hx.2 hy.2⟩


/-- Verify against the same two-root stamp used for collaborator previews.
The host authenticates the physical scene and its support index together. -/
@[expose] def verifyAtScene (H : Compressor) (stamp physical supportIndex : Digest384)
    (id : Nat) (program : ReadTree ViewKey UInt64 UInt64) (r : DerivedCell) : Bool :=
  digest384Eq stamp (H physical supportIndex) && verify H supportIndex id program r

theorem verifyAtScene_iff (H : Compressor) (stamp physical supportIndex : Digest384)
    (id : Nat) (program : ReadTree ViewKey UInt64 UInt64) (r : DerivedCell) :
    verifyAtScene H stamp physical supportIndex id program r = true ↔
      stamp = H physical supportIndex ∧ verify H supportIndex id program r = true := by
  rw [verifyAtScene, Bool.and_eq_true, digest384Eq_eq_true_iff]

/-- With a fixed trusted stamp and query, incompatible answers would give
either a clash at the top compression or two clashing replay paths. -/
theorem verifyAtScene_binding (H : Compressor) (stamp physical₁ index₁ physical₂ index₂ : Digest384)
    (id : Nat) (program : ReadTree ViewKey UInt64 UInt64) (x y : DerivedCell)
    (hx : verifyAtScene H stamp physical₁ index₁ id program x = true)
    (hy : verifyAtScene H stamp physical₂ index₂ id program y = true) :
    (physical₁ = physical₂ ∧ index₁ = index₂ ∧ x.rendered = y.rendered) ∨
    CollisionBetween H [(physical₁, index₁)] [(physical₂, index₂)] ∨
    Clashing H x.inputs y.inputs := by
  rw [verifyAtScene_iff] at hx hy
  have eq := hx.1.symm.trans hy.1
  by_cases p : physical₁ = physical₂
  · by_cases i : index₁ = index₂
    · subst index₂
      rcases (verified_cell_binding _ _ _ _ _ _ hx.2 hy.2).2 with same | clash
      · exact .inl ⟨p, rfl, same⟩
      · exact .inr (.inr clash)
    · exact .inr (.inl ⟨_, _, _, _, .head _, .head _, .inr i, eq⟩)
  · exact .inr (.inl ⟨_, _, _, _, .head _, .head _, .inl p, eq⟩)

end DerivedCell

end Aurora.OS.BlenderGrove
end
