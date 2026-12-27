module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Hardware.Silicon.PastAndRack
public import Aurora.Proof.TealLinearLayouts
public import Aurora.Exec.KeccakDuplexMerkle.DuplexSponge

/-!
# Teal placement and completion for PAST

The rectangular dialect here specializes Teal Appendix D.7–9 to unit
free-axis tiles and a fixed trailing panel. The final schema is Aurora's
resident fold. Each operand projects the placement grid onto its own
address axes. In particular the two contraction inputs drop different
free axes and only the accumulator drops the panel axis.

Completion follows the flight-counter automaton of `Aurora.Proof.TealLayout`: every request
carries a publication ticket, an application waits with `vmcnt(remain)` and may read only spaces
with no ticket above the front, and its own requests stay in flight. Software pipelining with a
positive `remain` is therefore allowed exactly when the spaces it reads have landed.
-/

public section
namespace Aurora.Hardware.Teal
open Aurora.Proof.TealLayout Aurora.Proof.JaggedLayout
open Aurora.Exec.KeccakDuplexMerkle

/-- A placement axis is projected by index. Scan's second port adds one
to its column, so the two ports overlap between consecutive instructions. -/
structure Port where
  tile : TileSpec
  axes : List Nat
  domain : List Nat
  columnOffset : Nat := 0

/-- Rectangular placement grid and ordered instruction operand bindings. -/
structure Lift where
  schema : TealSchema
  grid : List Nat
  reads : List Port
  writes : List Port

/-- The access map of a port in the chain model of `Aurora.Proof.TealLayout`: one tensor per
space, addressed by the projected placement axes plus the scan column offset. -/
@[expose] def Port.access (p : Port) (write : Bool) : TealAccess :=
  ⟨p.tile.memSpace.id, p.tile.memSpace.id, p.axes, write,
    (List.range p.axes.length).map fun a => if a = 1 then p.columnOffset else 0⟩

/-- The chain step of a lifted application, derived from its ports. -/
@[expose] def Lift.step (op : Lift) : ChainStepSpec :=
  ⟨op.schema, op.grid, op.reads.map (·.access false) ++ op.writes.map (·.access true)⟩

@[expose] def port (space : TealMemSpace) (axes shape : List Nat)
    (panel : Nat := 1) (offset : Nat := 0) : Port :=
  ⟨⟨[1, panel], space, 1, Nat.zero_lt_succ _⟩, axes, shape, offset⟩

/-- `m,n` are free extents, `k` the number of panels and `c` the
native panel width. Linear here binds two operands. Unary updates in place.
The fold consumes the forward result once as a broadcast input. A move lands in `dst`. -/
@[expose] def lift (schema : TealSchema) (m n k c : Nat) (broadcastScale : Bool := false)
    (dst : TealMemSpace := .smem) : Lift :=
  let point := fun s => port s [0,1] [m,n]
  let panel := fun s => port s [0,1] [m,k*c] c
  let row := port .agpr [0,1] [m,1]
  match schema with
  | .move => ⟨schema, [m,k], [panel .global], [panel dst]⟩
  | .unary => ⟨schema, [m,n], [point .agpr], [point .agpr]⟩
  | .linear => ⟨schema, [m,n], [point .vgpr, point .agpr], [point .tmem]⟩
  | .scan =>
    let pair := [point .lds, port .lds [0,1] [m,n] 1 1]
    ⟨schema, [m,n-1], pair, pair⟩
  | .reduce =>
    ⟨schema, [m,1,k], [port .smem [0,2] [m,k*c] c, row], [row]⟩
  | .contract =>
    ⟨schema, [m,n,k],
      [port .smem [0,2] [m,k*c] c,
       if broadcastScale then point .vgpr else port .vgpr [1,2] [n,k*c] c,
       point .agpr], [point .agpr]⟩
  | .foldTap =>
    ⟨schema, [m,1,k], [port .smem [0,2] [m,k*c] c, row], [port .tmem [0,1] [m,1]]⟩

@[expose] def Port.placements (p : Port) (grid : List Nat) :=
  p.axes.map (listGetNat grid)

@[expose] def Port.offset (p : Port) (a : Nat) := if a = 1 then p.columnOffset else 0

@[expose] def Port.remaining (p : Port) :=
  p.domain.zipIdx.map fun (d,a) => d - p.offset a

@[expose] def Port.check (p : Port) (grid : List Nat) :=
  checkTealLiftInBounds p.tile (p.placements grid) p.remaining

theorem port_in_bounds (p : Port) (grid : List Nat) (ok : p.check grid = true)
    (a : Nat) (ha : a < p.tile.tileExtents.length) (i u : Nat)
    (hi : i < listGetNat (p.placements grid) a) (hu : u < listGetNat p.tile.tileExtents a) :
    i * listGetNat p.tile.tileExtents a + u + p.offset a < listGetNat p.domain a := by
  obtain ⟨ht, hp, bound⟩ := checkTealLiftInBounds_sound _ _ _ ok
  have h := bound a ha i u hi hu
  have idx : a < p.remaining.length := by rw [← hp, ← ht]; exact ha
  have hd : a < p.domain.length := by simpa [Port.remaining] using idx
  have lookup : ∀ (xs : List Nat) (j : Nat) (hj : j < xs.length), listGetNat xs j = xs[j] := by
    intro xs
    induction xs with
    | nil => intro j hj; cases hj
    | cons x xs ih =>
      intro j hj
      cases j with
      | zero => rfl
      | succ j => exact ih j (Nat.lt_of_succ_lt_succ hj)
  rw [lookup _ _ idx] at h
  rw [lookup _ _ hd]
  simp only [Port.remaining, List.getElem_map, List.getElem_zipIdx, Nat.zero_add] at h
  omega

/-- The issue count is the product of the placement extents. A length-one
scan is empty and need not touch its two ports. -/
@[expose] def Lift.count (op : Lift) := op.grid.foldl (· * ·) 1

/-- Each space in this dialect has one current tensor. The first binding
shadows older shapes so reusing a smaller buffer invalidates wider reads. -/
abbrev Regions := List (TealMemSpace × List Nat)

@[expose] def Port.binding (p : Port) := (p.tile.memSpace, p.domain)

@[expose] def Lift.ready (op : Lift) (live : Regions) : Bool :=
  (op.count == 0 && decide (op.schema = .scan) &&
    op.grid.headD 0 != 0 &&
    op.writes.all (fun p => listGetNat p.domain 1 == 1)) ||
    ((op.reads ++ op.writes).all (fun p => p.check op.grid) &&
      op.reads.all (fun p => live.lookup p.tile.memSpace == some p.domain))

structure Machine where
  live : Regions
  tokens : TokenState
  deriving DecidableEq, Repr

/-- Buffers written by an application's requests. -/
@[expose] def Lift.writeBufs (op : Lift) : List Nat :=
  op.writes.map fun p => p.tile.memSpace.id

/-- Issue one application after the counter wait `vmcnt(remain)`. The wait drains up to
`issued - remain`; every space the application reads must then have no pending request
(publication ticket above the front). The application's own requests are committed as tickets on
the spaces it writes, so later applications may run while they are still in flight. -/
@[expose] def issue (s : Machine) (op : Lift) (remain : Nat) : Option Machine :=
  let t := stepTokenState s.tokens (.waitRemain remain)
  if !op.ready s.live || !(op.reads.all fun p => t.ready p.tile.memSpace.id) then none
  else
    some ⟨if op.count == 0 then s.live else op.writes.map Port.binding ++ s.live,
      stepTokenState t (.commit op.writeBufs op.count)⟩

theorem issue_conserves (s out : Machine) (op : Lift) (r : Nat)
    (ok : issue s op r = some out) :
    op.ready s.live = true ∧
      (∀ p ∈ op.reads, (stepTokenState s.tokens (.waitRemain r)).ready p.tile.memSpace.id = true) ∧
      out.tokens = stepTokenState (stepTokenState s.tokens (.waitRemain r)) (.commit op.writeBufs op.count) := by
  unfold issue at ok
  dsimp only at ok
  by_cases hc : (!op.ready s.live ||
      !op.reads.all fun p => (stepTokenState s.tokens (.waitRemain r)).ready p.tile.memSpace.id) = true
  · rw [ite_eq_left hc] at ok
    cases ok
  · rw [ite_eq_right hc] at ok
    cases ok
    refine ⟨?_, fun p hp => ?_, rfl⟩
    · cases ha : op.ready s.live
      · rw [ha] at hc; simp at hc
      · rfl
    · cases hb : op.reads.all (fun p => (stepTokenState s.tokens (.waitRemain r)).ready p.tile.memSpace.id)
      · rw [hb] at hc; simp at hc
      · exact List.all_eq_true.mp hb p hp

/-- An empty application can execute its explicit wait, but never shadows
a live binding, publishes a request, or silently discards an outstanding ticket. -/
theorem issue_empty (s out : Machine) (op : Lift) (r : Nat)
    (ok : issue s op r = some out) (empty : op.count = 0) :
    out = ⟨s.live, stepTokenState s.tokens (.waitRemain r)⟩ := by
  unfold issue at ok
  dsimp only at ok
  split at ok
  · cases ok
  · cases ok
    simp [empty, stepTokenState, commitTickets]

/-- Successful placement implies bounds for every address, including
the second column of a sliding scan window. -/
theorem issue_in_bounds (s out : Machine) (op : Lift) (r : Nat)
    (ok : issue s op r = some out) (work : 0 < op.count)
    (p : Port) (hp : p ∈ op.reads ++ op.writes)
    (a : Nat) (ha : a < p.tile.tileExtents.length) (i u : Nat)
    (hi : i < listGetNat (p.placements op.grid) a)
    (hu : u < listGetNat p.tile.tileExtents a) :
    i * listGetNat p.tile.tileExtents a + u + p.offset a < listGetNat p.domain a := by
  have ready := (issue_conserves s out op r ok).1
  simp only [Lift.ready, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Nat.ne_of_gt work, false_and, false_or, List.all_eq_true] at ready
  exact port_in_bounds p _ (ready.1 p hp) a ha i u hi hu

theorem issue_input_shape (s out : Machine) (op : Lift) (r : Nat)
    (ok : issue s op r = some out) (work : 0 < op.count)
    (p : Port) (hp : p ∈ op.reads) :
    s.live.lookup p.tile.memSpace = some p.domain := by
  have ready := (issue_conserves s out op r ok).1
  simp only [Lift.ready, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Nat.ne_of_gt work, false_and, false_or, List.all_eq_true] at ready
  exact ready.2 p hp

/-- A read of a space with a request still in flight after the wait is refused, whatever the
rest of the state. -/
theorem issue_unready_rejected (s : Machine) (op : Lift) (r : Nat) (p : Port) (hp : p ∈ op.reads)
    (pending : (stepTokenState s.tokens (.waitRemain r)).ready p.tile.memSpace.id = false) :
    issue s op r = none := by
  unfold issue
  dsimp only
  have hb : op.reads.all (fun p => (stepTokenState s.tokens (.waitRemain r)).ready p.tile.memSpace.id) =
      false := by
    cases h : op.reads.all (fun p => (stepTokenState s.tokens (.waitRemain r)).ready p.tile.memSpace.id)
    · rfl
    · rw [List.all_eq_true.mp h p hp] at pending
      cases pending
  simp [hb]

/-- A trace includes the allowed outstanding count at each dependency barrier. -/
@[expose] def execute : Machine → List (Lift × Nat) → Option Machine
  | s, [] => some s
  | s, (op,r) :: ops => (issue s op r).bind fun next => execute next ops

theorem execute_conserves (s out : Machine) (ops : List (Lift × Nat))
    (start : TokenInv s.tokens) (ok : execute s ops = some out) :
    out.tokens.issued = s.tokens.issued + (ops.map (·.1.count)).sum ∧ TokenInv out.tokens := by
  induction ops generalizing s with
  | nil =>
    cases ok
    exact ⟨rfl, start⟩
  | cons x ops ih =>
    rcases x with ⟨op,r⟩
    rw [execute, Option.bind_eq_some_iff] at ok
    obtain ⟨next, hn, rest⟩ := ok
    obtain ⟨_, _, ht⟩ := issue_conserves s next op r hn
    have hInv : TokenInv next.tokens := by
      rw [ht]
      exact stepTokenState_inv _ (stepTokenState_inv _ start _) _
    obtain ⟨hi, hf⟩ := ih next hInv rest
    refine ⟨?_, hf⟩
    rw [hi, ht, List.map_cons, List.sum_cons, ← Nat.add_assoc]
    rfl

/-! ### One loaded tile, one broadcast scale and one initialized accumulator -/

@[expose] def start (base size : Nat) : Machine :=
  ⟨[(.global,[1,size]),(.vgpr,[1,1]),(.agpr,[1,1])], ⟨base, base, []⟩⟩

/-- One completion per scalar placement. Move is the only HBM producer.
Contract consumes the broadcast scale in VGPR and the zero AGPR seed.
FoldTap reads the same SMEM and the completed AGPR. -/
@[expose] def chain (size : Nat) (dmaWait forwardWait foldWait : Nat := 0) : List (Lift × Nat) :=
  [(lift .move 1 1 size 1, dmaWait),
   (lift .contract 1 1 size 1 true, forwardWait),
   (lift .foldTap 1 1 size 1, foldWait)]

/-- After the chain: all three batches issued, the fold's own requests still in flight. -/
@[expose] def finish (base size : Nat) : Machine :=
  ⟨[(.tmem,[1,1]),(.agpr,[1,1]),(.smem,[1,size])] ++ (start base size).live,
    ⟨base + size + size + size, base + size + size,
      commitTickets (base + size + size) size [TealMemSpace.tmem.id]⟩⟩

/-- Terminal drain (`2611.41077` Def. F.12 (2)). -/
@[expose] def drain (s : Machine) : Machine :=
  ⟨s.live, stepTokenState s.tokens .waitAll⟩

private theorem commitTickets_le (base n : Nat) (bufs : List Nat) :
    ∀ q ∈ commitTickets base n bufs, base < q.1 ∧ q.1 ≤ base + n := by
  intro q hq
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  have := List.mem_range.mp hj
  exact ⟨by dsimp only; omega, by dsimp only; omega⟩

private theorem commit_inv (base n : Nat) (bufs : List Nat) :
    TokenInv ⟨base + n, base, commitTickets base n bufs⟩ :=
  ⟨Nat.le_add_right _ _, commitTickets_le base n bufs⟩

/-- `vmcnt(0)` drains the counter. -/
theorem waitRemain_zero (st : TokenState) (hInv : TokenInv st) :
    stepTokenState st (.waitRemain 0) = ⟨st.issued, st.issued, []⟩ := by
  obtain ⟨hFI, hPend⟩ := hInv
  have hmax : max st.front (st.issued - 0) = st.issued := by
    rw [Nat.sub_zero]; exact Nat.max_eq_right hFI
  show drainTo st (max st.front (st.issued - 0)) = _
  rw [hmax]
  unfold drainTo
  congr 1
  rw [List.filter_eq_nil_iff]
  intro q hq
  simp only [decide_eq_true_eq, Nat.not_lt]
  exact (hPend q hq).2

theorem issue_drained (s : Machine) (op : Lift) (ready : op.ready s.live = true)
    (hInv : TokenInv s.tokens) (pos : 0 < op.count) :
    issue s op 0 =
      some ⟨op.writes.map Port.binding ++ s.live,
        ⟨s.tokens.issued + op.count, s.tokens.issued,
          commitTickets s.tokens.issued op.count op.writeBufs⟩⟩ := by
  unfold issue
  rw [waitRemain_zero _ hInv]
  simp [ready, TokenState.ready, stepTokenState, Nat.ne_of_gt pos]

theorem chain_drains (size base : Nat) (pos : 0 < size) :
    execute (start base size) (chain size) = some (finish base size) := by
  unfold chain
  rw [execute, issue_drained]
  · rw [Option.bind_some, execute, issue_drained]
    · rw [Option.bind_some, execute, issue_drained]
      · simp [execute, lift, Lift.count, Lift.writeBufs, start, finish, port, Port.binding]
      · simp [Lift.ready, lift, port, start, List.lookup, Port.binding, Port.check, Port.placements, Port.remaining,
          Port.offset, listGetNat, checkTealLiftInBounds, checkTealLiftInBounds.go, pos]
        rfl
      · simpa [lift, Lift.count] using commit_inv _ _ _
      · simpa [lift, Lift.count] using pos
    · simp [Lift.ready, lift, port, start, List.lookup, Port.binding, Port.check, Port.placements, Port.remaining,
        Port.offset, listGetNat, checkTealLiftInBounds, checkTealLiftInBounds.go, pos]
      exact ⟨rfl,rfl⟩
    · simpa [lift, Lift.count] using commit_inv _ _ _
    · simpa [lift, Lift.count] using pos
  · simp [Lift.ready, lift, port, start, List.lookup, Port.check, Port.placements, Port.remaining,
      Port.offset, listGetNat, checkTealLiftInBounds, checkTealLiftInBounds.go, pos]
  · exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  · simpa [lift, Lift.count] using pos

/-- Reading SMEM while part of its DMA batch is still outstanding is refused: with
`forwardWait = r > 0` the last load of the tile can still be in flight at the contraction. -/
theorem stale_dma_rejected (size base r : Nat) (pos : 0 < size) (old : 0 < r) :
    execute (start base size) (chain size 0 r) = none := by
  unfold chain
  rw [execute, issue_drained]
  · rw [Option.bind_some, execute]
    rw [issue_unready_rejected _ _ _ (port .smem [0,2] [1,size*1] 1) (by simp [lift])]
    · rfl
    · show (drainTo _ _).pending.all _ = false
      apply Bool.eq_false_iff.mpr
      intro hAll
      have hq : (base + size, [TealMemSpace.smem.id]) ∈
          (commitTickets base (Lift.count (lift .move 1 1 size 1)) (lift .move 1 1 size 1).writeBufs).filter
            (fun q => max base (base + Lift.count (lift .move 1 1 size 1) - r) < q.1) := by
        have hc : Lift.count (lift .move 1 1 size 1) = size := by simp [lift, Lift.count]
        rw [hc]
        refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨size - 1, List.mem_range.mpr (by omega), ?_⟩, ?_⟩
        · simp [lift, Lift.writeBufs, port]
          omega
        · simp only [decide_eq_true_eq]
          omega
      have := List.all_eq_true.mp hAll _ hq
      simp [port, TealMemSpace.id] at this
  · simp [Lift.ready, lift, port, start, List.lookup, Port.check, Port.placements, Port.remaining,
      Port.offset, listGetNat, checkTealLiftInBounds, checkTealLiftInBounds.go, pos]
  · exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  · simpa [lift, Lift.count] using pos

/-- **Asynchronous software pipelining.** Load this tile into SMEM, then prefetch the next tile
into LDS without waiting for it (`vmcnt(size)` keeps the SMEM batch in flight), then contract on
SMEM with `vmcnt(remain)`. With `remain = size` the counter wait releases the SMEM batch while the
prefetch stays in flight; `remain = size + 1` is refused because the last SMEM load may not have
landed. -/
@[expose] def prefetchChain (size remain : Nat) : List (Lift × Nat) :=
  [(lift .move 1 1 size 1, 0),
   (lift .move 1 1 size 1 (dst := .lds), size),
   (lift .contract 1 1 size 1 true, remain)]

theorem prefetch_pipelines :
    (execute (start 0 4) (prefetchChain 4 4)).isSome = true ∧
    ((execute (start 0 4) (prefetchChain 4 4)).map fun m => m.tokens.ready TealMemSpace.lds.id) =
      some false ∧
    execute (start 0 4) (prefetchChain 4 5) = none := by
  decide

/-- Check all seven instruction bindings, including contraction's distinct
input projections, the scan pair and the missing producer failure. -/
theorem placement_examples :
    (lift .move 2 1 4 8).ready [(.global,[2,32])] = true ∧
    (lift .unary 3 8 1 1).ready [(.agpr,[3,8])] = true ∧
    (lift .linear 3 8 1 1).ready [(.vgpr,[3,8]),(.agpr,[3,8])] = true ∧
    (lift .reduce 2 1 4 8).ready [(.smem,[2,32]),(.agpr,[2,1])] = true ∧
    (lift .scan 3 8 1 1).ready [(.lds,[3,8])] = true ∧
    (lift .scan 3 1 1 1).count = 0 ∧
    (lift .scan 3 1 1 1).ready [] = true ∧
    (lift .scan 3 0 1 1).ready [(.lds,[3,8])] = false ∧
    (lift .contract 2 3 0 8).ready [(.vgpr,[3,32]),(.agpr,[2,3]),(.smem,[2,32])] = false ∧
    (lift .contract 2 3 4 8).ready [(.vgpr,[3,32]),(.agpr,[2,3]),(.smem,[2,32])] = true ∧
    (lift .contract 2 3 4 8).ready [(.vgpr,[3,32]),(.agpr,[2,3])] = false ∧
    (lift .foldTap 2 1 4 8).ready [(.smem,[2,32]),(.agpr,[2,1])] = true ∧
    (lift .foldTap 2 1 4 8).ready [(.smem,[2,32])] = false := by decide

/-- A one-word transfer cannot supply a 256-word contraction, even
if its token has drained and the scale and accumulator are present. -/
theorem short_producer_rejected :
    execute (start 0 1) [(lift .move 1 1 1 1,0),(lift .contract 1 1 256 1 true,0)] = none := by
  decide

/-! ### Commit, squeeze and resident fold

The integer datapath has unbounded accumulators. Encode all signed digits
with a terminator instead of truncating to a machine word. Commit the
dimension, broadcast scale, forward sum and resident weight row. The
encoding is local to this instruction, with a dedicated transcript tag.
-/

@[expose] def encodeScalar (x : Int) : List UInt64 :=
  (toString x).toList.map (fun ch => ch.toNat.toUInt64) ++ [0]

@[expose] def commitForward (k : Nat) (scale : Int) (acc : KulischAcc)
    (resident : List Int) : ExecDuplex :=
  execDuplexAlign (execDuplexAbsorbList execDuplexInit
    (0x464f4c4454415001 :: (Int.ofNat k :: scale :: acc.exactSum :: resident).flatMap encodeScalar))

@[expose] def squeezePoint : Nat → ExecDuplex → List Int
  | 0, _ => []
  | k+1, transcript =>
    let (x,next) := execDuplexSqueezeFp61Wide transcript
    Int.ofNat x.toNat :: squeezePoint k next

theorem squeezePoint_length (k : Nat) (transcript : ExecDuplex) :
    (squeezePoint k transcript).length = k := by
  induction k generalizing transcript with
  | zero => rfl
  | succ k ih => simp only [squeezePoint, List.length_cons, ih]

structure Receipt where
  machine : Machine
  tile : PastTileState
  point : List Int
  deriving DecidableEq, Repr

/-- Contract and fold share the DMA transaction. The challenge is obtained
from the completed forward accumulator and SRAM. There is no caller-supplied
challenge or replay of the DMA in the fold. -/
@[expose] def residentPass (k : Nat) (weights : List Int) (scale : Int)
    (done : Machine) : Receipt :=
  let forward := microphase1ForwardGemm (dmaLoadWeightTile weights) scale
  let point := squeezePoint k (commitForward k scale forward.gemmAcc forward.sramWeights)
  ⟨done, microphase2EqFoldTap forward point, point⟩

/-- Bind the tile length to the actual address width of the bank map.
`waitRemain` limits are checked before publishing each batch. -/
@[expose] def runFoldTap {k b : Nat} (P : F2Mat b k) (M : F2Mat k k) (A : F2Mat k b)
    (weights : List Int) (scale : Int) (base : Nat)
    (dmaWait forwardWait foldWait : Nat := 0) : Option Receipt :=
  if weights.length == 2^k && checkZeroBankConflict P M A then
    (execute (start base weights.length) (chain weights.length dmaWait forwardWait foldWait)).map
      (fun m => residentPass k weights scale (drain m))
  else none

theorem runFoldTap_complete {k b : Nat} (P : F2Mat b k) (M : F2Mat k k) (A : F2Mat k b)
    (weights : List Int) (scale : Int) (base : Nat)
    (shape : weights.length = 2^k) (banks : checkZeroBankConflict P M A = true) :
    runFoldTap P M A weights scale base =
      some (residentPass k weights scale (drain (finish base weights.length))) := by
  have pos : 0 < weights.length := shape ▸ Nat.pow_pos (by decide)
  unfold runFoldTap
  rw [chain_drains _ _ pos, banks, beq_iff_eq.mpr shape]
  rfl

/-- A successful execution has exactly one indexed transfer per word,
including repeated payloads. Its completion counter covers exactly the
move, contraction and tap placements. Its fold is the multilinear value
at the point squeezed from this forward pass, never a shape failure. -/
theorem runFoldTap_sound {k b : Nat} (P : F2Mat b k) (M : F2Mat k k) (A : F2Mat k b)
    (weights : List Int) (scale : Int) (base d g f : Nat) (out : Receipt)
    (ok : runFoldTap P M A weights scale base d g f = some out) :
    weights.length = 2^k ∧
    out.tile.dmaTrace = weights.zipIdx ∧
    out.tile.hbmWeightReads = weights.length ∧
    out.tile.gemmAcc = kulischReduce (weights.map (· * scale)) ∧
    out.point = squeezePoint k (commitForward k scale out.tile.gemmAcc weights) ∧
    out.tile.foldAcc = some (eqTensorFold out.point weights) ∧
    out.machine.tokens.issued = base + 3 * weights.length ∧
    out.machine.tokens.front = out.machine.tokens.issued ∧ out.machine.tokens.pending = [] ∧
    (∀ x y, sramBankOf P M A x = sramBankOf P M A y → x = y) := by
  unfold runFoldTap at ok
  split at ok
  · rename_i h
    obtain ⟨shape, bank⟩ := Bool.and_eq_true_iff.mp h
    have length := beq_iff_eq.mp shape
    obtain ⟨st, executed, rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨issueCount, hInv⟩ :=
      execute_conserves _ _ _ ⟨Nat.le_refl _, fun _ h => by cases h⟩ executed
    obtain ⟨hDrain, hZero⟩ := tokenAutomaton_waitAll_drains_all st.tokens hInv
    have hFront : (stepTokenState st.tokens .waitAll).front = (stepTokenState st.tokens .waitAll).issued := by
      unfold TokenState.inFlight at hZero
      have := Nat.le_of_sub_eq_zero hZero
      exact Nat.le_antisymm (stepTokenState_inv _ hInv _).1 this
    refine ⟨length, rfl, ?_, ?_, ?_, ?_, ?_, hFront, hDrain,
      (checkZeroBankConflict_iff_injective P M A).mp bank⟩
    · simp [residentPass, PastTileState.hbmWeightReads, microphase2EqFoldTap,
        microphase1ForwardGemm, dmaLoadWeightTile]
    · simp [residentPass, microphase2EqFoldTap, microphase1ForwardGemm,
        PastTileState.sramWeights, dmaLoadWeightTile]
    · simp [residentPass, microphase2EqFoldTap, microphase1ForwardGemm,
        PastTileState.sramWeights, dmaLoadWeightTile]
    · simp [residentPass, microphase2EqFoldTap, microphase1ForwardGemm,
        PastTileState.sramWeights, dmaLoadWeightTile, squeezePoint_length, length]
    · change st.tokens.issued = base + 3 * weights.length
      rw [issueCount]
      simp [start, chain, Lift.count, lift]
      omega
  · contradiction

theorem conflicting_lanes_rejected {k b : Nat}
    (P : F2Mat b k) (M : F2Mat k k) (A : F2Mat k b)
    (weights : List Int) (scale : Int) (base : Nat)
    (x y : Fin b → Bool) (different : x ≠ y) (aliasing : sramBankOf P M A x = sramBankOf P M A y) :
    runFoldTap P M A weights scale base = none := by
  have reject : checkZeroBankConflict P M A ≠ true :=
    fun h => different ((checkZeroBankConflict_iff_injective P M A).mp h x y aliasing)
  simp [runFoldTap, reject]

theorem foldTap_witness :
    runFoldTap (f2Identity 2) (f2Identity 2) (f2Identity 2) [3,5,7,11] 2 0 =
      some (residentPass 2 [3,5,7,11] 2 (drain (finish 0 4))) := by
  apply runFoldTap_complete _ _ _ _ _ _ rfl
  apply (checkZeroBankConflict_iff_injective _ _ _).mpr
  simp [sramBankOf, f2MatMul_id_left, f2MatVec_id]

theorem foldTap_bad_wait :
    runFoldTap (f2Identity 2) (f2Identity 2) (f2Identity 2) [3,5,7,11] 2 0 0 1 = none := by
  unfold runFoldTap
  rw [stale_dma_rejected _ _ _ (by decide) (by decide)]
  split <;> rfl

end Aurora.Hardware.Teal
