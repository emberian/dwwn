module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.ProgRefine

/-!
# When an owned execution also runs against a supplied machine

Each read must match the backing store *after* prior writes and after masking
to its own width. The meter is independent of that memory condition.
-/

public section
namespace Aurora.Lithium
open Aurora.Core.Umem Aurora.Core.Syntax Aurora.Surface.Core

namespace SpatialAccess

theorem apply_meter (st : MachineState) (a : SpatialAccess) :
    (a.apply st).meter = st.meter - 1 := by
  cases a with
  | mk _ _ _ _ write => cases write <;> rfl

theorem apply_write (st : MachineState) (a : SpatialAccess) (hw : a.write = true) :
    (a.apply st).mem a.space a.addr.toBitVec = a.word.toBitVec := by
  simp only [apply, hw, ↓reduceIte, beq_self_eq_true, Bool.and_self]

/-- A trace event must name an authorized address and either record the
masked machine read or supply a canonical, already narrowed store word. -/
@[expose] def Valid (st : MachineState) (a : SpatialAccess) : Prop :=
  accessAllowed a.space a.addr a.write = true ∧
    a.width.maskWord64 (if a.write then a.word.toBitVec else st.mem a.space a.addr.toBitVec)
      = a.word.toBitVec

theorem agrees_iff (st : MachineState) (a : SpatialAccess) :
    a.agrees st = true ↔ st.meter ≠ 0 ∧ a.Valid st := by
  simp only [agrees, Valid, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]

/-- The word on a store event is already narrowed by the producing operation.
The following read can independently choose a narrower width. -/
theorem read_after_write (st : MachineState) (a : SpatialAccess) (width : ByteWidth)
    (hw : a.write = true) :
    let read : SpatialAccess :=
      ⟨a.space, a.addr, width, UInt64.ofBitVec (width.maskWord64 a.word.toBitVec), false⟩
    read.agrees (a.apply st) = true ↔
      2 ≤ st.meter ∧ accessAllowed a.space a.addr false = true := by
  dsimp only
  rw [agrees_iff, Valid, apply_meter, apply_write st a hw]
  exact ⟨fun h => ⟨by omega, h.2.1⟩, fun h => ⟨by omega, h.2, rfl⟩⟩

end SpatialAccess

namespace ProgTrace

/-- Check event permissions, store width and load coherence against
the machine resulting from previous events, independently of fuel. -/
@[expose] def ReadsAgree : MachineState → List SpatialAccess → Prop
  | _, [] => True
  | st, a :: xs =>
    a.Valid st ∧
    ReadsAgree (a.apply st) xs

private theorem replayList_iff (xs : List SpatialAccess) (st final : MachineState) :
    xs.foldlM (fun s a => if a.agrees s then some (a.apply s) else none) st = some final ↔
      xs.length ≤ st.meter ∧ ReadsAgree st xs ∧ xs.foldl SpatialAccess.apply st = final := by
  induction xs generalizing st with
  | nil => simp [ReadsAgree]
  | cons a xs ih =>
    have meter : xs.length + 1 ≤ st.meter ↔ st.meter ≠ 0 ∧ xs.length ≤ (a.apply st).meter := by
      rw [SpatialAccess.apply_meter]
      cases st.meter <;> simp [Nat.succ_le_succ_iff]
    rw [List.foldlM_cons, List.length_cons, ReadsAgree, List.foldl_cons, meter]
    cases h : a.agrees st with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_none,
        reduceCtorEq, false_iff]
      exact fun e => Bool.false_ne_true (h.symm.trans ((a.agrees_iff st).mpr ⟨e.1.1, e.2.1.1⟩))
    | true =>
      simp only [↓reduceIte, Option.bind_eq_bind, Option.bind_some, ih]
      obtain ⟨hm, hr⟩ := (a.agrees_iff st).mp h
      exact ⟨fun e => ⟨⟨hm, e.1⟩, ⟨hr, e.2.1⟩, e.2.2⟩,
        fun e => ⟨e.1.2, e.2.1.2, e.2.2⟩⟩

theorem replay_iff (tr : ProgTrace) (st final : MachineState) :
    tr.replay st = some final ↔
      tr.accesses.size ≤ st.meter ∧ ReadsAgree st tr.accesses.toList ∧ tr.apply st = final := by
  rw [replay, apply, ← Array.foldlM_toList, ← Array.foldl_toList, replayList_iff, Array.length_toList]

theorem replay_of_agreement (tr : ProgTrace) (st : MachineState)
    (meter : tr.accesses.size ≤ st.meter) (reads : ReadsAgree st tr.accesses.toList) :
    tr.replay st = some (tr.apply st) :=
  (tr.replay_iff st _).mpr ⟨meter, reads, rfl⟩

/-- Cells outside the trace's write set retain their initial value, even if
the trace reads them or writes to the same address in a different bank. -/
theorem apply_other (tr : ProgTrace) (st : MachineState) (sp : Nat) (ad : BitVec 64)
    (h : ∀ a ∈ tr.accesses, a.write = true → sp ≠ a.space ∨ ad ≠ a.addr.toBitVec) :
    (tr.apply st).mem sp ad = st.mem sp ad := by
  rw [apply, ← Array.foldl_toList]
  have hs : ∀ a ∈ tr.accesses.toList, a.write = true → sp ≠ a.space ∨ ad ≠ a.addr.toBitVec :=
    fun a ha => h a (Array.mem_toList_iff.mp ha)
  clear h
  revert hs
  induction tr.accesses.toList generalizing st with
  | nil => intro; rfl
  | cons a xs ih =>
    intro hs
    rw [List.foldl_cons, ih _ (fun b hb => hs b (.tail _ hb))]
    cases hw : a.write with
    | true => exact a.apply_other st sp ad (hs a (.head _) hw)
    | false => simp only [SpatialAccess.apply, hw, Bool.false_eq_true, ↓reduceIte]

@[expose] def replayExampleMachine : MachineState :=
  { pc := 0, regs := fun _ => 0, mem := fun _ _ => 40, transcript := [],
    squeezeCursor := 0, meter := 2 }

@[expose] def replayExampleTrace (x : UInt64) : ProgTrace :=
  { accesses := #[⟨7, 24, .b8, 42, true⟩, ⟨7, 24, .b8, x, false⟩], loads := #[x], steps := 10 }

theorem replay_example :
    ReadsAgree replayExampleMachine (replayExampleTrace 42).accesses.toList ∧
    (replayExampleTrace 42).replay replayExampleMachine =
      some ((replayExampleTrace 42).apply replayExampleMachine) ∧
    (replayExampleTrace 40).replay replayExampleMachine = none ∧
    (replayExampleTrace 42).replay {replayExampleMachine with meter := 1} = none ∧
    ((replayExampleTrace 42).apply replayExampleMachine).mem 7 24#64 = 42#64 ∧
    ((replayExampleTrace 42).apply replayExampleMachine).mem 8 24#64 = 40#64 := by
  let write : SpatialAccess := ⟨7, 24, .b8, 42, true⟩
  let read : SpatialAccess := ⟨7, 24, .b8, 42, false⟩
  have ok : read.agrees (write.apply replayExampleMachine) = true :=
    (write.read_after_write replayExampleMachine .b8 rfl).mpr
      ⟨Nat.le_refl 2, by change accessAllowed 7 24 false = true; decide⟩
  have hr : ReadsAgree replayExampleMachine (replayExampleTrace 42).accesses.toList :=
    ⟨⟨rfl,rfl⟩, ((read.agrees_iff _).mp ok).2, trivial⟩
  exact ⟨hr, (replayExampleTrace 42).replay_of_agreement _ (Nat.le_refl 2) hr, rfl, rfl,
    write.apply_write replayExampleMachine rfl,
    (replayExampleTrace 42).apply_other replayExampleMachine 8 24#64 (by
      simp [replayExampleTrace, ← Array.mem_toList_iff])⟩

theorem invalid_trace_rejected :
    let replayOne := fun a => (ProgTrace.mk #[a] #[] 1).replay replayExampleMachine
    replayOne ⟨7, 25, .b1, 42, true⟩ = none ∧
    replayOne ⟨2^63, 24, .b8, 40, false⟩ = none ∧
    replayOne ⟨7, 24, .b1, 256, true⟩ = none :=
  ⟨rfl, rfl, rfl⟩

end ProgTrace

/-- Machine memory has the analogous frame property for addresses outside
the trace's writes, with no coherence or meter precondition. -/
theorem execProg_mem_other {pre : LiAssertion} {body : SurfTerm}
    {st final : MachineState} {v heap : UmemView} {out : SpatialExit}
    (run : execProg pre body st v = some (out, final, heap)) (sp : Nat) (ad : BitVec 64)
    (untouched : ∀ a ∈ out.trace.accesses, a.write = true → sp ≠ a.space ∨ ad ≠ a.addr.toBitVec) :
    final.mem sp ad = st.mem sp ad := by
  obtain ⟨⟨result, after⟩, _, he⟩ := Option.map_eq_some_iff.mp run
  cases he
  exact result.trace.apply_other st sp ad untouched

theorem execChecked_iff_of_execProg {pre : LiAssertion} {body : SurfTerm}
    {st final : MachineState} {v heap : UmemView} {out : SpatialExit}
    (run : execProg pre body st v = some (out, final, heap)) :
    execChecked pre body st v = some (out, final, heap) ↔
      out.trace.accesses.size ≤ st.meter ∧ ProgTrace.ReadsAgree st out.trace.accesses.toList := by
  obtain ⟨⟨result, after⟩, hr, he⟩ := Option.map_eq_some_iff.mp run
  cases he
  unfold execChecked
  rw [hr]
  change (result.trace.replay st).bind (fun m => some (result, m, after)) =
    some (result, result.trace.apply st, after) ↔ _
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq, true_and, and_true,
    exists_eq_right, ProgTrace.replay_iff]

/-- The very same meter and read conditions characterize strict execution
on the caller's heap and on the whole heap with its frame. -/
theorem ProgHoare.execChecked_iff {pre post : LiAssertion} {body : SurfTerm}
    (valid : ProgHoare body pre post) (st : MachineState) (own frame total : UmemView)
    (hop : viewOp own frame = some total) (hp : LiSat own pre) :
    ∃ (out : SpatialExit) (final : MachineState) (own' total' used residual : UmemView),
      execProg pre body st own = some (out, final, own') ∧
      execProg pre body st total = some (out, final, total') ∧
      viewOp own' frame = some total' ∧ viewOp used residual = some own' ∧
      hasExcl residual = false ∧ LiSat used (post.atLoads out.trace.loads) ∧
      (execChecked pre body st own = some (out, final, own') ∧
       execChecked pre body st total = some (out, final, total') ↔
        out.trace.accesses.size ≤ st.meter ∧ ProgTrace.ReadsAgree st out.trace.accesses.toList) := by
  obtain ⟨out, final, own', total', used, _, residual, ho, ht, frame', split, drop, _, _, hs, _⟩ :=
    valid st own frame total hop hp
  refine ⟨out, final, own', total', used, residual, ho, ht, frame', split, drop, hs, ?_⟩
  rw [execChecked_iff_of_execProg ho, execChecked_iff_of_execProg ht, and_self]

theorem ProgHoare.execUnique_iff {pre post : LiAssertion} {body : SurfTerm}
    (valid : ProgHoare body pre post) (st : MachineState) (own frame total : UmemView)
    (joined : checkedViewOp own frame = some total) (hp : LiSat own pre) :
    ∃ (out : SpatialExit) (final : MachineState) (own' total' used residual : UmemView),
      execProg pre body st total = some (out, final, total') ∧
      viewOp own' frame = some total' ∧ viewOp used residual = some own' ∧
      hasExcl residual = false ∧ LiSat used (post.atLoads out.trace.loads) ∧
      (execUnique pre body st total = some (out, final, total') ↔
        (out.trace.accesses.size ≤ st.meter ∧ ProgTrace.ReadsAgree st out.trace.accesses.toList) ∧
        checkedViewOp own' frame = some total') := by
  obtain ⟨hop, unique⟩ := Option.filter_eq_some_iff.mp joined
  obtain ⟨out, final, own', total', used, _, residual, _, ht, op, split, drop, _, _, sat, _⟩ :=
    valid st own frame total hop hp
  refine ⟨out, final, own', total', used, residual, ht, op, split, drop, sat, ?_⟩
  simp only [execUnique, unique, ↓reduceIte, Option.filter_eq_some_iff,
    execChecked_iff_of_execProg ht, checkedViewOp, op, true_and]

end Aurora.Lithium
