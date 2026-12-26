module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.SbpfV3Core

set_option autoImplicit false
public section
namespace Aurora.Target.SbpfV3

open Aurora.Core.Syntax
open Aurora.Target.Receiver
open Aurora.Mounts.SvmMount

/-!
Backwards interval coloring for the raw predicate ABI. The first time a source
is encountered in reverse is its last use. Remove the definition *before*
assigning sources, since the instruction selector loads both operands before
storing. A dead result needs one temporary but never extends a live interval.

The greedy proposal and the live-value equations are separate. Every source
must be available, every live-through equation must survive the store, and
every demanded copy of the new definition must name the destination. The
checker never consults the allocator's free-slot logic.
-/

abbrev LiveMap := List (Nat × Nat)

@[expose] def liveReads : VOp UInt64 → List Nat
  | .loadConst _ | .loadInput _ => []
  | .addWires i j | .subWires i j | .mulWires i j => [i, j]
  | .negWire i | .scaleWire _ i | .assertZero i => [i]

/-- A failed lookup can never justify a read. The checker demands membership. -/
@[expose] def liveLoc (m : LiveMap) (i : Nat) : Nat :=
  (m.lookup i).getD 512

@[expose] def markSlot (busy : Array Bool) (wire : Nat × Nat) : Array Bool :=
  if h : wire.2 < busy.size then busy.set wire.2 true h else busy

@[expose] def occupied (busy : Array Bool) (i : Nat) : Bool :=
  if h : i < busy.size then busy[i] else false

/-- Scan the occupancy array in place without allocating a list of indices. -/
@[expose] def firstFreeFrom (busy : Array Bool) : Nat → Nat → Nat
  | i, 0 => i
  | i, n + 1 => if occupied busy i then firstFreeFrom busy (i + 1) n else i

/-- Only the first m.length slots may precede the first free slot.
One flat occupancy array avoids scanning the live cut for every candidate. -/
@[expose] def firstFree (m : LiveMap) : Nat :=
  let n := m.length
  firstFreeFrom (m.foldl markSlot (Array.replicate n false)) 0 n

@[expose] def demand (m : LiveMap) (i : Nat) : LiveMap :=
  if (m.lookup i).isSome then m else (i, firstFree m) :: m

structure Placement where
  before : LiveMap
  dst : Nat
  deriving Repr

@[expose] def proposeSlots (n : Nat) (op : VOp UInt64) (after : LiveMap) : Placement :=
  let (through, dst) := match op with
    | .assertZero _ => (after, 0)
    | .loadInput _ | .loadConst _ | .addWires _ _ | .subWires _ _ | .mulWires _ _ | .scaleWire _ _ | .negWire _ =>
      (after.filter fun p => p.1 != n, (after.lookup n).getD (firstFree after))
  ⟨(liveReads op).foldl demand through, dst⟩

/-- The through-edges retain their order and the allocator adds new reads
at the front. Replay this equation once instead of searching the entire
cut for each surviving pair. -/
@[expose] def checkStore (n : Nat) (p : Placement) (after : LiveMap) : Bool :=
  decide (p.dst < 512) &&
  (after.filter fun x => x.1 != n).isSuffixOf p.before &&
  after.all fun (i, s) =>
    if i = n then decide (s = p.dst) else decide (s ≠ p.dst)

theorem checkStore_sound {n : Nat} {p : Placement} {after : LiveMap}
    (h : checkStore n p after = true) :
    p.dst < 512 ∧ ∀ pair ∈ after,
      (if pair.1 = n then decide (pair.2 = p.dst)
       else decide (pair.2 ≠ p.dst) && decide (pair ∈ p.before)) = true := by
  simp only [checkStore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.isSuffixOf_iff_suffix] at h
  refine ⟨h.1.1, ?_⟩
  rintro ⟨i,s⟩ mem
  have eq := h.2 (i,s) mem
  dsimp only at eq ⊢
  split
  · next e => rw [ite_eq_left e] at eq; exact eq
  · next e =>
    rw [ite_eq_right e] at eq
    exact Bool.and_eq_true_iff.mpr ⟨eq, decide_eq_true
      (h.1.2.subset (List.mem_filter.mpr ⟨mem, bne_iff_ne.mpr e⟩))⟩

@[expose] def checkPlacement (n : Nat) (op : VOp UInt64) (p : Placement) (after : LiveMap) : Bool :=
  ((liveReads op).all fun i =>
    decide (liveLoc p.before i < 512) && decide ((i, liveLoc p.before i) ∈ p.before)) &&
  match op with
  | .assertZero _ => after.isSuffixOf p.before
  | .loadInput i => decide (i < 4096) && checkStore n p after
  | .loadConst _ | .addWires _ _ | .subWires _ _ | .mulWires _ _ | .scaleWire _ _ | .negWire _ =>
    checkStore n p after

/-- Keep the lowest numbered slots nearest r10. A two-slot program therefore
uses displacements -8 and -16, even in the 4096-byte mounted frame. -/
@[expose] def physicalSlot (s : Nat) : Nat := 511 - s

theorem physicalSlot_bound (s : Nat) : physicalSlot s < 512 :=
  Nat.lt_succ_of_le (Nat.sub_le _ _)

theorem physicalSlot_injective {s t : Nat} (hs : s < 512) (ht : t < 512)
    (h : physicalSlot s = physicalSlot t) : s = t :=
  (Nat.sub_sub_self (Nat.le_of_lt_succ hs)).symm.trans
    ((congrArg (511 - ·) h).trans (Nat.sub_sub_self (Nat.le_of_lt_succ ht)))

@[expose] def liveOff (s : Nat) : UInt16 := slotOff (physicalSlot s) - 4096

theorem liveOff_eq (s : Nat) (hs : s < 512) : liveOff s = 0 - slotOff (s+1) := by
  have h : slotOff (s+1) + slotOff (physicalSlot s) = 4096 := by
    rw [slotOff, slotOff, ← UInt16.ofNat_add, ← Nat.mul_add, physicalSlot,
      Nat.add_comm s 1, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt_succ hs)]
    rfl
  apply UInt16.sub_eq_iff_eq_add.mpr
  rw [← h, ← UInt16.add_assoc, UInt16.sub_add_cancel, UInt16.zero_add]

/-- Signed displacements in [-4096,-8] from r10. Input indices are separately
checked for a nonnegative signed 16-bit byte offset from r6. -/
@[expose] def emitPlacement (p : Placement) (op : VOp UInt64) : List SbpfInsn :=
  selectVOp .r6 (fun i => liveOff (liveLoc p.before i)) (liveOff p.dst) op

structure LivePlan where
  before : LiveMap := []
  body : List SbpfInsn := []
  checked : Bool := true
  width : Nat := 0
  words : Nat := 0
  deriving Repr

/-- Include dead stores and every read, including repeated operands. -/
@[expose] def placementWords (p : Placement) (op : VOp UInt64) : Nat :=
  let writes := match op with
    | .assertZero _ => 0
    | .loadInput _ | .loadConst _ | .addWires _ _ | .subWires _ _ | .mulWires _ _ | .scaleWire _ _ | .negWire _ => p.dst + 1
  (liveReads op).foldl (fun w i => max w (liveLoc p.before i + 1)) writes

@[expose] def placeBefore (n : Nat) (op : VOp UInt64) (tail : LivePlan) : LivePlan :=
  let p := proposeSlots n op tail.before
  { before := p.before
    body := emitPlacement p op ++ tail.body
    checked := checkPlacement n op p tail.before && tail.checked
    width := max p.before.length tail.width
    words := max (placementWords p op) tail.words }

abbrev IndexedSlotOps := Array (Nat × VOp UInt64)

@[expose] def numberOp (w : Nat × IndexedSlotOps) (op : VOp UInt64) : Nat × IndexedSlotOps :=
  (nextVDef w.1 op, w.2.push (w.1, op))

@[expose] def consumeOp (entry : Nat × VOp UInt64) (a : LivePlan) :=
  placeBefore entry.1 entry.2 a

/-- Number definitions forward in a flat work array, then visit the same
array backwards. Both loops have constant call-stack depth. -/
@[expose] def allocateSlots (n : Nat) (ops : List (VOp UInt64)) : LivePlan :=
  (ops.foldl numberOp (n, #[])).2.foldr consumeOp {}

private theorem numbered_fold (ops : List (VOp UInt64)) (n : Nat) (w : IndexedSlotOps) :
    (ops.foldl numberOp (n,w)).2.foldr consumeOp {} =
      w.foldr consumeOp (allocateSlots n ops) := by
  induction ops generalizing n w with
  | nil => rfl
  | cons op ops ih =>
    have step : allocateSlots n (op :: ops) =
        placeBefore n op (allocateSlots (nextVDef n op) ops) := by
      rw [allocateSlots, List.foldl_cons, numberOp, ih, Array.foldr_push]
      rfl
    rw [List.foldl_cons, numberOp, ih, Array.foldr_push, step]
    rfl

/-- The backward equation used by the mounted simulations and width proof. -/
theorem allocateSlots_cons (n : Nat) (op : VOp UInt64) (ops : List (VOp UInt64)) :
    allocateSlots n (op :: ops) = placeBefore n op (allocateSlots (nextVDef n op) ops) := by
  rw [allocateSlots, List.foldl_cons, numberOp, numbered_fold, Array.foldr_push]
  rfl

@[expose] def LivePlan.fits (a : LivePlan) : Bool :=
  a.checked && a.before.isEmpty && decide (a.words ≤ a.width + 1) &&
    decide (a.words ≤ 512) && decide (a.body.length + 5 ≤ 1400000)

/-- The raw predicate is a leaf. Its operand temporaries are r1, r2 and
its input base is r6, leaving three caller-save registers for the first
three colors. Vault and shell embedding retain those registers for the
surrounding code and use the same checked coloring with all slots spilled. -/
@[expose] def colorReg : Fin 3 → SbpfReg
  | 0 => .r3
  | 1 => .r4
  | 2 => .r5

@[expose] def registerColor (off : UInt16) : Option (Fin 3) :=
  if off = liveOff 0 then some 0
  else if off = liveOff 1 then some 1
  else if off = liveOff 2 then some 2
  else none

set_option backward.match.sparseCases false in
/-- Length-preserving register assignment keeps every relative branch valid. -/
@[expose] def promoteSlot : SbpfInsn → SbpfInsn
  | .ldxdw d .r10 off =>
    match registerColor off with
    | some k => .mov64Reg d (colorReg k)
    | none => .ldxdw d .r10 off
  | .stxdw .r10 s off =>
    match registerColor off with
    | some k => .mov64Reg (colorReg k) s
    | none => .stxdw .r10 s off
  | i => i

theorem promoteSlot_boundary :
    promoteSlot (.ldxdw .r1 .r10 65528) = .mov64Reg .r1 .r3 ∧
    promoteSlot (.ldxdw .r2 .r10 65520) = .mov64Reg .r2 .r4 ∧
    promoteSlot (.stxdw .r10 .r1 65512) = .mov64Reg .r5 .r1 ∧
    promoteSlot (.ldxdw .r2 .r10 65504) = .ldxdw .r2 .r10 65504 ∧
    promoteSlot (.ldxdw .r2 .r6 0) = .ldxdw .r2 .r6 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The loader sets r0 to zero and r2 to the actual word count. A mismatch
returns immediately, before the first load. A match skips just this EXIT. -/
@[expose] def predicateCode (n : Nat) (body : List SbpfInsn) : List SbpfInsn :=
  .jeqImm .r2 (UInt32.ofNat n) 1 :: .exit ::
  .mov64Reg .r6 .r1 :: .mov64Imm .r0 1 :: (body.map promoteSlot ++ [.exit])

/-- A bad placement and a frame overflow both persist when another
instruction is prepended. Exactly 512 words are usable, including any
temporary for a dead store. -/
@[expose] def LivePlan.checkFrame (a : LivePlan) : Option LivePlan :=
  if a.checked && decide (a.words ≤ 512) then some a else none

private theorem checkFrame_fold (w : IndexedSlotOps) :
    w.foldrM (fun e a => (consumeOp e a).checkFrame) {} =
      (w.foldr consumeOp {}).checkFrame := by
  rw [← Array.foldrM_toList, ← Array.foldr_toList]
  induction w.toList with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldrM_cons, List.foldr_cons, ih]
    generalize es.foldr consumeOp {} = a
    unfold LivePlan.checkFrame
    by_cases h : (a.checked && decide (a.words ≤ 512)) = true
    · rw [ite_eq_left h] <;> rfl
    · rw [ite_eq_right h]
      symm
      apply ite_eq_right
      intro pass
      simp only [consumeOp, placeBefore, Bool.and_eq_true, decide_eq_true_eq, Nat.max_le] at pass
      exact h (Bool.and_eq_true_iff.mpr ⟨pass.1.2, decide_eq_true pass.2.2⟩)

/-- Shared checked body for the predicate, vault and embedded verifier.
Number once, then stop the backwards scan on the first impossible cut.
Callers embedding the body must establish the advertised input span. -/
@[expose] def checkedLiveBody (n : Nat) (ops : List (VOp UInt64)) :
    Option (List SbpfInsn) :=
  if decide (n ≤ 4096) && checkVProgWellScoped n ops then
    let w := (ops.foldl numberOp (0, #[])).2
    (w.foldrM (fun e a => (consumeOp e a).checkFrame) {}).bind fun a =>
      if a.fits then some a.body else none
  else none

/-- Early failure preserves both the success set and every emitted instruction. -/
theorem checkedLiveBody_eq (n : Nat) (ops : List (VOp UInt64)) :
    checkedLiveBody n ops =
      if decide (n ≤ 4096) && checkVProgWellScoped n ops then
        let a := allocateSlots 0 ops
        if a.fits then some a.body else none
      else none := by
  unfold checkedLiveBody allocateSlots
  split
  · dsimp only
    rw [checkFrame_fold]
    generalize (ops.foldl numberOp (0, #[])).2.foldr consumeOp {} = a
    unfold LivePlan.checkFrame
    split
    · rfl
    · next h =>
      symm
      apply ite_eq_right
      intro fits
      simp only [LivePlan.fits, Bool.and_eq_true, decide_eq_true_eq] at fits
      exact h (Bool.and_eq_true_iff.mpr ⟨fits.1.1.1.1, decide_eq_true fits.1.2⟩)
  · rfl

theorem checkedLiveBody_valid {n : Nat} {ops : List (VOp UInt64)} {body : List SbpfInsn}
    (h : checkedLiveBody n ops = some body) :
    let a := allocateSlots 0 ops
    n ≤ 4096 ∧ checkVProgWellScoped n ops = true ∧ a.checked = true ∧ a.before = [] ∧
      a.words ≤ a.width + 1 ∧ a.words ≤ 512 ∧ a.body.length + 5 ≤ 1400000 ∧
      body = a.body := by
  rw [checkedLiveBody_eq] at h
  split at h
  · rename_i scope
    simp only [Bool.and_eq_true, decide_eq_true_eq] at scope
    dsimp only at h
    split at h
    · rename_i fits
      simp only [LivePlan.fits, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at fits
      exact ⟨scope.1, scope.2, fits.1.1.1.1, fits.1.1.1.2, fits.1.1.2, fits.1.2, fits.2,
        (Option.some.inj h).symm⟩
    · contradiction
  · contradiction

/-- The raw predicate ABI owns its length check, setup and terminal EXIT. -/
@[expose] def compileVProgLiveSlots (numInputs : Nat) (ops : List (VOp UInt64)) :
    Option (List SbpfInsn) :=
  (checkedLiveBody numInputs ops).map (predicateCode numInputs)

theorem compileVProgLiveSlots_arity {n : Nat} {ops : List (VOp UInt64)} {code : List SbpfInsn}
    (h : compileVProgLiveSlots n ops = some code) : n ≤ 4096 := by
  obtain ⟨_, body, _⟩ := Option.map_eq_some_iff.mp h
  exact (checkedLiveBody_valid body).1

theorem compileVProgLiveSlots_checked {n : Nat} {ops : List (VOp UInt64)} {code : List SbpfInsn}
    (h : compileVProgLiveSlots n ops = some code) :
    let a := allocateSlots 0 ops
    checkVProgWellScoped n ops = true ∧ a.checked = true ∧ a.before = [] ∧
      a.words ≤ a.width + 1 ∧ a.words ≤ 512 ∧ a.body.length + 5 ≤ 1400000 ∧
      code = predicateCode n a.body := by
  obtain ⟨_, body, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_, scope, checks, empty, w, cap, cu, rfl⟩ := checkedLiveBody_valid body
  exact ⟨scope, checks, empty, w, cap, cu, rfl⟩

/-- Tampering with a live-through destination or the expected new wire fails.
Overwriting a source at its last use is legal. -/
theorem livePlacement_mutations :
    checkPlacement 1 (.negWire 0) ⟨[(0,0)],0⟩ [(1,0)] = true ∧
    checkPlacement 1 (.negWire 0) ⟨[(0,0)],0⟩ [(1,0),(0,0)] = false ∧
    checkPlacement 1 (.negWire 0) ⟨[(0,0)],0⟩ [(1,1)] = false ∧
    checkPlacement 1 (.assertZero 0) ⟨[],0⟩ [] = false ∧
    checkPlacement 1 (.loadInput 4096) ⟨[],0⟩ [] = false ∧
    checkPlacement 1 (.loadConst 1) ⟨[],512⟩ [] = false ∧
    compileVProgLiveSlots 1 [.assertZero 9] = none := by decide

set_option backward.match.sparseCases false in
/-- Inspect the exact displacement operand of each frame access. -/
@[expose] def frameOffset? : SbpfInsn → Option UInt16
  | .ldxb _ .r10 off | .ldxw _ .r10 off
  | .ldxdw _ .r10 off | .stxdw .r10 _ off => some off
  | _ => none

/-- A long-lived input and an evolving accumulator. For inputs [1,1] the final
accumulator must equal 1025. Losing the live-through equation changes this result. -/
@[expose] def liveSlotStress : List (VOp UInt64) :=
  [.loadInput 0, .loadInput 1] ++
    (List.range 1024).map (fun i => .addWires (i+1) 0) ++
    [.loadConst 1025, .subWires 1025 1026, .assertZero 1027]

@[expose] def liveSlotStressCheck : Bool :=
  let a := allocateSlots 0 liveSlotStress
  match compileVProgLiveSlots 2 liveSlotStress with
  | none => false
  | some code =>
    let words := code.map encodeInsnWord
    let offsets := code.filterMap frameOffset?
    liveSlotStress.length > 1000 && a.words == 2 && a.width == 2 &&
      offsets.isEmpty &&
      runMountedSbpf words [1,1] == some 1 && runMountedSbpf words [1,2] == some 0

end Aurora.Target.SbpfV3
end
