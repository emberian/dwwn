module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.LiveSlotSound
public import Aurora.Target.LiveSlotWidth
public import Aurora.Target.SbpfShell

public section

namespace Aurora.Target.SbpfV3

open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Target.Receiver
open Aurora.Mounts.SvmMount

private theorem placement_offsets (p : Placement) (op : VOp UInt64) :
    ∀ off ∈ (emitPlacement p op).filterMap frameOffset?,
      ∃ s, off = liveOff s ∧ s < placementWords p op := by
  cases op <;> simp [emitPlacement, selectVOp, emitLoadImm64, frameOffset?, placementWords,
    liveReads, or_imp, forall_and]
  all_goals
    repeat' apply And.intro
  all_goals
    refine ⟨_, rfl, Nat.lt_succ_of_le ?_⟩
    first
    | exact Nat.le_refl _
    | exact Nat.le_max_left _ _
    | exact Nat.le_max_right _ _
    | exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    | exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

private theorem allocated_offsets (n : Nat) (ops : List (VOp UInt64)) :
    ∀ off ∈ (allocateSlots n ops).body.filterMap frameOffset?,
      ∃ s, off = liveOff s ∧ s < (allocateSlots n ops).words := by
  induction ops generalizing n with
  | nil => intro _ h; cases h
  | cons op ops ih =>
    rw [allocateSlots_cons]
    let tail := allocateSlots (nextVDef n op) ops
    let p := proposeSlots n op tail.before
    intro off h
    change ∃ s, off = liveOff s ∧ s < max (placementWords p op) tail.words
    rw [placeBefore, List.filterMap_append] at h
    rcases List.mem_append.mp h with here | later
    · obtain ⟨s,ho,hs⟩ := placement_offsets p op off here
      exact ⟨s,ho,Nat.lt_of_lt_of_le hs (Nat.le_max_left _ _)⟩
    · obtain ⟨s,ho,hs⟩ := ih (nextVDef n op) off later
      exact ⟨s,ho,Nat.lt_of_lt_of_le hs (Nat.le_max_right _ _)⟩

private theorem promoted_offsets {code : List SbpfInsn} {off : UInt16}
    (h : off ∈ (code.map promoteSlot).filterMap frameOffset?) :
    off ∈ code.filterMap frameOffset? := by
  obtain ⟨_, hm, he⟩ := List.mem_filterMap.mp h
  obtain ⟨op, hmem, rfl⟩ := List.mem_map.mp hm
  refine List.mem_filterMap.mpr ⟨op, hmem, ?_⟩
  cases op with
  | ldxdw d b o =>
    cases b <;> try exact he
    cases h : registerColor o <;> simp only [promoteSlot, h, frameOffset?, reduceCtorEq] at he
    exact he
  | stxdw b s o =>
    cases b <;> try exact he
    cases h : registerColor o <;> simp only [promoteSlot, h, frameOffset?, reduceCtorEq] at he
    exact he
  | _ => exact he

/-- Every actual load and store from the frame has a negative, aligned offset
within the high-water mark. One spare word beyond peak liveness suffices. -/
theorem compileVProgLiveSlots_footprint {n : Nat} {ops : List (VOp UInt64)} {code : List SbpfInsn}
    (hc : compileVProgLiveSlots n ops = some code) :
    ∀ off ∈ code.filterMap frameOffset?, ∃ s, off = 0 - slotOff (s+1) ∧
      s < 512 ∧ s < (allocateSlots 0 ops).words ∧ s ≤ (allocateSlots 0 ops).width := by
  obtain ⟨_,_,_,_,frame,_,rfl⟩ := compileVProgLiveSlots_checked hc
  intro off h
  simp only [predicateCode, List.filterMap_cons, frameOffset?, List.filterMap_append,
    List.filterMap_nil, List.append_nil] at h
  obtain ⟨s,ho,hs⟩ := allocated_offsets 0 ops off (promoted_offsets h)
  have lt := Nat.lt_of_lt_of_le hs frame
  exact ⟨s,ho.trans (liveOff_eq s lt),lt,hs,
    Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hs (allocateSlots_words_le _ _))⟩

private theorem inRegisters (s : Nat) (hs : s < 3) :
    (registerColor (liveOff s)).isSome = true := by
  match s with
  | 0 | 1 | 2 => rfl
  | _ + 3 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left _ _) hs)

private theorem smallPlacement (p : Placement) (op : VOp UInt64) (h : placementWords p op ≤ 3) :
    ((emitPlacement p op).map promoteSlot).filterMap frameOffset? = [] := by
  have load (d : SbpfReg) (s : Nat) (hs : s + 1 ≤ 3) :
      frameOffset? (promoteSlot (.ldxdw d .r10 (liveOff s))) = none := by
    obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp (inRegisters s hs)
    rw [promoteSlot, hk]; rfl
  have save (s : Nat) (hs : s + 1 ≤ 3) :
      frameOffset? (promoteSlot (.stxdw .r10 .r1 (liveOff s))) = none := by
    obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp (inRegisters s hs)
    rw [promoteSlot, hk]; rfl
  cases op <;>
    simp only [placementWords, liveReads, List.foldl_cons, List.foldl_nil, Nat.max_le] at h
  all_goals
    try obtain ⟨h, h₁⟩ := h
    try obtain ⟨h, h₂⟩ := h
    simp (disch := assumption) only
      [emitPlacement, selectVOp, emitLoadImm64, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.filterMap_cons, save, load] <;> rfl

private theorem smallPlan (n : Nat) (ops : List (VOp UInt64))
    (h : (allocateSlots n ops).words ≤ 3) :
    ((allocateSlots n ops).body.map promoteSlot).filterMap frameOffset? = [] := by
  induction ops generalizing n with
  | nil => rfl
  | cons op ops ih =>
    simp only [allocateSlots_cons, placeBefore, Nat.max_le] at h ⊢
    rw [List.map_append, List.filterMap_append, smallPlacement _ _ h.1, ih _ h.2]
    rfl

/-- No scratch-frame instruction survives when the entire plan fits in the
three caller-save colors. This quantifies over the actual emitted code. -/
theorem compileVProgLiveSlots_no_spills {n : Nat} {ops : List (VOp UInt64)} {code : List SbpfInsn}
    (hc : compileVProgLiveSlots n ops = some code)
    (small : (allocateSlots 0 ops).words ≤ 3) :
    code.filterMap frameOffset? = [] := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := compileVProgLiveSlots_checked hc
  simp only [predicateCode, List.filterMap_cons, frameOffset?, List.filterMap_append,
    List.filterMap_nil, List.append_nil, smallPlan _ _ small]

/-- With four simultaneously live inputs the fourth location must be a
spill. The three nearest frame words are never touched. -/
theorem fourth_color_spills :
    let ops : List (VOp UInt64) := [.loadInput 0, .loadInput 1, .loadInput 2, .loadInput 3,
      .assertZero 0, .assertZero 1, .assertZero 2, .assertZero 3]
    (compileVProgLiveSlots 4 ops).map (List.filterMap frameOffset?) = some [65504, 65504] := by
  decide +kernel

private theorem placement_length (p : Placement) (op : VOp UInt64) :
    (emitPlacement p op).length ≤ 8 := by
  cases op <;> simp only [emitPlacement, selectVOp, emitLoadImm64,
    List.length_append, List.length_cons, List.length_nil] <;> decide

/-- Reserve eight instructions per operation even when several definitions
reuse the same slot. -/
theorem allocatedLength (n : Nat) (ops : List (VOp UInt64)) :
    (allocateSlots n ops).body.length ≤ 8 * ops.length := by
  induction ops generalizing n with
  | nil => exact Nat.le_refl _
  | cons op ops ih =>
    simp only [allocateSlots_cons, placeBefore, List.length_append, List.length_cons]
    exact Nat.le_trans (Nat.add_le_add (placement_length _ _) (ih _))
      (by rw [Nat.mul_succ, Nat.add_comm]; exact Nat.le_refl _)

/-- Bound the instruction count visible to the raw ABI. Only arithmetic and
memory operations occur in this kernel, so the mounted meter charges one CU
per executed instruction. The count includes the possibly skipped EXIT. -/
theorem compileVProgLiveSlots_length {n : Nat} {prog : TwoStratumProg UInt64}
    {code : List SbpfInsn} (hc : compileVProgLiveSlots n prog.vops = some code) :
    code.length ≤ twoStratumSbpfCuBound prog := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := compileVProgLiveSlots_checked hc
  simp only [predicateCode, List.length_cons, List.length_append, List.length_map,
    List.length_nil, twoStratumSbpfCuBound]
  exact Nat.add_le_add_right (allocatedLength 0 prog.vops) 5

/-- Sufficient source-level conditions for compilation and execution. The
bound reserves one temporary beyond peak liveness. The more precise checker
also admits programs using all 512 slots where no extra temporary is needed. -/
theorem compileVProgLiveSlots_total (xs : List UInt64) (ops : List (VOp UInt64))
    (scope : checkVProgWellScoped xs.length ops = true)
    (input : xs.length ≤ 4096) (width : (allocateSlots 0 ops).width < 512)
    (budget : 8 * ops.length + 5 ≤ 1400000) :
    ∃ code, compileVProgLiveSlots xs.length ops = some code ∧
      runMountedSbpf (code.map encodeInsnWord) xs =
        some (if (evalVProg u64RingModel xs ops).2 then 1 else 0) := by
  have bound : (allocateSlots 0 ops).body.length + 5 ≤ 1400000 := by
    exact Nat.le_trans (Nat.add_le_add (allocatedLength 0 ops) (Nat.le_refl 5)) budget
  have hc := compileVProgLiveSlots_complete _ _ scope input width bound
  exact ⟨_, hc, compileVProgLiveSlots_sound _ _ _ hc⟩

/-- Is the raw predicate representable? Inputs live outside the frame. -/
@[expose] def fitsFrame (numInputs : Nat) (ops : List (VOp UInt64)) : Bool :=
  (compileVProgLiveSlots numInputs ops).isSome

/-- The raw algebraic ABI accepts caller-authenticated words. Programs
with a shell use the instruction-data ABI of `compileTwoStratumToSbpf`. -/
@[expose] def verifierWords : List UInt64 :=
  ((compileVProgLiveSlots 4 demoVopsU64).getD []).map encodeInsnWord

theorem emittedSbpfV3_executes_in_SvmMount :
    runMountedSbpf verifierWords [7, 11, 77, 76] = some 1 ∧
    runMountedSbpf verifierWords [7, 11, 76, 76] = some 0 := by
  have compiled : (compileVProgLiveSlots 4 demoVopsU64).isSome = true := by decide +kernel
  unfold verifierWords
  cases hc : compileVProgLiveSlots 4 demoVopsU64 with
  | none => rw [hc] at compiled; contradiction
  | some code =>
    exact ⟨compileVProgLiveSlots_sound [7,11,77,76] demoVopsU64 code hc,
      compileVProgLiveSlots_sound [7,11,76,76] demoVopsU64 code hc⟩

end Aurora.Target.SbpfV3
end
