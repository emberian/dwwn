module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveLiveSteps

/-! Backwards live maps interpreted in the caller's first sBPF frame.
The verdict is a source-level VOp evaluation. The mounted poststate has the
same input image, caller-owned stack bytes, payload pointer and saved registers. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Core.Syntax Aurora.Target.Receiver Aurora.Mounts.SvmMount Aurora.Target.SbpfV3

namespace VaultLive

open Transfer (addr)

private structure Holding (keep : Nat) (s : ByteArray)
    (m : LiveMap) (tape : List UInt64) (ok : Bool) (r : Regs) (t : ByteArray) : Prop where
  frame : t.size = 4096
  verdict : r 0 = (if ok then 1 else 0)
  ptr : r 10 = stackRegionStart + 4096
  saved : Saved keep s t
  live : ∀ i j, (i,j) ∈ m → keep + j < 512 ∧
    loadLE64 t (addr keep j) 8 = vTapeGet u64RingModel tape i

private def Result (keep : Nat) (s b : ByteArray) (code : List SbpfInsn)
    (r : Regs) (t : ByteArray) (m : LiveMap) (state : List UInt64 × Bool) : Prop :=
  ∃ r' t', Transfer b code r t r' t' ∧ Holding keep s m state.1 state.2 r' t'

variable {keep : Nat} {s b t : ByteArray} {m after : LiveMap} {p : Placement}
    {tape xs : List UInt64} {ok : Bool} {r : Regs}

private theorem loadWire (inv : Holding keep s m tape ok r t)
    (a : Regs) (hp : a 10 = r 10) (d : SbpfReg) (hd : d.mounted.val < 3)
    (i : Nat) (hi : (i, liveLoc m i) ∈ m) :
    Transfer b [.ldxdw d .r10 (liveOff (liveLoc m i) - slotOff keep)] a t
      (setRegFn a d.mounted (vTapeGet u64RingModel tape i)) t := by
  obtain ⟨fit, val⟩ := inv.live _ _ hi
  rw [← val]
  exact Transfer.read _ _ d hd fit (hp.trans inv.ptr) inv.frame

private theorem storeWire (inv : Holding keep s p.before tape ok r t)
    (check : checkStore tape.length p after = true)
    (fit : fits keep (.stxdw .r10 .r1 (liveOff p.dst)) = true)
    {code : List SbpfInsn} {a : Regs} {v : UInt64}
    (step : Transfer b code r t a t) (same : a 0 = r 0) (val : a 1 = v) :
    Result keep s b (code ++ [.stxdw .r10 .r1 (liveOff p.dst - slotOff keep)])
      r t after (tape ++ [v], ok) := by
  replace check := checkStore_sound check
  have room := Transfer.store_fits check.1 fit
  have hp := (step.same 10 (by decide)).trans inv.ptr
  have wr := Transfer.write (b := b) keep p.dst room hp inv.frame
  rw [val] at wr
  refine ⟨a, _, step.append wr, ?_, same.trans inv.verdict, hp, ?_, ?_⟩
  · rw [size_storeLE64, inv.frame]
  · intro i hi
    rw [storeLE64, get_storeLE_other _ _ _ _ _ (by unfold addr; omega)]
    exact inv.saved i hi
  intro i j mem
  have goal := check.2 (i,j) mem
  dsimp only at goal
  split at goal
  · rename_i h
    subst i
    have eq : j = p.dst := of_decide_eq_true goal
    subst j
    refine ⟨room, ?_⟩
    rw [loadLE64_storeLE64_same _ _ _ (by rw [inv.frame]; unfold addr; omega)]
    simp [vTapeGet]
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at goal
    obtain ⟨hj, hjv⟩ := inv.live _ _ goal.2
    refine ⟨hj, ?_⟩
    rw [loadLE64_storeLE64_other _ _ _ _ (by unfold addr; omega), hjv, vTapeGet_append_single,
      beq_eq_false_iff_ne.mpr h]
    rfl

private theorem placed (base : SbpfReg)
    (inv : Holding keep s p.before tape ok r t)
    (args : Inputs keep (r base.mounted) b s xs)
    (op : VOp UInt64)
    (scope : vopReadsInScope xs.length tape.length op = true)
    (check : checkPlacement tape.length op p after = true)
    (fit : (emitPlacement p op).all (fits keep) = true) :
    Result keep s b ((emitPlacement p op).map (relocate base keep)) r t after
      (evalVOp u64RingModel xs (tape, ok) op) := by
  have hd := Bool.and_eq_true_iff.mp check
  have read (a : Regs) (hp : a 10 = r 10) (d : SbpfReg) (h : d.mounted.val < 3)
      (i : Nat) (hi : i ∈ liveReads op) :=
    loadWire (b := b) inv a hp d h i (of_decide_eq_true
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hd.1 i hi)).2)
  have write := hd.2
  have fitsStore (mem : .stxdw .r10 .r1 (liveOff p.dst) ∈ emitPlacement p op) :=
    List.all_eq_true.mp fit _ mem
  cases op with
  | loadConst c =>
    obtain ⟨a, hc, hz, hv⟩ := Transfer.imm b t r c
    exact storeWire inv write (fitsStore (by simp [emitPlacement,selectVOp])) hc hz hv
  | loadInput i =>
    obtain ⟨hi, hStore⟩ := Bool.and_eq_true_iff.mp write
    have ld := Transfer.input base args inv.frame inv.saved
      (of_decide_eq_true scope) (of_decide_eq_true hi)
    exact storeWire inv hStore (fitsStore (.tail _ (.head _))) ld rfl rfl
  | addWires i j =>
    have first := read r rfl .r1 (by decide) i (.head _)
    have both := first.append (read (setRegFn r 1 (vTapeGet u64RingModel tape i)) rfl .r2 (by decide) j (.tail _ (.head _)))
    exact storeWire inv write (fitsStore (by simp [emitPlacement,selectVOp]))
      (both.append (Transfer.add _ _ _)) rfl rfl
  | subWires i j =>
    have first := read r rfl .r1 (by decide) i (.head _)
    have both := first.append (read (setRegFn r 1 (vTapeGet u64RingModel tape i)) rfl .r2 (by decide) j (.tail _ (.head _)))
    exact storeWire inv write (fitsStore (by simp [emitPlacement,selectVOp]))
      (both.append (Transfer.sub _ _ _)) rfl (UInt64.sub_eq_add_neg _ _)
  | mulWires i j =>
    have first := read r rfl .r1 (by decide) i (.head _)
    have both := first.append (read (setRegFn r 1 (vTapeGet u64RingModel tape i)) rfl .r2 (by decide) j (.tail _ (.head _)))
    exact storeWire inv write (fitsStore (by simp [emitPlacement,selectVOp]))
      (both.append (Transfer.mul _ _ _)) rfl rfl
  | negWire i =>
    have first := Transfer.mov b t r .r1 0 (by decide)
    have both := first.append (read (setRegFn r 1 0) rfl .r2 (by decide) i (.head _))
    exact storeWire inv write (fitsStore (by simp [emitPlacement,selectVOp]))
      (both.append (Transfer.sub _ _ _)) rfl
      ((UInt64.sub_eq_add_neg 0 _).trans (UInt64.zero_add _))
  | scaleWire c i =>
    obtain ⟨a, hc, hz, hv⟩ := Transfer.imm b t r c
    have both := hc.append (read a (hc.same 10 (by decide)) .r2 (by decide) i (.head _))
    exact storeWire inv write (fitsStore (by simp [emitPlacement,selectVOp]))
      (both.append (Transfer.mul _ _ _)) hz (congrArg (· * vTapeGet u64RingModel tape i) hv)
  | assertZero i =>
    have first := read r rfl .r1 (by decide) i (.head _)
    obtain ⟨a, ha, hz⟩ := Transfer.assertZero b t
      (setRegFn r 1 (vTapeGet u64RingModel tape i))
    have both := first.append ha
    refine ⟨a, t, both, inv.frame, ?_, (both.same 10 (by decide)).trans inv.ptr, inv.saved, ?_⟩
    · change a 0 = if ok && decide (vTapeGet u64RingModel tape i = 0) then 1 else 0
      change a 0 = (if vTapeGet u64RingModel tape i = 0 then r 0 else 0) at hz
      rw [hz, inv.verdict]
      split <;> simp_all only [decide_true, decide_false, Bool.and_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
    · intro i j mem
      exact inv.live i j ((List.isSuffixOf_iff_suffix.mp write).subset mem)

private theorem all_placed (base : SbpfReg) (hb : isBase base = true)
    (ops : List (VOp UInt64))
    (inv : Holding keep s (allocateSlots tape.length ops).before tape ok r t)
    (args : Inputs keep (r base.mounted) b s xs)
    (scope : checkVProgWellScopedFrom xs.length tape.length ops = true)
    (check : (allocateSlots tape.length ops).checked = true)
    (fit : (allocateSlots tape.length ops).body.all (fits keep) = true) :
    Result keep s b ((allocateSlots tape.length ops).body.map (relocate base keep)) r t []
      (ops.foldl (evalVOp u64RingModel xs) (tape, ok)) := by
  induction ops generalizing tape ok r t with
  | nil => exact ⟨r,t, Transfer.nil _ _ _, inv⟩
  | cons op ops ih =>
    rw [allocateSlots_cons] at check inv fit ⊢
    let tail := allocateSlots (nextVDef tape.length op) ops
    let q := proposeSlots tape.length op tail.before
    rw [checkVProgWellScopedFrom, Bool.and_eq_true] at scope
    have pass : checkPlacement tape.length op q tail.before = true ∧ tail.checked = true :=
      Bool.and_eq_true_iff.mp check
    have room : (emitPlacement q op).all (fits keep) = true ∧ tail.body.all (fits keep) = true :=
      by
        change (emitPlacement q op ++ tail.body).all (fits keep) = true at fit
        rw [List.all_append, Bool.and_eq_true] at fit
        exact fit
    obtain ⟨a,u,first,next⟩ := placed (p := q) (after := tail.before)
      base inv args op scope.1 pass.1 room.1
    let st := evalVOp u64RingModel xs (tape, ok) op
    have len : st.1.length = nextVDef tape.length op := by
      cases op <;> simp [st, evalVOp, nextVDef]
    have ge : 3 ≤ base.mounted.val := (of_decide_eq_true (p := 3 ≤ base.mounted.val ∧
      base.mounted.val ≤ 9) hb).1
    obtain ⟨z,v,rest,final⟩ := ih (tape := st.1) (ok := st.2) (r := a) (t := u)
      (by rw [len]; exact next) (by rw [first.same _ ge]; exact args)
      (by rw [len]; exact scope.2) (by rw [len]; exact pass.2)
      (by rw [len]; exact room.2)
    rw [len] at rest
    rw [placeBefore, List.map_append]
    exact ⟨z,v, first.append rest, final⟩


/-- A live wire in the lowest available word, after reserving 511 words.
This is a nonempty allocation with only one remaining scratch word. -/
private theorem one_slot :
    let r : Regs := fun i => if i = 10 then stackRegionStart + 4096 else 1
    let s := zeroBytes 4096
    let t := storeLE64 s 0 19 8
    Holding 511 s [(0,0)] [19] true r t := by
  intro r s t
  have hs : s.size = 4096 := Array.size_replicate
  refine ⟨by unfold t; rw [size_storeLE64, hs], rfl, rfl, ?_, ?_⟩
  · intro i hi
    exact get_storeLE_other s 0 _ 8 i (.inr (by omega))
  · intro i j hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
    exact ⟨by decide, loadLE64_storeLE64_same s 0 19 (by rw [hs]; decide)⟩

end VaultLive

open VaultLive

/-- Across every successful compilation, the dynamic-pointer predicate
has exactly the source verdict. The installed instruction stream preserves
every byte of the caller's reserved stack area and the entire input region.
No assumption about the initial values of the allocator's scratch slots. -/
theorem compileVaultLiveBody_sound {base : SbpfReg} {keep : Nat}
    {xs : List UInt64} {ops : List (VOp UInt64)} {code : List SbpfInsn}
    {r : Regs} {b s : ByteArray}
    (built : compileVaultLiveBody base keep xs.length ops = some code)
    (args : Inputs keep (r base.mounted) b s xs)
    (frame : s.size = 4096) (hp : r 10 = stackRegionStart + 4096) :
    ∃ a t, Transfer b code r s a t ∧ t.size = 4096 ∧ Saved keep s t ∧
      a 0 = if (evalVProg u64RingModel xs ops).2 then 1 else 0 := by
  obtain ⟨hb, _, scope, check, empty, fit, rfl⟩ := compileVaultLiveBody_checked built
  have init := Transfer.mov b s r .r0 1 (by decide)
  let r' := setRegFn r 0 1
  have hi : Holding keep s (allocateSlots 0 ops).before [] true r' s := by
    rw [empty]
    exact ⟨frame, rfl, hp, fun _ _ => rfl, fun _ _ h => (List.not_mem_nil h).elim⟩
  have ge : 3 ≤ base.mounted.val := (of_decide_eq_true (p := 3 ≤ base.mounted.val ∧
    base.mounted.val ≤ 9) hb).1
  have inp : Inputs keep (r' base.mounted) b s xs := by
    change Inputs keep (setRegFn r SbpfReg.r0.mounted (1 : UInt32).toUInt64 base.mounted) b s xs
    rw [init.same _ ge]
    exact args
  obtain ⟨a,t,run,post⟩ := all_placed (tape := []) (ok := true) (t := s) base hb ops hi inp scope check fit
  exact ⟨a, t, init.append run, post.frame, post.saved, post.verdict⟩

/-- Substitute the exact instruction image into a proved continuation. -/
theorem Returns.in_image {pre code : List SbpfInsn} {r : Regs} {b s : ByteArray} {out : UInt64 × ByteArray}
    (img : StrictSbpfImage) (image : img.words = (pre ++ code).map encodeInsnWord)
    (bound : 8 * img.words.length < 2^32) (run : Returns code r b s out) :
    ∀ cu, img.words.length - pre.length ≤ cu →
      runVault cu (vaultState img.words.toArray pre.length cu r b s) = some out := by
  intro cu hcu
  rw [image, List.length_map, List.length_append, Nat.add_sub_cancel_left] at hcu
  rw [image, List.length_map, List.length_append] at bound
  rw [image]
  apply run _ _ _ (by omega) hcu
  intro j i h
  rw [List.getElem?_toArray, List.getElem?_map,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, h]
  rfl

/-- Run the installed image from the first predicate instruction, with the
registers supplied by a caller. The byte position of the kernel follows from
the compiled prefix. The continuation sees only the source verdict, with
r3..r10 and the caller's reserved bytes intact. -/
theorem compileVaultElf_exec {base : SbpfReg} {keep : Nat} {xs : List UInt64}
    {ops : List (VOp UInt64)} {before after : List SbpfInsn}
    {r : Regs} {b s elf : ByteArray} {out : UInt64 × ByteArray}
    (built : compileVaultElf base keep xs.length ops before after = some elf)
    (args : Inputs keep (r base.mounted) b s xs)
    (frame : s.size = 4096) (hp : r 10 = stackRegionStart + 4096)
    (k : ∀ a t, (∀ j : SvmReg, 3 ≤ j.val → a j = r j) →
      t.size = 4096 → Saved keep s t →
      a 0 = (if (evalVProg u64RingModel xs ops).2 then 1 else 0) →
      Returns after a b t out) :
    ∃ image, loadStrictSbpfV3 elf = some image ∧
      ∀ cu, image.words.length - before.length ≤ cu →
        runVault cu (vaultState image.words.toArray before.length cu r b s) = some out := by
  obtain ⟨body,hbody,size,image⟩ := compileVaultElf_image built
  obtain ⟨a,t,run,hs,saved,hv⟩ := compileVaultLiveBody_sound hbody args frame hp
  have result := run.run after out (k a t run.same hs saved hv)
  cases he : loadStrictSbpfV3 elf with
  | none => rw [he] at image; contradiction
  | some img =>
    rw [he, Option.map_some, Option.some.injEq] at image
    rw [List.append_assoc] at image size
    have bound : 8 * img.words.length < 2^32 := by
      rw [image, List.length_map]
      omega
    exact ⟨img, rfl, Returns.in_image img image bound result⟩

/-- With a one-instruction observation continuation the installed raw
predicate returns the exact source verdict. A successful evaluation
requires no hypothesis about the supplied words or input contents. -/
theorem compileVaultElf_exit (ops : List (VOp UInt64)) (keep start n : Nat)
    (elf b : ByteArray)
    (built : compileVaultElf .r7 keep n ops [] [.exit] = some elf)
    (room : start + 8*n ≤ b.size) (region : start + 8*n ≤ 2^32) :
    let xs := readWordsFrom b start n
    let r : Regs := fun j => if j = 7 then inputRegionStart + UInt64.ofNat start
      else if j = 10 then stackRegionStart + 4096 else 0
    ∃ img, loadStrictSbpfV3 elf = some img ∧
      runVault img.words.length (vaultState img.words.toArray 0 img.words.length r b
        (zeroBytes 4096)) =
        some (if (evalVProg u64RingModel xs ops).2 then 1 else 0,b) := by
  intro xs r
  have h : xs.length = n := length_readWordsFrom _ _ _
  have args : Inputs keep (r SbpfReg.r7.mounted) b (zeroBytes 4096) xs :=
    inputs_buffer keep b _ start n room region
  let val : UInt64 := if (evalVProg u64RingModel xs ops).2 then 1 else 0
  obtain ⟨img, image, run⟩ := compileVaultElf_exec (base := .r7) (r := r) (s := zeroBytes 4096)
    (ops := ops) (before := []) (after := [.exit]) (elf := elf)
    (out := (val, b)) (by rw [h]; exact built) args Array.size_replicate rfl
    (fun a t _ _ _ hv => by unfold val; rw [← hv]; exact returns_exit)
  exact ⟨img, image, run _ (Nat.le_refl _)⟩

/-- A strict ELF kernel actually observes the top bit of the last word in a
4096-word window starting above eight full aligned account reservations.
Its final test must return false without a VM fault. -/
theorem compileVaultElf_far_input :
    let ops : List (VOp UInt64) := [.loadInput 4095, .assertZero 0]
    let b := storeLE64 (zeroBytes 115472) 115464 0x8000000000000001 8
    let r : Regs := fun j => if j = 7 then inputRegionStart + 82704
      else if j = 10 then stackRegionStart + 4096 else 0
    ∃ elf img,
      compileVaultElf .r7 8 4096 ops [] [.exit] = some elf ∧
      loadStrictSbpfV3 elf = some img ∧
      runVault img.words.length (vaultState img.words.toArray 0 img.words.length r b
        (zeroBytes 4096)) = some (0,b) := by
  intro ops b r
  have h : (compileVaultElf .r7 8 4096 ops [] [.exit]).isSome = true := rfl
  obtain ⟨elf,built⟩ := Option.isSome_iff_exists.mp h
  have size : b.size = 115472 := by unfold b; rw [size_storeLE64]; exact Array.size_replicate
  obtain ⟨img, loaded, run⟩ := compileVaultElf_exit ops 8 82704 4096 elf b built
    (by rw [size]; decide) (by decide)
  have ev : (evalVProg u64RingModel (readWordsFrom b 82704 4096) ops).2 = false := by
    simp only [evalVProg, ops, List.foldl_cons, List.foldl_nil, evalVOp,
      get_readWordsFrom b 82704 4096 4095 (by decide)]
    rw [loadLE64_storeLE64_same _ _ _ (by rw [show (zeroBytes 115472).size = 115472 from Array.size_replicate]; decide)]
    rfl
  rw [ev] at run
  exact ⟨elf,img,built,loaded,run⟩

end Aurora.Target.ChainPackage
end
