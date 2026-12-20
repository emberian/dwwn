module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.LiveSlotAlloc
public import Aurora.Target.LiveSlotAlu
public import Aurora.Target.LiveSlotMemStep

set_option autoImplicit false
public section
namespace Aurora.Target.SbpfV3

open Aurora.Core.Syntax
open Aurora.Target.Receiver
open Aurora.Mounts.SvmMount

/-!
A checked allocation is a backwards simulation certificate. A live equation
(i,s) means exactly that color s holds wire i in r3..5 or a spill slot. No agreement is
needed at dead slots. Composition below uses the mount's own decoder, byte
arrays, fuel, compute meter, and architectural exit.
-/

/-- A physical color is held either by its dedicated caller-save register or
by a single 64-bit frame slot. -/
private def cell (r : Regs) (b : ByteArray) (s : Nat) : UInt64 :=
  match registerColor (liveOff s) with
  | some k => r (colorReg k).mounted
  | none => loadLE64 b (8 * physicalSlot s) 8

private theorem cell_frame {t r : Regs} (h : t 3 = r 3 ∧ t 4 = r 4 ∧ t 5 = r 5)
    (b : ByteArray) (s : Nat) : cell t b s = cell r b s := by
  unfold cell
  cases registerColor (liveOff s) with
  | none => rfl
  | some k =>
    match k with
    | 0 => exact h.1
    | 1 => exact h.2.1
    | 2 => exact h.2.2

private theorem runsMove (xs : List UInt64) (r : Regs) (b : ByteArray) (dst src : SbpfReg) :
    Runs xs [.mov64Reg dst src] r b (setRegFn r dst.mounted (r src.mounted)) b := by
  apply runsOne (.alu .w64 .mov dst.mounted (.reg src.mounted))
  · simp only [decodeSvmV3, encodeInsnWord, packSbpfWord_roundtrip]
    rfl
  · intro _ _ _
    rfl

private theorem coloredOff {o : UInt16} {k : Fin 3} (h : registerColor o = some k) :
    o = liveOff k.val := by
  unfold registerColor at h
  split at h
  · cases h; assumption
  split at h
  · cases h; assumption
  split at h
  · cases h; assumption
  contradiction

private theorem liveOff_injective {s d : Nat} (hs : s < 512) (hd : d < 512)
    (h : liveOff s = liveOff d) : s = d := by
  apply physicalSlot_injective hs hd
  have e := congrArg (· + (4096 : UInt16)) h
  simp only [liveOff, UInt16.sub_add_cancel] at e
  have small (x : Nat) : (slotOff (physicalSlot x)).toNat = 8 * physicalSlot x := by
    apply Nat.mod_eq_of_lt
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.le_of_lt (physicalSlot_bound _))) (by decide)
  have he := congrArg UInt16.toNat e
  rw [small, small] at he
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) he

private theorem promoted_write (xs : List UInt64) (t : Regs) (b : ByteArray) (dst : Nat)
    (h : dst < 512) (sz : b.size = stackFrameSize)
    (hp : t 10 = stackRegionStart + UInt64.ofNat stackFrameSize) :
    ∃ u c, Runs xs [promoteSlot (.stxdw .r10 .r1 (liveOff dst))] t b u c ∧
      c.size = stackFrameSize ∧ u 0 = t 0 ∧ u 6 = t 6 ∧ u 10 = t 10 ∧
      ∀ s, s < 512 → cell u c s = if s = dst then t 1 else cell t b s := by
  rw [promoteSlot]
  cases hd : registerColor (liveOff dst) with
  | some k =>
    refine ⟨_, b, runsMove xs t b (colorReg k) .r1, sz, ?_, ?_, ?_, ?_⟩
    · match k with | 0 | 1 | 2 => rfl
    · match k with | 0 | 1 | 2 => rfl
    · match k with | 0 | 1 | 2 => rfl
    intro s hs
    split
    · rename_i he
      subst s
      rw [cell, hd]
      simp only [setRegFn, decide_true, ↓reduceIte]; rfl
    · rename_i he
      unfold cell
      cases hc : registerColor (liveOff s) with
      | none => rfl
      | some l =>
        have ne : (colorReg l).mounted ≠ (colorReg k).mounted := by
          intro e
          have h₀ (j : Fin 3) : (colorReg j).mounted.val = j.val + 3 := by
            match j with | 0 | 1 | 2 => rfl
          have eq := congrArg Fin.val e
          rw [h₀, h₀] at eq
          exact he (liveOff_injective hs h ((coloredOff hc).trans
            ((congrArg liveOff (Nat.add_right_cancel eq)).trans (coloredOff hd).symm)))
        simp only [setRegFn, decide_eq_false ne, Bool.false_eq_true, ↓reduceIte]
  | none =>
    refine ⟨t, _, runsWrite xs t b (physicalSlot dst) (physicalSlot_bound _) sz hp,
      (ChainPackage.size_storeLE64 _ _ _ _).trans sz, rfl, rfl, rfl, ?_⟩
    intro s hs
    have fits (x : Nat) : 8 * physicalSlot x + 8 ≤ b.size := by
      rw [sz, ← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (physicalSlot_bound _)
    split
    · rename_i he
      subst s
      rw [cell, hd]
      exact (read_storeLE64 b _ _ _ (fits dst) (fits dst)).trans (ite_eq_left rfl)
    · rename_i he
      unfold cell
      cases registerColor (liveOff s) with
      | some l => rfl
      | none =>
        exact (read_storeLE64 b _ _ _ (fits dst) (fits s)).trans
          (ite_eq_right (fun e => he (physicalSlot_injective hs h e)))

private structure LiveInv (m : LiveMap) (tape : List UInt64) (ok : Bool)
    (r : Regs) (b : ByteArray) : Prop where
  frame : b.size = stackFrameSize
  verdict : r 0 = (if ok then 1 else 0)
  input : r 6 = inputRegionStart
  ptr : r 10 = stackRegionStart + UInt64.ofNat stackFrameSize
  live : ∀ i s, (i,s) ∈ m → s < 512 ∧ cell r b s = vTapeGet u64RingModel tape i

private theorem liveInv_initial (n : Nat) : LiveInv [] [] true (initRegs n) (zeroBytes stackFrameSize) := by
  refine ⟨Array.size_replicate, rfl, rfl, rfl, ?_⟩
  intro i s h
  cases h

/-- After a one-word load, the first live value is in r3. Neither the
frame nor the length register supplies the value. -/
private theorem liveInv_register_witness :
    LiveInv [(0,0)] [77] true (setRegFn (initRegs 1) 3 77) (zeroBytes stackFrameSize) := by
  refine ⟨Array.size_replicate, rfl, rfl, rfl, ?_⟩
  intro i s h
  have pair := List.mem_singleton.mp h
  cases pair
  exact ⟨by decide, rfl⟩

private def BlockResult (xs : List UInt64) (code : List SbpfInsn) (r : Regs)
    (b : ByteArray) (after : LiveMap) (state : List UInt64 × Bool) : Prop :=
  ∃ r' b', Runs xs code r b r' b' ∧ LiveInv after state.1 state.2 r' b'

private theorem loadLive {m : LiveMap} {tape : List UInt64} {ok : Bool}
    {r : Regs} {b : ByteArray} (inv : LiveInv m tape ok r b)
    (xs : List UInt64) (src : Regs) (hp : src 10 = stackRegionStart + UInt64.ofNat stackFrameSize)
    (same : src 3 = r 3 ∧ src 4 = r 4 ∧ src 5 = r 5)
    (dst : SbpfReg) (i : Nat) (h : (i,liveLoc m i) ∈ m) :
    Runs xs [promoteSlot (.ldxdw dst .r10 (liveOff (liveLoc m i)))] src b
      (setRegFn src dst.mounted (vTapeGet u64RingModel tape i)) b := by
  have value := (inv.live i _ h).2
  rw [← value, ← cell_frame same, promoteSlot, cell]
  cases registerColor (liveOff (liveLoc m i)) with
  | none => exact runsRead xs src b dst _ (physicalSlot_bound _) inv.frame hp
  | some k => exact runsMove xs src b dst (colorReg k)

private theorem storeLive {p : Placement} {after : LiveMap} {tape : List UInt64}
    {ok : Bool} {r : Regs} {b : ByteArray} (inv : LiveInv p.before tape ok r b)
    (check : checkStore tape.length p after = true)
    {xs : List UInt64} {code : List SbpfInsn} {t : Regs}
    (h : Runs xs code r b t b)
    (hz : t 0 = r 0) (hb : t 6 = r 6) (hp : t 10 = r 10)
    (same : t 3 = r 3 ∧ t 4 = r 4 ∧ t 5 = r 5) {v : UInt64} (hv : t 1 = v) :
    BlockResult xs (code ++ [promoteSlot (.stxdw .r10 .r1 (liveOff p.dst))]) r b after
      (tape ++ [v], ok) := by
  replace check := checkStore_sound check
  obtain ⟨u,c,hw,sz,h0,h6,h10,values⟩ :=
    promoted_write xs t b p.dst check.1 inv.frame (hp.trans inv.ptr)
  refine ⟨u, c, h.append hw, sz, h0.trans (hz.trans inv.verdict), h6.trans (hb.trans inv.input),
    h10.trans (hp.trans inv.ptr), ?_⟩
  intro i s mem
  have eqn := check.2 (i,s) mem
  dsimp only at eqn
  split at eqn
  · rename_i he
    subst i
    have e : s = p.dst := of_decide_eq_true eqn
    subst s
    refine ⟨check.1, ?_⟩
    rw [values _ check.1, ite_eq_left rfl, hv]
    simp [vTapeGet]
  · rename_i he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at eqn
    obtain ⟨hs, val⟩ := inv.live i s eqn.2
    refine ⟨hs, ?_⟩
    rw [values _ hs, ite_eq_right eqn.1, cell_frame same, val, vTapeGet_append_single]
    rw [beq_eq_false_iff_ne.mpr he]
    rfl

private theorem placement_sound {p : Placement} {after : LiveMap} {tape xs : List UInt64}
    {ok : Bool} {r : Regs} {b : ByteArray} (inv : LiveInv p.before tape ok r b)
    (op : VOp UInt64)
    (hScope : vopReadsInScope xs.length tape.length op = true)
    (check : checkPlacement tape.length op p after = true) :
    BlockResult xs ((emitPlacement p op).map promoteSlot) r b after (evalVOp u64RingModel xs (tape, ok) op) := by
  have hd := Bool.and_eq_true_iff.mp check
  have read (src : Regs) (hp : src 10 = r 10)
      (same : src 3 = r 3 ∧ src 4 = r 4 ∧ src 5 = r 5) (dst : SbpfReg) (i : Nat)
      (hi : i ∈ liveReads op) :=
    loadLive inv xs src (hp.trans inv.ptr) same dst i (of_decide_eq_true
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hd.1 i hi)).2)
  have write := hd.2
  cases op with
  | loadConst c =>
    obtain ⟨t, hc, hz, hv, hb, hp, same⟩ := runsImm xs r b c
    exact storeLive inv write hc hz hb hp same hv
  | loadInput i =>
    obtain ⟨hi, hStore⟩ := Bool.and_eq_true_iff.mp write
    have load := runsInput xs r b i (of_decide_eq_true hi) (of_decide_eq_true hScope) inv.input
    exact storeLive inv hStore load rfl rfl rfl ⟨rfl,rfl,rfl⟩ rfl
  | addWires i j =>
    have first := read r rfl ⟨rfl,rfl,rfl⟩ .r1 i (.head _)
    have both := first.append (read (setRegFn r 1 (vTapeGet u64RingModel tape i)) rfl ⟨rfl,rfl,rfl⟩ .r2 j (.tail _ (.head _)))
    exact storeLive inv write (both.append (runsAdd _ _ _)) rfl rfl rfl ⟨rfl,rfl,rfl⟩ rfl
  | subWires i j =>
    have first := read r rfl ⟨rfl,rfl,rfl⟩ .r1 i (.head _)
    have both := first.append (read (setRegFn r 1 (vTapeGet u64RingModel tape i)) rfl ⟨rfl,rfl,rfl⟩ .r2 j (.tail _ (.head _)))
    exact storeLive inv write (both.append (runsSub _ _ _)) rfl rfl rfl ⟨rfl,rfl,rfl⟩ (UInt64.sub_eq_add_neg _ _)
  | mulWires i j =>
    have first := read r rfl ⟨rfl,rfl,rfl⟩ .r1 i (.head _)
    have both := first.append (read (setRegFn r 1 (vTapeGet u64RingModel tape i)) rfl ⟨rfl,rfl,rfl⟩ .r2 j (.tail _ (.head _)))
    exact storeLive inv write (both.append (runsMul _ _ _)) rfl rfl rfl ⟨rfl,rfl,rfl⟩ rfl
  | negWire i =>
    have both := (runsZero xs r b).append (read (setRegFn r 1 0) rfl ⟨rfl,rfl,rfl⟩ .r2 i (.head _))
    exact storeLive inv write (both.append (runsSub _ _ _)) rfl rfl rfl ⟨rfl,rfl,rfl⟩
      ((UInt64.sub_eq_add_neg 0 _).trans (UInt64.zero_add _))
  | scaleWire k i =>
    obtain ⟨t, hc, hz, hv, hb, hp, same⟩ := runsImm xs r b k
    have both := hc.append (read t hp same .r2 i (.head _))
    exact storeLive inv write (both.append (runsMul _ _ _)) hz hb hp same
      (congrArg (· * vTapeGet u64RingModel tape i) hv)
  | assertZero i =>
    have first := read r rfl ⟨rfl,rfl,rfl⟩ .r1 i (.head _)
    obtain ⟨t, h, hz, hb, hp, same⟩ := runsAssert xs
      (setRegFn r 1 (vTapeGet u64RingModel tape i)) b
    refine ⟨t, b, first.append h, inv.frame, ?_, hb.trans inv.input, hp.trans inv.ptr, ?_⟩
    · change t 0 = if ok && decide (vTapeGet u64RingModel tape i = 0) then 1 else 0
      change t 0 = (if vTapeGet u64RingModel tape i = 0 then r 0 else 0) at hz
      rw [hz, inv.verdict]
      split <;> simp_all only [decide_true, decide_false, Bool.and_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
    · intro j s hj
      rw [cell_frame (r := r) (t := t) ⟨same.1, same.2.1, same.2.2⟩]
      exact inv.live j s ((List.isSuffixOf_iff_suffix.mp write).subset hj)

private theorem plan_sound (xs : List UInt64) (ops : List (VOp UInt64))
    (tape : List UInt64) (ok : Bool) (r : Regs) (b : ByteArray)
    (hScope : checkVProgWellScopedFrom xs.length tape.length ops = true)
    (check : (allocateSlots tape.length ops).checked = true)
    (inv : LiveInv (allocateSlots tape.length ops).before tape ok r b) :
    BlockResult xs ((allocateSlots tape.length ops).body.map promoteSlot) r b []
      (ops.foldl (evalVOp u64RingModel xs) (tape, ok)) := by
  induction ops generalizing tape ok r b with
  | nil => exact ⟨r,b,runsNil xs r b,inv⟩
  | cons op ops ih =>
    rw [allocateSlots_cons] at check inv ⊢
    let tail := allocateSlots (nextVDef tape.length op) ops
    let p := proposeSlots tape.length op tail.before
    have scope := Bool.and_eq_true_iff.mp hScope
    have pass : checkPlacement tape.length op p tail.before = true ∧ tail.checked = true :=
      Bool.and_eq_true_iff.mp check
    obtain ⟨s,c,first,next⟩ := placement_sound (p := p) (after := tail.before)
      (xs := xs) inv op scope.1 pass.1
    let st := evalVOp u64RingModel xs (tape, ok) op
    have len : st.1.length = nextVDef tape.length op := by
      cases op <;> simp [st, evalVOp, nextVDef]
    obtain ⟨t,d,rest,final⟩ := ih st.1 st.2 s c (by rw [len]; exact scope.2)
      (by rw [len]; exact pass.2) (by rw [len]; exact next)
    rw [len] at rest
    rw [placeBefore, List.map_append]
    exact ⟨t,d,first.append rest,final⟩

/-- The entire accepted image executes on the mounted VM. This includes signed
frame offsets, region translation, byte stores, source loads, both outcomes of
each assert, and the metered EXIT. Malformed source, unrepresentable offsets and
oversized images yield no compiled code. -/
theorem compileVProgLiveSlots_sound (inputs : List UInt64) (ops : List (VOp UInt64))
    (code : List SbpfInsn)
    (hc : compileVProgLiveSlots inputs.length ops = some code) :
    runMountedSbpf (code.map encodeInsnWord) inputs =
      some (if (evalVProg u64RingModel inputs ops).2 then 1 else 0) := by
  obtain ⟨scope,check,empty,_,_,limit,eqn⟩ := compileVProgLiveSlots_checked hc
  have inv : LiveInv (allocateSlots 0 ops).before [] true (initRegs inputs.length) (zeroBytes stackFrameSize) := by
    rw [empty]
    exact liveInv_initial _
  obtain ⟨r,b,h,post⟩ := plan_sound inputs ops [] true _ _ scope check inv
  have arity := compileVProgLiveSlots_arity hc
  subst code
  exact (runsFinish h (by rw [List.length_map]; exact limit) arity).trans (congrArg some post.verdict)

/-- Both truncation and trailing words reject before any input or spill load,
even if the algebraic body would read no inputs. -/
theorem compileVProgLiveSlots_rejects_wrong_arity {n : Nat}
    {ops : List (VOp UInt64)} {code : List SbpfInsn}
    (hc : compileVProgLiveSlots n ops = some code)
    (xs : List UInt64) (wrong : xs.length ≠ n) :
    runMountedSbpf (code.map encodeInsnWord) xs = some 0 := by
  have arity := compileVProgLiveSlots_arity hc
  rw [(compileVProgLiveSlots_checked hc).2.2.2.2.2.2]
  exact runsWrongArity xs n _ arity wrong

/-- The complete raw ABI, including malformed lengths. -/
theorem compileVProgLiveSlots_exact {n : Nat}
    {ops : List (VOp UInt64)} {code : List SbpfInsn}
    (hc : compileVProgLiveSlots n ops = some code) (xs : List UInt64) :
    runMountedSbpf (code.map encodeInsnWord) xs =
      some (if xs.length = n ∧ (evalVProg u64RingModel xs ops).2 = true then 1 else 0) := by
  by_cases he : xs.length = n
  · subst n
    simp only [compileVProgLiveSlots_sound _ _ _ hc, true_and]
  · rw [compileVProgLiveSlots_rejects_wrong_arity hc xs he,
      ite_eq_right (fun h => he h.1)]

/-- An empty kernel with declared arity four catches attempts to infer the ABI
from used parameters. Both wrong lengths take a real EXIT with status zero. -/
theorem arity_guard_regressions :
    let run := fun xs => (compileVProgLiveSlots 4 []).bind fun code =>
      runMountedSbpf (code.map encodeInsnWord) xs
    run [0] = some 0 ∧ run [7,11,77,76,0xdeadbeef] = some 0 ∧
      run [7,11,77,76] = some 1 ∧ (compileVProgLiveSlots 4097 []).isNone = true := by
  decide +kernel

/-- The little-endian byte serialization used by the CLI preserves that result. -/
theorem compileVProgLiveSlots_bytes_sound (inputs : List UInt64) (ops : List (VOp UInt64))
    (code : List SbpfInsn) (hc : compileVProgLiveSlots inputs.length ops = some code) :
    let raw := ByteArray.mk (encodeProg code).toArray
    let image := (List.range (raw.size / 8)).map (fun i => loadLE64 raw (8*i) 8)
    runMountedSbpf image inputs = some (if (evalVProg u64RingModel inputs ops).2 then 1 else 0) := by
  rw [encodeProg_eq_words]
  dsimp only
  rw [reload_sbpf_words]
  exact compileVProgLiveSlots_sound inputs ops code hc


end Aurora.Target.SbpfV3
end
