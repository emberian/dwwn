module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.SbpfShell
public import Aurora.Target.LiveSlotAddress

/-! The bound verifier rejects malformed public/proof partitions before
touching either vector. These rules quantify over the trailing instructions
and run the same metered instruction fetch as the emitted artifact. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage

open Aurora.Prelude Aurora.Mounts.SvmMount Aurora.Target.SbpfV3 SbpfShell

namespace SbpfShell


private def guardState (image : StrictSbpfImage) (b : ByteArray) (pc cu : Nat)
    (r : SvmReg → UInt64) : SvmV3State := {
  prog := { text := image.words.toArray, entryPc := image.entryPc }
  regs := r, pc := UInt64.ofNat pc, frames := [], cu
  mem := { SvmMemory.empty with
    rodata := image.rodataBytes
    stack := zeroBytes stackFrameSize
    inputs := #[{vaddrOffset := 0, data := b, addressSpaceReserved := b.size, writable := false}] } }

private def atCode (img : StrictSbpfImage) (pc : Nat) (block : List SbpfInsn) : Prop :=
  ∀ j i, block[j]? = some i → img.words[pc+j]? = some (encodeInsnWord i)

private def Refuses (b : ByteArray) (r : SvmReg → UInt64) (block : List SbpfInsn) : Prop :=
  ∀ img pc cu, pc + block.length ≤ 2^64 → block.length ≤ cu → atCode img pc block →
    runSvmToExit cu (guardState img b pc cu r) = some 1

variable {r r' : SvmReg → UInt64} {b : ByteArray} {i : SbpfInsn} {rest : List SbpfInsn}
  {img : StrictSbpfImage} {pc cu : Nat}

private theorem nextCode (h : atCode img pc (i :: rest)) : atCode img (pc+1) rest := by
  intro j x e
  rw [Nat.add_assoc, Nat.add_comm 1]
  exact h (j+1) _ e

private theorem fetch (h : atCode img pc (i :: rest)) (hp : pc < 2^64) :
    svmV3Machine.step (guardState img b pc cu r) =
      svmV3RefExec (guardState img b pc cu r) (VaultPredicate.decoded i) := by
  apply VaultPredicate.step_encoded _ _ rfl
  change img.words.toArray[(UInt64.ofNat pc).toNat]? = _
  rw [List.getElem?_toArray, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hp]
  exact h 0 i rfl

private theorem step
    (s : ∀ (img : StrictSbpfImage) (pc cu : Nat),
      svmV3RefExec (guardState img b pc (cu+1) r) (VaultPredicate.decoded i) =
        .next (guardState img b (pc+1) cu r'))
    (k : Refuses b r' rest) : Refuses b r (i :: rest) := by
  intro img pc cu hp hc h
  simp only [List.length_cons] at hp hc
  cases cu with
  | zero => omega
  | succ cu =>
    rw [runSvmToExit_succ, fetch h (by omega), s]
    exact k img (pc+1) cu (by omega) (by omega) (nextCode h)

private theorem move (d s : SbpfReg)
    (k : Refuses b (setRegFn r d.mounted (r s.mounted)) rest) :
    Refuses b r (.mov64Reg d s :: rest) := by
  refine step ?_ k
  intro img pc cu
  rw [guardState, guardState, UInt64.ofNat_add]
  rfl

private theorem add (d : SbpfReg) (v : UInt32)
    (k : Refuses b (setRegFn r d.mounted (r d.mounted + sx32 v)) rest) :
    Refuses b r (.add64Imm d v :: rest) := by
  refine step ?_ k
  intro img pc cu
  rw [guardState, guardState, UInt64.ofNat_add]
  rfl

private theorem load (src : SbpfReg) (n : Nat)
    (hr : r src.mounted = inputRegionStart + sx16 (slotOff n)) (hs : n < 4096)
    (hb : 8*n+8 ≤ b.size)
    (k : Refuses b (setRegFn r 1 (loadLE64 b (8*n) 8)) rest) :
    Refuses b r (.ldxdw .r1 src 0 :: rest) := by
  refine step ?_ k
  intro img pc cu
  let st := guardState img b pc (cu+1) r
  have ht : st.mem.translate st.prog.memCfg (r src.mounted + sx16 0) 8 false =
      some ⟨.input 0,8*n⟩ := by
    rw [hr, show sx16 0 = 0 by rfl, UInt64.add_zero]
    exact translateInputSlot st.mem b n hs hb rfl
  change svmV3RefExec st (.load .q 1 src.mounted 0) = _
  unfold st at *
  simp only [guardState] at ht
  simp only [guardState, svmV3RefExec, Nat.succ_sub_one, Nat.succ_le_succ_iff, Nat.zero_le,
    decide_true, ↓reduceIte, SvmMemSz.bytes, ht, UInt64.ofNat_add]
  rfl

private theorem rejects : Refuses b r (reject ++ rest) := by
  refine step (r' := setRegFn r 0 1) ?_ ?_
  · intro img pc cu
    rw [guardState, guardState, UInt64.ofNat_add]
    rfl
  intro img pc cu hp hc h
  change atCode _ _ (.exit :: rest) at h
  have hlo : pc < 2^64 := by
    change pc + (rest.length + 1) ≤ _ at hp
    omega
  cases cu with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hc)
  | succ cu =>
    rw [runSvmToExit_succ, fetch h hlo, VaultPredicate.decoded, svmV3_exit_depth0_returns_r0 (guardState img b pc (cu+1) (setRegFn r 0 1)) rfl (Nat.succ_pos cu)]
    rfl

private theorem passes (v : UInt32) (h : r 1 = sx32 v) (k : Refuses b r rest) :
    Refuses b r (requireEq .r1 v ++ rest) := by
  intro img pc cu hp hc he
  change atCode _ _ (.jeqImm .r1 v 2 :: .mov32Imm .r0 1 :: .exit :: rest) at he
  change pc + (rest.length+3) ≤ _ at hp
  change rest.length+3 ≤ cu at hc
  cases cu with
  | zero => omega
  | succ cu =>
    have branch : svmV3RefExec (guardState img b pc (cu+1) r) (.jmp .w64 .eq 1 (.imm v) 2) =
        .next (guardState img b (pc+3) cu r) := by
      have jump : UInt64.ofNat (svmJumpTarget (UInt64.ofNat pc).toNat 2) =
          UInt64.ofNat (pc+3) := by
        rw [svmJumpTarget, UInt64.ofNat_toNat, UInt64.ofNat_toNat,
          show sx16 2 = 2 by rfl, UInt64.add_assoc, UInt64.ofNat_add]
        rfl
      have eq : svmCondEval .w64 .eq (r 1) (sx32 v) = true := by rw [h]; exact beq_self_eq_true _
      simp only [guardState, svmV3RefExec, Nat.succ_sub_one, Nat.succ_le_succ_iff, Nat.zero_le,
        decide_true, ↓reduceIte, SvmOperand.evalSx, eq, jump]
    rw [runSvmToExit_succ, fetch he (by omega), VaultPredicate.decoded]
    rw [show SbpfReg.r1.mounted = 1 by rfl, branch]
    exact k img (pc+3) cu (by omega) (by omega) (nextCode (nextCode (nextCode he)))

private theorem fails (v : UInt32) (h : r 1 ≠ sx32 v) :
    Refuses b r (requireEq .r1 v ++ rest) := by
  refine step ?_ (rejects (r:=r) (rest:=rest))
  intro img pc cu
  change svmV3RefExec _ (.jmp .w64 .eq 1 (.imm v) 2) = _
  have neq : svmCondEval .w64 .eq (r 1) (sx32 v) = false := by
    change (r 1 == sx32 v) = false
    exact beq_eq_false_iff_ne.mpr h
  simp only [guardState, svmV3RefExec, Nat.succ_sub_one, Nat.succ_le_succ_iff,
    Nat.zero_le, decide_true, ↓reduceIte, SvmOperand.evalSx, neq, Bool.false_eq_true, UInt64.ofNat_add]
  rfl

private def startRegs : SvmReg → UInt64 := fun r => match r.val with
  | 1 => inputRegionStart
  | 10 => stackRegionStart + UInt64.ofNat stackFrameSize
  | _ => 0

private theorem zero_count (packet : List UInt64) :
    loadLE64 (sbpfInstruction packet) 0 8 = 0 :=
  read_word_bytes (0 :: UInt64.ofNat (8*packet.length) :: (packet ++ [11,12,13,14])) 0 (by simp)

private theorem split_count (pub proof : List UInt64) :
    loadLE64 (sbpfInstruction (encodeBoundSbpf pub proof)) 16 8 = UInt64.ofNat pub.length :=
  read_word_bytes (0 :: UInt64.ofNat (8*(encodeBoundSbpf pub proof).length) ::
    (encodeBoundSbpf pub proof ++ [11,12,13,14])) 2 (by simp [encodeBoundSbpf])

private theorem exact_size (n : Nat) (h : n < 2^31) :
    (sx32 (UInt32.ofNat n)).toNat = n := by
  have lo : (UInt32.ofNat n).toNat = n := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have msb : (UInt32.ofNat n).toBitVec.msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, UInt32.toNat_toBitVec, lo]; omega
  change ((UInt32.ofNat n).toBitVec.signExtend 64).toNat = _
  rw [BitVec.toNat_signExtend, msb, BitVec.toNat_setWidth_of_le (by decide)]
  exact lo

private def header (n m : Nat) := entry ++ (lengthGuard (2+n+m) ++ checkCounts n m)

private theorem reject_header (n m : Nat) (pub proof : List UInt64)
    (fits : 2 + n + m < 2^28)
    (actual : 2 + pub.length + proof.length < 2^28)
    (bad : pub.length ≠ n ∨ proof.length ≠ m) :
    Refuses (sbpfInstruction (encodeBoundSbpf pub proof)) startRegs (header n m) := by
  let packet := encodeBoundSbpf pub proof
  let input := sbpfInstruction packet
  have size : input.size = 48 + 8 * packet.length := (sbpfInstruction_length _).1
  change Refuses input _ _
  apply move .r7 .r1
  refine load .r7 0 rfl (by decide) (by omega) ?_
  apply passes 0
  · exact zero_count packet
  apply add .r7 8
  refine load .r7 1 rfl (by decide) (by omega) ?_
  have count : packet.length = 2 + pub.length + proof.length := encodeBoundSbpf_length _ _
  have length := (sbpfInstruction_length packet).2
  by_cases eq : packet.length = 2+n+m
  · apply passes
    · change loadLE64 input 8 8 = sx32 (UInt32.ofNat (8*(2+n+m)))
      rw [show loadLE64 input 8 8 = _ from length, eq]
      apply UInt64.toNat_inj.mp
      rw [exact_size _ (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    apply move .r1 .r7
    apply add .r1 8
    refine load .r1 2 rfl (by decide) (by omega) ?_
    apply fails
    change loadLE64 input 16 8 ≠ sx32 (UInt32.ofNat n)
    rw [show loadLE64 input 16 8 = _ from split_count pub proof, Ne, ← UInt64.toNat_inj,
      exact_size _ (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  · apply fails
    change loadLE64 input 8 8 ≠ sx32 (UInt32.ofNat (8*(2+n+m)))
    rw [show loadLE64 input 8 8 = _ from length, Ne, ← UInt64.toNat_inj,
      exact_size _ (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega

private theorem has_header (p : BoundTwoStratumProg UInt64) (profile : Profile)
    (code : List SbpfInsn) (h : compileTwoStratumToSbpf p profile = some code) :
    2 + p.pubWords + p.proofWords < 2^28 ∧
      ∃ rest, code = header p.pubWords p.proofWords ++ rest := by
  obtain ⟨_, _, body, hbody, eq, _⟩ := compileTwoStratumToSbpf_checked _ _ _ h
  simp only [compileAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hbody
  obtain ⟨_, hguard, _, _, _, _, _, _, _, _, heq⟩ := hbody
  cases heq
  simp [guard] at hguard
  constructor
  · omega
  · rw [eq, header]
    simp only [List.append_assoc]
    exact ⟨_,rfl⟩


/-- Positions and runtime event values have the same order. Each selected
position points to the full 32-byte digest, not a truncated scalar. -/
private def Locations (atWords : List UInt64) (indices : Array Nat) (values : Array Hash256) : Prop :=
  indices.size = values.size ∧ ∀ i : Nat, indices[i]?.bind (digestAt atWords) = values[i]?

private theorem digest_mono (xs ys : List UInt64) (j : Nat) (v : Hash256)
    (d : digestAt xs j = some v) : digestAt (xs ++ ys) j = some v := by
  have le : j ≤ xs.length := by
    apply Classical.byContradiction
    intro h
    rw [digestAt, List.drop_eq_nil_of_le (by omega)] at d
    contradiction
  rw [digestAt, List.drop_append_of_le_length le]
  rw [digestAt] at d
  generalize xs.drop j = zs at *
  match zs with
  | a :: b :: c :: d' :: rest => exact d
  | [] | [_] | [_,_] | [_,_,_] => contradiction

private theorem extend {xs : List UInt64} {indices : Array Nat} {values : Array Hash256}
    (h : Locations xs indices values) (ys : List UInt64) :
    Locations (xs ++ ys) indices values := by
  refine ⟨h.1, fun i => ?_⟩
  have e := h.2 i
  cases hi : indices[i]? with
  | none => rw [hi] at e; exact e
  | some j =>
    rw [hi, Option.bind_some] at e
    have iv : i < values.size := by
      rw [← h.1]
      exact (Array.getElem?_eq_some_iff.mp hi).choose
    rw [Array.getElem?_eq_getElem iv] at e ⊢
    exact digest_mono xs ys j _ e

private theorem locate {xs : List UInt64} {indices : Array Nat} {values : Array Hash256}
    (h : Locations xs indices values) (j : Nat) (v : Hash256)
    (d : digestAt xs j = some v) :
    Locations xs (indices.push j) (values.push v) := by
  refine ⟨by rw [Array.size_push, Array.size_push, h.1], ?_⟩
  intro i
  rw [Array.getElem?_push, Array.getElem?_push, h.1]
  split
  · exact d
  · exact h.2 i

private def Tracks (packet : List UInt64) (s : Layout) (t : ShellEvents) : Prop :=
  s.words = t.transcript.length ∧ Locations t.transcript s.challenges t.challenges ∧
    Locations packet s.leaves t.leaves

private theorem block_fields {s u : Layout} {code : List SbpfInsn}
    (h : appendBlock s code = some u) :
    u.words = s.words ∧ u.challenges = s.challenges ∧ u.leaves = s.leaves := by
  simp only [appendBlock, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, eq⟩ := h
  cases eq
  exact ⟨rfl,rfl,rfl⟩

private theorem packet_leaf (pub proof : List UInt64) (i : Nat) (x : Hash256)
    (h : digestAt proof i = some x) :
    digestAt (encodeBoundSbpf pub proof) (2+pub.length+i) = some x := by
  have e : 2+pub.length+i = (pub.length+i)+1+1 := by omega
  rw [digestAt, e, encodeBoundSbpf, List.drop_succ_cons, List.drop_succ_cons,
    ← List.drop_drop, List.drop_append_length]
  exact h

private theorem tracks_step (pub proof : List UInt64) (depth : Nat) (op : DynShellOp)
    (s u : Layout) (t v : ShellEvents)
    (c : compileOp .keccak256 depth pub.length s op = some u)
    (e : stepShell pub proof t op = some v)
    (tr : Tracks (encodeBoundSbpf pub proof) s t) :
    Tracks (encodeBoundSbpf pub proof) u v := by
  obtain ⟨w, ch, lv⟩ := tr
  cases op <;>
    simp only [compileOp, stepShell, Option.bind_eq_bind, Option.bind_eq_some_iff] at c e
  case absorbPublicSlice a n =>
    obtain ⟨_, ok, eq⟩ := e
    cases eq
    have fits : a+n ≤ pub.length := by simpa [guard,DynShellOp.inRange] using ok
    obtain ⟨hw, hc, hl⟩ := block_fields c
    simp only [Tracks, hw, hc, hl, List.length_append, List.length_take, List.length_drop,
      Nat.min_eq_left (by omega : n ≤ pub.length-a), w]
    exact ⟨trivial, extend ch _, lv⟩
  case absorbProofSlice a n =>
    obtain ⟨_, ok, eq⟩ := e
    cases eq
    have fits : a+n ≤ proof.length := by simpa [guard,DynShellOp.inRange] using ok
    obtain ⟨hw, hc, hl⟩ := block_fields c
    simp only [Tracks, hw, hc, hl, List.length_append, List.length_take, List.length_drop,
      Nat.min_eq_left (by omega : n ≤ proof.length-a), w]
    exact ⟨trivial, extend ch _, lv⟩
  case squeezeChallenge256 tag =>
    obtain ⟨_, _, eq⟩ := e
    cases eq
    obtain ⟨_, _, block⟩ := c
    obtain ⟨hw, hc, hl⟩ := block_fields block
    let pre := t.transcript ++ [tag]
    let d := challengeDigest pre t.challenges.size
    simp only [Tracks, hw, hc, hl, w]
    refine ⟨?_, ?_, lv⟩
    · simp only [List.length_append, digestLanes, List.length_cons, List.length_nil]
    · have before : Locations pre s.challenges t.challenges := extend ch _
      refine locate (extend before (digestLanes d)) _ d ?_
      rw [show t.transcript.length + 1 = pre.length by simp [pre]]
      rw [digestAt, List.drop_append_length]
      rfl
  case verifyMerkle256Dyn l r a dirs =>
    obtain ⟨_, _, leaf, hl, _, _, _, _, _, _, eq⟩ := e
    cases eq
    obtain ⟨_, _, block⟩ := c
    obtain ⟨hw, hc, hl'⟩ := block_fields block
    simp only [Tracks, hw, hc, hl']
    exact ⟨w, ch, locate lv _ _ (packet_leaf _ _ _ _ hl)⟩

private theorem tracks_steps (pub proof : List UInt64) (depth : Nat) (ops : List DynShellOp)
    (s u : Layout) (t v : ShellEvents)
    (c : ops.foldlM (compileOp .keccak256 depth pub.length) s = some u)
    (e : ops.foldlM (stepShell pub proof) t = some v)
    (tr : Tracks (encodeBoundSbpf pub proof) s t) :
    Tracks (encodeBoundSbpf pub proof) u v := by
  induction ops generalizing s t with
  | nil => cases c; cases e; exact tr
  | cons op ops ih =>
    rw [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at c e
    obtain ⟨s', cs, c'⟩ := c
    obtain ⟨t', et, e'⟩ := e
    exact ih _ _ c' e' (tracks_step _ _ _ _ _ _ _ _ cs et tr)

/-- For every compiled program and successful source interpretation, the
physical offsets assigned to all verified leaves and challenges recover the
source digest at every index. The shell that produced those assignments
immediately precedes the live-slot arithmetic and its input copies in the
actual executable. This relates locations, not the cost of execution. -/
theorem source_locations (pub proof : List UInt64) (p : BoundTwoStratumProg UInt64)
    (code : List SbpfInsn) (t : ShellEvents) (ws : List UInt64)
    (built : compileTwoStratumToSbpf p = some code)
    (sourceOK : resolveBoundInputs id (fun _ => none) pub proof p = some (t,ws)) :
    let cap := transcriptWords p.dynShell
    let keep := 36 + cap + p.sources.length
    let depth := 240 + 8*cap
    ∃ (s : Layout) (inputs arithmetic : List SbpfInsn),
      packSources s depth (8*keep) p.sources = some inputs ∧
      compileVaultLiveBody .r8 keep p.sources.length p.prog.vops = some arithmetic ∧
      code = entry ++ lengthGuard (2+p.pubWords+p.proofWords) ++ checkCounts p.pubWords p.proofWords ++
        s.code.toList ++ inputs ++ SbpfHash.stackPtr .r8 (8*keep) ++ arithmetic ++ finish ∧
      s.words = t.transcript.length ∧
      s.challenges.size = t.challenges.size ∧ s.leaves.size = t.leaves.size ∧
      (∀ i : Nat, s.challenges[i]?.bind (digestAt t.transcript) = t.challenges[i]?) ∧
      (∀ i : Nat, s.leaves[i]?.bind (digestAt (encodeBoundSbpf pub proof)) = t.leaves[i]?) := by
  intro cap keep depth
  obtain ⟨_, _, body, cb, eqn, _⟩ := compileTwoStratumToSbpf_checked _ _ _ built
  simp only [compileAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at cb
  obtain ⟨_, _, l, hl, inputs, hi, k, hk, _, _, he⟩ := cb
  cases he
  simp only [resolveBoundInputs, Option.bind_eq_bind, Option.bind_eq_some_iff] at sourceOK
  obtain ⟨_, guardOK, st, stepOK, _, _, eq⟩ := sourceOK
  cases eq
  have length : pub.length = p.pubWords := by
    simp [guard] at guardOK
    exact guardOK.2.1
  rw [← length] at hl
  have init : Tracks (encodeBoundSbpf pub proof) {} {} :=
    ⟨rfl, ⟨rfl, fun _ => rfl⟩, ⟨rfl, fun _ => rfl⟩⟩
  obtain ⟨hw, ⟨hc, ec⟩, ⟨hm, em⟩⟩ := tracks_steps _ _ _ _ _ _ _ _ hl stepOK init
  refine ⟨l, inputs, k, hi, hk, ?_, hw, hc, hm, ec, em⟩
  rw [eqn]
  simp only [List.append_assoc]
  rfl

private theorem digest_word {xs : List UInt64} {j : Nat} {d : Hash256} {k : Fin 4} {w : UInt64}
    (hd : digestAt xs j = some d) (hv : (digestLanes d)[k.val]? = some w) :
    xs[j + k.val]? = some w := by
  rw [← List.getElem?_drop]
  unfold digestAt at hd
  split at hd
  · rename_i heq
    rw [heq]
    cases hd
    match k with
    | 0 | 1 | 2 | 3 => exact hv
  · contradiction

/-- Every selector in a compiled program emits a load from the actual
packet or transcript position that holds the corresponding source value.
A public read skips both count words. Leaf limbs address the original
packet, while challenge limbs address the transcript in the frame. -/
theorem compile_sources_linked (p : BoundTwoStratumProg UInt64) (code : List SbpfInsn)
    (pub proof : List UInt64) (t : ShellEvents) (ws : List UInt64)
    (hc : compileTwoStratumToSbpf p = some code)
    (ht : resolveBoundInputs id (fun _ => none) pub proof p = some (t, ws)) :
    let depth := 240 + 8*transcriptWords p.dynShell
    let vec := 8*(36 + transcriptWords p.dynShell + p.sources.length)
    ∃ (l : Layout) (inputs kernel : List SbpfInsn),
      code = entry ++ lengthGuard (2 + p.pubWords + p.proofWords) ++
        checkCounts p.pubWords p.proofWords ++ l.code.toList ++ inputs ++ kernel ∧
      packSources l depth vec p.sources = some inputs ∧
      (∃ arithmetic, compileVaultLiveBody .r8 (36 + transcriptWords p.dynShell + p.sources.length)
        p.sources.length p.prog.vops = some arithmetic ∧
        kernel = SbpfHash.stackPtr .r8 vec ++ arithmetic ++ finish) ∧
      ∀ src w, resolveSource id (fun _ => none) pub t src = some w →
        (∃ i, source l depth src = some (loadPayload .r1 i) ∧
          (encodeBoundSbpf pub proof)[i]? = some w) ∨
        (∃ i, source l depth src =
          some [.ldxdw .r1 .r10 (SbpfHash.frame (depth - 8*i))] ∧ t.transcript[i]? = some w) := by
  intro depth vec
  obtain ⟨l, inputs, k, hi, allocated, seq, _, _, _, ch, lv⟩ := source_locations pub proof p code t ws hc ht
  refine ⟨l, inputs, SbpfHash.stackPtr .r8 vec ++ k ++ finish, ?_, hi, ⟨k,allocated,rfl⟩, ?_⟩
  · rw [seq]
    simp only [List.append_assoc]
    rfl
  intro src w hw
  cases src with
  | authenticatedCalldata i =>
    simp only [resolveSource, Option.map_id_fun, id_eq] at hw
    refine .inl ⟨2+i, rfl, ?_⟩
    rw [Nat.add_comm]
    change (pub ++ proof)[i]? = some w
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hw).choose, hw]
  | squeezedChallenge i => simp [resolveSource] at hw
  | verifiedMerkleLeaf i limb =>
    simp only [resolveSource, Option.bind_eq_bind, Option.bind_eq_some_iff] at hw
    obtain ⟨d, hi, v, hv, eqn⟩ := hw
    cases eqn
    obtain ⟨j, hj, hd⟩ := Option.bind_eq_some_iff.mp ((lv i).trans hi)
    refine .inl ⟨j+limb.val, ?_, digest_word hd hv⟩
    simp only [source, hj]; rfl
  | squeezedChallengeLimb i limb =>
    simp only [resolveSource, Option.bind_eq_bind, Option.bind_eq_some_iff] at hw
    obtain ⟨d, hi, v, hv, eqn⟩ := hw
    cases eqn
    obtain ⟨j, hj, hd⟩ := Option.bind_eq_some_iff.mp ((ch i).trans hi)
    refine .inr ⟨j+limb.val, ?_, digest_word hd hv⟩
    simp only [source, hj]; rfl

theorem compile_sources (p : BoundTwoStratumProg UInt64) (code : List SbpfInsn)
    (pub proof : List UInt64) (t : ShellEvents) (ws : List UInt64)
    (hc : compileTwoStratumToSbpf p = some code)
    (ht : resolveBoundInputs id (fun _ => none) pub proof p = some (t, ws)) :
    let depth := 240 + 8*transcriptWords p.dynShell
    let vec := 8*(36 + transcriptWords p.dynShell + p.sources.length)
    ∃ (l : Layout) (inputs kernel : List SbpfInsn),
      code = entry ++ lengthGuard (2 + p.pubWords + p.proofWords) ++
        checkCounts p.pubWords p.proofWords ++ l.code.toList ++ inputs ++ kernel ∧
      packSources l depth vec p.sources = some inputs ∧
      ∀ src w, resolveSource id (fun _ => none) pub t src = some w →
        (∃ i, source l depth src = some (loadPayload .r1 i) ∧
          (encodeBoundSbpf pub proof)[i]? = some w) ∨
        (∃ i, source l depth src =
          some [.ldxdw .r1 .r10 (SbpfHash.frame (depth - 8*i))] ∧ t.transcript[i]? = some w) := by
  intro depth vec
  obtain ⟨l, inputs, k, seq, packed, _, read⟩ := compile_sources_linked _ _ _ _ _ _ hc ht
  exact ⟨l,inputs,k,seq,packed,read⟩

private theorem empty_positions :
    Tracks [] {} {} ∧ Locations [] #[] #[] := by
  have empty : Locations [] #[] #[] := ⟨rfl, fun _ => rfl⟩
  exact ⟨⟨rfl, empty, empty⟩, empty⟩

end SbpfShell

/-- Uniform over compiled kernels, including all public and proof contents.
A total-length mismatch or a malformed split with the right total byte count
executes a normal nonzero return in the mounted VM. The bound merely keeps
the packet within the signed 32-bit address window of the emitter. -/
theorem runBoundSbpf_rejects_partition (p : BoundTwoStratumProg UInt64) (profile : Profile)
    (pub proof : List UInt64) (code : List SbpfInsn)
    (compiled : compileTwoStratumToSbpf p profile = some code)
    (fits : 2 + pub.length + proof.length < 2^28)
    (bad : pub.length ≠ p.pubWords ∨ proof.length ≠ p.proofWords) :
    runBoundSbpf pub proof p profile = some false := by
  have checked := (compileTwoStratumToSbpf_checked _ _ _ compiled).2.1
  obtain ⟨img, loaded, pc, words, _⟩ := checked_elf_reloads
    (registered := vaultSyscalls) (code := code) checked
  obtain ⟨bounds, tail, block⟩ := has_header _ _ _ compiled
  have fitsText : (header p.pubWords p.proofWords).length = 22 := rfl
  have encoded : atCode img 0 (header p.pubWords p.proofWords) := by
    intro j i h
    rw [words, block, Nat.zero_add, List.getElem?_map, List.getElem?_append_left
      (List.getElem?_eq_some_iff.mp h).choose, h]
    rfl
  have returned := reject_header p.pubWords p.proofWords pub proof bounds fits bad
    img 0 1400000 (by rw [fitsText]; decide) (by rw [fitsText]; decide) encoded
  rw [runBoundSbpf, compiled]
  change (runBoundSbpfElf (emitStrictSbpfV3Elf [] code)
    (sbpfInstruction (encodeBoundSbpf pub proof)) 1400000).map _ = _
  rw [runBoundSbpfElf, loaded]
  change (runSvmToExit _ (guardState img _ img.entryPc _ startRegs)).map _ = _
  rw [pc, returned]
  rfl

/-- Swapping an empty proof with a single public word preserves the total
length. The same executable returns Custom(1) instead of accepting the alias. -/
theorem partition_witness :
    let p : BoundTwoStratumProg UInt64 := {
      prog := ⟨[], [], [.loadInput 0, .assertZero 0]⟩
      sources := [.authenticatedCalldata 0]
      pubWords := 1
      dynShell := [.absorbPublicSlice 0 1] }
    runBoundSbpf [] [0] p = some false := by
  intro p
  have existsCode : (compileTwoStratumToSbpf p).isSome = true := by decide +kernel
  obtain ⟨code, he⟩ := Option.isSome_iff_exists.mp existsCode
  exact runBoundSbpf_rejects_partition p .keccak256 [] [0] code he (by decide) (.inl (by decide))

private theorem header_witness :
    let block := header 1 0
    let img : StrictSbpfImage := ⟨.empty, sbpfPacketBytes (block.map encodeInsnWord), 0⟩
    let b := sbpfInstruction (encodeBoundSbpf [] [0])
    Refuses b startRegs block ∧ atCode img 0 block ∧
    runSvmToExit 22 (guardState img b 0 22 startRegs) = some 1 := by
  intro block img b
  have r := reject_header 1 0 [] [0] (by decide) (by decide) (.inl (by decide))
  have h : atCode img 0 block := by
    have e : img.words = block.map encodeInsnWord := reload_sbpf_words _
    intro j i hj
    rw [e, Nat.zero_add, List.getElem?_map, hj, Option.map_some]
  exact ⟨r, h, r img 0 22 (by decide) (Nat.le_refl _) h⟩

end Aurora.Target.ChainPackage
end
