module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.SbpfShellProof
public import Aurora.Target.AgaveBlock
public import Aurora.Target.AgaveCursorMemory
public import Aurora.Target.AgaveLiveSound
public import Aurora.Target.AgaveCursorProof

/-! A payload VOp input is a mounted three-instruction read from the
serialized packet. A challenge VOp input reads a word of the retained
transcript. Both operations leave every other register and memory intact. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage

open Aurora.Core.Syntax Aurora.Mounts.SvmMount Aurora.Target.SbpfV3
namespace SbpfShell

private theorem add_offset (base i : Nat) (hi : 8+8*i < 2^31) :
    AgaveCursor.addr base + sx32 (UInt32.ofNat (8+8*i)) = AgaveCursor.addr (base+8+8*i) := by
  let n := 8+8*i
  have lt : n < 2^32 := Nat.lt_trans hi (by decide)
  have msb : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
    unfold n
    omega
  have cast : sx32 (UInt32.ofNat n) = UInt64.ofNat n := by
    apply UInt64.eq_of_toBitVec_eq
    change (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n
    rw [BitVec.signExtend_eq_setWidth_of_msb_false msb,
      BitVec.setWidth_ofNat_of_le_of_lt (by decide) lt]
  rw [cast, AgaveCursor.addr_add, Nat.add_assoc base]

/-- Arbitrary address of the IX length, including an address beyond
the signed 16-bit window. Only ADD64i carries the offset within the packet. -/
theorem loadPayload_exec (b s : ByteArray) (r : Regs) (base i : Nat)
    (hr : r 7 = AgaveCursor.addr base) (hi : 8+8*i < 2^31)
    (span : base+8+8*i < 2^32) (room : base+8+8*i+8 ≤ b.size) :
    Executes (loadPayload .r1 i) 3 3 b r s
      (setRegFn r 1 (loadLE64 b (base+8+8*i) 8)) s := by
  let u := setRegFn (setRegFn r 1 (r 7)) 1 (r 7 + sx32 (UInt32.ofNat (8+8*i)))
  have start : Executes [.mov64Reg .r1 .r7, .add64Imm .r1 (UInt32.ofNat (8+8*i))] 2 2 b r s u s :=
    (Executes.mov b s r .r1 .r7).append (Executes.addImm b s _ .r1 _)
  have access : (vaultMem b s).translate {} (u 1 + sx16 0) 8 false =
      some ⟨.input 0, base+8+8*i⟩ := by
    change (vaultMem b s).translate {} (r 7 + sx32 (UInt32.ofNat (8+8*i)) + 0) 8 false = _
    rw [UInt64.add_zero, hr, add_offset base i hi]
    exact AgaveCursor.translate _ _ _ _ span room
  have restore (v : UInt64) : setRegFn u 1 v = setRegFn r 1 v := by
    funext j
    by_cases h : j = 1 <;> simp [u, setRegFn, h]
  rw [← restore]
  exact start.append (Executes.load b s u .r1 .r1 0 _ access)

theorem load_packet_word (packet : List UInt64) (s : ByteArray) (r : Regs)
    (i : Nat) (w : UInt64) (hr : r 7 = AgaveCursor.addr 8)
    (size : packet.length < 2^28) (word : packet[i]? = some w) :
    Executes (loadPayload .r1 i) 3 3 (sbpfInstruction packet) r s (setRegFn r 1 w) s := by
  have lt := (List.getElem?_eq_some_iff.mp word).choose
  have read : loadLE64 (sbpfInstruction packet) (8+8+8*i) 8 = w := by
    let ws := 0 :: UInt64.ofNat (8 * packet.length) :: (packet ++ [11,12,13,14])
    have valid : i+2 < ws.length := by simp [ws]; omega
    have atI : ws[i+2]? = some w := by
      change (packet ++ [11,12,13,14])[i]? = _
      rw [List.getElem?_append_left lt, word]
    rw [show 8+8+8*i = 8*(i+2) by omega, sbpfInstruction, sbpfPacketBytes, read_word_bytes ws (i+2) valid]
    rw [List.getElem?_eq_getElem valid] at atI
    exact Option.some.inj atI
  rw [← read]
  exact loadPayload_exec _ _ _ 8 i hr (by omega) (by omega) (by
    rw [(sbpfInstruction_length _).1]
    omega)

private def added : DynShellOp → Nat
  | .absorbPublicSlice _ n | .absorbProofSlice _ n => n
  | .squeezeChallenge256 _ => 5
  | .verifyMerkle256Dyn .. => 0

private theorem step_length (pub proof : List UInt64) (op : DynShellOp) (x y : ShellEvents)
    (h : stepShell pub proof x op = some y) :
    y.transcript.length = x.transcript.length + added op := by
  cases op <;> simp only [stepShell, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  case absorbPublicSlice a n =>
    obtain ⟨_, ok, eq⟩ := h
    cases eq
    have fits : a+n ≤ pub.length := by simpa [guard,DynShellOp.inRange] using ok
    simp only [added, List.length_append, List.length_take, List.length_drop,
      Nat.min_eq_left (by omega : n ≤ pub.length-a)]
  case absorbProofSlice a n =>
    obtain ⟨_, ok, eq⟩ := h
    cases eq
    have fits : a+n ≤ proof.length := by simpa [guard,DynShellOp.inRange] using ok
    simp only [added, List.length_append, List.length_take, List.length_drop,
      Nat.min_eq_left (by omega : n ≤ proof.length-a)]
  case squeezeChallenge256 tag =>
    obtain ⟨_, _, eq⟩ := h
    cases eq
    simp only [added, List.length_append, digestLanes, List.length_cons, List.length_nil]
  case verifyMerkle256Dyn l r a dirs =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, eq⟩ := h
    cases eq
    rfl

private theorem length_fold (pub proof : List UInt64) (ops : List DynShellOp) (x y : ShellEvents)
    (h : ops.foldlM (stepShell pub proof) x = some y) :
    y.transcript.length = ops.foldl (fun n op => n + added op) x.transcript.length := by
  induction ops generalizing x with
  | nil => cases h; rfl
  | cons op ops ih =>
    rw [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, e, tail⟩ := h
    rw [ih u tail, step_length pub proof op x u e, List.foldl_cons]

theorem length_transcript (pub proof : List UInt64) (ops : List DynShellOp) (x : ShellEvents)
    (h : ops.foldlM (stepShell pub proof) {} = some x) :
    x.transcript.length = transcriptWords ops := by
  rw [length_fold _ _ _ _ _ h, transcriptWords]
  rfl

private theorem frameBounds (n : Nat) (lo : 8 ≤ n) (hi : n ≤ 4096) :
    61440 ≤ (SbpfHash.frame n).toNat ∧ (SbpfHash.frame n).toNat ≤ 65528 ∧
    (SbpfHash.frame n).toNat - 61440 = 4096 - n := by
  have exactOff : (SbpfHash.frame n).toNat = 65536-n := by
    rw [SbpfHash.frame, UInt16.toNat_sub, UInt16.toNat_ofNat']
    change (65536 - n % 65536 + 0) % 65536 = _
    rw [Nat.mod_eq_of_lt (by omega : n < 65536),
      Nat.mod_eq_of_lt (by omega : 65536 - n + 0 < 65536), Nat.add_zero]
  rw [exactOff]
  omega

/-- Reading any one of the explicitly selected challenge limbs uses
a negative displacement, even for the very last transcript word. -/
theorem frame_word_exec (b s : ByteArray) (r : Regs) (depth i : Nat) (w : UInt64)
    (hr : r 10 = stackRegionStart + 4096) (hs : s.size = 4096)
    (lo : 8*i + 8 ≤ depth) (hi : depth ≤ 4096)
    (stored : loadLE64 s (4096-depth+8*i) 8 = w) :
    Executes [.ldxdw .r1 .r10 (SbpfHash.frame (depth - 8*i))] 1 1 b r s (setRegFn r 1 w) s := by
  let off := SbpfHash.frame (depth - 8*i)
  obtain ⟨hl, hh, eq⟩ := frameBounds (depth - 8*i) (by omega) (by omega)
  have idx : off.toNat - 61440 = 4096-depth+8*i := by rw [eq]; omega
  have access : (vaultMem b s).translate {} (r 10 + sx16 off) 8 false =
      some ⟨.stack,4096-depth+8*i⟩ := by
    rw [hr, ← idx]
    exact vault_stack_translate b s off false hl hh (Nat.le_of_eq hs.symm)
  have ex := Executes.load b s r .r1 .r10 off ⟨.stack,4096-depth+8*i⟩ access
  rw [vault_stack_load, stored] at ex
  exact ex

/-- A source projection in the checked program executes on the actual
serialized input and the retained transcript. No assumption is needed on
the register being overwritten. The stack and input are preserved. -/
theorem compiled_reads_linked (p : BoundTwoStratumProg UInt64) (code : List SbpfInsn)
    (pub proof : List UInt64) (t : ShellEvents) (ws : List UInt64)
    (hc : compileTwoStratumToSbpf p = some code)
    (ht : resolveBoundInputs id (fun _ => none) pub proof p = some (t,ws)) :
    let depth := 240 + 8*transcriptWords p.dynShell
    let vec := 8*(36 + transcriptWords p.dynShell + p.sources.length)
    let packet := encodeBoundSbpf pub proof
    ∃ (l : Layout) (inputs kernel : List SbpfInsn),
      code = entry ++ lengthGuard (2+p.pubWords+p.proofWords) ++ checkCounts p.pubWords p.proofWords ++
        l.code.toList ++ inputs ++ kernel ∧
      packSources l depth vec p.sources = some inputs ∧
      (∃ arithmetic, compileVaultLiveBody .r8 (36 + transcriptWords p.dynShell + p.sources.length)
        p.sources.length p.prog.vops = some arithmetic ∧
        kernel = SbpfHash.stackPtr .r8 vec ++ arithmetic ++ finish) ∧
      ∀ src w, resolveSource id (fun _ => none) pub t src = some w →
        ∃ read, source l depth src = some read ∧ (read.length = 1 ∨ read.length = 3) ∧
        ∀ (s : ByteArray) (r : Regs), r 7 = AgaveCursor.addr 8 →
          r 10 = stackRegionStart + 4096 → s.size = 4096 →
          (∀ i : Nat, ∀ v, t.transcript[i]? = some v → loadLE64 s (4096-depth+8*i) 8 = v) →
          Executes read read.length read.length (sbpfInstruction packet) r s (setRegFn r 1 w) s := by
  intro depth vec packet
  obtain ⟨l, inputs, k, seq, packed, linked, origin⟩ := compile_sources_linked _ _ _ _ _ _ hc ht
  refine ⟨l, inputs, k, seq, packed, linked, ?_⟩
  obtain ⟨_, _, _, hbody, _⟩ := compileTwoStratumToSbpf_checked _ _ _ hc
  simp only [compileAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hbody
  obtain ⟨_, bounded, _⟩ := hbody
  simp [guard] at bounded
  simp only [resolveBoundInputs, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
  obtain ⟨_, valid, _, ht, _, _, eq⟩ := ht
  simp [guard] at valid
  cases eq
  have length := length_transcript _ _ _ _ ht
  intro src w hw
  rcases origin src w hw with ⟨i,read,h⟩ | ⟨i,read,h⟩
  · refine ⟨_, read, .inr rfl, ?_⟩
    intro s r hr _ _ _
    apply load_packet_word packet s r i w hr _ h
    rw [encodeBoundSbpf_length]
    omega
  · refine ⟨_, read, .inl rfl, ?_⟩
    intro s r _ hr hs frame
    have iok := (List.getElem?_eq_some_iff.mp h).choose
    exact frame_word_exec _ s r depth i w hr hs (by unfold depth; omega)
      (by unfold depth; omega) (frame i w h)

theorem compiled_reads (p : BoundTwoStratumProg UInt64) (code : List SbpfInsn)
    (pub proof : List UInt64) (t : ShellEvents) (ws : List UInt64)
    (hc : compileTwoStratumToSbpf p = some code)
    (ht : resolveBoundInputs id (fun _ => none) pub proof p = some (t,ws)) :
    let depth := 240 + 8*transcriptWords p.dynShell
    let vec := 8*(36 + transcriptWords p.dynShell + p.sources.length)
    let packet := encodeBoundSbpf pub proof
    ∃ (l : Layout) (inputs kernel : List SbpfInsn),
      code = entry ++ lengthGuard (2+p.pubWords+p.proofWords) ++ checkCounts p.pubWords p.proofWords ++
        l.code.toList ++ inputs ++ kernel ∧
      packSources l depth vec p.sources = some inputs ∧
      ∀ src w, resolveSource id (fun _ => none) pub t src = some w →
        ∃ read, source l depth src = some read ∧ (read.length = 1 ∨ read.length = 3) ∧
        ∀ (s : ByteArray) (r : Regs), r 7 = AgaveCursor.addr 8 →
          r 10 = stackRegionStart + 4096 → s.size = 4096 →
          (∀ i : Nat, ∀ v, t.transcript[i]? = some v → loadLE64 s (4096-depth+8*i) 8 = v) →
          Executes read read.length read.length (sbpfInstruction packet) r s (setRegFn r 1 w) s := by
  intro depth vec packet
  obtain ⟨l,inputs,k,seq,packed,_,reads⟩ := compiled_reads_linked _ _ _ _ _ _ hc ht
  exact ⟨l,inputs,k,seq,packed,reads⟩

/-- The instruction displacement for word 4096 already exceeds 32767.
r7 itself may point beyond the first 32 KiB of the input region. -/
theorem long_packet_read :
    let b := zeroBytes 98304
    let r : Regs := fun i => if i = 7 then AgaveCursor.addr 49152 else 0
    Executes (loadPayload .r1 4096) 3 3 b r .empty
      (setRegFn r 1 (loadLE64 b 81928 8)) .empty := by
  intro b r
  have size : b.size = 98304 := Array.size_replicate
  exact loadPayload_exec b _ r 49152 4096 rfl (by decide) (by decide) (by rw [size]; decide)

/-- Even a public-only packet must pass through the same resolver, allocator
and memory load. An arbitrary word survives all 64 bits of that path. -/
theorem compiled_reads_witness (w : UInt64) :
    let p : BoundTwoStratumProg UInt64 := {
      prog := ⟨[], [], [.loadInput 0, .assertZero 0]⟩
      sources := [.authenticatedCalldata 0]
      pubWords := 1
      dynShell := [.absorbPublicSlice 0 1] }
    let packet := encodeBoundSbpf [w] []
    let r : Regs := fun i => if i = 7 then AgaveCursor.addr 8 else
      if i = 10 then stackRegionStart + 4096 else 0
    let s := storeLE64 (zeroBytes 4096) (4096 - 248) w 8
    ∃ code read, compileTwoStratumToSbpf p = some code ∧
      read = loadPayload .r1 2 ∧
      Executes read 3 3 (sbpfInstruction packet) r s (setRegFn r 1 w) s := by
  intro p packet r s
  have existsCode : (compileTwoStratumToSbpf p).isSome = true := by decide +kernel
  obtain ⟨code, he⟩ := Option.isSome_iff_exists.mp existsCode
  let t : ShellEvents := { transcript := [w] }
  have bound : resolveBoundInputs id (fun _ => none) [w] [] p = some (t,[w]) := rfl
  obtain ⟨l, _, _, _, _, all⟩ := compiled_reads _ _ _ _ _ _ he bound
  obtain ⟨read, src, _, exec⟩ := all (.authenticatedCalldata 0) w rfl
  have eq : read = loadPayload .r1 2 := (Option.some.inj src).symm
  subst read
  refine ⟨code, _, he, rfl, exec s r rfl rfl ?_ ?_⟩
  · unfold s
    rw [size_storeLE64]
    exact Array.size_replicate
  · intro i x h
    have lt := (List.getElem?_eq_some_iff.mp h).choose
    change i < 1 at lt
    have iz : i = 0 := by omega
    subst i
    have same : w = x := Option.some.inj h
    subst x
    exact loadLE64_storeLE64_same (zeroBytes 4096) (4096 - 248) w (by
      rw [show (zeroBytes 4096).size = 4096 from Array.size_replicate]
      decide)


open VaultLive

private def holds (s : ByteArray) (depth : Nat) (xs : List UInt64) : Prop :=
  ∀ i : Nat, ∀ v, xs[i]? = some v → loadLE64 s (4096-depth+8*i) 8 = v

private def fetch (l : Layout) (depth vec : Nat) (row : BoundInputSource × Nat) :
    Option (List SbpfInsn) := do
  let read ← source l depth row.1
  return read ++ [.stxdw .r10 .r1 (SbpfHash.frame (vec - 8*row.2))]

private theorem fill (l : Layout) (depth vec : Nat) (pub : List UInt64) (t : ShellEvents)
    (b : ByteArray) (reads : ∀ src w, resolveSource id (fun _ => none) pub t src = some w →
      ∃ read, source l depth src = some read ∧ (read.length = 1 ∨ read.length = 3) ∧
      ∀ (s : ByteArray) (r : Regs), r 7 = AgaveCursor.addr 8 →
        r 10 = stackRegionStart + 4096 → s.size = 4096 →
        holds s depth t.transcript → Executes read read.length read.length b r s (setRegFn r 1 w) s)
    (ss : List BoundInputSource) (ws : List UInt64) (k : Nat)
    (blocks : List (List SbpfInsn)) (s : ByteArray) (r : Regs)
    (ro : ss.mapM (resolveSource id (fun _ => none) pub t) = some ws)
    (co : (ss.zipIdx k).mapM (fetch l depth vec) = some blocks)
    (safe : vec ≤ 4096) (free : depth + 8*(ss.length+k) ≤ vec)
    (hr : r 7 = AgaveCursor.addr 8) (hf : r 10 = stackRegionStart + 4096)
    (hs : s.size = 4096) (mem : holds s depth t.transcript) :
    ∃ u m, Executes blocks.flatten blocks.flatten.length blocks.flatten.length b r s u m ∧
      u 10 = stackRegionStart + 4096 ∧ m.size = 4096 ∧
      holds m (vec - 8*k) ws ∧
      ∀ i, i + 8 ≤ 4096-vec+8*k → loadLE64 m i 8 = loadLE64 s i 8 := by
  induction ss generalizing ws k blocks s r with
  | nil =>
    cases ro; cases co
    exact ⟨r, s, Executes.nil, hf, hs, fun i v h => by simp at h, fun _ _ => rfl⟩
  | cons x ss ih =>
    rw [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at ro
    obtain ⟨w, hw, ro⟩ := ro
    rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at ro
    obtain ⟨tail, ht, eq⟩ := ro
    cases eq
    rw [List.zipIdx_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at co
    obtain ⟨first, firstCode, co⟩ := co
    rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at co
    obtain ⟨rest, restCode, eq⟩ := co
    cases eq
    obtain ⟨read, cr, _, run⟩ := reads x w hw
    simp only [fetch, cr, Option.bind_eq_bind, Option.bind_some] at firstCode
    cases Option.some.inj firstCode
    let offset := 4096-vec+8*k
    let s' := storeLE64 s offset w 8
    let r' := setRegFn r 1 w
    rw [List.length_cons] at free
    have store := Executes.stackStore b s r' .r1 (vec-8*k) hs hf (by omega) (by omega)
    rw [show 4096-(vec-8*k) = offset by unfold offset; omega] at store
    have sz : s'.size = 4096 := by unfold s'; rw [size_storeLE64, hs]
    have saved : holds s' depth t.transcript := by
      intro i v h
      unfold s'
      rw [loadLE64_storeLE64_other _ _ _ _ (.inl (by unfold offset; omega)), mem i v h]
    obtain ⟨u,m,exec,h10,ms,written,preserve⟩ := ih tail (k+1) rest s' r' ht restCode
      (by omega) hr hf sz saved
    refine ⟨u,m,?_,h10,ms,?_,?_⟩
    · rw [List.flatten_cons, List.length_append, List.length_append]
      exact ((run s r hr hf hs mem).append store).append exec
    · intro i v h
      cases i with
      | zero =>
        cases Option.some.inj h
        rw [show 4096-(vec-8*k)+8*0 = offset by unfold offset; omega, preserve _ (by unfold offset; omega)]
        exact loadLE64_storeLE64_same _ _ _ (by rw [hs]; unfold offset; omega)
      | succ i =>
        rw [show 4096-(vec-8*k)+8*(i+1) = 4096-(vec-8*(k+1))+8*i by omega]
        exact written i v h
    · intro i hi
      rw [preserve _ (by omega)]
      exact loadLE64_storeLE64_other _ _ _ _ (.inr hi)

private theorem map_length {α β : Type} (f : α → Option β) (ss : List α) (ws : List β)
    (h : ss.mapM f = some ws) : ws.length = ss.length := by
  induction ss generalizing ws with
  | nil => cases h; rfl
  | cons s ss ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_,_, tail, ok, eq⟩ := h
    cases eq
    rw [List.length_cons, List.length_cons, ih _ ok]

private theorem packed_input (keep : Nat) (b s : ByteArray) (ws : List UInt64)
    (safe : 8*keep ≤ 4096) (fit : ws.length ≤ keep) (h : holds s (8*keep) ws) :
    Inputs keep (stackRegionStart + UInt64.ofNat (4096-8*keep)) b s ws := by
  have he : readWordsFrom s (4096-8*keep) ws.length = ws := by
    apply List.ext_getElem
    · rw [length_readWordsFrom]
    · intro i _ hi
      simp only [readWordsFrom, List.getElem_map, List.getElem_range]
      exact h _ _ (List.getElem?_eq_getElem hi)
  have p := inputs_stack keep b s (4096-8*keep) ws.length (by omega) (by omega)
  rw [he] at p
  exact p

private theorem stack_base (b s : ByteArray) (r : Regs) (keep : Nat)
    (lo : 0 < keep) (hi : keep ≤ 512) (hf : r 10 = stackRegionStart + 4096) :
    ∃ a, Executes (SbpfHash.stackPtr .r8 (8*keep)) 2 2 b r s a s ∧
      a 10 = stackRegionStart + 4096 ∧ a 8 = stackRegionStart + UInt64.ofNat (4096-8*keep) := by
  let delta : UInt32 := 0 - UInt32.ofNat (8*keep)
  have first := Executes.mov b s r .r8 .r10
  have exec := first.append (Executes.addImm _ _ _ .r8 delta)
  refine ⟨_, exec, hf, ?_⟩
  change r 10 + sx32 delta = _
  rw [hf, UInt64.add_assoc]
  have raw : delta.toNat = 2^32 - 8*keep := by
    unfold delta
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 8*keep < 2^32)]
    change (2^32 - 8*keep + 0) % 2^32 = _
    omega
  have msb : delta.toBitVec.msb = true := by
    rw [BitVec.msb_eq_true_iff_two_mul_ge, UInt32.toNat_toBitVec, raw]
    omega
  have sign : (sx32 delta).toNat = 2^64 - 8*keep := by
    change (delta.toBitVec.signExtend 64).toNat = _
    rw [BitVec.toNat_signExtend, msb, BitVec.toNat_setWidth_of_le (by decide), UInt32.toNat_toBitVec]
    simp only [↓reduceIte, raw]
    omega
  apply congrArg (stackRegionStart + ·)
  rw [← UInt64.toNat_inj, UInt64.toNat_add, UInt64.toNat_ofNat', sign]
  change (4096 + (2^64 - 8*keep)) % 2^64 = _
  omega

/-- Complete packed input stage, starting immediately after a successful
shell. Every selector writes exactly one word, including repetitions. No
caller-supplied value of r8 survives. The resulting vector satisfies the
live-slot theorem's input contract even after arbitrary allocator writes. -/
theorem packSources_linked (p : BoundTwoStratumProg UInt64) (code : List SbpfInsn)
    (pub proof : List UInt64) (t : ShellEvents) (ws : List UInt64)
    (hc : compileTwoStratumToSbpf p = some code)
    (ht : resolveBoundInputs id (fun _ => none) pub proof p = some (t,ws)) :
    let depth := 240 + 8*transcriptWords p.dynShell
    let keep := 36 + transcriptWords p.dynShell + p.sources.length
    let b := sbpfInstruction (encodeBoundSbpf pub proof)
    ∃ (l : Layout) (inputs kernel : List SbpfInsn),
      code = entry ++ lengthGuard (2+p.pubWords+p.proofWords) ++ checkCounts p.pubWords p.proofWords ++
        l.code.toList ++ inputs ++ kernel ∧
      packSources l depth (8*keep) p.sources = some inputs ∧ ws.length = p.sources.length ∧
      (∃ arithmetic, compileVaultLiveBody .r8 keep p.sources.length p.prog.vops = some arithmetic ∧
        kernel = SbpfHash.stackPtr .r8 (8*keep) ++ arithmetic ++ finish) ∧
      ∀ (s : ByteArray) (r : Regs), r 7 = AgaveCursor.addr 8 →
        r 10 = stackRegionStart + 4096 → s.size = 4096 →
        (∀ i : Nat, ∀ v, t.transcript[i]? = some v → loadLE64 s (4096-depth+8*i) 8 = v) →
        ∃ r' s', Executes (inputs ++ SbpfHash.stackPtr .r8 (8*keep))
          (inputs.length+2) (inputs.length+2) b r s r' s' ∧
          r' 10 = stackRegionStart + 4096 ∧ s'.size = 4096 ∧
          Inputs keep (r' 8) b s' ws := by
  intro depth keep b
  obtain ⟨l, inputs, k, seq, packed, linked, reads⟩ := compiled_reads_linked _ _ _ _ _ _ hc ht
  obtain ⟨_, _, _, hbody, _⟩ := compileTwoStratumToSbpf_checked _ _ _ hc
  simp only [compileAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hbody
  obtain ⟨_, bounded, _⟩ := hbody
  simp [guard] at bounded
  have fit : keep ≤ 433 := by unfold keep; omega
  simp only [resolveBoundInputs, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
  obtain ⟨_, _, _, _, _, ro, eq⟩ := ht
  cases eq
  have len := map_length _ _ _ ro
  refine ⟨l, inputs, k, seq, packed, len, linked, ?_⟩
  intro s r hr hf hs mem
  simp only [packSources, Option.bind_eq_bind, Option.bind_eq_some_iff] at packed
  obtain ⟨blocks, co, he⟩ := packed
  cases he
  obtain ⟨u,m,run,up,size,written,_⟩ := fill l depth (8*keep) pub _ b reads p.sources _ 0 blocks s r ro co
    (by omega) (by unfold keep depth; omega) hr hf hs mem
  obtain ⟨v,start,vp,ptr⟩ := stack_base b m u keep (by unfold keep; omega) (by omega) up
  refine ⟨v,m,run.append start,vp,size,?_⟩
  rw [ptr]
  exact packed_input _ _ _ _ (by omega) (by unfold keep; omega) written

theorem packSources_exec (p : BoundTwoStratumProg UInt64) (code : List SbpfInsn)
    (pub proof : List UInt64) (t : ShellEvents) (ws : List UInt64)
    (hc : compileTwoStratumToSbpf p = some code)
    (ht : resolveBoundInputs id (fun _ => none) pub proof p = some (t,ws)) :
    let depth := 240 + 8*transcriptWords p.dynShell
    let keep := 36 + transcriptWords p.dynShell + p.sources.length
    let b := sbpfInstruction (encodeBoundSbpf pub proof)
    ∃ (l : Layout) (inputs kernel : List SbpfInsn),
      code = entry ++ lengthGuard (2+p.pubWords+p.proofWords) ++ checkCounts p.pubWords p.proofWords ++
        l.code.toList ++ inputs ++ kernel ∧
      packSources l depth (8*keep) p.sources = some inputs ∧ ws.length = p.sources.length ∧
      ∀ (s : ByteArray) (r : Regs), r 7 = AgaveCursor.addr 8 →
        r 10 = stackRegionStart + 4096 → s.size = 4096 →
        (∀ i : Nat, ∀ v, t.transcript[i]? = some v → loadLE64 s (4096-depth+8*i) 8 = v) →
        ∃ r' s', Executes (inputs ++ SbpfHash.stackPtr .r8 (8*keep))
          (inputs.length+2) (inputs.length+2) b r s r' s' ∧
          r' 10 = stackRegionStart + 4096 ∧ s'.size = 4096 ∧
          Inputs keep (r' 8) b s' ws := by
  intro depth keep b
  obtain ⟨l,inputs,k,seq,packed,len,_,run⟩ := packSources_linked _ _ _ _ _ _ hc ht
  exact ⟨l,inputs,k,seq,packed,len,run⟩

private theorem repeated_input (w : UInt64) :
    let p : BoundTwoStratumProg UInt64 := {
      prog := ⟨[], [], [.loadInput 0, .loadInput 1, .subWires 0 1, .assertZero 2]⟩
      sources := [.authenticatedCalldata 0, .authenticatedCalldata 0]
      pubWords := 1
      dynShell := [.absorbPublicSlice 0 1] }
    let b := sbpfInstruction (encodeBoundSbpf [w] [])
    let r : Regs := fun i => if i = 7 then AgaveCursor.addr 8 else
      if i = 10 then stackRegionStart + 4096 else 0
    let s := storeLE64 (zeroBytes 4096) (4096 - 248) w 8
    holds s 248 [w] ∧
      ∃ code inputs r' s', compileTwoStratumToSbpf p = some code ∧
        Executes (inputs ++ SbpfHash.stackPtr .r8 (8*39))
          (inputs.length+2) (inputs.length+2) b r s r' s' ∧
        Inputs 39 (r' 8) b s' [w,w] := by
  intro p b r s
  have mem : holds s 248 [w] := by
    intro i x h
    have lt := (List.getElem?_eq_some_iff.mp h).choose
    change i < 1 at lt
    have iz : i = 0 := by omega
    subst i
    have same : w = x := Option.some.inj h
    subst x
    exact loadLE64_storeLE64_same (zeroBytes 4096) (4096 - 248) w (by
      rw [show (zeroBytes 4096).size = 4096 from Array.size_replicate]
      decide)
  have existsCode : (compileTwoStratumToSbpf p).isSome = true := by decide +kernel
  obtain ⟨code, he⟩ := Option.isSome_iff_exists.mp existsCode
  let t : ShellEvents := {transcript := [w]}
  have bound : resolveBoundInputs id (fun _ => none) [w] [] p = some (t,[w,w]) := rfl
  obtain ⟨_,inputs,_,_,_,_,run⟩ := packSources_exec p code [w] [] t [w,w] he bound
  have size : s.size = 4096 := by unfold s; rw [size_storeLE64]; exact Array.size_replicate
  obtain ⟨u,m,exec,_,_,ready⟩ := run s r rfl rfl size mem
  exact ⟨mem, code, inputs, u, m, he, exec, ready⟩


/-- The repeated-read program has a concrete input with bit 63 set. -/
private theorem repeated_high_bit :
    holds (storeLE64 (zeroBytes 4096) (4096 - 248) 0x8000000000000000 8)
      248 [0x8000000000000000] :=
  (repeated_input 0x8000000000000000).1

/-- Convert the in-register predicate convention only at the ABI boundary.
Both possible verdicts end with a metered outer EXIT. -/
private theorem finish_returns (b s : ByteArray) (r : Regs) (ok : Bool)
    (v : r 0 = if ok then 1 else 0) :
    Returns finish r b s (if ok then 0 else 1, b) := by
  cases ok with
  | false =>
    refine returns_step (r' := r) (b' := b) (stack' := s) ?_ ?_
    · intro text pc cu
      rw [svmV3RefStepAt, VaultPredicate.decoded_eq, VaultPredicate.decoded]
      change svmV3RefExec _ (.jmp .w64 .eq 0 (.imm 1) 2) = _
      rw [vaultState, vaultState, UInt64.ofNat_add]
      have test : svmCondEval .w64 .eq (r 0) (sx32 1) = false := by rw [v]; rfl
      simp only [svmV3RefExec, Nat.succ_sub_one, Nat.succ_le_succ_iff, Nat.zero_le,
        decide_true, ↓reduceIte, SvmOperand.evalSx, test, Bool.false_eq_true]
      rfl
    · exact returns_mov32 .r0 1 returns_exit
  | true =>
    have taken : Executes (requireEq .r0 1) 1 1 b r s r s := by
      apply Executes.single
      intro text pc cu
      rw [svmV3RefStepAt, VaultPredicate.decoded_eq, VaultPredicate.decoded]
      have jump : UInt64.ofNat (svmJumpTarget (UInt64.ofNat pc).toNat 2) =
          UInt64.ofNat (pc+3) := by
        rw [svmJumpTarget, UInt64.ofNat_toNat, UInt64.ofNat_toNat,
          show sx16 2 = 2 by rfl, UInt64.add_assoc, UInt64.ofNat_add]
        rfl
      have test : svmCondEval .w64 .eq (r 0) (sx32 1) = true := by rw [v]; rfl
      change svmV3RefExec _ (.jmp .w64 .eq 0 (.imm 1) 2) = .next (vaultState text (pc+3) cu r b s)
      simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff, Nat.zero_le,
        decide_true, ↓reduceIte, SvmOperand.evalSx, test, jump]
    exact taken.thenReturns (tail := [.mov32Imm .r0 0, .exit]) (by decide)
      (returns_mov32 .r0 0 returns_exit)

/-- From the end of the shell, the actual compiler suffix packs the source
words, runs the checked live-slot program, and returns the exact source-level
verdict with byte-identical input. The precondition on the shell is just
its transcript words and the two preserved pointers. -/
theorem arithmetic_suffix (p : BoundTwoStratumProg UInt64) (code : List SbpfInsn)
    (pub proof : List UInt64) (t : ShellEvents) (ws : List UInt64)
    (hc : compileTwoStratumToSbpf p = some code)
    (ht : resolveBoundInputs id (fun _ => none) pub proof p = some (t,ws)) :
    let depth := 240 + 8*transcriptWords p.dynShell
    let keep := 36 + transcriptWords p.dynShell + p.sources.length
    let b := sbpfInstruction (encodeBoundSbpf pub proof)
    ∃ (l : Layout) (inputs arithmetic : List SbpfInsn),
      code = entry ++ lengthGuard (2+p.pubWords+p.proofWords) ++ checkCounts p.pubWords p.proofWords ++
        l.code.toList ++ inputs ++ (SbpfHash.stackPtr .r8 (8*keep) ++ arithmetic ++ finish) ∧
      packSources l depth (8*keep) p.sources = some inputs ∧
      compileVaultLiveBody .r8 keep ws.length p.prog.vops = some arithmetic ∧
      ∀ (s : ByteArray) (r : Regs), r 7 = AgaveCursor.addr 8 →
        r 10 = stackRegionStart + 4096 → s.size = 4096 →
        (∀ i : Nat, ∀ v, t.transcript[i]? = some v → loadLE64 s (4096-depth+8*i) 8 = v) →
        Returns (inputs ++ SbpfHash.stackPtr .r8 (8*keep) ++ (arithmetic ++ finish))
          r b s (if (evalVProg u64RingModel ws p.prog.vops).2 then 0 else 1, b) := by
  intro depth keep b
  obtain ⟨l, inputs, _, seq, packed, len, ⟨arithmetic, compiled, rfl⟩, run⟩ :=
    packSources_linked p code pub proof t ws hc ht
  change compileVaultLiveBody .r8 keep p.sources.length p.prog.vops = some arithmetic at compiled
  rw [← len] at compiled
  refine ⟨l, inputs, arithmetic, seq, packed, compiled, ?_⟩
  intro s r hr hf hs stored
  obtain ⟨u,m,start,up,size,ready⟩ := run s r hr hf hs stored
  obtain ⟨v,q,transfer,_,_,verdict⟩ :=
    compileVaultLiveBody_sound (r:=u) compiled ready size up
  refine start.thenReturns ?_ (transfer.run _ _ (finish_returns _ _ _ _ verdict))
  rw [List.length_append]
  exact Nat.le_refl _

end SbpfShell

end Aurora.Target.ChainPackage
end
