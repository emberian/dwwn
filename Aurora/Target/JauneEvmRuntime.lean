module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.EvmStackSched
public import Aurora.Target.EvmStackProof
public import Aurora.Mounts.JauneEvmMount.Refinement.Mulfield

/-!
# Jaune verifier emission

Both arithmetic modes use CancunOp, one scheduler, one byte encoder, and the
same decoder and metered exit proof. The Aurora binary-field extension needs
opcode 0x1f. It cannot execute on an unextended Cancun VM.
-/

set_option autoImplicit false
public section
namespace Aurora.Target.JauneEvm

open Aurora.Core.Syntax Aurora.Proof.FoldCore Aurora.Target.Receiver
open Aurora.Mounts.JauneEvmMount (CancunOp)
open Aurora.Lift (word256ToGf192 gf192ToWord256)
open StackSched

/-- The input/output codec is the one used by the mounted opcode itself. -/
@[expose] def packGF192 (x : GF2_192) : Nat := (gf192ToWord256 x).toNat

@[expose] def gf192OfNat (n : Nat) : GF2_192 :=
  word256ToGf192 (BitVec.ofNat 256 n)

@[expose] def encodeCalldata (xs : List Nat) : List UInt8 :=
  xs.flatMap natTo32BytesBE

namespace StackSched

/-- Binary-field operations need no modulus on top of their operands. Keep
the 192-bit range bound under the verdict for the entire shared ABI. -/
@[expose] def fieldPair (op : CancunOp) (x y : Wire) : Wire :=
  ⟨x.size + y.size + 2, fun d =>
    if x.pressure < y.pressure then y.emit d ++ x.emit (d + 1) ++ [op]
    else x.emit d ++ y.emit (d + 1) ++ [.swap 1, op], none,
    if x.pressure = y.pressure then x.pressure + 1 else max x.pressure y.pressure⟩

@[expose] def fieldSquare (x : Wire) : Wire :=
  ⟨x.size + 2, fun d => x.emit d ++ [.dup 1, .mulfield], none, max 2 x.pressure⟩

/-- In characteristic two, subtraction is addition and negation is identity.
The common binder handles fanout, pending checks, and scratch. -/
@[expose] def fieldStep (ins : Array Wire) (uses : Array Nat) (s : Stage)
    (op : VOp GF2_192) : Stage :=
  let w := wireAt s.wires
  let save := bindWire uses s
  match op with
  | .loadConst c => save (literal (packGF192 c) (2^192))
  | .loadInput i => save (wireAt ins i)
  | .addWires i j | .subWires i j =>
    save (if i = j then literal 0 (2^192) else fieldPair .xorOp (w i) (w j))
  | .mulWires i j =>
    save (if i = j then fieldSquare (w i) else fieldPair .mulfield (w i) (w j))
  | .negWire i => save (w i)
  | .scaleWire k i => save (fieldPair .mulfield (literal (packGF192 k) (2^192)) (w i))
  | .assertZero i => { s with out := s.out ++ (residual (w i)).toArray }

@[expose] def fieldSchedule (arity : Nat) (prog : List (VOp GF2_192)) : Stage :=
  let ins := ((List.range arity).map input).toArray
  prog.foldl (fieldStep ins (fanout prog)) {}

@[expose] def fieldPlan (arity : Nat) (prog : List (VOp GF2_192)) : Plan :=
  let s := fieldSchedule arity prog
  ⟨guards arity (2^192) ++ s.ops, s.slots⟩

end StackSched

/-- Reject a malformed source before scheduling, then validate the whole
published runtime including the nonpayable header and return/revert suffix. -/
@[expose] def compileEip8288 (arity : Nat) (prog : List (VOp GF2_192)) : Option (List UInt8) :=
  if checkVProgWellScoped arity prog && decide (32 * arity < evmWordMod) &&
      decide (arity ≤ eip170MaxBytes) && decide (address prog.length < evmWordMod) then
    (fieldPlan arity prog).emit?
  else none

@[expose] def countMulfieldOps (ops : List CancunOp) : Nat :=
  ops.countP fun op => match op with | .mulfield => true | _ => false

@[expose] def demoVopsGF192 : List (VOp GF2_192) :=
  productFoldVops (gf192OfNat 3) (gf192OfNat 5)

@[expose] def mulfieldVerifierOps : List CancunOp := (fieldPlan 4 demoVopsGF192).ops

@[expose] def mulfieldVerifierBytes : List UInt8 :=
  (compileEip8288 4 demoVopsGF192).getD []

@[expose] def mulfieldVerifierGas : Nat := successGas (fieldPlan 4 demoVopsGF192)

theorem field_scope_regressions :
    compileEip8288 1 [.assertZero 9] = none ∧ compileEip8288 1 [.loadInput 1] = none := by decide

/-! ## Binary-field correctness through the shared stack and memory invariant -/

namespace StackSched
open Aurora.Mounts.JauneEvmMount (EvmMem EvmWord boolToWord
  gf192ToWord256_word256ToGf192_of_low192 word256ToGf192_gf192ToWord256 gf192ToWord256_high64_zero)
open StackMount

abbrev fieldBound : Modulus := ⟨2^192, by decide⟩

theorem packGF192_lt (x : GF2_192) : packGF192 x < fieldBound.val := by
  have bound (i j k : Nat) (hi : i < 2^64) (hj : j < 2^64) (hk : k < 2^64) :
      i + j * 2^64 + k * 2^128 < 2^192 := by omega
  have h := bound x.c0.val.toNat x.c1.val.toNat x.c2.val.toNat x.c0.val.isLt x.c1.val.isLt x.c2.val.isLt
  unfold packGF192 gf192ToWord256
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide : 2^192 < 2^256))]
  exact h

private theorem add_word (a b : GF2_192) :
    (gf192ToWord256 a ^^^ gf192ToWord256 b) = gf192ToWord256 (GF2_192.add a b) := by
  have high : (gf192ToWord256 a ^^^ gf192ToWord256 b).extractLsb' 192 64 = 0#64 := by
    rw [BitVec.extractLsb'_xor, gf192ToWord256_high64_zero, gf192ToWord256_high64_zero]
    rfl
  refine (gf192ToWord256_word256ToGf192_of_low192 _ high).symm.trans ?_
  apply congrArg gf192ToWord256
  rw [show word256ToGf192 (gf192ToWord256 a ^^^ gf192ToWord256 b) =
      GF2_192.add (word256ToGf192 (gf192ToWord256 a)) (word256ToGf192 (gf192ToWord256 b)) by
    simp only [word256ToGf192, GF2_192.add, GF2_64.add, BitVec.extractLsb'_xor],
    word256ToGf192_gf192ToWord256, word256ToGf192_gf192ToWord256]

end StackSched

theorem packGF192_lt_word (x : GF2_192) : packGF192 x < evmWordMod :=
  (gf192ToWord256 x).isLt

theorem unpackGF192_packGF192 (x : GF2_192) : gf192OfNat (packGF192 x) = x := by
  rw [gf192OfNat, packGF192, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact Aurora.Mounts.JauneEvmMount.word256ToGf192_gf192ToWord256 x

theorem packGF192_add (a b : GF2_192) :
    packGF192 (GF2_192.add a b) = packGF192 a ^^^ packGF192 b := by
  rw [packGF192, ← StackSched.add_word, BitVec.toNat_xor]
  rfl

theorem packGF192_zero_iff (x : GF2_192) : packGF192 x = 0 ↔ x = GF2_192.zero := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rw [← unpackGF192_packGF192 x, h]
  rfl

namespace StackSched
open Aurora.Mounts.JauneEvmMount (EvmMem EvmWord boolToWord
  gf192ToWord256_word256ToGf192_of_low192 word256ToGf192_gf192ToWord256)
open StackMount

private theorem get_pack (xs : List GF2_192) (i : Nat) :
    p251TapeGet (xs.map packGF192) i (2^192) =
      packGF192 (vTapeGet GF2_192.ringModel xs i) := by
  unfold p251TapeGet vTapeGet
  rw [List.getElem?_map]
  cases xs[i]? with
  | none => rfl
  | some x => exact Nat.mod_eq_of_lt (packGF192_lt x)

variable {data : List UInt8} {good : Bool} {x y : Wire} {a b : GF2_192} {m : EvmMem}

private theorem field_const (c : GF2_192) :
    WireOK fieldBound data good m (literal (packGF192 c) fieldBound.val) (packGF192 c) := by
  have h := literal_ok (q := fieldBound) (data := data) (good := good) (m := m) (packGF192 c)
  rw [Nat.mod_eq_of_lt (packGF192_lt c)] at h
  exact h

private theorem field_pair {op : CancunOp} (f : EvmWord → EvmWord → EvmWord)
    (g : GF2_192 → GF2_192 → GF2_192)
    (hop : ∀ u v s, memStep data (u :: v :: s,m) op = some (f u v :: s,m))
    (hf : f (gf192ToWord256 a) (gf192ToWord256 b) = gf192ToWord256 (g a b))
    (hx : WireOK fieldBound data good m x (packGF192 a))
    (hy : WireOK fieldBound data good m y (packGF192 b)) :
    WireOK fieldBound data good m (fieldPair op x y) (packGF192 (g a b)) := by
  refine ⟨?_, fun _ h => by cases h⟩
  intro d s hp
  have val (u v : EvmWord) (hu : good = true → u.toNat = packGF192 a)
      (hv : good = true → v.toNat = packGF192 b) (h : good = true) :
      (f u v).toNat = packGF192 (g a b) := by
    rw [show u = gf192ToWord256 a from BitVec.eq_of_toNat_eq (hu h),
        show v = gf192ToWord256 b from BitVec.eq_of_toNat_eq (hv h), hf]
    rfl
  simp only [fieldPair]
  split
  · obtain ⟨v,hv,ev⟩ := hy.1 d s hp
    obtain ⟨u,hu,eu⟩ := hx.1 (d+1) (v :: s) hp
    refine ⟨f u v, ?_, val u v eu ev⟩
    rw [List.append_assoc, mem_append hv, mem_append hu]
    change (memStep data (u :: v :: s,m) op >>= fun t => some t) = _
    rw [hop]
    rfl
  · obtain ⟨u,hu,eu⟩ := hx.1 d s hp
    obtain ⟨v,hv,ev⟩ := hy.1 (d+1) (u :: s) hp
    refine ⟨f u v, ?_, val u v eu ev⟩
    rw [List.append_assoc, mem_append hu, mem_append hv]
    change (memStep data (u :: v :: s,m) op >>= fun t => some t) = _
    rw [hop]
    rfl

private theorem field_add (hx : WireOK fieldBound data good m x (packGF192 a))
    (hy : WireOK fieldBound data good m y (packGF192 b)) :
    WireOK fieldBound data good m (fieldPair .xorOp x y) (packGF192 (GF2_192.add a b)) :=
  field_pair (· ^^^ ·) GF2_192.add (fun _ _ _ => rfl) (add_word a b) hx hy

private theorem field_mul (hx : WireOK fieldBound data good m x (packGF192 a))
    (hy : WireOK fieldBound data good m y (packGF192 b)) :
    WireOK fieldBound data good m (fieldPair .mulfield x y) (packGF192 (GF2_192.mul a b)) := by
  refine field_pair (fun u v => gf192ToWord256 (GF2_192.mul (word256ToGf192 u) (word256ToGf192 v)))
    GF2_192.mul (fun _ _ _ => rfl) ?_ hx hy
  rw [word256ToGf192_gf192ToWord256, word256ToGf192_gf192ToWord256]

private theorem field_square (hx : WireOK fieldBound data good m x (packGF192 a)) :
    WireOK fieldBound data good m (fieldSquare x) (packGF192 (GF2_192.mul a a)) := by
  refine ⟨?_, fun _ h => by cases h⟩
  intro d s hp
  obtain ⟨v,hv,ev⟩ := hx.1 d s hp
  refine ⟨gf192ToWord256 (GF2_192.mul (word256ToGf192 v) (word256ToGf192 v)), ?_, ?_⟩
  · simp only [fieldSquare]
    rw [mem_append hv]
    rfl
  · intro h
    rw [show v = gf192ToWord256 a from BitVec.eq_of_toNat_eq (ev h), word256ToGf192_gf192ToWord256]
    rfl

private theorem field_get {ws : Array Wire} {tape : List GF2_192} {bound used : Nat}
    (h : TapeOK fieldBound data good bound used m ws (tape.map packGF192))
    (align : ∃ k, m.activeSize = 32*k) (i : Nat) :
    WireOK fieldBound data good m (wireAt ws i) (packGF192 (vTapeGet GF2_192.ringModel tape i)) := by
  rw [← get_pack]
  exact h.atHere align i

private theorem field_input (arity : Nat) (ha : 32 * arity < evmWordMod)
    (align : ∃ k, m.activeSize = 32*k) (i : Nat) :
    WireOK fieldBound data (canonical arity data fieldBound.val) m
      (wireAt ((List.range arity).map input).toArray i)
      (packGF192 (vTapeGet GF2_192.ringModel
        ((calldataInputs arity data).map gf192OfNat) i)) := by
  have h := (input_ok (q := fieldBound) (bound := 0) (used := 0) (data := data) arity ha).atHere align i
  refine ⟨?_, ?_⟩
  · intro d s hp
    obtain ⟨v,hv,ev⟩ := h.1 d s hp
    refine ⟨v,hv,fun ok => ?_⟩
    rw [ev ok, p251TapeGet, vTapeGet, List.getElem?_map]
    cases he : (calldataInputs arity data)[i]? with
    | none => rfl
    | some n =>
      have hn : n < fieldBound.val :=
        of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 n
          (List.mem_of_getElem? he))
      have hw := Nat.lt_trans hn fieldBound.property.2
      have high : (BitVec.ofNat 256 n).extractLsb' 192 64 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^256 from hw),
          Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (show n < 2^192 from hn)]
        rfl
      change n % fieldBound.val = (gf192ToWord256 (word256ToGf192 (BitVec.ofNat 256 n))).toNat
      rw [gf192ToWord256_word256ToGf192_of_low192 _ high, Nat.mod_eq_of_lt hn]
      exact (Nat.mod_eq_of_lt hw).symm
  · intro test ht
    simp only [wireAt, List.getElem?_toArray, List.getElem?_map] at ht
    cases he : (List.range arity)[i]? <;> rw [he] at ht <;> contradiction

private def packed (s : List GF2_192 × Bool) := (s.1.map packGF192, s.2)

private theorem field_bind {s : Stage} {bound : Nat} {t : List GF2_192 × Bool}
    (uses : Array Nat) (h : Inv fieldBound data good .empty bound s (packed t))
    (hs : address bound < evmWordMod) (hn : (bindWire uses s x).slots ≤ bound)
    (hx : ∀ m, TapeOK fieldBound data good bound s.slots m s.wires (t.1.map packGF192) →
      (∃ k, m.activeSize = 32*k) → WireOK fieldBound data good m x (packGF192 a)) :
    Inv fieldBound data good .empty bound (bindWire uses s x) (packed (t.1 ++ [a],t.2)) := by
  simp only [packed, List.map_append, List.map_cons, List.map_nil]
  exact bind_ok uses h hs hn ⟨0,rfl⟩ (fun m _ => hx m) (packGF192_lt a)

private theorem field_step (arity : Nat) (ha : 32 * arity < evmWordMod)
    (s : Stage) (t : List GF2_192 × Bool) (uses : Array Nat) (op : VOp GF2_192) (bound : Nat)
    (h : Inv fieldBound data (canonical arity data fieldBound.val) .empty bound s (packed t))
    (hs : address bound < evmWordMod)
    (hn : (fieldStep ((List.range arity).map input).toArray uses s op).slots ≤ bound) :
    Inv fieldBound data (canonical arity data fieldBound.val) .empty bound
      (fieldStep ((List.range arity).map input).toArray uses s op)
      (packed (evalVOp GF2_192.ringModel ((calldataInputs arity data).map gf192OfNat) t op)) := by
  cases op with
  | loadConst c => exact field_bind uses h hs hn (fun _ _ _ => field_const c)
  | loadInput i => exact field_bind uses h hs hn (fun _ _ align => field_input arity ha align i)
  | addWires i j | subWires i j =>
    refine field_bind uses h hs hn ?_
    intro m ht align
    change WireOK _ _ _ _ (if i = j then literal 0 (2^192) else fieldPair .xorOp _ _)
      (packGF192 (GF2_192.add (vTapeGet GF2_192.ringModel t.1 i) (vTapeGet GF2_192.ringModel t.1 j)))
    split
    · subst j
      rw [GF2_192.char2_add_self]
      exact field_const GF2_192.zero
    · exact field_add (field_get ht align i) (field_get ht align j)
  | mulWires i j =>
    refine field_bind uses h hs hn ?_
    intro m ht align
    split
    · subst j
      exact field_square (field_get ht align i)
    · exact field_mul (field_get ht align i) (field_get ht align j)
  | negWire i => exact field_bind uses h hs hn (fun _ ht align => field_get ht align i)
  | scaleWire c i =>
    exact field_bind uses h hs hn (fun _ ht align => field_mul (field_const c) (field_get ht align i))
  | assertZero i =>
    have hc := check_ok h ⟨0,rfl⟩ i
    simp only [packed, get_pack, packGF192_zero_iff] at hc
    exact hc

private theorem field_slot_bound (ins : Array Wire) (uses : Array Nat) (s : Stage)
    (op : VOp GF2_192) : (fieldStep ins uses s op).slots ≤ s.slots + 1 := by
  have h (w : Wire) : (bindWire uses s w).slots ≤ s.slots + 1 := by
    unfold bindWire
    split <;> first | exact Nat.le_refl _ | exact Nat.le_succ _
  cases op <;> first | exact h _ | exact Nat.le_succ _

private theorem field_fold (arity : Nat) (ha : 32 * arity < evmWordMod)
    (s : Stage) (t : List GF2_192 × Bool) (uses : Array Nat)
    (prog : List (VOp GF2_192)) (bound : Nat)
    (h : Inv fieldBound data (canonical arity data fieldBound.val) .empty bound s (packed t))
    (hs : address bound < evmWordMod) (hn : s.slots + prog.length ≤ bound) :
    Inv fieldBound data (canonical arity data fieldBound.val) .empty bound
      (prog.foldl (fieldStep ((List.range arity).map input).toArray uses) s)
      (packed (prog.foldl (evalVOp GF2_192.ringModel ((calldataInputs arity data).map gf192OfNat)) t)) := by
  induction prog generalizing s t with
  | nil => exact h
  | cons op rest ih =>
    have hl := field_slot_bound ((List.range arity).map input).toArray uses s op
    rw [List.length_cons] at hn
    exact ih _ _ (field_step arity ha s t uses op bound h hs (by omega)) (by omega)

/-- A malformed byte string must reach REVERT, even if it contains a
noncanonical high limb that would disappear on a field multiplication. -/
@[expose] def acceptsField (arity : Nat) (prog : List (VOp GF2_192)) (data : List UInt8) : Bool :=
  canonical arity data fieldBound.val &&
    (evalVProg GF2_192.ringModel ((calldataInputs arity data).map gf192OfNat) prog).2

theorem field_schedule_sound (arity : Nat) (prog : List (VOp GF2_192)) (data : List UInt8)
    (ha : 32 * arity < evmWordMod) (hs : address prog.length < evmWordMod)
    (hd : data.length < evmWordMod) :
    ∃ m, memRun data ([],.empty) (fieldPlan arity prog).ops =
      some ([boolToWord (acceptsField arity prog data), P fieldBound],m) ∧
      m.activeSize = scratchSize (fieldPlan arity prog).slots := by
  have seed : Inv fieldBound data (canonical arity data fieldBound.val)
      .empty prog.length {} (packed ([],true)) := by
    refine ⟨.empty, ?_, rfl, refl_ext _, empty_ok⟩
    simp only [packed, Bool.and_true]
    rfl
  obtain ⟨m,hr,hm,_⟩ := field_fold arity ha {} ([],true) (fanout prog) prog prog.length seed hs
    (by rw [show ({} : Stage).slots = 0 from rfl, Nat.zero_add]; exact Nat.le_refl _)
  refine ⟨m, ?_, ?_⟩
  · change memRun data _ (guards arity fieldBound.val ++ (fieldSchedule arity prog).ops) = _
    rw [mem_append (memRun_pure (m := .empty) (guards_sound arity data ha hd fieldBound.val
      fieldBound.property.2))]
    exact hr
  · exact hm.trans (Nat.zero_max _)

end StackSched

open StackMount

theorem compileEip8288_checked {arity : Nat} {prog : List (VOp GF2_192)} {code : List UInt8}
    (hc : compileEip8288 arity prog = some code) :
    checkVProgWellScoped arity prog = true ∧ 32 * arity < evmWordMod ∧
    address prog.length < evmWordMod ∧ code.length ≤ eip170MaxBytes ∧
    validateGuarded code (fieldPlan arity prog).ops = true ∧ code = runtime (fieldPlan arity prog) := by
  unfold compileEip8288 at hc
  split at hc
  · rename_i test
    simp only [Bool.and_eq_true, decide_eq_true_eq] at test
    obtain ⟨size, _, checked, generated⟩ := Plan.checked hc
    exact ⟨test.1.1.1, test.1.1.2, test.2, size, checked, generated⟩
  · contradiction

/-- Every published binary-field verifier on the opcode-enabled mounted VM
returns ABI word one precisely for a canonical input accepted by evalVProg.
Every other input of representable length causes an empty REVERT. -/
theorem compileGF192VProgEip8288_sound (arity : Nat) (prog : List (VOp GF2_192))
    (data code : List UInt8) (gas : Nat)
    (hc : compileEip8288 arity prog = some code) (hd : data.length < evmWordMod)
    (hg : successGas (fieldPlan arity prog) ≤ gas) :
    runMountedEvm code data gas = some (acceptsField arity prog data) := by
  obtain ⟨_,ha,hs,_,checked,generated⟩ := compileEip8288_checked hc
  obtain ⟨m,hr,hm⟩ := field_schedule_sound arity prog data ha hs hd
  exact (mounted_mem_meter code data _ _ [P fieldBound] m gas (by rw [hm]; exact hg)
    ⟨_,generated⟩ checked hr).1

/- The success budget is tight on the mounted Cancun gas meter. -/
set_option maxRecDepth 8192 in
theorem stack_demo_gas_meter :
    runMountedEvm cancunVerifierBytes (encodeCalldata [7,11,77,76]) cancunVerifierGas = some true ∧
    runMountedEvm cancunVerifierBytes (encodeCalldata [7,11,77,76]) (cancunVerifierGas - 1) = none := by
  constructor <;> decide +kernel

/-- Crypto-agile EVM commitment-header verifier binding `akitaWhiteout`, `whirLiftWhir`, and
`binPcsCwyz26` envelope headers to expected on-chain calldata root digests. -/
@[expose] def verifyEvmAgileHeader (env : AgileProofEnvelope)
    (expectedRoot actualRoot : Hash256) : Bool :=
  let familySupported :=
    match env.backend.family with
    | .latticeAjtaiFold .akitaWhiteout _ => true
    | .hashCodewordBcs .whirLiftWhir     => true
    | .hashCodewordBcs .binPcsCwyz26     => true
    | _                                  => false
  familySupported && verifyEnvelopeHeader env && (expectedRoot == actualRoot)

theorem verifyEvmAgileHeader_binds_root (env : AgileProofEnvelope)
    (expectedRoot actualRoot : Hash256)
    (hOk : verifyEvmAgileHeader env expectedRoot actualRoot = true) :
    expectedRoot = actualRoot ∧ verifyEnvelopeHeader env = true := by
  unfold verifyEvmAgileHeader at hOk
  simp only [Bool.and_eq_true, beq_iff_eq] at hOk
  exact ⟨hOk.2, hOk.1.2⟩

end Aurora.Target.JauneEvm
end
