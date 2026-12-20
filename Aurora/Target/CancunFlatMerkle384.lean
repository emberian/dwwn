module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.CancunKeccakF
public import Aurora.Mounts.JauneEvmMount.Push32
public import Aurora.Target.CancunNonpayable
public import Aurora.Target.EvmBytecode
public import Aurora.Target.SteinerSchedule

/-!
# Cancun FlatMerkle384

The root, height and ordered query positions are public parameters. Only
these are needed to compile the verifier. The call carries the queried
digests in order followed by the packed Steiner auxiliary frontier, six
big-endian UInt64 values per digest. Internal nodes are computed once on
the EVM stack, each with a call to the same Keccak-f[1600] routine.
-/

set_option autoImplicit false
public section

namespace Aurora.Target.ChainPackage

open Aurora.Prelude Aurora.Exec Aurora.Exec.KeccakDuplexMerkle
open Aurora.Mounts.JauneEvmMount Aurora.Target.JauneEvm CancunKeccakF

namespace CancunSteiner

export Aurora.Target.ChainPackage.SteinerSchedule (frontier six)

/-- CALLDATALOAD and SHR read one numeric BE64, including the final lane,
whose remaining 24 bytes may be padded by the EVM. -/
@[expose] def readDigest (j : Nat) : List UInt8 :=
  (List.range 6).flatMap fun i => pushOffset (48*j + 8*i) ++ [0x35,0x60,192,0x1c]

/-- Pop the twelve child lanes in reverse order. Lane 12 is the complete
padding for a 96-byte input at a 104-byte rate. The other lanes are zero. -/
@[expose] def join (left right : List UInt8) : List UInt8 :=
  left ++ right ++
    ((List.range 12).flatMap fun i => storeLane (11-i)) ++
    pushLane 0x8000000000000001 ++ storeLane 12 ++
    ((List.range 12).flatMap fun i => [0x5f] ++ storeLane (13+i)) ++
    callKeccakF ++ (List.range 6).flatMap loadLane

/-- All six lanes of the calculated root must equal the trusted root. -/
@[expose] def checkRoot (root : Digest384) : List UInt8 :=
  ((six root).reverse.flatMap fun w => pushLane w ++ [0x14] ++ revertZeroBytes) ++
    [0x60,1,0x5f,0x52,0x60,32,0x5f,0xf3]

@[expose] def schedule (height : Nat) (indices : Array Nat) :
    List (Nat × List UInt8) × Nat :=
  SteinerSchedule.compile join readDigest height indices

@[expose] def assemble (count : Nat) (body : List UInt8) (root : Digest384) : List UInt8 :=
  nonpayableGuard ++ pushOffset (48*count) ++ [0x36,0x14] ++ revertZeroBytes ++
    install ++ body ++ checkRoot root

end CancunSteiner

/-- Reject shapes exceeding the code budget before materializing bytecode.
The largest admitted height has at most 64 saved six-word siblings. Every
admissible digest needs 197 bytes including its share of the parent
instructions. With the fixed 1,684 bytes this permits 116 digests. -/
@[expose] def compileCancunFlatMerkle384 (height : Nat) (indices : Array Nat) (root : Digest384) :
    Option (List UInt8) :=
  if height ≤ 64 ∧ 0 < indices.size ∧ indices.size ≤ 116 ∧
      Steiner384.ordered (2^height) 0 indices.toList = true then
    let pre := SteinerSchedule.compile (fun _ _ => ()) (fun _ => ()) height indices
    if pre.2 ≤ 116 then
      let plan := CancunSteiner.schedule height indices
      match plan.1 with
      | [(1,body)] =>
        let code := CancunSteiner.assemble plan.2 body root
        if checkEip170ByteLength code.length then some code else none
      | _ => none
    else none
  else none

/-- Input serializer only. Checks on query shape, proof length and root
belong to the verifier. No digest value is examined by the compiler. -/
@[expose] def encodeCancunFlatMerkle384 (leaves : Array Digest384) (mp : SteinerMultiproof384) :
    List UInt8 :=
  (leaves.toList ++ mp.auxHashes.toList).flatMap fun d =>
    (CancunSteiner.six d).flatMap fun w => (pushLane w).tail

@[expose] def demoCancunTree384 := SteinerSchedule.demoTree384

@[expose] def demoCancunFlatMerkle384 : List UInt8 :=
  (compileCancunFlatMerkle384 2 #[0,1,3] demoCancunTree384.root).getD []

@[expose] def demoCancunFlatMerkle384Input : List UInt8 :=
  let mp := packSteiner384 demoCancunTree384 #[0,1,3]
  encodeCancunFlatMerkle384 (mp.indices.map fun i => demoCancunTree384.node (4+i)) mp

@[expose] def runCancunFlatMerkle384 (code data : List UInt8) (gas : Nat) : Option Bool :=
  match runCancunFuel gas (startFrame code data gas (fun _ => 0) (fun _ => 0)) with
  | .halted s 0 =>
    if !s.world.reverted && s.world.returnData == wordToBytes32BE 1 then some true else none
  | .halted s 1 => if s.world.reverted then some false else none
  | _ => none

@[expose] def checkDemoCancunFlatMerkle384 : Bool :=
  let call := fun data => runCancunFlatMerkle384 demoCancunFlatMerkle384 data 250000
  let data := demoCancunFlatMerkle384Input
  call data == some true && call (data.set 191 19) == some false && call data.tail == some false

namespace CancunSteiner

private theorem read_size (i : Nat) : (readDigest i).length + 155 = 197 := rfl

private theorem join_size (l r : List UInt8) :
    (join l r).length + 155 = (l.length + 155) + (r.length + 155) := by
  have base : (join [] []).length = 155 := by decide +kernel
  rw [show join l r = l ++ r ++ join [] [] by
    simp only [join, List.nil_append, List.append_assoc], List.length_append, base,
    List.length_append]
  omega

theorem assemble_length (h : Nat) (indices : Array Nat) (body : List UInt8)
    (count : Nat) (root : Digest384)
    (hs : schedule h indices = ([(1,body)], count)) :
    (assemble count body root).length = 1684 + 197*count := by
  have hb : body.length + 155 = 197*count :=
    SteinerSchedule.compile_cost join readDigest (fun s => s.length + 155) 197
      read_size join_size h indices body count hs
  have hr : (checkRoot root).length = 122 := by rfl
  have hg : (revertZeroBytes).length = 9 := rfl
  have hp : (pushOffset (48*count)).length = 3 := rfl
  simp only [assemble, List.length_append, List.length_cons, List.length_nil, install_length, hr, hg, hp,
    nonpayableGuard_length]
  omega

end CancunSteiner

theorem encodeCancunFlatMerkle384_length (leaves : Array Digest384) (mp : SteinerMultiproof384) :
    (encodeCancunFlatMerkle384 leaves mp).length = 48 * (leaves.size + mp.auxHashes.size) := by
  suffices ∀ xs : List Digest384, (xs.flatMap fun d =>
      (CancunSteiner.six d).flatMap fun w => (pushLane w).tail).length = 48 * xs.length from by
    simpa only [encodeCancunFlatMerkle384, List.length_append, Array.length_toList] using
      this (leaves.toList ++ mp.auxHashes.toList)
  intro xs
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    have hc : ((CancunSteiner.six d).flatMap fun w => (pushLane w).tail).length = 48 := rfl
    rw [List.flatMap_cons, List.length_append, hc, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

open CancunSteiner in
/-- The compiled runtime contains the ordered read/compression schedule of
the single-pass verifier. Its exact calldata length check and comparison of
all 384 root bits are jointly equivalent to the digest-level predicate.
The statement concerns the generated composition of compression blocks.
The EVM execution checks in the external gate also test the individual blocks. -/
theorem compileCancunFlatMerkle384_schedule (root : Digest384)
    (leaves : Array Digest384) (mp : SteinerMultiproof384) (runtime : List UInt8)
    (compiled : compileCancunFlatMerkle384 mp.height mp.indices root = some runtime)
    (arity : leaves.size = mp.indices.size) :
    ∃ body count digest, runtime = assemble count body root ∧
      runtime.length = 1684 + 197*count ∧ runtime.length ≤ eip170MaxBytes ∧
      48*count < 65536 ∧
      SteinerSchedule.Generates join readDigest (leaves.toList ++ mp.auxHashes.toList) body digest ∧
      (verifySteiner384SinglePass defaultCompress384 root leaves mp = true ↔
        (encodeCancunFlatMerkle384 leaves mp).length = 48*count ∧ digest = root) := by
  unfold compileCancunFlatMerkle384 at compiled
  split at compiled
  case isFalse => cases compiled
  rename_i h
  obtain ⟨hh, ne, _, ord⟩ := h
  dsimp only at compiled
  split at compiled
  case isFalse => cases compiled
  split at compiled
  · rename_i body proj
    let count := (schedule mp.height mp.indices).2
    have hs : schedule mp.height mp.indices = ([(1,body)], count) := Prod.ext proj rfl
    split at compiled
    case isFalse => cases compiled
    rename_i size
    cases Option.some.inj compiled
    rw [checkEip170ByteLength, decide_eq_true_eq] at size
    obtain ⟨digest, hg, ok⟩ := SteinerSchedule.compile_sound join readDigest root
      leaves mp body count hs ne ord hh arity
    have len := assemble_length _ _ _ _ root hs
    refine ⟨body,count,digest,rfl,len,size,?_,hg,?_⟩
    · rw [eip170MaxBytes, len] at size
      omega
    · rw [ok, encodeCancunFlatMerkle384_length]
      exact and_congr (by omega) Iff.rfl
  · cases compiled


namespace CancunSteiner

/-- Nonzero transfers revert before reading any proof word, regardless of
the number or contents of the generated compression blocks. -/
theorem assemble_rejects_value (count : Nat) (body : List UInt8) (root : Digest384)
    (w : CancunWorld) (gas : Nat) (code : w.code = assemble count body root)
    (empty : w.stack = []) (paid : w.callvalue ≠ 0) (hg : 22 ≤ gas) :
    runCancunFuel 7 ⟨w,gas,0⟩ =
      .halted ⟨{w.rollback with stack := [], returnData := []},gas-22,7⟩ 1 := by
  simp only [assemble, List.append_assoc] at code
  exact run_nonpayable_revert w _ _ code empty paid hg

set_option maxRecDepth 4096 in
private theorem decodeCount (n : Nat) (tail : List UInt8) (h : n < 65536) :
    let c := nonpayableGuard ++ (pushOffset n ++ [0x36,0x14] ++ revertZeroBytes ++ tail)
    decodeCancunAt c 9 = .push 2 (BitVec.ofNat 256 n) ∧
    decodeCancunAt c 12 = .calldatasize ∧
    decodeCancunAt c 13 = .eq ∧
    decodeCancunAt c 14 = .pc ∧
    decodeCancunAt c 15 = .push 1 8 ∧
    decodeCancunAt c 17 = .add ∧
    decodeCancunAt c 18 = .jumpi ∧
    decodeCancunAt c 19 = .push 0 0 ∧
    decodeCancunAt c 20 = .push 0 0 ∧
    decodeCancunAt c 21 = .revert := by
  intro c
  have d : (UInt8.ofNat (n/256)).toNat * 256 + ((UInt8.ofNat n).toNat * 1 + 0) = n := by
    change ((n/256)%256)*256 + (n%256*1+0) = n
    rw [Nat.mod_eq_of_lt (show n/256 < 256 by omega), Nat.mul_one, Nat.add_zero, Nat.mul_comm]
    exact Nat.div_add_mod n 256
  have dec (pre post : List UInt8) := decodeCancunAt_append (nonpayableGuard ++ pushOffset n ++ pre) (post ++ tail) 0
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · refine (decodeCancunAt_append nonpayableGuard (pushOffset n ++ [0x36,0x14] ++ revertZeroBytes ++ tail) 0).trans ?_
    exact congrArg (fun k => CancunOp.push 2 (BitVec.ofNat 256 k)) d
  · exact dec [] [0x36,0x14,0x58,0x60,8,0x01,0x57,0x5f,0x5f,0xfd,0x5b]
  · exact dec [0x36] [0x14,0x58,0x60,8,0x01,0x57,0x5f,0x5f,0xfd,0x5b]
  · exact dec [0x36,0x14] [0x58,0x60,8,0x01,0x57,0x5f,0x5f,0xfd,0x5b]
  · exact dec [0x36,0x14,0x58] [0x60,8,0x01,0x57,0x5f,0x5f,0xfd,0x5b]
  · exact dec [0x36,0x14,0x58,0x60,8] [0x01,0x57,0x5f,0x5f,0xfd,0x5b]
  · exact dec [0x36,0x14,0x58,0x60,8,0x01] [0x57,0x5f,0x5f,0xfd,0x5b]
  · exact dec [0x36,0x14,0x58,0x60,8,0x01,0x57] [0x5f,0x5f,0xfd,0x5b]
  · exact dec [0x36,0x14,0x58,0x60,8,0x01,0x57,0x5f] [0x5f,0xfd,0x5b]
  · exact dec [0x36,0x14,0x58,0x60,8,0x01,0x57,0x5f,0x5f] [0xfd,0x5b]

private theorem count_fail (w : CancunWorld) (gas n : Nat)
    (a : decodeCancunAt w.code 9 = .push 2 (BitVec.ofNat 256 n))
    (b : decodeCancunAt w.code 12 = .calldatasize)
    (c : decodeCancunAt w.code 13 = .eq) (empty : w.stack = [])
    (wrong : evmEq (BitVec.ofNat 256 w.calldata.length) (BitVec.ofNat 256 n) = 0)
    (hg : 8 ≤ gas) :
    runCancunFuel 3 ⟨w,gas,9⟩ = .next ⟨{ w with stack := [0] }, gas-8, 14⟩ := by
  rw [runCancunFuel, jauneCancunStep_push _ 2 _ a
    (by change w.stack.length < 1024; rw [empty]; decide)
    (by change 3 ≤ gas; omega)]
  change runCancunFuel 2 ⟨{w with stack := BitVec.ofNat 256 n :: w.stack},gas-3,12⟩ = _
  simp only [runCancunFuel, jauneCancunStep, b,c, cancunApplyOp, empty,
    gasBase, gasVeryLow, List.length_cons, List.length_nil, maxStackDepth,
    Nat.reduceLT, Nat.reduceAdd, Nat.sub_sub, decide_true, ↓reduceIte, wrong,
    decide_eq_true (show 2 ≤ gas-3 by omega), decide_eq_true (show 3 ≤ gas-5 by omega)]

private theorem count_pc (w : CancunWorld) (gas : Nat)
    (d : decodeCancunAt w.code 14 = .pc) (hg : 2 ≤ gas) : jauneCancunStep ⟨{w with stack := [0]},gas,14⟩ =
      .next ⟨{w with stack := [14,0]},gas-2,15⟩ := by
    simp only [jauneCancunStep, d, cancunApplyOp, gasBase, List.length_cons, List.length_nil,
      maxStackDepth, Nat.reduceLT, Nat.reduceAdd, decide_true, ↓reduceIte,
      decide_eq_true hg]
    rfl

private theorem fallthrough (w : CancunWorld) (gas : Nat)
    (d : decodeCancunAt w.code 14 = .pc) (e : decodeCancunAt w.code 15 = .push 1 8)
    (f : decodeCancunAt w.code 17 = .add) (g : decodeCancunAt w.code 18 = .jumpi)
    (hg : 18 ≤ gas) :
    runCancunFuel 4 ⟨{ w with stack := [0] },gas,14⟩ =
      .next ⟨{ w with stack := [] },gas-18,19⟩ := by
  have pc := count_pc w gas d (by omega)
  have push := jauneCancunStep_push ⟨{w with stack := [14,0]},gas-2,15⟩ 1 8 e
    (by change 2 < 1024; decide) (by change 3 ≤ gas-2; omega)
  rw [runCancunFuel, pc]
  change runCancunFuel 3 ⟨{w with stack := [14,0]},gas-2,15⟩ = _
  rw [runCancunFuel, push]
  change runCancunFuel 2 ⟨{w with stack := [8,14,0]},gas-2-3,17⟩ = _
  simp only [runCancunFuel, jauneCancunStep, f,g, cancunApplyOp,
    gasVeryLow, gasHigh, Nat.reduceAdd, Nat.sub_sub, ↓reduceIte,
    show ((0 : EvmWord) == 0#256) = true by rfl,
    decide_eq_true (show 3 ≤ gas-5 by omega), decide_eq_true (show 10 ≤ gas-8 by omega)]

private theorem reject (w : CancunWorld) (gas : Nat)
    (h : decodeCancunAt w.code 19 = .push 0 0) (i : decodeCancunAt w.code 20 = .push 0 0)
    (j : decodeCancunAt w.code 21 = .revert) (hg : 4 ≤ gas) :
    runCancunFuel 3 ⟨{ w with stack := [] },gas,19⟩ =
      .halted ⟨{w.rollback with stack := [], returnData := []},gas-4,21⟩ 1 := by
  have hm : memoryExpansionCost w.mem.activeSize 0 0 = 0 := by
    simp [memoryExpansionCost, memorySizeAfterAccess]
  simp only [runCancunFuel, jauneCancunStep, h,i,j, cancunApplyOp,
    gasBase, BEq.rfl, List.length_cons, List.length_nil, maxStackDepth, Nat.reduceLT,
    Nat.reduceAdd, Nat.sub_sub, decide_true, ↓reduceIte, show (0 : EvmWord).toNat = 0 by rfl,
    hm, Nat.zero_le, Nat.sub_zero, decide_eq_true (show 2 ≤ gas by omega),
    decide_eq_true (show 2 ≤ gas-2 by omega)]
  rfl

set_option maxRecDepth 4096 in
/-- Malformed calldata reverts before the shared permutation is installed.
No frame memory, persistent or transient storage has been written. -/
theorem assemble_rejects_length (count : Nat) (body : List UInt8) (root : Digest384)
    (w : CancunWorld) (gas : Nat) (code : w.code = assemble count body root)
    (empty : w.stack = []) (free : w.callvalue = 0) (hg : 49 ≤ gas)
    (hc : 48*count < 65536) (hcd : w.calldata.length < 2^256)
    (wrong : w.calldata.length ≠ 48*count) :
    runCancunFuel 15 ⟨w,gas,0⟩ =
      .halted ⟨{w.rollback with stack := [], returnData := []},gas-49,21⟩ 1 := by
  let tail := install ++ body ++ checkRoot root
  have dec := decodeCount (48*count) tail hc
  have hc' : w.code = nonpayableGuard ++
      (pushOffset (48*count) ++ [0x36,0x14] ++ revertZeroBytes ++ tail) := by
    simp only [code, assemble, tail, List.append_assoc]
  dsimp only at dec
  rw [← hc'] at dec
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := dec
  have neq : evmEq (BitVec.ofNat 256 w.calldata.length) (BitVec.ofNat 256 (48*count)) = 0 := by
    have nt : BitVec.ofNat 256 w.calldata.length ≠ BitVec.ofNat 256 (48*count) := by
      intro he
      apply wrong
      have h := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcd,
        Nat.mod_eq_of_lt (show 48*count < 2^256 by omega)] at h
      exact h
    rw [evmEq, beq_eq_false_iff_ne.mpr nt]; rfl
  rw [runCancunFuel_add 5 10 _ _ (run_nonpayable_zero w _ gas hc' empty free (by omega))]
  rw [runCancunFuel_add 3 7 _ _ (count_fail w (gas-19) _ a b c empty neq (by omega)),
    runCancunFuel_add 4 3 _ _ (fallthrough w (gas-19-8) d e f g (by omega)),
    reject w (gas-19-8-18) h i j (by omega)]
  simp only [Nat.sub_sub]

end CancunSteiner

end Aurora.Target.ChainPackage
end
