module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax
public import Aurora.Mounts.JauneEvmMount
public import Aurora.Proof.FoldCore
public import Aurora.Target.TwoStratumReceiver

/-!
# `Aurora.Target.JauneEvmEmit` — Verified `Jaune` Cancun & EIP-8288 Draft EVM Verifier Emitter

The EvmOp proofs concern straight-line symbolic execution and static instruction
cost. The executable verdict comes from the mounted byte decoder and gas meter.
This module covers Ethereum Cancun and the EIP-8288 draft (`MULFIELD 0x1f`) EVM semantics, exact bytecode
sizing (EIP-170 `< 24,576` bytes), and both EVM verification architectures over `TwoStratumProg`:

1. **`Jaune` EVM Machine, Bytecode Sizer, & EIP-170 Guard (`EvmOp`, `emitEvmBytes`, `emitEvmBytes_length_eq`, `checkEip170Fits`)**:
   Deterministic stack, linear memory, calldata, gas meter, and revert semantics covering
   `PUSH32`, `DUP1`, `SWAP1`, `POP`, `ADD`, `SUB`, `MUL`, `ADDMOD`, `MULMOD` (8 gas), `ISZERO`,
   `AND`, `XOR`, `CALLDATALOAD`, `MLOAD`, `MSTORE`, `KECCAK256` (`30 + 6 * words` gas),
   `MULFIELD` (`0x1f`, 8 gas under EIP-8288 draft vs. 180 gas emulated on Cancun), `revertZero`,
   and `STOP`.

2. **Cancun `< 1.38M`-Gas Split Bridge (`p251`, `compileVProgP251Evm`, `compileVProgP251Evm_sound`)**:
   Defines the 251-bit prime $p_{251} = 2^{251} - 9 < 2^{256}$ (fitting one EVM word for 8-gas
   `ADDMOD`/`MULMOD` while clearing $> 128$-bit security under $t \cdot \varepsilon$ at $t = 2^{64}$).
   Lowers `VOp Nat` (mod $p_{251}$) to straight-line `CALLDATALOAD`/`MLOAD`/`ADDMOD`/`MULMOD`/
   `MSTORE` bytecode with **zero extra PCS commitments** when all inputs are `.authenticatedInput`
   calldata, proving exact mod-$p_{251}$ soundness and a closed-form linear gas bound.

3. **EIP-8288 Draft `MULFIELD (0x1f)` `GF2_192` Lowering (`compileGF192VProgEip8288`, `eip8288_mulfield_gas_drop`)**:
   Packs `Aurora.Core.Syntax.GF2_192` faithfully into 192-bit EVM words, proves exact semantic
   refinement against `evalVProg GF2_192.ringModel`, proves the exact `172` gas/mul savings
   (`180 → 8` gas/mul) landing inside the `32,000–63,000` gas target envelope, and binds
   crypto-agile `akitaWhiteout` / `whirLiftWhir` / `binPcsCwyz26` commitment headers.
-/

public section

namespace Aurora.Target.JauneEvm

open Aurora.Core.Syntax
open Aurora.Proof.FoldCore
open Aurora.Target.Receiver

/-! ## 1. `p251` Field Prime & `GF2_192 ↔ Nat` Exact Word Packing -/

/-- 256-bit EVM word modulus $2^{256}$. -/
@[expose] def evmWordMod : Nat := 2 ^ 256

/-- 251-bit prime $p_{251} = 2^{251} - 9$, fitting inside one 256-bit EVM word for 8-gas
`ADDMOD`/`MULMOD` while preserving $> 128$-bit soundness under $t \cdot \varepsilon$ at $t = 2^{64}$. -/
@[expose] def p251 : Nat := Aurora.Mounts.JauneEvmMount.p251

theorem p251_bounds : 0 < p251 ∧ p251 < evmWordMod := by
  exact ⟨Nat.lt_trans (by decide : 0 < 1) Aurora.Mounts.JauneEvmMount.p251_gt_one,
    Aurora.Mounts.JauneEvmMount.p251_lt_word⟩

/-- Pack `GF2_192` `(c0, c1, c2)` into one 192-bit EVM word `c0 + c1 * 2^64 + c2 * 2^128`. -/
@[expose] def packGF192 (x : GF2_192) : Nat :=
  x.c0.val.toNat + x.c1.val.toNat * (2 ^ 64) + x.c2.val.toNat * (2 ^ 128)

/-- Unpack the low 192 bits of an EVM word into `GF2_192`. -/
@[expose] def unpackGF192 (n : Nat) : GF2_192 :=
  { c0 := ⟨BitVec.ofNat 64 n⟩
    c1 := ⟨BitVec.ofNat 64 (n / (2 ^ 64))⟩
    c2 := ⟨BitVec.ofNat 64 (n / (2 ^ 128))⟩ }

theorem packGF192_lt_word (x : GF2_192) : packGF192 x < evmWordMod := by
  unfold packGF192 evmWordMod
  have h0 : x.c0.val.toNat < 2 ^ 64 := x.c0.val.isLt
  have h1 : x.c1.val.toNat < 2 ^ 64 := x.c1.val.isLt
  have h2 : x.c2.val.toNat < 2 ^ 64 := x.c2.val.isLt
  omega

theorem unpackGF192_packGF192 (x : GF2_192) : unpackGF192 (packGF192 x) = x := by
  cases x with | mk c0 c1 c2 =>
  cases c0 with | mk v0 =>
  cases c1 with | mk v1 =>
  cases c2 with | mk v2 =>
  unfold unpackGF192 packGF192
  have h0 : v0.toNat < 2 ^ 64 := v0.isLt
  have h1 : v1.toNat < 2 ^ 64 := v1.isLt
  have h2 : v2.toNat < 2 ^ 64 := v2.isLt
  have e0 : (v0.toNat + v1.toNat * 2 ^ 64 + v2.toNat * 2 ^ 128) % 2 ^ 64 = v0.toNat := by omega
  have e1 : ((v0.toNat + v1.toNat * 2 ^ 64 + v2.toNat * 2 ^ 128) / 2 ^ 64) % 2 ^ 64 = v1.toNat := by omega
  have e2 : ((v0.toNat + v1.toNat * 2 ^ 64 + v2.toNat * 2 ^ 128) / 2 ^ 128) % 2 ^ 64 = v2.toNat := by omega
  simp only [GF2_192.mk.injEq, GF2_64.mk.injEq]
  refine ⟨BitVec.eq_of_toNat_eq (by simpa [BitVec.toNat_ofNat] using e0),
          BitVec.eq_of_toNat_eq (by simpa [BitVec.toNat_ofNat] using e1),
          BitVec.eq_of_toNat_eq (by simpa [BitVec.toNat_ofNat] using e2)⟩

private theorem nat_testBit_add_mul_pow (a b m k : Nat) (ha : a < 2 ^ m) :
    (a + 2 ^ m * b).testBit k = if k < m then a.testBit k else b.testBit (k - m) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hk : k < m
  · simp only [hk, ↓reduceIte]
    have hPowPos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hSplit : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hk)]
    have hDiv : (a + 2 ^ m * b) / 2 ^ k = a / 2 ^ k + 2 ^ (m - k) * b := by
      rw [hSplit, Nat.mul_assoc, Nat.add_mul_div_left _ _ hPowPos]
    have hEven : 2 ∣ 2 ^ (m - k) := by
      have hSub : m - k = (m - k - 1) + 1 := by omega
      rw [hSub, Nat.pow_succ]
      exact ⟨2 ^ (m - k - 1), Nat.mul_comm _ 2⟩
    rcases hEven with ⟨q, hq⟩
    rw [hDiv, hq, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  · simp only [hk, ↓reduceIte]
    have hPowPos : 0 < 2 ^ m := Nat.pow_pos (by decide)
    have hSplit : 2 ^ k = 2 ^ m * 2 ^ (k - m) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_not_lt hk)]
    have hDivM : (a + 2 ^ m * b) / 2 ^ m = b := by
      rw [Nat.add_mul_div_left _ _ hPowPos, Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hSplit, ← Nat.div_div_eq_div_mul, hDivM]

private theorem testBit_pack3 (a0 a1 a2 k : Nat)
    (h0 : a0 < 2 ^ 64) (h1 : a1 < 2 ^ 64) :
    (a0 + a1 * 2 ^ 64 + a2 * 2 ^ 128).testBit k =
      if k < 64 then a0.testBit k
      else if k < 128 then a1.testBit (k - 64)
      else a2.testBit (k - 128) := by
  have hSplit1 : a0 + a1 * 2 ^ 64 + a2 * 2 ^ 128 =
      a0 + 2 ^ 64 * (a1 + 2 ^ 64 * a2) := by omega
  rw [hSplit1, nat_testBit_add_mul_pow a0 (a1 + 2 ^ 64 * a2) 64 k h0]
  by_cases hk1 : k < 64
  · simp [hk1]
  · simp only [hk1, ↓reduceIte]
    rw [nat_testBit_add_mul_pow a1 a2 64 (k - 64) h1]
    by_cases hk2 : k < 128
    · have hkSub : k - 64 < 64 := by omega
      simp [hk2, hkSub]
    · have hkSub : ¬ (k - 64 < 64) := by omega
      have hSubEq : k - 64 - 64 = k - 128 := by omega
      simp [hk2, hkSub, hSubEq]

theorem packGF192_add (a b : GF2_192) :
    packGF192 (GF2_192.add a b) = packGF192 a ^^^ packGF192 b := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  unfold packGF192 GF2_192.add GF2_64.add
  dsimp only
  rw [testBit_pack3 _ _ _ k (a.c0.val ^^^ b.c0.val).isLt (a.c1.val ^^^ b.c1.val).isLt,
      testBit_pack3 _ _ _ k a.c0.val.isLt a.c1.val.isLt,
      testBit_pack3 _ _ _ k b.c0.val.isLt b.c1.val.isLt]
  by_cases h1 : k < 64
  · simp [h1, BitVec.toNat_xor, Nat.testBit_xor]
  · by_cases h2 : k < 128
    · simp [h1, h2, BitVec.toNat_xor, Nat.testBit_xor]
    · simp [h1, h2, BitVec.toNat_xor, Nat.testBit_xor]

private theorem packGF192_zero : packGF192 GF2_192.zero = 0 := by
  simp [packGF192, GF2_192.zero, GF2_64.zero]

theorem packGF192_zero_iff (a : GF2_192) : packGF192 a = 0 ↔ a = GF2_192.zero := by
  constructor
  · intro h
    have hUnp := congrArg unpackGF192 h
    rw [unpackGF192_packGF192] at hUnp
    simpa [unpackGF192, GF2_192.zero, GF2_64.zero] using hUnp
  · intro h
    subst h
    exact packGF192_zero

/-! ## 2. `Jaune` Cancun + EIP-8288 Draft EVM ISA, Exact Bytecode Sizer, & Semantics -/

/-- `Jaune` EVM opcode subset supporting both Cancun `p251` split-bridge verifiers and
EIP-8288 draft `MULFIELD (0x1f)` binary-tower verifiers. -/
inductive EvmOp where
  | push32        (val : Nat)
  | dup1
  | swap1
  | pop
  | add
  | sub
  | mul
  | addmod
  | mulmod
  | iszero
  | andOp
  | xorOp
  | calldataload
  | calldatasize
  | lt
  | ret
  | mload
  | mstore
  | keccak256     (words : Nat)
  | mulfieldGf192
  | revertZero
  | stop
  deriving DecidableEq, Repr, Inhabited

/-- Encode a `Nat` as a big-endian 32-byte `PUSH32` immediate payload. -/
@[expose] def natTo32BytesBE (v : Nat) : List UInt8 :=
  Aurora.Mounts.JauneEvmMount.wordToBytes32BE (BitVec.ofNat 256 v)

/-- A guard consumes the condition produced by ISZERO. Its PC-relative
success target is the JUMPDEST eight bytes after PC, independent of placement.
Failure falls through to PUSH0 PUSH0 REVERT with an empty return buffer. -/
@[expose] def emitEvmOpBytes : EvmOp → List UInt8
  | .push32 v      => 0x7f :: natTo32BytesBE v
  | .dup1          => [0x80]
  | .swap1         => [0x90]
  | .pop           => [0x50]
  | .add           => [0x01]
  | .sub           => [0x03]
  | .mul           => [0x02]
  | .addmod        => [0x08]
  | .mulmod        => [0x09]
  | .iszero        => [0x15]
  | .andOp         => [0x16]
  | .xorOp         => [0x18]
  | .calldataload  => [0x35]
  | .calldatasize  => [0x36]
  | .lt            => [0x10]
  | .ret           => [0xf3]
  | .mload         => [0x51]
  | .mstore        => [0x52]
  | .keccak256 _   => [0x20]
  | .mulfieldGf192 => [0x1f]
  | .revertZero    => [0x58, 0x60, 0x08, 0x01, 0x57, 0x5f, 0x5f, 0xfd, 0x5b]
  | .stop          => [0x00]

/-- Symbolic byte length of one `EvmOp`. -/
@[expose] def evmOpByteLen : EvmOp → Nat
  | .push32 _   => 33
  | .revertZero => 9
  | _           => 1

/-- Emit raw EVM bytecode bytes for a sequence of `EvmOp`s. -/
@[expose] def emitEvmBytes : List EvmOp → List UInt8
  | [] => []
  | op :: rest => emitEvmOpBytes op ++ emitEvmBytes rest

/-- Closed-form symbolic byte length of an `EvmOp` sequence. -/
@[expose] def evmByteLen : List EvmOp → Nat
  | [] => 0
  | op :: rest => evmOpByteLen op + evmByteLen rest

private theorem emitEvmOpBytes_length (op : EvmOp) :
    (emitEvmOpBytes op).length = evmOpByteLen op := by
  cases op <;> simp [emitEvmOpBytes, evmOpByteLen, natTo32BytesBE, Aurora.Mounts.JauneEvmMount.wordToBytes32BE]

/-- **Exact Symbolic EVM Bytecode Size Law (`emitEvmBytes_length_eq`):**
Proves `(emitEvmBytes ops).length = evmByteLen ops` symbolically without materializing payloads. -/
theorem emitEvmBytes_length_eq : (ops : List EvmOp) →
    (emitEvmBytes ops).length = evmByteLen ops
  | [] => rfl
  | op :: rest => by
    simp only [emitEvmBytes, evmByteLen, List.length_append, emitEvmOpBytes_length,
      emitEvmBytes_length_eq rest]

/-- EIP-170 contract bytecode size ceiling (`< 24,576` bytes). -/
@[expose] def eip170MaxBytes : Nat := 24576

/-- Symbolic EIP-170 deployment-size checker (`evmByteLen ops < 24576`). -/
@[expose] def checkEip170Fits (ops : List EvmOp) : Bool :=
  decide (evmByteLen ops < eip170MaxBytes)

theorem checkEip170Fits_iff (ops : List EvmOp) :
    checkEip170Fits ops = true ↔ (emitEvmBytes ops).length < eip170MaxBytes := by
  rw [emitEvmBytes_length_eq]
  simp [checkEip170Fits]

/-- Gas cost of one `EvmOp` parameterized by `eip8288Enabled`:
`mulfieldGf192` costs `8` gas under EIP-8288 draft (`CostModel.Eip8288Draft`) vs. `180` gas
emulated on Cancun (`CostModel.CancunEvm`); `keccak256 w` costs `30 + 6 * w` gas. -/
@[expose] def evmOpGas (eip8288Enabled : Bool) : EvmOp → Nat
  | .push32 _      => 3
  | .dup1          => 3
  | .swap1         => 3
  | .pop           => 2
  | .add           => 3
  | .sub           => 3
  | .mul           => 5
  | .addmod        => 8
  | .mulmod        => 8
  | .iszero        => 3
  | .andOp         => 3
  | .xorOp         => 3
  | .calldataload  => 3
  | .calldatasize  => 2
  | .lt            => 3
  | .ret           => 0
  | .mload         => 3
  | .mstore        => 3
  | .keccak256 w   => 30 + 6 * w
  | .mulfieldGf192 => if eip8288Enabled then 8 else 180
  | .revertZero    => 19 -- successful PC, PUSH1, ADD, JUMPI, JUMPDEST
  | .stop          => 0

/-- Deterministic EVM execution state. -/
structure EvmState where
  stack    : List Nat
  mem      : Nat → Nat
  calldata : Nat → Nat
  calldataSize : Nat := 0
  gasUsed  : Nat
  reverted : Bool
  halted   : Bool

@[expose] def evmMemSet (mem : Nat → Nat) (addr val : Nat) : Nat → Nat :=
  fun a => if a == addr then val else mem a

/-- Total deterministic single-opcode EVM transition. -/
@[expose] def stepEvmOp (eip8288Enabled : Bool) (st : EvmState) (op : EvmOp) : EvmState :=
  if st.halted then st
  else
    let g := st.gasUsed + evmOpGas eip8288Enabled op
    match op with
    | .push32 v =>
      { st with stack := (v % evmWordMod) :: st.stack, gasUsed := g }
    | .dup1 =>
      match st.stack with
      | a :: rest => { st with stack := a :: a :: rest, gasUsed := g }
      | [] => { st with reverted := true, halted := true, gasUsed := g }
    | .swap1 =>
      match st.stack with
      | a :: b :: rest => { st with stack := b :: a :: rest, gasUsed := g }
      | _ => { st with reverted := true, halted := true, gasUsed := g }
    | .pop =>
      match st.stack with
      | _ :: rest => { st with stack := rest, gasUsed := g }
      | [] => { st with reverted := true, halted := true, gasUsed := g }
    | .add =>
      match st.stack with
      | a :: b :: rest => { st with stack := ((a + b) % evmWordMod) :: rest, gasUsed := g }
      | _ => { st with reverted := true, halted := true, gasUsed := g }
    | .sub =>
      match st.stack with
      | a :: b :: rest =>
        let r := (a + evmWordMod - (b % evmWordMod)) % evmWordMod
        { st with stack := r :: rest, gasUsed := g }
      | _ => { st with reverted := true, halted := true, gasUsed := g }
    | .mul =>
      match st.stack with
      | a :: b :: rest => { st with stack := ((a * b) % evmWordMod) :: rest, gasUsed := g }
      | _ => { st with reverted := true, halted := true, gasUsed := g }
    | .addmod =>
      match st.stack with
      | a :: b :: m :: rest =>
        let r := if m == 0 then 0 else (a + b) % m
        { st with stack := r :: rest, gasUsed := g }
      | _ => { st with reverted := true, halted := true, gasUsed := g }
    | .mulmod =>
      match st.stack with
      | a :: b :: m :: rest =>
        let r := if m == 0 then 0 else (a * b) % m
        { st with stack := r :: rest, gasUsed := g }
      | _ => { st with reverted := true, halted := true, gasUsed := g }
    | .iszero =>
      match st.stack with
      | a :: rest => { st with stack := (if a == 0 then 1 else 0) :: rest, gasUsed := g }
      | [] => { st with reverted := true, halted := true, gasUsed := g }
    | .andOp =>
      match st.stack with
      | a :: b :: rest => { st with stack := (a &&& b) :: rest, gasUsed := g }
      | _ => { st with reverted := true, halted := true, gasUsed := g }
    | .xorOp =>
      match st.stack with
      | a :: b :: rest => { st with stack := (a ^^^ b) :: rest, gasUsed := g }
      | _ => { st with reverted := true, halted := true, gasUsed := g }
    | .calldatasize =>
      { st with stack := st.calldataSize :: st.stack, gasUsed := g }
    | .lt =>
      match st.stack with
      | a :: b :: rest => { st with stack := (if a < b then 1 else 0) :: rest, gasUsed := g }
      | _ => { st with reverted := true, halted := true, gasUsed := g }
    | .ret =>
      match st.stack with
      | _ :: _ :: rest => { st with stack := rest, halted := true, gasUsed := g }
      | _ => { st with reverted := true, halted := true, gasUsed := g }
    | .calldataload =>
      match st.stack with
      | off :: rest => { st with stack := (st.calldata off % evmWordMod) :: rest, gasUsed := g }
      | [] => { st with reverted := true, halted := true, gasUsed := g }
    | .mload =>
      match st.stack with
      | off :: rest => { st with stack := (st.mem off % evmWordMod) :: rest, gasUsed := g }
      | [] => { st with reverted := true, halted := true, gasUsed := g }
    | .mstore =>
      match st.stack with
      | off :: val :: rest =>
        { st with stack := rest, mem := evmMemSet st.mem off (val % evmWordMod), gasUsed := g }
      | _ => { st with reverted := true, halted := true, gasUsed := g }
    | .keccak256 _ =>
      match st.stack with
      | off :: sz :: rest =>
        let bytes := (List.range sz).map fun i =>
          let pos := off + i
          Aurora.Mounts.JauneEvmMount.wordByteBE
            (BitVec.ofNat 256 (st.mem (pos / 32 * 32))) (pos % 32)
        let digest := Aurora.Mounts.JauneEvmMount.evmKeccakBytes (ByteArray.mk bytes.toArray)
        { st with stack := digest.toNat :: rest, gasUsed := g }
      | _ => { st with reverted := true, halted := true, gasUsed := g }
    | .mulfieldGf192 =>
      match st.stack with
      | a :: b :: rest =>
        let prod := packGF192 (GF2_192.mul (unpackGF192 a) (unpackGF192 b))
        { st with stack := prod :: rest, gasUsed := g }
      | _ => { st with reverted := true, halted := true, gasUsed := g }
    | .revertZero =>
      match st.stack with
      | cond :: rest =>
        { st with stack := rest, reverted := st.reverted || (cond == 0), gasUsed := g }
      | [] => { st with reverted := true, halted := true, gasUsed := g }
    | .stop =>
      { st with halted := true, gasUsed := g }

/-- Execute a straight-line sequence of `EvmOp`s sequentially. -/
@[expose] def execEvmOps (eip8288Enabled : Bool) (st : EvmState) (ops : List EvmOp) : EvmState :=
  ops.foldl (stepEvmOp eip8288Enabled) st

private theorem execEvmOps_append (eip : Bool) (st : EvmState) (a b : List EvmOp) :
    execEvmOps eip st (a ++ b) = execEvmOps eip (execEvmOps eip st a) b := by
  unfold execEvmOps
  exact List.foldl_append

/-! ## 3. Architecture (a): Cancun `< 1.38M`-Gas Commitment-Free `p251` Split Bridge -/

/-- Total tape lookup mod $p_{251}$ with `0` fallback. -/
@[expose] def p251TapeGet (tape : List Nat) (idx : Nat) : Nat :=
  match tape[idx]? with
  | some v => v % p251
  | none   => 0

/-- Straight-line `VOp Nat` evaluation modulo $p_{251} = 2^{251} - 9$. -/
@[expose] def evalVOpModP251 (inputs : List Nat) (st : List Nat × Bool) (op : VOp Nat) :
    List Nat × Bool :=
  let (tape, ok) := st
  match op with
  | .loadConst c   => (tape ++ [c % p251], ok)
  | .loadInput i   => (tape ++ [p251TapeGet inputs i], ok)
  | .addWires i j  => (tape ++ [(p251TapeGet tape i + p251TapeGet tape j) % p251], ok)
  | .subWires i j  => (tape ++ [(p251TapeGet tape i + (p251 - p251TapeGet tape j)) % p251], ok)
  | .mulWires i j  => (tape ++ [(p251TapeGet tape i * p251TapeGet tape j) % p251], ok)
  | .negWire i     => (tape ++ [(p251 - p251TapeGet tape i) % p251], ok)
  | .scaleWire k i => (tape ++ [((k % p251) * p251TapeGet tape i) % p251], ok)
  | .assertZero i  => (tape, ok && decide (p251TapeGet tape i = 0))

/-- Evaluate a `VOp Nat` verifier kernel modulo $p_{251}$. -/
@[expose] def evalVProgModP251 (inputs : List Nat) (prog : List (VOp Nat)) : List Nat × Bool :=
  prog.foldl (evalVOpModP251 inputs) ([], true)

/-- Lower one `VOp Nat` (mod $p_{251}$) at wire slot `dst` to straight-line Cancun EVM ops
using `CALLDATALOAD` (for `.authenticatedInput`), `MLOAD`, 8-gas `ADDMOD`/`MULMOD`, and `MSTORE`. -/
@[expose] def compileVOpP251Evm (dst : Nat) (op : VOp Nat) : List EvmOp :=
  let dstOff := 32 * dst
  match op with
  | .loadConst c =>
    [ .push32 (c % p251), .push32 dstOff, .mstore ]
  | .loadInput i =>
    [ .push32 p251, .push32 0, .push32 (32 * i), .calldataload, .addmod, .push32 dstOff, .mstore ]
  | .addWires i j =>
    [ .push32 p251, .push32 (32 * j), .mload, .push32 (32 * i), .mload, .addmod, .push32 dstOff, .mstore ]
  | .subWires i j =>
    [ .push32 p251, .push32 (32 * j), .mload, .push32 p251, .sub, .push32 (32 * i), .mload, .addmod,
      .push32 dstOff, .mstore ]
  | .mulWires i j =>
    [ .push32 p251, .push32 (32 * j), .mload, .push32 (32 * i), .mload, .mulmod, .push32 dstOff, .mstore ]
  | .negWire i =>
    [ .push32 p251, .push32 0, .push32 (32 * i), .mload, .push32 p251, .sub, .addmod, .push32 dstOff, .mstore ]
  | .scaleWire k i =>
    [ .push32 p251, .push32 (32 * i), .mload, .push32 (k % p251), .mulmod, .push32 dstOff, .mstore ]
  | .assertZero i =>
    [ .push32 (32 * i), .mload, .iszero, .revertZero ]

@[expose] def evmNextWire {α : Type} (dst : Nat) (op : VOp α) : Nat :=
  match op with
  | .assertZero _ => dst
  | _ => dst + 1

@[expose] def compileVProgP251Body : Nat → List (VOp Nat) → List EvmOp
  | _, [] => []
  | dst, op :: rest =>
    compileVOpP251Evm dst op ++ compileVProgP251Body (evmNextWire dst op) rest

/-- Complete Cancun EVM verifier bytecode for a `VOp Nat` kernel modulo $p_{251}$. -/
@[expose] def compileVProgP251Evm (prog : List (VOp Nat)) : List EvmOp :=
  compileVProgP251Body 0 prog

/-- Initial Cancun EVM state with authenticated inputs placed in calldata (`32 * i`). -/
@[expose] def initEvmStateFromInputs (inputs : List Nat) : EvmState where
  stack := []
  mem := fun _ => 0
  calldataSize := 32 * inputs.length
  calldata := fun off =>
    if off % 32 == 0 then
      match inputs[off / 32]? with
      | some v => v % p251
      | none   => 0
    else 0
  gasUsed := 0
  reverted := false
  halted := false

private theorem p251_ne_zero : (p251 == 0) = false :=
  beq_eq_false_iff_ne.mpr (Nat.ne_of_gt p251_bounds.1)

private theorem mod_p251_lt_word (x : Nat) : x % p251 < evmWordMod := by
  have hB := p251_bounds
  have h1 : x % p251 < p251 := Nat.mod_lt x hB.1
  omega

private theorem p251TapeGet_lt_p251 (tape : List Nat) (i : Nat) : p251TapeGet tape i < p251 := by
  unfold p251TapeGet
  have hPos := p251_bounds.1
  cases tape[i]? with
  | none => exact hPos
  | some v => exact Nat.mod_lt v hPos

private theorem p251TapeGet_lt_word (tape : List Nat) (i : Nat) : p251TapeGet tape i < evmWordMod := by
  have h1 := p251TapeGet_lt_p251 tape i
  have h2 := p251_bounds.2
  omega

private theorem p251_sub_mod_word (v : Nat) (hv : v < p251) :
    (p251 + evmWordMod - v) % evmWordMod = p251 - v := by
  have hB := p251_bounds
  have hEq : p251 + evmWordMod - v = (p251 - v) + evmWordMod := by omega
  rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem p251TapeGet_append_single (tape : List Nat) (v : Nat) (k : Nat) :
    p251TapeGet (tape ++ [v]) k =
      if k == tape.length then v % p251 else p251TapeGet tape k := by
  unfold p251TapeGet
  by_cases hEq : k = tape.length
  · subst hEq; simp
  · have hBeq : (k == tape.length) = false := beq_eq_false_iff_ne.mpr hEq
    rw [hBeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hLt : k < tape.length
    · rw [List.getElem?_append_left hLt]
    · have h1 : (tape ++ [v])[k]? = none := by
        apply List.getElem?_eq_none
        simp only [List.length_append, List.length_singleton]
        omega
      have h2 : tape[k]? = none := List.getElem?_eq_none (by omega)
      rw [h1, h2]

private def evmP251Inv (inputs : List Nat) (tape : List Nat) (ok : Bool) (st : EvmState) : Prop :=
  st.halted = false ∧
  st.stack = [] ∧
  st.reverted = !ok ∧
  (∀ i, st.calldata (32 * i) = p251TapeGet inputs i) ∧
  (∀ k, st.mem (32 * k) = p251TapeGet tape k)

/-- Valid memory address bound ensuring `32 * k < 2^256` (holds for all practical circuits). -/
@[expose] def EvmP251AddrBound (k : Nat) : Prop :=
  32 * k < evmWordMod

@[expose] def EvmVOpAddrOk (op : VOp Nat) : Prop :=
  match op with
  | .loadConst _   => True
  | .loadInput i   => EvmP251AddrBound i
  | .addWires i j  => EvmP251AddrBound i ∧ EvmP251AddrBound j
  | .subWires i j  => EvmP251AddrBound i ∧ EvmP251AddrBound j
  | .mulWires i j  => EvmP251AddrBound i ∧ EvmP251AddrBound j
  | .negWire i     => EvmP251AddrBound i
  | .scaleWire _ i => EvmP251AddrBound i
  | .assertZero i  => EvmP251AddrBound i

@[expose] def EvmP251ProgValid (prog : List (VOp Nat)) : Prop :=
  EvmP251AddrBound prog.length ∧ ∀ op ∈ prog, EvmVOpAddrOk op

private theorem evmMemSet_p251_inv (mem : Nat → Nat) (tape : List Nat) (v : Nat)
    (hv : v < p251)
    (hMem : ∀ k, mem (32 * k) = p251TapeGet tape k) :
    ∀ k, evmMemSet mem (32 * tape.length) v (32 * k) = p251TapeGet (tape ++ [v]) k := by
  intro k
  rw [p251TapeGet_append_single]
  unfold evmMemSet
  by_cases hEq : k = tape.length
  · subst hEq
    simp [Nat.mod_eq_of_lt hv]
  · have hNe1 : (32 * k == 32 * tape.length) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hNe2 : (k == tape.length) = false := beq_eq_false_iff_ne.mpr hEq
    rw [hNe1, hNe2]
    exact hMem k

private theorem exec_single_p251 (eip : Bool) (inputs tape : List Nat) (ok : Bool)
    (op : VOp Nat) (st : EvmState)
    (hInv : evmP251Inv inputs tape ok st)
    (hAddr : EvmVOpAddrOk op)
    (hDst : EvmP251AddrBound tape.length) :
    let st' := execEvmOps eip st (compileVOpP251Evm tape.length op)
    let (tape', ok') := evalVOpModP251 inputs (tape, ok) op
    evmP251Inv inputs tape' ok' st' ∧ st'.gasUsed ≤ st.gasUsed + 38 := by
  rcases hInv with ⟨hHalt, hStk, hRev, hCd, hMem⟩
  have hP251Mod : p251 % evmWordMod = p251 := Nat.mod_eq_of_lt p251_bounds.2
  have hDstMod : (32 * tape.length) % evmWordMod = 32 * tape.length := Nat.mod_eq_of_lt hDst
  have h0Mod : 0 % evmWordMod = 0 := by decide
  cases op with
  | loadConst c =>
    have hcMod : (c % p251) % evmWordMod = c % p251 := Nat.mod_eq_of_lt (mod_p251_lt_word c)
    simp only [execEvmOps, compileVOpP251Evm, List.foldl, stepEvmOp, hHalt, hStk, hDstMod, hcMod,
      evmOpGas, Bool.false_eq_true, ↓reduceIte, evalVOpModP251]
    refine ⟨⟨rfl, rfl, hRev, hCd,
      evmMemSet_p251_inv st.mem tape (c % p251) (Nat.mod_lt c p251_bounds.1) hMem⟩, by omega⟩
  | loadInput i =>
    have hiMod : (32 * i) % evmWordMod = 32 * i := Nat.mod_eq_of_lt hAddr
    have hInLt : p251TapeGet inputs i < p251 := p251TapeGet_lt_p251 inputs i
    have hInW : p251TapeGet inputs i % evmWordMod = p251TapeGet inputs i :=
      Nat.mod_eq_of_lt (p251TapeGet_lt_word inputs i)
    have hInP : (p251TapeGet inputs i + 0) % p251 = p251TapeGet inputs i := by
      rw [Nat.add_zero, Nat.mod_eq_of_lt hInLt]
    simp only [execEvmOps, compileVOpP251Evm, List.foldl, stepEvmOp, hHalt, hStk, hP251Mod, h0Mod,
      hiMod, hCd i, hInW, p251_ne_zero, hInP, hDstMod, evmOpGas,
      Bool.false_eq_true, ↓reduceIte, evalVOpModP251]
    refine ⟨⟨rfl, rfl, hRev, hCd,
      evmMemSet_p251_inv st.mem tape (p251TapeGet inputs i) hInLt hMem⟩, by omega⟩
  | addWires i j =>
    have hiMod : (32 * i) % evmWordMod = 32 * i := Nat.mod_eq_of_lt hAddr.1
    have hjMod : (32 * j) % evmWordMod = 32 * j := Nat.mod_eq_of_lt hAddr.2
    have hViW : p251TapeGet tape i % evmWordMod = p251TapeGet tape i :=
      Nat.mod_eq_of_lt (p251TapeGet_lt_word tape i)
    have hVjW : p251TapeGet tape j % evmWordMod = p251TapeGet tape j :=
      Nat.mod_eq_of_lt (p251TapeGet_lt_word tape j)
    have hResW : ((p251TapeGet tape i + p251TapeGet tape j) % p251) % evmWordMod =
        (p251TapeGet tape i + p251TapeGet tape j) % p251 := Nat.mod_eq_of_lt (mod_p251_lt_word _)
    simp only [execEvmOps, compileVOpP251Evm, List.foldl, stepEvmOp, hHalt, hStk, hP251Mod,
      hiMod, hjMod, hMem i, hMem j, hViW, hVjW, p251_ne_zero, hDstMod, hResW, evmOpGas,
      Bool.false_eq_true, ↓reduceIte, evalVOpModP251]
    refine ⟨⟨rfl, rfl, hRev, hCd,
      evmMemSet_p251_inv st.mem tape _ (Nat.mod_lt _ p251_bounds.1) hMem⟩, by omega⟩
  | subWires i j =>
    have hiMod : (32 * i) % evmWordMod = 32 * i := Nat.mod_eq_of_lt hAddr.1
    have hjMod : (32 * j) % evmWordMod = 32 * j := Nat.mod_eq_of_lt hAddr.2
    have hViW : p251TapeGet tape i % evmWordMod = p251TapeGet tape i :=
      Nat.mod_eq_of_lt (p251TapeGet_lt_word tape i)
    have hVjW : p251TapeGet tape j % evmWordMod = p251TapeGet tape j :=
      Nat.mod_eq_of_lt (p251TapeGet_lt_word tape j)
    have hSub := p251_sub_mod_word (p251TapeGet tape j) (p251TapeGet_lt_p251 tape j)
    have hResW : ((p251TapeGet tape i + (p251 - p251TapeGet tape j)) % p251) % evmWordMod =
        (p251TapeGet tape i + (p251 - p251TapeGet tape j)) % p251 := Nat.mod_eq_of_lt (mod_p251_lt_word _)
    simp only [execEvmOps, compileVOpP251Evm, List.foldl, stepEvmOp, hHalt, hStk, hP251Mod,
      hiMod, hjMod, hMem i, hMem j, hViW, hVjW, hSub, p251_ne_zero, hDstMod, hResW, evmOpGas,
      Bool.false_eq_true, ↓reduceIte, evalVOpModP251]
    refine ⟨⟨rfl, rfl, hRev, hCd,
      evmMemSet_p251_inv st.mem tape _ (Nat.mod_lt _ p251_bounds.1) hMem⟩, by omega⟩
  | mulWires i j =>
    have hiMod : (32 * i) % evmWordMod = 32 * i := Nat.mod_eq_of_lt hAddr.1
    have hjMod : (32 * j) % evmWordMod = 32 * j := Nat.mod_eq_of_lt hAddr.2
    have hViW : p251TapeGet tape i % evmWordMod = p251TapeGet tape i :=
      Nat.mod_eq_of_lt (p251TapeGet_lt_word tape i)
    have hVjW : p251TapeGet tape j % evmWordMod = p251TapeGet tape j :=
      Nat.mod_eq_of_lt (p251TapeGet_lt_word tape j)
    have hResW : ((p251TapeGet tape i * p251TapeGet tape j) % p251) % evmWordMod =
        (p251TapeGet tape i * p251TapeGet tape j) % p251 := Nat.mod_eq_of_lt (mod_p251_lt_word _)
    simp only [execEvmOps, compileVOpP251Evm, List.foldl, stepEvmOp, hHalt, hStk, hP251Mod,
      hiMod, hjMod, hMem i, hMem j, hViW, hVjW, p251_ne_zero, hDstMod, hResW, evmOpGas,
      Bool.false_eq_true, ↓reduceIte, evalVOpModP251]
    refine ⟨⟨rfl, rfl, hRev, hCd,
      evmMemSet_p251_inv st.mem tape _ (Nat.mod_lt _ p251_bounds.1) hMem⟩, by omega⟩
  | negWire i =>
    have hiMod : (32 * i) % evmWordMod = 32 * i := Nat.mod_eq_of_lt hAddr
    have hViW : p251TapeGet tape i % evmWordMod = p251TapeGet tape i :=
      Nat.mod_eq_of_lt (p251TapeGet_lt_word tape i)
    have hSub := p251_sub_mod_word (p251TapeGet tape i) (p251TapeGet_lt_p251 tape i)
    have hAdd0 : (p251 - p251TapeGet tape i + 0) % p251 = (p251 - p251TapeGet tape i) % p251 := by
      rw [Nat.add_zero]
    have hResW : ((p251 - p251TapeGet tape i) % p251) % evmWordMod =
        (p251 - p251TapeGet tape i) % p251 := Nat.mod_eq_of_lt (mod_p251_lt_word _)
    simp only [execEvmOps, compileVOpP251Evm, List.foldl, stepEvmOp, hHalt, hStk, hP251Mod, h0Mod,
      hiMod, hMem i, hViW, hSub, p251_ne_zero, hAdd0, hDstMod, hResW, evmOpGas,
      Bool.false_eq_true, ↓reduceIte, evalVOpModP251]
    refine ⟨⟨rfl, rfl, hRev, hCd,
      evmMemSet_p251_inv st.mem tape _ (Nat.mod_lt _ p251_bounds.1) hMem⟩, by omega⟩
  | scaleWire k i =>
    have hiMod : (32 * i) % evmWordMod = 32 * i := Nat.mod_eq_of_lt hAddr
    have hViW : p251TapeGet tape i % evmWordMod = p251TapeGet tape i :=
      Nat.mod_eq_of_lt (p251TapeGet_lt_word tape i)
    have hkW : (k % p251) % evmWordMod = k % p251 := Nat.mod_eq_of_lt (mod_p251_lt_word k)
    have hResW : (((k % p251) * p251TapeGet tape i) % p251) % evmWordMod =
        ((k % p251) * p251TapeGet tape i) % p251 := Nat.mod_eq_of_lt (mod_p251_lt_word _)
    simp only [execEvmOps, compileVOpP251Evm, List.foldl, stepEvmOp, hHalt, hStk, hP251Mod,
      hiMod, hMem i, hViW, hkW, p251_ne_zero, hDstMod, hResW, evmOpGas,
      Bool.false_eq_true, ↓reduceIte, evalVOpModP251]
    refine ⟨⟨rfl, rfl, hRev, hCd,
      evmMemSet_p251_inv st.mem tape _ (Nat.mod_lt _ p251_bounds.1) hMem⟩, by omega⟩
  | assertZero i =>
    have hiMod : (32 * i) % evmWordMod = 32 * i := Nat.mod_eq_of_lt hAddr
    have hViW : p251TapeGet tape i % evmWordMod = p251TapeGet tape i :=
      Nat.mod_eq_of_lt (p251TapeGet_lt_word tape i)
    simp only [execEvmOps, compileVOpP251Evm, List.foldl, stepEvmOp, hHalt, hStk, hiMod, hMem i,
      hViW, evmOpGas, Bool.false_eq_true, ↓reduceIte, evalVOpModP251]
    refine ⟨⟨rfl, rfl, ?_, hCd, hMem⟩, by omega⟩
    rw [hRev]
    by_cases hz : p251TapeGet tape i = 0
    · simp [hz]
    · have hNe : (p251TapeGet tape i == 0) = false := beq_eq_false_iff_ne.mpr hz
      simp [hz, hNe]

private theorem exec_body_p251 (eip : Bool) (inputs : List Nat) :
    (ops : List (VOp Nat)) → (tape : List Nat) → (ok : Bool) → (st : EvmState) →
    evmP251Inv inputs tape ok st →
    EvmP251AddrBound (tape.length + ops.length) →
    (∀ op ∈ ops, EvmVOpAddrOk op) →
    let st' := execEvmOps eip st (compileVProgP251Body tape.length ops)
    let (tape', ok') := ops.foldl (evalVOpModP251 inputs) (tape, ok)
    evmP251Inv inputs tape' ok' st' ∧ st'.gasUsed ≤ st.gasUsed + 38 * ops.length
  | [], _, _, st, hInv, _, _ => ⟨hInv, Nat.le_refl _⟩
  | op :: rest, tape, ok, st, hInv, hBound, hOk => by
    have hDst : EvmP251AddrBound tape.length := by
      unfold EvmP251AddrBound at hBound ⊢
      simp only [List.length_cons] at hBound
      omega
    have hStep := exec_single_p251 eip inputs tape ok op st hInv (hOk op (.head _)) hDst
    let st₁ := execEvmOps eip st (compileVOpP251Evm tape.length op)
    let r₁ := evalVOpModP251 inputs (tape, ok) op
    have hLen₁ : r₁.1.length = evmNextWire tape.length op := by
      cases op <;> simp [r₁, evalVOpModP251, evmNextWire]
    have hBoundRest : EvmP251AddrBound (r₁.1.length + rest.length) := by
      unfold EvmP251AddrBound at hBound ⊢
      rw [hLen₁]
      cases op <;> simp only [evmNextWire, List.length_cons] at hBound ⊢ <;> omega
    have hRest := exec_body_p251 eip inputs rest r₁.1 r₁.2 st₁ hStep.1 hBoundRest
      (fun o ho => hOk o (.tail _ ho))
    dsimp only [compileVProgP251Body, List.foldl]
    rw [execEvmOps_append, ← hLen₁]
    refine ⟨hRest.1, ?_⟩
    simp only [List.length_cons]
    have hg1 := hStep.2
    have hg2 := hRest.2
    dsimp only [st₁] at hg2
    omega

/-- **Cancun `p251` Split-Bridge EVM Soundness & Commitment-Free Guarantee (`compileVProgP251Evm_sound`):**
For any `TwoStratumProg Nat` whose `vops` satisfy `EvmP251ProgValid`, executing `compileVProgP251Evm`
on Cancun EVM yields:
- exact mod-$p_{251}$ wire correspondence at memory slot `32 * k` for every `k`,
- `stEnd.reverted = !ok` (reverts iff any `assertZero` fails),
- linear static opcode cost ceiling (excluding memory expansion) `stEnd.gasUsed ≤ 38 * prog.vops.length`, and
- `0` extra PCS commitments whenever `prog.isCommitmentFree = true` (all `.authenticatedInput`). -/
theorem compileVProgP251Evm_sound (inputs : List Nat) (prog : TwoStratumProg Nat)
    (hValid : EvmP251ProgValid prog.vops)
    (hAuth : prog.isCommitmentFree = true) :
    let (tape, ok) := evalVProgModP251 inputs prog.vops
    let stEnd := execEvmOps false (initEvmStateFromInputs inputs) (compileVProgP251Evm prog.vops)
    stEnd.reverted = !ok ∧
    (∀ k, stEnd.mem (32 * k) = p251TapeGet tape k) ∧
    stEnd.gasUsed ≤ 38 * prog.vops.length ∧
    countCommittedBindings prog.bindings = 0 := by
  have hInit : evmP251Inv inputs [] true (initEvmStateFromInputs inputs) := by
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · intro i
      simp only [initEvmStateFromInputs, p251TapeGet, show (32 * i) % 32 = 0 by omega,
        beq_self_eq_true, ↓reduceIte, show (32 * i) / 32 = i by omega]
    · intro k; rfl
  have hRun := exec_body_p251 false inputs prog.vops [] true (initEvmStateFromInputs inputs)
    hInit (by simpa using hValid.1) hValid.2
  refine ⟨hRun.1.2.2.1, hRun.1.2.2.2.2, ?_, allInputsAuthenticated_zero_commitments prog.bindings hAuth⟩
  simpa [initEvmStateFromInputs, compileVProgP251Evm] using hRun.2

/-! ## 4. Architecture (b): EIP-8288 Draft `MULFIELD (0x1f)` `GF2_192` Lowering & Gas Drop -/

/-- Lower one `VOp GF2_192` at wire slot `dst` to EVM bytecode using `XOR` for `GF2_192.add`
(characteristic 2!) and `MULFIELD (0x1f)` for `GF2_192.mul` / `scaleWire`. -/
@[expose] def compileGF192VOpEip8288 (dst : Nat) (op : VOp GF2_192) : List EvmOp :=
  let dstOff := 32 * dst
  match op with
  | .loadConst c =>
    [ .push32 (packGF192 c), .push32 dstOff, .mstore ]
  | .loadInput i =>
    [ .push32 (32 * i), .calldataload, .push32 dstOff, .mstore ]
  | .addWires i j =>
    [ .push32 (32 * j), .mload, .push32 (32 * i), .mload, .xorOp, .push32 dstOff, .mstore ]
  | .subWires i j =>
    [ .push32 (32 * j), .mload, .push32 (32 * i), .mload, .xorOp, .push32 dstOff, .mstore ]
  | .mulWires i j =>
    [ .push32 (32 * j), .mload, .push32 (32 * i), .mload, .mulfieldGf192, .push32 dstOff, .mstore ]
  | .negWire i =>
    [ .push32 (32 * i), .mload, .push32 dstOff, .mstore ]
  | .scaleWire k i =>
    [ .push32 (32 * i), .mload, .push32 (packGF192 k), .mulfieldGf192, .push32 dstOff, .mstore ]
  | .assertZero i =>
    [ .push32 (32 * i), .mload, .iszero, .revertZero ]

@[expose] def compileGF192BodyEip8288 : Nat → List (VOp GF2_192) → List EvmOp
  | _, [] => []
  | dst, op :: rest =>
    compileGF192VOpEip8288 dst op ++ compileGF192BodyEip8288 (evmNextWire dst op) rest

/-- Complete EIP-8288 draft `GF2_192` verifier bytecode. -/
@[expose] def compileGF192VProgEip8288 (prog : List (VOp GF2_192)) : List EvmOp :=
  compileGF192BodyEip8288 0 prog

/-- Initial EVM state carrying packed `GF2_192` inputs in calldata at `32 * i`. -/
@[expose] def initEvmStateGF192 (inputs : List GF2_192) : EvmState where
  stack := []
  mem := fun _ => 0
  calldataSize := 32 * inputs.length
  calldata := fun off =>
    if off % 32 == 0 then
      match inputs[off / 32]? with
      | some v => packGF192 v
      | none   => 0
    else 0
  gasUsed := 0
  reverted := false
  halted := false

private def evmGF192Inv (inputs tape : List GF2_192) (ok : Bool) (st : EvmState) : Prop :=
  st.halted = false ∧
  st.stack = [] ∧
  st.reverted = !ok ∧
  (∀ i, st.calldata (32 * i) = packGF192 (vTapeGet GF2_192.ringModel inputs i)) ∧
  (∀ k, st.mem (32 * k) = packGF192 (vTapeGet GF2_192.ringModel tape k))

@[expose] def EvmGF192VOpAddrOk (op : VOp GF2_192) : Prop :=
  match op with
  | .loadConst _   => True
  | .loadInput i   => EvmP251AddrBound i
  | .addWires i j  => EvmP251AddrBound i ∧ EvmP251AddrBound j
  | .subWires i j  => EvmP251AddrBound i ∧ EvmP251AddrBound j
  | .mulWires i j  => EvmP251AddrBound i ∧ EvmP251AddrBound j
  | .negWire i     => EvmP251AddrBound i
  | .scaleWire _ i => EvmP251AddrBound i
  | .assertZero i  => EvmP251AddrBound i

@[expose] def EvmGF192ProgValid (prog : List (VOp GF2_192)) : Prop :=
  EvmP251AddrBound prog.length ∧ ∀ op ∈ prog, EvmGF192VOpAddrOk op

private theorem vTapeGet_gf192_append_single (tape : List GF2_192) (v : GF2_192) (k : Nat) :
    vTapeGet GF2_192.ringModel (tape ++ [v]) k =
      if k == tape.length then v else vTapeGet GF2_192.ringModel tape k := by
  unfold vTapeGet
  by_cases hEq : k = tape.length
  · subst hEq; simp
  · have hBeq : (k == tape.length) = false := beq_eq_false_iff_ne.mpr hEq
    rw [hBeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hLt : k < tape.length
    · rw [List.getElem?_append_left hLt]
    · have h1 : (tape ++ [v])[k]? = none := by
        apply List.getElem?_eq_none
        simp only [List.length_append, List.length_singleton]
        omega
      have h2 : tape[k]? = none := List.getElem?_eq_none (by omega)
      rw [h1, h2]

private theorem evmMemSet_gf192_inv (mem : Nat → Nat) (tape : List GF2_192) (v : GF2_192)
    (hMem : ∀ k, mem (32 * k) = packGF192 (vTapeGet GF2_192.ringModel tape k)) :
    ∀ k, evmMemSet mem (32 * tape.length) (packGF192 v) (32 * k) =
      packGF192 (vTapeGet GF2_192.ringModel (tape ++ [v]) k) := by
  intro k
  rw [vTapeGet_gf192_append_single]
  unfold evmMemSet
  by_cases hEq : k = tape.length
  · subst hEq; simp
  · have hNe1 : (32 * k == 32 * tape.length) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hNe2 : (k == tape.length) = false := beq_eq_false_iff_ne.mpr hEq
    rw [hNe1, hNe2]
    exact hMem k

private theorem exec_single_gf192 (eip : Bool) (inputs tape : List GF2_192) (ok : Bool)
    (op : VOp GF2_192) (st : EvmState)
    (hInv : evmGF192Inv inputs tape ok st)
    (hAddr : EvmGF192VOpAddrOk op)
    (hDst : EvmP251AddrBound tape.length) :
    let st' := execEvmOps eip st (compileGF192VOpEip8288 tape.length op)
    let (tape', ok') := evalVOp GF2_192.ringModel inputs (tape, ok) op
    evmGF192Inv inputs tape' ok' st' := by
  rcases hInv with ⟨hHalt, hStk, hRev, hCd, hMem⟩
  have hDstMod : (32 * tape.length) % evmWordMod = 32 * tape.length := Nat.mod_eq_of_lt hDst
  cases op with
  | loadConst c =>
    have hcMod : packGF192 c % evmWordMod = packGF192 c := Nat.mod_eq_of_lt (packGF192_lt_word c)
    simp only [execEvmOps, compileGF192VOpEip8288, List.foldl, stepEvmOp, hHalt, hStk, hDstMod,
      hcMod, Bool.false_eq_true, ↓reduceIte, evalVOp]
    exact ⟨rfl, rfl, hRev, hCd, evmMemSet_gf192_inv st.mem tape c hMem⟩
  | loadInput i =>
    have hiMod : (32 * i) % evmWordMod = 32 * i := Nat.mod_eq_of_lt hAddr
    have hInW : packGF192 (vTapeGet GF2_192.ringModel inputs i) % evmWordMod =
        packGF192 (vTapeGet GF2_192.ringModel inputs i) := Nat.mod_eq_of_lt (packGF192_lt_word _)
    simp only [execEvmOps, compileGF192VOpEip8288, List.foldl, stepEvmOp, hHalt, hStk, hiMod,
      hCd i, hInW, hDstMod, Bool.false_eq_true, ↓reduceIte, evalVOp]
    exact ⟨rfl, rfl, hRev, hCd, evmMemSet_gf192_inv st.mem tape _ hMem⟩
  | addWires i j =>
    have hiMod : (32 * i) % evmWordMod = 32 * i := Nat.mod_eq_of_lt hAddr.1
    have hjMod : (32 * j) % evmWordMod = 32 * j := Nat.mod_eq_of_lt hAddr.2
    have hViW : packGF192 (vTapeGet GF2_192.ringModel tape i) % evmWordMod =
        packGF192 (vTapeGet GF2_192.ringModel tape i) := Nat.mod_eq_of_lt (packGF192_lt_word _)
    have hVjW : packGF192 (vTapeGet GF2_192.ringModel tape j) % evmWordMod =
        packGF192 (vTapeGet GF2_192.ringModel tape j) := Nat.mod_eq_of_lt (packGF192_lt_word _)
    have hXor : packGF192 (vTapeGet GF2_192.ringModel tape i) ^^^
        packGF192 (vTapeGet GF2_192.ringModel tape j) =
        packGF192 (GF2_192.add (vTapeGet GF2_192.ringModel tape i) (vTapeGet GF2_192.ringModel tape j)) :=
      (packGF192_add _ _).symm
    have hResW : packGF192 (GF2_192.add (vTapeGet GF2_192.ringModel tape i) (vTapeGet GF2_192.ringModel tape j)) % evmWordMod =
        packGF192 (GF2_192.add (vTapeGet GF2_192.ringModel tape i) (vTapeGet GF2_192.ringModel tape j)) :=
      Nat.mod_eq_of_lt (packGF192_lt_word _)
    simp only [execEvmOps, compileGF192VOpEip8288, List.foldl, stepEvmOp, hHalt, hStk, hiMod, hjMod,
      hMem i, hMem j, hViW, hVjW, hXor, hDstMod, hResW, Bool.false_eq_true, ↓reduceIte, evalVOp]
    exact ⟨rfl, rfl, hRev, hCd, evmMemSet_gf192_inv st.mem tape _ hMem⟩
  | subWires i j =>
    have hiMod : (32 * i) % evmWordMod = 32 * i := Nat.mod_eq_of_lt hAddr.1
    have hjMod : (32 * j) % evmWordMod = 32 * j := Nat.mod_eq_of_lt hAddr.2
    have hViW : packGF192 (vTapeGet GF2_192.ringModel tape i) % evmWordMod =
        packGF192 (vTapeGet GF2_192.ringModel tape i) := Nat.mod_eq_of_lt (packGF192_lt_word _)
    have hVjW : packGF192 (vTapeGet GF2_192.ringModel tape j) % evmWordMod =
        packGF192 (vTapeGet GF2_192.ringModel tape j) := Nat.mod_eq_of_lt (packGF192_lt_word _)
    have hXor : packGF192 (vTapeGet GF2_192.ringModel tape i) ^^^
        packGF192 (vTapeGet GF2_192.ringModel tape j) =
        packGF192 (GF2_192.add (vTapeGet GF2_192.ringModel tape i) (vTapeGet GF2_192.ringModel tape j)) :=
      (packGF192_add _ _).symm
    have hResW : packGF192 (GF2_192.add (vTapeGet GF2_192.ringModel tape i) (vTapeGet GF2_192.ringModel tape j)) % evmWordMod =
        packGF192 (GF2_192.add (vTapeGet GF2_192.ringModel tape i) (vTapeGet GF2_192.ringModel tape j)) :=
      Nat.mod_eq_of_lt (packGF192_lt_word _)
    simp only [execEvmOps, compileGF192VOpEip8288, List.foldl, stepEvmOp, hHalt, hStk, hiMod, hjMod,
      hMem i, hMem j, hViW, hVjW, hXor, hDstMod, hResW, Bool.false_eq_true, ↓reduceIte, evalVOp]
    exact ⟨rfl, rfl, hRev, hCd, evmMemSet_gf192_inv st.mem tape _ hMem⟩
  | mulWires i j =>
    have hiMod : (32 * i) % evmWordMod = 32 * i := Nat.mod_eq_of_lt hAddr.1
    have hjMod : (32 * j) % evmWordMod = 32 * j := Nat.mod_eq_of_lt hAddr.2
    have hViW : packGF192 (vTapeGet GF2_192.ringModel tape i) % evmWordMod =
        packGF192 (vTapeGet GF2_192.ringModel tape i) := Nat.mod_eq_of_lt (packGF192_lt_word _)
    have hVjW : packGF192 (vTapeGet GF2_192.ringModel tape j) % evmWordMod =
        packGF192 (vTapeGet GF2_192.ringModel tape j) := Nat.mod_eq_of_lt (packGF192_lt_word _)
    have hResW : packGF192 (GF2_192.mul (vTapeGet GF2_192.ringModel tape i) (vTapeGet GF2_192.ringModel tape j)) % evmWordMod =
        packGF192 (GF2_192.mul (vTapeGet GF2_192.ringModel tape i) (vTapeGet GF2_192.ringModel tape j)) :=
      Nat.mod_eq_of_lt (packGF192_lt_word _)
    simp only [execEvmOps, compileGF192VOpEip8288, List.foldl, stepEvmOp, hHalt, hStk, hiMod, hjMod,
      hMem i, hMem j, hViW, hVjW, unpackGF192_packGF192, hDstMod, hResW,
      Bool.false_eq_true, ↓reduceIte, evalVOp]
    exact ⟨rfl, rfl, hRev, hCd, evmMemSet_gf192_inv st.mem tape _ hMem⟩
  | negWire i =>
    have hiMod : (32 * i) % evmWordMod = 32 * i := Nat.mod_eq_of_lt hAddr
    have hViW : packGF192 (vTapeGet GF2_192.ringModel tape i) % evmWordMod =
        packGF192 (vTapeGet GF2_192.ringModel tape i) := Nat.mod_eq_of_lt (packGF192_lt_word _)
    simp only [execEvmOps, compileGF192VOpEip8288, List.foldl, stepEvmOp, hHalt, hStk, hiMod,
      hMem i, hViW, hDstMod, Bool.false_eq_true, ↓reduceIte, evalVOp]
    exact ⟨rfl, rfl, hRev, hCd, evmMemSet_gf192_inv st.mem tape _ hMem⟩
  | scaleWire k i =>
    have hiMod : (32 * i) % evmWordMod = 32 * i := Nat.mod_eq_of_lt hAddr
    have hViW : packGF192 (vTapeGet GF2_192.ringModel tape i) % evmWordMod =
        packGF192 (vTapeGet GF2_192.ringModel tape i) := Nat.mod_eq_of_lt (packGF192_lt_word _)
    have hkW : packGF192 k % evmWordMod = packGF192 k := Nat.mod_eq_of_lt (packGF192_lt_word k)
    have hResW : packGF192 (GF2_192.mul k (vTapeGet GF2_192.ringModel tape i)) % evmWordMod =
        packGF192 (GF2_192.mul k (vTapeGet GF2_192.ringModel tape i)) :=
      Nat.mod_eq_of_lt (packGF192_lt_word _)
    simp only [execEvmOps, compileGF192VOpEip8288, List.foldl, stepEvmOp, hHalt, hStk, hiMod,
      hMem i, hViW, hkW, unpackGF192_packGF192, hDstMod, hResW,
      Bool.false_eq_true, ↓reduceIte, evalVOp]
    exact ⟨rfl, rfl, hRev, hCd, evmMemSet_gf192_inv st.mem tape _ hMem⟩
  | assertZero i =>
    have hiMod : (32 * i) % evmWordMod = 32 * i := Nat.mod_eq_of_lt hAddr
    have hViW : packGF192 (vTapeGet GF2_192.ringModel tape i) % evmWordMod =
        packGF192 (vTapeGet GF2_192.ringModel tape i) := Nat.mod_eq_of_lt (packGF192_lt_word _)
    simp only [execEvmOps, compileGF192VOpEip8288, List.foldl, stepEvmOp, hHalt, hStk, hiMod,
      hMem i, hViW, Bool.false_eq_true, ↓reduceIte, evalVOp]
    refine ⟨rfl, rfl, ?_, hCd, hMem⟩
    rw [hRev]
    have hZ : GF2_192.ringModel.zero = GF2_192.zero := rfl
    rw [hZ]
    by_cases hz : vTapeGet GF2_192.ringModel tape i = GF2_192.zero
    · have hpz : packGF192 (vTapeGet GF2_192.ringModel tape i) = 0 :=
        (packGF192_zero_iff _).mpr hz
      rw [hpz, hz]
      simp
    · have hpnz : packGF192 (vTapeGet GF2_192.ringModel tape i) ≠ 0 :=
        fun h => hz ((packGF192_zero_iff _).mp h)
      have hNe : (packGF192 (vTapeGet GF2_192.ringModel tape i) == 0) = false :=
        beq_eq_false_iff_ne.mpr hpnz
      simp [hz, hNe]

private theorem exec_body_gf192 (eip : Bool) (inputs : List GF2_192) :
    (ops : List (VOp GF2_192)) → (tape : List GF2_192) → (ok : Bool) → (st : EvmState) →
    evmGF192Inv inputs tape ok st →
    EvmP251AddrBound (tape.length + ops.length) →
    (∀ op ∈ ops, EvmGF192VOpAddrOk op) →
    let st' := execEvmOps eip st (compileGF192BodyEip8288 tape.length ops)
    let (tape', ok') := ops.foldl (evalVOp GF2_192.ringModel inputs) (tape, ok)
    evmGF192Inv inputs tape' ok' st'
  | [], _, _, _, hInv, _, _ => hInv
  | op :: rest, tape, ok, st, hInv, hBound, hOk => by
    have hDst : EvmP251AddrBound tape.length := by
      unfold EvmP251AddrBound at hBound ⊢
      simp only [List.length_cons] at hBound; omega
    have hStep := exec_single_gf192 eip inputs tape ok op st hInv (hOk op (.head _)) hDst
    let st₁ := execEvmOps eip st (compileGF192VOpEip8288 tape.length op)
    let r₁ := evalVOp GF2_192.ringModel inputs (tape, ok) op
    have hLen₁ : r₁.1.length = evmNextWire tape.length op := by
      cases op <;> simp [r₁, evalVOp, evmNextWire]
    have hBoundRest : EvmP251AddrBound (r₁.1.length + rest.length) := by
      unfold EvmP251AddrBound at hBound ⊢
      rw [hLen₁]
      cases op <;> simp only [evmNextWire, List.length_cons] at hBound ⊢ <;> omega
    dsimp only [compileGF192BodyEip8288, List.foldl]
    rw [execEvmOps_append, ← hLen₁]
    exact exec_body_gf192 eip inputs rest r₁.1 r₁.2 st₁ hStep hBoundRest (fun o ho => hOk o (.tail _ ho))

/-- **EIP-8288 Draft `GF2_192` Verifier Lowering Soundness (`compileGF192VProgEip8288_sound`):**
Executes `compileGF192VProgEip8288` with exact packed `GF2_192` wire correspondence against
`Aurora.Core.Syntax.evalVProg GF2_192.ringModel` and `reverted = !ok`. -/
theorem compileGF192VProgEip8288_sound (eip8288Enabled : Bool)
    (inputs : List GF2_192) (prog : List (VOp GF2_192))
    (hValid : EvmGF192ProgValid prog) :
    let (tape, ok) := evalVProg GF2_192.ringModel inputs prog
    let stEnd := execEvmOps eip8288Enabled (initEvmStateGF192 inputs) (compileGF192VProgEip8288 prog)
    stEnd.reverted = !ok ∧
    ∀ k, stEnd.mem (32 * k) = packGF192 (vTapeGet GF2_192.ringModel tape k) := by
  have hInit : evmGF192Inv inputs [] true (initEvmStateGF192 inputs) := by
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · intro i
      simp only [initEvmStateGF192, vTapeGet, show (32 * i) % 32 = 0 by omega,
        beq_self_eq_true, ↓reduceIte, show (32 * i) / 32 = i by omega]
      cases inputs[i]? with
      | none => exact packGF192_zero.symm
      | some _ => rfl
    · intro k
      exact packGF192_zero.symm
  have hRun := exec_body_gf192 eip8288Enabled inputs prog [] true (initEvmStateGF192 inputs)
    hInit (by simpa using hValid.1) hValid.2
  exact ⟨hRun.2.2.1, hRun.2.2.2.2⟩

/-! ## Mounted bytecode execution -/

@[expose] def gf192OfNat (n : Nat) : GF2_192 :=
  Aurora.Lift.word256ToGf192 (BitVec.ofNat 256 n)

@[expose] def demoVopsGF192 : List (VOp GF2_192) :=
  productFoldVops (gf192OfNat 3) (gf192OfNat 5)

/-- Runtime bytecode for a caller-authenticated vector. Reject partial or extra
words, and reject noncanonical values before any modular reduction or truncation.
Return the ABI word 1 only after all algebraic assertions have passed. -/
@[expose] def verifierRuntime (arity bound : Nat) (body : List EvmOp) : List EvmOp :=
  let lengthGuard : List EvmOp :=
    [.calldatasize, .push32 (32 * arity), .xorOp, .iszero, .revertZero]
  let rangeGuards := (List.range arity).flatMap fun i =>
    [EvmOp.push32 bound, .push32 (32 * i), .calldataload, .lt, .revertZero]
  lengthGuard ++ rangeGuards ++ body ++
    [.push32 1, .push32 0, .mstore, .push32 32, .push32 0, .ret]

@[expose] def cancunVerifierOps : List EvmOp :=
  verifierRuntime 4 p251 (compileVProgP251Evm demoTwoStratumP251.vops)

@[expose] def mulfieldVerifierOps : List EvmOp :=
  verifierRuntime 4 (2^192) (compileGF192VProgEip8288 demoVopsGF192)

@[expose] def encodeCalldata (xs : List Nat) : List UInt8 :=
  xs.flatMap natTo32BytesBE

/-- Require the successful RETURN at the end of the emitted buffer, or an
explicit REVERT. A bad jump, exceptional halt or empty program gives none. -/
@[expose] def runMountedEvm (code calldata : List UInt8) (gas : Nat := 1380000) : Option Bool :=
  let st : Aurora.Mounts.JauneEvmMount.CancunState :=
    { world :=
        { code, calldata, stack := [], mem := .empty, returnData := []
          storage := fun _ => 0, origStorage := fun _ => 0
          tstorage := fun _ => 0, warmSlots := fun _ => false
          reverted := false, isStatic := true }
      pc := 0, gasRem := gas }
  match Aurora.Mounts.JauneEvmMount.runCancunFuel code.length st with
  | .halted s 0 =>
    if !s.world.reverted && s.pc + 1 == code.length && code[s.pc]? == some 0xf3 &&
        s.world.returnData == natTo32BytesBE 1 then
      some true
    else none
  | .halted s 1 =>
    if s.world.reverted && code[s.pc]? == some 0xfd then some false else none
  | _ => none

/- Known answers for the two relations in the two rings. In the binary
field 7 times 11 is 49 and (3 times 7) XOR (5 times 11) is 46. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem emittedJauneEvm_executes_in_JauneEvmMount :
    runMountedEvm (emitEvmBytes cancunVerifierOps) (encodeCalldata [7,11,77,76]) = some true ∧
    runMountedEvm (emitEvmBytes cancunVerifierOps) (encodeCalldata [7,11,76,76]) = some false ∧
    runMountedEvm (emitEvmBytes mulfieldVerifierOps) (encodeCalldata [7,11,49,46]) = some true ∧
    runMountedEvm (emitEvmBytes mulfieldVerifierOps) (encodeCalldata [7,11,48,46]) = some false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Total static gas sum of an `EvmOp` sequence under Cancun (`false`) or EIP-8288 (`true`). -/
@[expose] def evmProgGasSum (eip8288Enabled : Bool) : List EvmOp → Nat
  | [] => 0
  | op :: rest => evmOpGas eip8288Enabled op + evmProgGasSum eip8288Enabled rest

/-- Count of `mulfieldGf192` (`0x1f`) instructions in an EVM program. -/
@[expose] def countMulfieldOps : List EvmOp → Nat
  | [] => 0
  | .mulfieldGf192 :: rest => 1 + countMulfieldOps rest
  | _ :: rest => countMulfieldOps rest

/-- **EIP-8288 Draft `MULFIELD (0x1f)` Exact Gas Drop (`eip8288_mulfield_gas_drop`):**
Replacing Cancun's emulated 180-gas Karatsuba bit-slicing with native 8-gas `MULFIELD (0x1f)`
saves **exactly `172` gas per `GF2_192` multiplication** across any EVM program. -/
theorem eip8288_mulfield_gas_drop : (ops : List EvmOp) →
    evmProgGasSum false ops = evmProgGasSum true ops + 172 * countMulfieldOps ops
  | [] => rfl
  | op :: rest => by
    have ih := eip8288_mulfield_gas_drop rest
    cases op <;> simp only [evmProgGasSum, evmOpGas, countMulfieldOps,
      Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Symbolic EIP-8288 verifier gas model (base tx `21,000` + `keccakCount * 42` +
`addCount * 21` + `mulCount * 26` under native 8-gas `MULFIELD 0x1f`). -/
@[expose] def eip8288VerifierGasBudget (keccakCount addCount mulCount : Nat) : Nat :=
  21000 + keccakCount * 42 + addCount * 21 + mulCount * 26

/-- Certifies that a representative EIP-8288 verifier (240 Keccak openings, 400 `GF2_192` adds,
350 `GF2_192` muls) lands strictly inside the `32,000–63,000` gas target envelope, while a
30,000-op static cost estimate excludes memory expansion and deployment limits. -/
theorem jauneEvm_target_envelopes_certified :
    32000 ≤ eip8288VerifierGasBudget 240 400 350 ∧
    eip8288VerifierGasBudget 240 400 350 ≤ 63000 ∧
    38 * 30000 < 1380000 := by
  unfold eip8288VerifierGasBudget
  omega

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

/-! ## 5. Closed Inhabitedness Witnesses (`aurora-lint` Gate 4) -/

private theorem evm_invs_witnessed :
    evmP251Inv [] [] true (initEvmStateFromInputs []) ∧
    evmGF192Inv [] [] true (initEvmStateGF192 []) := by
  have hZ : GF2_192.ringModel.zero = GF2_192.zero := rfl
  refine ⟨⟨rfl, rfl, rfl, ?_, fun _ => rfl⟩, ⟨rfl, rfl, rfl, ?_, fun _ => packGF192_zero.symm⟩⟩
  · intro i; simp [initEvmStateFromInputs, p251TapeGet]
  · intro i; simp [initEvmStateGF192, vTapeGet, hZ, packGF192_zero]

private theorem addrBound_small (n : Nat) (hn : n < 100) : EvmP251AddrBound n := by
  unfold EvmP251AddrBound evmWordMod
  have h1 : 32 * n < 2 ^ 12 := by omega
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by decide))

/-- Closed inhabitedness witness for `EvmP251AddrBound`, `EvmVOpAddrOk`, `EvmP251ProgValid`,
`EvmGF192VOpAddrOk`, and `EvmGF192ProgValid`. -/
theorem jauneEvm_predicates_witnessed :
    EvmP251AddrBound 4 ∧
    EvmVOpAddrOk (.loadInput 0) ∧
    EvmP251ProgValid [.loadInput 0, .assertZero 0] ∧
    EvmGF192VOpAddrOk (.loadInput 0) ∧
    EvmGF192ProgValid [.loadInput 0, .assertZero 0] := by
  refine ⟨addrBound_small 4 (by decide),
          addrBound_small 0 (by decide),
          ⟨addrBound_small 2 (by decide), ?_⟩,
          addrBound_small 0 (by decide),
          ⟨addrBound_small 2 (by decide), ?_⟩⟩
  · intro op h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact addrBound_small 0 (by decide)
  · intro op h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact addrBound_small 0 (by decide)

end Aurora.Target.JauneEvm

end
