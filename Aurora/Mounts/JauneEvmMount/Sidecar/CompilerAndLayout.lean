module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Push32

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace Aurora.Mounts.JauneEvmMount

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift

/-! The p251 sidecar uses 8-gas ADDMOD and MULMOD over authenticated inputs. -/

/-- Residue ring $\mathbb{Z}/p_{251}\mathbb{Z}$ built on `Aurora.Core.Syntax.ModRing`. -/
abbrev Fp251 := Aurora.Core.Syntax.ModRing p251 p251_gt_one

/-- Lawful `CommRingModel Fp251` from `Aurora.Core.Syntax.ModRing.ringModel`. -/
@[expose] def fp251Ring : CommRingModel Fp251 :=
  Aurora.Core.Syntax.ModRing.ringModel p251 p251_gt_one

/-- Canonical `EvmWord` representation of `p251`. -/
@[expose] def p251Word : EvmWord := BitVec.ofNat 256 p251

/-- Encode authenticated `Fp251` inputs as contiguous big-endian 32-byte calldata words. -/
@[expose] def encodeFp251Calldata : List Fp251 → List UInt8
  | [] => []
  | x :: xs => wordToBytes32BE (BitVec.ofNat 256 x.val) ++ encodeFp251Calldata xs

/-- Compile one `VOp Fp251` at wire index `dst` (stored at memory offset `32 * (dst + 1)`, with
slot `0` accumulating `OR` of `assertZero` failures) into real Cancun EVM bytecode using 8-gas
`ADDMOD` (`0x08`) and 8-gas `MULMOD` (`0x09`). -/
@[expose] def compileVOpP251Bytes (dst : Nat) (op : VOp Fp251) : List UInt8 :=
  let dstOff := BitVec.ofNat 256 (32 * (dst + 1))
  match op with
  | .loadConst c =>
    emitPush32 (BitVec.ofNat 256 c.val) ++ emitPush32 dstOff ++ [0x52]
  | .loadInput i =>
    emitPush32 (BitVec.ofNat 256 (32 * i)) ++ [0x35] ++ emitPush32 dstOff ++ [0x52]
  | .addWires i j =>
    emitPush32 p251Word ++
      emitPush32 (BitVec.ofNat 256 (32 * (j + 1))) ++ [0x51] ++
      emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51] ++
      [0x08] ++ emitPush32 dstOff ++ [0x52]
  | .subWires i j =>
    emitPush32 p251Word ++
      emitPush32 (BitVec.ofNat 256 (32 * (j + 1))) ++ [0x51] ++
      emitPush32 p251Word ++ [0x03] ++
      emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51] ++
      [0x08] ++ emitPush32 dstOff ++ [0x52]
  | .mulWires i j =>
    emitPush32 p251Word ++
      emitPush32 (BitVec.ofNat 256 (32 * (j + 1))) ++ [0x51] ++
      emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51] ++
      [0x09] ++ emitPush32 dstOff ++ [0x52]
  | .negWire i =>
    emitPush32 p251Word ++ [0x5f] ++
      emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51] ++
      emitPush32 p251Word ++ [0x03] ++
      [0x08] ++ emitPush32 dstOff ++ [0x52]
  | .scaleWire k i =>
    emitPush32 p251Word ++
      emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51] ++
      emitPush32 (BitVec.ofNat 256 k.val) ++
      [0x09] ++ emitPush32 dstOff ++ [0x52]
  | .assertZero i =>
    [0x5f, 0x51] ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51, 0x17, 0x5f, 0x52]

/-- Exact EVM instruction step count for one `VOp Fp251`. -/
@[expose] def vopP251StepCount : VOp Fp251 → Nat
  | .loadConst _   => 3
  | .loadInput _   => 4
  | .addWires _ _  => 8
  | .subWires _ _  => 10
  | .mulWires _ _  => 8
  | .negWire _     => 9
  | .scaleWire _ _ => 7
  | .assertZero _  => 7

/-- Next wire slot after executing one `VOp`. -/
@[expose] def vopNextDst {α : Type} (dst : Nat) : VOp α → Nat
  | .assertZero _ => dst
  | .loadConst _ | .loadInput _ | .addWires .. | .subWires .. | .mulWires ..
  | .negWire _ | .scaleWire .. => dst + 1

/-- Compile a `List (VOp Fp251)` body starting at wire slot `dst`. -/
@[expose] def compileVProgP251Body : Nat → List (VOp Fp251) → List UInt8
  | _, [] => []
  | dst, op :: rest => compileVOpP251Bytes dst op ++ compileVProgP251Body (vopNextDst dst op) rest

/-- Total EVM step count of a `List (VOp Fp251)`. -/
@[expose] def vprogP251StepCount : List (VOp Fp251) → Nat
  | [] => 0
  | op :: rest => vopP251StepCount op + vprogP251StepCount rest

/-- Straight-line Cancun EVM verifier body for a `p251` GKR sidecar kernel. -/
@[expose] def compileVProgP251Bytes (prog : List (VOp Fp251)) : List UInt8 :=
  compileVProgP251Body 0 prog

/-- Maximum memory word slot (exclusive) touched by a `VOp Fp251`. -/
@[expose] def vopMaxMemSlot (dst : Nat) : VOp Fp251 → Nat
  | .loadConst _   => dst + 2
  | .loadInput _   => dst + 2
  | .addWires i j  => Nat.max (dst + 2) (Nat.max (i + 2) (j + 2))
  | .subWires i j  => Nat.max (dst + 2) (Nat.max (i + 2) (j + 2))
  | .mulWires i j  => Nat.max (dst + 2) (Nat.max (i + 2) (j + 2))
  | .negWire i     => Nat.max (dst + 2) (i + 2)
  | .scaleWire _ i => Nat.max (dst + 2) (i + 2)
  | .assertZero i  => Nat.max 1 (i + 2)

/-- Maximum memory word slot (exclusive) touched across a `VOp Fp251` program. -/
@[expose] def vprogMaxMemSlotAux : Nat → List (VOp Fp251) → Nat
  | dst, [] => dst + 1
  | dst, op :: rest => Nat.max (vopMaxMemSlot dst op) (vprogMaxMemSlotAux (vopNextDst dst op) rest)

/-- Maximum memory word slot touched by `prog`. -/
@[expose] def vprogMaxMemSlot (prog : List (VOp Fp251)) : Nat :=
  vprogMaxMemSlotAux 0 prog

/-- The body budget covers the quadratic memory ceiling plus `45` gas per `VOp`. -/
@[expose] def p251GasBudget (prog : List (VOp Fp251)) : Nat :=
  calcMemoryGasCost (32 * vprogMaxMemSlot prog) + 45 * prog.length

/-- Address-range validity ensuring every calldata and memory byte offset fits in `2^256`. -/
@[expose] def VProgP251AddrValid (prog : List (VOp Fp251)) : Prop :=
  32 * vprogMaxMemSlot prog < 2 ^ 256 ∧
  ∀ op ∈ prog, match op with
    | .loadInput i => 32 * i < 2 ^ 256
    | _ => True

/-- Closed, zero-premise witness for `VProgP251AddrValid`. -/
theorem vprogP251AddrValid_witness :
    VProgP251AddrValid [.loadInput 0, .loadInput 1, .mulWires 0 1, .assertZero 2] := by
  refine ⟨by decide, ?_⟩
  intro op hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl <;> decide

/-- Initial Cancun EVM state for executing the `p251` GKR sidecar on authenticated calldata `inputs`. -/
@[expose] def initP251CancunState (inputs : List Fp251) (prog : List (VOp Fp251))
    (gas : Nat) : CancunState :=
  startFrame (compileVProgP251Bytes prog) (encodeFp251Calldata inputs) gas
    (fun _ => 0#256) (fun _ => 0#256)

/-- Nine-byte branch frame following PUSH0, MLOAD, ISZERO. The absolute
    destination fits PUSH2 whenever the complete code fits the deployment limit. -/
@[expose] def sidecarHalt (n : Nat) : List UInt8 :=
  [0x5f, 0x51, 0x15, 0x61, UInt8.ofNat ((n + 10) / 256), UInt8.ofNat (n + 10),
   0x57, 0x5f, 0x5f, 0xfd, 0x5b, 0x00]

/-- STOP on a zero failure accumulator, otherwise REVERT with an empty buffer. -/
@[expose] def emitCompleteSidecarBytecode (prog : List (VOp Fp251)) : List UInt8 :=
  let body := compileVProgP251Bytes prog
  body ++ sidecarHalt body.length

@[expose] def initCompleteSidecar (inputs : List Fp251) (prog : List (VOp Fp251))
    (gas : Nat) : CancunState :=
  startFrame (emitCompleteSidecarBytecode prog) (encodeFp251Calldata inputs) gas
    (fun _ => 0#256) (fun _ => 0#256)

/-- The frame at a cut point in the straight-line sidecar body. -/
@[expose] def sidecarAt (inputs : List Fp251) (code : List UInt8) (pc gas : Nat)
    (mem : Nat → UInt8) (size : Nat) (stack : List EvmWord) : CancunState :=
  let s := startFrame code (encodeFp251Calldata inputs) gas (fun _ => 0#256) (fun _ => 0#256)
  {s with pc, world := {s.world with stack, mem := ⟨mem, size⟩}}

/-- A micro-block execution rule. Prefix, continuation and gas reserve are
    universally quantified. Pay the exact memory increment by carrying the
    potential for the largest admissible active region across every cut. -/
@[expose] def execSidecarMicroBlock (inputs : List Fp251) (limit : Nat)
    (code : List UInt8) (steps fee : Nat)
    (mem : Nat → UInt8) (stack : List EvmWord)
    (mem' : Nat → UInt8) (stack' : List EvmWord) : Prop :=
  ∀ (pre post : List UInt8) (size gas reserve : Nat), size ≤ 32 * limit →
    calcMemoryGasCost (32 * limit) - calcMemoryGasCost size + fee + reserve ≤ gas →
    ∃ size' gas', size' ≤ 32 * limit ∧
      calcMemoryGasCost (32 * limit) - calcMemoryGasCost size' + reserve ≤ gas' ∧
      runCancunFuel steps
        (sidecarAt inputs (pre ++ code ++ post) pre.length gas mem size stack) =
      .next (sidecarAt inputs (pre ++ code ++ post) (pre ++ code).length gas' mem' size' stack')

namespace execSidecarMicroBlock

variable {inputs : List Fp251} {limit steps fee n g : Nat}
variable {a b : List UInt8} {m m' m'' : Nat → UInt8} {s s' s'' : List EvmWord}

/-- Sequence two decoded blocks, passing the tail fee as a gas reserve. -/
theorem seq (ha : execSidecarMicroBlock inputs limit a steps fee m s m' s')
    (hb : execSidecarMicroBlock inputs limit b n g m' s' m'' s'') :
    execSidecarMicroBlock inputs limit (a ++ b) (steps + n) (fee + g) m s m'' s'' := by
  intro pre post size gas reserve hs hg
  obtain ⟨size₁, gas₁, hs₁, hg₁, hr₁⟩ := ha pre (b ++ post) size gas (g + reserve) hs (by omega)
  obtain ⟨size₂, gas₂, hs₂, hg₂, hr₂⟩ := hb (pre ++ a) post size₁ gas₁ reserve hs₁ (by omega)
  refine ⟨size₂, gas₂, hs₂, hg₂, ?_⟩
  simp only [List.append_assoc] at hr₁ hr₂ ⊢
  rw [runCancunFuel_add steps n _ _ hr₁]
  exact hr₂

theorem budget (ha : execSidecarMicroBlock inputs limit a steps fee m s m' s') (h : fee ≤ g) :
    execSidecarMicroBlock inputs limit a steps g m s m' s' := by
  intro pre post size gas reserve hs hg
  exact ha pre post size gas reserve hs (by omega)

end execSidecarMicroBlock

end Aurora.Mounts.JauneEvmMount
