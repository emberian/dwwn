module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.VerifiedElfMount.MachineAndTable

/-! AVX2 register blocks from formosa-crypto/formosa-libjade, revision
`c9d8d2900b3c9fde6b343d297aa939cad3fa618f` (CC0-1.0 OR Apache-2.0),
`asm/mlkem/avx2/mlkem768_avx2_sct.s`. See `tools/check_jade_blocks.py`.

The first slice is the initial 64-way butterfly in `.L_poly_ntt$1`
(lines 6231–6258), split after its Montgomery products at line 6242.
The second is the first chi / iota output of
`.L_keccakf1600_avx2x4_nat$2` (lines 10327–10329). In both cases the
contract is between register cut points inside the named routine.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

public section

namespace Aurora.Mounts.VerifiedElfMount

open Aurora.Lift Aurora.Link

@[expose] def jadeNttCode : ByteArray := ⟨#[
  0xc4,0x41,0x0d,0xf9,0xef, 0xc4,0x41,0x05,0xfd,0xf6,
  0xc5,0x35,0xf9,0xfb, 0xc4,0x41,0x65,0xfd,0xc9,
  0xc4,0xc1,0x55,0xf9,0xdc, 0xc5,0x9d,0xfd,0xed,
  0xc5,0x75,0xf9,0xe7, 0xc5,0xc5,0xfd,0xc9,
  0xc4,0xc1,0x4d,0xfd,0xff, 0xc5,0xb5,0xf9,0xf6,
  0xc4,0x41,0x3d,0xfd,0xcd, 0xc4,0x41,0x0d,0xf9,0xc0,
  0xc4,0x41,0x2d,0xfd,0xe4, 0xc4,0x41,0x75,0xf9,0xd2,
  0xc5,0xa5,0xfd,0xcb, 0xc4,0xc1,0x55,0xf9,0xdb]⟩

@[expose] def jadeNttOps : List (X86Instr × Nat) :=
  [(.vpsubw true 13 14 15, 5), (.vpaddw true 14 15 14, 5),
   (.vpsubw true 15 9 3, 4),   (.vpaddw true 9 3 9, 5),
   (.vpsubw true 3 5 12, 5),   (.vpaddw true 5 12 5, 4),
   (.vpsubw true 12 1 7, 4),   (.vpaddw true 1 7 1, 4),
   (.vpaddw true 7 6 15, 5),   (.vpsubw true 6 9 6, 4),
   (.vpaddw true 9 8 13, 5),   (.vpsubw true 8 14 8, 5),
   (.vpaddw true 12 10 12, 5), (.vpsubw true 10 1 10, 5),
   (.vpaddw true 1 11 3, 4),   (.vpsubw true 3 5 11, 5)]

@[expose] def jadeKeccakCode : ByteArray := ⟨#[
  0xc4,0x41,0x2d,0xdf,0xe8, 0xc5,0x15,0xef,0xe8, 0xc5,0x95,0xef,0xc6]⟩

@[expose] def jadeKeccakOps : List (X86Instr × Nat) :=
  [(.vpandn true 13 10 8, 5), (.vpxor true 13 13 0, 4), (.vpxor true 0 13 6, 4)]

theorem jadeNttDecode : fetchBlock jadeNttCode 0 jadeNttOps = jadeNttOps.map some := by
  rfl

theorem jadeKeccakDecode : fetchBlock jadeKeccakCode 0 jadeKeccakOps = jadeKeccakOps.map some := by
  rfl

@[expose] def jadeNttTrace (pc : Nat) : List (IsaStepObs Nat) :=
  [0,5,10,14,19,24,28,32,36,41,45,50,55,60,65,69].map fun k => .silent (pc + k)

@[expose] def jadeKeccakTrace (pc : Nat) : List (IsaStepObs Nat) :=
  [.silent pc, .silent (pc + 5), .silent (pc + 9)]

/-- Keep the upper-lane selectors in the same form as `stepX86State`.
Reducing them before replay makes definitional equality unfold the entire
symbolic product at every reference to an upper lane. -/
@[expose] def jadePackedWrite (f : UInt64 → UInt64 → UInt64) (r : X86Reg → Ymm256)
    (d a b : X86Reg) : X86Reg → Ymm256 :=
  let x := r a
  let y := r b
  let is256 := true
  setFin16 r d ⟨f x.w0 y.w0, f x.w1 y.w1,
    if is256 then f x.w2 y.w2 else 0, if is256 then f x.w3 y.w3 else 0⟩

@[expose] def jadeNttAfter (s : X86MachineState) (pc fuel : Nat) : X86MachineState :=
  let r := s.ymm
  let r := jadePackedWrite (packedWord16 true) r 13 14 15
  let r := jadePackedWrite (packedWord16 false) r 14 15 14
  let r := jadePackedWrite (packedWord16 true) r 15 9 3
  let r := jadePackedWrite (packedWord16 false) r 9 3 9
  let r := jadePackedWrite (packedWord16 true) r 3 5 12
  let r := jadePackedWrite (packedWord16 false) r 5 12 5
  let r := jadePackedWrite (packedWord16 true) r 12 1 7
  let r := jadePackedWrite (packedWord16 false) r 1 7 1
  let r := jadePackedWrite (packedWord16 false) r 7 6 15
  let r := jadePackedWrite (packedWord16 true) r 6 9 6
  let r := jadePackedWrite (packedWord16 false) r 9 8 13
  let r := jadePackedWrite (packedWord16 true) r 8 14 8
  let r := jadePackedWrite (packedWord16 false) r 12 10 12
  let r := jadePackedWrite (packedWord16 true) r 10 1 10
  let r := jadePackedWrite (packedWord16 false) r 1 11 3
  let r := jadePackedWrite (packedWord16 true) r 3 5 11
  {s with rip := pc + 74, meter := fuel, ymm := r}

@[expose] def jadeKeccakAfter (s : X86MachineState) (pc fuel : Nat) : X86MachineState :=
  let r := s.ymm
  let r := jadePackedWrite (fun a b => (~~~a) &&& b) r 13 10 8
  let r := jadePackedWrite (· ^^^ ·) r 13 13 0
  let r := jadePackedWrite (· ^^^ ·) r 0 13 6
  {s with rip := pc + 13, meter := fuel, ymm := r}

private theorem jadeNttAt (code : ByteArray) (pc fuel : Nat) (place : pc = 0 ∨ pc = 11 ∨ pc = 54)
    (valid : fetchBlock code pc jadeNttOps = jadeNttOps.map some)
    (s : X86MachineState) (hp : s.rip = pc) (hm : s.meter = fuel + 16) :
    runTracedSteps (x86ElfTable code) 16 s = some (jadeNttAfter s pc fuel, jadeNttTrace pc) := by
  refine runStraightLineSlice_sound _ _ _ valid s _ _ ?_
  rcases s with ⟨g, y, cf, ofl, zf, mem, rip, halted, meter⟩
  dsimp only at hp hm
  subst rip meter
  rcases place with rfl | rfl | rfl <;> rfl

theorem jadeNttRun (code : ByteArray) (pc fuel : Nat) (place : pc = 0 ∨ pc = 11)
    (valid : fetchBlock code pc jadeNttOps = jadeNttOps.map some)
    (s : X86MachineState) (hp : s.rip = pc) (hm : s.meter = fuel + 16) :
    runTracedSteps (x86ElfTable code) 16 s = some (jadeNttAfter s pc fuel, jadeNttTrace pc) :=
  jadeNttAt code pc fuel (place.imp_right Or.inl) valid s hp hm

theorem jadeKeccakRun (code : ByteArray) (pc fuel : Nat) (place : pc = 0 ∨ pc = 11)
    (valid : fetchBlock code pc jadeKeccakOps = jadeKeccakOps.map some)
    (s : X86MachineState) (hp : s.rip = pc) (hm : s.meter = fuel + 3) :
    runTracedSteps (x86ElfTable code) 3 s = some (jadeKeccakAfter s pc fuel, jadeKeccakTrace pc) := by
  refine runStraightLineSlice_sound _ _ _ valid s _ _ ?_
  rcases s with ⟨g, y, cf, ofl, zf, mem, rip, halted, meter⟩
  dsimp only at hp hm
  subst rip meter
  rcases place with rfl | rfl <;> rfl

@[expose] def jadeMulCode : ByteArray := ⟨#[
  0xc5,0xed,0xd5,0xf7, 0xc5,0xdd,0xe5,0xdf,
  0xc4,0x41,0x6d,0xd5,0xc5, 0xc4,0x41,0x5d,0xe5,0xfd,
  0xc4,0x41,0x6d,0xd5,0xd3, 0xc4,0xc1,0x5d,0xe5,0xfb,
  0xc4,0x41,0x6d,0xd5,0xdc, 0xc4,0x41,0x5d,0xe5,0xe4,
  0xc5,0xcd,0xe5,0xf0, 0xc5,0x3d,0xe5,0xc0,
  0xc5,0x2d,0xe5,0xd0, 0xc5,0x25,0xe5,0xd8]⟩

@[expose] def jadeMulOps : List (X86Instr × Nat) :=
  [(.vpmullw true 6 2 7, 4),   (.vpmulhw true 3 4 7, 4),
   (.vpmullw true 8 2 13, 5),  (.vpmulhw true 15 4 13, 5),
   (.vpmullw true 10 2 11, 5), (.vpmulhw true 7 4 11, 5),
   (.vpmullw true 11 2 12, 5), (.vpmulhw true 12 4 12, 5),
   (.vpmulhw true 6 6 0, 4),   (.vpmulhw true 8 8 0, 4),
   (.vpmulhw true 10 10 0, 4), (.vpmulhw true 11 11 0, 4)]

@[expose] def jadeMulTrace : List (IsaStepObs Nat) :=
  [0,4,8,13,18,23,28,33,38,42,46,50].map IsaStepObs.silent

@[expose] def jadeMulAfter (s : X86MachineState) (fuel : Nat) : X86MachineState :=
  let r := s.ymm
  let r := jadePackedWrite (packedMul16 false) r 6 2 7
  let r := jadePackedWrite (packedMul16 true) r 3 4 7
  let r := jadePackedWrite (packedMul16 false) r 8 2 13
  let r := jadePackedWrite (packedMul16 true) r 15 4 13
  let r := jadePackedWrite (packedMul16 false) r 10 2 11
  let r := jadePackedWrite (packedMul16 true) r 7 4 11
  let r := jadePackedWrite (packedMul16 false) r 11 2 12
  let r := jadePackedWrite (packedMul16 true) r 12 4 12
  let r := jadePackedWrite (packedMul16 true) r 6 6 0
  let r := jadePackedWrite (packedMul16 true) r 8 8 0
  let r := jadePackedWrite (packedMul16 true) r 10 10 0
  let r := jadePackedWrite (packedMul16 true) r 11 11 0
  {s with rip := 54, meter := fuel, ymm := r}

@[expose] def jadeButterflyCode : ByteArray := ⟨(jadeMulCode.data.toList ++ jadeNttCode.data.toList).toArray⟩

theorem jadeButterflyRun (s : X86MachineState) (fuel : Nat) (hp : s.rip = 0)
    (hm : s.meter = fuel + 28) :
    runTracedSteps (x86ElfTable jadeButterflyCode) 28 s =
      some (jadeNttAfter (jadeMulAfter s (fuel + 16)) 54 fuel,
        jadeMulTrace ++ jadeNttTrace 54) := by
  refine runTracedSteps_append _ 12 16 _ (jadeMulAfter s (fuel + 16)) _ _ _ ?_ ?_
  · have valid : fetchBlock jadeButterflyCode 0 jadeMulOps = jadeMulOps.map some := by rfl
    refine runStraightLineSlice_sound _ _ _ valid s _ _ ?_
    rcases s with ⟨g, y, cf, ofl, zf, mem, rip, halted, meter⟩
    dsimp only at hp hm
    subst rip meter
    rfl
  · have valid : fetchBlock jadeButterflyCode 54 jadeNttOps = jadeNttOps.map some := by rfl
    exact jadeNttAt _ _ _ (.inr (.inr rfl)) valid _ rfl rfl

theorem jadeKeccakChiIota (s : X86MachineState) (fuel : Nat) (hp : s.rip = 0)
    (hm : s.meter = fuel + 3) :
    ∃ t : X86MachineState, runTracedSteps (x86ElfTable jadeKeccakCode) 3 s = some (t, jadeKeccakTrace 0) ∧
      AllObsClean (jadeKeccakTrace 0) = true ∧
      ∀ l : YmmLane, (t.ymm 0).get l =
        ((s.ymm 6).get l ^^^ ((~~~(s.ymm 10).get l) &&& (s.ymm 8).get l)) ^^^ (s.ymm 0).get l := by
  refine ⟨_, jadeKeccakRun _ 0 fuel (.inl rfl) jadeKeccakDecode s hp hm, rfl, ?_⟩
  intro l
  rw [UInt64.xor_assoc, UInt64.xor_comm ((s.ymm 6).get l)]
  rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl

/-- One of four 16-bit coefficients in each quadword of a YMM register. -/
@[expose] def jadeWord (w : UInt64) (i : Fin 4) : UInt16 :=
  (w >>> UInt64.ofNat (16 * i.val)).toUInt16

private theorem unpack (a b c d : UInt16) (i : Fin 4) :
    jadeWord (a.toUInt64 <<< 0 ||| b.toUInt64 <<< 16 ||| c.toUInt64 <<< 32 |||
      d.toUInt64 <<< 48) i =
      (match i with | 0 => a | 1 => b | 2 => c | 3 => d) := by
  apply UInt16.toBitVec_inj.mp
  let w := a.toBitVec.setWidth 64 <<< 0 ||| b.toBitVec.setWidth 64 <<< 16 |||
    c.toBitVec.setWidth 64 <<< 32 ||| d.toBitVec.setWidth 64 <<< 48
  change (w >>> ((UInt64.ofNat (16 * i.val)).toNat % 64)).setWidth 16 = _
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have high (v : BitVec 16) (k : Nat) (h : 16 ≤ k) : v.getLsbD k = false :=
    BitVec.getLsbD_of_ge v k h
  rcases lane_cases i with rfl | rfl | rfl | rfl <;> first
    | change ((w >>> 0).setWidth 16).getLsbD j = a.toBitVec.getLsbD j
    | change ((w >>> 16).setWidth 16).getLsbD j = b.toBitVec.getLsbD j
    | change ((w >>> 32).setWidth 16).getLsbD j = c.toBitVec.getLsbD j
    | change ((w >>> 48).setWidth 16).getLsbD j = d.toBitVec.getLsbD j
  all_goals
    simp only [w, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    simp (disch := omega) only [high, decide_eq_true, decide_eq_false,
      Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_or,
      Nat.add_sub_cancel_left, Nat.zero_add, Nat.sub_zero]

private theorem unpackAddSub (sub : Bool) (a b : UInt64) (i : Fin 4) :
    jadeWord (packedWord16 sub a b) i =
      if sub then jadeWord a i - jadeWord b i else jadeWord a i + jadeWord b i := by
  unfold packedWord16
  rw [unpack]
  rcases lane_cases i with rfl | rfl | rfl | rfl <;> rfl

@[expose] def jadeSignedProduct (hi : Bool) (a b : UInt16) : UInt16 :=
  let p := a.toInt16.toInt * b.toInt16.toInt
  UInt16.ofNat (((if hi then p / 65536 else p) % 65536).toNat)

private theorem unpackMul (hi : Bool) (a b : UInt64) (i : Fin 4) :
    jadeWord (packedMul16 hi a b) i = jadeSignedProduct hi (jadeWord a i) (jadeWord b i) := by
  unfold packedMul16
  rw [unpack]
  rcases lane_cases i with rfl | rfl | rfl | rfl <;> rfl

/-- Scalar butterfly, with the precomputed twiddle pair from libjade's
`__butterfly64x`. The arithmetic is signed-high multiplication followed
by wrapping 16-bit addition/subtraction, even for non-canonical inputs. -/
@[expose] def jadeButterfly16 (x y zl zh q : UInt16) : UInt16 × UInt16 :=
  let correction := jadeSignedProduct true (jadeSignedProduct false zl y) q
  let t := jadeSignedProduct true zh y - correction
  (x + t, x - t)

private theorem scalarPair (x y zl zh q : UInt64) (i : Fin 4) :
    let hi := packedMul16 true zh y
    let correction := packedMul16 true (packedMul16 false zl y) q
    (jadeWord (packedWord16 true (packedWord16 false hi x) correction) i,
     jadeWord (packedWord16 false correction (packedWord16 true x hi)) i) =
      jadeButterfly16 (jadeWord x i) (jadeWord y i) (jadeWord zl i) (jadeWord zh i) (jadeWord q i) := by
  simp only [jadeButterfly16, unpackAddSub, unpackMul, Bool.false_eq_true, ↓reduceIte]
  generalize jadeSignedProduct true _ (jadeWord q i) = c
  generalize jadeSignedProduct true (jadeWord zh i) _ = h
  generalize jadeWord x i = a
  rw [UInt16.sub_eq_add_neg a (h-c), UInt16.neg_sub]
  simp only [UInt16.sub_eq_add_neg]
  exact Prod.ext (by ac_rfl) (by ac_rfl)

@[expose] def jadeGroup (s t : X86MachineState) (left right sum diff : X86Reg)
    (l : YmmLane) (i : Fin 4) : Prop :=
  let arg := fun r => jadeWord ((s.ymm r).get l) i
  (jadeWord ((t.ymm sum).get l) i, jadeWord ((t.ymm diff).get l) i) =
    jadeButterfly16 (arg left) (arg right) (arg 2) (arg 4) (arg 0)

theorem jadeButterfly64x (s : X86MachineState) (fuel : Nat) (hp : s.rip = 0)
    (hm : s.meter = fuel + 28) :
    ∃ t : X86MachineState, runTracedSteps (x86ElfTable jadeButterflyCode) 28 s =
        some (t, jadeMulTrace ++ jadeNttTrace 54) ∧
      AllObsClean (jadeMulTrace ++ jadeNttTrace 54) = true ∧
      t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rip = 128 ∧ t.meter = fuel ∧
      ∀ l i, jadeGroup s t 9 7 6 7 l i ∧ jadeGroup s t 14 13 8 9 l i ∧
        jadeGroup s t 1 11 10 12 l i ∧ jadeGroup s t 5 12 3 1 l i := by
  refine ⟨_, jadeButterflyRun s fuel hp hm, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro l i
  let x := fun r => (s.ymm r).get l
  have h := And.intro (scalarPair (x 9) (x 7) (x 2) (x 4) (x 0) i)
    (And.intro (scalarPair (x 14) (x 13) (x 2) (x 4) (x 0) i)
      (And.intro (scalarPair (x 1) (x 11) (x 2) (x 4) (x 0) i)
        (scalarPair (x 5) (x 12) (x 2) (x 4) (x 0) i)))
  rcases lane_cases l with rfl | rfl | rfl | rfl <;> exact h

theorem jadeRejectsWrongPackedOpcode :
    decodeX86At ⟨#[0xc4,0x41,0x0d,0xfd,0xef]⟩ 0 ≠ some (.vpsubw true 13 14 15, 5) ∧
    decodeX86At ⟨#[0xc4,0x41,0x2d,0xdf]⟩ 0 = none ∧
    packedWord16 false 65535 1 = 0 ∧ packedMul16 true 65535 1 = 65535 := by
  decide +kernel

end Aurora.Mounts.VerifiedElfMount
