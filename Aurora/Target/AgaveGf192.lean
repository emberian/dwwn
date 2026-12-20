module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.SbpfV3Core

/-! Polynomial-basis field operations for sBPFv3. The only integer multiplications
select between a word and zero by multiplying by a single bit. For the cubic
extension, reuse the six-product schedule from FieldsSoA.gf192MulExec.

Each address is a signed byte displacement from r10. The emitter reserves
[r10 - 3000, r10 - 2936) for partial products and two saved registers. Operands
and destination must be mapped outside this scratch interval. For multiplication, squaring and scaling all source reads
precede the first destination write, so output can overlap either input.
The clobber set is r0 through r5. All branches depend only on the bit count. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Target.SbpfV3

namespace GfKernel

/-- r1 is the multiplier, r2 the multiplicand, r0 the running XOR.
r4 = 63, r5 = 1, r7 = 0x1b. Decrement the positive loop count in r6. -/
@[expose] def cycle : List SbpfInsn :=
  [.mov64Reg .r3 .r1, .and64 .r3 .r5, .mul64 .r3 .r2, .xor64 .r0 .r3,
   .mov64Reg .r3 .r2, .rsh64 .r3 .r4, .lsh64 .r2 .r5, .mul64 .r3 .r7,
   .xor64 .r2 .r3, .rsh64 .r1 .r5, .add64Imm .r6 0xffffffff,
   .jneImm .r6 0 (0 - 12)]

@[expose] def product (bits : Nat) : List SbpfInsn :=
  .mov32Imm .r0 0 ::
    (if bits = 0 then [] else .mov32Imm .r6 (UInt32.ofNat (min bits 64)) :: cycle)

@[expose] def scratch : UInt16 := 0 - 3000

@[expose] def setup : List SbpfInsn :=
  [.stxdw .r10 .r6 (scratch+48), .stxdw .r10 .r7 (scratch+56),
   .mov32Imm .r4 63, .mov32Imm .r5 1, .mov32Imm .r7 0x1b]

@[expose] def restore : List SbpfInsn :=
  [.ldxdw .r6 .r10 (scratch+48), .ldxdw .r7 .r10 (scratch+56)]

@[expose] def direct (a b out : UInt16) (bits : Nat) : List SbpfInsn :=
  [.ldxdw .r1 .r10 a, .ldxdw .r2 .r10 b] ++ product bits ++ [.stxdw .r10 .r0 (scratch+out)]

@[expose] def mixed (a b i j out : UInt16) : List SbpfInsn :=
  [.ldxdw .r1 .r10 (a+i), .ldxdw .r3 .r10 (a+j), .xor64 .r1 .r3,
   .ldxdw .r2 .r10 (b+i), .ldxdw .r3 .r10 (b+j), .xor64 .r2 .r3] ++
    product 64 ++ [.stxdw .r10 .r0 (scratch+out)]

@[expose] def combine (dst first : UInt16) (rest : List UInt16) : List SbpfInsn :=
  [.ldxdw .r0 .r10 (scratch+first)] ++
    (rest.flatMap fun off => [.ldxdw .r1 .r10 (scratch+off), .xor64 .r0 .r1]) ++
    [.stxdw .r10 .r0 dst]

end GfKernel

open GfKernel

/-- Three limbwise XORs. The destination may coincide with either source.
Callers with partially overlapping fields must use a separate output. -/
@[expose] def gfAddCode (dst a b : UInt16) : List SbpfInsn :=
  (List.range 3).flatMap fun i =>
    let k := UInt16.ofNat (8*i)
    [.ldxdw .r1 .r10 (a+k), .ldxdw .r2 .r10 (b+k), .xor64 .r1 .r2,
     .stxdw .r10 .r1 (dst+k)]

theorem gfAddCode_length (dst a b : UInt16) : (gfAddCode dst a b).length = 12 := rfl

/-- Multiply modulo Z³ + Z + 1 over GF(2⁶⁴). The three direct and three
mixed products are retained, in that order, until the reduction. -/
@[expose] def gfMulCode (dst a b : UInt16) : List SbpfInsn :=
  setup ++
  direct a b 0 64 ++ direct (a+8) (b+8) 8 64 ++ direct (a+16) (b+16) 16 64 ++
  mixed a b 0 8 24 ++ mixed a b 0 16 32 ++ mixed a b 8 16 40 ++
  combine dst 0 [40,8,16] ++ combine (dst+8) 24 [0,40] ++ combine (dst+16) 32 [0,8] ++
  restore

/-- Frobenius square using Z⁴ = Z² + Z. -/
@[expose] def gfSquareCode (dst a : UInt16) : List SbpfInsn :=
  setup ++
  direct a a 0 64 ++ direct (a+8) (a+8) 8 64 ++ direct (a+16) (a+16) 16 64 ++
  combine dst 0 [] ++ combine (dst+8) 16 [] ++ combine (dst+16) 8 [16] ++
  restore

/-- Multiply each limb by the low min(bits,64) bits of a single scalar. -/
@[expose] def gfScaleCode (dst a scalar : UInt16) (bits : Nat) : List SbpfInsn :=
  setup ++
  direct scalar a 0 bits ++ direct scalar (a+8) 8 bits ++ direct scalar (a+16) 16 bits ++
  combine dst 0 [] ++ combine (dst+8) 8 [] ++ combine (dst+16) 16 [] ++
  restore

set_option maxRecDepth 2048 in
theorem gfMulCode_length (dst a b : UInt16) : (gfMulCode dst a b).length = 141 := rfl
theorem gfSquareCode_length (dst a : UInt16) : (gfSquareCode dst a).length = 66 := rfl
theorem gfScaleCode_length (dst a scalar : UInt16) (bits : Nat) :
    (gfScaleCode dst a scalar bits).length = if bits = 0 then 25 else 64 := by
  cases bits <;> rfl

end Aurora.Target.ChainPackage
end
