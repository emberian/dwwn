module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
Contains s2n-bignum (MIT-0) and formosa-libjade (CC0-1.0) instruction fragments.
-/
public import Aurora.Mounts.VerifiedElfMount.Gf64Vpclmul
public import Aurora.Mounts.VerifiedElfMount.S2nBlocks
public import Aurora.Mounts.VerifiedElfMount.JadeBlocks

/-!
Guarded SysV calls to register blocks within the upstream routines. The input
registers are those at the named cut, not the entry arguments of the full
library. The executable adapters in tools/external_crypto_ffi.S project one
word into RAX, wipe scratch and return. These proofs concern the blocks and
their adapters, not entire Montgomery, divstep or KEM implementations.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
public section
namespace Aurora.Mounts.ExternalCryptoFfi
open Aurora.Mounts.VerifiedElfMount Aurora.Lift Aurora.Link Aurora.Core

/-- GNU as --64 -o wrapper.o tools/external_crypto_ffi.S, including symbol table. -/
@[expose] def image : ByteArray := ByteArray.mk ([
  0x7f, 0x45, 0x4c, 0x46, 0x02, 0x01, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x01, 0x00, 0x3e, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x98, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x40, 0x00, 0x08, 0x00, 0x07, 0x00,
  0x48, 0x31, 0xc0, 0x48, 0x85, 0xff, 0x74, 0x4a, 0x0f, 0xae, 0xe8, 0xc4, 0xc1, 0xf9, 0x6e, 0xc4,
  0xc4, 0xc1, 0xf9, 0x6e, 0xcd, 0xc4, 0xc1, 0xf9, 0x6e, 0xd6, 0xc4, 0xc1, 0xf9, 0x6e, 0xdf, 0x48,
  0x01, 0xf6, 0x4c, 0x0f, 0x42, 0xe1, 0x4c, 0x0f, 0x42, 0xea, 0x4d, 0x0f, 0x42, 0xf1, 0x4d, 0x0f,
  0x42, 0xfb, 0x4c, 0x89, 0xe0, 0x4c, 0x31, 0xe8, 0x4c, 0x31, 0xf0, 0x4c, 0x31, 0xf8, 0xc4, 0xc1,
  0xf9, 0x7e, 0xc4, 0xc4, 0xc1, 0xf9, 0x7e, 0xcd, 0xc4, 0xc1, 0xf9, 0x7e, 0xd6, 0xc4, 0xc1, 0xf9,
  0x7e, 0xdf, 0x48, 0x31, 0xff, 0x48, 0x31, 0xf6, 0x48, 0x31, 0xd2, 0x48, 0x31, 0xc9, 0x4d, 0x31,
  0xc0, 0x4d, 0x31, 0xc9, 0x4d, 0x31, 0xd2, 0x4d, 0x31, 0xdb, 0xc5, 0xfc, 0x77, 0xc3, 0x48, 0x31,
  0xc0, 0x48, 0x85, 0xff, 0x74, 0x0c, 0x0f, 0xae, 0xe8, 0x4d, 0x31, 0xc1, 0x4c, 0x31, 0xc6, 0x48,
  0x89, 0xf0, 0x48, 0x31, 0xff, 0x48, 0x31, 0xf6, 0x48, 0x31, 0xd2, 0x48, 0x31, 0xc9, 0x4d, 0x31,
  0xc0, 0x4d, 0x31, 0xc9, 0x4d, 0x31, 0xd2, 0x4d, 0x31, 0xdb, 0xc5, 0xfc, 0x77, 0xc3, 0x48, 0x31,
  0xc0, 0x48, 0x85, 0xff, 0x74, 0x52, 0x0f, 0xae, 0xe8, 0xc4, 0x41, 0x0d, 0xf9, 0xef, 0xc4, 0x41,
  0x05, 0xfd, 0xf6, 0xc5, 0x35, 0xf9, 0xfb, 0xc4, 0x41, 0x65, 0xfd, 0xc9, 0xc4, 0xc1, 0x55, 0xf9,
  0xdc, 0xc5, 0x9d, 0xfd, 0xed, 0xc5, 0x75, 0xf9, 0xe7, 0xc5, 0xc5, 0xfd, 0xc9, 0xc4, 0xc1, 0x4d,
  0xfd, 0xff, 0xc5, 0xb5, 0xf9, 0xf6, 0xc4, 0x41, 0x3d, 0xfd, 0xcd, 0xc4, 0x41, 0x0d, 0xf9, 0xc0,
  0xc4, 0x41, 0x2d, 0xfd, 0xe4, 0xc4, 0x41, 0x75, 0xf9, 0xd2, 0xc5, 0xa5, 0xfd, 0xcb, 0xc4, 0xc1,
  0x55, 0xf9, 0xdb, 0xc4, 0xe1, 0xf9, 0x7e, 0xf0, 0x48, 0x31, 0xff, 0x48, 0x31, 0xf6, 0x48, 0x31,
  0xd2, 0x48, 0x31, 0xc9, 0x4d, 0x31, 0xc0, 0x4d, 0x31, 0xc9, 0x4d, 0x31, 0xd2, 0x4d, 0x31, 0xdb,
  0xc5, 0xfc, 0x77, 0xc3, 0x48, 0x31, 0xc0, 0x48, 0x85, 0xff, 0x74, 0x15, 0x0f, 0xae, 0xe8, 0xc4,
  0x41, 0x2d, 0xdf, 0xe8, 0xc5, 0x15, 0xef, 0xe8, 0xc5, 0x95, 0xef, 0xc6, 0xc4, 0xe1, 0xf9, 0x7e,
  0xc0, 0x48, 0x31, 0xff, 0x48, 0x31, 0xf6, 0x48, 0x31, 0xd2, 0x48, 0x31, 0xc9, 0x4d, 0x31, 0xc0,
  0x4d, 0x31, 0xc9, 0x4d, 0x31, 0xd2, 0x4d, 0x31, 0xdb, 0xc5, 0xfc, 0x77, 0xc3, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x12, 0x00, 0x01, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x6e, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x14, 0x00, 0x00, 0x00, 0x12, 0x00, 0x01, 0x00, 0x6e, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x30, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x2c, 0x00, 0x00, 0x00, 0x12, 0x00, 0x01, 0x00,
  0x9e, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x76, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x40, 0x00, 0x00, 0x00, 0x12, 0x00, 0x01, 0x00, 0x14, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x39, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x61, 0x75, 0x72, 0x6f, 0x72, 0x61, 0x5f,
  0x70, 0x32, 0x35, 0x36, 0x5f, 0x73, 0x65, 0x6c, 0x65, 0x63, 0x74, 0x00, 0x61, 0x75, 0x72, 0x6f,
  0x72, 0x61, 0x5f, 0x64, 0x69, 0x76, 0x73, 0x74, 0x65, 0x70, 0x35, 0x39, 0x5f, 0x75, 0x70, 0x64,
  0x61, 0x74, 0x65, 0x00, 0x61, 0x75, 0x72, 0x6f, 0x72, 0x61, 0x5f, 0x6d, 0x6c, 0x6b, 0x65, 0x6d,
  0x37, 0x36, 0x38, 0x5f, 0x6e, 0x74, 0x74, 0x00, 0x61, 0x75, 0x72, 0x6f, 0x72, 0x61, 0x5f, 0x6b,
  0x65, 0x63, 0x63, 0x61, 0x6b, 0x34, 0x78, 0x5f, 0x63, 0x68, 0x69, 0x00, 0x00, 0x2e, 0x73, 0x79,
  0x6d, 0x74, 0x61, 0x62, 0x00, 0x2e, 0x73, 0x74, 0x72, 0x74, 0x61, 0x62, 0x00, 0x2e, 0x73, 0x68,
  0x73, 0x74, 0x72, 0x74, 0x61, 0x62, 0x00, 0x2e, 0x74, 0x65, 0x78, 0x74, 0x00, 0x2e, 0x64, 0x61,
  0x74, 0x61, 0x00, 0x2e, 0x62, 0x73, 0x73, 0x00, 0x2e, 0x6e, 0x6f, 0x74, 0x65, 0x2e, 0x47, 0x4e,
  0x55, 0x2d, 0x73, 0x74, 0x61, 0x63, 0x6b, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x1b, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
  0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x4d, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x21, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
  0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x8d, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x27, 0x00, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00,
  0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x8d, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x2c, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x8d, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x90, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x78, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x06, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x08, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x54, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x11, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x5c, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x3c, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] : List UInt8).toArray

inductive Block where
  | montmulP256Select | divstep59Update | mlkem768Butterfly | keccak4xChi
  deriving DecidableEq, Repr

@[expose] def symbol : Block → String
  | .montmulP256Select => "aurora_p256_select"
  | .divstep59Update => "aurora_divstep59_update"
  | .mlkem768Butterfly => "aurora_mlkem768_ntt"
  | .keccak4xChi => "aurora_keccak4x_chi"

@[expose] def offset : Block → Nat
  | .montmulP256Select => 0
  | .divstep59Update => 110
  | .mlkem768Butterfly => 158
  | .keccak4xChi => 276

@[expose] def skip : Block → UInt8
  | .montmulP256Select => 74
  | .divstep59Update => 12
  | .mlkem768Butterfly => 82
  | .keccak4xChi => 21

@[expose] def sliced (b : Block) : ElfSlicedFunc :=
  let size := 8 + (skip b).toNat + 28
  { symName := symbol b, machine := 62, textShIndex := 1, textOffset := 64,
    textSize := 333, symValue := offset b, symSize := size, fileOffset := 64 + offset b,
    bytes := baSliceBytes image (64 + offset b) size }

theorem extract (b : Block) :
    extractElf64FuncBytes image (symbol b) = some (sliced b) := by
  cases b <;> rfl

/-- Name resolution only returns one of the four statically indexed adapters.
No foreign library name is accepted merely because it exports a known symbol. -/
@[expose] def resolve (library name : String) : Option Block :=
  match library, name with
  | "s2n-bignum", "bignum_montmul_p256/select" => some .montmulP256Select
  | "s2n-bignum", "word_divstep59/update" => some .divstep59Update
  | "formosa-libjade", "jade_kem_mlkem_mlkem768_amd64_avx2/ntt" => some .mlkem768Butterfly
  | "formosa-libjade", "jade_kem_mlkem_mlkem768_amd64_avx2/keccak4x" => some .keccak4xChi
  | _, _ => none

structure Import (library name : String) where
  block : Block
  allowed : resolve library name = some block

theorem preVerificationBanned (name : String) :
    (Import "libcrux-sha3" name → False) ∧ (Import "libcrux-aes" name → False) ∧
    (Import "libcrux-p384" name → False) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨_, h⟩ <;> cases h

abbrev Ops := List (X86Instr × Nat)

@[expose] def core : Block → Ops
  | .montmulP256Select =>
    [(.vmovqGprToXmm 0 12,5), (.vmovqGprToXmm 1 13,5),
     (.vmovqGprToXmm 2 14,5), (.vmovqGprToXmm 3 15,5), (.addRR 6 6,3)] ++
    p256SelectOps ++
    [(.movRR 0 12,3), (.xorRR 0 13,3), (.xorRR 0 14,3), (.xorRR 0 15,3),
     (.vmovqXmmToGpr 12 0,5), (.vmovqXmmToGpr 13 1,5),
     (.vmovqXmmToGpr 14 2,5), (.vmovqXmmToGpr 15 3,5)]
  | .divstep59Update => divstepXorOps ++ [(.movRR 0 6,3)]
  | .mlkem768Butterfly => jadeNttOps ++ [(.vmovqXmmToGpr 0 6,5)]
  | .keccak4xChi => jadeKeccakOps ++ [(.vmovqXmmToGpr 0 0,5)]

@[expose] def headOps (b : Block) : Ops :=
  [(.xorRR 0 0,3), (.testRR 7 7,3), (.jzRel8 (skip b),2)]

@[expose] def wipe : Ops :=
  [(.xorRR 7 7,3), (.xorRR 6 6,3), (.xorRR 2 2,3), (.xorRR 1 1,3),
   (.xorRR 8 8,3), (.xorRR 9 9,3), (.xorRR 10 10,3), (.xorRR 11 11,3), (.vzeroall,3)]

@[expose] def tailOps (b : Block) (zero : Bool) : Ops :=
  if zero then wipe else (.lfence,3) :: core b ++ wipe

@[expose] def target (b : Block) (zero : Bool) : Nat :=
  if zero then 8 + (skip b).toNat else 8

@[expose] def retPc (b : Block) : Nat := target b true + 27

theorem decode (b : Block) (zero : Bool) :
    let code := (sliced b).bytes
    fetchBlock code 0 (headOps b) = (headOps b).map some ∧
    fetchBlock code (target b zero) (tailOps b zero) = (tailOps b zero).map some ∧
    fetchBlock code (retPc b) [(.ret,1)] = [some (.ret,1)] := by
  cases b <;> cases zero <;> exact ⟨rfl, rfl, rfl⟩

/-- Byte identity with the register blocks, independent of alternate encodings. -/
theorem upstream_bytes :
    baSliceBytes (sliced .montmulP256Select).bytes 34 16 = p256SelectBytes ∧
    baSliceBytes (sliced .divstep59Update).bytes 11 6 = divstepXorBytes ∧
    baSliceBytes (sliced .mlkem768Butterfly).bytes 11 74 = jadeNttCode ∧
    baSliceBytes (sliced .keccak4xChi).bytes 11 13 = jadeKeccakCode :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Branch-misprediction model. Speculative issue stops at a serializing
LFENCE. Otherwise use the same table and observations as the committed run.
No assumption about the window length or input registers. -/
@[expose] def speculativeTrace (code : ByteArray) : Nat → X86MachineState → List (IsaStepObs Nat)
  | 0, _ => []
  | n+1, s =>
    match decodeX86At code s.rip with
    | none | some (.lfence, _) => []
    | some op =>
      let obs := (evalStepRegion (x86InstrSem op) (encodeX86State s)).2
      match stepX86State s op.1 op.2 with
      | .next t => obs :: speculativeTrace code n t
      | _ => [obs]

theorem guard_fenced (b : Block) (window : Nat) (s : X86MachineState) :
    speculativeTrace (sliced b).bytes window {s with rip := 8} = [] := by
  cases b <;> cases window <;> rfl

theorem unfenced_load_rejected (s : X86MachineState) :
    speculativeTrace ⟨#[0x48,0x8b,0x07]⟩ 1 {s with rip := 0} ≠ [] := by
  have hd : decodeX86At ⟨#[0x48,0x8b,0x07]⟩ ({s with rip := 0} : X86MachineState).rip =
      some (.load 0 7 0, 3) := by
    change decodeX86At ⟨#[0x48,0x8b,0x07]⟩ 0 = _
    decide +kernel
  simp only [speculativeTrace, hd]
  split <;> simp

@[expose] def trace : Nat → Ops → List (IsaStepObs Nat)
  | _, [] => []
  | pc, (_,len) :: rest => .silent pc :: trace (pc+len) rest

@[expose] def result (b : Block) (r : X86ElfReg → UInt64) : UInt64 :=
  let g := fun i => r (.gpr i)
  let y := fun i => r (.ymmLane i 0)
  match b with
  | .montmulP256Select =>
    let pick := fun i j =>
      if decide ((g 6).toNat + (g 6).toNat ≥ 2^64) then g i else g j
    pick 1 12 ^^^ pick 2 13 ^^^ pick 9 14 ^^^ pick 11 15
  | .divstep59Update => g 6 ^^^ g 8
  | .mlkem768Butterfly => packedWord16 true (packedWord16 false (y 3) (y 9)) (y 6)
  | .keccak4xChi => ((~~~y 10) &&& y 8) ^^^ y 0 ^^^ y 6

@[expose] def start (s : X86MachineState) (b : Block) (z : Bool) (fuel : Nat) : X86MachineState :=
  { s with rip := target b z, meter := fuel, gpr := setFin16 s.gpr 0 0,
           cf := false, ofFlag := false, zf := z }

theorem headRun (s : X86MachineState) (b : Block) (fuel : Nat)
    (pc : s.rip = 0) (hm : s.meter = fuel+3) :
    runTracedSteps (x86ElfTable (sliced b).bytes) 3 s =
      some (start s b (s.gpr 7 == 0) fuel, trace 0 (headOps b)) := by
  refine runStraightLineSlice_sound _ _ _ (decode b true).1 _ _ _ ?_
  rcases s with ⟨g, y, cf, ofl, zf, mem, rip, halted, meter⟩
  dsimp only at pc hm
  subst rip meter
  have h : (g 7 &&& g 7) = g 7 := by simp
  dsimp only
  rw [← h]
  cases b <;> rfl

set_option maxHeartbeats 2000000 in
theorem tailRun (s : X86MachineState) (b : Block) (z : Bool) (fuel : Nat) :
    ∃ t : X86MachineState,
      replay (target b z) (tailOps b z)
        (start s b z (fuel + (tailOps b z).length)) =
        some (t, trace (target b z) (tailOps b z)) ∧
      t.rip = retPc b ∧ t.meter = fuel ∧ t.gpr 4 = s.gpr 4 ∧ t.mem = s.mem ∧
      t.gpr 0 = (if z then 0 else result b (encodeX86State s).regs) ∧
      sysvSaved s t ∧ sysvWiped t := by
  cases b <;> cases z <;> refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  all_goals
    intro r hr
    first
    | simp only [sysvAmd64Cc, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    | rcases List.mem_append.mp hr with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
        obtain ⟨l, _, rfl⟩ := List.mem_map.mp h
        rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl

@[expose] def steps (b : Block) (z : Bool) := 3 + (tailOps b z).length + 1

@[expose] def schedule (b : Block) (z : Bool) (sp : UInt64) : List (IsaStepObs Nat) :=
  (trace 0 (headOps b) ++ trace (target b z) (tailOps b z)) ++
    [{pc := retPc b, memAccesses := [(sp.toNat,8)], isDoitSafe := true, specCapSafe := true}]

/-- A witness assigning each memory its own initial register values, so paired
executions may hold different secrets. Only the trip guard and stack are shared. -/
abbrev Env := (UInt64 → UInt8) → X86ElfReg → UInt64

@[expose] def input (env : Env) (b : Block) (n sp : UInt64) (ret : Nat)
    (v : x86ElfSig.Val) : Prop :=
  v.regs = env v.mem ∧ v.regs (.gpr 7) = n ∧ v.regs (.gpr 4) = sp ∧
  stackOk sp = true ∧ (readMem64 v.mem (UInt64.ofNat sp.toNat)).toNat = ret ∧
  steps b (n == 0) ≤ v.meter

@[expose] def output (env : Env) (b : Block) (n sp : UInt64) (v : x86ElfSig.Val) : Prop :=
  v.regs (.gpr 0) = (if n == 0 then 0 else result b (env v.mem)) ∧
  v.regs (.gpr 4) = sp + 8 ∧ v.regs .flagHalted = 1

private theorem finishAbi (s t : X86MachineState) (fuel : Nat)
    (saved : sysvSaved s t) (wiped : sysvWiped t) :
    let u := { t with
      gpr := setFin16 t.gpr 4 (t.gpr 4 + 8), halted := true, meter := fuel,
      rip := (readMem64 t.mem (UInt64.ofNat (t.gpr 4).toNat)).toNat }
    sysvSaved s u ∧ sysvWiped u := by
  constructor
  · intro r hr
    refine Eq.trans ?_ (saved r hr)
    simp only [sysvAmd64Cc, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro r hr
    refine Eq.trans ?_ (wiped r hr)
    rcases List.mem_append.mp hr with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp h
      rfl

private theorem trace_ok (pc : Nat) (ops : Ops) :
    AllObsClean (trace pc ops) = true ∧ totalObsAccesses (trace pc ops) = 0 ∧
    totalObsCommits (trace pc ops) = 0 := by
  induction ops generalizing pc with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons op ops ih =>
    obtain ⟨_, len⟩ := op
    obtain ⟨clean, accesses, commits⟩ := ih (pc + len)
    refine ⟨allObsClean_append_pub [.silent pc] _ rfl clean, ?_, ?_⟩
    · change 0 + totalObsAccesses (trace (pc + len) ops) = 0
      rw [accesses]
    · change 0 + totalObsCommits (trace (pc + len) ops) = 0
      rw [commits]

private theorem schedule_ok (b : Block) (z : Bool) (sp : UInt64) :
    AllObsClean (schedule b z sp) = true ∧ totalObsAccesses (schedule b z sp) = 1 ∧
      totalObsCommits (schedule b z sp) = 0 := by
  obtain ⟨h, a, c⟩ := trace_ok 0 (headOps b)
  obtain ⟨h', a', c'⟩ := trace_ok (target b z) (tailOps b z)
  unfold schedule
  refine ⟨allObsClean_append_pub _ _ (allObsClean_append_pub _ _ h h') rfl, ?_, ?_⟩
  · rw [totalObsAccesses_append, totalObsAccesses_append, a, a']; rfl
  · rw [totalObsCommits_append, totalObsCommits_append, c, c']; rfl

set_option maxHeartbeats 800000 in
theorem external_block_inhabits_semFn {library name : String}
    (i : Import library name) (env : Env) (n sp : UInt64) (ret : Nat) (tag : ByteArray) :
    InhabitsSemFn (x86ElfTable (sliced i.block).bytes) sysvAmd64Cc 0 ret True
      (sysvRelSpec tag (input env i.block n sp ret))
      (sysvRelSpec tag (output env i.block n sp)) ⟨steps i.block (n == 0), 1, 0⟩ := by
  obtain ⟨b, _⟩ := i
  let z := n == 0
  obtain ⟨clean, accesses, coins⟩ := schedule_ok b z sp
  refine sysvRelational (sliced b).bytes 0 ret tag (input env b n sp ret)
    (output env b n sp) (steps b z) 1 (schedule b z sp) clean accesses coins ?_
  intro s pc pre
  obtain ⟨args, hn, hsp, ok, exitPc, hm⟩ := pre
  change s.gpr 7 = n at hn
  change s.gpr 4 = sp at hsp
  change 3 + (tailOps b z).length + 1 ≤ s.meter at hm
  obtain ⟨fuel, hf⟩ := Nat.exists_eq_add_of_le hm
  have first := headRun s b (fuel + 1 + (tailOps b z).length) pc (by omega)
  rw [hn] at first
  obtain ⟨t, mid, tr, tm, ts, mem, val, saved, wiped⟩ := tailRun s b z (fuel+1)
  have middle := runStraightLineSlice_sound _ _ _ (decode b z).2.1 _ _ _ mid
  have run := runTracedSteps_append _ _ _ _ _ _ _ _ first middle
  have last := runStraightLineSlice_sound _ _ _ (decode b z).2.2 _ _ _
    (replay_ret tr tm (by rw [ts, hsp]; exact ok))
  have all := runTracedSteps_append _ _ _ _ _ _ _ _ run last
  have stack := ts.trans hsp
  have abi := finishAbi s t fuel saved wiped
  let u := { t with
      gpr := setFin16 t.gpr 4 (t.gpr 4 + 8), halted := true, meter := fuel,
      rip := (readMem64 t.mem (UInt64.ofNat (t.gpr 4).toNat)).toNat }
  refine ⟨u, ?_, ?_, mem, ⟨?_, ?_, rfl⟩, abi⟩
  · simpa only [schedule, stack, steps, z, u, List.length_cons, List.length_nil] using all
  · change (readMem64 t.mem (UInt64.ofNat (t.gpr 4).toNat)).toNat = ret
    rw [stack, mem]
    exact exitPc
  · change t.gpr 0 = (if z then 0 else result b (env t.mem))
    rw [val, mem, args]; rfl
  · change t.gpr 4 + 8 = sp + 8
    rw [stack]


/-- Successful resolution, exact .o extraction, misprediction barrier and
semantic membership travel together through a checked import. -/
theorem mount {library name : String} (i : Import library name)
    (env : Env) (n sp : UInt64) (ret : Nat) (tag : ByteArray) :
    ∃ fn : ElfSlicedFunc,
      extractElf64FuncBytes image (symbol i.block) = some fn ∧
      (∀ w (s : X86MachineState), speculativeTrace fn.bytes w {s with rip := 8} = []) ∧
      InhabitsSemFn (x86ElfTable fn.bytes) sysvAmd64Cc 0 ret True
        (sysvRelSpec tag (input env i.block n sp ret))
        (sysvRelSpec tag (output env i.block n sp)) ⟨steps i.block (n == 0), 1, 0⟩ :=
  ⟨sliced i.block, extract i.block, guard_fenced i.block,
    external_block_inhabits_semFn i env n sp ret tag⟩

theorem approved :
    Nonempty (Import "s2n-bignum" "bignum_montmul_p256/select") ∧
    Nonempty (Import "s2n-bignum" "word_divstep59/update") ∧
    Nonempty (Import "formosa-libjade" "jade_kem_mlkem_mlkem768_amd64_avx2/ntt") ∧
    Nonempty (Import "formosa-libjade" "jade_kem_mlkem_mlkem768_amd64_avx2/keccak4x") :=
  ⟨⟨⟨.montmulP256Select, rfl⟩⟩, ⟨⟨.divstep59Update, rfl⟩⟩,
   ⟨⟨.mlkem768Butterfly, rfl⟩⟩, ⟨⟨.keccak4xChi, rfl⟩⟩⟩

open Aurora.Core.Umem

@[expose] def caller (b : Block) (n : UInt64) (v : UInt8) : X86MachineState :=
  { gpr := fun i => if i == 4 then 0x1000 else if i == 7 then n
                     else if i == 1 then v.toUInt64 else if i == 6 then 0x8000000000000000
                     else if i == 8 then v.toUInt64 else 0
    ymm := fun i => if i == 3 || i == 0 then ⟨v.toUInt64, 0, 0, 0⟩ else Ymm256.zero
    cf := false, ofFlag := false, zf := false, rip := 0, halted := false
    meter := steps b (n == 0)
    mem := fun p => if p == 0x1000 then 0x40 else if p == 0x1010 then v else 0 }

/-- Each concrete caller meets the mounted block's stack, argument and
meter contract for every secret byte, including on the skip path. -/
theorem caller_input (b : Block) (n : UInt64) (v : UInt8) :
    input (fun m => (encodeX86State (caller b n (m 0x1010))).regs)
      b n 0x1000 0x40 (encodeX86State (caller b n v)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩

/-- Two independent secrets traverse every adapter, including the skip case.
Every projection distinguishes the two witnesses on the nonzero path. -/
theorem caller_witness (b : Block) (n : UInt64) :
    let env : Env := fun m => (encodeX86State (caller b n (m 0x1010))).regs
    let tag := ByteArray.empty
    let Δ := UmemView.exclLeaf (.anchoredCell tag)
    ∃ s t : X86MachineState, s.rip = 0 ∧ t.rip = 0 ∧ SplitView Δ Δ .hole ∧
      (sysvRelSpec tag (input env b n 0x1000 0x40)).ViewRel Δ (encodeX86State s) (encodeX86State t) ∧
      (∀ r, r ∈ sysvAmd64Cc.calleeSaved → (encodeX86State s).regs r = (encodeX86State t).regs r) ∧
      result b (env s.mem) ≠ result b (env t.mem) := by
  refine ⟨caller b n 1, caller b n 2, rfl, rfl, rfl, ⟨rfl, ?_, ?_⟩, ?_, ?_⟩
  · exact caller_input b n 1
  · exact caller_input b n 2
  · intro r hr
    simp only [sysvAmd64Cc, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have independent (v : UInt8) :
        result b (encodeX86State (caller b n ((caller b n v).mem 0x1010))).regs =
        result b (encodeX86State (caller b 0 v)).regs := by
      cases b <;> rfl
    rw [independent 1, independent 2]
    cases b <;> decide +kernel

/-- The two ABI hypotheses used at RET hold together on a live nonzero
Montgomery selection. The input mask selects the second candidate. -/
theorem before_ret :
    let s := caller .montmulP256Select 1 2
    ∃ t : X86MachineState, sysvSaved s t ∧ sysvWiped t ∧
      t.rip = 109 ∧ t.gpr 0 = 2 ∧ t.mem = s.mem ∧ t.meter = 1 := by
  let s := caller .montmulP256Select 1 2
  obtain ⟨t, _, pc, budget, _, mem, value, saved, wiped⟩ :=
    tailRun s .montmulP256Select false 1
  refine ⟨t, saved, wiped, pc, value.trans ?_, mem, budget⟩
  unfold s
  decide +kernel

end Aurora.Mounts.ExternalCryptoFfi
