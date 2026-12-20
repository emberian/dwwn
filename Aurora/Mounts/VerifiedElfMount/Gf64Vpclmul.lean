module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.VerifiedElfMount.MachineAndTable

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

public section

namespace Aurora.Mounts.VerifiedElfMount

open Aurora.Core
open Aurora.Core.Umem
open Aurora.Core.Syntax
open Aurora.Lift
open Aurora.Link

/-! ## 4. ELF64 relocatable assembled with GNU as 2.43.1 -/

/-- Complete object bytes from `as --64 -o crypto.o tools/verified_elf.S`.
    The symbol table and section table are part of this literal input. -/
@[expose] def verifiedCryptoElf64Image : ByteArray := ByteArray.mk ([
    0x7f, 0x45, 0x4c, 0x46, 0x02, 0x01, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x01, 0x00, 0x3e, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xb8, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x40, 0x00, 0x08, 0x00, 0x07, 0x00,
    0xc4, 0xe1, 0xf9, 0x6e, 0xc7, 0xc4, 0xe1, 0xf9, 0x6e, 0xce, 0xc4, 0xe3, 0x79, 0x44, 0xc1, 0x00,
    0xc5, 0xf1, 0x73, 0xd8, 0x08, 0xc5, 0xe9, 0x73, 0xd1, 0x3c, 0xc5, 0xe1, 0x73, 0xd1, 0x3d, 0xc5,
    0xf1, 0xef, 0xca, 0xc5, 0xf1, 0xef, 0xcb, 0xc5, 0xe9, 0x73, 0xf1, 0x01, 0xc5, 0xe1, 0x73, 0xf1,
    0x03, 0xc5, 0xd9, 0x73, 0xf1, 0x04, 0xc5, 0xf9, 0xef, 0xc1, 0xc5, 0xf9, 0xef, 0xc2, 0xc5, 0xf9,
    0xef, 0xc3, 0xc5, 0xf9, 0xef, 0xc4, 0xc4, 0xe1, 0xf9, 0x7e, 0xc0, 0x48, 0x31, 0xff, 0x48, 0x31,
    0xf6, 0x48, 0x31, 0xd2, 0x48, 0x31, 0xc9, 0x4d, 0x31, 0xc0, 0x4d, 0x31, 0xc9, 0x4d, 0x31, 0xd2,
    0x4d, 0x31, 0xdb, 0xc5, 0xfc, 0x77, 0xc3, 0xc4, 0xe1, 0xf9, 0x6e, 0xc7, 0xc4, 0xe1, 0xf9, 0x6e,
    0xce, 0xc4, 0xe1, 0xf9, 0x6e, 0xd2, 0xc4, 0xe1, 0xf9, 0x6e, 0xd9, 0xc4, 0xc1, 0xf9, 0x6e, 0xe0,
    0xc4, 0xc1, 0xf9, 0x6e, 0xe9, 0xc4, 0xc1, 0xf9, 0x6e, 0xf2, 0x48, 0x31, 0xc0, 0x48, 0x31, 0xc9,
    0x4d, 0x31, 0xc0, 0x4d, 0x31, 0xc9, 0xc4, 0xe1, 0xf9, 0x7e, 0xd2, 0x4d, 0x31, 0xdb, 0xc4, 0xc1,
    0xf9, 0x7e, 0xc2, 0xc4, 0xc2, 0xcb, 0xf6, 0xfa, 0x66, 0x48, 0x0f, 0x38, 0xf6, 0xc6, 0xf3, 0x48,
    0x0f, 0x38, 0xf6, 0xcf, 0xc4, 0xc1, 0xf9, 0x7e, 0xca, 0xc4, 0xc2, 0xcb, 0xf6, 0xfa, 0x66, 0x48,
    0x0f, 0x38, 0xf6, 0xce, 0xf3, 0x4c, 0x0f, 0x38, 0xf6, 0xc7, 0x66, 0x4d, 0x0f, 0x38, 0xf6, 0xc3,
    0xf3, 0x4d, 0x0f, 0x38, 0xf6, 0xcb, 0x66, 0x4d, 0x0f, 0x38, 0xf6, 0xcb, 0x48, 0x89, 0xc2, 0xc4,
    0xc1, 0xf9, 0x7e, 0xf2, 0xc4, 0xc2, 0xeb, 0xf6, 0xfa, 0x4d, 0x31, 0xdb, 0xc4, 0xc1, 0xf9, 0x7e,
    0xe2, 0xc4, 0xc2, 0xcb, 0xf6, 0xfa, 0x66, 0x48, 0x0f, 0x38, 0xf6, 0xc6, 0xf3, 0x48, 0x0f, 0x38,
    0xf6, 0xcf, 0xc4, 0xc1, 0xf9, 0x7e, 0xea, 0xc4, 0xc2, 0xcb, 0xf6, 0xfa, 0x66, 0x48, 0x0f, 0x38,
    0xf6, 0xce, 0xf3, 0x4c, 0x0f, 0x38, 0xf6, 0xc7, 0x66, 0x4d, 0x0f, 0x38, 0xf6, 0xc3, 0xf3, 0x4d,
    0x0f, 0x38, 0xf6, 0xcb, 0x66, 0x4d, 0x0f, 0x38, 0xf6, 0xcb, 0x48, 0x89, 0xc8, 0x4c, 0x89, 0xc1,
    0x4d, 0x89, 0xc8, 0x4d, 0x89, 0xd9, 0xc4, 0xe1, 0xf9, 0x7e, 0xda, 0x4d, 0x31, 0xdb, 0xc4, 0xc1,
    0xf9, 0x7e, 0xc2, 0xc4, 0xc2, 0xcb, 0xf6, 0xfa, 0x66, 0x48, 0x0f, 0x38, 0xf6, 0xc6, 0xf3, 0x48,
    0x0f, 0x38, 0xf6, 0xcf, 0xc4, 0xc1, 0xf9, 0x7e, 0xca, 0xc4, 0xc2, 0xcb, 0xf6, 0xfa, 0x66, 0x48,
    0x0f, 0x38, 0xf6, 0xce, 0xf3, 0x4c, 0x0f, 0x38, 0xf6, 0xc7, 0x66, 0x4d, 0x0f, 0x38, 0xf6, 0xc3,
    0xf3, 0x4d, 0x0f, 0x38, 0xf6, 0xcb, 0x66, 0x4d, 0x0f, 0x38, 0xf6, 0xcb, 0x48, 0x89, 0xc2, 0xc4,
    0xc1, 0xf9, 0x7e, 0xf2, 0xc4, 0xc2, 0xeb, 0xf6, 0xfa, 0x4d, 0x31, 0xdb, 0xc4, 0xc1, 0xf9, 0x7e,
    0xe2, 0xc4, 0xc2, 0xcb, 0xf6, 0xfa, 0x66, 0x48, 0x0f, 0x38, 0xf6, 0xc6, 0xf3, 0x48, 0x0f, 0x38,
    0xf6, 0xcf, 0xc4, 0xc1, 0xf9, 0x7e, 0xea, 0xc4, 0xc2, 0xcb, 0xf6, 0xfa, 0x66, 0x48, 0x0f, 0x38,
    0xf6, 0xce, 0xf3, 0x4c, 0x0f, 0x38, 0xf6, 0xc7, 0x66, 0x4d, 0x0f, 0x38, 0xf6, 0xc3, 0xf3, 0x4d,
    0x0f, 0x38, 0xf6, 0xcb, 0x66, 0x4d, 0x0f, 0x38, 0xf6, 0xcb, 0x48, 0x89, 0xc8, 0x4c, 0x89, 0xc1,
    0x4d, 0x89, 0xc8, 0x4d, 0x89, 0xd9, 0xc4, 0xc1, 0xf9, 0x7e, 0xe2, 0xc4, 0xc1, 0xf9, 0x7e, 0xeb,
    0x48, 0x89, 0xc6, 0x48, 0x89, 0xcf, 0x4c, 0x29, 0xd0, 0x4c, 0x19, 0xd9, 0x49, 0x83, 0xd8, 0x00,
    0x48, 0x0f, 0x42, 0xc6, 0x48, 0x0f, 0x42, 0xcf, 0x48, 0x89, 0xca, 0x48, 0x31, 0xff, 0x48, 0x31,
    0xf6, 0x48, 0x31, 0xc9, 0x4d, 0x31, 0xc0, 0x4d, 0x31, 0xc9, 0x4d, 0x31, 0xd2, 0x4d, 0x31, 0xdb,
    0xc5, 0xfc, 0x77, 0xc3, 0x49, 0x89, 0xd1, 0x48, 0x89, 0xf8, 0x48, 0x85, 0xc9, 0x74, 0x4a, 0x48,
    0x89, 0xc2, 0xc4, 0x62, 0xc3, 0xf6, 0xd6, 0x48, 0x89, 0xfa, 0xc4, 0x42, 0xfb, 0xf6, 0xd8, 0x48,
    0x89, 0xc2, 0xc4, 0x42, 0xfb, 0xf6, 0xd9, 0x48, 0x31, 0xd2, 0x66, 0x48, 0x0f, 0x38, 0xf6, 0xf8,
    0xf3, 0x4d, 0x0f, 0x38, 0xf6, 0xd3, 0x66, 0x4c, 0x0f, 0x38, 0xf6, 0xd2, 0xf3, 0x48, 0x0f, 0x38,
    0xf6, 0xd2, 0x4c, 0x89, 0xd0, 0x48, 0x83, 0xd2, 0x00, 0x4c, 0x29, 0xc8, 0x48, 0x83, 0xda, 0x00,
    0x49, 0x0f, 0x42, 0xc2, 0x48, 0xff, 0xc9, 0x75, 0xb6, 0x48, 0x31, 0xff, 0x48, 0x31, 0xf6, 0x48,
    0x31, 0xd2, 0x48, 0x31, 0xc9, 0x4d, 0x31, 0xc0, 0x4d, 0x31, 0xc9, 0x4d, 0x31, 0xd2, 0x4d, 0x31,
    0xdb, 0xc5, 0xfc, 0x77, 0xc3, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x01, 0x00, 0x00, 0x00, 0x12, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x67, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x1c, 0x00, 0x00, 0x00, 0x12, 0x00, 0x01, 0x00,
    0x67, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xad, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x37, 0x00, 0x00, 0x00, 0x12, 0x00, 0x01, 0x00, 0x14, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x71, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x61, 0x75, 0x72, 0x6f, 0x72, 0x61, 0x5f,
    0x67, 0x66, 0x36, 0x34, 0x5f, 0x76, 0x70, 0x63, 0x6c, 0x6d, 0x75, 0x6c, 0x5f, 0x78, 0x38, 0x36,
    0x5f, 0x36, 0x34, 0x00, 0x61, 0x75, 0x72, 0x6f, 0x72, 0x61, 0x5f, 0x73, 0x32, 0x6e, 0x5f, 0x6d,
    0x6f, 0x6e, 0x74, 0x6d, 0x75, 0x6c, 0x32, 0x5f, 0x78, 0x38, 0x36, 0x5f, 0x36, 0x34, 0x00, 0x61,
    0x75, 0x72, 0x6f, 0x72, 0x61, 0x5f, 0x73, 0x32, 0x6e, 0x5f, 0x6d, 0x6f, 0x6e, 0x74, 0x6d, 0x75,
    0x6c, 0x5f, 0x78, 0x38, 0x36, 0x5f, 0x36, 0x34, 0x00, 0x00, 0x2e, 0x73, 0x79, 0x6d, 0x74, 0x61,
    0x62, 0x00, 0x2e, 0x73, 0x74, 0x72, 0x74, 0x61, 0x62, 0x00, 0x2e, 0x73, 0x68, 0x73, 0x74, 0x72,
    0x74, 0x61, 0x62, 0x00, 0x2e, 0x74, 0x65, 0x78, 0x74, 0x00, 0x2e, 0x64, 0x61, 0x74, 0x61, 0x00,
    0x2e, 0x62, 0x73, 0x73, 0x00, 0x2e, 0x6e, 0x6f, 0x74, 0x65, 0x2e, 0x47, 0x4e, 0x55, 0x2d, 0x73,
    0x74, 0x61, 0x63, 0x6b, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x1b, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
    0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x85, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x21, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
    0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xc5, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x27, 0x00, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00,
    0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xc5, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x2c, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xc5, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xc8, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x60, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x06, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x28, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x51, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x11, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x79, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x3c, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] : List UInt8).toArray

/-- `aurora_gf64_vpclmul_x86_64` at file offset 64 (.text + 0), 103 bytes. -/
@[expose] def gf64VpclmulCode : ByteArray :=
  baSliceBytes verifiedCryptoElf64Image 64 103

@[expose] def gf64VpclmulSliced : ElfSlicedFunc where
  symName     := "aurora_gf64_vpclmul_x86_64"
  machine     := 62
  textShIndex := 1
  textOffset  := 64
  textSize    := 645
  symValue    := 0
  symSize     := 103
  fileOffset  := 64
  bytes       := gf64VpclmulCode

/-- `aurora_s2n_montmul2_x86_64` at file offset 167 (.text + 103), 429 bytes. -/
@[expose] def s2nMontmul2Code : ByteArray :=
  baSliceBytes verifiedCryptoElf64Image 167 429

@[expose] def s2nMontmul2Sliced : ElfSlicedFunc where
  symName     := "aurora_s2n_montmul2_x86_64"
  machine     := 62
  textShIndex := 1
  textOffset  := 64
  textSize    := 645
  symValue    := 103
  symSize     := 429
  fileOffset  := 167
  bytes       := s2nMontmul2Code

/-- `aurora_s2n_montmul_x86_64` at file offset 596 (.text + 532), 113 bytes. -/
@[expose] def s2nMontmulCode : ByteArray :=
  baSliceBytes verifiedCryptoElf64Image 596 113

@[expose] def s2nMontmulSliced : ElfSlicedFunc where
  symName     := "aurora_s2n_montmul_x86_64"
  machine     := 62
  textShIndex := 1
  textOffset  := 64
  textSize    := 645
  symValue    := 532
  symSize     := 113
  fileOffset  := 596
  bytes       := s2nMontmulCode

theorem verifiedCryptoElf64_extract_both :
    verifiedCryptoElf64Image.size = 1464 ∧
    extractElf64FuncBytes verifiedCryptoElf64Image "aurora_gf64_vpclmul_x86_64" = some gf64VpclmulSliced ∧
    extractElf64FuncBytes verifiedCryptoElf64Image "aurora_s2n_montmul2_x86_64" = some s2nMontmul2Sliced ∧
    gf64VpclmulSliced.bytes.size = 103 ∧ s2nMontmul2Sliced.bytes.size = 429 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem verifiedCryptoElf64_extract_loop :
    extractElf64FuncBytes verifiedCryptoElf64Image "aurora_s2n_montmul_x86_64" = some s2nMontmulSliced ∧
    s2nMontmulSliced.bytes.size = 113 := ⟨rfl, rfl⟩

/-! ## 5. Functional Equivalence & `InhabitsSemFn` for `"aurora_gf64_vpclmul_x86_64"` -/

/-- Exact 5-shift `0x1b` polynomial reduction of a 128-bit product `(lo, hi)` modulo
$X^{64} + X^4 + X^3 + X + 1$. -/
@[expose] def gf64Reduce (lo hi : BitVec 64) : BitVec 64 :=
  let x := hi ^^^ (hi >>> 60) ^^^ (hi >>> 61)
  lo ^^^ x ^^^ (x <<< 1) ^^^ (x <<< 3) ^^^ (x <<< 4)

/-- 128-bit polynomial reduction view of `gf64Reduce`. -/
@[expose] def gf64Reduce128 (p : BitVec 128) : BitVec 64 :=
  gf64Reduce (p.setWidth 64) ((p >>> 64).setWidth 64)

private theorem bv64_ushiftRight_xor (a b : BitVec 64) (k : Nat) :
    (a ^^^ b) >>> k = (a >>> k) ^^^ (b >>> k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

private theorem bv64_shiftLeft_xor (a b : BitVec 64) (k : Nat) :
    (a ^^^ b) <<< k = (a <<< k) ^^^ (b <<< k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  by_cases hlt : i < k <;> simp [hlt]

private theorem bv64_xor_interchange (a b c d : BitVec 64) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> cases d.getLsbD i <;> rfl

private theorem gf64Reduce_xor (lo₁ hi₁ lo₂ hi₂ : BitVec 64) :
    gf64Reduce (lo₁ ^^^ lo₂) (hi₁ ^^^ hi₂) = gf64Reduce lo₁ hi₁ ^^^ gf64Reduce lo₂ hi₂ := by
  unfold gf64Reduce
  let x₁ := hi₁ ^^^ (hi₁ >>> 60) ^^^ (hi₁ >>> 61)
  let x₂ := hi₂ ^^^ (hi₂ >>> 60) ^^^ (hi₂ >>> 61)
  have hx : (hi₁ ^^^ hi₂) ^^^ ((hi₁ ^^^ hi₂) >>> 60) ^^^ ((hi₁ ^^^ hi₂) >>> 61) = x₁ ^^^ x₂ := by
    rw [bv64_ushiftRight_xor, bv64_ushiftRight_xor,
        bv64_xor_interchange hi₁ hi₂ (hi₁ >>> 60) (hi₂ >>> 60),
        bv64_xor_interchange (hi₁ ^^^ (hi₁ >>> 60)) (hi₂ ^^^ (hi₂ >>> 60)) (hi₁ >>> 61) (hi₂ >>> 61)]
  dsimp only
  rw [hx, bv64_shiftLeft_xor x₁ x₂ 1, bv64_shiftLeft_xor x₁ x₂ 3, bv64_shiftLeft_xor x₁ x₂ 4]
  rw [bv64_xor_interchange lo₁ lo₂ x₁ x₂,
      bv64_xor_interchange (lo₁ ^^^ x₁) (lo₂ ^^^ x₂) (x₁ <<< 1) (x₂ <<< 1),
      bv64_xor_interchange (lo₁ ^^^ x₁ ^^^ (x₁ <<< 1)) (lo₂ ^^^ x₂ ^^^ (x₂ <<< 1)) (x₁ <<< 3) (x₂ <<< 3),
      bv64_xor_interchange (lo₁ ^^^ x₁ ^^^ (x₁ <<< 1) ^^^ (x₁ <<< 3))
        (lo₂ ^^^ x₂ ^^^ (x₂ <<< 1) ^^^ (x₂ <<< 3)) (x₁ <<< 4) (x₂ <<< 4)]

private theorem gf64Reduce128_xor (p q : BitVec 128) :
    gf64Reduce128 (p ^^^ q) = gf64Reduce128 p ^^^ gf64Reduce128 q := by
  unfold gf64Reduce128
  have hLo : (p ^^^ q).setWidth 64 = p.setWidth 64 ^^^ q.setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  have hHi : ((p ^^^ q) >>> 64).setWidth 64 = (p >>> 64).setWidth 64 ^^^ (q >>> 64).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  rw [hLo, hHi]
  exact gf64Reduce_xor _ _ _ _

private theorem gf64Reduce128_zero : gf64Reduce128 0#128 = 0#64 := by decide

private theorem gf64Reduce128_setWidth (b : BitVec 64) :
    gf64Reduce128 (b.setWidth 128) = b := by
  unfold gf64Reduce128 gf64Reduce
  have hLo : (b.setWidth 128).setWidth 64 = b := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  have hHi : ((b.setWidth 128) >>> 64).setWidth 64 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_setWidth, hi]
  rw [hLo, hHi]
  simp

private theorem gf64Reduce128_shiftLeft1 (p : BitVec 128)
    (h126 : p.getLsbD 126 = false) (h127 : p.getLsbD 127 = false) :
    gf64Reduce128 (p <<< 1) = GF2_64.mulX (gf64Reduce128 p) := by
  let lo  := p.setWidth 64
  let hi  := (p >>> 64).setWidth 64
  let lo' := (p <<< 1).setWidth 64
  let hi' := ((p <<< 1) >>> 64).setWidth 64
  let x   := hi ^^^ (hi >>> 60) ^^^ (hi >>> 61)
  let x'  := hi' ^^^ (hi' >>> 60) ^^^ (hi' >>> 61)
  have hLo' : lo' = lo <<< 1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hiLt
    simp only [lo', lo, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hiLt,
      show i < 128 by omega, decide_true, Bool.true_and]
    by_cases h0 : i < 1
    · simp [h0]
    · simp [h0, show i - 1 < 64 by omega]
  have hMsb : (gf64Reduce lo hi).msb = (p.getLsbD 63 ^^ p.getLsbD 124 ^^ p.getLsbD 123) := by
    unfold gf64Reduce
    rw [BitVec.msb_eq_getLsbD_last]
    simp only [lo, hi, show (64 - 1 : Nat) = 63 by rfl, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      show 63 < 64 by decide, show 62 < 64 by decide, show 60 < 64 by decide, show 59 < 64 by decide,
      show ¬ (63 < 1) by decide, show ¬ (63 < 3) by decide, show ¬ (63 < 4) by decide,
      show ¬ (123 < 64) by decide, show ¬ (124 < 64) by decide, show ¬ (122 < 64) by decide,
      show ¬ (121 < 64) by decide, show ¬ (120 < 64) by decide, show ¬ (119 < 64) by decide,
      show 64 + 63 = 127 by rfl, show 64 + 62 = 126 by rfl, show 64 + 60 = 124 by rfl,
      show 64 + 59 = 123 by rfl, h126, h127, decide_true, decide_false, Bool.true_and,
      Bool.false_and, Bool.xor_false]
    cases p.getLsbD 63 <;> cases p.getLsbD 124 <;> cases p.getLsbD 123 <;> rfl
  have shifted (j : Nat) (hj : 0 < j) :
      hi'.getLsbD j = hi.getLsbD (j - 1) := by
    by_cases h : j < 64
    · have hv : 64 + j < 128 := by omega
      have hk : ¬ (64 + j < 1) := by omega
      have hm : j - 1 < 64 := by omega
      simp only [hi', hi, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_shiftLeft, h, hv, hk, hm, decide_true, decide_false, Bool.not_false,
        Bool.true_and, show 64 + j - 1 = 64 + (j - 1) by omega]
    · rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h)]
      by_cases h64 : j = 64
      · subst j
        change false = hi.getLsbD 63
        simp only [hi, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
          show 63 < 64 by decide, show 64 + 63 = 127 by rfl, h127, Bool.and_false]
      · exact (BitVec.getLsbD_of_ge _ _ (by omega)).symm
  have hX' : x' = (x <<< 1) ^^^ (if (gf64Reduce lo hi).msb then 1#64 else 0#64) := by
    rw [hMsb]
    apply BitVec.eq_of_getLsbD_eq
    intro i hiLt
    by_cases h0 : i = 0
    · subst i
      simp only [x', hi', BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, Nat.reduceAdd, Nat.reduceSub,
        Nat.reduceLT, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.not_true,
        Bool.not_false, Bool.false_xor]
      cases p.getLsbD 63 <;> cases p.getLsbD 124 <;> cases p.getLsbD 123 <;> rfl
    · have hOne0 : ∀ b : Bool, (if b = true then 1#64 else 0#64).getLsbD i = false := by
        intro b; cases b <;> simp [BitVec.getLsbD_one, h0]
      conv => rhs; rw [BitVec.getLsbD_xor, hOne0, Bool.xor_false]
      simp only [x', x, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_shiftLeft, hiLt, show ¬ i < 1 by omega, decide_true, decide_false,
        Bool.not_false, Bool.true_and, shifted i (by omega), shifted (60+i) (by omega),
        shifted (61+i) (by omega), show 60+i-1 = 60+(i-1) by omega, show 61+i-1 = 61+(i-1) by omega]
  change gf64Reduce lo' hi' = GF2_64.mulX (gf64Reduce lo hi)
  unfold gf64Reduce GF2_64.mulX
  dsimp only
  change lo' ^^^ x' ^^^ (x' <<< 1) ^^^ (x' <<< 3) ^^^ (x' <<< 4) =
    if (gf64Reduce lo hi).msb = true then (lo ^^^ x ^^^ (x <<< 1) ^^^ (x <<< 3) ^^^ (x <<< 4)) <<< 1 ^^^ GF2_64.polyRed
    else (lo ^^^ x ^^^ (x <<< 1) ^^^ (x <<< 3) ^^^ (x <<< 4)) <<< 1
  have hSh : ∀ (v : BitVec 64) (k : Nat), (v <<< 1) <<< k = (v <<< k) <<< 1 := by
    intro v k
    rw [← BitVec.shiftLeft_add, Nat.add_comm, BitVec.shiftLeft_add]
  have hRedPoly : (1#64 : BitVec 64) ^^^ (1#64 <<< 1) ^^^ (1#64 <<< 3) ^^^ (1#64 <<< 4) = GF2_64.polyRed := by
    decide
  rw [hLo', hX']
  cases (gf64Reduce lo hi).msb
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero, bv64_shiftLeft_xor, hSh x 3, hSh x 4]
  · simp only [↓reduceIte, bv64_shiftLeft_xor, hSh x 3, hSh x 4]
    rw [← hRedPoly]
    ac_rfl

private theorem gf64Reduce128_clmul128Aux :
    (k : Nat) → (a : BitVec 64) → (b : BitVec 128) →
    (∀ j, 128 - k ≤ j → b.getLsbD j = false) →
    gf64Reduce128 (clmul128Aux k a b) = GF2_64.mulAux k a (gf64Reduce128 b)
  | 0, _, _, _ => gf64Reduce128_zero
  | 1, a, b, _ => by
    simp only [clmul128Aux, GF2_64.mulAux, BitVec.xor_zero]
    cases a.getLsbD 0
    · exact gf64Reduce128_zero
    · rfl
  | k + 2, a, b, hHi => by
    have h126 : b.getLsbD 126 = false := hHi 126 (by omega)
    have h127 : b.getLsbD 127 = false := hHi 127 (by omega)
    have hShift : ∀ j, 128 - (k + 1) ≤ j → (b <<< 1).getLsbD j = false := by
      intro j hj
      simp only [BitVec.getLsbD_shiftLeft]
      by_cases hzero : j < 1
      · simp [hzero]
      · rw [hHi (j-1) (by omega), Bool.and_false]
    have ih := gf64Reduce128_clmul128Aux (k + 1) (a >>> 1) (b <<< 1) hShift
    rw [gf64Reduce128_shiftLeft1 b h126 h127] at ih
    rw [clmul128Aux, GF2_64.mulAux]
    cases a.getLsbD 0
    · simpa only [Bool.false_eq_true, ↓reduceIte] using ih
    · simp only [↓reduceIte, gf64Reduce128_xor, ih]

/-- **Carryless Multiply + 5-Shift `0x1b` Reduction Equivalence (`gf64Reduce_clmul_eq_GF2_64_mul`):**
For ALL `a b : UInt64`, hardware `VPCLMULQDQ` (`clmulLo64`, `clmulHi64`) followed by the exact
5-shift `0x1b` reduction equals `Aurora.Core.Syntax.GF2_64.mul ⟨a.toBitVec⟩ ⟨b.toBitVec⟩`. -/
theorem gf64Reduce_clmul_eq_GF2_64_mul (a b : UInt64) :
    UInt64.ofBitVec (gf64Reduce (clmulLo64 a b).toBitVec (clmulHi64 a b).toBitVec) =
      UInt64.ofBitVec (Aurora.Core.Syntax.GF2_64.mul ⟨a.toBitVec⟩ ⟨b.toBitVec⟩).val := by
  congr 1
  change gf64Reduce128 (clmul128 a.toBitVec b.toBitVec) =
    GF2_64.mulAux 64 a.toBitVec b.toBitVec
  unfold clmul128
  have hHi : ∀ j, 128 - 64 ≤ j → (b.toBitVec.setWidth 128).getLsbD j = false := by
    intro j hj
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge b.toBitVec j (by omega), Bool.and_false]
  rw [gf64Reduce128_clmul128Aux 64 a.toBitVec (b.toBitVec.setWidth 128) hHi]
  rw [gf64Reduce128_setWidth]

/-! ### 5.1 Single-Step Traced Execution Combinator & Concrete 26-Step Proof for `gf64VpclmulCode` -/

/-- Public deterministic `IsaStepObs` schedule for `"aurora_gf64_vpclmul_x86_64"` (depends ONLY on
public stack pointer `rsp0`, completely independent of secret `(a, b)`!). -/
@[expose] def gf64VpclmulSchedule (rsp0 : UInt64) : List (IsaStepObs Nat) :=
  [0, 5, 10, 16, 21, 26, 31, 35, 39, 44, 49, 54, 58, 62, 66, 70,
   75, 78, 81, 84, 87, 90, 93, 96, 99].map IsaStepObs.silent ++
  [{ pc := 102, memAccesses := [(rsp0.toNat, 8)], isDoitSafe := true, specCapSafe := true, committedCells := 0 }]

private def gfBody : List (X86Instr × Nat) := [
  (.vmovqGprToXmm 0 7, 5), (.vmovqGprToXmm 1 6, 5), (.vpclmulqdq false 0 0 1 0, 6),
  (.vpsrldq false 1 0 8, 5), (.vpsrlq false 2 1 60, 5), (.vpsrlq false 3 1 61, 5),
  (.vpxor false 1 1 2, 4), (.vpxor false 1 1 3, 4), (.vpsllq false 2 1 1, 5),
  (.vpsllq false 3 1 3, 5), (.vpsllq false 4 1 4, 5), (.vpxor false 0 0 1, 4),
  (.vpxor false 0 0 2, 4), (.vpxor false 0 0 3, 4), (.vpxor false 0 0 4, 4),
  (.vmovqXmmToGpr 0 0, 5), (.xorRR 7 7, 3), (.xorRR 6 6, 3),
  (.xorRR 2 2, 3), (.xorRR 1 1, 3), (.xorRR 8 8, 3),
  (.xorRR 9 9, 3), (.xorRR 10 10, 3), (.xorRR 11 11, 3),
  (.vzeroall, 3)]

private theorem gf64VpclmulSchedule_clean (rsp0 : UInt64) :
    AllObsClean (gf64VpclmulSchedule rsp0) = true := rfl

theorem silent_counts (pcs : List Nat) (rest : List (IsaStepObs Nat)) :
    totalObsAccesses (pcs.map IsaStepObs.silent ++ rest) = totalObsAccesses rest ∧
    totalObsCommits (pcs.map IsaStepObs.silent ++ rest) = totalObsCommits rest := by
  induction pcs with
  | nil => exact ⟨rfl, rfl⟩
  | cons pc pcs ih =>
    simp only [List.map_cons, List.cons_append, totalObsAccesses, totalObsCommits,
      IsaStepObs.probeCount, IsaStepObs.silent, List.length_nil, Nat.zero_add]
    exact ih

private theorem gf64VpclmulSchedule_accesses (rsp0 : UInt64) :
    totalObsAccesses (gf64VpclmulSchedule rsp0) = 1 := by
  unfold gf64VpclmulSchedule
  rw [(silent_counts _ _).1]; rfl

private theorem gf64VpclmulSchedule_commits (rsp0 : UInt64) :
    totalObsCommits (gf64VpclmulSchedule rsp0) = 0 := by
  unfold gf64VpclmulSchedule
  rw [(silent_counts _ _).2]; rfl

-- Reduction on the two actual hardware words.
private theorem u64_gf64Reduce_eq (lo hi : UInt64) :
    let x := (hi ^^^ vshr64 60 hi) ^^^ vshr64 61 hi
    (((lo ^^^ x) ^^^ vshl64 1 x) ^^^ vshl64 3 x) ^^^ vshl64 4 x =
      UInt64.ofBitVec (gf64Reduce lo.toBitVec hi.toBitVec) := by
  dsimp only [vshr64, vshl64, gf64Reduce]
  apply UInt64.toBitVec_inj.mp
  rfl

@[expose] def sliceEndPc : Nat → List (X86Instr × Nat) → Nat
  | pc, [] => pc
  | pc, op :: ops => sliceEndPc (pc + op.2) ops

theorem replay_append {pc : Nat} {xs ys : List (X86Instr × Nat)}
    {s t u : X86MachineState} {l r : List (IsaStepObs Nat)}
    (hx : replay pc xs s = some (t, l))
    (hy : replay (sliceEndPc pc xs) ys t = some (u, r)) :
    replay pc (xs ++ ys) s = some (u, l ++ r) := by
  induction xs generalizing pc s l with
  | nil =>
    change some (s, []) = some (t, l) at hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
    exact hy
  | cons op ops ih =>
    by_cases hp : s.rip = pc
    · subst pc
      cases hs : stepX86State s op.1 op.2 with
      | next v =>
        cases ht : replay (s.rip + op.2) ops v with
        | none => simp [replay, hs, ht] at hx
        | some pair =>
          obtain ⟨w, rest⟩ := pair
          simp [replay, hs, ht] at hx
          obtain ⟨rfl, rfl⟩ := hx
          exact replay_cons v rfl hs rfl (ih ht hy)
      | _ => simp [replay, hs] at hx
    · simp [replay, hp] at hx

@[expose] def gf64Product (a b : UInt64) : UInt64 :=
  UInt64.ofBitVec (GF2_64.mul ⟨a.toBitVec⟩ ⟨b.toBitVec⟩).val

private def gfTrace (pc : Nat) : List (IsaStepObs Nat) :=
  ([0, 5, 10, 16, 21, 26, 31, 35, 39, 44, 49, 54, 58, 62, 66, 70,
   75, 78, 81, 84, 87, 90, 93, 96, 99].map (fun k => pc + k)).map IsaStepObs.silent

private def gfRead (pc : Nat) (sp : UInt64) : IsaStepObs Nat :=
  {pc, memAccesses := [(sp.toNat, 8)], isDoitSafe := true, specCapSafe := true}

private def gfCallTrace (pc : Nat) (sp : UInt64) : List (IsaStepObs Nat) :=
  gfTrace pc ++ [gfRead (pc + 102) sp]

-- One post-state for the whole 25-instruction body, before its terminal RET.
private def gfAfter (s : X86MachineState) (pc fuel : Nat) (z : UInt64) : X86MachineState :=
  let g := setFin16 s.gpr 0 z
  let g := setFin16 (setFin16 (setFin16 (setFin16 g 7 0) 6 0) 2 0) 1 0
  {s with
    rip := pc + 102, meter := fuel, cf := false, ofFlag := false, zf := true,
    ymm := fun _ => Ymm256.zero, gpr := setFin16 (setFin16 (setFin16 (setFin16 g 8 0) 9 0) 10 0) 11 0}

private theorem gfBody_valid : fetchBlock gf64VpclmulCode 0 gfBody = gfBody.map some := by decide +kernel

-- Check the same instruction sequence at the two placements used below.
private theorem gfBodyRun (code : ByteArray) (pc fuel : Nat) (place : pc = 0 ∨ pc = 106)
    (valid : fetchBlock code pc gfBody = gfBody.map some)
    (s : X86MachineState) (hp : s.rip = pc) (hm : s.meter = fuel + 25) :
    runTracedSteps (x86ElfTable code) 25 s =
      some (gfAfter s pc fuel (gf64Product (s.gpr 7) (s.gpr 6)), gfTrace pc) := by
  refine runStraightLineSlice_sound _ _ _ valid s _ _ ?_
  unfold gf64Product
  rw [← gf64Reduce_clmul_eq_GF2_64_mul, ← u64_gf64Reduce_eq]
  rcases s with ⟨g, y, cf, ofl, zf, mem, rip, halted, meter⟩
  dsimp only at hp hm
  subst rip meter
  rcases place with rfl | rfl <;> rfl

private def gfFinish (s : X86MachineState) (fuel : Nat) : X86MachineState :=
  {s with
    rip := (readMem64 s.mem (UInt64.ofNat (s.gpr 4).toNat)).toNat, meter := fuel,
    gpr := setFin16 s.gpr 4 (s.gpr 4 + 8), halted := true}

@[expose] def sysvSaved (s t : X86MachineState) : Prop :=
  ∀ r, r ∈ sysvAmd64Cc.calleeSaved → (encodeX86State t).regs r = (encodeX86State s).regs r

@[expose] def sysvWiped (t : X86MachineState) : Prop :=
  ∀ r, r ∈ sysvAmd64Cc.scratchZero → (encodeX86State t).regs r = 0

private theorem gfAbi (s : X86MachineState) (pc fuel : Nat) (z : UInt64) (ret : Bool) :
    let t := gfAfter s pc fuel z
    let u := if ret then gfFinish t fuel else t
    sysvSaved s u ∧ sysvWiped u := by
  constructor
  · intro r hr
    simp only [sysvAmd64Cc, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> cases ret <;> rfl
  · intro r hr
    rcases List.mem_append.mp hr with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases ret <;> rfl
    · obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp h
      rcases lane_cases l with rfl | rfl | rfl | rfl <;> cases ret <;> rfl

private theorem gfRun (code : ByteArray) (pc : Nat) (place : pc = 0 ∨ pc = 106)
    (valid : fetchBlock code pc gfBody = gfBody.map some)
    (ret : fetchBlock code (pc + 102) [(.ret, 1)] = [some (.ret, 1)])
    (s : X86MachineState) (hp : s.rip = pc) (hm : 26 ≤ s.meter) (hsp : stackOk (s.gpr 4) = true) :
    ∃ t : X86MachineState, runTracedSteps (x86ElfTable code) 26 s =
        some (t, gfCallTrace pc (s.gpr 4)) ∧
      t.halted = true ∧ t.rip = (readMem64 s.mem (UInt64.ofNat (s.gpr 4).toNat)).toNat ∧
      t.gpr 0 = gf64Product (s.gpr 7) (s.gpr 6) ∧ t.gpr 4 = s.gpr 4 + 8 ∧
      t.mem = s.mem ∧ sysvSaved s t ∧ sysvWiped t := by
  obtain ⟨fuel, hf⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm] at hf
  let z := gf64Product (s.gpr 7) (s.gpr 6)
  let u := gfAfter s pc (fuel + 1) z
  refine ⟨gfFinish u fuel, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · have body := gfBodyRun code pc (fuel+1) place valid s hp hf
    refine runTracedSteps_append (x86ElfTable code) 25 1 s u (gfFinish u fuel)
      (gfTrace pc) [gfRead (pc+102) (s.gpr 4)] body ?_
    exact runStraightLineSlice_sound code _ [(.ret, 1)] ret u _ _
      (replay_ret (s := u) (fuel := fuel) rfl rfl hsp)
  · exact gfAbi s pc fuel z true

theorem gf64Vpclmul_runTracedSteps (s : X86MachineState)
    (hRip : s.rip = 0) (hMeter : 26 ≤ s.meter) (hsp : stackOk (s.gpr 4) = true) :
    ∃ sEnd : X86MachineState,
      runTracedSteps (x86ElfTable gf64VpclmulSliced.bytes) 26 s =
        some (sEnd, gf64VpclmulSchedule (s.gpr 4)) ∧
      sEnd.halted = true ∧
      sEnd.rip = (readMem64 s.mem (UInt64.ofNat (s.gpr 4).toNat)).toNat ∧
      sEnd.gpr 0 = UInt64.ofBitVec (Aurora.Core.Syntax.GF2_64.mul ⟨(s.gpr 7).toBitVec⟩ ⟨(s.gpr 6).toBitVec⟩).val ∧
      sEnd.gpr 4 = s.gpr 4 + 8 ∧
      sEnd.mem = s.mem ∧
      (∀ r, r ∈ sysvAmd64Cc.calleeSaved → (encodeX86State sEnd).regs r = (encodeX86State s).regs r) ∧
      (∀ r, r ∈ sysvAmd64Cc.scratchZero → (encodeX86State sEnd).regs r = 0) := by
  exact gfRun _ 0 (Or.inl rfl) gfBody_valid rfl s hRip hMeter hsp

/-- `@Hid` input semantic type for `"aurora_gf64_vpclmul_x86_64"`:
relates arbitrary distinct secret operands `(a₁, b₁)` and `(a₂, b₂)` in `(rdi, rsi)` sharing public
stack pointer `rsp0`, return address `exitPc` at `[rsp0]`, and sufficient meter `26 ≤ meter`. -/
@[expose] def gf64VpclmulInSpec (a₁ b₁ a₂ b₂ rsp0 : UInt64) (exitPc : Nat)
    (cellTag : ByteArray) : SemTypeSpec x86ElfSig.Val where
  fipGrade := .uniq
  secrecy  := .hid
  ViewRel  := fun Δ v₁ v₂ =>
    Δ = .exclLeaf (.anchoredCell cellTag) ∧
    stackOk rsp0 = true ∧ 26 ≤ v₁.meter ∧ 26 ≤ v₂.meter ∧
    v₁.regs (.gpr 7) = a₁ ∧ v₁.regs (.gpr 6) = b₁ ∧
    v₂.regs (.gpr 7) = a₂ ∧ v₂.regs (.gpr 6) = b₂ ∧
    v₁.regs (.gpr 4) = rsp0 ∧ v₂.regs (.gpr 4) = rsp0 ∧
    (readMem64 v₁.mem (UInt64.ofNat rsp0.toNat)).toNat = exitPc ∧
    (readMem64 v₂.mem (UInt64.ofNat rsp0.toNat)).toNat = exitPc
  pub_agrees := by intro h; cases h
  closure_lock_sound := by
    rintro (h | h) <;> cases h

/-- `@Hid` output semantic type for `"aurora_gf64_vpclmul_x86_64"`:
certifies both executions halt with `rax = (GF2_64.mul ⟨aᵢ⟩ ⟨bᵢ⟩).val.toUInt64`, popped `rsp = rsp0 + 8`,
and `flagHalted = 1`. -/
@[expose] def gf64VpclmulOutSpec (a₁ b₁ a₂ b₂ rsp0 : UInt64) (cellTag : ByteArray) :
    SemTypeSpec x86ElfSig.Val where
  fipGrade := .uniq
  secrecy  := .hid
  ViewRel  := fun Δ v₁ v₂ =>
    Δ = .exclLeaf (.anchoredCell cellTag) ∧
    v₁.regs (.gpr 0) = UInt64.ofBitVec (Aurora.Core.Syntax.GF2_64.mul ⟨a₁.toBitVec⟩ ⟨b₁.toBitVec⟩).val ∧
    v₂.regs (.gpr 0) = UInt64.ofBitVec (Aurora.Core.Syntax.GF2_64.mul ⟨a₂.toBitVec⟩ ⟨b₂.toBitVec⟩).val ∧
    v₁.regs (.gpr 4) = rsp0 + 8 ∧ v₂.regs (.gpr 4) = rsp0 + 8 ∧
    v₁.regs .flagHalted = 1 ∧ v₂.regs .flagHalted = 1
  pub_agrees := by intro h; cases h
  closure_lock_sound := by
    rintro (h | h) <;> cases h

/-- **ELF64 `VPCLMULQDQ` `GF(2^64)` Semantic Membership (`elf_x86_vpclmul_gf64_inhabits_semFn`):**
The real 103-byte `.text` slice of `"aurora_gf64_vpclmul_x86_64"` extracted from the 1464-byte
`verifiedCryptoElf64Image` inhabits **`Aurora.Link.InhabitsSemFn`** at `@Hid` secrecy under System-V
AMD64 ABI (`sysvAmd64Cc`), with `AllObsClean`, secret-independent `IsaStepObs` wire trace,
callee-saved + memory frame preservation, full volatile GPR + `VZEROALL` zeroization, and
`WcetBudget { maxSteps := 26, maxMemAccesses := 1, maxCoins := 0 }`. -/
theorem elf_x86_vpclmul_gf64_inhabits_semFn
    (a₁ b₁ a₂ b₂ rsp0 : UInt64) (exitPc : Nat) (cellTag : ByteArray) :
    InhabitsSemFn (x86ElfTable gf64VpclmulSliced.bytes) sysvAmd64Cc 0 exitPc
      True
      (gf64VpclmulInSpec a₁ b₁ a₂ b₂ rsp0 exitPc cellTag)
      (gf64VpclmulOutSpec a₁ b₁ a₂ b₂ rsp0 cellTag)
      { maxSteps := 26, maxMemAccesses := 1, maxCoins := 0 } := by
  refine ⟨rfl, ?_⟩
  intro s₁ s₂ Δ_in Δ_frame Δ_tot _ hSplit hPc₁ hPc₂ hIn _
  rcases hIn with ⟨hΔ, hsp, hM₁, hM₂, hA₁, hB₁, hA₂, hB₂, hRsp₁, hRsp₂, hRet₁, hRet₂⟩
  change s₁.rip = 0 at hPc₁
  change s₂.rip = 0 at hPc₂
  change s₁.gpr 7 = a₁ at hA₁; change s₁.gpr 6 = b₁ at hB₁
  change s₂.gpr 7 = a₂ at hA₂; change s₂.gpr 6 = b₂ at hB₂
  change s₁.gpr 4 = rsp0 at hRsp₁; change s₂.gpr 4 = rsp0 at hRsp₂
  obtain ⟨s₁', hRun₁, hHalt₁, hRip₁, hRax₁, hRsp1', hMem₁, hCallee₁, hScratch₁⟩ :=
    gf64Vpclmul_runTracedSteps s₁ hPc₁ hM₁ (by rw [hRsp₁]; exact hsp)
  obtain ⟨s₂', hRun₂, hHalt₂, hRip₂, hRax₂, hRsp2', hMem₂, hCallee₂, hScratch₂⟩ :=
    gf64Vpclmul_runTracedSteps s₂ hPc₂ hM₂ (by rw [hRsp₂]; exact hsp)
  rw [hRsp₁] at hRun₁ hRip₁ hRsp1'
  rw [hRsp₂] at hRun₂ hRip₂ hRsp2'
  have e₁ := hRip₁.trans hRet₁
  have e₂ := hRip₂.trans hRet₂
  rw [hA₁, hB₁] at hRax₁
  rw [hA₂, hB₂] at hRax₂
  refine ⟨26, s₁', s₂', gf64VpclmulSchedule rsp0, Δ_in, Δ_tot,
    hRun₁, hRun₂, Nat.le_refl 26, ?_, ?_, gf64VpclmulSchedule_clean rsp0,
    e₁, e₂, hSplit, hMem₁, hMem₂, ?_, ?_, ?_⟩
  · rw [gf64VpclmulSchedule_accesses]; exact Nat.le_refl 1
  · rw [gf64VpclmulSchedule_commits]; exact Nat.le_refl 0
  · refine ⟨hΔ, hRax₁, hRax₂, hRsp1', hRsp2', ?_, ?_⟩
    · change (if s₁'.halted then (1 : UInt64) else 0) = 1; rw [hHalt₁]; rfl
    · change (if s₂'.halted then (1 : UInt64) else 0) = 1; rw [hHalt₂]; rfl
  · intro r hr; exact ⟨hCallee₁ r hr, hCallee₂ r hr⟩
  · intro r hr; exact ⟨hScratch₁ r hr, hScratch₂ r hr⟩

/-! ### Operand environments and linking

The ABI wipes RDI and RSI. A caller can still name the input pair by a projection of
its preserved memory (for example, two slots of an input array). The projection is
applied separately to the two executions, both on entry and on exit. No equality of
the regions containing the secret operands is required. -/

abbrev Gf64Env := (UInt64 → UInt8) → UInt64 × UInt64

@[expose] def gf64Args (env : Gf64Env) (v : x86ElfSig.Val) : Prop :=
  v.regs (.gpr 7) = (env v.mem).1 ∧ v.regs (.gpr 6) = (env v.mem).2

@[expose] def gf64EnvProduct (env : Gf64Env) (mem : UInt64 → UInt8) : UInt64 :=
  gf64Product (env mem).1 (env mem).2

@[expose] def sysvRelSpec (tag : ByteArray) (P : x86ElfSig.Val → Prop) : SemTypeSpec x86ElfSig.Val where
  fipGrade := .uniq
  secrecy := .hid
  ViewRel := fun Δ v w => Δ = .exclLeaf (.anchoredCell tag) ∧ P v ∧ P w
  pub_agrees := by intro h; cases h
  closure_lock_sound := by rintro (h | h) <;> cases h

@[expose] def gf64Entry (env : Gf64Env) (sp : UInt64) (exitPc : Nat) (v : x86ElfSig.Val) : Prop :=
  gf64Args env v ∧ 26 ≤ v.meter ∧ v.regs (.gpr 4) = sp ∧ stackOk sp = true ∧
  (readMem64 v.mem (UInt64.ofNat sp.toNat)).toNat = exitPc

@[expose] def gf64Exit (env : Gf64Env) (sp : UInt64) (v : x86ElfSig.Val) : Prop :=
  v.regs (.gpr 0) = gf64EnvProduct env v.mem ∧ v.regs (.gpr 4) = sp + 8 ∧ v.regs .flagHalted = 1

-- The same public step count and the same public trace work for every physical
-- state satisfying P. Memory preservation keeps the caller's environment live.
theorem sysvRelational (code : ByteArray) (entry exitPc : Nat) (tag : ByteArray)
    (P Q : x86ElfSig.Val → Prop) (n probes : Nat) (tr : List (IsaStepObs Nat))
    (clean : AllObsClean tr = true) (access : totalObsAccesses tr = probes)
    (coins : totalObsCommits tr = 0)
    (run : ∀ s : X86MachineState, s.rip = entry → P (encodeX86State s) →
      ∃ t : X86MachineState, runTracedSteps (x86ElfTable code) n s = some (t, tr) ∧
        t.rip = exitPc ∧ t.mem = s.mem ∧ Q (encodeX86State t) ∧ sysvSaved s t ∧ sysvWiped t) :
    InhabitsSemFn (x86ElfTable code) sysvAmd64Cc entry exitPc True
      (sysvRelSpec tag P) (sysvRelSpec tag Q) ⟨n, probes, 0⟩ := by
  refine ⟨rfl, ?_⟩
  intro s t Δ frame tot _ hsplit hs ht hrel _
  obtain ⟨htag, h₁, h₂⟩ := hrel
  obtain ⟨s', rs, ps, ms, os, cs, ws⟩ := run s hs h₁
  obtain ⟨t', rt, pt, mt, ot, ct, wt⟩ := run t ht h₂
  exact ⟨n, s', t', tr, Δ, tot, rs, rt, Nat.le_refl _, Nat.le_of_eq access,
    Nat.le_of_eq coins, clean, ps, pt, hsplit, ms, mt, ⟨htag, os, ot⟩,
    fun r h => ⟨cs r h, ct r h⟩, fun r h => ⟨ws r h, wt r h⟩⟩

/-- The two runs can supply independent dynamic input pairs. Their products are
computed in the respective input environments, which survive in the ABI frame. -/
theorem elf_x86_vpclmul_gf64_inhabits_semFn_rel
    (env : Gf64Env) (sp : UInt64) (exitPc : Nat) (tag : ByteArray) :
    InhabitsSemFn (x86ElfTable gf64VpclmulSliced.bytes) sysvAmd64Cc 0 exitPc True
      (sysvRelSpec tag (gf64Entry env sp exitPc)) (sysvRelSpec tag (gf64Exit env sp))
      ⟨26, 1, 0⟩ := by
  refine sysvRelational _ _ _ _ _ _ _ _ (gf64VpclmulSchedule sp)
    (gf64VpclmulSchedule_clean sp) (gf64VpclmulSchedule_accesses sp)
    (gf64VpclmulSchedule_commits sp) ?_
  intro s hp h
  obtain ⟨⟨ha, hb⟩, hm, hsp, ok, ret⟩ := h
  change s.gpr 4 = sp at hsp
  change s.gpr 7 = (env s.mem).1 at ha
  change s.gpr 6 = (env s.mem).2 at hb
  obtain ⟨t, run, halt, pc, val, rsp, mem, saved, wipe⟩ :=
    gf64Vpclmul_runTracedSteps s hp hm (by rw [hsp]; exact ok)
  rw [hsp] at run pc rsp
  refine ⟨t, run, pc.trans ret, mem, ⟨?_, rsp, ?_⟩, saved, wipe⟩
  · change t.gpr 0 = gf64EnvProduct env t.mem
    rw [val, ha, hb, mem]; rfl
  · change (if t.halted then (1 : UInt64) else 0) = 1
    rw [halt]; rfl

/-- Inline the first multiply up to its RET. Transfer its result to RDI, pop
the third operand into RSI, and execute the complete second copy including RET.
The interface between copies is the wiped state at byte 102. -/
@[expose] def gf64ChainCode : ByteArray :=
  ByteArray.mk ((baSliceList gf64VpclmulSliced.bytes 0 102 ++
    [0x48, 0x89, 0xc7, 0x5e] ++ baSliceList gf64VpclmulSliced.bytes 0 103).toArray)

@[expose] def gf64ChainStack (sp : UInt64) (exitPc : Nat) (v : x86ElfSig.Val) : Prop :=
  v.regs (.gpr 4) = sp ∧ stackOk sp = true ∧ stackOk (sp+8) = true ∧
    (readMem64 v.mem (UInt64.ofNat (sp+8).toNat)).toNat = exitPc

@[expose] def gf64ChainIn (env : Gf64Env) (sp : UInt64) (exitPc : Nat) (v : x86ElfSig.Val) : Prop :=
  gf64Args env v ∧ 53 ≤ v.meter ∧ gf64ChainStack sp exitPc v

@[expose] def gf64ChainMid (env : Gf64Env) (sp : UInt64) (exitPc : Nat) (v : x86ElfSig.Val) : Prop :=
  v.regs (.gpr 0) = gf64EnvProduct env v.mem ∧ 28 ≤ v.meter ∧ gf64ChainStack sp exitPc v

@[expose] def gf64ChainOut (env : Gf64Env) (sp : UInt64) (v : x86ElfSig.Val) : Prop :=
  v.regs (.gpr 0) =
    gf64Product (gf64EnvProduct env v.mem) (readMem64 v.mem (UInt64.ofNat sp.toNat)) ∧
    v.regs (.gpr 4) = sp + 8 + 8 ∧ v.regs .flagHalted = 1

private theorem gfFirst (env : Gf64Env) (sp : UInt64) (exitPc : Nat) (tag : ByteArray) :
    InhabitsSemFn (x86ElfTable gf64ChainCode) sysvAmd64Cc 0 102 True
      (sysvRelSpec tag (gf64ChainIn env sp exitPc))
      (sysvRelSpec tag (gf64ChainMid env sp exitPc)) ⟨25, 0, 0⟩ := by
  refine sysvRelational _ _ _ _ _ _ _ _ (gfTrace 0) rfl ?_ ?_ ?_
  · rw [← List.append_nil (gfTrace 0)]
    unfold gfTrace
    rw [(silent_counts _ _).1]; rfl
  · rw [← List.append_nil (gfTrace 0)]
    unfold gfTrace
    rw [(silent_counts _ _).2]; rfl
  intro s hp h
  obtain ⟨⟨ha, hb⟩, hm, stack⟩ := h
  change s.gpr 7 = (env s.mem).1 at ha
  change s.gpr 6 = (env s.mem).2 at hb
  change 53 ≤ s.meter at hm
  let fuel := s.meter - 25
  let z := gf64Product (s.gpr 7) (s.gpr 6)
  refine ⟨gfAfter s 0 fuel z, gfBodyRun gf64ChainCode 0 fuel (Or.inl rfl)
    (by decide +kernel) s hp (by unfold fuel; omega),
    rfl, rfl, ⟨?_, ?_, stack⟩, gfAbi s 0 fuel z false⟩
  · change gf64Product (s.gpr 7) (s.gpr 6) = gf64EnvProduct env s.mem
    rw [ha, hb]; rfl
  · change 28 ≤ s.meter - 25
    omega

private def gfBridge (s : X86MachineState) : X86MachineState :=
  {s with
    rip := 106, meter := s.meter - 2,
    gpr := setFin16 (setFin16 (setFin16 s.gpr 7 (s.gpr 0)) 4 (s.gpr 4 + 8)) 6
      (readMem64 s.mem (UInt64.ofNat (s.gpr 4).toNat)) }

private def gfBridgeTrace (sp : UInt64) : List (IsaStepObs Nat) :=
  [IsaStepObs.silent 102, gfRead 105 sp]

private theorem gfBridgeRun (s : X86MachineState) (hp : s.rip = 102) (hm : 2 ≤ s.meter)
    (ok : stackOk (s.gpr 4) = true) :
    runTracedSteps (x86ElfTable gf64ChainCode) 2 s = some (gfBridge s, gfBridgeTrace (s.gpr 4)) ∧
    sysvSaved s (gfBridge s) := by
  constructor
  · refine runStraightLineSlice_sound gf64ChainCode 102 [(.movRR 7 0, 3), (.pop 6, 1)]
      rfl s _ _ ?_
    rcases s with ⟨g, y, cf, ofl, zf, mem, rip, halted, meter⟩
    dsimp only at hp hm
    subst rip
    obtain ⟨fuel, hf⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_comm] at hf
    subst meter
    let u : X86MachineState :=
      ⟨setFin16 g 7 (g 0), y, cf, ofl, zf, mem, 105, halted, fuel + 1⟩
    refine replay_cons u rfl rfl rfl ?_
    exact replay_pop 6 (s := u) (fuel := fuel) rfl rfl ok
  · intro r hr
    simp only [sysvAmd64Cc, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem gfSecond (env : Gf64Env) (sp : UInt64) (exitPc : Nat) (tag : ByteArray) :
    InhabitsSemFn (x86ElfTable gf64ChainCode) sysvAmd64Cc 102 exitPc True
      (sysvRelSpec tag (gf64ChainMid env sp exitPc))
      (sysvRelSpec tag (gf64ChainOut env sp)) ⟨28, 2, 0⟩ := by
  refine sysvRelational _ _ _ _ _ _ _ _ (gfBridgeTrace sp ++ gfCallTrace 106 (sp + 8)) rfl ?_ ?_ ?_
  · unfold gfCallTrace gfTrace
    rw [totalObsAccesses_append, (silent_counts _ _).1]; rfl
  · unfold gfCallTrace gfTrace
    rw [totalObsCommits_append, (silent_counts _ _).2]; rfl
  intro s hp h
  obtain ⟨product, hm, hsp, ok₁, ok₂, ret⟩ := h
  change s.gpr 0 = gf64EnvProduct env s.mem at product
  change s.gpr 4 = sp at hsp
  change 28 ≤ s.meter at hm
  obtain ⟨bridge, preserved⟩ := gfBridgeRun s hp (by omega) (by rw [hsp]; exact ok₁)
  rw [hsp] at bridge
  have step : (gfBridge s).gpr 4 = sp + 8 := congrArg (· + 8) hsp
  obtain ⟨t, run, halt, pc, val, rsp, mem, saved, wipe⟩ :=
    gfRun gf64ChainCode 106 (Or.inr rfl) (by decide +kernel) rfl (gfBridge s) rfl
      (by change 26 ≤ s.meter - 2; omega) (by rw [step]; exact ok₂)
  rw [step] at run pc rsp
  refine ⟨t, runTracedSteps_append (x86ElfTable gf64ChainCode) 2 26 s (gfBridge s) t
      (gfBridgeTrace sp) (gfCallTrace 106 (sp+8)) bridge run,
    pc.trans ret, mem, ⟨?_, rsp, ?_⟩, ?_, wipe⟩
  · change t.gpr 0 = gf64Product (s.gpr 0) (readMem64 s.mem (UInt64.ofNat (s.gpr 4).toNat)) at val
    change t.mem = s.mem at mem
    change t.gpr 0 = gf64Product (gf64EnvProduct env t.mem) (readMem64 t.mem (UInt64.ofNat sp.toNat))
    rw [val, mem, product, hsp]
  · change (if t.halted then (1 : UInt64) else 0) = 1
    rw [halt]; rfl
  · intro r hr
    exact (saved r hr).trans (preserved r hr)

/-- Byte-level composition computes (a × b) × c with one common schedule for both
runs. The secret c comes from [RSP] and the final return address from [RSP + 8]. -/
theorem elf_x86_vpclmul_gf64_sem_link_seq
    (env : Gf64Env) (sp : UInt64) (exitPc : Nat) (tag : ByteArray) :
    InhabitsSemFn (x86ElfTable gf64ChainCode) sysvAmd64Cc 0 exitPc True
      (sysvRelSpec tag (gf64ChainIn env sp exitPc))
      (sysvRelSpec tag (gf64ChainOut env sp)) ⟨53, 2, 0⟩ :=
  sem_link_seq _ _ _ _ _ _ _ _ _ _ _ (gfFirst env sp exitPc tag) (gfSecond env sp exitPc tag)

private def chainCaller (a b c : UInt8) : X86MachineState :=
    { gpr := fun i => if i == 4 then 0x1000 else if i == 7 then a.toUInt64
                       else if i == 6 then b.toUInt64 else 0
      ymm := fun _ => Ymm256.zero
      cf := false, ofFlag := false, zf := false, rip := 0, halted := false, meter := 53
      mem := fun p => if p == 0x1000 then c else if p == 0x1008 then 0x40
                       else if p == 0x1010 then a else if p == 0x1018 then b else 0 }

/-- Two callers with distinct secret triples share a stack layout, a return
address and the callee-saved registers. The environment reads the saved operands
from the frame, and the third operand is the word consumed by POP. -/
theorem gf64Chain_entry_witness :
    let env : Gf64Env := fun m => (readMem64 m 0x1010, readMem64 m 0x1018)
    let tag := ByteArray.empty
    let Δ := UmemView.exclLeaf (.anchoredCell tag)
    ∃ s t : X86MachineState, s.rip = 0 ∧ t.rip = 0 ∧ SplitView Δ Δ .hole ∧
      (sysvRelSpec tag (gf64ChainIn env 0x1000 0x40)).ViewRel Δ (encodeX86State s) (encodeX86State t) ∧
      (∀ r, r ∈ sysvAmd64Cc.calleeSaved → (encodeX86State s).regs r = (encodeX86State t).regs r) ∧
      env s.mem = (7, 3) ∧ env t.mem = (1, 2) ∧
      readMem64 s.mem 0x1000 = 5 ∧ readMem64 t.mem 0x1000 = 4 := by
  refine ⟨chainCaller 7 3 5, chainCaller 1 2 4, rfl, rfl, rfl, ⟨rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, Nat.le_refl _, rfl, rfl, rfl, ?_⟩ <;> decide +kernel
  · refine ⟨⟨?_, ?_⟩, Nat.le_refl _, rfl, rfl, rfl, ?_⟩ <;> decide +kernel
  · intro r hr
    simp only [sysvAmd64Cc, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  all_goals decide +kernel

end Aurora.Mounts.VerifiedElfMount
