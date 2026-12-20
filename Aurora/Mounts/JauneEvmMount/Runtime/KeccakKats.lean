module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Runtime.KeccakRateKats
public import Aurora.Mounts.JauneEvmMount.Runtime.KeccakStatementKat

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace Aurora.Mounts.JauneEvmMount

theorem evmKeccakBytes_empty_kat :
    evmKeccakBytes ByteArray.empty =
      0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470#256 := by
  decide +kernel

theorem evmKeccakBytes_abc_kat :
    evmKeccakBytes ⟨#[0x61, 0x62, 0x63]⟩ =
      0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45#256 := by
  decide +kernel

/- Last padding bit shares a byte at 135, an entire extra block is
needed at 136, and the 416-byte vector exercises the statement length. -/
theorem evmKeccakBytes_boundary_kat :
    keccakSlice ((List.range 135).map UInt8.ofNat) =
      0xcbdfd9dee5faad3818d6b06f95a219fd290b0e1706f6a82e5a595b9ce9faca62#256 ∧
    keccakSlice ((List.range 136).map UInt8.ofNat) =
      0x7ce759f1ab7f9ce437719970c26b0a66ff11fe3e38e17df89cf5d29c7d7f807e#256 ∧
    keccakSlice ((List.range 416).map UInt8.ofNat) =
      0x1b32d1a886a3206fa7c99fcc243df4017299c81e07b7728eaaa768241bceacd3#256 := by
  exact ⟨evmKeccakBytes_kat135, evmKeccakBytes_kat136, evmKeccakBytes_kat416⟩

end Aurora.Mounts.JauneEvmMount

end
