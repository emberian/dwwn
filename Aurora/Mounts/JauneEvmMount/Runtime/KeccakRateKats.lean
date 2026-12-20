module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Runtime.WordAndState

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace Aurora.Mounts.JauneEvmMount

theorem evmKeccakBytes_kat135 :
    keccakSlice ((List.range 135).map UInt8.ofNat) =
      0xcbdfd9dee5faad3818d6b06f95a219fd290b0e1706f6a82e5a595b9ce9faca62#256 := by
  decide +kernel

theorem evmKeccakBytes_kat136 :
    keccakSlice ((List.range 136).map UInt8.ofNat) =
      0x7ce759f1ab7f9ce437719970c26b0a66ff11fe3e38e17df89cf5d29c7d7f807e#256 := by
  decide +kernel

end Aurora.Mounts.JauneEvmMount

end
