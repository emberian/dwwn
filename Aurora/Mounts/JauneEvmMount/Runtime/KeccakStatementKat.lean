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

theorem evmKeccakBytes_kat416 :
    keccakSlice ((List.range 416).map UInt8.ofNat) =
      0x1b32d1a886a3206fa7c99fcc243df4017299c81e07b7728eaaa768241bceacd3#256 := by
  decide +kernel

end Aurora.Mounts.JauneEvmMount

end
