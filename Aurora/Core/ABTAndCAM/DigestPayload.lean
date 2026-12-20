module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ABTAndCAM.Validation

public section
namespace Aurora.Core.ABT
open Aurora.Prelude
namespace HomoiconicArena

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem arenaDigestPayload :
    let d := computeNodeDigest384 defaultCompress384 #[⟨1, 2, 3, 4, 5, 6⟩, ⟨7, 8, 9, 10, 11, 12⟩]
    let bin := fun b w => d (.opNode (.kernel (.Prim64 (.bin b))) [(0, 0), (0, 1)] w)
    bin .add 1 ≠ bin .add 2 ∧
    d (.opNode (.parCommit [1] false) [(0, 0), (0, 1)]) ≠
      d (.opNode (.parCommit [2] false) [(0, 0), (0, 1)]) := by
  dsimp only
  constructor
  all_goals apply mt (congrArg Digest384.w0); decide +kernel

end HomoiconicArena
end Aurora.Core.ABT
end
