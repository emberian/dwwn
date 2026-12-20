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
theorem arenaDigestEffects :
    let d := computeNodeDigest384 defaultCompress384 #[⟨1, 2, 3, 4, 5, 6⟩, ⟨7, 8, 9, 10, 11, 12⟩]
    d (.opNode (.kernel (.Shift .downPos)) [(0, 0)]) ≠
      d (.opNode (.kernel (.Shift .upNeg)) [(0, 0)]) ∧
    d (.opNode (.squeezeChal .gf2_64 1) [(1, 0)]) ≠
      d (.opNode (.squeezeChal .fp61 1) [(1, 0)]) := by
  dsimp only
  constructor
  all_goals apply mt (congrArg Digest384.w0); decide +kernel

end HomoiconicArena
end Aurora.Core.ABT
end
