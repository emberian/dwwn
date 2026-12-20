module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.BunchedUmem.ViewPcm
public import Aurora.Core.BunchedUmem.PatriciaSplit
public import Aurora.Core.BunchedUmem.SupportAndLease

/-!
# Bunched spatial views

* `ViewPcm` defines the 16-way radix view, partial merge, persistent core,
  guard encoding and longest-common-prefix split.
* `PatriciaSplit` composes compressed nodes. Its checked merge also rejects
  duplicate global resource identities, even at distinct addresses.
* `SupportAndLease` splits contexts by path support, records the ordered
  observations of causal read trees and manages generational leases.

`CausalReadProjection` is the read-tree interface. The original
`MonotoneRecordedProjection` spelling remains available in `Aurora.Core.Umem`.
Monotonicity of a subscription is a separate law in `Aurora.OS.Soonvar`.
-/
