module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aul4.Translation.RadixWalk
public import Aul4.Translation.HoistedTlb
public import Aul4.Translation.MultiArchMmu
public import Aul4.Translation.Sv39ArchAndFixtures

/-!
# Page walks and hoisted translation

The public `Aul4` API shared by the kernel and the ISA mounts. The walkers are
independent of scheduling and IPC. The hoisting proof depends only on the radix
walker and its memory-frame theorem, independently of the concrete fixtures.
-/
