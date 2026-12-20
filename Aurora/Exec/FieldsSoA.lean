module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.FoldCore
public import Aurora.Exec.FieldsSoA.GF64AndGF192
public import Aurora.Exec.FieldsSoA.Fp61
public import Aurora.Exec.FieldsSoA.GF256Tower
public import Aurora.Exec.FieldsSoA.SoAKernels

/-!
# Packed binary and prime fields

The scalar modules implement carryless multiplication, the cubic extension,
the Artin–Schreier tower and canonical prime residues. `SoAKernels` supplies
the corresponding vector loops and additive transform.
-/
