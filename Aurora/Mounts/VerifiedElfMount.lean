module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.VerifiedElfMount.Elf64Slicer
public import Aurora.Mounts.VerifiedElfMount.X86Codec
public import Aurora.Mounts.VerifiedElfMount.MachineAndTable
public import Aurora.Mounts.VerifiedElfMount.Gf64Vpclmul
public import Aurora.Mounts.VerifiedElfMount.Montmul1x
public import Aurora.Mounts.VerifiedElfMount.Montmul2x

/-!
# Verified ELF64 x86-64 routines

The slicer and codec feed one metered reference machine and its verified lifting table.
The three routine modules certify the code from `tools/verified_elf.S` against
relational calling conventions. Budgets measure instructions and observed accesses.
Memory operations require an in-range eight-byte window in the 48-bit address space.
-/
