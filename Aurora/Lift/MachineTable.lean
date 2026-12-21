module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lift.MachineTable.Step
public import Aurora.Lift.MachineTable.Loop
public import Aurora.Lift.MachineTable.WpAndFrame
public import Aurora.Lift.MachineTable.Rv64hAndCoreLower
public import Aurora.Lift.MachineTable.HoistedTlbAndLoops
public import Aurora.Lift.MachineTable.XorLoop
public import Aurora.Lift.MachineTable.DuplexRoundCheck
public import Aurora.Lift.MachineTable.Witnesses

/-! # Machine tables

Public entry point for the step language, residual execution, frame and loop rules,
the compact RV64-H table with its lowering to Core terms, and the SPIR-V word scanner.
The byte-decoded sBPF, EVM, RV64 and x86-64 ELF machines are under `Aurora.Mounts`.
-/
