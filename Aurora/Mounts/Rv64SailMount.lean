module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.Rv64SailMount.IsaCodec
public import Aurora.Mounts.Rv64SailMount.PageTablesAndExec
public import Aurora.Mounts.Rv64SailMount.PrivilegeChecks
public import Aurora.Mounts.Rv64SailMount.TableAndRefinement
public import Aurora.Mounts.Rv64SailMount.HoistedTlbAndWorkload
public import Aurora.Mounts.Rv64SailMount.TlbProbes
public import Aurora.Mounts.Rv64SailMount.Frame
public import Aurora.Mounts.Rv64SailMount.Blocks
public import Aurora.Mounts.Rv64SailMount.Doubleword
public import Aurora.Mounts.Rv64SailMount.CoreWords
public import Aurora.Mounts.Rv64SailMount.CoreMemory
public import Aurora.Mounts.Rv64SailMount.CoreLower

/-! # RV64IM+H mount

The default machine fetches from translated physical memory. A tagged ROM
retains compatibility with pre-existing image-based lowering certificates.
The public interface includes both execution paths, their common reflected
table, TLB equivalence with its page-table probe accounting, and semantic
membership of unified-memory blocks. `CoreLower` compiles register-only step
regions of the table to Core terms, with soundness for steps and faults.
-/
