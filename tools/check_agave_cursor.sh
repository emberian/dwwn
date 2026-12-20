#!/bin/sh
# SPDX-License-Identifier: AGPL-3.0-only
# Run on Linux after lake build Aurora.Target.AgaveCursorSerialization
# and lake build Svm.Spec.Runtime.Executor in the independent checkout.
# The 1812-byte payload exercises the loader ABI directly, outside the wire transaction.
set -eu
: "${AR_LEAN_SVM:?set AR_LEAN_SVM to the ar-lean-svm checkout}"
test "$(uname -s)" = Linux || { echo "Run this gate on Linux" >&2; exit 1; }
work="$(mktemp -d)"
trap 'rm -f "$work/Emit.lean" "$work/Probe.lean" "$work/probe.so"; rmdir "$work"' EXIT

cat > "$work/Emit.lean" <<'LEAN'
import Aurora.Target.AgaveCursorSerialization
open Aurora.Target.ChainPackage
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected output path")
  let elf := emitStrictSbpfV3Elf [] (AgaveCursor.lengthProbe 8 1812)
  IO.FS.writeBinFile path elf
  IO.println s!"{elf.size} bytes"
LEAN
lake env lean --run "$work/Emit.lean" "$work/probe.so"

cat > "$work/Probe.lean" <<'LEAN'
import Svm.Spec.Runtime.Executor

open Svm

private def key (b : UInt8) : Pubkey := ⟨ByteArray.mk (Array.replicate 32 b), rfl⟩

private def check (label : String) (env : ExecEnv) (txn : TxnCtx) (ix : InstrInfo)
    (want : Completion InstrError) : IO Nat := do
  let out := executeTopLevel env txn ix 200000 0
  unless out.result = want do
    throw (IO.userError s!"{label} expected {repr want}, got {repr out.result}")
  let snapshot (a : Account) := (a.lamports, a.owner, a.executable, a.data)
  unless out.txn.accounts.map snapshot = txn.accounts.map snapshot do
    throw (IO.userError s!"{label} account diff")
  return 200000 - out.cu

private def checkLayout (elf : ByteArray) (layout : String) (features : FeatureSet) : IO Unit := do
  unless deployable features elf true do throw (IO.userError "sBPFv3 deployment rejected")
  let env : ExecEnv := { features, sysvars := {}, epochStakes := .unavailable, slot := 10 }
  -- Same lengths used in AgaveCursor.cursor_beyond_signed16. These records
  -- exercise layout, with no dependence on the token or vault authorities.
  let lens := #[2560,0,0,165,82,165,355,0]
  let accounts : Array Account := lens.map fun n => ⟨10000000,Bytes.zeros n,.systemProgram,false⟩
  let txn : TxnCtx := { keys := (Array.range 9).map fun i => key (i+1).toUInt8
                        accounts := accounts.push ⟨100000000,elf,.bpfLoader,true⟩ }
  let metas : Array InstrAccount := (Array.range 8).map fun i => ⟨i,i,false,false⟩
  let ix : InstrInfo := ⟨8, metas, Bytes.zeros 1812⟩
  let cost ← check "probe" env txn ix (.ok ())
  unless cost = 124 do throw (IO.userError s!"expected 124 CU, got {cost}")
  for n in [0,1,188,1811,1813,1836] do
    discard <| check "length" env txn {ix with data := Bytes.zeros n}
      (.fail .invalidAccountData)
  for i in [1:8] do
    discard <| check "duplicate" env txn {ix with accounts := metas.set! i ⟨0,0,false,false⟩}
      (.fail .invalidAccountData)
  discard <| check "count" env txn {ix with accounts := metas.pop}
    (.fail .invalidAccountData)
  -- A single unaligned account crosses both 16-bit thresholds. Its length
  -- changes all subsequent addresses without changing the executable.
  let wide := { txn with accounts := txn.accounts.set! 3 { accounts[3]! with data := Bytes.zeros 65537 } }
  let wideCost ← check "65537-byte account" env wide ix (.ok ())
  unless wideCost = cost do throw (IO.userError s!"cost changed to {wideCost} CU")
  IO.println s!"{layout} passed, both layouts {cost} CU, 14 atomic rejections"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a probe ELF path")
  let elf ← IO.FS.readBinFile path
  checkLayout elf "flat" .none
  checkLayout elf "segmented" (.ofList [.virtual_address_space_adjustments])
  checkLayout elf "direct" (.ofList [.virtual_address_space_adjustments,
    .account_data_direct_mapping, .direct_account_pointers_in_program_input,
    .provide_instruction_data_offset_in_vm_r2])
LEAN
(cd "$AR_LEAN_SVM" && lake env lean --run "$work/Probe.lean" "$work/probe.so")
