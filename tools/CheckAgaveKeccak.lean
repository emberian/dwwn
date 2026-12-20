/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
import Aurora.Target.AgaveKeccakF
import Aurora.Target.AgaveRun

/-!
    lake build Aurora.Target.AgaveKeccakF Aurora.Target.AgaveRun
    lake env lean --run tools/CheckAgaveKeccak.lean

Run generated instruction words on the metered mount. Compare all 25 lanes
after each round and check the final squeeze through both runner APIs.
-/
open Aurora.Prelude Aurora.Target.ChainPackage Aurora.Target.SbpfV3 Aurora.Mounts.SvmMount
open KeccakSchedule

private def check (s : KState) : IO Unit := do
  let stack : ByteArray := ByteArray.mk (((lanes s).flatMap wordToBytesLE).toArray ++
    Array.replicate (4096-200) 0x55)
  let regs : SvmReg → UInt64 := fun r =>
    if r == 10 then stackRegionStart+4096 else 0xFFFFFFFFFFFFFFFF - UInt64.ofNat r.val
  let code := keccakFCode ++ [.ldxdw .r0 .r10 (keccakFStack 0), .exit]
  let start := vaultState (code.map encodeInsnWord).toArray 0 (keccakFCu+2) regs .empty stack
  let introLen := KeccakF.setup.length + 1
  let some u := runSvmSteps introLen start | throw (IO.userError "setup failed")
  let mut t := u
  let mut spec := s
  for (rc,i) in roundConstants.zipIdx do
    let some u := runSvmSteps (KeccakF.roundBody.length+1) t
      | throw (IO.userError s!"fault in round {i}")
    t := u
    spec := roundS spec rc
    let got := (List.range 25).map fun j => loadLE64 t.mem.stack (8*j) 8
    unless got == lanes spec do
      throw (IO.userError s!"lane mismatch in round {i}")
    unless t.pc.toNat == (if i+1 == 24 then keccakFCode.length else introLen) &&
        t.regs 5 == UInt64.ofNat (8*(i+1)) &&
        [6,7,8,9,10].all (fun r => t.regs r == regs r) &&
        t.mem.stack.extract (8*55) 4096 == u.mem.stack.extract (8*55) 4096 do
      throw (IO.userError s!"loop or frame mismatch in round {i}")
  unless t.cu == 2 && spec == keccakF1600 s &&
      t.mem.stack.extract (8*79) 4096 == stack.extract (8*79) 4096 do
    throw (IO.userError "bad final state or cost")
  let expected := (keccakF1600 s).a00
  unless runVault (keccakFCu+2) start == some (expected,ByteArray.empty) &&
      runSvmToExit (keccakFCu+2) start == some expected &&
      (runSvmUntilHalt (keccakFCu+1) start).isNone do
    throw (IO.userError "wrong top-level return or fuel accounting")

def main : IO Unit := do
  let mut state := zeroKState
  for _ in [0:8] do
    check state
    state := keccakF1600 state
  IO.println s!"PASS 8 Keccak-f inputs, 24 rounds × 25 lanes, {keccakFCode.length} instructions, {keccakFCu} CU"
