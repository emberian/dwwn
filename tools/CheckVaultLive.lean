/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
import Aurora.Target.AgaveGather

/-!
    lake build Aurora.Target.AgaveGather
    lake env lean --run tools/CheckVaultLive.lean

Mounted tests of the shared live-slot compiler and public-input gather.
Use the raw Boolean kernel verdict here. The transaction gate separately
checks Agave status conversion, CPI and post-transaction account bytes.
-/

open Aurora.Mounts.SvmMount Aurora.Target.ChainPackage Aurora.Target.SbpfV3

/-- Execute a strict image with an observation EXIT appended by these tests. -/
private def observe (elf : ByteArray) (b : ByteArray) (want : UInt64) : Bool := Id.run do
  let some img := loadStrictSbpfV3 elf | return false
  let r := fun j : SvmReg =>
    if j = 1 then inputRegionStart else if j = 10 then stackRegionStart+4096 else 0
  let cu := img.words.length
  return runVault cu (vaultState img.words.toArray img.entryPc cu r b (zeroBytes 4096)) ==
    some (want, b)

/-- Reserve 510 words. The two available physical slots must suffice for
the 1024 additions and the final constraint on their result. -/
private def checkLongLive : Bool := Id.run do
  let mk := fun reserve => compileVaultElf .r7 reserve 2 liveSlotStress
      [.mov64Reg .r7 .r1, .add64Imm .r7 83000] [.exit]
  let some elf := mk 510 | return false
  let input := fun v => storeLE64 (storeLE64 (zeroBytes 83016) 83000 1 8) 83008 v 8
  return (mk 511).isNone && observe elf (input 1) 1 && observe elf (input 2) 0

namespace Gather

open VaultAbi

/-- The real public comparison follows the cursor and a copy into the
commitment slot. This fixture substitutes a recorded commitment for the
seven Keccak calls, so it isolates the cursor and comparison code. -/
private def testElf : Option ByteArray :=
  compileVaultElf .r9 32 14 publicChecks
    (agaveCursor 8 ++ [account .r8 0, .add64Imm .r8 88] ++
      copyWords .r10 (65536-128) .r8 root 4 ++ publicInputs) [.exit]

private def next (p n : Nat) := p + 88 + ((n + 7) / 8) * 8 + 10240 + 8

private def cases (elf : ByteArray) (sizes : List Nat) : Bool := Id.run do
  let ix := sizes.foldl next 8
  let mut buf := storeLE64 (zeroBytes (ix+152)) 0 8 8
  let mut base := 8
  for n in sizes do
    buf := storeLE64 (buf.set! base 255) (base+80) (UInt64.ofNat n) 8
    base := next base n
  buf := storeLE64 buf ix 112 8
  let pairs := ((List.range 4).map (fun i => (96+root+8*i, ix+32+8*i))) ++
    (List.range 3).map (fun i => (96+claim+8*i, ix+96+8*i))
  for ((actual,signed),i) in pairs.zipIdx do
    let value := 0x8000000000000100 + UInt64.ofNat i
    buf := storeLE64 (storeLE64 buf actual value 8) signed value 8
  unless ix > 65536 && observe elf buf 1 do return false
  for (actual,signed) in pairs do
    for addr in [actual,signed] do
      let damaged := buf.set! (addr+7) (buf.get! (addr+7) ^^^ 128)
      unless observe elf damaged 0 do return false
  return true

def check : Bool := Id.run do
  let some elf := testElf | return false
  return cases elf [2560,0,0,165,82,165,355,0] &&
    cases elf [3584,1,7,165,82,165,355,1812] &&
    cases elf [3584,32769,16,165,82,165,355,1024]

end Gather

def main : IO Unit := do
  unless checkLongLive do throw (IO.userError "live-slot reuse or frame bound failed")
  unless Gather.check do throw (IO.userError "public input gather or cursor failed")
  IO.println "PASS 1029 VOps in 2 slots, frame overflow refusal, 3 dynamic layouts, 42 high-bit mutations"
