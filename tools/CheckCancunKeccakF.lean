/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
import Aurora.Target.CancunFlatMerkle384
import Aurora.Target.CancunNonpayable

/-!
    lake env lean --run tools/CheckCancunKeccakF.lean out
    uv run tools/check_cancun_keccak.py out

Emit numeric-lane Cancun probes for the Python gate. The Lean gate compares
every returned lane against the unboxed reference permutation and the
source transcript and Merkle implementations.
-/

open Aurora.Target.ChainPackage.CancunKeccakF
open Aurora.Prelude Aurora.Core.Syntax Aurora.Mounts.JauneEvmMount

private def test (dir : System.FilePath) (name : String) (kernel : List UInt8)
    (input want : List UInt64) : IO Unit := do
  let code := nonpayableGuard ++ install ++ kernel ++
    pushOffset (32 * want.length) ++ pushOffset 0 ++ [0xf3]
  let encode (xs : List UInt64) := xs.flatMap fun w => wordToBytes32BE (BitVec.ofNat 256 w.toNat)
  let data := encode input
  let expected := encode want
  IO.FS.writeBinFile (dir / s!"{name}.bin") ⟨code.toArray⟩
  IO.FS.writeBinFile (dir / s!"{name}.input") ⟨data.toArray⟩
  IO.FS.writeBinFile (dir / s!"{name}.expected") ⟨expected.toArray⟩
  let s := startFrame code data 1000000 (fun _ => 0) (fun _ => 0)
  match runCancunFuel 150000 s with
  | .halted final status =>
    unless status == 0 && !final.world.reverted && final.world.returnData == expected do
      throw (IO.userError s!"{name} failed at pc={final.pc}, status={status}")
    IO.println s!"{name} PASS, {code.length} bytes, {1000000-final.gasRem} gas"
  | _ => throw (IO.userError s!"{name} did not return")

/-- The input contains numeric UInt64 lanes. Clear high bits on the machine. -/
private def load (i : Nat) : List UInt8 :=
  pushOffset (32*i) ++ [0x35] ++ pushLane 0xffffffffffffffff ++ [0x16]

open Aurora.Exec Aurora.Target.ChainPackage in
private def testFrontier (dir : System.FilePath) (name : String) (height : Nat)
    (indices : Array Nat) : IO Unit := do
  let leaf (i : Nat) : Digest384 :=
    let n := UInt64.ofNat (i+1)
    ⟨n, n*n, n*3, 0xffffffffffffffff - n, n <<< 58, 11*n⟩
  let tree := buildFlatMerkle384 ((List.range (2^height)).map leaf).toArray
  let proof := packSteiner384 tree indices
  let leaves := indices.map leaf
  let some code := compileCancunFlatMerkle384 height indices tree.root
    | throw (IO.userError s!"{name} compilation rejected")
  let packet := encodeCancunFlatMerkle384 leaves proof
  unless verifySteiner384SinglePass defaultCompress384 tree.root leaves proof &&
      code.length == 1684 + 197 * (indices.size + proof.auxHashes.size) do
    throw (IO.userError s!"{name} single-pass verifier or code-size mismatch")
  IO.FS.writeBinFile (dir / s!"steiner_{name}.bin") ⟨code.toArray⟩
  IO.FS.writeBinFile (dir / s!"steiner_{name}.input") ⟨packet.toArray⟩

open Aurora.Target.ChainPackage in
def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "expected output directory")
  let dir := System.FilePath.mk out
  IO.FS.createDirAll dir
  let ks := { zeroKState with a00 := 1, a07 := 0xffffffffffffffff, a16 := 3, a24 := 0x8000000000000000 }
  let init := (List.range 25).flatMap fun i => load i ++ storeLane i
  let dump := (List.range 25).flatMap fun i => loadLane i ++ writeAt (32*i)
  test dir "keccak_f1600" (init ++ callKeccakF ++ dump) (lanes ks) (lanes (keccakF1600 ks))
  let transcript : List UInt64 := [1,2,3,4,5,6,7,8,9,10,11,12]
  test dir "keccak_squeeze" (squeeze ((List.range 12).map load) 0 ++ writeAt 0)
    transcript [defaultSponge transcript 0]
  let l : Digest384 := ⟨0,2,3,4,5,6⟩
  let r : Digest384 := ⟨7,8,9,10,11,0xffffffffffffffff⟩
  let h := defaultCompress384 l r
  test dir "keccak_pair384" (compress384 ((List.range 6).map load) ((List.range' 6 6).map load) 0)
    [l.w0,l.w1,l.w2,l.w3,l.w4,l.w5,r.w0,r.w1,r.w2,r.w3,r.w4,r.w5]
    [h.w0,h.w1,h.w2,h.w3,h.w4,h.w5]

  for bad in [#[], #[0,0], #[1,0], #[4]] do
    unless (compileCancunFlatMerkle384 2 bad demoCancunTree384.root).isNone do
      throw (IO.userError "Invalid public query shape accepted")
  testFrontier dir "singleton" 0 #[0]
  testFrontier dir "siblings" 1 #[0,1]
  testFrontier dir "mixed" 3 #[0,4,5,7]
  testFrontier dir "sparse" 4 #[13]
  testFrontier dir "dense" 4 ((List.range 16).toArray)
