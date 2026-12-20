/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
import Aurora.Target.AgaveWhir384Source

/-!
Generate the two-variable, four-query WHIR opening consumed by the sBPF
verifier. The packet contains 15 public words (root, x, y, claim), then the
stage encoded by the circuit codec. The terminal rows expose all four table entries.

    lake env lean --run tools/GenerateWhir384.lean whir.bin [seed]
-/

set_option autoImplicit false
open Aurora.Exec Aurora.Exec.Scaled Aurora.Target.ChainPackage

private def sample (s : UInt64) (i : Nat) : W :=
  CircuitFS.sample (CircuitFS.step ⟨s, 43, 71, 79, 103, 127⟩ 0x57484952 [UInt64.ofNat i])

def main (args : List String) : IO Unit := do
  let path :: rest := args | throw (IO.userError "expected an output path")
  let s : UInt64 ← match rest with
    | [] => pure 137
    | [arg] => do
      let some n := arg.toNat? | throw (IO.userError "expected a decimal seed")
      unless n < 2^64 do throw (IO.userError "seed exceeds UInt64")
      pure n.toUInt64
    | _ => throw (IO.userError "expected at most one seed")
  let f : Tab := fun i => sample s (i%4)
  IO.FS.writeBinFile path (WhirSource.packet f (sample s 4) (sample s 5))
