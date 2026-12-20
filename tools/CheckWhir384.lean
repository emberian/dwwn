/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
import Aurora.Target.AgaveWhir384Source

/-!
Replay the public proof cases of a signed LiteSVM run with the independent
Scaled384 verifier. Each record is the observed Boolean result, followed
by the pinned statement read from the account and the submitted opening.
Account-level refusals have no proof verdict and are omitted from this trace.
-/
open Aurora.Target.ChainPackage

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected path to WHIR384_TRACE")
  let trace ← IO.FS.readBinFile path
  let stride := 1 + 8 * (Whir384.publicWords + Whir384.proofWords)
  unless trace.size % stride == 0 && trace.size != 0 do
    throw (IO.userError "empty or incomplete WHIR trace")
  let mut accepts := 0
  for i in [0:trace.size/stride] do
    let offset := stride*i
    let expected := trace.get! offset
    let raw := trace.extract (offset+1) (offset+stride)
    let actual := WhirSource.packetDecision raw
    unless expected == (if actual then 1 else 0) do
      throw (IO.userError s!"WHIR packet {i} disagrees with signed execution")
    if actual then accepts := accepts + 1
  let count := trace.size / stride
  unless 0 < accepts && accepts < count do
    throw (IO.userError "expected both accepted and rejected packets")
  IO.println s!"PASS {count} Scaled384 decisions, {accepts} accepted and {count-accepts} rejected"
