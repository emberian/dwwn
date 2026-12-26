/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0).
Run with the Lean interpreter after building the library. Only verifier
calls are timed. The salts and public challenges are fixed test data.
-/
import Aurora.Exec.CatgradMosaicMxfp4

set_option autoImplicit false

namespace CatgradMosaicBench

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Proof.JaggedLayout
open Aurora.Exec.CatgradMosaicMxfp4 Aurora.Exec.CatgradMosaicMxfp4.Fixture

private def words (r : Request) (p : Receipt) : Array GF192Word :=
  let g := packed r p.toTrace
  (Array.range (2 ^ (layout r).ambientVars)).map fun i =>
    g (fun bit => testBitNat i bit.val)

-- Independent reference values for the four lane positions in the test blocks.
private def lanes (shift : Nat) (even odd lastEven lastOdd : Int) : Array Int :=
  (Array.range 32).map fun j =>
    let c := if j = 30 then lastEven else if j = 31 then lastOdd
      else if j % 2 = 0 then even else odd
    c * (2 : Int) ^ shift

private def checkOutputs (a b : Result) : IO Unit := do
  unless a.bits == 0x4360 && b.bits == 0xc3e2 &&
      a.pull.value == 898 * (2 : Int)^254 && b.pull.value == (-902) * (2 : Int)^255 do
    throw (IO.userError "Incorrect signed dot or BF16 result")
  unless a.pull.gradX == lanes 126 6 (-9) 3 3 &&
      a.pull.gradW == lanes 128 36 (-36) 3 (-9) &&
      b.pull.gradX == lanes 127 10 (-15) (-5) (-5) &&
      b.pull.gradW == lanes 128 (-60) 60 (-5) 15 do
    throw (IO.userError "Incorrect cotangent")

@[noinline] private def measure (root : Hash256) (p : Receipt) : IO Nat := do
  let src ← IO.mkRef p
  let dst ← IO.mkRef false
  let start ← IO.monoNanosNow
  dst.set (verify req root coins (← src.get))
  let stop ← IO.monoNanosNow
  unless (← dst.get) do throw (IO.userError "Rejected a valid proof")
  return stop - start

private def reject (name : String) (accepted : Bool) : IO Unit := do
  if accepted then throw (IO.userError s!"Accepted a modified {name}")
  IO.println s!"rejected={name}"

private def mutations (root : Hash256) (p : Receipt) : IO Unit := do
  let check := verify req root coins
  let a := p.result 3
  let badGrad := a.pull.gradW.modify 31 (· + 1)
  let other := { a with pull := { a.pull with gradW := badGrad } }
  reject "cotangent" (check { p with result := fun i => if i = 3 then other else p.result i })
  let flipped := { a with bits := a.bits ^^^ 1 }
  reject "BF16" (check { p with result := fun i => if i = 3 then flipped else p.result i })
  let changed := p.tr.modifyHead (fun ((x, y), c) => ((gf192AddExec x gf192One, y), c))
  reject "sumcheck" (check { p with tr := changed })
  reject "root" (verify req { root with w0 := root.w0 ^^^ 1 } coins p)
  reject "trace commitment" (check
    { p with commitment := { p.commitment with w0 := p.commitment.w0 ^^^ 1 } })
  reject "tied mask" (verify wrongTie root coins p)
  reject "WHIR bytes" (check { p with raw := p.raw.push 0 })
  reject "terminal value" (check { p with value := gf192AddExec p.value gf192One })
  reject "verifier tape" (verify req root {coins with rounds := coins.rounds.reverse} p)
  reject "NaN activation" (verify {req with xs := #[{ activation with scale := 255 }]} root coins p)
  let changedBank : Bank := fun i => if i = 11 then weight 3 else p.bank i
  reject "weight" (check { p with bank := changedBank })
  let other : Bank := fun i => if i = 14 then weight 3 else p.bank i
  unless check { p with bank := other } do
    throw (IO.userError "Verifier read an inactive weight")

def run : IO Unit := do
  let root := (modelTree req weight).root
  let proof := prove req weight coins (Aurora.Exec.Scaled384.deriveSaltSource ⟨3,5,7,11,13,17⟩)
  let a := proof.result 3
  let b := proof.result 11
  checkOutputs a b
  -- Resolve any lazy prover computations outside of the timed calls.
  let p := { proof with result := fun i => if i = 3 then a else b }
  unless objective req p.toTrace == 11714 * (2 : Int)^254 &&
      tokenGradient req p.toTrace == Array.zipWith (· + ·) a.pull.gradX b.pull.gradX do
    throw (IO.userError "Incorrect shared-token gradient or objective")
  let cs := claims req p.toTrace coins
  let some field := batchPullback req.tile (layout req) cs
    | throw (IO.userError "GF192 pullback failed")
  unless field.value == Aurora.Proof.MosaicHolography.batchMosaicTarget gf192RingModel (layout req) cs &&
      field.gradX == (cs.map (·.alpha)).toArray &&
      field.gradW == (cs.map (·.value)).toArray do
    throw (IO.userError "Incorrect GF192 target or adjoint")
  let active := words req p
  -- Build the dense trace with the same tile, seeds and bank. This does not
  -- generate a second proof or enter the timed verifier path.
  let rows ← (Array.range dense.scores.size).mapM fun i => do
    let some result := compute dense weight i
      | throw (IO.userError s!"Dense expert {i} failed")
    pure result
  let denseP : Receipt := { p with bank := weight, result := fun i => rows.getD i default }
  let full := words dense denseP
  let denseSize := full.size
  unless active.size == 8 && denseSize == 64 && p.tr.length == 3 do
    throw (IO.userError "Unexpected table size or transcript length")
  unless active == (full.extract 12 16 ++ full.extract 44 48) do
    throw (IO.userError "Sparse slots differ from dense rows 3 and 11")
  IO.println s!"experts={req.scores.size} k={req.k} tile={req.tile} rounds={p.tr.length}"
  IO.println s!"active_words={active.size} dense_words={denseSize} factor={denseSize / active.size}"
  IO.println s!"opening_bytes={p.raw.size} batch_claims={(claims req p.toTrace coins).length}"
  IO.println s!"opened={p.opening.indices} auxiliary_hashes={p.opening.auxHashes.size}"
  IO.println s!"bf16=[{a.bits}, {b.bits}] gradient_lanes_checked=128 field_pullback=true"
  let _ ← measure root p
  let mut ns : List Nat := []
  for _ in [:5] do
    let t ← measure root p
    ns := t :: ns
  let median := (ns.mergeSort (fun a b => decide (a ≤ b))).getD 2 0
  IO.println s!"verify_ns={ns.reverse} median_ns={median}"
  mutations root p
  IO.println "inactive weight unchanged, dense slices match"

#eval run

end CatgradMosaicBench
