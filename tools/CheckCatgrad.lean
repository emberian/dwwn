/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0).
The line protocol is private to diffo_open_hypergraphs_catgrad.py.
-/
import Aurora.Exec.CatgradTiledOptic
import Aurora.Proof.OcpMxfp4AndTopK
import Lean.Data.Json

open Lean Aurora.Prelude Aurora.Core.Syntax Aurora.Exec.FieldsSoA
open Aurora.Exec.OpenHypergraph Aurora.Proof.MBP Aurora.Proof.OcpMxfp4AndTopK

set_option autoImplicit false

private structure Row where
  tag : String
  src : List Nat
  dst : List Nat
  params : Array Nat
  deriving FromJson

private structure Fixture where
  ring : String
  wires : Nat
  inputs : List Nat
  outputs : List Nat
  edges : List Row
  x : Array Nat
  dx : Array Nat
  q : Array Nat
  tile : Nat
  deriving FromJson

private def decodeOp {R : Type} (read : Nat → R) (row : Row) :
    Except String (DiffHgOp R × List Nat × List Nat) := do
  let op : DiffHgOp R ← match row.tag, row.params.toList with
    | "const", [c] => pure (.const (read c))
    | "copy", [] => pure (.copy row.dst.length)
    | "scale", [c] => pure (.scale (read c))
    | "add", [] => pure .add
    | "mul", [] => pure .mul
    | "mat", _ => pure (.matVec row.dst.length row.src.length (row.params.map read))
    | _, _ => throw s!"bad row {row.tag}"
  return (op, row.src, row.dst)

private def execute {R : Type} (C : CommRingModel R) (read : Nat → R) (write : R → Int)
    (f : Fixture) : Except String Json := do
  let g := packHg f.wires f.inputs f.outputs (← f.edges.mapM (decodeOp read))
  let x := f.x.map read
  let dx := f.dx.map read
  let q := f.q.map read
  let encode := fun (v : Option (Array R)) => toJson (v.map fun xs => xs.map write)
  let layers := parallelSsa g
  let optic := compileOptic C g
  let results := [("layers", toJson (layers.map fun ls => ls.map (·.map WavefrontSsa.edgeId))),
    ("strict", toJson (strictMonogamous g)), ("affine", toJson (monogamousHypergraphOk g)),
    ("compiled", toJson optic.isSome), ("y", encode (evalHg C g x))]
  let some opt := optic | return Json.mkObj results
  let forward := evalHg C opt.fwd x
  let reverseInput := forward.map fun ys =>
    ys.extract (ys.size - opt.residualCount) ys.size ++ q
  let tiled := evalSsaMimd (runGateSsa C) f.tile
  return Json.mkObj (results ++ [
    ("ready", toJson (scheduleReady g && scheduleReady opt.fwd && scheduleReady opt.rev)),
    ("residualCount", toJson opt.residualCount),
    ("forward", encode forward),
    ("jvp", encode (jvpHg C g x dx)),
    ("vjp", encode (reverseInput.bind (evalHg C opt.rev))),
    ("verifier", encode (gkrPullback? C g q)),
    ("sequential", encode (evalSsaSeq (runGateSsa C) g x)),
    ("tiled", encode (tiled g x)),
    ("tiledForward", encode (tiled opt.fwd x)),
    ("tiledReverse", encode (reverseInput.bind (tiled opt.rev)))])

private def limb (x i : Nat) : UInt64 := (x >>> (64 * i)).toUInt64

private def runLine (line : String) : Except String Json := do
  let f : Fixture ← fromJson? (← Json.parse line)
  match f.ring with
  | "gf192" =>
    execute gf192RingModel
      (fun n => ⟨limb n 0, limb n 1, limb n 2⟩)
      (fun a => Int.ofNat (a.w0.toNat + (a.w1.toNat <<< 64) + (a.w2.toNat <<< 128))) f
  | "gf256" =>
    execute gf256RingModel
      (fun n => ⟨limb n 0, limb n 1, limb n 2, limb n 3⟩)
      (fun a => Int.ofNat (a.w0.toNat + (a.w1.toNat <<< 64) +
        (a.w2.toNat <<< 128) + (a.w3.toNat <<< 192))) f
  | "fp61" =>
    execute Fp61.ringModel (fun n => toSyntaxFp61 n.toUInt64)
      (fun a => Int.ofNat (ofSyntaxFp61 a).toNat) f
  | "mx" =>
    execute intRingModel
      (fun n => ocpDecodeTwiceE2M1 ⟨n % 16, Nat.mod_lt _ (by decide)⟩) id f
  | _ => throw s!"bad ring {f.ring}"

open Aurora.Proof.JaggedLayout Aurora.Core.OpenHypergraph in
private def checkWave64 : IO Unit := do
  let some (net, worker) := compileSwizzledTile (Sig := stdAlgSig) .intRing
      gpu32BankProj gpu8SegProj gpuWave64TransposedPhase
    | throw (IO.userError "wave64 compilation")
  let words := (Array.range 256).map Int.ofNat
  let expected := (Array.range 256).map fun i => Int.ofNat (i ^^^ (i / 32))
  let optic := toOptic #[] net
  unless wfGraded (toHg net) && optic.residuals.isEmpty do
    throw (IO.userError "invalid graded wave64 optic")
  let some v := evalRegime (Sig := stdAlgSig) .intRing net words.toList
    | throw (IO.userError "wave64 primal")
  let some grad := evalRegime (Sig := stdAlgSig) .intRing optic.rev words.toList
    | throw (IO.userError "wave64 adjoint")
  unless (net.outputs.map v : List Int) == expected.toList &&
      (net.inputs.map grad : List Int) == expected.toList do
    throw (IO.userError "wave64 address mismatch")
  for tile in [1, 32, 64] do
    unless evalSsaMimd (runGateSsa intRingModel) tile worker words == some expected do
      throw (IO.userError "wave64 consuming worker")
  let missing : F2Rect 3 8 := fun _ _ => false
  if (compileSwizzledTile (Sig := stdAlgSig) .intRing gpu32BankProj missing
      gpuWave64TransposedPhase).isSome then
    throw (IO.userError "accepted incomplete address labels")

/-- Test repeated boundary IDs, invalid ownership, cycles and arity faults
independently of the random generator's construction of valid DAGs. -/
private def checkBoundaries : IO Unit := do
  let C := intRingModel
  let id2 : DiffGraph Int := hgId #[(), ()]
  let add : DiffGraph Int := packHg 3 [0,1] [2] [(.add, [0,1], [2])]
  let dup : DiffGraph Int := packHg 3 [0] [1,2] [(.copy 2, [0], [1,2])]
  let emptyWire : DiffGraph Int := packHg 1 [] [] []
  let dropped : DiffGraph Int := packHg 1 [0] [] []
  unless monogamousHypergraphOk emptyWire && monogamousHypergraphOk dropped &&
      !strictMonogamous emptyWire && !strictMonogamous dropped && strictMonogamous dup do
    throw (IO.userError "affine and strict incidence")
  let repeated : DiffGraph Int := packHg 2 [0] [1] [(.add, [0,0], [1])]
  unless wireFipGrade dup 0 == .omega && wireFipGrade dup 1 == .linExact &&
      wireFipGrade dropped 0 == .zero && wireFipGrade repeated 0 == .bot do
    throw (IO.userError "copy, read, drop, and aliased-input grades")
  let some doubled := hgComp dup add | throw (IO.userError "pushout")
  let some lifted := hgComp id2 (hgTensor doubled doubled)
    | throw (IO.userError "tensor")
  unless evalSsaMimd (runGateSsa C) 1 lifted #[7,-11] = some #[14,-22] do
    throw (IO.userError "pushout/tensor evaluation")
  unless gkrPullback? C lifted #[5,-3] = some #[10,-6] do
    throw (IO.userError "pushout/tensor pullback")
  let bad : List (DiffGraph Int) := [
    repeated,
    packHg 2 [0] [1] [(.copy 2, [0], [1,1])],
    packHg 2 [0] [0,1] [(.copy 1, [0], [1])],
    packHg 2 [0,0] [0] [],
    packHg 2 [0] [1] [],
    packHg 2 [0] [2] [],
    packHg 1 [] [] [(.scale 3, [0], [0])],
    { add with hs := { add.hs with lengths := #[1] } }]
  for g in bad do
    if (parallelSsa g).isSome || (compileOptic C g).isSome then
      throw (IO.userError s!"accepted invalid graph {repr g}")
  for op in [DiffHgOp.matVec 1 2 #[3], .scale 7, .copy 2] do
    let g : DiffGraph Int := { add with x := #[op] }
    if (compileOptic C g).isSome || (evalSsaSeq (runGateSsa C) g #[2,3]).isSome then
      throw (IO.userError "accepted malformed payload or arity")
  unless (evalHg C add #[1]).isNone && (evalSsaMimd (runGateSsa C) 0 add #[1,2]).isNone do
    throw (IO.userError "accepted invalid input size or tile")

def main : IO Unit := do
  checkBoundaries
  checkWave64
  for m in [:13] do
    for n in [:17] do
      unless ffComp (ffTranspose m n) (ffTranspose n m) = some (ffId (m*n)) do
        throw (IO.userError "rectangular transpose")
  let q := ffCoequalizer ⟨#[4,3,3,1], 6⟩ ⟨#[3,2,4,1], 6⟩
  unless q = some ⟨#[0,1,2,2,2,3], 4⟩ do
    throw (IO.userError "connected components")
  let l : CsrOpenHypergraph Nat Unit := hgId #[4, 5]
  unless (hgComp l (hgId #[5, 4])).isNone do
    throw (IO.userError "inconsistent boundary labels")
  let stream ← IO.getStdin
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    match runLine line with
    | .ok j => IO.println j.compress
    | .error msg => throw (IO.userError msg)
