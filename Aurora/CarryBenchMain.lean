import Aurora.TreeCli
import Aurora.Proof.VirtualSpartanMosaic
import Aurora.Exec.FieldsSoA.GF384Tower
import Aurora.Exec.FieldsSoA.GF256Tower

/-!
Native timings and independent product counts for the two progression kernels.
A separate invocation replays each case with one marker per ring multiplication.
The parent counts the markers over a pipe. Timings use the unmodified models.
-/

set_option autoImplicit false

namespace CarryBench

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Proof.TensorCarryKeyWeight

private abbrev k := 18
private abbrev off := 137
private abbrev base := 509
private abbrev strideX := 3
private abbrev strideY := 5

-- SplitMix64 permutation on disjoint counter ranges for the two points.
private def limb (i : Nat) : UInt64 :=
  let x := (UInt64.ofNat i + 1) * 0x9e3779b97f4a7c15
  let x := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let x := (x ^^^ (x >>> 27)) * 0x94d049bb133111eb
  x ^^^ (x >>> 31)

private def word (i : Nat) : GF192Word :=
  ⟨limb (3*i), limb (3*i+1), limb (3*i+2)⟩

private def wide (i : Nat) : GF384 := ⟨word (2*i), word (2*i+1)⟩

private def point {R : Type} (gen : Nat → R) (i : Nat) : Vector R k :=
  Vector.ofFn fun j => gen (i + j.val)

private def marked {R : Type} (C : CommRingModel R) (tag : String) : CommRingModel R :=
  withNativeOps C C.add (fun a b => dbgTrace tag (fun _ => C.mul a b)) rfl rfl

private def traceCase {R : Type} [DecidableEq R] (C : CommRingModel R)
    (gen : Nat → R) (count : Nat) (mono : Bool) : IO Unit := do
  let x := point gen 0
  let y := point gen k
  let a := progressionMLE (marked C "R") x.get y.get off base count strideX strideY mono
  let b := evalStridedCarryFast (marked C "F") x.get y.get off base count strideX strideY mono
  unless a = b do throw (IO.userError "Instrumented results differ")

private def products (field : String) (count : Nat) (mode : String) : IO (Nat × Nat) := do
  let child ← IO.Process.spawn {
    cmd := (← IO.appPath).toString
    args := #["--trace", field, toString count, mode]
    stderr := .piped
  }
  let mut refCount := 0
  let mut fastCount := 0
  let mut invalid := false
  repeat
    let bytes ← child.stderr.read 65536
    if bytes.isEmpty then break
    for c in bytes do
      match c with
      | 82 => refCount := refCount + 1
      | 70 => fastCount := fastCount + 1
      | 10 => pure ()
      | _ => invalid := true
  let code ← child.wait
  if invalid || code != 0 then
    throw (IO.userError s!"Product trace failed for {field} {count} {mode} ({code})")
  unless refCount == (2*k + 1) * count && fastCount == 8*k*(strideX+1)*(strideY+1) do
    throw (IO.userError s!"Unexpected product counts {refCount}, {fastCount}")
  return (refCount, fastCount)

-- Fetch the count through IO and store the result before stopping the clock.
-- This also prevents lifting repeated calls with identical inputs out of a loop.
@[noinline] private def measure {R : Type} (count : Nat) (op : Nat → R) : IO (R × Nat) := do
  let src ← IO.mkRef count
  let dst ← IO.mkRef (none : Option R)
  let start ← IO.monoNanosNow
  dst.set (some (op (← src.get)))
  let stop ← IO.monoNanosNow
  let some result ← dst.get | throw (IO.userError "Missing benchmark result")
  return (result, stop - start)

private def bench {R : Type} [DecidableEq R] (field : String) (C : CommRingModel R)
    (gen : Nat → R) (reps : Nat) : IO Unit := do
  let x := point gen 0
  let y := point gen k
  for mono in [false, true] do
    let mode := if mono then "mono-eq" else "eq-eq"
    for count in [4096, 4184, 65536] do
      let (r, f) ← products field count mode
      for i in [:reps] do
        let (a, t) ← measure count fun n =>
          progressionMLE C x.get y.get off base n strideX strideY mono
        let (b, u) ← measure count fun n =>
          evalStridedCarryFast C x.get y.get off base n strideX strideY mono
        unless a = b do throw (IO.userError s!"Mismatch for {field} {mode} {count}")
        IO.println s!"{field},{mode},{count},{i+1},{r},{f},{t},{u}"
        (← IO.getStdout).flush

-- Integer arithmetic catches accidental cancellation in characteristic two.
-- Include counts larger than a period and offsets larger than the bit width.
private def checkSmall : IO Unit := do
  let C := Aurora.Proof.MBP.intRingModel
  let strides := [1, 2, 3, 4, 5, 8, 16, 32]
  for sx in strides do
    for sy in strides do
      for mono in [false, true] do
        for (width, n) in [(0, 9), (3, 0), (3, 1), (3, 7), (3, 8), (3, 21)] do
          let x := fun i : Fin width => Int.ofNat i.val + 2
          let y := fun i : Fin width => -3 - Int.ofNat i.val
          let a := progressionMLE C x y 53 31 n sx sy mono
          let b := evalStridedCarryFast C x y 53 31 n sx sy mono
          unless a = b do
            throw (IO.userError s!"Mismatch k={width} n={n} strides={sx},{sy} mono={mono}")
  let lx := fun i : Fin 2 => Int.ofNat i.val + 3
  let ly := fun i : Fin 2 => -2 - Int.ofNat i.val
  let hx := fun i : Fin 3 => 4 - Int.ofNat i.val
  let hy := fun i : Fin 3 => -7 + Int.ofNat i.val
  let lanes : List (TupleLane Int 2) :=
    [⟨bits 2 1,bits 2 3,2⟩, ⟨bits 2 0,bits 2 2,-7⟩, ⟨bits 2 1,bits 2 3,3⟩]
  for mono in [false,true] do
    let direct := tupleRunMLE C mono lx ly hx hy 23 11 21 3 5 lanes
    unless evalTupleRun C mono lx ly hx hy 23 11 21 3 5 lanes = direct do
      throw (IO.userError "Tuple contraction mismatch")
    let prog := stridedCarryMbp C 3 23 11 21 3 5 mono
    let v := evalStridedCarryFast C hx hy 23 11 21 3 5 mono
    unless Aurora.Proof.MBP.evalMleFast2 C prog hx hy = v do
      throw (IO.userError "Scheduled MBP mismatch")
  let p := fun i : Fin 7 =>
    (⟨limb i.val, limb (i.val+7), limb (i.val+14), limb (i.val+21)⟩ : GF256Word)
  let q := fun i => gf256AddExec (p i) gf256One
  let a := progressionMLE gf256RingModel p q 13 17 289 strideX strideY
  let b := evalStridedCarryFast gf256RingModel p q 13 17 289 strideX strideY
  unless a = b do throw (IO.userError "GF256 mismatch")


open Aurora.Proof Aurora.Proof.MosaicHolography Aurora.Proof.VirtualSpartanMosaic
open Aurora.Exec

/-- Distinct source slots, non-Boolean coordinates, wrapping offsets, both
matrix semantics and mutations on either side of the opening boundary. -/
private def checkRootLayout {L : MosaicSubcubeLayout}
    (d : VirtualDerivedSegment GF192Word L 2) : IO Unit := do
  let tables : Tables GF192Word := fun i _ x => word (30 + 4*i + MBP.toNatBits x)
  let salts := Scaled384.deriveSaltSource ⟨1,2,3,4,5,6⟩
  let G := packMosaicTable gf192RingModel L tables
  let root := commitMosaic384 G (salts 0)
  let α := fun i : Fin 2 => word (100 + i.val)
  for mono in [true,false] do
    let p : RootStatement L 2 := ⟨d, 7, 2, 3, 3, 5, mono, α, gf192Zero⟩
    let v := MBP.mle gf192RingModel (derived gf192RingModel d tables p.router) α
    let s := { p with value := v }
    let raw := proveRootMosaic384 s tables salts
    let check := verifyRootMosaicDecider384 (L := L) (k := 2)
    unless check raw root s do throw (IO.userError "Honest virtual opening rejected")
    let change := fun i => raw.set! i (raw[i]! ^^^ 1)
    let changed := d.sources.map fun src => { src with coeff := gf192AddExec src.coeff gf192One }
    for (label, result) in [
        ("root", check raw { root with w5 := root.w5 ^^^ 1 } s),
        ("point", check raw root { s with α := fun _ => gf192Zero }),
        ("claim", check raw root { s with value := gf192AddExec v gf192One }),
        ("key", check raw root { s with segment := { d with vk := ⟨1,2,3,5⟩ } }),
        ("stride", check raw root { s with strideX := 1 }),
        ("count high limb", check raw root { s with count := s.count + 2^64 }),
        ("weight mode", check raw root { s with mono := !mono }),
        ("coefficient", check raw root { s with segment := { d with sources := changed } }),
        ("last byte", check (change (raw.size-1)) root s),
        ("message", check (change 0) root s),
        ("split", check (change (2*48)) root s),
        ("terminal", check (change ((s.receiver.N-1)*48)) root s),
        ("opening", check (change (s.receiver.N*48)) root s),
        ("trailing word", check (raw ++ ByteArray.mk #[0,0,0,0,0,0,0,0]) root s),
        ("unaligned", check (raw.extract 0 (raw.size-1)) root s),
        ("empty", check ByteArray.empty root s)] do
      if result then throw (IO.userError s!"Root accepted altered {label}")
    IO.println s!"Root width={L.ambientVars} mono={mono}, {raw.size} bytes accepted, 16 mutations rejected"

private def checkRoot : IO Unit := do
  let L : MosaicSubcubeLayout := ⟨3, #[⟨2, #[false]⟩, ⟨2, #[true]⟩]⟩
  let d : VirtualDerivedSegment GF192Word L 2 :=
    ⟨⟨1,2,3,4⟩, by decide, [⟨⟨0, by decide⟩, rfl, gf192One⟩, ⟨⟨1, by decide⟩, rfl, word 89⟩]⟩
  checkRootLayout d
  let A : MosaicSubcubeLayout := ⟨6, #[⟨2, #[false,false,false,false]⟩,
    ⟨2, #[true,false,false,false]⟩, ⟨5, #[true]⟩]⟩
  let other : VirtualDerivedSegment GF192Word A 2 :=
    ⟨⟨1,2,3,4⟩, by decide, [⟨⟨0, by decide⟩, rfl, gf192One⟩, ⟨⟨1, by decide⟩, rfl, word 89⟩]⟩
  checkRootLayout other

section TreeTiming

open Aurora.Proof.ArbitraryVkTreePcd Aurora.TreeCli

/- Run each format in its own process for peak RSS measurements. The
timers include serialization, decoding and every leaf visit. -/
set_option compiler.extract_closed false in
@[noinline] private def treeTiming {P : Type} [LeafFormat P]
    (codec : TreeWire.Codec P) (send : SourceTree.Input 1 → P)
    (profile mode : String) (reps : Nat) : IO Unit := do
  let keys := if profile == "repeat" then "cold:1,cold:2,cold:3,cold:4,cold:5"
    else "cold:1,diagonal:2,hot:3,upper:4,cold:5"
  let some orders := parse keys | throw (IO.userError "Bad schedule")
  let seeds := (List.range orders.length).map fun i =>
    (⟨i.toUInt64,3,5,7,11,13⟩ : Digest384)
  let inputs ← IO.mkRef (orders,seeds)
  let reg := registry
  let keyBytes := (wordsLE (reg.gears.flatMap fun g => g.key.words)).length
  IO.println "profile,mode,run,public_B,leaves_B,framing_B,root_B,total_B,key_material_B,openings,merges,root_rounds,charge,prove_ns,verify_ns"
  for i in [:reps] do
    let t0 ← IO.monoNanosNow
    let (plan,salts) ← inputs.get
    let some src := source plan salts | throw (IO.userError "Invalid source")
    let pub := statement plan src
    let t := src.mapRaw send
    let proof := Shared.proveTree reg t
    let bytes := TreeWire.encode codec t proof
    let t1 ← IO.monoNanosNow
    let some expected := publicTree pub | throw (IO.userError "Public decode failed")
    let some (decoded,receipt) := TreeWire.decode codec expected bytes
      | throw (IO.userError "Receipt decode failed")
    let some z := Shared.decideRoot reg decoded receipt | throw (IO.userError "Root rejected")
    let t2 ← IO.monoNanosNow
    unless z.front.inputs == src.span && z.front.acc.ramBoundary == [⟨0,100,80⟩] &&
        z.front.pending.isEmpty && z.rest.isEmpty do throw (IO.userError "Wrong public outcome")
    let root := (TreeWire.rootBytes receipt).size
    let framing := (1 + decoded.leaves.length)*8
    let leaves := bytes.size - (root + framing)
    let opens := (decoded.leaves.map fun l =>
      1 + if mode == "compact" then 0 else (Spartan.portWords l.ports).length).sum
    IO.println s!"{profile},{mode},{i+1},{pub.size},{leaves},{framing},{root},{bytes.size},{keyBytes},{opens},{z.events.length},{receipt.rounds.length},{z.front.acc.rbrNum},{t1-t0},{t2-t1}"

end TreeTiming

open Aurora.Proof.ArbitraryVkTreePcd in
def run (args : List String) : IO Unit := do
  if let ["--tree", profile, mode, count] := args then
    let some n := count.toNat? | throw (IO.userError "Expected a run count")
    unless n > 0 && (profile == "repeat" || profile == "mixed") do
      throw (IO.userError "Expected repeat or mixed and a positive run count")
    match mode with
    | "compact" => treeTiming TreeWire.compact SourceTree.single profile mode n
    | "per-word" => treeTiming TreeWire.perWord SourceTree.perWord profile mode n
    | _ => throw (IO.userError "Expected compact or per-word")
    return
  if let ["--trace", field, n, mode] := args then
    let some count := n.toNat? | throw (IO.userError "Expected a count")
    match field with
    | "GF192Word" => traceCase gf192RingModel word count (mode == "mono-eq")
    | "GF384" => traceCase gf384RingModel wide count (mode == "mono-eq")
    | _ => throw (IO.userError "Unknown field")
  else
    checkSmall
    if args == ["--check"] then
      checkRoot
      IO.println "Stride, width, wraparound and GF256 checks passed"
      return
    unless args.isEmpty || args == ["--once"] do
      throw (IO.userError "Usage: aurora-carry-bench [--once|--check|--tree repeat|mixed compact|per-word RUNS]")
    let reps := if args.isEmpty then 3 else 1
    IO.println "field,mode,count,sample,reference_mul,fast_mul,reference_ns,fast_ns"
    bench "GF192Word" gf192RingModel word reps
    bench "GF384" gf384RingModel wide reps

end CarryBench

def main (args : List String) : IO Unit := CarryBench.run args
