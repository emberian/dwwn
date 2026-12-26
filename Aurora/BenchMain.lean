import Aurora.Exec.InCircuitJoinSplit
import Aurora.Exec.JaggedOpening

/-! Standalone scaling benchmark. Normal mode reports monotonic elapsed times.
In PMU mode tools/scalable_whir_bench.py gates perf around each operation.
Proof serialization, tamper checks and input generation stay outside the gates.
-/

set_option autoImplicit false

open Aurora.Prelude Aurora.Exec Aurora.Exec.FieldsSoA Aurora.Exec.Scaled

namespace WhirBench

-- SplitMix64's output permutation, with independent counter ranges for
-- the table and the point. Every field element uses all three limbs.
private def scramble (x : UInt64) : UInt64 :=
  let x := (x + 1) * 0x9e3779b97f4a7c15
  let x := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let x := (x ^^^ (x >>> 27)) * 0x94d049bb133111eb
  x ^^^ (x >>> 31)

private def wordAt (i : Nat) : W :=
  let j := 3 * UInt64.ofNat i
  ⟨scramble j, scramble (j + 1), scramble (j + 2)⟩

private def barrier (line : String) : IO Unit := do
  IO.println line
  (← IO.getStdout).flush
  unless (← (← IO.getStdin).getLine).trimAscii == "go".toSlice do
    throw (IO.userError s!"PMU driver disconnected at {line}")

/-- Fetch the input from an IO reference for each repetition so the compiler
cannot hoist pure verification out of the loop. Each result is consumed before
the timer stops. Failed verification aborts the run. -/
@[noinline] private def measure {α β : Type} (pmu : Bool) (name : String)
    (input : α) (op : α → β) (reps : Nat := 1)
    (accept : β → Bool := fun _ => true) : IO β := do
  let src ← IO.mkRef input
  let dst ← IO.mkRef (none : Option β)
  if pmu then barrier s!"READY {name}"
  let start ← IO.monoNanosNow
  for _ in [:reps] do
    let y := op (← src.get)
    unless accept y do throw (IO.userError s!"{name} rejected a valid proof")
    dst.set (some y)
  let stop ← IO.monoNanosNow
  if pmu then barrier s!"DONE {name} 0 true"
  else IO.println s!"  {name} {(stop - start) / 1000} µs"
  let some out ← dst.get | throw (IO.userError "Expected at least one repetition")
  return out

private def flipWord (v : W) : W := gf192AddExec v gf192One
private def flipRoot (h : Digest384) : Digest384 := { h with w5 := h.w5 ^^^ 1 }

private def badMessage (s : Scaled384.Stage) : Scaled384.Stage :=
  { s with messages := s.messages.modifyHead (fun (a,b) => (flipWord a,b)) }

private def badRow (s : Scaled384.Stage) : Scaled384.Stage :=
  let rows := s.opening.rows.modifyHead fun r =>
    r.modifyHead fun xs => xs.modifyHead flipWord
  { s with opening := { s.opening with rows } }

private def badPath (s : Scaled384.Stage) : Scaled384.Stage :=
  let path := s.opening.path
  let aux := path.auxHashes
  -- A completely opened tree may have no frontier, so add an excess hash.
  let auxHashes := if aux.isEmpty then #[s.root] else aux.modify 0 flipRoot
  { s with opening := { s.opening with path := { path with auxHashes } } }

private def reject (label : String) (accepted : Bool) : IO Unit := do
  if accepted then throw (IO.userError s!"Accepted a modified {label}")

private def checkStages (label : String) (stages : List Scaled384.Stage)
    (check : List Scaled384.Stage → Bool) : IO Unit := do
  reject s!"{label} truncated transcript" (check stages.dropLast)
  reject s!"{label} sumcheck" (check (stages.modifyHead badMessage))
  reject s!"{label} opening" (check (stages.modifyHead badRow))
  reject s!"{label} frontier" (check (stages.modifyHead badPath))
  reject s!"{label} terminal value" (check (stages.modify (stages.length - 1)
    (fun s => { s with ood := flipWord s.ood })))

private def checkTampering (m q : Nat) (pt : Array W) (v : W)
    (gr lr : Digest384) (g : ScalableWhirProof) (l : LiftWhirProof) : IO Unit := do
  let vg := verifyGentleWhirScaled m q
  let vl := verifyLiftWhirOnline8 m q
  let other := pt.modify 0 flipWord
  -- Also change the mirrored fields to exercise transcript binding beyond
  -- the shallow equality checks on public inputs.
  reject "Gentle root" (vg (flipRoot gr) pt v { g with root := flipRoot gr })
  reject "Gentle claim" (vg gr pt (flipWord v) { g with value := flipWord v })
  reject "Gentle point" (vg gr other v g)
  checkStages "Gentle" g.stages (fun ss => vg gr pt v { g with stages := ss })
  reject "Lift root" (vl (flipRoot lr) pt v l)
  reject "Lift claim" (vl lr pt (flipWord v) { l with value := flipWord v })
  reject "Lift point" (vl lr other v l)
  reject "Lift evaluations" (vl lr pt v { l with values := l.values.modifyHead flipWord })
  reject "Lift DEEP vector" (vl lr pt v { l with deep := l.deep.modifyHead flipWord })
  checkStages "Lift" l.stages (fun ss => vl lr pt v { l with stages := ss })

-- Compare the FFT's single-coordinate lookup against the separate extension
-- field recurrence at both endpoints and across the expansion boundary.
private def checkDomain (m : Nat) : IO Unit := do
  let mut n := m
  let mut rate := 2
  for _ in [:m] do
    n := remain n
    let size := 2^(n+rate)
    for i in [0, 1, 2^n - 1, 2^n, size / 3, size - 1] do
      unless Scaled384.cosetPoint n rate i == deepPoint n ⟨UInt64.ofNat (size+i),0,0⟩ do
        throw (IO.userError s!"LCH coordinate mismatch n={n} rate={rate} i={i}")
    if n == 0 then break
    rate := grow rate

private def bench (pmu : Bool) (m q reps : Nat) : IO Unit := do
  unless pmu do IO.println s!"m={m} N={2^m} q={q}"
  let table := tabulate (2^m) wordAt
  let pt := Array.ofFn fun i : Fin m => wordAt (2^20 + i.val)
  let v := mle pt.toList (soa3Get table)
  checkDomain m
  checkDomain (m-3)
  let (initial, gr) ← measure pmu "commit-gentle" table fun t =>
    let p := commitGentleWhirScaled m t
    (p, p.root)
  let g ← measure pmu "prove-gentle" initial (fun c => proveGentleWhirOnline m q c pt)
  let _ ← measure pmu "verify-gentle" g (verifyGentleWhirScaled m q gr pt v) reps id
  let (lifted, lr) ← measure pmu "commit-lift" table fun t =>
    let p := preLiftWhirOffline8 m t
    (p, p.root)
  let l ← measure pmu "prove-lift" lifted (fun c => proveLiftWhirOnline8 m q c pt)
  let _ ← measure pmu "verify-lift" l (verifyLiftWhirOnline8 m q lr pt v) reps id
  let full ← measure pmu "prove-full" table (fun t => proveGentleWhirScaled m q t pt)
  let bytes := g.bytes
  unless full.bytes == bytes do throw (IO.userError "Full and cached Gentle transcripts differ")
  checkTampering m q pt v gr lr g l
  if m == 10 then
    unless JaggedOpening.jaggedOpeningSelfCheck m q table pt v gr lr g l do
      throw (IO.userError "Packed jagged opening checks failed")
    unless pmu do IO.println "  Packed jagged claim verified with both openings."
  if pmu then IO.println s!"RESULT {bytes.size} {l.bytes.size} true"
  else
    IO.println s!"  GentleWHIR {bytes.size} bytes, LiftWHIR {l.bytes.size} bytes"
    IO.println "  Both proofs accepted. Tamper and domain checks passed."

private def options : List String → Option (Bool × List Nat × Nat × Nat)
  | [] => some (false, [10,12,14,16], defaultQueries128b, 1)
  | ["--m", m] => do return (false, [← m.toNat?], defaultQueries128b, 1)
  | ["--queries", q] => do return (false, [10,12,14,16], ← q.toNat?, 1)
  | ["--m", m, "--queries", q] | ["--queries", q, "--m", m] =>
    do return (false, [← m.toNat?], ← q.toNat?, 1)
  | ["--pmu", m, q, reps] => do return (true, [← m.toNat?], ← q.toNat?, ← reps.toNat?)
  | _ => none

/-- Exercise the typed statement end to end. The deterministic fixture and
salt belong to the benchmark only. No transaction precheck is invoked. -/
private def joinSplitBench (d : Nat) : IO UInt32 := do
  let some (h,o) := InCircuitJoinSplit.sample d
    | throw (IO.userError "JoinSplit fixture unavailable")
  let s := InCircuitJoinSplit.fullJoinSplitStatement d h
  let w : Circuit384.CircuitDynamicWitness := ⟨o.wires h,⟨1,2,3,4,5,6⟩⟩
  IO.println s!"JoinSplit depth {d}, {s.queries} queries, {s.circuit.rows.length} rows, {w.privWires.size} wires, {s.streamLength} statement words"
  unless s.admitted && w.privWires.size == s.numWires do
    throw (IO.userError "Invalid JoinSplit circuit dimensions")
  (← IO.getStdout).flush
  let some raw ← measure false "proveCircuitBytes384" (s,w)
      (fun (stmt,wit) => Circuit384.proveCircuitBytes384 stmt wit)
    | throw (IO.userError "JoinSplit prover rejected the fixture")
  IO.println s!"  {raw.size} proof bytes"
  (← IO.getStdout).flush
  discard <| measure false "verifyCircuitBytes384" (s,raw)
    (fun (stmt,bs) => Circuit384.verifyCircuitBytes384 stmt bs) 1 id
  reject "JoinSplit proof" (Circuit384.verifyCircuitBytes384 s (raw.push 0))
  IO.println "Verified JoinSplit and rejected trailing bytes."
  return 0

private def usage : IO Unit := do
  IO.println "       aurora-bench --joinsplit 1..16"
  IO.println "Usage: aurora-bench [--m 10..18] [--queries 1..65536]"
  IO.println "Defaults to m=10,12,14,16 and 256 queries per stage, capped at the row count."
  IO.println "For Linux PMU measurements run python3 tools/scalable_whir_bench.py."

def run (args : List String) : IO UInt32 := do
  if let ["--joinsplit", n] := args then
    let some d := n.toNat? | usage; return 2
    unless 0 < d && d ≤ 16 do
      usage
      return 2
    return ← joinSplitBench d
  if args == ["--help"] then
    usage
    return 0
  let some (pmu, ms, q, reps) := options args | do
    usage
    return 2
  unless ms.all (fun m => 10 ≤ m && m ≤ 18) && 0 < q && q ≤ 65536 && 0 < reps do
    usage
    return 2
  unless Aurora.Proof.JaggedPcsReduction.jaggedSelfCheck do
    throw (IO.userError "Jagged layout and sumcheck checks failed")
  unless pmu do IO.println "Jagged layout and sumcheck checks passed."
  for m in ms do bench pmu m q reps
  return 0

end WhirBench

def main (args : List String) : IO UInt32 := do
  try WhirBench.run args
  catch e =>
    IO.eprintln s!"FAIL {e}"
    return 1
