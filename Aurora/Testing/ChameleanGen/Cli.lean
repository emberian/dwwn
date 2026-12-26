module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Testing.ChameleanGen.DiffoDriver
public import Aurora.Testing.ChameleanGen.Wave3

public section

namespace Aurora.Testing.ChameleanGen

/-! ## 10. Report Serialization & CLI Entry Point (`aurora-pbt`) -/

/-- Test the actual generator independently of the requested suite seed.
The output must contain each coordinate once and consume exactly n-1 draws. -/
private def shuffleCovers (n expected : Nat) : Bool :=
  let coords := List.range n
  let draws := (List.range 128).map fun seed =>
    let r : Rng := ⟨UInt64.ofNat seed⟩
    let (ys, next) := r.shuffle coords
    let want := (List.range (n - 1)).foldl (fun s _ => s.nextU64.2) r
    (ys, next == want)
  (draws.all fun (ys, ok) => ok && ys.length == n && coords.all ys.contains) &&
    (draws.map Prod.fst).eraseDups.length == expected

private def propResultToJson (p : PropertyResult) : JsonVal :=
  .jObj [
    ("name", .jStr p.name),
    ("targetDecl", .jStr p.targetDecl),
    ("samples", .jInt (Int.ofNat p.samples)),
    ("attempted", .jInt (Int.ofNat p.attempted)),
    ("passed", .jInt (Int.ofNat p.passed)),
    ("discards", .jInt (Int.ofNat p.discards)),
    ("discardRatePct", .jInt (if p.attempted == 0 then 0 else Int.ofNat ((p.discards * 100) / p.attempted))),
    ("ok", .jBool p.ok),
    ("durationUs", .jInt (Int.ofNat p.durationUs)),
    ("counterexample", match p.counterexample with | none => .jNull | some s => .jStr s)
  ]

private def plantedResultToJson (p : PlantedResult) : JsonVal :=
  .jObj [
    ("id", .jStr p.id),
    ("conjecture", .jStr p.conjecture),
    ("refuted", .jBool p.refuted),
    ("samplesToRefute", .jInt (Int.ofNat p.samplesToRefute)),
    ("shrinkSteps", .jInt (Int.ofNat p.shrinkSteps)),
    ("durationUs", .jInt (Int.ofNat p.durationUs)),
    ("minimalCounterexample", .jStr p.minimalCounterex)
  ]

private structure CliOpts where
  samples     : Nat := 1000
  seed        : UInt64 := 0x517cc1b727220a95
  jsonOut     : Option String := none
  diffoDriver : Bool := false
  osVectors   : Bool := false

private def parseCliArgs : List String → CliOpts → Except String CliOpts
  | [], opts =>
    if opts.samples == 0 && !opts.diffoDriver && !opts.osVectors then
      .error "--samples must be positive in suite mode"
    else .ok opts
  | "--os-vectors" :: rest, opts => parseCliArgs rest { opts with osVectors := true }
  | "--diffo-driver" :: rest, opts => parseCliArgs rest { opts with diffoDriver := true }
  | "--samples" :: nStr :: rest, opts =>
    match parseNatArg nStr with
    | some n => parseCliArgs rest { opts with samples := n }
    | none => .error s!"invalid --samples value: {nStr}"
  | "--seed" :: sStr :: rest, opts =>
    match parseNatArg sStr with
    | some n => parseCliArgs rest { opts with seed := UInt64.ofNat n }
    | none => .error s!"invalid --seed value: {sStr}"
  | "--json" :: path :: rest, opts => parseCliArgs rest { opts with jsonOut := some path }
  | flag :: _, _ => .error s!"unknown argument: {flag}"

def main (args : List String) : IO UInt32 := do
  match parseCliArgs args {} with
  | .error msg =>
    IO.eprintln s!"aurora-pbt error: {msg}"
    IO.eprintln "usage: aurora-pbt [--samples N] [--seed S] [--json PATH] [--diffo-driver | --os-vectors]"
    pure 2
  | .ok opts =>
    if opts.diffoDriver then
      runDiffoDriver
    else if opts.osVectors then
      Wave3.vectors opts.samples opts.seed
    else
      let tStart ← IO.monoNanosNow
      let shuffleOk := shuffleCovers 0 1 && shuffleCovers 1 1 &&
        shuffleCovers 2 2 && shuffleCovers 3 6 && shuffleCovers 4 24
      let r0 : Rng := { state := opts.seed }
      let (basic, planted, next) ← runSuite opts.samples r0
      let wave3 ← Wave3.properties opts.samples next
      let tEnd ← IO.monoNanosNow
      let totalUs := (tEnd - tStart) / 1000
      let props := basic ++ wave3
      let allPropsOk := props.all (·.ok)
      let allPlantedKilled := planted.all (fun f => f.refuted)
      let allOk := shuffleOk && allPropsOk && allPlantedKilled
      IO.println s!"=== Aurora Constrained Inductive-Relation PBT (aurora-pbt, seed={opts.seed.toNat}, samples={opts.samples}) ==="
      if shuffleOk then
        IO.println "Fisher–Yates coverage for lengths 2–4 reached 2/2, 6/6 and 24/24 permutations"
      else
        IO.eprintln "Fisher–Yates permutation or draw-count check failed"
      for p in props do
        let tag := if p.ok then "PASS" else "FAIL"
        IO.println s!"  [{tag}] {p.name} ({p.passed}/{p.samples}, discards={p.discards}, {p.durationUs} us)"
      IO.println "--- Planted False Conjecture Kill & Shrink Checks ---"
      for f in planted do
        let tag := if f.refuted then "KILLED" else "MISSED"
        IO.println s!"  [{tag}] {f.id} (tries={f.samplesToRefute}, shrinks={f.shrinkSteps}, {f.durationUs} us) -> {f.minimalCounterex}"
      IO.println s!"Total wall time: {totalUs} us | Status: {if allOk then "ALL_GREEN" else "FAILED"}"
      match opts.jsonOut with
      | none => pure ()
      | some outPath =>
        let fp : System.FilePath := System.FilePath.mk outPath
        match fp.parent with
        | some dir => IO.FS.createDirAll dir
        | none => pure ()
        let reportJson : JsonVal := .jObj [
          ("tool", .jStr "aurora-pbt"),
          ("leanVersion", .jStr "4.37.1"),
          ("seed", .jStr (toString opts.seed.toNat)),
          ("samplesPerProperty", .jInt (Int.ofNat opts.samples)),
          ("totalSamples", .jInt (Int.ofNat (props.foldl (fun acc p => acc + p.attempted) 0))),
          ("totalDiscards", .jInt (Int.ofNat (props.foldl (fun acc p => acc + p.discards) 0))),
          ("totalDurationUs", .jInt (Int.ofNat totalUs)),
          ("shuffleCoverage", .jBool shuffleOk),
          ("allPropertiesPassed", .jBool allPropsOk),
          ("allPlantedRefuted", .jBool allPlantedKilled),
          ("ok", .jBool allOk),
          ("properties", .jArr (props.map propResultToJson)),
          ("plantedConjectures", .jArr (planted.map plantedResultToJson))
        ]
        IO.FS.writeFile fp (reportJson.render ++ "\n")
      pure (if allOk then 0 else 1)

end Aurora.Testing.ChameleanGen

end
