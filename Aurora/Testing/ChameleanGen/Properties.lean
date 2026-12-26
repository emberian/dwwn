module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Testing.ChameleanGen.Generators
public import Aurora.Proof.MbpScratchRefinement
public import Aurora.Proof.FoldCore

public section

namespace Aurora.Testing.ChameleanGen

open Aurora.Core
open Aurora.Core.Umem
open Aurora.Core.Syntax
open Aurora.Meta.Stage
open Aurora.Proof.MBP
open Aul4
open Aurora.Proof.FoldCore

private def genFIPGrade : Gen FIPGrade := fun r =>
  let (k, r1) := r.nextNat 6
  let g :=
    match k with
    | 0 => FIPGrade.zero
    | 1 => FIPGrade.uniq
    | 2 => FIPGrade.lin
    | 3 => FIPGrade.linExact
    | 4 => FIPGrade.omega
    | _ => FIPGrade.bot
  (g, r1)

private def fipGradeStr : FIPGrade → String
  | .zero     => ".zero"
  | .uniq     => ".uniq"
  | .lin      => ".lin"
  | .linExact => ".linExact"
  | .omega    => ".omega"
  | .bot      => ".bot"

/-- Acyclic shrink candidates on `FIPGrade` (rank: `zero < uniq < omega < lin < linExact < bot`)
so every associativity counterexample shrinks canonically to `(.omega, .uniq, .omega)`. -/
private def shrinkFIPGrade : FIPGrade → List FIPGrade
  | .zero     => []
  | .uniq     => [.zero]
  | .omega    => [.zero, .uniq]
  | .lin      => [.zero, .uniq, .omega]
  | .linExact => [.zero, .uniq, .omega, .lin]
  | .bot      => [.zero, .uniq, .omega, .lin, .linExact]

private def shrinkIntTowardZero (x : Int) : List Int :=
  if x == 0 then []
  else if x > 0 then
    let half := x / 2
    if half == x - 1 then [0, x - 1] else [0, half, x - 1]
  else
    let pos := -x
    let half := pos / 2
    if half == pos - 1 then [0, pos, x + 1] else [0, pos, -half, x + 1]

/-! ## 8. Property Suite Runner & 3 Planted-Conjecture Kill + Shrink Checks -/

structure PropertyResult where
  name          : String
  targetDecl    : String
  samples       : Nat
  passed        : Nat
  discards      : Nat
  ok            : Bool
  durationUs    : Nat
  counterexample : Option String
  deriving Repr

/-- The loop stops early only on a failed case. That last attempt is
neither a pass nor a discard. -/
def PropertyResult.attempted (p : PropertyResult) : Nat :=
  let counted := p.passed + p.discards
  if counted < p.samples then counted + 1 else counted

structure PlantedResult where
  id                : String
  conjecture        : String
  refuted           : Bool
  samplesToRefute   : Nat
  shrinkSteps       : Nat
  durationUs        : Nat
  minimalCounterex  : String
  deriving Repr

def runLoop (n : Nat) (r0 : Rng) (step : Rng → Bool × Bool × Option String × Rng) :
    Nat × Nat × Bool × Option String × Rng :=
  let rec go (rem passed discards : Nat) (r : Rng) : Nat × Nat × Bool × Option String × Rng :=
    match rem with
    | 0 => (passed, discards, n != 0 && passed == n && discards == 0, none, r)
    | k + 1 =>
      let (isDiscard, ok, cex, r') := step r
      if isDiscard then
        go k passed (discards + 1) r'
      else if ok then
        go k (passed + 1) discards r'
      else
        (passed, discards, false, cex, r')
  go n 0 0 r0

/-- Positive Property 1: `SplitView` PCM laws + `pcmCore` idempotency (0% discard constrained generator). -/
private def propSplitViewPcm (samples : Nat) (rng : Rng) : IO (PropertyResult × Rng) := do
  let t0 ← IO.monoNanosNow
  let (passed, discards, ok, cex, rng') := runLoop samples rng fun r =>
    let ((v1, v2, vM), r1) := genSplitViewPair 2 r
    let ((a, b, c), r2) := genSplitViewTriple 2 r1
    let mergeOk := optViewEq (viewOp v1 v2) (some vM)
    let commOk  := optViewEq (viewOp v1 v2) (viewOp v2 v1)
    let assocL  := (viewOp a b).bind (fun ab => viewOp ab c)
    let assocR  := (viewOp b c).bind (fun bc => viewOp a bc)
    let assocOk := optViewEq assocL assocR
    let coreIdem := viewEq (pcmCore (pcmCore vM)) (pcmCore vM)
    let selfCore := optViewEq (viewOp vM (pcmCore vM)) (some vM)
    let allOk := mergeOk && commOk && assocOk && coreIdem && selfCore
    (false, allOk, if allOk then none else some "SplitView PCM law violated", r2)
  let t1 ← IO.monoNanosNow
  pure ({ name := "splitview_pcm_laws"
          targetDecl := "Aurora.Core.Umem.viewOp"
          samples := samples, passed := passed, discards := discards, ok := ok
          durationUs := (t1 - t0) / 1000, counterexample := cex }, rng')

open Aurora.Exec.FieldsSoA in
private def checkPackedMbp {n w : Nat} (M : MBP Int n w) (z : Fin n → Int) : Bool :=
  -- Spread the small test alphabet across all three limbs.
  let word := fun (x : Int) =>
    let t := UInt64.ofNat (x + 6).toNat
    (⟨t * 0x9e3779b97f4a7c15, t ^^^ 0xd1b54a32d192ed03, t * t + 1⟩ : GF192Word)
  let prog := M.mapEntries word
  let r := word ∘ z
  evalMbpGF192Fast prog r == evalMleFast gf192RingModel prog r

/-- Compare the binary entry point with exhaustive MLE, then exercise the
instrumented integer fold and the packed binary tower on the same schedule. -/
private def propMbpReadOnceMle (samples : Nat) (rng : Rng) : IO (PropertyResult × Rng) := do
  let t0 ← IO.monoNanosNow
  let (passed, discards, ok, cex, rng') := runLoop samples rng fun r =>
    let (wChoice, r1) := r.nextNat 3
    let w := wChoice + 1
    let ((M, rv, sv), r2) := genReadOnceMbp 2 w r1
    let z := packPairVec rv sv
    let fast := evalMleFast2 intRingModel M rv sv
    let exact := mle2 intRingModel (evalBool2 intRingModel M) rv sv
    let trace := evalMleMeasured intRingModel M z
    let failure :=
      if !vecNodupB (layersVars M.layers) then some "non-read-once schedule"
      else if fast != exact || trace.value != exact then some "MBP result differs from mle2"
      else if trace.layerMuls != M.layers.length * w * w || trace.allMuls != mleMulCount M ||
              trace.rowWrites != (M.layers.length + 1) * w then some "incorrect MBP operation counts"
      else if !checkPackedMbp M z then some "packed and array MBP disagree"
      else none
    (false, failure.isNone, failure, r2)
  let t1 ← IO.monoNanosNow
  pure ({ name := "mbp_readonce_mle_equiv"
          targetDecl := "Aurora.Proof.MBP.evalMleFast2"
          samples := samples, passed := passed, discards := discards, ok := ok
          durationUs := (t1 - t0) / 1000, counterexample := cex }, rng')

/-- Positive Property 3: `Aul4` hoisted two-stage `Sv39 × Sv39x4` TLB equals full 15-read walk on disjoint stores. -/
private def propHoistedTwoStageTlb (samples : Nat) (rng : Rng) : IO (PropertyResult × Rng) := do
  let t0 ← IO.monoNanosNow
  let (passed, discards, ok, cex, rng') := runLoop samples rng fun r =>
    let (tc, r1) := genTwoStageWalkArena true r
    let noFence := tc.ops.all (fun op => !op.isFence)
    let matched := twoStageOutcomesMatch tc true
    let allOk := noFence && matched
    (false, allOk, if allOk then none else some s!"Hoisted TLB mismatch on ops={repr tc.ops}", r1)
  let t1 ← IO.monoNanosNow
  pure ({ name := "aul4_hoisted_twostage_tlb_equiv"
          targetDecl := "Aul4.hoisted_twostage_tlb_sound"
          samples := samples, passed := passed, discards := discards, ok := ok
          durationUs := (t1 - t0) / 1000, counterexample := cex }, rng')

/-- Positive Property 4: `SealC` blinded product iff + `AffProg` Mode-`M_s` staging soundness. -/
private def propSealCAndStaging (samples : Nat) (rng : Rng) : IO (PropertyResult × Rng) := do
  let t0 ← IO.monoNanosNow
  let (passed, discards, ok, cex, rng') := runLoop samples rng fun r =>
    let (sc, r1) := genSealCTriple r
    let aHat := sc.a + sc.ra
    let bHat := sc.b + sc.rb
    let cHat := sc.c + sc.rc
    let rCross := sealCCrossMask intRingModel sc.a sc.b sc.ra sc.rb sc.rc
    let blindedEq := (aHat * bHat - cHat) == rCross
    let plainEq := (sc.a * sc.b) == sc.c
    let sealOk := blindedEq == plainEq
    let (prog, r2) := genAffProg 4 (by decide) 3 r1
    let (envArr, r3) := genIntArray 4 (-8) 8 r2
    let env : Nat → Int := fun i => if h : i < envArr.size then envArr[i] else 0
    let slab := stageAffProg intRingModel prog
    let stageOk := evalStagedSlab intRingModel env slab == evalAffProg intRingModel env prog
      && slab.spills.length == mulCount prog
    let allOk := sealOk && stageOk
    (false, allOk, if allOk then none else some "SealC or AffProg staging mismatch", r3)
  let t1 ← IO.monoNanosNow
  pure ({ name := "sealc_blinded_product_iff"
          targetDecl := "Aurora.Proof.FoldCore.sealC_blinded_product_iff"
          samples := samples, passed := passed, discards := discards, ok := ok
          durationUs := (t1 - t0) / 1000, counterexample := cex }, rng')

/-- Positive Property 5: `Gruen g1` unique reconstruction & exact sum `g(0) + g(1) = s`. -/
private def propGruenG1Unique (samples : Nat) (rng : Rng) : IO (PropertyResult × Rng) := do
  let t0 ← IO.monoNanosNow
  let (passed, discards, ok, cex, rng') := runLoop samples rng fun r =>
    let (g0, r1) := r.nextIntRange (-200) 200
    let (g1, r2) := r1.nextIntRange (-200) 200
    let (g2, r3) := r2.nextIntRange (-200) 200
    let (g3, r4) := r3.nextIntRange (-200) 200
    let s := evalCubic intRingModel g0 g1 g2 g3 0 + evalCubic intRingModel g0 g1 g2 g3 1
    let g1Rec := reconstructG1 intRingModel s g0 g2 g3
    let sumRec := evalCubic intRingModel g0 g1Rec g2 g3 0 + evalCubic intRingModel g0 g1Rec g2 g3 1
    let allOk := g1Rec == g1 && sumRec == s
    (false, allOk, if allOk then none else some s!"Gruen g1 mismatch: expected {g1}, got {g1Rec}", r4)
  let t1 ← IO.monoNanosNow
  pure ({ name := "gruen_g1_unique_reconstruction"
          targetDecl := "Aurora.Proof.FoldCore.gruen_reconstructG1_unique"
          samples := samples, passed := passed, discards := discards, ok := ok
          durationUs := (t1 - t0) / 1000, counterexample := cex }, rng')

/-- Positive Property 6: `SkewRig` `closure_lock`, `exact_closure_lock`, `mul_skew_assoc`, & `add_comm`. -/
private def propSkewRigClosureLock (samples : Nat) (rng : Rng) : IO (PropertyResult × Rng) := do
  let t0 ← IO.monoNanosNow
  let (passed, discards, ok, cex, rng') := runLoop samples rng fun r =>
    let (q, r1) := genFIPGrade r
    let (a, r2) := genFIPGrade r1
    let (b, r3) := genFIPGrade r2
    let lockUniq := (q.mul .uniq == .bot) == (q == .omega || q == .bot)
    let lockLinE := (q.mul .linExact == .bot) == (q == .omega || q == .bot)
    let lhs := (q.mul a).mul b
    let rhs := q.mul (a.mul b)
    let skewAssoc := (lhs == .bot) || FIPGrade.subB rhs lhs
    let addComm := q.add a == a.add q
    let addAssoc := (q.add a).add b == q.add (a.add b)
    let allOk := lockUniq && lockLinE && skewAssoc && addComm && addAssoc
    (false, allOk, if allOk then none else some s!"SkewRig law failed at ({fipGradeStr q}, {fipGradeStr a}, {fipGradeStr b})", r3)
  let t1 ← IO.monoNanosNow
  pure ({ name := "skewrig_closure_lock"
          targetDecl := "Aurora.Core.FIPGrade.closure_lock"
          samples := samples, passed := passed, discards := discards, ok := ok
          durationUs := (t1 - t0) / 1000, counterexample := cex }, rng')

/-- Planted False Conjecture F1: `execHoistedTlb == execFullTwoStageWalk` without `StoresDisjointFromPtes`. -/
private def runPlantedF1 (rng : Rng) : IO (PlantedResult × Rng) := do
  let t0 ← IO.monoNanosNow
  let rec findFail (rem idx : Nat) (r : Rng) : Option (TwoStageCase × Nat) × Rng :=
    match rem with
    | 0 => (none, r)
    | k + 1 =>
      let (tc, r1) := genTwoStageWalkArena false r
      if !twoStageOutcomesMatch tc then
        (some (tc, idx + 1), r1)
      else
        findFail k (idx + 1) r1
  let (found, rng') := findFail 500 0 rng
  let res ←
    match found with
    | none =>
      let t1 ← IO.monoNanosNow
      pure { id := "F1_unguarded_hoisted_tlb"
             conjecture := "execHoistedTlb == execFullTwoStageWalk without StoresDisjointFromPtes"
             refuted := false, samplesToRefute := 500, shrinkSteps := 0
             durationUs := (t1 - t0) / 1000, minimalCounterex := "none" }
    | some (cex0, tries) =>
      let (minCex, steps) := shrinkLoop (fun tc => !twoStageOutcomesMatch tc) shrinkTwoStageCase 64 cex0 0
      let t1 ← IO.monoNanosNow
      let opsDesc := ", ".intercalate (minCex.ops.map fun op =>
        match op with
        | .store va val => s!"store(vaddr=0x{String.ofList (Nat.toDigits 16 va)}, val=0x{String.ofList (Nat.toDigits 16 val.toNat)})"
        | .load va => s!"load(vaddr=0x{String.ofList (Nat.toDigits 16 va)})"
        | .aluStep t => s!"aluStep({t})"
        | .sfenceVma => "sfenceVma"
        | .hfenceVvma => "hfenceVvma"
        | .hfenceGvma => "hfenceGvma")
      pure { id := "F1_unguarded_hoisted_tlb"
             conjecture := "execHoistedTlb == execFullTwoStageWalk without StoresDisjointFromPtes"
             refuted := true, samplesToRefute := tries, shrinkSteps := steps
             durationUs := (t1 - t0) / 1000
             minimalCounterex := s!"ops[{minCex.ops.length}]=[{opsDesc}]" }
  pure (res, rng')

/-- Planted False Conjecture F2: `SkewRig` multiplication associativity `(a * b) * c == a * (b * c)`. -/
private def runPlantedF2 (rng : Rng) : IO (PlantedResult × Rng) := do
  let t0 ← IO.monoNanosNow
  let isFailing (t : FIPGrade × FIPGrade × FIPGrade) : Bool :=
    (t.1.mul t.2.1).mul t.2.2 != t.1.mul (t.2.1.mul t.2.2)
  let cands (t : FIPGrade × FIPGrade × FIPGrade) : List (FIPGrade × FIPGrade × FIPGrade) :=
    (shrinkFIPGrade t.1).map (fun a' => (a', t.2.1, t.2.2)) ++
    (shrinkFIPGrade t.2.1).map (fun b' => (t.1, b', t.2.2)) ++
    (shrinkFIPGrade t.2.2).map (fun c' => (t.1, t.2.1, c'))
  let rec findFail (rem idx : Nat) (r : Rng) : Option ((FIPGrade × FIPGrade × FIPGrade) × Nat) × Rng :=
    match rem with
    | 0 => (none, r)
    | k + 1 =>
      let (a, r1) := genFIPGrade r
      let (b, r2) := genFIPGrade r1
      let (c, r3) := genFIPGrade r2
      if isFailing (a, b, c) then
        (some ((a, b, c), idx + 1), r3)
      else
        findFail k (idx + 1) r3
  let (found, rng') := findFail 500 0 rng
  let res ←
    match found with
    | none =>
      let t1 ← IO.monoNanosNow
      pure { id := "F2_skewrig_mul_assoc"
             conjecture := "(a * b) * c == a * (b * c) for all a b c : FIPGrade"
             refuted := false, samplesToRefute := 500, shrinkSteps := 0
             durationUs := (t1 - t0) / 1000, minimalCounterex := "none" }
    | some (cex0, tries) =>
      let (minCex, steps) := shrinkLoop isFailing cands 32 cex0 0
      let t1 ← IO.monoNanosNow
      pure { id := "F2_skewrig_mul_assoc"
             conjecture := "(a * b) * c == a * (b * c) for all a b c : FIPGrade"
             refuted := true, samplesToRefute := tries, shrinkSteps := steps
             durationUs := (t1 - t0) / 1000
             minimalCounterex := s!"({fipGradeStr minCex.1}, {fipGradeStr minCex.2.1}, {fipGradeStr minCex.2.2})" }
  pure (res, rng')

/-- Planted False Conjecture F3: `SealC` pad reuse across 2 products hides witness difference. -/
structure PadReuseCase where
  a1 : Int
  b1 : Int
  a2 : Int
  b2 : Int
  ra : Int
  rb : Int
  rc : Int
  deriving DecidableEq, Repr

private def runPlantedF3 (rng : Rng) : IO (PlantedResult × Rng) := do
  let t0 ← IO.monoNanosNow
  -- Under reused pad (ra, rb, rc), blinded openings leak exact difference (a1 - a2) whenever a1 != a2.
  let leaksWitnessDiff (p : PadReuseCase) : Bool :=
    let aHat1 := p.a1 + p.ra
    let aHat2 := p.a2 + p.ra
    let c1 := p.a1 * p.b1
    let c2 := p.a2 * p.b2
    let rCross1 := sealCCrossMask intRingModel p.a1 p.b1 p.ra p.rb p.rc
    let rCross2 := sealCCrossMask intRingModel p.a2 p.b2 p.ra p.rb p.rc
    let ok1 := (aHat1 * (p.b1 + p.rb) - (c1 + p.rc)) == rCross1
    let ok2 := (aHat2 * (p.b2 + p.rb) - (c2 + p.rc)) == rCross2
    ok1 && ok2 && (p.a1 != p.a2) && ((aHat1 - aHat2) == (p.a1 - p.a2))
  let cands (p : PadReuseCase) : List PadReuseCase :=
    (shrinkIntTowardZero p.ra).map (fun v => { p with ra := v }) ++
    (shrinkIntTowardZero p.rb).map (fun v => { p with rb := v }) ++
    (shrinkIntTowardZero p.rc).map (fun v => { p with rc := v }) ++
    (shrinkIntTowardZero p.b1).map (fun v => { p with b1 := v }) ++
    (shrinkIntTowardZero p.b2).map (fun v => { p with b2 := v }) ++
    (shrinkIntTowardZero p.a1).map (fun v => { p with a1 := v }) ++
    (shrinkIntTowardZero p.a2).map (fun v => { p with a2 := v })
  let rec findFail (rem idx : Nat) (r : Rng) : Option (PadReuseCase × Nat) × Rng :=
    match rem with
    | 0 => (none, r)
    | k + 1 =>
      let (a1, r1) := r.nextIntRange (-40) 40
      let (b1, r2) := r1.nextIntRange (-40) 40
      let (a2, r3) := r2.nextIntRange (-40) 40
      let (b2, r4) := r3.nextIntRange (-40) 40
      let (ra, r5) := r4.nextIntRange (-50) 50
      let (rb, r6) := r5.nextIntRange (-50) 50
      let (rc, r7) := r6.nextIntRange (-50) 50
      let cand : PadReuseCase := { a1 := a1, b1 := b1, a2 := a2, b2 := b2, ra := ra, rb := rb, rc := rc }
      if leaksWitnessDiff cand then
        (some (cand, idx + 1), r7)
      else
        findFail k (idx + 1) r7
  let (found, rng') := findFail 500 0 rng
  let res ←
    match found with
    | none =>
      let t1 ← IO.monoNanosNow
      pure { id := "F3_sealc_pad_reuse_leak"
             conjecture := "Reusing SealC blinding pad (ra, rb, rc) across 2 products hides a1 - a2"
             refuted := false, samplesToRefute := 500, shrinkSteps := 0
             durationUs := (t1 - t0) / 1000, minimalCounterex := "none" }
    | some (cex0, tries) =>
      let (minCex, steps) := shrinkLoop leaksWitnessDiff cands 128 cex0 0
      let t1 ← IO.monoNanosNow
      let leakedDiff := (minCex.a1 + minCex.ra) - (minCex.a2 + minCex.ra)
      pure { id := "F3_sealc_pad_reuse_leak"
             conjecture := "Reusing SealC blinding pad (ra, rb, rc) across 2 products hides a1 - a2"
             refuted := true, samplesToRefute := tries, shrinkSteps := steps
             durationUs := (t1 - t0) / 1000
             minimalCounterex := s!"(a1={minCex.a1}, b1={minCex.b1}, a2={minCex.a2}, b2={minCex.b2}, ra={minCex.ra}, leaked_diff={leakedDiff})" }
  pure (res, rng')

/-- Thread a single random stream through the properties and planted conjectures.
The returned generator continues that stream for the system tests. -/
def runSuite (samples : Nat) (r0 : Rng) :
    IO (List PropertyResult × List PlantedResult × Rng) := do
  let (p1, r1) ← propSplitViewPcm samples r0
  let (p2, r2) ← propMbpReadOnceMle samples r1
  let (p3, r3) ← propHoistedTwoStageTlb samples r2
  let (p4, r4) ← propSealCAndStaging samples r3
  let (p5, r5) ← propGruenG1Unique samples r4
  let (p6, r6) ← propSkewRigClosureLock samples r5
  let (f1, r7) ← runPlantedF1 r6
  let (f2, r8) ← runPlantedF2 r7
  let (f3, r9) ← runPlantedF3 r8
  return ([p1, p2, p3, p4, p5, p6], [f1, f2, f3], r9)

end Aurora.Testing.ChameleanGen

end
