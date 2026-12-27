module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.SteinerBatch
public import Aurora.Exec.CatgradMosaicMxfp4
public import Aurora.Exec.InCircuitJoinSplit
public import Aurora.Target.WorkshopProofPatterns
public import Aurora.Mounts.SvmMount.SkewCfgLower
public import Aurora.Mounts.Rv64SailMount.SkewCfgLower
public import Aurora.Mounts.JauneEvmMount.SkewBlockCfg
public import Aurora.Testing.NamingAndCustody
public import Aurora.Protocol.Custody.ChainSealedFifoClearing
public import Aurora.Core.ABTAndCAM
public import Aurora.Core.GIDesc
public import Aurora.Core.JudgeSpec.ConvTape
public import Aurora.Proof.MBP
public import Aurora.Proof.RecursiveJoinBook
public import Aurora.Proof.RecursiveJoinBook.KeccakShellWeld
public import Aurora.Choreo.PqThresholdAndAborts.Checks
public import Aurora.Proof.VoleInTheHead
public import Aurora.Meta.PolarizedMetatheory
public import Aurora.Meta.CotermPullback
public import Aurora.Meta.HigherOrderNbe
public import Aurora.Meta.ContextualDeLaM
public import Aurora.Meta.PolarizedCompile
public import Aurora.Meta.TowerCollapse
public import Aurora.Meta.TowerMigration
public import Aurora.Lithium.ObligationCone
public import Aurora.Lithium.C4Telescope
public import Aurora.OS.Kernel.Ratchet
public import Aurora.Surface.TacCertCut
public import Aurora.Lithium.TwoPortAndWpc
public import Aurora.Surface.OpticSelfTest
public import Aul4.Kernel.FeaturesAndFraming
public import Aul4.Translation.Sv39ArchAndFixtures

/-!
# `Aurora.AuditMain` — Executable Sanity & Constructivity Audit Runner (`aurora-audit`)

Exercises core syntax, staged programs, scheduled machines, Lithium checks,
compiled witness and optic verifiers, MBPs and Aul4. Whole-environment trust-base, constructivity,
anti-vacuity, anti-sticker, and unwitnessed-premise auditing is performed by `aurora-lint`.
-/

public section

namespace Aurora.AuditMain

open Aurora.Core
open Aurora.Core.GIDesc
open Aurora.Core.ABT
open Aurora.Core.Umem
open Aurora.Proof.MBP
open Aul4

private def assertCheck (label : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"  [PASS] {label}"
  else
    throw <| IO.userError s!"  [FAIL] {label}"

section
open Aurora.Core.Syntax Aurora.Meta.PolarizedMetatheory Aurora.Meta.HigherOrderNbe
open Aurora.Meta.ContextualDeLaM Aurora.Meta.TowerCollapse

open Aurora.Exec.SteinerBatch in
private def repeatedOpeningCheck : Bool :=
  let leaf := fun i : Nat => (⟨UInt64.ofNat i,0,0,0⟩ : Aurora.Prelude.Hash256)
  let tree := build 3 leaf
  let indices := [5,1,5,4]
  let proof := pack tree indices
  check 3 tree.root indices (indices.map leaf) proof &&
    !check 3 tree.root indices [leaf 5,leaf 1,leaf 6,leaf 4] proof

open Aurora.Core.Judge Aurora.Proof.PresSquares in
/-- Adding the same operand lifts a folded equation. The constant already
belongs to the right parent's class, so a redundant match must not hide
the left parent. Exercise both numbering orders and absent intermediate slots. -/
private def sweepCheck (rev sparse : Bool) : Bool :=
  let add := mkPrimBin .add
  let a := mkPrimLit 1
  let b := mkPrimLit 2
  let z := mkPrimLit 0
  let x := add a b
  let y := mkPrimLit 3
  let lhs := add x z
  let rhs := add y z
  let sym : SymRef := ⟨7, false, .M0⟩
  let g := ABT.node (.Const sym) .nil
  let slots := if sparse then #[x, y, add lhs b, g, rhs, add g b, mkPrimBin .sub g b]
               else #[a, b, x, y, z, lhs, g, rhs]
  let ts := if rev then slots.reverse else slots
  if h : ∀ i j : Fin ts.size, i = j ∨ ts[i] ≠ ts[j] then
    let arena : CamArena := ⟨ts.size, fun i => ts[i], fun i j e =>
      (h i j).resolve_right (fun ne => ne e)⟩
    let env : Aurora.Core.Judge.GlobalEnv := fun i => if i == 7 then some (rhs, false) else none
    let idx := fun i => if rev then ts.size - 1 - i else i
    let p := if sparse then 0 else 2
    let l := idx (if sparse then 2 else 5)
    let r := idx (if sparse then 5 else 6)
    let bad := idx (if sparse then 6 else 1)
    let alias := if sparse then 3 else 6
    let run := fun f v => checkConvTape arena env (fun _ => false)
      #[.normEval (idx p) (idx (p+1)) f, .deltaUnfold sym (idx alias) (idx (alias + 1)), .sweepCong l v]
    run 2 r == some (l,r) && (run 1 r).isNone && (run 2 bad).isNone
  else false

private def phaseCheck : Bool :=
  let split := fun b : Bool =>
    let iso := phase_fracture (b = true) Nat
    let pieces := iso.toFun 37
    iso.invFun pieces == 37 && pieces.2.visible == (if b then none else some 37)
  let run := fun b : Bool =>
    (evalSem (Φ := [(.bool,.hid)]) (Sig := stdAlgSig) (.cons b .nil) .nil sampleState publicClient).1
  split true && split false &&
    match run true, run false with
    | .ok x a, .ok y b => x && y && a.transcript == b.transcript && !a.transcript.isEmpty
    | _, _ => false

/-- A nonsymmetric matrix and disjoint cotangent and primal inputs exercise the transpose. -/
private def pullbackCheck : Bool :=
  let w : LinMap GF2_64 2 2 := fun i j =>
    ⟨if i.val == 0 then (if j.val == 0 then 1 else 2) else (if j.val == 0 then 3 else 5)⟩
  let v := linVars (S := stdAlgSig) .gf2_64 4
  let α := fun i : Fin 2 => v (Fin.castAdd 2 i)
  let x := fun j : Fin 2 => v (Fin.natAdd 2 j)
  let values : Fin 4 → GF2_64 := fun i => ⟨7 + 2 * BitVec.ofNat 64 i.val⟩
  let φ := linEnv (S := stdAlgSig) .gf2_64 values
  let f := forwardCommitLinTerm 0 w α x
  let b := backwardPullbackLinTerm 0 w α x
  f.committedScalarElems == 2 && b.committedScalarElems == 0 &&
    match (evalSem φ .nil sampleState f).1, (evalSem φ .nil sampleState b).1 with
    | .ok y sf, .ok z sb =>
      (y : GF2_64).val == 0x173 && (z : GF2_64).val == y.val &&
        sf.transcript.length == 6 && sb.transcript.isEmpty
    | _, _ => false

private def stagedProductCheck : Bool :=
  let a : GF2_192 := ⟨⟨0xffed000000000001⟩, ⟨7⟩, ⟨42⟩⟩
  let b : GF2_192 := ⟨⟨3⟩, ⟨11⟩, ⟨0xabcdef9876543210⟩⟩
  let expected := some (GF2_192.mul a b)
  gf192PolyDTerm.committedScalarElems == 3 && gf192Aff1Term.committedScalarElems == 9 &&
    runExt3 gf192PolyDTerm a b sampleState == expected &&
    runExt3 gf192Aff1Term a b sampleState == expected

private def squaringCheck : Bool :=
  let v := linVars (S := stdAlgSig) .gf2_64 1
  let x : GF2_64 := ⟨0x101⟩
  let φ := linEnv (S := stdAlgSig) .gf2_64 (k := 1) (fun _ => x)
  let gen := iterSquareHoM (v 0) 32
  let initial := { sampleState with phaseOffset := 5, blindNonce := 7, transcript := [42] }
  let check := fun (holder : CommitHolder) (nonce : Nat) =>
    let t := stageHoM 3 holder gen
    let events := (denoteHoM φ .nil gen).plan.effects 8 holder .pub
    let post := HubTranscriptEffect.post initial events
    t.committedScalarElems == 31 &&
      residualHubTrace φ initial.phaseOffset .nil t == some events &&
      match (evalSem φ .nil initial t).1 with
      | .ok y st =>
        let expected : GF2_64 := iterSquare (stdAlgSig.ring .gf2_64) 32 x
        (y : GF2_64).val == expected.val && st.transcript == post.transcript &&
          st.blindNonce == nonce && st.blindNonce == post.blindNonce
      | _ => false
  check .localProver 7 && check .blindedTwoParty 38

private def openBoxCheck : Bool :=
  let Φ : IntCtx stdAlgSig := [(.word 64,.pub)]
  let left : Term stdAlgSig Φ [] 0 0 (.word 64) .pub :=
    .ret (Nat.le_refl 0) (.phiVar (.here rfl) .nil)
  let right : Term stdAlgSig Φ [] 0 0 (.word 64) .pub :=
    .ret (Nat.le_refl 0) (.litWord 0#64 .nil)
  let mux := Term.gammaMux .nil (.litBool (sec := .pub) true .nil) left right
  match stagePublicAdmitted (inspectAndSplice (.boxQuote mux)) with
  | none => false
  | some opt =>
    let test := fun x : BitVec 64 =>
      let φ : PhiEnv Φ := .cons x .nil
      match (evalSem φ .nil sampleState mux).1, (evalSem φ .nil sampleState opt).1 with
      | .ok y _, .ok z _ => x == y && x == z
      | _, _ => false
    (stagePublicAdmitted (quoteComputation secretControlReturn)).isNone &&
      (show Nat from foldBoxTerm branchAlgebra mux) == 1 &&
      (show Nat from foldBoxTerm branchAlgebra opt) == 0 && test 11 && test 42

private abbrev NibblePair : List (Ty stdAlgSig × SecrecyLabel) := [(.word 4, .pub), (.word 4, .pub)]

/-- Compile once per operator, then load every pair of 4-bit words into that
one command. Each run must read back the word result and the comparison. -/
private def compiledCommandCheck (op : BvBinOp) : Bool :=
  let x : Expr stdAlgSig NibblePair [] (.word 4) .pub := .phiVar (sec := .pub) (.here rfl) .nil
  let y : Expr stdAlgSig NibblePair [] (.word 4) .pub :=
    .phiVar (sec := .pub) (.there (.here rfl)) .nil
  let t : Term stdAlgSig NibblePair [] 0 0 (.prod (.word 4) .bool) .pub :=
    .ret (Nat.le_refl 0) (.pair .nil (.bvBin op .nil x y) (.bvUlt (w := 4) .nil x y))
  let cmd := compileTermD 0 t
  let read := observerD (S := stdAlgSig) (.prod (.word 4) .bool) fun r => 2 * r.1.toNat + r.2.toNat
  SupportedT 0 t && (List.range 256).all fun i =>
    let a := BitVec.ofNat 4 (i / 16)
    let b := BitVec.ofNat 4 i
    let args : PhiEnv NibblePair := .cons (ty := .word 4) a (.cons (ty := .word 4) b .nil)
    let final := (runCuts 1000 (loadD (inputsD 0 args (.nil : DeltaEnv (Sig := stdAlgSig) [])
      sampleState) read cmd)).1
    match final with
    | .done n => n == 2 * (evalBvBin op a b).toNat + (a.ult b).toNat
    | _ => false

private def firstStep : AddrProgram :=
  [(256, .commit [] [(7, .const 16, .const 41)] 0 (.jump (.const 260)))]

private def nextStep : AddrProgram :=
  [(260, .commit [] [(7, .const 24, .const 99)] 0 (.jump (.const 264)))]

private def widePolicy : CapPolicy := { samplePolicy with lastByte := 31 }

private def addressedCheck : Bool :=
  let run := fun pc : Word =>
    evalSem (inputs sampleCap pc 0) (mkLinTokenDeltaEnv stdAlgSig 0 42)
      { sampleState with pc } (collapseAddrMetaTurtle4 widePolicy (firstStep ++ nextStep))
  match run 256, run 260 with
  | (.ok (lease, _) st, obs), (.trapped _ bad, _) =>
    (show BitVec 64 from lease).toNat == 42 && st.pc == 264 && st.mem 7 16 == 41 && st.mem 7 24 == 99 &&
      obs.pcTrace == [260, 264] && bad.mem 7 16 == 0
  | _, _ => false

/-- Both dispatches must retire the slot. Only the upgraded suffix loses write access. -/
private def migrationCheck : Bool :=
  let old := policyStack widePolicy 1
  let new := policyStack samplePolicy 1
  let r := Migration.provision 0 1 0 3 (collapseHandlers widePolicy old nextStep)
    (collapseHandlers samplePolicy new nextStep)
  let sc : Aurora.OS.SchedCtx := ⟨r.budget, r.budget + 1, 1, [⟨r.budget, 0⟩], 0⟩
  let run := fun q layers => Migration.runAcrossYield r (Aurora.OS.soonSlotExampleBanks 3)
    (r.idle sc 0) 0 widePolicy q old layers firstStep nextStep sampleCap 42 0 sampleState
  match run widePolicy old, run samplePolicy new with
  | .finished (a, .ok (lease, j) yes, _), .finished (b, .trapped .capFault denied, obs) =>
    lease == 42 && j == storeEvent 7 24 99 (storeEvent 7 16 41 0) &&
      yes.mem 7 24 == 99 && denied.mem 7 16 == 41 && denied.mem 7 24 == 0 &&
      denied.pc == 260 && obs.pcTrace == [260] && a.lease.curGen == 2 && b.lease.curGen == 2 &&
      a.pending.isNone && b.pending.isNone
  | _, _ => false
end

section
open Aurora.Lithium Aurora.Lithium.ObligationCone

private def diamondCheck : Bool :=
  let e := SpecEnv.ofList diamondSpecs
  let run := fun o => (checkOutlineProj 32 o).evalWithLog e
  ((c4Linearize diamondSpecs).toOption.map (fun m => m.getD 4 [])) == some [4,2,3,1] &&
  run diamondRaw == (true, [4, 2, 1, 3]) &&
    run { diamondRaw with owns := .emp } == (false, [4, 2, 1, 3])

private def twoPortCheck : Bool :=
  let e : TwoPortEnv := fun i => some ⟨i, .emp, if i = 2 then [1] else [], some (.ret .litUnit)⟩
  let e' := editBody e 1 (some (storeThenRead 3 42))
  let o := { handoff with targetSpecIds := [2] }
  let closed := fun env =>
    let z := checkTwoPort env ∅ 64 o
    z.1.1.isSome && z.1.2.isEmpty && decide (z.2 = [(2,.iface), (1,.iface)])
  let opened := checkTwoPort e ((∅ : Std.TreeSet Nat).insert 1) 64 o
  closed e && closed e' && (readIface e 1).map (·.bodyDigest) == (readIface e' 1).map (·.bodyDigest) &&
    opened.1.1.isSome && decide (opened.2 = [(2,.iface), (1,.iface), (1,.body)]) &&
    bodyPinsCurrent e opened.1.2 && !bodyPinsCurrent e' opened.1.2

private def abductionCheck : Bool :=
  let missing := LiAssertion.sep (.ownsBankAnchor 7 [1] 40) (.ownsSoonSlot [2] 8 3)
  let goal := LiAssertion.sep missing (.pureEq 42 42)
  match evalLiInfer 8 .hole goal with
  | some (.hole, .sep a .emp, [_]) =>
    ((synthPreView a).bind fun v => evalLi 8 v goal).isSome &&
      (evalLiInfer 8 .hole (.sep missing missing)).isNone
  | _ => false

private def committedReadCheck : Bool :=
  let s : DurView := ⟨fun _ p => .durable (if p == [1] then 42 else 0), none⟩
  let read : Aurora.Surface.Core.SurfTerm :=
    .shiftCommit .localProver 1 "sector" .lin .pub .addr (.litAddr 512)
      (.capLoad 1 1 (.litCap 1 1 1) (.readCell "sector") 8 "w" .lin (.ret (.var "w")))
  checkWpc 4 (fun _ => true) (fun t => t.loaded == some 42) read s

private def durabilityCheck : Bool :=
  let s : DurView := ⟨fun _ _ => .durable 0, none⟩
  checkWpc 11 pointerSafe publishPost (publish true) s &&
    !checkWpc 10 pointerSafe publishPost (publish true) s &&
    (runDur (publish false) s).any (fun t =>
      publishPost t.now && pointerSafe (crashTearView t.now) &&
        t.before.any (fun z => !pointerSafe (crashTearView z))) &&
    !checkWpc 11 pointerSafe publishPost (publish false) s
end

open Aurora.Testing.NamingAndCustody

section
open Aurora.Lift.SkewMosaicCfg Aurora.Mounts.SvmMount Aurora.Mounts.Rv64SailMount

/-- Check the actual replay verifier, including rejection under a different
image root and after changing a continuation wire. -/
private def skewSvmCheck : Bool :=
  let b := svmSkewBook svmSkewExample.prog
  let accept := fun root => verifyTrace svmSkewIsa b root svmSkewExample
  match svmSkewExampleRun with
  | some (t, w :: ws) =>
    let bad := { w with wires := w.wires.setIfInBounds 1 0 }
    let wrongTier := { w with tier := .fallback }
    let badCharge := { w with effects := w.effects.map fun e => { e with charge := e.charge + 1 } }
    let cold := { b with slabs := ∅, slots := ∅, candidates := #[] }
    let single := match synthesize svmSkewIsa cold [.hot 3] svmSkewExample with
      | some (u, [r]) =>
        r.tier == .fallback && u.pc == 1 && u.cu == 10 &&
          (verifyTrace svmSkewIsa cold (imageRoot b) svmSkewExample [r]).isSome
      | _ => false
    single && svmSkewExampleCheck (t, w :: ws) &&
      (accept (imageRoot b) (w :: ws)).isSome &&
      (accept (imageRoot b) (bad :: ws)).isNone &&
      (accept (imageRoot b) (wrongTier :: ws)).isNone &&
      (accept (imageRoot b) (badCharge :: ws)).isNone &&
      (accept (imageRoot (partitionProgramToSkewBook #[])) (w :: ws)).isNone
  | _ => false

/-- A machine-mode loop fetched from the memory it writes: 2000 rounds of a
misaligned SD, a pointer increment and a backward jump. Short prefixes are
compared with the generic step loop. -/
private def rv64RunCheck : Bool :=
  let word := fun a b => UInt64.ofNat ((encodeRv64Word a).toNat + (encodeRv64Word b).toNat * 2^32)
  let s : Rv64SailState :=
    { pc := 0, meter := 8000
      regs := fun r => match r with | .priv => 3 | .gpr 1 => 0x1004 | .gpr 2 => 0x1122334455667788 | _ => 0
      mem := { phys := fun a =>
        if a = 0 then word (.store .sd 1 2 0) (.itype .addi 1 1 8)
        else if a = 8 then word (.jal 0 (-8)) .fence else 0 } }
  let look := fun (t : Rv64SailState) =>
    (t.pc, t.meter, t.regs (.gpr 1), [0x1000, 0x1008, 0x1010, 0x4e80, 0x4e88].map t.mem.phys)
  let agree := (List.range 10).all fun n =>
    match rv64SailRun n s, Aurora.Lift.runMachineSteps rv64SailMachine n s with
    | .next t, some u => look t == look u
    | _, _ => false
  agree && match rv64SailRun 6000 s with
    | .next t => look t == (0, 0, 0x4e84,
        [0x5566778800000000, 0x5566778811223344, 0x5566778811223344, 0x11223344, 0])
    | _ => false

private def skewRvCheck : Bool :=
  let b := rv64SkewDiamondBook
  let s := rv64SkewDiamondStart 0 11
  match synthesize rv64SkewIsa b [.warm, .cold, .hot 3, .hot 3] s with
  | none => false
  | some (_, ws) =>
    (dispatch b (.hot 2) 0).tier == .base &&
    ws.map Witness.tier == [.base, .fallback, .fast, .fallback] &&
    match verifyTrace rv64SkewIsa b (imageRoot b) s ws with
    | none => false
    | some t => t.pc == 36 && t.meter == 0 && t.regs (.gpr 9) == BitVec.allOnes 64

end

section
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.KeccakGkr384 Aurora.Exec.InCircuitJoinSplit

/-- Executable regression suite for standalone 24-round `KeccakGkr384` (p = 1)
and the shared-root `InCircuitJoinSplit.Packed` envelope (d = 1, q = 4). -/
def keccakGkr384AuditCheck : Bool :=
  let s0 : KState :=
    { zeroKState with a00 := 0x0123456789abcdef, a12 := 0xfedcba9876543210, a24 := 0x1122334455667788 }
  let s1 : KState :=
    { zeroKState with a00 := 0xdeadbeefcafebabe, a07 := 0x0011223344556677, a24 := 0x8877665544332211 }
  let x : Batch 1 := fun j => if j 0 then s1 else s0
  let y : Batch 1 := fun j => keccakF1600 (x j)
  let st : Digest384 := ⟨0x11, 0x22, 0x33, 0x44, 0x55, 0x66⟩
  let root : Digest384 := ⟨0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff⟩
  let pi := proveKeccakGkr384 st root x y
  let bs := encodeProof st root pi
  let standaloneOk :=
    bs.size == proofBytes 1 &&
    match verifyKeccakGkr384 1 st root bs with
    | none => false
    | some req =>
      let qOut := outputPoint 1 st root
      let recs := records x y
      let trueOn :=
        req.output == bitEval recs true (instances (n := 11) qOut) (positions (p := 1) qOut) &&
        req.input == bitEval recs false req.perm req.bit
      let badRound := bs.set! 128 ((bs[128]?.getD 0) ^^^ 1)
      let badTerm := bs.set! (bs.size - 72) ((bs[bs.size - 72]?.getD 0) ^^^ 1)
      let badRoot : Digest384 := { root with w0 := root.w0 ^^^ 1 }
      trueOn &&
        (verifyKeccakGkr384 1 st root badRound).isNone &&
        (verifyKeccakGkr384 1 st root badTerm).isNone &&
        (verifyKeccakGkr384 2 st root bs).isNone &&
        (verifyKeccakGkr384 1 st badRoot bs).isNone
  let packedOk :=
    match Aurora.Exec.InCircuitJoinSplit.sample 1 with
    | none => false
    | some (h, o) =>
      let salt : Digest384 := ⟨0x123, 0x456, 0x789, 0xabc, 0xdef, 0x988⟩
      match Packed.prove 1 h o salt 4 with
      | none => false
      | some raw =>
        match decodeEnvelope (Packed.exponent 1) raw with
        | none => false
        | some e =>
          let badOutPlane : PlaneBatch := fun k i =>
            if k.val == 0 && i == 0 then gf192AddExec (e.output k i) ⟨2, 0, 0⟩ else e.output k i
          let badGkr := e.gkr.set! 128 ((e.gkr[128]?.getD 0) ^^^ 1)
          Packed.verify 1 h raw 4 &&
            !Packed.verify 1 h (encodeEnvelope { e with output := badOutPlane }) 4 &&
            !Packed.verify 1 h (encodeEnvelope { e with gkr := badGkr }) 4 &&
            !Packed.verify 1 { h with nf1 := h.nf0 } raw 4 &&
            !Packed.verify 2 h raw 4
  standaloneOk && packedOk

end

open Aurora.Surface.OpticVerifier in
/-- Entry point for `aurora-audit`. -/
def main : IO Unit := do
  IO.println "=== Aurora & Aul4 Sovereign Lean 4.37.1 Audit ==="
  IO.println "Allowed Prop axioms   : [propext, Classical.choice, Quot.sound]"
  IO.println "Rejected trust hooks  : [sorryAx, Lean.ofReduceBool, Lean.ofReduceNat, Lean.trustCompiler]"

  -- 1. SkewRig & Mode checks
  let skewNonAssoc :=
    (FIPGrade.omega.mul .uniq).mul .omega == .bot &&
    FIPGrade.omega.mul (FIPGrade.uniq.mul .omega) == .omega
  let ghostIsolated :=
    !AuroraMode.CanFlowRuntime .G .L &&
    !AuroraMode.CanFlowRuntime .G .K &&
    !AuroraMode.CanFlowRuntime .G .M0 &&
    AuroraMode.CanFlowRuntime .G .G
  assertCheck "SkewRig closure_lock & non-associativity (.omega * .uniq * .omega)" skewNonAssoc
  for (label, ok) in Aurora.OS.ratchetByteSelfChecks do
    assertCheck s!"Byte ratchet: {label}" ok
  assertCheck "4-Mode (L ⇄ K) < M0 < G ghost_no_downward_flow" ghostIsolated

  -- 2. ABT & CamSummary64 checks
  let sampleHdr : CamSummary64 :=
    { tag := 12, gradeBits := 3, looseB := true, hasGhost := false,
      sealSym := true, maxLooseBVar := 517, hash36 := 0x5a5a5a5a5 }
  let hdrRoundtrip := CamSummary64.ofWord64 (CamSummary64.toWord64 sampleHdr) == sampleHdr
  let openVar0 : ABT := .bvar 0
  let cutoffBypass := substAtFast 2 (.node (.Prim64 (.lit 99)) .nil) openVar0 == openVar0
  assertCheck "CamSummary64 64-bit pack/unpack roundtrip & open cutoff bypass" (hdrRoundtrip && cutoffBypass)

  -- 3. Read-Once Scheduled MBP fast MLE vs hypercube MLE checks over Int at non-Boolean points
  let r3 : Fin 3 → Int := fun i => match i.val with | 0 => 3 | 1 => -2 | _ => 5
  let s3 : Fin 3 → Int := fun i => match i.val with | 0 => 7 | 1 => 4 | _ => -3
  let bound5 : Fin 3 → Bool := fun i => match i.val with | 0 => true | 1 => false | _ => true
  let mPrefix := prefixLtMbp intRingModel bound5
  let mlePrefixOk :=
    evalMleFast2 intRingModel mPrefix r3 s3 == mle2 intRingModel (evalBool2 intRingModel mPrefix) r3 s3

  let mShift := powerOfTwoShiftMbp intRingModel (k := 3) 1 (by decide)
  let mleShiftOk :=
    evalMleFast2 intRingModel mShift r3 s3 == mle2 intRingModel (evalBool2 intRingModel mShift) r3 s3

  let mXor := xorDisplaceMbp intRingModel bound5
  let mleXorOk :=
    evalMleFast2 intRingModel mXor r3 s3 == mle2 intRingModel (evalBool2 intRingModel mXor) r3 s3

  let mBitSwap := bitSwapTransposeMbp intRingModel (k := 3) ⟨1, by decide⟩ true
  let mleBitSwapOk :=
    evalMleFast2 intRingModel mBitSwap r3 s3 ==
      mle2 intRingModel (evalBool2 intRingModel mBitSwap) r3 s3

  assertCheck "MBP w=2 prefixLtMbp: evalMleFast2 == mle2 at non-Boolean Int points" mlePrefixOk
  assertCheck "MBP w=1 powerOfTwoShiftMbp (y = x * 2^s): evalMleFast2 == mle2" mleShiftOk
  assertCheck "MBP w=1 xorDisplaceMbp & bitSwapTransposeMbp: evalMleFast2 == mle2"
    (mleXorOk && mleBitSwapOk)

  -- 4. Aul4 Orn₀ TCB word-layout invariance & Hoisted 2-Stage Sv39 x Sv39x4 TLB check
  let fBase : KernelFeatures := { hyp := false, mcs := true, fpu := true, iommu := true, smp := true }
  let fHyp  : KernelFeatures := { fBase with hyp := true }
  let tcbWordsOff := runtimeWords (TcbDesc fBase)
  let tcbWordsBase := runtimeWords (BaseTcbDesc fBase.mcs)
  let tcbWordsOn  := runtimeWords (TcbDesc fHyp)
  assertCheck s!"Aul4 TCB Orn₀ 0-word erasure (hyp=off {tcbWordsOff} == base {tcbWordsBase}, hyp=on {tcbWordsOn})"
    (tcbWordsOff == tcbWordsBase && tcbWordsOn == [7])

  let twoStageTrace := walkTwoStagePageTrace sv39Spec sv39x4Spec 0x20000 0x10000 sampleTwoStageMem 0
  let regionOps : List RegionOp :=
    [.load 8, .store 16 0x12345678, .load 16, .load 8]
  let lut := buildHoistedTlbLut sv39Spec sv39x4Spec 0x20000 0x10000 sampleTwoStageMem regionOps
  let hoistedOut := (execHoistedTlb sv39Spec lut sampleTwoStageMem [] regionOps).map Prod.snd
  let fullOut := (execFullTwoStageWalk sv39Spec sv39x4Spec 0x20000 0x10000 sampleTwoStageMem [] regionOps).map Prod.snd
  assertCheck s!"Aul4 Sv39xSv39x4 15-read walk & hoisted TLB equivalence (pteReads={twoStageTrace.2.length}, loads={hoistedOut})"
    (twoStageTrace.2.length == 15 && hoistedOut == fullOut &&
      hoistedOut == some [0xfeedbeef, 0x12345678, 0xfeedbeef])

  assertCheck "RV64 unified run of 6000 steps and its prefixes match the step machine" rv64RunCheck
  assertCheck "Noisy packed lookup accepts the record and rejects a modified limb" packedReplyCheck
  assertCheck "Two quorums open the same forced name and verify its preceding gap" thresholdGapCheck
  assertCheck "Punctured recovery ticket is unavailable after restart" ticketRecoveryCheck
  assertCheck "Guardian quorum checks distinct seats, commitments and profile high bits" guardianCheck
  assertCheck "Sealed FIFO threshold opening settles atomically through signed market clearing and Pool5"
    Aurora.Protocol.CustodyAndSettlement.ChainSealed.SealedFifoMarketExample.sealedFifoMarketAuditCheck
  assertCheck "Threshold responses, rejection probabilities and endpoint replay" Aurora.Choreo.PqExample.check
  assertCheck "Conversion closes reordered and partial arenas with exact arithmetic fuel"
    ([false, true].all fun rev => [false, true].all (sweepCheck rev))
  assertCheck "Phase fracture, visibility and public observation" phaseCheck
  assertCheck "GF(2^64) coterm pullback preserves value with 2 → 0 commitments" pullbackCheck
  assertCheck "GF(2^192) staged product, 3 versus 9 scalar commitments" stagedProductCheck
  assertCheck "32 repeated squarings use 31 commitments" squaringCheck
  assertCheck "Open-box inspection prunes a branch and retains its input" openBoxCheck
  assertCheck "One compiled System D command per operator is right on every pair of nibbles"
    ([.add, .sub, .bitXor, .bitAnd].all compiledCommandCheck)
  assertCheck "PC-addressed collapse executes both stores and rejects a wrong PC" addressedCheck
  assertCheck "SoonSlot replacement tightens the suffix policy and preserves prefix effects" migrationCheck
  assertCheck "Diamond contracts read once and C4 parent precedence" diamondCheck
  assertCheck "WARP shared rows, erasure reconstruction, RAM and matching-key folds"
    Aurora.Proof.RecursiveJoinBook.checkWarpCodewordAcc
  assertCheck "Four wallet proofs, three transparent joins, extracted assignments and changed fields"
    Aurora.Proof.RecursiveJoinBook.Regression.checkJoinBook
  assertCheck "Four wallets and three shared-root joins bind the ordered Keccak digest and RAM handoff"
    Aurora.Proof.RecursiveJoinBook.Regression.checkWeldedJoinBook
  assertCheck "Steiner batch preserves repeated openings" repeatedOpeningCheck
  assertCheck "MXFP4 sparse MoE Fiat-Shamir accepts honest and inactive-NaN proofs and rejects tampered tiles"
    Aurora.Exec.CatgradMosaicMxfp4.catgradFS384AuditCheck
  for (label, ok) in Aurora.Proof.VoleInTheHead.Example.checks do
    assertCheck label ok
  assertCheck "Overlapping Steiner openings retain both recorded inputs" Aurora.Target.WorkshopProofPatterns.Merkle.audit
  assertCheck "Planted mirror checks and a punctured oracle row" Aurora.Target.WorkshopProofPatterns.Mirror.audit
  assertCheck "Three-term wiring accepts the table and bounds a changed bit" Aurora.Target.WorkshopProofPatterns.Wiring.regression
  assertCheck "Decoded receipts separate extraction, missing logs and malformed bytes" Aurora.Target.WorkshopProofPatterns.Batch.audit
  assertCheck "Mosaic withdrawals across cold and hot gears share one two-key sparse sumcheck"
    Aurora.Proof.ArbitraryVkTreePcd.Regression.checkArbitraryVkTreePcd
  assertCheck "Deployed code and account frames on STOP and REVERT" Aurora.Target.WorkshopProofPatterns.Evm.audit
  assertCheck "System and SPL transfers, owner bytes, lengths and read replay" Aurora.Target.WorkshopProofPatterns.Svm.audit
  assertCheck "Mapped stack, account, CU and authenticated continuation wires" skewSvmCheck
  assertCheck "RV64 warm, cold and promoted execution over unified memory" skewRvCheck
  for (label, ok) in Aurora.Mounts.JauneEvmMount.SkewBlockCfg.Examples.checks do
    assertCheck label ok
  assertCheck "Goal-bound cuts and schedule equivalence" Aurora.Surface.cutReplayChecks
  assertCheck "Tactic rechecking and exact support" Aurora.Surface.structuralReplayChecks
  assertCheck "Opaque callers survive a private edit and opened callers see the new body" twoPortCheck
  assertCheck "Frame inference supplies a bank and slot and rejects duplicate ownership" abductionCheck
  assertCheck "Durable load follows the committed sector address" committedReadCheck
  assertCheck "Surface durability rejects missing fences and insufficient budgets" durabilityCheck

  assertCheck "Compiled square witness accepts 7 for 49 and rejects malformed inputs" witnessCheck
  assertCheck "Linear pullbacks over both binary fields and Fp61 require no residuals"
    (linearCheck .gf2_64 && linearCheck .gf2_192 && linearCheck .fp61)
  assertCheck "Inferred square sums both cotangents in characteristic two" squareCheck
  assertCheck "Word optic pairs the JVP and VJP through a masked commitment" wordCheck
  assertCheck "KeccakGkr384 24-round reduction and InCircuitJoinSplit.Packed shared-root envelope"
    keccakGkr384AuditCheck

  IO.println "=== ALL EXECUTABLE AUDITS PASSED ==="

end Aurora.AuditMain

/-- Executable entry point exported to Lake. -/
def main : IO Unit := Aurora.AuditMain.main

end
