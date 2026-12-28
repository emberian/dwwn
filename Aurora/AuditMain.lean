module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.MicroKernel.AurmWork
public import Aurora.MicroKernel.AurmTypedBeta
public import Aurora.Core.ScalarWidth
public import Aurora.Core.ExactBindings
public import Aurora.Rewrite.AurmCertEmit
public import Aurora.OS.Kernel.SoonSlot
public import Aurora.Hardware.Silicon.AnvilTimeline
public import Aurora.Hardware.Silicon.Teal
public import Aurora.HolMeta.OpenTheoryMachine
public import Aurora.OS.Storage.CodewordZnsRecovery
public import Aurora.Exec.SteinerBatch
public import Aurora.Exec.CatgradMosaicMxfp4
public import Aurora.Exec.InCircuitJoinSplit
public import Aurora.Mounts.SvmMount.SkewCfgLower
public import Aurora.Mounts.Rv64SailMount.SkewCfgLower
public import Aurora.Mounts.Rv64SailMount.HoistedTlbAndWorkload
public import Aurora.Mounts.JauneEvmMount.SkewBlockCfg
public import Aurora.Proof.ZodaStateDiffDa
public import Aurora.Protocol.Agency.VeriFssDoram
public import Aurora.Testing.NamingAndCustody
public import Aurora.Protocol.Custody.ChainSealedFifoClearing
public import Aurora.Protocol.Custody.FifoExitExample
public import Aurora.Protocol.Custody.FifoClaimDemo
public import Aurora.Protocol.Markets.DealerlessTrioFlowClearing
public import Aurora.Protocol.Markets.DealerlessGeneralRssClearing
public import Aurora.Protocol.Markets.DealerlessTrioActiveSoundness
public import Aurora.Protocol.Markets.VoleCompactOrderProof
public import Aurora.Protocol.Markets.VolePrivateLadderOrderProof
public import Aurora.Core.ABTAndCAM
public import Aurora.Core.Levitation
public import Aurora.Core.SpatialLease
public import Aurora.Tactic.SymWpClients
public import Aurora.Core.GIDesc
public import Aurora.Core.JudgeSpec.ConvTape
public import Aurora.Core.GuardedClock
public import Aurora.Testing.JudgeBook
public import Aurora.Proof.MBP
public import Aurora.Proof.SpartanSingleOpeningAudit
public import Aurora.Proof.TreePcdRomBridge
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

open Aurora.Core.Syntax Aurora.Core.Levitation in
/-- Embedded programs in the interning arena. A repeated program returns its
handle and allocates nothing. Two programs that share a long subexpression
store it once. The three pairs that the additive encoding once mapped to one
tree get distinct handles, and every handle reads back its own tree. -/
private def camIdentityCheck : Bool :=
  let regId : StdRegime → Nat := fun
    | .gf2 => 0 | .gf2_64 => 64 | .gf2_192 => 1 | .intRing => 3 | .fp61 => 4 | .cycloModQ => 5
  let lit := fun v : BitVec 64 => (Expr.litWord (Sig := stdAlgSig) (Φ := []) (Δ := []) (sec := .pub) v .nil)
  let bin := fun (op : BvBinOp) (a b : Expr stdAlgSig [] [] (.word 64) .pub) => Expr.bvBin op .nil a b
  let long := (List.range 24).foldl (fun e i => bin .add e (lit (BitVec.ofNat 64 (i+2)))) (lit 7)
  let x := bin .bitXor long (lit 1)
  let y := bin .bitAnd long (lit 1)
  let expr := fun {ty} (A : HomoiconicArena) (e : Expr stdAlgSig [] [] ty .pub) =>
    internSyntaxExpr? regId [] [] A e
  let reads := fun (A : HomoiconicArena) (h : CamHandle) (t : ABT) =>
    A.uninternABT A.nodes.size h == some t
  let hg : FIPGrade.omega ≠ .zero ∧ FIPGrade.omega ≠ .bot := ⟨by decide, by decide⟩
  let bits : Expr stdAlgSig [] [] (.word 8) .pub := .litWord 0 .nil
  let sub : FIPGrade.zero.SubFIP FIPGrade.omega := by decide
  let cut := fun r₁ r₂ : StdRegime =>
    Term.bridgeCut (Sig := stdAlgSig) (pIn := 0) (pOut := 0) (b := .unit) (sec := .pub)
      r₁ r₂ .omega .omega hg hg .nil bits (.ret (Nat.le_refl 0) (.litUnit (.cons sub (.cons sub .nil))))
  let term := fun (A : HomoiconicArena) (t : Term stdAlgSig [] [] 0 0 .unit .pub) =>
    internSyntaxTerm? regId [] [] A t
  let pair := fun {ty} (a b : Expr stdAlgSig [] [] ty .pub) =>
    match expr HomoiconicArena.empty a with
    | none => false
    | some (A₁, h₁) => match expr A₁ b with
      | none => false
      | some (A₂, h₂) => h₁ != h₂ && reads A₂ h₁ (embedSyntaxExprToABT regId [] [] a) &&
          reads A₂ h₂ (embedSyntaxExprToABT regId [] [] b)
  let repeated := match expr HomoiconicArena.empty x with
    | none => false
    | some (A₁, h₁) => match expr A₁ x, expr A₁ y with
      | some (A₂, h₂), some (B, g) =>
        A₂.nodes.size == A₁.nodes.size && h₁ == h₂ && g != h₁ &&
          B.nodes.size == A₁.nodes.size + 1 &&
          50 ≤ HomoiconicArena.nodeCount (embedSyntaxExprToABT regId [] [] y) &&
          reads B h₁ (embedSyntaxExprToABT regId [] [] x) &&
          reads B g (embedSyntaxExprToABT regId [] [] y)
      | _, _ => false
  let cuts := match term HomoiconicArena.empty (cut .gf2 .gf2_64) with
    | none => false
    | some (A₁, h₁) => match term A₁ (cut .gf2 .gf2_64), term A₁ (cut .gf2_192 .gf2) with
      | some (A₂, h₂), some (B, g) => A₂.nodes.size == A₁.nodes.size && h₁ == h₂ && g != h₁ &&
          reads B g (embedSyntaxTermToABT regId [] [] (cut .gf2_192 .gf2))
      | _, _ => false
  repeated && cuts && pair (Expr.litAddr 5 .nil) (Expr.wordToAddr (lit 5)) &&
    pair (Expr.addrOffset 3 (Expr.wordToAddr (lit 5))) (Expr.wordToAddr (bin .add (lit 5) (lit 3)))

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

open Aurora.Core.Judge in
private def controlledCutCheck : Bool :=
  let dead : ABT := .node (.Const ⟨1, false, .M0⟩) .nil
  let result : ABT := .node (.Const ⟨2, false, .M0⟩) .nil
  let E : Judge.GlobalEnv := fun i => if i = 2 then some (mkPrimLit 42, false) else none
  let U : UnfoldSet := fun _ => false
  let cut := fun p => ABT.node (.Cut p) (.cons 0 dead (.cons 0 result (.cons 1 result .nil)))
  let read := fun p => Aurora.Proof.PresSquares.recordedReads E U 3 (cut p)
  evalControlled E U 3 (cut .pos) == cut .pos &&
    evalControlled E U 3 (cut .need) == cut .need &&
    evalControlled E U 3 (cut .neg) == mkPrimLit 42 &&
    evalControlled E U 3 (cut .coneed) == mkPrimLit 42 &&
    read .need == [1] && read .neg == [2] &&
    evalControlled (fun _ => some (mkPrimLit 42, true)) U 3 result == result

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

/-- Boundary differential audit for `rv64SailRun` vs `runMachineSteps rv64SailMachine`
(plus `runRv64SailInstrs` on misaligned store+load sequences): covers misaligned/subword
stores and signed/unsigned loads, backward branch countdown loops, installed-handler trap
and `sret` return, unhandled-trap fault, and out-of-meter/out-of-fuel boundaries. -/
private def rv64BoundaryCheck : Bool :=
  let packWord := fun a b => UInt64.ofNat ((encodeRv64Word a).toNat + (encodeRv64Word b).toNat * 2^32)
  let packProg := fun (ins : Array Rv64SailInstr) =>
    let ws := ins.map encodeRv64Word
    fun a : Nat =>
      let lo := (ws.getD (a / 4) 0).toUInt64
      let hi := (ws.getD (a / 4 + 1) 0).toUInt64
      lo ||| (hi <<< 32)
  let eqOutcome := fun (snap : Rv64SailState → Rv64Word × Nat × List Rv64Word × List UInt64)
      (n : Nat) (s : Rv64SailState) =>
    match rv64SailRun n s, Aurora.Lift.runMachineSteps rv64SailMachine n s with
    | .next t, some u => snap t == snap u
    | .next _, none => false
    | _, some _ => false
    | _, none => true
  -- 1. Misaligned & subword stores (sd/sb/sh/sw) and signed/unsigned loads (lb/lbu/lh/lhu/lw/ld)
  let subwordProg : Array Rv64SailInstr :=
    #[.store .sd 1 2 4, .store .sb 1 2 1, .store .sh 1 2 2, .store .sw 1 2 9,
      .load .lb 3 1 1, .load .lbu 4 1 1, .load .lh 5 1 2, .load .lhu 6 1 2,
      .load .lw 7 1 9, .load .ld 8 1 4]
  let sSub : Rv64SailState :=
    { pc := 0, meter := 40
      regs := fun r => match r with
        | .priv => 3 | .gpr 1 => 0x1000 | .gpr 2 => 0x80ff_a55a_1234_fedc#64 | _ => 0
      mem := { phys := packProg subwordProg } }
  let snapSub := fun (t : Rv64SailState) =>
    (t.pc, t.meter, ([3, 4, 5, 6, 7, 8] : List Rv64Gpr).map (fun r => t.regs (.gpr r)),
     [0x1000, 0x1008].map t.mem.phys)
  let subAgree := (List.range 11).all (fun n => eqOutcome snapSub n sSub)
  let subFinal := match rv64SailRun 10 sSub with
    | .next t =>
      snapSub t == (40, 20,
        [0xffffffffffffffdc#64, 0x00000000000000dc#64,
         0xfffffffffffffedc#64, 0x000000000000fedc#64,
         0x000000001234fedc#64, 0x34fe_dc5a_1234_fedc#64],
        [0x1234_fedc_fedc_dc00, 0x0000_0012_34fe_dc5a])
    | _ => false
  -- 2. Backward branch countdown loop (`bne` with negative 13-bit offset) + fallthrough
  let loopProg : Array Rv64SailInstr :=
    #[.store .sw 1 5 0, .itype .addi 1 1 4, .itype .addi 5 5 (-1),
      .branch .bne 5 0 (-12), .itype .addi 6 0 42]
  let sLoop : Rv64SailState :=
    { pc := 0, meter := 40
      regs := fun r => match r with
        | .priv => 3 | .gpr 1 => 0x2000 | .gpr 5 => 5 | _ => 0
      mem := { phys := packProg loopProg } }
  let snapLoop := fun (t : Rv64SailState) =>
    (t.pc, t.meter, ([1, 5, 6] : List Rv64Gpr).map (fun r => t.regs (.gpr r)),
     [0x2000, 0x2008, 0x2010].map t.mem.phys)
  let loopAgree := (List.range 22).all (fun n => eqOutcome snapLoop n sLoop)
  let loopFinal := match rv64SailRun 21 sLoop with
    | .next t =>
      snapLoop t == (20, 14, [0x2014, 0, 42],
        [0x00000004_00000005, 0x00000002_00000003, 0x00000000_00000001])
    | _ => false
  -- 3. Trap to installed handler + CSR update + `sret`, unhandled trap fault, and out-of-meter boundaries
  let trapRom : Rv64Word → Option UInt32 := fun pc =>
    match pc.toNat with
    | 0 => some (encodeRv64Word .ecall)
    | 4 => some (encodeRv64Word (.itype .addi 10 0 77))
    | 0x100 => some (encodeRv64Word (.csrrw 12 13 .sepc))
    | 0x104 => some (encodeRv64Word .sret)
    | _ => none
  let sTrap : Rv64SailState :=
    { pc := 0, meter := 10, code := .rom trapRom
      regs := fun r => match r with
        | .priv => 0 | .vBit => 0 | .stvec => 0x100 | .gpr 13 => 4 | _ => 0
      mem := { phys := fun _ => 0 } }
  let snapTrap := fun (t : Rv64SailState) =>
    (t.pc, t.meter, [t.regs .priv, t.regs .scause, t.regs .sepc, t.regs (.gpr 10), t.regs (.gpr 12)], [])
  let trapAgree := (List.range 5).all (fun n => eqOutcome snapTrap n sTrap)
  let trapFinal := match rv64SailRun 4 sTrap with
    | .next t => snapTrap t == (8, 6, [0, 8, 4, 77, 0], [])
    | _ => false
  let sIllegal : Rv64SailState :=
    { pc := 0, meter := 4
      regs := fun r => match r with | .priv => 3 | _ => 0
      mem := { phys := fun _ => 0 } }
  let illegalOk :=
    (match rv64SailRun 1 sIllegal with | .fault c => c == faultIllegalInstr | _ => false) &&
    (Aurora.Lift.runMachineSteps rv64SailMachine 1 sIllegal).isNone
  let sMeterStore : Rv64SailState :=
    { pc := 0, meter := 1
      regs := fun r => match r with | .priv => 3 | .gpr 1 => 0x1000 | .gpr 2 => 0x55 | _ => 0
      mem := { phys := fun a => if a = 0 then packWord (.store .sd 1 2 0) .fence else 0 } }
  let meterStoreOk :=
    (match rv64SailRun 0 sMeterStore with | .next t => t.pc == 0 && t.meter == 1 | _ => false) &&
    (match rv64SailRun 1 sMeterStore with | .fault c => c == Aurora.Lift.faultOutOfMeter | _ => false) &&
    (Aurora.Lift.runMachineSteps rv64SailMachine 1 sMeterStore).isNone
  let sMeterAlu : Rv64SailState :=
    { pc := 0, meter := 1
      regs := fun r => match r with | .priv => 3 | _ => 0
      mem := { phys := fun a => if a = 0 then packWord (.itype .addi 1 1 1) (.itype .addi 1 1 1) else 0 } }
  let meterAluOk :=
    eqOutcome (fun t => (t.pc, t.meter, [t.regs (.gpr 1)], [])) 1 sMeterAlu &&
    (match rv64SailRun 2 sMeterAlu with | .fault c => c == Aurora.Lift.faultOutOfMeter | _ => false) &&
    (Aurora.Lift.runMachineSteps rv64SailMachine 2 sMeterAlu).isNone
  -- 4. Multi-step `runRv64SailInstrs` (exercises `runRv64SailInstrs_csimp`) across 1500 store+load+addi steps
  let rec runSpec : List Rv64SailInstr → rv64SailSig.Val →
      Option (rv64SailSig.Val × List (Aurora.Lift.IsaStepObs Rv64Word))
    | [], v => some (v, [])
    | i :: rest, v =>
      let oo := Aurora.Lift.evalStepRegion (rv64SailTable.sem i) v
      match oo.1 with
      | .next v' => (runSpec rest v').map fun (vf, tr) => (vf, oo.2 :: tr)
      | _ => none
  let v0 : rv64SailSig.Val :=
    { pc := 0, meter := 10000
      regs := fun r => match r with | .priv => 3 | .gpr 1 => 0x1004 | .gpr 2 => 0x123456789abcdef0#64 | _ => 0
      mem := { phys := fun _ => 0 } }
  let pairSeq := List.flatten (List.replicate 4 [.store .sd 1 2 0, .load .ld 3 1 0, .itype .addi 1 1 8])
  let instrsAgree := match runRv64SailInstrs pairSeq v0, runSpec pairSeq v0 with
    | some (vf, trf), some (vs, trs) =>
      vf.pc == vs.pc && vf.meter == vs.meter && vf.regs (.gpr 1) == vs.regs (.gpr 1) &&
      vf.regs (.gpr 3) == vs.regs (.gpr 3) && vf.mem.phys 0x1000 == vs.mem.phys 0x1000 &&
      vf.mem.phys 0x1008 == vs.mem.phys 0x1008 && trf == trs
    | _, _ => false
  let bigSeq := List.flatten (List.replicate 500 [.store .sd 1 2 0, .load .ld 3 1 0, .itype .addi 1 1 8])
  let instrsBig := match runRv64SailInstrs bigSeq v0 with
    | some (vf, tr) =>
      tr.length == 1500 && vf.regs (.gpr 3) == 0x123456789abcdef0#64 &&
      vf.regs (.gpr 1) == 0x1004 + BitVec.ofNat 64 (8 * 500) && vf.meter == 10000 - 2500
    | none => false
  subAgree && subFinal && loopAgree && loopFinal && trapAgree && trapFinal &&
    illegalOk && meterStoreOk && meterAluOk && instrsAgree && instrsBig

end

section
open Aurora.Proof.ZodaStateDiffDa Aurora.Exec Aurora.Exec.FieldsSoA Aurora.Exec.Scaled
open Aurora.Exec.Circuit384 Aurora.Exec.Circuit384.CosetPad

/-- Boundary differential audit for ZODA bounded-distance decoding and `checkCandidateFast`:
exercises both the additive-FFT path (`k = 16, M = 64, t = 6`, where `rsTablePlan` selects `e = 6`)
and the Horner path (`k = 4, M = 10, t = 3`) at exact radius `e = t` (accepted and recovers
exact table) vs `e = t + 1` (rejected), checking `checkCandidate`, `checkCandidateFast`, and
direct Horner `mismatch` agreement on passing, boundary-error, wrong-poly, and mixed-point inputs. -/
private def zodaBoundaryCheck : Bool :=
  let hornerCheck := fun (k t : Nat) (ps : List (W × W)) (p : List W) =>
    p.length == k && (ps.filter (mismatch p)).length ≤ t
  let agreeAll := fun (k t : Nat) (ps : List (W × W)) (p : List W) (expected : Bool) =>
    checkCandidate k t ps p == expected &&
    checkCandidateFast k t ps p == expected &&
    hornerCheck k t ps p == expected
  let mkSamples := fun (geom : Geometry) (m : Nat) (p : List W) (errs : List Nat) =>
    (List.range m).map fun j =>
      let x := samplePoint geom j
      let y := evalPoly x p
      (x, if j ∈ errs then gf192AddExec y ⟨UInt64.ofNat (j + 1), 2, 3⟩ else y)
  let geom1 : Geometry := ⟨1, 4, 2, ⟨0, by decide⟩⟩
  let f1 : Tab := fun i =>
    if i < 16 then ⟨UInt64.ofNat (3 * i + 1), UInt64.ofNat (5 * i + 7), UInt64.ofNat (i + 11)⟩
    else gf192Zero
  let p1 := codeCoeffs 4 f1
  let bad6 : List Nat := [0, 7, 15, 31, 48, 63]
  let bad7 : List Nat := 23 :: bad6
  let ps1Exact := mkSamples geom1 64 p1 bad6
  let ps1Over  := mkSamples geom1 64 p1 bad7
  let p1Wrong  := match p1 with | a :: rest => gf192AddExec a gf192One :: rest | [] => []
  let p1Short  := p1.dropLast
  let extPt : W := ⟨9, 1, 0⟩
  let ps1MixedExact := (extPt, evalPoly extPt p1) :: ps1Exact
  let ps1MixedOver  := (extPt, gf192AddExec (evalPoly extPt p1) gf192One) :: ps1Exact
  let fftActive := rsTablePlan 16 (ps1Exact.map Prod.fst) == some 6 &&
    rsTablePlan 16 (ps1MixedExact.map Prod.fst) == some 6
  let rec1Exact := match decodeColumnBoundedDistance geom1 6 ps1Exact with
    | some tab => (List.range 16).all fun i => tab i == f1 i
    | none => false
  let rec1Over := (decodeColumnBoundedDistance geom1 6 ps1Over).isNone &&
    (repairColumn 16 6 ps1Over).isNone
  let geom2 : Geometry := ⟨1, 2, 2, ⟨0, by decide⟩⟩
  let f2 : Tab := fun i =>
    if i < 4 then ⟨UInt64.ofNat (i + 2), UInt64.ofNat (9 * i + 1), 4⟩ else gf192Zero
  let p2 := codeCoeffs 2 f2
  let ps2Exact := mkSamples geom2 10 p2 [0, 4, 9]
  let ps2Over  := mkSamples geom2 10 p2 [0, 2, 4, 9]
  let rec2Exact := match decodeColumnBoundedDistance geom2 3 ps2Exact with
    | some tab => (List.range 4).all fun i => tab i == f2 i
    | none => false
  let rec2Over := (decodeColumnBoundedDistance geom2 3 ps2Over).isNone &&
    (repairColumn 4 3 ps2Over).isNone
  fftActive &&
    agreeAll 16 6 ps1Exact p1 true &&
    agreeAll 16 6 ps1Over p1 false &&
    agreeAll 16 6 ps1Exact p1Wrong false &&
    agreeAll 16 6 ps1Exact p1Short false &&
    agreeAll 16 6 ps1MixedExact p1 true &&
    agreeAll 16 6 ps1MixedOver p1 false &&
    rec1Exact && rec1Over &&
    agreeAll 4 3 ps2Exact p2 true &&
    agreeAll 4 3 ps2Over p2 false &&
    rec2Exact && rec2Over
end

section
open Aurora.Protocol.Agency Aurora.Proof.MBP Aurora.Core.Syntax

/-- Differential audit of `commitPath` vs `commitPathFast` across repeated overwrites
to the same leaf (`0`), root-sibling leaf (`8`), and max-index leaf (`15`) in a depth-4 tree,
plus a 256-write run exercising `commitPath_csimp` without exponential blowup. -/
private def doramBoundaryCheck : Bool :=
  let F := Fp61.ringModel
  let d := 4
  let commitSpec := fun (ram : MaliciousTreeRam d) (route : Route d) (k : Fin (d + 1))
      (raw fresh : Fin (d + 1) → Fp61) =>
    let row := fun i : Node d => Replica.mk ((ram.replica i).version + 1)
      (F.add (raw i.1) (fresh i.1))
    { ram with
      replica := fun i => if i = bucket route i.1 then row i else ram.replica i
      anchor := fun i => if i = bucket route i.1 then ram.auth.seal i (row i) else ram.anchor i
      key := fun i => if i = bucket route i.1 then
          if i.1 = k then some (fresh i.1) else (ram.key i).map fun r => F.add r (fresh i.1)
        else ram.key i }
  let auth : RowAuth d :=
    ⟨(Fp61.ofNat 7, Fp61.ofNat 13),
     fun node v => (Fp61.ofNat (node.1.val + 2 * node.2 + 3 * v + 1),
                    Fp61.ofNat (5 * node.1.val + node.2 + 7 * v + 2)),
     by decide⟩
  let initRep : Replica := ⟨0, Fp61.ofNat 10⟩
  let initRam : MaliciousTreeRam d :=
    ⟨fun _ => initRep, fun _ => some (Fp61.ofNat 3), auth, fun i => auth.seal i initRep⟩
  let rSame : Route d := ⟨0, by decide⟩
  let rSib  : Route d := ⟨8, by decide⟩
  let rMax  : Route d := ⟨15, by decide⟩
  let leafSlot : Fin (d + 1) := ⟨4, by decide⟩
  let rootSlot : Fin (d + 1) := ⟨0, by decide⟩
  let ops : List (Route d × Fin (d + 1) × Nat) :=
    [(rSame, leafSlot, 101), (rSame, leafSlot, 102), (rSame, leafSlot, 103),
     (rSib,  leafSlot, 201), (rSib,  leafSlot, 202),
     (rMax,  leafSlot, 301), (rMax,  leafSlot, 302),
     (rSame, rootSlot, 401), (rMax,  leafSlot, 303), (rSib, leafSlot, 203)]
  let step := fun (acc : MaliciousTreeRam d × MaliciousTreeRam d × MaliciousTreeRam d × Nat)
      (op : Route d × Fin (d + 1) × Nat) =>
    let (rS, rC, rF, idx) := acc
    let (route, k, vNat) := op
    let x := Fp61.ofNat vNat
    let fresh := fun l : Fin (d + 1) => Fp61.ofNat (17 * idx + 3 * l.val + 5)
    let rawS := replacement rS route k x
    let rawC := replacement rC route k x
    let rawF := replacement rF route k x
    (commitSpec rS route k rawS fresh,
     commitPath rC route k rawC fresh,
     commitPathFast rF route k rawF fresh,
     idx + 1)
  let (ramSpec, ramCsimp, ramFast, _) := ops.foldl step (initRam, initRam, initRam, 1)
  let probeRoutes : List (Route d) :=
    [rSame, ⟨1, by decide⟩, ⟨7, by decide⟩, rSib, ⟨14, by decide⟩, rMax]
  let levels : List (Fin (d + 1)) :=
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]
  let stateEq := probeRoutes.all fun r =>
    pathIntact ramSpec r && pathIntact ramCsimp r && pathIntact ramFast r &&
    levels.all fun l =>
      let nd := bucket r l
      ramSpec.replica nd == ramCsimp.replica nd &&
      ramSpec.replica nd == ramFast.replica nd &&
      ramSpec.anchor nd == ramCsimp.anchor nd &&
      ramSpec.anchor nd == ramFast.anchor nd &&
      ramSpec.key nd == ramCsimp.key nd &&
      ramSpec.key nd == ramFast.key nd &&
      readRag ramSpec nd == readRag ramCsimp nd &&
      readRag ramSpec nd == readRag ramFast nd
  let valuesOk :=
    readRag ramFast (bucket rSame leafSlot) == some (Fp61.ofNat 103) &&
    readRag ramFast (bucket rSib  leafSlot) == some (Fp61.ofNat 203) &&
    readRag ramFast (bucket rMax  leafSlot) == some (Fp61.ofNat 303) &&
    readRag ramFast (bucket rSame rootSlot) == some (Fp61.ofNat 401) &&
    readRag ramFast (bucket ⟨1, by decide⟩ leafSlot) == some (Fp61.ofNat 7) &&
    (ramFast.replica (bucket rSame rootSlot)).version == 10 &&
    (ramFast.replica (bucket rSame ⟨1, by decide⟩)).version == 4 &&
    (ramFast.replica (bucket rSib  ⟨1, by decide⟩)).version == 6 &&
    (ramFast.replica (bucket rMax  leafSlot)).version == 3
  let stressRam := (List.range 256).foldl (fun (ram : MaliciousTreeRam d) i =>
    let route := if i % 3 == 0 then rSame else if i % 3 == 1 then rSib else rMax
    let fresh := fun l : Fin (d + 1) => Fp61.ofNat (11 * i + l.val + 1)
    install ram route leafSlot (Fp61.ofNat (1000 + i)) fresh) initRam
  let stressOk :=
    pathIntact stressRam rSame && pathIntact stressRam rSib && pathIntact stressRam rMax &&
    readRag stressRam (bucket rSame leafSlot) == some (Fp61.ofNat 1255) &&
    readRag stressRam (bucket rSib  leafSlot) == some (Fp61.ofNat 1253) &&
    readRag stressRam (bucket rMax  leafSlot) == some (Fp61.ofNat 1254) &&
    (stressRam.replica (bucket rSame rootSlot)).version == 256
  stateEq && valuesOk && stressOk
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

section
open Aurora.Exec.InCircuitJoinSplit Aurora.Exec.InCircuitJoinSplit.AuthenticatedPacked
open Aurora.Exec.FieldsSoA Aurora.Exec.KeccakGkr384 Aurora.Exec.Circuit384
open Aurora.Prelude (Digest384)
open Aurora.Exec (laneWord)

/-- Recompute every call for each changed opening. The reference header
stays fixed. The last test changes a spare ordinary lane and recomputes
its commitment and low planes so that only the lane constraint can fail. -/
private def packedPoolCheck (d : Nat) : Bool := Id.run do
  let some (h,o) := sample d | return false
  let s := AuthenticatedPacked.statement d h
  let priv := wires d h o
  let clear := fun a => s.circuit.evalClear gf192RingModel h.inputs a
  unless s.numWires == priv.size && clear priv do return false
  let step :: rest := o.in0.path | return false
  let changeWord := fun x : Aurora.Prelude.Hash256 => {x with w0 := x.w0 ^^^ 1}
  let changeIn := fun x => clear (wires d h {o with in0 := x})
  let sibling := {step with a := changeWord step.a}
  if changeIn {o.in0 with path := sibling :: rest} then return false
  if changeIn {o.in0 with leafIdx := o.in0.leafIdx ^^^ 1} then return false
  if changeIn {o.in0 with spendKey := changeWord o.in0.spendKey} then return false
  if clear (wires d h {o with out0 := {o.out0 with owner := changeWord o.out0.owner}}) then
    return false
  let repeated := {h with nf1 := h.nf0}
  if (AuthenticatedPacked.statement d repeated).circuit.evalClear gf192RingModel repeated.inputs priv then return false
  let k := laneOff d
  let bad := priv.set! (k+511) ⟨1,1,0⟩
  unless clear bad do return false
  let prev := lanePrev s (laneRoot s ⟨bad,⟨1,2,3,4,5,6⟩⟩)
  let check : Aurora.Proof.ProvableCircuit.ProvableCircuit GF192Word :=
    ⟨laneRows prev k 9 false (readLow64 (lowTable prev k 9 bad)),27⟩
  if check.evalClear gf192RingModel h.inputs bad then return false
  -- Corrupted byte-shift in the child bank (`x >>> 8` and `x <<< 56`)
  let c := k + 512
  let badShiftR := priv.set! (c + 512) (laneWord ((priv[c + 512]?.getD gf192Zero).w0 ^^^ 1))
  let badShiftL := priv.set! (c + 1024) (laneWord ((priv[c + 1024]?.getD gf192Zero).w0 ^^^ ((1 : UInt64) <<< 56)))
  if clear badShiftR || clear badShiftL then return false
  let prevR := lanePrev s (laneRoot s ⟨badShiftR, ⟨1,2,3,4,5,6⟩⟩)
  let checkR : Aurora.Proof.ProvableCircuit.ProvableCircuit GF192Word :=
    ⟨laneRows prevR c 9 true (readLow64 (lowTable prevR c 9 badShiftR)), 27⟩
  if checkR.evalClear gf192RingModel h.inputs badShiftR then return false
  let prevL := lanePrev s (laneRoot s ⟨badShiftL, ⟨1,2,3,4,5,6⟩⟩)
  let checkL : Aurora.Proof.ProvableCircuit.ProvableCircuit GF192Word :=
    ⟨laneRows prevL c 9 true (readLow64 (lowTable prevL c 9 badShiftL)), 27⟩
  if checkL.evalClear gf192RingModel h.inputs badShiftL then return false
  return true

/-- End-to-end `AuthenticatedPacked.prove`/`verify` regression at `d = 4, q = 4`
covering valid acceptance, corrupted Merkle sibling rejection, corrupted
child byte-shift rejection (`x >>> 8` and `x <<< 56`), and corrupted
`LaneHeader` plane-frame rejection. -/
private def packedPoolAuthProofCheck : Bool := Id.run do
  let some (h, o) := sample 4 | return false
  let salt : Digest384 := ⟨0x246, 0x8ac, 0xe02, 0x468, 0xace, 0x135⟩
  let some raw := AuthenticatedPacked.prove 4 h o salt 4 | return false
  unless AuthenticatedPacked.verify 4 h raw 4 do return false
  let step :: rest := o.in0.path | return false
  let badSib : Aurora.Protocol.CustodyAndSettlement.Pool5QuadStep :=
    { step with a := { step.a with w0 := step.a.w0 ^^^ 1 } }
  if (AuthenticatedPacked.prove 4 h { o with in0 := { o.in0 with path := badSib :: rest } } salt 4).isSome then
    return false
  let s := AuthenticatedPacked.statement 4 h 4
  let priv := wires 4 h o
  let c := laneOff 4 + 512
  let badSpareShiftR := priv.set! (c + 512 + 511) (laneWord 1)
  let badSpareShiftL := priv.set! (c + 1024 + 511) (laneWord ((1 : UInt64) <<< 56))
  unless s.circuit.evalClear gf192RingModel h.inputs badSpareShiftR do return false
  unless s.circuit.evalClear gf192RingModel h.inputs badSpareShiftL do return false
  if (proveLaneBytes (Packed.exponent 4) s (laneOff 4) ⟨badSpareShiftR, salt⟩).isSome then
    return false
  if (proveLaneBytes (Packed.exponent 4) s (laneOff 4) ⟨badSpareShiftL, salt⟩).isSome then
    return false
  let badOrdHdr := raw.set! 0 ((raw[0]?.getD 0) ^^^ 1)
  let badChildHdr := raw.set! 1536 ((raw[1536]?.getD 0) ^^^ 1)
  if AuthenticatedPacked.verify 4 h badOrdHdr 4 then return false
  if AuthenticatedPacked.verify 4 h badChildHdr 4 then return false
  return true

end

section
open Aurora.Proof.TealLayout Aurora.Proof.JaggedLayout Aurora.Hardware.Teal

private def layoutCheck : Bool :=
  let empty : F2Rect 2 0 := fun _ _ => false
  let col : F2Rect 2 1 := fun _ _ => true
  let rhs : F2Rect 2 1 := fun i _ => i.val == 0
  let u : F2Rect 2 4 := fun i j => i.val == j.val
  let v : F2Rect 1 4 := fun _ j => j.val == 2
  let e3 := fun j : Fin 4 => j.val == 3
  let high : F2Rect 4 2 := fun i j => i.val == j.val + 2
  let low : F2Rect 4 2 := fun i j => i.val == j.val
  let src : F2DistributedLayout 2 2 0 0 4 := ⟨low,high,fun _ j => Fin.elim0 j,fun _ j => Fin.elim0 j⟩
  let dst := { src with regCols := high, thrCols := low }
  (f2SolveRect empty (fun _ (_ : Fin 1) => false)).isSome &&
    (f2SolveRect empty rhs).isNone && (f2SolveRect col empty).isSome &&
    (f2SolveRect col rhs).isNone && (f2SolveRect col col).isSome &&
    isSurjectiveLayout broadcastSurjectiveDemoLayout &&
    contiguityWidth broadcastSurjectiveDemoLayout == 4 && contiguityBits threadFlippedLayout == 0 &&
    bankSplitFactor 0 2 == 1 && bankSplitFactor 2 4 == 4 &&
    checkTwoPhaseComplement u v (twoPhaseComplement u v) &&
    !checkTwoPhaseComplement u v [u 0, u 1] &&
    !checkTwoPhaseComplement u v [v 0, e3] && !checkTwoPhaseComplement u v [e3] &&
    shuffleRounds src dst == 4 && shuffleRounds dst src == 4 &&
    !canLowerViaWarpShuffle warpShuffleSrcLayout crossWarpDstLayout &&
    (List.finRange 4).map (fun i => crossWarpDstLayout.thrCols i 1) == [false,false,false,true] &&
    (List.finRange 4).map (fun i => crossWarpDstLayout.wrpCols i 0) == [false,false,true,false]

private def accessCheck : Bool :=
  let colliding : ChainStepSpec := ⟨.move, [2],
    [⟨1,7,[0],true,[]⟩, ⟨2,7,[0],true,[]⟩]⟩
  let ambiguous : ChainStepSpec := ⟨.move, [2],
    [⟨1,7,[0],true,[]⟩, ⟨1,8,[0],true,[]⟩]⟩
  let readBack : ChainStepSpec := ⟨.unary, [2], [⟨1,7,[0],false,[]⟩]⟩
  let badAxis : ChainStepSpec := ⟨.move, [2], [⟨1,7,[1],true,[]⟩]⟩
  -- The projection reverses the placement axes. At depth one only the
  -- second logical coordinate can disappear from a private allocation.
  let shifted : TealAccess := ⟨3,8,[1,0],true,[2,1]⟩
  let writer : ChainStepSpec := ⟨.move,[2,3],[shifted]⟩
  let event : ChainEvent := (0,[1,2],shifted)
  tealPloc [3] 1 [writer] event == (8,[4,2]) &&
    tealPloc [] 1 [writer] event == (8,[4]) &&
    !sameEvent event (0,[1,1],shifted) &&
    !chainBefore 1 0 [1,0] 1 [0,1] && !chainBefore 1 1 [0,0] 0 [0,1] &&
    chainBefore 1 1 [0,0] 1 [0,1] &&
    checkChainFusionLegal [6] 1 tealFig9GemmChain &&
    !checkChainFusionLegal [6] 2 tealFig9GemmChain &&
    !checkChainFusionLegal [] 0 [colliding, readBack] &&
    !checkChainFusionLegal [] 0 [ambiguous, readBack] &&
    !checkChainFusionLegal [] 0 [badAxis, readBack] &&
    !checkChainFusionLegal [] 1 (recycledBufferChain false) &&
    checkChainFusionLegal [] 1 (recycledBufferChain true) &&
    checkChainFusionLegal [TealMemSpace.lds.id] 1 [(lift .scan 2 3 1 1).step] &&
    tealOperandBase mfmaAgprTileSpec (fun u => 3072 + u) id 1024 == some 48 &&
    (tealOperandBase mfmaAgprTileSpec (fun u => if u == 1023 then 64 + u else u) id 1024).isNone &&
    (tealOperandBase mfmaAgprTileSpec (· + 1) id 64).isNone

private def flightCheck : Bool := Id.run do
  let init := start 7 1
  let sm := TealMemSpace.smem.id
  let ld := TealMemSpace.lds.id
  let some first := issue init (lift .move 1 1 1 1) 0 | return false
  let some both := issue first (lift .move 1 1 1 1 (dst := .lds)) 1 | return false
  let some out := issue both (lift .contract 1 1 1 1 true) 1 | return false
  let untouched := issue first (lift .scan 1 1 1 1) 1
  let duplicates := stepTokenState init.tokens (.commit [ld,ld] 1)
  let grouped := runTokenOps init.tokens (fig22Grouped ++ [.waitRemain 8])
  let interleaved := runTokenOps init.tokens (fig22Alternating ++ [.waitRemain 8])
  let partialTx : MBarrierState := ⟨false,5,2,7⟩
  return (stepMBarrier partialTx (.arrive 4)).isNone &&
    (stepMBarrier partialTx (.wait false)).isNone &&
    (runMBarrier partialTx [.arrive 3, .wait true]).isNone &&
    decide (runMBarrier partialTx [.arrive 3, .wait false] = some ⟨true,0,0,8⟩) &&
    decide (execute init (prefetchChain 1 1) = some out) &&
    both.tokens.pending == [(8,[sm]),(9,[ld])] &&
    out.tokens.front == 8 && out.tokens.pending == [(9,[ld]),(10,[TealMemSpace.agpr.id])] &&
    out.tokens.ready sm && !out.tokens.ready ld &&
    (issue both (lift .contract 1 1 1 1 true) 2).isNone &&
    decide (untouched = some first) &&
    duplicates.inFlight == 1 && !duplicates.ready ld && (stepTokenState duplicates .waitAll).ready ld &&
    grouped.ready 0 && !interleaved.ready 0 && (stepTokenState interleaved (.waitRemain 1)).ready 0
end

open Aurora.HolMeta in
private def sharedArticleCheck : Bool :=
  let f := Term.const [102] (.arr .bool (.arr .bool .bool))
  let p := Term.var [112] .bool
  let t := (List.range 24).foldl (fun x _ => .app (.app f x) x) p
  (replay [] [.assume t, .keep 0]).isSome &&
    (replay [] [.assume (.app t p), .keep 0]).isNone &&
    (Term.defined [1] (.abs [112] .bool t)).wf &&
    !(Term.abs [112] .bool (.defined [1] t)).wf

open Aurora.OS.Storage in
private def storageCheck : Bool := Id.run do
  let m := reboot ⟨true,true⟩ (formatted 4) .ok
  let (a, true) := appendStage m 1 1 0 0 [] .ok .afterFua | return false
  let (b, true) := appendStage a 2 1 0 0 [] .ok .afterFua | return false
  let some old := a.seal.current[0]? | return false
  let q := stage0 b 3 1 0 0 []
  let bad := flush b q (.miswrite old.lba)
  let (cut, ok) := appendStage b 4 1 1 0 [] .ok .beforeFlush
  let (reject, accepted) := appendStage b 5 1 14 0 [] .ok .afterFua
  -- Reusing the previous row must respect shape even when the flattened
  -- symbol stream and the stored header both agree with the original.
  let first := rowPage m 7 0 []
  let second := rowPage m 7 1 []
  let manifest : Anchor := ⟨1,1,#[first.header,second.header],[]⟩
  let two := install m.disk 6 #[first,second]
  let altered := install two 7 #[{ second with row := [[]] }]
  let wrongDomain := { manifest with history := [{ second.header with domain := 8 }] }
  let wrongKind := { manifest with history := [{ second.header with kind := .journal }] }
  return manifest.valid two && !manifest.valid altered &&
    !wrongDomain.valid two && !wrongKind.valid two &&
    b.seal.valid b.disk && !b.seal.valid bad.disk &&
    !ok && !cut.online && cut.zone.wp == 4 && !accepted && reject.online && reject.zone.wp == 2

open Aurora.Hardware in
private def delayCheck : Bool :=
  let g : AnvilEventGraph := [⟨0,1,.fixedDelay 0⟩, ⟨1,0,.dynamicHandshake 0 1 3⟩]
  checkAnvilPath g 0 0 0 0 && !checkAnvilPath g 0 1 0 1 &&
    checkAnvilPath g 0 2 0 3 && !checkAnvilPath g 0 3 0 4 &&
    checkAnvilPath g 0 4 0 6 && !checkAnvilPath g 2 5 0 0

@[macro_inline] private def privateLadderOrderAuditCheck : Bool :=
  Aurora.Protocol.Markets.VolePrivateLadderOrderProof.privateLadderOrderAuditCheck
    (Aurora.Proof.VoleInTheHead.Example.seeds 26)

set_option compiler.extract_closed false in
@[noinline] private def auditVoleOrders : IO Unit := do
  assertCheck "Funded 128-tick VOLE orders bind side, limit, demand, lot ceiling and non-overflowing escrow"
    (Aurora.Protocol.Markets.VoleCompactOrderProof.audit (Aurora.Proof.VoleInTheHead.Example.seeds 26))
  assertCheck "Zero-leak private-escrow 128-tick ladder orders verify side, limit, lots, 31x7-bit arithmetic and demand curve"
    privateLadderOrderAuditCheck
  for (label, ok) in Aurora.Proof.VoleInTheHead.Example.runChecks () do
    assertCheck label ok

open Aurora.Surface.OpticVerifier in
/-- Entry point for `aurora-audit`. -/
def main : IO Unit := do
  IO.println "=== Aurora & Aul4 Sovereign Lean 4.37.1 Audit ==="
  IO.println "Allowed Prop axioms   : [propext, Classical.choice, Quot.sound]"
  IO.println "Rejected trust hooks  : [sorryAx, Lean.ofReduceBool, Lean.ofReduceNat, Lean.trustCompiler]"

  assertCheck "Packed Pool5 spends, recipients, index, siblings and lane ranges at depths 4 and 16"
    (packedPoolCheck 4 && packedPoolCheck 16)
  assertCheck "AuthenticatedPacked Pool5 proof bytes, Merkle sibling, byte-shift and lane-header checks (d = 4, q = 4)"
    packedPoolAuthProofCheck

  assertCheck "Rectangular layouts, empty dimensions, inconsistent rows and unequal phase ranks" layoutCheck
  assertCheck "Teal fusion checks projection bounds, simultaneous writes and operand slots" accessCheck
  assertCheck "Teal FIFO waits, empty scans and repeated buffer IDs" flightCheck
  assertCheck "OpenTheory shared applications and closed definitions" sharedArticleCheck
  assertCheck "Indexed readback rejects overwritten history and preserves reservations" storageCheck
  assertCheck "Anvil delay bounds respect fuel on a cycle" delayCheck

  -- 1. SkewRig & Mode checks
  let skewNonAssoc :=
    (FIPGrade.omega.mul .uniq).mul .omega == .bot &&
    FIPGrade.omega.mul (FIPGrade.uniq.mul .omega) == .omega
  let ghostIsolated :=
    !AuroraMode.CanFlowRuntime .G .L &&
    !AuroraMode.CanFlowRuntime .G .K &&
    !AuroraMode.CanFlowRuntime .G .M0 &&
    AuroraMode.CanFlowRuntime .G .G
  assertCheck "Shared cut and repeated binder depths" Aurora.MicroKernel.AuroracMicro.betaSharingCheck
  assertCheck "Typed cut and arithmetic producer safety" Aurora.MicroKernel.AuroracMicro.typedBetaCheck
  assertCheck "Sweep sharing and round exhaustion" Aurora.MicroKernel.AuroracMicro.sweepMemoCheck
  assertCheck "Scratch reservations before polynomial cancellation" Aurora.MicroKernel.AuroracMicro.ringPoolCheck
  assertCheck "Decoded conversion charges including refusals" Aurora.MicroKernel.AuroracMicro.replayWorkCheck
  assertCheck "Bytecode lowering and rejected mutations" Aurora.Core.IncrementalReplay.passChecks
  assertCheck "Compiled plans across IPC edits" Aurora.Core.IncrementalReplay.IPC.liveCheck
  assertCheck "Certified IPC stores track the machine state" Aurora.Rewrite.AurmCertEmit.ipcStateCheck
  assertCheck "Encoded widths and executed commitment branches" Aurora.Core.Syntax.scalarWidthCheck
  assertCheck "Single use on the executed path" Aurora.Core.Syntax.exactPathCheck
  assertCheck "Framed public admission respects refill, space and memory meter"
    (Aurora.OS.publicAdmissionCheck Aurora.Core.IncrementalReplay.IPC.demoState)
  assertCheck "SkewRig closure_lock & non-associativity (.omega * .uniq * .omega)" skewNonAssoc
  assertCheck "Multiple clocks recover both stream prefixes" GuardedClock.clockSectionChecks
  assertCheck "Command replacement, stale slot, sibling and re-entry" GuardedClock.stepWorldChecks
  assertCheck "Alternating replies and both exhaustion cases" Aurora.Link.alternatingLinkCheck
  assertCheck "Successor labels, write bounds and replay charge" Judge.CapJudgeGate.successionChecks
  assertCheck "Strict and lazy cut reads and sealed definitions" controlledCutCheck
  assertCheck "Object descriptors, controlled conversion and literal separation" Judge.ObjectRules.registrySmoke
  assertCheck "Object rule admission branches, grade gates and free-head classification"
    Aurora.Testing.JudgeBook.objectAdmissionChecks
  assertCheck "Mapped budgets and semantic refusal" Aurora.Testing.JudgeBook.upgradeChecks
  assertCheck "Readback version, layout, CRC and circuit replay" Aurora.Testing.JudgeBook.readbackChecks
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

  assertCheck "SV39 load alias cannot write a read-only leaf" Aurora.Tactic.SymWpClients.aliasCheck
  assertCheck "Attenuated IPC interrupt and effect-free retry" Aurora.Tactic.SymWpClients.interruptCheck
  assertCheck "Park, acknowledge, reject stale IPC and reap DMA buffers" Spatial.splitIpcCheck
  assertCheck "IPC copy retires two pad tickets for the old and new values"
    (Spatial.ipcPadCheck &&
      !Spatial.ipcPadCheckRun ⟨0,1,3,0,0⟩ 0 false Spatial.ipcInitial &&
      !Spatial.ipcPadCheckRun ⟨0,0,3,0,0⟩ 0 true Spatial.ipcInitial)
  assertCheck "Private copy leaves public memory unchanged" Spatial.privateCopyCheck
  assertCheck "Two loop writes and commitments at phases 7 and 10" Spatial.counterLoopAudit

  assertCheck "RV64 unified run of 6000 steps and its prefixes match the step machine" rv64RunCheck
  assertCheck "RV64 misaligned/subword stores, backward branches, traps, out-of-meter & runRv64SailInstrs" rv64BoundaryCheck
  assertCheck "ZODA bounded-distance decoding & checkCandidateFast agree at e=t vs e=t+1 (FFT & Horner)" zodaBoundaryCheck
  assertCheck "VeriFssDoram commitPath vs commitPathFast agree across same, root-sibling & max leaves" doramBoundaryCheck
  assertCheck "Noisy packed lookup accepts the record and rejects a modified limb" packedReplyCheck
  assertCheck "Two quorums open the same forced name and verify its preceding gap" thresholdGapCheck
  assertCheck "Punctured recovery ticket is unavailable after restart" ticketRecoveryCheck
  assertCheck "Guardian quorum checks distinct seats, commitments and profile high bits" guardianCheck
  assertCheck "Sealed FIFO threshold opening settles atomically through signed market clearing and Pool5"
    Aurora.Protocol.CustodyAndSettlement.ChainSealed.SealedFifoMarketExample.sealedFifoMarketAuditCheck
  assertCheck "FIFO migration preserves the fill, refund, independent claims and prior consumption"
    Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Example.audit
  assertCheck "Compact FIFO receipts issued before migration collect once after installation"
    Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt.Demo.audit
  assertCheck "FIFO recovery acknowledges a lost reply after the other holder collects"
    Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt.Demo.journalAudit
  assertCheck "The second signed FIFO batch requires both grants, fresh shares and the new collateral lock"
    Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt.NextBatch.audit
  assertCheck "FIFO signed funding spends the original Pool5 note and installs its replacement"
    Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt.Funded.audit
  assertCheck "Signed FIFO settlement advances while old receipts keep their payment status"
    Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt.Demo.extensionAudit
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
  assertCheck "Embedded programs: one handle per raw program, shared subterms, three separated pairs"
    camIdentityCheck
  assertCheck "MXFP4 sparse MoE Fiat-Shamir accepts honest and inactive-NaN proofs and rejects tampered tiles"
    Aurora.Exec.CatgradMosaicMxfp4.catgradFS384AuditCheck
  auditVoleOrders
  assertCheck "Five single-opening withdrawals share four merges, 33,744 to 10,104 proof bytes"
    (Aurora.Proof.VirtualSpartanMosaic.SingleAudit.checkTree false)
  assertCheck "Four gears share a sparse root, 33,480 to 9,840 proof bytes"
    (Aurora.Proof.VirtualSpartanMosaic.SingleAudit.checkTree true)
  assertCheck "Eight and sixteen public words merge under one registered key"
    (Aurora.Proof.VirtualSpartanMosaic.SingleAudit.wideTree 8 16)
  assertCheck "Per-word Mosaic withdrawal compatibility and two-key sparse sumcheck"
    Aurora.Proof.ArbitraryVkTreePcd.Regression.checkArbitraryVkTreePcd
  for (m,expected) in [(8,43456),(16,81536)] do
    let (old,compact,ok) := Aurora.Proof.VirtualSpartanMosaic.SingleAudit.measure m
    assertCheck s!"Spartan {m} ports, {old} to {compact} bytes, one WHIR opening and tamper checks"
      (ok && old == expected && compact == 5640)
  assertCheck "Tree merge replay distinguishes different frames and accounts for repeated queries"
    Aurora.Proof.ArbitraryVkTreePcd.Regression.checkTreeRomBridge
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
  assertCheck "Dealerless 3-party RSS preprocessing, ZLSTK001 wire round-trip and 48-order zero-leak clearing"
    Aurora.Protocol.Markets.DealerlessTrioFlowClearing.dealerless48OrderAuditCheck
  assertCheck "Dealerless (2,5) RSS to seats 1, 3, 4, stock round-trip, 48-order clearing and dispute replay"
    (Aurora.Protocol.Markets.DealerlessGeneralRssClearing.dealerlessGeneralRssAuditCheck 0)
  assertCheck "Active 1-malicious Compare-View MAC, Beaver sacrifice, F_Q1 daBit batch check and recipientView privacy"
    Aurora.Protocol.Markets.DealerlessTrioActiveSoundness.dealerlessActiveSoundnessAuditCheck

  IO.println "=== ALL EXECUTABLE AUDITS PASSED ==="

end Aurora.AuditMain

/-- Executable entry point exported to Lake. -/
def main : IO Unit := Aurora.AuditMain.main

end
