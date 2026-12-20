module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Surface.TermElab
public import Aurora.Surface.OpticVerifier
public import Aurora.Surface.CamPublic
public import Aurora.Surface.ProtocolArena
public import Aurora.Surface.CamEval
public import Aurora.Surface.VerifierCompile
public import Aurora.Surface.WitnessVerifier
public import Aurora.Surface.WordIntern

/-!
# Checked surface programs

The term elaborator returns a phase-indexed intrinsic term. The annotated
arena and the arithmetic verifier consume this same derivation. The former
preserves binding scopes and secrecy. The latter specializes the returned
word, checking the claim on an input tape in parameter order.
-/

public section

namespace Aurora.Surface.Core

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Core.ABT

open Aurora.Core.ArenaDecoder

/-- Typecheck the named surface before allocating. Ill-typed input, a
malformed binding or exhausted CAM capacity produces no handle. -/
@[expose] def internSurfToCam (arena : HomoiconicArena) (φ : PhiScope) (t : SurfTerm) :
    Option (HomoiconicArena × CamHandle) :=
  if arena.checkHomoiconicArenaValid then
    match elabSurfTerm φ t with
    | .ok e => internTermToCam arena e.term
    | .error _ => none
  else none

@[expose] def elabSurfToCam (φ : PhiScope) (t : SurfTerm) :=
  internSurfToCam .empty φ t

/-- Read bit 5 in constant time on a validated resident arena. A missing
slot returns none. Validation is done on entry to `internSurfToCam`. -/
@[expose] def rootHidden? (pair : HomoiconicArena × CamHandle) : Option Bool :=
  pair.1.summaries[pair.2.toNat]?.map fun summary =>
    (CamSummary64v2.ofWord64 summary.toWord64).hasHid

theorem internSurfToCam_secret_sets_hasHid {A : HomoiconicArena}
    (valid : A.Valid) {φ t e} (checked : elabSurfTerm φ t = .ok e)
    (secret : camSecret e.term = true)
    (room : A.nodes.size + nodeCount24 (termCamTree e.term).val < 2147483648) :
    (internSurfToCam A φ t).bind rootHidden? = some true := by
  obtain ⟨B, h, interned, _⟩ := internTermToCam_total valid e.term room
  obtain ⟨s, hit, _, bit⟩ := internTermToCam_secret_sets_hasHid valid interned secret
  simp only [internSurfToCam, (HomoiconicArena.checkHomoiconicArenaValid_iff _).mpr valid,
    ↓reduceIte, checked, interned, Option.bind_some, rootHidden?, hit,
    Option.map_some, bit]

/-- Closed regression programs include the binder and its live read. -/
@[expose] def secretCommit : SurfTerm :=
  .shiftCommit .blindedTwoParty 0x1001 "c" .lin .hid .word64 (.litWord64 42)
    (.ret (.readCell "c"))

@[expose] def secretNeed : SurfTerm :=
  .letNeed "x" .lin .hid .word64 (.litWord64 42) (.ret (.var "x"))

theorem secretCommit_hasHid : (elabSurfToCam [] secretCommit).bind rootHidden? = some true :=
  internSurfToCam_secret_sets_hasHid HomoiconicArena.empty_valid
    (φ := []) (t := secretCommit) rfl rfl (by decide)

theorem secretNeed_hasHid : (elabSurfToCam [] secretNeed).bind rootHidden? = some true :=
  internSurfToCam_secret_sets_hasHid HomoiconicArena.empty_valid
    (φ := []) (t := secretNeed) rfl rfl (by decide)

/-- Secret control contributes even when both arms return a public literal. -/
theorem secretMux_hasHid :
    let φ : PhiScope := [("test", .bool, .hid)]
    let t := SurfTerm.ifMux (.var "test") (.ret (.litWord64 1)) (.ret (.litWord64 2))
    (elabSurfToCam φ t).bind rootHidden? = some true := by
  dsimp only
  apply internSurfToCam_secret_sets_hasHid HomoiconicArena.empty_valid rfl rfl
  decide

theorem subFIP_witness : FIPGrade.SubFIP .lin .linExact := by decide

/-! ## Grade safety, secrecy and execution -/

/-- **Zero/Bot Runtime Grade Rejection (`elabSurfTerm_zero_grade_rejected`):**
Attempting to bind `.zero` or `.bot` in runtime `letNeed` or `shiftCommit` unconditionally fails
elaboration (`Except.error`). -/
theorem elabSurfTerm_zero_grade_rejected
    (φCtx : PhiScope) (holder : CommitHolder) (tag : UInt64)
    (name : String) (sec : SecrecyLabel) (ty : SurfTy) (rhs : SurfExpr) (body : SurfTerm) :
    (elabSurfTerm φCtx (.letNeed name .zero sec ty rhs body)).isOk = false ∧
    (elabSurfTerm φCtx (.letNeed name .bot sec ty rhs body)).isOk = false ∧
    (elabSurfTerm φCtx (.shiftCommit holder tag name .zero sec ty rhs body)).isOk = false ∧
    (elabSurfTerm φCtx (.shiftCommit holder tag name .bot sec ty rhs body)).isOk = false := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- A direct hidden parameter read cannot initialize a public persistent binding.
The elaborator separately checks labels on need and commit bindings, mux guards,
memory handles, addresses, stored words and both sides of a demand check. This theorem
covers the direct `let_phi` case for every type. -/
theorem elabSurfTerm_hid_to_pub_rejected
    (φCtx : PhiScope) (hidName outName : String) (hidTy : SurfTy) (body : SurfTerm) :
    (elabSurfTerm ((hidName, hidTy, .hid) :: φCtx)
      (.letPhi outName hidTy (.ret (.var hidName)) body)).isOk = false := by
  have headVar : elabSurfVar ((hidName, hidTy, .hid) :: φCtx) [] hidName =
      .ok ⟨hidTy, .hid, [], .phiVar (.here rfl) .nil⟩ := by
    simp [elabSurfVar, lookupDeltaScope, lookupPhiScope, Bind.bind, Except.bind]
    rfl
  let ctx := (hidName, hidTy, SecrecyLabel.hid) :: φCtx
  have lhs : elabSurfTermAux (.ret (.var hidName)) ctx [] 0 =
      .ok ⟨hidTy, .hid, [], 0, Nat.le_refl 0, .ret (Nat.le_refl 0) (.phiVar (.here rfl) .nil)⟩ := by
    change ((elabSurfVar ctx [] hidName).bind (fun r => .ok
      (⟨r.ty, r.sec, r.demands, 0, Nat.le_refl 0, .ret (Nat.le_refl 0) r.expr⟩ : ElabTermRes ctx [] 0))) = _
    rw [show elabSurfVar ctx [] hidName = _ from headVar]
    rfl
  have bad : elabSurfTermAux (.letPhi outName hidTy (.ret (.var hidName)) body) ctx [] 0 =
      .error s!"secrecy violation in let_phi '{outName}'" := by
    change elabLetPhi outName hidTy (elabSurfTermAux (.ret (.var hidName)))
      (elabSurfTermAux body) ctx [] 0 = _
    unfold elabLetPhi
    rw [lhs]
    rfl
  unfold elabSurfTerm elabSurfTermAt
  unfold ctx at bad
  rw [bad]
  rfl

/-- A public load cannot launder a preceding hidden store. -/
theorem elabSurfTerm_hid_capStore_to_pub_capLoad_rejected :
    elabSurfTerm [("k", .word64, .hid)]
      (.capStore 7 7 (.litCap 1 7 3) (.litAddr 4096) (.var "k") 8
        (.capLoad 7 7 (.litCap 1 7 1) (.litAddr 4096) 8 "x" .lin (.ret (.var "x")))) =
      .error "secrecy violation in cap_store: stored value must be @Pub" := rfl

/-- The public trap on a failed demand check cannot inspect a hidden plug. -/
theorem elabSurfTerm_hid_fillCut_plug_rejected :
    elabSurfTerm [("half", .coCut .word64 .word64, .pub), ("k", .word64, .hid)]
      (.fillCut (.var "half") (.var "k") "p" "n" .lin .lin
        (.ret (.add64 (.var "p") (.var "n")))) =
      .error "secrecy violation in fill_cut: plug expression must be @Pub to prevent demand-trap leakage" := rfl

theorem elabSurfTerm_hid_fillCut_demand_rejected :
    elabSurfTerm [("half", .coCut .word64 .word64, .hid)]
      (.fillCut (.var "half") (.litWord64 8) "p" "n" .lin .lin
        (.ret (.add64 (.var "p") (.var "n")))) =
      .error "secrecy violation in fill_cut: half-cut demand must be @Pub to prevent demand-trap leakage" := rfl

/-- Reusing an index requires a new generation, even in a different mux arm. -/
theorem elabSurfTerm_duplicate_parkCut_slot_rejected :
    let t := fun gen => SurfTerm.ifMux (.litBool true)
      (.parkCut 9 9 0 .word64 (.litWord64 1)) (.parkCut 9 gen 1 .word64 (.litWord64 2))
    elabSurfTerm [] (t 9) = .error s!"duplicate park_cut slot ({(9 : Nat)}, {(9 : Nat)})" ∧
    checkUniqueParkSlots (t 10) = .ok [(9, 9), (9, 10)] ∧
    (elabSurfTerm [] (t 10)).isOk = true := ⟨rfl, rfl, rfl⟩

theorem elabSurfTerm_coCut_uniq_rejected :
    let half := SurfTy.coCut .word64 .word64
    let check := fun body => elabSurfTerm [("half", half, .pub)]
      (.letNeed "h" .uniq .pub half (.var "half") body)
    (check (.ifMux (.litBool true) (.ret (.consumeUniq "h"))
      (.parkCut 9 9 0 .word64 (.litWord64 0)))).isOk = false ∧
    (check (.ret (.var "h"))).isOk = false := ⟨rfl, rfl⟩

/-- Under a linear supply the consuming arm reads h normally. The joined
demand fails exactly at the binder, independently of the guard value. -/
theorem elabSurfTerm_coCut_branch_drop_rejected :
    let half := SurfTy.coCut .word64 .word64
    let use := SurfTerm.ret (.var "h")
    let check := fun g other => elabSurfTerm [("half", half, .pub)]
      (.letNeed "h" g .pub half (.var "half") (.ifMux (.litBool true) use other))
    check .linExact (.parkCut 9 9 0 .word64 (.litWord64 0)) =
      .error "exact binding 'h' must be used once" ∧
    (check .linExact use).isOk = true ∧ (check .lin use).isOk = true := ⟨rfl, rfl, rfl⟩

/-- The same supply policy covers committed cells and both resumed slots
when their contents are themselves pending cuts. -/
theorem elabSurfTerm_exact_commit_and_fill_grades :
    let t := SurfTy.coCut .word64 .word64
    let commit := fun g => elabSurfTerm [("h", t, .pub)]
      (.shiftCommit .localProver 1 "c" g .pub t (.var "h") (.ret (.readCell "c")))
    let fill := fun gp gn => elabSurfTerm [("h", .coCut t t, .pub), ("k", t, .pub)]
      (.fillCut (.var "h") (.var "k") "p" "n" gp gn (.ret (.pair (.var "p") (.var "n"))))
    (commit .uniq).isOk = false ∧ (commit .lin).isOk = true ∧
    (fill .uniq .lin).isOk = false ∧ (fill .lin .uniq).isOk = false ∧
    (fill .lin .linExact).isOk = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem elabSurfTerm_cap_id_bounds :
    let cap := fun n b => (elabSurfTerm [] (.ret (.litCap n b 3))).isOk
    cap (2 ^ 64) 0 = false ∧ cap 0 (2 ^ 64) = false ∧
    cap (2 ^ 64 - 1) (2 ^ 64 - 1) = true := ⟨rfl, rfl, rfl⟩

/-- **Exact-Once Linearity Enforcement (`elabSurfTerm_linExact_enforced`):**
1. Silently dropping a `linExact` binding fails elaboration (`Except.error`);
2. Duplicating a `linExact` binding across both sides of `+64` fails elaboration (`Except.error`). -/
theorem elabSurfTerm_linExact_enforced :
    (elabSurfTerm []
      (.letNeed "x" .linExact .pub .word64 (.litWord64 7) (.ret (.litWord64 0)))).isOk = false ∧
    (elabSurfTerm []
      (.letNeed "x" .linExact .pub .word64 (.litWord64 7) (.ret (.add64 (.var "x") (.var "x"))))).isOk = false := by
  exact ⟨rfl, rfl⟩

/-- **`.coCut` Exact-Once Grade Enforcement (`elabSurfTerm_coCut_forbids_omega`):**
Attempting to bind a parked subtractive half-cut `.coCut` at duplicable grade `.omega` is
statically rejected by `surfAllowsRuntimeGrade`. -/
theorem elabSurfTerm_coCut_forbids_omega
    (φCtx : PhiScope) (name : String) (posA negB : SurfTy) (rhs : SurfExpr) (body : SurfTerm) :
    (elabSurfTerm φCtx (.letNeed name .omega .pub (.coCut posA negB) rhs body)).isOk = false := by
  rfl

/-- **`.uniq` Exclusive Double-Consume Rejection (`elabSurfTerm_uniq_double_consume_rejected`):**
Consuming a `.uniq`-graded binding twice via `consumeUniq` produces `.uniq.add .uniq = .bot` and
statically fails elaboration (`Except.error`). -/
theorem elabSurfTerm_uniq_double_consume_rejected :
    (elabSurfTerm []
      (.letNeed "u" .uniq .pub .word64 (.litWord64 9)
        (.ret (.add64 (.consumeUniq "u") (.consumeUniq "u"))))).isOk = false :=
  rfl

/-- The word verifier still accepts a public argument and a ground word.
It can forward a full wire, but only literals can be narrowed statically. -/
theorem word_projection_inputs_and_widths :
    let t : Term stdAlgSig [(.word 64, .pub)] [] 0 0 (.word 64) .pub :=
      .ret (Nat.le_refl _) (.phiVar (.here rfl) .nil)
    let k : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
      .ret (Nat.le_refl _) (.litWord 37#64 .nil)
    (internWordResult 0 t).isSome = true ∧ (internWordResult 0 k).isSome = true ∧
    maskStaticWord .b8 (.bvar 0) = some (.bvar 0) ∧
    maskStaticWord .b1 (ABT.node (.Prim64 (.lit 0x1234)) .nil) = some (ABT.node (.Prim64 (.lit 0x34)) .nil) ∧
    maskStaticWord .b1 (.bvar 0) = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Check every supported wire operation on ordered operands. -/
theorem wordNodeOp_arithmetic :
    let bin := fun op => wordNodeOp (.opNode (.kernel (.Prim64 (.bin op))) [(0, 3), (0, 1)] 1 false)
    wordNodeOp (.bvar 3 false) = some (.loadInput 3) ∧
    wordNodeOp (.opNode (.kernel (.Prim64 (.lit 42))) [] 1 false) = some (.loadConst 42) ∧
    bin .add = some (.addWires 3 1) ∧ bin .sub = some (.subWires 3 1) ∧
    bin .mul = some (.mulWires 3 1) ∧ bin .bitXor = none ∧ bin .bitAnd = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Canonical sample surface program exercising `letPhi`, `shiftCommit`, `+64`, and `readCell`. -/
@[expose] def sampleCommitProg : SurfTerm :=
  .letPhi "x" .word64 (.ret (.litWord64 40))
    (.shiftCommit .localProver 0x1001 "c" .lin .pub .word64 (.add64 (.var "x") (.litWord64 2))
      (.ret (.readCell "c")))

/-- Canonical idle `MachineState` for surface execution witnesses. -/
@[expose] def sampleInitMachine : MachineState where
  pc            := 0#64
  regs          := fun _ => 0#64
  mem           := fun _ _ => 0#64
  transcript    := []
  squeezeCursor := 0
  meter         := 64

/-- Two open half-cuts consumed in sequence. The second plug depends on
the first resumption, so the payload and plug of each fill are observable. -/
@[expose] def sequentialFills (plug : UInt64) : SurfTerm :=
  .fillCut (.var "a") (.litWord64 plug) "x" "u" .lin .lin
    (.fillCut (.var "b") (.add64 (.var "x") (.var "u")) "y" "v" .lin .lin
      (.ret (.add64 (.var "y") (.var "v"))))

@[expose] def twoHalfScope : PhiScope :=
  [("a", .coCut .word64 .word64, .pub), ("b", .coCut .word64 .word64, .pub)]

@[expose] def twoHalfInputs : PhiEnv (Sig := stdAlgSig) (phiCtxOf twoHalfScope) :=
  .cons (ty := .coCut (.word 64) (.word 64)) (sec := .pub)
    (⟨1, 0, 10#64, 0, none, none, none⟩ : PendingCutVal (BitVec 64) (BitVec 64))
    (.cons (ty := .coCut (.word 64) (.word 64)) (sec := .pub)
      (⟨2, 0, 20#64, 0, none, none, none⟩ : PendingCutVal (BitVec 64) (BitVec 64)) .nil)

/-- Both paths consume both exact inputs and execute both resumptions. -/
theorem elabSurfTerm_sequential_fillCut_ifMux_eval (st : MachineState) :
    let runs := fun t (v : BitVec 64) =>
      match elabSurfTerm twoHalfScope t with
      | .ok r => match r.ty, r.sec, r.term with
        | .word64, .pub, term => (evalSem twoHalfInputs .nil st term).1 = .ok v st
        | _, _, _ => False
      | .error _ => False
    let mux := fun b => SurfTerm.ifMux (.litBool b) (sequentialFills 12) (sequentialFills 13)
    runs (sequentialFills 12) 42#64 ∧ runs (mux true) 42#64 ∧ runs (mux false) 43#64 :=
  ⟨rfl, rfl, rfl⟩

/-- **Well-Typed Surface Elaboration, `evalSem`, & `costStaticCircuit` Soundness (`elabSurfTerm_wellTyped_evalSem`):**
1. Every literal word program `.ret (.litWord64 v)` elaborates cleanly to a typed `Syntax.Term`
   evaluating under `evalSem` to `.ok v.toBitVec st` with `committedCells = 0`;
2. `sampleCommitProg` elaborates cleanly to a typed `Syntax.Term` whose `evalSem` evaluates to
   `42#64`, absorbs the live Fiat-Shamir commitment `[0x1001, 0, 42]`, and prices deterministically
   under `costStaticCircuit` (`committedCells = 1`, `maxDegree = 1`). -/
theorem elabSurfTerm_wellTyped_evalSem (v : UInt64) (st : MachineState) :
    (match elabSurfTerm [] (.ret (.litWord64 v)) with
     | .ok r =>
       (match r.ty, r.term with
        | .word64, t =>
          (evalSem .nil .nil st t).1 = .ok v.toBitVec st ∧
          (costStaticCircuit t).committedCells = 0
        | _, _ => False)
     | .error _ => False) ∧
    (match elabSurfTerm [] sampleCommitProg with
     | .ok r =>
       (match r.ty, r.term with
        | .word64, t =>
          (match (evalSem .nil .nil sampleInitMachine t).1 with
           | .ok outVal st' => outVal = 42#64 ∧ st'.transcript = [0x1001, 0, 42]
           | .trapped _ _ => False) ∧
          (costStaticCircuit t).committedCells = 1 ∧
          (costStaticCircuit t).maxDegree = 1
        | _, _ => False)
     | .error _ => False) := by
  constructor
  · exact ⟨rfl, rfl⟩
  · exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

end Aurora.Surface.Core

end
