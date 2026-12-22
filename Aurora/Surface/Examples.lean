module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public meta import Lean
public import Aurora.Surface.Core
public import Aurora.Target.ZeroGcC99Wasm
public import Aurora.Surface.Elab
public import Aurora.Surface.ProgramExamples
public import Aurora.Lithium.ObligationCone

/-!
# `Aurora.Surface.Examples` — End-to-End Live Tests for `aurora%`, `#aurora_module`, `#aurora_refine`, & Stratified Obligation Cones

Exercises the complete Brick B Deliverable 3 surface stack end-to-end inside Lean `v4.37.1`:
1. Live closed & open-`Φ` `aurora%` programs (`commit[local]`, `let_phi`, `need`, `cap_store`/`cap_load`,
   `cap_check`, `if_mux`, `park_cut`/`fill_cut`, `gf64` & `fp61` ring arithmetic) elaborating directly
   to kernel-typed `Aurora.Core.Syntax.Term`s with exact `evalSem`, `StepObs.memAccesses`, and
   `costStaticCircuit` verification;
2. Live `aurora_cam%` execution through the checked annotated arena;
3. Live `#aurora_module VaultSpec` & `#aurora_refine` with automatic `by auto_li` discharge and
   typed `?upgrade_hole` hole filling;
4. Live 3-level stratified `#aurora_module KernelTelescope` (`PteDisjointInv ← CapNodeInv ← SyscallSpec`
   + independent `TelemetrySpec`), proving `SpecMixinLayer` disjoint framing
   (`mixin_override_preserves_disjoint_cones`), transitive root-ancestor blocking preserving stored
   certificate metadata (`reopenOutline_blocked_exact` / `Obend.Slot`), and multi-candidate fallback
   resolution (`resolveOutlineCandidates_sound`).
-/

public section

namespace Aurora.Surface.Examples

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Core.Umem
open Aurora.Core.ABT
open Aurora.Lithium
open Aurora.Lithium.ObligationCone
open Aurora.Surface.Core
open Aurora.Surface.Elab

/-! ## 1. Live `aurora% { ... }` & Open-`Φ` Programs + Execution / Cost Proofs -/

/-- The inferred program `aurora% (x : pub gf64, y : pub gf64) { let s := x +r y; ret (s *r s) }`
shares the sum twice without a commitment. -/
theorem inferredSquare_expands :
    inferredSquare =
      (aurora% (x : pub gf64, y : pub gf64) {
        need s : omega pub gf64 := x +r y; ret (s *r s)
      }) := rfl

/-- The named source and its quoted core derivation agree on an open,
shared initializer. Both exact-use checking and public flow checking pass. -/
theorem inferredSquare_admitted :
    inferredSquare.exactBindings = true ∧ inferredSquare.isIfcSafe = true := by
  have h := elabSurfTerm_letInfer_sound
    (φ := [("x", .gf2_64, .pub), ("y", .gf2_64, .pub)]) (x := "s")
    (rhs := .ringAdd (.var "x") (.var "y"))
    (body := .ret (.ringMul (.var "s") (.var "s")))
    (e := ⟨.gf2_64, .pub, 0, 0, Nat.le_refl _, inferredSquare⟩) rfl
  exact ⟨h.1, h.2.1 rfl⟩

theorem inferredSecret_expands :
    (aurora% (k : hid gf64) { let x := k; ret x }) =
      (aurora% (k : hid gf64) { need x : lin hid gf64 := k; ret x }) := rfl

theorem inferredCut_expands :
    (aurora% (h : pub co_cut(word64, word64)) { let x := h; ret x }) =
      (aurora% (h : pub co_cut(word64, word64)) {
        need x : lin_exact pub co_cut(word64, word64) := h; ret x
      }) := rfl

#check_failure aurora% (h : pub co_cut(word64, word64)) { let x := h; ret 0#64 }
#check_failure aurora% (h : pub co_cut(word64, word64)) { let x := h; ret pair(x, x) }
#check_failure aurora% (h : pub co_cut(word64, word64), b : pub bool) {
  let x := h;
  if_mux b then { ret x } else { ret h }
}
#check_failure aurora% (x : pub gf64) { let x := x; ret x }

/-- Named-variable `let_phi` + `commit[local]` + `read_cell` program elaborated directly to a
real typed `Syntax.Term`. -/
def commitProg : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
  aurora% {
    let_phi x : word64 := ret 40#64;
    commit[local] c : lin pub word64 := x +64 2#64;
    ret (read_cell c)
  }

/-- Open-`Φ` `aurora% (x : pub word64, k : hid gf64) { ... }` program consuming both a `@Pub`
ambient word and a `@Hid` secret `GF(2^64)` key via blinded commitment. -/
def openPhiSecretProg :
    Term stdAlgSig [(.word 64, .pub), (.alg .gf2_64, .hid)] [] 0 0 (.alg .gf2_64) .hid :=
  aurora% (x : pub word64, k : hid gf64) {
    commit[local] publicInput : omega pub word64 := x;
    commit[blinded] c : lin hid gf64 := k +r gf64(3);
    ret (read_cell c)
  }

-- Exercise the parser and elaborator on both sides of the numeric bounds.
#check_failure aurora% { ret 18446744073709551616#64 }
#check_failure aurora_cam% { ret cap(1, 18446744073709551616, 3) }
#check_failure aurora% { ret cap(1, 7, 256) }
#check_failure aurora% { ret gf192(0, 0, 18446744073709551616) }
#check_failure aurora% { ret fp61(2287828610704211969) }
#check_failure aurora% { park_cut[1, 18446744073709551616, 0](word64, 0#64) }

theorem max_word_literal :
    (evalSem .nil .nil sampleInitMachine (aurora% { ret 18446744073709551615#64 })).1 =
      .ok 0xffffffffffffffff#64 sampleInitMachine := rfl

#check_failure aurora% (k : hid word64) {
  cap_store[7, 7](cap(1, 7, 3), addr(4096), k, 8);
  cap_load[7, 7](cap(1, 7, 1), addr(4096), 8) => x : lin;
  ret x
}

/-- Hardware-faithful `cap_store` + `cap_load` program targeting `bank := 7, space := 7, byteWidth := 4`:
masks the high bytes on store and loads the low four bytes back, emitting two exact `MemAccess` events in `StepObs`. -/
def capStoreLoadProg : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
  aurora% {
    cap_store[7, 7](cap(1, 7, 3), addr(4096), 0xFF0012345678#64, 4);
    cap_load[7, 7](cap(1, 7, 1), addr(4096), 4) => loaded : lin;
    ret loaded
  }

/-- `cap_store` with mismatched bank (`expectedBank := 7` vs `cap.bankId := 9`) trapping `.capFault`. -/
def capBankMismatchTrapProg : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
  aurora% {
    cap_store[7, 7](cap(1, 9, 3), addr(4096), 99#64, 8);
    ret 99#64
  }

/-- `cap_check` shorthand passing write-capability verification followed by linear XOR. -/
def capCheckPassProg : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
  aurora% {
    cap_check[7, 7](cap(1, 7, 3), addr(4096), 8, write);
    need v : lin pub word64 := 19#64 ^64 23#64;
    ret v
  }

/-- `cap_check` with read-only capability (`rights = 1`) trapping `.capFault` on `write` check. -/
def capCheckTrapProg : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
  aurora% {
    cap_check[7, 7](cap(1, 7, 1), addr(4096), 8, write);
    ret 99#64
  }

/-- Multi-regime prime field $\mathbb{F}_{p_{61}}$ (`fp61`) arithmetic program. -/
def fp61RingProg : Term stdAlgSig [] [] 0 0 (.alg .fp61) .pub :=
  aurora% {
    let_phi a : fp61 := ret fp61(7);
    need b : lin pub fp61 := scale(3, a) +r fp61(5);
    ret (b *r fp61(2))
  }

/-- Branching `if_mux` program with unsigned 64-bit comparison `<64`. -/
def ifMuxProg : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
  aurora% {
    let_phi flag : bool := ret (5#64 <64 10#64);
    if_mux flag then { ret 100#64 } else { ret 200#64 }
  }

/-- Asynchronous subtractive half-cut (`park_cut`) producing a `co_cut(word64, word64)`. -/
def parkCutProg : Term stdAlgSig [] [] 0 0 (.coCut (.word 64) (.word 64)) .pub :=
  aurora% {
    park_cut[3, 1, 77](word64, 42#64)
  }

/-- The parked witness is passed as the sole open parameter of the resumer.
Both values are consumed by the addition. -/
def fillCutProg : Term stdAlgSig [(.coCut (.word 64) (.word 64), .pub)] [] 0 0 (.word 64) .pub :=
  aurora% (half : pub co_cut(word64, word64)) {
    fill_cut(half, 8#64) => (payload : lin_exact, plug : uniq);
    ret (payload +64 consume_uniq plug)
  }

theorem park_then_fill :
    match (evalSem .nil .nil sampleInitMachine parkCutProg).1 with
    | .ok half st =>
      (evalSem (.cons half .nil) .nil st fillCutProg).1 = .ok 50#64 st ∧
      (evalSem (.cons (ty := .coCut (.word 64) (.word 64)) (sec := .pub)
        ({ half with expectedPlug := some 9#64 } : PendingCutVal (BitVec 64) (BitVec 64)) .nil) .nil st fillCutProg).1 =
        .trapped .cutDemandMismatch st
    | .trapped _ _ => False := by
  exact ⟨rfl, rfl⟩

#check_failure aurora% (half : pub co_cut(word64, word64)) {
  need h : uniq pub co_cut(word64, word64) := half;
  if_mux true then { ret (consume_uniq h) } else { park_cut[9, 9, 0](word64, 0#64) }
}
#check_failure aurora% (half : pub co_cut(word64, word64)) {
  need h : lin_exact pub co_cut(word64, word64) := half;
  if_mux true then { ret h } else { park_cut[9, 9, 0](word64, 0#64) }
}
#check_failure aurora% (half : pub co_cut(word64, word64), k : hid word64) {
  fill_cut(half, k) => (p : lin, n : lin);
  ret (p +64 n)
}
#check_failure aurora% {
  if_mux true then { park_cut[9, 9, 0](word64, 1#64) }
              else { park_cut[9, 9, 1](word64, 2#64) }
}

def nestedFillProg : Term stdAlgSig (phiCtxOf twoHalfScope) [] 0 0 (.word 64) .pub :=
  aurora% (a : pub co_cut(word64, word64), b : pub co_cut(word64, word64)) {
    fill_cut(a, 12#64) => (x : lin, u : lin);
    fill_cut(b, x +64 u) => (y : lin, v : lin);
    ret (y +64 v)
  }

/-- The public arm must lift a completed fill to join the hidden arm.
Each arm consumes both half-cuts and resumes with its own plug. -/
def muxFillProg : Term stdAlgSig (phiCtxOf twoHalfScope) [] 0 0 (.word 64) .hid :=
  aurora% (a : pub co_cut(word64, word64), b : pub co_cut(word64, word64)) {
    if_mux true then {
      fill_cut(a, 12#64) => (x : lin, u : lin);
      fill_cut(b, x +64 u) => (y : lin, v : lin);
      ret (y +64 v)
    } else {
      let_phi result : word64 :=
        fill_cut(a, 13#64) => (x : lin, u : lin);
        fill_cut(b, x +64 u) => (y : lin, v : lin);
        ret (y +64 v);
      need secret : lin hid word64 := result;
      ret secret
    }
  }

theorem nested_and_mux_fills_eval (st : MachineState) :
    (evalSem twoHalfInputs .nil st nestedFillProg).1 = .ok 42#64 st ∧
    (evalSem twoHalfInputs .nil st muxFillProg).1 = .ok 42#64 st ∧
    muxFillProg.isIfcSafe = true ∧ muxFillProg.exactBindings = true :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem open_half_cut_exact :
    let φ : PhiScope := [("h", .coCut .word64 .word64, .pub)]
    (elabSurfTerm φ (.ret .litUnit)).isOk = false ∧
    (elabSurfTerm φ (.ret (.pair (.var "h") (.var "h")))).isOk = false := by
  exact ⟨rfl, rfl⟩

/-- Literal and shared arithmetic roots are executable by the hardware decoder. -/
theorem literalCam_exec (st : MachineState) :
    ∃ A h slots, (aurora_cam% { ret 42#64 }) = some (A, h) ∧
      checkHomoiconicArena A = some slots ∧ evalHomoiconicArena st A h = some 42#64 := by
  let t := aurora% { ret 42#64 }
  obtain ⟨A,h,slots,ins,_,chk,run⟩ :=
    camWordTerm_executable (t := t) (.ret _ (.lit _ _)) (by unfold t; decide)
  obtain ⟨v, hv, eq⟩ := run st
  change ((.ok 42#64 st, StepObs.empty) : ArenaRun) = _ at eq
  cases eq
  exact ⟨A,h,slots,ins,chk,hv⟩

@[expose] def sharedDag := aurora% { ret ((2#64 +64 5#64) *64 (2#64 +64 5#64)) }

theorem sharedDag_exec (st : MachineState) :
    ∃ A h slots, (aurora_cam% { ret ((2#64 +64 5#64) *64 (2#64 +64 5#64)) }) = some (A,h) ∧
      checkHomoiconicArena A = some slots ∧ evalHomoiconicArena st A h = some 49#64 := by
  have word : CamWordTerm sharedDag := by
    unfold sharedDag
    repeat' first | apply CamWordTerm.ret | apply CamWordExpr.binary
                  | apply CamWordExpr.weaken | apply CamWordExpr.lit
  obtain ⟨A,h,slots,ins,_,chk,run⟩ := camWordTerm_executable word (by decide)
  obtain ⟨v,hv,eq⟩ := run st
  change ((.ok 49#64 st, StepObs.empty) : ArenaRun) = _ at eq
  cases eq
  exact ⟨A,h,slots,ins,chk,hv⟩

/-- The finite field regime remains present on the inspection path. -/
theorem ring_cam_nodes :
    (termCamTree (aurora% { ret gf64(2) *r gf64(3) })).val ≠
      (termCamTree (aurora% { ret fp61(2) *r fp61(3) })).val := by
  intro h
  cases h

def commitCam : Option (HomoiconicArena × CamHandle) :=
  aurora_cam% {
    let_phi x : word64 := ret 40#64;
    commit[local] c : lin pub word64 := x +64 2#64;
    ret (read_cell c)
  }

theorem commitPhase_distinct :
    (termCamTree (aurora%[0] {
      commit[local] c : lin pub word64 := 42#64; ret (read_cell c)
    })).val ≠
    (termCamTree (aurora%[1] {
      commit[local] c : lin pub word64 := 42#64; ret (read_cell c)
    })).val := by
  intro eq
  cases eq

theorem commitCam_valid :
    ∃ A h, commitCam = some (A,h) ∧ A.Valid ∧ h.toNat < A.nodes.size := by
  obtain ⟨A,h,ins,valid,_,lt,_⟩ :=
    internTermToCam_total HomoiconicArena.empty_valid commitProg (by decide)
  exact ⟨A,h,ins,valid,lt⟩

/-- `commitProg` evaluates under `evalSem` to `42#64`, absorbs `[0x1001, 0, 42]`, and prices
deterministically under `costStaticCircuit` (`committedCells = 1`, `maxDegree = 1`). -/
theorem commitProg_eval_and_cost :
    (match (evalSem .nil .nil sampleInitMachine commitProg).1 with
     | .ok v st' => v = 42#64 ∧ st'.transcript = [0x1001, 0, 42]
     | .trapped _ _ => False) ∧
    (costStaticCircuit commitProg).committedCells = 1 ∧
    (costStaticCircuit commitProg).maxDegree = 1 := by
  exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- `openPhiSecretProg` evaluates on ambient `(7#64, GF2_64 5)` to `GF2_64 (5 ^^^ 3) = GF2_64 6`
and uses blinded transcript commitment (`blindNonce = 1`). -/
theorem openPhiSecretProg_eval :
    let φ : PhiEnv (Sig := stdAlgSig) [(.word 64, .pub), (.alg .gf2_64, .hid)] :=
      .cons 7#64 (.cons (GF2_64.mk 5#64) .nil)
    match (evalSem φ .nil sampleInitMachine openPhiSecretProg).1 with
    | .ok v st' => v = GF2_64.mk 6#64 ∧ st'.blindNonce = 1
    | .trapped _ _ => False := by
  exact ⟨rfl, rfl⟩

/-- `capStoreLoadProg` executes real 4-byte store+load at `(space=7, addr=4096)` recording both
`MemAccess` events in `StepObs`, while `capBankMismatchTrapProg` and `capCheckTrapProg` trap `.capFault`. -/
theorem capStoreLoad_and_traps_eval :
    let (resSL, obsSL) := evalSem .nil .nil sampleInitMachine capStoreLoadProg
    (match resSL with
     | .ok v _ => v = 0x12345678#64
     | .trapped _ _ => False) ∧
    obsSL.memAccesses =
      [{ space := 7, addr := 4096#64, byteCount := 4, isWrite := true },
       { space := 7, addr := 4096#64, byteCount := 4, isWrite := false }] ∧
    (match (evalSem .nil .nil sampleInitMachine capBankMismatchTrapProg).1 with
     | .trapped reason _ => reason = .capFault
     | .ok _ _ => False) ∧
    (match (evalSem .nil .nil sampleInitMachine capCheckPassProg).1 with
     | .ok v st => v = 4#64 ∧ st = sampleInitMachine
     | .trapped _ _ => False) ∧
    (match (evalSem .nil .nil sampleInitMachine capCheckTrapProg).1 with
     | .trapped reason _ => reason = .capFault
     | .ok _ _ => False) := by
  exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩

/-- `fp61RingProg` evaluates in $\mathbb{F}_{p_{61}}$ to `52` with `0` committed cells,
`ifMuxProg` evaluates to `100#64`, and `parkCutProg` parks `(slotIdx=3, gen=1, payload=42)`. -/
theorem fp61_ifMux_parkCut_eval :
    (match (evalSem .nil .nil sampleInitMachine fp61RingProg).1 with
     | .ok v _ => v = Fp61.ofNat 52
     | .trapped _ _ => False) ∧
    (costStaticCircuit fp61RingProg).committedCells = 0 ∧
    (match (evalSem .nil .nil sampleInitMachine ifMuxProg).1 with
     | .ok v _ => v = 100#64
     | .trapped _ _ => False) ∧
    (match (evalSem .nil .nil sampleInitMachine parkCutProg).1 with
     | .ok pc _ => pc.slotIdx = 3 ∧ pc.gen = 1 ∧ pc.payload = 42#64
     | .trapped _ _ => False) := by
  exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩

/-! ## Open word program through the arena and both verifier backends -/

open Aurora.Target.NativeWasm
open Aurora.Target.Receiver

set_option maxHeartbeats 30000 in
/-- The store is observable in the source. Both uses of the loaded value
share the same wire in the return-value verifier. -/
@[expose] def squareSum :
    Term stdAlgSig [(.word 64, .pub), (.word 64, .pub)] [] 0 0 (.word 64) .pub :=
  aurora% (x : pub word64, y : pub word64) {
    need val : uniq pub word64 := x +64 y;
    cap_store[7, 7](cap(12, 7, 3), addr(8192), consume_uniq val, 8);
    cap_load[7, 7](cap(12, 7, 1), addr(8192), 8) => got : omega;
    ret (got *64 got)
  }

/-- Full scoped readback preserves the effects of a real protocol, for
every parameter assignment and initial state, including an empty meter. -/
theorem squareSum_scoped :
    ∃ arena, ∃ h : Aurora.Core.ArenaDecoder.RefIn arena,
      quotePublicTerm squareSum = some (arena,h.val) ∧ arena.Valid ∧
      ∀ φ st, Aurora.Core.ArenaDecoder.runPublic arena h (publicScope squareSum)
        (Aurora.Core.ArenaDecoder.nodeCount24 (Aurora.Core.ArenaDecoder.quoteTree
          (publicScope squareSum) squareSum).val) φ .nil st =
        some (evalSem φ .nil st squareSum) := by
  obtain ⟨arena,idx,ok⟩ := quotePublicTerm_total squareSum ⟨rfl,rfl,rfl⟩ (by
    unfold Aurora.Core.ArenaDecoder.Fits
    decide +kernel)
  obtain ⟨valid,h,rfl,run⟩ := quotePublicTerm_sound ok
  exact ⟨arena,h,ok,valid,fun φ st => run φ st _ (Nat.le_refl _)⟩

def squareSumInputs (x y : UInt64) :
    PhiEnv (Sig := stdAlgSig) [(.word 64, .pub), (.word 64, .pub)] :=
  .cons x.toBitVec (.cons y.toBitVec .nil)

theorem squareSum_source (x y : UInt64) :
    let run := evalSem (squareSumInputs x y) .nil sampleInitMachine squareSum
    (match run.1 with
     | .ok v st => v = ((x + y) * (x + y)).toBitVec ∧
         st.mem 7 8192#64 = (x + y).toBitVec ∧ st.meter = 62
     | .trapped _ _ => False) ∧
    run.2.memAccesses =
      [{ space := 7, addr := 8192#64, byteCount := 8, isWrite := true },
       { space := 7, addr := 8192#64, byteCount := 8, isWrite := false }] ∧
    (costStaticCircuit squareSum).lookupPorts = 2 := by
  cbv
  repeat' constructor

theorem squareSum_compiles (claim : UInt64) :
    compileWordVerifier 64 squareSum claim = some
      [.loadInput 0, .loadInput 1, .addWires 0 1, .mulWires 2 2,
       .loadConst claim, .subWires 3 4, .assertZero 5] := by
  rw [compileWordVerifier_eq_nodes]
  rfl

theorem narrow_store_verifier :
    compileWordVerifier 64 capStoreLoadProg 0x12345678 = some
      [.loadConst 0x12345678, .loadConst 0x12345678, .subWires 0 1, .assertZero 2] := by
  rw [compileWordVerifier_eq_nodes]
  rfl

theorem compiler_rejects_faults :
    compileWordVerifier 1 squareSum 0 = none ∧
    compileWordVerifier 64 capBankMismatchTrapProg 99 = none ∧
    compileWordVerifier 64 capCheckTrapProg 99 = none :=
  ⟨rfl,rfl,rfl⟩

@[expose] def squareSumNative (claim : UInt64) : NativeVerifier :=
  wordNativeVerifier (squareSum_compiles claim)

@[expose] def squareSumOps (claim : UInt64) := (squareSumNative claim).vops

/-- The same claim is checked by source execution, the wire program and both backends. -/
theorem squareSum_vertical (x y claim : UInt64) :
    let ops := squareSumOps claim
    let c := evalC99Stmt (initC99State [x,y]) (compileVProgToC99 ops)
    let w := runWasm128 (initWasm128State [x,y] 1) (compileVProgToWasm128 3 ops)
    let holds := ∃ st', (evalSem (squareSumInputs x y) .nil sampleInitMachine squareSum).1 =
      .ok claim.toBitVec st'
    ((evalVProg u64RingModel [x,y] ops).2 = true ↔ holds) ∧
      (c.ok = true ↔ holds) ∧ (w.locals 0 = 1 ↔ holds) ∧ checkWasm60MiBCeiling w.memPages = true :=
  ⟨compileWordVerifier_sound (squareSum_compiles claim) (squareSumInputs x y) sampleInitMachine (by decide),
   compileWordVerifier_c99_wasm_sound (squareSum_compiles claim) (squareSumInputs x y)
     sampleInitMachine (by decide)⟩

theorem squareSum_native_result (x y claim : UInt64) :
    let ops := squareSumOps claim
    let c := evalC99Stmt (initC99State [x,y]) (compileVProgToC99 ops)
    let w := runWasm128 (initWasm128State [x,y] 1) (compileVProgToWasm128 3 ops)
    c.slots 3 = (x+y)*(x+y) ∧ w.locals 6 = (x+y)*(x+y) := by
  have hc := compileVProgToC99_sound [x,y] (squareSumOps claim)
  have hw := compileVProgToWasm128_sound [x,y] 3 1 (squareSumOps claim)
    ((squareSumNative claim).layout [x,y] rfl) rfl
  exact ⟨hc.2 3, hw.2.1 3⟩

def squareWitnessEnv (x w : UInt64) :
    PhiEnv (Sig := stdAlgSig) [(.word 64,.pub),(.word 64,.hid)] :=
  .cons x.toBitVec (.cons w.toBitVec .nil)

theorem checkSquare_iff (x w : UInt64) (st : MachineState) :
    checkSquare x [w] = true ↔
      ∃ st', (evalSem (squareWitnessEnv x w) .nil st squareWitness).1 =
        .ok 0#64 st' :=
  compileWitnessVerifier_sound squareWitness_compiles
    (squareWitnessEnv x w) st (Nat.zero_le _)

theorem checkSquare_eq (x w : UInt64) : checkSquare x [w] = true ↔ w * w = x := by
  change decide ((w * w + -x) + -(0 : UInt64) = 0) = true ↔ _
  rw [decide_eq_true_eq, UInt64.neg_zero, UInt64.add_zero]
  exact ⟨Aurora.Choreo.CommRingAlgebra.eq_of_sub_eq_zero u64RingModel,
    fun h => h ▸ Aurora.Choreo.CommRingAlgebra.sub_self u64RingModel _⟩

theorem squareWitness_verdicts :
    checkSquare 49 [7] = true ∧ checkSquare 49 [8] = false ∧
    checkSquare 49 [] = false ∧ checkSquare 49 [7,7] = false :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem reject_uncommitted_read :
    compileWitnessVerifier 0 (aurora% (w : hid word64) {
      commit[blinded] c : lin hid word64 := w;
      ret ((read_cell c) -64 w)
    }) 0 = none := by
  unfold compileWitnessVerifier
  rw [emitWordVerifier_eq_nodes]
  rfl

@[expose] def squareSumC99 (claim : UInt64) : String :=
  renderC99Verifier (squareSumNative claim)

@[expose] def squareSumWat (claim : UInt64) : String :=
  renderWasm128Wat (squareSumNative claim) 1

@[expose] def squareSumWasm (claim : UInt64) : List UInt8 :=
  emitWasmBinaryModule (squareSumNative claim) 1

/-! ## 2. Live `#aurora_module` & `#aurora_refine` 3-Layer Compositional Verification -/

/-- error: pure_eq literal 18446744073709551616 exceeds 64-bit UInt64 range -/
#guard_msgs in
#aurora_module OverflowSpec {
  spec Bad [id := 1] := pure_eq 0 18446744073709551616
}

/-! The cell protocol's write target is inherited through two named specifications.
The slot protocol has a separate cone. The inferred exact binding moves
the ticket into Δ before the fill takes out the lease of its slot. -/

#aurora_module Protocol {
  spec RootCell := owns_bank_anchor 1 [3] 42;
  spec CellInv [deps := [RootCell]] := emp;
  spec WriteSpec [deps := [CellInv]] := emp;
  spec TicketSpec := emp;
  refine Write
    owns (owns_bank_anchor 1 [3] 40) requires emp ensures emp
    refines [WriteSpec]
    impl { cap_store[1,1](cap(3,1,3), addr(24), 42#64, 8); ret () }
    by auto_li;
  refine Handoff
    owns (owns_soon [0, 7] 7 1 * owns_soon [0, 8, 1] 8 1) requires emp
    ensures (owns_lease [0, 7] 7 1 * owns_parked [0, 8, 1] 8 1)
    refines [TicketSpec]
    impl {
      let_phi ticket : co_cut(word64,word64) := park_cut[7,1,0](word64,40#64);
      let handle := ticket;
      fill_cut(handle, 2#64) => (a : lin, b : lin);
      park_cut[8,1,0](word64, a +64 b)
    } by auto_li
}

#aurora_refine LoadAndAdd in Protocol.specEnv
  owns (owns_bank_anchor 1 [3] 40) requires emp
  ensures (pure_expr_eq(var_at(0) + 2, 42))
  refines [WriteSpec, 1]
  impl {
    cap_load[1,1](cap(3,1,1), addr(24), 8) => w : omega;
    cap_store[1,1](cap(3,1,3), addr(24), w +64 2#64, 8);
    ret w
  } by auto_li 64

#aurora_refine PendingWrite in Protocol.specEnv
  owns (owns_bank_anchor 1 [3] 44) requires emp ensures emp refines [WriteSpec]
  by ?replacement

/-- Standalone rows can be appended without a program edit hitting two candidates. -/
theorem protocol_ids :
    (Protocol.outlines ++ [LoadAndAdd, PendingWrite]).map RefineOutline.nodeId = [5, 6, 7, 8] := by
  decide +kernel

-- Even a constant mux must verify both arms. Its second arm leaves 40 in the cell.
/-- error: `auto_li` failed to discharge outline `OneBadArm` (budget := 32, accessed cone := [3, 2, 1]) -/
#guard_msgs in
#aurora_refine OneBadArm in Protocol.specEnv
  owns (owns_bank_anchor 1 [3] 40) requires emp ensures emp refines [WriteSpec]
  impl {
    if_mux true then { cap_store[1,1](cap(3,1,3), addr(24), 42#64, 8); ret () }
                else { ret () }
  } by auto_li

#aurora_patch_module Protocol as NewProtocol {
  override spec RootCell := owns_bank_anchor 1 [3] 43;
  override spec TicketSpec := emp
}

/-- A redundant override has no dead support. The inherited cell contract changed,
so its caller is blocked even though WriteSpec itself is unchanged. -/
theorem protocol_patch :
    ValidProofTelescope NewProtocol.specEnv NewProtocol.outlines ∧
    NewProtocol.changedIds = [1] ∧
    NewProtocol.Write.status.recordedCone = [3, 2, 1] ∧
    NewProtocol.Write.status.isBlocked = true ∧
    NewProtocol.Write.status.deadSupports = [1] ∧
    NewProtocol.Handoff = Protocol.Handoff ∧
    NewProtocol.Handoff.status.isDischarged = true ∧
    ProgOutlineValid Protocol.specEnv LoadAndAdd LoadAndAdd.implementation ∧
    ProgOutlineValid NewProtocol.specEnv NewProtocol.Handoff Protocol.Handoff.implementation := by
  obtain ⟨f, hf⟩ : ∃ f, Protocol.Handoff.status = .discharged 32 f [4] :=
    ObligationStatus.discharged_of_certified (by decide +kernel)
  have kept : NewProtocol.Handoff = Protocol.Handoff :=
    reopenOutline_disjoint hf (by decide +kernel)
  refine ⟨NewProtocol.valid, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, kept, kept ▸ Protocol.Handoff.discharged_ok, LoadAndAdd.hoare, ?_⟩
  exact validProgramRow NewProtocol.valid NewProtocol.Handoff (.tail _ (.head _)) _
    (kept ▸ dischargeOutline_program _ _ _) (kept ▸ Protocol.Handoff.discharged_ok)

/-- Editing the implementation invalidates its own proof independently of any spec diff. -/
theorem protocol_program_edit :
    let replacement := some (SurfTerm.ret .litUnit)
    let patched := patchProgramById Protocol.Write.nodeId replacement Protocol.outlines
    ValidProofTelescope Protocol.specEnv patched ∧
    { Protocol.Write with program := replacement,
                          status := .openHole Protocol.Write.name Protocol.Write.ensures,
                          proofSource := .autoLi } ∈ patched ∧
    Protocol.Handoff ∈ patched := by
  dsimp only
  exact ⟨patchProgramById_valid _ _ _ _ Protocol.valid,
    patchProgramById_reopens _ _ _ (.head _) (by
      intro h
      have same : some (SurfTerm.capStore 1 1 (.litCap 3 1 3) (.litAddr 24) (.litWord64 42) 8
          (.ret .litUnit)) = some (SurfTerm.ret .litUnit) :=
        (dischargeOutline_program _ _ Protocol.Write.raw).symm.trans h
      cases same),
    patchProgramById_retains _ _ _ _ (.tail _ (.head _)) (.inl (by decide +kernel))⟩

#aurora_module Diamond {
  spec Base [id := 1] := owns_soon [1] 7 3;
  spec Left [id := 2, deps := [1]] := emp;
  spec Right [id := 3, deps := [1]] := emp;
  spec Top [id := 4, deps := [2, 3]] := emp;
  refine TopStep [id := 10]
    owns (owns_soon [1] 7 3)
    requires emp
    ensures emp
    refines [4]
    by auto_li
}

#aurora_refine DiamondStep [id := 11] in Diamond.specEnv
  owns (owns_soon [1] 7 3)
  requires emp
  ensures emp
  refines [4, 1]
  by auto_li

/-- The shared base also occurs as an explicit target in the standalone refinement. -/
theorem diamond_support :
    Diamond.TopStep.status.isDischarged = true ∧
    Diamond.TopStep.status.recordedCone = [4, 2, 1, 3] ∧
    DiamondStep.status.isDischarged = true ∧
    DiamondStep.status.recordedCone = [4, 2, 1, 3] :=
  ⟨Diamond.TopStep.discharged_ok, rfl, DiamondStep.discharged_ok, rfl⟩

#aurora_module VaultSpec {
  spec AnchorInv [id := 1] := owns_anchor [0, 1] 0xABCD;
  spec SlotInv   [id := 2] := holds_sensory [2] 0x1234;
  refine WithdrawStep [id := 10]
    owns (owns_anchor [0, 1] 0xABCD)
    requires (owns_soon [3] 7 1)
    ensures (owns_soon [3] 7 1)
    refines [1]
    by auto_li;
  refine PendingUpgrade [id := 11]
    owns (holds_sensory [2] 0x1234)
    requires emp
    ensures emp
    refines [2]
    by ?upgrade_hole
}

#aurora_refine AuditStep [id := 20] in VaultSpec.specEnv
  owns (owns_anchor [0, 1] 0xABCD)
  requires (holds_sensory [2] 0x1234)
  ensures (holds_sensory [2] 0x1234)
  refines [1, 2]
  by auto_li

/-- Initial state of `VaultSpec`: `WithdrawStep` is automatically discharged (`cone = [1]`),
while `PendingUpgrade` remains open at typed hole `?upgrade_hole`. -/
theorem vaultSpec_initial_status :
    VaultSpec.WithdrawStep.status.isDischarged = true ∧
    VaultSpec.WithdrawStep.status.recordedCone = [1] ∧
    VaultSpec.PendingUpgrade.status.isOpenHole = true ∧
    AuditStep.status.isDischarged = true ∧
    AuditStep.status.recordedCone = [1, 2] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Fill typed hole `?upgrade_hole` in `VaultSpec.outlines` via `fillTypedHoleInTelescope`. -/
def vaultSpecFilled : ProofTelescope :=
  fillTypedHoleInTelescope VaultSpec.specEnv 32 "upgrade_hole" VaultSpec.outlines

/-- Edited Layer-1 spec graph modifying ONLY `SlotInv` (`id := 2`) to a new sensory root `0x9999`. -/
def vaultSpecEnvEdited : SpecEnv :=
  SpecEnv.insert VaultSpec.specEnv
    { id := 2
      name := "SlotInv"
      contract := .holdsSensory [⟨2, by decide⟩] 0x9999
      bodyDigest := computeSpecBodyDigest 2 (.holdsSensory [⟨2, by decide⟩] 0x9999) []
      parentDeps := [] }

/-- Incrementally invalidated telescope after editing `SlotInv` (`id := 2`). -/
def vaultSpecAfterEdit : ProofTelescope :=
  reopenAffectedObligations [2] vaultSpecFilled

private theorem vaultSpecEnv_agree_outside_2 :
    ∀ k, k ∉ ([2] : List Nat) → VaultSpec.specEnv k = vaultSpecEnvEdited k := by
  intro k hk
  unfold vaultSpecEnvEdited SpecEnv.insert
  have hNe : k ≠ 2 := fun h => hk (h ▸ .head _)
  have hBeq : (k == 2) = false := beq_eq_false_iff_ne.mpr hNe
  simp [hBeq]

/-- **End-to-End Hole Filling + Candidate-Preserving Incremental Invalidation (`vaultSpec_edit_slotInv_incremental_preservation`):**
1. Filling `?upgrade_hole` discharges `PendingUpgrade` (`cone = [2]`), making the entire
   `vaultSpecFilled` telescope validly discharged;
2. Editing `SlotInv` (`id := 2`) and running `reopenAffectedObligations [2] vaultSpecFilled`:
   - Transitions `PendingUpgrade` to `.blocked` preserving stored cone `[2]` and exact dead
     support `[2]` (`isBlocked = true`, `deadSupports = [2]`, `isDischarged = false`);
   - Leaves `WithdrawStep` (`recordedCone = [1]`, disjoint from `[2]`) `.discharged` verbatim;
   - Preserves `TelescopeDischargedValid vaultSpecEnvEdited vaultSpecAfterEdit` via
     `reopenAffectedObligations_incremental_sound` WITHOUT re-running `evalLi` on `WithdrawStep`! -/
theorem vaultSpec_edit_slotInv_incremental_preservation :
    TelescopeDischargedValid VaultSpec.specEnv vaultSpecFilled ∧
    TelescopeDischargedValid vaultSpecEnvEdited vaultSpecAfterEdit ∧
    VaultSpec.WithdrawStep ∈ vaultSpecAfterEdit ∧
    (reopenOutline [2] (fillTypedHole VaultSpec.specEnv 32 "upgrade_hole" VaultSpec.PendingUpgrade)).status.isBlocked = true ∧
    (reopenOutline [2] (fillTypedHole VaultSpec.specEnv 32 "upgrade_hole" VaultSpec.PendingUpgrade)).status.deadSupports = [2] ∧
    (reopenOutline [2] (fillTypedHole VaultSpec.specEnv 32 "upgrade_hole" VaultSpec.PendingUpgrade)).status.isDischarged = false := by
  have hValidFilled : TelescopeDischargedValid VaultSpec.specEnv vaultSpecFilled := by
    intro o hMem budget frame cone hStat
    unfold vaultSpecFilled fillTypedHoleInTelescope VaultSpec.outlines at hMem
    simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · exact dischargeOutline_valid VaultSpec.specEnv 32 VaultSpec.WithdrawStep.raw
        _ (.head _) budget frame cone hStat
    · exact dischargeOutline_valid VaultSpec.specEnv 32 VaultSpec.PendingUpgrade
        _ (.head _) budget frame cone hStat
  obtain ⟨hValidEdited, hPreserved⟩ :=
    reopenAffectedObligations_incremental_sound
      VaultSpec.specEnv vaultSpecEnvEdited [2] vaultSpecFilled
      hValidFilled vaultSpecEnv_agree_outside_2
  have hWInFilled : VaultSpec.WithdrawStep ∈ vaultSpecFilled := by
    unfold vaultSpecFilled fillTypedHoleInTelescope VaultSpec.outlines
    simp only [List.map, List.mem_cons]
    left
    rfl
  have hWStat : ∃ f, VaultSpec.WithdrawStep.status = .discharged 32 f [1] := ⟨_, rfl⟩
  obtain ⟨fW, hWDisch⟩ := hWStat
  have hWKept : VaultSpec.WithdrawStep ∈ vaultSpecAfterEdit :=
    hPreserved VaultSpec.WithdrawStep hWInFilled 32 fW [1] hWDisch rfl
  have hPStat : ∃ f, (fillTypedHole VaultSpec.specEnv 32 "upgrade_hole" VaultSpec.PendingUpgrade).status =
      .discharged 32 f [2] := ⟨_, rfl⟩
  obtain ⟨fP, hPDisch⟩ := hPStat
  obtain ⟨hPBlk, _, hPNotDisch⟩ :=
    edited_dependency_always_reopened [2]
      (fillTypedHole VaultSpec.specEnv 32 "upgrade_hole" VaultSpec.PendingUpgrade)
      32 fP [2] 2 hPDisch (.head _) (.head _)
  exact ⟨hValidFilled, hValidEdited, hWKept, hPBlk, rfl, hPNotDisch⟩

/-! ## 3. Stratified 3-Level Transitive Telescope & `SpecMixinLayer` Framing (`DisplayedSelf` + `Obend.Slot`) -/

#aurora_module KernelTelescope {
  spec PteDisjointInv [id := 1] := owns_anchor [0, 0] 0x1111;
  spec CapNodeInv     [id := 2, deps := [1]] := holds_sensory [0, 1] 0x2222;
  spec SyscallSpec    [id := 3, deps := [2]] := owns_soon [0, 2] 4 1;
  spec TelemetrySpec  [id := 4] := holds_sensory [1, 0] 0x4444;
  refine SyscallStep [id := 30]
    owns (owns_anchor [0, 0] 0x1111 * holds_sensory [0, 1] 0x2222)
    requires (owns_soon [0, 2] 4 1)
    ensures emp
    refines [3]
    by auto_li;
  refine TelemetryStep [id := 40]
    owns (holds_sensory [1, 0] 0x4444)
    requires emp
    ensures emp
    refines [4]
    by auto_li
}

/-- Mixin layer overriding ONLY `TelemetrySpec` (`id := 4`, disjoint from `SyscallStep`'s `[3, 2, 1]`). -/
def telemetryMixin : SpecMixinLayer :=
  { overrides :=
      [{ id := 4, name := "TelemetrySpec",
         contract := .holdsSensory [⟨1, by decide⟩, ⟨0, by decide⟩] 0x8888,
         bodyDigest := computeSpecBodyDigest 4 (.holdsSensory [⟨1, by decide⟩, ⟨0, by decide⟩] 0x8888) [],
         parentDeps := [] }] }

/-- Mixin layer overriding root ancestor `PteDisjointInv` (`id := 1`, transitive ancestor of `SyscallStep`). -/
def pteRootMixin : SpecMixinLayer :=
  { overrides :=
      [{ id := 1, name := "PteDisjointInv",
         contract := .ownsAnchor [⟨0, by decide⟩, ⟨0, by decide⟩] 0xDEAD,
         bodyDigest := computeSpecBodyDigest 1 (.ownsAnchor [⟨0, by decide⟩, ⟨0, by decide⟩] 0xDEAD) [],
         parentDeps := [] }] }

/-- Fallback candidate outline for `SyscallStep` matching the updated `0xDEAD` root in `pteRootMixin`. -/
def syscallFallbackCand : RefineOutline :=
  { nodeId        := 30
    name          := "SyscallStepFallback"
    owns          := .sep (.ownsAnchor [⟨0, by decide⟩, ⟨0, by decide⟩] 0xDEAD)
                          (.holdsSensory [⟨0, by decide⟩, ⟨1, by decide⟩] 0x2222)
    requires      := .ownsSoonSlot [⟨0, by decide⟩, ⟨2, by decide⟩] 4 1
    ensures       := .emp
    targetSpecIds := [3]
    status        := .openHole "fallback" .emp }

/-- **Transitive Cone + Dependent Mixin Framing + Candidate Fallback Witness (`kernelTelescope_transitive_mixin_framing`):**
1. `KernelTelescope.specDefs` satisfies `NoDupSpecIds` and `WfSpecTele`;
2. Even though `SyscallStep` only declares `refines [3]`, its recorded `ReadTree` cone is the full
   3-hop transitive cone `[3, 2, 1]`;
3. Applying `telemetryMixin` (`allModifiedIds = [4]`) preserves `SyscallStep` verbatim and 100%
   semantically valid via `mixin_override_preserves_disjoint_cones` without re-running `evalLi`;
4. Applying `pteRootMixin` (`allModifiedIds = [1]`) **transitively blocks** `SyscallStep`
   (`isBlocked = true`, `deadSupports = [1]`, `recordedCone = [3, 2, 1]` preserved), while
   preserving `TelemetryStep` (`recordedCone = [4]`) verbatim and semantically valid;
5. `resolveOutlineCandidates` cleanly falls back from blocked `SyscallStep` to `syscallFallbackCand`
   and proves `OutlineEntailsIn` against `applySpecMixinLayer KernelTelescope.specEnv pteRootMixin`! -/
theorem kernelTelescope_transitive_mixin_framing :
    NoDupSpecIds KernelTelescope.specDefs ∧
    WfSpecTele [] KernelTelescope.specDefs ∧
    KernelTelescope.SyscallStep.status.recordedCone = [3, 2, 1] ∧
    KernelTelescope.SyscallStep ∈ reopenAffectedObligations telemetryMixin.allModifiedIds KernelTelescope.outlines ∧
    TelescopeDischargedValid (applySpecMixinLayer KernelTelescope.specEnv telemetryMixin)
      (reopenAffectedObligations telemetryMixin.allModifiedIds KernelTelescope.outlines) ∧
    (reopenOutline pteRootMixin.allModifiedIds KernelTelescope.SyscallStep).status.isBlocked = true ∧
    (reopenOutline pteRootMixin.allModifiedIds KernelTelescope.SyscallStep).status.deadSupports = [1] ∧
    (reopenOutline pteRootMixin.allModifiedIds KernelTelescope.SyscallStep).status.recordedCone = [3, 2, 1] ∧
    KernelTelescope.TelemetryStep ∈ reopenAffectedObligations pteRootMixin.allModifiedIds KernelTelescope.outlines ∧
    TelescopeDischargedValid (applySpecMixinLayer KernelTelescope.specEnv pteRootMixin)
      (reopenAffectedObligations pteRootMixin.allModifiedIds KernelTelescope.outlines) ∧
    (∃ chosen, resolveOutlineCandidates
        (applySpecMixinLayer KernelTelescope.specEnv pteRootMixin) 32
        [KernelTelescope.SyscallStep, syscallFallbackCand] = some chosen ∧
      OutlineEntailsIn (applySpecMixinLayer KernelTelescope.specEnv pteRootMixin) chosen) := by
  have hValidBase := KernelTelescope.valid
  obtain ⟨hTelValid, hTelPreserved⟩ :=
    mixin_override_preserves_disjoint_cones KernelTelescope.specEnv telemetryMixin
      KernelTelescope.outlines hValidBase
  obtain ⟨hPteValid, hPtePreserved⟩ :=
    mixin_override_preserves_disjoint_cones KernelTelescope.specEnv pteRootMixin
      KernelTelescope.outlines hValidBase
  have hSysStat : ∃ f, KernelTelescope.SyscallStep.status = .discharged 32 f [3, 2, 1] := ⟨_, rfl⟩
  obtain ⟨fSys, hSysDisch⟩ := hSysStat
  have hTelStat : ∃ f, KernelTelescope.TelemetryStep.status = .discharged 32 f [4] := ⟨_, rfl⟩
  obtain ⟨fTel, hTelDisch⟩ := hTelStat
  have hSysKept : KernelTelescope.SyscallStep ∈
      reopenAffectedObligations telemetryMixin.allModifiedIds KernelTelescope.outlines :=
    hTelPreserved KernelTelescope.SyscallStep (.head _) 32 fSys [3, 2, 1] hSysDisch rfl
  have hTelKept : KernelTelescope.TelemetryStep ∈
      reopenAffectedObligations pteRootMixin.allModifiedIds KernelTelescope.outlines :=
    hPtePreserved KernelTelescope.TelemetryStep (.tail _ (.head _)) 32 fTel [4] hTelDisch rfl
  obtain ⟨hSysBlk, _, _⟩ :=
    edited_dependency_always_reopened pteRootMixin.allModifiedIds KernelTelescope.SyscallStep
      32 fSys [3, 2, 1] 1 hSysDisch (.tail _ (.tail _ (.head _))) (.head _)
  have hFallback : resolveOutlineCandidates
      (applySpecMixinLayer KernelTelescope.specEnv pteRootMixin) 32
      [KernelTelescope.SyscallStep, syscallFallbackCand] =
      some (dischargeOutline (applySpecMixinLayer KernelTelescope.specEnv pteRootMixin) 32 syscallFallbackCand) :=
    rfl
  have hFallbackSound :=
    (resolveOutlineCandidates_sound
      (applySpecMixinLayer KernelTelescope.specEnv pteRootMixin) 32
      [KernelTelescope.SyscallStep, syscallFallbackCand] _ hFallback).2
  exact ⟨rfl, rfl, rfl, hSysKept, hTelValid, hSysBlk, rfl, rfl, hTelKept, hPteValid,
    ⟨_, hFallback, hFallbackSound⟩⟩

/-! ## One slot with two implementations under independent specification IDs -/

#aurora_module Upgrade {
  spec BaseInv [id := 1] := owns_anchor [1] 73;
  spec MidInv [id := 2, deps := [1]] := holds_sensory [2] 99;
  spec TopInv [id := 3, deps := [2]] := owns_soon [3] 11 4;
  spec SideInv [id := 4] :=
    owns_soon [3] 11 4 * holds_sensory [2] 99 * owns_anchor [1] 73;
  refine TopStep [id := 10]
    owns (owns_anchor [1] 73 * holds_sensory [2] 99)
    requires (owns_soon [3] 11 4)
    ensures emp refines [3] by auto_li;
  refine SideStep [id := 11]
    owns (owns_anchor [1] 73 * holds_sensory [2] 99)
    requires (owns_soon [3] 11 4)
    ensures emp refines [4] by auto_li;
  refine Pending [id := 12]
    owns (owns_anchor [1] 73)
    requires emp ensures emp refines [1] by ?upgrade_hole
}

def baseOverride : SpecMixinLayer :=
  let changed := LiAssertion.ownsAnchor [1] 74
  { overrides := [{ id := 1, name := "BaseInv", contract := changed,
                    bodyDigest := computeSpecBodyDigest 1 changed [] }] }

def updatedSpecs := applySpecMixinLayer Upgrade.specEnv baseOverride
def updatedOutlines := reopenAffectedObligations baseOverride.allModifiedIds Upgrade.outlines

theorem upgrade_valid : TelescopeDischargedValid Upgrade.specEnv Upgrade.outlines := Upgrade.valid

/-- The new graph changes an actual contract. Transport the original side
certificate through the mixin theorem. Only the top candidate is blocked. -/
theorem upgrade_incremental :
    WfSpecTele [] Upgrade.specDefs ∧
    (Upgrade.specEnv 1).map SpecDef.bodyDigest ≠ (updatedSpecs 1).map SpecDef.bodyDigest ∧
    Upgrade.TopStep.targetSpecIds = [3] ∧
    (∃ frame, Upgrade.TopStep.status = .discharged 32 frame [3, 2, 1] ∧
      (reopenOutline [1] Upgrade.TopStep).status = .blocked 32 frame [3, 2, 1] [1]) ∧
    Upgrade.Pending.status = .openHole "upgrade_hole" .emp ∧
    Upgrade.Pending ∈ updatedOutlines ∧
    TelescopeDischargedValid updatedSpecs updatedOutlines ∧
    Upgrade.SideStep ∈ updatedOutlines ∧ Upgrade.SideStep.status.isDischarged = true ∧
    OutlineEntailsIn updatedSpecs Upgrade.SideStep := by
  obtain ⟨valid, keep⟩ := mixin_override_preserves_disjoint_cones
    Upgrade.specEnv baseOverride Upgrade.outlines upgrade_valid
  obtain ⟨f, hf⟩ : ∃ f, Upgrade.SideStep.status = .discharged 32 f [4] := ⟨_, rfl⟩
  have kept := keep Upgrade.SideStep (.tail _ (.head _)) 32 f [4] hf rfl
  exact ⟨rfl, by decide, rfl, ⟨_, rfl, rfl⟩, rfl, .tail _ (.tail _ (.head _)), valid,
    kept, Upgrade.SideStep.discharged_ok, (valid _ kept 32 f [4] hf).2⟩

def sameInterface (candidate : RefineOutline) : Bool :=
  candidate.owns == Upgrade.TopStep.owns &&
  candidate.requires == Upgrade.TopStep.requires &&
  candidate.ensures == Upgrade.TopStep.ensures

theorem upgrade_cached_fallback :
    resolveOutlineSlot sameInterface [] Upgrade.outlines = some Upgrade.TopStep ∧
    resolveOutlineSlot sameInterface [1] Upgrade.outlines = some Upgrade.SideStep ∧
    resolveOutlineSlot sameInterface [1, 4] Upgrade.outlines = none ∧
    OutlineEntailsIn updatedSpecs Upgrade.SideStep := by
  have hTop : sameInterface Upgrade.TopStep = true := by simp [sameInterface]
  have hSide : sameInterface Upgrade.SideStep = true := by
    simp only [sameInterface, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  have selected : resolveOutlineSlot sameInterface [1] Upgrade.outlines = some Upgrade.SideStep := by
    simp only [resolveOutlineSlot, Upgrade.outlines, List.find?_cons, hTop, hSide]
    rfl
  have h := resolveOutlineSlot_sound Upgrade.specEnv updatedSpecs sameInterface
    baseOverride.allModifiedIds Upgrade.outlines Upgrade.SideStep upgrade_valid
    (applySpecMixinLayer_agree_outside Upgrade.specEnv baseOverride) selected
  have pending : Upgrade.Pending.status.isDischarged = false := rfl
  refine ⟨?_, selected, ?_, h.2.2.2.2⟩ <;>
    simp only [resolveOutlineSlot, Upgrade.outlines, List.find?_cons, hTop, hSide, pending, Bool.and_false, Bool.false_and] <;> rfl

end Aurora.Surface.Examples

end
