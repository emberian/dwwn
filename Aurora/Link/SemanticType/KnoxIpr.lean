module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Link.SemanticType.KnoxBudget

public section

namespace Aurora.Link

/-! ### 4.1 `Knox` `Driver` + Arbitrary-Wire `Emulator` Duality & OSDI '22 Fig. 3 PIN-Timing Persistence Falsifier -/

/-- Functional HSM specification machine (Athalye–Kaashoek–Zeldovich, OSDI '22 §4.1):
exposes only spec-level operations `Op → Val` over abstract persistent state `SpecState`. -/
structure KnoxSpecMachine (SpecState Op Val : Type) where
  init : SpecState
  step : SpecState → Op → SpecState × Val

/-- Cycle-accurate physical HSM circuit machine (OSDI '22 §4.1): steps one clock cycle per wire
input `WireIn → WireOut` and supports `reset` (wiping volatile state while retaining FRAM). -/
structure KnoxCircuitMachine (CircState WireIn WireOut : Type) where
  init     : CircState
  stepWire : CircState → WireIn → CircState × WireOut
  reset    : CircState → CircState

/-- Execute a physical circuit over an arbitrary (possibly malformed or power-cut-truncated)
sequence of cycle-by-cycle wire inputs `ws : List WireIn`. -/
@[expose] def runCircuitTrace {CircState WireIn WireOut : Type}
    (circ : KnoxCircuitMachine CircState WireIn WireOut) :
    CircState → List WireIn → CircState × List WireOut
  | c, [] => (c, [])
  | c, w :: ws =>
    let (c₁, out) := circ.stepWire c w
    let (c₂, outs) := runCircuitTrace circ c₁ ws
    (c₂, out :: outs)

/-- Trusted `Knox` `Driver` (OSDI '22 §4.3): translates each spec-level method call `op : Op`
into protocol-compliant wire-level I/O against the physical HSM and decodes the return value. -/
structure KnoxDriver (Op Val WireIn WireOut : Type) where
  driveInputs  : Op → List WireIn
  decodeOutput : Op → List WireOut → Val

/-- One cycle of a black-box `Knox` `Emulator` (OSDI '22 §4.4): either computes a wire output
purely from its auxiliary state (`localStep`) or issues a black-box spec oracle query
(`querySpec op k`) seeing ONLY the returned `Val` (never `SpecState`). -/
inductive KnoxEmuAction (Op Val EmuState WireOut : Type) where
  | localStep (nextEmu : EmuState) (out : WireOut)
  | querySpec (op : Op) (k : Val → EmuState × WireOut)

/-- Spec-level operation for PIN-protected backup retrieval. -/
inductive PinBackupOp where
  | retrieve (guess : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Wire-level input pins for the PIN-protected backup HSM circuit. -/
inductive PinWireIn where
  | startGuess (guess : Nat)
  | tick
  deriving DecidableEq, Repr, Inhabited

/-- A unit-cost circuit judgement on functions. Inputs and constants are
opaque wires. Only projections, constructors, successor and comparison
are charged primitives. In particular there is no application rule for
an arbitrary host function hidden in a constant or auxiliary register.
This is circuit work in the abstract wire model, independent of the
runtime representation of natural numbers in the proof assistant. -/
inductive KnoxWireCost : {A B : Type} → (A → B) → Nat → Prop where
  | input {A : Type} : KnoxWireCost (fun a : A => a) 1
  | lit {A B : Type} (b : B) : KnoxWireCost (fun _ : A => b) 1
  | fst {A B : Type} : KnoxWireCost (@Prod.fst A B) 1
  | snd {A B : Type} : KnoxWireCost (@Prod.snd A B) 1
  | pair {A B C : Type} {f : A → B} {g : A → C} {n m} :
      KnoxWireCost f n → KnoxWireCost g m →
      KnoxWireCost (fun a => (f a, g a)) (n + m + 1)
  | comp {A B C : Type} {f : A → B} {g : B → C} {n m} :
      KnoxWireCost f n → KnoxWireCost g m → KnoxWireCost (fun a => g (f a)) (n + m)
  | some {A B : Type} {f : A → B} {n} :
      KnoxWireCost f n → KnoxWireCost (fun a => Option.some (f a)) (n + 1)
  | succ {A : Type} {f : A → Nat} {n} :
      KnoxWireCost f n → KnoxWireCost (fun a => f a + 1) (n + 1)
  | eqNat {A : Type} {f : A → Nat} {n} (k : Nat) :
      KnoxWireCost f n → KnoxWireCost (fun a => f a == k) (n + 1)
  | retrieve {A : Type} {f : A → Nat} {n} :
      KnoxWireCost f n → KnoxWireCost (fun a => PinBackupOp.retrieve (f a)) (n + 1)

/-- Worst-case work of the *whole* tick function, including its reply
continuation. Tests charge the more expensive branch. The query rule
charges one opaque specification invocation, and its continuation
cannot issue another invocation or inspect the specification state. -/
inductive KnoxTickCost {Op Val E Out : Type} :
    {A : Type} → (A → KnoxEmuAction Op Val E Out) → Nat → Prop where
  | localStep {A : Type} {next : A → E} {emit : A → Out} {n m} :
      KnoxWireCost next n → KnoxWireCost emit m →
      KnoxTickCost (fun a => .localStep (next a) (emit a)) (n + m + 1)
  | querySpec {A : Type} {op : A → Op} {k : A × Val → E × Out} {n m} :
      KnoxWireCost op n → KnoxWireCost k m →
      KnoxTickCost (fun a => .querySpec (op a) (fun v => k (a, v))) (n + m + 1)
  | branch {A : Type} {cond : A → Bool} {yes no : A → KnoxEmuAction Op Val E Out} {d n m} :
      KnoxWireCost cond d → KnoxTickCost yes n → KnoxTickCost no m →
      KnoxTickCost (fun a => if cond a then yes a else no a) (d + max n m + 1)
  | onOption {A B : Type} {idle : A → KnoxEmuAction Op Val E Out}
      {active : B × A → KnoxEmuAction Op Val E Out} {n m} :
      KnoxTickCost idle n → KnoxTickCost active m →
      KnoxTickCost (fun e : Option B × A => match e.1 with
        | none => idle e.2
        | some b => active (b, e.2)) (max n m + 1)
  | onPinWire {A : Type} {start : A × Nat → KnoxEmuAction Op Val E Out}
      {tick : A → KnoxEmuAction Op Val E Out} {n m} :
      KnoxTickCost start n → KnoxTickCost tick m →
      KnoxTickCost (fun e : A × PinWireIn => match e.2 with
        | .startGuess g => start (e.1, g)
        | .tick => tick e.1) (max n m + 1)

theorem KnoxTickCost.congr {Op Val E Out A : Type} {f g : A → KnoxEmuAction Op Val E Out}
    {n} (h : KnoxTickCost f n) (hEq : ∀ x, f x = g x) : KnoxTickCost g n :=
  funext hEq ▸ h

/-- Dual wire-level `Knox` `Emulator` explaining arbitrary (including malformed / out-of-protocol)
wire inputs using ONLY auxiliary state and black-box spec oracle queries. -/
structure KnoxWireEmulator (Op Val EmuState WireIn WireOut : Type) where
  initEmu : EmuState
  stepEmu : EmuState → WireIn → KnoxEmuAction Op Val EmuState WireOut
  wcetPerTick : Nat
  stepBudget : KnoxTickCost (fun x : EmuState × WireIn => stepEmu x.1 x.2) wcetPerTick

/-- One possible oracle access per wire clock, with no coin draws. -/
@[expose] def KnoxWireEmulator.wcet {Op Val E In Out : Type}
    (emu : KnoxWireEmulator Op Val E In Out) : WcetBudget :=
  ⟨emu.wcetPerTick, 1, 0⟩

/-- Execute a `KnoxWireEmulator` over an arbitrary wire sequence `ws : List WireIn` given only
black-box query access to `spec`, starting from spec state `f` and fresh emulator state `e`. -/
@[expose] def runEmulatorFrom {SpecState Op Val EmuState WireIn WireOut : Type}
    (spec : KnoxSpecMachine SpecState Op Val)
    (emu : KnoxWireEmulator Op Val EmuState WireIn WireOut) :
    SpecState → EmuState → List WireIn → SpecState × List WireOut
  | f, _, [] => (f, [])
  | f, e, w :: ws =>
    match emu.stepEmu e w with
    | .localStep e₁ out =>
      let (f₂, outs) := runEmulatorFrom spec emu f e₁ ws
      (f₂, out :: outs)
    | .querySpec op k =>
      let (f₁, v) := spec.step f op
      let (e₁, out) := k v
      let (f₂, outs) := runEmulatorFrom spec emu f₁ e₁ ws
      (f₂, out :: outs)

/-- Run a freshly re-initialized `KnoxWireEmulator` over arbitrary wire sequence `ws`. -/
@[expose] def runEmulatorTrace {SpecState Op Val EmuState WireIn WireOut : Type}
    (spec : KnoxSpecMachine SpecState Op Val)
    (emu : KnoxWireEmulator Op Val EmuState WireIn WireOut)
    (f : SpecState) (ws : List WireIn) : SpecState × List WireOut :=
  runEmulatorFrom spec emu f emu.initEmu ws

/-- **Reset-delimited `Knox` Information-Preserving Refinement (`KnoxDualIPR`, OSDI '22 §§4.2–4.4):**
Pairs BOTH:
1. A trusted `driver : KnoxDriver` witnessing **functional equivalence** (every spec call executed
   through the driver matches `spec.step` and directly preserves `rel`); AND
2. Its dual `emulator : KnoxWireEmulator` witnessing **physical equivalence** (every arbitrary,
   possibly malformed or power-cut wire sequence `ws : List WireIn` produces byte/cycle-identical
   wire outputs using ONLY black-box spec oracle queries and preserves `rel` after reset). -/
structure KnoxDualIPR {Secret SpecState CircState Op Val EmuState WireIn WireOut : Type}
    (spec : Secret → KnoxSpecMachine SpecState Op Val)
    (circ : Secret → KnoxCircuitMachine CircState WireIn WireOut)
    (polyBound : WcetBudget := ⟨13, 1, 0⟩) where
  rel        : Secret → SpecState → CircState → Prop
  driver     : KnoxDriver Op Val WireIn WireOut
  emulator   : KnoxWireEmulator Op Val EmuState WireIn WireOut
  withinPoly : WcetBudget.le emulator.wcet polyBound
  init_rel   : ∀ s, rel s (spec s).init (circ s).init
  func_equiv : ∀ s f c op, rel s f c →
    let (c', outs) := runCircuitTrace (circ s) c (driver.driveInputs op)
    let (f', v) := (spec s).step f op
    driver.decodeOutput op outs = v ∧ rel s f' c'
  phys_equiv : ∀ s f c ws, rel s f c →
    let (c', outsC) := runCircuitTrace (circ s) c ws
    let (f', outsE) := runEmulatorTrace (spec s) emulator f ws
    outsC = outsE ∧ rel s f' ((circ s).reset c')

/-- Unfold a public wire schedule to an actual oracle client. A private
transition and an oracle handshake each take one observable clock. -/
@[expose] def KnoxWireEmulator.tree {Op Val E In Out : Type}
    (emu : KnoxWireEmulator Op Val E In Out) :
    List In → E → (List Out → List Out) → BiCTree Op Val Unit (List Out)
  | [], _, done => .ret (done [])
  | w :: ws, e, done =>
    match emu.stepEmu e w with
    | .localStep e' o => .tau (emu.tree ws e' (fun os => done (o :: os)))
    | .querySpec op k => .visOut op (fun v =>
        emu.tree ws (k v).1 (fun os => done ((k v).2 :: os)))

/-- A black-box server with capacity for one call per remaining tick. -/
@[expose] def KnoxSpecMachine.server {F Op Val : Type} (spec : KnoxSpecMachine F Op Val) :
    Nat → F → BiCTree Op Val Unit Unit
  | 0, _ => .ret ()
  | n + 1, f => .visIn (fun op => (spec.step f op).2)
      (fun op => spec.server n (spec.step f op).1)

private theorem wireTreeBudget {Op Val E In Out : Type} (emu : KnoxWireEmulator Op Val E In Out) :
    (ws : List In) → ∀ e done, TreeWithinBudget (emu.tree ws e done) ⟨ws.length, ws.length, 0⟩
  | [], _, done => .ret (done []) _
  | w :: ws, e, done => by
    dsimp only [KnoxWireEmulator.tree, List.length]
    cases emu.stepEmu e w with
    | localStep e' o =>
      exact .tau (.weaken (b₁ := ⟨ws.length, ws.length, 0⟩) ⟨Nat.le_refl _, Nat.le_succ _, Nat.le_refl _⟩
        (wireTreeBudget emu ws e' (fun os => done (o :: os))))
    | querySpec op k =>
      exact .visOut (fun v => wireTreeBudget emu ws (k v).1 (fun os => done ((k v).2 :: os)))

theorem wireTreeLink {F Op Val E In Out : Type} (spec : KnoxSpecMachine F Op Val)
    (emu : KnoxWireEmulator Op Val E In Out) :
    (ws : List In) → ∀ e f done (n : Nat), ws.length ≤ n →
    linkBiCTree (ws.length + 1) (emu.tree ws e done) (spec.server n f) =
      tauChain (done (runEmulatorFrom spec emu f e ws).2) ws.length
  | [], _, _, _, _, _ => rfl
  | _ :: _, _, _, _, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | w :: ws, e, f, done, n + 1, h => by
    have hn : ws.length ≤ n := Nat.le_of_succ_le_succ h
    dsimp only [KnoxWireEmulator.tree, runEmulatorFrom, List.length]
    cases emu.stepEmu e w with
    | localStep e' o =>
      exact congrArg BiCTree.tau (wireTreeLink spec emu ws e' f
        (fun os => done (o :: os)) (n + 1) (Nat.le_succ_of_le hn))
    | querySpec op k =>
      let reply := spec.step f op
      exact congrArg BiCTree.tau (wireTreeLink spec emu ws (k reply.2).1 reply.1
        (fun os => done ((k reply.2).2 :: os)) n hn)

private theorem uniformClockTrace {Op Val Out : Type} (p : BiCPolicy Op Val Unit)
    (outs : List Out) (n : Nat) (path : List (BiCMove Op Val Unit)) :
    RefinesBiCTreeBy p path (tauChain outs n) (tauChain outs n) := by
  induction n generalizing path with
  | zero => exact .ret _
  | succ _ ih => exact .tau (ih _)

/-- Physical equivalence gives family-uniform tree IPR for every wire schedule,
from every family of related states. The client and both budgets are independent
of the secret. Local work is charged at the certified per-tick WCET, including
the oracle continuation, even when the public trace contains only one tick. -/
@[expose] def KnoxDualIPR.toKnoxIPR {Secret F C Op Val E In Out : Type}
    {spec : Secret → KnoxSpecMachine F Op Val}
    {circ : Secret → KnoxCircuitMachine C In Out} {bound : WcetBudget}
    (K : KnoxDualIPR (EmuState := E) spec circ bound)
    (ws : List In) (f : Secret → F) (c : Secret → C) (h : ∀ s, K.rel s (f s) (c s)) :
    KnoxIPR (Wit := Unit) (ws.length + 1)
      (fun s => tauChain (runCircuitTrace (circ s) (c s) ws).2 ws.length)
      (fun s => (spec s).server ws.length (f s)) (bound.times ws.length) where
  emulator :=
    { tree := K.emulator.tree ws K.emulator.initEmu id
      wcet := K.emulator.wcet.times ws.length
      withinBudget := by
        have hp : 1 ≤ K.emulator.wcetPerTick := by
          have pos {A : Type} {g : A → KnoxEmuAction Op Val E Out} {n}
              (hc : KnoxTickCost g n) : 1 ≤ n := by
            cases hc <;> exact Nat.succ_le_succ (Nat.zero_le _)
          exact pos K.emulator.stepBudget
        refine .weaken ?_ (wireTreeBudget K.emulator ws _ _)
        exact ⟨Nat.le_mul_of_pos_right _ hp, Nat.le_mul_of_pos_right _ (Nat.le_refl 1),
          Nat.zero_le _⟩
      withinPoly := WcetBudget.times_mono K.withinPoly _ }
  uniform := by
    let p : BiCPolicy Op Val Unit := ⟨fun _ i => i, fun _ => id⟩
    refine ⟨p, fun s => ?_⟩
    have he := (K.phys_equiv s _ _ ws (h s)).1
    dsimp only
    rw [wireTreeLink _ _ _ _ _ _ _ (Nat.le_refl _), he]
    exact uniformClockTrace p _ _ []

/-- Interleaved host interaction switching arbitrarily between trusted functional-view calls
(`functionalCall op`) and compromised arbitrary-wire physical I/O (`physicalCompromise wires`). -/
inductive KnoxHostAction (Op WireIn : Type) where
  | functionalCall (op : Op)
  | physicalCompromise (wires : List WireIn)
  deriving DecidableEq, Repr

/-- Observable per-action output in both real and ideal worlds. -/
inductive KnoxHostObs (Val WireOut : Type) where
  | funcVal (v : Val)
  | physWires (outs : List WireOut)
  deriving DecidableEq, Repr

/-- Real-world trace execution (`circ` + `driver`, resetting only after physical compromise). -/
@[expose] def runKnoxRealWorld {CircState Op Val WireIn WireOut : Type}
    (circ : KnoxCircuitMachine CircState WireIn WireOut)
    (drv : KnoxDriver Op Val WireIn WireOut) :
    CircState → List (KnoxHostAction Op WireIn) → CircState × List (KnoxHostObs Val WireOut)
  | c, [] => (c, [])
  | c, .functionalCall op :: rest =>
    let (c₁, outs) := runCircuitTrace circ c (drv.driveInputs op)
    let (c₂, obs) := runKnoxRealWorld circ drv c₁ rest
    (c₂, .funcVal (drv.decodeOutput op outs) :: obs)
  | c, .physicalCompromise ws :: rest =>
    let (c₁, outs) := runCircuitTrace circ c ws
    let (c₂, obs) := runKnoxRealWorld circ drv (circ.reset c₁) rest
    (c₂, .physWires outs :: obs)

/-- Ideal-world trace execution (`spec` + `emulator`, re-initializing emulator per physical view). -/
@[expose] def runKnoxIdealWorld {SpecState Op Val EmuState WireIn WireOut : Type}
    (spec : KnoxSpecMachine SpecState Op Val)
    (emu : KnoxWireEmulator Op Val EmuState WireIn WireOut) :
    SpecState → List (KnoxHostAction Op WireIn) → SpecState × List (KnoxHostObs Val WireOut)
  | f, [] => (f, [])
  | f, .functionalCall op :: rest =>
    let (f₁, v) := spec.step f op
    let (f₂, obs) := runKnoxIdealWorld spec emu f₁ rest
    (f₂, .funcVal v :: obs)
  | f, .physicalCompromise ws :: rest =>
    let (f₁, outs) := runEmulatorTrace spec emu f ws
    let (f₂, obs) := runKnoxIdealWorld spec emu f₁ rest
    (f₂, .physWires outs :: obs)

/-- **`Knox` View-Switching Trace Indistinguishability (`knox_ipr_view_switch_trace_sound`):**
Under `K : KnoxDualIPR spec circ`, ANY host trace freely interleaving trusted functional calls
(`Driver`) and compromised arbitrary/malformed wire sequences (`Emulator`) produces **identical**
real-world and ideal-world observations and preserves `K.rel` across every compromise & recovery! -/
theorem knox_ipr_view_switch_trace_sound
    {Secret SpecState CircState Op Val EmuState WireIn WireOut : Type}
    {spec : Secret → KnoxSpecMachine SpecState Op Val}
    {circ : Secret → KnoxCircuitMachine CircState WireIn WireOut}
    {bound : WcetBudget} (K : KnoxDualIPR (EmuState := EmuState) spec circ bound) (s : Secret) :
    (trace : List (KnoxHostAction Op WireIn)) →
    ∀ f c, K.rel s f c →
      (runKnoxRealWorld (circ s) K.driver c trace).2 = (runKnoxIdealWorld (spec s) K.emulator f trace).2 ∧
      K.rel s (runKnoxIdealWorld (spec s) K.emulator f trace).1 (runKnoxRealWorld (circ s) K.driver c trace).1
  | [], f, c, hRel => ⟨rfl, hRel⟩
  | .functionalCall op :: rest, f, c, hRel => by
    have hFunc := K.func_equiv s f c op hRel
    dsimp only [runKnoxRealWorld, runKnoxIdealWorld]
    have ih := knox_ipr_view_switch_trace_sound K s rest
      ((spec s).step f op).1 (runCircuitTrace (circ s) c (K.driver.driveInputs op)).1 hFunc.2
    exact ⟨by rw [hFunc.1, ih.1], ih.2⟩
  | .physicalCompromise ws :: rest, f, c, hRel => by
    have hPhys := K.phys_equiv s f c ws hRel
    dsimp only [runKnoxRealWorld, runKnoxIdealWorld]
    have ih := knox_ipr_view_switch_trace_sound K s rest
      (runEmulatorTrace (spec s) K.emulator f ws).1 ((circ s).reset (runCircuitTrace (circ s) c ws).1) hPhys.2
    exact ⟨by rw [hPhys.1, ih.1]; rfl, ih.2⟩

/-! #### OSDI '22 Fig. 3 & §7.1.1: PIN-Guess-Reset Power-Off Timing-Persistence Falsifier & Constant-Commit Fix -/

/-- Functional state of the `Knox` PIN-protected backup HSM (`maxBadGuesses = 2`). -/
structure PinBackupSpecState where
  pin        : Nat
  secret     : Nat
  badGuesses : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Functional specification step of the PIN-protected backup HSM (max `2` bad guesses). -/
@[expose] def pinBackupSpec (initState : PinBackupSpecState) :
    KnoxSpecMachine PinBackupSpecState PinBackupOp (Option Nat) where
  init := initState
  step := fun st (.retrieve g) =>
    if st.badGuesses < 2 then
      if g == st.pin then
        ({ st with badGuesses := 0 }, some st.secret)
      else
        ({ st with badGuesses := st.badGuesses + 1 }, none)
    else
      (st, none)

/-- Cycle-accurate physical circuit state: persistent FRAM (`fram*`) + volatile pipeline
registers (`activeGuess`, `cycle`), where `reset` clears volatile registers and keeps FRAM. -/
structure PinCircState where
  framPin        : Nat
  framSecret     : Nat
  framBadGuesses : Nat
  activeGuess    : Option Nat
  cycle          : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Persistent-FRAM-preserving circuit reset (models power-off / recovery). -/
@[expose] def pinCircReset (c : PinCircState) : PinCircState :=
  { c with activeGuess := none, cycle := 0 }

/-- **Buggy Fig. 3 PIN Circuit (OSDI '22 §7.1.1):** commits `framBadGuesses := 0` on a **correct**
PIN on tick 2 (fall-through path), but commits `framBadGuesses++` on an **incorrect** PIN
only on tick 4 (branch-taken delay). Functionally correct on full 4-tick driver runs, yet
vulnerable to a 2-tick power-cut reset attack! -/
@[expose] def buggyPinCircuit (initFram : PinBackupSpecState) :
    KnoxCircuitMachine PinCircState PinWireIn (Option Nat) where
  init := { framPin := initFram.pin, framSecret := initFram.secret,
            framBadGuesses := initFram.badGuesses, activeGuess := none, cycle := 0 }
  reset := pinCircReset
  stepWire := fun c w =>
    match w with
    | .startGuess g =>
      ({ c with activeGuess := some g, cycle := 0 }, none)
    | .tick =>
      match c.activeGuess with
      | none => (c, none)
      | some g =>
        let nxt := c.cycle + 1
        if nxt == 2 then
          if c.framBadGuesses < 2 && g == c.framPin then
            ({ c with framBadGuesses := 0, cycle := nxt }, none)
          else
            ({ c with cycle := nxt }, none)
        else if nxt == 4 then
          if c.framBadGuesses < 2 then
            if g == c.framPin then
              ({ c with activeGuess := none, cycle := 0 }, some c.framSecret)
            else
              ({ c with framBadGuesses := c.framBadGuesses + 1, activeGuess := none, cycle := 0 }, none)
          else
            ({ c with activeGuess := none, cycle := 0 }, none)
        else
          ({ c with cycle := nxt }, none)

/-- Standard 5-cycle driver for `PinBackupOp.retrieve`: `startGuess g` followed by `4` ticks. -/
@[expose] def pinBackupDriver : KnoxDriver PinBackupOp (Option Nat) PinWireIn (Option Nat) where
  driveInputs := fun (.retrieve g) => [.startGuess g, .tick, .tick, .tick, .tick]
  decodeOutput := fun _ outs =>
    match outs with
    | [_, _, _, _, v] => v
    | _ => none

private theorem pinSpec_locked_stays_locked (initS st : PinBackupSpecState) (op : PinBackupOp)
    (hLocked : 2 ≤ st.badGuesses) :
    2 ≤ ((pinBackupSpec initS).step st op).1.badGuesses ∧
    ((pinBackupSpec initS).step st op).2 = none := by
  cases op with
  | retrieve g =>
    unfold pinBackupSpec
    have hNotLt : ¬ (st.badGuesses < 2) := by omega
    simp only [hNotLt, ↓reduceIte, and_true]
    exact hLocked

private theorem runEmulatorFrom_locked_stays_locked {EmuState : Type}
    (initS : PinBackupSpecState)
    (emu : KnoxWireEmulator PinBackupOp (Option Nat) EmuState PinWireIn (Option Nat)) :
    (ws : List PinWireIn) → ∀ (st : PinBackupSpecState) (e : EmuState),
    2 ≤ st.badGuesses →
    2 ≤ (runEmulatorFrom (pinBackupSpec initS) emu st e ws).1.badGuesses
  | [], st, _, hLocked => hLocked
  | w :: ws, st, e, hLocked => by
    unfold runEmulatorFrom
    cases emu.stepEmu e w with
    | localStep e₁ _ =>
      exact runEmulatorFrom_locked_stays_locked initS emu ws st e₁ hLocked
    | querySpec op k =>
      have hStep := pinSpec_locked_stays_locked initS st op hLocked
      exact runEmulatorFrom_locked_stays_locked initS emu ws
        ((pinBackupSpec initS).step st op).1 (k ((pinBackupSpec initS).step st op).2).1 hStep.1

private theorem runEmulatorFrom_first_query_cases {EmuState : Type}
    (initS : PinBackupSpecState)
    (emu : KnoxWireEmulator PinBackupOp (Option Nat) EmuState PinWireIn (Option Nat)) :
    (ws : List PinWireIn) → ∀ (e : EmuState) (s₁ s₂ : PinBackupSpecState),
    ((runEmulatorFrom (pinBackupSpec initS) emu s₁ e ws).1 = s₁ ∧
     (runEmulatorFrom (pinBackupSpec initS) emu s₂ e ws).1 = s₂) ∨
    (∃ g : Nat,
      (g = s₁.pin → 2 ≤ s₂.badGuesses ∨
        (g ≠ s₂.pin → s₂.badGuesses = 1 →
          2 ≤ (runEmulatorFrom (pinBackupSpec initS) emu s₂ e ws).1.badGuesses)) ∧
      (g ≠ s₁.pin → s₁.badGuesses = 1 →
        2 ≤ (runEmulatorFrom (pinBackupSpec initS) emu s₁ e ws).1.badGuesses))
  | [], _, _, _ => Or.inl ⟨rfl, rfl⟩
  | w :: ws, e, s₁, s₂ => by
    unfold runEmulatorFrom
    cases hAct : emu.stepEmu e w with
    | localStep e₁ _ =>
      exact runEmulatorFrom_first_query_cases initS emu ws e₁ s₁ s₂
    | querySpec op k =>
      cases op with
      | retrieve g =>
        right
        refine ⟨g, ?_, ?_⟩
        · intro _
          right
          intro hNe2 hBad2
          have hStep2 : ((pinBackupSpec initS).step s₂ (.retrieve g)).1.badGuesses = 2 := by
            unfold pinBackupSpec
            have hLt : s₂.badGuesses < 2 := by omega
            have hBeq : (g == s₂.pin) = false := beq_false_of_ne hNe2
            simp only [hLt, ↓reduceIte, hBeq, Bool.false_eq_true]
            omega
          exact runEmulatorFrom_locked_stays_locked initS emu ws
            ((pinBackupSpec initS).step s₂ (.retrieve g)).1
            (k ((pinBackupSpec initS).step s₂ (.retrieve g)).2).1 (by omega)
        · intro hNe1 hBad1
          have hStep1 : ((pinBackupSpec initS).step s₁ (.retrieve g)).1.badGuesses = 2 := by
            unfold pinBackupSpec
            have hLt : s₁.badGuesses < 2 := by omega
            have hBeq : (g == s₁.pin) = false := beq_false_of_ne hNe1
            simp only [hLt, ↓reduceIte, hBeq, Bool.false_eq_true]
            omega
          exact runEmulatorFrom_locked_stays_locked initS emu ws
            ((pinBackupSpec initS).step s₁ (.retrieve g)).1
            (k ((pinBackupSpec initS).step s₁ (.retrieve g)).2).1 (by omega)

abbrev pinBackupSpecFam := pinBackupSpec
abbrev buggyPinCircuitFam := buggyPinCircuit

-- Once an explicit circuit state is supplied, the initial contents of the
-- machine record are irrelevant. This also holds after arbitrary view switches.
private theorem pin_restart_trace (s post : PinBackupSpecState)
    (drv : KnoxDriver PinBackupOp (Option Nat) PinWireIn (Option Nat))
    (c : PinCircState) (ops : List (KnoxHostAction PinBackupOp PinWireIn)) :
    runKnoxRealWorld (buggyPinCircuit s) drv c ops =
      runKnoxRealWorld (buggyPinCircuit post) drv c ops := by
  have wire (x : PinCircState) (ws : List PinWireIn) :
      runCircuitTrace (buggyPinCircuit s) x ws =
      runCircuitTrace (buggyPinCircuit post) x ws := by
    induction ws generalizing x with
    | nil => rfl
    | cons w ws ih =>
      dsimp only [runCircuitTrace]
      rw [ih]
      rfl
  induction ops generalizing c with
  | nil => rfl
  | cons op ops ih =>
    cases op <;> dsimp only [runKnoxRealWorld] <;> rw [wire, ih] <;> rfl

/-- A power cut followed by recovery must behave like a fresh start from the
same persistent contents. This comparison uses the same driver on both sides. -/
private theorem pin_recovery {E : Type}
    {bound : WcetBudget} (K : KnoxDualIPR (EmuState := E) pinBackupSpecFam buggyPinCircuitFam bound)
    (s post : PinBackupSpecState) (ws : List PinWireIn)
    (h : pinCircReset (runCircuitTrace (buggyPinCircuit s) (buggyPinCircuit s).init ws).1 =
      (buggyPinCircuit post).init)
    (ops : List (KnoxHostAction PinBackupOp PinWireIn)) :
    (runKnoxIdealWorld (pinBackupSpec s) K.emulator
      (runEmulatorTrace (pinBackupSpec s) K.emulator s ws).1 ops).2 =
    (runKnoxIdealWorld (pinBackupSpec post) K.emulator post ops).2 := by
  have hr := (K.phys_equiv s _ _ ws (K.init_rel s)).2
  change K.rel s _ (pinCircReset _) at hr
  rw [h] at hr
  refine (knox_ipr_view_switch_trace_sound K s ops _ _ hr).1.symm.trans ?_
  rw [pin_restart_trace s post]
  exact (knox_ipr_view_switch_trace_sound K post ops _ _ (K.init_rel post)).1

/-- No common driver and black-box emulator can explain the Fig. 3 commit timing. -/
theorem knox_pin_timing_persistence_bug_refutes_ipr {EmuState : Type}
    {bound : WcetBudget} (K : KnoxDualIPR (EmuState := EmuState) pinBackupSpecFam buggyPinCircuitFam bound) : False := by
  let s42 : PinBackupSpecState := { pin := 42, secret := 99, badGuesses := 1 }
  let s77 : PinBackupSpecState := { pin := 77, secret := 99, badGuesses := 1 }
  let cutWires : List PinWireIn := [.startGuess 42, .tick, .tick]
  have hSound42 := pin_recovery K s42 { s42 with badGuesses := 0 } cutWires rfl
    [.functionalCall (.retrieve 0), .functionalCall (.retrieve 42)]
  have hSound77 := pin_recovery K s77 s77 cutWires rfl [.functionalCall (.retrieve 77)]
  dsimp only [runKnoxIdealWorld] at hSound42 hSound77
  have hCases := runEmulatorFrom_first_query_cases s42 K.emulator cutWires K.emulator.initEmu s42 s77
  rcases hCases with ⟨hNoQ42, _⟩ | ⟨g, hG77, hG42⟩
  · -- Case 1: Emulator made NO queries during `cutWires`, so `s42.badGuesses` stays `1`;
    -- then `.retrieve 0` locks it at `2`, so `.retrieve 42` returns `none ≠ some 99`!
    unfold runEmulatorTrace at hSound42
    rw [hNoQ42] at hSound42
    have h3 := (List.cons.inj (List.cons.inj hSound42).2).1
    cases h3
  · by_cases hg42 : g = 42
    · -- Case 2: First query is `g = 42`; on `s77` (`pin = 77`), this locks `badGuesses ≥ 2`,
      -- so subsequent `.retrieve 77` returns `none ≠ some 99`!
      have h77 := hG77 hg42
      have hLocked77 : 2 ≤ (runEmulatorTrace (pinBackupSpec s77) K.emulator s77 cutWires).1.badGuesses := by
        rcases h77 with hImp | hImpl
        · dsimp only [s77] at hImp; omega
        · exact hImpl (by dsimp only [s77]; omega) rfl
      have hNone77 := (pinSpec_locked_stays_locked s77
        (runEmulatorTrace (pinBackupSpec s77) K.emulator s77 cutWires).1 (.retrieve 77) hLocked77).2
      have h2 := (List.cons.inj hSound77).1
      rw [hNone77] at h2
      cases h2
    · -- Case 3: First query is `g ≠ 42`; on `s42` (`pin = 42`), this locks `badGuesses ≥ 2`,
      -- so subsequent `.retrieve 0` + `.retrieve 42` returns `none ≠ some 99`!
      have hLocked42 : 2 ≤ (runEmulatorTrace (pinBackupSpec s42) K.emulator s42 cutWires).1.badGuesses :=
        hG42 hg42 rfl
      have hStep1 := pinSpec_locked_stays_locked s42
        (runEmulatorTrace (pinBackupSpec s42) K.emulator s42 cutWires).1 (.retrieve 0) hLocked42
      have hNone42 := (pinSpec_locked_stays_locked s42 _ (.retrieve 42) hStep1.1).2
      have h3 := (List.cons.inj (List.cons.inj hSound42).2).1
      rw [hNone42] at h3
      cases h3

/-- **Fixed Constant-Commit-Point PIN Circuit (OSDI '22 §7.1.1):** commits `framBadGuesses` at
the **exact same cycle (`cycle = 4`)** for both correct and incorrect PINs, eliminating the
power-cut timing-persistence leak. -/
@[expose] def fixedPinCircuit (initFram : PinBackupSpecState) :
    KnoxCircuitMachine PinCircState PinWireIn (Option Nat) where
  init := { framPin := initFram.pin, framSecret := initFram.secret,
            framBadGuesses := initFram.badGuesses, activeGuess := none, cycle := 0 }
  reset := pinCircReset
  stepWire := fun c w =>
    match w with
    | .startGuess g =>
      ({ c with activeGuess := some g, cycle := 0 }, none)
    | .tick =>
      match c.activeGuess with
      | none => (c, none)
      | some g =>
        let nxt := c.cycle + 1
        if nxt == 4 then
          if c.framBadGuesses < 2 then
            if g == c.framPin then
              ({ c with framBadGuesses := 0, activeGuess := none, cycle := 0 }, some c.framSecret)
            else
              ({ c with framBadGuesses := c.framBadGuesses + 1, activeGuess := none, cycle := 0 }, none)
          else
            ({ c with activeGuess := none, cycle := 0 }, none)
        else
          ({ c with activeGuess := some g, cycle := nxt }, none)

/-- Constructive dual wire emulator for `fixedPinCircuit`: tracks ONLY the public volatile
pipeline `(activeGuess, cycle)` (zero access to `pin`/`secret`/`badGuesses`!) and queries
`PinBackupOp.retrieve g` strictly at the unified commit point `cycle = 4`. -/
@[expose] def fixedPinEmulator :
    KnoxWireEmulator PinBackupOp (Option Nat) (Option Nat × Nat) PinWireIn (Option Nat) where
  initEmu := (none, 0)
  stepEmu := fun e w =>
    match w with
    | .startGuess g => .localStep (some g, 0) none
    | .tick =>
      match e.1 with
      | none => .localStep (none, e.2) none
      | some g =>
        let nxt := e.2 + 1
        if nxt == 4 then
          .querySpec (.retrieve g) (fun v => ((none, 0), v))
        else
          .localStep (some g, nxt) none

  wcetPerTick := 13
  stepBudget := by
    have h := KnoxTickCost.onPinWire (A := Option Nat × Nat) (Op := PinBackupOp)
      (Val := Option Nat) (E := Option Nat × Nat) (Out := Option Nat)
      (.localStep (.pair (.some .snd) (.lit 0)) (.lit none))
      (.onOption
        (.localStep (.pair (.lit none) .input) (.lit none))
        (.branch (.eqNat 4 (.succ .snd))
          (.querySpec (.retrieve .fst) (.pair (.lit (none, 0)) .snd))
          (.localStep (.pair (.some .fst) (.succ .snd)) (.lit none))))
    apply h.congr
    rintro ⟨⟨ag, cyc⟩, w⟩
    cases w <;> cases ag <;> rfl

/-- The certified circuit uses thirteen operations in its longest branch.
Its declared WCET cannot be admitted in a twelve-operation slot. -/
theorem fixedPin_tick_budget :
    KnoxTickCost (fun x : (Option Nat × Nat) × PinWireIn =>
      fixedPinEmulator.stepEmu x.1 x.2) 13 ∧
    ¬ WcetBudget.le fixedPinEmulator.wcet ⟨12, 1, 0⟩ :=
  ⟨fixedPinEmulator.stepBudget, fun h => (Nat.not_succ_le_self 12) h.1⟩

theorem fixedPin_commit_boundary (s : PinBackupSpecState) (g : Nat) :
    let device := fixedPinCircuit s
    let c₀ := (device.stepWire device.init (.startGuess g)).1
    let c₁ := (device.stepWire c₀ .tick).1
    let c₂ := (device.stepWire c₁ .tick).1
    let c₃ := (device.stepWire c₂ .tick).1
    c₂.activeGuess = some g ∧ c₂.cycle = 2 ∧ device.reset c₂ = device.init ∧
    c₃.framPin = s.pin ∧ c₃.framSecret = s.secret ∧ c₃.framBadGuesses = s.badGuesses ∧
    fixedPinEmulator.stepEmu (c₁.activeGuess, c₁.cycle) .tick =
      .localStep (some g, 2) none ∧
    fixedPinEmulator.stepEmu (c₃.activeGuess, c₃.cycle) .tick =
      .querySpec (.retrieve g) (fun v => ((none, 0), v)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fixedPin_step_sim (initS : PinBackupSpecState) :
    (ws : List PinWireIn) → ∀ (f : PinBackupSpecState) (c : PinCircState),
    f.pin = c.framPin → f.secret = c.framSecret → f.badGuesses = c.framBadGuesses →
    let (c', outsC) := runCircuitTrace (fixedPinCircuit initS) c ws
    let (f', outsE) := runEmulatorFrom (pinBackupSpec initS) fixedPinEmulator f (c.activeGuess, c.cycle) ws
    outsC = outsE ∧ f'.pin = c'.framPin ∧ f'.secret = c'.framSecret ∧ f'.badGuesses = c'.framBadGuesses
  | [], f, c, hp, hs, hb => ⟨rfl, hp, hs, hb⟩
  | w :: ws, f, c, hp, hs, hb => by
    cases w with
    | startGuess g =>
      dsimp only [runCircuitTrace, runEmulatorFrom, fixedPinCircuit, fixedPinEmulator]
      have ih := fixedPin_step_sim initS ws f { c with activeGuess := some g, cycle := 0 } hp hs hb
      exact ⟨congrArg (none :: ·) ih.1, ih.2⟩
    | tick =>
      cases hAg : c.activeGuess with
      | none =>
        dsimp only [runCircuitTrace, runEmulatorFrom, fixedPinCircuit, fixedPinEmulator]
        rw [hAg]
        have ih := fixedPin_step_sim initS ws f c hp hs hb
        rw [hAg] at ih
        exact ⟨congrArg (none :: ·) ih.1, ih.2⟩
      | some g =>
        by_cases hCyc : c.cycle + 1 = 4
        · have hBeq : (c.cycle + 1 == 4) = true := beq_iff_eq.mpr hCyc
          dsimp only [runCircuitTrace, runEmulatorFrom, fixedPinCircuit, fixedPinEmulator, pinBackupSpec]
          rw [hAg, hBeq]
          simp only [↓reduceIte]
          by_cases hLt : c.framBadGuesses < 2
          · have hLtF : f.badGuesses < 2 := by omega
            by_cases hPin : g = c.framPin
            · have hPinF : (g == f.pin) = true := beq_iff_eq.mpr (hPin.trans hp.symm)
              have hPinC : (g == c.framPin) = true := beq_iff_eq.mpr hPin
              simp only [hLt, hLtF, hPinC, hPinF, ↓reduceIte]
              have ih := fixedPin_step_sim initS ws { f with badGuesses := 0 }
                { c with framBadGuesses := 0, activeGuess := none, cycle := 0 } hp hs rfl
              exact ⟨congr (congrArg List.cons (congrArg some hs.symm)) ih.1, ih.2⟩
            · have hPinF : (g == f.pin) = false := beq_false_of_ne (fun h => hPin (h.trans hp))
              have hPinC : (g == c.framPin) = false := beq_false_of_ne hPin
              simp only [hLt, hLtF, hPinC, hPinF, Bool.false_eq_true, ↓reduceIte]
              have ih := fixedPin_step_sim initS ws { f with badGuesses := f.badGuesses + 1 }
                { c with framBadGuesses := c.framBadGuesses + 1, activeGuess := none, cycle := 0 }
                hp hs (congrArg Nat.succ hb)
              exact ⟨congrArg (none :: ·) ih.1, ih.2⟩
          · have hLtF : ¬ (f.badGuesses < 2) := by omega
            simp only [hLt, hLtF, ↓reduceIte]
            have ih := fixedPin_step_sim initS ws f
              { c with activeGuess := none, cycle := 0 } hp hs hb
            exact ⟨congrArg (none :: ·) ih.1, ih.2⟩
        · have hBeq : (c.cycle + 1 == 4) = false := beq_false_of_ne hCyc
          dsimp only [runCircuitTrace, runEmulatorFrom, fixedPinCircuit, fixedPinEmulator]
          rw [hAg, hBeq]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have ih := fixedPin_step_sim initS ws f { c with activeGuess := some g, cycle := c.cycle + 1 } hp hs hb
          exact ⟨congrArg (none :: ·) ih.1, ih.2⟩

abbrev fixedPinCircuitFam := fixedPinCircuit

/-- **Constructive `KnoxDualIPR` Witness (`fixedPinCircuit_satisfies_knoxDualIPR`):**
Certifies the retrieve-only `fixedPinCircuit` with reset only on physical recovery
(`init_rel`, `func_equiv` via `pinBackupDriver`, AND `phys_equiv` over ALL arbitrary/malformed
wire sequences `ws : List PinWireIn` via `fixedPinEmulator`)! -/
@[expose] def fixedPinCircuit_satisfies_knoxDualIPR :
    KnoxDualIPR (EmuState := Option Nat × Nat) pinBackupSpecFam fixedPinCircuitFam where
  rel := fun _ f c =>
    f.pin = c.framPin ∧ f.secret = c.framSecret ∧ f.badGuesses = c.framBadGuesses ∧
    c.activeGuess = none ∧ c.cycle = 0
  driver := pinBackupDriver
  emulator := fixedPinEmulator
  withinPoly := WcetBudget.le_refl _
  init_rel := fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  func_equiv := fun initS f c (.retrieve g) ⟨hp, hs, hb, _, _⟩ => by
    -- On the driver's five inputs the emulator makes exactly one specification query.
    have hSim := fixedPin_step_sim initS (pinBackupDriver.driveInputs (.retrieve g)) f c hp hs hb
    refine ⟨congrArg (pinBackupDriver.decodeOutput (.retrieve g)) hSim.1,
      hSim.2.1, hSim.2.2.1, hSim.2.2.2, ?_⟩
    by_cases hLt : c.framBadGuesses < 2
    · by_cases hMatch : g = c.framPin <;>
        simp [pinBackupDriver, runCircuitTrace, fixedPinCircuit, hLt, hMatch]
    · simp [pinBackupDriver, runCircuitTrace, fixedPinCircuit, hLt]
  phys_equiv := fun initS f c ws ⟨hp, hs, hb, hAg, hCyc⟩ => by
    have hSim := fixedPin_step_sim initS ws f c hp hs hb
    have hInit : fixedPinEmulator.initEmu = (c.activeGuess, c.cycle) := by
      change (none, 0) = (c.activeGuess, c.cycle)
      rw [hAg, hCyc]
    unfold runEmulatorTrace
    rw [hInit]
    exact ⟨hSim.1, hSim.2.1, hSim.2.2.1, hSim.2.2.2, rfl, rfl⟩

/-- A volatile counter distinguishes an ordinary call boundary from a
physical recovery. Inserting an extra reset would return zero twice. -/
theorem knox_functional_preserves_volatile_state :
    let circ : KnoxCircuitMachine Nat Unit Nat :=
      ⟨0, fun n _ => (n + 1, n), fun _ => 0⟩
    let drv : KnoxDriver Unit Nat Unit Nat :=
      ⟨fun _ => [()], fun _ outs => outs.headD 0⟩
    runKnoxRealWorld circ drv 0
      [.functionalCall (), .functionalCall (), .physicalCompromise [], .functionalCall ()] =
      (1, [.funcVal 0, .funcVal 1, .physWires [], .funcVal 0]) := rfl

/-- Every wire trace of the repaired device also has a single bounded
tree emulator for all initial PINs, secrets and attempt counters. -/
@[expose] def fixedPin_tree_ipr (ws : List PinWireIn) :=
  let K := fixedPinCircuit_satisfies_knoxDualIPR
  K.toKnoxIPR ws id (fun s => (fixedPinCircuit s).init) K.init_rel

/-- A cut after two ticks followed by a normal retrieve returns the
secret and leaves the repaired device in the reset-delimited relation. -/
theorem fixedPin_recovery_witness :
    let s : PinBackupSpecState := ⟨42, 99, 1⟩
    let K := fixedPinCircuit_satisfies_knoxDualIPR
    let actions : List (KnoxHostAction PinBackupOp PinWireIn) :=
      [.physicalCompromise [.startGuess 0, .tick, .tick], .functionalCall (.retrieve 42)]
    let real := runKnoxRealWorld (fixedPinCircuitFam s) K.driver (fixedPinCircuitFam s).init actions
    let ideal := runKnoxIdealWorld (pinBackupSpecFam s) K.emulator s actions
    K.rel s ideal.1 real.1 ∧ real.2 = ideal.2 ∧ real.2 =
      [.physWires [none, none, none], .funcVal (some 99)] := by
  intro s K actions real ideal
  have h := knox_ipr_view_switch_trace_sound K s actions _ _ (K.init_rel s)
  exact ⟨h.2, h.1, rfl⟩

end Aurora.Link

end
