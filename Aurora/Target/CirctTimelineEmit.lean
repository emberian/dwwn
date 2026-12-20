module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax
public import Aurora.Hardware.TimelineSilicon
public import Aurora.Target.TwoStratumReceiver

/-!
# `Aurora.Target.CirctTimelineEmit` — Spatio-Temporal Timeline, `ResCap`, `CIRCT` RTL, & Tri-Modal `PAST` Compressor

Mechanizes Aurora's hardware timeline types, initiation-interval resource capabilities,
shared tri-modal `PAST` carry-save compressor, and `CIRCT` (`HW`/`Comb`/`Seq`) RTL lowering:

1. **Spatio-Temporal Timeline & `ResCap` Hardware Types (`ClockDomain`, `EventWindow`, `SignalStableOn`, `ResCap`)**:
   - `anvil_window_read_hazard_free`: proves that any signal stable on `@[tStart, tEnd) on ck`
     returns identical values at every read cycle inside the window, statically ruling out
     Anvil TOCTOU register-mutation timing hazards;
   - `resCap_no_structural_hazard` & `resCap_ii1_every_cycle_streaming`: proves that two
     pipeline issues separated by `Δt ≥ ii` never collide on `unitId`, with `ii = 1` admitting
     every-cycle streaming.

2. **Tri-Modal `PAST` 3:2 Compressor (`csa3to2Bit`, `csa3to2Word64`, `past_csa_gf2_mode_exact`, `past_csa_int_mode_exact`)**:
   - When `modeGf2 = true`, carries are suppressed (`carry = 0#64`, `sum = x ^^^ y ^^^ z`, zero
     carry-chain delay for `GF2_64`/`GF2_192` and `akitaWhiteout`/`BinPcs` XOR folds);
   - When `modeGf2 = false`, full carry-save `sum + (carry <<< 1) = x + y + z` mod $2^{64}$ holds
     identically on the exact same gates (powering `MXFP4`/Kulisch, $p_{61}$ Solinas, and 30-bit
     RNS Matrix-FHE/Ajtai MACs), proved constructively by elementary bit-level induction.

3. **`CIRCT` (`HW`/`Comb`/`Seq`) RTL Netlist, `Seq.CompReg` Pipeline Soundness, & `DOM` Glitch Barrier**:
   - `compileVProgToCirct` lowers well-formed `VOp (BitVec 64)` DAGs into `Seq.CompReg`-staged
     synchronous pipelines;
   - `compileVProgToCirct_pipeline_sound`: proves exact cycle-delayed functional equivalence
     with `Aurora.Core.Syntax.evalVProg bv64RingModel` after pipeline latency;
   - `compReg_blocks_combinational_glitch`: proves that every `Seq.CompReg` output wire is
     strictly invariant to arbitrary combinational input glitches on the current clock cycle.
-/

public section

namespace Aurora.Target.Circt

open Aurora.Core.Syntax
open Aurora.Hardware
open Aurora.Proof.MBP
open Aurora.Target.Receiver

/-! ## 1. `BitVec 64` Commutative Ring Model -/

private theorem bv64_add_left_neg (a : BitVec 64) : (-a) + a = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]
  have ha : a.toNat < 2 ^ 64 := a.isLt
  omega

private theorem bv64_sub_eq_add_neg (a b : BitVec 64) : a - b = a + (-b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_neg]
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hb : b.toNat < 2 ^ 64 := b.isLt
  omega

/-- Constructive `CommRingModel (BitVec 64)` (64-bit wrapping RTL arithmetic mod $2^{64}$). -/
@[expose] def bv64RingModel : CommRingModel (BitVec 64) where
  zero          := 0#64
  one           := 1#64
  add           := (· + ·)
  mul           := (· * ·)
  neg           := (- ·)
  add_assoc     := BitVec.add_assoc
  add_comm      := BitVec.add_comm
  zero_add      := BitVec.zero_add
  add_zero      := BitVec.add_zero
  add_left_neg  := fun a => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]
    have ha : a.toNat < 2 ^ 64 := a.isLt
    omega
  mul_assoc     := BitVec.mul_assoc
  mul_comm      := BitVec.mul_comm
  one_mul       := BitVec.one_mul
  mul_one       := BitVec.mul_one
  zero_mul      := fun a => BitVec.zero_mul (x := a)
  mul_zero      := fun a => BitVec.mul_zero (x := a)
  left_distrib  := fun a b c => BitVec.mul_add (x := a) (y := b) (z := c)
  right_distrib := fun a b c => BitVec.add_mul (x := a) (y := b) (z := c)

/-! ## 2. Spatio-Temporal Timeline & `ResCap` Hardware Types (Reusing `Aurora.Hardware.TimelineSilicon`) -/

/-- Named hardware clock domain with strictly positive clock period (picoseconds). -/
structure ClockDomain where
  id        : Nat
  periodPs  : Nat
  periodPos : 0 < periodPs
  deriving DecidableEq, Repr

/-- Half-open spatio-temporal validity window `@[startTick, endTick) on clockId` reusing
canonical `Aurora.Hardware.TimelineInterval` (zero duplicate struct twins). -/
abbrev EventWindow := Aurora.Hardware.TimelineInterval

/-- Construct an `EventWindow` anchored on `dom : ClockDomain`. -/
@[expose] def mkEventWindow (dom : ClockDomain) (tStart tEnd : Nat) (hValid : tStart < tEnd) :
    EventWindow :=
  { clockId := dom.id, startTick := tStart, endTick := tEnd, valid := hValid }

/-- Cycle-indexed hardware wire value trace. -/
abbrev SignalTrace (α : Type) := Nat → α

/-- Stability predicate asserting a wire's value does not mutate across `[win.startTick, win.endTick)`. -/
@[expose] def SignalStableOn {α : Type} (trace : SignalTrace α) (win : EventWindow) : Prop :=
  ∀ t₁ t₂, win.startTick ≤ t₁ → t₁ < win.endTick → win.startTick ≤ t₂ → t₂ < win.endTick →
    trace t₁ = trace t₂

/-- **Anvil Window Read Hazard Freedom (`anvil_window_read_hazard_free`):**
If `SignalStableOn trace win`, any check-cycle read `tCheck` and use-cycle read `tUse` inside
`@[win.startTick, win.endTick)` observe the identical value, statically ruling out TOCTOU timing hazards. -/
theorem anvil_window_read_hazard_free {α : Type} (trace : SignalTrace α) (win : EventWindow)
    (hStable : SignalStableOn trace win)
    (tCheck tUse : Nat)
    (hC1 : win.startTick ≤ tCheck) (hC2 : tCheck < win.endTick)
    (hU1 : win.startTick ≤ tUse) (hU2 : tUse < win.endTick) :
    trace tCheck = trace tUse :=
  hStable tCheck tUse hC1 hC2 hU1 hU2

/-- Cycle occupancy interval `[tIssue, tIssue + cap.ii)` of a pipeline issue on `cap.unitId`,
reusing canonical `Aurora.Hardware.ResCap`. -/
@[expose] def ResCapIssueSlot (cap : Aurora.Hardware.ResCap) (tIssue t : Nat) : Prop :=
  tIssue ≤ t ∧ t < tIssue + cap.ii

/-- **Pipeline Structural Hazard Freedom (`resCap_no_structural_hazard`):**
Two issues at cycles `t₁` and `t₂` separated by `Δt ≥ cap.ii` (`t₁ + cap.ii ≤ t₂`) never occupy
the same cycle on `cap.unitId`. -/
theorem resCap_no_structural_hazard (cap : Aurora.Hardware.ResCap) (t₁ t₂ : Nat)
    (hGap : t₁ + cap.ii ≤ t₂) :
    ∀ t, ¬ (ResCapIssueSlot cap t₁ t ∧ ResCapIssueSlot cap t₂ t) := by
  intro t ⟨⟨_, h1⟩, ⟨h2, _⟩⟩
  omega

/-- **Initiation-Interval `ii = 1` Every-Cycle Streaming Corollary (`resCap_ii1_every_cycle_streaming`):**
When `cap.ii = 1`, consecutive cycles `t` and `t + 1` have strictly disjoint occupancy slots. -/
theorem resCap_ii1_every_cycle_streaming (cap : Aurora.Hardware.ResCap) (hII : cap.ii = 1) (t : Nat) :
    ∀ c, ¬ (ResCapIssueSlot cap t c ∧ ResCapIssueSlot cap (t + 1) c) :=
  resCap_no_structural_hazard cap t (t + 1) (by omega)

/-! ## 3. Shared Tri-Modal `PAST` 3:2 Compressor (`csa3to2Bit`, `csa3to2Word64`) -/

/-- Single-bit tri-modal `PAST` 3:2 carry-save compressor cell (`modeGf2 = true` suppresses carry). -/
@[expose] def csa3to2Bit (a b c : Bool) (modeGf2 : Bool) : Bool × Bool :=
  let sum   := xor (xor a b) c
  let carry := if modeGf2 then false else ((a && b) || (b && c)) || (a && c)
  (sum, carry)

/-- 64-bit word-parallel tri-modal `PAST` 3:2 compressor shared between `GF(2^m)` XOR folds
(`modeGf2 = true`) and integer/RNS/Kulisch carry-save MAC trees (`modeGf2 = false`). -/
@[expose] def csa3to2Word64 (x y z : BitVec 64) (modeGf2 : Bool) : BitVec 64 × BitVec 64 :=
  Aurora.Hardware.csa3to2 x y z modeGf2

private theorem carry_majority (x y z : BitVec 64) :
    ((x &&& y) ||| (z &&& (x ^^^ y))) =
    (((x &&& y) ||| (y &&& z)) ||| (x &&& z)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> decide

/-- **`PAST` GF(2) Mode Exactness (`past_csa_gf2_mode_exact`):**
With `modeGf2 = true`, carry generation is gated to `0#64` and `sum = x ^^^ y ^^^ z` with zero
carry-chain delay. -/
theorem past_csa_gf2_mode_exact (x y z : BitVec 64) :
    let (sum, carry) := csa3to2Word64 x y z true
    sum = x ^^^ y ^^^ z ∧ carry = 0#64 :=
  ⟨rfl, rfl⟩

private theorem nat_div2_testBit (x k : Nat) : (x / 2).testBit k = x.testBit (k + 1) := by
  have h1 : x / 2 = x >>> 1 := (Nat.shiftRight_eq_div_pow x 1).symm
  rw [h1, Nat.testBit_shiftRight, Nat.add_comm]

private theorem nat_xor_div2 (a b : Nat) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [nat_div2_testBit, Nat.testBit_xor, Nat.testBit_xor, nat_div2_testBit, nat_div2_testBit]

private theorem nat_and_div2 (a b : Nat) : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [nat_div2_testBit, Nat.testBit_and, Nat.testBit_and, nat_div2_testBit, nat_div2_testBit]

private theorem nat_or_div2 (a b : Nat) : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [nat_div2_testBit, Nat.testBit_or, Nat.testBit_or, nat_div2_testBit, nat_div2_testBit]

private theorem nat_mod2_eq_testBit0 (x : Nat) : x % 2 = if x.testBit 0 then 1 else 0 := by
  rw [Nat.testBit_zero]
  by_cases h : x % 2 = 1
  · simp [h]
  · have h0 : x % 2 = 0 := by omega
    simp [h0]

private theorem nat_csa3to2_exact :
    (n : Nat) → (a b c : Nat) → a < 2 ^ n → b < 2 ^ n → c < 2 ^ n →
    (a ^^^ b ^^^ c) + 2 * (((a &&& b) ||| (b &&& c)) ||| (a &&& c)) = a + b + c
  | 0, a, b, c, ha, hb, hc => by
    have h0 : a = 0 := by omega
    have h1 : b = 0 := by omega
    have h2 : c = 0 := by omega
    subst h0; subst h1; subst h2; rfl
  | n + 1, a, b, c, ha, hb, hc => by
    have hPow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have ha' : a / 2 < 2 ^ n := by omega
    have hb' : b / 2 < 2 ^ n := by omega
    have hc' : c / 2 < 2 ^ n := by omega
    have ih := nat_csa3to2_exact n (a / 2) (b / 2) (c / 2) ha' hb' hc'
    let s := a ^^^ b ^^^ c
    let k := ((a &&& b) ||| (b &&& c)) ||| (a &&& c)
    have hsDiv : s / 2 = (a / 2) ^^^ (b / 2) ^^^ (c / 2) := by
      dsimp only [s]; rw [nat_xor_div2, nat_xor_div2]
    have hkDiv : k / 2 = (((a / 2) &&& (b / 2)) ||| ((b / 2) &&& (c / 2))) ||| ((a / 2) &&& (c / 2)) := by
      dsimp only [k]; rw [nat_or_div2, nat_or_div2, nat_and_div2, nat_and_div2, nat_and_div2]
    have hLow : s % 2 + 2 * (k % 2) = a % 2 + b % 2 + c % 2 := by
      rw [nat_mod2_eq_testBit0 s, nat_mod2_eq_testBit0 k,
          nat_mod2_eq_testBit0 a, nat_mod2_eq_testBit0 b, nat_mod2_eq_testBit0 c]
      have hs0 : s.testBit 0 = xor (xor (a.testBit 0) (b.testBit 0)) (c.testBit 0) := by
        dsimp only [s]; rw [Nat.testBit_xor, Nat.testBit_xor]
      have hk0 : k.testBit 0 =
          (((a.testBit 0 && b.testBit 0) || (b.testBit 0 && c.testBit 0)) ||
            (a.testBit 0 && c.testBit 0)) := by
        dsimp only [k]
        simp only [Nat.testBit_or, Nat.testBit_and]
      rw [hs0, hk0]
      cases a.testBit 0 <;> cases b.testBit 0 <;> cases c.testBit 0 <;> decide
    change s + 2 * k = a + b + c
    have hsSplit : s = 2 * (s / 2) + s % 2 := by omega
    have hkSplit : k = 2 * (k / 2) + k % 2 := by omega
    have haSplit : a = 2 * (a / 2) + a % 2 := by omega
    have hbSplit : b = 2 * (b / 2) + b % 2 := by omega
    have hcSplit : c = 2 * (c / 2) + c % 2 := by omega
    rw [hsDiv] at hsSplit
    rw [hkDiv] at hkSplit
    omega

/-- **`PAST` Integer / RNS Carry-Save Exactness (`past_csa_int_mode_exact`):**
With `modeGf2 = false`, the exact same 3:2 compressor gates satisfy
`sum + (carry <<< 1) = x + y + z` modulo $2^{64}$ for every `x y z : BitVec 64`. -/
theorem past_csa_int_mode_exact (x y z : BitVec 64) :
    let (sum, carry) := csa3to2Word64 x y z false
    sum + (carry <<< 1) = x + y + z := by
  dsimp only [csa3to2Word64, Aurora.Hardware.csa3to2]
  simp only [Bool.false_eq_true, ↓reduceIte, carry_majority]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_xor,
    BitVec.toNat_or, BitVec.toNat_and, Nat.shiftLeft_eq]
  have hExact := nat_csa3to2_exact 64 x.toNat y.toNat z.toNat x.isLt y.isLt z.isLt
  have hMod :
      ((x.toNat ^^^ y.toNat ^^^ z.toNat) +
        (((x.toNat &&& y.toNat) ||| (y.toNat &&& z.toNat)) ||| (x.toNat &&& z.toNat)) * 2 ^ 1 % 2 ^ 64) %
        2 ^ 64 =
      ((x.toNat ^^^ y.toNat ^^^ z.toNat) +
        2 * (((x.toNat &&& y.toNat) ||| (y.toNat &&& z.toNat)) ||| (x.toNat &&& z.toNat))) %
        2 ^ 64 := by
    rw [Nat.pow_one, Nat.mul_comm _ 2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hMod, hExact, Nat.add_mod (x.toNat + y.toNat) z.toNat, Nat.mod_eq_of_lt z.isLt]

/-! ## 4. `CIRCT` (`HW`/`Comb`/`Seq`) RTL Netlist, `Seq.CompReg` Pipeline, & `DOM` Glitch Barrier -/

/-- `CIRCT` (`HW` / `Comb` / `Seq`) RTL node dialect. -/
inductive CirctNode where
  | hwConst        (v : BitVec 64)
  | hwInput        (inIdx : Nat)
  | combAdd        (lhs rhs : Nat)
  | combSub        (lhs rhs : Nat)
  | combMul        (lhs rhs : Nat)
  | combNeg        (src : Nat)
  | combScale      (coeff : BitVec 64) (src : Nat)
  | combPastCsa    (x y z : Nat) (modeGf2 : Bool)
  | seqCompReg     (src : Nat) (initVal : BitVec 64)
  | combAssertZero (src : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Synchronous `CIRCT` RTL netlist with explicit pipeline latency `stageLatency`. -/
structure CirctNetlist where
  nodes        : List CirctNode
  stageLatency : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Cycle-accurate synchronous `CIRCT` state (`regVals` latched across clocks, `wireVals`
combinational outputs on the current clock, and `ok` assertion status for the current cycle). -/
structure CirctState where
  regVals  : Nat → BitVec 64
  wireVals : Nat → BitVec 64
  ok       : Bool

@[expose] def setBvWire (f : Nat → BitVec 64) (idx : Nat) (v : BitVec 64) : Nat → BitVec 64 :=
  fun k => if k == idx then v else f k

/-- Evaluate a list of `CirctNode`s sequentially starting at node index `idx` within one clock cycle:
- combinational nodes compute from `wires` (current cycle);
- `seqCompReg src _` outputs the **previous** cycle's latched register value `prevRegs idx` onto
  `wires idx` (blocking combinational glitches!) and latches `wires src` into `nextRegs idx`. -/
@[expose] def evalCirctNodes (inputs : Nat → BitVec 64) (prevRegs : Nat → BitVec 64) :
    Nat → List CirctNode → (Nat → BitVec 64) → (Nat → BitVec 64) → Bool →
    (Nat → BitVec 64) × (Nat → BitVec 64) × Bool
  | _, [], wires, nextRegs, ok => (wires, nextRegs, ok)
  | idx, node :: rest, wires, nextRegs, ok =>
    match node with
    | .hwConst v =>
      evalCirctNodes inputs prevRegs (idx + 1) rest (setBvWire wires idx v) nextRegs ok
    | .hwInput i =>
      evalCirctNodes inputs prevRegs (idx + 1) rest (setBvWire wires idx (inputs i)) nextRegs ok
    | .combAdd i j =>
      evalCirctNodes inputs prevRegs (idx + 1) rest
        (setBvWire wires idx (wires i + wires j)) nextRegs ok
    | .combSub i j =>
      evalCirctNodes inputs prevRegs (idx + 1) rest
        (setBvWire wires idx (wires i - wires j)) nextRegs ok
    | .combMul i j =>
      evalCirctNodes inputs prevRegs (idx + 1) rest
        (setBvWire wires idx (wires i * wires j)) nextRegs ok
    | .combNeg i =>
      evalCirctNodes inputs prevRegs (idx + 1) rest
        (setBvWire wires idx (-wires i)) nextRegs ok
    | .combScale k i =>
      evalCirctNodes inputs prevRegs (idx + 1) rest
        (setBvWire wires idx (k * wires i)) nextRegs ok
    | .combPastCsa x y z modeGf2 =>
      let (s, _) := csa3to2Word64 (wires x) (wires y) (wires z) modeGf2
      evalCirctNodes inputs prevRegs (idx + 1) rest (setBvWire wires idx s) nextRegs ok
    | .seqCompReg src _ =>
      let outVal := prevRegs idx
      let latchVal := wires src
      evalCirctNodes inputs prevRegs (idx + 1) rest
        (setBvWire wires idx outVal) (setBvWire nextRegs idx latchVal) ok
    | .combAssertZero src =>
      let ok' := ok && (wires src == 0#64)
      evalCirctNodes inputs prevRegs (idx + 1) rest
        (setBvWire wires idx (wires src)) nextRegs ok'

/-- Advance a synchronous `CirctNetlist` by one clock cycle under current-cycle `inputs`. -/
@[expose] def stepCirctCycle (inputs : Nat → BitVec 64) (net : CirctNetlist) (st : CirctState) :
    CirctState :=
  let (wires', regs', ok') :=
    evalCirctNodes inputs st.regVals 0 net.nodes (fun _ => 0#64) st.regVals true
  { regVals := regs', wireVals := wires', ok := ok' }

/-- Run `cycles` synchronous clock cycles under constant `inputs`. -/
@[expose] def runCirctCycles (inputs : Nat → BitVec 64) (net : CirctNetlist) :
    Nat → CirctState → CirctState
  | 0, st => st
  | k + 1, st => runCirctCycles inputs net k (stepCirctCycle inputs net st)

/-- Zero-initialized reset state of a `CirctNetlist`. -/
@[expose] def initCirctState : CirctState where
  regVals  := fun _ => 0#64
  wireVals := fun _ => 0#64
  ok       := true

private theorem evalCirctNodes_wire_preserved_lt (inputs prevRegs : Nat → BitVec 64) :
    (nodes : List CirctNode) → (baseIdx target : Nat) → target < baseIdx →
    (wires nextRegs : Nat → BitVec 64) → (ok : Bool) →
    (evalCirctNodes inputs prevRegs baseIdx nodes wires nextRegs ok).1 target = wires target
  | [], _, _, _, _, _, _ => rfl
  | node :: rest, baseIdx, target, hLt, wires, nextRegs, ok => by
    have hNe : (target == baseIdx) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hNextLt : target < baseIdx + 1 := by omega
    cases node <;>
      simp only [evalCirctNodes, evalCirctNodes_wire_preserved_lt inputs prevRegs rest (baseIdx + 1) target hNextLt,
        setBvWire, hNe, Bool.false_eq_true, ↓reduceIte]

private theorem evalCirctNodes_reg_preserved_lt (inputs prevRegs : Nat → BitVec 64) :
    (nodes : List CirctNode) → (baseIdx target : Nat) → target < baseIdx →
    (wires nextRegs : Nat → BitVec 64) → (ok : Bool) →
    (evalCirctNodes inputs prevRegs baseIdx nodes wires nextRegs ok).2.1 target = nextRegs target
  | [], _, _, _, _, _, _ => rfl
  | node :: rest, baseIdx, target, hLt, wires, nextRegs, ok => by
    have hNe : (target == baseIdx) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hNextLt : target < baseIdx + 1 := by omega
    cases node <;>
      simp only [evalCirctNodes, evalCirctNodes_reg_preserved_lt inputs prevRegs rest (baseIdx + 1) target hNextLt,
        setBvWire, hNe, Bool.false_eq_true, ↓reduceIte]

private theorem evalCirctNodes_seqCompReg_wire (inputs prevRegs : Nat → BitVec 64) :
    (nodes : List CirctNode) → (baseIdx relIdx src : Nat) → (initVal : BitVec 64) →
    nodes[relIdx]? = some (.seqCompReg src initVal) →
    (wires nextRegs : Nat → BitVec 64) → (ok : Bool) →
    (evalCirctNodes inputs prevRegs baseIdx nodes wires nextRegs ok).1 (baseIdx + relIdx) =
      prevRegs (baseIdx + relIdx)
  | [], _, _, _, _, hAt, _, _, _ => by cases hAt
  | node :: rest, baseIdx, 0, src, initVal, hAt, wires, nextRegs, ok => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hAt
    subst hAt
    simp only [Nat.add_zero, evalCirctNodes]
    rw [evalCirctNodes_wire_preserved_lt inputs prevRegs rest (baseIdx + 1) baseIdx (by omega)]
    simp [setBvWire]
  | node :: rest, baseIdx, k + 1, src, initVal, hAt, wires, nextRegs, ok => by
    simp only [List.getElem?_cons_succ] at hAt
    have hIdx : baseIdx + (k + 1) = (baseIdx + 1) + k := by omega
    rw [hIdx]
    cases node <;>
      exact evalCirctNodes_seqCompReg_wire inputs prevRegs rest (baseIdx + 1) k src initVal hAt _ _ _

/-- **`DOM` Register-Stage Combinational Glitch Barrier (`compReg_blocks_combinational_glitch`):**
For any `Seq.CompReg` node at index `rIdx` in `net`, its combinational output wire on the current
clock cycle equals `st.regVals rIdx` identically for **every** pair of glitched input assignments
`inputs₁` and `inputs₂`, proving zero same-cycle combinational glitch propagation across registers. -/
theorem compReg_blocks_combinational_glitch (net : CirctNetlist) (st : CirctState)
    (rIdx src : Nat) (initVal : BitVec 64)
    (hReg : net.nodes[rIdx]? = some (.seqCompReg src initVal))
    (inputs₁ inputs₂ : Nat → BitVec 64) :
    (stepCirctCycle inputs₁ net st).wireVals rIdx =
      (stepCirctCycle inputs₂ net st).wireVals rIdx ∧
    (stepCirctCycle inputs₁ net st).wireVals rIdx = st.regVals rIdx := by
  have h1 : (stepCirctCycle inputs₁ net st).wireVals rIdx = st.regVals rIdx := by
    unfold stepCirctCycle
    simpa using evalCirctNodes_seqCompReg_wire inputs₁ st.regVals net.nodes 0 rIdx src initVal hReg
      (fun _ => 0#64) st.regVals true
  have h2 : (stepCirctCycle inputs₂ net st).wireVals rIdx = st.regVals rIdx := by
    unfold stepCirctCycle
    simpa using evalCirctNodes_seqCompReg_wire inputs₂ st.regVals net.nodes 0 rIdx src initVal hReg
      (fun _ => 0#64) st.regVals true
  exact ⟨h1.trans h2.symm, h1⟩

/-! ## 5. Lowering `VOp (BitVec 64)` DAGs to `Seq.CompReg`-Staged `CIRCT` Pipelines -/

/-- Compile one non-assertion `VOp (BitVec 64)` into a combinational node reading registered wire
outputs `2 * i + 1`, followed by a `Seq.CompReg` stage latching its output at `2 * w + 1`. -/
@[expose] def compileWireStage (w : Nat) (op : VOp (BitVec 64)) : List CirctNode :=
  let combIdx := 2 * w
  match op with
  | .loadConst c   => [ .hwConst c, .seqCompReg combIdx 0#64 ]
  | .loadInput i   => [ .hwInput i, .seqCompReg combIdx 0#64 ]
  | .addWires i j  => [ .combAdd (2 * i + 1) (2 * j + 1), .seqCompReg combIdx 0#64 ]
  | .subWires i j  => [ .combSub (2 * i + 1) (2 * j + 1), .seqCompReg combIdx 0#64 ]
  | .mulWires i j  => [ .combMul (2 * i + 1) (2 * j + 1), .seqCompReg combIdx 0#64 ]
  | .negWire i     => [ .combNeg (2 * i + 1), .seqCompReg combIdx 0#64 ]
  | .scaleWire k i => [ .combScale k (2 * i + 1), .seqCompReg combIdx 0#64 ]
  | .assertZero _  => []

/-- Phase 1: emit 2-node `(comb, seqCompReg)` stages for all wire-producing `VOp`s. -/
@[expose] def compileCirctWireStages : Nat → List (VOp (BitVec 64)) → List CirctNode
  | _, [] => []
  | w, op :: rest =>
    match op with
    | .assertZero _ => compileCirctWireStages w rest
    | _ => compileWireStage w op ++ compileCirctWireStages (w + 1) rest

/-- Phase 2: emit `combAssertZero (2 * i + 1)` checks reading settled registered wires. -/
@[expose] def compileCirctAsserts : List (VOp (BitVec 64)) → List CirctNode
  | [] => []
  | .assertZero i :: rest => .combAssertZero (2 * i + 1) :: compileCirctAsserts rest
  | _ :: rest => compileCirctAsserts rest

/-- Count wire-producing `VOp`s (= pipeline stage latency). -/
@[expose] def countWireOps : List (VOp (BitVec 64)) → Nat
  | [] => 0
  | .assertZero _ :: rest => countWireOps rest
  | _ :: rest => 1 + countWireOps rest

/-- Lower a `VOp (BitVec 64)` DAG into a `Seq.CompReg`-staged `CirctNetlist`. -/
@[expose] def compileVProgToCirct (prog : List (VOp (BitVec 64))) : CirctNetlist where
  nodes        := compileCirctWireStages 0 prog ++ compileCirctAsserts prog
  stageLatency := countWireOps prog

/-- Topological SSA well-formedness predicate for `VOp (BitVec 64)` pipelines: every wire read
at tape depth `w` strictly precedes `w`. -/
@[expose] def WellFormedVOpAt (w : Nat) (op : VOp (BitVec 64)) : Prop :=
  match op with
  | .loadConst _   => True
  | .loadInput _   => True
  | .addWires i j  => i < w ∧ j < w
  | .subWires i j  => i < w ∧ j < w
  | .mulWires i j  => i < w ∧ j < w
  | .negWire i     => i < w
  | .scaleWire _ i => i < w
  | .assertZero i  => i < w

@[expose] def WellFormedVProgFrom : Nat → List (VOp (BitVec 64)) → Prop
  | _, [] => True
  | w, op :: rest =>
    WellFormedVOpAt w op ∧
    WellFormedVProgFrom (match op with | .assertZero _ => w | _ => w + 1) rest

@[expose] def WellFormedVProg (prog : List (VOp (BitVec 64))) : Prop :=
  WellFormedVProgFrom 0 prog

private theorem evalCirctNodes_append (inputs prevRegs : Nat → BitVec 64)
    (baseIdx : Nat) (a b : List CirctNode)
    (wires nextRegs : Nat → BitVec 64) (ok : Bool) :
    evalCirctNodes inputs prevRegs baseIdx (a ++ b) wires nextRegs ok =
      let r1 := evalCirctNodes inputs prevRegs baseIdx a wires nextRegs ok
      evalCirctNodes inputs prevRegs (baseIdx + a.length) b r1.1 r1.2.1 r1.2.2 := by
  induction a generalizing baseIdx wires nextRegs ok with
  | nil => simp [evalCirctNodes]
  | cons n ns ih =>
    cases n <;> simp only [List.cons_append, List.length_cons, evalCirctNodes] <;>
      simpa [Nat.add_assoc, Nat.add_comm 1] using ih (baseIdx + 1) _ _ _

private theorem vTapeGet_bv64_append (tape : List (BitVec 64)) (v : BitVec 64) (k : Nat) :
    vTapeGet bv64RingModel (tape ++ [v]) k =
      if k == tape.length then v else vTapeGet bv64RingModel tape k := by
  unfold vTapeGet
  by_cases hEq : k = tape.length
  · subst hEq; simp
  · have hBeq : (k == tape.length) = false := beq_eq_false_iff_ne.mpr hEq
    rw [hBeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hLt : k < tape.length
    · rw [List.getElem?_append_left hLt]
    · have h1 : (tape ++ [v])[k]? = none := by
        apply List.getElem?_eq_none
        simp only [List.length_append, List.length_singleton]; omega
      have h2 : tape[k]? = none := List.getElem?_eq_none (by omega)
      rw [h1, h2]

private theorem evalVOp_tape_prefix (inputs : List (BitVec 64)) :
    (ops : List (VOp (BitVec 64))) → (tape : List (BitVec 64)) → (ok0 : Bool) →
    let finalTape := (ops.foldl (evalVOp bv64RingModel inputs) (tape, ok0)).1
    tape.length ≤ finalTape.length ∧
    ∀ k, k < tape.length → vTapeGet bv64RingModel finalTape k = vTapeGet bv64RingModel tape k
  | [], _, _ => ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | op :: rest, tape, ok0 => by
    let r1 := evalVOp bv64RingModel inputs (tape, ok0) op
    have hRest := evalVOp_tape_prefix inputs rest r1.1 r1.2
    have hOne : tape.length ≤ r1.1.length ∧
        ∀ k, k < tape.length → vTapeGet bv64RingModel r1.1 k = vTapeGet bv64RingModel tape k := by
      cases op with
      | assertZero _ => exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
      | loadConst _ | loadInput _ | addWires _ _ | subWires _ _ | mulWires _ _ | negWire _ | scaleWire _ _ =>
        refine ⟨by simp [r1, evalVOp], ?_⟩
        intro k hk
        simp only [r1, evalVOp, vTapeGet_bv64_append]
        have hNe : (k == tape.length) = false := beq_eq_false_iff_ne.mpr (by omega)
        rw [hNe]; rfl
    exact ⟨Nat.le_trans hOne.1 hRest.1, fun k hk =>
      (hRest.2 k (Nat.lt_of_lt_of_le hk hOne.1)).trans (hOne.2 k hk)⟩

private theorem evalVProg_tape_len_eq_countWireOps (inputs : List (BitVec 64)) :
    (ops : List (VOp (BitVec 64))) → (tape : List (BitVec 64)) → (ok0 : Bool) →
    (ops.foldl (evalVOp bv64RingModel inputs) (tape, ok0)).1.length = tape.length + countWireOps ops
  | [], _, _ => by simp [countWireOps]
  | op :: rest, tape, ok0 => by
    cases op <;>
      simp only [List.foldl, evalVOp, countWireOps, evalVProg_tape_len_eq_countWireOps,
        List.length_append, List.length_singleton] <;> omega

private theorem compileCirctWireStages_len :
    (w : Nat) → (ops : List (VOp (BitVec 64))) →
    (compileCirctWireStages w ops).length = 2 * countWireOps ops
  | _, [] => rfl
  | w, op :: rest => by
    cases op <;> simp only [compileCirctWireStages, compileWireStage, countWireOps,
      List.length_append, List.length_cons, List.length_nil, compileCirctWireStages_len] <;> omega

private theorem evalCirctWireStages_step (inputs : List (BitVec 64)) (prevRegs : Nat → BitVec 64)
    (depth : Nat) :
    (ops : List (VOp (BitVec 64))) → (tape : List (BitVec 64)) → (ok0 : Bool) →
    WellFormedVProgFrom tape.length ops →
    (wires nextRegs : Nat → BitVec 64) → (cOk : Bool) →
    (∀ k, k < tape.length → wires (2 * k + 1) = prevRegs (2 * k + 1)) →
    (∀ k, k < (ops.foldl (evalVOp bv64RingModel inputs) (tape, ok0)).1.length → k < depth →
      prevRegs (2 * k + 1) = vTapeGet bv64RingModel (ops.foldl (evalVOp bv64RingModel inputs) (tape, ok0)).1 k) →
    (∀ k, k < tape.length → k < depth + 1 → nextRegs (2 * k + 1) = vTapeGet bv64RingModel tape k) →
    let res := evalCirctNodes (fun i => vTapeGet bv64RingModel inputs i) prevRegs
      (2 * tape.length) (compileCirctWireStages tape.length ops) wires nextRegs cOk
    let finalTape := (ops.foldl (evalVOp bv64RingModel inputs) (tape, ok0)).1
    (∀ k, k < finalTape.length → res.1 (2 * k + 1) = prevRegs (2 * k + 1)) ∧
    (∀ k, k < finalTape.length → k < depth + 1 →
      res.2.1 (2 * k + 1) = vTapeGet bv64RingModel finalTape k) ∧
    res.2.2 = cOk
  | [], _, _, _, _, _, _, hW, _, hN => ⟨hW, hN, rfl⟩
  | op :: rest, tape, ok0, ⟨hOpWf, hRestWf⟩, wires, nextRegs, cOk, hW, hPrev, hNext => by
    let inFn := fun i => vTapeGet bv64RingModel inputs i
    -- Helper to discharge the common inductive step for any non-assertZero op producing `val`
    have hWireStep : ∀ (val : BitVec 64) (node : CirctNode),
        compileCirctWireStages tape.length (op :: rest) =
          [node, .seqCompReg (2 * tape.length) 0#64] ++ compileCirctWireStages (tape.length + 1) rest →
        evalVOp bv64RingModel inputs (tape, ok0) op = (tape ++ [val], ok0) →
        (tape.length < depth + 1 →
          (evalCirctNodes inFn prevRegs (2 * tape.length) [node] wires nextRegs cOk).1 (2 * tape.length) = val) →
        (∀ k, k < tape.length →
          (evalCirctNodes inFn prevRegs (2 * tape.length) [node] wires nextRegs cOk).1 (2 * k + 1) = wires (2 * k + 1)) →
        (evalCirctNodes inFn prevRegs (2 * tape.length) [node] wires nextRegs cOk).2.1 = nextRegs →
        (evalCirctNodes inFn prevRegs (2 * tape.length) [node] wires nextRegs cOk).2.2 = cOk →
        let res := evalCirctNodes inFn prevRegs (2 * tape.length)
          (compileCirctWireStages tape.length (op :: rest)) wires nextRegs cOk
        let finalTape := ((op :: rest).foldl (evalVOp bv64RingModel inputs) (tape, ok0)).1
        (∀ k, k < finalTape.length → res.1 (2 * k + 1) = prevRegs (2 * k + 1)) ∧
        (∀ k, k < finalTape.length → k < depth + 1 →
          res.2.1 (2 * k + 1) = vTapeGet bv64RingModel finalTape k) ∧
        res.2.2 = cOk := by
      intro val node hStages hEval hNodeVal hNodePresW hNodePresR hNodePresOk
      have hTwo : evalCirctNodes inFn prevRegs (2 * tape.length)
          [node, .seqCompReg (2 * tape.length) 0#64] wires nextRegs cOk =
          let r0 := evalCirctNodes inFn prevRegs (2 * tape.length) [node] wires nextRegs cOk
          (setBvWire r0.1 (2 * tape.length + 1) (prevRegs (2 * tape.length + 1)),
           setBvWire r0.2.1 (2 * tape.length + 1) (r0.1 (2 * tape.length)),
           r0.2.2) := by
        have hSplit : [node, .seqCompReg (2 * tape.length) 0#64] =
            [node] ++ [.seqCompReg (2 * tape.length) 0#64] := rfl
        rw [hSplit, evalCirctNodes_append]
        rfl
      dsimp only [List.foldl]
      rw [hStages, hEval, evalCirctNodes_append, hTwo]
      have hLen : (tape ++ [val]).length = tape.length + 1 := by simp
      have hIdx : 2 * tape.length + ([node, .seqCompReg (2 * tape.length) 0#64] : List CirctNode).length =
          2 * (tape ++ [val]).length := by simp; omega
      rw [hIdx]
      dsimp only
      rw [hNodePresR, hNodePresOk]
      have hRestWf' : WellFormedVProgFrom (tape ++ [val]).length rest := by
        rw [hLen]
        cases op <;> try (simp [evalVOp] at hEval)
        all_goals exact hRestWf
      have hPrev' : ∀ k, k < (rest.foldl (evalVOp bv64RingModel inputs) (tape ++ [val], ok0)).1.length →
          k < depth → prevRegs (2 * k + 1) =
            vTapeGet bv64RingModel (rest.foldl (evalVOp bv64RingModel inputs) (tape ++ [val], ok0)).1 k := by
        simpa [List.foldl, hEval] using hPrev
      rw [← hLen]
      refine evalCirctWireStages_step inputs prevRegs depth rest (tape ++ [val]) ok0
        hRestWf' _ _ cOk ?_ hPrev' ?_
      · intro k hk
        rw [hLen] at hk
        by_cases hEq : k = tape.length
        · subst hEq; simp [setBvWire]
        · have hLt : k < tape.length := by omega
          have hNe : (2 * k + 1 == 2 * tape.length + 1) = false := beq_eq_false_iff_ne.mpr (by omega)
          simp only [setBvWire, hNe, Bool.false_eq_true, ↓reduceIte]
          rw [hNodePresW k hLt, hW k hLt]
      · intro k hk hkd
        rw [vTapeGet_bv64_append]
        rw [hLen] at hk
        by_cases hEq : k = tape.length
        · subst hEq
          simp only [setBvWire, beq_self_eq_true, ↓reduceIte]
          exact hNodeVal hkd
        · have hLt : k < tape.length := by omega
          have hNe1 : (2 * k + 1 == 2 * tape.length + 1) = false := beq_eq_false_iff_ne.mpr (by omega)
          have hNe2 : (k == tape.length) = false := beq_eq_false_iff_ne.mpr hEq
          simp only [setBvWire, hNe1, hNe2, Bool.false_eq_true, ↓reduceIte]
          exact hNext k hLt hkd
    -- Helper to read settled wire `2 * i + 1` when `i < tape.length` and `tape.length < depth + 1`
    have hReadWire : ∀ i, i < tape.length → tape.length < depth + 1 →
        wires (2 * i + 1) = vTapeGet bv64RingModel tape i := by
      intro i hi htd
      have hPref := evalVOp_tape_prefix inputs (op :: rest) tape ok0
      have hiFin : i < ((op :: rest).foldl (evalVOp bv64RingModel inputs) (tape, ok0)).1.length :=
        Nat.lt_of_lt_of_le hi hPref.1
      rw [hW i hi, hPrev i hiFin (by omega), hPref.2 i hi]
    cases op with
    | assertZero i =>
      exact evalCirctWireStages_step inputs prevRegs depth rest tape
        (ok0 && decide (vTapeGet bv64RingModel tape i = 0#64)) hRestWf wires nextRegs cOk
        hW hPrev hNext
    | loadConst c =>
      exact hWireStep c (.hwConst c) rfl rfl
        (fun _ => by simp [evalCirctNodes, setBvWire])
        (fun k hk => by simp [evalCirctNodes, setBvWire, show (2 * k + 1 == 2 * tape.length) = false from beq_eq_false_iff_ne.mpr (by omega)])
        rfl rfl
    | loadInput i =>
      exact hWireStep (vTapeGet bv64RingModel inputs i) (.hwInput i) rfl rfl
        (fun _ => by simp [evalCirctNodes, setBvWire, inFn])
        (fun k hk => by simp [evalCirctNodes, setBvWire, show (2 * k + 1 == 2 * tape.length) = false from beq_eq_false_iff_ne.mpr (by omega)])
        rfl rfl
    | addWires i j =>
      exact hWireStep _ (.combAdd (2 * i + 1) (2 * j + 1)) rfl rfl
        (fun htd => by simp [evalCirctNodes, setBvWire, hReadWire i hOpWf.1 htd, hReadWire j hOpWf.2 htd, bv64RingModel])
        (fun k hk => by simp [evalCirctNodes, setBvWire, show (2 * k + 1 == 2 * tape.length) = false from beq_eq_false_iff_ne.mpr (by omega)])
        rfl rfl
    | subWires i j =>
      exact hWireStep _ (.combSub (2 * i + 1) (2 * j + 1)) rfl rfl
        (fun htd => by simp [evalCirctNodes, setBvWire, hReadWire i hOpWf.1 htd, hReadWire j hOpWf.2 htd, bv64_sub_eq_add_neg, bv64RingModel])
        (fun k hk => by simp [evalCirctNodes, setBvWire, show (2 * k + 1 == 2 * tape.length) = false from beq_eq_false_iff_ne.mpr (by omega)])
        rfl rfl
    | mulWires i j =>
      exact hWireStep _ (.combMul (2 * i + 1) (2 * j + 1)) rfl rfl
        (fun htd => by simp [evalCirctNodes, setBvWire, hReadWire i hOpWf.1 htd, hReadWire j hOpWf.2 htd, bv64RingModel])
        (fun k hk => by simp [evalCirctNodes, setBvWire, show (2 * k + 1 == 2 * tape.length) = false from beq_eq_false_iff_ne.mpr (by omega)])
        rfl rfl
    | negWire i =>
      exact hWireStep _ (.combNeg (2 * i + 1)) rfl rfl
        (fun htd => by simp [evalCirctNodes, setBvWire, hReadWire i hOpWf htd, bv64RingModel])
        (fun k hk => by simp [evalCirctNodes, setBvWire, show (2 * k + 1 == 2 * tape.length) = false from beq_eq_false_iff_ne.mpr (by omega)])
        rfl rfl
    | scaleWire c i =>
      exact hWireStep _ (.combScale c (2 * i + 1)) rfl rfl
        (fun htd => by simp [evalCirctNodes, setBvWire, hReadWire i hOpWf htd, bv64RingModel])
        (fun k hk => by simp [evalCirctNodes, setBvWire, show (2 * k + 1 == 2 * tape.length) = false from beq_eq_false_iff_ne.mpr (by omega)])
        rfl rfl

private theorem evalCirctAsserts_sound (inputs : List (BitVec 64)) (prevRegs : Nat → BitVec 64)
    (finalTape : List (BitVec 64)) :
    (ops : List (VOp (BitVec 64))) → (tape : List (BitVec 64)) → (ok0 : Bool) →
    (baseIdx : Nat) → 2 * finalTape.length ≤ baseIdx →
    (hPref : tape.length ≤ finalTape.length ∧
      ∀ k, k < tape.length → vTapeGet bv64RingModel finalTape k = vTapeGet bv64RingModel tape k) →
    (hEnd : (ops.foldl (evalVOp bv64RingModel inputs) (tape, ok0)).1 = finalTape) →
    WellFormedVProgFrom tape.length ops →
    (wires nextRegs : Nat → BitVec 64) →
    (∀ k, k < finalTape.length → wires (2 * k + 1) = vTapeGet bv64RingModel finalTape k) →
    let res := evalCirctNodes (fun i => vTapeGet bv64RingModel inputs i) prevRegs
      baseIdx (compileCirctAsserts ops) wires nextRegs ok0
    res.2.1 = nextRegs ∧
    res.2.2 = (ops.foldl (evalVOp bv64RingModel inputs) (tape, ok0)).2
  | [], _, _, _, _, _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | op :: rest, tape, ok0, baseIdx, hBase, hPref, hEnd, ⟨hOpWf, hRestWf⟩, wires, nextRegs, hW => by
    cases op with
    | assertZero i =>
      have hiFin : i < finalTape.length := Nat.lt_of_lt_of_le hOpWf hPref.1
      have hWi : wires (2 * i + 1) = vTapeGet bv64RingModel tape i := by
        rw [hW i hiFin, hPref.2 i hOpWf]
      have hEqBool : (vTapeGet bv64RingModel tape i == 0#64) =
          decide (vTapeGet bv64RingModel tape i = 0#64) := by
        by_cases hz : vTapeGet bv64RingModel tape i = 0#64
        · simp [hz]
        · have hNe : (vTapeGet bv64RingModel tape i == 0#64) = false := beq_eq_false_iff_ne.mpr hz
          simp [hz, hNe]
      dsimp only [compileCirctAsserts, evalCirctNodes, List.foldl, evalVOp, bv64RingModel]
      rw [hWi, hEqBool]
      refine evalCirctAsserts_sound inputs prevRegs finalTape rest tape
        (ok0 && decide (vTapeGet bv64RingModel tape i = 0#64)) (baseIdx + 1) (by omega)
        hPref hEnd hRestWf _ nextRegs ?_
      intro k hk
      have hNe : (2 * k + 1 == baseIdx) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp only [setBvWire, hNe, Bool.false_eq_true, ↓reduceIte]
      exact hW k hk
    | loadConst c =>
      have hSubPref := evalVOp_tape_prefix inputs rest (tape ++ [c]) ok0
      simp only [List.foldl, evalVOp] at hEnd
      rw [hEnd] at hSubPref
      exact evalCirctAsserts_sound inputs prevRegs finalTape rest (tape ++ [c]) ok0 baseIdx hBase
        hSubPref hEnd (by simpa using hRestWf) wires nextRegs hW
    | loadInput i =>
      have hSubPref := evalVOp_tape_prefix inputs rest (tape ++ [vTapeGet bv64RingModel inputs i]) ok0
      simp only [List.foldl, evalVOp] at hEnd
      rw [hEnd] at hSubPref
      exact evalCirctAsserts_sound inputs prevRegs finalTape rest _ ok0 baseIdx hBase
        hSubPref hEnd (by simpa using hRestWf) wires nextRegs hW
    | addWires i j =>
      have hSubPref := evalVOp_tape_prefix inputs rest
        (tape ++ [bv64RingModel.add (vTapeGet bv64RingModel tape i) (vTapeGet bv64RingModel tape j)]) ok0
      simp only [List.foldl, evalVOp] at hEnd
      rw [hEnd] at hSubPref
      exact evalCirctAsserts_sound inputs prevRegs finalTape rest _ ok0 baseIdx hBase
        hSubPref hEnd (by simpa using hRestWf) wires nextRegs hW
    | subWires i j =>
      have hSubPref := evalVOp_tape_prefix inputs rest
        (tape ++ [bv64RingModel.add (vTapeGet bv64RingModel tape i) (bv64RingModel.neg (vTapeGet bv64RingModel tape j))]) ok0
      simp only [List.foldl, evalVOp] at hEnd
      rw [hEnd] at hSubPref
      exact evalCirctAsserts_sound inputs prevRegs finalTape rest _ ok0 baseIdx hBase
        hSubPref hEnd (by simpa using hRestWf) wires nextRegs hW
    | mulWires i j =>
      have hSubPref := evalVOp_tape_prefix inputs rest
        (tape ++ [bv64RingModel.mul (vTapeGet bv64RingModel tape i) (vTapeGet bv64RingModel tape j)]) ok0
      simp only [List.foldl, evalVOp] at hEnd
      rw [hEnd] at hSubPref
      exact evalCirctAsserts_sound inputs prevRegs finalTape rest _ ok0 baseIdx hBase
        hSubPref hEnd (by simpa using hRestWf) wires nextRegs hW
    | negWire i =>
      have hSubPref := evalVOp_tape_prefix inputs rest
        (tape ++ [bv64RingModel.neg (vTapeGet bv64RingModel tape i)]) ok0
      simp only [List.foldl, evalVOp] at hEnd
      rw [hEnd] at hSubPref
      exact evalCirctAsserts_sound inputs prevRegs finalTape rest _ ok0 baseIdx hBase
        hSubPref hEnd (by simpa using hRestWf) wires nextRegs hW
    | scaleWire c i =>
      have hSubPref := evalVOp_tape_prefix inputs rest
        (tape ++ [bv64RingModel.mul c (vTapeGet bv64RingModel tape i)]) ok0
      simp only [List.foldl, evalVOp] at hEnd
      rw [hEnd] at hSubPref
      exact evalCirctAsserts_sound inputs prevRegs finalTape rest _ ok0 baseIdx hBase
        hSubPref hEnd (by simpa using hRestWf) wires nextRegs hW

private theorem circt_pipeline_fill (inputs : List (BitVec 64)) (prog : List (VOp (BitVec 64)))
    (hWf : WellFormedVProg prog) :
    let net := compileVProgToCirct prog
    let finalTape := (evalVProg bv64RingModel inputs prog).1
    ∀ t, ∀ k, k < finalTape.length → k < t →
      (runCirctCycles (fun i => vTapeGet bv64RingModel inputs i) net t initCirctState).regVals (2 * k + 1) =
        vTapeGet bv64RingModel finalTape k := by
  intro net finalTape t
  have hStep : ∀ (st : CirctState) (depth : Nat),
      (∀ k, k < finalTape.length → k < depth → st.regVals (2 * k + 1) = vTapeGet bv64RingModel finalTape k) →
      ∀ k, k < finalTape.length → k < depth + 1 →
        (stepCirctCycle (fun i => vTapeGet bv64RingModel inputs i) net st).regVals (2 * k + 1) =
          vTapeGet bv64RingModel finalTape k := by
    intro st depth hInv
    unfold stepCirctCycle
    dsimp only [net, compileVProgToCirct]
    rw [evalCirctNodes_append]
    have hPhase1 := evalCirctWireStages_step inputs st.regVals depth prog [] true hWf
      (fun _ => 0#64) st.regVals true (fun _ h => nomatch h) hInv (fun _ h => nomatch h)
    intro k hk hkd
    have hBase : 2 * k + 1 < 0 + (compileCirctWireStages 0 prog).length := by
      rw [compileCirctWireStages_len, Nat.zero_add]
      have hLen : finalTape.length = countWireOps prog := by
        simpa [finalTape, evalVProg] using evalVProg_tape_len_eq_countWireOps inputs prog [] true
      omega
    rw [evalCirctNodes_reg_preserved_lt _ _ _ _ _ hBase]
    exact hPhase1.2.1 k hk hkd
  -- Prove by induction on `t` using tail-step helper
  have hRunAdd : ∀ (n : Nat) (st : CirctState),
      runCirctCycles (fun i => vTapeGet bv64RingModel inputs i) net (n + 1) st =
        stepCirctCycle (fun i => vTapeGet bv64RingModel inputs i) net
          (runCirctCycles (fun i => vTapeGet bv64RingModel inputs i) net n st) := by
    intro n
    induction n with
    | zero => intro st; rfl
    | succ m ih => intro st; exact ih (stepCirctCycle _ net st)
  induction t with
  | zero => intro k _ hk0; omega
  | succ d ih =>
    rw [hRunAdd d initCirctState]
    exact hStep _ d ih

/-- **Cycle-Delayed `CIRCT` Pipeline Functional Equivalence (`compileVProgToCirct_pipeline_sound`):**
For any topologically well-formed `WellFormedVProg prog`, clocking the compiled `Seq.CompReg`-staged
`CirctNetlist` for `net.stageLatency + 1` cycles under constant `inputs` settles every wire stage
`2 * k + 1` to the exact `evalVProg bv64RingModel` tape value and produces the exact assertion
verdict `stEnd.ok = ok`. -/
theorem compileVProgToCirct_pipeline_sound (inputs : List (BitVec 64))
    (prog : List (VOp (BitVec 64)))
    (hWf : WellFormedVProg prog) :
    let net := compileVProgToCirct prog
    let (tape, ok) := evalVProg bv64RingModel inputs prog
    let stEnd := runCirctCycles (fun i => vTapeGet bv64RingModel inputs i) net
      (net.stageLatency + 1) initCirctState
    stEnd.ok = ok ∧
    (∀ k, k < tape.length → stEnd.regVals (2 * k + 1) = vTapeGet bv64RingModel tape k) := by
  let inFn := fun i => vTapeGet bv64RingModel inputs i
  let net := compileVProgToCirct prog
  let finalTape := (evalVProg bv64RingModel inputs prog).1
  have hTapeLen : finalTape.length = net.stageLatency := by
    simpa [finalTape, net, compileVProgToCirct, evalVProg] using
      evalVProg_tape_len_eq_countWireOps inputs prog [] true
  have hRunAdd : ∀ (n : Nat) (st : CirctState),
      runCirctCycles inFn net (n + 1) st = stepCirctCycle inFn net (runCirctCycles inFn net n st) := by
    intro n
    induction n with
    | zero => intro st; rfl
    | succ m ih => intro st; exact ih (stepCirctCycle inFn net st)
  have hSettled : ∀ k, k < finalTape.length →
      (runCirctCycles inFn net net.stageLatency initCirctState).regVals (2 * k + 1) =
        vTapeGet bv64RingModel finalTape k := by
    intro k hk
    exact circt_pipeline_fill inputs prog hWf net.stageLatency k hk (by omega)
  have hFinalRegs : ∀ k, k < finalTape.length →
      (runCirctCycles inFn net (net.stageLatency + 1) initCirctState).regVals (2 * k + 1) =
        vTapeGet bv64RingModel finalTape k := by
    intro k hk
    exact circt_pipeline_fill inputs prog hWf (net.stageLatency + 1) k hk (by omega)
  refine ⟨?_, hFinalRegs⟩
  change (runCirctCycles inFn net (net.stageLatency + 1) initCirctState).ok =
    (evalVProg bv64RingModel inputs prog).2
  rw [hRunAdd net.stageLatency initCirctState]
  let stLat := runCirctCycles inFn net net.stageLatency initCirctState
  unfold stepCirctCycle
  dsimp only [net, compileVProgToCirct]
  rw [evalCirctNodes_append]
  have hPhase1 := evalCirctWireStages_step inputs stLat.regVals net.stageLatency prog [] true hWf
    (fun _ => 0#64) stLat.regVals true (fun _ h => nomatch h)
    (fun k hk _ => hSettled k hk) (fun _ h => nomatch h)
  dsimp only [List.length_nil, Nat.mul_zero] at hPhase1
  let r1 := evalCirctNodes inFn stLat.regVals 0 (compileCirctWireStages 0 prog)
    (fun _ => 0#64) stLat.regVals true
  have hWiresSettled : ∀ k, k < finalTape.length →
      r1.1 (2 * k + 1) = vTapeGet bv64RingModel finalTape k := by
    intro k hk
    exact (hPhase1.1 k hk).trans (hSettled k hk)
  have hBase : 2 * finalTape.length ≤ 0 + (compileCirctWireStages 0 prog).length := by
    rw [compileCirctWireStages_len, Nat.zero_add, hTapeLen]
    exact Nat.le_refl _
  have hOk1 : r1.2.2 = true := hPhase1.2.2
  have hPhase2 := evalCirctAsserts_sound inputs stLat.regVals finalTape prog [] true
    (0 + (compileCirctWireStages 0 prog).length) hBase
    ⟨Nat.zero_le _, fun _ h => nomatch h⟩ rfl hWf r1.1 r1.2.1 hWiresSettled
  change (evalCirctNodes inFn stLat.regVals (0 + (compileCirctWireStages 0 prog).length)
    (compileCirctAsserts prog) r1.1 r1.2.1 r1.2.2).2.2 = _
  rw [hOk1]
  exact hPhase2.2

/-- Render one `CirctNode` at index `idx` to `CIRCT`-style SystemVerilog (`hw`/`comb`/`seq`). -/
@[expose] def renderCirctNodeSV (idx : Nat) : CirctNode → String
  | .hwConst v =>
    s!"  assign w_{idx} = 64'd{v.toNat};\n"
  | .hwInput i =>
    s!"  assign w_{idx} = in_word_{i};\n"
  | .combAdd i j =>
    s!"  assign w_{idx} = w_{i} + w_{j};\n"
  | .combSub i j =>
    s!"  assign w_{idx} = w_{i} - w_{j};\n"
  | .combMul i j =>
    s!"  assign w_{idx} = w_{i} * w_{j};\n"
  | .combNeg i =>
    s!"  assign w_{idx} = 64'd0 - w_{i};\n"
  | .combScale k i =>
    s!"  assign w_{idx} = 64'd{k.toNat} * w_{i};\n"
  | .combPastCsa x y z modeGf2 =>
    let modeBit := if modeGf2 then "1'b1" else "1'b0"
    s!"  assign w_{idx} = (w_{x} ^ w_{y} ^ w_{z}); // PAST 3:2 CSA modeGf2={modeBit}\n"
  | .seqCompReg src initVal =>
    s!"  always_ff @(posedge clk) begin\n" ++
    s!"    if (!rst_n) r_{idx} <= 64'd{initVal.toNat};\n" ++
    s!"    else        r_{idx} <= w_{src};\n" ++
    s!"  end\n" ++
    s!"  assign w_{idx} = r_{idx};\n"
  | .combAssertZero src =>
    s!"  assign w_{idx} = w_{src};\n" ++
    s!"  assign chk_{idx} = (w_{idx} == 64'd0);\n"

@[expose] def renderCirctNodesAux : Nat → List CirctNode → String
  | _, [] => ""
  | idx, n :: rest => renderCirctNodeSV idx n ++ renderCirctNodesAux (idx + 1) rest

@[expose] def collectAssertWireIds : Nat → List CirctNode → List Nat
  | _, [] => []
  | idx, .combAssertZero _ :: rest => idx :: collectAssertWireIds (idx + 1) rest
  | idx, _ :: rest => collectAssertWireIds (idx + 1) rest

/-- Render a complete `CIRCT`-style SystemVerilog module (`aurora_past_pipe`) parameterized by
`ResCap` (`II`) and `TimelineInterval` stability window metadata. -/
@[expose] def renderCirctSystemVerilog (modName : String) (numInputs : Nat)
    (cap : Aurora.Hardware.ResCap) (win : EventWindow) (net : CirctNetlist) : String :=
  let inPorts := String.join ((List.range numInputs).map fun i =>
    s!"  input  logic [63:0] in_word_{i},\n")
  let wireDecls := String.join ((List.range net.nodes.length).map fun i =>
    s!"  logic [63:0] w_{i};\n")
  let regDecls := String.join ((List.range net.nodes.length).map fun i =>
    match net.nodes[i]? with
    | some (.seqCompReg _ _) => s!"  logic [63:0] r_{i};\n"
    | some (.combAssertZero _) => s!"  logic chk_{i};\n"
    | _ => "")
  -- Registered compressor tap on the first three input lanes. The same carry
  -- plane serves integer and RNS arithmetic, with carry gated off for GF(2).
  let tapPorts := if numInputs < 3 then "" else
    "  input  logic        mode_gf2,\n" ++
    "  output logic [63:0] csa_sum,\n" ++
    "  output logic [63:0] csa_carry,\n"
  let tap := if numInputs < 3 then "" else
    "  // PAST csa3to2: value = csa_sum + (csa_carry << 1) in integer mode.\n" ++
    "  always_ff @(posedge clk) begin\n" ++
    "    if (!rst_n) begin\n" ++
    "      csa_sum <= '0;\n" ++
    "      csa_carry <= '0;\n" ++
    "    end else begin\n" ++
    "      csa_sum <= in_word_0 ^ in_word_1 ^ in_word_2;\n" ++
    "      csa_carry <= mode_gf2 ? 64'd0 : ((in_word_0 & in_word_1) |\n" ++
    "                    (in_word_2 & (in_word_0 ^ in_word_1)));\n" ++
    "    end\n" ++
    "  end\n"
  -- runCirctCycles is proved for a stable vector. A resource's issue interval
  -- does not make an unbalanced dataflow graph safe for streaming vectors.
  let cycles := net.stageLatency + 1
  let width := Nat.log2 cycles + 1
  let lanes := List.range numInputs
  let lastDecls := String.join (lanes.map fun i => s!"  logic [63:0] last_{i};\n")
  let stable := if numInputs == 0 then "1'b1" else
    String.intercalate " && " (lanes.map fun i => s!"(in_word_{i} == last_{i})")
  let capture := String.join (lanes.map fun i => s!"    last_{i} <= in_word_{i};\n")
  let validity :=
    lastDecls ++ s!"  logic [{width-1}:0] stable_cycles;\n" ++
    "  logic unchanged;\n" ++
    s!"  assign unchanged = {stable};\n" ++
    "  always_ff @(posedge clk) begin\n" ++ capture ++
    "    if (!rst_n) stable_cycles <= '0;\n" ++
    s!"    else if (!unchanged) stable_cycles <= {width}'d1;\n" ++
    s!"    else if (stable_cycles < {width}'d{cycles}) stable_cycles <= stable_cycles + 1'b1;\n" ++
    "  end\n" ++
    s!"  assign verify_valid = rst_n && unchanged && (stable_cycles == {width}'d{cycles});\n"
  let asserts := collectAssertWireIds 0 net.nodes
  let okExpr := match asserts with
    | [] => "1'b1"
    | xs => String.intercalate " & " (xs.map fun i => s!"chk_{i}")
  s!"// Generated by Aurora verified CIRCT RTL emitter (ResCap unit={cap.unitId} II={cap.ii}, " ++
  s!"window=[{win.startTick},{win.endTick}) on clk={win.clockId}, latency={net.stageLatency})\n" ++
  s!"// Hold inputs for {cycles} clocks. Sample verify_ok only while verify_valid is high.\n" ++
  s!"module {modName} (\n" ++
  "  input  logic        clk,\n" ++
  "  input  logic        rst_n,\n" ++
  inPorts ++ tapPorts ++
  "  output logic        verify_valid,\n" ++
  "  output logic        verify_ok\n" ++
  ");\n" ++
  wireDecls ++
  regDecls ++ validity ++ tap ++
  renderCirctNodesAux 0 net.nodes ++
  s!"  assign verify_ok = verify_valid & ({okExpr});\n" ++
  "endmodule\n"

/-! ## 6. Closed Inhabitedness Witnesses (`aurora-lint` Gate 4) -/

@[expose] def sampleClock : ClockDomain :=
  { id := 0, periodPs := 1000, periodPos := by decide }

@[expose] def sampleWindow : EventWindow :=
  mkEventWindow sampleClock 2 6 (by decide)

@[expose] def sampleResCap : Aurora.Hardware.ResCap :=
  { unitId := 0, ii := 1, ii_pos := by decide }

/-- Closed inhabitedness witness for `SignalStableOn`, `ResCapIssueSlot`, `WellFormedVOpAt`,
`WellFormedVProgFrom`, and `WellFormedVProg`. -/
theorem circtTimeline_predicates_witnessed :
    SignalStableOn (fun _ : Nat => (42#64 : BitVec 64)) sampleWindow ∧
    ResCapIssueSlot sampleResCap 3 3 ∧
    WellFormedVOpAt 1 (.assertZero 0) ∧
    WellFormedVProgFrom 0 [.loadConst 0#64, .assertZero 0] ∧
    WellFormedVProg [.loadConst 0#64, .assertZero 0] :=
  ⟨fun _ _ _ _ _ _ => rfl,
   ⟨Nat.le_refl 3, by decide⟩,
   Nat.zero_lt_one,
   ⟨trivial, Nat.zero_lt_one, trivial⟩,
   ⟨trivial, Nat.zero_lt_one, trivial⟩⟩

end Aurora.Target.Circt

end
