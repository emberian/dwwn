module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Link.SemanticType.Core
public import Aurora.Lift.SkewMosaicCfg.Program
public import Aurora.Lift.SkewMosaicCfg.Stitch
public import Aurora.Lift.SkewMosaicCfg.Ports

/-!
# Operational refinement for a mosaic of ISA regions

A book supplies fuel bounds and candidate PCs. The machine table supplies
the semantics. At a cut we carry the full machine state to the next
region and expose an ordered projection to the circuit. This matters for
machines whose public valuation omits code, host buffers or frame state.

The verifier replays the mounted semantics. The rank-one rows enforce
the boundary, effect and charge claims of this replay. They do not
arithmetize the host implementation of an arbitrary machine signature.
-/

set_option autoImplicit false
@[expose] public section
namespace Aurora.Lift.SkewMosaicCfg

open Aurora.Proof.MBP Aurora.Proof.ProvableCircuit Aurora.Proof.MosaicHolography
open Aurora.Core.Syntax (StepObs Hash256)

structure Isa (M : Machine) (Sig : MachineSig) where
  table : Table M Sig
  registers : List Sig.Reg
  addr : Sig.Addr → BitVec 64
  word : Sig.Word → Nat
  memory : M.State → WordMemory
  stackBase : M.State → Option UInt64
  calls : M.State → M.Op → M.State → List CallRecord
  code : M.State → Array UInt64
  bulk : M.State → M.Op → M.State → Option BulkSpanPorts := fun _ _ _ => none

structure StepEffect where
  pc : Nat
  words : Array UInt64
  charge : Nat
  obs : StepObs
  ports : EffectPorts
  deriving DecidableEq

structure Witness where
  gear : Gear
  tier : Tier
  effects : List StepEffect
  wires : Array Int

def events (ws : List Witness) := ws.flatMap Witness.effects

def portGroups (ws : List Witness) := ws.map fun w => w.effects.map StepEffect.ports

def StepEffect.encode (e : StepEffect) : List Nat :=
  [e.pc, e.charge, e.words.size] ++ e.words.toList.map UInt64.toNat ++
    [e.obs.transcriptCount, e.obs.secretDepBranch.toNat, e.obs.pcTrace.length] ++
    e.obs.pcTrace.map BitVec.toNat ++
    EffectPorts.frames (fun a => [a.space, a.addr.toNat, a.byteCount, a.isWrite.toNat])
      e.obs.memAccesses ++ e.ports.encode

variable {M : Machine} {Sig : MachineSig} (I : Isa M Sig)

def Isa.pc (s : M.State) := (I.addr (I.table.enc s).pc).toNat
def Isa.meter (s : M.State) := (I.table.enc s).meter
def Isa.regs (s : M.State) := I.registers.map fun r => I.word ((I.table.enc s).regs r)

/-- Preserve terminal outcomes, including fetch faults, without fabricating
a successor for a fault or executing through an environment request. -/
def terminal (_I : Isa M Sig) (s : M.State) : IsaStepOutcome M.State M.EnvReq := M.step s

def terminalCalls (s : M.State) : List CallRecord :=
  match M.fetch s, terminal I s with
  | some op, .envCall _ resume => I.calls s op resume
  | _, _ => []

def observeStep (s : M.State) (op : M.Op) (t : M.State) : StepEffect :=
  let obs := (evalStepRegion (I.table.sem op) (I.table.enc s)).2
  let trace := obs.toCoreStepObs I.addr
  let ps := observePorts (I.memory s) (I.memory t) trace (I.calls s op t) (I.stackBase s)
  ⟨I.pc s, I.code s, obs.stepCycles, trace, { ps with bulk := I.bulk s op t }⟩

/-- This step has no book, gear or witness input. It follows only the
reference machine and its table, and stops at a non-continuing outcome. -/
def stepIsa (s : M.State) : Option (M.State × StepEffect) :=
  match M.fetch s with
  | none => none
  | some op =>
    match M.step s with
    | .next t => some (t, observeStep I s op t)
    | _ => none

theorem stepIsa_exact (s t : M.State) (e : StepEffect)
    (h : stepIsa I s = some (t,e)) :
    M.step s = .next t ∧ I.meter t + e.charge = I.meter s := by
  unfold stepIsa at h
  cases hf : M.fetch s with
  | none => rw [hf] at h; cases h
  | some op =>
    rw [hf] at h
    cases hm : M.step s <;> rw [hm] at h <;> cases h
    exact ⟨rfl, table_step_meter I.table _ _ _ hf hm⟩

theorem eraseEffects {s t : M.State} {xs : List StepEffect}
    (h : iterIsa (stepIsa I) xs.length s = some (t,xs)) :
    runMachineSteps M xs.length s = some t := by
  have p := path_of_iterIsa h
  clear h
  induction p with
  | nil => rfl
  | cons he _ ih =>
    rw [List.length_cons, runMachineSteps, (stepIsa_exact I _ _ _ he).1]
    exact ih

/-- Recover the existing table runner, retaining the complete observation
record, including page walks and data-operand timing flags. -/
def Traced (s t : M.State) (xs : List StepEffect) : Prop :=
  ∃ tr, Aurora.Link.runTracedSteps I.table xs.length s = some (t,tr) ∧
    tr.map (fun o => o.toCoreStepObs I.addr) = xs.map StepEffect.obs ∧
    tr.map IsaStepObs.stepCycles = xs.map StepEffect.charge

theorem tableTrace {s t : M.State} {xs : List StepEffect}
    (h : iterIsa (stepIsa I) xs.length s = some (t,xs)) : Traced I s t xs := by
  have path := path_of_iterIsa h
  clear h
  induction path with
  | nil => exact ⟨[], rfl, rfl, rfl⟩
  | @cons a m z e es hs _ ih =>
    have hm := (stepIsa_exact I a m e hs).1
    obtain ⟨tr, ht, ho, hc⟩ := ih
    change stepIsa I a = some (m,e) at hs
    unfold stepIsa at hs
    cases hf : M.fetch a with
    | none => rw [hf] at hs; cases hs
    | some op =>
      rw [hf, hm] at hs
      cases hs
      refine ⟨(evalStepRegion (I.table.sem op) (I.table.enc a)).2 :: tr, ?_, ?_, ?_⟩
      · simp only [List.length_cons, Aurora.Link.runTracedSteps, hf, hm, ht]
      · rw [List.map_cons, List.map_cons, ho]; rfl
      · rw [List.map_cons, List.map_cons, hc]; rfl

variable (b : SkewMosaicCfgBook)

/-- Each dispatch follows actual successors until it leaves the compiled
PC set or exhausts the unrolling budget. No probe of the unchosen arm.
An image mismatch fails the region instead of retrying it from the entry. -/
def walk (p : Plan) : Nat → M.State → Option (M.State × List StepEffect)
  | 0, s => some (s, [])
  | n+1, s =>
    if p.pcs.contains (I.pc s) then
      match stepIsa I s with
      | none => some (s, [])
      | some (m, e) =>
        if readCode b e.pc e.words then
          match walk p n m with
          | none => none
          | some (t, es) => some (t, e :: es)
        else none
    else some (s, [])

def Authenticated (root : Hash256) (xs : List StepEffect) : Prop :=
  ∀ e ∈ xs, authenticatedRead b root e.pc e.words = true

theorem walk_sound (p : Plan) (n : Nat) (s t : M.State) (xs : List StepEffect)
    (h : walk I b p n s = some (t,xs)) :
    iterIsa (stepIsa I) xs.length s = some (t,xs) ∧ Authenticated b (imageRoot b) xs := by
  induction n generalizing s xs with
  | zero =>
    rw [walk] at h
    cases h
    exact ⟨rfl, fun _ he => by cases he⟩
  | succ n ih =>
    rw [walk] at h
    split at h
    · split at h
      · cases h
        exact ⟨rfl, fun _ he => by cases he⟩
      · rename_i m e he
        split at h
        · rename_i ok
          split at h
          · cases h
          · rename_i u es ht
            cases h
            have tail := ih _ _ ht
            constructor
            · exact (Path.cons (m := m) he (path_of_iterIsa tail.1)).run
            · intro a ha
              rcases List.mem_cons.mp ha with rfl | ha
              · exact readCode_authenticated b ok
              · exact tail.2 _ ha
        · cases h
    · cases h
      exact ⟨rfl, fun _ he => by cases he⟩

/-- Placement belongs to an invocation. Re-entering the same loop body
allocates another disjoint subcube, even if its path length changes. -/
structure SkewCfgRegion (R : Type) where
  plan : Plan
  circuit : ProvableCircuit R
  layout : MosaicSubcubeLayout
  segment : Nat
  entryWires : List Nat
  exitWires : List Nat
  effectWires : List Nat
  effects : List EffectPorts

def payload (xs : List StepEffect) := EffectPorts.frames StepEffect.encode xs

def placeRegion (p : Plan) (count capacity slot numRegs : Nat) (xs : List StepEffect) :
    SkewCfgRegion Int :=
  let k := (payload xs).length
  ⟨p, portCircuit intRingModel numRegs k, portLayout count capacity, slot,
   List.range (numRegs + 2), List.range' (numRegs + 2) (numRegs + 2),
   List.range' (2*numRegs + 4) (k+1), xs.map StepEffect.ports⟩

def publicPorts (s t : M.State) (xs : List StepEffect) : Array Int :=
  portValues (I.pc s) (I.meter s) (I.regs s) (I.pc t) (I.meter t) (I.regs t)
    (xs.map StepEffect.charge).sum (payload xs)

def regionRows (numRegs : Nat) (w : Witness) := 2 * numRegs + 5 + (payload w.effects).length + 1

def capacityFor (numRegs : Nat) : List Witness → Nat
  | [] => 0
  | w :: ws => max (regionRows numRegs w) (capacityFor numRegs ws)

/-- A region carries a checked dispatch, a nonempty operational evaluation,
and a satisfied circuit assigned to its own subcube. -/
structure Accepted (count capacity slot : Nat) (s t : M.State) (w : Witness) : Prop where
  tier : w.tier = (dispatch b w.gear (I.pc s)).tier
  progress : w.effects ≠ []
  execute : let p := dispatch b w.gear (I.pc s)
            walk I b p p.limit s = some (t,w.effects)
  sized : w.wires.size = (publicPorts I s t w.effects).size
  fits : regionRows I.registers.length w ≤ capacity
  index : slot < count
  clear : let r := placeRegion (dispatch b w.gear (I.pc s)) count capacity slot
              (I.regs s).length w.effects
          r.circuit.evalClear intRingModel (publicPorts I s t w.effects) w.wires = true

/-- The shared state index includes information absent from the register
projection. Equality of projected PCs alone would allow rollback. -/
inductive Linked (count capacity : Nat) : M.State → M.State → List Witness → Prop
  | nil (s : M.State) : Linked count capacity s s []
  | cons {s m t : M.State} {w : Witness} {ws : List Witness} :
      Accepted I b count capacity ws.length s m w →
      Linked count capacity m t ws → Linked count capacity s t (w :: ws)

def Satisfied (s t : M.State) (ws : List Witness) : Prop :=
  Linked I b ws.length (capacityFor I.registers.length ws) s t ws

theorem Accepted.exact {count cap slot : Nat} {s t : M.State} {w : Witness}
    (h : Accepted I b count cap slot s t w) :
    w.wires = publicPorts I s t w.effects ∧
      I.meter t + (w.effects.map StepEffect.charge).sum = I.meter s :=
  (portValues_exact (I.pc s) (I.meter s) (I.regs s) (I.pc t) (I.meter t) (I.regs t)
    (w.effects.map StepEffect.charge).sum (payload w.effects) w.wires
    (by simp [Isa.regs]) h.sized).mp h.clear

/-- A fallback receipt executes exactly one decoded instruction and
continues in that instruction's actual post-state. -/
theorem Accepted.fallback_step {count cap slot : Nat} {s t : M.State} {w : Witness}
    (h : Accepted I b count cap slot s t w) (tier : w.tier = .fallback) :
    ∃ e, w.effects = [e] ∧ stepIsa I s = some (t,e) := by
  have hw := h.execute
  dsimp only at hw
  rw [fallback_exact b w.gear (I.pc s) (h.tier.symm.trans tier)] at hw
  change walk I b (fallback (I.pc s)) (0+1) s = some (t,w.effects) at hw
  rw [walk] at hw
  split at hw
  · split at hw
    · exact False.elim (h.progress (Prod.mk.inj (Option.some.inj hw)).2.symm)
    · rename_i m e he
      split at hw
      · rw [walk] at hw
        have eq : (m, [e]) = (t, w.effects) := Option.some.inj hw
        obtain ⟨rfl, hx⟩ := Prod.mk.inj eq
        exact ⟨e, hx.symm, he⟩
      · cases hw
  · exact False.elim (h.progress (Prod.mk.inj (Option.some.inj hw)).2.symm)

/-- Reading a contiguous bank in the flattened allocation never uses an
out-of-bounds default, including in the presence of earlier banks. -/
private theorem bank_selection (pre bank post : List Nat) :
    (List.range' pre.length bank.length).map
      (fun j => ((pre ++ (bank ++ post)).map Int.ofNat).toArray[j]?) =
      bank.map (fun v => some (Int.ofNat v)) := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  have lt : i < bank.length := by simpa using hi
  simp only [List.getElem_map, List.getElem_range', Nat.one_mul, List.getElem?_toArray,
    List.getElem?_map]
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left lt, List.getElem?_eq_getElem lt]
  rfl

/-- An accepted witness can be routed by the region's published indices.
Both continuations appear in machine order, followed by the charge and
the complete effect encoding. All reads succeed. -/
theorem Accepted.project {count cap slot : Nat} {s t : M.State} {w : Witness}
    (h : Accepted I b count cap slot s t w) :
    let r := placeRegion (dispatch b w.gear (I.pc s)) count cap slot I.registers.length w.effects
    let atWire := fun j : Nat => w.wires[j]?
    let encoded := fun v => some (Int.ofNat v)
    r.entryWires.map atWire = (I.pc s :: I.meter s :: I.regs s).map encoded ∧
    r.exitWires.map atWire = (I.pc t :: I.meter t :: I.regs t).map encoded ∧
    r.effectWires.map atWire =
      ((w.effects.map StepEffect.charge).sum :: payload w.effects).map encoded := by
  let first := I.pc s :: I.meter s :: I.regs s
  let last := I.pc t :: I.meter t :: I.regs t
  let data := (w.effects.map StepEffect.charge).sum :: payload w.effects
  have hf : first.length = I.registers.length + 2 := by simp [first, Isa.regs]
  have hl : last.length = I.registers.length + 2 := by simp [last, Isa.regs]
  have hd : data.length = (payload w.effects).length + 1 := rfl
  have banks : w.wires = ((first ++ (last ++ data)).map Int.ofNat).toArray :=
    (Accepted.exact I b h).1
  dsimp only [placeRegion]
  rw [banks, List.range_eq_range']
  refine ⟨?_, ?_, ?_⟩
  · simpa only [List.length_nil, List.nil_append, hf] using bank_selection [] first (last ++ data)
  · simpa only [hf, hl] using bank_selection first last data
  · have hlen : (first ++ last).length = 2 * I.registers.length + 4 := by
      rw [List.length_append, hf, hl]
      omega
    simpa only [hlen, hd, List.append_nil, List.append_assoc] using
      bank_selection (first ++ last) data []

/-- A clear check certifies exactly the assigned subcube in any batch
using this row table. Padding to the batch maximum adds no obligations. -/
theorem Accepted.lifted {count cap slot : Nat} {s t : M.State} {w : Witness}
    (h : Accepted I b count cap slot s t w) (rows : Nat → Array (Words Int))
    (assigned : rows slot = gateTable intRingModel
      (portCircuit intRingModel (I.regs s).length (payload w.effects).length)
      (publicPorts I s t w.effects) w.wires) :
    let L := portLayout count cap
    ∀ x : Fin (circuitDepth cap) → Bool,
      mle intRingModel (packMosaicTable intRingModel L (portDefects intRingModel rows))
        (liftMosaicEvalPoint intRingModel L.ambientVars (portSegment count cap slot)
          (Array.ofFn (intRingModel.ofBoolVec x))) = intRingModel.zero := by
  have fit : (portCircuit intRingModel (I.regs s).length (payload w.effects).length).rows.length ≤ cap := by
    rw [portCircuit_rows, Isa.regs, List.length_map]
    exact h.fits
  exact (portLayout_clear_iff intRingModel count cap rows slot h.index _ _ _ fit assigned).mpr h.clear

/-- Once accepted, both port banks agree by `Accepted.exact`. The prover
can materialize the gate table directly from the witness. -/
def Witness.gateRows (numRegs : Nat) (w : Witness) : Array (Words Int) :=
  gateTable intRingModel (portCircuit intRingModel numRegs (payload w.effects).length)
    w.wires w.wires

/-- The last invocation occupies slot zero. Every earlier invocation is
indexed by the length of the suffix after it, as in the link relation. -/
def batchRows (numRegs : Nat) (ws : List Witness) : Nat → Array (Words Int) :=
  let tables := (ws.reverse.map (Witness.gateRows numRegs)).toArray
  fun i => tables[i]?.getD #[]

/-- A single packed defect table serves all invocations, with enough room
for the longest one and no aliasing when a loop re-enters a region. -/
def Packed (count cap length : Nat) (rows : Nat → Array (Words Int)) : Prop :=
  ∀ slot < length, ∀ x : Fin (circuitDepth cap) → Bool,
    mle intRingModel
      (packMosaicTable intRingModel (portLayout count cap) (portDefects intRingModel rows))
      (liftMosaicEvalPoint intRingModel (portLayout count cap).ambientVars
        (portSegment count cap slot) (Array.ofFn (intRingModel.ofBoolVec x))) = intRingModel.zero

private theorem Linked.packed {count cap : Nat} {s t : M.State} {ws : List Witness}
    (h : Linked I b count cap s t ws) (rows : Nat → Array (Words Int))
    (assigned : ∀ i w, ws.reverse[i]? = some w → rows i = Witness.gateRows I.registers.length w) :
    Packed count cap ws.length rows := by
  unfold Packed
  induction h with
  | nil => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | @cons s m t w ws first _ ih =>
    intro i hi
    rw [List.length_cons] at hi
    rw [List.reverse_cons] at assigned
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · refine ih ?_ i lt
      intro j a hj
      obtain ⟨hj', _⟩ := List.getElem?_eq_some_iff.mp hj
      apply assigned j a
      rw [List.getElem?_append_left hj']
      exact hj
    · apply Accepted.lifted I b first rows
      have heq : rows ws.length = Witness.gateRows I.registers.length w := by
        apply assigned
        rw [List.getElem?_append_right (show ws.reverse.length ≤ ws.length from
          Nat.le_of_eq List.length_reverse),
          List.length_reverse, Nat.sub_self]
        rfl
      rw [heq, Witness.gateRows, Isa.regs, List.length_map, (Accepted.exact I b first).1]

theorem Satisfied.packed {s t : M.State} {ws : List Witness} (h : Satisfied I b s t ws) :
    Packed ws.length (capacityFor I.registers.length ws) ws.length
      (batchRows I.registers.length ws) := by
  refine Linked.packed I b h (batchRows I.registers.length ws) ?_
  intro i w hw
  simp only [batchRows, List.getElem?_toArray, List.getElem?_map, hw, Option.map_some,
    Option.getD_some]

/-- A prover can synthesize the canonical wire banks without any hidden
state oracle. The replay verifier may check them independently. -/
def synthesize : List Gear → M.State → Option (M.State × List Witness)
  | [], s => some (s, [])
  | gear :: gears, s =>
    let p := dispatch b gear (I.pc s)
    match walk I b p p.limit s with
    | some (m, e :: es) =>
      match synthesize gears m with
      | none => none
      | some (t, ws) =>
        some (t, ⟨gear, p.tier, e :: es, publicPorts I s m (e :: es)⟩ :: ws)
    | _ => none

private theorem synthesized (gears : List Gear) (s t : M.State) (ws : List Witness)
    (h : synthesize I b gears s = some (t,ws)) (count cap : Nat)
    (hc : ws.length ≤ count) (hr : capacityFor I.registers.length ws ≤ cap) :
    Linked I b count cap s t ws := by
  induction gears generalizing s ws with
  | nil =>
    rw [synthesize] at h
    cases h
    exact .nil _
  | cons g gs ih =>
    rw [synthesize] at h
    dsimp only at h
    split at h
    · rename_i m e es he
      split at h
      · cases h
      · rename_i u rest ht
        cases h
        rw [capacityFor] at hr
        have run := (walk_sound I b _ _ _ _ _ he).1
        have cost := iterIsa_meter (stepIsa I) I.meter StepEffect.charge
          (fun a z o ho => (stepIsa_exact I a z o ho).2) run
        refine .cons ⟨rfl, List.cons_ne_nil _ _, he, rfl, Nat.le_trans (Nat.le_max_left _ _) hr,
          hc, ?_⟩ (ih _ _ ht (Nat.le_trans (Nat.le_succ _) hc)
            (Nat.le_trans (Nat.le_max_right _ _) hr))
        exact (portValues_exact (I.pc s) (I.meter s) (I.regs s)
          (I.pc m) (I.meter m) (I.regs m) ((e :: es).map StepEffect.charge).sum
          (payload (e :: es)) (publicPorts I s m (e :: es)) (by simp [Isa.regs]) rfl).mpr ⟨rfl, cost⟩
    · cases h

theorem synthesize_sat (gears : List Gear) (s t : M.State) (ws : List Witness)
    (h : synthesize I b gears s = some (t,ws)) : Satisfied I b s t ws :=
  synthesized I b gears s t ws h _ _ (Nat.le_refl _) (Nat.le_refl _)

private theorem linked_run {count cap : Nat} {s t : M.State} {ws : List Witness}
    (h : Linked I b count cap s t ws) :
    iterIsa (stepIsa I) (events ws).length s = some (t,events ws) ∧
    I.meter t + ((events ws).map StepEffect.charge).sum = I.meter s ∧
    Authenticated b (imageRoot b) (events ws) := by
  induction h with
  | nil => exact ⟨rfl, rfl, fun _ he => by cases he⟩
  | @cons s m t w ws first _ rest =>
    have head := walk_sound I b _ _ _ _ _ first.execute
    rw [show events (w :: ws) = w.effects ++ events ws by simp only [events, List.flatMap_cons]]
    let admits := fun (u : M.State) (es : List StepEffect) =>
      ∃ v w', Accepted I b count cap ws.length u v w' ∧ w'.effects = es
    refine ⟨stitchAcceptedIsa admits ⟨m, w, first, rfl⟩ head.1 rest.1, ?_, ?_⟩
    · rw [List.map_append, List.sum_append, Nat.add_comm (w.effects.map StepEffect.charge).sum,
        ← Nat.add_assoc, rest.2.1]
      exact (Accepted.exact I b first).2
    · intro e he
      exact (List.mem_append.mp he).elim (head.2 e) (rest.2.2 e)

structure Refinement (s t : M.State) (ws : List Witness) : Prop where
  run : iterIsa (stepIsa I) (events ws).length s = some (t,events ws)
  exec : runMachineSteps M (events ws).length s = some t
  meter : (I.table.enc t).meter + ((events ws).map StepEffect.charge).sum = (I.table.enc s).meter
  traced : Traced I s t (events ws)
  replay : GlobalMemAndSpans (I.memory s) (I.memory t) (portGroups ws)
  code : Authenticated b (imageRoot b) (events ws)
  disjoint : checkDisjointMosaic (portLayout ws.length (capacityFor I.registers.length ws)) = true
  packed : Packed ws.length (capacityFor I.registers.length ws) ws.length
    (batchRows I.registers.length ws)
  handover : ∀ pre post, ws = pre ++ post → ∃ m,
    iterIsa (stepIsa I) (events pre).length s = some (m, events pre) ∧
    iterIsa (stepIsa I) (events post).length m = some (t, events post)

/-- Two schedules at the same instruction count have exactly the same
endpoint and ordered effects, even with different region cuts. -/
theorem Refinement.same_prefix {s t u : M.State} {ws vs : List Witness}
    {other : SkewMosaicCfgBook} (left : Refinement I b s t ws)
    (right : Refinement I other s u vs) (n : (events ws).length = (events vs).length) :
    t = u ∧ events ws = events vs := by
  have h := left.run
  rw [n, right.run] at h
  exact Prod.mk.inj (Option.some.inj h.symm)

/-- Universal over machines, programs, schedules, state pairs and witness
banks. Each cut is a prefix of the same execution, even across a tier switch. -/
theorem skewMosaicTrace_refines_isa (s t : M.State) (ws : List Witness)
    (h : Satisfied I b s t ws)
    (hm : verifyGlobalMemAndSpans (I.memory s) (I.memory t) (portGroups ws) = true) :
    Refinement I b s t ws := by
  obtain ⟨run, meter, code⟩ := linked_run I b h
  refine ⟨run, eraseEffects I run, meter, tableTrace I run, verifyGlobalMemAndSpans_sound _ _ _ hm,
    code, portLayout_ok _ _, Satisfied.packed I b h, ?_⟩
  intro pre post hw
  rw [hw, show events (pre ++ post) = events pre ++ events post by simp only [events, List.flatMap_append]] at run
  exact iterIsa_split run

open Aurora.Exec.KeccakDuplexMerkle

/-- Replay an untrusted sequence against a complete image. The caller
pins a root. Paths use an index obtained from the observed PC, and the
heap is built only once for the trace. -/
def checkReceipts (tree : ExecMerkleTree256) (root : Hash256) :
    List Witness → M.State → Option M.State
  | [], s => some s
  | w :: ws, s =>
    let p := dispatch b w.gear (I.pc s)
    match walk I b p p.limit s with
    | none => none
    | some (m, xs) =>
      let vals := publicPorts I s m xs
      let c := portCircuit intRingModel (I.regs s).length (payload xs).length
      if decide (w.tier = p.tier) && decide (w.effects = xs) && decide (xs ≠ []) &&
         decide (w.wires.size = vals.size) && c.evalClear intRingModel vals w.wires &&
         xs.all (fun e => Aurora.Core.Syntax.verifyMerklePath256 keccakCompress256
           (codeLeaf e.pc e.words) root (extractMerklePath256 tree (readIndex b e.pc))) then
        checkReceipts tree root ws m
      else none

def verifyTrace (root : Hash256) (s : M.State) (ws : List Witness) : Option M.State :=
  let tree := buildMerkleTree256 (codeLeaves b)
  if tree.root == root then
    match checkReceipts I b tree root ws s with
    | none => none
    | some t =>
      if verifyGlobalMemAndSpans (I.memory s) (I.memory t) (portGroups ws) then some t else none
  else none

private theorem receipts_linked (tree : ExecMerkleTree256) (root : Hash256)
    (s t : M.State) (ws : List Witness) (h : checkReceipts I b tree root ws s = some t)
    (n k : Nat) (hn : ws.length ≤ n) (hk : capacityFor I.registers.length ws ≤ k) :
    Linked I b n k s t ws := by
  induction ws generalizing s with
  | nil =>
    rw [checkReceipts] at h
    cases h
    exact .nil _
  | cons w ws ih =>
    rw [checkReceipts] at h
    dsimp only at h
    split at h
    · cases h
    · rename_i m xs hw
      split at h
      · rename_i valid
        simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
        obtain ⟨⟨⟨⟨⟨tier, rfl⟩, progress⟩, size⟩, clear⟩, _⟩ := valid
        rw [capacityFor] at hk
        exact .cons (m := m)
          ⟨tier, progress, hw, size, Nat.le_trans (Nat.le_max_left _ _) hk, hn, clear⟩
          (ih m h (Nat.le_trans (Nat.le_succ _) hn) (Nat.le_trans (Nat.le_max_right _ _) hk))
      · cases h

theorem verifyTrace_sound (root : Hash256) (s t : M.State) (ws : List Witness)
    (h : verifyTrace I b root s ws = some t) :
    imageRoot b = root ∧ Satisfied I b s t ws ∧ Refinement I b s t ws := by
  unfold verifyTrace at h
  dsimp only at h
  split at h
  · rename_i pin
    split at h
    · cases h
    · rename_i u accepted
      split at h
      · rename_i replay
        cases h
        have sat : Satisfied I b s t ws :=
          receipts_linked I b _ root s t ws accepted _ _ (Nat.le_refl _) (Nat.le_refl _)
        exact ⟨beq_iff_eq.mp pin, sat, skewMosaicTrace_refines_isa I b _ _ _ sat replay⟩
      · cases h
  · cases h

private theorem linked_receipts {count cap : Nat} {s t : M.State} {ws : List Witness}
    (h : Linked I b count cap s t ws) :
    checkReceipts I b (buildMerkleTree256 (codeLeaves b)) (imageRoot b) ws s = some t := by
  induction h with
  | nil => rfl
  | @cons s m t w ws first _ rest =>
    have hw : walk I b (dispatch b w.gear (I.pc s)) (dispatch b w.gear (I.pc s)).limit s =
        some (m, w.effects) := first.execute
    have auth := (walk_sound I b _ _ _ _ _ hw).2
    rw [checkReceipts]
    dsimp only
    rw [hw]
    dsimp only
    refine (ite_eq_left ?_).trans rest
    refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
    · refine Bool.and_eq_true_iff.mpr ⟨?_, first.clear⟩
      refine Bool.and_eq_true_iff.mpr ⟨?_, decide_eq_true first.sized⟩
      refine Bool.and_eq_true_iff.mpr ⟨?_, decide_eq_true first.progress⟩
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true first.tier, decide_eq_true rfl⟩
    · apply List.all_eq_true.mpr
      intro e he
      have path := auth e he
      unfold authenticatedRead at path
      exact (Bool.and_eq_true_iff.mp path).2

/-- Every linked trace with consistent memory replay passes the executable
verifier at the image root. The authentication paths follow from the
successful code reads at each dispatch, including every fallback step. -/
theorem verifyTrace_complete (s t : M.State) (ws : List Witness)
    (h : Satisfied I b s t ws)
    (hm : verifyGlobalMemAndSpans (I.memory s) (I.memory t) (portGroups ws) = true) :
    verifyTrace I b (imageRoot b) s ws = some t := by
  have pin : ((buildMerkleTree256 (codeLeaves b)).root == imageRoot b) = true :=
    beq_iff_eq.mpr rfl
  unfold verifyTrace
  dsimp only
  rw [ite_eq_left pin, linked_receipts I b h]
  exact ite_eq_left hm

end Aurora.Lift.SkewMosaicCfg
end
