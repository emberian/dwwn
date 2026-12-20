module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Core.JudgeSpec.Contract
public import Aurora.Target.CirctTimelineEmit
public import Aurora.Prelude.BoundedXor
public import Aurora.Proof.JaggedLayout

/-!
# FABulous LUT4AB readback

The claim fixes the device wiring, frame image, pad interface, register packing and
CIRCT target. The untrusted extractor supplies only a reverse topological order.
The checker reads PIP selects and LUT configuration at physical frame addresses.
A finite miter compares one tick for every input and FF valuation. Its cost is
exponential in the number of live bits, so this is intended for small cones.
Disconnected sites impose no equations. Reset is a single checked pad vector that forces all active flops into
their reset states from arbitrary power-up values. All subsequent input vectors
are unrestricted. Only bits named by the output port map are observed.
-/
public section
namespace Aurora.Hardware.Fabulous
open Aurora.Core.Judge Aurora.Target.Circt
open Aurora.Proof.JaggedLayout (listGetD)

abbrev Address := Nat × Nat × Nat
abbrev Image := Array (Address × Bool)
abbrev Bits := Address → Option Bool
abbrev Values := Nat → Bool

/-- The first entry owns an address. Missing bits are refused by the checker. -/
@[expose] def readFrame (a : Image) : Bits := fun p => a.toList.lookup p

/-- Wire numbers index the trusted fabric table. Select and BEL bit addresses are
in ConfigBits order, after applying the tile's physical ConfigMem permutation. -/
inductive Site where
  | missing
  | pad (pin : Nat)
  | tie (v : Bool)
  | pip (selects : List Address) (sources : List Nat)
  | lut (config : List Address) (i0 i1 i2 i3 ci en sr : Nat)
  deriving Inhabited

@[expose] def addresses : Site → List Address
  | .pip sel _ | .lut sel .. => sel
  | .pad _ | .missing | .tie _ => []

@[expose] def config (b : Bits) (s : Site) : List Bool :=
  (addresses s).map fun a => (b a).getD false

@[expose] def littleEndian : List Bool → Nat
  | [] => 0
  | a :: rest => a.toNat + 2 * littleEndian rest

/-- FABulous cus_mux21/41/81/161, or a hardwire with zero select bits. -/
@[expose] def smModule (sel : List Bool) (sources : List Nat) : Nat :=
  listGetD sources (littleEndian sel) 0

@[expose] def lutInputs (cfg : List Bool) (i0 i1 i2 i3 ci : Nat) : List Nat :=
  [if listGetD cfg 17 false then ci else i0, i1, i2, i3]

@[expose] def lut4cModule (cfg fs : List Bool) : Bool :=
  listGetD cfg (littleEndian (fs.take 4)) false

/-- Registered outputs break combinational dependency cycles. The D cone
and both control pins are separately required at the next-state boundary. -/
@[expose] def fanin (cfg : List Bool) : Site → List Nat
  | .pip _ sources => [smModule cfg sources]
  | .lut _ i j k l c .. =>
    if listGetD cfg 16 false then [] else lutInputs cfg i j k l c
  | .pad _ | .missing | .tie _ => []

@[expose] def dataInputs (cfg : List Bool) : Site → List Nat
  | .lut _ i j k l c en sr => lutInputs cfg i j k l c ++ [en, sr]
  | .pad _ | .missing | .tie _ | .pip .. => []

@[expose] def registered (cfg : List Bool) : Site → Bool
  | .lut .. => listGetD cfg 16 false
  | .pad _ | .missing | .tie _ | .pip .. => false

structure Port where
  wire : Nat
  node : Nat
  bit : Fin 64

structure Claim where
  fabric : Array Site
  frame : Image
  pins : Nat
  resetPins : List Bool
  flops : List Nat
  /-- Entire observed output bus, in physical pin order. -/
  outputs : List Port
  /-- Each target word lists its source bit indices, least significant first. -/
  inputMap : List (List Nat)
  regMap : List (List Nat)
  target : CirctNetlist

@[expose] def site (c : Claim) (n : Nat) := c.fabric[n]?.getD .missing
@[expose] def cfgAt (c : Claim) (b : Bits) (n : Nat) := config b (site c n)
@[expose] def deps (c : Claim) (b : Bits) (n : Nat) := fanin (cfgAt c b n) (site c n)

@[expose] def drive (s : Site) (cfg : List Bool) (pins : List Bool) (q : Bool)
    (xs : List Bool) : Bool :=
  match s with
  | .missing => false
  | .pad i => listGetD pins i false
  | .tie v => v
  | .pip .. => xs.headD false
  | .lut .. => if listGetD cfg 16 false then q else lut4cModule cfg xs

@[expose] def evalSite (c : Claim) (b : Bits) (p q : List Bool) (n : Nat) (σ : Values) :=
  drive (site c n) (cfgAt c b n) p (listGetD q (c.flops.idxOf n) false) ((deps c b n).map σ)

@[expose] def latch (cfg : List Bool) (old : Bool) (xs : List Bool) : Bool :=
  if listGetD xs 4 false then
    if listGetD xs 5 false then listGetD cfg 18 false else lut4cModule cfg xs
  else old

@[expose] def nextFF (c : Claim) (b : Bits) (q : List Bool) (σ : Values) :=
  c.flops.map fun n =>
    let cfg := cfgAt c b n
    latch cfg (listGetD q (c.flops.idxOf n) false) ((dataInputs cfg (site c n)).map σ)

@[expose] def resetFF (c : Claim) (b : Bits) :=
  c.flops.map fun n => listGetD (cfgAt c b n) 18 false

@[expose] def observe (c : Claim) (σ : Values) := c.outputs.map fun o => σ o.wire

@[expose] def ordered (c : Claim) (b : Bits) : List Nat → Bool
  | [] => true
  | n :: ns => decide (n ∉ ns) && (deps c b n).all (fun i => decide (i ∈ ns)) && ordered c b ns

@[expose] def solve (c : Claim) (b : Bits) (p q : List Bool) : List Nat → Values
  | [] => fun _ => false
  | n :: ns =>
    let σ := solve c b p q ns
    let v := evalSite c b p q n σ
    fun i => if i = n then v else σ i

def ConeConsistent (c : Claim) (b : Bits) (p q : List Bool) (ns : List Nat) (σ : Values) :=
  ∀ n ∈ ns, σ n = evalSite c b p q n σ

private theorem eval_congr {c : Claim} {b : Bits} {p q : List Bool} {n : Nat}
    {σ τ : Values} (h : ∀ i ∈ deps c b n, σ i = τ i) :
    evalSite c b p q n σ = evalSite c b p q n τ := by
  unfold evalSite
  rw [List.map_congr_left h]

/-- Only the active cone has a unique solution. No requirement is placed on
a disconnected oscillator or an inconsistent feedback loop in another tile. -/
theorem consistent_exists_unique (c : Claim) (b : Bits) (p q : List Bool) (ns : List Nat)
    (h : ordered c b ns = true) :
    ConeConsistent c b p q ns (solve c b p q ns) ∧
    ∀ σ, ConeConsistent c b p q ns σ → ∀ n ∈ ns, σ n = solve c b p q ns n := by
  induction ns with
  | nil => simp [ConeConsistent]
  | cons n ns ih =>
    simp only [ordered, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at h
    obtain ⟨⟨fresh, lower⟩, ok⟩ := h
    obtain ⟨sat, uniq⟩ := ih ok
    have same : ∀ i ∈ ns, solve c b p q (n :: ns) i = solve c b p q ns i := by
      intro i hi
      have ne : i ≠ n := fun e => fresh (e ▸ hi)
      simp only [solve, ite_eq_right ne]
    have closed : ∀ (ms : List Nat), ordered c b ms = true →
        ∀ i ∈ ms, ∀ j ∈ deps c b i, j ∈ ms := by
      intro ms
      induction ms with
      | nil => simp
      | cons x xs recHyp =>
        simp only [ordered, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
        rintro ⟨⟨_, hx⟩, hs⟩ i hi j hj
        apply List.mem_cons_of_mem
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact hx j hj
        · exact recHyp hs i hmem j hj
    constructor
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · rw [eval_congr (σ := solve c b p q (i :: ns)) (τ := solve c b p q ns)
          (fun j hj => same j (lower j hj))]
        simp only [solve, ↓reduceIte]
      · rw [same i hi, sat i hi]
        exact eval_congr fun j hj => (same j (closed ns ok i hi j hj)).symm
    · intro σ hs i hi
      have tail := uniq σ (fun j hj => hs j (List.mem_cons_of_mem _ hj))
      rcases List.mem_cons.mp hi with rfl | hi
      · rw [hs i (by simp), eval_congr (σ := σ) (τ := solve c b p q ns)
          (fun j hj => tail j (lower j hj))]
        simp only [solve, ↓reduceIte]
      · exact (tail i hi).trans (same i hi).symm

/-- The frame predicate quantifies over exactly the physical support of
the checked sites, including every LUT initialization bit. -/
def Matches (c : Claim) (ns : List Nat) (b : Bits) :=
  ∀ n ∈ ns, ∀ a ∈ addresses (site c n), b a = readFrame c.frame a

private theorem cfg_matches {c : Claim} {ns : List Nat} {b : Bits} (h : Matches c ns b)
    {n : Nat} (hn : n ∈ ns) : cfgAt c b n = cfgAt c (readFrame c.frame) n := by
  apply List.map_congr_left
  intro a ha
  simp only [h n hn a ha]

private theorem same_cone (c : Claim) (b : Bits) (p q : List Bool) (ns : List Nat)
    (h : Matches c ns b) :
    ordered c b ns = ordered c (readFrame c.frame) ns ∧
    solve c b p q ns = solve c (readFrame c.frame) p q ns := by
  induction ns with
  | nil => exact ⟨rfl, rfl⟩
  | cons n ns ih =>
    obtain ⟨ho, hs⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [ordered, solve, evalSite, deps, cfg_matches h (List.mem_cons_self ..), ho, hs, and_self]

@[expose] def validSite (c : Claim) (ns : List Nat) (n : Nat) : Bool :=
  let b := readFrame c.frame
  let s := site c n
  let cfg := config b s
  (addresses s).all (fun a => (b a).isSome) &&
  (registered cfg s == c.flops.contains n) &&
  (!registered cfg s || (dataInputs cfg s).all ns.contains) &&
  match s with
  | .missing => false
  | .pad i => decide (i < c.pins)
  | .tie _ => true
  | .pip sel src => decide (sel.length ≤ 4) && src.length == 2 ^ sel.length
  | .lut bits .. => bits.length == 19

/-- CIRCT's zero-reset evaluator treats missing wires as zero. Exclude
unmapped input words, dangling or forward references, and nonzero initializers
before the miter can exploit these defaults. -/
@[expose] def targetOK (inputs : List (List Nat)) : List CirctNode → Nat → Bool
  | [], _ => true
  | op :: ops, n =>
    let valid := match op with
      | .hwConst _ => true
      | .hwInput i => !(listGetD inputs i []).isEmpty
      | .combAdd a b | .combSub a b | .combMul a b => decide (a < n ∧ b < n)
      | .combNeg a | .combScale _ a | .combAssertZero a => decide (a < n)
      | .combPastCsa x y z _ => decide (x < n ∧ y < n ∧ z < n)
      | .seqCompReg src v => decide (src < n) && v.toNat == 0
    valid && targetOK inputs ops (n + 1)

@[expose] def interfaceOK (c : Claim) : Bool :=
  !c.outputs.isEmpty && c.resetPins.length == c.pins &&
  targetOK c.inputMap c.target.nodes 0 && decide (c.frame.toList.map Prod.fst).Nodup

@[expose] def wellFormed (c : Claim) (ns : List Nat) : Bool :=
  interfaceOK c &&
  c.outputs.all (fun o => ns.contains o.wire && decide (o.node < c.target.nodes.length)) &&
  decide c.flops.Nodup && c.flops.all (fun i => decide (i ∈ ns)) &&
  c.inputMap.all (fun is => decide (is.length ≤ 64) && is.all (· < c.pins)) &&
  c.regMap.all (fun is => decide (is.length ≤ 64) && is.all (· < c.flops.length)) &&
  ns.all (validSite c ns)

private theorem flops_live {c : Claim} {ns : List Nat} (h : wellFormed c ns = true) :
    ∀ n ∈ c.flops, n ∈ ns := by
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

/-- Untrusted extraction. Saturate selected fan-in, then repeatedly schedule
ready sites. Any cycle left at the fixed point fails the independent check. -/
@[expose] def extractCone (c : Claim) : List Nat :=
  let b := readFrame c.frame
  let roots := c.outputs.map (·.wire) ++ c.flops ++
    c.flops.flatMap (fun i => dataInputs (cfgAt c b i) (site c i))
  let rounds := List.range c.fabric.size
  let live := rounds.foldl (fun ns _ => (ns ++ ns.flatMap (deps c b)).eraseDups) roots.eraseDups
  rounds.foldl (fun ns _ => live.foldl (fun acc i =>
    if !acc.contains i && (deps c b i).all acc.contains then i :: acc else acc) ns) []

/-- Bounded exhaustive miter. Enumeration short-circuits on the first failure. -/
@[expose] def allBits : Nat → (List Bool → Bool) → Bool
  | 0, test => test []
  | n + 1, test => allBits n fun xs => test (false :: xs) && test (true :: xs)

private theorem allBits_sound {n : Nat} {test : List Bool → Bool}
    (h : allBits n test = true) (xs : List Bool) (hx : xs.length = n) : test xs = true := by
  induction xs generalizing n test with
  | nil => subst n; exact h
  | cons x xs ih =>
    subst n
    simp only [List.length_cons, allBits] at h
    have e := Bool.and_eq_true_iff.mp (ih h rfl)
    cases x
    · exact e.1
    · exact e.2

@[expose] def pack (layout : List (List Nat)) (bs : List Bool) (n : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (littleEndian ((listGetD layout n []).map fun i => listGetD bs i false))

@[expose] def outputsRTL (c : Claim) (st : CirctState) :=
  c.outputs.map fun o => ((st.wireVals o.node).toNat / 2 ^ o.bit.val) % 2 == 1

@[expose] def tick (c : Claim) (p : List Bool) (st : CirctState) :=
  stepCirctCycle (pack c.inputMap p) c.target st

@[expose] def regsMatch (c : Claim) (st : CirctState) (q : List Bool) : Bool :=
  (List.range c.target.nodes.length).all (fun i => (st.regVals i).toNat == (pack c.regMap q i).toNat)

@[expose] def miter (c : Claim) (ns : List Nat) (p q : List Bool) : Bool :=
  let b := readFrame c.frame
  let σ := solve c b p q ns
  let st := tick c p { initCirctState with regVals := pack c.regMap q }
  st.ok && (outputsRTL c st == observe c σ) && regsMatch c st (nextFF c b q σ)

@[expose] def verifyFabulousCone (c : Claim) (ns : List Nat) : Bool :=
  wellFormed c ns && ordered c (readFrame c.frame) ns &&
  regsMatch c initCirctState (resetFF c (readFrame c.frame)) &&
  allBits c.flops.length (fun q =>
    let b := readFrame c.frame
    nextFF c b q (solve c b c.resetPins q ns) == resetFF c b) &&
  allBits c.pins (fun p => allBits c.flops.length (miter c ns p))

/-- CIRCT reads only the previous register file at the current node index. -/
private theorem eval_agree (ins r s : Nat → BitVec 64) :
    (nodes : List CirctNode) → (i : Nat) →
    (∀ j, i ≤ j → j < i + nodes.length → r j = s j) →
    (w a d : Nat → BitVec 64) → (∀ j, j < i + nodes.length → a j = d j) → (ok : Bool) →
    let u := evalCirctNodes ins r i nodes w a ok
    let v := evalCirctNodes ins s i nodes w d ok
    u.1 = v.1 ∧ u.2.2 = v.2.2 ∧ ∀ j, j < i + nodes.length → u.2.1 j = v.2.1 j
  | [], _, _, _, _, _, h, _ => ⟨rfl, rfl, h⟩
  | node :: ns, i, h, w, a, d, had, ok => by
    have hi := h i (Nat.le_refl _) (by simp)
    have step : i + (node :: ns).length = i + 1 + ns.length := by simp [Nat.add_assoc, Nat.add_comm 1]
    rw [step] at h had ⊢
    have recStep := eval_agree ins r s ns (i+1) (fun j hj => h j (Nat.le_of_succ_le hj))
    cases node <;> simp only [evalCirctNodes, hi] <;> apply recStep <;> try exact had
    intro j hj
    simp only [setBvWire, had j hj]

private theorem tick_agree (c : Claim) (st : CirctState) (p q : List Bool)
    (h : regsMatch c st q = true) :
    let u := tick c p st
    let v := tick c p { initCirctState with regVals := pack c.regMap q }
    outputsRTL c u = outputsRTL c v ∧ u.ok = v.ok ∧
    ∀ z, regsMatch c u z = regsMatch c v z := by
  simp only [regsMatch, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have h := fun i hi => BitVec.eq_of_toNat_eq (h i hi)
  have ht := eval_agree (pack c.inputMap p) st.regVals (pack c.regMap q) c.target.nodes 0
    (fun j _ hj => h j (by simpa using hj)) (fun _ => 0#64) st.regVals (pack c.regMap q)
    (fun j hj => h j (by simpa using hj)) true
  obtain ⟨hw, ho, hr⟩ := ht
  refine ⟨?_, ho, ?_⟩
  · unfold outputsRTL tick stepCirctCycle
    simp only [hw]
  · intro z
    apply Bool.eq_iff_iff.mpr
    simp only [regsMatch, List.all_eq_true, List.mem_range, beq_iff_eq]
    constructor
    · intro H j hj
      exact (congrArg BitVec.toNat (hr j (by simpa using hj))).symm.trans (H j hj)
    · intro H j hj
      exact (congrArg BitVec.toNat (hr j (by simpa using hj))).trans (H j hj)

private theorem reset_agree {c : Claim} {ns : List Nat} {b : Bits} (hb : Matches c ns b)
    (hw : wellFormed c ns = true) : resetFF c b = resetFF c (readFrame c.frame) := by
  apply List.map_congr_left
  intro n hn
  rw [cfg_matches hb (flops_live hw n hn)]

private theorem next_agree {c : Claim} {ns : List Nat} {b : Bits} (hb : Matches c ns b)
    (hw : wellFormed c ns = true) {σ τ : Values} (hστ : ∀ i ∈ ns, σ i = τ i)
    (q : List Bool) : nextFF c b q σ = nextFF c (readFrame c.frame) q τ := by
  apply List.map_congr_left
  intro n hn
  have hl := flops_live hw n hn
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true] at hw
  have hs := hw.2 n hl
  simp only [validSite, Bool.and_eq_true, beq_iff_eq] at hs
  have hf : registered (config (readFrame c.frame) (site c n)) (site c n) = true := by
    rw [hs.1.1.2]
    simpa using hn
  have live : ∀ i ∈ dataInputs (cfgAt c (readFrame c.frame) n) (site c n), i ∈ ns := by
    simpa [hf, cfgAt] using hs.1.2
  simp only [cfg_matches hb hl, List.map_congr_left (fun i hi => hστ i (live i hi))]

private theorem observe_agree {c : Claim} {ns : List Nat} (hw : wellFormed c ns = true)
    {σ τ : Values} (hστ : ∀ i ∈ ns, σ i = τ i) : observe c σ = observe c τ := by
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true] at hw
  apply List.map_congr_left
  intro o ho
  exact hστ o.wire (by simpa using (hw.1.1.1.1.1.2 o ho).1)

/-- From arbitrary physical wire assignments satisfying the checked-site equations,
including any consistent full-fabric execution, compare all outputs at every tick. -/
def Agrees (c : Claim) (b : Bits) (ns : List Nat) :
    List Bool → CirctState → List (List Bool) → Prop
  | _, _, [] => True
  | q, st, p :: ps =>
    (∃ σ, ConeConsistent c b p q ns σ) ∧
    ∀ σ, ConeConsistent c b p q ns σ →
      (tick c p st).ok = true ∧ outputsRTL c (tick c p st) = observe c σ ∧
      Agrees c b ns (nextFF c b q σ) (tick c p st) ps

/-- Observe a selected port on the current tick and preserve the relation
for the remaining trace. Both the physical wire and the target word/bit
come from the same checked binding, even if two ports share a node. -/
theorem Agrees.port {c : Claim} {b : Bits} {ns : List Nat} {q p : List Bool}
    {st : CirctState} {ps : List (List Bool)} (h : Agrees c b ns q st (p :: ps))
    (o : Port) (ho : o ∈ c.outputs) (σ : Values) (hs : ConeConsistent c b p q ns σ) :
    ((((tick c p st).wireVals o.node).toNat / 2 ^ o.bit.val) % 2 == 1) = σ o.wire ∧
      Agrees c b ns (nextFF c b q σ) (tick c p st) ps := by
  rw [Agrees] at h
  obtain ⟨_, eq, tail⟩ := h.2 σ hs
  unfold outputsRTL observe at eq
  exact ⟨List.map_inj_left.mp eq o ho, tail⟩

def ReadbackMeaning (c : Claim) (ns : List Nat) :=
  wellFormed c ns = true ∧
  ∀ b, Matches c ns b →
    (∀ p q, ConeConsistent c b p q ns (solve c b p q ns) ∧
      ∀ σ, ConeConsistent c b p q ns σ → ∀ n ∈ ns, σ n = solve c b p q ns n) ∧
    (∀ q : List Bool, q.length = c.flops.length →
      ∀ σ, ConeConsistent c b c.resetPins q ns σ → nextFF c b q σ = resetFF c b) ∧
    ∀ ps : List (List Bool), (∀ p ∈ ps, p.length = c.pins) →
      Agrees c b ns (resetFF c b) initCirctState ps

theorem verifyFabulousCone_sound (c : Claim) (ns : List Nat)
    (h : verifyFabulousCone c ns = true) : ReadbackMeaning c ns := by
  simp only [verifyFabulousCone, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hw, hr⟩, hz⟩, reset⟩, hm⟩ := h
  refine ⟨hw, ?_⟩
  intro b hb
  have ord := (same_cone c b [] [] ns hb).1.trans hr
  have unique := fun p q => consistent_exists_unique c b p q ns ord
  refine ⟨unique, ?_, ?_⟩
  · intro q hq σ hs
    have hσ := (unique c.resetPins q).2 σ hs
    rw [(same_cone c b c.resetPins q ns hb).2] at hσ
    rw [next_agree hb hw hσ, reset_agree hb hw]
    exact beq_iff_eq.mp (allBits_sound reset q hq)
  intro ps hp
  suffices ∀ q : List Bool, ∀ st, q.length = c.flops.length → regsMatch c st q = true →
      Agrees c b ns q st ps by
    exact this _ _ (by simp [resetFF]) (by rw [reset_agree hb hw]; exact hz)
  induction ps with
  | nil => intro _ _ _ _; exact True.intro
  | cons p ps ih =>
    intro q st hq hst
    obtain ⟨sat, uniq⟩ := unique p q
    refine ⟨⟨_, sat⟩, ?_⟩
    intro σ hs
    have hσ : ∀ i ∈ ns, σ i = solve c (readFrame c.frame) p q ns i := by
      rw [← (same_cone c b p q ns hb).2]
      exact uniq σ hs
    have mt := allBits_sound (allBits_sound hm p (hp p (by simp))) q hq
    simp only [miter, Bool.and_eq_true, beq_iff_eq] at mt
    obtain ⟨hout, hok, hreg⟩ := tick_agree c st p q hst
    refine ⟨hok.trans mt.1.1, hout.trans (mt.1.2.trans (observe_agree hw hσ).symm), ?_⟩
    apply ih (fun i hi => hp i (List.mem_cons_of_mem _ hi)) _ _ (by simp [nextFF])
    rw [hreg, next_agree hb hw hσ]
    exact mt.2

/-- Isolated tile outputs are clamped through the entire stream and comparison.
CRC-64/ECMA, zero initialization, MSB-first, no final XOR. -/
@[expose] def crcBit (r : BitVec 64) (b : Bool) :=
  Aurora.Prelude.BoundedXor.bvXor (r <<< 1)
    (if (r.toNat / 2 ^ 63 == 1) != b then 0x42F0E1EBA9EA3693#64 else 0#64)

@[expose] def crc64 (stream : List Bool) := stream.foldl crcBit 0#64

inductive Phase where
  | online
  | isolated
  | verified
  | quarantined
  deriving DecidableEq

inductive Command where
  | isolateFenceClamp
  | streamAndCrc64Verify (stream : List Bool) (expected : BitVec 64)
  | unisolateRelease

@[expose] def icapStep : Phase → Command → Phase
  | .online, .isolateFenceClamp => .isolated
  | .isolated, .streamAndCrc64Verify data expected =>
    if crc64 data = expected then .verified else .quarantined
  | .verified, .unisolateRelease => .online
  | .online, .streamAndCrc64Verify .. | .online, .unisolateRelease
  | .isolated, .isolateFenceClamp | .isolated, .unisolateRelease
  | .verified, .isolateFenceClamp | .verified, .streamAndCrc64Verify ..
  | .quarantined, _ => .quarantined

@[expose] def tileOutput {w : Nat} (ph : Phase) (v : BitVec w) :=
  if ph = .online then v else 0#w

theorem icap_mismatch_quarantined (stream : List Bool) (expected : BitVec 64)
    (h : crc64 stream ≠ expected) (rest : List Command) {w : Nat} (v : BitVec w) :
    let ph := (.isolateFenceClamp :: .streamAndCrc64Verify stream expected :: rest).foldl icapStep .online
    ph = .quarantined ∧ tileOutput ph v = 0#w := by
  have sticky : rest.foldl icapStep .quarantined = .quarantined := by
    induction rest with
    | nil => rfl
    | cons cmd _ ih => cases cmd <;> exact ih
  simp [icapStep, h, sticky, tileOutput]

theorem icap_verified_releases (stream : List Bool) {w : Nat} (v : BitVec w) :
    tileOutput ([Command.isolateFenceClamp, .streamAndCrc64Verify stream (crc64 stream),
      .unisolateRelease].foldl icapStep .online) v = v := by
  simp [icapStep, tileOutput]

/-- A registered identity LUT fed by a configurable PIP. Site 5 is a
disconnected routing self-loop. Selecting ground changes next-cycle output. -/
@[expose] def readbackFixture (corrupt : Bool) : Claim :=
  let lutBits := (List.range 19).map fun i => (1, 1, i)
  let image := lutBits.map fun a => (a, a.2.2 == 16 || (a.2.2 < 16 && a.2.2 % 2 == 1))
  { fabric := #[.pad 0, .tie false, .tie true, .pip [(1, 1, 19)] [0, 1],
       .lut lutBits 3 1 1 1 1 2 1, .pip [] [5]]
    frame := (((1, 1, 19), corrupt) :: image).toArray
    pins := 1
    resetPins := [false]
    flops := [4]
    outputs := [⟨4, 1, 0⟩]
    inputMap := [[0]]
    regMap := [[], [0]]
    target := ⟨[.hwInput 0, .seqCompReg 0 0#64], 1⟩ }

@[expose] def readbackCert := extractCone (readbackFixture false)

inductive ReadbackError where
  | insufficientBudget
  | mismatch
  deriving DecidableEq

/-- The same budget caps both rank count and total reset plus ordinary
valuations. Divide the budget to avoid computing an attacker-sized power. -/
@[expose] def coversCube : Nat → Nat → Bool
  | 0, b => decide (1 ≤ b)
  | n+1, b => decide (2 ≤ b) && coversCube n (b / 2)

theorem coversCube_iff (n b : Nat) : coversCube n b = true ↔ 2^n ≤ b := by
  induction n generalizing b with
  | zero => simp [coversCube]
  | succ n ih =>
    simp only [coversCube, Bool.and_eq_true, decide_eq_true_eq, ih, Nat.pow_succ]
    have hp : 0 < 2^n := Nat.two_pow_pos _
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    exact ⟨And.right, fun h => ⟨Nat.le_trans (by simpa using Nat.mul_le_mul_right 2 hp) h, h⟩⟩

@[expose] def fits (c : Claim) (ns : List Nat) (b : Nat) :=
  decide (ns.length ≤ b) && coversCube (c.pins + c.flops.length + 1) b

theorem fits_mono {c : Claim} {ns : List Nat} {a b : Nat} (h : a ≤ b) (ha : fits c ns a = true) :
    fits c ns b = true := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, coversCube_iff] at ha ⊢
  exact ⟨Nat.le_trans ha.1 h, Nat.le_trans ha.2 h⟩

@[expose] def checkReadback (_ : ExecModel) (budget : Nat) (c : Claim) (ns : List Nat) :
    JudgeVerdict ReadbackError :=
  if fits c ns budget then
    if verifyFabulousCone c ns then .ok else .refused .mismatch
  else .refused .insufficientBudget

theorem readback_registered_good : verifyFabulousCone (readbackFixture false) readbackCert = true := by
  decide

theorem corrupted_pip_rejected : verifyFabulousCone (readbackFixture true) readbackCert = false := by
  decide

/-- The PIP corruption is structurally valid, yet it fails on the
first high input. Its refusal is therefore a semantic miter result. -/
theorem pip_corruption_changes_latch :
    wellFormed (readbackFixture true) readbackCert = true ∧
    ordered (readbackFixture true) (readFrame (readbackFixture true).frame) readbackCert = true ∧
    miter (readbackFixture true) readbackCert [true] [false] = false := by decide

theorem readback_one_tick :
    let c := readbackFixture false
    Agrees c (readFrame c.frame) readbackCert (resetFF c (readFrame c.frame))
      initCirctState [[true]] := by
  let c := readbackFixture false
  have checked := verifyFabulousCone_sound c readbackCert readback_registered_good
  exact (checked.2 (readFrame c.frame) (fun _ _ _ _ => rfl)).2.2 _ (by simp [c, readbackFixture])

theorem readback_reset_witness :
    let c := readbackFixture false
    let b := readFrame c.frame
    Matches c readbackCert b ∧
    ConeConsistent c b c.resetPins [true] readbackCert (solve c b c.resetPins [true] readbackCert) ∧
    nextFF c b [true] (solve c b c.resetPins [true] readbackCert) = [false] := by
  let c := readbackFixture false
  let b := readFrame c.frame
  have hb : Matches c readbackCert b := fun _ _ _ _ => rfl
  have ha := (verifyFabulousCone_sound c readbackCert readback_registered_good).2 b hb
  have hs := (ha.1 c.resetPins [true]).1
  exact ⟨hb, hs, ha.2.1 [true] rfl _ hs⟩

theorem readback_refuses_invalid_targets :
    let c := readbackFixture false
    verifyFabulousCone { c with target := ⟨[.hwInput 0, .seqCompReg 0 1#64], 1⟩ } readbackCert = false ∧
    verifyFabulousCone { c with target := ⟨[.hwInput 1, .seqCompReg 0 0#64], 1⟩ } readbackCert = false ∧
    verifyFabulousCone { c with target := ⟨[.hwInput 0, .seqCompReg 1 0#64], 1⟩ } readbackCert = false ∧
    verifyFabulousCone { c with resetPins := [true] } readbackCert = false ∧
    verifyFabulousCone c (5 :: readbackCert) = false := by decide

theorem checkReadback_ok {m : ExecModel} {b : Nat} {c : Claim} {ns : List Nat} :
    checkReadback m b c ns = .ok ↔ fits c ns b = true ∧ verifyFabulousCone c ns = true := by
  unfold checkReadback
  split <;> simp [*]

/-- `fabulous-readback@1`. The order is a witness only. No solver verdict
or imported netlist equivalence proof is trusted. -/
@[expose] def fabulousReadbackJudgeSpec : JudgeSpec Claim (List Nat) ReadbackError where
  check := checkReadback
  Meaning c := ∃ ns, ReadbackMeaning c ns
  sound _ _ c ns h := ⟨ns, verifyFabulousCone_sound c ns (checkReadback_ok.mp h).2⟩
  mono_budget _ _ _ _ _ h ok := checkReadback_ok.mpr
    ⟨fits_mono h (checkReadback_ok.mp ok).1, (checkReadback_ok.mp ok).2⟩
  mono_trust _ _ _ _ _ _ h := h
  bindsClaim := by
    refine ⟨readbackFixture false, readbackFixture true, readbackCert, ?_,
      ⟨.kernelOnly, 8, checkReadback_ok.mpr ⟨by decide, readback_registered_good⟩⟩, ?_⟩
    · intro e
      have h := readback_registered_good
      rw [e, corrupted_pip_rejected] at h
      contradiction
    · intro m b h
      have hm := (checkReadback_ok.mp h).2
      rw [corrupted_pip_rejected] at hm
      contradiction
  inhabited_good := ⟨.kernelOnly, 8, readbackFixture false, readbackCert,
    checkReadback_ok.mpr ⟨by decide, readback_registered_good⟩⟩
  planted_bad := by
    refine ⟨.kernelOnly, 8, readbackFixture true, readbackCert, .mismatch, ?_⟩
    have h : fits (readbackFixture true) readbackCert 8 = true := by decide
    simp [checkReadback, h, corrupted_pip_rejected]

end Aurora.Hardware.Fabulous
