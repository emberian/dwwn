module

public import Aurora.Exec.CircuitTranscript

import Aurora.Exec.JaggedOpening

set_option autoImplicit false
set_option backward.match.sparseCases false
public section

namespace Aurora.Exec.Circuit384
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.KeccakDuplexMerkle
open Aurora.Exec.Scaled (W Tab limbs weighted)
open Aurora.Proof.ProvableCircuit
open Aurora.Exec.CircuitFS (sample step)
open Aurora.Exec.Scaled384 (SaltSource deriveSaltSource proveScheduledSalted verifyScheduled commitSalted)

/-- First Stage-0 table `f_wit`: private wires on `0 .. s.numWires - 1`,
circuit/`SealC` pads on `s.numWires .. s.base + 6`, and high-half (`x_{top} = 1`)
Stage-0 coset pads on `2^(s.depth - 1) .. 2^s.depth - 1`. -/
@[expose] def witnessBank (s : CircuitDynamicStatement) (w : CircuitDynamicWitness) : Scaled.Prepared W :=
  Scaled.materialize (2^s.depth) fun i =>
    if i < s.numWires then w.privWires[i]?.getD gf192Zero
    else sample (step w.hidingSalt 0x504144 [UInt64.ofNat i])

/-- Second Stage-0 table `f_mask`: full-cube companion mask covering all
`0 .. 2^s.depth - 1` entries (`x_{top} = 0` and `x_{top} = 1`). -/
@[expose] def maskBank (s : CircuitDynamicStatement) (w : CircuitDynamicWitness) : Scaled.Prepared W :=
  Scaled.materialize (2^s.depth) fun i =>
    sample (step w.hidingSalt 0x4d41534b [UInt64.ofNat i])

/-- Per-(stage, row) 384-bit leaf salts derived deterministically from `w.hidingSalt`. -/
@[expose] def witnessSalts (w : CircuitDynamicWitness) : SaltSource :=
  deriveSaltSource w.hidingSalt

@[expose] def commitCircuit384 (s : CircuitDynamicStatement) (w : CircuitDynamicWitness) :=
  (commitSalted s.depth 2 (witnessSalts w 0)
    [(witnessBank s w).read, (maskBank s w).read]).tree.root

@[expose] def answerSeal (base : Nat) (f : Tab) (seed : Digest384)
    (v : Words W) (weight : W) (o : Opening W) : Response :=
  let u := f (base+3)
  let r := f (base+4)
  let n0 := f (base+5)
  let n1 := f (base+6)
  let k := preResponse weight v.1 v.2.1 u r n0 n1
  respond weight v.1 v.2.1 u r n0 n1 (sample (maskSeed seed o k.1 k.2))

/-- The receiver supplies the statement, separation point and transcript state.
The terminal linear claim on `[f_wit, f_mask]` is batched with `[1, γ]` where
`γ := Scaled384.outside (maskBatchSeed seed o z sigma) ≠ 0`, and opened by the
scheduled WHIR recursion at the statement's query budget. -/
@[expose] def checkTerminal (s : CircuitDynamicStatement) (root : Digest384)
    (τ : Fin s.circuit.depth → W) (seed : Digest384) (z : Response) (sigma : W)
    (stages : List Scaled384.Stage) (xs : List W) (o : Opening W) : Bool :=
  let l := terminal s τ seed xs o z
  let ms := maskBatchSeed seed o z sigma
  let γ := Scaled384.outside ms
  verifyScheduled s.depth s.depth 2 s.queries ms l.terms
    (maskedTarget l.offset γ sigma) [gf192One, γ] root stages

@[expose] def checkAt (s : CircuitDynamicStatement) (root : Digest384)
    (τ : Fin s.circuit.depth → W) (seed : Digest384) (tr : RoundLog W)
    (o : Opening W) (z : Response) (sigma : W) (stages : List Scaled384.Stage) : Bool :=
  verifyCircuitZerocheck gf192RingModel s.circuit s.pubInputs τ (tr.map Prod.snd)
    (fun _ _ _ => checkTerminal s root τ seed z sigma stages) ⟨tr,o⟩

@[expose] def verifyCircuitDynamic384 (s : CircuitDynamicStatement) (p : CircuitProof384) : Bool :=
  s.admitted && decide (p.messages.length = s.circuit.depth) &&
    let init := beginProof s p.root
    let log := replayRounds init p.messages
    checkAt s p.root (separation s.circuit.depth init) log.1 log.2
      p.opening p.response p.maskEval p.stages

/-- No verifier feedback is used in choosing the prover's answer. -/
@[expose] def finishProof (s : CircuitDynamicStatement) (wit : Array W) (f fMask : Tab)
    (salts : SaltSource) (tree : Scaled384.Oracle) (τ : Fin s.circuit.depth → W)
    (ms : List (Words W)) (seed : Digest384) (tr : RoundLog W) : CircuitProof384 :=
  let xs := tr.map Prod.snd
  let cols := columns gf192RingModel s.circuit s.pubInputs wit τ
  let x := tauPoint gf192RingModel (m := s.circuit.depth) xs
  let bank := pads s.numWires s.circuit.depth f
  let o := oracleOpening gf192RingModel cols bank xs
  let z := answerSeal s.base f seed (atColumns gf192RingModel cols x) (eqAt gf192RingModel τ x) o
  let l := terminal s τ seed xs o z
  let sigma := Scaled.Gruen.fastTotal l.terms fMask
  let mSeed := maskBatchSeed seed o z sigma
  let γ := Scaled384.outside mSeed
  let comb := (Scaled.materialize (2^s.depth) (weighted [gf192One, γ] [f, fMask])).read
  ⟨tree.tree.root, ms, o, z, sigma,
    proveScheduledSalted salts s.depth 0 s.depth 2 s.queries mSeed l.terms
      (maskedTarget l.offset γ sigma) [gf192One, γ] tree comb⟩

/-- Use the same little-endian equality table for all three columns.
The gate array is evaluated once and padded only on reads. -/
@[expose] def gateValues (s : CircuitDynamicStatement) (wit : Array W)
    (x : Fin s.circuit.depth → W) : Words W :=
  let data := gateTable gf192RingModel s.circuit s.pubInputs wit
  let xs := List.ofFn x
  let weights := Scaled.Gruen.eqTable xs
  let n := 2^xs.length
  let read := fun i : Nat => data[i]?.getD (gf192Zero, gf192Zero, gf192Zero)
  let eval := fun p : Words W → W =>
    soa3DotLazy128 weights (Scaled.tabulate n fun i => p (read i))
  (eval Prod.fst, eval (fun t => t.2.1), eval (fun t => t.2.2))

theorem gateValues_eq (s : CircuitDynamicStatement) (wit : Array W)
    (τ x : Fin s.circuit.depth → W) :
    gateValues s wit x =
      atColumns gf192RingModel (columns gf192RingModel s.circuit s.pubInputs wit τ) x := by
  let data := gateTable gf192RingModel s.circuit s.pubInputs wit
  let read := fun i : Nat => data[i]?.getD (gf192Zero, gf192Zero, gf192Zero)
  let xs := List.ofFn x
  have pick (p : Words W → W) :
      soa3DotLazy128 (Scaled.Gruen.eqTable xs)
          (Scaled.tabulate (2^xs.length) fun i => p (read i)) =
        Aurora.Proof.MBP.mle gf192RingModel
          (fun y => p (tableRow gf192RingModel data y)) x :=
    ((Scaled.Gruen.eqTable_spec xs).dot (fun i => p (read i)) _ (Nat.le_refl _)).trans
      (JaggedOpening.mle_eq (fun i => p (read i)) x)
  exact Prod.ext (pick Prod.fst)
    (Prod.ext (pick (fun t => t.2.1)) (pick (fun t => t.2.2)))

/-- The opening and response share their three values and equality weight.
Use the circuit depth to interpret the point even for a short or long tape.
The mask still accounts for every supplied challenge. -/
@[expose] def sealFast (s : CircuitDynamicStatement) (wit : Array W) (f : Tab)
    (τ : Fin s.circuit.depth → W) (seed : Digest384) (xs : List W) : Opening W × Response :=
  let x := tauPoint gf192RingModel (m := s.circuit.depth) xs
  let v := gateValues s wit x
  let w := eqAt gf192RingModel τ x
  let bank := pads s.numWires s.circuit.depth f
  let o := sealOpening gf192RingModel w (padClaim gf192RingModel bank xs) v bank.terminal
  (o, answerSeal s.base f seed v w o)

@[expose] def finishProofFast (s : CircuitDynamicStatement) (wit : Array W) (f fMask : Tab)
    (salts : SaltSource) (tree : Scaled384.Oracle) (τ : Fin s.circuit.depth → W)
    (ms : List (Words W)) (seed : Digest384) (tr : RoundLog W) : CircuitProof384 :=
  let xs := tr.map Prod.snd
  let (o, z) := sealFast s wit f τ seed xs
  let l := terminal s τ seed xs o z
  let sigma := Scaled.Gruen.fastTotal l.terms fMask
  let mSeed := maskBatchSeed seed o z sigma
  let γ := Scaled384.outside mSeed
  let comb := (Scaled.materialize (2^s.depth) (weighted [gf192One, γ] [f, fMask])).read
  ⟨tree.tree.root, ms, o, z, sigma,
    proveScheduledSalted salts s.depth 0 s.depth 2 s.queries mSeed l.terms
      (maskedTarget l.offset γ sigma) [gf192One, γ] tree comb⟩

@[csimp] theorem finishProof_csimp : @finishProof = @finishProofFast := by
  funext s wit f fMask salts tree τ ms seed tr
  have weight (x : Fin s.circuit.depth → W) :
      Aurora.Proof.MBP.mle gf192RingModel (columns gf192RingModel s.circuit s.pubInputs wit τ).w x =
        eqAt gf192RingModel τ x := eqAt_exact gf192RingModel τ x
  simp only [finishProof, finishProofFast, sealFast, oracleOpening, gateValues_eq s wit τ, weight]

@[expose] def buildProof (s : CircuitDynamicStatement) (wit : Array W)
    (f fMask : Tab) (salts : SaltSource) : CircuitProof384 :=
  let tree := commitSalted s.depth 2 (salts 0) [f, fMask]
  let init := beginProof s tree.tree.root
  let τ := separation s.circuit.depth init
  let cols := columns gf192RingModel s.circuit s.pubInputs wit τ
  let bank := pads s.numWires s.circuit.depth f
  let ms := sendRounds bank s.circuit.depth (0,⟨s.circuit.depth,cols⟩) init
  let log := replayRounds init ms
  finishProof s wit f fMask salts tree τ ms log.1 log.2

open Aurora.Proof.MBP (headFin tailFin toNatBits eqBasis)
open Aurora.Proof.JaggedLayout (toNatBits_lt_two_pow)

/-- The low bit selects the first coordinate in both the WHIR equality
table and the circuit separation polynomial. -/
private theorem chi_bits {m : Nat} (τ : Fin m → W) (y : Fin m → Bool) :
    Scaled.Gruen.chi (List.ofFn τ) (toNatBits y) = eqBasis gf192RingModel τ y := by
  induction m with
  | zero => rw [List.ofFn_zero] <;> rfl
  | succ m ih =>
    rw [List.ofFn_succ, eqBasis, ← ih (tailFin τ) (tailFin y)]
    let C := gf192RingModel
    let x := headFin τ
    let xs := List.ofFn (tailFin τ)
    let i := toNatBits (tailFin y)
    change Scaled.Gruen.chi (x :: xs) ((if headFin y then 1 else 0) + 2*i) =
      C.mul (C.eq1 x (headFin y)) (Scaled.Gruen.chi xs i)
    cases headFin y
    · simp only [Scaled.Gruen.chi, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
        show 2*i / 2 = i by omega, show 2*i % 2 = 0 by omega]
      let v := Scaled.Gruen.chi xs i
      change C.add v (C.mul x v) = C.mul (C.add C.one x) v
      rw [C.right_distrib, C.one_mul]
    · simp only [Scaled.Gruen.chi, ↓reduceIte,
        show (1+2*i) / 2 = i by omega, show (1+2*i) % 2 ≠ 0 by omega] <;> rfl

/-- Expand the weights once by suffixes. The three gate arrays need only
the live rows, since the cubic sender already reads missing cells as zero. -/
@[expose] def packGateColumns (s : CircuitDynamicStatement) (wit : Array W)
    (τ : Fin s.circuit.depth → W) : ColumnArrays W :=
  let weights := Scaled.Gruen.eqTable (List.ofFn τ)
  let data := gateTable gf192RingModel s.circuit s.pubInputs wit
  ⟨Array.ofFn (fun i : Fin (2^s.circuit.depth) => soa3Get weights i.val),
    data.map Prod.fst, data.map (fun t => t.2.1), data.map (fun t => t.2.2)⟩

theorem view_packGateColumns (s : CircuitDynamicStatement) (wit : Array W)
    (τ : Fin s.circuit.depth → W) :
    ColumnArrays.view gf192RingModel s.circuit.depth (packGateColumns s wit τ) =
      columns gf192RingModel s.circuit s.pubInputs wit τ := by
  let data := gateTable gf192RingModel s.circuit s.pubInputs wit
  have lane (p : Words W → W) (zero : p (gf192Zero, gf192Zero, gf192Zero) = gf192Zero) :
      ColumnArrays.read gf192RingModel s.circuit.depth (data.map p) =
        fun y => p (tableRow gf192RingModel data y) := by
    funext y
    simp only [ColumnArrays.read, Array.getD_eq_getD_getElem?, Array.getElem?_map,
      tableRow, cubeIndex]
    cases data[toNatBits y]? with
    | none => exact zero.symm
    | some t => rfl
  dsimp only [packGateColumns, ColumnArrays.view, columns]
  rw [Columns.mk.injEq]
  refine ⟨?_, lane Prod.fst rfl, lane (fun t => t.2.1) rfl, lane (fun t => t.2.2) rfl⟩
  funext y
  have hi := toNatBits_lt_two_pow y
  have h : toNatBits y < 2^(List.ofFn τ).length := by rw [List.length_ofFn]; exact hi
  simp only [ColumnArrays.read, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    hi, ↓reduceDIte, Option.getD_some]
  exact ((Scaled.Gruen.eqTable_spec (List.ofFn τ)).get _ h).trans (chi_bits τ y)

@[expose] def sendIndexedRounds (s : CircuitDynamicStatement) (wit : Array W)
    (τ : Fin s.circuit.depth → W) (bank : Pads W) (init : Digest384) : List (Words W) :=
  sendRoundsArray bank s.circuit.depth 0 s.circuit.depth (packGateColumns s wit τ) init

@[expose] def buildProofFast (s : CircuitDynamicStatement) (wit : Array W)
    (f fMask : Tab) (salts : SaltSource) : CircuitProof384 :=
  let tree := commitSalted s.depth 2 (salts 0) [f, fMask]
  let init := beginProof s tree.tree.root
  let τ := separation s.circuit.depth init
  let bank := pads s.numWires s.circuit.depth f
  let ms := sendIndexedRounds s wit τ bank init
  let log := replayRounds init ms
  finishProof s wit f fMask salts tree τ ms log.1 log.2

@[csimp] theorem buildProof_csimp : @buildProof = @buildProofFast := by
  funext s wit f fMask salts
  simp only [buildProof, buildProofFast, sendIndexedRounds, sendRoundsArray_eq,
    view_packGateColumns]

@[expose] def proveCircuitDynamic384 (s : CircuitDynamicStatement) (w : CircuitDynamicWitness) :
    Option CircuitProof384 :=
  if ValidCircuitWitness s w then
    some (buildProof s w.privWires (witnessBank s w).read (maskBank s w).read (witnessSalts w))
  else none

theorem verifyCircuitDynamic384_opening (s : CircuitDynamicStatement) (p : CircuitProof384)
    (ok : verifyCircuitDynamic384 s p = true) :
    let init := beginProof s p.root
    let τ := separation s.circuit.depth init
    let log := replayRounds init p.messages
    let l := terminal s τ log.1 (log.2.map Prod.snd) p.opening p.response
    let ms := maskBatchSeed log.1 p.opening p.response p.maskEval
    let γ := Scaled384.outside ms
    s.admitted = true ∧ p.messages.length = s.circuit.depth ∧
    verifyScheduled s.depth s.depth 2 s.queries ms l.terms
      (maskedTarget l.offset γ p.maskEval) [gf192One, γ] p.root p.stages = true ∧
    replay gf192RingModel gf192Zero log.2 =
      readSeal gf192RingModel (eqAt gf192RingModel τ (atPoint gf192RingModel log.2)) p.opening := by
  obtain ⟨checks,hv⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨adm,sz⟩ := Bool.and_eq_true_iff.mp checks
  simp only [checkAt,verifyCircuitZerocheck,Bool.and_eq_true,decide_eq_true_eq] at hv
  exact ⟨adm,of_decide_eq_true sz,hv.1.2,hv.2⟩

theorem terminal_honest (s : CircuitDynamicStatement) (wit : Array W) (f : Tab)
    (τ : Fin s.circuit.depth → W) (seed : Digest384) (xs : List W)
    (size : wit.size = s.numWires) (wire : ∀ i < wit.size, f i = wit[i]?.getD gf192Zero)
    (len : xs.length = s.circuit.depth) :
    let cols := columns gf192RingModel s.circuit s.pubInputs wit τ
    let x := tauPoint gf192RingModel (m := s.circuit.depth) xs
    let o := oracleOpening gf192RingModel cols (pads s.numWires s.circuit.depth f) xs
    let z := answerSeal s.base f seed (atColumns gf192RingModel cols x) (eqAt gf192RingModel τ x) o
    (terminal s τ seed xs o z).eval f = gf192Zero := by
  intro cols x o z
  let v := linearColumns s.depth s.numWires s.circuit s.pubInputs x
  let mask := linearPadClaim s.depth s.numWires xs
  let weight := eqAt gf192RingModel τ x
  have fits : wit.size ≤ 2^s.depth := by
    rw [size]
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) s.capacity
  have values : evalWords v f = atColumns gf192RingModel cols x := by
    have h := eval_linearColumns s.depth s.circuit s.pubInputs wit τ x f fits wire
    rw [size] at h
    exact h
  have ho : o = sealOpening gf192RingModel weight (mask.eval f) (evalWords v f)
      (f s.base, f (s.base+1), f (s.base+2)) := by
    rw [values]
    unfold mask weight
    rw [linearPadClaim_eval _ _ _ _ _ len s.capacity, ← eqAt_exact]
    rfl
  let e := sample (maskSeed seed o z.k0 z.k1)
  let β := sample (batchSeed seed o z)
  have hz : z = respond weight (v.1.eval f) (v.2.1.eval f)
      (f (s.base+3)) (f (s.base+4)) (f (s.base+5)) (f (s.base+6)) e := by
    change z = respond weight (evalWords v f).1 (evalWords v f).2.1 _ _ _ _ _
    rw [values]
    rfl
  change (batch s.depth s.base v.1 v.2.1 v.2.2 mask weight e β o z).eval f = _
  rw [ho,hz]
  exact batch_eval _ _ _ _ _ _ _ _ _ _ s.capacity

theorem total_weighted_two (ws : Scaled.Weights) (γ : W) (f fMask : Tab) :
    Scaled.total ws (weighted [gf192One, γ] [f, fMask]) =
      gf192AddExec (Scaled.total ws f) (gf192MulExec γ (Scaled.total ws fMask)) := by
  induction ws with
  | nil =>
    let C := gf192RingModel
    change C.zero = C.add C.zero (C.mul γ C.zero)
    rw [C.mul_zero, C.add_zero]
  | cons t ws ih =>
    obtain ⟨c, xs⟩ := t
    rw [Scaled.total, Scaled.total, Scaled.total, ih, Scaled.mle_weighted]
    dsimp only [List.map, Scaled.dot]
    let C := gf192RingModel
    change C.add (C.mul c (C.add (C.mul C.one (Scaled.mle xs f))
        (C.add (C.mul γ (Scaled.mle xs fMask)) C.zero)))
      (C.add (Scaled.total ws f) (C.mul γ (Scaled.total ws fMask))) =
      C.add (C.add (C.mul c (Scaled.mle xs f)) (Scaled.total ws f))
        (C.mul γ (C.add (C.mul c (Scaled.mle xs fMask)) (Scaled.total ws fMask)))
    rw [C.one_mul, C.add_zero, C.left_distrib c, C.left_distrib γ,
      ← C.mul_assoc c γ, C.mul_comm c γ, C.mul_assoc γ c, C.add_four_interchange]

theorem whir_honest (s : CircuitDynamicStatement) (f fMask : Tab) (salts : SaltSource)
    (l : Lin) (seed : Digest384) (γ : W) (adm : s.admitted = true)
    (fits : l.Fits s.depth) (claim : l.eval f = gf192Zero) :
    let tree := commitSalted s.depth 2 (salts 0) [f, fMask]
    let sigma := Scaled.total l.terms fMask
    let target := maskedTarget l.offset γ sigma
    let comb := weighted [gf192One, γ] [f, fMask]
    verifyScheduled s.depth s.depth 2 s.queries seed l.terms target [gf192One, γ] tree.tree.root
      (proveScheduledSalted salts s.depth 0 s.depth 2 s.queries seed l.terms target
        [gf192One, γ] tree comb) = true := by
  obtain ⟨_,pos,cap⟩ := s.bounds adm
  have h := Scaled384.steps_complete_salted salts s.depth 0 s.depth 2 s.queries seed l.terms
    [gf192One, γ] [f, fMask] pos (Nat.le_refl _) rfl fits
    (Nat.le_trans (Nat.add_le_add_right cap 2) (by decide)) s.queries_pos
  have ef : Scaled.total l.terms f = l.offset := (gf192RingModel.neg_unique claim).symm
  have e : Scaled.total l.terms (weighted [gf192One, γ] [f, fMask]) =
      maskedTarget l.offset γ (Scaled.total l.terms fMask) := by
    rw [total_weighted_two, ef]; rfl
  dsimp only at h ⊢
  rw [e] at h
  exact h

/-- Complete the honest sender at any separation and query tape satisfying
the prover equation. This proof authenticates the actual masked opening on
the committed 2-table salted oracle, before using zerocheck completeness. -/
private theorem honest_finish (s : CircuitDynamicStatement) (wit : Array W)
    (f fMask : Tab) (salts : SaltSource)
    (τ : Fin s.circuit.depth → W) (ms : List (Words W)) (seed : Digest384) (tr : RoundLog W)
    (adm : s.admitted = true) (size : wit.size = s.numWires)
    (wire : ∀ i < wit.size, f i = wit[i]?.getD gf192Zero)
    (clear : s.circuit.evalClear gf192RingModel s.pubInputs wit = true)
    (len : (tr.map Prod.snd).length = s.circuit.depth)
    (honest : proveCircuitZerocheck gf192RingModel s.circuit s.pubInputs wit τ
        (pads s.numWires s.circuit.depth f) (tr.map Prod.snd) =
      ⟨tr, oracleOpening gf192RingModel (columns gf192RingModel s.circuit s.pubInputs wit τ)
        (pads s.numWires s.circuit.depth f) (tr.map Prod.snd)⟩) :
    let tree := commitSalted s.depth 2 (salts 0) [f, fMask]
    let p := finishProof s wit f fMask salts tree τ ms seed tr
    checkAt s tree.tree.root τ seed tr p.opening p.response p.maskEval p.stages = true := by
  intro tree p
  let xs := tr.map Prod.snd
  let l := terminal s τ seed xs p.opening p.response
  let auth : Authenticate W :=
    fun _ _ _ => checkTerminal s tree.tree.root τ seed p.response p.maskEval p.stages
  have claim : l.eval f = gf192Zero := terminal_honest s wit f τ seed xs size wire len
  have check : auth s.circuit s.pubInputs τ xs p.opening = true := by
    dsimp only [auth, checkTerminal, p, finishProof]
    rw [Scaled.materialize_eq, Scaled.Gruen.fastTotal_eq]
    exact whir_honest s f fMask salts l
      (maskBatchSeed seed p.opening p.response (Scaled.total l.terms fMask))
      (Scaled384.outside (maskBatchSeed seed p.opening p.response (Scaled.total l.terms fMask)))
      adm (terminal_fits _ _ _ _ _ _) claim
  have h := verifyCircuitZerocheck_of_opening gf192RingModel s.circuit s.pubInputs wit τ
    (pads s.numWires s.circuit.depth f) xs auth clear len check
  dsimp only [xs] at h
  rw [honest] at h
  exact h

private theorem check_finish (s : CircuitDynamicStatement) (wit : Array W)
    (f fMask : Tab) (salts : SaltSource)
    (tree : Scaled384.Oracle) (τ : Fin s.circuit.depth → W) (ms : List (Words W))
    (seed : Digest384) (tr : RoundLog W) :
    let p := finishProof s wit f fMask salts tree τ ms seed tr
    verifyCircuitDynamic384 s p =
      (s.admitted && decide (ms.length = s.circuit.depth) &&
        let init := beginProof s tree.tree.root
        let log := replayRounds init ms
        checkAt s tree.tree.root (separation s.circuit.depth init) log.1 log.2
          p.opening p.response p.maskEval p.stages) := by
  simp only [verifyCircuitDynamic384,finishProof]
  rfl

theorem buildProof_complete (s : CircuitDynamicStatement) (wit : Array W)
    (f fMask : Tab) (salts : SaltSource)
    (adm : s.admitted = true) (size : wit.size = s.numWires)
    (wire : ∀ i < wit.size, f i = wit[i]?.getD gf192Zero)
    (clear : s.circuit.evalClear gf192RingModel s.pubInputs wit = true) :
    verifyCircuitDynamic384 s (buildProof s wit f fMask salts) = true := by
  let tree := commitSalted s.depth 2 (salts 0) [f, fMask]
  let init := beginProof s tree.tree.root
  let τ := separation s.circuit.depth init
  let cols := columns gf192RingModel s.circuit s.pubInputs wit τ
  let bank := pads s.numWires s.circuit.depth f
  let ms := sendRounds bank s.circuit.depth (0,⟨s.circuit.depth,cols⟩) init
  let log := replayRounds init ms
  have sz : ms.length = s.circuit.depth := send_length _ _ _ _
  have len : (log.2.map Prod.snd).length = s.circuit.depth := by
    rw [List.length_map, ← List.length_map (f := Prod.fst) (as := log.2)]
    exact (congrArg List.length (replay_messages init ms)).trans sz
  rw [buildProof]
  dsimp only
  rw [check_finish]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨adm,decide_eq_true sz⟩,
    honest_finish s wit f fMask salts τ ms log.1 log.2 adm size wire clear len
      (send_prover s wit bank init)⟩

/-- Completeness for every admissible instance and every salt. No assumption
of successful proof construction, path verification or sampler behavior. -/
theorem proveCircuitDynamic384_complete (s : CircuitDynamicStatement) (w : CircuitDynamicWitness)
    (valid : ValidCircuitWitness s w = true) :
    ∃ p, proveCircuitDynamic384 s w = some p ∧ p.root = commitCircuit384 s w ∧
      verifyCircuitDynamic384 s p = true := by
  refine ⟨buildProof s w.privWires (witnessBank s w).read (maskBank s w).read (witnessSalts w),?_,?_,?_⟩
  · rw [proveCircuitDynamic384, ite_eq_left valid]
  · simp only [buildProof, finishProof, commitCircuit384]
  · simp only [ValidCircuitWitness, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact buildProof_complete s w.privWires _ _ _ valid.1.1 valid.1.2 (by
      intro i hi
      rw [witnessBank, Scaled.materialize_eq, ite_eq_left (valid.1.2 ▸ hi)]) valid.2

/-- Changing the salt never invalidates an honest witness. -/
theorem fresh_salt_complete (s : CircuitDynamicStatement) (w : CircuitDynamicWitness)
    (valid : ValidCircuitWitness s w = true) (r : Digest384) :
    let fresh := {w with hidingSalt := r}
    ∃ p, proveCircuitDynamic384 s fresh = some p ∧ p.root = commitCircuit384 s fresh ∧
      verifyCircuitDynamic384 s p = true :=
  proveCircuitDynamic384_complete s _ ((valid_change_salt s w r).trans valid)

/-- An independent equation-level acceptance criterion on arbitrary inputs.
Both the terminal constraint and the masked cubic use exactly this replay. -/
theorem verifyCircuitDynamic384.iff (s : CircuitDynamicStatement) (p : CircuitProof384) :
    let init := beginProof s p.root
    let τ := separation s.circuit.depth init
    let log := replayRounds init p.messages
    verifyCircuitDynamic384 s p = true ↔
      s.admitted = true ∧ p.messages.length = s.circuit.depth ∧
      checkTerminal s p.root τ log.1 p.response p.maskEval p.stages (log.2.map Prod.snd) p.opening = true ∧
      replay gf192RingModel gf192Zero log.2 =
        readSeal gf192RingModel (eqAt gf192RingModel τ (atPoint gf192RingModel log.2)) p.opening := by
  intro init τ log
  constructor
  · exact verifyCircuitDynamic384_opening s p
  · rintro ⟨adm,n,auth,last⟩
    have len : log.2.length = s.circuit.depth := by
      rw [← List.length_map (f := Prod.fst)]
      exact (congrArg List.length (replay_messages init p.messages)).trans n
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨adm,decide_eq_true n⟩,?_⟩
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,decide_eq_true len⟩,auth⟩,
      decide_eq_true last⟩

theorem verifyCircuitDynamic384.reject_empty_stages (s : CircuitDynamicStatement)
    (p : CircuitProof384) : verifyCircuitDynamic384 s { p with stages := [] } = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have paths := (verifyCircuitDynamic384_opening s _ h).2.2.1
  have tr := Scaled384.verifyScheduled_trace _ _ _ _ _ _ _ _ _ _ paths
  rw [Scaled384.StageTrace] at tr
  exact tr

end Aurora.Exec.Circuit384

end
