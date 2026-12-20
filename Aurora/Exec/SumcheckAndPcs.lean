module

public import Aurora.Exec.Workloads
public import Aurora.Exec.LazyDotAndClmul4
public import Aurora.Exec.AdditiveTaylor
public import Aurora.Proof.LatticeBackends

set_option autoImplicit false

public section

namespace Aurora.Exec

open Aurora.Core Aurora.Core.Syntax Aurora.Target.Receiver
open Aurora.Proof.FoldCore (UniformPlanLayout InterleavedCodeSchedule reconstructG1 evalCubic
  sealCLinePointCheck svoContractBuckets ProofBackendSpec)
open Aurora.Exec.FieldsSoA Aurora.Exec.KeccakDuplexMerkle

@[inline, expose] def word192 (a : GF192Word) : List UInt64 := [a.w0,a.w1,a.w2]
@[inline, expose] def first192 (a : Hash256) : GF192Word := ⟨a.w0,a.w1,a.w2⟩
@[inline, expose] def hashTrace (xs : List UInt64) := keccakLeafHash256 xs.toArray

@[expose] def challenge192 (xs : List UInt64) : GF192Word :=
  (execDuplexSqueezeGF192 (execDuplexAbsorbList execDuplexInit xs)).1

@[expose] def workloadNumber : ExecWorkloadId → UInt8
  | .w1StagedIsaBlock => 1
  | .w2DreggFiJoinSplit => 2
  | .w3Mxfp4MicroBlock => 3

@[expose] def backendNumber : ExecBackendMode → UInt8
  | .gentleWhirOpeningShipped => 1
  | .akitaWhiteoutAjtai => 2
  | .voleInTheHeadQuicksilver => 3

structure Opening where
  root : Hash256
  words : List UInt64
  shell : List ShellOp
  valid : Bool
  norms : Option LatticeCheckParams := none

@[expose] def whirPlan : UniformPlanLayout := ⟨48,16,6,2⟩

@[expose] def paddedTable (cells : List UInt64) (seed : Hash256) : SoA3GF192 :=
  let rows := cells.toArray
  let words := Array.ofFn fun i : Fin whirPlan.totalRows =>
    if whirPlan.inSupp i.val then
      first192 (hashTrace (0x504144 :: UInt64.ofNat i.val :: hashWords seed))
    else ⟨rows.getD i.val 0,0,0⟩
  soa3OfWords words

@[expose] def foldFour : Nat → SoA3GF192 → GF192Word → SoA3GF192
  | 0, t, _ => t
  | n+1, t, r => foldFour n (soa3FoldLayerLinear t r) (gf192SqExec r)

theorem foldFour_succ (n : Nat) (t : SoA3GF192) (r : GF192Word) :
    foldFour (n+1) t r = foldFour n (soa3FoldLayer t r) (gf192SqExec r) := by
  rw [foldFour, soa3FoldLayerLinear_eq_soa3FoldLayer]

/-- The shipped profile commits 16 columns of eight monomial coefficients
each. The same layout is used by both conformance and dynamic openings. -/
@[expose] def whirColumnInput (t : SoA3GF192) (j : Fin 16) :=
  soa3OfWords (Array.ofFn fun i : Fin 8 => soa3Get t (16*i.val+j.val))

@[expose] def whirColumn (t : SoA3GF192) (j : Fin 16) :=
  soa3EncodeRsMonomial (whirColumnInput t j)

@[expose] def whirColumnFast (t : SoA3GF192) (j : Fin 16) :=
  soa3EncodeRsMonomialFast 3 (whirColumnInput t j)

/-- Native code uses Taylor splitting. The exact equality includes the
full arrays of symbols, hence it also preserves every Merkle input. -/
@[csimp] theorem whirColumn_csimp : whirColumn = whirColumnFast := by
  funext t j
  exact (soa3EncodeRsMonomialFast_eq 3 (whirColumnInput t j) (by
    rw [whirColumnInput, soa3OfWords_size, Array.size_ofFn])).symm

@[expose] def whirHorner (x : GF192Word) (xs : List GF192Word) :=
  horner gf192RingModel x xs

/-- Walk high-to-low with a single accumulator. Wide multiplication uses
the unrolled carryless product and reduces each of the three limbs once. -/
@[expose] def whirHornerFast (x : GF192Word) (xs : List GF192Word) :=
  xs.reverse.foldl (fun a v => gf192AddExec v (GF192Wide.mul x a).reduce) gf192Zero

@[csimp] theorem whirHorner_csimp : whirHorner = whirHornerFast := by
  funext x xs
  unfold whirHorner whirHornerFast
  rw [List.foldl_reverse]
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    rw [horner, List.foldr_cons, GF192Wide.reduce_mul, ih]
    rfl

@[expose] def gentleWhirOpeningShipped (cells : List UInt64) (stmt : Hash256) : Opening :=
  let t := paddedTable cells stmt
  -- Write f(X) = sum_j X^j f_j(X^16). Each Merkle leaf commits to
  -- the sixteen f_j evaluated at one common subfield point.
  let columns := Array.ofFn (whirColumn t)
  let row := fun i => columns.toList.map fun col => soa3Get col i
  let leaves := Array.ofFn fun i : Fin 16 => hashTrace ((row i.val).flatMap word192)
  let tree := buildMerkleTree256 leaves
  let root := tree.root
  let r := challenge192 (hashWords stmt ++ hashWords root)
  -- Finish reading the table before transferring the three lanes to the fold.
  let value := whirHorner r (rsCoefficients t)
  let shape := soa3Size t == 128
  let folded := foldFour InterleavedCodeSchedule.gentleWhir.kStep t r
  let j := 2 * (r.w0.toNat % 8)
  let mp := packMultiproof256 tree #[j,j+1]
  let q := mp.indices.map (fun i => leaves.getD i zeroHash256)
  let symbols := (row j ++ row (j+1)).flatMap word192
  let consistent := fun i => whirHorner r (row i) ==
    rsEval (rsCoefficients folded) (UInt64.ofNat i)
  let tail := (List.range 8).flatMap (fun i => word192 (soa3Get folded i))
  let aux := mp.auxHashes.toList.flatMap hashWords
  let r4 := gf192SqExec (gf192SqExec r)
  let r16 := gf192SqExec (gf192SqExec r4)
  let reduced := whirHorner r16 (rsCoefficients folded)
  { root
    words := [UInt64.ofNat j] ++ symbols ++ aux ++ tail ++ word192 value
    shell := [.absorbWords (hashWords root), .squeezeChallenge 4]
    valid := whirPlan.padNullityOk && shape && soa3Size folded == 8 &&
      mp.auxHashes.size == 3 && consistent j && consistent (j+1) && value == reduced &&
      verifySteinerMultiproof256 keccakCompress256 root q mp }

@[expose] def ajtaiColumn (j : Nat) (i : Fin 2) : CycloModQ :=
  let h := hashTrace [0x414a544149,UInt64.ofNat (j / 2^64),UInt64.ofNat j,UInt64.ofNat i.val]
  CycloModQ.ofCoeffs h.w0.toNat h.w1.toNat h.w2.toNat h.w3.toNat

@[expose] def cycloNormSq (x : CycloModQ) : Nat :=
  x.c0.centeredAbs^2 + x.c1.centeredAbs^2 + x.c2.centeredAbs^2 + x.c3.centeredAbs^2

/-- Two ring rows and one active column per trace cell. A column index encodes both the position and the full word. The fixed vector uses a
reproducible box mask so a second implementation can replay it byte for byte. -/
@[expose] def akitaWhiteoutAjtai (cells : List UInt64) (stmt : Hash256) : Opening :=
  let support := cells.zipIdx.map fun x => x.2 * 2^64 + x.1.toNat
  let col := fun i => Aurora.Proof.LatticeBackends.payPerSupportAjtai
    CycloModQ.ringModel ajtaiColumn support i
  let mat := [support.map (fun j => ajtaiColumn j 0), support.map (fun j => ajtaiColumn j 1)]
  let mask := support.map fun j =>
    let h := hashTrace (0x424f58 :: UInt64.ofNat (j / 2^64) :: UInt64.ofNat j :: hashWords stmt)
    let box := fun (x : UInt64) => (x.toNat % 63 + cycloQ - 31) % cycloQ
    CycloModQ.ofCoeffs (box h.w0) (box h.w1) (box h.w2) (box h.w3)
  let z := mask.map (CycloModQ.add CycloModQ.one)
  let target := List.zipWith CycloModQ.add [col 0,col 1] (cycloMatVec mat mask)
  let tw := target.flatMap CycloModQ.encodeWords
  let norm := z.foldl (fun a x => max a x.infNorm) 0
  let sq := z.foldl (fun a x => a + cycloNormSq x) 0
  { root := hashTrace tw
    words := tw ++ z.flatMap CycloModQ.encodeWords
    shell := [.verifyAjtaiModuleSis 2 32 cycloQ mat z target]
    valid := decide (2*norm < cycloQ ∧ sq ≤ (cells.length * 4096)) && cycloMatVec mat z == target
    norms := some ⟨2,cycloQ,norm,sq,(cells.length * 4096)⟩ }

@[expose] def seedChild (h : Hash256) (side : UInt64) :=
  hashTrace (0x505247 :: side :: hashWords h)

/-- Even and odd palette contractions are the two inputs to both protocols. -/
@[expose] def traceBucket (cells : List UInt64) (parity : Nat) : GF192Word :=
  let rows := cells.zipIdx
  svoContractBuckets gf192RingModel (fun i => rsPoint (i+1))
      ((rows.filter (fun x => x.2 % 2 == parity)).map fun x => (x.2%16, ⟨x.1,0,0⟩)) 16

/-- Degree-two QuickSilver check with the product wire as the third MAC. -/
@[expose] def voleInTheHeadQuicksilver (cells : List UInt64) (stmt : Hash256) : Opening :=
  let root := seedChild stmt 0
  let lo := seedChild root 0
  let hi := seedChild root 1
  let u := first192 (seedChild lo 0)
  let v := first192 (seedChild lo 1)
  let w := first192 (seedChild hi 0)
  let a := traceBucket cells 0
  let b := traceBucket cells 1
  let c := gf192MulExec a b
  let a0 := gf192MulExec u v
  let a1 := gf192AddExec (gf192AddExec (gf192MulExec u b) (gf192MulExec v a)) w
  let delta := challenge192 (hashWords root ++ word192 a0 ++ word192 a1)
  let mac := fun x y => gf192AddExec x (gf192MulExec y delta)
  let qa := mac u a
  let qb := mac v b
  let qc := mac w c
  let lhs := gf192AddExec (gf192MulExec qa qb) (gf192MulExec qc delta)
  let op := fun q k x => ShellOp.verifyVoleItMac (toSyntaxGF192 q) (toSyntaxGF192 k)
    (toSyntaxGF192 x) (toSyntaxGF192 delta)
  { root, words := [a0,a1,qa,qb,qc].flatMap word192
    shell := [op qa u a, op qb v b, op qc w c]
    valid := lhs == mac a0 a1 }

@[expose] def makeOpening (m : ExecBackendMode) (cells : List UInt64) (stmt : Hash256) : Opening :=
  match m with
  | .gentleWhirOpeningShipped => gentleWhirOpeningShipped cells stmt
  | .akitaWhiteoutAjtai => akitaWhiteoutAjtai cells stmt
  | .voleInTheHeadQuicksilver => voleInTheHeadQuicksilver cells stmt

structure Sumcheck where
  round : List UInt64
  sealWords : List UInt64
  valid : Bool

@[inline, expose] def checkSeal (a b w alpha t e z : GF192Word) : Bool :=
  gf192AddExec (gf192MulExec e a) alpha == z &&
    gf192MulExec z b == gf192AddExec (gf192MulExec e w) t

theorem checkSeal_sound (a b w alpha t e z : GF192Word)
    (ok : checkSeal a b w alpha t e z = true) :
    sealCLinePointCheck gf192RingModel a b w alpha t e := by
  simp only [checkSeal, Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨z, ok⟩

/-- Contract even and odd rows separately, then sum the product of two
affine lines over the Boolean endpoints. Send the constant and higher
coefficients. The receiver recovers the linear term from the sum. -/
@[expose] def sumcheckAndSeal (cells : List UInt64) (stmt root : Hash256) : Sumcheck :=
  let a0 := traceBucket cells 0
  let b0 := traceBucket cells 1
  let a1 := first192 stmt
  let b1 := first192 root
  let da := gf192AddExec a0 a1
  let db := gf192AddExec b0 b1
  let g0 := gf192MulExec a0 b0
  let g2 := gf192MulExec da db
  let g3 := gf192Zero
  let claim := gf192AddExec g0 (gf192MulExec a1 b1)
  let round := [claim,g0,g2,g3].flatMap word192
  let g1 := reconstructG1 gf192RingModel claim g0 g2 g3
  let fs := hashWords stmt ++ hashWords root ++ round
  let x := challenge192 fs
  let a := gf192AddExec a0 (gf192MulExec da x)
  let b := gf192AddExec b0 (gf192MulExec db x)
  let w := evalCubic gf192RingModel g0 g1 g2 g3 x
  let alpha := first192 (hashTrace (0x5345414c :: fs))
  let t := gf192MulExec alpha b
  let e := challenge192 (fs ++ word192 t)
  let z := gf192AddExec (gf192MulExec e a) alpha
  ⟨round, [alpha,t,z].flatMap word192,
    w == gf192MulExec a b && checkSeal a b w alpha t e z⟩

@[expose] def backendSpec (m : ExecBackendMode) : ProofBackendSpec :=
  match m with
  | .gentleWhirOpeningShipped =>
    ⟨.hashCodewordBcs .whirLiftWhir, .hashRomQrom 256, .straightLineQrom, 192, 128, 0⟩
  | .akitaWhiteoutAjtai =>
    ⟨.latticeAjtaiFold .payPerSupportAjtai .whiteoutStatHiding, .moduleSis 2 32 cycloQ,
      .rewindingRomMsis, 192, 128, 4⟩
  | .voleInTheHeadQuicksilver =>
    ⟨.voleInTheHead, .voleSymmetric 192, .straightLineVole, 192, 128, 0⟩

structure Run where
  workload : ExecWorkloadId
  mode : ExecBackendMode
  execution : Execution
  statement : Hash256
  opening : Opening
  sumcheck : Sumcheck

@[expose] def runProver (w : ExecWorkloadId) (m : ExecBackendMode) : Run :=
  let trace := executeWorkload w
  let stmt := hashTrace ((workloadNumber w).toUInt64 :: (backendNumber m).toUInt64 :: trace.cells)
  let opening := makeOpening m trace.cells stmt
  ⟨w,m,trace,stmt,opening,sumcheckAndSeal trace.cells stmt opening.root⟩

@[expose] def Run.inputs (r : Run) := r.execution.cells.map laneWord

@[expose] def Run.program (r : Run) : TwoStratumProg GF2_192 :=
  let bindings := (List.range r.execution.cells.length).map fun i =>
    BoundaryBinding.mk i .committedCell .hid r.opening.root
  ⟨bindings, r.execution.checks ++ r.opening.shell, r.execution.constraints⟩

@[expose] def Run.envelope (r : Run) : AgileProofEnvelope :=
  let hashMode := r.mode == .gentleWhirOpeningShipped
  ⟨backendSpec r.mode,.hid,r.execution.cells.length*8,0,1,r.program.shell.length,
   r.program.vops.length, if hashMode then 4 else 0, if hashMode then 2 else 0,
   r.opening.valid, r.opening.norms, r.statement,
   hashTrace (envelopePayloadWords r.opening.root r.opening.words
     r.sumcheck.round r.sumcheck.sealWords)⟩

end Aurora.Exec

end
