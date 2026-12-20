module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.AprofWords
public import Aurora.Exec.SumcheckAndPcs

/-! APRF v1 transport for the Solana vault, with a single fixed gentle WHIR
profile. The sender uses a salt and private cells. On the wire, the two
parity contractions are public and checked through the authenticated rows.
The general circuit prover and its masked openings use Circuit384. -/

set_option autoImplicit false
set_option backward.match.sparseCases false

public section

namespace Aurora.Exec.WitnessFree

open Aurora.Prelude Aurora.Core.Syntax Aurora.Target.Receiver
open Aurora.Exec.FieldsSoA Aurora.Exec.KeccakDuplexMerkle
open Aurora.Proof.FoldCore (reconstructG1 evalCubic sealCLinePointCheck gruen_reconstructG1_unique)

/-- The four limbs of a digest fit without truncation in a single wire field. -/
theorem wireField_hashWords_inj {a b : Hash256}
    (h : wireField (hashWords a) = wireField (hashWords b)) : a = b := by
  have e := congrArg bytesToWordsLE h
  rw [bytesToWordsLE_wireField (hashWords a) (show 4 ≤ 512 by decide),
      bytesToWordsLE_wireField (hashWords b) (show 4 ≤ 512 by decide)] at e
  have roots : some a = some b :=
    congrArg (fun xs => readHash256At xs 0) (Option.some.inj e)
  exact Option.some.inj roots

/-- Public statement known to both prover and on-chain / client verifier (`0` private witness fields). -/
structure DynamicStatement where
  relationId    : UInt64
  pubWords      : List UInt64
  expectedClaim : GF192Word
  deriving DecidableEq, Repr

/-- Private witness known exclusively to the prover. -/
structure DynamicWitness where
  privCells  : List UInt64
  hidingSalt : Hash256
  deriving DecidableEq, Repr

/-- Canonical domain-separated digest of a `DynamicStatement`. -/
@[expose] def DynamicStatement.digest (s : DynamicStatement) : Hash256 :=
  hashTrace (0x41555244594E5354 :: s.relationId :: UInt64.ofNat s.pubWords.length ::
    (s.pubWords ++ word192 s.expectedClaim))

/-- The public affine endpoint must be available before computing the claim.
The full digest (including the claim) is used for every verifier challenge. -/
@[expose] def DynamicStatement.endpoint (s : DynamicStatement) : GF192Word :=
  first192 { s with expectedClaim := gf192Zero }.digest

@[expose] def contractionClaim (s : DynamicStatement) (root : Hash256)
    (a b : GF192Word) : GF192Word :=
  gf192AddExec (gf192MulExec a b) (gf192MulExec s.endpoint (first192 root))

/-- Relation on the data rows. The opening algorithm supplies the WHIR root. The salt is private input to that algorithm. -/
@[expose] def ValidDynamicOpening (stmt : DynamicStatement) (wit : DynamicWitness)
    (root : Hash256) : Bool :=
  decide (wit.privCells.length ≤ whirPlan.dataRows) &&
    contractionClaim stmt root (traceBucket wit.privCells 0) (traceBucket wit.privCells 1)
      == stmt.expectedClaim

open Aurora.Proof.FoldCore (daoThaler_svo_bucket_accum_eq directPaletteSum svoContractBuckets)

theorem scalar_product (x y : UInt64) :
    gf192RingModel.mul ⟨x,0,0⟩ ⟨y,0,0⟩ = ⟨gf64MulExec x y,0,0⟩ := by
  apply gf192_eq_of_toSyntax
  change toSyntaxGF192 (gf192MulExec _ _) = _
  rw [gf192MulExec_eq_syntax]
  have lift (z : UInt64) : toSyntaxGF192 ⟨z,0,0⟩ =
      GF2_192.mk ⟨z.toBitVec⟩ GF2_64.zero GF2_64.zero := rfl
  simp only [lift, GF2_192.mul, GF2_64.zero_mul, GF2_64.mul_zero,
    GF2_64.add_zero, gf64MulExec_eq_syntax]

private theorem direct_subfield (rows : List (UInt64 × Nat)) :
    ∃ x, directPaletteSum gf192RingModel (fun j => rsPoint (j+1))
      (rows.map fun p => (p.2 % 16, ⟨p.1,0,0⟩)) = ⟨x,0,0⟩ := by
  induction rows with
  | nil => exact ⟨0, rfl⟩
  | cons p rows ih =>
    obtain ⟨x,hx⟩ := ih
    rw [List.map_cons, directPaletteSum, hx, rsPoint, scalar_product]
    have add (y : UInt64) : gf192RingModel.add ⟨y,0,0⟩ ⟨x,0,0⟩ = ⟨y ^^^ x,0,0⟩ := by
      change GF192Word.mk _ (0 ^^^ 0) (0 ^^^ 0) = _
      rw [UInt64.xor_zero]
    exact ⟨_, add _⟩

/-- All trace cells and all palette entries come from the base field. -/
theorem traceBucket_subfield (cells : List UInt64) (parity : Nat) :
    (traceBucket cells parity).w1 = 0 ∧ (traceBucket cells parity).w2 = 0 := by
  let rows := cells.zipIdx.filter fun x => x.2 % 2 == parity
  have he : traceBucket cells parity = directPaletteSum gf192RingModel (fun j => rsPoint (j+1))
      (rows.map fun p => (p.2 % 16, ⟨p.1,0,0⟩)) := by
    apply daoThaler_svo_bucket_accum_eq gf192RingModel _ 16
    intro p hp
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp
    exact Nat.mod_lt y.2 (by decide)
  obtain ⟨x,hx⟩ := direct_subfield rows
  rw [he, hx]
  exact ⟨rfl,rfl⟩

/-- The public data contractions, the compressed cubic and the SealC messages. -/
structure SealedRound where
  a : GF192Word
  b : GF192Word
  claim : GF192Word
  g0 : GF192Word
  g2 : GF192Word
  g3 : GF192Word
  alpha : GF192Word
  t : GF192Word
  z : GF192Word

namespace SealedRound

@[expose] def round (s : SealedRound) := [s.claim,s.g0,s.g2,s.g3].flatMap word192
@[expose] def sealWords (s : SealedRound) := [s.alpha,s.t,s.z].flatMap word192
@[expose] def contractions (s : SealedRound) := word192 s.a ++ word192 s.b

@[expose] def eval (s : SealedRound) (x : GF192Word) :=
  let g1 := reconstructG1 gf192RingModel s.claim s.g0 s.g2 s.g3
  evalCubic gf192RingModel s.g0 g1 s.g2 s.g3 x

@[expose] def read (rs ss ts : List UInt64) : Option SealedRound := do
  guard (rs.length == 12 && ss.length == 9)
  return ⟨← readGF192At ts 0, ← readGF192At ts 3,
    ← readGF192At rs 0, ← readGF192At rs 3, ← readGF192At rs 6, ← readGF192At rs 9,
    ← readGF192At ss 0, ← readGF192At ss 3, ← readGF192At ss 6⟩

theorem read_round (s : SealedRound) (rest : List UInt64) :
    read s.round s.sealWords (s.contractions ++ rest) = some s := by rfl

end SealedRound

@[expose] def openingPrefix (st root : Hash256) := hashWords st ++ hashWords root

@[expose] def affineAt (a b x : GF192Word) :=
  gf192AddExec a (gf192MulExec (gf192AddExec a b) x)

/-- Chronological public challenges. The opening query precedes the cubic,
and the mask commitment t precedes the challenge e. -/
structure Challenges where
  r : GF192Word
  x : GF192Word
  e : GF192Word

@[expose] def sampleChallenges (st root : Hash256) (s : SealedRound) : Challenges :=
  let pref := openingPrefix st root
  let fs := pref ++ s.round
  ⟨challenge192 pref, challenge192 fs, challenge192 (fs ++ word192 s.t)⟩

/-- All variable-width fields are bounded before serialization. -/
structure Payload where
  root : Hash256
  msg : SealedRound
  op : List UInt64
  projections : List UInt64

namespace Payload

@[expose] def challenges (p : Payload) (stmt : DynamicStatement) :=
  sampleChallenges stmt.digest p.root p.msg

@[expose] def checksum (p : Payload) (st : Hash256) :=
  hashTrace ([0xd1,1] ++ openingPrefix st p.root ++
    p.msg.round ++ p.msg.sealWords ++ [UInt64.ofNat p.op.length] ++ p.op ++
    p.msg.contractions ++ p.projections)

@[expose] def tail (p : Payload) (st : Hash256) :=
  p.msg.contractions ++ (p.projections ++ hashWords (p.checksum st))

@[expose] def bundle (p : Payload) (st : Hash256) : AprofBundle :=
  ⟨[0xd1,1], wireField (hashWords st), wireField (hashWords p.root),
   wireField p.msg.round, wireField p.msg.sealWords, wireField p.op, wireField (p.tail st),
   wireBudget _ _ _ _ _ _ _ _⟩

@[expose] def readRoot (xs : List UInt64) : Option Hash256 :=
  if xs.length == 4 then readHash256At xs 0 else none

theorem readRoot_hashWords (h : Hash256) : readRoot (hashWords h) = some h := by rfl

@[expose] def readSide (ts : List UInt64) : List UInt64 :=
  let rest := ts.drop 6
  rest.take (rest.length - 4)

theorem readSide_tail (s : SealedRound) (ps : List UInt64) (h : Hash256) :
    readSide (s.contractions ++ (ps ++ hashWords h)) = ps := by
  rw [readSide, List.drop_left' (show s.contractions.length = 6 from rfl)]
  dsimp only
  rw [List.length_append, show (hashWords h).length = 4 from rfl, Nat.add_sub_cancel, List.take_left]

/-- Parse the complete frame. The statement digest is checked separately at
the ingress, before any variable-length backend parsing. -/
@[expose] def read (st : Hash256) (b : AprofBundle) : Option Payload := do
  guard (b.header == [0xd1,1])
  let root ← readRoot (← bytesToWordsLE b.commitmentRoot)
  let rs ← bytesToWordsLE b.sumcheckRound
  let ss ← bytesToWordsLE b.sealCMask
  let op ← bytesToWordsLE b.pcsOpening
  let ts ← bytesToWordsLE b.receiverTail
  let s ← SealedRound.read rs ss ts
  let p : Payload := ⟨root,s,op,readSide ts⟩
  if ts == p.tail st then some p else none

theorem read_bundle (p : Payload) (st : Hash256)
    (hop : p.op.length ≤ 512) (ht : (p.tail st).length ≤ 512) :
    read st (p.bundle st) = some p := by
  have hr : (hashWords p.root).length ≤ 512 := by exact (show 4 ≤ 512 by decide)
  have hs : p.msg.round.length ≤ 512 := by exact (show 12 ≤ 512 by decide)
  have hz : p.msg.sealWords.length ≤ 512 := by exact (show 9 ≤ 512 by decide)
  simp only [read, bundle, guard, beq_self_eq_true, ↓reduceIte, bytesToWordsLE_wireField _ hr,
    bytesToWordsLE_wireField _ hs, bytesToWordsLE_wireField _ hz, bytesToWordsLE_wireField _ hop,
    bytesToWordsLE_wireField _ ht, Option.bind_eq_bind, Option.bind_some, readRoot_hashWords]
  rw [tail, SealedRound.read_round]
  simp only [Option.bind_some, readSide_tail]
  change (if p.tail st == p.tail st then some p else none) = some p
  rw [ite_eq_left (beq_iff_eq.mpr rfl)]

end Payload

/-- Replace a zero draw by one. Independence of the input salt is a prover obligation. -/
@[expose] def sealMask (salt : Hash256) (fs : List UInt64) : GF192Word :=
  let h := first192 (hashTrace (0x5345414c :: hashWords salt ++ fs))
  if h == gf192Zero then gf192One else h

/-- Compress the product of the two affine lines, then seal their values at x.
Only t is appended to the transcript before e is sampled. -/
@[expose] def sumcheckAndSealDynamic (stmt : DynamicStatement) (root : Hash256)
    (a b : GF192Word) (salt : Hash256) : SealedRound :=
  let claim := contractionClaim stmt root a b
  let g0 := gf192MulExec a b
  let g2 := gf192MulExec (gf192AddExec a stmt.endpoint) (gf192AddExec b (first192 root))
  let fs := openingPrefix stmt.digest root ++ [claim,g0,g2,gf192Zero].flatMap word192
  let x := challenge192 fs
  let alpha := sealMask salt fs
  let t := gf192MulExec alpha (affineAt b (first192 root) x)
  let e := challenge192 (fs ++ word192 t)
  let z := gf192AddExec (gf192MulExec e (affineAt a stmt.endpoint x)) alpha
  ⟨a,b,claim,g0,g2,gf192Zero,alpha,t,z⟩

/-- Verify the polynomial and seal independently of the backend. The caller
also compares the received claim to the public statement. -/
@[expose] def checkRoundAt (stmt : DynamicStatement) (root : Hash256) (s : SealedRound)
    (c : Challenges) : Bool :=
  let u := affineAt s.a stmt.endpoint c.x
  let v := affineAt s.b (first192 root) c.x
  s.claim == contractionClaim stmt root s.a s.b &&
  s.g0 == gf192MulExec s.a s.b &&
  s.g2 == gf192MulExec (gf192AddExec s.a stmt.endpoint) (gf192AddExec s.b (first192 root)) &&
  s.g3 == gf192Zero && s.alpha != gf192Zero && s.t == gf192MulExec s.alpha v &&
  s.eval c.x == gf192MulExec u v && checkSeal u v (s.eval c.x) s.alpha s.t c.e s.z

/-- Fiat–Shamir instantiation of the interactive polynomial and seal checks. -/
@[expose] def checkRound (stmt : DynamicStatement) (root : Hash256) (s : SealedRound) : Bool :=
  checkRoundAt stmt root s (sampleChallenges stmt.digest root s)

/-- Expand a product of affine lines once, with the cross term in the
coefficient slot that the wire codec omits. -/
private theorem eval_lines {R : Type} (C : CommRingModel R) (a b da db x : R) :
    evalCubic C (C.mul a b) (C.add (C.mul a db) (C.mul da b)) (C.mul da db) C.zero x =
      C.mul (C.add a (C.mul da x)) (C.add b (C.mul db x)) := by
  dsimp only [evalCubic]
  rw [C.zero_mul, C.add_zero, C.right_distrib,
      C.right_distrib a, C.left_distrib a, C.left_distrib (C.mul da x),
      ← C.mul_assoc a, C.mul_comm (C.mul da x) b, ← C.mul_assoc b, C.mul_comm b da,
      C.mul_four_interchange da x db x, C.add_assoc (C.mul a b),
      C.add_assoc (C.mul (C.mul a db) x)]

/-- The sum constraint determines the missing cross term. In characteristic
two the two slopes specialize definitionally to XORs of the endpoints. -/
private theorem eval_restored {R : Type} (C : CommRingModel R) (a b a' b' x : R) :
    let da := C.add (C.neg a) a'
    let db := C.add (C.neg b) b'
    let g0 := C.mul a b
    let g2 := C.mul da db
    let g1 := reconstructG1 C (C.add g0 (C.mul a' b')) g0 g2 C.zero
    evalCubic C g0 g1 g2 C.zero x =
      C.mul (C.add a (C.mul da x)) (C.add b (C.mul db x)) := by
  intro da db g0 g2 g1
  have recover : g1 = C.add (C.mul a db) (C.mul da b) := by
    apply gruen_reconstructG1_unique
    dsimp only [g0, g2, da, db]
    rw [eval_lines, eval_lines, C.mul_zero, C.mul_zero, C.add_zero, C.add_zero,
        C.mul_one, C.mul_one, ← C.add_assoc a, ← C.add_assoc b,
        C.add_right_neg, C.add_right_neg, C.zero_add, C.zero_add]
  rw [recover]
  exact eval_lines C a b da db x

private theorem mask_ne (salt : Hash256) (fs : List UInt64) :
    sealMask salt fs ≠ gf192Zero := by
  dsimp only [sealMask]
  split
  · exact fun h => (show (1 : UInt64) ≠ 0 by decide) (congrArg GF192Word.w0 h)
  · exact fun h => ‹¬_› (beq_iff_eq.mpr h)

private theorem seal_product (u v alpha e : GF192Word) :
    checkSeal u v (gf192MulExec u v) alpha (gf192MulExec alpha v) e
      (gf192AddExec (gf192MulExec e u) alpha) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨beq_iff_eq.mpr rfl, beq_iff_eq.mpr ?_⟩
  exact (gf192RingModel.right_distrib (gf192MulExec e u) alpha v).trans
    (congrArg (fun z => gf192AddExec z (gf192MulExec alpha v)) (gf192RingModel.mul_assoc e u v))

/-- The honest round passes for every instance and salt. No assumption on
the hash outputs or the success of the prover is required. -/
theorem sumcheckAndSealDynamic_valid (stmt : DynamicStatement) (root : Hash256)
    (a b : GF192Word) (salt : Hash256) :
    checkRound stmt root (sumcheckAndSealDynamic stmt root a b salt) = true := by
  let s := sumcheckAndSealDynamic stmt root a b salt
  let c := sampleChallenges stmt.digest root s
  let u := affineAt a stmt.endpoint c.x
  let v := affineAt b (first192 root) c.x
  have he : s.eval c.x = gf192MulExec u v :=
    eval_restored gf192RingModel a b stmt.endpoint (first192 root) c.x
  change checkRound stmt root s = true
  simp only [checkRound, checkRoundAt, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  refine ⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,mask_ne salt (openingPrefix stmt.digest root ++ s.round)⟩,
    rfl⟩,he⟩,?_⟩
  change checkSeal u v (s.eval c.x) s.alpha s.t c.e s.z = true
  rw [he]
  exact seal_product u v s.alpha c.e

/-! Each of the first three blocks contains 16 data coefficients. The remaining
five blocks are salt-derived. The two parity contractions are linear functionals
on each block. Commit their eight coefficients in every leaf *before* drawing r.
This lets the verifier check both functionals at the authenticated RS positions
and recover the two data contractions without receiving the entire codeword. -/

/-- RS projection weights are subfield scalars. Accumulate three wide products
per selected row, reducing each of the three lanes just once at the end. -/
@[expose] def parityLoop (parity : Nat) : List GF192Word → Nat →
    UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → GF192Word
  | [], _, a,b,c,d,e,f => GF192Wide.reduce ⟨a,b,c,d,e,f⟩
  | x::xs, i, a,b,c,d,e,f =>
    if i % 2 == parity then
      let s := UInt64.ofNat (i+1)
      let u := clmul64Fast s x.w0
      let v := clmul64Fast s x.w1
      let w := clmul64Fast s x.w2
      parityLoop parity xs (i+1) (a ^^^ u.1) (b ^^^ u.2) (c ^^^ v.1)
        (d ^^^ v.2) (e ^^^ w.1) (f ^^^ w.2)
    else parityLoop parity xs (i+1) a b c d e f

@[expose] def projectParity (row : List GF192Word) (parity : Nat) : GF192Word :=
  parityLoop parity row 0 0 0 0 0 0 0

private theorem parity_loop_eq (row : List GF192Word) (parity i : Nat) (a b c d e f : UInt64) :
    parityLoop parity row i a b c d e f =
      (row.zipIdx i).foldl (fun acc pair =>
        if pair.2 % 2 == parity then
          gf192AddExec acc (gf192MulExec pair.1 (rsPoint (pair.2 + 1)))
        else acc) (GF192Wide.reduce ⟨a,b,c,d,e,f⟩) := by
  induction row generalizing i a b c d e f with
  | nil => rfl
  | cons x xs ih =>
    rw [parityLoop, List.zipIdx_cons, List.foldl_cons]
    dsimp only
    split
    · have scale : gf192MulExec x (rsPoint (i+1)) = gf192ScaleGF64Exec (UInt64.ofNat (i+1)) x := by
        refine (gf192RingModel.mul_comm x (rsPoint (i+1))).trans ?_
        change gf192MulExec (rsPoint (i+1)) x = _
        apply gf192_eq_of_toSyntax
        rw [gf192MulExec_eq_syntax, gf192ScaleGF64Exec_eq_syntax]
        rfl
      rw [ih, scale]
      simp only [clmul64Fast_eq_clmul64, GF192Wide.reduce, reduce128_0x1b_xor, gf192AddExec,
        gf192ScaleGF64Exec, gf64MulExec]
    · exact ih _ _ _ _ _ _ _

theorem projectParity_eq (row : List GF192Word) (parity : Nat) :
    projectParity row parity = row.zipIdx.foldl (fun acc pair =>
      if pair.2 % 2 == parity then
        gf192AddExec acc (gf192MulExec pair.1 (rsPoint (pair.2 + 1)))
      else acc) gf192Zero :=
  parity_loop_eq row parity 0 0 0 0 0 0 0

@[expose] def parityWords (t : SoA3GF192) : List UInt64 :=
  [0,1].flatMap fun p =>
    (List.range 8).flatMap fun i =>
      word192 (projectParity ((List.range 16).map fun k => soa3Get t (16*i+k)) p)

@[expose] def rowHash (row : List GF192Word) (projections : List UInt64) :=
  hashTrace (row.flatMap word192 ++ projections)

@[expose] def whirPair (r : GF192Word) : Nat := 2 * (r.w0.toNat % 8)

@[expose] def sixteenthPower (r : GF192Word) :=
  let fourth := gf192SqExec (gf192SqExec r)
  gf192SqExec (gf192SqExec fourth)

/-- Internal commitment retained by the prover between the root and opening phases. -/
structure WhirCommitment where
  table : SoA3GF192
  projections : List UInt64
  row : Nat → List GF192Word
  tree : ExecMerkleTree256

@[expose] def commitWhir (cells : List UInt64) (salt : Hash256) : WhirCommitment :=
  let t := paddedTable cells salt
  let projections := parityWords t
  let columns := Array.ofFn (whirColumn t)
  let row := fun i => columns.toList.map fun col => soa3Get col i
  let leaves := Array.ofFn fun i : Fin 16 => rowHash (row i.val) projections
  ⟨t, projections, row, buildMerkleTree256 leaves⟩

@[expose] def gentleWhirOpeningShippedWithSalt (cells : List UInt64)
    (salt stmt : Hash256) : Opening × List UInt64 :=
  let ⟨table, projections, row, tree⟩ := commitWhir cells salt
  let root := tree.root
  let r := challenge192 (hashWords stmt ++ hashWords root)
  let j := whirPair r
  let mp := packMultiproof256 tree #[j,j+1]
  let symbols := (row j ++ row (j+1)).flatMap word192
  let aux := mp.auxHashes.toList.flatMap hashWords
  let value := whirHorner r (rsCoefficients table)
  let shape := soa3Size table == 128
  let folded := foldFour whirPlanStep table r
  let words := [UInt64.ofNat j] ++ symbols ++ aux ++
    (rsCoefficients folded).flatMap word192 ++ word192 value
  let valid := whirPlan.padNullityOk && shape &&
    soa3Size folded == 8 && mp.auxHashes.size == 3
  (⟨root, words, [.absorbWords (hashWords root), .squeezeChallenge 4], valid, none⟩, projections)
where
  whirPlanStep := Aurora.Proof.FoldCore.InterleavedCodeSchedule.gentleWhir.kStep

/-- Read groups of three words in order. Incomplete groups retain the
zero default. The reverse accumulator uses one cons per output symbol. -/
@[expose] def readSymbolLoop : Nat → List UInt64 → List GF192Word → List GF192Word
  | 0, _, rev => rev.reverse
  | n+1, ws, rev =>
    readSymbolLoop n (ws.drop 3) (((readGF192At ws 0).getD gf192Zero) :: rev)

/-- Start at a single word offset and consume the slice in one pass. -/
@[expose] def readSymbols (ws : List UInt64) (start count : Nat) : List GF192Word :=
  readSymbolLoop count (ws.drop start) []

theorem readSymbols_eq (ws : List UInt64) (start count : Nat) :
    readSymbols ws start count =
      (List.range count).map fun i => (readGF192At ws (start+3*i)).getD gf192Zero := by
  suffices ∀ rev : List GF192Word, readSymbolLoop count (ws.drop start) rev =
      rev.reverse ++ ((List.range count).map fun i =>
        (readGF192At ws (start + 3*i)).getD gf192Zero) from this []
  induction count generalizing start with
  | zero =>
    intro rev
    rw [readSymbolLoop, List.range_zero, List.map_nil, List.append_nil]
  | succ n ih =>
    intro rev
    rw [readSymbolLoop, List.drop_drop, ih, List.reverse_cons, List.append_assoc,
      List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero, Nat.add_zero]
    have head : readGF192At (ws.drop start) 0 = readGF192At ws start := by
      rw [readGF192At, List.drop_zero]; rfl
    rw [head]
    have shift (i : Nat) : start + 3*i.succ = start + 3 + 3*i := by
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_right_comm]
    simp only [Function.comp_def, shift, Nat.add_zero, List.cons_append, List.nil_append]

structure WhirQuery where
  left : List GF192Word
  right : List GF192Word
  aux : Array Hash256
  folded : List GF192Word
  value : GF192Word

@[expose] def queryOf (op : List UInt64) : WhirQuery :=
  ⟨readSymbols op 1 16, readSymbols op 49 16,
   Array.ofFn (fun i : Fin 3 => (readHash256At op (97+4*i.val)).getD zeroHash256),
   readSymbols op 109 8, (readGF192At op 133).getD gf192Zero⟩

@[expose] def WhirQuery.leaves (q : WhirQuery) (ps : List UInt64) :=
  #[rowHash q.left ps, rowHash q.right ps]

@[expose] def WhirQuery.mp (q : WhirQuery) (r : GF192Word) : SteinerMultiproof256 :=
  ⟨4, #[whirPair r, whirPair r + 1], q.aux⟩

@[expose] def WhirQuery.parityOk (q : WhirQuery) (r a : GF192Word)
    (ps : List UInt64) (p : Nat) : Bool :=
  let cs := readSymbols ps (24*p) 8
  (cs.take 3).foldl gf192AddExec gf192Zero == a &&
    projectParity q.left p == rsEval cs (UInt64.ofNat (whirPair r)) &&
    projectParity q.right p == rsEval cs (UInt64.ofNat (whirPair r + 1))

@[expose] def checkWhir (root : Hash256) (r a b : GF192Word) (op ps : List UInt64) : Bool :=
  let q := queryOf op
  op.length == 136 && ps.length == 48 && op.head? == some (UInt64.ofNat (whirPair r)) &&
    q.parityOk r a ps 0 && q.parityOk r b ps 1 &&
    whirHorner r q.left == rsEval q.folded (UInt64.ofNat (whirPair r)) &&
    whirHorner r q.right == rsEval q.folded (UInt64.ofNat (whirPair r + 1)) &&
    q.value == whirHorner (sixteenthPower r) q.folded &&
    verifySteinerMultiproof256 keccakCompress256 root (q.leaves ps) (q.mp r)

/-- Equations on the actual symbols, query positions, auxiliary hashes and
terminal polynomial taken from the wire. -/
@[expose] def WhirEvidence (root : Hash256) (r a b : GF192Word) (op ps : List UInt64) : Prop :=
  let q := queryOf op
  op.length = 136 ∧ ps.length = 48 ∧ op.head? = some (UInt64.ofNat (whirPair r)) ∧
    q.parityOk r a ps 0 = true ∧ q.parityOk r b ps 1 = true ∧
    horner gf192RingModel r q.left = rsEval q.folded (UInt64.ofNat (whirPair r)) ∧
    horner gf192RingModel r q.right = rsEval q.folded (UInt64.ofNat (whirPair r + 1)) ∧
    q.value = horner gf192RingModel (sixteenthPower r) q.folded ∧
    verifySteinerMultiproof256 keccakCompress256 root (q.leaves ps) (q.mp r) = true

theorem checkWhir_extracts (root : Hash256) (r a b : GF192Word) (op ps : List UInt64)
    (ok : checkWhir root r a b op ps = true) : WhirEvidence root r a b op ps := by
  simpa only [checkWhir, whirHorner, WhirEvidence, Bool.and_eq_true, beq_iff_eq, and_assoc] using ok

namespace Payload

@[expose] def checkOpeningAt (p : Payload) (r : GF192Word) : Bool :=
  checkWhir p.root r p.msg.a p.msg.b p.op p.projections

@[expose] def checkOpening (p : Payload) (stmt : DynamicStatement) : Bool :=
  p.checkOpeningAt (p.challenges stmt).r

@[expose] def subfield (a : GF192Word) := a.w1 == 0 && a.w2 == 0

@[expose] def validAt (p : Payload) (stmt : DynamicStatement) (c : Challenges) : Bool :=
  p.msg.claim == stmt.expectedClaim &&
    subfield p.msg.a && subfield p.msg.b &&
    checkRoundAt stmt p.root p.msg c && p.checkOpeningAt c.r

@[expose] def valid (p : Payload) (stmt : DynamicStatement) : Bool :=
  p.validAt stmt (p.challenges stmt)

/-- Every contraction and line point is checked against the transcript
challenges derived from the supplied bytes. -/
@[expose] def Evidence (p : Payload) (stmt : DynamicStatement) : Prop :=
  let c := p.challenges stmt
  let s := p.msg
  let u := affineAt s.a stmt.endpoint c.x
  let v := affineAt s.b (first192 p.root) c.x
  s.claim = stmt.expectedClaim ∧
  (s.a.w1 = 0 ∧ s.a.w2 = 0) ∧ (s.b.w1 = 0 ∧ s.b.w2 = 0) ∧
  contractionClaim stmt p.root s.a s.b = stmt.expectedClaim ∧
  s.g0 = gf192MulExec s.a s.b ∧
  s.g2 = gf192MulExec (gf192AddExec s.a stmt.endpoint) (gf192AddExec s.b (first192 p.root)) ∧
  s.g3 = gf192Zero ∧ s.alpha ≠ gf192Zero ∧ s.t = gf192MulExec s.alpha v ∧
  s.eval c.x = gf192MulExec u v ∧
  checkSeal u v (s.eval c.x) s.alpha s.t c.e s.z = true ∧
  sealCLinePointCheck gf192RingModel u v (s.eval c.x) s.alpha s.t c.e ∧
  WhirEvidence p.root c.r s.a s.b p.op p.projections

theorem evidence (p : Payload) (stmt : DynamicStatement) (ok : p.valid stmt = true) :
    p.Evidence stmt := by
  simp only [valid, validAt, subfield, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨claim,ha⟩,hb⟩,round⟩,opening⟩ := ok
  simp only [checkRoundAt, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at round
  obtain ⟨⟨⟨⟨⟨⟨⟨hc,h0⟩,h2⟩,h3⟩,hn⟩,ht⟩,he⟩,hz⟩ := round
  exact ⟨claim,ha,hb,hc.symm.trans claim,h0,h2,h3,hn,ht,he,hz,
    checkSeal_sound _ _ _ _ _ _ _ hz,checkWhir_extracts _ _ _ _ _ _ opening⟩

end Payload

/-- Only the public statement and untrusted bytes enter the receiver. Check the
cap before decoding, including on malformed streams. -/
@[expose] def readPublic (stmt : DynamicStatement) (raw : ByteArray) : Option Payload :=
  if raw.size < aproofMaxBytes then
    match decodeAprof raw with
    | none => none
    | some b =>
      if b.statementDigest == wireField (hashWords stmt.digest) then Payload.read stmt.digest b
      else none
  else none

@[expose] def verifyWitnessFree (stmt : DynamicStatement) (raw : ByteArray) : Bool :=
  match readPublic stmt raw with
  | none => false
  | some p => p.valid stmt

theorem readPublic_sound (stmt : DynamicStatement) (raw : ByteArray) (p : Payload)
    (hd : readPublic stmt raw = some p) :
    raw.size < aproofMaxBytes ∧ ∃ b, decodeAprof raw = some b ∧
      b.statementDigest = wireField (hashWords stmt.digest) ∧ Payload.read stmt.digest b = some p := by
  unfold readPublic at hd
  split at hd
  · rename_i lt
    cases hb : decodeAprof raw with
    | none => rw [hb] at hd; contradiction
    | some b =>
      rw [hb] at hd
      dsimp only at hd
      split at hd
      · rename_i h
        exact ⟨lt,b,rfl,beq_iff_eq.mp h,hd⟩
      · contradiction
  · contradiction

/-- Exact wire-level criterion in both directions. In particular, a parse
failure cannot be accepted, even when no syntactic frame exists. -/
theorem verifyWitnessFree.iff (stmt : DynamicStatement) (raw : ByteArray) :
    verifyWitnessFree stmt raw = true ↔
    raw.size < aproofMaxBytes ∧ ∃ b p, decodeAprof raw = some b ∧
      b.statementDigest = wireField (hashWords stmt.digest) ∧
      Payload.read stmt.digest b = some p ∧ p.valid stmt = true := by
  constructor
  · intro ok
    unfold verifyWitnessFree at ok
    cases hp : readPublic stmt raw with
    | none => rw [hp] at ok; contradiction
    | some p =>
      rw [hp] at ok
      obtain ⟨lt,b,hb,st,parsed⟩ := readPublic_sound stmt raw p hp
      exact ⟨lt,b,p,hb,st,parsed,ok⟩
  · rintro ⟨lt,b,p,hb,st,parsed,h⟩
    simp only [verifyWitnessFree, readPublic, lt, ↓reduceIte, hb, st, beq_self_eq_true, parsed, h]

theorem verifyWitnessFree.reject_empty (stmt : DynamicStatement) :
    verifyWitnessFree stmt ByteArray.empty = false := by rfl

theorem verifyWitnessFree_extracts_opening (stmt : DynamicStatement) (raw : ByteArray)
    (ok : verifyWitnessFree stmt raw = true) :
    raw.size < aproofMaxBytes ∧ ∃ b p, decodeAprof raw = some b ∧
      b.statementDigest = wireField (hashWords stmt.digest) ∧
      Payload.read stmt.digest b = some p ∧ p.Evidence stmt := by
  obtain ⟨lt,b,p,hb,st,parsed,h⟩ := (verifyWitnessFree.iff stmt raw).mp ok
  exact ⟨lt,b,p,hb,st,parsed,p.evidence stmt h⟩

/-- The challenge positions are fixed by the public relation, its exact
input sequence and expected claim, together with the received root. The
three hashes read from the opening supply the authentication siblings. -/
theorem verifyWitnessFree_authenticates (stmt : DynamicStatement) (raw : ByteArray)
    (ok : verifyWitnessFree stmt raw = true) :
    ∃ p, readPublic stmt raw = some p ∧
      let digest := hashTrace (0x41555244594E5354 :: stmt.relationId ::
        UInt64.ofNat stmt.pubWords.length :: (stmt.pubWords ++ word192 stmt.expectedClaim))
      let r := challenge192 (hashWords digest ++ hashWords p.root)
      let j := whirPair r
      let q := queryOf p.op
      p.op.head? = some (UInt64.ofNat j) ∧
      verifySteinerMultiproof256 keccakCompress256 p.root (q.leaves p.projections)
        ⟨4, #[j,j+1], q.aux⟩ = true := by
  unfold verifyWitnessFree at ok
  cases h : readPublic stmt raw with
  | none => rw [h] at ok; contradiction
  | some p =>
    rw [h] at ok
    have good : p.valid stmt = true := ok
    have opening := checkWhir_extracts p.root (p.challenges stmt).r p.msg.a p.msg.b
      p.op p.projections (Bool.and_eq_true_iff.mp good).2
    obtain ⟨_, _, head, _, _, _, _, _, path⟩ := opening
    exact ⟨p, rfl, head, path⟩

@[expose] def commitRoot (wit : DynamicWitness) :=
  (commitWhir wit.privCells wit.hidingSalt).tree.root

/-- Optional prover-side statement construction. Verification always requires
a separate public statement, including the expected claim. -/
@[expose] def deriveStatement (template : DynamicStatement) (wit : DynamicWitness)
    : Option DynamicStatement :=
  if wit.privCells.length ≤ whirPlan.dataRows then
    let claim := contractionClaim template (commitRoot wit)
      (traceBucket wit.privCells 0) (traceBucket wit.privCells 1)
    some {template with expectedClaim := claim}
  else none

@[expose] def openDynamic (stmt : DynamicStatement) (wit : DynamicWitness) :=
  gentleWhirOpeningShippedWithSalt wit.privCells wit.hidingSalt stmt.digest

/-- The sampled rows, projections and terminal evaluations all come from
one committed table. The prover does not supply a separate row oracle. -/
theorem openDynamic_origin (stmt : DynamicStatement) (wit : DynamicWitness) :
    let c := commitWhir wit.privCells wit.hidingSalt
    let output := openDynamic stmt wit
    let r := challenge192 (hashWords stmt.digest ++ hashWords c.tree.root)
    let j := whirPair r
    let aux := packMultiproof256 c.tree #[j, j+1]
    let folded := foldFour Aurora.Proof.FoldCore.InterleavedCodeSchedule.gentleWhir.kStep c.table r
    output.1.root = c.tree.root ∧ output.2 = c.projections ∧
      output.1.words = [UInt64.ofNat j] ++ (c.row j ++ c.row (j+1)).flatMap word192 ++
        aux.auxHashes.toList.flatMap hashWords ++ (rsCoefficients folded).flatMap word192 ++
        word192 (whirHorner r (rsCoefficients c.table)) := by
  rw [openDynamic, gentleWhirOpeningShippedWithSalt]
  generalize commitWhir wit.privCells wit.hidingSalt = c
  cases c
  exact ⟨rfl,rfl,rfl⟩

theorem openDynamic_committed (stmt : DynamicStatement) (wit : DynamicWitness) :
    (openDynamic stmt wit).1.root = commitRoot wit :=
  (openDynamic_origin stmt wit).1

@[expose] def prepare (stmt : DynamicStatement) (wit : DynamicWitness)
    (o : Opening × List UInt64) : Payload :=
  let msg := sumcheckAndSealDynamic stmt o.1.root
    (traceBucket wit.privCells 0) (traceBucket wit.privCells 1) wit.hidingSalt
  ⟨o.1.root,msg,o.1.words,o.2⟩

/-- Reject inadmissible rows, a wrong expected claim, a failed backend opening
or any lossy serialization. The prover never calls the byte receiver. -/
@[expose] def proveDynamic (stmt : DynamicStatement) (wit : DynamicWitness)
    : Option AprofBundle :=
  if wit.privCells.length ≤ whirPlan.dataRows then
    let o := openDynamic stmt wit
    let p := prepare stmt wit o
    if ValidDynamicOpening stmt wit o.1.root && o.1.valid &&
       decide (p.op.length ≤ 512) && decide ((p.tail stmt.digest).length ≤ 512) &&
       p.checkOpening stmt then some (p.bundle stmt.digest) else none
  else none

theorem verify_bundle_iff (stmt : DynamicStatement) (p : Payload)
    (hop : p.op.length ≤ 512) (ht : (p.tail stmt.digest).length ≤ 512) :
    verifyWitnessFree stmt (encodeAprof (p.bundle stmt.digest)) = p.valid stmt := by
  have st : (p.bundle stmt.digest).statementDigest = wireField (hashWords stmt.digest) := rfl
  simp only [verifyWitnessFree, readPublic, encodeAprof_size, ↓reduceIte, decodeAprof_encodeAprof,
    st, beq_self_eq_true, Payload.read_bundle p stmt.digest hop ht]

private theorem bucket_ok (xs : List UInt64) (k : Nat) :
    Payload.subfield (traceBucket xs k) = true := by
  simp only [Payload.subfield, Bool.and_eq_true, beq_iff_eq]
  exact traceBucket_subfield xs k

theorem honest_payload (stmt : DynamicStatement) (wit : DynamicWitness)
    (o : Opening × List UInt64) (h : ValidDynamicOpening stmt wit o.1.root = true)
    (ho : (prepare stmt wit o).checkOpening stmt = true) :
    (prepare stmt wit o).valid stmt = true := by
  have claim := (Bool.and_eq_true_iff.mp h).2
  simp only [Payload.valid, Payload.validAt, Bool.and_eq_true]
  exact ⟨⟨⟨⟨claim,bucket_ok _ 0⟩,bucket_ok _ 1⟩,
    sumcheckAndSealDynamic_valid stmt o.1.root _ _ wit.hidingSalt⟩,ho⟩

/-- Success binds the actual input witness, the commitment and the
public claim. The codec lemma transfers the field equations to the bytes. -/
theorem proveDynamic_sound (stmt : DynamicStatement) (wit : DynamicWitness)
    (b : AprofBundle) (h : proveDynamic stmt wit = some b) :
    ValidDynamicOpening stmt wit (commitRoot wit) = true ∧
    b.statementDigest = wireField (hashWords stmt.digest) ∧
    b.commitmentRoot = wireField (hashWords (commitRoot wit)) ∧
    verifyWitnessFree stmt (encodeAprof b) = true := by
  unfold proveDynamic at h
  split at h
  · dsimp only at h
    split at h
    · rename_i ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨⟨⟨⟨rel,_⟩,op⟩,tail⟩,opening⟩ := ht
      cases h
      rw [← openDynamic_committed stmt wit]
      exact ⟨rel,rfl,rfl,(verify_bundle_iff stmt _ op tail).trans
        (honest_payload stmt wit _ rel opening)⟩
    · contradiction
  · contradiction

/-- No injectivity assumption on the cryptographic hash. Changing the claim
is rejected even in the case of equal digests. -/
theorem statement_binding (s t : DynamicStatement) (raw : ByteArray)
    (hs : verifyWitnessFree s raw = true) (ht : verifyWitnessFree t raw = true) :
    s.digest = t.digest ∧ s.expectedClaim = t.expectedClaim := by
  obtain ⟨_,b,p,hd,hb,hp,ev⟩ := verifyWitnessFree_extracts_opening s raw hs
  obtain ⟨_,b',q,hd',hb',hq,ev'⟩ := verifyWitnessFree_extracts_opening t raw ht
  have eb := Option.some.inj (hd'.symm.trans hd)
  subst b'
  have he := wireField_hashWords_inj (hb.symm.trans hb')
  rw [← he] at hq
  have eq := Option.some.inj (hq.symm.trans hp)
  subst q
  exact ⟨he,ev.1.symm.trans ev'.1⟩

theorem reject_statement_change (s t : DynamicStatement) (raw : ByteArray)
    (hs : verifyWitnessFree s raw = true)
    (changed : s.digest ≠ t.digest ∨ s.expectedClaim ≠ t.expectedClaim) :
    verifyWitnessFree t raw = false := by
  cases ht : verifyWitnessFree t raw with
  | false => rfl
  | true =>
    have eq := statement_binding s t raw hs ht
    exact False.elim (changed.elim (fun h => h eq.1) (fun h => h eq.2))

end Aurora.Exec.WitnessFree

end
