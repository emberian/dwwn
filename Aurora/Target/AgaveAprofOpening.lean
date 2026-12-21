module

public import Aurora.Exec.Workloads
public import Aurora.Exec.LazyDotAndClmul4
public import Aurora.Exec.AdditiveTaylor

/-!
# Fixed demonstration opening for the Solana vault packet

One 16-leaf opening and a one-round product check over the parity
contractions of a short cell list. `Aurora.Target.AgaveAprofProtocol` frames
them as the vault's on-chain packet. Nothing else consumes this module.
-/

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

structure Opening where
  root : Hash256
  words : List UInt64
  shell : List ShellOp
  valid : Bool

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

/-- Even and odd palette contractions of the trace cells. -/
@[expose] def traceBucket (cells : List UInt64) (parity : Nat) : GF192Word :=
  let rows := cells.zipIdx
  svoContractBuckets gf192RingModel (fun i => rsPoint (i+1))
      ((rows.filter (fun x => x.2 % 2 == parity)).map fun x => (x.2%16, ⟨x.1,0,0⟩)) 16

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

end Aurora.Exec

end
