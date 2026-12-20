module

public import Aurora.Exec.WhirStages384
public import Aurora.Exec.WhirSampling384
import all Aurora.Exec.WhirSampling384
public import Aurora.Proof.MoeFold

/-!
# Variable-size evaluation openings

The two profiles share the same additive RS recursion. Lift commits eight
interleaved rows at once. Its commitment binds the eight DEEP evaluations.
The online prover sends the eight row evaluations before drawing independent
row coefficients. The opening authenticates all eight rows in the original
tree, so no online commitment to their linear combination is necessary.

The query budget accounts for the sampling term. The algebraic reduction
separates transcript events from pointed collisions. No proximity or random
oracle assumption is inferred from an executable acceptance test.
-/
set_option maxRecDepth 4096
public section

namespace Aurora.Exec
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.KeccakDuplexMerkle
open Scaled (W Tab Weights limbs weighted weighted_one total mle mle_weighted dot slices atRow
  materialize materialize_eq mle_slices fits fits_iff deepPoint deepPoint_length width remain grow)
open Scaled384 (Stage Oracle commit proveScheduled verifyScheduled stageCount)
open CircuitFS (sample words)
open Aurora.Proof.Soundcalc
open Aurora.Proof.FoldCore (InterleavedCodeSchedule)

/-- At rate 1/4 allocate one stratum per query, taking all rows on small
domains. A power of two avoids uneven strata on the default path. -/
@[expose] def defaultQueries128b : Nat := 256

/-- Union budget for up to five full-size stages at the worst initial UDR
factor. Smaller domains are read exhaustively. This is a sampling budget
conditional on the agreement bound, separate from FS and decoding losses. -/
theorem defaultQueries128b_budget :
    128 ≤ secBits ((ExactRat.mkPos 5 1).mul
      ((udrQueryFactor 4 (by decide)).pow defaultQueries128b)) := by decide


namespace Scaled384

/-- Count successful independent residue tuples without enumerating the
Cartesian product. Each leaf covers exactly one contiguous stratum. -/
@[expose] def hitTuples (block : Nat) (agree : Nat → Bool) : Nat → Nat → Nat
  | 0, off => ((List.range' off block).filter agree).length
  | k+1, off => hitTuples block agree k off * hitTuples block agree k (off + 2^k * block)

private theorem geometric (k block off : Nat) (agree : Nat → Bool) :
    (2^k)^(2^k) * hitTuples block agree k off ≤
    ((List.range' off (2^k*block)).filter agree).length^(2^k) := by
  induction k generalizing off with
  | zero => simp only [hitTuples, Nat.pow_zero, Nat.pow_one, Nat.one_mul, Nat.le_refl]
  | succ k ih =>
    let d := 2^k
    let a := ((List.range' off (d*block)).filter agree).length
    let b := ((List.range' (off+d*block) (d*block)).filter agree).length
    have h := Nat.mul_le_mul (ih off) (ih (off+d*block))
    rw [Nat.mul_mul_mul_comm, ← Nat.mul_pow a b] at h
    have hs := Nat.pow_le_pow_left (pair_bound a b) d
    rw [Nat.mul_pow, ← Nat.pow_mul] at hs
    have hb := Nat.le_trans (Nat.mul_le_mul_left (4^d) h) hs
    rw [← Nat.mul_assoc, ← Nat.mul_pow, ← Nat.mul_pow] at hb
    have eq : 4 * (d*d) = (2*d)^2 := by rw [Nat.mul_pow,Nat.pow_two d]
    rw [eq, ← Nat.pow_mul] at hb
    rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, hitTuples, show 2*2^k*block = 2^k*block + 2^k*block by rw [Nat.mul_assoc,Nat.two_mul],
      split_at, List.filter_append, List.length_append]
    exact hb

/-- Under the UDR agreement hypothesis this bounds the exact product of
per-stratum hit counts. No assumption of equal agreement in each stratum.
The bound is for independent uniform residues, before any FS loss. -/
theorem default_query_charge (block : Nat) (pos : 0 < block) (agree : Nat → Bool)
    (small : ((List.range (defaultQueries128b*block)).filter agree).length * 8 ≤
      5 * (defaultQueries128b*block)) :
    (ExactRat.mkPos (hitTuples block agree 8 0) (block^defaultQueries128b)
      (Nat.pow_pos pos)).le ((udrQueryFactor 4 (by decide)).pow defaultQueries128b) := by
  rw [List.range_eq_range'] at small
  have b := Nat.pow_le_pow_left small defaultQueries128b
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_left_comm (5^defaultQueries128b)] at b
  change hitTuples block agree 8 0 * 8^defaultQueries128b ≤
    5^defaultQueries128b * block^defaultQueries128b
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0 < defaultQueries128b by decide) :
    0 < defaultQueries128b^defaultQueries128b)
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (geometric 8 block 0 agree)) b

/-- Link the numerical budget to the selector used by both verifiers.
A full opening has no sampling loss. Otherwise the block width divides
the 64-bit word space, so projection of uniform words adds no bias. -/
theorem default_stage_charge (n rate : Nat) (s root : Digest384) (ood : W)
    (cap : n + rate ≤ 64) :
    let size := 2^(n+rate)
    let qs := indices n rate (stageCount n rate defaultQueries128b) s root ood
    qs = List.range size ∨
    ∃ (block : Nat) (pos : 0 < block), defaultQueries128b * block = size ∧ block ∣ 2^64 ∧
      qs = (List.range defaultQueries128b).map (pick block (queryWord (querySeed s root ood))) ∧
      ∀ agree : Nat → Bool, ((List.range size).filter agree).length * 8 ≤ 5 * size →
        (ExactRat.mkPos (hitTuples block agree 8 0) (block^defaultQueries128b)
          (Nat.pow_pos pos)).le ((udrQueryFactor 4 (by decide)).pow defaultQueries128b) := by
  intro size qs
  rcases Nat.le_total size defaultQueries128b with full | enough
  · exact .inl (indices_full full s root ood)
  · let block := size / defaultQueries128b
    have div : defaultQueries128b ∣ size := Nat.pow_dvd_pow 2
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        (show 2^8 ≤ 2^(n+rate) from enough))
    have hx : defaultQueries128b * block = size := Nat.mul_div_cancel' div
    have pos : 0 < block := Nat.div_pos enough (by decide)
    refine .inr ⟨block,pos,hx,Nat.dvd_trans ?_ (Nat.pow_dvd_pow 2 cap),?_,?_⟩
    · change block ∣ size
      rw [← hx]
      exact Nat.dvd_mul_left _ _
    · unfold qs
      rw [stageCount, Nat.min_eq_left enough, indices, selectRow,
        ite_eq_left (show defaultQueries128b = 2^defaultQueries128b.log2 by decide)]
    · intro agree h
      exact default_query_charge block pos agree (by rw [hx]; exact h)

end Scaled384

structure ScalableWhirProof where
  root : Digest384
  value : W
  stages : List Stage
  deriving Inhabited

structure GentleOffline where
  table : SoA3GF192
  source : Oracle

@[expose] def commitGentleWhirScaled (m : Nat) (table : SoA3GF192) : GentleOffline :=
  ⟨table, commit m 2 [soa3Get table]⟩

@[expose] def GentleOffline.root (p : GentleOffline) := p.source.tree.root

namespace Scaled

@[expose] def statement (m q mode : Nat) (root : Digest384) (pt : List W) (v : W) : Digest384 :=
  CircuitFS.step root 0x57484952 ([UInt64.ofNat m, UInt64.ofNat mode, UInt64.ofNat q] ++
    (v :: pt).flatMap limbs)

@[expose] def valid (m q : Nat) (pt : Array W) : Bool :=
  10 ≤ m && m ≤ 18 && 0 < q && q ≤ 65536 && pt.size == m

theorem valid_iff (m q : Nat) (pt : Array W) :
    valid m q pt = true ↔ 10 ≤ m ∧ m ≤ 18 ∧ 0 < q ∧ q ≤ 65536 ∧ pt.size = m := by
  simp [valid, and_assoc]

theorem valid_eq {m q : Nat} {pt : Array W} (lo : 10 ≤ m) (hi : m ≤ 18)
    (hq : 0 < q) (cap : q ≤ 65536) (hp : pt.size = m) : valid m q pt = true := by
  simp [valid, lo, hi, hq, cap, hp]

private theorem total_single (xs : List W) (f : Tab) :
    total [(gf192One,xs)] f = mle xs f :=
  (gf192RingModel.add_zero _).trans (gf192RingModel.one_mul _)

end Scaled

open Scaled (statement valid valid_iff valid_eq total_single)

/-- Reuse the initial commitment between evaluations of a fixed table.
The table interface uses soa3Get. Only the first 2^m positions participate
and missing limbs read as zero. The benchmark supplies exact-size lanes. -/
@[expose] def proveGentleWhirOnline (m q : Nat) (p : GentleOffline)
    (evalPt : Array W) : ScalableWhirProof :=
  let f := soa3Get p.table
  let v := mle evalPt.toList f
  let s := statement m q 1 p.root evalPt.toList v
  ⟨p.root, v, proveScheduled stageCount m m 2 q s [(gf192One,evalPt.toList)] v [gf192One] p.source f⟩

theorem online_statement (m q : Nat) (p : GentleOffline) (pt : Array W) :
    let proof := proveGentleWhirOnline m q p pt
    proof.value = mle pt.toList (soa3Get p.table) ∧ proof.root = p.source.tree.root :=
  ⟨rfl, rfl⟩

@[expose] def proveGentleWhirScaled (m qQueries : Nat) (table : SoA3GF192)
    (evalPt : Array GF192Word) : ScalableWhirProof :=
  proveGentleWhirOnline m qQueries (commitGentleWhirScaled m table) evalPt

@[expose] def verifyGentleWhirScaled (m qQueries : Nat) (root : Digest384)
    (evalPt : Array GF192Word) (claimedVal : GF192Word) (proof : ScalableWhirProof) : Bool :=
  valid m qQueries evalPt && proof.root == root && proof.value == claimedVal &&
    verifyScheduled stageCount m m 2 qQueries (statement m qQueries 1 root evalPt.toList claimedVal)
      [(gf192One,evalPt.toList)] claimedVal [gf192One] root proof.stages

namespace Scaled384

@[expose] def frontier : List Stage → Nat
  | [] => 0
  | a :: rest => a.opening.path.auxHashes.size + frontier rest

@[expose] def pathBudget : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, m, rate =>
    remain m + rate + if remain m = 0 then 0 else pathBudget fuel (remain m) (grow rate)

private theorem frontier_le (fuel m rate q : Nat) (s : Digest384) (ws : Weights) (v : W)
    (cs : List W) (root : Digest384) (stages : List Stage)
    (ok : verifyScheduled stageCount fuel m rate q s ws v cs root stages = true) :
    frontier stages ≤ pathBudget fuel m rate * q := by
  induction fuel generalizing m rate s ws v cs root stages with
  | zero => cases ok
  | succ fuel ih =>
    cases stages with
    | nil => cases ok
    | cons a rest =>
      rw [verifyScheduled] at ok
      cases he : replaySC (width m) s ws v a.messages with
      | none => rw [he] at ok; cases ok
      | some out =>
        obtain ⟨s', w, x, rs⟩ := out
        rw [he] at ok
        obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
        have bound := Steiner384.accepted_aux_bound _ _ _ _ _ (Bool.and_eq_true_iff.mp ha).2
        simp only [List.size_toArray, indices_length] at bound
        have le := stageCount_le (remain m) rate q
        rw [frontier,pathBudget, Nat.add_mul]
        refine Nat.add_le_add (Nat.le_trans bound (Nat.mul_le_mul_left _ le)) ?_
        by_cases e : remain m = 0
        · simp only [e, ↓reduceIte, Bool.and_eq_true, List.isEmpty_iff] at hb
          rw [hb.1]
          exact Nat.zero_le _
        · simp only [e, ↓reduceIte] at hb ⊢
          exact ih _ _ _ _ _ _ _ _ hb

end Scaled384

theorem gentle_frontier (m q : Nat) (root : Digest384) (pt : Array W) (v : W)
    (p : ScalableWhirProof) (ok : verifyGentleWhirScaled m q root pt v p = true) :
    Scaled384.frontier p.stages ≤ 3*m*q := by
  simp only [verifyGentleWhirScaled, Bool.and_eq_true, valid_iff] at ok
  have hb : ∀ i : Fin 19, Scaled384.pathBudget i.val i.val 2 ≤ 3*i.val := by decide
  exact Nat.le_trans (Scaled384.frontier_le _ _ _ _ _ _ _ _ _ _ ok.2)
    (Nat.mul_le_mul_right q (hb ⟨m,Nat.lt_succ_of_le ok.1.1.1.2.1⟩))

/-- The public value is the independent multilinear extension at the given
point. No agreement test or successful opening is assumed. -/
theorem verifyGentleWhirScaled_complete (m q : Nat) (t : SoA3GF192) (pt : Array W)
    (lo : 10 ≤ m) (hi : m ≤ 18) (hq : 0 < q) (cap : q ≤ 65536) (hp : pt.size = m) :
    verifyGentleWhirScaled m q (commitGentleWhirScaled m t).root pt
      (mle pt.toList (soa3Get t)) (proveGentleWhirScaled m q t pt) = true := by
  let s := statement m q 1 (commitGentleWhirScaled m t).root pt.toList (mle pt.toList (soa3Get t))
  have h := Scaled384.steps_complete_any m m 2 q s [(gf192One,pt.toList)] [gf192One] [soa3Get t]
    (by omega) (Nat.le_refl _) rfl (by simp [hp]) (by omega) hq
  dsimp only at h
  rw [weighted_one, total_single] at h
  simp only [verifyGentleWhirScaled, proveGentleWhirScaled, proveGentleWhirOnline,
    valid_eq lo hi hq cap hp, commitGentleWhirScaled, beq_self_eq_true, Bool.true_and]
  exact h

structure LiftOffline8 where
  rows : List Tab
  source : Oracle
  deep : List W

structure LiftWhirProof where
  treeRoot : Digest384
  deep : List W
  values : List W
  value : W
  stages : List Stage
  deriving Inhabited

namespace Scaled

@[expose] def liftDeep (n : Nat) (root : Digest384) :=
  deepPoint n (Scaled384.outside (CircuitFS.step root 0x44454550 [UInt64.ofNat n]))

@[expose] def liftRoot (root : Digest384) (deep : List W) : Digest384 :=
  CircuitFS.step root 0x4c494654 (8 :: deep.flatMap limbs)

structure Reduction where
  seed : Digest384
  cs : List W
  gamma : W

@[expose] def reduceLift (m q : Nat) (pt : List W) (root : Digest384) (vs : List W) (v : W) :
    Reduction :=
  let s := CircuitFS.step (statement m q 8 root pt v) 0x4556414c (vs.flatMap limbs)
  ⟨CircuitFS.step s 0x5343 [],
    (List.range InterleavedCodeSchedule.liftWhir.m0).map (fun j => CircuitFS.sample (CircuitFS.step s 0x524f57 [UInt64.ofNat j])),
    CircuitFS.sample (CircuitFS.step s 0x47414d [])⟩

@[expose] def Reduction.weights (r : Reduction) (pt d : List W) : Weights :=
  [(gf192One,pt),(r.gamma,d)]

@[expose] def Reduction.claim (r : Reduction) (vs ds : List W) : W :=
  gf192AddExec (dot r.cs vs) (gf192MulExec r.gamma (dot r.cs ds))

theorem reduction_eq (r : Reduction) (pt d : List W) (fs : List Tab) :
    total (r.weights pt d) (weighted r.cs fs) =
      r.claim (fs.map (mle pt)) (fs.map (mle d)) := by
  simp only [Reduction.weights, total, mle_weighted, Reduction.claim]
  let C := gf192RingModel
  exact congr (congrArg C.add (C.one_mul _)) (C.add_zero _)

open Aurora.Proof.MoeFold

private theorem dot_ofFn {m : Nat} (a b : Fin m → W) :
    dot (List.ofFn a) (List.ofFn b) = innerVec gf192RingModel a b := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, dot, ih]
    rfl

/-- With the row evaluation vector and the offline DEEP vector, the
executable batched claim is precisely the combined inner product of the
pre-lift model. This holds for arbitrary row and column dimensions. -/
theorem reduction_preLift {m k : Nat} (P : LiftWhirPreLift W m k) (r : Fin m → W)
    (q2 : Fin k → W) (gamma : W) (seed : Digest384) :
    (Reduction.mk seed (List.ofFn r) gamma).claim
      (List.ofFn (matVec gf192RingModel P.U q2))
      (List.ofFn (P.oodVec gf192RingModel)) =
    innerVec gf192RingModel (P.onlineFoldRow gf192RingModel r)
      (combQuery gf192RingModel q2 P.dAlpha gamma) := by
  simp only [Reduction.claim, dot_ofFn, liftWhir_online_fold_bilinear_exact]
  rfl

end Scaled

open Scaled (liftRoot liftDeep reduceLift Reduction reduction_eq)

@[expose] def LiftOffline8.root (p : LiftOffline8) := liftRoot p.source.tree.root p.deep

@[expose] def preLiftWhirOffline8 (m : Nat) (table : SoA3GF192) : LiftOffline8 :=
  let fs := slices 3 (soa3Get table)
  let o := commit (m-3) 2 fs
  ⟨fs, o, fs.map (mle (liftDeep (m-3) o.tree.root))⟩

@[expose] def proveLiftWhirOnline8 (m q : Nat) (p : LiftOffline8)
    (evalPt : Array W) : LiftWhirProof :=
  let n := m-3
  let pt := evalPt.toList
  let vs := p.rows.map (mle (pt.drop 3))
  let v := mle (pt.take 3) (atRow vs)
  let r := reduceLift m q pt p.root vs v
  let f := (materialize (2^n) (weighted r.cs p.rows)).read
  let ws := r.weights (pt.drop 3) (liftDeep n p.source.tree.root)
  ⟨p.source.tree.root, p.deep, vs, v,
    proveScheduled stageCount n n 2 q r.seed ws (r.claim vs p.deep) r.cs p.source f⟩

@[expose] def verifyLiftWhirOnline8 (m q : Nat) (root : Digest384) (evalPt : Array W)
    (claimedVal : W) (p : LiftWhirProof) : Bool :=
  let pt := evalPt.toList
  let n := m-3
  valid m q evalPt && fits 8 p.values && fits 8 p.deep &&
    liftRoot p.treeRoot p.deep == root && p.value == claimedVal &&
    mle (pt.take 3) (atRow p.values) == claimedVal &&
    let r := reduceLift m q pt root p.values claimedVal
    verifyScheduled stageCount n n 2 q r.seed (r.weights (pt.drop 3) (liftDeep n p.treeRoot))
      (r.claim p.values p.deep) r.cs p.treeRoot p.stages

private theorem split_three (pt : List W) (f : Tab) (hp : 3 ≤ pt.length) :
    mle (pt.take 3) (atRow ((slices 3 f).map (mle (pt.drop 3)))) = mle pt f := by
  have h := mle_slices (pt.take 3) (pt.drop 3) f
  rw [List.length_take, Nat.min_eq_left hp, List.take_append_drop] at h
  exact h

set_option maxHeartbeats 600000 in
theorem verifyLiftWhirOnline8_complete (m q : Nat) (t : SoA3GF192) (pt : Array W)
    (lo : 10 ≤ m) (hi : m ≤ 18) (hq : 0 < q) (cap : q ≤ 65536) (hp : pt.size = m) :
    verifyLiftWhirOnline8 m q (preLiftWhirOffline8 m t).root pt
      (mle pt.toList (soa3Get t)) (proveLiftWhirOnline8 m q (preLiftWhirOffline8 m t) pt) = true := by
  let p := preLiftWhirOffline8 m t
  let n := m-3
  let vs := p.rows.map (mle (pt.toList.drop 3))
  let v := mle pt.toList (soa3Get t)
  let r := reduceLift m q pt.toList p.root vs v
  let d := liftDeep n p.source.tree.root
  have hlen : p.rows.length = 8 := by simp [p, preLiftWhirOffline8, slices]
  have hd : p.deep.length = 8 := (List.length_map _).trans hlen
  have hv : vs.length = 8 := (List.length_map _).trans hlen
  have he : mle (pt.toList.take 3) (atRow vs) = v :=
    split_three _ _ (by simp [hp]; omega)
  have hc : r.cs.length = p.rows.length := by
    rw [hlen]
    exact (List.length_map _).trans (List.length_range.trans rfl)
  have hw : ∀ x ∈ r.weights (pt.toList.drop 3) d, x.2.length = n := by
    simp [Reduction.weights, d, liftDeep, deepPoint_length, n, hp]
  have h := Scaled384.steps_complete_any n n 2 q r.seed (r.weights (pt.toList.drop 3) d) r.cs p.rows
    (by unfold n; omega) (Nat.le_refl _) hc hw (by unfold n; omega) hq
  dsimp only at h
  rw [reduction_eq] at h
  change verifyLiftWhirOnline8 m q p.root pt v (proveLiftWhirOnline8 m q p pt) = true
  dsimp only [vs] at hv he
  simp only [verifyLiftWhirOnline8, proveLiftWhirOnline8, valid_eq lo hi hq cap hp,
    materialize_eq, he, (fits_iff _ _).mpr hv, (fits_iff _ _).mpr hd,
    beq_self_eq_true, Bool.true_and, LiftOffline8.root]
  exact h

namespace Scaled384

/-- Wire format uses fixed little-endian limbs and known stage geometry.
The public dimensions determine message and payload counts. Frontier sizes
are explicit. The indices are included to price the full in-memory proof. -/
@[expose] def stageWords (a : Stage) : List UInt64 :=
  let p := a.opening.path
  a.messages.flatMap (fun (u,v) => limbs u ++ limbs v) ++ words a.root ++ limbs a.ood ++
    (a.opening.rows.flatMap fun row => row.flatMap fun vs => vs.flatMap limbs) ++
    [UInt64.ofNat p.height, UInt64.ofNat p.indices.size] ++ p.indices.toList.map UInt64.ofNat ++
    [UInt64.ofNat p.auxHashes.size] ++ p.auxHashes.toList.flatMap words

@[expose] def wire (words : List UInt64) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (8*words.length)
  for w in words do
    for j in [:8] do out := out.push (w >>> UInt64.ofNat (8*j)).toUInt8
  return out

end Scaled384

@[expose] def ScalableWhirProof.bytes (p : ScalableWhirProof) :=
  Scaled384.wire (words p.root ++ limbs p.value ++ p.stages.flatMap Scaled384.stageWords)

@[expose] def LiftWhirProof.bytes (p : LiftWhirProof) :=
  Scaled384.wire (words p.treeRoot ++ limbs p.value ++ (p.deep ++ p.values).flatMap limbs ++
    p.stages.flatMap Scaled384.stageWords)


namespace Scaled384

open Scaled (Payload answer)

/-- A decoder must choose its candidate from the commitment before the
DEEP evaluation and index challenges. No decoding success is assumed. -/
abbrev Decoder := Nat → Digest384 → Tab

/-- Only calls made on this path or in the reference commitment count.
A leaf collision requires different *encoded* preimages. -/
@[expose] def PathCollision (o : Oracle) (is : List Nat) (a : Opening) : Prop :=
  (∃ i r, (i,r) ∈ is.zip a.rows ∧
    (r.flatMap fun u => u.flatMap limbs) ≠ ((o.row i).flatMap fun u => u.flatMap limbs) ∧
    rowHash r = rowHash (o.row i)) ∨
  CollisionBetween keccakCompress384 o.tree.calls
    (steiner384Calls keccakCompress384 o.tree.root (a.rows.map rowHash).toArray a.path)

@[expose] def folded (cs rs : List W) (fs : List Tab) :=
  rs.foldl (fun g r => Scaled.bind r g) (weighted cs fs)

/-- If the current root opens to the reference code, every sampled
coordinate agrees with the actual fold, up to a pointed collision. -/
private theorem samples_bound (k n rate : Nat) (cs rs : List W) (fs : List Tab)
    (hk : rs.length = k) (hc : cs.length = fs.length) (is : List Nat)
    (root : Digest384) (a : Opening)
    (ok : authentic k (n+rate) cs.length root is a = true) :
    let o := oracle k n rate fs
    (root = o.tree.root → ∀ i r, (i,r) ∈ is.zip a.rows →
      answer cs rs r = mle (cosetPoint n rate i) (folded cs rs fs)) ∨
    (root = o.tree.root ∧ PathCollision o is a) := by
  intro o
  by_cases eq : root = o.tree.root
  · rw [eq, hc] at ok
    suffices (∀ i r, (i,r) ∈ is.zip a.rows →
        answer cs rs r = mle (cosetPoint n rate i) (folded cs rs fs)) ∨ PathCollision o is a by
      exact this.imp (fun h _ => h) (fun h => ⟨eq,h⟩)
    have aux (ps : List (Nat × Payload)) (sub : ps ⊆ is.zip a.rows) :
        (∀ i r, (i,r) ∈ ps → answer cs rs r = mle (cosetPoint n rate i) (folded cs rs fs)) ∨
          PathCollision o is a := by
      induction ps with
      | nil => exact .inl (fun _ _ h => nomatch h)
      | cons p ps ih =>
        obtain ⟨i,r⟩ := p
        have mem := sub (List.Mem.head _)
        rcases authentic_answer k n rate cs rs fs hk is a ok i r mem with hit | coll | coll
        · rcases ih (fun _ h => sub (.tail _ h)) with tail | coll
          · left
            intro j t h
            rcases List.mem_cons.mp h with e | e
            · cases e; exact hit
            · exact tail _ _ e
          · exact .inr coll
        · exact .inr (.inl ⟨i,r,mem,coll⟩)
        · exact .inr (.inr coll)
    exact aux _ (fun _ h => h)
  · exact .inl (fun h => False.elim (eq h))

/-- A false folded claim can become true in two ways. Batching can
annihilate a nonzero residual vector, or *all* sampled responses can
match a different candidate. For a non-codeword root the latter event
is about the authenticated rows themselves. Bounding it requires a
proximity/decoding theorem for the chosen decoder. -/
@[expose] def TransitionHit (n rate count : Nat) (s : Digest384) (cs rs : List W)
    (fs : List Tab) (root : Digest384) (a : Stage) (w : Weights) (x : W) (g : Tab) : Prop :=
  let ys := fresh n rate count s cs rs a
  let z := continueWith n rate count s cs rs a w x
  let is := indices n rate count s a.root a.ood
  x ≠ total w (folded cs rs fs) ∧
    ((n ≠ 0 ∧ (x ≠ total w g ∨ ∃ y ∈ ys, y.2 ≠ mle y.1 g) ∧ z.2.2 = total z.2.1 g) ∨
     (x = total w g ∧ (∀ y ∈ ys, y.2 = mle y.1 g) ∧
      (root = (oracle rs.length n rate fs).tree.root →
        ∀ i r, (i,r) ∈ is.zip a.opening.rows →
          answer cs rs r = mle (cosetPoint n rate i) (folded cs rs fs))))

/-- Walk the actual replay. The flag selects the pointed collision
branch or the algebraic and sampling branch of the reduction. -/
@[expose] def StageEvent (collision : Bool) (decode : Decoder) (q : Nat) :
    Nat → Nat → Digest384 → Weights → W → List W → List Tab → Digest384 → List Stage → Prop
  | _, _, _, _, _, _, _, _, [] => False
  | m, rate, seed, ws, v, cs, fs, root, a::rest =>
    match replaySC (width m) seed ws v a.messages with
    | none => False
    | some (s,w,x,rs) =>
      let n := remain m
      let count := stageCount n rate q
      let is := indices n rate count s a.root a.ood
      let g := if n = 0 then fun _ => a.ood else decode n a.root
      let z := continueWith n rate count s cs rs a w x
      (if collision then
        let o := commit m rate fs
        root = o.tree.root ∧ PathCollision o is a.opening
      else SumcheckHit seed ws v (weighted cs fs) a.messages ∨
        TransitionHit n rate count s cs rs fs root a w x g) ∨
      (n ≠ 0 ∧ StageEvent collision decode q n (grow rate) z.1 z.2.1 z.2.2 [gf192One]
        [decode n a.root] a.root rest)

private theorem separate (ys : Scaled.Answers) (g : Tab) :
    (∀ y ∈ ys, y.2 = mle y.1 g) ∨ ∃ y ∈ ys, y.2 ≠ mle y.1 g := by
  induction ys with
  | nil => exact .inl (fun _ h => nomatch h)
  | cons y ys ih =>
    by_cases e : y.2 = mle y.1 g
    · rcases ih with all | ⟨t,h,ne⟩
      · exact .inl (List.forall_mem_cons.mpr ⟨e,all⟩)
      · exact .inr ⟨t,.tail _ h,ne⟩
    · exact .inr ⟨y,.head _,e⟩

set_option maxHeartbeats 1200000 in
theorem steps_sound (fuel m rate q : Nat) (seed : Digest384) (ws : Weights) (v : W)
    (cs : List W) (fs : List Tab) (root : Digest384) (stages : List Stage)
    (decode : Decoder) (hc : cs.length = fs.length)
    (ok : verifyScheduled stageCount fuel m rate q seed ws v cs root stages = true)
    (bad : v ≠ total ws (weighted cs fs)) :
    StageEvent false decode q m rate seed ws v cs fs root stages ∨
    StageEvent true decode q m rate seed ws v cs fs root stages := by
  induction fuel generalizing m rate seed ws v cs fs root stages with
  | zero => cases ok
  | succ fuel ih =>
    cases stages with
    | nil => cases ok
    | cons a rest =>
      rw [verifyScheduled] at ok
      cases he : replaySC (width m) seed ws v a.messages with
      | none => rw [he] at ok; cases ok
      | some out =>
        obtain ⟨s,w,x,rs⟩ := out
        rw [he] at ok
        obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
        simp only [StageEvent,he,Bool.false_eq_true,↓reduceIte]
        rcases replay_false_or_hit _ he bad with ne | hit
        · obtain ⟨len,_,coins⟩ := replaySC_trace he
          have hk : rs.length = width m := by
            rw [coins, List.length_map, List.length_tail, List.length_scanl, len]
            omega
          let n := remain m
          let count := stageCount n rate q
          rcases samples_bound (width m) n rate cs rs fs hk hc _ root _ ha with bound | coll
          · let g := decode n a.root
            let z := continueWith n rate count s cs rs a w x
            by_cases last : remain m = 0
            · left; left; right
              refine ⟨ne,.inr ?_⟩
              simp only [last,↓reduceIte, finish, Bool.and_eq_true, beq_iff_eq,
                Scaled.Gruen.fastTotal_eq, List.all_eq_true] at hb
              simp only [last,↓reduceIte,hk]
              refine ⟨hb.2.1.2,?_,?_⟩
              · intro y hy
                have hy' := hb.2.2 y hy
                have empty : y.1 = [] := by
                  apply List.eq_nil_of_length_eq_zero
                  rcases List.mem_cons.mp hy with rfl | mem
                  · exact deepPoint_length _ _
                  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp mem
                    exact cosetPoint_length _ _ _
                rw [empty]
                exact hy'
              · unfold n at bound
                rw [last] at bound
                exact bound
            · simp only [last,↓reduceIte] at hb ⊢
              by_cases h : z.2.2 = total z.2.1 g
              · left; left; right
                refine ⟨ne,?_⟩
                by_cases hx : x = total w g
                · rcases separate (fresh n rate count s cs rs a) g with all | miss
                  · refine .inr ⟨hx,all,?_⟩
                    rw [hk]
                    exact bound
                  · exact .inl ⟨last,.inr miss,h⟩
                · exact .inl ⟨last,.inl hx,h⟩
              · have hn : z.2.2 ≠ total z.2.1 (weighted [gf192One] [g]) := by
                  rw [weighted_one]; exact h
                exact (ih n (grow rate) z.1 z.2.1 z.2.2 [gf192One] [g] a.root rest rfl hb hn).imp
                  (fun e => .inr ⟨last,e⟩) (fun e => .inr ⟨last,e⟩)
          · exact .inr (.inl coll)
        · exact .inl (.inl (.inl hit))

end Scaled384

open Scaled384 (Decoder StageEvent)

@[expose] def GentleEvent (collision : Bool) (m q : Nat) (t : SoA3GF192)
    (pt : Array W) (v : W) (p : ScalableWhirProof) (decode : Decoder) : Prop :=
  let root := (commitGentleWhirScaled m t).root
  StageEvent collision decode q m 2 (statement m q 1 root pt.toList v)
    [(gf192One,pt.toList)] v [gf192One] [soa3Get t] root p.stages

abbrev GentleRbrBadEvent := GentleEvent false
abbrev GentleCollision := GentleEvent true

theorem verifyGentleWhirScaled_sound (m q : Nat) (t : SoA3GF192) (pt : Array W)
    (v : W) (p : ScalableWhirProof) (decode : Decoder)
    (ok : verifyGentleWhirScaled m q (commitGentleWhirScaled m t).root pt v p = true) :
    v = mle pt.toList (soa3Get t) ∨ GentleRbrBadEvent m q t pt v p decode ∨
      GentleCollision m q t pt v p decode := by
  by_cases h : v = mle pt.toList (soa3Get t)
  · exact .inl h
  · right
    apply Scaled384.steps_sound m m 2 q _ _ _ _ _ _ _ decode rfl (Bool.and_eq_true_iff.mp ok).2
    rw [weighted_one,total_single]
    exact h


@[expose] def LiftEvent (collision : Bool) (m q : Nat) (t : SoA3GF192)
    (pt : Array W) (v : W) (p : LiftWhirProof) (decode : Decoder) : Prop :=
  let pre := preLiftWhirOffline8 m t
  let r := reduceLift m q pt.toList pre.root p.values v
  let xs := pt.toList.drop 3
  let vs := pre.rows.map (mle xs)
  let ws := r.weights xs (liftDeep (m-3) p.treeRoot)
  (if collision then
     (p.treeRoot,p.deep) ≠ (pre.source.tree.root,pre.deep) ∧
       liftRoot p.treeRoot p.deep = pre.root
   else p.values ≠ vs ∧ dot r.cs p.values = dot r.cs vs) ∨
    StageEvent collision decode q (m-3) 2 r.seed ws (r.claim p.values p.deep)
      r.cs pre.rows p.treeRoot p.stages

abbrev LiftRbrBadEvent := LiftEvent false
abbrev LiftCollision := LiftEvent true

private theorem cancel_right (a b c : W)
    (h : gf192AddExec a c = gf192AddExec b c) : a = b := by
  let C := gf192RingModel
  have e : C.add (C.add a c) c = C.add (C.add b c) c := congrArg (fun x => C.add x c) h
  have cc : C.add c c = C.zero := C.add_left_neg c
  rwa [C.add_assoc, C.add_assoc, cc, C.add_zero, C.add_zero] at e

set_option maxHeartbeats 600000 in
/-- In addition to the stage events, the lift can only lose a false
row vector at the row-coefficient dot product, or at two distinct inputs
to the framed commitment to the tree root and DEEP vector. -/
theorem verifyLiftWhirOnline8_sound (m q : Nat) (t : SoA3GF192) (pt : Array W)
    (v : W) (p : LiftWhirProof) (decode : Decoder)
    (ok : verifyLiftWhirOnline8 m q (preLiftWhirOffline8 m t).root pt v p = true) :
    v = mle pt.toList (soa3Get t) ∨ LiftRbrBadEvent m q t pt v p decode ∨
      LiftCollision m q t pt v p decode := by
  let pre := preLiftWhirOffline8 m t
  let xs := pt.toList.drop 3
  let vs := pre.rows.map (mle xs)
  let r := reduceLift m q pt.toList pre.root p.values v
  let ws := r.weights xs (liftDeep (m-3) p.treeRoot)
  simp only [verifyLiftWhirOnline8, Bool.and_eq_true, beq_iff_eq, valid_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨lo,_,_,_,sz⟩, _⟩,_⟩,hr⟩,_⟩,hv⟩,run⟩ := ok
  by_cases same : (p.treeRoot,p.deep) = (pre.source.tree.root,pre.deep)
  · by_cases good : p.values = vs
    · left
      rw [← hv,good]
      exact split_three _ _ (by simp [sz]; omega)
    · right
      by_cases eq : r.claim p.values p.deep = total ws (weighted r.cs pre.rows)
      · left; left
        refine ⟨good,?_⟩
        unfold ws at eq
        rw [reduction_eq, (Prod.mk.inj same).1, (Prod.mk.inj same).2] at eq
        exact cancel_right _ _ (gf192MulExec r.gamma (dot r.cs pre.deep)) eq
      · have hc : r.cs.length = pre.rows.length := by
          simp only [r, reduceLift, List.length_map, List.length_range,pre,preLiftWhirOffline8,slices]
          rfl
        exact (Scaled384.steps_sound (m-3) (m-3) 2 q r.seed ws _ r.cs pre.rows p.treeRoot
          p.stages decode hc run eq).imp (fun e => .inr e) (fun e => .inr e)
  · exact .inr (.inr (.inl ⟨same,hr⟩))

end Aurora.Exec
