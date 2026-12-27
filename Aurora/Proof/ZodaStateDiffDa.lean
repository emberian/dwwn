module

public import Std.Data.TreeSet.Lemmas
public import Aurora.Exec.WhirRepair384
public import Aurora.Exec.AdditiveTaylor
public import Aurora.Exec.CircuitWholeViewZk
import all Aurora.Exec.CircuitWholeViewZk
import all Aurora.Exec.WhirRepair384
import all Aurora.Exec.WhirOracle384
-- Load the field and tree implementations for the executable regressions.
meta import Aurora.Exec.CircuitWholeViewZk
meta import Aurora.Exec.WhirRepair384
meta import Aurora.Exec.AdditiveTaylor
meta import Aurora.Protocol.Pool5
meta import Std.Data.TreeSet.Lemmas
public import Aurora.Proof.MosaicHolography
public import Aurora.Protocol.Pool5
import all Aurora.Proof.MosaicHolography
import all Aurora.Exec.WhirOracle

/-!
# Custody of a public state diff in an interleaved Stage-0 oracle

Mosaic suffix bits are the low, interleaved address bits in this layout.
The shifted coset is not systematic. Systematic entries are recovered by
interpolation followed by the inverse additive transform. The original
full-row openings disclose all columns. Split commitments have a separate
opening for public column zero. Decoding tolerates errors among the
authenticated positions under the local distance bound.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section

namespace Aurora.Proof.ZodaStateDiffDa

open Aurora.Prelude Aurora.Exec Aurora.Exec.FieldsSoA Aurora.Exec.KeccakDuplexMerkle
open Aurora.Exec.Scaled (W Tab Payload)
open Aurora.Exec.Scaled384
open Aurora.Exec.Circuit384 Aurora.Exec.Circuit384.CosetPad
open Aurora.Protocol.CustodyAndSettlement (indexedPathOk)
open Aurora.Proof.MosaicHolography Aurora.Proof.JaggedLayout
open Aurora.Proof.MBP (toNatBits)

structure StateDiffEntry where
  idx : UInt64
  newLeaf : Hash256
  deriving DecidableEq, Repr, Inhabited

abbrev Diff := Array StateDiffEntry

/-- Strictly increasing indices, all in the account tree. -/
@[expose] def canonical (size : Nat) (d : Diff) : Bool :=
  Steiner384.ordered size 0 (d.toList.map fun e => e.idx.toNat)

@[expose] def applyStateDiff (pre : Array Hash256) (d : Diff) :=
  d.toList.foldl (fun a e => a.setIfInBounds e.idx.toNat e.newLeaf) pre

theorem applyStateDiff_size (pre : Array Hash256) (d : Diff) :
    (applyStateDiff pre d).size = pre.size := by
  unfold applyStateDiff
  induction d.toList generalizing pre with
  | nil => rfl
  | cons e es ih => rw [List.foldl_cons, ih, Array.size_setIfInBounds]

/-- One length word followed by two words per update. Unused coordinates
can carry the circuit's existing pads. No index or digest limb is truncated. -/
@[expose] def stateDiffSubcube (d : Diff) (pad : Tab) : Tab := fun i =>
  if i = 0 then ⟨UInt64.ofNat d.size, 0, 0⟩
  else if h : (i-1)/2 < d.size then
    let e := d[(i-1)/2]
    if i % 2 = 1 then ⟨e.idx, e.newLeaf.w0, e.newLeaf.w1⟩
    else ⟨e.newLeaf.w2, e.newLeaf.w3, 0⟩
  else pad i

/-- Bound even a malformed length by the public capacity before allocation. -/
@[expose] def readDiff (n : Nat) (f : Tab) : Diff :=
  Array.ofFn fun j : Fin (min (f 0).w0.toNat ((2^n-1)/2)) =>
    let a := f (2*j.val+1)
    let b := f (2*j.val+2)
    ⟨a.w0, ⟨a.w1, a.w2, b.w0, b.w1⟩⟩

theorem readDiff_exact (n : Nat) (d : Diff) (pad f : Tab)
    (cap : n ≤ 64) (room : 2*d.size+1 ≤ 2^n)
    (h : ∀ i < 2^n, f i = stateDiffSubcube d pad i) : readDiff n f = d := by
  have small : d.size < 2^64 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) cap
    omega
  have count : (f 0).w0.toNat = d.size := by
    rw [h 0 (Nat.two_pow_pos _)]
    change (UInt64.ofNat d.size).toNat = _
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  unfold readDiff
  apply Array.ext
  · rw [Array.size_ofFn, count, Nat.min_eq_left (by omega)]
  intro j _ hj
  rw [Array.getElem_ofFn]
  dsimp only
  rw [h _ (by omega), h _ (by omega)]
  simp only [stateDiffSubcube, show 2*j+1 ≠ 0 by omega, show 2*j+2 ≠ 0 by omega,
    show (2*j+1-1)/2 = j by omega, show (2*j+2-1)/2 = j by omega,
    show (2*j+1)%2 = 1 by omega, show (2*j+2)%2 ≠ 1 by omega, hj, ↓reduceIte, ↓reduceDIte]

structure Geometry where
  k : Nat
  n : Nat
  rate : Nat
  col : Fin (2^k)

@[expose] def Geometry.bits (g : Geometry) (c : Nat) : Array Bool :=
  Array.ofFn fun j : Fin g.k => testBitNat c j.val

@[expose] def Geometry.segment (g : Geometry) : MosaicSegmentSpec :=
  ⟨g.n, g.bits g.col.val⟩

/-- Other segments may have different sizes. Segment zero is reserved. -/
structure Packing where
  others : Array MosaicSegmentSpec
  tables : Nat → (v : Nat) → (Fin v → Bool) → W
  pad : Tab

@[expose] def layout (g : Geometry) (p : Packing) : MosaicSubcubeLayout :=
  ⟨g.n + g.k, #[g.segment] ++ p.others⟩

@[expose] def segments (p : Packing) (d : Diff) :
    Nat → (v : Nat) → (Fin v → Bool) → W
  | 0, _, x => stateDiffSubcube d p.pad (toNatBits x)
  | j+1, v, x => p.tables j v x

/-- Physical address 2^k * i + c represents the logical point (bits i, bits c). -/
@[expose] def packed (g : Geometry) (p : Packing) (d : Diff) : Tab := fun a =>
  packMosaicTable gf192RingModel (layout g p) (segments p d)
    (liftPointWithSuffix false (g.n + g.k) g.n
      (fun j => testBitNat (a / 2^g.k) j.val) (g.bits (a % 2^g.k)))

private theorem address {n i : Nat} (hi : i < 2^n) :
    toNatBits (fun j : Fin n => testBitNat i j.val) = i := by
  have h : ∀ t (ht : t ≤ n),
      prefixBitsNat (fun j : Fin n => testBitNat i j.val) t ht = i % 2^t := by
    intro t
    induction t with
    | zero => intro; exact (Nat.mod_one i).symm
    | succ t ih =>
      intro ht
      rw [prefixBitsNat, ih, mod_two_pow_succ]
  rw [← prefixBitsNat_full, h, Nat.mod_eq_of_lt hi]

theorem packed_diff (g : Geometry) (p : Packing) (d : Diff) (i : Nat) (hi : i < 2^g.n) :
    packed g p d (2^g.k*i + g.col.val) = stateDiffSubcube d p.pad i := by
  have fit : g.segment.numVars + g.segment.suffix.size = g.n + g.k := by
    simp only [Geometry.segment, Geometry.bits, Array.size_ofFn]
  let x := fun j : Fin g.n => testBitNat i j.val
  rw [packed, Nat.mul_add_mod, Nat.mod_eq_of_lt g.col.isLt,
      Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt g.col.isLt, Nat.add_zero]
  simp only [packMosaicTable, layout, Array.toList_append,
    List.singleton_append, packMosaicSegmentsAux]
  have hm : matchesSuffix g.segment
      (liftPointWithSuffix false (g.n + g.k) g.n x (g.bits g.col.val)) = true :=
    matchesSuffix_lift _ g.segment fit x
  have hx : projectSubcubePrefix g.segment.numVars
      (liftPointWithSuffix false (g.n + g.k) g.n x (g.bits g.col.val)) = x :=
    project_lift_self _ g.segment fit x
  rw [ite_eq_left hm, hx]
  exact congrArg (stateDiffSubcube d p.pad) (address hi)

/-- The same two-table, salted commitment as the dynamic WHIR verifier. -/
structure Bank where
  wit : Tab
  mask : Tab
  salt : Nat → Digest384

@[expose] def Bank.stage (b : Bank) (g : Geometry) : Oracle :=
  oracleSalted g.k g.n g.rate b.salt [b.wit, b.mask]

/-- The wire layout is a premise about the actual committed table, checked
before using any proximity or authentication argument. -/
structure Coupled (g : Geometry) (p : Packing) (d : Diff) (b : Bank) : Prop where
  disjoint : checkDisjointMosaic (layout g p) = true
  room : 2*d.size + 1 ≤ 2^g.n
  cap : g.n + g.rate + 1 ≤ 64
  wires : ∀ a < 2^g.k * 2^g.n, b.wit a = packed g p d a

@[expose] def symbol (g : Geometry) (row : Payload) : W :=
  Scaled.answer [gf192One] (Lin.point g.k g.col.val) row

theorem Coupled.column {g : Geometry} {p : Packing} {d : Diff} {b : Bank}
    (h : Coupled g p d b) (i : Nat) (hi : i < 2^g.n) :
    b.wit (2^g.k*i + g.col.val) = stateDiffSubcube d p.pad i := by
  have lt := Nat.mul_le_mul_left (2^g.k) hi
  rw [Nat.mul_succ] at lt
  rw [h.wires _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left g.col.isLt _) lt), packed_diff g p d i hi]

private theorem select_column {g : Geometry} {p : Packing} {d : Diff} {b : Bank}
    (h : Coupled g p d b) (i : Nat) :
    Scaled.mle (cosetPoint g.n g.rate i)
      ((Lin.point g.k g.col.val).foldl (fun f x => Scaled.bind x f)
        (Scaled.weighted [gf192One] [b.wit,b.mask])) =
    Scaled.mle (cosetPoint g.n g.rate i) (stateDiffSubcube d p.pad) := by
  have w : Scaled.weighted [gf192One] [b.wit,b.mask] = b.wit := Scaled.weighted_one b.wit
  rw [w, Scaled.mle_fold, ← Scaled.nested, Lin.point_length, Lin.mle_point _ _ _ g.col.isLt]
  apply Scaled.mle_congr
  rw [cosetPoint_length]
  exact h.column

/-- An actual row of the packed oracle projects to the shifted LCH evaluation
of the serialized diff. Neither a second tree nor a second root is involved. -/
theorem zoda_subcube_projection_exact {g : Geometry} {p : Packing} {d : Diff} {b : Bank}
    (h : Coupled g p d b) (i : Nat) (hi : i < 2^(g.n+g.rate)) :
    symbol g ((b.stage g).row i) =
      Scaled.mle (cosetPoint g.n g.rate i) (stateDiffSubcube d p.pad) :=
  (answer_eq_salted g.k g.n g.rate b.salt [gf192One] _ [b.wit,b.mask]
    (Lin.point_length g.k g.col.val) i hi).trans (select_column h i)

/-! ## Stake and erasures -/

/-- Each seat has a public weight and a designated shifted row. Duplicate
seats and duplicate field points cannot contribute twice. -/
structure Seats (g : Geometry) (N : Nat) where
  stake : Fin N → Nat
  threshold : Nat
  row : Fin N → Fin (2^(g.n+g.rate))

structure Share (N : Nat) where
  seat : Fin N
  opening : Opening

variable {g : Geometry} {N : Nat}

@[expose] def samplePoint (g : Geometry) (j : Nat) : W := rsPoint (j + 2^(g.n+g.rate))

@[expose] def sample (seats : Seats g N) (s : Share N) : W × W :=
  (samplePoint g (seats.row s.seat).val, symbol g (s.opening.rows.headD []))

@[expose] def verifySeat (seats : Seats g N) (root : Digest384) (s : Share N) : Bool :=
  authentic g.k (g.n+g.rate) 2 root [(seats.row s.seat).val] s.opening

section
attribute [local instance] lexOrd

@[inline, expose] def pointKey (x : W) : UInt64 × UInt64 × UInt64 :=
  (x.w0, x.w1, x.w2)

private theorem pointKey_eq {x y : W} : pointKey x = pointKey y ↔ x = y := by
  cases x
  cases y
  simp [pointKey]

/-- One balanced-tree traversal per point. Use all three limbs, including
when checking a list supplied directly rather than generated from seats. -/
@[expose] def distinctPointsFrom : Std.TreeSet (UInt64 × UInt64 × UInt64) → List W → Bool
  | _, [] => true
  | seen, x :: xs =>
    let step := seen.containsThenInsert (pointKey x)
    !step.1 && distinctPointsFrom step.2 xs

private theorem distinctPointsFrom_iff (seen : Std.TreeSet (UInt64 × UInt64 × UInt64))
    (xs : List W) :
    distinctPointsFrom seen xs = true ↔ xs.Nodup ∧ ∀ x ∈ xs, pointKey x ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [distinctPointsFrom]
  | cons x xs ih =>
    simp only [distinctPointsFrom, Std.TreeSet.containsThenInsert_fst,
      Std.TreeSet.containsThenInsert_snd, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ih, List.nodup_cons, List.forall_mem_cons, Std.TreeSet.mem_insert,
      Std.LawfulEqOrd.compare_eq_iff_eq, pointKey_eq, not_or]
    constructor
    · rintro ⟨fresh, nd, rest⟩
      exact ⟨⟨fun hx => (rest x hx).1 rfl, nd⟩, fresh, fun y hy => (rest y hy).2⟩
    · rintro ⟨⟨new, nd⟩, fresh, rest⟩
      exact ⟨fresh, nd, fun y hy => ⟨fun e => new (e.symm ▸ hy), rest y hy⟩⟩

@[expose] def distinctPoints (xs : List W) : Bool := distinctPointsFrom ∅ xs

theorem distinctPoints_iff (xs : List W) : distinctPoints xs = true ↔ xs.Nodup := by
  simp [distinctPoints, distinctPointsFrom_iff]

end

/-- Repeating a seat necessarily repeats its assigned point. A single
O(L log L) pass also rejects different seats assigned to the same point. -/
@[expose] def distinctSeats (seats : Seats g N) (js : List (Fin N)) : Bool :=
  distinctPoints (js.map fun j => samplePoint g (seats.row j).val)

theorem distinctSeats_iff (seats : Seats g N) (js : List (Fin N)) :
    distinctSeats seats js = true ↔
      js.Nodup ∧ (js.map fun j => samplePoint g (seats.row j).val).Nodup := by
  rw [distinctSeats, distinctPoints_iff]
  refine ⟨fun h => ⟨?_,h⟩, And.right⟩
  exact (List.pairwise_map.mp h).imp fun {_ _} ne eq =>
    ne (congrArg (fun j => samplePoint g (seats.row j).val) eq)

/-- The decision procedure reads only the fixed seat assignment and
weights. In particular, checking distinctness never evaluates a row. -/
@[expose] def custodyShape (seats : Seats g N) (js : List (Fin N)) (t : Nat) : Bool :=
  decide (g.n + g.rate + 1 ≤ 64 ∧ seats.threshold ≤ (js.map seats.stake).sum ∧
    2^g.n + 2*t ≤ js.length) && distinctSeats seats js

theorem custodyShape_iff (seats : Seats g N) (ss : List (Share N)) :
    custodyShape seats (ss.map Share.seat) 0 = true ↔
    g.n + g.rate + 1 ≤ 64 ∧ (ss.map Share.seat).Nodup ∧
    seats.threshold ≤ (ss.map fun s => seats.stake s.seat).sum ∧ 2^g.n ≤ ss.length ∧
    ((ss.map (sample seats)).map Prod.fst).Nodup := by
  simp only [custodyShape, Bool.and_eq_true, decide_eq_true_eq, distinctSeats_iff,
    List.map_map, List.length_map, Function.comp_def, sample, Nat.mul_zero, Nat.add_zero]
  exact ⟨fun ⟨⟨a,c,d⟩,b,e⟩ => ⟨a,b,c,d,e⟩, fun ⟨a,b,c,d,e⟩ => ⟨⟨a,c,d⟩,b,e⟩⟩

/-- Stake and rank are separate tests. The seat assignment is fixed by the
receiver, and membership in the honest set is an external consensus premise. -/
@[expose] def verifyCustody (seats : Seats g N) (root : Digest384) (ss : List (Share N)) : Bool :=
  decide (g.n + g.rate + 1 ≤ 64 ∧
    (ss.map Share.seat).Nodup ∧
    seats.threshold ≤ (ss.map fun s => seats.stake s.seat).sum ∧
    2^g.n ≤ ss.length ∧
    ((ss.map (sample seats)).map Prod.fst).Nodup) &&
  ss.all (verifySeat seats root)

@[expose] def verifyCustodyFast (seats : Seats g N) (root : Digest384) (ss : List (Share N)) :
    Bool :=
  custodyShape seats (ss.map Share.seat) 0 && ss.all (verifySeat seats root)

@[csimp] theorem verifyCustody_eq_fast : @verifyCustody = @verifyCustodyFast := by
  funext g N seats root ss
  apply Bool.eq_iff_iff.mpr
  simp only [verifyCustody, verifyCustodyFast, Bool.and_eq_true, decide_eq_true_eq,
    custodyShape_iff]

/-- Newton interpolation with a running vanishing polynomial. Extending
a suffix of length j costs O(j) field operations and one inversion. -/
@[expose] def interpWithProduct : List (W × W) → List W × List W
  | [] => ([], [gf192One])
  | (x, y) :: rest =>
    let pv := interpWithProduct rest
    let c := gf192MulExec (gf192AddExec y (evalPoly x pv.1)) (gf192InvExec (evalPoly x pv.2))
    (Additive.plus pv.1 (polyScale c pv.2), polyMulLinear x pv.2)

theorem interpWithProduct_eq (points : List (W × W)) :
    interpWithProduct points = (interpPoly points, vanishPoly (points.map Prod.fst)) := by
  induction points with
  | nil => rfl
  | cons point rest ih =>
    obtain ⟨x,y⟩ := point
    rw [interpWithProduct, interpPoly, List.map_cons, vanishPoly, ih]

@[expose] def interpPolyFast (points : List (W × W)) : List W :=
  (interpWithProduct points).1

theorem interpPolyFast_eq (points : List (W × W)) :
    interpPolyFast points = interpPoly points := by
  rw [interpPolyFast, interpWithProduct_eq]

/-- Puncturing changes the dual weights. For distinct abscissae the
denominator at x is the derivative of the sample vanishing polynomial
at x. The inverse is shared by all three coordinates of the symbol. -/
@[expose] def dualSample (points : List (W × W)) (pt : W × W) : UInt64 × W :=
  let x := pt.1.w0
  if pt.2 = gf192Zero then (x, gf192Zero) else
    let denom := points.foldl (fun d q =>
      let delta := x ^^^ q.1.w0
      if delta = 0 then d else Repair.scaleAt delta d) (1 : UInt64)
    (x, Repair.scale (gf64InvExec denom) pt.2)

/-- On L opened points the first L-k weighted moments annihilate the
degree-<k codeword. Preserve each original abscissa through the locator. -/
@[expose] def puncturedLocator (count : Nat) (weighted : List (UInt64 × W))
    (proj : W → UInt64) : Array UInt64 :=
  Repair.locator (weighted.foldl (fun out q =>
    let y := proj q.2
    if y = 0 then out else Repair.addMoments q.1 count 0 y out)
    (Array.replicate count 0))

/-- Berlekamp–Massey proposal for distinct shifted base-field points.
Exclude the union of the three sets of located errors. Interpolate the
original symbols, then let the caller check degree and distance against
all opened extension symbols. No missing row is materialized. -/
@[expose] def bmCandidate (k : Nat) (points : List (W × W)) : List W :=
  let len := points.length
  if len < k then [] else
  if len = k then interpPolyFast points else
  if points.any (fun q => q.1.w1 != 0 || q.1.w2 != 0) then [] else
    let weighted := points.map (dualSample points)
    let l0 := puncturedLocator (len-k) weighted GF192Word.w0
    let l1 := puncturedLocator (len-k) weighted GF192Word.w1
    let l2 := puncturedLocator (len-k) weighted GF192Word.w2
    let good := points.filter fun q =>
      let x := q.1.w0
      Repair.evalLocator l0 x != 0 && Repair.evalLocator l1 x != 0 &&
        Repair.evalLocator l2 x != 0
    if k ≤ good.length then interpPolyFast (good.take k) else []

/-! ## A split Stage-0 commitment for public custody

This wire format fixes the public witness column at zero. Full-row and
public openings use one tree. Switching from flattened rows to split rows
changes the commitment and must be agreed before producing a proof.
-/

/-- The entire public part of a leaf, including its private-branch digest. -/
structure SplitStage0Leaf where
  pubColSalt : Digest384
  col0 : W
  privBranchDigest : Digest384

@[expose] def SplitStage0Leaf.publicWords (a : SplitStage0Leaf) : Array UInt64 :=
  (0x5a505542 :: (limbsDigest a.pubColSalt ++ Scaled.limbs a.col0)).toArray

@[expose] def SplitStage0Leaf.publicHash (a : SplitStage0Leaf) : Digest384 :=
  keccakLeafHash384 a.publicWords

@[expose] def SplitStage0Leaf.digest (a : SplitStage0Leaf) : Digest384 :=
  keccakCompress384 a.publicHash a.privBranchDigest

/-- After the public word, all remaining witness entries and the *entire*
companion mask occur in the original order. The full verifier pins the widths. -/
@[expose] def privateColumns (r : Payload) : List W :=
  (r.headD []).tail ++ r.tail.flatten

@[expose] def privateColumnHash (salt : Digest384) (xs : List W) : Digest384 :=
  keccakLeafHash384 (0x5a505256 :: (limbsDigest salt ++ xs.flatMap Scaled.limbs)).toArray

@[expose] def splitRowWith (H : Digest384 → List W → Digest384)
    (pubSalt privSalt : Digest384) (r : Payload) : SplitStage0Leaf :=
  ⟨pubSalt, Scaled.atRow (r.headD []) 0, H privSalt (privateColumns r)⟩

@[expose] def splitLeaves (g : Geometry)
    (leaf : Fin (2^(g.n+g.rate)) → SplitStage0Leaf) : Array Digest384 :=
  Array.ofFn fun i => (leaf i).digest

/-- The prover caches the tree once. The constraint ties the cache to all
leaves and costs no computation during opening. -/
structure SplitStage0 (g : Geometry) where
  leaf : Fin (2^(g.n+g.rate)) → SplitStage0Leaf
  tree : FlatMerkleTree384
  built : tree = buildFlatMerkle384 (splitLeaves g leaf)

@[expose] def commitSplitStage0 (g : Geometry)
    (leaf : Fin (2^(g.n+g.rate)) → SplitStage0Leaf) : SplitStage0 g :=
  ⟨leaf, buildFlatMerkle384 (splitLeaves g leaf), rfl⟩

/-- Project the existing encoded row reader without allocating a flattened tree. -/
@[expose] def splitStage0Rows (g : Geometry) (b : Bank) : Nat → Payload :=
  let plan := Scaled.Lch.cosetPlan g.n g.rate
  let code := [b.wit, b.mask].map fun f => (Scaled.slices g.k f).map plan.column
  fun i => code.map fun cols => cols.map fun c => c.read i

theorem splitStage0Rows_eq (g : Geometry) (b : Bank) :
    splitStage0Rows g b = (b.stage g).row := rfl

/-- Prepare both views once, sharing the encoded columns and cached tree.
The bank's per-row salts remain private during public distribution. -/
@[expose] def prepareSplitStage0 (g : Geometry) (b : Bank) (pubSalt : Nat → Digest384) :
    SplitStage0 g × Oracle :=
  let rows := splitStage0Rows g b
  let o := commitSplitStage0 g fun i =>
    splitRowWith privateColumnHash (pubSalt i.val) (b.salt i.val) (rows i.val)
  (o, ⟨rows, b.salt, o.tree⟩)

@[expose] def splitStage0 (g : Geometry) (b : Bank) (pubSalt : Nat → Digest384) : SplitStage0 g :=
  (prepareSplitStage0 g b pubSalt).1

@[expose] def splitOracle (g : Geometry) (b : Bank) (pubSalt : Nat → Digest384) : Oracle :=
  (prepareSplitStage0 g b pubSalt).2

structure PublicColumnShare (N : Nat) where
  seat : Fin N
  leaf : SplitStage0Leaf
  path : SteinerMultiproof384

@[expose] def publicSample (seats : Seats g N) (s : PublicColumnShare N) : W × W :=
  (samplePoint g (seats.row s.seat).val, s.leaf.col0)

@[expose] def issuedPublicColumn (seats : Seats g N) (o : SplitStage0 g)
    (j : Fin N) : PublicColumnShare N :=
  ⟨j, o.leaf (seats.row j), packSteiner384 o.tree #[(seats.row j).val]⟩

@[expose] def verifyPublicColumnShare (seats : Seats g N) (root : Digest384)
    (s : PublicColumnShare N) : Bool :=
  decide (g.col.val = 0) &&
    checkSteiner384 (g.n+g.rate) #[(seats.row s.seat).val] root #[s.leaf.digest] s.path

/-- A full opening recomputes both branches, then checks the very same path. -/
@[expose] def verifySplitFullRow (seats : Seats g N) (root : Digest384)
    (j : Fin N) (pubSalt privSalt : Digest384) (r : Payload) (path : SteinerMultiproof384) :
    Bool :=
  Scaled.fits 2 r && r.all (Scaled.fits (2^g.k)) &&
    verifyPublicColumnShare seats root ⟨j, splitRowWith privateColumnHash pubSalt privSalt r, path⟩

private theorem splitLeaves_get (o : SplitStage0 g) (i : Fin (2^(g.n+g.rate))) :
    (splitLeaves g o.leaf).getD i.val default = (o.leaf i).digest := by
  have hit : i.val < (splitLeaves g o.leaf).size := by
    rw [splitLeaves, Array.size_ofFn]
    exact i.isLt
  rw [Array.getD, dite_eq_left hit]
  exact Array.getElem_ofFn _

theorem issuedPublicColumn_verifies (seats : Seats g N) (o : SplitStage0 g) (j : Fin N)
    (cap : g.n + g.rate + 1 ≤ 64) (col : g.col.val = 0) :
    verifyPublicColumnShare seats o.tree.root (issuedPublicColumn seats o j) = true := by
  let i := seats.row j
  let leaves := splitLeaves g o.leaf
  have sz : leaves.size = 2^(g.n+g.rate) := Array.size_ofFn
  have one : #[i.val].map (fun x => leaves.getD x default) = #[(o.leaf i).digest] := by
    apply Array.toList_inj.mp
    simp only [Array.toList_map, List.map_cons, List.map_nil]
    exact congrArg (fun x => [x]) (splitLeaves_get o i)
  have ok := checkSteiner384_packSteiner384 leaves _ sz (by omega) #[i.val]
    (by simp) (by rw [sz]; simp [Steiner384.ordered])
  rw [one, ← buildFlatMerkle384_root leaves _ sz] at ok
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true col, ?_⟩
  change checkSteiner384 _ #[i.val] o.tree.root #[(o.leaf i).digest]
    (packSteiner384 o.tree #[i.val]) = true
  rw [o.built]
  exact ok

theorem splitStage0_full_verifies (seats : Seats g N) (b : Bank) (pubSalt : Nat → Digest384)
    (j : Fin N) (cap : g.n + g.rate + 1 ≤ 64) (col : g.col.val = 0) :
    let o := splitStage0 g b pubSalt
    let i := (seats.row j).val
    verifySplitFullRow seats o.tree.root j (pubSalt i) (b.salt i) ((b.stage g).row i)
      (issuedPublicColumn seats o j).path = true := by
  intro o i
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_, issuedPublicColumn_verifies seats o j cap col⟩
  simp [Scaled.fits_iff, Bank.stage, oracleSalted, Scaled.slices]

/-- Each alternative concerns the specific public preimages, the ordered
branch pair, or an actual compression call in the two traversals. -/
def SplitOpeningCollision (seats : Seats g N) (o : SplitStage0 g)
    (s : PublicColumnShare N) : Prop :=
  let a := s.leaf
  let b := o.leaf (seats.row s.seat)
  (a.publicWords ≠ b.publicWords ∧ a.publicHash = b.publicHash) ∨
  ((a.publicHash ≠ b.publicHash ∨ a.privBranchDigest ≠ b.privBranchDigest) ∧
    a.digest = b.digest) ∨
  CollisionBetween keccakCompress384 o.tree.calls
    (steiner384Calls keccakCompress384 o.tree.root #[a.digest] s.path)

private theorem publicWords_col0 (a b : SplitStage0Leaf)
    (e : a.publicWords = b.publicWords) : a.col0 = b.col0 := by
  have h := congrArg Array.toList e
  simp only [SplitStage0Leaf.publicWords, List.toList_toArray, List.cons.injEq, true_and] at h
  have eq := (salted_row_encoding_inj 0 a.pubColSalt b.pubColSalt [[a.col0]] [[b.col0]]
    rfl (by simp) (by simp) (by simpa using h)).2
  simpa using eq

/-- Two split leaves with one digest carry the same public words and private-branch digest,
or they exhibit a collision of the public leaf hash or of the branch compression. -/
private theorem split_leaf_cases (a b : SplitStage0Leaf) (pair : a.digest = b.digest) :
    (a.publicWords = b.publicWords ∧ a.privBranchDigest = b.privBranchDigest) ∨
    (a.publicWords ≠ b.publicWords ∧ a.publicHash = b.publicHash) ∨
    ((a.publicHash ≠ b.publicHash ∨ a.privBranchDigest ≠ b.privBranchDigest) ∧
      a.digest = b.digest) := by
  by_cases pub : a.publicHash = b.publicHash
  · by_cases priv : a.privBranchDigest = b.privBranchDigest
    · by_cases same : a.publicWords = b.publicWords
      · exact .inl ⟨same, priv⟩
      · exact .inr (.inl ⟨same, pub⟩)
    · exact .inr (.inr ⟨.inr priv, pair⟩)
  · exact .inr (.inr ⟨.inl pub, pair⟩)

/-- A path accepted at the split root, for any number of ordered indices, binds the claimed
leaf digest at every position to the committed leaf at that position's index, up to a
compression collision between the recorded tree and the path traversal. -/
private theorem split_path_binds (o : SplitStage0 g) (is : List Nat) (leaves : Array Digest384)
    (path : SteinerMultiproof384)
    (ok : checkSteiner384 (g.n+g.rate) is.toArray o.tree.root leaves path = true)
    (k : Nat) (hk : k < is.length) (hi : is[k] < 2^(g.n+g.rate)) :
    leaves.getD k default = (o.leaf ⟨is[k], hi⟩).digest ∨
    CollisionBetween keccakCompress384 o.tree.calls
      (steiner384Calls keccakCompress384 o.tree.root leaves path) := by
  by_cases pair : leaves.getD k default = (o.leaf ⟨is[k], hi⟩).digest
  · exact .inl pair
  · right
    rw [o.built] at ok ⊢
    refine checkSteiner384_binding_pointed (splitLeaves g o.leaf) leaves (g.n+g.rate)
      is.toArray path Array.size_ofFn ok k (by rw [List.size_toArray]; exact hk) ?_
    intro same
    exact pair (same.trans (splitLeaves_get o ⟨is[k], hi⟩))

/-- Up to the three collision alternatives, a verified share carries the public words and
the private-branch digest of the committed leaf. -/
private theorem verified_split_leaf (seats : Seats g N) (o : SplitStage0 g)
    (s : PublicColumnShare N) (ok : verifyPublicColumnShare seats o.tree.root s = true) :
    (s.leaf.publicWords = (o.leaf (seats.row s.seat)).publicWords ∧
      s.leaf.privBranchDigest = (o.leaf (seats.row s.seat)).privBranchDigest) ∨
    SplitOpeningCollision seats o s := by
  let i := seats.row s.seat
  rcases split_path_binds o [i.val] #[s.leaf.digest] s.path (Bool.and_eq_true_iff.mp ok).2
      0 (Nat.zero_lt_one) i.isLt with pair | collision
  · have pair : s.leaf.digest = (o.leaf i).digest := pair
    rcases split_leaf_cases s.leaf (o.leaf i) pair with same | words | branch
    · exact .inl same
    · exact .inr (.inl words)
    · exact .inr (.inr (.inl branch))
  · exact .inr (.inr (.inr collision))

theorem verified_public_column (seats : Seats g N) (o : SplitStage0 g) (s : PublicColumnShare N)
    (ok : verifyPublicColumnShare seats o.tree.root s = true) :
    s.leaf.col0 = (o.leaf (seats.row s.seat)).col0 ∨ SplitOpeningCollision seats o s :=
  (verified_split_leaf seats o s ok).imp_left fun h => publicWords_col0 _ _ h.1

/-- Two distinct private preimages, salt included, with one private-branch digest. -/
def SplitPrivateCollision (g : Geometry) (b : Bank) (i : Nat) (privSalt : Digest384)
    (r : Payload) : Prop :=
  (limbsDigest privSalt ++ (privateColumns r).flatMap Scaled.limbs) ≠
    (limbsDigest (b.salt i) ++ (privateColumns ((b.stage g).row i)).flatMap Scaled.limbs) ∧
  privateColumnHash privSalt (privateColumns r) =
    privateColumnHash (b.salt i) (privateColumns ((b.stage g).row i))

private theorem singletons_flat (xs : List W) :
    ((xs.map fun x => [x]).flatMap fun u => u.flatMap Scaled.limbs) = xs.flatMap Scaled.limbs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, ih]

private theorem singletons_inj : ∀ (xs ys : List W),
    (xs.map fun x => [x]) = (ys.map fun x => [x]) → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq, and_true] at h
    rw [h.1, singletons_inj xs ys h.2]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- Two rows of the pinned shape with one public word and one private tail are one row. -/
private theorem split_row_ext (k : Nat) (r row : Payload)
    (hr : r.length = 2) (hk : ∀ u ∈ r, u.length = 2^k)
    (hrow : row.length = 2) (hrk : ∀ u ∈ row, u.length = 2^k)
    (col : Scaled.atRow (r.headD []) 0 = Scaled.atRow (row.headD []) 0)
    (priv : privateColumns r = privateColumns row) : r = row := by
  have pos := Nat.two_pow_pos k
  rcases r with _ | ⟨u, _ | ⟨v, _ | ⟨_, _⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hr <;> try omega
  rcases row with _ | ⟨u', _ | ⟨v', _ | ⟨_, _⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hrow <;> try omega
  have lu := hk u (by simp)
  have lu' := hrk u' (by simp)
  rcases u with _ | ⟨x, xs⟩
  · simp only [List.length_nil] at lu
    omega
  rcases u' with _ | ⟨x', xs'⟩
  · simp only [List.length_nil] at lu'
    omega
  simp only [privateColumns, List.headD_cons, List.tail_cons, List.flatten_cons,
    List.flatten_nil, List.append_nil] at priv
  have lens : xs.length = xs'.length := by
    simp only [List.length_cons] at lu lu'
    omega
  obtain ⟨tail, mask⟩ := List.append_inj priv lens
  have head : x = x' := col
  rw [head, tail, mask]

/-- A row of the pinned shape whose split leaf carries the public words and the
private-branch digest of the committed leaf at index `i` is the committed row under the
committed private salt, or two distinct private preimages have one private-branch digest.
The public salts of the two leaves play no part. -/
private theorem split_row_of_leaf (g : Geometry) (b : Bank) (i : Nat)
    (ps cps qs : Digest384) (r : Payload)
    (shape : (Scaled.fits 2 r && r.all (Scaled.fits (2^g.k))) = true)
    (words : (splitRowWith privateColumnHash ps qs r).publicWords =
      (splitRowWith privateColumnHash cps (b.salt i) ((b.stage g).row i)).publicWords)
    (digest : (splitRowWith privateColumnHash ps qs r).privBranchDigest =
      (splitRowWith privateColumnHash cps (b.salt i) ((b.stage g).row i)).privBranchDigest) :
    (r = (b.stage g).row i ∧ qs = b.salt i) ∨ SplitPrivateCollision g b i qs r := by
  let row := (b.stage g).row i
  obtain ⟨two, wide⟩ := Bool.and_eq_true_iff.mp shape
  by_cases pre : (limbsDigest qs ++ (privateColumns r).flatMap Scaled.limbs) =
      (limbsDigest (b.salt i) ++ (privateColumns row).flatMap Scaled.limbs)
  · left
    have rowShape : (Scaled.fits 2 row && row.all (Scaled.fits (2^g.k))) = true := by
      simp [row, Scaled.fits_iff, Bank.stage, oracleSalted, Scaled.slices]
    obtain ⟨two', wide'⟩ := Bool.and_eq_true_iff.mp rowShape
    have hr := (Scaled.fits_iff _ _).mp two
    have hrow := (Scaled.fits_iff _ _).mp two'
    have hk : ∀ u ∈ r, u.length = 2^g.k := fun u hu =>
      (Scaled.fits_iff _ _).mp (List.all_eq_true.mp wide u hu)
    have hrk : ∀ u ∈ row, u.length = 2^g.k := fun u hu =>
      (Scaled.fits_iff _ _).mp (List.all_eq_true.mp wide' u hu)
    have col : Scaled.atRow (r.headD []) 0 = Scaled.atRow (row.headD []) 0 :=
      publicWords_col0 _ _ words
    have privLen : (privateColumns r).length = (privateColumns row).length := by
      have count (y : Payload) (hy : y.length = 2) (hyk : ∀ u ∈ y, u.length = 2^g.k) :
          (privateColumns y).length = 2^g.k - 1 + 2^g.k := by
        rcases y with _ | ⟨u, _ | ⟨v, _ | ⟨_, _⟩⟩⟩ <;>
          simp only [List.length_cons, List.length_nil] at hy <;> try omega
        have lu := hyk u (by simp)
        have lv := hyk v (by simp)
        simp only [privateColumns, List.headD_cons, List.tail_cons, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.length_append, List.length_tail, lu, lv]
      rw [count r hr hk, count row hrow hrk]
    obtain ⟨salt, same⟩ := salted_row_encoding_inj 0 qs (b.salt i)
      ((privateColumns r).map fun x => [x]) ((privateColumns row).map fun x => [x])
      (by rw [List.length_map, List.length_map, privLen]) (by simp) (by simp)
      (by rw [singletons_flat, singletons_flat]; exact pre)
    have priv : privateColumns r = privateColumns row := singletons_inj _ _ same
    exact ⟨split_row_ext g.k r row hr hk hrow hrk col priv, salt⟩
  · exact .inr ⟨pre, digest⟩

/-- **A full split opening is the committed row.** A row accepted by the full verifier against
the split root of a bank is that bank's row at the seat's index, unless the opening exhibits
one of the public collision alternatives or two distinct private preimages with one
private-branch digest. The public and the private salt need not be the committed ones for the
check to pass, so equality of the row is all that is claimed. -/
theorem verified_split_full_row (seats : Seats g N) (b : Bank) (pubSalt : Nat → Digest384)
    (j : Fin N) (ps qs : Digest384) (r : Payload) (path : SteinerMultiproof384)
    (ok : verifySplitFullRow seats (splitStage0 g b pubSalt).tree.root j ps qs r path = true) :
    r = (b.stage g).row (seats.row j).val ∨
    SplitOpeningCollision seats (splitStage0 g b pubSalt)
      ⟨j, splitRowWith privateColumnHash ps qs r, path⟩ ∨
    SplitPrivateCollision g b (seats.row j).val qs r := by
  let i := (seats.row j).val
  obtain ⟨shape, share⟩ := Bool.and_eq_true_iff.mp ok
  rcases verified_split_leaf seats (splitStage0 g b pubSalt)
      ⟨j, splitRowWith privateColumnHash ps qs r, path⟩ share with ⟨words, digest⟩ | bad
  · rcases split_row_of_leaf g b i ps (pubSalt i) qs r shape words digest with same | priv
    · exact .inl same.1
    · exact .inr (.inr priv)
  · exact .inr (.inl bad)

theorem splitStage0_projection_exact {p : Packing} {d : Diff} {b : Bank}
    (h : Coupled g p d b) (col : g.col.val = 0) (pubSalt : Nat → Digest384)
    (i : Fin (2^(g.n+g.rate))) :
    ((splitStage0 g b pubSalt).leaf i).col0 =
      Scaled.mle (cosetPoint g.n g.rate i.val) (stateDiffSubcube d p.pad) := by
  rw [← zoda_subcube_projection_exact h i.val i.isLt]
  change Scaled.atRow (((b.stage g).row i.val).headD []) 0 =
    Scaled.answer [gf192One] (Lin.point g.k g.col.val) ((b.stage g).row i.val)
  rw [col]
  have read (xs ys : List W) :
      Scaled.atRow xs 0 = Scaled.answer [gf192One] (Lin.point g.k 0) [xs,ys] := by
    simp only [Scaled.answer, List.map_cons, List.map_nil, Scaled.dot,
      Lin.mle_point _ _ _ (Nat.two_pow_pos g.k)]
    exact ((gf192RingModel.add_zero _).trans (gf192RingModel.one_mul _)).symm
  exact read _ _

/-- Constructive hiding for a private branch *modeled as a permutation in
the salt*. The two inverse laws are explicit, separate from collision
resistance. No such permutation claim is made for truncated Keccak.
For independent uniform private salts, relabeling the entire salt tape
preserves the complete public view, including the root and all sibling paths. -/
theorem splitColumnShare_hides_private_columns (g : Geometry)
    (H : Digest384 → List W → Digest384) (undo : List W → Digest384 → Digest384)
    (left : ∀ x s, undo x (H s x) = s) (right : ∀ x u, H (undo x u) x = u)
    (pubSalt : Fin (2^(g.n+g.rate)) → Digest384)
    (a b : Fin (2^(g.n+g.rate)) → Payload)
    (same : ∀ i, Scaled.atRow ((a i).headD []) 0 = Scaled.atRow ((b i).headD []) 0) :
    let Tape := Fin (2^(g.n+g.rate)) → Digest384
    ∃ f rev : Tape → Tape, (∀ s, rev (f s) = s) ∧ (∀ s, f (rev s) = s) ∧
      ∀ s, (commitSplitStage0 g fun i => splitRowWith H (pubSalt i) (s i) (a i)) =
        (commitSplitStage0 g fun i => splitRowWith H (pubSalt i) (f s i) (b i)) := by
  intro Tape
  let move (u v : Fin (2^(g.n+g.rate)) → Payload) (s : Tape) (i : Fin (2^(g.n+g.rate))) :=
    undo (privateColumns (v i)) (H (s i) (privateColumns (u i)))
  refine ⟨move a b, move b a, ?_, ?_, ?_⟩
  · intro s
    funext i
    unfold move
    rw [right, left]
  · intro s
    funext i
    unfold move
    rw [right, left]
  · intro s
    apply congrArg (commitSplitStage0 g)
    funext i
    simp only [splitRowWith, move, same i, right]

private def swapPayload (a b x : List W) :=
  if x = b then a else if x = a then b else x

private theorem swapPayload_twice (a b x : List W) :
    swapPayload a b (swapPayload a b x) = x := by
  by_cases ea : x = a
  · subst x
    by_cases e : a = b <;> simp [swapPayload, e]
  by_cases eb : x = b
  · subst x
    simp [swapPayload, Ne.symm ea]
  simp [swapPayload, ea, eb]

/-- Ideal private hash with distinct hidden salts. Relabel the entire
oracle table by an involution. It fixes all queries outside the hidden
salts and preserves every public leaf, root and path simultaneously.
The inverse index is a proof witness for the salt assignment. It is
never transmitted. This coupling does not assert a property of Keccak. -/
theorem splitColumnShare_ideal_coupling (g : Geometry)
    (pub priv : Fin (2^(g.n+g.rate)) → Digest384)
    (index : Digest384 → Option (Fin (2^(g.n+g.rate))))
    (unique : ∀ i, index (priv i) = some i)
    (a b : Fin (2^(g.n+g.rate)) → Payload)
    (same : ∀ i, Scaled.atRow ((a i).headD []) 0 = Scaled.atRow ((b i).headD []) 0) :
    let Hash := Digest384 → List W → Digest384
    ∃ changeTable : Hash → Hash, (∀ H, changeTable (changeTable H) = H) ∧
      (∀ H s, (∀ i, s ≠ priv i) → changeTable H s = H s) ∧
      ∀ H, (commitSplitStage0 g fun i => splitRowWith H (pub i) (priv i) (a i)) =
        (commitSplitStage0 g fun i => splitRowWith (changeTable H) (pub i) (priv i) (b i)) := by
  intro Hash
  let swap (s : Digest384) (x : List W) :=
    match index s with
    | none => x
    | some i => if s = priv i then swapPayload (privateColumns (a i)) (privateColumns (b i)) x
        else x
  let move (H : Hash) (s : Digest384) (x : List W) := H s (swap s x)
  refine ⟨move, ?_, ?_, ?_⟩
  · intro H
    funext s x
    cases h : index s with
    | none => simp only [move, swap, h]
    | some i =>
      by_cases hs : s = priv i <;> simp only [move, swap, h, hs, unique, ↓reduceIte, swapPayload_twice]
  · intro H s ne
    funext x
    cases h : index s <;> simp only [move, swap, h, ne, ↓reduceIte]
  · intro H
    apply congrArg (commitSplitStage0 g)
    funext i
    simp only [splitRowWith, move, swap, unique, swapPayload, same i, ↓reduceIte]

/-- The leaf digests claimed by a full opening, in query order. Each public salt is the
verifier's own, read at the queried index. -/
@[expose] def splitLeafDigests (pubSalt : Nat → Digest384) (is : List Nat) (a : Opening) :
    Array Digest384 :=
  ((is.zipWith (fun i t => (pubSalt i, t)) a.salts).zipWith
    (fun st r => (splitRowWith privateColumnHash st.1 st.2 r).digest) a.rows).toArray

/-- Full WHIR queries require both salts. The public salt schedule is
fixed by the caller. Only the full verifier sees the private salts. -/
@[expose] def authenticSplit (g : Geometry) (pubSalt : Nat → Digest384)
    (root : Digest384) (is : List Nat) (a : Opening) : Bool :=
  Scaled.fits is.length a.rows && Scaled.fits is.length a.salts &&
    (a.rows.all fun r => Scaled.fits 2 r && r.all (Scaled.fits (2^g.k))) &&
    checkSteiner384 (g.n+g.rate) is.toArray root (splitLeafDigests pubSalt is a) a.path

theorem authenticSplit_reveal (g : Geometry) (b : Bank) (pubSalt : Nat → Digest384)
    (is : List Nat) (cap : g.n + g.rate + 1 ≤ 64) (ne : 0 < is.length)
    (ord : Steiner384.ordered (2^(g.n+g.rate)) 0 is = true) :
    authenticSplit g pubSalt (splitStage0 g b pubSalt).tree.root is
      (reveal (splitOracle g b pubSalt) is) = true := by
  let o := splitStage0 g b pubSalt
  let leaves := splitLeaves g o.leaf
  have size : leaves.size = 2^(g.n+g.rate) := Array.size_ofFn
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp [reveal, Scaled.fits_iff, splitOracle, prepareSplitStage0, splitStage0Rows, Scaled.slices]
  · have paths := checkSteiner384_packSteiner384 leaves _ size (by omega) is.toArray
      (by rwa [List.size_toArray]) (by rwa [size, List.toList_toArray])
    rw [← buildFlatMerkle384_root leaves _ size] at paths
    suffices ((is.zipWith (fun i t => (pubSalt i, t)) (is.map b.salt)).zipWith
        (fun st r => (splitRowWith privateColumnHash st.1 st.2 r).digest)
          (is.map (splitStage0Rows g b))).toArray =
        is.toArray.map (fun i => leaves.getD i default) by
      rw [← this] at paths
      exact paths
    apply Array.toList_inj.mp
    simp only [Array.toList_map, List.zipWith_map_right, List.zipWith_map_left, List.zipWith_self]
    apply List.map_congr_left
    intro i hi
    exact (splitLeaves_get o ⟨i, Scaled384.ordered_lt ord i hi⟩).symm

/-- Actual WHIR shift queries and a public custody opening authenticate
against a single split commitment. The flat format has a different root. -/
theorem splitStage0_same_root (seats : Seats g N) (j : Fin N) (b : Bank)
    (pubSalt : Nat → Digest384) (q : Nat) (seed childRoot : Digest384)
    (msgs : Scaled.Rounds) (folded : Tab) (cap : g.n + g.rate + 1 ≤ 64)
    (col : g.col.val = 0) (budget : 0 < q) :
    let o := splitStage0 g b pubSalt
    let count := stageCount g.n g.rate q
    let a := makeStage g.n g.rate count seed msgs (splitOracle g b pubSalt) folded childRoot
    authenticSplit g pubSalt o.tree.root (indices g.n g.rate count seed a.root a.ood)
        a.opening = true ∧
      verifyPublicColumnShare seats o.tree.root (issuedPublicColumn seats o j) = true := by
  intro o count a
  obtain ⟨pos,fit⟩ := stageCount_fit budget g.n g.rate
  refine ⟨?_, issuedPublicColumn_verifies seats o j cap col⟩
  exact authenticSplit_reveal g b pubSalt (indices g.n g.rate count seed a.root a.ood)
    cap (by rw [indices_length]; exact pos) (indices_ordered_le pos fit _ _ _)

private theorem splitLeafDigests_get (pubSalt : Nat → Digest384) (is : List Nat) (a : Opening)
    (k : Nat) (hk : k < is.length) (hs : k < a.salts.length) (hr : k < a.rows.length) :
    (splitLeafDigests pubSalt is a).getD k default =
      (splitRowWith privateColumnHash (pubSalt is[k]) a.salts[k] a.rows[k]).digest := by
  have hit : k < (splitLeafDigests pubSalt is a).size := by
    simp only [splitLeafDigests, List.size_toArray, List.length_zipWith]
    omega
  rw [show (splitLeafDigests pubSalt is a).getD k default = (splitLeafDigests pubSalt is a)[k] by
    rw [Array.getD, dite_eq_left hit]; rfl]
  simp only [splitLeafDigests, List.getElem_toArray, List.getElem_zipWith]

/-- The hash alternatives at one queried position of a multi-index split opening, for the
claimed private salt `qs` and row `r` at index `i`: distinct public words with one public leaf
hash, a distinct ordered branch pair with one leaf digest, two distinct private preimages
with one private-branch digest, or a compression collision between the recorded tree and the
traversal of the multi-index path. Every input is read off the opening or the commitment. -/
def SplitQueryCollision (g : Geometry) (b : Bank) (pubSalt : Nat → Digest384)
    (is : List Nat) (a : Opening) (i : Nat) (qs : Digest384) (r : Payload) : Prop :=
  let o := splitStage0 g b pubSalt
  let claimed := splitRowWith privateColumnHash (pubSalt i) qs r
  let committed := splitRowWith privateColumnHash (pubSalt i) (b.salt i) (splitStage0Rows g b i)
  (claimed.publicWords ≠ committed.publicWords ∧ claimed.publicHash = committed.publicHash) ∨
  ((claimed.publicHash ≠ committed.publicHash ∨
      claimed.privBranchDigest ≠ committed.privBranchDigest) ∧
    claimed.digest = committed.digest) ∨
  SplitPrivateCollision g b i qs r ∨
  CollisionBetween keccakCompress384 o.tree.calls
    (steiner384Calls keccakCompress384 o.tree.root (splitLeafDigests pubSalt is a) a.path)

/-- **A multi-index split opening is the committed rows and private salts.** An opening the
full verifier accepts against the split root of a bank has one row and one private salt per
queried index, and at every position the row is the bank's encoded row and the salt is the
bank's private salt at that index, unless that position exhibits one of the four hash
alternatives. The check itself forces the indices to be nonempty, strictly increasing and in
range, so no premise on them is needed. The public salt of each leaf is the verifier's, which
is why the private salt is pinned here and not in the single-row opening. -/
theorem authenticSplit_sound (g : Geometry) (b : Bank) (pubSalt : Nat → Digest384)
    (is : List Nat) (a : Opening)
    (ok : authenticSplit g pubSalt (splitStage0 g b pubSalt).tree.root is a = true) :
    ∃ (rows : a.rows.length = is.length) (salts : a.salts.length = is.length),
      ∀ (k : Nat) (hk : k < is.length),
        (a.rows[k]'(Nat.lt_of_lt_of_eq hk rows.symm) = splitStage0Rows g b is[k] ∧
          a.salts[k]'(Nat.lt_of_lt_of_eq hk salts.symm) = b.salt is[k]) ∨
        SplitQueryCollision g b pubSalt is a is[k]
          (a.salts[k]'(Nat.lt_of_lt_of_eq hk salts.symm))
          (a.rows[k]'(Nat.lt_of_lt_of_eq hk rows.symm)) := by
  obtain ⟨shape, path⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨lens, wide⟩ := Bool.and_eq_true_iff.mp shape
  obtain ⟨nrows, nsalts⟩ := Bool.and_eq_true_iff.mp lens
  have rows : a.rows.length = is.length := (Scaled.fits_iff _ _).mp nrows
  have salts : a.salts.length = is.length := (Scaled.fits_iff _ _).mp nsalts
  refine ⟨rows, salts, fun k hk => ?_⟩
  have hr : k < a.rows.length := Nat.lt_of_lt_of_eq hk rows.symm
  have hs : k < a.salts.length := Nat.lt_of_lt_of_eq hk salts.symm
  have hi : is[k] < 2^(g.n+g.rate) :=
    Scaled384.ordered_lt (Scaled384.ordered_of_check path) _ (List.getElem_mem hk)
  rcases split_path_binds (splitStage0 g b pubSalt) is _ a.path path k hk hi with pair | tree
  · rw [splitLeafDigests_get pubSalt is a k hk hs hr] at pair
    rcases split_leaf_cases _ _ pair with ⟨words, digest⟩ | words | branch
    · rcases split_row_of_leaf g b is[k] (pubSalt is[k]) (pubSalt is[k]) a.salts[k] a.rows[k]
          (List.all_eq_true.mp wide _ (List.getElem_mem hr)) words digest with same | priv
      · exact .inl same
      · exact .inr (.inr (.inr (.inl priv)))
    · exact .inr (.inl words)
    · exact .inr (.inr (.inl branch))
  · exact .inr (.inr (.inr (.inr tree)))

/-- **Split shift queries answer with the committed fold.** For an opening the full verifier
accepts against the split root, the reduced evaluation of every opened row is the fold of the
bank's two tables at that row's coset point, unless some private salt of the opening exhibits
a hash alternative at that row. This is the split-root counterpart of the answer theorem for
the flat salted oracle, in the form the stage verifier consumes. -/
theorem authenticSplit_answer (g : Geometry) (b : Bank) (pubSalt : Nat → Digest384)
    (cs rs : List W) (hk : rs.length = g.k) (is : List Nat) (a : Opening)
    (ok : authenticSplit g pubSalt (splitStage0 g b pubSalt).tree.root is a = true)
    (i : Nat) (r : Payload) (mem : (i,r) ∈ is.zip a.rows) :
    Scaled.answer cs rs r = Scaled.mle (cosetPoint g.n g.rate i)
      (rs.foldl (fun f x => Scaled.bind x f) (Scaled.weighted cs [b.wit,b.mask])) ∨
    ∃ qs ∈ a.salts, SplitQueryCollision g b pubSalt is a i qs r := by
  obtain ⟨rows, salts, sound⟩ := authenticSplit_sound g b pubSalt is a ok
  obtain ⟨j, hj, eq⟩ := List.getElem_of_mem mem
  rw [List.getElem_zip, Prod.mk.injEq] at eq
  rw [List.length_zip, Nat.lt_min] at hj
  obtain ⟨rfl, rfl⟩ := eq
  have hi : is[j] < 2^(g.n+g.rate) :=
    Scaled384.ordered_lt (Scaled384.ordered_of_check (Bool.and_eq_true_iff.mp ok).2) _
      (List.getElem_mem hj.1)
  rcases sound j hj.1 with same | bad
  · left
    rw [same.1]
    exact answer_eq_salted g.k g.n g.rate b.salt cs rs [b.wit,b.mask] hk is[j] hi
  · exact .inr ⟨_, List.getElem_mem _, bad⟩

/-- The shift queries of one WHIR stage against a split root. Whatever opening the full
verifier accepts for the scheduled indices has exactly the scheduled number of rows, and each
answer is the committed fold at its coset point or names a hash alternative. -/
theorem splitStage0_shift_answers (g : Geometry) (b : Bank) (pubSalt : Nat → Digest384)
    (q : Nat) (seed root : Digest384) (ood : W) (cs rs : List W) (hk : rs.length = g.k)
    (a : Opening) :
    let count := stageCount g.n g.rate q
    let is := indices g.n g.rate count seed root ood
    authenticSplit g pubSalt (splitStage0 g b pubSalt).tree.root is a = true →
    a.rows.length = count ∧ a.salts.length = count ∧
    ∀ i r, (i,r) ∈ is.zip a.rows →
      Scaled.answer cs rs r = Scaled.mle (cosetPoint g.n g.rate i)
        (rs.foldl (fun f x => Scaled.bind x f) (Scaled.weighted cs [b.wit,b.mask])) ∨
      ∃ qs ∈ a.salts, SplitQueryCollision g b pubSalt is a i qs r := by
  intro count is ok
  obtain ⟨rows, salts, _⟩ := authenticSplit_sound g b pubSalt is a ok
  exact ⟨rows.trans (indices_length _ _ _ _ _ _), salts.trans (indices_length _ _ _ _ _ _),
    fun i r mem => authenticSplit_answer g b pubSalt cs rs hk is a ok i r mem⟩

@[expose] def issued (seats : Seats g N) (b : Bank) (j : Fin N) : Share N :=
  ⟨j, reveal (b.stage g) [(seats.row j).val]⟩

theorem issued_verifies (seats : Seats g N) (b : Bank) (j : Fin N)
    (cap : g.n + g.rate + 1 ≤ 64) :
    verifySeat seats (b.stage g).tree.root (issued seats b j) = true := by
  exact authentic_reveal_salted g.k g.n g.rate b.salt [b.wit,b.mask]
    [(seats.row j).val] (by omega) (by simp)
    (by simp [Steiner384.ordered])

/-- Both failure branches use only the recorded salt, leaf and compression
inputs from this particular oracle and this particular opening. -/
def OpeningCollision (seats : Seats g N) (b : Bank) (s : Share N) : Prop :=
  let o := b.stage g
  let i := (seats.row s.seat).val
  let a := s.opening
  let r := a.rows.headD []
  (∃ t ∈ a.salts,
    (limbsDigest t ++ (r.flatMap fun u => u.flatMap Scaled.limbs)) ≠
      (limbsDigest (o.salt i) ++ ((o.row i).flatMap fun u => u.flatMap Scaled.limbs)) ∧
    rowHashSalted t r = rowHashSalted (o.salt i) (o.row i)) ∨
  CollisionBetween keccakCompress384 o.tree.calls
    (steiner384Calls keccakCompress384 o.tree.root (leafDigests a) a.path)

theorem verified_symbol {p : Packing} {d : Diff} {b : Bank} (h : Coupled g p d b)
    (seats : Seats g N) (s : Share N)
    (ok : verifySeat seats (b.stage g).tree.root s = true) :
    symbol g (s.opening.rows.headD []) =
      Scaled.mle (cosetPoint g.n g.rate (seats.row s.seat).val) (stateDiffSubcube d p.pad) ∨
    OpeningCollision seats b s := by
  let i := (seats.row s.seat).val
  have nrows : s.opening.rows.length = 1 :=
    (Scaled.fits_iff _ _).mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1
  have mem : (i,s.opening.rows.headD []) ∈ [i].zip s.opening.rows := by
    cases e : s.opening.rows with
    | nil => simp [e] at nrows
    | cons r rs => exact List.Mem.head _
  exact (authentic_answer_salted g.k g.n g.rate b.salt [gf192One] _
    [b.wit,b.mask] (Lin.point_length g.k g.col.val) [i] s.opening ok i _ mem).imp_left
      (fun he => he.trans (select_column h i))

/-- An honestly issued row needs no hash assumption. For a different
opening the authentication proof reduces the failure to a concrete collision. -/
def Honest (seats : Seats g N) (b : Bank) (ss : List (Share N)) : Prop :=
  ∀ s ∈ ss, s.opening = (issued seats b s.seat).opening ∨ ¬ OpeningCollision seats b s

private theorem recover_interpolant (ps : List (W × W)) (p : List W) (k : Nat)
    (nd : (ps.map Prod.fst).Nodup) (many : k ≤ ps.length) (len : p.length = k)
    (clean : ∀ q ∈ ps, q.2 = evalPoly q.1 p) : interpPolyFast (ps.take k) = p := by
  rw [interpPolyFast_eq]
  have distinct : ((ps.take k).map Prod.fst).Nodup := by
    rw [List.map_take]
    exact List.Pairwise.take nd
  apply evalPoly_unique_of_nodup ((ps.take k).map Prod.fst) _ _
    (by rw [interpPoly_length, List.length_map])
    (by rw [List.length_map, List.length_take_of_le many, len]) distinct
  intro x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  exact (evalPoly_interpPoly _ distinct q hq).trans (clean q (List.mem_of_mem_take hq))

/-- Both erasure and error repair re-evaluate on block zero and invert
the shifted LCH transform once, before the caller reads individual words. -/
@[expose] def recoveredBlock (g : Geometry) (p : List W) : Scaled.Prepared W :=
  inverseCosetBuffer g.n g.rate 0 (fun j => evalPoly (samplePoint g j) p)

private theorem recoveredBlock_exact (g : Geometry) (f : Tab) (cap : g.n + g.rate + 1 ≤ 64)
    (i : Nat) (hi : i < 2^g.n) : (recoveredBlock g (codeCoeffs g.n f)).read i = f i := by
  apply inverseCoset_of_agreement g.n g.rate 0 (fun j =>
    evalPoly (samplePoint g j) (codeCoeffs g.n f)) f _ i hi
  intro j hj
  rw [Nat.mul_zero, Nat.add_zero, evalPoly_codeCoeffs,
    cosetPoint_eq_deepPoint_exec g.n g.rate j cap (Nat.lt_of_lt_of_le hj
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right g.n g.rate)))]
  rfl

/-- Erasure decoding on any ordered list of samples. -/
@[expose] def decodeColumn (g : Geometry) (points : List (W × W)) : Tab :=
  (recoveredBlock g (interpPolyFast (points.take (2^g.n)))).read

theorem decodeColumn_exact (g : Geometry) (points : List (W × W)) (f : Tab)
    (cap : g.n + g.rate + 1 ≤ 64)
    (many : 2^g.n ≤ points.length) (nd : (points.map Prod.fst).Nodup)
    (correct : ∀ pt ∈ points, pt.2 = evalPoly pt.1 (codeCoeffs g.n f))
    (i : Nat) (hi : i < 2^g.n) : decodeColumn g points i = f i := by
  rw [decodeColumn, recover_interpolant points _ _ nd many (codeCoeffs_length _ _) correct]
  exact recoveredBlock_exact g f cap i hi

/-- The decoder receives no witness, source polynomial, pad schedule or diff. -/
@[expose] def reconstructStateDiffFromCustody (seats : Seats g N) (root : Digest384)
    (ss : List (Share N)) : Option Diff :=
  if verifyCustody seats root ss then
    some (readDiff g.n (decodeColumn g (ss.map (sample seats))))
  else none

theorem reconstructStateDiff_exact {p : Packing} {d : Diff} {b : Bank}
    (h : Coupled g p d b) (seats : Seats g N) (ss : List (Share N))
    (ok : verifyCustody seats (b.stage g).tree.root ss = true)
    (honest : Honest seats b ss) :
    reconstructStateDiffFromCustody seats (b.stage g).tree.root ss = some d := by
  rw [reconstructStateDiffFromCustody, ite_eq_left ok]
  obtain ⟨shape,auth⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨cap,_,_,many,nd⟩ := of_decide_eq_true shape
  apply congrArg some
  apply readDiff_exact g.n d p.pad _ (by omega) h.room
  apply decodeColumn_exact _ _ _ cap (by rwa [List.length_map]) nd
  intro pt hpt
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hpt
  rw [evalPoly_codeCoeffs]
  change symbol g _ = Scaled.mle (Scaled.deepPoint g.n
    (rsPoint ((seats.row s.seat).val + 2^(g.n+g.rate)))) _
  rw [← cosetPoint_eq_deepPoint_exec _ _ _ cap (seats.row s.seat).isLt]
  rcases honest s hs with issuedRow | safe
  · rw [issuedRow]
    exact zoda_subcube_projection_exact h _ (seats.row s.seat).isLt
  · exact (verified_symbol h seats s (List.all_eq_true.mp auth _ hs)).resolve_right safe

/-! ## Replay and holder paths -/

/-- The pre-state can be replayed from genesis and earlier diffs. A pre-root
alone does not supply unchanged leaves or sibling subtrees. -/
structure Transition (g : Geometry) (p : Packing) (b : Bank) (pre : Array Hash256)
    (d : Diff) (height : Nat) (preRoot postRoot : Hash256) : Prop where
  coupling : Coupled g p d b
  size : pre.size = 2^height
  sorted : canonical pre.size d = true
  before : merkleRoot (buildMerkleTree256 pre) = preRoot
  after : merkleRoot (buildMerkleTree256 (applyStateDiff pre d)) = postRoot

structure Escape where
  leaf : Hash256
  path : List MerkleStep256

@[expose] def replayEscape (decoded : Option Diff) (pre : Array Hash256)
    (preRoot postRoot : Hash256) (acctIdx : Nat) : Option Escape := do
  let d ← decoded
  guard (acctIdx < pre.size)
  guard (canonical pre.size d)
  guard (merkleRoot (buildMerkleTree256 pre) = preRoot)
  let post := applyStateDiff pre d
  let tree := buildMerkleTree256 post
  guard (merkleRoot tree = postRoot)
  return ⟨post.getD acctIdx zeroHash256, extractMerklePath256 tree acctIdx⟩

@[expose] def synthesizeHolderEscapePath (seats : Seats g N) (root : Digest384)
    (ss : List (Share N)) (pre : Array Hash256) (preRoot postRoot : Hash256)
    (acctIdx : Nat) : Option Escape :=
  replayEscape (reconstructStateDiffFromCustody seats root ss) pre preRoot postRoot acctIdx

private theorem path_indexed (nodes : Array Hash256) (h i : Nat) (hi : i < 2^h) :
    indexedPathOk i (extractPathAux nodes h (2^h+i)) = true := by
  induction h generalizing i with
  | zero =>
    rw [Nat.pow_zero] at hi
    simp [extractPathAux, indexedPathOk, show i = 0 by omega]
  | succ h ih =>
    rw [Nat.pow_succ] at hi ⊢
    simp only [extractPathAux, indexedPathOk, show (2^h*2+i)%2 = i%2 by omega,
      show (2^h*2+i)/2 = 2^h+i/2 by omega, beq_self_eq_true, Bool.true_and]
    exact ih (i/2) (by omega)

private theorem replayEscape_exact
    {p : Packing} {d : Diff} {b : Bank} {pre : Array Hash256}
    {height : Nat} {preRoot postRoot : Hash256}
    (tr : Transition g p b pre d height preRoot postRoot)
    (decoded : Option Diff) (recovered : decoded = some d)
    (acctIdx : Nat) (inRange : acctIdx < pre.size) :
    ∃ e, replayEscape decoded pre preRoot postRoot acctIdx =
        some e ∧
      e.leaf = (applyStateDiff pre d).getD acctIdx zeroHash256 ∧
      indexedPathOk acctIdx e.path = true ∧
      verifyMerklePath256 keccakCompress256 e.leaf postRoot e.path = true := by
  let post := applyStateDiff pre d
  have size : post.size = 2^height := (applyStateDiff_size pre d).trans tr.size
  have idx : acctIdx < post.size := by rw [size, ← tr.size]; exact inRange
  refine ⟨⟨post.getD acctIdx zeroHash256, extractMerklePath256 (buildMerkleTree256 post) acctIdx⟩,
    ?_, rfl, ?_, ?_⟩
  · simp [replayEscape, recovered,
      inRange, tr.sorted, tr.before, tr.after, guard, post]
  · dsimp only
    rw [extractMerklePath256, (buildMerkleTree256_spec post height size).1]
    exact path_indexed _ _ _ (by rwa [← size])
  · dsimp only
    rw [← tr.after, Array.getD, dite_eq_left idx]
    exact extractMerklePath256_verifies post height acctIdx size idx

/-- Replay depends on the decoded message. This also covers a received
word with erasures or errors away from a clean information set. -/
theorem escape_of_reconstruction
    {p : Packing} {d : Diff} {b : Bank} {pre : Array Hash256}
    {height : Nat} {preRoot postRoot : Hash256}
    (tr : Transition g p b pre d height preRoot postRoot)
    (seats : Seats g N) (ss : List (Share N))
    (root : Digest384)
    (recovered : reconstructStateDiffFromCustody seats root ss = some d)
    (acctIdx : Nat) (inRange : acctIdx < pre.size) :
    ∃ e, synthesizeHolderEscapePath seats root ss pre preRoot postRoot acctIdx =
        some e ∧
      e.leaf = (applyStateDiff pre d).getD acctIdx zeroHash256 ∧
      indexedPathOk acctIdx e.path = true ∧
      verifyMerklePath256 keccakCompress256 e.leaf postRoot e.path = true := by
  exact replayEscape_exact tr _ recovered acctIdx inRange

theorem zoda_custody_synthesizes_valid_escape_path
    {p : Packing} {d : Diff} {b : Bank} {pre : Array Hash256}
    {height : Nat} {preRoot postRoot : Hash256}
    (tr : Transition g p b pre d height preRoot postRoot)
    (seats : Seats g N) (ss : List (Share N))
    (ok : verifyCustody seats (b.stage g).tree.root ss = true)
    (honest : Honest seats b ss) (acctIdx : Nat) (inRange : acctIdx < pre.size) :
    ∃ e, synthesizeHolderEscapePath seats (b.stage g).tree.root ss pre preRoot postRoot acctIdx =
        some e ∧
      e.leaf = (applyStateDiff pre d).getD acctIdx zeroHash256 ∧
      indexedPathOk acctIdx e.path = true ∧
      verifyMerklePath256 keccakCompress256 e.leaf postRoot e.path = true := by
  exact escape_of_reconstruction tr seats ss _
    (reconstructStateDiff_exact tr.coupling seats ss ok honest) acctIdx inRange

/-- Specialization to the scheduled, salted, two-table circuit commitment.
The circuit producer has to lay its wires out in the indicated order. -/
@[expose] def circuitGeometry (s : CircuitDynamicStatement)
    (col : Fin (2^Scaled.width s.depth)) : Geometry :=
  ⟨Scaled.width s.depth, Scaled.remain s.depth, 2, col⟩

@[expose] def circuitBank (s : CircuitDynamicStatement) (w : CircuitDynamicWitness) : Bank :=
  ⟨(witnessBank s w).read, (maskBank s w).read, witnessSalts w 0⟩

/-- Public inputs in little-endian 64-bit limbs, without a digest reduction. -/
@[expose] def rootInputs (preRoot postRoot : Hash256) : Array W :=
  #[⟨preRoot.w0,preRoot.w1,preRoot.w2⟩, ⟨preRoot.w3,0,0⟩,
    ⟨postRoot.w0,postRoot.w1,postRoot.w2⟩, ⟨postRoot.w3,0,0⟩]

/-- A producer satisfying the public state relation obtains an accepted
circuit proof whose own root suffices for every holder. Verifier acceptance
by itself is not a proof of the layout or of state-transition semantics. -/
theorem circuit_escape (s : CircuitDynamicStatement) (w : CircuitDynamicWitness)
    (col : Fin (2^Scaled.width s.depth)) (p : Packing) (pre : Array Hash256)
    (d : Diff) (height : Nat) (preRoot postRoot : Hash256)
    (valid : ValidCircuitWitness s w = true)
    (pub : s.pubInputs = rootInputs preRoot postRoot)
    (tr : Transition (circuitGeometry s col) p (circuitBank s w) pre d height preRoot postRoot) :
    ∃ proof, proveCircuitDynamic384 s w = some proof ∧ verifyCircuitDynamic384 s proof = true ∧
      proof.root = commitCircuit384 s w ∧ s.pubInputs = rootInputs preRoot postRoot ∧
      ∀ (seats : Seats (circuitGeometry s col) N) (ss : List (Share N)),
        verifyCustody seats proof.root ss = true → Honest seats (circuitBank s w) ss →
        ∀ i < pre.size, ∃ e,
          synthesizeHolderEscapePath seats proof.root ss pre preRoot postRoot i = some e ∧
          e.leaf = (applyStateDiff pre d).getD i zeroHash256 ∧ indexedPathOk i e.path = true ∧
          verifyMerklePath256 keccakCompress256 e.leaf postRoot e.path = true := by
  obtain ⟨proof,hp,hr,hv⟩ := proveCircuitDynamic384_complete s w valid
  refine ⟨proof,hp,hv,hr,pub,?_⟩
  rw [hr]
  exact fun seats ss => zoda_custody_synthesizes_valid_escape_path tr seats ss

/-- Any distinct set of seats meeting both thresholds verifies when its
openings come from the packed oracle. No contiguity is required. -/
theorem issued_custody (seats : Seats g N) (b : Bank) (js : List (Fin N))
    (cap : g.n + g.rate + 1 ≤ 64)
    (distinct : js.Nodup) (stake : seats.threshold ≤ (js.map seats.stake).sum)
    (many : 2^g.n ≤ js.length) (rows : (js.map seats.row).Nodup) :
    verifyCustody seats (b.stage g).tree.root (js.map (issued seats b)) = true ∧
      Honest seats b (js.map (issued seats b)) := by
  have inject (a c : Fin (2^(g.n+g.rate))) (e : samplePoint g a.val = samplePoint g c.val) :
      a = c := by
    have lim : 2^(g.n+g.rate+1) ≤ 2^64 := Nat.pow_le_pow_right (by decide) cap
    rw [Nat.pow_succ] at lim
    have eq := rsPoint_injective _ _ (by have := a.isLt; omega : a.val + 2^(g.n+g.rate) < 2^64)
      (by have := c.isLt; omega : c.val + 2^(g.n+g.rate) < 2^64) e
    exact Fin.ext (Nat.add_right_cancel eq)
  constructor
  · apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      refine ⟨cap, ?_, ?_, ?_, ?_⟩
      · simpa only [List.map_map, Function.comp_def, issued, List.map_id_fun', id_eq] using distinct
      · rw [List.map_map]
        exact stake
      · rwa [List.length_map]
      · rw [List.map_map, List.map_map]
        apply List.pairwise_map.mpr
        exact (List.pairwise_map.mp rows).imp fun {a c} ne e => ne (inject _ _ e)
    · apply List.all_eq_true.mpr
      intro s hs
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hs
      exact issued_verifies seats b j cap
  · intro s hs
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hs
    exact Or.inl rfl

/-- Two updates, two disjoint segments, and eight nonconsecutive rows
from nine seats. The same proof works for modified and unchanged accounts. -/
theorem public_replay_example :
    let geom : Geometry := ⟨1,3,2,⟨1,by decide⟩⟩
    let plan : Packing := ⟨#[⟨3,#[false]⟩], fun _ _ _ => gf192One, fun _ => gf192Zero⟩
    let pre := #[zeroHash256,zeroHash256,zeroHash256,zeroHash256]
    let diff : Diff := #[⟨0,⟨1,2,3,4⟩⟩,⟨2,⟨5,6,7,8⟩⟩]
    let bank : Bank := ⟨packed geom plan diff, fun _ => gf192Zero, fun _ => default⟩
    let seats : Seats geom 9 :=
      ⟨fun j => j.val+1, 36, fun j => ⟨2*j.val+1, by change 2*j.val+1 < 32; omega⟩⟩
    let shares := ([0,1,2,3,4,5,6,7] : List (Fin 9)).map (issued seats bank)
    let preRoot := merkleRoot (buildMerkleTree256 pre)
    let postRoot := merkleRoot (buildMerkleTree256 (applyStateDiff pre diff))
    Transition geom plan bank pre diff 2 preRoot postRoot ∧
      verifyCustody seats (bank.stage geom).tree.root shares = true ∧ Honest seats bank shares ∧
      ∀ i < pre.size, ∃ e,
        synthesizeHolderEscapePath seats (bank.stage geom).tree.root shares pre preRoot postRoot i =
          some e ∧ e.leaf = (applyStateDiff pre diff).getD i zeroHash256 ∧
          indexedPathOk i e.path = true ∧
          verifyMerklePath256 keccakCompress256 e.leaf postRoot e.path = true := by
  intro geom plan pre diff bank seats shares preRoot postRoot
  have tr : Transition geom plan bank pre diff 2 preRoot postRoot :=
    ⟨⟨by decide +revert, by decide +revert, by decide +revert, fun _ _ => rfl⟩,
      rfl, by decide +revert, rfl, rfl⟩
  have issuedOk := issued_custody seats bank ([0,1,2,3,4,5,6,7] : List (Fin 9))
    tr.coupling.cap (by decide) (by clear tr; decide +revert) (by clear tr; decide +revert)
    (by clear tr; decide +revert)
  exact ⟨tr, issuedOk.1, issuedOk.2,
    zoda_custody_synthesizes_valid_escape_path tr seats shares issuedOk.1 issuedOk.2⟩

/-! ## Complete decoding on punctured words

Berlekamp–Massey proposes a polynomial. A distance check certifies the
proposal independently of the locator. To guarantee progress even on
a failed proposal, use Welch–Berlekamp interpolation with two basis rows.
Both paths use quadratic field work and linear auxiliary storage. -/

namespace Welch

/-- A row represents N(X) + Y E(X). The weight bounds the length of
N + P E for every length-k polynomial P. Empty polynomials stay empty
under multiplication by a linear factor. -/
structure Row where
  num : List W
  den : List W
  weight : Nat

@[expose] def residual (a : Row) (p : W × W) : W :=
  gf192AddExec (evalPoly p.1 a.num) (gf192MulExec (evalPoly p.1 a.den) p.2)

@[expose] def shiftPoly (x : W) (p : List W) :=
  if p.isEmpty then [] else polyMulLinear x p

@[expose] def shift (x : W) (a : Row) : Row :=
  ⟨shiftPoly x a.num, shiftPoly x a.den, a.weight + 1⟩

@[expose] def adjust (b a : Row) (c : W) : Row :=
  ⟨Additive.plus b.num (polyScale c a.num),
   Additive.plus b.den (polyScale c a.den), b.weight⟩

/-- If the lighter row already vanishes, only the other row needs
updating. Otherwise pivot on the lighter row and clear the other one. -/
@[expose] def pivot (a b : Row) (p : W × W) : Row × Row :=
  let r := residual a p
  if r = gf192Zero then (a, shift p.1 b)
  else (shift p.1 a, adjust b a (gf192MulExec (residual b p) (gf192InvExec r)))

@[expose] def basis (k : Nat) : List (W × W) → Row × Row
  | [] => (⟨[gf192One], [], 1⟩, ⟨[], [gf192One], k⟩)
  | p :: ps =>
    let (a,b) := basis k ps
    if a.weight ≤ b.weight then pivot a b p else pivot b a p

@[expose] def light (k : Nat) (ps : List (W × W)) : Row :=
  let (a,b) := basis k ps
  if a.weight ≤ b.weight then a else b

@[expose] def usable (a : Row) (p : W × W) : Bool :=
  decide (evalPoly p.1 a.den ≠ gf192Zero)

@[expose] def candidate (k : Nat) (ps : List (W × W)) : List W :=
  let a := light k ps
  interpPolyFast ((ps.filter (usable a)).take k)

private theorem eval_shift (x z : W) (p : List W) :
    evalPoly z (shiftPoly x p) = gf192MulExec (gf192AddExec z x) (evalPoly z p) := by
  cases p with
  | nil => exact (gf192_mul_zero _).symm
  | cons => exact evalPoly_polyMulLinear _ _ _

private theorem residual_shift (x : W) (a : Row) (p : W × W) :
    residual (shift x a) p = gf192MulExec (gf192AddExec p.1 x) (residual a p) := by
  simp only [residual, shift, eval_shift, gf192_mul_assoc, gf192_left_distrib]

private theorem residual_adjust (a b : Row) (c : W) (p : W × W) :
    residual (adjust b a c) p =
      gf192AddExec (residual b p) (gf192MulExec c (residual a p)) := by
  simp only [residual, adjust, evalPoly_plus, evalPoly_polyScale, gf192_right_distrib,
    gf192_left_distrib, gf192_mul_assoc]
  exact gf192_add_four _ _ _ _

private def Fits (k : Nat) (ps : List (W × W)) (a : Row) : Prop :=
  a.num.length ≤ a.weight ∧ a.den.length ≤ a.weight + 1 - k ∧
  ∀ p ∈ ps, residual a p = gf192Zero

/-- At zero, outside the shifted evaluation domain, the two rows
remain independent. The determinant is used only in the proof. -/
private def Apart (a b : Row) : Prop :=
  gf192MulExec (evalPoly gf192Zero a.num) (evalPoly gf192Zero b.den) ≠
    gf192MulExec (evalPoly gf192Zero a.den) (evalPoly gf192Zero b.num)

private theorem Apart.swap {a b : Row} (h : Apart a b) : Apart b a := by
  unfold Apart at *
  rw [gf192_mul_comm, gf192_mul_comm (evalPoly gf192Zero b.den)]
  exact Ne.symm h

private theorem Apart.shift_left {a b : Row} (h : Apart a b) {x : W} (hx : x ≠ gf192Zero) :
    Apart (shift x a) b := by
  intro e
  simp only [shift, eval_shift, gf192_zero_add, gf192_mul_assoc] at e
  rw [gf192_mul_comm x, gf192_mul_comm x] at e
  exact h (gf192_cancel _ _ x hx e)

private theorem Apart.adjust_right {a b : Row} (h : Apart a b) (c : W) :
    Apart a (adjust b a c) := by
  intro e
  simp only [adjust, evalPoly_plus, evalPoly_polyScale, gf192_left_distrib] at e
  have swap (u v : W) : gf192MulExec u (gf192MulExec c v) =
      gf192MulExec v (gf192MulExec c u) := by
    rw [gf192_mul_comm c v, ← gf192_mul_assoc, gf192_mul_comm u v,
      gf192_mul_assoc, gf192_mul_comm u c]
  rw [swap (evalPoly gf192Zero a.num) (evalPoly gf192Zero a.den)] at e
  have e' := congrArg (fun z => gf192AddExec z
    (gf192MulExec (evalPoly gf192Zero a.den) (gf192MulExec c (evalPoly gf192Zero a.num)))) e
  simp only [gf192_add_assoc, gf192_add_self, gf192_add_zero] at e'
  exact h e'

private theorem shift_length (x : W) (p : List W) (u k : Nat) (h : p.length ≤ u-k) :
    (shiftPoly x p).length ≤ u+1-k := by
  cases p with
  | nil => exact Nat.zero_le _
  | cons v vs =>
    change (polyMulLinear x (v :: vs)).length ≤ _
    rw [polyMulLinear_length]
    simp only [List.length_cons] at *
    omega

private theorem Fits.shifted {k : Nat} {ps : List (W × W)} {a : Row}
    (h : Fits k ps a) (p : W × W) : Fits k (p :: ps) (shift p.1 a) := by
  refine ⟨shift_length _ _ a.weight 0 h.1, shift_length _ _ (a.weight+1) k h.2.1, ?_⟩
  intro q hq
  rw [residual_shift]
  rcases List.mem_cons.mp hq with rfl | hm
  · rw [gf192_add_self, gf192_zero_mul]
  · rw [h.2.2 q hm, gf192_mul_zero]

private def Invariant (k : Nat) (ps : List (W × W)) (ab : Row × Row) : Prop :=
  Fits k ps ab.1 ∧ Fits k ps ab.2 ∧ Apart ab.1 ab.2 ∧
    ab.1.weight + ab.2.weight = k + ps.length + 1

private theorem pivot_preserves {k : Nat} {ps : List (W × W)} {a b : Row}
    (ha : Fits k ps a) (hb : Fits k ps b) (ind : Apart a b)
    (sum : a.weight + b.weight = k + ps.length + 1) (le : a.weight ≤ b.weight)
    (p : W × W) (hp : p.1 ≠ gf192Zero) : Invariant k (p :: ps) (pivot a b p) := by
  unfold pivot
  dsimp only
  split
  next zero =>
    refine ⟨⟨ha.1, ha.2.1, List.forall_mem_cons.mpr ⟨zero,ha.2.2⟩⟩,
      hb.shifted p, (ind.swap.shift_left hp).swap, ?_⟩
    simp only [shift, List.length_cons]
    omega
  next nz =>
    refine ⟨ha.shifted p, ?_, (ind.adjust_right _).shift_left hp, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · simp only [adjust, plus_length, polyScale_length]
        exact Nat.max_le.mpr ⟨hb.1, Nat.le_trans ha.1 le⟩
      · simp only [adjust, plus_length, polyScale_length]
        exact Nat.max_le.mpr ⟨hb.2.1, Nat.le_trans ha.2.1
          (Nat.sub_le_sub_right (Nat.add_le_add_right le 1) k)⟩
      · intro q hq
        rw [residual_adjust]
        rcases List.mem_cons.mp hq with rfl | hm
        · rw [gf192_mul_assoc, gf192MulExec_inv_left _ nz, gf192_mul_one, gf192_add_self]
        · rw [ha.2.2 q hm, hb.2.2 q hm, gf192_mul_zero, gf192_add_zero]
    · simp only [shift, adjust, List.length_cons]
      omega

private theorem basis_ok (k : Nat) (ps : List (W × W))
    (nz : ∀ p ∈ ps, p.1 ≠ gf192Zero) : Invariant k ps (basis k ps) := by
  induction ps with
  | nil =>
    refine ⟨⟨Nat.le_refl _, Nat.zero_le _, by simp⟩, ⟨Nat.zero_le _, ?_, by simp⟩, ?_, ?_⟩
    · simp only [basis, List.length_cons, List.length_nil]; omega
    · simp only [basis, Apart, evalPoly_cons, evalPoly_nil, gf192_mul_zero, gf192_add_zero,
        gf192_mul_one]
      exact fun e => absurd (congrArg GF192Word.w0 e) (by decide)
    · simp only [basis, List.length_nil]; omega
  | cons p ps ih =>
    obtain ⟨ha,hb,ind,sum⟩ := ih (fun q hq => nz q (.tail _ hq))
    rw [basis]
    dsimp only
    split
    · exact pivot_preserves ha hb ind sum (by assumption) p (nz p (.head _))
    · exact pivot_preserves hb ha ind.swap ((Nat.add_comm _ _).trans sum)
        (by omega) p (nz p (.head _))

private theorem light_ok (k : Nat) (ps : List (W × W))
    (nz : ∀ p ∈ ps, p.1 ≠ gf192Zero) :
    Fits k ps (light k ps) ∧ 2 * (light k ps).weight ≤ k + ps.length + 1 ∧
      (evalPoly gf192Zero (light k ps).den = gf192Zero →
       evalPoly gf192Zero (light k ps).num ≠ gf192Zero) := by
  obtain ⟨ha,hb,ind,sum⟩ := basis_ok k ps nz
  have nonzero {a b : Row} (h : Apart a b)
      (hd : evalPoly gf192Zero a.den = gf192Zero)
      (hn : evalPoly gf192Zero a.num = gf192Zero) : False := by
    apply h
    rw [hd, hn, gf192_zero_mul, gf192_zero_mul]
  unfold light
  dsimp only
  split
  · exact ⟨ha, by omega, nonzero ind⟩
  · exact ⟨hb, by omega, nonzero ind.swap⟩

end Welch

/-- Count a discrepant extension symbol once, even if many limbs differ. -/
@[expose] def mismatch (p : List W) (q : W × W) : Bool := decide (q.2 ≠ evalPoly q.1 p)

private theorem partition_count (ps : List (W × W)) (f : W × W → Bool) :
    (ps.filter f).length + (ps.filter fun q => !(f q)).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases e : f p <;> simp only [List.filter_cons, e, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

private theorem filtered_nd {ps : List (W × W)} (nd : (ps.map Prod.fst).Nodup)
    (f : W × W → Bool) : ((ps.filter f).map Prod.fst).Nodup :=
  List.pairwise_map.mpr ((List.pairwise_map.mp nd).filter f)

/-- Distance certification for the punctured code. Both candidate polynomials
agree on a common set of at least k distinct abscissae. -/
theorem punctured_unique (ps : List (W × W)) (k t : Nat) (p q : List W)
    (nd : (ps.map Prod.fst).Nodup) (many : k + 2*t ≤ ps.length)
    (lp : p.length = k) (lq : q.length = k)
    (ep : (ps.filter (mismatch p)).length ≤ t)
    (eq : (ps.filter (mismatch q)).length ≤ t) : p = q := by
  let good := fun x => !(mismatch p x || mismatch q x)
  have enough : k ≤ (ps.filter good).length :=
    Repair.common_count ps (mismatch p) (mismatch q) k (by omega) (by omega)
  let xs := ((ps.filter good).map Prod.fst).take k
  have len : xs.length = k := List.length_take_of_le (by rwa [List.length_map])
  apply evalPoly_unique_of_nodup xs p q (lp.trans len.symm) (lq.trans len.symm)
    (List.Pairwise.take (filtered_nd nd good))
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hx)
  have h := (List.mem_filter.mp ha).2
  simp only [good, Bool.not_eq_true', Bool.or_eq_false_iff, mismatch, decide_eq_false_iff_not,
    Decidable.not_not] at h
  exact h.1.symm.trans h.2

namespace Welch

/-- The lighter row satisfies N = E P identically. At zero the row
cannot vanish in both coordinates, so E is nonzero there. Thus fewer
than length(E) positions are excluded, and every retained one is clean. -/
theorem candidate_exact (ps : List (W × W)) (p : List W) (k t : Nat)
    (pos : 0 < k) (len : p.length = k)
    (nd : (ps.map Prod.fst).Nodup) (nz : ∀ q ∈ ps, q.1 ≠ gf192Zero)
    (many : k + 2*t ≤ ps.length) (near : (ps.filter (mismatch p)).length ≤ t) :
    candidate k ps = p := by
  let a := light k ps
  obtain ⟨⟨num,den,vanish⟩,wt,ind⟩ := light_ok k ps nz
  change a.num.length ≤ a.weight at num
  change a.den.length ≤ a.weight + 1 - k at den
  change 2 * a.weight ≤ _ at wt
  let clean := fun q => !(mismatch p q)
  have enough : a.weight ≤ (ps.filter clean).length := by
    have count := partition_count ps (mismatch p)
    unfold clean
    omega
  have mul : (polyMul a.den p).length ≤ a.weight := by
    cases h : a.den with
    | nil => exact Nat.zero_le _
    | cons x xs =>
      rw [h, List.length_cons] at den
      have l := polyMul_length_le (x :: xs) p (by simp) (by omega)
      rw [List.length_cons] at l
      omega
  have identity (z : W) : gf192AddExec (evalPoly z a.num)
      (gf192MulExec (evalPoly z a.den) (evalPoly z p)) = gf192Zero := by
    rw [← evalPoly_polyMul, ← evalPoly_plus]
    apply evalPoly_zero_of_roots ((ps.filter clean).map Prod.fst) _
      (by rw [plus_length, List.length_map]; omega) (filtered_nd nd clean)
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hq,eq⟩ := List.mem_filter.mp hq
    simp only [clean, Bool.not_eq_true', mismatch, decide_eq_false_iff_not, Decidable.not_not] at eq
    rw [evalPoly_plus, evalPoly_polyMul, ← eq]
    exact vanish q hq
  have nonzero : evalPoly gf192Zero a.den ≠ gf192Zero := by
    intro bad
    have e := identity gf192Zero
    rw [bad, gf192_zero_mul, gf192_add_zero] at e
    exact ind bad e
  let excluded := fun q => !(usable a q)
  have few : (ps.filter excluded).length < a.den.length := by
    apply Nat.lt_of_not_le
    intro le
    apply nonzero
    apply evalPoly_zero_of_roots ((ps.filter excluded).map Prod.fst) _
      (by rwa [List.length_map]) (filtered_nd nd excluded)
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    have e := (List.mem_filter.mp hq).2
    simpa only [excluded, usable, Bool.not_eq_true', decide_eq_false_iff_not,
      Decidable.not_not] using e
  have count : k ≤ (ps.filter (usable a)).length := by
    have sum := partition_count ps (usable a)
    unfold excluded at few
    omega
  refine recover_interpolant _ p k (filtered_nd nd (usable a)) count len ?_
  intro q hq
  obtain ⟨hq,ok⟩ := List.mem_filter.mp hq
  have eq : residual a q = gf192Zero := vanish q hq
  have e := eq.trans (identity q.1).symm
  unfold residual at e
  have e' := congrArg (gf192AddExec (evalPoly q.1 a.num)) e
  simp only [← gf192_add_assoc, gf192_add_self, gf192_zero_add] at e'
  rw [gf192_mul_comm, gf192_mul_comm (evalPoly q.1 a.den)] at e'
  exact gf192_cancel _ _ _ (of_decide_eq_true ok) e'

end Welch

/-- Both branches are fail-closed outside the promised radius. -/
@[expose] def checkCandidate (k t : Nat) (ps : List (W × W)) (p : List W) : Bool :=
  decide (p.length = k ∧ (ps.filter (mismatch p)).length ≤ t)

/-- `checkCandidate` with one additive FFT of `p` in place of Horner at every
opened point of the form `rsPoint j` that the table covers (`rsTablePlan`).
Other points, and any `p` longer than the table's `2^e`, use Horner. -/
@[expose] def checkCandidateFast (k t : Nat) (ps : List (W × W)) (p : List W) : Bool :=
  if p.length = k then
    match rsTablePlan k (ps.map Prod.fst) with
    | some e =>
      if p.length ≤ 2^e then
        let tab := rsTable e p
        decide ((ps.filter fun q => decide (q.2 ≠ rsEvalAt e tab p q.1)).length ≤ t)
      else decide ((ps.filter (mismatch p)).length ≤ t)
    | none => decide ((ps.filter (mismatch p)).length ≤ t)
  else false

@[csimp] theorem checkCandidate_csimp : @checkCandidate = @checkCandidateFast := by
  funext k t ps p
  unfold checkCandidate checkCandidateFast
  by_cases len : p.length = k
  · simp only [len, true_and, ↓reduceIte]
    split
    · split
      · next fits =>
        simp only [rsEvalAt_eq _ p (by rw [len]; exact fits)]
        rfl
      · rfl
    · rfl
  · simp only [len, false_and, decide_false, ↓reduceIte]

@[expose] def repairColumn (k t : Nat) (ps : List (W × W)) : Option (List W) :=
  if k + 2*t ≤ ps.length ∧ distinctPoints (ps.map Prod.fst) = true then
    let p := bmCandidate k ps
    if checkCandidate k t ps p then some p
    else
      let q := Welch.candidate k ps
      if checkCandidate k t ps q then some q else none
  else none

/-- Even without a promised source, every accepted candidate satisfies
the claimed distance and is the only such polynomial of length k. -/
theorem repairColumn_sound (ps : List (W × W)) (k t : Nat) (p : List W)
    (ok : repairColumn k t ps = some p) :
    k + 2*t ≤ ps.length ∧ (ps.map Prod.fst).Nodup ∧
    p.length = k ∧ (ps.filter (mismatch p)).length ≤ t ∧
    ∀ q : List W, q.length = k → (ps.filter (mismatch q)).length ≤ t → q = p := by
  have checked : (k + 2*t ≤ ps.length ∧ distinctPoints (ps.map Prod.fst) = true) ∧
      checkCandidate k t ps p = true := by
    unfold repairColumn at ok
    split at ok
    next shape =>
      refine ⟨shape, ?_⟩
      dsimp only at ok
      split at ok
      next good => exact Option.some.inj ok ▸ good
      next =>
        split at ok
        next good => exact Option.some.inj ok ▸ good
        next => contradiction
    next => contradiction
  obtain ⟨⟨many,dist⟩,valid⟩ := checked
  obtain ⟨len,near⟩ := of_decide_eq_true valid
  have nd := (distinctPoints_iff _).mp dist
  exact ⟨many,nd,len,near,fun q hq eq => punctured_unique ps k t q p nd many hq len eq near⟩

theorem repairColumn_exact (ps : List (W × W)) (p : List W) (k t : Nat)
    (pos : 0 < k) (len : p.length = k)
    (nd : (ps.map Prod.fst).Nodup) (nz : ∀ q ∈ ps, q.1 ≠ gf192Zero)
    (many : k + 2*t ≤ ps.length) (near : (ps.filter (mismatch p)).length ≤ t) :
    repairColumn k t ps = some p := by
  have shape := And.intro many ((distinctPoints_iff _).mpr nd)
  rw [repairColumn, ite_eq_left shape]
  dsimp only
  split
  next ok =>
    obtain ⟨l,e⟩ := of_decide_eq_true ok
    exact congrArg some (punctured_unique ps k t _ p nd many l len e near)
  next =>
    rw [Welch.candidate_exact ps p k t pos len nd nz many near, ite_eq_left]
    exact decide_eq_true ⟨len,near⟩

/-- Accept only distinct samples at the requested rate. Transform the
recovered polynomial back to a cached Boolean table on block zero. -/
@[expose] def decodeColumnBoundedDistance (g : Geometry) (t : Nat)
    (ps : List (W × W)) : Option Tab :=
  if g.n + g.rate + 1 ≤ 64 then
    (repairColumn (2^g.n) t ps).map fun p => (recoveredBlock g p).read
  else none

theorem samplePoint_ne_zero (g : Geometry) (i : Fin (2^(g.n+g.rate)))
    (cap : g.n + g.rate + 1 ≤ 64) : samplePoint g i.val ≠ gf192Zero := by
  have lim := Nat.pow_le_pow_right (show 0 < 2 by decide) cap
  rw [Nat.pow_succ] at lim
  intro eq
  have zero := rsPoint_injective (i.val + 2^(g.n+g.rate)) 0 (by have := i.isLt; omega)
    (by decide) eq
  have := Nat.two_pow_pos (g.n+g.rate)
  omega

/-- A degree bound, distinct nonzero abscissae, and the actual number of
bad *opened* symbols suffice. No clean subset or locator is an input. -/
theorem decodeColumnBoundedDistance_exact (g : Geometry) (t : Nat)
    (ps : List (W × W)) (f : Tab)
    (cap : g.n + g.rate + 1 ≤ 64) (many : 2^g.n + 2*t ≤ ps.length)
    (nd : (ps.map Prod.fst).Nodup) (nz : ∀ q ∈ ps, q.1 ≠ gf192Zero)
    (near : (ps.filter (mismatch (codeCoeffs g.n f))).length ≤ t) :
    ∃ tab, decodeColumnBoundedDistance g t ps = some tab ∧ ∀ i < 2^g.n, tab i = f i := by
  rw [decodeColumnBoundedDistance, ite_eq_left cap, repairColumn_exact ps (codeCoeffs g.n f)
    _ _ (Nat.two_pow_pos _) (codeCoeffs_length _ _) nd nz many near, Option.map_some]
  exact ⟨_, rfl, recoveredBlock_exact g f cap⟩

/-! ## Authenticated decoding and replay with committed discrepancies -/

@[expose] def readRepaired (g : Geometry) (t : Nat) (ps : List (W × W)) : Option Diff :=
  (decodeColumnBoundedDistance g t ps).map (readDiff g.n)

private theorem readRepaired_exact {p : Packing} {d : Diff} {b : Bank}
    (h : Coupled g p d b) (t : Nat) (ps : List (W × W))
    (many : 2^g.n + 2*t ≤ ps.length) (nd : (ps.map Prod.fst).Nodup)
    (nz : ∀ q ∈ ps, q.1 ≠ gf192Zero)
    (near : (ps.filter (mismatch (codeCoeffs g.n (stateDiffSubcube d p.pad)))).length ≤ t) :
    readRepaired g t ps = some d := by
  obtain ⟨tab,decoded,agrees⟩ := decodeColumnBoundedDistance_exact g t ps _ h.cap many nd nz near
  rw [readRepaired, decoded, Option.map_some, readDiff_exact _ d p.pad _
    (by have := h.cap; omega) h.room agrees]

/-- The received root may commit a punctured word containing errors.
The transition constrains the nearby message, not every committed leaf. -/
@[expose] def reconstructStateDiffWithErrors (seats : Seats g N) (root : Digest384)
    (ss : List (Share N)) (t : Nat) : Option Diff :=
  if verifyCustody seats root ss then readRepaired g t (ss.map (sample seats)) else none

theorem reconstructStateDiffWithErrors_exact {p : Packing} {d : Diff} {b : Bank}
    (h : Coupled g p d b) (seats : Seats g N) (root : Digest384)
    (ss : List (Share N)) (t : Nat)
    (ok : verifyCustody seats root ss = true) (many : 2^g.n + 2*t ≤ ss.length)
    (near : ((ss.map (sample seats)).filter
      (mismatch (codeCoeffs g.n (stateDiffSubcube d p.pad)))).length ≤ t) :
    reconstructStateDiffWithErrors seats root ss t = some d := by
  rw [reconstructStateDiffWithErrors, ite_eq_left ok]
  obtain ⟨_,_,_,_,nd⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  refine readRepaired_exact h t _ (by rwa [List.length_map]) nd ?_ near
  intro q hq
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hq
  exact samplePoint_ne_zero g (seats.row s.seat) h.cap

@[expose] def synthesizeHolderEscapePathWithErrors (seats : Seats g N) (root : Digest384)
    (ss : List (Share N)) (t : Nat) (pre : Array Hash256) (preRoot postRoot : Hash256)
    (acctIdx : Nat) : Option Escape :=
  replayEscape (reconstructStateDiffWithErrors seats root ss t) pre preRoot postRoot acctIdx

theorem zoda_bounded_distance_escape_path_sound
    {p : Packing} {d : Diff} {b : Bank} {pre : Array Hash256}
    {height : Nat} {preRoot postRoot : Hash256}
    (tr : Transition g p b pre d height preRoot postRoot)
    (seats : Seats g N) (root : Digest384) (ss : List (Share N)) (t : Nat)
    (ok : verifyCustody seats root ss = true) (many : 2^g.n + 2*t ≤ ss.length)
    (near : ((ss.map (sample seats)).filter
      (mismatch (codeCoeffs g.n (stateDiffSubcube d p.pad)))).length ≤ t)
    (acctIdx : Nat) (inRange : acctIdx < pre.size) :
    ∃ e, synthesizeHolderEscapePathWithErrors seats root ss t pre preRoot postRoot acctIdx =
        some e ∧ e.leaf = (applyStateDiff pre d).getD acctIdx zeroHash256 ∧
      indexedPathOk acctIdx e.path = true ∧
      verifyMerklePath256 keccakCompress256 e.leaf postRoot e.path = true :=
  replayEscape_exact tr _ (reconstructStateDiffWithErrors_exact tr.coupling seats root ss t
    ok many near) acctIdx inRange

/-- Public custody uses the same stake policy and never reads an unmasked
private field element. The decoder checks rank and distance. -/
@[expose] def verifyPublicCustody (seats : Seats g N) (root : Digest384)
    (ss : List (PublicColumnShare N)) (t : Nat) : Bool :=
  custodyShape seats (ss.map PublicColumnShare.seat) t &&
  ss.all (verifyPublicColumnShare seats root)

@[expose] def reconstructPublicDiff (seats : Seats g N) (root : Digest384)
    (ss : List (PublicColumnShare N)) (t : Nat) : Option Diff :=
  if verifyPublicCustody seats root ss t then readRepaired g t (ss.map (publicSample seats))
  else none

/-- An error budget on committed positions suffices up to collisions.
The receiver sees the split root and public shares, never this oracle. -/
theorem reconstructPublicDiff_exact {p : Packing} {d : Diff} {b : Bank}
    (h : Coupled g p d b) (seats : Seats g N) (o : SplitStage0 g)
    (ss : List (PublicColumnShare N)) (t : Nat)
    (ok : verifyPublicCustody seats o.tree.root ss t = true)
    (safe : ∀ s ∈ ss, ¬ SplitOpeningCollision seats o s)
    (near : ((ss.map (fun s => (samplePoint g (seats.row s.seat).val,
      (o.leaf (seats.row s.seat)).col0))).filter
        (mismatch (codeCoeffs g.n (stateDiffSubcube d p.pad)))).length ≤ t) :
    reconstructPublicDiff seats o.tree.root ss t = some d := by
  rw [reconstructPublicDiff, ite_eq_left ok]
  obtain ⟨shape,auth⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨bounds,distinct⟩ := Bool.and_eq_true_iff.mp shape
  obtain ⟨_,_,many⟩ := of_decide_eq_true bounds
  rw [List.length_map] at many
  have nd := ((distinctSeats_iff _ _).mp distinct).2
  apply readRepaired_exact h t _ (by rwa [List.length_map])
  · simpa only [List.map_map, Function.comp_def, publicSample] using nd
  · intro q hq
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hq
    exact samplePoint_ne_zero g (seats.row s.seat) h.cap
  · have eq : ss.map (publicSample seats) = ss.map fun s =>
        (samplePoint g (seats.row s.seat).val, (o.leaf (seats.row s.seat)).col0) := by
      apply List.map_congr_left
      intro s hs
      exact congrArg (Prod.mk _) ((verified_public_column seats o s
        (List.all_eq_true.mp auth s hs)).resolve_right (safe s hs))
    rwa [eq]

theorem split_bounded_distance_escape_path_sound
    {p : Packing} {d : Diff} {b : Bank} {pre : Array Hash256}
    {height : Nat} {preRoot postRoot : Hash256}
    (tr : Transition g p b pre d height preRoot postRoot)
    (seats : Seats g N) (o : SplitStage0 g) (ss : List (PublicColumnShare N)) (t : Nat)
    (ok : verifyPublicCustody seats o.tree.root ss t = true)
    (safe : ∀ s ∈ ss, ¬ SplitOpeningCollision seats o s)
    (near : ((ss.map (fun s => (samplePoint g (seats.row s.seat).val,
      (o.leaf (seats.row s.seat)).col0))).filter
        (mismatch (codeCoeffs g.n (stateDiffSubcube d p.pad)))).length ≤ t)
    (acctIdx : Nat) (inRange : acctIdx < pre.size) :
    ∃ e, replayEscape (reconstructPublicDiff seats o.tree.root ss t)
        pre preRoot postRoot acctIdx = some e ∧
      e.leaf = (applyStateDiff pre d).getD acctIdx zeroHash256 ∧
      indexedPathOk acctIdx e.path = true ∧
      verifyMerklePath256 keccakCompress256 e.leaf postRoot e.path = true :=
  replayEscape_exact tr _ (reconstructPublicDiff_exact tr.coupling seats o ss t ok safe near)
    acctIdx inRange

/-- K = 2, M = 8. The first two damaged-word samples interpolate to
X + 9. Three clean positions among four suffice to recover both zeros.
Exercise the fast proposal and the completeness fallback independently. -/
@[expose] def oneErrorRegression : Bool :=
  let geom : Geometry := ⟨1, 1, 2, ⟨0, by decide⟩⟩
  let ps := (List.range 4).map fun j =>
    (samplePoint geom j, if j = 0 then gf192One else gf192Zero)
  let far := (List.range 4).map fun j =>
    (samplePoint geom j, if j < 2 then gf192One else gf192Zero)
  let zero := [gf192Zero, gf192Zero]
  (repairColumn 2 1 far).isNone &&
  decide (interpPolyFast (ps.take 2) = [rsPoint 9, gf192One]) &&
    decide (bmCandidate 2 ps = zero) &&
    decide (Welch.candidate 2 ps = zero) &&
    (match decodeColumnBoundedDistance geom 1 ps with
     | some tab => decide (tab 0 = gf192Zero ∧ tab 1 = gf192Zero)
     | none => false)

#guard oneErrorRegression

/-- Nonempty diff, nonconsecutive seats, and a three-limb discrepancy
committed *before* issuing the paths. The public and full openings of
the damaged row authenticate at one split root. A three-index full opening
authenticates there too, and fails with two rows exchanged or one private
salt taken from another index. -/
@[expose] def committedErrorRegression : Bool :=
  let geom : Geometry := ⟨1, 2, 2, ⟨0, by decide⟩⟩
  let seats : Seats geom 16 := ⟨fun _ => 1, 6, id⟩
  let js : List (Fin 16) := [0, 1, 3, 5, 6, 14]
  let d : Diff := #[⟨1, ⟨11, 22, 33, 44⟩⟩]
  let pre := #[zeroHash256, zeroHash256]
  let post := applyStateDiff pre d
  let preRoot := merkleRoot (buildMerkleTree256 pre)
  let postRoot := merkleRoot (buildMerkleTree256 post)
  let coeff := codeCoeffs 2 (stateDiffSubcube d (fun _ => gf192Zero))
  let row := fun i =>
    let y := evalPoly (samplePoint geom i) coeff
    let v := if i = 0 then gf192AddExec y ⟨1, 2, 3⟩ else y
    [[v,rsPoint 128],[gf192One,rsPoint 64]]
  let pubSalt := fun i => CircuitFS.step default 1 [UInt64.ofNat i]
  let privSalt := fun i => CircuitFS.step default 2 [UInt64.ofNat i]
  let o := commitSplitStage0 geom fun i =>
    splitRowWith privateColumnHash (pubSalt i.val) (privSalt i.val) (row i.val)
  let ss := js.map (issuedPublicColumn seats o)
  let first := issuedPublicColumn seats o 0
  let bad := { first with leaf := { first.leaf with col0 := gf192AddExec first.leaf.col0 gf192One } }
  let recovered := reconstructPublicDiff seats o.tree.root ss 1
  let full : Oracle := ⟨row, privSalt, buildFlatMerkle384 (rowLeavesSalted 4 privSalt row)⟩
  let shares : List (Share 16) := js.map fun j => ⟨j, reveal full [j.val]⟩
  let pathOK := fun e =>
    match e with
    | some (esc : Escape) => indexedPathOk 1 esc.path &&
        verifyMerklePath256 keccakCompress256 esc.leaf postRoot esc.path &&
        decide (esc.leaf = post.getD 1 zeroHash256)
    | none => false
  let is := [1, 5, 14]
  let opened : Opening := ⟨is.map row, is.map privSalt, packSteiner384 o.tree is.toArray⟩
  authenticSplit geom pubSalt o.tree.root is opened &&
    !authenticSplit geom pubSalt o.tree.root is { opened with rows := [row 5, row 1, row 14] } &&
    !authenticSplit geom pubSalt o.tree.root is
      { opened with salts := [privSalt 1, privSalt 6, privSalt 14] } &&
    verifySplitFullRow seats o.tree.root 0 (pubSalt 0) (privSalt 0) (row 0) first.path &&
    !verifyPublicColumnShare seats o.tree.root bad &&
    !verifyPublicCustody seats o.tree.root (first :: ss) 1 &&
    !verifyPublicCustody seats o.tree.root ss 2 &&
    decide (recovered = some d) && pathOK (replayEscape recovered pre preRoot postRoot 1) &&
    decide (reconstructStateDiffWithErrors seats full.tree.root shares 1 = some d) &&
    pathOK (synthesizeHolderEscapePathWithErrors seats full.tree.root shares 1 pre preRoot postRoot 1)

#guard committedErrorRegression

end Aurora.Proof.ZodaStateDiffDa
end
