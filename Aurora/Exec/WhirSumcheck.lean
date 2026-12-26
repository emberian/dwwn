module

public import Aurora.Exec.WhirAlgebra
public import Aurora.Proof.FoldCore
public import Aurora.Exec.LazyDotAndClmul4
import Aurora.Exec.LoopFusionSimdMimd

/-!
# Batched evaluation sumcheck

WHIR §2.1.3, step 1. Each constraint is a multiple of an equality polynomial.
At the next challenge r, a point x :: xs contributes c (1 + x + r) times
the folded table evaluated at xs, in characteristic two. This also handles
the DEEP and shift queries added between stages. The verifier retains only
their coefficients and remaining coordinates.
-/

set_option backward.match.sparseCases false
public section
namespace Aurora.Exec.Scaled

open Aurora.Prelude Aurora.Exec.FieldsSoA
open Aurora.Proof.FoldCore (reconstructG1)

/-- Compressed quadratics in challenge order, each carrying g₀ and g₂. -/
abbrev Rounds := List (W × W)

namespace Gruen

/-- Evaluate the reconstructed quadratic using two multiplications. -/
@[inline, expose] def eval {R : Type} (C : CommRingModel R) (s : R) (p : R × R) (r : R) : R :=
  let g1 := reconstructG1 C s p.1 p.2 C.zero
  C.add p.1 (C.mul r (C.add g1 (C.mul r p.2)))

section
variable {R : Type} (C : CommRingModel R) (neg : ∀ x, C.neg x = x)
include neg

private theorem eval_eq (s a b r : R) :
    eval C s (a,b) r = C.add a (C.mul r (C.add (C.add s b) (C.mul r b))) := by
  have h : C.add a a = C.zero := by simpa only [neg] using C.add_left_neg a
  simp only [eval, reconstructG1, h, C.add_zero, C.zero_add, neg]

private theorem eval_sum (s t a b d e r : R) :
    eval C (C.add s t) (C.add a d, C.add b e) r =
      C.add (eval C s (a,b) r) (eval C t (d,e) r) := by
  letI : Std.Associative C.add := ⟨C.add_assoc⟩
  letI : Std.Commutative C.add := ⟨C.add_comm⟩
  simp only [eval_eq C neg, C.left_distrib]
  ac_rfl

/-- With a the even evaluation and d the difference, the weighted term is
c (1 + x + r) (a + r d). Its Boolean sum is c (a + x d). -/
private theorem eval_term (c x a d r : R) :
    eval C (C.mul c (C.add a (C.mul x d)))
      (C.mul c (C.mul (C.add C.one x) a), C.mul c d) r =
      C.mul (C.mul c (C.add (C.add C.one x) r)) (C.add a (C.mul r d)) := by
  letI : Std.Associative C.add := ⟨C.add_assoc⟩
  letI : Std.Commutative C.add := ⟨C.add_comm⟩
  letI : Std.Associative C.mul := ⟨C.mul_assoc⟩
  letI : Std.Commutative C.mul := ⟨C.mul_comm⟩
  simp only [eval_eq C neg, C.left_distrib, C.right_distrib, C.one_mul, C.mul_one]
  ac_rfl
end

/-- Evaluate each tail on the two disjoint halves once. A short point has
implicit zero coordinates, so an empty point keeps selecting row zero. -/
@[expose] def message : Weights → Tab → W × W
  | [], _ => (gf192Zero, gf192Zero)
  | (c,pt) :: ws, f =>
    let a := mle pt.tail (fun i => f (2*i))
    let b := mle pt.tail (fun i => f (2*i+1))
    let z := gf192AddExec gf192One (pt.headD gf192Zero)
    let rest := message ws f
    (gf192AddExec (gf192MulExec c (gf192MulExec z a)) rest.1,
     gf192AddExec (gf192MulExec c (gf192AddExec a b)) rest.2)

@[expose] def advance (r : W) (ws : Weights) : Weights :=
  ws.map fun (c,pt) =>
    (gf192MulExec c (gf192AddExec (gf192AddExec gf192One (pt.headD gf192Zero)) r), pt.tail)

private theorem point (pt : List W) (f : Tab) :
    mle pt f = mix (pt.headD gf192Zero)
      (mle pt.tail (fun i => f (2*i))) (mle pt.tail (fun i => f (2*i+1))) := by
  cases pt with
  | cons => rfl
  | nil =>
    let C := gf192RingModel
    change f 0 = C.add (f 0) (C.mul C.zero (C.add (f 0) (f 1)))
    rw [C.zero_mul, C.add_zero]

/-- Single-round correctness at every challenge, for any weighted batch. -/
theorem eval_message (ws : Weights) (f : Tab) (r : W) :
    eval gf192RingModel (total ws f) (message ws f) r = total (advance r ws) (bind r f) := by
  let C := gf192RingModel
  induction ws with
  | nil =>
    change eval C C.zero (C.zero, C.zero) r = C.zero
    rw [eval_eq C (fun _ => rfl), C.add_zero, C.mul_zero, C.add_zero, C.mul_zero, C.add_zero]
  | cons t ws ih =>
    obtain ⟨c, pt⟩ := t
    let a := mle pt.tail (fun i => f (2*i))
    let b := mle pt.tail (fun i => f (2*i+1))
    let x := pt.headD gf192Zero
    change eval C (C.add (C.mul c (mle pt f)) (total ws f))
      (C.add (C.mul c (C.mul (C.add C.one x) a)) (message ws f).1,
       C.add (C.mul c (C.add a b)) (message ws f).2) r =
      C.add (C.mul (C.mul c (C.add (C.add C.one x) r)) (mle pt.tail (bind r f)))
        (total (advance r ws) (bind r f))
    rw [eval_sum C (fun _ => rfl), ← ih, mle_bind, point pt f]
    exact congrArg (fun v => C.add v (eval C (total ws f) (message ws f) r))
      (eval_term C (fun _ => rfl) c x a (C.add a b) r)

private theorem buffer_size (n : Nat) (f : Tab) : soa3Size (tabulate n f) = n := by
  have aux (k i : Nat) (x y z : Array UInt64)
      (hx : x.size = i) (hy : y.size = i) (hz : z.size = i) :
      soa3Size (fill f k i x y z) = i+k := by
    induction k generalizing i x y z with
    | zero => simp [fill, soa3Size, hx, hy, hz]
    | succ k ih =>
      rw [fill, ih _ _ _ _ (by simp [hx]) (by simp [hy]) (by simp [hz])]
      omega
  exact (aux n 0 _ _ _ rfl rfl rfl).trans (Nat.zero_add n)

/-- WHIR Definition 3.4, with the first coordinate in the low bit. -/
@[expose] def chi : List W → Nat → W
  | [], _ => gf192One
  | x :: xs, i =>
    let y := chi xs (i/2)
    let p := gf192MulExec x y
    if i % 2 = 0 then gf192AddExec y p else p

structure Represents (xs : List W) (a : SoA3GF192) : Prop where
  size : soa3Size a = 2^xs.length
  get : ∀ i < 2^xs.length, soa3Get a i = chi xs i

/-- Write both weights of a pair from one carryless product. -/
@[expose] def expand (x : W) (a : SoA3GF192) :
    Nat → Nat → Array UInt64 → Array UInt64 → Array UInt64 → SoA3GF192
  | 0, _, u, v, w => ⟨u,v,w⟩
  | n+1, i, u, v, w =>
    let y := soa3Get a i
    let p := (GF192Wide.mul x y).reduce
    let q := gf192AddExec y p
    expand x a n (i+1) ((u.push q.w0).push p.w0) ((v.push q.w1).push p.w1)
      ((w.push q.w2).push p.w2)

private def weightAt (x : W) (a : SoA3GF192) (i : Nat) :=
  let y := soa3Get a (i/2)
  let p := gf192MulExec x y
  if i % 2 = 0 then gf192AddExec y p else p

private theorem expand_eq (x : W) (a : SoA3GF192) (n i : Nat) (u v w : Array UInt64) :
    expand x a n i u v w = fill (weightAt x a) (n*2) (2*i) u v w := by
  induction n generalizing i u v w with
  | zero => rfl
  | succ n ih =>
    rw [expand, ih, Nat.succ_mul n 2, fill, fill]
    simp only [weightAt, GF192Wide.reduce_mul, show 2*i / 2 = i by omega,
      show (2*i+1) / 2 = i by omega, show 2*i % 2 = 0 by omega,
      show (2*i+1) % 2 ≠ 0 by omega, ↓reduceIte, Nat.mul_succ]

/-- Start the suffix expansion with the coefficient. Each pair still
needs just one product, with no final multiplication pass over the cube. -/
@[expose] def weightedTable (c : W) : List W → SoA3GF192
  | [] => tabulate 1 (fun _ => c)
  | x :: xs =>
    let tail := weightedTable c xs
    let n := soa3Size tail * 2
    expand x tail (soa3Size tail) 0 (Array.emptyWithCapacity n)
      (Array.emptyWithCapacity n) (Array.emptyWithCapacity n)

theorem weightedTable_spec (c : W) (xs : List W) :
    soa3Size (weightedTable c xs) = 2^xs.length ∧
    ∀ i < 2^xs.length, soa3Get (weightedTable c xs) i = gf192MulExec c (chi xs i) := by
  induction xs with
  | nil =>
    refine ⟨buffer_size _ _, ?_⟩
    intro i hi
    change i < 1 at hi
    rw [weightedTable, tabulate_get 1 _ i hi, chi]
    exact (gf192RingModel.mul_one c).symm
  | cons x xs ih =>
    rw [weightedTable, expand_eq, ih.1, List.length_cons, Nat.pow_succ]
    let a := tabulate (2^xs.length * 2) (weightAt x (weightedTable c xs))
    change soa3Size a = 2^xs.length * 2 ∧
      ∀ i < 2^xs.length * 2, soa3Get a i = gf192MulExec c (chi (x::xs) i)
    refine ⟨buffer_size _ _, ?_⟩
    intro i hi
    dsimp only [a]
    rw [tabulate_get _ _ _ hi, weightAt, ih.2 _ (by omega), chi]
    let C := gf192RingModel
    have commute (y : W) : gf192MulExec x (gf192MulExec c y) =
        gf192MulExec c (gf192MulExec x y) := by
      change C.mul x (C.mul c y) = C.mul c (C.mul x y)
      rw [← C.mul_assoc, C.mul_comm x c, C.mul_assoc]
    simp only [commute]
    split
    · exact (C.left_distrib _ _ _).symm
    · rfl

@[expose] def eqTable (xs : List W) : SoA3GF192 := weightedTable gf192One xs

theorem eqTable_spec (xs : List W) : Represents xs (eqTable xs) := by
  have spec := weightedTable_spec gf192One xs
  exact ⟨spec.1, fun i hi => (spec.2 i hi).trans (gf192RingModel.one_mul _)⟩

theorem Represents.witness :
    Represents [⟨2,3,5⟩, gf192One] (eqTable [⟨2,3,5⟩, gf192One]) :=
  eqTable_spec _

private theorem chi_pair (x : W) (xs : List W) (i : Nat) :
    chi (x::xs) (2*i) = gf192AddExec (chi xs i) (gf192MulExec x (chi xs i)) ∧
    chi (x::xs) (2*i+1) = gf192MulExec x (chi xs i) := by
  simp only [chi, show 2*i / 2 = i by omega, show (2*i+1) / 2 = i by omega,
    show 2*i % 2 = 0 by omega, show (2*i+1) % 2 ≠ 0 by omega, ↓reduceIte, and_self]

/-- Marginalizing adjacent entries removes exactly one coordinate.
In particular this needs no inversion at Boolean points. -/
theorem Represents.fold {x : W} {xs : List W} {a : SoA3GF192} (h : Represents (x::xs) a) :
    Represents xs (soa3FoldLayerLinear a gf192One) := by
  have sz : soa3Size a / 2 = 2^xs.length := by
    rw [h.size, List.length_cons, Nat.pow_succ]; omega
  rw [soa3FoldLayerLinear_eq_soa3FoldLayer]
  refine ⟨(LoopOpt.soa3FoldLayer_size _ _).trans sz, ?_⟩
  intro i hi
  rw [soa3FoldLayer_get _ _ _ (by omega), h.get _ (by rw [← h.size]; omega),
    h.get _ (by rw [← h.size]; omega), (chi_pair x xs i).1, (chi_pair x xs i).2]
  let C := gf192RingModel
  let p := C.mul x (chi xs i)
  change C.add (C.add (chi xs i) p) (C.mul C.one p) = chi xs i
  rw [C.one_mul, C.add_assoc, show C.add p p = C.zero from C.add_left_neg p, C.add_zero]

private def dotSpec (a f : Tab) (n : Nat) :=
  (List.range n).foldl (fun s i => gf192AddExec s (gf192MulExec (a i) (f i))) gf192Zero

private theorem dot_succ (a f : Tab) (n : Nat) :
    dotSpec a f (n+1) = gf192AddExec (dotSpec a f n) (gf192MulExec (a n) (f n)) := by
  simp only [dotSpec, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem dot_congr (a b f g : Tab) (n : Nat)
    (ha : ∀ i < n, a i = b i) (hf : ∀ i < n, f i = g i) :
    dotSpec a f n = dotSpec b g n := by
  induction n with
  | zero => simp only [dotSpec, List.range_zero, List.foldl_nil]
  | succ n ih =>
    have d := ih (fun i h => ha i (Nat.lt_succ_of_lt h)) (fun i h => hf i (Nat.lt_succ_of_lt h))
    simp only [dot_succ, d, ha n (Nat.lt_succ_self _), hf n (Nat.lt_succ_self _)]

private theorem dot_pair (x : W) (xs : List W) (f : Tab) (n : Nat) :
    dotSpec (chi (x::xs)) f (n*2) = dotSpec (chi xs) (bind x f) n := by
  induction n with
  | zero => simp only [dotSpec, Nat.zero_mul, List.range_zero, List.foldl_nil]
  | succ n ih =>
    rw [Nat.succ_mul, dot_succ, dot_succ, ih, dot_succ, Nat.mul_comm n 2,
      (chi_pair _ _ _).1, (chi_pair _ _ _).2]
    let C := gf192RingModel
    let d := dotSpec (chi xs) (bind x f) n
    let u := chi xs n
    let a := f (2*n)
    let b := f (2*n+1)
    change C.add (C.add d (C.mul (C.add u (C.mul x u)) a)) (C.mul (C.mul x u) b) =
      C.add d (C.mul u (C.add a (C.mul x (C.add a b))))
    rw [C.add_assoc, C.right_distrib, C.add_assoc, ← C.left_distrib,
      C.mul_comm x u, C.mul_assoc, C.left_distrib u a]

private theorem dot_mle (xs : List W) (f : Tab) :
    dotSpec (chi xs) f (2^xs.length) = mle xs f := by
  induction xs generalizing f with
  | nil =>
    let C := gf192RingModel
    change C.add C.zero (C.mul C.one (f 0)) = f 0
    rw [C.zero_add, C.one_mul]
  | cons x xs ih =>
    rw [List.length_cons, Nat.pow_succ, dot_pair, ih, mle_bind]

theorem Represents.dot {xs : List W} {a : SoA3GF192} (h : Represents xs a)
    (f : Tab) (n : Nat) (hn : 2^xs.length ≤ n) :
    soa3DotLazy128 a (tabulate n f) = mle xs f := by
  rw [soa3DotLazy128_eq_soa3Dot, soa3Dot_eq, ← List.range_eq_range', h.size, buffer_size,
    Nat.min_eq_left hn, ← dot_mle]
  exact dot_congr _ _ _ _ _ h.get (fun i hi => tabulate_get n f i (Nat.lt_of_lt_of_le hi hn))

/-- Decode Boolean points without wrapping the reader in a chain of closures. -/
@[expose] def address : List W → Option Nat
  | [] => some 0
  | x :: xs =>
    if x = gf192Zero then (address xs).map fun i => 2*i
    else if x = gf192One then (address xs).map fun i => 2*i+1
    else none

private theorem mix_zero (a b : W) : mix gf192Zero a b = a := by
  let C := gf192RingModel
  change C.add a (C.mul C.zero (C.add a b)) = a
  rw [C.zero_mul, C.add_zero]

private theorem mix_one (a b : W) : mix gf192One a b = b := by
  let C := gf192RingModel
  change C.add a (C.mul C.one (C.add a b)) = b
  rw [C.one_mul, ← C.add_assoc, show C.add a a = C.zero from C.add_left_neg a, C.zero_add]

private theorem address_eq (xs : List W) (f : Tab) (i : Nat) (h : address xs = some i) :
    f i = mle xs f := by
  induction xs generalizing f i with
  | nil => simp only [address, Option.some.injEq] at h; subst i; rfl
  | cons x xs ih =>
    rw [address] at h
    split at h
    · rename_i hx
      obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [ih (fun k => f (2*k)) j hj, hx, mle, mix_zero]
    · split at h
      · rename_i hx
        obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp h
        rw [ih (fun k => f (2*k+1)) j hj, hx, mle, mix_one]
      · cases h

@[expose] def sparseMle (xs : List W) (f : Tab) : W :=
  match address xs with
  | some i => f i
  | none => soa3DotLazy128 (eqTable xs) (tabulate (2^xs.length) f)

theorem sparseMle_eq (xs : List W) (f : Tab) : sparseMle xs f = mle xs f := by
  unfold sparseMle
  split
  · exact address_eq _ _ _ (by assumption)
  · exact (eqTable_spec xs).dot f _ (Nat.le_refl _)

@[csimp] theorem mle_csimp : mle = sparseMle :=
  funext fun xs => funext fun f => (sparseMle_eq xs f).symm

/-- Accumulate the two transmitted coefficients with bounded stack in the
number of constraints. Each Boolean lookup costs O(point length), regardless
of the size of the committed table. -/
@[expose] def addMessage (f : Tab) (acc : W × W) (t : W × List W) : W × W :=
  let a := sparseMle t.2.tail (fun i => f (2*i))
  let b := sparseMle t.2.tail (fun i => f (2*i+1))
  let z := gf192AddExec gf192One (t.2.headD gf192Zero)
  (gf192AddExec acc.1 (gf192MulExec t.1 (gf192MulExec z a)),
   gf192AddExec acc.2 (gf192MulExec t.1 (gf192AddExec a b)))

@[expose] def fastMessage (ws : Weights) (f : Tab) : W × W :=
  ws.foldl (addMessage f) (gf192Zero, gf192Zero)

theorem fastMessage_eq (ws : Weights) (f : Tab) : fastMessage ws f = message ws f := by
  have assoc (a b c : W) :
      gf192AddExec (gf192AddExec a b) c = gf192AddExec a (gf192AddExec b c) :=
    gf192RingModel.add_assoc _ _ _
  have addZero (a : W) : gf192AddExec a gf192Zero = a := gf192RingModel.add_zero _
  have zeroAdd (a : W) : gf192AddExec gf192Zero a = a := gf192RingModel.zero_add _
  have aux (ys : Weights) (acc : W × W) :
      ys.foldl (addMessage f) acc =
        (gf192AddExec acc.1 (message ys f).1, gf192AddExec acc.2 (message ys f).2) := by
    induction ys generalizing acc with
    | nil => simp only [List.foldl_nil, message, addZero]
    | cons t ys ih =>
      obtain ⟨c,pt⟩ := t
      rw [List.foldl_cons, ih, message]
      simp only [addMessage, sparseMle_eq, assoc]
  rw [fastMessage, aux, zeroAdd, zeroAdd]

/-- A small batch needs only the vertex index or the original coordinates.
Non-Boolean tails are evaluated on demand against shared oracle halves. -/
inductive Basis : List W → Type where
  | row {xs : List W} (i : Nat) (h : address xs = some i) : Basis xs
  | deferred {xs : List W} (h : address xs = none) : Basis xs

@[expose] def basisFor (xs : List W) : Basis xs :=
  match h : address xs with
  | some i => .row i h
  | none => .deferred h

theorem tail_address {x : W} {xs : List W} {i : Nat} (h : address (x::xs) = some i) :
    address xs = some (i/2) := by
  rw [address] at h
  split at h
  · obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [hj, show 2*j / 2 = j by omega]
  · split at h
    · obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [hj, show (2*j+1) / 2 = j by omega]
    · cases h

@[expose] def Basis.drop : (xs : List W) → Basis xs → Basis xs.tail
  | [], _ => .row 0 rfl
  | _::_, .row i h => .row (i/2) (tail_address h)
  | _::xs, .deferred _ => basisFor xs

/-- Share each half of the current oracle across the entire batch. -/
structure Half (f : Tab) where
  n : Nat
  rows : SoA3GF192
  correct : rows = tabulate n f

@[inline, expose] def Half.read {f : Tab} (half : Half f) (i : Nat) : W :=
  if i < half.n then soa3Get half.rows i else f i

private theorem Half.read_eq {f : Tab} (half : Half f) : half.read = f := by
  funext i
  rw [Half.read]
  split
  · rw [half.correct, tabulate_get _ _ _ (by assumption)]
  · rfl

/-- The low bit selects the first coordinate. Carry the offset and stride
through the recursion so a leaf needs a single indexed read. A Boolean
coordinate eliminates a whole subtree before either endpoint is evaluated. -/
@[expose, specialize] def evalAt (f : Tab) : List W → Nat → Nat → W
  | [], off, _ => f off
  | x::xs, off, stride =>
    if x = gf192Zero then evalAt f xs off (stride*2)
    else if x = gf192One then evalAt f xs (off+stride) (stride*2)
    else
      let a := evalAt f xs off (stride*2)
      let b := evalAt f xs (off+stride) (stride*2)
      gf192AddExec a (GF192Wide.mul x (gf192AddExec a b)).reduce

private theorem evalAt_eq (f : Tab) (xs : List W) (off stride : Nat) :
    evalAt f xs off stride = mle xs (fun i => f (off + stride*i)) := by
  induction xs generalizing off stride with
  | nil => simp only [evalAt, mle, Nat.mul_zero, Nat.add_zero]
  | cons x xs ih =>
    have lo : evalAt f xs off (stride*2) = mle xs (fun i => f (off + stride*(2*i))) := by
      rw [ih]
      simp only [Nat.mul_assoc]
    have hi : evalAt f xs (off+stride) (stride*2) =
        mle xs (fun i => f (off + stride*(2*i+1))) := by
      rw [ih]
      apply congrArg (mle xs)
      funext i
      rw [Nat.mul_assoc stride 2 i, Nat.mul_succ stride (2*i), Nat.add_assoc,
        Nat.add_comm stride (stride*(2*i))]
    simp only [evalAt, mle, lo, hi, GF192Wide.reduce_mul]
    split
    · rename_i h
      rw [h, mix_zero]
    · split
      · rename_i h
        rw [h, mix_one]
      · rfl

@[expose] def Basis.eval {xs : List W} {f : Tab} (half : Half f) : Basis xs → W
  | .row i _ => half.read i
  | .deferred _ => evalAt half.read xs 0 1

theorem Basis.eval_eq {xs : List W} {f : Tab} (half : Half f) (b : Basis xs) :
    b.eval half = sparseMle xs f := by
  rw [sparseMle_eq]
  cases b with
  | row i h =>
    rw [Basis.eval, Half.read_eq]
    exact address_eq xs f i h
  | deferred h =>
    rw [Basis.eval, evalAt_eq, Half.read_eq]
    simp only [Nat.one_mul, Nat.zero_add]

structure Cached where
  term : W × List W
  basis : Basis term.2.tail

@[expose] def prepare (t : W × List W) : Cached := ⟨t, basisFor t.2.tail⟩

@[expose] def Cached.advance (r : W) (t : Cached) : Cached :=
  ⟨(gf192MulExec t.term.1
      (gf192AddExec (gf192AddExec gf192One (t.term.2.headD gf192Zero)) r), t.term.2.tail),
    t.basis.drop t.term.2.tail⟩

private theorem advance_eq (r : W) (ts : List Cached) :
    (ts.map (Cached.advance r)).map Cached.term = advance r (ts.map Cached.term) := by
  simp only [advance, List.map_map]
  rfl

@[expose] def addCached {f g : Tab} (lo : Half f) (hi : Half g)
    (acc : W × W) (t : Cached) : W × W :=
  let a := t.basis.eval lo
  let b := t.basis.eval hi
  let z := gf192AddExec gf192One (t.term.2.headD gf192Zero)
  (gf192AddExec acc.1 (gf192MulExec t.term.1 (gf192MulExec z a)),
   gf192AddExec acc.2 (gf192MulExec t.term.1 (gf192AddExec a b)))

/-- A virtual oracle (e.g. a weighted combination of lifted rows) is
evaluated only once per entry, even though its two projections participate
in every constraint and are needed again after the challenge. -/
structure Halves (n : Nat) (f : Tab) where
  lo : SoA3GF192
  hi : SoA3GF192
  even : lo = tabulate n (fun i => f (2*i))
  odd : hi = tabulate n (fun i => f (2*i+1))

@[expose] def splitRows (n : Nat) (f : Tab) : Halves n f :=
  ⟨tabulate n (fun i => f (2*i)), tabulate n (fun i => f (2*i+1)), rfl, rfl⟩

@[expose] def cachedMessage {n : Nat} {f : Tab} (rows : Halves n f) (ts : List Cached) : W × W :=
  let lo : Half (fun i => f (2*i)) := ⟨n, rows.lo, rows.even⟩
  let hi : Half (fun i => f (2*i+1)) := ⟨n, rows.hi, rows.odd⟩
  ts.foldl (addCached lo hi) (gf192Zero, gf192Zero)

theorem cachedMessage_eq {n : Nat} {f : Tab} (rows : Halves n f) (ts : List Cached) :
    cachedMessage rows ts = fastMessage (ts.map Cached.term) f := by
  have aux (lo : Half (fun i => f (2*i))) (hi : Half (fun i => f (2*i+1))) (a : W × W) :
      ts.foldl (addCached lo hi) a = (ts.map Cached.term).foldl (addMessage f) a := by
    induction ts generalizing a with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.map_cons, List.foldl_cons, ih, addCached, Basis.eval_eq, addMessage]
  exact aux _ _ _

/-- The compaction kernel expects coefficients. Convert (a,b) to (a,a+b)
before folding, and preserve the total reader outside the cached domain. -/
@[expose] def foldOracle {n : Nat} {f : Tab} (rows : Halves n f) (r : W) : Prepared W :=
  let coefficients := tabulate (2*n) fun i =>
    let a := soa3Get rows.lo (i/2)
    if i % 2 = 0 then a else gf192AddExec a (soa3Get rows.hi (i/2))
  let out := soa3FoldLayerLinear coefficients r
  ⟨fun i => if i < n then soa3Get out i else bind r f i⟩

theorem foldOracle_eq {n : Nat} {f : Tab} (rows : Halves n f) (r : W) :
    (foldOracle rows r).read = bind r f := by
  funext i
  simp only [foldOracle, soa3FoldLayerLinear_eq_soa3FoldLayer]
  split
  · rename_i hi
    rw [soa3FoldLayer_get _ _ _ (by rw [buffer_size]; omega),
      tabulate_get _ _ _ (by omega), tabulate_get _ _ _ (by omega)]
    simp only [show 2*i % 2 = 0 by omega, show (2*i+1) % 2 ≠ 0 by omega, ↓reduceIte,
      show 2*i / 2 = i by omega, show (2*i+1) / 2 = i by omega, rows.even, rows.odd,
      tabulate_get _ _ _ hi]
    rfl
  · rfl

/-- Both halves are already evaluations. Interpolate directly into the
owned output instead of interleaving a second coefficient table. -/
@[expose] def foldOracleDirect {n : Nat} {f : Tab} (rows : Halves n f) (r : W) : Prepared W :=
  let out := tabulate n fun i => mix r (soa3Get rows.lo i) (soa3Get rows.hi i)
  ⟨fun i => if i < n then soa3Get out i else bind r f i⟩

@[csimp] theorem foldOracle_csimp : @foldOracle = @foldOracleDirect := by
  funext n f rows r
  refine congrArg Prepared.mk ?_
  change (foldOracle rows r).read = _
  rw [foldOracle_eq]
  funext i
  split
  · rename_i hi
    rw [tabulate_get _ _ _ hi, rows.even, rows.odd, tabulate_get _ _ _ hi,
      tabulate_get _ _ _ hi]
    rfl
  · rfl

/-! ## Large batches

Combine the entire batch into one equality polynomial before the first
round. This keeps live vector storage proportional to the cube even for
a full-domain query schedule. Boolean wire probes use the indexed path. -/

namespace Combined

private abbrev C := gf192RingModel

private def weight : Weights → Tab
  | [], _ => C.zero
  | (c, xs) :: ws, i => C.add (C.mul c (chi xs i)) (weight ws i)

/-- Probe the dot-product characterization with a single nonzero entry. -/
private theorem chi_unit (xs : List W) (i : Nat) (hi : i < 2^xs.length) :
    chi xs i = mle xs (fun j => if j = i then C.one else C.zero) := by
  let e : Tab := fun j => if j = i then C.one else C.zero
  have pick (n : Nat) : dotSpec (chi xs) e n = if i < n then chi xs i else C.zero := by
    induction n with
    | zero => exact (ite_eq_right (Nat.not_lt_zero _)).symm
    | succ n ih =>
      rw [dot_succ, ih]
      change C.add (if i < n then chi xs i else C.zero)
        (C.mul (chi xs n) (if n = i then C.one else C.zero)) = _
      by_cases h : n = i
      · subst n
        rw [ite_eq_left rfl, C.mul_one, ite_eq_right (Nat.lt_irrefl _), C.zero_add,
          ite_eq_left (Nat.lt_succ_self _)]
      · rw [ite_eq_right h, C.mul_zero, C.add_zero]
        simp only [show i < n+1 ↔ i < n by omega]
  have he := pick (2^xs.length)
  rw [dot_mle, ite_eq_left hi] at he
  exact he.symm

/-- Read the old value before giving up ownership of the accumulator.
Repeated addresses contribute to the same cell, in input order. -/
@[inline, expose] def scatter (a : SoA3GF192) (j : Nat) (c : W) : SoA3GF192 :=
  let v := gf192AddExec (soa3Get a j) c
  soa3Set a j v

private theorem scatter_size (a : SoA3GF192) (j : Nat) (c : W) :
    soa3Size (scatter a j c) = soa3Size a := by
  simp only [scatter, soa3Set, soa3Size, Array.size_setIfInBounds]

private theorem scatter_get (a : SoA3GF192) (j : Nat) (c : W) (i : Nat) (hi : i < soa3Size a) :
    soa3Get (scatter a j c) i = C.add (soa3Get a i) (if j = i then c else C.zero) := by
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl]
    suffices ∀ v : W, soa3Get (soa3Set a i v) i = v from this (gf192AddExec (soa3Get a i) c)
    intro v
    have l := Nat.lt_min.mp hi
    have r := Nat.lt_min.mp l.2
    simp only [soa3Set, soa3Get, Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds_self_of_lt l.1,
      Array.getElem?_setIfInBounds_self_of_lt r.1,
      Array.getElem?_setIfInBounds_self_of_lt r.2, Option.getD_some]
  · rw [ite_eq_right h, C.add_zero]
    simp only [scatter, soa3Set, soa3Get, Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds_ne h]

/-- Partition inside the fold to avoid allocating two lists. A Boolean
suffix with a free first coordinate has support on just one adjacent pair. -/
@[expose] def accumulate (n : Nat) (a : SoA3GF192) (t : W × List W) : SoA3GF192 :=
  match address t.2 with
  | some j => scatter a j t.1
  | none =>
    match address t.2.tail with
    | some j =>
      let p := (GF192Wide.mul t.1 (t.2.headD gf192Zero)).reduce
      scatter (scatter a (2*j) (gf192AddExec t.1 p)) (2*j+1) p
    | none =>
      if n = 0 then soa3Empty else
        let b := weightedTable t.1 t.2
        tabulate n fun i => gf192AddExec (soa3Get a i) (soa3Get b i)

private theorem pair_delta (c x : W) (lo hi : Prop) [Decidable lo] [Decidable hi] :
    C.add (if lo then C.add c (C.mul c x) else C.zero) (if hi then C.mul c x else C.zero) =
      C.mul c (mix x (if lo then C.one else C.zero) (if hi then C.one else C.zero)) := by
  have hm (u v : W) : mix x u v = C.add u (C.mul x (C.add u v)) := rfl
  rw [hm]
  by_cases hl : lo <;> by_cases hh : hi <;>
    simp only [hl, hh, ↓reduceIte, C.left_distrib, C.mul_one, C.mul_zero, C.zero_add,
      C.add_zero, C.add_assoc]

private theorem accumulate_eq (a : SoA3GF192) (c : W) (xs : List W)
    (ha : soa3Size a = 2^xs.length) (i : Nat) (hi : i < 2^xs.length) :
    soa3Size (accumulate (2^xs.length) a (c,xs)) = 2^xs.length ∧
    soa3Get (accumulate (2^xs.length) a (c,xs)) i =
      C.add (soa3Get a i) (C.mul c (chi xs i)) := by
  have ai : i < soa3Size a := by rwa [ha]
  cases h : address xs with
  | some j =>
    simp only [accumulate, h]
    refine ⟨(scatter_size _ _ _).trans ha, ?_⟩
    rw [scatter_get _ _ _ _ ai, chi_unit _ _ hi, ← address_eq _ _ _ h]
    split
    · rw [C.mul_one]
    · rw [C.mul_zero]
  | none =>
    cases xs with
    | nil => cases h
    | cons x xs =>
      simp only [accumulate, h, List.tail_cons, List.headD_cons]
      cases ht : address xs with
      | none =>
        rw [ite_eq_right (Nat.ne_of_gt (Nat.two_pow_pos (x::xs).length))]
        refine ⟨buffer_size _ _, ?_⟩
        rw [tabulate_get _ _ _ hi, (weightedTable_spec _ _).2 _ hi]
        rfl
      | some j =>
        refine ⟨(scatter_size _ _ _).trans ((scatter_size _ _ _).trans ha), ?_⟩
        have ai' (k : Nat) (y : W) : i < soa3Size (scatter a k y) := by rwa [scatter_size]
        rw [scatter_get _ _ _ _ (ai' _ _), scatter_get _ _ _ _ ai,
          GF192Wide.reduce_mul, C.add_assoc, chi_unit _ _ hi, mle,
          ← address_eq _ _ _ ht, ← address_eq _ _ _ ht]
        exact congrArg (C.add (soa3Get a i)) (pair_delta c x (2*j = i) (2*j+1 = i))

@[expose] def build (m : Nat) (ws : Weights) : SoA3GF192 :=
  let n := 2^m
  ws.foldl (accumulate n) (tabulate n (fun _ => gf192Zero))

private theorem build_eq (m : Nat) (ws : Weights) (hw : ∀ t ∈ ws, t.2.length = m)
    (i : Nat) (hi : i < 2^m) : soa3Get (build m ws) i = weight ws i := by
  have aux (a : SoA3GF192) (ha : soa3Size a = 2^m) :
      soa3Get (ws.foldl (accumulate (2^m)) a) i = C.add (soa3Get a i) (weight ws i) := by
    induction ws generalizing a with
    | nil => exact (C.add_zero _).symm
    | cons t ws ih =>
      obtain ⟨c,xs⟩ := t
      have he : xs.length = m := hw _ (.head _)
      have ht := accumulate_eq a c xs (by rwa [he]) i (by rwa [he])
      rw [he] at ht
      rw [List.foldl_cons, ih (fun t h => hw t (.tail _ h)) _ ht.1, ht.2]
      exact C.add_assoc _ _ _
  rw [build, aux _ (buffer_size _ _), tabulate_get _ _ _ hi]
  exact C.zero_add _

private def even (f : Tab) : Tab := fun i => f (2*i)
private def delta (f : Tab) : Tab := fun i => C.add (f (2*i)) (f (2*i+1))

private theorem project (c x : W) (xs : List W) (ws : Weights) (i : Nat) :
    even (weight ((c,x::xs)::ws)) i =
      C.add (C.mul (C.mul c (C.add C.one x)) (chi xs i)) (even (weight ws) i) ∧
    delta (weight ((c,x::xs)::ws)) i =
      C.add (C.mul c (chi xs i)) (delta (weight ws) i) := by
  simp only [even, delta, weight, (chi_pair x xs i).1, (chi_pair x xs i).2]
  let y := chi xs i
  let p := C.mul x y
  let a := weight ws (2*i)
  let b := weight ws (2*i+1)
  change C.add (C.mul c (C.add y p)) a = C.add (C.mul (C.mul c (C.add C.one x)) y) a ∧
    C.add (C.add (C.mul c (C.add y p)) a) (C.add (C.mul c p) b) =
      C.add (C.mul c y) (C.add a b)
  constructor
  · rw [C.mul_assoc, C.right_distrib, C.one_mul]
  · rw [C.add_four_interchange, ← C.left_distrib, C.add_assoc y,
      show C.add p p = C.zero from C.add_left_neg p, C.add_zero]

private theorem folded (r : W) (ws : Weights) (m : Nat)
    (hw : ∀ t ∈ ws, t.2.length = m+1) (i : Nat) :
    bind r (weight ws) i = weight (advance r ws) i := by
  induction ws with
  | nil =>
    change C.add C.zero (C.mul r (C.add C.zero C.zero)) = C.zero
    rw [C.zero_add, C.zero_add, C.mul_zero]
  | cons t ws ih =>
    obtain ⟨c,xs⟩ := t
    have h : xs.length = m+1 := hw _ (.head _)
    cases xs with
    | nil => cases h
    | cons x xs =>
      have ih' := ih (fun t ht => hw t (.tail _ ht))
      let a := C.mul c (C.add C.one x)
      let y := chi xs i
      change C.add (even (weight ((c,x::xs)::ws)) i)
        (C.mul r (delta (weight ((c,x::xs)::ws)) i)) =
        C.add (C.mul (C.mul c (C.add (C.add C.one x) r)) y) (weight (advance r ws) i)
      rw [(project c x xs ws i).1, (project c x xs ws i).2, C.left_distrib r,
        C.add_four_interchange, ← ih', C.left_distrib c (C.add C.one x) r, C.right_distrib,
        ← C.mul_assoc r, C.mul_comm r c]
      rfl

private theorem dot_axpy (c : W) (a b f : Tab) (n : Nat) :
    dotSpec (fun i => C.add (C.mul c (a i)) (b i)) f n =
      C.add (C.mul c (dotSpec a f n)) (dotSpec b f n) := by
  induction n with
  | zero =>
    change C.zero = C.add (C.mul c C.zero) C.zero
    rw [C.mul_zero, C.add_zero]
  | succ n ih =>
    simp only [dot_succ, ih]
    change C.add (C.add (C.mul c (dotSpec a f n)) (dotSpec b f n))
      (C.mul (C.add (C.mul c (a n)) (b n)) (f n)) =
      C.add (C.mul c (C.add (dotSpec a f n) (C.mul (a n) (f n))))
        (C.add (dotSpec b f n) (C.mul (b n) (f n)))
    rw [C.right_distrib, C.mul_assoc, C.add_four_interchange, ← C.left_distrib]

private theorem dot_zero (f : Tab) (n : Nat) : dotSpec (fun _ => C.zero) f n = C.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot_succ, ih]
    exact (C.zero_add _).trans (C.zero_mul _)

private theorem projected (f : Tab) (ws : Weights) (m : Nat)
    (hw : ∀ t ∈ ws, t.2.length = m+1) :
    (dotSpec (even (weight ws)) (even f) (2^m),
     dotSpec (delta (weight ws)) (delta f) (2^m)) = message ws f := by
  induction ws with
  | nil =>
    have d : delta (weight []) = (fun _ => C.zero) := funext fun _ => C.zero_add _
    rw [d, dot_zero, show even (weight []) = (fun _ => C.zero) by rfl, dot_zero]
    rfl
  | cons t ws ih =>
    obtain ⟨c,xs⟩ := t
    have h : xs.length = m+1 := hw _ (.head _)
    cases xs with
    | nil => cases h
    | cons x xs =>
      have len := Nat.succ.inj h
      have ih' := ih (fun t ht => hw t (.tail _ ht))
      rw [show even (weight ((c,x::xs)::ws)) =
          (fun i => C.add (C.mul (C.mul c (C.add C.one x)) (chi xs i)) (even (weight ws) i))
            from funext fun i => (project c x xs ws i).1,
        show delta (weight ((c,x::xs)::ws)) =
          (fun i => C.add (C.mul c (chi xs i)) (delta (weight ws) i))
            from funext fun i => (project c x xs ws i).2,
        dot_axpy, dot_axpy, message, ← ih', ← len, dot_mle, dot_mle, C.mul_assoc]
      have hd : mle xs (delta f) =
          gf192AddExec (mle xs (even f)) (mle xs (fun i => f (2*i+1))) :=
        mle_add xs (even f) (fun i => f (2*i+1))
      rw [hd]
      rfl

@[expose] def difference {n : Nat} {f : Tab} (a : Halves n f) : SoA3GF192 :=
  tabulate n fun i => gf192AddExec (soa3Get a.lo i) (soa3Get a.hi i)

private theorem diff_eq {n : Nat} {f : Tab} (a : Halves n f) (i : Nat) (hi : i < n) :
    soa3Get (difference a) i = delta f i := by
  rw [difference, tabulate_get _ _ _ hi, a.even, a.odd, tabulate_get _ _ _ hi,
    tabulate_get _ _ _ hi]
  rfl

@[expose] def coefficients {n : Nat} {f g : Tab} (a : Halves n g) (b : Halves n f) : W × W :=
  (soa3DotLazy128 a.lo b.lo, soa3DotLazy128 (difference a) (difference b))

private theorem coeff_eq {m : Nat} {f g : Tab} (a : Halves (2^m) g) (b : Halves (2^m) f)
    (ws : Weights) (hw : ∀ t ∈ ws, t.2.length = m+1)
    (hg : ∀ i < 2^(m+1), g i = weight ws i) :
    coefficients a b = fastMessage ws f := by
  rw [fastMessage_eq, ← projected f ws m hw, coefficients]
  have he (i : Nat) (hi : i < 2^m) : g (2*i) = weight ws (2*i) :=
    hg _ (by rw [Nat.pow_succ]; omega)
  congr 1
  · rw [a.even, b.even, soa3DotLazy128_eq_soa3Dot, soa3Dot_eq, ← List.range_eq_range',
      buffer_size, buffer_size, Nat.min_self]
    exact dot_congr _ _ _ _ _ (fun i hi => (tabulate_get _ _ _ hi).trans (he i hi))
      (fun i hi => tabulate_get _ _ _ hi)
  · have sz {u : Tab} (t : Halves (2^m) u) : soa3Size (difference t) = 2^m := buffer_size _ _
    rw [soa3DotLazy128_eq_soa3Dot, soa3Dot_eq, ← List.range_eq_range', sz, sz, Nat.min_self]
    refine dot_congr _ _ _ _ _ ?_ (diff_eq b)
    intro i hi
    rw [diff_eq a i hi, delta, he i hi, hg _ (by rw [Nat.pow_succ]; omega)]
    rfl

end Combined

/-- Evaluate a batch of prescribed linear forms. The circuit compiler
uses Boolean points for individual private wire and mask coordinates. -/
@[expose] def fastTotal (ws : Weights) (f : Tab) : W :=
  ws.foldl (fun acc t => gf192AddExec acc (gf192MulExec t.1 (sparseMle t.2 f))) gf192Zero

theorem fastTotal_eq (ws : Weights) (f : Tab) : fastTotal ws f = total ws f := by
  have aux (ys : Weights) (acc : W) :
      ys.foldl (fun v t => gf192AddExec v (gf192MulExec t.1 (sparseMle t.2 f))) acc =
        gf192AddExec acc (total ys f) := by
    induction ys generalizing acc with
    | nil => exact (gf192RingModel.add_zero _).symm
    | cons t ys ih =>
      obtain ⟨c,pt⟩ := t
      rw [List.foldl_cons, ih, total]
      dsimp only
      rw [sparseMle_eq]
      exact gf192RingModel.add_assoc _ _ _
  rw [fastTotal, aux]
  exact gf192RingModel.zero_add _

end Gruen

namespace Sumcheck

/-! One algebraic prover and receiver for all transcript widths. The step
function absorbs the full message, and draw projects a challenge from its
result. Both operations are fixed before executing any round. -/
variable {Seed : Type} (step : Seed → W × W → Seed) (draw : Seed → W)

/-- Return the cached folded oracle alongside the messages. The next stage
can commit to it directly without repeating any of the folds. -/
@[expose, specialize] def runSCFolded : Nat → Nat → Seed → Weights → Tab → Rounds × Tab
  | 0, _, _, _, f => ([], f)
  | k+1, m, seed, ws, f =>
    let p := Gruen.fastMessage ws f
    let s := step seed p
    let r := draw s
    let out := runSCFolded k (m-1) s (Gruen.advance r ws) (materialize (2^(m-1)) (bind r f)).read
    (p :: out.1, out.2)

@[expose, specialize] def runCached : Nat → Nat → Seed → List Gruen.Cached → Tab → Rounds × Tab
  | 0, _, _, _, f => ([], f)
  | k+1, m, seed, ts, f =>
    let n := 2^(m-1)
    let rows := Gruen.splitRows n f
    let p := Gruen.cachedMessage rows ts
    let s := step seed p
    let r := draw s
    let g := (Gruen.foldOracle rows r).read
    if k = 0 then ([p], g)
    else
      let out := runCached k (m-1) s (ts.map (Gruen.Cached.advance r)) g
      (p :: out.1, out.2)

theorem runCached_eq (k m : Nat) (seed : Seed) (ts : List Gruen.Cached) (f : Tab) :
    runCached step draw k m seed ts f =
      runSCFolded step draw k m seed (ts.map Gruen.Cached.term) f := by
  induction k generalizing m seed ts f with
  | zero => rfl
  | succ k ih =>
    simp only [runCached, runSCFolded, Gruen.cachedMessage_eq, Gruen.foldOracle_eq, materialize_eq,
      ih, Gruen.advance_eq]
    split
    · subst k
      rfl
    · rfl

@[expose, specialize] def runCombined : Nat → Nat → Seed → Tab → Tab → Rounds × Tab
  | 0, _, _, _, f => ([], f)
  | k+1, m, seed, g, f =>
    let n := 2^(m-1)
    let a := Gruen.splitRows n g
    let b := Gruen.splitRows n f
    let p := Gruen.Combined.coefficients a b
    let s := step seed p
    let r := draw s
    let out := runCombined k (m-1) s (Gruen.foldOracle a r).read (Gruen.foldOracle b r).read
    (p :: out.1, out.2)

private theorem runCombined_eq (k m : Nat) (seed : Seed) (ws : Weights) (g f : Tab)
    (hk : k ≤ m) (hw : ∀ t ∈ ws, t.2.length = m)
    (hg : ∀ i < 2^m, g i = Gruen.Combined.weight ws i) :
    runCombined step draw k m seed g f = runSCFolded step draw k m seed ws f := by
  induction k generalizing m seed ws g f with
  | zero => rfl
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [runCombined, runSCFolded, Nat.add_sub_cancel,
        Gruen.Combined.coeff_eq _ _ ws hw hg, Gruen.foldOracle_eq, materialize_eq]
      let s := step seed (Gruen.fastMessage ws f)
      let r := draw s
      rw [ih m s (Gruen.advance r ws) (bind r g) (bind r f) (by omega)]
      · intro t ht
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
        exact (List.length_tail (l := u.2)).trans (by rw [hw u hu, Nat.add_sub_cancel])
      · intro i hi
        rw [← Gruen.Combined.folded _ _ m hw, bind, hg _ (by rw [Nat.pow_succ]; omega),
          hg _ (by rw [Nat.pow_succ]; omega)]
        rfl

@[expose, specialize] def runPrepared (k m : Nat) (seed : Seed) (ws : Weights) (f : Tab) :
    Rounds × Tab :=
  if k = 0 then ([], f)
  else if k ≤ m ∧ (2^m ≤ ws.length ∨ 64 < ws.countP (fun t => (Gruen.address t.2).isNone)) ∧
      ws.all (fun t => t.2.length == m) = true then
    runCombined step draw k m seed (soa3Get (Gruen.Combined.build m ws)) f
  else runCached step draw k m seed (ws.map Gruen.prepare) f

@[csimp] theorem runSCFolded_csimp : @runSCFolded = @runPrepared := by
  funext Seed step draw k m seed ws f
  rw [runPrepared]
  split
  · subst k; rfl
  · split
    · rename_i h
      have hw : ∀ t ∈ ws, t.2.length = m :=
        fun t ht => beq_iff_eq.mp (List.all_eq_true.mp h.2.2 t ht)
      exact (runCombined_eq step draw k m seed ws _ f h.1 hw (Gruen.Combined.build_eq m ws hw)).symm
    · rw [runCached_eq, List.map_map, show Gruen.Cached.term ∘ Gruen.prepare = id by rfl,
        List.map_id]

@[expose] def runSC (k m : Nat) (seed : Seed) (ws : Weights) (f : Tab) : Rounds :=
  (runSCFolded step draw k m seed ws f).1

/-- Receiver. Reject both truncated and overlong transcripts. -/
@[expose, specialize] def replaySC : Nat → Seed → Weights → W → Rounds →
    Option (Seed × Weights × W × List W)
  | 0, seed, ws, claim, [] => some (seed, ws, claim, [])
  | k+1, seed, ws, claim, p :: rest =>
    let s := step seed p
    let r := draw s
    let v := Gruen.eval gf192RingModel claim p r
    (replaySC k s (Gruen.advance r ws) v rest).map fun (s',ws',v',rs) =>
      (s',ws',v',r :: rs)
  | _, _, _, _, _ => none

/-! ## Replaying a block of challenges

Neither the Fiat–Shamir step nor the reconstructed scalar reads the
remaining points. Derive the entire short challenge tape first and then
visit the list once. Boolean prefixes select a coefficient in a shared
table, including prefixes followed by arbitrary non-Boolean coordinates. -/
namespace Replay

private abbrev C := gf192RingModel

private def factor : List W → List W → W
  | [], _ => C.one
  | x::xs, pt =>
    C.mul (C.add (C.add C.one (pt.headD gf192Zero)) x) (factor xs pt.tail)

private def vertex : Nat → List W → Option Nat
  | 0, _ => some 0
  | n+1, pt =>
    let b := pt.headD gf192Zero
    if b = gf192Zero then (vertex n pt.tail).map fun i => 2*i
    else if b = gf192One then (vertex n pt.tail).map fun i => 2*i+1
    else none

private theorem vertex_eq (xs pt : List W) (i : Nat) (h : vertex xs.length pt = some i) :
    i < 2^xs.length ∧ factor xs pt = Gruen.chi xs i := by
  induction xs generalizing pt i with
  | nil =>
    simp only [List.length_nil, vertex, Option.some.injEq] at h
    subst i
    exact ⟨Nat.zero_lt_one,rfl⟩
  | cons x xs ih =>
    simp only [List.length_cons, vertex] at h
    rw [List.length_cons, Nat.pow_succ, factor]
    split at h
    · rename_i hz
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨lt, eq⟩ := ih _ _ hj
      refine ⟨by omega, ?_⟩
      rw [hz, eq, Gruen.chi, show 2*j / 2 = j by omega, ite_eq_left (by omega : 2*j%2 = 0)]
      change C.mul (C.add (C.add C.one C.zero) x) _ = C.add _ (C.mul x _)
      rw [C.add_zero, C.right_distrib, C.one_mul]
    · split at h
      · rename_i ho
        obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨lt, eq⟩ := ih _ _ hj
        refine ⟨by omega, ?_⟩
        rw [ho, eq, Gruen.chi, show (2*j+1) / 2 = j by omega,
          ite_eq_right (by omega : (2*j+1)%2 ≠ 0)]
        change C.mul (C.add (C.add C.one C.one) x) _ = C.mul x _
        rw [show C.add C.one C.one = C.zero from C.add_left_neg C.one, C.zero_add]
      · cases h

private def reweight (xs : List W) (ws : Weights) : Weights :=
  ws.map fun t => (C.mul t.1 (factor xs t.2), t.2.drop xs.length)

private theorem reweight_step (x : W) (xs : List W) (ws : Weights) :
    reweight xs (Gruen.advance x ws) = reweight (x::xs) ws := by
  rw [reweight, Gruen.advance, List.map_map, reweight]
  apply List.map_congr_left
  intro t _
  rcases t with ⟨c,pt⟩
  simp only [Function.comp_apply, factor, List.length_cons]
  apply Prod.ext
  · exact C.mul_assoc _ _ _
  · change pt.tail.drop xs.length = pt.drop (xs.length + 1)
    cases pt <;> simp only [List.tail_nil, List.drop_nil, List.tail_cons, List.drop_succ_cons]

def applyBlock (xs : List W) (ws : Weights) : Weights :=
  if xs.length ≤ 4 then
    let a := Gruen.eqTable xs
    ws.map fun t =>
      let k := match vertex xs.length t.2 with
        | none => factor xs t.2
        | some i => soa3Get a i
      (gf192MulExec t.1 k, t.2.drop xs.length)
  else reweight xs ws

private theorem applyBlock_eq (xs : List W) (ws : Weights) :
    applyBlock xs ws = reweight xs ws := by
  unfold applyBlock
  split
  · unfold reweight
    apply List.map_congr_left
    intro t _
    cases h : vertex xs.length t.2 with
    | none => rfl
    | some i =>
      obtain ⟨lt,eq⟩ := vertex_eq _ _ _ h
      simp only [(Gruen.eqTable_spec xs).get _ lt, eq]
      rfl
  · rfl

private theorem replay_eq (k : Nat) (s : Seed) (ws : Weights) (v : W) (ms : Rounds) :
    replaySC step draw k s ws v ms =
      (replaySC step draw k s [] v ms).map fun (e,_,y,xs) =>
        (e,reweight xs ws,y,xs) := by
  induction k generalizing s ws v ms with
  | zero =>
    cases ms with
    | nil =>
      have h : reweight [] ws = ws := by
        simp only [reweight, factor, C.mul_one, List.length_nil, List.drop_zero]
        exact List.map_id _
      simp only [replaySC, Option.map_some, h]
    | cons => rfl
  | succ k ih =>
    cases ms with
    | nil => rfl
    | cons p ps =>
      simp only [replaySC]
      rw [ih]
      have h : Gruen.advance (draw (step s p)) [] = [] := rfl
      rw [h, Option.map_map, Option.map_map]
      refine congrArg (fun φ => Option.map φ _) (funext fun t => ?_)
      rcases t with ⟨e,us,y,xs⟩
      simp only [Function.comp_apply, reweight_step]

end Replay

@[expose, specialize] def replayBlock (k : Nat) (s : Seed) (ws : Weights) (v : W) (ms : Rounds) :=
  (replaySC step draw k s [] v ms).map fun (e,_,y,xs) =>
    (e,Replay.applyBlock xs ws,y,xs)

@[csimp] theorem replaySC_csimp : @replaySC = @replayBlock := by
  funext Seed step draw k s ws v ms
  rw [Replay.replay_eq, replayBlock]
  simp only [Replay.applyBlock_eq]

theorem runSC_length (k m : Nat) (seed : Seed) (ws : Weights) (f : Tab) :
    (runSC step draw k m seed ws f).length = k := by
  unfold runSC
  induction k generalizing m seed ws f with
  | zero => rfl
  | succ k ih => simp only [runSCFolded, List.length_cons, ih]

theorem replaySC_runSCFolded (k m : Nat) (seed : Seed) (ws : Weights) (f : Tab) :
    ∃ (s : Seed) (ws' : Weights) (rs : List W), rs.length = k ∧
      (runSCFolded step draw k m seed ws f).2 = rs.foldl (fun g x => bind x g) f ∧
      replaySC step draw k seed ws (total ws f) (runSCFolded step draw k m seed ws f).1 =
        some (s, ws', total ws' (runSCFolded step draw k m seed ws f).2, rs) := by
  induction k generalizing m seed ws f with
  | zero => exact ⟨seed, ws, [], rfl, rfl, rfl⟩
  | succ k ih =>
    let s := step seed (Gruen.message ws f)
    let r := draw s
    obtain ⟨s', ws', rs, hlen, hf, he⟩ := ih (m-1) s (Gruen.advance r ws) (bind r f)
    refine ⟨s', ws', r :: rs, congrArg Nat.succ hlen, ?_, ?_⟩
    · simp only [runSCFolded, Gruen.fastMessage_eq, materialize_eq, List.foldl_cons]
      exact hf
    · simp only [runSCFolded, Gruen.fastMessage_eq, materialize_eq, replaySC, Gruen.eval_message]
      rw [he]
      rfl

theorem replaySC_runSC (k m : Nat) (seed : Seed) (ws : Weights) (f : Tab) :
    ∃ (s : Seed) (ws' : Weights) (rs : List W), rs.length = k ∧
      replaySC step draw k seed ws (total ws f) (runSC step draw k m seed ws f) =
        some (s, ws', total ws' (rs.foldl (fun g x => bind x g) f), rs) := by
  obtain ⟨s, ws', rs, hl, hf, he⟩ := replaySC_runSCFolded step draw k m seed ws f
  rw [hf] at he
  exact ⟨s, ws', rs, hl, he⟩

theorem replaySC_lengths {k m : Nat} {seed s : Seed} {ws ws' : Weights} {claim claim' : W}
    {msgs : Rounds} {rs : List W} (hw : ∀ t ∈ ws, t.2.length = m)
    (h : replaySC step draw k seed ws claim msgs = some (s,ws',claim',rs)) :
    ∀ t ∈ ws', t.2.length = m-k := by
  induction k generalizing m seed ws claim msgs rs s ws' claim' with
  | zero =>
    cases msgs with
    | nil =>
      simp only [replaySC, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2.1, Nat.sub_zero]
      exact hw
    | cons => cases h
  | succ k ih =>
    cases msgs with
    | nil => cases h
    | cons p rest =>
      let seed' := step seed p
      let r := draw seed'
      let v := Gruen.eval gf192RingModel claim p r
      have ht : ∀ t ∈ Gruen.advance r ws, t.2.length = m-1 := by
        intro t hmem
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmem
        exact (List.length_tail (l := a.2)).trans (congrArg (· - 1) (hw a ha))
      simp only [replaySC] at h
      cases he : replaySC step draw k seed' (Gruen.advance r ws) v rest with
      | none => rw [he] at h; cases h
      | some out =>
        obtain ⟨s', ws'', cl, rs'⟩ := out
        rw [he] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        rw [Nat.add_comm k 1, ← Nat.sub_sub]
        exact ih ht he

/-- The receiver consumes precisely k messages. The final seed chains all
of them in order, and the returned coins are exactly the post-message draws. -/
theorem replaySC_trace {k : Nat} {seed s : Seed} {ws ws' : Weights} {claim claim' : W}
    {msgs : Rounds} {rs : List W}
    (h : replaySC step draw k seed ws claim msgs = some (s,ws',claim',rs)) :
    msgs.length = k ∧ s = msgs.foldl step seed ∧
      rs = ((msgs.scanl step seed).tail.map draw) := by
  induction k generalizing seed ws claim msgs rs with
  | zero =>
    cases msgs with
    | nil =>
      simp only [replaySC, Option.some.injEq, Prod.mk.injEq] at h
      rw [List.scanl_nil]; exact ⟨rfl, h.1.symm, h.2.2.2.symm⟩
    | cons => cases h
  | succ k ih =>
    cases msgs with
    | nil => cases h
    | cons p rest =>
      let seed' := step seed p
      let r := draw seed'
      let v := Gruen.eval gf192RingModel claim p r
      simp only [replaySC] at h
      cases he : replaySC step draw k seed' (Gruen.advance r ws) v rest with
      | none => rw [he] at h; cases h
      | some out =>
        obtain ⟨s', ws'', cl, rs'⟩ := out
        rw [he] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl,rfl,rfl,rfl⟩ := h
        obtain ⟨n,endSeed,coins⟩ := ih he
        refine ⟨congrArg Nat.succ n, endSeed, ?_⟩
        have unroll (ys : Rounds) : ys.scanl step seed' = seed' :: (ys.scanl step seed').tail := by
          cases ys <;> simp only [List.scanl_nil, List.scanl_cons, List.tail_cons]
        rw [coins, List.scanl_cons, List.tail_cons, unroll]
        rfl

end Sumcheck

end Aurora.Exec.Scaled
