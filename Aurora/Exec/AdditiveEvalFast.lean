module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Exec.ReedSolomon
public import Aurora.Exec.WhirAlgebra

/-!
# Additive FFT over the binary subfield of GF(2^192)

The output domain is exactly the one used by the monomial Reed–Solomon encoder,
in natural index order. Write q₀(X) = X, bᵣ = qᵣ(rsPoint (2^r)) and
qᵣ₊₁ = qᵣ² + bᵣ qᵣ. Coefficient i multiplies the product of qᵣ for the set bits
of i. These monic polynomials form a triangular basis. This convention omits
the normalizations in the LCH butterflies, so the two coefficient formats
must be kept distinct.

At each node, adjacent points have the same image under X ↦ X(X+b).
The low coefficient bit selects E or O in F(X) = E(X(X+b)) + X O(X(X+b)).
The executable transform batches all sibling subproblems in one SoA buffer.
The expansion to monomials below is a specification and is absent from evaluation.
-/

set_option autoImplicit false
public section

namespace Aurora.Exec.FieldsSoA
namespace Additive

abbrev C := gf192RingModel

@[inline, expose] def scalar (x : UInt64) : GF192Word := ⟨x, 0, 0⟩

theorem scale_mul (s : UInt64) (v : GF192Word) :
    gf192ScaleGF64Exec s v = C.mul (scalar s) v := by
  apply gf192_eq_of_toSyntax
  change _ = toSyntaxGF192 (gf192MulExec _ _)
  rw [gf192ScaleGF64Exec_eq_syntax, gf192MulExec_eq_syntax]
  rfl

theorem scalar_mul (x y : UInt64) :
    scalar (gf64MulExec x y) = C.mul (scalar x) (scalar y) := by
  rw [← scale_mul]
  have h := congrArg GF192Word.w1 (scale_mul x C.zero)
  rw [C.mul_zero] at h
  change gf64MulExec x 0 = 0 at h
  simp only [scalar, gf192ScaleGF64Exec, h]

theorem scalar_xor (x y : UInt64) :
    scalar (x ^^^ y) = C.add (scalar x) (scalar y) := by
  change _ = gf192AddExec _ _
  simp only [scalar, gf192AddExec, UInt64.xor_zero]

/-- Public constants zero and one need no multiplication. -/
@[inline, expose] def scalePublic (b : UInt64) (x : GF192Word) : GF192Word :=
  if b = 0 then gf192Zero else if b = 1 then x else
    ⟨scaleLane b x.w0, scaleLane b x.w1, scaleLane b x.w2⟩

theorem scalePublic_mul (b : UInt64) (x : GF192Word) :
    scalePublic b x = C.mul (scalar b) x := by
  unfold scalePublic
  split
  · subst b; exact (C.zero_mul x).symm
  · split
    · subst b; exact (C.one_mul x).symm
    · rw [← scale_mul]
      simp only [scaleLane_eq, gf192ScaleGF64Exec]

/-- Unnormalized Artin–Schreier projection. The first level has b = 1. -/
@[inline, expose] def project (b x : UInt64) := scaleLane x (x ^^^ b)

theorem project_mul (b x : UInt64) : project b x = gf64MulExec x (x ^^^ b) :=
  scaleLane_eq _ _

theorem project_xor (b x y : UInt64) :
    project b (x ^^^ y) = project b x ^^^ project b y := by
  suffices h : scalar (project b (x ^^^ y)) = scalar (project b x ^^^ project b y) from
    congrArg GF192Word.w0 h
  simp only [project_mul, scalar_mul, scalar_xor]
  let u := scalar x
  let v := scalar y
  let w := scalar b
  have sq : C.mul (C.add u v) (C.add u v) = C.add (C.mul u u) (C.mul v v) := by
    have cancel : C.add (C.mul u v) (C.mul u v) = C.zero := C.add_left_neg _
    rw [C.right_distrib, C.left_distrib, C.left_distrib, C.mul_comm v u,
        C.add_assoc, ← C.add_assoc (C.mul u v), cancel, C.zero_add]
  change C.mul (C.add u v) (C.add (C.add u v) w) =
      C.add (C.mul u (C.add u w)) (C.mul v (C.add v w))
  rw [C.left_distrib, sq, C.right_distrib, C.left_distrib, C.left_distrib,
      C.add_four_interchange]

theorem project_pair (b x : UInt64) : project b (x ^^^ b) = project b x := by
  have h : scalar (project b (x ^^^ b)) = scalar (project b x) := by
    simp only [project_mul, UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero, scalar_mul]
    exact C.mul_comm _ _
  exact congrArg GF192Word.w0 h

/-- One representative of each pair is sufficient. -/
@[expose] def image (k : Nat) (p : Nat → UInt64) : Array UInt64 :=
  let b := p 1
  Array.ofFn fun i : Fin (2^k) => project b (p (2*i.val))

/-- Keep the projected array a separate argument. Returning a function from
`image` would let the compiler rebuild its array at every lookup. -/
@[inline, expose] def point (table : Array UInt64) (j : Nat) := table.getD j 0

private theorem image_get (k : Nat) (p : Nat → UInt64) (i : Nat) (hi : i < 2^k) :
    point (image k p) i = project (p 1) (p (2*i)) := by
  simp [point, image, Array.getD, hi]

private theorem even_xor_one (i : Nat) : (2*i) ^^^ 1 = 2*i + 1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor]
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.testBit_add_one, Nat.testBit_add_one, Nat.testBit_add_one,
      show (2*i+1)/2 = (2*i)/2 by omega]
    simp

theorem image_linear (k : Nat) (p : Nat → UInt64)
    (hp : ∀ i < 2^(k+1), ∀ j < 2^(k+1), p (i ^^^ j) = p i ^^^ p j) :
    ∀ i < 2^k, ∀ j < 2^k, point (image k p) (i ^^^ j) = point (image k p) i ^^^ point (image k p) j := by
  intro i hi j hj
  have shift : 2*(i ^^^ j) = 2*i ^^^ 2*j := by
    simpa only [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm 2] using
      (Nat.shiftLeft_xor_distrib (a := i) (b := j) (i := 1))
  simp only [Nat.pow_succ] at hp
  rw [image_get _ _ _ (Nat.xor_lt_two_pow hi hj), image_get _ _ _ hi, image_get _ _ _ hj,
      shift, hp _ (by omega) _ (by omega), project_xor]

theorem image_pair (k : Nat) (p : Nat → UInt64)
    (hp : ∀ i < 2^(k+1), ∀ j < 2^(k+1), p (i ^^^ j) = p i ^^^ p j)
    (i : Nat) (hi : i < 2^(k+1)) : point (image k p) (i/2) = project (p 1) (p i) := by
  simp only [Nat.pow_succ] at hi hp
  rw [image_get _ _ _ (by omega)]
  by_cases even : 2*(i/2) = i
  · rw [even]
  · have eq : p (2*(i/2)) ^^^ p 1 = p i := by
      rw [← hp _ (by omega) _ (by omega), even_xor_one, show 2*(i/2)+1 = i by omega]
    rw [← project_pair (p 1) (p (2*(i/2))), eq]

/-- Coefficient-wise sum with implicit zero extension. -/
@[expose] def plus : List GF192Word → List GF192Word → List GF192Word
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => C.add a b :: plus as bs

/-- Substitute X(X+b) in an ascending list of monomial coefficients. -/
@[expose] def substQuad (b : GF192Word) : List GF192Word → List GF192Word
  | [] => []
  | [a] => [a]
  | a :: v :: vs =>
    let t := substQuad b (v :: vs)
    a :: plus (t.map (C.mul b)) (C.zero :: t)

theorem horner_plus (x : GF192Word) (a b : List GF192Word) :
    horner C x (plus a b) = C.add (horner C x a) (horner C x b) := by
  induction a generalizing b with
  | nil => rw [plus, horner, C.zero_add]
  | cons a as ih =>
    cases b with
    | nil => simp only [plus, horner, C.add_zero]
    | cons b bs =>
      rw [plus, horner, ih, horner, horner, C.left_distrib,
          C.add_four_interchange]

theorem horner_scale (x b : GF192Word) (a : List GF192Word) :
    horner C x (a.map (C.mul b)) = C.mul b (horner C x a) := by
  induction a with
  | nil => rw [List.map_nil, horner, C.mul_zero]
  | cons h t ih =>
    rw [List.map_cons, horner, ih, horner, C.left_distrib,
        ← C.mul_assoc x, C.mul_comm x b, C.mul_assoc]

theorem horner_substQuad (x b : GF192Word) (a : List GF192Word) :
    horner C x (substQuad b a) = horner C (C.mul x (C.add x b)) a := by
  induction a with
  | nil => rfl
  | cons h t ih =>
    cases t with
    | nil => simp only [substQuad, horner, C.mul_zero, C.add_zero]
    | cons v vs =>
      conv => rhs; rw [horner]
      rw [substQuad, horner, horner_plus, horner_scale, horner, C.zero_add, ih,
          C.add_comm (C.mul b _), ← C.right_distrib, C.mul_assoc]

/-- Low bit d of a novel-basis index picks either the even or odd subtree. -/
@[expose] def splitColumn (k d : Nat) (a : SoA3GF192) : SoA3GF192 :=
  let pick := fun (lane : Array UInt64) =>
    Array.ofFn fun i : Fin (2^k) => lane.getD (2*i.val + d) 0
  ⟨pick a.l0, pick a.l1, pick a.l2⟩

/-- Reference monomial expansion. The polynomial variable is arbitrary, so this
can also be evaluated outside the FFT domain. -/
@[expose] def expand : Nat → (Nat → UInt64) → SoA3GF192 → List GF192Word
  | 0, _, a => [soa3Get a 0]
  | k+1, p, a =>
    let q := point (image k p)
    let b := scalar (p 1)
    let e := expand k q (splitColumn k 0 a)
    let o := expand k q (splitColumn k 1 a)
    plus (substQuad b e) (C.zero :: substQuad b o)

theorem horner_expand_step (k : Nat) (p : Nat → UInt64) (a : SoA3GF192) (x : GF192Word) :
    horner C x (expand (k+1) p a) =
      let y := C.mul x (C.add x (scalar (p 1)))
      C.add (horner C y (expand k (point (image k p)) (splitColumn k 0 a)))
        (C.mul x (horner C y (expand k (point (image k p)) (splitColumn k 1 a)))) := by
  rw [expand, horner_plus, horner, C.zero_add, horner_substQuad, horner_substQuad]

/-- Materialize each product once before projecting its three limbs. -/
@[inline, expose] def tabulate (n : Nat) (f : Nat → GF192Word) : SoA3GF192 :=
  let out := Array.ofFn fun i : Fin n => f i.val
  ⟨out.map GF192Word.w0, out.map GF192Word.w1, out.map GF192Word.w2⟩

theorem tabulate_get (n : Nat) (f : Nat → GF192Word) (i : Nat) (hi : i < n) :
    soa3Get (tabulate n f) i = f i := by
  simp [tabulate, soa3Get, Array.getD, hi]

theorem tabulate_size (n : Nat) (f : Nat → GF192Word) : soa3Size (tabulate n f) = n := by
  simp [tabulate, soa3Size]

/-- Seed all three owned lanes in one pass using the same writer as the
shifted FFT. The temporary array of extension elements is specification-only. -/
@[csimp] theorem tabulate_eq : tabulate = Scaled.tabulate := by
  funext n f
  have loop (r i : Nat) :
      let t := tabulate i f
      Scaled.fill f r i t.l0 t.l1 t.l2 = tabulate (i+r) f := by
    induction r generalizing i with
    | zero => rfl
    | succ r ih =>
      have step : tabulate (i+1) f = soa3Push (tabulate i f) (f i) := by
        simp only [tabulate, Array.ofFn_succ, Array.map_push, soa3Push]
        rfl
      dsimp only at ih ⊢
      rw [Scaled.fill, show i+(r+1) = i+1+r by omega, ← ih (i+1), step]
      rfl
  have h := (loop n 0).symm
  rw [Nat.zero_add] at h
  simpa only [tabulate, Scaled.tabulate, Array.ofFn_zero, Array.map_empty,
    Array.emptyWithCapacity_eq] using h

/-- A materialized transform with a choice of input basis. The number of
evaluation points is 2^(rate+k) for a message of length 2^k. At each node
the cost beyond splitting is one scale per output and one projection per
pair. The projected table is shared by the two recursive calls. -/
@[specialize, expose] def transform {α : Type} (read : α → GF192Word)
    (split : Nat → UInt64 → α → α × α) (rate : Nat) :
    Nat → (Nat → UInt64) → α → SoA3GF192
  | 0, _, a => tabulate (2^rate) fun _ => read a
  | k+1, p, a =>
    let q := point (image (rate+k) p)
    let (u,v) := split k (p 1) a
    let e := transform read split rate k q u
    let o := transform read split rate k q v
    tabulate (2^(rate+k+1)) fun i =>
      gf192AddExec (soa3Get e (i/2)) (scalePublic (p i) (soa3Get o (i/2)))


/-! ## Batch every subproblem of the same depth in one SoA table

Column `u` at stride `s` occupies `s*i + u`. The child transform has
twice that stride. A butterfly thus combines two contiguous slices,
without a parity gather or any new arrays between stages. -/
namespace Linear

private theorem untouched (a : Array UInt64) (i j : Nat) (x : UInt64) (ne : i ≠ j) :
    (a.setIfInBounds i x).getD j 0 = a.getD j 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne ne,
      ← Array.getD_eq_getD_getElem?]

private theorem replaced (a : Array UInt64) (i : Nat) (x : UInt64) (hi : i < a.size) :
    (a.setIfInBounds i x).getD i 0 = x := by
  rw [← Array.getElem_eq_getD (h := by simpa using hi), Array.getElem_setIfInBounds_self]

private theorem lane_size (op : Butterfly) (s r i : Nat) (a : Array UInt64) :
    (lchLaneWith op s r i a).size = a.size := by
  induction r generalizing i a with
  | zero => rfl
  | succ r ih => rw [lchLaneWith, ih, Array.size_setIfInBounds, Array.size_setIfInBounds]

private theorem lane_out (op : Butterfly) (s r i : Nat) (a : Array UInt64) (j : Nat)
    (h : (j < i ∨ i+r ≤ j) ∧ (j < i+s ∨ i+s+r ≤ j)) :
    (lchLaneWith op s r i a).getD j 0 = a.getD j 0 := by
  induction r generalizing i a with
  | zero => rfl
  | succ r ih =>
    rw [lchLaneWith, ih _ _ (by omega), untouched _ _ _ _ (by omega), untouched _ _ _ _ (by omega)]

@[expose] def pair (a : Array UInt64) (s i : Nat) := (a.getD i 0, a.getD (i+s) 0)

private theorem lane_pair (op : Butterfly) (s r i : Nat) (a : Array UInt64) (j : Nat)
    (h : i ≤ j ∧ j < i+r ∧ r ≤ s ∧ j+s < a.size) :
    pair (lchLaneWith op s r i a) s j = op (a.getD j 0) (a.getD (j+s) 0) := by
  induction r generalizing i a with
  | zero => omega
  | succ r ih =>
    rw [lchLaneWith]
    by_cases e : i = j
    · subst i
      rw [pair, lane_out _ _ _ _ _ _ (by omega), lane_out _ _ _ _ _ _ (by omega),
        untouched _ _ _ _ (by omega), replaced _ _ _ (by omega),
        replaced _ _ _ (by rw [Array.size_setIfInBounds]; omega)]
    · rw [ih _ _ (by simp only [Array.size_setIfInBounds]; omega),
        untouched _ _ _ _ (by omega), untouched _ _ _ _ (by omega),
        untouched _ _ _ _ (by omega), untouched _ _ _ _ (by omega)]

@[specialize, expose] def blocks (op : Nat → Butterfly) (s : Nat) :
    Nat → Nat → Array UInt64 → Array UInt64
  | 0, _, a => a
  | r+1, b, a => blocks op s r (b+1) (lchLaneWith (op b) s s (2*s*b) a)

theorem blocks_size (op : Nat → Butterfly) (s r b : Nat) (a : Array UInt64) :
    (blocks op s r b a).size = a.size := by
  induction r generalizing b a with
  | zero => rfl
  | succ r ih => rw [blocks, ih, lane_size]

private theorem blocks_before (op : Nat → Butterfly) (s r b : Nat) (a : Array UInt64)
    (j : Nat) (h : j < 2*s*b) : (blocks op s r b a).getD j 0 = a.getD j 0 := by
  induction r generalizing b a with
  | zero => rfl
  | succ r ih =>
    rw [blocks, ih _ _ (by rw [Nat.mul_succ]; omega), lane_out _ _ _ _ _ _ (by omega)]

theorem blocks_pair (op : Nat → Butterfly) (s r b : Nat) (a : Array UInt64)
    (q u : Nat) (h : b ≤ q ∧ q < b+r ∧ u < s ∧ 2*s*q+u+s < a.size) :
    pair (blocks op s r b a) s (2*s*q+u) =
      op q (a.getD (2*s*q+u) 0) (a.getD (2*s*q+u+s) 0) := by
  induction r generalizing b a with
  | zero => omega
  | succ r ih =>
    rw [blocks]
    by_cases e : b = q
    · subst b
      rw [pair, blocks_before _ _ _ _ _ _ (by rw [Nat.mul_succ]; omega),
        blocks_before _ _ _ _ _ _ (by rw [Nat.mul_succ]; omega)]
      exact lane_pair _ _ _ _ _ _ (by omega)
    · have step := Nat.mul_le_mul_left (2*s) (show b+1 ≤ q by omega)
      rw [Nat.mul_succ] at step
      rw [ih _ _ (by rw [lane_size]; omega), lane_out _ _ _ _ _ _ (by omega),
        lane_out _ _ _ _ _ _ (by omega)]

/-- Scalar form of the strided read law, shared with radix-two word transforms. -/
theorem blocks_get (op : Nat → Butterfly) (s count : Nat) (a : Array UInt64)
    (i u : Nat) (hi : i/2 < count) (hu : u < s) (shape : a.size = 2*s*count) :
    (blocks op s count 0 a).getD (s*i+u) 0 =
      let p := op (i/2) (a.getD (2*s*(i/2)+u) 0) (a.getD (2*s*(i/2)+(u+s)) 0)
      if i % 2 = 0 then p.1 else p.2 := by
  have lt := Nat.mul_le_mul_left (2*s) hi
  rw [Nat.mul_succ] at lt
  have h := blocks_pair op s count 0 a (i/2) u (by omega)
  dsimp only
  rw [← Nat.add_assoc (2*s*(i/2)), ← h]
  unfold pair
  split
  · conv => lhs; rw [← show 2*(i/2) = i by omega, ← Nat.mul_assoc, Nat.mul_comm s 2]
  · have e : s*i+u = 2*s*(i/2)+u+s := by
      conv => lhs; rw [← show 2*(i/2)+1 = i by omega, Nat.mul_succ, ← Nat.mul_assoc, Nat.mul_comm s 2]
      omega
    rw [e]

/-- Both reads precede both writes. The caller checks the complete stage
once, so even the last pair uses word indices without a bounds branch. -/
@[specialize, expose] def laneOwned (op : Butterfly) (s : Nat) :
    (r i : Nat) → (a : Array UInt64) → i+r+s ≤ min a.size USize.size → Array UInt64
  | 0, _, a, _ => a
  | r+1, i, a, h =>
    let l := USize.ofNatLT i (by omega)
    let u := USize.ofNatLT (i+s) (by omega)
    have hl : l.toNat < a.size := by change i < a.size; omega
    have hu : u.toNat < a.size := by change i+s < a.size; omega
    let v := op (a.uget l hl) (a.uget u hu)
    let b := a.uset l v.1 hl
    let c := b.uset u v.2 (by rw [show b.size = a.size from Array.size_uset _]; exact hu)
    laneOwned op s r (i+1) c (by
      dsimp only [c, b]
      rw [Array.size_uset, Array.size_uset]
      omega)

private theorem laneOwned_eq (op : Butterfly) (s r i : Nat) (a : Array UInt64)
    (h : i+r+s ≤ min a.size USize.size) :
    laneOwned op s r i a h = lchLaneWith op s r i a := by
  induction r generalizing i a with
  | zero => rfl
  | succ r ih =>
    rw [laneOwned, ih, lchLaneWith]
    have hi : i < a.size := by omega
    have hj : i+s < a.size := by omega
    simp only [Array.getD, Array.setIfInBounds_def, hi, hj, Array.size_set, ↓reduceDIte]
    rfl

@[specialize, expose] def blocksBounded (op : Nat → Butterfly) (s : Nat) :
    (r b : Nat) → (a : Array UInt64) → 2*s*(b+r) ≤ min a.size USize.size → Array UInt64
  | 0, _, a, _ => a
  | r+1, b, a, h =>
    let xs := laneOwned (op b) s s (2*s*b) a (by
      rw [← Nat.add_assoc, Nat.mul_succ, Nat.mul_add] at h
      omega)
    blocksBounded op s r (b+1) xs (by
      dsimp only [xs]
      rw [laneOwned_eq, lane_size, show b+1+r = b+(r+1) by omega]
      exact h)

/-- Keep the original partial-write behavior on short inputs. -/
@[specialize, expose] def blocksOwned (op : Nat → Butterfly) (s r b : Nat) (a : Array UInt64) :=
  if h : 2*s*(b+r) ≤ min a.size USize.size then blocksBounded op s r b a h
  else blocks op s r b a

@[csimp] theorem blocks_eq : blocks = blocksOwned := by
  funext op s r b a
  unfold blocksOwned
  split
  · rename_i h
    induction r generalizing b a with
    | zero => rfl
    | succ r ih =>
      rw [blocks, blocksBounded, ← ih, laneOwned_eq]
  · rfl

@[specialize, expose] def stage (op : Nat → Butterfly) (s count : Nat) (a : SoA3GF192) :
    SoA3GF192 :=
  let ⟨x,y,z⟩ := a
  ⟨blocks op s count 0 x, blocks op s count 0 y, blocks op s count 0 z⟩

@[expose] def Shape (a : SoA3GF192) (n : Nat) : Prop :=
  a.l0.size = n ∧ a.l1.size = n ∧ a.l2.size = n

/-- One complete butterfly, with different data in each lane. -/
theorem shape_pair_witness : Shape ⟨#[1,2], #[3,4], #[5,6]⟩ 2 := ⟨rfl,rfl,rfl⟩

theorem shape_stage (op : Nat → Butterfly) (s count n : Nat) (a : SoA3GF192)
    (h : Shape a n) : Shape (stage op s count a) n := by
  simpa only [stage, Shape, blocks_size] using h

@[expose] def liftPair (op : Butterfly) (x y : GF192Word) : GF192Word × GF192Word :=
  let a := op x.w0 y.w0
  let b := op x.w1 y.w1
  let c := op x.w2 y.w2
  (⟨a.1,b.1,c.1⟩, ⟨a.2,b.2,c.2⟩)

theorem stage_pair (op : Nat → Butterfly) (s count : Nat) (a : SoA3GF192)
    (q u : Nat) (hq : q < count) (hu : u < s) (shape : Shape a (2*s*count)) :
    let b := stage op s count a
    (soa3Get b (s*(2*q)+u), soa3Get b (s*(2*q+1)+u)) =
      liftPair (op q) (soa3Get a (2*s*q+u)) (soa3Get a (2*s*q+(u+s))) := by
  have lt := Nat.mul_le_mul_left (2*s) hq
  rw [Nat.mul_succ] at lt
  have step (xs : Array UInt64) (h : xs.size = 2*s*count) :=
    blocks_pair op s count 0 xs q u (by omega)
  have x := step a.l0 shape.1
  have y := step a.l1 shape.2.1
  have z := step a.l2 shape.2.2
  simp only [pair] at x y z
  simp only [stage, soa3Get, liftPair, Nat.mul_succ, ← Nat.mul_assoc s 2,
    Nat.mul_comm s 2, Nat.add_right_comm (2*s*q) s u, ← Nat.add_assoc,
    ← x, ← y, ← z]

theorem stage_get (op : Nat → Butterfly) (s count : Nat) (a : SoA3GF192)
    (i u : Nat) (hi : i/2 < count) (hu : u < s) (shape : Shape a (2*s*count)) :
    soa3Get (stage op s count a) (s*i+u) =
      let p := liftPair (op (i/2)) (soa3Get a (2*s*(i/2)+u)) (soa3Get a (2*s*(i/2)+(u+s)))
      if i % 2 = 0 then p.1 else p.2 := by
  have h := stage_pair op s count a (i/2) u hi hu shape
  dsimp only at h ⊢
  rw [← h]
  split
  · rw [show 2*(i/2) = i by omega]
  · rw [show 2*(i/2)+1 = i by omega]

theorem shape_tabulate (n : Nat) (f : Nat → GF192Word) : Shape (tabulate n f) n := by
  simp [Shape, tabulate]

private theorem lane_ext (x y : Array UInt64) (n : Nat) (hx : x.size = n) (hy : y.size = n)
    (get : ∀ i < n, x.getD i 0 = y.getD i 0) : x = y := by
  apply Array.ext (hx.trans hy.symm)
  intro i hi _
  rw [Array.getElem_eq_getD (0 : UInt64), Array.getElem_eq_getD (xs := y) (0 : UInt64)]
  exact get i (hx ▸ hi)

theorem shape_ext (x y : SoA3GF192) (n : Nat) (hx : Shape x n) (hy : Shape y n)
    (get : ∀ i < n, soa3Get x i = soa3Get y i) : x = y := by
  have a := lane_ext _ _ _ hx.1 hy.1 (fun i hi => congrArg GF192Word.w0 (get i hi))
  have b := lane_ext _ _ _ hx.2.1 hy.2.1 (fun i hi => congrArg GF192Word.w1 (get i hi))
  have c := lane_ext _ _ _ hx.2.2 hy.2.2 (fun i hi => congrArg GF192Word.w2 (get i hi))
  cases x; cases y
  simp_all only

/-- A general monic basis need not have unit separation inside a pair.
Use both domain points so the simulation works even for nonlinear inputs. -/
@[inline, expose] def monic (p : Nat → UInt64) (q : Nat) : Butterfly :=
  let w := p (2*q)
  let v := p (2*q+1)
  fun x y => (x ^^^ scaleLane w y, x ^^^ scaleLane v y)

theorem monic_pair (p : Nat → UInt64) (q : Nat) (x y : GF192Word) :
    liftPair (monic p q) x y =
      (gf192AddExec x (scalePublic (p (2*q)) y), gf192AddExec x (scalePublic (p (2*q+1)) y)) := by
  simp only [liftPair, monic, scalePublic_mul, ← scale_mul, gf192AddExec, gf192ScaleGF64Exec,
    scaleLane_eq]

/-- Keep the unrolled word product outside the indexing loop. Only the
public domain point controls these shortcuts. -/
@[noinline, expose] def monicScale (w y : UInt64) : UInt64 :=
  if w = 0 then 0 else if w = 1 then y else scaleLane w y

private theorem monicScale_eq (w y : UInt64) : monicScale w y = scaleLane w y := by
  have h : scalar (monicScale w y) = scalar (scaleLane w y) := by
    unfold monicScale
    split
    · subst w
      rw [scaleLane_eq, scalar_mul]
      exact (C.zero_mul (scalar y)).symm
    · split
      · subst w
        rw [scaleLane_eq, scalar_mul]
        exact (C.one_mul (scalar y)).symm
      · rfl
  exact congrArg GF192Word.w0 h

private theorem scaleLane_unit_shift (w y : UInt64) :
    scaleLane (w ^^^ 1) y = scaleLane w y ^^^ y := by
  have h : scalar (scaleLane (w ^^^ 1) y) = scalar (scaleLane w y ^^^ y) := by
    rw [scaleLane_eq, scaleLane_eq, scalar_mul, scalar_xor, C.right_distrib,
      scalar_xor, scalar_mul]
    exact congrArg (C.add _) (C.one_mul (scalar y))
  exact congrArg GF192Word.w0 h

/-- On unit-separated pairs the second output uses the first product.
Other projected domains keep both independent point evaluations. -/
@[inline, expose] def monicOwned (p : Nat → UInt64) (q : Nat) : Butterfly :=
  let w := p (2*q)
  let v := p (2*q+1)
  fun x y =>
    let z := x ^^^ monicScale w y
    (z, if v = w ^^^ 1 then z ^^^ y else x ^^^ monicScale v y)

@[csimp] theorem monic_eq : monic = monicOwned := by
  funext p q x y
  simp only [monic, monicOwned, monicScale_eq]
  split
  · rename_i h
    rw [h, scaleLane_unit_shift, UInt64.xor_assoc]
  · rfl

structure Columns (α : Type) where
  get : Nat → α

@[expose] def columns {α : Type} (s : Nat) (split : α → α × α) (f : Nat → α) :
    Columns α :=
  let fallback := f 0
  let xs := Array.ofFn fun i : Fin s => split (f i.val)
  ⟨fun i => if h : i < xs.size then xs[i].1 else
    if h' : i-s < xs.size then xs[i-s].2 else fallback⟩

private theorem columns_lo {α : Type} (s : Nat) (split : α → α × α) (f : Nat → α)
    (u : Nat) (h : u < s) : (columns s split f).get u = (split (f u)).1 := by
  simp [columns, h]

private theorem columns_hi {α : Type} (s : Nat) (split : α → α × α) (f : Nat → α)
    (u : Nat) (h : u < s) : (columns s split f).get (u+s) = (split (f u)).2 := by
  simp [columns, h, show ¬u+s < s by omega]

/-- Split once per input column, project once per layer, and write the
evaluations directly back to the three lanes seeded at the deepest level. -/
@[specialize, expose] def run {α : Type} (read : α → GF192Word)
    (split : Nat → UInt64 → α → α × α) (rate : Nat) :
    Nat → (Nat → UInt64) → Nat → (Nat → α) → SoA3GF192
  | 0, _, s, f => tabulate (s*2^rate) fun i => read (f (i%s))
  | k+1, p, s, f =>
    let q := point (image (rate+k) p)
    let xs := columns s (split k (p 1)) f
    stage (monic p) s (2^(rate+k)) (run read split rate k q (2*s) xs.get)

private theorem stride_step (s n : Nat) : s*2^(n+1) = 2*s*2^n := by
  rw [Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm s 2]

theorem run_shape {α : Type} (read : α → GF192Word)
    (split : Nat → UInt64 → α → α × α) (rate k : Nat)
    (p : Nat → UInt64) (s : Nat) (f : Nat → α) :
    Shape (run read split rate k p s f) (s*2^(rate+k)) := by
  induction k generalizing p s f with
  | zero => exact shape_tabulate _ _
  | succ k ih =>
    rw [run, Nat.add_succ, stride_step]
    exact shape_stage _ _ _ _ _ (ih _ _ _)

private theorem seed_lt {s u i n : Nat} (hu : u < s) (hi : i < n) : s*i+u < s*n := by
  have h := Nat.mul_le_mul_left s hi
  rw [Nat.mul_succ] at h
  omega

private theorem seed_mod {s u : Nat} (i : Nat) (hu : u < s) : (s*i + u) % s = u := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hu]

theorem run_get {α : Type} (read : α → GF192Word) (split : Nat → UInt64 → α → α × α)
    (rate k : Nat) (p : Nat → UInt64) (s : Nat) (f : Nat → α)
    (i u : Nat) (hi : i < 2^(rate+k)) (hu : u < s) :
    soa3Get (run read split rate k p s f) (s*i+u) =
      soa3Get (transform read split rate k p (f u)) i := by
  induction k generalizing p s f i u with
  | zero =>
    rw [Nat.add_zero] at hi
    rw [run, transform, tabulate_get _ _ _ (seed_lt hu hi), seed_mod _ hu,
      tabulate_get _ _ _ hi]
  | succ k ih =>
    have lt : i/2 < 2^(rate+k) := by rw [Nat.add_succ, Nat.pow_succ] at hi; omega
    rw [run, stage_get _ _ _ _ _ _ lt hu (run_shape _ _ _ _ _ _ _)]
    dsimp only
    rw [ih _ _ _ _ _ lt (show u < 2*s by omega), ih _ _ _ _ _ lt (show u+s < 2*s by omega),
      columns_lo _ _ _ _ hu, columns_hi _ _ _ _ hu, monic_pair, transform]
    rw [Nat.add_succ] at hi
    cases split k (p 1) (f u)
    dsimp only
    rw [tabulate_get _ _ _ hi]
    split
    · rw [show 2*(i/2) = i by omega]
    · rw [show 2*(i/2)+1 = i by omega]

@[specialize, expose] def execute {α : Type} (read : α → GF192Word)
    (split : Nat → UInt64 → α → α × α) (rate k : Nat) (p : Nat → UInt64) (a : α) :=
  run read split rate k p 1 (fun _ => a)

@[csimp] theorem transform_eq : @transform = @execute := by
  funext α read split rate k p a
  symm
  unfold execute
  apply shape_ext _ _ (2^(rate+k))
  · simpa only [Nat.one_mul] using run_shape read split rate k p 1 (fun _ => a)
  · cases k <;> rw [transform] <;> exact shape_tabulate _ _
  · intro i hi
    simpa only [Nat.one_mul, Nat.add_zero] using
      run_get read split rate k p 1 (fun _ => a) i 0 hi (by decide)

end Linear

@[expose] def eval (k : Nat) (p : Nat → UInt64) (a : SoA3GF192) : SoA3GF192 :=
  transform (fun u => soa3Get u 0)
    (fun n _ u => (splitColumn n 0 u, splitColumn n 1 u)) 0 k p a


namespace Linear

/-- A novel-basis input already has the required strided layout. Preserve
the old zero-padding semantics even for unequal or oversized input lanes. -/
@[expose] def normalize (n : Nat) (a : SoA3GF192) : SoA3GF192 :=
  if a.l0.size = n ∧ a.l1.size = n ∧ a.l2.size = n then a else tabulate n (soa3Get a)

@[expose] def direct : Nat → (Nat → UInt64) → Nat → SoA3GF192 → SoA3GF192
  | 0, _, s, a => normalize s a
  | k+1, p, s, a =>
    stage (monic p) s (2^k) (direct k (point (image k p)) (2*s) a)

private theorem direct_shape (k : Nat) (p : Nat → UInt64) (s : Nat) (a : SoA3GF192) :
    Shape (direct k p s a) (s*2^k) := by
  induction k generalizing p s with
  | zero =>
    rw [direct, Nat.pow_zero, Nat.mul_one, normalize]
    split
    · assumption
    · exact shape_tabulate _ _
  | succ k ih =>
    rw [direct, stride_step]
    exact shape_stage _ _ _ _ _ (ih _ _)

private theorem split_get (k d : Nat) (a : SoA3GF192) (i : Nat) (hi : i < 2^k) :
    soa3Get (splitColumn k d a) i = soa3Get a (2*i+d) := by
  simp [soa3Get, splitColumn, Array.getD, hi]

private theorem direct_get (k : Nat) (p : Nat → UInt64) (s : Nat)
    (a v : SoA3GF192) (i u : Nat) (hi : i < 2^k) (hu : u < s)
    (read : ∀ t < 2^k, soa3Get a (s*t+u) = soa3Get v t) :
    soa3Get (direct k p s a) (s*i+u) = soa3Get (eval k p v) i := by
  induction k generalizing p s v i u with
  | zero =>
    have e : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    rw [direct, normalize, eval, transform, tabulate_get _ _ _ hi]
    split
    · exact read 0 hi
    · rw [tabulate_get _ _ _ (by simpa only [Nat.mul_zero,Nat.zero_add] using hu)]
      exact read 0 hi
  | succ k ih =>
    rw [Nat.pow_succ] at hi read
    have lt : i/2 < 2^k := by omega
    let q := point (image k p)
    have e := ih q (2*s) (splitColumn k 0 v) (i/2) u lt (by omega) (by
      intro t ht
      rw [split_get _ _ _ _ ht, Nat.add_zero, ← read _ (by omega), ← Nat.mul_assoc, Nat.mul_comm s 2])
    have o := ih q (2*s) (splitColumn k 1 v) (i/2) (u+s) lt (by omega) (by
      intro t ht
      rw [split_get _ _ _ _ ht, ← read _ (by omega), Nat.mul_succ, ← Nat.mul_assoc,
        Nat.mul_comm s 2, Nat.add_right_comm (2*s*t) s u, Nat.add_assoc])
    rw [direct, stage_get _ _ _ _ _ _ lt hu (direct_shape _ _ _ _)]
    dsimp only
    rw [e, o, monic_pair]
    conv => rhs; rw [eval, transform, Nat.zero_add]
    rw [Nat.pow_succ, tabulate_get _ _ _ hi]
    split
    · rw [show 2*(i/2) = i by omega]; rfl
    · rw [show 2*(i/2)+1 = i by omega]; rfl

@[expose] def evalOwned (k : Nat) (p : Nat → UInt64) (a : SoA3GF192) : SoA3GF192 :=
  direct k p 1 a

@[csimp] theorem eval_eq : eval = evalOwned := by
  funext k p a
  unfold evalOwned
  symm
  apply shape_ext _ _ (2^k)
  · simpa only [Nat.one_mul] using direct_shape k p 1 a
  · cases k <;> simp only [eval, transform, Nat.zero_add] <;> exact shape_tabulate _ _
  · intro i hi
    simpa only [Nat.one_mul, Nat.add_zero] using
      direct_get k p 1 a a i 0 hi (by decide) (by simp)

end Linear

theorem eval_get (k : Nat) (p : Nat → UInt64)
    (hp : ∀ i < 2^k, ∀ j < 2^k, p (i ^^^ j) = p i ^^^ p j)
    (a : SoA3GF192) (i : Nat) (hi : i < 2^k) :
    soa3Get (eval k p a) i = horner C (scalar (p i)) (expand k p a) := by
  unfold eval
  induction k generalizing p a i with
  | zero =>
    rw [transform, tabulate_get _ _ _ hi, expand, horner, horner, C.mul_zero, C.add_zero]
  | succ k ih =>
    have lt : i/2 < 2^k := by rw [Nat.pow_succ] at hi; omega
    have step : scalar (point (image k p) (i/2)) =
        C.mul (scalar (p i)) (C.add (scalar (p i)) (scalar (p 1))) := by
      rw [image_pair k p hp i hi, project_mul, scalar_mul, scalar_xor]
    rw [transform, Nat.zero_add, tabulate_get _ _ _ hi, ih _ (image_linear k p hp) _ _ lt,
        ih _ (image_linear k p hp) _ _ lt, scalePublic_mul, step, horner_expand_step]
    rfl

end Additive

/-- Monomial coefficients for the first 2^k novel-basis entries (zero padded). -/
@[expose] def soa3AdditiveMonomials (k : Nat) (a : SoA3GF192) : List GF192Word :=
  Additive.expand k UInt64.ofNat a

/-- O(N log N) evaluation of novel-basis coefficients on rsPoint 0,…,N−1.
Use k ≤ 64 for a domain of distinct words. -/
@[expose] def soa3AdditiveEvalFast (k : Nat) (a : SoA3GF192) : SoA3GF192 :=
  Additive.eval k UInt64.ofNat a

theorem soa3AdditiveEvalFast_size (k : Nat) (a : SoA3GF192) :
    soa3Size (soa3AdditiveEvalFast k a) = 2^k := by
  cases k <;> simp only [soa3AdditiveEvalFast, Additive.eval, Additive.transform,
    Nat.zero_add, Additive.tabulate_size]

theorem soa3AdditiveEvalFast_eq_horner (k : Nat) (a : SoA3GF192) (i : Nat) (hi : i < 2^k) :
    soa3Get (soa3AdditiveEvalFast k a) i =
      horner gf192RingModel (rsPoint i) (soa3AdditiveMonomials k a) :=
  Additive.eval_get k UInt64.ofNat (fun i _ j _ => UInt64.ofNat_xor i j) a i hi

end Aurora.Exec.FieldsSoA

end
