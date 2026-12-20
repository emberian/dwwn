module
public import Aurora.Exec.FieldsSoA

/-! Boolean evaluation tables in little-endian variable order. The fold below
interpolates two evaluations. A coefficient fold would use the odd entry
directly in place of their difference. -/
public section
namespace Aurora.Exec.Scaled
open Aurora.Prelude Aurora.Exec.FieldsSoA

abbrev W := GF192Word
abbrev Tab := Nat → W
abbrev Weights := List (W × List W)

@[inline, expose] def mix (x a b : W) : W :=
  gf192AddExec a (gf192MulExec x (gf192AddExec a b))

@[expose] def mle : List W → Tab → W
  | [], f => f 0
  | x :: xs, f => mix x (mle xs (fun i => f (2*i))) (mle xs (fun i => f (2*i+1)))

@[expose] def bind (r : W) (f : Tab) : Tab :=
  fun i => mix r (f (2*i)) (f (2*i+1))

@[expose] def total : Weights → Tab → W
  | [], _ => gf192Zero
  | (c,xs)::ws, f => gf192AddExec (gf192MulExec c (mle xs f)) (total ws f)

/-- Produce all three limbs in one pass. Intermediate FFT buffers never
allocate a length-n array of boxed extension elements. -/
@[expose] def fill (f : Tab) : Nat → Nat → Array UInt64 → Array UInt64 → Array UInt64 → SoA3GF192
  | 0, _, a, b, c => ⟨a,b,c⟩
  | n+1, i, a, b, c =>
    let x := f i
    fill f n (i+1) (a.push x.w0) (b.push x.w1) (c.push x.w2)

@[expose] def tabulate (n : Nat) (f : Tab) : SoA3GF192 :=
  fill f n 0 (Array.emptyWithCapacity n) (Array.emptyWithCapacity n) (Array.emptyWithCapacity n)

private theorem fill_get (f : Tab) (n i : Nat) (a b c : Array UInt64)
    (sa : a.size = i) (sb : b.size = i) (sc : c.size = i)
    (prev : ∀ j < i, soa3Get ⟨a,b,c⟩ j = f j) :
    ∀ j < i+n, soa3Get (fill f n i a b c) j = f j := by
  induction n generalizing i a b c with
  | zero => exact prev
  | succ n ih =>
    rw [fill, show i+(n+1) = i+1+n by omega]
    apply ih _ _ _ _ (by simp [sa]) (by simp [sb]) (by simp [sc])
    intro j hj
    by_cases e : j = i
    · subst j
      simp [soa3Get, Array.getD, Array.getElem_push, sa, sb, sc]
    · have hj' : j < i := by omega
      have h := prev j hj'
      simp [soa3Get, Array.getD, Array.getElem_push, sa, sb, sc, hj', hj] at h ⊢
      exact h

theorem tabulate_get (n : Nat) (f : Tab) (i : Nat) (hi : i < n) :
    soa3Get (tabulate n f) i = f i :=
  fill_get f n 0 _ _ _ rfl rfl rfl (by intro j hj; omega) i (by omega)

/-- A data result fixes the allocation point. Returning a bare function lets
arity expansion float tabulation into every invocation of the reader. -/
structure Prepared (α : Type) where
  read : Nat → α

@[expose] def materialize (n : Nat) (f : Tab) : Prepared W :=
  let a := tabulate n f
  ⟨fun i => if i < n then soa3Get a i else f i⟩

/-- Denotation of the cached table, including out-of-range queries. -/
@[expose] def cache (n : Nat) (f : Tab) : Tab := (materialize n f).read

theorem cache_eq (n : Nat) (f : Tab) : cache n f = f := by
  funext i
  unfold cache materialize
  dsimp only
  split
  · exact tabulate_get _ _ _ (by assumption)
  · rfl

theorem materialize_eq (n : Nat) (f : Tab) : (materialize n f).read = f :=
  cache_eq n f

@[inline, expose] def limbs (x : W) : List UInt64 := [x.w0, x.w1, x.w2]
@[inline, expose] def digest (x : Hash256) : List UInt64 := [x.w0, x.w1, x.w2, x.w3]

private theorem shuffle (a b c d : W) :
    gf192AddExec (gf192AddExec a b) (gf192AddExec c d) =
    gf192AddExec (gf192AddExec a c) (gf192AddExec b d) := by
  let C := gf192RingModel
  change C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d)
  rw [C.add_assoc, ← C.add_assoc b, C.add_comm b c, C.add_assoc, C.add_assoc]

theorem mle_add (xs : List W) (f g : Tab) :
    mle xs (fun i => gf192AddExec (f i) (g i)) = gf192AddExec (mle xs f) (mle xs g) := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    rw [mle, mle, mle, ih (fun i => f (2*i)) (fun i => g (2*i)),
      ih (fun i => f (2*i+1)) (fun i => g (2*i+1))]
    unfold mix
    have dist (a b : W) : gf192MulExec x (gf192AddExec a b) =
        gf192AddExec (gf192MulExec x a) (gf192MulExec x b) :=
      gf192RingModel.left_distrib x a b
    rw [shuffle (mle _ _) (mle _ _) (mle _ _) (mle _ _), dist, shuffle]

theorem mle_scale (xs : List W) (c : W) (f : Tab) :
    mle xs (fun i => gf192MulExec c (f i)) = gf192MulExec c (mle xs f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [mle, mle, ih (fun i => f (2*i)), ih (fun i => f (2*i+1))]
    let C := gf192RingModel
    suffices ∀ a b, mix x (C.mul c a) (C.mul c b) = C.mul c (mix x a b) from this _ _
    intro a b
    change C.add (C.mul c a) (C.mul x (C.add (C.mul c a) (C.mul c b))) =
      C.mul c (C.add a (C.mul x (C.add a b)))
    rw [← C.left_distrib, C.left_distrib c a (C.mul x (C.add a b)), ← C.mul_assoc x c, C.mul_comm x c, C.mul_assoc]

theorem mle_bind (r : W) (xs : List W) (f : Tab) : mle xs (bind r f) = mle (r::xs) f := by
  unfold bind mix
  rw [mle_add xs (fun i => f (2*i)) (fun i => gf192MulExec r (gf192AddExec (f (2*i)) (f (2*i+1)))),
    mle_scale xs r (fun i => gf192AddExec (f (2*i)) (f (2*i+1))),
    mle_add xs (fun i => f (2*i)) (fun i => f (2*i+1))]
  rfl

end Aurora.Exec.Scaled
