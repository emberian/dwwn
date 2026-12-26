module

public import Aurora.Exec.WhirEncode

/-!
Interleave the low k variables as columns. An opening at an additive-domain
coordinate contains one symbol per column, across *all* outer rows. Folding
the authenticated symbols is evaluation of the folded message, also when the
first oracle is a virtual linear combination supplied by the lifting layer.
-/
set_option backward.match.sparseCases false
public section
namespace Aurora.Exec.Scaled
open Aurora.Prelude Aurora.Exec.FieldsSoA

theorem mle_congr (xs : List W) (f g : Tab) (h : ∀ i < 2^xs.length, f i = g i) :
    mle xs f = mle xs g := by
  induction xs generalizing f g with
  | nil => exact h 0 (by decide)
  | cons x xs ih =>
    rw [List.length_cons, Nat.pow_succ] at h
    rw [mle, mle]
    congr 1
    · exact ih _ _ (fun i hi => h (2*i) (by omega))
    · exact ih _ _ (fun i hi => h (2*i+1) (by omega))

theorem mle_fold (xs ys : List W) (f : Tab) :
    mle ys (xs.foldl (fun g x => bind x g) f) = mle (xs ++ ys) f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih, mle_bind, List.cons_append]

@[expose] def slices (k : Nat) (f : Tab) : List Tab :=
  (List.range (2^k)).map fun j i => f (2^k*i+j)

@[expose] def atRowAux : List W → Nat → W
  | [], _ => gf192Zero
  | x :: _, 0 => x
  | _ :: xs, n + 1 => atRowAux xs n

@[expose] def atRow (vs : List W) : Tab := atRowAux vs

private theorem atRow_eq (vs : List W) (j : Nat) : atRow vs j = vs[j]?.getD gf192Zero := by
  induction vs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

private theorem nested (xs ys : List W) (f : Tab) :
    mle xs (fun j => mle ys (fun i => f (2^xs.length*i+j))) = mle (xs ++ ys) f := by
  induction xs generalizing f with
  | nil => simp only [mle, List.length_nil, Nat.pow_zero, Nat.one_mul, Nat.add_zero, List.nil_append]
  | cons x xs ih =>
    rw [List.cons_append, mle, mle, ← ih (fun i => f (2*i)), ← ih (fun i => f (2*i+1))]
    simp only [List.length_cons, Nat.pow_succ, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc,
      Nat.mul_left_comm 2 (2^xs.length)]

theorem mle_slices (xs ys : List W) (f : Tab) :
    mle xs (atRow ((slices xs.length f).map (mle ys))) = mle (xs ++ ys) f := by
  rw [← nested]
  refine mle_congr _ _ _ (fun j hj => ?_)
  simp [atRow_eq, slices, hj]

@[expose] def dot : List W → List W → W
  | c::cs, v::vs => gf192AddExec (gf192MulExec c v) (dot cs vs)
  | _, _ => gf192Zero

@[expose] def weighted : List W → List Tab → Tab
  | c::cs, f::fs =>
    let tail := weighted cs fs
    fun i => gf192AddExec (gf192MulExec c (f i)) (tail i)
  | _, _ => fun _ => gf192Zero

private theorem mle_zero (xs : List W) : mle xs (fun _ => gf192Zero) = gf192Zero := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [mle, ih]
    let C := gf192RingModel
    change C.add C.zero (C.mul x (C.add C.zero C.zero)) = C.zero
    rw [C.add_zero, C.mul_zero, C.add_zero]

theorem mle_weighted (xs : List W) (cs : List W) (fs : List Tab) :
    mle xs (weighted cs fs) = dot cs (fs.map (mle xs)) := by
  induction cs generalizing fs with
  | nil => exact mle_zero xs
  | cons c cs ih =>
    cases fs with
    | nil => exact mle_zero xs
    | cons f fs =>
      rw [weighted, List.map_cons, dot]
      dsimp only
      rw [mle_add xs (fun i => gf192MulExec c (f i)) (weighted cs fs), mle_scale, ih]

theorem weighted_one (f : Tab) : weighted [gf192One] [f] = f := by
  funext i
  exact (gf192RingModel.add_zero _).trans (gf192RingModel.one_mul _)

abbrev Payload := List (List W)

/-- Inspect at most one more constructor than the public geometry allows. -/
@[expose] def fits {α : Type} (n : Nat) (xs : List α) :=
  (xs.take (n+1)).length == n

theorem fits_iff {α : Type} (n : Nat) (xs : List α) : fits n xs = true ↔ xs.length = n := by
  rw [fits, beq_iff_eq, List.length_take]
  omega

@[expose] def answer (cs rs : List W) (payload : Payload) : W :=
  dot cs (payload.map (fun row => mle rs (atRow row)))

private theorem answer_slice (n rate : Nat) (rs : List W) (f : Tab)
    (i : Nat) (hi : i < 2^(n+rate)) :
    mle rs (atRow (((slices rs.length f).map (encode n rate)).map (· i))) =
    mle (rs ++ codePoint n rate i) f := by
  rw [List.map_map]
  have e : (fun col : Tab => encode n rate col i) = mle (codePoint n rate i) :=
    funext (fun col => encode_eq _ _ col _ hi)
  simp only [Function.comp_def, e, mle_slices]

theorem answer_eq (k n rate : Nat) (cs rs : List W) (fs : List Tab)
    (hk : rs.length = k) (i : Nat) (hi : i < 2^(n+rate)) :
    answer cs rs (fs.map fun f => ((slices k f).map (encode n rate)).map (· i)) =
    mle (codePoint n rate i) (rs.foldl (fun g x => bind x g) (weighted cs fs)) := by
  subst k
  rw [mle_fold, mle_weighted]
  unfold answer
  simp only [List.map_map, Function.comp_def]
  apply congrArg (dot cs)
  apply congrArg (fun f : Tab → W => fs.map f)
  funext f
  simpa only [List.map_map, Function.comp_def, encode, Lch.fft, Lch.plan, Lch.preparePlan] using answer_slice n rate rs f i hi

end Aurora.Exec.Scaled
