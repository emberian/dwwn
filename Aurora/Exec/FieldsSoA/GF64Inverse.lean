module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/

public import Aurora.Prelude.Basic

/-!
# Constructive inverse certificate for a 64-bit binary algebra

Let D(x) = x² + x. A single generator c satisfying D^63(c) = 1 supplies
a complete Jordan chain. Its successive spans double in size, and the
last contains every 64-bit word. Thus D^63 has image {0,1} and D^64
vanishes. An idempotent commutes with D as a scalar and must be 0 or 1.
This certifies the actual addition chain without an irreducibility assumption.

The proof uses only the ring laws, characteristic two and the generator
certificate. The executable supplies the multiplication and fast squaring.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false

public section
namespace Aurora.Exec.FieldsSoA.GF64Inverse

open Aurora.Prelude

/-- Remove the first matched occurrence of each source element. Membership
already supplies a decomposition of the target, so even decidable equality
of elements is unnecessary. -/
private theorem nodup_subset_bound {α : Type} {xs ys : List α}
    (nd : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨absent, rest⟩ := List.nodup_cons.mp nd
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (sub (.head _))
    have smaller : xs ⊆ l ++ r := by
      intro y hy
      apply List.mem_append.mpr
      rcases List.mem_append.mp (sub (.tail _ hy)) with h | h
      · exact .inl h
      rcases List.mem_cons.mp h with eq | hr
      · exact False.elim (absent (eq ▸ hy))
      exact .inr hr
    have le := ih rest smaller
    rw [List.length_append] at le
    rw [List.length_cons, List.length_append, List.length_cons, ← Nat.add_assoc]
    exact Nat.succ_le_succ le

/-- A duplicate-free table of 2^64 words covers every possible input.
The enumeration appears only in the proof. -/
private theorem exhausted (xs : List UInt64) (nd : xs.Nodup) (len : xs.length = 2^64)
    (x : UInt64) : x ∈ xs := by
  have present : x ∈ xs ∨ x ∉ xs := by
    clear nd len
    induction xs with
    | nil => exact .inr (List.not_mem_nil)
    | cons y ys ih =>
      rcases Decidable.em (x = y) with rfl | ne
      · exact .inl (.head _)
      rcases ih with h | h
      · exact .inl (.tail _ h)
      exact .inr fun mem => (List.mem_cons.mp mem).elim ne h
  rcases present with h | absent
  · exact h
  have sub : x :: xs ⊆ (List.range (2^64)).map UInt64.ofNat := by
    intro y _
    exact List.mem_map.mpr ⟨y.toNat, List.mem_range.mpr y.toNat_lt, UInt64.ofNat_toNat⟩
  have bad := nodup_subset_bound (List.nodup_cons.mpr ⟨absent,nd⟩) sub
  rw [List.length_cons, len, List.length_map, List.length_range] at bad
  exact False.elim (Nat.not_succ_le_self _ bad)

/-- Itoh–Tsujii chain shared by the executable and the certificate. -/
@[inline, expose] def itoh (mul : UInt64 → UInt64 → UInt64) (sq : UInt64 → UInt64)
    (squares : Nat → UInt64 → UInt64) (a : UInt64) : UInt64 :=
  let t2  := mul (sq a) a
  let t3  := mul (sq t2) a
  let t6  := mul (squares 3 t3) t3
  let t7  := mul (sq t6) a
  let t14 := mul (squares 7 t7) t7
  let t15 := mul (sq t14) a
  let t30 := mul (squares 15 t15) t15
  let t31 := mul (sq t30) a
  let t62 := mul (squares 31 t31) t31
  let t63 := mul (sq t62) a
  sq t63

variable (C : CommRingModel UInt64) (sq : UInt64 → UInt64)

@[expose] def iter : Nat → UInt64 → UInt64
  | 0, x => x
  | n+1, x => let y := iter n x; C.add (sq y) y

@[expose] def squares : Nat → UInt64 → UInt64
  | 0, x => x
  | n+1, x => squares n (sq x)

variable (square : ∀ x, sq x = C.mul x x)
         (cancel : ∀ x, C.add x x = C.zero)
         (distinct : C.zero ≠ C.one)
         (g : UInt64) (gen : iter C sq 63 g = C.one)

include square cancel in
private theorem sq_add (x y : UInt64) :
    sq (C.add x y) = C.add (sq x) (sq y) := by
  simp only [square]
  rw [C.right_distrib, C.left_distrib, C.left_distrib, C.mul_comm y x,
      C.add_assoc, ← C.add_assoc (C.mul x y), cancel, C.zero_add]

include square in
private theorem sq_mul (x y : UInt64) :
    sq (C.mul x y) = C.mul (sq x) (sq y) := by
  simp only [square]
  exact C.mul_four_interchange x y x y

private theorem iter_add (m n : Nat) (x : UInt64) :
    iter C sq (m+n) x = iter C sq n (iter C sq m x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, iter, iter, ih]

include square cancel in
private theorem iter_linear (n : Nat) (x y : UInt64) :
    iter C sq n (C.add x y) = C.add (iter C sq n x) (iter C sq n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iter, ih, sq_add C sq square cancel]
    exact C.add_four_interchange _ _ _ _

include square cancel in
private theorem next_zero {x : UInt64} {n : Nat}
    (h : iter C sq n x = C.zero ∨ iter C sq n x = C.one) :
    iter C sq (n+1) x = C.zero := by
  rw [iter]
  dsimp only
  rcases h with h | h
  · rw [h, square, C.zero_mul, cancel]
  · rw [h, square, C.one_mul, cancel]

include square cancel distinct in
/-- D^(n+1) kills the old span and separates its translate by c. -/
private theorem span (n : Nat) (c : UInt64) (hc : iter C sq n c = C.one) :
    ∃ xs : List UInt64, xs.Nodup ∧ xs.length = 2^(n+1) ∧
      ∀ x ∈ xs, iter C sq n x = C.zero ∨ iter C sq n x = C.one := by
  induction n generalizing c with
  | zero =>
    refine ⟨[C.zero,C.one], ?_, rfl, ?_⟩
    · simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil,
        List.not_mem_nil, not_false_eq_true, distinct, and_self]
    intro x hx
    simpa only [iter, List.mem_cons, List.not_mem_nil, or_false] using hx
  | succ n ih =>
    have h : iter C sq n (iter C sq 1 c) = C.one := by
      rw [← iter_add, Nat.add_comm]
      exact hc
    obtain ⟨xs, nd, len, last⟩ := ih _ h
    have left (x : UInt64) (hx : x ∈ xs) : iter C sq (n+1) x = C.zero :=
      next_zero C sq square cancel (last x hx)
    let t := fun x => C.add x c
    have right (x : UInt64) (hx : x ∈ xs.map t) : iter C sq (n+1) x = C.one := by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rw [show t y = C.add y c from rfl, iter_linear C sq square cancel, left _ hy, hc, C.zero_add]
    refine ⟨xs ++ xs.map t, List.nodup_append.mpr ⟨nd, ?_, ?_⟩, ?_, ?_⟩
    · apply List.Pairwise.map t _ nd
      intro a b ne e
      apply ne
      have h' := congrArg t e
      simpa only [t, C.add_assoc, cancel, C.add_zero] using h'
    · intro a ha b hb eq
      subst b
      exact distinct ((left a ha).symm.trans (right a hb))
    · rw [List.length_append, List.length_map, len, Nat.pow_succ 2 (n+1), Nat.mul_two]
    · intro x hx
      exact (List.mem_append.mp hx).imp (left x) (right x)

include square cancel distinct gen in
private theorem trace_range (x : UInt64) :
    iter C sq 63 x = C.zero ∨ iter C sq 63 x = C.one := by
  obtain ⟨xs,nd,len,last⟩ := span C sq square cancel distinct 63 g gen
  exact last _ (exhausted xs nd len x)

private theorem sqN_add (m n : Nat) (x : UInt64) :
    squares sq (m+n) x = squares sq m (squares sq n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, squares, ih, squares]

include square cancel in
private theorem iter_pow (k : Nat) (x : UInt64) :
    iter C sq (2^k) x = C.add (squares sq (2^k) x) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two, iter_add, ih x, iter_linear C sq square cancel,
      ih (squares sq (2^k) x), ih x, sqN_add, C.add_assoc,
      ← C.add_assoc (squares sq (2^k) x), cancel, C.zero_add]

include square cancel distinct gen in
theorem period (x : UInt64) : squares sq 64 x = x := by
  have h : iter C sq 64 x = C.zero := next_zero C sq square cancel
    (trace_range C sq square cancel distinct g gen x)
  have d : C.add (squares sq 64 x) x = C.zero := (iter_pow C sq square cancel 6 x).symm.trans h
  have e := congrArg (fun y => C.add y x) d
  simpa only [C.add_assoc, cancel, C.zero_add, C.add_zero] using e

include square cancel distinct gen in
/-- An idempotent commutes with D as a scalar. Apply it to the generator
and read off the last coordinate. -/
theorem fixed (x : UInt64) (hx : sq x = x) : x = C.zero ∨ x = C.one := by
  have commute (n : Nat) (y : UInt64) :
      iter C sq n (C.mul x y) = C.mul x (iter C sq n y) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [iter, ih, sq_mul C sq square, hx, C.left_distrib]
  have h := trace_range C sq square cancel distinct g gen (C.mul x g)
  rw [commute, gen, C.mul_one] at h
  exact h

include square in
private theorem sqN_mul (n : Nat) (x y : UInt64) :
    squares sq n (C.mul x y) = C.mul (squares sq n x) (squares sq n y) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [squares, sq_mul C sq square, ih, squares, squares]

include square in
private theorem join_chain {a u v : UInt64} {k l : Nat}
    (hu : C.mul u a = squares sq k a) (hv : C.mul v a = squares sq l a) :
    C.mul (C.mul (squares sq l u) v) a = squares sq (l+k) a := by
  rw [C.mul_assoc, hv, ← sqN_mul C sq square, hu, sqN_add]

include square in
private theorem next_chain {a u : UInt64} {k : Nat}
    (hu : C.mul u a = squares sq k a) :
    C.mul (C.mul (sq u) a) a = squares sq (1+k) a :=
  join_chain C sq square hu (show C.mul a a = squares sq 1 a from (square a).symm)

include square in
private theorem chain (a : UInt64) :
    C.mul (C.mul (itoh C.mul sq (squares sq) a) a) a = squares sq 64 a := by
  have h1 : C.mul a a = squares sq 1 a := (square a).symm
  have h2 := next_chain C sq square h1
  have h3 := next_chain C sq square h2
  have h6 := join_chain C sq square h3 h3
  have h7 := next_chain C sq square h6
  have h14 := join_chain C sq square h7 h7
  have h15 := next_chain C sq square h14
  have h30 := join_chain C sq square h15 h15
  have h31 := next_chain C sq square h30
  have h62 := join_chain C sq square h31 h31
  have h63 := next_chain C sq square h62
  exact next_chain C sq square h63

include square cancel distinct gen in
/-- Norm idempotence together with the generator certificate proves inversion. -/
theorem inverse (a : UInt64) (ha : a ≠ C.zero) :
    C.mul a (itoh C.mul sq (squares sq) a) = C.one := by
  let b := itoh C.mul sq (squares sq) a
  have h : C.mul (C.mul b a) a = a :=
    (chain C sq square a).trans (period C sq square cancel distinct g gen a)
  have hfix : sq (C.mul b a) = C.mul b a := by
    rw [square, ← C.mul_assoc, C.mul_comm (C.mul b a) b, C.mul_assoc b, h]
  rw [C.mul_comm]
  rcases fixed C sq square cancel distinct g gen _ hfix with z | o
  · change C.mul b a = C.zero at z
    rw [z, C.zero_mul] at h
    exact False.elim (ha h.symm)
  · exact o

end Aurora.Exec.FieldsSoA.GF64Inverse
end
