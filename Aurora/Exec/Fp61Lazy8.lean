module

public import Aurora.Exec.VectorLaws

/-!
# Delayed reduction for the 61-bit prime field

For B = 2^54 and p = 127 B + 1 a block starts with a canonical residue
and accumulates eight products. Its value is at most (p−1) + 8(p−1)^2,
below 2^125. Only the block boundary needs a field reduction. This is the
batched linear combination of Dao et al. (CCS 2026, §3.3), specialized to
a two-limb accumulator with an exact quotient by p−1.
-/

set_option autoImplicit false

public section

namespace Aurora.Exec

open Aurora.Core.Syntax FieldsSoA

namespace Fp61Lazy

/-- Divide the high 74 bits by 127 in radix 1024. The quotient fits
in 64 bits even for eight products. For x = q(p−1) + r, the result is
r−q mod p. If negative, q−r fits in 8p, itself a single word. -/
@[inline, expose] def reduce (lo hi : UInt64) : UInt64 :=
  let z : UInt64 := (hi % (127 : UInt64)) * (1024 : UInt64) + (lo >>> 54)
  let q : UInt64 := (hi / (127 : UInt64)) * (1024 : UInt64) + z / (127 : UInt64)
  let r : UInt64 := (lo &&& 0x003FFFFFFFFFFFFF) + (z % (127 : UInt64)) * (0x0040000000000000 : UInt64)
  if q ≤ r then r - q else (8 * fp61ModU64 - (q - r)) % fp61ModU64

/-- The operands and result are represented low limb first. -/
@[inline, expose] def addWide (lo hi u v : UInt64) : UInt64 × UInt64 :=
  let low := lo + u
  (low, hi + v + (if low < lo then 1 else 0))

/-- Flush only full blocks and a possibly short final block. The original
scalar API admits arbitrary words. After an out-of-domain pair, preserve
its exact behavior by returning to the scalar loop at the same index. -/
@[expose] def loop (a b : Array UInt64) (n i : Nat) (count lo hi : UInt64)
    (ha : n ≤ a.size) (hb : n ≤ b.size) : UInt64 :=
  if h : i < n then
    let x := a[i]'(Nat.lt_of_lt_of_le h ha)
    let y := b[i]'(Nat.lt_of_lt_of_le h hb)
    if x < fp61ModU64 ∧ y < fp61ModU64 then
      let p := fp61MulWide x y
      let t := addWide lo hi p.1 p.2
      if count = 7 then loop a b n (i+1) 0 (reduce t.1 t.2) 0 ha hb
      else loop a b n (i+1) (count+1) t.1 t.2 ha hb
    else fp61VecDotLoop a b n i (reduce lo hi)
  else if count = 0 then lo else reduce lo hi
termination_by n-i

private abbrev cap (count : Nat) := (fp61Mod - 1) + count * ((fp61Mod - 1) ^ 2)

private abbrev value (lo hi : UInt64) := lo.toNat + 2^64 * hi.toNat

private theorem remainder (x : Nat) (q r : UInt64)
    (hq : q.toNat ≤ 8 * fp61Mod) (hr : r.toNat < fp61Mod)
    (hx : x + q.toNat = r.toNat + q.toNat * fp61Mod) :
    (if q ≤ r then r - q else (8 * fp61ModU64 - (q - r)) % fp61ModU64).toNat =
      x % fp61Mod := by
  split
  · rename_i le
    rw [UInt64.toNat_sub_of_le _ _ le]
    have h := Nat.mod_eq_of_lt (show r.toNat - q.toNat < fp61Mod by omega)
    have eq : r.toNat - q.toNat + q.toNat * fp61Mod = x := by
      change q.toNat ≤ r.toNat at le
      omega
    rw [← eq, Nat.add_mul_mod_self_right, h]
  · rename_i ne
    have hmul : (8 * fp61ModU64).toNat = 8 * fp61Mod := by decide
    have lt : r ≤ q := by
      change ¬ q.toNat ≤ r.toNat at ne
      change r.toNat ≤ q.toNat
      omega
    have le : q - r ≤ 8 * fp61ModU64 := by
      change (q - r).toNat ≤ (8 * fp61ModU64).toNat
      rw [hmul, UInt64.toNat_sub_of_le _ _ lt]
      omega
    rw [UInt64.toNat_mod, fp61ModU64_toNat, UInt64.toNat_sub_of_le _ _ le,
      hmul, UInt64.toNat_sub_of_le _ _ lt]
    have eq : 8 * fp61Mod - (q.toNat - r.toNat) + q.toNat * fp61Mod = x + 8 * fp61Mod := by
      change r.toNat ≤ q.toNat at lt
      omega
    rw [← Nat.add_mul_mod_self_right _ q.toNat fp61Mod, eq, Nat.add_mul_mod_self_right]

private theorem reduce_eq (lo hi : UInt64) (h : value lo hi ≤ cap 8) :
    (reduce lo hi).toNat = value lo hi % fp61Mod := by
  let z : UInt64 := (hi % (127 : UInt64)) * (1024 : UInt64) + (lo >>> 54)
  let q : UInt64 := (hi / (127 : UInt64)) * (1024 : UInt64) + z / (127 : UInt64)
  let r : UInt64 := (lo &&& 0x003FFFFFFFFFFFFF) + (z % (127 : UInt64)) * (0x0040000000000000 : UInt64)
  have hlo := lo.toNat_lt
  have hp : fp61Mod = 127 * 2 ^ 54 + 1 := by decide
  unfold value cap at h
  rw [hp] at h
  have hz : z.toNat = hi.toNat % 127 * 1024 + lo.toNat / 2 ^ 54 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod,
      UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    change (hi.toNat % 127 * 1024 % 2^64 + lo.toNat / 2^54) % 2^64 = _
    rw [Nat.mod_eq_of_lt (show hi.toNat % 127 * 1024 < 2^64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hq : q.toNat = hi.toNat / 127 * 1024 + z.toNat / 127 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_div]
    change (hi.toNat / 127 * 1024 % 2^64 + z.toNat / 127) % 2^64 = _
    rw [Nat.mod_eq_of_lt (show hi.toNat / 127 * 1024 < 2^64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hr : r.toNat = lo.toNat % 2^54 + z.toNat % 127 * 2^54 := by
    rw [UInt64.toNat_add, UInt64.toNat_and, UInt64.toNat_mul, UInt64.toNat_mod]
    change ((lo.toNat &&& (2^54 - 1)) + z.toNat % 127 * 2^54 % 2^64) % 2^64 = _
    rw [Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (show z.toNat % 127 * 2^54 < 2^64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  apply remainder (value lo hi) q r
  · omega
  · omega
  · unfold value
    rw [hp]
    omega

private theorem addWide_eq (lo hi u v : UInt64) (h : value lo hi + value u v ≤ cap 8) :
    value (addWide lo hi u v).1 (addWide lo hi u v).2 = value lo hi + value u v := by
  have hlo := lo.toNat_lt
  have hu := u.toNat_lt
  let c : UInt64 := if lo + u < lo then 1 else 0
  have hc : (lo + u).toNat + 2^64 * c.toNat = lo.toNat + u.toNat := by
    unfold c
    split
    · rename_i lt
      change (lo + u).toNat < lo.toNat at lt
      rw [UInt64.toNat_add] at lt ⊢
      change (lo.toNat + u.toNat) % 2^64 + 2^64 * 1 = _
      omega
    · rename_i lt
      change ¬(lo + u).toNat < lo.toNat at lt
      rw [UInt64.toNat_add] at lt ⊢
      change (lo.toNat + u.toNat) % 2^64 + 2^64 * 0 = _
      omega
  unfold value cap fp61Mod at h
  change (lo + u).toNat + 2^64 * (hi + v + c).toNat = _
  rw [UInt64.toNat_add (hi + v), UInt64.toNat_add hi]
  unfold value
  omega

private theorem canonicalStep (lo hi x y : UInt64)
    (hx : x.toNat < fp61Mod) (hy : y.toNat < fp61Mod)
    (h : value lo hi ≤ cap 8) :
    (fp61AddExec (reduce lo hi) (fp61MulExec x y)).toNat =
      (value lo hi + x.toNat * y.toNat) % fp61Mod := by
  have lt : (reduce lo hi).toNat < fp61Mod := by
    rw [reduce_eq lo hi h]
    exact Nat.mod_lt _ (by decide)
  obtain ⟨mul, mlt⟩ := fp61MulExec_eq_syntax x y hx hy
  have add := fp61AddExec_eq_syntax _ _ lt mlt
  rw [mul] at add
  have e := congrArg ModRing.val add
  change (fp61AddExec _ _).toNat % fp61Mod =
    ((reduce lo hi).toNat % fp61Mod + (x.toNat % fp61Mod * (y.toNat % fp61Mod)) % fp61Mod) %
      fp61Mod at e
  rw [Nat.mod_eq_of_lt (fp61AddExec_lt _ _ lt mlt), Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy, reduce_eq lo hi h, Nat.mod_add_mod, Nat.add_mod_mod] at e
  exact e

private theorem empty_eq (lo hi : UInt64) (h : value lo hi ≤ cap 0) :
    reduce lo hi = lo := by
  apply UInt64.toNat_inj.mp
  rw [reduce_eq lo hi (Nat.le_trans h (show cap 0 ≤ cap 8 by decide))]
  unfold value cap fp61Mod at h
  unfold value fp61Mod
  omega

private theorem step_eq (lo hi x y : UInt64) (count : Nat)
    (hc : count < 8) (bound : value lo hi ≤ cap count)
    (hx : x.toNat < fp61Mod) (hy : y.toNat < fp61Mod) :
    let p := fp61MulWide x y
    let t := addWide lo hi p.1 p.2
    value t.1 t.2 ≤ cap (count+1) ∧
    value (reduce t.1 t.2) 0 ≤ cap 0 ∧
    reduce t.1 t.2 = fp61AddExec (reduce lo hi) (fp61MulExec x y) := by
  let p := fp61MulWide x y
  let t := addWide lo hi p.1 p.2
  have hp : value p.1 p.2 = x.toNat * y.toNat := fp61MulWide_toNat x y hx hy
  have prod : x.toNat * y.toNat ≤ (fp61Mod - 1)^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have next : value lo hi + value p.1 p.2 ≤ cap (count+1) := by
    rw [hp]
    unfold cap at bound ⊢
    rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
    exact Nat.add_le_add bound prod
  have le : cap (count+1) ≤ cap 8 := Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _
  have hacc : value lo hi ≤ cap 8 := by omega
  have hw : value t.1 t.2 = value lo hi + value p.1 p.2 :=
    addWide_eq lo hi p.1 p.2 (Nat.le_trans next le)
  have ht : value t.1 t.2 ≤ cap (count+1) := by rw [hw]; exact next
  have h8 := Nat.le_trans ht le
  have step : reduce t.1 t.2 = fp61AddExec (reduce lo hi) (fp61MulExec x y) := by
    apply UInt64.toNat_inj.mp
    rw [canonicalStep _ _ _ _ hx hy hacc, reduce_eq _ _ h8, hw, hp]
  refine ⟨ht, ?_, step⟩
  have lt : (reduce t.1 t.2).toNat < fp61Mod := by
    rw [reduce_eq _ _ h8]
    exact Nat.mod_lt _ (by decide)
  change value (reduce t.1 t.2) 0 ≤ cap 0
  simp only [value, cap, UInt64.toNat_zero, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
  omega

private theorem loop_eq (a b : Array UInt64) (n fuel i : Nat) (count lo hi : UInt64)
    (ha : n ≤ a.size) (hb : n ≤ b.size)
    (hn : i + fuel = n) (hc : count.toNat < 8) (bound : value lo hi ≤ cap count.toNat) :
    loop a b n i count lo hi ha hb = fp61VecDotLoop a b n i (reduce lo hi) := by
  induction fuel generalizing i count lo hi with
  | zero =>
    have h : ¬ i < n := by omega
    rw [loop, dite_eq_right h, fp61VecDotLoop, dite_eq_right h]
    split
    · subst count
      exact (empty_eq lo hi bound).symm
    · rfl
  | succ fuel ih =>
    have h : i < n := by omega
    have hn' : i + 1 + fuel = n := by omega
    have ai := Nat.lt_of_lt_of_le h ha
    have bi := Nat.lt_of_lt_of_le h hb
    rw [loop, dite_eq_left h]
    dsimp only
    split
    · rename_i pair
      have hx : a[i].toNat < fp61Mod := by rw [← fp61ModU64_toNat]; exact pair.1
      have hy : b[i].toNat < fp61Mod := by rw [← fp61ModU64_toNat]; exact pair.2
      obtain ⟨ht, base, step⟩ := step_eq _ _ _ _ _ hc bound hx hy
      rw [fp61VecDotLoop, dite_eq_left h]
      rw [show a.getD i 0 = a[i] by simp [Array.getD, ai],
          show b.getD i 0 = b[i] by simp [Array.getD, bi], ← step]
      split
      · rw [ih _ 0 _ _ hn' (by decide) base, empty_eq _ _ base]
      · rename_i ne
        have hne : count.toNat ≠ 7 := fun e => ne (UInt64.toNat_inj.mp e)
        have inc : (count+1).toNat = count.toNat + 1 := by
          rw [UInt64.toNat_add]
          exact Nat.mod_eq_of_lt (show count.toNat + 1 < 2^64 by omega)
        exact ih _ (count+1) _ _ hn' (by rw [inc]; omega) (by rw [inc]; exact ht)
    · rfl

end Fp61Lazy

/-- Dot product of the common prefix, reducing once per block of up to
eight canonical products and using no auxiliary buffers. -/
@[expose] def fp61VecDotLazy8 (a b : Array UInt64) : UInt64 :=
  Fp61Lazy.loop a b (min a.size b.size) 0 0 0 0 (Nat.min_le_left _ _) (Nat.min_le_right _ _)

theorem fp61VecDotLazy8_eq_fp61VecDot (a b : Array UInt64) :
    fp61VecDotLazy8 a b = fp61VecDot a b := by
  unfold fp61VecDotLazy8 fp61VecDot
  rw [Fp61Lazy.loop_eq a b _ _ 0 0 0 0 (Nat.min_le_left _ _) (Nat.min_le_right _ _)
    (Nat.zero_add _) (by decide) (by decide),
    show Fp61Lazy.reduce 0 0 = 0 by decide]

/-- The delayed-reduction loop returns a canonical word, and its represented
value is the field dot product, including a short last block. -/
theorem fp61VecDotLazy8_eq_syntax {a b : Array UInt64} (ha : Fp61Canonical a)
    (hb : Fp61Canonical b) :
    (fp61VecDotLazy8 a b).toNat < fp61Mod ∧
    toSyntaxFp61 (fp61VecDotLazy8 a b) = (List.range (min a.size b.size)).foldl
      (fun s i => Fp61.add s (Fp61.mul (toSyntaxFp61 (a.getD i 0))
        (toSyntaxFp61 (b.getD i 0)))) Fp61.zero := by
  rw [fp61VecDotLazy8_eq_fp61VecDot]
  exact ⟨fp61VecDot_lt ha hb, fp61VecDot_eq_syntax ha hb⟩

end Aurora.Exec

end
