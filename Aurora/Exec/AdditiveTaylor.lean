module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Exec.AdditiveEvalFast
import all Aurora.Exec.AdditiveEvalFast

/-!
# Monomial input for the binary FFT

A divide-and-conquer Taylor split uses O(N log N) field operations at one
node. Recursing into the two halves adds a log factor for the full monomial
to novel-basis conversion. The conversion is independent of evaluation.
-/

set_option autoImplicit false
public section

namespace Aurora.Exec.FieldsSoA

namespace Additive

/-- X^(2^k), used in the Taylor split proof. -/
@[expose] def frob : Nat → GF192Word → GF192Word
  | 0, x => x
  | k+1, x => let y := frob k x; C.mul y y

private theorem frob_mul (k : Nat) (x y : GF192Word) :
    frob k (C.mul x y) = C.mul (frob k x) (frob k y) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [frob, ih, frob, frob, C.mul_four_interchange]

private theorem frob_add (k : Nat) (x y : GF192Word) :
    frob k (C.add x y) = C.add (frob k x) (frob k y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [frob, ih, frob, frob]
    generalize frob k x = u
    generalize frob k y = v
    have cancel : C.add (C.mul u v) (C.mul u v) = C.zero := C.add_left_neg _
    rw [C.right_distrib, C.left_distrib, C.left_distrib, C.mul_comm v u,
        C.add_assoc, ← C.add_assoc (C.mul u v), cancel, C.zero_add]

private theorem scalar_sqN (k : Nat) (b : UInt64) :
    scalar (gf64SqN k b) = frob k (scalar b) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [gf64SqN, ih, gf64SqExec_eq_mul_self, scalar_mul, frob_mul, frob]

private theorem append_horner (x : GF192Word) (k : Nat) (a b : List GF192Word)
    (ha : a.length = 2^k) :
    horner C x (a ++ b) = C.add (horner C x a) (C.mul (frob k x) (horner C x b)) := by
  induction k generalizing a b with
  | zero =>
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp ha
    simp only [List.cons_append, List.nil_append, horner, C.mul_zero, C.add_zero, frob]
  | succ k ih =>
    rw [Nat.pow_succ] at ha
    have hlo : (a.take (2^k)).length = 2^k := by rw [List.length_take]; omega
    have hhi : (a.drop (2^k)).length = 2^k := by rw [List.length_drop]; omega
    conv => lhs; arg 3; lhs; rw [← List.take_append_drop (2^k) a]
    rw [List.append_assoc, ih _ _ hlo, ih _ _ hhi, C.left_distrib, ← C.add_assoc,
        ← ih _ _ hlo, List.take_append_drop, ← C.mul_assoc, frob]

/-- For m = 2^k, z = X^m, s = b^m, y = X(X+b), write the input as four
consecutive m-coefficient blocks. Replace z² by y^m + sz twice, then recurse
into the two halves independently. -/
private theorem quarters (z s a b c d : GF192Word) :
    C.add (C.add a (C.mul z b)) (C.mul (C.mul z z) (C.add c (C.mul z d))) =
      let h := C.add c (C.mul s d)
      C.add (C.add a (C.mul z (C.add b (C.mul s h))))
        (C.mul (C.mul z (C.add z s)) (C.add h (C.mul z d))) := by
  let h := C.add c (C.mul s d)
  have erase (u v : GF192Word) : C.add u (C.add u v) = v := by
    rw [← C.add_assoc, show C.add u u = C.zero from C.add_left_neg u, C.zero_add]
  have key : C.add (C.mul s h) (C.mul (C.add z s) (C.add h (C.mul z d))) =
      C.mul z (C.add c (C.mul z d)) := by
    rw [C.add_comm z s, C.right_distrib, C.left_distrib s h (C.mul z d), ← C.add_assoc,
        erase, ← C.mul_assoc s, C.mul_comm s z, C.mul_assoc z, ← C.left_distrib,
        ← C.add_assoc (C.mul s d), show h = C.add (C.mul s d) c from C.add_comm _ _, erase]
  dsimp only
  rw [C.mul_assoc z (C.add z s), C.add_assoc a (C.mul z (C.add b _)),
      ← C.left_distrib, C.add_assoc b, key, C.left_distrib z b, ← C.add_assoc,
      C.mul_assoc z z]

@[expose] def addScaled (s : UInt64) (a b : List GF192Word) : List GF192Word :=
  a.zipWith (fun v w => gf192AddExec v (scalePublic s w)) b

private theorem addScaled_length (s : UInt64) (a b : List GF192Word) (h : a.length = b.length) :
    (addScaled s a b).length = a.length := by
  rw [addScaled, List.length_zipWith, h, Nat.min_self]

private theorem addScaled_horner (x : GF192Word) (s : UInt64) (a b : List GF192Word)
    (h : a.length = b.length) :
    horner C x (addScaled s a b) =
      C.add (horner C x a) (C.mul (scalar s) (horner C x b)) := by
  suffices addScaled s a b = plus a (b.map (C.mul (scalar s))) by
    rw [this, horner_plus, horner_scale]
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => cases h
  | cons v vs ih =>
    cases b with
    | nil => cases h
    | cons w ws =>
      change gf192AddExec v (scalePublic s w) :: addScaled s vs ws = _
      rw [scalePublic_mul, ih ws (Nat.succ.inj h), List.map_cons, plus]
      rfl

/-- List specification of the Taylor split at X(X+b). The executable
conversion and encoder use `taylorBuffer` on packed inputs. -/
@[expose] def taylor : Nat → UInt64 → List GF192Word → List GF192Word × List GF192Word
  | 0, _, xs => (xs.take 1, xs.drop 1)
  | k+1, b, xs =>
    let m := 2^k
    let a := xs.take m
    let ys := xs.drop m
    let v := ys.take m
    let zs := ys.drop m
    let c := zs.take m
    let d := zs.drop m
    let s := gf64SqN k b
    let h := addScaled s c d
    let l := addScaled s v h
    let lo := taylor k b (a ++ l)
    let hi := taylor k b (h ++ d)
    (lo.1 ++ hi.1, lo.2 ++ hi.2)

private theorem join_horner (x y : GF192Word) (k : Nat) (u v : List GF192Word × List GF192Word)
    (h1 : u.1.length = 2^k) (h2 : u.2.length = 2^k) :
    C.add (horner C y (u.1 ++ v.1)) (C.mul x (horner C y (u.2 ++ v.2))) =
      C.add (C.add (horner C y u.1) (C.mul x (horner C y u.2)))
        (C.mul (frob k y) (C.add (horner C y v.1) (C.mul x (horner C y v.2)))) := by
  rw [append_horner _ _ _ _ h1, append_horner _ _ _ _ h2, C.left_distrib x,
      C.add_four_interchange, C.left_distrib (frob _ _), ← C.mul_assoc x,
      C.mul_comm x (frob _ _), C.mul_assoc]

theorem taylor_correct (k : Nat) (b : UInt64) (xs : List GF192Word)
    (len : xs.length = 2^(k+1)) :
    let parts := taylor k b xs
    parts.1.length = 2^k ∧ parts.2.length = 2^k ∧
    ∀ x, let y := C.mul x (C.add x (scalar b))
         C.add (horner C y parts.1) (C.mul x (horner C y parts.2)) = horner C x xs := by
  induction k generalizing xs with
  | zero =>
    match xs with
    | [a,v] =>
      refine ⟨rfl, rfl, ?_⟩
      intro x
      simp only [taylor, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        horner, C.mul_zero, C.add_zero]
    | [] => cases len
    | [_] => cases len
    | _::_::_::_ => simp only [List.length_cons, Nat.pow_succ] at len; omega
  | succ k ih =>
    let m := 2^k
    let a := xs.take m
    let ys := xs.drop m
    let v := ys.take m
    let zs := ys.drop m
    let c := zs.take m
    let d := zs.drop m
    let s := gf64SqN k b
    let h := addScaled s c d
    let l := addScaled s v h
    rw [Nat.pow_succ, Nat.pow_succ] at len
    have ha : a.length = 2^k := by simp only [a, m, List.length_take]; omega
    have hv : v.length = 2^k := by simp only [v, ys, m, List.length_take, List.length_drop]; omega
    have hc : c.length = 2^k := by simp only [c, zs, ys, m, List.length_take, List.length_drop]; omega
    have hd : d.length = 2^k := by simp only [d, zs, ys, m, List.length_drop]; omega
    have hh : h.length = 2^k := (addScaled_length s c d (hc.trans hd.symm)).trans hc
    have hl : l.length = 2^k := (addScaled_length s v h (hv.trans hh.symm)).trans hv
    have hav : (a ++ v).length = 2^(k+1) := by rw [List.length_append, ha, hv, Nat.pow_succ]; omega
    have sum : (a ++ v) ++ (c ++ d) = xs := by
      rw [show c ++ d = zs from List.take_append_drop _ _, List.append_assoc,
        show v ++ zs = ys from List.take_append_drop _ _, show a ++ ys = xs from List.take_append_drop _ _]
    obtain ⟨lo1,lo2,lo⟩ := ih (a ++ l) (by rw [List.length_append, ha, hl, Nat.pow_succ]; omega)
    obtain ⟨hi1,hi2,hi⟩ := ih (h ++ d) (by rw [List.length_append, hh, hd, Nat.pow_succ]; omega)
    let left := taylor k b (a ++ l)
    let right := taylor k b (h ++ d)
    rw [taylor]
    refine ⟨?_, ?_, ?_⟩
    · change (left.1 ++ right.1).length = _
      rw [List.length_append, lo1, hi1, Nat.pow_succ]; omega
    · change (left.2 ++ right.2).length = _
      rw [List.length_append, lo2, hi2, Nat.pow_succ]; omega
    · intro x
      let y := C.mul x (C.add x (scalar b))
      change C.add (horner C y (left.1 ++ right.1)) (C.mul x (horner C y (left.2 ++ right.2))) = _
      rw [join_horner x y k left right lo1 lo2, lo x, hi x, append_horner _ _ _ _ ha,
          append_horner _ _ _ _ hh]
      unfold y l
      rw [addScaled_horner x s v h (hv.trans hh.symm)]
      unfold h
      rw [addScaled_horner x s c d (hc.trans hd.symm), scalar_sqN, frob_mul, frob_add]
      conv => rhs; rw [← sum, append_horner _ _ _ _ hav, append_horner _ _ _ _ ha,
        append_horner _ _ _ _ hc, frob]
      exact (quarters _ _ _ _ _ _).symm


/-! ### Taylor conversion in an owned buffer

Each pass adds a scaled window to the preceding window. The two recursive
calls touch disjoint contiguous halves. Leaving the result interleaved
avoids copying either branch while unwinding the recursion. -/

@[expose] def addWindow (s : UInt64) (distance : Nat) :
    Nat → Nat → SoA3GF192 → SoA3GF192
  | 0, _, t => t
  | n+1, i, t =>
    let v := gf192AddExec (soa3Get t i) (scalePublic s (soa3Get t (i + distance)))
    addWindow s distance n (i+1) (soa3Set t i v)

@[expose] def taylorRun : Nat → UInt64 → Nat → SoA3GF192 → SoA3GF192
  | 0, _, _, t => t
  | k+1, b, i, t =>
    let m := 2^k
    let s := gf64SqN k b
    let t := addWindow s m m (i + 2*m) t
    let t := addWindow s m m (i + m) t
    let t := taylorRun k b i t
    taylorRun k b (i + 2*m) t

@[expose] def taylorBuffer (k : Nat) (b : UInt64) (t : SoA3GF192) : SoA3GF192 × SoA3GF192 :=
  let t := taylorRun k b 0 t
  (splitColumn k 0 t, splitColumn k 1 t)

private def Reads (t : SoA3GF192) (base stride : Nat) (xs : List GF192Word) : Prop :=
  ∀ j (hj : j < xs.length), soa3Get t (base + stride*j) = xs[j]

private structure Writes (t u : SoA3GF192) (base count : Nat) : Prop where
  size : soa3Size u = soa3Size t
  frame : ∀ j, j < base ∨ base + count ≤ j → soa3Get u j = soa3Get t j

private theorem Reads.move {t u : SoA3GF192} {base stride start count : Nat}
    {xs : List GF192Word} (r : Reads t base stride xs) (w : Writes t u start count)
    (out : ∀ j, j < xs.length → base + stride*j < start ∨ start + count ≤ base + stride*j) :
    Reads u base stride xs := by
  intro j hj
  rw [w.frame _ (out j hj), r j hj]

private theorem Reads.append {t : SoA3GF192} {base stride start : Nat}
    {xs ys : List GF192Word} (r : Reads t base stride xs) (s : Reads t start stride ys)
    (h : start = base + stride*xs.length) : Reads t base stride (xs ++ ys) := by
  intro j hj
  rw [List.length_append] at hj
  by_cases lt : j < xs.length
  · rw [List.getElem_append_left lt, r j lt]
  · have hj' : j-xs.length < ys.length := by omega
    have eq : base + stride*j = start + stride*(j-xs.length) := by
      rw [h, Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le (by omega)]
    rw [List.getElem_append_right (by omega : xs.length ≤ j), eq, s _ hj']

private theorem Reads.take {t : SoA3GF192} {base : Nat} {xs : List GF192Word}
    (r : Reads t base 1 xs) (m : Nat) : Reads t base 1 (xs.take m) := by
  intro j hj
  rw [List.getElem_take, r j (by rw [List.length_take] at hj; omega)]

private theorem Reads.drop {t : SoA3GF192} {base : Nat} {xs : List GF192Word}
    (r : Reads t base 1 xs) (m start : Nat) (e : start = base + m) :
    Reads t start 1 (xs.drop m) := by
  intro j hj
  rw [List.getElem_drop, e, Nat.add_assoc, Nat.one_mul]
  simpa only [Nat.one_mul] using r (m+j) (by rw [List.length_drop] at hj; omega)

private theorem get_set (t : SoA3GF192) (i : Nat) (hi : i < soa3Size t) (x : GF192Word) :
    soa3Get (soa3Set t i x) i = x := by
  have h := Nat.lt_min.mp hi
  have l := Nat.lt_min.mp h.2
  simp only [soa3Set, soa3Get, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds_self_of_lt h.1,
    Array.getElem?_setIfInBounds_self_of_lt l.1,
    Array.getElem?_setIfInBounds_self_of_lt l.2, Option.getD_some]

private theorem addWindow_spec (s : UInt64) (d n i : Nat) (t : SoA3GF192)
    (cap : i + n ≤ soa3Size t) :
    let u := addWindow s d n i t
    Writes t u i n ∧ ∀ j, i ≤ j → j < i+n →
      soa3Get u j = gf192AddExec (soa3Get t j) (scalePublic s (soa3Get t (j+d))) := by
  induction n generalizing i t with
  | zero => exact ⟨⟨rfl, fun _ _ => rfl⟩, fun _ _ _ => by omega⟩
  | succ n ih =>
    let v := gf192AddExec (soa3Get t i) (scalePublic s (soa3Get t (i+d)))
    let u := soa3Set t i v
    have size : soa3Size u = soa3Size t := by simp only [u, soa3Set, soa3Size, Array.size_setIfInBounds]
    have keep (j : Nat) (h : i ≠ j) : soa3Get u j = soa3Get t j := by
      simp only [u, soa3Set, soa3Get, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne h]
    obtain ⟨frame,write⟩ := ih (i+1) u (by rw [size]; omega)
    rw [addWindow]
    change Writes t (addWindow s d n (i+1) u) i (n+1) ∧ _
    refine ⟨⟨frame.size.trans size, fun j hj => (frame.frame _ (by omega)).trans (keep j (by omega))⟩, ?_⟩
    intro j lo hi
    by_cases e : i = j
    · subst j
      exact (frame.frame i (by omega)).trans (get_set t i (by omega) v)
    · exact (write j (by omega) (by omega)).trans (by rw [keep j e, keep (j+d) (by omega)])

private theorem Reads.addScaled {t : SoA3GF192} {i j n : Nat} {a b : List GF192Word}
    (r : Reads t i 1 a) (q : Reads t j 1 b) (s : UInt64) (ha : a.length = n)
    (hb : b.length = n) (offset : j = i + n) (cap : i+n ≤ soa3Size t) :
    let u := addWindow s n n i t
    Writes t u i n ∧ Reads u i 1 (Additive.addScaled s a b) := by
  obtain ⟨frame,write⟩ := addWindow_spec s n n i t cap
  refine ⟨frame, ?_⟩
  intro l hl
  simp only [Additive.addScaled, List.getElem_zipWith, List.length_zipWith, ha, hb, Nat.min_self] at hl ⊢
  rw [write _ (by omega) (by omega), show i+1*l+n = j+1*l by omega,
    r l (by omega), q l (by omega)]

private theorem taylorRun_spec (k : Nat) (b : UInt64) (t : SoA3GF192)
    (i : Nat) (xs : List GF192Word) (len : xs.length = 2^(k+1))
    (cap : i + 2^(k+1) ≤ soa3Size t) (reads : Reads t i 1 xs) :
    let u := taylorRun k b i t
    let parts := taylor k b xs
    Writes t u i (2^(k+1)) ∧ Reads u i 2 parts.1 ∧ Reads u (i+1) 2 parts.2 := by
  induction k generalizing t i xs with
  | zero =>
    match xs with
    | [a,b] =>
      refine ⟨⟨rfl, fun _ _ => rfl⟩, ?_, ?_⟩
      · intro j hj
        change j < 1 at hj
        obtain rfl : j = 0 := by omega
        exact reads 0 (by simp)
      · intro j hj
        change j < 1 at hj
        obtain rfl : j = 0 := by omega
        exact reads 1 (by simp)
    | [] => cases len
    | [_] => cases len
    | _::_::_::_ => simp only [List.length_cons, Nat.pow_succ] at len; omega
  | succ k ih =>
    let m := 2^k
    let a := xs.take m
    let ys := xs.drop m
    let v := ys.take m
    let zs := ys.drop m
    let c := zs.take m
    let d := zs.drop m
    let s := gf64SqN k b
    let h := addScaled s c d
    let l := addScaled s v h
    have half : 2^(k+1) = 2*m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [Nat.pow_succ, half] at len cap
    have ha : a.length = m := by rw [List.length_take]; omega
    have hv : v.length = m := by simp only [v, ys, List.length_take, List.length_drop]; omega
    have hc : c.length = m := by simp only [c, zs, ys, List.length_take, List.length_drop]; omega
    have hd : d.length = m := by simp only [d, zs, ys, List.length_drop]; omega
    have hh : h.length = m := (addScaled_length s c d (hc.trans hd.symm)).trans hc
    have hl : l.length = m := (addScaled_length s v h (hv.trans hh.symm)).trans hv
    have ra : Reads t i 1 a := reads.take m
    have ry := reads.drop m (i+m) rfl
    have rv : Reads t (i+m) 1 v := ry.take m
    have rz := ry.drop m (i+2*m) (by omega)
    have rc : Reads t (i+2*m) 1 c := rz.take m
    have rd : Reads t (i+3*m) 1 d := rz.drop m _ (by omega)
    obtain ⟨w₁,rh⟩ := rc.addScaled rd s hc hd (by omega) (by omega)
    have rv' := rv.move w₁ (by intro j hj; omega)
    obtain ⟨w₂,rl⟩ := rv'.addScaled rh s hv hh (by omega) (by rw [w₁.size]; omega)
    have ra' := (ra.move w₁ (by intro j hj; omega)).move w₂ (by intro j hj; omega)
    have rd' := (rd.move w₁ (by intro j hj; omega)).move w₂ (by intro j hj; omega)
    have rh' := rh.move w₂ (by intro j hj; omega)
    have left : (a ++ l).length = 2^(k+1) := by rw [List.length_append, ha, hl, half]; omega
    have right : (h ++ d).length = 2^(k+1) := by rw [List.length_append, hh, hd, half]; omega
    obtain ⟨w₃,e₁,o₁⟩ := ih _ i (a ++ l) left (by rw [w₂.size,w₁.size]; omega)
      (ra'.append rl (by omega))
    have high := (rh'.append rd' (by change i+3*m = i+2*m+1*h.length; omega)).move w₃
      (by intro j hj; omega)
    obtain ⟨w₄,e₂,o₂⟩ := ih _ (i+2*m) (h ++ d) right (by rw [w₃.size,w₂.size,w₁.size]; omega) high
    obtain ⟨le,lo,_⟩ := taylor_correct k b (a ++ l) left
    change (taylor k b (a ++ l)).1.length = m at le
    change (taylor k b (a ++ l)).2.length = m at lo
    rw [taylorRun, taylor]
    refine ⟨⟨w₄.size.trans (w₃.size.trans (w₂.size.trans w₁.size)), ?_⟩, ?_, ?_⟩
    · intro j hj
      rw [Nat.pow_succ, half] at hj
      exact (w₄.frame j (by omega)).trans ((w₃.frame j (by omega)).trans
        ((w₂.frame j (by omega)).trans (w₁.frame j (by omega))))
    · exact (e₁.move w₄ (by intro j hj; omega)).append e₂ (by omega)
    · exact (o₁.move w₄ (by intro j hj; omega)).append o₂ (by omega)

private theorem split_reads (k d : Nat) (t : SoA3GF192) (xs : List GF192Word)
    (len : xs.length = 2^k) (h : Reads t d 2 xs) :
    soa3Size (splitColumn k d t) = 2^k ∧ Reads (splitColumn k d t) 0 1 xs := by
  refine ⟨by simp [soa3Size, splitColumn], ?_⟩
  intro j hj
  have lt : j < 2^k := by omega
  rw [← h j hj]
  simp [splitColumn, soa3Get, Array.getD, lt, Nat.add_comm d]

private theorem taylorBuffer_spec (k : Nat) (b : UInt64) (t : SoA3GF192)
    (xs : List GF192Word) (len : xs.length = 2^(k+1))
    (cap : soa3Size t = 2^(k+1)) (reads : Reads t 0 1 xs) :
    let u := taylorBuffer k b t
    let parts := taylor k b xs
    soa3Size u.1 = 2^k ∧ Reads u.1 0 1 parts.1 ∧ soa3Size u.2 = 2^k ∧ Reads u.2 0 1 parts.2 := by
  obtain ⟨_,e,o⟩ := taylorRun_spec k b t 0 xs len (by omega) reads
  obtain ⟨le,lo,_⟩ := taylor_correct k b xs len
  obtain ⟨se,re⟩ := split_reads k 0 _ _ le e
  exact ⟨se,re,split_reads k 1 _ _ lo o⟩


private theorem reads_coefficients (t : SoA3GF192) : Reads t 0 1 (rsCoefficients t) := by
  intro i hi
  simp [rsCoefficients]

private theorem reads_list (xs : List GF192Word) : Reads (soa3OfWords xs.toArray) 0 1 xs := by
  simpa only [rsCoefficients_soa3OfWords, List.toList_toArray] using
    reads_coefficients (soa3OfWords xs.toArray)

/-- A nonconstant four-coefficient input exercises both middle-quarter
updates and the two output strides. -/
private theorem quarter_witness :
    let xs := [gf192Zero, gf192One, gf192One, gf192Zero]
    let t := soa3OfWords xs.toArray
    let u := taylorRun 1 1 0 t
    Writes t u 0 4 ∧ Reads u 0 2 (taylor 1 1 xs).1 ∧ Reads u 1 2 (taylor 1 1 xs).2 := by
  let xs := [gf192Zero, gf192One, gf192One, gf192Zero]
  exact taylorRun_spec 1 1 _ 0 xs rfl
    (by rw [soa3OfWords_size, List.size_toArray]; exact Nat.le_refl _) (reads_list xs)

private theorem split_coefficients (k d : Nat) (t : SoA3GF192) :
    rsCoefficients (splitColumn k d t) =
      List.ofFn (fun j : Fin (2^k) => soa3Get t (2*j.val+d)) := by
  apply List.ext_getElem
  · simp [rsCoefficients, soa3Size, splitColumn]
  · intro j _ hj
    rw [List.length_ofFn] at hj
    simp [rsCoefficients, splitColumn, soa3Get, Array.getD, hj]

private theorem Reads.coefficients {u : SoA3GF192} {xs : List GF192Word}
    (r : Reads u 0 1 xs) (len : soa3Size u = xs.length) : rsCoefficients u = xs := by
  apply List.ext_getElem
  · simp [rsCoefficients, len]
  · intro i _ hi
    simpa only [rsCoefficients, List.getElem_map, List.getElem_range, Nat.one_mul,
      Nat.zero_add] using r i hi

/-- The list entry point packs once and unpacks at the boundary. Outside
the specified power-of-two shape, preserve the truncation semantics of
`zipWith`. The packed encoder below bypasses both conversions. -/
@[expose] def taylorList (k : Nat) (b : UInt64) (xs : List GF192Word) :
    List GF192Word × List GF192Word :=
  if xs.length = 2^(k+1) then
    let t := taylorRun k b 0 (soa3OfWords xs.toArray)
    let read := fun d => List.ofFn (fun j : Fin (2^k) => soa3Get t (2*j.val+d))
    (read 0, read 1)
  else taylor k b xs

@[csimp] theorem taylor_eq_taylorList : @taylor = @taylorList := by
  funext k b xs
  unfold taylorList
  split
  · next len =>
    obtain ⟨se,re,so,ro⟩ := taylorBuffer_spec k b _ xs len
      (by rw [soa3OfWords_size, List.size_toArray, len]) (reads_list xs)
    obtain ⟨le,lo,_⟩ := taylor_correct k b xs len
    dsimp only
    rw [← split_coefficients k 0, ← split_coefficients k 1]
    exact Prod.ext (re.coefficients (se.trans le.symm)).symm
      (ro.coefficients (so.trans lo.symm)).symm
  · rfl

theorem tabulate_congr (n : Nat) (f g : Nat → GF192Word) (h : ∀ i < n, f i = g i) :
    tabulate n f = tabulate n g := by
  have e : (fun i : Fin n => f i.val) = (fun i : Fin n => g i.val) :=
    funext fun i => h i i.isLt
  unfold tabulate
  rw [e]

theorem tabulate_unique (n : Nat) (a : SoA3GF192)
    (ha : ∃ f, a = tabulate n f) :
    tabulate n (soa3Get a) = a := by
  obtain ⟨f,rfl⟩ := ha
  exact tabulate_congr n _ f (tabulate_get n f)

private theorem split_tabulate (k d : Nat) (hd : d < 2) (f : Nat → GF192Word) :
    splitColumn k d (tabulate (2^(k+1)) f) =
      tabulate (2^k) (fun i => f (2*i+d)) := by
  have lt (i : Fin (2^k)) : 2*i.val + d < 2^(k+1) := by rw [Nat.pow_succ]; omega
  simp [splitColumn, tabulate, Array.map_ofFn, Array.getD, lt, Function.comp_def]

@[expose] def interleave (k : Nat) (e o : SoA3GF192) : SoA3GF192 :=
  tabulate (2^(k+1)) fun i => soa3Get (if i % 2 = 0 then e else o) (i/2)

/-- Convert monomial coefficients directly from an owned packed buffer. -/
@[expose] def convert : Nat → (Nat → UInt64) → SoA3GF192 → SoA3GF192
  | 0, _, t => tabulate 1 fun _ => soa3Get t 0
  | k+1, p, t =>
    let q := point (image k p)
    let (e,o) := taylorBuffer k (p 1) t
    interleave k (convert k q e) (convert k q o)

private theorem convert_shape (k : Nat) (p : Nat → UInt64) (t : SoA3GF192) :
    ∃ f, convert k p t = tabulate (2^k) f := by
  cases k with
  | zero => exact ⟨_,rfl⟩
  | succ k => simp only [convert, interleave]; exact ⟨_,rfl⟩

private theorem convert_correct (k : Nat) (p : Nat → UInt64) (t : SoA3GF192)
    (xs : List GF192Word) (len : xs.length = 2^k) (cap : soa3Size t = 2^k)
    (r : Reads t 0 1 xs) (x : GF192Word) :
    horner C x (expand k p (convert k p t)) = horner C x xs := by
  induction k generalizing t p xs x with
  | zero =>
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp len
    have h : soa3Get t 0 = v := r 0 (by simp)
    rw [convert, expand, tabulate_get _ _ _ (by decide), h]
  | succ k ih =>
    let q := point (image k p)
    let parts := taylorBuffer k (p 1) t
    let e := convert k q parts.1
    let o := convert k q parts.2
    have he : splitColumn k 0 (interleave k e o) = e := by
      rw [interleave, split_tabulate k 0 (by decide)]
      refine Eq.trans ?_ (tabulate_unique _ e (convert_shape _ _ _))
      apply tabulate_congr
      intro i _
      simp
    have ho : splitColumn k 1 (interleave k e o) = o := by
      rw [interleave, split_tabulate k 1 (by decide)]
      refine Eq.trans ?_ (tabulate_unique _ o (convert_shape _ _ _))
      apply tabulate_congr
      intro i _
      simp only [show ¬(2*i+1)%2 = 0 by omega, ↓reduceIte, show (2*i+1)/2 = i by omega]
    obtain ⟨le,lo,eq⟩ := taylor_correct k (p 1) xs len
    obtain ⟨se,re,so,ro⟩ := taylorBuffer_spec k (p 1) t xs len cap r
    rw [convert, horner_expand_step]
    dsimp only
    rw [he, ho, ih q _ _ le se re, ih q _ _ lo so ro]
    exact eq x

/-- Fuse the Taylor split into the transform. For rate-half encoding this
keeps the input at the original message length. No zero coefficients or
intermediate novel-basis arrays need to be materialized. -/
@[expose] def encodeBuffer (k : Nat) (p : Nat → UInt64) (t : SoA3GF192) : SoA3GF192 :=
  transform (fun u => soa3Get u 0) taylorBuffer 1 k p t

private theorem encodeBuffer_get (k : Nat) (p : Nat → UInt64)
    (hp : ∀ i < 2^(k+1), ∀ j < 2^(k+1), p (i ^^^ j) = p i ^^^ p j)
    (t : SoA3GF192) (xs : List GF192Word) (len : xs.length = 2^k)
    (cap : soa3Size t = 2^k) (r : Reads t 0 1 xs) (i : Nat) (hi : i < 2^(k+1)) :
    soa3Get (encodeBuffer k p t) i = horner C (scalar (p i)) xs := by
  unfold encodeBuffer
  induction k generalizing p t xs i with
  | zero =>
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp len
    have h : soa3Get t 0 = v := r 0 (by simp)
    rw [transform, tabulate_get _ _ _ hi, horner, horner, C.mul_zero, C.add_zero, h]
  | succ k ih =>
    have lt : i/2 < 2^(k+1) := by rw [Nat.pow_succ] at hi; omega
    have step : scalar (point (image (k+1) p) (i/2)) =
        C.mul (scalar (p i)) (C.add (scalar (p i)) (scalar (p 1))) := by
      rw [image_pair _ p hp i hi, project_mul, scalar_mul, scalar_xor]
    obtain ⟨le,lo,eq⟩ := taylor_correct k (p 1) xs len
    obtain ⟨se,re,so,ro⟩ := taylorBuffer_spec k (p 1) t xs len cap r
    rw [transform, Nat.add_comm 1 k, tabulate_get _ _ _ hi,
        ih _ (image_linear _ p hp) _ _ le se re _ lt,
        ih _ (image_linear _ p hp) _ _ lo so ro _ lt, scalePublic_mul, step]
    exact eq _

/-! ### Batched Taylor conversion

At stride `s` the coefficient with row `j` and column `u` occupies `s*j+u`.
The middle-quarter updates for all columns are therefore two contiguous
windows. Keep the interleaved layout when descending and use its low bits
as column selectors. Only the rate-half encoder needs an output expansion. -/

namespace Linear

@[expose] def taylorBatch (s : Nat) : Nat → UInt64 → Nat → SoA3GF192 → SoA3GF192
  | 0, _, _, a => a
  | k+1, b, i, a =>
    let m := 2^k
    let z := gf64SqN k b
    let a := addWindow z (s*m) (s*m) (s*(i+2*m)) a
    let a := addWindow z (s*m) (s*m) (s*(i+m)) a
    let a := taylorBatch s k b i a
    taylorBatch s k b (i+2*m) a

/-- Conversion stops at the interleaved coefficient array. For encoding,
duplicate it once and apply the monic stages in reverse depth order. -/
@[expose] def runTaylor (evaluate : Bool) :
    Nat → (Nat → UInt64) → Nat → SoA3GF192 → SoA3GF192
  | 0, _, s, a => if evaluate then tabulate (s*2) (fun i => soa3Get a (i%s)) else a
  | k+1, p, s, a =>
    let depth := if evaluate then 1+k else k
    let q := point (image depth p)
    let a := runTaylor evaluate k q (2*s) (taylorBatch s k (p 1) 0 a)
    if evaluate then stage (monic p) s (2^depth) a else a

private structure Column (s u n : Nat) (a v : SoA3GF192) : Prop where
  lt : u < s
  whole : Shape a (s*n)
  part : Shape v n
  get : ∀ j < n, soa3Get a (s*j+u) = soa3Get v j

private theorem window_shape (z : UInt64) (d m i : Nat) {n : Nat} {a : SoA3GF192}
    (h : Shape a n) : Shape (addWindow z d m i a) n := by
  induction m generalizing i a with
  | zero => exact h
  | succ m ih =>
    rw [addWindow]
    apply ih
    simpa only [Shape, soa3Set, Array.size_setIfInBounds] using h

private theorem column_size {n : Nat} {a : SoA3GF192} (h : Shape a n) : soa3Size a = n := by
  simp [soa3Size, h.1, h.2.1, h.2.2]

private theorem Column.window {s u n : Nat} {a v : SoA3GF192} (r : Column s u n a v)
    (z : UInt64) (m i : Nat) (cap : i+m+m ≤ n) :
    Column s u n (addWindow z (s*m) (s*m) (s*i) a) (addWindow z m m i v) := by
  obtain ⟨wa,xa⟩ := addWindow_spec z (s*m) (s*m) (s*i) a (by
    rw [column_size r.whole, ← Nat.mul_add]
    exact Nat.mul_le_mul_left s (by omega))
  obtain ⟨wv,xv⟩ := addWindow_spec z m m i v (by rw [column_size r.part]; omega)
  refine ⟨r.lt, window_shape _ _ _ _ r.whole, window_shape _ _ _ _ r.part, ?_⟩
  intro j hj
  have hu := r.lt
  by_cases lo : i ≤ j
  · have slo := Nat.mul_le_mul_left s lo
    by_cases hi : j < i+m
    · have shi := Nat.mul_le_mul_left s hi
      rw [Nat.mul_succ, Nat.mul_add s i] at shi
      rw [xa _ (by omega) (by omega), xv _ lo hi, r.get j hj,
          show s*j+u+s*m = s*(j+m)+u by rw [Nat.mul_add]; omega, r.get _ (by omega)]
    · have shi := Nat.mul_le_mul_left s (show i+m ≤ j by omega)
      rw [Nat.mul_add] at shi
      rw [wa.frame _ (by omega), wv.frame _ (by omega), r.get j hj]
  · have slo := Nat.mul_le_mul_left s (show j < i by omega)
    rw [Nat.mul_succ] at slo
    rw [wa.frame _ (by omega), wv.frame _ (by omega), r.get j hj]

private theorem Column.batch {s u n : Nat} {a v : SoA3GF192} (r : Column s u n a v)
    (k : Nat) (b : UInt64) (i : Nat) (cap : i + 2^(k+1) ≤ n) :
    Column s u n (taylorBatch s k b i a) (taylorRun k b i v) := by
  induction k generalizing a v i with
  | zero => exact r
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ] at cap
    let m := 2^k
    let z := gf64SqN k b
    have high := r.window z m (i+2*m) (by omega)
    have low := high.window z m (i+m) (by omega)
    have left := ih low i (by rw [Nat.pow_succ]; omega)
    exact ih left (i+2*m) (by rw [Nat.pow_succ]; omega)

private theorem Column.children {s u k : Nat} {a v : SoA3GF192}
    (r : Column s u (2^(k+1)) a v) (b : UInt64) :
    let t := taylorBatch s k b 0 a
    let parts := taylorBuffer k b v
    Column (2*s) u (2^k) t parts.1 ∧ Column (2*s) (u+s) (2^k) t parts.2 := by
  have h := r.batch k b 0 (by omega)
  have hu := r.lt
  have hs : Shape (taylorBatch s k b 0 a) (2*s*2^k) := by
    rw [← stride_step]
    exact h.whole
  refine ⟨⟨by omega, hs, by simp [Shape, taylorBuffer, splitColumn], ?_⟩,
          ⟨by omega, hs, by simp [Shape, taylorBuffer, splitColumn], ?_⟩⟩
  · intro i hi
    have eq := h.get (2*i) (by rw [Nat.pow_succ]; omega)
    rw [← Nat.mul_assoc, Nat.mul_comm s 2] at eq
    simpa [taylorBuffer, splitColumn, soa3Get, Array.getD, hi] using eq
  · intro i hi
    have eq := h.get (2*i+1) (by rw [Nat.pow_succ]; omega)
    rw [Nat.mul_succ, ← Nat.mul_assoc, Nat.mul_comm s 2, Nat.add_right_comm _ s u,
        Nat.add_assoc] at eq
    simpa [taylorBuffer, splitColumn, soa3Get, Array.getD, hi] using eq

private theorem convert_column (k : Nat) (p : Nat → UInt64) (s u : Nat)
    (a v : SoA3GF192) (r : Column s u (2^k) a v) :
    Column s u (2^k) (runTaylor false k p s a) (convert k p v) := by
  induction k generalizing p s u a v with
  | zero =>
    rw [convert]
    refine ⟨r.lt, r.whole, shape_tabulate _ _, ?_⟩
    intro i hi
    have h : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    rw [tabulate_get _ _ _ hi]
    exact r.get 0 hi
  | succ k ih =>
    obtain ⟨lo,ho⟩ := r.children (p 1)
    let q := point (image k p)
    have e := ih q _ _ _ _ lo
    have o := ih q _ _ _ _ ho
    simp only [convert, taylorBuffer]
    refine ⟨r.lt, by rw [stride_step]; exact e.whole, shape_tabulate _ _, ?_⟩
    intro i hi
    have lt : i/2 < 2^k := by rw [Nat.pow_succ] at hi; omega
    rw [interleave, tabulate_get _ _ _ hi]
    split
    · rw [show s*i+u = 2*s*(i/2)+u by
        rw [Nat.mul_comm 2 s, Nat.mul_assoc, show 2*(i/2) = i by omega]]
      exact e.get _ lt
    · rw [show s*i+u = 2*s*(i/2)+(u+s) by
        rw [Nat.mul_comm 2 s, Nat.mul_assoc, ← Nat.add_assoc, Nat.add_right_comm _ u s,
            ← Nat.mul_succ, show (2*(i/2)).succ = i by omega]]
      exact o.get _ lt

private theorem encode_column (k : Nat) (p : Nat → UInt64) (s u : Nat)
    (a v : SoA3GF192) (r : Column s u (2^k) a v) :
    Column s u (2^(1+k)) (runTaylor true k p s a) (encodeBuffer k p v) := by
  induction k generalizing p s u a v with
  | zero =>
    rw [encodeBuffer, transform, runTaylor, ite_eq_left rfl]
    refine ⟨r.lt, shape_tabulate (s*2) _, shape_tabulate _ _, ?_⟩
    intro i hi
    have h := Nat.mul_le_mul_left s hi
    rw [Nat.mul_succ] at h
    have hu := r.lt
    have lt : s*i+u < s*2 := by omega
    rw [tabulate_get _ _ _ lt, Nat.mul_add_mod, Nat.mod_eq_of_lt hu,
        tabulate_get _ _ _ hi]
    simpa only [Nat.mul_zero, Nat.zero_add] using r.get 0 (by decide)
  | succ k ih =>
    obtain ⟨lo,ho⟩ := r.children (p 1)
    let q := point (image (1+k) p)
    have e := ih q _ _ _ _ lo
    have o := ih q _ _ _ _ ho
    simp only [encodeBuffer, transform, taylorBuffer, Nat.add_succ]
    refine ⟨r.lt, ?_, shape_tabulate _ _, ?_⟩
    · rw [stride_step]
      exact shape_stage (monic p) s (2^(1+k)) _ _ e.whole
    · intro i hi
      have lt : i/2 < 2^(1+k) := by rw [Nat.pow_succ] at hi; omega
      simp only [runTaylor, ↓reduceIte]
      rw [stage_get _ _ _ _ _ _ lt r.lt e.whole]
      dsimp only
      rw [e.get _ lt, o.get _ lt, monic_pair, tabulate_get _ _ _ hi]
      split
      · rw [show 2*(i/2) = i by omega]; rfl
      · rw [show 2*(i/2)+1 = i by omega]; rfl

private theorem root_column {n : Nat} {a : SoA3GF192} (h : Shape a n) : Column 1 0 n a a :=
  ⟨by decide, by rwa [Nat.one_mul], h, by simp⟩

private theorem Column.result {n : Nat} {a v : SoA3GF192} (r : Column 1 0 n a v) :
    v = a := by
  apply shape_ext _ _ n r.part (by simpa only [Nat.one_mul] using r.whole)
  intro i hi
  simpa only [Nat.one_mul, Nat.add_zero] using (r.get i hi).symm

end Linear

open Linear

/-- Only use the flat layout when every lane has exactly the required size.
The reference operation retains its individual missing-limb semantics. -/
@[expose] def convertOwned (k : Nat) (p : Nat → UInt64) (a : SoA3GF192) : SoA3GF192 :=
  let n := 2^k
  if a.l0.size = n ∧ a.l1.size = n ∧ a.l2.size = n then runTaylor false k p 1 a
  else convert k p a

@[csimp] theorem convert_eq_convertOwned : convert = convertOwned := by
  funext k p a
  simp only [convertOwned]
  split
  · next h => exact (convert_column k p 1 0 a a (root_column h)).result
  · rfl

@[expose] def encodeOwned (k : Nat) (p : Nat → UInt64) (a : SoA3GF192) : SoA3GF192 :=
  let n := 2^k
  if a.l0.size = n ∧ a.l1.size = n ∧ a.l2.size = n then runTaylor true k p 1 a
  else encodeBuffer k p a

@[csimp] theorem encodeBuffer_eq_encodeOwned : encodeBuffer = encodeOwned := by
  funext k p a
  simp only [encodeOwned]
  split
  · next h => exact (encode_column k p 1 0 a a (root_column h)).result
  · rfl

/-- Convert exactly 2^k ordinary monomial coefficients to the unnormalized
novel basis. The list is packed once, at the boundary. -/
@[expose] def fromMonomial (k : Nat) (p : Nat → UInt64) (xs : List GF192Word) : SoA3GF192 :=
  convert k p (soa3OfWords xs.toArray)

theorem fromMonomial_correct (k : Nat) (p : Nat → UInt64) (xs : List GF192Word)
    (len : xs.length = 2^k) (x : GF192Word) :
    horner C x (expand k p (fromMonomial k p xs)) = horner C x xs :=
  convert_correct k p _ xs len (by rw [soa3OfWords_size, List.size_toArray, len]) (reads_list xs) x

@[expose] def encode (k : Nat) (p : Nat → UInt64) (xs : List GF192Word) : SoA3GF192 :=
  encodeBuffer k p (soa3OfWords xs.toArray)

theorem encode_get (k : Nat) (p : Nat → UInt64)
    (hp : ∀ i < 2^(k+1), ∀ j < 2^(k+1), p (i ^^^ j) = p i ^^^ p j)
    (xs : List GF192Word) (len : xs.length = 2^k) (i : Nat) (hi : i < 2^(k+1)) :
    soa3Get (encode k p xs) i = horner C (scalar (p i)) xs :=
  encodeBuffer_get k p hp _ xs len (by rw [soa3OfWords_size, List.size_toArray, len])
    (reads_list xs) i hi

end Additive

/-- A rate-half encoder for ordinary monomials of length 2^k. Including
conversion this costs O(N log² N) field operations. -/
@[expose] def soa3EncodeRsMonomialFast (k : Nat) (a : SoA3GF192) : SoA3GF192 :=
  Additive.encodeBuffer k UInt64.ofNat a

open Additive in
theorem soa3EncodeRsMonomialFast_get (k : Nat) (a : SoA3GF192) (len : soa3Size a = 2^k)
    (i : Nat) (hi : i < 2^(k+1)) :
    soa3Get (soa3EncodeRsMonomialFast k a) i = horner C (rsPoint i) (rsCoefficients a) :=
  encodeBuffer_get k UInt64.ofNat (fun u _ v _ => UInt64.ofNat_xor u v) a _
    (by simp only [rsCoefficients, List.length_map, List.length_range, len]) len (reads_coefficients a) i hi

open Additive in
/-- Observational equivalence includes all three lane lengths and every
symbol. Merkle leaves computed by the two encoders are identical. -/
theorem soa3EncodeRsMonomialFast_eq (k : Nat) (a : SoA3GF192) (len : soa3Size a = 2^k) :
    soa3EncodeRsMonomialFast k a = soa3EncodeRsMonomial a := by
  have h : 2 * soa3Size a = 2^(k+1) := by rw [len, Nat.pow_succ, Nat.mul_comm]
  have fast : ∃ f, soa3EncodeRsMonomialFast k a = tabulate (2^(k+1)) f := by
    cases k <;> simp only [soa3EncodeRsMonomialFast, encodeBuffer, transform, Nat.add_comm 1] <;>
      exact ⟨_,rfl⟩
  have slow : ∃ f, soa3EncodeRsMonomial a = tabulate (2^(k+1)) f := by
    rw [← h]
    exact ⟨fun i => rsEval (rsCoefficients a) (UInt64.ofNat i),rfl⟩
  rw [← tabulate_unique _ _ fast, ← tabulate_unique _ _ slow]
  apply tabulate_congr
  intro i hi
  rw [soa3EncodeRsMonomialFast_get k a len i hi, soa3EncodeRsMonomial_get _ _ (by omega)]

/-- The Taylor-split encoder has the same interpolation guarantee on
every representable rate-half binary domain. -/
theorem rsAgreement_fast (k : Nat) (a b : SoA3GF192) (indices : List Nat)
    (ha : soa3Size a = 2^k) (hb : soa3Size b = 2^k)
    (domain : k + 1 ≤ 64) (count : indices.length = 2^k) (distinct : indices.Nodup)
    (range : ∀ i ∈ indices, i < 2^(k+1))
    (eq : ∀ i ∈ indices, soa3Get (soa3EncodeRsMonomialFast k a) i =
      soa3Get (soa3EncodeRsMonomialFast k b) i) :
    rsCoefficients a = rsCoefficients b := by
  have length : 2 * indices.length = 2^(k+1) := by rw [count, Nat.pow_succ, Nat.mul_comm]
  refine rsAgreement_full a b indices (ha.trans count.symm) (hb.trans count.symm) ?_ distinct ?_ ?_
  · rw [length]
    exact Nat.pow_le_pow_right (by decide) domain
  · rw [length]
    exact range
  · rw [soa3EncodeRsMonomialFast_eq k a ha, soa3EncodeRsMonomialFast_eq k b hb] at eq
    exact eq

/-! ## One polynomial at many points -/

/-- The index `j` with `x = rsPoint j`, for points of that form. -/
@[inline, expose] def rsIndex? (x : GF192Word) : Option Nat :=
  if x.w1 = 0 ∧ x.w2 = 0 then some x.w0.toNat else none

theorem rsPoint_rsIndex? {x : GF192Word} {j : Nat} (h : rsIndex? x = some j) :
    rsPoint j = x := by
  unfold rsIndex? at h
  split at h
  · next hw =>
    cases h
    obtain ⟨w0, w1, w2⟩ := x
    obtain ⟨h1, h2⟩ := hw
    dsimp only at h1 h2
    subst h1 h2
    simp only [rsPoint, UInt64.ofNat_toNat]
  · cases h

private theorem horner_append_zeros {R : Type} (C : Aurora.Prelude.CommRingModel R) (x : R)
    (p : List R) (n : Nat) : horner C x (p ++ List.replicate n C.zero) = horner C x p := by
  have zeros : ∀ n, horner C x (List.replicate n C.zero) = C.zero := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ]
      show C.add C.zero (C.mul x (horner C x (List.replicate n C.zero))) = C.zero
      rw [ih, C.mul_zero, C.add_zero]
  induction p with
  | nil => exact zeros n
  | cons a p ih =>
    rw [List.cons_append]
    show C.add a (C.mul x (horner C x (p ++ List.replicate n C.zero))) =
      C.add a (C.mul x (horner C x p))
    rw [ih]

/-- Evaluations of `p` at `rsPoint j` for all `j < 2^(e+1)`, from one additive
FFT of `p` padded with zeros to `2^e` coefficients. -/
@[expose] def rsTable (e : Nat) (p : List GF192Word) : SoA3GF192 :=
  soa3EncodeRsMonomialFast e
    (soa3OfWords (p.toArray ++ Array.replicate (2^e - p.length) gf192Zero))

theorem rsTable_get (e : Nat) (p : List GF192Word) (len : p.length ≤ 2^e) (j : Nat)
    (hj : j < 2^(e+1)) : soa3Get (rsTable e p) j = horner gf192RingModel (rsPoint j) p := by
  have size : soa3Size (soa3OfWords
      (p.toArray ++ Array.replicate (2^e - p.length) gf192Zero)) = 2^e := by
    rw [soa3OfWords_size, Array.size_append, List.size_toArray, Array.size_replicate]
    omega
  rw [rsTable, soa3EncodeRsMonomialFast_get e _ size j hj, rsCoefficients_soa3OfWords,
    Array.toList_append, List.toList_toArray, Array.toList_replicate]
  exact horner_append_zeros gf192RingModel _ p _

/-- `horner gf192RingModel x p`, read from `tab` when `x = rsPoint j` with
`j < 2^(e+1)`. Callers build `tab := rsTable e p` once and share it across
points: this takes the table as an argument so that it is never rebuilt. -/
@[expose] def rsEvalAt (e : Nat) (tab : SoA3GF192) (p : List GF192Word) (x : GF192Word) :
    GF192Word :=
  match rsIndex? x with
  | some j => if j < 2^(e+1) then soa3Get tab j else horner gf192RingModel x p
  | none => horner gf192RingModel x p

theorem rsEvalAt_eq (e : Nat) (p : List GF192Word) (len : p.length ≤ 2^e) (x : GF192Word) :
    rsEvalAt e (rsTable e p) p x = horner gf192RingModel x p := by
  unfold rsEvalAt
  split
  · next j hj =>
    split
    · next lt => rw [rsTable_get e p len j lt, rsPoint_rsIndex? hj]
    · rfl
  · rfl

/-- `⌈log₂ n⌉`, with `0` for `n ≤ 1`. -/
@[expose] def ceilLog2 (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- A table for evaluating a polynomial of length `len` at the points `xs`: wide
enough for every `rsPoint`-form index among them, and used only when its FFT is
cheaper than Horner at those points and not much wider than `xs` itself. -/
@[expose] def rsTablePlan (len : Nat) (xs : List GF192Word) : Option Nat :=
  let (hits, top) := xs.foldl (fun (acc : Nat × Nat) x => match rsIndex? x with
    | some j => (acc.1 + 1, max acc.2 (j + 1))
    | none => acc) (0, 0)
  let e := ceilLog2 (max len ((top + 1) / 2))
  if 2^(e+1) * (e + 1) ≤ hits * len ∧ 2^e ≤ 2 * (xs.length + len) then some e else none

end Aurora.Exec.FieldsSoA

end
