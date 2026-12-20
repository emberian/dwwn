module

public import Aurora.Exec.WhirOracle384
import all Aurora.Prelude.ArrayInduction

/-!
# Inverting a shifted WHIR coset

Any aligned block of 2^n consecutive rows of a single degree-below-2^n
column determines its Boolean table. At a pair of sibling positions the
first coordinates differ by one. The remaining coordinates coincide.
Undo the additive butterfly, then recurse on the even and odd subtables.
The prepared twiddles are shared across all subproblems at a given depth.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section

namespace Aurora.Exec.Scaled384

open Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (Tab W mle mix Prepared)
open Aurora.Exec.Scaled.Lch (coordinate pointFrom prepare twiddle)

namespace Inverse

/-- A butterfly inversion returns the constant and the linear coefficient.
Undo the Boolean-to-affine basis conversion before the next layer. -/
@[inline, expose] def unmix (w : UInt64) (x y : W) : W × W :=
  let p := lchButterflyInv w x y
  (p.1, gf192AddExec p.1 p.2)

private theorem scale_eq (w : UInt64) (x : W) :
    gf192ScaleGF64Exec w x = gf192MulExec ⟨w,0,0⟩ x := by
  apply gf192_eq_of_toSyntax
  rw [gf192ScaleGF64Exec_eq_syntax, gf192MulExec_eq_syntax]
  rfl

theorem unmix_mix (w : UInt64) (a b : W) :
    unmix w (mix ⟨w,0,0⟩ a b) (mix (gf192AddExec ⟨w,0,0⟩ gf192One) a b) = (a,b) := by
  let C := gf192RingModel
  let d := gf192AddExec a b
  have fw : (mix ⟨w,0,0⟩ a b, mix (gf192AddExec ⟨w,0,0⟩ gf192One) a b) =
      lchButterflyFwd w a d := by
    rw [lchButterflyFwd, scale_eq]
    apply Prod.ext
    · rfl
    · change C.add a (C.mul (C.add ⟨w,0,0⟩ C.one) d) =
        C.add (C.add a (C.mul ⟨w,0,0⟩ d)) d
      rw [C.right_distrib, C.one_mul, C.add_assoc]
  have inv := congrArg (fun p => lchButterflyInv w p.1 p.2) fw
  have pair := inv.trans (lchButterflyInv_fwd w a d)
  dsimp only at pair
  rw [unmix, pair]
  change (a, C.add a (C.add a b)) = (a,b)
  have z : C.add a a = C.zero := C.add_left_neg a
  rw [← C.add_assoc, z, C.zero_add]

/-- Convert a global coset offset into one table of twiddles per layer.
Each half-transform consumes the same remaining suffix of this schedule. -/
@[expose] def plan (logN block : Nat) : Nat → Nat → List (Nat → UInt64)
  | 0, _ => []
  | n+1, j =>
    let w := prepare (2^n) fun p => twiddle logN j (p + 2^n * block)
    w.read :: plan logN block n (j+1)

/-- Force an array at each inverse layer. A bare function at this
boundary allows eta expansion to repeat an entire recursive inversion on
every read of its child. -/
@[expose] def buffer {α : Type} (n : Nat) (f : Nat → α) :=
  Array.ofFn fun j : Fin n => f j.val

theorem read_buffer {α : Type} (n : Nat) (f : Nat → α) (i : Nat) (d : α) (hi : i < n) :
    (buffer n f).getD i d = f i := by
  have h : i < (buffer n f).size := by rw [buffer, Array.size_ofFn]; exact hi
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some]
  exact Aurora.Prelude.arrayGetOfFn h

@[expose] def splitPairs (n : Nat) (ws : Nat → UInt64) (ys : Tab) : Array (W × W) :=
  buffer (2^n) fun p => unmix (ws p) (ys (2*p)) (ys (2*p+1))

/-- Materialize each pair once and retain both half transforms as
arrays. Their total length at every level is the original block size. -/
@[expose] def recoverArray : Nat → List (Nat → UInt64) → Tab → Array W
  | 0, _, ys => #[ys 0]
  | n+1, ws, ys =>
    let pairs := splitPairs n (ws.headD (fun _ => 0)) ys
    let a := recoverArray n ws.tail (fun p => (pairs.getD p default).1)
    let b := recoverArray n ws.tail (fun p => (pairs.getD p default).2)
    buffer (2^(n+1)) fun i =>
      if i % 2 = 0 then a.getD (i/2) gf192Zero else b.getD (i/2) gf192Zero

@[expose] def recover (n : Nat) (ws : List (Nat → UInt64)) (ys : Tab) : Prepared W :=
  let values := recoverArray n ws ys
  ⟨fun i => values.getD i gf192Zero⟩

private theorem prepared {α : Type} (n : Nat) (f : Nat → α) (i : Nat) :
    (prepare n f).read i = f i := by
  unfold prepare
  dsimp only
  split
  · rw [Aurora.Prelude.arrayGetOfFn]
  · rfl

private theorem paired (logN n j p : Nat) (f : Tab) :
    unmix (twiddle logN j p)
      (mle (pointFrom logN (n+1) j (2*p)) f)
      (mle (pointFrom logN (n+1) j (2*p+1)) f) =
    (mle (pointFrom logN n (j+1) p) (fun i => f (2*i)),
     mle (pointFrom logN n (j+1) p) (fun i => f (2*i+1))) := by
  have positive : 0 < 2 := by decide
  simp only [pointFrom, Nat.mul_div_cancel_left _ positive, Nat.mul_add_div positive,
    show 1 / 2 = 0 from rfl, Nat.add_zero, coordinate, Nat.mul_mod_right, Nat.mul_add_mod,
    show 1 % 2 ≠ 0 by decide, ↓reduceIte, mle]
  exact unmix_mix _ _ _

private theorem children_fit (n p : Nat) (h : p < 2^n) :
    2*p < 2^(n+1) ∧ 2*p+1 < 2^(n+1) := by
  rw [Nat.pow_succ']
  have e : 2*p+1 < 2 * 2^n := by
    apply Nat.lt_of_succ_le
    rw [show (2*p+1).succ = 2 * (p+1) from (Nat.mul_succ 2 p).symm]
    exact Nat.mul_le_mul_left _ h
  exact ⟨Nat.lt_of_succ_lt e,e⟩

theorem recover_exact (logN block n j : Nat) (ys f : Tab)
    (agree : ∀ k < 2^n, ys k = mle (pointFrom logN n j (k + 2^n * block)) f)
    (i : Nat) (hi : i < 2^n) :
    (recover n (plan logN block n j) ys).read i = f i := by
  induction n generalizing j ys f i with
  | zero =>
    have e := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    exact agree 0 (by decide)
  | succ n ih =>
    let w := prepare (2^n) fun p => twiddle logN j (p + 2^n * block)
    let pairs := splitPairs n w.read ys
    have split (p : Nat) (hp : p < 2^n) :
        pairs.getD p default =
          (mle (pointFrom logN n (j+1) (p + 2^n * block)) (fun k => f (2*k)),
           mle (pointFrom logN n (j+1) (p + 2^n * block)) (fun k => f (2*k+1))) := by
      obtain ⟨he,ho⟩ := children_fit n p hp
      dsimp only [pairs, splitPairs, w]
      rw [read_buffer _ _ _ _ hp]
      rw [prepared, agree _ he, agree _ ho, Nat.pow_succ', Nat.mul_assoc,
        Nat.add_right_comm (2*p) 1, ← Nat.mul_add]
      exact paired logN n j (p + 2^n * block) f
    have half : i/2 < 2^n := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by rw [Nat.pow_succ] at hi; exact hi)
    simp only [plan, recover, recoverArray, List.headD_cons, List.tail_cons]
    rw [read_buffer _ _ _ _ hi]
    rcases Nat.mod_two_eq_zero_or_one i with e | e
    · rw [ite_eq_left e]
      have h := ih (j+1) (fun p => (pairs.getD p default).1) (fun k => f (2*k))
        (fun p hp => congrArg Prod.fst (split p hp)) (i/2) half
      have hi' := Nat.div_add_mod i 2
      rw [e, Nat.add_zero] at hi'
      exact h.trans (congrArg f hi')
    · rw [ite_eq_right (show ¬i % 2 = 0 by rw [e]; decide)]
      have h := ih (j+1) (fun p => (pairs.getD p default).2) (fun k => f (2*k+1))
        (fun p hp => congrArg Prod.snd (split p hp)) (i/2) half
      have hi' := Nat.div_add_mod i 2
      rw [e] at hi'
      exact h.trans (congrArg f hi')

end Inverse

/-- The high half begins at 2^(n+rate), or 2^rate whole blocks. Input
indices are relative to that half, while the twiddles use absolute indices. -/
@[expose] def inverseCosetBuffer (n rate block : Nat) (ys : Tab) : Prepared W :=
  let ws := Inverse.plan (n+(rate+1)) (block + 2^rate) n 0
  Inverse.recover n ws (fun k => ys (k + 2^n * block))

@[expose] def inverseCoset (n rate block : Nat) (ys : Tab) : Tab :=
  (inverseCosetBuffer n rate block ys).read

/-- Interpolation reads just one aligned block, irrespective of the other
blocks' contents. No assumption on off-block queries is required. -/
theorem inverseCoset_of_agreement (n rate block : Nat) (ys f : Tab)
    (agree : ∀ j < 2^n, ys (j + 2^n*block) = mle (cosetPoint n rate (j + 2^n*block)) f)
    (i : Nat) (hi : i < 2^n) :
    inverseCoset n rate block ys i = f i := by
  apply Inverse.recover_exact _ _ _ _ _ _ _ i hi
  intro j hj
  rw [agree j hj, cosetPoint, Scaled.codePoint]
  dsimp only [cosetIndex]
  rw [Nat.pow_add 2 n rate,
      Nat.mul_add, Nat.add_assoc]

theorem inverseCoset_exact (n rate block : Nat) (f : Tab) (i : Nat) (hi : i < 2^n) :
    inverseCoset n rate block (fun j => mle (cosetPoint n rate j) f) i = f i :=
  inverseCoset_of_agreement _ _ _ _ _ (fun _ _ => rfl) _ hi

end Aurora.Exec.Scaled384
end

