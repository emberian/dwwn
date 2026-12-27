module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Proof.VirtualReduction
public import Aurora.Proof.ProvableCircuit.Cubic
public import Aurora.Exec.CircuitField

/-!
# Batching Spartan terminal evaluations through a shared router

The three evaluations are fixed before the batching coin. A single routed
claim suffices since the three source mixtures use the same matrix.
-/
set_option autoImplicit false
public section

namespace Aurora.Proof.VirtualSpartanMosaic.Spartan

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Proof.MBP Aurora.Proof.JaggedRound
open Aurora.Proof.MosaicHolography
open Aurora.Proof.JaggedLayout (cubeSum1 mul_cubeSum1)
open Aurora.Proof.ProvableCircuit (Words)
open Aurora.Exec.Circuit384 (gf192_cancel)

local notation "W" => GF192Word
local notation "F" => gf192RingModel

variable {L : MosaicSubcubeLayout} {n : Nat}

/-- Nested scaling gives the source coefficients 1, η, η². A zero
challenge elides the zero terms, including their Mosaic weights. -/
@[expose] def scaleSources (eta : W) (xs : List (Source W L n)) : List (Source W L n) :=
  if eta = gf192RingModel.zero then [] else xs.map fun x => {x with coeff := gf192RingModel.mul eta x.coeff}

@[expose] def combine (a b c : VirtualDerivedSegment W L n) (eta : W) :
    VirtualDerivedSegment W L n :=
  ⟨a.vk, a.valid, a.sources ++ scaleSources eta (b.sources ++ scaleSources eta c.sources)⟩

@[expose] def mix (h : Words W) (eta : W) : W :=
  gf192RingModel.add h.1 (gf192RingModel.mul eta (gf192RingModel.add h.2.1 (gf192RingModel.mul eta h.2.2)))

@[expose] def evalTriple (a b c : VirtualDerivedSegment W L n) (tables : Tables W)
    (M : Matrix W n) (alpha : Fin n → W) : Words W :=
  (mle F (derived F a tables M) alpha, mle F (derived F b tables M) alpha,
    mle F (derived F c tables M) alpha)

theorem combine_zero (a b c : VirtualDerivedSegment W L n) :
    combine a b c gf192Zero = a := by
  change combine a b c gf192RingModel.zero = a
  simp only [combine, scaleSources, ↓reduceIte, List.append_nil]

private theorem mix_append (tables : Tables W) (xs ys : List (Source W L n)) (y : Fin n → Bool) :
    mixInputs F tables (xs ++ ys) y = gf192RingModel.add (mixInputs F tables xs y) (mixInputs F tables ys y) := by
  induction xs with
  | nil => rw [List.nil_append, mixInputs, gf192RingModel.zero_add]
  | cons x xs ih => rw [List.cons_append, mixInputs, ih, mixInputs, gf192RingModel.add_assoc]

private theorem mix_scale (tables : Tables W) (eta : W) (xs : List (Source W L n))
    (y : Fin n → Bool) :
    mixInputs F tables (scaleSources eta xs) y = gf192RingModel.mul eta (mixInputs F tables xs y) := by
  unfold scaleSources
  split
  · rename_i e
    rw [e, mixInputs, gf192RingModel.zero_mul]
  · induction xs with
    | nil => rw [List.map_nil, mixInputs, gf192RingModel.mul_zero]
    | cons x xs ih =>
      rw [List.map_cons, mixInputs, ih, mixInputs, gf192RingModel.left_distrib]
      exact congrArg (fun z => gf192RingModel.add z _) (gf192RingModel.mul_assoc _ _ _)

private theorem append_scaled (tables : Tables W) (g : Table W n)
    (xs ys : List (Source W L n)) (eta : W) :
    productSum F (mixInputs F tables (xs ++ scaleSources eta ys)) g =
      gf192RingModel.add (productSum F (mixInputs F tables xs) g)
        (gf192RingModel.mul eta (productSum F (mixInputs F tables ys) g)) := by
  unfold productSum
  rw [mul_cubeSum1, ← cube_add]
  refine congrArg (cubeSum1 F) ?_
  funext y
  rw [mix_append, mix_scale, gf192RingModel.right_distrib, gf192RingModel.mul_assoc]

theorem mle_combine (a b c : VirtualDerivedSegment W L n) (tables : Tables W)
    (M : Matrix W n) (alpha : Fin n → W) (eta : W) :
    mle F (derived F (combine a b c eta) tables M) alpha =
      mix (evalTriple a b c tables M alpha) eta := by
  simp only [evalTriple, mix, virtual_mle, mixture, combine, append_scaled]

private theorem mix_degree (h : Words W) : DegreeAtMost F 2 (mix h) := by
  refine ⟨h.1, fun x => gf192RingModel.add h.2.1 (gf192RingModel.mul x h.2.2),
    ⟨h.2.1, fun _ => h.2.2, fun _ _ => rfl, ?_⟩, ?_⟩
  · intro x
    rw [gf192RingModel.mul_comm]
  · intro x
    rw [mix, gf192RingModel.mul_comm x]

private theorem cancel_left {a b c : W} (h : gf192RingModel.add a b = gf192RingModel.add a c) : b = c := by
  have e := congrArg (gf192RingModel.add (gf192RingModel.neg a)) h
  rwa [← gf192RingModel.add_assoc, ← gf192RingModel.add_assoc, gf192RingModel.add_left_neg, gf192RingModel.zero_add, gf192RingModel.zero_add] at e

/-- Equality as functions determines all coefficients over GF(2^192).
For the linear tails it suffices to compare at two distinct nonzero inputs. -/
theorem mix_injective (h v : Words W) (eq : mix h = mix v) : h = v := by
  have head := congrFun eq gf192RingModel.zero
  simp only [mix, gf192RingModel.zero_mul, gf192RingModel.add_zero] at head
  let tail := fun (z : Words W) (x : W) => gf192RingModel.add z.2.1 (gf192RingModel.mul z.2.2 x)
  have deg (z : Words W) : DegreeAtMost F 1 (tail z) :=
    ⟨z.2.1, fun _ => z.2.2, fun _ _ => rfl, fun _ => rfl⟩
  have same (x : W) (nz : x ≠ gf192RingModel.zero) : tail h x = tail v x := by
    have line := congrFun eq x
    rw [mix, mix, head, gf192RingModel.mul_comm x h.2.2, gf192RingModel.mul_comm x v.2.2,
      gf192RingModel.mul_comm x (tail h x), gf192RingModel.mul_comm x (tail v x)] at line
    exact gf192_cancel _ _ _ nz (cancel_left line)
  have tails : tail h = tail v := by
    apply Classical.byContradiction
    intro ne
    have bound := agreement_le F gf192_cancel (deg h) (deg v) ne
      [gf192One,⟨2,0,0⟩] (by
        refine List.nodup_cons.mpr ⟨?_, by simp⟩
        intro mem
        have e : (1 : UInt64) = 2 := congrArg GF192Word.w0 (List.mem_singleton.mp mem)
        exact absurd e (by decide)) (by
        intro x hx
        apply same
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact gf192_ne_zero_of_w0 (by decide))
    exact absurd bound (by decide)
  have mid := congrFun tails gf192RingModel.zero
  have last := congrFun tails gf192RingModel.one
  simp only [tail, gf192RingModel.mul_zero, gf192RingModel.add_zero] at mid
  simp only [tail, gf192RingModel.mul_one, mid] at last
  exact Prod.ext head (Prod.ext mid (cancel_left last))

/-- Two unequal triples can agree after batching at at most two distinct challenges. -/
theorem mix_bound (h v : Words W) (ne : h ≠ v) (pool : List W) (nd : pool.Nodup) :
    (pool.filter fun eta => decide (mix h eta = mix v eta)).length ≤ 2 :=
  agreement_le F gf192_cancel (mix_degree h) (mix_degree v)
    (fun eq => ne (mix_injective h v eq)) _ (nd.filter _)
    (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)

private theorem eq_zero (d : Nat) :
    evalPointEqFast F (fun _ : Fin d => gf192RingModel.zero) (fun _ => gf192RingModel.zero) =
      gf192RingModel.one := by
  have eq : eqCoordFactor F gf192RingModel.zero gf192RingModel.zero = gf192RingModel.one := by
    simp only [eqCoordFactor, CommRingModel.eq1, gf192RingModel.neg_zero, gf192RingModel.add_zero, gf192RingModel.one_mul, gf192RingModel.zero_mul]
  have go (m i : Nat) :
      evalPointEqLoop F d (fun _ => gf192RingModel.zero) (fun _ => gf192RingModel.zero) m i gf192RingModel.one = gf192RingModel.one := by
    induction m generalizing i with
    | zero => rfl
    | succ m ih =>
      rw [evalPointEqLoop]
      split
      · rw [eq, gf192RingModel.one_mul, ih]
      · rfl
  exact go d 0

/-- For the all-zero challenge tape, the source at the origin and the
singleton structure claim both have weight one, independently of γ. -/
theorem combine_zero_weights (a b c : VirtualDerivedSegment W L n) (src : Source W L n)
    (single : a.sources = [src]) (coeff : src.coeff = gf192One)
    (suffix : L.segments[src.i.val].suffix = Array.replicate (L.ambientVars - n) false)
    (gamma : W) :
    let d := combine a b c gf192Zero
    let q := fun _ : Fin n => gf192Zero
    mosaicBatchEqFast F L (lifted F d q) (fun _ => gf192Zero) ≠ gf192Zero ∧
      holoBatchEqFast F d.vk [(gf192One, ⟨d.vk, q, q, gamma⟩)] (fun _ => gf192Zero) ≠ gf192Zero := by
  intro d q
  have one : gf192RingModel.one ≠ gf192RingModel.zero := gf192_ne_zero_of_w0 (x := gf192One) (by decide)
  have lift : liftMosaicEvalPoint F L.ambientVars L.segments[src.i.val] (Array.ofFn q) =
      fun _ => gf192RingModel.zero := by
    funext i
    simp only [liftMosaicEvalPoint, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
      Array.size_ofFn, q, suffix, Array.getElem?_replicate]
    split
    · rfl
    · split <;> rfl
  have pack : packPairVec q q = fun _ => gf192RingModel.zero := by
    funext i
    rw [packPairVec]
    split <;> rfl
  have vk : hash256EqB a.vk a.vk = true := (hash256EqB_eq_true_iff _ _).mpr rfl
  simp only [d, combine_zero, lifted, single, List.map_cons, List.map_nil, mosaicBatchEqFast,
    coeff, Array.getElem?_eq_getElem src.i.isLt, lift, holoBatchEqFast, vk, ↓reduceIte, pack,
    show gf192Zero = gf192RingModel.zero from rfl, show gf192One = gf192RingModel.one from rfl, eq_zero, gf192RingModel.one_mul,
    gf192RingModel.add_zero]
  exact ⟨one, one⟩

end Aurora.Proof.VirtualSpartanMosaic.Spartan
end
