module
public import Aurora.Rewrite.HypergraphRule
import Aurora.Rewrite.CutProduct
import all Aurora.Core.OpenHypergraph.Net

/-! # Bilinear convolution as a graded hypergraph rewrite

Rows of the schoolbook outer product are summed along antidiagonals. The
replacement shares each diagonal product via explicit copy edges. Each
unordered pair then costs one multiplication. These are unreduced polynomial
coefficients, so the same rules apply before any choice of modulus.
-/

set_option backward.match.sparseCases false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
public section
namespace Aurora.Rewrite
open Aurora.Prelude Aurora.Core Aurora.Core.Syntax Aurora.Core.OpenHypergraph
variable {Sig : AlgSig}

namespace Karatsuba

@[expose] def school2 (s : Sig.Regime) : HNet Sig :=
  ⟨List.replicate 9 ⟨.alg s, .omega, .pub⟩,
   [⟨.outer s 2 2, [0,1,2,3], [4,7,8,6]⟩, ⟨.add s, [7,8], [5]⟩],
   [0,1,2,3], [], [4,5,6]⟩

@[expose] def fast2 (s : Sig.Regime) : HNet Sig :=
  ⟨List.replicate 25 ⟨.alg s, .omega, .pub⟩,
   [⟨.copy s 2, [0], [7,8]⟩, ⟨.copy s 2, [1], [9,10]⟩,
    ⟨.copy s 2, [2], [11,12]⟩, ⟨.copy s 2, [3], [13,14]⟩,
    ⟨.mul s, [7,11], [15]⟩, ⟨.mul s, [9,13], [16]⟩,
    ⟨.copy s 2, [15], [4,17]⟩, ⟨.copy s 2, [16], [6,18]⟩,
    ⟨.add s, [8,10], [19]⟩, ⟨.add s, [12,14], [20]⟩,
    ⟨.mul s, [19,20], [21]⟩, ⟨.neg s, [17], [22]⟩, ⟨.neg s, [18], [23]⟩,
    ⟨.add s, [21,22], [24]⟩, ⟨.add s, [24,23], [5]⟩],
   [0,1,2,3], [], [4,5,6]⟩

@[expose] def school3 (s : Sig.Regime) : HNet Sig :=
  ⟨List.replicate 19 ⟨.alg s, .omega, .pub⟩,
   [⟨.outer s 3 3, [0,1,2,3,4,5], [6,11,12,13,14,15,16,17,10]⟩,
    ⟨.add s, [11,13], [7]⟩, ⟨.add s, [12,16], [18]⟩,
    ⟨.add s, [18,14], [8]⟩, ⟨.add s, [15,17], [9]⟩],
   [0,1,2,3,4,5], [], [6,7,8,9,10]⟩

@[expose] def fast3 (s : Sig.Regime) : HNet Sig :=
  ⟨List.replicate 58 ⟨.alg s, .omega, .pub⟩,
   [⟨.copy s 3, [0], [11,12,13]⟩, ⟨.copy s 3, [1], [14,15,16]⟩,
    ⟨.copy s 3, [2], [17,18,19]⟩, ⟨.copy s 3, [3], [20,21,22]⟩,
    ⟨.copy s 3, [4], [23,24,25]⟩, ⟨.copy s 3, [5], [26,27,28]⟩,
    ⟨.mul s, [11,20], [29]⟩, ⟨.mul s, [14,23], [30]⟩, ⟨.mul s, [17,26], [31]⟩,
    ⟨.copy s 3, [29], [6,32,33]⟩, ⟨.copy s 3, [30], [34,35,36]⟩,
    ⟨.copy s 3, [31], [10,37,38]⟩,
    ⟨.add s, [12,15], [39]⟩, ⟨.add s, [21,24], [40]⟩, ⟨.mul s, [39,40], [41]⟩,
    ⟨.neg s, [32], [42]⟩, ⟨.neg s, [35], [43]⟩,
    ⟨.add s, [41,42], [44]⟩, ⟨.add s, [44,43], [7]⟩,
    ⟨.add s, [13,18], [45]⟩, ⟨.add s, [22,27], [46]⟩, ⟨.mul s, [45,46], [47]⟩,
    ⟨.neg s, [33], [48]⟩, ⟨.neg s, [37], [49]⟩,
    ⟨.add s, [47,48], [50]⟩, ⟨.add s, [50,49], [51]⟩,
    ⟨.add s, [16,19], [52]⟩, ⟨.add s, [25,28], [53]⟩, ⟨.mul s, [52,53], [54]⟩,
    ⟨.neg s, [36], [55]⟩, ⟨.neg s, [38], [56]⟩,
    ⟨.add s, [54,55], [57]⟩, ⟨.add s, [57,56], [9]⟩, ⟨.add s, [51,34], [8]⟩],
   [0,1,2,3,4,5], [], [6,7,8,9,10]⟩

/- Primal and direction pairs. Keep the unfused additions by zero and the
order of the two product-rule summands so the bridge to the emitted
schedules is definitional, including projection to another regime. -/
private def plus {R : Type} (C : CommRingModel R) (a b : R × R) : R × R :=
  (C.add a.1 (C.add b.1 C.zero), C.add (C.add C.zero (C.mul C.one a.2)) (C.mul C.one b.2))

private def times (s r : Sig.Regime) (a b : Sig.Carrier r × Sig.Carrier r) :=
  let C := Sig.ring r
  (C.add (if s = r then C.mul a.1 b.1 else C.zero) C.zero,
   C.add (C.add C.zero (C.mul (if s = r then b.1 else C.zero) a.2))
     (C.mul (if s = r then a.1 else C.zero) b.2))

private def scale (s r : Sig.Regime) (c : Sig.Carrier s) (a : Sig.Carrier r × Sig.Carrier r) :=
  let C := Sig.ring r
  (C.add (if h : s = r then C.mul (h ▸ c) a.1 else C.zero) C.zero,
   C.add C.zero (C.mul (if h : s = r then h ▸ c else C.zero) a.2))

private def cp (s r : Sig.Regime) := scale (Sig := Sig) s r (Sig.ring s).one

private def diag (s r : Sig.Regime) (a b : Sig.Carrier r × Sig.Carrier r) :=
  cp (Sig := Sig) s r (times (Sig := Sig) s r (cp (Sig := Sig) s r a) (cp (Sig := Sig) s r b))

private def cross (s r : Sig.Regime) (a b c d : Sig.Carrier r × Sig.Carrier r) :=
  plus (Sig.ring r) (times (Sig := Sig) s r a d) (times (Sig := Sig) s r b c)

private def hub (s r : Sig.Regime) (a b c d : Sig.Carrier r × Sig.Carrier r) :=
  let add := plus (Sig.ring r)
  let copy := cp (Sig := Sig) s r
  let neg := scale (Sig := Sig) s r ((Sig.ring s).neg (Sig.ring s).one)
  add (add (times (Sig := Sig) s r (add (copy a) (copy b)) (add (copy c) (copy d)))
         (neg (diag (Sig := Sig) s r a c))) (neg (diag (Sig := Sig) s r b d))

private theorem tangent_cross {R : Type} (C : CommRingModel R) (a b c d x y z w : R) :
    C.add (C.add (C.mul d x) (C.mul a w)) (C.add (C.mul c y) (C.mul b z)) =
    C.add (C.add (C.add (C.mul (C.add c d) (C.add x y)) (C.mul (C.add a b) (C.add z w)))
      (C.neg (C.add (C.mul c x) (C.mul a z)))) (C.neg (C.add (C.mul d y) (C.mul b w))) := by
  rw [C.ringNeg_add_distrib, C.ringNeg_add_distrib]
  conv =>
    rhs
    lhs
    rw [C.add_four_interchange]
  conv =>
    rhs
    rw [C.add_four_interchange, CutDp.karatsuba2Limb_eq, CutDp.karatsuba2Limb_eq]
  rw [C.add_four_interchange, C.add_comm (C.mul d x)]

private theorem diag_eq (s r : Sig.Regime) (a c : Sig.Carrier r × Sig.Carrier r) :
    times (Sig := Sig) s r a c = diag (Sig := Sig) s r a c := by
  by_cases h : s = r
  · subst s
    simp [times, diag, cp, scale, (Sig.ring r).add_zero, (Sig.ring r).one_mul,
      (Sig.ring r).zero_add]
  · simp [times, diag, cp, scale, h, (Sig.ring r).zero_mul, (Sig.ring r).zero_add]

private theorem cross_eq (s r : Sig.Regime) (a b c d : Sig.Carrier r × Sig.Carrier r) :
    cross (Sig := Sig) s r a b c d = hub (Sig := Sig) s r a b c d := by
  by_cases h : s = r
  · subst s
    apply Prod.ext <;>
      simp [cross, hub, diag, times, plus, cp, scale,
        (Sig.ring r).add_zero, (Sig.ring r).zero_add, (Sig.ring r).one_mul,
        (Sig.ring r).ringMul_neg_left]
    · exact (CutDp.karatsuba2Limb_eq (Sig.ring r) a.1 b.1 c.1 d.1).symm
    · exact tangent_cross (Sig.ring r) a.1 b.1 c.1 d.1 a.2 b.2 c.2 d.2
  · simp [cross, hub, diag, times, plus, cp, scale, h, (Sig.ring r).zero_mul,
      (Sig.ring r).one_mul, (Sig.ring r).zero_add]

private def pack {R : Type} (xs : List (R × R)) :=
  some (xs.map Prod.fst, xs.map Prod.snd)

theorem observe_two (s r : Sig.Regime) (v d : RegimeAssign Sig r) :
    observe r (school2 (Sig := Sig) s) v d = observe r (fast2 (Sig := Sig) s) v d := by
  let x := fun i => (v i, d i)
  change pack [times (Sig := Sig) s r (x 0) (x 2), cross (Sig := Sig) s r (x 0) (x 1) (x 2) (x 3),
    times (Sig := Sig) s r (x 1) (x 3)] = _
  rw [cross_eq, diag_eq, diag_eq]
  rfl

theorem observe_three (s r : Sig.Regime) (v d : RegimeAssign Sig r) :
    observe r (school3 (Sig := Sig) s) v d = observe r (fast3 (Sig := Sig) s) v d := by
  let x := fun i => (v i, d i)
  let p := times (Sig := Sig) s r
  let q := cross (Sig := Sig) s r
  change pack [p (x 0) (x 3), q (x 0) (x 1) (x 3) (x 4),
    plus (Sig.ring r) (q (x 0) (x 2) (x 3) (x 5)) (p (x 1) (x 4)),
    q (x 1) (x 2) (x 4) (x 5), p (x 2) (x 5)] = _
  unfold q p
  rw [cross_eq, cross_eq, cross_eq, diag_eq, diag_eq, diag_eq]
  rfl

end Karatsuba
open Karatsuba

@[expose] def karatsuba2Rule (s : Sig.Regime) : SmcRewriteRule Sig :=
  .ofLocal (school2 s) (fast2 s) 2 (by
    simp only [ruleShape, ruleSide, wfGraded, ofHg_toHg, Bool.and_eq_true]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, rfl⟩
    · exact ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩
    · simp only [List.all_eq_true, decide_eq_true_eq]
      intro w hw
      change w ∈ [0,1,2,3,4,5,6] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    · cbv
    · cbv) (observe_two s)

@[expose] def karatsuba3Rule (s : Sig.Regime) : SmcRewriteRule Sig :=
  .ofLocal (school3 s) (fast3 s) 2 (by
    simp only [ruleShape, ruleSide, wfGraded, ofHg_toHg, Bool.and_eq_true]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, rfl⟩
    · exact ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩
    · simp only [List.all_eq_true, decide_eq_true_eq]
      intro w hw
      change w ∈ [0,1,2,3,4,5,6,7,8,9,10] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    · cbv
    · cbv) (observe_three s)

/-- Each scalar multiplication contributes two tape references before deduplication. -/
theorem karatsuba_product_counts (s : Sig.Regime) :
    let count := fun n : HNet Sig => ((netRewriteObj Sig).costOf n).theoryOps
    count (school2 s) = 4 ∧ count (fast2 s) = 3 ∧
    count (school3 s) = 9 ∧ count (fast3 s) = 6 := by
  cbv

end Aurora.Rewrite
end
