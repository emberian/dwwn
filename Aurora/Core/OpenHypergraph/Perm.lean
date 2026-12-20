module
public import Aurora.Core.OpenHypergraph.Adjoint

/-! # Gather readback on the graded optic spine

One edge routes input wires to a disjoint output interval. The gather may
repeat a source, so this also covers layouts with broadcast. Both primal
rows and tangent shears read the same input at every output index.
-/

public section
namespace Aurora.Core.OpenHypergraph
open Aurora.Prelude Aurora.Core.Syntax

variable {Sig : AlgSig}

/-- The first `n` wires supply the table. Output `n+i` reads entry `g[i]`. -/
@[expose] def permNet (r : Sig.Regime) (n : Nat) (g : Array Nat) : HNet Sig :=
  let src := List.range n
  let dst := (List.range g.size).map (n + ·)
  ⟨List.replicate (n + g.size) ⟨.alg r, .omega, .hid⟩,
   [⟨.mbpPerm r n g, src, dst⟩], src, [], dst⟩

private theorem perm_rows (r : Sig.Regime) (n : Nat) (g : Array Nat)
    (hg : ∀ i ∈ g, i < n) :
    rows (Sig := Sig) ⟨.mbpPerm r n g, List.range n, (List.range g.size).map (n + ·)⟩ =
      some ((List.range g.size).map fun i =>
        (n + i, [Monomial.lin r (Sig.ring r).one (g.getD i 0)])) := by
  have h : g.all (· < n) = true :=
    Array.all_eq_true_iff_forall_mem.mpr fun i hi => decide_eq_true (hg i hi)
  simp only [rows, emitRows, List.size_toArray, List.length_range, List.length_map,
    beq_self_eq_true, h, Bool.and_true, ↓reduceIte, Option.some.injEq]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  have lt : i < g.size := by simpa using hi'
  have bound := hg g[i] (Array.getElem_mem lt)
  simp [List.getElem_zipIdx, Array.getD_eq_getD_getElem?, lt, bound]

/-- Each step writes a fresh output, preserving the source interval and
the suffix still to be filled. This invariant covers both evaluation modes. -/
private theorem gather_writes {R : Type} (C : CommRingModel R) (n : Nat) (g : Array Nat)
    (f : Nat → R) (write : (Nat → R) → Nat → Nat → R)
    (hw : ∀ (i : Nat) (hi : i < g.size) (u : Nat → R),
      (∀ j, j < n → u j = f j) → u (n+i) = C.zero →
      ∀ w, write u i w = if w = n+i then f g[i] else u w)
    (i : Fin g.size) :
    (List.range g.size).foldl write (scatter C (List.range n) ((List.range n).map f))
      (n + i.val) = f g[i] := by
  let s := scatter C (List.range n) ((List.range n).map f)
  have go : ∀ m, m ≤ g.size →
      let u := (List.range m).foldl write s
      (∀ j, j < n → u j = f j) ∧
      (∀ j, m ≤ j → u (n+j) = C.zero) ∧
      (∀ j : Fin g.size, j.val < m → u (n+j.val) = f g[j]) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun j hj => scatter_nodup C _ f j List.nodup_range (List.mem_range.mpr hj),
        fun j _ => scatter_outside C _ _ _ (by simp), fun j hj => False.elim (Nat.not_lt_zero _ hj)⟩
    | succ m ih =>
      intro hm
      obtain ⟨src, fresh, done⟩ := ih (Nat.le_of_succ_le hm)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have step := hw m hm _ src (fresh m (Nat.le_refl _))
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        rw [step, ite_eq_right (by omega), src j hj]
      · intro j hj
        rw [step, ite_eq_right (by omega), fresh j (by omega)]
      · intro j hj
        rw [step]
        by_cases eq : j.val = m
        · subst m
          rw [ite_eq_left rfl]
          rfl
        · rw [ite_eq_right (by omega), done j (by omega)]
  exact (go _ (Nat.le_refl _)).2.2 i i.isLt

theorem evalRegime_permNet (r : Sig.Regime) (n : Nat) (g : Array Nat)
    (x : List (Sig.Carrier r)) (hx : x.length = n) (hg : ∀ i ∈ g, i < n) :
    ∃ v, evalRegime r (permNet (Sig := Sig) r n g) x = some v ∧
      ∀ i : Fin g.size, v (n + i.val) = x[g[i]]?.getD (Sig.ring r).zero := by
  let C := Sig.ring r
  let f := fun j : Nat => x[j]?.getD C.zero
  have recov : x = (List.range n).map f := by
    apply List.ext_getElem (by simp [hx])
    intro i hi _
    simp [f, hi]
  simp only [evalRegime, permNet, List.length_range, hx, ↓reduceIte, List.foldlM_cons,
    step, perm_rows r n g hg, pure, List.foldlM_nil]
  refine ⟨_, rfl, ?_⟩
  intro i
  conv => lhs; rw [recov]
  rw [List.foldl_map]
  apply gather_writes C n g f _ _ i
  intro j hj u _ _ w
  have bound := hg g[j] (Array.getElem_mem hj)
  simp [Monomial.value, Array.getD_eq_getD_getElem?, hj, (Sig.ring r).one_mul,
    (Sig.ring r).add_zero, scatter_nodup _ _ f _ List.nodup_range (List.mem_range.mpr bound)]

theorem jvpRegime_permNet (r : Sig.Regime) (n : Nat) (g : Array Nat)
    (v dx : RegimeAssign Sig r) (hg : ∀ i ∈ g, i < n) (i : Fin g.size) :
    jvpRegime r (permNet (Sig := Sig) r n g) v dx (n + i.val) = dx g[i] := by
  simp only [jvpRegime, slopes, permNet, List.flatMap_singleton, perm_rows r n g hg,
    Option.getD_some, List.flatMap_map, differential,
    ← List.map_eq_flatMap, List.foldl_map]
  apply gather_writes (Sig.ring r) n g dx _ _ i
  intro j hj u src fresh w
  have bound := hg g[j] (Array.getElem_mem hj)
  simp [shear, Slope.atPoint, Array.getD_eq_getD_getElem?, hj, (Sig.ring r).one_mul,
    src _ bound]
  split
  · subst w
    rw [fresh, (Sig.ring r).zero_add]
  · rfl

end Aurora.Core.OpenHypergraph
end
