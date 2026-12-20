module
public import Aurora.Core.OpenHypergraph.Optic

/-! # Scalar read and write footprints of a graded edge

The footprint is computed from the same monomials as the primal and
cotangent passes. A gather can read fewer wires than its declared arity.
-/
set_option backward.match.sparseCases false
public section
namespace Aurora.Rewrite
open Aurora.Core.Syntax Aurora.Core.OpenHypergraph

variable {Sig : AlgSig} {r : Sig.Regime}

@[expose] def OpticCut.reads : Monomial Sig → List Nat
  | .lit .. => []
  | .route _ w | .lin _ _ w => [w]
  | .bil _ a b => [a,b]

@[expose] def edgeReads (e : HEdge Sig) : List Nat :=
  ((rows e).getD []).flatMap (fun p => p.2.flatMap OpticCut.reads)

@[expose] def edgeWrites (e : HEdge Sig) : List Nat :=
  ((rows e).getD []).map Prod.fst

theorem step_outside {e : HEdge Sig} {v u : RegimeAssign Sig r}
    (h : step r v e = some u) {i : Nat} (out : i ∉ edgeWrites e) :
    u i = v i := by
  unfold step at h
  obtain ⟨rs,hrs,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [edgeWrites, hrs, Option.getD_some] at out
  have aux (f : Nat × List (Monomial Sig) → Sig.Carrier r)
      (ys : List (Nat × List (Monomial Sig))) (hy : i ∉ ys.map Prod.fst)
      (a : RegimeAssign Sig r) :
      (ys.foldl (fun b p j => if j = p.1 then f p else b j) a) i = a i := by
    induction ys generalizing a with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hy
      rw [List.foldl_cons, ih hy.2]
      exact ite_eq_right hy.1
  cases h
  exact aux _ rs out v

private theorem read_value {v v' : RegimeAssign Sig r} (m : Monomial Sig)
    (h : ∀ i ∈ OpticCut.reads m, v i = v' i) : m.value r v = m.value r v' := by
  cases m with
  | lit => rfl
  | route s i => exact h i List.mem_cons_self
  | lin s c i => simp only [Monomial.value, h i List.mem_cons_self]
  | bil s i j =>
    simp only [Monomial.value, h i List.mem_cons_self,
      h j (List.mem_cons_of_mem _ List.mem_cons_self)]

theorem step_agree {e : HEdge Sig} {v v' u : RegimeAssign Sig r}
    (h : step r v e = some u) (reads : ∀ j ∈ edgeReads e, v j = v' j) :
    ∃ u', step r v' e = some u' ∧ ∀ i, v i = v' i ∨ i ∈ edgeWrites e → u i = u' i := by
  unfold step at h ⊢
  obtain ⟨rs,hrs,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [edgeReads, edgeWrites, hrs, Option.getD_some] at reads ⊢
  let C := Sig.ring r
  let value := fun (a : RegimeAssign Sig r) (p : Nat × List (Monomial Sig)) =>
    p.2.foldr (fun m z => C.add (m.value r a) z) C.zero
  have same (p) (hp : p ∈ rs) : value v p = value v' p := by
    have aux (ms : List (Monomial Sig)) (sub : ∀ m ∈ ms, m ∈ p.2) :
        ms.foldr (fun m z => C.add (m.value r v) z) C.zero =
          ms.foldr (fun m z => C.add (m.value r v') z) C.zero := by
      induction ms with
      | nil => rfl
      | cons m ms ih =>
        have hm := sub m List.mem_cons_self
        have eq := read_value (v := v) (v' := v') m (fun j hj =>
          reads j (List.mem_flatMap.mpr ⟨p,hp,List.mem_flatMap.mpr ⟨m,hm,hj⟩⟩))
        rw [List.foldr_cons, List.foldr_cons, eq, ih (fun k hk => sub k (List.mem_cons_of_mem _ hk))]
    exact aux p.2 (fun _ h => h)
  have write (ys : List (Nat × List (Monomial Sig))) (sub : ∀ p ∈ ys, p ∈ rs)
      (a b : RegimeAssign Sig r) (i : Nat) (hi : a i = b i ∨ i ∈ ys.map Prod.fst) :
      (ys.foldl (fun u p j => if j = p.1 then value v p else u j) a) i =
      (ys.foldl (fun u p j => if j = p.1 then value v' p else u j) b) i := by
    induction ys generalizing a b with
    | nil => exact hi.resolve_right (by simp)
    | cons p ps ih =>
      rw [List.foldl_cons, List.foldl_cons]
      apply ih (fun k hk => sub k (List.mem_cons_of_mem _ hk))
      by_cases hit : i = p.1
      · exact Or.inl (by simp only [hit, ↓reduceIte, same p (sub p List.mem_cons_self)])
      · simpa only [List.map_cons, List.mem_cons, hit, false_or, ↓reduceIte] using hi
  cases h
  refine ⟨_, rfl, ?_⟩
  exact write rs (fun _ hp => hp) v v'

end Aurora.Rewrite
end
