module

public import Aurora.Exec.FieldsSoA

set_option autoImplicit false

public section

namespace Aurora.Exec.FieldsSoA

private theorem dot_aux (a b : SoA3GF192) (n i : Nat) (u v w : UInt64) :
    soa3DotLoop a b n i u v w =
      (List.range' i (n-i)).foldl (fun s j =>
        gf192AddExec s (gf192MulExec (soa3Get a j) (soa3Get b j))) ⟨u,v,w⟩ := by
  rw [soa3DotLoop]
  split
  · rw [show n-i = n-(i+1)+1 by omega, List.range'_succ, List.foldl_cons]
    exact dot_aux a b n (i+1) _ _ _
  · rw [show n-i = 0 by omega]
    rfl
termination_by n-i

theorem soa3Dot_eq (a b : SoA3GF192) :
    soa3Dot a b = (List.range' 0 (min (soa3Size a) (soa3Size b))).foldl (fun s i =>
      gf192AddExec s (gf192MulExec (soa3Get a i) (soa3Get b i))) gf192Zero :=
  dot_aux a b _ 0 0 0 0

private theorem fpDot_aux (a b : Array UInt64) (n i : Nat) (u : UInt64) :
    fp61VecDotLoop a b n i u =
      (List.range' i (n-i)).foldl (fun s j =>
        fp61AddExec s (fp61MulExec (a.getD j 0) (b.getD j 0))) u := by
  rw [fp61VecDotLoop]
  split
  · rw [show n-i = n-(i+1)+1 by omega, List.range'_succ, List.foldl_cons]
    exact fpDot_aux a b n (i+1) _
  · rw [show n-i = 0 by omega]
    rfl
termination_by n-i

theorem fp61VecDot_eq (a b : Array UInt64) :
    fp61VecDot a b = (List.range' 0 (min a.size b.size)).foldl (fun s i =>
      fp61AddExec s (fp61MulExec (a.getD i 0) (b.getD i 0))) 0 :=
  fpDot_aux a b _ 0 0

private theorem push_preserves (xs : Array UInt64) (v : UInt64) (i j : Nat)
    (sz : xs.size = i) (hj : j < i+1) :
    (xs.push v).getD j 0 = if j = i then v else xs.getD j 0 := by
  have h : j < (xs.push v).size := by simp only [Array.size_push, sz]; omega
  by_cases e : j = i
  · subst j
    simp [Array.getD, Array.getElem_push, sz]
  · have lt : j < xs.size := by omega
    simp only [Array.getD, h, lt, e, ↓reduceDIte, ↓reduceIte]
    exact Array.getElem_push_lt lt

private theorem fold_aux (t : SoA3GF192) (c : GF192Word) (n i : Nat)
    (x y z : Array UInt64) (sx : x.size = i) (sy : y.size = i) (sz : z.size = i)
    (prev : ∀ j < i, soa3Get ⟨x,y,z⟩ j =
      gf192AddExec (soa3Get t (2*j)) (gf192MulExec c (soa3Get t (2*j+1)))) :
    ∀ j < n, soa3Get (soa3FoldLayerLoop t c n i x y z) j =
      gf192AddExec (soa3Get t (2*j)) (gf192MulExec c (soa3Get t (2*j+1))) := by
  rw [soa3FoldLayerLoop]
  split
  · apply fold_aux t c n (i+1) _ _ _ (by simp [sx]) (by simp [sy]) (by simp [sz])
    intro j hj
    unfold soa3Get
    dsimp only
    rw [push_preserves _ _ _ _ sx hj, push_preserves _ _ _ _ sy hj, push_preserves _ _ _ _ sz hj]
    by_cases h : j = i
    · subst j
      simp only [↓reduceIte]
      rfl
    · simp only [h, ↓reduceIte]
      exact prev j (by omega)
  · exact fun j h => prev j (by omega)
termination_by n-i

theorem soa3FoldLayer_get (t : SoA3GF192) (c : GF192Word) (i : Nat) (hi : i < soa3Size t / 2) :
    soa3Get (soa3FoldLayer t c) i =
      gf192AddExec (soa3Get t (2*i)) (gf192MulExec c (soa3Get t (2*i+1))) :=
  fold_aux t c _ 0 _ _ _ rfl rfl rfl (by intro j hj; omega) i hi

private theorem fpFold_aux (t : Array UInt64) (c : UInt64) (n i : Nat)
    (x : Array UInt64) (sx : x.size = i)
    (prev : ∀ j < i, x.getD j 0 =
      fp61AddExec (t.getD (2*j) 0) (fp61MulExec c (t.getD (2*j+1) 0))) :
    ∀ j < n, (fp61FoldLayerLoop t c n i x).getD j 0 =
      fp61AddExec (t.getD (2*j) 0) (fp61MulExec c (t.getD (2*j+1) 0)) := by
  rw [fp61FoldLayerLoop]
  split
  · apply fpFold_aux t c n (i+1) _ (by simp [sx])
    intro j hj
    rw [push_preserves _ _ _ _ sx hj]
    split
    · subst j; rfl
    · exact prev j (by omega)
  · exact fun j h => prev j (by omega)
termination_by n-i

theorem fp61FoldLayer_get (t : Array UInt64) (c : UInt64) (i : Nat) (hi : i < t.size / 2) :
    (fp61FoldLayer t c).getD i 0 =
      fp61AddExec (t.getD (2*i) 0) (fp61MulExec c (t.getD (2*i+1) 0)) :=
  fpFold_aux t c _ 0 _ rfl (by intro j hj; omega) i hi

end Aurora.Exec.FieldsSoA

end
