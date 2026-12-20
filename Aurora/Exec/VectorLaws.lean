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

/-- All three arrays contain the projections of the processed prefix. -/
private theorem soa3OfWords_aux (ws : Array GF192Word) (i : Nat) (hi : i ≤ ws.size)
    (x y z : Array UInt64) (sx : x.size = i) (sy : y.size = i) (sz : z.size = i)
    (prev : ∀ j (hj : j < i), soa3Get ⟨x,y,z⟩ j = ws[j]'(Nat.lt_of_lt_of_le hj hi)) :
    let out := soa3OfWordsLoop ws i x y z
    out.wf ∧ soa3Size out = ws.size ∧ ∀ j (hj : j < ws.size), soa3Get out j = ws[j] := by
  rw [soa3OfWordsLoop]
  split
  · apply soa3OfWords_aux ws (i+1) (by omega) _ _ _ (by simp [sx]) (by simp [sy]) (by simp [sz])
    intro j hj
    simp only [soa3Get, push_preserves _ _ _ _ sx hj, push_preserves _ _ _ _ sy hj,
      push_preserves _ _ _ _ sz hj]
    by_cases h : j = i
    · subst j
      simp only [↓reduceIte]
    · simp only [h, ↓reduceIte]
      exact prev j (by omega)
  · have e : i = ws.size := by omega
    subst e
    exact ⟨by simp [SoA3GF192.wf, sx, sy, sz], by simp [soa3Size, sx, sy, sz], prev⟩
termination_by ws.size - i

theorem soa3OfWords_spec (ws : Array GF192Word) :
    (soa3OfWords ws).wf ∧ soa3Size (soa3OfWords ws) = ws.size ∧
      ∀ i (hi : i < ws.size), soa3Get (soa3OfWords ws) i = ws[i] :=
  soa3OfWords_aux ws 0 (Nat.zero_le _) _ _ _ rfl rfl rfl (by intro j hj; omega)

theorem soa3OfWords_size (ws : Array GF192Word) : soa3Size (soa3OfWords ws) = ws.size :=
  (soa3OfWords_spec ws).2.1

theorem soa3OfWords_get (ws : Array GF192Word) (i : Nat) (hi : i < ws.size) :
    soa3Get (soa3OfWords ws) i = ws[i] := by
  obtain ⟨_, _, get⟩ := soa3OfWords_spec ws
  exact get i hi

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

private theorem soa4Dot_aux (a b : SoA4GF256) (n i : Nat) (u v w z : UInt64) :
    soa4DotLoop a b n i u v w z =
      (List.range' i (n-i)).foldl (fun s j =>
        gf256AddExec s (gf256MulExec (soa4Get a j) (soa4Get b j))) ⟨u,v,w,z⟩ := by
  rw [soa4DotLoop]
  split
  · rw [show n-i = n-(i+1)+1 by omega, List.range'_succ, List.foldl_cons]
    exact soa4Dot_aux a b n (i+1) _ _ _ _
  · rw [show n-i = 0 by omega]
    rfl
termination_by n-i

theorem soa4Dot_eq (a b : SoA4GF256) :
    soa4Dot a b = (List.range' 0 (min (soa4Size a) (soa4Size b))).foldl (fun s i =>
      gf256AddExec s (gf256MulExec (soa4Get a i) (soa4Get b i))) gf256Zero :=
  soa4Dot_aux a b _ 0 0 0 0 0

/-- Grow all four lanes together, preserving the processed prefix. -/
private theorem soa4_extend (f : Nat → GF256Word) (i : Nat) (x y z w : Array UInt64)
    (sx : x.size = i) (sy : y.size = i) (sz : z.size = i) (sw : w.size = i)
    (prev : ∀ j < i, soa4Get ⟨x,y,z,w⟩ j = f j) :
    ∀ j < i + 1, soa4Get (soa4Push ⟨x,y,z,w⟩ (f i)) j = f j := by
  intro j hj
  simp only [soa4Get, soa4Push, push_preserves _ _ _ _ sx hj, push_preserves _ _ _ _ sy hj,
    push_preserves _ _ _ _ sz hj, push_preserves _ _ _ _ sw hj]
  by_cases h : j = i
  · subst j
    simp only [↓reduceIte]
  · simp only [h, ↓reduceIte]
    exact prev j (by omega)

private theorem soa4Fold_aux (t : SoA4GF256) (c : GF256Word) (n i : Nat) (hi : i ≤ n)
    (x y z w : Array UInt64) (sx : x.size = i) (sy : y.size = i)
    (sz : z.size = i) (sw : w.size = i)
    (prev : ∀ j < i, soa4Get ⟨x,y,z,w⟩ j =
      gf256AddExec (soa4Get t (2*j)) (gf256MulExec c (soa4Get t (2*j+1)))) :
    let out := soa4FoldLayerLoop t c n i x y z w
    out.wf ∧ soa4Size out = n ∧ ∀ j < n, soa4Get out j =
      gf256AddExec (soa4Get t (2*j)) (gf256MulExec c (soa4Get t (2*j+1))) := by
  rw [soa4FoldLayerLoop]
  split
  · apply soa4Fold_aux t c n (i+1) (by omega) _ _ _ _
      (by simp [sx]) (by simp [sy]) (by simp [sz]) (by simp [sw])
    exact soa4_extend _ i x y z w sx sy sz sw prev
  · have e : i = n := by omega
    subst e
    exact ⟨by simp [SoA4GF256.wf, sx, sy, sz, sw], by simp [soa4Size, sx, sy, sz, sw], prev⟩
termination_by n-i

theorem soa4FoldLayer_shape (t : SoA4GF256) (c : GF256Word) :
    (soa4FoldLayer t c).wf ∧ soa4Size (soa4FoldLayer t c) = soa4Size t / 2 := by
  let init : Array UInt64 := Array.emptyWithCapacity (soa4Size t / 2)
  have spec := soa4Fold_aux t c (soa4Size t / 2) 0 (Nat.zero_le _)
    init init init init rfl rfl rfl rfl (by intro j hj; omega)
  exact ⟨spec.1, spec.2.1⟩

theorem soa4FoldLayer_get (t : SoA4GF256) (c : GF256Word) (i : Nat) (hi : i < soa4Size t / 2) :
    soa4Get (soa4FoldLayer t c) i =
      gf256AddExec (soa4Get t (2*i)) (gf256MulExec c (soa4Get t (2*i+1))) := by
  let init : Array UInt64 := Array.emptyWithCapacity (soa4Size t / 2)
  obtain ⟨_, _, get⟩ := soa4Fold_aux t c (soa4Size t / 2) 0 (Nat.zero_le _)
    init init init init rfl rfl rfl rfl (by intro j hj; omega)
  exact get i hi

private theorem soa4Scale_aux (c : GF256Word) (t : SoA4GF256) (n i : Nat) (hi : i ≤ n)
    (x y z w : Array UInt64) (sx : x.size = i) (sy : y.size = i)
    (sz : z.size = i) (sw : w.size = i)
    (prev : ∀ j < i, soa4Get ⟨x,y,z,w⟩ j = gf256MulExec c (soa4Get t j)) :
    let out := soa4ScaleLoop c t n i x y z w
    out.wf ∧ soa4Size out = n ∧ ∀ j < n, soa4Get out j = gf256MulExec c (soa4Get t j) := by
  rw [soa4ScaleLoop]
  split
  · apply soa4Scale_aux c t n (i+1) (by omega) _ _ _ _
      (by simp [sx]) (by simp [sy]) (by simp [sz]) (by simp [sw])
    exact soa4_extend _ i x y z w sx sy sz sw prev
  · have e : i = n := by omega
    subst e
    exact ⟨by simp [SoA4GF256.wf, sx, sy, sz, sw], by simp [soa4Size, sx, sy, sz, sw], prev⟩
termination_by n-i

theorem soa4Scale_shape (c : GF256Word) (t : SoA4GF256) :
    (soa4Scale c t).wf ∧ soa4Size (soa4Scale c t) = soa4Size t := by
  let init : Array UInt64 := Array.emptyWithCapacity (soa4Size t)
  have spec := soa4Scale_aux c t (soa4Size t) 0 (Nat.zero_le _)
    init init init init rfl rfl rfl rfl (by intro j hj; omega)
  exact ⟨spec.1, spec.2.1⟩

theorem soa4Scale_get (c : GF256Word) (t : SoA4GF256) (i : Nat) (hi : i < soa4Size t) :
    soa4Get (soa4Scale c t) i = gf256MulExec c (soa4Get t i) := by
  let init : Array UInt64 := Array.emptyWithCapacity (soa4Size t)
  obtain ⟨_, _, get⟩ := soa4Scale_aux c t (soa4Size t) 0 (Nat.zero_le _)
    init init init init rfl rfl rfl rfl (by intro j hj; omega)
  exact get i hi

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


open Aurora.Core.Syntax

/-- All stored words are canonical field representatives. -/
@[expose] def Fp61Canonical (a : Array UInt64) : Prop :=
  ∀ i (hi : i < a.size), a[i].toNat < fp61Mod

/-- A nonempty canonical table that exercises the carry across the modulus. -/
theorem fp61Canonical_witness : Fp61Canonical #[fp61ModU64 - 1, 1] := by
  intro i hi
  change i < 2 at hi
  match i with
  | 0 | 1 => decide +revert
  | _ + 2 => omega

theorem Fp61Canonical.get {a : Array UInt64} (ha : Fp61Canonical a) (i : Nat) :
    (a.getD i 0).toNat < fp61Mod := by
  unfold Array.getD
  split
  · exact ha _ _
  · decide

theorem fp61MulExec_lt (a b : UInt64) (ha : a.toNat < fp61Mod) (hb : b.toNat < fp61Mod) :
    (fp61MulExec a b).toNat < fp61Mod :=
  (fp61MulExec_eq_syntax a b ha hb).2

private theorem fpDot_spec {a b : Array UInt64} (ha : Fp61Canonical a) (hb : Fp61Canonical b)
    (is : List Nat) (s : UInt64) (hs : s.toNat < fp61Mod) :
    let out := is.foldl (fun u i =>
      fp61AddExec u (fp61MulExec (a.getD i 0) (b.getD i 0))) s
    out.toNat < fp61Mod ∧ toSyntaxFp61 out =
      is.foldl (fun u i => Fp61.add u (Fp61.mul (toSyntaxFp61 (a.getD i 0))
        (toSyntaxFp61 (b.getD i 0)))) (toSyntaxFp61 s) := by
  induction is generalizing s with
  | nil => exact ⟨hs, rfl⟩
  | cons i is ih =>
    obtain ⟨hm, hl⟩ := fp61MulExec_eq_syntax _ _ (ha.get i) (hb.get i)
    simp only [List.foldl_cons]
    have h := ih _ (fp61AddExec_lt _ _ hs hl)
    rw [fp61AddExec_eq_syntax _ _ hs hl, hm] at h
    exact h

theorem fp61VecDot_lt {a b : Array UInt64} (ha : Fp61Canonical a) (hb : Fp61Canonical b) :
    (fp61VecDot a b).toNat < fp61Mod := by
  rw [fp61VecDot_eq]
  exact (fpDot_spec ha hb _ 0 (by decide)).1

theorem fp61VecDot_eq_syntax {a b : Array UInt64} (ha : Fp61Canonical a) (hb : Fp61Canonical b) :
    toSyntaxFp61 (fp61VecDot a b) = (List.range (min a.size b.size)).foldl
      (fun s i => Fp61.add s (Fp61.mul (toSyntaxFp61 (a.getD i 0))
        (toSyntaxFp61 (b.getD i 0)))) Fp61.zero := by
  rw [fp61VecDot_eq, ← List.range_eq_range']
  exact (fpDot_spec ha hb (List.range _) 0 (by decide)).2

private theorem fpFold_size (t : Array UInt64) (c : UInt64) (n i : Nat) (x : Array UInt64)
    (sz : x.size = i) (hi : i ≤ n) : (fp61FoldLayerLoop t c n i x).size = n := by
  rw [fp61FoldLayerLoop]
  split
  · exact fpFold_size t c n (i+1) _ (by rw [Array.size_push, sz]) (by omega)
  · omega
termination_by n-i

theorem fp61FoldLayer_size (t : Array UInt64) (c : UInt64) :
    (fp61FoldLayer t c).size = t.size / 2 :=
  fpFold_size t c _ 0 _ rfl (Nat.zero_le _)

theorem fp61FoldLayer_lt {t : Array UInt64} {c : UInt64}
    (ht : Fp61Canonical t) (hc : c.toNat < fp61Mod) : Fp61Canonical (fp61FoldLayer t c) := by
  intro i hi
  have h : i < t.size / 2 := by rwa [fp61FoldLayer_size] at hi
  have e : (fp61FoldLayer t c).getD i 0 = (fp61FoldLayer t c)[i] := by
    simp [Array.getD, hi]
  rw [← e, fp61FoldLayer_get _ _ _ h]
  exact fp61AddExec_lt _ _ (ht.get _) (fp61MulExec_lt _ _ hc (ht.get _))

theorem fp61FoldLayer_eq_syntax {t : Array UInt64} {c : UInt64}
    (ht : Fp61Canonical t) (hc : c.toNat < fp61Mod) (i : Nat) (hi : i < t.size / 2) :
    toSyntaxFp61 ((fp61FoldLayer t c).getD i 0) =
      Fp61.add (toSyntaxFp61 (t.getD (2*i) 0))
        (Fp61.mul (toSyntaxFp61 c) (toSyntaxFp61 (t.getD (2*i+1) 0))) := by
  obtain ⟨hm, hl⟩ := fp61MulExec_eq_syntax _ _ hc (ht.get (2*i+1))
  rw [fp61FoldLayer_get _ _ _ hi, fp61AddExec_eq_syntax _ _ (ht.get _) hl, hm]

end Aurora.Exec.FieldsSoA

end
