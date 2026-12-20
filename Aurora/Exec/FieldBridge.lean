module

public import Aurora.Proof.ExecFieldRefinement
public import Aurora.Exec.VectorLaws
public import Aurora.Exec.LazyDotAndClmul4

set_option autoImplicit false

public section

namespace Aurora.Exec.FieldsSoA

open Aurora.Proof.ExecFieldRefinement
open Aurora.Proof

abbrev toFoldCoreGF128 := ofExecGF128AS
abbrev toFoldCoreGF256 := ofExecGF256Word
abbrev toFoldCoreSoA3 := ofExecSoA3

theorem toFoldCoreGF256_add_eq (a b : GF256Word) :
    toFoldCoreGF256 (gf256AddExec a b) = FoldCore.GF2_256.add (toFoldCoreGF256 a) (toFoldCoreGF256 b) :=
  ofExecGF256Word_add a b

theorem toFoldCoreGF256_mul_eq (a b : GF256Word) :
    toFoldCoreGF256 (gf256MulExec a b) = FoldCore.GF2_256.mul (toFoldCoreGF256 a) (toFoldCoreGF256 b) :=
  ofExecGF256Word_mul a b

theorem soa4Scale_refines (c : GF256Word) (t : SoA4GF256) (i : Nat) (hi : i < soa4Size t) :
    toFoldCoreGF256 (soa4Get (soa4Scale c t) i) =
      FoldCore.GF2_256.mul (toFoldCoreGF256 c) (toFoldCoreGF256 (soa4Get t i)) := by
  rw [soa4Scale_get c t i hi, toFoldCoreGF256_mul_eq]

theorem soa4FoldLayer_refines (t : SoA4GF256) (c : GF256Word) (i : Nat)
    (hi : i < soa4Size t / 2) :
    toFoldCoreGF256 (soa4Get (soa4FoldLayer t c) i) =
      FoldCore.GF2_256.add (toFoldCoreGF256 (soa4Get t (2*i)))
        (FoldCore.GF2_256.mul (toFoldCoreGF256 c) (toFoldCoreGF256 (soa4Get t (2*i+1)))) := by
  rw [soa4FoldLayer_get t c i hi, toFoldCoreGF256_add_eq, toFoldCoreGF256_mul_eq]

/-- The dot product uses exactly the rows present in all eight input lanes. -/
theorem soa4Dot_refines (a b : SoA4GF256) :
    toFoldCoreGF256 (soa4Dot a b) =
      (List.range (min (soa4Size a) (soa4Size b))).foldl (fun s i => FoldCore.GF2_256.add s
        (FoldCore.GF2_256.mul (toFoldCoreGF256 (soa4Get a i)) (toFoldCoreGF256 (soa4Get b i))))
        FoldCore.GF2_256.zero := by
  rw [soa4Dot_eq, ← List.range_eq_range']
  symm
  rw [← ofExecGF256Word_zero]
  apply List.foldl_hom toFoldCoreGF256
  intro s i
  rw [toFoldCoreGF256_add_eq, toFoldCoreGF256_mul_eq]

/-- Transport both delayed products through the same maps used to certify
the scalar kernels. The range is the common prefix of all input lanes. -/
theorem soa3DotLazy128_refines (a b : SoA3GF192) :
    toSyntaxGF192 (soa3DotLazy128 a b) =
      (List.range (min (soa3Size a) (soa3Size b))).foldl
        (fun s i => Aurora.Core.Syntax.GF2_192.add s
          (Aurora.Core.Syntax.GF2_192.mul (toSyntaxGF192 (soa3Get a i)) (toSyntaxGF192 (soa3Get b i))))
        Aurora.Core.Syntax.GF2_192.zero := by
  rw [soa3DotLazy128_eq_soa3Dot, soa3Dot_eq, ← List.range_eq_range']
  symm
  rw [show Aurora.Core.Syntax.GF2_192.zero = toSyntaxGF192 gf192Zero by rfl]
  apply List.foldl_hom toSyntaxGF192
  intro s i
  rw [gf192AddExec_eq_syntax, gf192MulExec_eq_syntax]

theorem soa4DotLazy128_refines (a b : SoA4GF256) :
    toFoldCoreGF256 (soa4DotLazy128 a b) =
      (List.range (min (soa4Size a) (soa4Size b))).foldl (fun s i => FoldCore.GF2_256.add s
        (FoldCore.GF2_256.mul (toFoldCoreGF256 (soa4Get a i)) (toFoldCoreGF256 (soa4Get b i))))
        FoldCore.GF2_256.zero := by
  rw [soa4DotLazy128_eq_soa4Dot, soa4Dot_refines]

theorem toFoldCoreSoA3_mulAt_eq (a b : SoA3GF192) (i : Nat)
    (h : i < min (soa3Size a) (soa3Size b)) :
    toSyntaxGF192 (soa3Get (soa3Mul a b) i) =
      FoldCore.soa3MulAt (toFoldCoreSoA3 a) (toFoldCoreSoA3 b) i := by
    have bound : i < min (soa3Size (toExecSoA3 (ofExecSoA3 a)))
        (soa3Size (toExecSoA3 (ofExecSoA3 b))) := by
      simpa only [toExecSoA3_ofExec] using h
    simpa only [toExecSoA3_ofExec] using soa3Mul_refines (ofExecSoA3 a) (ofExecSoA3 b) i bound

theorem soa3Mul_get (a b : SoA3GF192) (i : Nat) (h : i < min (soa3Size a) (soa3Size b)) :
    soa3Get (soa3Mul a b) i = gf192MulExec (soa3Get a i) (soa3Get b i) := by
  apply gf192_eq_of_toSyntax
  rw [toFoldCoreSoA3_mulAt_eq a b i h, FoldCore.soa3MulAt_eq_gf2_192_mul,
      gf192MulExec_eq_syntax, soa3Get_refines, soa3Get_refines]

end Aurora.Exec.FieldsSoA

end
