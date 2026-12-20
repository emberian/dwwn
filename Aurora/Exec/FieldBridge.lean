module

public import Aurora.Proof.ExecFieldRefinement
public import Aurora.Exec.VectorLaws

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

theorem toFoldCoreSoA3_mulAt_eq (a b : SoA3GF192) (i : Nat)
    (h : i < min (soa3Size a) (soa3Size b)) :
    toSyntaxGF192 (soa3Get (soa3Mul a b) i) =
      FoldCore.soa3MulAt (toFoldCoreSoA3 a) (toFoldCoreSoA3 b) i :=
  (soa3Mul_exact a b).2.2.2 i h

theorem soa3Mul_get (a b : SoA3GF192) (i : Nat) (h : i < min (soa3Size a) (soa3Size b)) :
    soa3Get (soa3Mul a b) i = gf192MulExec (soa3Get a i) (soa3Get b i) := by
  apply gf192_eq_of_toSyntax
  rw [toFoldCoreSoA3_mulAt_eq a b i h, FoldCore.soa3MulAt_eq_gf2_192_mul,
      gf192MulExec_eq_syntax, soa3Get_refines, soa3Get_refines]

end Aurora.Exec.FieldsSoA

end
