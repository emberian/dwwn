module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.FoldCore
public import Aurora.Exec.FieldsSoA

/-! # Exact transport between the folding towers and the unboxed field kernels -/

public section
namespace Aurora.Proof.ExecFieldRefinement

open Aurora.Core.Syntax Aurora.Proof.FoldCore Aurora.Exec.FieldsSoA

/-! ## Artin–Schreier words. Limbs are stored low coefficient first. -/

@[expose] def toExecGF128AS (a : GF2_128) : GF128AS :=
  ⟨UInt64.ofBitVec a.lo.val, UInt64.ofBitVec a.hi.val⟩

@[expose] def ofExecGF128AS (a : GF128AS) : GF2_128 :=
  ⟨⟨a.w0.toBitVec⟩, ⟨a.w1.toBitVec⟩⟩

@[simp] theorem ofExecGF128AS_toExec (a : GF2_128) : ofExecGF128AS (toExecGF128AS a) = a := rfl
@[simp] theorem toExecGF128AS_ofExec (a : GF128AS) : toExecGF128AS (ofExecGF128AS a) = a := rfl

theorem ofExecGF128AS_zero : ofExecGF128AS gf128AsZero = GF2_128.zero := rfl
theorem ofExecGF128AS_one : ofExecGF128AS gf128AsOne = GF2_128.one := rfl
theorem toExecGF128AS_zero : toExecGF128AS GF2_128.zero = gf128AsZero := rfl
theorem toExecGF128AS_one : toExecGF128AS GF2_128.one = gf128AsOne := rfl

theorem ofExecGF128AS_add (a b : GF128AS) :
    ofExecGF128AS (gf128AsAddExec a b) = GF2_128.add (ofExecGF128AS a) (ofExecGF128AS b) := by
  simp only [ofExecGF128AS, gf128AsAddExec, GF2_128.add, GF2_64.add, UInt64.toBitVec_xor]

theorem ofExecGF128AS_mul (a b : GF128AS) :
    ofExecGF128AS (gf128AsMulExec a b) = GF2_128.mul (ofExecGF128AS a) (ofExecGF128AS b) := by
  obtain ⟨lo, hi⟩ := gf128AsMulExec_coords a b
  unfold ofExecGF128AS
  rw [lo, hi]
  rfl

theorem toExecGF128AS_add (a b : GF2_128) :
    toExecGF128AS (GF2_128.add a b) = gf128AsAddExec (toExecGF128AS a) (toExecGF128AS b) := by
  simpa only [ofExecGF128AS_toExec, toExecGF128AS_ofExec] using
    congrArg toExecGF128AS (ofExecGF128AS_add (toExecGF128AS a) (toExecGF128AS b)).symm

theorem toExecGF128AS_mul (a b : GF2_128) :
    toExecGF128AS (GF2_128.mul a b) = gf128AsMulExec (toExecGF128AS a) (toExecGF128AS b) := by
  simpa only [ofExecGF128AS_toExec, toExecGF128AS_ofExec] using
    congrArg toExecGF128AS (ofExecGF128AS_mul (toExecGF128AS a) (toExecGF128AS b)).symm

@[expose] def toExecGF256Word (a : GF2_256) : GF256Word :=
  let l := toExecGF128AS a.lo
  let h := toExecGF128AS a.hi
  ⟨l.w0, l.w1, h.w0, h.w1⟩

@[expose] def ofExecGF256Word (a : GF256Word) : GF2_256 :=
  ⟨ofExecGF128AS (gf256Lo a), ofExecGF128AS (gf256Hi a)⟩

@[simp] theorem ofExecGF256Word_toExec (a : GF2_256) : ofExecGF256Word (toExecGF256Word a) = a := rfl
@[simp] theorem toExecGF256Word_ofExec (a : GF256Word) : toExecGF256Word (ofExecGF256Word a) = a := rfl

theorem ofExecGF256Word_zero : ofExecGF256Word gf256Zero = GF2_256.zero := rfl
theorem ofExecGF256Word_one : ofExecGF256Word gf256One = GF2_256.one := rfl
theorem toExecGF256Word_zero : toExecGF256Word GF2_256.zero = gf256Zero := rfl
theorem toExecGF256Word_one : toExecGF256Word GF2_256.one = gf256One := rfl

theorem ofExecGF256Word_add (a b : GF256Word) :
    ofExecGF256Word (gf256AddExec a b) = GF2_256.add (ofExecGF256Word a) (ofExecGF256Word b) := by
  simp only [ofExecGF256Word, gf256AddExec, gf256Lo, gf256Hi, GF2_256.add,
    ofExecGF128AS, GF2_128.add, GF2_64.add, UInt64.toBitVec_xor]

theorem ofExecGF256Word_mul (a b : GF256Word) :
    ofExecGF256Word (gf256MulExec a b) = GF2_256.mul (ofExecGF256Word a) (ofExecGF256Word b) := by
  obtain ⟨lo, hi⟩ := gf256MulExec_halves a b
  have beta : ofExecGF128AS gf128AsBetaU = GF2_256.betaX63U := rfl
  simp only [ofExecGF256Word, lo, hi, ofExecGF128AS_add, ofExecGF128AS_mul, beta, GF2_256.mul]

theorem toExecGF256Word_add (a b : GF2_256) :
    toExecGF256Word (GF2_256.add a b) = gf256AddExec (toExecGF256Word a) (toExecGF256Word b) := by
  simpa only [ofExecGF256Word_toExec, toExecGF256Word_ofExec] using
    congrArg toExecGF256Word (ofExecGF256Word_add (toExecGF256Word a) (toExecGF256Word b)).symm

theorem toExecGF256Word_mul (a b : GF2_256) :
    toExecGF256Word (GF2_256.mul a b) = gf256MulExec (toExecGF256Word a) (toExecGF256Word b) := by
  simpa only [ofExecGF256Word_toExec, toExecGF256Word_ofExec] using
    congrArg toExecGF256Word (ofExecGF256Word_mul (toExecGF256Word a) (toExecGF256Word b)).symm

/-! ## Structure of arrays. Even ragged inputs retain their exact lanes and zero padding. -/

@[expose] def toExecSoA3 (a : SoA3_GF2_192) : SoA3GF192 :=
  let pack := fun x : GF2_64 => UInt64.ofBitVec x.val
  ⟨a.c0s.map pack, a.c1s.map pack, a.c2s.map pack⟩

@[expose] def ofExecSoA3 (a : SoA3GF192) : SoA3_GF2_192 :=
  let unpack := fun x : UInt64 => (⟨x.toBitVec⟩ : GF2_64)
  ⟨a.l0.map unpack, a.l1.map unpack, a.l2.map unpack⟩

@[simp] theorem ofExecSoA3_toExec (a : SoA3_GF2_192) : ofExecSoA3 (toExecSoA3 a) = a := by
  have h : (fun x : GF2_64 => GF2_64.mk (UInt64.ofBitVec x.val).toBitVec) = id := rfl
  simp only [ofExecSoA3, toExecSoA3, Array.map_map, Function.comp_def, h, Array.map_id]

@[simp] theorem toExecSoA3_ofExec (a : SoA3GF192) : toExecSoA3 (ofExecSoA3 a) = a := by
  have h : (fun x : UInt64 => UInt64.ofBitVec x.toBitVec) = id := rfl
  simp only [ofExecSoA3, toExecSoA3, Array.map_map, Function.comp_def, h, Array.map_id]

private theorem unpack_get (xs : Array UInt64) (i : Nat) :
    (xs.map (fun x => GF2_64.mk x.toBitVec)).getD i GF2_64.zero =
      GF2_64.mk (xs.getD i 0).toBitVec := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases xs[i]? <;> rfl

theorem soa3Get_refines (a : SoA3GF192) (i : Nat) :
    toSyntaxGF192 (Aurora.Exec.FieldsSoA.soa3Get a i) =
      Aurora.Proof.FoldCore.soa3Get (ofExecSoA3 a) i := by
  simp only [Aurora.Proof.FoldCore.soa3Get, ofExecSoA3, unpack_get,
    Aurora.Exec.FieldsSoA.soa3Get, toSyntaxGF192]

private theorem mulLoop_correct (a b : SoA3GF192) (n i : Nat) (o : SoA3GF192)
    (h0 : o.l0.size = i) (h1 : o.l1.size = i) (h2 : o.l2.size = i) (hi : i ≤ n)
    (inv : ∀ j < i, Aurora.Exec.FieldsSoA.soa3Get o j =
      gf192MulExec (Aurora.Exec.FieldsSoA.soa3Get a j) (Aurora.Exec.FieldsSoA.soa3Get b j)) :
    let out := soa3MulLoop a b n i o.l0 o.l1 o.l2
    out.l0.size = n ∧ out.l1.size = n ∧ out.l2.size = n ∧
    ∀ j < n, Aurora.Exec.FieldsSoA.soa3Get out j =
      gf192MulExec (Aurora.Exec.FieldsSoA.soa3Get a j) (Aurora.Exec.FieldsSoA.soa3Get b j) := by
  rw [soa3MulLoop]
  split
  next lt =>
    let p := gf192MulExec (Aurora.Exec.FieldsSoA.soa3Get a i) (Aurora.Exec.FieldsSoA.soa3Get b i)
    refine mulLoop_correct a b n (i+1) (soa3Push o p)
      (by simp [soa3Push, h0]) (by simp [soa3Push, h1]) (by simp [soa3Push, h2]) lt ?_
    intro j hj
    by_cases he : j = i
    · subst j
      change Aurora.Exec.FieldsSoA.soa3Get (soa3Push o p) i = p
      simp only [Aurora.Exec.FieldsSoA.soa3Get, soa3Push, Array.getD_eq_getD_getElem?,
        Array.getElem?_push, h0, h1, h2, ↓reduceIte, Option.getD_some]
    · rw [← inv j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) he)]
      simp only [Aurora.Exec.FieldsSoA.soa3Get, soa3Push, Array.getD_eq_getD_getElem?,
        Array.getElem?_push, h0, h1, h2, ite_eq_right he]
  next ge =>
    have he : n = i := Nat.le_antisymm (Nat.le_of_not_gt ge) hi
    subst n
    exact ⟨h0,h1,h2,inv⟩
termination_by n - i
decreasing_by exact Nat.sub_succ_lt_self n i (by assumption)

/-- A direct loop invariant for the executable kernel. It also proves the
result length, so a zero from an out-of-bounds read cannot justify the bridge. -/
theorem soa3Mul_exact (a b : SoA3GF192) :
    let n := Nat.min (soa3Size a) (soa3Size b)
    let out := soa3Mul a b
    out.l0.size = n ∧ out.l1.size = n ∧ out.l2.size = n ∧
    ∀ i < n, toSyntaxGF192 (Aurora.Exec.FieldsSoA.soa3Get out i) =
      soa3MulAt (ofExecSoA3 a) (ofExecSoA3 b) i := by
  let n := Nat.min (soa3Size a) (soa3Size b)
  obtain ⟨s0,s1,s2,all⟩ := mulLoop_correct a b n 0 (soa3MkEmpty n) rfl rfl rfl
    (Nat.zero_le n) (fun j hj => False.elim (Nat.not_lt_zero j hj))
  refine ⟨s0,s1,s2,?_⟩
  intro i hi
  refine (congrArg toSyntaxGF192 (all i hi)).trans ?_
  rw [gf192MulExec_eq_syntax, soa3Get_refines, soa3Get_refines,
    soa3MulAt_eq_gf2_192_mul]

theorem soa3Mul_refines (a b : SoA3_GF2_192) (i : Nat)
    (hi : i < Nat.min (soa3Size (toExecSoA3 a)) (soa3Size (toExecSoA3 b))) :
    toSyntaxGF192 (Aurora.Exec.FieldsSoA.soa3Get (soa3Mul (toExecSoA3 a) (toExecSoA3 b)) i) =
      soa3MulAt a b i := by
  simpa only [ofExecSoA3_toExec] using
    (soa3Mul_exact (toExecSoA3 a) (toExecSoA3 b)).2.2.2 i hi

end Aurora.Proof.ExecFieldRefinement
end
