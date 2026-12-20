module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.Clmul64
import all Aurora.Exec.Clmul64

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace Aurora.Exec.FieldsSoA

open Aurora.Core.Syntax
open Aurora.Proof.MBP
open UInt64 renaming xor_self → u64_xor_self, zero_xor → u64_zero_xor, xor_zero → u64_xor_zero

private local instance : Std.Associative GF2_64.add := ⟨GF2_64.add_assoc⟩
private local instance : Std.Commutative GF2_64.add := ⟨GF2_64.add_comm⟩
private local instance : Std.Associative GF2_64.mul := ⟨GF2_64.mul_assoc⟩
private local instance : Std.Commutative GF2_64.mul := ⟨GF2_64.mul_comm⟩

/-! ## 3. Artin–Schreier `GF128AS`, `GF256Word`, & `SoA4GF256` ($\mathbb{F}_{2^{256}}$) -/

/-- Artin–Schreier trace-1 constant $\beta = X^{63} = \mathtt{0x8000000000000000} \in \mathbb{F}_{2^{64}}$. -/
@[inline, expose] def asBeta64 : UInt64 := 0x8000000000000000

/-- Zero-CLMUL shift-XOR multiplication by $X^{63}$ in $\mathbb{F}_{2^{64}}$. -/
@[inline, expose] def mulX63Exec (v : UInt64) : UInt64 :=
  let lo0 := (v &&& 1) <<< 63
  let hi := v >>> 1
  let p := (hi <<< 4) ^^^ (hi <<< 3) ^^^ (hi <<< 1) ^^^ hi
  let ov := (hi >>> 60) ^^^ (hi >>> 61)
  let red := (ov <<< 4) ^^^ (ov <<< 3) ^^^ (ov <<< 1) ^^^ ov
  lo0 ^^^ p ^^^ red

private theorem u64_xor_swap4 (a b c d : UInt64) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  ac_rfl

private theorem mulX63Exec_xor (a b : UInt64) :
    mulX63Exec (a ^^^ b) = mulX63Exec a ^^^ mulX63Exec b := by
  unfold mulX63Exec
  dsimp only
  have h1 : (((a ^^^ b) &&& 1) <<< 63) = ((a &&& 1) <<< 63) ^^^ ((b &&& 1) <<< 63) := by
    rw [u64_and_xor, UInt64.shiftLeft_xor]
  have h2 : (a ^^^ b) >>> 1 = (a >>> 1) ^^^ (b >>> 1) := UInt64.shiftRight_xor
  rw [h1, h2]
  generalize (a &&& 1) <<< 63 = l0a
  generalize (b &&& 1) <<< 63 = l0b
  generalize a >>> 1 = ha
  generalize b >>> 1 = hb
  have hp : (((ha ^^^ hb) <<< 4) ^^^ ((ha ^^^ hb) <<< 3) ^^^ ((ha ^^^ hb) <<< 1) ^^^ (ha ^^^ hb)) =
      ((ha <<< 4) ^^^ (ha <<< 3) ^^^ (ha <<< 1) ^^^ ha) ^^^
      ((hb <<< 4) ^^^ (hb <<< 3) ^^^ (hb <<< 1) ^^^ hb) := by
    rw [UInt64.shiftLeft_xor, UInt64.shiftLeft_xor, UInt64.shiftLeft_xor]; ac_rfl
  have hov : (((ha ^^^ hb) >>> 60) ^^^ ((ha ^^^ hb) >>> 61)) =
      ((ha >>> 60) ^^^ (ha >>> 61)) ^^^ ((hb >>> 60) ^^^ (hb >>> 61)) := by
    rw [UInt64.shiftRight_xor, UInt64.shiftRight_xor]; ac_rfl
  rw [hp, hov]
  generalize (ha >>> 60) ^^^ (ha >>> 61) = ova
  generalize (hb >>> 60) ^^^ (hb >>> 61) = ovb
  have hred : (((ova ^^^ ovb) <<< 4) ^^^ ((ova ^^^ ovb) <<< 3) ^^^ ((ova ^^^ ovb) <<< 1) ^^^ (ova ^^^ ovb)) =
      ((ova <<< 4) ^^^ (ova <<< 3) ^^^ (ova <<< 1) ^^^ ova) ^^^
      ((ovb <<< 4) ^^^ (ovb <<< 3) ^^^ (ovb <<< 1) ^^^ ovb) := by
    rw [UInt64.shiftLeft_xor, UInt64.shiftLeft_xor, UInt64.shiftLeft_xor]; ac_rfl
  rw [hred]
  ac_rfl

set_option maxRecDepth 4096 in
private theorem mulX63Exec_basis :
    ∀ k : Fin 64,
      (mulX63Exec (UInt64.ofBitVec (1#64 <<< k.val))).toBitVec =
        (GF2_64.mul ⟨asBeta64.toBitVec⟩ ⟨1#64 <<< k.val⟩).val := by
  decide

/-- **Zero-CLMUL $X^{63}$-Multiplication Refinement (`mulX63Exec_eq_syntax`):**
`mulX63Exec v` computes `GF2_64.mul ⟨asBeta64.toBitVec⟩ ⟨v.toBitVec⟩` identically. -/
theorem mulX63Exec_eq_syntax (v : UInt64) :
    (⟨(mulX63Exec v).toBitVec⟩ : GF2_64) = GF2_64.mul ⟨asBeta64.toBitVec⟩ ⟨v.toBitVec⟩ := by
  let f : GF2_64 → GF2_64 := fun x => ⟨(mulX63Exec (UInt64.ofBitVec x.val)).toBitVec⟩
  let g : GF2_64 → GF2_64 := fun x => GF2_64.mul ⟨asBeta64.toBitVec⟩ x
  have hfg : f ⟨v.toBitVec⟩ = g ⟨v.toBitVec⟩ := by
    apply gf64_linear_eq f g
    · exact congrArg GF2_64.mk (by decide)
    · exact GF2_64.mul_zero ⟨asBeta64.toBitVec⟩
    · intro x y
      dsimp only [f, GF2_64.add]
      have hOf : UInt64.ofBitVec (x.val ^^^ y.val) =
          UInt64.ofBitVec x.val ^^^ UInt64.ofBitVec y.val :=
        UInt64.toBitVec_inj.mp (by simp)
      rw [hOf, mulX63Exec_xor]
      simp only [UInt64.toBitVec_xor]
    · intro x y
      exact GF2_64.left_distrib ⟨asBeta64.toBitVec⟩ x y
    · intro k; exact congrArg GF2_64.mk (mulX63Exec_basis k)
  simpa [f, g] using hfg

/-- Packed Artin–Schreier $\mathbb{F}_{2^{128}} = \mathbb{F}_{2^{64}}[U]/(U^2 + U + X^{63})$ word. -/
structure GF128AS where
  w0 : UInt64
  w1 : UInt64
  deriving DecidableEq, Repr, Inhabited

@[inline, expose] def gf128AsZero : GF128AS := ⟨0, 0⟩
@[inline, expose] def gf128AsOne  : GF128AS := ⟨1, 0⟩
@[inline, expose] def gf128AsBetaU : GF128AS := ⟨0, asBeta64⟩

@[inline, expose] def gf128AsAddExec (a b : GF128AS) : GF128AS :=
  ⟨a.w0 ^^^ b.w0, a.w1 ^^^ b.w1⟩

/-- Zero-CLMUL multiplication by $X^{63} U \in \mathbb{F}_{2^{128}}$ (`gf128AsBetaU`). -/
@[inline, expose] def gf128AsMulBetaX63U (a : GF128AS) : GF128AS :=
  ⟨mulX63Exec (mulX63Exec a.w1), mulX63Exec (a.w0 ^^^ a.w1)⟩

/-- 3-`clmul64` Karatsuba multiplication in $\mathbb{F}_{2^{128}} = \mathbb{F}_{2^{64}}[U]/(U^2+U+X^{63})$. -/
@[inline, expose] def gf128AsMulExec (a b : GF128AS) : GF128AS :=
  let p0  := clmul64 a.w0 b.w0
  let p1  := clmul64 a.w1 b.w1
  let p01 := clmul64 (a.w0 ^^^ a.w1) (b.w0 ^^^ b.w1)
  let z0  := reduce128_0x1b p0.1 p0.2
  let z1  := reduce128_0x1b p1.1 p1.2
  let zHi := reduce128_0x1b (p01.1 ^^^ p0.1) (p01.2 ^^^ p0.2)
  ⟨z0 ^^^ mulX63Exec z1, zHi⟩

theorem gf128AsMulExec_coords (a b : GF128AS) :
    (⟨(gf128AsMulExec a b).w0.toBitVec⟩ : GF2_64) =
      GF2_64.add (GF2_64.mul ⟨a.w0.toBitVec⟩ ⟨b.w0.toBitVec⟩)
        (GF2_64.mul ⟨asBeta64.toBitVec⟩ (GF2_64.mul ⟨a.w1.toBitVec⟩ ⟨b.w1.toBitVec⟩)) ∧
    (⟨(gf128AsMulExec a b).w1.toBitVec⟩ : GF2_64) =
      GF2_64.add
        (GF2_64.add (GF2_64.mul ⟨a.w0.toBitVec⟩ ⟨b.w1.toBitVec⟩)
          (GF2_64.mul ⟨a.w1.toBitVec⟩ ⟨b.w0.toBitVec⟩))
        (GF2_64.mul ⟨a.w1.toBitVec⟩ ⟨b.w1.toBitVec⟩) := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  unfold gf128AsMulExec
  dsimp only
  have hRed : ∀ x y : UInt64,
      (⟨(reduce128_0x1b (clmul64 x y).1 (clmul64 x y).2).toBitVec⟩ : GF2_64) =
        GF2_64.mul ⟨x.toBitVec⟩ ⟨y.toBitVec⟩ := fun x y => (gf64MulExec_eq_syntax x y).symm
  have hAddLift : ∀ x y : UInt64,
      (⟨(x ^^^ y).toBitVec⟩ : GF2_64) = GF2_64.add ⟨x.toBitVec⟩ ⟨y.toBitVec⟩ := by
    intro x y; simp [GF2_64.add]
  constructor
  · rw [hAddLift, mulX63Exec_eq_syntax, hRed, hRed]
  · rw [reduce128_0x1b_xor, hAddLift, hRed, hRed, hAddLift, hAddLift,
        GF2_64.left_distrib, GF2_64.right_distrib, GF2_64.right_distrib]
    let m00 := GF2_64.mul ⟨a0.toBitVec⟩ ⟨b0.toBitVec⟩
    let m01 := GF2_64.mul ⟨a0.toBitVec⟩ ⟨b1.toBitVec⟩
    let m10 := GF2_64.mul ⟨a1.toBitVec⟩ ⟨b0.toBitVec⟩
    let m11 := GF2_64.mul ⟨a1.toBitVec⟩ ⟨b1.toBitVec⟩
    calc GF2_64.add (GF2_64.add (GF2_64.add m00 m10) (GF2_64.add m01 m11)) m00
        = GF2_64.add (GF2_64.add (GF2_64.add m01 m10) m11) (GF2_64.add m00 m00) := by ac_rfl
      _ = GF2_64.add (GF2_64.add m01 m10) m11 := by rw [GF2_64.char2_add_self, GF2_64.add_zero]

theorem gf128As_ext {a b : GF128AS}
    (h0 : (⟨a.w0.toBitVec⟩ : GF2_64) = ⟨b.w0.toBitVec⟩)
    (h1 : (⟨a.w1.toBitVec⟩ : GF2_64) = ⟨b.w1.toBitVec⟩) : a = b := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  have e0 : a0 = b0 := UInt64.toBitVec_inj.mp (congrArg GF2_64.val h0)
  have e1 : a1 = b1 := UInt64.toBitVec_inj.mp (congrArg GF2_64.val h1)
  subst e0; subst e1; rfl

theorem gf128AsMulBetaX63U_eq_mul (a : GF128AS) :
    gf128AsMulBetaX63U a = gf128AsMulExec gf128AsBetaU a := by
  apply gf128As_ext
  · rw [(gf128AsMulExec_coords gf128AsBetaU a).1]
    unfold gf128AsMulBetaX63U gf128AsBetaU
    dsimp only
    rw [mulX63Exec_eq_syntax, mulX63Exec_eq_syntax]
    have hZ : (⟨(0 : UInt64).toBitVec⟩ : GF2_64) = GF2_64.zero := rfl
    rw [hZ, GF2_64.zero_mul, GF2_64.zero_add]
  · rw [(gf128AsMulExec_coords gf128AsBetaU a).2]
    unfold gf128AsMulBetaX63U gf128AsBetaU
    dsimp only
    rw [mulX63Exec_eq_syntax]
    have hZ : (⟨(0 : UInt64).toBitVec⟩ : GF2_64) = GF2_64.zero := rfl
    have hAdd : (⟨(a.w0 ^^^ a.w1).toBitVec⟩ : GF2_64) = GF2_64.add ⟨a.w0.toBitVec⟩ ⟨a.w1.toBitVec⟩ := by
      simp [GF2_64.add]
    rw [hZ, hAdd, GF2_64.zero_mul, GF2_64.zero_add, GF2_64.left_distrib]

theorem gf128As_add_assoc (a b c : GF128AS) :
    gf128AsAddExec (gf128AsAddExec a b) c = gf128AsAddExec a (gf128AsAddExec b c) := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩; rcases c with ⟨c0, c1⟩
  unfold gf128AsAddExec; dsimp only; congr 1 <;> ac_rfl

theorem gf128As_add_comm (a b : GF128AS) :
    gf128AsAddExec a b = gf128AsAddExec b a := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  unfold gf128AsAddExec; dsimp only; congr 1 <;> ac_rfl

theorem gf128As_zero_add (a : GF128AS) : gf128AsAddExec gf128AsZero a = a := by
  rcases a with ⟨a0, a1⟩; simp only [gf128AsAddExec, gf128AsZero, u64_zero_xor]

theorem gf128As_add_zero (a : GF128AS) : gf128AsAddExec a gf128AsZero = a := by
  rcases a with ⟨a0, a1⟩; simp only [gf128AsAddExec, gf128AsZero, u64_xor_zero]

theorem gf128As_char2_add_self (a : GF128AS) : gf128AsAddExec a a = gf128AsZero := by
  rcases a with ⟨a0, a1⟩; simp only [gf128AsAddExec, gf128AsZero, u64_xor_self]

theorem gf128As_one_mul (a : GF128AS) : gf128AsMulExec gf128AsOne a = a := by
  apply gf128As_ext
  · rw [(gf128AsMulExec_coords gf128AsOne a).1]
    change GF2_64.add (GF2_64.mul GF2_64.one ⟨a.w0.toBitVec⟩)
      (GF2_64.mul ⟨asBeta64.toBitVec⟩ (GF2_64.mul GF2_64.zero ⟨a.w1.toBitVec⟩)) = _
    simp only [GF2_64.one_mul, GF2_64.zero_mul, GF2_64.mul_zero, GF2_64.add_zero]
  · rw [(gf128AsMulExec_coords gf128AsOne a).2]
    change GF2_64.add (GF2_64.add (GF2_64.mul GF2_64.one ⟨a.w1.toBitVec⟩)
      (GF2_64.mul GF2_64.zero ⟨a.w0.toBitVec⟩)) (GF2_64.mul GF2_64.zero ⟨a.w1.toBitVec⟩) = _
    simp only [GF2_64.one_mul, GF2_64.zero_mul, GF2_64.add_zero]

theorem gf128As_zero_mul (a : GF128AS) : gf128AsMulExec gf128AsZero a = gf128AsZero := by
  apply gf128As_ext
  · rw [(gf128AsMulExec_coords gf128AsZero a).1]
    change GF2_64.add (GF2_64.mul GF2_64.zero ⟨a.w0.toBitVec⟩)
      (GF2_64.mul ⟨asBeta64.toBitVec⟩ (GF2_64.mul GF2_64.zero ⟨a.w1.toBitVec⟩)) = GF2_64.zero
    simp only [GF2_64.zero_mul, GF2_64.mul_zero, GF2_64.add_zero]
  · rw [(gf128AsMulExec_coords gf128AsZero a).2]
    change GF2_64.add (GF2_64.add (GF2_64.mul GF2_64.zero ⟨a.w1.toBitVec⟩)
      (GF2_64.mul GF2_64.zero ⟨a.w0.toBitVec⟩)) (GF2_64.mul GF2_64.zero ⟨a.w1.toBitVec⟩) = GF2_64.zero
    simp only [GF2_64.zero_mul, GF2_64.add_zero]

theorem gf128As_mul_comm (a b : GF128AS) : gf128AsMulExec a b = gf128AsMulExec b a := by
  apply gf128As_ext
  · rw [(gf128AsMulExec_coords a b).1, (gf128AsMulExec_coords b a).1]; ac_rfl
  · rw [(gf128AsMulExec_coords a b).2, (gf128AsMulExec_coords b a).2]; ac_rfl

theorem gf128As_mul_one (a : GF128AS) : gf128AsMulExec a gf128AsOne = a := by
  rw [gf128As_mul_comm, gf128As_one_mul]

theorem gf128As_mul_zero (a : GF128AS) : gf128AsMulExec a gf128AsZero = gf128AsZero := by
  rw [gf128As_mul_comm, gf128As_zero_mul]

theorem gf128As_left_distrib (a b c : GF128AS) :
    gf128AsMulExec a (gf128AsAddExec b c) =
      gf128AsAddExec (gf128AsMulExec a b) (gf128AsMulExec a c) := by
  have hAddLift : ∀ x y : UInt64,
      (⟨(x ^^^ y).toBitVec⟩ : GF2_64) = GF2_64.add ⟨x.toBitVec⟩ ⟨y.toBitVec⟩ := by
    intro x y; simp [GF2_64.add]
  apply gf128As_ext
  · rw [(gf128AsMulExec_coords a (gf128AsAddExec b c)).1]
    dsimp only [gf128AsAddExec]
    rw [hAddLift, hAddLift, hAddLift,
        (gf128AsMulExec_coords a b).1, (gf128AsMulExec_coords a c).1,
        GF2_64.left_distrib, GF2_64.left_distrib, GF2_64.left_distrib]
    ac_rfl
  · rw [(gf128AsMulExec_coords a (gf128AsAddExec b c)).2]
    dsimp only [gf128AsAddExec]
    rw [hAddLift, hAddLift, hAddLift,
        (gf128AsMulExec_coords a b).2, (gf128AsMulExec_coords a c).2,
        GF2_64.left_distrib, GF2_64.left_distrib, GF2_64.left_distrib]
    ac_rfl

theorem gf128As_right_distrib (a b c : GF128AS) :
    gf128AsMulExec (gf128AsAddExec a b) c =
      gf128AsAddExec (gf128AsMulExec a c) (gf128AsMulExec b c) := by
  rw [gf128As_mul_comm, gf128As_left_distrib, gf128As_mul_comm c a, gf128As_mul_comm c b]

theorem gf128As_mul_assoc (a b c : GF128AS) :
    gf128AsMulExec (gf128AsMulExec a b) c = gf128AsMulExec a (gf128AsMulExec b c) := by
  apply gf128As_ext
  · rw [(gf128AsMulExec_coords (gf128AsMulExec a b) c).1,
        (gf128AsMulExec_coords a (gf128AsMulExec b c)).1,
        (gf128AsMulExec_coords a b).1, (gf128AsMulExec_coords a b).2,
        (gf128AsMulExec_coords b c).1, (gf128AsMulExec_coords b c).2]
    simp only [GF2_64.left_distrib, GF2_64.right_distrib]
    ac_rfl
  · rw [(gf128AsMulExec_coords (gf128AsMulExec a b) c).2,
        (gf128AsMulExec_coords a (gf128AsMulExec b c)).2,
        (gf128AsMulExec_coords a b).1, (gf128AsMulExec_coords a b).2,
        (gf128AsMulExec_coords b c).1, (gf128AsMulExec_coords b c).2]
    simp only [GF2_64.left_distrib, GF2_64.right_distrib]
    ac_rfl

private local instance : Std.Associative gf128AsAddExec := ⟨gf128As_add_assoc⟩
private local instance : Std.Commutative gf128AsAddExec := ⟨gf128As_add_comm⟩
private local instance : Std.Associative gf128AsMulExec := ⟨gf128As_mul_assoc⟩
private local instance : Std.Commutative gf128AsMulExec := ⟨gf128As_mul_comm⟩

/-- Lawful `CommRingModel` for packed Artin–Schreier `GF128AS`. -/
@[expose] def gf128AsRingModel : CommRingModel GF128AS where
  zero := gf128AsZero
  one  := gf128AsOne
  add  := gf128AsAddExec
  mul  := gf128AsMulExec
  neg  := fun a => a
  add_assoc := gf128As_add_assoc
  add_comm  := gf128As_add_comm
  zero_add  := gf128As_zero_add
  add_zero  := gf128As_add_zero
  add_left_neg := gf128As_char2_add_self
  mul_assoc := gf128As_mul_assoc
  mul_comm  := gf128As_mul_comm
  one_mul   := gf128As_one_mul
  mul_one   := gf128As_mul_one
  zero_mul  := gf128As_zero_mul
  mul_zero  := gf128As_mul_zero
  left_distrib  := gf128As_left_distrib
  right_distrib := gf128As_right_distrib

/-- Packed 4-limb Artin–Schreier $\mathbb{F}_{2^{256}} = \mathbb{F}_{2^{128}}[V]/(V^2 + V + X^{63} U)$ word. -/
structure GF256Word where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving DecidableEq, Repr, Inhabited

@[inline, expose] def gf256Zero : GF256Word := ⟨0, 0, 0, 0⟩
@[inline, expose] def gf256One  : GF256Word := ⟨1, 0, 0, 0⟩

@[inline, expose] def gf256Lo (a : GF256Word) : GF128AS := ⟨a.w0, a.w1⟩
@[inline, expose] def gf256Hi (a : GF256Word) : GF128AS := ⟨a.w2, a.w3⟩

@[inline, expose] def gf256AddExec (a b : GF256Word) : GF256Word :=
  ⟨a.w0 ^^^ b.w0, a.w1 ^^^ b.w1, a.w2 ^^^ b.w2, a.w3 ^^^ b.w3⟩

/-- 9-`clmul64` Karatsuba multiplication in $\mathbb{F}_{2^{256}}$ (0 constant CLMULs). -/
@[inline, expose] def gf256MulExec (a b : GF256Word) : GF256Word :=
  let aLo : GF128AS := ⟨a.w0, a.w1⟩
  let aHi : GF128AS := ⟨a.w2, a.w3⟩
  let bLo : GF128AS := ⟨b.w0, b.w1⟩
  let bHi : GF128AS := ⟨b.w2, b.w3⟩
  let q0  := gf128AsMulExec aLo bLo
  let q1  := gf128AsMulExec aHi bHi
  let q01 := gf128AsMulExec (gf128AsAddExec aLo aHi) (gf128AsAddExec bLo bHi)
  let lo  := gf128AsAddExec q0 (gf128AsMulBetaX63U q1)
  let hi  := gf128AsAddExec q01 q0
  ⟨lo.w0, lo.w1, hi.w0, hi.w1⟩

theorem gf256MulExec_halves (a b : GF256Word) :
    gf256Lo (gf256MulExec a b) =
      gf128AsAddExec (gf128AsMulExec (gf256Lo a) (gf256Lo b))
        (gf128AsMulExec gf128AsBetaU (gf128AsMulExec (gf256Hi a) (gf256Hi b))) ∧
    gf256Hi (gf256MulExec a b) =
      gf128AsAddExec
        (gf128AsAddExec (gf128AsMulExec (gf256Lo a) (gf256Hi b))
          (gf128AsMulExec (gf256Hi a) (gf256Lo b)))
        (gf128AsMulExec (gf256Hi a) (gf256Hi b)) := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
  unfold gf256MulExec gf256Lo gf256Hi
  dsimp only
  constructor
  · rw [gf128AsMulBetaX63U_eq_mul]
  · simp only [gf128As_left_distrib, gf128As_right_distrib]
    let m00 := gf128AsMulExec ⟨a0, a1⟩ ⟨b0, b1⟩
    let m01 := gf128AsMulExec ⟨a0, a1⟩ ⟨b2, b3⟩
    let m10 := gf128AsMulExec ⟨a2, a3⟩ ⟨b0, b1⟩
    let m11 := gf128AsMulExec ⟨a2, a3⟩ ⟨b2, b3⟩
    calc gf128AsAddExec (gf128AsAddExec (gf128AsAddExec m00 m10) (gf128AsAddExec m01 m11)) m00
        = gf128AsAddExec (gf128AsAddExec (gf128AsAddExec m01 m10) m11) (gf128AsAddExec m00 m00) := by ac_rfl
      _ = gf128AsAddExec (gf128AsAddExec m01 m10) m11 := by
            rw [gf128As_char2_add_self, gf128As_add_zero]

theorem gf256_ext {a b : GF256Word}
    (hLo : gf256Lo a = gf256Lo b) (hHi : gf256Hi a = gf256Hi b) : a = b := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
  unfold gf256Lo at hLo
  unfold gf256Hi at hHi
  cases hLo; cases hHi; rfl

/-- Characteristic-2 self-cancellation identity for packed `GF256Word`. -/
theorem gf256_char2_add_self (a : GF256Word) : gf256AddExec a a = gf256Zero := by
  rcases a with ⟨w0, w1, w2, w3⟩
  simp only [gf256AddExec, gf256Zero, u64_xor_self]

/-- Lawful `CommRingModel` on packed Artin–Schreier `GF256Word`
($\mathbb{F}_{2^{256}} = \mathbb{F}_{2^{128}}[V]/(V^2 + V + X^{63} U)$). -/
@[expose] def gf256RingModel : CommRingModel GF256Word where
  zero := gf256Zero
  one  := gf256One
  add  := gf256AddExec
  mul  := gf256MulExec
  neg  := fun a => a
  add_assoc := fun a b c => by
    rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩; rcases c with ⟨_, _, _, _⟩
    unfold gf256AddExec; dsimp only; congr 1 <;> ac_rfl
  add_comm := fun a b => by
    rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩
    unfold gf256AddExec; dsimp only; congr 1 <;> ac_rfl
  zero_add := fun a => by
    rcases a with ⟨_, _, _, _⟩; simp only [gf256AddExec, gf256Zero, u64_zero_xor]
  add_zero := fun a => by
    rcases a with ⟨_, _, _, _⟩; simp only [gf256AddExec, gf256Zero, u64_xor_zero]
  add_left_neg := gf256_char2_add_self
  mul_assoc := fun a b c => by
    apply gf256_ext
    · rw [(gf256MulExec_halves (gf256MulExec a b) c).1,
          (gf256MulExec_halves a (gf256MulExec b c)).1,
          (gf256MulExec_halves a b).1, (gf256MulExec_halves a b).2,
          (gf256MulExec_halves b c).1, (gf256MulExec_halves b c).2]
      simp only [gf128As_left_distrib, gf128As_right_distrib]
      ac_rfl
    · rw [(gf256MulExec_halves (gf256MulExec a b) c).2,
          (gf256MulExec_halves a (gf256MulExec b c)).2,
          (gf256MulExec_halves a b).1, (gf256MulExec_halves a b).2,
          (gf256MulExec_halves b c).1, (gf256MulExec_halves b c).2]
      simp only [gf128As_left_distrib, gf128As_right_distrib]
      ac_rfl
  mul_comm := fun a b => by
    apply gf256_ext
    · rw [(gf256MulExec_halves a b).1, (gf256MulExec_halves b a).1]; ac_rfl
    · rw [(gf256MulExec_halves a b).2, (gf256MulExec_halves b a).2]; ac_rfl
  one_mul := fun a => by
    apply gf256_ext
    · rw [(gf256MulExec_halves gf256One a).1]
      change gf128AsAddExec (gf128AsMulExec gf128AsOne (gf256Lo a))
        (gf128AsMulExec gf128AsBetaU (gf128AsMulExec gf128AsZero (gf256Hi a))) = gf256Lo a
      simp only [gf128As_one_mul, gf128As_zero_mul, gf128As_mul_zero, gf128As_add_zero]
    · rw [(gf256MulExec_halves gf256One a).2]
      change gf128AsAddExec (gf128AsAddExec (gf128AsMulExec gf128AsOne (gf256Hi a))
        (gf128AsMulExec gf128AsZero (gf256Lo a))) (gf128AsMulExec gf128AsZero (gf256Hi a)) = gf256Hi a
      simp only [gf128As_one_mul, gf128As_zero_mul, gf128As_add_zero]
  mul_one := fun a => by
    apply gf256_ext
    · rw [(gf256MulExec_halves a gf256One).1]
      change gf128AsAddExec (gf128AsMulExec (gf256Lo a) gf128AsOne)
        (gf128AsMulExec gf128AsBetaU (gf128AsMulExec (gf256Hi a) gf128AsZero)) = gf256Lo a
      simp only [gf128As_mul_one, gf128As_mul_zero, gf128As_add_zero]
    · rw [(gf256MulExec_halves a gf256One).2]
      change gf128AsAddExec (gf128AsAddExec (gf128AsMulExec (gf256Lo a) gf128AsZero)
        (gf128AsMulExec (gf256Hi a) gf128AsOne)) (gf128AsMulExec (gf256Hi a) gf128AsZero) = gf256Hi a
      simp only [gf128As_mul_zero, gf128As_mul_one, gf128As_zero_add, gf128As_add_zero]
  zero_mul := fun a => by
    apply gf256_ext
    · rw [(gf256MulExec_halves gf256Zero a).1]
      change gf128AsAddExec (gf128AsMulExec gf128AsZero (gf256Lo a))
        (gf128AsMulExec gf128AsBetaU (gf128AsMulExec gf128AsZero (gf256Hi a))) = gf128AsZero
      simp only [gf128As_zero_mul, gf128As_mul_zero, gf128As_add_zero]
    · rw [(gf256MulExec_halves gf256Zero a).2]
      change gf128AsAddExec (gf128AsAddExec (gf128AsMulExec gf128AsZero (gf256Hi a))
        (gf128AsMulExec gf128AsZero (gf256Lo a))) (gf128AsMulExec gf128AsZero (gf256Hi a)) = gf128AsZero
      simp only [gf128As_zero_mul, gf128As_add_zero]
  mul_zero := fun a => by
    apply gf256_ext
    · rw [(gf256MulExec_halves a gf256Zero).1]
      change gf128AsAddExec (gf128AsMulExec (gf256Lo a) gf128AsZero)
        (gf128AsMulExec gf128AsBetaU (gf128AsMulExec (gf256Hi a) gf128AsZero)) = gf128AsZero
      simp only [gf128As_mul_zero, gf128As_add_zero]
    · rw [(gf256MulExec_halves a gf256Zero).2]
      change gf128AsAddExec (gf128AsAddExec (gf128AsMulExec (gf256Lo a) gf128AsZero)
        (gf128AsMulExec (gf256Hi a) gf128AsZero)) (gf128AsMulExec (gf256Hi a) gf128AsZero) = gf128AsZero
      simp only [gf128As_mul_zero, gf128As_add_zero]
  left_distrib := fun a b c => by
    apply gf256_ext
    · rw [(gf256MulExec_halves a (gf256AddExec b c)).1]
      change gf128AsAddExec (gf128AsMulExec (gf256Lo a) (gf128AsAddExec (gf256Lo b) (gf256Lo c)))
        (gf128AsMulExec gf128AsBetaU (gf128AsMulExec (gf256Hi a) (gf128AsAddExec (gf256Hi b) (gf256Hi c)))) =
        gf128AsAddExec (gf256Lo (gf256MulExec a b)) (gf256Lo (gf256MulExec a c))
      rw [(gf256MulExec_halves a b).1, (gf256MulExec_halves a c).1,
          gf128As_left_distrib, gf128As_left_distrib, gf128As_left_distrib]
      ac_rfl
    · rw [(gf256MulExec_halves a (gf256AddExec b c)).2]
      change gf128AsAddExec
        (gf128AsAddExec (gf128AsMulExec (gf256Lo a) (gf128AsAddExec (gf256Hi b) (gf256Hi c)))
          (gf128AsMulExec (gf256Hi a) (gf128AsAddExec (gf256Lo b) (gf256Lo c))))
        (gf128AsMulExec (gf256Hi a) (gf128AsAddExec (gf256Hi b) (gf256Hi c))) =
        gf128AsAddExec (gf256Hi (gf256MulExec a b)) (gf256Hi (gf256MulExec a c))
      rw [(gf256MulExec_halves a b).2, (gf256MulExec_halves a c).2,
          gf128As_left_distrib, gf128As_left_distrib, gf128As_left_distrib]
      ac_rfl
  right_distrib := fun a b c => by
    apply gf256_ext
    · rw [(gf256MulExec_halves (gf256AddExec a b) c).1]
      change gf128AsAddExec (gf128AsMulExec (gf128AsAddExec (gf256Lo a) (gf256Lo b)) (gf256Lo c))
        (gf128AsMulExec gf128AsBetaU (gf128AsMulExec (gf128AsAddExec (gf256Hi a) (gf256Hi b)) (gf256Hi c))) =
        gf128AsAddExec (gf256Lo (gf256MulExec a c)) (gf256Lo (gf256MulExec b c))
      rw [(gf256MulExec_halves a c).1, (gf256MulExec_halves b c).1,
          gf128As_right_distrib, gf128As_right_distrib, gf128As_left_distrib]
      ac_rfl
    · rw [(gf256MulExec_halves (gf256AddExec a b) c).2]
      change gf128AsAddExec
        (gf128AsAddExec (gf128AsMulExec (gf128AsAddExec (gf256Lo a) (gf256Lo b)) (gf256Hi c))
          (gf128AsMulExec (gf128AsAddExec (gf256Hi a) (gf256Hi b)) (gf256Lo c)))
        (gf128AsMulExec (gf128AsAddExec (gf256Hi a) (gf256Hi b)) (gf256Hi c)) =
        gf128AsAddExec (gf256Hi (gf256MulExec a c)) (gf256Hi (gf256MulExec b c))
      rw [(gf256MulExec_halves a c).2, (gf256MulExec_halves b c).2,
          gf128As_right_distrib, gf128As_right_distrib, gf128As_right_distrib]
      ac_rfl

end Aurora.Exec.FieldsSoA
