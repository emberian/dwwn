module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic
public import Aurora.Prelude.BoundedXor
public import Aurora.Core.ModesAndGrades

public section
namespace Aurora.Core.ABT
open Aurora.Core

/-! ## 1. Auxiliary Operator Payloads & Second-Order `KernelOp` Signature -/

/-- Extrinsic syntactic-intersection forms (`Isect` family). -/
inductive IsectForm where
  | ty
  | ipair
  | iprojL
  | iprojR
  deriving DecidableEq, Repr, Inhabited

/-- Polarized adjoint mode shifts and `System D` sharing shifts (`Shift` family). -/
inductive ShiftAdj where
  | downPos
  | upNeg
  | downNeed
  | upConeed
  | upM0L
  | downM0L
  | upM0K
  | downM0K
  | upGM0
  | boxDeLaM
  deriving DecidableEq, Repr, Inhabited

/-- Global constant reference carrying Controlled-Unfolding seal bit and defining mode. -/
structure SymRef where
  id       : Nat
  isSealed : Bool
  mode     : AuroraMode
  deriving DecidableEq, Repr, Inhabited

/-- Binary 64-bit machine arithmetic and bitwise operators (using native `UInt64` hardware ops). -/
inductive BinPrim64 where
  | add
  | sub
  | mul
  | bitXor
  | bitAnd
  deriving DecidableEq, Repr, Inhabited

namespace BinPrim64

@[expose] def eval (op : BinPrim64) (w₁ w₂ : UInt64) : UInt64 :=
  match op with
  | .add    => w₁ + w₂
  | .sub    => w₁ - w₂
  | .mul    => w₁ * w₂
  | .bitXor => UInt64.ofBitVec (Aurora.Prelude.BoundedXor.bvXor w₁.toBitVec w₂.toBitVec)
  | .bitAnd => UInt64.ofBitVec (Aurora.Prelude.boundedAnd w₁.toBitVec w₂.toBitVec)

end BinPrim64

/-- Total 64-bit machine scalar primitives (`Prim64` family). -/
inductive PrimOp64 where
  | lit (word : UInt64)
  | bin (op : BinPrim64)
  deriving DecidableEq, Repr, Inhabited

namespace PrimOp64

@[expose] def arity : PrimOp64 → Nat
  | .lit _ => 0
  | .bin _ => 2

end PrimOp64

/-- The polarized second-order `KernelOp` binding signature of `AuroraCore`, organized into
the six orthogonal operator groups (12 core logical forms + global/scalar/certificate ports). -/
inductive KernelOp where
  -- Group 1: Stratified Universes & Globular (ω, ω)-Polygraph Cells
  | Univ    (level : Nat) (isGhostProp : Bool)
  | Hom
  | Coh     (ctxArity : Nat)
  -- Group 2: Uniform Positive Data (`GIDesc` + dependent linear catamorphism)
  | Data    (descId : Nat) (idxArity : Nat)
  | Con     (tag : Nat) (fieldArity : Nat)
  | ElimPos (pol : SysDPolarity) (branchBinders : List Nat)
  -- Group 3: Uniform Negative Computation (`CoDesc` + copatterns)
  | Codata  (coDescId : Nat) (paramArity : Nat)
  | Cocase  (armBinders : List Nat)
  | Obs     (selector : Nat) (argArity : Nat)
  -- Group 4: Zero-Cost Extrinsic Refinement (`Isect`)
  | Isect   (form : IsectForm)
  -- Group 5: Polarized Adjoint Shifts & Sequent Cut (`<prod | A : pol | x. cons>`)
  | Shift   (adj : ShiftAdj)
  | Cut     (pol : SysDPolarity)
  -- Group 6: Controlled-Unfolding Constants, Machine Scalars, & Reflective Judges
  | Const   (sym : SymRef)
  | Prim64  (prim : PrimOp64)
  | CertCut (judgeId : Nat)
  deriving DecidableEq, Repr

namespace KernelOp

/-- Explicit second-order binder valence `valence op : List Nat`:
each entry `k` in `valence op` specifies how many de Bruijn variables are newly bound in that child. -/
@[expose] def valence : KernelOp → List Nat
  | .Univ _ _ => []
  | .Hom => [0, 0, 0]
  | .Coh n => List.replicate n 0
  | .Data _ n => List.replicate n 0
  | .Con _ n => List.replicate n 0
  | .ElimPos _ brs => 0 :: 1 :: brs
  | .Codata _ n => List.replicate n 0
  | .Cocase arms => arms
  | .Obs _ n => 0 :: List.replicate n 0
  | .Isect .ty => [0, 0]
  | .Isect .ipair => [0, 0]
  | .Isect .iprojL => [0]
  | .Isect .iprojR => [0]
  | .Shift _ => [0]
  | .Cut _ => [0, 0, 1]
  | .Const _ => []
  | .Prim64 p => List.replicate p.arity 0
  | .CertCut _ => [0, 0]

/-- Compact 6-bit tag (`1..15 < 64`) stored in `CamSummary64`. -/
@[expose] def tag6 : KernelOp → UInt8
  | .Univ _ _    => 1
  | .Hom         => 2
  | .Coh _       => 3
  | .Data _ _    => 4
  | .Con _ _     => 5
  | .ElimPos _ _ => 6
  | .Codata _ _  => 7
  | .Cocase _    => 8
  | .Obs _ _     => 9
  | .Isect _     => 10
  | .Shift _     => 11
  | .Cut _       => 12
  | .Const _     => 13
  | .Prim64 _    => 14
  | .CertCut _   => 15

/-- Whether the head operator itself references a sealed global symbol. -/
@[expose] def hasSealedHead : KernelOp → Bool
  | .Const sym => sym.isSealed
  | .Univ _ _ | .Hom | .Coh _ | .Data _ _ | .Con _ _ | .ElimPos _ _
  | .Codata _ _ | .Cocase _ | .Obs _ _ | .Isect _ | .Shift _ | .Cut _
  | .Prim64 _ | .CertCut _ => false

/-- Whether the head operator itself introduces a Ghost-mode (`G`) entity. -/
@[expose] def hasGhostHead : KernelOp → Bool
  | .Univ _ isGhost => isGhost
  | .Shift adj =>
    match adj with
    | .upGM0 => true
    | .downPos | .upNeg | .downNeed | .upConeed
    | .upM0L | .downM0L | .upM0K | .downM0K | .boxDeLaM => false
  | .Const sym => sym.mode == .G
  | .Hom | .Coh _ | .Data _ _ | .Con _ _ | .ElimPos _ _
  | .Codata _ _ | .Cocase _ | .Obs _ _ | .Isect _
  | .Cut _ | .Prim64 _ | .CertCut _ => false

/-- Deterministic 64-bit payload mixer incorporating literal words, symbol IDs, modes, constructor
tags, binder-arity lists, and shift/operator discriminants into `CamSummary64.hash36` so distinct
ground literals, constants, and operators do not collide onto a constant tag hash. -/
@[expose] def payloadMix : KernelOp → UInt64
  | .Univ lvl g => UInt64.ofNat (lvl * 131 + (if g then 1 else 0))
  | .Hom => 3
  | .Coh n => UInt64.ofNat (n * 257 + 5)
  | .Data d n => UInt64.ofNat (d * 65537 + n * 17 + 7)
  | .Con tag n => UInt64.ofNat (tag * 65537 + n * 31 + 11)
  | .ElimPos pol brs =>
    let pTag : UInt64 := match pol with | .pos => 1 | .neg => 2 | .need => 3 | .coneed => 4
    brs.foldl (fun acc b => acc * 131 + UInt64.ofNat (b + 1)) (pTag * 4099)
  | .Codata c n => UInt64.ofNat (c * 65537 + n * 19 + 13)
  | .Cocase arms =>
    arms.foldl (fun acc a => acc * 131 + UInt64.ofNat (a + 1)) 17
  | .Obs sel n => UInt64.ofNat (sel * 65537 + n * 23 + 19)
  | .Isect f =>
    match f with
    | .ty => 23 | .ipair => 29 | .iprojL => 31 | .iprojR => 37
  | .Shift adj =>
    match adj with
    | .downPos => 41 | .upNeg => 43 | .downNeed => 47 | .upConeed => 53
    | .upM0L => 59 | .downM0L => 61 | .upM0K => 67 | .downM0K => 71
    | .upGM0 => 73 | .boxDeLaM => 79
  | .Cut pol =>
    match pol with | .pos => 83 | .neg => 89 | .need => 137 | .coneed => 139
  | .Const sym =>
    let modeTag : Nat := match sym.mode with | .L => 1 | .K => 2 | .M0 => 3 | .G => 4
    UInt64.ofNat (sym.id * 2654435761 + modeTag * 1009 + (if sym.isSealed then 97 else 101))
  | .Prim64 (.lit w) =>
    let m := w * 11400714819323198485
    m ^^^ (m >>> 29)
  | .Prim64 (.bin bop) =>
    match bop with
    | .add => 103 | .sub => 107 | .mul => 109 | .bitXor => 113 | .bitAnd => 127
  | .CertCut j => UInt64.ofNat (j * 131071 + 131)

end KernelOp

/-! ## 2. Intrinsically Valence-Typed Second-Order Abstract Binding Trees (`ABT`) -/

mutual
  /-- Second-order abstract binding tree over `KernelOp`: every operator node carries a
  `ScopedKids (op.valence)` child spine statically enforcing exact binder arities. -/
  inductive ABT : Type where
    | bvar (idx : Nat)
    | node (op : KernelOp) (kids : ScopedKids op.valence)

  /-- Valence-indexed child spine: `.cons k body rest` binds `k` fresh de Bruijn indices inside `body`. -/
  inductive ScopedKids : List Nat → Type where
    | nil : ScopedKids []
    | cons (k : Nat) {ks : List Nat} (body : ABT) (rest : ScopedKids ks) : ScopedKids (k :: ks)
end

/-- Map a function uniformly across direct child bodies in a `ScopedKids` spine. -/
@[expose] def mapKids (f : ABT → ABT) : {ks : List Nat} → ScopedKids ks → ScopedKids ks
  | _, .nil => .nil
  | _, .cons k body rest => .cons k (f body) (mapKids f rest)

-- Constructive structural equality on `ABT` and `ScopedKids` (`0 Classical.choice`).
mutual
  @[expose] def abtEq (a b : ABT) : Bool :=
    match a with
    | .bvar i =>
      match b with
      | .bvar j => i == j
      | .node _ _ => false
    | .node op₁ kids₁ =>
      match b with
      | .bvar _ => false
      | .node op₂ kids₂ =>
        if h : op₁ = op₂ then
          scopedKidsEq (h ▸ kids₁) kids₂
        else
          false

  @[expose] def scopedKidsEq : {ks : List Nat} → ScopedKids ks → ScopedKids ks → Bool
    | _, .nil, .nil => true
    | _, .cons _ b₁ r₁, .cons _ b₂ r₂ => abtEq b₁ b₂ && scopedKidsEq r₁ r₂
end

mutual
  theorem abtEq_refl : (t : ABT) → abtEq t t = true
    | .bvar i => Nat.beq_refl i
    | .node _ kids => by
      simp only [abtEq, ↓reduceDIte]
      exact scopedKidsEq_refl kids

  theorem scopedKidsEq_refl : {ks : List Nat} → (kids : ScopedKids ks) → scopedKidsEq kids kids = true
    | _, .nil => rfl
    | _, .cons _ b r => by
      simp only [scopedKidsEq, abtEq_refl b, scopedKidsEq_refl r, Bool.and_self]
end

mutual
  theorem eq_of_abtEq : {a b : ABT} → abtEq a b = true → a = b
    | .bvar _, .bvar _, h => congrArg ABT.bvar (Nat.eq_of_beq_eq_true h)
    | .node op₁ kids₁, .node op₂ kids₂, h => by
      if hop : op₁ = op₂ then
        subst hop
        simp only [abtEq, ↓reduceDIte] at h
        exact congrArg (ABT.node op₁) (eq_of_scopedKidsEq h)
      else
        simp [abtEq, hop] at h
    | .bvar _, .node _ _, h => by cases h
    | .node _ _, .bvar _, h => by cases h

  theorem eq_of_scopedKidsEq :
      {ks : List Nat} → {a b : ScopedKids ks} → scopedKidsEq a b = true → a = b
    | _, .nil, .nil, _ => rfl
    | _, .cons _ _ _, .cons _ _ _, h => by
      simp only [scopedKidsEq, Bool.and_eq_true] at h
      rw [eq_of_abtEq h.1, eq_of_scopedKidsEq h.2]
end

instance : BEq ABT := ⟨abtEq⟩

instance : DecidableEq ABT := fun a b =>
  if h : abtEq a b = true then
    isTrue (eq_of_abtEq h)
  else
    isFalse (fun hab => h (hab ▸ abtEq_refl a))

end Aurora.Core.ABT
end
