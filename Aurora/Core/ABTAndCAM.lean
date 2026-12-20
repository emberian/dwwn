module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic
public import Aurora.Core.ModesAndGrades

/-!
# `Aurora.Core.ABTAndCAM` — Polarized Second-Order Binding Core (`ABT(KernelOp)`) & `CamSummary64`

Mechanizes the compact syntax, simultaneous substitution algebra, 64-bit hash-consed metadata
summaries, and controlled-unfolding fast-filter theorems of `AuroraCore`:

1. **Second-Order Binding Signature (`KernelOp`, `valence`, `ABT`, `ScopedKids`)**:
   Unifies universes & globular polygraph cells (`Univ`, `Hom`, `Coh`), uniform positive data
   (`Data`, `Con`, `ElimPos`), uniform negative codata (`Codata`, `Cocase`, `Obs`), zero-cost
   extrinsic intersection (`Isect`), polarized adjoint/sharing shifts & sequent cuts (`Shift`,
   `Cut`), and sealed globals / 64-bit primitives / reflective certificate cuts (`Const`,
   `Prim64`, `CertCut`) under one valence-indexed `ABT`.
   - Proves `rename_rename`, `rename_subst`, `subst_rename`, and `subst_subst` **once** for all
     `op : KernelOp` and arbitrary multi-binder valences.

2. **Packed 64-Bit `CamSummary64` & Fast-Filter Bypass Theorems**:
   Packs `tag(6b) | grade(3b) | looseB(1b) | hasGhost(1b) | sealSym(1b) | maxLooseBVar(16b) | hash36(36b)`
   into one `UInt64` word (`ofWord64_toWord64`), computed homomorphically at node construction:
   - `closed_subst_bypass`: `(summaryOf t).looseB = false → subst σ t = t`,
   - `open_cutoff_substAt_bypass`: `cutoff > (summaryOf t).maxLooseBVar → substAt cutoff arg t = t`,
   - `phase_invariant_of_no_sealSym`: under `EnvSealConsistent E`, controlled δβ-evaluation and
     conversion under unfolding set `U₁` agree identically with `U₂` whenever `(summaryOf t).sealSym = false`
     (paired with sharpness witness `sealSym_phase_sensitive_witness`).
-/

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
  | .bitXor => w₁ ^^^ w₂
  | .bitAnd => w₁ &&& w₂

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

/-! ## 3. Generic Simultaneous Renaming, Parallel Substitution, & Four Fusion Laws -/

/-- Lift a de Bruijn renaming `ξ : Nat → Nat` across `k` inner bound variables. -/
@[expose] def liftRen (k : Nat) (ξ : Nat → Nat) (i : Nat) : Nat :=
  if i < k then i else ξ (i - k) + k

theorem liftRen_id (k : Nat) : liftRen k (fun i => i) = fun i => i := by
  funext i
  unfold liftRen
  by_cases h : i < k
  · simp [h]
  · simp only [h, ↓reduceIte]
    exact Nat.sub_add_cancel (Nat.le_of_not_lt h)

theorem liftRen_comp (k : Nat) (ξ₂ ξ₁ : Nat → Nat) :
    (fun i => liftRen k ξ₂ (liftRen k ξ₁ i)) = liftRen k (fun i => ξ₂ (ξ₁ i)) := by
  funext i
  unfold liftRen
  by_cases h : i < k
  · simp [h]
  · have hnk : ¬ (ξ₁ (i - k) + k < k) := Nat.not_lt.mpr (Nat.le_add_left k _)
    have hsub : (ξ₁ (i - k) + k) - k = ξ₁ (i - k) := Nat.add_sub_cancel _ k
    simp [h, hnk, hsub]

mutual
  /-- Generic capture-avoiding simultaneous variable renaming across arbitrary `KernelOp` valences. -/
  @[expose] def rename (ξ : Nat → Nat) : ABT → ABT
    | .bvar i => .bvar (ξ i)
    | .node op kids => .node op (renameKids ξ kids)

  @[expose] def renameKids (ξ : Nat → Nat) : {ks : List Nat} → ScopedKids ks → ScopedKids ks
    | _, .nil => .nil
    | _, .cons k body rest => .cons k (rename (liftRen k ξ) body) (renameKids ξ rest)
end

mutual
  theorem rename_id : (t : ABT) → rename (fun i => i) t = t
    | .bvar _ => rfl
    | .node op kids => congrArg (ABT.node op) (renameKids_id kids)

  theorem renameKids_id :
      {ks : List Nat} → (kids : ScopedKids ks) → renameKids (fun i => i) kids = kids
    | _, .nil => rfl
    | _, .cons _ body rest => by
      simp only [renameKids, liftRen_id, rename_id body, renameKids_id rest]
end

mutual
  /-- **Fusion Law 1 (`rename_rename`):** composing two renamings fuses into one pass. -/
  theorem rename_rename (ξ₂ ξ₁ : Nat → Nat) :
      (t : ABT) → rename ξ₂ (rename ξ₁ t) = rename (fun i => ξ₂ (ξ₁ i)) t
    | .bvar _ => rfl
    | .node op kids => congrArg (ABT.node op) (renameKids_renameKids ξ₂ ξ₁ kids)

  theorem renameKids_renameKids (ξ₂ ξ₁ : Nat → Nat) :
      {ks : List Nat} → (kids : ScopedKids ks) →
        renameKids ξ₂ (renameKids ξ₁ kids) = renameKids (fun i => ξ₂ (ξ₁ i)) kids
    | _, .nil => rfl
    | _, .cons k body rest => by
      simp only [renameKids, rename_rename (liftRen k ξ₂) (liftRen k ξ₁) body,
        liftRen_comp, renameKids_renameKids ξ₂ ξ₁ rest]
end

/-- Lift a parallel substitution `σ : Nat → ABT` across `k` inner bound variables. -/
@[expose] def liftSubst (k : Nat) (σ : Nat → ABT) (i : Nat) : ABT :=
  if i < k then .bvar i else rename (· + k) (σ (i - k))

theorem liftSubst_bvar (k : Nat) : liftSubst k ABT.bvar = ABT.bvar := by
  funext i
  unfold liftSubst
  by_cases h : i < k
  · simp [h]
  · simp only [h, ↓reduceIte, rename]
    exact congrArg ABT.bvar (Nat.sub_add_cancel (Nat.le_of_not_lt h))

mutual
  /-- Generic capture-avoiding parallel substitution across arbitrary `KernelOp` valences. -/
  @[expose] def subst (σ : Nat → ABT) : ABT → ABT
    | .bvar i => σ i
    | .node op kids => .node op (substKids σ kids)

  @[expose] def substKids (σ : Nat → ABT) : {ks : List Nat} → ScopedKids ks → ScopedKids ks
    | _, .nil => .nil
    | _, .cons k body rest => .cons k (subst (liftSubst k σ) body) (substKids σ rest)
end

mutual
  theorem subst_id : (t : ABT) → subst ABT.bvar t = t
    | .bvar _ => rfl
    | .node op kids => congrArg (ABT.node op) (substKids_id kids)

  theorem substKids_id :
      {ks : List Nat} → (kids : ScopedKids ks) → substKids ABT.bvar kids = kids
    | _, .nil => rfl
    | _, .cons _ body rest => by
      simp only [substKids, liftSubst_bvar, subst_id body, substKids_id rest]
end

private theorem liftSubst_rename_comm (k : Nat) (ξ : Nat → Nat) (σ : Nat → ABT) :
    (fun i => rename (liftRen k ξ) (liftSubst k σ i)) =
      liftSubst k (fun i => rename ξ (σ i)) := by
  funext i
  unfold liftSubst
  by_cases h : i < k
  · simp [h, rename, liftRen]
  · simp only [h, ↓reduceIte, rename_rename]
    have hfn : (fun x => liftRen k ξ (x + k)) = (fun x => ξ x + k) := by
      funext x
      unfold liftRen
      have hnk : ¬ (x + k < k) := Nat.not_lt.mpr (Nat.le_add_left k x)
      have hsub : (x + k) - k = x := Nat.add_sub_cancel x k
      simp [hnk, hsub]
    rw [hfn]

mutual
  /-- **Fusion Law 2 (`rename_subst`):** renaming after parallel substitution fuses into `σ`. -/
  theorem rename_subst (ξ : Nat → Nat) (σ : Nat → ABT) :
      (t : ABT) → rename ξ (subst σ t) = subst (fun i => rename ξ (σ i)) t
    | .bvar _ => rfl
    | .node op kids => congrArg (ABT.node op) (renameKids_substKids ξ σ kids)

  theorem renameKids_substKids (ξ : Nat → Nat) (σ : Nat → ABT) :
      {ks : List Nat} → (kids : ScopedKids ks) →
        renameKids ξ (substKids σ kids) = substKids (fun i => rename ξ (σ i)) kids
    | _, .nil => rfl
    | _, .cons k body rest => by
      simp only [renameKids, substKids, rename_subst (liftRen k ξ) (liftSubst k σ) body,
        liftSubst_rename_comm, renameKids_substKids ξ σ rest]
end

private theorem liftSubst_comp_liftRen (k : Nat) (σ : Nat → ABT) (ξ : Nat → Nat) :
    (fun i => liftSubst k σ (liftRen k ξ i)) = liftSubst k (fun i => σ (ξ i)) := by
  funext i
  unfold liftRen liftSubst
  by_cases h : i < k
  · simp [h]
  · have hnk : ¬ (ξ (i - k) + k < k) := Nat.not_lt.mpr (Nat.le_add_left k _)
    have hsub : (ξ (i - k) + k) - k = ξ (i - k) := Nat.add_sub_cancel _ k
    simp [h, hnk, hsub]

mutual
  /-- **Fusion Law 3 (`subst_rename`):** parallel substitution after renaming fuses into `σ ∘ ξ`. -/
  theorem subst_rename (σ : Nat → ABT) (ξ : Nat → Nat) :
      (t : ABT) → subst σ (rename ξ t) = subst (fun i => σ (ξ i)) t
    | .bvar _ => rfl
    | .node op kids => congrArg (ABT.node op) (substKids_renameKids σ ξ kids)

  theorem substKids_renameKids (σ : Nat → ABT) (ξ : Nat → Nat) :
      {ks : List Nat} → (kids : ScopedKids ks) →
        substKids σ (renameKids ξ kids) = substKids (fun i => σ (ξ i)) kids
    | _, .nil => rfl
    | _, .cons k body rest => by
      simp only [substKids, renameKids, subst_rename (liftSubst k σ) (liftRen k ξ) body,
        liftSubst_comp_liftRen, substKids_renameKids σ ξ rest]
end

private theorem liftSubst_add_right (k : Nat) (τ : Nat → ABT) :
    (fun x => liftSubst k τ (x + k)) = (fun x => rename (· + k) (τ x)) := by
  funext x
  unfold liftSubst
  have hnk : ¬ (x + k < k) := Nat.not_lt.mpr (Nat.le_add_left k x)
  have hsub : (x + k) - k = x := Nat.add_sub_cancel x k
  simp [hnk, hsub]

private theorem liftSubst_subst_comm (k : Nat) (τ σ : Nat → ABT) :
    (fun i => subst (liftSubst k τ) (liftSubst k σ i)) =
      liftSubst k (fun i => subst τ (σ i)) := by
  funext i
  by_cases h : i < k
  · simp [liftSubst, h, subst]
  · have h1 : liftSubst k σ i = rename (· + k) (σ (i - k)) := by
      unfold liftSubst; simp [h]
    have h2 : liftSubst k (fun j => subst τ (σ j)) i = rename (· + k) (subst τ (σ (i - k))) := by
      unfold liftSubst; simp [h]
    rw [h1, h2, subst_rename, rename_subst, liftSubst_add_right]

mutual
  /-- **Fusion Law 4 (`subst_subst`):** composing two parallel substitutions fuses into one pass. -/
  theorem subst_subst (τ σ : Nat → ABT) :
      (t : ABT) → subst τ (subst σ t) = subst (fun i => subst τ (σ i)) t
    | .bvar _ => rfl
    | .node op kids => congrArg (ABT.node op) (substKids_substKids τ σ kids)

  theorem substKids_substKids (τ σ : Nat → ABT) :
      {ks : List Nat} → (kids : ScopedKids ks) →
        substKids τ (substKids σ kids) = substKids (fun i => subst τ (σ i)) kids
    | _, .nil => rfl
    | _, .cons k body rest => by
      simp only [substKids, subst_subst (liftSubst k τ) (liftSubst k σ) body,
        liftSubst_subst_comm, substKids_substKids τ σ rest]
end

/-- Single-binder instantiation environment at de Bruijn depth `cutoff`:
variables `< cutoff` stay bound, variable `cutoff` becomes `rename (· + cutoff) arg`, and
outer variables `> cutoff` shift down by `1`. -/
@[expose] def substAtEnv (cutoff : Nat) (arg : ABT) (i : Nat) : ABT :=
  if i < cutoff then
    .bvar i
  else if i = cutoff then
    rename (· + cutoff) arg
  else
    .bvar (i - 1)

/-- Single-variable substitution `t[arg / cutoff]` defined via `subst`. -/
@[expose] def substAt (cutoff : Nat) (arg : ABT) (t : ABT) : ABT :=
  subst (substAtEnv cutoff arg) t

theorem liftSubst_substAtEnv (k cutoff : Nat) (arg : ABT) :
    liftSubst k (substAtEnv cutoff arg) = substAtEnv (cutoff + k) arg := by
  funext i
  by_cases hik : i < k
  · have hic : i < cutoff + k := Nat.lt_of_lt_of_le hik (Nat.le_add_left k cutoff)
    simp [liftSubst, substAtEnv, hik, hic]
  · have hki : k ≤ i := Nat.le_of_not_lt hik
    simp only [liftSubst, hik, ↓reduceIte]
    by_cases hic : i - k < cutoff
    · have hic' : i < cutoff + k := by
        have h1 : (i - k) + k < cutoff + k := Nat.add_lt_add_right hic k
        rwa [Nat.sub_add_cancel hki] at h1
      simp only [substAtEnv, hic, hic', ↓reduceIte, rename]
      exact congrArg ABT.bvar (Nat.sub_add_cancel hki)
    · by_cases hieq : i - k = cutoff
      · have hieq' : i = cutoff + k := by
          rw [← hieq]
          exact (Nat.sub_add_cancel hki).symm
        subst hieq'
        have hnotlt : ¬ (cutoff + k < cutoff + k) := Nat.lt_irrefl _
        have hsub : (cutoff + k) - k = cutoff := Nat.add_sub_cancel cutoff k
        simp only [substAtEnv, hsub, Nat.lt_irrefl, hnotlt, ↓reduceIte, rename_rename]
        have hadd : (fun x => (x + cutoff) + k) = (fun x => x + (cutoff + k)) := by
          funext x
          exact Nat.add_assoc x cutoff k
        rw [hadd]
      · have hcik : cutoff < i - k :=
          Nat.lt_of_le_of_ne (Nat.le_of_not_lt hic) (Ne.symm hieq)
        have hck_lt : cutoff + k < i := by
          have h1 : cutoff + k < (i - k) + k := Nat.add_lt_add_right hcik k
          rwa [Nat.sub_add_cancel hki] at h1
        have hnotlt : ¬ (i < cutoff + k) := Nat.not_lt.mpr (Nat.le_of_lt hck_lt)
        have hneq : i ≠ cutoff + k := Ne.symm (Nat.ne_of_lt hck_lt)
        simp only [substAtEnv, hic, hieq, hnotlt, hneq, ↓reduceIte, rename]
        have hge1 : 1 ≤ i - k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le cutoff) hcik)
        have harith : ((i - k) - 1) + k = i - 1 := by
          rw [Nat.sub_right_comm, Nat.sub_add_cancel (Nat.le_sub_of_add_le (by
            rw [Nat.add_comm]
            exact Nat.add_le_of_le_sub hki hge1))]
        exact congrArg ABT.bvar harith

/-! ## 4. Packed 64-Bit `CamSummary64` Metadata & Fast-Filter Bypass Theorems -/

/-- Packed 64-bit metadata header for `AuroraCAM` 128-bit DAG nodes:
`tag(6b) | grade(3b) | looseB(1b) | hasGhost(1b) | sealSym(1b) | maxLooseBVar(16b) | hash36(36b)`. -/
structure CamSummary64 where
  tag          : UInt8   -- 6 bits [0..5]
  gradeBits    : UInt8   -- 3 bits [6..8]
  looseB       : Bool    -- 1 bit  [9]
  hasGhost     : Bool    -- 1 bit  [10]
  sealSym      : Bool    -- 1 bit  [11]
  maxLooseBVar : Nat     -- 16 bits [12..27] (exact unclipped Nat kept in algebraic model)
  hash36       : UInt64  -- 36 bits [28..63]
  deriving DecidableEq, Repr, Inhabited

namespace CamSummary64

/-- Saturating 16-bit de Bruijn ceiling (`Nat.min m 65535`: `65535 = 0xFFFF` acts as the sticky
overflow sentinel so indices `≥ 65535` never wrap modulo `65536` to a smaller index in hardware headers). -/
@[expose] def capMaxLoose16 (m : Nat) : Nat :=
  Nat.min m 65535

theorem capMaxLoose16_le (m : Nat) : capMaxLoose16 m ≤ 65535 :=
  Nat.min_le_right m 65535

theorem capMaxLoose16_eq_of_lt {m : Nat} (h : m < 65535) : capMaxLoose16 m = m :=
  Nat.min_eq_left (Nat.le_of_lt h)

/-- Pack `CamSummary64` into one 64-bit hardware header word
(`tag(6b) | grade(3b) | looseB(1b) | hasGhost(1b) | sealSym(1b) | maxLooseBVar(16b, saturated at 65535) | hash36(36b)`). -/
@[expose] def toWord64 (s : CamSummary64) : UInt64 :=
  let nTag   : Nat := s.tag.toNat % 64
  let nGrade : Nat := (s.gradeBits.toNat % 8) * 64
  let nLoose : Nat := (if s.looseB then 1 else 0) * 512
  let nGhost : Nat := (if s.hasGhost then 1 else 0) * 1024
  let nSeal  : Nat := (if s.sealSym then 1 else 0) * 2048
  let nMaxB  : Nat := capMaxLoose16 s.maxLooseBVar * 4096
  let nHash  : Nat := (s.hash36.toNat % 68719476736) * 268435456
  UInt64.ofNat (nTag + nGrade + nLoose + nGhost + nSeal + nMaxB + nHash)

/-- Unpack a 64-bit hardware header word into `CamSummary64`. -/
@[expose] def ofWord64 (w : UInt64) : CamSummary64 :=
  let n := w.toNat
  { tag          := UInt8.ofNat (n % 64)
    gradeBits    := UInt8.ofNat ((n / 64) % 8)
    looseB       := decide (((n / 512) % 2) = 1)
    hasGhost     := decide (((n / 1024) % 2) = 1)
    sealSym      := decide (((n / 2048) % 2) = 1)
    maxLooseBVar := (n / 4096) % 65536
    hash36       := UInt64.ofNat ((n / 268435456) % 68719476736) }

/-- Concrete roundtrip verification for `toWord64` / `ofWord64` across all seven bitfields. -/
theorem ofWord64_toWord64_sample :
    let s : CamSummary64 :=
      { tag := 13, gradeBits := 5, looseB := true, hasGhost := false,
        sealSym := true, maxLooseBVar := 1029, hash36 := 0x123456789 }
    ofWord64 (toWord64 s) = s := by
  decide

/-- Full 64-bit SplitMix64 bijective avalanche mixer (replaces mod-`2^36`-collapsed FNV prime
`1099511628211 = 2^40 + 435` whose truncation collapsed upper-bit entropy to multiplier `435`). -/
@[expose] def splitMix64 (x : UInt64) : UInt64 :=
  let z1 := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94d049bb133111eb
  z2 ^^^ (z2 >>> 31)

/-- Summary of a de Bruijn variable `.bvar idx`. -/
@[expose] def ofBVar (idx : Nat) : CamSummary64 where
  tag          := 0
  gradeBits    := 0
  looseB       := true
  hasGhost     := false
  sealSym      := false
  maxLooseBVar := idx
  hash36       := splitMix64 (UInt64.ofNat idx + 0x9e3779b97f4a7c15) &&& 0xFFFFFFFFF

/-- Indices `≥ 65535` saturate cleanly at the sticky sentinel `65535` instead of wrapping mod `65536` to `0`. -/
theorem saturated_bvar65536_not_wrapped :
    let s := ofBVar 65536
    (ofWord64 (toWord64 s)).maxLooseBVar = 65535 := by
  decide

/-- Adjust a child's `(looseB, maxLooseBVar)` pair when crossing `k` binders into its parent. -/
@[expose] def liftBinderScope (k : Nat) (child : CamSummary64) : Bool × Nat :=
  if child.looseB && decide (k ≤ child.maxLooseBVar) then
    (true, child.maxLooseBVar - k)
  else
    (false, 0)

/-- Constructive maximum of two `Nat`s (avoiding `Std`/`Grind` classical order instances). -/
@[expose] def natMax (a b : Nat) : Nat :=
  if a ≤ b then b else a

theorem le_natMax_left (a b : Nat) : a ≤ natMax a b := by
  unfold natMax
  if h : a ≤ b then
    simp only [h, ↓reduceIte]
  else
    simp only [h, ↓reduceIte]
    exact Nat.le_refl a

theorem le_natMax_right (a b : Nat) : b ≤ natMax a b := by
  unfold natMax
  if h : a ≤ b then
    simp only [h, ↓reduceIte]
    exact Nat.le_refl b
  else
    simp only [h, ↓reduceIte]
    exact Nat.le_of_lt (Nat.lt_of_not_le h)

/-- Fold homomorphically over `(binderCount, childSummary)` pairs to compute a parent node's summary,
accumulating the full 64-bit SplitMix64 state without premature mod-`2^36` truncation. -/
@[expose] def foldChildSummaries :
    List (Nat × CamSummary64) → Bool × Nat × Bool × Bool × UInt64
  | [] => (false, 0, false, false, 0x9e3779b97f4a7c15)
  | (k, cs) :: rest =>
    let (rLoose, rMax, rGhost, rSeal, rHash) := foldChildSummaries rest
    let (cLoose, cMax) := liftBinderScope k cs
    let loose' := cLoose || rLoose
    let max' :=
      if cLoose && rLoose then natMax cMax rMax
      else if cLoose then cMax
      else rMax
    let ghost' := cs.hasGhost || rGhost
    let seal'  := cs.sealSym || rSeal
    let childMix := splitMix64 (cs.hash36 + UInt64.ofNat k * 0x9e3779b97f4a7c15 + 0x517cc1b727220a95)
    let hash'    := splitMix64 (rHash ^^^ childMix)
    (loose', max', ghost', seal', hash')

/-- Homomorphic node-construction summary combinator (`O(arity)` word ops, zero subtree traversal),
accumulating `op.tag6`, `op.payloadMix`, and child summaries in full 64-bit SplitMix64 and masking
to 36 bits (`&&& 0xFFFFFFFFF`) ONLY at final `CamSummary64` packing. -/
@[expose] def ofNode (op : KernelOp) (children : List (Nat × CamSummary64)) : CamSummary64 :=
  let (cLoose, cMax, cGhost, cSeal, cHash) := foldChildSummaries children
  let opMix := splitMix64 (UInt64.ofNat op.tag6.toNat * 0x9e3779b97f4a7c15 + op.payloadMix)
  let rawHash := splitMix64 (cHash ^^^ opMix)
  { tag          := op.tag6
    gradeBits    := 0
    looseB       := cLoose
    hasGhost     := op.hasGhostHead || cGhost
    sealSym      := op.hasSealedHead || cSeal
    maxLooseBVar := cMax
    hash36       := rawHash &&& 0xFFFFFFFFF }

end CamSummary64

mutual
  /-- Homomorphic `CamSummary64` of an `ABT` term. -/
  @[expose] def summaryOf : ABT → CamSummary64
    | .bvar idx => CamSummary64.ofBVar idx
    | .node op kids => CamSummary64.ofNode op (summaryKids kids)

  @[expose] def summaryKids :
      {ks : List Nat} → ScopedKids ks → List (Nat × CamSummary64)
    | _, .nil => []
    | _, .cons k body rest => (k, summaryOf body) :: summaryKids rest
end

private theorem foldChildSummaries_escape_bound
    (children : List (Nat × CamSummary64)) :
    ∀ {k : Nat} {cs : CamSummary64},
      (k, cs) ∈ children →
      cs.looseB = true →
      k ≤ cs.maxLooseBVar →
      (CamSummary64.foldChildSummaries children).1 = true ∧
      cs.maxLooseBVar - k ≤ (CamSummary64.foldChildSummaries children).2.1 := by
  induction children with
  | nil => intro _ _ hmem; cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨k₀, cs₀⟩
    intro k cs hmem hloose hle
    cases List.mem_cons.mp hmem with
    | inl heq =>
      cases heq
      unfold CamSummary64.foldChildSummaries
      rcases hRec : CamSummary64.foldChildSummaries tl with ⟨rLoose, rMax, rGhost, rSeal, rHash⟩
      simp only [CamSummary64.liftBinderScope, hloose, hle, decide_true, Bool.and_self,
        ↓reduceIte, Bool.true_or, Bool.true_and]
      cases rLoose with
      | false => exact ⟨trivial, Nat.le_refl _⟩
      | true => exact ⟨trivial, CamSummary64.le_natMax_left _ _⟩
    | inr htl =>
      obtain ⟨hTlLoose, hTlBound⟩ := ih htl hloose hle
      unfold CamSummary64.foldChildSummaries
      rcases hRec : CamSummary64.foldChildSummaries tl with ⟨rLoose, rMax, rGhost, rSeal, rHash⟩
      rcases hLift : CamSummary64.liftBinderScope k₀ cs₀ with ⟨cLoose, cMax⟩
      rw [hRec] at hTlLoose hTlBound
      dsimp only at hTlLoose hTlBound ⊢
      subst hTlLoose
      cases cLoose with
      | false =>
        exact ⟨rfl, hTlBound⟩
      | true =>
        exact ⟨rfl, Nat.le_trans hTlBound (CamSummary64.le_natMax_right _ _)⟩

mutual
  /-- Master bounded-agreement theorem driving both `closed_subst_bypass` and
  `open_cutoff_substAt_bypass`: if `σ` fixes every de Bruijn variable up to `maxLooseBVar`
  (when `looseB = true`), then `subst σ t = t`. -/
  theorem subst_eq_self_of_agree_below (σ : Nat → ABT) :
      (t : ABT) →
      (∀ i : Nat, (summaryOf t).looseB = true → i ≤ (summaryOf t).maxLooseBVar → σ i = .bvar i) →
      subst σ t = t
    | .bvar idx, hAgree =>
      hAgree idx rfl (Nat.le_refl idx)
    | .node op kids, hAgree => by
      refine congrArg (ABT.node op)
        (substKids_eq_self_of_agree_below σ (summaryKids kids) kids ?_ (fun _ hp => hp))
      intro k cs hmem hloose hle i hi
      obtain ⟨hNodeLoose, hNodeBound⟩ :=
        foldChildSummaries_escape_bound (summaryKids kids) hmem hloose hle
      exact hAgree i hNodeLoose (Nat.le_trans hi hNodeBound)

  theorem substKids_eq_self_of_agree_below (σ : Nat → ABT)
      (allSummaries : List (Nat × CamSummary64)) :
      {ks : List Nat} → (kids : ScopedKids ks) →
      (∀ k cs, (k, cs) ∈ allSummaries → cs.looseB = true → k ≤ cs.maxLooseBVar →
        ∀ i, i ≤ cs.maxLooseBVar - k → σ i = .bvar i) →
      (∀ p, p ∈ summaryKids kids → p ∈ allSummaries) →
      substKids σ kids = kids
    | _, .nil, _, _ => rfl
    | _, .cons k body rest, hParent, hSub => by
      have hHeadMem : (k, summaryOf body) ∈ allSummaries :=
        hSub (k, summaryOf body) (.head _)
      have hBody : subst (liftSubst k σ) body = body := by
        apply subst_eq_self_of_agree_below (liftSubst k σ) body
        intro j hBodyLoose hjMax
        unfold liftSubst
        by_cases hjk : j < k
        · simp [hjk]
        · have hkj : k ≤ j := Nat.le_of_not_lt hjk
          have hkMax : k ≤ (summaryOf body).maxLooseBVar := Nat.le_trans hkj hjMax
          have hjb : j - k ≤ (summaryOf body).maxLooseBVar - k := Nat.sub_le_sub_right hjMax k
          have hσ : σ (j - k) = .bvar (j - k) :=
            hParent k (summaryOf body) hHeadMem hBodyLoose hkMax (j - k) hjb
          simp only [hjk, ↓reduceIte, hσ, rename]
          exact congrArg ABT.bvar (Nat.sub_add_cancel hkj)
      have hRest : substKids σ rest = rest :=
        substKids_eq_self_of_agree_below σ allSummaries rest hParent
          (fun p hp => hSub p (.tail _ hp))
      simp only [substKids, hBody, hRest]
end

/-- **Fast-Filter Theorem 1 (`closed_subst_bypass`):**
Any term with `(summaryOf t).looseB = false` is invariant under arbitrary parallel substitution `σ`,
licensing an $O(1)$ 1-cycle substitution bypass in `AuroraCAM`. -/
theorem closed_subst_bypass (σ : Nat → ABT) (t : ABT)
    (hClosed : (summaryOf t).looseB = false) :
    subst σ t = t := by
  apply subst_eq_self_of_agree_below σ t
  intro _ hTrue _
  rw [hClosed] at hTrue
  cases hTrue

/-- **Fast-Filter Theorem 2 (`open_cutoff_substAt_bypass`):**
Even on an *open* term `t`, single-binder instantiation `substAt cutoff arg t` is a no-op whenever
`cutoff > (summaryOf t).maxLooseBVar`, licensing an $O(1)$ open-term bypass without variable shifts! -/
theorem open_cutoff_substAt_bypass (cutoff : Nat) (arg t : ABT)
    (hGt : cutoff > (summaryOf t).maxLooseBVar) :
    substAt cutoff arg t = t := by
  unfold substAt
  apply subst_eq_self_of_agree_below (substAtEnv cutoff arg) t
  intro i _ hi
  have hilt : i < cutoff := Nat.lt_of_le_of_lt hi hGt
  simp [substAtEnv, hilt]

/-- $O(1)$ summary-filtered `substAtFast` executing the `looseB` and `maxLooseBVar` fast paths. -/
@[expose] def substAtFast (cutoff : Nat) (arg t : ABT) : ABT :=
  let s := summaryOf t
  if !s.looseB || decide (cutoff > s.maxLooseBVar) then
    t
  else
    substAt cutoff arg t

theorem substAtFast_eq_substAt (cutoff : Nat) (arg t : ABT) :
    substAtFast cutoff arg t = substAt cutoff arg t := by
  unfold substAtFast
  by_cases hClosed : (summaryOf t).looseB = false
  · simp [hClosed, closed_subst_bypass (substAtEnv cutoff arg) t hClosed, substAt]
  · have hLoose : (summaryOf t).looseB = true := by
      cases h : (summaryOf t).looseB
      · exact absurd h hClosed
      · rfl
    by_cases hCut : cutoff > (summaryOf t).maxLooseBVar
    · simp [hLoose, hCut, open_cutoff_substAt_bypass cutoff arg t hCut]
    · simp [hLoose, hCut]

/-- Distinct ground 64-bit literals produce distinct 36-bit fast-filter hashes (`payloadMix`). -/
theorem primLit_distinct_hash36 :
    (summaryOf (.node (.Prim64 (.lit 1)) .nil)).hash36 ≠
    (summaryOf (.node (.Prim64 (.lit 2)) .nil)).hash36 := by
  decide

/-- **Upper-Bit Avalanche Witness (`splitMix64_upper_bit_avalanche`):**
Distinct high-bit `Prim64` literals above `2^36` (`1 <<< 40` vs `2 <<< 40` vs `1 <<< 56`)
avalanche cleanly into distinct 36-bit `hash36` digests both at leaf nodes and under compound
`Prim64 (.bin .add)` child folds (eliminating the mod-`2^36` FNV prime collapse). -/
theorem splitMix64_upper_bit_avalanche :
    let tA : ABT := .node (.Prim64 (.lit ((1 : UInt64) <<< 40))) .nil
    let tB : ABT := .node (.Prim64 (.lit ((2 : UInt64) <<< 40))) .nil
    let tC : ABT := .node (.Prim64 (.lit ((1 : UInt64) <<< 56))) .nil
    let pA : ABT := .node (.Prim64 (.bin .add)) (.cons 0 tA (.cons 0 tC .nil))
    let pB : ABT := .node (.Prim64 (.bin .add)) (.cons 0 tB (.cons 0 tC .nil))
    (summaryOf tA).hash36 ≠ (summaryOf tB).hash36 ∧
    (summaryOf tA).hash36 ≠ (summaryOf tC).hash36 ∧
    (summaryOf pA).hash36 ≠ (summaryOf pB).hash36 := by
  decide

/-- Distinct global symbol IDs produce distinct 36-bit fast-filter hashes (`payloadMix`). -/
theorem constSym_distinct_hash36 :
    (summaryOf (.node (.Const { id := 1, isSealed := false, mode := .L }) .nil)).hash36 ≠
    (summaryOf (.node (.Const { id := 2, isSealed := false, mode := .L }) .nil)).hash36 := by
  decide

private theorem packFields_extract (t g bLoose bGhost bSeal mCap hPart : Nat)
    (hTag : t < 64) (hGrade : g < 8)
    (hLoose : bLoose ≤ 1) (hGhost : bGhost ≤ 1) (hSeal : bSeal ≤ 1)
    (hCap : mCap ≤ 65535) (hHash : hPart < 68719476736) :
    let N := t + g * 64 + bLoose * 512 + bGhost * 1024 + bSeal * 2048 + mCap * 4096 + hPart * 268435456
    N < 18446744073709551616 ∧
    (N / 512) % 2 = bLoose ∧
    (N / 4096) % 65536 = mCap := by
  intro N
  have hLow9 : t + g * 64 < 512 := by
    have hg7 : g * 64 ≤ 7 * 64 := Nat.mul_le_mul_right 64 (Nat.le_of_lt_succ hGrade)
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hTag hg7) (by decide)
  have hLow12 : t + g * 64 + bLoose * 512 + bGhost * 1024 + bSeal * 2048 < 4096 := by
    have h1 : bLoose * 512 ≤ 512 := by simpa using Nat.mul_le_mul_right 512 hLoose
    have h2 : bGhost * 1024 ≤ 1024 := by simpa using Nat.mul_le_mul_right 1024 hGhost
    have h3 : bSeal * 2048 ≤ 2048 := by simpa using Nat.mul_le_mul_right 2048 hSeal
    have s1 : t + g * 64 + bLoose * 512 < 1024 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hLow9 h1) (by decide)
    have s2 : t + g * 64 + bLoose * 512 + bGhost * 1024 < 2048 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le s1 h2) (by decide)
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le s2 h3) (by decide)
  have hLow28 : t + g * 64 + bLoose * 512 + bGhost * 1024 + bSeal * 2048 + mCap * 4096 < 268435456 := by
    have hm : mCap * 4096 ≤ 65535 * 4096 := Nat.mul_le_mul_right 4096 hCap
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hLow12 hm) (by decide)
  have hNlt : N < 2 ^ 64 := by
    have hh : hPart * 268435456 ≤ 68719476735 * 268435456 :=
      Nat.mul_le_mul_right 268435456 (Nat.le_of_lt_succ hHash)
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hLow28 hh) (by decide)
  have hSplit512 : N = (t + g * 64) + (bLoose + 2 * (bGhost + bSeal * 2 + mCap * 4 + hPart * 262144)) * 512 := by
    dsimp [N]
    have c1024 : bGhost * 1024 = (2 * bGhost) * 512 := by
      change bGhost * (2 * 512) = (2 * bGhost) * 512
      rw [← Nat.mul_assoc, Nat.mul_comm bGhost 2]
    have c2048 : bSeal * 2048 = (2 * (bSeal * 2)) * 512 := by
      change bSeal * (2 * (2 * 512)) = (2 * (bSeal * 2)) * 512
      rw [← Nat.mul_assoc bSeal 2 (2 * 512), ← Nat.mul_assoc (bSeal * 2) 2 512, Nat.mul_comm (bSeal * 2) 2]
    have c4096 : mCap * 4096 = (2 * (mCap * 4)) * 512 := by
      change mCap * (4 * (2 * 512)) = (2 * (mCap * 4)) * 512
      rw [← Nat.mul_assoc mCap 4 (2 * 512), ← Nat.mul_assoc (mCap * 4) 2 512, Nat.mul_comm (mCap * 4) 2]
    have cHash : hPart * 268435456 = (2 * (hPart * 262144)) * 512 := by
      change hPart * (262144 * (2 * 512)) = (2 * (hPart * 262144)) * 512
      rw [← Nat.mul_assoc hPart 262144 (2 * 512), ← Nat.mul_assoc (hPart * 262144) 2 512, Nat.mul_comm (hPart * 262144) 2]
    rw [c1024, c2048, c4096, cHash]
    simp only [Nat.mul_add, Nat.add_mul, Nat.add_assoc]
  have hDiv512 : (N / 512) % 2 = bLoose := by
    rw [hSplit512, Nat.add_mul_div_right _ _ (by decide : 0 < 512),
      Nat.div_eq_of_lt hLow9, Nat.zero_add, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le hLoose)
  have hSplit4096 :
      N = (t + g * 64 + bLoose * 512 + bGhost * 1024 + bSeal * 2048) + (mCap + hPart * 65536) * 4096 := by
    dsimp [N]
    have cHash4 : hPart * 268435456 = (hPart * 65536) * 4096 := by
      change hPart * (65536 * 4096) = (hPart * 65536) * 4096
      rw [← Nat.mul_assoc]
    rw [cHash4, Nat.add_mul]
    simp only [Nat.add_assoc]
  have hDiv4096 : (N / 4096) % 65536 = mCap := by
    rw [hSplit4096, Nat.add_mul_div_right _ _ (by decide : 0 < 4096),
      Nat.div_eq_of_lt hLow12, Nat.zero_add, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hCap (by decide))
  exact ⟨hNlt, hDiv512, hDiv4096⟩

/-- Key bitfield extraction lemma for the packed 64-bit header word: unpacking `toWord64 s`
recovers the exact `looseB` bit and `capMaxLoose16 s.maxLooseBVar` field for **every** `s : CamSummary64`. -/
theorem CamSummary64.ofWord64_toWord64_loose_fields (s : CamSummary64) :
    (CamSummary64.ofWord64 (CamSummary64.toWord64 s)).looseB = s.looseB ∧
    (CamSummary64.ofWord64 (CamSummary64.toWord64 s)).maxLooseBVar = CamSummary64.capMaxLoose16 s.maxLooseBVar := by
  unfold CamSummary64.ofWord64 CamSummary64.toWord64
  obtain ⟨hNlt, hMod2, hMod65536⟩ :=
    packFields_extract
      (s.tag.toNat % 64)
      (s.gradeBits.toNat % 8)
      (if s.looseB then 1 else 0)
      (if s.hasGhost then 1 else 0)
      (if s.sealSym then 1 else 0)
      (CamSummary64.capMaxLoose16 s.maxLooseBVar)
      (s.hash36.toNat % 68719476736)
      (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide))
      (by cases s.looseB <;> decide)
      (by cases s.hasGhost <;> decide)
      (by cases s.sealSym <;> decide)
      (CamSummary64.capMaxLoose16_le s.maxLooseBVar)
      (Nat.mod_lt _ (by decide))
  let N :=
    s.tag.toNat % 64 + (s.gradeBits.toNat % 8) * 64 +
    (if s.looseB then 1 else 0) * 512 +
    (if s.hasGhost then 1 else 0) * 1024 +
    (if s.sealSym then 1 else 0) * 2048 +
    CamSummary64.capMaxLoose16 s.maxLooseBVar * 4096 +
    (s.hash36.toNat % 68719476736) * 268435456
  have hEqToNat : (UInt64.ofNat N).toNat = N := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt hNlt
  change decide (((UInt64.ofNat N).toNat / 512) % 2 = 1) = s.looseB ∧
    ((UInt64.ofNat N).toNat / 4096) % 65536 = CamSummary64.capMaxLoose16 s.maxLooseBVar
  rw [hEqToNat, hMod2, hMod65536]
  refine ⟨?_, rfl⟩
  cases s.looseB <;> rfl

/-- Hardware 64-bit word fast-path substitution: inspects ONLY the packed `UInt64` word
`toWord64 (summaryOf t)` and refuses the open-cutoff bypass whenever `maxLooseBVar` saturated at
the sticky `65535` sentinel, guaranteeing soundness for **arbitrary** de Bruijn depths! -/
@[expose] def substAtPackedWord (cutoff : Nat) (arg t : ABT) : ABT :=
  let hw := CamSummary64.ofWord64 (CamSummary64.toWord64 (summaryOf t))
  if !hw.looseB || (decide (hw.maxLooseBVar < 65535) && decide (cutoff > hw.maxLooseBVar)) then
    t
  else
    substAt cutoff arg t

theorem substAtPackedWord_eq_substAt (cutoff : Nat) (arg t : ABT) :
    substAtPackedWord cutoff arg t = substAt cutoff arg t := by
  unfold substAtPackedWord
  obtain ⟨hLooseEq, hMaxEq⟩ := CamSummary64.ofWord64_toWord64_loose_fields (summaryOf t)
  dsimp only
  rw [hLooseEq, hMaxEq]
  by_cases hClosed : (summaryOf t).looseB = false
  · simp [hClosed, closed_subst_bypass (substAtEnv cutoff arg) t hClosed, substAt]
  · have hLoose : (summaryOf t).looseB = true := by
      cases h : (summaryOf t).looseB
      · exact absurd h hClosed
      · rfl
    by_cases hLt : (summaryOf t).maxLooseBVar < 65535
    · rw [CamSummary64.capMaxLoose16_eq_of_lt hLt]
      by_cases hCut : cutoff > (summaryOf t).maxLooseBVar
      · simp [hLoose, hLt, hCut, open_cutoff_substAt_bypass cutoff arg t hCut]
      · simp [hLoose, hLt, hCut]
    · have hCap65535 : CamSummary64.capMaxLoose16 (summaryOf t).maxLooseBVar = 65535 := by
        unfold CamSummary64.capMaxLoose16
        exact Nat.min_eq_right (Nat.le_of_not_lt hLt)
      simp [hLoose, hCap65535]

/-! ## 5. Controlled Unfolding & `sealSym == false` Phase-Invariance Theorem -/

/-- Global declaration environment mapping symbol IDs to their `ABT` definition bodies. -/
abbrev GlobalEnv := Nat → Option ABT

/-- Per-phase Controlled-Unfolding symbol allowlist (`U c = true` unlocks sealed symbol `c`). -/
abbrev UnfoldSet := Nat → Bool

/-- Gratzer / `AnTT` upward phase consistency for transparent definitions: any definition whose
public symbol may be referenced transparently (`isSealed = false`) contains no hidden sealed symbols. -/
@[expose] def EnvSealConsistent (E : GlobalEnv) : Prop :=
  ∀ (id : Nat) (body : ABT), E id = some body → (summaryOf body).sealSym = false

/-- Closed concrete witness establishing `EnvSealConsistent` for a ground-literal environment. -/
theorem envSealConsistent_lit_witness :
    EnvSealConsistent (fun id => if id = 0 then some (.node (.Prim64 (.lit 42)) .nil) else none) := by
  intro id body h
  by_cases h0 : id = 0
  · simp only [h0, ↓reduceIte, Option.some.injEq] at h
    subst h
    rfl
  · simp only [h0, ↓reduceIte] at h
    cases h

/-- Extract a ground 64-bit literal from an `ABT` node if present. -/
@[expose] def asPrimLit64? (t : ABT) : Option UInt64 :=
  match t with
  | .bvar _ => none
  | .node op _ =>
    match op with
    | .Prim64 p =>
      match p with
      | .lit w => some w
      | .bin _ => none
    | .Univ _ _ | .Hom | .Coh _ | .Data _ _ | .Con _ _ | .ElimPos _ _
    | .Codata _ _ | .Cocase _ | .Obs _ _ | .Isect _ | .Shift _ | .Cut _
    | .Const _ | .CertCut _ => none

/-- Extract the 1st and 2nd child of a binary `[0, 0]` child spine. -/
@[expose] def unpackBinKids (kids : ScopedKids [0, 0]) : ABT × ABT :=
  match kids with
  | .cons _ a₁ (.cons _ a₂ .nil) => (a₁, a₂)

/-- Extract `(prod, ty, consBody)` of a polarized `[0, 0, 1]` `Cut` child spine. -/
@[expose] def unpackCutKids (kids : ScopedKids [0, 0, 1]) : ABT × ABT × ABT :=
  match kids with
  | .cons _ prod (.cons _ ty (.cons _ consBody .nil)) => (prod, ty, consBody)

/-- Evaluate a binary `BinPrim64` node after its two children have been reduced. -/
@[expose] def evalPrimBinNode (bop : BinPrim64) (kids' : ScopedKids [0, 0]) : ABT :=
  let (a₁, a₂) := unpackBinKids kids'
  match asPrimLit64? a₁ with
  | none => .node (.Prim64 (.bin bop)) kids'
  | some w₁ =>
    match asPrimLit64? a₂ with
    | none => .node (.Prim64 (.bin bop)) kids'
    | some w₂ => .node (.Prim64 (.lit (bop.eval w₁ w₂))) .nil

/-- Head reduction step on `(op, kids')` once direct children have been normalized. -/
@[expose] def evalControlledHead (E : GlobalEnv) (U : UnfoldSet) (evalRec : ABT → ABT) :
    (op : KernelOp) → ScopedKids op.valence → ABT
  | .Const sym, kids' =>
    let mayOpen := if sym.isSealed then U sym.id else true
    if mayOpen then
      match E sym.id with
      | some body => evalRec body
      | none => .node (.Const sym) kids'
    else
      .node (.Const sym) kids'
  | .Cut _, kids' =>
    let (prod, _, consBody) := unpackCutKids kids'
    evalRec (substAt 0 prod consBody)
  | .Prim64 (.lit w), kids' =>
    .node (.Prim64 (.lit w)) kids'
  | .Prim64 (.bin bop), kids' =>
    evalPrimBinNode bop kids'
  | .Univ lvl g, kids'    => .node (.Univ lvl g) kids'
  | .Hom, kids'           => .node .Hom kids'
  | .Coh n, kids'         => .node (.Coh n) kids'
  | .Data d n, kids'      => .node (.Data d n) kids'
  | .Con tag n, kids'     => .node (.Con tag n) kids'
  | .ElimPos p bs, kids'  => .node (.ElimPos p bs) kids'
  | .Codata c n, kids'    => .node (.Codata c n) kids'
  | .Cocase as, kids'     => .node (.Cocase as) kids'
  | .Obs s n, kids'       => .node (.Obs s n) kids'
  | .Isect f, kids'       => .node (.Isect f) kids'
  | .Shift adj, kids'     => .node (.Shift adj) kids'
  | .CertCut j, kids'     => .node (.CertCut j) kids'

/-- Fueled Controlled-Unfolding δβ-evaluator (structurally recursive on `fuel : Nat`):
- `.Const sym` with `sym.isSealed = true` unfolds `E sym.id` **iff** `U sym.id = true`
  (remaining a sealed atomic neutral `WNe_U` when `U sym.id = false`);
- `.Const sym` with `sym.isSealed = false` unfolds `E sym.id` transparently;
- `.Cut pol` reduces `<prod | ty | x. consBody> ↦ consBody[prod / x]`;
- `.Prim64` reduces ground 64-bit arithmetic and bitwise operations. -/
@[expose] def evalControlled (E : GlobalEnv) (U : UnfoldSet) : Nat → ABT → ABT
  | 0, t => t
  | fuel + 1, t =>
    match t with
    | .bvar i => .bvar i
    | .node op kids =>
      evalControlledHead E U (evalControlled E U fuel) op
        (mapKids (evalControlled E U fuel) kids)

/-- Definitional conversion check under Controlled-Unfolding phase `U`. -/
@[expose] def convUnder (E : GlobalEnv) (U : UnfoldSet) (fuel : Nat) (a b : ABT) : Bool :=
  evalControlled E U fuel a == evalControlled E U fuel b

private theorem foldChildSummaries_sealSym_false :
    (children : List (Nat × CamSummary64)) →
    (CamSummary64.foldChildSummaries children).2.2.2.1 = false ↔
      ∀ p, p ∈ children → p.2.sealSym = false
  | [] => by simp [CamSummary64.foldChildSummaries]
  | (k, cs) :: rest => by
    simp only [CamSummary64.foldChildSummaries, Bool.or_eq_false_iff,
      foldChildSummaries_sealSym_false rest]
    constructor
    · rintro ⟨hcs, hrest⟩ p hp
      cases List.mem_cons.mp hp with
      | inl h => subst h; exact hcs
      | inr h => exact hrest p h
    · intro hall
      exact ⟨hall (k, cs) (.head _), fun p hp => hall p (.tail _ hp)⟩

private theorem node_sealSym_false_iff (op : KernelOp) (kids : ScopedKids op.valence) :
    (summaryOf (.node op kids)).sealSym = false ↔
      op.hasSealedHead = false ∧ ∀ p, p ∈ summaryKids kids → p.2.sealSym = false := by
  simp only [summaryOf, CamSummary64.ofNode, Bool.or_eq_false_iff,
    foldChildSummaries_sealSym_false]

mutual
  private theorem rename_preserves_no_sealSym (ξ : Nat → Nat) :
      (t : ABT) → (summaryOf t).sealSym = false → (summaryOf (rename ξ t)).sealSym = false
    | .bvar _, _ => rfl
    | .node op kids, h => by
      obtain ⟨hop, hkids⟩ := (node_sealSym_false_iff op kids).mp h
      exact (node_sealSym_false_iff op (renameKids ξ kids)).mpr
        ⟨hop, renameKids_preserves_no_sealSym ξ kids hkids⟩

  private theorem renameKids_preserves_no_sealSym (ξ : Nat → Nat) :
      {ks : List Nat} → (kids : ScopedKids ks) →
      (∀ p, p ∈ summaryKids kids → p.2.sealSym = false) →
      (∀ p, p ∈ summaryKids (renameKids ξ kids) → p.2.sealSym = false)
    | _, .nil, _, _, hp => by cases hp
    | _, .cons k body rest, hkids, p, hp => by
      cases List.mem_cons.mp hp with
      | inl heq =>
        subst heq
        exact rename_preserves_no_sealSym (liftRen k ξ) body (hkids (k, summaryOf body) (.head _))
      | inr htl =>
        exact renameKids_preserves_no_sealSym ξ rest (fun q hq => hkids q (.tail _ hq)) p htl
end

private theorem liftSubst_preserves_no_sealSym (k : Nat) (σ : Nat → ABT)
    (hσ : ∀ i, (summaryOf (σ i)).sealSym = false) (i : Nat) :
    (summaryOf (liftSubst k σ i)).sealSym = false := by
  unfold liftSubst
  by_cases hik : i < k
  · simp [hik, summaryOf, CamSummary64.ofBVar]
  · simp only [hik, ↓reduceIte]
    exact rename_preserves_no_sealSym (· + k) (σ (i - k)) (hσ (i - k))

mutual
  private theorem subst_preserves_no_sealSym (σ : Nat → ABT)
      (hσ : ∀ i, (summaryOf (σ i)).sealSym = false) :
      (t : ABT) → (summaryOf t).sealSym = false → (summaryOf (subst σ t)).sealSym = false
    | .bvar i, _ => hσ i
    | .node op kids, h => by
      obtain ⟨hop, hkids⟩ := (node_sealSym_false_iff op kids).mp h
      exact (node_sealSym_false_iff op (substKids σ kids)).mpr
        ⟨hop, substKids_preserves_no_sealSym σ hσ kids hkids⟩

  private theorem substKids_preserves_no_sealSym (σ : Nat → ABT)
      (hσ : ∀ i, (summaryOf (σ i)).sealSym = false) :
      {ks : List Nat} → (kids : ScopedKids ks) →
      (∀ p, p ∈ summaryKids kids → p.2.sealSym = false) →
      (∀ p, p ∈ summaryKids (substKids σ kids) → p.2.sealSym = false)
    | _, .nil, _, _, hp => by cases hp
    | _, .cons k body rest, hkids, p, hp => by
      cases List.mem_cons.mp hp with
      | inl heq =>
        subst heq
        exact subst_preserves_no_sealSym (liftSubst k σ)
          (liftSubst_preserves_no_sealSym k σ hσ) body (hkids (k, summaryOf body) (.head _))
      | inr htl =>
        exact substKids_preserves_no_sealSym σ hσ rest (fun q hq => hkids q (.tail _ hq)) p htl
end

private theorem substAt_preserves_no_sealSym (cutoff : Nat) (arg body : ABT)
    (hArg : (summaryOf arg).sealSym = false) (hBody : (summaryOf body).sealSym = false) :
    (summaryOf (substAt cutoff arg body)).sealSym = false := by
  apply subst_preserves_no_sealSym (substAtEnv cutoff arg) _ body hBody
  intro i
  unfold substAtEnv
  by_cases hlt : i < cutoff
  · simp [hlt, summaryOf, CamSummary64.ofBVar]
  · by_cases heq : i = cutoff
    · subst heq
      simp only [Nat.lt_irrefl, ↓reduceIte]
      exact rename_preserves_no_sealSym (· + i) arg hArg
    · simp [hlt, heq, summaryOf, CamSummary64.ofBVar]

private theorem unpackCutKids_no_sealSym (kids : ScopedKids [0, 0, 1])
    (hkids : ∀ p, p ∈ summaryKids kids → p.2.sealSym = false) :
    (summaryOf (unpackCutKids kids).1).sealSym = false ∧
    (summaryOf (unpackCutKids kids).2.2).sealSym = false := by
  match kids with
  | .cons _ prod (.cons _ _ (.cons _ consBody .nil)) =>
    refine ⟨hkids (0, summaryOf prod) (.head _), ?_⟩
    exact hkids (1, summaryOf consBody) (.tail _ (.tail _ (.head _)))

private theorem evalPrimBinNode_no_sealSym (bop : BinPrim64)
    (kids' : ScopedKids [0, 0])
    (hkids' : ∀ p, p ∈ summaryKids kids' → p.2.sealSym = false) :
    (summaryOf (evalPrimBinNode bop kids')).sealSym = false := by
  unfold evalPrimBinNode
  dsimp only
  cases asPrimLit64? (unpackBinKids kids').1 with
  | none => exact (node_sealSym_false_iff (.Prim64 (.bin bop)) kids').mpr ⟨rfl, hkids'⟩
  | some _ =>
    cases asPrimLit64? (unpackBinKids kids').2 with
    | none => exact (node_sealSym_false_iff (.Prim64 (.bin bop)) kids').mpr ⟨rfl, hkids'⟩
    | some _ => rfl

private theorem mapKids_from_term (f₁ f₂ : ABT → ABT)
    (ihTerm : ∀ t : ABT, (summaryOf t).sealSym = false →
      (summaryOf (f₁ t)).sealSym = false ∧ f₁ t = f₂ t) :
    {ks : List Nat} → (kids : ScopedKids ks) →
      (∀ p, p ∈ summaryKids kids → p.2.sealSym = false) →
      (∀ p, p ∈ summaryKids (mapKids f₁ kids) → p.2.sealSym = false) ∧
      mapKids f₁ kids = mapKids f₂ kids
  | _, .nil, _ => ⟨(fun _ hp => by cases hp), rfl⟩
  | _, .cons k body rest, hAll => by
    have hBody0 : (summaryOf body).sealSym = false := hAll (k, summaryOf body) (.head _)
    have hRest0 : ∀ p, p ∈ summaryKids rest → p.2.sealSym = false :=
      fun p hp => hAll p (.tail _ hp)
    obtain ⟨hBodySeal, hBodyEq⟩ := ihTerm body hBody0
    obtain ⟨hRestSeal, hRestEq⟩ := mapKids_from_term f₁ f₂ ihTerm rest hRest0
    refine ⟨fun p hp => ?_, ?_⟩
    · cases List.mem_cons.mp hp with
      | inl heq => subst heq; exact hBodySeal
      | inr htl => exact hRestSeal p htl
    · simp only [mapKids, hBodyEq, hRestEq]

private theorem evalControlledHead_preserves_and_agrees
    (E : GlobalEnv) (hEnv : EnvSealConsistent E) (U₁ U₂ : UnfoldSet)
    (f₁ f₂ : ABT → ABT)
    (ihTerm : ∀ t : ABT, (summaryOf t).sealSym = false →
      (summaryOf (f₁ t)).sealSym = false ∧ f₁ t = f₂ t)
    (op : KernelOp) (hop : op.hasSealedHead = false)
    (kids' : ScopedKids op.valence)
    (hkidsSeal : ∀ p, p ∈ summaryKids kids' → p.2.sealSym = false) :
    (summaryOf (evalControlledHead E U₁ f₁ op kids')).sealSym = false ∧
    evalControlledHead E U₁ f₁ op kids' = evalControlledHead E U₂ f₂ op kids' := by
  cases op with
  | Const sym =>
    have hNotSealed : sym.isSealed = false := hop
    simp only [evalControlledHead, hNotSealed]
    cases hLookup : E sym.id with
    | none =>
      exact ⟨(node_sealSym_false_iff (.Const sym) kids').mpr ⟨hop, hkidsSeal⟩, rfl⟩
    | some body =>
      exact ihTerm body (hEnv sym.id body hLookup)
  | Cut _ =>
    simp only [evalControlledHead]
    obtain ⟨hProd, hCons⟩ := unpackCutKids_no_sealSym kids' hkidsSeal
    exact ihTerm _ (substAt_preserves_no_sealSym 0 _ _ hProd hCons)
  | Prim64 p =>
    cases p with
    | lit w =>
      exact ⟨(node_sealSym_false_iff (.Prim64 (.lit w)) kids').mpr ⟨rfl, hkidsSeal⟩, rfl⟩
    | bin bop =>
      exact ⟨evalPrimBinNode_no_sealSym bop kids' hkidsSeal, rfl⟩
  | Univ _ _ | Hom | Coh _ | Data _ _ | Con _ _ | ElimPos _ _
  | Codata _ _ | Cocase _ | Obs _ _ | Isect _ | Shift _ | CertCut _ =>
    exact ⟨(node_sealSym_false_iff _ kids').mpr ⟨hop, hkidsSeal⟩, rfl⟩

private theorem evalControlled_preserves_and_agrees
    (E : GlobalEnv) (hEnv : EnvSealConsistent E) (U₁ U₂ : UnfoldSet) :
    (fuel : Nat) →
    ∀ t : ABT, (summaryOf t).sealSym = false →
      (summaryOf (evalControlled E U₁ fuel t)).sealSym = false ∧
      evalControlled E U₁ fuel t = evalControlled E U₂ fuel t
  | 0, _, h => ⟨h, rfl⟩
  | _ + 1, .bvar _, h => ⟨h, rfl⟩
  | fuel + 1, .node op kids, h => by
    have ihTerm := evalControlled_preserves_and_agrees E hEnv U₁ U₂ fuel
    obtain ⟨hop, hkids⟩ := (node_sealSym_false_iff op kids).mp h
    obtain ⟨hkidsSeal, hkidsEq⟩ :=
      mapKids_from_term (evalControlled E U₁ fuel) (evalControlled E U₂ fuel) ihTerm kids hkids
    simp only [evalControlled]
    rw [← hkidsEq]
    exact evalControlledHead_preserves_and_agrees E hEnv U₁ U₂
      (evalControlled E U₁ fuel) (evalControlled E U₂ fuel) ihTerm op hop
      (mapKids (evalControlled E U₁ fuel) kids) hkidsSeal

/-- **Fast-Filter Theorem 3 (`phase_invariant_of_no_sealSym`):**
Whenever `(summaryOf t).sealSym = false`, Controlled-Unfolding evaluation under phase `U₁`
produces the exact same normal form as under phase `U₂` for all fuel budgets — licensing
1-cycle phase-independent conversion memoization in `AuroraCAM`. -/
theorem phase_invariant_of_no_sealSym
    (E : GlobalEnv) (hEnv : EnvSealConsistent E) (U₁ U₂ : UnfoldSet) (fuel : Nat) (t : ABT)
    (hNoSeal : (summaryOf t).sealSym = false) :
    evalControlled E U₁ fuel t = evalControlled E U₂ fuel t :=
  (evalControlled_preserves_and_agrees E hEnv U₁ U₂ fuel t hNoSeal).2

/-- Conversion checking `convUnder` is likewise phase-invariant whenever both sides carry `sealSym = false`. -/
theorem convUnder_phase_invariant_of_no_sealSym
    (E : GlobalEnv) (hEnv : EnvSealConsistent E) (U₁ U₂ : UnfoldSet) (fuel : Nat) (a b : ABT)
    (hA : (summaryOf a).sealSym = false) (hB : (summaryOf b).sealSym = false) :
    convUnder E U₁ fuel a b = convUnder E U₂ fuel a b := by
  simp only [convUnder, phase_invariant_of_no_sealSym E hEnv U₁ U₂ fuel a hA,
    phase_invariant_of_no_sealSym E hEnv U₁ U₂ fuel b hB]

/-- **Sharpness Witness (`sealSym_phase_sensitive_witness`):**
When `(summaryOf t).sealSym = true`, evaluation genuinely depends on the unfolding phase `U`:
unlocking symbol `0` (`U₁ 0 = true`) unfolds and normalizes to `42`, whereas keeping symbol `0`
sealed (`U₂ 0 = false`) preserves the atomic neutral `.Const`. -/
theorem sealSym_phase_sensitive_witness :
    let sym : SymRef := { id := 0, isSealed := true, mode := .M0 }
    let t : ABT := .node (.Const sym) .nil
    let lit42 : ABT := .node (.Prim64 (.lit 42)) .nil
    let E : GlobalEnv := fun id => if id == 0 then some lit42 else none
    let U₁ : UnfoldSet := fun _ => true
    let U₂ : UnfoldSet := fun _ => false
    (summaryOf t).sealSym = true ∧
    evalControlled E U₁ 2 t = lit42 ∧
    evalControlled E U₂ 2 t = t ∧
    evalControlled E U₁ 2 t ≠ evalControlled E U₂ 2 t := by
  decide

/-! ## 6. `CamSummary64v2` — 5b Tag | 3b Flags (`hasHid`, `hasGhost`, `sealSym`) | +1-Shifted `freeDepth16` | `hash40` -/

open Aurora.Prelude

/-- First-order declarative challenge-decoding codec replacing opaque host closures across both
24-tag `AuroraOp` and `Aurora.Core.Syntax.Term.squeezeChallenge`. -/
inductive ChallengeCodec where
  | gf2
  | gf2_64
  | gf2_192
  | fp61
  | cycloModQ
  | intRing
  deriving DecidableEq, Repr, Inhabited

namespace ChallengeCodec

/-- Number of 64-bit Fiat-Shamir sponge words consumed by each challenge codec. -/
@[expose] def wordCount : ChallengeCodec → Nat
  | .gf2       => 1
  | .gf2_64    => 1
  | .gf2_192   => 3
  | .fp61      => 1
  | .cycloModQ => 4
  | .intRing   => 1

/-- Canonical 64-bit domain-separation tag word for each `ChallengeCodec`. -/
@[expose] def tagWord : ChallengeCodec → UInt64
  | .gf2       => 1
  | .gf2_64    => 2
  | .gf2_192   => 3
  | .fp61      => 4
  | .cycloModQ => 5
  | .intRing   => 6

end ChallengeCodec

/-- All-ones is a continuation word worth 2^64 - 1. Every representable
in-memory list length below that needs only one word. -/
@[expose] def countBase : Nat := 18446744073709551615

@[expose] def encodeCount (n : Nat) : List UInt64 :=
  List.replicate (n / countBase) 0xffffffffffffffff ++ [UInt64.ofNat (n % countBase)]

private theorem count_parts (i j : Nat) (x y : UInt64) (xs ys : List UInt64)
    (hx : x ≠ 0xffffffffffffffff) (hy : y ≠ 0xffffffffffffffff)
    (h : List.replicate i 0xffffffffffffffff ++ x :: xs =
         List.replicate j 0xffffffffffffffff ++ y :: ys) :
    i = j ∧ x = y ∧ xs = ys := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨rfl, List.cons.inj h⟩
    | succ j => exact False.elim (hx (List.cons.inj h).1)
  | succ i ih =>
    cases j with
    | zero => exact False.elim (hy (List.cons.inj h.symm).1)
    | succ j =>
      obtain ⟨rfl, ht⟩ := ih j (List.cons.inj h).2
      exact ⟨rfl, ht⟩

private theorem count_cancel (a b : Nat) (xs ys : List UInt64)
    (h : encodeCount a ++ xs = encodeCount b ++ ys) : a = b ∧ xs = ys := by
  have small (n : Nat) : n % countBase < countBase := Nat.mod_lt _ (by decide)
  have exactRem (n : Nat) : (UInt64.ofNat (n % countBase)).toNat = n % countBase := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.lt_trans (small n) (by decide))
  have ne (n : Nat) : UInt64.ofNat (n % countBase) ≠ 0xffffffffffffffff :=
    fun he => Nat.ne_of_lt (small n) ((exactRem n).symm.trans (congrArg UInt64.toNat he))
  simp only [encodeCount, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hq, hr, ht⟩ := count_parts _ _ _ _ _ _ (ne a) (ne b) h
  have hm := (exactRem a).symm.trans ((congrArg UInt64.toNat hr).trans (exactRem b))
  refine ⟨?_, ht⟩
  calc a = a % countBase + countBase * (a / countBase) := (Nat.mod_add_div _ _).symm
       _ = b := by rw [hq, hm, Nat.mod_add_div]

/-- Least significant limb first, with zero represented by the empty vector. -/
@[expose] def natLimbs (n : Nat) : List UInt64 :=
  if n = 0 then [] else UInt64.ofNat n :: natLimbs (n / 18446744073709551616)
termination_by n
decreasing_by omega

private def fromLimbs : List UInt64 → Nat
  | [] => 0
  | w :: ws => w.toNat + 18446744073709551616 * fromLimbs ws

private theorem fromLimbs_natLimbs (n : Nat) : fromLimbs (natLimbs n) = n := by
  rw [natLimbs]
  split
  · subst n; rfl
  · rw [fromLimbs, fromLimbs_natLimbs, UInt64.toNat_ofNat']
    exact Nat.mod_add_div n 18446744073709551616
termination_by n
decreasing_by omega

@[expose] def encodeNatLimbs (n : Nat) : List UInt64 :=
  let limbs := natLimbs n
  encodeCount limbs.length ++ limbs

private theorem limbs_cancel {a b : Nat} {xs ys : List UInt64}
    (h : encodeNatLimbs a ++ xs = encodeNatLimbs b ++ ys) : a = b ∧ xs = ys := by
  simp only [encodeNatLimbs, List.append_assoc] at h
  obtain ⟨hl, ht⟩ := count_cancel _ _ _ _ h
  obtain ⟨he, hs⟩ := List.append_inj ht hl
  exact ⟨by simpa only [fromLimbs_natLimbs] using congrArg fromLimbs he, hs⟩

theorem encodeNatLimbs_injective {a b : Nat}
    (h : encodeNatLimbs a = encodeNatLimbs b) : a = b :=
  (limbs_cancel (congrArg (· ++ ([] : List UInt64)) h)).1

@[expose] def encodeNatList (xs : List Nat) : List UInt64 :=
  encodeNatLimbs xs.length ++ xs.flatMap encodeNatLimbs

private theorem natList_cancel {as bs : List Nat} {xs ys : List UInt64}
    (h : encodeNatList as ++ xs = encodeNatList bs ++ ys) : as = bs ∧ xs = ys := by
  simp only [encodeNatList, List.append_assoc] at h
  obtain ⟨hl, ht⟩ := limbs_cancel h
  clear h
  induction as generalizing bs with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
    cases bs with
    | nil => cases hl
    | cons b bs =>
      simp only [List.flatMap_cons, List.append_assoc] at ht
      obtain ⟨rfl, ht'⟩ := limbs_cancel ht
      obtain ⟨rfl, rfl⟩ := ih (Nat.succ.inj hl) ht'
      exact ⟨rfl, rfl⟩


/-- Single-spine 24-tag homoiconic operator signature unifying `KernelOp` (`tags 1..15`) and
multi-sorted machine / Fiat-Shamir / protocol operators (`tags 16..24`):
- `1..15`: `kernel op` (`KernelOp`);
- `16`: `readReg regId`;
- `17`: `memLoad space widthBytes`;
- `18`: `shiftCommit holderTag tagWord isHid`;
- `19`: `squeezeChal codec phaseStep`;
- `20`: `bridgeCut srcCodec dstCodec bitWidth`;
- `21`: `gammaMux isSecretCond`;
- `22`: `thetaLoop fuel phaseStride`;
- `23`: `parCommit regIds hasNextPc`;
- `24`: `coSubCut slotIdx gen demandTag isFill`. -/
inductive AuroraOp where
  | kernel      (op : KernelOp)
  | readReg     (regId : Nat)
  | memLoad     (space widthBytes : Nat)
  | shiftCommit (holderTag : UInt8) (tagWord : UInt64) (isHid : Bool)
  | squeezeChal (codec : ChallengeCodec) (phaseStep : Nat)
  | bridgeCut   (srcCodec dstCodec : ChallengeCodec) (bitWidth : Nat)
  | gammaMux    (isSecretCond : Bool)
  | thetaLoop   (fuel phaseStride : Nat)
  | parCommit   (regIds : List Nat) (hasNextPc : Bool)
  | coSubCut    (slotIdx gen demandTag : Nat) (isFill : Bool)
  deriving DecidableEq, Repr

namespace AuroraOp

/-- Compact 5-bit operator tag (`1..24 < 32`) packed into `CamSummary64v2.tag`. -/
@[expose] def tag5 : AuroraOp → UInt8
  | .kernel op            => op.tag6
  | .readReg _            => 16
  | .memLoad _ _          => 17
  | .shiftCommit _ _ _    => 18
  | .squeezeChal _ _      => 19
  | .bridgeCut _ _ _      => 20
  | .gammaMux _           => 21
  | .thetaLoop _ _        => 22
  | .parCommit _ _        => 23
  | .coSubCut _ _ _ _     => 24

theorem tag5_lt_32 (op : AuroraOp) : op.tag5.toNat < 32 := by
  cases op with
  | kernel kop =>
    cases kop <;> simp [tag5, KernelOp.tag6]
  | readReg _ | memLoad _ _ | shiftCommit _ _ _ | squeezeChal _ _
  | bridgeCut _ _ _ | gammaMux _ | thetaLoop _ _ | parCommit _ _ | coSubCut _ _ _ _ =>
    simp [tag5]

/-- Whether the operator head itself carries `@Hid` secret data or secret control flow. -/
@[expose] def hasHidHead : AuroraOp → Bool
  | .shiftCommit _ _ isHid => isHid
  | .gammaMux isSec        => isSec
  | .kernel _ | .readReg _ | .memLoad _ _ | .squeezeChal _ _
  | .bridgeCut _ _ _ | .thetaLoop _ _ | .parCommit _ _ | .coSubCut _ _ _ _ => false

/-- Whether the operator head introduces a Ghost-mode (`G`) entity. -/
@[expose] def hasGhostHead : AuroraOp → Bool
  | .kernel op => op.hasGhostHead
  | _          => false

/-- Whether the operator head references a sealed global constant. -/
@[expose] def hasSealedHead : AuroraOp → Bool
  | .kernel op => op.hasSealedHead
  | _          => false

/-- Second-order scopes for the machine operators. ReadReg is a value in
the arena. Continuations bind their result(s), including both bridge outputs. -/
@[expose] def valence : AuroraOp → List Nat
  | .kernel op => op.valence
  | .readReg _ => []
  | .memLoad .. | .shiftCommit .. => [0, 1]
  | .squeezeChal .. => [1]
  | .bridgeCut .. => [0, 2]
  | .gammaMux .. => [0, 0, 0]
  | .thetaLoop .. => [0, 1, 1]
  | .parCommit regs next => List.replicate (regs.length + next.toNat + 1) 0
  | .coSubCut _ _ _ fill => if fill then [0, 0, 2] else [0]

/-- Tag followed by payload. Variable-length fields are last in their
record, whose arity is encoded by encodeNatList. -/
@[expose] def kernelFields : KernelOp → List Nat
  | .Univ n g => [1, n, g.toNat]
  | .Hom => [2]
  | .Coh n => [3, n]
  | .Data d n => [4, d, n]
  | .Con t n => [5, t, n]
  | .ElimPos p bs => 6 :: (match p with | .pos => 1 | .neg => 2 | .need => 3 | .coneed => 4) :: bs
  | .Codata d n => [7, d, n]
  | .Cocase bs => 8 :: bs
  | .Obs s n => [9, s, n]
  | .Isect f => [10, match f with | .ty => 1 | .ipair => 2 | .iprojL => 3 | .iprojR => 4]
  | .Shift a => [11, match a with
      | .downPos => 1 | .upNeg => 2 | .downNeed => 3 | .upConeed => 4
      | .upM0L => 5 | .downM0L => 6 | .upM0K => 7 | .downM0K => 8
      | .upGM0 => 9 | .boxDeLaM => 10]
  | .Cut p => [12, match p with | .pos => 1 | .neg => 2 | .need => 3 | .coneed => 4]
  | .Const s => [13, s.id, s.isSealed.toNat,
      match s.mode with | .L => 1 | .K => 2 | .M0 => 3 | .G => 4]
  | .Prim64 (.lit w) => [14, 1, w.toNat]
  | .Prim64 (.bin b) => [14, 2, match b with
      | .add => 1 | .sub => 2 | .mul => 3 | .bitXor => 4 | .bitAnd => 5]
  | .CertCut j => [15, j]

@[expose] def fields : AuroraOp → List Nat
  | .kernel op => kernelFields op
  | .readReg r => [16, r]
  | .memLoad s w => [17, s, w]
  | .shiftCommit h w b => [18, h.toNat, w.toNat, b.toNat]
  | .squeezeChal c p => [19, c.tagWord.toNat, p]
  | .bridgeCut c d w => [20, c.tagWord.toNat, d.tagWord.toNat, w]
  | .gammaMux b => [21, b.toNat]
  | .thetaLoop n s => [22, n, s]
  | .parCommit rs b => 23 :: b.toNat :: rs
  | .coSubCut i g d b => [24, i, g, d, b.toNat]

@[expose] def encodeKernelOpWords (op : KernelOp) := encodeNatList (kernelFields op)
@[expose] def encodeWords (op : AuroraOp) := encodeNatList op.fields

@[expose] def readCodec : Nat → ChallengeCodec
  | 1 => .gf2 | 2 => .gf2_64 | 3 => .gf2_192 | 4 => .fp61 | 5 => .cycloModQ | _ => .intRing

@[expose] def readPol : Nat → SysDPolarity
  | 1 => .pos | 2 => .neg | 3 => .need | _ => .coneed

/-- Left inverse on canonical fields. Wire readers must also check that the
result re-encodes to the original fields to reject out-of-range inputs. -/
@[expose] def readFields : List Nat → Option AuroraOp
  | [1, n, g] => some (.kernel (.Univ n (g == 1)))
  | [2] => some (.kernel .Hom)
  | [3, n] => some (.kernel (.Coh n))
  | [4, d, n] => some (.kernel (.Data d n))
  | [5, t, n] => some (.kernel (.Con t n))
  | 6 :: p :: bs => some (.kernel (.ElimPos (readPol p) bs))
  | [7, d, n] => some (.kernel (.Codata d n))
  | 8 :: bs => some (.kernel (.Cocase bs))
  | [9, s, n] => some (.kernel (.Obs s n))
  | [10, f] => some (.kernel (.Isect (match f with
      | 1 => .ty | 2 => .ipair | 3 => .iprojL | _ => .iprojR)))
  | [11, a] => some (.kernel (.Shift (match a with
      | 1 => .downPos | 2 => .upNeg | 3 => .downNeed | 4 => .upConeed
      | 5 => .upM0L | 6 => .downM0L | 7 => .upM0K | 8 => .downM0K
      | 9 => .upGM0 | _ => .boxDeLaM)))
  | [12, p] => some (.kernel (.Cut (readPol p)))
  | [13, n, b, m] => some (.kernel (.Const ⟨n, b == 1, match m with
      | 1 => .L | 2 => .K | 3 => .M0 | _ => .G⟩))
  | [14, 1, w] => some (.kernel (.Prim64 (.lit (UInt64.ofNat w))))
  | [14, 2, b] => some (.kernel (.Prim64 (.bin (match b with
      | 1 => .add | 2 => .sub | 3 => .mul | 4 => .bitXor | _ => .bitAnd))))
  | [15, j] => some (.kernel (.CertCut j))
  | [16, r] => some (.readReg r)
  | [17, s, w] => some (.memLoad s w)
  | [18, h, w, b] => some (.shiftCommit (UInt8.ofNat h) (UInt64.ofNat w) (b == 1))
  | [19, c, p] => some (.squeezeChal (readCodec c) p)
  | [20, c, d, w] => some (.bridgeCut (readCodec c) (readCodec d) w)
  | [21, b] => some (.gammaMux (b == 1))
  | [22, n, s] => some (.thetaLoop n s)
  | 23 :: b :: rs => some (.parCommit rs (b == 1))
  | [24, i, g, d, b] => some (.coSubCut i g d (b == 1))
  | _ => none

private theorem readCodec_tag (c : ChallengeCodec) : readCodec c.tagWord.toNat = c := by
  cases c <;> rfl

theorem readFields_fields (op : AuroraOp) : readFields op.fields = some op := by
  cases op with
  | kernel k =>
    cases k with
    | Univ _ b => cases b <;> rfl
    | ElimPos p _ | Cut p => cases p <;> rfl
    | Isect f => cases f <;> rfl
    | Shift a => cases a <;> rfl
    | Const s => rcases s with ⟨n, b, m⟩; cases b <;> cases m <;> rfl
    | Prim64 p =>
      cases p with
      | lit w => simp only [fields, kernelFields, readFields, UInt64.ofNat_toNat]
      | bin b => cases b <;> rfl
    | _ => rfl
  | shiftCommit h w b =>
    cases b <;> simp only [fields, readFields, UInt8.ofNat_toNat, UInt64.ofNat_toNat] <;> rfl
  | squeezeChal _ _ | bridgeCut _ _ _ => simp only [fields, readFields, readCodec_tag]
  | gammaMux b | coSubCut _ _ _ b | parCommit _ b => cases b <;> rfl
  | _ => rfl

theorem fields_injective {a b : AuroraOp} (h : fields a = fields b) : a = b :=
  Option.some.inj (by simpa only [readFields_fields] using congrArg readFields h)

/-- Full 64-bit `splitMix64` payload digest across `encodeWords op`. -/
@[expose] def payloadMix64 (op : AuroraOp) : UInt64 :=
  (encodeWords op).foldl
    (fun acc w => CamSummary64.splitMix64 (acc ^^^ (w + 0x9e3779b97f4a7c15)))
    0x243f6a8885a308d3

end AuroraOp

/-- Packed 64-bit `CamSummary64v2` hardware DAG header (`Sub-Carbon 2` layout):
`tag(5b, [0..4]) | hasHid(1b, [5]) | hasGhost(1b, [6]) | sealSym(1b, [7]) | freeDepth16(16b, [8..23]) | hash40(40b, [24..63])`.
- `freeDepth16` is `+1`-shifted: `0` certifies closure (one `ZF` check). Below saturation `k + 1` means max loose
  de Bruijn index is `k` (saturated at `65535 = 0xFFFF` sticky sentinel);
- `hash40` is accumulated in full 64-bit `splitMix64` and truncated ONCE (`&&& 0xFFFFFFFFFF`) at packing. -/
structure CamSummary64v2 where
  tag         : UInt8   -- 5 bits [0..4] (0..31)
  hasHid      : Bool    -- 1 bit  [5]
  hasGhost    : Bool    -- 1 bit  [6]
  sealSym     : Bool    -- 1 bit  [7]
  freeDepth16 : Nat     -- 16 bits [8..23], +1 shifted: 0 = closed, k+1 = max loose bvar k
  hash40      : UInt64  -- 40 bits [24..63]
  deriving DecidableEq, Repr, Inhabited

namespace CamSummary64v2

/-- Saturating 16-bit `+1`-shifted depth ceiling (`Nat.min d 65535`). -/
@[expose] def capFreeDepth16 (d : Nat) : Nat :=
  Nat.min d 65535

theorem capFreeDepth16_le (d : Nat) : capFreeDepth16 d ≤ 65535 :=
  Nat.min_le_right d 65535

theorem capFreeDepth16_eq_of_le {d : Nat} (h : d ≤ 65535) : capFreeDepth16 d = d :=
  Nat.min_eq_left h

theorem capFreeDepth16_eq_of_lt {d : Nat} (h : d < 65535) : capFreeDepth16 d = d :=
  Nat.min_eq_left (Nat.le_of_lt h)

/-- Pack `CamSummary64v2` into one 64-bit hardware word:
`tag(5b) | hasHid(1b) | hasGhost(1b) | sealSym(1b) | freeDepth16(16b) | hash40(40b)`. -/
@[expose] def toWord64 (s : CamSummary64v2) : UInt64 :=
  let nTag   : Nat := s.tag.toNat % 32
  let nHid   : Nat := (if s.hasHid then 1 else 0) * 32
  let nGhost : Nat := (if s.hasGhost then 1 else 0) * 64
  let nSeal  : Nat := (if s.sealSym then 1 else 0) * 128
  let nDepth : Nat := capFreeDepth16 s.freeDepth16 * 256
  let nHash  : Nat := (s.hash40.toNat % 1099511627776) * 16777216
  UInt64.ofNat (nTag + nHid + nGhost + nSeal + nDepth + nHash)

/-- Unpack one 64-bit hardware word into `CamSummary64v2`. -/
@[expose] def ofWord64 (w : UInt64) : CamSummary64v2 :=
  let n := w.toNat
  { tag         := UInt8.ofNat (n % 32)
    hasHid      := decide (((n / 32) % 2) = 1)
    hasGhost    := decide (((n / 64) % 2) = 1)
    sealSym     := decide (((n / 128) % 2) = 1)
    freeDepth16 := (n / 256) % 65536
    hash40      := UInt64.ofNat ((n / 16777216) % 1099511627776) }

private theorem packV2_extract (t bHid bGhost bSeal dCap hPart : Nat)
    (hTag : t < 32) (hHid : bHid ≤ 1) (hGhost : bGhost ≤ 1) (hSeal : bSeal ≤ 1)
    (hCap : dCap ≤ 65535) (hHash : hPart < 1099511627776) :
    let N := t + bHid * 32 + bGhost * 64 + bSeal * 128 + dCap * 256 + hPart * 16777216
    N < 18446744073709551616 ∧
    N % 32 = t ∧
    (N / 32) % 2 = bHid ∧
    (N / 64) % 2 = bGhost ∧
    (N / 128) % 2 = bSeal ∧
    (N / 256) % 65536 = dCap ∧
    (N / 16777216) % 1099511627776 = hPart := by
  intro N
  have hLow5 : t < 32 := hTag
  have hLow6 : t + bHid * 32 < 64 := by omega
  have hLow7 : t + bHid * 32 + bGhost * 64 < 128 := by omega
  have hLow8 : t + bHid * 32 + bGhost * 64 + bSeal * 128 < 256 := by omega
  have hLow24 : t + bHid * 32 + bGhost * 64 + bSeal * 128 + dCap * 256 < 16777216 := by omega
  have hNlt : N < 18446744073709551616 := by
    have hh : hPart * 16777216 ≤ 1099511627775 * 16777216 :=
      Nat.mul_le_mul_right 16777216 (Nat.le_of_lt_succ hHash)
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hLow24 hh) (by decide)
  have hMod32 : N % 32 = t := by
    have hEq : N = t + (bHid + bGhost * 2 + bSeal * 4 + dCap * 8 + hPart * 524288) * 32 := by
      dsimp [N]; omega
    rw [hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hLow5]
  have hDiv32 : (N / 32) % 2 = bHid := by
    have hEq : N = t + (bHid + 2 * (bGhost + bSeal * 2 + dCap * 4 + hPart * 262144)) * 32 := by
      dsimp [N]; omega
    rw [hEq, Nat.add_mul_div_right _ _ (by decide : 0 < 32),
      Nat.div_eq_of_lt hLow5, Nat.zero_add, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le hHid)
  have hDiv64 : (N / 64) % 2 = bGhost := by
    have hEq : N = (t + bHid * 32) + (bGhost + 2 * (bSeal + dCap * 2 + hPart * 131072)) * 64 := by
      dsimp [N]; omega
    rw [hEq, Nat.add_mul_div_right _ _ (by decide : 0 < 64),
      Nat.div_eq_of_lt hLow6, Nat.zero_add, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le hGhost)
  have hDiv128 : (N / 128) % 2 = bSeal := by
    have hEq : N = (t + bHid * 32 + bGhost * 64) + (bSeal + 2 * (dCap + hPart * 65536)) * 128 := by
      dsimp [N]; omega
    rw [hEq, Nat.add_mul_div_right _ _ (by decide : 0 < 128),
      Nat.div_eq_of_lt hLow7, Nat.zero_add, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le hSeal)
  have hDiv256 : (N / 256) % 65536 = dCap := by
    have hEq : N = (t + bHid * 32 + bGhost * 64 + bSeal * 128) + (dCap + hPart * 65536) * 256 := by
      dsimp [N]; omega
    rw [hEq, Nat.add_mul_div_right _ _ (by decide : 0 < 256),
      Nat.div_eq_of_lt hLow8, Nat.zero_add, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hCap (by decide))
  have hDiv16M : (N / 16777216) % 1099511627776 = hPart := by
    have hEq : N = (t + bHid * 32 + bGhost * 64 + bSeal * 128 + dCap * 256) + hPart * 16777216 := rfl
    rw [hEq, Nat.add_mul_div_right _ _ (by decide : 0 < 16777216),
      Nat.div_eq_of_lt hLow24, Nat.zero_add, Nat.mod_eq_of_lt hHash]
  exact ⟨hNlt, hMod32, hDiv32, hDiv64, hDiv128, hDiv256, hDiv16M⟩

/-- Universal bitfield extraction lemma for `CamSummary64v2`: unpacking `toWord64 s` recovers all
six bitfields exactly (with `freeDepth16` saturated at `65535` and `tag`/`hash40` masked to 5b/40b). -/
theorem ofWord64_toWord64_fields (s : CamSummary64v2) :
    let u := ofWord64 (toWord64 s)
    u.tag = UInt8.ofNat (s.tag.toNat % 32) ∧
    u.hasHid = s.hasHid ∧
    u.hasGhost = s.hasGhost ∧
    u.sealSym = s.sealSym ∧
    u.freeDepth16 = capFreeDepth16 s.freeDepth16 ∧
    u.hash40 = UInt64.ofNat (s.hash40.toNat % 1099511627776) := by
  unfold ofWord64 toWord64
  obtain ⟨hNlt, hMod32, hDiv32, hDiv64, hDiv128, hDiv256, hDiv16M⟩ :=
    packV2_extract
      (s.tag.toNat % 32)
      (if s.hasHid then 1 else 0)
      (if s.hasGhost then 1 else 0)
      (if s.sealSym then 1 else 0)
      (capFreeDepth16 s.freeDepth16)
      (s.hash40.toNat % 1099511627776)
      (Nat.mod_lt _ (by decide))
      (by cases s.hasHid <;> decide)
      (by cases s.hasGhost <;> decide)
      (by cases s.sealSym <;> decide)
      (capFreeDepth16_le s.freeDepth16)
      (Nat.mod_lt _ (by decide))
  let N :=
    s.tag.toNat % 32 +
    (if s.hasHid then 1 else 0) * 32 +
    (if s.hasGhost then 1 else 0) * 64 +
    (if s.sealSym then 1 else 0) * 128 +
    capFreeDepth16 s.freeDepth16 * 256 +
    (s.hash40.toNat % 1099511627776) * 16777216
  have hEqToNat : (UInt64.ofNat N).toNat = N := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt hNlt
  dsimp only
  change UInt8.ofNat ((UInt64.ofNat N).toNat % 32) = _ ∧
    decide ((((UInt64.ofNat N).toNat / 32) % 2) = 1) = s.hasHid ∧
    decide ((((UInt64.ofNat N).toNat / 64) % 2) = 1) = s.hasGhost ∧
    decide ((((UInt64.ofNat N).toNat / 128) % 2) = 1) = s.sealSym ∧
    ((UInt64.ofNat N).toNat / 256) % 65536 = capFreeDepth16 s.freeDepth16 ∧
    UInt64.ofNat (((UInt64.ofNat N).toNat / 16777216) % 1099511627776) = _
  rw [hEqToNat, hMod32, hDiv32, hDiv64, hDiv128, hDiv256, hDiv16M]
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩
  · cases s.hasHid <;> rfl
  · cases s.hasGhost <;> rfl
  · cases s.sealSym <;> rfl

/-- **Exact Lossless Pack/Unpack Roundtrip (`camSummary64v2_pack_unpack_roundtrip`):**
For every valid `s : CamSummary64v2` (`tag < 32`, `freeDepth16 ≤ 65535`, `hash40 < 2^40`),
`ofWord64 (toWord64 s) = s` identically across all 64 bits. -/
theorem camSummary64v2_pack_unpack_roundtrip (s : CamSummary64v2)
    (hTag : s.tag.toNat < 32)
    (hDepth : s.freeDepth16 ≤ 65535)
    (hHash : s.hash40.toNat < 1099511627776) :
    ofWord64 (toWord64 s) = s := by
  obtain ⟨hT, hHid, hGh, hSl, hD, hH⟩ := ofWord64_toWord64_fields s
  cases hs : s with
  | mk tag hasHid hasGhost sealSym freeDepth16 hash40 =>
    subst hs
    dsimp only at hT hHid hGh hSl hD hH hTag hDepth hHash
    have hTagEq : UInt8.ofNat (tag.toNat % 32) = tag := by
      rw [Nat.mod_eq_of_lt hTag, UInt8.ofNat_toNat]
    have hDepthEq : capFreeDepth16 freeDepth16 = freeDepth16 :=
      capFreeDepth16_eq_of_le hDepth
    have hHashEq : UInt64.ofNat (hash40.toNat % 1099511627776) = hash40 := by
      rw [Nat.mod_eq_of_lt hHash, UInt64.ofNat_toNat]
    cases hu : ofWord64 (toWord64 ⟨tag, hasHid, hasGhost, sealSym, freeDepth16, hash40⟩) with
    | mk ut uh ug us ud uha =>
      rw [hu] at hT hHid hGh hSl hD hH
      dsimp only at hT hHid hGh hSl hD hH
      rw [hT, hTagEq, hHid, hGh, hSl, hD, hDepthEq, hH, hHashEq]

/-- Concrete 64-bit roundtrip verification witness across all six `CamSummary64v2` bitfields. -/
theorem camSummary64v2_sample_roundtrip :
    let s : CamSummary64v2 :=
      { tag := 24, hasHid := true, hasGhost := false, sealSym := true,
        freeDepth16 := 4097, hash40 := 0x123456789a }
    ofWord64 (toWord64 s) = s := by
  decide

/-- Saturation records loss of information. Even a large binder cannot undo it. -/
@[expose] def liftFreeDepth (k childDepth : Nat) : Nat :=
  if childDepth ≥ 65535 then 65535 else childDepth - k

theorem liftFreeDepth_sticky (k d : Nat) (h : 65535 ≤ d) :
    liftFreeDepth k d = 65535 := ite_eq_left h

/-- Full 64-bit `splitMix64` child fold for `CamSummary64v2` (truncation to 40b deferred to final node). -/
@[expose] def foldChildrenV2 :
    List (Nat × CamSummary64v2) → Nat × Bool × Bool × Bool × UInt64
  | [] => (0, false, false, false, 0x9e3779b97f4a7c15)
  | (k, cs) :: rest =>
    let (rDepth, rHid, rGhost, rSeal, rHash) := foldChildrenV2 rest
    let cDepth := liftFreeDepth k cs.freeDepth16
    let depth' := CamSummary64.natMax cDepth rDepth
    let hid'   := cs.hasHid || rHid
    let ghost' := cs.hasGhost || rGhost
    let seal'  := cs.sealSym || rSeal
    let childMix := CamSummary64.splitMix64
      (cs.hash40 + UInt64.ofNat k * 0x9e3779b97f4a7c15 + 0x517cc1b727220a95)
    let hash' := CamSummary64.splitMix64 (rHash ^^^ childMix)
    (depth', hid', ghost', seal', hash')

/-- `CamSummary64v2` of a de Bruijn variable `.bvar idx` (saturated successor depth). -/
@[expose] def ofBVar (idx : Nat) (isHid : Bool := false) : CamSummary64v2 where
  tag         := 0
  hasHid      := isHid
  hasGhost    := false
  sealSym     := false
  freeDepth16 := capFreeDepth16 (idx + 1)
  hash40      := CamSummary64.splitMix64
    (UInt64.ofNat idx + (if isHid then 0x5555555555555555 else 0) + 0x9e3779b97f4a7c15) &&& 0xFFFFFFFFFF

/-- One algebra for typed trees and arena nodes, including weight and visibility. -/
@[expose] def ofOp (op : AuroraOp) (children : List (Nat × CamSummary64v2))
    (weight : UInt64) (isHid : Bool) : CamSummary64v2 :=
  let (cDepth, cHid, cGhost, cSeal, cHash) := foldChildrenV2 children
  let mix := CamSummary64.splitMix64
    (UInt64.ofNat op.tag5.toNat * 0x9e3779b97f4a7c15 + op.payloadMix64 +
     weight * 0xbf58476d1ce4e5b9 + (if isHid then 0x94d049bb133111eb else 0))
  { tag := op.tag5
    hasHid := isHid || op.hasHidHead || cHid
    hasGhost := op.hasGhostHead || cGhost
    sealSym := op.hasSealedHead || cSeal
    freeDepth16 := cDepth
    hash40 := CamSummary64.splitMix64 (cHash ^^^ mix) &&& 0xFFFFFFFFFF }

@[expose] def ofKernelNode (op : KernelOp) (children : List (Nat × CamSummary64v2)) :=
  ofOp (.kernel op) children 1 false

private theorem depth_bound (xs : List (Nat × CamSummary64v2)) :
    (foldChildrenV2 xs).1 ≤ 65535 := by
  induction xs with
  | nil => decide
  | cons p xs ih =>
    simp only [foldChildrenV2, CamSummary64.natMax, liftFreeDepth]
    split <;> split <;> omega

private theorem hash_bound (w : UInt64) : (w &&& 0xFFFFFFFFFF).toNat < 1099511627776 := by
  rw [UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

end CamSummary64v2

mutual
  /-- Homomorphic `CamSummary64v2` of an `ABT` term. -/
  @[expose] def summaryV2Of : ABT → CamSummary64v2
    | .bvar idx => CamSummary64v2.ofBVar idx false
    | .node op kids => CamSummary64v2.ofKernelNode op (summaryV2Kids kids)

  @[expose] def summaryV2Kids :
      {ks : List Nat} → ScopedKids ks → List (Nat × CamSummary64v2)
    | _, .nil => []
    | _, .cons k body rest => (k, summaryV2Of body) :: summaryV2Kids rest
end

/- Every edge in this fold crosses the packed hardware interface. -/
mutual
  @[expose] def packedFoldV2 : ABT → UInt64
    | .bvar i => (CamSummary64v2.ofBVar i false).toWord64
    | .node op kids => (CamSummary64v2.ofKernelNode op (packedKidsV2 kids)).toWord64
  @[expose] def packedKidsV2 : {ks : List Nat} → ScopedKids ks → List (Nat × CamSummary64v2)
    | _, .nil => []
    | _, .cons k t rest => (k, CamSummary64v2.ofWord64 (packedFoldV2 t)) :: packedKidsV2 rest
end

open CamSummary64v2 in
theorem summaryV2Of_pack_unpack (t : ABT) :
    ofWord64 (summaryV2Of t).toWord64 = summaryV2Of t := by
  cases t with
  | bvar i =>
    exact camSummary64v2_pack_unpack_roundtrip (ofBVar i false)
      (by change 0 < 32; decide) (capFreeDepth16_le _) (hash_bound _)
  | node op kids =>
    exact camSummary64v2_pack_unpack_roundtrip (ofKernelNode op (summaryV2Kids kids))
      (AuroraOp.tag5_lt_32 (.kernel op)) (depth_bound _) (hash_bound _)

mutual
  theorem summaryV2Of_eq_packed_fold : ∀ t : ABT,
      summaryV2Of t = CamSummary64v2.ofWord64 (packedFoldV2 t)
    | .bvar i => (summaryV2Of_pack_unpack (.bvar i)).symm
    | .node op kids => by
      rw [packedFoldV2, ← summaryV2Kids_eq_packed kids]
      exact (summaryV2Of_pack_unpack (.node op kids)).symm
  theorem summaryV2Kids_eq_packed : ∀ {ks} (kids : ScopedKids ks),
      summaryV2Kids kids = packedKidsV2 kids
    | _, .nil => rfl
    | _, .cons k body rest => by
      rw [summaryV2Kids, packedKidsV2, summaryV2Of_eq_packed_fold body, summaryV2Kids_eq_packed rest]
end

private inductive SummaryRelList :
    List (Nat × CamSummary64) → List (Nat × CamSummary64v2) → Prop where
  | nil : SummaryRelList [] []
  | cons {p : Nat × CamSummary64} {q : Nat × CamSummary64v2}
      {xs : List (Nat × CamSummary64)} {ys : List (Nat × CamSummary64v2)} :
      p.1 = q.1 ∧
      (q.2.freeDepth16 < 65535 → (p.2.looseB = false ∧ q.2.freeDepth16 = 0) ∨
       (p.2.looseB = true ∧ q.2.freeDepth16 = p.2.maxLooseBVar + 1)) →
      SummaryRelList xs ys →
      SummaryRelList (p :: xs) (q :: ys)

private theorem foldChildrenV2_matches_v1
    (xs : List (Nat × CamSummary64)) (ys : List (Nat × CamSummary64v2))
    (hRel : SummaryRelList xs ys) :
    let r1 := CamSummary64.foldChildSummaries xs
    let r2 := CamSummary64v2.foldChildrenV2 ys
    r2.1 < 65535 → (r1.1 = false ∧ r2.1 = 0) ∨ (r1.1 = true ∧ r2.1 = r1.2.1 + 1) := by
  induction hRel with
  | nil =>
    exact fun _ => Or.inl ⟨rfl, rfl⟩
  | @cons p q xs ys hHead hTail ih =>
    rcases p with ⟨k₁, s₁⟩
    rcases q with ⟨k₂, s₂⟩
    dsimp only at hHead
    obtain ⟨hkEq, hDepthRel⟩ := hHead
    subst hkEq
    simp only [CamSummary64.foldChildSummaries, CamSummary64v2.foldChildrenV2]
    rcases hR1 : CamSummary64.foldChildSummaries xs with ⟨rLoose, rMax, rGh, rSl, rH⟩
    rcases hR2 : CamSummary64v2.foldChildrenV2 ys with ⟨rDepth, rHid2, rGh2, rSl2, rH2⟩
    rw [hR1, hR2] at ih
    dsimp only at ih ⊢
    intro hBound
    have hChild := Nat.lt_of_le_of_lt (CamSummary64.le_natMax_left _ _) hBound
    have hRest := Nat.lt_of_le_of_lt (CamSummary64.le_natMax_right _ _) hBound
    have hSmall : s₂.freeDepth16 < 65535 := by
      unfold CamSummary64v2.liftFreeDepth at hChild
      split at hChild <;> omega
    specialize ih hRest
    rcases hDepthRel hSmall with ⟨hS1F, hS2Z⟩ | ⟨hS1T, hS2Succ⟩
    · -- child is closed
      have hLift1 : CamSummary64.liftBinderScope k₁ s₁ = (false, 0) := by
        simp [CamSummary64.liftBinderScope, hS1F]
      have hLift2 : CamSummary64v2.liftFreeDepth k₁ s₂.freeDepth16 = 0 := by
        simp [CamSummary64v2.liftFreeDepth, hS2Z]
      rw [hLift1, hLift2]
      dsimp only
      rcases ih with ⟨hRF, hRD⟩ | ⟨hRT, hRD⟩
      · subst hRF; subst hRD
        exact Or.inl ⟨rfl, rfl⟩
      · subst hRT; subst hRD
        exact Or.inr ⟨rfl, by simp [CamSummary64.natMax]⟩
    · -- child is open with freeDepth16 = maxLooseBVar + 1
      by_cases hkle : k₁ ≤ s₁.maxLooseBVar
      · have hLift1 : CamSummary64.liftBinderScope k₁ s₁ = (true, s₁.maxLooseBVar - k₁) := by
          simp [CamSummary64.liftBinderScope, hS1T, hkle]
        have hLift2 : CamSummary64v2.liftFreeDepth k₁ s₂.freeDepth16 = (s₁.maxLooseBVar - k₁) + 1 := by
          unfold CamSummary64v2.liftFreeDepth
          rw [ite_eq_right (Nat.not_le_of_lt hSmall), hS2Succ]
          omega
        rw [hLift1, hLift2]
        dsimp only
        rcases ih with ⟨hRF, hRD⟩ | ⟨hRT, hRD⟩
        · subst hRF; subst hRD
          refine Or.inr ⟨rfl, ?_⟩
          unfold CamSummary64.natMax
          have h0 : ¬ ((s₁.maxLooseBVar - k₁) + 1 ≤ 0) := by omega
          simp [h0]
        · subst hRT; subst hRD
          refine Or.inr ⟨rfl, ?_⟩
          unfold CamSummary64.natMax
          by_cases hcmp : s₁.maxLooseBVar - k₁ ≤ rMax
          · have hcmp' : (s₁.maxLooseBVar - k₁) + 1 ≤ rMax + 1 := by omega
            simp [hcmp, hcmp']
          · have hcmp' : ¬ ((s₁.maxLooseBVar - k₁) + 1 ≤ rMax + 1) := by omega
            simp [hcmp, hcmp']
      · have hLift1 : CamSummary64.liftBinderScope k₁ s₁ = (false, 0) := by
          simp [CamSummary64.liftBinderScope, hS1T, hkle]
        have hLift2 : CamSummary64v2.liftFreeDepth k₁ s₂.freeDepth16 = 0 := by
          unfold CamSummary64v2.liftFreeDepth
          rw [ite_eq_right (Nat.not_le_of_lt hSmall), hS2Succ]
          omega
        rw [hLift1, hLift2]
        dsimp only
        rcases ih with ⟨hRF, hRD⟩ | ⟨hRT, hRD⟩
        · subst hRF; subst hRD
          exact Or.inl ⟨rfl, rfl⟩
        · subst hRT; subst hRD
          exact Or.inr ⟨rfl, by simp [CamSummary64.natMax]⟩

mutual
  private theorem summaryV2Of_matches_v1 :
      (t : ABT) →
      (summaryV2Of t).freeDepth16 < 65535 →
      ((summaryOf t).looseB = false ∧ (summaryV2Of t).freeDepth16 = 0) ∨
      ((summaryOf t).looseB = true ∧ (summaryV2Of t).freeDepth16 = (summaryOf t).maxLooseBVar + 1)
    | .bvar i => by
      intro h
      change min (i + 1) 65535 < 65535 at h
      have hi : i + 1 < 65535 := by
        apply Nat.lt_of_not_ge
        intro he
        rw [Nat.min_eq_right he] at h
        exact Nat.lt_irrefl _ h
      exact Or.inr ⟨rfl, CamSummary64v2.capFreeDepth16_eq_of_lt hi⟩
    | .node _ kids =>
      foldChildrenV2_matches_v1 (summaryKids kids) (summaryV2Kids kids)
        (summaryV2Kids_matches_v1 kids)

  private theorem summaryV2Kids_matches_v1 :
      {ks : List Nat} → (kids : ScopedKids ks) →
      SummaryRelList (summaryKids kids) (summaryV2Kids kids)
    | _, .nil => .nil
    | _, .cons k body rest =>
      .cons ⟨rfl, summaryV2Of_matches_v1 body⟩ (summaryV2Kids_matches_v1 rest)
end

/-- A zero field always certifies closure. A closed term can retain the overflow
marker if an intermediate subtree saturated before its binders were applied. -/
theorem camSummary64v2_closed_iff_freeDepth_zero (t : ABT) :
    (summaryV2Of t).freeDepth16 = 0 ↔
      (summaryOf t).looseB = false ∧ (summaryV2Of t).freeDepth16 < 65535 := by
  by_cases hs : (summaryV2Of t).freeDepth16 < 65535
  · rw [and_iff_left hs]
    rcases summaryV2Of_matches_v1 t hs with ⟨hF, hZ⟩ | ⟨hT, hS⟩
    · exact ⟨fun _ => hF, fun _ => hZ⟩
    · simp [hT, hS]
  · simp [hs, show (summaryV2Of t).freeDepth16 ≠ 0 by omega]

/-- **Single-Comparison Substitution Bypass (`camSummary64v2_single_cmp_subst_bypass`):**
ONE unsigned comparison `freeDepth16 ≤ cutoff` on the packed 64-bit hardware word (when unsaturated
`< 65535`) simultaneously handles BOTH closed terms (`0 ≤ cutoff` for all `cutoff`, including `0`)
AND open terms (`maxLooseBVar + 1 ≤ cutoff ↔ cutoff > maxLooseBVar`) in 1 hardware instruction! -/
theorem camSummary64v2_single_cmp_subst_bypass (cutoff : Nat) (arg t : ABT)
    (hUnsat : (CamSummary64v2.ofWord64 (CamSummary64v2.toWord64 (summaryV2Of t))).freeDepth16 < 65535)
    (hLe : (CamSummary64v2.ofWord64 (CamSummary64v2.toWord64 (summaryV2Of t))).freeDepth16 ≤ cutoff) :
    substAt cutoff arg t = t := by
  have hField := (CamSummary64v2.ofWord64_toWord64_fields (summaryV2Of t)).2.2.2.2.1
  rw [hField] at hUnsat hLe
  have hExact : (summaryV2Of t).freeDepth16 < 65535 := by
    by_cases hlt : (summaryV2Of t).freeDepth16 < 65535
    · exact hlt
    · have hGe : 65535 ≤ (summaryV2Of t).freeDepth16 := Nat.le_of_not_lt hlt
      have hMin : (summaryV2Of t).freeDepth16.min 65535 = 65535 := Nat.min_eq_right hGe
      unfold CamSummary64v2.capFreeDepth16 at hUnsat
      rw [hMin] at hUnsat
      exact absurd hUnsat (Nat.lt_irrefl 65535)
  rw [CamSummary64v2.capFreeDepth16_eq_of_lt hExact] at hLe
  rcases summaryV2Of_matches_v1 t hExact with ⟨hClosed, _⟩ | ⟨_, hSucc⟩
  · exact closed_subst_bypass (substAtEnv cutoff arg) t hClosed
  · rw [hSucc] at hLe
    exact open_cutoff_substAt_bypass cutoff arg t (by omega)

/-- 1-comparison hardware-word `substAtV2PackedWord` using ONLY `CamSummary64v2.toWord64`. -/
@[expose] def substAtV2PackedWord (cutoff : Nat) (arg t : ABT) : ABT :=
  let hw := CamSummary64v2.ofWord64 (CamSummary64v2.toWord64 (summaryV2Of t))
  if hw.freeDepth16 < 65535 && hw.freeDepth16 ≤ cutoff then
    t
  else
    substAt cutoff arg t

theorem substAtV2PackedWord_eq_substAt (cutoff : Nat) (arg t : ABT) :
    substAtV2PackedWord cutoff arg t = substAt cutoff arg t := by
  unfold substAtV2PackedWord
  by_cases h : (CamSummary64v2.ofWord64 (CamSummary64v2.toWord64 (summaryV2Of t))).freeDepth16 < 65535 ∧
               (CamSummary64v2.ofWord64 (CamSummary64v2.toWord64 (summaryV2Of t))).freeDepth16 ≤ cutoff
  · simp only [h.1, h.2, decide_true, Bool.and_self, ↓reduceIte]
    exact (camSummary64v2_single_cmp_subst_bypass cutoff arg t h.1 h.2).symm
  · have hF : (decide ((CamSummary64v2.ofWord64 (CamSummary64v2.toWord64 (summaryV2Of t))).freeDepth16 < 65535) &&
               decide ((CamSummary64v2.ofWord64 (CamSummary64v2.toWord64 (summaryV2Of t))).freeDepth16 ≤ cutoff)) = false := by
      cases h1 : decide ((CamSummary64v2.ofWord64 (CamSummary64v2.toWord64 (summaryV2Of t))).freeDepth16 < 65535)
      · rfl
      · cases h2 : decide ((CamSummary64v2.ofWord64 (CamSummary64v2.toWord64 (summaryV2Of t))).freeDepth16 ≤ cutoff)
        · rfl
        · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ h
    simp only [hF, Bool.false_eq_true, ↓reduceIte]

/-! ## 7. Unified 24-Tag Homoiconic `AuroraOp` & Collision-Resolved `HomoiconicArena` (`CamArena(AuroraOp)`) -/

/-- 31-bit collision-resolved handle indexing into a `HomoiconicArena` (`raw.toNat < 2^31`). -/
structure CamHandle where
  raw : UInt32
  deriving DecidableEq, Repr, Inhabited

namespace CamHandle

@[expose] def toNat (h : CamHandle) : Nat := h.raw.toNat

@[expose] def ofNat (n : Nat) : CamHandle := ⟨UInt32.ofNat n⟩

theorem ext {a b : CamHandle} (h : a.raw = b.raw) : a = b := by
  cases a; cases b; exact congrArg CamHandle.mk h

end CamHandle

/-- One canonical DAG node inside a 24-tag `HomoiconicArena`:
- `.bvar idx isHidLeaf`: de Bruijn variable (optionally marked `@Hid` secret leaf);
- `.opNode op kids weight isHidLeaf`: 24-tag `AuroraOp` node with `(binderCount, childHandleIdx)`
  children, explicit `weight : UInt64` (framing linear pullback/scale weights!), and `@Hid` bit. -/
inductive ArenaNode24 where
  | bvar   (idx : Nat) (isHidLeaf : Bool := false)
  | opNode (op : AuroraOp) (kids : List (Nat × Nat)) (weight : UInt64 := 1) (isHidLeaf : Bool := false)
  deriving DecidableEq, Repr, Inhabited

/-- Rate-12 Keccak sponge. Domain and total word count precede the payload.
A full block is permuted immediately, so padding gets a new block at the boundary. -/
@[expose] def foldWordsDigest384 (domain : UInt64) (ws : List UInt64) : Digest384 :=
  let framed := domain :: (encodeCount ws.length ++ ws)
  let (s, pos) := framed.foldl (fun (s, pos) w =>
    let next := xorRateLaneK s pos w
    if pos == 11 then (keccakF1600 next, 0) else (next, pos + 1)) (zeroKState, 0)
  let out := keccakF1600 (xorRateLaneK (xorRateLaneK s pos 0x06) 11 0x8000000000000000)
  ⟨out.a00, out.a01, out.a02, out.a03, out.a04, out.a05⟩

/-- The first lane is the number of live payload lanes. Five means another
block follows. A final block with count zero distinguishes exact multiples. -/
@[expose] def wordBlock (xs : List UInt64) : Digest384 :=
  ⟨UInt64.ofNat (xs.take 5).length, xs[0]?.getD 0, xs[1]?.getD 0,
    xs[2]?.getD 0, xs[3]?.getD 0, xs[4]?.getD 0⟩

private def unpackBlock (d : Digest384) : List UInt64 :=
  [d.w1, d.w2, d.w3, d.w4, d.w5].take d.w0.toNat

private theorem unpackBlock_wordBlock (xs : List UInt64) :
    unpackBlock (wordBlock xs) = xs.take 5 := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> rfl

/-- Bind the source blocks to the sponge output under H. This extra pass
permits a reduction to a binary H collision, without an assumption that
Keccak's truncated sponge output determines its input. -/
@[expose] def bindWordBlocks (H : Digest384 → Digest384 → Digest384)
    (finish : Digest384) (xs : List UInt64) : Digest384 :=
  H (wordBlock xs)
    (if 5 ≤ xs.length then bindWordBlocks H finish (xs.drop 5) else finish)
termination_by xs.length
decreasing_by simp only [List.length_drop]; omega

private theorem bindWordBlocks_binding (H : Digest384 → Digest384 → Digest384)
    (l r : Digest384) (xs ys : List UInt64)
    (h : bindWordBlocks H l xs = bindWordBlocks H r ys) :
    xs = ys ∨ Digest384Collision H := by
  unfold bindWordBlocks at h
  by_cases hb : wordBlock xs = wordBlock ys
  · have ht : xs.take 5 = ys.take 5 := by
      simpa only [unpackBlock_wordBlock] using congrArg unpackBlock hb
    have hl := congrArg List.length ht
    simp only [List.length_take] at hl
    by_cases hx : 5 ≤ xs.length
    · have hy : 5 ≤ ys.length := by omega
      rw [ite_eq_left hx, ite_eq_left hy] at h
      by_cases he : bindWordBlocks H l (xs.drop 5) = bindWordBlocks H r (ys.drop 5)
      · rcases bindWordBlocks_binding H l r _ _ he with hd | hc
        · left
          calc xs = xs.take 5 ++ xs.drop 5 := (List.take_append_drop _ _).symm
               _ = ys := by rw [ht, hd, List.take_append_drop]
        · exact .inr hc
      · exact .inr ⟨_, _, _, _, .inr he, h⟩
    · rw [List.take_of_length_le (by omega : xs.length ≤ 5),
          List.take_of_length_le (by omega : ys.length ≤ 5)] at ht
      exact .inl ht
  · exact .inr ⟨_, _, _, _, .inl hb, h⟩
termination_by xs.length
decreasing_by simp only [List.length_drop]; omega

@[expose] def digestAt (ds : Array Digest384) (i : Nat) : Digest384 :=
  ds[i]?.getD ⟨0, 0, 0, 0, 0, 0⟩

@[expose] def childWords (ds : Array Digest384) : List (Nat × Nat) → List UInt64
  | [] => []
  | (k, i) :: rest =>
    let d := digestAt ds i
    encodeNatLimbs k ++ (d.w0 :: d.w1 :: d.w2 :: d.w3 :: d.w4 :: d.w5 :: childWords ds rest)

/-- Only child digests enter the preimage. Allocation order and sharing
are independent of the term. Every variable-length field is delimited. -/
@[expose] def nodePreimage384 (ds : Array Digest384) : ArenaNode24 → List UInt64
  | .bvar idx secret => 0 :: (if secret then 1 else 0) :: encodeNatLimbs idx
  | .opNode op kids weight secret =>
    1 :: (if secret then 1 else 0) :: weight ::
      (encodeNatLimbs kids.length ++ (op.encodeWords ++ childWords ds kids))

theorem bvar_preimage_no_wrap :
    nodePreimage384 #[] (.bvar 0) ≠ nodePreimage384 #[] (.bvar (2^64)) := by
  intro h
  have he := encodeNatLimbs_injective (List.cons.inj (List.cons.inj h).2).2
  exact absurd he (by decide)

@[expose] def computeNodeDigest384 (H : Digest384 → Digest384 → Digest384)
    (digests : Array Digest384) (node : ArenaNode24) : Digest384 :=
  let ws := nodePreimage384 digests node
  bindWordBlocks H (foldWordsDigest384 0xA024 ws) ws

/-- Compute the `CamSummary64v2` of an `ArenaNode24` from already-interned child summaries. -/
@[expose] def computeNodeSummaryV2 (summaries : Array CamSummary64v2) (node : ArenaNode24) :
    CamSummary64v2 :=
  match node with
  | .bvar idx isHid => CamSummary64v2.ofBVar idx isHid
  | .opNode op kids weight isHid =>
    let childPairs : List (Nat × CamSummary64v2) :=
      kids.map fun (k, idx) =>
        match summaries[idx]? with
        | some s => (k, s)
        | none   => (k, CamSummary64v2.ofBVar 0 false)
    CamSummary64v2.ofOp op childPairs weight isHid

/-- Collision-resolved 24-tag `HomoiconicArena` (`CamArena(AuroraOp)`):
stores deduplicated `ArenaNode24` entries paired with their packed `CamSummary64v2` fast-filters
and canonical 384-bit Merkle digests (`Digest384`). -/
structure HomoiconicArena where
  nodes     : Array ArenaNode24
  summaries : Array CamSummary64v2
  digests   : Array Digest384
  deriving DecidableEq, Repr

namespace HomoiconicArena

@[expose] def empty : HomoiconicArena where
  nodes     := #[]
  summaries := #[]
  digests   := #[]

/-- Scopes and strict back-edges, checked together for every stored node. -/
@[expose] def ScopedBelow (bound : Nat) : ArenaNode24 → Prop
  | .bvar .. => True
  | .opNode op kids _ _ => kids.map Prod.fst = op.valence ∧ ∀ p ∈ kids, p.2 < bound

theorem scopedBelow_witness : ScopedBelow 1 (.opNode (.kernel (.Shift .downPos)) [(0, 0)]) :=
  ⟨rfl, by simp⟩

private theorem scoped_mono {n m : Nat} {node : ArenaNode24} (h : ScopedBelow n node)
    (hle : n ≤ m) : ScopedBelow m node := by
  cases node with
  | bvar => trivial
  | opNode => exact ⟨h.1, fun p hp => Nat.lt_of_lt_of_le (h.2 p hp) hle⟩

/-- The two parallel caches are derived from the same exact, scoped DAG. -/
structure ValidFor (A : HomoiconicArena) (H : Digest384 → Digest384 → Digest384) : Prop where
  sumSize : A.summaries.size = A.nodes.size
  digSize : A.digests.size = A.nodes.size
  capacity : A.nodes.size < 2147483648
  unique : ∀ i j (hi : i < A.nodes.size) (hj : j < A.nodes.size), A.nodes[i] = A.nodes[j] → i = j
  scopes : ∀ i (hi : i < A.nodes.size), ScopedBelow i A.nodes[i]
  summary : ∀ i (hi : i < A.nodes.size),
    A.summaries[i]? = some (computeNodeSummaryV2 A.summaries A.nodes[i])
  digest : ∀ i (hi : i < A.nodes.size),
    A.digests[i]? = some (computeNodeDigest384 H A.digests A.nodes[i])

@[expose] def Valid (A : HomoiconicArena) : Prop := A.ValidFor defaultCompress384

theorem empty_validFor (H : Digest384 → Digest384 → Digest384) : ValidFor empty H := by
  refine ⟨rfl, rfl, by decide, ?_, ?_, ?_, ?_⟩
  · intro i _ hi; cases hi
  all_goals intro i hi; cases hi

theorem empty_valid : Valid empty := empty_validFor _

@[expose] def NodeClosedIn (A : HomoiconicArena) (node : ArenaNode24) : Prop :=
  ScopedBelow A.nodes.size node

theorem nodeClosedIn_bvar_witness : NodeClosedIn empty (.bvar 0 false) := trivial

/-- Exact collision-resolved scan for `node` in `A.nodes`, fast-filtered by `hash40` and verified
by exact `ArenaNode24` equality so hash collisions NEVER merge distinct nodes. -/
@[expose] def findExactAux (A : HomoiconicArena) (targetHash : UInt64) (node : ArenaNode24) :
    Nat → Option Nat
  | 0 => none
  | idx + 1 =>
    let ok :=
      match A.summaries[idx]?, A.nodes[idx]? with
      | some s, some n => s.hash40 == targetHash && n == node
      | _, _ => false
    if ok then some idx else findExactAux A targetHash node idx

/-- Collision-resolved 24-tag `internNode24`: returns existing 31-bit `CamHandle` if an identical
`ArenaNode24` is already present in `A`, otherwise appends `(node, summary, digest384)`. -/
@[expose] def internNode24 (A : HomoiconicArena) (node : ArenaNode24) :
    HomoiconicArena × CamHandle :=
  let sum := computeNodeSummaryV2 A.summaries node
  match findExactAux A sum.hash40 node A.nodes.size with
  | some idx => (A, CamHandle.ofNat idx)
  | none =>
    let dig := computeNodeDigest384 defaultCompress384 A.digests node
    let idx := A.nodes.size
    let A' : HomoiconicArena :=
      { nodes     := A.nodes.push node
        summaries := A.summaries.push sum
        digests   := A.digests.push dig }
    (A', CamHandle.ofNat idx)

/-- Cached 384-bit Merkle structural digest of handle `h` in `A`. -/
@[expose] def arenaStructuralDigest384 (A : HomoiconicArena) (h : CamHandle) : Digest384 :=
  digestAt A.digests h.toNat

private theorem findExactAux_some (A : HomoiconicArena) (targetHash : UInt64) (node : ArenaNode24) :
    (k : Nat) → {idx : Nat} → findExactAux A targetHash node k = some idx →
    idx < k ∧ A.nodes[idx]? = some node
  | 0, _, h => by cases h
  | k + 1, idx, h => by
    unfold findExactAux at h
    cases hs : A.summaries[k]? with
    | none =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hlt, hnd⟩ := findExactAux_some A targetHash node k h
      exact ⟨Nat.lt_trans hlt (Nat.lt_succ_self k), hnd⟩
    | some s =>
      cases hn : A.nodes[k]? with
      | none =>
        simp only [hs, hn, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hlt, hnd⟩ := findExactAux_some A targetHash node k h
        exact ⟨Nat.lt_trans hlt (Nat.lt_succ_self k), hnd⟩
      | some n =>
        simp only [hs, hn] at h
        by_cases hOk : (s.hash40 == targetHash && n == node) = true
        · simp only [hOk, ↓reduceIte, Option.some.injEq] at h
          subst h
          simp only [Bool.and_eq_true, beq_iff_eq] at hOk
          exact ⟨Nat.lt_succ_self k, by rw [hn, hOk.2]⟩
        · simp only [hOk] at h
          obtain ⟨hlt, hnd⟩ := findExactAux_some A targetHash node k h
          exact ⟨Nat.lt_trans hlt (Nat.lt_succ_self k), hnd⟩

private theorem findExactAux_none (A : HomoiconicArena) (targetHash : UInt64) (node : ArenaNode24) :
    (k : Nat) → findExactAux A targetHash node k = none →
    ∀ j < k, ∀ s n, A.summaries[j]? = some s → A.nodes[j]? = some n →
      s.hash40 = targetHash → n ≠ node
  | 0, _, j, hj, _, _, _, _, _ => by omega
  | k + 1, h, j, hj, s, n, hs, hn, hHash => by
    unfold findExactAux at h
    by_cases hjk : j = k
    · subst hjk
      intro hEq
      subst hEq
      simp only [hs, hn, hHash, beq_self_eq_true, Bool.and_self, ↓reduceIte] at h
      cases h
    · cases hsK : A.summaries[k]? with
      | none =>
        simp only [hsK, Bool.false_eq_true, ↓reduceIte] at h
        exact findExactAux_none A targetHash node k h j (by omega) s n hs hn hHash
      | some sK =>
        cases hnK : A.nodes[k]? with
        | none =>
          simp only [hsK, hnK, Bool.false_eq_true, ↓reduceIte] at h
          exact findExactAux_none A targetHash node k h j (by omega) s n hs hn hHash
        | some nK =>
          simp only [hsK, hnK] at h
          by_cases hOk : (sK.hash40 == targetHash && nK == node) = true
          · simp only [hOk, ↓reduceIte] at h; cases h
          · simp only [hOk] at h
            exact findExactAux_none A targetHash node k h j (by omega) s n hs hn hHash

private theorem computeNodeSummaryV2_push_eq (summaries : Array CamSummary64v2)
    (extra : CamSummary64v2) (node : ArenaNode24)
    (hClosed : ScopedBelow summaries.size node) :
    computeNodeSummaryV2 (summaries.push extra) node = computeNodeSummaryV2 summaries node := by
  cases node with
  | bvar idx isHid => rfl
  | opNode op kids weight isHid =>
    unfold computeNodeSummaryV2
    dsimp only
    have hMap :
        kids.map (fun (k, idx) =>
          match (summaries.push extra)[idx]? with
          | some s => (k, s)
          | none   => (k, CamSummary64v2.ofBVar 0 false)) =
        kids.map (fun (k, idx) =>
          match summaries[idx]? with
          | some s => (k, s)
          | none   => (k, CamSummary64v2.ofBVar 0 false)) := by
      apply List.map_congr_left
      intro p hp
      have hlt : p.2 < summaries.size := hClosed.2 p hp
      have hPush : (summaries.push extra)[p.2]? = summaries[p.2]? := by
        rw [Array.getElem?_push_lt hlt, Array.getElem?_eq_getElem hlt]
      simp [hPush]
    rw [hMap]

private theorem childWords_push_eq (ds : Array Digest384) (extra : Digest384)
    (kids : List (Nat × Nat)) (h : ∀ p ∈ kids, p.2 < ds.size) :
    childWords (ds.push extra) kids = childWords ds kids := by
  induction kids with
  | nil => rfl
  | cons p kids ih =>
    have hp := h p List.mem_cons_self
    have hr := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [childWords, digestAt, Array.getElem?_push_lt hp, Array.getElem?_eq_getElem hp, hr]

theorem computeNodeDigest384_push_eq (H : Digest384 → Digest384 → Digest384)
    (ds : Array Digest384) (extra : Digest384) (node : ArenaNode24)
    (h : ScopedBelow ds.size node) :
    computeNodeDigest384 H (ds.push extra) node = computeNodeDigest384 H ds node := by
  cases node with
  | bvar => rfl
  | opNode op kids w b =>
    simp only [computeNodeDigest384, nodePreimage384, childWords_push_eq ds extra kids h.2]

/-- A common extension lemma for both dependent caches. -/
private theorem push_cache {α : Type} (f : Array α → ArenaNode24 → α)
    (stable : ∀ xs x n, ScopedBelow xs.size n → f (xs.push x) n = f xs n)
    (ns : Array ArenaNode24) (xs : Array α) (node : ArenaNode24)
    (sz : xs.size = ns.size) (dag : ∀ i (hi : i < ns.size), ScopedBelow i ns[i])
    (old : ∀ i (hi : i < ns.size), xs[i]? = some (f xs ns[i]))
    (fresh : ScopedBelow ns.size node) :
    ∀ i (hi : i < (ns.push node).size),
      (xs.push (f xs node))[i]? = some (f (xs.push (f xs node)) (ns.push node)[i]) := by
  intro i hi
  rw [Array.size_push] at hi
  by_cases hlt : i < ns.size
  · have hix : i < xs.size := by omega
    rw [Array.getElem_push_lt hlt, Array.getElem?_push_lt hix,
      stable _ _ _ (scoped_mono (dag i hlt) (Nat.le_of_lt hix))]
    exact (Array.getElem?_eq_getElem hix).symm.trans (old i hlt)
  · have he : i = ns.size := by omega
    subst i
    rw [Array.getElem_push_eq, ← sz, Array.getElem?_push_size,
        stable _ _ _ (by rwa [sz])]

/-- Interning any closed node into a valid `HomoiconicArena` (with headroom `< 2^31 - 1`)
preserves `Valid`, preserves all existing slots, and stores `node` at the returned `CamHandle`. -/
theorem internNode24_spec (A : HomoiconicArena) (hV : A.Valid) (node : ArenaNode24)
    (hClosed : NodeClosedIn A node) (hCap : A.nodes.size + 1 < 2147483648) :
    let res := internNode24 A node
    res.1.Valid ∧
    res.2.toNat < res.1.nodes.size ∧
    res.1.nodes[res.2.toNat]? = some node ∧
    (∀ i < A.nodes.size, res.1.nodes[i]? = A.nodes[i]?) := by
  rcases hV with ⟨hSumSz, hDigSz, hSzLt, hInj, hDag, hSumValid, hDigValid⟩
  unfold internNode24
  dsimp only
  cases hFind : findExactAux A (computeNodeSummaryV2 A.summaries node).hash40 node A.nodes.size with
  | some idx =>
    obtain ⟨hIdxLt, hNodeAt⟩ := findExactAux_some A _ node A.nodes.size hFind
    have hHandleNat : (CamHandle.ofNat idx).toNat = idx := by
      unfold CamHandle.ofNat CamHandle.toNat
      rw [UInt32.toNat_ofNat']
      exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans hIdxLt hSzLt) (by decide))
    rw [hHandleNat]
    exact ⟨⟨hSumSz, hDigSz, hSzLt, hInj, hDag, hSumValid, hDigValid⟩, hIdxLt, hNodeAt, fun _ _ => rfl⟩
  | none =>
    have hHandleNat : (CamHandle.ofNat A.nodes.size).toNat = A.nodes.size := by
      unfold CamHandle.ofNat CamHandle.toNat
      rw [UInt32.toNat_ofNat']
      exact Nat.mod_eq_of_lt (Nat.lt_trans hSzLt (by decide))
    let sum := computeNodeSummaryV2 A.summaries node
    let dig := computeNodeDigest384 defaultCompress384 A.digests node
    let A' : HomoiconicArena :=
      { nodes := A.nodes.push node, summaries := A.summaries.push sum, digests := A.digests.push dig }
    have hNewNotPresent : ∀ j (hj : j < A.nodes.size), A.nodes[j] ≠ node := by
      intro j hj hEq
      have hSumJ := hSumValid j hj
      have hNodeJ : A.nodes[j]? = some A.nodes[j] := Array.getElem?_eq_getElem hj
      have hHashEq : (computeNodeSummaryV2 A.summaries A.nodes[j]).hash40 = sum.hash40 := by
        rw [hEq]
      exact findExactAux_none A sum.hash40 node A.nodes.size hFind j hj
        (computeNodeSummaryV2 A.summaries A.nodes[j]) A.nodes[j] hSumJ hNodeJ hHashEq hEq
    have hValid' : A'.Valid := by
      refine ⟨by simp [A', hSumSz], by simp [A', hDigSz], by simp [A']; omega, ?_, ?_, ?_, ?_⟩
      · intro i j hi hj hEq
        simp only [A', Array.size_push] at hi hj
        by_cases hil : i < A.nodes.size <;> by_cases hjl : j < A.nodes.size
        · simp only [A', Array.getElem_push_lt hil, Array.getElem_push_lt hjl] at hEq
          exact hInj i j hil hjl hEq
        · have hjEq : j = A.nodes.size := by omega
          subst hjEq
          simp only [A', Array.getElem_push_lt hil, Array.getElem_push_eq] at hEq
          exact False.elim (hNewNotPresent i hil hEq)
        · have hiEq : i = A.nodes.size := by omega
          subst hiEq
          simp only [A', Array.getElem_push_eq, Array.getElem_push_lt hjl] at hEq
          exact False.elim (hNewNotPresent j hjl hEq.symm)
        · omega
      · intro i hi
        simp only [A', Array.size_push] at hi
        by_cases hil : i < A.nodes.size
        · simp only [A', Array.getElem_push_lt hil]
          exact hDag i hil
        · have hiEq : i = A.nodes.size := by omega
          subst hiEq
          simp only [A', Array.getElem_push_eq]
          exact hClosed
      · exact push_cache computeNodeSummaryV2 computeNodeSummaryV2_push_eq
          A.nodes A.summaries node hSumSz hDag hSumValid hClosed
      · exact push_cache (computeNodeDigest384 defaultCompress384) (computeNodeDigest384_push_eq _)
          A.nodes A.digests node hDigSz hDag hDigValid hClosed
    rw [hHandleNat]
    refine ⟨hValid', by simp, ?_, ?_⟩
    · simp only [Array.getElem?_push_size]
    · intro i hi
      rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]

/-- **Collision-Resolved Handle Bijection (`homoiconic_handle_eq_iff_node_eq`):**
In any valid `HomoiconicArena` with 31-bit headroom, interning `n₁` and `n₂` sequentially
yields identical 31-bit `CamHandle`s **if and only if** `n₁ = n₂` (both exact deduplication
and zero hash-collision merging). -/
theorem homoiconic_handle_eq_iff_node_eq (A : HomoiconicArena) (hV : A.Valid)
    (n₁ n₂ : ArenaNode24)
    (hCl₁ : NodeClosedIn A n₁) (hCl₂ : NodeClosedIn A n₂)
    (hCap : A.nodes.size + 2 < 2147483648) :
    let (A₁, h₁) := internNode24 A n₁
    let (_, h₂)  := internNode24 A₁ n₂
    h₁ = h₂ ↔ n₁ = n₂ := by
  have h1 := internNode24_spec A hV n₁ hCl₁ (by omega)
  let A₁ := (internNode24 A n₁).1
  let h₁ := (internNode24 A n₁).2
  have hSz1 : A₁.nodes.size ≤ A.nodes.size + 1 := by
    dsimp only [A₁, internNode24]
    cases findExactAux A (computeNodeSummaryV2 A.summaries n₁).hash40 n₁ A.nodes.size with
    | some _ => exact Nat.le_succ _
    | none => simp
  have hSzGe : A.nodes.size ≤ A₁.nodes.size := by
    dsimp only [A₁, internNode24]
    cases findExactAux A (computeNodeSummaryV2 A.summaries n₁).hash40 n₁ A.nodes.size with
    | some _ => exact Nat.le_refl _
    | none => simp
  have hCl₂' : NodeClosedIn A₁ n₂ := scoped_mono hCl₂ hSzGe
  have h2 := internNode24_spec A₁ h1.1 n₂ hCl₂' (by omega)
  let A₂ := (internNode24 A₁ n₂).1
  let h₂ := (internNode24 A₁ n₂).2
  change h₁ = h₂ ↔ n₁ = n₂
  constructor
  · intro hEq
    have hAt1 : A₂.nodes[h₁.toNat]? = some n₁ := by
      rw [h2.2.2.2 h₁.toNat h1.2.1, h1.2.2.1]
    have hAt2 : A₂.nodes[h₂.toNat]? = some n₂ := h2.2.2.1
    rw [hEq] at hAt1
    exact Option.some.inj (hAt1.symm.trans hAt2)
  · intro hNodeEq
    subst hNodeEq
    have hAt1 : A₂.nodes[h₁.toNat]? = some n₁ := by
      rw [h2.2.2.2 h₁.toNat h1.2.1, h1.2.2.1]
    have hAt2 : A₂.nodes[h₂.toNat]? = some n₁ := h2.2.2.1
    have hLt1 : h₁.toNat < A₂.nodes.size := by
      have hSzLe : A₁.nodes.size ≤ A₂.nodes.size := by
        dsimp only [A₂, internNode24]
        cases findExactAux A₁ (computeNodeSummaryV2 A₁.summaries n₁).hash40 n₁ A₁.nodes.size with
        | some _ => exact Nat.le_refl _
        | none => simp
      exact Nat.lt_of_lt_of_le h1.2.1 hSzLe
    have hLt2 : h₂.toNat < A₂.nodes.size := h2.2.1
    rw [Array.getElem?_eq_getElem hLt1] at hAt1
    rw [Array.getElem?_eq_getElem hLt2] at hAt2
    have hElemEq : A₂.nodes[h₁.toNat] = A₂.nodes[h₂.toNat] :=
      Option.some.inj (hAt1.trans hAt2.symm)
    have hIdxEq : h₁.toNat = h₂.toNat := h2.1.unique h₁.toNat h₂.toNat hLt1 hLt2 hElemEq
    exact CamHandle.ext (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hIdxEq))

/-- **O(1) `@Hid` Syntactic Fast-Filter (`camSummary64v2_no_marked_hidden_descendants`):**
Recursive sub-DAG secret-leaf check `arenaSubDagHasHid` is guaranteed `false` whenever the
O(1) packed `CamSummary64v2.hasHid` bit is `false`. -/
@[expose] def arenaSubDagHasHid (A : HomoiconicArena) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, idx =>
    match A.nodes[idx]? with
    | none => false
    | some (.bvar _ isHid) => isHid
    | some (.opNode op kids _ isHid) =>
      isHid || op.hasHidHead || kids.any (fun p => arenaSubDagHasHid A fuel p.2)

private theorem foldChildrenV2_hasHid_false :
    (cs : List (Nat × CamSummary64v2)) →
    (CamSummary64v2.foldChildrenV2 cs).2.1 = false →
    ∀ p ∈ cs, p.2.hasHid = false
  | [], _, _, hMem => by cases hMem
  | (k, s) :: rest, hF, p, hMem => by
    simp only [CamSummary64v2.foldChildrenV2, Bool.or_eq_false_iff] at hF
    rcases List.mem_cons.mp hMem with rfl | hTl
    · exact hF.1
    · exact foldChildrenV2_hasHid_false rest hF.2 p hTl

/-- **Theorem (`camSummary64v2_no_marked_hidden_descendants`):**
For every valid `HomoiconicArena`, if the packed O(1) `hasHid` flag of handle `h` is `false`,
then zero `@Hid` secret leaves or secret-branch nodes exist anywhere in the sub-DAG rooted at `h`
(for all traversal depths `fuel`). -/
theorem camSummary64v2_no_marked_hidden_descendants (A : HomoiconicArena) (hV : A.Valid) :
    (fuel : Nat) → (idx : Nat) →
    (hLt : idx < A.nodes.size) →
    (hNoHid : match A.summaries[idx]? with | some s => s.hasHid = false | none => False) →
    arenaSubDagHasHid A fuel idx = false
  | 0, _, _, _ => rfl
  | fuel + 1, idx, hLt, hNoHid => by
    unfold arenaSubDagHasHid
    have hSumEq := hV.summary idx hLt
    rw [hSumEq] at hNoHid
    dsimp only at hNoHid
    rw [Array.getElem?_eq_getElem hLt]
    cases hNode : A.nodes[idx] with
    | bvar v isHid =>
      rw [hNode] at hNoHid
      simpa [computeNodeSummaryV2, CamSummary64v2.ofBVar] using hNoHid
    | opNode op kids weight isHid =>
      rw [hNode] at hNoHid
      simp only [computeNodeSummaryV2, CamSummary64v2.ofOp, Bool.or_eq_false_iff] at hNoHid
      obtain ⟨⟨hLeafF, hHeadF⟩, hKidsFoldF⟩ := hNoHid
      have hKidsAllF := foldChildrenV2_hasHid_false _ hKidsFoldF
      simp only [hLeafF, hHeadF, Bool.false_or]
      rw [List.any_eq_false]
      intro p hp
      have hDag := hV.scopes idx hLt
      rw [hNode] at hDag
      have hChildLt : p.2 < idx := hDag.2 p hp
      have hChildIn : p.2 < A.nodes.size := Nat.lt_trans hChildLt hLt
      have hChildSumEq := hV.summary p.2 hChildIn
      have hPairMem : (p.1, computeNodeSummaryV2 A.summaries A.nodes[p.2]) ∈
          kids.map (fun (k, cIdx) =>
            match A.summaries[cIdx]? with
            | some s => (k, s)
            | none   => (k, CamSummary64v2.ofBVar 0 false)) := by
        have hM := List.mem_map_of_mem (f := fun (k, cIdx) =>
            match A.summaries[cIdx]? with
            | some s => (k, s)
            | none   => (k, CamSummary64v2.ofBVar 0 false)) hp
        simpa [hChildSumEq] using hM
      have hChildHidF : (computeNodeSummaryV2 A.summaries A.nodes[p.2]).hasHid = false :=
        hKidsAllF _ hPairMem
      have hRec := camSummary64v2_no_marked_hidden_descendants A hV fuel p.2 hChildIn
        (by rw [hChildSumEq]; exact hChildHidF)
      simp [hRec]

private theorem childWords_binding (H : Digest384 → Digest384 → Digest384)
    (ds : Array Digest384) (i j : Nat)
    (ih : ∀ u v, u < i → v < j → digestAt ds u = digestAt ds v →
      u = v ∨ Digest384Collision H)
    (xs ys : List (Nat × Nat)) (hx : ∀ p ∈ xs, p.2 < i) (hy : ∀ p ∈ ys, p.2 < j)
    (hl : xs.length = ys.length) (h : childWords ds xs = childWords ds ys) :
    xs = ys ∨ Digest384Collision H := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => exact .inl rfl
    | cons => cases hl
  | cons p xs recHyp =>
    cases ys with
    | nil => cases hl
    | cons q ys =>
      rcases p with ⟨k, u⟩
      rcases q with ⟨k', v⟩
      simp only [childWords] at h
      obtain ⟨rfl, ht⟩ := limbs_cancel h
      simp only [List.cons.injEq] at ht
      obtain ⟨h0, h1, h2, h3, h4, h5, hr⟩ := ht
      have hd : digestAt ds u = digestAt ds v := by
        generalize digestAt ds u = a, digestAt ds v = b at h0 h1 h2 h3 h4 h5 ⊢
        cases a; cases b
        rw [Digest384.mk.injEq]
        exact ⟨h0, h1, h2, h3, h4, h5⟩
      rcases ih u v (hx _ List.mem_cons_self) (hy _ List.mem_cons_self) hd with rfl | col
      · rcases recHyp ys (fun p hp => hx p (List.mem_cons_of_mem _ hp))
          (fun p hp => hy p (List.mem_cons_of_mem _ hp)) (Nat.succ.inj hl) hr with rfl | col
        · exact .inl rfl
        · exact .inr col
      · exact .inr col

private theorem visibility_eq {a b : Bool}
    (h : (if a then (1 : UInt64) else 0) = (if b then 1 else 0)) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem node_binding (H : Digest384 → Digest384 → Digest384)
    (ds : Array Digest384) (i j : Nat)
    (ih : ∀ u v, u < i → v < j → digestAt ds u = digestAt ds v →
      u = v ∨ Digest384Collision H)
    (x y : ArenaNode24) (hx : ScopedBelow i x) (hy : ScopedBelow j y)
    (h : computeNodeDigest384 H ds x = computeNodeDigest384 H ds y) :
    x = y ∨ Digest384Collision H := by
  unfold computeNodeDigest384 at h
  rcases bindWordBlocks_binding H _ _ _ _ h with hw | col
  · cases x <;> cases y <;> simp only [nodePreimage384, List.cons.injEq] at hw
    · exact .inl (by rw [encodeNatLimbs_injective hw.2.2, visibility_eq hw.2.1])
    · exact False.elim ((by decide : (0 : UInt64) ≠ 1) hw.1)
    · exact False.elim ((by decide : (1 : UInt64) ≠ 0) hw.1)
    · obtain ⟨_, hb, rfl, rest⟩ := hw
      obtain ⟨hl, ho⟩ := limbs_cancel rest
      obtain ⟨hop, hkids⟩ := natList_cancel ho
      rcases childWords_binding H ds i j ih _ _ hx.2 hy.2 hl hkids with hk | col
      · exact .inl (by rw [AuroraOp.fields_injective hop, visibility_eq hb, hk])
      · exact .inr col
  · exact .inr col

private theorem digest_binding_at {H : Digest384 → Digest384 → Digest384}
    {A : HomoiconicArena} (hV : A.ValidFor H) (i j : Nat)
    (hi : i < A.nodes.size) (hj : j < A.nodes.size)
    (h : digestAt A.digests i = digestAt A.digests j) :
    i = j ∨ Digest384Collision H := by
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    simp only [digestAt, hV.digest i hi, hV.digest j hj, Option.getD_some] at h
    have smaller : ∀ u v, u < i → v < j → digestAt A.digests u = digestAt A.digests v →
        u = v ∨ Digest384Collision H :=
      fun u v hu hv => ih u hu v (Nat.lt_trans hu hi) (Nat.lt_trans hv hj)
    exact (node_binding H _ i j smaller _ _ (hV.scopes i hi) (hV.scopes j hj) h).imp_left
      (hV.unique i j hi hj)

/-- Exact interning makes handle equality stronger than equality of unfolded
trees. Each recursive step uses a strict back-edge and all six child lanes.
The alternative is a collision at an actual binary compression in this DAG. -/
theorem arenaNodeDigest_injective_or_collision {H : Digest384 → Digest384 → Digest384}
    (A : HomoiconicArena) (hV : A.ValidFor H) (a b : CamHandle)
    (ha : a.toNat < A.nodes.size) (hb : b.toNat < A.nodes.size)
    (h : A.arenaStructuralDigest384 a = A.arenaStructuralDigest384 b) :
    a = b ∨ Digest384Collision H := by
  exact (digest_binding_at hV _ _ ha hb h).imp_left fun he =>
    CamHandle.ext (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq he))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- Nine field-specific regression pairs, all evaluated by the kernel. -/
theorem arenaDigest384_distinguishes_all_9_classes :
    let d := computeNodeDigest384 defaultCompress384 #[⟨1, 2, 3, 4, 5, 6⟩, ⟨7, 8, 9, 10, 11, 12⟩]
    let bin := fun b w => d (.opNode (.kernel (.Prim64 (.bin b))) [(0, 0), (0, 1)] w)
    d (.bvar 0) ≠ d (.bvar 1) ∧
    bin .add 1 ≠ bin .mul 1 ∧
    d (.opNode (.kernel (.Prim64 (.lit 1))) []) ≠ d (.opNode (.kernel (.Prim64 (.lit 2))) []) ∧
    bin .add 1 ≠ bin .add 2 ∧
    d (.opNode (.parCommit [1] false) [(0, 0), (0, 1)]) ≠
      d (.opNode (.parCommit [2] false) [(0, 0), (0, 1)]) ∧
    d (.bvar 0) ≠ d (.bvar 0 true) ∧
    d (.opNode (.kernel (.Shift .downPos)) [(0, 0)]) ≠
      d (.opNode (.kernel (.Shift .upNeg)) [(0, 0)]) ∧
    d (.opNode (.squeezeChal .gf2_64 1) [(1, 0)]) ≠
      d (.opNode (.squeezeChal .fp61 1) [(1, 0)]) ∧
    d (.opNode (.kernel (.Cocase [1])) [(1, 0)]) ≠
      d (.opNode (.kernel (.Cocase [2])) [(2, 0)]) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals apply mt (congrArg Digest384.w0); decide +kernel

end HomoiconicArena

end Aurora.Core.ABT

end
