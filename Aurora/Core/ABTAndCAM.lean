module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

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

/-- Summary of a de Bruijn variable `.bvar idx`. -/
@[expose] def ofBVar (idx : Nat) : CamSummary64 where
  tag          := 0
  gradeBits    := 0
  looseB       := true
  hasGhost     := false
  sealSym      := false
  maxLooseBVar := idx
  hash36       := UInt64.ofNat ((idx * 2654435761 + 17) % 68719476736)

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

/-- Fold homomorphically over `(binderCount, childSummary)` pairs to compute a parent node's summary. -/
@[expose] def foldChildSummaries :
    List (Nat × CamSummary64) → Bool × Nat × Bool × Bool × UInt64
  | [] => (false, 0, false, false, 1469598103934665603)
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
    let mix    := cs.hash36 ^^^ (rHash * 1099511628211)
    let hash'  := mix &&& 0xFFFFFFFFF
    (loose', max', ghost', seal', hash')

/-- Homomorphic node-construction summary combinator (`O(arity)` word ops, zero subtree traversal),
mixing both `op.tag6` and `op.payloadMix` into `hash36`. -/
@[expose] def ofNode (op : KernelOp) (children : List (Nat × CamSummary64)) : CamSummary64 :=
  let (cLoose, cMax, cGhost, cSeal, cHash) := foldChildSummaries children
  let step1 := UInt64.ofNat op.tag6.toNat + cHash * 16777619 + op.payloadMix * 2654435761
  let rawHash := step1 ^^^ (step1 >>> 17)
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

end Aurora.Core.ABT

end
