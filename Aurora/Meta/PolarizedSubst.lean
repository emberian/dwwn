module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax

/-!
# Substitution algebra of System D

Renamings are substitutions, substitutions compose, and the identity acts
trivially. The three instances used by the reducer follow: a cut against a
`mu`, a `muTilde` or a binary pattern extends the ambient substitution of the
bound command by the plugged values.
-/

public section

set_option backward.match.sparseCases false

namespace Aurora.Core.Syntax

namespace DSub

@[expose] def ident : DSub := ⟨.var, .covar⟩

/-- The substitution of a pair of renamings. -/
@[expose] def ofRen (r q : Nat → Nat) : DSub := ⟨fun i => .var (r i), fun i => .covar (q i)⟩

/-- First rename, then substitute. -/
@[expose] def afterRen (τ : DSub) (r q : Nat → Nat) : DSub :=
  ⟨fun i => τ.var (r i), fun i => τ.covar (q i)⟩

/-- First substitute, then rename. -/
@[expose] def thenRen (σ : DSub) (r q : Nat → Nat) : DSub :=
  ⟨fun i => renProdD r q (σ.var i), fun i => renConsD r q (σ.covar i)⟩

/-- First substitute with the second argument, then with the first. -/
@[expose] def comp (τ σ : DSub) : DSub :=
  ⟨fun i => substProdD τ (σ.var i), fun i => substConsD τ (σ.covar i)⟩

theorem ext' {σ τ : DSub} (v : ∀ i, σ.var i = τ.var i) (c : ∀ i, σ.covar i = τ.covar i) : σ = τ := by
  obtain ⟨a, b⟩ := σ
  obtain ⟨a', b'⟩ := τ
  cases (funext v : a = a')
  cases (funext c : b = b')
  rfl

theorem ident_left : ident.left = ident := ext' (fun | 0 => rfl | _+1 => rfl) (fun _ => rfl)
theorem ident_right : ident.right = ident := ext' (fun _ => rfl) (fun | 0 => rfl | _+1 => rfl)

theorem ofRen_left (r q : Nat → Nat) : (ofRen r q).left = ofRen (liftDIndex r) q :=
  ext' (fun | 0 => rfl | _+1 => rfl) (fun _ => rfl)
theorem ofRen_right (r q : Nat → Nat) : (ofRen r q).right = ofRen r (liftDIndex q) :=
  ext' (fun _ => rfl) (fun | 0 => rfl | _+1 => rfl)

theorem afterRen_left (τ : DSub) (r q : Nat → Nat) :
    τ.left.afterRen (liftDIndex r) q = (τ.afterRen r q).left :=
  ext' (fun | 0 => rfl | _+1 => rfl) (fun _ => rfl)
theorem afterRen_right (τ : DSub) (r q : Nat → Nat) :
    τ.right.afterRen r (liftDIndex q) = (τ.afterRen r q).right :=
  ext' (fun _ => rfl) (fun | 0 => rfl | _+1 => rfl)

end DSub

open DSub

mutual
theorem renProdD_eq (r q : Nat → Nat) (x : ProdD) : renProdD r q x = substProdD (ofRen r q) x := by
  cases x <;> simp only [renProdD, substProdD, ofRen_left, ofRen_right, renProdD_eq, renConsD_eq,
    renCmdD_eq] <;> rfl
termination_by structural x
theorem renConsD_eq (r q : Nat → Nat) (x : ConsD) : renConsD r q x = substConsD (ofRen r q) x := by
  cases x <;> simp only [renConsD, substConsD, ofRen_left, ofRen_right, renProdD_eq, renConsD_eq,
    renCmdD_eq] <;> rfl
termination_by structural x
theorem renCmdD_eq (r q : Nat → Nat) (x : CmdD) : renCmdD r q x = substCmdD (ofRen r q) x := by
  cases x <;> simp only [renCmdD, substCmdD, renProdD_eq, renConsD_eq]
termination_by structural x
end

mutual
theorem substProdD_ren (τ : DSub) (r q : Nat → Nat) (x : ProdD) :
    substProdD τ (renProdD r q x) = substProdD (τ.afterRen r q) x := by
  cases x <;> simp only [renProdD, substProdD, substProdD_ren, substConsD_ren, substCmdD_ren,
    afterRen_left, afterRen_right] <;> rfl
termination_by structural x
theorem substConsD_ren (τ : DSub) (r q : Nat → Nat) (x : ConsD) :
    substConsD τ (renConsD r q x) = substConsD (τ.afterRen r q) x := by
  cases x <;> simp only [renConsD, substConsD, substProdD_ren, substConsD_ren, substCmdD_ren,
    afterRen_left, afterRen_right] <;> rfl
termination_by structural x
theorem substCmdD_ren (τ : DSub) (r q : Nat → Nat) (x : CmdD) :
    substCmdD τ (renCmdD r q x) = substCmdD (τ.afterRen r q) x := by
  cases x <;> simp only [renCmdD, substCmdD, substProdD_ren, substConsD_ren]
termination_by structural x
end

theorem renProdD_ren (r q r' q' : Nat → Nat) (x : ProdD) :
    renProdD r q (renProdD r' q' x) = renProdD (fun i => r (r' i)) (fun i => q (q' i)) x := by
  rw [renProdD_eq r q, substProdD_ren, renProdD_eq]; rfl
theorem renConsD_ren (r q r' q' : Nat → Nat) (x : ConsD) :
    renConsD r q (renConsD r' q' x) = renConsD (fun i => r (r' i)) (fun i => q (q' i)) x := by
  rw [renConsD_eq r q, substConsD_ren, renConsD_eq]; rfl

theorem DSub.thenRen_left (σ : DSub) (r q : Nat → Nat) :
    σ.left.thenRen (liftDIndex r) q = (σ.thenRen r q).left := by
  refine ext' (fun i => ?_) (fun i => ?_)
  · cases i with
    | zero => rfl
    | succ i =>
      show renProdD _ q (renProdD Nat.succ id (σ.var i)) = renProdD Nat.succ id (renProdD r q (σ.var i))
      rw [renProdD_ren, renProdD_ren]; rfl
  · show renConsD _ q (renConsD Nat.succ id (σ.covar i)) = renConsD Nat.succ id (renConsD r q (σ.covar i))
    rw [renConsD_ren, renConsD_ren]; rfl

theorem DSub.thenRen_right (σ : DSub) (r q : Nat → Nat) :
    σ.right.thenRen r (liftDIndex q) = (σ.thenRen r q).right := by
  refine ext' (fun i => ?_) (fun i => ?_)
  · show renProdD r _ (renProdD id Nat.succ (σ.var i)) = renProdD id Nat.succ (renProdD r q (σ.var i))
    rw [renProdD_ren, renProdD_ren]; rfl
  · cases i with
    | zero => rfl
    | succ i =>
      show renConsD r _ (renConsD id Nat.succ (σ.covar i)) = renConsD id Nat.succ (renConsD r q (σ.covar i))
      rw [renConsD_ren, renConsD_ren]; rfl

mutual
theorem renProdD_subst (σ : DSub) (r q : Nat → Nat) (x : ProdD) :
    renProdD r q (substProdD σ x) = substProdD (σ.thenRen r q) x := by
  cases x <;> simp only [renProdD, substProdD, renProdD_subst, renConsD_subst, renCmdD_subst,
    thenRen_left, thenRen_right] <;> rfl
termination_by structural x
theorem renConsD_subst (σ : DSub) (r q : Nat → Nat) (x : ConsD) :
    renConsD r q (substConsD σ x) = substConsD (σ.thenRen r q) x := by
  cases x <;> simp only [renConsD, substConsD, renProdD_subst, renConsD_subst, renCmdD_subst,
    thenRen_left, thenRen_right] <;> rfl
termination_by structural x
theorem renCmdD_subst (σ : DSub) (r q : Nat → Nat) (x : CmdD) :
    renCmdD r q (substCmdD σ x) = substCmdD (σ.thenRen r q) x := by
  cases x <;> simp only [renCmdD, substCmdD, renProdD_subst, renConsD_subst]
termination_by structural x
end

theorem DSub.comp_left (τ σ : DSub) : τ.left.comp σ.left = (τ.comp σ).left := by
  refine ext' (fun i => ?_) (fun i => ?_)
  · cases i with
    | zero => rfl
    | succ i =>
      show substProdD τ.left (renProdD Nat.succ id (σ.var i)) =
        renProdD Nat.succ id (substProdD τ (σ.var i))
      rw [substProdD_ren, renProdD_subst]; rfl
  · show substConsD τ.left (renConsD Nat.succ id (σ.covar i)) =
      renConsD Nat.succ id (substConsD τ (σ.covar i))
    rw [substConsD_ren, renConsD_subst]; rfl

theorem DSub.comp_right (τ σ : DSub) : τ.right.comp σ.right = (τ.comp σ).right := by
  refine ext' (fun i => ?_) (fun i => ?_)
  · show substProdD τ.right (renProdD id Nat.succ (σ.var i)) =
      renProdD id Nat.succ (substProdD τ (σ.var i))
    rw [substProdD_ren, renProdD_subst]; rfl
  · cases i with
    | zero => rfl
    | succ i =>
      show substConsD τ.right (renConsD id Nat.succ (σ.covar i)) =
        renConsD id Nat.succ (substConsD τ (σ.covar i))
      rw [substConsD_ren, renConsD_subst]; rfl

mutual
theorem substProdD_comp (τ σ : DSub) (x : ProdD) :
    substProdD τ (substProdD σ x) = substProdD (τ.comp σ) x := by
  cases x <;> simp only [substProdD, substProdD_comp, substConsD_comp, substCmdD_comp,
    comp_left, comp_right] <;> rfl
termination_by structural x
theorem substConsD_comp (τ σ : DSub) (x : ConsD) :
    substConsD τ (substConsD σ x) = substConsD (τ.comp σ) x := by
  cases x <;> simp only [substConsD, substProdD_comp, substConsD_comp, substCmdD_comp,
    comp_left, comp_right] <;> rfl
termination_by structural x
theorem substCmdD_comp (τ σ : DSub) (x : CmdD) :
    substCmdD τ (substCmdD σ x) = substCmdD (τ.comp σ) x := by
  cases x <;> simp only [substCmdD, substProdD_comp, substConsD_comp]
termination_by structural x
end

mutual
theorem substProdD_ident (x : ProdD) : substProdD ident x = x := by
  cases x <;> simp only [substProdD, substProdD_ident, substConsD_ident, substCmdD_ident,
    ident_left, ident_right] <;> rfl
termination_by structural x
theorem substConsD_ident (x : ConsD) : substConsD ident x = x := by
  cases x <;> simp only [substConsD, substProdD_ident, substConsD_ident, substCmdD_ident,
    ident_left, ident_right] <;> rfl
termination_by structural x
theorem substCmdD_ident (x : CmdD) : substCmdD ident x = x := by
  cases x <;> simp only [substCmdD, substProdD_ident, substConsD_ident]
termination_by structural x
end

/-! ## What a cut does to the ambient substitution -/

/-- Extend by a value for the innermost variable. -/
@[expose] def DSub.pushVar (p : ProdD) (σ : DSub) : DSub :=
  ⟨fun | 0 => p | i+1 => σ.var i, σ.covar⟩

/-- Extend by an observer for the innermost covariable. -/
@[expose] def DSub.pushCovar (e : ConsD) (σ : DSub) : DSub :=
  ⟨σ.var, fun | 0 => e | i+1 => σ.covar i⟩

theorem substVarCmdD_left (p : ProdD) (σ : DSub) (c : CmdD) :
    substVarCmdD 0 p (substCmdD σ.left c) = substCmdD (σ.pushVar p) c := by
  rw [substVarCmdD, substCmdD_comp]
  refine congrArg (substCmdD · c) (ext' (fun | 0 => rfl | i+1 => ?_) (fun i => ?_))
  · show substProdD _ (renProdD Nat.succ id (σ.var i)) = σ.var i
    rw [substProdD_ren]
    exact substProdD_ident _
  · show substConsD _ (renConsD Nat.succ id (σ.covar i)) = σ.covar i
    rw [substConsD_ren]
    exact substConsD_ident _

theorem substCovarCmdD_right (e : ConsD) (σ : DSub) (c : CmdD) :
    substCovarCmdD 0 e (substCmdD σ.right c) = substCmdD (σ.pushCovar e) c := by
  rw [substCovarCmdD, substCmdD_comp]
  refine congrArg (substCmdD · c) (ext' (fun i => ?_) (fun | 0 => rfl | i+1 => ?_))
  · show substProdD _ (renProdD id Nat.succ (σ.var i)) = σ.var i
    rw [substProdD_ren]
    exact substProdD_ident _
  · show substConsD _ (renConsD id Nat.succ (σ.covar i)) = σ.covar i
    rw [substConsD_ren]
    exact substConsD_ident _

theorem substPair_left (p q : ProdD) (σ : DSub) (c : CmdD) :
    substCmdD (.pair p q) (substCmdD σ.left.left c) = substCmdD ((σ.pushVar q).pushVar p) c := by
  rw [substCmdD_comp]
  refine congrArg (substCmdD · c) (ext' (fun | 0 => rfl | 1 => rfl | i+2 => ?_) (fun i => ?_))
  · show substProdD _ (renProdD Nat.succ id (renProdD Nat.succ id (σ.var i))) = σ.var i
    rw [substProdD_ren, substProdD_ren]
    exact substProdD_ident _
  · show substConsD _ (renConsD Nat.succ id (renConsD Nat.succ id (σ.covar i))) = σ.covar i
    rw [substConsD_ren, substConsD_ren]
    exact substConsD_ident _

end Aurora.Core.Syntax
end
