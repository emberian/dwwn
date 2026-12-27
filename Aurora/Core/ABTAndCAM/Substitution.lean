module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ABTAndCAM.Kernel
import Std.Data.HashMap.Basic

public section
namespace Aurora.Core.ABT
open Aurora.Core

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

/-! ## Sharing-preserving substitution

A term is first measured against a visit budget, which reads and allocates
nothing. A small term is substituted by plain recursion. A larger one is
substituted with a cache keyed by node address and cutoff. Only a subterm whose expansion exceeds a small budget is
cached, so each such shared subterm is rebuilt once per cutoff, and an
unshared term pays for few cache operations. -/

private def substLeaf (arg : ABT) (d i : Nat) : {u : ABT // u = substAt d arg (.bvar i)} :=
  if h : d = 0 ∧ i = 0 then
    ⟨arg, by rw [h.1, h.2]; exact (rename_id arg).symm⟩
  else ⟨substAtEnv d arg i, rfl⟩

mutual
  /-- What remains of a visit budget after counting the nodes of a term.
  Zero means the term reaches the budget. Reads only, allocates nothing. -/
  private def budgetLeft : Nat → ABT → Nat
    | 0, _ => 0
    | b+1, .bvar _ => b
    | b+1, .node _ kids => budgetLeftKids b kids
  termination_by structural _ t => t

  private def budgetLeftKids : Nat → {ks : List Nat} → ScopedKids ks → Nat
    | b, _, .nil => b
    | b, _, .cons _ x xs => budgetLeftKids (budgetLeft b x) xs
  termination_by structural _ _ ts => ts
end

mutual
  /-- Substitution by plain recursion, with the cutoff carried directly
  rather than through a chain of lifted environments. -/
  private def substDirect (arg : ABT) (d : Nat) : (t : ABT) → {u : ABT // u = substAt d arg t}
    | .bvar i => substLeaf arg d i
    | .node op kids =>
      let us := substDirectKids arg d kids
      ⟨.node op us.val, congrArg (ABT.node op) us.property⟩
  termination_by structural t => t

  private def substDirectKids (arg : ABT) (d : Nat) :
      {ks : List Nat} → (ts : ScopedKids ks) → {us // us = substKids (substAtEnv d arg) ts}
    | _, .nil => ⟨.nil, rfl⟩
    | _, .cons n x xs =>
      let y := substDirect arg (d+n) x
      let ys := substDirectKids arg d xs
      ⟨.cons n y.val ys.val, by rw [y.property, ys.property, substKids, liftSubst_substAtEnv]; rfl⟩
  termination_by structural _ ts => ts
end

private abbrev SubstMemo (arg : ABT) :=
  Std.HashMap (USize × Nat) ((d : Nat) × (t : ABT) × {u : ABT // u = substAt d arg t})

/-- The cache keeps each key alive, so a live address names one node. The
cutoff and the whole tree are still compared before a result is reused. -/
private def substHit {arg : ABT} (cache : SubstMemo arg) (addr : USize) (d : Nat) (t : ABT) :
    Option {u : ABT // u = substAt d arg t} := do
  let ⟨n, x, u⟩ ← cache[(addr, d)]?
  if h : n = d ∧ withPtrEq x t (fun _ => abtEq x t)
      (fun eq => by subst x; exact abtEq_refl t) = true then
    return ⟨u.val, by rw [u.property, h.1, eq_of_abtEq h.2]⟩
  none

mutual
  private def substVisit {R : Type} [Subsingleton R] (arg : ABT) (d : Nat) (t : ABT)
      (cache : SubstMemo arg) (k : SubstMemo arg → {u : ABT // u = substAt d arg t} → R) : R :=
    match (generalizing := false) h : t with
    | .bvar i => k cache ⟨(substLeaf arg d i).val, by rw [h]; exact (substLeaf arg d i).property⟩
    | .node op kids =>
      withPtrAddr t (fun addr =>
        match substHit cache addr d t with
        | some u => k cache u
        | none =>
          if budgetLeft 64 t != 0 then k cache (substDirect arg d t) else
          substVisitKids arg d kids cache fun m us =>
            let u : {u : ABT // u = substAt d arg t} :=
              ⟨.node op us.val, by rw [h]; exact congrArg (ABT.node op) us.property⟩
            k (m.insert (addr, d) ⟨d, t, u⟩) u)
        (fun _ _ => Subsingleton.elim _ _)
  termination_by structural t

  private def substVisitKids {R : Type} [Subsingleton R] (arg : ABT) (d : Nat) {ks : List Nat}
      (ts : ScopedKids ks) (cache : SubstMemo arg)
      (k : SubstMemo arg → {us // us = substKids (substAtEnv d arg) ts} → R) : R :=
    match ts, k with
    | .nil, done => done cache ⟨.nil, rfl⟩
    | .cons n x xs, done =>
      substVisit arg (d+n) x cache fun m y =>
        substVisitKids arg d xs m fun m ys =>
          done m ⟨.cons n y.val ys.val, by
            rw [y.property, ys.property, substKids, liftSubst_substAtEnv]; rfl⟩
  termination_by structural ts
end

private def substShared (d : Nat) (arg t : ABT) : {u : ABT // u = substAt d arg t} :=
  letI : Subsingleton {u : ABT // u = substAt d arg t} :=
    ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩
  substVisit arg d t ∅ fun _ u => u

def substAtMemo (d : Nat) (arg t : ABT) : ABT :=
  if budgetLeft 4096 t != 0 then (substDirect arg d t).val else (substShared d arg t).val

@[csimp] theorem substAt_csimp : @substAt = @substAtMemo := by
  funext d arg t
  unfold substAtMemo
  split
  · exact (substDirect arg d t).property.symm
  · exact (substShared d arg t).property.symm

end Aurora.Core.ABT
end
