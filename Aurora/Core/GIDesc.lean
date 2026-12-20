module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Gate.NoScar
public import Aurora.Core.ModesAndGrades

/-!
# `Aurora.Core.GIDesc` — Graded Indexed Descriptions & Zero-Cost Ornaments (`Orn₀`)

Ported and generalized to the 6-point `Aurora.Core.FIPGrade` skew-semiring:
- `GIBranch I Γ`: dependent field-and-recursion telescope over index type `I` in context `Γ`;
- `GIDesc I`: closed branch table for a positive inductive or record layout;
- `Orn₀` / `DescOrn₀`: zero-cost index & erased-field ornaments preserving exact physical word
  widths (`Orn₀.runtimeWords_eq`, `orn₀_runtimeWords_invariance`, `Orn₀.words_forget`).
-/

public section

namespace Aurora.Core.GIDesc

open Aurora.Core

universe u

/-- One constructor branch of a graded indexed datatype description in field context `Γ`. -/
inductive GIBranch (I : Type u) : Type u → Type (u + 1) where
  | done {Γ : Type u} (out : Γ → I) : GIBranch I Γ
  | field {Γ : Type u} (q : FIPGrade) (A : Γ → Type u)
      (rest : GIBranch I ((γ : Γ) × A γ)) : GIBranch I Γ
  | recur {Γ : Type u} (idx : Γ → I) (rest : GIBranch I Γ) : GIBranch I Γ

/-- Graded indexed datatype description: one closed constructor telescope per tag. -/
structure GIDesc (I : Type u) where
  branches : List (GIBranch I PUnit.{u + 1})

namespace GIBranch

variable {I J : Type u}

/-- Physical words occupied by a constructor cell (`zero`-graded fields occupy 0 physical words). -/
@[expose] def branchWords : {Γ : Type u} → GIBranch I Γ → Nat
  | _, .done _ => 0
  | _, .field q _ rest => branchWords rest + q.runtimeWords
  | _, .recur _ rest => branchWords rest + 1

/-- Number of compile-time erased (`zero`-graded) fields in a branch. -/
@[expose] def ghostFields : {Γ : Type u} → GIBranch I Γ → Nat
  | _, .done _ => 0
  | _, .field q _ rest => ghostFields rest + (1 - q.runtimeWords)
  | _, .recur _ rest => ghostFields rest

/-- Semantic layer interpretation of a branch with recursive family `X : I → Type u`. -/
@[expose] def Interp (X : I → Type u) : {Γ : Type u} → GIBranch I Γ → Γ → Type u
  | _, .done _, _ => PUnit
  | _, .field _ A rest, γ => (a : A γ) × Interp X rest ⟨γ, a⟩
  | _, .recur idx rest, γ => X (idx γ) × Interp X rest γ

/-- Untyped physical word trace of an inhabited branch layer (`zero`-graded fields emit no words). -/
inductive RWord (X : I → Type u) : Type (u + 1) where
  | payload (q : FIPGrade) (A : Type u) (a : A)
  | child (i : I) (x : X i)

@[expose] def RWord.reindex {I' : Type u} (e : I' → I) {X : I → Type u} :
    RWord (fun i' => X (e i')) → RWord X
  | .payload q A a => .payload q A a
  | .child i' x => .child (e i') x

@[expose] def words {X : I → Type u} :
    {Γ : Type u} → (b : GIBranch I Γ) → (γ : Γ) → Interp X b γ → List (RWord X)
  | _, .done _, _, _ => []
  | _, .field q A rest, γ, l =>
      if q = .zero then words rest ⟨γ, l.1⟩ l.2
      else .payload q (A γ) l.1 :: words rest ⟨γ, l.1⟩ l.2
  | _, .recur idx rest, γ, l => .child (idx γ) l.1 :: words rest γ l.2

theorem words_length {X : I → Type u} {Γ : Type u} (b : GIBranch I Γ) (γ : Γ)
    (l : Interp X b γ) : (words b γ l).length = branchWords b := by
  induction b with
  | done => rfl
  | field q A rest ih =>
    by_cases hq : q = .zero
    · simp [words, branchWords, FIPGrade.runtimeWords, hq, ih]
    · simp [words, branchWords, FIPGrade.runtimeWords, hq, ih]
  | recur idx rest ih =>
    simp [words, branchWords, ih]

end GIBranch

/-- Per-constructor physical word counts of a `GIDesc`. -/
@[expose] def runtimeWords {I : Type u} (D : GIDesc I) : List Nat :=
  D.branches.map GIBranch.branchWords

/-- Zero-cost ornament `Orn₀ e π b' b`: inserts `zero`-graded fields and refines indices along `e`
without adding, dropping, or reordering any physical runtime word. -/
inductive Orn₀ {I' I : Type u} (e : I' → I) :
    {Γ' Γ : Type u} → (Γ' → Γ) → GIBranch I' Γ' → GIBranch I Γ → Type (u + 1) where
  | done {Γ' Γ : Type u} {π : Γ' → Γ} {out' : Γ' → I'} {out : Γ → I}
      (h : ∀ γ', e (out' γ') = out (π γ')) : Orn₀ e π (.done out') (.done out)
  | keep {Γ' Γ : Type u} {π : Γ' → Γ} (q : FIPGrade) (A : Γ → Type u)
      {rest' : GIBranch I' ((γ' : Γ') × A (π γ'))} {rest : GIBranch I ((γ : Γ) × A γ)}
      (t : Orn₀ e (fun p : (γ' : Γ') × A (π γ') => (⟨π p.1, p.2⟩ : (γ : Γ) × A γ)) rest' rest) :
      Orn₀ e π (.field q (fun γ' => A (π γ')) rest') (.field q A rest)
  | recur {Γ' Γ : Type u} {π : Γ' → Γ} {idx' : Γ' → I'} {idx : Γ → I}
      {rest' : GIBranch I' Γ'} {rest : GIBranch I Γ}
      (h : ∀ γ', e (idx' γ') = idx (π γ')) (t : Orn₀ e π rest' rest) :
      Orn₀ e π (.recur idx' rest') (.recur idx rest)
  | insert {Γ' Γ : Type u} {π : Γ' → Γ} (A' : Γ' → Type u)
      {rest' : GIBranch I' ((γ' : Γ') × A' γ')} {b : GIBranch I Γ}
      (t : Orn₀ e (fun p : (γ' : Γ') × A' γ' => π p.1) rest' b) :
      Orn₀ e π (.field .zero A' rest') b

namespace Orn₀

variable {I' I : Type u} {e : I' → I}

theorem branchWords_eq {Γ' Γ : Type u} {π : Γ' → Γ} {b' : GIBranch I' Γ'} {b : GIBranch I Γ}
    (t : Orn₀ e π b' b) : GIBranch.branchWords b' = GIBranch.branchWords b := by
  induction t with
  | done => rfl
  | keep q A t ih => simp [GIBranch.branchWords, ih]
  | recur h t ih => simp [GIBranch.branchWords, ih]
  | insert A' t ih => simp [GIBranch.branchWords, FIPGrade.runtimeWords, ih]

@[expose] def forget (X : I → Type u) : {Γ' Γ : Type u} → {π : Γ' → Γ} → {b' : GIBranch I' Γ'} →
    {b : GIBranch I Γ} → Orn₀ e π b' b → (γ' : Γ') →
    GIBranch.Interp (fun i' => X (e i')) b' γ' → GIBranch.Interp X b (π γ')
  | _, _, _, _, _, .done _, _, _ => ⟨⟩
  | _, _, _, _, _, .keep _ _ t, γ', l => ⟨l.1, forget X t ⟨γ', l.1⟩ l.2⟩
  | _, _, _, _, _, .recur h t, γ', l => ⟨h γ' ▸ l.1, forget X t γ' l.2⟩
  | _, _, _, _, _, .insert _ t, γ', l => forget X t ⟨γ', l.1⟩ l.2

private theorem child_cast {X : I → Type u} {i j : I} (h : i = j) (x : X i) :
    GIBranch.RWord.child j (h ▸ x) = GIBranch.RWord.child i x := by
  subst h; rfl

/-- Zero-cost physical memory representation theorem: forgetting an `Orn₀` ornament leaves the
exact sequence of runtime words intact. -/
theorem words_forget (X : I → Type u) {Γ' Γ : Type u} {π : Γ' → Γ} {b' : GIBranch I' Γ'}
    {b : GIBranch I Γ} (t : Orn₀ e π b' b) (γ' : Γ')
    (l : GIBranch.Interp (fun i' => X (e i')) b' γ') :
    GIBranch.words b (π γ') (forget X t γ' l) =
      (GIBranch.words b' γ' l).map (GIBranch.RWord.reindex e) := by
  induction t with
  | done => rfl
  | keep q A t ih =>
    by_cases hq : q = .zero
    · simp only [GIBranch.words, forget, hq, ↓reduceIte]
      exact ih ⟨γ', l.1⟩ l.2
    · simp only [GIBranch.words, forget, hq, ↓reduceIte, List.map_cons, GIBranch.RWord.reindex]
      exact congrArg _ (ih ⟨γ', l.1⟩ l.2)
  | recur h t ih =>
    simp only [GIBranch.words, forget, List.map_cons, GIBranch.RWord.reindex]
    rw [child_cast (X := X) (h γ') l.1]
    exact congrArg _ (ih γ' l.2)
  | insert A' t ih =>
    simp only [GIBranch.words, forget, ↓reduceIte]
    exact ih ⟨γ', l.1⟩ l.2

end Orn₀

/-- Pointwise ornament across all constructor branches of a `GIDesc`. -/
inductive DescOrn₀ {I' I : Type u} (e : I' → I) :
    List (GIBranch I' PUnit.{u + 1}) → List (GIBranch I PUnit.{u + 1}) → Type (u + 1) where
  | nil : DescOrn₀ e [] []
  | cons {b' : GIBranch I' PUnit.{u + 1}} {b : GIBranch I PUnit.{u + 1}}
      {bs' : List (GIBranch I' PUnit.{u + 1})} {bs : List (GIBranch I PUnit.{u + 1})}
      (t : Orn₀ e (fun γ => γ) b' b) (ts : DescOrn₀ e bs' bs) :
      DescOrn₀ e (b' :: bs') (b :: bs)

theorem DescOrn₀.map_branchWords {I' I : Type u} {e : I' → I}
    {bs' : List (GIBranch I' PUnit.{u + 1})} {bs : List (GIBranch I PUnit.{u + 1})}
    (t : DescOrn₀ e bs' bs) :
    bs'.map GIBranch.branchWords = bs.map GIBranch.branchWords := by
  induction t with
  | nil => rfl
  | cons t ts ih => simp [List.map_cons, t.branchWords_eq, ih]

/-- **Zero-Cost Ornament Width Invariance (`orn₀_runtimeWords_invariance`):**
Any `DescOrn₀` ornament preserves the exact per-constructor runtime word widths. -/
theorem orn₀_runtimeWords_invariance {I' I : Type u} {e : I' → I}
    {D' : GIDesc I'} {D : GIDesc I}
    (t : DescOrn₀ e D'.branches D.branches) : runtimeWords D' = runtimeWords D :=
  t.map_branchWords

end Aurora.Core.GIDesc

end

#verify_constructive
  Aurora.Core.GIDesc.GIBranch.words_length
  Aurora.Core.GIDesc.Orn₀.branchWords_eq
  Aurora.Core.GIDesc.Orn₀.words_forget
  Aurora.Core.GIDesc.orn₀_runtimeWords_invariance
