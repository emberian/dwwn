module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.ABTAndCAM
public import Aurora.Proof.PresSquares

public section

namespace Aurora.Core.Judge

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Proof.PresSquares

/-! ## 1. Execution Trust Lattice (`ExecModel`) & Complete `JudgeSpec` Contract -/

/-- Five-tier execution trust ceiling for certificate checkers
(`kernelOnly ⊑ leanKernel ⊑ compiledExtractor ⊑ externalFFI ⊑ unverifiedHint`). -/
inductive ExecModel where
  | kernelOnly
  | leanKernel
  | compiledExtractor
  | externalFFI
  | unverifiedHint
  deriving DecidableEq, Repr, Inhabited

namespace ExecModel

@[expose] def rank : ExecModel → Nat
  | .kernelOnly        => 0
  | .leanKernel        => 1
  | .compiledExtractor => 2
  | .externalFFI       => 3
  | .unverifiedHint    => 4

@[expose] def le (a b : ExecModel) : Bool :=
  decide (a.rank ≤ b.rank)

theorem le_refl (m : ExecModel) : m.le m = true := by
  cases m <;> rfl

theorem le_trans {a b c : ExecModel} : a.le b = true → b.le c = true → a.le c = true := by
  cases a <;> cases b <;> cases c <;> decide

end ExecModel

/-- Trust preorder predicate `trustLe a b := a.le b` (`kernelOnly ⊑ leanKernel ⊑ ... ⊑ unverifiedHint`). -/
@[expose] def trustLe (a b : ExecModel) : Bool :=
  a.le b

theorem trustLe_refl (m : ExecModel) : trustLe m m = true :=
  ExecModel.le_refl m

theorem trustLe_trans {a b c : ExecModel} :
    trustLe a b = true → trustLe b c = true → trustLe a c = true :=
  ExecModel.le_trans

theorem trustLe_leanKernel_mono {m₁ m₂ : ExecModel}
    (h1 : trustLe .leanKernel m₁ = true) (h12 : trustLe m₁ m₂ = true) :
    trustLe .leanKernel m₂ = true :=
  trustLe_trans h1 h12

/-- Explicit acceptance or diagnostic refusal verdict of a registered judge. -/
inductive JudgeVerdict (Err : Type) where
  | ok
  | refused (err : Err)
  deriving DecidableEq, Repr

/-- Complete anti-cosplay certificate judge specification (`JudgeSpec`):
bundles soundness, budget/trust monotonicity, claim binding, inhabitedness, planted refusal,
and optional sound refutation clauses (`refutes` / `refuted`). -/
structure JudgeSpec (Claim Cert Err : Type) where
  check          : ExecModel → Nat → Claim → Cert → JudgeVerdict Err
  Meaning        : Claim → Prop
  sound          : ∀ m b c cert, check m b c cert = .ok → Meaning c
  mono_budget    : ∀ m b₁ b₂ c cert, b₁ ≤ b₂ → check m b₁ c cert = .ok → check m b₂ c cert = .ok
  mono_trust     : ∀ m₁ m₂ b c cert, m₁.le m₂ = true → check m₁ b c cert = .ok → check m₂ b c cert = .ok
  bindsClaim     : ∃ c₁ c₂ cert, c₁ ≠ c₂ ∧
                     (∃ m b, check m b c₁ cert = .ok) ∧
                     (∀ m b, check m b c₂ cert ≠ .ok)
  inhabited_good : ∃ m b c cert, check m b c cert = .ok
  planted_bad    : ∃ m b c cert err, check m b c cert = .refused err
  refutes        : Err → Bool := fun _ => false
  refuted        : ∀ m b c cert err,
                     check m b c cert = .refused err → refutes err = true → ¬ Meaning c :=
                   by intro _ _ _ _ _ _ h; cases h

/-- **Anti-Cosplay Unregistrability (`trivial_unregistrable`):**
No rubber-stamp checker satisfying `∀ m b c cert, check m b c cert = .ok` can ever inhabit
`JudgeSpec`: `planted_bad` strictly refutes it. -/
theorem trivial_unregistrable {Claim Cert Err : Type}
    (J : JudgeSpec Claim Cert Err)
    (hTriv : ∀ m b c cert, J.check m b c cert = .ok) : False := by
  obtain ⟨m, b, c, cert, err, hRef⟩ := J.planted_bad
  rw [hTriv m b c cert] at hRef
  cases hRef

/-- Structure-preserving translation between two registered `JudgeSpec`s (`mapObj`, `mapCert`,
`mapClause`) transporting both acceptance soundness and live refusal clauses. -/
structure JudgeTranslation {Claim₁ Cert₁ Err₁ Claim₂ Cert₂ Err₂ : Type}
    (J₁ : JudgeSpec Claim₁ Cert₁ Err₁)
    (J₂ : JudgeSpec Claim₂ Cert₂ Err₂) where
  mapObj          : Claim₁ → Claim₂
  mapCert         : Cert₁ → Cert₂
  mapClause       : Err₁ → Err₂
  ok_sim          : ∀ m b c cert,
                      J₁.check m b c cert = .ok →
                      J₂.check m b (mapObj c) (mapCert cert) = .ok
  ref_sim         : ∀ m b c cert err,
                      J₁.check m b c cert = .refused err →
                      J₂.check m b (mapObj c) (mapCert cert) = .refused (mapClause err)
  meaning_reflect : ∀ c, J₂.Meaning (mapObj c) → J₁.Meaning c

namespace JudgeTranslation

@[expose] def id {Claim Cert Err : Type} (J : JudgeSpec Claim Cert Err) :
    JudgeTranslation J J where
  mapObj c := c
  mapCert cert := cert
  mapClause err := err
  ok_sim _ _ _ _ h := h
  ref_sim _ _ _ _ _ h := h
  meaning_reflect _ h := h

@[expose] def comp {Claim₁ Cert₁ Err₁ Claim₂ Cert₂ Err₂ Claim₃ Cert₃ Err₃ : Type}
    {J₁ : JudgeSpec Claim₁ Cert₁ Err₁}
    {J₂ : JudgeSpec Claim₂ Cert₂ Err₂}
    {J₃ : JudgeSpec Claim₃ Cert₃ Err₃}
    (T₁ : JudgeTranslation J₁ J₂) (T₂ : JudgeTranslation J₂ J₃) :
    JudgeTranslation J₁ J₃ where
  mapObj c := T₂.mapObj (T₁.mapObj c)
  mapCert cert := T₂.mapCert (T₁.mapCert cert)
  mapClause err := T₂.mapClause (T₁.mapClause err)
  ok_sim m b c cert h := T₂.ok_sim m b (T₁.mapObj c) (T₁.mapCert cert) (T₁.ok_sim m b c cert h)
  ref_sim m b c cert err h :=
    T₂.ref_sim m b (T₁.mapObj c) (T₁.mapCert cert) (T₁.mapClause err) (T₁.ref_sim m b c cert err h)
  meaning_reflect c h := T₁.meaning_reflect c (T₂.meaning_reflect (T₁.mapObj c) h)

/-- **Judge Translation Soundness (`JudgeTranslation.sound`):**
Every claim accepted by `J₁` translates into a semantically true claim in both `J₂` and `J₁`. -/
theorem sound {Claim₁ Cert₁ Err₁ Claim₂ Cert₂ Err₂ : Type}
    {J₁ : JudgeSpec Claim₁ Cert₁ Err₁} {J₂ : JudgeSpec Claim₂ Cert₂ Err₂}
    (T : JudgeTranslation J₁ J₂) (m : ExecModel) (b : Nat) (c : Claim₁) (cert : Cert₁)
    (hOk : J₁.check m b c cert = .ok) :
    J₂.Meaning (T.mapObj c) ∧ J₁.Meaning c := by
  have h2 := T.ok_sim m b c cert hOk
  have hm2 := J₂.sound m b (T.mapObj c) (T.mapCert cert) h2
  exact ⟨hm2, T.meaning_reflect c hm2⟩

/-- **Judge Translation Preserves Planted Refusal (`JudgeTranslation.preserves_planted_bad`):**
Transports `J₁.planted_bad` into a live refusal of `J₂` at `T.mapClause err`. -/
theorem preserves_planted_bad {Claim₁ Cert₁ Err₁ Claim₂ Cert₂ Err₂ : Type}
    {J₁ : JudgeSpec Claim₁ Cert₁ Err₁} {J₂ : JudgeSpec Claim₂ Cert₂ Err₂}
    (T : JudgeTranslation J₁ J₂) :
    ∃ m b c cert err,
      J₂.check m b (T.mapObj c) (T.mapCert cert) = .refused (T.mapClause err) := by
  obtain ⟨m, b, c, cert, err, hRef⟩ := J₁.planted_bad
  exact ⟨m, b, c, cert, err, T.ref_sim m b c cert err hRef⟩

end JudgeTranslation

/-- Total list lookup without bounds panics. -/
@[expose] def nthStep? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => nthStep? xs i

/-- Runtime proof checkers index the certificate and its rules once. -/
theorem getElem?_toArray_eq_nthStep? {α : Type} (xs : List α) (i : Nat) :
    xs.toArray[i]? = nthStep? xs i := by
  rw [List.getElem?_toArray]
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

namespace DagMemo

variable {α : Type}

/-- A cache entry must describe the answer at its own index. A missing entry
imposes no condition on the corresponding proof step. -/
@[expose] def Valid (P : Nat → α → Prop) (cache : Array (Option α)) : Prop :=
  ∀ i a, cache[i]? = some (some a) → P i a

theorem Valid.empty (P : Nat → α → Prop) (n : Nat) :
    Valid P (Array.replicate n none) := by
  intro i a hit
  rw [Array.getElem?_replicate] at hit
  split at hit <;> cases hit

theorem Valid.write {P : Nat → α → Prop} {cache : Array (Option α)} {i : Nat} {a : α}
    (ok : Valid P cache) (h : P i a) :
    Valid P (cache.setIfInBounds i (some a)) := by
  intro j b hit
  rw [Array.getElem?_setIfInBounds] at hit
  split at hit
  · rename_i eq
    subst j
    split at hit
    · cases hit
      exact h
    · cases hit
  · exact ok j b hit

end DagMemo

end Aurora.Core.Judge

end
