module
public import Aurora.Core.Syntax

/-! # Recover intrinsic context witnesses from arena indices

A split checks the two demands against the supply at every position.
Variable lookup checks the actual de Bruijn position even in contexts
with repeated types, and checks weakening of all unused linear entries.
-/

public section
namespace Aurora.Core.ArenaDecoder
open Aurora.Core.Syntax

variable {Sig : AlgSig}

@[expose] def unused? : (D : List (BindEntry Sig)) → Option (UnusedCtx D)
  | [] => some .nil
  | e :: D =>
    if h : FIPGrade.SubFIP .zero e.grade then (unused? D).map (.cons h)
    else none

theorem unused?_eq {D : List (BindEntry Sig)} (u : UnusedCtx D) :
    unused? D = some u := by
  induction u with
  | nil => rfl
  | cons h _ ih => simp only [unused?, h, ↓reduceDIte, ih, Option.map_some]

instance {D : List (BindEntry Sig)} : Subsingleton (UnusedCtx D) where
  allEq u v := Option.some.inj ((unused?_eq u).symm.trans (unused?_eq v))

@[expose] def split? : (D₁ D₂ D : List (BindEntry Sig)) → Option (SplitCtx D₁ D₂ D)
  | [], [], [] => some .nil
  | ⟨a₁,g₁,s₁⟩ :: L, ⟨a₂,g₂,s₂⟩ :: R, ⟨a,g,s⟩ :: D =>
    if types : a₁ = a ∧ a₂ = a ∧ s₁ = s ∧ s₂ = s then
      if grades : g₁.add g₂ ≠ .bot ∧ FIPGrade.SubFIP (g₁.add g₂) g then
        (split? L R D).map fun rest => by
          obtain ⟨rfl,rfl,rfl,rfl⟩ := types
          exact .cons grades.1 grades.2 rest
      else none
    else none
  | _, _, _ => none

theorem split?_eq {D₁ D₂ D : List (BindEntry Sig)} (sp : SplitCtx D₁ D₂ D) :
    split? D₁ D₂ D = some sp := by
  induction sp with
  | nil => rfl
  | cons h g _ ih =>
    rw [split?, dite_eq_left ⟨rfl,rfl,rfl,rfl⟩, dite_eq_left ⟨h,g⟩, ih]
    rfl

@[expose] def phiIdx {Φ a s} : PhiVar (Sig := Sig) Φ a s → Nat
  | .here _ => 0
  | .there v => phiIdx v + 1

@[expose] def deltaIdx {D a s} : DeltaVar (Sig := Sig) D a s → Nat
  | .here .. => 0
  | .there _ v => deltaIdx v + 1

@[expose] def phi? : (Φ : List (Ty Sig × SecrecyLabel)) → (a : Ty Sig) → (s : SecrecyLabel) →
    Nat → Option (PhiVar Φ a s)
  | [], _, _, _ => none
  | (b,l) :: _, a, s, 0 =>
    if ty : b = a then
      if sec : l.le s = true then some (by subst a; exact .here sec)
      else none
    else none
  | _ :: Φ, a, s, i+1 => (phi? Φ a s i).map .there

@[simp] theorem phi?_idx {Φ a s} (v : PhiVar (Sig := Sig) Φ a s) :
    phi? Φ a s (phiIdx v) = some v := by
  induction v with
  | here h => rw [phiIdx, phi?, dite_eq_left rfl, dite_eq_left h]
  | there _ ih => rw [phiIdx, phi?, ih]; rfl

@[expose] def delta? : (D : List (BindEntry Sig)) → (a : Ty Sig) →
    (s : SecrecyLabel) → Nat → Option (DeltaVar D a s)
  | [], _, _, _ => none
  | ⟨b,g,l⟩ :: D, a, s, 0 =>
    if ty : b = a then
      if ok : FIPGrade.SubFIP .lin g ∧ l.le s = true then
        (unused? D).map fun u => by subst a; exact .here ok.1 ok.2 u
      else none
    else none
  | e :: D, a, s, i+1 =>
    if h : FIPGrade.SubFIP .zero e.grade then (delta? D a s i).map (.there h)
    else none

@[simp] theorem delta?_idx {D a s} (v : DeltaVar (Sig := Sig) D a s) :
    delta? D a s (deltaIdx v) = some v := by
  induction v with
  | here h g u =>
    rw [deltaIdx, delta?, dite_eq_left rfl, dite_eq_left ⟨h,g⟩, unused?_eq u]
    rfl
  | there h _ ih => rw [deltaIdx, delta?, dite_eq_left h, ih]; rfl

end Aurora.Core.ArenaDecoder
end
