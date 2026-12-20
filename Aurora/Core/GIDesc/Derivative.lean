module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Core.GIDesc
public import Aurora.Core.BunchedUmem.ViewPcm

/-! Indexed one-hole contexts. Recursive slots are independent of the field
context, so removing a child never discards a dependent field or its codec. -/
public section
namespace Aurora.Core.GIDesc

open GIBranch
universe u
variable {I Γ : Type u} {X : I → Type u}

@[expose] def GIBranch.positions : {Δ : Type u} → (b : GIBranch I Δ) → List b.Pos
  | _, .done _ => []
  | _, .field _ _ r => r.positions
  | _, .recur _ r => none :: r.positions.map some

theorem GIBranch.positions_complete (b : GIBranch I Γ) (p : b.Pos) : p ∈ b.positions := by
  induction b with
  | done => exact nomatch p
  | field _ _ _ ih => exact ih p
  | recur _ _ ih =>
    cases p with
    | none => exact List.mem_cons_self
    | some p => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (ih p))

theorem GIBranch.positions_unique (b : GIBranch I Γ) : b.positions.Nodup := by
  induction b with
  | done => exact List.nodup_nil
  | field _ _ _ ih => exact ih
  | recur _ r ih =>
    change (none :: r.positions.map some).Nodup
    rw [List.nodup_cons]
    exact ⟨by simp, ih.map some (fun _ _ ne h => ne (Option.some.inj h))⟩

@[expose] def GIBranch.deriv : {Δ : Type u} → (b : GIBranch I Δ) → b.Pos → GIBranch I Δ
  | _, .done _, p => nomatch p
  | _, .field q A r, p => .field q A (r.deriv p)
  | _, .recur i r, p => Option.casesOn p r (fun j => .recur i (r.deriv j))

def GIDesc.deriv (D : GIDesc I) : GIDesc I :=
  ⟨D.branches.flatMap fun b => b.positions.map b.deriv⟩

theorem deriv_mem (D : GIDesc I) (a : D.Tag) (p : (D.branch a).Pos) :
    (D.branch a).deriv p ∈ D.deriv.branches :=
  List.mem_flatMap.mpr ⟨_, List.get_mem _ _, List.mem_map_of_mem (positions_complete _ p)⟩

def holeIdx : {Δ : Type u} → (b : GIBranch I Δ) → (p : b.Pos) → (δ : Δ) →
    Interp X (b.deriv p) δ → I
  | _, .done _, p, _, _ => nomatch p
  | _, .field _ _ r, p, δ, c => holeIdx r p ⟨δ, c.1⟩ c.2
  | _, .recur i r, p, δ, c =>
    Option.casesOn (motive := fun j => Interp X ((GIBranch.recur i r).deriv j) δ → I) p
      (fun _ => i δ) (fun j z => holeIdx r j δ z.2) c

abbrev Focus (X : I → Type u) (b : GIBranch I Γ) (p : b.Pos) (γ : Γ) :=
  (c : Interp X (b.deriv p) γ) × X (holeIdx (X := X) b p γ c)

def plug : {Δ : Type u} → (b : GIBranch I Δ) → (p : b.Pos) → (δ : Δ) →
    Focus X b p δ → Interp X b δ
  | _, .done _, p, _, _ => nomatch p
  | _, .field _ _ r, p, δ, f => ⟨f.1.1, plug r p ⟨δ,f.1.1⟩ ⟨f.1.2,f.2⟩⟩
  | _, .recur i r, p, δ, f =>
    Option.casesOn (motive := fun j => Focus X (.recur i r) j δ → Interp X (.recur i r) δ) p
      (fun z => ⟨z.2,z.1⟩) (fun j z => ⟨z.1.1,plug r j δ ⟨z.1.2,z.2⟩⟩) f

def unplug : {Δ : Type u} → (b : GIBranch I Δ) → (p : b.Pos) → (δ : Δ) →
    Interp X b δ → Focus X b p δ
  | _, .done _, p, _, _ => nomatch p
  | _, .field _ _ r, p, δ, l =>
    let f := unplug r p ⟨δ,l.1⟩ l.2
    ⟨⟨l.1,f.1⟩,f.2⟩
  | _, .recur i r, p, δ, l =>
    Option.casesOn (motive := fun j => Focus X (.recur i r) j δ) p ⟨l.2,l.1⟩ fun j =>
      let f := unplug r j δ l.2
      ⟨⟨l.1,f.1⟩,f.2⟩

theorem plug_sound (b : GIBranch I Γ) (p : b.Pos) (γ : Γ) (l : Interp X b γ) :
    plug b p γ (unplug b p γ l) = l := by
  induction b with
  | done => exact nomatch p
  | field _ _ r ih => exact congrArg (Sigma.mk l.1) (ih p ⟨γ,l.1⟩ l.2)
  | recur _ r ih =>
    cases p with
    | none => rfl
    | some p => exact congrArg (Prod.mk l.1) (ih p γ l.2)

theorem unplug_plug (b : GIBranch I Γ) (p : b.Pos) (γ : Γ) (f : Focus X b p γ) :
    unplug b p γ (plug b p γ f) = f := by
  induction b with
  | done => exact nomatch p
  | field q A r ih =>
    exact congrArg (fun t : Focus X r p ⟨γ,f.1.1⟩ =>
      (⟨⟨f.1.1,t.1⟩,t.2⟩ : Focus X (.field q A r) p γ)) (ih p _ ⟨f.1.2,f.2⟩)
  | recur i r ih =>
    cases p with
    | none => rfl
    | some p =>
      exact congrArg (fun t : Focus X r p γ =>
        (⟨⟨f.1.1,t.1⟩,t.2⟩ : Focus X (.recur i r) (some p) γ)) (ih p _ ⟨f.1.2,f.2⟩)

theorem plug_index (b : GIBranch I Γ) (p : b.Pos) (γ : Γ) (f : Focus X b p γ) :
    b.outIdx γ (plug b p γ f) = (b.deriv p).outIdx γ f.1 := by
  induction b with
  | done => exact nomatch p
  | field _ _ r ih => exact ih p ⟨γ,f.1.1⟩ ⟨f.1.2,f.2⟩
  | recur _ r ih =>
    cases p with
    | none => rfl
    | some p => exact ih p γ ⟨f.1.2,f.2⟩

theorem deriv_arity (b : GIBranch I Γ) (p : b.Pos) :
    (b.deriv p).branchWords + 1 = b.branchWords ∧
    (b.deriv p).positions.length + 1 = b.positions.length := by
  induction b with
  | done => exact nomatch p
  | field q A r ih =>
    exact ⟨(Nat.add_right_comm _ _ _).trans (congrArg (· + q.runtimeWords) (ih p).1), (ih p).2⟩
  | recur i r ih =>
    cases p with
    | none => exact ⟨rfl, by change r.positions.length + 1 = (none :: r.positions.map some).length; simp⟩
    | some p => exact ⟨congrArg Nat.succ (ih p).1, by
      change (none :: (r.deriv p).positions.map some).length + 1 = (none :: r.positions.map some).length
      simp [(ih p).2]⟩

def derivLayout : {Δ : Type u} → (b : GIBranch I Δ) → (p : b.Pos) →
    WordLayout b → WordLayout (b.deriv p)
  | _, .done _, p, _ => nomatch p
  | _, .field _ _ r, p, L => ⟨L.1, derivLayout r p L.2⟩
  | _, .recur i r, p, L =>
    Option.casesOn (motive := fun j => WordLayout ((GIBranch.recur i r).deriv j)) p L
      (fun j => derivLayout r j L)

/-- Child pointers form a contiguous table. Payloads follow in codec order. -/
@[expose] def payload (b : GIBranch I Γ) (L : WordLayout b) (γ : Γ) (s : b.Shape γ) : Writer :=
  emit b L γ s (fun _ => id)

theorem deriv_payload (b : GIBranch I Γ) (p : b.Pos) (L : WordLayout b) (γ : Γ)
    (s : b.Shape γ) :
    payload (b.deriv p) (derivLayout b p L) γ (unplug b p γ s).1 = payload b L γ s := by
  induction b with
  | done => exact nomatch p
  | field q A r ih =>
    funext acc
    exact congrFun (ih p L.2 ⟨γ,s.1⟩ s.2)
      (if h : q = .zero then acc else acc ++ ((L.1 γ h).2.encode s.1).toArray)
  | recur i r ih =>
    cases p with
    | none => rfl
    | some p => exact ih p L γ s.2

/-- One degree word, a pointer per child, and the serialized tag and payload. -/
@[expose] def cellWords (tag : Nat) (b : GIBranch I Γ) (L : WordLayout b) (γ : Γ) (s : b.Shape γ) :=
  1 + b.positions.length + (payload b L γ s (tagWords tag)).size

@[expose] def frameWords (tag : Nat) (b : GIBranch I Γ) (p : b.Pos) (L : WordLayout b)
    (γ : Γ) (s : b.Shape γ) :=
  cellWords tag (b.deriv p) (derivLayout b p L) γ (unplug b p γ s).1 + 1

theorem deriv_frame_physical_words_eq (tag : Nat) (b : GIBranch I Γ) (p : b.Pos)
    (L : WordLayout b) (γ : Γ) (s : b.Shape γ) :
    frameWords tag b p L γ s = cellWords tag b L γ s := by
  unfold frameWords cellWords
  rw [deriv_payload, Nat.add_right_comm, Nat.add_assoc 1 _ 1, (deriv_arity b p).2]

end Aurora.Core.GIDesc
end
