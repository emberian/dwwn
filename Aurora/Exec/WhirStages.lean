module

public import Aurora.Exec.WhirOracle
public import Aurora.Exec.WhirSumcheck

/-!
# WHIR stage geometry and linear constraint accumulation

After committing to a reduced table, the next round must check the new
out-of-domain answer and every shifted opening of the old table. Add
each evaluation constraint with the same power of β on both sides, in
transcript order (WHIR §2.1.3). The concrete recursion, commitment format
and verifier live together in `WhirStages384`.
-/

set_option autoImplicit false

public section
namespace Aurora.Exec.Scaled
open Aurora.Exec.FieldsSoA
open Aurora.Proof.FoldCore (InterleavedCodeSchedule)

@[expose] def width (m : Nat) := min InterleavedCodeSchedule.gentleWhir.kStep m
@[expose] def remain (m : Nat) := m - width m
@[expose] def grow (rate : Nat) := rate +
  (InterleavedCodeSchedule.gentleWhir.kStep - InterleavedCodeSchedule.gentleWhir.dStep)

/-- A response carries a point and its claimed evaluation. -/
abbrev Answers := List (List W × W)

@[expose] def extend (beta : W) : W → Answers → Weights → W → Weights × W
  | _, [], ws, v => (ws,v)
  | c, (x,y)::ys, ws, v =>
    extend beta (gf192MulExec c beta) ys ((c,x)::ws) (gf192AddExec (gf192MulExec c y) v)

theorem extend_ok (n : Nat) (f : Tab) (beta c : W) (ys : Answers) (ws : Weights)
    (hw : ∀ t ∈ ws, t.2.length = n)
    (hy : ∀ t ∈ ys, t.1.length = n ∧ t.2 = mle t.1 f) :
    let out := extend beta c ys ws (total ws f)
    (∀ t ∈ out.1, t.2.length = n) ∧ out.2 = total out.1 f := by
  induction ys generalizing c ws with
  | nil => exact ⟨hw,rfl⟩
  | cons t ys ih =>
    obtain ⟨x,y⟩ := t
    obtain ⟨hl,he⟩ := hy (x,y) (.head _)
    change y = mle x f at he
    subst y
    exact ih _ ((c,x)::ws) (by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hl
      · exact hw t ht) (fun t ht => hy t (.tail _ ht))

private theorem zip_mem {α β : Type} (g : α → β) (xs : List α) (t : α × β)
    (h : t ∈ xs.zip (xs.map g)) : t.1 ∈ xs ∧ t.2 = g t.1 := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [List.map_cons, List.zip_cons_cons] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨.head _,rfl⟩
    · exact ⟨.tail _ (ih h).1, (ih h).2⟩

end Aurora.Exec.Scaled

end
