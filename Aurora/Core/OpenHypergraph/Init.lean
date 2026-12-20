module
public import Aurora.Core.OpenHypergraph.Optic

/-! # Initialization of the reverse SSA schedule

Boundary ports are incidences. Repeated output positions accumulate on
the same cotangent even after renaming. Every residual has one disjoint
read-only slot.
-/

public section
namespace Aurora.Core.OpenHypergraph
open Aurora.Prelude Aurora.Core.Syntax OSt

variable {R : Type}

private theorem scatter_relabel (C : CommRingModel R) (ps : List Nat) (f : Nat → Nat)
    (q : Nat → R) (i : Nat) (faithful : ∀ j ∈ ps, f i = f j → i = j) :
    scatter C (ps.map f) (ps.map q) (f i) = scatter C ps (ps.map q) i := by
  induction ps with
  | nil => rfl
  | cons j ps ih =>
    have eq : f i = f j ↔ i = j := ⟨faithful j List.mem_cons_self, congrArg f⟩
    have tail := ih (fun k hk => faithful k (List.mem_cons_of_mem _ hk))
    simp only [List.map_cons, scatter, eq, tail]

private theorem slot_read (C : CommRingModel R) (n : Nat) (ws : List Nat)
    (v : Nat → R) (w : Nat) (nd : ws.Nodup) (hw : w ∈ ws) :
    scatter C (ws.map (slot n ws)) (ws.map v) (slot n ws w) = v w := by
  have inj : ∀ j ∈ ws, slot n ws w = slot n ws j → w = j := by
    intro j hj eq
    rw [slot_spec hw, slot_spec hj] at eq
    have h := congrArg (fun k => ws[k]?) (Nat.add_left_cancel eq)
    simpa [List.getElem?_eq_getElem, List.idxOf_lt_length_of_mem hw,
      List.idxOf_lt_length_of_mem hj, List.getElem_idxOf] using h
  rw [scatter_relabel C ws (slot n ws) v w inj]
  exact scatter_nodup C ws v w nd hw

/-- Initial values for all live SSA names and for all tape entries. -/
theorem seed_tracks {Sig : AlgSig} (r : Sig.Regime) (n : Nat) (ws outs : List Nat)
    (f : Nat → Nat) (v q : RegimeAssign Sig r) (nd : ws.Nodup)
    (ho : ∀ w ∈ outs, w < n)
    (inj : ∀ i, i < n → ∀ j, j < n → f i = f j → i = j)
    (apart : ∀ i, i < n → ∀ w ∈ ws, f i ≠ slot n ws w) :
    let u := scatter (Sig.ring r) (ws.map (slot n ws) ++ outs.map f) (ws.map v ++ outs.map q)
    (∀ i, i < n → u (f i) = scatter (Sig.ring r) outs (outs.map q) i) ∧
    (∀ w ∈ ws, u (slot n ws w) = v w) := by
  have ha := scatter_append (Sig.ring r) (ws.map (slot n ws)) (outs.map f) (ws.map v) (outs.map q)
  dsimp only
  constructor
  · intro i hi
    have hn : f i ∉ ws.map (slot n ws) := by
      intro h
      obtain ⟨w, hw, eq⟩ := List.mem_map.mp h
      exact apart i hi w hw eq.symm
    rw [ha (f i) (by simp), scatter_outside _ _ _ _ hn, (Sig.ring r).zero_add]
    exact scatter_relabel _ outs f q i (fun j hj => inj i hi j (ho j hj))
  · intro w hw
    have hn : slot n ws w ∉ outs.map f := by
      intro h
      obtain ⟨i, hi, eq⟩ := List.mem_map.mp h
      exact apart i (ho i hi) w hw eq
    rw [ha _ (by simp), scatter_outside _ _ _ _ hn, (Sig.ring r).add_zero,
        slot_read _ _ _ _ _ nd hw]

end Aurora.Core.OpenHypergraph
end
