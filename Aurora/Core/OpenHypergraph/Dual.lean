module
public import Aurora.Core.OpenHypergraph.Basic

/-! # Wirewise transposition over an arbitrary signature

Each scalar contribution to a tangent is an additive update. Transposition reverses
the order of these updates and swaps their endpoints. The proof uses a finite cover
of the touched wires only internally. The boundary lists count repeated incidences,
whereas the internal pairing counts each wire once.
-/

public section
namespace Aurora.Core.OpenHypergraph
open Aurora.Prelude Aurora.Core.Syntax

variable {R : Type}

/-- Target, source and coefficient of an additive update. -/
abbrev Shear (R : Type) := Nat × Nat × R

@[expose] def shear (C : CommRingModel R) (v : Nat → R) (e : Shear R) : Nat → R :=
  let addend := C.mul e.2.2 (v e.2.1)
  fun w => if w = e.1 then C.add (v w) addend else v w

@[expose] def transposeShear (e : Shear R) : Shear R := (e.2.1, e.1, e.2.2)

set_option backward.match.sparseCases false in
/-- Scatter paired ports and values, accumulating all contributions on the same wire. -/
@[expose] def scatter (C : CommRingModel R) : List Nat → List R → Nat → R
  | p :: ps, x :: xs, w =>
    let y := scatter C ps xs w
    if w = p then C.add y x else y
  | _, _, _ => C.zero

theorem scatter_append (C : CommRingModel R) (i j : List Nat) (x y : List R) (w : Nat)
    (h : x.length = i.length) :
    scatter C (i ++ j) (x ++ y) w = C.add (scatter C i x w) (scatter C j y w) := by
  induction i generalizing x with
  | nil =>
    have hx := List.length_eq_zero_iff.mp h
    simp [hx, scatter, C.zero_add]
  | cons p ps ih =>
    cases x with
    | nil => cases h
    | cons z zs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.cons_append, scatter, ih zs h]
      by_cases eq : w = p
      · rw [ite_eq_left eq, ite_eq_left eq, C.add_assoc, C.add_assoc, C.add_comm _ z]
      · rw [ite_eq_right eq, ite_eq_right eq]

theorem scatter_outside (C : CommRingModel R) (i : List Nat) (x : List R) (w : Nat)
    (h : w ∉ i) : scatter C i x w = C.zero := by
  induction i generalizing x with
  | nil => simp [scatter]
  | cons p ps ih =>
    simp only [List.mem_cons, not_or] at h
    cases x <;> simp [scatter, h.1, ih _ h.2]

theorem scatter_nodup (C : CommRingModel R) (i : List Nat) (f : Nat → R) (w : Nat)
    (nd : i.Nodup) (h : w ∈ i) : scatter C i (i.map f) w = f w := by
  induction i with
  | nil => cases h
  | cons p ps ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons, scatter]
    by_cases eq : w = p
    · subst w
      simp [scatter_outside C ps _ p nd.1, C.zero_add]
    · simpa only [eq, ↓reduceIte] using ih nd.2 ((List.mem_cons.mp h).resolve_left eq)

private def pair (C : CommRingModel R) (ws : List Nat) (u v : Nat → R) : R :=
  ws.foldr (fun w y => C.add (C.mul (u w) (v w)) y) C.zero

private theorem pair_cons (C : CommRingModel R) (w : Nat) (ws : List Nat) (u v : Nat → R) :
    pair C (w :: ws) u v = C.add (C.mul (u w) (v w)) (pair C ws u v) := rfl

private theorem pair_comm (C : CommRingModel R) (ws : List Nat) (u v : Nat → R) :
    pair C ws u v = pair C ws v u := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [pair_cons, pair_cons, ih, C.mul_comm]

private theorem pair_zero (C : CommRingModel R) (ws : List Nat) (v : Nat → R) :
    pair C ws (fun _ => C.zero) v = C.zero := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [pair_cons, C.zero_mul, C.zero_add, ih]

private theorem pair_agree (C : CommRingModel R) (ws : List Nat) (u u' v : Nat → R)
    (h : ∀ w ∈ ws, u w = u' w) : pair C ws u v = pair C ws u' v := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [pair_cons, pair_cons, h w (by simp), ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]

private theorem add_swap (C : CommRingModel R) (a b c : R) :
    C.add a (C.add b c) = C.add b (C.add a c) := by
  rw [← C.add_assoc, C.add_comm a b, C.add_assoc]

private theorem pair_update (C : CommRingModel R) (ws : List Nat) (u v : Nat → R)
    (i : Nat) (x : R) (nd : ws.Nodup) (mem : i ∈ ws) :
    pair C ws (fun w => if w = i then C.add (u w) x else u w) v =
      C.add (C.mul x (v i)) (pair C ws u v) := by
  induction ws with
  | nil => cases mem
  | cons w ws ih =>
    rw [List.nodup_cons] at nd
    rw [pair_cons, pair_cons]
    by_cases eq : w = i
    · subst w
      rw [ite_eq_left rfl, C.right_distrib, C.add_assoc, add_swap C (C.mul (u i) (v i))]
      apply congrArg (C.add _)
      apply congrArg (C.add _)
      apply pair_agree C ws _ u v
      · intro j hj
        by_cases e : j = i
        · subst j; exact False.elim (nd.1 hj)
        · exact ite_eq_right e
    · rw [ite_eq_right eq, ih nd.2 ((List.mem_cons.mp mem).resolve_left (Ne.symm eq)), add_swap]

private theorem pair_scatter (C : CommRingModel R) (ws ps : List Nat) (u v : Nat → R)
    (nd : ws.Nodup) (sub : ps ⊆ ws) :
    pair C ws (scatter C ps (ps.map u)) v = pair C ps u v := by
  induction ps with
  | nil =>
    have z : scatter C [] [] = fun _ => C.zero := by funext i; simp [scatter]
    rw [List.map_nil, z, pair_zero]
    rfl
  | cons p ps ih =>
    have h : scatter C (p :: ps) ((p :: ps).map u) =
        fun i => if i = p then C.add (scatter C ps (ps.map u) i) (u p)
          else scatter C ps (ps.map u) i := by
      funext i
      rw [List.map_cons, scatter]
    rw [h, pair_update C ws _ v p _ nd (sub (by simp)), pair_cons,
      ih (fun _ hi => sub (List.mem_cons_of_mem _ hi))]

private theorem pair_shear (C : CommRingModel R) (ws : List Nat) (u v : Nat → R)
    (e : Shear R) (nd : ws.Nodup) (ht : e.1 ∈ ws) (hs : e.2.1 ∈ ws) :
    pair C ws u (shear C v e) = pair C ws (shear C u (transposeShear e)) v := by
  rw [pair_comm]
  dsimp only [shear, transposeShear]
  rw [pair_update C ws v u e.1 _ nd ht, pair_update C ws u v e.2.1 _ nd hs,
    pair_comm C ws v u, C.mul_assoc, C.mul_assoc, C.mul_comm (v e.2.1)]

private theorem pair_program (C : CommRingModel R) (ws : List Nat) (u v : Nat → R)
    (es : List (Shear R)) (nd : ws.Nodup) (cover : ∀ e ∈ es, e.1 ∈ ws ∧ e.2.1 ∈ ws) :
    pair C ws u (es.foldl (shear C) v) =
      pair C ws ((es.reverse.map transposeShear).foldl (shear C) u) v := by
  induction es generalizing v with
  | nil => rfl
  | cons e es ih =>
    have mem := cover e (by simp)
    rw [List.foldl_cons, ih _ (fun _ he => cover _ (List.mem_cons_of_mem _ he)),
      pair_shear C ws _ _ _ nd mem.1 mem.2, List.reverse_cons, List.map_append,
      List.foldl_append]
    rfl

private theorem pair_ports {Sig : AlgSig} (r : Sig.Regime) (ports : List Nat)
    (u v : RegimeAssign Sig r) :
    dotPorts r ports u v = pair (Sig.ring r) ports u v := by
  let C := Sig.ring r
  have aux : ∀ (ps : List Nat) (x : Sig.Carrier r),
      ps.foldl (fun acc w => C.add acc (C.mul (u w) (v w))) x = C.add x (pair C ps u v) := by
    intro ps
    induction ps with
    | nil => intro x; exact (C.add_zero x).symm
    | cons p ps ih =>
      intro x
      rw [List.foldl_cons, ih, C.add_assoc, pair_cons]
  exact (aux ports C.zero).trans (C.zero_add _)

private theorem finite_cover (l : List Nat) : ∃ ws : List Nat, ws.Nodup ∧ l ⊆ ws := by
  induction l with
  | nil => exact ⟨[], .nil, fun _ h => h⟩
  | cons i is ih =>
    obtain ⟨ws, nd, sub⟩ := ih
    by_cases h : i ∈ ws
    · exact ⟨ws, nd, List.cons_subset.mpr ⟨h, sub⟩⟩
    · exact ⟨i :: ws, List.nodup_cons.mpr ⟨h, nd⟩, List.cons_subset_cons _ sub⟩

/-- The reverse sweep is adjoint for all port lists, including repeated outputs. -/
theorem shear_dual {Sig : AlgSig} (r : Sig.Regime) (es : List (Shear (Sig.Carrier r)))
    (ins outs : List Nat) (dx q : RegimeAssign Sig r) :
    let C := Sig.ring r
    dotPorts r outs q (es.foldl (shear C) (scatter C ins (ins.map dx))) =
      dotPorts r ins ((es.reverse.map transposeShear).foldl (shear C)
        (scatter C outs (outs.map q))) dx := by
  let C := Sig.ring r
  obtain ⟨ws, nd, sub⟩ := finite_cover (ins ++ outs ++ es.map Prod.fst ++ es.map (·.2.1))
  have hin : ins ⊆ ws := fun _ h => sub (by simp [h])
  have hout : outs ⊆ ws := fun _ h => sub (by simp [h])
  have he : ∀ e ∈ es, e.1 ∈ ws ∧ e.2.1 ∈ ws := by
    intro e h
    constructor
    · apply sub
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨e, h, rfl⟩))
    · apply sub
      exact List.mem_append_right _ (List.mem_map.mpr ⟨e, h, rfl⟩)
  dsimp only
  rw [pair_ports, pair_ports, ← pair_scatter C ws outs _ _ nd hout,
    pair_program C ws _ _ es nd he, pair_comm C ws, pair_scatter C ws ins _ _ nd hin,
    pair_comm C ins]

end Aurora.Core.OpenHypergraph
end
