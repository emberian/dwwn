module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/

public import Aurora.Exec.CircuitSigma

/-!
# Translation of the four product masks at fixed public coins

For a fixed line challenge, first translate the two line masks to preserve
both responses. Then translate the independent coefficient masks to restore
the earlier message. The two directions are inverses for every table of
masks. The correspondence is on the ideal mask space. It makes no claim
that a seeded generator realizes independent samples or that the WHIR
openings are hidden.
-/

set_option autoImplicit false
public section

namespace Aurora.Exec.Circuit384
open Aurora.Prelude (CommRingModel)
open Aurora.Proof.ProvableCircuit (moveWord)
open Aurora.Exec.FieldsSoA (gf192RingModel)
open Aurora.Exec.Scaled (W)

/-- The random line masks (u,v) and independent coefficient masks (n₀,n₁). -/
abbrev ResponseMasks (R : Type) := (R × R) × (R × R)

section
variable {R : Type} (C : CommRingModel R)

@[expose] def coefficientPair (w a b : R) (r : R × R) : R × R :=
  (C.mul w (C.mul r.1 r.2), C.mul w (C.add (C.mul r.1 b) (C.mul r.2 a)))

@[expose] def translateResponse (w e a b a' b' : R) (p : ResponseMasks R) : ResponseMasks R :=
  let r := (moveWord C (C.mul e a) (C.mul e a') p.1.1, moveWord C (C.mul e b) (C.mul e b') p.1.2)
  let k := coefficientPair C w a b p.1
  let k' := coefficientPair C w a' b' r
  (r, (moveWord C k.1 k'.1 p.2.1, moveWord C k.2 k'.2 p.2.2))

/-- The ordered pair of public messages. The first pair is independent of e. -/
@[expose] def responseView (w e a b : R) (p : ResponseMasks R) : (R × R) × (R × R) :=
  let k := coefficientPair C w a b p.1
  ((C.add k.1 p.2.1, C.add k.2 p.2.2), (C.add p.1.1 (C.mul e a), C.add p.1.2 (C.mul e b)))

private theorem add_move (a b u : R) : C.add b (moveWord C a b u) = C.add a u := by
  rw [moveWord, ← C.add_assoc, C.add_right_neg, C.zero_add]

private theorem move_add (a b u : R) : C.add (moveWord C a b u) b = C.add u a := by
  rw [C.add_comm, add_move, C.add_comm]

private theorem undo_move (a b u : R) : moveWord C b a (moveWord C a b u) = u := by
  rw [moveWord, add_move, ← C.add_assoc, C.add_left_neg, C.zero_add]

private theorem undo (w e a b a' b' : R) (p : ResponseMasks R) :
    translateResponse C w e a' b' a b (translateResponse C w e a b a' b' p) = p := by
  let q := translateResponse C w e a b a' b' p
  let back := translateResponse C w e a' b' a b q
  have lines : back.1 = p.1 := Prod.ext (undo_move C _ _ _) (undo_move C _ _ _)
  let k := coefficientPair C w a' b' q.1
  refine Prod.ext lines ?_
  change (moveWord C k.1 (coefficientPair C w a b back.1).1 q.2.1,
          moveWord C k.2 (coefficientPair C w a b back.1).2 q.2.2) = p.2
  rw [lines]
  exact Prod.ext (undo_move C _ _ _) (undo_move C _ _ _)

/-- Every fiber of the two public messages is transported bijectively.
The maps are defined for all challenges, including zero, without division. -/
theorem response_translation (w e a b a' b' : R) :
    let f := translateResponse C w e a b a' b'
    let g := translateResponse C w e a' b' a b
    (∀ p, g (f p) = p) ∧ (∀ q, f (g q) = q) ∧
      ∀ p, responseView C w e a' b' (f p) = responseView C w e a b p := by
  refine ⟨undo C _ _ _ _ _ _, undo C _ _ _ _ _ _, ?_⟩
  intro p
  exact Prod.ext (Prod.ext (add_move C _ _ _) (add_move C _ _ _))
    (Prod.ext (move_add C _ _ _) (move_add C _ _ _))

end

/-- The two projections of the translation theorem are the exact pre-message
and four fields produced by the prover, in wire order. -/
theorem respond_same_view (w e a b a' b' : W) (p : ResponseMasks W) :
    let q := translateResponse gf192RingModel w e a b a' b' p
    translateResponse gf192RingModel w e a' b' a b q = p ∧
    preResponse w a' b' q.1.1 q.1.2 q.2.1 q.2.2 = preResponse w a b p.1.1 p.1.2 p.2.1 p.2.2 ∧
    respond w a' b' q.1.1 q.1.2 q.2.1 q.2.2 e = respond w a b p.1.1 p.1.2 p.2.1 p.2.2 e := by
  obtain ⟨back,_,view⟩ := response_translation gf192RingModel w e a b a' b'
  exact ⟨back p, congrArg Prod.fst (view p),
    congrArg (fun z => Response.mk z.1.1 z.1.2 z.2.1 z.2.2) (view p)⟩

end Aurora.Exec.Circuit384
end
