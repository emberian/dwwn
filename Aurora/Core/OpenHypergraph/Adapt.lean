module
public import Aurora.Core.OpenHypergraph.Net

/-! # Bending an optic into a single net

The combined arrow pairs each primal port with its cotangent. The reverse
wire space is disjoint from the forward one except at the shared residual
boundary. Adaptation groups each direction, then exchanges the two reverse
blocks with the CSR partial dagger.
-/

set_option backward.match.sparseCases false

public section
namespace Aurora.Core.OpenHypergraph
open Aurora.Core.Syntax

variable {Sig : AlgSig}

/-- Interleave the singleton blocks on an optic boundary. Empty blocks
are permitted at the end of either direction. -/
@[expose] def interleave : List Nat → List Nat → List Nat
  | x :: xs, y :: ys => x :: y :: interleave xs ys
  | [], ys => ys
  | xs, [] => xs

/-- Group an interleaved boundary into its two direction blocks. -/
@[expose] def uninterleave : Nat → Nat → List Nat → List Nat × List Nat
  | a + 1, b + 1, x :: y :: xs =>
    let (l, r) := uninterleave a b xs
    (x :: l, y :: r)
  | 0, _, xs => ([], xs)
  | _, _, xs => (xs, [])

theorem uninterleave_interleave (xs ys : List Nat) :
    uninterleave xs.length ys.length (interleave xs ys) = (xs, ys) := by
  induction xs generalizing ys with
  | nil => simp [uninterleave, interleave]
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simp only [List.length_cons, interleave, uninterleave, ih]

/-- The reverse slots corresponding to tape entries are identified directly
with their forward producers. Only the other slots require new declarations. -/
@[expose] def glueWires (o : HOptic Sig) : Array (WireDecl Sig) × Array Nat :=
  let tape := (o.rev.inputs.zip o.residuals).foldl
    (fun t p => t.setIfInBounds p.1 (some p.2))
    (Array.replicate o.rev.wires.length none : Array (Option Nat))
  o.rev.wires.foldl (fun (st : Array (WireDecl Sig) × Array Nat) d =>
    match tape.getD st.2.size none with
    | some w => (st.1, st.2.push w)
    | none => (st.1.push d, st.2.push st.1.size)) (o.fwd.wires.toArray, #[])

@[expose] def rewire (f : Nat → Nat) (e : HEdge Sig) : HEdge Sig :=
  ⟨e.op, e.srcs.map f, e.tgts.map f⟩

/-- Interleaved source and target legs of the common cospan. -/
@[expose] def opticArrow (o : HOptic Sig) : HNet Sig :=
  let (ws, ren) := glueWires o
  let shift := fun w => ren.getD w (ws.size + w)
  let fb := o.fwd.outputs.take (o.fwd.outputs.length - o.residuals.length)
  let rb := (o.rev.inputs.drop o.residuals.length).map shift
  ⟨ws.toList, o.fwd.edges ++ o.rev.edges.map (rewire shift),
   interleave o.fwd.inputs (o.rev.outputs.map shift),
   o.fwd.padInputs ++ o.rev.padInputs.map shift, interleave fb rb⟩

/-- Bend the reverse direction without rewriting any incidence row. -/
@[expose] def bend (n : HNet Sig) (fa fb ra rb : Nat) : HNet Sig :=
  let s := uninterleave fa ra n.inputs
  let t := uninterleave fb rb n.outputs
  let grouped := { n with inputs := s.1 ++ s.2, outputs := t.1 ++ t.2 }
  let c := partialDagger (toHg grouped).core fa fb ra rb
  { n with inputs := c.s.table.toList, outputs := c.t.table.toList }

theorem bend_interleave (n : HNet Sig) (fa fb ra rb : List Nat) :
    bend { n with inputs := interleave fa ra, outputs := interleave fb rb }
      fa.length fb.length ra.length rb.length =
    { n with inputs := fa ++ rb, outputs := fb ++ ra } := by
  simp [bend, uninterleave_interleave, partialDagger, toHg]

/-- Compose the two legs over the residual interface. The external
arguments are primal inputs followed by output cotangents. -/
@[expose] def adapt (o : HOptic Sig) : HNet Sig :=
  bend (opticArrow o) o.fwd.inputs.length (o.fwd.outputs.length - o.residuals.length)
    o.rev.outputs.length (o.rev.inputs.length - o.residuals.length)

/-- The adapted cospan removes the internal tape, preserves the order of
each remaining port block and schedules every reverse edge after the primal. -/
theorem adapt_eq (o : HOptic Sig) :
    let (ws, ren) := glueWires o
    let shift := fun w => ren.getD w (ws.size + w)
    adapt o =
      ⟨ws.toList, o.fwd.edges ++ o.rev.edges.map (rewire shift),
       o.fwd.inputs ++ (o.rev.inputs.drop o.residuals.length).map shift,
       o.fwd.padInputs ++ o.rev.padInputs.map shift,
       o.fwd.outputs.take (o.fwd.outputs.length - o.residuals.length) ++
         o.rev.outputs.map shift⟩ := by
  let ws := (glueWires o).1
  let ren := (glueWires o).2
  let shift := fun w => ren.getD w (ws.size + w)
  let fb := o.fwd.outputs.take (o.fwd.outputs.length - o.residuals.length)
  let rb := (o.rev.inputs.drop o.residuals.length).map shift
  have b := bend_interleave (opticArrow o) o.fwd.inputs fb (o.rev.outputs.map shift) rb
  have hfb : fb.length = o.fwd.outputs.length - o.residuals.length :=
    (List.length_take).trans (Nat.min_eq_left (Nat.sub_le ..))
  have hrb : rb.length = o.rev.inputs.length - o.residuals.length := by simp [rb]
  rw [hfb, hrb, List.length_map] at b
  exact b

end Aurora.Core.OpenHypergraph
end
