module
public import Aurora.Core.HypergraphStackEval
public import Aurora.Core.OpenHypergraph.Net
public import Aurora.Core.ABTAndCAM.Radix
public import Aurora.Core.OpenHypergraph.Seeds

/-! # Compiling the reverse leg

Name the final cotangents first, at the primal wire numbers. Walking the
forward differential allocates each previous version of an accumulator,
prepending its reverse edges. This makes the additions single-assignment
and preserves the original input numbering at the reverse outputs.
-/

public section
namespace Aurora.Core.OpenHypergraph
open Aurora.Prelude Aurora.Core Aurora.Core.Syntax
variable {Sig : AlgSig}

namespace OSt

@[expose] def resW (s : Slope Sig) : Option Nat :=
  match s.coeff with
  | .inl _ => none
  | .inr w => some w

@[expose] def tape (mask : CutMask) (net : HNet Sig) : List Nat :=
  let cuts := (List.range (min mask.size net.wires.length)).filter (fun w => mask.getD w false)
  dedup ((slopes net).filterMap resW ++ cuts)

@[expose] def bound (ws : List Nat) : Nat :=
  ws.foldr (fun w n => max (w+1) n) 0

/-- Disjoint address spaces even before validation. -/
@[expose] def width (net : HNet Sig) (ws : List Nat) : Nat :=
  max net.wires.length (bound (ws ++ net.inputs ++ net.outputs ++
    (slopes net).flatMap fun s => [s.src,s.dst]))

/-- Physical positions in the compact tape, independent of the maximum
primal wire index. Build the inverse table once per reverse sweep. -/
@[expose] def positions : List Nat → Nat → ABT.NatIndex Nat
  | [], _ => ∅
  | w :: ws, i => (positions ws (i+1)).insert w i

/-- Look up a primal wire's residual tape position in a precomputed `positions` index.
Keeping the table as an explicit argument prevents closure-arity expansion from
rebuilding `positions ws n` on every lookup. -/
@[expose] def slotAt (n : Nat) (table : ABT.NatIndex Nat) (w : Nat) : Nat :=
  (table.get? w).getD n

@[expose] def slot (n : Nat) (ws : List Nat) : Nat → Nat :=
  slotAt n (positions ws n)

theorem slot_spec {w : Nat} {ws : List Nat} (h : w ∈ ws) (n : Nat) :
    slot n ws w = n + ws.idxOf w := by
  suffices ∀ i, (positions ws i).get? w = some (i + ws.idxOf w) by
    simp only [slot, slotAt, this n, Option.getD_some]
  induction ws with
  | nil => contradiction
  | cons a ws ih =>
    intro i
    rw [positions, ABT.NatIndex.get?_insert]
    by_cases eq : a = w
    · subst a; simp
    · have hm := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
      simp [eq, ih hm, List.idxOf_cons] <;> omega

theorem slot_bound {w : Nat} {ws : List Nat} (h : w ∈ ws) (n : Nat) :
    n ≤ slot n ws w ∧ slot n ws w < n + ws.length := by
  rw [slot_spec h]
  exact ⟨Nat.le_add_right .., Nat.add_lt_add_left (List.idxOf_lt_length_of_mem h) n⟩

structure Plan (Sig : AlgSig) where
  next : Nat
  addr : Array Nat
  code : List (HEdge Sig)
  extra : List (WireDecl Sig)

@[expose] def Plan.get (p : Plan Sig) (i : Nat) := p.addr.getD i i

@[expose] def start (n k : Nat) : Plan Sig :=
  ⟨n+k, (List.range n).toArray, [], []⟩

/-- A componentwise sum uses a direct reference. Scalar actions and
products first materialize the weighted contribution. -/
@[expose] def sumW (loc : Nat → Nat) (p : Plan Sig) (s : Slope Sig) : List (HEdge Sig) :=
  let add := fun j => HEdge.mk (.add s.r) [p.next,j] [p.get s.src]
  let b := if s.dst = s.src then p.next else p.get s.dst
  match s.coeff with
  | .inl none => [add b]
  | .inl (some c) => [⟨.scale s.r c,[b],[p.next+1]⟩, add (p.next+1)]
  | .inr w => [⟨.mul s.r,[loc w,b],[p.next+1]⟩, add (p.next+1)]

@[expose] def extend (loc : Nat → Nat) (p : Plan Sig) (s : Slope Sig) : Plan Sig :=
  let d : WireDecl Sig := ⟨.alg s.r, .omega, .hid⟩
  ⟨p.next+2, p.addr.setIfInBounds s.src p.next, sumW loc p s ++ p.code, d :: d :: p.extra⟩

set_option backward.match.sparseCases false in
@[expose] def tyRegime? : Ty Sig → Option Sig.Regime
  | .alg r | .upNeg r => some r
  | .downPos a | .sharedNeed a => tyRegime? a
  | .prod a b | .sum a b | .coCut a b => tyRegime? a <|> tyRegime? b
  | .unit | .bool | .word _ | .addr | .cap => none

set_option backward.match.sparseCases false in
@[expose] def opRegime? : HOp Sig → Option Sig.Regime
  | .const r _ | .copy r _ | .add r | .neg r | .scale r _ | .mul r
  | .matVec r .. | .varMatVec r .. | .outer r .. | .rankOneUpdate r ..
  | .hadamard r _ | .mbpPerm r .. | .lookup r _ | .bridgeEmbed _ r _
  | .blindCommit r .. | .squeezeChal r _ | .gammaSec r => some r
  | .bvPrim .. | .memEffect .. => none

@[expose] def netRegime? (net : HNet Sig) : Option Sig.Regime :=
  (net.wires.findSome? fun w => tyRegime? w.ty) <|>
  (net.edges.findSome? fun e => opRegime? e.op)

@[expose] def stepOutPlan (r : Sig.Regime) (s : SecrecyLabel) (p : Plan Sig) (w : Nat) :
    Plan Sig :=
  let d : WireDecl Sig := ⟨.alg r, .omega, s⟩
  ⟨p.next + 2, p.addr.setIfInBounds w (p.next + 1), p.code, d :: d :: p.extra⟩

/-- Allocate distinct reverse input ports when an output wire repeats,
summing the per-port cotangents into the wire's cotangent slot with `.add` edges.
An output wire that occurs once keeps its slot `p.get w` and adds no edge. -/
@[expose] def allocOutputs (reg : Nat → Sig.Regime) (sec : Nat → SecrecyLabel) :
    Plan Sig → List Nat → List Nat × List (HEdge Sig) × Plan Sig
  | p, [] => ([], [], p)
  | p, w :: rest =>
    if w ∈ rest then
      let tail := allocOutputs reg sec (stepOutPlan (reg w) (sec w) p w) rest
      (p.next :: tail.1, tail.2.1 ++ [⟨.add (reg w), [p.next, p.next + 1], [p.get w]⟩], tail.2.2)
    else
      let tail := allocOutputs reg sec p rest
      (p.get w :: tail.1, tail.2.1, tail.2.2)

theorem allocOutputs_of_nodup (reg : Nat → Sig.Regime) (sec : Nat → SecrecyLabel)
    (p : Plan Sig) {outs : List Nat} (nd : outs.Nodup) :
    allocOutputs reg sec p outs = (outs.map p.get, [], p) := by
  induction outs with
  | nil => rfl
  | cons w rest ih =>
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp nd
    simp only [allocOutputs, hnot, ↓reduceIte, ih hnd, List.map_cons]

end OSt

open OSt

@[expose] def toOptic (mask : CutMask) (net : HNet Sig) : HOptic Sig :=
  let res := tape mask net
  let n := width net res
  let posTable := positions res n
  let loc := slotAt n posTable
  let p := (slopes net).foldl (extend loc) (start n res.length)
  let cot := net.wires.map fun w => {w with grade := .omega}
  let labels := cot.toArray
  let seeded := res.map loc ++ net.outputs.map p.get
  let (outPorts, outEdges, pFinal) :=
    match netRegime? net with
    | none => (net.outputs.map p.get, [], p)
    | some r₀ =>
      let reg := fun (w : Nat) => ((labels[w]?).bind fun (d : WireDecl Sig) => tyRegime? d.ty).getD r₀
      let sec := fun (w : Nat) => ((labels[w]?).map WireDecl.sec).getD .hid
      allocOutputs reg sec p net.outputs
  let ports := res.map loc ++ outPorts
  let rev : HNet Sig :=
    ⟨cot ++ res.filterMap (fun w => labels[w]?) ++ pFinal.extra.reverse,
      zeroSeeds net.wires seeded p.get ++ (outEdges ++ p.code),
      ports, [], net.inputs⟩
  ⟨{ net with outputs := net.outputs ++ res }, rev, res⟩

theorem linear_zero_residuals (net : HNet Sig)
    (h : (net.edges.all fun e => e.op.isZeroResidual) = true) :
    (toOptic #[] net).residuals = [] := by
  have z : (slopes net).filterMap resW = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    obtain ⟨s, hs, hit⟩ := List.mem_filterMap.mp hw
    obtain ⟨e, he, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨p, hp, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨m, hm, hs⟩ := List.mem_flatMap.mp hs
    cases m with
    | lit => contradiction
    | lin | route =>
      simp only [differential, List.mem_singleton] at hs
      subst s
      contradiction
    | bil r a b => exact rows_linear e (List.all_eq_true.mp h e he) p hp r a b hm
  change tape #[] net = []
  simp [tape, z]

end Aurora.Core.OpenHypergraph
end
