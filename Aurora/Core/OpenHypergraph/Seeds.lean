module
public import Aurora.Core.OpenHypergraph.Adjoint
public import Aurora.Core.OpenHypergraph.Net

/-! # Zero cotangents at unseeded wires

Reverse SSA needs an explicit producer even where the initial assignment is
already zero. Test the renamed address against the entire reverse boundary,
including the primal tape, before emitting a constant.
-/

public section
namespace Aurora.Core.OpenHypergraph
open Aurora.Core.Syntax
variable {Sig : AlgSig}

set_option backward.match.sparseCases false in
@[expose] def seedAt (occupied : Nat → Bool) (ren : Nat → Nat)
    (p : WireDecl Sig × Nat) : Option (HEdge Sig) :=
  match p.1.ty with
  | .alg s =>
    let j := ren p.2
    if occupied j then none else some ⟨.const s (Sig.ring s).zero, [], [j]⟩
  | _ => none

/-- One producer per unseeded algebra wire, in original wire order. -/
@[expose] def zeroSeeds (wires : List (WireDecl Sig)) (ports : List Nat) (ren : Nat → Nat) :
    List (HEdge Sig) :=
  let occupied := markSlots ports
  wires.zipIdx.filterMap (seedAt (hasSlot occupied) ren)

/-- The generated definitions cover exactly the missing algebra inputs.
The original indices refer to the wire table before reverse allocation. -/
theorem mem_zeroSeeds (wires : List (WireDecl Sig)) (ports : List Nat) (ren : Nat → Nat)
    (e : HEdge Sig) :
    e ∈ zeroSeeds wires ports ren ↔
      ∃ p ∈ wires.zipIdx, ∃ s, p.1.ty = .alg s ∧ ren p.2 ∉ ports ∧
        e = ⟨.const s (Sig.ring s).zero, [], [ren p.2]⟩ := by
  simp only [zeroSeeds, List.mem_filterMap]
  apply exists_congr
  intro p
  apply and_congr_right
  intro _
  unfold seedAt
  cases p.1.ty <;> simp
  by_cases h : ren p.2 ∈ ports <;> simp [h, eq_comm]

private theorem step_zero (r s : Sig.Regime) (v : RegimeAssign Sig r) (j : Nat)
    (hz : v j = (Sig.ring r).zero) :
    step r v ⟨.const s (Sig.ring s).zero, [], [j]⟩ = some v := by
  have row : rows (Sig := Sig) ⟨.const s (Sig.ring s).zero, [], [j]⟩ =
      some [(j,[.lit s (Sig.ring s).zero])] := rfl
  have val : Monomial.value r v (.lit s (Sig.ring s).zero) = (Sig.ring r).zero := by
    change (if h : s = r then h ▸ (Sig.ring s).zero else (Sig.ring r).zero) = _
    split
    · subst s
      rfl
    · rfl
  simp only [step, row]
  apply congrArg some
  funext i
  by_cases eq : i = j <;> simp [eq, hz, val, (Sig.ring r).add_zero]

/-- Every seed writes zero at a still-zero location, so even a projected
execution in a different regime leaves the entire assignment unchanged. -/
theorem zeroSeeds_run (r : Sig.Regime) (wires : List (WireDecl Sig)) (ports : List Nat)
    (ren : Nat → Nat) (x : List (Sig.Carrier r)) :
    (zeroSeeds wires ports ren).foldlM (step r) (scatter (Sig.ring r) ports x) =
      some (scatter (Sig.ring r) ports x) := by
  let v := scatter (Sig.ring r) ports x
  have stable : ∀ e ∈ zeroSeeds wires ports ren, step r v e = some v := by
    intro e he
    obtain ⟨p, _, s, _, fresh, rfl⟩ := (mem_zeroSeeds wires ports ren e).mp he
    exact step_zero r s v _ (scatter_outside _ _ _ _ fresh)
  change (zeroSeeds wires ports ren).foldlM (step r) v = some v
  generalize zeroSeeds wires ports ren = es at stable ⊢
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldlM_cons, stable e List.mem_cons_self]
    exact ih (fun f h => stable f (List.mem_cons_of_mem e h))

end Aurora.Core.OpenHypergraph
end
