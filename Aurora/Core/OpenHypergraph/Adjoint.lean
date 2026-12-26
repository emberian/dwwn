module
public import Aurora.Core.OpenHypergraph.Rows
public import Aurora.Core.OpenHypergraph.Dual

/-! # Evaluating and linearizing multi-regime polynomial rows

The differential of a row is an ordered sequence of additions into a fresh
target. A coefficient is either static or a reference to one primal wire.
The latter case records the two product-rule contributions separately, even
for squares. Addition routes both summands componentwise. Projecting a scalar
or product from another regime gives zero.
-/

public section
namespace Aurora.Core.OpenHypergraph
open Aurora.Prelude Aurora.Core.Syntax
variable {Sig : AlgSig}

@[expose] def Monomial.value (r : Sig.Regime) (v : RegimeAssign Sig r) :
    Monomial Sig → Sig.Carrier r
  | .route _ a => v a
  | .lit s c => if h : s = r then h ▸ c else (Sig.ring r).zero
  | .lin s c a => if h : s = r then (Sig.ring r).mul (h ▸ c) (v a) else (Sig.ring r).zero
  | .bil s a b => if s = r then (Sig.ring r).mul (v a) (v b) else (Sig.ring r).zero

set_option backward.match.sparseCases false in
/-- A bound on declared targets suffices for every issued write.
This can be checked without constructing the polynomial rows. -/
theorem rows_targets {S : AlgSig} (e : HEdge S) (rs : List (Nat × List (Monomial S)))
    (h : rows e = some rs) : ∀ p ∈ rs, p.1 ∈ e.tgts := by
  have aux (ok : Bool) (f : Nat → List (Monomial S)) (hs : emitRows e.tgts ok f = some rs) :
      ∀ p ∈ rs, p.1 ∈ e.tgts := by
    unfold emitRows at hs
    split at hs
    · cases hs
      intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact List.fst_mem_of_mem_zipIdx hq
    · contradiction
  unfold rows at h
  dsimp only at h
  split at h <;> first | exact aux _ _ h | contradiction

/-- Simultaneous assignment. Each row reads from the pre-edge valuation. -/
@[expose] def step (r : Sig.Regime) (v : RegimeAssign Sig r) (e : HEdge Sig) :
    Option (RegimeAssign Sig r) := do
  let rs ← rows e
  let C := Sig.ring r
  return rs.foldl (fun u p =>
    let z := p.2.foldr (fun m acc => C.add (m.value r v) acc) C.zero
    fun i => if i = p.1 then z else u i) v


@[expose] def evalRegime (r : Sig.Regime) (net : HNet Sig) (x : List (Sig.Carrier r)) :
    Option (RegimeAssign Sig r) :=
  if x.length = net.inputs.length then
    net.edges.foldlM (step r) (scatter (Sig.ring r) net.inputs x)
  else none

structure Slope (Sig : AlgSig) where
  r : Sig.Regime
  src : Nat
  dst : Nat
  coeff : Sum (Option (Sig.Carrier r)) Nat

@[expose] def differential (t : Nat) : Monomial Sig → List (Slope Sig)
  | .route r a => [⟨r,a,t,.inl none⟩]
  | .lit .. => []
  | .lin r c a => [⟨r,a,t,.inl (some c)⟩]
  | .bil r a b => [⟨r,a,t,.inr b⟩, ⟨r,b,t,.inr a⟩]

@[expose] def slopes (net : HNet Sig) : List (Slope Sig) :=
  net.edges.flatMap fun e =>
    ((rows e).getD []).flatMap fun p => p.2.flatMap (differential p.1)

@[expose] def Slope.atPoint (r : Sig.Regime) (v : RegimeAssign Sig r) (s : Slope Sig) :
    Shear (Sig.Carrier r) :=
  (s.dst, s.src, match s.coeff with
    | .inl none => (Sig.ring r).one
    | .inl (some c) => if h : s.r = r then h ▸ c else (Sig.ring r).zero
    | .inr w => if s.r = r then v w else (Sig.ring r).zero)

@[expose] def jvpRegime (r : Sig.Regime) (net : HNet Sig) (v dx : RegimeAssign Sig r) :
    RegimeAssign Sig r :=
  ((slopes net).map (Slope.atPoint r v)).foldl (shear (Sig.ring r))
    (scatter (Sig.ring r) net.inputs (net.inputs.map dx))

end Aurora.Core.OpenHypergraph
end
