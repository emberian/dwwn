module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic
public import Aurora.Core.ModesAndGrades
public import Aurora.Exec.LoopFusionInterface

set_option autoImplicit false

public section

namespace Aurora.Exec.OpenHypergraph

open Aurora.Prelude
open Aurora.Core
open Aurora.Exec.LoopOpt

/-!
# `Aurora.Exec.OpenHypergraphCsrInterface` — Locked Stage-A Contract for Data-Parallel Open Hypergraphs (`arXiv:2305.01041`) & `catgrad` Wavefront `Optic` Execution

Mechanizes the CSR array algorithms of `open-hypergraphs` and `catgrad` on `FIPGrade` and `LoopOpt`:
1. **`FiniteFunction` & `IndexedCoproduct`**: Flat `Array Nat` gather, tensor, `flatmap`, `converse`.
2. **Monogamous `FIPGrade` Spider Incidence**: Classifies wire `(inDeg, outDeg)` directly into `FIPGrade`.
3. **Kahn Wavefronts (`parallelSsa`)**: Hazard-free `MIMD × SIMD` parallel SSA layers (`inDeg ≤ 1`).
4. **Multi-Ring `Optic`**: `0` residual wires on linear maps + universal VJP duality `⟨q, J dx⟩ = ⟨rev q, dx⟩`.
-/

/-- Flat index map `table : Fin source → Fin target` (`open_hypergraphs::FiniteFunction`). -/
structure FiniteFunction where
  table  : Array Nat
  target : Nat
  deriving DecidableEq, Repr

/-- Segmented CSR array of `FiniteFunction`s (`open_hypergraphs::IndexedCoproduct`). -/
structure IndexedCoproduct where
  lengths : Array Nat
  values  : FiniteFunction
  deriving DecidableEq, Repr

/-- Strict cospan open hypergraph with wire labels `O` and hyperedge operations `A`. -/
structure CsrOpenHypergraph (O A : Type) where
  s  : FiniteFunction
  t  : FiniteFunction
  w  : Array O
  x  : Array A
  hs : IndexedCoproduct
  ht : IndexedCoproduct
  deriving DecidableEq, Repr

/-- Differentiable & linear-pullback algebraic operations over any ring carrier `R`. -/
inductive DiffHgOp (R : Type) where
  | const  (val : R)
  | copy   (arity : Nat)
  | add
  | scale  (coeff : R)
  | mul
  | matVec (rows cols : Nat) (weights : Array R)
  deriving DecidableEq, Repr

/-- Concrete SSA hyperedge emitted inside a parallel Kahn wavefront (`catgrad::ssa::SSA`). -/
structure WavefrontSsa (O A : Type) where
  edgeId  : Nat
  op      : A
  sources : Array (Nat × O)
  targets : Array (Nat × O)
  deriving DecidableEq, Repr

/-- Paired forward + backward open-hypergraph optic with explicit residual wire count. -/
structure CompiledOptic (O R : Type) where
  fwd           : CsrOpenHypergraph O (DiffHgOp R)
  rev           : CsrOpenHypergraph O (DiffHgOp R)
  residualCount : Nat
  deriving DecidableEq, Repr

/-- Locked Stage-A contract for CSR Open Hypergraphs, Kahn `parallel_ssa`, and `catgrad` Optics. -/
structure LockedOpenHypergraphCsrContract where
  ffValid : FiniteFunction → Bool
  ffId    : Nat → FiniteFunction
  ffComp  : FiniteFunction → FiniteFunction → Option FiniteFunction
  /-- 1. Category laws on `FiniteFunction` (`gather` associativity & identities). -/
  ffComp_assoc :
    ∀ f g h fg gh,
      ffValid f = true → ffValid g = true → ffValid h = true →
      ffComp f g = some fg → ffComp g h = some gh →
      ffComp fg h = ffComp f gh
  ffComp_id_left :
    ∀ f, ffValid f = true → ffComp (ffId f.table.size) f = some f
  ffComp_id_right :
    ∀ f, ffValid f = true → ffComp f (ffId f.target) = some f
  /-- 2. Monogamous wire-incidence `FIPGrade` classifier (`catgrad` `MultipleRead`/`MultipleWrite` gate). -/
  wireFipGrade : CsrOpenHypergraph Unit (DiffHgOp UInt64) → Nat → FIPGrade
  monogamousHypergraphOk : ∀ {O A : Type}, CsrOpenHypergraph O A → Bool
  /-- 3. Kahn sparse-frontier parallel SSA wavefront decomposition (`strict::layer` + `catgrad::ssa`). -/
  parallelSsa :
    ∀ {O A : Type}, CsrOpenHypergraph O A → Option (Array (Array (WavefrontSsa O A)))
  /-- Every emitted wavefront has pairwise-disjoint target wires and zero intra-layer RAW/WAW hazards. -/
  parallelSsa_wavefront_hazard_free :
    ∀ {O A : Type} (g : CsrOpenHypergraph O A) (layers : Array (Array (WavefrontSsa O A))),
      parallelSsa g = some layers →
      ∀ l ∈ layers.toList, ∀ e₁ ∈ l.toList, ∀ e₂ ∈ l.toList,
        e₁.edgeId ≠ e₂.edgeId →
        (∀ w, w ∈ (e₁.targets.toList.map Prod.fst) → w ∉ (e₂.targets.toList.map Prod.fst)) ∧
        (∀ w, w ∈ (e₁.targets.toList.map Prod.fst) → w ∉ (e₂.sources.toList.map Prod.fst))
  /-- 4. Multi-ring `Optic` compiler + `0`-residual linear pullback + Transposed-Jacobian VJP theorem. -/
  compileOptic :
    ∀ {R : Type}, CommRingModel R → CsrOpenHypergraph Unit (DiffHgOp R) →
      Option (CompiledOptic Unit R)
  evalHg :
    ∀ {R : Type}, CommRingModel R → CsrOpenHypergraph Unit (DiffHgOp R) →
      Array R → Option (Array R)
  jvpHg :
    ∀ {R : Type}, CommRingModel R → CsrOpenHypergraph Unit (DiffHgOp R) →
      Array R → Array R → Option (Array R)
  /-- Purely linear hypergraphs (`const`/`copy`/`add`/`scale`/`matVec`, zero `.mul`) emit **`0` residual wires**! -/
  optic_linear_zero_residuals :
    ∀ {R : Type} (C : CommRingModel R) (g : CsrOpenHypergraph Unit (DiffHgOp R))
      (opt : CompiledOptic Unit R),
      (∀ op ∈ g.x.toList, op ≠ .mul) →
      compileOptic C g = some opt →
      opt.residualCount = 0
  /-- Universal VJP / Adjoint Duality (`∀` rings `C`, inputs `x`, tangents `dx`, output coterms `q`):
      `⟨q, J_g(x) dx⟩ = ⟨rev_g(residuals(x), q), dx⟩`! -/
  optic_vjp_duality :
    ∀ {R : Type} (C : CommRingModel R) (g : CsrOpenHypergraph Unit (DiffHgOp R))
      (opt : CompiledOptic Unit R) (x dx q fwdOut dy gradX : Array R),
      compileOptic C g = some opt →
      evalHg C opt.fwd x = some fwdOut →
      jvpHg C g x dx = some dy →
      q.size = dy.size →
      dx.size = x.size →
      evalHg C opt.rev ((fwdOut.extract (fwdOut.size - opt.residualCount) fwdOut.size) ++ q) = some gradX →
      gradX.size = dx.size ∧
      (List.range dy.size).foldl (fun acc k => C.add acc (C.mul (q.getD k C.zero) (dy.getD k C.zero))) C.zero =
        (List.range dx.size).foldl (fun acc i => C.add acc (C.mul (gradX.getD i C.zero) (dx.getD i C.zero))) C.zero

end Aurora.Exec.OpenHypergraph

end
