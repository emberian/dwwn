module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic
public import Aurora.Core.ModesAndGrades
public import Aurora.Core.Syntax
public import Aurora.Core.ABTAndCAM
public import Aurora.Exec.OpenHypergraphCsrInterface

/-!
# `Aurora.Core.OpenHypergraph` — Unified `(L⁺ ⇄ K⁻)` Graded `OpenHypergraph` & `Optic` Spine

Canonical single-spine forward/backward cospan IR (`S → H ← T`) over arbitrary `(Sig : AlgSig)`,
re-exporting `Aurora.Exec.OpenHypergraph.{FiniteFunction, IndexedCoproduct, CsrOpenHypergraph,
DiffHgOp, CompiledOptic}` directly (zero twin CSR structs!) and extending it to heterogeneous
multi-regime `AlgSig`, Lilac `.linExact` separating randomness pad ports, and `HomoiconicArena`
CSR DAG storage.
-/

public section

namespace Aurora.Core.OpenHypergraph

open Aurora.Prelude Aurora.Core Aurora.Core.Syntax Aurora.Core.ABT

export Aurora.Exec.OpenHypergraph
  (FiniteFunction IndexedCoproduct CsrOpenHypergraph DiffHgOp CompiledOptic)

/-- Bend boundary legs `(FA + RA) → (FB + RB)` into Kirchhoff/OpenPiop form `(FA + RB) → (FB + RA)`
(`open_hypergraphs::strict::functor::optic::partial_dagger` / `Optic::adapt`). -/
@[expose] def partialDagger {O A : Type}
    (c : CsrOpenHypergraph O A) (nFA nFB nRA nRB : Nat) : CsrOpenHypergraph O A :=
  let sNew : FiniteFunction :=
    ⟨c.s.table.extract 0 nFA ++ c.t.table.extract nFB (nFB + nRB), c.w.size⟩
  let tNew : FiniteFunction :=
    ⟨c.t.table.extract 0 nFB ++ c.s.table.extract nFA (nFA + nRA), c.w.size⟩
  { c with s := sNew, t := tNew }

/-- Graded multi-sorted wire declaration: carries `Ty Sig`, `FIPGrade` (`.linExact` for one-time
Lilac blinding pads and `SoonSlot` tickets), and `SecrecyLabel`. -/
structure WireDecl (Sig : AlgSig) where
  ty    : Ty Sig
  grade : FIPGrade
  sec   : SecrecyLabel
  deriving DecidableEq

/-- Unified forward `L⁺` / backward `K⁻` hyperedge signature over `(Sig : AlgSig)`.
Linear & structural generators carry `0` optic residuals; `blindCommit` consumes an explicit
`.linExact` `.hid` pad wire (retiring ambient `MachineState.padTape` and `.pub`-seed masks). -/
inductive HOp (Sig : AlgSig) where
  | const         (r : Sig.Regime) (c : Sig.Carrier r)
  | copy          (r : Sig.Regime) (arity : Nat)
  | add           (r : Sig.Regime)
  | neg           (r : Sig.Regime)
  | scale         (r : Sig.Regime) (c : Sig.Carrier r)
  | mul           (r : Sig.Regime)
  | matVec        (r : Sig.Regime) (rows cols : Nat) (weights : Array (Sig.Carrier r))
  | varMatVec     (r : Sig.Regime) (rows cols : Nat) (transpose : Bool)
  | outer         (r : Sig.Regime) (rows cols : Nat)
  | rankOneUpdate (r : Sig.Regime) (dim : Nat) (alpha : Sig.Carrier r)
  | hadamard      (r : Sig.Regime) (logDim : Nat)
  | mbpPerm       (r : Sig.Regime) (inLen : Nat) (gather : Array Nat)
  | lookup        (r : Sig.Regime) (table : Array (Sig.Carrier r))
  | bvPrim        (w : Nat) (op : BvBinOp)
  | bridgeEmbed   (w : Nat) (r₁ r₂ : Sig.Regime)
  | blindCommit   (r : Sig.Regime) (holder : CommitHolder) (tag : UInt64) (phase : Nat)
  | squeezeChal   (r : Sig.Regime) (phaseStep : Nat)
  | memEffect     (space : Nat) (width : ByteWidth) (isWrite : Bool)
  | gammaSec      (r : Sig.Regime)

@[expose] def HOp.isZeroResidual {Sig : AlgSig} : HOp Sig → Bool
  | .const .. | .copy .. | .add .. | .neg .. | .scale .. | .matVec ..
  | .hadamard .. | .mbpPerm .. | .blindCommit .. | .lookup .. | .squeezeChal .. => true
  | .mul .. | .varMatVec .. | .outer .. | .rankOneUpdate ..
  | .bvPrim .. | .bridgeEmbed .. | .memEffect .. | .gammaSec .. => false

/-- Projection of a homogeneous regime-`r` differentiable hyperedge onto `DiffHgOp`.
Negation is the scalar action of minus one. -/
@[expose] def HOp.toDiffHgOp? {Sig : AlgSig} (r : Sig.Regime) :
    HOp Sig → Option (DiffHgOp (Sig.Carrier r))
  | .const r' c => if h : r' = r then some (.const (h ▸ c)) else none
  | .copy r' k  => if r' = r then some (.copy k) else none
  | .add r'     => if r' = r then some .add else none
  | .neg r'     => if r' = r then some (.scale ((Sig.ring r).neg (Sig.ring r).one)) else none
  | .scale r' c => if h : r' = r then some (.scale (h ▸ c)) else none
  | .mul r'     => if r' = r then some .mul else none
  | .matVec r' rows cols w => if h : r' = r then some (.matVec rows cols (h ▸ w)) else none
  | _ => none

/-- Authoring netlist hyperedge (`Net` view for structural induction before CSR packing). -/
structure HEdge (Sig : AlgSig) where
  op   : HOp Sig
  srcs : List Nat
  tgts : List Nat

/-- Inductive cospan netlist `inputs → edges ← outputs` with explicit `.linExact` Lilac pad ports. -/
structure HNet (Sig : AlgSig) where
  wires     : List (WireDecl Sig)
  edges     : List (HEdge Sig)
  inputs    : List Nat
  padInputs : List Nat
  outputs   : List Nat

/-- Canonical typed CSR `OpenHypergraph` over `(Sig : AlgSig)`. -/
abbrev OpenHypergraph (Sig : AlgSig) : Type :=
  CsrOpenHypergraph (WireDecl Sig) (HOp Sig)

/-- CSR-packed `OpenHypergraph` paired with explicit `.linExact` Lilac pad input indices. -/
structure HHg (Sig : AlgSig) where
  core      : OpenHypergraph Sig
  padInputs : Array Nat

/-- Cut-staging mask (`true` = materialize internal wire into residual boundary `M` as `↓⁺` cell). -/
abbrev CutMask : Type := Array Bool

/-- Symmetric monoidal Optic image in the SAME hypergraph IR:
`fwd : F(A) → F(B) ⊗ M` and `rev : M ⊗ R(B) → R(A)` sharing deduplicated `residuals`. -/
structure HOptic (Sig : AlgSig) where
  fwd       : HNet Sig
  rev       : HNet Sig
  residuals : List Nat

/-- Regime-indexed wire valuation `0 .. nw - 1`. -/
abbrev RegimeAssign (Sig : AlgSig) (r : Sig.Regime) : Type := Nat → Sig.Carrier r

@[expose] def dotPorts {Sig : AlgSig} (r : Sig.Regime) (ports : List Nat)
    (u v : RegimeAssign Sig r) : Sig.Carrier r :=
  let C := Sig.ring r
  ports.foldl (fun acc w => C.add acc (C.mul (u w) (v w))) C.zero

/-- Locked Stage-A Single-Spine Contract (`lean-audit snapshot` ratchet target). -/
structure HypergraphOpticSpine (Sig : AlgSig) where
  toHg        : HNet Sig → HHg Sig
  wfGraded    : HHg Sig → Bool
  evalRegime  : (r : Sig.Regime) → HNet Sig → List (Sig.Carrier r) → Option (RegimeAssign Sig r)
  jvpRegime   : (r : Sig.Regime) → HNet Sig → RegimeAssign Sig r → RegimeAssign Sig r → RegimeAssign Sig r
  toOptic     : CutMask → HNet Sig → HOptic Sig
  adapt       : HOptic Sig → HNet Sig
  packArena   : HHg Sig → HomoiconicArena → Option (HomoiconicArena × CamHandle)
  unpackArena : HomoiconicArena → CamHandle → Option (HHg Sig)
  /-- (1) Pure linear / Hadamard / MatVec / MBP / Lilac-blinded nets allocate `0` residual wires. -/
  linear_zero_residuals : ∀ (net : HNet Sig),
    (net.edges.all fun e => e.op.isZeroResidual) = true →
    (toOptic #[] net).residuals = []
  /-- (2) Universal `∀`-net VJP / sumcheck-cotangent pullback law (`⟨q, J dx⟩ = ⟨rev(tape, q), dx⟩`). -/
  toOptic_vjp_sound : ∀ (r : Sig.Regime) (mask : CutMask) (net : HNet Sig)
    (x : List (Sig.Carrier r)) (v dx q : RegimeAssign Sig r),
    wfGraded (toHg net) = true →
    evalRegime r net x = some v →
    ∃ revAssign,
      evalRegime r (toOptic mask net).rev
        (((toOptic mask net).residuals.map v) ++ (net.outputs.map q)) = some revAssign ∧
      dotPorts r net.outputs q (jvpRegime r net v dx) =
        dotPorts r net.inputs revAssign dx
  /-- (3) Lilac `.linExact` pad discipline: every `blindCommit` pad wire is `.linExact`, `.hid`,
  in `padInputs`, and consumed at most once across the entire cospan (zero two-time-pad reuse). -/
  blindPads_linExact_once : ∀ (net : HNet Sig),
    wfGraded (toHg net) = true →
    net.padInputs.Nodup ∧
    ∀ e ∈ net.edges, ∀ r h tag ph msgW padW,
      e.op = .blindCommit r h tag ph → e.srcs = [msgW, padW] →
      padW ∈ net.padInputs ∧
      net.wires[padW]? = some ⟨.alg r, .linExact, .hid⟩
  /-- (4) $O(|W| + |E|)$ DAG-preserving CSR arena roundtrip (zero tree unfolding or split bloat). -/
  arena_csr_roundtrip : ∀ (g : HHg Sig) (a₀ a : HomoiconicArena) (h : CamHandle),
    a₀.Valid → wfGraded g = true →
    packArena g a₀ = some (a, h) →
    a.Valid ∧ unpackArena a h = some g

end Aurora.Core.OpenHypergraph
end
