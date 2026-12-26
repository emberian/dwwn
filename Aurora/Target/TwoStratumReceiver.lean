module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.Envelope
public import Aurora.Core.ModesAndGrades
public import Aurora.Core.Syntax
public import Aurora.Proof.MBP
public import Aurora.Proof.FoldCore
public import Aurora.Choreo.HidVal

/-!
# `Aurora.Target.TwoStratumReceiver` — Two-Stratum Receiver, Universal Homomorphism, & Crypto-Agile Backend Envelope

Mechanizes the unified two-stratum verification receiver shared by all five target emitters:

1. **Two-Stratum Receiver Program (`BoundaryBinding`, `TwoStratumProg`)**:
   Couples a control/transcript/Merkle/boundary shell (`List ShellOp`) with straight-line
   algebraic verifier kernels (`List (VOp R)`) and explicit per-input `BoundaryBinding` tags
   across all four `Aurora.Core.Syntax.BoundaryKind` variants (`.committedCell`, `.virtualWire`,
   `.sharedNode`, and `.authenticatedInput` for commitment-free host-authenticated calldata).

2. **One Universal Receiver Homomorphism (`ReceiverAlg`, `ReceiverHom`, `evalVProgAlg`, `twoStratum_receive_hom`)**:
   Abstracts algebraic kernel execution into a single lawful algebra `ReceiverAlg R H`,
   instantiated by:
   - `plainReceiverAlg C` (direct `CommRingModel R` evaluation, proved identical to
     `Aurora.Core.Syntax.evalVProg` in `evalVProgAlg_plain_eq`),
   - `evalVProgVeil` applies an indexed one-step homomorphism and threads a fresh
     pad cursor. `countVProgOps` accounts for SSA instructions once, independent of fanout.
   Proving `twoStratum_receive_hom` once for arbitrary `ReceiverHom φ` subsumes separate
   per-receiver homomorphism proofs.

3. **First-Class Crypto-Agile Backend Envelope & `SlbcCheckC` Bypass (`AgileProofEnvelope`, `verifyEnvelopeHeader`)**:
   Admits all four `PcsBackendFamily` citizens: `.clearWitness` (`SlbcCheckC` small-witness
   bypass rejecting `.hid` via `clearBypass_rejects_hid`), `.voleInTheHead` (`0` Merkle paths),
   `.hashCodewordBcs` (`BinPcs`, `WHIR`/`LiftWHIR`, `TensorZoda`), and first-class
   `.latticeAjtaiFold` (`akitaWhiteout`, `payPerSupportAjtai`, `coLatticeThresholdMpc`) enforcing
   `κ ≥ 2`, `2 * responseInfNorm < modulusQ`, `responseL2Sq ≤ betaSisSq`, and statistical/MPC
   hiding on `.hid` workloads (`latticeReceiver_sound_guard`).

4. **Envelope serialization** binds the backend, statement and framed proof
   payload using the canonical, injective encoding in `Aurora.Target.Envelope`.
-/

public section

namespace Aurora.Target.Receiver

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Proof.FoldCore
open Aurora.Choreo

/-! ## 1. Two-Stratum Receiver Program & Four-Kind Boundary Bindings -/

/-- Explicit per-input boundary binding connecting a verifier input slot to one of the four
`Aurora.Core.Syntax.BoundaryKind` regimes (`.committedCell`, `.virtualWire`, `.sharedNode`,
or host-authenticated `.authenticatedInput`). -/
structure BoundaryBinding where
  inputIdx : Nat
  kind     : BoundaryKind
  secrecy  : SecrecyLabel
  digest   : Hash256
  deriving DecidableEq, Repr, Inhabited

/-- Count how many boundary bindings require an extra PCS commitment cell (`.committedCell`). -/
@[expose] def countCommittedBindings : List BoundaryBinding → Nat
  | [] => 0
  | b :: rest =>
    (match b.kind with | .committedCell => 1 | _ => 0) + countCommittedBindings rest

/-- Check whether every input binding is host-authenticated calldata (`.authenticatedInput`). -/
@[expose] def allInputsAuthenticated : List BoundaryBinding → Bool
  | [] => true
  | b :: rest => (b.kind == .authenticatedInput) && allInputsAuthenticated rest

/-- When every input is host-authenticated calldata, zero extra PCS commitments are needed. -/
theorem allInputsAuthenticated_zero_commitments :
    (bs : List BoundaryBinding) →
    allInputsAuthenticated bs = true →
    countCommittedBindings bs = 0
  | [], _ => rfl
  | b :: rest, h => by
    unfold allInputsAuthenticated at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    unfold countCommittedBindings
    rw [h.1, allInputsAuthenticated_zero_commitments rest h.2]

/-- Two-stratum receiver program pairing an outer cryptographic shell (`List ShellOp`),
explicit per-input boundary bindings, and an inner straight-line algebraic kernel (`List (VOp R)`). -/
structure TwoStratumProg (R : Type) where
  bindings : List BoundaryBinding
  shell    : List ShellOp
  vops     : List (VOp R)
  deriving DecidableEq, Repr

/-- Check that every boundary binding in `prog` uses a public `.authenticatedInput` when
operating in commitment-free calldata mode. -/
@[expose] def TwoStratumProg.isCommitmentFree {R : Type} (prog : TwoStratumProg R) : Bool :=
  allInputsAuthenticated prog.bindings

/-- Assertions inspect an existing wire without allocating a destination.
An explicit case for every opcode avoids the choice-dependent sparse matcher. -/
@[expose] def nextVDef {R : Type} (defs : Nat) : VOp R → Nat
  | .assertZero _ => defs
  | .loadConst _ | .loadInput _ | .addWires .. | .subWires .. | .mulWires ..
  | .negWire _ | .scaleWire .. => defs + 1

/-- All source operands must exist *before* the instruction executes. -/
@[expose] def vopReadsInScope {R : Type} (numInputs defs : Nat) : VOp R → Bool
  | .loadConst _ => true
  | .loadInput i => decide (i < numInputs)
  | .addWires i j | .subWires i j | .mulWires i j => decide (i < defs) && decide (j < defs)
  | .negWire i | .scaleWire _ i | .assertZero i => decide (i < defs)

@[expose] def checkVProgWellScopedFrom {R : Type} (numInputs defs : Nat) :
    List (VOp R) → Bool
  | [] => true
  | op :: ops =>
    vopReadsInScope numInputs defs op &&
      checkVProgWellScopedFrom numInputs (nextVDef defs op) ops

/-- Shared source check for all backends. The total interpreter's zero default
is never an admissible source of values for generated code. -/
@[expose] def checkVProgWellScoped {R : Type} (numInputs : Nat) (vops : List (VOp R)) : Bool :=
  checkVProgWellScopedFrom numInputs 0 vops

theorem scope_rejects_undefined_reads :
    checkVProgWellScoped 1 ([.assertZero 9] : List (VOp UInt64)) = false ∧
    checkVProgWellScoped 1 ([.loadInput 1] : List (VOp UInt64)) = false ∧
    checkVProgWellScoped 1 ([.loadInput 0, .assertZero 0, .negWire 1] :
      List (VOp UInt64)) = false := by decide

/-- Constructive `CommRingModel UInt64` (wrapping 64-bit arithmetic mod $2^{64}$). -/
@[expose] def u64RingModel : Aurora.Prelude.CommRingModel UInt64 where
  zero          := 0
  one           := 1
  add           := (· + ·)
  mul           := (· * ·)
  neg           := (- ·)
  add_assoc     := UInt64.add_assoc
  add_comm      := UInt64.add_comm
  zero_add      := UInt64.zero_add
  add_zero      := UInt64.add_zero
  add_left_neg  := fun a => by rw [UInt64.add_comm, ← UInt64.sub_eq_add_neg, UInt64.sub_self]
  mul_assoc     := UInt64.mul_assoc
  mul_comm      := UInt64.mul_comm
  one_mul       := UInt64.one_mul
  mul_one       := UInt64.mul_one
  zero_mul      := @UInt64.zero_mul
  mul_zero      := @UInt64.mul_zero
  left_distrib  := @UInt64.mul_add
  right_distrib := @UInt64.add_mul

/-- 12-operation straight-line verifier kernel checking two simultaneous relations
on four authenticated witness inputs `(a, b, c, d)`:
1. QuickSilver degree-2 product check: `a * b - c = 0`
2. Linear affine fold check: `3 * a + 5 * b - d = 0` -/
@[expose] def productFoldVops {R : Type} (three five : R) : List (VOp R) :=
  [ .loadInput 0
  , .loadInput 1
  , .loadInput 2
  , .loadInput 3
  , .mulWires 0 1
  , .subWires 4 2
  , .assertZero 5
  , .scaleWire three 0
  , .scaleWire five 1
  , .addWires 6 7
  , .subWires 8 3
  , .assertZero 9 ]

@[expose] def demoVopsU64 : List (VOp UInt64) := productFoldVops 3 5

@[expose] def demoWireBase : Nat := 8

/-- Concrete 256-bit leaf, 2-level sibling path, and computed root for the cryptographic shell. -/
@[expose] def demoLeaf : Hash256 := ⟨0x11, 0x22, 0x33, 0x44⟩
@[expose] def demoSib0 : Hash256 := ⟨0x55, 0x66, 0x77, 0x88⟩
@[expose] def demoSib1 : Hash256 := ⟨0x99, 0xaa, 0xbb, 0xcc⟩

@[expose] def demoMerklePath : List MerkleStep256 :=
  [ { sibling := demoSib0, isRight := true }
  , { sibling := demoSib1, isRight := false } ]

@[expose] def demoMerkleRoot : Hash256 :=
  computeMerkleRoot256 defaultCompress256 demoLeaf demoMerklePath

@[expose] def demoShellOps : List ShellOp :=
  [ .absorbWords [7, 11, 77, 76]
  , .squeezeChallenge 0x4155524f5241
  , .verifyMerkle256 demoLeaf demoMerkleRoot demoMerklePath
  , .checkBoundary .authenticatedInput demoMerkleRoot demoMerkleRoot
  , .runAlgebraicOps demoVopsU64.length ]

@[expose] def demoBindings : List BoundaryBinding :=
  [ { inputIdx := 0, kind := .authenticatedInput, secrecy := .pub, digest := demoMerkleRoot }
  , { inputIdx := 1, kind := .authenticatedInput, secrecy := .pub, digest := demoMerkleRoot }
  , { inputIdx := 2, kind := .authenticatedInput, secrecy := .pub, digest := demoMerkleRoot }
  , { inputIdx := 3, kind := .authenticatedInput, secrecy := .pub, digest := demoMerkleRoot } ]

@[expose] def demoTwoStratumU64 : TwoStratumProg UInt64 :=
  { bindings := demoBindings, shell := demoShellOps, vops := demoVopsU64 }

@[expose] def demoTwoStratumP251 : TwoStratumProg Nat :=
  { bindings := demoBindings, shell := demoShellOps, vops := (productFoldVops 3 5) }

/-! ## 2. Universal Receiver Algebra & Once-Proved Homomorphism (`twoStratum_receive_hom`) -/

/-- Abstract algebraic carrier for executing straight-line `VOp R` verifier kernels. -/
structure ReceiverAlg (R H : Type) where
  zero    : H
  ofConst : R → H
  add     : H → H → H
  sub     : H → H → H
  mul     : H → H → H
  neg     : H → H
  scale   : R → H → H
  isZero  : H → Bool

/-- Structure-preserving homomorphism between two receiver algebras `A₁` and `A₂`. -/
structure ReceiverHom {R H₁ H₂ : Type}
    (A₁ : ReceiverAlg R H₁) (A₂ : ReceiverAlg R H₂) where
  map         : H₁ → H₂
  map_zero    : map A₁.zero = A₂.zero
  map_ofConst : ∀ c, map (A₁.ofConst c) = A₂.ofConst c
  map_add     : ∀ x y, map (A₁.add x y) = A₂.add (map x) (map y)
  map_sub     : ∀ x y, map (A₁.sub x y) = A₂.sub (map x) (map y)
  map_mul     : ∀ x y, map (A₁.mul x y) = A₂.mul (map x) (map y)
  map_neg     : ∀ x, map (A₁.neg x) = A₂.neg (map x)
  map_scale   : ∀ k x, map (A₁.scale k x) = A₂.scale k (map x)
  map_isZero  : ∀ x, A₁.isZero x = true → A₂.isZero (map x) = true

/-- Total tape lookup over an abstract `ReceiverAlg R H` with `A.zero` fallback. -/
@[expose] def algTapeGet {R H : Type} (A : ReceiverAlg R H) (tape : List H) (idx : Nat) : H :=
  match tape[idx]? with
  | some v => v
  | none   => A.zero

/-- Evaluate one `VOp R` instruction in an arbitrary `ReceiverAlg R H`. -/
@[expose] def evalVOpAlg {R H : Type} (A : ReceiverAlg R H)
    (inputs : List H) (state : List H × Bool) (op : VOp R) : List H × Bool :=
  let (tape, ok) := state
  match op with
  | .loadConst c   => (tape ++ [A.ofConst c], ok)
  | .loadInput i   => (tape ++ [algTapeGet A inputs i], ok)
  | .addWires i j  => (tape ++ [A.add (algTapeGet A tape i) (algTapeGet A tape j)], ok)
  | .subWires i j  => (tape ++ [A.sub (algTapeGet A tape i) (algTapeGet A tape j)], ok)
  | .mulWires i j  => (tape ++ [A.mul (algTapeGet A tape i) (algTapeGet A tape j)], ok)
  | .negWire i     => (tape ++ [A.neg (algTapeGet A tape i)], ok)
  | .scaleWire k i => (tape ++ [A.scale k (algTapeGet A tape i)], ok)
  | .assertZero i  => (tape, ok && A.isZero (algTapeGet A tape i))

/-- Evaluate a straight-line `VOp R` program in an arbitrary `ReceiverAlg R H`. -/
@[expose] def evalVProgAlg {R H : Type} (A : ReceiverAlg R H)
    (inputs : List H) (prog : List (VOp R)) : List H × Bool :=
  prog.foldl (evalVOpAlg A inputs) ([], true)

private theorem algTapeGet_map {R H₁ H₂ : Type}
    {A₁ : ReceiverAlg R H₁} {A₂ : ReceiverAlg R H₂}
    (φ : ReceiverHom A₁ A₂) (tape : List H₁) (idx : Nat) :
    algTapeGet A₂ (tape.map φ.map) idx = φ.map (algTapeGet A₁ tape idx) := by
  unfold algTapeGet
  rw [List.getElem?_map]
  cases tape[idx]? with
  | none => exact φ.map_zero.symm
  | some v => rfl

private theorem evalVOpAlg_hom_step {R H₁ H₂ : Type}
    {A₁ : ReceiverAlg R H₁} {A₂ : ReceiverAlg R H₂}
    (φ : ReceiverHom A₁ A₂) (inputs : List H₁)
    (tape₁ : List H₁) (ok₁ ok₂ : Bool) (hOk : ok₁ = true → ok₂ = true) (op : VOp R) :
    let r₁ := evalVOpAlg A₁ inputs (tape₁, ok₁) op
    let r₂ := evalVOpAlg A₂ (inputs.map φ.map) (tape₁.map φ.map, ok₂) op
    r₂.1 = r₁.1.map φ.map ∧ (r₁.2 = true → r₂.2 = true) := by
  cases op with
  | loadConst c =>
    simp only [evalVOpAlg, List.map_append, List.map_cons, List.map_nil, φ.map_ofConst]
    exact ⟨trivial, hOk⟩
  | loadInput i =>
    simp only [evalVOpAlg, List.map_append, List.map_cons, List.map_nil, algTapeGet_map]
    exact ⟨trivial, hOk⟩
  | addWires i j =>
    simp only [evalVOpAlg, List.map_append, List.map_cons, List.map_nil, algTapeGet_map, φ.map_add]
    exact ⟨trivial, hOk⟩
  | subWires i j =>
    simp only [evalVOpAlg, List.map_append, List.map_cons, List.map_nil, algTapeGet_map, φ.map_sub]
    exact ⟨trivial, hOk⟩
  | mulWires i j =>
    simp only [evalVOpAlg, List.map_append, List.map_cons, List.map_nil, algTapeGet_map, φ.map_mul]
    exact ⟨trivial, hOk⟩
  | negWire i =>
    simp only [evalVOpAlg, List.map_append, List.map_cons, List.map_nil, algTapeGet_map, φ.map_neg]
    exact ⟨trivial, hOk⟩
  | scaleWire k i =>
    simp only [evalVOpAlg, List.map_append, List.map_cons, List.map_nil, algTapeGet_map, φ.map_scale]
    exact ⟨trivial, hOk⟩
  | assertZero i =>
    simp only [evalVOpAlg, algTapeGet_map]
    refine ⟨trivial, ?_⟩
    intro hAnd
    simp only [Bool.and_eq_true] at hAnd ⊢
    exact ⟨hOk hAnd.1, φ.map_isZero _ hAnd.2⟩

private theorem evalVProgAlg_hom_fold {R H₁ H₂ : Type}
    {A₁ : ReceiverAlg R H₁} {A₂ : ReceiverAlg R H₂}
    (φ : ReceiverHom A₁ A₂) (inputs : List H₁) :
    (ops : List (VOp R)) → (tape₁ : List H₁) → (ok₁ ok₂ : Bool) →
    (ok₁ = true → ok₂ = true) →
    let r₁ := ops.foldl (evalVOpAlg A₁ inputs) (tape₁, ok₁)
    let r₂ := ops.foldl (evalVOpAlg A₂ (inputs.map φ.map)) (tape₁.map φ.map, ok₂)
    r₂.1 = r₁.1.map φ.map ∧ (r₁.2 = true → r₂.2 = true)
  | [], _, _, _, hOk => ⟨rfl, hOk⟩
  | op :: rest, tape₁, ok₁, ok₂, hOk => by
    have hStep := evalVOpAlg_hom_step φ inputs tape₁ ok₁ ok₂ hOk op
    dsimp only [List.foldl]
    have hNext := evalVProgAlg_hom_fold φ inputs rest
      (evalVOpAlg A₁ inputs (tape₁, ok₁) op).1
      (evalVOpAlg A₁ inputs (tape₁, ok₁) op).2
      (evalVOpAlg A₂ (inputs.map φ.map) (tape₁.map φ.map, ok₂) op).2
      hStep.2
    rw [← hStep.1] at hNext
    exact hNext

/-- **Universal Receiver Homomorphism Theorem (`evalVProgAlg_hom`):**
For any `ReceiverHom φ : A₁ → A₂`, evaluating any `VOp R` kernel commutes with `φ.map` on the
entire wire tape and preserves acceptance (`ok₁ = true → ok₂ = true`). -/
theorem evalVProgAlg_hom {R H₁ H₂ : Type}
    {A₁ : ReceiverAlg R H₁} {A₂ : ReceiverAlg R H₂}
    (φ : ReceiverHom A₁ A₂) (inputs : List H₁) (prog : List (VOp R)) :
    let r₁ := evalVProgAlg A₁ inputs prog
    let r₂ := evalVProgAlg A₂ (inputs.map φ.map) prog
    r₂.1 = r₁.1.map φ.map ∧ (r₁.2 = true → r₂.2 = true) :=
  evalVProgAlg_hom_fold φ inputs prog [] true true id

/-- Zero reflection is the extra law needed for verdict equality. A static
analysis can still use the weaker forward-only transport above. -/
theorem evalVProgAlg_hom_verdict {R H₁ H₂ : Type}
    {A₁ : ReceiverAlg R H₁} {A₂ : ReceiverAlg R H₂}
    (φ : ReceiverHom A₁ A₂) (exactZero : ∀ x, A₂.isZero (φ.map x) = A₁.isZero x)
    (inputs : List H₁) (ops : List (VOp R)) :
    (evalVProgAlg A₂ (inputs.map φ.map) ops).2 = (evalVProgAlg A₁ inputs ops).2 := by
  suffices h : ∀ (tape : List H₁) (ok : Bool),
      (ops.foldl (evalVOpAlg A₂ (inputs.map φ.map)) (tape.map φ.map, ok)).2 =
        (ops.foldl (evalVOpAlg A₁ inputs) (tape, ok)).2 from h [] true
  induction ops with
  | nil => intros; rfl
  | cons op ops ih =>
    intro tape ok
    have h := (evalVOpAlg_hom_step φ inputs tape ok ok id op).1
    have e : (evalVOpAlg A₂ (inputs.map φ.map) (tape.map φ.map, ok) op).2 =
        (evalVOpAlg A₁ inputs (tape, ok) op).2 := by
      cases op with
      | assertZero i => simp only [evalVOpAlg, algTapeGet_map, exactZero]
      | _ => rfl
    rw [List.foldl_cons, List.foldl_cons, show
      evalVOpAlg A₂ (inputs.map φ.map) (tape.map φ.map, ok) op =
      ((evalVOpAlg A₁ inputs (tape, ok) op).1.map φ.map,
       (evalVOpAlg A₁ inputs (tape, ok) op).2) from Prod.ext h e, ih]

/-! ## 3. Plain evaluation, array execution and stateful hiding -/

/-- Instance (i): Direct `CommRingModel R` receiver algebra. -/
@[expose] def plainReceiverAlg {R : Type} [DecidableEq R] (C : CommRingModel R) :
    ReceiverAlg R R where
  zero    := C.zero
  ofConst := fun c => c
  add     := C.add
  sub     := fun a b => C.add a (C.neg b)
  mul     := C.mul
  neg     := C.neg
  scale   := C.mul
  isZero  := fun x => decide (x = C.zero)

private theorem evalVOpAlg_plain_eq_step {R : Type} [DecidableEq R] (C : CommRingModel R)
    (inputs : List R) (st : List R × Bool) (op : VOp R) :
    evalVOpAlg (plainReceiverAlg C) inputs st op = evalVOp C inputs st op := by
  cases op <;> rfl

/-- Exact agreement between `evalVProgAlg (plainReceiverAlg C)` and `Aurora.Core.Syntax.evalVProg`. -/
theorem evalVProgAlg_plain_eq {R : Type} [DecidableEq R] (C : CommRingModel R)
    (inputs : List R) (prog : List (VOp R)) :
    evalVProgAlg (plainReceiverAlg C) inputs prog = evalVProg C inputs prog := by
  unfold evalVProgAlg evalVProg
  have hFun : evalVOpAlg (plainReceiverAlg C) inputs = evalVOp C inputs := by
    funext st op
    exact evalVOpAlg_plain_eq_step C inputs st op
  rw [hFun]

end Aurora.Target.Receiver

namespace Aurora.Exec

open Aurora.Core.Syntax Aurora.Target.Receiver

section
variable {R H : Type} (A : ReceiverAlg R H)

@[inline, expose] def readTape (xs : Array H) (i : Nat) : H := xs[i]?.getD A.zero

@[inline, expose] def evalVOpExec (ins : Array H) (state : Array H × Bool)
    (op : VOp R) : Array H × Bool :=
  let (xs, ok) := state
  let get := readTape A xs
  match op with
  | .loadConst c => (xs.push (A.ofConst c), ok)
  | .loadInput i => (xs.push (readTape A ins i), ok)
  | .addWires i j => (xs.push (A.add (get i) (get j)), ok)
  | .subWires i j => (xs.push (A.sub (get i) (get j)), ok)
  | .mulWires i j => (xs.push (A.mul (get i) (get j)), ok)
  | .negWire i => (xs.push (A.neg (get i)), ok)
  | .scaleWire k i => (xs.push (A.scale k (get i)), ok)
  | .assertZero i => (xs, ok && A.isZero (get i))

theorem readTape_eq (xs : Array H) (i : Nat) :
    readTape A xs i = algTapeGet A xs.toList i := by
  simp only [readTape, algTapeGet, Array.getElem?_toList]
  cases xs[i]? <;> rfl

theorem evalVOpExec_eq_spec (ins : Array H) (st : Array H × Bool) (op : VOp R) :
    Prod.map Array.toList id (evalVOpExec A ins st op) =
    evalVOpAlg A ins.toList (st.1.toList, st.2) op := by
  cases st
  cases op <;> simp only [evalVOpExec, evalVOpAlg, readTape_eq, Array.toList_push, Prod.map, id_eq]

@[expose] def evalVProgExec (inputs : List H) (ops : List (VOp R)) : Array H × Bool :=
  ops.foldl (evalVOpExec A inputs.toArray) (#[], true)

private theorem exec_fold (ins : Array H) (ops : List (VOp R)) (st : Array H × Bool) :
    Prod.map Array.toList id (ops.foldl (evalVOpExec A ins) st) =
      ops.foldl (evalVOpAlg A ins.toList) (st.1.toList, st.2) := by
  induction ops generalizing st with
  | nil => rfl
  | cons op ops ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    rw [← evalVOpExec_eq_spec A ins st op]
    rfl

theorem evalVProgExec_eq_spec (inputs : List H) (ops : List (VOp R)) :
    Prod.map Array.toList id (evalVProgExec A inputs ops) = evalVProgAlg A inputs ops := by
  simpa only [evalVProgExec, evalVProgAlg, List.toList_toArray, Array.toList_empty] using
    exec_fold A inputs.toArray ops (#[], true)

/-- The executable fold shares the indexed input array throughout. Convert
the final tape once for callers that return the whole list. -/
@[expose] def evalVProgAlgFast (inputs : List H) (ops : List (VOp R)) : List H × Bool :=
  Prod.map Array.toList id (evalVProgExec A inputs ops)

end

@[csimp] theorem evalVProgAlg_csimp : @evalVProgAlg = @evalVProgAlgFast := by
  funext R H A inputs ops
  exact (evalVProgExec_eq_spec A inputs ops).symm

@[expose] def evalVProgFast {R : Type} [DecidableEq R] (C : Aurora.Prelude.CommRingModel R)
    (inputs : List R) (ops : List (VOp R)) : List R × Bool :=
  evalVProgAlgFast (plainReceiverAlg C) inputs ops

@[csimp] theorem evalVProg_csimp : @evalVProg = @evalVProgFast := by
  funext R dec C inputs ops
  exact (@evalVProgAlg_plain_eq R dec C inputs ops).symm.trans
    (evalVProgExec_eq_spec (@plainReceiverAlg R dec C) inputs ops).symm

/-- Verdict-only callers can avoid allocating a list for the final tape. -/
theorem evalVProgExec_verdict {R : Type} [DecidableEq R] (C : Aurora.Prelude.CommRingModel R)
    (inputs : List R) (ops : List (VOp R)) :
    (evalVProgExec (plainReceiverAlg C) inputs ops).2 = (evalVProg C inputs ops).2 := by
  rw [evalVProg_csimp]
  rfl

end Aurora.Exec

namespace Aurora.Target.Receiver

open Aurora.Core Aurora.Core.Syntax Aurora.Proof.MBP Aurora.Proof.FoldCore Aurora.Choreo

/-- Combined two-stratum receiver state pairing outer shell state, inner wire tape, and verdict. -/
structure TwoStratumResult (H : Type) where
  shellOut : ShellState
  wireTape : List H
  vopsOk   : Bool
  accepted : Bool
  deriving DecidableEq, Repr

/-- Execute a `TwoStratumProg R` under shell primitives `(H256, sponge)` and receiver algebra `A`. -/
@[expose] def evalTwoStratum {R H : Type}
    (H256 : Hash256 → Hash256 → Hash256)
    (sponge : List UInt64 → Nat → UInt64)
    (A : ReceiverAlg R H)
    (initShell : ShellState)
    (inputs : List H)
    (prog : TwoStratumProg R) : TwoStratumResult H :=
  let sh := evalShellProg H256 sponge initShell prog.shell
  let (tape, vok) := evalVProgAlg A inputs prog.vops
  { shellOut := sh
    wireTape := tape
    vopsOk   := vok
    accepted := sh.ok && vok }

/-- **Two-Stratum Universal Receiver Homomorphism (`twoStratum_receive_hom`):**
One theorem for all receiver homomorphisms `φ : ReceiverHom A₁ A₂`: the outer shell state is
identical, every inner wire value commutes with `φ.map`, and acceptance is preserved across the
full two-stratum execution. -/
theorem twoStratum_receive_hom {R H₁ H₂ : Type}
    (H256 : Hash256 → Hash256 → Hash256)
    (sponge : List UInt64 → Nat → UInt64)
    {A₁ : ReceiverAlg R H₁} {A₂ : ReceiverAlg R H₂}
    (φ : ReceiverHom A₁ A₂)
    (initShell : ShellState) (inputs : List H₁) (prog : TwoStratumProg R) :
    let res₁ := evalTwoStratum H256 sponge A₁ initShell inputs prog
    let res₂ := evalTwoStratum H256 sponge A₂ initShell (inputs.map φ.map) prog
    res₂.shellOut = res₁.shellOut ∧
    res₂.wireTape = res₁.wireTape.map φ.map ∧
    (res₁.accepted = true → res₂.accepted = true) := by
  have hV := evalVProgAlg_hom φ inputs prog.vops
  dsimp only [evalTwoStratum]
  refine ⟨rfl, hV.1, ?_⟩
  intro hAcc
  simp only [Bool.and_eq_true] at hAcc ⊢
  exact ⟨hAcc.1, hV.2 hAcc.2⟩

/-! ### Monotone pad allocation and DAG cost accounting -/

/-- Each operation contributes once, including assertions and scaling. -/
structure OpCountVal where
  adds    : Nat
  muls    : Nat
  asserts : Nat
  deriving DecidableEq, Repr, Inhabited

@[expose] def countVOp {R : Type} (n : OpCountVal) : VOp R → OpCountVal
  | .loadConst _ | .loadInput _ => n
  | .addWires .. | .subWires .. | .negWire _ => { n with adds := n.adds + 1 }
  | .mulWires .. | .scaleWire .. => { n with muls := n.muls + 1 }
  | .assertZero _ => { n with asserts := n.asserts + 1 }

@[expose] def countVProgOps {R : Type} (ops : List (VOp R)) : OpCountVal :=
  ops.foldl countVOp ⟨0, 0, 0⟩

/-- Only multiplicative definitions introduce fresh pads. Linear combinations
retain references to the pads already issued, without claiming a new one. -/
structure VeilWire (R : Type) where
  hid : HidVal R
  isProduct : Bool
  deriving Repr, DecidableEq

structure VeilTapeState (R : Type) where
  tape : Array (VeilWire R) := #[]
  ok : Bool := true
  counts : OpCountVal := ⟨0, 0, 0⟩
  deriving Repr

/-- The multiplication counter is the allocation cursor. It belongs to the
whole run, never to a particular wire. Use a fresh pad stream for each run. -/
@[expose] def VeilTapeState.nextPad {R : Type} (s : VeilTapeState R) : Nat := s.counts.muls

/-- Read the actual slot from each newly blinded product on the output tape. -/
@[expose] def VeilWire.issued {R : Type} (x : VeilWire R) : Option Nat :=
  if x.isProduct then x.hid.padTerms.head?.map Prod.fst else none

@[expose] def VeilTapeState.allocated {R : Type} (s : VeilTapeState R) : List Nat :=
  s.tape.toList.filterMap VeilWire.issued

@[expose] def VeilTapeState.opened {R : Type} (C : CommRingModel R) (pads : Nat → R)
    (s : VeilTapeState R) : List R × Bool :=
  (s.tape.toList.map (fun w => w.hid.eval C pads), s.ok)

section
variable {R : Type} (C : CommRingModel R) (pads : Nat → R)

private def veilMulWire (slot : Nat) (x y : R) : VeilWire R :=
  ⟨⟨C.add (C.mul x y) (C.neg (pads slot)), [(slot, C.one)]⟩, true⟩

private theorem veilMulWire_eval (slot : Nat) (x y : R) :
    (veilMulWire C pads slot x y).hid.eval C pads = C.mul x y := by
  simp only [veilMulWire, HidVal.eval, evalPadTerms]
  rw [C.one_mul, C.add_zero, C.add_assoc, C.add_left_neg, C.add_zero]

/-- Merge affine supports by slot, combining adjacent equal coefficients.
Generated supports are sorted from the empty and singleton base cases.
Without this step repeated self-additions double the symbolic list. -/
private def collectPad (x : Nat × R) : List (Nat × R) → List (Nat × R)
  | [] => [x]
  | y :: ys => if x.1 = y.1 then (x.1, C.add x.2 y.2) :: ys else x :: y :: ys

private def veilAdd (x y : HidVal R) : HidVal R :=
  ⟨C.add x.constPart y.constPart,
    (x.padTerms.merge y.padTerms (fun a b => decide (a.1 ≤ b.1))).foldr (collectPad C) []⟩

private theorem collectPad_eval (xs : List (Nat × R)) :
    evalPadTerms C pads (xs.foldr (collectPad C) []) = evalPadTerms C pads xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons, evalPadTerms, ← ih]
    cases xs.foldr (collectPad C) [] with
    | nil => rfl
    | cons y ys =>
      simp only [collectPad]
      split
      · rename_i h
        simp only [evalPadTerms, h, C.right_distrib, C.add_assoc]
      · rfl

private theorem perm_terms {xs ys : List (Nat × R)} (h : xs.Perm ys) :
    evalPadTerms C pads xs = evalPadTerms C pads ys := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [evalPadTerms, ih]
  | swap a b _ =>
    simp only [evalPadTerms, ← C.add_assoc]
    rw [C.add_comm (C.mul b.2 _) (C.mul a.2 _)]
  | trans _ _ ih jh => exact ih.trans jh

private theorem veilAdd_eval (x y : HidVal R) :
    (veilAdd C x y).eval C pads = C.add (x.eval C pads) (y.eval C pads) := by
  rw [← HidVal.eval_add]
  simp only [veilAdd, HidVal.eval, HidVal.add, collectPad_eval,
    perm_terms C pads (List.merge_perm_append _)]

private def veilInput (x : R) : VeilWire R := ⟨HidVal.ofConst x, false⟩

variable [DecidableEq R]

/-- A single instruction gets the current cursor. Keeping this algebra private
prevents a caller from folding an entire program with one fixed slot. -/
private def veilStepAlg (slot : Nat) : ReceiverAlg R (VeilWire R) where
  zero := veilInput C.zero
  ofConst := veilInput
  add x y := ⟨veilAdd C x.hid y.hid, false⟩
  sub x y := ⟨veilAdd C x.hid (HidVal.neg C y.hid), false⟩
  neg x := ⟨HidVal.neg C x.hid, false⟩
  mul x y := veilMulWire C pads slot (x.hid.eval C pads) (y.hid.eval C pads)
  scale k x := veilMulWire C pads slot k (x.hid.eval C pads)
  isZero x := decide (x.hid.eval C pads = C.zero)

private def veilToPlainHom (slot : Nat) :
    ReceiverHom (veilStepAlg C pads slot) (plainReceiverAlg C) where
  map w := w.hid.eval C pads
  map_zero := HidVal.eval_ofConst C pads _
  map_ofConst x := HidVal.eval_ofConst C pads x
  map_add x y := veilAdd_eval C pads x.hid y.hid
  map_sub x y := by
    dsimp only [veilStepAlg, plainReceiverAlg]
    rw [veilAdd_eval, HidVal.eval_neg]
  map_neg x := HidVal.eval_neg C pads x.hid
  map_mul _ _ := veilMulWire_eval C pads slot _ _
  map_scale _ _ := veilMulWire_eval C pads slot _ _
  map_isZero _ h := h

private def veilStep (ins : Array (VeilWire R)) (s : VeilTapeState R) (op : VOp R) :
    VeilTapeState R :=
  let (tape, ok) := Aurora.Exec.evalVOpExec (veilStepAlg C pads s.nextPad) ins (s.tape, s.ok) op
  ⟨tape, ok, countVOp s.counts op⟩

/-- The shared array interpreter reads each operand by its SSA index. No
input may inject a reference into the run's private pad namespace. -/
def evalVProgVeil (inputs : List R) (ops : List (VOp R)) : VeilTapeState R :=
  ops.foldl (veilStep C pads (inputs.map veilInput).toArray) {}

private theorem veilStep_refines (inputs : List R) (s : VeilTapeState R) (op : VOp R) :
    (veilStep C pads (inputs.map veilInput).toArray s op).opened C pads =
      evalVOp C inputs (s.opened C pads) op := by
  let φ := veilToPlainHom C pads s.nextPad
  have step := (evalVOpAlg_hom_step φ (inputs.map veilInput) s.tape.toList s.ok s.ok id op).1
  have verdict : (evalVOpAlg (plainReceiverAlg C) ((inputs.map veilInput).map φ.map)
      (s.tape.toList.map φ.map, s.ok) op).2 =
      (evalVOpAlg (veilStepAlg C pads s.nextPad) (inputs.map veilInput)
        (s.tape.toList, s.ok) op).2 := by
    cases op with
    | assertZero i => simp only [evalVOpAlg, algTapeGet_map]; rfl
    | _ => rfl
  have rd : (inputs.map veilInput).map φ.map = inputs := by
    rw [List.map_map, show φ.map ∘ veilInput = id from
      funext fun x => HidVal.eval_ofConst C pads x, List.map_id]
  rw [rd, evalVOpAlg_plain_eq_step] at step verdict
  have h := Aurora.Exec.evalVOpExec_eq_spec (veilStepAlg C pads s.nextPad)
    (inputs.map veilInput).toArray (s.tape, s.ok) op
  rw [List.toList_toArray] at h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext ((congrArg (List.map φ.map) h₁).trans step.symm) (h₂.trans verdict.symm)

private theorem veilStep_slots (inputs : List R) (s : VeilTapeState R) (op : VOp R)
    (h : s.allocated = List.range s.nextPad) :
    let t := veilStep C pads (inputs.map veilInput).toArray s op
    t.allocated = List.range t.nextPad := by
  have inp (i : Nat) :
      (Aurora.Exec.readTape (veilStepAlg C pads s.nextPad)
        (inputs.map veilInput).toArray i).issued = none := by
    rw [Aurora.Exec.readTape_eq, List.toList_toArray, algTapeGet, List.getElem?_map]
    cases inputs[i]? <;> rfl
  unfold VeilTapeState.allocated VeilTapeState.nextPad at h
  unfold VeilTapeState.nextPad at inp
  cases op <;> simp only [veilStep, VeilTapeState.allocated, VeilTapeState.nextPad,
    Aurora.Exec.evalVOpExec, Array.toList_push, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil, h, countVOp]
  all_goals first
    | rfl
    | exact List.append_nil _
    | rw [List.range_succ]; rfl
    | rw [inp]; exact List.append_nil _

private theorem veil_fold (inputs : List R) (ops : List (VOp R)) (s : VeilTapeState R)
    (h : s.allocated = List.range s.nextPad) :
    let t := ops.foldl (veilStep C pads (inputs.map veilInput).toArray) s
    t.allocated = List.range t.nextPad ∧ t.counts = ops.foldl countVOp s.counts ∧
      t.opened C pads = ops.foldl (evalVOp C inputs) (s.opened C pads) := by
  induction ops generalizing s with
  | nil => exact ⟨h, rfl, rfl⟩
  | cons op ops ih =>
    have h' := ih _ (veilStep_slots C pads inputs s op h)
    dsimp only [List.foldl] at h' ⊢
    rw [veilStep_refines] at h'
    exact h'

/-- Issued slots are recovered from the actual masked values. They form the
initial segment of the private pad stream in order. The projection preserves
the full tape and verdict, including failing assertions. Fresh indices do not
imply randomness of the pad supplier. -/
theorem evalVProgVeil_fresh_pads_and_refine (inputs : List R) (ops : List (VOp R)) :
    let st := evalVProgVeil C pads inputs ops
    st.allocated = List.range st.nextPad ∧ st.allocated.Nodup ∧
    (∀ i ∈ st.allocated, i < st.nextPad) ∧
    st.nextPad = (countVProgOps ops).muls ∧ st.counts = countVProgOps ops ∧
    st.opened C pads = evalVProg C inputs ops := by
  obtain ⟨slots, counts, result⟩ := veil_fold C pads inputs ops {} rfl
  refine ⟨slots, ?_, ?_, congrArg OpCountVal.muls counts, counts, result⟩
  · rw [evalVProgVeil, slots]
    exact List.nodup_range
  · intro i hi
    rw [evalVProgVeil, slots] at hi
    exact List.mem_range.mp hi

end

@[expose] def veilSquares (n : Nat) : List (VOp UInt64) :=
  [.loadInput 0] ++ (List.range n).map fun i => .mulWires i i

/-- Thirty-two SSA multiplications at a fanout of two use just thirty-two
slots. Their count does not depend on the witness or on the pad values. -/
theorem veil_square32_slots (x : UInt64) (pads : Nat → UInt64) :
    (evalVProgVeil u64RingModel pads [x] (veilSquares 32)).allocated = List.range 32 := by
  have f := evalVProgVeil_fresh_pads_and_refine u64RingModel pads [x] (veilSquares 32)
  rw [f.1, f.2.2.2.1]
  rfl

/-- Independent products, a shared chain, a scale and a failing assertion. -/
def veilFreshPadChecks : Bool :=
  let pair := evalVProgVeil u64RingModel UInt64.ofNat [2,3,5,7]
    [.loadInput 0, .loadInput 1, .loadInput 2, .loadInput 3, .mulWires 0 1, .mulWires 2 3]
  let chain := veilSquares 32 ++
    [.scaleWire 1 32, .assertZero 33]
  let sq := evalVProgVeil u64RingModel UInt64.ofNat [1] chain
  let dbl := evalVProgVeil u64RingModel UInt64.ofNat [2]
    ([.loadInput 0, .mulWires 0 0] ++ (List.range 32).map fun i => .addWires (i+1) (i+1))
  (dbl.tape[33]?.map fun w => w.hid.padTerms.length) == some 1 &&
    pair.allocated == [0,1] && sq.nextPad == 33 && sq.counts.asserts == 1 && !sq.ok &&
    sq.allocated == List.range 33

theorem veil_independent_products :
    (evalVProgVeil u64RingModel UInt64.ofNat [2,3,5,7]
      [.loadInput 0, .loadInput 1, .loadInput 2, .loadInput 3, .mulWires 0 1, .mulWires 2 3]).allocated =
      [0, 1] := by decide +kernel

/-- Two disjoint products never share a mask even at equal operand depths.
This identifies both constant components and the entire affine support. -/
theorem veil_pair_masks {R : Type} [DecidableEq R] (C : CommRingModel R)
    (pads : Nat → R) (a b c d : R) :
    let s := evalVProgVeil C pads [a,b,c,d]
      [.loadInput 0, .loadInput 1, .loadInput 2, .loadInput 3, .mulWires 0 1, .mulWires 2 3]
    s.tape[4]? = some ⟨⟨C.add (C.mul a b) (C.neg (pads 0)), [(0,C.one)]⟩, true⟩ ∧
    s.tape[5]? = some ⟨⟨C.add (C.mul c d) (C.neg (pads 1)), [(1,C.one)]⟩, true⟩ := by
  let openConst := fun v => (HidVal.ofConst v).eval C pads
  have h (v : R) : v = openConst v := (HidVal.eval_ofConst C pads v).symm
  constructor
  · exact congrArg (fun xy : R × R => some (veilMulWire C pads 0 xy.1 xy.2))
      (show (openConst a, openConst b) = (a, b) from Prod.ext (h a).symm (h b).symm)
  · exact congrArg (fun xy : R × R => some (veilMulWire C pads 1 xy.1 xy.2))
      (show (openConst c, openConst d) = (c, d) from Prod.ext (h c).symm (h d).symm)

/-! ## 4. Crypto-Agile Backend Envelope, `SlbcCheckC` Bypass, & Lattice Soundness Guard -/

-- Re-exported from Aurora.Target.Envelope.

end Aurora.Target.Receiver

end
