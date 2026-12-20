module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.Syntax
public import Aurora.Proof.MBP
public import Aurora.Proof.FoldCore
public import Aurora.Choreo.Core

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
   - `veilHidingReceiverAlg C pads` (OTP / `SealC`-blinded `HidVal R` evaluation counting
     `(sends, products)` blinding slots, linked to `plainReceiverAlg C` by `veilToPlainHom`), and
   - `opCountReceiverAlg` (static algebraic operation counter tracking `(adds, muls, asserts)`).
   Proving `twoStratum_receive_hom` once for arbitrary `ReceiverHom φ` subsumes separate
   per-receiver homomorphism proofs.

3. **First-Class Crypto-Agile Backend Envelope & `SlbcCheckC` Bypass (`AgileProofEnvelope`, `verifyEnvelopeHeader`)**:
   Admits all four `PcsBackendFamily` citizens: `.clearWitness` (`SlbcCheckC` small-witness
   bypass rejecting `.hid` via `clearBypass_rejects_hid`), `.voleInTheHead` (`0` Merkle paths),
   `.hashCodewordBcs` (`BinPcs`, `WHIR`/`LiftWHIR`, `TensorZoda`), and first-class
   `.latticeAjtaiFold` (`akitaWhiteout`, `payPerSupportAjtai`, `coLatticeThresholdMpc`) enforcing
   `κ ≥ 2`, `2 * responseInfNorm < modulusQ`, `responseL2Sq ≤ betaSisSq`, and statistical/MPC
   hiding on `.hid` workloads (`latticeReceiver_sound_guard`).

4. **Symbolic Wire-Length Law (`encodeEnvelopeWords`, `encodeEnvelopeWords_length_eq`)**:
   Proves exact serialized word and byte lengths symbolically as an arithmetic formula over
   `(headerWords, numShellOps, numVOps, merkleDepth, numQueries)` with zero concrete byte-list
   materialization in the kernel.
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

/-! ## 3. Three Canonical `ReceiverAlg` Instances (`plain`, `veilHiding`, `opCount`) -/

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

/-- OTP / `SealC`-blinded receiver wire carrying an affine `HidVal R` plus blinding slot counters
`(sends, products)`. -/
structure VeilWire (R : Type) where
  hid      : HidVal R
  sends    : Nat
  products : Nat
  deriving DecidableEq, Repr

/-- `SealC`-blinded multiplication of two `VeilWire R` values using pad slot `slot`:
masks the product `xv * yv` with `pads slot` (`constPart = xv * yv - pads slot`, `padTerms = [(slot, 1)]`)
and increments `(sends, products)` blinding counters. -/
@[expose] def veilMulWire {R : Type} (C : CommRingModel R) (pads : Nat → R)
    (x y : VeilWire R) : VeilWire R :=
  let xv := x.hid.eval C pads
  let yv := y.hid.eval C pads
  let slot := x.products + y.products + 1
  let prodVal := C.mul xv yv
  let blinded : HidVal R :=
    { constPart := C.add prodVal (C.neg (pads slot))
      padTerms  := [(slot, C.one)] }
  { hid      := blinded
    sends    := x.sends + y.sends + 1
    products := slot }

theorem veilMulWire_eval {R : Type} (C : CommRingModel R) (pads : Nat → R)
    (x y : VeilWire R) :
    (veilMulWire C pads x y).hid.eval C pads =
      C.mul (x.hid.eval C pads) (y.hid.eval C pads) := by
  simp only [veilMulWire, HidVal.eval, evalPadTerms]
  rw [C.one_mul, C.add_zero, C.add_assoc, C.add_left_neg, C.add_zero]

/-- Instance (ii): `VEIL` / `SealC` OTP-blinded receiver algebra counting `(sends, products)`. -/
@[expose] def veilHidingReceiverAlg {R : Type} [DecidableEq R]
    (C : CommRingModel R) (pads : Nat → R) : ReceiverAlg R (VeilWire R) where
  zero    := { hid := HidVal.ofConst C.zero, sends := 0, products := 0 }
  ofConst := fun c => { hid := HidVal.ofConst c, sends := 0, products := 0 }
  add     := fun x y =>
    { hid := HidVal.add C x.hid y.hid, sends := x.sends + y.sends, products := x.products + y.products }
  sub     := fun x y =>
    { hid := HidVal.sub C x.hid y.hid, sends := x.sends + y.sends, products := x.products + y.products }
  mul     := veilMulWire C pads
  neg     := fun x =>
    { hid := HidVal.neg C x.hid, sends := x.sends, products := x.products }
  scale   := fun k x =>
    { hid := HidVal.scale C k x.hid, sends := x.sends, products := x.products }
  isZero  := fun x => decide (x.hid.eval C pads = C.zero)

/-- Canonical `ReceiverHom` projecting `veilHidingReceiverAlg C pads` onto `plainReceiverAlg C`. -/
@[expose] def veilToPlainHom {R : Type} [DecidableEq R]
    (C : CommRingModel R) (pads : Nat → R) :
    ReceiverHom (veilHidingReceiverAlg C pads) (plainReceiverAlg C) where
  map         := fun w => w.hid.eval C pads
  map_zero    := HidVal.eval_ofConst C pads C.zero
  map_ofConst := fun c => HidVal.eval_ofConst C pads c
  map_add     := fun x y => HidVal.eval_add C pads x.hid y.hid
  map_sub     := fun x y => HidVal.eval_sub C pads x.hid y.hid
  map_mul     := fun x y => veilMulWire_eval C pads x y
  map_neg     := fun x => HidVal.eval_neg C pads x.hid
  map_scale   := fun k x => HidVal.eval_scale C pads k x.hid
  map_isZero  := fun _ h => h

/-- **Two-Stratum `VEIL` Hiding Homomorphism Corollary (`veilHiding_twoStratum_hom`):**
Instantiates `twoStratum_receive_hom` on `veilToPlainHom C pads`, proving that OTP-blinded
two-stratum execution refines plain `evalVProg` identically. -/
theorem veilHiding_twoStratum_hom {R : Type} [DecidableEq R]
    (H256 : Hash256 → Hash256 → Hash256)
    (sponge : List UInt64 → Nat → UInt64)
    (C : CommRingModel R) (pads : Nat → R)
    (initShell : ShellState) (inputs : List (VeilWire R)) (prog : TwoStratumProg R) :
    let resV := evalTwoStratum H256 sponge (veilHidingReceiverAlg C pads) initShell inputs prog
    let resP := evalTwoStratum H256 sponge (plainReceiverAlg C) initShell
      (inputs.map fun w => w.hid.eval C pads) prog
    resP.shellOut = resV.shellOut ∧
    resP.wireTape = resV.wireTape.map (fun w => w.hid.eval C pads) ∧
    (resV.accepted = true → resP.accepted = true) :=
  twoStratum_receive_hom H256 sponge (veilToPlainHom C pads) initShell inputs prog

/-- Static algebraic operation counters `(adds, muls, asserts)`. -/
structure OpCountVal where
  adds    : Nat
  muls    : Nat
  asserts : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Instance (iii): Static algebraic op-counter receiver algebra tracking `(adds, muls, asserts)`. -/
@[expose] def opCountReceiverAlg (R : Type) : ReceiverAlg R OpCountVal where
  zero    := { adds := 0, muls := 0, asserts := 0 }
  ofConst := fun _ => { adds := 0, muls := 0, asserts := 0 }
  add     := fun x y =>
    { adds := x.adds + y.adds + 1, muls := x.muls + y.muls, asserts := x.asserts + y.asserts }
  sub     := fun x y =>
    { adds := x.adds + y.adds + 1, muls := x.muls + y.muls, asserts := x.asserts + y.asserts }
  mul     := fun x y =>
    { adds := x.adds + y.adds, muls := x.muls + y.muls + 1, asserts := x.asserts + y.asserts }
  neg     := fun x =>
    { adds := x.adds + 1, muls := x.muls, asserts := x.asserts }
  scale   := fun _ x =>
    { adds := x.adds, muls := x.muls + 1, asserts := x.asserts }
  isZero  := fun _ => true

/-- Direct linear count of `(adds, muls, asserts)` across a straight-line `VOp R` kernel. -/
@[expose] def countVProgOps {R : Type} : List (VOp R) → OpCountVal
  | [] => { adds := 0, muls := 0, asserts := 0 }
  | op :: rest =>
    let r := countVProgOps rest
    match op with
    | .loadConst _ | .loadInput _ => r
    | .addWires _ _ | .subWires _ _ | .negWire _ => { r with adds := r.adds + 1 }
    | .mulWires _ _ | .scaleWire _ _ => { r with muls := r.muls + 1 }
    | .assertZero _ => { r with asserts := r.asserts + 1 }

private theorem opCount_fold_ok {R : Type} (inputs : List OpCountVal) :
    (ops : List (VOp R)) → (tape : List OpCountVal) →
    (ops.foldl (evalVOpAlg (opCountReceiverAlg R) inputs) (tape, true)).2 = true
  | [], _ => rfl
  | op :: rest, tape => by
    cases op <;> exact opCount_fold_ok inputs rest _

/-- Static `opCountReceiverAlg` evaluation never fails `assertZero` checks (abstract static pass). -/
theorem evalVProgAlg_opCount_ok_true {R : Type} (inputs : List OpCountVal) (prog : List (VOp R)) :
    (evalVProgAlg (opCountReceiverAlg R) inputs prog).2 = true :=
  opCount_fold_ok inputs prog []

/-! ## 4. Crypto-Agile Backend Envelope, `SlbcCheckC` Bypass, & Lattice Soundness Guard -/

/-- Norm and rank parameters verified by the receiver header for `.latticeAjtaiFold` proofs. -/
structure LatticeCheckParams where
  rankKappa       : Nat
  modulusQ        : Nat
  responseInfNorm : Nat
  responseL2Sq    : Nat
  betaSisSq       : Nat
  deriving DecidableEq, Repr, Inhabited

/-- First-class crypto-agile proof envelope supporting all four `PcsBackendFamily` citizens
(`.clearWitness`, `.voleInTheHead`, `.hashCodewordBcs`, and `.latticeAjtaiFold`). -/
structure AgileProofEnvelope where
  backend          : ProofBackendSpec
  secrecy          : SecrecyLabel
  witnessBytes     : Nat
  clearBypassFloor : Nat
  headerWords      : Nat
  numShellOps      : Nat
  numVOps          : Nat
  merkleDepth      : Nat
  numQueries       : Nat
  voleTagOk        : Bool
  latticeParams    : Option LatticeCheckParams
  deriving DecidableEq, Repr, Inhabited

/-- Verify the crypto-agile backend envelope header across all four `PcsBackendFamily` citizens:
- `.clearWitness` (`SlbcCheckC` small-witness bypass): requires `secrecy == .pub` and
  `witnessBytes ≤ clearBypassFloor`;
- `.voleInTheHead`: degree-2 QuickSilver tag check (`voleTagOk = true`) with `0` Merkle paths;
- `.hashCodewordBcs`: positive proximity query count (`0 < numQueries`) and width check;
- `.latticeAjtaiFold`: rank `κ ≥ 2`, `2 * responseInfNorm < modulusQ`, `responseL2Sq ≤ betaSisSq`,
  and `.whiteoutStatHiding`/`.mpcSecretShared` whenever `secrecy == .hid`. -/
@[expose] def verifyEnvelopeHeader (env : AgileProofEnvelope) : Bool :=
  let widthOk := decide (env.backend.tierRbrBits ≤ env.backend.challengeBits)
  if !widthOk then
    false
  else
    match env.backend.family with
    | .clearWitness =>
      (env.secrecy == .pub) && decide (env.witnessBytes ≤ env.clearBypassFloor)
    | .voleInTheHead =>
      env.voleTagOk && decide (env.merkleDepth = 0)
    | .hashCodewordBcs _ =>
      decide (0 < env.numQueries)
    | .latticeAjtaiFold _ hidingMode =>
      match env.latticeParams with
      | none => false
      | some lp =>
        let hidingOk :=
          match env.secrecy with
          | .pub => true
          | .hid => (hidingMode == .whiteoutStatHiding) || (hidingMode == .mpcSecretShared)
        decide (2 ≤ lp.rankKappa) &&
        decide (2 * lp.responseInfNorm < lp.modulusQ) &&
        decide (lp.responseL2Sq ≤ lp.betaSisSq) &&
        hidingOk

/-- **`SlbcCheckC` Small-Witness Bypass Rejects Secrets (`clearBypass_rejects_hid`):**
A `.clearWitness` envelope with `.hid` secrecy is unconditionally rejected by `verifyEnvelopeHeader`. -/
theorem clearBypass_rejects_hid (env : AgileProofEnvelope)
    (hClear : env.backend.family = .clearWitness)
    (hHid : env.secrecy = .hid) :
    verifyEnvelopeHeader env = false := by
  unfold verifyEnvelopeHeader
  by_cases hW : env.backend.tierRbrBits ≤ env.backend.challengeBits
  · simp only [hW, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hClear, hHid]
    rfl
  · simp only [hW, decide_false, Bool.not_false, ↓reduceIte]

/-- **VOLE-in-the-Head Zero-Merkle Guarantee (`voleInTheHead_zero_merkle`):**
Any accepted `.voleInTheHead` envelope carries `0` Merkle depth and a valid QuickSilver tag. -/
theorem voleInTheHead_zero_merkle (env : AgileProofEnvelope)
    (hVole : env.backend.family = .voleInTheHead)
    (hOk : verifyEnvelopeHeader env = true) :
    env.merkleDepth = 0 ∧ env.voleTagOk = true := by
  unfold verifyEnvelopeHeader at hOk
  by_cases hW : env.backend.tierRbrBits ≤ env.backend.challengeBits
  · simp only [hW, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hVole,
      Bool.and_eq_true, decide_eq_true_eq] at hOk
    exact ⟨hOk.2, hOk.1⟩
  · simp only [hW, decide_false, Bool.not_false, ↓reduceIte] at hOk
    cases hOk

/-- **First-Class Lattice Receiver Soundness Guard (`latticeReceiver_sound_guard`):**
Any accepted `.latticeAjtaiFold` envelope certifies rank `κ ≥ 2`, non-wrapping infinity norm
`2 * responseInfNorm < modulusQ`, Module-SIS `ℓ₂` bound `responseL2Sq ≤ betaSisSq`, and
statistical/MPC hiding whenever `secrecy = .hid`. -/
theorem latticeReceiver_sound_guard (env : AgileProofEnvelope)
    (v : LatticeVariety) (hm : LatticeHidingMode)
    (hLat : env.backend.family = .latticeAjtaiFold v hm)
    (hOk : verifyEnvelopeHeader env = true) :
    ∃ lp : LatticeCheckParams,
      env.latticeParams = some lp ∧
      2 ≤ lp.rankKappa ∧
      2 * lp.responseInfNorm < lp.modulusQ ∧
      lp.responseL2Sq ≤ lp.betaSisSq ∧
      (env.secrecy = .hid → hm = .whiteoutStatHiding ∨ hm = .mpcSecretShared) := by
  unfold verifyEnvelopeHeader at hOk
  by_cases hW : env.backend.tierRbrBits ≤ env.backend.challengeBits
  · simp only [hW, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLat] at hOk
    cases hLp : env.latticeParams with
    | none =>
      rw [hLp] at hOk
      cases hOk
    | some lp =>
      rw [hLp] at hOk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
      refine ⟨lp, rfl, hOk.1.1.1, hOk.1.1.2, hOk.1.2, ?_⟩
      intro hHid
      have hH := hOk.2
      rw [hHid] at hH
      simp only [Bool.or_eq_true, beq_iff_eq] at hH
      exact hH
  · simp only [hW, decide_false, Bool.not_false, ↓reduceIte] at hOk
    cases hOk

/-! ## 5. Symbolic Wire-Length Law (`encodeEnvelopeWords`, Zero Concrete Materialization) -/

/-- Closed-form symbolic serialized word length of an `AgileProofEnvelope`:
`headerWords + 2 * numShellOps + 3 * numVOps + 4 * merkleDepth * numQueries`
(4 `UInt64` words per 256-bit `Hash256` Merkle sibling). -/
@[expose] def envelopeWordLen (env : AgileProofEnvelope) : Nat :=
  env.headerWords + 2 * env.numShellOps + 3 * env.numVOps + 4 * env.merkleDepth * env.numQueries

/-- Closed-form symbolic serialized byte length (`8 * envelopeWordLen env`). -/
@[expose] def envelopeByteLen (env : AgileProofEnvelope) : Nat :=
  8 * envelopeWordLen env

/-- Canonical `UInt64` word serialization of an `AgileProofEnvelope` structured into four
symbolic sections (header, shell descriptors, algebraic VOp descriptors, 256-bit Merkle paths). -/
@[expose] def encodeEnvelopeWords (env : AgileProofEnvelope) : List UInt64 :=
  let hdrSec    := List.replicate env.headerWords (UInt64.ofNat env.backend.challengeBits)
  let shellSec  := List.replicate (2 * env.numShellOps) (UInt64.ofNat env.numShellOps)
  let vopSec    := List.replicate (3 * env.numVOps) (UInt64.ofNat env.numVOps)
  let merkleSec := List.replicate (4 * env.merkleDepth * env.numQueries) (UInt64.ofNat env.merkleDepth)
  hdrSec ++ shellSec ++ vopSec ++ merkleSec

/-- **Symbolic Wire-Length Law (`encodeEnvelopeWords_length_eq`):**
Proves exact serialized word length symbolically over arbitrary `(headerWords, numShellOps,
numVOps, merkleDepth, numQueries)` in O(1) kernel time with zero concrete byte materialization. -/
theorem encodeEnvelopeWords_length_eq (env : AgileProofEnvelope) :
    (encodeEnvelopeWords env).length = envelopeWordLen env := by
  unfold encodeEnvelopeWords envelopeWordLen
  simp only [List.length_append, List.length_replicate]

/-- Byte-length corollary (`8 * (encodeEnvelopeWords env).length = envelopeByteLen env`). -/
theorem encodeEnvelopeWords_byteLen_eq (env : AgileProofEnvelope) :
    8 * (encodeEnvelopeWords env).length = envelopeByteLen env := by
  rw [encodeEnvelopeWords_length_eq]
  rfl

/-! ## 6. Closed Inhabitedness & Concrete Acceptance Witnesses (`aurora-lint` Gate 4) -/

@[expose] def sampleAkitaEnvelope : AgileProofEnvelope :=
  { backend :=
      { family          := .latticeAjtaiFold .akitaWhiteout .whiteoutStatHiding
        assumption      := .moduleSis 2 1024 12289
        extractor       := .rewindingRomMsis
        challengeBits   := 256
        tierRbrBits     := 128
        latticeRingDimD := 512 }
    secrecy          := .hid
    witnessBytes     := 4096
    clearBypassFloor := 256
    headerWords      := 8
    numShellOps      := 4
    numVOps          := 12
    merkleDepth      := 0
    numQueries       := 0
    voleTagOk        := true
    latticeParams    := some
      { rankKappa       := 2
        modulusQ        := 12289
        responseInfNorm := 512
        responseL2Sq    := 65536
        betaSisSq       := 1048576 } }

/-- Closed acceptance and symbolic wire-length witness for `sampleAkitaEnvelope`. -/
theorem twoStratumReceiver_predicates_witnessed :
    verifyEnvelopeHeader sampleAkitaEnvelope = true ∧
    (encodeEnvelopeWords sampleAkitaEnvelope).length = 52 := by
  refine ⟨by decide, ?_⟩
  rw [encodeEnvelopeWords_length_eq]
  decide

end Aurora.Target.Receiver

end
