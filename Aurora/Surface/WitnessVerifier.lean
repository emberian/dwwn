module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Surface.VerifierCompile

/-!
# Verifying relations with committed auxiliary words

A hidden Φ parameter is a prover input. Its only permitted entry into the
computation is the payload of a hidden commitment. The source reads that
value through a committed cell. Projection shares its input wire wherever
the cell is read. A public parameter remains fixed when choosing a witness.

The emitted program checks a relation on the *opened* words, modulo 2^64.
Running it requires the witness. The transcript and blinding tape belong
to the source execution and are outside the verdict of this verifier.
-/

public section
namespace Aurora.Surface.Core

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Target.Receiver

variable {Φ : List (Ty stdAlgSig × SecrecyLabel)}

/-- Split a typed assignment into the public statement and auxiliary words.
Each list keeps declaration order even when the labels are interleaved. -/
@[expose] def splitWitnessInputs {Φ : List (Ty stdAlgSig × SecrecyLabel)} :
    PhiEnv Φ → List UInt64 × List UInt64
  | .nil => ([], [])
  | .cons (ty := a) (sec := s) v tail =>
    let (xs, ws) := splitWitnessInputs tail
    match s with
    | .pub => (wordInputValue a v :: xs, ws)
    | .hid => (xs, wordInputValue a v :: ws)

/-- Consume the two lists exactly. Reject extra words, missing words, and
non-word parameters before the zero-fallback verifier evaluator runs. -/
@[expose] def decodeWitnessEnv : (Γ : List (Ty stdAlgSig × SecrecyLabel)) →
    List UInt64 → List UInt64 → Option (PhiEnv Γ)
  | [], [], [] => some .nil
  | (.word 64, .pub) :: Γ, x :: xs, ws =>
    (decodeWitnessEnv Γ xs ws).map (PhiEnv.cons (ty := .word 64) (sec := .pub) x.toBitVec)
  | (.word 64, .hid) :: Γ, xs, w :: ws =>
    (decodeWitnessEnv Γ xs ws).map (PhiEnv.cons (ty := .word 64) (sec := .hid) w.toBitVec)
  | _, _, _ => none

private theorem input_ty {a : Ty stdAlgSig} {s} (h : isWordInput (a, s) = true) :
    a = .word 64 := by
  cases a <;> simp [isWordInput] at h ⊢
  exact h

private theorem map_word_cons_iff {s : SecrecyLabel}
    (tail : Option (PhiEnv Φ)) (x : UInt64) (v : BitVec 64) (φ : PhiEnv Φ) :
    tail.map (PhiEnv.cons (ty := .word 64) (sec := s) x.toBitVec) =
        some (.cons v φ) ↔ UInt64.ofBitVec v = x ∧ tail = some φ := by
  constructor
  · intro h
    obtain ⟨ψ, ha, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact ⟨rfl, ha⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem decodeWitnessEnv_iff (hΦ : Φ.all isWordInput = true)
    (φ : PhiEnv Φ) (xs ws : List UInt64) :
    decodeWitnessEnv Φ xs ws = some φ ↔ splitWitnessInputs φ = (xs, ws) := by
  induction φ generalizing xs ws with
  | nil => cases xs <;> cases ws <;> simp [decodeWitnessEnv, splitWitnessInputs]
  | @cons ty s Γ v tail ih =>
    obtain ⟨h, rest⟩ := Bool.and_eq_true _ _ |>.mp hΦ
    obtain rfl := input_ty h
    cases s with
    | pub =>
      cases xs with
      | nil => simp [decodeWitnessEnv, splitWitnessInputs]
      | cons x xs =>
        refine (map_word_cons_iff (s := .pub) (decodeWitnessEnv Γ xs ws) x v tail).trans ?_
        rw [ih rest, Prod.ext_iff]
        simp [splitWitnessInputs, wordInputValue, and_assoc]
    | hid =>
      cases ws with
      | nil => simp [decodeWitnessEnv, splitWitnessInputs]
      | cons w ws =>
        refine (map_word_cons_iff (s := .hid) (decodeWitnessEnv Γ xs ws) w v tail).trans ?_
        rw [ih rest, Prod.ext_iff]
        simp [splitWitnessInputs, wordInputValue, and_left_comm]

/-- Track one auxiliary Φ index through binders. Hidden input occurrences
must lie in a hidden commitment. A need binding may reuse a previously
committed Δ value. Hidden stores and local hidden commits are rejected. -/
@[expose] def witnessUsesCommitted {Φ Δ p q a s} (i : Nat) :
    Term stdAlgSig Φ Δ p q a s → Bool
  | .ret _ e => e.phiReads i == 0
  | .letNeed _ _ _ e k | .memLoad _ _ _ _ _ e k | .specCapCheck _ _ _ e k =>
    e.phiReads i == 0 && witnessUsesCommitted i k
  | .letPhi _ t k => witnessUsesCommitted i t && witnessUsesCommitted (i + 1) k
  | .shiftCommit (secA := l) holder _ _ _ _ e k =>
    (if l == .hid then holder != .localProver else e.phiReads i == 0) &&
    witnessUsesCommitted i k
  | .memStore _ _ _ _ addr val k =>
    val.isPublic && addr.phiReads i == 0 && val.phiReads i == 0 && witnessUsesCommitted i k
  | _ => false

/-- An input load is identified by its index. Index comparison reduces in
the kernel even when the instruction equality implementation is opaque. -/
@[expose] def isWitnessInputLoad (i : Nat) : VOp UInt64 → Bool
  | .loadInput k => k == i
  | _ => false

private theorem isWitnessInputLoad_iff (i : Nat) (op : VOp UInt64) :
    isWitnessInputLoad i op = true ↔ op = .loadInput i := by
  cases op <;> simp [isWitnessInputLoad]

/-- Every auxiliary parameter must reach the emitted wire program through
a commitment. This excludes unused parameters and raw witness reads. -/
@[expose] def witnessAdmitted (t : Term stdAlgSig Φ [] 0 0 (.word 64) .hid)
    (ops : List (VOp UInt64)) : Bool :=
  t.exactBindings && Φ.any (fun e => e.2 == .hid) &&
    Φ.zipIdx.all (fun (e, i) =>
      e.2 == .pub || (t.phiReads i != 0 && witnessUsesCommitted i t && ops.any (isWitnessInputLoad i)))

/-- Execute on two independently supplied lists, rejecting malformed arities. -/
@[expose] def evalWitnessVerifier (Γ : List (Ty stdAlgSig × SecrecyLabel))
    (xs ws : List UInt64) (ops : List (VOp UInt64)) : Bool :=
  match decodeWitnessEnv Γ xs ws with
  | none => false
  | some φ => (Aurora.Exec.evalVProgExec (plainReceiverAlg u64RingModel) (phiEnvWords φ) ops).2

variable {meter : Nat} {t : Term stdAlgSig Φ [] 0 0 (.word 64) .hid}
  {claim : UInt64} {ops : List (VOp UInt64)}

/-- Compile a relation on a public statement and an auxiliary assignment.
A verifier may check a hidden value against the claim without publishing
that value as a public term. -/
@[expose] def compileWitnessVerifier (meter : Nat)
    (t : Term stdAlgSig Φ [] 0 0 (.word 64) .hid) (claim : UInt64) :
    Option (List (VOp UInt64)) :=
  if Φ.all isWordInput then
    (emitWordVerifier meter t claim).filter (witnessAdmitted t)
  else none

theorem compileWitnessVerifier_admitted
    (h : compileWitnessVerifier meter t claim = some ops) :
    Φ.all isWordInput = true ∧ emitWordVerifier meter t claim = some ops ∧
      witnessAdmitted t ops = true := by
  unfold compileWitnessVerifier at h
  split at h
  · exact ⟨by assumption, Option.filter_eq_some_iff.mp h⟩
  · cases h

/-- The compiled code loads every declared witness slot. -/
theorem compileWitnessVerifier_wires
    (h : compileWitnessVerifier meter t claim = some ops) {i : Nat}
    (hi : ((.word 64, .hid), i) ∈ Φ.zipIdx) :
    t.phiReads i ≠ 0 ∧ witnessUsesCommitted i t = true ∧ .loadInput i ∈ ops := by
  have hadm := (compileWitnessVerifier_admitted h).2.2
  have checked := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hadm).2 _ hi
  simpa [and_assoc, List.any_eq_true, isWitnessInputLoad_iff] using checked

/-- For a fixed assignment, acceptance is equivalent to the source returning
the claimed word. In particular, changing the witness also changes the
assignment supplied to the source evaluator. -/
theorem compileWitnessVerifier_sound
    (h : compileWitnessVerifier meter t claim = some ops)
    (φ : PhiEnv Φ) (st : MachineState) (hMeter : st.meter ≥ meter) :
    (evalVProg u64RingModel (phiEnvWords φ) ops).2 = true ↔
      ∃ st', (evalSem φ .nil st t).1 = .ok claim.toBitVec st' := by
  obtain ⟨hΦ, emitted, _⟩ := compileWitnessVerifier_admitted h
  exact emitWordVerifier_sound hΦ emitted φ st hMeter

/-- Two raw input lists are accepted exactly when they jointly specify a
well-typed source assignment satisfying the relation. -/
theorem evalWitnessVerifier_sound
    (h : compileWitnessVerifier meter t claim = some ops)
    (xs ws : List UInt64) (st : MachineState) (hMeter : st.meter ≥ meter) :
    evalWitnessVerifier Φ xs ws ops = true ↔
      ∃ φ : PhiEnv Φ, splitWitnessInputs φ = (xs, ws) ∧
        ∃ st', (evalSem φ .nil st t).1 = .ok claim.toBitVec st' := by
  have hΦ := (compileWitnessVerifier_admitted h).1
  simp only [evalWitnessVerifier, Aurora.Exec.evalVProgExec_verdict]
  constructor
  · cases hd : decodeWitnessEnv Φ xs ws with
    | none => intro hbad; contradiction
    | some φ =>
      exact fun ok => ⟨φ, (decodeWitnessEnv_iff hΦ φ xs ws).mp hd,
        (compileWitnessVerifier_sound h φ st hMeter).mp ok⟩
  · rintro ⟨φ, hv, run⟩
    rw [(decodeWitnessEnv_iff hΦ φ xs ws).mpr hv]
    exact (compileWitnessVerifier_sound h φ st hMeter).mpr run

/-- Existential projection keeps the public instance fixed. The prover may
choose precisely the auxiliary words in the hidden slots of Φ. -/
theorem compileWitnessVerifier_exists_iff
    (h : compileWitnessVerifier meter t claim = some ops)
    (xs : List UInt64) (st : MachineState) (hMeter : st.meter ≥ meter) :
    (∃ ws, evalWitnessVerifier Φ xs ws ops = true) ↔
      ∃ φ : PhiEnv Φ, (splitWitnessInputs φ).1 = xs ∧
        ∃ st', (evalSem φ .nil st t).1 = .ok claim.toBitVec st' := by
  constructor
  · rintro ⟨ws, accept⟩
    obtain ⟨φ, split, run⟩ := (evalWitnessVerifier_sound h xs ws st hMeter).mp accept
    exact ⟨φ, congrArg Prod.fst split, run⟩
  · rintro ⟨φ, rfl, run⟩
    exact ⟨_, (evalWitnessVerifier_sound h _ (splitWitnessInputs φ).2 st hMeter).mpr
      ⟨φ, rfl, run⟩⟩

theorem compileWitnessVerifier_scoped
    (h : compileWitnessVerifier meter t claim = some ops) :
    checkVProgWellScoped Φ.length ops = true := by
  have emitted := (compileWitnessVerifier_admitted h).2.1
  unfold emitWordVerifier at emitted
  obtain ⟨_, _, emitted⟩ := Option.bind_eq_some_iff.mp emitted
  obtain ⟨_, _, emitted⟩ := Option.bind_eq_some_iff.mp emitted
  exact emitArenaVerifier_scoped emitted

open Aurora.Target.NativeWasm

/-- A native verifier expects the opened inputs in the declaration order of Φ. -/
@[expose] def witnessNativeVerifier (h : compileWitnessVerifier meter t claim = some ops) :
    NativeVerifier :=
  ⟨Φ.length, ops, compileWitnessVerifier_scoped h⟩

theorem compileWitnessVerifier_c99_wasm_sound
    (h : compileWitnessVerifier meter t claim = some ops)
    (φ : PhiEnv Φ) (st : MachineState) (hMeter : st.meter ≥ meter) :
    let inputs := phiEnvWords φ
    let c := evalC99Stmt (initC99State inputs) (compileVProgToC99 ops)
    let w := runWasm128 (initWasm128State inputs 1) (witnessNativeVerifier h).wasmInsns
    let holds := ∃ st', (evalSem φ .nil st t).1 = .ok claim.toBitVec st'
    (c.ok = true ↔ holds) ∧ (w.locals 0 = 1 ↔ holds) ∧
      checkWasm60MiBCeiling w.memPages = true :=
  nativeVerifier_verdict (witnessNativeVerifier h) (phiEnvWords φ)
    (phiEnvWords_length φ) _ (compileWitnessVerifier_sound h φ st hMeter)

end Aurora.Surface.Core
