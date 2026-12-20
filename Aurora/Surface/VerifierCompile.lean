module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Surface.WordProjection
public import Aurora.Surface.WordWires
public import Aurora.Target.ZeroGcC99Wasm

/-!
# From a metered source execution to a native verifier

A successful projection determines a word for every input environment.
Interning preserves that expression, including all its sharing. The last
three operations compare the root wire with the claim. The scope check
produces the certificate required by both native backends.
-/

public section
namespace Aurora.Surface.Core
open Aurora.Core Aurora.Core.Syntax Aurora.Core.ABT
open Aurora.Target.Receiver Aurora.Target.NativeWasm

variable {Φ : List (Ty stdAlgSig × SecrecyLabel)} {meter : Nat}
  {claim : UInt64} {ops : List (VOp UInt64)}

theorem emitArenaVerifier_scoped {n pair}
    (h : emitArenaVerifier n claim pair = some ops) :
    checkVProgWellScoped n ops = true := by
  unfold emitArenaVerifier emitCheckedNodes at h
  obtain ⟨xs, _, ok⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at ok
  split at ok
  · rename_i valid
    cases ok
    exact ((Bool.and_eq_true _ _).mp valid).2
  · contradiction

private theorem emitArenaVerifier_sound {n A root e}
    (ok : HomoiconicArena.empty.internABT? e = some (A, root))
    (h : emitArenaVerifier n claim (A, root) = some ops) (inputs : List UInt64) :
    (evalVProg u64RingModel inputs ops).2 = true ↔ evalWordABT inputs e = claim := by
  have spec := HomoiconicArena.internABT_checked_roundtrip .empty
    HomoiconicArena.empty_valid _ A root ok
  unfold emitArenaVerifier emitCheckedNodes at h
  obtain ⟨xs, hx, eq⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at eq
  split at eq
  · cases eq
    exact wordWires_sound spec.1 spec.2.1 hx inputs claim
  · contradiction

/-- Independent of the admission policy. In particular a witness can be
hidden in the source while the verifier consumes its opening as input. -/
theorem emitWordVerifier_sound {s : SecrecyLabel}
    {t : Term stdAlgSig Φ [] 0 0 (.word 64) s} (hΦ : Φ.all isWordInput = true)
    (h : emitWordVerifier meter t claim = some ops) (φ : PhiEnv Φ)
    (st : MachineState) (hMeter : st.meter ≥ meter) :
    (evalVProg u64RingModel (phiEnvWords φ) ops).2 = true ↔
      ∃ st', (evalSem φ .nil st t).1 = .ok claim.toBitVec st' := by
  unfold emitWordVerifier at h
  obtain ⟨⟨result, mid⟩, projected, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨arena, root⟩, interned, emitted⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨st', run⟩ := projectWordTerm_sound hΦ projected φ st hMeter
  rw [emitArenaVerifier_sound interned emitted, run]
  constructor
  · rintro rfl
    exact ⟨_, rfl⟩
  · rintro ⟨_, eq⟩
    injection eq with hw
    exact UInt64.toBitVec_inj.mp hw

variable {t : Term stdAlgSig Φ [] 0 0 (.word 64) .pub}

theorem compileWordVerifier_scoped (h : compileWordVerifier meter t claim = some ops) :
    checkVProgWellScoped Φ.length ops = true := by
  obtain ⟨_, _, emitted⟩ := Option.bind_eq_some_iff.mp h
  exact emitArenaVerifier_scoped emitted

/-- Every accepted claim is the source result and every true claim passes.
The initial memory, transcript, registers and excess meter are arbitrary. -/
theorem compileWordVerifier_sound (hCompile : compileWordVerifier meter t claim = some ops)
    (φ : PhiEnv Φ) (st : MachineState) (hMeter : st.meter ≥ meter) :
    (ops.foldl (evalVOp u64RingModel (phiEnvWords φ)) ([], true)).2 = true ↔
      ∃ st', (evalSem φ .nil st t).1 = .ok claim.toBitVec st' := by
  obtain ⟨pair, ok, emitted⟩ := Option.bind_eq_some_iff.mp hCompile
  apply emitWordVerifier_sound (internWordResult_inputs ok) _ φ st hMeter
  unfold internWordResult at ok
  split at ok
  · split at ok
    · rename_i projected
      exact Option.bind_eq_some_iff.mpr ⟨_, projected,
        Option.bind_eq_some_iff.mpr ⟨pair, ok, emitted⟩⟩
    · contradiction
  · contradiction

/-- A certificate for the actual C99, WAT and binary Wasm renderers.
The signature counts all declared inputs, even unused parameters. -/
@[expose] def wordNativeVerifier (h : compileWordVerifier meter t claim = some ops) :
    NativeVerifier :=
  ⟨Φ.length, ops, compileWordVerifier_scoped h⟩

theorem nativeVerifier_verdict (p : NativeVerifier) (inputs : List UInt64)
    (hlen : inputs.length = p.numInputs) (P : Prop)
    (h : (evalVProg u64RingModel inputs p.vops).2 = true ↔ P) :
    let c := evalC99Stmt (initC99State inputs) (compileVProgToC99 p.vops)
    let w := runWasm128 (initWasm128State inputs 1) p.wasmInsns
    (c.ok = true ↔ P) ∧ (w.locals 0 = 1 ↔ P) ∧
      checkWasm60MiBCeiling w.memPages = true := by
  dsimp only
  have hc := compileVProgToC99_sound inputs p.vops
  have hw := compileVProgToWasm128_sound inputs (1 + p.numInputs) 1 p.vops
    (p.layout _ hlen) rfl
  refine ⟨?_, ?_, hw.2.2⟩
  · rw [hc.1]
    exact h
  · dsimp only [NativeVerifier.wasmInsns]
    rw [hw.1]
    exact (show (if (evalVProg u64RingModel inputs p.vops).2 then (1 : UInt64) else 0) = 1 ↔
        (evalVProg u64RingModel inputs p.vops).2 = true by
      cases (evalVProg u64RingModel inputs p.vops).2 <;> decide).trans h

/-- Concrete backend verdicts at the declared arity, using one memory page.
The renderer can use the resulting native verifier without further checks. -/
theorem compileWordVerifier_c99_wasm_sound
    (hCompile : compileWordVerifier meter t claim = some ops)
    (φ : PhiEnv Φ) (st : MachineState) (hMeter : st.meter ≥ meter) :
    let inputs := phiEnvWords φ
    let c := evalC99Stmt (initC99State inputs) (compileVProgToC99 ops)
    let w := runWasm128 (initWasm128State inputs 1) (wordNativeVerifier hCompile).wasmInsns
    let matchesClaim := ∃ st', (evalSem φ .nil st t).1 = .ok claim.toBitVec st'
    (c.ok = true ↔ matchesClaim) ∧ (w.locals 0 = 1 ↔ matchesClaim) ∧
      checkWasm60MiBCeiling w.memPages = true := by
  exact nativeVerifier_verdict (wordNativeVerifier hCompile) (phiEnvWords φ)
    (phiEnvWords_length φ) _ (compileWordVerifier_sound hCompile φ st hMeter)

end Aurora.Surface.Core
