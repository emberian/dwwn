module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.Syntax
public import Aurora.Core.ABTAndCAM
public import Aurora.Core.JudgeSpec.ArenaIntern
public import Aurora.Core.ArenaDecoder.Context
public import Aurora.Target.TwoStratumReceiver

public section

namespace Aurora.Surface.Core

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Core.ABT

/-! ## Word-result projection for the C99 and WebAssembly verifiers

The verifier observes the returned word. Specialize literal capabilities and
addresses, forward preceding writes by (space, address), and consume the same
meter as the source. An uninitialized read, fault, or unsupported operation
fails compilation. No sample input or evaluation of the source supplies a wire.
-/

/-- The arena codec and the verifier use the same de Bruijn indices. -/
abbrev phiIndex {Φ a s} : PhiVar (Sig := stdAlgSig) Φ a s → Nat :=
  ArenaDecoder.phiIdx

abbrev deltaIndex {Δ a s} : DeltaVar (Sig := stdAlgSig) Δ a s → Nat :=
  ArenaDecoder.deltaIdx

/-- Each input occupies exactly one slot, in declaration order. Both public
parameters and auxiliary witness parameters must be 64-bit words. -/
@[expose] def isWordInput (entry : Ty stdAlgSig × SecrecyLabel) : Bool :=
  match entry.1 with
  | .word width => width == 64
  | _ => false

/-- The fallback is unreachable under `Φ.all isWordInput`. -/
@[expose] def wordInputValue : (ty : Ty stdAlgSig) → ty.denote → UInt64
  | .word 64, v => UInt64.ofBitVec v
  | _, _ => 0

@[expose] def phiEnvWords {Φ : List (Ty stdAlgSig × SecrecyLabel)} :
    PhiEnv Φ → List UInt64
  | .nil => []
  | .cons (ty := ty) v rest => wordInputValue ty v :: phiEnvWords rest

theorem phiEnvWords_length {Φ : List (Ty stdAlgSig × SecrecyLabel)}
    (φ : PhiEnv Φ) : (phiEnvWords φ).length = Φ.length := by
  induction φ with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

@[expose] def projectWordExpr (φ δ : List ABT) {Φ : List (Ty stdAlgSig × SecrecyLabel)} :
    {Δ : List (BindEntry stdAlgSig)} →
    {a : Ty stdAlgSig} → {s : SecrecyLabel} → Expr stdAlgSig Φ Δ a s → Option ABT
  | _, _, _, .litWord (w := w) v _ =>
    if w == 64 then some (.node (.Prim64 (.lit (UInt64.ofNat v.toNat))) .nil) else none
  | _, _, _, .phiVar v _ => φ[phiIndex v]?
  | _, _, _, .deltaVar v => δ[deltaIndex v]?
  | _, _, _, .readCommitted e => projectWordExpr φ δ e
  | _, _, _, .weakenSec _ e => projectWordExpr φ δ e
  | _, _, _, .bvBin op _ lhs rhs => do
    let l ← projectWordExpr φ δ lhs
    let r ← projectWordExpr φ δ rhs
    let op' : BinPrim64 ← match op with
      | .add => some .add
      | .sub => some .sub
      | .mul => some .mul
      | .bitXor | .bitAnd => none
    return .node (.Prim64 (.bin op')) (.cons 0 l (.cons 0 r .nil))
  | _, _, _, _ => none
termination_by structural _ _ _ e => e

@[expose] def maskStaticWord (w : ByteWidth) (value : ABT) : Option ABT :=
  match w, value with
  | .b8, _ => some value
  | _, .node (.Prim64 (.lit x)) .nil =>
    some (.node (.Prim64 (.lit (UInt64.ofBitVec (w.maskWord64 x.toBitVec)))) .nil)
  | _, _ => none

structure WordStore where
  meter : Nat
  writes : List ((Nat × BitVec 64) × ABT) := []

@[expose] def projectWordTerm (φ δ : List ABT) (st : WordStore) :
    {Φ : List (Ty stdAlgSig × SecrecyLabel)} → {Δ : List (BindEntry stdAlgSig)} →
    {p q : Nat} → {a : Ty stdAlgSig} → {s : SecrecyLabel} →
    Term stdAlgSig Φ Δ p q a s → Option (ABT × WordStore)
  | _, _, _, _, _, _, .ret _ e => do return (← projectWordExpr φ δ e, st)
  | _, _, _, _, _, _, .letNeed _ _ _ rhs body => do
    let v ← projectWordExpr φ δ rhs
    projectWordTerm φ (v :: δ) st body
  | _, _, _, _, _, _, .shiftCommit _ _ _ _ _ rhs body => do
    let v ← projectWordExpr φ δ rhs
    projectWordTerm φ (v :: δ) st body
  | _, _, _, _, _, _, .letPhi _ rhs body => do
    let (v, mid) ← projectWordTerm φ δ st rhs
    projectWordTerm (v :: φ) δ mid body
  | _, _, _, _, _, _, .specCapCheck bank rights _ c body => do
    let .litCap val _ := c | none
    guard (val.bankId == bank && u8And val.rightsBits rights == rights)
    projectWordTerm φ δ st body
  | _, _, _, _, _, _, .memStore space width _ _ addr val body => do
    let .litAddr key _ := addr | none
    guard (st.meter != 0)
    let v ← maskStaticWord width (← projectWordExpr φ δ val)
    projectWordTerm φ δ ⟨st.meter - 1, ((space, key), v) :: st.writes⟩ body
  | _, _, _, _, _, _, .memLoad space width _ _ _ addr body => do
    let .litAddr key _ := addr | none
    guard (st.meter != 0)
    let v ← maskStaticWord width (← st.writes.lookup (space, key))
    projectWordTerm φ (v :: δ) { st with meter := st.meter - 1 } body
  | _, _, _, _, _, _, _ => none
termination_by structural _ _ _ _ _ _ t => t

/-- Public word input slots use the exact order of Φ. -/
@[expose] def internWordResult {Φ : List (Ty stdAlgSig × SecrecyLabel)} (meter : Nat)
    (t : Term stdAlgSig Φ [] 0 0 (.word 64) .pub) :
    Option (HomoiconicArena × CamHandle) :=
  if t.isIfcSafe && t.exactBindings && Φ.all (fun e => isWordInput e && e.2 == .pub) then
    match projectWordTerm ((List.range Φ.length).map ABT.bvar) [] { meter } t with
    | some (result, _) => HomoiconicArena.empty.internABT? result
    | none => none
  else none

/-- The verifier compiler consumes only admitted terms, even when
called on raw core syntax without passing through surface elaboration. -/
theorem internWordResult_admitted {Φ : List (Ty stdAlgSig × SecrecyLabel)}
    {meter : Nat} {t : Term stdAlgSig Φ [] 0 0 (.word 64) .pub} {pair}
    (h : internWordResult meter t = some pair) :
    t.isIfcSafe = true ∧ t.exactBindings = true := by
  unfold internWordResult at h
  split at h
  · rename_i ok
    exact (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).1
  · cases h

theorem internWordResult_inputs {Φ : List (Ty stdAlgSig × SecrecyLabel)}
    {meter : Nat} {t : Term stdAlgSig Φ [] 0 0 (.word 64) .pub} {pair}
    (h : internWordResult meter t = some pair) : Φ.all isWordInput = true := by
  unfold internWordResult at h
  split at h
  · rename_i ok
    apply List.all_eq_true.mpr
    intro e he
    exact (Bool.and_eq_true _ _).mp
      (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ok).2 e he) |>.1
  · cases h

/-- Successful word projection always produces a valid arena and exactly the
projected expression can be read back from its root. -/
theorem internWordResult_roundtrip {Φ : List (Ty stdAlgSig × SecrecyLabel)}
    (meter : Nat) (t : Term stdAlgSig Φ [] 0 0 (.word 64) .pub)
    (arena : HomoiconicArena) (h : CamHandle)
    (ok : internWordResult meter t = some (arena, h)) :
    arena.Valid ∧ ∃ result st,
      projectWordTerm ((List.range Φ.length).map ABT.bvar) [] { meter } t = some (result, st) ∧
      arena.uninternABT arena.nodes.size h = some result ∧
      arena.summaries[h.toNat]? = some (summaryV2Of result) := by
  unfold internWordResult at ok
  split at ok
  · split at ok
    · rename_i he
      have spec := HomoiconicArena.internABT_checked_roundtrip .empty
        HomoiconicArena.empty_valid _ arena h ok
      exact ⟨spec.1, _, _, he, spec.2⟩
    · cases ok
  · cases ok

/-- The output of each arithmetic node is wire number equal to its arena index. -/
@[expose] def wordNodeOp : ArenaNode24 → Option (VOp UInt64)
  | .bvar i false => some (.loadInput i)
  | .opNode (.kernel (.Prim64 (.lit x))) [] 1 false => some (.loadConst x)
  | .opNode (.kernel (.Prim64 (.bin op))) [(0, l), (0, r)] 1 false =>
    match op with
    | .add => some (.addWires l r)
    | .sub => some (.subWires l r)
    | .mul => some (.mulWires l r)
    | .bitXor | .bitAnd => none
  | _ => none

open Aurora.Target.Receiver

/-- Check the root *before* extending the tape. Otherwise a missing root
could alias the claim itself and pass the final assertion for every claim. -/
@[expose] def emitCheckedNodes (n : Nat) (claim : UInt64) (ns : List ArenaNode24)
    (root : Nat) : Option (List (VOp UInt64)) := do
  let ops ← ns.mapM wordNodeOp
  let prog := ops ++ [.loadConst claim, .subWires root ops.length, .assertZero (ops.length + 1)]
  if decide (root < ops.length) && checkVProgWellScoped n prog then some prog else none

/-- The same final assertion and scope validation serve public programs
and witness relations. The checked arity includes unused parameters. -/
@[expose] def emitArenaVerifier (n : Nat) (claim : UInt64)
    (pair : HomoiconicArena × CamHandle) : Option (List (VOp UInt64)) :=
  emitCheckedNodes n claim pair.1.nodes.toList pair.2.toNat

theorem emitArenaVerifier_missing_root (claim : UInt64) :
    emitArenaVerifier 0 claim (.empty, CamHandle.ofNat 0) = none := rfl

/-- Internal arithmetic emission. Callers enforce their own admission policy
before exposing the verdict (public execution versus an opened witness). -/
@[expose] def emitWordVerifier {Φ : List (Ty stdAlgSig × SecrecyLabel)} {s : SecrecyLabel}
    (meter : Nat) (t : Term stdAlgSig Φ [] 0 0 (.word 64) s) (claim : UInt64) :
    Option (List (VOp UInt64)) := do
  let projected ← projectWordTerm ((List.range Φ.length).map ABT.bvar) [] {meter} t
  let pair ← HomoiconicArena.empty.internABT? projected.1
  emitArenaVerifier Φ.length claim pair

/-- Check the computed root against a claimed return value. The final assertion
drives the verdict exported by both native verifier backends.

The projection requires a typed public word result, public word parameters,
and successful `isIfcSafe` and `exactBindings` checks. It supports literals, variables, secrecy weakening, add/sub/mul,
need and persistent bindings, committed cells and reads, literal capability checks, and metered literal-address
memory operations. Loads must follow a store to that space and address. Narrow
accesses require a literal after projection. Unsupported forms return `none`.
This checks the return word only. It uses the separate untagged arithmetic
projection `projectWordTerm` and makes no claim about the trace or final memory. -/
@[expose] def compileWordVerifier {Φ : List (Ty stdAlgSig × SecrecyLabel)} (meter : Nat)
    (t : Term stdAlgSig Φ [] 0 0 (.word 64) .pub) (claim : UInt64) :
    Option (List (VOp UInt64)) :=
  (internWordResult meter t).bind (emitArenaVerifier Φ.length claim)

theorem compileWordVerifier_noninterference {Φ : List (Ty stdAlgSig × SecrecyLabel)}
    {meter : Nat} {t : Term stdAlgSig Φ [] 0 0 (.word 64) .pub} {claim ops}
    (h : compileWordVerifier meter t claim = some ops)
    (φ ψ : PhiEnv Φ) (hp : PhiPubEq φ ψ) (st : MachineState) :
    evalSem φ .nil st t = evalSem ψ .nil st t := by
  unfold compileWordVerifier at h
  obtain ⟨_,ok,_⟩ := Option.bind_eq_some_iff.mp h
  exact evalSem_isIfcSafe_pub_noninterference t (internWordResult_admitted ok).1
    φ ψ hp .nil .nil trivial st


end Aurora.Surface.Core
