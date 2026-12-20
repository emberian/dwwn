module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Target.UnboxedArena
public import Aurora.Core.Syntax
public import Aurora.Target.TwoStratumReceiver

/-!
# Native C99 and WebAssembly verifier generation

The unboxed arena erases zero-graded fields and supports in-place reuse under a
fixed capacity. The verifier backends lower a word program to C99 slots or
scalar WebAssembly locals and prove agreement with `evalVProg` in their models.
Every renderer requires a `NativeVerifier`. Its proof discharges the C99
read/write bounds and WebAssembly local layout obligations. WAT and the
binary module use the same declared arity and 60 MiB linear-memory ceiling.
-/

public section

set_option backward.match.sparseCases false

namespace Aurora.Target.NativeWasm

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Target.Receiver

/-! ## 2. Freestanding C99 Emitter (`C99Expr`, `C99Stmt`, `compileVProgToC99_sound`) -/

/-- Side-effect-free freestanding C99 `uint64_t` expression referencing only static `slot[]` and `in[]`. -/
inductive C99Expr where
  | litU64    (v : UInt64)
  | slotRead  (idx : Nat)
  | inputRead (idx : Nat)
  | add       (a b : C99Expr)
  | sub       (a b : C99Expr)
  | mul       (a b : C99Expr)
  | neg       (a : C99Expr)
  deriving DecidableEq, Inhabited

/-- Freestanding C99 statement AST (`0` `malloc`/`free`, `0` pointer arithmetic outside `slot[]`). -/
inductive C99Stmt where
  | nop
  | assignSlot    (dst : Nat) (rhs : C99Expr)
  | checkZeroSlot (src : Nat)
  | seq           (s₁ s₂ : C99Stmt)
  deriving DecidableEq, Inhabited

/-- Freestanding C99 verifier execution state. -/
structure C99State where
  slots  : Nat → UInt64
  inputs : Nat → UInt64
  ok     : Bool

/-- Evaluate a `C99Expr` in exact wrapping `uint64_t` arithmetic (C99 §6.2.5p9 mod $2^{64}$). -/
@[expose] def evalC99Expr (st : C99State) : C99Expr → UInt64
  | .litU64 v    => v
  | .slotRead i  => st.slots i
  | .inputRead i => st.inputs i
  | .add a b     => evalC99Expr st a + evalC99Expr st b
  | .sub a b     => evalC99Expr st a - evalC99Expr st b
  | .mul a b     => evalC99Expr st a * evalC99Expr st b
  | .neg a       => -(evalC99Expr st a)

@[expose] def setC99Slot (slots : Nat → UInt64) (dst : Nat) (v : UInt64) : Nat → UInt64 :=
  fun k => if k == dst then v else slots k

/-- Execute a `C99Stmt` over `C99State`. -/
@[expose] def evalC99Stmt (st : C99State) : C99Stmt → C99State
  | .nop => st
  | .assignSlot dst rhs =>
    { st with slots := setC99Slot st.slots dst (evalC99Expr st rhs) }
  | .checkZeroSlot src =>
    { st with ok := st.ok && (st.slots src == 0) }
  | .seq s₁ s₂ =>
    evalC99Stmt (evalC99Stmt st s₁) s₂

/-- Source accepted by both native renderers. Keep the declared arity even
if optimization removes the last use of a parameter. The proof erases. -/
structure NativeVerifier where
  numInputs : Nat
  vops : List (VOp UInt64)
  scopeOk : checkVProgWellScoped numInputs vops = true

/-- Dynamic callers check once, before either body is lowered. -/
@[expose] def NativeVerifier.check (n : Nat) (ops : List (VOp UInt64)) : Option NativeVerifier :=
  if h : checkVProgWellScoped n ops then some ⟨n, ops, h⟩ else none

theorem NativeVerifier.check_isSome (n : Nat) (ops : List (VOp UInt64)) :
    (NativeVerifier.check n ops).isSome = checkVProgWellScoped n ops := by
  unfold NativeVerifier.check
  split
  · exact ‹checkVProgWellScoped n ops = true›.symm
  · exact (Bool.eq_false_iff.mpr ‹¬ checkVProgWellScoped n ops = true›).symm

private def renderC99Expr : C99Expr → String
  | .litU64 v    => s!"UINT64_C({v.toNat})"
  | .slotRead i  => s!"slot[{i}]"
  | .inputRead i => s!"inputs[{i}]"
  | .add a b     => s!"({renderC99Expr a} + {renderC99Expr b})"
  | .sub a b     => s!"({renderC99Expr a} - {renderC99Expr b})"
  | .mul a b     => s!"({renderC99Expr a} * {renderC99Expr b})"
  | .neg a       => s!"(UINT64_C(0) - {renderC99Expr a})"

/-- Render a `C99Stmt` to freestanding C99 statements (zero `malloc`/`free`). -/
private def renderC99Stmt : C99Stmt → String
  | .nop                => ""
  | .assignSlot dst rhs => s!"  slot[{dst}] = {renderC99Expr rhs};\n"
  | .checkZeroSlot src  => s!"  ok &= (slot[{src}] == UINT64_C(0));\n"
  | .seq s₁ s₂          => renderC99Stmt s₁ ++ renderC99Stmt s₂

/-- The no-argument driver checks the known answer and all single-bit flips.
With a word index, forward the verifier's exit status for that tampered input. -/
@[expose] def c99TestDriver : String := r#"#include "aurora_verifier.c"
#include <stdio.h>

int main(int argc, char **argv) {
  uint64_t v[] = {7, 11, 77, 76};
  if (argc == 2 && argv[1][0] >= '0' && argv[1][0] <= '3' && argv[1][1] == 0) {
    v[argv[1][0] - '0'] ^= UINT64_C(1);
    return aurora_verify_prog(v, 4);
  }
  if (argc != 1) return 2;
  if (aurora_verify_prog(v, 4) != 0) return 1;
  if (!aurora_verify_prog(NULL, 0) || !aurora_verify_prog(v, 3)) return 1;
  for (unsigned i = 0; i < 4; ++i) {
    for (unsigned bit = 0; bit < 64; ++bit) {
      v[i] ^= UINT64_C(1) << bit;
      if (aurora_verify_prog(v, 4) == 0) {
        fprintf(stderr, "unexpected acceptance: word %u bit %u\n", i, bit);
        return 1;
      }
      v[i] ^= UINT64_C(1) << bit;
    }
  }
  puts("C99: valid=0, 256 single-bit mutations rejected");
  return 0;
}
"#

/-- Compile one `VOp UInt64` at wire index `dst` to a freestanding `C99Stmt`. -/
@[expose] def compileVOpToC99 (dst : Nat) (op : VOp UInt64) : C99Stmt :=
  match op with
  | .loadConst c   => .assignSlot dst (.litU64 c)
  | .loadInput i   => .assignSlot dst (.inputRead i)
  | .addWires i j  => .assignSlot dst (.add (.slotRead i) (.slotRead j))
  | .subWires i j  => .assignSlot dst (.sub (.slotRead i) (.slotRead j))
  | .mulWires i j  => .assignSlot dst (.mul (.slotRead i) (.slotRead j))
  | .negWire i     => .assignSlot dst (.neg (.slotRead i))
  | .scaleWire k i => .assignSlot dst (.mul (.litU64 k) (.slotRead i))
  | .assertZero i  => .checkZeroSlot i

@[expose] def c99NextWire (dst : Nat) (op : VOp UInt64) : Nat := nextVDef dst op

@[expose] def compileVProgToC99Body : Nat → List (VOp UInt64) → C99Stmt
  | _, [] => .nop
  | dst, op :: rest =>
    .seq (compileVOpToC99 dst op) (compileVProgToC99Body (c99NextWire dst op) rest)

/-- Compile a `List (VOp UInt64)` into a freestanding C99 verifier body. -/
@[expose] def compileVProgToC99 (prog : List (VOp UInt64)) : C99Stmt :=
  compileVProgToC99Body 0 prog

/-- Render a checked verifier. The caller supplies a non-null, aligned,
readable input span and enough stack for the automatic slot array.
The target must support unsigned 64-bit arithmetic without signed promotion. -/
def renderC99Verifier (prog : NativeVerifier) : String :=
  "/* Generated by Aurora verified freestanding C99 codegen (zero-GC, zero-heap). */\n" ++
  "#include <stdint.h>\n" ++
  "#include <stddef.h>\n\n" ++
  "int aurora_verify_prog(const uint64_t *inputs, size_t n_inputs) {\n" ++
  s!"  uint64_t slot[{Nat.max 1 prog.vops.length}]" ++ " = {0};\n" ++
  "  int ok = 1;\n" ++
  "  (void)slot;\n" ++
  s!"  if (inputs == NULL || n_inputs != {prog.numInputs}u) return 1;\n" ++
  renderC99Stmt (compileVProgToC99 prog.vops) ++
  "  return ok ? 0 : 1;\n" ++
  "}\n"

/-- Initial zero-initialized static-array `C99State` loaded with `inputs`. -/
@[expose] def initC99State (inputs : List UInt64) : C99State where
  slots  := fun _ => 0
  inputs := fun i => vTapeGet u64RingModel inputs i
  ok     := true

/-- Predicate asserting every `assignSlot dst` in `s` writes strictly inside `slot[0..bound-1]`. -/
@[expose] def C99WritesWithin (bound : Nat) : C99Stmt → Prop
  | .nop              => True
  | .assignSlot dst _ => dst < bound
  | .checkZeroSlot _  => True
  | .seq s₁ s₂        => C99WritesWithin bound s₁ ∧ C99WritesWithin bound s₂

private theorem compileVProgToC99Body_writesWithin :
    (ops : List (VOp UInt64)) → (dst : Nat) →
    C99WritesWithin (dst + ops.length) (compileVProgToC99Body dst ops)
  | [], _ => trivial
  | op :: rest, dst => by
    have hHead : C99WritesWithin (dst + (op :: rest).length) (compileVOpToC99 dst op) := by
      cases op <;> first | exact True.intro | exact Nat.succ_le_succ (Nat.le_add_right dst rest.length)
    have hMono : ∀ (b₁ b₂ : Nat) (s : C99Stmt), b₁ ≤ b₂ → C99WritesWithin b₁ s → C99WritesWithin b₂ s := by
      intro b₁ b₂ s hle hs
      induction s with
      | nop => trivial
      | assignSlot d _ => exact Nat.lt_of_lt_of_le hs hle
      | checkZeroSlot _ => trivial
      | seq a b iha ihb => exact ⟨iha hs.1, ihb hs.2⟩
    have hTail := compileVProgToC99Body_writesWithin rest (c99NextWire dst op)
    refine ⟨hHead, hMono _ _ _ ?_ hTail⟩
    cases op <;> first | exact Nat.le_succ _ | exact Nat.le_of_eq (Nat.succ_add dst rest.length)

/-- **Zero Out-Of-Bounds Slot Aliasing (`compileVProgToC99_slot_bound`):**
Every assignment emitted by `compileVProgToC99 prog` targets strictly inside `slot[0..prog.length-1]`. -/
theorem compileVProgToC99_slot_bound (prog : List (VOp UInt64)) :
    C99WritesWithin prog.length (compileVProgToC99 prog) := by
  simpa [compileVProgToC99] using compileVProgToC99Body_writesWithin prog 0

/-- Check actual C reads against the input span and the initialized prefix. -/
@[expose] def C99Expr.readsValid (n d : Nat) : C99Expr → Prop
  | .litU64 _ => True
  | .inputRead i => i < n
  | .slotRead i => i < d
  | .neg a => a.readsValid n d
  | .add a b | .sub a b | .mul a b => a.readsValid n d ∧ b.readsValid n d

/-- The two indices track the initialized prefix before and after a statement. -/
inductive C99Scoped (n cap : Nat) : Nat → C99Stmt → Nat → Prop where
  | nop {d} : C99Scoped n cap d .nop d
  | assign {d rhs} : d < cap → C99Expr.readsValid n d rhs →
      C99Scoped n cap d (.assignSlot d rhs) (d + 1)
  | check {d i} : i < d → C99Scoped n cap d (.checkZeroSlot i) d
  | seq {d e f a b} : C99Scoped n cap d a e → C99Scoped n cap e b f →
      C99Scoped n cap d (.seq a b) f

private theorem c99ScopedBody (n cap : Nat) : ∀ (ops : List (VOp UInt64)) (d : Nat),
    checkVProgWellScopedFrom n d ops = true → d + ops.length ≤ cap →
    ∃ e, C99Scoped n cap d (compileVProgToC99Body d ops) e
  | [], d, _, _ => ⟨d, .nop⟩
  | op :: ops, d, h, hb => by
    rw [checkVProgWellScopedFrom, Bool.and_eq_true] at h
    rw [List.length_cons, Nat.add_succ] at hb
    have hd : d < cap := Nat.lt_of_le_of_lt (Nat.le_add_right d ops.length) hb
    have ha : C99Scoped n cap d (compileVOpToC99 d op) (nextVDef d op) := by
      have hr := h.1
      cases op <;> simp only [vopReadsInScope, Bool.and_eq_true, decide_eq_true_eq] at hr
      all_goals first | exact .check hr | exact .assign hd hr | exact .assign hd ⟨trivial, hr⟩ |
        exact .assign hd trivial
    have ht : nextVDef d op + ops.length ≤ cap := by
      cases op <;> first | exact Nat.le_of_lt hb | exact (Nat.succ_add d ops.length).symm ▸ hb
    obtain ⟨e, he⟩ := c99ScopedBody n cap ops _ h.2 ht
    exact ⟨e, .seq ha he⟩

theorem NativeVerifier.c99Scoped (p : NativeVerifier) :
    ∃ e, C99Scoped p.numInputs (max 1 p.vops.length) 0 (compileVProgToC99 p.vops) e :=
  c99ScopedBody _ _ _ 0 p.scopeOk (by rw [Nat.zero_add]; exact Nat.le_max_right _ _)

private theorem vTapeGet_u64_append (tape : List UInt64) (v : UInt64) (k : Nat) :
    vTapeGet u64RingModel (tape ++ [v]) k =
      if k == tape.length then v else vTapeGet u64RingModel tape k := by
  unfold vTapeGet
  by_cases hEq : k = tape.length
  · subst hEq; simp
  · have hBeq : (k == tape.length) = false := beq_eq_false_iff_ne.mpr hEq
    rw [hBeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hLt : k < tape.length
    · rw [List.getElem?_append_left hLt]
    · have h1 : (tape ++ [v])[k]? = none := by
        apply List.getElem?_eq_none
        simp only [List.length_append, List.length_singleton]; omega
      have h2 : tape[k]? = none := List.getElem?_eq_none (by omega)
      rw [h1, h2]

private def c99Inv (inputs tape : List UInt64) (ok : Bool) (st : C99State) : Prop :=
  st.ok = ok ∧
  (∀ i, st.inputs i = vTapeGet u64RingModel inputs i) ∧
  (∀ k, st.slots k = vTapeGet u64RingModel tape k)

private theorem setC99Slot_inv (slots : Nat → UInt64) (tape : List UInt64) (v : UInt64)
    (hSlots : ∀ k, slots k = vTapeGet u64RingModel tape k) :
    ∀ k, setC99Slot slots tape.length v k = vTapeGet u64RingModel (tape ++ [v]) k := by
  intro k
  rw [vTapeGet_u64_append]
  unfold setC99Slot
  cases h : (k == tape.length)
  · simp [hSlots k]
  · simp

private theorem eval_c99_body (inputs : List UInt64) :
    (ops : List (VOp UInt64)) → (tape : List UInt64) → (ok : Bool) → (st : C99State) →
    c99Inv inputs tape ok st →
    let st' := evalC99Stmt st (compileVProgToC99Body tape.length ops)
    let (tape', ok') := ops.foldl (evalVOp u64RingModel inputs) (tape, ok)
    c99Inv inputs tape' ok' st'
  | [], _, _, _, hInv => hInv
  | op :: rest, tape, ok, st, ⟨hOk, hIn, hSlots⟩ => by
    have hStep : c99Inv inputs (evalVOp u64RingModel inputs (tape, ok) op).1
        (evalVOp u64RingModel inputs (tape, ok) op).2
        (evalC99Stmt st (compileVOpToC99 tape.length op)) := by
      cases op with
      | loadConst c =>
        exact ⟨hOk, hIn, setC99Slot_inv st.slots tape c hSlots⟩
      | loadInput i =>
        simp only [compileVOpToC99, evalC99Stmt, evalC99Expr, hIn i, evalVOp]
        exact ⟨hOk, hIn, setC99Slot_inv st.slots tape _ hSlots⟩
      | addWires i j =>
        simp only [compileVOpToC99, evalC99Stmt, evalC99Expr, hSlots i, hSlots j, evalVOp, u64RingModel]
        exact ⟨hOk, hIn, setC99Slot_inv st.slots tape _ hSlots⟩
      | subWires i j =>
        simp only [compileVOpToC99, evalC99Stmt, evalC99Expr, hSlots i, hSlots j,
          UInt64.sub_eq_add_neg, evalVOp, u64RingModel]
        exact ⟨hOk, hIn, setC99Slot_inv st.slots tape _ hSlots⟩
      | mulWires i j =>
        simp only [compileVOpToC99, evalC99Stmt, evalC99Expr, hSlots i, hSlots j, evalVOp, u64RingModel]
        exact ⟨hOk, hIn, setC99Slot_inv st.slots tape _ hSlots⟩
      | negWire i =>
        simp only [compileVOpToC99, evalC99Stmt, evalC99Expr, hSlots i, evalVOp, u64RingModel]
        exact ⟨hOk, hIn, setC99Slot_inv st.slots tape _ hSlots⟩
      | scaleWire k i =>
        simp only [compileVOpToC99, evalC99Stmt, evalC99Expr, hSlots i, evalVOp, u64RingModel]
        exact ⟨hOk, hIn, setC99Slot_inv st.slots tape _ hSlots⟩
      | assertZero i =>
        simp only [compileVOpToC99, evalC99Stmt, hOk, hSlots i, evalVOp, show u64RingModel.zero = 0 from rfl]
        refine ⟨?_, hIn, hSlots⟩
        by_cases hz : vTapeGet u64RingModel tape i = 0
        · simp [hz]
        · have hNe : (vTapeGet u64RingModel tape i == 0) = false := beq_eq_false_iff_ne.mpr hz
          simp [hz, hNe]
    have hLen : (evalVOp u64RingModel inputs (tape, ok) op).1.length = c99NextWire tape.length op := by
      cases op <;> simp [evalVOp, c99NextWire, nextVDef]
    dsimp only [compileVProgToC99Body, evalC99Stmt, List.foldl]
    rw [← hLen]
    exact eval_c99_body inputs rest _ _ _ hStep

/-- **Freestanding C99 Verifier Compilation Soundness (`compileVProgToC99_sound`):**
Executing `compileVProgToC99 prog` on `initC99State inputs` computes the exact `evalVProg` wire
tape in static `slot[k]` and returns the exact Boolean verdict `ok`, with zero heap allocation. -/
theorem compileVProgToC99_sound (inputs : List UInt64) (prog : List (VOp UInt64)) :
    let (tape, ok) := evalVProg u64RingModel inputs prog
    let stEnd := evalC99Stmt (initC99State inputs) (compileVProgToC99 prog)
    stEnd.ok = ok ∧
    (∀ k, stEnd.slots k = vTapeGet u64RingModel tape k) := by
  have hInit : c99Inv inputs [] true (initC99State inputs) :=
    ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  have hRes := eval_c99_body inputs prog [] true (initC99State inputs) hInit
  exact ⟨hRes.1, hRes.2.2⟩

/-! ## 3. Browser `WASM128` Emitter & Static 60 MiB Linear-Memory Ceiling -/

/-- Browser WebAssembly (`WASM128` SIMD + `i64` scalar) instruction set subset. -/
inductive Wasm128Insn where
  | i64Const (v : UInt64)
  | localGet (idx : Nat)
  | localSet (idx : Nat)
  | i64Add
  | i64Sub
  | i64Mul
  | i64Xor
  | i64And
  | v128Xor
  | v128And
  | i64Eqz
  deriving DecidableEq, Repr, Inhabited

/-- Total browser `WASM128` execution state (scalar stack, 128-bit SIMD stack, locals, and
page-counted linear memory). -/
structure WasmState where
  stack     : List UInt64
  vStack    : List (UInt64 × UInt64)
  locals    : Nat → UInt64
  linearMem : Nat → UInt64
  memPages  : Nat

@[expose] def setLocal (locals : Nat → UInt64) (idx : Nat) (v : UInt64) : Nat → UInt64 :=
  fun k => if k == idx then v else locals k

/-- Single-instruction deterministic `WASM128` transition. -/
@[expose] def stepWasm128 (st : WasmState) (insn : Wasm128Insn) : WasmState :=
  match insn with
  | .i64Const v => { st with stack := v :: st.stack }
  | .localGet idx => { st with stack := st.locals idx :: st.stack }
  | .localSet idx =>
    match st.stack with
    | v :: rest => { st with stack := rest, locals := setLocal st.locals idx v }
    | [] => st
  | .i64Add =>
    match st.stack with
    | rhs :: lhs :: rest => { st with stack := (lhs + rhs) :: rest }
    | _ => st
  | .i64Sub =>
    match st.stack with
    | rhs :: lhs :: rest => { st with stack := (lhs - rhs) :: rest }
    | _ => st
  | .i64Mul =>
    match st.stack with
    | rhs :: lhs :: rest => { st with stack := (lhs * rhs) :: rest }
    | _ => st
  | .i64Xor =>
    match st.stack with
    | rhs :: lhs :: rest => { st with stack := (lhs ^^^ rhs) :: rest }
    | _ => st
  | .i64And =>
    match st.stack with
    | rhs :: lhs :: rest => { st with stack := (lhs &&& rhs) :: rest }
    | _ => st
  | .v128Xor =>
    match st.vStack with
    | (b0, b1) :: (a0, a1) :: rest =>
      { st with vStack := (a0 ^^^ b0, a1 ^^^ b1) :: rest }
    | _ => st
  | .v128And =>
    match st.vStack with
    | (b0, b1) :: (a0, a1) :: rest =>
      { st with vStack := (a0 &&& b0, a1 &&& b1) :: rest }
    | _ => st
  | .i64Eqz =>
    match st.stack with
    | v :: rest => { st with stack := (if v == 0 then 1 else 0) :: rest }
    | [] => st

/-- Total sequential `WASM128` interpreter. -/
@[expose] def runWasm128 (st : WasmState) (insns : List Wasm128Insn) : WasmState :=
  insns.foldl stepWasm128 st

private theorem runWasm128_append (st : WasmState) (a b : List Wasm128Insn) :
    runWasm128 st (a ++ b) = runWasm128 (runWasm128 st a) b := by
  unfold runWasm128
  exact List.foldl_append

/-- Static browser linear-memory ceiling: 60 MiB = `960` WebAssembly 64 KiB pages. -/
@[expose] def wasm60MiBMaxPages : Nat := 960

/-- Static check that `memPages` fits inside the 60 MiB browser memory budget. -/
@[expose] def checkWasm60MiBCeiling (memPages : Nat) : Bool :=
  decide (memPages ≤ wasm60MiBMaxPages)

/-- Exact equivalence between `checkWasm60MiBCeiling` and the 60 MiB byte ceiling (`60 * 1024 * 1024`). -/
theorem checkWasm60MiBCeiling_sound (memPages : Nat) :
    checkWasm60MiBCeiling memPages = true ↔ memPages * 65536 ≤ 60 * 1024 * 1024 := by
  rw [checkWasm60MiBCeiling, decide_eq_true_eq]
  exact (Nat.mul_le_mul_right_iff (show 0 < 65536 by decide)).symm

/-- Compile one `VOp UInt64` to `WASM128` instructions with:
- local `0` holding the running `ok ∈ {0, 1}` flag,
- locals `1 .. wireBase - 1` holding verifier inputs (`1 + i`), and
- locals `wireBase + k` holding wire `k`. -/
@[expose] def compileVOpToWasm128 (wireBase dst : Nat) (op : VOp UInt64) : List Wasm128Insn :=
  let dstLoc := wireBase + dst
  match op with
  | .loadConst c   => [ .i64Const c, .localSet dstLoc ]
  | .loadInput i   => [ .localGet (1 + i), .localSet dstLoc ]
  | .addWires i j  => [ .localGet (wireBase + i), .localGet (wireBase + j), .i64Add, .localSet dstLoc ]
  | .subWires i j  => [ .localGet (wireBase + i), .localGet (wireBase + j), .i64Sub, .localSet dstLoc ]
  | .mulWires i j  => [ .localGet (wireBase + i), .localGet (wireBase + j), .i64Mul, .localSet dstLoc ]
  | .negWire i     => [ .i64Const 0, .localGet (wireBase + i), .i64Sub, .localSet dstLoc ]
  | .scaleWire k i => [ .i64Const k, .localGet (wireBase + i), .i64Mul, .localSet dstLoc ]
  | .assertZero i  => [ .localGet 0, .localGet (wireBase + i), .i64Eqz, .i64And, .localSet 0 ]

@[expose] def compileVProgToWasm128Body (wireBase : Nat) : Nat → List (VOp UInt64) → List Wasm128Insn
  | _, [] => []
  | dst, op :: rest =>
    compileVOpToWasm128 wireBase dst op ++ compileVProgToWasm128Body wireBase (c99NextWire dst op) rest

/-- Complete browser `WASM128` verifier program for a `List (VOp UInt64)`. -/
@[expose] def compileVProgToWasm128 (wireBase : Nat) (prog : List (VOp UInt64)) : List Wasm128Insn :=
  compileVProgToWasm128Body wireBase 0 prog

/-- Initial browser `WASM128` state with `local 0 = 1`, inputs at `local (1 + i)`, and bounded `memPages`. -/
@[expose] def initWasm128State (inputs : List UInt64) (memPages : Nat) : WasmState where
  stack     := []
  vStack    := []
  locals    := fun idx =>
    if idx == 0 then 1
    else if idx ≤ inputs.length then vTapeGet u64RingModel inputs (idx - 1)
    else 0
  linearMem := fun _ => 0
  memPages  := memPages

/-- Disjointness predicate ensuring input locals `1 + i` never overlap wire locals `wireBase + k`. -/
@[expose] def WasmLocalLayoutValid (inputs : List UInt64) (wireBase : Nat)
    (prog : List (VOp UInt64)) : Prop :=
  1 + inputs.length ≤ wireBase ∧
  ∀ op ∈ prog, match op with | .loadInput i => 1 + i < wireBase | _ => True

private def wasmInv (inputs : List UInt64) (wireBase : Nat)
    (tape : List UInt64) (ok : Bool) (pages : Nat) (st : WasmState) : Prop :=
  st.stack = [] ∧
  st.memPages = pages ∧
  st.locals 0 = (if ok then 1 else 0) ∧
  (∀ i, 1 + i < wireBase → st.locals (1 + i) = vTapeGet u64RingModel inputs i) ∧
  (∀ k, st.locals (wireBase + k) = vTapeGet u64RingModel tape k)

private theorem setLocal_wire_inv (inputs : List UInt64) (wireBase : Nat) (hBase : 0 < wireBase)
    (tape : List UInt64) (v : UInt64) (locals : Nat → UInt64)
    {okVal : UInt64} (h0 : locals 0 = okVal)
    (hIn : ∀ i, 1 + i < wireBase → locals (1 + i) = vTapeGet u64RingModel inputs i)
    (hTape : ∀ k, locals (wireBase + k) = vTapeGet u64RingModel tape k) :
    let locs' := setLocal locals (wireBase + tape.length) v
    locs' 0 = okVal ∧
    (∀ i, 1 + i < wireBase → locs' (1 + i) = vTapeGet u64RingModel inputs i) ∧
    (∀ k, locs' (wireBase + k) = vTapeGet u64RingModel (tape ++ [v]) k) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold setLocal
    have hNe : (0 == wireBase + tape.length) = false := beq_eq_false_iff_ne.mpr (by omega)
    rw [hNe]; exact h0
  · intro i hi
    unfold setLocal
    have hNe : (1 + i == wireBase + tape.length) = false := beq_eq_false_iff_ne.mpr (by omega)
    rw [hNe]; exact hIn i hi
  · intro k
    rw [vTapeGet_u64_append]
    unfold setLocal
    by_cases hEq : k = tape.length
    · subst hEq; simp
    · have hNe1 : (wireBase + k == wireBase + tape.length) = false :=
        beq_eq_false_iff_ne.mpr (by omega)
      have hNe2 : (k == tape.length) = false := beq_eq_false_iff_ne.mpr hEq
      rw [hNe1, hNe2]; exact hTape k

private theorem u64_zero_sub (x : UInt64) : (0 : UInt64) - x = -x := by
  rw [UInt64.sub_eq_add_neg]
  exact u64RingModel.zero_add (-x)

private theorem exec_wasm_body (inputs : List UInt64) (wireBase pages : Nat) (hBase : 0 < wireBase) :
    (ops : List (VOp UInt64)) → (tape : List UInt64) → (ok : Bool) → (st : WasmState) →
    wasmInv inputs wireBase tape ok pages st →
    (∀ op ∈ ops, match op with | .loadInput i => 1 + i < wireBase | _ => True) →
    let st' := runWasm128 st (compileVProgToWasm128Body wireBase tape.length ops)
    let (tape', ok') := ops.foldl (evalVOp u64RingModel inputs) (tape, ok)
    wasmInv inputs wireBase tape' ok' pages st'
  | [], _, _, _, hInv, _ => hInv
  | op :: rest, tape, ok, st, ⟨hStk, hPg, h0, hIn, hTape⟩, hBnd => by
    have hOpBnd := hBnd op (.head _)
    have hStep : wasmInv inputs wireBase (evalVOp u64RingModel inputs (tape, ok) op).1
        (evalVOp u64RingModel inputs (tape, ok) op).2 pages
        (runWasm128 st (compileVOpToWasm128 wireBase tape.length op)) := by
      cases op with
      | loadConst c =>
        simp only [runWasm128, compileVOpToWasm128, List.foldl, stepWasm128, hStk, evalVOp]
        exact ⟨rfl, hPg, setLocal_wire_inv inputs wireBase hBase tape c st.locals h0 hIn hTape⟩
      | loadInput i =>
        simp only [runWasm128, compileVOpToWasm128, List.foldl, stepWasm128, hStk, hIn i hOpBnd, evalVOp]
        exact ⟨rfl, hPg, setLocal_wire_inv inputs wireBase hBase tape _ st.locals h0 hIn hTape⟩
      | addWires i j =>
        simp only [runWasm128, compileVOpToWasm128, List.foldl, stepWasm128, hStk,
          hTape i, hTape j, evalVOp, u64RingModel]
        exact ⟨rfl, hPg, setLocal_wire_inv inputs wireBase hBase tape _ st.locals h0 hIn hTape⟩
      | subWires i j =>
        simp only [runWasm128, compileVOpToWasm128, List.foldl, stepWasm128, hStk,
          hTape i, hTape j, UInt64.sub_eq_add_neg, evalVOp, u64RingModel]
        exact ⟨rfl, hPg, setLocal_wire_inv inputs wireBase hBase tape _ st.locals h0 hIn hTape⟩
      | mulWires i j =>
        simp only [runWasm128, compileVOpToWasm128, List.foldl, stepWasm128, hStk,
          hTape i, hTape j, evalVOp, u64RingModel]
        exact ⟨rfl, hPg, setLocal_wire_inv inputs wireBase hBase tape _ st.locals h0 hIn hTape⟩
      | negWire i =>
        simp only [runWasm128, compileVOpToWasm128, List.foldl, stepWasm128, hStk,
          hTape i, u64_zero_sub, evalVOp, u64RingModel]
        exact ⟨rfl, hPg, setLocal_wire_inv inputs wireBase hBase tape _ st.locals h0 hIn hTape⟩
      | scaleWire k i =>
        simp only [runWasm128, compileVOpToWasm128, List.foldl, stepWasm128, hStk,
          hTape i, evalVOp, u64RingModel]
        exact ⟨rfl, hPg, setLocal_wire_inv inputs wireBase hBase tape _ st.locals h0 hIn hTape⟩
      | assertZero i =>
        simp only [runWasm128, compileVOpToWasm128, List.foldl, stepWasm128, hStk, h0,
          hTape i, evalVOp, show u64RingModel.zero = 0 from rfl]
        refine ⟨rfl, hPg, ?_, ?_, ?_⟩
        · unfold setLocal
          simp only [beq_self_eq_true, ↓reduceIte]
          cases ok <;> by_cases hz : vTapeGet u64RingModel tape i = 0
          · simp [hz]
          · have hNe : (vTapeGet u64RingModel tape i == 0) = false := beq_eq_false_iff_ne.mpr hz
            simp [hz, hNe]
          · simp [hz]
          · have hNe : (vTapeGet u64RingModel tape i == 0) = false := beq_eq_false_iff_ne.mpr hz
            simp [hz, hNe]
        · intro j hj
          unfold setLocal
          have hNe : (1 + j == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
          simpa only [hNe, Bool.false_eq_true, ↓reduceIte] using hIn j hj
        · intro k
          unfold setLocal
          have hNe : (wireBase + k == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
          simpa only [hNe, Bool.false_eq_true, ↓reduceIte] using hTape k
    have hLen : (evalVOp u64RingModel inputs (tape, ok) op).1.length = c99NextWire tape.length op := by
      cases op <;> simp [evalVOp, c99NextWire, nextVDef]
    dsimp only [compileVProgToWasm128Body, List.foldl]
    rw [runWasm128_append, ← hLen]
    exact exec_wasm_body inputs wireBase pages hBase rest _ _ _ hStep (fun o ho => hBnd o (.tail _ ho))

/-- **Browser `WASM128` Verifier Compilation Soundness (`compileVProgToWasm128_sound`):**
Under a disjoint local layout `WasmLocalLayoutValid inputs wireBase prog`, executing
`compileVProgToWasm128 wireBase prog` computes the exact `evalVProg` wire tape in locals
`wireBase + k`, returns `locals 0 = if ok then 1 else 0`, and preserves the static 60 MiB
page ceiling (`checkWasm60MiBCeiling`). -/
theorem compileVProgToWasm128_sound (inputs : List UInt64) (wireBase memPages : Nat)
    (prog : List (VOp UInt64))
    (hValid : WasmLocalLayoutValid inputs wireBase prog)
    (hCeil : checkWasm60MiBCeiling memPages = true) :
    let (tape, ok) := evalVProg u64RingModel inputs prog
    let stEnd := runWasm128 (initWasm128State inputs memPages) (compileVProgToWasm128 wireBase prog)
    stEnd.locals 0 = (if ok then 1 else 0) ∧
    (∀ k, stEnd.locals (wireBase + k) = vTapeGet u64RingModel tape k) ∧
    checkWasm60MiBCeiling stEnd.memPages = true := by
  have hBase : 0 < wireBase := by have := hValid.1; omega
  have hInit : wasmInv inputs wireBase [] true memPages (initWasm128State inputs memPages) := by
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · intro i hi
      simp only [initWasm128State, show (1 + i == 0) = false by
        exact beq_eq_false_iff_ne.mpr (by omega), Bool.false_eq_true, ↓reduceIte]
      by_cases hLe : 1 + i ≤ inputs.length
      · simp [hLe]
      · simp only [hLe, ↓reduceIte]
        unfold vTapeGet
        have hNone : inputs[i]? = none := List.getElem?_eq_none (by omega)
        rw [hNone]; rfl
    · intro k
      have hGt : ¬ (wireBase + k ≤ inputs.length) := by have := hValid.1; omega
      have hNe : (wireBase + k == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp only [initWasm128State, hNe, hGt, Bool.false_eq_true, ↓reduceIte]
      rfl
  have hRun := exec_wasm_body inputs wireBase memPages hBase prog [] true
    (initWasm128State inputs memPages) hInit hValid.2
  refine ⟨hRun.2.2.1, hRun.2.2.2.2, ?_⟩
  exact (congrArg checkWasm60MiBCeiling hRun.2.1).trans hCeil

/-- Logical local zero holds the verdict. All declared parameters precede
the wires, including parameters with no syntactic uses in the body. -/
@[expose] def NativeVerifier.wasmInsns (prog : NativeVerifier) : List Wasm128Insn :=
  compileVProgToWasm128 (1 + prog.numInputs) prog.vops

theorem NativeVerifier.layout (p : NativeVerifier) (inputs : List UInt64)
    (h : inputs.length = p.numInputs) : WasmLocalLayoutValid inputs (1 + p.numInputs) p.vops := by
  refine ⟨Nat.le_of_eq (congrArg (1 + ·) h), ?_⟩
  intro op hm
  have hs : checkVProgWellScopedFrom p.numInputs 0 p.vops = true := p.scopeOk
  generalize 0 = d at hs
  generalize p.vops = ops at hs hm
  induction hm generalizing d with
  | head =>
    rw [checkVProgWellScopedFrom, Bool.and_eq_true] at hs
    cases op <;> first | exact True.intro | exact Nat.add_lt_add_left (of_decide_eq_true hs.1) 1
  | tail _ _ ih =>
    rw [checkVProgWellScopedFrom, Bool.and_eq_true] at hs
    exact ih _ hs.2

private def renderWasm128Insn : Wasm128Insn → String
  | .i64Const v   => s!"    i64.const {v.toNat}\n"
  | .localGet idx => s!"    local.get {idx}\n"
  | .localSet idx => s!"    local.set {idx}\n"
  | .i64Add       => "    i64.add\n"
  | .i64Sub       => "    i64.sub\n"
  | .i64Mul       => "    i64.mul\n"
  | .i64Xor       => "    i64.xor\n"
  | .i64And       => "    i64.and\n"
  | .v128Xor      => "    v128.xor\n"
  | .v128And      => "    v128.and\n"
  | .i64Eqz       => "    i64.eqz\n    i64.extend_i32_u\n"

/-- Logical input slots start at 1. Copy parameters in descending order
before reusing local 0 for the running verdict. Both encoders share this ABI. -/
@[expose] def wasmFunctionInsns (n : Nat) (insns : List Wasm128Insn) : List Wasm128Insn :=
  let moves := (List.range n).reverse.flatMap fun i =>
    [Wasm128Insn.localGet i, .localSet (i + 1)]
  moves ++ [.i64Const 1, .localSet 0] ++ insns ++ [.localGet 0]

@[expose] def wasmPages (pages : Nat) : Nat := max 1 (min pages wasm60MiBMaxPages)

theorem wasmPages_bound (pages : Nat) : 1 ≤ wasmPages pages ∧ wasmPages pages ≤ 960 := by
  exact ⟨Nat.le_max_left _ _, Nat.max_le.mpr ⟨by decide, Nat.min_le_right _ _⟩⟩

/-- Highest referenced local. Parameter slots are counted separately by the binary format. -/
@[expose] def wasmMaxLocal (insns : List Wasm128Insn) : Nat :=
  insns.foldl (fun top op => match op with
    | .localGet i | .localSet i => max top i
    | _ => top) 0

/-- In a compiled VOp program all positive local writes are SSA wires.
Inputs occupy the read-only prefix below the first such wire. -/
@[expose] def wasmInputCount (insns : List Wasm128Insn) : Nat :=
  let base := insns.foldl (fun lo op => match op with
    | .localSet (i + 1) => min lo (i + 1)
    | _ => lo) (wasmMaxLocal insns + 1)
  insns.foldl (fun n op => match op with
    | .localGet i => if i < base then max n i else n
    | _ => n) 0

@[expose] def wasmLocalCount (n : Nat) (insns : List Wasm128Insn) : Nat :=
  max n (wasmMaxLocal insns) + 1 - n

def renderWasm128Wat (prog : NativeVerifier) (maxPages : Nat) : String :=
  let numInputs := prog.numInputs
  let insns := prog.wasmInsns
  let params := String.join ((List.range numInputs).map fun i => s!" (param $in{i} i64)")
  let locals := wasmLocalCount numInputs insns
  let localDecls := String.join (List.replicate locals " (local i64)")
  let body := String.join ((wasmFunctionInsns numInputs insns).map renderWasm128Insn)
  "(module\n" ++
  s!"  (memory (export \"mem\") 1 {wasmPages maxPages})\n" ++
  s!"  (func (export \"aurora_verify\"){params} (result i32)\n" ++
  s!"   {localDecls}\n" ++ body ++ "    i32.wrap_i64\n  )\n)\n"

/-- Unsigned LEB128 for vector lengths, indices, limits and section sizes.
Each continuation strictly decreases the quotient, so zero fuel implies zero. -/
@[expose] def wasmUleb (n : Nat) : List UInt8 := go n n (Nat.le_refl n)
where
  go : (fuel x : Nat) → x ≤ fuel → List UInt8
    | 0, _, _ => [0]
    | k + 1, x, h =>
      if hx : x < 128 then [UInt8.ofNat x]
      else
        have hp : 0 < x := Nat.lt_of_lt_of_le (by decide : 0 < 128) (Nat.le_of_not_lt hx)
        have hlt : x / 128 < x := (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).mpr
          (by simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (by decide : 1 < 128) hp)
        UInt8.ofNat (128 + x % 128) :: go k (x / 128)
          (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt h))

/-- Ten groups suffice for every signed i64. Arithmetic division rounds down,
so the final group is sign extended even for INT64_MIN. -/
@[expose] def wasmSlebAux : Nat → Int → List UInt8
  | 0, n => [UInt8.ofNat (n % 128).toNat]
  | k + 1, n =>
    let low := (n % 128).toNat
    if -64 ≤ n ∧ n < 64 then [UInt8.ofNat low]
    else UInt8.ofNat (128 + low) :: wasmSlebAux k (n / 128)

@[expose] def wasmInsnBytes : Wasm128Insn → List UInt8
  | .i64Const v => 0x42 :: wasmSlebAux 9 v.toInt64.toInt
  | .localGet i => 0x20 :: wasmUleb i
  | .localSet i => 0x21 :: wasmUleb i
  | .i64Add => [0x7c]
  | .i64Sub => [0x7d]
  | .i64Mul => [0x7e]
  | .i64And => [0x83]
  | .i64Xor => [0x85]
  | .i64Eqz => [0x50, 0xad] -- extend the i32 comparison result to i64
  | .v128And => [0xfd, 0x4e]
  | .v128Xor => [0xfd, 0x51]

@[expose] def wasmSection (id : UInt8) (payload : List UInt8) : List UInt8 :=
  id :: (wasmUleb payload.length ++ payload)

@[expose] def wasmExports : List UInt8 :=
  [2, 3, 0x6d, 0x65, 0x6d, 2, 0, 13] ++ "aurora_verify".toUTF8.data.toList ++ [0, 0]

@[expose] def wasmBody (prog : NativeVerifier) : List UInt8 :=
  let n := prog.numInputs
  let insns := prog.wasmInsns
  [1] ++ wasmUleb (wasmLocalCount n insns) ++ [0x7e] ++
    (wasmFunctionInsns n insns).flatMap wasmInsnBytes ++ [0xa7, 0x0b]

/-- Encode one scalar verifier with i64 parameters, an i32 verdict and bounded
linear memory. No imports, runtime, assembler or postprocessing required. -/
@[expose] def emitWasmBinaryModule (prog : NativeVerifier) (pages : Nat) : List UInt8 :=
  let n := prog.numInputs
  let body := wasmBody prog
  [0, 0x61, 0x73, 0x6d, 1, 0, 0, 0] ++
    wasmSection 1 ([1, 0x60] ++ wasmUleb n ++ List.replicate n 0x7e ++ [1, 0x7f]) ++
    wasmSection 3 [1, 0] ++
    wasmSection 5 ([1, 1, 1] ++ wasmUleb (wasmPages pages)) ++
    wasmSection 7 wasmExports ++
    wasmSection 10 ([1] ++ wasmUleb body.length ++ body)

@[expose] def wasmSectionSize (n : Nat) : Nat := 1 + (wasmUleb n).length + n

@[expose] def wasmInsnSize : Wasm128Insn → Nat
  | .i64Const v => (wasmSlebAux 9 v.toInt64.toInt).length + 1
  | .localGet i | .localSet i => (wasmUleb i).length + 1
  | .i64Eqz | .v128And | .v128Xor => 2
  | _ => 1

/-- Symbolic size includes nested LEBs for the function body and code section. -/
@[expose] def wasmBinaryModuleLength (prog : NativeVerifier) (pages : Nat) : Nat :=
  let n := prog.numInputs
  let insns := prog.wasmInsns
  let body := 1 + (wasmUleb (wasmLocalCount n insns)).length + 1 +
    ((wasmFunctionInsns n insns).map wasmInsnSize).sum + 2
  8 + wasmSectionSize (2 + (wasmUleb n).length + n + 2) + wasmSectionSize 2 +
    wasmSectionSize (3 + (wasmUleb (wasmPages pages)).length) +
    wasmSectionSize wasmExports.length + wasmSectionSize (wasmSectionSize body)

private theorem wasmSection_length (tag : UInt8) (bs : List UInt8) :
    (wasmSection tag bs).length = wasmSectionSize bs.length := by
  simp only [wasmSection, wasmSectionSize, List.length_cons, List.length_append]
  rw [Nat.add_comm _ 1, Nat.add_assoc]

private theorem wasmInsns_length (ops : List Wasm128Insn) :
    (ops.flatMap wasmInsnBytes).length = (ops.map wasmInsnSize).sum := by
  induction ops with
  | nil => rfl
  | cons i rest ih =>
    have hi : (wasmInsnBytes i).length = wasmInsnSize i := by cases i <;> rfl
    simp only [List.flatMap_cons, List.length_append, hi, ih, List.map_cons, List.sum_cons]

theorem emitWasmBinaryModule_length_eq (prog : NativeVerifier) (pages : Nat) :
    (emitWasmBinaryModule prog pages).length = wasmBinaryModuleLength prog pages := by
  simp only [emitWasmBinaryModule, wasmBinaryModuleLength, wasmSection_length,
    wasmBody, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate, wasmInsns_length] <;> rfl

@[expose] def wasmTestDriver : String := r#"import { readFile } from 'node:fs/promises';
import assert from 'node:assert/strict';

const bytes = await readFile(new URL('aurora_verifier.wasm', import.meta.url));
const { instance } = await WebAssembly.instantiate(bytes);
const { aurora_verify: verify, mem } = instance.exports;
const v = [7n, 11n, 77n, 76n];
assert.equal(verify(...v), 1);
assert.equal(verify(-1n, 2n, -2n, 7n), 1);
for (let i = 0; i < 4; ++i) {
  for (let bit = 0n; bit < 64n; ++bit) {
    const bad = v.slice();
    bad[i] ^= 1n << bit;
    assert.equal(verify(...bad), 0, 'word ' + i + ' bit ' + bit);
  }
}
assert.equal(mem.buffer.byteLength, 65536);
assert.throws(() => mem.grow(960), RangeError);
console.log('V8: valid=1, wraparound=1, 256 single-bit mutations=0, memory capped');
"#

/-- A one-instruction body would receive one slot. Neither renderer may
emit the out-of-bounds assertion. Also reject forward reads, reads of the
next undefined wire after an assertion, and a load past the declared arity. -/
theorem native_rejects_unscoped_reads :
    (NativeVerifier.check 0 [.assertZero 9]).map renderC99Verifier = none ∧
    (NativeVerifier.check 0 [.assertZero 9]).map (fun p => emitWasmBinaryModule p 1) = none ∧
    NativeVerifier.check 0 [.negWire 0, .loadConst 0] = none ∧
    NativeVerifier.check 0 [.loadConst 0, .assertZero 0, .assertZero 1] = none ∧
    NativeVerifier.check 1 [.loadInput 1] = none ∧
    (NativeVerifier.check 4 demoVopsU64).isSome = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 4. Closed Inhabitedness Witnesses (`aurora-lint` Gate 4) -/

private theorem nativeWasm_invs_witnessed :
    c99Inv [] [] true (initC99State []) ∧
    wasmInv [] 2 [] true 16 (initWasm128State [] 16) := by
  refine ⟨⟨rfl, fun _ => rfl, fun _ => rfl⟩, ⟨rfl, rfl, rfl, ?_, ?_⟩⟩
  · intro i hi
    simp only [initWasm128State, vTapeGet, u64RingModel,
      show (1 + i == 0) = false by exact beq_eq_false_iff_ne.mpr (by omega),
      show ¬ (1 + i ≤ ([] : List UInt64).length) by simp, Bool.false_eq_true, ↓reduceIte]
    rfl
  · intro k
    simp only [initWasm128State, vTapeGet, u64RingModel,
      show (2 + k == 0) = false by exact beq_eq_false_iff_ne.mpr (by omega),
      show ¬ (2 + k ≤ ([] : List UInt64).length) by simp, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- Closed inhabitedness witness for `C99WritesWithin` and `WasmLocalLayoutValid`. -/
theorem zeroGcC99Wasm_predicates_witnessed :
    C99WritesWithin 2 (compileVProgToC99 [.loadConst 1, .assertZero 0]) ∧
    WasmLocalLayoutValid [5] 4 [.loadInput 0, .assertZero 0] := by
  refine ⟨compileVProgToC99_slot_bound [.loadConst 1, .assertZero 0], by decide, ?_⟩
  intro op hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl <;> decide

end Aurora.Target.NativeWasm

end
