module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.Syntax
public import Aurora.Target.TwoStratumReceiver

/-!
# `Aurora.Target.ZeroGcC99Wasm` — Unboxed Zero-GC Word Arena, Freestanding C99, & Browser `WASM128` Emitter

Mechanizes Aurora's zero-GC unboxed memory layout and native/browser codegen backends:

1. **Unboxed `DataRefinement` Word Arena (`ArenaLayout`, `UnboxedArena`, `arena_zero_gc_invariant`)**:
   Models `GIDesc`/`Orn₀`-aligned flat `Array UInt64` slabs where `.zero`-graded contemplative
   fields occupy `0` physical words (`zero_grade_zero_words`), `.uniq` allocations reuse freed
   `reuseCredit` offsets in place (`0` watermark bump growth), and fresh allocations obey a
   bounded `SpaceBank` ceiling (`used ≤ capacity`) with zero GC and zero refcount headers.

2. **Freestanding C99 Emitter (`C99Expr`, `C99Stmt`, `evalC99Stmt`, `compileVProgToC99`, `compileVProgToC99_sound`)**:
   Lowers `VOp UInt64` into static-array `uint64_t slot[N]` C99 statements (zero `malloc`/`free`,
   zero pointer aliasing outside `slot[0..N-1]`), proving exact mod-$2^{64}$ correspondence with
   `Aurora.Core.Syntax.evalVProg` and strict slot-index containment (`compileVProgToC99_slot_bound`).

3. **Browser `WASM128` Emitter (`Wasm128Insn`, `runWasm128`, `checkWasm60MiBCeiling`, `compileVProgToWasm128_sound`)**:
   Formalizes scalar `i64` and 128-bit SIMD (`v128Xor`, `v128And`) WebAssembly instructions over
   a total stack + SIMD + linear-memory state, proves static 60 MiB (`≤ 960` 64 KiB pages)
   ceiling enforcement, and proves exact functional soundness of `compileVProgToWasm128`.
-/

public section

namespace Aurora.Target.NativeWasm

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Target.Receiver

/-! ## 1. Unboxed `DataRefinement` Word Arena (`UnboxedArena`, `ArenaLayout`) -/

/-- One field in a `GIDesc`/`Orn₀`-aligned flat record layout with `FIPGrade` and word width. -/
structure FieldLayout where
  grade     : FIPGrade
  wordWidth : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Physical `UInt64` word count occupied by a field: `.zero`-graded fields erase to `0` words. -/
@[expose] def fieldPhysicalWords (f : FieldLayout) : Nat :=
  if f.grade == .zero then 0 else f.wordWidth

/-- **Static `.zero`-Grade Physical Erasure (`zero_grade_zero_words`):**
Any `.zero`-graded field occupies strictly `0` words in the unboxed arena layout. -/
theorem zero_grade_zero_words (f : FieldLayout) (hZero : f.grade = .zero) :
    fieldPhysicalWords f = 0 := by
  unfold fieldPhysicalWords
  rw [hZero]
  rfl

/-- Flat unboxed record layout over an `Array UInt64` slab (`0` pointer headers, `0` refcounts). -/
structure ArenaLayout where
  fields : List FieldLayout
  deriving DecidableEq, Repr, Inhabited

/-- Total physical `UInt64` words required by `layout`. -/
@[expose] def ArenaLayout.totalWords (layout : ArenaLayout) : Nat :=
  layout.fields.foldl (fun acc f => acc + fieldPhysicalWords f) 0

/-- Flat unboxed `Array UInt64` word arena bounded by `SpaceBank` capacity (`0` GC, `0` refcount headers). -/
structure UnboxedArena where
  capacity    : Nat
  used        : Nat
  reuseCredit : List Nat
  slab        : Array UInt64
  slabSize    : slab.size = capacity
  watermarkOk : used ≤ capacity
  deriving Repr

/-- Initialize a zero-filled bounded `UnboxedArena` of `cap` unboxed `UInt64` words. -/
@[expose] def initUnboxedArena (cap : Nat) : UnboxedArena where
  capacity    := cap
  used        := 0
  reuseCredit := []
  slab        := Array.replicate cap 0
  slabSize    := Array.size_replicate
  watermarkOk := Nat.zero_le cap

/-- Recycle a sole-pointer `.uniq` slot back into `reuseCredit` (`0` GC, `0` refcount decrement). -/
@[expose] def freeUniqSlot (a : UnboxedArena) (off : Nat) : UnboxedArena :=
  { a with reuseCredit := off :: a.reuseCredit }

/-- Allocate one word in `UnboxedArena` according to `FIPGrade`:
- `.zero` allocates `0` physical words (`used` and `slab` untouched);
- `.uniq` with an in-bounds `reuseCredit` head overwrites that slot in place (`0` bump growth);
- otherwise bumps `used` by `1` strictly inside `used < capacity`. -/
@[expose] def allocFromArena (a : UnboxedArena) (grade : FIPGrade) (val : UInt64) :
    Option (Nat × UnboxedArena) :=
  if grade == .zero then
    some (0, a)
  else if grade == .uniq then
    match a.reuseCredit with
    | off :: rest =>
      if hLt : off < a.slab.size then
        some (off,
          { a with
            reuseCredit := rest
            slab        := a.slab.set off val hLt
            slabSize    := by rw [Array.size_set, a.slabSize]
            watermarkOk := a.watermarkOk })
      else
        if hBump : a.used < a.capacity then
          have hSlab : a.used < a.slab.size := by rw [a.slabSize]; exact hBump
          some (a.used,
            { a with
              used        := a.used + 1
              slab        := a.slab.set a.used val hSlab
              slabSize    := by rw [Array.size_set, a.slabSize]
              watermarkOk := hBump })
        else none
    | [] =>
      if hBump : a.used < a.capacity then
        have hSlab : a.used < a.slab.size := by rw [a.slabSize]; exact hBump
        some (a.used,
          { a with
            used        := a.used + 1
            slab        := a.slab.set a.used val hSlab
            slabSize    := by rw [Array.size_set, a.slabSize]
            watermarkOk := hBump })
      else none
  else
    if hBump : a.used < a.capacity then
      have hSlab : a.used < a.slab.size := by rw [a.slabSize]; exact hBump
      some (a.used,
        { a with
          used        := a.used + 1
          slab        := a.slab.set a.used val hSlab
          slabSize    := by rw [Array.size_set, a.slabSize]
          watermarkOk := hBump })
    else none

/-- **Zero-GC In-Place Reuse & `SpaceBank` Watermark Invariant (`arena_zero_gc_invariant`):**
1. `.zero`-graded allocation allocates `0` words and leaves `a` identically unchanged;
2. `.uniq` allocation with an in-bounds `reuseCredit` reuses the freed offset in place with
   `0` bump watermark growth (`a'.used = a.used`) and stores `val` directly at `off`;
3. Every successful allocation preserves `a'.used ≤ a'.capacity` and `a'.slab.size = a'.capacity`. -/
theorem arena_zero_gc_invariant (a : UnboxedArena) (val : UInt64) :
    (allocFromArena a .zero val = some (0, a)) ∧
    (∀ off rest, a.reuseCredit = off :: rest → off < a.capacity →
      ∃ a', allocFromArena a .uniq val = some (off, a') ∧
            a'.used = a.used ∧ a'.reuseCredit = rest ∧ a'.used ≤ a'.capacity) ∧
    (∀ grade off a', allocFromArena a grade val = some (off, a') →
      a'.used ≤ a'.capacity ∧ a'.slab.size = a'.capacity) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro off rest hCred hOff
    have hSlab : off < a.slab.size := by rw [a.slabSize]; exact hOff
    unfold allocFromArena
    simp only [show (FIPGrade.uniq == FIPGrade.zero) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hCred, hSlab, ↓reduceDIte]
    exact ⟨_, rfl, rfl, rfl, a.watermarkOk⟩
  · intro _ _ a' _
    exact ⟨a'.watermarkOk, a'.slabSize⟩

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

/-- Render a `C99Expr` to freestanding C99 source text (`0` undefined behavior, bounds-checked inputs). -/
@[expose] def renderC99Expr : C99Expr → String
  | .litU64 v    => s!"UINT64_C({v.toNat})"
  | .slotRead i  => s!"slot[{i}]"
  | .inputRead i => s!"({i}u < n_inputs ? inputs[{i}] : UINT64_C(0))"
  | .add a b     => s!"({renderC99Expr a} + {renderC99Expr b})"
  | .sub a b     => s!"({renderC99Expr a} - {renderC99Expr b})"
  | .mul a b     => s!"({renderC99Expr a} * {renderC99Expr b})"
  | .neg a       => s!"(UINT64_C(0) - {renderC99Expr a})"

/-- Render a `C99Stmt` to freestanding C99 statements (zero `malloc`/`free`). -/
@[expose] def renderC99Stmt : C99Stmt → String
  | .nop                => ""
  | .assignSlot dst rhs => s!"  slot[{dst}] = {renderC99Expr rhs};\n"
  | .checkZeroSlot src  => s!"  ok &= (slot[{src}] == UINT64_C(0));\n"
  | .seq s₁ s₂          => renderC99Stmt s₁ ++ renderC99Stmt s₂

/-- Render a complete freestanding C99 verifier translation unit (`-std=c99 -Wall -Wextra -Werror`)
using only a static unboxed `uint64_t slot[N]` slab (`0` `malloc`/`free`).
Returns `0` on valid proof and `1` on check failure. -/
@[expose] def renderC99Verifier (numSlots : Nat) (body : C99Stmt)
    (arity : Option Nat := none) : String :=
  let guard := match arity with
    | none => ""
    | some n => s!"  if (inputs == NULL || n_inputs != {n}u) return 1;\n"
  "/* Generated by Aurora verified freestanding C99 codegen (zero-GC, zero-heap). */\n" ++
  "#include <stdint.h>\n" ++
  "#include <stddef.h>\n\n" ++
  "int aurora_verify_prog(const uint64_t *inputs, size_t n_inputs) {\n" ++
  s!"  uint64_t slot[{Nat.max 1 numSlots}]" ++ " = {0};\n" ++
  "  int ok = 1;\n" ++
  "  (void)slot;\n" ++
  "  (void)inputs;\n" ++
  "  (void)n_inputs;\n" ++
  guard ++ renderC99Stmt body ++
  "  return ok ? 0 : 1;\n" ++
  "}\n"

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

@[expose] def c99NextWire (dst : Nat) (op : VOp UInt64) : Nat :=
  match op with
  | .assertZero _ => dst
  | _ => dst + 1

@[expose] def compileVProgToC99Body : Nat → List (VOp UInt64) → C99Stmt
  | _, [] => .nop
  | dst, op :: rest =>
    .seq (compileVOpToC99 dst op) (compileVProgToC99Body (c99NextWire dst op) rest)

/-- Compile a `List (VOp UInt64)` into a freestanding C99 verifier body. -/
@[expose] def compileVProgToC99 (prog : List (VOp UInt64)) : C99Stmt :=
  compileVProgToC99Body 0 prog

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
      cases op <;> simp only [compileVOpToC99, C99WritesWithin, List.length_cons] <;>
        first | trivial | omega
    have hMono : ∀ (b₁ b₂ : Nat) (s : C99Stmt), b₁ ≤ b₂ → C99WritesWithin b₁ s → C99WritesWithin b₂ s := by
      intro b₁ b₂ s hle hs
      induction s with
      | nop => trivial
      | assignSlot d _ => exact Nat.lt_of_lt_of_le hs hle
      | checkZeroSlot _ => trivial
      | seq a b iha ihb => exact ⟨iha hs.1, ihb hs.2⟩
    have hTail := compileVProgToC99Body_writesWithin rest (c99NextWire dst op)
    refine ⟨hHead, hMono _ _ _ ?_ hTail⟩
    cases op <;> simp only [c99NextWire, List.length_cons] <;> omega

/-- **Zero Out-Of-Bounds Slot Aliasing (`compileVProgToC99_slot_bound`):**
Every assignment emitted by `compileVProgToC99 prog` targets strictly inside `slot[0..prog.length-1]`. -/
theorem compileVProgToC99_slot_bound (prog : List (VOp UInt64)) :
    C99WritesWithin prog.length (compileVProgToC99 prog) := by
  simpa [compileVProgToC99] using compileVProgToC99Body_writesWithin prog 0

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
      cases op <;> simp [evalVOp, c99NextWire]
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
  unfold checkWasm60MiBCeiling wasm60MiBMaxPages
  simp only [decide_eq_true_eq]
  omega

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
      cases op <;> simp [evalVOp, c99NextWire]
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

/-- Render one `Wasm128Insn` as standard WebAssembly Text (`.wat`) syntax. -/
@[expose] def renderWasm128Insn : Wasm128Insn → String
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
  unfold wasmPages wasm60MiBMaxPages
  omega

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

@[expose] def renderWasm128Wat (numInputs numWires maxPages : Nat)
    (insns : List Wasm128Insn) : String :=
  let params := String.join ((List.range numInputs).map fun i => s!" (param $in{i} i64)")
  let locals := max numWires (wasmLocalCount numInputs insns)
  let localDecls := String.join (List.replicate locals " (local i64)")
  let body := String.join ((wasmFunctionInsns numInputs insns).map renderWasm128Insn)
  "(module\n" ++
  s!"  (memory (export \"mem\") 1 {wasmPages maxPages})\n" ++
  s!"  (func (export \"aurora_verify\"){params} (result i32)\n" ++
  s!"   {localDecls}\n" ++ body ++ "    i32.wrap_i64\n  )\n)\n"

/-- Unsigned LEB128 used by vector lengths, indices, limits and section sizes. -/
@[expose] def wasmUleb (n : Nat) : List UInt8 :=
  if n < 128 then [UInt8.ofNat n]
  else UInt8.ofNat (128 + n % 128) :: wasmUleb (n / 128)
termination_by n
decreasing_by omega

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

@[expose] def wasmBody (n : Nat) (insns : List Wasm128Insn) : List UInt8 :=
  [1] ++ wasmUleb (wasmLocalCount n insns) ++ [0x7e] ++
    (wasmFunctionInsns n insns).flatMap wasmInsnBytes ++ [0xa7, 0x0b]

/-- Encode one scalar verifier with i64 parameters, an i32 verdict and bounded
linear memory. No imports, runtime, assembler or postprocessing required. -/
@[expose] def emitWasmBinaryModule (insns : List Wasm128Insn) (pages : Nat) : List UInt8 :=
  let n := wasmInputCount insns
  let body := wasmBody n insns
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
@[expose] def wasmBinaryModuleLength (insns : List Wasm128Insn) (pages : Nat) : Nat :=
  let n := wasmInputCount insns
  let body := 1 + (wasmUleb (wasmLocalCount n insns)).length + 1 +
    ((wasmFunctionInsns n insns).map wasmInsnSize).sum + 2
  8 + wasmSectionSize (2 + (wasmUleb n).length + n + 2) + wasmSectionSize 2 +
    wasmSectionSize (3 + (wasmUleb (wasmPages pages)).length) +
    wasmSectionSize wasmExports.length + wasmSectionSize (wasmSectionSize body)

private theorem wasmSection_length (tag : UInt8) (bs : List UInt8) :
    (wasmSection tag bs).length = wasmSectionSize bs.length := by
  simp only [wasmSection, wasmSectionSize, List.length_cons, List.length_append]
  omega

private theorem wasmInsns_length (ops : List Wasm128Insn) :
    (ops.flatMap wasmInsnBytes).length = (ops.map wasmInsnSize).sum := by
  induction ops with
  | nil => rfl
  | cons i rest ih =>
    have hi : (wasmInsnBytes i).length = wasmInsnSize i := by cases i <;> rfl
    simp only [List.flatMap_cons, List.length_append, hi, ih, List.map_cons, List.sum_cons]

theorem emitWasmBinaryModule_length_eq (insns : List Wasm128Insn) (pages : Nat) :
    (emitWasmBinaryModule insns pages).length = wasmBinaryModuleLength insns pages := by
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
