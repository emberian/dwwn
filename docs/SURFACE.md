# Writing checked Aurora programs

Import `Aurora.Surface.ProgramSyntax` to use `aurora%` and `aurora_cam%`. Import
`Aurora.Surface.Core` for the verifier compilers and proofs. The combined
`Aurora.Surface.Elab` module also provides the specification and refinement commands.

```lean
import Aurora.Surface.ProgramSyntax
import Aurora.Surface.Core

open Aurora.Core Aurora.Core.Syntax Aurora.Surface.Core

def exampleProtocol : Term stdAlgSig [] [] 3 5 (.alg .gf2_64) .pub :=
  aurora%[3] {
    squeeze_challenge[gf64, 10] c : lin =>
    commit[local, 11] first : lin pub gf64 := c;
    squeeze_challenge[gf64, 12] d : lin =>
    ret ((read_cell first) +r d)
  }
```

The optional entry phase defaults to zero. The two challenges move this
program from phase 3 to 5. Each squeeze first absorbs the supplied tag
through a public unit commitment. The intervening cell belongs to phase 4.
See [the transcript and cursor test](../Aurora/Surface/ProgramExamples.lean).

The elaborator resolves names, checks resource splits, and emits a Lean
constructor tree. Use `#print exampleProtocol` to inspect it. Ambient
parameters appear in declaration order in Φ. Graded local variables live in Δ.
Names in scope cannot be rebound.

## Supported forms and refusal cases

Choose the consumer before writing a program. A term can elaborate successfully and still fall outside a compiler’s input language.

| Interface | Supported example | Refusal or limit |
|---|---|---|
| [`aurora%`](../Aurora/Surface/ProgramSyntax.lean) | Typed bindings, public loop state, capability effects and phased challenges | Hidden loop state or dropping an exact ticket on one branch |
| [`#aurora_refine`](../Aurora/Surface/Elab.lean) | Static entailment or closed `impl` with loads, stores, mux and simple park/fill via `auto_li` (loop invariants via `checkBodyWithLoops` / `checkProgWithLoops` in [`ProgRefine`](../Aurora/Lithium/ProgRefine.lean)) | The automatic `auto_li` command passes `loops := []` and refuses transcript effects, sensory cells and `parkCutExpected`; use `checkBodyWithLoops` / `checkProgWithLoops` to supply `LoopSpec` invariants. A named hole leaves an obligation open. |
| [`aurora_cam%`](../Aurora/Surface/CamLower.lean) | Annotated arena inspection and closed public `CamWordTerm` evaluation | General effectful protocols need scoped quotation for identity. Some binding grades disappear in this projection. |
| [Word verifier](../Aurora/Surface/VerifierCompile.lean) | Public Word64 arithmetic with sufficient meter | Variable XOR and field arithmetic |
| [WitnessVerifier](../Aurora/Surface/WitnessVerifier.lean) | Word64 Φ, hidden Word64 result, empty Δ, phase 0 → 0 and a committed auxiliary input | Unused or directly returned hidden words, missing or extra inputs |
| [OpticVerifier](../Aurora/Surface/OpticVerifier.lean) | Homogeneous ring `ret`, `letNeed`, `letPhi` and commitments, or `lowerWord` for wrapping arithmetic | Mixed regimes, variable bitwise operations and unsupported effects |
| [TacCertCut](../Aurora/Surface/TacCertCut.lean) | `checkGoalBoundCertCut` on an arena goal, using explicit LRAT/RUP, Farkas, Gröbner or congruence-closure evidence, or enumeration for integer MBPs | A different handle gives `goalHandleMismatch`. Repeated-variable MBPs and enumeration beyond fuel fail. |

[Program examples](../Aurora/Surface/ProgramExamples.lean), [refinement and rejection cases](../Aurora/Surface/Examples.lean) and [optic checks](../Aurora/Surface/OpticSelfTest.lean) exercise these paths. [`elabSurfTermAt_admitted`](../Aurora/Surface/TermElab.lean) proves the entry phase and exact bindings on success, plus information-flow safety for public results. The program can still trap.

For tactic replay, import `Aurora.Surface.TacCertCut`. `goalBoundCertCut_sound`
recovers the requested handle and a decoded `DomainGoal` satisfying `Holds`.
The four [Lithium payloads](../Aurora/Lithium/Judges.lean) use kernel-only
checking. `.enumerate` instead compares two read-once integer schedules on
the Boolean cube. `mbp_equiv_sound` also yields equality of their multilinear
extensions. Enumeration costs grow exponentially with the input count.

`tacCheck` sends `.reflect` through the goal-bound checker. Ordinary term
proofs go through `TacContext.finish`, which reads back the interned term
and calls `checkCore`. `tacSynth` also checks the inferred result.
`checkRootedAt_sound` needs `RootedRulesSound` and successful rooted
and goal-bound replay for the same payload.

## Sharing an expression

```lean
def inferredSquare :
    Term stdAlgSig [(.alg .gf2_64, .pub), (.alg .gf2_64, .pub)] [] 0 0 (.alg .gf2_64) .pub :=
  aurora% (x : pub gf64, y : pub gf64) { let s := x +r y; ret (s *r s) }
```

The initializer determines the type and secrecy of `s`. Reading it twice
makes this equivalent to `need s : omega pub gf64 := x +r y;`. A single
read infers `lin`. Dropping an ordinary value infers `omega`. An exact
type such as `co_cut` always gets `lin_exact`, and every branch must use
it once. Use `let_phi` to bind a public computation with effects.

## Compiling a scalar optic

`Aurora.Surface.OpticVerifier` lowers homogeneous ring arithmetic to CSR.
For the example above, use the ring from the same signature.

```lean
open Aurora.Surface.OpticVerifier

def squareOptic := do
  let g ← lowerTerm (S := stdAlgSig) .gf2_64 inferredSquare
  toCompiledOptic GF2_64.ringModel g
```

Use `lowerWord` for wrapping 64-bit addition, subtraction and multiplication.
Use `compileSurfOptic` for a named `SurfTerm` and a parameter scope. Mixed
regimes, bitwise operations and unhandled effects return `none`.

Inputs are Φ parameters followed by live Δ entries and one fresh pad for
each hidden or nonlocal commitment, in execution order. Output zero is
the result. The remaining ordinary outputs are the commitment values,
additively masked where a pad is required. These are scalar projections
of the program. They do not encode the transcript.

Keep the raw forward evaluation private. Its suffix contains the operands
of multiplication gates. For a hidden transfer, use `maskedForward` with
a separate `DeltaEnv (padContext a n)` where `n = opt.residualCount`.
Give `maskedReverse` the sealed suffix, output cotangents and the receiver's
matching pads. Supply independent uniform pads on every run. The type
checker prevents spending a slot twice inside a term. It cannot detect
identical values supplied in distinct slots or across runs.

`compileSurfOptic_sound` gives a monogamous graph and the dot-product identity
`⟨q, J dx⟩ = ⟨Jᵀ q, dx⟩` after successful compilation, forward, tangent and
reverse runs with matching dimensions. `masked_vjp_duality` uses matching
pads. `lowerExpr_evalExpr_agrees`, `lowerTerm_evalSem_agrees`,
`lowerWord_evalSem_agrees` and `lowerSurfTerm_evalSem_agrees` prove forward
value and commitment-port agreement between `evalSem` and `evalCsrDag`.

## Working with values and effects

* Use `let_pair (x : lin, y : lin) := p;` when you need both components.
  `fst(p)` and `snd(p)` discard the other component, so its type must permit
  weakening. `case_sum` handles both constructors of a runtime sum.
* A `theta_loop[fuel,stride]` step returns `inl` to continue or `inr` to exit.
  The exit starts at the end of the entire phase reservation, even on an
  early exit. Exhausting fuel traps. The state is public because termination
  is observable.
* `scale(-3, x)` uses the integer image in the active ring. In binary
  fields only parity matters. `gf64_scale(3#64, x)` uses polynomial-basis
  bits. `bridge_cut` embeds the same input word in two regimes.
* `cap_check[7,7](c, a, 8, write)` checks permissions without touching
  memory or spending memory meter. The bank and space must agree. Use
  `cap_store` and `cap_load` for actual writes and reads. Addresses can
  use `word_to_addr` and `addr_offset`.
* A parked `expect := e` must denote a closed value. The elaborator stores
  both the value and its canonical words. A mismatched plug traps.

## Choosing an execution path

| Goal | Entry point | Contract |
| --- | --- | --- |
| Run a typed term | `evalSem` | Returns the outcome, final machine state and observations. |
| Inspect an annotated graph | `aurora_cam% { ret 42#64 }` | Returns `Option (HomoiconicArena × CamHandle)`. The root can reuse an existing slot. |
| Run closed public word arithmetic | `evalHomoiconicArena` | `internTermToCam_eval` covers pure word operations, sharing, persistent bindings and register reads. |
| Preserve an open public protocol | `quotePublicTerm` and `ArenaDecoder.runPublic` | The scoped representation includes the derivation and phase interval. `quotePublicTerm_sound` covers effects and traps given sufficient decoding budget. |
| Verify a public return word | `compileWordVerifier` | For every successful compilation and sufficient initial meter, acceptance is equivalent to the source returning the claim. |
| Check an auxiliary assignment | `compileWitnessVerifier` | Pass public words and opened auxiliary words separately to `evalWitnessVerifier`. Invalid arities fail. |

Use the annotated graph for execution or inspection within its scope.
Use the scoped representation for protocol identity and readback.
The scoped representation is the code of a program. The other two are
computed from it. `cam_run_eq_code_run` shows that the arena evaluator on
the annotated graph and `runPublic` on the code handle return the same
outcome and observations on the executable word fragment. `wordImageAt`
is the word projection of the program a code handle stores, and
`code_handles_same_word` turns a conversion tape between two word images,
replayed over the interning arena that holds them, into equality of the
words the two code handles return.
`internSurfToCam` validates an existing arena before extending it.
The lower-level `internTermToCam` assumes a valid base. On a valid result,
`rootHidden?` reads the packed bit in constant time. A clear bit guarantees
that varying hidden inputs preserves the complete execution, as proved by
`clearRoot_noninterference`.

### Updating an existing program

* Replace uses of the old `CamLoweringResult.abt` and `.summary` fields
  with a match on the returned arena and handle. The index into
  `arena.summaries` is `handle.toNat`. Use `termCamTree` for structural
  inspection before allocation. Free names must resolve in the supplied scope.
* To bind a loaded word, write `cap_load[7,7](cap(1,7,1), addr(0), 8) => x : lin;`.
  Use `cap_store` for the former write-with-value shorthand. Permission
  checks take only the mode, without a value or result binder.
* `elabSurfTerm` starts at phase zero. Call `elabSurfTermAt` for a different
  entry phase and use the result's `pIn`, `pOut` and `term` fields.
  A public result must pass both `exactBindings` and `isIfcSafe`.
  A hidden commitment requires `blinded` or `da`.

## Checking a witness

[The native examples](../Aurora/Surface/Examples.lean) include a square
relation in the wrapping 64-bit ring. The statement is public and the
prover supplies the root independently.

```lean
import Aurora.Surface.Examples
open Aurora.Surface.Examples

#eval checkSquare 49 [7]  -- true
#eval checkSquare 49 [8]  -- false
#eval checkSquare 49 []   -- false
#check checkSquare_eq
```

Each auxiliary input must occur under a nonlocal hidden commitment and
have an emitted load. A load alone cannot establish dependence of the
result on the input. `compileWitnessVerifier_exists_iff` fixes the public
words. Given successful compilation and initial meter at least the requested
budget, some auxiliary assignment verifies iff some matching Φ environment
makes the source return the claim. Authentication and hiding need a protocol.

Both compilers target the arithmetic wire language. They support addition,
subtraction, multiplication, bindings, committed cell reads and statically
resolved memory forwarding. Unsupported forms return `none`, including
variable bitwise operations and field arithmetic. The projection counts
expression occurrences before interning. Long chains of repeated squaring
can therefore exceed the arena budget even if the final graph is small.

The C99 and Wasm theorems cover the backend execution models. In rendered
code the C function returns **0** on acceptance and the Wasm export returns
**1**. Both use inputs in Φ order.

## Proving a state change

Use `#aurora_refine` for a standalone obligation or `refine` inside a module.
[`checkProg_sound`](../Aurora/Lithium/ProgRefine.lean) proves a `ProgHoare`:
a statement about `evalSem` of the elaborated body, for every machine whose
owned heap satisfies the precondition and every disjoint frame. The check is
[symbolic execution](../Aurora/Lithium/SymExec.lean) of the elaborated term.
For contracts over variables or with loops, use
[`lithiumCheck`](../Aurora/Lithium/Verify.lean) directly.

An `impl` block uses the same closed program syntax as `aurora%`. Here the
caller owns 40, the program returns the word it loaded as `var_at(0)`, and the
store must establish 42. The target inherits its cell contract from `Value`.

```lean
import Aurora.Surface.Elab

#aurora_module Cell {
  spec Value := owns_bank_anchor 1 [3] 42;
  spec Update [deps := [Value]] := emp;
  refine AddTwo
    owns (owns_bank_anchor 1 [3] 40) requires emp
    ensures (pure_expr_eq(var_at(0) + 2, 42))
    refines [Update]
    impl {
      cap_load[1,1](cap(3,1,1), addr(24), 8) => w : omega;
      cap_store[1,1](cap(3,1,3), addr(24), w +64 2#64, 8);
      ret w
    } by auto_li 64
}

#check Cell.AddTwo.hoare
#check Cell.valid

#aurora_patch_module Cell as NextCell {
  override spec Value := owns_bank_anchor 1 [3] 43
}

example : NextCell.AddTwo.status.deadSupports = [1] := rfl
```

The checker visits each reachable spec once. Changing `Value` blocks
`AddTwo` through its dependency on `Update`. Unaffected proofs survive the
patch. `NextCell.valid` covers the rows that remain discharged. Check the
status of a specific row before using it. For implementation edits use
`replaceProgram` or `patchProgramById` so a changed body reopens its proof
even if its digest collides.

- Omit `impl` for a static entailment. To leave a hole, write `by ?pending`.
  Supply a Lean proof with `SemanticOutlineProof` and `fillHoleWithProof`.
  The [semantic hole example](../Aurora/Lithium/ObligationCone.lean)
  forwards a wand that automatic precondition synthesis cannot construct.
- `auto_li` checks both branches of a mux. Increase its budget for larger
  postconditions. The budget is also the meter the program may use. With an
  `impl`, `var_at(i)` is word `i` of the returned value. Unbound pure
  variables stay universally quantified.
- `owns_anchor` and `holds_sensory` use bank zero. The capability bank
  must match the memory space. With an `impl`, an anchor path is the radix
  path of the word index, so `[3]` is address 24, and the path of slot `i` is
  `slotPath i`, so slot 7 is `[0, 7]` and slot 8 is `[0, 8, 1]`.
- Parking turns `owns_soon` into `owns_parked`, and a fill turns that into
  `owns_lease`. A program cannot free the slot again: the evaluator does not
  advance generations, the kernel does. See
  [the handoff example](../Aurora/Surface/Examples.lean) and
  [`renewal_needs_the_kernel`](../Aurora/Lithium/ProgOutline.lean).
- `ProgHoare` includes the meter, the memory the run leaves behind and the
  frame. Unsupported program forms fail automatic checking.
