# Lean 4.37 `SymM`, `cbv`, & `grind => bv_decide` Playbook

> **Audience:** All proof and systems engineers authoring Lean `v4.37.1` modules in `dwwn` (`Aurora.*`, `Aul4.*`).  
> **Reference Implementation:** [`Aurora/Tactic/SymWp.lean`](../Aurora/Tactic/SymWp.lean) (`lean_lib «AuroraSymWp»`).  
> **Trust Policy:** [`Aurora/Gate/NoScar.lean`](../Aurora/Gate/NoScar.lean) & [`Aurora/LintMain.lean`](../Aurora/LintMain.lean) (`0 sorryAx`, `0` custom `axiom`, `0` compiler-trust hooks in core libraries).

---

## 1. Choose the target and the proof method

The [Lake configuration](../lakefile.lean) gives `AuroraSymWp` its own roots,
`Aurora.Tactic.SymWp` and [`Aurora.Tactic.SymWpClients`](../Aurora/Tactic/SymWpClients.lean).
The library and audit runner import the pure clients. Only the tactic
module imports Lean meta code. It imports the clients for diagnostic
replay and declaration checks.
Use `AuroraSurface` for hosted programs and the [supported-form matrix](SURFACE.md).

| Goal | Entry point | Limit |
|---|---|---|
| Shared context or conjunction | `aurora_sym_vc` introduces and internalizes a Grind goal. `aurora_fork_vcs` shares context across supported branches. | Neither constructs a program WP from arbitrary syntax. |
| Local spatial contract | `aurora_spatial_vc [defs]` applies spatial rules and simplifies leaves. See `readOrDefault_wp` and `selection_emitted`. | A successful load still needs read permission and meter. |
| Bitvector diagnosis | `aurora_grind_bv` or `aurora_bv types [...]` | Solver proofs can carry compiler-trust dependencies. `aurora_check_bv` discards diagnostic state and requires an independent proof. |
| Recursive evaluation | `cbv`, `decide_cbv` or `sym => cbv` | Use symbolic length equations for large serialized buffers. |
| Strict constructive export | Structural recursion, explicit arithmetic and `BitVec.eq_of_toNat_eq` | Audit the resulting declaration, including its dependencies. |
| Domain certificate | [TacCertCut](../Aurora/Surface/TacCertCut.lean) checks matching goal handles and decoded claims. Use a Lithium payload or `.enumerate` for read-once integer MBPs. | A solved Grind goal alone supplies no replay evidence. MBP enumeration must fit fuel. |

---

## 2. `SymM` & `Lean.Meta.Sym.Grind` (Symbolic Simulation Engine)

Lean `v4.37.1` ships `Lean.Meta.Sym` (`SymM`) and `Lean.Meta.Sym.Grind` specifically to replace slow `MetaM` tactic loops in VC generators:

- **Monotone local contexts (`maxFVar`):** `SymM` forbids `revert`/`clear`, replacing O(n log n) `LocalContext.isSubPrefixOf` traversals with O(1) maximal free-variable hash lookups.
- **Maximal sharing (`AlphaShareCommon`):** All expressions are hash-consed; `inferType`, `getLevel`, and `isDefEqI` are pointer-keyed.
- **Shared E-graph across VCs (`Grind.Goal`):** Internalize shared hypotheses once (`Goal.internalizeAll`), branch via `Goal.apply` / `Goal.simp`, and discharge leaves via `Goal.grind` (see `Aurora.Tactic.SymWp.runSymVc`):
  ```lean
  let params ← Grind.mkDefaultParams {}
  Grind.GrindM.run (params := params) do
    let shared ← Sym.preprocessMVar mvarId
    let goal ← Grind.mkGoalCore shared
    let .goal _ goal ← Grind.Goal.intros goal #[] (hygienic := true) | ...
    let goal ← Grind.Goal.internalizeAll goal
    let .closed ← Grind.Goal.grind goal | ...
  ```
- **Interactive `sym =>` mode & named `Sym.simp` sets:**
  - Available sub-tactics inside `sym =>`: `intro`, `intros`, `apply`, `internalize`, `internalize_all`, `by_contra`, `simp [variant] [thms]`, `dsimp`, `cbv`, `lift_lets`, `let_to_have`, `bv_normalize`, `bv_decide`, `bv_decide_push`, `finish`.
  - Register reusable structural simplifier pipelines with `register_sym_simp myPass where pre := ...; post := ground >> rewrite [thms] with self; discharger := grind`.
  - Avoid `sym => rw [...]` in bulk loops—it bypasses maximal sharing; use `simp`/`dsimp` variants for bulk normalization.

---

## 3. `cbv`, `grind => bv_decide`, `types [...]`, & `bv_decide_push`

1. **Call-by-Value Propositional Reduction (`cbv` / `decide_cbv`):**
   - `cbv` (standalone, `cbv at h`, `conv => cbv`, or `sym => cbv`) unfolds definitions propositionally along call-by-value order using `@[cbv_eval]` rules, equation theorems, and matcher reduction—working even on well-founded recursive functions with **zero** `Lean.ofReduceBool` trust.
   - Pin opaque abstractions with `@[cbv_opaque]` and supply custom algebraic short-circuits via `@[cbv_eval]` (or `@[cbv_eval ←]`).
2. **Congruence + Bit-Blasting (`grind => bv_decide`):**
   - Standalone `bv_decide` treats uninterpreted applications like `pteLookup (va1 >>> 12)` and `pteLookup (va2 >>> 12)` as unrelated variables unless equality is explicitly pushed.
   - `grind => bv_decide` (`aurora_grind_bv`) runs `grind`'s E-graph congruence closure first, propagates deduced equalities into the bitvector problem, and invokes CaDiCaL + LRAT checking.
3. **Structure-Pinned Bit-Blasting (`bv_decide types [T₁, ...]`):**
   - Use `types [...]` for records with bitvector fields and an extensionality lemma.
     For `CapVal`, isolate the `UInt8` rights calculation and preserve the full
     natural-number guard and node identity. See `attenuate_sound`.
4. **Incremental Preprocessing (`bv_decide_push`):**
   - Inside `grind =>` or `sym =>`, run `bv_decide_push` before splitting into sibling bitvector goals to cache context-independent normalization across subsequent `bv_decide` calls.

---

## 4. Auditing exported proofs

Inspect the resulting declaration with `Lean.collectAxioms`.
`aurora_checked` requires the diagnostic to close its goal before restoring
state and replaying a separate proof. The replay has its own dependencies.
`#aurora_assert_zero_choice` checks the four signature-polymorphic spatial
proofs, page aliases, guard traversal, and the pure interrupt and retry
postconditions. The executable IPC triples additionally use `stdAlgSig`
and the spatial compiler, which carry transitive choice dependencies.

For a strict proof, prefer the [bounded XOR implementation](../Aurora/Prelude/BoundedXor.lean),
explicit `Nat` identities and `BitVec.eq_of_toNat_eq`. Apply a structure’s
extensionality lemma directly before reducing individual limbs. Broad
automation and bitwise helpers can bring in choice through dependencies.
For core exports, run `aurora-lint --no-choice M` on the relevant library
module. The [whole-project policy](../foundations/06-oplss-hypermechanization-and-lean-monorepo.md)
separately checks the executable manifest.

---

## 5. Banned LLM Proof Anti-Patterns

1. **No `simp`-soup:** Never emit giant unfocused `simp [a, b, c, d, ...]` chains that silently break on toolchain bumps and hide exponential backtracking. Use `simp only [...]`, `dsimp only`, `rw`, or a dedicated `register_sym_simp` pass.
2. **No blind `decide +kernel` on large lists/byte arrays:** Kernel-reducing a `List UInt8` of hundreds of kilobytes explodes RAM and build time (e.g., `32 GB` / `> 10 min` for one format bound). Prove a **symbolic length/count theorem** (such as `encodeEnvelopeWords_length_eq`) instead, and restrict `decide` to compact arithmetic/table checks (`< 200 ms`).
3. **No `native_decide` in core libraries:** `native_decide` injects `Lean.ofReduceBool` / `Lean.trustCompiler`, failing `NoScar` and `aurora-lint`. Use kernel `decide` (with `set_option exponentiation.threshold` when needed for large `Nat` powers) or algebraic proofs.
4. **No `try` error-masking:** Never write `try simp; try omega; ...` that silently leaves broken/partial states or hides dead branches. Every tactic step must be deterministic and fail loudly when its invariant breaks.
5. **Keep dependency direction explicit.** Core libraries must remain independent of `AuroraSymWp` and the hosted `AuroraSurface` elaborator.
