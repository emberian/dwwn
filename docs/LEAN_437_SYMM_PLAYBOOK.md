# Lean 4.37 `SymM`, `cbv`, & `grind => bv_decide` Playbook

> **Audience:** All proof and systems engineers authoring Lean `v4.37.1` modules in `dwwn` (`Aurora.*`, `Aul4.*`).  
> **Reference Implementation:** [`Aurora/Tactic/SymWp.lean`](../Aurora/Tactic/SymWp.lean) (`lean_lib «AuroraSymWp»`).  
> **Trust Policy:** [`Aurora/Gate/NoScar.lean`](../Aurora/Gate/NoScar.lean) & [`Aurora/LintMain.lean`](../Aurora/LintMain.lean) (`0 sorryAx`, `0` custom `axiom`, `0` compiler-trust hooks in core libraries).

---

## 1. Quick-Dispatch Decision Table (Lean `v4.37.1`)

| Proof Shape | Use This Tactic / API | Kernel Axioms | When NOT to Use |
|---|---|---|---|
| **Congruence + BitVec arithmetic** (uninterpreted lookups, PTE/TLB tables + masks/shifts) | `grind => bv_decide` (`aurora_grind_bv`) | `propext, Classical.choice, Quot.sound, Lean.ofReduceBool, Lean.trustCompiler` | Core `aurora-lint`-gated library modules (compiler-trust hooks are rejected by `NoScar`). Use for tactic labs, fast counterexample hunting, or isolated BV specs. |
| **Structure / Enum bit-blasting** without unfolding unrelated records | `bv_decide types [MyStruct]` (`aurora_bv types [...]`) | Same as `bv_decide` (`Lean.ofReduceBool`) | Always tag `MyStruct` with `@[ext]` and list only the structures/enums that need flattening. |
| **Multi-subgoal BV preprocessing** in one `grind`/`sym` session | `grind => bv_decide_push; ...; bv_decide` | Same as `bv_decide` | Note: `bv_decide_push` caches context-independent preprocessing only (no `types [...]` clause). |
| **Symbolic execution / VC generation** over large shared contexts | `Lean.Meta.Sym.SymM` + `Lean.Meta.Grind.Goal` (`aurora_sym_vc`) or `sym =>` | `propext, Classical.choice, Quot.sound` (`0` compiler trust) | Never call `revert`/`clear` inside `SymM` (contexts grow monotonically for O(1) `maxFVar` checks). |
| **Proof-producing evaluation** of recursive/WF defs without compiler trust | `cbv`, `decide_cbv`, or `sym => cbv` | `propext, Classical.choice, Quot.sound` (`0` compiler trust) | Avoid on giant byte lists (`> 4 KiB`); use symbolic length/count lemmas instead. |
| **Pure zero-choice executable / arithmetic proofs** (`verify_executable`) | Structural recursion + `Nat.*` lemmas + `BitVec.eq_of_toNat_eq` + `decide` (small ground terms) | **`⊆ {propext, Quot.sound}` (`0 Classical.choice`, `0` compiler trust!)** | Avoid `omega`, `grind`, `cbv`, and `Nat.bitwise`/`BitVec.xor` when `0 Classical.choice` is required (see §4). |

---

## 2. `SymM` & `Lean.Meta.Sym.Grind` (Symbolic Simulation Engine)

Lean `v4.37.1` ships `Lean.Meta.Sym` (`SymM`) and `Lean.Meta.Sym.Grind` specifically to replace slow `MetaM` tactic loops in VC generators:

- **Monotone local contexts (`maxFVar`):** `SymM` forbids `revert`/`clear`, replacing O(n log n) `LocalContext.isSubPrefixOf` traversals with O(1) maximal free-variable hash lookups.
- **Maximal sharing (`AlphaShareCommon`):** All expressions are hash-consed; `inferType`, `getLevel`, and `isDefEqI` are pointer-keyed.
- **Shared E-graph across VCs (`Grind.Goal`):** Internalize shared hypotheses once (`Goal.internalizeAll`), branch via `Goal.apply` / `Goal.simp`, and discharge leaves via `Goal.grind` (see `Aurora.Tactic.SymWp.runSymVc`):
  ```lean
  let params ← Grind.mkDefaultParams {}
  Grind.GrindM.run (params := params) do
    let goal ← Grind.mkGoal mvarId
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
   - Tag packed machine words/capabilities with `@[ext]` (e.g., `CapGuard64`), then pass `types [CapGuard64]` so `bv_decide` splits only those structures/enums without exploding unrelated ambient records.
4. **Incremental Preprocessing (`bv_decide_push`):**
   - Inside `grind =>` or `sym =>`, run `bv_decide_push` before splitting into sibling bitvector goals to cache context-independent normalization across subsequent `bv_decide` calls.

---

## 4. Zero-Choice `BitVec` & Arithmetic Idioms (Verified Empirically on Lean `v4.37.1`)

Checked directly via `Lean.collectAxioms` (`#aurora_assert_zero_choice` in `Aurora/Tactic/SymWp.lean`):

| Construct in Lean `v4.37.1` | Introduces `Classical.choice`? | Zero-Choice Alternative (`verify_executable`) |
|---|---|---|
| `Nat.bitwise`, `Nat.xor`, `BitVec.xor` (`^^^`) | **YES** (even the definition `Nat.bitwise`!) | Structural width-indexed `natXorFuel` + `bvXor` (`BitVec.ofNat`, `Nat.mod`, `Nat.div`), proved via `BitVec.eq_of_toNat_eq` (`0` axioms!). |
| `omega`, `grind`, `cbv`, `ac_rfl`, `by_cases`, `beq_self_eq_true` (via `Lean.Grind.instIsPreorderNat`), `Nat.sqrt_le`, `String.toList` | **YES** | Pattern-match on `Nat` (`match n with \| 0 => ... \| m + 1 => ...`) or `cases h : decide P`, structural `isqrtBin`, explicit `Nat.mul_assoc`/`Nat.mul_comm`, and `decide` on small closed terms. |
| `ext` on structures containing `BitVec` fields | **Often** (greedily fires `BitVec.eq_of_getElem_eq`) | Apply the structure's `.ext` explicitly (`apply Ext3Word192.ext`), then discharge each `BitVec` limb via `BitVec.eq_of_toNat_eq`. |
| `Nat.div`, `Nat.sqrt`, `Nat.log2`, `BitVec.add/sub/mul` | **NO (`0` axioms!)** | Safe directly inside zero-choice executable specs (`Aurora.Proof.Soundcalc`). |

Always guard zero-choice claims with `#aurora_assert_zero_choice My.Theorem` (or `aurora-lint`) so axiom drift is caught at compile time.

---

## 5. Banned LLM Proof Anti-Patterns

1. **No `simp`-soup:** Never emit giant unfocused `simp [a, b, c, d, ...]` chains that silently break on toolchain bumps and hide exponential backtracking. Use `simp only [...]`, `dsimp only`, `rw`, or a dedicated `register_sym_simp` pass.
2. **No blind `decide +kernel` on large lists/byte arrays:** Kernel-reducing a `List UInt8` of hundreds of kilobytes explodes RAM and build time (e.g., `32 GB` / `> 10 min` for one format bound). Prove a **symbolic length/count theorem** (`encode_length_eq`) instead, and restrict `decide` to compact arithmetic/table checks (`< 200 ms`).
3. **No `native_decide` in core libraries:** `native_decide` injects `Lean.ofReduceBool` / `Lean.trustCompiler`, failing `NoScar` and `aurora-lint`. Use kernel `decide` (with `set_option exponentiation.threshold` when needed for large `Nat` powers) or algebraic proofs.
4. **No `try` error-masking:** Never write `try simp; try omega; ...` that silently leaves broken/partial states or hides dead branches. Every tactic step must be deterministic and fail loudly when its invariant breaks.
5. **No `Lean.*` imports in library modules:** Keep tactics and metaprograms (`public meta import Lean`) isolated in `Aurora/Tactic/*` (`lean_lib «AuroraSymWp»`), never imported by `Aurora.lean` or `Aul4.lean`.
