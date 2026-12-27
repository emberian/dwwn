module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.LintMain.Checks

/-!
# `Aurora.LintMain` — Whole-Environment Trust-Base, Constructivity, Anti-Goodhart, & Witness Linter

Standalone post-build auditor (`aurora-lint`) dynamically importing `Aurora` and `Aul4` with
`importAll := true` and inspecting `env.setExporting false` (so private declarations in
`.olean.private` are checked alongside public exports).

Enforces four mechanical gates across every declaration in `Aurora.*` and `Aul4.*` (excluding
`Aurora.LintMain`):
1. **Zero Trust Bypasses**: `0 sorryAx`, `0` custom `axiom`s, `0 Lean.ofReduceBool`/`ofReduceNat`/
   `trustCompiler`, `0 unsafe`, `0 partial` (unless allowlisted), `0` unpinned
   `extern`/`implemented_by`/`csimp`/`init`/`export`, and `0` `Lean.*` imports in library modules.
2. **Two-Stratum Constructivity**: `Prop` theorems have kernel axioms
   `⊆ {propext, Classical.choice, Quot.sound}`; non-`Prop` `Type`-valued user `def`s satisfy
   `!Lean.isNoncomputable env name`.
3. **Anti-Vacuity & Anti-Sticker Gate**: rejects theorems with `True` conclusion,
   `False`/`Empty`/`PEmpty` premise, `True.intro` body, direct lambda-binder projection
   `fun x .. => x`, and public theorems whose type references zero `Aurora.*`/`Aul4.*` constants.
4. **`dragons-net` Unwitnessed-Premise Gate**: every `Aurora.*`/`Aul4.*`-defined `Prop` predicate
   assumed as a top-level premise of any theorem must be established in the conclusion of at least
   one closed non-schematic witness declaration.

Executable roots are checked for transitive choice in every audited module.
Use `--strict-telescopes` before other flags to require one closed declaration
establishing each conjunction of project premises at a shared instantiation.
Run `aurora-lint --modules M ...` to check the full import closure of selected library roots.
Use `--no-choice M ...` to additionally reject transitive Classical.choice in
every export of the specified modules. `--no-choice --namespace N M ...` selects
every export below namespace N across M and its imports. Both forms fail if
nothing matches. The normal four gates still check the full import closure.
The default whole-project check also rejects orphan source files outside its import closure.
Run `aurora-lint --self-test` to check both rejection and acceptance cases.
-/

public section
open Lean
namespace Aurora.Lint

structure AuditStats where
  choiceChecked : Nat := 0
  modules       : Nat := 0
  totalDecls    : Nat := 0
  userTheorems  : Nat := 0
  userTypeDefs  : Nat := 0
  recHelpers    : Nat := 0
  errors        : Array String := #[]
  report        : Array String := #[]
  /-- Findings attributed to a declaration, and the premise gate's tables. -/
  findings      : Array (Name × String) := #[]
  gate          : Shape.GateResult := {}

/-- Run every whole-environment gate on `env` (automatically switching to `env.setExporting false`). -/
def auditEnvironment (env : Environment) (checkModuleImports : Bool := true)
    (strict : Array Name := #[]) (ns : Option Name := none)
    (opts : Shape.Opts := {}) (executables : Array Name := #[]) : IO AuditStats := do
  let fullEnv := env.setExporting false
  let isOurs := inOurs fullEnv
  let decls : Array (Name × ConstantInfo) := fullEnv.constants.fold
    (fun acc name info => if isOurs name then acc.push (name, info) else acc) #[]
  -- Adding roots cannot change any other root's outgoing edges. One reverse
  -- traversal now covers both the manifest and the optional export selection.
  let graph := reachable fullEnv (decls.map (·.1) ++ executables)
  let users := reverseDependencies graph
  let bad := tainted fullEnv graph users
  let paths := if strict.isEmpty && executables.isEmpty then {} else choicePaths users
  let (choiceChecked, choiceErrors) :=
    if strict.isEmpty then (0, #[]) else auditChoice fullEnv graph paths strict ns
  let mut errors := choiceErrors ++ auditExecutables fullEnv executables paths
  let mut modCount := 0

  if checkModuleImports then
    for h : idx in [0:fullEnv.header.moduleNames.size] do
      let modName := fullEnv.header.moduleNames[idx]
      if isTargetModule modName then
        modCount := modCount + 1
        let data := fullEnv.header.moduleData[idx]!
        for imp in data.imports do
          if imp.module == `Lean || imp.module.getRoot == `Lean then
            errors := errors.push s!"forbidden Lean import: library module {modName} imports {imp.module}"
        for entry in Compiler.CSimp.ext.ext.getModuleEntries fullEnv idx do
          let e := match entry with
            | .global e | .scoped _ e => e
          unless csimpAllowlist.contains (modName, e.thmName, e.fromDeclName, e.toDeclName) do
            errors := errors.push s!"unpinned csimp theorem: {e.thmName} (in {modName})"

  let mut userTheorems := 0
  let mut userTypeDefs := 0
  let mut recHelpers := 0
  let mut findings : Array (Name × String) := #[]

  for (name, info) in decls do
    let disp := privateToUserName name
    let isAuto := isAutoGeneratedDecl fullEnv name

    -- Gate 1: Zero Trust Bypasses (applies to every declaration, public or private)
    if info matches .axiomInfo _ then
      errors := errors.push s!"custom axiom declared: {disp}"

    if (Compiler.isUnsafeRecName? name).isSome then
      if isRecursionHelper fullEnv name info then
        recHelpers := recHelpers + 1
      else
        errors := errors.push s!"hand-written unsafe recursion helper: {disp}"
    else if isCtorIdxImpl fullEnv name then
      pure ()
    else
      if info.isUnsafe then
        errors := errors.push s!"unsafe declaration: {disp}"
      if isPartialDef fullEnv name info || info matches .defnInfo { safety := .partial, .. } then
        unless partialAllowlist.contains name || partialAllowlist.contains disp do
          errors := errors.push s!"partial definition: {disp}"

    if let some impl := Compiler.getImplementedBy? fullEnv name then
      unless isCtorIdxImplementedBy fullEnv name impl ||
          implementedByAllowlist.contains name || implementedByAllowlist.contains disp do
        errors := errors.push s!"unpinned implemented_by {impl}: {disp}"
    if isExtern fullEnv name then
      unless externAllowlist.contains name || externAllowlist.contains disp do
        errors := errors.push s!"unpinned extern declaration: {disp}"
    if hasInitAttr fullEnv name || isIOUnitInitFn fullEnv name then
      errors := errors.push s!"forbidden initializer: {disp}"
    if let some sym := getExportNameFor? fullEnv name then
      errors := errors.push s!"unpinned export {sym}: {disp}"

    if bad.contains name && !(info matches .axiomInfo _) then
      let axs := forbiddenAxiomsOf fullEnv graph bad name |>.toList.map toString
      errors := errors.push s!"forbidden axiom/trust hook on {disp}: {", ".intercalate axs}"

    -- Gate 2: Two-Stratum Constructivity (`!Lean.isNoncomputable` on non-Prop `Type`-valued user defs)
    if !isAuto then
      match info with
      | .defnInfo _ =>
        let (_, concl) := telescope info.type
        if !concl.isProp then
          userTypeDefs := userTypeDefs + 1
          if Lean.isNoncomputable fullEnv name then
            errors := errors.push s!"noncomputable Type definition: {disp}"
      | .opaqueInfo _ =>
        let (_, concl) := telescope info.type
        if !concl.isProp && !isPartialDef fullEnv name info then
          userTypeDefs := userTypeDefs + 1
          if Lean.isNoncomputable fullEnv name then
            errors := errors.push s!"noncomputable opaque Type definition: {disp}"
      | _ => pure ()

    -- Gate 3: Anti-Vacuity & Anti-Goodhart Sticker Gate (on user theorems)
    if info matches .thmInfo _ && !isAuto then
      userTheorems := userTheorems + 1
      let (binders, concl) := telescope info.type
      if hasTrueConjunct concl then
        findings := findings.push (name, s!"anti-vacuity: theorem {disp} has trivial True conclusion")
      for (_, ty) in binders do
        if isTriviallyFalsePremise ty then
          findings := findings.push (name, s!"anti-vacuity: theorem {disp} has uninhabited premise")
      match info.value? (allowOpaque := true) with
      | none =>
        findings := findings.push (name, s!"anti-vacuity: theorem {disp} missing proof body")
      | some val =>
        if isDirectBinderProjection val then
          findings := findings.push (name, s!"anti-vacuity: theorem {disp} is a vacuous binder projection/wrapper")
        let strippedVal := stripOuterBinders 256 val
        if strippedVal.getAppFn.isConstOf ``True.intro ||
            ((Expr.consumeMData concl).getAppFn.isConstOf ``And && hasAndIntroTrueIntro strippedVal) then
          findings := findings.push (name, s!"anti-vacuity: theorem {disp} proves trivial True.intro")
      -- Anti-Goodhart Sticker Check: public theorems must reference >= 1 Aurora/Aul4 constant
      -- meaningfully (in concl or in a binder actually referenced by a later binder or concl)
      if !Lean.isPrivateName name then
        unless referencesOursMeaningfully fullEnv isOurs binders concl (info.value? (allowOpaque := true)) do
          findings := findings.push
            (name, s!"anti-sticker: public theorem {disp} has no meaningful Aurora.*/Aul4.* reference")

  -- Gate 4: statement shapes and the premise gate
  let shapes ← Shape.runMeta fullEnv (Shape.auditStatements fullEnv decls isOurs opts)
  findings := findings ++ shapes.findings
  let mut report := shapes.report.qsort (· < ·)
  if opts.refute then
    let (probed, probeLog) ← Shape.auditPremiseProbes fullEnv decls isOurs opts
    findings := findings ++ probed
    report := report ++ probeLog
  errors := errors ++ findings.map (·.2)

  return {
    choiceChecked
    modules := modCount
    totalDecls := decls.size
    userTheorems := userTheorems
    userTypeDefs := userTypeDefs
    recHelpers := recHelpers
    errors := errors.qsort (· < ·)
    report := report
    findings := findings
    gate := shapes
  }

/-- Elaborate a self-contained synthetic Lean snippet on top of a shared `Init` environment. -/
def elabSnippet (initEnv : Environment) (modName : Name) (code : String) : IO Environment := do
  let (env, msgs) ← Elab.process code initEnv {} (some s!"{modName}.lean")
  if msgs.hasErrors then
    let mut errStr := ""
    for m in msgs.toList do
      if m.severity == .error then
        errStr := errStr ++ "\n" ++ (← m.toString)
    throw <| IO.userError s!"self-test snippet `{modName}` failed to elaborate:{errStr}"
  return env

def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

/-- Mandatory red and green self-tests (`aurora-lint --self-test`). -/
unsafe def runSelfTest : IO UInt32 := do
  enableInitializersExecution
  let initEnv ← importModules #[{ module := `Init }] {} (loadExts := true)
  IO.println "=== aurora-lint --self-test ==="
  let mut failures : Array String := #[]

  let checkRed (label : String) (modName : Name) (expectedNeedle : String) (code : String) :
      IO (Option String) := do
    let env ← elabSnippet initEnv modName code
    let stats ← auditEnvironment env (checkModuleImports := false)
    if stats.errors.any (containsSubstr · expectedNeedle) then
      IO.println s!"  [PASS-RED] {label} -> caught: {stats.errors.find? (containsSubstr · expectedNeedle) |>.getD ""}"
      return none
    else
      let msg := s!"  [FAIL-RED] {label}: expected diagnostic containing `{expectedNeedle}`, got {stats.errors}"
      IO.eprintln msg
      return some msg

  -- A proof can depend on choice via an internal lemma even though its
  -- public statement contains none of the nonconstructive definitions.
  let envC ← elabSnippet initEnv `Aurora.ChoicePath
    "namespace Aurora.ChoicePath\nprivate theorem pick (h : Nonempty Nat) : ∃ x : Nat, x = x := ⟨Classical.choice h, rfl⟩\ntheorem path : ∃ x : Nat, x = x := pick ⟨37⟩\ntheorem control : ∃ x : Nat, x = x := ⟨37, rfl⟩\nend Aurora.ChoicePath\n"
  let envC ← elabSnippet envC `Aurora.ChoiceExec
    "namespace Aurora.ChoicePath\ndef bad : Nat := @Subtype.val Nat (fun _ => ∃ x : Nat, x = x) ⟨37, path⟩\ndef good : Nat := @Subtype.val Nat (fun _ => ∃ x : Nat, x = x) ⟨37, control⟩\nend Aurora.ChoicePath\n"
  let fullC := envC.setExporting false
  let probes := #[`Aurora.ChoicePath.bad, `Aurora.ChoicePath.missing, `Aurora.ChoicePath.good]
  let graph := reachable fullC probes
  -- The declaration and its body both mention Nat. Retain exactly one edge
  -- and one reverse entry even when scanning these declarations together.
  let users := reverseDependencies graph
  let bad := `Aurora.ChoicePath.bad
  if ((graph.getD bad #[]).filter (· == ``Nat)).size == 1 &&
      ((users.getD ``Nat #[]).filter (· == bad)).size == 1 then
    IO.println "  [PASS] one dependency edge across a declaration's type and body"
  else
    IO.eprintln "  [FAIL] type and body dependency deduplication"
    failures := failures.push "dependency deduplication"
  let paths := choicePaths users
  let probe := fun name => auditExecutables fullC #[name] paths
  if (probe `Aurora.ChoicePath.bad).any (·.startsWith "Classical.choice in executable") &&
      (probe `Aurora.ChoicePath.missing).any (·.startsWith "missing executable") &&
      (probe `Aurora.ChoicePath.good).isEmpty then
    IO.println "  [PASS] executable manifest rejects missing roots and choice through erased private proofs"
  else
    IO.eprintln "  [FAIL] executable root closure"
    failures := failures.push "executable root closure"

  -- Joint premises: two closed facts at different instances are not joint evidence, split
  -- existentials are not either; a shared instance, a shared existential, a reflexive producer
  -- and a consumer that proves both premises all are.
  let jointCode := "namespace Aurora.Joint\ndef P (n : Nat) : Prop := n = 0 ∨ n = 1\ndef Q (n : Nat) : Prop := n = 1 ∨ n = 2\ntheorem useBoth (n : Nat) (h : P n) (k : Q n) : n = 1 := by\n  unfold P at h; unfold Q at k; omega\n"
  let jointCheck (more : String) : IO (Array String) := do
    let env ← elabSnippet initEnv `Aurora.Joint (jointCode ++ more ++ "\nend Aurora.Joint\n")
    let stats ← auditEnvironment env (checkModuleImports := false)
      (opts := { strictTelescopes := true })
    return stats.errors
  let missing := fun (errs : Array String) =>
    errs.any (·.startsWith "premises without joint evidence")
  if missing (← jointCheck "theorem p : P 0 := Or.inl rfl\ntheorem q : Q 2 := Or.inr rfl") &&
      missing (← jointCheck "theorem split : (∃ n, P n) ∧ (∃ n, Q n) := ⟨⟨0, Or.inl rfl⟩, ⟨2, Or.inr rfl⟩⟩") &&
      !missing (← jointCheck "theorem p : P 1 := Or.inr rfl\ntheorem q : Q 1 := Or.inl rfl") &&
      !missing (← jointCheck "theorem ok : ∃ n, Q n ∧ P n := ⟨1, Or.inl rfl, Or.inr rfl⟩") &&
      !missing (← jointCheck "theorem p : P 0 := Or.inl rfl\ntheorem q : Q 2 := Or.inr rfl\ntheorem user : (1 : Nat) = 1 := useBoth 1 (Or.inr rfl) (Or.inl rfl)") then
    IO.println "  [PASS] joint premises need one shared instantiation"
  else
    IO.eprintln "  [FAIL] joint premise telescope"
    failures := failures.push "joint premise telescope"

  -- A transitivity lemma is jointly inhabited by its reflexive instance.
  let transErrs ← do
    let env ← elabSnippet initEnv `Aurora.Trans
      "namespace Aurora.Trans\ndef Ext (a b : Nat) : Prop := a ≤ b\ntheorem Ext.refl (a : Nat) : Ext a a := Nat.le_refl a\ntheorem Ext.trans {a b c : Nat} (h : Ext a b) (k : Ext b c) : Ext a c := Nat.le_trans h k\nend Aurora.Trans\n"
    pure (← auditEnvironment env (checkModuleImports := false) (opts := { strictTelescopes := true })).errors
  if transErrs.isEmpty then
    IO.println "  [PASS-GREEN] transitivity lemma passes strict telescopes"
  else
    IO.eprintln s!"  [FAIL-GREEN] transitivity lemma: {transErrs}"
    failures := failures.push "transitivity under strict telescopes"

  -- (a) sorryAx
  if let some e ← checkRed "(a) sorryAx" `Aurora.SelfTestA "sorryAx"
    "namespace Aurora.SelfTestA\ndef Tag : Prop := 1 = 1\ntheorem wit : Tag := rfl\ntheorem badSorry : Tag := sorry\nend Aurora.SelfTestA\n"
  then failures := failures.push e

  -- (b) noncomputable Type def
  if let some e ← checkRed "(b) noncomputable Type def" `Aurora.SelfTestB "noncomputable"
    "namespace Aurora.SelfTestB\nnoncomputable def badNoncomp : Nat := Classical.choice ⟨0⟩\nend Aurora.SelfTestB\n"
  then failures := failures.push e

  -- (c) P → P binder projection
  if let some e ← checkRed "(c) P → P binder projection" `Aurora.SelfTestC "projection"
    "namespace Aurora.SelfTestC\ndef Tag (n : Nat) : Prop := n = n\ntheorem wit : Tag 0 := rfl\ntheorem badProj (h : Tag 0) : Tag 0 := h\nend Aurora.SelfTestC\n"
  then failures := failures.push e

  -- (d) Aurora-free arithmetic sticker theorem `256 - 205 < 128`
  if let some e ← checkRed "(d) Aurora-free arithmetic sticker (256 - 205 < 128)" `Aurora.SelfTestD "anti-sticker"
    "namespace Aurora.SelfTestD\ntheorem badSticker : 256 - 205 < 128 := by decide\nend Aurora.SelfTestD\n"
  then failures := failures.push e

  -- (e) unwitnessed Prop premise
  if let some e ← checkRed "(e) unwitnessed Prop premise" `Aurora.SelfTestE "premise never established"
    "namespace Aurora.SelfTestE\ndef UnwitnessedPred (n : Nat) : Prop := n = n + 1\ntheorem badUnwitnessed (n : Nat) (h : UnwitnessedPred n) : UnwitnessedPred n ∨ n = 0 := Or.inl h\nend Aurora.SelfTestE\n"
  then failures := failures.push e

  -- (g) And.intro-buried True.intro
  if let some e ← checkRed "(g) And.intro-buried True.intro" `Aurora.SelfTestG "True"
    "namespace Aurora.SelfTestG\ndef Tag : Prop := 1 = 1\ntheorem wit : Tag := rfl\ntheorem badAndTrue : Tag ∧ True := And.intro wit True.intro\nend Aurora.SelfTestG\n"
  then failures := failures.push e

  -- (h) [instImplicit] wrapper witness smuggling
  if let some e ← checkRed "(h) [instImplicit] wrapper witness smuggling" `Aurora.SelfTestH "premise never established"
    "namespace Aurora.SelfTestH\ndef BadPred (n : Nat) : Prop := n = n + 1\nclass Hold (P : Prop) : Prop where\n  proof : P\ntheorem smuggledWit [h : Hold (BadPred 0)] : BadPred 0 := h.proof\ntheorem badUse (n : Nat) (h : BadPred n) : n = n + 1 := h\nend Aurora.SelfTestH\n"
  then failures := failures.push e

  -- (i) unused dummy Aurora.* binder
  if let some e ← checkRed "(i) unused dummy Aurora.* binder (_ : MyTag)" `Aurora.SelfTestI "anti-sticker"
    "namespace Aurora.SelfTestI\ninductive MyTag where | mk\ntheorem badDummyBinder (_ : MyTag) : 256 - 205 < 128 := by decide\nend Aurora.SelfTestI\n"
  then failures := failures.push e

  -- A negated certificate must be used, even if the goal is False.
  if let some e ← checkRed "(j) unused data argument to False" `Aurora.SelfTestJ "anti-sticker"
    "namespace Aurora.SelfTestJ\ninductive Tag where | mk\ntheorem bad (n : Nat) (h : n < n) (_ : Tag) : False := Nat.lt_irrefl n h\nend Aurora.SelfTestJ\n"
  then failures := failures.push e

  -- (k)–(r) statement shapes
  if let some e ← checkRed "(k) conclusion is a field of the record it takes" `Aurora.SelfTestK "shape[restates-premise]"
    "namespace Aurora.SelfTestK\nstructure Cert where\n  amount : Nat\n  ok : amount ≤ 100\ndef Fine (c : Cert) : Prop := c.amount ≤ 100\ntheorem fine_wit : Fine ⟨0, Nat.zero_le _⟩ := Nat.zero_le _\ntheorem always_fine (c : Cert) : Fine c := by\n  have h := c.ok\n  exact h\nend Aurora.SelfTestK\n"
  then failures := failures.push e
  if let some e ← checkRed "(l) quantified input only reaches ignored arguments" `Aurora.SelfTestL "shape[dead-quantifier]"
    "namespace Aurora.SelfTestL\ndef denote (_e : List Nat) : Nat := 0\ndef reference (_e : List Nat) : Nat := 0\ntheorem agree (e : List Nat) : denote e = reference e := rfl\nend Aurora.SelfTestL\n"
  then failures := failures.push e
  if let some e ← checkRed "(m) bound on a constant function" `Aurora.SelfTestM "shape[constant-function]"
    "namespace Aurora.SelfTestM\ndef lookups (_n : Nat) : Nat := 0\ntheorem lookups_le (n : Nat) : lookups n ≤ n := Nat.zero_le _\nend Aurora.SelfTestM\n"
  then failures := failures.push e
  if let some e ← checkRed "(n) checker that accepts everything" `Aurora.SelfTestN "shape[constant-checker]"
    "namespace Aurora.SelfTestN\ndef check (_bytes : List Nat) : Bool := true\nend Aurora.SelfTestN\n"
  then failures := failures.push e
  if let some e ← checkRed "(o) closed fixture under a universal name" `Aurora.ShapeO "shape[closed-fixture]"
    "namespace Aurora.ShapeO\ndef compile (p : List Nat) : List Nat := p.reverse\ntheorem compile_sound : compile [1, 2] = [2, 1] := rfl\nend Aurora.ShapeO\n"
  then failures := failures.push e
  if let some e ← checkRed "(p) contradictory premises" `Aurora.SelfTestP "shape[vacuous-premises]"
    "namespace Aurora.SelfTestP\ndef f (n : Nat) : Nat := n + 2\ntheorem f_small (n : Nat) (h : n + 1 = 0) : f n = 7 := by omega\nend Aurora.SelfTestP\n"
  then failures := failures.push e
  if let some e ← checkRed "(q) premise only the empty list satisfies" `Aurora.SelfTestQ "trivial instance"
    "namespace Aurora.SelfTestQ\ndef Rules (rs : List Nat) : Prop := ∀ r, r ∈ rs → r = r + 1\ntheorem rules_nil : Rules [] := by intro r h; cases h\ndef total (rs : List Nat) : Nat := rs.foldl (· + ·) 0\ntheorem rules_total (rs : List Nat) (h : Rules rs) (r : Nat) (hr : r ∈ rs) : total [r] = total [r + 1] := by rw [← h r hr]\nend Aurora.SelfTestQ\n"
  then failures := failures.push e
  if let some e ← checkRed "(r) predicate true of everything" `Aurora.SelfTestR "shape[trivial-predicate]"
    "namespace Aurora.SelfTestR\ndef Hidden (n : Nat) : Prop := n = n\nend Aurora.SelfTestR\n"
  then failures := failures.push e

  -- (s) green: a premise proved only inside a consumer, an accessor-free invariant step, a
  -- function that really depends on its input, a fixture named as one.
  let envS ← elabSnippet initEnv `Aurora.SelfTestS
    "namespace Aurora.SelfTestS\ndef Small (n : Nat) : Prop := n < 10\ndef bump (n : Nat) : Nat := n + 1\ntheorem bump_le (n : Nat) (h : Small n) : bump n ≤ 10 := by unfold Small at h; unfold bump; omega\ntheorem bump_three : bump 3 ≤ 10 := bump_le 3 (by unfold Small; omega)\ntheorem bump_sound_example : bump 1 = 2 := rfl\ntheorem bump_mono (a b : Nat) (h : a ≤ b) : bump a ≤ bump b := by unfold bump; omega\nend Aurora.SelfTestS\n"
  let statsS ← auditEnvironment envS (checkModuleImports := false) (opts := { strictTelescopes := true })
  if statsS.errors.isEmpty then
    IO.println "  [PASS-GREEN] (s) consumer-discharged premise and honest fixture"
  else
    let msg := s!"  [FAIL-GREEN] (s) unexpectedly failed: {statsS.errors}"
    IO.eprintln msg
    failures := failures.push msg

  -- (f) green control: valid constructive def + witnessed predicate + genuine theorem
  let envF ← elabSnippet initEnv `Aurora.SelfTestF
    "namespace Aurora.SelfTestF\ndef OkPred (n : Nat) : Prop := n = 0\ndef addOne (n : Nat) : Nat := n + 1\ntheorem wit : let n : Nat := 0; OkPred n := rfl\ntheorem good (n : Nat) (h : OkPred n) : addOne n = 1 := by unfold OkPred at h; subst h; rfl\nstructure Certificate where\n  n : Nat\n  claim : n < n\ntheorem refute (c : Certificate) : False := Nat.lt_irrefl c.n c.claim\nend Aurora.SelfTestF\n"
  let statsF ← auditEnvironment envF (checkModuleImports := false)
  if statsF.errors.isEmpty then
    IO.println s!"  [PASS-GREEN] (f) clean control ({statsF.userTheorems} theorems, {statsF.userTypeDefs} Type defs, 0 errors)"
  else
    let msg := s!"  [FAIL-GREEN] (f) clean control unexpectedly failed: {statsF.errors}"
    IO.eprintln msg
    failures := failures.push msg

  if failures.isEmpty then
    IO.println "=== ALL RED AND GREEN SELF-TESTS PASSED ==="
    return 0
  else
    IO.eprintln s!"aurora-lint --self-test FAILED ({failures.size} failure(s))"
    return 1

/-- CLI executables and `Lean`-importing tactic modules excluded from on-disk library orphan checks. -/
def excludedCliAndTacticModules : Array Name :=
  #[`Aurora.LintMain, `Aurora.LintMain.Checks, `Aurora.PbtMain, `Aurora.DocExtractMain, `Aurora.AuditMain,
    `Aurora.BenchMain, `Aurora.CarryBenchMain, `Aurora.CompileMain, `Aurora.ProveMain, `Aurora.VerifyMain, `Aurora.AuroracEmitMain,
    `Aurora.GroveMain, `Aurora.FlowClearMain, `Aurora.ReflectiveUpgradeMain,
    `Aurora.PaperVerifyMain, `Aurora.HolMeta.OleanPaperVerify,
    `Aurora.DynamicCli, -- JSON and file handling shared by the proof executables
    `Aurora.Testing.ChameleanGen, `Aurora.Testing.ChameleanGen.Json,
    `Aurora.Testing.ChameleanGen.Generators, `Aurora.Testing.ChameleanGen.Properties,
    `Aurora.Testing.ChameleanGen.DiffoDriver,
    `Aurora.Testing.ChameleanGen.Wave3, `Aurora.Testing.ChameleanGen.Cli,
    `Aurora.Testing.ChameleanGen.ExclCodec, `Aurora.Tactic.SymWp, `Aurora.Tactic.SymWpClients,
    -- AuroraSurface builds the Lean frontend separately from the executable library.
    `Aurora.Surface.Reify, `Aurora.Surface.ProgramSyntax, `Aurora.Surface.ProgramExamples,
    -- OpticSelfTest imports ProgramExamples and runs in AuditMain and CompileMain.
    `Aurora.Surface.OpticSelfTest, `Aurora.Surface.Elab, `Aurora.Surface.Examples]

/-- Traverse the library tree with an explicit worklist. -/
def collectLeanModulesInDir (dir : System.FilePath) (modPrefix : Name) :
    IO (Array Name) := do
  let mut pending := [(dir, modPrefix)]
  let mut out : Array Name := #[]
  while let (dir, modPrefix) :: rest := pending do
    pending := rest
    unless ← dir.pathExists do continue
    for entry in ← dir.readDir do
      if ← entry.path.isDir then
        pending := (entry.path, Name.str modPrefix entry.fileName) :: pending
      else if entry.fileName.endsWith ".lean" then
        let modName := Name.str modPrefix (entry.fileName.dropEnd 5).toString
        unless excludedCliAndTacticModules.contains modName do
          out := out.push modName
  return out

/-- Verify every `.lean` library file under `Aurora/` and `Aul4/` on disk is loaded in `env`. -/
def checkOnDiskOrphans (env : Environment) : IO (Array String) := do
  let loaded : NameSet := env.header.moduleNames.foldl (fun s m => s.insert m) {}
  let auroraMods ← collectLeanModulesInDir "Aurora" `Aurora
  let aul4Mods ← collectLeanModulesInDir "Aul4" `Aul4
  let allDisk := (auroraMods ++ aul4Mods).qsort Name.lt
  let mut errs : Array String := #[]
  for m in allDisk do
    unless loaded.contains m do
      errs := errs.push s!"unimported orphan library module: {m} (on disk but not in audited environment)"
  return errs

/-- Pre-check with `loadExts := false` that no audited library module imports `Lean` or installs
initializers before loading persistent environment extensions (`noncomputable`, `extern`, etc.). -/
def preCheckNoInitOrLeanImport (env : Environment) : Array String := Id.run do
  let fullEnv := env.setExporting false
  let mut errs : Array String := #[]
  for h : idx in [0:fullEnv.header.moduleNames.size] do
    let modName := fullEnv.header.moduleNames[idx]
    if isTargetModule modName then
      let data := fullEnv.header.moduleData[idx]!
      for imp in data.imports do
        if imp.module == `Lean || imp.module.getRoot == `Lean then
          errs := errs.push s!"forbidden Lean import: library module {modName} imports {imp.module}"
      for entry in Lean.regularInitAttr.ext.getModuleEntries fullEnv idx do
        errs := errs.push s!"forbidden initializer {entry.1} in {modName}"
      for entry in Lean.builtinInitAttr.ext.getModuleEntries fullEnv idx do
        errs := errs.push s!"forbidden builtin initializer {entry.1} in {modName}"
  return errs

private unsafe def auditRoots (roots : Array Name) (wholeProject : Bool) (opts : Shape.Opts)
    (strict : Bool := false) (ns : Option Name := none) : IO UInt32 := do
  let imports : Array Import := roots.map fun m => { module := m, importAll := true }
  -- Phase 1: static pre-check with `loadExts := false` (zero user code executed)
  let rawEnv ← importModules imports {} (loadExts := false)
  let preErrs := preCheckNoInitOrLeanImport rawEnv
  if !preErrs.isEmpty then
    for e in preErrs do IO.eprintln s!"aurora-lint ERROR: {e}"
    IO.eprintln s!"aurora-lint: FAIL ({preErrs.size} pre-check error(s))"
    return 1
  -- Phase 2: load persistent environment extensions (`noncomputable`, `extern`, `implemented_by`, `csimp`)
  enableInitializersExecution
  let env ← importModules imports {} (loadExts := true)
  let stats ← auditEnvironment env (checkModuleImports := true)
    (strict := if strict then roots else #[]) (ns := ns) (opts := opts)
    (executables := manifestRoots (env.setExporting false) wholeProject)
  if strict then
    let count := stats.errors.filter fun e =>
      e.startsWith "Classical.choice in " && !e.startsWith "Classical.choice in executable:"
    IO.println s!"aurora-lint: {count.size} of {stats.choiceChecked} selected exports depend on Classical.choice"
  let orphanErrs ← if wholeProject then checkOnDiskOrphans (env.setExporting false) else pure #[]
  let allErrors := (stats.errors ++ orphanErrs).qsort (· < ·)
  IO.println s!"aurora-lint: {stats.modules} modules, {stats.totalDecls} total declarations \
    ({stats.userTheorems} user theorems, {stats.userTypeDefs} user Type defs, {stats.recHelpers} recursion helpers); \
    allowed Prop axioms: {", ".intercalate (allowedAxioms.toList.map toString)}"
  for r in stats.report do
    IO.println s!"aurora-lint: {r}"
  if let some path := opts.jsonOut then
    let linted := (env.header.moduleNames.filter isTargetModule)
    IO.FS.writeFile path
      ((Shape.findingsJson linted stats.userTheorems stats.findings stats.gate).compress ++ "\n")
    IO.println s!"aurora-lint: wrote {stats.findings.size} findings to {path}"
  for e in allErrors do
    IO.eprintln s!"aurora-lint ERROR: {e}"
  if allErrors.isEmpty then
    IO.println "aurora-lint: PASS (0 errors)"
    return 0
  else
    IO.eprintln s!"aurora-lint: FAIL ({allErrors.size} error(s))"
    return 1

unsafe def runWholeEnvAudit (extraModules : Array Name) (opts : Shape.Opts) : IO UInt32 :=
  auditRoots (#[`Aurora, `Aul4, `Aurora.Core.CostModel, `Aurora.Gate.NoScar] ++ extraModules) true opts

unsafe def runModuleAudit (modules : Array Name) (opts : Shape.Opts) (strict : Bool := false)
    (ns : Option Name := none) : IO UInt32 := do
  if modules.isEmpty || !modules.all isTargetModule then
    IO.eprintln "Expected one or more Aurora or Aul4 library modules"
    return 2
  IO.println s!"aurora-lint: module closure only ({modules})"
  auditRoots modules false opts strict ns

/-- Does `err` name `decl` as a whole identifier? -/
def mentions (err decl : String) : Bool :=
  let parts := err.splitOn decl
  let isId (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == '\''
  (List.range (parts.length - 1)).any fun i =>
    let before := (parts.getD i "").toList.getLast?
    let after := (parts.getD (i + 1) "").toList.head?
    !(before.any isId) && !(after.any isId)

/-- Lint one source file elaborated on top of `Init`, and compare against an expectation file:
one `<declaration> <needle>` per line, where the needle must occur in a finding that names the
declaration, and `-` means no finding may name it. -/
unsafe def runProbe (file : String) (expect? : Option String) (opts : Shape.Opts) : IO UInt32 := do
  enableInitializersExecution
  let initEnv ← importModules #[{ module := `Init }] {} (loadExts := true)
  let env ← elabSnippet initEnv `Aurora.Probe (← IO.FS.readFile file)
  let stats ← auditEnvironment env (checkModuleImports := false) (opts := opts)
  for r in stats.report do
    IO.println s!"aurora-lint: {r}"
  for e in stats.errors do
    IO.println s!"aurora-lint ERROR: {e}"
  let some path := expect? | return (if stats.errors.isEmpty then 0 else 1)
  let mut bad := 0
  let mut checked := 0
  for line in ← IO.FS.lines path do
    let tokens := (line.splitOn " ").filter (· != "")
    match tokens with
    | [] => continue
    | decl :: rest =>
      if decl.startsWith "#" then continue
      checked := checked + 1
      let needle := " ".intercalate rest
      let about := stats.errors.filter (mentions · decl)
      if needle == "-" then
        unless about.isEmpty do
          bad := bad + 1
          IO.eprintln s!"[FAIL] {decl}: expected no finding, got {about}"
      else unless about.any (containsSubstr · needle) do
        bad := bad + 1
        IO.eprintln s!"[FAIL] {decl}: expected a finding containing `{needle}`, got {about}"
  if bad == 0 then
    IO.println s!"aurora-lint --probe: {checked} expectations met ({stats.errors.size} findings)"
    return 0
  else
    IO.eprintln s!"aurora-lint --probe: {bad} of {checked} expectations failed"
    return 1

def parseFlags (opts : Shape.Opts) : List String → Shape.Opts × List String
  | "--strict-telescopes" :: rest => parseFlags { opts with strictTelescopes := true } rest
  | "--no-refute" :: rest => parseFlags { opts with refute := false } rest
  | "--witness-report" :: rest => parseFlags { opts with witnessReport := true } rest
  | "--jobs" :: n :: rest => parseFlags { opts with jobs := n.toNat?.getD 1 } rest
  | "--json" :: path :: rest => parseFlags { opts with jsonOut := some path } rest
  | "--coverage" :: rest => parseFlags { opts with coverage := true } rest
  | "--refute-heartbeats" :: n :: rest =>
    parseFlags { opts with refuteHeartbeats := n.toNat?.getD opts.refuteHeartbeats } rest
  | rest => (opts, rest)

end Aurora.Lint

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let lakeLib : System.FilePath := ".lake" / "build" / "lib" / "lean"
  if ← lakeLib.pathExists then
    searchPathRef.modify (lakeLib :: ·)
  let (opts, args) := Aurora.Lint.parseFlags { jobs := 8 } args
  match args with
  | ["--self-test"] => Aurora.Lint.runSelfTest
  | ["--probe", file] => Aurora.Lint.runProbe file none opts
  | ["--probe", file, "--expect", expect] => Aurora.Lint.runProbe file (some expect) opts
  | "--no-choice" :: "--namespace" :: ns :: mods =>
    Aurora.Lint.runModuleAudit (mods.toArray.map String.toName) opts true (some ns.toName)
  | "--no-choice" :: mods => Aurora.Lint.runModuleAudit (mods.toArray.map String.toName) opts true
  | "--modules" :: mods => Aurora.Lint.runModuleAudit (mods.toArray.map String.toName) opts
  | _ =>
    let extra := args.toArray.map String.toName
    Aurora.Lint.runWholeEnvAudit extra opts
