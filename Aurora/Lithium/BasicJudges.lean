module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec
public import Aurora.Prelude.Basic
public import Std.Data.TreeSet.Lemmas

/-! # Reflective RUP and Farkas checkers -/

public section

namespace Aurora.Lithium

open Aurora.Core
open Aurora.Core.Judge

/-! ## 2. Reflective `CertCut` Judge (i): `lratRupJudgeSpec` (`R_lrat_rup`) -/

@[expose] public section
/-- Boolean CNF literal `(var, pos)`. -/
structure CnfLit where
  var : Nat
  pos : Bool
  deriving DecidableEq, Repr, Inhabited
end

@[expose] def CnfLit.neg (l : CnfLit) : CnfLit :=
  { var := l.var, pos := !l.pos }

abbrev CnfClause := List CnfLit
abbrev CnfFormula := List CnfClause

@[expose] def evalLit (assign : Nat → Bool) (l : CnfLit) : Bool :=
  if l.pos then assign l.var else !(assign l.var)

theorem evalLit_neg (assign : Nat → Bool) (l : CnfLit) :
    evalLit assign l.neg = !(evalLit assign l) := by
  unfold evalLit CnfLit.neg
  cases l.pos <;> cases assign l.var <;> rfl

@[expose] def evalClause (assign : Nat → Bool) (cl : CnfClause) : Bool :=
  cl.any (evalLit assign)

@[expose] def evalCnf (assign : Nat → Bool) (f : CnfFormula) : Bool :=
  f.all (evalClause assign)

@[expose] public section
structure LratClaim where
  claimId : Nat
  cnf     : CnfFormula
  deriving DecidableEq, Repr

structure LratStep where
  newClause : CnfClause
  hints     : List Nat
  deriving DecidableEq, Repr

structure LratCert where
  claimId : Nat
  steps   : List LratStep
  deriving DecidableEq, Repr
end

inductive LratErr where
  | claimIdMismatch
  | budgetExceeded
  | rupStepFailed
  | emptyClauseNotDerived
  deriving DecidableEq, Repr

attribute [local instance] lexOrd

/-- Literals are keyed by both variable and polarity. Opposite units can coexist. -/
abbrev RupUnits := Std.TreeSet (Nat × Bool)

@[expose] def CnfLit.key (l : CnfLit) : Nat × Bool := (l.var, l.pos)

@[expose] def indexUnits (units : List CnfLit) : RupUnits :=
  Std.TreeSet.ofList (units.map CnfLit.key)

/-- Keep the original literal order. Each membership test costs logarithmic time in
the number of distinct units, irrespective of variable numbering. -/
@[expose] def filterWithUnits (units : RupUnits) (cl : CnfClause) : CnfClause :=
  cl.filter (fun l => !(units.contains l.neg.key))

@[expose] def filterFalsified (unitTrue : List CnfLit) (cl : CnfClause) : CnfClause :=
  filterWithUnits (indexUnits unitTrue) cl

/-- Propagate in the indexed database. Only the assumptions change between hints. -/
@[expose] def propagateRup (db : Array CnfClause) : RupUnits → List Nat → Bool
  | _, [] => false
  | units, idx :: rest =>
    match db[idx]? with
    | none => false
    | some cl =>
      match filterWithUnits units cl with
      | [] => true
      | [u] => propagateRup db (units.insert u.key) rest
      | _ :: _ :: _ => false

@[expose] def checkRupHints (db : CnfFormula) (unitTrue : List CnfLit) (hints : List Nat) : Bool :=
  propagateRup db.toArray (indexUnits unitTrue) hints

@[expose] def checkRupStepIn (db : Array CnfClause) (newClause : CnfClause) (hints : List Nat) : Bool :=
  propagateRup db (indexUnits (newClause.map CnfLit.neg)) hints

/-- Check that `newClause` is RUP-implied by `db` using `hints`. -/
@[expose] def checkRupStep (db : CnfFormula) (newClause : CnfClause) (hints : List Nat) : Bool :=
  checkRupStepIn db.toArray newClause hints

/-- Preserve zero-based hint indices. Push a verified clause once and reuse
the array for later steps, converting back to a list only at the boundary. -/
@[expose] def runLratStepsAux : Array CnfClause → List LratStep → Option (Array CnfClause)
  | db, [] => some db
  | db, st :: rest =>
    if checkRupStepIn db st.newClause st.hints then
      runLratStepsAux (db.push st.newClause) rest
    else
      none

@[expose] def runLratSteps (db : CnfFormula) (steps : List LratStep) : Option CnfFormula :=
  (runLratStepsAux db.toArray steps).map Array.toList

/-- A short-circuiting resource scan. Extra input fuel is returned unchanged
on success, so a successful preflight stays successful at larger budgets. -/
structure WorkScan where
  run : Nat → Option Nat
  extend : ∀ b r d, run b = some r → run (b + d) = some (r + d)

namespace WorkScan

@[expose] def done : WorkScan := ⟨some, by intro b r d h; cases h; rfl⟩

@[expose] def tick (next : Unit → WorkScan) : WorkScan where
  run
    | 0 => none
    | b+1 => (next ()).run b
  extend := by
    intro b r d h
    cases b with
    | zero => cases h
    | succ b =>
      rw [Nat.succ_add]
      exact (next ()).extend b r d h

@[expose] def seq (first : WorkScan) (next : Unit → WorkScan) : WorkScan where
  run b := (first.run b).bind fun r => (next ()).run r
  extend := by
    intro b r d h
    cases he : first.run b with
    | none => rw [he] at h; cases h
    | some n =>
      rw [he] at h
      rw [first.extend b n d he]
      exact (next ()).extend n r d h

/-- Keep the list spine tail-recursive, even for a single very wide clause. -/
@[expose] def runCells {α : Type} (payload : α → WorkScan) : List α → Nat → Option Nat
  | [], b => some b
  | _ :: _, 0 => none
  | x :: xs, b+1 =>
    match (payload x).run b with
    | none => none
    | some n => runCells payload xs n

/-- One tick per cell plus the payload, forcing only the visited prefix. -/
@[expose] def cells {α : Type} (payload : α → WorkScan) (xs : List α) : WorkScan where
  run := runCells payload xs
  extend := by
    intro b r d
    induction xs generalizing b with
    | nil => intro h; cases h; rfl
    | cons x xs ih =>
      cases b with
      | zero => intro h; cases h
      | succ b =>
        rw [Nat.succ_add, runCells, runCells]
        cases he : (payload x).run b with
        | none => intro h; cases h
        | some n =>
          rw [(payload x).extend b n d he]
          exact ih n

@[expose] def fits (w : WorkScan) (b : Nat) : Bool := (w.run b).isSome

theorem fits_mono {w : WorkScan} {a b : Nat} (h : w.fits a = true) (le : a ≤ b) :
    w.fits b = true := by
  unfold fits at h ⊢
  cases he : w.run a with
  | none => rw [he] at h; cases h
  | some r =>
    have he' := w.extend a r (b-a) he
    rw [Nat.add_sub_of_le le] at he'
    rw [he']
    rfl

end WorkScan

/-- Charge every DB clause, new clause, literal and hint, including hints
after an early conflict. Neither a long clause nor a long hint list is free. -/
@[expose] def lratWork (claim : LratClaim) (cert : LratCert) : WorkScan :=
  let clause := WorkScan.cells (fun (_ : CnfLit) => WorkScan.done)
  (WorkScan.cells clause claim.cnf).seq fun _ =>
    WorkScan.cells (fun st : LratStep => (clause st.newClause).seq fun _ =>
      WorkScan.cells (fun _ => WorkScan.done) st.hints) cert.steps

private theorem scanCells_bound {α : Type} (scan : α → WorkScan) (cost : α → Nat)
    (h : ∀ x b r, (scan x).run b = some r → cost x + r ≤ b) :
    ∀ (xs : List α) (b r : Nat), (WorkScan.cells scan xs).run b = some r →
      xs.length + (xs.map cost).sum + r ≤ b
  | [], _, _, e => by cases e; simp
  | _ :: _, 0, _, e => by cases e
  | x :: xs, b+1, r, e => by
    change WorkScan.runCells scan (x :: xs) (b+1) = some r at e
    rw [WorkScan.runCells] at e
    cases hx : (scan x).run b with
    | none => rw [hx] at e; cases e
    | some n =>
      rw [hx] at e
      have hh := h x b n hx
      have ht := scanCells_bound scan cost h xs n r e
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

private theorem scanFlat_bound {α : Type} (xs : List α) (b r : Nat)
    (e : (WorkScan.cells (fun _ => .done) xs).run b = some r) : xs.length + r ≤ b := by
  have hb := scanCells_bound (fun _ : α => .done) (fun _ => 0)
    (by intro _ _ _ h; cases h; simp) xs b r e
  omega

/-- The complete hint count, including repeated hint IDs, is charged in
addition to the steps and both the initial and newly supplied literals. -/
theorem lratWork_bound (c : LratClaim) (p : LratCert) (b : Nat)
    (h : (lratWork c p).fits b = true) :
    c.cnf.length + (c.cnf.map List.length).sum + p.steps.length +
      (p.steps.map fun s => s.newClause.length + s.hints.length).sum ≤ b := by
  let clause := WorkScan.cells (fun (_ : CnfLit) => WorkScan.done)
  let step := fun s : LratStep => (clause s.newClause).seq fun _ =>
    WorkScan.cells (fun _ => WorkScan.done) s.hints
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
  change ((WorkScan.cells clause c.cnf).run b).bind
    (fun n => (WorkScan.cells step p.steps).run n) = some r at hr
  obtain ⟨n, hc, hp⟩ := Option.bind_eq_some_iff.mp hr
  have hcnf := scanCells_bound clause List.length scanFlat_bound c.cnf b n hc
  have hs := scanCells_bound step (fun s => s.newClause.length + s.hints.length)
    (by
      intro s a z hz
      change ((clause s.newClause).run a).bind
        (fun k => (WorkScan.cells (fun _ => .done) s.hints).run k) = some z at hz
      obtain ⟨k, hl, hh⟩ := Option.bind_eq_some_iff.mp hz
      have h₁ := scanFlat_bound s.newClause a k hl
      have h₂ := scanFlat_bound s.hints k z hh
      omega) p.steps n r hp
  omega

/-- Total LRAT-RUP certificate verifier (`0` hashes, zero backtracking). -/
@[expose] def checkLrat (_ : ExecModel) (budget : Nat) (claim : LratClaim) (cert : LratCert) :
    JudgeVerdict LratErr :=
  if cert.claimId != claim.claimId then
    .refused .claimIdMismatch
  else if !((lratWork claim cert).fits budget) then
    .refused .budgetExceeded
  else
    match runLratSteps claim.cnf cert.steps with
    | none => .refused .rupStepFailed
    | some finalDb =>
      if finalDb.contains ([] : CnfClause) then .ok else .refused .emptyClauseNotDerived

theorem checkLrat_budget (m : ExecModel) (b : Nat) (c : LratClaim) (p : LratCert)
    (h : checkLrat m b c p = .ok) :
    c.cnf.length + (c.cnf.map List.length).sum + p.steps.length +
      (p.steps.map fun s => s.newClause.length + s.hints.length).sum ≤ b := by
  apply lratWork_bound
  unfold checkLrat at h
  split at h
  · cases h
  · cases he : (lratWork c p).fits b with
    | true => rfl
    | false => rw [he] at h; cases h

private theorem CnfLit.key_inj {a b : CnfLit} (h : a.key = b.key) : a = b :=
  congrArg (fun x : Nat × Bool => CnfLit.mk x.1 x.2) h

theorem mem_indexUnits (l : CnfLit) (units : List CnfLit) :
    l.key ∈ indexUnits units ↔ l ∈ units := by
  rw [indexUnits, Std.TreeSet.mem_ofList, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨x, hx, e⟩
    exact CnfLit.key_inj e ▸ hx
  · exact fun h => ⟨l, h, rfl⟩

/-- The indexed filter removes exactly the literals falsified by the unit context. -/
theorem mem_filterFalsified (l : CnfLit) (units cl : List CnfLit) :
    l ∈ filterFalsified units cl ↔ l ∈ cl ∧ l.neg ∉ units := by
  rw [filterFalsified, filterWithUnits, List.mem_filter, ← mem_indexUnits l.neg units,
    ← Std.TreeSet.contains_iff_mem, Bool.not_eq_true, Bool.not_eq_true']

private theorem evalClause_filterWithUnits (assign : Nat → Bool) (units : RupUnits)
    (hUnits : ∀ l : CnfLit, l.key ∈ units → evalLit assign l = true)
    (cl : CnfClause) (h : evalClause assign cl = true) :
    evalClause assign (filterWithUnits units cl) = true := by
  obtain ⟨l, hl, ht⟩ := List.any_eq_true.mp h
  refine List.any_eq_true.mpr ⟨l, List.mem_filter.mpr ⟨hl, ?_⟩, ht⟩
  change (!units.contains l.neg.key) = true
  cases hLookup : units.contains l.neg.key with
  | false => rfl
  | true =>
    have hn := hUnits l.neg (Std.TreeSet.contains_iff_mem.mp hLookup)
    rw [evalLit_neg, ht] at hn
    cases hn

private theorem propagateRup_sound (assign : Nat → Bool) (db : Array CnfClause)
    (hDb : ∀ cl ∈ db, evalClause assign cl = true) :
    (hints : List Nat) → (units : RupUnits) →
    (∀ l : CnfLit, l.key ∈ units → evalLit assign l = true) →
    propagateRup db units hints = true → False
  | [], _, _, h => by cases h
  | idx :: rest, units, hUnits, h => by
    unfold propagateRup at h
    cases hGet : db[idx]? with
    | none => rw [hGet] at h; cases h
    | some cl =>
      rw [hGet] at h
      dsimp only at h
      have hFiltTrue := evalClause_filterWithUnits assign units hUnits cl
        (hDb cl (Array.mem_of_getElem? hGet))
      cases hRem : filterWithUnits units cl with
      | nil =>
        rw [hRem] at hFiltTrue
        cases hFiltTrue
      | cons u tail =>
        rw [hRem] at h hFiltTrue
        cases tail with
        | nil =>
          simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false] at hFiltTrue
          refine propagateRup_sound assign db hDb rest (units.insert u.key) ?_ h
          intro l hMem
          cases Std.TreeSet.mem_insert.mp hMem with
          | inl hEq =>
            have e : u = l := CnfLit.key_inj (Std.LawfulEqCmp.eq_of_compare hEq)
            exact e ▸ hFiltTrue
          | inr hTl => exact hUnits l hTl
        | cons _ _ => cases h

private theorem checkRupStepIn_sound (assign : Nat → Bool) (db : Array CnfClause)
    (newClause : CnfClause) (hints : List Nat)
    (hDb : ∀ cl ∈ db, evalClause assign cl = true)
    (hRup : checkRupStepIn db newClause hints = true) :
    evalClause assign newClause = true := by
  cases hCl : evalClause assign newClause with
  | true => rfl
  | false =>
    exfalso
    refine propagateRup_sound assign db hDb hints (indexUnits (newClause.map CnfLit.neg)) ?_ hRup
    intro l hMem
    obtain ⟨orig, hOrigMem, hNegEq⟩ := List.mem_map.mp ((mem_indexUnits l _).mp hMem)
    subst hNegEq
    rw [evalLit_neg]
    have hOrigF : evalLit assign orig = false := by
      cases hV : evalLit assign orig with
      | false => rfl
      | true =>
        have hAny : evalClause assign newClause = true :=
          List.any_eq_true.mpr ⟨orig, hOrigMem, hV⟩
        rw [hCl] at hAny
        cases hAny
    rw [hOrigF]; rfl

private theorem runLratStepsAux_sound (assign : Nat → Bool) :
    (steps : List LratStep) → (db finalDb : Array CnfClause) →
    (∀ cl ∈ db, evalClause assign cl = true) →
    runLratStepsAux db steps = some finalDb →
    evalCnf assign finalDb.toList = true
  | [], db, finalDb, hDb, hRun => by
    injection hRun with hEq
    subst finalDb
    exact List.all_eq_true.mpr fun cl h => hDb cl (Array.mem_toList_iff.mp h)
  | st :: rest, db, finalDb, hDb, hRun => by
    rw [runLratStepsAux] at hRun
    split at hRun
    · rename_i hRup
      refine runLratStepsAux_sound assign rest (db.push st.newClause) finalDb ?_ hRun
      intro cl h
      rcases Array.mem_push.mp h with hOld | rfl
      · exact hDb cl hOld
      · exact checkRupStepIn_sound assign db st.newClause st.hints hDb hRup
    · cases hRun

/-- Every clause an accepted trace derives holds wherever the formula holds. -/
theorem runLratSteps_sound (assign : Nat → Bool) (steps : List LratStep)
    (db finalDb : CnfFormula) (hDb : evalCnf assign db = true)
    (hRun : runLratSteps db steps = some finalDb) : evalCnf assign finalDb = true := by
  unfold runLratSteps at hRun
  obtain ⟨out, ho, rfl⟩ := Option.map_eq_some_iff.mp hRun
  exact runLratStepsAux_sound assign steps db.toArray out
    (fun cl h => List.all_eq_true.mp hDb cl (List.mem_toArray.mp h)) ho

/-- **LRAT-RUP Soundness (`checkLrat_sound`):**
Every CNF formula certified by `checkLrat` is unsatisfiable under all truth assignments. -/
theorem checkLrat_sound (m : ExecModel) (b : Nat) (claim : LratClaim) (cert : LratCert)
    (hOk : checkLrat m b claim cert = .ok) :
    ∀ assign : Nat → Bool, evalCnf assign claim.cnf = false := by
  unfold checkLrat at hOk
  cases hId : (cert.claimId != claim.claimId) with
  | true => rw [hId] at hOk; cases hOk
  | false =>
    rw [hId] at hOk
    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    cases hBud : (lratWork claim cert).fits b with
    | false => rw [hBud] at hOk; cases hOk
    | true =>
      rw [hBud] at hOk
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
      cases hRun : runLratSteps claim.cnf cert.steps with
      | none => rw [hRun] at hOk; cases hOk
      | some finalDb =>
        rw [hRun] at hOk
        dsimp only at hOk
        cases hEmpty : finalDb.contains ([] : CnfClause) with
        | false => rw [hEmpty] at hOk; cases hOk
        | true =>
          intro assign
          cases hSat : evalCnf assign claim.cnf with
          | false => rfl
          | true =>
            have hFinSat : evalCnf assign finalDb = true :=
              runLratSteps_sound assign cert.steps claim.cnf finalDb hSat hRun
            have hEmptyMem : ([] : CnfClause) ∈ finalDb := List.contains_iff_mem.mp hEmpty
            have hEmptyTrue : evalClause assign [] = true :=
              List.all_eq_true.mp hFinSat [] hEmptyMem
            cases hEmptyTrue

/-- Sample UNSAT CNF `(x₀) ∧ (¬x₀)` certified by 1 RUP step deriving `[]`. -/
@[expose] def sampleLratClaim : LratClaim :=
  { claimId := 1, cnf := [[⟨0, true⟩], [⟨0, false⟩]] }

@[expose] def sampleLratCert : LratCert :=
  { claimId := 1, steps := [{ newClause := [], hints := [0, 1] }] }

@[expose] def changedLrat : LratClaim := { claimId := 1, cnf := [[⟨0, true⟩]] }

theorem lrat_same_id_refused (m : ExecModel) (b : Nat) :
    checkLrat m b changedLrat sampleLratCert ≠ .ok := by
  unfold checkLrat
  cases (lratWork changedLrat sampleLratCert).fits b <;> intro h <;> cases h

/-- The same two valid hint indices fail when only the second polarity changes. -/
theorem lrat_polarity_refusal_witness :
    checkLrat .kernelOnly 7 ⟨1, [[⟨0, true⟩], [⟨0, true⟩]]⟩ sampleLratCert =
      .refused .rupStepFailed := by
  rfl

/-- A derived clause receives index two and is available at the following step. -/
theorem lrat_derived_index_witness :
    runLratSteps sampleLratClaim.cnf [⟨[⟨0, true⟩], [0]⟩, ⟨[], [2, 1]⟩] =
      some [[⟨0, true⟩], [⟨0, false⟩], [⟨0, true⟩], []] := rfl

theorem lrat_hint_budget_witness :
    checkLrat .kernelOnly 6 sampleLratClaim sampleLratCert = .refused .budgetExceeded ∧
    checkLrat .kernelOnly 7 sampleLratClaim sampleLratCert = .ok := ⟨rfl, rfl⟩

/-- Register a mode-independent kernel checker. A single certificate must
succeed on one claim and be rejected on another at *every* budget. Its
actual error at the successful budget supplies the planted refusal.
Increasing trust acts by identity on acceptance. A rejected certificate
provides no evidence against the underlying claim. -/
@[expose] def registerKernelJudge {Claim Cert Err : Type}
    (run : Nat → Claim → Cert → JudgeVerdict Err) (meaning : Claim → Prop)
    (ok : ∀ b c p, run b c p = .ok → meaning c)
    (mono : ∀ b₁ b₂ c p, b₁ ≤ b₂ → run b₁ c p = .ok → run b₂ c p = .ok)
    (good bad : Claim) (cert : Cert) (budget : Nat) (err : Err)
    (accept : run budget good cert = .ok) (reject : run budget bad cert = .refused err)
    (never : ∀ b, run b bad cert ≠ .ok) : JudgeSpec Claim Cert Err where
  check := Function.const ExecModel run
  Meaning := meaning
  sound := Function.const ExecModel ok
  mono_budget := Function.const ExecModel mono
  mono_trust := fun m n b c p =>
    Function.const (m.le n = true) (@id (run b c p = .ok))
  bindsClaim := ⟨good, bad, cert, fun h => never budget (h ▸ accept),
    ⟨.kernelOnly, budget, accept⟩, Function.const ExecModel never⟩
  inhabited_good := ⟨.kernelOnly, budget, good, cert, accept⟩
  planted_bad := ⟨.kernelOnly, budget, bad, cert, err, reject⟩
  refutes := Function.const Err false
  refuted := fun _ b c p e =>
    Function.const (run b c p = .refused e) (fun h : false = true => False.elim (Bool.false_ne_true h))

/-- **Registered Reflective `JudgeSpec` (i): `lratRupJudgeSpec` (`R_lrat_rup`).** -/
@[expose] def lratRupJudgeSpec : JudgeSpec LratClaim LratCert LratErr :=
  registerKernelJudge (checkLrat .kernelOnly)
    (fun claim => ∀ assign : Nat → Bool, evalCnf assign claim.cnf = false)
    (checkLrat_sound .kernelOnly)
    (by
      intro b₁ b₂ claim cert hLe hOk
      unfold checkLrat at hOk ⊢
      cases hId : (cert.claimId != claim.claimId) with
      | true => rw [hId] at hOk; cases hOk
      | false =>
        rw [hId] at hOk
        simp only [Bool.false_eq_true, ↓reduceIte] at hOk ⊢
        cases hB1 : (lratWork claim cert).fits b₁ with
        | false => rw [hB1] at hOk; cases hOk
        | true =>
          have hLenLe := WorkScan.fits_mono hB1 hLe
          rw [hB1] at hOk
          simp only [hLenLe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
          exact hOk)
    sampleLratClaim changedLrat sampleLratCert 7 .rupStepFailed
    lrat_hint_budget_witness.2 rfl (lrat_same_id_refused .kernelOnly)

/-! ## 3. Reflective `CertCut` Judge (ii): `farkasJudgeSpec` (`R_farkas`) -/

@[expose] public section
/-- Integer linear inequality $\sum_j c_j x_j \ge \mathrm{rhs}$. -/
structure LinIneq where
  coeffs : List Int
  rhs    : Int
  deriving DecidableEq, Repr

structure FarkasClaim where
  claimId : Nat
  ineqs   : List LinIneq
  deriving DecidableEq, Repr

structure FarkasCert where
  claimId     : Nat
  multipliers : List Nat
  deriving DecidableEq, Repr
end

inductive FarkasErr where
  | claimIdMismatch
  | lengthMismatch
  | budgetExceeded
  | nonzeroCombination
  | nonPositiveRhs
  deriving DecidableEq, Repr

@[expose] def evalLinExpr (x : Nat → Int) : Nat → List Int → Int
  | _, [] => 0
  | i, c :: cs => c * x i + evalLinExpr x (i + 1) cs

@[expose] def satisfiesIneq (x : Nat → Int) (iq : LinIneq) : Prop :=
  evalLinExpr x 0 iq.coeffs ≥ iq.rhs

@[expose] def satisfiesAll (x : Nat → Int) (iqs : List LinIneq) : Prop :=
  ∀ iq, iq ∈ iqs → satisfiesIneq x iq

/-- Closed concrete witness for `satisfiesIneq` and `satisfiesAll`. -/
theorem satisfiesAll_concrete_witness :
    satisfiesAll (fun _ => (2 : Int)) [{ coeffs := [1], rhs := 1 }] ∧
    satisfiesIneq (fun _ => (2 : Int)) { coeffs := [1], rhs := 1 } := by
  have hOne : satisfiesIneq (fun _ => (2 : Int)) { coeffs := [1], rhs := 1 } := by
    simp [satisfiesIneq, evalLinExpr]
  refine ⟨fun iq hMem => ?_, hOne⟩
  cases List.mem_singleton.mp hMem
  exact hOne

@[expose] def zipAddInt : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: zipAddInt xs ys

@[expose] def combineCoeffs : List Nat → List LinIneq → List Int
  | [], _ => []
  | _, [] => []
  | lam :: lams, iq :: iqs =>
    -- Finish the suffix before allocating the scaled row.
    let tail := combineCoeffs lams iqs
    zipAddInt (iq.coeffs.map (fun c => (lam : Int) * c)) tail

@[expose] def combineRhs : List Nat → List LinIneq → Int
  | [], _ => 0
  | _, [] => 0
  | lam :: lams, iq :: iqs => (lam : Int) * iq.rhs + combineRhs lams iqs

/-- Charge the multiplier vector, each RHS and every coefficient, including
zeros. The tail-recursive scan does not materialize the combination. -/
@[expose] def farkasWork (ineqs : List LinIneq) (mults : List Nat) : Nat :=
  ineqs.foldl (fun n iq => n + 1 + iq.coeffs.length) mults.length

/-- Total Farkas linear-infeasibility certificate checker. -/
@[expose] def checkFarkas (_ : ExecModel) (budget : Nat) (claim : FarkasClaim) (cert : FarkasCert) :
    JudgeVerdict FarkasErr :=
  if cert.claimId != claim.claimId then
    .refused .claimIdMismatch
  else if cert.multipliers.length != claim.ineqs.length then
    .refused .lengthMismatch
  else if !(decide (farkasWork claim.ineqs cert.multipliers ≤ budget)) then
    .refused .budgetExceeded
  else
    let combC := combineCoeffs cert.multipliers claim.ineqs
    let combR := combineRhs cert.multipliers claim.ineqs
    if !(combC.all (fun c => decide (c = 0))) then
      .refused .nonzeroCombination
    else if !(decide (combR > 0)) then
      .refused .nonPositiveRhs
    else
      .ok

private theorem evalLinExpr_zipAddInt (x : Nat → Int) :
    (xs ys : List Int) → (base : Nat) →
    evalLinExpr x base (zipAddInt xs ys) = evalLinExpr x base xs + evalLinExpr x base ys
  | [], ys, base => by simp [zipAddInt, evalLinExpr]
  | c :: cs, [], base => by simp [zipAddInt, evalLinExpr]
  | c₁ :: cs₁, c₂ :: cs₂, base => by
    simp only [zipAddInt, evalLinExpr, evalLinExpr_zipAddInt x cs₁ cs₂ (base + 1), Int.add_mul]
    omega

private theorem evalLinExpr_scale (x : Nat → Int) (k : Int) :
    (cs : List Int) → (base : Nat) →
    evalLinExpr x base (cs.map (fun c => k * c)) = k * evalLinExpr x base cs
  | [], _ => by simp [evalLinExpr]
  | c :: cs, base => by
    simp only [List.map, evalLinExpr, evalLinExpr_scale x k cs (base + 1),
      Int.mul_add, Int.mul_assoc]

private theorem evalLinExpr_all_zero (x : Nat → Int) :
    (cs : List Int) → (base : Nat) →
    cs.all (fun c => decide (c = 0)) = true → evalLinExpr x base cs = 0
  | [], _, _ => rfl
  | c :: cs, base, hAll => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hAll
    rw [hAll.1]
    simp only [evalLinExpr, Int.zero_mul, Int.zero_add]
    exact evalLinExpr_all_zero x cs (base + 1) hAll.2

private theorem combine_ge (x : Nat → Int) :
    (lams : List Nat) → (iqs : List LinIneq) →
    satisfiesAll x iqs →
    evalLinExpr x 0 (combineCoeffs lams iqs) ≥ combineRhs lams iqs
  | [], _, _ => by simp [combineCoeffs, combineRhs, evalLinExpr]
  | _ :: _, [], _ => by simp [combineCoeffs, combineRhs, evalLinExpr]
  | lam :: lams, iq :: iqs, hSat => by
    simp only [combineCoeffs, combineRhs, evalLinExpr_zipAddInt, evalLinExpr_scale]
    have hHead : evalLinExpr x 0 iq.coeffs ≥ iq.rhs := hSat iq (.head _)
    have hTail : evalLinExpr x 0 (combineCoeffs lams iqs) ≥ combineRhs lams iqs :=
      combine_ge x lams iqs (fun q hq => hSat q (.tail _ hq))
    have hNonNeg : (0 : Int) ≤ (lam : Int) := Int.natCast_nonneg lam
    have hMul : (lam : Int) * iq.rhs ≤ (lam : Int) * evalLinExpr x 0 iq.coeffs :=
      Int.mul_le_mul_of_nonneg_left hHead hNonNeg
    omega

theorem checkFarkas_budget (m : ExecModel) (b : Nat) (claim : FarkasClaim) (cert : FarkasCert)
    (h : checkFarkas m b claim cert = .ok) : farkasWork claim.ineqs cert.multipliers ≤ b := by
  unfold checkFarkas at h
  split at h
  · cases h
  split at h
  · cases h
  cases he : decide (farkasWork claim.ineqs cert.multipliers ≤ b) with
  | false => rw [he] at h; cases h
  | true => exact of_decide_eq_true he

/-- **Farkas Infeasibility Soundness (`checkFarkas_sound`):**
If `checkFarkas` accepts `(claim, cert)`, no integer assignment `x : Nat → Int` can satisfy all
inequalities in `claim.ineqs`. -/
theorem checkFarkas_sound (m : ExecModel) (b : Nat) (claim : FarkasClaim) (cert : FarkasCert)
    (hOk : checkFarkas m b claim cert = .ok) :
    ¬ ∃ x : Nat → Int, satisfiesAll x claim.ineqs := by
  unfold checkFarkas at hOk
  cases hId : (cert.claimId != claim.claimId) with
  | true => rw [hId] at hOk; cases hOk
  | false =>
    rw [hId] at hOk
    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    cases hLen : (cert.multipliers.length != claim.ineqs.length) with
    | true => rw [hLen] at hOk; cases hOk
    | false =>
      rw [hLen] at hOk
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk
      cases hBud : decide (farkasWork claim.ineqs cert.multipliers ≤ b) with
      | false => rw [hBud] at hOk; cases hOk
      | true =>
        rw [hBud] at hOk
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
        cases hZero : (combineCoeffs cert.multipliers claim.ineqs).all (fun c => decide (c = 0)) with
        | false => rw [hZero] at hOk; cases hOk
        | true =>
          rw [hZero] at hOk
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
          cases hPos : decide (combineRhs cert.multipliers claim.ineqs > 0) with
          | false => rw [hPos] at hOk; cases hOk
          | true =>
            intro ⟨x, hSat⟩
            have hGe := combine_ge x cert.multipliers claim.ineqs hSat
            have hEq0 := evalLinExpr_all_zero x (combineCoeffs cert.multipliers claim.ineqs) 0 hZero
            have hGt0 : combineRhs cert.multipliers claim.ineqs > 0 := of_decide_eq_true hPos
            omega

@[expose] def sampleFarkasClaim : FarkasClaim :=
  { claimId := 1
    ineqs   := [{ coeffs := [1], rhs := 1 }, { coeffs := [-1], rhs := 0 }] }

@[expose] def sampleFarkasCert : FarkasCert :=
  { claimId := 1, multipliers := [1, 1] }

@[expose] def changedFarkas : FarkasClaim :=
  { claimId := 1, ineqs := [{ coeffs := [1], rhs := 1 }, { coeffs := [1], rhs := 0 }] }

theorem farkas_same_id_refused (m : ExecModel) (b : Nat) :
    checkFarkas m b changedFarkas sampleFarkasCert ≠ .ok := by
  unfold checkFarkas
  cases decide (farkasWork changedFarkas.ineqs sampleFarkasCert.multipliers ≤ b) <;> intro h <;> cases h

/-- **Registered Reflective `JudgeSpec` (ii): `farkasJudgeSpec` (`R_farkas`).** -/
@[expose] def farkasJudgeSpec : JudgeSpec FarkasClaim FarkasCert FarkasErr :=
  registerKernelJudge (checkFarkas .kernelOnly)
    (fun claim => ¬ ∃ x : Nat → Int, satisfiesAll x claim.ineqs)
    (checkFarkas_sound .kernelOnly)
    (by
      intro b₁ b₂ claim cert hLe hOk
      have hB1 := checkFarkas_budget .kernelOnly b₁ claim cert hOk
      have hB2 := Nat.le_trans hB1 hLe
      simp only [checkFarkas, hB1, hB2, decide_true] at hOk ⊢
      exact hOk)
    sampleFarkasClaim changedFarkas sampleFarkasCert 6 .nonzeroCombination
    rfl rfl (farkas_same_id_refused .kernelOnly)

/-- A valid one-row contradiction. Its width determines the cutoff. -/
theorem farkasCheck_wide_row_insufficient_fuel_rejected :
    let c : FarkasClaim := ⟨1, [⟨[0, 0, 0, 0, 0, 0, 0, 0], 1⟩]⟩
    let p : FarkasCert := ⟨1, [1]⟩
    farkasJudgeSpec.check .kernelOnly 1 c p = .refused .budgetExceeded ∧
    farkasJudgeSpec.check .kernelOnly 9 c p = .refused .budgetExceeded ∧
    farkasJudgeSpec.check .kernelOnly 10 c p = .ok :=
  ⟨rfl, rfl, rfl⟩

end Aurora.Lithium
