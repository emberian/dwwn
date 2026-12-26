module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.ZkBook.Constraints

/-! # What a satisfied book circuit means

`zkBookCircuit_sat_implies_valid` decodes the private wires region by region.
The arena and conversion regions give one `AurmBundle` that carries the
goal's nodes as a prefix, its environment and its rule table, and which the
kernel's conversion checker accepts at the goal's two handles. The derivation
region gives a tape that `checkArenaDerivTape` accepts for the goal's
conclusion. The propagation region gives a trace that `runLratSteps` runs to
the empty clause.

`book_sound` turns this into the truth of the conclusion, for every
interpretation under which the goal's rules are sound. The hidden nodes do
not appear in it: the conversion is stated in the public arena.
-/

set_option autoImplicit false

public section

namespace Aurora.Lithium.ZkCircuit

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge
open Aurora.Exec.FieldsSoA
open Aurora.Proof.ProvableCircuit
open Aurora.Proof.PresSquares
open Aurora.MicroKernel.AuroracMicro

/-! ## The public prefix of the arena -/

/-- A code word determines its five blocks of bits. -/
private theorem codeOf_inj {A : ArenaBounds} (fit : A.bitW ≤ 192)
    {s q a b c s' q' a' b' c' : Nat → Bool}
    (h : codeOf A s q a b c = codeOf A s' q' a' b' c') :
    (∀ k < numShapes, s k = s' k) ∧ (∀ k < A.pbits, q k = q' k) ∧
    (∀ k < A.hbits, a k = a' k) ∧ (∀ k < A.hbits, b k = b' k) ∧ (∀ k < A.hbits, c k = c' k) := by
  have fit' : numShapes + A.pbits + 3 * A.hbits ≤ 192 := fit
  have bits (s q a b c : Nat → Bool) (j : Nat) (hj : j < 192) :
      tb (codeOf A s q a b c) j =
        (((decide (0 ≤ j ∧ j < 0 + numShapes) && s (j - 0)) ^^
          (decide (numShapes ≤ j ∧ j < numShapes + A.pbits) && q (j - numShapes))) ^^
        (((decide (numShapes + A.pbits ≤ j ∧ j < numShapes + A.pbits + A.hbits) &&
            a (j - (numShapes + A.pbits))) ^^
          (decide (numShapes + A.pbits + A.hbits ≤ j ∧
            j < numShapes + A.pbits + A.hbits + A.hbits) &&
            b (j - (numShapes + A.pbits + A.hbits)))) ^^
          (decide (numShapes + A.pbits + 2 * A.hbits ≤ j ∧
            j < numShapes + A.pbits + 2 * A.hbits + A.hbits) &&
            c (j - (numShapes + A.pbits + 2 * A.hbits))))) := by
    simp only [codeOf, headOf, tb_add]
    rw [tb_pack s _ _ (by omega) j hj, tb_pack q _ _ (by omega) j hj,
      tb_pack a _ _ (by omega) j hj, tb_pack b _ _ (by omega) j hj,
      tb_pack c _ _ (by omega) j hj]
  have at_ (j : Nat) (hj : j < 192) := (bits s q a b c j hj).symm.trans
    ((congrArg (fun x => tb x j) h).trans (bits s' q' a' b' c' j hj))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have e := at_ k (by omega)
    have y : 0 ≤ k ∧ k < 0 + numShapes := by omega
    have n1 : ¬ (numShapes ≤ k ∧ k < numShapes + A.pbits) := by omega
    have n2 : ¬ (numShapes + A.pbits ≤ k ∧ k < numShapes + A.pbits + A.hbits) := by omega
    have n3 : ¬ (numShapes + A.pbits + A.hbits ≤ k ∧
      k < numShapes + A.pbits + A.hbits + A.hbits) := by omega
    have n4 : ¬ (numShapes + A.pbits + 2 * A.hbits ≤ k ∧
      k < numShapes + A.pbits + 2 * A.hbits + A.hbits) := by omega
    simpa only [decide_eq_true y, decide_eq_false n1, decide_eq_false n2, decide_eq_false n3,
      decide_eq_false n4, Bool.true_and, Bool.false_and, Bool.xor_false, Nat.sub_zero] using e
  · intro k hk
    have e := at_ (numShapes + k) (by omega)
    have y : numShapes ≤ numShapes + k ∧ numShapes + k < numShapes + A.pbits := by omega
    have n1 : ¬ (0 ≤ numShapes + k ∧ numShapes + k < 0 + numShapes) := by omega
    have n2 : ¬ (numShapes + A.pbits ≤ numShapes + k ∧
      numShapes + k < numShapes + A.pbits + A.hbits) := by omega
    have n3 : ¬ (numShapes + A.pbits + A.hbits ≤ numShapes + k ∧
      numShapes + k < numShapes + A.pbits + A.hbits + A.hbits) := by omega
    have n4 : ¬ (numShapes + A.pbits + 2 * A.hbits ≤ numShapes + k ∧
      numShapes + k < numShapes + A.pbits + 2 * A.hbits + A.hbits) := by omega
    simpa only [decide_eq_true y, decide_eq_false n1, decide_eq_false n2, decide_eq_false n3,
      decide_eq_false n4, Bool.true_and, Bool.false_and, Bool.xor_false, Bool.false_xor,
      Nat.add_sub_cancel_left] using e
  · intro k hk
    have e := at_ (numShapes + A.pbits + k) (by omega)
    have y : numShapes + A.pbits ≤ numShapes + A.pbits + k ∧
      numShapes + A.pbits + k < numShapes + A.pbits + A.hbits := by omega
    have n1 : ¬ (0 ≤ numShapes + A.pbits + k ∧ numShapes + A.pbits + k < 0 + numShapes) := by omega
    have n2 : ¬ (numShapes ≤ numShapes + A.pbits + k ∧
      numShapes + A.pbits + k < numShapes + A.pbits) := by omega
    have n3 : ¬ (numShapes + A.pbits + A.hbits ≤ numShapes + A.pbits + k ∧
      numShapes + A.pbits + k < numShapes + A.pbits + A.hbits + A.hbits) := by omega
    have n4 : ¬ (numShapes + A.pbits + 2 * A.hbits ≤ numShapes + A.pbits + k ∧
      numShapes + A.pbits + k < numShapes + A.pbits + 2 * A.hbits + A.hbits) := by omega
    simpa only [decide_eq_true y, decide_eq_false n1, decide_eq_false n2, decide_eq_false n3,
      decide_eq_false n4, Bool.true_and, Bool.false_and, Bool.xor_false, Bool.false_xor,
      Nat.add_sub_cancel_left] using e
  · intro k hk
    have e := at_ (numShapes + A.pbits + A.hbits + k) (by omega)
    have y : numShapes + A.pbits + A.hbits ≤ numShapes + A.pbits + A.hbits + k ∧
      numShapes + A.pbits + A.hbits + k < numShapes + A.pbits + A.hbits + A.hbits := by omega
    have n1 : ¬ (0 ≤ numShapes + A.pbits + A.hbits + k ∧
      numShapes + A.pbits + A.hbits + k < 0 + numShapes) := by omega
    have n2 : ¬ (numShapes ≤ numShapes + A.pbits + A.hbits + k ∧
      numShapes + A.pbits + A.hbits + k < numShapes + A.pbits) := by omega
    have n3 : ¬ (numShapes + A.pbits ≤ numShapes + A.pbits + A.hbits + k ∧
      numShapes + A.pbits + A.hbits + k < numShapes + A.pbits + A.hbits) := by omega
    have n4 : ¬ (numShapes + A.pbits + 2 * A.hbits ≤ numShapes + A.pbits + A.hbits + k ∧
      numShapes + A.pbits + A.hbits + k < numShapes + A.pbits + 2 * A.hbits + A.hbits) := by omega
    simpa only [decide_eq_true y, decide_eq_false n1, decide_eq_false n2, decide_eq_false n3,
      decide_eq_false n4, Bool.true_and, Bool.false_and, Bool.xor_false, Bool.false_xor,
      Nat.add_sub_cancel_left] using e
  · intro k hk
    have e := at_ (numShapes + A.pbits + 2 * A.hbits + k) (by omega)
    have y : numShapes + A.pbits + 2 * A.hbits ≤ numShapes + A.pbits + 2 * A.hbits + k ∧
      numShapes + A.pbits + 2 * A.hbits + k < numShapes + A.pbits + 2 * A.hbits + A.hbits := by omega
    have n1 : ¬ (0 ≤ numShapes + A.pbits + 2 * A.hbits + k ∧
      numShapes + A.pbits + 2 * A.hbits + k < 0 + numShapes) := by omega
    have n2 : ¬ (numShapes ≤ numShapes + A.pbits + 2 * A.hbits + k ∧
      numShapes + A.pbits + 2 * A.hbits + k < numShapes + A.pbits) := by omega
    have n3 : ¬ (numShapes + A.pbits ≤ numShapes + A.pbits + 2 * A.hbits + k ∧
      numShapes + A.pbits + 2 * A.hbits + k < numShapes + A.pbits + A.hbits) := by omega
    have n4 : ¬ (numShapes + A.pbits + A.hbits ≤ numShapes + A.pbits + 2 * A.hbits + k ∧
      numShapes + A.pbits + 2 * A.hbits + k < numShapes + A.pbits + A.hbits + A.hbits) := by omega
    simpa only [decide_eq_true y, decide_eq_false n1, decide_eq_false n2, decide_eq_false n3,
      decide_eq_false n4, Bool.true_and, Bool.false_and, Bool.xor_false, Bool.false_xor,
      Nat.add_sub_cancel_left] using e

/-- A code wire that carries the word of a public node decodes to that node. -/
theorem prefix_node {A : ArenaBounds} {o i t : Nat} {w : Array W} {nd : ArenaNode24} (ok : A.Ok)
    (f : NodeFacts A o w i t) (good : nodeOk A nd = true)
    (h : wv w (A.cd o i) = nodeWord A nd) : arenaNode A o w i = nd := by
  unfold nodeOk at good
  unfold nodeWord at h
  cases parts : nodeParts nd with
  | none => rw [parts] at good; cases good
  | some x =>
    obtain ⟨sh, q, a, b, c⟩ := x
    rw [parts] at good h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at good
    obtain ⟨same, hq, ha, hb, hc⟩ := good
    obtain ⟨es, eq, ea, eb, ec⟩ := codeOf_inj ok.1 (f.codeW.symm.trans h)
    have code := es sh.code (Sh.code_lt sh)
    simp only [f.hot.2.2 _ (Sh.code_lt sh), rd_bit, decide_eq_decide] at code
    have hit : sh.code = t := code.mpr trivial
    have shape : arenaShape A o w i = sh := by rw [arenaShape_eq f, ← hit, shAt_code]
    have num {n : Nat} {f : Nat → Bool} {x : Nat} (hx : x < 2 ^ n) (e : ∀ k < n, f k = x.testBit k) :
        natOf f n = x := (natOf_congr e).trans (natOf_testBit_of_lt hx)
    unfold arenaNode
    rw [shape, ← same]
    show sh.node (natOf _ _) [natOf _ _, natOf _ _, natOf _ _] = _
    rw [num hq eq, num ha ea, num hb eb, num hc ec]

/-! ## The formula -/

/-- A canonical clause has the literals of the clause it was read from. -/
private theorem canon_clause (assign : Nat → Bool) (V : Nat) (cl : CnfClause)
    (small : ∀ l ∈ cl, l.var < V) :
    evalClause assign (clauseOf V (maskOf cl)) = evalClause assign cl := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalClause, List.any_eq_true]
  constructor
  · rintro ⟨l, mem, hit⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp mem
    exact ⟨_, List.contains_iff_mem.mp (List.mem_filter.mp hj).2, hit⟩
  · rintro ⟨l, mem, hit⟩
    have lt : litIx l < 2 * V := by
      have := small l mem
      unfold litIx
      split <;> omega
    refine ⟨l, List.mem_map.mpr ⟨litIx l, List.mem_filter.mpr ⟨List.mem_range.mpr lt, ?_⟩,
      litOf_litIx l⟩, hit⟩
    show cl.contains (litOf (litIx l)) = true
    rw [litOf_litIx]
    exact List.contains_iff_mem.mpr mem

theorem canon_eval (assign : Nat → Bool) (V : Nat) (cnf : CnfFormula)
    (small : ∀ cl ∈ cnf, ∀ l ∈ cl, l.var < V) (h : evalCnf assign cnf = true) :
    evalCnf assign (canonCnf V cnf) = true := by
  unfold evalCnf canonCnf at *
  rw [List.all_eq_true] at h ⊢
  intro cl mem
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
  have lt := List.mem_range.mp hc
  have at_ : cnf.getD c [] = cnf[c] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some]
  have inside : cnf[c] ∈ cnf := List.getElem_mem lt
  rw [at_, canon_clause assign V _ (small _ inside)]
  exact h _ inside

/-! ## Decoding the book -/

namespace BookStatement

variable (S : BookStatement) (w : Array W)

/-- The bundle the private wires encode, in the kernel's own format. -/
@[expose] def decode : AurmBundle where
  maxTrust := S.goal.trust
  maxArenaBytes := 0
  lobBudget := S.goal.lobCap
  camNodes := tapeNodes S.tape w
  envEntries := S.goal.env
  targetConvLhsH := S.goal.lhs
  targetConvRhsH := S.goal.rhs
  convSteps := S.tape.convSteps S.tapeAt w
  groundArena := S.ground
  rules := S.goal.registry
  targetConclH := S.target
  derivSteps := S.deriv.tape S.derivAt w

/-- The refutation the private wires encode. -/
@[expose] def refutation : List LratStep := ZkCircuit.rupSteps S.rup 0 w

/-- Everything the circuit checks, stated with the kernel's checkers. -/
structure Valid : Prop where
  /-- The decoded nodes, interned in order, are a valid arena. -/
  arena : (internAll (S.decode w).camNodes.toList).checkHomoiconicArenaValid = true
  /-- That arena continues the goal's. -/
  extends_ : ∃ hidden, (S.decode w).camNodes = S.goal.arena.nodes ++ hidden
  conversion : checkAurmConvTape (S.decode w) = some (S.goal.lhs, S.goal.rhs)
  derivation : checkArenaDerivTape S.ground S.goal.registry S.goal.trust S.goal.lobCap
    (S.decode w).derivSteps = some S.target
  conclusion : groundArenaDecode S.ground S.target = some S.goal.conclusion
  refuted : ∃ db, runLratSteps (canonCnf S.vars S.cnf) (S.refutation w) = some db ∧
    ([] : CnfClause) ∈ db

end BookStatement

/-! ## Soundness -/

private theorem unfoldings_checked {nodes : Array AurmCamNode} {env : Array AurmEnvEntry}
    {q : Nat × Nat} (h : q ∈ unfoldings nodes env) : checkDelta nodes env q.1 q.2 = true := by
  unfold unfoldings at h
  obtain ⟨l, _, mem⟩ := List.mem_flatMap.mp h
  exact (List.mem_filter.mp mem).2

/-- An unfolding of a public node stays valid when nodes are added. -/
private theorem checkDelta_extend {nodes extra : Array AurmCamNode} {env : Array AurmEnvEntry}
    {l r : Nat} (h : checkDelta nodes env l r = true) :
    checkDelta (nodes ++ extra) env l r = true := by
  unfold checkDelta at h ⊢
  cases hl : nodes[l]? with
  | none => rw [hl] at h; cases h
  | some nd =>
    have lt := (Array.getElem?_eq_some_iff.mp hl).choose
    rw [hl] at h
    rw [Array.getElem?_append_left lt, hl]
    simp only at h ⊢
    split at h
    · split at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Array.size_append] at h ⊢
        exact ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.le_add_right _ _)⟩
      · cases h
    · cases h

/-- **A satisfied book circuit carries a valid book.** For every statement
that passes the receiver's public check and every assignment of the private
wires that satisfies the rows, the decoded arena is valid and continues the
public one, the kernel accepts the decoded conversion tape at the goal's
handles and the decoded derivation tape at its conclusion, and the decoded
trace refutes the formula. -/
theorem zkBookCircuit_sat_implies_valid (S : BookStatement) (w : Array W)
    (pub : S.publicOk = true)
    (sat : S.circuit.evalClear F S.inputs w = true) : S.Valid w := by
  have rows := (evalClear_iff _ _ _ _).mp sat
  unfold BookStatement.rows at rows
  have rows := (List.forall_mem_append.mp rows).1
  rw [List.forall_mem_append, List.forall_mem_append, List.forall_mem_append,
    List.forall_mem_append] at rows
  obtain ⟨⟨⟨⟨rupR, arenaR⟩, prefixR⟩, tapeR⟩, derivR⟩ := rows
  simp only [BookStatement.publicOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at pub
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, nodesOk⟩, _⟩, rupOk, tapeOk, hl, hr, _⟩, derivOk⟩, concl⟩ := pub
  have arenaOk : S.arena.Ok := tapeOk.1
  obtain ⟨facts, distinct⟩ := arena_facts arenaOk arenaR
  have A : ArenaFacts S.tape w := ⟨facts, distinct⟩
  have wider (i : Nat) (h : i < S.pub) : i < S.tape.N :=
    Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
  have csize : (tapeNodes S.tape w).size = S.tape.N := by
    rw [List.size_toArray, arenaNodes, List.length_map, List.length_range]
  have agree : ∀ i < S.pub, (tapeNodes S.tape w)[i]? = S.goal.arena.nodes[i]? := by
    intro i hi
    have at_ : S.goal.arena.nodes[i]? = some S.goal.arena.nodes[i] := Array.getElem?_eq_getElem hi
    obtain ⟨t, f⟩ := A.node i (wider i hi)
    have r := (holds_zeroRow _ _ w).mp ((forall_fam _ _ _ _).mp prefixR i hi)
    rw [Aff.val_add, Aff.val_wire, Aff.val_const, at_, Option.getD_some] at r
    rw [tapeNodes_get (wider i hi), at_]
    exact congrArg some (prefix_node arenaOk f
      (nodesOk _ (Array.mem_def.mp (Array.getElem_mem hi))) (add_eq_zero r))
  have ext : ∃ hidden, tapeNodes S.tape w = S.goal.arena.nodes ++ hidden := by
    refine ⟨(tapeNodes S.tape w).extract S.pub S.tape.N, ?_⟩
    apply Array.ext_getElem?
    intro i
    by_cases hi : i < S.pub
    · rw [Array.getElem?_append_left hi, agree i hi]
    · rw [Array.getElem?_append_right (Nat.le_of_not_lt hi), Array.getElem?_extract, csize]
      by_cases hn : i < S.tape.N
      · have a : i - S.pub < min S.tape.N S.tape.N - S.pub := by omega
        have e : S.pub + (i - S.pub) = i := by omega
        rw [ite_eq_left a, e]
      · have a : ¬ (i - S.pub < min S.tape.N S.tape.N - S.pub) := by omega
        rw [ite_eq_right a]
        exact Array.getElem?_eq_none (by rw [csize]; omega)
  obtain ⟨hidden, same⟩ := ext
  have replay := replay_sound tapeOk A (wider _ hl) (wider _ hr) tapeR (S.decode w) rfl rfl (by
    intro q hq
    show checkDelta (tapeNodes S.tape w) S.goal.env q.1 q.2 = true
    rw [same]
    exact checkDelta_extend (unfoldings_checked hq))
  obtain ⟨a, ha⟩ := tape_arena tapeOk A
  refine ⟨?_, ⟨hidden, same⟩, ?_, deriv_sound S.deriv S.derivAt _ w derivOk derivR, concl,
    rup_sound S.rup 0 S.cnf w rupOk rfl rupR⟩
  · exact (arena_sound S.arena S.arenaAt _ w arenaOk arenaR).2
  · rw [checkAurmConvTape_eq_bind]
    show (toCamArena? (tapeNodes S.tape w)).bind _ = _
    rw [ha]
    exact replay

/-- **Truth of the conclusion.** Under any interpretation for which the goal's
own rules are sound, a satisfied book circuit makes the goal's conclusion
true. The premises on the interpretation are those of rooted replay, and the
conversion they receive is a conversion in the public arena. -/
theorem book_sound (S : BookStatement) (w : Array W) (pub : S.publicOk = true)
    (sat : S.circuit.evalClear F S.inputs w = true) (Sem : GroundTerm → Prop)
    (sound : RootedRulesSound S.goal Sem) : Sem S.goal.conclusion := by
  have valid := zkBookCircuit_sat_implies_valid S w pub sat
  simp only [BookStatement.publicOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at pub
  obtain ⟨⟨⟨⟨⟨⟨⟨lrat, _⟩, vars⟩, _⟩, bodies⟩, _, _, hl, hr, root⟩, _⟩, _⟩ := pub
  -- The conversion, moved to the public arena.
  obtain ⟨hidden, same⟩ := valid.extends_
  obtain ⟨a, ha, _, x, y, hx, hy, rel⟩ := checkAurmConvTape_sound _ valid.conversion
  rw [same] at ha
  obtain ⟨a₀, ha₀, get⟩ := toCamArena?_prefix ha
  let b : AurmBundle := { S.decode w with camNodes := S.goal.arena.nodes }
  have env : b.toGlobalEnv = (S.decode w).toGlobalEnv := by
    funext id
    show (toCamArena? S.goal.arena.nodes).bind _ = (toCamArena? (S.decode w).camNodes).bind _
    rw [same, ha, ha₀]
    show AurmBundle.envAt _ a₀ id = AurmBundle.envAt _ a id
    unfold AurmBundle.envAt
    show ((findEnvEntry S.goal.env id).bind fun e => (arenaGet? a₀ e.bodyH).bind _) =
      ((findEnvEntry S.goal.env id).bind fun e => (arenaGet? a e.bodyH).bind _)
    cases found : findEnvEntry S.goal.env id with
    | none => rfl
    | some e =>
      have mem : e ∈ S.goal.env.toList := List.mem_of_find?_eq_some found
      show (arenaGet? a₀ e.bodyH).bind _ = (arenaGet? a e.bodyH).bind _
      rw [get _ (bodies e mem)]
  have steps : b.convSteps.size = S.goal.convRoot + 1 := by
    show (S.tape.convSteps S.tapeAt w).size = _
    rw [TapeShape.convSteps, List.size_toArray, List.length_map, List.length_range, root]
  have conv : Sem S.goal.convFact := sound.conv b rfl rfl steps
    ⟨a₀, ha₀, .intro ((get _ hl).trans hx) ((get _ hr).trans hy) (env ▸ rel)⟩
  -- The formula has no model.
  obtain ⟨db, ran, empty⟩ := valid.refuted
  have cut : Sem S.goal.cutFact := by
    apply sound.cut
    unfold BookStatement.isLrat at lrat
    unfold BookStatement.cnf at vars ran
    cases payload : S.goal.payload with
    | lrat claim cert =>
      rw [payload] at vars ran
      intro assign
      cases model : evalCnf assign claim.cnf with
      | false => rfl
      | true =>
        have all := runLratSteps_sound assign _ _ db (canon_eval assign S.vars claim.cnf vars model) ran
        exact absurd (List.all_eq_true.mp all _ empty) Bool.false_ne_true
    | farkas c p => rw [payload] at lrat; cases lrat
    | grobner c p => rw [payload] at lrat; cases lrat
    | cc c p => rw [payload] at lrat; cases lrat
  obtain ⟨t, read, truth⟩ := checkArenaDerivTape_sound Sem S.ground S.goal.registry S.goal.trust
    (sound.extend conv cut) S.goal.lobCap _ valid.derivation
  rw [valid.conclusion] at read
  exact Option.some.inj read ▸ truth

end Aurora.Lithium.ZkCircuit
end
