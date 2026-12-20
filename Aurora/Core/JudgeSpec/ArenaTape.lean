module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec.DerivDag

public section

-- Avoid compiler-generated bit masks on the executable replay path.
set_option backward.match.sparseCases false

namespace Aurora.Core.Judge

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Proof.PresSquares

/-! ## 6. `CamHandle`-Indexed `GroundArena` & `ArenaDerivTape` (`8 B` Bindings, `0` Fuel) -/

/-- One hash-consed ground term node inside a `GroundArena`: stores its symbol tag and flat
`Array Nat` of child handles (`c < nodeIdx` topological acyclicity). -/
structure GroundNode where
  symTag       : Nat
  childHandles : Array Nat
  deriving DecidableEq, Repr, Inhabited

/-- Flat hash-consed arena of ground terms: structural equality of two arbitrarily deep
ground terms reduces to ONE `Nat` handle comparison `h₁ == h₂` (`0` tree copying). -/
structure GroundArena where
  nodes : Array GroundNode
  deriving DecidableEq, Repr, Inhabited

/-- Check all child handles in a list are strictly `< idx`. -/
@[expose] def allHandlesLt (idx : Nat) : List Nat → Bool
  | [] => true
  | c :: cs => decide (c < idx) && allHandlesLt idx cs

/-- Check topological acyclicity of all child handles in `G` (`∀ i, ∀ c ∈ G.nodes[i].childHandles, c < i`)
in one linear pass. -/
@[expose] def groundArenaWellFormedLoop (G : GroundArena) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    let idx := G.nodes.size - (rem + 1)
    match G.nodes[idx]? with
    | none => false
    | some nd =>
      allHandlesLt idx nd.childHandles.toList && groundArenaWellFormedLoop G rem

@[expose] def groundArenaWellFormed (G : GroundArena) : Bool :=
  groundArenaWellFormedLoop G G.nodes.size

/-- Structurally recursive `List` option-mapper (avoids `WellFounded.fix` so `rfl` reduces cleanly). -/
@[expose] def mapOptionList {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs =>
    match f x, mapOptionList f xs with
    | some y, some ys => some (y :: ys)
    | _, _ => none

/-- Fuel-bounded canonical decoder from a `GroundArena` handle `h` to a `GroundTerm`,
enforcing strict topological child descent `c < parentH` (pure structural recursion on `fuel`). -/
@[expose] def groundArenaDecodeAt (G : GroundArena) : Nat → Nat → Option GroundTerm
  | 0, _ => none
  | fuel + 1, h =>
    match G.nodes[h]? with
    | none => none
    | some nd =>
      match mapOptionList (fun c => if c < h then groundArenaDecodeAt G fuel c else none)
              nd.childHandles.toList with
      | some args => some (.sym nd.symTag args)
      | none => none

/-- Canonical fuel-free decoder `groundArenaDecode : GroundArena → Nat → Option GroundTerm`. -/
@[expose] def groundArenaDecode (G : GroundArena) (h : Nat) : Option GroundTerm :=
  groundArenaDecodeAt G (h + 1) h

/-- Compact handle-indexed metavariable substitution (`8 B` per `(varId, groundHandle)` binding,
zero recursive `GroundTerm` spine copying). -/
abbrev HandleSubst := List (Nat × Nat)

@[expose] def lookupHandle : HandleSubst → Nat → Option Nat
  | [], _ => none
  | (k, v) :: rest, q => if k == q then some v else lookupHandle rest q

mutual
  /-- Match a schematic `SchemaTerm` directly against a `GroundArena` handle `h` using `σ : HandleSubst`:
  metavariables `?v` check ONE handle comparison `boundH == h` without traversing the ground tree. -/
  @[expose] def matchSchemaHandle (G : GroundArena) (σ : HandleSubst) :
      SchemaTerm → Nat → Bool
    | .mvar v, h =>
      match lookupHandle σ v with
      | some boundH => (boundH == h) && decide (h < G.nodes.size)
      | none => false
    | .sym tag args, h =>
      match G.nodes[h]? with
      | none => false
      | some nd =>
        (nd.symTag == tag) && matchSchemaHandleList G σ h args nd.childHandles.toList

  @[expose] def matchSchemaHandleList (G : GroundArena) (σ : HandleSubst) (parentH : Nat) :
      List SchemaTerm → List Nat → Bool
    | [], [] => true
    | s :: ss, c :: cs =>
      decide (c < parentH) && matchSchemaHandle G σ s c &&
        matchSchemaHandleList G σ parentH ss cs
    | _, _ => false
end

/-- One bottom-up step in a `CamHandle`-indexed `ArenaDerivTape`:
every `pIdx ∈ premIndices` MUST satisfy `pIdx < idx` (acyclic with `0` fuel), and bindings are
flat `(varId, groundHandle)` pairs. -/
structure DerivTapeEntry where
  ruleIdx     : Nat
  bindings    : HandleSubst
  premIndices : List Nat
  conclHandle : Nat
  deriving DecidableEq, Repr

/-- Check all premise patterns of a `DerivTapeEntry` against strictly earlier verified tape handles. -/
@[expose] def checkArenaDerivPrems (G : GroundArena) (σ : HandleSubst)
    (verified : Array Nat) : List SchemaTerm → List Nat → Bool
  | [], [] => true
  | s :: ss, pIdx :: ps =>
    match verified[pIdx]? with
    | none => false
    | some premH =>
      matchSchemaHandle G σ s premH && checkArenaDerivPrems G σ verified ss ps
  | _, _ => false

/-- Check one bottom-up `DerivTapeEntry` against `verified`, returning `(conclHandle, lobRem')`. -/
@[expose] def checkArenaDerivStep (G : GroundArena) (rules : List RuleSchema)
    (maxTrust : ExecModel) (verified : Array Nat) (lobRem : Nat)
    (entry : DerivTapeEntry) : Option (Nat × Nat) :=
  match nthStep? rules entry.ruleIdx with
  | none => none
  | some rule =>
    if rule.minTrust.le maxTrust && decide (rule.lobStepCost ≤ lobRem) then
      if checkArenaDerivPrems G entry.bindings verified rule.premises entry.premIndices &&
         matchSchemaHandle G entry.bindings rule.conclusion entry.conclHandle then
        some (entry.conclHandle, lobRem - rule.lobStepCost)
      else
        none
    else
      none

/-- Single-pass bottom-up loop over `tape : Array DerivTapeEntry` (`0` fuel parameter). -/
@[expose] def runArenaDerivLoop (G : GroundArena) (rules : List RuleSchema)
    (maxTrust : ExecModel) (tape : Array DerivTapeEntry) :
    Nat → Nat → Array Nat → Option (Array Nat)
  | 0, _, verified => some verified
  | rem + 1, lobRem, verified =>
    let idx := tape.size - (rem + 1)
    match tape[idx]? with
    | none => none
    | some entry =>
      match checkArenaDerivStep G rules maxTrust verified lobRem entry with
      | none => none
      | some (conclH, lobRem') =>
        runArenaDerivLoop G rules maxTrust tape rem lobRem' (verified.push conclH)

/-- **$O(|G| + |C|)$ `CamHandle`-Indexed Bottom-Up Derivation Tape Checker (`checkArenaDerivTape`):**
Validates `GroundArena` acyclicity once, then verifies every `DerivTapeEntry` in a single
bottom-up pass (`0` fuel, `8 B` handle bindings, `O(1)` handle matching on metavariables). -/
@[expose] def checkArenaDerivTape (G : GroundArena) (rules : List RuleSchema)
    (maxTrust : ExecModel) (lobBudget : Nat) (tape : Array DerivTapeEntry) : Option Nat :=
  if groundArenaWellFormed G then
    match runArenaDerivLoop G rules maxTrust tape tape.size lobBudget #[] with
    | none => none
    | some verified => verified.back?
  else
    none

private theorem mapOptionList_congr {α β : Type} {f g : α → Option β} :
    (xs : List α) → (∀ x, x ∈ xs → f x = g x) →
    mapOptionList f xs = mapOptionList g xs
  | [], _ => rfl
  | x :: xs, h => by
    unfold mapOptionList
    rw [h x (.head _), mapOptionList_congr xs (fun y hy => h y (.tail _ hy))]

private theorem groundArenaDecodeAt_indep (G : GroundArena) :
    (f₁ f₂ h : Nat) → h < f₁ → h < f₂ →
    groundArenaDecodeAt G f₁ h = groundArenaDecodeAt G f₂ h
  | 0, _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _, 0, _, _, h2 => absurd h2 (Nat.not_lt_zero _)
  | f₁ + 1, f₂ + 1, h, h1, h2 => by
    unfold groundArenaDecodeAt
    cases hN : G.nodes[h]? with
    | none => rfl
    | some nd =>
      dsimp only
      have hKids :
          mapOptionList (fun c => if c < h then groundArenaDecodeAt G f₁ c else none) nd.childHandles.toList =
          mapOptionList (fun c => if c < h then groundArenaDecodeAt G f₂ c else none) nd.childHandles.toList := by
        apply mapOptionList_congr
        intro c _
        by_cases hlt : c < h
        · simp only [hlt, ↓reduceIte]
          exact groundArenaDecodeAt_indep G f₁ f₂ c (by omega) (by omega)
        · simp only [hlt, ↓reduceIte]
      rw [hKids]

private theorem allHandlesLt_mem (idx : Nat) :
    (cs : List Nat) → allHandlesLt idx cs = true → ∀ c, c ∈ cs → c < idx
  | [], _, _, hMem => by cases hMem
  | c :: cs, hAll, x, hMem => by
    unfold allHandlesLt at hAll
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hAll
    cases List.mem_cons.mp hMem with
    | inl hEq => subst hEq; exact hAll.1
    | inr hTl => exact allHandlesLt_mem idx cs hAll.2 x hTl

private theorem groundArenaWellFormedLoop_mem (G : GroundArena) :
    (rem : Nat) → groundArenaWellFormedLoop G rem = true →
    ∀ (idx : Nat), G.nodes.size - rem ≤ idx → idx < G.nodes.size →
      ∃ nd, G.nodes[idx]? = some nd ∧
        ∀ c, c ∈ nd.childHandles.toList → c < idx
  | 0, _, idx, hGe, hLt => by omega
  | rem + 1, hWF, idx, hGe, hLt => by
    unfold groundArenaWellFormedLoop at hWF
    dsimp only at hWF
    cases hGet : G.nodes[G.nodes.size - (rem + 1)]? with
    | none => rw [hGet] at hWF; cases hWF
    | some nd =>
      rw [hGet] at hWF
      simp only [Bool.and_eq_true] at hWF
      by_cases hEq : idx = G.nodes.size - (rem + 1)
      · subst hEq
        exact ⟨nd, hGet, allHandlesLt_mem _ nd.childHandles.toList hWF.1⟩
      · have hGe' : G.nodes.size - rem ≤ idx := by omega
        exact groundArenaWellFormedLoop_mem G rem hWF.2 idx hGe' hLt

private theorem groundArenaWellFormed_decode_aux (G : GroundArena)
    (hWF : groundArenaWellFormed G = true) :
    (fuel h : Nat) → h < fuel → h < G.nodes.size →
    ∃ g, groundArenaDecodeAt G fuel h = some g
  | 0, _, hLt, _ => absurd hLt (Nat.not_lt_zero _)
  | fuel + 1, h, hLt, hSize => by
    have hNode := groundArenaWellFormedLoop_mem G G.nodes.size hWF h (by omega) hSize
    obtain ⟨nd, hGet, hKidsLt⟩ := hNode
    unfold groundArenaDecodeAt
    rw [hGet]
    dsimp only
    have hDecList : ∀ (cs : List Nat), (∀ c, c ∈ cs → c < h) →
        ∃ gs, mapOptionList (fun c => if c < h then groundArenaDecodeAt G fuel c else none) cs = some gs := by
      intro cs hCs
      induction cs with
      | nil => exact ⟨[], rfl⟩
      | cons c rest ih =>
        unfold mapOptionList
        have hcH : c < h := hCs c (.head _)
        simp only [hcH, ↓reduceIte]
        obtain ⟨g, hg⟩ := groundArenaWellFormed_decode_aux G hWF fuel c (by omega) (by omega)
        obtain ⟨gs, hgs⟩ := ih (fun x hx => hCs x (.tail _ hx))
        rw [hg, hgs]
        exact ⟨g :: gs, rfl⟩
    obtain ⟨gs, hgs⟩ := hDecList nd.childHandles.toList hKidsLt
    rw [hgs]
    exact ⟨.sym nd.symTag gs, rfl⟩

/-- Every handle `h < G.nodes.size` in a well-formed `GroundArena` canonically decodes to a
unique `GroundTerm`. -/
theorem groundArenaWellFormed_decode (G : GroundArena) (hWF : groundArenaWellFormed G = true)
    (h : Nat) (hLt : h < G.nodes.size) :
    ∃ g, groundArenaDecode G h = some g :=
  groundArenaWellFormed_decode_aux G hWF (h + 1) h (Nat.lt_succ_self h) hLt

private def decodeHandleSubst (G : GroundArena) : HandleSubst → List (Nat × GroundTerm)
  | [] => []
  | (k, h) :: rest =>
    match groundArenaDecode G h with
    | some g => (k, g) :: decodeHandleSubst G rest
    | none => decodeHandleSubst G rest

private theorem lookupBinding_decodeHandleSubst (G : GroundArena)
    (hWF : groundArenaWellFormed G = true) :
    (σ : HandleSubst) → (v h : Nat) →
    lookupHandle σ v = some h → h < G.nodes.size →
    lookupBinding (decodeHandleSubst G σ) v = groundArenaDecode G h
  | [], _, _, hL, _ => by cases hL
  | (k, hk) :: rest, v, h, hL, hSize => by
    unfold lookupHandle at hL
    cases hEq : (k == v) with
    | true =>
      rw [hEq] at hL; simp only [↓reduceIte, Option.some.injEq] at hL
      subst hL
      obtain ⟨g, hg⟩ := groundArenaWellFormed_decode G hWF hk hSize
      unfold decodeHandleSubst
      rw [hg]
      unfold lookupBinding
      simp only [hEq, ↓reduceIte]
    | false =>
      rw [hEq] at hL; simp only [Bool.false_eq_true, ↓reduceIte] at hL
      unfold decodeHandleSubst
      cases hDec : groundArenaDecode G hk with
      | none =>
        exact lookupBinding_decodeHandleSubst G hWF rest v h hL hSize
      | some g =>
        unfold lookupBinding
        simp only [hEq, Bool.false_eq_true, ↓reduceIte]
        exact lookupBinding_decodeHandleSubst G hWF rest v h hL hSize

mutual
  private theorem matchSchemaHandle_sound (G : GroundArena)
      (hWF : groundArenaWellFormed G = true) (σ : HandleSubst) :
      (s : SchemaTerm) → (h : Nat) →
      matchSchemaHandle G σ s h = true →
      ∃ g, groundArenaDecode G h = some g ∧ instSchema (decodeHandleSubst G σ) s = some g
    | .mvar v, h, hM => by
      unfold matchSchemaHandle at hM
      cases hLk : lookupHandle σ v with
      | none => rw [hLk] at hM; cases hM
      | some boundH =>
        rw [hLk] at hM
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hM
        have hEq : boundH = h := beq_iff_eq.mp hM.1
        subst hEq
        obtain ⟨g, hg⟩ := groundArenaWellFormed_decode G hWF boundH hM.2
        refine ⟨g, hg, ?_⟩
        unfold instSchema
        rw [lookupBinding_decodeHandleSubst G hWF σ v boundH hLk hM.2, hg]
    | .sym tag args, h, hM => by
      unfold matchSchemaHandle at hM
      cases hGet : G.nodes[h]? with
      | none => rw [hGet] at hM; cases hM
      | some nd =>
        rw [hGet] at hM
        simp only [Bool.and_eq_true] at hM
        have hTag : nd.symTag = tag := beq_iff_eq.mp hM.1
        subst hTag
        obtain ⟨gs, hDecKids, hInstKids⟩ :=
          matchSchemaHandleList_sound G hWF σ h args nd.childHandles.toList hM.2
        refine ⟨.sym nd.symTag gs, ?_, ?_⟩
        · unfold groundArenaDecode groundArenaDecodeAt
          rw [hGet]
          dsimp only
          rw [hDecKids]
        · unfold instSchema
          rw [hInstKids]

  private theorem matchSchemaHandleList_sound (G : GroundArena)
      (hWF : groundArenaWellFormed G = true) (σ : HandleSubst) (parentH : Nat) :
      (ss : List SchemaTerm) → (cs : List Nat) →
      matchSchemaHandleList G σ parentH ss cs = true →
      ∃ gs, mapOptionList (fun c => if c < parentH then groundArenaDecodeAt G parentH c else none) cs = some gs ∧
        instSchemaList (decodeHandleSubst G σ) ss = some gs
    | [], [], _ => ⟨[], rfl, rfl⟩
    | [], _ :: _, h => by cases h
    | _ :: _, [], h => by cases h
    | s :: ss, c :: cs, h => by
      unfold matchSchemaHandleList at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hcLt, hHead⟩, hTail⟩ := h
      obtain ⟨g, hgDec, hgInst⟩ := matchSchemaHandle_sound G hWF σ s c hHead
      obtain ⟨gs, hgsDec, hgsInst⟩ := matchSchemaHandleList_sound G hWF σ parentH ss cs hTail
      refine ⟨g :: gs, ?_, ?_⟩
      · unfold mapOptionList
        simp only [hcLt, ↓reduceIte]
        have hInd := groundArenaDecodeAt_indep G parentH (c + 1) c hcLt (Nat.lt_succ_self c)
        unfold groundArenaDecode at hgDec
        rw [hInd, hgDec, hgsDec]
      · unfold instSchemaList
        rw [hgInst, hgsInst]
end

private theorem checkArenaDerivPrems_sound (Sem : GroundTerm → Prop)
    (G : GroundArena) (hWF : groundArenaWellFormed G = true)
    (σ : HandleSubst) (verified : Array Nat)
    (hValid : ∀ (idx h : Nat), verified[idx]? = some h →
      ∃ g, groundArenaDecode G h = some g ∧ Sem g) :
    (ss : List SchemaTerm) → (pIdxs : List Nat) →
    checkArenaDerivPrems G σ verified ss pIdxs = true →
    ∃ gs, instSchemaList (decodeHandleSubst G σ) ss = some gs ∧ ∀ g, g ∈ gs → Sem g
  | [], [], _ => ⟨[], rfl, fun _ hm => by cases hm⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | s :: ss, pIdx :: ps, h => by
    unfold checkArenaDerivPrems at h
    cases hGet : verified[pIdx]? with
    | none => rw [hGet] at h; cases h
    | some premH =>
      rw [hGet] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨gV, hDecV, hSemV⟩ := hValid pIdx premH hGet
      obtain ⟨gM, hDecM, hInstM⟩ := matchSchemaHandle_sound G hWF σ s premH h.1
      rw [hDecV] at hDecM
      injection hDecM with hEqG
      subst hEqG
      obtain ⟨gs, hInstTail, hSemTail⟩ :=
        checkArenaDerivPrems_sound Sem G hWF σ verified hValid ss ps h.2
      refine ⟨gV :: gs, ?_, ?_⟩
      · unfold instSchemaList
        rw [hInstM, hInstTail]
      · intro g hMem
        cases List.mem_cons.mp hMem with
        | inl hHead => subst hHead; exact hSemV
        | inr hTl => exact hSemTail g hTl

private theorem runArenaDerivLoop_sound (Sem : GroundTerm → Prop)
    (G : GroundArena) (hWF : groundArenaWellFormed G = true)
    (rules : List RuleSchema) (maxTrust : ExecModel)
    (hRules : SoundRules Sem rules maxTrust)
    (tape : Array DerivTapeEntry) :
    (rem lobRem : Nat) → (verified finalArr : Array Nat) →
    (∀ (idx h : Nat), verified[idx]? = some h →
      ∃ g, groundArenaDecode G h = some g ∧ Sem g) →
    runArenaDerivLoop G rules maxTrust tape rem lobRem verified = some finalArr →
    ∀ (idx h : Nat), finalArr[idx]? = some h →
      ∃ g, groundArenaDecode G h = some g ∧ Sem g
  | 0, _, verified, finalArr, hValid, hRun => by
    unfold runArenaDerivLoop at hRun
    injection hRun with hEq; subst hEq
    exact hValid
  | rem + 1, lobRem, verified, finalArr, hValid, hRun => by
    unfold runArenaDerivLoop at hRun
    dsimp only at hRun
    cases hEntry : tape[tape.size - (rem + 1)]? with
    | none => rw [hEntry] at hRun; cases hRun
    | some entry =>
      rw [hEntry] at hRun
      dsimp only at hRun
      cases hStep : checkArenaDerivStep G rules maxTrust verified lobRem entry with
      | none => rw [hStep] at hRun; cases hRun
      | some res =>
        rcases res with ⟨conclH, lobRem'⟩
        rw [hStep] at hRun
        unfold checkArenaDerivStep at hStep
        cases hRule : nthStep? rules entry.ruleIdx with
        | none => rw [hRule] at hStep; cases hStep
        | some rule =>
          rw [hRule] at hStep
          dsimp only at hStep
          cases hGuard : (rule.minTrust.le maxTrust && decide (rule.lobStepCost ≤ lobRem)) with
          | false => rw [hGuard] at hStep; cases hStep
          | true =>
            rw [hGuard] at hStep
            simp only [↓reduceIte] at hStep
            simp only [Bool.and_eq_true] at hGuard
            cases hMatch : (checkArenaDerivPrems G entry.bindings verified rule.premises entry.premIndices &&
                matchSchemaHandle G entry.bindings rule.conclusion entry.conclHandle) with
            | false => rw [hMatch] at hStep; cases hStep
            | true =>
              rw [hMatch] at hStep
              simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
              obtain ⟨hConclEq, _⟩ := hStep
              subst hConclEq
              simp only [Bool.and_eq_true] at hMatch
              obtain ⟨premTerms, hInstPrems, hSemPrems⟩ :=
                checkArenaDerivPrems_sound Sem G hWF entry.bindings verified hValid
                  rule.premises entry.premIndices hMatch.1
              obtain ⟨conclTerm, hDecConcl, hInstConcl⟩ :=
                matchSchemaHandle_sound G hWF entry.bindings rule.conclusion entry.conclHandle hMatch.2
              have hSemConcl : Sem conclTerm :=
                hRules entry.ruleIdx rule (decodeHandleSubst G entry.bindings)
                  premTerms conclTerm hRule hGuard.1 hInstPrems hInstConcl hSemPrems
              have hPushValid : ∀ (idx h : Nat), (verified.push entry.conclHandle)[idx]? = some h →
                  ∃ g, groundArenaDecode G h = some g ∧ Sem g := by
                intro idx h hIdx
                by_cases hLt : idx < verified.size
                · rw [Array.getElem?_push_lt hLt, ← Array.getElem?_eq_getElem hLt] at hIdx
                  exact hValid idx h hIdx
                · by_cases hEq : idx = verified.size
                  · subst hEq
                    rw [Array.getElem?_push_size] at hIdx
                    injection hIdx with hh; subst hh
                    exact ⟨conclTerm, hDecConcl, hSemConcl⟩
                  · have hGe : (verified.push entry.conclHandle).size ≤ idx := by
                      simp only [Array.size_push]; omega
                    rw [Array.getElem?_eq_none hGe] at hIdx
                    cases hIdx
              exact runArenaDerivLoop_sound Sem G hWF rules maxTrust hRules tape rem lobRem'
                (verified.push entry.conclHandle) finalArr hPushValid hRun

/-- **`CamHandle`-Indexed `ArenaDerivTape` Soundness (`checkArenaDerivTape_sound`):**
Under any semantically sound schematic rule set `SoundRules Sem rules maxTrust`, every derivation
tape accepted by `checkArenaDerivTape` (in one bottom-up pass with `0` fuel and `8 B` handle
bindings) decodes to a ground conclusion satisfying genuine semantic truth `Sem concl`. -/
theorem checkArenaDerivTape_sound (Sem : GroundTerm → Prop)
    (G : GroundArena) (rules : List RuleSchema) (maxTrust : ExecModel)
    (hRules : SoundRules Sem rules maxTrust)
    (lobBudget : Nat) (tape : Array DerivTapeEntry) {conclH : Nat}
    (hOk : checkArenaDerivTape G rules maxTrust lobBudget tape = some conclH) :
    ∃ concl, groundArenaDecode G conclH = some concl ∧ Sem concl := by
  unfold checkArenaDerivTape at hOk
  cases hWF : groundArenaWellFormed G with
  | false => simp [hWF] at hOk
  | true =>
    simp only [hWF, ↓reduceIte] at hOk
    cases hLoop : runArenaDerivLoop G rules maxTrust tape tape.size lobBudget #[] with
    | none => rw [hLoop] at hOk; cases hOk
    | some finalArr =>
      rw [hLoop] at hOk
      have hEmptyValid : ∀ (idx h : Nat), (#[] : Array Nat)[idx]? = some h →
          ∃ g, groundArenaDecode G h = some g ∧ Sem g := by
        intro _ _ h; cases h
      have hAll := runArenaDerivLoop_sound Sem G hWF rules maxTrust hRules tape
        tape.size lobBudget #[] finalArr hEmptyValid hLoop
      unfold Array.back? at hOk
      exact hAll (finalArr.size - 1) conclH hOk

/-- Concrete 7-node hash-consed `GroundArena` hosting `1`, `5`, `9`, `eq(1,5)`, `eq(5,9)`, `eq(1,9)`,
and `eq(5,5)` with handle-only children (`c < idx`). -/
@[expose] def eqSampleGroundArena : GroundArena where
  nodes :=
    #[ { symTag := 1, childHandles := #[] },           -- 0: sym 1 []
       { symTag := 5, childHandles := #[] },           -- 1: sym 5 []
       { symTag := 9, childHandles := #[] },           -- 2: sym 9 []
       { symTag := eqJudgTag, childHandles := #[0, 1] }, -- 3: eq(1, 5)
       { symTag := eqJudgTag, childHandles := #[1, 2] }, -- 4: eq(5, 9)
       { symTag := eqJudgTag, childHandles := #[0, 2] }, -- 5: eq(1, 9)
       { symTag := eqJudgTag, childHandles := #[1, 1] }  -- 6: eq(5, 5)
     ]

/-- **Closed Non-Degenerate `ArenaDerivTape` Diamond Witness (`arenaDerivTape_diamond_witness`):**
Verifies `eq(1,5)`, `eq(5,9)`, and `eq(1,9)` using `8 B` handle bindings `[(0,0), (1,1), (2,2)]`
and reuses tape entry `0` & `1` in bottom-up order (`0` fuel), establishing `eqGroundSem eq(1, 9)`. -/
theorem arenaDerivTape_diamond_witness :
    let tape : Array DerivTapeEntry :=
      #[ { ruleIdx := 0, bindings := [], premIndices := [], conclHandle := 3 },
         { ruleIdx := 1, bindings := [], premIndices := [], conclHandle := 4 },
         { ruleIdx := 2, bindings := [(0, 0), (1, 1), (2, 2)], premIndices := [0, 1], conclHandle := 5 } ]
    checkArenaDerivTape eqSampleGroundArena eqRuleSet .kernelOnly 0 tape = some 5 ∧
    eqGroundSem (.sym eqJudgTag [.sym 1 [], .sym 9 []]) := by
  have hOk :
      checkArenaDerivTape eqSampleGroundArena eqRuleSet .kernelOnly 0
        #[ { ruleIdx := 0, bindings := [], premIndices := [], conclHandle := 3 },
           { ruleIdx := 1, bindings := [], premIndices := [], conclHandle := 4 },
           { ruleIdx := 2, bindings := [(0, 0), (1, 1), (2, 2)], premIndices := [0, 1], conclHandle := 5 } ] =
        some 5 := rfl
  refine ⟨hOk, ?_⟩
  obtain ⟨concl, hDec, hSem⟩ :=
    checkArenaDerivTape_sound eqGroundSem eqSampleGroundArena eqRuleSet .kernelOnly
      eqRuleSet_soundRules_witness 0 _ hOk
  have hEq : concl = .sym eqJudgTag [.sym 1 [], .sym 9 []] := by
    have hD5 : groundArenaDecode eqSampleGroundArena 5 =
        some (.sym eqJudgTag [.sym 1 [], .sym 9 []]) := rfl
    rw [hD5] at hDec
    injection hDec with h
    exact h.symm
  rw [← hEq]
  exact hSem

end Aurora.Core.Judge

end
