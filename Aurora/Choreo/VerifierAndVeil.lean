module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Choreo.ProtocolAndRbrTree
public import Aurora.Choreo.MechBranchingEpp

public section

namespace Aurora.Choreo

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Proof.PresSquares

namespace VerifierComp

@[expose] def bind {c : OracleScope} {R : Type} {α β : Type} :
    VerifierComp c R α → (α → VerifierComp c R β) → VerifierComp c R β
  | .pure a, f => f a
  | .queryThen h q k, f => .queryThen h q fun r => bind (k r) f
  | .vopBlock name ops k, f => .vopBlock name ops fun env => bind (k env) f
  | .checkThen name ok k, f => .checkThen name ok (bind k f)

instance (c : OracleScope) (R : Type) : Monad (VerifierComp c R) where
  pure := VerifierComp.pure
  bind := VerifierComp.bind

private theorem bind_pure_right {c : OracleScope} {R α : Type} :
    (p : VerifierComp c R α) → p.bind VerifierComp.pure = p
  | .pure _ => rfl
  | .queryThen _ _ k => congrArg _ (funext fun r => bind_pure_right (k r))
  | .vopBlock _ _ k => congrArg _ (funext fun env => bind_pure_right (k env))
  | .checkThen _ _ k => congrArg _ (bind_pure_right k)

private theorem bind_assoc_law {c : OracleScope} {R α β γ : Type} :
    (p : VerifierComp c R α) → (f : α → VerifierComp c R β) → (g : β → VerifierComp c R γ) →
    (p.bind f).bind g = p.bind fun a => (f a).bind g
  | .pure _, _, _ => rfl
  | .queryThen _ _ k, f, g => congrArg _ (funext fun r => bind_assoc_law (k r) f g)
  | .vopBlock _ _ k, f, g => congrArg _ (funext fun env => bind_assoc_law (k env) f g)
  | .checkThen _ _ k, f, g => congrArg _ (bind_assoc_law k f g)

instance (c : OracleScope) (R : Type) : LawfulMonad (VerifierComp c R) :=
  LawfulMonad.mk'
    (id_map := bind_pure_right)
    (pure_bind := fun _ _ => rfl)
    (bind_assoc := bind_assoc_law)

end VerifierComp

/-! ## Fail-closed lowering to `VOp` -/

/-- Canonical interleaved input-stream index mapping `.pub idx ↦ 2 * idx` and `.hid idx ↦ 2 * idx + 1`
for lowering `VerifierStep R` into the unified `Aurora.Core.Syntax.VOp R` verifier IR. -/
@[expose] def inputStreamIdx (sec : SecrecyLabel) (idx : Nat) : Nat :=
  match sec with
  | .pub => 2 * idx
  | .hid => 2 * idx + 1

/-- Compile-time SSA wire-allocation state for linear-time $O(|prog|)$ lowering of
`List (VerifierStep R)` to `List (Aurora.Core.Syntax.VOp R)` (`revOps` prepended via `::` and
reversed once at the end; wire `0` always holds `C.zero`). -/
structure VOpLowerState (R : Type) where
  revOps   : List (VOp R)
  nextWire : Nat
  envMap   : Nat → Nat

/-- Fail-closed linear-time single-step lowering into `Aurora.Core.Syntax.VOp R`:
returns `none` on `.assertWord` (never silently compiling word-range checks to an unconstrained
wire alias), and prepends emitted ops in $O(1)$ onto `st.revOps`. -/
@[expose] def lowerOneVerifierStep {R : Type} (C : CommRingModel R)
    (st : VOpLowerState R) (s : VerifierStep R) : Option (VOpLowerState R) :=
  match s.op with
  | .input sec idx =>
      some
        { revOps   := .loadInput (inputStreamIdx sec idx) :: st.revOps
          nextWire := st.nextWire + 1
          envMap   := fun y => if y = s.dst then st.nextWire else st.envMap y }
  | .const v =>
      some
        { revOps   := .loadConst v :: st.revOps
          nextWire := st.nextWire + 1
          envMap   := fun y => if y = s.dst then st.nextWire else st.envMap y }
  | .add x y =>
      some
        { revOps   := .addWires (st.envMap x) (st.envMap y) :: st.revOps
          nextWire := st.nextWire + 1
          envMap   := fun z => if z = s.dst then st.nextWire else st.envMap z }
  | .sub x y =>
      some
        { revOps   := .subWires (st.envMap x) (st.envMap y) :: st.revOps
          nextWire := st.nextWire + 1
          envMap   := fun z => if z = s.dst then st.nextWire else st.envMap z }
  | .lin c x =>
      some
        { revOps   := .scaleWire c (st.envMap x) :: st.revOps
          nextWire := st.nextWire + 1
          envMap   := fun z => if z = s.dst then st.nextWire else st.envMap z }
  | .mul x y =>
      some
        { revOps   := .mulWires (st.envMap x) (st.envMap y) :: st.revOps
          nextWire := st.nextWire + 1
          envMap   := fun z => if z = s.dst then st.nextWire else st.envMap z }
  | .select c t f =>
      let w := st.nextWire
      let revOps' : List (VOp R) :=
        .addWires w (w + 3) ::
        .mulWires (w + 2) (st.envMap f) ::
        .subWires (w + 1) (st.envMap c) ::
        .loadConst C.one ::
        .mulWires (st.envMap c) (st.envMap t) ::
        st.revOps
      some
        { revOps   := revOps'
          nextWire := w + 5
          envMap   := fun z => if z = s.dst then w + 4 else st.envMap z }
  | .assertZero x =>
      some
        { revOps   := .assertZero (st.envMap x) :: st.revOps
          nextWire := st.nextWire
          envMap   := fun z => if z = s.dst then 0 else st.envMap z }
  | .assertWord _ _ => none

@[expose] def initVOpLowerState {R : Type} (C : CommRingModel R) : VOpLowerState R :=
  { revOps   := [.loadConst C.zero]
    nextWire := 1
    envMap   := fun _ => 0 }

/-- Linear-time fail-closed fold over `List (VerifierStep R)`. -/
@[expose] def lowerVerifierStepsAux {R : Type} (C : CommRingModel R) :
    List (VerifierStep R) → VOpLowerState R → Option (VOpLowerState R)
  | [], st => some st
  | s :: rest, st =>
      match lowerOneVerifierStep C st s with
      | none => none
      | some st' => lowerVerifierStepsAux C rest st'

/-- Lower a straight-line `List (VerifierStep R)` into the single canonical
`Aurora.Core.Syntax.VOp R` verifier IR in $O(|prog|)$ time, failing closed (`none`) if any
`.assertWord` step is present. -/
@[expose] def lowerVerifierStepsToVOp {R : Type} (C : CommRingModel R)
    (prog : List (VerifierStep R)) : Option (List (VOp R)) :=
  (lowerVerifierStepsAux C prog (initVOpLowerState C)).map fun st => st.revOps.reverse

/-- Resulting SSA wire map `dst ↦ tapeIdx` produced by `lowerVerifierStepsToVOp`. -/
@[expose] def lowerVerifierStepsEnv {R : Type} (C : CommRingModel R)
    (prog : List (VerifierStep R)) : Option (Nat → Nat) :=
  (lowerVerifierStepsAux C prog (initVOpLowerState C)).map VOpLowerState.envMap

/-- Direct fold evaluator over `Aurora.Core.Syntax.evalVOp` (definitionally `Aurora.Core.Syntax.evalVProg`). -/
@[expose] def evalVOpList {R : Type} [DecidableEq R] (C : CommRingModel R)
    (inputs : List R) (ops : List (VOp R)) : List R × Bool :=
  ops.foldl (evalVOp C inputs) ([], true)

private theorem lowerVerifierStepsAux_rejects_assertWord {R : Type} (C : CommRingModel R) :
    (prog : List (VerifierStep R)) → (st : VOpLowerState R) →
    (s : VerifierStep R) → (bits x : Nat) →
    s ∈ prog → s.op = .assertWord bits x →
    lowerVerifierStepsAux C prog st = none
  | [], _, _, _, _, hMem, _ => by cases hMem
  | hd :: rest, st, s, bits, x, hMem, hWord => by
      dsimp only [lowerVerifierStepsAux]
      cases hMem with
      | head =>
          unfold lowerOneVerifierStep
          rw [hWord]
      | tail _ hIn =>
          cases hOne : lowerOneVerifierStep C st hd with
          | none => rfl
          | some st' =>
              exact lowerVerifierStepsAux_rejects_assertWord C rest st' s bits x hIn hWord

/-- **Fail-Closed `.assertWord` Rejection (`lowerVerifierStepsToVOp_rejects_assertWord`):**
Any verifier program containing an `.assertWord` step is unconditionally rejected (`none`)
by `lowerVerifierStepsToVOp` (never lowered to an unconstrained wire alias). -/
theorem lowerVerifierStepsToVOp_rejects_assertWord {R : Type} (C : CommRingModel R)
    (prog : List (VerifierStep R)) (s : VerifierStep R) (bits x : Nat)
    (hMem : s ∈ prog) (hWord : s.op = .assertWord bits x) :
    lowerVerifierStepsToVOp C prog = none := by
  unfold lowerVerifierStepsToVOp
  rw [lowerVerifierStepsAux_rejects_assertWord C prog (initVOpLowerState C) s bits x hMem hWord]
  rfl

private theorem vTapeGet_append_left {R : Type} (C : CommRingModel R)
    (tape : List R) (v : R) (i : Nat) (hi : i < tape.length) :
    vTapeGet C (tape ++ [v]) i = vTapeGet C tape i := by
  unfold vTapeGet
  rw [List.getElem?_append_left hi]

private theorem vTapeGet_append_self {R : Type} (C : CommRingModel R)
    (tape : List R) (v : R) :
    vTapeGet C (tape ++ [v]) tape.length = v := by
  unfold vTapeGet
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

private theorem reverse_five_cons {α : Type} (a b c d e : α) (xs : List α) :
    (e :: d :: c :: b :: a :: xs).reverse = xs.reverse ++ [a, b, c, d, e] := by
  simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

private theorem lowerStep_sim {R : Type} [DecidableEq R] (C : CommRingModel R)
    (S : AlgebraicStreams R) (inputs : List R)
    (hInputs : ∀ sec idx, vTapeGet C inputs (inputStreamIdx sec idx) = S.streamAt sec idx)
    (hSelect : ∀ c t f, S.selectFn c t f =
      C.add (C.mul c t) (C.mul (CommRingAlgebra.sub C C.one c) f))
    (stL stL' : VOpLowerState R) (stP : VerifierPlainState R) (s : VerifierStep R)
    (hStep : lowerOneVerifierStep C stL s = some stL')
    (hInv :
      let ev := evalVOpList C inputs stL.revOps.reverse
      ev.1.length = stL.nextWire ∧
      0 < ev.1.length ∧
      vTapeGet C ev.1 0 = C.zero ∧
      ev.2 = stP.ok ∧
      ∀ w, stL.envMap w < ev.1.length ∧ vTapeGet C ev.1 (stL.envMap w) = stP.env w) :
    let stP' := stepVerifierPlain C S stP s
    let ev' := evalVOpList C inputs stL'.revOps.reverse
    ev'.1.length = stL'.nextWire ∧
    0 < ev'.1.length ∧
    vTapeGet C ev'.1 0 = C.zero ∧
    ev'.2 = stP'.ok ∧
    ∀ w, stL'.envMap w < ev'.1.length ∧ vTapeGet C ev'.1 (stL'.envMap w) = stP'.env w := by
  dsimp only [evalVOpList] at hInv ⊢
  cases hEv : stL.revOps.reverse.foldl (evalVOp C inputs) ([], true) with
  | mk tape ok =>
    rw [hEv] at hInv
    dsimp only at hInv
    rcases hInv with ⟨hLen, hPos, hZero, hOk, hEnv⟩
    rcases s with ⟨dst, op⟩
    cases op with
    | input sec idx =>
        unfold lowerOneVerifierStep at hStep
        injection hStep with hEq; subst hEq
        dsimp only [stepVerifierPlain]
        rw [List.reverse_cons, List.foldl_append, hEv]
        dsimp only [List.foldl, evalVOp]
        refine ⟨by simp [hLen], by simp, ?_, hOk, ?_⟩
        · exact (vTapeGet_append_left C tape _ 0 hPos).trans hZero
        · intro w
          unfold setWire
          by_cases hw : w = dst
          · subst hw
            simp only [↓reduceIte, List.length_append, List.length_cons, List.length_nil]
            refine ⟨by omega, ?_⟩
            rw [← hLen, vTapeGet_append_self, hInputs sec idx]
          · simp only [hw, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
            have hW := hEnv w
            exact ⟨by omega, (vTapeGet_append_left C tape _ _ hW.1).trans hW.2⟩
    | const v =>
        unfold lowerOneVerifierStep at hStep
        injection hStep with hEq; subst hEq
        dsimp only [stepVerifierPlain]
        rw [List.reverse_cons, List.foldl_append, hEv]
        dsimp only [List.foldl, evalVOp]
        refine ⟨by simp [hLen], by simp, ?_, hOk, ?_⟩
        · exact (vTapeGet_append_left C tape _ 0 hPos).trans hZero
        · intro w
          unfold setWire
          by_cases hw : w = dst
          · subst hw
            simp only [↓reduceIte, List.length_append, List.length_cons, List.length_nil]
            refine ⟨by omega, ?_⟩
            rw [← hLen, vTapeGet_append_self]
          · simp only [hw, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
            have hW := hEnv w
            exact ⟨by omega, (vTapeGet_append_left C tape _ _ hW.1).trans hW.2⟩
    | add x y =>
        unfold lowerOneVerifierStep at hStep
        injection hStep with hEq; subst hEq
        dsimp only [stepVerifierPlain]
        rw [List.reverse_cons, List.foldl_append, hEv]
        dsimp only [List.foldl, evalVOp]
        refine ⟨by simp [hLen], by simp, ?_, hOk, ?_⟩
        · exact (vTapeGet_append_left C tape _ 0 hPos).trans hZero
        · intro w
          unfold setWire
          by_cases hw : w = dst
          · subst hw
            simp only [↓reduceIte, List.length_append, List.length_cons, List.length_nil]
            refine ⟨by omega, ?_⟩
            rw [← hLen, vTapeGet_append_self, (hEnv x).2, (hEnv y).2]
          · simp only [hw, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
            have hW := hEnv w
            exact ⟨by omega, (vTapeGet_append_left C tape _ _ hW.1).trans hW.2⟩
    | sub x y =>
        unfold lowerOneVerifierStep at hStep
        injection hStep with hEq; subst hEq
        dsimp only [stepVerifierPlain]
        rw [List.reverse_cons, List.foldl_append, hEv]
        dsimp only [List.foldl, evalVOp]
        refine ⟨by simp [hLen], by simp, ?_, hOk, ?_⟩
        · exact (vTapeGet_append_left C tape _ 0 hPos).trans hZero
        · intro w
          unfold setWire
          by_cases hw : w = dst
          · subst hw
            simp only [↓reduceIte, List.length_append, List.length_cons, List.length_nil]
            refine ⟨by omega, ?_⟩
            rw [← hLen, vTapeGet_append_self, (hEnv x).2, (hEnv y).2]
            rfl
          · simp only [hw, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
            have hW := hEnv w
            exact ⟨by omega, (vTapeGet_append_left C tape _ _ hW.1).trans hW.2⟩
    | lin c x =>
        unfold lowerOneVerifierStep at hStep
        injection hStep with hEq; subst hEq
        dsimp only [stepVerifierPlain]
        rw [List.reverse_cons, List.foldl_append, hEv]
        dsimp only [List.foldl, evalVOp]
        refine ⟨by simp [hLen], by simp, ?_, hOk, ?_⟩
        · exact (vTapeGet_append_left C tape _ 0 hPos).trans hZero
        · intro w
          unfold setWire
          by_cases hw : w = dst
          · subst hw
            simp only [↓reduceIte, List.length_append, List.length_cons, List.length_nil]
            refine ⟨by omega, ?_⟩
            rw [← hLen, vTapeGet_append_self, (hEnv x).2]
          · simp only [hw, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
            have hW := hEnv w
            exact ⟨by omega, (vTapeGet_append_left C tape _ _ hW.1).trans hW.2⟩
    | mul x y =>
        unfold lowerOneVerifierStep at hStep
        injection hStep with hEq; subst hEq
        dsimp only [stepVerifierPlain]
        rw [List.reverse_cons, List.foldl_append, hEv]
        dsimp only [List.foldl, evalVOp]
        refine ⟨by simp [hLen], by simp, ?_, hOk, ?_⟩
        · exact (vTapeGet_append_left C tape _ 0 hPos).trans hZero
        · intro w
          unfold setWire
          by_cases hw : w = dst
          · subst hw
            simp only [↓reduceIte, List.length_append, List.length_cons, List.length_nil]
            refine ⟨by omega, ?_⟩
            rw [← hLen, vTapeGet_append_self, (hEnv x).2, (hEnv y).2]
          · simp only [hw, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
            have hW := hEnv w
            exact ⟨by omega, (vTapeGet_append_left C tape _ _ hW.1).trans hW.2⟩
    | select c t f =>
        unfold lowerOneVerifierStep at hStep
        injection hStep with hEq; subst hEq
        dsimp only [stepVerifierPlain]
        rw [reverse_five_cons, List.foldl_append, hEv]
        dsimp only [List.foldl, evalVOp]
        let v0 := C.mul (vTapeGet C tape (stL.envMap c)) (vTapeGet C tape (stL.envMap t))
        let t1 := tape ++ [v0]
        let t2 := t1 ++ [C.one]
        let v2 := C.add (vTapeGet C t2 (stL.nextWire + 1)) (C.neg (vTapeGet C t2 (stL.envMap c)))
        let t3 := t2 ++ [v2]
        let v3 := C.mul (vTapeGet C t3 (stL.nextWire + 2)) (vTapeGet C t3 (stL.envMap f))
        let t4 := t3 ++ [v3]
        let v4 := C.add (vTapeGet C t4 stL.nextWire) (vTapeGet C t4 (stL.nextWire + 3))
        let t5 := t4 ++ [v4]
        have hL1 : t1.length = tape.length + 1 := by simp [t1]
        have hL2 : t2.length = tape.length + 2 := by simp [t2, hL1]
        have hL3 : t3.length = tape.length + 3 := by simp [t3, hL2]
        have hL4 : t4.length = tape.length + 4 := by simp [t4, hL3]
        have hL5 : t5.length = tape.length + 5 := by simp [t5, hL4]
        have hPres : ∀ j, j < tape.length → vTapeGet C t5 j = vTapeGet C tape j := by
          intro j hj
          rw [vTapeGet_append_left C t4 v4 j (by omega),
              vTapeGet_append_left C t3 v3 j (by omega),
              vTapeGet_append_left C t2 v2 j (by omega),
              vTapeGet_append_left C t1 C.one j (by omega),
              vTapeGet_append_left C tape v0 j hj]
        have hv0 : v0 = C.mul (stP.env c) (stP.env t) := by
          dsimp only [v0]; rw [(hEnv c).2, (hEnv t).2]
        have hv2 : v2 = CommRingAlgebra.sub C C.one (stP.env c) := by
          dsimp only [v2]
          have h1 : vTapeGet C t2 (stL.nextWire + 1) = C.one := by
            rw [← hLen, ← hL1]; exact vTapeGet_append_self C t1 C.one
          have hc : vTapeGet C t2 (stL.envMap c) = stP.env c := by
            rw [vTapeGet_append_left C t1 C.one _ (by have := (hEnv c).1; omega),
                vTapeGet_append_left C tape v0 _ (hEnv c).1, (hEnv c).2]
          rw [h1, hc]; rfl
        have hv3 : v3 = C.mul (CommRingAlgebra.sub C C.one (stP.env c)) (stP.env f) := by
          dsimp only [v3]
          have h2 : vTapeGet C t3 (stL.nextWire + 2) = v2 := by
            rw [← hLen, ← hL2]; exact vTapeGet_append_self C t2 v2
          have hf : vTapeGet C t3 (stL.envMap f) = stP.env f := by
            rw [vTapeGet_append_left C t2 v2 _ (by have := (hEnv f).1; omega),
                vTapeGet_append_left C t1 C.one _ (by have := (hEnv f).1; omega),
                vTapeGet_append_left C tape v0 _ (hEnv f).1, (hEnv f).2]
          rw [h2, hf, hv2]
        have hv4 : v4 = S.selectFn (stP.env c) (stP.env t) (stP.env f) := by
          dsimp only [v4]
          have hA : vTapeGet C t4 stL.nextWire = v0 := by
            rw [vTapeGet_append_left C t3 v3 _ (by omega),
                vTapeGet_append_left C t2 v2 _ (by omega),
                vTapeGet_append_left C t1 C.one _ (by omega),
                ← hLen, vTapeGet_append_self C tape v0]
          have hB : vTapeGet C t4 (stL.nextWire + 3) = v3 := by
            rw [← hLen, ← hL3]; exact vTapeGet_append_self C t3 v3
          rw [hA, hB, hv0, hv3, hSelect]
        change t5.length = stL.nextWire + 5 ∧ 0 < t5.length ∧
          vTapeGet C t5 0 = C.zero ∧ ok = stP.ok ∧
          ∀ w, (if w = dst then stL.nextWire + 4 else stL.envMap w) < t5.length ∧
               vTapeGet C t5 (if w = dst then stL.nextWire + 4 else stL.envMap w) =
                 setWire stP.env dst (S.selectFn (stP.env c) (stP.env t) (stP.env f)) w
        refine ⟨by omega, by omega, (hPres 0 hPos).trans hZero, hOk, ?_⟩
        intro w
        unfold setWire
        by_cases hw : w = dst
        · subst hw
          simp only [↓reduceIte]
          refine ⟨by omega, ?_⟩
          rw [← hLen, ← hL4, vTapeGet_append_self C t4 v4, hv4]
        · simp only [hw, ↓reduceIte]
          have hW := hEnv w
          exact ⟨by omega, (hPres _ hW.1).trans hW.2⟩
    | assertZero x =>
        unfold lowerOneVerifierStep at hStep
        injection hStep with hEq; subst hEq
        dsimp only [stepVerifierPlain]
        rw [List.reverse_cons, List.foldl_append, hEv]
        dsimp only [List.foldl, evalVOp]
        refine ⟨hLen, hPos, hZero, ?_, ?_⟩
        · rw [hOk, (hEnv x).2]
        · intro w
          unfold setWire
          by_cases hw : w = dst
          · subst hw
            simp only [↓reduceIte]
            exact ⟨hPos, hZero⟩
          · simp only [hw, ↓reduceIte]
            exact hEnv w
    | assertWord _ _ =>
        unfold lowerOneVerifierStep at hStep
        cases hStep

private theorem lowerSteps_sim_aux {R : Type} [DecidableEq R] (C : CommRingModel R)
    (S : AlgebraicStreams R) (inputs : List R)
    (hInputs : ∀ sec idx, vTapeGet C inputs (inputStreamIdx sec idx) = S.streamAt sec idx)
    (hSelect : ∀ c t f, S.selectFn c t f =
      C.add (C.mul c t) (C.mul (CommRingAlgebra.sub C C.one c) f)) :
    (prog : List (VerifierStep R)) →
    (stL stEnd : VOpLowerState R) → (stP : VerifierPlainState R) →
    lowerVerifierStepsAux C prog stL = some stEnd →
    (let ev := evalVOpList C inputs stL.revOps.reverse
     ev.1.length = stL.nextWire ∧
     0 < ev.1.length ∧
     vTapeGet C ev.1 0 = C.zero ∧
     ev.2 = stP.ok ∧
     ∀ w, stL.envMap w < ev.1.length ∧ vTapeGet C ev.1 (stL.envMap w) = stP.env w) →
    let stP' := prog.foldl (stepVerifierPlain C S) stP
    let ev' := evalVOpList C inputs stEnd.revOps.reverse
    ev'.1.length = stEnd.nextWire ∧
    0 < ev'.1.length ∧
    vTapeGet C ev'.1 0 = C.zero ∧
    ev'.2 = stP'.ok ∧
    ∀ w, stEnd.envMap w < ev'.1.length ∧ vTapeGet C ev'.1 (stEnd.envMap w) = stP'.env w
  | [], stL, stEnd, _, hRun, hInv => by
      dsimp only [lowerVerifierStepsAux] at hRun
      injection hRun with hEq
      subst hEq
      exact hInv
  | s :: rest, stL, stEnd, stP, hRun, hInv => by
      dsimp only [lowerVerifierStepsAux] at hRun
      cases hOne : lowerOneVerifierStep C stL s with
      | none => rw [hOne] at hRun; cases hRun
      | some stMid =>
          rw [hOne] at hRun
          exact lowerSteps_sim_aux C S inputs hInputs hSelect rest stMid stEnd
            (stepVerifierPlain C S stP s) hRun
            (lowerStep_sim C S inputs hInputs hSelect stL stMid stP s hOne hInv)

/-- **Fail-Closed Canonical Verifier IR Equivalence (`evalVOp_lowerVerifierSteps_eq`):**
Whenever `lowerVerifierStepsToVOp C prog = some vops` (requiring no external `hNoWord` premise
because `.assertWord` fails closed to `none`), folding `vops` with `Aurora.Core.Syntax.evalVOp`
yields the **exact same acceptance verdict** and **wire-for-wire identical ring values** as
`evalVerifierSteps` (`runVerifierPlain`). -/
theorem evalVOp_lowerVerifierSteps_eq {R : Type} [DecidableEq R] (C : CommRingModel R)
    (S : AlgebraicStreams R) (inputs : List R) (prog : List (VerifierStep R))
    (vops : List (VOp R))
    (hLower : lowerVerifierStepsToVOp C prog = some vops)
    (hInputs : ∀ sec idx, vTapeGet C inputs (inputStreamIdx sec idx) = S.streamAt sec idx)
    (hSelect : ∀ c t f, S.selectFn c t f =
      C.add (C.mul c t) (C.mul (CommRingAlgebra.sub C C.one c) f)) :
    let ev := evalVOpList C inputs vops
    let stP := evalVerifierSteps C S prog
    ev.2 = stP.ok ∧
    ∃ envMap, lowerVerifierStepsEnv C prog = some envMap ∧
      ∀ w, vTapeGet C ev.1 (envMap w) = stP.env w := by
  unfold lowerVerifierStepsToVOp at hLower
  cases hAux : lowerVerifierStepsAux C prog (initVOpLowerState C) with
  | none => rw [hAux] at hLower; cases hLower
  | some stEnd =>
      rw [hAux] at hLower
      injection hLower with hVops
      subst hVops
      have hInit :
          let ev := evalVOpList C inputs (initVOpLowerState C).revOps.reverse
          ev.1.length = (initVOpLowerState C).nextWire ∧
          0 < ev.1.length ∧
          vTapeGet C ev.1 0 = C.zero ∧
          ev.2 = true ∧
          ∀ w, (initVOpLowerState C).envMap w < ev.1.length ∧
               vTapeGet C ev.1 ((initVOpLowerState C).envMap w) = C.zero := by
        refine ⟨rfl, Nat.zero_lt_one, rfl, rfl, fun _ => ⟨Nat.zero_lt_one, rfl⟩⟩
      have hRun := lowerSteps_sim_aux C S inputs hInputs hSelect prog
        (initVOpLowerState C) stEnd { env := fun _ => C.zero, ok := true } hAux hInit
      refine ⟨hRun.2.2.2.1, stEnd.envMap, ?_, fun w => (hRun.2.2.2.2 w).2⟩
      unfold lowerVerifierStepsEnv
      rw [hAux]
      rfl

/-! ## Constructive Ring Algebra & Once-Proved `VEIL` Affine-Pad Homomorphism -/

/-- Advice tape for `VEIL` hiding execution over `VerifierOp R`. -/
structure VeilTape (R : Type) where
  maskedInput  : SecrecyLabel → Nat → HidVal R
  maskedMul    : Nat → HidVal R
  maskedSelect : Nat → HidVal R
  wordCheck    : Nat → Nat → Bool

structure VerifierVeilState (R : Type) where
  henv         : Nat → HidVal R
  bankQueries  : List (HidVal R)
  nonlinIdx    : Nat
  padSlotsUsed : Nat
  wordsOk      : Bool

@[expose] def setHidEnv {R : Type} (henv : Nat → HidVal R) (x : Nat) (v : HidVal R) :
    Nat → HidVal R :=
  fun y => if y = x then v else henv y

@[expose] def stepVerifierVeil {R : Type} (C : CommRingModel R) (T : VeilTape R)
    (st : VerifierVeilState R) (s : VerifierStep R) : VerifierVeilState R :=
  match s.op with
  | .input sec idx =>
      let padsDelta := if sec == .pub then 0 else 1
      { st with henv := setHidEnv st.henv s.dst (T.maskedInput sec idx)
                padSlotsUsed := st.padSlotsUsed + padsDelta }
  | .const v =>
      { st with henv := setHidEnv st.henv s.dst (HidVal.ofConst v) }
  | .add x y =>
      { st with henv := setHidEnv st.henv s.dst (HidVal.add C (st.henv x) (st.henv y)) }
  | .sub x y =>
      { st with henv := setHidEnv st.henv s.dst (HidVal.sub C (st.henv x) (st.henv y)) }
  | .lin c x =>
      { st with henv := setHidEnv st.henv s.dst (HidVal.scale C c (st.henv x)) }
  | .mul _ _ =>
      { st with henv := setHidEnv st.henv s.dst (T.maskedMul st.nonlinIdx)
                nonlinIdx := st.nonlinIdx + 1
                padSlotsUsed := st.padSlotsUsed + 3 }
  | .select _ _ _ =>
      { st with henv := setHidEnv st.henv s.dst (T.maskedSelect st.nonlinIdx)
                nonlinIdx := st.nonlinIdx + 1
                padSlotsUsed := st.padSlotsUsed + 3 }
  | .assertZero x =>
      { st with henv := setHidEnv st.henv s.dst (HidVal.ofConst C.zero)
                bankQueries := st.henv x :: st.bankQueries }
  | .assertWord bits x =>
      { st with henv := setHidEnv st.henv s.dst (st.henv x)
                wordsOk := st.wordsOk && T.wordCheck bits x }

@[expose] def initVeilState {R : Type} (C : CommRingModel R) : VerifierVeilState R :=
  { henv := fun _ => HidVal.ofConst C.zero
    bankQueries := []
    nonlinIdx := 0
    padSlotsUsed := 0
    wordsOk := true }

@[expose] def runVerifierVeil {R : Type} (C : CommRingModel R) (T : VeilTape R)
    (prog : List (VerifierStep R)) : VerifierVeilState R :=
  prog.foldl (stepVerifierVeil C T) (initVeilState C)

/-- Consistency contract between `VeilTape` (evaluated at `pads`) and `AlgebraicStreams`. -/
structure VeilConsistent {R : Type} (C : CommRingModel R) (pads : Nat → R)
    (T : VeilTape R) (S : AlgebraicStreams R) (prog : List (VerifierStep R)) : Prop where
  input_eq  : ∀ sec idx, (T.maskedInput sec idx).eval C pads = S.streamAt sec idx
  mul_eq    : ∀ (pre : List (VerifierStep R)) (dst x y : Nat) (suf : List (VerifierStep R)),
                prog = pre ++ ({ dst := dst, op := .mul x y } :: suf) →
                let st := pre.foldl (stepVerifierVeil C T) (initVeilState C)
                (T.maskedMul st.nonlinIdx).eval C pads =
                  C.mul ((st.henv x).eval C pads) ((st.henv y).eval C pads)
  select_eq : ∀ (pre : List (VerifierStep R)) (dst c t f : Nat) (suf : List (VerifierStep R)),
                prog = pre ++ ({ dst := dst, op := .select c t f } :: suf) →
                let st := pre.foldl (stepVerifierVeil C T) (initVeilState C)
                (T.maskedSelect st.nonlinIdx).eval C pads =
                  S.selectFn ((st.henv c).eval C pads) ((st.henv t).eval C pads)
                    ((st.henv f).eval C pads)
  word_eq   : ∀ (pre : List (VerifierStep R)) (dst bits x : Nat) (suf : List (VerifierStep R)),
                prog = pre ++ ({ dst := dst, op := .assertWord bits x } :: suf) →
                let st := pre.foldl (stepVerifierVeil C T) (initVeilState C)
                T.wordCheck bits x = S.fitsWidth bits ((st.henv x).eval C pads)

private theorem setHidEnv_eval_eq {R : Type} (C : CommRingModel R) (pads : Nat → R)
    (henv : Nat → HidVal R) (env : WireEnv R)
    (hEnv : ∀ v, (henv v).eval C pads = env v)
    (dst : Nat) (hv : HidVal R) (pv : R) (hVal : hv.eval C pads = pv) :
    ∀ v, (setHidEnv henv dst hv v).eval C pads = setWire env dst pv v := by
  intro v
  unfold setHidEnv setWire
  if hEq : v = dst then
    simp only [hEq, ↓reduceIte, hVal]
  else
    simp only [hEq, ↓reduceIte, hEnv v]

private theorem veil_hom_aux {R : Type} [DecidableEq R] (C : CommRingModel R)
    (pads : Nat → R) (T : VeilTape R) (S : AlgebraicStreams R)
    (hIn : ∀ sec idx, (T.maskedInput sec idx).eval C pads = S.streamAt sec idx) :
    (rem : List (VerifierStep R)) → (stV : VerifierVeilState R) → (stP : VerifierPlainState R) →
    (∀ v, (stV.henv v).eval C pads = stP.env v) →
    (stV.wordsOk = true → (∀ q ∈ stV.bankQueries, q.eval C pads = C.zero) → stP.ok = true) →
    (∀ pre dst x y suf, rem = pre ++ ({ dst := dst, op := .mul x y } :: suf) →
      let mid := pre.foldl (stepVerifierVeil C T) stV
      (T.maskedMul mid.nonlinIdx).eval C pads =
        C.mul ((mid.henv x).eval C pads) ((mid.henv y).eval C pads)) →
    (∀ pre dst c t f suf, rem = pre ++ ({ dst := dst, op := .select c t f } :: suf) →
      let mid := pre.foldl (stepVerifierVeil C T) stV
      (T.maskedSelect mid.nonlinIdx).eval C pads =
        S.selectFn ((mid.henv c).eval C pads) ((mid.henv t).eval C pads) ((mid.henv f).eval C pads)) →
    (∀ pre dst bits x suf, rem = pre ++ ({ dst := dst, op := .assertWord bits x } :: suf) →
      let mid := pre.foldl (stepVerifierVeil C T) stV
      T.wordCheck bits x = S.fitsWidth bits ((mid.henv x).eval C pads)) →
    let endV := rem.foldl (stepVerifierVeil C T) stV
    let endP := rem.foldl (stepVerifierPlain C S) stP
    (∀ v, (endV.henv v).eval C pads = endP.env v) ∧
    (endV.wordsOk = true → (∀ q ∈ endV.bankQueries, q.eval C pads = C.zero) → endP.ok = true)
  | [], _, _, hEnv, hOk, _, _, _ => ⟨hEnv, hOk⟩
  | s :: rest, stV, stP, hEnv, hOk, hMul, hSel, hWd => by
      have hMul' : ∀ pre dst x y suf, rest = pre ++ ({ dst := dst, op := .mul x y } :: suf) →
          let mid := pre.foldl (stepVerifierVeil C T) (stepVerifierVeil C T stV s)
          (T.maskedMul mid.nonlinIdx).eval C pads =
            C.mul ((mid.henv x).eval C pads) ((mid.henv y).eval C pads) :=
        fun pre dst x y suf hEq => hMul (s :: pre) dst x y suf (by rw [hEq]; rfl)
      have hSel' : ∀ pre dst c t f suf, rest = pre ++ ({ dst := dst, op := .select c t f } :: suf) →
          let mid := pre.foldl (stepVerifierVeil C T) (stepVerifierVeil C T stV s)
          (T.maskedSelect mid.nonlinIdx).eval C pads =
            S.selectFn ((mid.henv c).eval C pads) ((mid.henv t).eval C pads) ((mid.henv f).eval C pads) :=
        fun pre dst c t f suf hEq => hSel (s :: pre) dst c t f suf (by rw [hEq]; rfl)
      have hWd' : ∀ pre dst bits x suf, rest = pre ++ ({ dst := dst, op := .assertWord bits x } :: suf) →
          let mid := pre.foldl (stepVerifierVeil C T) (stepVerifierVeil C T stV s)
          T.wordCheck bits x = S.fitsWidth bits ((mid.henv x).eval C pads) :=
        fun pre dst bits x suf hEq => hWd (s :: pre) dst bits x suf (by rw [hEq]; rfl)
      rcases s with ⟨dst, op⟩
      cases op with
      | input sec idx =>
          exact veil_hom_aux C pads T S hIn rest _ _
            (setHidEnv_eval_eq C pads stV.henv stP.env hEnv dst _ _ (hIn sec idx))
            hOk hMul' hSel' hWd'
      | const v =>
          exact veil_hom_aux C pads T S hIn rest _ _
            (setHidEnv_eval_eq C pads stV.henv stP.env hEnv dst _ _ (HidVal.eval_ofConst C pads v))
            hOk hMul' hSel' hWd'
      | add x y =>
          exact veil_hom_aux C pads T S hIn rest _ _
            (setHidEnv_eval_eq C pads stV.henv stP.env hEnv dst _ _
              (by rw [HidVal.eval_add, hEnv x, hEnv y]))
            hOk hMul' hSel' hWd'
      | sub x y =>
          exact veil_hom_aux C pads T S hIn rest _ _
            (setHidEnv_eval_eq C pads stV.henv stP.env hEnv dst _ _
              (by rw [HidVal.eval_sub, hEnv x, hEnv y]))
            hOk hMul' hSel' hWd'
      | lin c x =>
          exact veil_hom_aux C pads T S hIn rest _ _
            (setHidEnv_eval_eq C pads stV.henv stP.env hEnv dst _ _
              (by rw [HidVal.eval_scale, hEnv x]))
            hOk hMul' hSel' hWd'
      | mul x y =>
          have hHead := hMul [] dst x y rest rfl
          dsimp only [List.foldl] at hHead
          exact veil_hom_aux C pads T S hIn rest _ _
            (setHidEnv_eval_eq C pads stV.henv stP.env hEnv dst _ _
              (by rw [hHead, hEnv x, hEnv y]))
            hOk hMul' hSel' hWd'
      | select c t f =>
          have hHead := hSel [] dst c t f rest rfl
          dsimp only [List.foldl] at hHead
          exact veil_hom_aux C pads T S hIn rest _ _
            (setHidEnv_eval_eq C pads stV.henv stP.env hEnv dst _ _
              (by rw [hHead, hEnv c, hEnv t, hEnv f]))
            hOk hMul' hSel' hWd'
      | assertZero x =>
          refine veil_hom_aux C pads T S hIn rest _ _
            (setHidEnv_eval_eq C pads stV.henv stP.env hEnv dst _ _
              (HidVal.eval_ofConst C pads C.zero)) ?_ hMul' hSel' hWd'
          intro hW hQ
          have hPrev := hOk hW (fun q hq => hQ q (.tail _ hq))
          have hThis := hQ (stV.henv x) (.head _)
          rw [hEnv x] at hThis
          simp only [stepVerifierPlain, hPrev, hThis, decide_true, Bool.and_self]
      | assertWord bits x =>
          have hHead := hWd [] dst bits x rest rfl
          dsimp only [List.foldl] at hHead
          refine veil_hom_aux C pads T S hIn rest _ _
            (setHidEnv_eval_eq C pads stV.henv stP.env hEnv dst _ _ (hEnv x)) ?_
            hMul' hSel' hWd'
          intro hW hQ
          simp only [stepVerifierVeil, Bool.and_eq_true] at hW
          have hPrev := hOk hW.1 hQ
          rw [hHead, hEnv x] at hW
          simp only [stepVerifierPlain, hPrev, hW.2, Bool.and_self]

/-- **Universal `VEIL` Affine-Pad Homomorphism (`veil_verifierOp_hom_sound`):**
Proved once by structural induction over `List (VerifierStep R)`: satisfaction of `VEIL`'s
public word checks and linear pad-bank queries implies acceptance of `runVerifierPlain` with
identical wire values. -/
theorem veil_verifierOp_hom_sound {R : Type} [DecidableEq R] (C : CommRingModel R)
    (pads : Nat → R) (T : VeilTape R) (S : AlgebraicStreams R) (prog : List (VerifierStep R))
    (hCons : VeilConsistent C pads T S prog) :
    (∀ v, ((runVerifierVeil C T prog).henv v).eval C pads = (runVerifierPlain C S prog).env v) ∧
    ((runVerifierVeil C T prog).wordsOk = true →
      (∀ q ∈ (runVerifierVeil C T prog).bankQueries, q.eval C pads = C.zero) →
      (runVerifierPlain C S prog).ok = true) :=
  veil_hom_aux C pads T S hCons.input_eq prog (initVeilState C)
    { env := fun _ => C.zero, ok := true }
    (fun _ => HidVal.eval_ofConst C pads C.zero)
    (fun _ _ => rfl)
    hCons.mul_eq hCons.select_eq hCons.word_eq

/-- **QuickSilver 2-Equation Product Soundness (`quicksilver_product_check_sound`):**
Over any `CommRingModel R`, if `z = e·a + α ∧ z·b = e·w + t` holds at two challenges `e, e'`
whose difference `e - e'` has multiplicative inverse `inv`, then `w = a · b`. -/
theorem quicksilver_product_check_sound {R : Type} (C : CommRingModel R)
    (e e' inv a b w α t z z' : R)
    (hInv : C.mul (CommRingAlgebra.sub C e e') inv = C.one)
    (h₁ : z = C.add (C.mul e a) α ∧ C.mul z b = C.add (C.mul e w) t)
    (h₂ : z' = C.add (C.mul e' a) α ∧ C.mul z' b = C.add (C.mul e' w) t) :
    w = C.mul a b := by
  have eq₁ : C.add (C.mul e (C.mul a b)) (C.mul α b) = C.add (C.mul e w) t := by
    calc
      C.add (C.mul e (C.mul a b)) (C.mul α b)
          = C.add (C.mul (C.mul e a) b) (C.mul α b) := by rw [C.mul_assoc]
      _   = C.mul (C.add (C.mul e a) α) b := (C.right_distrib _ _ _).symm
      _   = C.mul z b := by rw [← h₁.1]
      _   = C.add (C.mul e w) t := h₁.2
  have eq₂ : C.add (C.mul e' (C.mul a b)) (C.mul α b) = C.add (C.mul e' w) t := by
    calc
      C.add (C.mul e' (C.mul a b)) (C.mul α b)
          = C.add (C.mul (C.mul e' a) b) (C.mul α b) := by rw [C.mul_assoc]
      _   = C.mul (C.add (C.mul e' a) α) b := (C.right_distrib _ _ _).symm
      _   = C.mul z' b := by rw [← h₂.1]
      _   = C.add (C.mul e' w) t := h₂.2
  have hDiff : C.mul (CommRingAlgebra.sub C e e') (C.mul a b) =
      C.mul (CommRingAlgebra.sub C e e') w := by
    calc
      C.mul (CommRingAlgebra.sub C e e') (C.mul a b)
          = CommRingAlgebra.sub C (C.mul e (C.mul a b)) (C.mul e' (C.mul a b)) :=
              CommRingAlgebra.mul_sub_right C e e' (C.mul a b)
      _   = CommRingAlgebra.sub C
              (C.add (C.mul e (C.mul a b)) (C.mul α b))
              (C.add (C.mul e' (C.mul a b)) (C.mul α b)) :=
              (CommRingAlgebra.sub_add_cancel_right C _ _ (C.mul α b)).symm
      _   = CommRingAlgebra.sub C (C.add (C.mul e w) t) (C.add (C.mul e' w) t) := by
              rw [eq₁, eq₂]
      _   = CommRingAlgebra.sub C (C.mul e w) (C.mul e' w) :=
              CommRingAlgebra.sub_add_cancel_right C _ _ t
      _   = C.mul (CommRingAlgebra.sub C e e') w :=
              (CommRingAlgebra.mul_sub_right C e e' w).symm
  have hInvL : C.mul inv (CommRingAlgebra.sub C e e') = C.one := by
    rw [C.mul_comm]
    exact hInv
  calc
    w = C.mul C.one w := (C.one_mul w).symm
    _ = C.mul (C.mul inv (CommRingAlgebra.sub C e e')) w := by rw [hInvL]
    _ = C.mul inv (C.mul (CommRingAlgebra.sub C e e') w) := C.mul_assoc _ _ _
    _ = C.mul inv (C.mul (CommRingAlgebra.sub C e e') (C.mul a b)) := by rw [← hDiff]
    _ = C.mul (C.mul inv (CommRingAlgebra.sub C e e')) (C.mul a b) := (C.mul_assoc _ _ _).symm
    _ = C.mul C.one (C.mul a b) := by rw [hInvL]
    _ = C.mul a b := C.one_mul _

/-- **Pad-Reuse Secret-Difference Recovery (`reused_pad_recovers_secret_diff`):**
Masking two secret messages `(m₀, m₁)` under the same affine pad `p` recovers `m₀ - m₁` identically
across every observationally indistinguishable `(m₀', m₁', p')`. -/
theorem reused_pad_recovers_secret_diff {R : Type} (C : CommRingModel R)
    (m₀ m₁ m₀' m₁' p p' : R)
    (h₀ : C.add m₀ p = C.add m₀' p')
    (h₁ : C.add m₁ p = C.add m₁' p') :
    CommRingAlgebra.sub C m₀ m₁ = CommRingAlgebra.sub C m₀' m₁' := by
  calc
    CommRingAlgebra.sub C m₀ m₁
        = CommRingAlgebra.sub C (C.add m₀ p) (C.add m₁ p) :=
            (CommRingAlgebra.sub_add_cancel_right C m₀ m₁ p).symm
    _   = CommRingAlgebra.sub C (C.add m₀' p') (C.add m₁' p') := by rw [h₀, h₁]
    _   = CommRingAlgebra.sub C m₀' m₁' :=
            CommRingAlgebra.sub_add_cancel_right C m₀' m₁' p'

/-! ## Genuine Non-Empty Closed Inhabitedness Witnesses (`aurora-lint` Gate 4) -/

/-- Genuine 3-step straight-line verifier program over `GF2_64`:
loads a `.hid` secret input into wire `0`, squares it (`mul 0 0 → 1`), and checks `assertZero 1`. -/
@[expose] def witnessVeilProg : List (VerifierStep GF2_64) :=
  [ { dst := 0, op := .input .hid 0 },
    { dst := 1, op := .mul 0 0 },
    { dst := 2, op := .assertZero 1 } ]

/-- Non-zero pad assignment over `GF2_64` used to blind `witnessVeilProg`. -/
@[expose] def witnessVeilPads : Nat → GF2_64 :=
  fun _ => ⟨0x5a#64⟩

/-- Blinded `VeilTape` with non-empty affine pad term `[(0, 1)]` masking every secret wire. -/
@[expose] def witnessGf2_64VeilTape : VeilTape GF2_64 where
  maskedInput  := fun _ _ => { constPart := ⟨0x5a#64⟩, padTerms := [(0, GF2_64.one)] }
  maskedMul    := fun _ => { constPart := ⟨0x5a#64⟩, padTerms := [(0, GF2_64.one)] }
  maskedSelect := fun _ => { constPart := ⟨0x5a#64⟩, padTerms := [(0, GF2_64.one)] }
  wordCheck    := fun _ _ => true

/-- Genuine 1-round `Fin 4` challenge protocol specification. -/
abbrev witnessOneRoundSpec : ProtocolSpec :=
  Mode.challenge .plain (Fin 4) (.pure ())

/-- Non-empty 4-element `Fin 4` challenge coin list. -/
@[expose] def witnessFin4Coins : List (Fin 4) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]

theorem witnessFin4Coins_nodup : ListNodup witnessFin4Coins :=
  ⟨by decide, ⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩⟩

/-- Genuine 1-round `RBRSoundnessTree` over `Fin 4` with non-empty 4-coin challenge space,
`bad = 1`, and lucky-coin acceptance `ch.val == 0` on the doomed statement `1 = 0`. -/
@[expose] def witnessOneRoundRbrTree :
    RBRSoundnessTree .plain witnessOneRoundSpec ((1 : Nat) = 0)
      (fun tr => tr.1.val == 0) :=
  .plainChallenge
    witnessFin4Coins
    witnessFin4Coins_nodup
    (by decide)
    1
    (fun ch => ch.val = 0)
    (fun _ L hNd hFlip => by
      have hOnly0 : ∀ ch ∈ L, ch = ⟨0, by decide⟩ := by
        intro ch hMem
        rcases ch with ⟨v, hv⟩
        cases v with
        | zero => rfl
        | succ k =>
          exfalso
          exact hFlip ⟨k + 1, hv⟩ hMem (fun hEq => by cases hEq)
      cases L with
      | nil => exact Nat.zero_le 1
      | cons c₁ rest =>
        cases rest with
        | nil => exact Nat.le_refl 1
        | cons c₂ tail =>
          have h1 := hOnly0 c₁ (.head _)
          have h2 := hOnly0 c₂ (.tail _ (.head _))
          exact False.elim (hNd.1 (by rw [h1, ← h2]; exact .head _)))
    (fun ch => .done (fun hNe => beq_eq_false_iff_ne.mpr hNe))

/-- Closed non-schematic witnesses establishing:
- `RatBound.le` on non-trivial bounds `1/4 ≤ 1/2`;
- `VeilConsistent` on the real 3-step blinded program `witnessVeilProg` (`[.input .hid, .mul 0 0, .assertZero 1]`);
- `RBRSoundnessTree.GradedBound` on the real 1-round `Fin 4` challenge tree `witnessOneRoundRbrTree`
  with non-empty 4-coin list (`cnt = 1`, `card = 4`, error `1/4`);
- exact canonical lowering agreement `evalVOpList` vs `evalVerifierSteps` on `witnessVeilProg`. -/
theorem choreo_predicates_witnessed :
    RatBound.le ⟨1, 4, by decide⟩ ⟨1, 2, by decide⟩ ∧
    VeilConsistent GF2_64.ringModel witnessVeilPads witnessGf2_64VeilTape
      witnessGf2_64Streams witnessVeilProg ∧
    RBRSoundnessTree.GradedBound witnessOneRoundRbrTree (fun _ => ())
      1 4 (RatBound.add ⟨1, 4, by decide⟩ RatBound.zero) ∧
    ∃ vops, lowerVerifierStepsToVOp GF2_64.ringModel witnessVeilProg = some vops ∧
      (evalVOpList GF2_64.ringModel [] vops).2 = true := by
  have hMaskedZero :
      (HidVal.eval GF2_64.ringModel witnessVeilPads
        { constPart := ⟨0x5a#64⟩, padTerms := [(0, GF2_64.one)] }) = GF2_64.zero := by
    rfl
  have hVeil : VeilConsistent GF2_64.ringModel witnessVeilPads witnessGf2_64VeilTape
      witnessGf2_64Streams witnessVeilProg := by
    refine
      { input_eq  := fun _ _ => hMaskedZero
        mul_eq    := fun pre dst x y suf hEq => ?_
        select_eq := fun pre dst c t f suf hEq => ?_
        word_eq   := fun pre dst bits x suf hEq => ?_ }
    · cases pre with
      | nil => cases hEq
      | cons s0 r0 =>
        cases r0 with
        | nil =>
          injection hEq with hS0 hRest
          subst hS0
          injection hRest with hStep _
          injection hStep with _ hOp
          injection hOp with hx hy
          subst hx; subst hy
          rfl
        | cons s1 r1 =>
          cases r1 with
          | nil => cases hEq
          | cons _ r2 =>
            have hLen := congrArg List.length hEq
            simp [witnessVeilProg] at hLen
    · cases pre with
      | nil => cases hEq
      | cons _ r0 =>
        cases r0 with
        | nil => cases hEq
        | cons _ r1 =>
          cases r1 with
          | nil => cases hEq
          | cons _ _ =>
            have hLen := congrArg List.length hEq
            simp [witnessVeilProg] at hLen
    · cases pre with
      | nil => cases hEq
      | cons _ r0 =>
        cases r0 with
        | nil => cases hEq
        | cons _ r1 =>
          cases r1 with
          | nil => cases hEq
          | cons _ _ =>
            have hLen := congrArg List.length hEq
            simp [witnessVeilProg] at hLen
  have hGraded :
      RBRSoundnessTree.GradedBound witnessOneRoundRbrTree (fun _ => ())
        1 4 (RatBound.add ⟨1, 4, by decide⟩ RatBound.zero) := by
    exact RBRSoundnessTree.GradedBound.plainChallenge
      (cntOf := fun ch : Fin 4 => if ch.val == 0 then 1 else 0)
      (restCard := 1) (restErr := RatBound.zero)
      Nat.zero_lt_one
      (fun ch _ =>
        RBRSoundnessTree.GradedBound.done
          (acc := fun _ => ch.val == 0)
          (fun hNe => beq_eq_false_iff_ne.mpr hNe))
  have hLowerSome :
      ∃ vops, lowerVerifierStepsToVOp GF2_64.ringModel witnessVeilProg = some vops ∧
        (evalVOpList GF2_64.ringModel [] vops).2 = true := by
    cases hL : lowerVerifierStepsToVOp GF2_64.ringModel witnessVeilProg with
    | none =>
        exfalso
        simp [lowerVerifierStepsToVOp, lowerVerifierStepsAux, lowerOneVerifierStep,
          witnessVeilProg] at hL
    | some vops =>
        refine ⟨vops, rfl, ?_⟩
        have hEq := (evalVOp_lowerVerifierSteps_eq GF2_64.ringModel witnessGf2_64Streams []
          witnessVeilProg vops hL
          (fun _ _ => by simp [vTapeGet, witnessGf2_64Streams, GF2_64.ringModel])
          (fun c t f => by rfl)).1
        rw [hEq]
        simp [evalVerifierSteps, runVerifierPlain, stepVerifierPlain, witnessVeilProg,
          witnessGf2_64Streams, setWire, GF2_64.ringModel, GF2_64.mul_zero]
  refine ⟨by decide, hVeil, hGraded, hLowerSome⟩

theorem RatBound.eq_half_witness :
    RatBound.eq ⟨1, 2, by decide⟩ ⟨2, 4, by decide⟩ := rfl

/-! ## Merging finite networks and checking branch traces -/

-- Avoid the sparse matcher’s bitset dependency in executable endpoint code.
set_option backward.match.sparseCases false

/-- Equal support is an equality test on canonical sorted keys. A failure at any
single role is a failure of the whole network. -/
@[expose] def mapBin {α : Type} (f : Option α → Option α → Option α) (a b : FinNet α) :
    Option (FinNet α) :=
  if a.support.keys = b.support.keys then
    tabulateNet a.support (fun i => f (a.get? i) (b.get? i))
  else none

@[expose] def mergeFinNet := mapBin (α := BranchLocalProc) mergeProcOpt

theorem mergeFinNet_sound {a b n : FinNet BranchLocalProc} (h : mergeFinNet a b = some n) :
    a.support.keys = b.support.keys ∧ n.support = a.support ∧
    ∀ i ∈ a.support.keys, ∃ p, n.get? i = some p ∧ mergeProcOpt (a.get? i) (b.get? i) = some p := by
  unfold mergeFinNet mapBin at h
  split at h
  next eq => exact ⟨eq, tabulateNet_sound h⟩
  next => cases h

/-- Route a control trace through the existing plain transcript verifier. The
message carries the guard outcomes. The public endpoint computes the trace and
checks every projected process, including roles silent in the chosen arm. -/
@[expose] def branchingProtocol (R : Type) (c : BranchChoreo) (net : FinNet BranchLocalProc) :
    Choreo .plain (.base .empty) R .empty (List Bool) Unit (List BranchEvent)
      (Mode.message .plain (List Bool) fun _ => .pure ()) :=
  .send (List Bool) (P' := fun _ => Unit) (fun bits _ => ⟨bits,()⟩) fun bits =>
    let events := c.trace bits
    let ok := c.roles.keys.all fun i => replayBranch i events (net.endpoint i)
    .finish (.id .empty) (.checkThen "branch replay" ok (.pure events))

theorem branchingProtocol_verified {R : Type} [DecidableEq R] (C : CommRingModel R)
    (S : AlgebraicStreams R) {c : BranchChoreo} {net : FinNet BranchLocalProc}
    (proj : eppBranching c = some net) (bits : List Bool) :
    ((branchingProtocol R c net).jointRun C S bits () (fun _ => ())).verdict =
      some (c.trace bits,()) := by
  have ok : (c.roles.keys.all fun i => replayBranch i (c.trace bits) (net.endpoint i)) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    obtain ⟨p,hp,replay⟩ := (eppBranching_complete proj).2 i hi
    rw [FinNet.endpoint, hp]
    exact replay bits
  simp only [branchingProtocol, Choreo.jointRun, Choreo.jointRunAux, VerifierComp.eval,
    List.all_cons, List.all_nil, ok, Bool.and_true, ↓reduceIte] <;> rfl

end Aurora.Choreo

end
