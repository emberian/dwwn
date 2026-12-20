module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ScopedFusion

/-! Static effect summaries and typed derived operations for the scoped fold. -/
public section
set_option backward.match.sparseCases false

namespace Aurora.Core.ScopedFoldEngine
open Aurora.Core.Syntax Aurora.Core.ABT Aurora.Meta.ContextualDeLaM
open Aurora.Meta.HigherOrderNbe ScopedTransfer

variable {S : AlgSig} {Φ Ψ : IntCtx S} {Δ L R Γ : LinCtx S}
  {p q : Nat} {a b : Ty S} {s : SecrecyLabel}

/-! ## Static effects and dynamic traces

Each site contributes one entry, regardless of loop fuel. Branch arms and loop
edges may over-approximate execution. A trap retains all preceding observations.
-/

structure EffectSummary where
  ifc : Bool
  spaces : List Nat
  deriving DecidableEq, Repr

@[expose] def accessedSpaces {Φ Δ p q a s} : Term S Φ Δ p q a s → List Nat
  | .ret .. | .parkCut .. => []
  | .letNeed _ _ _ _ k | .letPair _ _ _ _ _ _ k | .readReg _ _ _ k | .readPc _ _ k
  | .specCapCheck _ _ _ _ k | .squeezeChallenge _ _ _ k | .shiftCommit _ _ _ _ _ _ k
  | .bridgeCut _ _ _ _ _ _ _ _ k | .fillCut _ _ _ _ _ _ _ _ k | .parCommit _ _ _ _ _ k =>
      accessedSpaces k
  | .letPhi _ x k | .gammaMux _ _ x k | .caseSum _ _ _ _ _ _ x k | .thetaLoop _ _ _ x k =>
      accessedSpaces x ++ accessedSpaces k
  | .memLoad i _ _ _ _ _ k | .memStore i _ _ _ _ _ k => i :: accessedSpaces k

@[expose] def IfcEffectSummary (t : Term S Φ Δ p q a s) : EffectSummary :=
  ⟨t.isIfcSafe, accessedSpaces t⟩

@[expose] def Covers (ss : List Nat) (o : StepObs) : Prop :=
  ∀ e ∈ o.memAccesses, e.space ∈ ss

namespace Covers
variable {x y : List Nat} {o r : StepObs}

theorem empty (x : List Nat) : Covers x .empty := fun _ h => nomatch h

theorem left (h : Covers x o) (y : List Nat) : Covers (x ++ y) o :=
  fun e he => List.mem_append_left _ (h e he)

theorem right (x : List Nat) (h : Covers y o) : Covers (x ++ y) o :=
  fun e he => List.mem_append_right _ (h e he)

theorem append (h : Covers x o) (hr : Covers x r) : Covers x (o.append r) := by
  intro e he
  exact (List.mem_append.mp he).elim (h e) (hr e)

theorem cons (ev : MemAccess) (h : Covers x o) :
    Covers (ev.space :: x) ({ StepObs.empty with memAccesses := [ev] }.append o) := by
  intro e he
  rcases List.mem_cons.mp he with eq | ht
  · exact eq ▸ .head _
  · exact .tail _ (h e ht)

theorem strided {A B C : Type} (stride : Nat)
    (step : A → MachineState → StepOutcome (Sum A B) × StepObs)
    (exit : B → MachineState → StepOutcome C × StepObs)
    (hs : ∀ a st, Covers x (step a st).2) (hk : ∀ b st, Covers y (exit b st).2)
    (n : Nat) (a : A) (st : MachineState) :
    Covers (x ++ y) (runStridedThetaLoop stride step exit n a st).2 := by
  cases stride with
  | zero =>
    unfold runStridedThetaLoop
    induction n generalizing a st with
    | zero => exact empty _
    | succ n ih =>
      have h := (hs a st).left y
      rw [runThetaLoop]
      cases he : step a st with
      | mk out obs =>
        rw [he] at h
        cases out with
        | trapped => exact h
        | ok v t =>
          cases v with
          | inl u => exact h.append (ih u t)
          | inr b => exact h.append (right x (hk b t))
  | succ d =>
    suffices ∀ (i base : Nat),
        Covers (x ++ y) (runThetaPhases step exit (d+1) base n i a st).2 from this 0 st.phaseOffset
    induction n generalizing a st with
    | zero => exact fun _ _ => empty _
    | succ n ih =>
      intro i base
      have h := (hs a {st with phaseOffset := base + i * (d+1)}).left y
      rw [runThetaPhases]
      cases he : step a {st with phaseOffset := base + i * (d+1)} with
      | mk out obs =>
        rw [he] at h
        cases out with
        | trapped => exact h
        | ok v t =>
          cases v with
          | inl u => exact h.append (ih u t (i+1) base)
          | inr b => exact h.append (right x (hk b {t with phaseOffset := base}))

end Covers

@[expose] def effects (S : AlgSig) : ScopedInterp S where
  E := fun _ _ _ _ => Bool
  W := fun _ _ => Bool
  T := fun _ _ _ _ _ _ => EffectSummary
  expr := Expr.isPublic
  writes := RegWriteBatch.isIfcSafe
  term := IfcEffectSummary

@[expose] def effectTransfer (S : AlgSig) : ScopedTransfer (source S) (effects S) where
  expr := fun _ _ _ s => ⟨fun _ pub => pub = (s == .pub)⟩
  writes := fun _ _ => ⟨fun _ safe => safe = true⟩
  term := fun _ _ _ _ _ _ => ⟨fun t z => z.ifc = t.isIfcSafe ∧
    ∀ φ δ st, Covers z.spaces (evalSem φ δ st t).2⟩

set_option maxHeartbeats 1600000 in
theorem effectFusion (S : AlgSig) : ScopedFusion (effectTransfer S) where
  exprLaw := fun _ _ => rfl
  writeLaw := by
    intro Φ Δ w
    cases w with
    | nil => exact fun _ => rfl
    | cons => exact fun h => h.2
  termLaw := by
    intro Φ Δ p q a s t h
    refine ⟨rfl, ?_⟩
    intro φ δ st
    cases t <;> simp only [termKids, E, W, T, effectTransfer, source, effects, id,
      IfcEffectSummary, accessedSpaces, true_and, evalSem] at h ⊢
    case ret | parkCut => exact Covers.empty _
    case letPhi =>
      split
      · exact Covers.left (h.1 _ _ _) _
      · exact (Covers.left (h.1 _ _ _) _).append (Covers.right _ (h.2 _ _ _))
    case gammaMux | caseSum =>
      split
      · exact Covers.left (h.2.1 _ _ _) _
      · exact Covers.right _ (h.2.2 _ _ _)
    case thetaLoop =>
      exact Covers.strided _ _ _ (fun _ _ => h.2.1 _ _ _) (fun _ _ => h.2.2 _ _ _) _ _ _
    case memLoad =>
      split
      · exact Covers.empty _
      · exact Covers.cons _ (h.2 _ _ _)
    case memStore =>
      split
      · exact Covers.empty _
      · exact Covers.cons _ (h.2.2 _ _ _)
    case specCapCheck =>
      split
      · exact h.2 _ _ _
      · exact Covers.empty _
    case parCommit =>
      split
      · exact Covers.empty _
      · exact h.2.2 _ _ _
    case fillCut =>
      split
      · exact h.2.2 _ _ _
      · exact Covers.empty _
    case letNeed | letPair | shiftCommit | bridgeCut => exact h.2 _ _ _
    case squeezeChallenge | readReg | readPc => exact h _ _ _

theorem ifcEffectSummary_sound (t : Term S Φ Δ p q a s) :
    (IfcEffectSummary t).ifc = t.isIfcSafe ∧
    ∀ φ δ st, Covers (IfcEffectSummary t).spaces (evalSem φ δ st t).2 :=
  (effectFusion S).fundamental t

theorem standardFusion :
    ScopedFusion (renameTransfer stdAlgSig) ∧ ScopedFusion (frameTransfer stdAlgSig) ∧
      ScopedFusion (effectTransfer stdAlgSig) :=
  ⟨renamingFusion _, frameFusion _, effectFusion _⟩

/-- The original summary suffices after both context changes, even with
unrelated hidden values. Result equality includes traps, state and trace. -/
theorem ifcEffectSummary_public (t : Term S Φ Δ p q a .pub)
    (safe : (IfcEffectSummary t).ifc = true) (ρ : PhiRen Φ Ψ) (Γ : LinCtx S)
    (φ : PhiEnv Φ) (ψ : PhiEnv Ψ) (hp : PhiPubEq φ (ρ.pull ψ))
    (δ : DeltaEnv Δ) (ε : DeltaEnv (Δ ++ zeroizeCtx Γ))
    (hd : DeltaPubEq δ (frameEnv Γ ε)) (st : MachineState) :
    let z := evalSem ψ ε st (frameTerm Γ (walk copy ρ t))
    z = evalSem φ δ st t ∧ Covers (IfcEffectSummary t).spaces z.2 := by
  have summary := ifcEffectSummary_sound t
  have eq := evalSem_isIfcSafe_pub_noninterference t (summary.1.symm.trans safe) _ _ hp _ _ hd st
  dsimp only
  rw [frameRenameSim, ← eq]
  exact ⟨rfl, summary.2 φ δ st⟩

/-! ## Extending the signature by typed derived operations

An open family at the valence (expression, two-bound command). The handler
receives the value of the expression and a continuation for *every* pair of
fresh entries. No context, ambient valuation or syntax is passed to it.
-/

variable {u v : BindEntry S} {l : SecrecyLabel}

structure ScopedOp (a : Ty S) (l : SecrecyLabel) (u v : BindEntry S) where
  emit : ∀ {Φ L R Δ p q b s}, SplitCtx L R Δ → Expr S Φ L a l →
    Term S Φ (u :: v :: R) p q b s → Term S Φ Δ p q b s
  run : ∀ {C : Type}, a.denote → MachineState →
    (EntryDenote u → EntryDenote v → MachineState → StepOutcome C × StepObs) →
    StepOutcome C × StepObs
  sites : List Nat
  evaluation : ∀ {Φ L R Δ p q b s} (sp : SplitCtx L R Δ) (x : Expr S Φ L a l)
    (k : Term S Φ (u :: v :: R) p q b s) φ δ st,
    evalSem φ δ st (emit sp x k) =
      run (evalExpr φ (splitDeltaEnv sp δ).1 x) st (fun y z st' =>
        evalSem φ (.cons y (.cons z (splitDeltaEnv sp δ).2)) st' k)
  summary : ∀ {Φ L R Δ p q b s} (sp : SplitCtx L R Δ) (x : Expr S Φ L a l)
    (k : Term S Φ (u :: v :: R) p q b s),
    IfcEffectSummary (emit sp x k) = ⟨k.isIfcSafe, sites ++ accessedSpaces k⟩

namespace ScopedOp
variable (op : ScopedOp a l u v) (sp : SplitCtx L R Δ) (x : Expr S Φ L a l)
    (k : Term S Φ (u :: v :: R) p q b s)

/-- Act directly on the children, including the body under both fresh entries. -/
theorem rename (ρ : PhiRen Φ Ψ) (φ : PhiEnv Ψ) (δ : DeltaEnv Δ) (st : MachineState) :
    evalSem φ δ st (op.emit sp (elimBoxExpr copy ρ x) (walk copy ρ k)) =
      evalSem (ρ.pull φ) δ st (op.emit sp x k) := by
  have hx : ∀ φ δ, evalExpr φ δ (elimBoxExpr copy ρ x) = evalExpr (ρ.pull φ) δ x :=
    (renamingFusion S).expression x ρ
  simp only [op.evaluation, hx, PhiRenamingSim]

theorem frame (Γ : LinCtx S) (φ : PhiEnv Φ) (δ : DeltaEnv (Δ ++ zeroizeCtx Γ))
    (st : MachineState) :
    evalSem φ δ st (op.emit (frameSplit Γ sp) (frameExpr Γ x) (frameTerm Γ k)) =
      evalSem φ (frameEnv Γ δ) st (op.emit sp x k) := by
  have hx : ∀ φ δ, evalExpr φ δ (frameExpr Γ x) = evalExpr φ (frameEnv Γ δ) x :=
    (frameFusion S).expression x Γ
  have hk := fun δ st => ZeroFrameWeakeningSim Γ φ δ st k
  simp only [op.evaluation, hx, hk, frameEnv_cons₂, frameEnv_left, frameEnv_right]

theorem collect :
    (op.emit sp x k).isIfcSafe = k.isIfcSafe ∧ ∀ φ δ st,
    Covers (op.sites ++ accessedSpaces k) (evalSem φ δ st (op.emit sp x k)).2 := by
  have h := ifcEffectSummary_sound (op.emit sp x k)
  rw [op.summary] at h
  exact ⟨h.1.symm, h.2⟩

/-- Fused extension rule. Only the children are transformed, so a client
can use the operation directly without normalizing its expansion first. -/
theorem fuse (ρ : PhiRen Φ Ψ) (Γ : LinCtx S) (φ : PhiEnv Ψ)
    (δ : DeltaEnv (Δ ++ zeroizeCtx Γ)) (st : MachineState) :
    let z := evalSem φ δ st (op.emit (frameSplit Γ sp)
      (frameExpr Γ (elimBoxExpr copy ρ x)) (frameTerm Γ (walk copy ρ k)))
    z = evalSem (ρ.pull φ) (frameEnv Γ δ) st (op.emit sp x k) ∧
      Covers (op.sites ++ accessedSpaces k) z.2 := by
  dsimp only
  rw [op.frame, op.rename]
  exact ⟨rfl, (op.collect sp x k).2 _ _ st⟩

end ScopedOp

/-- Pair elimination binds the first projection at index zero. -/
@[expose] def elimPair2 (a b : Ty S) (l : SecrecyLabel) (g h : FIPGrade)
    (hg : g ≠ .bot) (hh : h ≠ .bot) :
    ScopedOp (.prod a b) l ⟨a,g,l⟩ ⟨b,h,l⟩ where
  emit := Term.letPair g h hg hh
  run := fun xy st k => k (mkEntryVal g xy.1) (mkEntryVal h xy.2) st
  sites := []
  evaluation := fun _ _ _ _ _ _ => rfl
  summary := fun _ _ _ => rfl

/-- Use the proof on the parent split to route the live tail past
the pure arithmetic. No extra weakening premise is needed. -/
@[expose] def routeTail {L R Δ : LinCtx S} :
    SplitCtx L R Δ → SplitCtx (zeroizeCtx R) R R
  | .nil => .nil
  | @SplitCtx.cons _ _ g h _ _ _ _ _ nb _ sp =>
    .cons (by revert nb; cases g <;> cases h <;> decide)
      (FIPGrade.sub_refl _) (routeTail sp)

private theorem routeTail_right (sp : SplitCtx L R Δ) (δ : DeltaEnv R) :
    (splitDeltaEnv (routeTail sp) δ).2 = δ := by
  induction sp with
  | nil => cases δ; rfl
  | @cons _ _ g _ _ _ _ _ _ _ _ ih =>
    cases δ with
    | cons x δ =>
      cases g <;> exact congrArg (DeltaEnv.cons x) (ih δ)

/-- The sign bit contributes minus its ordinary weight, so subtract
twice that weight from the zero-extended load. -/
@[expose] def sign32Expr (Φ : IntCtx S) (R : LinCtx S) :
    Expr S Φ (⟨.word 64,.omega,.pub⟩ :: zeroizeCtx R) (.word 64) .pub :=
  let raw : Expr S Φ (⟨.word 64,.lin,.pub⟩ :: zeroizeCtx R) (.word 64) .pub :=
    .deltaVar (.here rfl rfl (unusedOfZeroized R))
  let split : SplitCtx (⟨.word 64,.lin,.pub⟩ :: zeroizeCtx R)
      (⟨.word 64,.zero,.pub⟩ :: zeroizeCtx R) (⟨.word 64,.lin,.pub⟩ :: zeroizeCtx R) :=
    .cons (by decide) rfl (frameZeroSplit R)
  let unused := UnusedCtx.cons (e := ⟨.word 64,.zero,.pub⟩) rfl (unusedOfZeroized R)
  .bvBin .sub (.cons (g₁ := .lin) (g₂ := .lin) (by decide) rfl (frameZeroSplit R)) raw
    (.bvBin .mul split (.bvBin .bitAnd split raw (.litWord 0x80000000#64 unused))
      (.litWord 2#64 unused))

theorem sign32_correct (w : BitVec 64) :
    let x := ByteWidth.b4.maskWord64 w
    x - (x &&& 0x80000000#64) * 2#64 = (w.setWidth 32).signExtend 64 := by
  have mask : ByteWidth.b4.maskWord64 w = (w.setWidth 32).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [ByteWidth.maskWord64_native]
    change (w &&& 0xffffffff#64).toNat = _
    rw [BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_setWidth]
    exact Nat.and_two_pow_sub_one_eq_mod w.toNat 32
  dsimp only
  rw [mask]
  generalize w.setWidth 32 = x
  have bit : (x.setWidth 64).getLsbD 31 = x.msb := by
    rw [BitVec.getLsbD_setWidth, BitVec.msb_eq_getLsbD_last]
    rfl
  rw [show 0x80000000#64 = BitVec.twoPow 64 31 by rfl, BitVec.and_twoPow, bit]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend, BitVec.toNat_sub, BitVec.toNat_setWidth_of_le (by decide)]
  have hx := x.isLt
  cases x.msb <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · change (2^64 - 0 + x.toNat) % 2^64 = x.toNat + 0
    omega
  · change (2^64 - 2^32 + x.toNat) % 2^64 = x.toNat + (2^64 - 2^32)
    omega

theorem eval_sign32Expr (φ : PhiEnv Φ) (R : LinCtx S)
    (δ : DeltaEnv (zeroizeCtx R)) (w : BitVec 64) :
    evalExpr φ (.cons (e := ⟨.word 64,.omega,.pub⟩) (ByteWidth.b4.maskWord64 w) δ) (sign32Expr Φ R) =
      (w.setWidth 32).signExtend 64 := by
  let x := ByteWidth.b4.maskWord64 w
  change x - (evalBvBin .bitAnd x 0x80000000#64) * 2#64 = _
  rw [evalBvBin_bitAnd]
  exact sign32_correct w

/-- One physical four-byte read. The second binding is the erased
raw-load placeholder. Clients can only consume the signed result. -/
@[expose] def signedBody (sp : SplitCtx L R Δ)
    (k : Term S Φ (⟨.word 64,.lin,.pub⟩ :: ⟨.word 64,.zero,.pub⟩ :: R) p q b s) :
    Term S Φ (⟨.word 64,.omega,.pub⟩ :: R) p q b s :=
  .letNeed .lin ⟨by decide, rfl⟩
    (.cons (g₁ := .omega) (g₂ := .zero) (by decide) rfl (routeTail sp)) (sign32Expr Φ R) k

theorem eval_signedBody (φ : PhiEnv Φ) (sp : SplitCtx L R Δ) (δ : DeltaEnv R)
    (st : MachineState) (w : BitVec 64)
    (k : Term S Φ (⟨.word 64,.lin,.pub⟩ :: ⟨.word 64,.zero,.pub⟩ :: R) p q b s) :
    evalSem φ (.cons (mkEntryVal (ty := .word 64) (sec := .pub) .omega (ByteWidth.b4.maskWord64 w)) δ) st (signedBody sp k) =
      evalSem φ (.cons (e := ⟨.word 64,.lin,.pub⟩) ((w.setWidth 32).signExtend 64) (.cons (e := ⟨.word 64,.zero,.pub⟩) () δ)) st k := by
  change evalSem φ (.cons (e := ⟨.word 64,.lin,.pub⟩)
    (evalExpr φ (.cons (e := ⟨.word 64,.omega,.pub⟩) (ByteWidth.b4.maskWord64 w) (splitDeltaEnv (routeTail sp) δ).1)
      (sign32Expr Φ R)) (.cons (e := ⟨.word 64,.zero,.pub⟩) () (splitDeltaEnv (routeTail sp) δ).2)) st k = _
  rw [eval_sign32Expr, routeTail_right]

@[expose] def loadSigned32 (S : AlgSig) (space : Nat) :
    ScopedOp (S := S) .addr .pub ⟨.word 64,.lin,.pub⟩ ⟨.word 64,.zero,.pub⟩ where
  emit := fun sp x k => .memLoad space .b4 .omega (by decide) sp x (signedBody sp k)
  run := fun addr st k =>
    if st.meter == 0 then (.trapped .outOfMeter st, .empty)
    else
      let z := k (((st.mem space addr).setWidth 32).signExtend 64) () {st with meter := st.meter - 1}
      (z.1, { StepObs.empty with memAccesses := [⟨space, addr, 4, false⟩] }.append z.2)
  sites := [space]
  evaluation := by
    intro Φ L R Δ p q b s sp x k φ δ st
    simp only [evalSem, eval_signedBody] <;> rfl
  summary := fun _ _ _ => rfl

/-! ## Rejected local actions -/

abbrev addressCtx : IntCtx stdAlgSig := [(.addr,.pub)]

abbrev returnLoad {Φ : IntCtx stdAlgSig} :
    Term stdAlgSig Φ [⟨.word 64,.lin,.pub⟩,⟨.word 64,.zero,.pub⟩] 0 0 (.word 64) .pub :=
  .ret (Nat.le_refl 0) (.deltaVar (.here rfl rfl (.cons rfl .nil)))

/-- Nonempty coverage through a real read, including a negative input
with nonzero high bits. The only meter unit is consumed. -/
theorem signedLoad_fires :
    let st : MachineState :=
      { pc := 0, regs := fun _ => 0, mem := fun _ _ => 0x1234567880000001#64,
        transcript := [], squeezeCursor := 0, meter := 1 }
    let t : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
      (loadSigned32 stdAlgSig 7).emit .nil (.litAddr 8 .nil) returnLoad
    let z := evalSem .nil .nil st t
    z.1 = .ok 0xffffffff80000001#64 {st with meter := 0} ∧
      z.2.memAccesses = [⟨7, 8, 4, false⟩] ∧ Covers [7] z.2 := by
  intro st t z
  refine ⟨?_, rfl, (ifcEffectSummary_sound t).2 .nil .nil st⟩
  unfold z t
  rw [ScopedOp.evaluation]
  have sx : ((0x1234567880000001#64).setWidth 32).signExtend 64 = 0xffffffff80000001#64 :=
    by decide +kernel
  rw [← sx]
  rfl

/-- Keeping the old address index after extending Φ violates the renaming
equation. The first access is wrong even if the words happen to be equal. -/
theorem missing_expression_child_refuted (st : MachineState) (space : Nat) :
    let ρ : PhiRen addressCtx ((.addr,.pub) :: addressCtx) := .wk
    let op := loadSigned32 stdAlgSig space
    let src : Term stdAlgSig addressCtx [] 0 0 (.word 64) .pub :=
      op.emit .nil (.phiVar (.here rfl) .nil) returnLoad
    let skipped : Term stdAlgSig ((.addr,.pub) :: addressCtx) [] 0 0 (.word 64) .pub :=
      op.emit .nil (.phiVar (.here rfl) .nil) (walk copy ρ returnLoad)
    ¬ ∀ φ, evalSem φ .nil {st with meter := 1} skipped =
      evalSem (ρ.pull φ) .nil {st with meter := 1} src := by
  intro ρ op src skipped bad
  have same := congrArg (fun z => z.2.memAccesses.head?.map (fun ev => ev.addr))
    (bad (.cons 8#64 (.cons 16#64 .nil)))
  exact (by decide : some 8#64 ≠ some 16#64) same

abbrev bitEntry : BindEntry stdAlgSig := ⟨.bool,.omega,.pub⟩

/-- Omitting the two weakenings captures the first projection in place
of the live outer variable. Both references typecheck at the same sort. -/
theorem unshifted_binder_index_refuted (st : MachineState) :
    let op := elimPair2 (S := stdAlgSig) .bool .bool .pub .omega .omega (by decide) (by decide)
    let sp : SplitCtx [⟨.bool,.zero,.pub⟩] [bitEntry] [bitEntry] :=
      .cons (by decide) rfl .nil
    let x : Expr stdAlgSig [] [⟨.bool,.zero,.pub⟩] (.prod .bool .bool) .pub :=
      .pair (.cons (g₁ := .zero) (g₂ := .zero) (by decide) rfl .nil)
        (.litBool false (.cons rfl .nil)) (.litBool false (.cons rfl .nil))
    let shifted : Term stdAlgSig [] [bitEntry,bitEntry,bitEntry] 0 0 .bool .pub :=
      .ret (Nat.le_refl 0) (.deltaVar (.there rfl (.there rfl (.here rfl rfl .nil))))
    let stale : Term stdAlgSig [] [bitEntry,bitEntry,bitEntry] 0 0 .bool .pub :=
      .ret (Nat.le_refl 0) (.deltaVar (.here rfl rfl (.cons rfl (.cons rfl .nil))))
    ¬ ∀ δ, evalSem .nil δ st (op.emit sp x stale) = evalSem .nil δ st (op.emit sp x shifted) := by
  intro op sp x shifted stale bad
  have same := bad (.cons true .nil)
  change (Aurora.Prelude.StepOutcome.ok false st, StepObs.empty) =
    (.ok true st, StepObs.empty) at same
  cases same

end Aurora.Core.ScopedFoldEngine
