module

public import Aurora.Core.SpatialTransition

/-!
Exact word cells as a separating conjunction, and the local rules of the
typed evaluator that a cell-level program logic needs.

`CellsSat cs w` says that the view `w` is the disjoint join of one exclusive
anchored word per entry of `cs`, and nothing else. The rules below conclude
`LocalWP concreteUmemHeapModel` for `evalSem` on one constructor from the same
judgment on its continuation. A load takes its value from the owned cell: the
machine word is determined by ownership and `realizes`, for every frame.
-/
public section
namespace Aurora.Core.Spatial
open Syntax Umem

structure Cell where
  space : Nat
  addr : BitVec 64
  val : BitVec 64
  deriving DecidableEq, Repr

@[expose] def cellView (c : Cell) : UmemView :=
  singleton (wordPath c.space c.addr) (.anchoredCell (bytesLE c.val))

/-- Separating conjunction of exact, aligned word cells. -/
@[expose] def CellsSat : List Cell → UmemView → Prop
  | [], w => w = .hole
  | c :: cs, w => alignedWord c.addr = true ∧
      ∃ rest, viewOp (cellView c) rest = some w ∧ CellsSat cs rest

theorem cellsSat_cons {c : Cell} {cs : List Cell} {w : UmemView} :
    CellsSat (c :: cs) w ↔ alignedWord c.addr = true ∧
      ∃ rest, viewOp (cellView c) rest = some w ∧ CellsSat cs rest := Iff.rfl

theorem CellsSat.owned {cs : List Cell} {w : UmemView} {c : Cell}
    (h : CellsSat cs w) (hc : c ∈ cs) :
    alignedWord c.addr = true ∧
      focus (wordPath c.space c.addr) w = .exclLeaf (.anchoredCell (bytesLE c.val)) := by
  induction cs generalizing w with
  | nil => cases hc
  | cons d ds ih =>
    obtain ⟨al, rest, op, tl⟩ := cellsSat_cons.mp h
    rcases List.mem_cons.mp hc with rfl | hin
    · exact ⟨al, (exclusive_focus op (focus_singleton _ _)).2⟩
    · obtain ⟨al', fo⟩ := ih tl hin
      exact ⟨al', (exclusive_focus ((viewOp_comm _ _).trans op) fo).2⟩

theorem replaceLeaf_singleton (p : NibPath) (old k : ExclKind) :
    replaceLeaf p k (singleton p old) = singleton p k := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    unfold replaceLeaf
    change UmemView.capNode 0 0 0 _ = UmemView.capNode 0 0 0 _
    apply congrArg (UmemView.capNode 0 0 0)
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [↓reduceIte]
      exact ih
    · simp only [hj, ↓reduceIte]

/-- Writing the head cell replaces exactly its leaf. -/
theorem CellsSat.store_head {sp : Nat} {a old new : BitVec 64} {cs : List Cell} {w : UmemView}
    (h : CellsSat (⟨sp, a, old⟩ :: cs) w) :
    CellsSat (⟨sp, a, new⟩ :: cs)
      (replaceLeaf (wordPath sp a) (.anchoredCell (bytesLE new)) w) := by
  obtain ⟨al, rest, op, tl⟩ := cellsSat_cons.mp h
  refine cellsSat_cons.mpr ⟨al, rest, ?_, tl⟩
  have moved := replace_split (k := .anchoredCell (bytesLE new)) op (focus_singleton _ _)
  unfold cellView at moved ⊢
  rw [replaceLeaf_singleton] at moved
  exact moved

private theorem viewOp_swap {x y r r1 w : UmemView}
    (h1 : viewOp x r = some r1) (h2 : viewOp y r1 = some w) :
    ∃ r2, viewOp y r = some r2 ∧ viewOp x r2 = some w := by
  have a := viewOp_assoc y x r
  rw [h1, Option.bind_some, h2] at a
  obtain ⟨yx, hyx, hw⟩ := Option.bind_eq_some_iff.mp a
  have b := viewOp_assoc x y r
  rw [(viewOp_comm x y).trans hyx, Option.bind_some, hw] at b
  obtain ⟨r2, hr2, hx⟩ := Option.bind_eq_some_iff.mp b.symm
  exact ⟨r2, hr2, hx⟩

/-- The conjunction does not depend on the order in which cells are listed. -/
theorem CellsSat.perm {cs cs' : List Cell} {w : UmemView}
    (h : CellsSat cs w) (p : cs.Perm cs') : CellsSat cs' w := by
  induction p generalizing w with
  | nil => exact h
  | cons c _ ih =>
    obtain ⟨al, rest, op, tl⟩ := cellsSat_cons.mp h
    exact cellsSat_cons.mpr ⟨al, rest, op, ih tl⟩
  | swap c d l =>
    obtain ⟨ald, r1, opd, tl⟩ := cellsSat_cons.mp h
    obtain ⟨alc, r, opc, tl'⟩ := cellsSat_cons.mp tl
    obtain ⟨r2, hd, hc⟩ := viewOp_swap opc opd
    exact cellsSat_cons.mpr ⟨alc, r2, hc, cellsSat_cons.mpr ⟨ald, r, hd, tl'⟩⟩
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)

theorem CellsSat.append {as bs : List Cell} {a b w : UmemView}
    (ha : CellsSat as a) (hb : CellsSat bs b) (h : viewOp a b = some w) : CellsSat (as ++ bs) w := by
  induction as generalizing a w with
  | nil =>
    cases ha
    rw [viewOp_hole_left] at h
    cases h
    exact hb
  | cons c as ih =>
    obtain ⟨al, rest, op, tl⟩ := cellsSat_cons.mp ha
    have assoc := viewOp_assoc (cellView c) rest b
    rw [op, Option.bind_some, h] at assoc
    obtain ⟨mid, hm, hw⟩ := Option.bind_eq_some_iff.mp assoc.symm
    exact cellsSat_cons.mpr ⟨al, mid, hw, ih tl hm⟩

/-- Ownership of a list of cells divides at any point of the list. -/
theorem CellsSat.divide {as bs : List Cell} {w : UmemView} (h : CellsSat (as ++ bs) w) :
    ∃ a b, CellsSat as a ∧ CellsSat bs b ∧ viewOp a b = some w := by
  induction as generalizing w with
  | nil => exact ⟨.hole, w, rfl, h, viewOp_hole_left w⟩
  | cons c as ih =>
    obtain ⟨al, rest, op, tl⟩ := cellsSat_cons.mp h
    obtain ⟨a, b, ha, hb, hab⟩ := ih tl
    have assoc := viewOp_assoc (cellView c) a b
    rw [hab, Option.bind_some, op] at assoc
    obtain ⟨a', ha', hw⟩ := Option.bind_eq_some_iff.mp assoc
    exact ⟨a', b, cellsSat_cons.mpr ⟨al, a, ha', ha⟩, hb, hw⟩

/-- One view holds one word at an address, however its cells are listed. -/
theorem CellsSat.value_unique {cs ds : List Cell} {w : UmemView} (h : CellsSat cs w)
    (k : CellsSat ds w) {sp : Nat} {a u v : BitVec 64}
    (hu : (⟨sp, a, u⟩ : Cell) ∈ cs) (hv : (⟨sp, a, v⟩ : Cell) ∈ ds) : u = v := by
  have x := (h.owned hu).2.symm.trans (k.owned hv).2
  exact bytesLE_injective (ExclKind.anchoredCell.inj (UmemView.exclLeaf.inj x))

/-- Join of the cell views, when they are pairwise disjoint. -/
@[expose] def joinCells : List Cell → Option UmemView
  | [] => some .hole
  | c :: cs => (joinCells cs).bind fun rest => viewOp (cellView c) rest

theorem CellsSat.of_join {cs : List Cell} {w : UmemView}
    (al : ∀ c ∈ cs, alignedWord c.addr = true) (h : joinCells cs = some w) : CellsSat cs w := by
  induction cs generalizing w with
  | nil => cases h; rfl
  | cons c cs ih =>
    obtain ⟨rest, hr, op⟩ := Option.bind_eq_some_iff.mp h
    exact cellsSat_cons.mpr ⟨al c (List.mem_cons_self ..), rest, op,
      ih (fun d hd => al d (List.mem_cons_of_mem _ hd)) hr⟩

/-- A machine whose memory holds every listed word realizes the cells. -/
theorem CellsSat.realized {cs : List Cell} {w : UmemView} {s : MachineState}
    (h : CellsSat cs w) (mem : ∀ c ∈ cs, s.mem c.space c.addr = c.val) :
    concreteUmemHeapModel.realizes s w := by
  induction cs generalizing w with
  | nil =>
    cases h
    exact fun p => .empty p
  | cons c cs ih =>
    obtain ⟨al, rest, op, tl⟩ := cellsSat_cons.mp h
    refine realizes_join (realizes_singleton ?_)
      (ih tl (fun d hd => mem d (List.mem_cons_of_mem _ hd))) op
    rw [← mem c (List.mem_cons_self ..)]
    exact .exactWord _ _ ((alignedWord_iff _).mp al)

/-- In any realized total view, an owned cell fixes the machine word. -/
theorem CellsSat.mem_eq {cs : List Cell} {own frame total : UmemView} {s : MachineState}
    (h : CellsSat cs own) (split : viewOp own frame = some total)
    (real : concreteUmemHeapModel.realizes s total) {c : Cell} (hc : c ∈ cs) :
    s.mem c.space c.addr = c.val := by
  obtain ⟨al, fo⟩ := h.owned hc
  have m := real (wordPath c.space c.addr)
  rw [(exclusive_focus split fo).2] at m
  exact (bytesLE_injective (m.anchored_value al)).symm

/-! ## Local rules for one constructor -/

section Rules
variable {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
  {Δ Δ₁ Δ₂ Δ₁₂ Δ₃ : List (BindEntry S)} {p q : Nat} {a a₁ a₂ b : Ty S}
  {sec secA secP secCond : SecrecyLabel}
  {s : MachineState} {w : UmemView} {Q : Outcome b.denote → Obs → UmemView → Prop}

theorem LocalWP.mono {A : Type} {H : HeapModel} {run : MachineState → Outcome A × Obs}
    {Q R : Outcome A → Obs → UmemView → Prop} {s : MachineState} {w : UmemView}
    (h : LocalWP H run Q s w) (imp : ∀ o obs u, Q o obs u → R o obs u) :
    LocalWP H run R s w := by
  intro f total hf hr
  obtain ⟨x, y, hxy, hr', hi, hq⟩ := h f total hf hr
  exact ⟨x, y, hxy, hr', hi, imp _ _ _ hq⟩

theorem localWP_ret (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (hp : p ≤ q) (e : Expr S Φ Δ b sec)
    (h : Q (.ok (evalExpr φ δ e) s) StepObs.empty w) :
    LocalWP concreteUmemHeapModel (fun st => evalSem φ δ st (.ret hp e)) Q s w := by
  intro f total hf hr
  dsimp only
  rw [evalSem]
  exact ⟨w, total, hf, hr, concrete_intact_refl f s, h⟩

theorem localWP_letPair {H : HeapModel} (φ : PhiEnv Φ) (δ : DeltaEnv Δ)
    (g₁ g₂ : FIPGrade) (hg₁ : g₁ ≠ .bot) (hg₂ : g₂ ≠ .bot) (sp : SplitCtx Δ₁ Δ₂ Δ)
    (scrut : Expr S Φ Δ₁ (.prod a₁ a₂) secP)
    (body : Term S Φ (⟨a₁, g₁, secP⟩ :: ⟨a₂, g₂, secP⟩ :: Δ₂) p q b sec)
    (h : LocalWP H (fun st => evalSem φ
      (.cons (mkEntryVal (ty := a₁) (sec := secP) g₁ (evalExpr φ (splitDeltaEnv sp δ).1 scrut).1)
        (.cons (mkEntryVal (ty := a₂) (sec := secP) g₂ (evalExpr φ (splitDeltaEnv sp δ).1 scrut).2)
          (splitDeltaEnv sp δ).2)) st body) Q s w) :
    LocalWP H (fun st => evalSem φ δ st (.letPair g₁ g₂ hg₁ hg₂ sp scrut body)) Q s w := by
  intro f total hf hr
  dsimp only
  rw [evalSem]
  exact h f total hf hr

/-- A capability check that passes is not an event. -/
theorem localWP_specCapCheck {H : HeapModel} (φ : PhiEnv Φ) (δ : DeltaEnv Δ)
    (bank : Nat) (rights : UInt8) (sp : SplitCtx Δ₁ Δ₂ Δ) (cap : Expr S Φ Δ₁ .cap .pub)
    (onPass : Term S Φ Δ₂ p q b sec)
    (pass : ((evalExpr φ (splitDeltaEnv sp δ).1 cap).bankId == bank &&
      decide (u8And (evalExpr φ (splitDeltaEnv sp δ).1 cap).rightsBits rights = rights)) = true)
    (h : LocalWP H (fun st => evalSem φ (splitDeltaEnv sp δ).2 st onPass) Q s w) :
    LocalWP H (fun st => evalSem φ δ st (.specCapCheck bank rights sp cap onPass)) Q s w := by
  intro f total hf hr
  have hx := h f total hf hr
  dsimp only at hx ⊢
  rw [evalSem]
  generalize splitDeltaEnv sp δ = d at pass hx ⊢
  obtain ⟨d₁, d₂⟩ := d
  dsimp only at pass hx ⊢
  rw [ite_eq_left pass]
  exact hx

theorem localWP_gammaMux (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (sp : SplitCtx Δ₁ Δ₂ Δ)
    (cond : Expr S Φ Δ₁ .bool secCond) (thenBr elseBr : Term S Φ Δ₂ p q b sec)
    (yes : evalExpr φ (splitDeltaEnv sp δ).1 cond = true →
      LocalWP concreteUmemHeapModel (fun st => evalSem φ (splitDeltaEnv sp δ).2 st thenBr)
        (fun o more => Q o (StepObs.append
          { StepObs.empty with secretDepBranch := (secCond == .hid) } more)) s w)
    (no : evalExpr φ (splitDeltaEnv sp δ).1 cond = false →
      LocalWP concreteUmemHeapModel (fun st => evalSem φ (splitDeltaEnv sp δ).2 st elseBr)
        (fun o more => Q o (StepObs.append
          { StepObs.empty with secretDepBranch := (secCond == .hid) } more)) s w) :
    LocalWP concreteUmemHeapModel
      (fun st => evalSem φ δ st (.gammaMux sp cond thenBr elseBr)) Q s w := by
  intro f total hf hr
  dsimp only
  rw [evalSem]
  generalize splitDeltaEnv sp δ = d at yes no ⊢
  obtain ⟨d₁, d₂⟩ := d
  dsimp only at yes no ⊢
  cases hb : evalExpr φ d₁ cond with
  | true =>
    obtain ⟨x, y, hxy, hr', hi, hq⟩ := yes hb f total hf hr
    exact ⟨x, y, hxy, hr', hi, hq⟩
  | false =>
    obtain ⟨x, y, hxy, hr', hi, hq⟩ := no hb f total hf hr
    exact ⟨x, y, hxy, hr', hi, hq⟩

theorem localWP_caseSum (φ : PhiEnv Φ) (δ : DeltaEnv Δ)
    (g₁ g₂ : FIPGrade) (hg₁ : g₁ ≠ .zero ∧ g₁ ≠ .bot) (hg₂ : g₂ ≠ .zero ∧ g₂ ≠ .bot)
    (sp : SplitCtx Δ₁ Δ₂ Δ) (scrut : Expr S Φ Δ₁ (.sum a₁ a₂) secP)
    (left : Term S Φ (⟨a₁, g₁, secP⟩ :: Δ₂) p q b sec)
    (right : Term S Φ (⟨a₂, g₂, secP⟩ :: Δ₂) p q b sec)
    (inl : ∀ v, evalExpr φ (splitDeltaEnv sp δ).1 scrut = .inl v →
      LocalWP concreteUmemHeapModel (fun st => evalSem φ
        (.cons (mkEntryVal (ty := a₁) (sec := secP) g₁ v) (splitDeltaEnv sp δ).2) st left)
        (fun o more => Q o (StepObs.append
          { StepObs.empty with secretDepBranch := (secP == .hid) } more)) s w)
    (inr : ∀ v, evalExpr φ (splitDeltaEnv sp δ).1 scrut = .inr v →
      LocalWP concreteUmemHeapModel (fun st => evalSem φ
        (.cons (mkEntryVal (ty := a₂) (sec := secP) g₂ v) (splitDeltaEnv sp δ).2) st right)
        (fun o more => Q o (StepObs.append
          { StepObs.empty with secretDepBranch := (secP == .hid) } more)) s w) :
    LocalWP concreteUmemHeapModel
      (fun st => evalSem φ δ st (.caseSum g₁ g₂ hg₁ hg₂ sp scrut left right)) Q s w := by
  intro f total hf hr
  dsimp only
  rw [evalSem]
  generalize splitDeltaEnv sp δ = d at inl inr ⊢
  obtain ⟨d₁, d₂⟩ := d
  dsimp only at inl inr ⊢
  cases hv : evalExpr φ d₁ scrut with
  | inl v =>
    obtain ⟨x, y, hxy, hr', hi, hq⟩ := inl v hv f total hf hr
    exact ⟨x, y, hxy, hr', hi, hq⟩
  | inr v =>
    obtain ⟨x, y, hxy, hr', hi, hq⟩ := inr v hv f total hf hr
    exact ⟨x, y, hxy, hr', hi, hq⟩

private theorem meter_step_realizes {s : MachineState} {z : UmemView}
    (hr : concreteUmemHeapModel.realizes s z) :
    concreteUmemHeapModel.realizes { s with meter := s.meter - 1 } z :=
  fun p => (hr p).transfer rfl (fun _ _ _ => rfl) (Nat.le_refl _) (fun _ _ h => h)

private theorem meter_step_intact (f : UmemView) (s : MachineState) :
    concreteUmemHeapModel.intact f s { s with meter := s.meter - 1 } :=
  ⟨fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

/-- A load from an owned exact cell binds the cell's word, masked to the
access width, and spends one unit of meter. -/
theorem localWP_memLoad_cell (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (space : Nat) (width : ByteWidth)
    (g : FIPGrade) (hg : g ≠ .zero ∧ g ≠ .bot) (sp : SplitCtx Δ₁ Δ₂ Δ)
    (addr : Expr S Φ Δ₁ .addr .pub)
    (body : Term S Φ (⟨.word 64, g, .pub⟩ :: Δ₂) p q b sec) {v : BitVec 64}
    (meter : s.meter ≠ 0)
    (aligned : alignedWord (evalExpr φ (splitDeltaEnv sp δ).1 addr) = true)
    (owned : focus (wordPath space (evalExpr φ (splitDeltaEnv sp δ).1 addr)) w =
      .exclLeaf (.anchoredCell (bytesLE v)))
    (h : LocalWP concreteUmemHeapModel (fun st => evalSem φ
        (.cons (mkEntryVal (ty := .word 64) (sec := .pub) g (width.maskWord64 v))
          (splitDeltaEnv sp δ).2) st body)
        (fun o more => Q o (StepObs.append { StepObs.empty with memAccesses :=
          [⟨space, evalExpr φ (splitDeltaEnv sp δ).1 addr, width.byteCount, false⟩] } more))
        { s with meter := s.meter - 1 } w) :
    LocalWP concreteUmemHeapModel
      (fun st => evalSem φ δ st (.memLoad space width g hg sp addr body)) Q s w := by
  intro f total hf hr
  have cell := hr (wordPath space (evalExpr φ (splitDeltaEnv sp δ).1 addr))
  rw [(exclusive_focus hf owned).2] at cell
  have value : s.mem space (evalExpr φ (splitDeltaEnv sp δ).1 addr) = v :=
    (bytesLE_injective (cell.anchored_value aligned)).symm
  obtain ⟨x, y, hxy, hr', hi, hq⟩ := h f total hf (meter_step_realizes hr)
  have live : ¬ ((s.meter == 0) = true) := fun e => meter (beq_iff_eq.mp e)
  dsimp only at hr' hi hq ⊢
  rw [evalSem, ite_eq_right live]
  generalize splitDeltaEnv sp δ = d at value hr' hi hq ⊢
  obtain ⟨d₁, d₂⟩ := d
  dsimp only at value hr' hi hq ⊢
  rw [value]
  exact ⟨x, y, hxy, hr', concrete_intact_trans (meter_step_intact f s) hi, hq⟩

/-- A store to an owned exact cell replaces the cell's word and spends one
unit of meter. The frame is untouched for every frame. -/
theorem localWP_memStore_cell (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (space : Nat) (width : ByteWidth)
    (spAV : SplitCtx Δ₁ Δ₂ Δ₁₂) (spRest : SplitCtx Δ₁₂ Δ₃ Δ)
    (addr : Expr S Φ Δ₁ .addr .pub) (val : Expr S Φ Δ₂ (.word 64) .pub)
    (body : Term S Φ Δ₃ p q b sec) {old : ByteArray}
    (meter : s.meter ≠ 0)
    (aligned : alignedWord
      (evalExpr φ (splitDeltaEnv spAV (splitDeltaEnv spRest δ).1).1 addr) = true)
    (owned : focus (wordPath space
        (evalExpr φ (splitDeltaEnv spAV (splitDeltaEnv spRest δ).1).1 addr)) w =
      .exclLeaf (.anchoredCell old))
    (h : LocalWP concreteUmemHeapModel
        (fun st => evalSem φ (splitDeltaEnv spRest δ).2 st body)
        (fun o more => Q o (StepObs.append { StepObs.empty with memAccesses :=
          [⟨space, evalExpr φ (splitDeltaEnv spAV (splitDeltaEnv spRest δ).1).1 addr,
            width.byteCount, true⟩] } more))
        { s with
          mem := fun spc adr =>
            if spc == space && decide (adr.toNat = BitVec.toNat
              (evalExpr φ (splitDeltaEnv spAV (splitDeltaEnv spRest δ).1).1 addr)) then
              width.maskWord64 (evalExpr φ (splitDeltaEnv spAV (splitDeltaEnv spRest δ).1).2 val)
            else s.mem spc adr
          meter := s.meter - 1 }
        (replaceLeaf (wordPath space
            (evalExpr φ (splitDeltaEnv spAV (splitDeltaEnv spRest δ).1).1 addr))
          (.anchoredCell (bytesLE (width.maskWord64
            (evalExpr φ (splitDeltaEnv spAV (splitDeltaEnv spRest δ).1).2 val)))) w)) :
    LocalWP concreteUmemHeapModel
      (fun st => evalSem φ δ st (.memStore space width spAV spRest addr val body)) Q s w := by
  intro f total hf hr
  generalize hA : evalExpr φ (splitDeltaEnv spAV (splitDeltaEnv spRest δ).1).1 addr = A
    at aligned owned h
  generalize hV : width.maskWord64
    (evalExpr φ (splitDeltaEnv spAV (splitDeltaEnv spRest δ).1).2 val) = V at h
  let t : MachineState := { s with
    mem := fun spc adr =>
      if spc == space && decide (adr.toNat = BitVec.toNat A) then V else s.mem spc adr
    meter := s.meter - 1 }
  have atKey : t.mem space A = V := by simp [t]
  have perm : CanWrite w space A width :=
    ⟨⟨aligned, by cases width <;> decide, rfl⟩, .inr ⟨old, owned⟩⟩
  have step := store_evolves (s := s) (t := t) perm (by
    intro i b'
    by_cases key : i = space ∧ b' = A
    · exact .inl key
    · right
      have key' : ¬ (i = space ∧ b'.toNat = BitVec.toNat A) :=
        fun hk => key ⟨hk.1, BitVec.eq_of_toNat_eq hk.2⟩
      simp only [t, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, key', ↓reduceIte]) rfl rfl
  rw [atKey] at step
  have moved : storeOwn space A V w =
      replaceLeaf (wordPath space A) (.anchoredCell (bytesLE V)) w := by
    unfold storeOwn
    rw [owned]
  rw [moved] at step
  obtain ⟨mid, hm, hr', hi⟩ := step f total hf hr
  obtain ⟨x, y, hxy, hr'', hi', hq⟩ := h f mid hm hr'
  have live : ¬ ((s.meter == 0) = true) := fun e => meter (beq_iff_eq.mp e)
  dsimp only at hr'' hi' hq ⊢
  rw [evalSem, ite_eq_right live]
  generalize splitDeltaEnv spRest δ = d at hA hV hr'' hi' hq ⊢
  obtain ⟨dAV, d₃⟩ := d
  dsimp only at hA hV hr'' hi' hq ⊢
  generalize splitDeltaEnv spAV dAV = e at hA hV ⊢
  obtain ⟨e₁, e₂⟩ := e
  dsimp only at hA hV ⊢
  rw [hA, hV]
  exact ⟨x, y, hxy, hr'', concrete_intact_trans hi hi', hq⟩

end Rules

end Aurora.Core.Spatial
