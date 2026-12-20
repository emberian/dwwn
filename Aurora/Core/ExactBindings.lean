module
public import Aurora.Core.Syntax

/-! # Static exact-use soundness

A control path maps a position in the term to a choice. At a mux or sum elimination, zero
selects the first arm. At a loop, the choice is a trip count capped by fuel.
Different subcomputations and different iterations receive disjoint address
spaces. The count is for a complete syntactic path through the program.
These paths over-approximate the control choices of an execution. They do
not record an evalSem trace. A trapped execution may stop before a read.
-/

public section
namespace Aurora.Core.Syntax
open Aurora.Core

abbrev ControlPath := List Nat → Nat

variable {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
  {D : List (BindEntry S)} {p q : Nat} {a : Ty S} {s : SecrecyLabel}

/-- Count the reads on a single path, selecting one branch and counting
the step separately at each iteration. Expressions evaluate all operands. -/
@[expose] def Term.phiPathReads {Φ D p q a s} (i : Nat) (path : ControlPath) :
    Term S Φ D p q a s → Nat
  | .ret _ x | .parkCut _ _ _ _ _ _ _ x => x.phiReads i
  | .letNeed _ _ _ x k | .letPair _ _ _ _ _ x k | .shiftCommit _ _ _ _ _ x k
  | .memLoad _ _ _ _ _ x k | .specCapCheck _ _ _ x k | .bridgeCut _ _ _ _ _ _ _ x k =>
    x.phiReads i + k.phiPathReads i path
  | .letPhi _ x k =>
    x.phiPathReads i (fun w => path (0::w)) + k.phiPathReads (i+1) (fun w => path (1::w))
  | .squeezeChallenge _ _ _ k => k.phiPathReads (i+1) path
  | .readReg _ _ _ k | .readPc _ _ k => k.phiPathReads i path
  | .memStore _ _ _ _ x y k | .fillCut _ _ _ _ _ _ x y k =>
    x.phiReads i + y.phiReads i + k.phiPathReads i path
  | .parCommit _ _ w pc _ k =>
    w.phiReads i + (pc.map (fun x => x.phiReads i)).getD 0 + k.phiPathReads i path
  | .gammaMux _ c l r | .caseSum _ _ _ _ _ c l r =>
    c.phiReads i + if path [] = 0 then l.phiPathReads i (fun w => path (0::w))
                   else r.phiPathReads i (fun w => path (1::w))
  | .thetaLoop fuel _ x step k =>
    x.phiReads i + ((List.range (min fuel (path []))).map fun j =>
      step.phiPathReads i (fun w => path ((j+1)::w))).sum + k.phiPathReads i (fun w => path (0::w))

/-- A successful zero or one summary is exact for every choice of path. -/
theorem Term.phiReads_path (t : Term S Φ D p q a s) :
    ∀ i path, t.phiReads i ≤ 1 → t.phiPathReads i path = t.phiReads i := by
  induction t with
  | ret | parkCut => intro i path h; rfl
  | readReg _ _ _ _ ih | readPc _ _ _ ih | squeezeChallenge _ _ _ _ ih =>
    intro i path h
    exact ih _ path h
  | letNeed _ _ _ _ _ ih | letPair _ _ _ _ _ _ _ ih | shiftCommit _ _ _ _ _ _ _ ih
  | memLoad _ _ _ _ _ _ _ ih | specCapCheck _ _ _ _ _ ih | bridgeCut _ _ _ _ _ _ _ _ _ ih
  | memStore _ _ _ _ _ _ _ ih | fillCut _ _ _ _ _ _ _ _ _ ih | parCommit _ _ _ _ _ _ ih =>
    intro i path h
    rw [Term.phiReads] at h
    rw [Term.phiPathReads, Term.phiReads, ih _ _ (Nat.le_trans (Nat.le_add_left _ _) h)]
  | letPhi _ _ _ hx hk =>
    intro i path h
    rw [Term.phiReads] at h
    rw [Term.phiPathReads, Term.phiReads,
      hx _ _ (Nat.le_trans (Nat.le_add_right _ _) h),
      hk _ _ (Nat.le_trans (Nat.le_add_left _ _) h)]
  | gammaMux _ c l r hl hr | caseSum _ _ _ _ _ c l r hl hr =>
    intro i path h
    by_cases eq : l.phiReads i = r.phiReads i
    · simp only [Term.phiReads, beq_iff_eq, eq, ↓reduceIte] at h ⊢
      have b := Nat.le_trans (Nat.le_add_left _ _) h
      rw [Term.phiPathReads]
      split
      · rw [hl _ _ (eq.symm ▸ b), eq]
      · rw [hr _ _ b]
    · simp [Term.phiReads, beq_iff_eq, eq] at h
  | thetaLoop fuel _ x step k ih ik =>
    intro i path h
    by_cases hz : step.phiReads i = 0
    · simp only [Term.phiReads, beq_iff_eq, hz, ↓reduceIte] at h ⊢
      have zero : ∀ π, step.phiPathReads i π = 0 := fun π =>
        (ih i π (Nat.le_trans (Nat.le_of_eq hz) (Nat.zero_le _))).trans hz
      have body : ((List.range (min fuel (path []))).map fun j =>
          step.phiPathReads i (fun w => path ((j+1)::w))).sum = 0 := by
        apply List.sum_eq_zero_iff_forall_eq_nat.mpr
        intro n hn
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hn
        exact zero _
      rw [Term.phiPathReads, body, Nat.add_zero, ik _ _ (Nat.le_trans (Nat.le_add_left _ _) h)]
    · simp [Term.phiReads, beq_iff_eq, hz] at h

/-- Admission checks the real Φ index, including repeated equal types. -/
theorem Term.exactBindings_phi_once (t : Term S Φ D p q a s)
    (ok : t.exactBindings = true) {i : Nat} {u : Ty S} {l : SecrecyLabel}
    (slot : Φ[i]? = some (u,l)) (exactTy : u.mustBeExact = true) (path : ControlPath) :
    t.phiPathReads i path = 1 := by
  simp only [Term.exactBindings, Bool.and_eq_true, List.all_eq_true] at ok
  have h := ok.1.2 ((u,l),i) (List.mk_mem_zipIdx_iff_getElem?.mpr slot)
  have count : t.phiReads i = 1 := by
    simpa only [exactTy, Bool.not_true, Bool.false_or, beq_iff_eq] using h
  exact (t.phiReads_path i path (Nat.le_of_eq count)).trans count

theorem Term.exactBindings_delta_supply (t : Term S Φ D p q a s)
    (ok : t.exactBindings = true) (e : BindEntry S) (slot : e ∈ D)
    (exactTy : e.ty.mustBeExact = true) : e.grade = .linExact := by
  simp only [Term.exactBindings, Bool.and_eq_true, List.all_eq_true] at ok
  exact (tyAllowsGrade_exact_iff exactTy _).mp (ok.1.1 e slot)

/-- Direct forwarding and immediate transfer to Δ each consume the new
persistent name exactly once. -/
theorem Term.transfersHead_once (t : Term S Φ D p q a s)
    (h : t.transfersHead = true) (path : ControlPath) : t.phiPathReads 0 path = 1 := by
  have count : t.phiReads 0 = 1 := by
    unfold Term.transfersHead at h
    split at h
    all_goals first
      | rfl
      | (have z := beq_iff_eq.mp h
         rw [Term.phiReads, z]
         rfl)
      | cases h
  exact (t.phiReads_path 0 path (Nat.le_of_eq count)).trans count

/-- Declarative inversion at all binding sites. The loop templates have
fixed linear supplies, so they cannot introduce an exact carrier. -/
@[expose] def Term.BindersOnce {Φ D p q a s} : Term S Φ D p q a s → Prop
  | .ret .. | .parkCut .. => True
  | .readReg _ _ _ k | .readPc _ _ k | .squeezeChallenge _ _ _ k
  | .memLoad _ _ _ _ _ _ k | .memStore _ _ _ _ _ _ k | .specCapCheck _ _ _ _ k
  | .parCommit _ _ _ _ _ k | .bridgeCut _ _ _ _ _ _ _ _ k => k.BindersOnce
  | .letNeed (a := u) g _ _ _ k | .shiftCommit (a := u) _ _ g _ _ _ k =>
    (u.mustBeExact = true → g = .linExact) ∧ k.BindersOnce
  | .letPair (a₁ := u) (a₂ := v) g h _ _ _ _ k
  | .fillCut (posA := u) (negB := v) g h _ _ _ _ _ _ k =>
    (u.mustBeExact = true → g = .linExact) ∧
    (v.mustBeExact = true → h = .linExact) ∧ k.BindersOnce
  | .letPhi (a := u) _ x k =>
    (u.mustBeExact = true → ∀ path, k.phiPathReads 0 path = 1) ∧
    x.BindersOnce ∧ k.BindersOnce
  | .gammaMux _ _ x y => x.BindersOnce ∧ y.BindersOnce
  | .caseSum (a₁ := u) (a₂ := v) g h _ _ _ _ l r =>
    (u.mustBeExact = true → g = .linExact) ∧ (v.mustBeExact = true → h = .linExact) ∧
    l.BindersOnce ∧ r.BindersOnce
  | .thetaLoop (a := u) (b := v) _ _ _ step k =>
    u.mustBeExact = false ∧ v.mustBeExact = false ∧ step.BindersOnce ∧ k.BindersOnce

private theorem exact_if_live {u : Ty S} {g : FIPGrade}
    (ok : tyAllowsGrade u g = true) (h : u.mustBeExact = true) : g = .linExact :=
  (tyAllowsGrade_exact_iff h _).mp ok

private theorem linear_supply_unrestricted {u : Ty S}
    (ok : tyAllowsGrade u .lin = true) : u.mustBeExact = false := by
  cases h : u.mustBeExact with
  | false => rfl
  | true => cases exact_if_live ok h

theorem Term.exactBinders_sound (t : Term S Φ D p q a s)
    (ok : t.exactBinders = true) : t.BindersOnce := by
  induction t with
  | ret | parkCut => trivial
  | readReg _ _ _ _ ih | readPc _ _ _ ih | squeezeChallenge _ _ _ _ ih
  | memLoad _ _ _ _ _ _ _ ih | specCapCheck _ _ _ _ _ ih | bridgeCut _ _ _ _ _ _ _ _ _ ih
  | memStore _ _ _ _ _ _ _ ih | parCommit _ _ _ _ _ _ ih => exact ih ok
  | letNeed _ hg _ _ _ ih => exact ⟨exact_if_live hg.2, ih ok⟩
  | shiftCommit _ _ _ _ _ _ _ ih =>
    simp only [Term.exactBinders, Bool.and_eq_true] at ok
    exact ⟨exact_if_live ok.1, ih ok.2⟩
  | letPair _ _ _ _ _ _ _ ih | fillCut _ _ _ _ _ _ _ _ _ ih =>
    simp only [Term.exactBinders, Bool.and_eq_true] at ok
    exact ⟨exact_if_live ok.1.1, exact_if_live ok.1.2, ih ok.2⟩
  | letPhi _ _ k ix ik =>
    simp only [Term.exactBinders, Bool.and_eq_true] at ok
    refine ⟨fun h => k.transfersHead_once ?_, ix ok.1.2, ik ok.2⟩
    simpa only [h, Bool.not_true, Bool.false_or] using ok.1.1
  | gammaMux _ _ _ _ ix iy =>
    simp only [Term.exactBinders, Bool.and_eq_true] at ok
    exact ⟨ix ok.1,iy ok.2⟩
  | caseSum _ _ _ _ _ _ _ _ il ir =>
    simp only [Term.exactBinders, Bool.and_eq_true] at ok
    exact ⟨exact_if_live ok.1.1.1, exact_if_live ok.1.1.2, il ok.1.2, ir ok.2⟩
  | thetaLoop _ _ _ _ _ ih ik =>
    simp only [Term.exactBinders, Bool.and_eq_true] at ok
    exact ⟨linear_supply_unrestricted ok.1.1.1, linear_supply_unrestricted ok.1.1.2,
      ih ok.1.2, ik ok.2⟩

theorem Term.exactBindings_sound (t : Term S Φ D p q a s)
    (ok : t.exactBindings = true) :
    t.BindersOnce ∧
    (∀ e ∈ D, e.ty.mustBeExact = true → e.grade = .linExact) ∧
    (∀ i u l, Φ[i]? = some (u,l) → Ty.mustBeExact u = true →
      ∀ path, t.phiPathReads i path = 1) := by
  have binders := (Bool.and_eq_true_iff.mp ok).2
  exact ⟨t.exactBinders_sound binders, t.exactBindings_delta_supply ok,
    fun _ _ _ h => t.exactBindings_phi_once ok h⟩

theorem evalPublic?_exact_sound (e : Term S Φ D p q a .pub)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState) (out)
    (ok : e.evalPublic? φ δ st = some out) :
    e.BindersOnce ∧
    (∀ e ∈ D, e.ty.mustBeExact = true → e.grade = .linExact) ∧
    (∀ i u l, Φ[i]? = some (u,l) → Ty.mustBeExact u = true →
      ∀ path, e.phiPathReads i path = 1) :=
  e.exactBindings_sound ((evalPublic?_accepts_iff e φ δ st out).mp ok).2.1

/-! ## Graded reads

The address of an outer variable moves by the number of fresh Δ binders.
A loop's step sees only its own accumulator, so it contributes no reads of
the outer Δ. Its accumulator is checked separately at every invocation.
-/

/-- One occurrence requests a linear borrow. Zero occurrences request
weakening and two or more request contraction. -/
@[expose] def readDemand : Nat → FIPGrade
  | 0 => .zero
  | 1 => .lin
  | _+2 => .omega

theorem readDemand_add (m n : Nat) :
    readDemand (m+n) = (readDemand m).add (readDemand n) := by
  match m, n with
  | 0, _ => rw [Nat.zero_add]; rfl
  | _, 0 => rw [Nat.add_zero, readDemand, FIPGrade.zero_add]
  | 1, 1 | 1, _+2 | _+2, 1 | _+2, _+2 => rfl

private theorem readDemand_once {g : FIPGrade} {n : Nat}
    (linear : g = .lin ∨ g = .linExact) (h : FIPGrade.SubFIP (readDemand n) g) :
    n = 1 := by
  rcases linear with rfl | rfl <;> match n with
  | 0 => cases h
  | 1 => rfl
  | _+2 => cases h

/-- The supply at a position covers its actual number of reads. -/
@[expose] def ReadsAt (D : List (BindEntry S)) (i n : Nat) : Prop :=
  ∀ e, D[i]? = some e → FIPGrade.SubFIP (readDemand n) e.grade

theorem readsAt_closed_witness :
    ReadsAt (S := stdAlgSig) [⟨.coCut .unit .unit,.linExact,.pub⟩] 0 1 := by
  intro e he
  cases Option.some.inj he
  rfl

private theorem UnusedCtx.reads (u : UnusedCtx D) : ∀ i, ReadsAt D i 0 := by
  induction u with
  | nil => intro i e h; cases i <;> cases h
  | cons drop _ ih =>
    intro i e h
    cases i with
    | zero => cases Option.some.inj h; exact drop
    | succ i => exact ih i e h

/-- Combine two subcounts at the same de Bruijn position. The split's
non-bottom premise discharges the exceptional case of grade monotonicity. -/
theorem SplitCtx.reads {L R : List (BindEntry S)} (sp : SplitCtx L R D) {i m n : Nat}
    (hl : ReadsAt L i m) (hr : ReadsAt R i n) : ReadsAt D i (m+n) := by
  induction sp generalizing i with
  | nil => intro e h; cases i <;> cases h
  | @cons ty l r g label L R D nb sub _ ih =>
    cases i with
    | zero =>
      intro e h
      cases Option.some.inj h
      have left := hl ⟨ty,l,label⟩ rfl
      have right := hr ⟨ty,r,label⟩ rfl
      have mono : FIPGrade.SkewLe (l.add r) ((readDemand m).add (readDemand n)) :=
        FIPGrade.add_mono (.inr left) (.inr right)
      rw [readDemand_add]
      exact FIPGrade.sub_trans (mono.resolve_left nb) sub
    | succ i => exact ih (i := i) hl hr

@[expose] def DeltaVar.deltaReads {D a s} (i : Nat) : DeltaVar D (a : Ty S) s → Nat
  | .here .. => if i == 0 then 1 else 0
  | .there _ x =>
    match i with
    | 0 => 0
    | j+1 => x.deltaReads j

theorem DeltaVar.deltaReads_sound (x : DeltaVar D a s) :
    ∀ i, ReadsAt D i (x.deltaReads i) := by
  induction x with
  | here lin _ u =>
    intro i e h
    cases i with
    | zero => cases Option.some.inj h; exact lin
    | succ i => exact u.reads i e h
  | there drop _ ih =>
    intro i e h
    cases i with
    | zero => cases Option.some.inj h; exact drop
    | succ i => exact ih i e h

@[expose] def Expr.deltaReads {Φ D a s} (i : Nat) : Expr S Φ D a s → Nat
  | .deltaVar v => v.deltaReads i
  | .weakenSec _ x | .wordToAddr x | .addrOffset _ x | .algNeg x
  | .algScale _ x | .inl x | .inr x | .readCommitted x | .virtLift _ x
  | .virtPullbackLin _ x | .forceVirt x => x.deltaReads i
  | .bvBin _ _ x y | .bvUlt _ x y | .algBin _ _ x y | .pair _ x y
  | .virtAdd _ x y | .virtMul _ x y => x.deltaReads i + y.deltaReads i
  | .litUnit .. | .litBool .. | .litWord .. | .litAddr .. | .litCap ..
  | .litAlg .. | .phiVar .. => 0

theorem Expr.deltaReads_sound (x : Expr S Φ D a s) (i : Nat) :
    ReadsAt D i (x.deltaReads i) := by
  induction x with
  | litUnit u | litBool _ u | litWord _ u | litAddr _ u | litCap _ u
  | litAlg _ _ u | phiVar _ u => exact u.reads i
  | deltaVar v => exact v.deltaReads_sound i
  | weakenSec _ _ ih | wordToAddr _ ih | addrOffset _ _ ih | algNeg _ ih
  | algScale _ _ ih | inl _ ih | inr _ ih | readCommitted _ ih | virtLift _ _ ih
  | virtPullbackLin _ _ ih | forceVirt _ ih => exact ih
  | bvBin _ sp _ _ hl hr | bvUlt sp _ _ hl hr | algBin _ sp _ _ hl hr
  | pair sp _ _ hl hr | virtAdd sp _ _ hl hr | virtMul sp _ _ hl hr =>
    exact sp.reads hl hr

theorem Expr.deltaReads_linear (x : Expr S Φ D a s) {i : Nat} {e : BindEntry S}
    (slot : D[i]? = some e) (linear : e.grade = .lin ∨ e.grade = .linExact) :
    x.deltaReads i = 1 :=
  readDemand_once linear (x.deltaReads_sound i e slot)

@[expose] def RegWriteBatch.deltaReads {Φ D} (i : Nat) : RegWriteBatch S Φ D → Nat
  | .nil _ => 0
  | .cons _ _ x rest => x.deltaReads i + rest.deltaReads i

theorem RegWriteBatch.deltaReads_sound (w : RegWriteBatch S Φ D) (i : Nat) :
    ReadsAt D i (w.deltaReads i) := by
  induction w with
  | nil u => exact u.reads i
  | cons _ sp x _ ih => exact sp.reads (x.deltaReads_sound i) ih

theorem RegWriteBatch.deltaReads_linear (w : RegWriteBatch S Φ D) {i : Nat} {e : BindEntry S}
    (slot : D[i]? = some e) (linear : e.grade = .lin ∨ e.grade = .linExact) :
    w.deltaReads i = 1 :=
  readDemand_once linear (w.deltaReads_sound i e slot)

/-- Count only the references to the specified input slot on this path.
The bindings introduced by the term are counted in their own bodies. -/
@[expose] def Term.deltaPathReads {Φ D p q a s} (i : Nat) (path : ControlPath) :
    Term S Φ D p q a s → Nat
  | .ret _ x | .parkCut _ _ _ _ _ _ _ x => x.deltaReads i
  | .letNeed _ _ _ x k | .shiftCommit _ _ _ _ _ x k | .memLoad _ _ _ _ _ x k =>
    x.deltaReads i + k.deltaPathReads (i+1) path
  | .letPair _ _ _ _ _ x k | .bridgeCut _ _ _ _ _ _ _ x k =>
    x.deltaReads i + k.deltaPathReads (i+2) path
  | .letPhi _ x k =>
    x.deltaPathReads i (fun w => path (0::w)) + k.deltaPathReads i (fun w => path (1::w))
  | .squeezeChallenge _ _ _ k => k.deltaPathReads i path
  | .readReg _ _ _ k | .readPc _ _ k => k.deltaPathReads (i+1) path
  | .specCapCheck _ _ _ x k => x.deltaReads i + k.deltaPathReads i path
  | .memStore _ _ _ _ x y k =>
    x.deltaReads i + y.deltaReads i + k.deltaPathReads i path
  | .fillCut _ _ _ _ _ _ x y k =>
    x.deltaReads i + (y.deltaReads i + k.deltaPathReads (i+2) path)
  | .parCommit _ _ w pc _ k =>
    w.deltaReads i + (pc.map (fun x => x.deltaReads i)).getD 0 + k.deltaPathReads i path
  | .caseSum _ _ _ _ _ c l r =>
    c.deltaReads i + if path [] = 0 then l.deltaPathReads (i+1) (fun w => path (0::w))
                     else r.deltaPathReads (i+1) (fun w => path (1::w))
  | .gammaMux _ c l r =>
    c.deltaReads i + if path [] = 0 then l.deltaPathReads i (fun w => path (0::w))
                     else r.deltaPathReads i (fun w => path (1::w))
  | .thetaLoop _ _ x _ k =>
    x.deltaReads i + k.deltaPathReads (i+1) (fun w => path (0::w))

theorem Term.deltaPathReads_sound (t : Term S Φ D p q a s) :
    ∀ i path, ReadsAt D i (t.deltaPathReads i path) := by
  induction t with
  | ret _ x | parkCut _ _ _ _ _ _ _ x => intro i _; exact x.deltaReads_sound i
  | letNeed _ _ sp x _ ih | shiftCommit _ _ _ _ sp x _ ih | memLoad _ _ _ _ sp x _ ih =>
    intro i path
    exact sp.reads (x.deltaReads_sound i) (ih (i+1) path)
  | letPair _ _ _ _ sp x _ ih | bridgeCut _ _ _ _ _ _ sp x _ ih =>
    intro i path
    exact sp.reads (x.deltaReads_sound i) (ih (i+2) path)
  | letPhi sp _ _ ix ik =>
    intro i path
    exact sp.reads (ix i (fun w => path (0::w))) (ik i (fun w => path (1::w)))
  | squeezeChallenge _ _ _ _ ih => exact ih
  | readReg _ _ _ _ ih | readPc _ _ _ ih =>
    intro i path
    exact (ih (i+1) path)
  | specCapCheck _ _ sp x _ ih =>
    intro i path
    exact sp.reads (x.deltaReads_sound i) (ih i path)
  | memStore _ _ sp rest x y _ ih =>
    intro i path
    exact rest.reads (sp.reads (x.deltaReads_sound i) (y.deltaReads_sound i)) (ih i path)
  | fillCut _ _ _ _ sp rest x y _ ih =>
    intro i path
    exact sp.reads (x.deltaReads_sound i) (rest.reads (y.deltaReads_sound i) (ih (i+2) path))
  | parCommit sp rest w pc unused _ ih =>
    intro i path
    cases pc with
    | none => exact rest.reads (sp.reads (w.deltaReads_sound i) ((unused rfl).reads i)) (ih i path)
    | some v => exact rest.reads (sp.reads (w.deltaReads_sound i) (v.deltaReads_sound i)) (ih i path)
  | caseSum _ _ _ _ sp c _ _ hl hr =>
    intro i path
    rw [Term.deltaPathReads]
    split
    · exact sp.reads (c.deltaReads_sound i) (hl (i+1) _)
    · exact sp.reads (c.deltaReads_sound i) (hr (i+1) _)
  | gammaMux sp c _ _ hl hr =>
    intro i path
    rw [Term.deltaPathReads]
    split
    · exact sp.reads (c.deltaReads_sound i) (hl i _)
    · exact sp.reads (c.deltaReads_sound i) (hr i _)
  | thetaLoop _ sp x _ _ _ ik =>
    intro i path
    exact sp.reads (x.deltaReads_sound i) (ik (i+1) (fun w => path (0::w)))

/-- A typed linear or exact input is read once on every complete path,
even before the additional type-specific admission check. -/
theorem Term.deltaPathReads_linear (t : Term S Φ D p q a s) {i : Nat} {e : BindEntry S}
    (slot : D[i]? = some e) (linear : e.grade = .lin ∨ e.grade = .linExact)
    (path : ControlPath) : t.deltaPathReads i path = 1 :=
  readDemand_once linear (t.deltaPathReads_sound i path e slot)

/-- The exactness obligation can arise from either a carrier or its grade. -/
@[expose] def Term.SlotOnce (i : Nat) (t : Term S Φ D p q a s) : Prop :=
  ∀ e : BindEntry S, D[i]? = some e →
    (e.ty.mustBeExact = true ∨ e.grade = .lin ∨ e.grade = .linExact) →
    ∀ path, t.deltaPathReads i path = 1

theorem Term.exactBindings_delta_once (t : Term S Φ D p q a s)
    (ok : t.exactBindings = true) (i : Nat) : t.SlotOnce i := by
  intro e slot obligation
  apply t.deltaPathReads_linear slot
  rcases obligation with h | linear
  · exact .inr (t.exactBindings_delta_supply ok e (List.mem_of_getElem? slot) h)
  · exact linear

private theorem slotOnce_at (t : Term S Φ D p q a s) {i : Nat} {e : BindEntry S}
    (slot : D[i]? = some e) (admitted : e.ty.mustBeExact = true → e.grade = .linExact) :
    t.SlotOnce i := by
  intro b hb obligation
  cases Option.some.inj (slot.symm.trans hb)
  apply t.deltaPathReads_linear slot
  exact obligation.elim (fun h => .inr (admitted h)) id

private theorem firstSlot {u : Ty S} {g : FIPGrade} {l : SecrecyLabel}
    (t : Term S Φ (⟨u,g,l⟩::D) p q a s) (ok : tyAllowsGrade u g = true) :
    t.SlotOnce 0 :=
  slotOnce_at t (e := ⟨u,g,l⟩) rfl (exact_if_live ok)

private theorem secondSlot {u : Ty S} {g : FIPGrade} {l : SecrecyLabel} {b : BindEntry S}
    (t : Term S Φ (b::⟨u,g,l⟩::D) p q a s) (ok : tyAllowsGrade u g = true) :
    t.SlotOnce 1 :=
  slotOnce_at t (e := ⟨u,g,l⟩) rfl (exact_if_live ok)

/-- Inspect each local slot in the body that receives it. A loop step
gets a fresh linear accumulator on each invocation. Both halves of a
resume and both projections of a pair have separate positions. -/
@[expose] def Term.DeltaBindersOnce {Φ D p q a s} : Term S Φ D p q a s → Prop
  | .ret .. | .parkCut .. => True
  | .letNeed _ _ _ _ k | .shiftCommit _ _ _ _ _ _ k | .readReg _ _ _ k
  | .readPc _ _ k | .memLoad _ _ _ _ _ _ k => k.SlotOnce 0 ∧ k.DeltaBindersOnce
  | .letPair _ _ _ _ _ _ k | .fillCut _ _ _ _ _ _ _ _ k | .bridgeCut _ _ _ _ _ _ _ _ k =>
    k.SlotOnce 0 ∧ k.SlotOnce 1 ∧ k.DeltaBindersOnce
  | .squeezeChallenge _ _ _ k | .memStore _ _ _ _ _ _ k
  | .specCapCheck _ _ _ _ k | .parCommit _ _ _ _ _ k => k.DeltaBindersOnce
  | .letPhi _ x k | .gammaMux _ _ x k => x.DeltaBindersOnce ∧ k.DeltaBindersOnce
  | .thetaLoop _ _ _ step k | .caseSum _ _ _ _ _ _ step k =>
    step.SlotOnce 0 ∧ k.SlotOnce 0 ∧ step.DeltaBindersOnce ∧ k.DeltaBindersOnce

theorem Term.exactBinders_delta_once (t : Term S Φ D p q a s)
    (ok : t.exactBinders = true) : t.DeltaBindersOnce := by
  induction t with
  | ret | parkCut => trivial
  | letNeed _ hg _ _ k ih => exact ⟨firstSlot k hg.2, ih ok⟩
  | readReg _ _ _ k ih | readPc _ _ k ih | memLoad _ _ _ _ _ _ k ih =>
    exact ⟨firstSlot k rfl, ih ok⟩
  | shiftCommit _ _ _ _ _ _ k ih =>
    simp only [Term.exactBinders, Bool.and_eq_true] at ok
    exact ⟨firstSlot k ok.1, ih ok.2⟩
  | letPair _ _ _ _ _ _ k ih | fillCut _ _ _ _ _ _ _ _ k ih =>
    simp only [Term.exactBinders, Bool.and_eq_true] at ok
    exact ⟨firstSlot k ok.1.1, secondSlot k ok.1.2, ih ok.2⟩
  | bridgeCut _ _ _ _ _ _ _ _ k ih =>
    exact ⟨firstSlot k rfl, secondSlot k rfl, ih ok⟩
  | squeezeChallenge _ _ _ _ ih | memStore _ _ _ _ _ _ _ ih
  | specCapCheck _ _ _ _ _ ih | parCommit _ _ _ _ _ _ ih => exact ih ok
  | letPhi _ _ _ ix ik =>
    simp only [Term.exactBinders, Bool.and_eq_true] at ok
    exact ⟨ix ok.1.2, ik ok.2⟩
  | gammaMux _ _ _ _ ix ik =>
    simp only [Term.exactBinders, Bool.and_eq_true] at ok
    exact ⟨ix ok.1, ik ok.2⟩
  | thetaLoop _ _ _ step k ix ik | caseSum _ _ _ _ _ _ step k ix ik =>
    simp only [Term.exactBinders, Bool.and_eq_true] at ok
    exact ⟨firstSlot step ok.1.1.1, firstSlot k ok.1.1.2, ix ok.1.2, ik ok.2⟩

/-- Admission covers the two input zones and all local binder bodies.
These are counts along complete syntactic paths. No claim of one read
is made for the executed prefix before a trap. -/
theorem Term.exactBindings_all_reads (t : Term S Φ D p q a s)
    (ok : t.exactBindings = true) :
    t.BindersOnce ∧ t.DeltaBindersOnce ∧
    (∀ i, t.SlotOnce i) ∧
    (∀ i u l, Φ[i]? = some (u,l) → Ty.mustBeExact u = true →
      ∀ path, t.phiPathReads i path = 1) := by
  have h := t.exactBindings_sound ok
  exact ⟨h.1, t.exactBinders_delta_once (Bool.and_eq_true_iff.mp ok).2,
    t.exactBindings_delta_once ok, h.2.2⟩

theorem evalPublic?_all_reads (t : Term S Φ D p q a .pub)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState) (out)
    (accepted : t.evalPublic? φ δ st = some out) :
    t.BindersOnce ∧ t.DeltaBindersOnce ∧
    (∀ i (e : BindEntry S), D[i]? = some e →
      (e.ty.mustBeExact = true ∨ e.grade = .lin ∨ e.grade = .linExact) →
      ∀ path, t.deltaPathReads i path = 1) ∧
    (∀ i u l, Φ[i]? = some (u,l) → Ty.mustBeExact u = true →
      ∀ path, t.phiPathReads i path = 1) :=
  t.exactBindings_all_reads ((evalPublic?_accepts_iff t φ δ st out).mp accepted).2.1

end Aurora.Core.Syntax
end
