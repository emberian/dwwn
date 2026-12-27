module
public import Aurora.Core.SpatialWP

/-! # Exact-use soundness on static and executed paths

A control path maps a position in the term to a choice. At a mux or sum elimination, zero
selects the first arm. At a loop, the choice is a trip count capped by fuel.
Different subcomputations and different iterations receive disjoint address
spaces. The count is for a complete syntactic path through the program.
The static counts cover every path. The recorder below selects the path
of a successful execution. A trapped execution may stop before a read.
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

/-! ## Executed paths

The recorder follows the same state changes as `evalSem`. A run carries the
ordinary outcome and observations alongside its control choices. Erasing the
additional data preserves the entire result, including traps. The trace is
local evidence for the evaluator. It may contain private commitment inputs
and must never be used as the public observation.
-/

/-- Inputs of a single executed shift, including the actual blinding policy. -/
structure CommitEvent (S : AlgSig) where
  ty : Ty S
  value : ty.denote
  clear : Bool
  pads : Option BlindPads
  tag : UInt64
  phase : Nat
  holder : CommitHolder
  blind : UInt64 → Nat → CommitHolder → List UInt64 → Option BlindPads → List UInt64

@[expose] def CommitEvent.absorbed (ev : CommitEvent S) : List UInt64 :=
  if ev.clear then ev.tag :: UInt64.ofNat ev.phase :: ev.ty.encodeWords ev.value
  else ev.blind ev.tag ev.phase ev.holder (ev.ty.encodeWords ev.value) ev.pads

structure ExecTrace (S : AlgSig) where
  path : ControlPath
  commits : List (CommitEvent S)

/-- Only completed runs have a full control path. On a trap the events
are still the executed prefix, including any effects before the trap. -/
structure TracedRun (S : AlgSig) (α : Type) where
  result : StepOutcome α × StepObs
  trace : ExecTrace S
  accounted : (trace.commits.map (fun ev => ev.absorbed.length)).sum ≤ result.2.transcriptCount

namespace TracedRun
variable {α β : Type}

@[expose] def stop (out : StepOutcome α) : TracedRun S α :=
  ⟨(out, .empty), ⟨fun _ => 0, []⟩, Nat.zero_le _⟩

@[expose] def pre (o : StepObs) (r : TracedRun S α) : TracedRun S α :=
  ⟨(r.result.1, o.append r.result.2), r.trace, Nat.le_trans r.accounted (Nat.le_add_left _ _)⟩

@[expose] def commit (ev : CommitEvent S) (r : TracedRun S α) : TracedRun S α :=
  ⟨(r.result.1, { StepObs.empty with transcriptCount := ev.absorbed.length }.append r.result.2),
   ⟨r.trace.path, ev :: r.trace.commits⟩, by
     rw [List.map_cons, List.sum_cons]
     exact Nat.add_le_add_left r.accounted _⟩

@[expose] def join (f : ControlPath → ControlPath → ControlPath)
    (r : TracedRun S α) (u : TracedRun S β) : TracedRun S β :=
  ⟨(u.result.1, r.result.2.append u.result.2),
   ⟨f r.trace.path u.trace.path, r.trace.commits ++ u.trace.commits⟩, by
     rw [List.map_append, List.sum_append]
     exact Nat.add_le_add r.accounted u.accounted⟩

@[expose] def abort (r : TracedRun S α) (reason : TrapReason) (st : MachineState) :
    TracedRun S β := ⟨(.trapped reason st, r.result.2), r.trace, r.accounted⟩

/-- The let-bound computation owns position 0 and the body owns position 1. -/
@[expose] def seqPath (x k : ControlPath) : ControlPath
  | [] => 0
  | 0 :: w => x w
  | _ :: w => k w

@[expose] def bindRun (r : TracedRun S α) (k : α → MachineState → TracedRun S β) :
    TracedRun S β :=
  match r.result.1 with
  | .trapped reason st => abort r reason st
  | .ok v st => join seqPath r (k v st)

@[expose] def arm (i : Nat) (r : TracedRun S α) : TracedRun S α :=
  ⟨r.result, ⟨fun w => match w with
    | [] => i
    | _ :: rest => r.trace.path rest, r.trace.commits⟩, r.accounted⟩

/-- Position 0 is the continuation. Each step prepended to a loop
shifts all later step positions by one, leaving position 0 fixed. -/
@[expose] def loopPath (more : Bool) (x tail : ControlPath) : ControlPath
  | [] => if more then tail [] + 1 else 1
  | 0 :: w => if more then tail (0 :: w) else tail w
  | 1 :: w => x w
  | (i+2) :: w => tail ((i+1) :: w)

@[expose] def loop {A B : Type} (step : A → MachineState → TracedRun S (Sum A B))
    (exit : B → MachineState → TracedRun S α) (stride base : Nat) :
    Nat → Nat → A → MachineState → TracedRun S α
  | 0, _, _, st => stop (.trapped .outOfFuel (Spatial.restore stride base st))
  | k+1, i, x, st =>
    let r := step x (Spatial.rebase stride base i st)
    match r.result.1 with
    | .trapped reason t => abort r reason (Spatial.restore stride base t)
    | .ok (.inl y) t => join (loopPath true) r (loop step exit stride base k (i+1) y t)
    | .ok (.inr y) t => join (loopPath false) r (exit y (Spatial.restore stride base t))

theorem loop_eq {A B : Type} (step : A → MachineState → TracedRun S (Sum A B))
    (exit : B → MachineState → TracedRun S α) (stride fuel : Nat) (x : A) (st : MachineState) :
    (loop step exit stride st.phaseOffset fuel 0 x st).result =
      runStridedThetaLoop stride (fun a s => (step a s).result) (fun b s => (exit b s).result)
        fuel x st := by
  cases stride with
  | zero =>
    suffices ∀ i base, (loop step exit 0 base fuel i x st).result =
        runThetaLoop (fun a s => (step a s).result) (fun b s => (exit b s).result)
          fuel x st from this 0 st.phaseOffset
    intro i base
    induction fuel generalizing i x st with
    | zero => rfl
    | succ k ih =>
      rw [loop, runThetaLoop]
      simp only [Spatial.rebase, Spatial.restore]
      cases (step x st).result.1 with
      | trapped => rfl
      | ok v t => cases v <;> simp only [join, ih]
  | succ n =>
    suffices ∀ i base, (loop step exit (n+1) base fuel i x st).result =
        runThetaPhases (fun a s => (step a s).result) (fun b s => (exit b s).result)
          (n+1) base fuel i x st from this 0 st.phaseOffset
    intro i base
    induction fuel generalizing i x st with
    | zero => rfl
    | succ k ih =>
      rw [loop, runThetaPhases]
      simp only [Spatial.rebase, Spatial.restore]
      cases (step x {st with phaseOffset := base + i * (n+1)}).result.1 with
      | trapped => rfl
      | ok v t => cases v <;> simp only [join, ih]

end TracedRun

/-- Record branch decisions and commitment inputs during evaluation.
The machine result is compared with the standard evaluator in `evalTraced_eq`. -/
@[expose] def evalTraced {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel}
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) :
    Term Sig Φ Δ pIn pOut ty sec → TracedRun Sig ty.denote
  | .ret _ e =>
    TracedRun.stop (.ok (evalExpr φ δ e) st)
  | .letNeed (a := a) (secA := secA) g _ sp rhs body =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let v := evalExpr φ δ₁ rhs
    evalTraced φ (.cons (mkEntryVal (ty := a) (sec := secA) g v) δ₂) st body
  | .letPhi (a := a) sp rhs body =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    TracedRun.bindRun (evalTraced φ δ₁ st rhs) fun v stMid =>
      evalTraced (PhiEnv.cons (ty := a) (sec := .pub) v φ) δ₂ stMid body
  | .letPair (a₁ := a₁) (a₂ := a₂) (secP := secP) g₁ g₂ _ _ sp scrut body =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let (v₁, v₂) := evalExpr φ δ₁ scrut
    evalTraced φ (.cons (mkEntryVal (ty := a₁) (sec := secP) g₁ v₁)
      (.cons (mkEntryVal (ty := a₂) (sec := secP) g₂ v₂) δ₂)) st body
  | .shiftCommit (a := a) (secA := secA) holder tagWord g _ sp rhs body =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let v := evalExpr φ δ₁ rhs
    let cell : CommittedCell a.denote := { val := v, phase := pIn + st.phaseOffset }
    let ev : CommitEvent Sig := ⟨a, v, secA == .pub && holder == .localProver,
      st.padTape st.blindNonce, tagWord, pIn + st.phaseOffset, holder, st.blindCommit⟩
    let absorbed := ev.absorbed
    let st' :=
      if secA == .pub && holder == .localProver then
        { st with transcript := st.transcript ++ absorbed }
      else
        { st with transcript := st.transcript ++ absorbed, blindNonce := st.blindNonce + 1 }
    TracedRun.commit ev
      (evalTraced φ (.cons (mkEntryVal (ty := .downPos a) (sec := secA) g cell) δ₂) st' body)
  | .squeezeChallenge r _ _ body =>
    let k := Sig.challengeWords r
    let ws := squeezeWords st.sponge st.transcript st.squeezeCursor k
    let ch : (Ty.alg r).denote := Sig.decodeChallengeWords r ws
    let marker := squeezeDomainMarker st.squeezeCursor
    let st' :=
      { st with
        transcript    := st.transcript ++ (marker :: ws)
        squeezeCursor := st.squeezeCursor + k }
    TracedRun.pre {StepObs.empty with transcriptCount := 1 + ws.length}
      (evalTraced (PhiEnv.cons (ty := .alg r) (sec := .pub) ch φ) δ st' body)
  | .readReg regId g _ body =>
    let v : (Ty.word 64).denote := st.regs regId
    evalTraced φ (.cons (mkEntryVal (ty := .word 64) (sec := .pub) g v) δ) st body
  | .readPc g _ body =>
    let p : (Ty.addr (Sig := Sig)).denote := st.pc
    evalTraced φ (.cons (mkEntryVal (ty := .addr) (sec := .pub) g p) δ) st body
  | .memLoad space width g _ sp addr body =>
    if st.meter == 0 then
      TracedRun.stop (.trapped .outOfMeter st)
    else
      let (δ₁, δ₂) := splitDeltaEnv sp δ
      let a := evalExpr φ δ₁ addr
      let loaded : (Ty.word 64).denote := width.maskWord64 (st.mem space a)
      let st' := { st with meter := st.meter - 1 }
      let ev : MemAccess := { space := space, addr := a, byteCount := width.byteCount, isWrite := false }
      TracedRun.pre { StepObs.empty with memAccesses := [ev] } (evalTraced φ (.cons (mkEntryVal (ty := .word 64) (sec := .pub) g loaded) δ₂) st' body)
  | .memStore space width spAV spRest addr val body =>
    if st.meter == 0 then
      TracedRun.stop (.trapped .outOfMeter st)
    else
      let (δAV, δ₃) := splitDeltaEnv spRest δ
      let (δ₁, δ₂) := splitDeltaEnv spAV δAV
      let a := evalExpr φ δ₁ addr
      let wVal := width.maskWord64 (evalExpr φ δ₂ val)
      let mem' : Nat → BitVec 64 → BitVec 64 :=
        fun spc adr => if spc == space && decide (adr.toNat = BitVec.toNat a) then wVal else st.mem spc adr
      let st' := { st with mem := mem', meter := st.meter - 1 }
      let ev : MemAccess := { space := space, addr := a, byteCount := width.byteCount, isWrite := true }
      TracedRun.pre { StepObs.empty with memAccesses := [ev] } (evalTraced φ δ₃ st' body)
  | .specCapCheck expectedBank requiredRights sp cap onPass =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let c := evalExpr φ δ₁ cap
    if c.bankId == expectedBank && decide (u8And c.rightsBits requiredRights = requiredRights) then
      evalTraced φ δ₂ st onPass
    else
      TracedRun.stop (.trapped .capFault st)
  | .parCommit spRP spRest regWrites nextPc _ body =>
    let (δRP, δ₃) := splitDeltaEnv spRest δ
    let (δ₁, δ₂) := splitDeltaEnv spRP δRP
    if !(listNodupNat (regWriteIds regWrites)) then
      TracedRun.stop (.trapped .duplicateWrite st)
    else
      let updates := evalRegWriteBatch φ δ₁ regWrites
      let regs' := applyRegUpdates st.regs updates
      let (pc', pcLog) :=
        match nextPc with
        | none => (st.pc, [])
        | some pcExpr =>
          let p := evalExpr φ δ₂ pcExpr
          (p, [p])
      let st' := { st with regs := regs', pc := pc' }
      TracedRun.pre { StepObs.empty with pcTrace := pcLog } (evalTraced φ δ₃ st' body)
  | .caseSum (a₁ := a₁) (a₂ := a₂) (secP := secP) g₁ g₂ _ _ sp scrut left right =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let branchObs : StepObs := { StepObs.empty with secretDepBranch := (secP == .hid) }
    TracedRun.pre branchObs (match evalExpr φ δ₁ scrut with
      | .inl v => TracedRun.arm 0 (evalTraced φ (.cons (mkEntryVal (ty := a₁) (sec := secP) g₁ v) δ₂) st left)
      | .inr v => TracedRun.arm 1 (evalTraced φ (.cons (mkEntryVal (ty := a₂) (sec := secP) g₂ v) δ₂) st right))
  | .gammaMux (secCond := secCond) sp cond thenBr elseBr =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let b : Bool := evalExpr φ δ₁ cond
    let branchObs : StepObs := { StepObs.empty with secretDepBranch := (secCond == .hid) }
    TracedRun.pre branchObs (if b then TracedRun.arm 0 (evalTraced φ δ₂ st thenBr)
      else TracedRun.arm 1 (evalTraced φ δ₂ st elseBr))
  | .thetaLoop (a := a) (b := bTy) (sec := sec) (phaseStride := stride) fuel sp init step cont =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let initVal := evalExpr φ δ₁ init
    TracedRun.loop
      (fun acc curSt =>
        evalTraced φ (.cons (mkEntryVal (ty := a) (sec := sec) .lin acc) .nil) curSt step)
      (fun doneVal sDone =>
        evalTraced φ (.cons (mkEntryVal (ty := bTy) (sec := sec) .lin doneVal) δ₂) sDone cont)
      stride st.phaseOffset fuel 0 initVal st
  | .bridgeCut (secB := secB) r₁ r₂ g₁ g₂ _ _ sp bits body =>
    let (δ₁, δ₂) := splitDeltaEnv sp δ
    let bv := evalExpr φ δ₁ bits
    let v₁ : (Ty.alg r₁).denote := embedBitVec Sig r₁ bv
    let v₂ : (Ty.alg r₂).denote := embedBitVec Sig r₂ bv
    evalTraced φ (.cons (mkEntryVal (ty := .alg r₁) (sec := secB) g₁ v₁)
      (.cons (mkEntryVal (ty := .alg r₂) (sec := secB) g₂ v₂) δ₂)) st body
  | .parkCut slotIdx gen demandTag _ expectedPlug demandWords _ posWitness =>
    let v := evalExpr φ δ posWitness
    TracedRun.stop (.ok
      { slotIdx := slotIdx, gen := gen, payload := v, demandTag := demandTag,
        expectedPlug := expectedPlug, demandWords := demandWords } st)
  | .fillCut (posA := posA) (negB := negB) g₁ g₂ _ _ sp₁ sp₂ half plug resumeBody =>
    let (δ₁, δ₂₃) := splitDeltaEnv sp₁ δ
    let (δ₂, δ₃) := splitDeltaEnv sp₂ δ₂₃
    let parked := evalExpr φ δ₁ half
    let plugged := evalExpr φ δ₂ plug
    if parked.satisfiesDemand (posA := posA) (negB := negB) plugged then
      evalTraced φ (.cons (mkEntryVal (ty := posA) (sec := sec) g₁ parked.payload)
        (.cons (mkEntryVal (ty := negB) (sec := sec) g₂ plugged) δ₃)) st resumeBody
    else
      TracedRun.stop (.trapped .cutDemandMismatch st)

set_option backward.match.sparseCases false in
/-- Discarding the extra trace preserves both projections of the standard
evaluator, on successful runs and on every kind of trap. -/
theorem evalTraced_eq (t : Term S Φ D p q a s) (φ : PhiEnv Φ) (δ : DeltaEnv D)
    (st : MachineState) : (evalTraced φ δ st t).result = evalSem φ δ st t := by
  induction t generalizing st with
  | ret | parkCut => rfl
  | letPhi sp x k ix ik =>
    simp only [evalTraced, evalSem, TracedRun.bindRun, ix]
    cases (evalSem φ (splitDeltaEnv sp δ).1 st x).1 with
    | trapped => simp only [TracedRun.abort, ix]
    | ok => simp only [TracedRun.join, ix, ik]
  | thetaLoop fuel sp x step k ih ik =>
    simp only [evalTraced, evalSem]
    refine Eq.trans (TracedRun.loop_eq _ _ _ _ _ _) ?_
    simp only [ih, ik]
  | shiftCommit _ _ _ _ _ _ _ ih =>
    simp only [evalTraced, evalSem, TracedRun.commit, CommitEvent.absorbed, ih]
  | squeezeChallenge _ _ _ _ ih =>
    simp only [evalTraced, evalSem, TracedRun.pre, ih]
  | memLoad _ _ _ _ _ _ _ ih | memStore _ _ _ _ _ _ _ ih | parCommit _ _ _ _ _ _ ih =>
    simp only [evalTraced, evalSem]
    split
    · rfl
    · simp only [TracedRun.pre, ih] <;> rfl
  | specCapCheck _ _ _ _ _ ih | fillCut _ _ _ _ _ _ _ _ _ ih =>
    simp only [evalTraced, evalSem]
    split
    · exact ih _ _ _
    · rfl
  | caseSum _ _ _ _ _ _ _ _ il ir =>
    simp only [evalTraced, evalSem, TracedRun.pre]
    split
    · rename_i h
      simp only [TracedRun.arm, h, il] <;> rfl
    · rename_i h
      simp only [TracedRun.arm, h, ir] <;> rfl
  | gammaMux _ _ _ _ il ir =>
    simp only [evalTraced, evalSem, TracedRun.pre]
    split <;> simp only [TracedRun.arm, il, ir]
  | letPair _ _ _ _ _ _ _ ih =>
    simp only [evalTraced, evalSem]
    split
    rename_i h
    simp only [h, ih]
  | letNeed _ _ _ _ _ ih | readReg _ _ _ _ ih | readPc _ _ _ ih
  | bridgeCut _ _ _ _ _ _ _ _ _ ih =>
    simp only [evalTraced, evalSem, ih]

/-- Challenges may also contribute to the transcript. -/
theorem evalTraced_commits_le (t : Term S Φ D p q a s) (φ : PhiEnv Φ) (δ : DeltaEnv D)
    (st : MachineState) :
    ((evalTraced φ δ st t).trace.commits.map (fun ev => ev.absorbed.length)).sum ≤
      (evalSem φ δ st t).2.transcriptCount := by
  rw [← evalTraced_eq]
  exact (evalTraced φ δ st t).accounted

/-- A complete execution path is unavailable after a trap, which may
bypass the continuation that would have consumed a linear input. -/
@[expose] def pathOfExec (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState)
    (t : Term S Φ D p q a s) : Option ControlPath :=
  let r := evalTraced φ δ st t
  match r.result.1 with
  | .ok .. => some r.trace.path
  | .trapped .. => none

theorem pathOfExec_complete (t : Term S Φ D p q a s) (φ : PhiEnv Φ) (δ : DeltaEnv D)
    (st : MachineState) :
    (pathOfExec φ δ st t).isSome = true ↔ ∃ v post, (evalSem φ δ st t).1 = .ok v post := by
  simp only [pathOfExec, evalTraced_eq]
  cases (evalSem φ δ st t).1 <;> simp

/-- Every exact persistent slot and every linear or exact graded slot
is consumed once along the actual complete execution. The successful
outcome fixes the value, state and observations of the recorded run. -/
theorem evalPublic?_realized_reads (t : Term S Φ D p q a .pub)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState) {v : a.denote}
    {post : MachineState} {obs : StepObs}
    (accepted : t.evalPublic? φ δ st = some (.ok v post, obs)) :
    (evalTraced φ δ st t).result = (.ok v post, obs) ∧
    ∃ path, pathOfExec φ δ st t = some path ∧
      (∀ i (e : BindEntry S), D[i]? = some e →
        (e.ty.mustBeExact = true ∨ e.grade = .lin ∨ e.grade = .linExact) →
        t.deltaPathReads i path = 1) ∧
      (∀ i u l, Φ[i]? = some (u,l) → Ty.mustBeExact u = true → t.phiPathReads i path = 1) := by
  have run := (evalTraced_eq t φ δ st).trans
    ((evalPublic?_accepts_iff t φ δ st _).mp accepted).2.2
  obtain ⟨_, _, d, f⟩ := evalPublic?_all_reads t φ δ st _ accepted
  refine ⟨run, (evalTraced φ δ st t).trace.path, ?_, fun i e h g => d i e h g _,
    fun i u l h m => f i u l h m _⟩
  simp only [pathOfExec, run]

/-- Check both input zones using the choices of this particular execution.
A trap cannot certify complete consumption. -/
@[expose] def checkRealizedReads (t : Term S Φ D p q a s)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState) : Bool :=
  match pathOfExec φ δ st t with
  | none => false
  | some path =>
    D.zipIdx.all (fun x => decide ((x.1.ty.mustBeExact = true ∨
      x.1.grade = .lin ∨ x.1.grade = .linExact) → t.deltaPathReads x.2 path = 1)) &&
    Φ.zipIdx.all (fun x => decide (x.1.1.mustBeExact = true → t.phiPathReads x.2 path = 1))

theorem evalPublic?_checkRealizedReads (t : Term S Φ D p q a .pub)
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState) {v : a.denote}
    {post : MachineState} {obs : StepObs}
    (accepted : t.evalPublic? φ δ st = some (.ok v post, obs)) :
    checkRealizedReads t φ δ st = true := by
  obtain ⟨_, path, hp, d, f⟩ := evalPublic?_realized_reads t φ δ st accepted
  simp only [checkRealizedReads, hp, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨e, i⟩ h
    exact d i e (List.mk_mem_zipIdx_iff_getElem?.mp h)
  · rintro ⟨⟨u, l⟩, i⟩ h
    exact f i u l (List.mk_mem_zipIdx_iff_getElem?.mp h)

/-- Choose between two payloads with a linear Boolean and return the
same persistent ticket. Changing the input must change the logged arm. -/
@[expose] def ticketChoice :
    Term stdAlgSig [(.coCut .unit .unit,.pub)] [⟨.bool,.lin,.pub⟩] 0 0
      (.prod (.coCut .unit .unit) .bool) .pub :=
  let arm := fun b : Bool =>
    (Term.ret (Nat.le_refl 0)
      (.pair (.cons (g₁ := .zero) (g₂ := .zero) (by decide) rfl .nil)
        (.phiVar (.here rfl) (.cons rfl .nil)) (.litBool b (.cons rfl .nil))) :
      Term stdAlgSig [(.coCut .unit .unit,.pub)] [⟨.bool,.zero,.pub⟩] 0 0
        (.prod (.coCut .unit .unit) .bool) .pub)
  .gammaMux (secCond := .pub) (.cons (g₁ := .lin) (g₂ := .zero) (by decide) rfl .nil)
    (.deltaVar (.here rfl rfl .nil)) (arm true) (arm false)

/-- The first iteration continues, the second exits. A short allowance
must leave the path incomplete. -/
@[expose] def twoTrips (fuel : Nat) : Term stdAlgSig [] [] 0 fuel .bool .pub :=
  .thetaLoop (phaseStride := 1) (a := .bool) (b := .bool) fuel .nil (.litBool true .nil)
    (.gammaMux (secCond := .pub) (.cons (g₁ := .lin) (g₂ := .zero) (by decide) rfl .nil)
      (.deltaVar (.here rfl rfl .nil))
      (.ret (by decide) (.inl (.litBool false (.cons rfl .nil))))
      (.ret (by decide) (.inr (.litBool true (.cons rfl .nil)))))
    (.ret (by simp) (.deltaVar (.here rfl rfl .nil)))

@[expose] def exactPathCheck : Bool :=
  let st : MachineState :=
    { pc := 0, regs := fun _ => 0, mem := fun _ _ => 0,
      transcript := [], squeezeCursor := 0, meter := 1, phaseOffset := 7 }
  let ticket : PendingCutVal Unit Unit := ⟨12, 5, (), 9, none, none, none⟩
  let φ : PhiEnv (Sig := stdAlgSig) [(.coCut .unit .unit,.pub)] :=
    .cons (ty := .coCut .unit .unit) ticket .nil
  let test := fun b : Bool =>
    let δ : DeltaEnv (Sig := stdAlgSig) [⟨.bool,.lin,.pub⟩] := .cons b .nil
    match ticketChoice.evalPublic? φ δ st, pathOfExec φ δ st ticketChoice with
    | some (.ok (t, x) _, _), some path =>
      t.gen == ticket.gen && b == x && path [] == (if b then 0 else 1) &&
      checkRealizedReads ticketChoice φ δ st
    | _, _ => false
  test true && test false && !(checkRealizedReads (twoTrips 1) .nil .nil st) &&
    match (twoTrips 4).evalPublic? .nil .nil st, pathOfExec .nil .nil st (twoTrips 4) with
    | some (.ok b post, _), some path =>
      b && post.phaseOffset == 7 && path [] == 2 && path [1] == 0 && path [2] == 1
    | _, _ => false

theorem exactPathCheck_passes : exactPathCheck = true := by decide +kernel

end Aurora.Core.Syntax
end
