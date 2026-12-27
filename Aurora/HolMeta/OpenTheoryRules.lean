module
import Std.Data.HashMap.Basic

/-!
The monomorphic OpenTheory kernel. Terms have named, typed variables. Constant definitions
carry their closed right-hand sides as provenance, so the same textual name cannot identify
two inequivalent definitions. The checker rejects substitutions that need alpha-renaming.
-/

public section
namespace Aurora.HolMeta

set_option backward.match.sparseCases false

-- Include generated recursive DecidableEq auxiliaries in the public interface,
-- so closed kernel reductions across module boundaries can inspect syntax.
@[expose] section

abbrev NameId := List UInt8

inductive HolType where
  | bool
  | ind
  | arr (a b : HolType)
  deriving DecidableEq

def HolType.cod : HolType → HolType
  | .arr _ b => b
  | _ => .bool

inductive Term where
  | var (n : NameId) (t : HolType)
  | const (n : NameId) (t : HolType)
  | equal (t : HolType)
  | app (f x : Term)
  | abs (n : NameId) (t : HolType) (body : Term)
  | defined (n : NameId) (body : Term)
  deriving DecidableEq

def Term.ty : Term → HolType
  | .var _ t | .const _ t => t
  | .equal t => .arr t (.arr t .bool)
  | .app f _ => f.ty.cod
  | .abs _ t b => .arr t b.ty
  | .defined _ b => b.ty

structure Sequent where
  hyps : List Term
  concl : Term
  deriving DecidableEq

end

inductive Cmd where
  | refl (x : Term)
  | trans
  | appThm
  | absThm (n : NameId) (t : HolType)
  | betaConv (x : Term)
  | assume (x : Term)
  | eqMp
  | deductAntisym
  | subst (pairs : List ((NameId × HolType) × Term))
  | defineConst (n : NameId) (x : Term)
  | axiomOf (q : Sequent)
  | thm (q : Sequent)
  | keep (slot : Nat)
  | load (slot : Nat)

abbrev Key := NameId × HolType

@[expose] def Term.closedUnder (Γ : List Key) : Term → Bool
  | .var n t => Γ.any (fun k => decide (k = (n,t)))
  | .app f x => f.closedUnder Γ && x.closedUnder Γ
  | .abs n t b => b.closedUnder ((n, t) :: Γ)
  | .defined _ b => b.closedUnder []
  | _ => true

@[expose] def Term.wf : Term → Bool
  | .app f x => f.wf && x.wf && decide (f.ty = .arr x.ty f.ty.cod)
  | .abs _ _ b => b.wf
  | .defined _ b => b.wf && b.closedUnder []
  | _ => true

/- Store free variables rather than a closedness bit for the current context.
Thus the same subterm can be reused under different binders. A well-formed
definition is closed independently of all enclosing binders. -/
private def needs : Term → List Key
  | .var n a => [(n,a)]
  | .app f x => (needs f ++ needs x).eraseDups
  | .abs n a b => (needs b).filter (fun v => decide (v ≠ (n,a)))
  | _ => []

private theorem needs_spec (t : Term) (h : t.wf = true) (Γ : List Key) :
    t.closedUnder Γ = true ↔ ∀ v ∈ needs t, v ∈ Γ := by
  induction t generalizing Γ with
  | var => simp [Term.closedUnder, needs, List.any_eq_true]
  | const | equal => simp [Term.closedUnder, needs]
  | defined =>
    simp only [Term.wf, Bool.and_eq_true] at h
    simp [Term.closedUnder, needs, h.2]
  | app f x ihf ihx =>
    simp only [Term.wf, Bool.and_eq_true] at h
    simp only [Term.closedUnder, Bool.and_eq_true, ihf h.1.1, ihx h.1.2,
      needs, List.mem_eraseDups, List.mem_append, or_imp, forall_and]
  | abs n a b ih =>
    simp only [Term.closedUnder, ih h, needs, List.mem_filter, decide_eq_true_eq, List.mem_cons]
    constructor
    · intro all v hv
      exact (all v hv.1).resolve_left hv.2
    · intro all v hv
      by_cases e : v = (n,a)
      · exact .inl e
      · exact .inr (all v ⟨hv, e⟩)

private theorem definition_wf (n : NameId) (b : Term) :
    (b.wf && (needs b).isEmpty) = (Term.defined n b).wf := by
  cases h : b.wf with
  | false => simp [Term.wf, h]
  | true =>
    apply Bool.eq_iff_iff.mpr
    simp only [Term.wf, h, Bool.true_and, needs_spec b h]
    cases needs b with
    | nil => simp
    | cons v vs =>
      exact ⟨fun h => (by cases h), fun all => by cases all v List.mem_cons_self⟩

private abbrev Summary (t : Term) :=
  {s : HolType × Bool × List Key // s = (t.ty, t.wf, needs t)}

private abbrev Summaries := Std.HashMap USize ((t : Term) × Summary t)

private def visitTerm {R : Type} [Subsingleton R] (t : Term)
    (cache : Summaries) (k : Summaries → Summary t → R) : R :=
  withPtrAddr t (fun addr =>
    let hit : Option (Summary t) := do
      let ⟨u, s⟩ ← cache[addr]?
      if h : withPtrEq u t (fun _ => decide (u = t)) (fun e => decide_eq_true e) = true then
        return ⟨s.val, by rw [s.property, of_decide_eq_true h]⟩
      none
    match hit with
    | some s => k cache s
    | none =>
      let save := fun (m : Summaries) (s : Summary t) => k (m.insert addr ⟨t, s⟩) s
      match t, save with
      | .var n a, put => put cache ⟨(a, true, [(n,a)]), rfl⟩
      | .const _ a, put => put cache ⟨(a, true, []), rfl⟩
      | .equal a, put => put cache ⟨(.arr a (.arr a .bool), true, []), rfl⟩
      | .app f x, put =>
        visitTerm f cache fun m l =>
          visitTerm x m fun m' r =>
            put m' ⟨(l.val.1.cod, l.val.2.1 && r.val.2.1 &&
              decide (l.val.1 = .arr r.val.1 l.val.1.cod), (l.val.2.2 ++ r.val.2.2).eraseDups),
              by rw [l.property, r.property]; rfl⟩
      | .abs n a b, put =>
        visitTerm b cache fun m s =>
          put m ⟨(.arr a s.val.1, s.val.2.1,
            s.val.2.2.filter fun v => decide (v ≠ (n,a))), by rw [s.property]; rfl⟩
      | .defined n b, put =>
        visitTerm b cache fun m s =>
          put m ⟨(s.val.1, s.val.2.1 && s.val.2.2.isEmpty, []), by
            rw [s.property]; dsimp only; rw [definition_wf n]; rfl⟩)
    (fun _ _ => Subsingleton.elim _ _)
termination_by structural t

private def summarize (t : Term) : Summary t :=
  letI : Subsingleton (Summary t) :=
    ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩
  visitTerm t ∅ fun _ s => s

/-- The address only selects a candidate. Reuse requires structural equality. -/
def Term.wfFast (t : Term) : Bool :=
  match t with
  | .var .. | .const .. | .equal .. => true
  | _ => (summarize t).val.2.1

@[csimp] theorem Term.wf_csimp : @Term.wf = @Term.wfFast := by
  funext t
  have h : (summarize t).val.2.1 = t.wf := by rw [(summarize t).property]
  cases t <;> first | rfl | exact h.symm

@[expose] def Term.formula (x : Term) : Bool := x.wf && decide (x.ty = .bool)
@[expose] def Sequent.wf (q : Sequent) : Bool := q.concl.formula && q.hyps.all Term.formula

@[expose] def equation (x y : Term) : Term := .app (.app (.equal x.ty) x) y

@[expose] def Term.fresh (v : Key) : Term → Bool
  | .var n t => decide ((n,t) ≠ v)
  | .app f x => f.fresh v && x.fresh v
  | .abs n t b => decide ((n,t) = v) || b.fresh v
  | .defined _ b => b.fresh v
  | _ => true

@[expose] def Term.safe (v : Key) (u : Term) : Term → Bool
  | .app f x => safe v u f && safe v u x
  | .abs n t b => decide ((n,t) = v) || (u.fresh (n,t) && safe v u b)
  | .defined _ b => safe v u b
  | _ => true

@[expose] def Term.replace (v : Key) (u : Term) : Term → Term
  | .var n t => if (n,t) = v then u else .var n t
  | .app f x => .app (replace v u f) (replace v u x)
  | .abs n t b => .abs n t (if (n,t) = v then b else replace v u b)
  | .defined n b => .defined n (replace v u b)
  | t => t

/-! Standard semantics. Functions range over the entire function space. Equality
is Lean equality at every type, including predicates and higher-order functions. -/
@[expose] def HolType.den (I : Type) : HolType → Type
  | .bool => Prop
  | .ind => I
  | .arr a b => a.den I → b.den I

structure HolModel where
  individuals : Type
  point : individuals
  constants : (v : Key) → v.2.den individuals

namespace HolModel

abbrev Val (M : HolModel) := Sigma (HolType.den M.individuals)
abbrev Env (M : HolModel) := Key → M.Val
variable (M : HolModel)

@[expose] def defaultAt : (t : HolType) → t.den M.individuals
  | .bool => True
  | .ind => M.point
  | .arr _ b => fun _ => defaultAt b

@[expose] def read (t : HolType) (x : M.Val) : t.den M.individuals :=
  if h : x.1 = t then h ▸ x.2 else M.defaultAt t

@[simp] theorem read_same (t : HolType) (a : t.den M.individuals) :
    M.read t ⟨t,a⟩ = a := by simp [read]

theorem pack_read {t : HolType} {x : M.Val} (h : x.1 = t) :
    (⟨t,M.read t x⟩ : M.Val) = x := by
  subst t
  cases x
  simp

@[expose] def put (ρ : M.Env) (v : Key) (x : M.Val) : M.Env :=
  fun k => if k = v then x else ρ k

theorem put_shadow (ρ : M.Env) (v : Key) (x y : M.Val) :
    M.put (M.put ρ v x) v y = M.put ρ v y := by
  funext k
  by_cases e : k = v <;> simp [put, e]

theorem put_swap (ρ : M.Env) {v w : Key} (x y : M.Val) (h : w ≠ v) :
    M.put (M.put ρ v x) w y = M.put (M.put ρ w y) v x := by
  funext k
  by_cases hk : k = w
  · simp [put, hk, h]
  · simp [put, hk]

@[expose] def applyVal (f x : M.Val) : M.Val :=
  ⟨f.1.cod, (M.read (.arr x.1 f.1.cod) f) x.2⟩

@[expose] def eval (ρ : M.Env) : Term → M.Val
  | .var n t => ⟨t, M.read t (ρ (n,t))⟩
  | .const n t => ⟨t, M.constants (n,t)⟩
  | .equal t => ⟨.arr t (.arr t .bool), fun a b => a = b⟩
  | .app f x => M.applyVal (eval ρ f) (eval ρ x)
  | .abs n t b => ⟨.arr t b.ty, fun a => M.read b.ty (eval (M.put ρ (n,t) ⟨t,a⟩) b)⟩
  | .defined _ b => eval ρ b

theorem eval_ty (ρ : M.Env) (x : Term) : (M.eval ρ x).1 = x.ty := by
  induction x <;> simp_all only [eval, Term.ty, applyVal]

@[expose] def Holds (ρ : M.Env) (x : Term) : Prop := M.read .bool (M.eval ρ x)

theorem holds_eq (ρ : M.Env) (x y : Term) (h : x.ty = y.ty) :
    M.Holds ρ (equation x y) ↔ M.eval ρ x = M.eval ρ y := by
  have hx := M.eval_ty ρ x
  have hy := (M.eval_ty ρ y).trans h.symm
  unfold Holds equation
  rw [eval, eval, eval]
  generalize M.eval ρ x = a at hx ⊢
  generalize M.eval ρ y = b at hy ⊢
  cases a with | mk t a =>
    cases b with | mk u b =>
      change t = x.ty at hx
      change u = x.ty at hy
      subst t u
      simp [applyVal, HolType.cod, read]

theorem eval_fresh (ρ : M.Env) (v : Key) (x : M.Val) (t : Term) (h : t.fresh v = true) :
    M.eval (M.put ρ v x) t = M.eval ρ t := by
  induction t generalizing ρ with
  | var n t =>
    simp [Term.fresh] at h
    simp [eval, put, h]
  | const | equal => rfl
  | app f a ihf iha =>
    simp only [Term.fresh, Bool.and_eq_true] at h
    rw [eval, eval, ihf ρ h.1, iha ρ h.2]
  | abs n t b ih =>
    rw [eval, eval]
    apply congrArg (fun f => (⟨.arr t b.ty, f⟩ : M.Val))
    funext a
    by_cases e : (n,t) = v
    · subst v
      rw [put_shadow]
    · simp [Term.fresh, e] at h
      rw [put_swap _ _ _ _ e, ih _ h]
  | defined n b ih => exact ih ρ h

theorem ty_replace (v : Key) (u : Term) (hu : u.ty = v.2) (t : Term) :
    (Term.replace v u t).ty = t.ty := by
  induction t with
  | var n t =>
    rw [Term.replace]
    split
    · subst v
      exact hu
    · rfl
  | app f a ihf _ => simp only [Term.replace, Term.ty, ihf]
  | abs n t b ih =>
    simp only [Term.replace, Term.ty]
    split <;> simp only [ih]
  | defined n b ih => exact ih
  | const | equal => rfl

theorem eval_replace (ρ : M.Env) (v : Key) (u : Term) (hu : u.ty = v.2)
    (t : Term) (h : Term.safe v u t = true) :
    M.eval ρ (Term.replace v u t) = M.eval (M.put ρ v (M.eval ρ u)) t := by
  induction t generalizing ρ with
  | var n t =>
    by_cases e : (n,t) = v
    · subst v
      simp only [Term.replace, ↓reduceIte, eval, put]
      exact (M.pack_read ((M.eval_ty ρ u).trans hu)).symm
    · simp [Term.replace, eval, put, e]
  | const | equal => rfl
  | app f a ihf iha =>
    simp only [Term.safe, Bool.and_eq_true] at h
    rw [Term.replace, eval, eval, ihf ρ h.1, iha ρ h.2]
  | abs n t b ih =>
    by_cases e : (n,t) = v
    · subst v
      simp only [Term.replace, ↓reduceIte, eval, put_shadow]
    · simp [Term.safe, e] at h
      rw [Term.replace, ite_eq_right e, eval, eval, ty_replace v u hu b]
      apply congrArg (fun f => (⟨.arr t b.ty, f⟩ : M.Val))
      funext a
      rw [ih _ h.2, eval_fresh _ _ _ _ _ h.1, put_swap _ _ _ _ e]
  | defined n b ih => exact ih ρ h

end HolModel

@[expose] def Valid (M : HolModel) (q : Sequent) : Prop :=
  ∀ ρ, (∀ p ∈ q.hyps, M.Holds ρ p) → M.Holds ρ q.concl

@[expose] def Entails (imports : List Sequent) (q : Sequent) : Prop :=
  ∀ M : HolModel, (∀ p ∈ imports, Valid M p) → Valid M q

structure Checked (imports : List Sequent) where
  stmt : Sequent
  sound : Entails imports stmt

namespace HolModel

theorem eval_beta (M : HolModel) (ρ : M.Env) (v : Key) (b x : Term)
    (hx : x.ty = v.2) (hs : Term.safe v x b = true) :
    M.eval ρ (.app (.abs v.1 v.2 b) x) = M.eval ρ (Term.replace v x b) := by
  rw [M.eval_replace ρ v x hx b hs, eval, eval]
  have ht := (M.eval_ty ρ x).trans hx
  generalize he : M.eval ρ x = a at ht ⊢
  cases a with
  | mk t y =>
    change t = v.2 at ht
    subst t
    simp only [applyVal, HolType.cod]
    erw [M.read_same (.arr v.2 b.ty)]
    exact M.pack_read (M.eval_ty (M.put ρ v ⟨v.2,y⟩) b)

theorem eval_abs (M : HolModel) (ρ : M.Env) (n : NameId) (t : HolType) (b c : Term)
    (h : b.ty = c.ty) (he : ∀ a, M.eval (M.put ρ (n,t) ⟨t,a⟩) b =
      M.eval (M.put ρ (n,t) ⟨t,a⟩) c) :
    M.eval ρ (.abs n t b) = M.eval ρ (.abs n t c) := by
  rw [eval, eval, h]
  apply congrArg (fun f => (⟨.arr t c.ty, f⟩ : M.Val))
  funext a
  rw [he]

end HolModel

variable {I : List Sequent}

structure EquationProof (I : List Sequent) where
  hyps : List Term
  lhs : Term
  rhs : Term
  same : lhs.ty = rhs.ty
  sem : ∀ M : HolModel, (∀ q ∈ I, Valid M q) → ∀ ρ,
    (∀ p ∈ hyps, M.Holds ρ p) → M.eval ρ lhs = M.eval ρ rhs

@[expose] def EquationProof.checked (a : EquationProof I) : Checked I :=
  ⟨⟨a.hyps, equation a.lhs a.rhs⟩, fun M hi ρ hs =>
    (M.holds_eq ρ a.lhs a.rhs a.same).mpr (a.sem M hi ρ hs)⟩

@[expose] def Checked.asEq (a : Checked I) : Option (EquationProof I) :=
  match h : a.stmt.concl with
  | .app (.app (.equal t) x) y =>
    if hx : t = x.ty then
      if hy : x.ty = y.ty then
        some ⟨a.stmt.hyps,x,y,hy,by
          intro M hi ρ hs
          have e := a.sound M hi ρ hs
          rw [h, hx] at e
          exact (M.holds_eq ρ x y hy).mp e⟩
      else none
    else none
  | _ => none

theorem splitHyps {P : Term → Prop} {l r : List Term}
    (h : ∀ x ∈ l ++ r, P x) : (∀ x ∈ l, P x) ∧ (∀ x ∈ r, P x) :=
  ⟨fun x e => h x (List.mem_append_left r e), fun x e => h x (List.mem_append_right l e)⟩

@[expose] def transRule (a b : EquationProof I) : Option (Checked I) :=
  if h : a.rhs = b.lhs then
    some (EquationProof.checked ⟨a.hyps ++ b.hyps, a.lhs, b.rhs,
      a.same.trans ((congrArg Term.ty h).trans b.same), by
        intro M hi ρ hs
        obtain ⟨ha,hb⟩ := splitHyps hs
        rw [a.sem M hi ρ ha, h, b.sem M hi ρ hb]⟩)
  else none

@[expose] def appRule (a b : EquationProof I) : Option (Checked I) :=
  if a.lhs.ty = .arr b.lhs.ty a.lhs.ty.cod then
    some (EquationProof.checked ⟨a.hyps ++ b.hyps, .app a.lhs b.lhs, .app a.rhs b.rhs,
      congrArg HolType.cod a.same, by
        intro M hi ρ hs
        obtain ⟨ha,hb⟩ := splitHyps hs
        rw [HolModel.eval, HolModel.eval, a.sem M hi ρ ha, b.sem M hi ρ hb]⟩)
  else none

@[expose] def absRule (v : Key) (a : EquationProof I) : Option (Checked I) :=
  if h : a.hyps.all (Term.fresh v) = true then
    some (EquationProof.checked ⟨a.hyps, .abs v.1 v.2 a.lhs, .abs v.1 v.2 a.rhs,
      congrArg (HolType.arr v.2) a.same, by
        intro M hi ρ hs
        apply M.eval_abs ρ v.1 v.2 _ _ a.same
        intro x
        apply a.sem M hi
        intro p hp
        unfold HolModel.Holds
        rw [M.eval_fresh ρ v _ p (List.all_eq_true.mp h p hp)]
        exact hs p hp⟩)
  else none

@[expose] def betaRule (v : Key) (b x : Term) : Option (Checked I) :=
  if hx : x.ty = v.2 then
    if hs : Term.safe v x b = true then
      some (EquationProof.checked ⟨[], .app (.abs v.1 v.2 b) x, Term.replace v x b,
        (HolModel.ty_replace v x hx b).symm, fun M _ ρ _ => M.eval_beta ρ v b x hx hs⟩)
    else none
  else none

@[expose] def eqMpRule (a : EquationProof I) (b : Checked I) : Option (Checked I) :=
  if a.lhs.ty = .bool then
    if h : b.stmt.concl = a.lhs then
      some ⟨⟨a.hyps ++ b.stmt.hyps, a.rhs⟩, by
        intro M hi ρ hs
        obtain ⟨ha,hb⟩ := splitHyps hs
        change M.Holds ρ a.rhs
        unfold HolModel.Holds
        rw [← a.sem M hi ρ ha, ← h]
        exact b.sound M hi ρ hb⟩
    else none
  else none

@[expose] def discharge (hs : List Term) (q : Term) : List Term :=
  hs.filter (fun p => decide (p ≠ q))

theorem restore {P : Term → Prop} {hs : List Term} {q : Term}
    (h : ∀ p ∈ discharge hs q, P p) (hq : P q) : ∀ p ∈ hs, P p := by
  intro p hp
  if e : p = q then exact e.symm ▸ hq
  else exact h p (List.mem_filter.mpr ⟨hp, decide_eq_true e⟩)

theorem HolModel.bool_ext (M : HolModel) (ρ : M.Env) (x y : Term)
    (hx : x.ty = .bool) (hy : y.ty = .bool) (h : M.Holds ρ x ↔ M.Holds ρ y) :
    M.eval ρ x = M.eval ρ y := by
  exact (M.pack_read ((M.eval_ty ρ x).trans hx)).symm.trans
    ((congrArg (fun p : Prop => (⟨.bool, p⟩ : M.Val)) (propext h)).trans
    (M.pack_read ((M.eval_ty ρ y).trans hy)))

@[expose] def deductRule (a b : Checked I) : Option (Checked I) :=
  if ha : a.stmt.concl.ty = .bool then
    if hb : b.stmt.concl.ty = .bool then
      some (EquationProof.checked ⟨discharge a.stmt.hyps b.stmt.concl ++
        discharge b.stmt.hyps a.stmt.concl, a.stmt.concl, b.stmt.concl, ha.trans hb.symm, by
          intro M hi ρ hs
          obtain ⟨hl,hr⟩ := splitHyps hs
          exact M.bool_ext ρ _ _ ha hb
            ⟨fun p => b.sound M hi ρ (restore hr p), fun p => a.sound M hi ρ (restore hl p)⟩⟩)
    else none
  else none

@[expose] def substRule (a : Checked I) (v : Key) (u : Term) : Option (Checked I) :=
  if hu : u.ty = v.2 then
    if hs : (a.stmt.concl :: a.stmt.hyps).all (Term.safe v u) = true then
      some ⟨⟨a.stmt.hyps.map (Term.replace v u), Term.replace v u a.stmt.concl⟩, by
        intro M hi ρ h
        have H := List.all_eq_true.mp hs
        change M.Holds ρ (Term.replace v u a.stmt.concl)
        unfold HolModel.Holds
        rw [M.eval_replace ρ v u hu _ (H _ List.mem_cons_self)]
        apply a.sound M hi
        intro p hp
        unfold HolModel.Holds
        rw [← M.eval_replace ρ v u hu _ (H p (List.mem_cons_of_mem _ hp))]
        exact h _ (List.mem_map_of_mem hp)⟩
    else none
  else none

/-- Simultaneous monomorphic instantiation. Rename the domain into a disjoint
namespace first, so even swaps are simultaneous. NUL cannot appear in an
article name. The freshness guards also protect callers supplying raw commands
or imported theorem objects directly. Each pass reuses semantic substitution. -/
@[expose] def substMany (a : Checked I) (pairs : List (Key × Term)) :
    Option (Checked I) := do
  let keys := pairs.map Prod.fst
  let unique := @List.eraseDups Key ⟨fun a b => decide (a = b)⟩ keys
  guard (unique.length = keys.length)
  let renamed ← pairs.foldlM (fun acc pair => do
    let (v,u) := pair
    guard (u.wf && decide (u.ty = v.2))
    let w : Key := (0 :: v.1, v.2)
    guard ((a.stmt.concl :: a.stmt.hyps).all (Term.fresh w))
    guard (pairs.all (fun p => decide (p.1 ≠ w) && p.2.fresh w))
    substRule acc v (.var w.1 w.2)) a
  pairs.foldlM (fun acc pair =>
    substRule acc (0 :: pair.1.1, pair.1.2) pair.2) renamed

end Aurora.HolMeta
end
