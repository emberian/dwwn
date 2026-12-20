module
public import Aurora.Surface.CamLower
public import Aurora.Surface.CamPlan

/-! # Direct execution of the pure public word fragment

The fragment is a predicate on intrinsic expressions and terms. It permits
arbitrary binary word DAGs, register reads, shared pure expressions and
persistent bindings. In particular, its rules do not assume anything about
checker success, plans or runtime values. The proof tracks both variable
namespaces through weakening, demand splits and mixed binders.
-/

public section
namespace Aurora.Surface.Core

open Aurora.Core Aurora.Core.Syntax Aurora.Core.ABT Aurora.Core.ArenaDecoder

inductive CamWordExpr : {Φ : ArenaPhi} → {D : List (BindEntry stdAlgSig)} →
    Expr stdAlgSig Φ D (.word 64) .pub → Prop where
  | lit {Φ D} (v : BitVec 64) (u : UnusedCtx D) :
      CamWordExpr (Φ := Φ) (.litWord v u)
  | phi {Φ D} (v : ArenaVar Φ) (u : UnusedCtx D) : CamWordExpr (.phiVar v u)
  | delta {Φ D} (v : DeltaVar D (.word 64) .pub) : CamWordExpr (Φ := Φ) (.deltaVar v)
  | weaken {Φ D} {e : Expr stdAlgSig Φ D (.word 64) .pub} :
      CamWordExpr e → CamWordExpr (.weakenSec rfl e)
  | binary {Φ L R D} (op : BvBinOp) (sp : SplitCtx L R D)
      {x : Expr stdAlgSig Φ L (.word 64) .pub} {y : Expr stdAlgSig Φ R (.word 64) .pub} :
      CamWordExpr x → CamWordExpr y → CamWordExpr (.bvBin op sp x y)

inductive CamWordTerm : {Φ : ArenaPhi} → {D : List (BindEntry stdAlgSig)} → {i j : Nat} →
    Term stdAlgSig Φ D i j (.word 64) .pub → Prop where
  | ret {Φ D i j} (le : i ≤ j) {x : Expr stdAlgSig Φ D (.word 64) .pub} :
      CamWordExpr x → CamWordTerm (.ret le x)
  | need {Φ L R D i j g hg} (sp : SplitCtx L R D)
      {x : Expr stdAlgSig Φ L (.word 64) .pub}
      {k : Term stdAlgSig Φ (⟨.word 64,g,.pub⟩ :: R) i j (.word 64) .pub} :
      CamWordExpr x → CamWordTerm k → CamWordTerm (.letNeed g hg sp x k)
  | persist {Φ L R D i j m} (sp : SplitCtx L R D)
      {x : Term stdAlgSig Φ L i m (.word 64) .pub}
      {k : Term stdAlgSig ((.word 64,.pub) :: Φ) R m j (.word 64) .pub} :
      CamWordTerm x → CamWordTerm k → CamWordTerm (.letPhi sp x k)
  | reg {Φ D i j g hg} (r : Nat)
      {k : Term stdAlgSig Φ (⟨.word 64,g,.pub⟩ :: D) i j (.word 64) .pub} :
      CamWordTerm k → CamWordTerm (.readReg r g hg k)

/-- A closed arithmetic expression and its return are both in the executable fragment. -/
theorem camWord_add :
    let x : Expr stdAlgSig [] [] (.word 64) .pub :=
      .bvBin .add .nil (.litWord 40#64 .nil) (.litWord 2#64 .nil)
    CamWordExpr x ∧ CamWordTerm (.ret (Nat.le_refl 0) x) := by
  intro x
  have ok : CamWordExpr x := .binary _ _ (.lit _ _) (.lit _ _)
  exact ⟨ok,.ret _ ok⟩

namespace CamPlan

private abbrev Words := Nat → BitVec 64

private def pushWord (w : BitVec 64) (σ : Words) : Words
  | 0 => w
  | i+1 => σ i

private def PhiFits {Φ : ArenaPhi} (n : Nat) (σ : Words) (φ : PhiEnv Φ) (f : Nat → Nat) : Prop :=
  ∀ v : ArenaVar Φ, f (phiIdx v) < n ∧ lookupPhi φ v = σ (f (phiIdx v))

/-- A demand split physically erases the value on an unused side. Only
nonzero entries need to agree with the untyped de Bruijn environment. -/
private def DeltaFits (n : Nat) (σ : Words) :
    {D : List (BindEntry stdAlgSig)} → DeltaEnv D → (Nat → Nat) → Prop
  | _, .nil, _ => True
  | _, .cons (e := e) v rest, f =>
    (f 0 < n ∧ ((e.grade == .zero) = false → HEq v (σ (f 0)))) ∧
      DeltaFits n σ rest (fun i => f (i+1))

variable {n : Nat} {σ : Nat → BitVec 64} {Φ : ArenaPhi} {D L R : List (BindEntry stdAlgSig)}
  {φ : PhiEnv Φ} {δ : DeltaEnv D} {f d : Nat → Nat}

/-- At the root both renamings have empty domains and no backing slots. -/
private theorem closedEnv :
    PhiFits 0 (fun _ => 0) .nil id ∧ DeltaFits 0 (fun _ => 0) .nil (· + 0) :=
  ⟨(fun x => by cases x), trivial⟩

private theorem PhiFits.raise (h : PhiFits n σ φ f) (w : BitVec 64) :
    PhiFits (n+1) (pushWord w σ) φ (camRaise f) :=
  fun v => ⟨Nat.succ_lt_succ (h v).1, (h v).2⟩

private theorem PhiFits.bind (h : PhiFits n σ φ f) (w : BitVec 64) :
    PhiFits (n+1) (pushWord w σ) (.cons (ty := .word 64) (sec := .pub) w φ) (camBind f) := by
  intro v
  cases v with
  | here => exact ⟨Nat.zero_lt_succ _,rfl⟩
  | there v => exact h.raise w v

private theorem DeltaFits.raise (h : DeltaFits n σ δ d) (w : BitVec 64) :
    DeltaFits (n+1) (pushWord w σ) δ (camRaise d) := by
  induction δ generalizing d with
  | nil => trivial
  | cons v δ ih =>
    rw [DeltaFits] at h
    exact ⟨⟨Nat.succ_lt_succ h.1.1, h.1.2⟩, ih h.2⟩

private theorem DeltaFits.bind (h : DeltaFits n σ δ d) (g : FIPGrade) (w : BitVec 64) :
    DeltaFits (n+1) (pushWord w σ)
      (.cons (mkEntryVal (ty := .word 64) (sec := .pub) g w) δ) (camBind d) := by
  refine ⟨⟨Nat.zero_lt_succ _, ?_⟩, h.raise w⟩
  intro live
  cases g <;> first | rfl | contradiction

private theorem DeltaFits.split (h : DeltaFits n σ δ d) (sp : SplitCtx L R D) :
    DeltaFits n σ (splitDeltaEnv sp δ).1 d ∧ DeltaFits n σ (splitDeltaEnv sp δ).2 d := by
  induction sp generalizing d with
  | nil => cases δ; exact ⟨trivial,trivial⟩
  | cons nb sub sp ih =>
    cases δ with
    | cons v env =>
      rw [DeltaFits] at h
      obtain ⟨l,r⟩ := ih (δ := env) h.2
      refine ⟨⟨⟨h.1.1, ?_⟩, l⟩, ⟨⟨h.1.1, ?_⟩,r⟩⟩
      · intro active
        dsimp only [splitEntryVal]
        rw [dite_eq_right (Bool.eq_false_iff.mp active)]
        exact (cast_heq _ _).trans (h.1.2 (split_left_nonzero active nb sub))
      · intro active
        dsimp only [splitEntryVal]
        rw [dite_eq_right (Bool.eq_false_iff.mp active)]
        exact (cast_heq _ _).trans (h.1.2 (split_right_nonzero active nb sub))

private theorem DeltaFits.lookup {a s} (h : DeltaFits n σ δ d) (v : DeltaVar D a s) :
    d (deltaIdx v) < n ∧ HEq (lookupDelta δ v) (σ (d (deltaIdx v))) := by
  induction v generalizing d with
  | here lin _ _ =>
    cases δ
    rw [DeltaFits] at h
    refine ⟨h.1.1, ?_⟩
    rw [lookupDelta]
    exact (cast_heq _ _).trans (h.1.2 (grade_ne_zero_of_sub_lin lin))
  | there _ _ ih =>
    cases δ
    rw [DeltaFits] at h
    exact ih h.2

/-- A plan reads only the prefix below its depth. -/
private def applyPlan (p : ArenaPlan) (σ : Words) (st : MachineState) : ArenaRun :=
  p.run (fun i => σ i.val) st

private theorem apply_binary {p q : ArenaPlan} {st : MachineState} {v w : BitVec 64}
    (op : BvBinOp) (l : applyPlan p σ st = (.ok v st,.empty))
    (r : applyPlan q σ st = (.ok w st,.empty)) :
    applyPlan (ArenaPlan.binary op p q) σ st = (.ok (evalBvBin op v w) st,.empty) := by
  change arenaThen (applyPlan p σ st) (fun a s =>
    arenaThen (applyPlan q σ s) (fun b t => (.ok (evalBvBin op a b) t,.empty))) = _
  rw [l, arenaThen, r]
  rfl

private theorem apply_bind {p q : ArenaPlan} {st : MachineState} {v w : BitVec 64}
    (l : applyPlan p σ st = (.ok v st,.empty))
    (r : applyPlan q (pushWord v σ) st = (.ok w st,.empty)) :
    applyPlan (ArenaPlan.letVal p q) σ st = (.ok w st,.empty) := by
  have under (a : BitVec 64) :
      ArenaPlan.under (m := p.depth) (n := q.depth) a (fun i => σ i.val) =
        fun i => pushWord a σ i.val := by
    funext i
    obtain ⟨i,hi⟩ := i
    cases i <;> rfl
  change arenaThen (applyPlan p σ st)
    (fun a s => q.run (ArenaPlan.under (m := p.depth) a (fun i => σ i.val)) s) = _
  simp only [under]
  change arenaThen (applyPlan p σ st) (fun a s => applyPlan q (pushWord a σ) s) = _
  rw [l, arenaThen, r]
  rfl

private theorem literal_eq (x : BitVec 64) : (UInt64.ofNat x.toNat).toBitVec = x := by
  exact BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt x.isLt)

private theorem expr {x : Expr stdAlgSig Φ D (.word 64) .pub}
    (hx : CamWordExpr x) (pf : PhiFits n σ φ f) (df : DeltaFits n σ δ d) (st : MachineState) :
    ∃ p : ArenaPlan, Realizes (lowerCamExpr f d x).val (.word p) ∧ p.depth ≤ n ∧
      applyPlan p σ st = (.ok (evalExpr φ δ x) st, .empty) := by
  induction hx generalizing f d with
  | lit v _ =>
    refine ⟨.literal (UInt64.ofNat v.toNat).toBitVec, literal _, Nat.zero_le _, ?_⟩
    rw [literal_eq]
    rfl
  | phi v _ =>
    refine ⟨.ref (f (phiIdx v)), ref _, (pf v).1, ?_⟩
    exact congrArg (fun w => (Aurora.Prelude.StepOutcome.ok w st, StepObs.empty)) (pf v).2.symm
  | delta v =>
    refine ⟨.ref (d (deltaIdx v)), ref _, (df.lookup v).1, ?_⟩
    exact congrArg (fun w => (Aurora.Prelude.StepOutcome.ok w st, StepObs.empty)) (eq_of_heq (df.lookup v).2).symm
  | weaken _ ih => exact ih pf df
  | binary op sp _ _ ihx ihy =>
    obtain ⟨l,r⟩ := df.split sp
    obtain ⟨p,rp,hp,xp⟩ := ihx pf l
    obtain ⟨q,rq,hq,yq⟩ := ihy pf r
    have rb := binary (CamField.prim op) rp rq
    rw [CamField.prim_roundtrip] at rb
    exact ⟨.binary op p q, rb, Nat.max_le.mpr ⟨hp,hq⟩, apply_binary op xp yq⟩

private theorem term {i j} {t : Term stdAlgSig Φ D i j (.word 64) .pub}
    (ht : CamWordTerm t) (pf : PhiFits n σ φ f) (df : DeltaFits n σ δ d) (st : MachineState) :
    ∃ p : ArenaPlan, Realizes (lowerCamTerm f d t).val (.word p) ∧ p.depth ≤ n ∧
      ∃ v : BitVec 64, evalSem φ δ st t = (.ok v st, .empty) ∧
        applyPlan p σ st = (.ok v st, .empty) := by
  induction ht generalizing n σ f d with
  | ret _ hx =>
    obtain ⟨p,rp,hp,xp⟩ := expr hx pf df st
    exact ⟨p,rp,hp,_,rfl,xp⟩
  | @need Φ L R D i j g _ sp x k hx _ ih =>
    obtain ⟨l,r⟩ := df.split sp
    obtain ⟨p,rp,hp,xp⟩ := expr hx pf l st
    let w := evalExpr φ (splitDeltaEnv sp δ).1 x
    obtain ⟨q,rq,hq,v,vq,yq⟩ := ih (pf.raise w) (r.bind g w)
    have shift : applyPlan (p.letVal (.ref 0)) σ st = (.ok w st,.empty) :=
      apply_bind xp rfl
    refine ⟨_,bind (need rp) rq, ?_,v,vq,apply_bind shift yq⟩
    change max (max p.depth (1 - 1)) (q.depth - 1) ≤ n
    omega
  | persist sp _ _ ihx ihy =>
    obtain ⟨l,r⟩ := df.split sp
    obtain ⟨p,rp,hp,w,wx,xp⟩ := ihx pf l
    obtain ⟨q,rq,hq,v,vq,yq⟩ := ihy (pf.bind w) (r.raise w)
    refine ⟨_,bind rp rq, Nat.max_le.mpr ⟨hp,by omega⟩,v,?_,apply_bind xp yq⟩
    cases split : splitDeltaEnv sp δ with
    | mk left right =>
      rw [split] at wx vq
      dsimp only at wx vq
      simp only [evalSem, split, wx, vq]
      rfl
  | @reg Φ D i j g _ r _ _ ih =>
    obtain ⟨q,rq,hq,v,vq,yq⟩ := ih (pf.raise (st.regs r)) (df.bind g (st.regs r))
    exact ⟨_,bind (reg r) rq, Nat.max_le.mpr ⟨Nat.zero_le _,by omega⟩,v,vq,apply_bind rfl yq⟩

end CamPlan

open CamPlan in
/-- On the word fragment every successful allocation from the empty arena
passes the checker. Both the word and the full observable run match the source. -/
theorem internTermToCam_eval {i j} {t : Term stdAlgSig [] [] i j (.word 64) .pub}
    {B : HomoiconicArena} {h : CamHandle} (ht : CamWordTerm t)
    (ins : internTermToCam .empty t = some (B,h)) (st : MachineState) :
    (∃ xs, checkHomoiconicArena B = some xs) ∧
    evalArenaState st B h = some (evalSem .nil .nil st t) ∧
    ∃ v, evalHomoiconicArena st B h = some v ∧ evalSem .nil .nil st t = (.ok v st,.empty) := by
  obtain ⟨p,rp,hp,v,src,ev⟩ := term ht closedEnv.1 closedEnv.2 st
  obtain ⟨chk,hr⟩ := run rp ins (Nat.eq_zero_of_le_zero hp) (fun _ => 0) st
  change evalArenaState st B h = some (applyPlan p (fun _ => 0) st) at hr
  rw [ev] at hr
  exact ⟨chk,by rw [src,hr]; rfl,v,by rw [evalHomoiconicArena,hr]; rfl,src⟩

/-- With room for one slot per occurrence, neither successful interning
nor checker success needs to be assumed. -/
theorem camWordTerm_executable {i j} {t : Term stdAlgSig [] [] i j (.word 64) .pub}
    (ht : CamWordTerm t) (room : nodeCount24 (termCamTree t).val < 2147483648) :
    ∃ B h xs, internTermToCam .empty t = some (B,h) ∧ B.Valid ∧
      checkHomoiconicArena B = some xs ∧
      ∀ st, ∃ v, evalHomoiconicArena st B h = some v ∧ evalSem .nil .nil st t = (.ok v st,.empty) := by
  obtain ⟨B,h,ins,vb,_⟩ := Tree.intern_roundtrip (termCamTree t) HomoiconicArena.empty_valid
    (by change 0 + _ < _; rw [Nat.zero_add]; exact room)
  have he := internTermToCam_eval ht ins
  let init : MachineState := {
    pc := 0, regs := fun _ => 0, mem := fun _ _ => 0
    transcript := [], squeezeCursor := 0, meter := 0 }
  obtain ⟨xs,hx⟩ := (he init).1
  exact ⟨B,h,xs,ins,vb,hx,fun st => (he st).2.2⟩

/-- Mix a persistent register read with a linear one. The shared binding is
read twice. Its two identical children may occupy the same physical slot. -/
@[expose] def camRegisterSquare (r s : Nat) : ArenaWordTerm :=
  .letPhi (pMid := 0) (a := .word 64) .nil
    (.readReg r .lin ⟨by decide,by decide⟩
      (.ret (Nat.le_refl _) (.deltaVar (.here (by decide) rfl .nil))))
    (.readReg s .lin ⟨by decide,by decide⟩
      (.letNeed (a := .word 64) (secA := .pub) .omega ⟨⟨by decide,by decide⟩,by decide⟩
        (.cons (g₁ := .lin) (g₂ := .zero) (by decide) (by decide) .nil)
        (.bvBin .bitXor (.cons (g₁ := .zero) (g₂ := .lin) (by decide) (by decide) .nil)
          (.phiVar (.here rfl) (.cons (by decide) .nil))
          (.deltaVar (.here (by decide) rfl .nil)))
        (.ret (Nat.le_refl _)
          (.bvBin .mul (.cons (g₁ := .lin) (g₂ := .lin) (by decide) (by decide)
              (.cons (g₁ := .zero) (g₂ := .zero) (by decide) (by decide) .nil))
            (.deltaVar (.here (by decide) rfl (.cons (by decide) .nil)))
            (.deltaVar (.here (by decide) rfl (.cons (by decide) .nil)))))))

theorem camRegisterSquare_exec (r s : Nat) :
    ∃ B h xs, internTermToCam .empty (camRegisterSquare r s) = some (B,h) ∧ B.Valid ∧
      checkHomoiconicArena B = some xs ∧ ∀ st : MachineState,
      let x := evalBvBin .bitXor (st.regs r) (st.regs s)
      evalHomoiconicArena st B h = some (x * x) := by
  have frag : CamWordTerm (camRegisterSquare r s) :=
    .persist _ (.reg _ (.ret _ (.delta _)))
      (.reg _ (.need _ (.binary _ _ (.phi _ _) (.delta _))
        (.ret _ (.binary _ _ (.delta _) (.delta _)))))
  obtain ⟨B,h,xs,ins,vb,chk,exec⟩ := camWordTerm_executable frag (by
    change 18 < 2147483648
    decide)
  refine ⟨B,h,xs,ins,vb,chk,?_⟩
  intro st x
  obtain ⟨v,ev,src⟩ := exec st
  have eq : evalSem .nil .nil st (camRegisterSquare r s) = (.ok (x*x) st,.empty) := rfl
  have same := Aurora.Prelude.StepOutcome.ok.inj (congrArg Prod.fst (src.symm.trans eq))
  exact ev.trans (congrArg some same.1)

end Aurora.Surface.Core
end
