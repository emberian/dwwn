module

public import Aurora.Core.Syntax

/-!
# Pancake scalar procedures on the public word spine

Direct calls have been resolved to their bodies. Locals are numbered, with
register 0 the argument. The caller saves each slot the callee may clobber.
A loop bound counts guard evaluations, including the final false guard.
The memory ABI is the spine's width-masked cell at a 64-bit address in
disjoint width-indexed spaces. Byte buffers use one cell per byte in space
0. Word arrays use one cell per word in space 1. This scalar profile
excludes mixed-width aliases and pointers to packed fields.
-/

public section
namespace Aurora.HolMeta.Pancake
open Aurora.Core Aurora.Core.Syntax

abbrev Word := BitVec 64
abbrev W := Ty.word (Sig := stdAlgSig) 64
abbrev FlowTy := Ty.sum W W
abbrev Flow := Sum Word Word
abbrev Result (α : Type) := StepOutcome α × StepObs
abbrev Action (α : Type) := MachineState → Result α

inductive Exp where
  | Const (value : Word)
  | Var (slot : Nat)
  | Op (op : BvBinOp) (lhs rhs : Exp)
  | ShiftLeft (x : Exp) (amount : Fin 64)
  | Lower (lhs rhs : Exp)
  | Load (width : ByteWidth) (addr : Exp)

inductive Prog where
  | Skip
  | Annot (category text : String)
  | Assign (slot : Nat) (rhs : Exp)
  | Store (addr rhs : Exp)
  | StoreByte (addr rhs : Exp)
  | Seq (first second : Prog)
  | If (cond : Exp) (yes no : Prog)
  | While (cond : Exp) (body : Prog)
  | Break
  | Continue
  | Call (dest : Nat) (arg : Exp) (body : Prog)
  | Return (value : Exp)

/-- Source exceptions. A return word never aliases a control code. -/
@[expose] def normal : Flow := .inl 0
@[expose] def breaking : Flow := .inl 1
@[expose] def continuing : Flow := .inl 2
/-- A direct call must finish via Return. No break or continue may
escape across a procedure boundary. -/
@[expose] def callError : Flow := .inl 3

@[expose] def space : ByteWidth → Nat
  | .b1 => 0
  | .b8 => 1
  | .b2 => 2
  | .b4 => 3

variable {α β : Type}
@[expose] def done (x : α) : Action α := fun s => (.ok x s, .empty)

@[expose] def next (r : Result α) (k : α → Action β) : Result β :=
  match r with
  | (.trapped e s, o) => (.trapped e s, o)
  | (.ok v s, o) =>
    let (a,b) := k v s
    (a, o.append b)

@[expose] def writeLocal (s : MachineState) (i : Nat) (x : Word) : MachineState :=
  {s with regs := fun j => if j == i then x else s.regs j}

@[expose] def access (w : ByteWidth) (a : Word) (store : Bool) : StepObs :=
  { StepObs.empty with memAccesses := [⟨space w, a, w.byteCount, store⟩] }

@[expose] def readCell (w : ByteWidth) (a : Word) : Action Word := fun s =>
  if s.meter == 0 then (.trapped .outOfMeter s, .empty)
  else (.ok (w.maskWord64 (s.mem (space w) a)) {s with meter := s.meter - 1}, access w a false)

@[expose] def evalExp : Exp → Action Word
  | .Const v => done v
  | .Var i => fun s => done (s.regs i) s
  | .Op op l r => fun s => next (evalExp l s) fun x t =>
      next (evalExp r t) fun y => done (evalBvBin op x y)
  | .ShiftLeft e n => fun s => next (evalExp e s) fun x => done (x <<< n.val)
  | .Lower l r => fun s => next (evalExp l s) fun x t =>
      next (evalExp r t) fun y => done (if x.ult y then 1 else 0)
  | .Load w e => fun s => next (evalExp e s) (readCell w)

@[expose] def evalStore (w : ByteWidth) (a e : Exp) : Action Flow := fun s =>
  next (evalExp a s) fun addr t =>
  next (evalExp e t) fun x u =>
    if u.meter == 0 then (.trapped .outOfMeter u, .empty)
    else
      let mem := fun (i : Nat) (k : Word) =>
        if i == space w && decide (k.toNat = addr.toNat) then w.maskWord64 x else u.mem i k
      (.ok normal {u with mem, meter := u.meter - 1}, access w addr true)

/-- Loop control catches only the closest break and continue. -/
@[expose] def repeatStep (c : Exp) (body : Action Flow) : Action (Sum Unit Flow) := fun s =>
  next (evalExp c s) fun v t =>
    if (0 : Word).ult v then
      next (body t) fun f =>
        match f with
        | .inr x => done (.inr (.inr x))
        | .inl b => done (if b.ult 1 then .inl () else if b.ult 2 then .inr normal
            else if b.ult 3 then .inl () else .inr callError)
    else done (.inr normal) t

@[expose] def repeatWhile (step : Action (Sum Unit Flow)) : Nat → Action Flow
  | 0 => fun s => (.trapped .outOfFuel s, .empty)
  | k+1 => fun s => next (step s) fun f =>
      match f with
      | .inl _ => repeatWhile step k
      | .inr x => done x

/-- Build the save list in linear time even for long left-nested sequences. -/
@[expose] def collectWrites : Prog → List Nat → List Nat
  | .Assign i _, xs => i :: xs
  | .Call i _ _, xs => i :: xs
  | .If _ l r, xs => collectWrites l (collectWrites r xs)
  | .Seq l r, xs => collectWrites l (collectWrites r xs)
  | .While _ b, xs => collectWrites b xs
  | .Skip, xs => xs
  | .Annot _ _, xs => xs
  | .Store _ _, xs => xs
  | .StoreByte _ _, xs => xs
  | .Break, xs => xs
  | .Continue, xs => xs
  | .Return _, xs => xs

@[expose] def written (p : Prog) : List Nat := collectWrites p []

/-- A trap aborts the machine, so no caller runs on that path. -/
@[expose] def saved (k : Action Flow) : List Nat → Action Flow
  | [] => k
  | i :: rest => fun s => next (saved k rest s) fun f t => done f (writeLocal t i (s.regs i))

@[expose] def evalPancake (fuel : Nat) : Prog → Action Flow
  | .Skip | .Annot _ _ => done normal
  | .Assign i e => fun s => next (evalExp e s) fun x t => done normal (writeLocal t i x)
  | .Store a e => evalStore .b8 a e
  | .StoreByte a e => evalStore .b1 a e
  | .If c l r => fun s => next (evalExp c s) fun x =>
      if (0 : Word).ult x then evalPancake fuel l else evalPancake fuel r
  | .Seq l r => fun s => next (evalPancake fuel l s) fun f =>
      match f with
      | .inr x => done (.inr x)
      | .inl b => if b.ult 1 then evalPancake fuel r else done (.inl b)
  | .While c b => repeatWhile (repeatStep c (evalPancake fuel b)) fuel
  | .Break => done breaking
  | .Continue => done continuing
  | .Return e => fun s => next (evalExp e s) fun x => done (.inr x)
  | .Call i arg b => fun s =>
      let k := fun t => next (evalExp arg t) fun x u => evalPancake fuel b (writeLocal u 0 x)
      next (saved k (0 :: written b) s) fun f t =>
        match f with
        | .inl _ => done callError t
        | .inr v => done normal (writeLocal t i v)

/-! The compiler emits only public spine terms. A `Frame` accounts for
the zero-grade placeholders left after consuming linear branch payloads. -/

structure Frame where
  ctx : List (BindEntry stdAlgSig)
  unused : UnusedCtx ctx
  dup : SplitCtx ctx ctx ctx
  env : DeltaEnv ctx
  law : splitDeltaEnv dup env = (env, env)

@[expose] def empty : Frame := ⟨[], .nil, .nil, .nil, rfl⟩
abbrev SortTy := Ty stdAlgSig
@[expose] def Frame.push (z : Frame) (a : SortTy) : Frame where
  ctx := ⟨a,.zero,.pub⟩ :: z.ctx
  unused := .cons rfl z.unused
  dup := .cons (by decide) rfl z.dup
  env := .cons () z.env
  law := by
    change (DeltaEnv.cons (e := ⟨a,.zero,.pub⟩) () (splitDeltaEnv z.dup z.env).1,
      DeltaEnv.cons (e := ⟨a,.zero,.pub⟩) () (splitDeltaEnv z.dup z.env).2) = _
    rw [z.law]

abbrev Code (Φ : ArenaPhi) (z : Frame) (a : SortTy) := Term stdAlgSig Φ z.ctx 0 0 a .pub
abbrev Val (Φ : ArenaPhi) (z : Frame) (a : SortTy) := Expr stdAlgSig Φ z.ctx a .pub
abbrev add (a : SortTy) (Φ : ArenaPhi) : ArenaPhi := (a,.pub) :: Φ
abbrev Arm (Φ : ArenaPhi) (z : Frame) (a b : SortTy) :=
  Term stdAlgSig Φ (⟨a,.lin,.pub⟩ :: z.ctx) 0 0 b .pub
variable {Φ : ArenaPhi} {a b : SortTy} {z : Frame}

@[expose] def top (z : Frame) : Val (add a Φ) z a := .phiVar (.here rfl) z.unused
@[expose] def prev (z : Frame) : Val (add b (add a Φ)) z a := .phiVar (.there (.here rfl)) z.unused
@[expose] def lit (z : Frame) (v : Word) : Val Φ z W := .litWord v z.unused
@[expose] def ret (v : Val Φ z a) : Code Φ z a := .ret (Nat.le_refl _) v
@[expose] def bindC (x : Code Φ z a) (k : Code (add a Φ) z b) : Code Φ z b :=
  .letPhi z.dup x k
@[expose] def mux (c : Val Φ z .bool) (t e : Code Φ z a) : Code Φ z a := .gammaMux z.dup c t e
@[expose] def put (i : Nat) (v : Val Φ z W) (k : Code Φ z a) : Code Φ z a :=
  .parCommit z.dup z.dup (.cons i z.dup v (.nil z.unused)) none (fun _ => z.unused) k
@[expose] def takeArm (k : Code (add a Φ) (z.push a) b) : Arm Φ z a b :=
  .letPhi (.cons (g₁ := .lin) (g₂ := .zero) (by decide) rfl z.dup)
    (.ret (Nat.le_refl _) (.deltaVar (.here rfl rfl z.unused))) k
@[expose] def branch (l r : Code (add W (add FlowTy Φ)) (z.push W) a) : Code (add FlowTy Φ) z a :=
  .caseSum .lin .lin ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ z.dup
    (top z) (takeArm l) (takeArm r)

@[expose] def run (φ : PhiEnv Φ) (s : MachineState) (t : Code Φ z a) : Result a.denote :=
  evalSem φ z.env s t
@[expose] def pushPhi (φ : PhiEnv Φ) (x : a.denote) : PhiEnv (add a Φ) := .cons x φ
@[expose] def value (φ : PhiEnv Φ) (e : Val Φ z a) : a.denote := evalExpr φ z.env e

private theorem noEvents (o : StepObs) : StepObs.append StepObs.empty o = o := by
  cases o
  simp only [StepObs.append, StepObs.empty, Aurora.Prelude.StepObs.append, Aurora.Prelude.StepObs.empty,
    List.nil_append, Nat.zero_add, Bool.false_or]

private theorem endEvents (o : StepObs) : StepObs.append o StepObs.empty = o := by
  cases o
  simp only [StepObs.append, StepObs.empty, Aurora.Prelude.StepObs.append, Aurora.Prelude.StepObs.empty,
    List.append_nil, Nat.add_zero, Bool.or_false]

variable (φ : PhiEnv Φ) (s : MachineState)

theorem run_bind (x : Code Φ z a) (k : Code (add a Φ) z b) :
    run φ s (bindC x k) = next (run φ s x) (fun v t => run (pushPhi φ v) t k) := by
  unfold run bindC
  rw [evalSem, z.law]
  dsimp only
  cases evalSem φ z.env s x with
  | mk o obs => cases o <;> rfl

theorem run_mux (c : Val Φ z .bool) (t e : Code Φ z a) :
    run φ s (mux c t e) = if (show Bool from value φ c) then run φ s t else run φ s e := by
  unfold run mux value
  rw [evalSem, z.law]
  simp only [show ({ StepObs.empty with secretDepBranch := (SecrecyLabel.pub == .hid) } : StepObs)
    = StepObs.empty from rfl, noEvents]

theorem run_put (i : Nat) (v : Val Φ z W) (k : Code Φ z a) :
    run φ s (put i v k) = run φ (writeLocal s i (value φ v)) k := by
  unfold run put
  rw [evalSem, z.law]
  simp only [evalRegWriteBatch, z.law]
  let y := evalSem φ z.env (writeLocal s i (value φ v)) k
  change (y.1, StepObs.append StepObs.empty y.2) = y
  rw [noEvents]

theorem run_arm (x : a.denote) (k : Code (add a Φ) (z.push a) b) :
    evalSem φ (.cons (mkEntryVal (ty := a) (sec := .pub) .lin x) z.env) s (takeArm k) =
      run (pushPhi φ x) s k := by
  unfold takeArm
  simp only [evalSem, noEvents]
  change evalSem (pushPhi φ x) (.cons (e := ⟨a,.zero,.pub⟩) () (splitDeltaEnv z.dup z.env).2) s k = _
  rw [z.law]
  rfl

theorem run_branch (x : Flow) (l r : Code (add W (add FlowTy Φ)) (z.push W) a) :
    run (pushPhi (a := FlowTy) φ x) s (branch l r) =
      match x with
      | .inl v => run (pushPhi (a := W) (pushPhi (a := FlowTy) φ x) v) s l
      | .inr v => run (pushPhi (a := W) (pushPhi (a := FlowTy) φ x) v) s r := by
  unfold run branch
  rw [evalSem, z.law]
  cases x <;>
    simp only [top, pushPhi, evalExpr, show ({ StepObs.empty with
      secretDepBranch := (SecrecyLabel.pub == .hid) } : StepObs) = StepObs.empty from rfl,
      noEvents, run_arm] <;> rfl

theorem run_ret (e : Val Φ z a) : run φ s (ret e) = done (value φ e) s := rfl
theorem value_top (v : a.denote) :
    value (pushPhi φ v) (top (a := a) z) = v := rfl
theorem value_prev (v : a.denote) (u : b.denote) :
    value (pushPhi (pushPhi φ v) u) (prev (a := a) (b := b) z) = v := rfl
theorem value_lit (v : Word) : value φ (lit z v) = v := rfl

@[expose] def less (x y : Val Φ z W) : Val Φ z .bool := .bvUlt z.dup x y
@[expose] def bin (op : BvBinOp) (x y : Val Φ z W) : Val Φ z W := .bvBin op z.dup x y
theorem value_less (x y : Val Φ z W) : value φ (less x y) = BitVec.ult (value φ x) (value φ y) := by
  unfold value less
  rw [evalExpr, z.law]
theorem value_bin (op : BvBinOp) (x y : Val Φ z W) :
    value φ (bin op x y) = evalBvBin op (value φ x) (value φ y) := by
  unfold value bin
  rw [evalExpr, z.law]

@[expose] def reg (z : Frame) (i : Nat) : Code Φ z W :=
  .readReg i .lin ⟨by decide,by decide⟩
    (.ret (Nat.le_refl _) (.deltaVar (.here rfl rfl z.unused)))
@[expose] def load (w : ByteWidth) (v : Val Φ z W) : Code Φ z W :=
  .memLoad (space w) w .lin ⟨by decide,by decide⟩ z.dup (.wordToAddr v)
    (.ret (Nat.le_refl _) (.deltaVar (.here rfl rfl z.unused)))

theorem run_reg (i : Nat) : run φ s (reg z i) = done (s.regs i) s := rfl
theorem run_load (w : ByteWidth) (v : Val Φ z W) :
    run φ s (load w v) = readCell w (value φ v) s := by
  unfold run load readCell
  rw [evalSem]
  split
  · rfl
  · rw [z.law]
    exact Prod.ext rfl (endEvents (access w (value φ v) false))

@[expose] def emitExp {Φ : ArenaPhi} (z : Frame) : Exp → Code Φ z W
  | .Const v => ret (lit z v)
  | .Var i => reg z i
  | .Op op l r => bindC (emitExp z l) (bindC (emitExp z r) (ret (bin op (prev z) (top z))))
  | .ShiftLeft e n => bindC (emitExp z e) (ret (bin .mul (top z) (lit z (BitVec.twoPow 64 n.val))))
  | .Lower l r => bindC (emitExp z l) (bindC (emitExp z r)
      (mux (less (prev z) (top z)) (ret (lit z 1)) (ret (lit z 0))))
  | .Load w e => bindC (emitExp z e) (load w (top z))

theorem emitExp_sound (e : Exp) :
    run φ s (emitExp z e) = evalExp e s := by
  induction e generalizing Φ s with
  | Const _ => rfl
  | Var _ => rfl
  | Op _ _ _ il ir =>
    simp only [emitExp, run_bind, il, ir, run_ret, value_bin, value_prev, value_top, evalExp]
    rfl
  | ShiftLeft _ _ ih =>
    simp only [emitExp, run_bind, ih, run_ret, value_bin, value_top, value_lit, evalExp,
      BitVec.shiftLeft_eq_mul_twoPow]
    rfl
  | Lower _ _ il ir =>
    simp only [emitExp, run_bind, il, ir, run_mux, run_ret, value_less, value_lit,
      value_prev, value_top, evalExp]
    congr 1
    funext x t
    congr 1
    funext y u
    split <;> rfl
  | Load _ _ ih =>
    simp only [emitExp, run_bind, ih, run_load, value_top, evalExp]
    rfl

@[expose] def ctrl (x : Val Φ z W) : Code Φ z FlowTy := ret (.inl x)
@[expose] def give (x : Val Φ z W) : Code Φ z FlowTy := ret (.inr x)
@[expose] def skipC (z : Frame) : Code Φ z FlowTy := ctrl (lit z 0)
theorem run_ctrl (v : Val Φ z W) :
    run φ s (ctrl v) = done (Sum.inl (value φ v) : Flow) s := rfl
theorem run_give (v : Val Φ z W) :
    run φ s (give v) = done (Sum.inr (value φ v) : Flow) s := rfl
theorem run_skip : run φ s (skipC z) = done normal s := rfl

@[expose] def store (w : ByteWidth) (addr x : Val Φ z W) : Code Φ z FlowTy :=
  .memStore (space w) w z.dup z.dup (.wordToAddr addr) x (skipC z)
@[expose] def emitStore (z : Frame) (w : ByteWidth) (addr x : Exp) : Code Φ z FlowTy :=
  bindC (emitExp z addr) (bindC (emitExp z x) (store w (prev z) (top z)))

theorem run_store (w : ByteWidth) (addr x : Exp) :
    run φ s (emitStore z w addr x) = evalStore w addr x s := by
  simp only [emitStore, run_bind, emitExp_sound, evalStore]
  congr 1

abbrev StepTy := Ty.sum (.unit (Sig := stdAlgSig)) FlowTy
@[expose] def again (z : Frame) : Code Φ z StepTy := ret (.inl (.litUnit z.unused))
@[expose] def leave (z : Frame) : Code Φ z StepTy := ret (.inr (.inl (lit z 0)))
@[expose] def escape (x : Val Φ z W) : Code Φ z StepTy := ret (.inr (.inr x))
@[expose] def stepC (c : Exp) (body : Code (add W Φ) z FlowTy) : Code Φ z StepTy :=
  let u := z.push W
  bindC (emitExp z c) (mux (less (lit z 0) (top z))
    (bindC body (branch
      (mux (less (top u) (lit u 1)) (again u)
        (mux (less (top u) (lit u 2)) (leave u)
          (mux (less (top u) (lit u 3)) (again u) (ret (.inr (.inl (lit u 3)))))))
      (escape (top u))))
    (leave z))

theorem stepC_sound (c : Exp) (body : Code (add W Φ) z FlowTy) (f : Action Flow)
    (h : ∀ (ρ : PhiEnv (add W Φ)) t, run ρ t body = f t) :
    run φ s (stepC c body) = repeatStep c f s := by
  simp only [stepC, run_bind, emitExp_sound, run_mux, value_less, value_lit, value_top,
    h, repeatStep]
  congr 1
  funext v t
  split
  · congr 1
    funext b u
    erw [run_branch]
    change Flow at b
    cases b with
    | inl x =>
      simp only [run_mux, value_less, value_lit]
      erw [value_top]
      split
      · rfl
      · split
        · rfl
        · split <;> rfl
    | inr => rfl
  · rfl

abbrev IterCtx (Φ : ArenaPhi) := add (.unit (Sig := stdAlgSig)) Φ
@[expose] def loopC (z : Frame) (fuel : Nat)
    (step : Code (IterCtx Φ) (empty.push .unit) StepTy) : Code Φ z FlowTy :=
  .thetaLoop (a := .unit) (b := FlowTy) (phaseStride := 0) fuel z.dup
    (.litUnit z.unused) (takeArm (z := empty) step)
    (.ret (Nat.le_refl _) (.deltaVar (.here rfl rfl z.unused)))

theorem loopC_sound (step : Code (IterCtx Φ) (empty.push .unit) StepTy)
    (f : Action (Sum Unit Flow)) (fuel : Nat)
    (h : ∀ (ρ : PhiEnv (IterCtx Φ)) t, run ρ t step = f t) :
    run φ s (loopC z fuel step) = repeatWhile f fuel s := by
  unfold run loopC
  simp only [evalSem, z.law]
  have hs : ∀ (x : Unit) t, evalSem φ (.cons (e := ⟨.unit,.lin,.pub⟩) x .nil) t
      (takeArm (z := empty) step) = f t := fun x t =>
    (run_arm (z := empty) (a := .unit) φ t x step).trans (h _ _)
  change runThetaLoop (A := Unit) (B := Flow) (C := Flow)
    (fun x t => evalSem φ (.cons (e := ⟨.unit,.lin,.pub⟩) x .nil) t
      (takeArm (z := empty) step)) done fuel () s = _
  simp only [hs]
  induction fuel generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [runThetaLoop, repeatWhile]
    dsimp only
    cases f s with
    | mk o obs =>
      cases o with
      | trapped => rfl
      | ok x t =>
        cases x with
        | inl x => cases x; simp only [ih]; rfl
        | inr => rfl

/-- Generate the register-save prologue and its matching epilogue.
A successful call restores every saved slot even when it took an early return. -/
@[expose] def saveC {Φ : ArenaPhi} (z : Frame) (k : ∀ {Ψ : ArenaPhi}, Code Ψ z FlowTy) :
    List Nat → Code Φ z FlowTy
  | [] => k
  | i :: rest =>
    bindC (reg z i) (bindC (saveC z k rest)
      (put i (prev z) (ret (top z))))

theorem saveC_sound (k : ∀ {Ψ : ArenaPhi}, Code Ψ z FlowTy) (f : Action Flow) (is : List Nat)
    (h : ∀ {Ψ : ArenaPhi} (ρ : PhiEnv Ψ) t, run ρ t k = f t) :
    run φ s (saveC z k is) = saved f is s := by
  induction is generalizing Φ s with
  | nil => exact h φ s
  | cons i is ih =>
    simp only [saveC, run_bind, run_reg, ih, run_put, value_prev, run_ret, value_top, saved]
    simp only [done, next, noEvents]
    rfl

@[expose] def emit {Φ : ArenaPhi} (z : Frame) (fuel : Nat) : Prog → Code Φ z FlowTy
  | .Skip | .Annot _ _ => skipC z
  | .Assign i e => bindC (emitExp z e) (put i (top z) (skipC z))
  | .Store a e => emitStore z .b8 a e
  | .StoreByte a e => emitStore z .b1 a e
  | .If c l r => bindC (emitExp z c)
      (mux (less (lit z 0) (top z)) (emit z fuel l) (emit z fuel r))
  | .Seq l r =>
    let u := z.push W
    bindC (emit z fuel l) (branch
      (mux (less (top u) (lit u 1)) (emit u fuel r) (ctrl (top u)))
      (give (top u)))
  | .While c b => loopC z fuel (stepC c (emit (empty.push .unit) fuel b))
  | .Break => ctrl (lit z 1)
  | .Continue => ctrl (lit z 2)
  | .Return e => bindC (emitExp z e) (give (top z))
  | .Call i arg b =>
    let u := z.push W
    bindC (saveC z (fun {_} => bindC (emitExp z arg)
      (put 0 (top z) (emit z fuel b))) (0 :: written b))
      (branch (ctrl (lit u 3)) (put i (top u) (skipC u)))

theorem emit_sound (fuel : Nat) (p : Prog) : run φ s (emit z fuel p) = evalPancake fuel p s := by
  induction p generalizing Φ s z with
  | Skip | Annot | Break | Continue => rfl
  | Assign =>
    simp only [emit, run_bind, emitExp_sound, run_put, value_top, run_skip, evalPancake]
    rfl
  | Store | StoreByte => exact run_store φ s _ _ _
  | If _ _ _ il ir =>
    simp only [emit, run_bind, emitExp_sound, run_mux, value_less, value_lit, value_top, il, ir,
      evalPancake]
    congr 1
    funext x t
    split <;> rename_i hc
    · erw [ite_eq_left hc]
    · erw [ite_eq_right hc]
  | Seq _ _ il ir =>
    simp only [emit, run_bind, il, evalPancake]
    congr 1
    funext b t
    erw [run_branch]
    change Flow at b
    cases b with
    | inl =>
      simp only [run_mux, value_less, value_lit, ir]
      erw [value_top]
      split <;> rename_i hc
      · erw [ite_eq_left hc]
      · erw [ite_eq_right hc]; rfl
    | inr => rfl
  | While c b ih =>
    rw [emit, evalPancake]
    apply loopC_sound
    intro ρ t
    exact stepC_sound ρ t c _ _ (fun φ s => ih φ s)
  | Return =>
    simp only [emit, run_bind, emitExp_sound, run_give, value_top, evalPancake]
    rfl
  | Call i arg b ih =>
    let f := fun t => next (evalExp arg t) fun x u => evalPancake fuel b (writeLocal u 0 x)
    have hs := saveC_sound (z := z) φ s (fun {_} => bindC (emitExp z arg)
      (put 0 (top z) (emit z fuel b))) f (0 :: written b)
      (by intros; simp only [run_bind, emitExp_sound, run_put, value_top, ih, f]; rfl)
    rw [emit, evalPancake]
    dsimp only
    rw [run_bind, hs]
    congr 1
    funext v t
    erw [run_branch]
    change Flow at v
    cases v with
    | inl => rfl
    | inr => dsimp only; erw [run_put]; rfl

@[expose] def compilePancakeToCoreTerm (fuel : Nat) (p : Prog) : Term stdAlgSig [] [] 0 0 FlowTy .pub :=
  emit empty fuel p

/-- Equality includes the return or trap, remaining meter, all registers
and memory spaces, and the entire ordered observation prefix. -/
theorem compilePancakeToCoreTerm_sound (fuel : Nat) (p : Prog) (st : MachineState) :
    evalSem .nil .nil st (compilePancakeToCoreTerm fuel p) = evalPancake fuel p st :=
  emit_sound (z := empty) .nil st fuel p

/-- Scan the first length-prefixed packet in a stream. Register 0 is the
base and register 1 is the byte count. The zero result requests more input.
A successful result consumes the header plus payload, leaving the suffix. -/
@[expose] def packetFramer : Prog :=
  .If (.Var 1)
    (.Seq (.Assign 2 (.Op .add (.Load .b1 (.Var 0)) (.Const 1)))
      (.If (.Lower (.Var 1) (.Var 2)) (.Return (.Const 0)) (.Return (.Var 2))))
    (.Return (.Const 0))

@[expose] def frameLength (st : MachineState) : Word :=
  ByteWidth.b1.maskWord64 (st.mem 0 (st.regs 0)) + 1

/-- A 255-byte payload consumes 256 bytes. Addition never wraps. -/
theorem frameLength_toNat (st : MachineState) :
    (frameLength st).toNat = (st.mem 0 (st.regs 0)).toNat % 256 + 1 := by
  rw [frameLength, BitVec.toNat_add, ByteWidth.maskWord64, BitVec.toNat_ofNat]
  change ((_ % 256 % 2^64) + 1) % 2^64 = _
  omega

theorem packetFramer_empty (fuel : Nat) (st : MachineState) (he : st.regs 1 = 0) :
    evalSem .nil .nil st (compilePancakeToCoreTerm fuel packetFramer) =
      (.ok (.inr (0 : Word)) st, StepObs.empty) := by
  rw [compilePancakeToCoreTerm_sound]
  simp only [packetFramer, evalPancake, evalExp, done, next, he]
  rfl

theorem packetFramer_spec (fuel : Nat) (st : MachineState)
    (hn : (0 : Word).ult (st.regs 1) = true) (hm : (st.meter == 0) = false) :
    evalSem .nil .nil st (compilePancakeToCoreTerm fuel packetFramer) =
      (.ok (.inr (if (st.regs 1).ult (frameLength st) then (0 : Word) else frameLength st))
        (writeLocal {st with meter := st.meter - 1} 2 (frameLength st)),
        access .b1 (st.regs 0) false) := by
  rw [compilePancakeToCoreTerm_sound]
  simp only [packetFramer, evalPancake, evalExp, done, next, readCell, hn, hm,
    Bool.false_eq_true, ite_false, ite_true, writeLocal, normal,
    show (0 : Word).ult 1 = true from rfl, show (1 == (2 : Nat)) = false from rfl,
    show (2 == (2 : Nat)) = true from rfl]
  split <;> rename_i h
  · erw [ite_eq_left h]; rfl
  · erw [ite_eq_right h]; rfl

theorem truncated_prefix (fuel : Nat) (st : MachineState)
    (hn : 0 < (st.regs 1).toNat) (hm : (st.meter == 0) = false)
    (ht : (st.regs 1).toNat < (st.mem 0 (st.regs 0)).toNat % 256 + 1) :
    evalSem .nil .nil st (compilePancakeToCoreTerm fuel packetFramer) =
      (.ok (.inr (0 : Word)) (writeLocal {st with meter := st.meter - 1} 2 (frameLength st)),
        access .b1 (st.regs 0) false) := by
  rw [packetFramer_spec fuel st (decide_eq_true hn) hm]
  rw [← frameLength_toNat] at ht
  have h : (st.regs 1).ult (frameLength st) = true := decide_eq_true ht
  erw [ite_eq_left h]

@[expose] def buffer (n : Word) : MachineState where
  pc := 0
  regs := fun r => if r == 1 then n else 0
  mem := fun _ _ => 4
  transcript := []
  squeezeCursor := 0
  meter := 1

theorem truncated_packet_rejected :
    evalSem .nil .nil (buffer 4) (compilePancakeToCoreTerm 0 packetFramer) =
      (.ok (.inr (0 : Word)) (writeLocal {buffer 4 with meter := 0} 2 5),
        access .b1 0 false) :=
  packetFramer_spec 0 (buffer 4) rfl rfl

theorem complete_packet_consumed :
    evalSem .nil .nil (buffer 5) (compilePancakeToCoreTerm 0 packetFramer) =
      (.ok (.inr (5 : Word)) (writeLocal {buffer 5 with meter := 0} 2 5),
        access .b1 0 false) :=
  packetFramer_spec 0 (buffer 5) rfl rfl


/-- Definite assignment for the scalar direct-call profile. A procedure
starts with argument slot 0 alone. A loop may run its body zero times. -/
@[expose] def readable (slots : List Nat) : Exp → Bool
  | .Const _ => true
  | .Var i => slots.contains i
  | .Op _ x y | .Lower x y => readable slots x && readable slots y
  | .ShiftLeft x _ | .Load _ x => readable slots x

@[expose] def scope (slots : List Nat) (inLoop : Bool) : Prog → Option (List Nat)
  | .Skip | .Annot _ _ => some slots
  | .Assign i x => if readable slots x then some (i :: slots) else none
  | .Store a x | .StoreByte a x =>
    if readable slots a && readable slots x then some slots else none
  | .Seq a b => do
    let out ← scope slots inLoop a
    scope out inLoop b
  | .If c a b => do
    guard (readable slots c)
    let left ← scope slots inLoop a
    let right ← scope slots inLoop b
    return left.filter right.contains
  | .While c b => do
    guard (readable slots c)
    let _ ← scope slots true b
    return slots
  | .Break | .Continue => if inLoop then some slots else none
  | .Return x => if readable slots x then some slots else none
  | .Call i x b => do
    guard (readable slots x)
    let _ ← scope [0] false b
    return i :: slots

@[expose] def compileProcedure (slots : List Nat) (fuel : Nat) (p : Prog) :
    Option (Code [] empty FlowTy) := do
  let _ ← scope slots false p
  return compilePancakeToCoreTerm fuel p

theorem compileProcedure_sound (slots : List Nat) (fuel : Nat) (p : Prog)
    (t : Code [] empty FlowTy) (h : compileProcedure slots fuel p = some t) (st : MachineState) :
    evalSem .nil .nil st t = evalPancake fuel p st := by
  unfold compileProcedure at h
  cases he : scope slots false p <;> simp [he] at h
  cases h
  exact compilePancakeToCoreTerm_sound fuel p st

theorem rejects_caller_local (fuel : Nat) :
    compileProcedure [0,1] fuel (.Call 2 (.Var 0) (.Return (.Var 1))) = none := rfl

theorem rejects_escaped_break (fuel : Nat) :
    compileProcedure [0] fuel (.While (.Var 0) (.Call 2 (.Var 0) .Break)) = none := rfl

/-- The return register receives the incremented argument. Both the
argument and the scratch slot regain their caller values. -/
@[expose] def increment : Prog :=
  .Call 3 (.Var 1)
    (.Seq (.Assign 2 (.Op .add (.Var 0) (.Const 1))) (.Return (.Var 2)))

theorem increment_preserves_caller (fuel : Nat) (st : MachineState) :
    let r := evalSem .nil .nil st (compilePancakeToCoreTerm fuel increment)
    match r.1 with
    | .ok _ t => t.regs 3 = st.regs 1 + 1 ∧ t.regs 0 = st.regs 0 ∧ t.regs 2 = st.regs 2
    | .trapped _ _ => False := by
  rw [compilePancakeToCoreTerm_sound]
  exact ⟨rfl, rfl, rfl⟩

theorem call_fallthrough_is_error (fuel : Nat) (st : MachineState) :
    let r := evalSem .nil .nil st (compilePancakeToCoreTerm fuel (.Call 2 (.Const 0) .Skip))
    match r.1 with
    | .ok v _ => v = callError
    | .trapped _ _ => False := by
  rw [compilePancakeToCoreTerm_sound]
  rfl

/-- Continue spends loop fuel without executing the following store. -/
theorem continue_fuel_control (st : MachineState) :
    evalSem .nil .nil st (compilePancakeToCoreTerm 2
      (.While (.Const 1) (.Seq .Continue (.Store (.Const 0) (.Const 3))))) =
      (.trapped .outOfFuel st, StepObs.empty) := by
  rw [compilePancakeToCoreTerm_sound]
  rfl

end Aurora.HolMeta.Pancake
