module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Lift.MachineTable
public import Aurora.Meta.HigherOrderNbe

/-!
# Staging a scheduled machine table under a capability and journal handler

MachineTable supplies the syntax and entry-snapshot semantics. The object language
has no address-to-word coercion, so Φ receives the initial PC as a word. Each
step returns the new PC, the journal and a continuation bit. The next step is
generated once, outside *both* arms of every control-flow join (Kovács §3.5).

Memory has Core's word cells indexed by byte address and space. The sandbox
authorizes one bank and an inclusive interval of bytes. Capabilities are ambient
in Φ, while the lease and the final committed cell are exact resources in Δ
(Wood, definitions 3–4). All intermediate register reads use linear binders.
-/

public section
namespace Aurora.Meta.TowerCollapse

open Aurora.Core Aurora.Core.Syntax Aurora.Lift Aurora.Meta.HigherOrderNbe

set_option autoImplicit false
set_option backward.match.sparseCases false

abbrev Word := BitVec 64
abbrev Memory := Nat → Word → Word

@[expose] def writeCell (mem : Memory) (space : Nat) (a w : Word) : Memory :=
  fun s p => if s == space && p == a then w else mem s p

/-- Unary operations add an immediate. Binary operations use the whole Core ALU.
Predicates use unsigned order in either direction, so equality is two negated tests. -/
@[expose] def word64MachineSig : MachineSig where
  Reg := Nat
  Word := Word
  Addr := Word
  Mem := Memory
  Op1 := Word
  Op2 := BvBinOp
  PredOp := Bool
  LoadOp := Nat
  StoreOp := Nat
  regEq := (· == ·)
  regEq_iff := fun _ _ => beq_iff_eq
  addrEq := (· == ·)
  addrEq_iff := fun _ _ => beq_iff_eq
  zeroWord := 0
  addrOfWord := id
  wordOfAddr := id
  evalOp1 := fun imm x => BitVec.add x imm
  evalOp2 := evalBvBin
  doitOp1 := fun _ => true
  doitOp2 := fun _ => true
  evalPred := fun rev x y => if rev then BitVec.ult y x else BitVec.ult x y
  doitPred := fun _ => true
  evalLoad := fun s mem a => some (mem s a, [(a, 8)], 1)
  evalStore := fun s mem a w => some (writeCell mem s a w, [(a, 8)], 1)

abbrev Operand := StepTerm word64MachineSig
abbrev Guard := StepPred word64MachineSig
abbrev Control := NextCtrl word64MachineSig Unit
abbrev Region := StepRegion word64MachineSig Unit
abbrev Writes := List (Nat × Operand)
abbrev Stores := List (Nat × Operand × Operand)

structure CapPolicy where
  expectedBank : Nat
  readRights : UInt8
  writeRights : UInt8
  firstByte : Word
  lastByte : Word
  commitTagWord : UInt64

abbrev Ctx := IntCtx stdAlgSig
abbrev SortTy := Ty stdAlgSig
abbrev W : SortTy := .word 64
abbrev ExitTy : SortTy := .prod .bool (.prod W W)
abbrev Z := mkZeroTokenDelta stdAlgSig 0
abbrev L := mkLinTokenDelta stdAlgSig 0
abbrev Ref (Φ : Ctx) (a : SortTy) := PhiVar Φ a .pub
abbrev E (Φ : Ctx) (a : SortTy) := Expr stdAlgSig Φ Z a .pub
abbrev Code (Φ : Ctx) (a : SortTy) := Term stdAlgSig Φ Z 0 0 a .pub
abbrev Under (a : SortTy) (Φ : Ctx) := (a, SecrecyLabel.pub) :: Φ
abbrev zz := splitZeroZeroToken stdAlgSig 0
abbrev unused := unusedZeroTokenDelta stdAlgSig 0
abbrev erased := mkZeroTokenDeltaEnv stdAlgSig 0

variable {Φ : Ctx} {a b : SortTy}

@[expose] def top : Ref (Under a Φ) a := .here rfl
@[expose] def get (x : Ref Φ a) : E Φ a := .phiVar x unused
@[expose] def lit (w : Word) : E Φ W := .litWord w unused
@[expose] def give (x : E Φ a) : Code Φ a := .ret (Nat.le_refl 0) x
@[expose] def join (x : Code Φ a) (k : Code (Under a Φ) b) : Code Φ b := .letPhi zz x k
@[expose] def branch (c : E Φ .bool) (yes no : Code Φ a) : Code Φ a :=
  .gammaMux zz c yes no

/-- Interpreter environment. The pending register batch is in reverse source order. -/
structure Frame (Φ : Ctx) where
  cap : Ref Φ .cap
  pc : Ref Φ W
  journal : Ref Φ W
  slots : List (Ref Φ W) := []
  pending : List (Nat × Ref Φ W) := []

@[expose] def Frame.wk (f : Frame Φ) : Frame (Under a Φ) :=
  ⟨.there f.cap, .there f.pc, .there f.journal,
    f.slots.map .there, f.pending.map (fun p => (p.1, .there p.2))⟩

@[expose] def Frame.push (f : Frame Φ) : Frame (Under W Φ) :=
  { f.wk with slots := top :: f.wk.slots }

@[expose] def slot (xs : List (Ref Φ W)) (i : Nat) : E Φ W :=
  match xs[i]? with
  | some v => get v
  | none => lit 0

@[expose] def cmp (rev : Bool) (x y : E Φ W) : E Φ .bool :=
  if rev then .bvUlt zz y x else .bvUlt zz x y

/-- Open effects. A store and a register event each transform a staged state
word. The underlying store returns its input state after the write succeeds. -/
structure MachineStepSemantics (M : Ctx → SortTy → Type) where
  readReg : ∀ {Φ}, Nat → M Φ W
  load : ∀ {Φ}, Ref Φ .cap → Nat → Ref Φ W → M Φ W
  store : ∀ {Φ}, Ref Φ .cap → Nat → Ref Φ W → Ref Φ W → Ref Φ W → M Φ W
  register : ∀ {Φ}, Nat → Ref Φ W → Ref Φ W → M Φ W

@[expose] def base : MachineStepSemantics Code where
  readReg r := .readReg r .linExact (by decide)
    (.ret (Nat.le_refl 0) (.deltaVar (.here (by decide) rfl unused)))
  load _ s x := .memLoad s .b8 .linExact (by decide) zz (.wordToAddr (get x))
    (.ret (Nat.le_refl 0) (.deltaVar (.here (by decide) rfl unused)))
  store _ s x v j := .memStore s .b8 zz zz (.wordToAddr (get x)) (get v) (give (get j))
  register _ _ j := give (get j)

/-- A failed comparison goes through the same architectural trap as denied rights.
The literal has no rights, and the continuation behind the gate cannot execute. -/
@[expose] def deny : Code Φ W :=
  .specCapCheck 1 0 zz (.litCap ⟨0, 0, 0, 0, 0⟩ unused) (give (lit 0))

/-- Test the last legal *start* before converting to an address. Subtraction
is guarded statically so an upper bound below seven authorizes no word. -/
@[expose] def bounds (p : CapPolicy) (x : Ref Φ W) (k : Code Φ W) : Code Φ W :=
  branch (.litBool (BitVec.ult p.lastByte 7) unused) deny
    (branch (.bvUlt zz (get x) (lit p.firstByte)) deny
      (branch (.bvUlt zz (lit (p.lastByte - 7)) (get x)) deny k))

@[expose] def protect (p : CapPolicy) (c : Ref Φ .cap) (rights : UInt8)
    (s : Nat) (x : Ref Φ W) (k : Code Φ W) : Code Φ W :=
  .specCapCheck p.expectedBank rights zz (get c)
    (.specCapCheck s rights zz (get c) (bounds p x k))

@[expose] def CapSandboxMembrane (p : CapPolicy) (h : MachineStepSemantics Code) :
    MachineStepSemantics Code :=
  { h with
    load := fun c s x => protect p c p.readRights s x (h.load c s x)
    store := fun c s x v j => protect p c p.writeRights s x (h.store c s x v j) }

/-- Stage a higher-order domain separator for each write with the live NbE
evaluator. Dynamic addresses and values remain object expressions. -/
@[expose] def eventTagHoM (kind : Word) (dest : Nat) :
    HoMTerm stdAlgSig [] [] .mWord64 :=
  .app (.app (.lam (dom := .mWord64) (.lam (dom := .mWord64)
    (.mixWord64 (.var (.there .here)) (.var .here)))) (.litWord64 kind))
    (.litWord64 (BitVec.ofNat 64 dest))

@[expose] def mix (j x : E Φ W) : E Φ W :=
  .bvBin .add zz (.bvBin .bitXor zz j x) (lit 0x9e3779b97f4a7c15)

@[expose] def tagged (j : E Φ W) (kind : Word) (dest : Nat) : E Φ W :=
  mix j (lit (evalHoM .nil (eventTagHoM kind dest)))

/-- The StateT update is sequenced *after* the delegated effect, so a denied
write cannot produce a journal entry. Each update has a fresh result binder. -/
@[expose] def PersistTranscriptJournal (h : MachineStepSemantics Code) :
    MachineStepSemantics Code :=
  { h with
    register := fun r v j => join (h.register r v j)
      (give (mix (tagged (get top) 1 r) (get (.there v))))
    store := fun c s x v j => join (h.store c s x v j)
      (give (mix (mix (tagged (get top) 2 s) (get (.there x))) (get (.there v)))) }

@[expose] def handlers (p : CapPolicy) : MachineStepSemantics Code :=
  PersistTranscriptJournal (CapSandboxMembrane p base)

namespace MachineTableStepInterp

variable (h : MachineStepSemantics Code)

@[expose] def operand {Φ : Ctx} (f : Frame Φ) : Operand → Code Φ W
  | .reg r => h.readReg r
  | .pc => give (get f.pc)
  | .const w => give (lit w)
  | .bvar i => give (slot f.slots i)
  | .un op x => join (operand f x) (give (.bvBin .add zz (get top) (lit op)))
  | .bin op x y => join (operand f x) (join (operand f.wk y)
      (give (.bvBin op zz (get (.there top)) (get top))))
  | .select op x y t e => join (operand f x) (join (operand f.wk y)
      (branch (cmp op (get (.there top)) (get top))
        (operand f.wk.wk t) (operand f.wk.wk e)))

@[expose] def guard {Φ : Ctx} (f : Frame Φ) : Guard → Code Φ .bool
  | .litBool v => give (.litBool v unused)
  | .cmp op x y => join (operand h f x) (join (operand h f.wk y)
      (give (cmp op (get (.there top)) (get top))))
  | .pnot x => join (guard f x)
      (branch (get top) (give (.litBool false unused)) (give (.litBool true unused)))
  | .pand x y => join (guard f x)
      (branch (get top) (guard f.wk y) (give (.litBool false unused)))
  | .por x y => join (guard f x)
      (branch (get top) (give (.litBool true unused)) (guard f.wk y))

end MachineTableStepInterp

/-- Read out a component in a local Δ. No linear binding escapes a projection. -/
@[expose] def left (x : Ref Φ (.prod a b)) : Code Φ a :=
  .letPair .linExact .zero (by decide) (by decide) zz (get x)
    (.ret (Nat.le_refl 0) (.deltaVar (.here (by decide) rfl (.cons rfl unused))))

@[expose] def right (x : Ref Φ (.prod a b)) : Code Φ b :=
  .letPair .zero .linExact (by decide) (by decide) zz (get x)
    (.ret (Nat.le_refl 0) (.deltaVar (.there rfl (.here (by decide) rfl unused))))

@[expose] def batch : List (Nat × Ref Φ W) → RegWriteBatch stdAlgSig Φ Z
  | [] => .nil unused
  | (r, x) :: xs => .cons r zz (get x) (batch xs)

@[expose] def Frame.addWrite (f : Frame Φ) (r : Nat) : Frame (Under W (Under W Φ)) :=
  { f.wk.wk with pending := (r, .there top) :: f.wk.wk.pending, journal := top }

@[expose] def Frame.afterStore (f : Frame Φ) : Frame (Under W (Under W (Under W Φ))) :=
  { f.wk.wk.wk with journal := top }

namespace MachineTableStepInterp

variable (h : MachineStepSemantics Code)

@[expose] def stop : Code Φ ExitTy :=
  .specCapCheck 1 0 zz (.litCap ⟨0, 0, 0, 0, 0⟩ unused)
    (give (.pair zz (.litBool false unused) (.pair zz (lit 0) (lit 0))))

@[expose] def finish (f : Frame Φ) (live updatePc : Bool) : Code Φ ExitTy :=
  .parCommit zz zz (batch f.pending.reverse)
    (if updatePc then some (.wordToAddr (get f.pc)) else none) (fun _ => unused)
    (give (.pair zz (.litBool live unused) (.pair zz (get f.pc) (get f.journal))))

@[expose] def transfer (f : Frame Φ) (live : Bool) (t : Operand) : Code Φ ExitTy :=
  join (operand h f t) (finish { f.wk with pc := top } live true)

@[expose] def control (f : Frame Φ) : Control → Code Φ ExitTy
  | .jump t => transfer h f true t
  | .envCall _ t => transfer h f false t
  | .halt _ => finish f false false
  | .fault _ => stop

@[expose] def writes {Φ : Ctx} (f : Frame Φ) (next : Control) : Writes → Code Φ ExitTy
  | [] => control h f next
  | (r, v) :: ws => join (operand h f v)
      (join (h.register r top (.there f.journal)) (writes (f.addWrite r) next ws))

@[expose] def stores {Φ : Ctx} (f : Frame Φ) (ws : Writes) (next : Control) : Stores → Code Φ ExitTy
  | [] => writes h f next ws
  | (s, x, v) :: ss => join (operand h f x) (join (operand h f.wk v)
      (join (h.store f.wk.wk.cap s (.there top) top f.wk.wk.journal)
        (stores f.afterStore ws next ss)))

/-- The memory meter is charged by Core per access. The table's fixed costs
belong to scheduling and are accounted for separately in the refinement below. -/
@[expose] def region {Φ : Ctx} (f : Frame Φ) : Region → Code Φ ExitTy
  | .letVal _ x k => join (operand h f x) (region f.push k)
  | .letLoad _ s x k => join (operand h f x)
      (join (h.load (.there f.cap) s top) (region f.wk.push k))
  | .specCapCheck g k => join (guard h f g) (branch (get top) (region f.wk k) stop)
  | .gammaMux g t e => join (guard h f g) (branch (get top) (region f.wk t) (region f.wk e))
  | .commit ws ss _ next => stores h f ws next ss

/-- One SOP return point. A halt or environment exit bypasses the suffix,
and a trap bypasses even the seal. Only the live arm gets the suffix. -/
@[expose] def program {Φ : Ctx} (c : Ref Φ .cap) (pc j : Ref Φ W) : List Region → Code Φ W
  | [] => give (get j)
  | r :: rs =>
    join (region h ⟨c, pc, j, [], []⟩ r)
      (join (left (a := .bool) (b := .prod W W) top)
        (join (right (a := .bool) (b := .prod W W) (.there top))
          (join (left (a := W) (b := W) top)
            (join (right (a := W) (b := W) (.there top))
              (branch (get (.there (.there (.there top))))
                (program (.there (.there (.there (.there (.there c))))) (.there top) top rs)
                (give (get top)))))))

end MachineTableStepInterp

open MachineTableStepInterp

abbrev turtlePhiCtx : Ctx := [(.cap, .pub), (W, .pub), (W, .pub)]

@[expose] def inputs (c : CapVal) (pc j : Word) : PhiEnv turtlePhiCtx :=
  .cons c (.cons pc (.cons j .nil))

/-- Commit the pair (lease, journal) and consume the committed cell exactly once. -/
@[expose] def HidingCommitCut (p : CapPolicy) (j : Ref Φ W) :
    Term stdAlgSig Φ L 0 0 (.prod W W) .pub :=
  .shiftCommit .blindedTwoParty p.commitTagWord .linExact (by decide)
    (splitLinZeroToken stdAlgSig 0)
    (.pair (splitLinZeroToken stdAlgSig 0) (.deltaVar (linTokenDeltaVar stdAlgSig 0)) (get j))
    (.ret (Nat.le_refl 0) (.readCommitted (.deltaVar (.here (by decide) rfl unused))))

@[expose] def collapseMetaTurtle4 (p : CapPolicy) (prog : List Region) :
    Term stdAlgSig turtlePhiCtx L 0 0 (.prod W W) .pub :=
  .letPhi (splitZeroLinToken stdAlgSig 0)
    (program (handlers p) top (.there top) (.there (.there top)) prog)
    (HidingCommitCut p top)


/-! ## Operational reference and compositional evaluation laws -/

abbrev Result (α : Type) := StepOutcome α × StepObs
abbrev Exit := Bool × Word × Word
variable {α β : Type}

@[expose] def ok (v : α) (st : MachineState) : Result α := (.ok v st, StepObs.empty)
@[expose] def trap (r : TrapReason) (st : MachineState) : Result α :=
  (.trapped r st, StepObs.empty)

@[expose] def seq (x : Result α) (k : α → MachineState → Result β) : Result β :=
  match x with
  | (.trapped r s, o) => (.trapped r s, o)
  | (.ok v s, o) =>
    let y := k v s
    (y.1, StepObs.append o y.2)

private theorem empty_l (o : StepObs) : StepObs.append StepObs.empty o = o := by
  cases o
  simp [StepObs.append, StepObs.empty, Prelude.StepObs.append, Prelude.StepObs.empty]

private theorem seq_ok (x : α) (st : MachineState) (k : α → MachineState → Result β) :
    seq (ok x st) k = k x st := by
  simp only [seq, ok, empty_l]

@[expose] def extend (φ : PhiEnv Φ) (x : a.denote) : PhiEnv (Under a Φ) :=
  .cons x φ

@[expose] def run (φ : PhiEnv Φ) (st : MachineState) (t : Code Φ a) : Result a.denote :=
  evalSem φ erased st t

private theorem run_join (φ : PhiEnv Φ) (st : MachineState)
    (x : Code Φ a) (k : Code (Under a Φ) b) :
    run φ st (join x k) = seq (run φ st x) (fun v s => run (extend φ v) s k) := by
  unfold run join
  rw [evalSem]
  rw [show splitDeltaEnv zz erased = (erased, erased) from rfl]
  dsimp only
  cases evalSem φ erased st x with
  | mk out obs => cases out <;> rfl

private theorem run_give (φ : PhiEnv Φ) (st : MachineState) (x : E Φ a) :
    run φ st (give x) = ok (evalExpr φ erased x) st := rfl

private def truth (x : Bool) : Bool := x

private theorem run_branch (φ : PhiEnv Φ) (st : MachineState) (c : E Φ .bool)
    (t e : Code Φ a) :
    run φ st (branch c t e) =
      if truth (evalExpr φ erased c) then run φ st t else run φ st e := by
  let z := if truth (evalExpr φ erased c) then run φ st t else run φ st e
  unfold run branch
  rw [evalSem, show splitDeltaEnv zz erased = (erased, erased) from rfl]
  change (match z with | (out, obs) => (out, StepObs.append StepObs.empty obs)) = z
  cases z
  simp only [empty_l]

private theorem read_get (φ : PhiEnv Φ) (v : Ref Φ a) :
    evalExpr φ erased (get v) = lookupPhi φ v := rfl

private theorem read_top (φ : PhiEnv Φ) (x : a.denote) :
    lookupPhi (extend (a := a) φ x) top = x := rfl

private theorem read_old (φ : PhiEnv Φ) (x : a.denote) (v : Ref Φ b) :
    lookupPhi (extend (a := a) φ x) (.there v) = lookupPhi φ v := rfl

@[expose] def slots (φ : PhiEnv Φ) (f : Frame Φ) : List W.denote :=
  f.slots.map (lookupPhi φ)

@[expose] def pending (φ : PhiEnv Φ) (f : Frame Φ) : List (Nat × W.denote) :=
  f.pending.map (fun p : Nat × Ref Φ W => (p.1, lookupPhi φ p.2))

private theorem slots_wk (φ : PhiEnv Φ) (f : Frame Φ) (x : a.denote) :
    slots (extend (a := a) φ x) f.wk = slots φ f := by
  simp only [slots, Frame.wk, List.map_map, Function.comp_def, read_old]

private theorem pending_wk (φ : PhiEnv Φ) (f : Frame Φ) (x : a.denote) :
    pending (extend (a := a) φ x) f.wk = pending φ f := by
  simp only [pending, Frame.wk, List.map_map, Function.comp_def, read_old]

private theorem read_slot (φ : PhiEnv Φ) (xs : List (Ref Φ W)) (i : Nat) :
    evalExpr φ erased (slot xs i) = listGetD (xs.map (lookupPhi φ)) i (0 : Word) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases i with
    | zero => rfl
    | succ n => exact ih n

@[expose] def snapshot (st : MachineState) (pc : Word) : word64MachineSig.Val :=
  ⟨pc, st.regs, st.mem, st.meter⟩

private theorem cmp_eval (φ : PhiEnv Φ) (rev : Bool) (x y : Ref Φ W) :
    evalExpr φ erased (cmp rev (get x) (get y)) =
      word64MachineSig.evalPred rev (lookupPhi φ x) (lookupPhi φ y) := by
  cases rev <;> rfl

private theorem read_bin (φ : PhiEnv Φ) (op : BvBinOp) (x y : E Φ W) :
    evalExpr φ erased (.bvBin op zz x y) =
      word64MachineSig.evalOp2 op (evalExpr φ erased x) (evalExpr φ erased y) := rfl

private theorem read_lit (φ : PhiEnv Φ) (w : Word) : evalExpr φ erased (lit w) = w := rfl

private theorem read_bool (φ : PhiEnv Φ) (v : Bool) :
    evalExpr φ erased (.litBool (sec := .pub) v unused) = v := rfl

private theorem run_operand (p : CapPolicy) (st : MachineState) (t : Operand)
    (f : Frame Φ) (φ : PhiEnv Φ) :
    run φ st (operand (handlers p) f t) =
      ok (α := W.denote) (evalTerm (snapshot st (lookupPhi φ f.pc)) (slots φ f) t) st := by
  induction t generalizing Φ with
  | reg => rfl
  | pc => rfl
  | const => rfl
  | bvar i => exact congrArg (fun x : Word => ok x st) (read_slot φ f.slots i)
  | un op x ih =>
    erw [operand, run_join, ih, seq_ok]
    rfl
  | bin op x y ix iy =>
    erw [operand, run_join, ix, seq_ok, run_join, iy, seq_ok, slots_wk]
    rfl
  | select op x y t e ix iy it ie =>
    erw [operand, run_join, ix, seq_ok, run_join, iy, seq_ok, run_branch, cmp_eval]
    erw [slots_wk, it, ie, slots_wk, slots_wk]
    simp only [evalTerm]
    exact (apply_ite (fun v => ok (α := W.denote) v st) _ _ _).symm

private theorem run_guard (p : CapPolicy) (st : MachineState) (g : Guard)
    (f : Frame Φ) (φ : PhiEnv Φ) :
    run φ st (MachineTableStepInterp.guard (handlers p) f g) =
      ok (α := (Ty.bool (Sig := stdAlgSig)).denote) (evalPred (snapshot st (lookupPhi φ f.pc)) (slots φ f) g) st := by
  induction g generalizing Φ with
  | litBool => rfl
  | cmp =>
    erw [MachineTableStepInterp.guard, run_join, run_operand, seq_ok, run_join, run_operand,
      seq_ok, slots_wk, run_give, cmp_eval]
    rfl
  | pnot x ih =>
    erw [MachineTableStepInterp.guard, run_join, ih, seq_ok, run_branch, read_get, read_top]
    simp only [evalPred]
    unfold truth
    cases evalPred (snapshot st (lookupPhi φ f.pc)) (slots φ f) x <;> rfl
  | pand x y ix iy | por x y ix iy =>
    erw [MachineTableStepInterp.guard, run_join, ix, seq_ok, run_branch, iy, slots_wk,
      read_get, read_top]
    simp only [evalPred]
    unfold truth
    cases evalPred (snapshot st (lookupPhi φ f.pc)) (slots φ f) x <;> rfl

@[expose] def allows (c : CapVal) (bank : Nat) (rights : UInt8) : Bool :=
  c.bankId == bank && u8And c.rightsBits rights == rights

@[expose] def inBounds (p : CapPolicy) (x : Word) : Bool :=
  !BitVec.ult p.lastByte 7 && !BitVec.ult x p.firstByte && !BitVec.ult (p.lastByte - 7) x

@[expose] def permitted (p : CapPolicy) (c : CapVal) (rights : UInt8)
    (s : Nat) (x : Word) : Bool :=
  allows c p.expectedBank rights && allows c s rights && inBounds p x

@[expose] def memObs (s : Nat) (x : Word) (write : Bool) : StepObs :=
  { StepObs.empty with memAccesses := [⟨s, x, 8, write⟩] }

@[expose] def regEvent (r : Nat) (v j : Word) : Word :=
  journalMix64 (journalMix64 j (journalMix64 1 (BitVec.ofNat 64 r))) v

@[expose] def storeEvent (s : Nat) (x v j : Word) : Word :=
  journalMix64 (journalMix64 (journalMix64 j (journalMix64 2 (BitVec.ofNat 64 s))) x) v

@[expose] def loadRef (p : CapPolicy) (c : CapVal) (st : MachineState)
    (s : Nat) (x : Word) : Result Word :=
  if permitted p c p.readRights s x then
    if st.meter == 0 then trap .outOfMeter st
    else (.ok (st.mem s x) { st with meter := st.meter - 1 }, memObs s x false)
  else trap .capFault st

@[expose] def storeRef (p : CapPolicy) (c : CapVal) (st : MachineState)
    (s : Nat) (x v j : Word) : Result Word :=
  if permitted p c p.writeRights s x then
    if st.meter == 0 then trap .outOfMeter st
    else (.ok (storeEvent s x v j)
      { st with meter := st.meter - 1, mem := writeCell st.mem s x v }, memObs s x true)
  else trap .capFault st

theorem eventTagHoM_sound (kind : Word) (dest : Nat) :
    evalHoM .nil (eventTagHoM kind dest) = journalMix64 kind (BitVec.ofNat 64 dest) ∧
    denoteHoM .nil (eventTagHoM kind dest) = journalMix64 kind (BitVec.ofNat 64 dest) :=
  ⟨rfl, rfl⟩

private theorem run_deny (φ : PhiEnv Φ) (st : MachineState) :
    run φ st deny = trap .capFault st := rfl

private theorem read_ult (φ : PhiEnv Φ) (x y : E Φ W) :
    truth (evalExpr φ erased (.bvUlt zz x y)) = BitVec.ult (evalExpr φ erased x) (evalExpr φ erased y) := rfl

private theorem run_protect (φ : PhiEnv Φ) (st : MachineState) (p : CapPolicy)
    (c : Ref Φ .cap) (rights : UInt8) (s : Nat) (x : Ref Φ W) (k : Code Φ W) :
    run φ st (protect p c rights s x k) =
      if permitted p (lookupPhi φ c) rights s (lookupPhi φ x) then run φ st k
      else trap .capFault st := by
  let a := lookupPhi φ x
  let cap := lookupPhi φ c
  change (if allows cap p.expectedBank rights then
           if allows cap s rights then run φ st (bounds p x k) else trap .capFault st
          else trap .capFault st) = _
  have hb : run φ st (bounds p x k) =
      if inBounds p a then run φ st k else trap .capFault st := by
    simp only [bounds, run_branch, run_deny, read_bool, read_ult, read_get, read_lit]
    change (if BitVec.ult p.lastByte 7 then trap .capFault st
      else if BitVec.ult a p.firstByte then trap .capFault st
      else if BitVec.ult (p.lastByte - 7) a then trap .capFault st else run φ st k) = _
    unfold inBounds
    cases BitVec.ult p.lastByte 7 <;> cases BitVec.ult a p.firstByte <;>
      cases BitVec.ult (p.lastByte - 7) a <;> rfl
  rw [hb]
  unfold permitted
  cases allows cap p.expectedBank rights <;> cases allows cap s rights <;> rfl

private theorem run_load (φ : PhiEnv Φ) (st : MachineState) (p : CapPolicy)
    (c : Ref Φ .cap) (s : Nat) (x : Ref Φ W) :
    run φ st ((handlers p).load c s x) =
      loadRef p (lookupPhi φ c) st s (lookupPhi φ x) := by
  change run φ st (protect p c p.readRights s x (base.load c s x)) = _
  rw [run_protect]
  unfold loadRef
  split
  · unfold run
    dsimp only [base]
    rw [evalSem]
    cases st.meter == 0 <;> rfl
  · rfl

private theorem eval_mix (φ : PhiEnv Φ) (j x : E Φ W) :
    evalExpr φ erased (mix j x) = journalMix64 (evalExpr φ erased j) (evalExpr φ erased x) := by
  erw [journalMix64_eq]
  rfl

private theorem run_register (φ : PhiEnv Φ) (st : MachineState) (p : CapPolicy)
    (r : Nat) (v j : Ref Φ W) :
    run φ st ((handlers p).register r v j) =
      ok (α := W.denote) (regEvent r (lookupPhi φ v) (lookupPhi φ j)) st := by
  change run φ st (join (give (get j))
    (give (mix (tagged (get top) 1 r) (get (.there v))))) = _
  erw [run_join, run_give, seq_ok, run_give]
  simp only [tagged, eval_mix]
  rfl

private theorem run_store (φ : PhiEnv Φ) (st : MachineState) (p : CapPolicy)
    (c : Ref Φ .cap) (s : Nat) (x v j : Ref Φ W) :
    run φ st ((handlers p).store c s x v j) =
      storeRef p (lookupPhi φ c) st s (lookupPhi φ x) (lookupPhi φ v) (lookupPhi φ j) := by
  change run φ st (join (protect p c p.writeRights s x (base.store c s x v j))
    (give (mix (mix (tagged (get top) 2 s) (get (.there x))) (get (.there v))))) = _
  rw [run_join, run_protect]
  unfold storeRef
  split
  · have step : run φ st (base.store c s x v j) =
        if st.meter == 0 then trap .outOfMeter st
        else (.ok (lookupPhi φ j)
          { st with mem := writeCell st.mem s (lookupPhi φ x) (lookupPhi φ v), meter := st.meter - 1 },
          memObs s (lookupPhi φ x) true) := by
      unfold run
      dsimp only [base]
      rw [evalSem]
      cases st.meter == 0 <;> rfl
    rw [step]
    split
    · rfl
    · dsimp only [seq]
      rw [run_give]
      simp only [tagged, eval_mix]
      rfl
  · rfl


/-- MachineTable evaluates a batch against one snapshot. Like Core we reject
conflicting destinations, even when both right hand sides happen to agree. -/
@[expose] def finishRef (st : MachineState) (ps : List (Nat × Word)) (pc j : Word)
    (live updatePc : Bool) : Result Exit :=
  if !(listNodupNat (ps.map Prod.fst)) then trap .duplicateWrite st
  else
    let regs := updateRegs word64MachineSig st.regs ps
    (.ok (live, pc, j) { st with regs := regs, pc := if updatePc then pc else st.pc },
      { StepObs.empty with pcTrace := if updatePc then [pc] else [] })

@[expose] def controlRef (st : MachineState) (pc : Word) (env : List Word)
    (ps : List (Nat × Word)) (j : Word) : Control → Result Exit
  | .jump t => finishRef st ps (evalTerm (snapshot st pc) env t) j true true
  | .envCall _ t => finishRef st ps (evalTerm (snapshot st pc) env t) j false true
  | .halt _ => finishRef st ps pc j false false
  | .fault _ => trap .capFault st

@[expose] def writeValues (v : word64MachineSig.Val) (env : List Word) (ws : Writes) :
    List (Nat × Word) := ws.map fun w => (w.1, evalTerm v env w.2)

@[expose] def logWrites (j : Word) (ps : List (Nat × Word)) : Word :=
  ps.foldl (fun a p => regEvent p.1 p.2 a) j

@[expose] def writesRef (st : MachineState) (pc : Word) (env : List Word)
    (ps : List (Nat × Word)) (j : Word) (next : Control) (ws : Writes) : Result Exit :=
  let batchVals := writeValues (snapshot st pc) env ws
  controlRef st pc env (ps.reverse ++ batchVals) (logWrites j batchVals) next

@[expose] def storesRef (p : CapPolicy) (c : CapVal) (pc : Word) (env : List Word)
    (ps : List (Nat × Word)) (ws : Writes) (next : Control) :
    Stores → Word → MachineState → Result Exit
  | [], j, st => writesRef st pc env ps j next ws
  | (s, a, x) :: ss, j, st =>
    let v := snapshot st pc
    seq (storeRef p c st s (evalTerm v env a) (evalTerm v env x) j)
      (storesRef p c pc env ps ws next ss)

@[expose] def regionRef (p : CapPolicy) (c : CapVal) (pc j : Word)
    (ps : List (Nat × Word)) : Region → List Word → MachineState → Result Exit
  | .letVal _ x k, env, st =>
    regionRef p c pc j ps k (evalTerm (snapshot st pc) env x :: env) st
  | .letLoad _ s x k, env, st =>
    seq (loadRef p c st s (evalTerm (snapshot st pc) env x))
      (fun w => regionRef p c pc j ps k (w :: env))
  | .specCapCheck g k, env, st =>
    if evalPred (snapshot st pc) env g then regionRef p c pc j ps k env st
    else trap .capFault st
  | .gammaMux g t e, env, st =>
    if evalPred (snapshot st pc) env g then regionRef p c pc j ps t env st
    else regionRef p c pc j ps e env st
  | .commit ws ss _ next, env, st => storesRef p c pc env ps ws next ss j st

@[expose] def programRef (p : CapPolicy) (c : CapVal) :
    List Region → Word → Word → MachineState → Result Word
  | [], _, j, st => ok j st
  | r :: rs, pc, j, st =>
    seq (regionRef p c pc j [] r [] st)
      (fun e s => if e.1 then programRef p c rs e.2.1 e.2.2 s else ok e.2.2 s)

@[expose] def sealRef (p : CapPolicy) (lease j : Word) (st : MachineState) : Result (Word × Word) :=
  let payload := (Ty.prod W W).encodeWords (lease, j)
  let ws := st.blindCommit p.commitTagWord 0 .blindedTwoParty payload (st.padTape st.blindNonce)
  (.ok (lease, j) { st with transcript := st.transcript ++ ws, blindNonce := st.blindNonce + 1 },
    { StepObs.empty with transcriptCount := ws.length })

@[expose] def specMetaTurtle4 (p : CapPolicy) (prog : List Region) (c : CapVal)
    (lease j : Word) (st : MachineState) : Result (Word × Word) :=
  seq (programRef p c prog st.pc j st) (sealRef p lease)

private theorem apply_updates (rs : Nat → Word) (ps : List (Nat × Word)) :
    applyRegUpdates rs ps = updateRegs word64MachineSig rs ps := by
  induction ps with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨r, v⟩ := hd
    rw [applyRegUpdates, ih]
    rfl

private theorem batch_ids (xs : List (Nat × Ref Φ W)) :
    regWriteIds (batch xs) = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    cases hd
    simp only [batch, regWriteIds, ih, List.map]

private theorem batch_vals (φ : PhiEnv Φ) (xs : List (Nat × Ref Φ W)) :
    evalRegWriteBatch φ erased (batch xs) =
      xs.map (fun p : Nat × Ref Φ W => (p.1, lookupPhi φ p.2)) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    cases hd
    rw [batch, evalRegWriteBatch, show splitDeltaEnv zz erased = (erased, erased) from rfl]
    exact congrArg (List.cons _) ih

private theorem run_finish (φ : PhiEnv Φ) (st : MachineState) (f : Frame Φ)
    (live updatePc : Bool) :
    run φ st (finish f live updatePc) =
      finishRef st (pending φ f).reverse (lookupPhi φ f.pc) (lookupPhi φ f.journal) live updatePc := by
  unfold run finish finishRef pending
  rw [evalSem, show splitDeltaEnv zz erased = (erased, erased) from rfl]
  dsimp only
  rw [show splitDeltaEnv zz erased = (erased, erased) from rfl]
  dsimp only
  erw [batch_ids, batch_vals, apply_updates]
  have ids : ((pending φ f).reverse.map Prod.fst) = f.pending.reverse.map Prod.fst := by
    simp only [pending, List.map_reverse, List.map_map, Function.comp_def]
  erw [ids]
  simp only [List.map_reverse]
  cases updatePc <;> split <;> rfl

private theorem run_control (φ : PhiEnv Φ) (st : MachineState) (f : Frame Φ)
    (p : CapPolicy) (n : Control) :
    run φ st (control (handlers p) f n) =
      controlRef st (lookupPhi φ f.pc) (slots φ f) (pending φ f).reverse
        (lookupPhi φ f.journal) n := by
  cases n with
  | halt => exact run_finish φ st f false false
  | fault => rfl
  | jump t | envCall _ t =>
    erw [MachineTableStepInterp.control, transfer, run_join, run_operand, seq_ok, run_finish]
    unfold pending
    simp only [Frame.wk, List.map_map, Function.comp_def]
    rfl

private theorem writesRef_cons (st : MachineState) (pc : Word) (env : List Word)
    (ps : List (Nat × Word)) (j : Word) (n : Control) (r : Nat) (x : Operand) (ws : Writes) :
    writesRef st pc env ps j n ((r, x) :: ws) =
      let v := evalTerm (snapshot st pc) env x
      writesRef st pc env ((r, v) :: ps) (regEvent r v j) n ws := by
  simp only [writesRef, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
    writeValues, List.map_cons, logWrites, List.foldl_cons]

private theorem run_writes (p : CapPolicy) (st : MachineState) (n : Control)
    (ws : Writes) (φ : PhiEnv Φ) (f : Frame Φ) :
    run φ st (writes (handlers p) f n ws) =
      writesRef st (lookupPhi φ f.pc) (slots φ f) (pending φ f)
        (lookupPhi φ f.journal) n ws := by
  induction ws generalizing Φ with
  | nil =>
    simp only [writes, writesRef, writeValues, List.map, List.append_nil, logWrites,
      run_control]
    rfl
  | cons hd tl ih =>
    obtain ⟨r, x⟩ := hd
    erw [writes, run_join, run_operand, seq_ok, run_join, run_register, seq_ok, ih, writesRef_cons]
    simp only [Frame.addWrite, Frame.wk, slots, pending, List.map_map, Function.comp_def,
      List.map_cons]
    rfl

private theorem run_stores (p : CapPolicy) (ws : Writes) (n : Control)
    (ss : Stores) (φ : PhiEnv Φ) (st : MachineState) (f : Frame Φ) :
    run φ st (stores (handlers p) f ws n ss) =
      storesRef p (lookupPhi φ f.cap) (lookupPhi φ f.pc) (slots φ f) (pending φ f)
        ws n ss (lookupPhi φ f.journal) st := by
  induction ss generalizing Φ st with
  | nil => exact run_writes p st n ws φ f
  | cons hd tl ih =>
    obtain ⟨s, a, x⟩ := hd
    erw [stores, run_join, run_operand, seq_ok, run_join, run_operand, seq_ok,
      slots_wk, run_join, run_store]
    erw [storesRef]
    apply congrArg (seq _)
    funext j st'
    erw [ih]
    simp only [Frame.afterStore, Frame.wk, slots, pending, List.map_map, Function.comp_def]
    rfl


private theorem run_region (p : CapPolicy) (r : Region)
    (φ : PhiEnv Φ) (st : MachineState) (f : Frame Φ) :
    run φ st (region (handlers p) f r) =
      regionRef p (lookupPhi φ f.cap) (lookupPhi φ f.pc) (lookupPhi φ f.journal)
        (pending φ f) r (slots φ f) st := by
  induction r generalizing Φ st with
  | commit => exact run_stores p _ _ _ φ st f
  | letVal _ _ _ ih =>
    erw [region, run_join, run_operand, seq_ok, ih, regionRef]
    simp only [Frame.push, Frame.wk, slots, pending, List.map_cons, List.map_map, Function.comp_def]
    rfl
  | letLoad _ _ _ _ ih =>
    erw [region, run_join, run_operand, seq_ok, run_join, run_load, regionRef]
    apply congrArg (seq _)
    funext v s
    erw [ih]
    simp only [Frame.push, Frame.wk, slots, pending, List.map_cons, List.map_map, Function.comp_def]
    rfl
  | specCapCheck _ _ ih =>
    erw [region, run_join, run_guard, seq_ok, run_branch, read_get, read_top, ih, slots_wk,
      pending_wk, regionRef]
    rfl
  | gammaMux _ _ _ it ie =>
    erw [region, run_join, run_guard, seq_ok, run_branch, read_get, read_top, it, ie,
      slots_wk, pending_wk, regionRef]
    rfl

private theorem run_left (φ : PhiEnv Φ) (st : MachineState) (x : Ref Φ (.prod a b)) :
    run φ st (left x) = ok (α := a.denote) (lookupPhi φ x).1 st := rfl

private theorem run_right (φ : PhiEnv Φ) (st : MachineState) (x : Ref Φ (.prod a b)) :
    run φ st (right x) = ok (α := b.denote) (lookupPhi φ x).2 st := rfl

private theorem run_program (p : CapPolicy) (prog : List Region) (φ : PhiEnv Φ)
    (c : Ref Φ .cap) (pc j : Ref Φ W) (st : MachineState) :
    run φ st (program (handlers p) c pc j prog) =
      programRef p (lookupPhi φ c) prog (lookupPhi φ pc) (lookupPhi φ j) st := by
  induction prog generalizing Φ st with
  | nil => rfl
  | cons r rs ih =>
    erw [program, run_join, run_region, programRef]
    apply congrArg (seq _)
    funext e s
    erw [run_join, run_left, seq_ok, run_join, run_right, seq_ok, run_join, run_left, seq_ok,
      run_join, run_right, seq_ok, run_branch, ih]
    rfl

private theorem run_seal (p : CapPolicy) (φ : PhiEnv Φ) (j : Ref Φ W) (lease : Word)
    (st : MachineState) :
    evalSem φ (mkLinTokenDeltaEnv stdAlgSig 0 lease) st (HidingCommitCut p j) =
      sealRef p lease (lookupPhi φ j) st := by
  unfold HidingCommitCut sealRef
  rw [evalSem]
  rfl

/-- Exact equality includes the complete machine state on success *and* failure,
ordered access and PC observations, the pad index, and the blinded transcript. -/
theorem towerCollapse_sound (p : CapPolicy) (prog : List Region) (c : CapVal)
    (lease j : Word) (st : MachineState) :
    evalSem (inputs c st.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease) st
      (collapseMetaTurtle4 p prog) = specMetaTurtle4 p prog c lease j st := by
  unfold collapseMetaTurtle4 specMetaTurtle4
  rw [evalSem, show splitDeltaEnv (splitZeroLinToken stdAlgSig 0)
    (mkLinTokenDeltaEnv stdAlgSig 0 lease) = (erased, mkLinTokenDeltaEnv stdAlgSig 0 lease) from rfl]
  dsimp only
  have h : run (inputs c st.pc j) st
      (program (handlers p) top (.there top) (.there (.there top)) prog) =
        programRef p c prog st.pc j st :=
    run_program p prog (inputs c st.pc j) top (.there top) (.there (.there top)) st
  unfold run at h
  rw [h]
  cases programRef p c prog st.pc j st with
  | mk out obs =>
    cases out with
    | trapped => rfl
    | ok v s =>
      dsimp only [seq]
      rw [run_seal]
      rfl


/-! ## Static size and sharing

Each source constructor pays a fixed number of Term constructors. Both arms
are counted, as are every operand, predicate and batch entry. Counting only
the length of the schedule would miss arbitrarily large individual regions.
The grade proofs, de Bruijn indices, literals and expression payloads are not
Term nodes. Core has no function sort. We conservatively count even parked
and resumed cuts as closure sites.
-/

structure Weights where
  node : Nat := 0
  loop : Nat := 0
  closure : Nat := 0
  blind : Nat := 0

@[expose] def measure (w : Weights) {Φ : Ctx} {Δ : LinCtx stdAlgSig}
    {i o : Nat} {a : SortTy} {s : SecrecyLabel} : Term stdAlgSig Φ Δ i o a s → Nat
  | .ret .. => w.node
  | .letNeed _ _ _ _ k => w.node + measure w k
  | .letPhi _ x k => w.node + measure w x + measure w k
  | .letPair _ _ _ _ _ _ k => w.node + measure w k
  | .shiftCommit h _ _ _ _ _ k =>
    w.node + (if h == .blindedTwoParty then w.blind else 0) + measure w k
  | .squeezeChallenge _ _ _ k => w.node + measure w k
  | .readReg _ _ _ k => w.node + measure w k
  | .readPc _ _ k => w.node + measure w k
  | .memLoad _ _ _ _ _ _ k => w.node + measure w k
  | .memStore _ _ _ _ _ _ k => w.node + measure w k
  | .specCapCheck _ _ _ _ k => w.node + measure w k
  | .parCommit _ _ _ _ _ k => w.node + measure w k
  | .gammaMux _ _ t e => w.node + measure w t + measure w e
  | .thetaLoop _ _ _ t k => w.node + w.loop + measure w t + measure w k
  | .bridgeCut _ _ _ _ _ _ _ _ k => w.node + measure w k
  | .parkCut .. => w.node + w.closure
  | .fillCut _ _ _ _ _ _ _ _ k => w.node + w.closure + measure w k

abbrev termNodes := @measure { node := 1 }
abbrev countBlindedCommits := @measure { blind := 1 }
abbrev countDispatchLoops := @measure { loop := 1 }
abbrev countRuntimeClosures := @measure { closure := 1 }

@[expose] def operandCost : Operand → Nat
  | .reg _ => 2
  | .pc | .const _ | .bvar _ => 1
  | .un _ x => 2 + operandCost x
  | .bin _ x y => 3 + operandCost x + operandCost y
  | .select _ x y t e => 3 + operandCost x + operandCost y + operandCost t + operandCost e

@[expose] def guardCost : Guard → Nat
  | .litBool _ => 1
  | .cmp _ x y => 3 + operandCost x + operandCost y
  | .pnot x => 4 + guardCost x
  | .pand x y | .por x y => 3 + guardCost x + guardCost y

@[expose] def transferCost : Control → Nat
  | .jump t | .envCall _ t => 3 + operandCost t
  | .halt _ | .fault _ => 2

@[expose] def writeCost : Writes → Nat
  | [] => 0
  | (_, x) :: xs => 5 + operandCost x + writeCost xs

@[expose] def storeCost : Stores → Nat
  | [] => 0
  | (_, x, v) :: xs => 18 + operandCost x + operandCost v + storeCost xs

@[expose] def regionCost : Region → Nat
  | .letVal _ x k => 1 + operandCost x + regionCost k
  | .letLoad _ _ x k => 15 + operandCost x + regionCost k
  | .specCapCheck g k => 4 + guardCost g + regionCost k
  | .gammaMux g t e => 2 + guardCost g + regionCost t + regionCost e
  | .commit ws ss _ n => writeCost ws + storeCost ss + transferCost n

variable (w : Weights) (p : CapPolicy)

private theorem measure_operand (x : Operand) (f : Frame Φ) :
    measure w (operand (handlers p) f x) = w.node * operandCost x := by
  induction x generalizing Φ with
  | reg => change w.node + w.node = w.node * 2; omega
  | pc | const | bvar => exact (Nat.mul_one w.node).symm
  | un _ _ ih =>
    simp only [operand, join, give, measure, ih, operandCost, Nat.mul_add]; omega
  | bin _ _ _ ix iy =>
    simp only [operand, join, give, measure, ix, iy, operandCost, Nat.mul_add]; omega
  | select _ _ _ _ _ ix iy it ie =>
    simp only [operand, join, branch, measure, ix, iy, it, ie, operandCost, Nat.mul_add]; omega

private theorem measure_guard (x : Guard) (f : Frame Φ) :
    measure w (MachineTableStepInterp.guard (handlers p) f x) = w.node * guardCost x := by
  induction x generalizing Φ with
  | litBool => exact (Nat.mul_one w.node).symm
  | cmp =>
    simp only [MachineTableStepInterp.guard, join, give, measure, measure_operand, guardCost,
      Nat.mul_add]; omega
  | pnot _ ih =>
    simp only [MachineTableStepInterp.guard, join, give, branch, measure, ih, guardCost,
      Nat.mul_add]; omega
  | pand _ _ ix iy | por _ _ ix iy =>
    simp only [MachineTableStepInterp.guard, join, give, branch, measure, ix, iy, guardCost,
      Nat.mul_add]; omega

private theorem measure_control (n : Control) (f : Frame Φ) :
    measure w (MachineTableStepInterp.control (handlers p) f n) = w.node * transferCost n := by
  cases n with
  | jump | envCall =>
    simp only [MachineTableStepInterp.control, transfer, join, finish, give, measure,
      measure_operand, transferCost, Nat.mul_add]; omega
  | halt | fault => change w.node + w.node = w.node * 2; omega

private theorem measure_writes (n : Control) (ws : Writes) (f : Frame Φ) :
    measure w (writes (handlers p) f n ws) = w.node * (writeCost ws + transferCost n) := by
  induction ws generalizing Φ with
  | nil => simp only [writes, measure_control, writeCost, Nat.zero_add]
  | cons a xs ih =>
    obtain ⟨r, x⟩ := a
    have reg : ∀ {Ψ} (v j : Ref Ψ W),
        measure w ((handlers p).register r v j) = w.node + w.node + w.node := fun _ _ => rfl
    simp only [writes, join, measure, measure_operand, ih, reg, writeCost, Nat.mul_add]; omega

private theorem measure_store (c : Ref Φ .cap) (s : Nat) (x v j : Ref Φ W) :
    measure w ((handlers p).store c s x v j) = w.node * 15 := by
  simp only [handlers, PersistTranscriptJournal, CapSandboxMembrane, base, protect, bounds,
    branch, deny, join, give, measure]
  omega

private theorem measure_stores (n : Control) (ws : Writes) (ss : Stores) (f : Frame Φ) :
    measure w (stores (handlers p) f ws n ss) =
      w.node * (writeCost ws + storeCost ss + transferCost n) := by
  induction ss generalizing Φ with
  | nil => simp only [stores, measure_writes, storeCost, Nat.add_zero]
  | cons a xs ih =>
    obtain ⟨s, x, y⟩ := a
    simp only [stores, join, measure, measure_operand, ih, measure_store, storeCost, Nat.mul_add]
    omega

private theorem measure_load (c : Ref Φ .cap) (s : Nat) (x : Ref Φ W) :
    measure w ((handlers p).load c s x) = w.node * 13 := by
  simp only [handlers, PersistTranscriptJournal, CapSandboxMembrane, base, protect, bounds,
    branch, deny, give, measure]
  omega

private theorem measure_region (r : Region) (f : Frame Φ) :
    measure w (region (handlers p) f r) = w.node * regionCost r := by
  induction r generalizing Φ with
  | commit => exact measure_stores w p _ _ _ f
  | letVal _ _ _ ih =>
    simp only [region, join, measure, measure_operand, ih, regionCost, Nat.mul_add, Nat.mul_one]
  | letLoad _ _ _ _ ih =>
    simp only [region, join, measure, measure_operand, ih, regionCost, Nat.mul_add]
    erw [measure_load]
    omega
  | specCapCheck _ _ ih =>
    simp only [region, join, branch, stop, give, measure, measure_guard, ih, regionCost, Nat.mul_add]
    omega
  | gammaMux _ _ _ it ie =>
    simp only [region, join, branch, measure, measure_guard, it, ie, regionCost, Nat.mul_add]
    omega

private theorem measure_program (prog : List Region) (c : Ref Φ .cap) (pc j : Ref Φ W) :
    measure w (program (handlers p) c pc j prog) =
      w.node * (1 + 15 * prog.length + (prog.map regionCost).sum) := by
  induction prog generalizing Φ with
  | nil => simp only [program, give, measure, List.length_nil, List.map_nil, List.sum_nil,
      Nat.mul_zero, Nat.add_zero, Nat.mul_one]
  | cons r rs ih =>
    simp only [program, join, left, right, give, branch, measure, ih, measure_region,
      List.length_cons, List.map_cons, List.sum_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- Exact weighted source size. The suffix contributes its size once for any
number of sequential muxes. For regions of bounded size this is linear in length. -/
theorem towerCollapse_linear_size_and_single_commit (prog : List Region) :
    let t := collapseMetaTurtle4 p prog
    termNodes t = 4 + 15 * prog.length + (prog.map regionCost).sum ∧
    countRuntimeClosures t = 0 ∧ countDispatchLoops t = 0 ∧ countBlindedCommits t = 1 := by
  dsimp only [termNodes, countRuntimeClosures, countDispatchLoops, countBlindedCommits]
  simp only [collapseMetaTurtle4, HidingCommitCut, measure, measure_program,
    Nat.one_mul, Nat.zero_mul, Nat.zero_add, Nat.add_zero, beq_self_eq_true, ↓reduceIte, and_true]
  omega

end Aurora.Meta.TowerCollapse
end
