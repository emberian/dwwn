module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Lift.MachineTable.Step
public import Aurora.Meta.KripkeNbe

/-!
# Staging a scheduled machine table under a capability and journal handler

MachineTable supplies the syntax and entry-snapshot semantics. The object language
has no address-to-word coercion, so Φ receives the initial PC as a word. Each
step returns the new PC, the journal and a continuation bit. The next step is
generated once, outside *both* arms of every control-flow join (Kovács §3.5).

Memory has Core's word cells indexed by byte address and space. Distinct
keys do not alias even if the claimed byte spans overlap. The sandbox
authorizes one bank and an inclusive interval of bytes. Capabilities are ambient
in Φ, while the lease and the final committed cell are exact resources in Δ
(Wood, definitions 3–4). All intermediate register reads use linear binders. The journal
projection is unique. This is a rolling checksum, with no collision resistance
claim. The public result is available to the caller. Transcript hiding uses
the machine's blinder, which requires a provisioned private pad tape for
payload binding.

Use `collapseAddrMetaTurtle4` for residual blocks with `inputs c st.pc j`.
The caller supplies the architectural entry PC in Φ. The term checks it
and every subsequent entry address and requires a live jump at each step.
The unaddressed API is for explicit sequencing where a host exit terminates
the list successfully and no instruction addresses are available.
An explicit fault exits the sandbox through its fail-closed gate. Earlier
successful effects remain observable on a later Core trap.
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
abbrev word64MachineSig : MachineSig where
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
abbrev AddrRegion := Word × Region
abbrev AddrProgram := List AddrRegion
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
  loaded : ∀ {Φ}, Nat → Ref Φ W → Ref Φ W → Ref Φ W → M Φ W
  register : ∀ {Φ}, Nat → Ref Φ W → Ref Φ W → M Φ W

@[expose] def base : MachineStepSemantics Code where
  readReg r := .readReg r .linExact (by decide)
    (.ret (Nat.le_refl 0) (.deltaVar (.here (by decide) rfl unused)))
  load _ s x := .memLoad s .b8 .linExact (by decide) zz (.wordToAddr (get x))
    (.ret (Nat.le_refl 0) (.deltaVar (.here (by decide) rfl unused)))
  store _ s x v j := .memStore s .b8 zz zz (.wordToAddr (get x)) (get v) (give (get j))
  loaded _ _ _ j := give (get j)
  register _ _ j := give (get j)

/-- A failed comparison goes through the same architectural trap as denied rights.
The literal has bank zero and the gate requires bank one. -/
@[expose] def deny : Code Φ W :=
  .specCapCheck 1 0 zz (.litCap ⟨0, 0, 0, 0, 0⟩ unused) (give (lit 0))

/-- Test the last legal *start* before converting to an address. The first
guard excludes short ranges before using the subtracted upper bound. -/
@[expose] def bounds (p : CapPolicy) (x : Ref Φ W) (k : Code Φ W) : Code Φ W :=
  branch (.litBool (BitVec.ult p.lastByte 7) unused) deny
    (branch (.bvUlt zz (get x) (lit p.firstByte)) deny
      (branch (.bvUlt zz (lit (p.lastByte - 7)) (get x)) deny k))

/-- Specialize the two known bank identifiers *inside* a higher-order
boxed-code eliminator. The selected code still reads its runtime Φ and Δ. -/
@[expose] def bankGateHoM (same : Bool) (yes no : Code Φ W) :
    HoMTerm stdAlgSig Φ [] (.box Φ Z 0 0 W .pub) :=
  .app (.app (.lam (dom := .box Φ Z 0 0 W .pub) (.lam (dom := .box Φ Z 0 0 W .pub)
    (.iteBool (.litBool same) (.var (.there .here)) (.var .here))))
    (.boxQuote yes)) (.boxQuote no)

@[expose] def protect (p : CapPolicy) (c : Ref Φ .cap) (rights : UInt8)
    (s : Nat) (x : Ref Φ W) (k : Code Φ W) : Code Φ W :=
  let checked := bounds p x k
  evalHoM .nil (bankGateHoM (p.expectedBank == s)
    (.specCapCheck s rights zz (get c) checked)
    (.specCapCheck 1 0 zz (.litCap ⟨0, 0, 0, 0, 0⟩ unused) checked))

@[expose] def CapSandboxMembrane (p : CapPolicy) (h : MachineStepSemantics Code) :
    MachineStepSemantics Code :=
  { h with
    load := fun c s x => protect p c p.readRights s x (h.load c s x)
    store := fun c s x v j => protect p c p.writeRights s x (h.store c s x v j) }

/-- Apply a state handler and extract its new state at staging time. -/
@[expose] def runTagState : HoMTerm stdAlgSig [] []
    (.mArr (HoStateT .mWord64 .mUnit) (.mArr .mWord64 .mWord64)) :=
  .lam (.lam (.snd (.app (.var (.there .here)) (.var .here))))

/-- Stage the low limb of the destination with the live NbE evaluator. -/
@[expose] def eventTagHoM (kind : Word) (dest : Nat) :
    HoMTerm stdAlgSig [] [] .mWord64 :=
  .app (.app runTagState (.lam (.pair .litUnit
    (.mixWord64 (.var .here) (.litWord64 (BitVec.ofNat 64 dest)))))) (.litWord64 kind)

/-- Include all higher limbs of a natural destination, including a length
frame. Only a constant-size seed is spliced into the dynamic code. -/
@[expose] def highLimbs (dest : Nat) : Word :=
  let xs := natToWords (dest / 18446744073709551616)
  xs.foldl (fun a x => journalMix64 a x.toBitVec) (BitVec.ofNat 64 xs.length)

@[expose] def mix (j x : E Φ W) : E Φ W :=
  .bvBin .add zz (.bvBin .bitXor zz j x) (lit 0x9e3779b97f4a7c15)

@[expose] def tagged (j : E Φ W) (kind : Word) (dest : Nat) : E Φ W :=
  mix (mix j (lit kind)) (lit (evalHoM .nil (eventTagHoM (highLimbs dest) dest)))

/-- The StateT update is sequenced *after* the delegated effect, so a denied
write cannot produce a journal entry. Each update has a fresh result binder. -/
@[expose] def PersistTranscriptJournal (h : MachineStepSemantics Code) :
    MachineStepSemantics Code :=
  { h with
    loaded := fun s x v j => join (h.loaded s x v j)
      (give (mix (mix (tagged (get top) 3 s) (get (.there x))) (get (.there v))))
    register := fun r v j => join (h.register r v j)
      (give (mix (tagged (get top) 1 r) (get (.there v))))
    store := fun c s x v j => join (h.store c s x v j)
      (give (mix (mix (tagged (get top) 2 s) (get (.there x))) (get (.there v)))) }

@[expose] def handlers (p : CapPolicy) : MachineStepSemantics Code :=
  PersistTranscriptJournal (CapSandboxMembrane p base)


/-- The empty world is the *meta* closure. Each contextual box carries its
own object telescope, including its erased linear token. This lets a staged
let consume a result at a different telescope than its continuation. -/
abbrev Box (Φ : Ctx) (a : SortTy) := HoMTerm stdAlgSig [] [] (.box Φ Z 0 0 a .pub)

@[expose] def quoteCode (t : Code Φ a) : Box Φ a := .boxQuote t
@[expose] def bjoin (x : Box Φ a) (k : Box (Under a Φ) b)
    (share : a.mustBeExact = false := by rfl) : Box Φ b :=
  .boxLetPhi zz x k share
@[expose] def bbranch (c : E Φ .bool) (t e : Box Φ a) : Box Φ a :=
  .boxGammaMux zz c t e
@[expose] def lower (x : Box Φ a) : Code Φ a := evalHoM .nil x

theorem lower_eq (x : Box Φ a) : lower x = denoteHoM .nil .nil x :=
  evalHoM_rel x .nil .nil .nil .nil

theorem lower_quoteCode (t : Code Φ a) : lower (quoteCode t) = t := by
  rw [lower_eq]
  rfl

theorem lower_bjoin (x : Box Φ a) (k : Box (Under a Φ) b) (share : a.mustBeExact = false) :
    lower (bjoin x k share) = join (lower x) (lower k) := by
  rw [lower_eq, lower_eq, lower_eq]
  rfl

theorem lower_bbranch (c : E Φ .bool) (t e : Box Φ a) :
    lower (bbranch c t e) = branch c (lower t) (lower e) := by
  rw [lower_eq, lower_eq, lower_eq]
  rfl

namespace MachineTableStepInterp

variable (h : MachineStepSemantics Code)

@[expose] def operand {Φ : Ctx} (f : Frame Φ) : Operand → Box Φ W
  | .reg r => quoteCode (h.readReg r)
  | .pc => quoteCode (give (get f.pc))
  | .const w => quoteCode (give (lit w))
  | .bvar i => quoteCode (give (slot f.slots i))
  | .un op x => bjoin (operand f x) (quoteCode (give (.bvBin .add zz (get top) (lit op))))
  | .bin op x y => bjoin (operand f x) (bjoin (operand f.wk y)
      (quoteCode (give (.bvBin op zz (get (.there top)) (get top)))))
  | .select op x y t e => bjoin (operand f x) (bjoin (operand f.wk y)
      (bbranch (cmp op (get (.there top)) (get top))
        (operand f.wk.wk t) (operand f.wk.wk e)))

@[expose] def guard {Φ : Ctx} (f : Frame Φ) : Guard → Box Φ .bool
  | .litBool v => quoteCode (give (.litBool v unused))
  | .cmp op x y => bjoin (operand h f x) (bjoin (operand h f.wk y)
      (quoteCode (give (cmp op (get (.there top)) (get top)))))
  | .pnot x => bjoin (guard f x)
      (bbranch (get top) (quoteCode (give (.litBool false unused))) (quoteCode (give (.litBool true unused))))
  | .pand x y => bjoin (guard f x)
      (bbranch (get top) (guard f.wk y) (quoteCode (give (.litBool false unused))))
  | .por x y => bjoin (guard f x)
      (bbranch (get top) (quoteCode (give (.litBool true unused))) (guard f.wk y))

end MachineTableStepInterp

/-- Read out a component in a local Δ. No linear binding escapes a projection. -/
@[expose] def left (x : Ref Φ (.prod a b)) : Code Φ a :=
  .letPair .linExact .zero (by decide) (by decide) zz (get x)
    (.ret (Nat.le_refl 0) (.deltaVar (.here (by decide) rfl (.cons rfl unused))))

@[expose] def right (x : Ref Φ (.prod a b)) : Code Φ b :=
  .letPair .zero .uniq (by decide) (by decide) zz (get x)
    (.ret (Nat.le_refl 0) (.deltaVar (.there rfl (.here (by decide) rfl unused))))

@[expose] def batch : List (Nat × Ref Φ W) → RegWriteBatch stdAlgSig Φ Z
  | [] => .nil unused
  | (r, x) :: xs => .cons r zz (get x) (batch xs)

@[expose] def Frame.addWrite (f : Frame Φ) (r : Nat) : Frame (Under W (Under W Φ)) :=
  { f.wk.wk with pending := (r, .there top) :: f.wk.wk.pending, journal := top }

@[expose] def Frame.afterStore (f : Frame Φ) : Frame (Under W (Under W (Under W Φ))) :=
  { f.wk.wk.wk with journal := top }

@[expose] def Frame.afterLoad (f : Frame Φ) : Frame (Under W (Under W (Under W Φ))) :=
  { f.wk.push.wk with journal := top }

namespace MachineTableStepInterp

variable (h : MachineStepSemantics Code)

@[expose] def stop : Code Φ ExitTy :=
  .specCapCheck 1 0 zz (.litCap ⟨0, 0, 0, 0, 0⟩ unused)
    (give (.pair zz (.litBool false unused) (.pair zz (lit 0) (lit 0))))

@[expose] def finish (f : Frame Φ) (live updatePc : Bool) : Code Φ ExitTy :=
  .parCommit zz zz (batch f.pending.reverse)
    (if updatePc then some (.wordToAddr (get f.pc)) else none) (fun _ => unused)
    (give (.pair zz (.litBool live unused) (.pair zz (get f.pc) (get f.journal))))

@[expose] def transfer (f : Frame Φ) (live : Bool) (t : Operand) : Box Φ ExitTy :=
  bjoin (operand h f t) (quoteCode (finish { f.wk with pc := top } live true))

@[expose] def control (f : Frame Φ) : Control → Box Φ ExitTy
  | .jump t => transfer h f true t
  | .envCall _ t => transfer h f false t
  | .halt _ | .haltWord _ _ => quoteCode (finish f false false)
  | .fault _ => quoteCode stop

@[expose] def writes {Φ : Ctx} (f : Frame Φ) (next : Control) : Writes → Box Φ ExitTy
  | [] => control h f next
  | (r, v) :: ws => bjoin (operand h f v)
      (bjoin (quoteCode (h.register r top (.there f.journal))) (writes (f.addWrite r) next ws))

@[expose] def stores {Φ : Ctx} (f : Frame Φ) (ws : Writes) (next : Control) : Stores → Box Φ ExitTy
  | [] => writes h f next ws
  | (s, x, v) :: ss => bjoin (operand h f x) (bjoin (operand h f.wk v)
      (bjoin (quoteCode (h.store f.wk.wk.cap s (.there top) top f.wk.wk.journal))
        (stores f.afterStore ws next ss)))

/-- All intermediate bindings and control splits are deep contextual code.
The value read is in scope for its journal update only after a successful load. -/
@[expose] def region {Φ : Ctx} (f : Frame Φ) : Region → Box Φ ExitTy
  | .letVal _ x k => bjoin (operand h f x) (region f.push k)
  | .letLoad _ s x k => bjoin (operand h f x)
      (bjoin (quoteCode (h.load (.there f.cap) s top))
        (bjoin (quoteCode (h.loaded s (.there top) top f.wk.wk.journal))
          (region f.afterLoad k)))
  | .specCapCheck g k => bjoin (guard h f g) (bbranch (get top) (region f.wk k) (quoteCode stop))
  | .gammaMux g t e => bjoin (guard h f g) (bbranch (get top) (region f.wk t) (region f.wk e))
  | .commit ws ss _ next => stores h f ws next ss

/-- Only the journal, PC, live bit and original exit are retained across
the join. The intermediate pair is local to each pure projection. -/
abbrev ExitCtx (Φ : Ctx) := Under W (Under W (Under .bool (Under ExitTy Φ)))

@[expose] def joinExit (step : Code Φ ExitTy) (live stopped : Code (ExitCtx Φ) a) :
    Code Φ a :=
  join step
    (join (left (a := .bool) (b := .prod W W) top)
      (join (join (right (a := .bool) (b := .prod W W) (.there top))
        (left (a := W) (b := W) top))
        (join (join (right (a := .bool) (b := .prod W W) (.there (.there top)))
          (right (a := W) (b := W) top))
          (branch (get (.there (.there top))) live stopped))))

/-- A prefix is always compiled back in the entry context. The next region
is its sibling under one join, never a descendant of its internal binders. -/
@[expose] def initialExit (pc j : Ref Φ W) : Code Φ ExitTy :=
  give (.pair zz (.litBool true unused) (.pair zz (get pc) (get j)))

@[expose] def stepFrame (c : Ref Φ .cap) : Frame (ExitCtx Φ) :=
  ⟨.there (.there (.there (.there c))), .there top, top, [], []⟩

@[expose] def advance (c : Ref Φ .cap) (acc : Code Φ ExitTy) (r : Region) : Code Φ ExitTy :=
  joinExit acc (lower (region h (stepFrame c) r))
    (give (get (.there (.there (.there top)))))

/-- Unaddressed sequencing passes a stopped exit through untouched. -/
@[expose] def program (c : Ref Φ .cap) (pc j : Ref Φ W) (rs : List Region) : Code Φ W :=
  joinExit (rs.foldl (advance h c) (initialExit pc j)) (give (get top)) (give (get top))

/-- Both halves of a failed equality test deny access. -/
@[expose] def checkPc (pc : Ref Φ W) (expected : Word) (k : Code Φ ExitTy) : Code Φ ExitTy :=
  branch (.bvUlt zz (get pc) (lit expected)) stop
    (branch (.bvUlt zz (lit expected) (get pc)) stop k)

@[expose] def advanceAddr (c : Ref Φ .cap) (acc : Code Φ ExitTy) (x : AddrRegion) : Code Φ ExitTy :=
  joinExit acc (checkPc (.there top) x.1 (lower (region h (stepFrame c) x.2))) stop

@[expose] def addrProgram (c : Ref Φ .cap) (pc j : Ref Φ W) (rs : AddrProgram) : Code Φ W :=
  joinExit (rs.foldl (advanceAddr h c) (initialExit pc j)) (give (get top)) deny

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

@[expose] def sealProgram (p : CapPolicy) (body : Code turtlePhiCtx W) :
    Term stdAlgSig turtlePhiCtx L 0 0 (.prod W W) .pub :=
  .letPhi (splitZeroLinToken stdAlgSig 0) body (HidingCommitCut p top)

@[expose] def collapseMetaTurtle4 (p : CapPolicy) (prog : List Region) :
    Term stdAlgSig turtlePhiCtx L 0 0 (.prod W W) .pub :=
  sealProgram p (program (handlers p) top (.there top) (.there (.there top)) prog)

/-- Accept `ResidualBlock.steps` directly, keeping each expected PC. -/
@[expose] def collapseAddrMetaTurtle4 (p : CapPolicy) (prog : AddrProgram) :
    Term stdAlgSig turtlePhiCtx L 0 0 (.prod W W) .pub :=
  sealProgram p (addrProgram (handlers p) top (.there top) (.there (.there top)) prog)

end Aurora.Meta.TowerCollapse
end
