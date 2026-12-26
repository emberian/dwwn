module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.SkewBlockCfg.Transfer

/-! Checked schedules for a two-way control-flow join, a lock guard and
dynamic exits. All examples execute the same region runner as the transfer. -/

set_option autoImplicit false
set_option maxRecDepth 8192
@[expose] public section
namespace Aurora.Mounts.JauneEvmMount.SkewBlockCfg

open Aurora.Lift

/-- Discover one line up to a caller-selected instruction limit. A
nonliteral jump stays at the base cursor. PUSH payloads are skipped by width. -/
def scan (code : List UInt8) : Nat → Bool → Nat → List CancunOp
  | _, _, 0 => []
  | pc, literal, n+1 =>
    let op := decodeCancunAt code pc
    if branches op then if literal then [op] else []
    else if Pending.Continues op then
      op :: scan code (pc + cancunOpWidth op) (pushed op) n
    else []

theorem scan_checked (code : List UInt8) (pc n : Nat) (literal : Bool) :
    checkLine code pc literal (scan code pc literal n) = true := by
  induction n generalizing pc literal with
  | zero => rfl
  | succ n ih =>
    rw [scan]
    dsimp only
    split
    · rename_i jump
      split
      · rename_i pushedBefore
        simp only [checkLine, decide_true, jump, ↓reduceIte, pushedBefore,
          List.isEmpty_nil, Bool.and_true]
      · rfl
    · rename_i linear
      split
      · rw [checkLine, ite_eq_right linear, ih]
        simp only [decide_true, Bool.and_true]
      · rfl

def line (code : List UInt8) (pc n : Nat) : Block code :=
  let ops := scan code pc false n
  ⟨pc,ops,scan_checked code pc n false,stackEffect ops,rfl⟩

def compileDiamond (code : List UInt8) (head left right join : Nat × Nat) :
    Option (EvmSkewRegion code) :=
  let h := line code head.1 head.2
  let l := line code left.1 left.2
  let r := line code right.1 right.2
  let j := line code join.1 join.2
  if ok : diamondShape h l r j then some (.diamond h l r j ok) else none

namespace Examples

def branchCode : List UInt8 :=
  [0x5f,0x5c,0x60,10,0x57,0x60,2,0x60,13,0x56,0x5b,0x60,3,0x5b,0]

def diamond : EvmSkewRegion branchCode :=
  .diamond (line branchCode 0 4) (line branchCode 5 3)
    (line branchCode 10 2) (line branchCode 13 1) (by decide)

def frame (code : List UInt8) (gas : Nat) (src lock : EvmWord) : Metered :=
  ⟨startFrame code [] gas (fun k => if k == 0 then src else 0)
    (fun k => if k == 0 then lock else 0), 0, 0⟩

def branch (lock : EvmWord) : Cut :=
  evmSkewCfg (frame branchCode 200 0 lock) 9 [diamond]

theorem both_arms :
    (branch 0).used = 8 ∧ (branch 1).used = 7 ∧
    (branch 0).pending.pc = 14 ∧ (branch 1).pending.pc = 14 ∧
    (branch 0).pending.stack = [2] ∧ (branch 1).pending.stack = [3] ∧
    (branch 0).pending.gas = 70 ∧ (branch 1).pending.gas = 80 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The preceding guard checks the frame's entry lock before entering
the transfer. The rejected arm jumps around both writes and reverts. -/
def guardedCode : List UInt8 :=
  [0x5f,0x5c,0x60,23,0x57] ++ Transfer.code ++ [0x5b,0x5f,0x5f,0xfd]

def guardedRun (lock : EvmWord) : Result :=
  let s := frame guardedCode 50000 7 lock
  evmSkewTrace s 19 [.straight (line guardedCode 0 4), .straight (line guardedCode 5 5),
    .straight (line guardedCode 11 9)]

def guardCheck : Bool :=
  match guardedRun 0, guardedRun 1 with
  | (.halted ok 0, r), (.halted err 1, q) =>
    ok.gasRem == 22466 && r == 4800 && ok.world.storage 1 == 7 &&
    ok.world.tstorage 0 == 1 && ok.world.stack == [7,1] &&
    err.gasRem == 49880 && q == 0 && err.world.storage 0 == 7 &&
    err.world.storage 1 == 0 && err.world.tstorage 0 == 1
  | _, _ => false

def withExit (suffix : List UInt8) := Transfer.code.take 17 ++ suffix

def transferCut (suffix : List UInt8) (gas : Nat) (x : EvmWord) : Cut :=
  let code := withExit suffix
  evmSkewCfg (frame code gas x 0) 18 [.straight (line code 0 5), .straight (line code 6 10)]

def resumeTransfer (suffix : List UInt8) (gas : Nat) (x : EvmWord) : Result :=
  let c := transferCut suffix gas x
  exec (18 - c.used) c.pending.flush

def jumpCheck : Bool :=
  let suffix : List UInt8 := [0x56,0x5b,0x00]
  let c := transferCut suffix 50000 18
  c.used == 14 && c.pending.pc == 17 && c.pending.stack == [18,1] &&
  match resumeTransfer suffix 50000 18, resumeTransfer suffix 50000 19 with
  | (.halted ok 0, r), (.halted err _, q) =>
    ok.gasRem == 22572 && ok.world.stack == [1] && r == 4800 &&
    err.world.reverted && err.world.storage 0 == 19 && err.gasRem == 0 && q == 0
  | _, _ => false

def rollbackCheck : Bool :=
  let c := transferCut [0] 27418 7
  c.used == 13 && c.pending.pc == 16 && c.pending.gas == 99 &&
  c.pending.world.storage 1 == 7 && c.pending.world.tstorage 0 == 1 &&
  c.pending.refund == 4800 &&
  match resumeTransfer [0] 27418 7, resumeTransfer [0x5f,0x5f,0xfd] 50000 7 with
  | (.halted bad _, r), (.halted rev 1, q) =>
    bad.gasRem == 0 && rev.gasRem == 22577 && r == 0 && q == 0 &&
    [bad,rev].all (fun t => t.world.reverted && t.world.storage 0 == 7 &&
      t.world.storage 1 == 0 && t.world.tstorage 0 == 0 &&
      !t.world.warmSlots 0 && !t.world.warmSlots 1)
  | _, _ => false

def keccakCheck : Bool :=
  let code : List UInt8 := [0x62,0x61,0x62,0x63,0x5f,0x52,0x5f,0x51,0x60,3,0x60,29,0x20,0]
  let c := evmSkewCfg (frame code 58 0 0) 9 [.straight (line code 0 9)]
  match c.pending.portsRev with
  | [p] => c.used == 8 && c.pending.gas == 0 && c.pending.mem.activeSize == 32 &&
    p.bytes == [0x61,0x62,0x63] && p.base == 0 && p.words.length == 1 &&
    p.digest == 0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45#256 &&
    c.pending.stack == [p.digest,0x616263]
  | _ => false

/-- CALL and DELEGATECALL are invalid in the current single-frame mount.
Preserve their original bytes and the pre-call state for the base decoder. -/
def callBoundaryCheck : Bool :=
  ([0xf1,0xf4] : List UInt8).all fun b =>
    let code := [0x60,1,0x5f,0x5d,b]
    let s := frame code 1000 7 0
    let c := evmSkewCfg s 4 [.straight (line code 0 4)]
    c.used == 3 && c.pending.pc == 4 && c.pending.gas == 895 &&
    c.pending.world.tstorage 0 == 1 && c.pending.world.code.getD c.pending.pc 0 == b &&
    match exec 1 c.pending.flush with
    | (.halted t _, r) => t.world.reverted && t.gasRem == 0 && t.world.tstorage 0 == 0 && r == 0
    | _ => false

open Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384 in
def transferCheck : Bool :=
  let x := BitVec.ofNat 256 (2^255 + 7)
  let s := Transfer.inputFrame x
  let c := evmSkewCfg s 15 (Transfer.regions x)
  let claim := Transfer.expected x
  let publicInputs := Transfer.ports x claim
  let w := Transfer.witness x
  c.used == 14 && c.pending.pc == 17 && c.pending.gas == 22581 && c.pending.refund == 4800 &&
    Transfer.observe (exec 1 c.pending.flush) == some claim &&
    Transfer.observe (exec 15 s) == some claim &&
    Transfer.perOpcode.evalClear gf192RingModel publicInputs (Transfer.perOpcodeWitness x) &&
    Transfer.circuit.evalClear gf192RingModel publicInputs w &&
    !(Transfer.circuit.evalClear gf192RingModel (Transfer.ports x {claim with recipient := 7}) w) &&
    !(Transfer.circuit.evalClear gf192RingModel (Transfer.ports x {claim with refund := 0}) w) &&
    Transfer.total.evalClear gf192RingModel publicInputs (Transfer.totalWitness x) &&
    !(Transfer.total.evalClear gf192RingModel (Transfer.ports x Transfer.expectedZero)
      (Transfer.totalWitness x)) &&
    Transfer.observe (exec 15 (Transfer.inputFrame 0)) == some Transfer.expectedZero &&
    Transfer.total.evalClear gf192RingModel (Transfer.ports 0 Transfer.expectedZero)
      (Transfer.totalWitness 0) &&
    !(Transfer.total.evalClear gf192RingModel (Transfer.ports 0 (Transfer.expected 0))
      (Transfer.totalWitness 0)) &&
    !(Transfer.circuit.evalClear gf192RingModel (Transfer.ports 0 Transfer.expectedZero)
      (Transfer.witness 0))

/-- Cold clear then warm restore, cold set then warm restore and
cancellation of an inherited clear credit in a child frame. -/
def refundCheck : Bool :=
  let run := fun (code : List UInt8) (src : EvmWord) =>
    evmSkewTrace (frame code 50000 src 0) 7 [.straight (line code 0 6)]
  match run [0x5f,0x5f,0x55,0x60,7,0x5f,0x55,0] 7,
        run [0x60,7,0x5f,0x55,0x5f,0x5f,0x55,0] 0 with
  | (.halted a 0, r), (.halted b 0, q) =>
    a.gasRem == 44891 && b.gasRem == 27791 && r == 2800 && q == 19900 &&
    a.world.storage 0 == 7 && b.world.storage 0 == 0 && storeRefund 7 0 5 0 == -4800
  | _, _ => false

def checks : List (String × Bool) :=
  [("Cancun transfer, high limb and refund binding", transferCheck),
   ("Cancun transient guard, both entries", guardCheck),
   ("Cancun dirty-slot restoration and signed refund", refundCheck),
   ("Cancun static diamond", (branch 0).pending.gas == 70 && (branch 1).pending.gas == 80),
   ("Cancun dynamic jump and invalid target", jumpCheck),
   ("Cancun out-of-gas and revert after writes", rollbackCheck),
   ("Cancun memory forwarding and Keccak preimage", keccakCheck),
   ("Cancun single-frame call boundaries", callBoundaryCheck)]

end Examples

end Aurora.Mounts.JauneEvmMount.SkewBlockCfg
end
