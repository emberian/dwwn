module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.SkewBlockCfg.Meter
public import Aurora.Mounts.JauneEvmMount.SkewBlockCfg.Memory
public import Aurora.Mounts.JauneEvmMount.SkewBlockCfg.Stack

/-! In-block execution over a frozen frame and latest-write-first journals.
Only the entry check inspects stack length. Local producers directly supply
the operands of later instructions. The step proof below justifies the
unchecked stack projections for every admitted input. -/

set_option autoImplicit false
set_option maxRecDepth 8192
@[expose] public section
namespace Aurora.Mounts.JauneEvmMount.SkewBlockCfg

open Aurora.Lift

abbrev Journal (α : Type) := List (EvmWord × α)

def lookup {α : Type} (base : EvmWord → α) : Journal α → EvmWord → α
  | [], k => base k
  | (a, v) :: rest, k => if k == a then v else lookup base rest k

theorem forward {α : Type} (base : EvmWord → α) (log : Journal α) (k : EvmWord) (v : α) :
    lookup base ((k, v) :: log) k = v := by rw [lookup, beq_self_eq_true, ite_eq_left rfl]

structure Pending where
  base : CancunWorld
  stack : List EvmWord
  mem : DeferredMem
  persistent : Journal EvmWord
  transient : Journal EvmWord
  warm : Journal Bool
  pc : Nat
  gas : Nat
  refund : Int
  entryRefund : Int
  portsRev : List KeccakSpanPort

def branches : CancunOp → Bool
  | .jump | .jumpi => true
  | _ => false

namespace Pending

def start (s : Metered) : Pending :=
  ⟨s.state.world, s.state.world.stack, .ofMem s.state.world.mem, [], [], [],
   s.state.pc, s.state.gasRem, s.refund, s.entryRefund, []⟩

def world (d : Pending) : CancunWorld :=
  { d.base with
    stack := d.stack, mem := d.mem.flush,
    storage := lookup d.base.storage d.persistent, tstorage := lookup d.base.tstorage d.transient,
    warmSlots := lookup d.base.warmSlots d.warm }

def flush (d : Pending) : Metered := ⟨⟨d.world, d.gas, d.pc⟩, d.refund, d.entryRefund⟩

@[simp] theorem flush_start (s : Metered) : (start s).flush = s := rfl

/-- A candidate is committed only after its gas test. For KECCAK the test
also precedes any allocation proportional to the length of the preimage. -/
def candidate (op : CancunOp) (d : Pending) : Option (Pending × Nat) :=
  let a := d.stack.headD 0
  let b := d.stack.tail.headD 0
  let rest := d.stack.tail.tail
  let u := { d with pc := d.pc + 1 }
  match op with
  | .push width v => some ({d with stack := v :: d.stack, pc := d.pc + 1 + width},
      if width == 0 then gasBase else gasVeryLow)
  | .pop => some ({u with stack := d.stack.tail}, gasBase)
  | .add => some ({u with stack := (a + b) :: rest}, gasVeryLow)
  | .sub => some ({u with stack := (a - b) :: rest}, gasVeryLow)
  | .eq => some ({u with stack := evmEq a b :: rest}, gasVeryLow)
  | .iszero => some ({u with stack := evmIsZero a :: d.stack.tail}, gasVeryLow)
  | .jumpdest => some (u, gasJumpdest)
  | .jump =>
    if isValidJumpDest d.base.code a.toNat then
      some ({d with stack := d.stack.tail, pc := a.toNat}, gasMid)
    else none
  | .jumpi =>
    if b == 0 then some ({u with stack := rest}, gasHigh)
    else if isValidJumpDest d.base.code a.toNat then
      some ({d with stack := rest, pc := a.toNat}, gasHigh)
    else none
  | .sload =>
    let v := lookup d.base.storage d.persistent a
    some ({u with stack := v :: d.stack.tail, warm := (a, true) :: d.warm},
      sloadGas (lookup d.base.warmSlots d.warm a))
  | .sstore =>
    if d.base.isStatic then none
    else if decide (d.gas ≤ gasCallStipend) then none
    else
      let orig := d.base.origStorage a
      let cur := lookup d.base.storage d.persistent a
      some ({u with
        stack := rest, persistent := (a,b) :: d.persistent,
        warm := (a,true) :: d.warm, refund := storeRefund orig cur b d.refund},
        sstoreGas (lookup d.base.warmSlots d.warm a) orig cur b)
  | .tload =>
    some ({u with stack := lookup d.base.tstorage d.transient a :: d.stack.tail}, gasWarmStorageRead)
  | .tstore =>
    if d.base.isStatic then none
    else some ({u with stack := rest, transient := (a,b) :: d.transient}, gasWarmStorageRead)
  | .mstore =>
    some ({u with stack := rest, mem := d.mem.storeWord a.toNat b},
      gasVeryLow + memoryExpansionCost d.mem.activeSize a.toNat 32)
  | .mstore8 =>
    some ({u with stack := rest, mem := d.mem.storeByte a.toNat (UInt8.ofNat (b.toNat % 256))},
      gasVeryLow + memoryExpansionCost d.mem.activeSize a.toNat 1)
  | .mload =>
    some ({u with stack := d.mem.readWord a.toNat :: d.stack.tail, mem := d.mem.touch a.toNat 32},
      gasVeryLow + memoryExpansionCost d.mem.activeSize a.toNat 32)
  | .keccak256 =>
    let cost := gasKeccak256 + gasKeccak256Word * ceilDiv b.toNat 32 +
      memoryExpansionCost d.mem.activeSize a.toNat b.toNat
    if cost ≤ d.gas then
      let p := d.mem.span a.toNat b.toNat
      some ({u with
        stack := p.digest :: rest, mem := d.mem.touch a.toNat b.toNat,
        portsRev := p :: d.portsRev}, cost)
    else none
  | _ => none

def Continues : CancunOp → Bool
  | .stop | .revert | .ret | .invalid => false
  | _ => true

set_option maxHeartbeats 1400000 in
theorem candidate_spec {op : CancunOp} {d t : Pending} {fee : Nat}
    (fits : (opEffect op).Fits d.stack.length)
    (h : candidate op d = some (t, fee)) :
    Continues op = true ∧ t.base = d.base ∧ t.entryRefund = d.entryRefund ∧
    (branches op ≠ true → t.pc = d.pc + cancunOpWidth op) ∧
    t.refund = nextRefund op d.world d.refund ∧
    ∃ spans, cancunApplyOp op d.world d.pc d.gas = some (t.world, spans, fee, t.pc) := by
  cases op <;> simp only [candidate] at h <;> first | contradiction | skip
  case push width v =>
    have lt : d.stack.length < maxStackDepth := fits.2
    injection h with hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
    refine ⟨rfl,rfl,rfl,fun _ => Nat.add_assoc _ _ _,rfl,[],?_⟩
    simp only [cancunApplyOp, world, lt, decide_true, ↓reduceIte]
  case jumpdest =>
    injection h with hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
    exact ⟨rfl,rfl,rfl,fun _ => rfl,rfl,[],rfl⟩
  all_goals
    have lo := fits.1
    simp only [opEffect] at lo
    cases hs : d.stack
    · rw [hs, List.length_nil] at lo; omega
    rename_i a tail
    cases tail
  all_goals
    rw [hs] at lo
    simp only [List.length_cons, List.length_nil] at lo
    first | omega | skip
  all_goals
    simp only [hs, List.tail_cons, List.headD_cons] at h
    repeat' first | split at h | contradiction
  all_goals
    injection h with hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
    refine ⟨rfl,rfl,rfl,?_,?_,?_⟩
    · intro h; first | rfl | exact False.elim (h rfl)
    · simp only [world, hs, nextRefund]
    · simp only [world, cancunApplyOp, hs, DeferredMem.readWord_eq, DeferredMem.span_digest]
      repeat' first | exact ⟨_, rfl⟩ | contradiction | split

def step (op : CancunOp) (d : Pending) : Option Pending :=
  match candidate op d with
  | some (u, fee) => if Nat.ble fee d.gas then some { u with gas := d.gas - fee } else none
  | none => none

/-- The emitted span refers to the pre-step memory, even if a later
instruction overwrites part of the slice before publication. -/
theorem keccak_step {d t : Pending} {off size : EvmWord} {rest : List EvmWord}
    (hs : d.stack = off :: size :: rest) (h : step .keccak256 d = some t) :
    ∃ p : KeccakSpanPort, t.portsRev = p :: d.portsRev ∧
      p.Valid d.world.mem off.toNat size.toNat ∧
      t.stack = p.digest :: rest ∧ p.bytes = sliceBytes d.world.mem.bytes off.toNat size.toNat := by
  unfold step at h
  split at h <;> first | contradiction | skip
  rename_i u fee he
  split at h <;> first | contradiction | skip
  injection h with ht
  subst t
  simp only [candidate, hs, List.headD_cons, List.tail_cons] at he
  split at he <;> first | contradiction | skip
  injection he with hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  have ok := d.mem.span_valid off.toNat size.toNat
  exact ⟨_, rfl, ok, rfl, ok.bytes_eq⟩

private theorem dispatch_next {op : CancunOp} {s : CancunState}
    {w : CancunWorld} {spans : List (Nat × Nat)} {fee pc : Nat}
    (hd : decodeCancunAt s.world.code s.pc = op) (hr : Continues op = true)
    (ha : cancunApplyOp op s.world s.pc s.gasRem = some (w, spans, fee, pc))
    (hg : fee ≤ s.gasRem) :
    jauneCancunStep s = .next ⟨w, s.gasRem - fee, pc⟩ := by
  unfold jauneCancunStep
  rw [hd]
  dsimp only
  split <;> first | contradiction | skip
  all_goals
    rw [ha]
    simp only [hg, decide_true, ↓reduceIte]

theorem step_spec {op : CancunOp} {d t : Pending}
    (hd : decodeCancunAt d.base.code d.pc = op)
    (fits : (opEffect op).Fits d.stack.length)
    (h : step op d = some t) :
    jauneCancunStep d.flush.state = .next t.flush.state ∧
    d.flush.advance t.flush.state = t.flush ∧ t.base = d.base ∧
    t.stack.length = (opEffect op).after d.stack.length ∧
    (branches op ≠ true → t.pc = d.pc + cancunOpWidth op) := by
  unfold step at h
  split at h <;> first | contradiction | skip
  rename_i u fee he
  split at h <;> first | contradiction | skip
  rename_i hg
  injection h with ht
  subst t
  obtain ⟨hr,hb,hi,hpc,hf,spans,ha⟩ := candidate_spec fits he
  refine ⟨dispatch_next (s := d.flush.state) hd hr ha (Nat.le_of_ble_eq_true hg), ?_, hb, apply_height ha, hpc⟩
  simp only [Metered.advance, flush, world, hd, hi, hf]

end Pending

end Aurora.Mounts.JauneEvmMount.SkewBlockCfg
end
