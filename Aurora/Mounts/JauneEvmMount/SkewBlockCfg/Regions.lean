module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.SkewBlockCfg.Fast
public import Aurora.Mounts.JauneEvmMount.SkewBlockCfg.Stitch

/-! Bytecode-bound regions. An untrusted planner chooses boundaries. The
decoder checks the instructions once when constructing a block, including
all immediate bytes. A rejected block or instruction retains the current
cursor and leaves its entire unspent budget to the ordinary interpreter. -/

set_option autoImplicit false
set_option maxRecDepth 8192
@[expose] public section
namespace Aurora.Mounts.JauneEvmMount.SkewBlockCfg

open Aurora.Lift

def pushed : CancunOp → Bool
  | .push .. => true
  | _ => false

/-- Only a literal immediately preceding a branch licenses a fast jump.
The mounted destination check still excludes jumps into PUSH payloads. -/
def checkLine (code : List UInt8) : Nat → Bool → List CancunOp → Bool
  | _, _, [] => true
  | pc, literal, op :: ops =>
    decide (decodeCancunAt code pc = op) &&
    (if branches op then literal && ops.isEmpty
     else checkLine code (pc + cancunOpWidth op) (pushed op) ops)

structure Block (code : List UInt8) where
  entry : Nat
  ops : List CancunOp
  decoded : checkLine code entry false ops = true
  effect : StackEffect
  summary : stackEffect ops = effect

def compileBlock (code : List UInt8) (entry : Nat) (ops : List CancunOp) :
    Option (Block code) :=
  if h : checkLine code entry false ops then some ⟨entry,ops,h,stackEffect ops,rfl⟩ else none

/-- A cut can be closed to further fast execution, e.g. by a failing gas
test. The pending frame and instruction count always describe the same cut. -/
structure Cut where
  pending : Pending
  used : Nat
  live : Bool

namespace Cut

def close (c : Cut) : Cut := { c with live := false }

def Valid (s : Metered) (fuel : Nat) (c : Cut) : Prop :=
  c.used ≤ fuel ∧ c.pending.base.code = s.state.world.code ∧
  exec c.used s = (.next c.pending.flush.state, c.pending.refund) ∧
  c.pending.entryRefund = s.entryRefund

variable {s : Metered} {fuel : Nat} {c : Cut}

theorem Valid.advance (h : Valid s fuel c) (hbudget : c.used + 1 ≤ fuel)
    {t : Pending} (hbase : t.base = c.pending.base)
    (hstep : jauneCancunStep c.pending.flush.state = .next t.flush.state)
    (hadv : c.pending.flush.advance t.flush.state = t.flush) :
    Valid s fuel ⟨t,c.used+1,true⟩ := by
  have he : t.entryRefund = c.pending.entryRefund :=
    congrArg Metered.entryRefund hadv.symm
  refine ⟨hbudget, (congrArg CancunWorld.code hbase).trans h.2.1, ?_, he.trans h.2.2.2⟩
  change exec (c.used + 1) s = (.next t.flush.state, t.refund)
  rw [exec_add c.used 1 s c.pending.flush h.2.2.1 h.2.2.2, exec, hstep]
  change exec 0 (c.pending.flush.advance t.flush.state) = _
  rw [hadv]
  rfl

/-- Compile a list to a sequence of stack transformers. Successful transfers
exit the line. A rejected candidate never consumes fuel or clears a journal. -/
def walk : List CancunOp → Cut → Cut
  | [], c => c
  | op :: ops, c =>
    match Pending.step op c.pending with
    | none => c.close
    | some t => walk ops ⟨t, c.used + 1, true⟩

theorem walk_valid {ops : List CancunOp} {literal : Bool} (h : Valid s fuel c)
    (bound : c.used + ops.length ≤ fuel)
    (fits : (stackEffect ops).Fits c.pending.stack.length)
    (hc : checkLine s.state.world.code c.pending.pc literal ops = true) :
    Valid s fuel (walk ops c) := by
  induction ops generalizing literal c with
  | nil => exact h
  | cons op ops ih =>
    rw [checkLine, Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [walk]
    cases e : Pending.step op c.pending with
    | none => exact h
    | some t =>
      have hd : decodeCancunAt c.pending.base.code c.pending.pc = op := by
        rw [h.2.1]; exact hc.1
      obtain ⟨hs,ha,hb,hl,hpc⟩ := Pending.step_spec hd (fits_cons.mp fits).1 e
      rw [List.length_cons] at bound
      have ht := h.advance (by omega) hb hs ha
      have tail := hc.2
      split at tail
      · rw [Bool.and_eq_true] at tail
        rw [List.isEmpty_iff.mp tail.2]
        exact ht
      · rename_i straight
        apply ih (literal := pushed op) ht
        · change c.used + 1 + ops.length ≤ fuel
          omega
        · change (stackEffect ops).Fits t.stack.length
          rw [hl]
          exact (fits_cons.mp fits).2
        · change checkLine _ t.pc _ _ = true
          rw [hpc straight]
          exact tail

def enter {code : List UInt8} (b : Block code) (budget : Nat) (c : Cut) : Cut :=
  if c.live && c.pending.pc == b.entry && decide (c.used + b.ops.length ≤ budget) &&
      decide (b.effect.Fits c.pending.stack.length)
  then walk b.ops c
  else c.close

theorem enter_valid (b : Block s.state.world.code) (h : Valid s fuel c) :
    Valid s fuel (enter b fuel c) := by
  unfold enter
  split
  · rename_i ok
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    apply walk_valid (literal := false) h ok.1.2
    · rw [b.summary]; exact ok.2
    · rw [ok.1.1.2]; exact b.decoded
  · exact h

end Cut

variable {code : List UInt8}

/-- PCs for the zero and nonzero conditions. Unconditional exits agree. -/
def Block.targets (b : Block code) : Nat × Nat :=
  let fall := b.entry + (b.ops.map cancunOpWidth).sum
  match b.ops.reverse with
  | .jumpi :: .push _ k :: _ => (fall, k.toNat)
  | .jump :: .push _ k :: _ => (k.toNat, k.toNat)
  | _ => (fall, fall)

/-- The arms have the same net stack change, possibly different peaks,
different gas charges and different numbers of instructions. -/
def diamondShape (head left right join : Block code) : Bool :=
  head.targets == (left.entry, right.entry) &&
  left.entry != right.entry &&
  left.targets == (join.entry, join.entry) && right.targets == (join.entry, join.entry) &&
  left.effect.push + right.effect.pop == right.effect.push + left.effect.pop

inductive EvmSkewRegion (code : List UInt8) where
  | straight (b : Block code)
  | diamond (head left right join : Block code) (ok : diamondShape head left right join = true)

def EvmSkewRegion.run (budget : Nat) (c : Cut) : EvmSkewRegion code → Cut
  | .straight b => c.enter b budget
  | .diamond head left right join _ =>
    let mid := c.enter head budget
    let arm := if mid.pending.pc == left.entry then left else right
    (mid.enter arm budget).enter join budget

theorem EvmSkewRegion.valid {s : Metered} {fuel : Nat} {c : Cut} (h : c.Valid s fuel)
    (r : EvmSkewRegion s.state.world.code) : (r.run fuel c).Valid s fuel := by
  cases r with
  | straight b => exact Cut.enter_valid b h
  | diamond head left right join ok =>
    exact Cut.enter_valid join (Cut.enter_valid _ (Cut.enter_valid head h))

/-- Execute an offered path until the first unsupported or unaffordable
instruction. The suffix, including that instruction, belongs to the base. -/
def runRegions (fuel : Nat) : List (EvmSkewRegion code) → Cut → Cut
  | [], c => c
  | r :: rs, c => if c.live then runRegions fuel rs (r.run fuel c) else c

theorem regions_valid {s : Metered} {fuel : Nat} {c : Cut} (h : c.Valid s fuel)
    (rs : List (EvmSkewRegion s.state.world.code)) : (runRegions fuel rs c).Valid s fuel := by
  induction rs generalizing c with
  | nil => exact h
  | cons r rs ih =>
    rw [runRegions]
    split
    · exact ih (r.valid h)
    · exact h

def evmSkewCfg (s : Metered) (fuel : Nat) (rs : List (EvmSkewRegion s.state.world.code)) : Cut :=
  runRegions fuel rs ⟨.start s, 0, true⟩

theorem evmSkewCfg_refines_jaune (s : Metered) (fuel : Nat)
    (rs : List (EvmSkewRegion s.state.world.code)) :
    let c := evmSkewCfg s fuel rs
    c.Valid s fuel ∧ runCancunFuel c.used s.state = .next c.pending.flush.state ∧
    c.pending.gas + (Handover.charges c.used s.state).sum = s.state.gasRem := by
  intro c
  have v : c.Valid s fuel := regions_valid (s := s) (c := ⟨.start s,0,true⟩)
    ⟨Nat.zero_le _,rfl,rfl,rfl⟩ rs
  exact ⟨v, (exec_project c.used s).symm.trans (congrArg Prod.fst v.2.2.1),
    handover_meter Pending.flush s c.pending c.used v.2.2.1⟩

def evmSkewTrace (s : Metered) (fuel : Nat)
    (rs : List (EvmSkewRegion s.state.world.code)) : Result :=
  let c := evmSkewCfg s fuel rs
  exec (fuel - c.used) c.pending.flush

theorem evmSkewTrace_refines_exec (s : Metered) (fuel : Nat)
    (rs : List (EvmSkewRegion s.state.world.code)) :
    evmSkewTrace s fuel rs = exec fuel s := by
  let c := evmSkewCfg s fuel rs
  have v : c.Valid s fuel := (evmSkewCfg_refines_jaune s fuel rs).1
  exact (handover_exact Pending.flush s c.pending c.used (fuel - c.used)
    v.2.2.1 v.2.2.2).trans (congrArg (fun n => exec n s) (Nat.add_sub_of_le v.1))

theorem evmSkewTrace_project (s : Metered) (fuel : Nat)
    (rs : List (EvmSkewRegion s.state.world.code)) :
    (evmSkewTrace s fuel rs).1 = runCancunFuel fuel s.state := by
  rw [evmSkewTrace_refines_exec, exec_project]

theorem evmSkewTrace_silent (s : Metered) (fuel : Nat)
    (rs : List (EvmSkewRegion s.state.world.code)) :
    let c := evmSkewCfg s fuel rs
    Handover.history fuel (Handover.running s) =
      (Handover.history c.used (Handover.running s)).append
        (Handover.history (fuel - c.used) (Handover.running c.pending.flush)) := by
  intro c
  have v : c.Valid s fuel := (evmSkewCfg_refines_jaune s fuel rs).1
  have eq := (handover_silent Pending.flush s c.pending c.used (fuel - c.used)
    v.2.2.1 v.2.2.2).2.2.2
  rw [Nat.add_sub_of_le v.1] at eq
  exact eq

/-- Failed settlement uses the original entry, even when the suffix is
the first operation to fault and the fast prefix changed both stores. -/
theorem evmSkewTrace_failed (bytes data : List UInt8) (gas fuel : Nat)
    (st ts : EvmWord → EvmWord) (entry : Int) (rs : List (EvmSkewRegion bytes))
    (t : CancunState) (k : Nat) (hk : k ≠ 0)
    (failed : (evmSkewTrace ⟨startFrame bytes data gas st ts,entry,entry⟩ fuel rs).1 =
      .halted t k) :
    (t.world.storage = st ∧ t.world.tstorage = ts ∧ t.world.warmSlots = (fun _ => false)) ∧
      (evmSkewTrace ⟨startFrame bytes data gas st ts,entry,entry⟩ fuel rs).2 = entry := by
  let s : Metered := ⟨startFrame bytes data gas st ts,entry,entry⟩
  let c := evmSkewCfg s fuel rs
  have v : c.Valid s fuel := (evmSkewCfg_refines_jaune s fuel rs).1
  exact handover_failed Pending.flush s c.pending c.used (fuel - c.used)
    v.2.2.1 v.2.2.2 bytes data gas st ts rfl t k hk failed

end Aurora.Mounts.JauneEvmMount.SkewBlockCfg
end
