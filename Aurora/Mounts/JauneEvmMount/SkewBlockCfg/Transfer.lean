module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.SkewBlockCfg.Circuit
public import Aurora.Mounts.JauneEvmMount.SkewBlockCfg.Regions

/-! A full-width transfer between two storage slots. The lock word and the
recipient balance are live at the exit. A single base instruction settles
the frame. Circuit claims are related to the actual decoded program below. -/

set_option autoImplicit false
set_option maxRecDepth 8192
@[expose] public section
namespace Aurora.Mounts.JauneEvmMount.SkewBlockCfg

open Aurora.Lift

namespace Transfer

open Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384

def inputFrame (x : EvmWord) : Metered :=
  ⟨startFrame code [] 50000 (fun k => if k == 0 then x else 0) (fun _ => 0), 0, 0⟩

def regions (x : EvmWord) : List (EvmSkewRegion (inputFrame x).state.world.code) :=
  [.straight ⟨0,lockOps,by change checkLine code 0 false lockOps = true; decide,stackEffect lockOps,rfl⟩,
   .straight ⟨6,moveOps,by change checkLine code 6 false moveOps = true; decide,stackEffect moveOps,rfl⟩]

def beforeClear (x : EvmWord) : Pending :=
  { Pending.start (inputFrame x) with
    stack := [0,0,x,1], pc := 10, gas := 47687,
    transient := [(0,1)], warm := [(0,true)] }

def afterClear (x : EvmWord) : Pending :=
  { beforeClear x with
    stack := [x,1], pc := 11, gas := 44787, refund := 4800,
    persistent := [(0,0)], warm := [(0,true),(0,true)] }

def beforeCredit (x : EvmWord) : Pending :=
  { afterClear x with
    stack := [1,x,1], pc := 13, gas := 44784 }

def afterCredit (x : EvmWord) : Pending :=
  { beforeCredit x with
    stack := [1], pc := 14, gas := 22684, persistent := [(1,x),(0,0)],
    warm := [(1,true),(0,true),(0,true)] }

def boundary (x : EvmWord) : Pending :=
  { afterCredit x with
    stack := [x,1], pc := 17, gas := 22581,
    warm := [(1,true),(1,true),(0,true),(0,true)] }

private theorem clear_ok {x : EvmWord} (hx : x ≠ 0) :
    Pending.step .sstore (beforeClear x) = some (afterClear x) := by
  have nz : x ≠ 0#256 := hx
  have cost : sstoreGas true x x 0 = 2900 := by
    simp [sstoreGas, nz, gasSstoreBerlinReset, gasSstoreReset, gasColdSload]
  have rc : storeRefund x x 0 0 = 4800 := by simp [storeRefund, nz]
  have h : Pending.candidate .sstore (beforeClear x) =
      some ({afterClear x with gas := 47687, refund := storeRefund x x 0 0},
        sstoreGas true x x 0) := rfl
  have g : (beforeClear x).gas = 47687 := rfl
  have pay : Nat.ble 2900 47687 = true := by decide +kernel
  simp only [Pending.step, h, cost, rc, g, pay, ↓reduceIte, Nat.reduceSub]
  rfl

private theorem credit_ok {x : EvmWord} (hx : x ≠ 0) :
    Pending.step .sstore (beforeCredit x) = some (afterCredit x) := by
  have nz : x ≠ 0#256 := hx
  have cost : sstoreGas false 0 0 x = 22100 := by
    simp [sstoreGas, Ne.symm nz, gasColdSload, gasSstoreSet]
  have rc : storeRefund 0 0 x 4800 = 4800 := by simp [storeRefund, Ne.symm nz]
  have h : Pending.candidate .sstore (beforeCredit x) =
      some ({afterCredit x with gas := 44784, refund := storeRefund 0 0 x 4800},
        sstoreGas false 0 0 x) := rfl
  have g : (beforeCredit x).gas = 44784 := rfl
  have pay : Nat.ble 22100 44784 = true := by decide +kernel
  simp only [Pending.step, h, cost, rc, g, pay, ↓reduceIte, Nat.reduceSub]
  rfl

def beforeRead (x : EvmWord) : Pending :=
  { Pending.start (inputFrame x) with
    stack := [0,1], pc := 7, gas := 49791, transient := [(0,1)] }

def afterRead (x : EvmWord) : Pending :=
  { beforeRead x with stack := [x,1], pc := 8, gas := 47691, warm := [(0,true)] }

private theorem read_ok (x : EvmWord) :
    Pending.step .sload (beforeRead x) = some (afterRead x) := by
  have h : Pending.candidate .sload (beforeRead x) =
      some ({afterRead x with gas := 49791}, 2100) := rfl
  have g : (beforeRead x).gas = 49791 := rfl
  have pay : Nat.ble 2100 49791 = true := by decide +kernel
  simp only [Pending.step, h, g, pay, ↓reduceIte, Nat.reduceSub]
  rfl

/-- Evaluate each side of the storage price decisions separately, keeping
the input balance symbolic. -/
private theorem first_block (x : EvmWord) :
    Cut.walk lockOps ⟨Pending.start (inputFrame x),0,true⟩ =
      ⟨{beforeRead x with stack := [1], pc := 6, gas := 49793},5,true⟩ := by
  cbv

private theorem advance {op : CancunOp} {d t : Pending} (h : Pending.step op d = some t)
    (n : Nat) (ops : List CancunOp) :
    Cut.walk (op :: ops) ⟨d,n,true⟩ = Cut.walk ops ⟨t,n+1,true⟩ := by
  simp only [Cut.walk, h]

theorem two_regions {x : EvmWord} (hx : x ≠ 0) :
    evmSkewCfg (inputFrame x) 15 (regions x) = ⟨boundary x,14,true⟩ := by
  let locked := {beforeRead x with stack := [1], pc := 6, gas := 49793}
  let midway := {afterRead x with stack := [0,x,1], pc := 9, gas := 47689}
  have start : Cut.enter (code := (inputFrame x).state.world.code)
      ⟨0,lockOps,by change checkLine code 0 false lockOps = true; decide,stackEffect lockOps,rfl⟩
      15 ⟨Pending.start (inputFrame x),0,true⟩ = ⟨locked,5,true⟩ := first_block x
  have next : Cut.enter (code := (inputFrame x).state.world.code)
      ⟨6,moveOps,by change checkLine code 6 false moveOps = true; decide,stackEffect moveOps,rfl⟩
      15 ⟨locked,5,true⟩ = Cut.walk moveOps ⟨locked,5,true⟩ := by
    unfold Cut.enter
    exact ite_eq_left (by cbv)
  have p₀ : Pending.step (.push 0 0) locked = some (beforeRead x) := by cbv
  have p₁ : Pending.step (.push 0 0) (afterRead x) = some midway := by cbv
  have p₂ : Pending.step (.push 0 0) midway = some (beforeClear x) := by cbv
  have p₃ : Pending.step (.push 1 1) (afterClear x) = some (beforeCredit x) := by cbv
  simp only [evmSkewCfg, regions, runRegions, ↓reduceIte, EvmSkewRegion.run, start, next]
  rw [moveOps, advance p₀, advance (read_ok x), advance p₁, advance p₂,
    advance (clear_ok hx), advance p₃, advance (credit_ok hx)]
  cbv

/-- Read the public boundary directly from the mounted outcome. Require
a normal halt and exactly two live stack words. -/
def observe : Result → Option Claim
  | (.halted t 0, rc) =>
    match t.world.stack with
    | [amount,guard] =>
      some ⟨t.world.storage 0, t.world.storage 1, t.world.tstorage 0, amount, guard,
        BitVec.ofNat 256 t.gasRem, BitVec.ofNat 256 t.pc, BitVec.ofInt 256 rc⟩
    | _ => none
  | _ => none

theorem transfer_exec {x : EvmWord} (hx : x ≠ 0) :
    exec 15 (inputFrame x) = (.halted (boundary x).flush.state 0, 4800) := by
  refine (evmSkewTrace_refines_exec (inputFrame x) 15 (regions x)).symm.trans ?_
  unfold evmSkewTrace
  rw [two_regions hx]
  rfl

/-- The public instance includes the nonzero source required by this gas
specialization. Both directions quantify over the whole 256-bit amount. -/
theorem satisfaction_iff (x : EvmWord) (c : Claim) :
    (∃ w, circuit.evalClear gf192RingModel (ports x c) w = true) ↔
      x ≠ 0 ∧ observe (exec 15 (inputFrame x)) = some c := by
  rw [eval_iff]
  by_cases hx : x = 0
  · simp only [hx, ne_eq, not_true_eq_false, false_and]
  · rw [transfer_exec hx]
    change (x ≠ 0 ∧ c = expected x) ↔ (x ≠ 0 ∧ some (expected x) = some c)
    rw [Option.some.injEq, @eq_comm Claim (expected x) c]

/-- With a zero balance both stores write the value already present. The
frame settles with warm-read prices and an empty refund counter. -/
theorem transfer_exec_zero : observe (exec 15 (inputFrame 0)) = some expectedZero := by
  decide +kernel

/-- The mounted outcome at every 256-bit amount. -/
theorem observe_exec (x : EvmWord) : observe (exec 15 (inputFrame x)) = some (settled x) := by
  by_cases hx : x = 0
  · subst hx
    have e : settled (0 : EvmWord) = expectedZero := if_pos rfl
    rw [e]
    exact transfer_exec_zero
  · have e : settled x = expected x := if_neg hx
    rw [transfer_exec hx, e]
    rfl

/-- Satisfiability of the two-profile circuit coincides with the mounted
execution on the whole amount range. No premise restricts the amount. -/
theorem total_satisfaction_iff (x : EvmWord) (c : Claim) :
    (∃ w, total.evalClear gf192RingModel (ports x c) w = true) ↔
      observe (exec 15 (inputFrame x)) = some c := by
  rw [total_iff, observe_exec, Option.some.injEq]
  exact eq_comm

theorem transfer_witness :
    ∃ x c w, evmSkewCfg (inputFrame x) 15 (regions x) = ⟨boundary x,14,true⟩ ∧
      circuit.evalClear gf192RingModel (ports x c) w = true ∧
      observe (evmSkewTrace (inputFrame x) 15 (regions x)) = some c ∧
      runCancunFuel 15 (inputFrame x).state = .halted (boundary x).flush.state 0 ∧
      (boundary x).world.warmSlots 0 = true ∧ (boundary x).world.warmSlots 1 = true ∧
      (boundary x).world.storage 1 = x ∧ x ≠ 0 := by
  let x := BitVec.ofNat 256 (2^255 + 7)
  have hx : x ≠ 0 := by unfold x; decide
  have ok := (witness_iff x (expected x)).mpr ⟨hx,rfl⟩
  refine ⟨x,expected x,witness x,two_regions hx,ok,?_,?_,rfl,rfl,rfl,hx⟩
  · rw [evmSkewTrace_refines_exec (inputFrame x) 15 (regions x)]
    exact ((satisfaction_iff _ _).mp ⟨_,ok⟩).2
  · rw [← exec_project, transfer_exec hx]

end Transfer

end Aurora.Mounts.JauneEvmMount.SkewBlockCfg
end
