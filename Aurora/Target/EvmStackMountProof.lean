module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.EvmStackMount
public import Aurora.Target.CancunNonpayable

/-!
# Correctness of stack schedule replay

The body lemma simulates one projected step per decoded opcode, tracking the
machine PC, available gas and exact height. Both branches of the ABI epilogue
then execute against byte memory and the jump-destination scanner.
-/

set_option autoImplicit false
public section

namespace Aurora.Target.JauneEvm.StackMount

open Aurora.Mounts.JauneEvmMount
open Aurora.Lift

private def linear : CancunOp → Bool
  | .invalid | .stop | .ret | .revert => false
  | _ => true


private theorem linear_step (s : CancunState) (op : CancunOp)
    (hd : decodeCancunAt s.world.code s.pc = op) (hl : linear op = true) :
    jauneCancunStep s =
      match cancunApplyOp op s.world s.pc s.gasRem with
      | none => .fault faultMemAccess
      | some (w', _, cost, pc') =>
        if decide (cost ≤ s.gasRem) then
          .next {world := w', gasRem := s.gasRem - cost, pc := pc'}
        else .fault faultOutOfMeter := by
  unfold jauneCancunStep
  dsimp only
  rw [hd]
  cases op <;> first | rfl | contradiction

private theorem forward {w w' : CancunWorld} {pc pc' g cost : Nat} {op : CancunOp}
    {spans : List (Nat × Nat)}
    (hd : decodeCancunAt w.code pc = op) (hl : linear op = true)
    (hop : cancunApplyOp op w pc g = some (w', spans, cost, pc')) (hp : cost ≤ g) :
    jauneCancunStep ⟨w, g, pc⟩ = .next ⟨w', g - cost, pc'⟩ := by
  rw [linear_step _ op hd hl, hop]
  exact ite_eq_left (decide_eq_true hp)

private abbrev frame (w : CancunWorld) (xs : List EvmWord) (gas pc : Nat) : CancunState :=
  ⟨{ w with stack := xs }, gas, pc⟩

private theorem fee_bound (op : CancunOp) : fee op ≤ 8 := by
  cases op <;> simp only [fee]
  case push => split <;> decide
  all_goals decide

set_option maxHeartbeats 180000 in
private theorem simulate (w : CancunWorld) (xs ys : List EvmWord) (gas pc : Nat) (op : CancunOp)
    (hroom : xs.length < maxStackDepth)
    (hd : decodeCancunAt w.code pc = op)
    (hdup : op ≠ .dup 0)
    (hstep : stackStep w.calldata xs op = some ys)
    (hg : fee op ≤ gas) :
    ys.length = nextDepth xs.length op ∧
    jauneCancunStep (frame w xs gas pc) =
      .next (frame w ys (gas - fee op) (afterPc pc op)) := by
  have hr := decide_eq_true hroom
  suffices ys.length = nextDepth xs.length op ∧ linear op = true ∧
      cancunApplyOp op {w with stack := xs} pc gas =
        some ({w with stack := ys}, [], fee op, afterPc pc op) from
    ⟨this.1, forward hd this.2.1 this.2.2 hg⟩
  cases op
  case dup d =>
    as_aux_lemma =>
      cases d with
      | zero => contradiction
      | succ d =>
        change xs[d]?.map (· :: xs) = some ys at hstep
        cases hx : xs[d]? with
        | none => rw [hx] at hstep; contradiction
        | some v =>
          rw [hx] at hstep
          cases hstep
          exact ⟨rfl, rfl, by simp only [cancunApplyOp, hr, ↓reduceIte,
            Nat.succ_sub_one, hx, show (d+1 == 0) = false by simp, Bool.false_eq_true]; rfl⟩
  case swap d =>
    as_aux_lemma =>
      change stackSwapAt xs d = some ys at hstep
      exact ⟨stackSwapAt_length hstep, rfl, by simp only [cancunApplyOp, hstep]; rfl⟩
  case push n v | calldatasize =>
    as_aux_lemma =>
      cases hstep
      exact ⟨rfl, rfl, by simp only [cancunApplyOp, hr, ↓reduceIte]; rfl⟩
  case pop | iszero | calldataload =>
    as_aux_lemma =>
      cases xs with
      | nil => cases hstep
      | cons x xs =>
        simp only [stackStep, Option.some.injEq] at hstep
        subst ys
        exact ⟨by simp [nextDepth], rfl, by simp only [cancunApplyOp, fee, afterPc]⟩
  case eq | lt | sub | andOp | xorOp | mulfield =>
    as_aux_lemma =>
      cases xs with
      | nil => cases hstep
      | cons x xs =>
        cases xs with
        | nil => cases hstep
        | cons y xs =>
          simp only [stackStep, Option.some.injEq] at hstep
          subst ys
          exact ⟨by simp [nextDepth], rfl, by simp only [cancunApplyOp, fee, afterPc]⟩
  case addmod | mulmod =>
    as_aux_lemma =>
      cases xs with
      | nil => cases hstep
      | cons x xs =>
        cases xs with
        | nil => cases hstep
        | cons y xs =>
          cases xs with
          | nil => cases hstep
          | cons z xs =>
            simp only [stackStep, Option.some.injEq] at hstep
            subst ys
            exact ⟨by simp [nextDepth], rfl, by simp only [cancunApplyOp, fee, afterPc]⟩
  all_goals cases hstep


private abbrev scratch (w : CancunWorld) (s : List EvmWord × EvmMem) (g pc : Nat) : CancunState :=
  ⟨{w with stack := s.1, mem := s.2}, g, pc⟩

private abbrev charged (s : List EvmWord × EvmMem) :=
  calcMemoryGasCost s.2.activeSize

private theorem memStep_cases {data : List UInt8} {s t : List EvmWord × EvmMem} {op : CancunOp}
    (h : memStep data s op = some t) :
    (stackStep data s.1 op = some t.1 ∧ t.2 = s.2) ∨
    (op = .mload ∧ ∃ off xs, s.1 = off :: xs ∧
      t = ((s.2.loadWord off.toNat).1 :: xs, (s.2.loadWord off.toNat).2)) ∨
    (op = .mstore ∧ ∃ off v xs, s.1 = off :: v :: xs ∧ t = (xs, s.2.storeWord off.toNat v)) := by
  obtain ⟨stk,mem⟩ := s
  dsimp only [memStep] at h ⊢
  split at h
  · rename_i off xs
    exact .inr (.inl ⟨rfl, off, xs, rfl, (Option.some.inj h).symm⟩)
  · rename_i off v xs
    exact .inr (.inr ⟨rfl, off, v, xs, rfl, (Option.some.inj h).symm⟩)
  · obtain ⟨zs,hz,rfl⟩ := Option.map_eq_some_iff.mp h
    exact .inl ⟨hz,rfl⟩

private theorem memStep_mono {data : List UInt8} {s t : List EvmWord × EvmMem} {op : CancunOp}
    (h : memStep data s op = some t) : charged s ≤ charged t := by
  apply calcMemoryGasCost_mono
  rcases memStep_cases h with ⟨_, hm⟩ | ⟨_, off, _, _, rfl⟩ | ⟨_, off, _, _, _, rfl⟩
  · rw [hm]; exact Nat.le_refl _
  · exact memorySizeAfterAccess_ge _ off.toNat 32
  · exact memorySizeAfterAccess_ge _ off.toNat 32

private theorem memRun_mono {data : List UInt8} {s t : List EvmWord × EvmMem} {ops : List CancunOp}
    (h : memRun data s ops = some t) : charged s ≤ charged t := by
  induction ops generalizing s with
  | nil =>
    have e : s = t := Option.some.inj h
    rw [e]; exact Nat.le_refl _
  | cons op ops ih =>
    change (memStep data s op >>= fun u => memRun data u ops) = some t at h
    obtain ⟨u,hu,ht⟩ := Option.bind_eq_some_iff.mp h
    exact Nat.le_trans (memStep_mono hu) (ih ht)

/-- The body charges only increases of its monotone memory cost, including
the very first load from an uninitialized slot. -/
private theorem simulateMem (w : CancunWorld) (s t : List EvmWord × EvmMem) (gas pc : Nat)
    (op : CancunOp) (hroom : s.1.length < maxStackDepth)
    (hd : decodeCancunAt w.code pc = op) (hdup : op ≠ .dup 0)
    (hstep : memStep w.calldata s op = some t)
    (hg : fee op + (charged t - charged s) ≤ gas) :
    t.1.length = nextDepth s.1.length op ∧
    jauneCancunStep (scratch w s gas pc) =
      .next (scratch w t (gas - (fee op + (charged t - charged s))) (afterPc pc op)) := by
  rcases memStep_cases hstep with ⟨hs,hm⟩ | ⟨rfl,off,xs,hx,rfl⟩ | ⟨rfl,off,v,xs,hx,rfl⟩
  · obtain ⟨xs, m⟩ := s
    obtain ⟨ys, n⟩ := t
    change n = m at hm
    subst n
    have hcost : charged (ys,m) - charged (xs,m) = 0 := Nat.sub_self _
    rw [hcost, Nat.add_zero] at hg ⊢
    exact simulate { w with mem := m } xs ys gas pc op hroom hd hdup hs hg
  · obtain ⟨ys,m⟩ := s
    change ys = off :: xs at hx
    subst ys
    constructor
    · change xs.length + 1 = nextDepth (xs.length + 1) .mload
      rfl
    · exact forward (w := { w with stack := off :: xs, mem := m })
        (w' := { w with stack := (m.loadWord off.toNat).1 :: xs, mem := (m.loadWord off.toNat).2 })
        (pc := pc) (pc' := pc+1) (g := gas) (cost := gasVeryLow + memoryExpansionCost m.activeSize off.toNat 32)
        (op := .mload) (spans := [(off.toNat,32)]) hd rfl rfl hg
  · obtain ⟨ys,m⟩ := s
    change ys = off :: v :: xs at hx
    subst ys
    constructor
    · change xs.length = nextDepth (xs.length + 1 + 1) .mstore
      rfl
    · exact forward (w := { w with stack := off :: v :: xs, mem := m })
        (w' := { w with stack := xs, mem := m.storeWord off.toNat v })
        (pc := pc) (pc' := pc+1) (g := gas) (cost := gasVeryLow + memoryExpansionCost m.activeSize off.toNat 32)
        (op := .mstore) (spans := [(off.toNat,32)]) hd rfl rfl hg

/-- Decode and execute a schedule from any stack and memory. Monotonicity
of the memory high-water mark telescopes all expansion charges. -/
theorem replay_body (w : CancunWorld) (ops : List CancunOp) (s t : List EvmWord × EvmMem)
    (pc gas : Nat) (hcheck : checkLayout w.code pc s.1.length ops = true)
    (hexec : memRun w.calldata s ops = some t)
    (hgas : bodyGas ops + (calcMemoryGasCost t.2.activeSize - calcMemoryGasCost s.2.activeSize) ≤ gas) :
    ∃ pc', t.1.length + 2 ≤ maxStackDepth ∧ checkExit w.code pc' = true ∧
      runCancunFuel ops.length ⟨{ w with stack := s.1, mem := s.2 }, gas, pc⟩ =
        .next ⟨{ w with stack := t.1, mem := t.2 },
          gas - (bodyGas ops + (calcMemoryGasCost t.2.activeSize - calcMemoryGasCost s.2.activeSize)), pc'⟩ := by
  induction ops generalizing s pc gas with
  | nil =>
    have he : s = t := Option.some.inj hexec
    subst s
    simp only [checkLayout, checkLayoutWith, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    refine ⟨pc, hcheck.1.2, hcheck.2, ?_⟩
    rw [show bodyGas [] = 0 from rfl, Nat.sub_self, Nat.add_zero, Nat.sub_zero]
    rfl
  | cons op ops ih =>
    simp only [checkLayout, checkLayoutWith, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    change (memStep w.calldata s op >>= fun u => memRun w.calldata u ops) = some t at hexec
    obtain ⟨u, hfirst, hrest⟩ := Option.bind_eq_some_iff.mp hexec
    have ht : bodyGas (op :: ops) + (charged t - charged s) =
        fee op + (charged u - charged s) + (bodyGas ops + (charged t - charged u)) := by
      have := memStep_mono hfirst
      have := memRun_mono hrest
      rw [bodyGas_cons]
      omega
    rw [ht] at hgas ⊢
    have hdup : op ≠ .dup 0 := by
      intro eq
      subst op
      exact Nat.not_le.mpr hcheck.1.1.1 hcheck.1.1.2
    obtain ⟨hlen, hsim⟩ := simulateMem w s u gas pc op hcheck.1.1.1 hcheck.1.2 hdup hfirst
      (Nat.le_trans (Nat.le_add_right _ _) hgas)
    obtain ⟨pc', hsize, hfinal, hrun⟩ := ih u (afterPc pc op) _
      (hlen.symm ▸ hcheck.2) hrest (Nat.le_sub_of_add_le' hgas)
    refine ⟨pc', hsize, hfinal, ?_⟩
    rw [List.length_cons, runCancunFuel, hsim, Nat.sub_add_eq gas (fee op + (charged u - charged s))]
    exact hrun

/-- Validation itself gives a successful body execution on the byte machine
for every starting world. The gas quotation may depend on memory offsets
computed by the body, but the layout does not need any successful run as
a premise. The next instruction is the checked verdict epilogue. -/
theorem checkLayout_mounted_progress (w : CancunWorld) (pc : Nat) (ops : List CancunOp)
    (h : checkLayout w.code pc w.stack.length ops = true) :
    ∃ flag tail mem, memRun w.calldata (w.stack,w.mem) ops = some (flag :: tail,mem) ∧
      ∀ gas,
        let cost := bodyGas ops +
          (calcMemoryGasCost mem.activeSize - calcMemoryGasCost w.mem.activeSize)
        cost ≤ gas → ∃ pc', checkExit w.code pc' = true ∧
          runCancunFuel ops.length ⟨w,gas,pc⟩ =
          .next ⟨{w with stack := flag :: tail, mem},gas - cost,pc'⟩ := by
  obtain ⟨flag, tail, mem, run, _⟩ :=
    checkLayout_no_underflow w.code w.calldata pc w.stack w.mem ops h
  refine ⟨flag, tail, mem, run, ?_⟩
  intro gas cost hg
  obtain ⟨pc', _, exitOk, step⟩ :=
    replay_body w ops (w.stack,w.mem) (flag :: tail,mem) pc gas h run hg
  exact ⟨pc', exitOk, step⟩

private theorem enough {n m : Nat} (g : Nat) (h : n ≤ m) : decide (n ≤ g + m) = true :=
  decide_eq_true (Nat.le_trans h (Nat.le_add_left m g))

private theorem pay_store (g e : Nat) (h : e ≤ g) :
    decide (gasVeryLow + e ≤ g + 8) = true := by
  unfold gasVeryLow; exact decide_eq_true (by omega)

private theorem store_left (g e : Nat) (h : e ≤ g) :
    g + 8 - (gasVeryLow + e) = (g - e) + 5 := by unfold gasVeryLow; omega

private theorem store_read_free (m : EvmMem) :
    memoryExpansionCost (m.storeWord 0 1).activeSize
      (0 : EvmWord).toNat (32 : EvmWord).toNat = 0 := by
  change memoryExpansionCost (memorySizeAfterAccess m.activeSize 0 32) 0 32 = 0
  have he : ∀ size, memorySizeAfterAccess (memorySizeAfterAccess size 0 32) 0 32 =
      memorySizeAfterAccess size 0 32 := by
    intro size
    change 32 * Nat.max (ceilDiv (32 * Nat.max (ceilDiv size 32) 1) 32) 1 =
      32 * Nat.max (ceilDiv size 32) 1
    rw [ceilDiv_32_mul]
    change 32 * max (max (ceilDiv size 32) 1) 1 = 32 * max (ceilDiv size 32) 1
    omega
  rw [memoryExpansionCost, he, Nat.sub_self]

set_option maxHeartbeats 250000 in
private theorem finish (w : CancunWorld) (tail : List EvmWord) (ok : Bool)
    (pc gas fuel : Nat)
    (hg : 32 + memoryExpansionCost w.mem.activeSize 0 32 ≤ gas) (hf : 11 ≤ fuel)
    (hd : (boolToWord ok :: tail).length + 2 ≤ maxStackDepth)
    (h : checkExit w.code pc = true) :
    let out := runCancunFuel fuel (frame w (boolToWord ok :: tail) gas pc)
    mountedVerdict w.code out = some ok ∧
      gasRemaining out = some (gas - (if ok then 32 + memoryExpansionCost w.mem.activeSize 0 32 else 22)) := by
  dsimp only
  simp only [checkExit, checkExitWith, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hend, hlimit, hjump, hrevert, hret, h0, h1, h3, h4, h5, h6, h7, h8, h9, h11,
    h12, h13, h15, h16⟩ := h
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_right _ _) hg)
  have exp : memoryExpansionCost w.mem.activeSize 0 32 ≤ g := by omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hf
  have room2 : tail.length + 1 + 1 < maxStackDepth := hd
  have room1 := Nat.lt_of_succ_lt room2
  have room0 := Nat.lt_of_succ_lt room1
  have target : ((8 : EvmWord) + BitVec.ofNat 256 pc).toNat = pc + 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.le_add_right pc 8) hlimit)]
    change (8 + pc) % 2^256 = pc + 8
    rw [Nat.add_comm, Nat.mod_eq_of_lt hlimit]
  rw [runCancunFuel, linear_step _ .pc (by exact h0) rfl]
  simp (disch := decide) only [cancunApplyOp, List.length_cons,
    room1, decide_true, ↓reduceIte, gasBase, enough, Nat.add_sub_assoc, Nat.reduceSub]
  have p1 : (if (1 : Nat) == 0 then gasBase else gasVeryLow) = 3 := rfl
  have p0 : (if (0 : Nat) == 0 then gasBase else gasVeryLow) = 2 := rfl
  rw [runCancunFuel, linear_step _ (.push 1 8) (by exact h1) rfl]
  simp (disch := decide) only [cancunApplyOp, List.length_cons,
    room2, decide_true, ↓reduceIte, p1, enough, Nat.add_sub_assoc, Nat.reduceSub,
    Nat.add_assoc, Nat.reduceAdd]
  rw [runCancunFuel, linear_step _ .add (by exact h3) rfl]
  simp (disch := decide) only [cancunApplyOp, gasVeryLow,
    ↓reduceIte, enough, Nat.add_sub_assoc, Nat.reduceSub, Nat.add_assoc, Nat.reduceAdd]
  rw [runCancunFuel, linear_step _ .jumpi (by exact h4) rfl]
  cases ok with
  | false =>
    as_aux_lemma =>
      simp (disch := decide) only [cancunApplyOp, gasHigh,
        show (boolToWord false == 0#256) = true by rfl, ↓reduceIte, enough,
        Nat.add_sub_assoc, Nat.reduceSub, Nat.add_assoc, Nat.reduceAdd]
      rw [runCancunFuel, linear_step _ (.push 0 0) (by exact h5) rfl]
      simp (disch := decide) only [cancunApplyOp, room0,
        decide_true, ↓reduceIte, p0, enough, Nat.add_sub_assoc, Nat.reduceSub, Nat.add_assoc, Nat.reduceAdd]
      rw [runCancunFuel, linear_step _ (.push 0 0) (by exact h6) rfl]
      simp (disch := decide) only [cancunApplyOp, List.length_cons, room1,
        decide_true, ↓reduceIte, p0, enough, Nat.add_sub_assoc, Nat.reduceSub, Nat.add_assoc, Nat.reduceAdd]
      rw [runCancunFuel]
      simp only [jauneCancunStep, h7, cancunApplyOp,
        show memoryExpansionCost w.mem.activeSize (0 : EvmWord).toNat (0 : EvmWord).toNat = 0 from
          Nat.sub_self _,
        Nat.zero_le, decide_true, ↓reduceIte, mountedVerdict, hrevert, gasRemaining]
      exact ⟨rfl, rfl⟩
  | true =>
    as_aux_lemma =>
      simp (disch := decide) only [cancunApplyOp, gasHigh,
        show (boolToWord true == 0#256) = false by rfl, Bool.false_eq_true, target, hjump,
        ↓reduceIte, enough, Nat.add_sub_assoc, Nat.reduceSub]
      rw [runCancunFuel, linear_step _ .jumpdest (by exact h8) rfl]
      simp (disch := decide) only [cancunApplyOp, gasJumpdest,
        ↓reduceIte, enough, Nat.add_sub_assoc, Nat.reduceSub, Nat.add_assoc, Nat.reduceAdd]
      rw [runCancunFuel, linear_step _ (.push 1 1) (by exact h9) rfl]
      simp (disch := decide) only [cancunApplyOp, room0,
        decide_true, ↓reduceIte, p1, enough, Nat.add_sub_assoc, Nat.reduceSub, Nat.add_assoc, Nat.reduceAdd]
      rw [runCancunFuel, linear_step _ (.push 0 0) (by exact h11) rfl]
      simp (disch := decide) only [cancunApplyOp, List.length_cons, room1,
        decide_true, ↓reduceIte, p0, enough, Nat.add_sub_assoc, Nat.reduceSub, Nat.add_assoc, Nat.reduceAdd]
      rw [runCancunFuel, linear_step _ .mstore (by exact h12) rfl]
      simp (disch := decide) only [cancunApplyOp,
        show (0 : EvmWord).toNat = 0 from rfl, pay_store g _ exp, ↓reduceIte, store_left g _ exp, Nat.add_assoc, Nat.reduceAdd]
      rw [runCancunFuel, linear_step _ (.push 1 32) (by exact h13) rfl]
      simp (disch := decide) only [cancunApplyOp, room0,
        decide_true, ↓reduceIte, p1, enough, Nat.add_sub_assoc, Nat.reduceSub, Nat.add_assoc, Nat.reduceAdd]
      rw [runCancunFuel, linear_step _ (.push 0 0) (by exact h15) rfl]
      simp (disch := decide) only [cancunApplyOp, List.length_cons, room1,
        decide_true, ↓reduceIte, p0, enough, Nat.add_sub_assoc, Nat.reduceSub, Nat.add_assoc, Nat.reduceAdd]
      rw [runCancunFuel]
      simp only [jauneCancunStep, h16, cancunApplyOp,
        store_read_free w.mem,
        Nat.zero_le, decide_true, ↓reduceIte, mountedVerdict, hret, hend, beq_self_eq_true, gasRemaining]
      exact ⟨rfl, by congr 1; omega⟩

/-- Returning one word may grow memory, but only if no scratch word has
already been addressed. Both byte counts are rounded up by the mount. -/
private theorem return_price (n : Nat) :
    calcMemoryGasCost (max 32 n) =
      calcMemoryGasCost n + memoryExpansionCost n 0 32 := by
  have le := calcMemoryGasCost_mono (memorySizeAfterAccess_ge n 0 32)
  rw [memoryExpansionCost, Nat.add_sub_of_le le]
  have eq : ceilDiv (max 32 n) 32 = ceilDiv (memorySizeAfterAccess n 0 32) 32 := by
    change ceilDiv (max 32 n) 32 = ceilDiv (32 * max (ceilDiv n 32) (ceilDiv 32 32)) 32
    rw [ceilDiv_32_mul]
    rcases Nat.le_total 32 n with h|h
    · rw [Nat.max_eq_right h, Nat.max_eq_left (ceilDiv_le_of_le h)]
    · rw [Nat.max_eq_left h, Nat.max_eq_right (ceilDiv_le_of_le h)]
  simp only [calcMemoryGasCost, eq]


/-- Continue after an arbitrary shell. A scratch reservation by the shell
can only lower incremental memory charges. The bound below remains valid
without assumptions on the incoming memory contents or alignment. -/
theorem replay_exit (w : CancunWorld) (ops : List CancunOp) (ok : Bool)
    (s : List EvmWord × EvmMem) (tail : List EvmWord) (mem : EvmMem) (pc gas fuel : Nat)
    (hgas : bodyGas ops + calcMemoryGasCost (max 32 mem.activeSize) + 32 ≤ gas)
    (hf : ops.length + 11 ≤ fuel)
    (hcheck : checkLayout w.code pc s.1.length ops = true)
    (hrun : memRun w.calldata s ops = some (boolToWord ok :: tail, mem)) :
    mountedVerdict w.code (runCancunFuel fuel ⟨{w with stack := s.1, mem := s.2},gas,pc⟩) =
      some ok := by
  rw [return_price] at hgas
  have pay : bodyGas ops + (calcMemoryGasCost mem.activeSize -
      calcMemoryGasCost s.2.activeSize) ≤ gas := by omega
  obtain ⟨pc',hd,he,hr⟩ := replay_body w ops s (boolToWord ok :: tail, mem)
    pc gas hcheck hrun pay
  let g := gas - (bodyGas ops + (calcMemoryGasCost mem.activeSize - calcMemoryGasCost s.2.activeSize))
  have rem : 32 + memoryExpansionCost mem.activeSize 0 32 ≤ g := by unfold g; omega
  have time : 11 ≤ fuel - ops.length := Nat.le_sub_of_add_le' hf
  have add := Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ _) hf)
  rw [← add, runCancunFuel_add _ _ _ _ hr]
  exact (finish {w with mem} tail ok pc' g _ rem time hd he).1

private theorem from_empty (w : CancunWorld) (ops : List CancunOp) (ok : Bool)
    (tail : List EvmWord) (mem : EvmMem) (pc gas fuel : Nat)
    (hs : w.stack = []) (hm : w.mem = EvmMem.empty)
    (hgas : bodyGas ops + calcMemoryGasCost (max 32 mem.activeSize) + 32 ≤ gas)
    (hf : ops.length + 11 ≤ fuel)
    (hcheck : checkLayout w.code pc 0 ops = true)
    (hexec : memRun w.calldata ([],.empty) ops = some (boolToWord ok :: tail, mem)) :
    let out := runCancunFuel fuel ⟨w,gas,pc⟩
    mountedVerdict w.code out = some ok ∧
    gasRemaining out = some (gas - (bodyGas ops +
      (if ok then calcMemoryGasCost (max 32 mem.activeSize) + 32
       else calcMemoryGasCost mem.activeSize + 22))) := by
  dsimp only
  rw [return_price] at hgas ⊢
  have pay : bodyGas ops + (calcMemoryGasCost mem.activeSize -
      calcMemoryGasCost EvmMem.empty.activeSize) ≤ gas := by omega
  obtain ⟨pc',hd,he,hr⟩ := replay_body w ops ([], .empty) (boolToWord ok :: tail, mem)
    pc gas hcheck hexec pay
  let g := gas - (bodyGas ops + calcMemoryGasCost mem.activeSize)
  have run : runCancunFuel ops.length ⟨w,gas,pc⟩ =
      .next (frame {w with mem} (boolToWord ok :: tail) g pc') := by
    have st : {w with stack := [], mem := EvmMem.empty} = w := by rw [← hs, ← hm]
    simp only [st, show calcMemoryGasCost EvmMem.empty.activeSize = 0 from rfl, Nat.sub_zero] at hr
    exact hr
  have rem : 32 + memoryExpansionCost mem.activeSize 0 32 ≤ g := by unfold g; omega
  have time : 11 ≤ fuel - ops.length := Nat.le_sub_of_add_le' hf
  have finish' := finish { w with mem } tail ok pc' g (fuel - ops.length) rem time hd he
  have add := Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ _) hf)
  rw [← add, runCancunFuel_add _ _ _ _ run]
  refine ⟨finish'.1, finish'.2.trans ?_⟩
  change some (g - (if ok then 32 + memoryExpansionCost mem.activeSize 0 32 else 22)) = _
  unfold g
  cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] <;> omega

/-- Each decoded body instruction executes once. The measured charge includes
the jump destination, the memory expansion on success, and both exit paths.
The tail may contain arbitrary dead stack words. -/
theorem mounted_meter (code data : List UInt8) (ops : List CancunOp) (ok : Bool)
    (tail : List EvmWord) (gas : Nat) (hgas : bodyGas ops + 35 ≤ gas)
    (hvalid : validate code ops = true)
    (hrun : stackRun data [] ops = some (boolToWord ok :: tail)) :
    runMountedEvm code data gas = some ok ∧
    gasRemaining (mountedRun code data gas) = some (gas - (bodyGas ops + (if ok then 35 else 22))) := by
  let w := { (startFrame code data gas (fun _ => 0) (fun _ => 0)).world with isStatic := true }
  simp only [validate, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  have hg : bodyGas ops + calcMemoryGasCost (max 32 EvmMem.empty.activeSize) + 32 ≤ gas := by
    rw [Nat.add_assoc]
    exact hgas
  exact from_empty w ops ok tail .empty 0 gas code.length rfl rfl hg
    hvalid.1 hvalid.2 (memRun_pure hrun)

/-- A zero-valued invocation crosses the non-payable guard and pays the
exact final high-water mark of the successful or reverting path. -/
theorem mounted_mem_meter (code data : List UInt8) (ops : List CancunOp) (ok : Bool)
    (tail : List EvmWord) (mem : EvmMem) (gas : Nat)
    (hgas : 19 + bodyGas ops + calcMemoryGasCost (max 32 mem.activeSize) + 32 ≤ gas)
    (hprefix : ∃ suff, code = nonpayableGuard ++ suff)
    (hvalid : validateGuarded code ops = true)
    (hrun : memRun data ([],.empty) ops = some (boolToWord ok :: tail, mem)) :
    runMountedEvm code data gas = some ok ∧
    gasRemaining (mountedRun code data gas) =
      some (gas - (19 + bodyGas ops + (if ok then calcMemoryGasCost (max 32 mem.activeSize) + 32
        else calcMemoryGasCost mem.activeSize + 22))) := by
  let w := { (startFrame code data gas (fun _ => 0) (fun _ => 0)).world with isStatic := true }
  obtain ⟨suff,hcode⟩ := hprefix
  have h := run_nonpayable_zero w suff gas hcode rfl rfl (by omega)
  simp only [validateGuarded, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  have run : mountedRun code data gas = runCancunFuel (code.length - 5) ⟨w,gas-19,9⟩ := by
    change runCancunFuel code.length ⟨w,gas,0⟩ = _
    have add := Nat.add_sub_of_le (by omega : 5 ≤ code.length)
    rw [← add, runCancunFuel_add _ _ _ _ h, add]
  rw [runMountedEvm, run, Nat.add_assoc 19, Nat.sub_add_eq gas 19]
  exact from_empty w ops ok tail mem 9 (gas - 19) (code.length - 5)
    rfl rfl (by omega) (by omega) hvalid.2 hrun

/-- Providing just the price of the successful execution suffices for either
verdict, including a rejected input of any length. -/
theorem mounted_priced (code data : List UInt8) (ops : List CancunOp) (ok : Bool)
    (tail : List EvmWord) (gas : Nat) (hgas : bodyGas ops + 35 ≤ gas)
    (hvalid : validate code ops = true)
    (hrun : stackRun data [] ops = some (boolToWord ok :: tail)) :
    runMountedEvm code data gas = some ok := by
  exact (mounted_meter code data ops ok tail gas hgas hvalid hrun).1

theorem bodyGas_le (ops : List CancunOp) : bodyGas ops ≤ 8 * ops.length := by
  induction ops with
  | nil => exact Nat.le_refl _
  | cons op ops ih =>
    rw [bodyGas_cons, List.length_cons, Nat.mul_succ, Nat.add_comm _ 8]
    exact Nat.add_le_add (fee_bound op) ih

/-- A caller without an exact quotation can reserve eight gas per body
instruction and forty for the exit sequence. -/
theorem mounted_sound (code data : List UInt8) (ops : List CancunOp) (ok : Bool)
    (tail : List EvmWord) (gas : Nat) (hgas : 8 * ops.length + 40 ≤ gas)
    (hvalid : validate code ops = true)
    (hrun : stackRun data [] ops = some (boolToWord ok :: tail)) :
    runMountedEvm code data gas = some ok := by
  apply mounted_priced code data ops ok tail gas _ hvalid hrun
  exact Nat.le_trans (Nat.add_le_add (bodyGas_le ops) (by decide : 35 ≤ 40)) hgas

/-- The decoder checks both the projected instructions and the PC-relative
target. Mutating ISZERO into EQ or changing the delta 8 to 7 invalidates replay. -/
theorem replay_rejects_mutations :
    let code : List UInt8 := [0x36, 0x15] ++ suffix
    let ops : List CancunOp := [.calldatasize, .iszero]
    validate code ops = true ∧
    validate (code.set 1 0x14) ops = false ∧
    validate (code.set 4 7) ops = false := by
  decide +kernel

/-- One scheduled image reaches both verdicts. The success branch exactly
exhausts its 40 gas. The empty REVERT branch retains 13 gas. -/
theorem replay_meter_witness :
    let code : List UInt8 := [0x36, 0x15] ++ suffix
    runMountedEvm code [] 40 = some true ∧
    gasRemaining (mountedRun code [] 40) = some 0 ∧
    runMountedEvm code [1] 40 = some false ∧
    gasRemaining (mountedRun code [1] 40) = some 13 := by
  have hv := replay_rejects_mutations.1
  have a := mounted_meter _ [] _ true [] 40 (by decide) hv rfl
  have b := mounted_meter _ [1] _ false [] 40 (by decide) hv rfl
  exact ⟨a.1, a.2, b⟩

set_option maxHeartbeats 600000 in
/-- Every byte of the guard and both terminal paths is checked, including
all PUSH payloads. Modify one byte at a time to a different opcode or value. -/
theorem checkExit_all_bytes :
    checkExit suffix 0 = true ∧
    (List.range suffix.length).all (fun i =>
      !checkExit (suffix.set i (suffix.getD i 0 + 1)) 0) = true := by
  decide +kernel

/-- DUP16 reads the sixteenth word. SWAP16 exchanges the top and seventeenth
words. The preceding depths are too short for these operations. -/
theorem deepest_stack_shuffles :
    let xs := (List.range 16).map (BitVec.ofNat 256)
    stackStep [] xs (.dup 16) = some (15 :: xs) ∧
    stackStep [] xs.tail (.dup 16) = none ∧
    stackStep [] (99 :: xs) (.swap 16) = some (15 :: xs.set 15 99) ∧
    stackStep [] xs (.swap 16) = none := by
  decide +kernel

/-- A value-bearing call rejects at byte 7, before the body, even when the
runner supplies the full executable byte length as its instruction limit. -/
theorem mounted_nonpayable_rejects (w : CancunWorld) (gas : Nat)
    (hprefix : ∃ suff, w.code = nonpayableGuard ++ suff) (hs : w.stack = [])
    (hv : w.callvalue ≠ 0) (hg : 22 ≤ gas) :
    runCancunFuel w.code.length ⟨w,gas,0⟩ =
      .halted ⟨{w.rollback with stack := [], returnData := []},gas-22,7⟩ 1 := by
  obtain ⟨suff, hc⟩ := hprefix
  exact halted_extend (run_nonpayable_revert w suff gas hc hs hv hg)
    (by rw [hc, List.length_append, nonpayableGuard_length]; omega)

/-- At offset 1024 the 33rd active word incurs the first two units of
quadratic cost. Reloading it and writing the ABI result incur no additional
expansion. Exercise both exits with a true and a false ISZERO. -/
theorem scratch_meter_witness :
    let code := fun (v : UInt8) => nonpayableGuard ++
      ([0x60,v,0x61,4,0,0x52,0x61,4,0,0x51,0x15] ++ suffix)
    runMountedEvm (code 0) [] 170 = some true ∧
    gasRemaining (mountedRun (code 0) [] 170) = some 0 ∧
    runMountedEvm (code 1) [] 170 = some false ∧
    gasRemaining (mountedRun (code 1) [] 170) = some 10 := by
  intro code
  let ops := fun (v : EvmWord) => [CancunOp.push 1 v, .push 2 1024, .mstore,
    .push 2 1024, .mload, .iszero]
  let mem := fun (v : EvmWord) => ((EvmMem.empty.storeWord 1024 v).loadWord 1024).2
  have h₀ : validateGuarded (code 0) (ops 0) = true := by decide +kernel
  have h₁ : validateGuarded (code 1) (ops 1) = true := by decide +kernel
  have hpre (v : UInt8) : ∃ suff, code v = nonpayableGuard ++ suff := ⟨_, rfl⟩
  have a := mounted_mem_meter _ [] _ true [] (mem 0) 170 (by decide) (hpre 0) h₀ rfl
  have b := mounted_mem_meter _ [] _ false [] (mem 1) 170 (by decide) (hpre 1) h₁ rfl
  exact ⟨a.1, a.2.trans (by decide +kernel), b.1, b.2.trans (by decide +kernel)⟩

end Aurora.Target.JauneEvm.StackMount
end
