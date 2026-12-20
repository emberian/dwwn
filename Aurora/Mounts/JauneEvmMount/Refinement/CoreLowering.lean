module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Refinement.CoreProgram

set_option autoImplicit false
set_option maxRecDepth 4096

public section

namespace Aurora.Mounts.JauneEvmMount

open Aurora.Core.Syntax Aurora.Lift

variable {σ : AlgSig}

namespace CancunCore

variable {Φ : Context σ}

/-- Adding a fresh word to the environment preserves all lifted names. -/
theorem map_up (φ : PhiEnv Φ) (v : EvmWord) (r : Rows (V Φ)) :
    (r.map up).map (val (extend φ v)) = r.map (val φ) := by
  simp only [Rows.map, val_map_up, slots_up]

private theorem xor_word (a b : EvmWord) : a ^^^ b = evalBvBin .bitXor a b :=
  (evalBvBin_bitXor a b).symm

private theorem and_word (a b : EvmWord) : a &&& b = evalBvBin .bitAnd a b :=
  (evalBvBin_bitAnd a b).symm

set_option maxHeartbeats 490000 in
/-- Relate a single Core binding to the real Cancun transition, including
the exact charge. This statement is independent of the remaining code. -/
theorem emit_sound (φ : PhiEnv Φ) (st : MachineState) (r : Rows (V Φ)) (op : CancunOp)
    (s : CancunState) (w : CancunWorld) (spans : List (Nat × Nat)) (cost pc : Nat)
    (e : Emission Φ) (hr : WorldRel s.world (r.map (val φ)))
    (he : emit s.pc r op = some e)
    (ha : cancunApplyOp op s.world s.pc s.gasRem = some (w, spans, cost, pc)) :
    w.code = s.world.code ∧ pc = s.pc + cancunOpWidth op ∧
    ∃ v : EvmWord, Runs φ st e.1 v (debit st pc cost) ∧
      WorldRel w (e.2.map (val (extend φ v))) := by
  rcases hr with ⟨hs,hm,ho,hw⟩
  change s.world.stack = r.stack.map (val φ) at hs
  cases op <;> unfold emit at he
  case add | sub | mul | xorOp | andOp =>
    rcases h : r.stack with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;>
      simp only [binary, h] at he <;> cases he
    -- Keep the native instruction and the constructive expression evaluator
    -- aligned without reducing 256 iterations of their bit recurrences.
    simp only [cancunApplyOp, hs, h, List.map_cons, xor_word, and_word] at ha
    injection ha with hp
    cases hp
    refine ⟨rfl, rfl, _, billed_runs rfl rfl, ?_⟩
    simp only [WorldRel, Rows.map, List.map_cons, List.map_map]
    exact ⟨rfl, hm, ho, hw⟩
  case push n x =>
    dsimp only at he
    split at he <;> cases he
    simp only [cancunApplyOp] at ha
    split at ha
    · injection ha with hp
      cases hp
      refine ⟨rfl, Nat.add_assoc _ _ _, x, billed_runs rfl rfl, ?_⟩
      simp only [WorldRel, Rows.map, List.map_cons, List.map_map]
      exact ⟨congrArg (x :: ·) hs, hm, ho, hw⟩
    · contradiction
  case pop =>
    rcases h : r.stack with _ | ⟨x, xs⟩ <;> simp only [h] at he <;> cases he
    simp only [cancunApplyOp, hs, h, List.map_cons] at ha
    injection ha with hp
    cases hp
    refine ⟨rfl, rfl, val φ x, billed_runs rfl rfl, ?_⟩
    simp only [WorldRel, Rows.map, List.map_map]
    exact ⟨rfl, hm, ho, hw⟩
  case sload =>
    rcases h : r.stack with _ | ⟨k, xs⟩ <;> simp only [h] at he <;> cases he
    simp only [cancunApplyOp, hs, h, List.map_cons, hm, hw] at ha
    injection ha with hp
    cases hp
    let v := readSlots (r.map (val φ)).slots (val φ k)
    have hc := loadFee_runs (extend φ v) st (up k) (r.warm.map up)
    rw [val_map_up, val_up] at hc
    refine ⟨rfl, rfl, v, billed_runs (lookup_runs φ st k r.slots) hc, ?_⟩
    simp only [WorldRel, Rows.map, List.map_cons, List.map_map]
    exact ⟨rfl, rfl, ho, (warmed_cons _ _).symm⟩
  case sstore =>
    rcases h : r.stack with _ | ⟨k, _ | ⟨x, xs⟩⟩ <;> simp only [h] at he <;> cases he
    simp only [cancunApplyOp, hs, h, List.map_cons, hm, ho, hw] at ha
    split at ha
    · contradiction
    split at ha
    · contradiction
    injection ha with hp
    cases hp
    have hc := storeFee_runs (extend φ (val φ x)) st (up k) top (r.map up)
    dsimp only at hc
    rw [map_up, val_up] at hc
    refine ⟨rfl, rfl, val φ x, billed_runs rfl hc, ?_⟩
    simp only [WorldRel, Rows.map, List.map_cons, List.map_map]
    exact ⟨rfl, (readSlots_cons _ _ _).symm, rfl, (warmed_cons _ _).symm⟩
  all_goals contradiction

/-- The exact bytecode fetched on the straight-line path. PUSH steps skip
their immediate data. No state transition is assumed by this check. -/
@[expose] def DecodedAt (code : List UInt8) : Nat → List CancunOp → Prop
  | _, [] => True
  | pc, op::ops => decodeCancunAt code pc = op ∧ DecodedAt code (pc + cancunOpWidth op) ops

private theorem head_step {n : Nat} {s t : CancunState}
    (h : runCancunFuel (n+1) s = .next t) :
    ∃ mid, jauneCancunStep s = .next mid ∧ runCancunFuel n mid = .next t := by
  rw [runCancunFuel] at h
  cases he : jauneCancunStep s <;> rw [he] at h
  · exact ⟨_, rfl, h⟩
  all_goals cases h

theorem emit_next (φ : PhiEnv Φ) (st : MachineState) (r : Rows (V Φ)) (op : CancunOp)
    (s t : CancunState) (e : Emission Φ) (hr : CancunFullCoreStateRel s st (r.map (val φ)))
    (hg : s.gasRem < 2 ^ 64) (he : emit s.pc r op = some e)
    (hd : decodeCancunAt s.world.code s.pc = op)
    (hs : jauneCancunStep s = .next t) :
    t.world.code = s.world.code ∧ t.pc = s.pc + cancunOpWidth op ∧ t.gasRem < 2 ^ 64 ∧
    ∃ (v : EvmWord) (mid : MachineState), Runs φ st e.1 v mid ∧
      CancunFullCoreStateRel t mid (e.2.map (val (extend φ v))) := by
  obtain ⟨spans, cost, ha, hc, ht⟩ := jauneCancunStep_next_effect s t hs
  rw [hd] at ha
  obtain ⟨hcode, hp, v, hrun, hw⟩ :=
    emit_sound φ st r op s t.world spans cost t.pc e hr.2 he ha
  refine ⟨hcode, hp, ht.symm ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ _) hg,
    v, _, hrun, ⟨rfl, ?_⟩, hw⟩
  change st.regs evmCoreGasRegId - BitVec.ofNat 64 cost = BitVec.ofNat 64 t.gasRem
  rw [hr.1.2, ht, BitVec.ofNat_sub_ofNat_of_le _ _ (Nat.lt_of_le_of_lt hc hg) hc]

end CancunCore

open CancunCore

/-- For every accepted block and runtime environment, the Core term
simulates a successful execution of the fetched bytes. This includes
the stack tail, aliasing storage writes, and the exact dynamic gas debit.
The 64-bit bound applies only to gas. Operands and keys are unrestricted. -/
theorem compileCancunArithBlockToCore_sound (ops : List CancunOp) {Φ : Context σ}
    (r : Rows (V Φ)) (p : Program Φ) (φ : PhiEnv Φ)
    (s t : CancunState) (st : MachineState)
    (hc : compileCancunArithBlockToCore ops s.pc r = some p)
    (hd : DecodedAt s.world.code s.pc ops)
    (hr : CancunFullCoreStateRel s st (r.map (val φ)))
    (hg : s.gasRem < 2 ^ 64)
    (hs : runCancunFuel ops.length s = .next t) :
    ∃ z st', (evalSem φ .nil st p.term).1 = .ok z st' ∧
      CancunFullCoreStateRel t st' (p.layout.unpack z) := by
  induction ops generalizing Φ s st with
  | nil =>
    cases hc
    cases hs
    obtain ⟨z, h, hz⟩ := finish_runs φ st r
    exact ⟨z, st, h, hz.symm ▸ hr⟩
  | cons op ops ih =>
    obtain ⟨mid, hstep, htail⟩ := head_step hs
    obtain ⟨hfetch,hrest⟩ := hd
    rw [compileCancunArithBlockToCore] at hc
    cases he : emit s.pc r op with
    | none => rw [he] at hc; cases hc
    | some e =>
      rw [he] at hc
      obtain ⟨hcode,hpc,hgas,v,st₁,hval,hrel⟩ :=
        emit_next φ st r op s mid e hr hg he hfetch hstep
      have hdecode : DecodedAt mid.world.code mid.pc ops := by rw [hcode, hpc]; exact hrest
      change (Option.bind (compileCancunArithBlockToCore ops (s.pc + cancunOpWidth op) e.2)
        (fun q => some (q.bind e.1))) = some p at hc
      rw [← hpc] at hc
      cases hq : compileCancunArithBlockToCore ops mid.pc e.2 with
      | none => rw [hq] at hc; cases hc
      | some q =>
        rw [hq] at hc
        cases hc
        obtain ⟨z, st', hbody, hpost⟩ :=
          ih e.2 q (extend φ v) mid st₁ hq hdecode hrel hgas htail
        exact ⟨z, st', hval.bind (k := q.term) hbody, hpost⟩

namespace CancunCore

set_option backward.match.sparseCases false in
/-- Worst-case successful charge per accepted instruction. This is a
sufficient reserve. The compiled term itself charges the actual gas. -/
@[expose] def reserve : CancunOp → Nat
  | .sstore => gasColdSload + gasSstoreSet
  | .sload => gasColdSload
  | .mul => gasLow
  | .pop => gasBase
  | .push n _ => if n == 0 then gasBase else gasVeryLow
  | _ => gasVeryLow

@[expose] def budget : List CancunOp → Nat
  | [] => 0
  | op::ops => reserve op + budget ops

private theorem load_le (warm : Bool) : sloadGas warm ≤ gasColdSload := by
  cases warm <;> decide

private theorem store_le (warm : Bool) (orig cur x : EvmWord) :
    sstoreGas warm orig cur x ≤ gasColdSload + gasSstoreSet := by
  unfold sstoreGas
  cases warm <;> cases (orig == cur && cur != x) <;> cases (orig == 0#256) <;> decide

set_option maxHeartbeats 490000 in
private theorem next_of_reserve {Φ : Context σ} (s : CancunState) (r : Rows (V Φ))
    (op : CancunOp) (e : Emission Φ) (φ : PhiEnv Φ)
    (hs : s.world.stack = r.stack.map (val φ))
    (hw : s.world.isStatic = false)
    (hd : decodeCancunAt s.world.code s.pc = op)
    (he : emit s.pc r op = some e) (hg : reserve op ≤ s.gasRem) :
    ∃ t, jauneCancunStep s = .next t ∧ s.gasRem - reserve op ≤ t.gasRem ∧
      t.world.isStatic = false := by
  cases op <;> simp only [emit] at he
  case add | sub | mul | xorOp | andOp =>
    rcases h : r.stack with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;>
      simp only [binary, h] at he <;> cases he
    simp only [reserve] at hg ⊢
    simp only [jauneCancunStep, hd, cancunApplyOp, hs, h, List.map_cons,
      decide_eq_true hg, ↓reduceIte]
    exact ⟨_, rfl, Nat.le_refl _, hw⟩
  case push n x =>
    have hb : s.world.stack.length < maxStackDepth := by
      rw [hs, List.length_map]
      split at he
      · assumption
      · contradiction
    simp only [reserve] at hg ⊢
    simp only [jauneCancunStep, hd, cancunApplyOp, decide_eq_true hb,
      decide_eq_true hg, ↓reduceIte]
    exact ⟨_, rfl, Nat.le_refl _, hw⟩
  case pop =>
    rcases h : r.stack with _ | ⟨x, xs⟩ <;> simp only [h] at he <;> cases he
    simp only [reserve] at hg ⊢
    simp only [jauneCancunStep, hd, cancunApplyOp, hs, h, List.map_cons,
      decide_eq_true hg, ↓reduceIte]
    exact ⟨_, rfl, Nat.le_refl _, hw⟩
  case sload =>
    rcases h : r.stack with _ | ⟨k, xs⟩ <;> simp only [h] at he <;> cases he
    have hc := load_le (s.world.warmSlots (val φ k))
    simp only [jauneCancunStep, hd, cancunApplyOp, hs, h, List.map_cons,
      decide_eq_true (Nat.le_trans hc hg), ↓reduceIte]
    exact ⟨_, rfl, Nat.sub_le_sub_left hc _, hw⟩
  case sstore =>
    rcases h : r.stack with _ | ⟨k, _ | ⟨x, xs⟩⟩ <;> simp only [h] at he <;> cases he
    have hc := store_le (s.world.warmSlots (val φ k)) (s.world.origStorage (val φ k))
      (s.world.storage (val φ k)) (val φ x)
    have hstip := Nat.lt_of_lt_of_le (by decide : gasCallStipend < reserve .sstore) hg
    simp only [jauneCancunStep, hd, cancunApplyOp, hs, h, List.map_cons, hw,
      decide_eq_false (Nat.not_le_of_lt hstip), Bool.false_eq_true,
      decide_eq_true (Nat.le_trans hc hg), ↓reduceIte]
    exact ⟨_, rfl, Nat.sub_le_sub_left hc _, rfl⟩
  all_goals contradiction

end CancunCore

/-- Totality from checkable input conditions. No successful run is assumed:
the compiler has rejected underflows and overflow, and the worst-case
reserve includes the storage stipend sentry. -/
theorem compileCancunArithBlockToCore_total (ops : List CancunOp) {Φ : Context σ}
    (r : Rows (V Φ)) (p : Program Φ) (φ : PhiEnv Φ)
    (s : CancunState) (st : MachineState)
    (hc : compileCancunArithBlockToCore ops s.pc r = some p)
    (hd : DecodedAt s.world.code s.pc ops)
    (hr : CancunFullCoreStateRel s st (r.map (val φ)))
    (hg : s.gasRem < 2 ^ 64) (hw : s.world.isStatic = false)
    (hb : budget ops ≤ s.gasRem) :
    ∃ t z st', runCancunFuel ops.length s = .next t ∧
      Runs φ st p.term z st' ∧ CancunFullCoreStateRel t st' (p.layout.unpack z) := by
  suffices ∃ t, runCancunFuel ops.length s = .next t by
    obtain ⟨t, hrun⟩ := this
    obtain ⟨z, st', hterm, hpost⟩ :=
      compileCancunArithBlockToCore_sound ops r p φ s t st hc hd hr hg hrun
    exact ⟨t, z, st', hrun, hterm, hpost⟩
  induction ops generalizing Φ s st with
  | nil => exact ⟨s, rfl⟩
  | cons op ops ih =>
    obtain ⟨hfetch,hrest⟩ := hd
    rw [budget] at hb
    rw [compileCancunArithBlockToCore] at hc
    cases he : emit s.pc r op with
    | none => rw [he] at hc; cases hc
    | some e =>
      rw [he] at hc
      obtain ⟨mid,hstep,hcost,hwrite⟩ :=
        next_of_reserve s r op e φ hr.2.1 hw hfetch he (Nat.le_of_add_right_le hb)
      obtain ⟨hcode,hpc,hgas,v,st₁,_,hrel⟩ :=
        emit_next φ st r op s mid e hr hg he hfetch hstep
      have hdecode : DecodedAt mid.world.code mid.pc ops := by rw [hcode, hpc]; exact hrest
      change (Option.bind (compileCancunArithBlockToCore ops (s.pc + cancunOpWidth op) e.2)
        (fun q => some (q.bind e.1))) = some p at hc
      rw [← hpc] at hc
      cases hq : compileCancunArithBlockToCore ops mid.pc e.2 with
      | none => rw [hq] at hc; cases hc
      | some q =>
        have hb' : budget ops ≤ mid.gasRem := by omega
        rw [List.length_cons, runCancunFuel, hstep]
        exact ih e.2 q (extend φ v) mid st₁ hq hdecode hrel hgas hwrite hb'

namespace CancunCore

/-- One open compilation, shared by all four inputs. The computed key may
alias the separately supplied read key, even when the addition wraps. -/
abbrev AliasCtx (σ : AlgSig) : Context σ := Grow (Grow (Grow (Grow [])))

abbrev aliasRows : Rows (V (AliasCtx σ)) :=
  ⟨[top, up top, up (up top), up (up (up top))], [], [], []⟩

abbrev aliasOps : List CancunOp := [.add, .sstore, .sload]

@[expose] def aliasFrame (x y v k : EvmWord) : CancunState :=
  let s := startFrame [0x01, 0x55, 0x54] [] 24203 (readSlots []) (readSlots [])
  { s with world := { s.world with stack := [x,y,v,k] } }

@[expose] def aliasMachine (base : MachineState) : MachineState :=
  { base with pc := 0#64, regs := applyRegUpdates base.regs [(evmCoreGasRegId, 24203#64)] }

theorem alias_block (σ : AlgSig) (base : MachineState) :
    ∃ p : Program (AliasCtx σ), compileCancunArithBlockToCore aliasOps 0 aliasRows = some p ∧
      ∀ x y v k : EvmWord,
        let φ := extend (extend (extend (extend (.nil (Sig := σ)) k) v) y) x
        ∃ t z st', runCancunFuel 3 (aliasFrame x y v k) = .next t ∧
          Runs φ (aliasMachine base) p.term z st' ∧ CancunFullCoreStateRel t st' (p.layout.unpack z) := by
  refine ⟨_, rfl, ?_⟩
  intro x y v k φ
  exact compileCancunArithBlockToCore_total aliasOps aliasRows _ φ (aliasFrame x y v k)
    (aliasMachine base) rfl ⟨rfl,rfl,rfl,True.intro⟩
    ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩ (by change 24203 < 2 ^ 64; decide) rfl (by change budget aliasOps ≤ 24203; decide)

/-- A high-bit, wrapping key selects a write under the full entry ABI. -/
theorem alias_block_witness :
    let base : MachineState :=
      { regs := fun _ => 0#64, mem := fun _ _ => 0#64, pc := 0#64, transcript := [], squeezeCursor := 0, meter := 0 }
    let s := aliasFrame (BitVec.allOnes 256) 2#256 (BitVec.ofNat 256 (2^220)) 1#256
    let φ := extend (extend (extend (extend (.nil (Sig := stdAlgSig)) 1#256)
      (BitVec.ofNat 256 (2^220))) 2#256) (BitVec.allOnes 256)
    let r := aliasRows.map (val φ)
    ∃ p : Program (AliasCtx stdAlgSig), ∃ z st',
      WorldRel s.world r ∧ CancunFullCoreStateRel s (aliasMachine base) r ∧
      DecodedAt s.world.code s.pc aliasOps ∧
      Runs φ (aliasMachine base) p.term z st' ∧
      compileCancunArithBlockToCore aliasOps 0 aliasRows = some p := by
  intro base s φ r
  obtain ⟨p,hc,h⟩ := alias_block stdAlgSig base
  obtain ⟨_,z,st',_,hterm,_⟩ := h (BitVec.allOnes 256) 2#256 (BitVec.ofNat 256 (2^220)) 1#256
  exact ⟨p, z, st', ⟨rfl,rfl,rfl,rfl⟩, ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,
    ⟨rfl,rfl,rfl,True.intro⟩, hterm, hc⟩

end CancunCore
end Aurora.Mounts.JauneEvmMount
