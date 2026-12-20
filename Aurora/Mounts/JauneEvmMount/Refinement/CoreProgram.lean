module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Refinement.CoreStorage
public import Aurora.Mounts.JauneEvmMount.Refinement.GasAndStack

/-!
Core's architectural registers are 64-bit. A typed product result carries
the complete 256-bit stack and storage state, so neither keys nor values
pass through a machine-width register. Only the PC and gas use the small
register ABI. Every operation binds exactly one new Core word.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.match.sparseCases false

public section

namespace Aurora.Mounts.JauneEvmMount

open Aurora.Core.Syntax Aurora.Lift

variable {σ : AlgSig}

namespace CancunCore

variable {Φ : Context σ} {a : Ty σ}

@[expose] def tupleTy (a : Ty σ) : Nat → Ty σ
  | 0 => .unit
  | n+1 => .prod a (tupleTy a n)

@[expose] def pack : (es : List (Expr σ Φ [] a .pub)) →
    Expr σ Φ [] (tupleTy a es.length) .pub
  | [] => .litUnit .nil
  | e::es => .pair .nil e (pack es)

@[expose] def unpack (a : Ty σ) : (n : Nat) → (tupleTy a n).denote → List a.denote
  | 0, _ => []
  | n+1, p => p.1 :: unpack a n p.2

theorem unpack_pack (φ : PhiEnv Φ) (es : List (Expr σ Φ [] a .pub)) :
    unpack a es.length (evalExpr φ .nil (pack es)) = es.map (evalExpr φ .nil) := by
  induction es with
  | nil => rfl
  | cons e es ih => exact congrArg (List.cons (evalExpr φ .nil e)) ih

abbrev pairTy : Ty σ := .prod (.word 256) (.word 256)

structure Layout (σ : AlgSig) where
  depth : Nat
  slots : Nat
  orig  : Nat
  warm  : Nat

@[expose] def Layout.ty (l : Layout σ) : Ty σ :=
  .prod (tupleTy (.word 256) l.depth)
    (.prod (tupleTy pairTy l.slots)
      (.prod (tupleTy pairTy l.orig) (tupleTy (.word 256) l.warm)))

@[expose] def Layout.unpack (l : Layout σ) (z : l.ty.denote) : Rows EvmWord :=
  ⟨CancunCore.unpack (.word 256) l.depth z.1,
   CancunCore.unpack pairTy l.slots z.2.1,
   CancunCore.unpack pairTy l.orig z.2.2.1,
   CancunCore.unpack (.word 256) l.warm z.2.2.2⟩

structure Program (Φ : Context σ) where
  layout : Layout σ
  term : T Φ layout.ty

abbrev pairRef (p : V Φ × V Φ) : Expr σ Φ [] pairTy .pub :=
  .pair .nil (ref p.1) (ref p.2)

@[expose] def finish (r : Rows (V Φ)) : Program Φ :=
  let s := r.stack.map ref
  let m := r.slots.map pairRef
  let o := r.orig.map pairRef
  let w := r.warm.map ref
  ⟨⟨s.length, m.length, o.length, w.length⟩,
    ret (.pair .nil (pack s) (.pair .nil (pack m) (.pair .nil (pack o) (pack w))))⟩

theorem finish_runs (φ : PhiEnv Φ) (st : MachineState) (r : Rows (V Φ)) :
    ∃ z, Runs φ st (finish r).term z st ∧ (finish r).layout.unpack z = r.map (val φ) := by
  refine ⟨_, rfl, ?_⟩
  change Rows.mk
    (unpack (.word 256) _ (evalExpr φ .nil (pack (r.stack.map ref))))
    (unpack pairTy _ (evalExpr φ .nil (pack (r.slots.map pairRef))))
    (unpack pairTy _ (evalExpr φ .nil (pack (r.orig.map pairRef))))
    (unpack (.word 256) _ (evalExpr φ .nil (pack (r.warm.map ref)))) = _
  rw [unpack_pack, unpack_pack, unpack_pack, unpack_pack, List.map_map,
    List.map_map, List.map_map, List.map_map]
  rfl

/-- Commit the meter and the PC together after evaluating a word and its
charge. Register 0 is the same gas register used by the PC-only projection. -/
@[expose] def billed (pc : Nat) (rhs : T Φ (.word 256))
    (cost : T (Grow Φ) (.word 64)) : T Φ (.word 256) :=
  .letPhi .nil rhs <|
  .letPhi .nil cost <|
  .readReg evmCoreGasRegId .omega ⟨by decide, by decide⟩ <|
  let Δ : List (BindEntry σ) := [⟨.word 64, .omega, .pub⟩]
  let sp : SplitCtx Δ Δ Δ := .cons (by decide) (by decide) .nil
  let u : UnusedCtx Δ := .cons rfl .nil
  let gas : Expr σ ((.word 64,.pub)::Grow Φ) Δ (.word 64) .pub := .deltaVar (.here rfl rfl .nil)
  let debited := Expr.bvBin .sub sp gas (.phiVar (.here rfl) u)
  let writes := RegWriteBatch.cons evmCoreGasRegId sp debited (.nil u)
  .parCommit sp sp writes
    (some (.litAddr (BitVec.ofNat 64 pc) u)) (fun _ => u)
    (.ret (Nat.le_refl 0) (.phiVar (.there (.here rfl)) u))

@[expose] def debit (st : MachineState) (pc cost : Nat) : MachineState :=
  { st with
    pc := BitVec.ofNat 64 pc
    regs := applyRegUpdates st.regs [(evmCoreGasRegId, st.regs evmCoreGasRegId - BitVec.ofNat 64 cost)] }

theorem billed_runs {φ : PhiEnv Φ} {st : MachineState} {pc cost : Nat}
    {rhs : T Φ (.word 256)} {charge : T (Grow Φ) (.word 64)} {v : EvmWord}
    (h : Runs φ st rhs v st)
    (hc : Runs (extend φ v) st charge (BitVec.ofNat 64 cost) st) :
    Runs φ st (billed pc rhs charge) v (debit st pc cost) :=
  h.bind (hc.bind rfl)

abbrev Emission (Φ : Context σ) := T Φ (.word 256) × Rows (V (Grow Φ))

@[expose] def binary (op : BvBinOp) (gas pc : Nat) (r : Rows (V Φ)) : Option (Emission Φ) :=
  match r.stack with
  | x::y::xs =>
    some (billed (pc+1) (ret (.bvBin op .nil (ref x) (ref y))) (fee gas),
          { r.map up with stack := top :: xs.map up })
  | _ => none

/-- The stack layout is checked at compile time. Each pushed value becomes
a fresh SSA binding, even when a previous entry has the same runtime value. -/
@[expose] def emit (pc : Nat) (r : Rows (V Φ)) : CancunOp → Option (Emission Φ)
  | .add => binary .add gasVeryLow pc r
  | .sub => binary .sub gasVeryLow pc r
  | .mul => binary .mul gasLow pc r
  | .xorOp => binary .bitXor gasVeryLow pc r
  | .andOp => binary .bitAnd gasVeryLow pc r
  | .push n x =>
    if r.stack.length < maxStackDepth then
      some (billed (pc+1+n) (ret (.litWord x .nil)) (fee (if n == 0 then gasBase else gasVeryLow)),
          { r.map up with stack := top :: r.stack.map up })
    else none
  | .pop =>
    match r.stack with
    | x::xs => some (billed (pc+1) (ret (ref x)) (fee gasBase),
                     { r.map up with stack := xs.map up })
    | _ => none
  | .sload =>
    match r.stack with
    | k::xs =>
      some (billed (pc+1) (lookup k r.slots) (loadFee (up k) (r.warm.map up)),
        { r.map up with stack := top :: xs.map up, warm := up k :: r.warm.map up })
    | _ => none
  | .sstore =>
    match r.stack with
    | k::x::xs =>
      some (billed (pc+1) (ret (ref x)) (storeFee (up k) top (r.map up)),
        { r.map up with
          stack := xs.map up
          slots := (up k, top) :: r.slots.map (Prod.map up up)
          warm := up k :: r.warm.map up })
    | _ => none
  | _ => none

@[expose] def Program.bind (t : T Φ (.word 256)) (p : Program (Grow Φ)) : Program Φ :=
  ⟨p.layout, .letPhi .nil t p.term⟩

@[expose] def WorldRel (w : CancunWorld) (r : Rows EvmWord) : Prop :=
  w.stack = r.stack ∧ w.storage = readSlots r.slots ∧
  w.origStorage = readSlots r.orig ∧ w.warmSlots = warmed r.warm

end CancunCore

open CancunCore

/-- Lower a decoded straight-line Cancun block to one open Core term. The
names in the initial layout can denote arbitrary runtime 256-bit words.
Unsupported instructions and invalid stack effects return none. -/
@[expose] def compileCancunArithBlockToCore :
    List CancunOp → {Φ : Context σ} → Nat → Rows (V Φ) → Option (Program Φ)
  | [], _, _, r => some (finish r)
  | op::ops, _, pc, r => do
    let (t, next) ← emit pc r op
    let body ← compileCancunArithBlockToCore ops (pc + cancunOpWidth op) next
    return body.bind t

/-- The projection of the PC and remaining gas is extended to the whole
operand stack and extensional equality at *all* 256-bit storage keys. -/
@[expose] def CancunFullCoreStateRel (s : CancunState) (st : MachineState)
    (r : Rows EvmWord) : Prop :=
  CancunCoreStateRel s st ∧ WorldRel s.world r

end Aurora.Mounts.JauneEvmMount
