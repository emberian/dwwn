module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.SkewBlockCfg.Meter
public import Aurora.Proof.ProvableCircuit
public import Aurora.Exec.CircuitWholeViewZk
public import Aurora.Exec.CircuitWire

/-!
A transfer between persistent slots with a transient lock. The frame starts
with 50000 gas, both slots cold, the amount in slot 0 and all other cells zero.
A nonzero amount makes both write charges and the clear refund static. The
circuit checks that condition and binds the live words at the STOP boundary.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
@[expose] public section
namespace Aurora.Mounts.JauneEvmMount.SkewBlockCfg.Transfer

open Aurora.Lift
open Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Proof.ProvableCircuit

def lockOps : List CancunOp :=
  [.push 1 1, .push 0 0, .tstore, .push 0 0, .tload]

def moveOps : List CancunOp :=
  [.push 0 0, .sload, .push 0 0, .push 0 0, .sstore,
   .push 1 1, .sstore, .push 1 1, .sload]

def code : List UInt8 :=
  [0x60,1,0x5f,0x5d,0x5f,0x5c,
   0x5f,0x54,0x5f,0x5f,0x55,0x60,1,0x55,0x60,1,0x54,0x00]

structure Claim where
  source : EvmWord
  recipient : EvmWord
  lock : EvmWord
  balance : EvmWord
  guard : EvmWord
  gas : EvmWord
  pc : EvmWord
  refund : EvmWord
  deriving DecidableEq, Repr

def expected (amount : EvmWord) : Claim :=
  ⟨0, amount, 1, amount, 1, 22581, 17, 4800⟩

/-- Preserve the canonical low 192 bits and put bits 192 through 255 in a
second field element. The public input constructor fixes the unused limbs. -/
def pack (x : EvmWord) : GF192Word × GF192Word :=
  (ofSyntaxGF192 (word256ToGf192 x), ⟨UInt64.ofBitVec (x.extractLsb' 192 64), 0, 0⟩)

theorem pack_inj {x y : EvmWord} : pack x = pack y ↔ x = y := by
  constructor
  · intro h
    have h₀ := congrArg (fun p : GF192Word × GF192Word => p.1.w0.toBitVec.toNat) h
    have h₁ := congrArg (fun p : GF192Word × GF192Word => p.1.w1.toBitVec.toNat) h
    have h₂ := congrArg (fun p : GF192Word × GF192Word => p.1.w2.toBitVec.toNat) h
    have h₃ := congrArg (fun p : GF192Word × GF192Word => p.2.w0.toBitVec.toNat) h
    change (x.extractLsb' 0 64).toNat = (y.extractLsb' 0 64).toNat at h₀
    change (x.extractLsb' 64 64).toNat = (y.extractLsb' 64 64).toNat at h₁
    change (x.extractLsb' 128 64).toNat = (y.extractLsb' 128 64).toNat at h₂
    change (x.extractLsb' 192 64).toNat = (y.extractLsb' 192 64).toNat at h₃
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
      Nat.pow_zero, Nat.div_one] at h₀ h₁ h₂ h₃
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt
    have hy := y.isLt
    omega
  · exact congrArg pack

abbrev Bank := Array GF192Word
abbrev C := gf192RingModel
abbrev Pair := SparseAffine GF192Word × SparseAffine GF192Word
abbrev Bindings := List (Pair × Pair)

def flatten (xs : List EvmWord) : List GF192Word :=
  xs.flatMap fun x => [(pack x).1, (pack x).2]

def ports (amount : EvmWord) (c : Claim) : Array GF192Word :=
  (flatten [amount,c.source,c.recipient,c.lock,c.balance,c.guard,c.gas,c.pc,c.refund]).toArray

def input (i : Nat) : Pair := (Csr.leaf C (2*i), Csr.leaf C (2*i+1))
def aux (i : Nat) : Pair := (Csr.slot C (3+2*i), Csr.slot C (4+2*i))
def lit (x : EvmWord) : Pair := (Csr.lit (pack x).1, Csr.lit (pack x).2)

/-- The two forms name the producer. A known word may serve as a static
slot key. The input balance may be copied but never used as a static key. -/
structure Cell where
  forms : Pair
  known : Option EvmWord

def constant (x : EvmWord) : Cell := ⟨lit x, some x⟩

structure Layout where
  stack : List Cell := []
  storage : EvmWord → Cell := fun k => if k = 0 then ⟨input 0, none⟩ else constant 0
  transient : EvmWord → Cell := fun _ => constant 0
  copies : Bindings := []

/-- Materialize each opcode result in the baseline. The fast path keeps the
producer itself, across both region and storage boundaries. -/
def emit (materialize : Bool) (s : Layout) (x : Cell) : Layout × Cell :=
  if materialize then
    let dest := aux s.copies.length
    ({ s with copies := s.copies ++ [(dest, x.forms)] }, { x with forms := dest })
  else (s, x)

def lower (materialize : Bool) (s : Layout) (op : CancunOp) : Option Layout := do
  match op with
  | .push _ x =>
    let (t,v) := emit materialize s (constant x)
    return { t with stack := v :: t.stack }
  | .tload | .sload =>
    let key :: rest := s.stack | none
    let k ← key.known
    let (t,v) := emit materialize s (if op = .tload then s.transient k else s.storage k)
    return { t with stack := v :: rest }
  | .tstore | .sstore =>
    let key :: x :: rest := s.stack | none
    let k ← key.known
    let (t,v) := emit materialize s x
    if op = .tstore then
      return { t with stack := rest, transient := fun q => if q = k then v else t.transient q }
    else
      return { t with stack := rest, storage := fun q => if q = k then v else t.storage q }
  | _ => none

/-- The only amount-dependent comparisons in this schedule are against
zero. The entry rows below enforce the nonzero case used for pricing. -/
def remaining : Nat :=
  let pushes := 5 * gasBase + 3 * gasVeryLow
  let storage := sloadGas false + sstoreGas true 1 1 0 + sstoreGas false 0 0 1 + sloadGas true
  50000 - (pushes + 2 * gasWarmStorageRead + storage)

/-- The storage layout does not depend on the price profile. The caller
supplies the forms of the remaining gas and of the refund counter. -/
def compileWith (materialize : Bool) (gas refund : Pair) : Option Bindings := do
  let a ← lockOps.foldlM (lower materialize) {}
  let b ← moveOps.foldlM (lower materialize) a
  let [balance, guard] := b.stack | none
  let pc := ((lockOps ++ moveOps).map cancunOpWidth).sum
  return b.copies ++
    [(input 1, (b.storage 0).forms), (input 2, (b.storage 1).forms),
     (input 3, (b.transient 0).forms), (input 4, balance.forms), (input 5, guard.forms),
     (input 6, gas), (input 7, lit (BitVec.ofNat 256 pc)), (input 8, refund)]

def compile (materialize : Bool) : Option Bindings :=
  compileWith materialize (lit (BitVec.ofNat 256 remaining))
    (lit (BitVec.ofNat 256 (storeRefund 0 0 1 (storeRefund 1 1 0 0)).toNat))

def copyRows (b : Pair × Pair) : List (GateRow GF192Word) :=
  [⟨b.2.1, Csr.lit C.one, b.1.1⟩, ⟨b.2.2, Csr.lit C.one, b.1.2⟩]

/-- For low and high limbs L,H, the three private cells are c,i,p.
The equations H*c = p and (L+p)*i = 1 exclude precisely L = H = 0. -/
def entry : List (GateRow GF192Word) :=
  [⟨Csr.leaf C 1, Csr.slot C 0, Csr.slot C 2⟩,
   ⟨⟨C.zero, [(0,C.one)], [(2,C.one)]⟩, Csr.slot C 1, Csr.lit C.one⟩]

def gates (bs : Bindings) : ProvableCircuit GF192Word :=
  ⟨entry ++ bs.flatMap copyRows, 18⟩

def circuit : ProvableCircuit GF192Word := gates ((compile false).get (by rfl))
def perOpcode : ProvableCircuit GF192Word := gates ((compile true).get (by rfl))

def guarded (x : EvmWord) (tail : List GF192Word) : Bank :=
  if (pack x).1 = gf192Zero then
    (gf192One :: gf192InvExec (pack x).2 :: (pack x).2 :: tail).toArray
  else (gf192Zero :: gf192InvExec (pack x).1 :: gf192Zero :: tail).toArray

def witness (x : EvmWord) : Array GF192Word := guarded x []

def perOpcodeWitness (x : EvmWord) : Array GF192Word :=
  guarded x (flatten [1,0,1,0,1, 0,x,0,0,0,1,x,1,x])

theorem sizes (x : EvmWord) :
    perOpcode.numInputs = 18 ∧ circuit.numInputs = 18 ∧
    perOpcode.rows.length = 46 ∧ circuit.rows.length = 18 ∧
    (perOpcodeWitness x).size = 31 ∧ (witness x).size = 3 := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  unfold perOpcodeWitness witness guarded
  split <;> exact ⟨rfl,rfl⟩

/-- The private bank also has two input cells, c and i, which occur only
on the left and right of a row and are excluded from the destination count. -/
theorem destination_counts :
    numAuxWitnessWires perOpcode = 29 ∧ numAuxWitnessWires circuit = 1 := ⟨rfl,rfl⟩

private def Enabled (x : EvmWord) (w : Bank) : Prop :=
  C.mul (pack x).2 (w[0]?.getD C.zero) = w[2]?.getD C.zero ∧
  C.mul (C.add (pack x).1 (w[2]?.getD C.zero)) (w[1]?.getD C.zero) = C.one

private theorem enabled_ne {x : EvmWord} {w : Bank} (h : Enabled x w) : x ≠ 0 := by
  rintro rfl
  obtain ⟨h₁,h₂⟩ := h
  change C.mul C.zero _ = _ at h₁
  change C.mul (C.add C.zero _) _ = C.one at h₂
  rw [C.zero_mul] at h₁
  rw [← h₁, C.zero_add, C.zero_mul] at h₂
  exact (show (0 : UInt64) ≠ 1 by decide) (congrArg GF192Word.w0 h₂)

private theorem enabled_guarded {x : EvmWord} (h : x ≠ 0) (tail : List GF192Word) :
    Enabled x (guarded x tail) := by
  unfold guarded
  split
  · rename_i lo
    have hi : (pack x).2 ≠ gf192Zero := by
      intro e
      exact h (pack_inj.mp (Prod.ext lo e))
    change C.mul (pack x).2 C.one = (pack x).2 ∧
      C.mul (C.add (pack x).1 (pack x).2) (gf192InvExec (pack x).2) = C.one
    change (pack x).1 = C.zero at lo
    rw [lo, C.zero_add]
    exact ⟨C.mul_one _, gf192MulExec_inv_right _ hi⟩
  · rename_i lo
    change C.mul (pack x).2 C.zero = C.zero ∧
      C.mul (C.add (pack x).1 C.zero) (gf192InvExec (pack x).1) = C.one
    rw [C.add_zero]
    exact ⟨C.mul_zero _, gf192MulExec_inv_right _ lo⟩

private def read (p w : Bank) (a : Pair) :=
  (a.1.eval C p w, a.2.eval C p w)

private theorem read_input (p w : Bank) (i : Nat) :
    read p w (input i) = (p[2*i]?.getD C.zero, p[2*i+1]?.getD C.zero) := by
  simp only [read, input, Csr.leaf, SparseAffine.eval, List.foldr_cons, List.foldr_nil,
    evalCoeff, C.one_mul, C.add_zero]

private def atWire (w : Bank) (i : Nat) :=
  (w[3+2*i]?.getD C.zero, w[4+2*i]?.getD C.zero)

private theorem read_aux (p w : Bank) (i : Nat) :
    read p w (aux i) = atWire w i :=
  Prod.ext (Csr.read_slot C p w _) (Csr.read_slot C p w _)

private theorem read_lit (p w : Bank) (x : EvmWord) : read p w (lit x) = pack x := rfl

private theorem forall_nil {α : Type} (f : α → Prop) : (∀ x ∈ ([] : List α), f x) ↔ True := by
  simp

private theorem copy_iff (p w : Bank) (b : Pair × Pair) :
    (∀ g ∈ copyRows b, C.mul (g.left.eval C p w) (g.right.eval C p w) = g.out.eval C p w) ↔
      read p w b.1 = read p w b.2 := by
  have one : (Csr.lit C.one).eval C p w = C.one := rfl
  simp only [copyRows, List.forall_mem_cons, forall_nil, and_true, one, C.mul_one,
    read, Prod.mk.injEq]
  exact and_congr eq_comm eq_comm

private theorem entry_iff (x : EvmWord) (c : Claim) (w : Bank) :
    (∀ g ∈ entry, C.mul (g.left.eval C (ports x c) w) (g.right.eval C (ports x c) w) =
      g.out.eval C (ports x c) w) ↔ Enabled x w := by
  simp only [entry, List.forall_mem_cons, forall_nil, and_true, Csr.leaf, Csr.slot, Csr.lit,
    SparseAffine.eval, List.foldr_cons, List.foldr_nil, evalCoeff, C.one_mul, C.add_zero]
  rfl

private theorem gates_iff (bs : Bindings) (x : EvmWord) (c : Claim) (w : Bank) :
    (gates bs).evalClear C (ports x c) w = true ↔
    Enabled x w ∧ ∀ b ∈ bs, read (ports x c) w b.1 = read (ports x c) w b.2 := by
  rw [ProvableCircuit.evalClear_iff_rows]
  simp only [gates, List.forall_mem_append, List.forall_mem_flatMap, copy_iff, entry_iff]

private theorem cut_iff (x : EvmWord) (c : Claim) (w : Bank) :
    circuit.evalClear C (ports x c) w = true ↔ Enabled x w ∧ c = expected x := by
  have layout : (compile false).get (by rfl) =
      [(input 1, lit 0), (input 2, input 0), (input 3, lit 1),
       (input 4, input 0), (input 5, lit 1), (input 6, lit 22581),
       (input 7, lit 17), (input 8, lit 4800)] := rfl
  rw [circuit, gates_iff, layout]
  simp only [List.forall_mem_cons, forall_nil, and_true, read_input, read_lit]
  change (Enabled x w ∧ pack c.source = pack 0 ∧ pack c.recipient = pack x ∧
    pack c.lock = pack 1 ∧ pack c.balance = pack x ∧ pack c.guard = pack 1 ∧
    pack c.gas = pack 22581 ∧ pack c.pc = pack 17 ∧ pack c.refund = pack 4800) ↔ _
  cases c
  simp only [pack_inj, expected, Claim.mk.injEq]

theorem witness_iff (amount : EvmWord) (claim : Claim) :
    circuit.evalClear gf192RingModel (ports amount claim) (witness amount) = true ↔
      amount ≠ 0 ∧ claim = expected amount := by
  rw [cut_iff]
  exact and_congr ⟨enabled_ne, fun h => enabled_guarded h []⟩ Iff.rfl

/-- Existential satisfaction covers arbitrary private assignments, including
attempts to select the cheaper zero-transfer profile. -/
theorem eval_iff (amount : EvmWord) (claim : Claim) :
    (∃ w, circuit.evalClear gf192RingModel (ports amount claim) w = true) ↔
      amount ≠ 0 ∧ claim = expected amount := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨h,e⟩ := (cut_iff amount claim w).mp hw
    exact ⟨enabled_ne h, e⟩
  · exact fun h => ⟨witness amount, (witness_iff amount claim).mpr h⟩

/-- The baseline has one two-limb destination per opcode. In particular the
load in each region must read the preceding store rather than the input map. -/
private def Tape (x : EvmWord) (c : Claim) (w : Bank) : Prop :=
  atWire w 0 = pack 1 ∧ atWire w 1 = pack 0 ∧ atWire w 2 = atWire w 0 ∧
  atWire w 3 = pack 0 ∧ atWire w 4 = atWire w 2 ∧
  atWire w 5 = pack 0 ∧ atWire w 6 = pack x ∧ atWire w 7 = pack 0 ∧
  atWire w 8 = pack 0 ∧ atWire w 9 = atWire w 7 ∧ atWire w 10 = pack 1 ∧
  atWire w 11 = atWire w 6 ∧ atWire w 12 = pack 1 ∧ atWire w 13 = atWire w 11 ∧
  pack c.source = atWire w 9 ∧ pack c.recipient = atWire w 11 ∧
  pack c.lock = atWire w 2 ∧ pack c.balance = atWire w 13 ∧ pack c.guard = atWire w 4 ∧
  pack c.gas = pack 22581 ∧ pack c.pc = pack 17 ∧ pack c.refund = pack 4800

private theorem tape_iff (x : EvmWord) (c : Claim) (w : Bank) :
    perOpcode.evalClear C (ports x c) w = true ↔ Enabled x w ∧ Tape x c w := by
  have layout : (compile true).get (by rfl) =
      [(aux 0,lit 1), (aux 1,lit 0), (aux 2,aux 0), (aux 3,lit 0), (aux 4,aux 2),
       (aux 5,lit 0), (aux 6,input 0), (aux 7,lit 0), (aux 8,lit 0), (aux 9,aux 7),
       (aux 10,lit 1), (aux 11,aux 6), (aux 12,lit 1), (aux 13,aux 11),
       (input 1,aux 9), (input 2,aux 11), (input 3,aux 2), (input 4,aux 13),
       (input 5,aux 4), (input 6, lit 22581), (input 7, lit 17), (input 8, lit 4800)] := rfl
  rw [perOpcode, gates_iff, layout]
  simp only [List.forall_mem_cons, forall_nil, and_true, read_input, read_lit, read_aux]
  rfl

private theorem tape_sound {x : EvmWord} {c : Claim} {w : Bank} (h : Tape x c w) :
    c = expected x := by
  obtain ⟨t0, _, t2, _, t4, _, t6, t7, _, t9, _, t11, _, t13,
    src,dst,lock,bal,guard,gas,pc,refund⟩ := h
  rw [t9,t7] at src
  rw [t11,t6] at dst
  rw [t2,t0] at lock
  rw [t13,t11,t6] at bal
  rw [t4,t2,t0] at guard
  cases c
  rw [expected, Claim.mk.injEq]
  exact ⟨pack_inj.mp src, pack_inj.mp dst, pack_inj.mp lock, pack_inj.mp bal,
    pack_inj.mp guard, pack_inj.mp gas, pack_inj.mp pc, pack_inj.mp refund⟩

private theorem tape_complete (x : EvmWord) : Tape x (expected x) (perOpcodeWitness x) := by
  unfold perOpcodeWitness guarded
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem perOpcode_iff (x : EvmWord) (c : Claim) :
    (∃ w, perOpcode.evalClear gf192RingModel (ports x c) w = true) ↔
    (∃ w, circuit.evalClear gf192RingModel (ports x c) w = true) := by
  refine Iff.trans ?_ (eval_iff x c).symm
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨h,t⟩ := (tape_iff x c w).mp hw
    exact ⟨enabled_ne h, tape_sound t⟩
  · rintro ⟨h, rfl⟩
    exact ⟨perOpcodeWitness x, (tape_iff x (expected x) (perOpcodeWitness x)).mpr
      ⟨enabled_guarded h (flatten [1,0,1,0,1, 0,x,0,0,0,1,x,1,x]), tape_complete x⟩⟩

/-- Both circuits use the public input order in `ports`. The three
nonzero-test cells are private inputs, including the product H*c. -/
def statement (amount : EvmWord) (claim : Claim) : CircuitDynamicStatement where
  circuit := circuit
  pubInputs := ports amount claim
  numWires := 3

theorem statement_admitted (amount : EvmWord) (claim : Claim) :
    (statement amount claim).admitted = true := by rfl

/-- The shipped byte prover produces an accepted, decodable proof for this
assignment exactly on the nonzero transfer profile with the claimed outputs. -/
theorem byte_prover_iff (amount : EvmWord) (claim : Claim) (salt : Aurora.Prelude.Digest384) :
    let s := statement amount claim
    let w : CircuitDynamicWitness := ⟨witness amount, salt⟩
    (∃ raw, proveCircuitBytes384 s w = some raw ∧
      raw.size ≤ Wire.circuitProofBytes s.queries ∧ verifyCircuitBytes384 s raw = true ∧
      ∃ p, decodeCircuit384 s raw = some p ∧ p.root = commitCircuit384 s w) ↔
      amount ≠ 0 ∧ claim = expected amount := by
  intro s w
  apply (proveCircuitBytes384_iff s w).symm.trans
  have arity : w.privWires.size = s.numWires := (sizes amount).2.2.2.2.2
  have ok : s.admitted = true := statement_admitted amount claim
  rw [ValidCircuitWitness, ok, decide_eq_true arity, Bool.true_and, Bool.true_and]
  exact witness_iff amount claim

/-- An input with only the top bit set needs the high-limb branch.
Erasing that bit on the recipient is rejected for every witness. -/
theorem upper_balance_witness :
    let x := BitVec.ofNat 256 (2^255)
    circuit.evalClear gf192RingModel (ports x (expected x)) (witness x) = true ∧
    (∀ w, circuit.evalClear gf192RingModel
      (ports x {expected x with recipient := 0}) w = false) ∧
    (∀ w, circuit.evalClear gf192RingModel (ports 0 (expected 0)) w = false) := by
  intro x
  have hx : x ≠ 0 := by unfold x; decide
  refine ⟨(witness_iff _ _).mpr ⟨hx,rfl⟩, ?_, ?_⟩
  · intro w
    apply Bool.eq_false_iff.mpr
    intro h
    have e := ((eval_iff _ _).mp ⟨w,h⟩).2
    exact hx (congrArg Claim.recipient e).symm
  · intro w
    apply Bool.eq_false_iff.mpr
    intro h
    exact ((eval_iff _ _).mp ⟨w,h⟩).1 rfl

/-! ## The whole amount range

A zero amount makes both stores write the value already present. They are
priced as warm reads and earn no clear refund. One private flag selects
between the two static profiles, so a single circuit covers every amount. -/

/-- Same schedule as `remaining`, with both stores priced as no-ops. -/
def remainingZero : Nat :=
  let pushes := 5 * gasBase + 3 * gasVeryLow
  let storage := sloadGas false + sstoreGas true 0 0 0 + sstoreGas false 0 0 0 + sloadGas true
  50000 - (pushes + 2 * gasWarmStorageRead + storage)

def expectedZero : Claim := ⟨0, 0, 1, 0, 1, 45281, 17, 0⟩

/-- The boundary claim of the mounted execution at every amount. -/
def settled (amount : EvmWord) : Claim :=
  if amount = 0 then expectedZero else expected amount

/-- For limbs L,H the private cells are L⁻¹, zL, H⁻¹, zH and z. The rows
L*L⁻¹ = zL+1, L*zL = 0 and their twins on H force zL and zH to the zero
tests of the limbs, and z = zL*zH is one exactly at a zero amount. -/
def zeroTest : List (GateRow GF192Word) :=
  [⟨Csr.leaf C 0, Csr.slot C 0, ⟨C.one, [], [(1,C.one)]⟩⟩,
   ⟨Csr.leaf C 0, Csr.slot C 1, Csr.lit C.zero⟩,
   ⟨Csr.leaf C 1, Csr.slot C 2, ⟨C.one, [], [(3,C.one)]⟩⟩,
   ⟨Csr.leaf C 1, Csr.slot C 3, Csr.lit C.zero⟩,
   ⟨Csr.slot C 1, Csr.slot C 3, Csr.slot C 4⟩]

/-- Affine selection by the flag in private cell four. In characteristic
two the form a + (a+b)*z is a at z = 0 and b at z = 1. -/
def choose (nonzero zero : EvmWord) : Pair :=
  (⟨(pack nonzero).1, [], [(4, C.add (pack nonzero).1 (pack zero).1)]⟩,
   ⟨(pack nonzero).2, [], [(4, C.add (pack nonzero).2 (pack zero).2)]⟩)

def totalBindings : Option Bindings :=
  compileWith false
    (choose (BitVec.ofNat 256 remaining) (BitVec.ofNat 256 remainingZero))
    (choose (BitVec.ofNat 256 (storeRefund 0 0 1 (storeRefund 1 1 0 0)).toNat)
      (BitVec.ofNat 256 (storeRefund 0 0 0 (storeRefund 0 0 0 0)).toNat))

def totalGates (bs : Bindings) : ProvableCircuit GF192Word :=
  ⟨zeroTest ++ bs.flatMap copyRows, 18⟩

def total : ProvableCircuit GF192Word := totalGates (totalBindings.get (by rfl))

def totalWitness (x : EvmWord) : Array GF192Word :=
  let zL := if (pack x).1 = gf192Zero then gf192One else gf192Zero
  let zH := if (pack x).2 = gf192Zero then gf192One else gf192Zero
  #[gf192InvExec (pack x).1, zL, gf192InvExec (pack x).2, zH, C.mul zL zH]

private def ZeroFlag (x : EvmWord) (w : Bank) : Prop :=
  C.mul (pack x).1 (w[0]?.getD C.zero) = C.add (w[1]?.getD C.zero) C.one ∧
  C.mul (pack x).1 (w[1]?.getD C.zero) = C.zero ∧
  C.mul (pack x).2 (w[2]?.getD C.zero) = C.add (w[3]?.getD C.zero) C.one ∧
  C.mul (pack x).2 (w[3]?.getD C.zero) = C.zero ∧
  C.mul (w[1]?.getD C.zero) (w[3]?.getD C.zero) = w[4]?.getD C.zero

private theorem add_self (a : GF192Word) : C.add a a = C.zero := C.add_left_neg a

private theorem one_of_zero_eq {a : GF192Word} (h : C.zero = C.add a C.one) : a = C.one :=
  calc a = C.add a C.zero := (C.add_zero a).symm
    _ = C.add a (C.add C.one C.one) := by rw [add_self]
    _ = C.add (C.add a C.one) C.one := (C.add_assoc a C.one C.one).symm
    _ = C.add C.zero C.one := by rw [← h]
    _ = C.one := C.zero_add C.one

private theorem zero_of_mul {a b : GF192Word} (ha : a ≠ gf192Zero) (h : C.mul a b = C.zero) :
    b = C.zero := by
  have inv : C.mul (gf192InvExec a) a = C.one :=
    (C.mul_comm _ _).trans (gf192MulExec_inv_right a ha)
  calc b = C.mul C.one b := (C.one_mul b).symm
    _ = C.mul (C.mul (gf192InvExec a) a) b := by rw [inv]
    _ = C.mul (gf192InvExec a) (C.mul a b) := C.mul_assoc _ _ _
    _ = C.mul (gf192InvExec a) C.zero := by rw [h]
    _ = C.zero := C.mul_zero _

private theorem flag_zero {w : Bank} (h : ZeroFlag 0 w) : w[4]?.getD C.zero = C.one := by
  obtain ⟨lo, _, hi, _, prod⟩ := h
  change C.mul C.zero _ = _ at lo hi
  rw [C.zero_mul] at lo hi
  rw [one_of_zero_eq lo, one_of_zero_eq hi, C.one_mul] at prod
  exact prod.symm

private theorem flag_nonzero {x : EvmWord} {w : Bank} (hx : x ≠ 0) (h : ZeroFlag x w) :
    w[4]?.getD C.zero = C.zero := by
  obtain ⟨_, lo, _, hi, prod⟩ := h
  by_cases low : (pack x).1 = gf192Zero
  · have high : (pack x).2 ≠ gf192Zero := fun e => hx (pack_inj.mp (Prod.ext low e))
    rw [zero_of_mul high hi, C.mul_zero] at prod
    exact prod.symm
  · rw [zero_of_mul low lo, C.zero_mul] at prod
    exact prod.symm

private theorem flag_witness (x : EvmWord) : ZeroFlag x (totalWitness x) := by
  have half (a : GF192Word) :
      C.mul a (gf192InvExec a) = C.add (if a = gf192Zero then gf192One else gf192Zero) C.one ∧
      C.mul a (if a = gf192Zero then gf192One else gf192Zero) = C.zero := by
    by_cases z : a = gf192Zero
    · subst z
      rw [if_pos rfl]
      exact ⟨(C.zero_mul _).trans (add_self C.one).symm, C.zero_mul _⟩
    · rw [if_neg z]
      exact ⟨(gf192MulExec_inv_right a z).trans (C.zero_add C.one).symm, C.mul_zero a⟩
  change C.mul (pack x).1 (gf192InvExec (pack x).1) =
      C.add (if (pack x).1 = gf192Zero then gf192One else gf192Zero) C.one ∧
    C.mul (pack x).1 (if (pack x).1 = gf192Zero then gf192One else gf192Zero) = C.zero ∧
    C.mul (pack x).2 (gf192InvExec (pack x).2) =
      C.add (if (pack x).2 = gf192Zero then gf192One else gf192Zero) C.one ∧
    C.mul (pack x).2 (if (pack x).2 = gf192Zero then gf192One else gf192Zero) = C.zero ∧ _
  exact ⟨(half (pack x).1).1, (half (pack x).1).2, (half (pack x).2).1, (half (pack x).2).2, rfl⟩

private theorem zeroTest_iff (x : EvmWord) (c : Claim) (w : Bank) :
    (∀ g ∈ zeroTest, C.mul (g.left.eval C (ports x c) w) (g.right.eval C (ports x c) w) =
      g.out.eval C (ports x c) w) ↔ ZeroFlag x w := by
  simp only [zeroTest, List.forall_mem_cons, forall_nil, and_true, Csr.leaf, Csr.slot, Csr.lit,
    SparseAffine.eval, List.foldr_cons, List.foldr_nil, evalCoeff, C.one_mul, C.add_zero]
  rfl

private theorem totalGates_iff (bs : Bindings) (x : EvmWord) (c : Claim) (w : Bank) :
    (totalGates bs).evalClear C (ports x c) w = true ↔
    ZeroFlag x w ∧ ∀ b ∈ bs, read (ports x c) w b.1 = read (ports x c) w b.2 := by
  rw [ProvableCircuit.evalClear_iff_rows]
  simp only [totalGates, List.forall_mem_append, List.forall_mem_flatMap, copy_iff, zeroTest_iff]

private theorem read_choose (p w : Bank) (a b : EvmWord) :
    read p w (choose a b) =
      (C.add (C.mul (C.add (pack a).1 (pack b).1) (w[4]?.getD C.zero)) (pack a).1,
       C.add (C.mul (C.add (pack a).2 (pack b).2) (w[4]?.getD C.zero)) (pack a).2) := rfl

private theorem cancel_first (u v : GF192Word) : C.add (C.add u v) u = v := by
  rw [C.add_comm u v, C.add_assoc, add_self, C.add_zero]

private theorem choose_at_one (p w : Bank) (a b : EvmWord) (flag : w[4]?.getD C.zero = C.one) :
    read p w (choose a b) = pack b := by
  rw [read_choose, flag, C.mul_one, C.mul_one, cancel_first, cancel_first]

private theorem choose_at_zero (p w : Bank) (a b : EvmWord) (flag : w[4]?.getD C.zero = C.zero) :
    read p w (choose a b) = pack a := by
  rw [read_choose, flag, C.mul_zero, C.mul_zero, C.zero_add, C.zero_add]

private theorem total_cut_iff (x : EvmWord) (c : Claim) (w : Bank) :
    total.evalClear C (ports x c) w = true ↔ ZeroFlag x w ∧ c = settled x := by
  have layout : totalBindings.get (by rfl) =
      [(input 1, lit 0), (input 2, input 0), (input 3, lit 1),
       (input 4, input 0), (input 5, lit 1), (input 6, choose 22581 45281),
       (input 7, lit 17), (input 8, choose 4800 0)] := rfl
  rw [total, totalGates_iff, layout]
  simp only [List.forall_mem_cons, forall_nil, and_true, read_input, read_lit]
  change (ZeroFlag x w ∧ pack c.source = pack 0 ∧ pack c.recipient = pack x ∧
    pack c.lock = pack 1 ∧ pack c.balance = pack x ∧ pack c.guard = pack 1 ∧
    pack c.gas = read (ports x c) w (choose 22581 45281) ∧ pack c.pc = pack 17 ∧
    pack c.refund = read (ports x c) w (choose 4800 0)) ↔ _
  constructor
  · rintro ⟨flag, src, dst, lock, bal, guard, gas, pc, refund⟩
    refine ⟨flag, ?_⟩
    by_cases hx : x = 0
    · subst hx
      have one := flag_zero flag
      rw [choose_at_one _ _ _ _ one] at gas
      rw [choose_at_one _ _ _ _ one] at refund
      have e : settled (0 : EvmWord) = expectedZero := if_pos rfl
      cases c
      rw [e, expectedZero, Claim.mk.injEq]
      exact ⟨pack_inj.mp src, pack_inj.mp dst, pack_inj.mp lock, pack_inj.mp bal,
        pack_inj.mp guard, pack_inj.mp gas, pack_inj.mp pc, pack_inj.mp refund⟩
    · have zero := flag_nonzero hx flag
      rw [choose_at_zero _ _ _ _ zero] at gas
      rw [choose_at_zero _ _ _ _ zero] at refund
      have e : settled x = expected x := if_neg hx
      cases c
      rw [e, expected, Claim.mk.injEq]
      exact ⟨pack_inj.mp src, pack_inj.mp dst, pack_inj.mp lock, pack_inj.mp bal,
        pack_inj.mp guard, pack_inj.mp gas, pack_inj.mp pc, pack_inj.mp refund⟩
  · rintro ⟨flag, rfl⟩
    by_cases hx : x = 0
    · subst hx
      have one := flag_zero flag
      have e : settled (0 : EvmWord) = expectedZero := if_pos rfl
      rw [e]
      exact ⟨flag, rfl, rfl, rfl, rfl, rfl, (choose_at_one _ _ _ _ one).symm, rfl,
        (choose_at_one _ _ _ _ one).symm⟩
    · have zero := flag_nonzero hx flag
      have e : settled x = expected x := if_neg hx
      rw [e]
      exact ⟨flag, rfl, rfl, rfl, rfl, rfl, (choose_at_zero _ _ _ _ zero).symm, rfl,
        (choose_at_zero _ _ _ _ zero).symm⟩

theorem totalWitness_iff (amount : EvmWord) (claim : Claim) :
    total.evalClear gf192RingModel (ports amount claim) (totalWitness amount) = true ↔
      claim = settled amount := by
  rw [total_cut_iff]
  exact ⟨fun h => h.2, fun h => ⟨flag_witness amount, h⟩⟩

/-- Existential satisfaction over arbitrary private assignments, at every
amount. A nonzero amount cannot select the cheaper no-op profile, and a zero
amount cannot claim the clear refund. -/
theorem total_iff (amount : EvmWord) (claim : Claim) :
    (∃ w, total.evalClear gf192RingModel (ports amount claim) w = true) ↔
      claim = settled amount := by
  constructor
  · rintro ⟨w, hw⟩
    exact ((total_cut_iff amount claim w).mp hw).2
  · exact fun h => ⟨totalWitness amount, (totalWitness_iff amount claim).mpr h⟩

/-- The static-price circuit has no satisfying assignment at a zero amount,
for any claim and any private bank. -/
theorem zero_amount_rejected (claim : Claim) (w : Array GF192Word) :
    circuit.evalClear gf192RingModel (ports 0 claim) w = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact ((eval_iff 0 claim).mp ⟨w, h⟩).1 rfl

/-- Five flag rows replace the two entry rows. One satisfied product
destination is added to the private bank. -/
theorem total_sizes (x : EvmWord) :
    total.numInputs = 18 ∧ total.rows.length = 21 ∧ (totalWitness x).size = 5 :=
  ⟨rfl, rfl, rfl⟩

end Aurora.Mounts.JauneEvmMount.SkewBlockCfg.Transfer
end
