module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Evolution.SkewRatchet
public import Aurora.Rewrite.EqSat.Emit
public import Aurora.Rewrite.AurmCertEmit.GoalDigest
public import Aurora.Lithium.ZkBook.Execution
public import Aurora.Lithium.ZkBook.Witness
import all Aurora.OS.Evolution.SkewRatchet
public import Aurora.Core.JudgeSpec.ConvTape
public import Aurora.MicroKernel.AurmArena
import all Aurora.Core.ABTAndCAM.Node
import all Aurora.Core.ABTAndCAM.Operators
import all Aurora.Core.ABTAndCAM.Kernel

set_option autoImplicit false
public section

namespace Aurora.OS.Evolution

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge
open Aurora.MicroKernel.AuroracMicro

/-- The arithmetic shared by policy generation and the private conversion tape.
Each number occupies a single literal payload, independent of its magnitude. -/
structure RatchetWords where
  oldCost : UInt64
  newCost : UInt64
  requiredDrop : UInt64
  oldWcet : UInt64
  newWcet : UInt64
  oldObs : UInt64
  newObs : UInt64
  realizeWcet : UInt64
  realizeBudget : UInt64
  deriving DecidableEq, Repr

namespace RatchetWords

/-- The same five additions drive the policy check, kernel tape and book witness.
The first two allow a larger saving than the required minimum. -/
@[expose] def triples (w : RatchetWords) : List (UInt64 × UInt64 × UInt64) :=
  let subtotal := w.newCost + w.requiredDrop
  [(w.newCost, w.requiredDrop, subtotal),
   (subtotal, w.oldCost - subtotal, w.oldCost),
   (w.newWcet, w.oldWcet - w.newWcet, w.oldWcet),
   (w.newObs, w.oldObs - w.newObs, w.oldObs),
   (w.realizeWcet, w.realizeBudget - w.realizeWcet, w.realizeBudget)]

/-- The kernel's word addition is modular. Requiring the first operand to
fit the result lets us check the remaining slack by exact subtraction. -/
@[expose] def exactAdd (t : UInt64 × UInt64 × UInt64) : Bool :=
  decide (t.1 ≤ t.2.2 ∧ t.2.1 = t.2.2 - t.1)

theorem exactAdd_iff (a b c : UInt64) :
    exactAdd (a, b, c) = true ↔ a.toNat + b.toNat = c.toNat := by
  change decide (a ≤ c ∧ b = c - a) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨le, rfl⟩
    rw [UInt64.toNat_sub_of_le _ _ le]
    exact Nat.add_sub_of_le (UInt64.le_iff_toNat_le.mp le)
  · intro h
    have le : a ≤ c := UInt64.le_iff_toNat_le.mpr (by omega)
    refine ⟨le, UInt64.toNat_inj.mp ?_⟩
    rw [UInt64.toNat_sub_of_le _ _ le]
    omega

private theorem slack_iff (a b : UInt64) :
    exactAdd (a, b - a, b) = true ↔ a.toNat ≤ b.toNat := by
  change decide (a ≤ b ∧ b - a = b - a) = true ↔ _
  rw [decide_eq_true_eq, and_iff_left (rfl : b - a = b - a), UInt64.le_iff_toNat_le]

@[expose] def check (w : RatchetWords) : Bool :=
  decide (0 < w.requiredDrop) && w.triples.all exactAdd

theorem check_iff (w : RatchetWords) :
    w.check = true ↔
      0 < w.requiredDrop.toNat ∧
      w.newCost.toNat + w.requiredDrop.toNat ≤ w.oldCost.toNat ∧
      w.newWcet.toNat ≤ w.oldWcet.toNat ∧ w.newObs.toNat ≤ w.oldObs.toNat ∧
      w.realizeWcet.toNat ≤ w.realizeBudget.toNat := by
  simp only [check, triples, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_zero]
  rw [exactAdd_iff, slack_iff, slack_iff, slack_iff, slack_iff]
  constructor
  · rintro ⟨pos, e, bound, rest⟩
    exact ⟨pos, Nat.le_trans (Nat.le_of_eq e) bound, rest⟩
  · rintro ⟨pos, bound, rest⟩
    have small := Nat.lt_of_le_of_lt bound w.oldCost.toNat_lt
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt small]
    exact ⟨pos, rfl, bound, rest⟩

/-- Refuse truncation at the boundary with the cost profiler. -/
@[expose] def ofNat? (oldCost newCost requiredDrop oldWcet newWcet oldObs newObs
    realizeWcet realizeBudget : Nat) : Option RatchetWords :=
  let w : RatchetWords := ⟨oldCost.toUInt64, newCost.toUInt64, requiredDrop.toUInt64,
    oldWcet.toUInt64, newWcet.toUInt64, oldObs.toUInt64, newObs.toUInt64,
    realizeWcet.toUInt64, realizeBudget.toUInt64⟩
  if w.check = true ∧
      w.oldCost.toNat = oldCost ∧ w.newCost.toNat = newCost ∧
      w.requiredDrop.toNat = requiredDrop ∧
      w.oldWcet.toNat = oldWcet ∧ w.newWcet.toNat = newWcet ∧
      w.oldObs.toNat = oldObs ∧ w.newObs.toNat = newObs ∧
      w.realizeWcet.toNat = realizeWcet ∧ w.realizeBudget.toNat = realizeBudget
  then some w else none

theorem ofNat?_sound {oldCost newCost requiredDrop oldWcet newWcet oldObs newObs
    realizeWcet realizeBudget : Nat} {w : RatchetWords}
    (h : ofNat? oldCost newCost requiredDrop oldWcet newWcet oldObs newObs
      realizeWcet realizeBudget = some w) :
    w.check = true ∧
    w.oldCost.toNat = oldCost ∧ w.newCost.toNat = newCost ∧
    w.requiredDrop.toNat = requiredDrop ∧
    w.oldWcet.toNat = oldWcet ∧ w.newWcet.toNat = newWcet ∧
    w.oldObs.toNat = oldObs ∧ w.newObs.toNat = newObs ∧
    w.realizeWcet.toNat = realizeWcet ∧ w.realizeBudget.toNat = realizeBudget := by
  unfold ofNat? at h
  dsimp only at h
  split at h
  · rename_i ok
    cases Option.some.inj h
    exact ok
  · cases h

/-- While building the bare wire array, resolve exact structural equality
before appending. This keeps every earlier handle stable. -/
@[expose] def internNode (nodes : Array ArenaNode24) (nd : ArenaNode24) :
    Array ArenaNode24 × Nat :=
  match nodes.findIdx? (fun n => decide (n = nd)) with
  | some i => (nodes, i)
  | none => (nodes.push nd, nodes.size)

@[expose] def internLit (nodes : Array ArenaNode24) (v : UInt64) : Array ArenaNode24 × Nat :=
  internNode nodes (.opNode (.kernel (.Prim64 (.lit v))) [] 1 false)

@[expose] def internBin (nodes : Array ArenaNode24) (op : BinPrim64) (a b : Nat) :
    Array ArenaNode24 × Nat :=
  internNode nodes (.opNode (.kernel (.Prim64 (.bin op))) [(0, a), (0, b)] 1 false)

/-- Every pair selects an addition node and its result literal. -/
@[expose] def appendFolds (w : RatchetWords) (nodes : Array ArenaNode24) :
    Array ArenaNode24 × List (Nat × Nat) :=
  w.triples.foldl (fun (acc : Array ArenaNode24 × List (Nat × Nat)) t =>
    let (ns, a) := internLit acc.1 t.1
    let (ns, b) := internLit ns t.2.1
    let (ns, lhs) := internBin ns .add a b
    let (ns, rhs) := internLit ns t.2.2
    (ns, acc.2 ++ [(lhs, rhs)])) (nodes, [])

@[expose] def tape (w : RatchetWords) (foldings : List (Nat × Nat)) : Array ConvTapeStep :=
  (w.triples.zipWith (fun t (h : Nat × Nat) => ConvTapeStep.prim64Bin .add t.1 t.2.1 h.1 h.2)
    foldings).toArray

/-- Replay the same five slots used for the rank-one folding rows, with
the two literal operands of each step fixed by the policy. -/
@[expose] def checkFolds (w : RatchetWords) (nodes : Array ArenaNode24)
    (foldings : List (Nat × Nat)) : Bool :=
  w.check && decide (foldings.length = w.triples.length) &&
    match toCamArena? nodes with
    | none => false
    | some arena =>
      (checkConvTape arena (fun _ => none) (fun _ => false) (w.tape foldings)).isSome

/-- The modular equality 0xffffffffffffffff + 1 = 0 cannot justify a drop. -/
theorem reject_wrapping_drop :
    (RatchetWords.mk 10 0xffffffffffffffff 1 2 2 0 0 1 1).check = false := by decide

end RatchetWords
end Aurora.OS.Evolution

namespace Aurora.OS.Evolution

open Aurora.Core Aurora.Core.Syntax Aurora.Meta.SkewTower

section HolderExit

variable {A C : CompCat} {spec : AbstractFloorSpec A} {B : ConcreteSkewBundle A C}

/-- The live exit recovers along the observation of the holder's own run: it departs from
that observation point and its recovery leg is that observation's slack. No seed representative
of the abstract state is consulted. -/
theorem executeLiveExit_departs_at_observation (live : SkewFloorLiveCert spec B)
    (s : InFlightSkewState B) (hf : spec.FloorInv (B.impl.rAbstractState s.origin))
    (ex : LiveExitExecution B s.cur) (made : executeLiveExit live s hf = some ex) :
    ex.departObs = (live.observe s.origin s.run).target ∧
    HEq ex.recovery (live.observe s.origin s.run).slack := by
  dsimp only [executeLiveExit] at made
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp made
  exact ⟨rfl, HEq.rfl⟩

/-- At the holder's own index the selective barrier takes the holder's recovery. -/
private theorem selectivePocketTriple_self {ι : Type} {A C : ι → CompCat}
    (I : ∀ i : ι, SkewImpl (A i) (C i)) (S : ∀ i : ι, Test (C i))
    (idOk : ∀ (i : ι) (z : (C i).State), S i ((C i).id z))
    (h : ι) (oH : (I h).ObservationPoint) (y : (prodCompCat C).State)
    (kH : (C h).Hom (y h) ((I h).oConcreteState oH)) (hkH : S h kH) (d : Decidable (h = h)) :
    HEq kH (selectivePocketTriple I S idOk h oH y kH hkH h d).2.1 := by
  cases d with
  | isTrue p =>
    have hp : p = rfl := Subsingleton.elim p rfl
    subst hp
    exact HEq.rfl
  | isFalse n => exact absurd rfl n

/-- Any holder may flush a single component after an arbitrary in-flight transition and exit
from the concrete state its own pocket is then in. The exit is `executeLiveExit` at the
holder's in-flight state with the holder's own concrete witness. It departs from the pocket's
observation point under the selective barrier and its recovery leg is the barrier's step at
the holder's index, so the whole run starts at `y h` and every other component keeps its
state. The concrete history from the realization point is the concrete leg of one bridge run. -/
@[expose] def EveryHolderExit (live : SkewFloorLiveCert spec B) : Prop :=
  ∀ (ι : Type) [DecidableEq ι]
    (idle : ∀ z, B.allowC (C.id z)) (h : ι) (r : B.impl.RealizationPoint)
    (y : ι → C.State) (f : C.Hom (B.impl.rConcreteState r) (y h))
    (wc : B.WitC.Wit (y h))
    (hf : spec.FloorInv (B.impl.rAbstractState r)),
    B.WitC.Valid (y h) wc →
    let fl := selectivePocketBarrier (A := fun _ : ι => A) (C := fun _ => C)
      (fun _ => B.impl) (fun _ => B.allowC) (fun _ => idle) h live.observe r y f
    ∃ ex : LiveExitExecution B (y h),
      executeLiveExit live ⟨r, y h, f, wc⟩ hf = some ex ∧
      ex.departObs = fl.pocketObs ∧
      HEq ex.recovery (fl.recoverySlack h) ∧
      fl.postState h = B.impl.oConcreteState ex.departObs ∧
      (∀ j, j ≠ h → fl.postState j = y j) ∧
      spec.FloorInv (B.impl.rAbstractState ex.arriveReal) ∧
      spec.ExitTarget (B.impl.rAbstractState ex.arriveReal) ∧
      B.WitC.Valid (B.impl.rConcreteState ex.arriveReal) ex.concreteWit ∧
      ∃ bridgeRun : B.impl.bridge.B.Hom (B.impl.realizeAt r) (B.impl.realizeAt ex.arriveReal),
        B.impl.bridge.concreteHom bridgeRun = C.comp f ex.liveRun

/-- Every liveness certificate gives every holder this exit, in particular the certificate
transported across a ratchet. No decidable equality of abstract states is used. -/
theorem everyHolderExit (live : SkewFloorLiveCert spec B) : EveryHolderExit live := by
  intro ι _ idle h r y f wc hf hw fl
  obtain ⟨ex, made, _, hFloor, hTarget, hValid, hRun⟩ :=
    executeLiveExit_sound live (⟨r, y h, f, wc⟩ : InFlightSkewState B) ⟨hf, hw⟩
  obtain ⟨hDept, hRec⟩ := executeLiveExit_departs_at_observation live _ hf ex made
  refine ⟨ex, made, hDept, hRec.trans ?_,
    fl.pocketEq.trans (congrArg B.impl.oConcreteState hDept.symm),
    fun j hj => fl.offHolder_eq j hj, hFloor, hTarget, hValid, hRun⟩
  exact selectivePocketTriple_self (A := fun _ : ι => A) (C := fun _ => C)
    (fun _ => B.impl) (fun _ => B.allowC) (fun _ => idle) h (live.observe r f).target y
    (live.observe r f).slack (live.observe r f).slackOk (decEq h h)

end HolderExit

/-- The live category also has states outside the conserved floor. These projections
are used only in the specification comparing live semantics to the word programs. -/
@[expose] def vaultBoxedWords (b : BoxedPocketState) : BoxedWordsTy.denote :=
  ((BitVec.ofNat 64 b.cell0x100_p0, BitVec.ofNat 64 b.cell0x108_p1),
   ((BitVec.ofNat 64 b.cell0x110_w0, BitVec.ofNat 64 b.cell0x118_w1),
     BitVec.ofNat 64 b.pendingDelta0))

@[expose] def vaultPackedWords (p : PackedSoaFullState) : PackedSoaWordsTy.denote :=
  (p.packedPockets0x200, p.packedWithdrawn0x208)

/-- Agreement of both executable word programs with the live ratchet, including
in-flight pending deltas and the exact synthesized witness. The fallback representation
is unreachable on the floor, so equality of both packed words covers the entire state. -/
@[expose] def VaultWordRefines
    (hdr : ReifiedSkewCodeHeader BoxedWordsTy FlushedQuadTy PackedSoaWordsTy (.word 32) (.word 32)) :
    Prop :=
  hdr.requiredDrop = boxedToPackedSoaRatchet.requiredDrop ∧
  (∀ (r : boxedOldBundle.impl.RealizationPoint) (b : BoxedPocketState)
     (f : BoxedPocketCat.Hom (boxedOldBundle.impl.rConcreteState r) b)
     (wc : Nat) (st : MachineState),
     pocketVaultSpec.FloorInv (boxedOldBundle.impl.rAbstractState r) →
     let mig := migrateAcrossSkew boxedOldLive boxedToPackedSoaRatchet r f wc
     let p := packedSoaFullBundle.impl.rConcreteState mig.rNew
     p.hugeFallback = none ∧
     (execDirectWordMigration hdr.flushTerm hdr.migrateTerm (vaultBoxedWords b) st).1 =
       .ok (vaultPackedWords p) st) ∧
  (∀ (a : TwoPocketAbstract) (hf : pocketVaultSpec.FloorInv a) (wa : Nat) (st : MachineState),
     let live := transportSkewFloorLive boxedToPackedSoaRatchet boxedOldLive
     let ex := executeRansomFreeExit live a hf wa
     let p := packedSoaFullBundle.impl.rConcreteState ex.arriveReal
     p.hugeFallback = none ∧
     (execDirectReifiedExit hdr.realizerTerm hdr.exitTerm
       (vaultPackedWords (encodeSoaFull a)) (BitVec.ofNat 32 wa) st).1 =
       .ok (ex.concreteWit, vaultPackedWords p) st)

private theorem vaultPackedOnFloor (a : TwoPocketAbstract) (hf : pocketVaultSpec.FloorInv a) :
    encodeSoaFull a =
      ⟨packPair32 a.pocket0 a.pocket1, packPair32 a.withdrawn0 a.withdrawn1, none⟩ := by
  change a.pocket0 + a.pocket1 + a.withdrawn0 + a.withdrawn1 = 100 at hf
  unfold encodeSoaFull
  apply ite_eq_left
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem vaultSeedClaim {a b : TwoPocketAbstract} (h : b = a)
    (w : pocketVaultSpec.WitA.Wit a) :
    (show pocketVaultSpec.WitA.Wit b from h.symm ▸ w) = (show Nat from w) := by
  subst b
  rfl

theorem vaultWordRefines : VaultWordRefines reifiedBoxedToSoaHeader := by
  refine ⟨rfl, ?_, ?_⟩
  · intro r b f wc st hf mig p
    let a := boxedToAbstract b
    have hsum : pocketVaultSpec.FloorInv a := f.2.2.1.trans hf
    have hpacked : p = encodeSoaFull a := (boxedToSoa_mig_rNew r f wc).1
    rw [hpacked, vaultPackedOnFloor a hsum]
    refine ⟨rfl, ?_⟩
    change a.pocket0 + a.pocket1 + a.withdrawn0 + a.withdrawn1 = 100 at hsum
    have hpend : BitVec.ofNat 64 b.cell0x100_p0 + BitVec.ofNat 64 b.pendingDelta0 =
        BitVec.ofNat 64 a.pocket0 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod] <;> rfl
    dsimp only [reifiedBoxedToSoaHeader, execDirectWordMigration, vaultBoxedWords]
    rw [eval_reifiedBoxedFlushTerm]
    dsimp only
    rw [eval_reifiedBoxedToSoaMigrateTerm]
    dsimp only
    rw [hpend]
    have hp := bv64_pack_eq_packPair32 a.pocket0 a.pocket1 (by omega) (by omega)
    have hw := bv64_pack_eq_packPair32 a.withdrawn0 a.withdrawn1 (by omega) (by omega)
    exact congrArg (fun z : BitVec 64 × BitVec 64 => Aurora.Prelude.StepOutcome.ok z st)
      (Prod.ext hp hw)
  · intro a hf wa st live ex p
    let z : TwoPocketAbstract := ⟨0, a.pocket1, a.withdrawn0 + a.pocket0, a.withdrawn1⟩
    have hz : pocketVaultSpec.FloorInv z := (pocketVaultSpec.exitStep a hf).2.2.down.1
    have hpacked : p = encodeSoaFull z := soa_exit_arriveReal a hf wa
    have hclaim : ex.concreteWit = BitVec.ofNat 32 wa :=
      congrArg (BitVec.ofNat 32) (vaultSeedClaim (decodeSoaFull_encodeSoaFull a) wa)
    rw [hpacked, vaultPackedOnFloor z hz, vaultPackedOnFloor a hf, hclaim]
    refine ⟨rfl, ?_⟩
    have hsum : a.pocket0 + a.pocket1 + a.withdrawn0 + a.withdrawn1 = 100 := hf
    have alg := soa_exit_words_algebra a.pocket0 a.pocket1 a.withdrawn0 a.withdrawn1
      (by omega) (by omega) (by omega) (by omega) hsum
    dsimp only [reifiedBoxedToSoaHeader, execDirectReifiedExit, vaultPackedWords]
    rw [eval_reifiedSoaRealizerTerm]
    dsimp only
    rw [eval_reifiedSoaExitTerm]
    dsimp only
    rw [alg.1, alg.2]

/-- Two live components after the pending credit of ten. The selected holder exits from its
own packed state with the concrete claim of forty while the second component stays at its old
state. -/
theorem vaultFramedExit :
    let live := transportSkewFloorLive boxedToPackedSoaRatchet boxedOldLive
    let r := boxedWitnessMig.rNew
    let y : Bool → PackedSoaFullState := fun i =>
      if i then r else encodeSoaFull ⟨25, 75, 0, 0⟩
    let fl := selectivePocketBarrier
      (A := fun _ : Bool => PocketVaultCat) (C := fun _ => PackedSoaFullCat)
      (fun _ => packedSoaFullBundle.impl) (fun _ => packedSoaFullBundle.allowC)
      (fun _ _ => ⟨rfl, rfl⟩) true live.observe r y (PackedSoaFullCat.id r)
    ∃ ex : LiveExitExecution packedSoaFullBundle (y true),
      executeLiveExit live ⟨r, y true, PackedSoaFullCat.id r, (40#32 : BitVec 32)⟩
        boxedWitnessFloorNew = some ex ∧
      fl.postState false = y false ∧
      fl.postState true = packedSoaFullBundle.impl.oConcreteState ex.departObs ∧
      pocketVaultSpec.ExitTarget (packedSoaFullBundle.impl.rAbstractState ex.arriveReal) ∧
      packedSoaFullBundle.WitC.Valid
        (packedSoaFullBundle.impl.rConcreteState ex.arriveReal) ex.concreteWit := by
  intro live r y fl
  have hp : r = encodeSoaFull ⟨40, 60, 0, 0⟩ :=
    (boxedToSoa_mig_rNew boxedWitnessROld boxedWitnessHom 40).1
  have hw : packedSoaFullBundle.WitC.Valid (y true) (40#32 : BitVec 32) := by
    change 40 ≤ (decodeSoaFull r).pocket0 + (decodeSoaFull r).withdrawn0 ∧
      twoPocketSum (decodeSoaFull r) = 100
    rw [hp, decodeSoaFull_encodeSoaFull]
    exact ⟨by decide, rfl⟩
  obtain ⟨ex, made, _, _, pocket, frame, _, target, valid, _⟩ :=
    everyHolderExit live Bool (fun _ => ⟨rfl, rfl⟩) true r y (PackedSoaFullCat.id r)
      (40#32 : BitVec 32) boxedWitnessFloorNew hw
  exact ⟨ex, made, frame false (by decide), pocket, target, valid⟩

end Aurora.OS.Evolution

namespace Aurora.OS.Evolution

open Aurora.Prelude Aurora.Core Aurora.Core.ABT Aurora.Core.Judge
open Aurora.MicroKernel.AuroracMicro Aurora.Rewrite.EqSat Aurora.Rewrite.AurmCertEmit
open Aurora.Lithium.ZkCircuit

/-- Build the low lane from three disjoint fragments of the packed word. -/
@[expose] def packedProjectionSource : ABT :=
  mkPrimBin .bitAnd (.bvar 0)
    (mkPrimBin .bitXor (mkPrimBin .bitXor (mkPrimLit 0xffff0000) (mkPrimLit 0xff00))
      (mkPrimLit 0xff))

/-- The projection consumed by both the debit and the credit in the exit. -/
@[expose] def packedProjectionTarget : ABT :=
  mkPrimBin .bitAnd (.bvar 0) (mkPrimLit 0xffffffff)

/-- Conversion at this endpoint justifies the actual payment computed by the
reified exit, for every packed pair, witness and initial machine state. -/
theorem packedProjection_exit {source : ABT}
    (conv : ConvRel Judge.GlobalEnv.empty (fun _ => false) source packedProjectionTarget)
    (M : WordModel) (packedP packedW : BitVec 64) (wit : BitVec 32) (st : Syntax.MachineState) :
    let pay := (M.den source (fun _ => UInt64.ofBitVec packedP)).toBitVec
    Syntax.evalSem
      (Syntax.PhiEnv.cons (ty := PackedSoaWordsTy) (sec := .pub) (packedP, packedW)
        (Syntax.PhiEnv.cons (ty := .word 32) (sec := .pub) wit .nil))
      .nil st reifiedSoaExitTerm =
      (.ok (packedP - pay, packedW + pay) st, Syntax.StepObs.empty) := by
  have same := ConvRelIn.den_eq M
    (M.satisfies_of_undefined (E := Judge.GlobalEnv.empty) (fun _ => false) (fun _ => rfl))
    conv (fun _ => UInt64.ofBitVec packedP)
  dsimp only
  rw [same]
  rfl

/-- Endpoints and tape layout for a checked rewrite. Only the public arena,
handles, operators and lengths belong in the statement. -/
structure LoweredProjection where
  bytes : ByteArray
  arena : HomoiconicArena
  lhs : Nat
  rhs : Nat
  prims : List BinPrim64
  foldings : List (Nat × Nat)
  steps : List ConvChoice
  hidden : List ArenaNode24

/-- Re-read the optimized endpoints from the checked certificate and lower
constant evaluation to the operations supported by the book. The first pass
works in dependency order. It records the congruent parent before folding,
its normalized handle and any primitive slot it used. Newly created
intermediates live strictly after the public arena. The second pass can
therefore number entries against the final node and primitive counts. -/
@[expose] def lowerProjectionPlan? (words : RatchetWords) (bytes : ByteArray) :
    Option LoweredProjection := do
  let cert ← decodeAurm bytes
  let terms ← lowerTerms cert.camNodes
  let source ← terms[cert.targetConvLhsH]?
  let target ← terms[cert.targetConvRhsH]?
  let (base, costs) := words.appendFolds #[]
  guard (words.checkFolds base costs)
  let (initial, l) ← (internAll base.toList).internABT? source
  let (arena, r) ← initial.internABT? target
  let mut nodes := arena.nodes
  let mut prims := Array.replicate costs.length BinPrim64.add
  let mut folds := costs.toArray
  let mut before : Array Nat := #[]
  let mut after : Array Nat := #[]
  let mut slot : Array (Option Nat) := #[]
  for i in [:initial.nodes.size] do
    let nd ← initial.nodes[i]?
    let mut mid := i
    let mut out := i
    let mut via : Option Nat := none
    if base.size ≤ i then
      match plainOp? nd, camKids nd with
      | some (.Prim64 (.bin op)), [(_, x), (_, y)] =>
        let a ← after[x]?
        let b ← after[y]?
        let (ns, j) := RatchetWords.internBin nodes op a b
        nodes := ns
        mid := j
        out := j
        match litOf? nodes a, litOf? nodes b with
        | some u, some v =>
          guard (op != .mul)
          let (ns, k) := RatchetWords.internLit nodes (op.eval u v)
          nodes := ns
          out := k
          via := some folds.size
          prims := prims.push op
          folds := folds.push (j, k)
        | _, _ => pure ()
      | _, _ => pure ()
    before := before.push mid
    after := after.push out
    slot := slot.push via
  guard (after[l.toNat]? == some r.toNat)
  let first := nodes.size + folds.size
  let mut steps : Array ConvChoice := #[]
  let mut entries : Array Nat := #[]
  for i in [:initial.nodes.size] do
    let mid ← before[i]?
    let via ← slot[i]?
    let mut e := i
    if mid != i then
      let nd ← initial.nodes[i]?
      let kids ← (camKids nd).mapM fun k => entries[k.2]?
      e := first + steps.size
      steps := steps.push (.cong i mid kids)
    if let some p := via then
      if mid == i then
        e := nodes.size + p
      else
        steps := steps.push (.trans e (nodes.size + p))
        e := first + steps.size - 1
    entries := entries.push e
  let last ← entries[l.toNat]?
  if last + 1 != first + steps.size then
    steps := steps.push (.trans last r.toNat)
  return {
    bytes, arena, lhs := l.toNat, rhs := r.toNat, prims := prims.toList
    foldings := folds.toList, steps := steps.toList, hidden := nodes.toList.drop arena.nodes.size }

/-- The book supports literal addition, subtraction, XOR and AND, together
with congruence. Refuse rewrites requiring a different conversion theory.
Check the two terms again after re-interning in the shared cost arena. -/
@[expose] def lowerEqSatBook? (words : RatchetWords) (source target : ABT) :
    Option LoweredProjection :=
  (optimizeAndCertifyAurm source).bind fun result =>
    (lowerProjectionPlan? words result.2).bind fun p =>
      (toCamArena? p.arena.nodes).bind fun a =>
        if result.1 = target ∧ p.bytes.data = result.2.data ∧
            arenaGet? a p.lhs = some source ∧ arenaGet? a p.rhs = some target then
          some p
        else none

theorem lowerEqSatBook?_sound {words : RatchetWords} {source target : ABT}
    {p : LoweredProjection} (made : lowerEqSatBook? words source target = some p) :
    CertifiedRewrite source target p.bytes ∧ target ≠ source ∧
    optimize kernelRules saturationFuel (saturationBudget source) unitCost source = some target ∧
    ∃ a, toCamArena? p.arena.nodes = some a ∧
      arenaGet? a p.lhs = some source ∧ arenaGet? a p.rhs = some target := by
  unfold lowerEqSatBook? at made
  obtain ⟨⟨u, bytes⟩, optimized, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨q, _, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨a, decoded, made⟩ := Option.bind_eq_some_iff.mp made
  dsimp only at made
  split at made
  · rename_i checked
    have eq : q = p := Option.some.inj made
    subst q
    obtain ⟨targetEq, bytesEq, left, right⟩ := checked
    rw [targetEq, ← ByteArray.ext bytesEq] at optimized
    obtain ⟨valid, changed, best⟩ := optimizeAndCertifyAurm_spec optimized
    exact ⟨valid, changed, best, a, decoded, left, right⟩
  · cases made

end Aurora.OS.Evolution

namespace Aurora.OS.Evolution

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge
open Aurora.MicroKernel.AuroracMicro Aurora.Lithium.ZkCircuit

/-- The private conversion yields the exact public equation, even when
the witness was built by a different producer. The empty environment
prevents extra definitions changing the interpretation of either side. -/
theorem valid_projection_conversion {S : BookStatement} {w : Array W}
    {source target : ABT} (valid : S.Valid w) (empty : S.goal.env = #[])
    (endpoints : ∃ a, toCamArena? S.goal.arena.nodes = some a ∧
      arenaGet? a S.goal.lhs = some source ∧ arenaGet? a S.goal.rhs = some target) :
    ConvRel Judge.GlobalEnv.empty (fun _ => false) source target := by
  obtain ⟨base, read, left, right⟩ := endpoints
  obtain ⟨extra, same⟩ := valid.extends_
  obtain ⟨a, ha, _, x, y, hx, hy, rel⟩ := checkAurmConvTape_sound _ valid.conversion
  have full := ha
  rw [same] at full
  obtain ⟨base', read', get⟩ := toCamArena?_prefix full
  have eq : base' = base := Option.some.inj (read'.symm.trans read)
  subst base'
  obtain ⟨_, _, size, _⟩ := toCamArena?_readback read
  obtain ⟨hl, _⟩ := arenaGet?_some_lt left
  obtain ⟨hr, _⟩ := arenaGet?_some_lt right
  rw [size] at hl hr
  have ex : x = source := Option.some.inj (hx.symm.trans ((get _ hl).symm.trans left))
  have ey : y = target := Option.some.inj (hy.symm.trans ((get _ hr).symm.trans right))
  have clean : (S.decode w).envEntries = #[] := empty
  have ge : (S.decode w).toGlobalEnv = Judge.GlobalEnv.empty := by
    funext i
    unfold AurmBundle.toGlobalEnv
    rw [ha]
    change (S.decode w).envAt a i = none
    unfold AurmBundle.envAt
    rw [clean]
    rfl
  have us : (S.decode w).toUnfoldSet = (fun _ => false) := by
    unfold AurmBundle.toUnfoldSet
    rw [clean]
    rfl
  rw [ex, ey, ge, us] at rel
  exact rel

end Aurora.OS.Evolution

namespace Aurora.OS.Evolution

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge Aurora.Prelude
open Aurora.Rewrite.EqSat Aurora.Rewrite.AurmCertEmit

/-- The closed mask collapses but its input remains free. The new projection
costs three tree nodes and the source costs seven. -/
theorem packedProjection_reduction :
    ConvRel Judge.GlobalEnv.empty (fun _ => false) packedProjectionSource packedProjectionTarget ∧
    treeCost unitCost packedProjectionSource = 7 ∧
    treeCost unitCost packedProjectionTarget = 3 := by
  have mask : BinPrim64.bitXor.eval (BinPrim64.bitXor.eval 0xffff0000 0xff00) 0xff =
      0xffffffff := by
    simp only [BinPrim64.eval, BoundedXor.bvXor_eq_native] <;> decide
  refine ⟨?_, rfl, rfl⟩
  unfold packedProjectionSource packedProjectionTarget
  rw [← mask]
  exact .congNode (.Prim64 (.bin .bitAnd)) (.cons 0 (.refl _) (.cons 0
    (.trans (.congNode (.Prim64 (.bin .bitXor)) (.cons 0
      (.prim64Bin .bitXor 0xffff0000 0xff00) (.cons 0 (.refl _) .nil)))
      (.prim64Bin .bitXor (BinPrim64.bitXor.eval 0xffff0000 0xff00) 0xff)) .nil))

end Aurora.OS.Evolution

namespace Aurora.OS.Evolution

open Aurora.Prelude Aurora.Core Aurora.Core.ABT Aurora.Core.Judge Aurora.Lithium
open Aurora.Lithium.ZkCircuit Aurora.Exec.Circuit384 Aurora.Core.Judge.ObjectRules

/-- Twelve digest limbs and the three scalar fields are statement coefficients.
The ground derivation alone would only bind indices into the term table. -/
@[expose] def settlementBindings (c : FinderUpgradeCostClaim) : Array W :=
  let f := c.finder
  let o := c.oldCodeDigest
  let n := c.newCodeDigest
  #[⟨f.w0, f.w1, f.w2⟩, ⟨f.w3, o.w0, o.w1⟩, ⟨o.w2, o.w3, n.w0⟩, ⟨n.w1, n.w2, n.w3⟩,
    ⟨c.oldCost.toUInt64, c.requiredDrop.toUInt64, c.maxAstNodes.toUInt64⟩]

/-- The receiver can independently intern the public program endpoints.
No optimizer bytes, private nodes or witness choices occur in this key. -/
structure ProjectionKey where
  arena : HomoiconicArena
  lhs : Nat
  rhs : Nat
  convRoot : Nat

@[expose] def LoweredProjection.key (p : LoweredProjection) : ProjectionKey :=
  ⟨p.arena, p.lhs, p.rhs, p.arena.nodes.size + p.hidden.length + p.prims.length + p.steps.length - 1⟩

/-- Pin a single ground rule with both the conversion and the cut as premises. -/
@[expose] def projectionGoal (p : ProjectionKey) (c : FinderUpgradeCostClaim) : RootedGoal :=
  let g : RootedGoal :=
    { arena := p.arena, env := #[], lhs := p.lhs, rhs := p.rhs
      convRoot := p.convRoot
      payload := .lrat ⟨11, [[⟨0, true⟩], [⟨0, false⟩]]⟩ ⟨11, []⟩
      conclusion := finderUpgradeConclusion c, trust := .kernelOnly, rules := [], fuel := 45
      lobCap := 3 }
  { g with rules := [⟨2, .kernelOnly, 0, patterns [g.convFact, g.cutFact], pattern g.conclusion⟩] }

@[expose] def projectionBook (p : LoweredProjection) (w : RatchetWords)
    (c : FinderUpgradeCostClaim) : BookStatement :=
  let g := projectionGoal p.key c
  let (xs, conv) := appendGround #[] g.convFact
  let (ys, cut) := appendGround xs g.cutFact
  let (zs, target) := appendGround ys g.conclusion
  { goal := g, vars := 1, rupSteps := 1, rupHints := 2, hidden := p.hidden.length
    hbits := (p.arena.nodes.size + p.hidden.length).log2 + 1
    prims := p.prims, convSteps := p.steps.length, ground := ⟨zs⟩
    insts := [⟨0, [], [], conv⟩, ⟨1, [], [], cut⟩, ⟨2, [], [conv, cut], target⟩]
    stepCost := 1, target, derivSteps := 3, exactSums := w.triples, bindings := settlementBindings c }

@[expose] def projectionWitness (p : LoweredProjection) : BookWitness :=
  { refutation := [⟨[], [0, 1]⟩], hidden := p.hidden, foldings := p.foldings, conversion := p.steps
    derivation := [(0, []), (1, []), (2, [0, 1])] }

/-- A validator builds this registry from the installed baseline, approved
code and the two public endpoints. Neither a prover registry nor a proof
byte can select a rule. -/
@[expose] def projectionPolicy (p : ProjectionKey) (w : RatchetWords) (c : FinderUpgradeCostClaim) :
    PinnedUpgradePolicy :=
  let g := projectionGoal p c
  { expectedOldDigest := c.oldCodeDigest, expectedOldCost := c.oldCost
    maxAstNodes := c.maxAstNodes, pinnedRules := g.rules, pinnedEnv := []
    pinnedArenaPrefix := p.arena.nodes, pinnedPayloads := [g.payload]
    projection := some ⟨p.lhs, p.rhs, p.convRoot, c, w.triples, settlementBindings c⟩ }

end Aurora.OS.Evolution

namespace Aurora.Lithium.ZkCircuit

open Aurora.Core.ABT Aurora.Proof.ProvableCircuit

/-- Reading the final carry is essential for using Prim64 arithmetic to
bound costs in the profiler's unbounded domain. -/
private theorem exact_add_rows {p w : Array W} {a b s c : Nat → Nat}
    (ha : ∀ k < 64, wv w (a k) = bit (rd (wv w (a k))))
    (hb : ∀ k < 64, wv w (b k) = bit (rd (wv w (b k))))
    (adds : ∀ g ∈ addRows a b s c 64, Holds p w g)
    (last : wv w (c 63) = F.zero) :
    natOf (fun k => rd (wv w (a k))) 64 + natOf (fun k => rd (wv w (b k))) 64 =
      natOf (fun k => rd (wv w (s k))) 64 := by
  let x := fun k => rd (wv w (a k))
  let y := fun k => rd (wv w (b k))
  have step := (forall_fam _ _ _ _).mp (List.forall_mem_append.mp adds).1
  have prev : ∀ k, k ≤ 64 → (ltPrev c k).val w = bit (carryB x y k) := by
    intro k
    induction k with
    | zero => intro _; exact Aff.val_const _ _
    | succ k ih =>
      intro hk
      have r := (holds_mk3 _ _ _ p w).mp (step k hk)
      simp only [Aff.val_add, Aff.val_wire] at r
      rw [ih (by omega), ha k hk, hb k hk, bit_add, bit_add, bit_mul, eq_comm,
        add_right_iff, bit_add] at r
      rw [ltPrev, Aff.val_wire]
      exact r
  have hlast : carryB x y 64 = false := by
    apply bit_inj
    rw [← prev 64 (by decide)]
    exact (Aff.val_wire _ _).trans last
  have sum := carryB_spec x y 64
  rw [hlast, ite_eq_right Bool.false_ne_true, Nat.add_zero] at sum
  rw [← sum]
  apply natOf_congr
  intro k hk
  rw [addRows_sound ha hb adds k hk, rd_bit]

private theorem read_pinned {p w : Array W} {ix : Nat → Nat} {v : UInt64}
    (bits : ∀ k < 64, wv w (ix k) = bit (rd (wv w (ix k))))
    (h : Holds p w (zeroRow (.add (.block 64 (fun k => (ix k, basis (0+k))))
      (.const (embNat v.toNat))))) :
    natOf (fun k => rd (wv w (ix k))) 64 = v.toNat := by
  rw [holds_zeroRow, Aff.val_add, Aff.val_const, val_bits w ix 0 64 bits,
    pack_lo _ _ (Nat.le_refl _)] at h
  exact embNat_inj (natOf_lt _ _) v.toNat_lt (add_eq_zero h)

/-- Every declared sum is exact, for arbitrary satisfying private wires. -/
theorem BookStatement.exactSums_sound (S : BookStatement) (w : Array W)
    (pub : S.publicOk = true) (sat : S.circuit.evalClear F S.inputs w = true)
    {q : Nat} {x y z : UInt64} (atQ : S.exactSums[q]? = some (x,y,z)) :
    x.toNat + y.toNat = z.toNat := by
  have rows := (evalClear_iff _ _ _ _).mp sat
  unfold BookStatement.rows at rows
  obtain ⟨core, extra⟩ := List.forall_mem_append.mp rows
  have tape := (List.forall_mem_append.mp (List.forall_mem_append.mp core).1).2
  have sums := (List.forall_mem_append.mp extra).1
  have pin : ∀ g ∈ S.sumRows q (x,y,z), Holds S.inputs w g :=
    fun g hg => sums g (List.mem_flatMap.mpr
      ⟨((x,y,z),q), List.mk_mem_zipIdx_iff_getElem?.mpr atQ, hg⟩)
  have bound := (List.getElem?_eq_some_iff.mp atQ).choose
  simp only [BookStatement.publicOk, Bool.and_eq_true, decide_eq_true_eq] at pub
  have ops := pub.1.1.1.1.1.1.2
  have op : S.prims[q]? = some .add := by
    have h := congrArg (fun l => l[q]?) ops
    simpa only [List.getElem?_take, bound, ↓reduceIte, List.getElem?_replicate] using h
  have qlt : q < S.tape.P := (List.getElem?_eq_some_iff.mp op).choose
  rw [TapeShape.rows, List.forall_mem_append, List.forall_mem_append, forall_famL] at tape
  have prim := tape.1.1 q qlt
  have eq : S.tape.prims.getD q .mul = .add := by
    change S.prims.getD q .mul = .add
    rw [List.getD_eq_getElem?_getD, op]; rfl
  rw [eq] at prim
  simp only [TapeShape.primRows, List.forall_mem_append, forall_famL, forall_fam] at prim
  have bits (i : Nat) (hi : i < 3) (k : Nat) (hk : k < 64) :=
    (holds_boolRow _ _ _).mp (prim.1.2 i hi k hk)
  have last := (holds_zeroRow _ _ _).mp (pin _ (by
    exact .tail _ (.tail _ (.tail _ (.head _)))))
  rw [Aff.val_wire] at last
  have A := bits 0 (by decide)
  have B := bits 1 (by decide)
  have C := bits 2 (by decide)
  have X := read_pinned (v := x) A (pin _ (.head _))
  have Y := read_pinned (v := y) B (pin _ (.tail _ (.head _)))
  have Z := read_pinned (v := z) C (pin _ (.tail _ (.tail _ (.head _))))
  rw [← X, ← Y, ← Z]
  exact exact_add_rows A B prim.2 last

end Aurora.Lithium.ZkCircuit

namespace Aurora.OS.Evolution

open Aurora.Prelude Aurora.Core Aurora.Core.ABT Aurora.Core.Syntax Aurora.Core.Judge Aurora.Meta.SkewTower
open Aurora.Lithium Aurora.Lithium.ZkCircuit Aurora.Exec.Circuit384
open Aurora.Rewrite.AurmCertEmit

/-- Keep the prover's plan separate from the settlement claim. Only the
claim and proof bytes go to the private receiver. The four first-order
programs are distributed separately for migration and independent exit. -/
structure ReflectiveUpgrade where
  projection : LoweredProjection
  words : RatchetWords
  cost : FinderUpgradeCostClaim
  wire : ReifiedSkewWirePayload

namespace ReflectiveUpgrade
variable (u : ReflectiveUpgrade)

@[expose] def claim : PrivateUpgradeClaim :=
  ⟨projectionBook u.projection u.words u.cost, u.cost⟩

@[expose] def policy : PinnedUpgradePolicy := projectionPolicy u.projection.key u.words u.cost

@[expose] def witness : BookWitness := projectionWitness u.projection

@[expose] def assignment (salt : Digest384) : CircuitDynamicWitness :=
  ⟨u.claim.book.assign u.witness, salt⟩

/-- Local preflight uses exactly the executable relation checked by the
byte prover. A salt change does not affect any gate. -/
@[expose] def ready : Bool :=
  let s := u.claim.book.statement
  u.claim.publicCostOk u.policy u.wire.finder && u.policy.checkProjection u.claim &&
    u.claim.book.publicOk && s.shipped &&
    decide (s.numWires < 16384) &&
    ValidCircuitWitness s (u.assignment ⟨0,0,0,0,0,0⟩)

end ReflectiveUpgrade

section Producer

variable {A C D : CompCat} {floor : AbstractFloorSpec A}
  {old : ConcreteSkewBundle A C} {next : ConcreteSkewBundle A D}
  {O F₀ N U V V₀ : Ty stdAlgSig} {spec : FirstOrderFloorSpec A U}
  {src : FirstOrderSkewEndpoint A O V₀} {dst : FirstOrderSkewEndpoint A N V}

/-- The live category can represent more states than the word machine.
Check all cost coordinates before using one computation for both. -/
@[expose] def reflectSkewWords? (old : ConcreteSkewBundle A C) (next : ConcreteSkewBundle A D)
    (r : SkewParetoRatchet floor old next) (budget : ReifiedSkewBudgets)
    (cand : ReifiedSkewCandidate spec src dst F₀) : Option RatchetWords :=
  if old.measureCost = src.measureCost ∧ next.measureCost = dst.measureCost ∧
      old.wcetCeiling = src.wcetCeiling ∧ next.wcetCeiling = dst.wcetCeiling ∧
      old.obsSlackWcet = src.obsSlackWcet ∧ next.obsSlackWcet = dst.obsSlackWcet ∧
      r.requiredDrop = cand.header.requiredDrop ∧ budget.maxAstNodes < UInt64.size then
    RatchetWords.ofNat? old.measureCost next.measureCost r.requiredDrop
      old.wcetCeiling next.wcetCeiling old.obsSlackWcet next.obsSlackWcet
      (dynamicCostProfile cand.header.realizerTerm).wcetSteps budget.realizeBudget
  else none

/-- The prover may only publish a candidate whose serialized header reads
back exactly and whose arithmetic and conversion use one book. -/
@[expose] def prepareEqSatSkewUpgrade (old : ConcreteSkewBundle A C)
    (_live : SkewFloorLiveCert floor old) (r : SkewParetoRatchet floor old next)
    (budget : ReifiedSkewBudgets) (cand : ReifiedSkewCandidate spec src dst F₀)
    (source target : ABT) (finder oldDigest : Hash256) : Option ReflectiveUpgrade := do
  let cert ← admitReifiedSkewRatchet? budget cand
  let wire ← encodeReifiedSkewHeaderBytes? finder oldDigest cert.header
  let hdr ← decodeReifiedSkewHeaderBytes? O F₀ N U V wire
  guard (sameReifiedSkewHeader cert.header hdr)
  let words ← reflectSkewWords? old next r budget cand
  let p ← lowerEqSatBook? words source target
  return ⟨p, words, cert.toFinderUpgradeCostClaim finder oldDigest, wire⟩

@[expose] def certifyEqSatSkewUpgrade (old : ConcreteSkewBundle A C)
    (live : SkewFloorLiveCert floor old) (r : SkewParetoRatchet floor old next)
    (budget : ReifiedSkewBudgets) (cand : ReifiedSkewCandidate spec src dst F₀)
    (source target : ABT) (finder oldDigest : Hash256) : Option ReflectiveUpgrade :=
  (prepareEqSatSkewUpgrade old live r budget cand source target finder oldDigest).filter
    ReflectiveUpgrade.ready

/-- Completeness for any successful compilation and every choice of hiding salt.
No assumption about proof bytes, the prover, or a trusted executor is needed. -/
theorem certifyEqSatSkewUpgrade_proves
    (live : SkewFloorLiveCert floor old) (r : SkewParetoRatchet floor old next)
    (budget : ReifiedSkewBudgets) (cand : ReifiedSkewCandidate spec src dst F₀)
    (source target : ABT) (finder oldDigest : Hash256) (u : ReflectiveUpgrade)
    (made : certifyEqSatSkewUpgrade old live r budget cand source target finder oldDigest = some u)
    (salt : Digest384) :
    u.claim.book.statement.numWires < 16384 ∧
    ∃ raw, proveCircuitBytes384 u.claim.book.statement (u.assignment salt) = some raw ∧
      verifyPrivateUpgrade u.policy u.claim u.wire.finder raw = true := by
  have ready := (Option.filter_eq_some_iff.mp made).2
  simp only [ReflectiveUpgrade.ready, Bool.and_eq_true, decide_eq_true_eq] at ready
  obtain ⟨⟨⟨⟨⟨pub, pin⟩, ok⟩, shipped⟩, size⟩, valid⟩ := ready
  obtain ⟨raw, proof, _, verified, _⟩ :=
    (proveCircuitBytes384_iff u.claim.book.statement (u.assignment salt)).mp valid
  exact ⟨size, raw, proof, by
    simp only [verifyPrivateUpgrade, BookStatement.verify, pub, pin, ok, shipped, verified, Bool.and_self]⟩

end Producer

/-- The optimized open subexpression supplies the amount transferred by
both arms of the packed vault exit. -/
@[expose] def certifyVaultUpgrade (finder oldDigest : Hash256) : Option ReflectiveUpgrade :=
  certifyEqSatSkewUpgrade boxedOldBundle boxedOldLive boxedToPackedSoaRatchet
    reifiedBoxedToSoaBudgets reifiedBoxedToSoaCandidate
    packedProjectionSource packedProjectionTarget finder oldDigest

end Aurora.OS.Evolution

namespace Aurora.OS.Evolution

open Aurora.Prelude Aurora.Core Aurora.Core.ABT Aurora.Core.Syntax Aurora.Core.Judge
open Aurora.MicroKernel.AuroracMicro Aurora.Meta.SkewTower Aurora.Lithium
open Aurora.Lithium.ZkCircuit Aurora.Exec.Circuit384 Aurora.Rewrite.AurmCertEmit

@[expose] def ProjectionKey.Reads (k : ProjectionKey) (source target : ABT) : Prop :=
  ∃ a, toCamArena? k.arena.nodes = some a ∧
    arenaGet? a k.lhs = some source ∧ arenaGet? a k.rhs = some target

/-- Reconstruct the word inequalities from the accepted addition rows.
Only positivity comes from the public policy. -/
private theorem checkedWordRows {S : BookStatement} {wit : Array W} {w : RatchetWords}
    (pub : S.publicOk = true) (sat : S.circuit.evalClear ZkCircuit.F S.inputs wit = true)
    (sums : S.exactSums = w.triples) (pos : 0 < w.requiredDrop.toNat) : w.check = true := by
  rw [RatchetWords.check, Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
    UInt64.toNat_zero, List.all_eq_true]
  refine ⟨pos, ?_⟩
  rintro ⟨x,y,z⟩ mem
  rw [← sums] at mem
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp mem
  exact (RatchetWords.exactAdd_iff x y z).mpr (S.exactSums_sound wit pub sat hq)

/-- This statement quantifies over the submitted claim and raw bytes.
Only public data determines the expected claim and program endpoints.
Neither successful optimization nor a particular private assignment is
assumed. -/
theorem verifyProjection_sound {k : ProjectionKey} {w : RatchetWords}
    {c : FinderUpgradeCostClaim} {source target : ABT}
    (reads : k.Reads source target) (drop : w.requiredDrop.toNat = c.requiredDrop)
    (u : PrivateUpgradeClaim) (who : Hash256) (raw : ByteArray)
    (log : PreChallenge384) (decoder : Aurora.Exec.Scaled384.Decoder)
    (ok : verifyPrivateUpgrade (projectionPolicy k w c) u who raw = true) :
    u.book.Collision raw log decoder ∨
      (u.book.goal.trust = .kernelOnly ∧
       u.book.goal.rules = (projectionPolicy k w c).pinnedRules ∧
       u.cost = c ∧ c.finder = who ∧ u.book.bindings = settlementBindings c ∧
       u.book.goal.conclusion = finderUpgradeConclusion c ∧
       (∃ wit, u.book.Valid wit) ∧
       ConvRel Judge.GlobalEnv.empty (fun _ => false) source target ∧ w.check = true) := by
  obtain ⟨pub, rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pinned, accepted⟩ := Bool.and_eq_true_iff.mp rest
  rcases zkBook_accepts u.book raw log decoder accepted with ⟨_, v, _, _, valid, sat⟩ | bad
  · right
    have checked : u.book.publicOk = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).1
    simp only [PrivateUpgradeClaim.publicCostOk, Bool.and_eq_true, decide_eq_true_eq] at pub
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trust, rules⟩, env⟩, _⟩, _⟩, _⟩, pos⟩, _⟩, _⟩, _⟩, finder⟩, concl⟩ := pub
    change decide (u.book.goal.arena.nodes = k.arena.nodes ∧
      u.book.goal.lhs = k.lhs ∧ u.book.goal.rhs = k.rhs ∧ u.book.goal.convRoot = k.convRoot ∧
      u.cost = c ∧ u.book.exactSums = w.triples ∧ u.book.bindings = settlementBindings c) = true at pinned
    obtain ⟨nodes, l, r, _, cost, sums, bindings⟩ := of_decide_eq_true pinned
    rw [cost] at pos finder concl
    have empty : u.book.goal.env = #[] := Array.toList_inj.mp env
    refine ⟨trust, eq_of_ruleTableEq rules, cost, (digest256Eq_eq_true_iff _ _).mp finder,
      bindings, concl, ⟨_, valid⟩, valid_projection_conversion valid empty ?_,
      checkedWordRows checked sat sums (drop.symm ▸ pos)⟩
    rw [nodes, l, r]
    exact reads
  · exact .inl bad

section Soundness

variable {A C D : CompCat} {floor : AbstractFloorSpec A}
  {old : ConcreteSkewBundle A C} {next : ConcreteSkewBundle A D}
  {O F₀ N U V V₀ : Ty stdAlgSig} {spec : FirstOrderFloorSpec A U}
  {src : FirstOrderSkewEndpoint A O V₀} {dst : FirstOrderSkewEndpoint A N V}
  {budget : ReifiedSkewBudgets}

/-- Verifier-side statement for a public, admitted deployment. The reified
candidate supplies erased simulation proofs. The solver's private conversion
and arithmetic are recovered from the proof at the receiver's endpoints. -/
theorem reflectiveEqSatUpgrade_sound_preserves_pocket_exit
    (live : SkewFloorLiveCert floor old) (r : SkewParetoRatchet floor old next)
    (cert : ReifiedSkewRatchetCert spec src dst budget F₀)
    (wire : ReifiedSkewWirePayload) (finder oldDigest : Hash256)
    (decode : decodeReifiedSkewHeaderBytes? O F₀ N U V wire = some cert.header)
    (attribution : wire.finder = finder ∧ wire.oldCodeDigest = oldDigest)
    {w : RatchetWords} (reflected : reflectSkewWords? old next r budget cert.cand = some w)
    {source target : ABT} {k : ProjectionKey} (reads : k.Reads source target)
    (u : PrivateUpgradeClaim) (expectedFinder : Hash256) (raw : ByteArray)
    (log : PreChallenge384) (decoder : Aurora.Exec.Scaled384.Decoder)
    (ok : verifyPrivateUpgrade
      (projectionPolicy k w (cert.toFinderUpgradeCostClaim finder oldDigest))
      u expectedFinder raw = true) :
    let policy := projectionPolicy k w (cert.toFinderUpgradeCostClaim finder oldDigest)
    u.book.Collision raw log decoder ∨
    (u.book.goal.trust = .kernelOnly ∧ u.book.goal.rules = policy.pinnedRules ∧
     (∃ wit, u.book.Valid wit) ∧
     ConvRel Judge.GlobalEnv.empty (fun _ => false) source target ∧
     u.cost.finder = expectedFinder ∧ wire.finder = expectedFinder ∧
     u.cost.oldCodeDigest = wire.oldCodeDigest ∧ wire.oldCodeDigest = oldDigest ∧
     u.cost.newCodeDigest = reifiedSkewCombinedDigest cert.header ∧
     u.cost.oldCost = old.measureCost ∧ u.cost.requiredDrop = wire.requiredDrop ∧
     0 < wire.requiredDrop ∧ next.measureCost + wire.requiredDrop ≤ old.measureCost ∧
     next.wcetCeiling ≤ old.wcetCeiling ∧ next.obsSlackWcet ≤ old.obsSlackWcet ∧
     (dynamicCostProfile cert.header.realizerTerm).wcetSteps ≤ budget.realizeBudget ∧
     EveryHolderExit (transportSkewFloorLive r live)) := by
  intro policy
  unfold reflectSkewWords? at reflected
  split at reflected
  · rename_i align
    obtain ⟨oldCost, _, _, _, _, _, drop, _⟩ := align
    obtain ⟨_, hOld, hNew, hDrop, ow, nw, os, ns, wc, lim⟩ := RatchetWords.ofNat?_sound reflected
    rcases verifyProjection_sound reads (hDrop.trans drop) u expectedFinder raw log decoder ok with
      bad | ⟨trust, rules, cost, who, _, _, valid, conv, checked⟩
    · exact .inl bad
    have bounds := (RatchetWords.check_iff w).mp checked
    rw [hDrop, hNew, hOld, ow, nw, os, ns, wc, lim] at bounds
    have wireDrop : r.requiredDrop = wire.requiredDrop := by
      unfold decodeReifiedSkewHeaderBytes? at decode
      iterate 4 obtain ⟨_, _, decode⟩ := Option.bind_eq_some_iff.mp decode
      have eq := congrArg ReifiedSkewCodeHeader.requiredDrop (Option.some.inj decode)
      exact drop.trans eq.symm
    rw [wireDrop] at bounds
    refine .inr ⟨trust, rules, valid, conv, ?_, attribution.1.trans who, ?_, attribution.2,
      ?_, ?_, ?_, bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2.1, bounds.2.2.2.2,
      everyHolderExit (transportSkewFloorLive r live)⟩
    · rw [cost]; exact who
    · rw [cost]; exact attribution.2.symm
    · rw [cost]; rfl
    · rw [cost]; exact oldCost.symm
    · rw [cost]; exact drop.symm.trans wireDrop
  · cases reflected

end Soundness
end Aurora.OS.Evolution

namespace Aurora.OS.Evolution

open Aurora.Prelude Aurora.Core Aurora.Core.ABT Aurora.Core.Judge Aurora.Core.Syntax
open Aurora.Lithium Aurora.Lithium.ZkCircuit Aurora.Exec.Circuit384
open Aurora.Rewrite.AurmCertEmit Aurora.MicroKernel.AuroracMicro

/-- Rebuild the two public handles without any of the prover's tape,
hidden nodes or choices of folding slots. Check the public code again
against the closed vault implementation and its execution budgets. -/
@[expose] def vaultReceiverPolicy? (finder oldDigest : Hash256)
    (wire : ReifiedSkewWirePayload) (root : Nat) : Option PinnedUpgradePolicy := do
  let cert ← decodeAndAdmitReifiedSkewBytes? reifiedBoxedToSoaBudgets oldDigest finder
    wire matchBoxedToSoaDecodedHeader
  let w ← reflectSkewWords? boxedOldBundle packedSoaFullBundle boxedToPackedSoaRatchet
    reifiedBoxedToSoaBudgets cert.cand
  let base := (w.appendFolds #[]).1
  let (a, l) ← (internAll base.toList).internABT? packedProjectionSource
  let (a, r) ← a.internABT? packedProjectionTarget
  let cam ← toCamArena? a.nodes
  if arenaGet? cam l.toNat = some packedProjectionSource ∧
      arenaGet? cam r.toNat = some packedProjectionTarget then
    return projectionPolicy ⟨a, l.toNat, r.toNat, root⟩ w
      (cert.toFinderUpgradeCostClaim finder oldDigest)
  else none

/-- A receipt for the packed vault includes both the optimized amount and
the executable direct word programs. The verifier derives the policy itself. -/
theorem vaultReceipt_sound (finder oldDigest : Hash256)
    (wire : ReifiedSkewWirePayload) (claim : PrivateUpgradeClaim)
    (policy : PinnedUpgradePolicy)
    (built : vaultReceiverPolicy? finder oldDigest wire claim.book.goal.convRoot = some policy)
    (raw : ByteArray) (log : PreChallenge384) (decoder : Aurora.Exec.Scaled384.Decoder)
    (ok : verifyPrivateUpgrade policy claim finder raw = true) :
    claim.book.Collision raw log decoder ∨
    (claim.book.goal.trust = .kernelOnly ∧ claim.book.goal.rules = policy.pinnedRules ∧
     claim.cost.finder = finder ∧ wire.finder = finder ∧
     claim.cost.oldCodeDigest = oldDigest ∧ wire.oldCodeDigest = oldDigest ∧
     claim.cost.newCodeDigest = reifiedSkewCombinedDigest reifiedBoxedToSoaHeader ∧
     claim.cost.requiredDrop = wire.requiredDrop ∧
     0 < wire.requiredDrop ∧ packedSoaFullBundle.measureCost + wire.requiredDrop ≤
       boxedOldBundle.measureCost ∧
     (dynamicCostProfile reifiedSoaRealizerTerm).wcetSteps ≤ reifiedBoxedToSoaBudgets.realizeBudget ∧
     ConvRel Judge.GlobalEnv.empty (fun _ => false) packedProjectionSource packedProjectionTarget ∧
     VaultWordRefines reifiedBoxedToSoaHeader ∧
     EveryHolderExit (transportSkewFloorLive boxedToPackedSoaRatchet boxedOldLive)) := by
  unfold vaultReceiverPolicy? at built
  obtain ⟨cert, adm, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨w, reflected, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨⟨a,l⟩, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨⟨b,r⟩, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨cam, read, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨hOld, hFinder, _⟩ := decodeAndAdmitReifiedSkewBytes?_sound adm
  unfold decodeAndAdmitReifiedSkewBytes? at adm
  split at adm
  · obtain ⟨hdr, decode, adm⟩ := Option.bind_eq_some_iff.mp adm
    obtain ⟨cand, matched, adm⟩ := Option.bind_eq_some_iff.mp adm
    split at adm
    · rename_i same
      have forward := (admitReifiedSkewRatchet?_header adm).trans
        ((sameReifiedSkewHeader_iff _ _).mp same)
      unfold matchBoxedToSoaDecodedHeader at matched
      split at matched
      · rename_i canon
        have canonical := forward.trans ((sameReifiedSkewHeader_iff _ _).mp canon)
        rw [← forward] at decode
        split at built
        · rename_i endpoints
          cases Option.some.inj built
          let k : ProjectionKey := ⟨b, l.toNat, r.toNat, claim.book.goal.convRoot⟩
          have reads : k.Reads packedProjectionSource packedProjectionTarget :=
            ⟨cam, read, endpoints⟩
          rcases reflectiveEqSatUpgrade_sound_preserves_pocket_exit boxedOldLive
              boxedToPackedSoaRatchet cert wire finder oldDigest decode ⟨hFinder, hOld⟩
              reflected reads claim finder raw log decoder ok with
            bad | ⟨trust, rules, _, conv, pay, attribution, old, installed, digest, _, drop, pos,
              bound, _, _, wcet, exits⟩
          · exact .inl bad
          rw [canonical] at digest wcet
          exact .inr ⟨trust, rules, pay, attribution, old.trans installed, installed, digest,
            drop, pos, bound, wcet, conv, vaultWordRefines, exits⟩
        · cases built
      · cases matched
    · cases adm
  · cases adm

end Aurora.OS.Evolution

namespace Aurora.OS.Evolution

open Aurora.Prelude Aurora.Core Aurora.Core.ABT Aurora.Core.Syntax Aurora.Core.Judge
open Aurora.MicroKernel.AuroracMicro Aurora.Meta.SkewTower Aurora.Lithium
open Aurora.Lithium.ZkCircuit Aurora.Exec.Circuit384 Aurora.Rewrite.AurmCertEmit

/-- The checked optimizer output and the statement's public endpoints
are the same terms. An accepted re-interning cannot change the equation. -/
theorem certifyEqSatSkewUpgrade_emits
    {A C D : CompCat} {floor : AbstractFloorSpec A}
    {old : ConcreteSkewBundle A C} {next : ConcreteSkewBundle A D}
    {O F₀ N U V V₀ : Ty stdAlgSig} {spec : FirstOrderFloorSpec A U}
    {src : FirstOrderSkewEndpoint A O V₀} {dst : FirstOrderSkewEndpoint A N V}
    {live : SkewFloorLiveCert floor old} {r : SkewParetoRatchet floor old next}
    {budget : ReifiedSkewBudgets} {cand : ReifiedSkewCandidate spec src dst F₀}
    {source target : ABT} {finder oldDigest : Hash256} {u : ReflectiveUpgrade}
    (made : certifyEqSatSkewUpgrade old live r budget cand source target finder oldDigest = some u) :
    CertifiedRewrite source target u.projection.bytes ∧ target ≠ source ∧
    u.projection.key.Reads source target ∧
    u.cost.finder = finder ∧ u.cost.oldCodeDigest = oldDigest ∧
    u.cost.newCodeDigest = reifiedSkewCombinedDigest cand.header ∧
    encodeReifiedSkewHeaderBytes? finder oldDigest cand.header = some u.wire ∧
    decodeReifiedSkewHeaderBytes? O F₀ N U V u.wire = some cand.header ∧
    reflectSkewWords? old next r budget cand = some u.words := by
  have h := (Option.filter_eq_some_iff.mp made).1
  unfold prepareEqSatSkewUpgrade at h
  obtain ⟨cert, adm, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨wire, encoded, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hdr, decoded, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, guardOk, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨words, reflected, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, lowered, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  have same : sameReifiedSkewHeader cert.header hdr = true := by
    unfold guard at guardOk
    split at guardOk
    · assumption
    · cases guardOk
  have eq := admitReifiedSkewRatchet?_header adm
  rw [eq] at encoded
  rw [← (sameReifiedSkewHeader_iff _ _).mp same, eq] at decoded
  obtain ⟨checked, changed, _, reads⟩ := lowerEqSatBook?_sound lowered
  exact ⟨checked, changed, reads, rfl, rfl, congrArg reifiedSkewCombinedDigest eq,
    encoded, decoded, reflected⟩

end Aurora.OS.Evolution

namespace Aurora.OS.Evolution

open Aurora.Prelude Aurora.Core Aurora.Core.ABT Aurora.Core.Syntax Aurora.Core.Judge
open Aurora.Lithium Aurora.Lithium.ZkCircuit Aurora.Exec.Circuit384 Aurora.Rewrite.AurmCertEmit

/-- The nine word quantities, in the same order as the live and syntactic
profiles. Their equality to the computed profile is checked below. -/
@[expose] def vaultWords : RatchetWords := ⟨24, 10, 14, 8, 4, 1, 0, 1, 4⟩

theorem vaultWords_computed :
    reflectSkewWords? boxedOldBundle packedSoaFullBundle boxedToPackedSoaRatchet
      reifiedBoxedToSoaBudgets reifiedBoxedToSoaCandidate = some vaultWords := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- The clear book layout is independent of all digest limb values. -/
theorem vault_wire_count (p : LoweredProjection) (c : FinderUpgradeCostClaim)
    (layout : p.arena.nodes.size = 22 ∧ p.hidden.length = 2 ∧
      p.prims.length = 7 ∧ p.steps.length = 3) :
    (projectionBook p vaultWords c).statement.numWires = 9122 := by
  obtain ⟨a,b,d,e⟩ := layout
  have delta : unfoldings p.arena.nodes #[] = [] := by
    simp [unfoldings]
  let n := p.arena.nodes.size + p.hidden.length
  let h := n.log2 + 1
  let t := p.prims.length + p.steps.length
  let m := n + (unfoldings p.arena.nodes #[]).length
  change 30 + (n * (57 + 64 + 3 * h + 1 + 3 * h + 2) + n * n) +
    (t + p.prims.length * (4 * (n + 1) + 6 * n + 256) +
      p.steps.length * (3 * (n + 1) + 4 + 8 * n + 3 * (m + t + 1) + 3 * t)) + 87 + 5 = _
  simp only [m, n, h, t, delta, a, b, d, e]
  decide

private theorem ready_of_clear (u : ReflectiveUpgrade) (salt : Digest384)
    (pub : u.claim.publicCostOk u.policy u.wire.finder = true)
    (pin : u.policy.checkProjection u.claim = true)
    (small : u.claim.book.statement.numWires < 16384)
    (ok : u.claim.book.publicOk = true)
    (valid : ValidCircuitWitness u.claim.book.statement (u.assignment salt) = true) :
    u.ready = true := by
  have same := valid_change_salt u.claim.book.statement (u.assignment salt) ⟨0,0,0,0,0,0⟩
  simp only [ReflectiveUpgrade.ready, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨pub, pin⟩, ok⟩, rfl⟩, small⟩, same.trans valid⟩

set_option maxRecDepth 4096 in
/-- Concrete completeness from the finite optimizer, layout and clear-row
checks. The proof constructs the admitted wire, the word reflection and
the pinned private claim without any sender or receiver success premise. -/
theorem reflectiveEqSatUpgrade_complete (finder oldDigest : Hash256) (p : LoweredProjection)
    (lowered : lowerEqSatBook? vaultWords packedProjectionSource packedProjectionTarget = some p)
    (layout : p.arena.nodes.size = 22 ∧ p.hidden.length = 2 ∧
      p.prims.length = 7 ∧ p.steps.length = 3)
    (salt : Digest384)
    (clear :
      let c : FinderUpgradeCostClaim :=
        ⟨finder, oldDigest, reifiedSkewCombinedDigest reifiedBoxedToSoaHeader, 24, 14, 32⟩
      let book := projectionBook p vaultWords c
      book.publicOk = true ∧
      ValidCircuitWitness book.statement ⟨book.assign (projectionWitness p), salt⟩ = true) :
    ∃ u raw, certifyVaultUpgrade finder oldDigest = some u ∧
      CertifiedRewrite packedProjectionSource packedProjectionTarget u.projection.bytes ∧
      u.claim.book.statement.numWires = 9122 ∧ u.claim.book.statement.numWires < 16384 ∧
      proveCircuitBytes384 u.claim.book.statement (u.assignment salt) = some raw ∧
      verifyPrivateUpgrade u.policy u.claim finder raw = true := by
  obtain ⟨wire, encoded, f, _, decoded⟩ := boxedToSoa_wire_encode_decode_ok finder oldDigest
  have admits := (admitReifiedSkewRatchet?_isSome_iff _ _).mpr reifiedBoxedToSoaCandidate_syntax_ok
  obtain ⟨cert, adm⟩ := Option.isSome_iff_exists.mp admits
  have hdr : cert.header = reifiedBoxedToSoaHeader := admitReifiedSkewRatchet?_header adm
  let c : FinderUpgradeCostClaim :=
    ⟨finder, oldDigest, reifiedSkewCombinedDigest reifiedBoxedToSoaHeader, 24, 14, 32⟩
  let u : ReflectiveUpgrade := ⟨p, vaultWords, c, wire⟩
  have cost : cert.toFinderUpgradeCostClaim finder oldDigest = c := by
    unfold ReifiedSkewRatchetCert.toFinderUpgradeCostClaim
    rw [hdr]
    rfl
  have prepared : prepareEqSatSkewUpgrade boxedOldBundle boxedOldLive boxedToPackedSoaRatchet
      reifiedBoxedToSoaBudgets reifiedBoxedToSoaCandidate
      packedProjectionSource packedProjectionTarget finder oldDigest = some u := by
    have self := (sameReifiedSkewHeader_iff reifiedBoxedToSoaHeader reifiedBoxedToSoaHeader).mpr rfl
    unfold prepareEqSatSkewUpgrade
    simp only [Option.bind_eq_bind, adm, Option.bind_some, cost, hdr, encoded, decoded, self,
      guard, ↓reduceIte, Option.pure_def, vaultWords_computed, lowered]
    rfl
  have pub : u.claim.publicCostOk u.policy u.wire.finder = true := by
    simp only [PrivateUpgradeClaim.publicCostOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, ruleTableEq_refl _⟩, rfl⟩,
      isArenaPrefix_iff.mpr ⟨[], List.append_nil _⟩⟩, .head _⟩, Nat.le_refl _⟩,
      (by decide : 0 < 14)⟩, (by decide : 14 ≤ 24)⟩, (digest256Eq_eq_true_iff _ _).mpr rfl⟩, rfl⟩,
      (digest256Eq_eq_true_iff _ _).mpr f.symm⟩, rfl⟩
  have pin : u.policy.checkProjection u.claim = true := by
    change decide (u.claim.book.goal.arena.nodes = p.arena.nodes ∧
      u.claim.book.goal.lhs = p.lhs ∧ u.claim.book.goal.rhs = p.rhs ∧
      u.claim.book.goal.convRoot = p.key.convRoot ∧ u.claim.cost = c ∧
      u.claim.book.exactSums = vaultWords.triples ∧ u.claim.book.bindings = settlementBindings c) = true
    exact decide_eq_true ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have size : u.claim.book.statement.numWires = 9122 := vault_wire_count p c layout
  have small : u.claim.book.statement.numWires < 16384 := by rw [size]; decide
  have ready := ready_of_clear u salt pub pin small clear.1 clear.2
  have made : certifyVaultUpgrade finder oldDigest = some u := by
    unfold certifyVaultUpgrade certifyEqSatSkewUpgrade
    rw [Option.filter_eq_some_iff]
    exact ⟨prepared, ready⟩
  obtain ⟨_, raw, proof, accepted⟩ :=
    certifyEqSatSkewUpgrade_proves boxedOldLive boxedToPackedSoaRatchet reifiedBoxedToSoaBudgets
      reifiedBoxedToSoaCandidate packedProjectionSource packedProjectionTarget finder oldDigest u made salt
  rw [show u.wire.finder = finder from f] at accepted
  exact ⟨u, raw, made, (lowerEqSatBook?_sound lowered).1, size, small, proof, accepted⟩

end Aurora.OS.Evolution

end
