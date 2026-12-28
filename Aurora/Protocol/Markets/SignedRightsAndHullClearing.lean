module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Markets.SignedRights
public import Aurora.Protocol.Markets.SplineHull
public import Aurora.Protocol.Markets.PolytopeClearing
public import Aurora.Protocol.Markets.MarketRows

-- Execute the ledger and circuit regressions during elaboration.
meta import Aurora.Protocol.Markets.SignedRights
meta import Aurora.Protocol.Markets.SplineHull
meta import Aurora.Protocol.Markets.PolytopeClearing
meta import Aurora.Protocol.Markets.MarketRows

/-!
# Signed market settlement

The registered book, quotes and current sub-asset state are fixed before
the solver supplies a clearing. The vault partitions one authenticated
post-transition hoard between redemption and portfolio payouts.

The input encoder opens amounts, slack and intermediate arithmetic, but
does not serialize individual notes or keys. Only the carry tape is private
to the arithmetic circuit. The ledger must derive the public inputs from
the typed proposal and authenticate the state transition at settlement.
-/

set_option autoImplicit false
@[expose] public section

namespace Aurora.Proof.ProvableCircuit
open Aurora.Exec.FieldsSoA

/-- Satisfaction is the rank-one evaluator at the packed binary field. -/
def ProvableCircuit.Satisfied (c : ProvableCircuit GF192Word)
    (pub priv : Array GF192Word) : Prop :=
  c.evalClear gf192RingModel pub priv = true

end Aurora.Proof.ProvableCircuit

namespace Aurora.Protocol.Markets
open Aurora.Proof.ProvableCircuit Aurora.Exec.FieldsSoA
open Aurora.Protocol.CustodyAndSettlement (NullifierLedger Pool5JoinSplitTx)

variable {m r n : Nat}

structure MarketTerms (m r n : Nat) where
  current : SignedBook
  degree : Nat
  denominator : Nat
  quotes : List Int
  book : PolytopeBook m r n
  totalLocked : Nat

structure MarketProposal (m r n : Nat) where
  after : SignedBook
  issuerDelta : Int
  atoms : List SplineAtom
  clearing : PolytopeCert m r n
  escrow : Nat

def marketDelta (p : MarketTerms m r n) (v : MarketProposal m r n) : SignedBatchDelta :=
  ⟨p.current.home.right, p.current, v.after, v.issuerDelta⟩

def marketHull (p : MarketTerms m r n) (v : MarketProposal m r n) : BSplineHull :=
  ⟨p.degree, p.denominator, p.quotes, v.atoms⟩

def checkSignedMarketBatch (p : MarketTerms m r n) (v : MarketProposal m r n) : Bool :=
  checkSignedBatch (marketDelta p v) &&
  checkBSplineHullNoArbitrage (marketHull p v) &&
  checkPolytopeClearingAndEscrow p.book v.clearing v.escrow &&
  decide (v.after.home.lockedCollateral + v.escrow ≤ p.totalLocked)

namespace MarketRows

/-- The shell checks membership, ownership and the frozen flag. The
integer gates enforce both sides of the change and each collateral bound. -/
def rightsRows (d : SignedBatchDelta) : List Eqn :=
  eqN (if checkSignedStructure d then 1 else 0) 1 ++
  eqN d.before.bearerTotal d.before.home.owing ++
  mulLeN d.before.home.owing d.asset.unitCollateralCap.toNat d.before.home.lockedCollateral ++
  mulLeN d.after.home.owing d.asset.unitCollateralCap.toNat d.after.home.lockedCollateral ++
  addZ d.before.home.signed d.issuerDelta d.after.home.signed ++
  addZ d.after.bearerTotal d.issuerDelta d.before.bearerTotal

theorem check_rightsRows (d : SignedBatchDelta) : check (rightsRows d) = checkSignedBatch d := by
  apply Bool.eq_iff_iff.mpr
  simp only [rightsRows, check_append, check_eqN, check_addZ, check_mulLeN, checkSignedBatch,
    Bool.and_eq_true, decide_eq_true_eq, eq_comm (a := d.after.home.signed)]
  cases checkSignedStructure d <;> simp

/-- The same support is used for each column. Single-coordinate bounds
alone would permit the quadratic spread arbitrage. -/
def splineRows (c : BSplineHull) : List Eqn :=
  leN 1 c.denominator ++ eqN c.quotes.length (c.degree+1) ++
  leN c.atoms.length (c.degree+1) ++ leZ 1 c.mass ++
  c.quotes.flatMap (leZ 0) ++ eqZ c.quotes.sum (c.denominator ^ c.degree : Nat) ++
  c.atoms.flatMap (fun a => leN a.x c.denominator ++ leN 1 a.weight ++
    eqN (bernsteinBasis c.degree c.denominator a.x).sum (c.denominator ^ c.degree)) ++
  (List.range (c.degree+1)).flatMap (fun j => mulZ c.mass (c.quote j) (c.moment j))

theorem check_splineRows (c : BSplineHull) :
    check (splineRows c) = checkBSplineHullNoArbitrage c := by
  have pos (z : Int) : 1 ≤ z ↔ 0 < z := by omega
  apply Bool.eq_iff_iff.mpr
  simp only [splineRows, check_append, check_eqN, check_leN, check_leZ, check_eqZ, check_mulZ,
    check_flatMap, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, checkBSplineHullNoArbitrage,
    pos, Nat.succ_le_iff]

section Polytope

variable {m r n : Nat}

/-- Emit the equations for every index, including all rows of a rectangular book. -/
def polyFor (f : Fin n → List Eqn) := (List.finRange n).flatMap f

private theorem check_polyFor (f : Fin n → List Eqn) :
    check (polyFor f) = true ↔ ∀ i, check (f i) = true := by
  simp only [polyFor, check, List.all_flatMap, List.all_eq_true, List.mem_finRange, true_implies]

/-- Record every partial sum in the same order as the executable fold. -/
def polySumRows : {n : Nat} → (Fin n → Int) → List Eqn
  | 0, _ => []
  | n+1, f =>
    let tail := fun i : Fin n => f i.succ
    addZ (f 0) (polySum tail) (polySum f) ++ polySumRows tail

private theorem check_polySumRows (f : Fin n → Int) : check (polySumRows f) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [polySumRows]
    simp only [check_append, check_addZ, polySum_succ, ih, decide_true, Bool.and_true]

def polyDotRows (a b : Fin n → Int) : List Eqn :=
  polyFor (fun i => mulZ (a i) (b i) (a i * b i)) ++ polySumRows (fun i => a i * b i)

private theorem check_polyDotRows (a b : Fin n → Int) : check (polyDotRows a b) = true := by
  rw [polyDotRows, check_append, check_polySumRows, Bool.and_true, check_polyFor]
  intro i
  rw [check_mulZ]
  exact decide_eq_true rfl

/-- Encode a choice between zero and the endpoint t by x(x - t) = 0
over the integers. This covers both binary outcomes and active bounds. -/
def polyEndpoints (x t : Int) : List Eqn :=
  addZ (x-t) t x ++ mulZ x (x-t) 0

private theorem check_polyEndpoints (x t : Int) :
    check (polyEndpoints x t) = true ↔ x = 0 ∨ x = t := by
  simp only [polyEndpoints, check_append, check_addZ, check_mulZ, Bool.and_eq_true,
    decide_eq_true_eq, Int.sub_add_cancel, Int.mul_eq_zero, Int.sub_eq_zero, true_and]

def polyActiveRows (p : PolytopeBook m r n) (c : PolytopeCert m r n) (i : Fin n) : List Eqn :=
  match c.basis i with
  | .inl _ => []
  | .inr k => polyEndpoints (c.fill k) (p.capacity k)

private theorem check_polyActiveRows (p : PolytopeBook m r n) (c : PolytopeCert m r n)
    (i : Fin n) : check (polyActiveRows p c i) = true ↔ polyBasisActive p c i = true := by
  unfold polyActiveRows polyBasisActive
  cases c.basis i with
  | inl _ => exact Iff.rfl
  | inr k =>
    simp only [check_polyEndpoints, decide_eq_true_eq]
    omega

/-- Every nonzero cofactor contributes a signed product and the trace of
its minor. A skipped branch explicitly contributes a zero entry. -/
def polyCofactor (M : Fin (n+1) → Fin (n+1) → Int) (j : Fin (n+1)) : Int :=
  if M 0 j = 0 then 0 else
    (if j.val % 2 = 0 then M 0 j else -M 0 j) *
      polyDet (fun i k : Fin n => M i.succ (polySkip j k))

def polyDetRows : {n : Nat} → (Fin n → Fin n → Int) → List Eqn
  | 0, M => eqZ (polyDet M) 1
  | n+1, M =>
    polySumRows (polyCofactor M) ++ eqZ (polySum (polyCofactor M)) (polyDet M) ++
    polyFor fun j : Fin (n+1) =>
      if M 0 j = 0 then eqZ (M 0 j) 0 else
        let minor := fun i k : Fin n => M i.succ (polySkip j k)
        let signed := if j.val % 2 = 0 then M 0 j else -M 0 j
        mulZ signed (polyDet minor) (polyCofactor M j) ++ polyDetRows minor

private theorem check_polyDetRows (M : Fin n → Fin n → Int) : check (polyDetRows M) = true := by
  induction n with
  | zero => rw [polyDetRows, check_eqZ]; exact decide_eq_true rfl
  | succ n ih =>
    have hsum : polySum (polyCofactor M) = polyDet M := rfl
    rw [polyDetRows, check_append, check_append, check_polySumRows, check_eqZ,
      decide_eq_true hsum, Bool.true_and, Bool.true_and, check_polyFor]
    intro j
    by_cases h : M 0 j = 0
    · rw [ite_eq_left h, check_eqZ, decide_eq_true h]
    · rw [ite_eq_right h]
      simp only [check_append, check_mulZ, ih, polyCofactor, h, ↓reduceIte, decide_true,
        Bool.and_true]

def polyBasisRows (p : PolytopeBook m r n) (c : PolytopeCert m r n) : List Eqn :=
  polyFor (fun k => leN (c.fill k) (p.capacity k)) ++
  polyFor (fun j => polyDotRows (p.legs j) (fun k => c.fill k) ++
    eqZ (polyExposure p c j) (p.supply j)) ++
  polyFor (polyActiveRows p c) ++
  (polyDetRows (polyBasis p c) ++ eqN (polyDet (polyBasis p c)).natAbs 1)

private theorem check_polyBasisRows (p : PolytopeBook m r n) (c : PolytopeCert m r n) :
    check (polyBasisRows p c) = checkPolytopeBasis p c := by
  apply Bool.eq_iff_iff.mpr
  simp only [polyBasisRows, checkPolytopeBasis, check_append, Bool.and_eq_true,
    check_polyFor, check_polyActiveRows, check_polyDotRows, check_polyDetRows, true_and,
    check_leN, check_eqN, check_eqZ, decide_eq_true_eq, Int.natAbs_eq_iff, Int.natCast_one]

/-- Both sides of every dual column are recomputed from the posted book.
The last comparison charges the cash leg against the same locked balance. -/
def polyDualRows (p : PolytopeBook m r n) (c : PolytopeCert m r n) (locked : Nat) : List Eqn :=
  let d := (c.scale : Int)
  let w := fun i => (c.mult i : Int)
  let amount := polySum fun i => w i * p.b i
  let cash := d * p.offset
  let budget := d * (locked : Int)
  (polyFor (fun j => polyEndpoints (c.vertex j) 1) ++
    polyFor (fun i => polyDotRows (p.A i) c.vertex ++
      leZ (polySum fun j => p.A i j * c.vertex j) (p.b i))) ++
  leZ 1 d ++
  polyFor (fun j =>
    let target := d * polyExposure p c j
    polyDotRows w (fun i => p.A i j) ++ mulZ d (polyExposure p c j) target ++
    eqZ (polySum fun i => w i * p.A i j) target) ++
  (polyDotRows w p.b ++ mulZ d p.offset cash ++ mulZ d (locked : Int) budget ++
    addZ amount cash (amount + cash) ++ leZ (amount + cash) budget)

private theorem check_polyDualRows (p : PolytopeBook m r n) (c : PolytopeCert m r n)
    (locked : Nat) : check (polyDualRows p c locked) = checkPolytopeDual p c locked := by
  have pos : (1 : Int) ≤ (c.scale : Int) ↔ 0 < (c.scale : Int) := by omega
  apply Bool.eq_iff_iff.mpr
  simp only [polyDualRows, checkPolytopeDual, check_append, Bool.and_eq_true, check_polyFor,
    check_polyEndpoints, check_polyDotRows, check_leZ, check_mulZ, check_eqZ, check_addZ,
    decide_eq_true_eq, ValidPolyOutcome, true_and, pos]

def polyRows (p : PolytopeBook m r n) (c : PolytopeCert m r n) (locked : Nat) : List Eqn :=
  polyBasisRows p c ++ polyDualRows p c locked

@[simp] theorem check_polyRows (p : PolytopeBook m r n) (c : PolytopeCert m r n)
    (locked : Nat) : check (polyRows p c locked) = checkPolytopeClearingAndEscrow p c locked := by
  rw [polyRows, check_append, check_polyBasisRows, check_polyDualRows, checkPolytopeClearingAndEscrow]

end Polytope

def stepRows (p : MarketTerms m r n) (v : MarketProposal m r n) : List Eqn :=
  rightsRows (marketDelta p v) ++ splineRows (marketHull p v) ++
  polyRows p.book v.clearing v.escrow ++
  (addN v.after.home.lockedCollateral v.escrow (v.after.home.lockedCollateral + v.escrow) ++
   leN (v.after.home.lockedCollateral + v.escrow) p.totalLocked)

theorem check_stepRows (p : MarketTerms m r n) (v : MarketProposal m r n) :
    check (stepRows p v) = checkSignedMarketBatch p v := by
  simp only [stepRows, check_append, check_rightsRows, check_splineRows, check_polyRows,
    check_addN, decide_true, Bool.true_and, check_leN, checkSignedMarketBatch]

end MarketRows

open MarketRows

def compileSignedMarketStepCircuit (p : MarketTerms m r n) (v : MarketProposal m r n) :
    ProvableCircuit GF192Word := compile (stepRows p v)

def marketPublicInputs (p : MarketTerms m r n) (v : MarketProposal m r n) :=
  pub (stepRows p v)

def marketPrivateWires (p : MarketTerms m r n) (v : MarketProposal m r n) :=
  priv (stepRows p v)

/-- Exact evaluation on the generated witness. -/
theorem signedMarketCircuit_iff_validStep (p : MarketTerms m r n) (v : MarketProposal m r n) :
    (compileSignedMarketStepCircuit p v).Satisfied (marketPublicInputs p v) (marketPrivateWires p v) ↔
      checkSignedMarketBatch p v = true := by
  rw [ProvableCircuit.Satisfied, compileSignedMarketStepCircuit, marketPublicInputs,
    marketPrivateWires, compile_iff, check_stepRows]

/-- Choosing different carries cannot turn an invalid proposal into a valid one. -/
theorem signedMarketCircuit_exists_iff (p : MarketTerms m r n) (v : MarketProposal m r n) :
    (∃ w, (compileSignedMarketStepCircuit p v).Satisfied (marketPublicInputs p v) w) ↔
      checkSignedMarketBatch p v = true := by
  simp only [ProvableCircuit.Satisfied, compileSignedMarketStepCircuit, marketPublicInputs,
    compile_exists_iff, check_stepRows]

/-- Joint solvency, including simultaneous full redemption and the worst
feasible portfolio payout. No escrow can be counted a second time. -/
theorem signedMarketCircuit_solvent (p : MarketTerms m r n) (v : MarketProposal m r n)
    (w : Array GF192Word)
    (ok : (compileSignedMarketStepCircuit p v).Satisfied (marketPublicInputs p v) w) :
    v.after.signedNet = 0 ∧ v.after.freeze.checkFrozen p.current.home.right = true ∧
    (∀ y, ValidPolyOutcome p.book y →
      ((v.after.home.owing * p.current.home.right.unitCollateralCap.toNat : Nat) : Int) +
        polyPayout p.book v.clearing y ≤ (p.totalLocked : Int)) ∧
    (∀ position, (∀ x, x ≤ p.denominator → 0 ≤ splinePayoff (marketHull p v) position x) →
      0 ≤ splineCost (marketHull p v) position) := by
  have valid := (signedMarketCircuit_exists_iff p v).mp ⟨w, ok⟩
  simp only [checkSignedMarketBatch, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨rights, hull⟩, clearing⟩, splitLock⟩ := valid
  obtain ⟨_, net, _, backed, _⟩ := signedBatch_conserves_net_zero_and_backing _ rights
  refine ⟨net, signedBatch_freeze_valid _ rights, ?_, bSplineHull_blocks_dutch_book _ hull⟩
  intro y hy
  have pay := polytopeEscrow_covers_every_valid_outcome _ _ _ clearing y hy
  simp only [marketDelta] at backed
  omega

/-- What a verifier holds fixes the statement. The circuit is a function of the width schedule
alone, so one built from other values with the same widths is this circuit; and at that schedule
the public inputs determine every equation, so two proposals that a verifier cannot tell apart by
circuit and public inputs have the same equations and the same verdict. -/
theorem signedMarket_view_determines_statement (p p' : MarketTerms m r n)
    (v v' : MarketProposal m r n)
    (widths : (stepRows p v).map Eqn.width = (stepRows p' v').map Eqn.width)
    (inputs : marketPublicInputs p v = marketPublicInputs p' v') :
    compileSignedMarketStepCircuit p v = compileSignedMarketStepCircuit p' v' ∧
      stepRows p v = stepRows p' v' ∧
      checkSignedMarketBatch p v = checkSignedMarketBatch p' v' := by
  have rows := pub_inj widths inputs
  refine ⟨compile_eq_of_widths widths, rows, ?_⟩
  rw [← check_stepRows, ← check_stepRows, rows]

/-- A circuit taken from the prover is sound when its width schedule is the proposal's: the
proposal's public inputs are the only place the values enter. -/
theorem signedMarketCircuit_sound_of_widths (p : MarketTerms m r n) (v : MarketProposal m r n)
    (es : List Eqn) (widths : es.map Eqn.width = (stepRows p v).map Eqn.width)
    (w : Array GF192Word) (ok : (compile es).Satisfied (marketPublicInputs p v) w) :
    checkSignedMarketBatch p v = true := by
  rw [← check_stepRows]
  exact compile_sound_of_widths _ es widths w ok

/-- The chain supplies the book, the current pool, the collateral it actually holds for the home
port after the transition (`lockedAfter`) and the grant verifier. Only a satisfying proposal whose
claimed lock is that amount may update the pool. -/
def settleSignedMarket (p : MarketTerms m r n) (v : MarketProposal m r n)
    (w : Array GF192Word) (pool : NullifierLedger) (lockedAfter : Nat) (auth : DebitAuthority)
    (tx : Pool5JoinSplitTx) : Option (SignedBook × NullifierLedger) :=
  if (compileSignedMarketStepCircuit p v).evalClear gf192RingModel (marketPublicInputs p v) w then
    applySignedBatch p.current pool lockedAfter auth (marketDelta p v) tx
  else none

/-- The installed book is the proposal's, its lock is the chain's own post-lock, and that lock
plus the escrow fits in the chain's total. -/
theorem settleSignedMarket_backed (p : MarketTerms m r n) (v : MarketProposal m r n)
    (w : Array GF192Word) (pool pool' : NullifierLedger) (lockedAfter : Nat)
    (auth : DebitAuthority) (tx : Pool5JoinSplitTx) (next : SignedBook)
    (run : settleSignedMarket p v w pool lockedAfter auth tx = some (next, pool')) :
    next = v.after ∧ next.signedNet = 0 ∧
    next.freeze.checkFrozen p.current.home.right = true ∧
    next.home.lockedCollateral = lockedAfter ∧
    lockedAfter + v.escrow ≤ p.totalLocked ∧
    (∀ y, ValidPolyOutcome p.book y → polyPayout p.book v.clearing y ≤ (v.escrow : Int)) ∧
    Aurora.Protocol.CustodyAndSettlement.applyPool5JoinSplit pool tx = some pool' := by
  unfold settleSignedMarket at run
  split at run
  · rename_i sat
    obtain ⟨_, h, _, lock, _, _, _, _, applied⟩ := applySignedBatch_authorized _ _ _ _ _ _ _ _ run
    change v.after = next at h
    subst next
    obtain ⟨net, frozen, _⟩ := signedMarketCircuit_solvent p v w sat
    have valid := (signedMarketCircuit_exists_iff p v).mp ⟨w, sat⟩
    simp only [checkSignedMarketBatch, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact ⟨rfl, net, frozen, lock.symm, by rw [lock]; exact valid.2,
      polytopeEscrow_covers_every_valid_outcome _ _ _ valid.1.2, applied⟩
  · cases run

def exampleTerms : MarketTerms 2 2 2 :=
  ⟨signedBatchExample.before, quadraticHull.degree, quadraticHull.denominator,
    quadraticHull.quotes, polyBookExample, 34⟩

def exampleProposal : MarketProposal 2 2 2 :=
  ⟨signedBatchExample.after, signedBatchExample.issuerDelta, quadraticHull.atoms, polyCertExample, 4⟩

/-- Three holders, one shielded note, a two-atom quadratic price and two
simultaneously filled orders. Removing one collateral unit breaks solvency
even though both obligations individually fit in the new hoard. -/
theorem signedMarketCircuit_witness :
    (compileSignedMarketStepCircuit exampleTerms exampleProposal).Satisfied
      (marketPublicInputs exampleTerms exampleProposal) (marketPrivateWires exampleTerms exampleProposal) ∧
    (let short := { exampleTerms with totalLocked := 33 }
     ¬ ∃ w, (compileSignedMarketStepCircuit short exampleProposal).Satisfied
       (marketPublicInputs short exampleProposal) w) := by
  constructor
  · apply (signedMarketCircuit_iff_validStep _ _).mpr
    simp only [checkSignedMarketBatch, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨signedBatchExample_ok, quadraticHull_accepted⟩, polytopeExample_accepted⟩, Nat.le_refl 34⟩
  · intro short h
    have ok := (signedMarketCircuit_exists_iff _ _).mp h
    have bound := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
    exact absurd (show 34 ≤ 33 from bound) (by decide)

-- Also exercise the generated arrays and the field evaluator directly.
#guard (compileSignedMarketStepCircuit exampleTerms exampleProposal).evalClear gf192RingModel
  (marketPublicInputs exampleTerms exampleProposal) (marketPrivateWires exampleTerms exampleProposal)
#guard let short := { exampleTerms with totalLocked := 33 }
       !(compileSignedMarketStepCircuit short exampleProposal).evalClear gf192RingModel
         (marketPublicInputs short exampleProposal) (marketPrivateWires short exampleProposal)


open Aurora.Protocol.CustodyAndSettlement
open Aurora.Prelude (Hash256 defaultCompress256)

/-! The market and FIFO regressions use the same two-unit issuance and
the same authenticated path for its first spend. All keys are test data. -/
namespace SignedPool5Fixture

def key : Hash256 := ⟨5, 0, 0, 0⟩
def note : Pool5Note :=
  ⟨exampleTerms.current.home.right.poolAsset, 2, pool5Owner defaultCompress256 key, ⟨6, 0, 0, 0⟩⟩
def cm := pool5Commit defaultCompress256 note
def path := List.replicate pool5Depth (Pool5QuadStep.mk pool5Empty pool5Empty pool5Empty)
def pool : NullifierLedger :=
  ⟨pool5QuadRoot 0 pool5Empty path, fun _ => false, 0, fun _ => none, 0⟩
def funding : Pool5JoinSplitTx :=
  ⟨note.assetId, [], [(note, cm)], 2, 0, 0, jsRouteTag, jsBindTag, [(0, path)]⟩
def spend : Pool5Spend := ⟨note, key, 0, path, pool5Nullifier defaultCompress256 cm key 0⟩

end SignedPool5Fixture

open SignedPool5Fixture in
/-- Exercise the ledger adapter with a new note at leaf zero. The fixture
grants issuance only to the home account. The two other balances survive
the note redemption, and a replay at the original counter fails. -/
def signedMarketPool5Example : Bool := Id.run do
  let p := exampleTerms
  let a := p.current.home.right
  let tx := funding
  let owners := exampleProposal.after.claims.take 2
  let leaf : BearerCell := ⟨.shielded 0 note, 0⟩
  let v := { exampleProposal with after := ⟨exampleProposal.after.home, owners ++ [leaf]⟩ }
  let w := marketPrivateWires p v
  let auth : DebitAuthority := fun who _ _ => who == a.issuerAccount
  if (applySignedBatch p.current pool 30 (fun _ _ _ => false) (marketDelta p v) tx).isSome then
    return false
  let locked := v.after.home.lockedCollateral
  if (settleSignedMarket p v w pool (locked + 1) auth tx).isSome then return false
  let some (issued, pool') := settleSignedMarket p v w pool locked auth tx | return false
  let frozen := issued.freeze
  let proof := spend
  let spent := { pool' with spent := fun tag => tag == proof.nullifier }
  if (unwindPool5 a frozen.home leaf spent proof 0 2).isSome then return false
  if (unwindPool5 a frozen.home leaf pool' proof 0 3).isSome then return false
  let some paid := unwindPool5 a frozen.home leaf pool' proof 0 2 | return false
  return frozen.checkFrozen a && paid.paid == 6 && paid.home.lockedCollateral == 24 &&
    paid.home.owing == 8 && paid.recipient == note.owner &&
    (SignedBook.mk paid.home (owners ++ [paid.bearer])).checkFrozen a &&
    (unwindPool5 a paid.home paid.bearer pool' proof 0 2).isNone

#guard signedMarketPool5Example

end Aurora.Protocol.Markets
end
