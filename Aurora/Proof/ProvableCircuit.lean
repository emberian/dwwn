module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.CatgradOpticPullback
public import Aurora.Proof.ProvableCircuit.Compiler
public import Aurora.Proof.ProvableCircuit.Cubic
public import Aurora.Proof.ProvableCircuit.Separation
public import Aurora.Proof.BridgeCut
import all Init.Control.State
import all Init.Data.Array.Basic
import all Aurora.Exec.OpenHypergraphCsrInterface
import all Aurora.Exec.OpenHypergraphCsr
import all Aurora.Exec.CatgradPortRows
import all Aurora.Exec.CatgradGraph
import all Aurora.Exec.CatgradGate
import all Aurora.Exec.CatgradWavefrontSsa
import all Aurora.Exec.CatgradOpticPullback
import all Aurora.Proof.ProvableCircuit.Compiler

/-!
# From verifier code to blinded cubic zerocheck

Rows use little-endian Boolean addresses. The prover fixes the wire assignment and
independent additive pads before the separation point is sampled. Each round sends
three masked coefficients before its challenge. The receiver needs only the public
instance, transcript and one authenticated SealC opening. The authentication interface
is explicit so the algebraic error budget does not silently include PCS binding.

The opening must bind the same three multilinear columns, the pad bank and the
correlated cross term. A proof from an untrusted sender alone cannot supply this
oracle. The executable reference oracle below belongs on the prover side.
-/

set_option autoImplicit false

public section
namespace Aurora.Proof.ProvableCircuit

open Aurora.Prelude Aurora.Proof.MBP Aurora.Proof.JaggedLayout
open Aurora.Proof.FoldCore Aurora.Proof.PresSquares Aurora.Proof.BridgeCut
open Aurora.Proof.JaggedRound (Table Cancel mle_bindFirst agreement_le)
variable {R : Type} (C : CommRingModel R) {m : Nat}

@[expose] def ProvableCircuit.depth (c : ProvableCircuit R) := circuitDepth c.rows.length

/-- Evaluate each sparse row once before building the column closures. -/
@[expose] def gateTable (c : ProvableCircuit R) (pub wit : Array R) : Array (Words R) :=
  (c.rows.map fun g => g.eval C pub wit).toArray

@[expose] def tableRow (data : Array (Words R)) (y : Fin m → Bool) : Words R :=
  data[cubeIndex y]?.getD (C.zero, C.zero, C.zero)

/-- Pad by the satisfying triple (0,0,0), including the empty program. -/
@[expose] def triples (c : ProvableCircuit R) (pub wit : Array R) :
    (Fin c.depth → Bool) → Words R :=
  tableRow C (gateTable C c pub wit)

@[expose] def defect (v : Words R) : R := C.ringSub (C.mul v.1 v.2.1) v.2.2

@[expose] def columns (c : ProvableCircuit R) (pub wit : Array R) (τ : Fin c.depth → R) :
    Columns R c.depth :=
  -- Keep the array binding outside the function-valued row accessor.
  -- Eta expansion of a partially applied triples can rebuild it per lookup.
  let data := gateTable C c pub wit
  let t := tableRow C (m := c.depth) data
  ⟨eqBasis C τ, fun y => (t y).1, fun y => (t y).2.1, fun y => (t y).2.2⟩

theorem evalClear_iff [DecidableEq R] (c : ProvableCircuit R) (pub wit : Array R) :
    c.evalClear C pub wit = true ↔ ∀ y, defect C (triples C c pub wit y) = C.zero := by
  simp only [ProvableCircuit.evalClear, List.all_eq_true, decide_eq_true_eq,
    triples, tableRow, gateTable, List.getElem?_toArray, List.getElem?_map, defect, CommRingModel.ringSub]
  constructor
  · intro h y
    cases e : c.rows[cubeIndex y]? with
    | none =>
      change C.add (C.mul C.zero C.zero) (C.neg C.zero) = C.zero
      rw [C.zero_mul, C.add_right_neg]
    | some g =>
      have ok := h g (List.mem_of_getElem? e)
      exact (congrArg (fun z => C.add z (C.neg (g.eval C pub wit).2.2)) ok).trans
        (C.add_right_neg _)
  · intro h g hg
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hg
    obtain ⟨y, hy⟩ := cubeIndex_surjective (m := c.depth) i (Nat.lt_of_lt_of_le hi (circuitDepth_fits _))
    have hz := h y
    rw [hy, List.getElem?_eq_getElem hi, he] at hz
    exact (C.neg_unique hz).trans (C.neg_neg _)

theorem total_eq_mle (c : ProvableCircuit R) (pub wit : Array R) (τ : Fin c.depth → R) :
    total C (columns C c pub wit τ) = mle C (defect C ∘ triples C c pub wit) τ :=
  (mle_eq_cubeSum1 C _ _).symm

private theorem total_zero [DecidableEq R] (c : ProvableCircuit R) (pub wit : Array R)
    (τ : Fin c.depth → R) (h : c.evalClear C pub wit = true) :
    total C (columns C c pub wit τ) = C.zero := by
  have hz : ∀ {n : Nat}, cubeSum1 C (fun _ : Fin n → Bool => C.zero) = C.zero := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [cubeSum1, ih, C.add_zero]
  rw [total_eq_mle, mle_eq_cubeSum1]
  simp only [Function.comp_apply, (evalClear_iff C c pub wit).mp h, C.mul_zero, hz]

/-- Equality polynomial in linear time, independent of the table size. -/
@[expose] def eqAt : {n : Nat} → (Fin n → R) → (Fin n → R) → R
  | 0, _, _ => C.one
  | _+1, τ, x =>
    C.mul (C.add (C.mul (C.eq1 (headFin x) false) (C.eq1 (headFin τ) false))
      (C.mul (headFin x) (headFin τ))) (eqAt (tailFin τ) (tailFin x))

theorem eqAt_exact (τ x : Fin m → R) : mle C (eqBasis C τ) x = eqAt C τ x := by
  induction m with
  | zero => rw [mle_eq_cubeSum1, cubeSum1, eqBasis, eqBasis, C.one_mul, eqAt]
  | succ n ih =>
    rw [mle_eq_cubeSum1, cubeSum1, eqAt, ← ih, mle_eq_cubeSum1, C.right_distrib,
      mul_cubeSum1, mul_cubeSum1]
    congr 1 <;> apply congrArg (cubeSum1 C) <;> funext y <;>
      simp only [eqBasis, headFin, consFin, C.mul_four_interchange
        (C.eq1 _ _) (eqBasis _ _ _) (C.eq1 _ _) (eqBasis _ _ _)] <;> rfl

abbrev RoundLog (R : Type) := List (Words R × R)

/-- Fresh pad triples for each compressed message and the three final openings. -/
structure Pads (R : Type) where
  round : Nat → Words R
  terminal : Words R

@[expose] def replay (s : R) (p : RoundLog R) : R :=
  p.foldl (fun a z => decode C a z.1 z.2) s

@[expose] def atPoint (p : RoundLog R) : Fin m → R := tauPoint C (p.map Prod.snd)

@[expose] def padStep (pads : Pads R) (st : Nat × R) (x : R) : Nat × R :=
  (st.1 + 1, decode C st.2 (pads.round st.1) x)

@[expose] def padClaim (pads : Pads R) (xs : List R) : R :=
  (xs.foldl (padStep C pads) (0, C.zero)).2

theorem pad_next (pads : Pads R) (xs : List R) (x : R) :
    padClaim C pads (xs ++ [x]) = decode C (padClaim C pads xs) (pads.round xs.length) x := by
  have count (ys : List R) (st : Nat × R) :
      (ys.foldl (padStep C pads) st).1 = st.1 + ys.length := by
    induction ys generalizing st with
    | nil => rfl
    | cons a ys ih => rw [List.foldl_cons, ih, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm st.1 ys.length]; rfl
  rw [padClaim, List.foldl_append, List.foldl_cons, List.foldl_nil, padStep, count, Nat.zero_add]
  rfl

@[expose] def residual : {n : Nat} → Columns R n → RoundLog R → R
  | _, f, [] => total C f
  | 0, f, _ :: _ => total C f
  | _ + 1, f, z :: p => residual (bindCols C f z.2) p

@[expose] def nextWords : {n : Nat} → Columns R n → RoundLog R → Words R
  | 0, _, _ => (C.zero, C.zero, C.zero)
  | _ + 1, f, [] => honestWords C f
  | _ + 1, f, z :: p => nextWords (bindCols C f z.2) p

@[expose] def maskedSum (f : Columns R m) (pads : Pads R) (p : RoundLog R) : R :=
  C.add (residual C f p) (padClaim C pads (p.map Prod.snd))

@[expose] def sendWords (f : Columns R m) (pads : Pads R) (p : RoundLog R) : Words R :=
  plus C (nextWords C f p) (pads.round p.length)

private theorem true_next (f : Columns R m) (p : RoundLog R) (lt : p.length < m)
    (msg : Words R) (x : R) :
    decode C (residual C f p) (nextWords C f p) x = residual C f (p ++ [(msg,x)]) := by
  induction m generalizing p with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    cases p with
    | nil => rw [residual, nextWords, List.nil_append, residual, residual, decode_honest]
    | cons z p =>
      rw [residual, nextWords, List.cons_append, residual]
      exact ih _ _ (Nat.lt_of_succ_lt_succ lt)

theorem masked_next (f : Columns R m) (pads : Pads R) (p : RoundLog R)
    (lt : p.length < m) (msg : Words R) (x : R) :
    decode C (maskedSum C f pads p) (sendWords C f pads p) x =
      maskedSum C f pads (p ++ [(msg,x)]) := by
  rw [maskedSum, sendWords, decode_add, true_next C f p lt msg, maskedSum,
    List.map_append, List.map_cons, List.map_nil, pad_next, List.length_map]

private theorem replay_next (s : R) (p : RoundLog R) (u : Words R) (x : R) :
    replay C s (p ++ [(u,x)]) = decode C (replay C s p) u x := by
  rw [replay, List.foldl_append]
  rfl

private theorem replay_honest (f : Columns R m) (pads : Pads R) (s : R)
    (p : RoundLog R) (cs : List R) (len : p.length + cs.length = m)
    (ok : replay C s p = maskedSum C f pads p) :
    let tr := playFrom (sendWords C f pads) p cs
    tr.length = m ∧ replay C s tr = maskedSum C f pads tr := by
  induction cs generalizing p with
  | nil => rw [playFrom_nil]; exact ⟨len, ok⟩
  | cons x cs ih =>
    rw [playFrom_cons]
    refine ih (p ++ [(sendWords C f pads p,x)]) ?_ ?_
    · rw [List.length_append, List.length_singleton, Nat.add_right_comm p.length 1]
      exact len
    · have lt : p.length < m := len ▸ Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
      rw [replay_next, ok, masked_next C f pads p lt]

/-- Recovering the correct claim from a wrong one costs at most three challenges,
even when the sender adapts to the entire public prefix. -/
theorem badRound_le (dom : Cancel C) (f : Columns R m) (pads : Pads R)
    (s : R) (p : RoundLog R) (lt : p.length < m) (msg : Words R)
    (wrong : replay C s p ≠ maskedSum C f pads p) (xs : List R) (nd : xs.Nodup)
    (good : ∀ x ∈ xs, replay C s (p ++ [(msg,x)]) = maskedSum C f pads (p ++ [(msg,x)])) :
    xs.length ≤ 3 := by
  apply agreement_le C dom (decode_degree C (replay C s p) msg)
    (decode_degree C (maskedSum C f pads p) (sendWords C f pads p)) _ xs nd
  · intro x hx
    rw [masked_next C f pads p lt msg, ← replay_next]
    exact good x hx
  · intro he
    exact wrong ((decode_sum C _ msg).symm.trans (by rw [he, decode_sum]))

/-- The only exposed terminal data are the three blinded evaluations and a
correlated correction. Raw openings and pads are excluded from the wire type. -/
structure Opening (R : Type) where
  hats : Words R
  correction : R
  deriving DecidableEq, Repr

@[expose] def sealOpening (w mask : R) (v pad : Words R) : Opening R :=
  let cross := sealCCrossMask C v.1 v.2.1 pad.1 pad.2.1 pad.2.2
  ⟨plus C v pad, C.ringSub mask (C.mul w cross)⟩

@[expose] def readSeal (w : R) (o : Opening R) : R :=
  C.add (C.mul w (defect C o.hats)) o.correction

theorem seal_exact (w mask : R) (v pad : Words R) :
    readSeal C w (sealOpening C w mask v pad) = C.add (C.mul w (defect C v)) mask := by
  rcases v with ⟨a,b,c⟩
  rcases pad with ⟨u,v,t⟩
  let k := sealCCrossMask C a b u v t
  have h : C.add (C.mul (C.add a u) (C.add b v)) (C.neg (C.add (C.mul a b) t)) = k :=
    (sealC_blinded_product_iff C a b (C.mul a b) u v t).mpr rfl
  have he := congrArg (fun z => C.add z (C.add (C.mul a b) t)) h
  rw [C.add_assoc, C.add_left_neg, C.add_zero] at he
  change C.add (C.mul w (C.add (C.mul (C.add a u) (C.add b v)) (C.neg (C.add c t))))
    (C.add mask (C.neg (C.mul w k))) = C.add (C.mul w (C.add (C.mul a b) (C.neg c))) mask
  rw [he, C.add_assoc k, C.ringNeg_add_distrib, C.add_four_interchange (C.mul a b) (C.neg c) t,
    C.add_right_neg, C.add_zero, C.add_comm k, C.left_distrib, C.add_four_interchange,
    C.add_right_neg, C.add_zero]

@[expose] def atColumns (f : Columns R m) (x : Fin m → R) : Words R :=
  (mle C f.l x, mle C f.r x, mle C f.o x)

theorem residual_final (f : Columns R m) (p : RoundLog R) (len : p.length = m) :
    residual C f p =
      C.mul (mle C f.w (atPoint C p)) (defect C (atColumns C f (atPoint C p))) := by
  induction m generalizing p with
  | zero =>
    rw [List.length_eq_zero_iff.mp len, residual]
    simp only [total, atColumns, defect, mle_eq_cubeSum1, cubeSum1, eqBasis, C.one_mul]
  | succ n ih =>
    cases p with
    | nil => cases len
    | cons z p =>
      have hp : atPoint C (m := n+1) (z :: p) = consFin z.2 (atPoint C p) := by
        rw [atPoint, List.map_cons, tauPoint]
        rfl
      rw [residual, ih _ _ (Nat.succ.inj len), hp]
      simp only [atColumns, bindCols, mle_bindFirst]

/-- Reference oracle. Each invocation is for a single challenge tape, with
fresh pads. Reopening at multiple points with the same pads is unsupported. -/
@[expose] def oracleOpening (f : Columns R m) (pads : Pads R) (xs : List R) : Opening R :=
  let x := tauPoint C (m := m) xs
  sealOpening C (mle C f.w x) (padClaim C pads xs) (atColumns C f x) pads.terminal

theorem opening_exact (c : ProvableCircuit R) (pub wit : Array R) (τ : Fin c.depth → R)
    (pads : Pads R) (p : RoundLog R) (len : p.length = c.depth) :
    readSeal C (eqAt C τ (atPoint C p))
      (oracleOpening C (columns C c pub wit τ) pads (p.map Prod.snd)) =
        maskedSum C (columns C c pub wit τ) pads p := by
  rw [← eqAt_exact, maskedSum, residual_final C _ _ len]
  exact seal_exact C _ _ _ _

/-- A backend checks the opening against the public instance and its own
pre-challenge commitment. The transcript supplies the verifier's draws in order. -/
abbrev Authenticate (R : Type) :=
  (c : ProvableCircuit R) → Array R → (Fin c.depth → R) → List R → Opening R → Bool

structure CircuitProof (R : Type) where
  rounds : RoundLog R
  opening : Opening R
  deriving DecidableEq, Repr

/-- The degree falls by one per draw. The state also records the index into
the pad stream. No previous message or coin is copied into the next state. -/
abbrev ColumnState (R : Type) := Nat × (Σ n, Columns R n)

@[expose] def stepColumns (s : ColumnState R) (_ : Words R) (x : R) : ColumnState R :=
  match s.2 with
  | ⟨0, f⟩ => (s.1 + 1, ⟨0, f⟩)
  | ⟨n+1, f⟩ => (s.1 + 1, ⟨n, bindCols C f x⟩)

@[expose] def emitColumns (pads : Pads R) (s : ColumnState R) : Words R :=
  plus C (nextWords C s.2.2 []) (pads.round s.1)

private theorem emit_fold (f : Columns R m) (pads : Pads R) (p : RoundLog R) (i : Nat) :
    emitColumns C pads (p.foldl (fun s q => stepColumns C s q.1 q.2) (i, ⟨m,f⟩)) =
      plus C (nextWords C f p) (pads.round (i + p.length)) := by
  induction p generalizing m i with
  | nil => rfl
  | cons z p ih =>
    rw [List.foldl_cons, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm i p.length]
    cases m with
    | zero =>
      change emitColumns C pads (p.foldl _ (i+1, ⟨0,f⟩)) = _
      rw [ih]
      cases p <;> rfl
    | succ n =>
      exact ih (bindCols C f z.2) (i+1)

/-- One state update and one output cell per round. This cost counts the
transcript operations separately from evaluating the current gate columns. -/
@[expose] def playColumns (f : Columns R m) (pads : Pads R) (cs : List R) : RoundLog R :=
  playState (fun s _ => emitColumns C pads s) (stepColumns C) (0,⟨m,f⟩) [] cs

theorem playColumns_eq (f : Columns R m) (pads : Pads R) (cs : List R) :
    playColumns C f pads cs = play (sendWords C f pads) cs := by
  let state := fun p : RoundLog R =>
    p.foldl (fun s q => stepColumns C s q.1 q.2) (0, ⟨m,f⟩)
  refine playState_eq (emitColumns C pads) (stepColumns C) state (sendWords C f pads) ?_ ?_ [] cs
  · intro p
    rw [show state p = _ from rfl, emit_fold, Nat.zero_add]
    rfl
  · intro p c
    simp only [state, List.foldl_append]
    rfl

@[expose] def proveCircuitZerocheck (c : ProvableCircuit R) (pub wit : Array R)
    (τ : Fin c.depth → R) (pads : Pads R) (cs : List R) : CircuitProof R :=
  let f := columns C c pub wit τ
  let p := playColumns C f pads cs
  ⟨p, oracleOpening C f pads (p.map Prod.snd)⟩

theorem played_coins (send : RoundLog R → Words R) (cs : List R) :
    (play send cs).map Prod.snd = cs := by
  exact playFrom_coins send [] cs

/-- Public-coin receiver. Challenge entries must be supplied by the receiver
(or a transcript reduction), never chosen by the sender. -/
@[expose] def verifyCircuitZerocheck [DecidableEq R] (c : ProvableCircuit R)
    (pub : Array R) (τ : Fin c.depth → R) (cs : List R) (auth : Authenticate R)
    (π : CircuitProof R) : Bool :=
  let p := π.rounds
  decide (p.map Prod.snd = cs) && decide (p.length = c.depth) && auth c pub τ (p.map Prod.snd) π.opening &&
    decide (replay C C.zero p = readSeal C (eqAt C τ (atPoint C p)) π.opening)

theorem verifyCircuitZerocheck_of_opening [DecidableEq R] (c : ProvableCircuit R)
    (pub wit : Array R) (τ : Fin c.depth → R) (pads : Pads R) (cs : List R)
    (auth : Authenticate R) (valid : c.evalClear C pub wit = true) (len : cs.length = c.depth)
    (opens : auth c pub τ cs (oracleOpening C (columns C c pub wit τ) pads cs) = true) :
    verifyCircuitZerocheck C c pub τ cs auth (proveCircuitZerocheck C c pub wit τ pads cs) = true := by
  let f := columns C c pub wit τ
  obtain ⟨size, ok⟩ := replay_honest C f pads C.zero [] cs ((Nat.zero_add _).trans len)
    (by rw [maskedSum, residual, total_zero C c pub wit τ valid, C.zero_add]; rfl)
  simp only [verifyCircuitZerocheck, proveCircuitZerocheck, playColumns_eq, Bool.and_eq_true]
  refine ⟨⟨⟨decide_eq_true (played_coins _ _), decide_eq_true size⟩, ?_⟩, decide_eq_true (ok.trans ?_)⟩
  · rw [played_coins]
    exact opens
  exact (opening_exact C c pub wit τ pads _ size).symm

theorem verifyCircuitZerocheck_complete [DecidableEq R] (c : ProvableCircuit R)
    (pub wit : Array R) (τ : Fin c.depth → R) (pads : Pads R) (cs : List R)
    (auth : Authenticate R) (valid : c.evalClear C pub wit = true) (len : cs.length = c.depth)
    (opens : ∀ xs, xs.length = c.depth →
      auth c pub τ xs (oracleOpening C (columns C c pub wit τ) pads xs) = true) :
    verifyCircuitZerocheck C c pub τ cs auth (proveCircuitZerocheck C c pub wit τ pads cs) = true :=
  verifyCircuitZerocheck_of_opening C c pub wit τ pads cs auth valid len (opens cs len)

private theorem verified_live [DecidableEq R] (c : ProvableCircuit R) (pub wit : Array R)
    (τ : Fin c.depth → R) (pads : Pads R) (auth : Authenticate R)
    (bound : ∀ xs o, auth c pub τ xs o = true →
      o = oracleOpening C (columns C c pub wit τ) pads xs)
    (cs : List R) (π : CircuitProof R) (ok : verifyCircuitZerocheck C c pub τ cs auth π = true) :
    replay C C.zero π.rounds = maskedSum C (columns C c pub wit τ) pads π.rounds := by
  simp only [verifyCircuitZerocheck, Bool.and_eq_true, decide_eq_true_eq] at ok
  rw [ok.2, bound _ _ ok.1.2, opening_exact C c pub wit τ pads _ ok.1.1.2]

private theorem sumConst (k n : Nat) : sumBadCard (fun _ => k) n = k * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumBadCard, ih, Nat.mul_succ]

/-- A separated false table. The sender can choose both the next message
and the final proposed opening using everything it has seen so far. -/
theorem separated_bound [DecidableEq R] (dom : Cancel C) (c : ProvableCircuit R)
    (pub wit : Array R) (τ : Fin c.depth → R) (pads : Pads R) (auth : Authenticate R)
    (bound : ∀ xs o, auth c pub τ xs o = true →
      o = oracleOpening C (columns C c pub wit τ) pads xs)
    (sep : total C (columns C c pub wit τ) ≠ C.zero)
    (send : RoundLog R → Words R) (finish : RoundLog R → Opening R)
    (coins : List R) (nd : coins.Nodup) :
    ((coinDraws coins c.depth).filter (fun cs =>
      let p := play send cs
      verifyCircuitZerocheck C c pub τ cs auth ⟨p, finish p⟩)).length * coins.length ≤
      3 * c.depth * (coinDraws coins c.depth).length := by
  let f := columns C c pub wit τ
  let live := fun p => replay C C.zero p = maskedSum C f pads p
  have checks : (fun cs => let p := play send cs
                           verifyCircuitZerocheck C c pub τ cs auth ⟨p, finish p⟩) =
      (fun cs => let p := play send cs
                 verifyCircuitZerocheck C c pub τ (p.map Prod.snd) auth ⟨p, finish p⟩) := by
    funext cs
    dsimp only
    rw [played_coins]
  rw [checks, ← sumConst 3 c.depth]
  refine adaptive_tape_bound c.depth (fun _ => 3) live send coins
    (fun p => verifyCircuitZerocheck C c pub τ (p.map Prod.snd) auth ⟨p, finish p⟩)
    (fun p _ => verified_live C c pub wit τ pads auth bound (p.map Prod.snd) ⟨p, finish p⟩)
    ?_ c.depth [] (Nat.zero_add _) ?_
  · intro p lt dead test good
    apply badRound_le C dom f pads C.zero p lt (send p) dead _ (nd.filter _)
    exact fun x h => Decidable.of_not_not (good x (List.mem_filter.mp h).2)
  · intro eq
    unfold live maskedSum at eq
    rw [residual] at eq
    change C.zero = C.add (total C f) C.zero at eq
    exact sep ((C.add_zero _).symm.trans eq.symm)

/-- Whole-tape soundness for every fixed assignment, including a bad
extension of a satisfiable program. The first m independent draws pay one
root each for separation. Each of the next m draws pays at most three.
Both the sender and the last opening can depend on the entire τ tape. -/
theorem verifyCircuitZerocheck_rbr_sound [DecidableEq R] (dom : Cancel C)
    (c : ProvableCircuit R) (pub wit : Array R) (bad : c.evalClear C pub wit = false)
    (pads : Pads R) (auth : Authenticate R)
    (bound : ∀ τ xs o, auth c pub τ xs o = true →
      o = oracleOpening C (columns C c pub wit τ) pads xs)
    (send : List R → RoundLog R → Words R) (finish : List R → RoundLog R → Opening R)
    (coins : List R) (nd : coins.Nodup) :
    let tapes := coinDraws coins c.depth
    (tapes.flatMap (fun ts => tapes.filter (fun cs =>
      let p := play (send ts) cs
      verifyCircuitZerocheck C c pub (tauPoint C ts) cs auth ⟨p, finish ts p⟩))).length *
        coins.length ≤ (c.depth + 3 * c.depth) * (tapes.length * tapes.length) := by
  let f := defect C ∘ triples C c pub wit
  intro tapes
  apply conditional_count_bound coins c.depth (fun ts => decide (mle C f (tauPoint C ts) = C.zero))
    (fun ts cs => let p := play (send ts) cs
                  verifyCircuitZerocheck C c pub (tauPoint C ts) cs auth ⟨p, finish ts p⟩)
  · apply Decidable.of_not_not
    intro fail
    have all : ∀ y, f y = C.zero := fun y => Decidable.of_not_not fun ne =>
      fail (tau_separation_bound C dom f ⟨y, ne⟩ coins nd)
    exact Bool.false_ne_true (bad.symm.trans ((evalClear_iff C c pub wit).mpr all))
  · intro ts _ sep
    exact separated_bound C dom c pub wit (tauPoint C ts) pads auth (bound _)
      (by rw [total_eq_mle]; exact of_decide_eq_false sep) (send ts) (finish ts) coins nd

/-- A pointwise version locates the actual round where a wrong claim
recovered. The message on that prefix is fixed when counting roots. -/
theorem acceptance_collision [DecidableEq R] (c : ProvableCircuit R) (pub wit : Array R)
    (τ : Fin c.depth → R) (pads : Pads R) (auth : Authenticate R)
    (bound : ∀ xs o, auth c pub τ xs o = true →
      o = oracleOpening C (columns C c pub wit τ) pads xs)
    (cs : List R) (π : CircuitProof R) (ok : verifyCircuitZerocheck C c pub τ cs auth π = true) :
    let f := columns C c pub wit τ
    total C f = C.zero ∨
      ∃ p msg x suffix, π.rounds = p ++ (msg,x) :: suffix ∧ p.length < c.depth ∧
        replay C C.zero p ≠ maskedSum C f pads p ∧
        replay C C.zero (p ++ [(msg,x)]) = maskedSum C f pads (p ++ [(msg,x)]) := by
  intro f
  have live := verified_live C c pub wit τ pads auth bound cs π ok
  simp only [verifyCircuitZerocheck, Bool.and_eq_true, decide_eq_true_eq] at ok
  let valid := fun p => replay C C.zero p = maskedSum C f pads p
  cases init : decide (total C f = C.zero) with
  | true => exact Or.inl (of_decide_eq_true init)
  | false =>
    right
    have recover (p rest : RoundLog R) (split : π.rounds = p ++ rest) (dead : ¬ valid p) :
        ∃ q msg x suffix, π.rounds = q ++ (msg,x) :: suffix ∧ q.length < c.depth ∧
          ¬ valid q ∧ valid (q ++ [(msg,x)]) := by
      induction rest generalizing p with
      | nil =>
        rw [List.append_nil] at split
        exact False.elim (dead (split ▸ live))
      | cons z rest ih =>
        cases e : decide (valid (p ++ [z])) with
        | false =>
          apply ih (p ++ [z]) _ (of_decide_eq_false e)
          rw [List.append_assoc]
          exact split
        | true =>
          have len := ok.1.1.2
          rw [split, List.length_append, List.length_cons] at len
          exact ⟨p,z.1,z.2,rest,split, len ▸ Nat.lt_add_of_pos_right (Nat.zero_lt_succ _),
            dead, of_decide_eq_true e⟩
    apply recover [] π.rounds rfl
    unfold valid maskedSum
    rw [residual]
    change ¬ C.zero = C.add (total C f) C.zero
    rw [C.add_zero]
    exact fun h => of_decide_eq_false init h.symm

/-! ## Open accumulation

Use the same two-stage bad-cardinality schedule as the whole-tape bound.
The second phase coordinate retains the verified running claim. The first
coordinate is the independent fold challenge supplied by the caller.
-/

@[expose] def circuitCharge (n : Nat) :=
  sumBadCard (cospanBadCard n (fun _ => 1) (fun _ => 3)) (n+n)

theorem circuitCharge_exact (n : Nat) : circuitCharge n = n + 3*n := by
  rw [circuitCharge, cospan_badCard_sum_add, sumConst, sumConst, Nat.one_mul]

/-- Custody data and transcript encoding are common to all circuit steps.
The encoder receives the entire public statement, challenges and proof. -/
structure FoldContext (R : Type) where
  holder : Aurora.Core.Syntax.CommitHolder
  delta : R
  digest : (c : ProvableCircuit R) → Array R → (Fin c.depth → R) → CircuitProof R → List UInt64
  ram : List RamSlotVal := []
  root : List UInt64 := []

@[expose] def circuitPayload [DecidableEq R] (c : ProvableCircuit R) (pub : Array R)
    (τ : Fin c.depth → R) (π : CircuitProof R) (ctx : FoldContext R)
    (acc : FoldAcc R) : FoldStepPayload R :=
  let start := acc.deferredWordClaims.foldl (fun n kv => max n (kv.1+1)) 0
  let h := π.opening.hats
  let s := replay C C.zero π.rounds
  { cwyzChallenge := (ctx.delta, s)
    ramDelta := ctx.ram
    rbrStepNum := circuitCharge c.depth
    stepDigestWords := ctx.digest c pub τ π
    blindedClaims := [(start,h.1),(start+1,h.2.1),(start+2,h.2.2),(start+3,π.opening.correction)]
    hilbertSquare := if C.add C.one C.one = C.zero then some (s,C.mul s s) else none
    daStage0Root := ctx.root
    newQueries := 3*c.depth + 3 }

@[expose] def circuitStepToFoldAcc [DecidableEq R] (c : ProvableCircuit R)
    (pub : Array R) (τ : Fin c.depth → R) (cs : List R) (auth : Authenticate R)
    (π : CircuitProof R) (ctx : FoldContext R) (acc : FoldAcc R) : Option (FoldAcc R) :=
  if verifyCircuitZerocheck C c pub τ cs auth π then
    foldAccStep C ctx.holder acc (circuitPayload C c pub τ π ctx acc)
  else none

theorem circuitStepToFoldAcc_exact [DecidableEq R] (c : ProvableCircuit R)
    (pub : Array R) (τ : Fin c.depth → R) (cs : List R) (auth : Authenticate R)
    (π : CircuitProof R) (ctx : FoldContext R) (acc out : FoldAcc R)
    (ok : circuitStepToFoldAcc C c pub τ cs auth π ctx acc = some out) :
    let step := circuitPayload C c pub τ π ctx acc
    verifyCircuitZerocheck C c pub τ cs auth π = true ∧
    StrictlySortedRamSlots out.ramBoundary = true ∧
    out.hilbertSquareClaim =
      combineHilbertSquare C ctx.delta acc.hilbertSquareClaim step.hilbertSquare ∧
    step.rbrStepNum = c.depth + 3*c.depth := by
  intro step
  unfold circuitStepToFoldAcc at ok
  cases h : verifyCircuitZerocheck C c pub τ cs auth π with
  | false => rw [h] at ok; cases ok
  | true =>
    rw [h] at ok
    exact ⟨rfl, foldAccStep_preserves_strictSort C ctx.holder acc out step ok,
      foldAccStep_hilbert_exact C ctx.holder acc out step ok, circuitCharge_exact _⟩

/-- The square compression uses Frobenius. Odd-characteristic circuits
still contribute their masked opening and running claim, while leaving
any existing Hilbert-90 square untouched. -/
theorem circuitStep_preserves_square [DecidableEq R] (c : ProvableCircuit R)
    (pub : Array R) (τ : Fin c.depth → R) (cs : List R) (auth : Authenticate R)
    (π : CircuitProof R) (ctx : FoldContext R) (acc out : FoldAcc R)
    (prior : ∀ x y, acc.hilbertSquareClaim = some (x,y) → y = C.mul x x)
    (ok : circuitStepToFoldAcc C c pub τ cs auth π ctx acc = some out) :
    ∀ x y, out.hilbertSquareClaim = some (x,y) → y = C.mul x x := by
  let step := circuitPayload C c pub τ π ctx acc
  have exactStep := circuitStepToFoldAcc_exact C c pub τ cs auth π ctx acc out ok
  by_cases h : C.add C.one C.one = C.zero
  · have char2 (z : R) : C.add z z = C.zero := by
      calc
        _ = C.mul z (C.add C.one C.one) := by rw [C.left_distrib, C.mul_one]
        _ = _ := by rw [h, C.mul_zero]
    have square (x y : R) (e : step.hilbertSquare = some (x,y)) : y = C.mul x x := by
      simp only [step, circuitPayload, h, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at e
      rw [← e.1, ← e.2]
    rw [circuitStepToFoldAcc, exactStep.1] at ok
    exact foldAccStep_hilbert90_square_preserved C char2 ctx.holder acc out step prior square ok
  · have no : step.hilbertSquare = none := by simp only [step, circuitPayload, h, ↓reduceIte]
    have e : out.hilbertSquareClaim =
        combineHilbertSquare C ctx.delta acc.hilbertSquareClaim step.hilbertSquare := exactStep.2.2.1
    rw [no, combineHilbertSquare_none] at e
    rw [e]
    exact prior

/-- The product-only witness suffices at the actual masked zerocheck boundary.
Both the commitment vector and the challenge dimension use the compact circuit. -/
theorem optic_zerocheck_complete [DecidableEq R] (inputs : List R)
    (ops : List (Aurora.Core.Syntax.VOp R))
    (ok : (Aurora.Core.Syntax.evalVProg C inputs ops).2 = true) :
    let c := compileVProgOptic C inputs.length ops
    let w := opticWires C inputs ops
    w.size = numAuxWitnessWires c ∧
    ∀ (τ : Fin c.depth → R) (pads : Pads R) (cs : List R) (auth : Authenticate R),
    cs.length = c.depth →
    (∀ xs, xs.length = c.depth →
      auth c inputs.toArray τ xs (oracleOpening C (columns C c inputs.toArray w τ) pads xs) = true) →
    verifyCircuitZerocheck C c inputs.toArray τ cs auth
      (proveCircuitZerocheck C c inputs.toArray w τ pads cs) = true := by
  intro c w
  refine ⟨(opticWires_size C inputs ops).trans
    (compileVProgOptic_numAuxWitnessWires C inputs.length ops).symm, ?_⟩
  intro τ pads cs auth len opens
  exact verifyCircuitZerocheck_complete C c _ w τ pads cs auth
    ((opticWires_complete C inputs.length ops inputs).mpr ok) len opens

/-- Compiling a successful receiver and using its existing execution tape
is sufficient to produce the full masked transcript. -/
theorem compiled_zerocheck_complete [DecidableEq R] (inputs : List R)
    (ops : List (Aurora.Core.Syntax.VOp R))
    (ok : (Aurora.Core.Syntax.evalVProg C inputs ops).2 = true) :
    let c := compileVProgToCircuit C inputs.length ops
    let w := circuitWires C inputs ops
    ∀ (τ : Fin c.depth → R) (pads : Pads R) (cs : List R) (auth : Authenticate R),
    cs.length = c.depth →
    (∀ xs, xs.length = c.depth →
      auth c inputs.toArray τ xs (oracleOpening C (columns C c inputs.toArray w τ) pads xs) = true) →
    verifyCircuitZerocheck C c inputs.toArray τ cs auth
      (proveCircuitZerocheck C c inputs.toArray w τ pads cs) = true := by
  intro c w τ pads cs auth len opens
  exact verifyCircuitZerocheck_complete C c _ w τ pads cs auth
    ((circuitWires_complete C inputs.length ops inputs).mpr ok) len opens

/-! ## Privacy of the algebraic transcript

For any two satisfying assignments and fixed public coins, translate the
pad bank coordinate by coordinate. This bijection preserves the *entire*
wire proof including the correlated correction. For independent uniform
pads on a finite ring it pairs equally likely views. Commitment metadata
and the private state of a concrete opening backend are outside this view.
-/

@[expose] def moveWord (a b p : R) := C.add (C.neg b) (C.add a p)

private theorem move_exact (a b p : R) :
    C.add b (moveWord C a b p) = C.add a p := by
  rw [moveWord, ← C.add_assoc, C.add_right_neg, C.zero_add]

private theorem move_back (a b p : R) : moveWord C b a (moveWord C a b p) = p := by
  rw [moveWord, move_exact, ← C.add_assoc, C.add_left_neg, C.zero_add]

@[expose] def move (a b p : Words R) : Words R :=
  (moveWord C a.1 b.1 p.1, moveWord C a.2.1 b.2.1 p.2.1, moveWord C a.2.2 b.2.2 p.2.2)

private theorem plus_move (a b p : Words R) : plus C b (move C a b p) = plus C a p := by
  simp only [plus, move, move_exact]

private theorem move_inverse (a b p : Words R) : move C b a (move C a b p) = p := by
  simp only [move, move_back]

@[expose] def history (xs : List R) : RoundLog R :=
  xs.map fun x => ((C.zero,C.zero,C.zero), x)

private theorem erase_words (f : Columns R m) (p : RoundLog R) :
    nextWords C f (history C (p.map Prod.snd)) = nextWords C f p := by
  induction m generalizing p with
  | zero => rw [nextWords, nextWords]
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons z p =>
      simp only [history, List.map_cons, nextWords]
      exact ih _ _

@[expose] def translatePads (f g : Columns R m) (cs : List R) (p : Pads R) : Pads R :=
  let step := fun a i => nextWords C a (history C (cs.take i))
  let last := fun a => atColumns C a (tauPoint C cs)
  ⟨fun i => move C (step f i) (step g i) (p.round i),
    move C (last f) (last g) p.terminal⟩

theorem translatePads_inverse (f g : Columns R m) (cs : List R) (p : Pads R) :
    translatePads C g f cs (translatePads C f g cs p) = p := by
  simp only [translatePads, move_inverse]

private theorem move_play (f g : Columns R m) (pads : Pads R) (cs : List R) :
    play (sendWords C g (translatePads C f g cs pads)) cs = play (sendWords C f pads) cs := by
  have aux (p : RoundLog R) (rest : List R) (e : cs = p.map Prod.snd ++ rest) :
      playFrom (sendWords C g (translatePads C f g cs pads)) p rest =
        playFrom (sendWords C f pads) p rest := by
    induction rest generalizing p with
    | nil => rfl
    | cons x xs ih =>
      have hp : cs.take p.length = p.map Prod.snd := by
        rw [e]
        exact List.take_left' (by rw [List.length_map])
      have hh : sendWords C g (translatePads C f g cs pads) p = sendWords C f pads p := by
        simp only [sendWords, translatePads, hp, erase_words, plus_move]
      rw [playFrom_cons, playFrom_cons]
      rw [hh]
      exact ih _ (by rw [List.map_append, List.append_assoc]; exact e)
  exact aux [] cs rfl

theorem readSeal_injective (w : R) (a b : Opening R) (eq : a.hats = b.hats)
    (read : readSeal C w a = readSeal C w b) : a = b := by
  rcases a with ⟨u,s⟩
  rcases b with ⟨v,t⟩
  change u = v at eq
  subst v
  have he := congrArg (C.add (C.neg (C.mul w (defect C u)))) read
  dsimp only [readSeal] at he
  rw [← C.add_assoc, ← C.add_assoc, C.add_left_neg, C.zero_add, C.zero_add] at he
  rw [he]

theorem proveCircuitZerocheck_same_view [DecidableEq R] (c : ProvableCircuit R)
    (pub a b : Array R) (τ : Fin c.depth → R) (cs : List R) (pads : Pads R)
    (ha : c.evalClear C pub a = true) (hb : c.evalClear C pub b = true)
    (len : cs.length = c.depth) :
    let f := columns C c pub a τ
    let g := columns C c pub b τ
    proveCircuitZerocheck C c pub b τ (translatePads C f g cs pads) cs =
      proveCircuitZerocheck C c pub a τ pads cs := by
  intro f g
  let q := translatePads C f g cs pads
  let p := play (sendWords C f pads) cs
  have check (w : Array R) (h : c.evalClear C pub w = true) (u : Pads R) :
      let v := columns C c pub w τ
      let tr := play (sendWords C v u) cs
      readSeal C (eqAt C τ (atPoint C tr)) (oracleOpening C v u cs) = replay C C.zero tr := by
    intro v tr
    obtain ⟨sz, eq⟩ := replay_honest C v u C.zero [] cs ((Nat.zero_add _).trans len)
      (by rw [maskedSum, residual, total_zero C c pub w τ h, C.zero_add]; rfl)
    have read := opening_exact C c pub w τ u tr sz
    unfold tr at read
    rw [played_coins] at read
    exact read.trans eq.symm
  have he : play (sendWords C g q) cs = p := move_play C f g pads cs
  have read := check b hb q
  change readSeal C (eqAt C τ (atPoint C (play (sendWords C g q) cs)))
    (oracleOpening C g q cs) = replay C C.zero (play (sendWords C g q) cs) at read
  rw [he] at read
  simp only [proveCircuitZerocheck, playColumns_eq, played_coins]
  change CircuitProof.mk (play (sendWords C g q) cs) _ = _
  rw [he]
  exact congrArg (CircuitProof.mk p) (readSeal_injective C (eqAt C τ (atPoint C p)) _ _
    (plus_move C _ _ _) (read.trans (check a ha pads).symm))

/-! ## Authenticated side channel

A transparent interface for a verifier with one authenticated response.
The ticket must arrive independently of the proof. Matching the instance
and both tapes prevents substitution between public requests.
-/

@[expose] def matchOpening [DecidableEq R] (c : ProvableCircuit R) (pub : Array R)
    (τ : Fin c.depth → R) (cs : List R) (o : Opening R) : Authenticate R :=
  fun d input point xs result =>
    decide (d = c ∧ input = pub ∧ List.ofFn point = List.ofFn τ ∧ xs = cs ∧ result = o)

theorem matchOpening_bound [DecidableEq R] (c : ProvableCircuit R) (pub wit : Array R)
    (τ : Fin c.depth → R) (cs : List R) (pads : Pads R) :
    let approved := oracleOpening C (columns C c pub wit τ) pads cs
    ∀ point xs o, matchOpening c pub τ cs approved c pub point xs o = true →
      o = oracleOpening C (columns C c pub wit point) pads xs := by
  intro approved point xs o h
  obtain ⟨_, _, he, rfl, rfl⟩ := of_decide_eq_true h
  have ep : point = τ := by
    funext i
    have h := congrArg (fun l : List R => l[i.val]?) he
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at h
    exact h
  rw [ep]

theorem honest_ticket_complete [DecidableEq R] (c : ProvableCircuit R)
    (pub wit : Array R) (τ : Fin c.depth → R) (cs : List R) (pads : Pads R)
    (ok : c.evalClear C pub wit = true) (size : cs.length = c.depth) :
    let approved := oracleOpening C (columns C c pub wit τ) pads cs
    verifyCircuitZerocheck C c pub τ cs (matchOpening c pub τ cs approved)
      (proveCircuitZerocheck C c pub wit τ pads cs) = true :=
  verifyCircuitZerocheck_of_opening C c pub wit τ pads cs _ ok size
    (decide_eq_true ⟨rfl,rfl,rfl,rfl,rfl⟩)

/-- Four rows, two non-Boolean challenges, and an actual masked opening
carried all the way to a budgeted accumulator. Altering the tape or the
opening fails, even for an otherwise valid program. -/
theorem circuit_fold_witness :
    let c := compileVProgToCircuit intRingModel 1
      [.loadInput 0, .mulWires 0 0, .subWires 1 0, .assertZero 2]
    let pub := #[1]
    let wit := #[1,1,0]
    let τ := fun i : Fin c.depth => (i.val : Int) + 3
    let cs : List Int := [2,5]
    let pads : Pads Int := ⟨fun i => (7+i,11,13),(17,19,23)⟩
    let π := proveCircuitZerocheck intRingModel c pub wit τ pads cs
    let approved := oracleOpening intRingModel (columns intRingModel c pub wit τ) pads cs
    let auth := matchOpening c pub τ cs approved
    let ctx : FoldContext Int :=
      { holder := .blindedTwoParty, delta := 7, digest := fun _ _ _ t => [t.rounds.length.toUInt64] }
    let acc : FoldAcc Int := ⟨[],0,[],some (2,4),[],0,[],0,4⟩
    let step := fun xs proof => circuitStepToFoldAcc intRingModel c pub τ xs auth proof ctx acc
    c.evalClear intRingModel pub wit = true ∧ c.evalClear intRingModel pub #[1,2,1] = false ∧
    (step cs π).map (fun a => (a.phaseCount,a.rbrNum,a.deferredWordClaims.length,
      a.veiledQueriesUsed,a.hilbertSquareClaim)) = some (1,8,4,9,some (2,4)) ∧
    (step [5,2] π).isNone = true ∧
    (step cs {π with opening := {π.opening with correction := π.opening.correction + 1}}).isNone = true := by
  exact ⟨by decide, by decide, rfl, by decide, by decide⟩

theorem binary_fold_witness :
    let c := compileVProgToCircuit gf2RingModel 0 [.loadConst false,.assertZero 0]
    let τ := fun _ : Fin c.depth => true
    let pads : Pads Bool := ⟨fun _ => (true,false,true),(false,true,true)⟩
    let π := proveCircuitZerocheck gf2RingModel c #[] #[false] τ pads [false]
    let auth := matchOpening c #[] τ [false] π.opening
    let ctx : FoldContext Bool :=
      { holder := .localProver, delta := true, digest := fun _ _ _ _ => [1] }
    let acc : FoldAcc Bool := ⟨[],0,[],some (false,false),[],0,[],0,4⟩
    (circuitStepToFoldAcc gf2RingModel c #[] τ [false] auth π ctx acc).bind
      FoldAcc.hilbertSquareClaim = some (true,true) := by
  decide

/-! ## Accounting for a rejected program at the fold boundary -/

private theorem accepted_subset {α : Type} (tapes : List α)
    (a b : α → α → Bool) (h : ∀ s t, a s t = true → b s t = true) :
    (tapes.flatMap (fun s => tapes.filter (a s))).length ≤
    (tapes.flatMap (fun s => tapes.filter (b s))).length := by
  have aux (xs : List α) :
      (xs.flatMap (fun s => tapes.filter (a s))).length ≤
      (xs.flatMap (fun s => tapes.filter (b s))).length := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append,
        ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      exact Nat.add_le_add (List.countP_mono_left (fun y _ => h x y)) ih
  exact aux tapes

/-- The charge booked by the accumulator bounds actual *successful folds*
of rejected verifier programs. No choice of private wires can improve the
bound, provided the wires and masks are fixed before the draws. -/
theorem rejected_program_fold_bound [DecidableEq R] (dom : Cancel C) (inputs : List R)
    (ops : List (Aurora.Core.Syntax.VOp R)) (reject : (Aurora.Core.Syntax.evalVProg C inputs ops).2 = false)
    (wit : Array R) (pads : Pads R) (auth : Authenticate R)
    (ctx : FoldContext R) (acc : FoldAcc R)
    (send : List R → RoundLog R → Words R) (finish : List R → RoundLog R → Opening R)
    (coins : List R) (nd : coins.Nodup) :
    let c := compileVProgToCircuit C inputs.length ops
    let tapes := coinDraws coins c.depth
    (∀ τ xs o, auth c inputs.toArray τ xs o = true →
      o = oracleOpening C (columns C c inputs.toArray wit τ) pads xs) →
    (tapes.flatMap (fun ts => tapes.filter (fun cs =>
      let p := play (send ts) cs
      (circuitStepToFoldAcc C c inputs.toArray (tauPoint C ts) cs auth
        ⟨p, finish ts p⟩ ctx acc).isSome))).length * coins.length ≤
      circuitCharge c.depth * (tapes.length * tapes.length) := by
  intro c tapes bound
  have bad : c.evalClear C inputs.toArray wit = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    exact Bool.false_ne_true (reject.symm.trans
      ((compileVProgToCircuit_iff_evalVProg C inputs.length ops inputs).mp ⟨wit,ok⟩))
  rw [circuitCharge_exact]
  refine Nat.le_trans (Nat.mul_le_mul_right _ ?_)
    (verifyCircuitZerocheck_rbr_sound C dom c _ wit bad pads auth bound send finish coins nd)
  apply accepted_subset
  intro ts cs
  dsimp only [circuitStepToFoldAcc]
  split
  · exact fun _ => by assumption
  · intro h
    cases h

/-- Link the per-step proof to the field actually updated in every
custody mode, including the phase that retained the masked claim. -/
theorem circuitStep_accounted [DecidableEq R] (c : ProvableCircuit R)
    (pub : Array R) (τ : Fin c.depth → R) (cs : List R) (auth : Authenticate R)
    (π : CircuitProof R) (ctx : FoldContext R) (acc out : FoldAcc R)
    (ok : circuitStepToFoldAcc C c pub τ cs auth π ctx acc = some out) :
    out.rbrNum = acc.rbrNum + circuitCharge c.depth ∧
    out.cwyzPhases = (ctx.delta, replay C C.zero π.rounds) :: acc.cwyzPhases := by
  have verified := (circuitStepToFoldAcc_exact C c pub τ cs auth π ctx acc out ok).1
  rw [circuitStepToFoldAcc, verified] at ok
  let step := circuitPayload C c pub τ π ctx acc
  change foldAccStep C ctx.holder acc step = some out at ok
  unfold foldAccStep at ok
  split at ok
  · split at ok
    · cases ok
    · dsimp only at ok
      split at ok
      · cases ok; exact ⟨rfl,rfl⟩
      · split at ok <;> cases ok <;> exact ⟨rfl,rfl⟩
      · split at ok <;> cases ok <;> exact ⟨rfl,rfl⟩
  · cases ok


/-! ## Open hypergraphs as affine circuits

Index products once, in CSR order. Run Kahn's checked schedule on symbolic
wires, then emit one equation per product and per claimed output. The
acceptance theorem below compares against the ordinary numeric graph solver,
including schedule failure and malformed inputs. -/

open Aurora.Exec.OpenHypergraph

namespace Csr


/-- The assignment array retains persistent maps. Only assembly reads the
returned wire function, so linear intermediates never become lists. -/
@[expose] def solveAffine (g : DiffGraph R) (inputs : List (SparseAffine R))
    (start : Nat) (order : List Nat) :=
  (solveHg ({offset := C.zero} : SparseAffine.Accumulator R) (accumulateGate C) g.w.size g.s.table.toList
    (inputs.map (SparseAffine.Accumulator.ofRow C)) (numbered start (hgEdges g)) order).map
      (fun v => SparseAffine.Accumulator.emit C ∘ v)

@[expose] def symbolic (g : DiffGraph R) (order : List Nat) :=
  solveAffine C g ((List.range g.s.table.size).map (leaf C)) 0 order

@[expose] def assemble (g : DiffGraph R) (v : Nat → SparseAffine R) (y : Array R) :
    ProvableCircuit R :=
  ⟨(numbered 0 (hgEdges g)).flatMap (productRows C v) ++
    List.zipWith (pin C) (g.t.table.toList.map v) y.toList, g.s.table.size⟩

theorem assemble_iff [DecidableEq R] (g : DiffGraph R) (v : Nat → SparseAffine R)
    (x y w : Array R) (len : g.t.table.size = y.size) :
    (assemble C g v y).evalClear C x w = true ↔
      (∀ e ∈ numbered 0 (hgEdges g), cutGate C w e.1 (e.2.1.map (read C x w ∘ v)) =
        gate C e.1.1 (e.2.1.map (read C x w ∘ v))) ∧
      g.t.table.toList.map (read C x w ∘ v) = y.toList := by
  rw [ProvableCircuit.evalClear_iff_rows]
  simp only [assemble, List.forall_mem_append, List.forall_mem_flatMap,
    productRows_iff, pins_iff C v x w _ _ (show g.t.table.toList.length = y.toList.length by
      simpa using len)]

theorem assemble_slots (g : DiffGraph R) (order : List Nat) (ok : graphOrder g = some order)
    (v : Nat → SparseAffine R) (y : Array R) :
    ((assemble C g v y).rows.flatMap (fun r => r.out.wires)).map Prod.fst =
      List.range (g.x.toList.countP isProduct) := by
  rw [assemble, List.flatMap_append, pins_slots, List.append_nil, slots, hgEdges_ops g order ok,
    List.range_eq_range']

private theorem original (es : List (HgEdge R)) :
    es.map (fun e => (e, e.2)) =
      (numbered 0 es).map (fun e => (forget e, e.2)) := by
  exact (congrArg (List.map (fun e : HgEdge R => (e, e.2))) (numbered_forget 0 es)).symm.trans
    (List.map_map ..)

theorem symbolic_sound (g : DiffGraph R) (order : List Nat) (x w : Array R)
    (v : Nat → SparseAffine R) (hs : symbolic C g order = some v)
    (ho : graphOrder g = some order) (hx : x.size = g.s.table.size)
    (rows : ∀ e ∈ numbered 0 (hgEdges g), cutGate C w e.1 (e.2.1.map (read C x w ∘ v)) =
        gate C e.1.1 (e.2.1.map (read C x w ∘ v))) :
    evalWires C g x = some (read C x w ∘ v) := by
  unfold symbolic solveAffine at hs
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hs
  have out := solveHg_map ha (observe C x w) (fun e : HgEdge R => gate C e.1)
    ((hgEdges g).map (fun e => (e, e.2))) (by
      rw [original, List.map_map]
      apply List.map_congr_left
      intro e he
      rw [accumulateGate_eval, List.map_map]
      exact congrArg (fun ys => (e.2,ys)) (rows e he))
  rw [observe_inputs, ← hx, read_leaf] at out
  rw [evalWires, solveGraph, ho]
  exact out

theorem symbolic_complete (g : DiffGraph R) (x : Array R) (u : Nat → R)
    (hu : evalWires C g x = some u) :
    ∃ order v w, graphOrder g = some order ∧ symbolic C g order = some v ∧
      x.size = g.s.table.size ∧ read C x w ∘ v = u ∧
      ∀ e ∈ numbered 0 (hgEdges g), cutGate C w e.1 (e.2.1.map u) =
        gate C e.1.1 (e.2.1.map u) := by
  have hx : x.size = g.s.table.size := by
    simpa using congrArg List.length (solveGraph_sound C g x _ u hu).1.symm
  obtain ⟨order, ho, run⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨v, hv⟩ := solveHg_shape run ({offset := C.zero} : SparseAffine.Accumulator R) (accumulateGate C)
    (((List.range g.s.table.size).map (leaf C)).map (SparseAffine.Accumulator.ofRow C)) (numbered 0 (hgEdges g)) (by simp [hx])
    (by rw [original]; simp only [List.map_map, Function.comp_def, gate_length,
        accumulateGate_length, forget])
    (by intros; rw [accumulateGate_length, accumulateGate_length])
  let w := (productValues C u (hgEdges g)).toArray
  have good (e) (he : e ∈ numbered 0 (hgEdges g)) :
      cutGate C w e.1 (e.2.1.map u) = gate C e.1.1 (e.2.1.map u) :=
    cut_honest C u (hgEdges g) [] e he
  refine ⟨order, SparseAffine.Accumulator.emit C ∘ v, w, ho, ?_, hx, ?_, good⟩
  · rw [symbolic, solveAffine, hv]; rfl
  have eval := solveHg_map hv (observe C x w) (cutGate C w) (numbered 0 (hgEdges g)) (by
    simp only [accumulateGate_eval, List.map_map])
  rw [observe_inputs, ← hx, read_leaf] at eval
  have cut := solveHg_map run id (cutGate C w) (numbered 0 (hgEdges g)) (by
    rw [original, List.map_map]
    apply List.map_congr_left
    intro e he
    simp only [Function.comp_apply, Function.id_comp, List.map_id, good e he, forget])
  rw [List.map_id] at cut
  exact Option.some.inj (eval.symm.trans cut)

end Csr

open Csr

/-- Fix a public output claim, leaving the public inputs as variables. -/
@[expose] def compileCsrHypergraphToCircuit (g : DiffGraph R) (y : Array R) :
    Option (ProvableCircuit R) :=
  if g.t.table.size = y.size then
    ((graphOrder g).bind (symbolic C g)).map (fun v => assemble C g v y)
  else none

theorem compileCsrHypergraphToCircuit_iff_evalHg [DecidableEq R] (g : DiffGraph R)
    (x y : Array R) :
    (∃ c, compileCsrHypergraphToCircuit C g y = some c ∧ x.size = c.numInputs ∧
      ∃ w, c.evalClear C x w = true) ↔ evalHg C g x = some y := by
  constructor
  · rintro ⟨c, hc, hx, w, hw⟩
    unfold compileCsrHypergraphToCircuit at hc
    split at hc
    · rename_i len
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hc
      obtain ⟨order, ho, hs⟩ := Option.bind_eq_some_iff.mp hv
      obtain ⟨rows, out⟩ := (assemble_iff C g v x y w len).mp hw
      rw [evalHg, symbolic_sound C g order x w v hs ho hx rows, Option.map_some,
        out, Array.toArray_toList]
    · contradiction
  · intro ey
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp ey
    obtain ⟨order,v,w,ho,hv,hx,ev,good⟩ := symbolic_complete C g x u hu
    let y := (g.t.table.toList.map u).toArray
    refine ⟨assemble C g v y, ?_, hx, w, (assemble_iff C g v x y w (by simp [y])).mpr ?_⟩
    · simp [compileCsrHypergraphToCircuit, ho, hv, y]
    · unfold y
      rw [ev, List.toList_toArray]
      exact ⟨good, rfl⟩

theorem compileCsrHypergraphToCircuit_numAuxWitnessWires (g : DiffGraph R)
    (y : Array R) (c : ProvableCircuit R)
    (hc : compileCsrHypergraphToCircuit C g y = some c) :
    numAuxWitnessWires c = g.x.toList.countP isProduct := by
  unfold compileCsrHypergraphToCircuit at hc
  split at hc
  · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨order, ho, _⟩ := Option.bind_eq_some_iff.mp hv
    simpa only [numAuxWitnessWires, List.length_map, List.length_range] using
      congrArg List.length (assemble_slots C g order ho v y)
  · contradiction

/-- Each product needs two operands on the reverse leg, but only one
committed destination in the circuit. -/
theorem compileOptic_residuals_eq_twice_aux (g : DiffGraph R) (o : CompiledOptic Unit R)
    (y : Array R) (c : ProvableCircuit R)
    (ho : compileOptic C g = some o) (hc : compileCsrHypergraphToCircuit C g y = some c) :
    o.residualCount = 2 * numAuxWitnessWires c := by
  rw [optic_residual_count C g o ho, compileCsrHypergraphToCircuit_numAuxWitnessWires C g y c hc]

theorem compileOptic_linear_zero (g : DiffGraph R) (o : CompiledOptic Unit R)
    (y : Array R) (c : ProvableCircuit R) (h : ∀ op ∈ g.x.toList, op ≠ .mul)
    (ho : compileOptic C g = some o) (hc : compileCsrHypergraphToCircuit C g y = some c) :
    o.residualCount = 0 ∧ numAuxWitnessWires c = 0 := by
  refine ⟨optic_linear_zero_residuals C g o h ho, ?_⟩
  rw [compileCsrHypergraphToCircuit_numAuxWitnessWires C g y c hc, List.countP_eq_zero]
  intro op hm
  cases op <;> first | exact Bool.false_ne_true | exact absurd rfl (h _ hm)

/-! ## Secrecy-Partitioned Open Hypergraphs (Public `.pub` Inputs vs. Private `.hid` Inputs & OTP Pads) -/

namespace Csr

/-- Assign `leaf C pubIdx` (`pubInputs[pubIdx]`) to `true` input ports and `slot C privIdx`
(`privWires[privIdx]`) to `false` (hidden / OTP pad) input ports. -/
@[expose] def allocPortAffines (pubIdx privIdx : Nat) : List Bool → List (SparseAffine R)
  | [] => []
  | true :: bs => leaf C pubIdx :: allocPortAffines (pubIdx + 1) privIdx bs
  | false :: bs => slot C privIdx :: allocPortAffines pubIdx (privIdx + 1) bs

theorem allocPortAffines_length (pubIdx privIdx : Nat) (mask : List Bool) :
    (allocPortAffines C pubIdx privIdx mask).length = mask.length := by
  induction mask generalizing pubIdx privIdx with
  | nil => rfl
  | cons b bs ih => cases b <;> exact congrArg Nat.succ (ih _ _)

/-- Extract `count` consecutive elements starting at `start` from `arr`, defaulting out-of-range
indices to `C.zero` (matching `SparseAffine.eval`). -/
@[expose] def extractWireSlice (arr : Array R) (start count : Nat) : List R :=
  (List.range' start count).map fun i => arr[i]?.getD C.zero

theorem extractWireSlice_length (arr : Array R) (start count : Nat) :
    (extractWireSlice C arr start count).length = count := by
  simp [extractWireSlice]

theorem extractWireSlice_full (arr : Array R) :
    extractWireSlice C arr 0 arr.size = arr.toList := by
  apply List.ext_getElem
  · simp [extractWireSlice]
  · intro i hi _
    have hLt : i < arr.size := by simpa [extractWireSlice] using hi
    simp [extractWireSlice, hLt]

theorem extractWireSlice_prefix (pre post : List R) :
    extractWireSlice C (pre ++ post).toArray 0 pre.length = pre := by
  apply List.ext_getElem
  · simp [extractWireSlice]
  · intro i hi _
    have hLtPre : i < pre.length := by simpa [extractWireSlice] using hi
    have hLtArr : i < (pre ++ post).toArray.size := by
      rw [List.size_toArray, List.length_append]
      exact Nat.lt_of_lt_of_le hLtPre (Nat.le_add_right _ _)
    simp only [extractWireSlice, List.getElem_map, List.getElem_range', Nat.zero_add,
      Nat.one_mul, Array.getElem?_eq_getElem hLtArr, Option.getD_some, List.getElem_toArray]
    exact List.getElem_append_left hLtPre

/-- Interleave `pubVals` (`mask = true`) and `privVals` (`mask = false`) back into source order. -/
@[expose] def interleaveByMask {α : Type} : List Bool → List α → List α → List α
  | [], _, _ => []
  | true :: bs, x :: xs, ys => x :: interleaveByMask bs xs ys
  | false :: bs, xs, y :: ys => y :: interleaveByMask bs xs ys
  | _ :: _, _, _ => []

theorem interleaveByMask_length {α : Type} :
    (mask : List Bool) → (xs ys : List α) →
    xs.length = mask.count true →
    ys.length = mask.count false →
    (interleaveByMask mask xs ys).length = mask.length
  | [], _, _, _, _ => rfl
  | true :: bs, x :: xs, ys, hx, hy => by
    rw [List.count_cons_self] at hx
    rw [List.count_cons_of_ne (by decide)] at hy
    exact congrArg Nat.succ (interleaveByMask_length bs xs ys (Nat.succ.inj hx) hy)
  | false :: bs, xs, y :: ys, hx, hy => by
    rw [List.count_cons_of_ne (by decide)] at hx
    rw [List.count_cons_self] at hy
    exact congrArg Nat.succ (interleaveByMask_length bs xs ys hx (Nat.succ.inj hy))
  | true :: bs, [], _, hx, _ => by rw [List.count_cons_self] at hx; cases hx
  | false :: bs, _, [], _, hy => by rw [List.count_cons_self] at hy; cases hy

/-- Filter `xs` keeping entries whose corresponding `mask` flag equals `keep`. -/
@[expose] def selectByMask {α : Type} (keep : Bool) : List Bool → List α → List α
  | [], _ | _, [] => []
  | b :: bs, x :: xs =>
    if b == keep then x :: selectByMask keep bs xs else selectByMask keep bs xs

theorem selectByMask_length {α : Type} (keep : Bool) :
    (mask : List Bool) → (xs : List α) →
    mask.length = xs.length →
    (selectByMask keep mask xs).length = mask.count keep
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | b :: bs, x :: xs, h => by
    dsimp only [selectByMask]
    by_cases hEq : b = keep
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte, List.length_cons, List.count_cons_self]
      exact congrArg Nat.succ (selectByMask_length b bs xs (Nat.succ.inj h))
    · have hBne : (b == keep) = false := Bool.eq_false_iff.mpr fun e => hEq (beq_iff_eq.mp e)
      simp only [hBne]
      rw [List.count_cons_of_ne hEq]
      exact selectByMask_length keep bs xs (Nat.succ.inj h)

theorem interleave_selectByMask {α : Type} :
    (mask : List Bool) → (xs : List α) →
    mask.length = xs.length →
    interleaveByMask mask (selectByMask true mask xs) (selectByMask false mask xs) = xs
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | true :: bs, x :: xs, h =>
    congrArg (x :: ·) (interleave_selectByMask bs xs (Nat.succ.inj h))
  | false :: bs, x :: xs, h =>
    congrArg (x :: ·) (interleave_selectByMask bs xs (Nat.succ.inj h))

theorem read_allocPortAffines (p w : Array R) (pubIdx privIdx : Nat) (mask : List Bool) :
    (allocPortAffines C pubIdx privIdx mask).map (read C p w) =
      interleaveByMask mask
        (extractWireSlice C p pubIdx (mask.count true))
        (extractWireSlice C w privIdx (mask.count false)) := by
  induction mask generalizing pubIdx privIdx with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | true =>
      rw [List.count_cons_self, List.count_cons_of_ne (by decide)]
      simp only [allocPortAffines, interleaveByMask, extractWireSlice, List.range'_succ, List.map_cons]
      have hLeaf : read C p w (leaf C pubIdx) = p[pubIdx]?.getD C.zero := by
        simp [read, leaf, SparseAffine.eval, evalCoeff, C.one_mul, C.add_zero]
      rw [hLeaf]
      exact congrArg ((p[pubIdx]?.getD C.zero) :: ·) (ih (pubIdx + 1) privIdx)
    | false =>
      rw [List.count_cons_of_ne (by decide), List.count_cons_self]
      simp only [allocPortAffines, interleaveByMask, extractWireSlice, List.range'_succ, List.map_cons]
      rw [read_slot C p w privIdx]
      exact congrArg ((w[privIdx]?.getD C.zero) :: ·) (ih pubIdx (privIdx + 1))

theorem original_from (start : Nat) (es : List (HgEdge R)) :
    es.map (fun e => (e, e.2)) =
      (numbered start es).map (fun e => (forget e, e.2)) :=
  (congrArg (List.map (fun e : HgEdge R => (e, e.2))) (numbered_forget start es)).symm.trans
    (List.map_map ..)

@[expose] def symbolicPartitioned (g : DiffGraph R) (inputIsPub : List Bool) (order : List Nat) :=
  solveAffine C g (allocPortAffines C 0 0 inputIsPub) (inputIsPub.count false) order

@[expose] def assemblePartitioned (g : DiffGraph R)
    (inputIsPub outputIsPinned : List Bool) (v : Nat → SparseAffine R) (yPub : Array R) :
    ProvableCircuit R :=
  let pinnedPorts := selectByMask true outputIsPinned g.t.table.toList
  ⟨(numbered (inputIsPub.count false) (hgEdges g)).flatMap (productRows C v) ++
    List.zipWith (pin C) (pinnedPorts.map v) yPub.toList,
   inputIsPub.count true⟩

theorem assemblePartitioned_iff [DecidableEq R] (g : DiffGraph R)
    (inputIsPub outputIsPinned : List Bool) (v : Nat → SparseAffine R)
    (xPub yPub w : Array R)
    (hOutLen : outputIsPinned.length = g.t.table.size)
    (hPinLen : outputIsPinned.count true = yPub.size) :
    (assemblePartitioned C g inputIsPub outputIsPinned v yPub).evalClear C xPub w = true ↔
      (∀ e ∈ numbered (inputIsPub.count false) (hgEdges g),
        cutGate C w e.1 (e.2.1.map (read C xPub w ∘ v)) =
          gate C e.1.1 (e.2.1.map (read C xPub w ∘ v))) ∧
      (selectByMask true outputIsPinned g.t.table.toList).map (read C xPub w ∘ v) = yPub.toList := by
  have hSelLen : (selectByMask true outputIsPinned g.t.table.toList).length = yPub.toList.length := by
    rw [selectByMask_length true outputIsPinned g.t.table.toList
          (by simpa using hOutLen), Array.length_toList]
    exact hPinLen
  rw [ProvableCircuit.evalClear_iff_rows]
  simp only [assemblePartitioned, List.forall_mem_append, List.forall_mem_flatMap,
    productRows_iff, pins_iff C v xPub w _ _ hSelLen]

private theorem map_selectByMask {α β : Type} (keep : Bool) (f : α → β) :
    (mask : List Bool) → (xs : List α) →
    (selectByMask keep mask xs).map f = selectByMask keep mask (xs.map f)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | b :: bs, x :: xs => by
    unfold selectByMask
    cases h : b == keep <;> simp [h, map_selectByMask keep f bs xs]

theorem symbolicPartitioned_sound (g : DiffGraph R) (inputIsPub : List Bool)
    (order : List Nat) (xPub w : Array R) (v : Nat → SparseAffine R)
    (hs : symbolicPartitioned C g inputIsPub order = some v)
    (ho : graphOrder g = some order)
    (_hMaskLen : inputIsPub.length = g.s.table.size)
    (hxPub : xPub.size = inputIsPub.count true)
    (rows : ∀ e ∈ numbered (inputIsPub.count false) (hgEdges g),
      cutGate C w e.1 (e.2.1.map (read C xPub w ∘ v)) =
        gate C e.1.1 (e.2.1.map (read C xPub w ∘ v))) :
    let xPriv := extractWireSlice C w 0 (inputIsPub.count false)
    let xFull := (interleaveByMask inputIsPub xPub.toList xPriv).toArray
    evalWires C g xFull = some (read C xPub w ∘ v) := by
  intro xPriv xFull
  unfold symbolicPartitioned solveAffine at hs
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hs
  have out := solveHg_map ha (observe C xPub w) (fun e : HgEdge R => gate C e.1)
    ((hgEdges g).map (fun e => (e, e.2))) (by
      rw [original_from (inputIsPub.count false), List.map_map]
      apply List.map_congr_left
      intro e he
      rw [accumulateGate_eval, List.map_map]
      exact congrArg (fun ys => (e.2,ys)) (rows e he))
  rw [observe_inputs, read_allocPortAffines C xPub w 0 0 inputIsPub, ← hxPub, extractWireSlice_full C xPub] at out
  have hToList : xFull.toList = interleaveByMask inputIsPub xPub.toList xPriv :=
    List.toList_toArray
  rw [evalWires, solveGraph, ho, Option.bind_some, hToList]
  exact out

theorem symbolicPartitioned_complete (g : DiffGraph R) (inputIsPub : List Bool)
    (xFull : Array R) (u : Nat → R)
    (hMaskLen : inputIsPub.length = g.s.table.size)
    (hu : evalWires C g xFull = some u) :
    let xPub := (selectByMask true inputIsPub xFull.toList).toArray
    let xPriv := selectByMask false inputIsPub xFull.toList
    ∃ order v w,
      graphOrder g = some order ∧
      symbolicPartitioned C g inputIsPub order = some v ∧
      xPub.size = inputIsPub.count true ∧
      extractWireSlice C w 0 (inputIsPub.count false) = xPriv ∧
      read C xPub w ∘ v = u ∧
      ∀ e ∈ numbered (inputIsPub.count false) (hgEdges g),
        cutGate C w e.1 (e.2.1.map u) = gate C e.1.1 (e.2.1.map u) := by
  intro xPub xPriv
  have hxFull : xFull.size = g.s.table.size := by
    simpa using congrArg List.length (solveGraph_sound C g xFull _ u hu).1.symm
  have hMaskEqFull : inputIsPub.length = xFull.toList.length := by
    have hSz : xFull.toList.length = g.s.table.size := by
      simpa only [Array.length_toList] using hxFull
    exact hMaskLen.trans hSz.symm
  have hxPubLen : xPub.size = inputIsPub.count true := by
    rw [List.size_toArray]
    exact selectByMask_length true inputIsPub xFull.toList hMaskEqFull
  have hxPrivLen : xPriv.length = inputIsPub.count false :=
    selectByMask_length false inputIsPub xFull.toList hMaskEqFull
  obtain ⟨order, ho, run⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨v, hv⟩ := solveHg_shape run ({offset := C.zero} : SparseAffine.Accumulator R) (accumulateGate C)
    ((allocPortAffines C 0 0 inputIsPub).map (SparseAffine.Accumulator.ofRow C))
    (numbered (inputIsPub.count false) (hgEdges g))
    (by rw [List.length_map, allocPortAffines_length, hMaskEqFull])
    (by rw [original_from (inputIsPub.count false)]
        simp only [List.map_map, Function.comp_def, gate_length, accumulateGate_length, forget])
    (by intros; rw [accumulateGate_length, accumulateGate_length])
  let w := (xPriv ++ productValues C u (hgEdges g)).toArray
  have hSliceW : extractWireSlice C w 0 (inputIsPub.count false) = xPriv := by
    rw [← hxPrivLen]
    exact extractWireSlice_prefix C xPriv (productValues C u (hgEdges g))
  have good (e) (he : e ∈ numbered (inputIsPub.count false) (hgEdges g)) :
      cutGate C w e.1 (e.2.1.map u) = gate C e.1.1 (e.2.1.map u) := by
    rw [← hxPrivLen] at he
    exact cut_honest C u (hgEdges g) xPriv e he
  refine ⟨order, SparseAffine.Accumulator.emit C ∘ v, w, ho, ?_, hxPubLen, hSliceW, ?_, good⟩
  · rw [symbolicPartitioned, solveAffine, hv]; rfl
  have eval := solveHg_map hv (observe C xPub w) (cutGate C w)
    (numbered (inputIsPub.count false) (hgEdges g))
    (by simp only [accumulateGate_eval, List.map_map])
  rw [observe_inputs, read_allocPortAffines C xPub w 0 0 inputIsPub,
      ← hxPubLen, extractWireSlice_full C xPub, List.toList_toArray,
      hSliceW, interleave_selectByMask inputIsPub xFull.toList hMaskEqFull] at eval
  have cut := solveHg_map run id (cutGate C w)
    (numbered (inputIsPub.count false) (hgEdges g)) (by
      rw [original_from (inputIsPub.count false), List.map_map]
      apply List.map_congr_left
      intro e he
      simp only [Function.comp_apply, Function.id_comp, List.map_id, good e he, forget])
  rw [List.map_id] at cut
  exact Option.some.inj (eval.symm.trans cut)

end Csr

/-- Compile an open CSR hypergraph into a `ProvableCircuit R` partitioning:
- `inputIsPub`: `true` ports enter `c.numInputs` (`pubInputs`), while `false` ports (hidden `.hid`
  inputs and OTP blinding `pads`) enter `privWires[0 .. inputIsPub.count false - 1]` prior to `.mul`
  gate product wires;
- `outputIsPinned`: pins only `true` output ports in `c.rows` against `yPub` (leaving `.hid`
  return ports unpinned in public rows!). -/
@[expose] def compileCsrHypergraphWithPrivatePorts (g : DiffGraph R)
    (inputIsPub outputIsPinned : List Bool) (yPub : Array R) :
    Option (ProvableCircuit R) :=
  if inputIsPub.length = g.s.table.size ∧
     outputIsPinned.length = g.t.table.size ∧
     outputIsPinned.count true = yPub.size then
    ((graphOrder g).bind (symbolicPartitioned C g inputIsPub)).map
      (fun v => assemblePartitioned C g inputIsPub outputIsPinned v yPub)
  else none

theorem compileCsrHypergraphWithPrivatePorts_spec (g : DiffGraph R)
    (inputIsPub outputIsPinned : List Bool) (yPub : Array R) (c : ProvableCircuit R)
    (hc : compileCsrHypergraphWithPrivatePorts C g inputIsPub outputIsPinned yPub = some c) :
    c.numInputs = inputIsPub.count true ∧
    inputIsPub.length = g.s.table.size ∧
    outputIsPinned.length = g.t.table.size ∧
    outputIsPinned.count true = yPub.size := by
  unfold compileCsrHypergraphWithPrivatePorts at hc
  split at hc
  · rename_i hLens
    obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp hc
    exact ⟨rfl, hLens.1, hLens.2.1, hLens.2.2⟩
  · cases hc

/-- **Converse Soundness of Secrecy-Partitioned Hypergraph Compilation:**
Any satisfying private witness `w` for `(xPub, yPub)` induces a genuine `evalHg` run on the
interleaved `(xPub, extractWireSlice C w 0 (inputIsPub.count false))` input vector whose pinned
outputs equal `yPub`! -/
theorem compileCsrHypergraphWithPrivatePorts_sound [DecidableEq R] (g : DiffGraph R)
    (inputIsPub outputIsPinned : List Bool) (xPub yPub w : Array R) (c : ProvableCircuit R)
    (hc : compileCsrHypergraphWithPrivatePorts C g inputIsPub outputIsPinned yPub = some c)
    (hxPub : xPub.size = c.numInputs)
    (hSat : c.evalClear C xPub w = true) :
    let xPriv := extractWireSlice C w 0 (inputIsPub.count false)
    let xFull := (interleaveByMask inputIsPub xPub.toList xPriv).toArray
    ∃ ys : Array R,
      evalHg C g xFull = some ys ∧
      selectByMask true outputIsPinned ys.toList = yPub.toList := by
  intro xPriv xFull
  unfold compileCsrHypergraphWithPrivatePorts at hc
  split at hc
  · rename_i hLens
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨order, ho, hs⟩ := Option.bind_eq_some_iff.mp hv
    change xPub.size = inputIsPub.count true at hxPub
    obtain ⟨rows, out⟩ :=
      (assemblePartitioned_iff C g inputIsPub outputIsPinned v xPub yPub w
        hLens.2.1 hLens.2.2).mp hSat
    have hWires := symbolicPartitioned_sound C g inputIsPub order xPub w v hs ho
      hLens.1 hxPub rows
    refine ⟨(g.t.table.toList.map (read C xPub w ∘ v)).toArray, ?_, ?_⟩
    · rw [evalHg, hWires, Option.map_some]
    · rw [List.toList_toArray, ← Csr.map_selectByMask true (read C xPub w ∘ v)]
      exact out
  · cases hc

/-- **Forward Completeness of Secrecy-Partitioned Hypergraph Compilation:**
Any `evalHg` run `evalHg C g xFull = some ys` whose pinned outputs match `yPub` produces a
satisfying private witness `w` for `xPub = selectByMask true inputIsPub xFull.toList` with
`w[0 .. numPrivIn - 1] = selectByMask false inputIsPub xFull.toList`! -/
theorem compileCsrHypergraphWithPrivatePorts_complete [DecidableEq R] (g : DiffGraph R)
    (inputIsPub outputIsPinned : List Bool) (xFull ys yPub : Array R) (c : ProvableCircuit R)
    (hc : compileCsrHypergraphWithPrivatePorts C g inputIsPub outputIsPinned yPub = some c)
    (hEval : evalHg C g xFull = some ys)
    (hPin : selectByMask true outputIsPinned ys.toList = yPub.toList) :
    let xPub := (selectByMask true inputIsPub xFull.toList).toArray
    let xPriv := selectByMask false inputIsPub xFull.toList
    xPub.size = c.numInputs ∧
    ∃ w : Array R,
      extractWireSlice C w 0 (inputIsPub.count false) = xPriv ∧
      c.evalClear C xPub w = true := by
  intro xPub xPriv
  unfold compileCsrHypergraphWithPrivatePorts at hc
  split at hc
  · rename_i hLens
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨order, ho, hs⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hEval
    obtain ⟨order', v', w, ho', hv', hxPub, hSlice, ev, good⟩ :=
      symbolicPartitioned_complete C g inputIsPub xFull u hLens.1 hu
    have hOrdEq : order = order' := Option.some.inj (ho.symm.trans ho')
    subst hOrdEq
    have hvEq : v = v' := Option.some.inj (hs.symm.trans hv')
    subst hvEq
    refine ⟨hxPub, w, hSlice,
      (assemblePartitioned_iff C g inputIsPub outputIsPinned v xPub yPub w
        hLens.2.1 hLens.2.2).mpr ?_⟩
    rw [ev]
    refine ⟨good, ?_⟩
    have hMapEq := Csr.map_selectByMask true u outputIsPinned g.t.table.toList
    rw [hMapEq]
    simpa only [List.toList_toArray] using hPin
  · cases hc

/-- Private witness arity of a secrecy-partitioned CSR hypergraph circuit: one slot per hidden
input port (`inputIsPub.count false`), then one per product gate output. -/
@[expose] def partitionedWitnessArity (g : DiffGraph R) (inputIsPub : List Bool) : Nat :=
  inputIsPub.count false + g.x.toList.countP isProduct

private theorem productValues_length (u : Nat → R) :
    (es : List (DiffHgOp R × List Nat × List Nat)) →
    (productValues C u es).length = (es.map Prod.fst).countP isProduct
  | [] => rfl
  | e :: es => by
    unfold productValues
    cases h : isProduct e.1 <;> simp [h, productValues_length u es]

/-- In a secrecy-partitioned CSR hypergraph circuit, `numAuxWitnessWires c` counts only the `.mul`
gate destinations (`0` on linear hypergraphs), whereas the full private witness bank has exact
arity `partitionedWitnessArity g inputIsPub = inputIsPub.count false + countP isProduct`. -/
theorem compileCsrHypergraphWithPrivatePorts_numAuxWitnessWires (g : DiffGraph R)
    (inputIsPub outputIsPinned : List Bool) (yPub : Array R) (c : ProvableCircuit R)
    (hc : compileCsrHypergraphWithPrivatePorts C g inputIsPub outputIsPinned yPub = some c) :
    numAuxWitnessWires c = g.x.toList.countP isProduct := by
  unfold compileCsrHypergraphWithPrivatePorts at hc
  split at hc
  · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨order, ho, _⟩ := Option.bind_eq_some_iff.mp hv
    have hSlots :
        (((assemblePartitioned C g inputIsPub outputIsPinned v yPub).rows.flatMap
          (fun r => r.out.wires)).map Prod.fst) =
        List.range' (inputIsPub.count false) (g.x.toList.countP isProduct) := by
      rw [assemblePartitioned, List.flatMap_append, pins_slots, List.append_nil, slots,
        hgEdges_ops g order ho]
    simpa only [numAuxWitnessWires, List.length_map, List.length_range'] using
      congrArg List.length hSlots
  · cases hc

/-- Completeness with the witness size: an execution of the graph yields a satisfying private
witness `w` of size `partitionedWitnessArity g inputIsPub` whose first slots are the hidden
inputs. -/
theorem compileCsrHypergraphWithPrivatePorts_complete_sized [DecidableEq R] (g : DiffGraph R)
    (inputIsPub outputIsPinned : List Bool) (xFull ys yPub : Array R) (c : ProvableCircuit R)
    (hc : compileCsrHypergraphWithPrivatePorts C g inputIsPub outputIsPinned yPub = some c)
    (hEval : evalHg C g xFull = some ys)
    (hPin : selectByMask true outputIsPinned ys.toList = yPub.toList) :
    let xPub := (selectByMask true inputIsPub xFull.toList).toArray
    let xPriv := selectByMask false inputIsPub xFull.toList
    xPub.size = c.numInputs ∧
    ∃ w : Array R,
      w.size = partitionedWitnessArity g inputIsPub ∧
      extractWireSlice C w 0 (inputIsPub.count false) = xPriv ∧
      c.evalClear C xPub w = true := by
  intro xPub xPriv
  unfold compileCsrHypergraphWithPrivatePorts at hc
  split at hc
  · rename_i hLens
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨order, ho, hs⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hEval
    have hxFull : xFull.size = g.s.table.size := by
      simpa using congrArg List.length (solveGraph_sound C g xFull _ u hu).1.symm
    have hMaskEqFull : inputIsPub.length = xFull.toList.length :=
      hLens.1.trans (by simpa only [Array.length_toList] using hxFull.symm)
    have hxPubLen : xPub.size = inputIsPub.count true := by
      rw [List.size_toArray]
      exact selectByMask_length true inputIsPub xFull.toList hMaskEqFull
    have hxPrivLen : xPriv.length = inputIsPub.count false :=
      selectByMask_length false inputIsPub xFull.toList hMaskEqFull
    obtain ⟨order', ho', run⟩ := Option.bind_eq_some_iff.mp hu
    have hOrdEq : order = order' := Option.some.inj (ho.symm.trans ho')
    obtain ⟨vAcc, hvAcc⟩ := solveHg_shape run ({offset := C.zero} : SparseAffine.Accumulator R)
      (accumulateGate C)
      ((allocPortAffines C 0 0 inputIsPub).map (SparseAffine.Accumulator.ofRow C))
      (numbered (inputIsPub.count false) (hgEdges g))
      (by rw [List.length_map, allocPortAffines_length, hMaskEqFull])
      (by rw [Csr.original_from (inputIsPub.count false)]
          simp only [List.map_map, Function.comp_def, gate_length, accumulateGate_length, forget])
      (by intros; rw [accumulateGate_length, accumulateGate_length])
    let w : Array R := (xPriv ++ productValues C u (hgEdges g)).toArray
    have hwSize : w.size = partitionedWitnessArity g inputIsPub := by
      rw [List.size_toArray, List.length_append, hxPrivLen, productValues_length C u (hgEdges g),
        hgEdges_ops g order ho, partitionedWitnessArity]
    have hSliceW : extractWireSlice C w 0 (inputIsPub.count false) = xPriv := by
      rw [← hxPrivLen]
      exact extractWireSlice_prefix C xPriv (productValues C u (hgEdges g))
    have good (e) (he : e ∈ numbered (inputIsPub.count false) (hgEdges g)) :
        cutGate C w e.1 (e.2.1.map u) = gate C e.1.1 (e.2.1.map u) := by
      rw [← hxPrivLen] at he
      exact cut_honest C u (hgEdges g) xPriv e he
    have hsEq : symbolicPartitioned C g inputIsPub order' =
        some (SparseAffine.Accumulator.emit C ∘ vAcc) := by
      rw [symbolicPartitioned, Csr.solveAffine, hvAcc]; rfl
    subst hOrdEq
    have hvEq : v = SparseAffine.Accumulator.emit C ∘ vAcc := Option.some.inj (hs.symm.trans hsEq)
    subst hvEq
    have eval := solveHg_map hvAcc (observe C xPub w) (cutGate C w)
      (numbered (inputIsPub.count false) (hgEdges g))
      (by simp only [accumulateGate_eval, List.map_map])
    rw [observe_inputs, read_allocPortAffines C xPub w 0 0 inputIsPub,
        ← hxPubLen, extractWireSlice_full C xPub, List.toList_toArray,
        hSliceW, interleave_selectByMask inputIsPub xFull.toList hMaskEqFull] at eval
    have cut := solveHg_map run id (cutGate C w)
      (numbered (inputIsPub.count false) (hgEdges g)) (by
        rw [Csr.original_from (inputIsPub.count false), List.map_map]
        apply List.map_congr_left
        intro e he
        simp only [Function.comp_apply, Function.id_comp, List.map_id, good e he, forget])
    rw [List.map_id] at cut
    have ev : read C xPub w ∘ (SparseAffine.Accumulator.emit C ∘ vAcc) = u :=
      Option.some.inj (eval.symm.trans cut)
    refine ⟨hxPubLen, w, hwSize, hSliceW,
      (assemblePartitioned_iff C g inputIsPub outputIsPinned _ xPub yPub w
        hLens.2.1 hLens.2.2).mpr ?_⟩
    rw [ev]
    refine ⟨good, ?_⟩
    have hMapEq := Csr.map_selectByMask true u outputIsPinned g.t.table.toList
    rw [hMapEq]
    simpa only [List.toList_toArray] using hPin
  · cases hc

/-- Two executions of a compiled hypergraph that agree on the public inputs and on the pinned
outputs, and may differ on hidden inputs and unpinned outputs, yield witnesses `w₁, w₂` of the
exact arity, each carrying its own hidden inputs and each satisfying the circuit. For every
`τ`, `cs` of length `c.depth` and pads, `translatePads` is an involution between the two pad
spaces and maps the zerocheck proof of `w₁` to the identical zerocheck proof of `w₂`. -/
theorem compileCsrHypergraphWithPrivatePorts_hid_same_view [DecidableEq R] (g : DiffGraph R)
    (inputIsPub outputIsPinned : List Bool) (xFull₁ xFull₂ ys₁ ys₂ yPub : Array R)
    (c : ProvableCircuit R)
    (hc : compileCsrHypergraphWithPrivatePorts C g inputIsPub outputIsPinned yPub = some c)
    (hEval₁ : evalHg C g xFull₁ = some ys₁)
    (hEval₂ : evalHg C g xFull₂ = some ys₂)
    (hPubEq : selectByMask true inputIsPub xFull₁.toList =
              selectByMask true inputIsPub xFull₂.toList)
    (hPin₁ : selectByMask true outputIsPinned ys₁.toList = yPub.toList)
    (hPin₂ : selectByMask true outputIsPinned ys₂.toList = yPub.toList) :
    let xPub := (selectByMask true inputIsPub xFull₁.toList).toArray
    ∃ w₁ w₂ : Array R,
      w₁.size = partitionedWitnessArity g inputIsPub ∧
      w₂.size = partitionedWitnessArity g inputIsPub ∧
      extractWireSlice C w₁ 0 (inputIsPub.count false) =
        selectByMask false inputIsPub xFull₁.toList ∧
      extractWireSlice C w₂ 0 (inputIsPub.count false) =
        selectByMask false inputIsPub xFull₂.toList ∧
      c.evalClear C xPub w₁ = true ∧
      c.evalClear C xPub w₂ = true ∧
      ∀ (τ : Fin c.depth → R) (cs : List R) (pads : Pads R),
        cs.length = c.depth →
        let shift := translatePads C (columns C c xPub w₁ τ) (columns C c xPub w₂ τ) cs
        shift (translatePads C (columns C c xPub w₂ τ) (columns C c xPub w₁ τ) cs pads) = pads ∧
        proveCircuitZerocheck C c xPub w₂ τ (shift pads) cs =
          proveCircuitZerocheck C c xPub w₁ τ pads cs := by
  intro xPub
  obtain ⟨_, w₁, hw₁Sz, hw₁Slice, hw₁Sat⟩ :=
    compileCsrHypergraphWithPrivatePorts_complete_sized C g inputIsPub outputIsPinned
      xFull₁ ys₁ yPub c hc hEval₁ hPin₁
  obtain ⟨_, w₂, hw₂Sz, hw₂Slice, hw₂Sat'⟩ :=
    compileCsrHypergraphWithPrivatePorts_complete_sized C g inputIsPub outputIsPinned
      xFull₂ ys₂ yPub c hc hEval₂ hPin₂
  have hxPubEq : (selectByMask true inputIsPub xFull₂.toList).toArray = xPub :=
    congrArg List.toArray hPubEq.symm
  rw [hxPubEq] at hw₂Sat'
  refine ⟨w₁, w₂, hw₁Sz, hw₂Sz, hw₁Slice, hw₂Slice, hw₁Sat, hw₂Sat', ?_⟩
  intro τ cs pads hLen
  exact ⟨translatePads_inverse C _ _ cs pads,
    proveCircuitZerocheck_same_view C c xPub w₁ w₂ τ cs pads hw₁Sat hw₂Sat' hLen⟩

/-- A graph for `compileCsrHypergraphWithPrivatePorts_hid_same_view`. Wire 0 is a public input
`x₀`; wires 1 and 2 are hidden inputs `h₁, h₂`, each fanned out by a `copy 2` edge (the graph
must be monogamous). The pinned output is `x₀ + (h₁ + h₂)` and the unpinned output is `h₁ * h₂`. -/
@[expose] def partitionedHidWitnessGraph : DiffGraph Int :=
  Aurora.Exec.OpenHypergraph.packHg 10 [0, 1, 2] [9, 8]
    [(.copy 2, [1], [3, 4]), (.copy 2, [2], [5, 6]), (.add, [3, 5], [7]),
     (.mul, [4, 6], [8]), (.add, [0, 7], [9])]

/-- An instance of `compileCsrHypergraphWithPrivatePorts_hid_same_view`: hidden inputs `(3, 7)` and
`(4, 6)` give the same pinned output `15` and different unpinned products `21` and `24`. The
compiled circuit has one product wire and private arity `3`; both witnesses satisfy it, a
witness with a wrong product does not, and the translated pads make the two zerocheck proofs
equal. -/
theorem partitioned_hid_hypergraph_wi_witness :
    evalHg intRingModel partitionedHidWitnessGraph #[5, 3, 7] = some #[15, 21] ∧
    evalHg intRingModel partitionedHidWitnessGraph #[5, 4, 6] = some #[15, 24] ∧
    partitionedWitnessArity partitionedHidWitnessGraph [true, false, false] = 3 ∧
    ((compileCsrHypergraphWithPrivatePorts intRingModel partitionedHidWitnessGraph
        [true, false, false] [true, false] #[15]).any fun (c : ProvableCircuit Int) => decide (
       numAuxWitnessWires c = 1 ∧
       c.numInputs = 1 ∧
       c.evalClear intRingModel #[5] #[3, 7, 21] = true ∧
       c.evalClear intRingModel #[5] #[4, 6, 24] = true ∧
       c.evalClear intRingModel #[5] #[4, 6, 99] = false ∧
       (let τ : Fin c.depth → Int := fun i => (i.val : Int) + 2
        let cs : List Int := List.replicate c.depth 5
        let pads : Pads Int := ⟨fun i => (3 + i, 7, 11), (13, 17, 19)⟩
        let shift := translatePads intRingModel
          (columns intRingModel c #[5] #[3, 7, 21] τ)
          (columns intRingModel c #[5] #[4, 6, 24] τ) cs
        proveCircuitZerocheck intRingModel c #[5] #[4, 6, 24] τ (shift pads) cs) =
       (let τ : Fin c.depth → Int := fun i => (i.val : Int) + 2
        let cs : List Int := List.replicate c.depth 5
        let pads : Pads Int := ⟨fun i => (3 + i, 7, 11), (13, 17, 19)⟩
        proveCircuitZerocheck intRingModel c #[5] #[3, 7, 21] τ pads cs))) = true := by
  decide +kernel

end Aurora.Proof.ProvableCircuit

end
