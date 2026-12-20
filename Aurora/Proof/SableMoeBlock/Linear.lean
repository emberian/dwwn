module
/- Released under the GNU Affero General Public License v3.0. -/

public import Aurora.Exec.StreamingSvoProver
public import Aurora.Proof.Fp61Cancel
public import Aurora.Proof.ProvableCircuit.Separation

/-!
# Matrix pullback against a committed MX tensor

Rows occupy the high bits. The low bits carry equality weights at 1/2,
so the initial claim is the output MLE divided by the padded column count.
The final claim needs one weight opening and a single input-vector MLE.
This is a public-coin reduction. The caller binds the output before the row
point and each cubic before its challenge.
-/

set_option autoImplicit false
public section

namespace Aurora.Proof.SableMoeBlock

open Aurora.Prelude Aurora.Core.Syntax Aurora.Exec.StreamingSvoProver
open Aurora.Proof.SplitEqSvoSumcheck Aurora.Proof.ProvableCircuit
open Aurora.Proof.JaggedRound Aurora.Proof.JaggedLayout Aurora.Proof.OcpMxfp4AndTopK

abbrev MxOracle := Digest384 → List Word → Option Word
abbrev MxLinearProof := List (RoundPoly Word)

@[expose] def mxMessages (p : MxLinearProof) : List (List UInt64) :=
  p.map fun g => [g.c0.val, g.c1.val, g.c2.val, g.c3.val]

namespace Mx

local notation "W" => Word.model

theorem cancel : Cancel W := by
  intro a b c ne h
  apply Word.toField_inj
  refine cancel_fp61 _ _ (Word.toField c) (fun eq => ne (Word.toField_inj eq)) ?_
  rw [← Word.field_mul, ← Word.field_mul]
  exact congrArg Word.toField h

@[expose] def foldPair (f : Nat → Word) (c : Word) (i : Nat) :=
  interpolate W c (f (2*i)) (f (2*i+1))

theorem atZero (a b : Word) : interpolate W (W).zero a b = a := by
  rw [interpolate, (W).zero_mul, (W).add_zero]

theorem atOne (a b : Word) : interpolate W (W).one a b = b := by
  rw [interpolate, (W).one_mul, CommRingModel.ringSub, (W).add_comm b,
    ← (W).add_assoc, (W).add_right_neg, (W).zero_add]

theorem evalCons (c : Word) (cs : List Word) (f : Nat → Word) :
    bound W (c :: cs) f 0 = bound W cs (foldPair f c) 0 := by
  simp only [bound, Nat.zero_mul, Nat.zero_add, List.length_cons, Nat.pow_succ, reduceN_eq]
  rw [sum_blocks]
  apply sumRange_congr
  intro i _
  rw [sumRange, sumRange, sumRange, (W).zero_add, Nat.add_zero, Nat.mul_comm i 2,
    fullEq_cons, fullEq_cons, show 2*i/2 = i by omega, show (2*i+1)/2 = i by omega,
    show 2*i%2 = 0 by omega, show (2*i+1)%2 = 1 by omega, foldPair, interpolate_eq,
    (W).left_distrib, (W).mul_assoc, (W).mul_assoc]
  rfl

theorem splitClaim (w gain : Word) (ws : List Word) (q x : Nat → Word) (c : Word) :
    (roundPolyMaterialized W gain w ws q (some x)).eval W c =
      (W).mul (advanceGain W gain w c) (bound W ws (fun i =>
        (W).mul (foldPair q c i) (foldPair x c i)) 0) := by
  simp only [materialized_eval, suffixValue, bound, reduceN_eq, foldPair, advanceGain,
    Nat.zero_mul, Nat.zero_add]

@[expose] def endpoints (g : RoundPoly Word) :=
  (W).add (g.eval W (W).zero) (g.eval W (W).one)

theorem splitEndpoints (w gain : Word) (ws : List Word) (q x : Nat → Word) :
    endpoints (roundPolyMaterialized W gain w ws q (some x)) =
      (W).mul gain (bound W (w :: ws) (fun i => (W).mul (q i) (x i)) 0) := by
  rw [endpoints, splitClaim, splitClaim, evalCons]
  simp only [advanceGain, atZero, atOne, foldPair, bound, reduceN_eq, Nat.zero_mul,
    Nat.zero_add, sum_scale]
  have add (f g : Nat → Word) (n : Nat) :
      (W).add (sumRange W f n) (sumRange W g n) =
        sumRange W (fun i => (W).add (f i) (g i)) n := by
    induction n with
    | zero => exact (W).zero_add _
    | succ n ih => rw [sumRange, sumRange, (W).add_four_interchange, ih, sumRange]
  rw [add]
  apply sumRange_congr
  intro i _
  rw [interpolate_eq, (W).left_distrib (fullEq _ _ _), (W).left_distrib gain,
    (W).mul_four_interchange gain _ (fullEq _ _ _),
    (W).mul_four_interchange gain w (fullEq _ _ _), (W).mul_assoc gain, (W).mul_assoc gain]
  rfl

theorem cubic (g : RoundPoly Word) : DegreeAtMost W 3 (g.eval W) := by
  refine ⟨g.c0, fun x => (W).add g.c1 ((W).mul ((W).add g.c2 ((W).mul g.c3 x)) x),
    ⟨g.c1, fun x => (W).add g.c2 ((W).mul g.c3 x),
      ⟨g.c2, fun _ => g.c3, fun _ _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩, ?_⟩
  intro x
  simp only [RoundPoly.eval, FoldCore.evalCubic, (W).right_distrib, (W).mul_assoc]

/-- The first colliding coordinate for a fixed pair of distinct row tables.
The prefix has already been folded into the two functions. -/
@[expose] def RowHit (n : Nat) (f g : Nat → Word) (c : Word) : Prop :=
  (∃ i < 2^(n+1), f i ≠ g i) ∧ ∀ i < 2^n, foldPair f c i = foldPair g c i

theorem rowHit_le (n : Nat) (f g : Nat → Word) (xs : List Word) (nd : xs.Nodup)
    (all : ∀ c ∈ xs, RowHit n f g c) : xs.length ≤ 1 := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons c cs =>
    obtain ⟨i, hi, ne⟩ := (all c List.mem_cons_self).1
    rw [Nat.pow_succ] at hi
    have affine (h : Nat → Word) : DegreeAtMost W 1 (fun t => foldPair h t (i/2)) :=
      ⟨h (2*(i/2)), fun _ => (W).ringSub (h (2*(i/2)+1)) (h (2*(i/2))),
        fun _ _ => rfl, fun t => by simp only [foldPair, interpolate, (W).mul_comm t]⟩
    apply agreement_le W cancel (affine f) (affine g) _ _ nd
    · intro t ht
      exact (all t ht).2 _ (by omega)
    · intro e
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · have eq := congrFun e (W).zero
        simp only [foldPair, atZero, show 2*(i/2) = i by omega] at eq
        exact ne eq
      · have eq := congrFun e (W).one
        simp only [foldPair, atOne, show 2*(i/2)+1 = i by omega] at eq
        exact ne eq

@[expose] def RowBad : List Word → (Nat → Word) → (Nat → Word) → Prop
  | [], _, _ => False
  | c :: cs, f, g => RowHit cs.length f g c ∨ RowBad cs (foldPair f c) (foldPair g c)

theorem rowSound (cs : List Word) (f g : Nat → Word) (h : bound W cs f 0 = bound W cs g 0)
    (i : Nat) (hi : i < 2^cs.length) (ne : f i ≠ g i) : RowBad cs f g := by
  induction cs generalizing f g i with
  | nil =>
    rw [bound_nil, bound_nil] at h
    exact False.elim (ne (by rw [show i = 0 by simpa using hi]; exact h))
  | cons c cs ih =>
    rw [evalCons, evalCons] at h
    rw [RowBad]
    by_cases hx : ∃ j < 2^cs.length, foldPair f c j ≠ foldPair g c j
    · obtain ⟨j, hj, hj'⟩ := hx
      exact .inr (ih _ _ h j hj hj')
    · exact .inl ⟨⟨i, hi, ne⟩, fun j hj => Decidable.of_not_not fun bad => hx ⟨j,hj,bad⟩⟩

@[expose] def RoundHit (g h : RoundPoly Word) (c : Word) : Prop :=
  endpoints g ≠ endpoints h ∧ g.eval W c = h.eval W c

theorem roundHit_le (g h : RoundPoly Word) (xs : List Word) (nd : xs.Nodup)
    (all : ∀ c ∈ xs, RoundHit g h c) : xs.length ≤ 3 := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons c cs =>
    refine agreement_le W cancel (cubic g) (cubic h) ?_ _ nd (fun t ht => (all t ht).2)
    intro eq
    apply (all c List.mem_cons_self).1
    rw [endpoints, endpoints, eq]

@[expose] def RoundBad : List Word → List Word → Word → (Nat → Word) → (Nat → Word) →
    MxLinearProof → Prop
  | w :: ws, c :: cs, gain, q, x, g :: gs =>
    RoundHit g (roundPolyMaterialized W gain w ws q (some x)) c ∨
      RoundBad ws cs (advanceGain W gain w c) (foldPair q c) (foldPair x c) gs
  | _, _, _, _, _, _ => False

@[expose] def check (weight input : Word) :
    List Word → List Word → Word → Word → MxLinearProof → Bool
  | [], [], gain, claim, [] => decide (claim = (W).mul gain ((W).mul weight input))
  | w :: ws, c :: cs, gain, claim, g :: gs =>
    decide (claim = endpoints g) &&
      check weight input ws cs (advanceGain W gain w c) (g.eval W c) gs
  | _, _, _, _, _ => false

theorem checkSound (ws cs : List Word) (gain claim : Word) (q x : Nat → Word)
    (p : MxLinearProof) (ok : check (bound W cs q 0) (bound W cs x 0) ws cs gain claim p = true)
    (ne : claim ≠ (W).mul gain (bound W ws (fun i => (W).mul (q i) (x i)) 0)) :
    RoundBad ws cs gain q x p := by
  induction ws generalizing cs q x gain claim p with
  | nil =>
    cases cs <;> cases p <;> simp only [check, bound_nil, decide_eq_true_eq, Bool.false_eq_true] at ok
    · rw [bound_nil] at ne
      exact False.elim (ne ok)
    all_goals contradiction
  | cons w ws ih =>
    cases cs with
    | nil => cases p <;> simp [check] at ok
    | cons c cs =>
      cases p with
      | nil => simp [check] at ok
      | cons g gs =>
        rw [check, Bool.and_eq_true, decide_eq_true_eq, evalCons, evalCons] at ok
        rw [RoundBad]
        by_cases hit : g.eval W c = (roundPolyMaterialized W gain w ws q (some x)).eval W c
        · refine .inl ⟨?_, hit⟩
          rwa [splitEndpoints, ← ok.1]
        · rw [splitClaim] at hit
          exact .inr (ih _ _ _ _ _ _ ok.2 hit)

/-- A row-broadcast operand needs only the low coordinates at opening. -/
theorem broadcast (cols rows : List Word) (x : Nat → Word) :
    bound W (cols ++ rows) (fun i => x (i % 2^cols.length)) 0 = bound W cols x 0 := by
  have const (r : List Word) (a : Word) : bound W r (fun _ => a) 0 = a := by
    induction r with
    | nil => exact bound_nil _ _ _
    | cons c r ih =>
      rw [evalCons]
      have he : foldPair (fun _ => a) c = (fun _ => a) := by funext i; simp only [foldPair, interpolate, (W).ringSub_self, (W).mul_zero, (W).add_zero]
      rw [he, ih]
  conv => rhs; rw [← const rows (bound W cols x 0)]
  simp only [bound, Nat.zero_mul, Nat.zero_add, reduceN_eq, List.length_append,
    Nat.add_comm cols.length rows.length, Nat.pow_add]
  rw [sum_blocks]
  apply sumRange_congr
  intro i _
  rw [sum_scale]
  apply sumRange_congr
  intro j hj
  rw [fullEq_split _ _ _ _ _ hj, (W).mul_assoc, Nat.mul_comm i (2^cols.length), Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

@[expose] def half : Word := ⟨1143914305352105985, by decide⟩
@[expose] def scale : Nat → Word
  | 0 => (W).one
  | k + 1 => (W).mul (scale k) half

theorem scale_ne (k : Nat) : scale k ≠ (W).zero := by
  induction k with
  | zero => decide
  | succ k ih =>
    intro eq
    exact ih (cancel _ _ half (by decide) (eq.trans ((W).zero_mul half).symm))

theorem halfWeight (k i : Nat) : fullEq W (List.replicate k half) i = scale k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, fullEq_cons, ih, scale]
    congr 1
    cases decide (i%2 = 1) <;> decide

@[expose] def extend {d : Nat} (x : Fin d → Fp61) (i : Nat) : Word :=
  if h : i < d then Word.ofField (x ⟨i,h⟩) else (W).zero

@[expose] def weights (k : Nat) (tau : List Word) := List.replicate k half ++ tau

@[expose] def row (k : Nat) (q x : Nat → Word) (i : Nat) : Word :=
  sumRange W (fun j => (W).mul (q (i*2^k+j)) (x j)) (2^k)

theorem initial (k : Nat) (tau : List Word) (q x : Nat → Word) :
    bound W (weights k tau) (fun i => (W).mul (q i) (x (i % 2^k))) 0 =
      (W).mul (bound W tau (row k q x) 0) (scale k) := by
  rw [(W).mul_comm _ (scale k)]
  simp only [weights, bound, reduceN_eq, List.length_append, List.length_replicate,
    Nat.add_comm k tau.length, Nat.pow_add, Nat.zero_mul, Nat.zero_add, sum_scale]
  rw [sum_blocks]
  apply sumRange_congr
  intro i _
  rw [row, sum_scale, sum_scale]
  apply sumRange_congr
  intro j hj
  have he := fullEq_split W tau (List.replicate k half) i j (by rwa [List.length_replicate])
  rw [List.length_replicate, halfWeight] at he
  rw [he, Nat.mul_comm i (2^k), Nat.mul_add_mod, Nat.mod_eq_of_lt hj, (W).mul_comm _ (scale k), (W).mul_assoc]

end Mx

open Mx
local notation "W" => Word.model

variable {m n : Nat}

/-- Clear packed specification, with power-of-two row stride. -/
@[expose] def mxForward (m : Nat) (blocks : Array OcpMxBlock17)
    (x : Fin n → Fp61) (i : Fin m) : Fp61 :=
  Word.toField (row (circuitDepth n) (mxValue blocks) (extend x) i.val)

/-- Statement of the weight-opening obligation. Only a successful opening
has to be authenticated. Size and finite scales are checked at preprocessing. -/
@[expose] def MxBound (oracle : MxOracle) (root : Digest384)
    (blocks : Array OcpMxBlock17) (m n : Nat) : Prop :=
  blocks.size = 2 ^ (circuitDepth n + circuitDepth m - 5) ∧
  (∀ b ∈ blocks, b.scale ≠ 255) ∧
  ∀ cs : List Word, cs.length = circuitDepth n + circuitDepth m →
    ∀ value, oracle root cs = some value → value = bound W cs (mxValue blocks) 0

/-- Honest prover, given the public coin tape. The verifier obtains the
last weight evaluation from its opening oracle, never from the transcript. -/
@[expose] def proveMxLinear (blocks : Array OcpMxBlock17) (x : Fin n → Fp61)
    (tau coins : List Fp61) (cut : Nat) : MxLinearProof :=
  let k := circuitDepth n
  let ws := weights k (tau.map Word.ofField)
  let factor := fun i => extend x (i % 2^k)
  (proveMx blocks (ws.zip (coins.map Word.ofField)) (some factor) cut).messages

/-- No intermediate matrix or activation commitment. The verifier reads
one preprocessed weight opening, the public vectors, and logarithmically
many cubic messages. -/
@[expose] def verifyMxLinear (oracle : MxOracle) (root : Digest384)
    (x : Fin n → Fp61) (y : Fin m → Fp61) (tau coins : List Fp61)
    (proof : MxLinearProof) : Bool :=
  let k := circuitDepth n
  let t := tau.map Word.ofField
  let cs := coins.map Word.ofField
  decide (t.length = circuitDepth m) && decide (cs.length = k + circuitDepth m) &&
    match oracle root cs with
    | none => false
    | some v =>
      check v (replay W (cs.take k) (extend x) 0) (weights k t) cs (W).one
        ((W).mul (replay W t (extend y) 0) (scale k)) proof

@[expose] def MxBad (blocks : Array OcpMxBlock17) (x : Fin n → Fp61)
    (y : Fin m → Fp61) (tau coins : List Fp61) (proof : MxLinearProof) : Prop :=
  let k := circuitDepth n
  let t := tau.map Word.ofField
  let cs := coins.map Word.ofField
  RowBad t (extend y) (row k (mxValue blocks) (extend x)) ∨
  RoundBad (weights k t) cs (W).one (mxValue blocks) (fun i => extend x (i % 2^k)) proof

theorem Mx.inputClaim (x : Fin n → Fp61) (cs : List Word) (fit : circuitDepth n ≤ cs.length) :
    bound W (cs.take (circuitDepth n)) (extend x) 0 =
      bound W cs (fun i => extend x (i % 2^circuitDepth n)) 0 := by
  have h := broadcast (cs.take (circuitDepth n)) (cs.drop (circuitDepth n)) (extend x)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left fit] at h
  exact h.symm

/-- Every incorrect accepted output has a first separating row coordinate
or a cubic collision, with at most one and three bad values respectively
for each fixed prefix (see `Mx.rowHit_le` and `Mx.roundHit_le`). -/
theorem verifyMxLinear_sound (oracle : MxOracle) (root : Digest384)
    (blocks : Array OcpMxBlock17) (x : Fin n → Fp61) (y : Fin m → Fp61)
    (tau coins : List Fp61) (proof : MxLinearProof)
    (auth : MxBound oracle root blocks m n)
    (ok : verifyMxLinear oracle root x y tau coins proof = true) :
    y = mxForward m blocks x ∨ MxBad blocks x y tau coins proof := by
  simp only [verifyMxLinear, replay_eq, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨ht, hc⟩, ok⟩ := ok
  cases h : oracle root (coins.map Word.ofField) with
  | none => simp only [h, Bool.false_eq_true] at ok
  | some v =>
    simp only [h] at ok
    rw [auth.2.2 _ hc _ h, inputClaim x _ (by rw [hc]; exact Nat.le_add_right _ _)] at ok
    let k := circuitDepth n
    let t := tau.map Word.ofField
    let q := mxValue blocks
    by_cases same : bound W t (extend y) 0 = bound W t (row k q (extend x)) 0
    · by_cases diff : ∃ i : Fin m, y i ≠ mxForward m blocks x i
      · obtain ⟨i, ne⟩ := diff
        right
        refine Or.inl (rowSound _ _ _ same i.val ?_ ?_)
        · rw [show t.length = circuitDepth m from ht]
          exact Nat.lt_of_lt_of_le i.isLt (circuitDepth_fits m)
        · simp only [extend, i.isLt, ↓reduceDIte]
          intro e
          apply ne
          rw [← Word.toField_ofField (y i), e]
          rfl
      · left
        exact funext fun i => Decidable.of_not_not fun ne => diff ⟨i, ne⟩
    · right
      refine Or.inr (checkSound _ _ _ _ _ _ _ ok ?_)
      rw [(W).one_mul, initial]
      exact fun eq => same (cancel _ _ _ (scale_ne _) eq)

private theorem checkDense (rs : List (Word × Word)) (gain : Word)
    (past : List Word) (q x : Nat → Word) :
    check (bound W (rs.map Prod.snd) (bound W past q) 0)
      (bound W (rs.map Prod.snd) (bound W past x) 0) (rs.map Prod.fst) (rs.map Prod.snd)
      gain ((W).mul gain (bound W (rs.map Prod.fst)
        (fun i => (W).mul (bound W past q i) (bound W past x i)) 0))
      (denseFrom W rs gain past q (some x)).messages = true := by
  induction rs generalizing gain past with
  | nil =>
    simp only [denseFrom, dense, denseLoop, List.map_nil, List.reverse_nil,
      check, bound_nil, decide_eq_true_eq]
  | cons pair rs ih =>
    obtain ⟨w,c⟩ := pair
    rw [dense_one]
    simp only [Option.map_some, prepend, List.map_cons, check, Bool.and_eq_true,
      decide_eq_true_eq, splitEndpoints, splitClaim, evalCons, true_and]
    have next (f : Nat → Word) : bound W (past ++ [c]) f = foldPair (bound W past f) c :=
      funext fun _ => bound_snoc _ _ _ _ _
    have h := ih (advanceGain W gain w c) (past ++ [c])
    rw [next q, next x] at h
    exact h

private theorem checkPacked (blocks : Array OcpMxBlock17) (ws cs : List Word)
    (x : Nat → Word) (cut : Nat) (len : ws.length = cs.length) :
    check (bound W cs (mxValue blocks) 0) (bound W cs x 0) ws cs (W).one
      (bound W ws (fun i => (W).mul (mxValue blocks i) (x i)) 0)
      (proveMx blocks (ws.zip cs) (some x) cut).messages = true := by
  have unzip (l r : List Word) (h : l.length = r.length) :
      (l.zip r).map Prod.fst = l ∧ (l.zip r).map Prod.snd = r := by
    induction l generalizing r with
    | nil => cases r <;> simp_all
    | cons a l ih =>
      cases r with
      | nil => cases h
      | cons b r =>
        obtain ⟨e, f⟩ := ih r (Nat.succ.inj h)
        simp only [List.zip_cons_cons, List.map_cons, e, f, and_self]
  obtain ⟨e, f⟩ := unzip ws cs len
  have h := checkDense (ws.zip cs) (W).one [] (mxValue blocks) x
  have emp (q : Nat → Word) : bound W [] q = q := funext fun _ => bound_nil _ _ _
  rw [emp, emp, e, f, (W).one_mul] at h
  rw [proveMx_eq_from]
  exact h

/-- Correct openings and zero-padded extra rows suffice for acceptance, at
every streaming cut and for every challenge sequence of the specified length. -/
theorem verifyMxLinear_complete (oracle : MxOracle) (root : Digest384)
    (blocks : Array OcpMxBlock17) (x : Fin n → Fp61) (tau coins : List Fp61) (cut : Nat)
    (ht : tau.length = circuitDepth m)
    (hc : coins.length = circuitDepth n + circuitDepth m)
    (pad : ∀ i, m ≤ i → i < 2^circuitDepth m →
      ∀ j < 2^circuitDepth n, mxValue blocks (i*2^circuitDepth n+j) = Word.zero)
    (opened : oracle root (coins.map Word.ofField) =
      some (bound W (coins.map Word.ofField) (mxValue blocks) 0)) :
    verifyMxLinear oracle root x (mxForward m blocks x) tau coins
      (proveMxLinear blocks x tau coins cut) = true := by
  let k := circuitDepth n
  let t := tau.map Word.ofField
  let cs := coins.map Word.ofField
  have lt : t.length = circuitDepth m := (List.length_map _).trans ht
  have lc : cs.length = k + circuitDepth m := (List.length_map _).trans hc
  have eq : bound W t (extend (mxForward m blocks x)) 0 =
      bound W t (row k (mxValue blocks) (extend x)) 0 := by
    simp only [bound, reduceN_eq, Nat.zero_mul, Nat.zero_add, lt]
    apply sumRange_congr
    intro i hi
    apply congrArg ((W).mul _)
    rw [extend]
    split
    · apply Word.toField_inj
      rw [Word.toField_ofField]
      rfl
    · rename_i h
      have hz (l : Nat) (le : l ≤ 2^k) :
          (W).zero = sumRange W (fun j => (W).mul (mxValue blocks (i*2^k+j)) (extend x j)) l := by
        induction l with
        | zero => rfl
        | succ l ih =>
          rw [sumRange, ← ih (Nat.le_of_succ_le le), pad i (Nat.le_of_not_lt h) hi l le,
            (W).zero_add]
          exact ((W).zero_mul _).symm
      exact hz _ (Nat.le_refl _)
  have len : (weights k t).length = cs.length := by
    rw [weights, List.length_append, List.length_replicate, lt, lc]
  have honest := checkPacked blocks _ _ (fun i => extend x (i % 2^k)) cut len
  rw [initial] at honest
  simp only [verifyMxLinear, replay_eq, opened, List.length_map, ht, hc, decide_true, Bool.true_and]
  rw [inputClaim x _ (by rw [List.length_map, hc]; exact Nat.le_add_right _ _), eq]
  exact honest

open Aurora.Proof.PresSquares

namespace Mx

private theorem draws (coins : List Fp61) (n : Nat) :
    coinDraws coins (n+1) =
      coins.flatMap (fun c => (coinDraws coins n).map (c :: ·)) := by
  unfold coinDraws
  rw [List.ofFn, Fin.foldr_succ, List.foldr_cons]
  rfl

private theorem tapeLen (coins : List Fp61) (n : Nat) (cs : List Fp61)
    (h : cs ∈ coinDraws coins n) : cs.length = n := by
  induction n generalizing cs with
  | zero =>
    change cs ∈ [[]] at h
    rw [List.mem_singleton.mp h]
    rfl
  | succ n ih =>
    rw [draws] at h
    obtain ⟨c, _, ht⟩ := List.mem_flatMap.mp h
    obtain ⟨ts, mem, rfl⟩ := List.mem_map.mp ht
    exact congrArg Nat.succ (ih ts mem)

private theorem firstDraw (coins : List Fp61) (nd : coins.Nodup) (n a b : Nat)
    (test : List Fp61 → Bool) (hit : Word → Prop)
    (limit : ∀ xs : List Word, xs.Nodup → (∀ c ∈ xs, hit c) → xs.length ≤ a)
    (rest : ∀ c ∈ coins, ¬ hit (Word.ofField c) →
      ((coinDraws coins n).filter (fun xs => test (c :: xs))).length * coins.length ≤
        b * (coinDraws coins n).length) :
    ((coinDraws coins (n+1)).filter test).length * coins.length ≤
      (a+b) * (coinDraws coins (n+1)).length := by
  let tails := coinDraws coins n
  let bad := fun c => decide (b * tails.length <
    (tails.filter (fun xs => test (c :: xs))).length * coins.length)
  have bound : (coins.filter bad).length ≤ a := by
    have inj : ∀ x y : Fp61, Word.ofField x = Word.ofField y → x = y := by
      intro x y e
      rw [← Word.toField_ofField x, ← Word.toField_ofField y, e]
    rw [← List.length_map (f := Word.ofField)]
    apply limit
    · rw [List.Nodup, List.pairwise_map]
      exact (nd.filter bad).imp (fun h e => h (inj _ _ e))
    · intro w hw
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
      apply Classical.byContradiction; intro h
      exact Nat.not_lt_of_ge (rest c (List.mem_filter.mp hc).1 h) (of_decide_eq_true (List.mem_filter.mp hc).2)
  have rows (xs : List Fp61) :
      let rows := xs.flatMap (fun c => tails.map (c :: ·))
      rows.length = xs.length * tails.length ∧
      (rows.filter test).length = countPairs xs tails (fun c ts => test (c :: ts)) := by
    induction xs with
    | nil => exact ⟨(Nat.zero_mul _).symm, rfl⟩
    | cons c cs ih =>
      constructor
      · rw [List.flatMap_cons, List.length_append, List.length_map, ih.1,
          List.length_cons, Nat.succ_mul, Nat.add_comm]
      · rw [List.flatMap_cons, List.filter_append, List.length_append, ih.2,
          List.filter_map, List.length_map, countPairs, countPairs, List.flatMap_cons,
          List.length_append]
        rfl
  rw [draws, (rows coins).2, (rows coins).1]
  exact conditional_count_rows coins tails bad (fun c ts => test (c :: ts))
    coins.length a b (Nat.mul_le_mul_right _ bound)
    (fun _ _ h => Nat.le_of_not_lt (of_decide_eq_false h))

private theorem rowCount (coins : List Fp61) (nd : coins.Nodup)
    (n : Nat) (f g : Nat → Word) (test : List Fp61 → Bool)
    (h : ∀ ts ∈ coinDraws coins n, test ts = true → RowBad (ts.map Word.ofField) f g) :
    ((coinDraws coins n).filter test).length * coins.length ≤ n * (coinDraws coins n).length := by
  induction n generalizing f g test with
  | zero =>
    have no : test [] ≠ true := h [] List.mem_cons_self
    change ([([] : List Fp61)].filter test).length * _ ≤ _
    rw [List.filter_cons_of_neg no, List.filter_nil, List.length_nil, Nat.zero_mul]
    exact Nat.zero_le _
  | succ n ih =>
    apply Nat.le_trans (firstDraw coins nd n 1 n test (RowHit n f g) (rowHit_le n f g) ?_)
    · simp only [Nat.add_comm 1, Nat.le_refl]
    intro c mem good
    apply ih (foldPair f (Word.ofField c)) (foldPair g (Word.ofField c))
    intro ts ht ok
    have hx := h (c :: ts) (by
      rw [draws]
      exact List.mem_flatMap.mpr ⟨c, mem, List.mem_map.mpr ⟨ts, ht, rfl⟩⟩) ok
    rw [List.map_cons, RowBad, List.length_map, tapeLen coins n ts ht] at hx
    exact hx.resolve_left good

/-- A prover may depend on all earlier field challenges, but the coefficient
tuple must precede its own coin. -/
@[expose] def play : (List Fp61 → RoundPoly Word) → List Fp61 → MxLinearProof
  | _, [] => []
  | send, c :: cs => send [] :: play (fun p => send (c :: p)) cs

private theorem roundCount (coins : List Fp61) (nd : coins.Nodup)
    (ws : List Word) (gain : Word) (q x : Nat → Word)
    (send : List Fp61 → RoundPoly Word) (test : List Fp61 → Bool)
    (h : ∀ cs ∈ coinDraws coins ws.length, test cs = true →
      RoundBad ws (cs.map Word.ofField) gain q x (play send cs)) :
    ((coinDraws coins ws.length).filter test).length * coins.length ≤
      (3 * ws.length) * (coinDraws coins ws.length).length := by
  induction ws generalizing gain q x send test with
  | nil =>
    have no : test [] ≠ true := h [] List.mem_cons_self
    change ([([] : List Fp61)].filter test).length * _ ≤ _
    rw [List.filter_cons_of_neg no, List.filter_nil, List.length_nil, Nat.zero_mul]
    exact Nat.zero_le _
  | cons w ws ih =>
    let g := roundPolyMaterialized W gain w ws q (some x)
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm (3 * ws.length)]
    apply firstDraw coins nd ws.length 3 (3*ws.length) test
      (RoundHit (send []) g) (roundHit_le _ _)
    intro c mem good
    apply ih (advanceGain W gain w (Word.ofField c)) (foldPair q (Word.ofField c))
      (foldPair x (Word.ofField c)) (fun p => send (c :: p))
    intro cs hc ok
    have hx := h (c :: cs) (by
      rw [List.length_cons, draws]
      exact List.mem_flatMap.mpr ⟨c, mem, List.mem_map.mpr ⟨cs,hc,rfl⟩⟩) ok
    rw [List.map_cons, play, RoundBad] at hx
    exact hx.resolve_left good

end Mx

/-- Finite adaptive public-coin soundness. Even the projection proof strategy
can be chosen after seeing every row challenge. This count assumes independent
uniform field draws and an authenticated opening oracle. -/
theorem verifyMxLinear_rbr (oracle : MxOracle) (root : Digest384)
    (blocks : Array OcpMxBlock17) (x : Fin n → Fp61) (y : Fin m → Fp61)
    (auth : MxBound oracle root blocks m n) (wrong : y ≠ mxForward m blocks x)
    (send : List Fp61 → List Fp61 → RoundPoly Word)
    (coins : List Fp61) (nd : coins.Nodup) :
    let ts := coinDraws coins (circuitDepth m)
    let cs := coinDraws coins (circuitDepth n + circuitDepth m)
    countPairs ts cs (fun t c => verifyMxLinear oracle root x y t c (Mx.play (send t) c)) *
      coins.length ≤ (circuitDepth m + 3 * (circuitDepth n + circuitDepth m)) *
        (ts.length * cs.length) := by
  let k := circuitDepth n
  let r := circuitDepth m
  let cs := coinDraws coins (k+r)
  let test := fun t c => verifyMxLinear oracle root x y t c (Mx.play (send t) c)
  let expensive := fun t => decide ((3*(k+r)) * cs.length < (cs.filter (test t)).length * coins.length)
  apply conditional_count_rows _ _ expensive
  · apply Mx.rowCount coins nd r (extend y) (row k (mxValue blocks) (extend x))
    intro t ht high
    apply Classical.byContradiction
    intro good
    let ws := weights k (t.map Word.ofField)
    have len : ws.length = k+r := by
      simp only [ws, weights, List.length_append, List.length_replicate, List.length_map, Mx.tapeLen coins r t ht]
    apply Nat.not_lt_of_ge _ (of_decide_eq_true high)
    have bound := Mx.roundCount coins nd ws (W).one (mxValue blocks)
      (fun i => extend x (i%2^k)) (send t) (test t) (fun c _ ok =>
        ((verifyMxLinear_sound oracle root blocks x y t c _ auth ok).resolve_left wrong).resolve_left good)
    rw [len] at bound
    exact bound
  · intro t _ h
    exact Nat.le_of_not_lt (of_decide_eq_false h)

/-- Transpose action on an arbitrary outgoing demand. Only the specification
and prover have access to this function. -/
@[expose] def mxPullback (n : Nat) (blocks : Array OcpMxBlock17)
    (alpha : Fin m → Fp61) (j : Nat) : Word :=
  sumRange W (fun i => (W).mul (extend alpha i)
    (mxValue blocks (i * 2^circuitDepth n + j))) m

/-- The checked output supports all subsequent coterm demands, even if
consumers choose them after seeing the proof. Zero extension of the input
annihilates the unused columns. -/
theorem verifyMxLinear_pullback (oracle : MxOracle) (root : Digest384)
    (blocks : Array OcpMxBlock17) (x : Fin n → Fp61) (y alpha : Fin m → Fp61)
    (tau coins : List Fp61) (proof : MxLinearProof)
    (auth : MxBound oracle root blocks m n)
    (ok : verifyMxLinear oracle root x y tau coins proof = true) :
    sumRange W (fun i => (W).mul (extend alpha i) (extend y i)) m =
      sumRange W (fun j => (W).mul (mxPullback n blocks alpha j) (extend x j))
        (2^circuitDepth n) ∨ MxBad blocks x y tau coins proof := by
  rcases verifyMxLinear_sound _ _ _ _ _ _ _ _ auth ok with rfl | bad
  · left
    let f := fun i j => (W).mul ((W).mul (extend alpha i)
        (mxValue blocks (i * 2^circuitDepth n + j))) (extend x j)
    refine Eq.trans ?_ ((sum_swap W m (2^circuitDepth n) f).trans ?_)
    · apply sumRange_congr
      intro i hi
      have e : extend (mxForward m blocks x) i =
          row (circuitDepth n) (mxValue blocks) (extend x) i := by
        simp only [extend, hi, ↓reduceDIte]
        apply Word.toField_inj
        rw [Word.toField_ofField]
        rfl
      rw [e, row, sum_scale]
      apply sumRange_congr
      intro j _
      exact ((W).mul_assoc _ _ _).symm
    · apply sumRange_congr
      intro j _
      rw [mxPullback, (W).mul_comm _ (extend x j), sum_scale]
      apply sumRange_congr
      intro i _
      exact (W).mul_comm _ _
  · exact .inr bad

/-- A row with its only error in the odd slot survives the draw zero. -/
theorem mxRowCollision_witness :
    ∃ f g, RowHit 0 f g Word.zero ∧ RowBad [Word.zero] f g := by
  let f := fun i : Nat => if i = 1 then Word.one else Word.zero
  let g := fun _ : Nat => Word.zero
  have hit : RowHit 0 f g Word.zero := by
    refine ⟨⟨1, by decide, by decide⟩, ?_⟩
    intro i hi
    rw [show i = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)]
    rw [foldPair, foldPair, show Word.zero = (W).zero from rfl, atZero, atZero]
    rfl
  exact ⟨f, g, hit, Or.inl hit⟩

/-- The forged linear polynomial t and the honest zero cubic agree at
zero despite different endpoint sums. -/
theorem mxRoundCollision_witness :
    ∃ g q x, RoundHit g (roundPolyMaterialized W Word.one Word.one [] q (some x)) Word.zero ∧
      RoundBad [Word.one] [Word.zero] Word.one q x [g] := by
  let g : RoundPoly Word := ⟨Word.zero, Word.one, Word.zero, Word.zero⟩
  let q := fun _ : Nat => Word.zero
  have hit : RoundHit g (roundPolyMaterialized W Word.one Word.one [] q (some q)) Word.zero := by
    constructor
    · rw [splitEndpoints, evalCons, bound_nil]
      decide
    · rw [splitClaim, bound_nil]
      decide
  exact ⟨g, q, q, hit, Or.inl hit⟩

/-- A two-by-two unit-weight matrix with all openings available. -/
theorem mxBound_witness :
    ∃ oracle root blocks, MxBound oracle root blocks 2 2 ∧
      (∀ cs, (oracle root cs).isSome = true) := by
  let b := uniformBlock 0x22 127
  refine ⟨fun _ cs => some (bound W cs (mxValue #[b]) 0), default, #[b],
    ⟨by decide, ?_, ?_⟩, fun _ => rfl⟩
  · intro a ha
    have e : a = b := by simpa using ha
    rw [e]
    decide
  · intro _ _ _ hv
    exact (Option.some.inj hv).symm

end Aurora.Proof.SableMoeBlock
