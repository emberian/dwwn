module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.ScalableWhirBench
public import Aurora.Proof.JaggedPcsReduction
public import Aurora.Exec.CircuitFS
public import Aurora.Exec.CircuitField

/-!
# One packed opening for a jagged batch

Following Hemo et al. §3, reduce the public sparse claim to a single packed
evaluation. Each pair of Gruen coefficients is absorbed before sampling its
coordinate. The proof carries neither the challenges nor an opening point.
The reduction isolates a false-to-true prefix transition on the actual
Fiat–Shamir transcript and delegates the packed evaluation to WHIR.
-/
set_option autoImplicit false
public section

namespace Aurora.Exec.JaggedOpening

open Aurora.Prelude Aurora.Proof Aurora.Proof.MBP Aurora.Proof.JaggedLayout
open Aurora.Proof.JaggedPcsReduction Aurora.Proof.JaggedRound Aurora.Proof.PresSquares
open Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W Tab)

variable {m : Nat}

private theorem mix_eq (x a b : W) :
    Scaled.mix x a b = gf192RingModel.add
      (gf192RingModel.mul (gf192RingModel.eq1 x false) a)
      (gf192RingModel.mul (gf192RingModel.eq1 x true) b) := by
  let C := gf192RingModel
  change C.add a (C.mul x (C.add a b)) =
    C.add (C.mul (C.add C.one x) a) (C.mul x b)
  rw [C.left_distrib, C.right_distrib, C.one_mul, C.add_assoc]

/-- Removing the low variable of the executable table fixes bit 0 of
the Boolean cube. In particular the odd entry is the evaluation at 1. -/
theorem asCube_bind (m : Nat) (f : Tab) (x : W) :
    asCube m (Scaled.bind x f) = bindFirst gf192RingModel (asCube (m + 1) f) x := by
  funext y
  simp only [asCube, Scaled.bind, bindFirst, toNatBits, headFin, consFin, Bool.false_eq_true,
    ↓reduceIte, Nat.zero_add, Nat.add_comm 1, mix_eq]
  rfl

/-- Equality at every extension-field point, in little-endian coordinate order. -/
theorem mle_eq (f : Tab) (z : Fin m → W) :
    Scaled.mle (List.ofFn z) f = MBP.mle gf192RingModel (asCube m f) z := by
  induction m generalizing f with
  | zero =>
    rw [List.ofFn_zero, Scaled.mle, mle_eq_cubeSum1, cubeSum1, eqBasis, gf192RingModel.one_mul]
    rfl
  | succ m ih =>
    rw [List.ofFn_succ, ← Scaled.mle_bind, ih, asCube_bind, mle_bindFirst]
    exact congrArg (MBP.mle gf192RingModel (asCube (m + 1) f)) (consFin_eta z)

@[expose] def openingPoint (m : Nat) (tr : Transcript W) : Array W :=
  (List.ofFn (point gf192RingModel (m := m) tr)).toArray

theorem openingPoint_size (m : Nat) (tr : Transcript W) : (openingPoint m tr).size = m := by
  rw [openingPoint, List.size_toArray, List.length_ofFn]

open Aurora.Exec.CircuitFS (step sample)
open Aurora.Exec.Scaled (limbs)

/-- Variable-length little-endian 63-bit chunks. The continuation bit keeps
arbitrary natural segment identifiers and layout parameters unambiguous. -/
@[expose] def natWords (n : Nat) : List UInt64 :=
  if h : n < 2^63 then [UInt64.ofNat n]
  else UInt64.ofNat (2^63 + n % 2^63) :: natWords (n / 2^63)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

/-- No encoding is a prefix of another. A natural followed by arbitrary
words is read back with its exact remainder. -/
theorem natWords_append_inj : ∀ (a b : Nat) (xs ys : List UInt64),
    natWords a ++ xs = natWords b ++ ys → a = b ∧ xs = ys := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
    intro b xs ys h
    rw [natWords.eq_def a, natWords.eq_def b] at h
    by_cases ha : a < 2^63 <;> by_cases hb : b < 2^63
    · simp only [dif_pos ha, dif_pos hb, List.cons_append, List.nil_append, List.cons.injEq] at h
      have word := congrArg UInt64.toNat h.1
      rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat'] at word
      exact ⟨by omega, h.2⟩
    · simp only [dif_pos ha, dif_neg hb, List.cons_append, List.nil_append, List.cons.injEq] at h
      have word := congrArg UInt64.toNat h.1
      rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat'] at word
      omega
    · simp only [dif_neg ha, dif_pos hb, List.cons_append, List.nil_append, List.cons.injEq] at h
      have word := congrArg UInt64.toNat h.1
      rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat'] at word
      omega
    · simp only [dif_neg ha, dif_neg hb, List.cons_append, List.cons.injEq] at h
      have word := congrArg UInt64.toNat h.1
      rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat'] at word
      obtain ⟨high, rest⟩ := ih (a / 2^63) (Nat.div_lt_self (by omega) (by decide)) _ _ _ h.2
      exact ⟨by omega, rest⟩

theorem natWords_injective {a b : Nat} (h : natWords a = natWords b) : a = b :=
  (natWords_append_inj a b [] [] (by rw [List.append_nil, List.append_nil]; exact h)).1

/-- Bind the backend, root, query policy, sparse statement and every public
layout and weight input, in the order used by the planner. -/
@[expose] def initial (mode : UInt64) (q : Nat) (root : Digest384)
    (specs : List JaggedSegmentSpec) (r : Nat → Fin m → W) (γ : Nat → W) (s : W) : Digest384 :=
  step root 0x4a414749 ([mode] ++ natWords m ++ natWords q ++ limbs s ++ natWords specs.length ++
    specs.flatMap fun p => natWords p.segId ++ natWords p.live ++ natWords p.alignShift ++
      limbs (γ p.segId) ++ (List.ofFn (r p.segId)).flatMap limbs)

@[expose] def nextRound (seed : Digest384) (msg : W × W) :=
  step seed 0x4a414752 (limbs msg.1 ++ limbs msg.2)

@[expose] def replay : Digest384 → List (W × W) → Transcript W
  | _, [] => []
  | seed, msg :: ms =>
    let st := nextRound seed msg
    (msg, sample st) :: replay st ms

/-- At any split of the transcript (including an RBR transition), the
recorded challenge is the squeeze after absorbing that very message. -/
theorem replay_at (seed : Digest384) (ms : List (W × W)) (p : Transcript W)
    (msg : W × W) (x : W) (rest : Transcript W)
    (e : replay seed ms = p ++ (msg,x) :: rest) :
    x = sample (nextRound ((p.map Prod.fst).foldl nextRound seed) msg) := by
  induction p generalizing seed ms with
  | nil =>
    cases ms with
    | nil => cases e
    | cons a ms =>
      simp only [replay, List.nil_append, List.cons.injEq, Prod.mk.injEq] at e
      exact e.1.2.symm.trans (congrArg (fun b => sample (nextRound seed b)) e.1.1)
  | cons a p ih =>
    cases ms with
    | nil => cases e
    | cons b ms =>
      simp only [replay, List.cons_append, List.cons.injEq] at e
      rw [List.map_cons, List.foldl_cons, ← e.1]
      exact ih _ _ e.2

@[expose] def sendRounds (send : Transcript W → W × W) :
    Nat → Digest384 → Transcript W → List (W × W)
  | 0, _, _ => []
  | n+1, seed, p =>
    let msg := send p
    let st := nextRound seed msg
    msg :: sendRounds send n st (p ++ [(msg, sample st)])

private theorem replay_send (send : Transcript W → W × W) (n : Nat) (seed : Digest384)
    (p : Transcript W) :
    let tr := replay seed (sendRounds send n seed p)
    tr.length = n ∧ playFrom send p (tr.map Prod.snd) = p ++ tr := by
  induction n generalizing seed p with
  | zero => simp only [sendRounds, replay, List.length_nil, List.map_nil, playFrom_nil,
      List.append_nil, and_self]
  | succ n ih =>
    obtain ⟨len, eq⟩ := ih (nextRound seed (send p))
      (p ++ [(send p,sample (nextRound seed (send p)))])
    simp only [sendRounds, replay, List.length_cons, len, List.map_cons, playFrom_cons,
      eq, List.append_assoc, List.cons_append, List.nil_append, and_self]

/-- Both layouts run the same product prover against their Boolean weights. -/
@[expose] def productRounds (m : Nat) (seed : Digest384) (t : SoA3GF192) (weight : Tab) :=
  sendRounds (honest gf192RingModel (asCube m (soa3Get t)) (asCube m weight)) m seed []

@[expose] def proveRounds (seed : Digest384) (t : SoA3GF192) (ps : List PlacedSegment)
    (r : Nat → Fin m → W) (γ : Nat → W) :=
  productRounds m seed t (batchWeight gf192RingModel ps r γ)

private theorem product_complete (seed : Digest384) (t : SoA3GF192) (weight : Tab)
    (fast : (Fin m → W) → W) (eq : ∀ z, fast z = MBP.mle gf192RingModel (asCube m weight) z)
    (s : W) (hs : s = productSum gf192RingModel (asCube m (soa3Get t)) (asCube m weight)) :
    let tr := replay seed (productRounds m seed t weight)
    checkProduct gf192RingModel s fast tr (Scaled.mle (openingPoint m tr).toList (soa3Get t)) = true := by
  intro tr
  let send := honest gf192RingModel (asCube m (soa3Get t)) (asCube m weight)
  have h : tr.length = m ∧ play send (tr.map Prod.snd) = tr := replay_send send m seed []
  rw [hs, openingPoint, List.toList_toArray, mle_eq, ← h.2]
  exact jaggedPcs_sumcheck_complete gf192RingModel _ _ _ eq (tr.map Prod.snd)
    ((List.length_map _).trans h.1)

@[expose] def checkReduction (specs : List JaggedSegmentSpec) (r : Nat → Fin m → W)
    (γ : Nat → W) (s : W) (tr : Transcript W) (a : W) : Bool :=
  match planJaggedSegments m specs with
  | none => false
  | some ps => checkProduct gf192RingModel s (jaggedWeightFast gf192RingModel ps r γ) tr a

variable {specs : List JaggedSegmentSpec} {ps : List PlacedSegment}

theorem checkReduction_complete (hplan : planJaggedSegments m specs = some ps)
    (seed : Digest384) (t : SoA3GF192) (r : Nat → Fin m → W) (γ : Nat → W) :
    let tr := replay seed (proveRounds seed t ps r γ)
    let s := sparseClaim gf192RingModel ps (soa3Get t) r γ
    checkReduction specs r γ s tr (Scaled.mle (openingPoint m tr).toList (soa3Get t)) = true := by
  intro tr s
  rw [checkReduction, hplan]
  exact product_complete seed t (batchWeight gf192RingModel ps r γ) _
    (jagged_weight_fast_eq_mle gf192RingModel hplan r γ) s
    (sparseClaim_eq_productSum gf192RingModel hplan (soa3Get t) r γ)

/-- A false prefix claim becomes correct at one specific coordinate of
the replayed proof. The two polynomials are fixed before that draw. -/
@[expose] def RbrBadEvent (f g : Table W m) (s : W) (tr : Transcript W) : Prop :=
  ∃ (p : Transcript W) (msg : W × W) (x : W) (rest : Transcript W),
    tr = p ++ (msg,x) :: rest ∧ p.length < m ∧
    residual gf192RingModel f g p ≠ claim gf192RingModel s p ∧
    residual gf192RingModel f g (p ++ [(msg,x)]) = claim gf192RingModel s (p ++ [(msg,x)])

/-- At most two distinct challenges can realize this transition for any
fixed prefix and message. No distributional assumption on Keccak is made. -/
theorem bad_challenges_le (f g : Table W m) (s : W)
    (p : Transcript W) (msg : W × W) (lt : p.length < m)
    (wrong : residual gf192RingModel f g p ≠ claim gf192RingModel s p)
    (xs : List W) (nd : xs.Nodup) :
    (xs.filter fun x => decide (residual gf192RingModel f g (p ++ [(msg,x)]) =
      claim gf192RingModel s (p ++ [(msg,x)]))).length ≤ 2 := by
  let ghost := productGhost gf192RingModel Circuit384.gf192_cancel f g (MBP.mle gf192RingModel g) (fun _ => rfl)
  exact ghost.flip_bound s p msg lt wrong
    (xs.filter fun x => decide (residual gf192RingModel f g (p ++ [(msg,x)]) =
      claim gf192RingModel s (p ++ [(msg,x)]))) ((nodup_iff _).mpr (nd.filter _))
    (fun _ hx hn => by
      apply hn
      change residual gf192RingModel f g _ = claim gf192RingModel s _
      exact of_decide_eq_true (List.mem_filter.mp hx).2)

private theorem find_transition (f g : Table W m) (s : W) (p tr : Transcript W)
    (len : (p ++ tr).length = m)
    (wrong : residual gf192RingModel f g p ≠ claim gf192RingModel s p)
    (live : residual gf192RingModel f g (p ++ tr) = claim gf192RingModel s (p ++ tr)) :
    RbrBadEvent f g s (p ++ tr) := by
  induction tr generalizing p with
  | nil => rw [List.append_nil] at live; exact False.elim (wrong live)
  | cons mc rest ih =>
    obtain ⟨msg,x⟩ := mc
    by_cases h : residual gf192RingModel f g (p ++ [(msg,x)]) =
        claim gf192RingModel s (p ++ [(msg,x)])
    · rw [List.length_append, List.length_cons] at len
      exact ⟨p,msg,x,rest,rfl,by omega,wrong,h⟩
    · have eq : (p ++ [(msg,x)]) ++ rest = p ++ (msg,x) :: rest := by
        rw [List.append_assoc]; rfl
      rw [← eq] at len live ⊢
      exact ih _ len h live

@[expose] def jaggedBad (ps : List PlacedSegment) (t : SoA3GF192)
    (r : Nat → Fin m → W) (γ : Nat → W) (s : W) (tr : Transcript W) :=
  RbrBadEvent (asCube m (soa3Get t)) (asCube m (batchWeight gf192RingModel ps r γ)) s tr

private theorem product_sound (t : SoA3GF192) (weight : Tab) (fast : (Fin m → W) → W)
    (eq : ∀ z, fast z = MBP.mle gf192RingModel (asCube m weight) z)
    (s : W) (tr : Transcript W)
    (ok : checkProduct gf192RingModel s fast tr (Scaled.mle (openingPoint m tr).toList (soa3Get t)) = true) :
    productSum gf192RingModel (asCube m (soa3Get t)) (asCube m weight) = s ∨
      RbrBadEvent (asCube m (soa3Get t)) (asCube m weight) s tr := by
  rw [openingPoint, List.toList_toArray, mle_eq] at ok
  simp only [checkProduct, decide_eq_true_eq, eq] at ok
  by_cases same : productSum gf192RingModel (asCube m (soa3Get t)) (asCube m weight) = s
  · exact .inl same
  · refine .inr (find_transition _ _ _ [] tr ok.1 ?_ ?_)
    · rw [residual]; exact same
    · rw [List.nil_append, residual_final _ _ _ _ ok.1]
      exact ok.2

theorem checkReduction_sound (hplan : planJaggedSegments m specs = some ps)
    (t : SoA3GF192) (r : Nat → Fin m → W) (γ : Nat → W) (s : W) (tr : Transcript W)
    (ok : checkReduction specs r γ s tr (Scaled.mle (openingPoint m tr).toList (soa3Get t)) = true) :
    sparseClaim gf192RingModel ps (soa3Get t) r γ = s ∨ jaggedBad ps t r γ s tr := by
  rw [checkReduction, hplan] at ok
  rw [sparseClaim_eq_productSum gf192RingModel hplan]
  exact product_sound t (batchWeight gf192RingModel ps r γ) _
    (jagged_weight_fast_eq_mle gf192RingModel hplan r γ) s tr ok

/-! ## Packed commitment backends -/

structure Proof (P : Type) where
  messages : List (W × W)
  opening : P

/-- Only the prover evaluates the packed table. The public root is also
the first chaining value of the reduction, with backend-specific framing. -/
@[expose] def proveWith {P : Type} (mode : UInt64) (q : Nat) (root : Digest384)
    (t : SoA3GF192) (specs : List JaggedSegmentSpec) (r : Nat → Fin m → W) (γ : Nat → W)
    (openAt : Array W → P) : Proof P :=
  let ps := (planJaggedSegments m specs).getD []
  let s := sparseClaim gf192RingModel ps (soa3Get t) r γ
  let seed := initial mode q root specs r γ s
  let ms := proveRounds seed t ps r γ
  ⟨ms, openAt (openingPoint m (replay seed ms))⟩

@[expose] def proveJaggedGentle384 (q : Nat) (t : SoA3GF192)
    (specs : List JaggedSegmentSpec) (r : Nat → Fin m → W) (γ : Nat → W) :=
  let pre := commitGentleWhirScaled m t
  proveWith 1 q pre.root t specs r γ (proveGentleWhirOnline m q pre)

@[expose] def proveJaggedLift384 (q : Nat) (t : SoA3GF192)
    (specs : List JaggedSegmentSpec) (r : Nat → Fin m → W) (γ : Nat → W) :=
  let pre := preLiftWhirOffline8 m t
  proveWith 8 q pre.root t specs r γ (proveLiftWhirOnline8 m q pre)

@[expose] def verifyJaggedGentle384 (q : Nat) (root : Digest384)
    (specs : List JaggedSegmentSpec) (r : Nat → Fin m → W) (γ : Nat → W)
    (s : W) (p : Proof ScalableWhirProof) : Bool :=
  p.messages.length == m &&
    let tr := replay (initial 1 q root specs r γ s) p.messages
    checkReduction specs r γ s tr p.opening.value &&
      verifyGentleWhirScaled m q root (openingPoint m tr) p.opening.value p.opening

@[expose] def verifyJaggedLift384 (q : Nat) (root : Digest384)
    (specs : List JaggedSegmentSpec) (r : Nat → Fin m → W) (γ : Nat → W)
    (s : W) (p : Proof LiftWhirProof) : Bool :=
  p.messages.length == m &&
    let tr := replay (initial 8 q root specs r γ s) p.messages
    checkReduction specs r γ s tr p.opening.value &&
      verifyLiftWhirOnline8 m q root (openingPoint m tr) p.opening.value p.opening

private theorem productRounds_length (m : Nat) (seed : Digest384) (t : SoA3GF192) (weight : Tab) :
    (productRounds m seed t weight).length = m := by
  suffices ∀ (n : Nat) (st : Digest384) (p : Transcript W) (send : Transcript W → W × W),
      (sendRounds send n st p).length = n by exact this _ _ _ _
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih => intros; rw [sendRounds, List.length_cons, ih]

theorem proveRounds_length (seed : Digest384) (t : SoA3GF192) (ps : List PlacedSegment)
    (r : Nat → Fin m → W) (γ : Nat → W) : (proveRounds seed t ps r γ).length = m :=
  productRounds_length _ _ _ _

theorem verifyGentle_complete (q : Nat) (hplan : planJaggedSegments m specs = some ps)
    (t : SoA3GF192) (r : Nat → Fin m → W) (γ : Nat → W)
    (lo : 10 ≤ m) (hi : m ≤ 18) (hq : 0 < q) (cap : q ≤ 65536) :
    verifyJaggedGentle384 q (commitGentleWhirScaled m t).root specs r γ
      (sparseClaim gf192RingModel ps (soa3Get t) r γ) (proveJaggedGentle384 q t specs r γ) = true := by
  let seed := initial 1 q (commitGentleWhirScaled m t).root specs r γ
    (sparseClaim gf192RingModel ps (soa3Get t) r γ)
  let tr := replay seed (proveRounds seed t ps r γ)
  let pt := openingPoint m tr
  simp only [verifyJaggedGentle384, proveJaggedGentle384, proveWith, hplan, Option.getD_some,
    proveRounds_length, beq_self_eq_true, Bool.true_and]
  exact Bool.and_eq_true_iff.mpr ⟨checkReduction_complete hplan seed t r γ,
    verifyGentleWhirScaled_complete m q t pt lo hi hq cap (openingPoint_size m tr)⟩

theorem verifyLift8_complete (q : Nat) (hplan : planJaggedSegments m specs = some ps)
    (t : SoA3GF192) (r : Nat → Fin m → W) (γ : Nat → W)
    (lo : 10 ≤ m) (hi : m ≤ 18) (hq : 0 < q) (cap : q ≤ 65536) :
    verifyJaggedLift384 q (preLiftWhirOffline8 m t).root specs r γ
      (sparseClaim gf192RingModel ps (soa3Get t) r γ) (proveJaggedLift384 q t specs r γ) = true := by
  let pre := preLiftWhirOffline8 m t
  let seed := initial 8 q pre.root specs r γ (sparseClaim gf192RingModel ps (soa3Get t) r γ)
  let tr := replay seed (proveRounds seed t ps r γ)
  let pt := openingPoint m tr
  have ok := verifyLiftWhirOnline8_complete m q t pt lo hi hq cap (openingPoint_size m tr)
  have value : (proveLiftWhirOnline8 m q pre pt).value = Scaled.mle pt.toList (soa3Get t) := by
    simp only [verifyLiftWhirOnline8, Bool.and_eq_true, beq_iff_eq] at ok
    exact ok.1.1.2
  simp only [verifyJaggedLift384, proveJaggedLift384, proveWith, hplan, Option.getD_some,
    proveRounds_length, beq_self_eq_true, Bool.true_and]
  rw [value]
  exact Bool.and_eq_true_iff.mpr ⟨checkReduction_complete hplan seed t r γ, ok⟩

private theorem compose_events {a b : W} {correct hit bad collision : Prop}
    (bound : a = b ∨ bad ∨ collision) (red : a = b → correct ∨ hit) :
    correct ∨ (hit ∨ bad) ∨ collision :=
  bound.elim (fun h => (red h).imp_right (fun e => .inl (.inl e)))
    (fun h => .inr (h.imp_left Or.inr))

/-- The public planner either fails (which forces rejection) or supplies the
same segments to both the sparse claim and the product sumcheck. -/
private theorem compose_sound (t : SoA3GF192) (r : Nat → Fin m → W) (γ : Nat → W)
    (s : W) (tr : Transcript W) (a : W) {bad collision : Prop}
    (red : checkReduction specs r γ s tr a = true)
    (bound : a = Scaled.mle (openingPoint m tr).toList (soa3Get t) ∨ bad ∨ collision) :
    ∃ ps, planJaggedSegments m specs = some ps ∧
      (sparseClaim gf192RingModel ps (soa3Get t) r γ = s ∨
        (jaggedBad ps t r γ s tr ∨ bad) ∨ collision) := by
  cases plan : planJaggedSegments m specs with
  | none => rw [checkReduction, plan] at red; cases red
  | some ps =>
    refine ⟨ps, rfl, ?_⟩
    refine compose_events bound (fun actual => ?_)
    rw [actual] at red
    exact checkReduction_sound plan t r γ s tr red

/-- Pointed soundness at the caller's table, for every attempted proof.
The WHIR decoder is fixed before sampling the rows of each commitment. -/
theorem verifyJaggedGentle384_sound (q : Nat) (t : SoA3GF192)
    (specs : List JaggedSegmentSpec) (r : Nat → Fin m → W) (γ : Nat → W) (s : W)
    (p : Proof ScalableWhirProof) (decode : Nat → Digest384 → Tab)
    (ok : verifyJaggedGentle384 q (commitGentleWhirScaled m t).root specs r γ s p = true) :
    let tr := replay (initial 1 q (commitGentleWhirScaled m t).root specs r γ s) p.messages
    let pt := openingPoint m tr
    ∃ ps, planJaggedSegments m specs = some ps ∧
      (sparseClaim gf192RingModel ps (soa3Get t) r γ = s ∨
        (jaggedBad ps t r γ s tr ∨ GentleRbrBadEvent m q t pt p.opening.value p.opening decode) ∨
        GentleCollision m q t pt p.opening.value p.opening decode) := by
  intro tr pt
  obtain ⟨red, whir⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2
  exact compose_sound t r γ s tr p.opening.value red
    (verifyGentleWhirScaled_sound m q t pt p.opening.value p.opening decode whir)

theorem verifyJaggedLift384_sound (q : Nat) (t : SoA3GF192)
    (specs : List JaggedSegmentSpec) (r : Nat → Fin m → W) (γ : Nat → W) (s : W)
    (p : Proof LiftWhirProof) (decode : Nat → Digest384 → Tab)
    (ok : verifyJaggedLift384 q (preLiftWhirOffline8 m t).root specs r γ s p = true) :
    let tr := replay (initial 8 q (preLiftWhirOffline8 m t).root specs r γ s) p.messages
    let pt := openingPoint m tr
    ∃ ps, planJaggedSegments m specs = some ps ∧
      (sparseClaim gf192RingModel ps (soa3Get t) r γ = s ∨
        (jaggedBad ps t r γ s tr ∨ LiftRbrBadEvent m q t pt p.opening.value p.opening decode) ∨
        LiftCollision m q t pt p.opening.value p.opening decode) := by
  intro tr pt
  obtain ⟨red, whir⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2
  exact compose_sound t r γ s tr p.opening.value red
    (verifyLiftWhirOnline8_sound m q t pt p.opening.value p.opening decode whir)

/-! ## Grouped row-major tables (Hemo et al. §6) -/

section Grouped
variable {d K : Nat}

/-- Each table starts exactly at the previous end. Strictly increasing
identifiers allow absent tables and prevent double counting. An empty
table advances the ID cursor while keeping the packed offset. -/
@[expose] def packedFrom (cap : Nat) : Nat → Nat → List (FancyTable d K) → Bool
  | _, _, [] => true
  | next, off, p :: tables =>
    let stop := p.off + p.segment.live
    decide (next ≤ p.id.val ∧ p.off = off ∧ stop ≤ cap) &&
      packedFrom cap (p.id.val+1) stop tables

private theorem packedFacts (cap next off : Nat) (tables : List (FancyTable d K))
    (ok : packedFrom cap next off tables = true) :
    (∀ p ∈ tables, next ≤ p.id.val ∧ off ≤ p.off ∧ p.off + p.segment.live ≤ cap) ∧
    tables.Pairwise (fun p b => p.id.val < b.id.val ∧ p.off + p.segment.live ≤ b.off) := by
  induction tables generalizing next off with
  | nil => exact ⟨(fun _ h => nomatch h), .nil⟩
  | cons p tables ih =>
    simp only [packedFrom, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hn, ho, hc⟩, tail⟩ := ok
    obtain ⟨fit, pw⟩ := ih _ _ tail
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_,pw⟩⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · exact ⟨hn, Nat.le_of_eq ho.symm, hc⟩
      · obtain ⟨id, start, endAt⟩ := fit b h
        exact ⟨by omega,by omega,endAt⟩
    · intro b hb
      exact ⟨(fit b hb).1,(fit b hb).2.1⟩

/-- Every physical offset equals the area of all preceding tables. -/
theorem packedOffset (cap next off : Nat) (front : List (FancyTable d K))
    (p : FancyTable d K) (back : List (FancyTable d K))
    (ok : packedFrom cap next off (front ++ p :: back) = true) :
    p.off = off + (front.map fun b => b.segment.live).sum := by
  induction front generalizing next off with
  | nil =>
    simp only [List.nil_append, packedFrom, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1.2.1
  | cons a front ih =>
    simp only [List.cons_append, packedFrom, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [ih _ _ ok.2, ok.1.2.1, List.map_cons, List.sum_cons, Nat.add_assoc]

@[expose] def fancySeed (q : Nat) (root : Digest384) (tables : List (FancyTable d K))
    (tab : Fin d → W) (col : Fin K → W) (row : Fin m → W) (s : W) :=
  step root 0x4a414746 ([1] ++ natWords m ++ natWords d ++ natWords K ++ natWords q ++ limbs s ++
    (List.ofFn tab ++ List.ofFn col ++ List.ofFn row).flatMap limbs ++ natWords tables.length ++
    tables.flatMap fun p => natWords p.id.val ++ natWords p.k.val ++ natWords p.height ++
      natWords p.off)

@[expose] def proveFancyGentle384 (q : Nat) (t : SoA3GF192) (tables : List (FancyTable d K))
    (tab : Fin d → W) (col : Fin K → W) (row : Fin m → W) : Proof ScalableWhirProof :=
  let pre := commitGentleWhirScaled m t
  let s := fancyClaim gf192RingModel tables tab col row (soa3Get t)
  let seed := fancySeed q pre.root tables tab col row s
  let ms := productRounds m seed t (fancyWeight gf192RingModel tables tab col row)
  ⟨ms, proveGentleWhirOnline m q pre (openingPoint m (replay seed ms))⟩

@[expose] def verifyFancyGentle384 (q : Nat) (root : Digest384) (tables : List (FancyTable d K))
    (tab : Fin d → W) (col : Fin K → W) (row : Fin m → W) (s : W)
    (p : Proof ScalableWhirProof) : Bool :=
  packedFrom (2^m) 0 0 tables && p.messages.length == m &&
    let tr := replay (fancySeed q root tables tab col row s) p.messages
    checkProduct gf192RingModel s (fancyJaggedWeightFast gf192RingModel tables tab col row)
      tr p.opening.value &&
    verifyGentleWhirScaled m q root (openingPoint m tr) p.opening.value p.opening

private theorem groupedProduct (t : SoA3GF192) (tables : List (FancyTable d K))
    (tab : Fin d → W) (col : Fin K → W) (row : Fin m → W)
    (ok : packedFrom (2^m) 0 0 tables = true) :
    fancyClaim gf192RingModel tables tab col row (soa3Get t) =
      productSum gf192RingModel (asCube m (soa3Get t))
        (asCube m (fancyWeight gf192RingModel tables tab col row)) := by
  rw [fancyClaim_eq_sum gf192RingModel tables tab col row (soa3Get t)
    (fun p hp => ((packedFacts _ _ _ tables ok).1 p hp).2.2), ← cubeSum1_eq_range]
  rfl

theorem verifyFancyGentle384_complete (q : Nat) (t : SoA3GF192) (tables : List (FancyTable d K))
    (tab : Fin d → W) (col : Fin K → W) (row : Fin m → W)
    (pack : packedFrom (2^m) 0 0 tables = true)
    (lo : 10 ≤ m) (hi : m ≤ 18) (hq : 0 < q) (cap : q ≤ 65536) :
    verifyFancyGentle384 q (commitGentleWhirScaled m t).root tables tab col row
      (fancyClaim gf192RingModel tables tab col row (soa3Get t))
      (proveFancyGentle384 q t tables tab col row) = true := by
  let s := fancyClaim gf192RingModel tables tab col row (soa3Get t)
  let seed := fancySeed q (commitGentleWhirScaled m t).root tables tab col row s
  let weight := fancyWeight gf192RingModel tables tab col row
  let tr := replay seed (productRounds m seed t weight)
  simp only [verifyFancyGentle384, proveFancyGentle384, pack, productRounds_length,
    beq_self_eq_true, Bool.true_and]
  exact Bool.and_eq_true_iff.mpr ⟨product_complete seed t weight _
      (fancyJaggedWeightFast_eq gf192RingModel tables tab col row) s
      (groupedProduct t tables tab col row pack),
    verifyGentleWhirScaled_complete m q t (openingPoint m tr) lo hi hq cap (openingPoint_size m tr)⟩

theorem verifyFancyGentle384_sound (q : Nat) (t : SoA3GF192) (tables : List (FancyTable d K))
    (tab : Fin d → W) (col : Fin K → W) (row : Fin m → W) (s : W)
    (p : Proof ScalableWhirProof) (decode : Nat → Digest384 → Tab)
    (ok : verifyFancyGentle384 q (commitGentleWhirScaled m t).root tables tab col row s p = true) :
    let tr := replay (fancySeed q (commitGentleWhirScaled m t).root tables tab col row s) p.messages
    let pt := openingPoint m tr
    packedFrom (2^m) 0 0 tables = true ∧
    tables.Pairwise (fun a b => a.id.val < b.id.val ∧ a.off + a.segment.live ≤ b.off) ∧
      (fancyClaim gf192RingModel tables tab col row (soa3Get t) = s ∨
        (RbrBadEvent (asCube m (soa3Get t))
            (asCube m (fancyWeight gf192RingModel tables tab col row)) s tr ∨
          GentleRbrBadEvent m q t pt p.opening.value p.opening decode) ∨
        GentleCollision m q t pt p.opening.value p.opening decode) := by
  intro tr pt
  simp only [verifyFancyGentle384, Bool.and_eq_true] at ok
  have pack := ok.1.1
  refine ⟨pack,(packedFacts _ _ _ tables pack).2,compose_events
    (verifyGentleWhirScaled_sound m q t pt p.opening.value p.opening decode ok.2.2) ?_⟩
  intro actual
  have red := ok.2.1
  rw [actual] at red
  rw [groupedProduct t tables tab col row pack]
  exact product_sound t (fancyWeight gf192RingModel tables tab col row) _
    (fancyJaggedWeightFast_eq gf192RingModel tables tab col row) s tr red

/-- Group 2, 4, 4 and 1 columns, including one empty table. A change to
that table's width preserves the entire arithmetic claim but must change
the transcript and invalidate the old opening. -/
@[expose] def fancyOpeningSelfCheck (m q : Nat) (t : SoA3GF192) (pt : Array W)
    (root : Digest384) : Bool :=
  let a : FancyTable 2 2 := ⟨0,1,3,0⟩
  let b : FancyTable 2 2 := ⟨1,2,0,6⟩
  let c : FancyTable 2 2 := ⟨2,2,2,6⟩
  let e : FancyTable 2 2 := ⟨3,0,1,14⟩
  let tabs := [a,b,c,e]
  let tab := fun i : Fin 2 => pt.getD i.val gf192Zero
  let col := fun i : Fin 2 => pt.getD (i.val+2) gf192Zero
  let row := fun i : Fin m => pt.getD i.val gf192Zero
  let s := fancyClaim gf192RingModel tabs tab col row (soa3Get t)
  let p := proveFancyGentle384 q t tabs tab col row
  let verify := fun ts => verifyFancyGentle384 q root ts tab col row s p
  verify tabs && !verify [a,{b with k := 1},c,e] &&
    !packedFrom (2^m) 0 0 [a,{b with id := 0},c,e] &&
    !packedFrom (2^m) 0 0 [a,b,{c with off := 5},e] &&
    !packedFrom (2^m) 0 0 [a,b,c,{e with off := 15}] &&
    !packedFrom (2^m) 0 0 [a,b,c,{e with height := 2^m}]

end Grouped

/-- An empty segment sits between two touching segments and the unused
cells contain nonzero values. An ordinary opening at the benchmark's
independent point must fail when transplanted into either jagged proof. -/
@[expose] def jaggedOpeningSelfCheck (m q : Nat) (t : SoA3GF192) (pt : Array W) (v : W)
    (gr lr : Digest384) (g : ScalableWhirProof) (l : LiftWhirProof) : Bool :=
  let specs := heightSpecs [313, 0, 197, 487]
  match planJaggedSegments m specs with
  | none => false
  | some ps =>
    let r := fun i (j : Fin m) => gf192AddExec (pt.getD j.val gf192Zero)
      ⟨UInt64.ofNat (i + 1), UInt64.ofNat j.val, 1⟩
    let γ := fun i => (⟨UInt64.ofNat (i + 2), 1, UInt64.ofNat (2*i + 1)⟩ : W)
    let s := sparseClaim gf192RingModel ps (soa3Get t) r γ
    let gp := proveJaggedGentle384 q t specs r γ
    let lp := proveJaggedLift384 q t specs r γ
    let vg := verifyJaggedGentle384 q gr specs r γ s
    let vl := verifyJaggedLift384 q lr specs r γ s
    let flip := fun msg : W × W => (gf192AddExec msg.1 gf192One, msg.2)
    let changed := fun i => gf192AddExec (γ i) gf192One
    g.value == v && l.value == v &&
      vg gp && vl lp && fancyOpeningSelfCheck m q t pt gr &&
      !vg { gp with opening := g } && !vl { lp with opening := l } &&
      !vg { gp with messages := gp.messages.modifyHead flip } &&
      !vl { lp with messages := lp.messages.tail } &&
      !verifyJaggedGentle384 q gr specs r γ (gf192AddExec s gf192One) gp &&
      !verifyJaggedLift384 q lr specs r changed s lp &&
      !verifyJaggedGentle384 q gr (heightSpecs [2^m+1]) r γ s gp

end Aurora.Exec.JaggedOpening
end
