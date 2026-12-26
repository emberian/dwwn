module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Proof.MosaicHolography
public import Aurora.Proof.JaggedPcsReduction
public import Aurora.Proof.BridgeCut.Cospans

/-!
# Linear virtual segments over Mosaic

Magnetar §§5.2–5.4. An auxiliary linear router discharges an evaluation of an
uncommitted output segment. Its inputs are a public linear combination of
equal-width components of a heterogeneous Mosaic layout.
-/
public section
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace Aurora.Proof.VirtualSpartanMosaic
open Aurora.Prelude Aurora.Core.Syntax Aurora.Proof.MBP
open Aurora.Proof.JaggedLayout (cubeSum1 mle_eq_cubeSum1 mul_cubeSum1)
open Aurora.Proof.JaggedRound Aurora.Proof.PresSquares Aurora.Proof.MosaicHolography

abbrev Tables (R : Type) := Nat → (v : Nat) → Table R v
abbrev Matrix (R : Type) (k : Nat) := (Fin k → Bool) → (Fin k → Bool) → R

structure Source (R : Type) (L : MosaicSubcubeLayout) (k : Nat) where
  i : Fin L.segments.size
  width : L.segments[i.val].numVars = k
  coeff : R

/-- Only the inputs have slots in the layout. The public key identifies the
matrix applied to their linear combination. -/
structure VirtualDerivedSegment (R : Type) (L : MosaicSubcubeLayout) (k : Nat) where
  vk : Hash256
  valid : checkDisjointMosaic L = true
  sources : List (Source R L k)

variable {R : Type} {L : MosaicSubcubeLayout} {k : Nat} (C : CommRingModel R)

@[expose] def mixInputs (tables : Tables R) : List (Source R L k) → Table R k
  | [], _ => C.zero
  | s :: ss, y => C.add (C.mul s.coeff (tables s.i.val k y)) (mixInputs tables ss y)

@[expose] def mixture (d : VirtualDerivedSegment R L k) (tables : Tables R) : Table R k :=
  mixInputs C tables d.sources

@[expose] def derived (d : VirtualDerivedSegment R L k) (tables : Tables R)
    (M : Matrix R k) : Table R k :=
  fun x => productSum C (mixture C d tables) (M x)

@[expose] def rowWeight (M : Matrix R k) (α : Fin k → R) : Table R k :=
  fun y => mle C (fun x => M x y) α

/-- Only indices, points and coefficients enter the weight. The receiver
consumes the *one combined value* sent in the split message, so it never
relies on claimed individual source values. -/
@[expose] def lifted (d : VirtualDerivedSegment R L k) (β : Fin k → R) :
    List (MosaicSegmentClaim R) :=
  d.sources.map fun s => ⟨s.i.val, Array.ofFn β, C.zero, s.coeff⟩

private theorem cube_exchange {m n : Nat} (f : (Fin m → Bool) → (Fin n → Bool) → R) :
    cubeSum1 C (fun x => cubeSum1 C (fun y => f x y)) =
      cubeSum1 C (fun y => cubeSum1 C (fun x => f x y)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [cubeSum1, cube_add]
    exact congr (congrArg C.add (ih (fun x y => f (consFin false x) y)))
      (ih (fun x y => f (consFin true x) y))

/-- Interpolate the actual output table, then exchange the row and source sums.
Only the source coordinates remain to be bound by sumcheck. -/
theorem virtual_mle (d : VirtualDerivedSegment R L k) (α : Fin k → R)
    (tables : Tables R) (M : Matrix R k) :
    mle C (derived C d tables M) α =
      productSum C (mixture C d tables) (rowWeight C M α) := by
  simp only [derived, rowWeight, productSum, mle_eq_cubeSum1, mul_cubeSum1]
  rw [cube_exchange]
  refine congrArg (cubeSum1 C) ?_
  funext y
  refine congrArg (cubeSum1 C) ?_
  funext x
  rw [← C.mul_assoc, C.mul_comm (eqBasis C α x) (mixture C d tables y), C.mul_assoc]

private theorem weighted_add {n : Nat} (f g h : Table R n) (a : R) :
    productSum C f (fun x => C.add (C.mul a (g x)) (h x)) =
      C.add (C.mul a (productSum C f g)) (productSum C f h) := by
  unfold productSum
  rw [mul_cubeSum1, ← cube_add]
  refine congrArg (cubeSum1 C) ?_
  funext x
  rw [C.left_distrib, ← C.mul_assoc, C.mul_comm (f x) a, C.mul_assoc]

private theorem zero_cube (n : Nat) :
    cubeSum1 C (fun _ : Fin n → Bool => C.zero) = C.zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cubeSum1, ih, C.add_zero]

private theorem lifted_weight_cons (s : Source R L k) (β : Fin k → R)
    (cs : List (MosaicSegmentClaim R)) :
    mosaicBatchEqWeight C L (⟨s.i.val, Array.ofFn β, C.zero, s.coeff⟩ :: cs) =
      fun y => C.add (C.mul s.coeff
        (eqBasis C (liftMosaicEvalPoint C L.ambientVars L.segments[s.i.val] (Array.ofFn β)) y))
        (mosaicBatchEqWeight C L cs y) := by
  funext y
  simp only [mosaicBatchEqWeight, Array.getElem?_eq_getElem s.i.isLt]

private theorem source_lift (hL : checkDisjointMosaic L = true) (tables : Tables R)
    (s : Source R L k) (β : Fin k → R) :
    productSum C (packMosaicTable C L tables)
      (eqBasis C (liftMosaicEvalPoint C L.ambientVars L.segments[s.i.val] (Array.ofFn β))) =
      productSum C (eqBasis C β) (tables s.i.val k) := by
  have hv : vecOfArray C k (Array.ofFn β) = β := by
    funext i
    have fit : i.val < (Array.ofFn β).size := by rw [Array.size_ofFn]; exact i.isLt
    rw [vecOfArray, Array.getD, dite_eq_left fit]
    exact Array.getElem_ofFn _
  have lift := mosaic_subcube_lift_exact C L hL tables s.i.val s.i.isLt (Array.ofFn β)
    (by rw [Array.size_ofFn, s.width])
  dsimp only at lift
  rw [s.width, hv, mle_eq_cubeSum1, mle_eq_cubeSum1] at lift
  refine Eq.trans ?_ lift
  exact congrArg (cubeSum1 C) (funext fun _ => C.mul_comm _ _)

/-- The receiver needs exactly the public linear combination of the source
evaluations. Its packed weight therefore uses the router coefficients verbatim. -/
theorem source_product (d : VirtualDerivedSegment R L k) (tables : Tables R) (β : Fin k → R) :
    productSum C (packMosaicTable C L tables) (mosaicBatchEqWeight C L (lifted C d β)) =
      mle C (mixture C d tables) β := by
  unfold lifted mixture
  rw [mle_eq_cubeSum1]
  change _ = productSum C (eqBasis C β) (mixInputs C tables d.sources)
  induction d.sources with
  | nil =>
    simp only [List.map, productSum, mosaicBatchEqWeight, mixInputs, C.mul_zero, zero_cube]
  | cons s ss ih =>
    have hm : mixInputs C tables (s :: ss) = fun y =>
        C.add (C.mul s.coeff (tables s.i.val k y)) (mixInputs C tables ss y) := by
      funext y
      rw [mixInputs]
    rw [List.map_cons, lifted_weight_cons C s β, hm, weighted_add, weighted_add, ih,
      source_lift C d.valid tables s β]

/-- Public terminal data. The root opens one value of G and evaluates one
public structure claim at its own pair of points. -/
structure VirtualOutput (R : Type) (L : MosaicSubcubeLayout) (k : Nat) where
  pointG : Fin L.ambientVars → R
  valueG : R
  holo : HoloStructureClaim R k

abbrev virtualSource (d : VirtualDerivedSegment R L k) (α : Fin k → R) (tables : Tables R)
    (M : Matrix R k) : PresObj where
  Stmt := R
  Meaning v := mle C (derived C d tables M) α = v
  Wit _ := { G : Table R L.ambientVars // G = packMosaicTable C L tables }

abbrev virtualTarget (d : VirtualDerivedSegment R L k) (tables : Tables R)
    (M : Matrix R k) : PresObj where
  Stmt := VirtualOutput R L k
  Meaning out := mle C (packMosaicTable C L tables) out.pointG = out.valueG ∧
    out.holo.vk = d.vk ∧ out.holo.Holds C M
  Wit _ := { G : Table R L.ambientVars // G = packMosaicTable C L tables }

/-- The split message states the two factors of the virtual product at β.
The verifier constructs β from the preceding k coins. -/
structure Split (R : Type) (k : Nat) where
  β : Fin k → R
  input : R
  gamma : R

structure Batched (R : Type) (L : MosaicSubcubeLayout) (k : Nat) where
  β : Fin k → R
  gamma : R
  opening : (Fin L.ambientVars → R) × R × R

abbrev splitPres (d : VirtualDerivedSegment R L k) (α : Fin k → R) (tables : Tables R)
    (M : Matrix R k) : PresObj where
  Stmt := Split R k
  Meaning b := mle C (mixture C d tables) b.β = b.input ∧ mle2 C M α b.β = b.gamma
  Wit _ := { G : Table R L.ambientVars // G = packMosaicTable C L tables }

abbrev batchedPres (_d : VirtualDerivedSegment R L k) (α : Fin k → R) (tables : Tables R)
    (M : Matrix R k) : PresObj where
  Stmt := Batched R L k
  Meaning b := (weightedEvaluation C (packMosaicTable C L tables)).Meaning b.opening ∧
    mle2 C M α b.β = b.gamma
  Wit _ := { G : Table R L.ambientVars // G = packMosaicTable C L tables }

variable [DecidableEq R]

@[expose] def splitReceiver (k : Nat) : Recv R (R × R) R (Split R k) where
  N := k + 1
  run v tr :=
    match tr.drop k with
    | [((a, b), _)] =>
      if C.mul a b = claim C v (tr.take k) then some ⟨point C (tr.take k), a, b⟩ else none
    | _ => none

@[expose] def batchReceiver (d : VirtualDerivedSegment R L k) :
    Recv R (R × R) (Split R k) (Batched R L k) where
  N := L.ambientVars
  run s tr := ((batchMosaicClaims C L (lifted C d s.β)).run s.input tr).map fun out =>
    ⟨s.β, s.gamma, out⟩

@[expose] def routingClaim (d : VirtualDerivedSegment R L k) (α : Fin k → R)
    (b : Batched R L k) : HoloStructureClaim R k :=
  ⟨d.vk, α, b.β, b.gamma⟩

@[expose] def foldReceiver (d : VirtualDerivedSegment R L k) (α : Fin k → R) :
    Recv R (R × R) (Batched R L k) (VirtualOutput R L k) where
  N := k + k + 1
  run b tr :=
    match tr.drop (k + k) with
    | [((v, γ), _)] =>
      if b.opening.2.1 ≠ C.zero ∧ C.mul v b.opening.2.1 = b.opening.2.2 then
        (foldHoloStructureClaims C d.vk [(C.one, routingClaim d α b)]
          (tr.take (k + k)) γ).map fun out => ⟨b.opening.1, v, out.claim⟩
      else none
    | _ => none

/-- Transcript order is k product rounds, a pair of factor values,
L.ambientVars Mosaic rounds, 2k structure rounds and a pair of terminal
evaluations. The two messages that carry values ignore their coins. -/
@[expose] def reduceVirtualToMosaicAndHolo (d : VirtualDerivedSegment R L k) (α : Fin k → R) :
    Recv R (R × R) R (VirtualOutput R L k) :=
  (splitReceiver C k).comp ((batchReceiver C d).comp (foldReceiver C d α))

open Aurora.Proof.BridgeCut (sumBadCard cospanBadCard cospan_badCard_sum_add)

/-- Sequential composition switches to the next live predicate exactly at
the boundary. The intermediate statement is obtained by running the first
receiver on the completed prefix. This works even for zero-round receivers. -/
@[expose] def sequentialGhost {Coin Msg : Type} [DecidableEq Coin] {P Q S : PresObj}
    {r : Recv Coin Msg P.Stmt Q.Stmt} {s : Recv Coin Msg Q.Stmt S.Stmt}
    (g : RbrGhost P Q r) (h : RbrGhost Q S s) :
    RbrGhost P S (r.comp s) where
  Live a p := if p.length < r.N then g.Live a p else
    ∃ b, r.run a (p.take r.N) = some b ∧ h.Live b (p.drop r.N)
  badCard := cospanBadCard r.N g.badCard h.badCard
  doomed_init a wrong := by
    split
    · exact g.doomed_init a wrong
    · rename_i notLt
      simp only [List.length_nil] at notLt
      simp only [List.take_nil, List.drop_nil]
      rintro ⟨b, ran, live⟩
      exact h.doomed_init b (fun hb =>
        g.doomed_init a wrong (g.accept_live a [] b (by simp; omega) ran hb)) live
  accept_live a p c len ran ok := by
    change p.length = r.N + s.N at len
    rw [ite_eq_right (show ¬ p.length < r.N by omega)]
    unfold Recv.comp at ran
    dsimp only at ran
    cases hl : r.run a (p.take r.N) with
    | none => rw [hl] at ran; cases ran
    | some b =>
      rw [hl] at ran
      exact ⟨b, rfl, h.accept_live b (p.drop r.N) c (by rw [List.length_drop]; omega) ran ok⟩
  flip_bound a p m lt dead coins nd good := by
    change p.length < r.N + s.N at lt
    by_cases left : p.length < r.N
    · rw [ite_eq_left left] at dead
      rw [cospanBadCard, ite_eq_left left]
      refine g.flip_bound a p m left dead coins nd ?_
      intro c hc no
      apply good c hc
      split
      · exact no
      · rename_i right
        have len : (p ++ [(m,c)]).length = r.N := by
          simp only [List.length_append, List.length_cons, List.length_nil] at right ⊢
          omega
        rw [List.take_of_length_le (Nat.le_of_eq len), List.drop_eq_nil_of_le (Nat.le_of_eq len)]
        rintro ⟨b, ran, live⟩
        exact h.doomed_init b (fun hb => no (g.accept_live _ _ b len ran hb)) live
    · have le := Nat.le_of_not_lt left
      rw [ite_eq_right left] at dead
      rw [cospanBadCard, ite_eq_right left, ← List.length_drop]
      cases hl : r.run a (p.take r.N) with
      | none =>
        cases coins with
        | nil => exact Nat.zero_le _
        | cons c cs =>
          apply False.elim
          apply good c (.head _)
          rw [ite_eq_right (show ¬ (p ++ [(m,c)]).length < r.N by
            rw [List.length_append]; omega), List.take_append_of_le_length le, hl]
          rintro ⟨_, impossible, _⟩
          cases impossible
      | some b =>
        refine h.flip_bound b (p.drop r.N) m (by rw [List.length_drop]; omega)
          (fun live => dead ⟨b, hl, live⟩) coins nd ?_
        intro c hc no
        apply good c hc
        rw [ite_eq_right (show ¬ (p ++ [(m,c)]).length < r.N by
          rw [List.length_append]; omega), List.take_append_of_le_length le, hl,
          List.drop_append_of_le_length le]
        rintro ⟨b', eq, live⟩
        cases eq
        exact no live
  pullWit := pullWit_comp (P := P) (Q := Q) (S := S) (r₁ := r) (r₂ := s)
    g.pullWit h.pullWit

/-- A final message without a challenge can never revive the sumcheck.
An independent fact carried through the transcript cannot revive either. -/
theorem guarded_flip {P Q : PresObj} {r : Recv R (R × R) P.Stmt Q.Stmt}
    (g : RbrGhost P Q r) (a : P.Stmt) (fact : Prop)
    (p : Transcript R) (msg : R × R)
    (dead : ¬ (g.Live a (p.take r.N) ∧ fact))
    (coins : List R) (nd : ListNodup coins)
    (good : ∀ c ∈ coins, ¬¬ (g.Live a ((p ++ [(msg,c)]).take r.N) ∧ fact)) :
    coins.length ≤ if p.length < r.N then g.badCard p.length else 0 := by
  cases coins with
  | nil => exact Nat.zero_le _
  | cons x xs =>
    by_cases lt : p.length < r.N
    · rw [ite_eq_left lt]
      rw [List.take_of_length_le (Nat.le_of_lt lt)] at dead
      have no : ¬ g.Live a p := fun live =>
        good x (.head _) (fun both => dead ⟨live, both.2⟩)
      refine g.flip_bound a p msg lt no _ nd ?_
      intro c hc noNext
      apply good c hc
      rw [List.take_of_length_le (show (p ++ [(msg,c)]).length ≤ r.N by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
      exact fun both => noNext both.1
    · apply False.elim
      apply good x (.head _)
      rw [List.take_append_of_le_length (Nat.le_of_not_lt lt)]
      exact dead

private theorem split_spec (v : R) (tr : Transcript R) (s : Split R k)
    (ran : (splitReceiver C k).run v tr = some s) :
    s.β = point C (tr.take k) ∧ C.mul s.input s.gamma = claim C v (tr.take k) := by
  dsimp only [splitReceiver] at ran
  split at ran
  · split at ran
    · rename_i h
      cases ran
      exact ⟨rfl, h⟩
    · cases ran
  · cases ran

@[expose] def splitGhost (dom : Cancel C) (d : VirtualDerivedSegment R L k) (α : Fin k → R)
    (tables : Tables R) (M : Matrix R k) :
    RbrGhost (virtualSource C d α tables M) (splitPres C d α tables M)
      (splitReceiver C k) where
  Live v p := residual C (mixture C d tables) (rowWeight C M α) (p.take k) =
    claim C v (p.take k)
  badCard i := if i < k then 2 else 0
  doomed_init v wrong live := by
    apply wrong
    change mle C (derived C d tables M) α = v
    rw [virtual_mle]
    rw [List.take_nil, residual] at live
    exact live
  accept_live v p s len ran ok := by
    obtain ⟨hb, he⟩ := split_spec C v p s ran
    change p.length = k + 1 at len
    have ht : (p.take k).length = k := List.length_take_of_le (by omega)
    have hM : mle C (rowWeight C M α) s.β = s.gamma :=
      (JaggedPcsReduction.mle2_split C M α s.β).symm.trans ok.2
    rw [residual_final C _ _ _ ht, ← hb, ok.1, hM, he]
  flip_bound v p msg _ dead coins nd good := by
    let g := productGhost C dom (mixture C d tables) (rowWeight C M α)
      (mle C (rowWeight C M α)) (fun _ => rfl)
    refine guarded_flip g v True p msg (fun h => dead h.1) coins nd ?_
    intro c hc no
    exact good c hc (fun h => no ⟨h, trivial⟩)
  pullWit _ _ _ _ w := w

@[expose] def batchGhost (dom : Cancel C) (d : VirtualDerivedSegment R L k) (α : Fin k → R)
    (tables : Tables R) (M : Matrix R k) :
    RbrGhost (splitPres C d α tables M) (batchedPres C d α tables M)
      (batchReceiver C d) where
  Live s p :=
    (mosaic_batch_rbrGhost C dom L (packMosaicTable C L tables) (lifted C d s.β)).Live
      s.input p ∧ mle2 C M α s.β = s.gamma
  badCard _ := 2
  doomed_init s wrong live := by
    apply wrong
    refine ⟨?_, live.2⟩
    have h := live.1
    change residual C (packMosaicTable C L tables) (mosaicBatchEqWeight C L (lifted C d s.β))
      [] = s.input at h
    rwa [residual, source_product] at h
  accept_live s p b len ran ok := by
    dsimp only [batchReceiver] at ran
    obtain ⟨o, h, rfl⟩ := Option.map_eq_some_iff.mp ran
    exact ⟨(mosaic_batch_rbrGhost C dom L (packMosaicTable C L tables)
      (lifted C d s.β)).accept_live s.input p o len h ok.1, ok.2⟩
  flip_bound s p msg lt dead coins nd good := by
    cases coins with
    | nil => exact Nat.zero_le _
    | cons x xs =>
      refine (mosaic_batch_rbrGhost C dom L (packMosaicTable C L tables)
        (lifted C d s.β)).flip_bound s.input p msg lt ?_ _ nd ?_
      · exact fun live => good x (.head _) (fun revived => dead ⟨live, revived.2⟩)
      · exact fun c hc no => good c hc (fun revived => no revived.1)
  pullWit _ _ _ _ w := w

omit [DecidableEq R] in
/-- The single input to the fold has coefficient one. Its Boolean product
sum is the actual matrix evaluation, independently of the purported value. -/
private theorem singleton_holo (vk : Hash256) (M : Matrix R k)
    (α β : Fin k → R) (γ : R) :
    let cl : HoloStructureClaim R k := ⟨vk, α, β, γ⟩
    productSum C (flattenHoloMatrix M) (holoBatchEqWeight C vk [(C.one, cl)]) =
      mle2 C M α β ∧
    holoBatchTarget C vk [(C.one, cl)] = γ := by
  intro cl
  have hkey : hash256EqB vk vk = true := (hash256EqB_eq_true_iff _ _).mpr rfl
  constructor
  · have hw : holoBatchEqWeight C vk [(C.one, cl)] = eqBasis C (packPairVec α β) := by
      funext y
      simp only [holoBatchEqWeight, cl, hkey, ↓reduceIte, C.one_mul, C.add_zero]
    rw [hw]
    change cubeSum1 C (fun x => C.mul (flattenHoloMatrix M x) (eqBasis C (packPairVec α β) x)) =
      mle C (flattenHoloMatrix M) (packPairVec α β)
    rw [mle_eq_cubeSum1]
    exact congrArg (cubeSum1 C) (funext fun _ => C.mul_comm _ _)
  · simp only [holoBatchTarget, cl, hkey, ↓reduceIte, C.one_mul, C.add_zero]

private theorem fold_spec (d : VirtualDerivedSegment R L k) (α : Fin k → R)
    (b : Batched R L k) (tr : Transcript R) (out : VirtualOutput R L k)
    (ran : (foldReceiver C d α).run b tr = some out) :
    out.pointG = b.opening.1 ∧
    C.mul out.valueG b.opening.2.1 = b.opening.2.2 ∧
    ∃ γ result, foldHoloStructureClaims C d.vk [(C.one, routingClaim d α b)]
      (tr.take (k + k)) γ = some result ∧ result.claim = out.holo := by
  dsimp only [foldReceiver] at ran
  split at ran
  · split at ran
    · rename_i h
      obtain ⟨o, he, rfl⟩ := Option.map_eq_some_iff.mp ran
      exact ⟨rfl, h.2, _, o, he, rfl⟩
    · cases ran
  · cases ran

@[expose] def foldGhost (dom : Cancel C) (d : VirtualDerivedSegment R L k) (α : Fin k → R)
    (tables : Tables R) (M : Matrix R k) :
    RbrGhost (batchedPres C d α tables M) (virtualTarget C d tables M)
      (foldReceiver C d α) where
  Live b p :=
    (holoFold_rbrGhost C dom d.vk M [(C.one, routingClaim d α b)]).Live
      (holoBatchTarget C d.vk [(C.one, routingClaim d α b)]) (p.take (k + k)) ∧
    (weightedEvaluation C (packMosaicTable C L tables)).Meaning b.opening
  badCard i := if i < k + k then 2 else 0
  doomed_init b wrong live := by
    apply wrong
    refine ⟨live.2, ?_⟩
    have h := live.1
    rw [List.take_nil] at h
    change residual C (flattenHoloMatrix M)
      (holoBatchEqWeight C d.vk [(C.one, routingClaim d α b)]) [] =
      holoBatchTarget C d.vk [(C.one, routingClaim d α b)] at h
    obtain ⟨hs, ht⟩ := singleton_holo C d.vk M α b.β b.gamma
    rw [residual] at h
    exact hs.symm.trans (h.trans ht)
  accept_live b p out _ ran ok := by
    obtain ⟨hp, hv, γ, result, hf, he⟩ := fold_spec C d α b p out ran
    have hm : result.claim.Holds C M := by rw [he]; exact ok.2.2
    refine ⟨(foldHoloStructureClaims_converse_sound C dom d.vk M _ _ γ result hf hm).2.1, ?_⟩
    have hg : mle C (packMosaicTable C L tables) out.pointG = out.valueG := ok.1
    rw [hp] at hg
    change C.mul (mle C (packMosaicTable C L tables) b.opening.1)
      b.opening.2.1 = b.opening.2.2
    rwa [hg]
  flip_bound b p msg _ dead coins nd good :=
    guarded_flip (holoFold_rbrGhost C dom d.vk M [(C.one, routingClaim d α b)])
      (holoBatchTarget C d.vk [(C.one, routingClaim d α b)])
      ((weightedEvaluation C (packMosaicTable C L tables)).Meaning b.opening)
      p msg dead coins nd good
  pullWit _ _ _ _ w := w

/-- Round-by-round soundness of the complete receiver, including adaptive
sender messages at both phase boundaries. Its witness is the original packed
table throughout. Neither the matrix nor the derived table is an oracle. -/
@[expose] def virtualSpartan_rbrGhost (dom : Cancel C) (d : VirtualDerivedSegment R L k)
    (α : Fin k → R) (tables : Tables R) (M : Matrix R k) :
    RbrGhost (virtualSource C d α tables M) (virtualTarget C d tables M)
      (reduceVirtualToMosaicAndHolo C d α) :=
  sequentialGhost (splitGhost C dom d α tables M)
    (sequentialGhost (batchGhost C dom d α tables M) (foldGhost C dom d α tables M))

/-- The two messages carrying pairs of evaluations cost zero bad coins.
Each actual sumcheck round costs at most two. -/
theorem virtualSpartan_sumBadCard (dom : Cancel C) (d : VirtualDerivedSegment R L k)
    (α : Fin k → R) (tables : Tables R) (M : Matrix R k) :
    sumBadCard (virtualSpartan_rbrGhost C dom d α tables M).badCard
      (reduceVirtualToMosaicAndHolo C d α).N = 2 * (k + L.ambientVars + (k + k)) := by
  have two : ∀ n : Nat, sumBadCard (fun _ => 2) n = 2 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [sumBadCard, ih, Nat.mul_succ]
  have paid (n : Nat) : sumBadCard (fun i => if i < n then 2 else 0) (n + 1) = 2 * n := by
    change sumBadCard (cospanBadCard n (fun _ => 2) (fun _ => 0)) (n + 1) = 2 * n
    rw [cospan_badCard_sum_add, two]
    rfl
  change sumBadCard (cospanBadCard (k + 1) (fun i => if i < k then 2 else 0)
      (cospanBadCard L.ambientVars (fun _ => 2) (fun i => if i < k + k then 2 else 0)))
      (k + 1 + (L.ambientVars + (k + k + 1))) = _
  rw [cospan_badCard_sum_add, cospan_badCard_sum_add, paid, two, paid]
  omega

/-- Terminal truth and absence of the charged flips imply the original
evaluation claim on the uncommitted table. -/
theorem reduceVirtual_sound (dom : Cancel C) (d : VirtualDerivedSegment R L k)
    (α : Fin k → R) (tables : Tables R) (M : Matrix R k) (v : R)
    (tr : Transcript R) (out : VirtualOutput R L k)
    (len : tr.length = (reduceVirtualToMosaicAndHolo C d α).N)
    (ran : (reduceVirtualToMosaicAndHolo C d α).run v tr = some out)
    (hG : mle C (packMosaicTable C L tables) out.pointG = out.valueG)
    (hKey : out.holo.vk = d.vk) (hM : out.holo.Holds C M)
    (clean : NoRbrRoundFlip ((virtualSpartan_rbrGhost C dom d α tables M).Live v) tr) :
    mle C (derived C d tables M) α = v := by
  let g := virtualSpartan_rbrGhost C dom d α tables M
  have live := g.accept_live v tr out len ran ⟨hG, hKey, hM⟩
  have start := live_nil_of_noRbrRoundFlip (g.Live v) tr clean live
  exact Decidable.byContradiction fun wrong => g.doomed_init v wrong start

/-- Counting form for an arbitrary adaptive sender. A leaf test may include
additional protocol checks. Its accepting leaves must settle the two output
claims. The bound is for independent public coins, before Fiat–Shamir. -/
theorem virtualSpartan_adaptive_bound (dom : Cancel C) (d : VirtualDerivedSegment R L k)
    (α : Fin k → R) (tables : Tables R) (M : Matrix R k) (v : R)
    (wrong : mle C (derived C d tables M) α ≠ v)
    (send : Transcript R → R × R) (coins : List R) (nd : coins.Nodup)
    (accept : Transcript R → Bool)
    (settled : ∀ p, accept p = true → ∃ out,
      (reduceVirtualToMosaicAndHolo C d α).run v p = some out ∧
      (virtualTarget C d tables M).Meaning out) :
    let draws := coinDraws coins (reduceVirtualToMosaicAndHolo C d α).N
    (draws.filter fun cs => accept (play send cs)).length * coins.length ≤
      2 * (k + L.ambientVars + (k + k)) * draws.length := by
  intro draws
  let r := reduceVirtualToMosaicAndHolo C d α
  let g := virtualSpartan_rbrGhost C dom d α tables M
  have finalLive : ∀ p : Transcript R, p.length = r.N → accept p = true → g.Live v p := by
    intro p len ok
    obtain ⟨out, ran, holds⟩ := settled p ok
    exact g.accept_live v p out len ran holds
  have bound := adaptive_tape_bound r.N g.badCard (g.Live v) send coins accept finalLive
    (fun p lt dead test good => g.flip_bound v p (send p) lt dead (coins.filter test)
      ((nodup_iff _).mpr (nd.filter _)) (fun c hc => good c (List.mem_filter.mp hc).2))
    r.N [] (Nat.zero_add _) (g.doomed_init v wrong)
  simp only [List.length_nil, Nat.zero_add] at bound
  rw [← virtualSpartan_sumBadCard C dom d α tables M]
  exact bound

/-- Prefix consistency suffices even for the transitions at which the
receiver changes the type of its intermediate statement. -/
theorem noFlip_of_consistent_prefixes {Coin Msg : Type}
    (live : List (Msg × Coin) → Prop) (tr : List (Msg × Coin))
    (consistent : ∀ i < tr.length, live (tr.take i)) :
    NoRbrRoundFlip live tr := by
  intro p mc rest cut _
  have h := consistent p.length (by rw [cut, List.length_append, List.length_cons]; omega)
  rw [cut, List.take_left] at h
  exact h

/-- Two direct tables (2,5) and (7,11) give the mixture (23,38).
Swapping its entries yields a virtual output with value 8 at α = 2.
At β = 3 the factors are 68 and −7. The two final openings use (0,1).
Changing the initial value alone makes the same transcript fail. -/
theorem virtual_two_source_witness :
    let L : MosaicSubcubeLayout := ⟨2, #[⟨1, #[false]⟩, ⟨1, #[true]⟩]⟩
    let d : VirtualDerivedSegment Int L 1 :=
      ⟨⟨1, 2, 3, 4⟩, by decide,
        [⟨⟨0, by decide⟩, rfl, 1⟩, ⟨⟨1, by decide⟩, rfl, 3⟩]⟩
    let tables : Tables Int := fun i n y =>
      if h : 0 < n then
        if i = 0 then (if y ⟨0, h⟩ then 5 else 2)
        else (if y ⟨0, h⟩ then 11 else 7)
      else 0
    let M : Matrix Int 1 := fun x y => if x 0 = y 0 then 0 else 1
    let α : Fin 1 → Int := fun _ => 2
    let tr : Transcript Int :=
      [((46, -45), 3), ((68, -7), 0), ((-46, 75), 0), ((-4, -20), 1),
       ((-3, -15), 0), ((0, -5), 1), ((7, 1), 0)]
    let recv := reduceVirtualToMosaicAndHolo intRingModel d α
    mle intRingModel (derived intRingModel d tables M) α = 8 ∧
    recv.run 9 tr = none ∧
    NoRbrRoundFlip ((virtualSpartan_rbrGhost intRingModel cancel_int d α tables M).Live 8) tr ∧
    ∃ out, recv.run 8 tr = some out ∧ out.valueG = 7 ∧ out.holo.gamma = 1 ∧
      (virtualTarget intRingModel d tables M).Meaning out := by
  intro L d tables M α tr recv
  refine ⟨rfl, rfl, ?_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply noFlip_of_consistent_prefixes
  intro i lt
  change i < 7 at lt
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · exact ⟨_, rfl, rfl, rfl⟩
  · exact ⟨_, rfl, rfl, rfl⟩
  · exact ⟨_, rfl, _, rfl, rfl, rfl⟩
  · exact ⟨_, rfl, _, rfl, rfl, rfl⟩
  · exact ⟨_, rfl, _, rfl, rfl, rfl⟩

end Aurora.Proof.VirtualSpartanMosaic
end
