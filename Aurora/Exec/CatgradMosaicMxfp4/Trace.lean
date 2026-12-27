module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Exec.CatgradMosaicMxfp4.Model
public import Aurora.Exec.CatgradMosaicMxfp4.Optic
public import Aurora.Exec.CatgradMosaicMxfp4.Batch

set_option autoImplicit false
public section
namespace Aurora.Exec.CatgradMosaicMxfp4

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.OpenHypergraph
open Aurora.Proof.OcpMxfp4AndTopK Aurora.Proof.MBP Aurora.Proof.MosaicHolography
open Aurora.Proof.ProvableCircuit Aurora.Proof.JaggedRound
local notation "F" => gf192RingModel

/-- Sable's signed nearest-even division and the executable workload
rounding agree for every numerator and positive spacing. -/
theorem roundEven_spec (n d : Int) (hd : 0 < d) :
    Aurora.Proof.MoeFold.RoundHalfToEven n d (Aurora.Exec.roundEven n d)
      (n - Aurora.Exec.roundEven n d * d) := by
  have same : Aurora.Exec.roundEven n d = Aurora.Proof.SableMoeBlock.roundDiv n d := by
    simp only [Aurora.Exec.roundEven, Aurora.Proof.SableMoeBlock.roundDiv,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
  rw [same]
  exact Aurora.Proof.SableMoeBlock.roundDiv_spec n d hd

/-- Read the BF16 certificate as an executable round-even quotient.
The binade determines the spacing. The sign and infinity clamp are
applied after rounding the magnitude. -/
theorem bf16Rne_iff_roundEven (z : Int) (bits : UInt16) :
    Aurora.Proof.OcpMxfp4AndTopK.Bf16Rne z bits ↔
    ∃ bin q : Nat,
      (bin = 0 ∨ 2 ^ (130 + bin) ≤ z.natAbs) ∧ z.natAbs < 2 ^ (131 + bin) ∧
      Aurora.Exec.roundEven z.natAbs (2 ^ (123 + bin)) = q ∧
      bits = UInt16.ofNat ((if z < 0 then 0x8000 else 0) + min 0x7f80 (128 * bin + q)) := by
  constructor
  · rintro ⟨bin, q, r, lo, hi, cert, code⟩
    exact ⟨bin, q, lo, hi, (Aurora.Proof.MoeFold.roundHalfToEven_unique
      (roundEven_spec _ _ cert.1) cert).1, code⟩
  · rintro ⟨bin, q, lo, hi, val, code⟩
    have cert := roundEven_spec z.natAbs (2 ^ (123 + bin)) (Int.pow_pos (by decide))
    rw [val] at cert
    exact ⟨bin, q, _, lo, hi, cert, code⟩

/-- The derivative is taken on the decoded contraction at fixed routing,
before the single BF16 rounding. The two vectors are exact integer
cotangents in the same lane order as the packed inputs. -/
structure Result where
  bits : UInt16
  pull : DotPullback Int
  deriving DecidableEq, Inhabited, Repr

structure Trace where
  bank : Bank
  result : Nat → Result

/-- Verifier draws. Coefficients are indexed by the packed word address.
Draw the coefficients after fixing the trace, and send each round
challenge after receiving that round's polynomial. -/
structure Coins where
  alpha : Nat → GF192Word
  rounds : List GF192Word

@[expose] def compute (r : Request) (b : Bank) (i : Nat) : Option Result :=
  let ws := weights r b i
  (dotWithFallback r.xs ws).bind fun bits =>
    (tiledDot intRingModel r.tile (mxLanes r.xs).toArray (mxLanes ws).toArray (r.seed i)).map
      fun grad => ⟨bits, grad⟩

structure TileExact (r : Request) (model : Bank) (i : Nat) (a : Result) : Prop where
  raw : exactDyadicDot r.xs (weights r model i) = some a.pull.value
  rounded : dotWithFallback r.xs (weights r model i) = some a.bits
  rne : Bf16Rne a.pull.value a.bits
  adjoint : DotAdjoint intRingModel (mxLanes r.xs).toArray
    (mxLanes (weights r model i)).toArray (r.seed i) a.pull
  gradX : a.pull.gradX = (mxLanes (weights r model i)).toArray.map (fun w => r.seed i * w)
  gradW : a.pull.gradW = (mxLanes r.xs).toArray.map (fun x => r.seed i * x)

/-- A tile has one exact result. The output bits, the unrounded
contraction and both cotangent vectors are functions of the request, the
model and the tile. -/
theorem TileExact.unique {r : Request} {model : Bank} {i : Nat} {a b : Result}
    (ha : TileExact r model i a) (hb : TileExact r model i b) : a = b := by
  obtain ⟨abits, ⟨av, ax, aw⟩⟩ := a
  obtain ⟨bbits, ⟨bv, bx, bw⟩⟩ := b
  have v : av = bv := Option.some.inj (ha.raw.symm.trans hb.raw)
  have bits : abits = bbits := Option.some.inj (ha.rounded.symm.trans hb.rounded)
  have x : ax = bx := ha.gradX.trans hb.gradX.symm
  have w : aw = bw := ha.gradW.trans hb.gradW.symm
  rw [v, bits, x, w]

theorem compute_sound (r : Request) (b : Bank) (i : Nat) (a : Result)
    (ok : compute r b i = some a) : TileExact r b i a := by
  obtain ⟨bits, dot, run⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨grad, ev, rfl⟩ := Option.map_eq_some_iff.mp run
  obtain ⟨val, adj⟩ := tiledDot_sound intRingModel _ _ _ _ _ ev
  simp only at val
  obtain ⟨valid, rounded⟩ := (mxDot_iff _ _ _).mp dot
  have exactDot := exactDyadicDot_mxLanes _ _ valid
  rw [← val] at exactDot rounded
  have grads := DotAdjoint.gradients intRingModel adj
  exact ⟨exactDot, dot, rounded, adj, grads.1, grads.2⟩

/-- `compute` rejects (`none`) whenever `r.tile = 0`, an input activation block in `r.xs` has
an `E8M0` NaN scale (`255`), or any weight block of expert `i` has an `E8M0` NaN scale (`255`). -/
theorem compute_rejects_nan_or_zero_tile (r : Request) (b : Bank) (i : Nat)
    (bad : r.tile = 0 ∨ (∃ x ∈ r.xs, x.scale = 255) ∨
      (∃ j : Fin r.xs.size, (b (i * r.xs.size + j.val)).scale = 255)) :
    compute r b i = none := by
  unfold compute
  dsimp only
  rcases bad with hTile | hXNan | ⟨j, hWNan⟩
  · cases dotWithFallback r.xs (weights r b i) with
    | none => rfl
    | some bits =>
      simp [tiledDot_rejects_bad_shape intRingModel r.tile _ _ _ (.inl hTile)]
  · have hNone : dotWithFallback r.xs (weights r b i) = none :=
      (mxDot_eq_none_iff r.xs (weights r b i)).mpr (.inr (.inl hXNan))
    rw [hNone] <;> rfl
  · have hMem : b (i * r.xs.size + j.val) ∈ weights r b i := by
      have hEq : (weights r b i)[j.val]'(by simp [weights, j.isLt]) = b (i * r.xs.size + j.val) := by
        simp [weights]
      rw [← hEq]
      exact Array.getElem_mem _
    have hNone : dotWithFallback r.xs (weights r b i) = none :=
      (mxDot_eq_none_iff r.xs (weights r b i)).mpr (.inr (.inr ⟨_, hMem, hWNan⟩))
    rw [hNone] <;> rfl

/-- Any tile satisfying `TileExact` has non-NaN `E8M0` scales (`scale ≠ 255`) across all activation
blocks in `r.xs` and all weight blocks of expert `i` in `model`. -/
theorem TileExact.no_nan_scales {r : Request} {model : Bank} {i : Nat} {a : Result}
    (h : TileExact r model i a) :
    (∀ x ∈ r.xs, x.scale ≠ 255) ∧
    (∀ j : Fin r.xs.size, (model (i * r.xs.size + j.val)).scale ≠ 255) := by
  have hVal : validBlocks r.xs (weights r model i) = true := by
    have hRaw := h.raw
    unfold exactDyadicDot at hRaw
    split at hRaw
    · assumption
    · contradiction
  obtain ⟨_, hx, hw⟩ := (validBlocks_iff r.xs (weights r model i)).mp hVal
  refine ⟨hx, fun j => ?_⟩
  have hEq : (weights r model i)[j.val]'(by simp [weights, j.isLt]) = model (i * r.xs.size + j.val) := by
    simp [weights]
  rw [← hEq]
  exact hw _ (Array.getElem_mem _)

@[expose] def payloadBits (r : Request) := circuitDepth (2 + 2 * r.xs.size)

@[expose] def layout (r : Request) := activeLayout (payloadBits r) r.k

/-- The verifier replays only the active tiles. The first word is a
residual. One nonzero residual records a mismatch of the entire tuple,
including shape, sign, all gradient lanes and the stable route. The
second word records the BF16 output. The linear reverse graph needs no
saved multiplication operands beyond the same two input block streams. -/
@[expose] def tileWords (r : Request) (t : Trace) (i : Fin r.scores.size)
    (res : GF192Word) : Array GF192Word :=
  #[res, ⟨(t.result i.val).bits.toUInt64, 0, 0⟩] ++
    r.xs.map blockWord ++ (weights r t.bank i.val).map blockWord

@[expose] def matchesTile (r : Request) (t : Trace) (i : Fin r.scores.size) : Bool :=
  checkTopK r.scores r.mask r.pivot r.k && decide (compute r t.bank i.val = some (t.result i.val))

@[expose] def rows (r : Request) (t : Trace) : Fin r.scores.size → Array GF192Word :=
  let route := checkTopK r.scores r.mask r.pivot r.k
  fun i => tileWords r t i
    (if route && decide (compute r t.bank i.val = some (t.result i.val)) then gf192Zero else gf192One)

theorem rows_fit (r : Request) (t : Trace) (i : Fin r.scores.size) :
    (rows r t i).size = 2 + 2 * r.xs.size ∧ (rows r t i).size ≤ 2 ^ payloadBits r := by
  have size : (rows r t i).size = 2 + 2 * r.xs.size := by
    simp only [rows, tileWords, Array.size_append, Array.size_map, weights, Array.size_ofFn]
    change 2 + r.xs.size + r.xs.size = _
    omega
  exact ⟨size, size.symm ▸ circuitDepth_fits _⟩

@[expose] def packed (r : Request) (t : Trace) : Table GF192Word (layout r).ambientVars :=
  packMosaicTable F (layout r) (activeTables F r.ids (rows r t))

/-- The slot map is independent of the model address. Changing any
unselected expert cannot change the packed trace. -/
theorem packed_active_only (r : Request) (t u : Trace)
    (same : ∀ i ∈ r.ids, weights r t.bank i.val = weights r u.bank i.val ∧
      t.result i.val = u.result i.val) : packed r t = packed r u := by
  unfold packed
  refine congrArg (packMosaicTable F (layout r)) (activeTables_congr _ _ _ _ ?_)
  intro i hi
  have run : compute r t.bank i.val = compute r u.bank i.val := by
    unfold compute
    rw [(same i hi).1]
  unfold rows tileWords
  rw [run, (same i hi).2, (same i hi).1]

/-- One evaluation claim for each unpadded word. Its expected residual
is zero. Slot selection and every point come from the request. -/
@[expose] def wordClaim (r : Request) (t : Trace) (c : Coins) (s : Fin r.ids.length) (j : Nat) : MosaicSegmentClaim GF192Word :=
  let want := tileWords r t r.ids[s] gf192Zero
  ⟨s.val, Array.ofFn (gf192RingModel.ofBoolVec (addressBits (payloadBits r) j)),
      want.getD j gf192Zero, c.alpha (s.val * 2 ^ payloadBits r + j)⟩

@[expose] def slotClaims (r : Request) (t : Trace) (c : Coins) (s : Fin r.ids.length) :=
  (List.range (2 + 2 * r.xs.size)).map (wordClaim r t c s)

@[expose] def claims (r : Request) (t : Trace) (c : Coins) :=
  (List.finRange r.ids.length).flatMap (slotClaims r t c)

theorem liftWord (r : Request) (t : Trace) (count : r.ids.length = r.k)
    (s : Fin r.ids.length) (j : Nat) (hj : j < 2 ^ payloadBits r) :
    mle F (packed r t) (liftMosaicEvalPoint F (layout r).ambientVars
      (activeSegment (payloadBits r) r.k s.val)
      (Array.ofFn (gf192RingModel.ofBoolVec (addressBits (payloadBits r) j)))) =
      (rows r t r.ids[s]).getD j gf192Zero := by
  let y := addressBits (payloadBits r) j
  have pointEq : vecOfArray F (payloadBits r) (Array.ofFn (gf192RingModel.ofBoolVec y)) = gf192RingModel.ofBoolVec y := by
    funext b
    simp only [vecOfArray, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
      dite_eq_left b.isLt, Option.getD_some]
  have lift := activeLift F (payloadBits r) r.k r.ids (rows r t) count s.val s.isLt
    (Array.ofFn (gf192RingModel.ofBoolVec y)) Array.size_ofFn
  rw [pointEq, mle_agrees_on_bool, show toNatBits y = j from addressBits_read hj] at lift
  exact lift

theorem all_claims_iff (r : Request) (t : Trace) (c : Coins) (count : r.ids.length = r.k) :
    BatchExact (layout r) (packed r t) (claims r t c) ↔
      ∀ i ∈ r.ids, matchesTile r t i = true := by
  have atSlot (s : Fin r.ids.length) : (layout r).segments[s.val]? =
      some (activeSegment (payloadBits r) r.k s.val) :=
    activeLayout_at _ _ _ (count ▸ s.isLt)
  constructor
  · intro ok i hi
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hi
    let s : Fin r.ids.length := ⟨n, hn⟩
    have mem : wordClaim r t c s 0 ∈ claims r t c := by
      refine List.mem_flatMap.mpr ⟨s, List.mem_finRange s, ?_⟩
      unfold slotClaims
      exact List.mem_map_of_mem (List.mem_range.mpr (by omega))
    have eq := ok _ mem _ (atSlot s)
    have val := liftWord r t count s 0 (Nat.two_pow_pos _)
    have zero := val.symm.trans eq
    change (tileWords r t r.ids[n] (if matchesTile r t r.ids[n] then gf192Zero else gf192One)).getD
      0 gf192Zero = (tileWords r t r.ids[n] gf192Zero).getD 0 gf192Zero at zero
    have first (z : GF192Word) : (tileWords r t r.ids[n] z).getD 0 gf192Zero = z := by
      simp [tileWords, Array.getD_eq_getD_getElem?, Array.getElem?_append]
    rw [first, first] at zero
    split at zero
    · assumption
    · exact False.elim (gf192_ne_zero_of_w0 (x := gf192One) (by decide) zero)
  · intro valid cl hc seg hs
    obtain ⟨s, _, hm⟩ := List.mem_flatMap.mp hc
    unfold slotClaims at hm
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    have segEq := Option.some.inj (hs.symm.trans (atSlot s))
    subst seg
    have fit := Nat.lt_of_lt_of_le (List.mem_range.mp hj) (circuitDepth_fits _)
    have word := liftWord r t count s j fit
    have good := valid r.ids[s] (List.getElem_mem s.isLt)
    have row : rows r t r.ids[s] = tileWords r t r.ids[s] gf192Zero := by
      change tileWords r t r.ids[s] (if matchesTile r t r.ids[s] then gf192Zero else gf192One) = _
      rw [ite_eq_left good]
    rw [row] at word
    exact word

/-- Every generated evaluation claim targets an in-bounds segment of `layout r` with point arity
`payloadBits r`, eliminating out-of-range segment vacuity in `BatchExact`. -/
theorem claims_inBounds (r : Request) (t : Trace) (c : Coins) (count : r.ids.length = r.k) :
    BatchClaimsInBounds (layout r) (claims r t c) := by
  intro cl hcl
  obtain ⟨s, _, hm⟩ := List.mem_flatMap.mp hcl
  unfold slotClaims at hm
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm
  refine ⟨activeSegment (payloadBits r) r.k s.val,
    activeLayout_at (payloadBits r) r.k s.val (count ▸ s.isLt), ?_⟩
  simp [wordClaim, activeSegment]

/-- `claims` reads only the active experts `r.ids`: arbitrary changes to unselected experts in
`t.bank` or `t.result` leave the generated Mosaic claim list identically unchanged. -/
theorem claims_active_only (r : Request) (t u : Trace) (c : Coins)
    (same : ∀ i ∈ r.ids, weights r t.bank i.val = weights r u.bank i.val ∧
      t.result i.val = u.result i.val) :
    claims r t c = claims r u c := by
  unfold claims slotClaims
  congr 1
  funext s
  apply List.map_congr_left
  intro j _
  have hs := same r.ids[s] (List.getElem_mem s.isLt)
  unfold wordClaim tileWords
  dsimp only
  rw [hs.1, hs.2]

end Aurora.Exec.CatgradMosaicMxfp4
end
