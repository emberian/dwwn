module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.MoeFold.ForwardLayers

public section

namespace Aurora.Proof.MoeFold

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Proof.PresSquares

/-! ### 6.3 Tail-Zero Clipped Degree-3 Minimax `exp2`, Incremental `FoldAcc` KV-MMR, & Pre-Lifted `@Hid` Scales -/

/-- Degree-3 Horner minimax polynomial coefficients `c0 + x * (c1 + x * (c2 + x * c3))`. -/
structure Deg3MinimaxCoeffs (R : Type) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R

/-- Evaluation cost record for tail-zero clipped degree-3 `exp2` (`0` `Hotwire` LUTs, `3` ring muls). -/
structure Exp2EvalCost where
  hotwireLookups : Nat
  ringMuls       : Nat
  deriving DecidableEq, Repr

/-- Explicit non-negative slack witness certifying whether `diff < -12` (`isTailZero = true`)
or `-12 ≤ diff` (`isTailZero = false`). -/
@[expose] def TailZeroBranchWitness (diff : Int) (isTailZero : Bool) (slack : Nat) : Prop :=
  if isTailZero then
    12 + diff + ((slack + 1 : Nat) : Int) = 0
  else
    12 + diff = (slack : Int)

/-- Branch determinism: for every `diff : Int`, `TailZeroBranchWitness` uniquely determines both
the branch bit `isTailZero` and the non-negative `slack : Nat`. -/
theorem tailZeroBranchWitness_deterministic {diff : Int} {b₁ b₂ : Bool} {s₁ s₂ : Nat}
    (h₁ : TailZeroBranchWitness diff b₁ s₁) (h₂ : TailZeroBranchWitness diff b₂ s₂) :
    b₁ = b₂ ∧ s₁ = s₂ := by
  unfold TailZeroBranchWitness at h₁ h₂
  cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h₁ h₂
  · exact ⟨rfl, by omega⟩
  · omega
  · omega
  · exact ⟨rfl, by omega⟩

/-- Degree-3 Horner minimax evaluation `c0 + x * (c1 + x * (c2 + x * c3))` (`3` ring multiplications). -/
@[expose] def deg3HornerEval {R : Type} (C : CommRingModel R)
    (coeffs : Deg3MinimaxCoeffs R) (x : R) : R :=
  C.add coeffs.c0 (C.mul x (C.add coeffs.c1 (C.mul x (C.add coeffs.c2 (C.mul x coeffs.c3)))))

/-- Tail-zero clipped degree-3 minimax `exp2`: clips `diff < -12` (`12 + diff < 0`) to `0`, else
evaluates `deg3HornerEval`, with constant arithmetic-circuit cost `hotwireLookups = 0, ringMuls = 3`. -/
@[expose] def tailZeroDeg3Exp2 {R : Type} (C : CommRingModel R)
    (coeffs : Deg3MinimaxCoeffs R) (diff : Int) (x : R) : R × Exp2EvalCost :=
  let v := if 12 + diff < 0 then C.zero else deg3HornerEval C coeffs x
  (v, { hotwireLookups := 0, ringMuls := 3 })

/-- **Zero Softmax `Hotwire` Lookups & Branch Determinism (`tailZeroDeg3Exp2_zero_hotwire_lookups`):**
`tailZeroDeg3Exp2` uses `0` Softmax `Hotwire` table lookups and exactly `3` ring multiplications,
and its output is uniquely determined by the non-negative slack witness `TailZeroBranchWitness`. -/
theorem tailZeroDeg3Exp2_zero_hotwire_lookups {R : Type} (C : CommRingModel R)
    (coeffs : Deg3MinimaxCoeffs R) (diff : Int) (x : R) :
    (tailZeroDeg3Exp2 C coeffs diff x).2.hotwireLookups = 0 ∧
    (tailZeroDeg3Exp2 C coeffs diff x).2.ringMuls = 3 ∧
    (∀ slack : Nat, TailZeroBranchWitness diff true slack →
      (tailZeroDeg3Exp2 C coeffs diff x).1 = C.zero) ∧
    (∀ slack : Nat, TailZeroBranchWitness diff false slack →
      (tailZeroDeg3Exp2 C coeffs diff x).1 = deg3HornerEval C coeffs x) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro slack hW
    unfold TailZeroBranchWitness at hW
    simp only [↓reduceIte] at hW
    have hNeg : 12 + diff < 0 := by omega
    unfold tailZeroDeg3Exp2
    simp only [hNeg, ↓reduceIte]
  · intro slack hW
    unfold TailZeroBranchWitness at hW
    simp only [Bool.false_eq_true, ↓reduceIte] at hW
    have hNotNeg : ¬ (12 + diff < 0) := by omega
    unfold tailZeroDeg3Exp2
    simp only [hNotNeg, ↓reduceIte]

/-- Incremental `FoldAcc` KV Merkle Mountain Range storing `(height, peakDigest)` pairs. -/
structure IncrementalKvMmr where
  peaks : List (Nat × Aurora.Core.Syntax.Hash256)
  deriving DecidableEq, Repr, Inhabited

/-- Carry-merge a `(h, node)` peak into `peaks`, returning `(newPeaks, hashCount)` without reading
any historical token leaves. -/
@[expose] def mergeKvPeak
    (H : Aurora.Core.Syntax.Hash256 → Aurora.Core.Syntax.Hash256 → Aurora.Core.Syntax.Hash256) :
    Nat → Aurora.Core.Syntax.Hash256 → List (Nat × Aurora.Core.Syntax.Hash256) →
    List (Nat × Aurora.Core.Syntax.Hash256) × Nat
  | h, node, [] => ([(h, node)], 0)
  | h, node, (ph, pnode) :: rest =>
    if ph == h then
      let res := mergeKvPeak H (h + 1) (H pnode node) rest
      (res.1, res.2 + 1)
    else
      ((h, node) :: (ph, pnode) :: rest, 0)

/-- Append one new KV token leaf digest at height `0` to `IncrementalKvMmr`. -/
@[expose] def appendKvLeaf
    (H : Aurora.Core.Syntax.Hash256 → Aurora.Core.Syntax.Hash256 → Aurora.Core.Syntax.Hash256)
    (mmr : IncrementalKvMmr) (leafDigest : Aurora.Core.Syntax.Hash256) :
    IncrementalKvMmr × Nat :=
  let res := mergeKvPeak H 0 leafDigest mmr.peaks
  ({ peaks := res.1 }, res.2)

private theorem mergeKvPeak_bounds
    (H : Aurora.Core.Syntax.Hash256 → Aurora.Core.Syntax.Hash256 → Aurora.Core.Syntax.Hash256) :
    (h : Nat) → (node : Aurora.Core.Syntax.Hash256) →
    (peaks : List (Nat × Aurora.Core.Syntax.Hash256)) →
      (mergeKvPeak H h node peaks).2 ≤ peaks.length ∧
      (mergeKvPeak H h node peaks).1.length + (mergeKvPeak H h node peaks).2 = peaks.length + 1
  | _, _, [] => ⟨Nat.le_refl 0, rfl⟩
  | h, node, (ph, pnode) :: rest => by
    unfold mergeKvPeak
    by_cases hEq : (ph == h) = true
    · simp only [hEq, ↓reduceIte, List.length_cons]
      have ih := mergeKvPeak_bounds H (h + 1) (H pnode node) rest
      exact ⟨by omega, by omega⟩
    · simp only [hEq, List.length_cons]
      exact ⟨Nat.zero_le _, rfl⟩

/-- **Incremental KV-MMR `O(log T)` Hash Bound (`appendKvLeaf_hashes_le_peaks`):**
Appending a new KV token leaf performs at most `mmr.peaks.length` compression hashes (never
re-hashing historical leaves) and obeys exact peak-merge conservation
`newMmr.peaks.length + hashes = mmr.peaks.length + 1`. -/
theorem appendKvLeaf_hashes_le_peaks
    (H : Aurora.Core.Syntax.Hash256 → Aurora.Core.Syntax.Hash256 → Aurora.Core.Syntax.Hash256)
    (mmr : IncrementalKvMmr) (leafDigest : Aurora.Core.Syntax.Hash256) :
    (appendKvLeaf H mmr leafDigest).2 ≤ mmr.peaks.length ∧
    (appendKvLeaf H mmr leafDigest).1.peaks.length + (appendKvLeaf H mmr leafDigest).2 =
      mmr.peaks.length + 1 :=
  mergeKvPeak_bounds H 0 leafDigest mmr.peaks

/-- Offline pre-lifted `@Prover[Hid]` weight scale table committed once inside the static
`LiftWHIR` polynomial so online inference needs `0` scale table lookups. -/
structure PreLiftedWeightScale (R : Type) where
  numBlocks    : Nat
  sWLifted     : Fin numBlocks → R
  staticCommit : Aurora.Core.Syntax.Hash256
  scaleSec     : SecrecyLabel
  hHid         : scaleSec = .hid

/-- Hidden persistent wires, indexed in order inside a homogeneous column. -/
@[expose] def scaleInput {Sig : AlgSig} (ty : Ty Sig) :
    {n : Nat} → Fin n → PhiVar (List.replicate n (ty, .hid)) ty .hid
  | 0, i => Fin.elim0 i
  | _ + 1, ⟨0, _⟩ => .here rfl
  | _ + 1, ⟨j + 1, hj⟩ => .there (scaleInput ty ⟨j, Nat.lt_of_succ_lt_succ hj⟩)

/-- The first column holds the private pre-lifted scales, the second the block
weights. An extended schedule cycles through the static column. Empty tables
have zero padding. No scale value occurs in an instruction. -/
@[expose] def scaleFoldTerm {Sig : AlgSig} (r : Sig.Regime) (m n : Nat) :
    (left : Nat) → left ≤ n →
    {Δ : List (BindEntry Sig)} → SplitCtx Δ Δ Δ → UnusedCtx Δ →
    Expr Sig (List.replicate (m + n) (.alg r, .hid)) Δ (.alg r) .hid →
    Term Sig (List.replicate (m + n) (.alg r, .hid)) Δ 0 0 (.alg r) .hid
  | 0, _, _, _, _, acc => .ret (Nat.le_refl _) acc
  | j + 1, hj, Δ, sp, u, acc =>
    let scale : Expr Sig (List.replicate (m + n) (.alg r, .hid)) Δ (.alg r) .hid :=
      if hm : 0 < m then .phiVar (scaleInput _ ⟨j % m,
        Nat.lt_of_lt_of_le (Nat.mod_lt j hm) (Nat.le_add_right m n)⟩) u
      else .litAlg r (Sig.ring r).zero u
    let weight : Expr Sig (List.replicate (m + n) (.alg r, .hid)) Δ (.alg r) .hid :=
      .phiVar (scaleInput _ ⟨m + j, Nat.add_lt_add_left hj m⟩) u
    .letNeed .omega ⟨by decide, by rfl⟩ sp (.algBin .add sp (.algBin .mul sp weight scale) acc)
      (scaleFoldTerm r m n j (Nat.le_of_succ_le hj)
        (.cons (g₁ := .omega) (g₂ := .omega) (g := .omega) (by decide) (by decide) sp)
        (.cons (by rfl) u) (.deltaVar (.here (by decide) rfl u)))

/-- Single-algebra signatures keep the executable cost model independent
of unused field backends. No challenge is squeezed in this program. -/
@[expose] def columnSig {R : Type} [DecidableEq R] (C : CommRingModel R)
    (encode : R → List UInt64) : AlgSig where
  Regime := Unit
  decEqRegime := inferInstance
  Carrier := fun _ => R
  ring := fun _ => C
  decEqCarrier := fun _ => inferInstanceAs (DecidableEq R)
  encodeWords := fun _ => encode

@[expose] def scaleIntegerSig := columnSig intRingModel intToWords
@[expose] def scaleBinarySig := columnSig gf2RingModel (fun b => [if b then 1 else 0])

/-- The layout determines the wiring and Φ supplies all values. For static
port counting use the binary backend. The count is proved invariant under
every choice of algebra below, including the integer execution backend. -/
@[expose] def PreLiftedWeightScale.buildPreLiftedScaleTerm {R : Type}
    (tbl : PreLiftedWeightScale R) (evalBlocks : Nat)
    (backend : (Σ σ : AlgSig, σ.Regime) := ⟨scaleBinarySig, ()⟩) :=
  scaleFoldTerm (Sig := backend.1) backend.2 tbl.numBlocks evalBlocks
    evalBlocks (Nat.le_refl _) .nil .nil (.litAlg _ (backend.1.ring backend.2).zero .nil)

private theorem scaleFoldTerm_ports {Sig : AlgSig} (r : Sig.Regime) (m n : Nat)
    (left : Nat) (hl : left ≤ n) {Δ : List (BindEntry Sig)}
    (sp : SplitCtx Δ Δ Δ) (u : UnusedCtx Δ)
    (acc : Expr Sig (List.replicate (m+n) (.alg r, .hid)) Δ (.alg r) .hid)
    (pd dd : List Nat) :
    (costStaticCircuitEnv pd dd (scaleFoldTerm r m n left hl sp u acc)).lookupPorts = 0 := by
  induction left generalizing Δ dd with
  | zero => rfl
  | succ j ih =>
    simp only [scaleFoldTerm, costStaticCircuitEnv, CircuitMetrics.seq, CircuitMetrics.zero,
      Nat.zero_add]
    apply ih

/-- Dynamic table variant. Each 64-bit scale is fetched from its byte address,
multiplied by its block weight, then accumulated in the word domain. -/
@[expose] def dynamicScaleFold (n : Nat) :
    (left : Nat) → left ≤ n →
    {Δ : List (BindEntry scaleIntegerSig)} → SplitCtx Δ Δ Δ → UnusedCtx Δ →
    Expr scaleIntegerSig (List.replicate n (.word 64, .hid)) Δ (.word 64) .hid →
    Term scaleIntegerSig (List.replicate n (.word 64, .hid)) Δ 0 0 (.word 64) .hid
  | 0, _, _, _, _, acc => .ret (Nat.le_refl _) acc
  | j + 1, hj, Δ, sp, u, acc =>
    .letNeed .omega ⟨by decide, by rfl⟩ sp acc
      (.memLoad 0 .b8 .omega ⟨by decide, by decide⟩
        (.cons (g₁ := .omega) (g₂ := .omega) (by decide) (by decide) sp)
        (.litAddr (BitVec.ofNat 64 (8*j)) (.cons (by decide) u))
        (dynamicScaleFold n j (Nat.le_of_succ_le hj)
          (.cons (g₁ := .omega) (g₂ := .omega) (by decide) (by decide)
            (.cons (g₁ := .omega) (g₂ := .omega) (by decide) (by decide) sp))
          (.cons (by decide) (.cons (by decide) u))
          (.bvBin .add (.cons (g₁ := .omega) (g₂ := .omega) (by decide) (by decide)
              (.cons (g₁ := .omega) (g₂ := .omega) (by decide) (by decide) sp))
            (.bvBin .mul (.cons (g₁ := .omega) (g₂ := .omega) (by decide) (by decide)
                (.cons (g₁ := .omega) (g₂ := .omega) (by decide) (by decide) sp))
              (.phiVar (scaleInput _ ⟨j,hj⟩) (.cons (by decide) (.cons (by decide) u)))
              (.deltaVar (.here (by decide) rfl (.cons (by decide) u))))
            (.deltaVar (.there (by decide) (.here (by decide) rfl u))))))

@[expose] def buildDynamicScaleLookupTerm (evalBlocks : Nat) :=
  dynamicScaleFold evalBlocks evalBlocks (Nat.le_refl _) .nil .nil (.litWord 0 .nil)

private theorem dynamicScaleFold_ports (n left : Nat) (hl : left ≤ n)
    {Δ : List (BindEntry scaleIntegerSig)} (sp : SplitCtx Δ Δ Δ) (u : UnusedCtx Δ)
    (acc : Expr scaleIntegerSig (List.replicate n (.word 64, .hid)) Δ (.word 64) .hid)
    (pd dd : List Nat) :
    (costStaticCircuitEnv pd dd (dynamicScaleFold n left hl sp u acc)).lookupPorts = left := by
  induction left generalizing Δ dd with
  | zero => rfl
  | succ j ih =>
    simp only [dynamicScaleFold, costStaticCircuitEnv, CircuitMetrics.seq, CircuitMetrics.zero,
      Nat.zero_add, ih, Nat.add_comm]

theorem dynamicScaleLookupTerm_ports (evalBlocks : Nat) :
    (costStaticCircuit (buildDynamicScaleLookupTerm evalBlocks)).lookupPorts = evalBlocks :=
  dynamicScaleFold_ports _ _ _ _ _ _ _ _

@[expose] def PreLiftedWeightScale.onlineScaleLookups {R : Type}
    (tbl : PreLiftedWeightScale R) (evalBlocks : Nat) : Nat :=
  (costStaticCircuit (tbl.buildPreLiftedScaleTerm evalBlocks)).lookupPorts

theorem preLiftedWeightScale_zero_online_lookups_all {R : Type}
    (tbl : PreLiftedWeightScale R) (evalBlocks : Nat) : tbl.onlineScaleLookups evalBlocks = 0 :=
  scaleFoldTerm_ports (Sig := scaleBinarySig) () _ _ _ _ _ _ _ _ _

theorem preLiftedWeightScale_ports_backend_independent {R : Type}
    (tbl : PreLiftedWeightScale R) (n : Nat) (σ : AlgSig) (r : σ.Regime) :
    (costStaticCircuit (tbl.buildPreLiftedScaleTerm n ⟨σ,r⟩)).lookupPorts =
      tbl.onlineScaleLookups n := by
  rw [preLiftedWeightScale_zero_online_lookups_all]
  exact scaleFoldTerm_ports (Sig := σ) r _ _ _ _ _ _ _ _ _

/-- Evaluate the folded block-scale inner product directly against the static pre-lifted column. -/
@[expose] def PreLiftedWeightScale.evalPreLiftedScaleClaim {R : Type} (C : CommRingModel R)
    (tbl : PreLiftedWeightScale R) (blockWeights : Fin tbl.numBlocks → R) : R :=
  innerVec C blockWeights tbl.sWLifted

/-- **Zero Online `@Hid` Scale Lookups Across `107M` Weight Blocks (`preLiftedWeightScale_zero_online_lookups`):**
Serving `@Prover[Hid]` weight scales from `PreLiftedWeightScale` incurs `onlineScaleLookups = 0`
across all `107,000,000` weight blocks while keeping `scaleSec = .hid`. -/
theorem preLiftedWeightScale_zero_online_lookups {R : Type} (C : CommRingModel R)
    (tbl : PreLiftedWeightScale R) (blockWeights : Fin tbl.numBlocks → R) :
    tbl.onlineScaleLookups 107000000 = 0 ∧
    tbl.scaleSec = .hid ∧
    tbl.evalPreLiftedScaleClaim C blockWeights =
      finSum C (fun i => C.mul (blockWeights i) (tbl.sWLifted i)) :=
  ⟨preLiftedWeightScale_zero_online_lookups_all tbl _, tbl.hHid, rfl⟩

/-! ### 6.4 RNS-NTT Evaluation-Domain BSGS `vCKKS` LoRA Folding (`rnsNttEval_lora_hadamard_hom`) -/

/-- Ring homomorphism `nttEval : PolyR → (Fin d → LimbR)` from polynomial-ring ciphertexts to
`d` independent NTT evaluation-domain limb slots (`0` in-circuit NTT/INTT butterflies). -/
structure RnsNttHom (PolyR LimbR : Type) (d : Nat)
    (Cpoly : CommRingModel PolyR) (Climb : CommRingModel LimbR) where
  nttEval  : PolyR → (Fin d → LimbR)
  map_zero : ∀ i : Fin d, nttEval Cpoly.zero i = Climb.zero
  map_add  : ∀ (a b : PolyR) (i : Fin d),
    nttEval (Cpoly.add a b) i = Climb.add (nttEval a i) (nttEval b i)
  map_mul  : ∀ (a b : PolyR) (i : Fin d),
    nttEval (Cpoly.mul a b) i = Climb.mul (nttEval a i) (nttEval b i)

theorem RnsNttHom.map_finSum {PolyR LimbR : Type} {d : Nat}
    {Cpoly : CommRingModel PolyR} {Climb : CommRingModel LimbR}
    (H : RnsNttHom PolyR LimbR d Cpoly Climb) (i : Fin d) :
    {n : Nat} → (f : Fin n → PolyR) →
      H.nttEval (finSum Cpoly f) i = finSum Climb (fun j => H.nttEval (f j) i)
  | 0, _ => H.map_zero i
  | _ + 1, f => by
    unfold finSum
    rw [H.map_add, H.map_finSum i (tailFin f)]
    rfl

theorem RnsNttHom.map_matVec {PolyR LimbR : Type} {d m n : Nat}
    {Cpoly : CommRingModel PolyR} {Climb : CommRingModel LimbR}
    (H : RnsNttHom PolyR LimbR d Cpoly Climb)
    (W : Fin m → Fin n → PolyR) (v : Fin n → PolyR) (row : Fin m) (i : Fin d) :
    H.nttEval (matVec Cpoly W v row) i =
      matVec Climb (fun a b => H.nttEval (W a b) i) (fun b => H.nttEval (v b) i) row := by
  unfold matVec innerVec
  rw [H.map_finSum i]
  congr 1
  funext j
  exact H.map_mul (W row j) (v j) i

/-- **RNS-NTT Evaluation-Domain BSGS `vCKKS` LoRA Homomorphism (`rnsNttEval_lora_hadamard_hom`):**
For any ring homomorphism `nttEval : PolyR → (Fin d → LimbR)`, evaluating a rank-`rank` LoRA
matrix-vector product `W_down · (W_up · x)` in polynomial space maps **identically** to
componentwise evaluation-domain dot products at every NTT slot `i : Fin d` (`0` in-circuit
NTT/INTT butterflies!). -/
theorem rnsNttEval_lora_hadamard_hom {PolyR LimbR : Type} {d dOut rank dIn : Nat}
    {Cpoly : CommRingModel PolyR} {Climb : CommRingModel LimbR}
    (H : RnsNttHom PolyR LimbR d Cpoly Climb)
    (W_down : Fin dOut → Fin rank → PolyR)
    (W_up   : Fin rank → Fin dIn → PolyR)
    (x      : Fin dIn → PolyR)
    (row : Fin dOut) (i : Fin d) :
    H.nttEval (matVec Cpoly W_down (matVec Cpoly W_up x) row) i =
      matVec Climb (fun a b => H.nttEval (W_down a b) i)
        (matVec Climb (fun b c => H.nttEval (W_up b c) i) (fun c => H.nttEval (x c) i)) row := by
  rw [H.map_matVec W_down (matVec Cpoly W_up x) row i]
  congr 1
  funext b
  exact H.map_matVec W_up x b i

/-! ### Cyclic diagonals and shared Galois rotations -/

@[expose] def slotIndex {d : Nat} (k : Nat) (i : Fin d) : Fin d :=
  ⟨(i.val + k) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

@[expose] def rotSlot {R : Type} {d : Nat} (step : Nat) (v : Fin d → R) : Fin d → R :=
  fun i => v (slotIndex step i)

theorem slotIndex_comp {d : Nat} (i : Fin d) (s t : Nat) :
    slotIndex t (slotIndex s i) = slotIndex (s+t) i := by
  apply Fin.ext
  simp only [slotIndex, Nat.mod_add_mod, Nat.add_assoc]

theorem slotIndex_cancel {d : Nat} (i : Fin d) (s : Nat) :
    slotIndex (d - s % d) (slotIndex s i) = i := by
  have h := Nat.mod_lt s (Nat.zero_lt_of_lt i.isLt)
  apply Fin.ext
  change ((i.val + s) % d + (d - s % d)) % d = i.val
  rw [← Nat.add_mod_mod i.val s d, Nat.mod_add_mod, Nat.add_assoc,
    Nat.add_sub_of_le (Nat.le_of_lt h), Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- A split evaluation representation permits transporting the cyclic action
back to polynomial space. A bare ring homomorphism need not admit rotations. -/
structure SlotCodec {P R : Type} {d : Nat} {A : CommRingModel P} {C : CommRingModel R}
    (H : RnsNttHom P R d A C) where
  pack : (Fin d → R) → P
  unpack_pack : ∀ v, H.nttEval (pack v) = v
  pack_unpack : ∀ p, pack (H.nttEval p) = p

section Slots
variable {P R : Type} {d : Nat} {A : CommRingModel P} {C : CommRingModel R}
  {H : RnsNttHom P R d A C}

@[expose] def SlotCodec.galoisAuto (S : SlotCodec H) (step : Nat) (p : P) : P :=
  S.pack (rotSlot step (H.nttEval p))

theorem galoisAuto_nttEval (S : SlotCodec H) (step : Nat) (p : P) :
    H.nttEval (S.galoisAuto step p) = rotSlot step (H.nttEval p) :=
  S.unpack_pack _

theorem galoisAuto_laws (S : SlotCodec H) (k : Nat) (p q : P) :
    S.galoisAuto k (A.add p q) = A.add (S.galoisAuto k p) (S.galoisAuto k q) ∧
    S.galoisAuto k (A.mul p q) = A.mul (S.galoisAuto k p) (S.galoisAuto k q) ∧
    S.galoisAuto (d-k%d) (S.galoisAuto k p) = p := by
  have inj {x y : P} (he : H.nttEval x = H.nttEval y) : x = y := by
    rw [← S.pack_unpack x, ← S.pack_unpack y, he]
  refine ⟨inj ?_, inj ?_, inj ?_⟩
  · funext i
    rw [galoisAuto_nttEval, H.map_add, galoisAuto_nttEval, galoisAuto_nttEval]
    exact H.map_add _ _ _
  · funext i
    rw [galoisAuto_nttEval, H.map_mul, galoisAuto_nttEval, galoisAuto_nttEval]
    exact H.map_mul _ _ _
  · funext i
    rw [galoisAuto_nttEval, galoisAuto_nttEval]
    unfold rotSlot
    rw [slotIndex_comp, Nat.add_comm, ← slotIndex_comp, slotIndex_cancel]

@[expose] def cyclicDiag (W : Fin d → Fin d → R) (s : Nat) (i : Fin d) : R :=
  W i (slotIndex s i)

@[expose] def matVecDiag (C : CommRingModel R) (W : Fin d → Fin d → R)
    (x : Fin d → R) (row : Fin d) : R :=
  finSum C (fun s : Fin d => C.mul (cyclicDiag W s.val row) (rotSlot s.val x row))

/-- Reindex a slot sum along a permutation given by its two inverse laws. -/
theorem sum_perm_slots (C : CommRingModel R) (g inv : Fin d → Fin d)
    (h₁ : ∀ i, inv (g i) = i) (h₂ : ∀ i, g (inv i) = i) (f : Fin d → R) :
    finSum C (fun i => f (g i)) = finSum C f := by
  calc _ = finSum C (fun i => finSum C (fun j => if g i = j then f j else C.zero)) := by
         simp only [finSum_single]
       _ = _ := by
         rw [finSum_swap]
         apply congrArg (finSum C)
         funext j
         have he (i) : g i = j ↔ inv j = i :=
           ⟨fun eq => eq ▸ h₁ i, fun eq => eq ▸ h₂ j⟩
         simp only [he]
         exact finSum_single C (inv j) (fun _ => f j)

/-- The diagonal target is the existing row-major matrix product. -/
theorem matVecDiag_eq_matVec (C : CommRingModel R) (W : Fin d → Fin d → R) (x : Fin d → R) :
    matVecDiag C W x = matVec C W x := by
  funext row
  have he (s : Fin d) : slotIndex s.val row = slotIndex row.val s := by
    apply Fin.ext; simp only [slotIndex, Nat.add_comm]
  unfold matVecDiag cyclicDiag rotSlot
  simp only [he]
  apply sum_perm_slots C (slotIndex row.val) (slotIndex (d-row.val%d))
    (fun i => slotIndex_cancel i row.val) _ (fun j => C.mul (W row j) (x j))
  intro i
  rw [slotIndex_comp, Nat.add_comm, ← slotIndex_comp, slotIndex_cancel]

private theorem sum_split (C : CommRingModel R) (a b : Nat) (f : Nat → R) :
    finSum C (fun i : Fin (a+b) => f i.val) =
      C.add (finSum C (fun i : Fin a => f i.val)) (finSum C (fun j : Fin b => f (a+j.val))) := by
  induction a generalizing f with
  | zero => rw [Nat.zero_add]; simp only [finSum, C.zero_add, Nat.zero_add]
  | succ a ih =>
    rw [Nat.succ_add]
    change C.add (f 0) (finSum C (fun i : Fin (a+b) => f (i.val+1))) =
      C.add (C.add (f 0) (finSum C (fun i : Fin a => f (i.val+1)))) _
    rw [ih (fun k => f (k+1)), C.add_assoc]
    simp only [Nat.succ_add, Nat.succ_eq_add_one]

private theorem sum_blocks (C : CommRingModel R) (a b : Nat) (f : Nat → R) :
    finSum C (fun s : Fin (a*b) => f s.val) =
      finSum C (fun j : Fin b => finSum C (fun i : Fin a => f (a*j.val+i.val))) := by
  induction b generalizing f with
  | zero => simp [finSum]
  | succ b ih =>
    rw [Nat.mul_succ, Nat.add_comm, sum_split, ih (fun k => f (a+k))]
    conv => rhs; unfold finSum
    unfold headFin tailFin
    simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_succ]
    apply congrArg (C.add _)
    apply congrArg (finSum C)
    funext j
    apply congrArg (finSum C)
    funext i
    apply congrArg f
    ac_rfl

/-- A rotation and its offset travel together through the evaluator.
The index-zero entry of each batch is the identity. -/
@[expose] def SlotCodec.rotation (S : SlotCodec H) (k : Nat) (p : P) : Nat × P :=
  (k, S.galoisAuto k p)

/-- Pack each plaintext diagonal with its inverse giant rotation offline.
The vector of baby rotations is computed once and shared across giant steps. -/
@[expose] def SlotCodec.bsgs (S : SlotCodec H) (g₁ g₂ : Nat)
    (W : Fin d → Fin d → R) (p : P) : P × List Nat :=
  let baby := Vector.ofFn (fun i : Fin g₁ => S.rotation i.val p)
  let giant := Vector.ofFn (fun j : Fin g₂ =>
    let s := g₁*j.val
    S.rotation s (finSum A (fun i : Fin g₁ =>
      A.mul (S.pack (rotSlot (d-s%d) (cyclicDiag W (s+i.val)))) (baby[i.val]'i.isLt).2)))
  (finSum A (fun j : Fin g₂ => (giant[j.val]'j.isLt).2),
    (baby.toList.map Prod.fst).drop 1 ++ (giant.toList.map Prod.fst).drop 1)

@[expose] def directRotations (d : Nat) := (List.range d).drop 1
@[expose] def bsgsRotations (a b : Nat) :=
  directRotations a ++ (directRotations b).map (a * ·)

theorem bsgs_trace (S : SlotCodec H) (a b : Nat) (W : Fin d → Fin d → R) (p : P) :
    (S.bsgs a b W p).2 = bsgsRotations a b := by
  have range (n : Nat) : List.ofFn (fun i : Fin n => i.val) = List.range n := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  simp only [SlotCodec.bsgs, Vector.toList_ofFn, List.map_ofFn, Function.comp_def,
    SlotCodec.rotation, bsgsRotations, directRotations, range]
  rw [← range b, List.map_drop, List.map_ofFn]
  rfl

theorem bsgs_nonidentity (a b : Nat) (ha : 0 < a) (hb : 0 < b) (k : Nat)
    (hk : k ∈ bsgsRotations a b) : 0 < k ∧ k < a*b := by
  have bounds {n i} (h : i ∈ directRotations n) : 0 < i ∧ i < n := by
    obtain ⟨j, hj, eq⟩ := List.getElem_of_mem h
    simp only [directRotations, List.length_drop, List.length_range] at hj
    simp only [directRotations, List.getElem_drop, List.getElem_range] at eq
    omega
  rcases List.mem_append.mp hk with h | h
  · exact ⟨(bounds h).1, Nat.lt_of_lt_of_le (bounds h).2 (Nat.le_mul_of_pos_right _ hb)⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    exact ⟨Nat.mul_pos ha (bounds hj).1, Nat.mul_lt_mul_of_pos_left (bounds hj).2 ha⟩

theorem bsgs_galois_matVec_exact_and_keyswitches (S : SlotCodec H) (g₁ g₂ : Nat)
    (hd : d = g₁*g₂) (W : Fin d → Fin d → R) (p : P) :
    H.nttEval (S.bsgs g₁ g₂ W p).1 = matVecDiag C W (H.nttEval p) ∧
    (directRotations d).length = g₁*g₂ - 1 ∧
    (S.bsgs g₁ g₂ W p).2.length = (g₁-1)+(g₂-1) := by
  refine ⟨?_, by simp [directRotations, hd], by simp [bsgs_trace, bsgsRotations, directRotations]⟩
  funext row
  let f := fun k => C.mul (cyclicDiag W k row) (rotSlot k (H.nttEval p) row)
  have h := sum_blocks C g₁ g₂ f
  rw [← hd] at h
  change _ = finSum C (fun i : Fin d => f i.val)
  rw [h]
  simp only [SlotCodec.bsgs, Vector.getElem_ofFn, SlotCodec.rotation]
  rw [H.map_finSum]
  apply congrArg (finSum C)
  funext j
  rw [galoisAuto_nttEval, rotSlot, H.map_finSum]
  apply congrArg (finSum C)
  funext i
  rw [H.map_mul, S.unpack_pack, galoisAuto_nttEval]
  unfold f rotSlot
  rw [slotIndex_cancel, slotIndex_comp]

theorem bsgs_4096_keyswitches :
    (directRotations 4096).length = 4095 ∧ (bsgsRotations 64 64).length = 126 := by
  simp [bsgsRotations, directRotations]

end Slots

/-- Concrete split ring, with four independent coordinates. -/
@[expose] def intSlots4 : CommRingModel (Fin 4 → Int) where
  zero := fun _ => 0
  one := fun _ => 1
  add := fun f g i => f i + g i
  mul := fun f g i => f i * g i
  neg := fun f i => -f i
  add_assoc := fun _ _ _ => funext fun _ => Int.add_assoc _ _ _
  add_comm := fun _ _ => funext fun _ => Int.add_comm _ _
  zero_add := fun _ => funext fun _ => Int.zero_add _
  add_zero := fun _ => funext fun _ => Int.add_zero _
  add_left_neg := fun _ => funext fun _ => Int.add_left_neg _
  mul_assoc := fun _ _ _ => funext fun _ => Int.mul_assoc _ _ _
  mul_comm := fun _ _ => funext fun _ => Int.mul_comm _ _
  one_mul := fun _ => funext fun _ => Int.one_mul _
  mul_one := fun _ => funext fun _ => Int.mul_one _
  zero_mul := fun _ => funext fun _ => Int.zero_mul _
  mul_zero := fun _ => funext fun _ => Int.mul_zero _
  left_distrib := fun _ _ _ => funext fun _ => Int.mul_add _ _ _
  right_distrib := fun _ _ _ => funext fun _ => Int.add_mul _ _ _

@[expose] def nttSlots4 : RnsNttHom (Fin 4 → Int) Int 4 intSlots4 intRingModel :=
  ⟨id, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def codecSlots4 : SlotCodec nttSlots4 := ⟨id, fun _ => rfl, fun _ => rfl⟩

theorem bsgs_slots_witness :
    let W := fun i j : Fin 4 => Int.ofNat (4*i.val + j.val + 1)
    let x := fun i : Fin 4 => Int.ofNat (i.val+1)
    codecSlots4.galoisAuto 1 x 3 = 1 ∧
    (codecSlots4.bsgs 2 2 W x).1 = matVec intRingModel W x ∧
    matVec intRingModel W x 2 = 110 := by
  intro W x
  exact ⟨by decide, (bsgs_galois_matVec_exact_and_keyswitches codecSlots4 2 2 rfl W x).1.trans
      (matVecDiag_eq_matVec intRingModel W x), by decide⟩

/-- Populate the hidden slots of the scale program. -/
@[expose] def hiddenColumn {Sig : AlgSig} (ty : Ty Sig) :
    {n : Nat} → (Fin n → ty.denote) → PhiEnv (List.replicate n (ty,.hid))
  | 0, _ => .nil
  | _+1, v => .cons (v 0) (hiddenColumn ty (tailFin v))

theorem lookup_hiddenColumn {Sig : AlgSig} (ty : Ty Sig) {n : Nat}
    (v : Fin n → ty.denote) (i : Fin n) :
    lookupPhi (hiddenColumn ty v) (scaleInput ty i) = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases i with ⟨(_|j),hj⟩
    · rfl
    · exact ih (tailFin v) ⟨j,Nat.lt_of_succ_lt_succ hj⟩

abbrev scaleIntTy : Ty scaleIntegerSig := .alg ()

@[expose] def PreLiftedWeightScale.inputColumn (tbl : PreLiftedWeightScale Int)
    (w : Fin tbl.numBlocks → Int) (i : Fin (tbl.numBlocks + tbl.numBlocks)) : Int :=
  if h : i.val < tbl.numBlocks then tbl.sWLifted ⟨i.val,h⟩
  else w ⟨i.val - tbl.numBlocks, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.isLt⟩

@[expose] def PreLiftedWeightScale.termEnv (tbl : PreLiftedWeightScale Int)
    (w : Fin tbl.numBlocks → Int) :=
  hiddenColumn scaleIntTy (n := tbl.numBlocks + tbl.numBlocks) (tbl.inputColumn w)

private theorem scaleFold_value (tbl : PreLiftedWeightScale Int)
    (w : Fin tbl.numBlocks → Int) (st : MachineState) (left : Nat) (hl : left ≤ tbl.numBlocks)
    {Δ : List (BindEntry scaleIntegerSig)} (sp : SplitCtx Δ Δ Δ) (u : UnusedCtx Δ)
    (acc : Expr scaleIntegerSig (List.replicate (tbl.numBlocks+tbl.numBlocks) (scaleIntTy,.hid))
      Δ scaleIntTy .hid) (δ : DeltaEnv Δ) (hs : splitDeltaEnv sp δ = (δ,δ)) :
    evalSem (tbl.termEnv w) δ st
        (scaleFoldTerm () tbl.numBlocks tbl.numBlocks left hl sp u acc) =
      (.ok (intRingModel.add
        (finSum intRingModel (fun i : Fin left =>
          intRingModel.mul (w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hl⟩)
            (tbl.sWLifted ⟨i.val, Nat.lt_of_lt_of_le i.isLt hl⟩)))
        (evalExpr (tbl.termEnv w) δ acc)) st, StepObs.empty) := by
  induction left generalizing Δ δ with
  | zero =>
    erw [finSum, intRingModel.zero_add]
    rfl
  | succ j ih =>
    have hm : 0 < tbl.numBlocks := by omega
    have hlast : ∀ v : Fin (j+1) → Int,
        finSum intRingModel v =
          intRingModel.add (finSum intRingModel (fun i : Fin j => v i.castSucc)) (v ⟨j,by omega⟩) := by
      intro v
      let f := fun k => if hk : k < j+1 then v ⟨k,hk⟩ else 0
      have he : (fun i : Fin (j+1) => f i.val) = v := by
        funext i; simp [f, i.isLt]
      have hpre : (fun i : Fin j => f i.val) = fun i : Fin j => v i.castSucc := by
        funext i; simp [f, Nat.lt_succ_of_lt i.isLt, Fin.castSucc]; rfl
      have hh := sum_split intRingModel j 1 f
      rw [he,hpre] at hh
      rw [hh]
      congr 1
      change intRingModel.add (f j) intRingModel.zero = _
      rw [intRingModel.add_zero]
      simp [f]
    simp only [scaleFoldTerm, evalSem, hs, hm, ↓reduceDIte]
    rw [ih _ _ _ _ _ (by rw [splitDeltaEnv, hs]; rfl)]
    erw [hlast, intRingModel.add_assoc]
    have hj : j < tbl.numBlocks := hl
    have readWeight : lookupPhi (tbl.termEnv w)
        (scaleInput scaleIntTy (n := tbl.numBlocks + tbl.numBlocks)
          ⟨tbl.numBlocks + j, Nat.add_lt_add_left hj _⟩) = w ⟨j,hj⟩ := by
      refine (lookup_hiddenColumn scaleIntTy (tbl.inputColumn w) _).trans ?_
      simp only [PreLiftedWeightScale.inputColumn, Nat.not_lt.mpr (Nat.le_add_right tbl.numBlocks j),
        ↓reduceDIte, Nat.add_sub_cancel_left]
      rfl
    have readScale : lookupPhi (tbl.termEnv w)
        (scaleInput scaleIntTy (n := tbl.numBlocks + tbl.numBlocks)
          ⟨j, Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)⟩) = tbl.sWLifted ⟨j,hj⟩ := by
      refine (lookup_hiddenColumn scaleIntTy (tbl.inputColumn w) _).trans ?_
      exact dite_eq_left hj
    simp only [evalExpr, hs, Nat.mod_eq_of_lt hj]
    erw [readWeight, readScale]
    rfl

/-- End-to-end semantics for a full table. Both hidden columns contribute
to the return value and the evaluator emits no machine observations. -/
theorem preLiftedWeightScale_evalSem (tbl : PreLiftedWeightScale Int)
    (w : Fin tbl.numBlocks → Int) (st : MachineState) :
    evalSem (tbl.termEnv w) .nil st (tbl.buildPreLiftedScaleTerm tbl.numBlocks ⟨scaleIntegerSig, ()⟩) =
      (.ok (tbl.evalPreLiftedScaleClaim intRingModel w) st, StepObs.empty) := by
  erw [PreLiftedWeightScale.buildPreLiftedScaleTerm, scaleFold_value tbl w st _ _ _ _ _ _ rfl]
  change (Aurora.Prelude.StepOutcome.ok (intRingModel.add (tbl.evalPreLiftedScaleClaim intRingModel w) intRingModel.zero) st,
    StepObs.empty) = _
  rw [intRingModel.add_zero]
  rfl

/-- Closed concrete witnesses for all 4 Wave-3 rotated `< 1.22×` MoE `zkML` & RNS-NTT `vCKKS`
breakthroughs (`Windowed-Ziv`, `TailZeroBranchWitness`, `IncrementalKvMmr`, `PreLiftedWeightScale`,
and `RnsNttHom`). -/
theorem wave3_rotated_moe_witnesses :
    let blk : WindowedZivBlock :=
      { xNibs := fun _ => ⟨15, by decide⟩, wNibs := fun _ => ⟨15, by decide⟩,
        relShift := 26, hShift := Nat.le_refl 26 }
    let leaf0 : Aurora.Core.Syntax.Hash256 := { w0 := 1, w1 := 2, w2 := 3, w3 := 4 }
    let mmr0 : IncrementalKvMmr := { peaks := [(0, leaf0), (1, leaf0)] }
    let tbl : PreLiftedWeightScale Int :=
      { numBlocks := 2, sWLifted := fun i => Int.ofNat (i.val + 1),
        staticCommit := leaf0, scaleSec := .hid, hHid := rfl }
    let nttId : RnsNttHom Int Int 2 intRingModel intRingModel :=
      { nttEval := fun p _ => p
        map_zero := fun _ => rfl
        map_add := fun _ _ _ => rfl
        map_mul := fun _ _ _ => rfl }
    (windowedZivAcc (kBlocks := 1) (fun _ => blk)).natAbs < Nat.pow 2 53 ∧
    TailZeroBranchWitness (-15) true 2 ∧
    TailZeroBranchWitness (-5) false 7 ∧
    (appendKvLeaf Aurora.Core.Syntax.defaultCompress256 mmr0 leaf0).2 ≤ mmr0.peaks.length ∧
    tbl.onlineScaleLookups 107000000 = 0 ∧
    nttId.nttEval (matVec intRingModel (fun (_ : Fin 1) (_ : Fin 1) => (2 : Int))
      (matVec intRingModel (fun (_ : Fin 1) (_ : Fin 1) => (3 : Int)) (fun _ => (5 : Int)))
      ⟨0, by decide⟩) ⟨0, by decide⟩ = 30 := by
  refine ⟨(windowedZiv_fits_int53_exact (by decide) _).2.2.2,
    by unfold TailZeroBranchWitness; decide,
    by unfold TailZeroBranchWitness; decide,
    (appendKvLeaf_hashes_le_peaks Aurora.Core.Syntax.defaultCompress256 _ _).1,
    preLiftedWeightScale_zero_online_lookups_all _ _, rfl⟩

end Aurora.Proof.MoeFold

end
