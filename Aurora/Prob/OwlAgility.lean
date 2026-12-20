module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax
public import Aurora.Prob.FinProb

/-!
# `Aurora.Prob.OwlAgility` — Bunched Open-World UC Emulation & `Genealogy` Cryptographic Agility

Mechanizes `AuroraOwl` with **zero Mathlib** and **zero `Classical.choice`** on all computational
definitions:

1. **Bunched Open-World UC Emulation (`UcModule`, `UcSim`, `UcEnv`, `ConeActive`, `UcEmulates`)**:
   - Models stateful reactive modules `UcModule In Out` with independent internal coin spaces,
     asynchronous randomized open-world environments `UcEnv In Out`, and reactive simulators
     `UcSim InA OutA InB OutB` with independent simulator coin spaces;
   - Models bunched parallel framing `parFrame M Frame` with disjoint Cartesian state
     `M.State × Frame.State` and independent product coins permitting arbitrary asynchronous
     interleaving across turns;
   - Makes assumption cones `cone : List CryptoPrimitiveTag` load-bearing via `ConeActive
     deprecated cone` inside `UcEmulates`, proving **`ucEmulates_trans`** (sequential composition
     `S₁.comp S₂` adds distinguishing advantages `ε₁ + ε₂` and concatenates assumption cones
     `C₁ ++ C₂`), **`ucEmulates_bunched_frame`** (framing any independent capability service
     `Frame` alongside `M₁` preserves UC emulation with **identical** advantage bound `ε` and zero
     global interference), **`deprecateAssumption_revokes_ucEmulates`** (deprecating any `tag ∈ cone`
     revokes `UcEmulates` while preserving orthogonal cones), and **`ucEmulates_otp_channel_witness`**
     (a concrete 1-bit OTP channel emulated with exact `0` TV distance by a non-identity simulator
     `otpChannelSim ≠ UcSim.id Bool Bool`, immediately revoked upon deprecating `.volePrg`).

2. **`Judge/Genealogy` Cryptographic Agility & Minimal Assumption-Cone Invalidation**:
   - Models cryptographic assumption tags `CryptoPrimitiveTag` (`sha3Qrom`, `moduleSisKappaGe2`,
     `rlweRankGe2`, `volePrg`, `rank1SmoothRingSis`, etc.), agile verification keys `AgileVk`
     carrying explicit `cone`, `assetId`, and `floorDigest : Hash256`, and `AgilityRegistry`;
   - Proves **`deprecateAssumption_minimal_invalidation`**: deprecating `tag` (e.g., retiring
     `rank1SmoothRingSis`) invalidates a previously valid VK **if and only if** `tag ∈ vk.cone`
     (zero collateral invalidation of `sha3Qrom` or `moduleSisKappaGe2` VKs);
   - Proves **`agileEpochUpgrade_preserves_assetId_and_floor`**: rolling multi-epoch migration
     from `vkOld` to `vkNew` preserves `assetId` fungibility and `floorDigest` exit reachability
     while eliminating compromised assumptions.
-/

public section

namespace Aurora.Prob.OwlAgility

open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Prob.FinProb

/-! ## 1. Cryptographic Assumption Tags & Bunched Open-World UC Emulation -/

/-- Cryptographic hardness assumption tag tracked in UC emulation cones and agile verification keys. -/
inductive CryptoPrimitiveTag where
  | sha3Qrom
  | moduleSisKappaGe2
  | rlweRankGe2
  | volePrg
  | rank1SmoothRingSis
  | mlKem768
  | mlDsa65
  | blake3Rom
  deriving DecidableEq, Repr, Inhabited

/-- Unpack a flat product sample index `Fin (a * b)` into `(Fin a, Fin b)`. -/
@[expose] def unpackPair {a b : Nat} (hb : 0 < b) (idx : Fin (a * b)) : Fin a × Fin b :=
  (⟨idx.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ idx.isLt)⟩,
   ⟨idx.val % b, Nat.mod_lt idx.val hb⟩)

/-- Pack `(Fin a, Fin b)` into a flat product sample index `Fin (a * b)`. -/
@[expose] def packPair {a b : Nat} (p : Fin a × Fin b) : Fin (a * b) :=
  ⟨p.1.val * b + p.2.val, by
    have h1 : p.1.val * b + p.2.val < p.1.val * b + b := Nat.add_lt_add_left p.2.isLt _
    have h2 : p.1.val * b + b = (p.1.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
    have h3 : (p.1.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b p.1.isLt
    exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3⟩

private theorem packPair_unpackPair {a b : Nat} (hb : 0 < b) (idx : Fin (a * b)) :
    packPair (unpackPair hb idx) = idx := by
  apply Fin.ext
  dsimp only [packPair, unpackPair]
  rw [Nat.mul_comm (idx.val / b) b, Nat.div_add_mod]

private theorem packPair_unpackPair_eta {a b : Nat} (hb : 0 < b) (idx : Fin (a * b)) :
    packPair ((unpackPair hb idx).1, (unpackPair hb idx).2) = idx :=
  packPair_unpackPair hb idx

private theorem unpackPair_packPair {a b : Nat} (hb : 0 < b) (p : Fin a × Fin b) :
    unpackPair hb (packPair p) = p := by
  apply Prod.ext
  · apply Fin.ext
    dsimp only [unpackPair, packPair]
    rw [Nat.add_comm (p.1.val * b) p.2.val, Nat.add_mul_div_right _ _ hb,
        Nat.div_eq_of_lt p.2.isLt, Nat.zero_add]
  · apply Fin.ext
    dsimp only [unpackPair, packPair]
    rw [Nat.add_comm (p.1.val * b) p.2.val, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt p.2.isLt]

/-- Reactive stateful input/output UC module (`In ↦ Out` over internal state `State` and
independent internal uniform coin space `Fin coins`). -/
structure UcModule (In Out : Type) where
  State    : Type
  coins    : Nat
  coinsPos : 0 < coins
  init     : Fin coins → State
  step     : State → In → State × Out

/-- Multi-turn trace execution of a `UcModule` starting from arbitrary state `st`. -/
@[expose] def UcModule.runTraceFrom {In Out : Type} (M : UcModule In Out) :
    M.State → List In → M.State × List Out
  | st, [] => (st, [])
  | st, x :: xs =>
    let (st', y) := M.step st x
    let (stFinal, ys) := M.runTraceFrom st' xs
    (stFinal, y :: ys)

/-- Multi-turn trace execution of a `UcModule` starting from `M.init ω`. -/
@[expose] def UcModule.runTrace {In Out : Type} (M : UcModule In Out) (xs : List In)
    (ω : Fin M.coins := ⟨0, M.coinsPos⟩) : M.State × List Out :=
  M.runTraceFrom (M.init ω) xs

/-- Bunched parallel framing of independent disjoint-state modules `M` and `Frame`
(`State := M.State × Frame.State`, independent product coins `M.coins * Frame.coins`,
arbitrary asynchronous turn interleaving on `Sum`). -/
@[expose] def parFrame {In Out InF OutF : Type}
    (M : UcModule In Out) (Frame : UcModule InF OutF) :
    UcModule (Sum In InF) (Sum Out OutF) where
  State    := M.State × Frame.State
  coins    := M.coins * Frame.coins
  coinsPos := Nat.mul_pos M.coinsPos Frame.coinsPos
  init     := fun idx =>
    let (iM, iF) := unpackPair Frame.coinsPos idx
    (M.init iM, Frame.init iF)
  step     := fun (mSt, fSt) inp =>
    match inp with
    | .inl x =>
      let (mSt', out) := M.step mSt x
      ((mSt', fSt), .inl out)
    | .inr y =>
      let (fSt', outF) := Frame.step fSt y
      ((mSt, fSt'), .inr outF)

/-- Reactive UC simulator translating ideal interface `(InB, OutB)` to real interface `(InA, OutA)`
with independent internal uniform coin space `Fin simCoins`: each input in `InA` is either
answered locally (`.inl`) or translated into a single ideal query (`.inr`). -/
structure UcSim (InA OutA InB OutB : Type) where
  SimState    : Type
  simCoins    : Nat
  simCoinsPos : 0 < simCoins
  initSim     : Fin simCoins → SimState
  step        : SimState → InA → Sum (SimState × OutA) (InB × (OutB → SimState × OutA))

namespace UcSim

/-- Identity passthrough simulator. -/
@[expose] def id (In Out : Type) : UcSim In Out In Out where
  SimState    := Unit
  simCoins    := 1
  simCoinsPos := Nat.zero_lt_one
  initSim     := fun _ => ()
  step        := fun _ inp => .inr (inp, fun out => ((), out))

/-- Wrap an ideal module `M : UcModule InB OutB` inside simulator `S` to expose `(InA, OutA)`. -/
@[expose] def wrap {InA OutA InB OutB : Type}
    (S : UcSim InA OutA InB OutB) (M : UcModule InB OutB) : UcModule InA OutA where
  State    := S.SimState × M.State
  coins    := S.simCoins * M.coins
  coinsPos := Nat.mul_pos S.simCoinsPos M.coinsPos
  init     := fun idx =>
    let (iS, iM) := unpackPair M.coinsPos idx
    (S.initSim iS, M.init iM)
  step     := fun (sSt, mSt) inpA =>
    match S.step sSt inpA with
    | .inl (sSt', outA) => ((sSt', mSt), outA)
    | .inr (inpB, cont) =>
      let (mSt', outB) := M.step mSt inpB
      let (sSt', outA) := cont outB
      ((sSt', mSt'), outA)

/-- Sequential simulator composition `S₁ ∘ S₂`. -/
@[expose] def comp {InA OutA InB OutB InC OutC : Type}
    (S₁ : UcSim InA OutA InB OutB) (S₂ : UcSim InB OutB InC OutC) :
    UcSim InA OutA InC OutC where
  SimState    := S₁.SimState × S₂.SimState
  simCoins    := S₁.simCoins * S₂.simCoins
  simCoinsPos := Nat.mul_pos S₁.simCoinsPos S₂.simCoinsPos
  initSim     := fun idx =>
    let (i1, i2) := unpackPair S₂.simCoinsPos idx
    (S₁.initSim i1, S₂.initSim i2)
  step        := fun (s1, s2) inpA =>
    match S₁.step s1 inpA with
    | .inl (s1', outA) => .inl ((s1', s2), outA)
    | .inr (inpB, cont1) =>
      match S₂.step s2 inpB with
      | .inl (s2', outB) =>
        let (s1', outA) := cont1 outB
        .inl ((s1', s2'), outA)
      | .inr (inpC, cont2) =>
        .inr (inpC, fun outC =>
          let (s2', outB) := cont2 outC
          let (s1', outA) := cont1 outB
          ((s1', s2'), outA))

/-- Lift simulator `S` across an independent framed capability service `(InF, OutF)`. -/
@[expose] def liftFrame {InA OutA InB OutB : Type} [Inhabited OutA]
    (S : UcSim InA OutA InB OutB) (InF OutF : Type) :
    UcSim (Sum InA InF) (Sum OutA OutF) (Sum InB InF) (Sum OutB OutF) where
  SimState    := S.SimState
  simCoins    := S.simCoins
  simCoinsPos := S.simCoinsPos
  initSim     := S.initSim
  step        := fun sSt inp =>
    match inp with
    | .inl inpA =>
      match S.step sSt inpA with
      | .inl (sSt', outA) => .inl (sSt', .inl outA)
      | .inr (inpB, cont) =>
        .inr (.inl inpB, fun outSum =>
          match outSum with
          | .inl outB =>
            let (sSt', outA) := cont outB
            (sSt', .inl outA)
          | .inr outF => (sSt, .inr outF))
    | .inr inpF =>
      .inr (.inr inpF, fun outSum =>
        match outSum with
        | .inl _ => (sSt, .inl default)
        | .inr outF => (sSt, .inr outF))

end UcSim

/-- Open-world randomized multi-turn distinguishing environment against `(In, Out)`. -/
structure UcEnv (In Out : Type) where
  EnvState  : Type
  coins     : Nat
  coinsPos  : 0 < coins
  initEnv   : Fin coins → EnvState
  turns     : Nat
  stepEnv   : EnvState → Sum Bool (In × (Out → EnvState))
  decideBit : EnvState → Bool

/-- Run `t` interactive turns between module `M` and environment `E`. -/
@[expose] def runUcAux {In Out : Type} (M : UcModule In Out) (E : UcEnv In Out) :
    Nat → M.State → E.EnvState → Bool
  | 0, _, eSt => E.decideBit eSt
  | t + 1, mSt, eSt =>
    match E.stepEnv eSt with
    | .inl b => b
    | .inr (inp, cont) =>
      let (mSt', out) := M.step mSt inp
      runUcAux M E t mSt' (cont out)

/-- Output bit distribution `SampleDist Bool` of environment `E` interacting with module `M`
over the independent joint coin space `Fin (M.coins * E.coins)`. -/
@[expose] def ucExecDist {In Out : Type} (M : UcModule In Out) (E : UcEnv In Out) :
    SampleDist Bool where
  card    := M.coins * E.coins
  cardPos := Nat.mul_pos M.coinsPos E.coinsPos
  sample  := fun idx =>
    let (iM, iE) := unpackPair E.coinsPos idx
    runUcAux M E E.turns (M.init iM) (E.initEnv iE)

/-- Internal fuel-bounded step folding simulator `S` into environment `E` (structural on `rem`). -/
@[expose] def pullbackAdvance {InA OutA InB OutB : Type}
    (E : UcEnv InA OutA) (S : UcSim InA OutA InB OutB) :
    Nat → E.EnvState → S.SimState →
    Sum Bool (InB × (OutB → Nat × E.EnvState × S.SimState))
  | 0, eSt, _ => .inl (E.decideBit eSt)
  | rem + 1, eSt, sSt =>
    match E.stepEnv eSt with
    | .inl b => .inl b
    | .inr (inpA, eCont) =>
      match S.step sSt inpA with
      | .inl (sSt', outA) => pullbackAdvance E S rem (eCont outA) sSt'
      | .inr (inpB, sCont) =>
        .inr (inpB, fun outB =>
          let (sSt', outA) := sCont outB
          (rem, eCont outA, sSt'))

/-- Pull environment `E` back through simulator `S` to produce an environment against `(InB, OutB)`. -/
@[expose] def UcEnv.pullback {InA OutA InB OutB : Type}
    (E : UcEnv InA OutA) (S : UcSim InA OutA InB OutB) : UcEnv InB OutB where
  EnvState  := Nat × E.EnvState × S.SimState
  coins     := S.simCoins * E.coins
  coinsPos  := Nat.mul_pos S.simCoinsPos E.coinsPos
  initEnv   := fun idx =>
    let (iS, iE) := unpackPair E.coinsPos idx
    (E.turns, E.initEnv iE, S.initSim iS)
  turns     := E.turns
  stepEnv   := fun (rem, eSt, sSt) => pullbackAdvance E S rem eSt sSt
  decideBit := fun (_, eSt, _) => E.decideBit eSt

/-- Internal fuel-bounded step absorbing framed service `Frame` into environment `E` (structural on `rem`). -/
@[expose] def absorbFrameAdvance {InA OutA InF OutF : Type}
    (E : UcEnv (Sum InA InF) (Sum OutA OutF)) (Frame : UcModule InF OutF) :
    Nat → E.EnvState → Frame.State →
    Sum Bool (InA × (OutA → Nat × E.EnvState × Frame.State))
  | 0, eSt, _ => .inl (E.decideBit eSt)
  | rem + 1, eSt, fSt =>
    match E.stepEnv eSt with
    | .inl b => .inl b
    | .inr (.inr inpF, eCont) =>
      let (fSt', outF) := Frame.step fSt inpF
      absorbFrameAdvance E Frame rem (eCont (.inr outF)) fSt'
    | .inr (.inl inpA, eCont) =>
      .inr (inpA, fun outA => (rem, eCont (.inl outA), fSt))

/-- Absorb an independent framed service `Frame` into environment `E`. -/
@[expose] def UcEnv.absorbFrame {InA OutA InF OutF : Type}
    (E : UcEnv (Sum InA InF) (Sum OutA OutF)) (Frame : UcModule InF OutF) : UcEnv InA OutA where
  EnvState  := Nat × E.EnvState × Frame.State
  coins     := Frame.coins * E.coins
  coinsPos  := Nat.mul_pos Frame.coinsPos E.coinsPos
  initEnv   := fun idx =>
    let (iF, iE) := unpackPair E.coinsPos idx
    (E.turns, E.initEnv iE, Frame.init iF)
  turns     := E.turns
  stepEnv   := fun (rem, eSt, fSt) => absorbFrameAdvance E Frame rem eSt fSt
  decideBit := fun (_, eSt, _) => E.decideBit eSt

private theorem runUcAux_comp_assoc {InA OutA InB OutB InC OutC : Type}
    (S₁ : UcSim InA OutA InB OutB) (S₂ : UcSim InB OutB InC OutC)
    (F : UcModule InC OutC) (E : UcEnv InA OutA) :
    (t : Nat) → (s1 : S₁.SimState) → (s2 : S₂.SimState) → (fSt : F.State) → (eSt : E.EnvState) →
    runUcAux ((S₁.comp S₂).wrap F) E t ((s1, s2), fSt) eSt =
      runUcAux (S₁.wrap (S₂.wrap F)) E t (s1, (s2, fSt)) eSt
  | 0, _, _, _, _ => rfl
  | t + 1, s1, s2, fSt, eSt => by
    simp only [runUcAux]
    cases E.stepEnv eSt with
    | inl b => rfl
    | inr p =>
      dsimp only [UcSim.wrap, UcSim.comp]
      cases S₁.step s1 p.1 with
      | inl l1 =>
        dsimp only
        exact runUcAux_comp_assoc S₁ S₂ F E t l1.1 s2 fSt (p.2 l1.2)
      | inr r1 =>
        dsimp only
        cases S₂.step s2 r1.1 with
        | inl l2 =>
          dsimp only
          exact runUcAux_comp_assoc S₁ S₂ F E t (r1.2 l2.2).1 l2.1 fSt (p.2 (r1.2 l2.2).2)
        | inr r2 =>
          dsimp only
          exact runUcAux_comp_assoc S₁ S₂ F E t
            (r1.2 (r2.2 (F.step fSt r2.1).2).2).1
            (r2.2 (F.step fSt r2.1).2).1
            (F.step fSt r2.1).1
            (p.2 (r1.2 (r2.2 (F.step fSt r2.1).2).2).2)

private theorem runUcAux_pullback {InA OutA InB OutB : Type}
    (S : UcSim InA OutA InB OutB) (M : UcModule InB OutB) (E : UcEnv InA OutA) :
    (rem t : Nat) → rem ≤ t → (sSt : S.SimState) → (mSt : M.State) → (eSt : E.EnvState) →
    runUcAux (S.wrap M) E rem (sSt, mSt) eSt =
      runUcAux M (E.pullback S) t mSt (rem, eSt, sSt)
  | 0, 0, _, _, _, _ => rfl
  | 0, t' + 1, _, _, _, _ => rfl
  | rem' + 1, 0, hLe, _, _, _ => by cases hLe
  | rem' + 1, t' + 1, hLe, sSt, mSt, eSt => by
    have hLe' : rem' ≤ t' := Nat.le_of_succ_le_succ hLe
    have hLeFull : rem' ≤ t' + 1 := Nat.le_trans hLe' (Nat.le_succ t')
    simp only [runUcAux, UcEnv.pullback, pullbackAdvance]
    cases hStepE : E.stepEnv eSt with
    | inl b => rfl
    | inr p =>
      dsimp only [UcSim.wrap]
      cases hStepS : S.step sSt p.1 with
      | inl l =>
        dsimp only
        have ih := runUcAux_pullback S M E rem' (t' + 1) hLeFull l.1 mSt (p.2 l.2)
        exact ih
      | inr r =>
        dsimp only
        exact runUcAux_pullback S M E rem' t' hLe'
          (r.2 (M.step mSt r.1).2).1 (M.step mSt r.1).1 (p.2 (r.2 (M.step mSt r.1).2).2)

private theorem runUcAux_absorbFrame_direct {InA OutA InF OutF : Type}
    (M : UcModule InA OutA) (Frame : UcModule InF OutF)
    (E : UcEnv (Sum InA InF) (Sum OutA OutF)) :
    (rem t : Nat) → rem ≤ t → (mSt : M.State) → (fSt : Frame.State) → (eSt : E.EnvState) →
    runUcAux (parFrame M Frame) E rem (mSt, fSt) eSt =
      runUcAux M (E.absorbFrame Frame) t mSt (rem, eSt, fSt)
  | 0, 0, _, _, _, _ => rfl
  | 0, t' + 1, _, _, _, _ => rfl
  | rem' + 1, 0, hLe, _, _, _ => by cases hLe
  | rem' + 1, t' + 1, hLe, mSt, fSt, eSt => by
    have hLe' : rem' ≤ t' := Nat.le_of_succ_le_succ hLe
    have hLeFull : rem' ≤ t' + 1 := Nat.le_trans hLe' (Nat.le_succ t')
    simp only [runUcAux, UcEnv.absorbFrame, absorbFrameAdvance]
    cases hStepE : E.stepEnv eSt with
    | inl b => rfl
    | inr p =>
      rcases p with ⟨inp, eCont⟩
      cases inp with
      | inl inpA =>
        dsimp only [parFrame]
        exact runUcAux_absorbFrame_direct M Frame E rem' t' hLe'
          (M.step mSt inpA).1 fSt (eCont (.inl (M.step mSt inpA).2))
      | inr inpF =>
        dsimp only [parFrame]
        exact runUcAux_absorbFrame_direct M Frame E rem' (t' + 1) hLeFull
          mSt (Frame.step fSt inpF).1 (eCont (.inr (Frame.step fSt inpF).2))

private theorem runUcAux_absorbFrame_sim {InA OutA InB OutB InF OutF : Type} [Inhabited OutA]
    (S : UcSim InA OutA InB OutB) (M : UcModule InB OutB) (Frame : UcModule InF OutF)
    (E : UcEnv (Sum InA InF) (Sum OutA OutF)) :
    (rem t : Nat) → rem ≤ t → (sSt : S.SimState) → (mSt : M.State) →
    (fSt : Frame.State) → (eSt : E.EnvState) →
    runUcAux ((S.liftFrame InF OutF).wrap (parFrame M Frame)) E rem (sSt, (mSt, fSt)) eSt =
      runUcAux (S.wrap M) (E.absorbFrame Frame) t (sSt, mSt) (rem, eSt, fSt)
  | 0, 0, _, _, _, _, _ => rfl
  | 0, t' + 1, _, _, _, _, _ => rfl
  | rem' + 1, 0, hLe, _, _, _, _ => by cases hLe
  | rem' + 1, t' + 1, hLe, sSt, mSt, fSt, eSt => by
    have hLe' : rem' ≤ t' := Nat.le_of_succ_le_succ hLe
    have hLeFull : rem' ≤ t' + 1 := Nat.le_trans hLe' (Nat.le_succ t')
    simp only [runUcAux, UcEnv.absorbFrame, absorbFrameAdvance]
    cases hStepE : E.stepEnv eSt with
    | inl b => rfl
    | inr p =>
      rcases p with ⟨inp, eCont⟩
      cases inp with
      | inl inpA =>
        dsimp only [UcSim.wrap, UcSim.liftFrame, parFrame]
        cases hStepS : S.step sSt inpA with
        | inl l =>
          dsimp only
          exact runUcAux_absorbFrame_sim S M Frame E rem' t' hLe' l.1 mSt fSt (eCont (.inl l.2))
        | inr r =>
          dsimp only
          exact runUcAux_absorbFrame_sim S M Frame E rem' t' hLe'
            (r.2 (M.step mSt r.1).2).1 (M.step mSt r.1).1 fSt
            (eCont (.inl (r.2 (M.step mSt r.1).2).2))
      | inr inpF =>
        dsimp only [UcSim.wrap, UcSim.liftFrame, parFrame]
        exact runUcAux_absorbFrame_sim S M Frame E rem' (t' + 1) hLeFull
          sSt mSt (Frame.step fSt inpF).1 (eCont (.inr (Frame.step fSt inpF).2))

/-- Assumption-cone liveness predicate: every cryptographic primitive in `cone` is absent from
the deprecated policy list `deprecated`. -/
@[expose] def ConeActive (deprecated cone : List CryptoPrimitiveTag) : Prop :=
  ∀ tag ∈ cone, tag ∉ deprecated

/-- **Bunched Open-World UC Emulation Predicate (`UcEmulates`):**
Under deprecated-assumption policy `deprecated`, module `M₁` UC-emulates `M₂` via simulator `S`
within exact rational distinguishing advantage `ε` under cryptographic assumption cone `cone`
iff every assumption in `cone` is active (`ConeActive deprecated cone`) and for **every**
open-world multi-turn randomized environment `E`,
`TV(ucExecDist M₁ E, ucExecDist (S.wrap M₂) E) ≤ ε`. -/
@[expose] def UcEmulates {InA OutA InB OutB : Type}
    (deprecated : List CryptoPrimitiveTag)
    (M₁ : UcModule InA OutA) (M₂ : UcModule InB OutB)
    (S : UcSim InA OutA InB OutB) (ε : QProb)
    (cone : List CryptoPrimitiveTag) : Prop :=
  ConeActive deprecated cone ∧
  ∀ (E : UcEnv InA OutA),
    QProb.le (SampleDist.tv (ucExecDist M₁ E) (ucExecDist (S.wrap M₂) E)) ε

/-- **UC Transitivity (`ucEmulates_trans`):**
If `M₁` emulates `M₂` via `S₁` within advantage `ε₁` under assumption cone `C₁`, and `M₂` emulates
`F` via `S₂` within advantage `ε₂` under assumption cone `C₂` (both under policy `deprecated`),
then `M₁` emulates `F` via `S₁.comp S₂` within advantage **`ε₁ + ε₂`** under assumption cone
**`C₁ ++ C₂`**. -/
theorem ucEmulates_trans {InA OutA InB OutB InC OutC : Type}
    {deprecated : List CryptoPrimitiveTag}
    {M₁ : UcModule InA OutA} {M₂ : UcModule InB OutB} {F : UcModule InC OutC}
    {S₁ : UcSim InA OutA InB OutB} {S₂ : UcSim InB OutB InC OutC}
    {ε₁ ε₂ : QProb} {C₁ C₂ : List CryptoPrimitiveTag}
    (h₁ : UcEmulates deprecated M₁ M₂ S₁ ε₁ C₁)
    (h₂ : UcEmulates deprecated M₂ F S₂ ε₂ C₂) :
    UcEmulates deprecated M₁ F (S₁.comp S₂) (QProb.add ε₁ ε₂) (C₁ ++ C₂) := by
  refine ⟨?_, ?_⟩
  · intro tag hMem
    cases List.mem_append.mp hMem with
    | inl hIn1 => exact h₁.1 tag hIn1
    | inr hIn2 => exact h₂.1 tag hIn2
  · intro E
    have hZeroAssoc :
        (SampleDist.tv (ucExecDist (S₁.wrap (S₂.wrap F)) E)
                       (ucExecDist ((S₁.comp S₂).wrap F) E)).num = 0 := by
      let f : Fin ((S₁.simCoins * (S₂.simCoins * F.coins)) * E.coins) →
              Fin (((S₁.simCoins * S₂.simCoins) * F.coins) * E.coins) := fun idx =>
        let (iSM, iE) := unpackPair E.coinsPos idx
        let (i1, i2F) := unpackPair (Nat.mul_pos S₂.simCoinsPos F.coinsPos) iSM
        let (i2, iF)  := unpackPair F.coinsPos i2F
        packPair (packPair (packPair (i1, i2), iF), iE)
      let g : Fin (((S₁.simCoins * S₂.simCoins) * F.coins) * E.coins) →
              Fin ((S₁.simCoins * (S₂.simCoins * F.coins)) * E.coins) := fun jdx =>
        let (iCF, iE) := unpackPair E.coinsPos jdx
        let (i12, iF) := unpackPair F.coinsPos iCF
        let (i1, i2)  := unpackPair S₂.simCoinsPos i12
        packPair (packPair (i1, packPair (i2, iF)), iE)
      refine sampleDist_tv_zero_of_bijection
        (ucExecDist (S₁.wrap (S₂.wrap F)) E)
        (ucExecDist ((S₁.comp S₂).wrap F) E) ?_ f g ?_ ?_ ?_
      · dsimp only [ucExecDist, UcSim.wrap, UcSim.comp]
        rw [Nat.mul_assoc S₁.simCoins S₂.simCoins F.coins]
      · intro idx
        simp only [f, g, unpackPair_packPair, packPair_unpackPair_eta]
        exact packPair_unpackPair_eta _ idx
      · intro jdx
        simp only [f, g, unpackPair_packPair, packPair_unpackPair_eta]
        exact packPair_unpackPair_eta _ jdx
      · intro idx
        dsimp only [ucExecDist, UcSim.wrap, UcSim.comp, f]
        simp only [unpackPair_packPair]
        exact runUcAux_comp_assoc S₁ S₂ F E E.turns _ _ _ _
    have hZeroPullM2 :
        (SampleDist.tv (ucExecDist (S₁.wrap M₂) E)
                       (ucExecDist M₂ (E.pullback S₁))).num = 0 := by
      let f : Fin ((S₁.simCoins * M₂.coins) * E.coins) →
              Fin (M₂.coins * (S₁.simCoins * E.coins)) := fun idx =>
        let (iSM, iE) := unpackPair E.coinsPos idx
        let (iS, iM)  := unpackPair M₂.coinsPos iSM
        packPair (iM, packPair (iS, iE))
      let g : Fin (M₂.coins * (S₁.simCoins * E.coins)) →
              Fin ((S₁.simCoins * M₂.coins) * E.coins) := fun jdx =>
        let (iM, iSE) := unpackPair (Nat.mul_pos S₁.simCoinsPos E.coinsPos) jdx
        let (iS, iE)  := unpackPair E.coinsPos iSE
        packPair (packPair (iS, iM), iE)
      refine sampleDist_tv_zero_of_bijection
        (ucExecDist (S₁.wrap M₂) E)
        (ucExecDist M₂ (E.pullback S₁)) ?_ f g ?_ ?_ ?_
      · dsimp only [ucExecDist, UcSim.wrap, UcEnv.pullback]
        rw [Nat.mul_comm S₁.simCoins M₂.coins, Nat.mul_assoc]
      · intro idx
        simp only [f, g, unpackPair_packPair, packPair_unpackPair_eta]
        exact packPair_unpackPair_eta _ idx
      · intro jdx
        simp only [f, g, unpackPair_packPair, packPair_unpackPair_eta]
        exact packPair_unpackPair_eta _ jdx
      · intro idx
        dsimp only [ucExecDist, UcSim.wrap, UcEnv.pullback, f]
        simp only [unpackPair_packPair]
        exact (runUcAux_pullback S₁ M₂ E E.turns E.turns (Nat.le_refl _) _ _ _).symm
    have hZeroPullF :
        (SampleDist.tv (ucExecDist (S₂.wrap F) (E.pullback S₁))
                       (ucExecDist (S₁.wrap (S₂.wrap F)) E)).num = 0 := by
      let f : Fin ((S₂.simCoins * F.coins) * (S₁.simCoins * E.coins)) →
              Fin ((S₁.simCoins * (S₂.simCoins * F.coins)) * E.coins) := fun idx =>
        let (i2F, iSE) := unpackPair (Nat.mul_pos S₁.simCoinsPos E.coinsPos) idx
        let (iS, iE)   := unpackPair E.coinsPos iSE
        packPair (packPair (iS, i2F), iE)
      let g : Fin ((S₁.simCoins * (S₂.simCoins * F.coins)) * E.coins) →
              Fin ((S₂.simCoins * F.coins) * (S₁.simCoins * E.coins)) := fun jdx =>
        let (i12F, iE) := unpackPair E.coinsPos jdx
        let (iS, i2F)  := unpackPair (Nat.mul_pos S₂.simCoinsPos F.coinsPos) i12F
        packPair (i2F, packPair (iS, iE))
      refine sampleDist_tv_zero_of_bijection
        (ucExecDist (S₂.wrap F) (E.pullback S₁))
        (ucExecDist (S₁.wrap (S₂.wrap F)) E) ?_ f g ?_ ?_ ?_
      · dsimp only [ucExecDist, UcSim.wrap, UcEnv.pullback]
        rw [← Nat.mul_assoc, Nat.mul_comm (S₂.simCoins * F.coins) S₁.simCoins]
      · intro idx
        simp only [f, g, unpackPair_packPair, packPair_unpackPair_eta]
        exact packPair_unpackPair_eta _ idx
      · intro jdx
        simp only [f, g, unpackPair_packPair, packPair_unpackPair_eta]
        exact packPair_unpackPair_eta _ jdx
      · intro idx
        dsimp only [ucExecDist, UcSim.wrap, UcEnv.pullback, f]
        simp only [unpackPair_packPair]
        exact runUcAux_pullback S₁ (S₂.wrap F) E E.turns E.turns (Nat.le_refl _) _ _ _
    have hTri := sampleDistTv_triangle
      (ucExecDist M₁ E)
      (ucExecDist (S₁.wrap M₂) E)
      (ucExecDist (S₁.wrap (S₂.wrap F)) E)
    have hStep1 : QProb.le (SampleDist.tv (ucExecDist M₁ E) (ucExecDist (S₁.wrap M₂) E)) ε₁ :=
      h₁.2 E
    have hStep2 :
        QProb.le (SampleDist.tv (ucExecDist (S₁.wrap M₂) E) (ucExecDist (S₁.wrap (S₂.wrap F)) E)) ε₂ :=
      sampleDist_tv_le_of_zero_left hZeroPullM2
        (sampleDist_tv_le_of_zero_right hZeroPullF (h₂.2 (E.pullback S₁)))
    exact sampleDist_tv_le_of_zero_right hZeroAssoc
      (QProb.le_trans hTri (QProb.add_le_add hStep1 hStep2))

/-- **Bunched Open-World Framing (`ucEmulates_bunched_frame`):**
Framing an independent disjoint-state capability service `Frame` alongside `M₁` preserves UC
emulation with **identical** advantage bound `ε`, active assumption cone `C`, and zero global
state interference across arbitrary asynchronous interleavings. -/
theorem ucEmulates_bunched_frame {InA OutA InB OutB InF OutF : Type} [Inhabited OutA]
    {deprecated : List CryptoPrimitiveTag}
    {M₁ : UcModule InA OutA} {M₂ : UcModule InB OutB}
    {S : UcSim InA OutA InB OutB} {ε : QProb} {C : List CryptoPrimitiveTag}
    (Frame : UcModule InF OutF)
    (hEmul : UcEmulates deprecated M₁ M₂ S ε C) :
    UcEmulates deprecated (parFrame M₁ Frame) (parFrame M₂ Frame) (S.liftFrame InF OutF) ε C := by
  refine ⟨hEmul.1, ?_⟩
  intro E
  have hZeroLeft :
      (SampleDist.tv (ucExecDist (parFrame M₁ Frame) E)
                     (ucExecDist M₁ (E.absorbFrame Frame))).num = 0 := by
    let f : Fin ((M₁.coins * Frame.coins) * E.coins) →
            Fin (M₁.coins * (Frame.coins * E.coins)) := fun idx =>
      let (iMF, iE) := unpackPair E.coinsPos idx
      let (iM, iF)  := unpackPair Frame.coinsPos iMF
      packPair (iM, packPair (iF, iE))
    let g : Fin (M₁.coins * (Frame.coins * E.coins)) →
            Fin ((M₁.coins * Frame.coins) * E.coins) := fun jdx =>
      let (iM, iFE) := unpackPair (Nat.mul_pos Frame.coinsPos E.coinsPos) jdx
      let (iF, iE)  := unpackPair E.coinsPos iFE
      packPair (packPair (iM, iF), iE)
    refine sampleDist_tv_zero_of_bijection
      (ucExecDist (parFrame M₁ Frame) E)
      (ucExecDist M₁ (E.absorbFrame Frame)) ?_ f g ?_ ?_ ?_
    · dsimp only [ucExecDist, parFrame, UcEnv.absorbFrame]
      rw [Nat.mul_assoc]
    · intro idx
      simp only [f, g, unpackPair_packPair, packPair_unpackPair_eta]
      exact packPair_unpackPair_eta _ idx
    · intro jdx
      simp only [f, g, unpackPair_packPair, packPair_unpackPair_eta]
      exact packPair_unpackPair_eta _ jdx
    · intro idx
      dsimp only [ucExecDist, parFrame, UcEnv.absorbFrame, f]
      simp only [unpackPair_packPair]
      exact (runUcAux_absorbFrame_direct M₁ Frame E E.turns E.turns (Nat.le_refl _) _ _ _).symm
  have hZeroRight :
      (SampleDist.tv (ucExecDist (S.wrap M₂) (E.absorbFrame Frame))
                     (ucExecDist ((S.liftFrame InF OutF).wrap (parFrame M₂ Frame)) E)).num = 0 := by
    let f : Fin ((S.simCoins * M₂.coins) * (Frame.coins * E.coins)) →
            Fin ((S.simCoins * (M₂.coins * Frame.coins)) * E.coins) := fun idx =>
      let (iSM, iFE) := unpackPair (Nat.mul_pos Frame.coinsPos E.coinsPos) idx
      let (iS, iM)   := unpackPair M₂.coinsPos iSM
      let (iF, iE)   := unpackPair E.coinsPos iFE
      packPair (packPair (iS, packPair (iM, iF)), iE)
    let g : Fin ((S.simCoins * (M₂.coins * Frame.coins)) * E.coins) →
            Fin ((S.simCoins * M₂.coins) * (Frame.coins * E.coins)) := fun jdx =>
      let (iSMF, iE) := unpackPair E.coinsPos jdx
      let (iS, iMF)  := unpackPair (Nat.mul_pos M₂.coinsPos Frame.coinsPos) iSMF
      let (iM, iF)   := unpackPair Frame.coinsPos iMF
      packPair (packPair (iS, iM), packPair (iF, iE))
    refine sampleDist_tv_zero_of_bijection
      (ucExecDist (S.wrap M₂) (E.absorbFrame Frame))
      (ucExecDist ((S.liftFrame InF OutF).wrap (parFrame M₂ Frame)) E) ?_ f g ?_ ?_ ?_
    · dsimp only [ucExecDist, UcSim.wrap, UcSim.liftFrame, parFrame, UcEnv.absorbFrame]
      simp only [Nat.mul_assoc]
    · intro idx
      simp only [f, g, unpackPair_packPair, packPair_unpackPair_eta]
      exact packPair_unpackPair_eta _ idx
    · intro jdx
      simp only [f, g, unpackPair_packPair, packPair_unpackPair_eta]
      exact packPair_unpackPair_eta _ jdx
    · intro idx
      dsimp only [ucExecDist, UcSim.wrap, UcSim.liftFrame, parFrame, UcEnv.absorbFrame, f]
      simp only [unpackPair_packPair]
      exact runUcAux_absorbFrame_sim S M₂ Frame E E.turns E.turns (Nat.le_refl _) _ _ _ _
  exact sampleDist_tv_le_of_zero_left hZeroLeft
    (sampleDist_tv_le_of_zero_right hZeroRight (hEmul.2 (E.absorbFrame Frame)))

/-- **Assumption Deprecation Revokes / Preserves UC Emulation (`deprecateAssumption_revokes_ucEmulates`):**
Deprecating `tag` unconditionally revokes any UC emulation theorem whose assumption cone contains
`tag`, while preserving every UC emulation theorem whose assumption cone does not contain `tag`. -/
theorem deprecateAssumption_revokes_ucEmulates
    {InA OutA InB OutB : Type}
    (deprecated : List CryptoPrimitiveTag) (tag : CryptoPrimitiveTag)
    (M₁ : UcModule InA OutA) (M₂ : UcModule InB OutB)
    (S : UcSim InA OutA InB OutB) (ε : QProb) (cone : List CryptoPrimitiveTag) :
    (tag ∈ cone → ¬ UcEmulates (tag :: deprecated) M₁ M₂ S ε cone) ∧
    (tag ∉ cone → UcEmulates deprecated M₁ M₂ S ε cone →
      UcEmulates (tag :: deprecated) M₁ M₂ S ε cone) := by
  constructor
  · intro hIn hEmul
    exact hEmul.1 tag hIn (.head _)
  · intro hNotIn hEmul
    refine ⟨?_, hEmul.2⟩
    intro t ht hMem
    cases List.mem_cons.mp hMem with
    | inl hEq => exact hNotIn (hEq ▸ ht)
    | inr hOld => exact hEmul.1 t ht hOld

/-- Concrete stateful monotonic-counter `UcModule` used to witness `UcEmulates` and framing. -/
@[expose] def counterUcModule : UcModule Nat Nat where
  State    := Nat
  coins    := 1
  coinsPos := Nat.zero_lt_one
  init     := fun _ => 0
  step     := fun s n => (s + n, s + n)

/-- Closed concrete witness establishing `UcEmulates` on `counterUcModule` with `0` advantage. -/
theorem ucEmulates_counter_witness :
    UcEmulates [] counterUcModule counterUcModule (UcSim.id Nat Nat) QProb.zero [.sha3Qrom] := by
  refine ⟨(fun _ _ h => by cases h), ?_⟩
  intro E
  have hZero :
      (SampleDist.tv (ucExecDist counterUcModule E)
                     (ucExecDist ((UcSim.id Nat Nat).wrap counterUcModule) E)).num = 0 := by
    let f : Fin (1 * E.coins) → Fin ((1 * 1) * E.coins) := fun idx =>
      let (_, iE) := unpackPair E.coinsPos idx
      packPair (packPair (⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩), iE)
    let g : Fin ((1 * 1) * E.coins) → Fin (1 * E.coins) := fun jdx =>
      let (_, iE) := unpackPair E.coinsPos jdx
      packPair (⟨0, Nat.zero_lt_one⟩, iE)
    refine sampleDist_tv_zero_of_bijection
      (ucExecDist counterUcModule E)
      (ucExecDist ((UcSim.id Nat Nat).wrap counterUcModule) E) rfl f g ?_ ?_ ?_
    · intro idx
      dsimp only [ucExecDist, counterUcModule] at idx
      simp only [f, g, unpackPair_packPair]
      have h1 : (unpackPair E.coinsPos idx).1 = ⟨0, Nat.zero_lt_one⟩ := by
        apply Fin.ext; exact Nat.lt_one_iff.mp (unpackPair E.coinsPos idx).1.isLt
      rw [← h1]
      exact packPair_unpackPair_eta E.coinsPos idx
    · intro jdx
      dsimp only [ucExecDist, UcSim.wrap, UcSim.id, counterUcModule] at jdx
      simp only [f, g, unpackPair_packPair]
      have h1 : (unpackPair E.coinsPos jdx).1 = packPair (⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩) := by
        apply Fin.ext; exact Nat.lt_one_iff.mp (unpackPair E.coinsPos jdx).1.isLt
      rw [← h1]
      exact packPair_unpackPair_eta E.coinsPos jdx
    · intro idx
      dsimp only [ucExecDist, UcSim.wrap, UcSim.id, counterUcModule, f]
      simp only [unpackPair_packPair]
      have aux : ∀ (t : Nat) (s : Nat) (eSt : E.EnvState),
          runUcAux ((UcSim.id Nat Nat).wrap counterUcModule) E t ((), s) eSt =
            runUcAux counterUcModule E t s eSt := by
        intro t
        induction t with
        | zero => intro _ _; rfl
        | succ k ih =>
          intro s eSt
          simp only [runUcAux]
          cases E.stepEnv eSt with
          | inl b => rfl
          | inr p =>
            dsimp only [UcSim.wrap, UcSim.id]
            exact ih (counterUcModule.step s p.1).1 (p.2 (counterUcModule.step s p.1).2)
      exact aux E.turns 0 (E.initEnv (unpackPair E.coinsPos idx).2)
  exact sampleDist_tv_zero_le hZero

/-! ### 1.1 Non-Identity 1-Bit OTP Channel UC Emulation Witness -/

/-- Concrete 1-bit One-Time-Pad encrypted channel: samples a uniform 1-bit key `k ∈ {false, true}`
in its 2-point internal coin space (`coins = 2`), encrypts the first message `m : Bool` as
`xor m k`, and closes the one-time pad (`none`) on subsequent turns. -/
@[expose] def realOtpChannel : UcModule Bool Bool where
  State    := Option Bool
  coins    := 2
  coinsPos := by decide
  init     := fun idx => some (idx.val == 1)
  step     := fun st m =>
    match st with
    | some k => (none, xor m k)
    | none   => (none, false)

/-- Ideal zero-leakage channel: ignores the secret message `m : Bool` and emits `false`. -/
@[expose] def idealLeakageChannel : UcModule Bool Bool where
  State    := Unit
  coins    := 1
  coinsPos := Nat.zero_lt_one
  init     := fun _ => ()
  step     := fun _ _ => ((), false)

/-- Non-identity OTP simulator (`otpChannelSim ≠ UcSim.id Bool Bool`): samples an independent
uniform 1-bit ciphertext `r ∈ {false, true}` (`simCoins = 2`) without inspecting the secret
message `m`, invoking `idealLeakageChannel` only with dummy input `false`. -/
@[expose] def otpChannelSim : UcSim Bool Bool Bool Bool where
  SimState    := Option Bool
  simCoins    := 2
  simCoinsPos := by decide
  initSim     := fun idx => some (idx.val == 1)
  step        := fun st _m =>
    match st with
    | some r => .inr (false, fun _ => (none, r))
    | none   => .inr (false, fun out => (none, out))

/-- Witness that `otpChannelSim` is genuinely non-identity (`otpChannelSim ≠ UcSim.id Bool Bool`). -/
theorem otpChannelSim_ne_id : otpChannelSim ≠ UcSim.id Bool Bool := by
  intro h
  have hCoins : otpChannelSim.simCoins = (UcSim.id Bool Bool).simCoins :=
    congrArg UcSim.simCoins h
  exact absurd hCoins (by decide)

private def flipFin2 (b : Bool) (i : Fin 2) : Fin 2 :=
  if b then ⟨1 - i.val, by omega⟩ else i

private theorem flipFin2_invol (b : Bool) (i : Fin 2) : flipFin2 b (flipFin2 b i) = i := by
  cases b with
  | false => rfl
  | true =>
    rcases i with ⟨v, hv⟩
    apply Fin.ext
    simp only [flipFin2, ↓reduceIte]
    omega

private theorem flipFin2_bit (b : Bool) (i : Fin 2) :
    ((flipFin2 b i).val == 1) = xor b (i.val == 1) := by
  rcases i with ⟨v, hv⟩
  match v, hv, b with
  | 0, _, false => rfl
  | 0, _, true  => rfl
  | 1, _, false => rfl
  | 1, _, true  => rfl

private def firstOtpFlip (E : UcEnv Bool Bool) : Nat → E.EnvState → Bool
  | 0, _ => false
  | _ + 1, eSt =>
    match E.stepEnv eSt with
    | .inl _ => false
    | .inr (m, _) => m

private theorem runUcAux_otp_spent (E : UcEnv Bool Bool) :
    (t : Nat) → (eSt : E.EnvState) →
    runUcAux realOtpChannel E t none eSt =
      runUcAux (otpChannelSim.wrap idealLeakageChannel) E t (none, ()) eSt
  | 0, _ => rfl
  | t + 1, eSt => by
    simp only [runUcAux]
    cases E.stepEnv eSt with
    | inl b => rfl
    | inr p =>
      dsimp only [realOtpChannel, UcSim.wrap, otpChannelSim, idealLeakageChannel]
      exact runUcAux_otp_spent E t (p.2 false)

private theorem runUcAux_otp_fresh (E : UcEnv Bool Bool) (t : Nat) (eSt : E.EnvState) (k : Bool) :
    runUcAux realOtpChannel E t (some k) eSt =
      runUcAux (otpChannelSim.wrap idealLeakageChannel) E t
        (some (xor (firstOtpFlip E t eSt) k), ()) eSt := by
  cases t with
  | zero => rfl
  | succ t' =>
    simp only [runUcAux, firstOtpFlip]
    cases E.stepEnv eSt with
    | inl b => rfl
    | inr p =>
      dsimp only [realOtpChannel, UcSim.wrap, otpChannelSim, idealLeakageChannel]
      exact runUcAux_otp_spent E t' (p.2 (xor p.1 k))

/-- **Non-Identity OTP Channel UC Emulation & Assumption-Cone Revocation Witness
(`ucEmulates_otp_channel_witness`):**
Establishes that:
1. `otpChannelSim ≠ UcSim.id Bool Bool` (genuinely non-identity simulator ignoring secret `m`);
2. `UcEmulates [] realOtpChannel idealLeakageChannel otpChannelSim QProb.zero [.volePrg]`
   (exact `0` total-variation distance across every open-world multi-turn environment `E`); and
3. `¬ UcEmulates [.volePrg] realOtpChannel idealLeakageChannel otpChannelSim QProb.zero [.volePrg]`
   (deprecating `.volePrg` immediately revokes the UC emulation certificate). -/
theorem ucEmulates_otp_channel_witness :
    otpChannelSim ≠ UcSim.id Bool Bool ∧
    UcEmulates [] realOtpChannel idealLeakageChannel otpChannelSim QProb.zero [.volePrg] ∧
    ¬ UcEmulates [.volePrg] realOtpChannel idealLeakageChannel otpChannelSim QProb.zero [.volePrg] := by
  have hEmul :
      UcEmulates [] realOtpChannel idealLeakageChannel otpChannelSim QProb.zero [.volePrg] := by
    refine ⟨(fun _ _ h => by cases h), ?_⟩
    intro E
    have hZero :
        (SampleDist.tv (ucExecDist realOtpChannel E)
                       (ucExecDist (otpChannelSim.wrap idealLeakageChannel) E)).num = 0 := by
      let f : Fin (2 * E.coins) → Fin ((2 * 1) * E.coins) := fun idx =>
        let (kIdx, iE) := unpackPair E.coinsPos idx
        let b := firstOtpFlip E E.turns (E.initEnv iE)
        packPair (packPair (flipFin2 b kIdx, ⟨0, Nat.zero_lt_one⟩), iE)
      let g : Fin ((2 * 1) * E.coins) → Fin (2 * E.coins) := fun jdx =>
        let (sIdx, iE) := unpackPair E.coinsPos jdx
        let (rIdx, _)  := unpackPair Nat.zero_lt_one sIdx
        let b := firstOtpFlip E E.turns (E.initEnv iE)
        packPair (flipFin2 b rIdx, iE)
      refine sampleDist_tv_zero_of_bijection
        (ucExecDist realOtpChannel E)
        (ucExecDist (otpChannelSim.wrap idealLeakageChannel) E) ?_ f g ?_ ?_ ?_
      · rfl
      · intro idx
        simp only [f, g, unpackPair_packPair, flipFin2_invol]
        exact packPair_unpackPair_eta E.coinsPos idx
      · intro jdx
        dsimp only [ucExecDist, UcSim.wrap, otpChannelSim, idealLeakageChannel] at jdx
        simp only [f, g, unpackPair_packPair, flipFin2_invol]
        have hUnit : (unpackPair Nat.zero_lt_one (unpackPair E.coinsPos jdx).1).2 =
            ⟨0, Nat.zero_lt_one⟩ := by
          apply Fin.ext
          exact Nat.lt_one_iff.mp (unpackPair Nat.zero_lt_one (unpackPair E.coinsPos jdx).1).2.isLt
        rw [← hUnit, packPair_unpackPair_eta]
        exact packPair_unpackPair_eta E.coinsPos jdx
      · intro idx
        dsimp only [ucExecDist, realOtpChannel, UcSim.wrap, otpChannelSim, idealLeakageChannel, f]
        simp only [unpackPair_packPair, flipFin2_bit]
        exact (runUcAux_otp_fresh E E.turns (E.initEnv (unpackPair E.coinsPos idx).2)
          ((unpackPair E.coinsPos idx).1.val == 1)).symm
    exact sampleDist_tv_zero_le hZero
  have hRevoked :
      ¬ UcEmulates [.volePrg] realOtpChannel idealLeakageChannel otpChannelSim QProb.zero [.volePrg] :=
    (deprecateAssumption_revokes_ucEmulates [] .volePrg realOtpChannel idealLeakageChannel
      otpChannelSim QProb.zero [.volePrg]).1 (.head _)
  exact ⟨otpChannelSim_ne_id, hEmul, hRevoked⟩

/-! ## 2. `Judge/Genealogy` Cryptographic Agility & Minimal Assumption-Cone Invalidation -/

/-- Agile verification key carrying an explicit cryptographic assumption cone, fungible `assetId`,
and immutable exit-reachability `floorDigest : Hash256`. -/
structure AgileVk where
  vkId        : UInt64
  epoch       : Nat
  assetId     : UInt64
  floorDigest : Hash256
  cone        : List CryptoPrimitiveTag
  deriving DecidableEq, Repr, Inhabited

/-- Live cryptographic-agility registry tracking registered VKs and deprecated assumptions. -/
structure AgilityRegistry where
  vks        : List AgileVk
  deprecated : List CryptoPrimitiveTag
  deriving DecidableEq, Repr, Inhabited

/-- Computable admission check: `vk` is valid under `deprecated` iff none of its assumptions are deprecated. -/
@[expose] def vkValid (deprecated : List CryptoPrimitiveTag) (vk : AgileVk) : Bool :=
  vk.cone.all fun t => !memBool t deprecated

/-- Deprecate a single compromised cryptographic assumption `tag` in `reg`. -/
@[expose] def deprecateAssumption (tag : CryptoPrimitiveTag) (reg : AgilityRegistry) :
    AgilityRegistry :=
  { reg with deprecated := tag :: reg.deprecated }

private theorem vkValid_eq_true_iff (deprecated : List CryptoPrimitiveTag) (vk : AgileVk) :
    vkValid deprecated vk = true ↔ ∀ t ∈ vk.cone, t ∉ deprecated := by
  unfold vkValid
  rw [List.all_eq_true]
  constructor
  · intro h t ht
    have hb := h t ht
    rw [Bool.not_eq_true'] at hb
    exact (memBool_eq_false_iff t deprecated).mp hb
  · intro h t ht
    rw [Bool.not_eq_true']
    exact (memBool_eq_false_iff t deprecated).mpr (h t ht)

/-- **Minimal Assumption-Cone Invalidation (`deprecateAssumption_minimal_invalidation`):**
Deprecating assumption `tag` (e.g., retiring `rank1SmoothRingSis` after `ePrint 2026/3208`)
invalidates a previously valid verification key `vk` **if and only if** `tag ∈ vk.cone` —
guaranteeing zero collateral invalidation of orthogonal `sha3Qrom` or `moduleSisKappaGe2` VKs! -/
theorem deprecateAssumption_minimal_invalidation
    (reg : AgilityRegistry) (tag : CryptoPrimitiveTag) (vk : AgileVk)
    (hWasValid : vkValid reg.deprecated vk = true) :
    vkValid (deprecateAssumption tag reg).deprecated vk = false ↔ tag ∈ vk.cone := by
  have hPrev : ∀ t ∈ vk.cone, t ∉ reg.deprecated := (vkValid_eq_true_iff reg.deprecated vk).mp hWasValid
  constructor
  · intro hNowFalse
    by_cases hIn : tag ∈ vk.cone
    · exact hIn
    · exfalso
      have hNowTrue : vkValid (deprecateAssumption tag reg).deprecated vk = true := by
        rw [vkValid_eq_true_iff]
        intro t ht hMem
        cases List.mem_cons.mp hMem with
        | inl hEq => exact hIn (hEq ▸ ht)
        | inr hOld => exact hPrev t ht hOld
      rw [hNowTrue] at hNowFalse
      cases hNowFalse
  · intro hIn
    cases hVal : vkValid (deprecateAssumption tag reg).deprecated vk with
    | false => rfl
    | true =>
      exfalso
      have hNotDep := (vkValid_eq_true_iff _ vk).mp hVal tag hIn
      exact hNotDep (.head _)

/-- Zero-collateral corollary: any previously valid VK with `tag ∉ vk.cone` remains valid after
`deprecateAssumption tag reg`. -/
theorem deprecateAssumption_preserves_orthogonal_vk
    (reg : AgilityRegistry) (tag : CryptoPrimitiveTag) (vk : AgileVk)
    (hWasValid : vkValid reg.deprecated vk = true) (hNotIn : tag ∉ vk.cone) :
    vkValid (deprecateAssumption tag reg).deprecated vk = true := by
  cases hVal : vkValid (deprecateAssumption tag reg).deprecated vk with
  | true => rfl
  | false =>
    exact absurd ((deprecateAssumption_minimal_invalidation reg tag vk hWasValid).mp hVal) hNotIn

/-- Single rolling epoch upgrade step preserving `assetId` fungibility and `floorDigest` exit floor
while advancing epoch and ensuring `vkNew` is valid under `deprecated`. -/
@[expose] def ValidEpochStep (deprecated : List CryptoPrimitiveTag)
    (vkOld vkNew : AgileVk) : Prop :=
  vkOld.epoch < vkNew.epoch ∧
  vkNew.assetId = vkOld.assetId ∧
  vkNew.floorDigest = vkOld.floorDigest ∧
  vkValid deprecated vkNew = true

/-- Multi-epoch rolling migration chain from `vkStart` to `vkEnd` under post-deprecation policy `deprecated`. -/
inductive ValidEpochChain (deprecated : List CryptoPrimitiveTag) :
    AgileVk → AgileVk → Prop where
  | single {vkOld vkNew : AgileVk}
      (hStep : ValidEpochStep deprecated vkOld vkNew) :
      ValidEpochChain deprecated vkOld vkNew
  | step {vkStart vkMid vkEnd : AgileVk}
      (hHead : ValidEpochStep deprecated vkStart vkMid)
      (hTail : ValidEpochChain deprecated vkMid vkEnd) :
      ValidEpochChain deprecated vkStart vkEnd

/-- **Rolling Multi-Epoch Migration Preservation (`agileEpochUpgrade_preserves_assetId_and_floor`):**
Across any multi-epoch migration chain `ValidEpochChain deprecated vkOld vkNew` where
`compromised ∈ deprecated`:
1. `vkNew.assetId = vkOld.assetId` (fungible asset identity preserved),
2. `vkNew.floorDigest = vkOld.floorDigest` (immutable exit-floor digest preserved),
3. `vkOld.epoch < vkNew.epoch` (strict epoch progression),
4. `compromised ∉ vkNew.cone` (compromised primitive fully purged), and
5. `vkValid deprecated vkNew = true` (admitted under the updated agility registry). -/
theorem agileEpochUpgrade_preserves_assetId_and_floor
    {deprecated : List CryptoPrimitiveTag} {vkOld vkNew : AgileVk}
    (compromised : CryptoPrimitiveTag)
    (hComp : compromised ∈ deprecated)
    (hChain : ValidEpochChain deprecated vkOld vkNew) :
    vkNew.assetId = vkOld.assetId ∧
    vkNew.floorDigest = vkOld.floorDigest ∧
    vkOld.epoch < vkNew.epoch ∧
    compromised ∉ vkNew.cone ∧
    vkValid deprecated vkNew = true := by
  induction hChain with
  | @single a b hStep =>
    obtain ⟨hEp, hAsset, hFloor, hValid⟩ := hStep
    have hNotIn : compromised ∉ b.cone := by
      intro hIn
      exact (vkValid_eq_true_iff deprecated b).mp hValid compromised hIn hComp
    exact ⟨hAsset, hFloor, hEp, hNotIn, hValid⟩
  | @step a mid b hHead _ ih =>
    obtain ⟨hEp1, hAsset1, hFloor1, _⟩ := hHead
    obtain ⟨hAsset2, hFloor2, hEp2, hNotIn, hValid⟩ := ih
    exact ⟨hAsset2.trans hAsset1, hFloor2.trans hFloor1, Nat.lt_trans hEp1 hEp2, hNotIn, hValid⟩

/-! ### 2.1 Closed Concrete Agility & 2-Epoch Migration Witnesses -/

@[expose] def sampleFloorDigest : Hash256 :=
  ⟨0x1111222233334444, 0x5555666677778888, 0x9999aaaabbbbcccc, 0xddddeeeeffff0001⟩

@[expose] def legacySmoothSisVk : AgileVk where
  vkId        := 100
  epoch       := 1
  assetId     := 42
  floorDigest := sampleFloorDigest
  cone        := [.sha3Qrom, .rank1SmoothRingSis]

@[expose] def migratedModuleSisVk : AgileVk where
  vkId        := 101
  epoch       := 2
  assetId     := 42
  floorDigest := sampleFloorDigest
  cone        := [.sha3Qrom, .moduleSisKappaGe2]

@[expose] def finalHardenedVk : AgileVk where
  vkId        := 102
  epoch       := 3
  assetId     := 42
  floorDigest := sampleFloorDigest
  cone        := [.sha3Qrom, .moduleSisKappaGe2, .volePrg]

@[expose] def initialAgilityRegistry : AgilityRegistry where
  vks        := [legacySmoothSisVk, migratedModuleSisVk]
  deprecated := []

@[expose] def postRetirementRegistry : AgilityRegistry :=
  deprecateAssumption .rank1SmoothRingSis initialAgilityRegistry

/-- Closed witness establishing `ValidEpochStep`, `ValidEpochChain`, minimal invalidation of
`rank1SmoothRingSis`, zero collateral invalidation of `migratedModuleSisVk`, and 2-epoch
migration preserving `assetId = 42` and `floorDigest`. -/
theorem agility_eprint_retirement_witness :
    ValidEpochStep postRetirementRegistry.deprecated legacySmoothSisVk migratedModuleSisVk ∧
    ValidEpochChain postRetirementRegistry.deprecated legacySmoothSisVk finalHardenedVk ∧
    vkValid postRetirementRegistry.deprecated legacySmoothSisVk = false ∧
    vkValid postRetirementRegistry.deprecated migratedModuleSisVk = true ∧
    finalHardenedVk.assetId = legacySmoothSisVk.assetId ∧
    finalHardenedVk.floorDigest = legacySmoothSisVk.floorDigest := by
  have hStep1 : ValidEpochStep postRetirementRegistry.deprecated legacySmoothSisVk migratedModuleSisVk :=
    ⟨by decide, rfl, rfl, by decide⟩
  have hStep2 : ValidEpochStep postRetirementRegistry.deprecated migratedModuleSisVk finalHardenedVk :=
    ⟨by decide, rfl, rfl, by decide⟩
  exact ⟨hStep1, .step hStep1 (.single hStep2), by decide, by decide, rfl, rfl⟩

/-! ## Public lengths and independent-pad message views -/

/-- Distinct parties are incomparable. The top label represents a join of
unrelated secrets. Corruption identifies the corresponding atom with public. -/
inductive OwlLabel where
  | pub
  | secret (party : Nat)
  | top
  deriving DecidableEq, Repr

@[expose] def OwlLabel.normal (corrupted : List Nat) : OwlLabel → OwlLabel
  | .secret p => if p ∈ corrupted then .pub else .secret p
  | l => l

@[expose] def OwlLabel.le (corrupted : List Nat) (a b : OwlLabel) : Bool :=
  let x := a.normal corrupted
  let y := b.normal corrupted
  decide (x = .pub ∨ y = .top ∨ x = y)

@[expose] def OwlLabel.join (corrupted : List Nat) (a b : OwlLabel) : OwlLabel :=
  if a.le corrupted b then b else if b.le corrupted a then a else .top

@[expose] def OwlLabel.meet (corrupted : List Nat) (a b : OwlLabel) : OwlLabel :=
  if a.le corrupted b then a else if b.le corrupted a then b else .pub

theorem owlLabel_lattice (c : List Nat) (a b z : OwlLabel) :
    ((OwlLabel.join c a b).le c z = true ↔ a.le c z = true ∧ b.le c z = true) ∧
    (z.le c (OwlLabel.meet c a b) = true ↔ z.le c a = true ∧ z.le c b = true) := by
  unfold OwlLabel.join OwlLabel.meet
  split <;> simp only [OwlLabel.le, decide_eq_true_eq] at * <;> grind [OwlLabel.le, OwlLabel.normal]

theorem owl_secret_public_iff (c : List Nat) (p : Nat) :
    (OwlLabel.secret p).le c .pub = true ↔ p ∈ c := by
  by_cases h : p ∈ c <;> simp [OwlLabel.le, OwlLabel.normal, h]

/-- A message carries either a public constant size or the length of a named
party's buffer. The checker derives the label from the actual size source. -/
inductive OwlLength where
  | fixed (n : Nat)
  | buffer (party : Nat)
  deriving DecidableEq, Repr

@[expose] def OwlLength.label : OwlLength → OwlLabel
  | .fixed _ => .pub
  | .buffer p => .secret p

@[expose] def OwlLength.eval (store : Nat → List Bool) : OwlLength → Nat
  | .fixed n => n
  | .buffer p => (store p).length

@[expose] def checkOwlFlow (corrupted : List Nat) (party : Nat) (len : OwlLength)
    (encrypted : Bool) : Bool :=
  len.label.le corrupted .pub && (encrypted || (OwlLabel.secret party).le corrupted .pub)

theorem checkOwlFlow_blocks_secret_length (c : List Nat) (owner p : Nat)
    (h : p ∉ c) (enc : Bool) : checkOwlFlow c owner (.buffer p) enc = false := by
  simp [checkOwlFlow, OwlLength.label, owl_secret_public_iff, h]

/-- A fixed-size buffer truncates excess bits and zero-pads short inputs before
encryption. The encrypted view includes the entire ciphertext, hence its length. -/
@[expose] def owlBufferView (party : Nat) (len : OwlLength) (encrypted : Bool)
    (store : Nat → List Bool) : SampleDist (List Bool) :=
  let n := len.eval store
  let payload := (store party ++ List.replicate n false).take n
  if encrypted then otpBuffer payload else SampleDist.pure payload

theorem checkOwlFlow_pub_noninterference_tv_zero (c : List Nat) (party : Nat)
    (len : OwlLength) (enc : Bool) (s t : Nat → List Bool)
    (agree : ∀ p ∈ c, s p = t p) (ok : checkOwlFlow c party len enc = true) :
    QProb.eq (SampleDist.tv (owlBufferView party len enc s)
      (owlBufferView party len enc t)) QProb.zero := by
  rw [checkOwlFlow, Bool.and_eq_true] at ok
  have hl : len.eval s = len.eval t := by
    cases len with
    | fixed => rfl
    | buffer p => exact congrArg List.length (agree p ((owl_secret_public_iff c p).mp ok.1))
  unfold owlBufferView
  rw [hl]
  apply tv_zero_exact
  cases enc with
  | true =>
    apply otpBuffer_tv_zero
    simp [List.length_take, Nat.min_eq_left]
  | false =>
    have pub := ok.2
    simp only [Bool.false_or, owl_secret_public_iff] at pub
    rw [agree party pub]
    exact sampleDist_tv_self _

/-- Unpadded one- and two-bit messages have disjoint ciphertext supports,
even with independent uniform coins for every bit. -/
theorem secretDependentLength_leaks_one_bit :
    let s := fun _ : Nat => [false]
    let t := fun _ : Nat => [false,true]
    checkOwlFlow [] 0 (.buffer 0) true = false ∧
    QProb.eq (SampleDist.tv (owlBufferView 0 (.buffer 0) true s)
      (owlBufferView 0 (.buffer 0) true t)) QProb.one ∧
    checkOwlFlow [] 0 (.fixed 2) true = true ∧
    QProb.eq (SampleDist.tv (owlBufferView 0 (.fixed 2) true s)
      (owlBufferView 0 (.fixed 2) true t)) QProb.zero := by
  refine ⟨rfl, ?_, rfl, checkOwlFlow_pub_noninterference_tv_zero [] 0 (.fixed 2)
    true _ _ (by simp) rfl⟩
  unfold QProb.eq
  decide

/-! ## Labelled successions of verification keys -/

/-- A refinement may discard assumptions. A migration must name the exact
old and new cones, and introduce at least one genuinely new assumption. -/
inductive GenealogyLink (old next : AgileVk) where
  | zeroTrustRefinement (step : ValidEpochStep [] old next)
      (subset : ∀ tag ∈ next.cone, tag ∈ old.cone)
  | assumptionMigration (oldCone newCone : List CryptoPrimitiveTag)
      (step : ValidEpochStep [] old next) (source : oldCone = old.cone)
      (target : newCone = next.cone) (added : ∃ tag ∈ newCone, tag ∉ oldCone)

theorem GenealogyLink.step {a b : AgileVk} (l : GenealogyLink a b) : ValidEpochStep [] a b := by
  cases l with
  | zeroTrustRefinement h _ => exact h
  | assumptionMigration _ _ h _ _ _ => exact h

/-- Endpoints are indices so adjacent links cannot silently change keys.
For historical validation we include genesis as well as all successors. -/
inductive GenealogyChain (start : AgileVk) : AgileVk → Type where
  | genesis : GenealogyChain start start
  | snoc {mid last : AgileVk} (prior : GenealogyChain start mid) (link : GenealogyLink mid last) :
      GenealogyChain start last

@[expose] def GenealogyChain.cones {a : AgileVk} : {b : AgileVk} →
    GenealogyChain a b → List CryptoPrimitiveTag
  | _, .genesis => a.cone
  | b, .snoc prior _ => prior.cones ++ b.cone

@[expose] def GenealogyChain.valid (dep : List CryptoPrimitiveTag) {a : AgileVk} :
    {b : AgileVk} → GenealogyChain a b → Bool
  | _, .genesis => vkValid dep a
  | b, .snoc prior _ => prior.valid dep && vkValid dep b

theorem genealogyChain_valid_iff_all_cones_active {a b : AgileVk}
    (chain : GenealogyChain a b) (dep : List CryptoPrimitiveTag) :
    chain.valid dep = true ↔ ConeActive dep chain.cones := by
  induction chain with
  | genesis => exact vkValid_eq_true_iff _ _
  | @snoc mid last prior link ih =>
    rw [GenealogyChain.valid, Bool.and_eq_true, ih, vkValid_eq_true_iff, GenealogyChain.cones]
    simp only [ConeActive, List.mem_append]
    grind

theorem genealogyChain_preserves_floor {a b : AgileVk} (chain : GenealogyChain a b) :
    b.assetId = a.assetId ∧ b.floorDigest = a.floorDigest ∧ a.epoch ≤ b.epoch := by
  induction chain with
  | genesis => exact ⟨rfl, rfl, Nat.le_refl _⟩
  | snoc prior link ih =>
    obtain ⟨he, ha, hf, _⟩ := link.step
    exact ⟨ha.trans ih.1, hf.trans ih.2.1, Nat.le_trans ih.2.2 (Nat.le_of_lt he)⟩

theorem genealogyChain_minimal_invalidation {a b : AgileVk} (chain : GenealogyChain a b)
    (reg : AgilityRegistry) (tag : CryptoPrimitiveTag) (ok : chain.valid reg.deprecated = true) :
    chain.valid (deprecateAssumption tag reg).deprecated = false ↔ tag ∈ chain.cones := by
  have old := (genealogyChain_valid_iff_all_cones_active chain _).mp ok
  rw [← Bool.not_eq_true, genealogyChain_valid_iff_all_cones_active]
  simp only [deprecateAssumption, ConeActive, List.mem_cons] at *
  grind

@[expose] def sampleGenealogy : GenealogyChain legacySmoothSisVk
    { finalHardenedVk with epoch := 4, vkId := 103, cone := [.sha3Qrom,.moduleSisKappaGe2] } :=
  .snoc (.snoc (.snoc .genesis
    (.assumptionMigration legacySmoothSisVk.cone migratedModuleSisVk.cone
      (show ValidEpochStep [] legacySmoothSisVk migratedModuleSisVk from
        ⟨by decide,rfl,rfl,by decide⟩) rfl rfl ⟨.moduleSisKappaGe2, by decide, by decide⟩))
    (.assumptionMigration migratedModuleSisVk.cone finalHardenedVk.cone
      (show ValidEpochStep [] migratedModuleSisVk finalHardenedVk from
        ⟨by decide,rfl,rfl,by decide⟩) rfl rfl ⟨.volePrg, by decide, by decide⟩))
    (.zeroTrustRefinement ⟨by decide,rfl,rfl,by decide⟩ (by
      intro tag ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> decide))

theorem genealogyChain_witness :
    sampleGenealogy.valid [] = true ∧
    sampleGenealogy.valid postRetirementRegistry.deprecated = false ∧
    sampleGenealogy.valid [.volePrg] = false ∧ sampleGenealogy.valid [.mlKem768] = true :=
  by decide

end Aurora.Prob.OwlAgility

end
