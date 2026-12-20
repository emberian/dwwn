module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic
public import Aurora.Core.Syntax
public import Aurora.Proof.PresSquares
public import Aurora.Proof.FoldCore

/-!
# `Aurora.Proof.QromDuplex` — Word-Duplex QROM Fiat–Shamir Bridges & Typed External Verified Mount Contracts

Mechanizes the three concrete bridges connecting `PresSquares.RbrGhost` to word-aligned duplex
Fiat–Shamir extraction, together with typed external verified mount contracts (`0` Mathlib,
`0 Classical.choice` on all computational definitions):

1. **Bridge 1 — 64-Bit Word-Duplex Schedule Injectivity & Domain Separation (`WordDuplexState`,
   `duplex_distinct_absorbed_words_distinct_state_or_collision`, `duplexSchedule_prefix_injective`)**:
   - Models the 25-word (`17` rate words + `8` capacity words = `512`-bit capacity / `384`-bit
     `6`-word digest) permutation duplex (`DuplexOp := .absorb UInt64 | .align | .squeeze`),
     recording every permutation call state in `permCalls perm init ops`;
   - Proves that any two equal-schedule transcripts absorbing distinct `List UInt64` payloads
     either yield distinct 25-word states or exhibit an explicit interior capacity collision pair
     `(s₁ ≠ s₂, (perm s₁).cap = (perm s₂).cap)` in the permutation query log.

2. **Bridge 2 — State-Restoration to Oracle-Squeezed Fiat–Shamir (`oracleSqueezed_fs_revival_count_le`,
   `fs_accept_requires_revival_step`, `oracleSqueezed_fs_bad_bound`)**:
   - Connects `PresSquares.Recv` + `PresSquares.RbrGhost` to an adaptive `T`-query oracle-transcript
     adversary along round schedule `sched : List (Fin r.N)` with **zero rewinding**;
   - Proves per-step revival count `≤ g.badCard pref.length` and exact cumulative bad-event bound
     $\sum_{t < T} \frac{\mathsf{badCard}(r_t)}{\mathsf{coinCard}(r_t)}$ across the full product
     space of oracle replies.

3. **Bridge 3 — Causal Query-Log Merkle Multi-Opening Extraction (`extractPreChallengeLeaf`,
   `causalLog_merkle_extract_or_collision`)**:
   - Models a time-ordered hash query log `HashLog` over `Aurora.Core.Syntax.Hash256` with
     pre-challenge cutoff `commitIdx`;
   - Defines computable straight-line backwards extraction `extractPreChallengeLeaf` (`0`
     `Classical.choice`) and proves every post-challenge verifying opening either extracts the
     exact pre-committed leaf, witnesses an explicit `LogCollision`, or exposes an unpreimaged node
     in `log.take commitIdx`, accompanied by a closed depth-2 extraction witness.

4. **Typed External Verified Mount Interfaces (`ExternalMountSpec`)**:
   - `CompPolyNttContract` (zero-Mathlib forward/inverse NTT orthogonality + concrete $\mathbb{F}_3$
     size-2 witness);
   - `ArkLibProximityContract` (`[CWYZ26]` `AffineCombiner`, `[DKT26]` linear-`n` `JohnsonLinear`,
     and `[DKTZ26]` binary-additive beyond-Johnson prohibition);
   - `NativeObjectFfiContract` & `VerifyCrateStatus` admitting `s2n-bignum` (HOL-Light) and
     `formosa-libjade` (Jasmin Spectre-`sct` AVX2) while statically rejecting
     `.preVerificationUnverified` crates (`libcrux-sha3`, `libcrux-aes`, `libcrux-p384`) from TCB.
-/

public section

namespace Aurora.Proof.QromDuplex

open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Proof.PresSquares

/-! ## 1. Bridge 1 — 64-Bit Word-Duplex Schedule Injectivity & Domain Separation -/

/-- 25-word permutation state (`17` rate words = `1088` bits, `8` capacity words = `512` bits). -/
structure PermState25 where
  rate : Fin 17 → UInt64
  cap  : Fin 8 → UInt64

/-- 384-bit (`6`-word) squeezed duplex digest (de-twinned from `Aurora.OS.Kernel.Digest384`). -/
abbrev DuplexDigest384 := Fin 6 → UInt64

/-- Word-aligned duplex machine state carrying the 25-word permutation state and rate cursor `< 17`. -/
structure WordDuplexState where
  permState : PermState25
  cursor    : Fin 17

/-- Word-duplex transcript instruction (`absorb` 64-bit word, `align` domain pad, `squeeze` 384-bit digest). -/
inductive DuplexOp where
  | absorb (word : UInt64)
  | align
  | squeeze
  deriving DecidableEq, Repr

/-- Schedule shape erasing absorbed payload words. -/
inductive DuplexOpKind where
  | absorbKind
  | alignKind
  | squeezeKind
  deriving DecidableEq, Repr

/-- Erase payload data from a `DuplexOp` to obtain its schedule kind. -/
@[expose] def opKind : DuplexOp → DuplexOpKind
  | .absorb _ => .absorbKind
  | .align    => .alignKind
  | .squeeze  => .squeezeKind

/-- Schedule signature of a `List DuplexOp`. -/
@[expose] def scheduleOf (ops : List DuplexOp) : List DuplexOpKind :=
  ops.map opKind

/-- Extract the sequence of absorbed 64-bit words from a `List DuplexOp`. -/
@[expose] def absorbedWords : List DuplexOp → List UInt64
  | [] => []
  | .absorb w :: rest => w :: absorbedWords rest
  | .align :: rest    => absorbedWords rest
  | .squeeze :: rest  => absorbedWords rest

/-- Domain-separation padding constants for `align` and `squeeze` flushes. -/
@[expose] def alignPadTag   : UInt64 := 0x000000000000001f
@[expose] def squeezePadTag : UInt64 := 0x0000000000000006

/-- All-zero initial 25-word duplex state at cursor `0`. -/
@[expose] def initDuplexState : WordDuplexState where
  permState := { rate := fun _ => 0, cap := fun _ => 0 }
  cursor    := ⟨0, by decide⟩

/-- XOR `word` into lane `idx` of the 17-word rate vector. -/
@[expose] def xorRateLane (rate : Fin 17 → UInt64) (idx : Fin 17) (word : UInt64) : Fin 17 → UInt64 :=
  fun j => if j = idx then rate j ^^^ word else rate j

/-- Extract the first `6` rate words (`384` bits) as a squeezed digest. -/
@[expose] def squeezeDigest384 (s : PermState25) : DuplexDigest384 :=
  fun i => s.rate ⟨i.val, by omega⟩

/-- Lane zero is the first wire word. Both conversions preserve all six lanes. -/
@[expose] def toDigest384 (d : DuplexDigest384) : Aurora.Prelude.Digest384 :=
  ⟨d 0, d 1, d 2, d 3, d 4, d 5⟩

@[expose] def ofDigest384 (d : Aurora.Prelude.Digest384) : DuplexDigest384 :=
  fun i => match i.val with
    | 0 => d.w0
    | 1 => d.w1
    | 2 => d.w2
    | 3 => d.w3
    | 4 => d.w4
    | _ => d.w5

theorem ofDigest384_toDigest384 (d : DuplexDigest384) : ofDigest384 (toDigest384 d) = d := by
  funext i
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem toDigest384_ofDigest384 (d : Aurora.Prelude.Digest384) :
    toDigest384 (ofDigest384 d) = d := rfl

@[expose] def squeezePreludeDigest384 (s : PermState25) : Aurora.Prelude.Digest384 :=
  toDigest384 (squeezeDigest384 s)

/-- Single word-duplex transition returning `(nextState, optionalPermCallInput, optionalDigest)`. -/
@[expose] def stepDuplex (perm : PermState25 → PermState25) (st : WordDuplexState)
    (op : DuplexOp) : WordDuplexState × Option PermState25 × Option DuplexDigest384 :=
  match op with
  | .absorb w =>
    let rate' := xorRateLane st.permState.rate st.cursor w
    if hNext : st.cursor.val + 1 < 17 then
      ({ permState := { rate := rate', cap := st.permState.cap }
         cursor    := ⟨st.cursor.val + 1, hNext⟩ },
       none, none)
    else
      let sIn : PermState25 := { rate := rate', cap := st.permState.cap }
      ({ permState := perm sIn
         cursor    := ⟨0, by decide⟩ },
       some sIn, none)
  | .align =>
    let rate' := xorRateLane st.permState.rate st.cursor alignPadTag
    let sIn : PermState25 := { rate := rate', cap := st.permState.cap }
    ({ permState := perm sIn
       cursor    := ⟨0, by decide⟩ },
     some sIn, none)
  | .squeeze =>
    let rate' := xorRateLane st.permState.rate st.cursor squeezePadTag
    let sIn : PermState25 := { rate := rate', cap := st.permState.cap }
    let sOut := perm sIn
    ({ permState := sOut
       cursor    := ⟨0, by decide⟩ },
     some sIn, some (squeezeDigest384 sOut))

/-- Execute a list of `DuplexOp`s returning the final `WordDuplexState`. -/
@[expose] def runDuplex (perm : PermState25 → PermState25) :
    WordDuplexState → List DuplexOp → WordDuplexState
  | st, [] => st
  | st, op :: rest =>
    let (st', _, _) := stepDuplex perm st op
    runDuplex perm st' rest

/-- Record the exact sequence of 25-word inputs fed into `perm` along `ops`. -/
@[expose] def permCalls (perm : PermState25 → PermState25) :
    WordDuplexState → List DuplexOp → List PermState25
  | _, [] => []
  | st, op :: rest =>
    let (st', mCall, _) := stepDuplex perm st op
    match mCall with
    | none => permCalls perm st' rest
    | some sIn => sIn :: permCalls perm st' rest

/-- Interior capacity/sponge collision pair between two permutation query logs:
distinct 25-word inputs `s₁ ≠ s₂` whose permutation outputs share the identical 512-bit capacity. -/
@[expose] def CapCollision (perm : PermState25 → PermState25)
    (log₁ log₂ : List PermState25) : Prop :=
  ∃ s₁ ∈ log₁, ∃ s₂ ∈ log₂, s₁ ≠ s₂ ∧ (perm s₁).cap = (perm s₂).cap

private theorem uint64_xor_left_cancel {a b c : UInt64} (h : a ^^^ b = a ^^^ c) : b = c := by
  have hbv : a.toBitVec ^^^ b.toBitVec = a.toBitVec ^^^ c.toBitVec := congrArg UInt64.toBitVec h
  have h2 : a.toBitVec ^^^ (a.toBitVec ^^^ b.toBitVec) =
      a.toBitVec ^^^ (a.toBitVec ^^^ c.toBitVec) := congrArg (a.toBitVec ^^^ ·) hbv
  rw [← BitVec.xor_assoc, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, BitVec.zero_xor] at h2
  exact UInt64.toBitVec_inj.mp h2

private theorem cap_diff_propagates (perm : PermState25 → PermState25) :
    (ops₁ ops₂ : List DuplexOp) →
    scheduleOf ops₁ = scheduleOf ops₂ →
    (st₁ st₂ : WordDuplexState) →
    st₁.cursor = st₂.cursor →
    st₁.permState.cap ≠ st₂.permState.cap →
    (runDuplex perm st₁ ops₁).permState ≠ (runDuplex perm st₂ ops₂).permState ∨
      CapCollision perm (permCalls perm st₁ ops₁) (permCalls perm st₂ ops₂)
  | [], [], _, st₁, st₂, _, hCapNe =>
    Or.inl (fun hEq => hCapNe (congrArg PermState25.cap hEq))
  | [], _ :: _, hSched, _, _, _, _ => by cases hSched
  | _ :: _, [], hSched, _, _, _, _ => by cases hSched
  | op₁ :: rest₁, op₂ :: rest₂, hSched, st₁, st₂, hCurEq, hCapNe => by
    simp only [scheduleOf, List.map, List.cons.injEq] at hSched
    obtain ⟨hKind, hRestSched⟩ := hSched
    cases op₁ with
    | absorb w₁ =>
      cases op₂ with
      | absorb w₂ =>
        unfold runDuplex permCalls stepDuplex
        rw [← hCurEq]
        by_cases hNext : st₁.cursor.val + 1 < 17
        · simp only [hNext, ↓reduceDIte]
          exact cap_diff_propagates perm rest₁ rest₂ hRestSched _ _ rfl hCapNe
        · simp only [hNext, ↓reduceDIte]
          let s₁ : PermState25 := { rate := xorRateLane st₁.permState.rate st₁.cursor w₁, cap := st₁.permState.cap }
          let s₂ : PermState25 := { rate := xorRateLane st₂.permState.rate st₁.cursor w₂, cap := st₂.permState.cap }
          have hsNe : s₁ ≠ s₂ := fun hEq => hCapNe (by have h := congrArg PermState25.cap hEq; exact h)
          by_cases hOutCap : (perm s₁).cap = (perm s₂).cap
          · exact Or.inr ⟨s₁, .head _, s₂, .head _, hsNe, hOutCap⟩
          · cases cap_diff_propagates perm rest₁ rest₂ hRestSched
                { permState := perm s₁, cursor := ⟨0, by decide⟩ }
                { permState := perm s₂, cursor := ⟨0, by decide⟩ } rfl hOutCap with
            | inl hFinal => exact Or.inl hFinal
            | inr hCol =>
              obtain ⟨a, ha, b, hb, hab, hCap⟩ := hCol
              exact Or.inr ⟨a, .tail _ ha, b, .tail _ hb, hab, hCap⟩
      | align => cases hKind
      | squeeze => cases hKind
    | align =>
      cases op₂ with
      | absorb _ => cases hKind
      | align =>
        unfold runDuplex permCalls stepDuplex
        rw [← hCurEq]
        let s₁ : PermState25 := { rate := xorRateLane st₁.permState.rate st₁.cursor alignPadTag, cap := st₁.permState.cap }
        let s₂ : PermState25 := { rate := xorRateLane st₂.permState.rate st₁.cursor alignPadTag, cap := st₂.permState.cap }
        have hsNe : s₁ ≠ s₂ := fun hEq => hCapNe (by have h := congrArg PermState25.cap hEq; exact h)
        by_cases hOutCap : (perm s₁).cap = (perm s₂).cap
        · exact Or.inr ⟨s₁, .head _, s₂, .head _, hsNe, hOutCap⟩
        · cases cap_diff_propagates perm rest₁ rest₂ hRestSched
              { permState := perm s₁, cursor := ⟨0, by decide⟩ }
              { permState := perm s₂, cursor := ⟨0, by decide⟩ } rfl hOutCap with
          | inl hFinal => exact Or.inl hFinal
          | inr hCol =>
            obtain ⟨a, ha, b, hb, hab, hCap⟩ := hCol
            exact Or.inr ⟨a, .tail _ ha, b, .tail _ hb, hab, hCap⟩
      | squeeze => cases hKind
    | squeeze =>
      cases op₂ with
      | absorb _ => cases hKind
      | align => cases hKind
      | squeeze =>
        unfold runDuplex permCalls stepDuplex
        rw [← hCurEq]
        let s₁ : PermState25 := { rate := xorRateLane st₁.permState.rate st₁.cursor squeezePadTag, cap := st₁.permState.cap }
        let s₂ : PermState25 := { rate := xorRateLane st₂.permState.rate st₁.cursor squeezePadTag, cap := st₂.permState.cap }
        have hsNe : s₁ ≠ s₂ := fun hEq => hCapNe (by have h := congrArg PermState25.cap hEq; exact h)
        by_cases hOutCap : (perm s₁).cap = (perm s₂).cap
        · exact Or.inr ⟨s₁, .head _, s₂, .head _, hsNe, hOutCap⟩
        · cases cap_diff_propagates perm rest₁ rest₂ hRestSched
              { permState := perm s₁, cursor := ⟨0, by decide⟩ }
              { permState := perm s₂, cursor := ⟨0, by decide⟩ } rfl hOutCap with
          | inl hFinal => exact Or.inl hFinal
          | inr hCol =>
            obtain ⟨a, ha, b, hb, hab, hCap⟩ := hCol
            exact Or.inr ⟨a, .tail _ ha, b, .tail _ hb, hab, hCap⟩

private theorem rate_diff_below_cursor_propagates (perm : PermState25 → PermState25) :
    (ops₁ ops₂ : List DuplexOp) →
    scheduleOf ops₁ = scheduleOf ops₂ →
    (st₁ st₂ : WordDuplexState) →
    st₁.cursor = st₂.cursor →
    (c : Fin 17) → c.val < st₁.cursor.val →
    st₁.permState.rate c ≠ st₂.permState.rate c →
    (runDuplex perm st₁ ops₁).permState ≠ (runDuplex perm st₂ ops₂).permState ∨
      CapCollision perm (permCalls perm st₁ ops₁) (permCalls perm st₂ ops₂)
  | [], [], _, st₁, st₂, _, c, _, hRateNe =>
    Or.inl (fun hEq => hRateNe (congrArg (fun ps => ps.rate c) hEq))
  | [], _ :: _, hSched, _, _, _, _, _, _ => by cases hSched
  | _ :: _, [], hSched, _, _, _, _, _, _ => by cases hSched
  | op₁ :: rest₁, op₂ :: rest₂, hSched, st₁, st₂, hCurEq, c, hcLt, hRateNe => by
    simp only [scheduleOf, List.map, List.cons.injEq] at hSched
    obtain ⟨hKind, hRestSched⟩ := hSched
    have hcNeCur : c ≠ st₁.cursor := fun hEq => Nat.ne_of_lt hcLt (congrArg Fin.val hEq)
    cases op₁ with
    | absorb w₁ =>
      cases op₂ with
      | absorb w₂ =>
        unfold runDuplex permCalls stepDuplex
        rw [← hCurEq]
        have hRatePres : xorRateLane st₁.permState.rate st₁.cursor w₁ c ≠
            xorRateLane st₂.permState.rate st₁.cursor w₂ c := by
          unfold xorRateLane
          simp only [hcNeCur, ↓reduceIte]
          exact hRateNe
        by_cases hNext : st₁.cursor.val + 1 < 17
        · simp only [hNext, ↓reduceDIte]
          exact rate_diff_below_cursor_propagates perm rest₁ rest₂ hRestSched _ _ rfl c
            (Nat.lt_trans hcLt (Nat.lt_succ_self _)) hRatePres
        · simp only [hNext, ↓reduceDIte]
          let s₁ : PermState25 := { rate := xorRateLane st₁.permState.rate st₁.cursor w₁, cap := st₁.permState.cap }
          let s₂ : PermState25 := { rate := xorRateLane st₂.permState.rate st₁.cursor w₂, cap := st₂.permState.cap }
          have hsNe : s₁ ≠ s₂ := fun hEq => hRatePres (congrArg (fun ps => ps.rate c) hEq)
          by_cases hOutCap : (perm s₁).cap = (perm s₂).cap
          · exact Or.inr ⟨s₁, .head _, s₂, .head _, hsNe, hOutCap⟩
          · cases cap_diff_propagates perm rest₁ rest₂ hRestSched
                { permState := perm s₁, cursor := ⟨0, by decide⟩ }
                { permState := perm s₂, cursor := ⟨0, by decide⟩ } rfl hOutCap with
            | inl hFinal => exact Or.inl hFinal
            | inr hCol =>
              obtain ⟨a, ha, b, hb, hab, hCap⟩ := hCol
              exact Or.inr ⟨a, .tail _ ha, b, .tail _ hb, hab, hCap⟩
      | align => cases hKind
      | squeeze => cases hKind
    | align =>
      cases op₂ with
      | absorb _ => cases hKind
      | align =>
        unfold runDuplex permCalls stepDuplex
        rw [← hCurEq]
        have hRatePres : xorRateLane st₁.permState.rate st₁.cursor alignPadTag c ≠
            xorRateLane st₂.permState.rate st₁.cursor alignPadTag c := by
          unfold xorRateLane
          simp only [hcNeCur, ↓reduceIte]
          exact hRateNe
        let s₁ : PermState25 := { rate := xorRateLane st₁.permState.rate st₁.cursor alignPadTag, cap := st₁.permState.cap }
        let s₂ : PermState25 := { rate := xorRateLane st₂.permState.rate st₁.cursor alignPadTag, cap := st₂.permState.cap }
        have hsNe : s₁ ≠ s₂ := fun hEq => hRatePres (congrArg (fun ps => ps.rate c) hEq)
        by_cases hOutCap : (perm s₁).cap = (perm s₂).cap
        · exact Or.inr ⟨s₁, .head _, s₂, .head _, hsNe, hOutCap⟩
        · cases cap_diff_propagates perm rest₁ rest₂ hRestSched
              { permState := perm s₁, cursor := ⟨0, by decide⟩ }
              { permState := perm s₂, cursor := ⟨0, by decide⟩ } rfl hOutCap with
          | inl hFinal => exact Or.inl hFinal
          | inr hCol =>
            obtain ⟨a, ha, b, hb, hab, hCap⟩ := hCol
            exact Or.inr ⟨a, .tail _ ha, b, .tail _ hb, hab, hCap⟩
      | squeeze => cases hKind
    | squeeze =>
      cases op₂ with
      | absorb _ => cases hKind
      | align => cases hKind
      | squeeze =>
        unfold runDuplex permCalls stepDuplex
        rw [← hCurEq]
        have hRatePres : xorRateLane st₁.permState.rate st₁.cursor squeezePadTag c ≠
            xorRateLane st₂.permState.rate st₁.cursor squeezePadTag c := by
          unfold xorRateLane
          simp only [hcNeCur, ↓reduceIte]
          exact hRateNe
        let s₁ : PermState25 := { rate := xorRateLane st₁.permState.rate st₁.cursor squeezePadTag, cap := st₁.permState.cap }
        let s₂ : PermState25 := { rate := xorRateLane st₂.permState.rate st₁.cursor squeezePadTag, cap := st₂.permState.cap }
        have hsNe : s₁ ≠ s₂ := fun hEq => hRatePres (congrArg (fun ps => ps.rate c) hEq)
        by_cases hOutCap : (perm s₁).cap = (perm s₂).cap
        · exact Or.inr ⟨s₁, .head _, s₂, .head _, hsNe, hOutCap⟩
        · cases cap_diff_propagates perm rest₁ rest₂ hRestSched
              { permState := perm s₁, cursor := ⟨0, by decide⟩ }
              { permState := perm s₂, cursor := ⟨0, by decide⟩ } rfl hOutCap with
          | inl hFinal => exact Or.inl hFinal
          | inr hCol =>
            obtain ⟨a, ha, b, hb, hab, hCap⟩ := hCol
            exact Or.inr ⟨a, .tail _ ha, b, .tail _ hb, hab, hCap⟩

private theorem duplex_distinct_aux (perm : PermState25 → PermState25) :
    (ops₁ ops₂ : List DuplexOp) →
    scheduleOf ops₁ = scheduleOf ops₂ →
    absorbedWords ops₁ ≠ absorbedWords ops₂ →
    (st : WordDuplexState) →
    (runDuplex perm st ops₁).permState ≠ (runDuplex perm st ops₂).permState ∨
      CapCollision perm (permCalls perm st ops₁) (permCalls perm st ops₂)
  | [], [], _, hWordsNe, _ => absurd rfl hWordsNe
  | [], _ :: _, hSched, _, _ => by cases hSched
  | _ :: _, [], hSched, _, _ => by cases hSched
  | op₁ :: rest₁, op₂ :: rest₂, hSched, hWordsNe, st => by
    simp only [scheduleOf, List.map, List.cons.injEq] at hSched
    obtain ⟨hKind, hRestSched⟩ := hSched
    cases op₁ with
    | absorb w₁ =>
      cases op₂ with
      | absorb w₂ =>
        by_cases hwEq : w₁ = w₂
        · subst hwEq
          have hRestNe : absorbedWords rest₁ ≠ absorbedWords rest₂ := fun h =>
            hWordsNe (by simp [absorbedWords, h])
          unfold runDuplex permCalls
          cases hStep : stepDuplex perm st (.absorb w₁) with
          | mk st' tail =>
            cases tail with
            | mk mCall mDig =>
              cases mCall with
              | none => exact duplex_distinct_aux perm rest₁ rest₂ hRestSched hRestNe st'
              | some sIn =>
                cases duplex_distinct_aux perm rest₁ rest₂ hRestSched hRestNe st' with
                | inl hFinal => exact Or.inl hFinal
                | inr hCol =>
                  obtain ⟨a, ha, b, hb, hab, hCap⟩ := hCol
                  exact Or.inr ⟨a, .tail _ ha, b, .tail _ hb, hab, hCap⟩
        · unfold runDuplex permCalls stepDuplex
          have hLaneNe : xorRateLane st.permState.rate st.cursor w₁ st.cursor ≠
              xorRateLane st.permState.rate st.cursor w₂ st.cursor := by
            unfold xorRateLane
            simp only [↓reduceIte]
            intro hEq
            exact hwEq (uint64_xor_left_cancel hEq)
          by_cases hNext : st.cursor.val + 1 < 17
          · simp only [hNext, ↓reduceDIte]
            exact rate_diff_below_cursor_propagates perm rest₁ rest₂ hRestSched _ _ rfl
              st.cursor (Nat.lt_succ_self _) hLaneNe
          · simp only [hNext, ↓reduceDIte]
            let s₁ : PermState25 := { rate := xorRateLane st.permState.rate st.cursor w₁, cap := st.permState.cap }
            let s₂ : PermState25 := { rate := xorRateLane st.permState.rate st.cursor w₂, cap := st.permState.cap }
            have hsNe : s₁ ≠ s₂ := fun hEq => hLaneNe (congrArg (fun ps => ps.rate st.cursor) hEq)
            by_cases hOutCap : (perm s₁).cap = (perm s₂).cap
            · exact Or.inr ⟨s₁, .head _, s₂, .head _, hsNe, hOutCap⟩
            · cases cap_diff_propagates perm rest₁ rest₂ hRestSched
                  { permState := perm s₁, cursor := ⟨0, by decide⟩ }
                  { permState := perm s₂, cursor := ⟨0, by decide⟩ } rfl hOutCap with
              | inl hFinal => exact Or.inl hFinal
              | inr hCol =>
                obtain ⟨a, ha, b, hb, hab, hCap⟩ := hCol
                exact Or.inr ⟨a, .tail _ ha, b, .tail _ hb, hab, hCap⟩
      | align => cases hKind
      | squeeze => cases hKind
    | align =>
      cases op₂ with
      | absorb _ => cases hKind
      | align =>
        have hRestNe : absorbedWords rest₁ ≠ absorbedWords rest₂ := hWordsNe
        unfold runDuplex permCalls stepDuplex
        let sIn : PermState25 := { rate := xorRateLane st.permState.rate st.cursor alignPadTag, cap := st.permState.cap }
        cases duplex_distinct_aux perm rest₁ rest₂ hRestSched hRestNe
            { permState := perm sIn, cursor := ⟨0, by decide⟩ } with
        | inl hFinal => exact Or.inl hFinal
        | inr hCol =>
          obtain ⟨a, ha, b, hb, hab, hCap⟩ := hCol
          exact Or.inr ⟨a, .tail _ ha, b, .tail _ hb, hab, hCap⟩
      | squeeze => cases hKind
    | squeeze =>
      cases op₂ with
      | absorb _ => cases hKind
      | align => cases hKind
      | squeeze =>
        have hRestNe : absorbedWords rest₁ ≠ absorbedWords rest₂ := hWordsNe
        unfold runDuplex permCalls stepDuplex
        let sIn : PermState25 := { rate := xorRateLane st.permState.rate st.cursor squeezePadTag, cap := st.permState.cap }
        cases duplex_distinct_aux perm rest₁ rest₂ hRestSched hRestNe
            { permState := perm sIn, cursor := ⟨0, by decide⟩ } with
        | inl hFinal => exact Or.inl hFinal
        | inr hCol =>
          obtain ⟨a, ha, b, hb, hab, hCap⟩ := hCol
          exact Or.inr ⟨a, .tail _ ha, b, .tail _ hb, hab, hCap⟩

/-- **Bridge 1 — Word-Duplex Distinct-Payload Soundness
(`duplex_distinct_absorbed_words_distinct_state_or_collision`):**
Any two equal-schedule 25-word duplex transcripts absorbing distinct `List UInt64` payloads
either produce distinct final 25-word states or exhibit an explicit interior capacity collision
pair `(s₁ ≠ s₂, (perm s₁).cap = (perm s₂).cap)` in `permCalls`. -/
theorem duplex_distinct_absorbed_words_distinct_state_or_collision
    (perm : PermState25 → PermState25) (init : WordDuplexState)
    (ops₁ ops₂ : List DuplexOp)
    (hSched : scheduleOf ops₁ = scheduleOf ops₂)
    (hWordsNe : absorbedWords ops₁ ≠ absorbedWords ops₂) :
    (runDuplex perm init ops₁).permState ≠ (runDuplex perm init ops₂).permState ∨
      CapCollision perm (permCalls perm init ops₁) (permCalls perm init ops₂) :=
  duplex_distinct_aux perm ops₁ ops₂ hSched hWordsNe init

private theorem ops_eq_of_schedule_and_words :
    (ops₁ ops₂ : List DuplexOp) →
    scheduleOf ops₁ = scheduleOf ops₂ →
    absorbedWords ops₁ = absorbedWords ops₂ →
    ops₁ = ops₂
  | [], [], _, _ => rfl
  | [], _ :: _, hSched, _ => by cases hSched
  | _ :: _, [], hSched, _ => by cases hSched
  | op₁ :: r₁, op₂ :: r₂, hSched, hWords => by
    simp only [scheduleOf, List.map, List.cons.injEq] at hSched
    obtain ⟨hK, hRS⟩ := hSched
    cases op₁ with
    | absorb w₁ =>
      cases op₂ with
      | absorb w₂ =>
        simp only [absorbedWords, List.cons.injEq] at hWords
        obtain ⟨hw, hrw⟩ := hWords
        subst hw
        exact congrArg (.absorb w₁ :: ·) (ops_eq_of_schedule_and_words r₁ r₂ hRS hrw)
      | align => cases hK
      | squeeze => cases hK
    | align =>
      cases op₂ with
      | absorb _ => cases hK
      | align => exact congrArg (.align :: ·) (ops_eq_of_schedule_and_words r₁ r₂ hRS hWords)
      | squeeze => cases hK
    | squeeze =>
      cases op₂ with
      | absorb _ => cases hK
      | align => cases hK
      | squeeze => exact congrArg (.squeeze :: ·) (ops_eq_of_schedule_and_words r₁ r₂ hRS hWords)

/-- **Schedule Prefix Injectivity (`duplexSchedule_prefix_injective`):**
Under equal schedule and absence of interior capacity collisions, equal final 25-word duplex
states imply identical absorbed payloads and identical op transcripts. -/
theorem duplexSchedule_prefix_injective
    (perm : PermState25 → PermState25) (init : WordDuplexState)
    (ops₁ ops₂ : List DuplexOp)
    (hSched : scheduleOf ops₁ = scheduleOf ops₂)
    (hStateEq : (runDuplex perm init ops₁).permState = (runDuplex perm init ops₂).permState)
    (hNoCol : ¬ CapCollision perm (permCalls perm init ops₁) (permCalls perm init ops₂)) :
    ops₁ = ops₂ := by
  by_cases hWords : absorbedWords ops₁ = absorbedWords ops₂
  · exact ops_eq_of_schedule_and_words ops₁ ops₂ hSched hWords
  · cases duplex_distinct_absorbed_words_distinct_state_or_collision perm init ops₁ ops₂ hSched hWords with
    | inl hNe => exact absurd hStateEq hNe
    | inr hCol => exact absurd hCol hNoCol

/-- Constant-zero permutation used to witness `CapCollision` on colliding duplex transcripts. -/
@[expose] def constZeroPerm : PermState25 → PermState25 :=
  fun _ => initDuplexState.permState

/-- Closed witness establishing `CapCollision` on `constZeroPerm` over `[.absorb 1, .align]`
vs `[.absorb 2, .align]`. -/
theorem duplex_capCollision_witness :
    CapCollision constZeroPerm
      (permCalls constZeroPerm initDuplexState [.absorb 1, .align])
      (permCalls constZeroPerm initDuplexState [.absorb 2, .align]) := by
  cases duplex_distinct_absorbed_words_distinct_state_or_collision
      constZeroPerm initDuplexState [.absorb 1, .align] [.absorb 2, .align] rfl (by decide) with
  | inl hNe => exact absurd rfl hNe
  | inr hCol => exact hCol

/-! ## 2. Bridge 2 — State-Restoration to Oracle-Squeezed Fiat–Shamir (Zero Rewinding) -/

/-- Transcript prefix for a public-coin protocol with `Nat`-encoded coins. -/
abbrev TranscriptPrefix (Msg : Type) := List (Msg × Nat)

private theorem listNodup_of_vecNodup {α : Type} [DecidableEq α] :
    {l : List α} → VecNodup l → ListNodup l
  | [], .nil => trivial
  | _ :: _, .cons hNot hTl => ⟨hNot, listNodup_of_vecNodup hTl⟩

private theorem vecNodup_filter {α : Type} (p : α → Bool) :
    {l : List α} → VecNodup l → VecNodup (l.filter p)
  | [], .nil => .nil
  | x :: xs, .cons hNot hTl => by
    unfold List.filter
    cases p x with
    | false => exact vecNodup_filter p hTl
    | true =>
      refine .cons ?_ (vecNodup_filter p hTl)
      intro hMem
      exact hNot (List.mem_filter.mp hMem).1

private theorem vecNodup_map_finVal {n : Nat} :
    {l : List (Fin n)} → VecNodup l → VecNodup (l.map Fin.val)
  | [], .nil => .nil
  | x :: xs, .cons hNot hTl => by
    refine .cons ?_ (vecNodup_map_finVal hTl)
    intro hIn
    obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hIn
    exact hNot (Fin.ext hyEq ▸ hy)

/-- **Per-Step Oracle-Squeezed Revival Count Bound (`oracleSqueezed_fs_revival_count_le`):**
For any doomed transcript prefix `¬ g.Live stmt pref` (`pref.length < r.N`) and any prover
message `m`, the exact count of random-oracle replies `ch : Fin (coinCard pref.length)` reviving
liveness `g.Live stmt (pref ++ [(m, ch.val)])` is bounded by `g.badCard pref.length`. -/
theorem oracleSqueezed_fs_revival_count_le {Msg : Type}
    {P Q : PresObj} {r : Recv Nat Msg P.Stmt Q.Stmt} (g : RbrGhost P Q r)
    (coinCard : Nat → Nat) (stmt : P.Stmt) (pref : TranscriptPrefix Msg) (m : Msg)
    (hLt : pref.length < r.N)
    (hDoom : ¬ g.Live stmt pref)
    (liveB : Fin (coinCard pref.length) → Bool)
    (hSound : ∀ ch : Fin (coinCard pref.length),
      liveB ch = true → g.Live stmt (pref ++ [(m, ch.val)])) :
    ((finRange (coinCard pref.length)).filter liveB).length ≤ g.badCard pref.length := by
  let revCoins := (finRange (coinCard pref.length)).filter liveB
  let revNats : List Nat := revCoins.map Fin.val
  have hNodup : ListNodup revNats :=
    listNodup_of_vecNodup (vecNodup_map_finVal (vecNodup_filter liveB (nodup_finRange _)))
  have hAllLive : ∀ c ∈ revNats, ¬¬ g.Live stmt (pref ++ [(m, c)]) := by
    intro c hc
    obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hc
    have hT : liveB ch = true := (List.mem_filter.mp hch).2
    exact fun hNot => hNot (hSound ch hT)
  have hBound := g.flip_bound stmt pref m hLt hDoom revNats hNodup hAllLive
  rwa [List.length_map] at hBound

/-- Adaptive `T`-query Fiat–Shamir oracle adversary along round schedule `sched : List (Fin r.N)`:
at each step `t`, given its explored transcript history `hist` (with `hist.length ≤ t + 1`), it
chooses a previously-seen prefix `pref ∈ hist` of round `i = sched[t]` and prover message `m`,
receives a fresh random-oracle coin `ch : Fin (coinCard i.val)`, and records `pref ++ [(m, ch.val)]`. -/
structure FsQueryStep (Msg : Type) (rN : Nat) (round : Fin rN) where
  choosePrefix : List (TranscriptPrefix Msg) → TranscriptPrefix Msg
  chooseMsg    : List (TranscriptPrefix Msg) → Msg
  prefix_len   : ∀ hist, (choosePrefix hist).length = round.val
  prefix_mem   : ∀ hist, [] ∈ hist → choosePrefix hist ∈ hist

/-- Execute a `T`-query schedule of adaptive steps against explicit oracle reply stream `replies`. -/
@[expose] def runFsSchedule {Msg : Type} {rN : Nat} (coinCard : Nat → Nat) :
    (sched : List (Fin rN)) →
    ((i : Fin rN) → FsQueryStep Msg rN i) →
    List (TranscriptPrefix Msg) →
    List Nat →
    List (TranscriptPrefix Msg)
  | [], _, hist, _ => hist
  | i :: rest, stepAt, hist, c :: cs =>
    let st := stepAt i
    let pref := st.choosePrefix hist
    let m := st.chooseMsg hist
    let ch := c % coinCard i.val
    runFsSchedule coinCard rest stepAt ((pref ++ [(m, ch)]) :: hist) cs
  | _ :: _, _, hist, [] => hist

/-- History invariant: `[] ∈ hist` and every explored prefix in `hist` is doomed (`¬ Live`). -/
@[expose] def AllDoomed {Msg : Type} (Live : TranscriptPrefix Msg → Prop)
    (hist : List (TranscriptPrefix Msg)) : Prop :=
  ∀ p ∈ hist, ¬ Live p

/-- Existence of a revival step during execution of `sched` on reply stream `replies` (zero rewinding). -/
@[expose] def HasRevivalStep {Msg : Type} {rN : Nat} (coinCard : Nat → Nat)
    (Live : TranscriptPrefix Msg → Prop) :
    (sched : List (Fin rN)) →
    ((i : Fin rN) → FsQueryStep Msg rN i) →
    List (TranscriptPrefix Msg) →
    List Nat →
    Prop
  | [], _, _, _ => False
  | i :: rest, stepAt, hist, c :: cs =>
    let st := stepAt i
    let pref := st.choosePrefix hist
    let m := st.chooseMsg hist
    let ch := c % coinCard i.val
    (¬ Live pref ∧ Live (pref ++ [(m, ch)])) ∨
      HasRevivalStep coinCard Live rest stepAt ((pref ++ [(m, ch)]) :: hist) cs
  | _ :: _, _, _, [] => False

private theorem fs_allDoomed_preserved {Msg : Type} {rN : Nat} (coinCard : Nat → Nat)
    (Live : TranscriptPrefix Msg → Prop)
    (stepAt : (i : Fin rN) → FsQueryStep Msg rN i) :
    (sched : List (Fin rN)) →
    (hist : List (TranscriptPrefix Msg)) →
    [] ∈ hist →
    AllDoomed Live hist →
    (replies : List Nat) →
    ¬ HasRevivalStep coinCard Live sched stepAt hist replies →
    AllDoomed Live (runFsSchedule coinCard sched stepAt hist replies)
  | [], hist, _, hDoom, _, _ => hDoom
  | _ :: _, hist, _, hDoom, [], _ => hDoom
  | i :: rest, hist, hNil, hDoom, c :: cs, hNoRev => by
    unfold runFsSchedule
    let st := stepAt i
    let pref := st.choosePrefix hist
    let m := st.chooseMsg hist
    let ch := c % coinCard i.val
    have hPrefIn : pref ∈ hist := st.prefix_mem hist hNil
    have hPrefDoom : ¬ Live pref := hDoom pref hPrefIn
    have hNextDoom : ¬ Live (pref ++ [(m, ch)]) := fun hLive =>
      hNoRev (Or.inl ⟨hPrefDoom, hLive⟩)
    have hNewAllDoom : AllDoomed Live ((pref ++ [(m, ch)]) :: hist) := by
      intro p hp
      cases List.mem_cons.mp hp with
      | inl hEq => exact hEq ▸ hNextDoom
      | inr hOld => exact hDoom p hOld
    have hRestNoRev : ¬ HasRevivalStep coinCard Live rest stepAt ((pref ++ [(m, ch)]) :: hist) cs :=
      fun hRev => hNoRev (Or.inr hRev)
    exact fs_allDoomed_preserved coinCard Live stepAt rest
      ((pref ++ [(m, ch)]) :: hist) (.tail _ hNil) hNewAllDoom cs hRestNoRev

/-- **Zero-Rewinding State-Restoration Lemma (`fs_accept_requires_revival_step`):**
If `¬ P.Meaning stmt`, then producing ANY accepting transcript `tr` in the adversary's final
explored history `runFsSchedule ... [[]] replies` necessarily triggers a revival step
`HasRevivalStep` along `sched` (with zero rewinding!). -/
theorem fs_accept_requires_revival_step {Msg : Type}
    {P Q : PresObj} {r : Recv Nat Msg P.Stmt Q.Stmt} (g : RbrGhost P Q r)
    (coinCard : Nat → Nat) (stmt : P.Stmt)
    (hFalse : ¬ P.Meaning stmt)
    (sched : List (Fin r.N))
    (stepAt : (i : Fin r.N) → FsQueryStep Msg r.N i)
    (replies : List Nat)
    (tr : TranscriptPrefix Msg) (b : Q.Stmt)
    (hTrIn : tr ∈ runFsSchedule coinCard sched stepAt [[]] replies)
    (hLen : tr.length = r.N)
    (hRun : r.run stmt tr = some b)
    (hMean : Q.Meaning b) :
    HasRevivalStep coinCard (g.Live stmt) sched stepAt [[]] replies := by
  have hInitDoom : AllDoomed (g.Live stmt) [[]] := by
    intro p hp
    cases List.mem_cons.mp hp with
    | inl hEq => exact hEq ▸ g.doomed_init stmt hFalse
    | inr hNil => cases hNil
  have hTrLive : g.Live stmt tr := g.accept_live stmt tr b hLen hRun hMean
  by_cases hRev : HasRevivalStep coinCard (g.Live stmt) sched stepAt [[]] replies
  · exact hRev
  · exfalso
    have hEndDoom := fs_allDoomed_preserved coinCard (g.Live stmt) stepAt sched [[]]
      (.head _) hInitDoom replies hRev
    exact hEndDoom tr hTrIn hTrLive

/-- Total cardinality $\prod_{t < T} \mathsf{coinCard}(r_t)$ of the product oracle reply space. -/
@[expose] def schedSpaceCard {rN : Nat} (coinCard : Nat → Nat) : List (Fin rN) → Nat
  | [] => 1
  | i :: rest => coinCard i.val * schedSpaceCard coinCard rest

/-- Exact rational sum $\sum_{t < T} \frac{\mathsf{badCard}(r_t)}{\mathsf{coinCard}(r_t)}$
stored as `(num, den)` (`0` Mathlib). -/
@[expose] def fsCumulativeBound {rN : Nat} (badCard coinCard : Nat → Nat) :
    List (Fin rN) → Nat × Nat
  | [] => (0, 1)
  | i :: rest =>
    let (nRest, dRest) := fsCumulativeBound badCard coinCard rest
    (badCard i.val * dRest + coinCard i.val * nRest, coinCard i.val * dRest)

/-- Each query selects a prefix of the scheduled length. Membership is
checked on the realized execution, so later rounds need no length-i
element in a history containing only the empty prefix. -/
abbrev FsPlan (Msg : Type) (rN : Nat) :=
  (i : Fin rN) → List (TranscriptPrefix Msg) →
    {p : TranscriptPrefix Msg // p.length = i.val} × Msg

@[expose] def FsQueryStep.plan {Msg : Type} {n : Nat}
    (steps : (i : Fin n) → FsQueryStep Msg n i) : FsPlan Msg n :=
  fun i hist => (⟨(steps i).choosePrefix hist, (steps i).prefix_len hist⟩, (steps i).chooseMsg hist)

/-- Computable exact count of oracle reply tuples in $\prod_{t < T} \mathrm{Fin}(\mathsf{coinCard}(r_t))$
on which an adaptive adversary triggers at least one revival step (parameterized by a sound
Boolean liveness oracle `liveDec`). -/
@[expose] def planRevivalCount {Msg : Type} {rN : Nat} (coinCard : Nat → Nat)
    (liveDec : TranscriptPrefix Msg → Bool)
    (stepAt : FsPlan Msg rN) :
    (sched : List (Fin rN)) → List (TranscriptPrefix Msg) → Nat
  | [], _ => 0
  | i :: rest, hist =>
    let st := stepAt i hist
    let pref := st.1.val
    let m := st.2
    let prefDoom := !liveDec pref
    sumNat ((finRange (coinCard i.val)).map fun ch =>
      let nextPref := pref ++ [(m, ch.val)]
      if prefDoom && liveDec nextPref then
        schedSpaceCard coinCard rest
      else
        planRevivalCount coinCard liveDec stepAt rest (nextPref :: hist))

/-- Computable exact count of oracle reply tuples in $\prod_{t < T} \mathrm{Fin}(\mathsf{coinCard}(r_t))$
on which an adaptive adversary triggers at least one revival step (parameterized by a sound
Boolean liveness oracle `liveDec`). -/
@[expose] def revivalTupleCount {Msg : Type} {rN : Nat} (coinCard : Nat → Nat)
    (liveDec : TranscriptPrefix Msg → Bool)
    (stepAt : (i : Fin rN) → FsQueryStep Msg rN i) :
    (sched : List (Fin rN)) → List (TranscriptPrefix Msg) → Nat :=
  planRevivalCount coinCard liveDec (FsQueryStep.plan stepAt)

private theorem sumNat_map_le_local {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : sumNat (l.map f) ≤ sumNat (l.map g) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    simp only [List.map_cons, sumNat]
    exact Nat.add_le_add (h a (.head _)) (ih (fun y hy => h y (.tail _ hy)))

private theorem sumNat_map_add_local {α : Type} (l : List α) (f g : α → Nat) :
    sumNat (l.map fun x => f x + g x) = sumNat (l.map f) + sumNat (l.map g) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, sumNat, ih]; omega

private theorem sumNat_map_const_local {α : Type} (l : List α) (c : Nat) :
    sumNat (l.map fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumNat]
  | cons _ as ih => simp only [List.map_cons, List.length_cons, sumNat, ih, Nat.succ_mul]; omega

private theorem sumNat_map_mul_right_local {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    sumNat (l.map fun x => f x * c) = sumNat (l.map f) * c := by
  induction l with
  | nil => simp [sumNat]
  | cons a as ih => simp only [List.map_cons, sumNat, ih, Nat.add_mul]

private theorem finRange_len_local : (n : Nat) → (finRange n).length = n
  | 0 => rfl
  | k + 1 => by simp only [finRange, List.length_cons, List.length_map, finRange_len_local k]

private theorem filter_len_eq_sum_local {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = sumNat (l.map fun x => if p x then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter, List.map_cons, sumNat]
    cases p a <;> simp [ih, Nat.add_comm]

/-- **Bridge 2 — Exact Zero-Rewinding Oracle-Squeezed Fiat–Shamir Soundness Bound
(`oracleSqueezed_fs_bad_bound_plan`):**
Across ANY adaptive `T`-query schedule `sched : List (Fin r.N)`, the exact fraction of oracle
reply tuples causing a revival step (and hence any false acceptance) is bounded by
$\sum_{t < T} \frac{\mathsf{badCard}(r_t)}{\mathsf{coinCard}(r_t)}$ with **zero rewinding**! -/
theorem oracleSqueezed_fs_bad_bound_plan {Msg : Type}
    {P Q : PresObj} {r : Recv Nat Msg P.Stmt Q.Stmt} (g : RbrGhost P Q r)
    (coinCard : Nat → Nat) (stmt : P.Stmt)
    (liveDec : TranscriptPrefix Msg → Bool)
    (hLiveIff : ∀ pref, liveDec pref = true ↔ g.Live stmt pref)
    (stepAt : FsPlan Msg r.N) :
    (sched : List (Fin r.N)) → (hist : List (TranscriptPrefix Msg)) →
    planRevivalCount coinCard liveDec stepAt sched hist *
      (fsCumulativeBound g.badCard coinCard sched).2 ≤
    (fsCumulativeBound g.badCard coinCard sched).1 * schedSpaceCard coinCard sched
  | [], _ => Nat.le_refl 0
  | i :: rest, hist => by
    rw [planRevivalCount, fsCumulativeBound, schedSpaceCard]
    dsimp only
    let st := stepAt i hist
    let pref := st.1.val
    let m := st.2
    let prefDoom := !liveDec pref
    let bRest := fsCumulativeBound g.badCard coinCard rest
    let nRest := bRest.1
    let dRest := bRest.2
    let spRest := schedSpaceCard coinCard rest
    -- Split each `ch : Fin (coinCard i.val)` into step-0 revival contribution + rest contribution.
    have hSplit :
        sumNat ((finRange (coinCard i.val)).map fun ch =>
          if prefDoom && liveDec (pref ++ [(m, ch.val)]) then spRest
          else planRevivalCount coinCard liveDec stepAt rest ((pref ++ [(m, ch.val)]) :: hist)) ≤
        sumNat ((finRange (coinCard i.val)).map fun ch =>
          (if prefDoom && liveDec (pref ++ [(m, ch.val)]) then 1 else 0) * spRest +
          planRevivalCount coinCard liveDec stepAt rest ((pref ++ [(m, ch.val)]) :: hist)) := by
      apply sumNat_map_le_local
      intro ch _
      cases (prefDoom && liveDec (pref ++ [(m, ch.val)])) with
      | true => simp [Nat.one_mul]
      | false => simp
    rw [sumNat_map_add_local, sumNat_map_mul_right_local, ← filter_len_eq_sum_local] at hSplit
    -- Step-0 revival count is `≤ g.badCard i.val`.
    have hStep0Count :
        ((finRange (coinCard i.val)).filter fun ch =>
          prefDoom && liveDec (pref ++ [(m, ch.val)])).length ≤ g.badCard i.val := by
      cases hPD : liveDec pref with
      | true =>
        have hF : prefDoom = false := by simp [prefDoom, hPD]
        have hEmpty : ((finRange (coinCard i.val)).filter fun ch =>
            prefDoom && liveDec (pref ++ [(m, ch.val)])).length = 0 := by
          simp [hF]
        rw [hEmpty]
        exact Nat.zero_le _
      | false =>
        have hT : prefDoom = true := by simp [prefDoom, hPD]
        have hDoom : ¬ g.Live stmt pref := fun hL => by
          have := (hLiveIff pref).mpr hL
          rw [hPD] at this; cases this
        have hPrefLen : pref.length = i.val := st.1.property
        have hLt : pref.length < r.N := hPrefLen ▸ i.isLt
        have hFilterEq :
            ((finRange (coinCard i.val)).filter fun ch =>
              prefDoom && liveDec (pref ++ [(m, ch.val)])).length =
            ((finRange (coinCard pref.length)).filter fun ch =>
              liveDec (pref ++ [(m, ch.val)])).length := by
          rw [← hPrefLen]
          simp only [hT, Bool.true_and]
        rw [hFilterEq, ← hPrefLen]
        exact oracleSqueezed_fs_revival_count_le g coinCard stmt pref m hLt hDoom
          (fun ch => liveDec (pref ++ [(m, ch.val)]))
          (fun ch h => (hLiveIff _).mp h)
    -- Multiply `hSplit` by `coinCard i.val * dRest`.
    have hMul := Nat.mul_le_mul_right (coinCard i.val * dRest) hSplit
    rw [Nat.add_mul] at hMul
    -- Bound Term 1: `count0 * spRest * (C * dRest) ≤ (badCard * dRest) * (C * spRest)`.
    have hTerm1 :
        ((finRange (coinCard i.val)).filter fun ch =>
          prefDoom && liveDec (pref ++ [(m, ch.val)])).length * spRest *
            (coinCard i.val * dRest) ≤
        g.badCard i.val * dRest * (coinCard i.val * spRest) := by
      have hSc := Nat.mul_le_mul_right (dRest * (coinCard i.val * spRest)) hStep0Count
      have hL :
          ((finRange (coinCard i.val)).filter fun ch =>
            prefDoom && liveDec (pref ++ [(m, ch.val)])).length *
            (dRest * (coinCard i.val * spRest)) =
          ((finRange (coinCard i.val)).filter fun ch =>
            prefDoom && liveDec (pref ++ [(m, ch.val)])).length * spRest *
            (coinCard i.val * dRest) := by
        simp only [Nat.mul_assoc]
        congr 1
        calc dRest * (coinCard i.val * spRest)
            = (dRest * coinCard i.val) * spRest := (Nat.mul_assoc _ _ _).symm
          _ = spRest * (dRest * coinCard i.val) := Nat.mul_comm _ _
          _ = spRest * (coinCard i.val * dRest) := by rw [Nat.mul_comm dRest (coinCard i.val)]
      have hR :
          g.badCard i.val * (dRest * (coinCard i.val * spRest)) =
          g.badCard i.val * dRest * (coinCard i.val * spRest) := by
        rw [← Nat.mul_assoc]
      rwa [hL, hR] at hSc
    -- Bound Term 2 via IH on `rest` for every `ch : Fin (coinCard i.val)`.
    have hTerm2 :
        sumNat ((finRange (coinCard i.val)).map fun ch =>
          planRevivalCount coinCard liveDec stepAt rest ((pref ++ [(m, ch.val)]) :: hist)) *
            (coinCard i.val * dRest) ≤
        coinCard i.val * nRest * (coinCard i.val * spRest) := by
      rw [← sumNat_map_mul_right_local]
      have hEach :
          sumNat ((finRange (coinCard i.val)).map fun ch =>
            planRevivalCount coinCard liveDec stepAt rest ((pref ++ [(m, ch.val)]) :: hist) *
              (coinCard i.val * dRest)) ≤
          sumNat ((finRange (coinCard i.val)).map fun _ => nRest * spRest * coinCard i.val) := by
        apply sumNat_map_le_local
        intro ch _
        have hIH := oracleSqueezed_fs_bad_bound_plan g coinCard stmt liveDec hLiveIff stepAt rest
          ((pref ++ [(m, ch.val)]) :: hist)
        have hSc := Nat.mul_le_mul_right (coinCard i.val) hIH
        have hSwap :
            planRevivalCount coinCard liveDec stepAt rest ((pref ++ [(m, ch.val)]) :: hist) *
              (coinCard i.val * dRest) =
            planRevivalCount coinCard liveDec stepAt rest ((pref ++ [(m, ch.val)]) :: hist) *
              dRest * coinCard i.val := by
          rw [Nat.mul_comm (coinCard i.val) dRest, ← Nat.mul_assoc]
        rwa [hSwap]
      refine Nat.le_trans hEach ?_
      rw [sumNat_map_const_local, finRange_len_local]
      have hEq :
          coinCard i.val * (nRest * spRest * coinCard i.val) =
          coinCard i.val * nRest * (coinCard i.val * spRest) := by
        simp only [Nat.mul_assoc]
        congr 1; congr 1
        exact Nat.mul_comm spRest (coinCard i.val)
      exact Nat.le_of_eq hEq
    refine Nat.le_trans hMul ?_
    rw [Nat.add_mul]
    exact Nat.add_le_add hTerm1 hTerm2

/-- **Bridge 2 — Exact Zero-Rewinding Oracle-Squeezed Fiat–Shamir Soundness Bound
(`oracleSqueezed_fs_bad_bound`):**
Across ANY adaptive `T`-query schedule `sched : List (Fin r.N)`, the exact fraction of oracle
reply tuples causing a revival step (and hence any false acceptance) is bounded by
$\sum_{t < T} \frac{\mathsf{badCard}(r_t)}{\mathsf{coinCard}(r_t)}$ with **zero rewinding**! -/
theorem oracleSqueezed_fs_bad_bound {Msg : Type}
    {P Q : PresObj} {r : Recv Nat Msg P.Stmt Q.Stmt} (g : RbrGhost P Q r)
    (coinCard : Nat → Nat) (stmt : P.Stmt)
    (liveDec : TranscriptPrefix Msg → Bool)
    (hLiveIff : ∀ pref, liveDec pref = true ↔ g.Live stmt pref)
    (stepAt : (i : Fin r.N) → FsQueryStep Msg r.N i) :
    (sched : List (Fin r.N)) → (hist : List (TranscriptPrefix Msg)) →
    revivalTupleCount coinCard liveDec stepAt sched hist *
      (fsCumulativeBound g.badCard coinCard sched).2 ≤
    (fsCumulativeBound g.badCard coinCard sched).1 * schedSpaceCard coinCard sched :=
  oracleSqueezed_fs_bad_bound_plan g coinCard stmt liveDec hLiveIff (FsQueryStep.plan stepAt)

/-- Concrete 1-round liveness predicate and query step witnessing `AllDoomed` and `HasRevivalStep`. -/
@[expose] def witnessFsLive : TranscriptPrefix Unit → Prop :=
  fun p => p = [((), 0)]

@[expose] def witnessFsStep0 : (i : Fin 1) → FsQueryStep Unit 1 i := fun i =>
  { choosePrefix := fun _ => []
    chooseMsg    := fun _ => ()
    prefix_len   := fun _ => by cases i with | mk v hv => simp; omega
    prefix_mem   := fun _ h => h }

/-- Closed concrete witness establishing `AllDoomed` and `HasRevivalStep` on a 1-round guess-a-coin
protocol (`witnessFsLive`). -/
theorem fs_state_restoration_witness :
    AllDoomed witnessFsLive [[]] ∧
    HasRevivalStep (fun _ => 2) witnessFsLive [⟨0, by decide⟩] witnessFsStep0 [[]] [0] := by
  refine ⟨?_, ?_⟩
  · intro p hp hEq
    cases List.mem_cons.mp hp with
    | inl hNil => rw [hNil] at hEq; cases hEq
    | inr hF => cases hF
  · unfold HasRevivalStep
    exact Or.inl ⟨(fun h => by cases h), rfl⟩

/-! ## 3. Bridge 3 — Causal Query-Log Merkle Multi-Opening Extraction (`0 Classical.choice`) -/

/-- Input pair `(left, right)` to a 2-to-1 256-bit Merkle compression function. -/
structure HashInput where
  left  : Hash256
  right : Hash256
  deriving DecidableEq, Repr, Inhabited

/-- Time-ordered hash query log recording `(input, output)` evaluations of `H`. -/
abbrev HashLog := List (HashInput × Hash256)

/-- Every logged entry in `log` is a truthful evaluation of `H`. -/
@[expose] def HashLogConsistent (H : Hash256 → Hash256 → Hash256) (log : HashLog) : Prop :=
  ∀ e ∈ log, H e.1.left e.1.right = e.2

/-- Explicit hash collision witness inside `log`. -/
@[expose] def LogCollision (log : HashLog) : Prop :=
  ∃ e₁ ∈ log, ∃ e₂ ∈ log, e₁.1 ≠ e₂.1 ∧ e₁.2 = e₂.2

/-- Any collision in a consistent `HashLog` immediately yields a `Hash256Collision H`. -/
theorem logCollision_implies_hash256Collision (H : Hash256 → Hash256 → Hash256) (log : HashLog)
    (hCons : HashLogConsistent H log) (hCol : LogCollision log) : Hash256Collision H := by
  obtain ⟨e₁, he₁, e₂, he₂, hNe, hOutEq⟩ := hCol
  have h1 : H e₁.1.left e₁.1.right = e₁.2 := hCons e₁ he₁
  have h2 : H e₂.1.left e₂.1.right = e₂.2 := hCons e₂ he₂
  have hDiff : e₁.1.left ≠ e₂.1.left ∨ e₁.1.right ≠ e₂.1.right := by
    by_cases hL : e₁.1.left = e₂.1.left
    · right
      intro hR
      apply hNe
      rcases e₁ with ⟨⟨l₁, r₁⟩, o₁⟩
      rcases e₂ with ⟨⟨l₂, r₂⟩, o₂⟩
      dsimp only at hL hR
      rw [hL, hR]
    · exact Or.inl hL
  exact ⟨e₁.1.left, e₁.1.right, e₂.1.left, e₂.1.right, hDiff, h1.trans (hOutEq.trans h2.symm)⟩

/-- Computable backwards scan through `preLog` finding the most recent preimage of `digest`
(`0 Classical.choice`). -/
@[expose] def findPreimageAux : HashLog → Hash256 → Option HashInput
  | [], _ => none
  | (inp, out) :: rest, d => if out == d then some inp else findPreimageAux rest d

@[expose] def findPreimage (preLog : HashLog) (digest : Hash256) : Option HashInput :=
  findPreimageAux preLog.reverse digest

private theorem findPreimageAux_mem {log : HashLog} {d : Hash256} {inp : HashInput} :
    findPreimageAux log d = some inp → (inp, d) ∈ log := by
  induction log with
  | nil => intro h; cases h
  | cons hd tl ih =>
    cases hd with
    | mk hi ho =>
      unfold findPreimageAux
      cases hEq : (ho == d) with
      | true =>
        simp only [↓reduceIte]
        intro hSome
        injection hSome with hInp
        have hdEq : ho = d := beq_iff_eq.mp hEq
        subst hInp; subst hdEq
        exact .head _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        intro hSome
        exact .tail _ (ih hSome)

private theorem findPreimage_mem {preLog : HashLog} {d : Hash256} {inp : HashInput}
    (h : findPreimage preLog d = some inp) : (inp, d) ∈ preLog :=
  List.mem_reverse.mp (findPreimageAux_mem h)

/-- Canonical leaf index encoded by a bottom-up Merkle sibling path (`step.isRight = true` means
current node is left child, contributing bit `0`; `false` means right child, contributing bit `1`). -/
@[expose] def pathIndex : List MerkleStep256 → Nat
  | [] => 0
  | step :: rest => (if step.isRight then 0 else 1) + 2 * pathIndex rest

/-- **Computable Straight-Line Pre-Challenge Merkle Tree Extractor (`extractPreChallengeLeaf`):**
Walks top-down from `root` for `depth` steps along bit index `idx`, looking up each internal
node's preimage strictly in `preLog = log.take commitIdx` (`0 Classical.choice`!). -/
@[expose] def extractPreChallengeLeaf (preLog : HashLog) :
    Nat → Hash256 → Nat → Option Hash256
  | 0, cur, _ => some cur
  | d + 1, cur, idx =>
    match findPreimage preLog cur with
    | none => none
    | some inp =>
      let goLeft := (idx / (2 ^ d)) % 2 == 0
      let child := if goLeft then inp.left else inp.right
      extractPreChallengeLeaf preLog d child (idx % (2 ^ d))

/-- Check that every Merkle compression step along `path` from `cur` was logged in `log`. -/
@[expose] def pathStepsLogged (H : Hash256 → Hash256 → Hash256) (log : HashLog) :
    Hash256 → List MerkleStep256 → Bool
  | _, [] => true
  | cur, step :: rest =>
    let inp : HashInput :=
      if step.isRight then ⟨cur, step.sibling⟩ else ⟨step.sibling, cur⟩
    let next := H inp.left inp.right
    memBool (inp, next) log && pathStepsLogged H log next rest

/-- Full logged Merkle opening verification against `root` using `HashLog` evaluations. -/
@[expose] def verifyMerkleLog (H : Hash256 → Hash256 → Hash256) (log : HashLog)
    (leaf root : Hash256) (sibs : List MerkleStep256) : Bool :=
  verifyMerklePath256 H leaf root sibs && pathStepsLogged H log leaf sibs

/-- Predicate witnessing that some internal node along the verifying path from `leaf` to `root`
lacks ANY preimage in `preLog` (a post-challenge preimage/root guess!). -/
@[expose] def UnpreimagedInPrefix (preLog : HashLog) (H : Hash256 → Hash256 → Hash256) :
    Hash256 → List MerkleStep256 → Prop
  | _, [] => False
  | cur, step :: rest =>
    let next := if step.isRight then H cur step.sibling else H step.sibling cur
    findPreimage preLog next = none ∨ UnpreimagedInPrefix preLog H next rest

private theorem mem_take_imp_mem {α : Type} {x : α} :
    {n : Nat} → {l : List α} → x ∈ l.take n → x ∈ l
  | 0, _, h => by cases h
  | _ + 1, [], h => by cases h
  | n + 1, y :: ys, h => by
    simp only [List.take] at h
    cases List.mem_cons.mp h with
    | inl hEq => exact hEq ▸ .head _
    | inr hTl => exact .tail _ (mem_take_imp_mem hTl)

private theorem pathIndex_lt_pow2 : (sibs : List MerkleStep256) → pathIndex sibs < 2 ^ sibs.length
  | [] => by decide
  | step :: rest => by
    have ih := pathIndex_lt_pow2 rest
    unfold pathIndex
    simp only [List.length_cons, Nat.pow_succ]
    cases step.isRight <;> simp <;> omega

private theorem pathIndex_append_singleton (sibs : List MerkleStep256) (top : MerkleStep256) :
    pathIndex (sibs ++ [top]) =
      pathIndex sibs + (if top.isRight then 0 else 1) * 2 ^ sibs.length := by
  induction sibs with
  | nil =>
    simp [pathIndex]
  | cons s rest ih =>
    simp only [List.cons_append, pathIndex, ih, List.length_cons, Nat.pow_succ]
    cases s.isRight <;> cases top.isRight <;> simp <;> omega

private theorem computeMerkleRoot_append_singleton (H : Hash256 → Hash256 → Hash256)
    (leaf : Hash256) (sibs : List MerkleStep256) (top : MerkleStep256) :
    computeMerkleRoot256 H leaf (sibs ++ [top]) =
      let mid := computeMerkleRoot256 H leaf sibs
      if top.isRight then H mid top.sibling else H top.sibling mid := by
  induction sibs generalizing leaf with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.cons_append, computeMerkleRoot256, Aurora.Prelude.computeMerkleRoot]
    exact ih _

private theorem pathStepsLogged_append_singleton (H : Hash256 → Hash256 → Hash256) (log : HashLog)
    (leaf : Hash256) (sibs : List MerkleStep256) (top : MerkleStep256) :
    pathStepsLogged H log leaf (sibs ++ [top]) = true ↔
      pathStepsLogged H log leaf sibs = true ∧
      (let mid := computeMerkleRoot256 H leaf sibs
       let inp : HashInput := if top.isRight then ⟨mid, top.sibling⟩ else ⟨top.sibling, mid⟩
       (inp, H inp.left inp.right) ∈ log) := by
  induction sibs generalizing leaf with
  | nil =>
    simp only [List.nil_append, pathStepsLogged, computeMerkleRoot256, Aurora.Prelude.computeMerkleRoot, Bool.and_true, true_and]
    exact memBool_eq_true_iff _ log
  | cons s rest ih =>
    simp only [List.cons_append, pathStepsLogged, computeMerkleRoot256, Aurora.Prelude.computeMerkleRoot, Bool.and_eq_true]
    have hNextEq :
        H (if s.isRight then (⟨leaf, s.sibling⟩ : HashInput) else ⟨s.sibling, leaf⟩).left
          (if s.isRight then (⟨leaf, s.sibling⟩ : HashInput) else ⟨s.sibling, leaf⟩).right =
        (if s.isRight then H leaf s.sibling else H s.sibling leaf) := by
      cases s.isRight <;> rfl
    rw [hNextEq, ih]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩

private theorem unpreimaged_append_singleton (preLog : HashLog) (H : Hash256 → Hash256 → Hash256)
    (leaf : Hash256) (sibs : List MerkleStep256) (top : MerkleStep256) :
    UnpreimagedInPrefix preLog H leaf (sibs ++ [top]) ↔
      UnpreimagedInPrefix preLog H leaf sibs ∨
      findPreimage preLog
        (let mid := computeMerkleRoot256 H leaf sibs
         if top.isRight then H mid top.sibling else H top.sibling mid) = none := by
  induction sibs generalizing leaf with
  | nil =>
    simp only [List.nil_append, UnpreimagedInPrefix, computeMerkleRoot256, Aurora.Prelude.computeMerkleRoot, false_or, or_false]
  | cons s rest ih =>
    simp only [List.cons_append, UnpreimagedInPrefix, computeMerkleRoot256, Aurora.Prelude.computeMerkleRoot, ih]
    exact ⟨fun h => by rcases h with h1 | h2 | h3; exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2); exact Or.inr h3,
           fun h => by rcases h with (h1 | h2) | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3)⟩

private theorem causalLog_extract_aux (H : Hash256 → Hash256 → Hash256)
    (log : HashLog) (commitIdx : Nat) :
    (d : Nat) → (sibs : List MerkleStep256) → sibs.length = d →
    (leaf : Hash256) →
    pathStepsLogged H log leaf sibs = true →
    extractPreChallengeLeaf (log.take commitIdx) d
      (computeMerkleRoot256 H leaf sibs) (pathIndex sibs) = some leaf ∨
    LogCollision log ∨
    UnpreimagedInPrefix (log.take commitIdx) H leaf sibs
  | 0, [], _, leaf, _ => Or.inl rfl
  | 0, _ :: _, hLen, _, _ => by cases hLen
  | d + 1, [], hLen, _, _ => by cases hLen
  | d + 1, s :: rest, hLen, leaf, hLogged => by
    -- Split `s :: rest` into `init ++ [top]` where `init.length = d`.
    have hNonEmpty : (s :: rest) ≠ [] := List.cons_ne_nil s rest
    have hSplit : ∃ (init : List MerkleStep256) (top : MerkleStep256), s :: rest = init ++ [top] := by
      cases hRev : (s :: rest).reverse with
      | nil =>
        have hLen0 := congrArg List.length hRev
        simp at hLen0
      | cons top initRev =>
        refine ⟨initRev.reverse, top, ?_⟩
        have hBack := congrArg List.reverse hRev
        rw [List.reverse_reverse, List.reverse_cons] at hBack
        exact hBack
    obtain ⟨init, top, hEqList⟩ := hSplit
    rw [hEqList] at hLen hLogged ⊢
    have hInitLen : init.length = d := by
      simp only [List.length_append, List.length_singleton] at hLen
      omega
    obtain ⟨hInitLog, hTopLog⟩ := (pathStepsLogged_append_singleton H log leaf init top).mp hLogged
    rw [computeMerkleRoot_append_singleton, pathIndex_append_singleton, unpreimaged_append_singleton]
    let mid := computeMerkleRoot256 H leaf init
    let topInp : HashInput := if top.isRight then ⟨mid, top.sibling⟩ else ⟨top.sibling, mid⟩
    let rootVal : Hash256 := if top.isRight then H mid top.sibling else H top.sibling mid
    have hTopOut : H topInp.left topInp.right = rootVal := by
      dsimp only [topInp, rootVal]
      cases top.isRight <;> rfl
    have hTopInLog : (topInp, rootVal) ∈ log := hTopOut ▸ hTopLog
    unfold extractPreChallengeLeaf
    cases hFind : findPreimage (log.take commitIdx) rootVal with
    | none =>
      exact Or.inr (Or.inr (Or.inr rfl))
    | some preInp =>
      have hPreInLog : (preInp, rootVal) ∈ log := mem_take_imp_mem (findPreimage_mem hFind)
      by_cases hInpEq : preInp = topInp
      · subst hInpEq
        -- Compute top bit and remainder of `pathIndex init + bit * 2^d`.
        have hLtPow : pathIndex init < 2 ^ d := hInitLen ▸ pathIndex_lt_pow2 init
        have hPowPos : 0 < 2 ^ d := Nat.pow_pos (by decide : 0 < 2)
        have hDiv : (pathIndex init + (if top.isRight then 0 else 1) * 2 ^ init.length) / 2 ^ d =
            (if top.isRight then 0 else 1) := by
          rw [hInitLen, Nat.add_mul_div_right _ _ hPowPos, Nat.div_eq_of_lt hLtPow, Nat.zero_add]
        have hMod : (pathIndex init + (if top.isRight then 0 else 1) * 2 ^ init.length) % 2 ^ d =
            pathIndex init := by
          rw [hInitLen, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hLtPow]
        have hChild :
            (if (((pathIndex init + (if top.isRight then 0 else 1) * 2 ^ init.length) / 2 ^ d) % 2 == 0)
             then topInp.left else topInp.right) = mid := by
          rw [hDiv]
          dsimp only [topInp, mid]
          cases top.isRight <;> rfl
        dsimp only
        rw [hChild, hMod]
        cases causalLog_extract_aux H log commitIdx d init hInitLen leaf hInitLog with
        | inl hExt => exact Or.inl hExt
        | inr hOr =>
          cases hOr with
          | inl hCol => exact Or.inr (Or.inl hCol)
          | inr hUnp => exact Or.inr (Or.inr (Or.inl hUnp))
      · exact Or.inr (Or.inl ⟨(preInp, rootVal), hPreInLog, (topInp, rootVal), hTopInLog, hInpEq, rfl⟩)

/-- **Bridge 3 — Causal Query-Log Merkle Extraction or Collision
(`causalLog_merkle_extract_or_collision`):**
For ANY post-challenge Merkle opening `(leaf, sibs)` verifying against `root` under `verifyMerkleLog`:
1. `extractPreChallengeLeaf (log.take commitIdx) sibs.length root (pathIndex sibs) = some leaf`
   (the prover already committed that exact leaf *before* squeezing challenges), OR
2. `LogCollision log` (an explicit hash collision pair in `log`, implying `Hash256Collision H`), OR
3. `UnpreimagedInPrefix (log.take commitIdx) H leaf sibs` (an unlogged/unpreimaged post-challenge
   node or root guess). -/
theorem causalLog_merkle_extract_or_collision (H : Hash256 → Hash256 → Hash256)
    (log : HashLog) (commitIdx : Nat) (leaf root : Hash256) (sibs : List MerkleStep256)
    (hVer : verifyMerkleLog H log leaf root sibs = true) :
    extractPreChallengeLeaf (log.take commitIdx) sibs.length root (pathIndex sibs) = some leaf ∨
    LogCollision log ∨
    UnpreimagedInPrefix (log.take commitIdx) H leaf sibs := by
  unfold verifyMerkleLog verifyMerklePath256 Aurora.Prelude.verifyMerklePath at hVer
  rw [Bool.and_eq_true] at hVer
  obtain ⟨hRootEqB, hLogged⟩ := hVer
  have hRootEq : computeMerkleRoot256 H leaf sibs = root := beq_iff_eq.mp hRootEqB
  rw [← hRootEq]
  exact causalLog_extract_aux H log commitIdx sibs.length sibs rfl leaf hLogged

/-! ### 3.1 Concrete Depth-2 Inhabited Closed Extraction Witness -/

@[expose] def wLeaf0 : Hash256 := ⟨10, 0, 0, 0⟩
@[expose] def wLeaf1 : Hash256 := ⟨11, 0, 0, 0⟩
@[expose] def wLeaf2 : Hash256 := ⟨12, 0, 0, 0⟩
@[expose] def wLeaf3 : Hash256 := ⟨13, 0, 0, 0⟩
@[expose] def wNode0 : Hash256 := defaultCompress256 wLeaf0 wLeaf1
@[expose] def wNode1 : Hash256 := defaultCompress256 wLeaf2 wLeaf3
@[expose] def wRoot  : Hash256 := defaultCompress256 wNode0 wNode1

/-- Depth-2 query log with 3 pre-challenge tree hashes (`commitIdx = 3`) + 1 post-challenge entry. -/
@[expose] def depth2WitnessLog : HashLog :=
  [ (⟨wLeaf0, wLeaf1⟩, wNode0),
    (⟨wLeaf2, wLeaf3⟩, wNode1),
    (⟨wNode0, wNode1⟩, wRoot),
    (⟨wLeaf0, wLeaf2⟩, defaultCompress256 wLeaf0 wLeaf2) ]

/-- Sibling path for leaf index `2` (`wLeaf2`: left child of `wNode1`, `wNode1` right child of `wRoot`). -/
@[expose] def depth2WitnessPath : List MerkleStep256 :=
  [ ⟨wLeaf3, true⟩, ⟨wNode0, false⟩ ]

set_option maxRecDepth 16384 in
/-- Closed depth-2 inhabited witness certifying `HashLogConsistent`, `verifyMerkleLog = true`,
and exact straight-line pre-challenge extraction `extractPreChallengeLeaf ... = some wLeaf2`,
plus a closed `LogCollision` witness. -/
theorem depth2_merkle_extraction_witness :
    HashLogConsistent defaultCompress256 depth2WitnessLog ∧
    verifyMerkleLog defaultCompress256 depth2WitnessLog wLeaf2 wRoot depth2WitnessPath = true ∧
    extractPreChallengeLeaf (depth2WitnessLog.take 3) 2 wRoot (pathIndex depth2WitnessPath) = some wLeaf2 ∧
    LogCollision [(⟨wLeaf0, wLeaf1⟩, wLeaf0), (⟨wLeaf1, wLeaf0⟩, wLeaf0)] := by
  have hNeRootNode1 : wRoot ≠ wNode1 := by
    intro h
    have hw : wRoot.w0 = wNode1.w0 := congrArg (fun x : Hash256 => x.w0) h
    exact absurd hw (by decide)
  have hNeLeaf01 : wLeaf0 ≠ wLeaf1 := by
    intro h
    have hw : wLeaf0.w0 = wLeaf1.w0 := congrArg (fun x : Hash256 => x.w0) h
    exact absurd hw (by decide)
  have hNeInp01 : (HashInput.mk wLeaf2 wLeaf3, wNode1) ≠ (HashInput.mk wLeaf0 wLeaf1, wNode0) := by
    intro h
    have hw : wLeaf2.w0 = wLeaf0.w0 := congrArg (fun p : HashInput × Hash256 => p.1.left.w0) h
    exact absurd hw (by decide)
  have hNeInp20 : (HashInput.mk wNode0 wNode1, wRoot) ≠ (HashInput.mk wLeaf0 wLeaf1, wNode0) := by
    intro h
    have hw : wRoot.w0 = wNode0.w0 := congrArg (fun p : HashInput × Hash256 => p.2.w0) h
    exact absurd hw (by decide)
  have hNeInp21 : (HashInput.mk wNode0 wNode1, wRoot) ≠ (HashInput.mk wLeaf2 wLeaf3, wNode1) := by
    intro h
    exact hNeRootNode1 (congrArg Prod.snd h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    cases List.mem_cons.mp he with
    | inl h0 => subst h0; rfl
    | inr h1 =>
      cases List.mem_cons.mp h1 with
      | inl h1' => subst h1'; rfl
      | inr h2 =>
        cases List.mem_cons.mp h2 with
        | inl h2' => subst h2'; rfl
        | inr h3 =>
          cases List.mem_cons.mp h3 with
          | inl h3' => subst h3'; rfl
          | inr h4 => cases h4
  · unfold verifyMerkleLog verifyMerklePath256 Aurora.Prelude.verifyMerklePath Aurora.Prelude.computeMerkleRoot pathStepsLogged
      depth2WitnessPath depth2WitnessLog memBool
    dsimp only
    change (wRoot == wRoot &&
      ((if (HashInput.mk wLeaf2 wLeaf3, wNode1) = (HashInput.mk wLeaf0 wLeaf1, wNode0) then true
        else if (HashInput.mk wLeaf2 wLeaf3, wNode1) = (HashInput.mk wLeaf2 wLeaf3, wNode1) then true
        else _) &&
       ((if (HashInput.mk wNode0 wNode1, wRoot) = (HashInput.mk wLeaf0 wLeaf1, wNode0) then true
         else if (HashInput.mk wNode0 wNode1, wRoot) = (HashInput.mk wLeaf2 wLeaf3, wNode1) then true
         else if (HashInput.mk wNode0 wNode1, wRoot) = (HashInput.mk wNode0 wNode1, wRoot) then true
         else _) && true))) = true
    simp only [beq_self_eq_true, hNeInp01, hNeInp20, hNeInp21, ↓reduceIte, Bool.and_true]
  · have hBeqF : (wRoot == wNode1) = false := beq_eq_false_iff_ne.mpr hNeRootNode1
    have hIdx : pathIndex depth2WitnessPath = 2 := rfl
    rw [hIdx]
    have hFindRoot : findPreimage (depth2WitnessLog.take 3) wRoot = some (HashInput.mk wNode0 wNode1) := by
      unfold findPreimage depth2WitnessLog
      simp only [List.take, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        findPreimageAux, beq_self_eq_true, ↓reduceIte]
    have hFindNode1 : findPreimage (depth2WitnessLog.take 3) wNode1 = some (HashInput.mk wLeaf2 wLeaf3) := by
      unfold findPreimage depth2WitnessLog
      simp only [List.take, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        findPreimageAux, hBeqF, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rw [extractPreChallengeLeaf, hFindRoot]
    change extractPreChallengeLeaf (depth2WitnessLog.take 3) 1 wNode1 0 = some wLeaf2
    rw [extractPreChallengeLeaf, hFindNode1]
    rfl
  · refine ⟨(⟨wLeaf0, wLeaf1⟩, wLeaf0), .head _,
            (⟨wLeaf1, wLeaf0⟩, wLeaf0), .tail _ (.head _), ?_, rfl⟩
    intro h
    exact hNeLeaf01 (congrArg HashInput.left h)

/-! ### 3.2 Full-width prefix extraction

The log contains compression inputs. Recomputing their images under the
verifier's H rules out inconsistent claimed outputs. Directions go from
leaf to root, so the recursive call finds the parent before either child.
Only the committed prefix is available to this algorithm. -/

abbrev HashLog384 := List (Digest384 × Digest384)

@[expose] def extractPrefixOpening {D S : Type} [DecidableEq D]
    (step : D → Bool → S) (H : D → D → D) (pre : List (D × D)) (root : D) :
    List Bool → Option (D × List S)
  | [] => some (root, [])
  | b :: bs => do
    let (parent, path) ← extractPrefixOpening step H pre root bs
    let (l, r) ← pre.find? (fun pair => decide (H pair.1 pair.2 = parent))
    if b then some (l, step r true :: path) else some (r, step l false :: path)

private theorem prefixOpening_correct {D S : Type} [DecidableEq D]
    (step : D → Bool → S) (side : S → Bool) (sib : S → D)
    (hSide : ∀ d b, side (step d b) = b) (hSib : ∀ d b, sib (step d b) = d)
    (H : D → D → D) (pre : List (D × D)) (root : D) (bits : List Bool)
    (leaf : D) (path : List S)
    (h : extractPrefixOpening step H pre root bits = some (leaf, path)) :
    path.map side = bits ∧ Aurora.Prelude.computeMerkleRoot side sib H leaf path = root := by
  induction bits generalizing leaf path with
  | nil =>
    simp only [extractPrefixOpening, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    cases up : extractPrefixOpening step H pre root bs with
    | none => simp [extractPrefixOpening, up] at h
    | some pair =>
      obtain ⟨parent, tail⟩ := pair
      obtain ⟨dirs, valid⟩ := ih parent tail up
      cases hit : pre.find? (fun pair => decide (H pair.1 pair.2 = parent)) with
      | none => simp [extractPrefixOpening, up, hit] at h
      | some pair =>
        obtain ⟨l, r⟩ := pair
        have he := List.find?_some hit
        have eq : H l r = parent := of_decide_eq_true he
        cases b <;> simp [extractPrefixOpening, up, hit] at h <;>
          obtain ⟨rfl, rfl⟩ := h <;>
          simp only [List.map, hSide, dirs, Aurora.Prelude.computeMerkleRoot, hSib,
            Bool.false_eq_true, ↓reduceIte, eq, valid, and_self]

/-- A failed walk identifies a particular reachable ancestor with no logged
compression input, possibly the root itself. -/
theorem prefixOpening_missing {D S : Type} [DecidableEq D]
    (step : D → Bool → S) (H : D → D → D) (pre : List (D × D)) (root : D)
    (bits : List Bool) (h : extractPrefixOpening step H pre root bits = none) :
    ∃ lower b upper parent path, bits = lower ++ b :: upper ∧
      extractPrefixOpening step H pre root upper = some (parent, path) ∧
      ∀ e ∈ pre, H e.1 e.2 ≠ parent := by
  induction bits with
  | nil => cases h
  | cons b bs ih =>
    cases up : extractPrefixOpening step H pre root bs with
    | none =>
      obtain ⟨lo, bit, hi, p, path, eq, ep, miss⟩ := ih up
      exact ⟨b :: lo, bit, hi, p, path, congrArg (b :: ·) eq, ep, miss⟩
    | some pair =>
      obtain ⟨p, path⟩ := pair
      cases hit : pre.find? (fun e => decide (H e.1 e.2 = p)) with
      | none =>
        exact ⟨[], b, bs, p, path, rfl, up, fun e he eq =>
          List.find?_eq_none.mp hit e he (decide_eq_true eq)⟩
      | some pair =>
        obtain ⟨l, r⟩ := pair
        cases b <;> simp [extractPrefixOpening, up, hit] at h

@[expose] def extractPreChallengeLeaf384 (H : Digest384 → Digest384 → Digest384)
    (pre : HashLog384) (root : Digest384) (bits : List Bool) : Option Digest384 :=
  (extractPrefixOpening Aurora.Prelude.MerkleStep384.mk H pre root bits).map Prod.fst

/-- Verification uses the actual Prelude path verifier. The recovered path
is independently reconstructed from the root and directions alone. -/
theorem causalLog_merkle384_extract_or_collision (H : Digest384 → Digest384 → Digest384)
    (log : HashLog384) (commitIdx : Nat) (leaf root : Digest384) (path : List MerkleStep384)
    (h : verifyMerklePath384 H leaf root path = true) :
    extractPreChallengeLeaf384 H (log.take commitIdx) root (path.map Aurora.Prelude.MerkleStep384.isRight) =
        some leaf ∨
    Digest384Collision H ∨
    extractPrefixOpening Aurora.Prelude.MerkleStep384.mk H (log.take commitIdx) root
      (path.map Aurora.Prelude.MerkleStep384.isRight) = none := by
  unfold extractPreChallengeLeaf384
  cases ex : extractPrefixOpening Aurora.Prelude.MerkleStep384.mk H (log.take commitIdx) root
      (path.map Aurora.Prelude.MerkleStep384.isRight) with
  | none => exact Or.inr (Or.inr rfl)
  | some pair =>
    obtain ⟨l, p⟩ := pair
    obtain ⟨dirs, ok⟩ := prefixOpening_correct Aurora.Prelude.MerkleStep384.mk Aurora.Prelude.MerkleStep384.isRight
      Aurora.Prelude.MerkleStep384.sibling (fun _ _ => rfl) (fun _ _ => rfl) H _ root _ l p ex
    have hv : verifyMerklePath384 H l root p = true :=
      (digest384Eq_eq_true_iff _ root).mpr ok
    rcases verifyMerklePath384_binding H l leaf root p path dirs hv h with eq | col
    · exact Or.inl (congrArg some eq)
    · exact Or.inr (Or.inl col)

set_option maxRecDepth 16384 in
/-- Both orientations, with a later entry excluded. Removing the root
query from the allowed prefix makes the same walk fail. -/
theorem depth2_merkle384_extraction_witness :
    let a : Digest384 := ⟨1,2,3,4,5,6⟩
    let b : Digest384 := ⟨7,8,9,10,11,12⟩
    let c : Digest384 := ⟨13,14,15,16,17,18⟩
    let d := defaultCompress384 a b
    let root := defaultCompress384 c d
    let log : HashLog384 := [(a,b),(c,d),(b,c)]
    let path : List MerkleStep384 := [⟨b,true⟩, ⟨c,false⟩]
    verifyMerklePath384 defaultCompress384 a root path = true ∧
    extractPreChallengeLeaf384 defaultCompress384 (log.take 2) root [true,false] = some a ∧
    extractPreChallengeLeaf384 defaultCompress384 (log.take 1) root [true,false] = none := by
  intro a b c d root log path
  have ne : d ≠ root := by
    intro eq
    exact absurd (congrArg Aurora.Prelude.Digest384.w0 eq) (by decide)
  refine ⟨(digest384Eq_eq_true_iff root root).mpr rfl, ?_⟩
  change defaultCompress384 a b ≠ defaultCompress384 c (defaultCompress384 a b) at ne
  simp [extractPreChallengeLeaf384, extractPrefixOpening, log, d, root, List.find?, ne]

/-! ### 3.3 Counting on the actual reply tree -/

open Aurora.Proof.FoldCore
open Aurora.Proof.Soundcalc (ExactRat)

/-- Log each prefix extension, including its actual coin. The plan chooses
the prefix and message before the current reply is read. -/
@[expose] def fsQueries {Msg : Type} {n : Nat} (card : Nat → Nat) (plan : FsPlan Msg n) :
    List (Fin n) → List (TranscriptPrefix Msg) → List Nat →
    List (TranscriptPrefix Msg × Msg × Nat)
  | [], _, _ => []
  | _ :: _, _, [] => []
  | i :: rest, hist, c :: cs =>
    let st := plan i hist
    let p := st.1.val
    let ch := c % card i.val
    (p, st.2, ch) :: fsQueries card plan rest ((p ++ [(st.2, ch)]) :: hist) cs

@[expose] def queryRevives {Msg : Type} (live : TranscriptPrefix Msg → Bool)
    (q : TranscriptPrefix Msg × Msg × Nat) : Bool :=
  !live q.1 && live (q.1 ++ [q.2])

/-- Count an event over all tuples of independent uniform replies. -/
@[expose] def replyCount {n : Nat} (card : Nat → Nat) :
    List (Fin n) → (List Nat → Nat) → Nat
  | [], f => f []
  | i :: rest, f =>
    sumNat ((finRange (card i.val)).map fun c => replyCount card rest (fun cs => f (c.val :: cs)))

private theorem replyCount_one {n : Nat} (card : Nat → Nat) (sched : List (Fin n)) :
    replyCount card sched (fun _ => 1) = schedSpaceCard card sched := by
  induction sched with
  | nil => rfl
  | cons i rest ih =>
    simp only [replyCount, ih, sumNat_map_const_local, finRange_len_local, schedSpaceCard]

private theorem countRevival {Msg : Type} {n : Nat} (card : Nat → Nat)
    (live : TranscriptPrefix Msg → Bool) (plan : FsPlan Msg n)
    (sched : List (Fin n)) (hist : List (TranscriptPrefix Msg)) :
    replyCount card sched (fun cs =>
      if (fsQueries card plan sched hist cs).any (queryRevives live) then 1 else 0) =
      planRevivalCount card live plan sched hist := by
  induction sched generalizing hist with
  | nil => rfl
  | cons i rest ih =>
    rw [replyCount, planRevivalCount]
    apply congrArg sumNat
    apply congrArg (fun f => (finRange (card i.val)).map f)
    funext c
    simp only [fsQueries, List.any_cons, Nat.mod_eq_of_lt c.isLt, queryRevives]
    cases h : (!live (plan i hist).1.val &&
      live ((plan i hist).1.val ++ [((plan i hist).2, c.val)])) <;>
      simp only [Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte, replyCount_one, ih]

private theorem replyCount_cover {n : Nat} (card : Nat → Nat) (sched : List (Fin n))
    (a b c d : List Nat → Nat) (h : ∀ cs, a cs ≤ b cs + c cs + d cs) :
    replyCount card sched a ≤ replyCount card sched b +
      replyCount card sched c + replyCount card sched d := by
  induction sched generalizing a b c d with
  | nil => exact h []
  | cons i rest ih =>
    simp only [replyCount, ← sumNat_map_add_local]
    apply sumNat_map_le_local
    intro x hx
    exact ih _ _ _ _ (fun cs => h (x.val :: cs))

theorem schedSpaceCard_pos {n : Nat} (card : Nat → Nat) (hp : ∀ i, 0 < card i)
    (sched : List (Fin n)) : 0 < schedSpaceCard card sched := by
  induction sched with
  | nil => exact Nat.zero_lt_one
  | cons i rest ih => exact Nat.mul_pos (hp i.val) ih

private theorem fsDen {n : Nat} (bad card : Nat → Nat) (sched : List (Fin n)) :
    (fsCumulativeBound bad card sched).2 = schedSpaceCard card sched := by
  induction sched with
  | nil => rfl
  | cons i rest ih => simp only [fsCumulativeBound, schedSpaceCard, ih]

/-- Exact state-restoration, interior-capacity and Merkle error sum.
This union bound requires no independence between events. -/
@[expose] def bcsTotalErrorBound (εsr εcap εmerkle : ExactRat) : ExactRat :=
  (εsr.add εcap).add εmerkle

@[expose] def fsError {n : Nat} (bad card : Nat → Nat) (hp : ∀ i, 0 < card i)
    (sched : List (Fin n)) : ExactRat :=
  ⟨(fsCumulativeBound bad card sched).1, schedSpaceCard card sched,
    schedSpaceCard_pos card hp sched⟩

@[expose] def replyMass {n : Nat} (card : Nat → Nat) (hp : ∀ i, 0 < card i)
    (sched : List (Fin n)) (event : List Nat → Bool) : ExactRat :=
  ⟨replyCount card sched (fun cs => if event cs then 1 else 0),
    schedSpaceCard card sched, schedSpaceCard_pos card hp sched⟩

private theorem sumRat_le {n : Nat} (hn : 0 < n) (a b c d : Nat) (h : a ≤ b + c + d) :
    (ExactRat.mkPos a n hn).le (bcsTotalErrorBound (ExactRat.mkPos b n hn)
      (ExactRat.mkPos c n hn) (ExactRat.mkPos d n hn)) := by
  unfold bcsTotalErrorBound ExactRat.mkPos ExactRat.add ExactRat.le
  dsimp only
  have t := Nat.mul_le_mul_right (n * (n * n)) h
  simp only [Nat.add_mul, Nat.mul_assoc] at t ⊢
  exact t

/-- The finite experiment charges exactly the union of revival tuples,
capacity events and failed prefix extraction. External estimates for
the latter two must apply to this same experiment. -/
theorem fsPlan_union_bound {Msg : Type} {P Q : PresObj} {r : Recv Nat Msg P.Stmt Q.Stmt}
    (g : RbrGhost P Q r) (a : P.Stmt) (card : Nat → Nat) (hp : ∀ i, 0 < card i)
    (plan : FsPlan Msg r.N) (sched : List (Fin r.N)) (live : TranscriptPrefix Msg → Bool)
    (hl : ∀ p, live p = true ↔ g.Live a p)
    (accepted cap merkle : List Nat → Bool)
    (cover : ∀ cs, accepted cs = true →
      (fsQueries card plan sched [[]] cs).any (queryRevives live) = true ∨
        cap cs = true ∨ merkle cs = true)
    (εcap εmerkle : ExactRat) (hc : (replyMass card hp sched cap).le εcap)
    (hm : (replyMass card hp sched merkle).le εmerkle) :
    (replyMass card hp sched accepted).le
      (bcsTotalErrorBound (fsError g.badCard card hp sched) εcap εmerkle) := by
  let rev := fun cs => (fsQueries card plan sched [[]] cs).any (queryRevives live)
  have hr : (replyMass card hp sched rev).le (fsError g.badCard card hp sched) := by
    have h := oracleSqueezed_fs_bad_bound_plan g card a live hl plan sched [[]]
    rw [fsDen, ← countRevival] at h
    exact h
  refine Aurora.Prelude.ratBound_le_trans ?_
    (Aurora.Prelude.ratBound_add_le_add (Aurora.Prelude.ratBound_add_le_add hr hc) hm)
  apply sumRat_le (schedSpaceCard_pos card hp sched)
  apply replyCount_cover
  intro cs
  cases h : accepted cs with
  | false => exact Nat.zero_le _
  | true =>
    rcases cover cs h with hit | hit | hit <;> simp only [rev, hit, ↓reduceIte] <;> omega

/-! ### 3.4 Duplex and Merkle composition

The prover supplies one opening per round. The measured trace pairs each
opening with the oracle message recorded before that round's reply. The
verifier reads only the opening. The ideal receiver instead reads the
addressed leaf of the pre-challenge oracle. -/

structure BcsCommit384 where
  root : Digest384
  pre : HashLog384

structure BcsRound384 where
  logged : BcsCommit384
  root : Digest384
  leaf : Digest384
  path : List MerkleStep384
  coin : Nat

/-- The initial state includes the statement and protocol domain. -/
structure BcsVerifier384 (P Q : PresObj) where
  perm : PermState25 → PermState25
  H : Digest384 → Digest384 → Digest384
  initial : P.Stmt → WordDuplexState
  card : Nat → Nat
  decode : Digest384 → Nat
  address : Nat → List Bool
  verify : Recv Nat (Option Digest384) P.Stmt Q.Stmt

@[expose] def bcsFrame (d : Digest384) : List DuplexOp :=
  [.absorb d.w0, .absorb d.w1, .absorb d.w2, .absorb d.w3,
   .absorb d.w4, .absorb d.w5, .squeeze]

@[expose] def bcsOps (root : BcsRound384 → Digest384) (rs : List BcsRound384) :=
  rs.flatMap (fun r => bcsFrame (root r))

@[expose] def loggedRoot (r : BcsRound384) := r.logged.root

@[expose] def bcsTranscript (rs : List BcsRound384) : TranscriptPrefix BcsCommit384 :=
  rs.map (fun r => (r.logged, r.coin))

@[expose] def bcsAnswers (rs : List BcsRound384) : TranscriptPrefix (Option Digest384) :=
  rs.map (fun r => (some r.leaf, r.coin))

variable {P Q : PresObj}

@[expose] def BcsVerifier384.receiver (V : BcsVerifier384 P Q) :
    Recv Nat BcsCommit384 P.Stmt Q.Stmt where
  N := V.verify.N
  run a tr := V.verify.run a (tr.map fun (m, c) =>
    (extractPreChallengeLeaf384 V.H m.pre m.root (V.address c), c))

/-- The challenge is derived only after absorbing the complete 384-bit root.
The path position is fixed by that same challenge. -/
@[expose] def BcsVerifier384.checkRounds (V : BcsVerifier384 P Q) :
    WordDuplexState → Nat → List BcsRound384 → Bool
  | _, _, [] => true
  | s, i, r :: rs =>
    let s' := runDuplex V.perm s (bcsFrame r.root)
    decide (r.coin = V.decode (squeezePreludeDigest384 s'.permState) % V.card i) &&
    decide (r.path.map Aurora.Prelude.MerkleStep384.isRight = V.address r.coin) &&
    verifyMerklePath384 V.H r.leaf r.root r.path && V.checkRounds s' (i + 1) rs

@[expose] def BcsVerifier384.run (V : BcsVerifier384 P Q) (a : P.Stmt)
    (rs : List BcsRound384) : Option Q.Stmt :=
  if decide (rs.length = V.verify.N) && V.checkRounds (V.initial a) 0 rs then
    V.verify.run a (bcsAnswers rs)
  else none

private theorem bcsSchedule (f g : BcsRound384 → Digest384) (rs : List BcsRound384) :
    scheduleOf (bcsOps f rs) = scheduleOf (bcsOps g rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [scheduleOf, bcsOps, List.flatMap_cons, List.map_append]
    rw [show (bcsFrame (f r)).map opKind = (bcsFrame (g r)).map opKind from rfl]
    exact congrArg (_ ++ ·) ih

private theorem bcsRoots (f g : BcsRound384 → Digest384) (rs : List BcsRound384)
    (eq : absorbedWords (bcsOps f rs) = absorbedWords (bcsOps g rs)) :
    ∀ r ∈ rs, f r = g r := by
  induction rs with
  | nil => intro r h; cases h
  | cons r rs ih =>
    change absorbedWords (bcsFrame (f r) ++ bcsOps f rs) =
      absorbedWords (bcsFrame (g r) ++ bcsOps g rs) at eq
    simp only [bcsFrame, List.cons_append, List.nil_append, absorbedWords, List.cons.injEq] at eq
    obtain ⟨e₀, e₁, e₂, e₃, e₄, e₅, tail⟩ := eq
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact (digest384Eq_eq_true_iff _ _).mp (by
        simp only [digest384Eq, e₀, e₁, e₂, e₃, e₄, e₅, beq_self_eq_true, Bool.and_self])
    · exact ih tail x hm

private theorem bcsVerified (V : BcsVerifier384 P Q) (rs : List BcsRound384)
    (s : WordDuplexState) (i : Nat) (ok : V.checkRounds s i rs = true) :
    ∀ r ∈ rs, r.path.map Aurora.Prelude.MerkleStep384.isRight = V.address r.coin ∧
      verifyMerklePath384 V.H r.leaf r.root r.path = true := by
  induction rs generalizing s i with
  | nil => intro r h; cases h
  | cons r rs ih =>
    rw [BcsVerifier384.checkRounds] at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact ⟨ok.1.1.2, ok.1.2⟩
    · exact ih _ _ ok.2 x hm

/-- False acceptance in a measured replay produces a logged singleton
flip, a pair of colliding permutation calls, or a failed causal opening.
The two trace hypotheses identify the actual oracle calls and the final
full duplex state. Equality of squeezed outputs alone would not suffice. -/
theorem bcs_duplex_merkle384_end_to_end_sound
    (V : BcsVerifier384 P Q) (g : RbrGhost P Q V.receiver) (a : P.Stmt)
    (hFalse : ¬ P.Meaning a) (live : TranscriptPrefix BcsCommit384 → Bool)
    (hl : ∀ p, live p = true ↔ g.Live a p)
    (plan : FsPlan BcsCommit384 V.verify.N) (sched : List (Fin V.verify.N))
    (cs : List Nat) (rs : List BcsRound384) (b : Q.Stmt)
    (hQuery : ∀ k (hk : k < (bcsTranscript rs).length),
      ((bcsTranscript rs).take k, (bcsTranscript rs)[k]) ∈ fsQueries V.card plan sched [[]] cs)
    (hState : (runDuplex V.perm (V.initial a) (bcsOps BcsRound384.root rs)).permState =
      (runDuplex V.perm (V.initial a) (bcsOps loggedRoot rs)).permState)
    (hRun : V.run a rs = some b) (hOut : Q.Meaning b) :
    (∃ q ∈ fsQueries V.card plan sched [[]] cs,
      ValidStateRestorationEntry g a ⟨q.1, q.2.1, [q.2.2]⟩ ∧ queryRevives live q = true) ∨
    (absorbedWords (bcsOps BcsRound384.root rs) ≠ absorbedWords (bcsOps loggedRoot rs) ∧
      CapCollision V.perm (permCalls V.perm (V.initial a) (bcsOps BcsRound384.root rs))
        (permCalls V.perm (V.initial a) (bcsOps loggedRoot rs))) ∨
    (∃ r ∈ rs, extractPreChallengeLeaf384 V.H r.logged.pre r.logged.root (V.address r.coin) ≠
        some r.leaf ∧
      (Digest384Collision V.H ∨ extractPrefixOpening Aurora.Prelude.MerkleStep384.mk
        V.H r.logged.pre r.logged.root (V.address r.coin) = none)) := by
  by_cases words : absorbedWords (bcsOps BcsRound384.root rs) =
      absorbedWords (bcsOps loggedRoot rs)
  case neg =>
    rcases duplex_distinct_absorbed_words_distinct_state_or_collision V.perm (V.initial a)
      _ _ (bcsSchedule _ _ rs) words with diff | collision
    · exact absurd hState diff
    · exact Or.inr (Or.inl ⟨words, collision⟩)
  have roots := bcsRoots _ _ rs words
  unfold BcsVerifier384.run at hRun
  split at hRun
  case isFalse => cases hRun
  rename_i checks
  rw [Bool.and_eq_true, decide_eq_true_eq] at checks
  have paths := bcsVerified V rs _ _ checks.2
  by_cases allEq : ∀ r ∈ rs, extractPreChallengeLeaf384 V.H r.logged.pre r.logged.root
      (V.address r.coin) = some r.leaf
  case neg =>
    right; right
    obtain ⟨r, hr⟩ := Classical.not_forall.mp allEq
    obtain ⟨hin, ne⟩ := Classical.not_imp.mp hr
    have hv := (paths r hin).2
    have er : r.root = r.logged.root := roots r hin
    rw [er] at hv
    have he := causalLog_merkle384_extract_or_collision V.H r.logged.pre
      r.logged.pre.length _ _ _ hv
    rw [List.take_length, (paths r hin).1] at he
    exact ⟨r, hin, ne, he.resolve_left ne⟩
  left
  have run : V.receiver.run a (bcsTranscript rs) = some b := by
    unfold BcsVerifier384.receiver bcsTranscript
    dsimp only
    rw [List.map_map]
    unfold bcsAnswers at hRun
    refine Eq.trans (congrArg (V.verify.run a) (List.map_congr_left ?_)) hRun
    intro r hr
    exact Prod.ext (allEq r hr) rfl
  have len : (bcsTranscript rs).length = V.receiver.N :=
    (List.length_map ..).trans checks.1
  obtain ⟨k, hk, dead, alive⟩ :=
    rbr_state_restoration_first_flip g a hFalse live hl _ b len run hOut
  rw [List.take_succ_eq_append_getElem hk] at alive
  refine ⟨_, hQuery k hk, ⟨?_, dead, ⟨by simp, trivial⟩, ?_⟩, ?_⟩
  · rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk), ← len]
    exact hk
  · intro c hc
    rw [List.mem_singleton.mp hc]
    exact fun h => h alive
  · rw [queryRevives, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
    exact ⟨fun h => dead ((hl _).mp h), (hl _).mpr alive⟩

/-- An accepted run is charged only for different absorbed words reaching
the same state, or an opened leaf differing from the causal extraction. -/
@[expose] def bcsAlias (rs : List BcsRound384) : Bool :=
  decide (absorbedWords (bcsOps BcsRound384.root rs) ≠ absorbedWords (bcsOps loggedRoot rs))

@[expose] def bcsMiss (V : BcsVerifier384 P Q) (rs : List BcsRound384) : Bool :=
  rs.any fun r => decide (extractPreChallengeLeaf384 V.H r.logged.pre r.logged.root
    (V.address r.coin) ≠ some r.leaf)

/-- Exact finite measured-log envelope. The input experiment supplies a
trace for each reply tuple. Only successful runs need a replay certificate.
Quantum transfer and the estimates on capacity and Merkle events remain
external obligations (CDHZ §6.3 and Thms. 8.3–8.4). -/
theorem bcs_duplex_merkle384_error_bound
    (V : BcsVerifier384 P Q) (g : RbrGhost P Q V.receiver) (a : P.Stmt)
    (hFalse : ¬ P.Meaning a) (live : TranscriptPrefix BcsCommit384 → Bool)
    (hl : ∀ p, live p = true ↔ g.Live a p) (hp : ∀ i, 0 < V.card i)
    (plan : FsPlan BcsCommit384 V.verify.N) (sched : List (Fin V.verify.N))
    (trace : List Nat → List BcsRound384) (accepted : List Nat → Bool)
    (hAccepted : ∀ cs, accepted cs = true →
      ∃ b, V.run a (trace cs) = some b ∧ Q.Meaning b)
    (hQuery : ∀ cs, accepted cs = true → ∀ k (hk : k < (bcsTranscript (trace cs)).length),
      ((bcsTranscript (trace cs)).take k, (bcsTranscript (trace cs))[k]) ∈
        fsQueries V.card plan sched [[]] cs)
    (hState : ∀ cs, accepted cs = true →
      (runDuplex V.perm (V.initial a) (bcsOps BcsRound384.root (trace cs))).permState =
      (runDuplex V.perm (V.initial a) (bcsOps loggedRoot (trace cs))).permState)
    (εcap εmerkle : ExactRat)
    (hc : (replyMass V.card hp sched (fun cs => accepted cs && bcsAlias (trace cs))).le εcap)
    (hm : (replyMass V.card hp sched (fun cs => accepted cs && bcsMiss V (trace cs))).le εmerkle) :
    (replyMass V.card hp sched accepted).le
      (bcsTotalErrorBound (fsError g.badCard V.card hp sched) εcap εmerkle) := by
  refine fsPlan_union_bound g a V.card hp plan sched live hl accepted _ _ ?_ εcap εmerkle hc hm
  intro cs ok
  obtain ⟨b, run, out⟩ := hAccepted cs ok
  rcases bcs_duplex_merkle384_end_to_end_sound V g a hFalse live hl plan sched cs
      (trace cs) b (hQuery cs ok) (hState cs ok) run out with
    ⟨q, hq, _, hit⟩ | ⟨aliasing, _⟩ | ⟨r, hr, miss, _⟩
  · exact Or.inl (List.any_eq_true.mpr ⟨q, hq, hit⟩)
  · exact Or.inr (Or.inl (Bool.and_eq_true_iff.mpr ⟨ok, decide_eq_true aliasing⟩))
  · exact Or.inr (Or.inr (Bool.and_eq_true_iff.mpr
      ⟨ok, List.any_eq_true.mpr ⟨r, hr, decide_eq_true miss⟩⟩))

/-- Arithmetic specialization of the existing salted-Merkle estimate at
Q = 2^64. It describes only the Merkle term of the budget. -/
theorem bcs384_merkle_budget_q64 :
    (Aurora.Proof.Soundcalc.cdhz25MerkleErr 384 64).le
      (ExactRat.one.divPow2 179) := by decide

/-! ## 4. Typed External Verified Mount Interfaces (`ExternalMountSpec`) -/

/-- `CompPoly` zero-Mathlib `NTTFast.Packed` forward/inverse orthogonality contract. -/
structure CompPolyNttContract (R : Type) (n : Nat) where
  ring            : CommRingModel R
  ntt             : (Fin n → R) → (Fin n → R)
  intt            : (Fin n → R) → (Fin n → R)
  nttPacked       : (Fin n → R) → (Fin n → R)
  ntt_intt_left   : ∀ v : Fin n → R, intt (ntt v) = v
  ntt_intt_right  : ∀ v : Fin n → R, ntt (intt v) = v
  nttPacked_exact : ∀ v : Fin n → R, nttPacked v = ntt v

/-- Concrete $\mathbb{F}_3$ (`Fin 3`) ring model for a non-trivial radix-2 NTT witness (`ω = 2`). -/
@[expose] def f3RingModel : CommRingModel (Fin 3) where
  zero          := ⟨0, by decide⟩
  one           := ⟨1, by decide⟩
  add a b       := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
  mul a b       := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
  neg a         := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
  add_assoc     := by decide
  add_comm      := by decide
  zero_add      := by decide
  add_zero      := by decide
  add_left_neg  := by decide
  mul_assoc     := by decide
  mul_comm      := by decide
  one_mul       := by decide
  mul_one       := by decide
  zero_mul      := by decide
  mul_zero      := by decide
  left_distrib  := by decide
  right_distrib := by decide

/-- Non-trivial size-2 NTT over $\mathbb{F}_3$ with primitive 2nd root `ω = 2` (`2^{-1} = 2`):
`ntt (a, b) = (a + b, a + 2b)` and `intt (x, y) = (2(x + y), 2(x + 2y))`. -/
@[expose] def f3Ntt2 : (Fin 2 → Fin 3) → (Fin 2 → Fin 3) := fun v i =>
  let a := v ⟨0, by decide⟩
  let b := v ⟨1, by decide⟩
  if i.val = 0 then f3RingModel.add a b
  else f3RingModel.add a (f3RingModel.mul ⟨2, by decide⟩ b)

@[expose] def f3Intt2 : (Fin 2 → Fin 3) → (Fin 2 → Fin 3) := fun v i =>
  let x := v ⟨0, by decide⟩
  let y := v ⟨1, by decide⟩
  if i.val = 0 then f3RingModel.mul ⟨2, by decide⟩ (f3RingModel.add x y)
  else f3RingModel.mul ⟨2, by decide⟩ (f3RingModel.add x (f3RingModel.mul ⟨2, by decide⟩ y))

/-- Closed inhabited `CompPolyNttContract` witness over $\mathbb{F}_3$ (`n = 2`, `0` Mathlib). -/
@[expose] def f3Ntt2Contract : CompPolyNttContract (Fin 3) 2 where
  ring            := f3RingModel
  ntt             := f3Ntt2
  intt            := f3Intt2
  nttPacked       := f3Ntt2
  ntt_intt_left   := fun v => by
    funext i
    unfold f3Intt2 f3Ntt2 f3RingModel
    dsimp only
    generalize hv0 : v ⟨0, by decide⟩ = x0
    generalize hv1 : v ⟨1, by decide⟩ = x1
    rcases x0 with ⟨a, ha⟩
    rcases x1 with ⟨b, hb⟩
    rcases i with ⟨k, hk⟩
    match k with
    | 0 =>
      rw [show v ⟨0, by decide⟩ = ⟨a, ha⟩ from hv0]
      apply Fin.ext
      match a, b with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => simp
    | 1 =>
      rw [show v ⟨1, by decide⟩ = ⟨b, hb⟩ from hv1]
      apply Fin.ext
      match a, b with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => simp
  ntt_intt_right  := fun v => by
    funext i
    unfold f3Ntt2 f3Intt2 f3RingModel
    dsimp only
    generalize hv0 : v ⟨0, by decide⟩ = x0
    generalize hv1 : v ⟨1, by decide⟩ = x1
    rcases x0 with ⟨a, ha⟩
    rcases x1 with ⟨b, hb⟩
    rcases i with ⟨k, hk⟩
    match k with
    | 0 =>
      rw [show v ⟨0, by decide⟩ = ⟨a, ha⟩ from hv0]
      apply Fin.ext
      match a, b with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => simp
    | 1 =>
      rw [show v ⟨1, by decide⟩ = ⟨b, hb⟩ from hv1]
      apply Fin.ext
      match a, b with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => simp
  nttPacked_exact := fun _ => rfl

/-- Proximity-gap regime classification for `ArkLib` mounts. -/
inductive ProximityRegime where
  | affineCombinerCWYZ26
  | johnsonLinearDKT26
  | binaryAdditiveBeyondJohnsonProhibitedDKTZ26
  deriving DecidableEq, Repr, Inhabited

/-- Typed `ArkLib` proximity-gap contract encoding `[CWYZ26]` `AffineCombiner`, `[DKT26]` linear-`n`
`JohnsonLinear` bounds, and the `[DKTZ26]` binary-additive beyond-Johnson prohibition. -/
structure ArkLibProximityContract where
  regime          : ProximityRegime
  isBinaryField   : Bool
  fieldSize       : Nat
  blockLen        : Nat
  msgLen          : Nat
  proxNum         : Nat
  proxDen         : Nat
  proxDenPos      : 0 < proxDen
  errorNum        : Nat
  errorDen        : Nat
  errorDenPos     : 0 < errorDen
  deriving DecidableEq, Repr

/-- `[DKTZ26]` Johnson-bound check: `(1 - δ)^2 ≥ ρ = msgLen / blockLen`, i.e.,
`(proxDen - proxNum)^2 * blockLen ≥ proxDen^2 * msgLen` and `proxNum ≤ proxDen`. -/
@[expose] def withinJohnsonBound (c : ArkLibProximityContract) : Bool :=
  decide (c.proxNum ≤ c.proxDen) &&
  decide ((c.proxDen - c.proxNum) * (c.proxDen - c.proxNum) * c.blockLen ≥
          c.proxDen * c.proxDen * c.msgLen)

/-- Static TCB admission gate for `ArkLibProximityContract`: rejects any contract invoking
`.binaryAdditiveBeyondJohnsonProhibitedDKTZ26` or claiming a binary-additive proximity radius
beyond the Johnson bound. -/
@[expose] def admitProximityContract (c : ArkLibProximityContract) : Bool :=
  match c.regime with
  | .binaryAdditiveBeyondJohnsonProhibitedDKTZ26 => false
  | .affineCombinerCWYZ26 =>
    (!c.isBinaryField || withinJohnsonBound c) && decide (0 < c.blockLen ∧ c.msgLen ≤ c.blockLen)
  | .johnsonLinearDKT26 =>
    withinJohnsonBound c && decide (0 < c.blockLen ∧ c.msgLen ≤ c.blockLen)

/-- **`[DKTZ26]` Beyond-Johnson Prohibition (`arkLib_binaryAdditive_beyondJohnson_rejected`):**
Any contract in `.binaryAdditiveBeyondJohnsonProhibitedDKTZ26`, or any binary-field contract whose
proximity radius violates `withinJohnsonBound`, is statically rejected by `admitProximityContract`. -/
theorem arkLib_binaryAdditive_beyondJohnson_rejected (c : ArkLibProximityContract)
    (hBad : c.regime = .binaryAdditiveBeyondJohnsonProhibitedDKTZ26 ∨
            (c.isBinaryField = true ∧ withinJohnsonBound c = false)) :
    admitProximityContract c = false := by
  rcases hBad with hReg | ⟨hBin, hOut⟩
  · simp [admitProximityContract, hReg]
  · unfold admitProximityContract
    cases c.regime <;> simp [hBin, hOut]

/-- Concrete admitted `[DKT26]` linear-`n` Johnson-bound contract (`ρ = 1/4`, `δ = 1/2`,
`(1 - 1/2)^2 = 1/4 ≥ ρ`). -/
@[expose] def dkt26RateQuarterContract : ArkLibProximityContract where
  regime        := .johnsonLinearDKT26
  isBinaryField := true
  fieldSize     := 18446744073709551616
  blockLen      := 1024
  msgLen        := 256
  proxNum       := 1
  proxDen       := 2
  proxDenPos    := by decide
  errorNum      := 1024
  errorDen      := 18446744073709551616
  errorDenPos   := by decide

/-- Verification provenance status of a native cryptographic crate/object mount. -/
inductive VerifyCrateStatus where
  | verifiedHax
  | verifiedHacl
  | verifiedHolLight
  | verifiedJasminSct
  | preVerificationUnverified
  deriving DecidableEq, Repr, Inhabited

/-- Static TCB admissibility predicate: `.preVerificationUnverified` is unconditionally rejected. -/
@[expose] def isTcbAdmissible : VerifyCrateStatus → Bool
  | .verifiedHax               => true
  | .verifiedHacl              => true
  | .verifiedHolLight          => true
  | .verifiedJasminSct         => true
  | .preVerificationUnverified => false

/-- Typed native object-code FFI mount contract (HOL-Light `.o` / Jasmin Spectre-`sct` AVX2). -/
structure NativeObjectFfiContract where
  crateName         : String
  targetArch        : String
  objectSymbols     : List String
  status            : VerifyCrateStatus
  specDigest        : Hash256
  spectreSctChecked : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Static TCB admission check for native object FFI mounts: requires verified provenance,
mandatory Spectre-`sct` verification (`c.spectreSctChecked = true`), and at least one exported
object symbol (`0 < c.objectSymbols.length`). -/
@[expose] def admitNativeObjectFfi (c : NativeObjectFfiContract) : Bool :=
  isTcbAdmissible c.status && c.spectreSctChecked && decide (0 < c.objectSymbols.length)

/-- `s2n-bignum` HOL-Light verified `.o` native mount contract. -/
@[expose] def s2nBignumContract : NativeObjectFfiContract where
  crateName         := "s2n-bignum"
  targetArch        := "x86_64-linux-elf"
  objectSymbols     := ["bignum_montmul_p256", "bignum_add_p384", "curve25519_x25519_byte"]
  status            := .verifiedHolLight
  specDigest        := ⟨0x524e4249474e554d, 0x0000000000000001, 0, 0⟩
  spectreSctChecked := true

/-- `formosa-libjade` Jasmin Spectre-`sct` verified AVX2 ML-KEM / ML-DSA / Keccak4x mount contract. -/
@[expose] def formosaLibjadeAvx2Contract : NativeObjectFfiContract where
  crateName         := "formosa-libjade"
  targetArch        := "x86_64-avx2"
  objectSymbols     := ["jade_kem_mlkem_mlkem768_amd64_avx2",
                        "jade_sign_mldsa_mldsa65_amd64_avx2",
                        "jade_xof_shake256_amd64_avx2_4x"]
  status            := .verifiedJasminSct
  specDigest        := ⟨0x4c49424a41444532, 0x0000000000000002, 0, 0⟩
  spectreSctChecked := true

/-- Pre-verification crates statically barred from TCB admission. -/
@[expose] def libcruxSha3Contract : NativeObjectFfiContract where
  crateName         := "libcrux-sha3"
  targetArch        := "x86_64-avx2"
  objectSymbols     := ["libcrux_sha3_shake256_x4"]
  status            := .preVerificationUnverified
  specDigest        := ⟨0, 0, 0, 0⟩
  spectreSctChecked := false

@[expose] def libcruxAesContract : NativeObjectFfiContract where
  crateName         := "libcrux-aes"
  targetArch        := "x86_64-aesni"
  objectSymbols     := ["libcrux_aes_gcm_encrypt"]
  status            := .preVerificationUnverified
  specDigest        := ⟨0, 0, 0, 0⟩
  spectreSctChecked := false

@[expose] def libcruxP384Contract : NativeObjectFfiContract where
  crateName         := "libcrux-p384"
  targetArch        := "x86_64"
  objectSymbols     := ["libcrux_p384_ecdh"]
  status            := .preVerificationUnverified
  specDigest        := ⟨0, 0, 0, 0⟩
  spectreSctChecked := false

/-- Negative contract: HOL-Light functionally verified assembly whose Spectre-`sct` check is
`false` (`spectreSctChecked := false`), witnessing that TCB admission enforces speculative
constant-time checking in addition to functional verification. -/
@[expose] def unmitigatedAsmContract : NativeObjectFfiContract where
  crateName         := "unmitigated-asm"
  targetArch        := "x86_64-linux-elf"
  objectSymbols     := ["unmitigated_montmul_p256"]
  status            := .verifiedHolLight
  specDigest        := ⟨0x554e4d4954494741, 0x0000000000000003, 0, 0⟩
  spectreSctChecked := false

/-- **TCB Pre-Verification Rejection (`preVerification_rejected_from_tcb`):**
No `.preVerificationUnverified` crate may be admitted into the trusted computing base. -/
theorem preVerification_rejected_from_tcb (c : NativeObjectFfiContract)
    (hUnver : c.status = .preVerificationUnverified) :
    admitNativeObjectFfi c = false := by
  simp [admitNativeObjectFfi, isTcbAdmissible, hUnver]

/-- **TCB Spectre-`sct` General Rejection (`spectreSctFalse_rejected_from_tcb`):**
No native object FFI contract with `spectreSctChecked = false` may be admitted into the TCB. -/
theorem spectreSctFalse_rejected_from_tcb (c : NativeObjectFfiContract)
    (hUnchecked : c.spectreSctChecked = false) :
    admitNativeObjectFfi c = false := by
  simp [admitNativeObjectFfi, hUnchecked]

/-- **Concrete Unchecked Spectre-`sct` Rejection Witness (`uncheckedSpectreSct_rejected_from_tcb`):**
Even when `status = .verifiedHolLight` and `objectSymbols` is non-empty, omitting Spectre-`sct`
verification (`spectreSctChecked = false`) causes `admitNativeObjectFfi` to reject the contract. -/
theorem uncheckedSpectreSct_rejected_from_tcb :
    admitNativeObjectFfi unmitigatedAsmContract = false := by
  decide

/-- Unified external verified mount specification bundling `CompPoly`, `ArkLib`, and native FFI mounts. -/
structure ExternalMountSpec (R : Type) (n : Nat) where
  nttMount       : CompPolyNttContract R n
  proximityMount : ArkLibProximityContract
  nativeMounts   : List NativeObjectFfiContract
  proximityOk    : admitProximityContract proximityMount = true
  nativeMountsOk : nativeMounts.all admitNativeObjectFfi = true

/-- Closed inhabited witness of `ExternalMountSpec` admitting `f3Ntt2Contract`, `dkt26RateQuarterContract`,
`s2nBignumContract`, and `formosaLibjadeAvx2Contract`, while rejecting `libcrux-sha3`, `libcrux-aes`,
and `libcrux-p384`. -/
@[expose] def stdExternalMountSpec : ExternalMountSpec (Fin 3) 2 where
  nttMount       := f3Ntt2Contract
  proximityMount := dkt26RateQuarterContract
  nativeMounts   := [s2nBignumContract, formosaLibjadeAvx2Contract]
  proximityOk    := by decide
  nativeMountsOk := by decide

theorem externalMountSpec_tcb_policy_witness :
    admitProximityContract dkt26RateQuarterContract = true ∧
    admitNativeObjectFfi s2nBignumContract = true ∧
    admitNativeObjectFfi formosaLibjadeAvx2Contract = true ∧
    admitNativeObjectFfi libcruxSha3Contract = false ∧
    admitNativeObjectFfi libcruxAesContract = false ∧
    admitNativeObjectFfi libcruxP384Contract = false := by
  decide

/-! ## 5. Grover Grinding Half-Credit & `[CDHZ25]` Salted-Merkle Digest-Width Gate -/

/-- Post-quantum QROM security parameter tuple for proof-of-work grinding and salted-Merkle
word-duplex commitments. -/
structure QromSecurityParams where
  baseQromBits   : Nat
  powBits        : Nat
  digestBits     : Nat
  log2Q          : Nat
  targetQromBits : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Grover square-root QROM credit from `powBits` proof-of-work grinding (`powBits / 2` bits,
strictly less than classical `powBits` for any `powBits > 0`). -/
@[expose] def qromGrindingCredit (powBits : Nat) : Nat :=
  powBits / 2

/-- Effective QROM security bits adding Grover half-credit to `baseQromBits`. -/
@[expose] def qromEffectiveBits (p : QromSecurityParams) : Nat :=
  p.baseQromBits + qromGrindingCredit p.powBits

/-- `[CDHZ25]` minimum salted-Merkle digest width required for `targetQromBits` post-quantum
state-restoration security under `Q = 2 ^ log2Q` quantum random-oracle queries:
`targetQromBits + 3 * log2Q + 13`. -/
@[expose] def cdhz25RequiredDigestBits (targetQromBits log2Q : Nat) : Nat :=
  targetQromBits + 3 * log2Q + 13

/-- Maximum `[CDHZ25]` QROM state-restoration security bits achievable by a `digestBits`-wide
salted-Merkle hash under `Q = 2 ^ log2Q` quantum queries. -/
@[expose] def cdhz25AchievedQromBits (digestBits log2Q : Nat) : Nat :=
  digestBits - (3 * log2Q + 13)

/-- Static admission gate enforcing the `[CDHZ25]` salted-Merkle digest-width bound. -/
@[expose] def admitCdhz25DigestWidth (p : QromSecurityParams) : Bool :=
  decide (cdhz25RequiredDigestBits p.targetQromBits p.log2Q ≤ p.digestBits)

/-- **Grover Grinding Half-Credit (`qrom_grover_grinding_half_credit`):**
Under `Q` quantum random-oracle queries, proof-of-work grinding of `p.powBits` bits contributes
at most `p.powBits / 2` bits of security (`2 * credit ≤ powBits`, strictly less than full
`powBits` whenever `0 < p.powBits`). -/
theorem qrom_grover_grinding_half_credit (p : QromSecurityParams) :
    2 * qromGrindingCredit p.powBits ≤ p.powBits ∧
    qromEffectiveBits p = p.baseQromBits + p.powBits / 2 ∧
    (0 < p.powBits → qromGrindingCredit p.powBits < p.powBits) := by
  unfold qromGrindingCredit qromEffectiveBits
  refine ⟨by omega, rfl, fun hPos => by omega⟩

/-- **`[CDHZ25]` Salted-Merkle Digest-Width Gate Equivalence (`cdhz25_digest_width_gate_iff`):**
A parameter set passes `admitCdhz25DigestWidth` iff `p.digestBits ≥ p.targetQromBits + 3 * p.log2Q + 13`,
which is equivalent to `cdhz25AchievedQromBits p.digestBits p.log2Q ≥ p.targetQromBits`. -/
theorem cdhz25_digest_width_gate_iff (p : QromSecurityParams) :
    (admitCdhz25DigestWidth p = true ↔ p.digestBits ≥ p.targetQromBits + 3 * p.log2Q + 13) ∧
    (admitCdhz25DigestWidth p = true ↔
      p.targetQromBits ≤ cdhz25AchievedQromBits p.digestBits p.log2Q ∧
      3 * p.log2Q + 13 ≤ p.digestBits) := by
  constructor
  · unfold admitCdhz25DigestWidth cdhz25RequiredDigestBits
    rw [decide_eq_true_eq]
  · unfold admitCdhz25DigestWidth cdhz25RequiredDigestBits cdhz25AchievedQromBits
    rw [decide_eq_true_eq]
    constructor <;> intro h <;> omega

/-- Bit width of `DuplexDigest384` (`6 × UInt64 = 384` bits). -/
@[expose] def duplexDigest384Bits : Nat := 6 * 64

/-- Concrete `Q = 2^64` parameter sets comparing `256`-bit vs `384`-bit (`6 × UInt64`) digests
at `targetQromBits = 128` with `20`-bit PoW grinding (`10`-bit Grover credit). -/
@[expose] def qromParams256AtQ64 : QromSecurityParams where
  baseQromBits   := 118
  powBits        := 20
  digestBits     := 256
  log2Q          := 64
  targetQromBits := 128

@[expose] def qromParams384AtQ64 : QromSecurityParams where
  baseQromBits   := 118
  powBits        := 20
  digestBits     := duplexDigest384Bits
  log2Q          := 64
  targetQromBits := 128

/-- **`[CDHZ25]` Concrete `Q = 2^64` Digest Separation (`cdhz25_256bit_caps_51_and_384bit_clears_128`):**
At `Q = 2^64` (`log2Q = 64`), `256`-bit digests cap QROM security at `51 ≤ 51` bits (failing the
128-bit gate), whereas `384`-bit (`6 × UInt64`) word-duplex digests achieve `179 ≥ 128` bits and
clear the gate (with `20`-bit PoW grinding contributing exactly `10` Grover half-credit bits). -/
theorem cdhz25_256bit_caps_51_and_384bit_clears_128 :
    cdhz25AchievedQromBits qromParams256AtQ64.digestBits qromParams256AtQ64.log2Q ≤ 51 ∧
    admitCdhz25DigestWidth qromParams256AtQ64 = false ∧
    128 ≤ cdhz25AchievedQromBits qromParams384AtQ64.digestBits qromParams384AtQ64.log2Q ∧
    admitCdhz25DigestWidth qromParams384AtQ64 = true ∧
    qromGrindingCredit qromParams384AtQ64.powBits = 10 ∧
    qromEffectiveBits qromParams384AtQ64 = 128 := by
  decide

end Aurora.Proof.QromDuplex

end
