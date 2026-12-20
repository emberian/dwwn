module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic
public import Aurora.Prelude.BoundedXor

set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.match.sparseCases false

public section

namespace Aurora.Proof.QromDuplex

open Aurora.Prelude (boundedXor64 boundedXor64_comm boundedXor64_zero boundedXor64_cancel)

/-! ## 1. Bridge 1 — 64-Bit Word-Duplex Schedule Injectivity & Domain Separation -/

/-- 25-word permutation state (`17` rate words = `1088` bits, `8` capacity words = `512` bits). -/
structure PermState25 where
  rate : Fin 17 → UInt64
  cap  : Fin 8 → UInt64

/-- Decide vector equality pointwise, including the eight capacity lanes
compared when following two permutation logs. -/
@[expose] def lanesEq {n : Nat} : DecidableEq (Fin n → UInt64) :=
  fun a b => decidable_of_iff (∀ i, a i = b i) ⟨funext, fun h => congrFun h⟩

local instance : DecidableEq (Fin 8 → UInt64) := lanesEq
local instance : DecidableEq (Fin 17 → UInt64) := lanesEq

instance instDecidableEqPermState25 : DecidableEq PermState25 :=
  fun a b => decidable_of_iff (a.rate = b.rate ∧ a.cap = b.cap)
    ⟨fun h => by cases a; cases b; rw [PermState25.mk.injEq]; exact h,
     fun h => ⟨congrArg PermState25.rate h, congrArg PermState25.cap h⟩⟩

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
  fun j => if j = idx then boundedXor64 (rate j) word else rate j

/-- Extract the first `6` rate words (`384` bits) as a squeezed digest. -/
@[expose] def squeezeDigest384 (s : PermState25) : DuplexDigest384 :=
  fun i => s.rate ⟨i.val, Nat.lt_trans i.isLt (by decide : 6 < 17)⟩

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
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 :=
    (by decide : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) i
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem toDigest384_ofDigest384 (d : Aurora.Prelude.Digest384) :
    toDigest384 (ofDigest384 d) = d := rfl

@[expose] def squeezePreludeDigest384 (s : PermState25) : Aurora.Prelude.Digest384 :=
  toDigest384 (squeezeDigest384 s)

/-- Toggle the low capacity lane on every align and squeeze. Raw full
absorbs leave the capacity unchanged. -/
@[expose] def frameCapLanes (cap : Fin 8 → UInt64) (tag : UInt64) : Fin 8 → UInt64 :=
  fun i => if i.val = 0 then boundedXor64 (cap i) tag else cap i

@[expose] def frameCapacity (st : WordDuplexState) (tag : UInt64) : WordDuplexState :=
  { st with permState := { st.permState with cap := frameCapLanes st.permState.cap tag } }

theorem frameCapLanes_involutive (cap : Fin 8 → UInt64) (tag : UInt64) : frameCapLanes (frameCapLanes cap tag) tag = cap := by
  funext i
  unfold frameCapLanes
  split
  · exact boundedXor64_cancel _ _
  · rfl

private theorem frameCapLanes_ne {a b : Fin 8 → UInt64} (h : a ≠ b) (tag : UInt64) : frameCapLanes a tag ≠ frameCapLanes b tag :=
  fun e => h ((frameCapLanes_involutive a tag).symm.trans
    ((congrArg (fun c => frameCapLanes c tag) e).trans (frameCapLanes_involutive b tag)))

/-- Low-level rate operation on an already framed state. Protocols call
`framedStepDuplex` so the delimiter is applied exactly once. -/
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

/-- Frame the input to both the evaluator and the permutation-call log. -/
@[expose] def framedStepDuplex (perm : PermState25 → PermState25) (st : WordDuplexState)
    (op : DuplexOp) : WordDuplexState × Option PermState25 × Option DuplexDigest384 :=
  let input := match op with
    | .absorb _ => st
    | .align => frameCapacity st alignPadTag
    | .squeeze => frameCapacity st squeezePadTag
  stepDuplex perm input op

private theorem word_left_cancel {a b c : UInt64}
    (h : boundedXor64 a b = boundedXor64 a c) : b = c := by
  rw [boundedXor64_comm a b, boundedXor64_comm a c] at h
  exact (boundedXor64_cancel b a).symm.trans
    ((congrArg (fun x => boundedXor64 x a) h).trans (boundedXor64_cancel c a))

/-- A full absorb and a squeeze at the same cursor cannot issue the same
permutation input, even if their rate words are identical. -/
theorem full_absorb_ne_squeeze_call (perm : PermState25 → PermState25)
    (st : WordDuplexState) (last : st.cursor.val = 16) (w : UInt64) :
    (framedStepDuplex perm st (.absorb w)).2.1 ≠ (framedStepDuplex perm st .squeeze).2.1 := by
  intro h
  have hn : ¬ st.cursor.val + 1 < 17 := by rw [last]; decide
  simp only [framedStepDuplex, stepDuplex, hn, ↓reduceDIte, Option.some.injEq] at h
  have he : st.permState.cap 0 = boundedXor64 (st.permState.cap 0) squeezePadTag :=
    congrArg (fun s : PermState25 => s.cap 0) h
  have zero : (0 : UInt64) = squeezePadTag :=
    word_left_cancel ((boundedXor64_zero _).trans he)
  exact absurd zero (by decide)

/-- Execute a list of `DuplexOp`s returning the final `WordDuplexState`. -/
@[expose] def runDuplex (perm : PermState25 → PermState25) :
    WordDuplexState → List DuplexOp → WordDuplexState
  | st, [] => st
  | st, op :: rest =>
    let (st', _, _) := framedStepDuplex perm st op
    runDuplex perm st' rest

/-- This is the same fold used by the executable step refinement. -/
theorem runDuplex_eq_foldl (perm : PermState25 → PermState25) (st : WordDuplexState)
    (ops : List DuplexOp) :
    runDuplex perm st ops = ops.foldl (fun s op => (framedStepDuplex perm s op).1) st := by
  induction ops generalizing st with
  | nil => rfl
  | cons op ops ih =>
    rw [runDuplex, List.foldl_cons]
    exact ih _

/-- Record the exact sequence of 25-word inputs fed into `perm` along `ops`. -/
@[expose] def permCalls (perm : PermState25 → PermState25) :
    WordDuplexState → List DuplexOp → List PermState25
  | _, [] => []
  | st, op :: rest =>
    let (st', mCall, _) := framedStepDuplex perm st op
    match mCall with
    | none => permCalls perm st' rest
    | some sIn => sIn :: permCalls perm st' rest

/-- Interior capacity/sponge collision pair between two permutation query logs:
distinct 25-word inputs `s₁ ≠ s₂` whose permutation outputs share the identical 512-bit capacity. -/
@[expose] def CapCollision (perm : PermState25 → PermState25)
    (log₁ log₂ : List PermState25) : Prop :=
  ∃ s₁ ∈ log₁, ∃ s₂ ∈ log₂, s₁ ≠ s₂ ∧ (perm s₁).cap = (perm s₂).cap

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
        unfold runDuplex permCalls framedStepDuplex stepDuplex
        dsimp only [frameCapacity]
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
        unfold runDuplex permCalls framedStepDuplex stepDuplex
        dsimp only [frameCapacity]
        rw [← hCurEq]
        let s₁ : PermState25 := { rate := xorRateLane st₁.permState.rate st₁.cursor alignPadTag, cap := frameCapLanes st₁.permState.cap alignPadTag }
        let s₂ : PermState25 := { rate := xorRateLane st₂.permState.rate st₁.cursor alignPadTag, cap := frameCapLanes st₂.permState.cap alignPadTag }
        have hsNe : s₁ ≠ s₂ := fun h => frameCapLanes_ne hCapNe alignPadTag (congrArg PermState25.cap h)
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
        unfold runDuplex permCalls framedStepDuplex stepDuplex
        dsimp only [frameCapacity]
        rw [← hCurEq]
        let s₁ : PermState25 := { rate := xorRateLane st₁.permState.rate st₁.cursor squeezePadTag, cap := frameCapLanes st₁.permState.cap squeezePadTag }
        let s₂ : PermState25 := { rate := xorRateLane st₂.permState.rate st₁.cursor squeezePadTag, cap := frameCapLanes st₂.permState.cap squeezePadTag }
        have hsNe : s₁ ≠ s₂ := fun h => frameCapLanes_ne hCapNe squeezePadTag (congrArg PermState25.cap h)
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
        unfold runDuplex permCalls framedStepDuplex stepDuplex
        dsimp only [frameCapacity]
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
        unfold runDuplex permCalls framedStepDuplex stepDuplex
        dsimp only [frameCapacity]
        rw [← hCurEq]
        have hRatePres : xorRateLane st₁.permState.rate st₁.cursor alignPadTag c ≠
            xorRateLane st₂.permState.rate st₁.cursor alignPadTag c := by
          unfold xorRateLane
          simp only [hcNeCur, ↓reduceIte]
          exact hRateNe
        let s₁ : PermState25 := { rate := xorRateLane st₁.permState.rate st₁.cursor alignPadTag, cap := frameCapLanes st₁.permState.cap alignPadTag }
        let s₂ : PermState25 := { rate := xorRateLane st₂.permState.rate st₁.cursor alignPadTag, cap := frameCapLanes st₂.permState.cap alignPadTag }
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
        unfold runDuplex permCalls framedStepDuplex stepDuplex
        dsimp only [frameCapacity]
        rw [← hCurEq]
        have hRatePres : xorRateLane st₁.permState.rate st₁.cursor squeezePadTag c ≠
            xorRateLane st₂.permState.rate st₁.cursor squeezePadTag c := by
          unfold xorRateLane
          simp only [hcNeCur, ↓reduceIte]
          exact hRateNe
        let s₁ : PermState25 := { rate := xorRateLane st₁.permState.rate st₁.cursor squeezePadTag, cap := frameCapLanes st₁.permState.cap squeezePadTag }
        let s₂ : PermState25 := { rate := xorRateLane st₂.permState.rate st₁.cursor squeezePadTag, cap := frameCapLanes st₂.permState.cap squeezePadTag }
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
          cases hStep : framedStepDuplex perm st (.absorb w₁) with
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
        · unfold runDuplex permCalls framedStepDuplex stepDuplex
          have hLaneNe : xorRateLane st.permState.rate st.cursor w₁ st.cursor ≠
              xorRateLane st.permState.rate st.cursor w₂ st.cursor := by
            unfold xorRateLane
            simp only [↓reduceIte]
            intro hEq
            exact hwEq (word_left_cancel hEq)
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
        unfold runDuplex permCalls framedStepDuplex stepDuplex
        let sIn : PermState25 := { rate := xorRateLane st.permState.rate st.cursor alignPadTag, cap := frameCapLanes st.permState.cap alignPadTag }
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
        unfold runDuplex permCalls framedStepDuplex stepDuplex
        let sIn : PermState25 := { rate := xorRateLane st.permState.rate st.cursor squeezePadTag, cap := frameCapLanes st.permState.cap squeezePadTag }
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

end Aurora.Proof.QromDuplex

end
