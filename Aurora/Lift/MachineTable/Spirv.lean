module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public section

namespace Aurora.Lift

/-! # SPIR-V workgroup scanner and barrier-separated conflict checks -/

/-- SPIR-V workgroup compute shader instruction over shared memory indices. -/
inductive SpirvOp where
  | wgLoad  (lane : Nat) (sharedIdx : Nat)
  | wgStore (lane : Nat) (sharedIdx : Nat)
  | aluMix  (lane : Nat)
  | controlBarrier
  deriving DecidableEq, Repr

/-- SPIR-V SIMT compute kernel (e.g. `duplex_round.comp`) with declared workgroup size. -/
structure SpirvSimtKernel where
  name          : String
  workgroupSize : Nat
  ops           : List SpirvOp
  deriving DecidableEq, Repr

/-- Split a SPIR-V instruction list into barrier-separated workgroup epochs. -/
@[expose] def splitBarrierEpochs : List SpirvOp → List (List SpirvOp)
  | [] => [[]]
  | .controlBarrier :: rest => [] :: splitBarrierEpochs rest
  | op :: rest =>
    match splitBarrierEpochs rest with
    | [] => [[op]]
    | cur :: epochs => (op :: cur) :: epochs

/-- Two operations conflict iff they execute on distinct lanes, touch the same shared-memory
index, and at least one is a `wgStore`. -/
@[expose] def spirvOpsConflict : SpirvOp → SpirvOp → Bool
  | .wgStore l1 i1, .wgStore l2 i2 => decide (l1 ≠ l2 ∧ i1 = i2)
  | .wgStore l1 i1, .wgLoad  l2 i2 => decide (l1 ≠ l2 ∧ i1 = i2)
  | .wgLoad  l1 i1, .wgStore l2 i2 => decide (l1 ≠ l2 ∧ i1 = i2)
  | _, _ => false

/-- Semantic workgroup data-race freedom: within every barrier-separated epoch, no two operations
conflict on shared memory. -/
@[expose] def SpirvSimtDrfSafe (k : SpirvSimtKernel) : Prop :=
  ∀ epoch, epoch ∈ splitBarrierEpochs k.ops →
    ∀ op₁, op₁ ∈ epoch → ∀ op₂, op₂ ∈ epoch → spirvOpsConflict op₁ op₂ = false

/-- Computable per-epoch pairwise conflict checker (`O(|epoch|^2)`). -/
@[expose] def epochDrfFree : List SpirvOp → Bool
  | [] => true
  | op :: rest =>
    rest.all (fun o => !spirvOpsConflict op o && !spirvOpsConflict o op) &&
    epochDrfFree rest

/-- Computable workgroup data-race-freedom checker across all barrier-separated epochs. -/
@[expose] def checkSpirvSimtDrf (k : SpirvSimtKernel) : Bool :=
  (splitBarrierEpochs k.ops).all epochDrfFree

private theorem spirvOpsConflict_self (op : SpirvOp) : spirvOpsConflict op op = false := by
  cases op <;> simp only [spirvOpsConflict, ne_eq, not_true_eq_false, false_and, decide_false]

private theorem epochDrfFree_sound :
    (ep : List SpirvOp) → epochDrfFree ep = true →
    ∀ op₁, op₁ ∈ ep → ∀ op₂, op₂ ∈ ep → spirvOpsConflict op₁ op₂ = false
  | [], _, _, h, _, _ => by cases h
  | op :: rest, hOk, op₁, h1, op₂, h2 => by
    unfold epochDrfFree at hOk
    rw [Bool.and_eq_true, List.all_eq_true] at hOk
    obtain ⟨hHead, hTail⟩ := hOk
    cases List.mem_cons.mp h1 with
    | inl heq1 =>
      subst heq1
      cases List.mem_cons.mp h2 with
      | inl heq2 => subst heq2; exact spirvOpsConflict_self _
      | inr hr2 =>
        have hc := hHead op₂ hr2
        rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at hc
        exact hc.1
    | inr hr1 =>
      cases List.mem_cons.mp h2 with
      | inl heq2 =>
        subst heq2
        have hc := hHead op₁ hr1
        rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at hc
        exact hc.2
      | inr hr2 =>
        exact epochDrfFree_sound rest hTail op₁ hr1 op₂ hr2

/-- **SPIR-V SIMT Workgroup Barrier DRF Soundness (`checkSpirvSimtDrf_sound`):**
If `checkSpirvSimtDrf k = true`, then `k` is free of inter-lane shared-memory data races across
every barrier-separated workgroup epoch (`SpirvSimtDrfSafe k`). -/
theorem checkSpirvSimtDrf_sound (k : SpirvSimtKernel)
    (hOk : checkSpirvSimtDrf k = true) :
    SpirvSimtDrfSafe k := by
  unfold checkSpirvSimtDrf at hOk
  rw [List.all_eq_true] at hOk
  intro epoch hEp
  exact epochDrfFree_sound epoch (hOk epoch hEp)

-- Prefix certificates reduce the derived equality in the fixture module.
@[expose] section
/-- Metadata needed to rule out *intra-workgroup* conflicts in the single-entry
GLCompute fragment. The execution mode and the WorkgroupSize built-in are
checked independently. Counters include only OpLoad and OpStore instructions. -/
structure SpirvScan where
  entry : Nat := 0
  localSize : Nat := 0
  sizeId : Nat := 0
  uintId : Nat := 0
  uint3Id : Nat := 0
  ones : List Nat := []
  sizeChecked : Bool := false
  functions : List Nat := []
  calls : List Nat := []
  loads : Nat := 0
  stores : Nat := 0
  deriving DecidableEq

end

/-- Perform the workgroup check on type-validated SPIR-V.
Allow only the instructions of the duplex fragment. In particular, reject
specialization, indirect execution modes, group decorations, barriers,
Workgroup pointers and Workgroup variables. Index 0 is the instruction header. -/
@[expose] def scanSpirvInstruction (w : Nat → Nat) (n op : Nat)
    (s : SpirvScan) : Option SpirvScan :=
  match op with
  | 61 => if n == 4 then some { s with loads := s.loads + 1 } else none
  | 62 => if n == 3 then some { s with stores := s.stores + 1 } else none
  | 248 | 249 | 5 | 65 | 128 | 250 => some s
  | 15 => -- OpEntryPoint GLCompute main
    if n ≥ 5 && s.entry == 0 && w 1 == 5 && w 2 != 0 && w 3 == 0x6e69616d && w 4 == 0 then
      some { s with entry := w 2 }
    else none
  | 16 => -- OpExecutionMode LocalSize
    if n == 6 && s.entry != 0 && w 1 == s.entry && w 2 == 17 && s.localSize == 0 &&
        w 3 == 1 && w 4 == 1 && w 5 == 1 then
      some { s with localSize := w 3 * w 4 * w 5 }
    else none
  | 71 => -- Only the WorkgroupSize built-in is used by this fragment.
    if n < 3 then none
    else if w 2 != 11 then some s
    else if n == 4 && w 3 == 25 && s.sizeId == 0 && w 1 != 0 then
      some { s with sizeId := w 1 }
    else none
  | 72 => if n ≥ 4 && w 3 != 11 then some s else none
  | 21 => -- OpTypeInt
    if n != 4 then none
    else if w 2 == 32 && w 3 == 0 then some { s with uintId := w 1 }
    else some s
  | 23 => -- OpTypeVector
    if n != 4 then none
    else if s.uintId != 0 && w 2 == s.uintId && w 3 == 3 then some { s with uint3Id := w 1 }
    else some s
  | 43 => -- OpConstant
    if n < 4 then none
    else if n == 4 && s.uintId != 0 && w 1 == s.uintId && w 3 == 1 then
      some { s with ones := w 2 :: s.ones }
    else some s
  | 44 => -- OpConstantComposite
    if n < 4 then none
    else if w 2 != s.sizeId then some s
    else if n == 6 && s.sizeId != 0 && s.uint3Id != 0 && w 1 == s.uint3Id &&
        s.ones.contains (w 3) && s.ones.contains (w 4) && s.ones.contains (w 5) then
      some { s with sizeChecked := true }
    else none
  | 32 => if n == 4 && w 2 != 4 then some s else none
  | 59 => if (n == 4 || n == 5) && w 3 != 4 then some s else none
  | 54 => if n == 5 && w 2 != 0 then some { s with functions := w 2 :: s.functions } else none
  | 57 => if n ≥ 4 then some { s with calls := w 3 :: s.calls } else none
  | 3 | 4 | 6 | 11 | 14 | 17 | 19 | 20 | 28 | 29 | 30 | 33 | 41 | 42 | 55 | 56 => some s
  | 80 | 113 | 124 | 130 | 132 | 134 | 137 | 168 | 169 | 170 | 171 | 176 => some s
  | 194 | 196 | 197 | 198 | 199 | 200 | 246 | 247 | 253 | 254 => some s
  | _ => none

/-- One checked instruction. Reaching the end of the image must be handled
by the final check before asking for any further instruction. -/
@[expose] def readSpirvInstruction (word : Nat → Nat) (size i : Nat) (s : SpirvScan) :
    Option (Nat × SpirvScan) :=
  let header := word i
  let n := header / 65536
  if n == 0 || i + n > size then none
  else
    match scanSpirvInstruction (fun j => word (i+j)) n (header % 65536) s with
    | none => none
    | some t => some (i+n,t)

/-- Walk instruction boundaries using the upper 16-bit word count. Reject
truncation before reading operands, including any tail after the final function. -/
@[expose] def scanSpirvWords (word : Nat → Nat) (size : Nat) :
    Nat → Nat → SpirvScan → Option SpirvScan
  | 0, _, _ => none
  | fuel + 1, i, s =>
    if i == size then
      if s.functions.contains s.entry && s.calls.all (fun id => s.functions.contains id) &&
          s.sizeChecked && s.localSize == 1 && word (size - 1) == 0x10038 then
        some s
      else none
    else
      match readSpirvInstruction word size i s with
      | none => none
      | some (j,t) => scanSpirvWords word size fuel j t

/-- Prefix checker for instruction-aligned checkpoints. -/
@[expose] def advanceSpirv (word : Nat → Nat) (size : Nat) :
    Nat → Nat → SpirvScan → Option (Nat × SpirvScan)
  | 0, i, s => some (i,s)
  | n+1, i, s =>
    if i == size then none
    else
      match readSpirvInstruction word size i s with
      | none => none
      | some (j,t) => advanceSpirv word size n j t

/-- Every prefix certificate denotes an exact scanner transition, for
any image, initial state and continuation budget. -/
theorem scanSpirvWords_prefix (word : Nat → Nat) (size fuel n i j : Nat)
    (s t : SpirvScan) (h : advanceSpirv word size n i s = some (j,t)) :
    scanSpirvWords word size (fuel+n) i s = scanSpirvWords word size fuel j t := by
  induction n generalizing i s with
  | zero =>
    unfold advanceSpirv at h
    cases h
    rfl
  | succ n ih =>
    rw [Nat.add_succ, scanSpirvWords]
    rw [advanceSpirv] at h
    cases hx : i == size with
    | true =>
      rw [hx] at h
      cases h
    | false =>
      rw [hx] at h
      cases hr : readSpirvInstruction word size i s with
      | none =>
        rw [hr] at h
        cases h
      | some next =>
        obtain ⟨k,u⟩ := next
        rw [hr] at h
        exact ih k u h

/-- The input is a little-endian word image. Shader, version 1.5, schema 0. -/
@[expose] def scanSpirvWorkgroup (word : Nat → Nat) (size : Nat) : Option SpirvScan :=
  if size ≥ 5 && word 0 == 0x07230203 && word 1 == 0x00010500 && word 3 > 0 && word 4 == 0 then
    scanSpirvWords word size size 5 {}
  else none

@[expose] def SpirvOp.lane : SpirvOp → Nat
  | .wgStore i _ | .wgLoad i _ | .aluMix i => i
  | .controlBarrier => 0

/-- For a one-invocation workgroup even an arbitrary pair of in-range
accesses cannot be an inter-lane conflict. -/
theorem spirv_single_invocation_safe (x y : SpirvOp) (hx : x.lane < 1) (hy : y.lane < 1) :
    spirvOpsConflict x y = false := by
  have he : x.lane = y.lane := by omega
  cases x <;> cases y <;> first
    | rfl
    | dsimp only [SpirvOp.lane] at he
      simp only [spirvOpsConflict, he, ne_eq, not_true_eq_false, false_and, decide_false]

private theorem scanSpirvWords_singleton (word : Nat → Nat) (size fuel i : Nat)
    (s t : SpirvScan) (h : scanSpirvWords word size fuel i s = some t) : t.localSize = 1 := by
  induction fuel generalizing i s with
  | zero => cases h
  | succ fuel ih =>
    rw [scanSpirvWords] at h
    split at h
    · split at h
      · rename_i checked
        cases h
        simp only [Bool.and_eq_true] at checked
        exact eq_of_beq checked.1.2
      · cases h
    · split at h
      · cases h
      · exact ih _ _ h

/-- Every accepted GLCompute image has exactly one invocation per workgroup.
Consequently any two in-range operations are free of inter-lane conflicts. -/
theorem scanSpirvWorkgroup_drf (word : Nat → Nat) (size : Nat) (s : SpirvScan)
    (accepted : scanSpirvWorkgroup word size = some s) :
    s.localSize = 1 ∧
      ∀ x y : SpirvOp, x.lane < s.localSize → y.lane < s.localSize → spirvOpsConflict x y = false := by
  unfold scanSpirvWorkgroup at accepted
  split at accepted
  · have hs := scanSpirvWords_singleton word size size 5 {} s accepted
    refine ⟨hs, ?_⟩
    rw [hs]
    exact spirv_single_invocation_safe
  · cases accepted

end Aurora.Lift

end
