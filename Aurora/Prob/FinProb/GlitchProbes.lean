module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prob.FinProb.Sampling

public section

namespace Aurora.Prob.FinProb

open Aurora.Proof.MBP

/-! ## 4. Order-`d` `DOM` Glitch-Extended Hardware Probing (`DomGlitchWire`, `CompReg`) -/

/-- Masked hardware circuit wire with combinational XOR/AND gates and clocked `@[t, t+1)`
register barriers (`compReg`) that halt combinational glitch propagation (de-twinned from
`Aurora.Hardware.TimelineSilicon.MaskedWire`). -/
inductive DomGlitchWire (Inp : Type) where
  | input   (x : Inp)
  | const   (b : Bool)
  | xorG    (l r : DomGlitchWire Inp)
  | andG    (l r : DomGlitchWire Inp)
  | compReg (w : DomGlitchWire Inp)
  deriving DecidableEq, Repr

/-- Steady-state Boolean wire evaluation (`compReg` delays by 1 cycle, preserving Boolean value). -/
@[expose] def evalWire {Inp : Type} (env : Inp → Bool) : DomGlitchWire Inp → Bool
  | .input x   => env x
  | .const b   => b
  | .xorG l r  => xor (evalWire env l) (evalWire env r)
  | .andG l r  => evalWire env l && evalWire env r
  | .compReg w => evalWire env w

/-- **Glitch-extended probe cone (`RegCone`):**
A glitch-extended probe on a combinational gate observes the union of its combinational fan-in
cones up to the nearest clocked `compReg` barrier; at `compReg w`, glitch propagation stops and
only the stable latched register value `[evalWire env w]` is observed. -/
@[expose] def glitchCone {Inp : Type} (env : Inp → Bool) : DomGlitchWire Inp → List Bool
  | .input x   => [env x]
  | .const b   => [b]
  | .xorG l r  => glitchCone env l ++ glitchCone env r
  | .andG l r  => glitchCone env l ++ glitchCone env r
  | .compReg w => [evalWire env w]

/-- Input wires of a 2-share Boolean DOM-indep `AND` gate (`a = a₀ ⊕ a₁`, `b = b₀ ⊕ b₁`, fresh mask `r`). -/
inductive DomInp where
  | a0
  | a1
  | b0
  | b1
  | r
  deriving DecidableEq, Repr

/-- Concrete 2-share masking environment for secret `(a, b)` under 3 uniform mask bits `(ma, mb, r)`. -/
@[expose] def domEnv (a b ma mb r : Bool) : DomInp → Bool
  | .a0 => ma
  | .a1 => xor a ma
  | .b0 => mb
  | .b1 => xor b mb
  | .r  => r

/-- Latched 2-share DOM-indep `AND` gate: cross-domain terms `a₀b₁` and `a₁b₀` are refreshed by
fresh mask `r` behind clocked `@[t, t+1)` `compReg` register barriers. -/
@[expose] def domReg00 : DomGlitchWire DomInp := .compReg (.andG (.input .a0) (.input .b0))
@[expose] def domReg01 : DomGlitchWire DomInp := .compReg (.xorG (.andG (.input .a0) (.input .b1)) (.input .r))
@[expose] def domReg10 : DomGlitchWire DomInp := .compReg (.xorG (.andG (.input .a1) (.input .b0)) (.input .r))
@[expose] def domReg11 : DomGlitchWire DomInp := .compReg (.andG (.input .a1) (.input .b1))

@[expose] def domLatchedOut0 : DomGlitchWire DomInp := .xorG domReg00 domReg01
@[expose] def domLatchedOut1 : DomGlitchWire DomInp := .xorG domReg10 domReg11

/-- Unlatched 2-share `AND` output share 0 (omitting the `compReg` barrier between `a₀b₀` and `a₀b₁ ⊕ r`). -/
@[expose] def domUnlatchedOut0 : DomGlitchWire DomInp :=
  .xorG (.andG (.input .a0) (.input .b0)) (.xorG (.andG (.input .a0) (.input .b1)) (.input .r))

/-- **Functional Correctness of Latched 2-Share DOM `AND` (`dom_latched_and_correct`):**
Recombining the two output shares recovers `a && b` for every secret `(a, b)` and every mask triple. -/
theorem dom_latched_and_correct (a b ma mb r : Bool) :
    xor (evalWire (domEnv a b ma mb r) domLatchedOut0)
        (evalWire (domEnv a b ma mb r) domLatchedOut1) = (a && b) := by
  cases a <;> cases b <;> cases ma <;> cases mb <;> cases r <;> rfl

/-- Uniform distribution over all `8` mask triples `(ma, mb, r) ∈ Bool³` observing `glitchCone` at wire `w`. -/
@[expose] def domGlitchDist (w : DomGlitchWire DomInp) (a b : Bool) : SampleDist (List Bool) where
  card    := 8
  cardPos := by decide
  sample  := fun idx =>
    let ma := idx.val % 2 == 1
    let mb := (idx.val / 2) % 2 == 1
    let r  := (idx.val / 4) % 2 == 1
    glitchCone (domEnv a b ma mb r) w

/-- **1-Probe Glitch-Extended Security Predicate (`GlitchProbeIndependent`):**
The full glitch-extended wire-cone distribution has **exact `0` total-variation distance** across
all pairs of secret inputs `(a₁, b₁)` and `(a₂, b₂)`. -/
@[expose] def GlitchProbeIndependent (w : DomGlitchWire DomInp) : Prop :=
  ∀ (a₁ b₁ a₂ b₂ : Bool), (SampleDist.tv (domGlitchDist w a₁ b₁) (domGlitchDist w a₂ b₂)).num = 0

-- A permutation of the eight mask triples transports each observation to
-- the same wire at secret (false,false).  The third shift may depend on
-- the first mask, as required to compensate the refreshed product at a latch.
private def bothBits (f : Bool → Nat) := f false + f true

private theorem bothBits_shift (f g : Bool → Nat) (x : Bool)
    (h : ∀ b, f b = g (xor x b)) : bothBits f = bothBits g := by
  unfold bothBits
  rw [h false, h true]
  cases x
  · rfl
  · exact Nat.add_comm _ _

-- The sample index is little-endian. Group the eight contributions by the
-- first mask so that the innermost sum may use its own refresh-bit shift.
private theorem mask_count_sum (w : DomGlitchWire DomInp) (a b : Bool) (v : List Bool) :
    countIn v (domGlitchDist w a b).vals =
    bothBits fun ma => bothBits fun mb => bothBits fun r =>
      if glitchCone (domEnv a b ma mb r) w = v then 1 else 0 := by
  have regroup (a b c d e f g h : Nat) :
      a + (b + (c + (d + (e + (f + (g + (h + 0))))))) =
      (a + e + (c + g)) + (b + f + (d + h)) := by
    rw [Nat.add_add_add_comm (a + e) (c + g) (b + f) (d + h),
        Nat.add_add_add_comm a e b f, Nat.add_add_add_comm c g d h,
        Nat.add_add_add_comm (a + b) (e + f) (c + d) (g + h),
        Nat.add_zero]
    rw [Nat.add_assoc (a+b), Nat.add_assoc a b, Nat.add_assoc c d,
        Nat.add_assoc e f]
  let t := fun ma mb r => if glitchCone (domEnv a b ma mb r) w = v then 1 else 0
  exact regroup (t false false false) (t true false false) (t false true false)
    (t true true false) (t false false true) (t true false true)
    (t false true true) (t true true true)

private theorem mask_counts (w : DomGlitchWire DomInp) (a b x y : Bool) (z : Bool → Bool)
    (h : ∀ ma mb r, glitchCone (domEnv false false (xor x ma) (xor y mb) (xor (z ma) r)) w =
                    glitchCone (domEnv a b ma mb r) w)
    (v : List Bool) :
    countIn v (domGlitchDist w a b).vals = countIn v (domGlitchDist w false false).vals := by
  rw [mask_count_sum, mask_count_sum]
  refine bothBits_shift _ _ x fun ma => bothBits_shift _ _ y fun mb =>
    bothBits_shift _ _ (z ma) fun r => ?_
  exact congrArg (fun t => if t = v then 1 else 0) (h ma mb r).symm

private theorem masked_probe {w : DomGlitchWire DomInp}
    (x y : Bool → Bool) (z : Bool → Bool → Bool → Bool)
    (h : ∀ a b ma mb r,
      glitchCone (domEnv false false (xor (x a) ma) (xor (y b) mb) (xor (z a b ma) r)) w =
      glitchCone (domEnv a b ma mb r) w) : GlitchProbeIndependent w := by
  intro a b c d
  apply counts_tv_zero
  intro v
  rw [mask_counts w a b _ _ _ (h a b), mask_counts w c d _ _ _ (h c d)]
  rfl

-- Internal probes select at most one share of each input.  Relabel those
-- shares independently and leave the refresh bit alone.
private theorem share_probe {w : DomGlitchWire DomInp} (x y : Bool → Bool)
    (h : ∀ a b ma mb r,
      glitchCone (domEnv false false (xor (x a) ma) (xor (y b) mb) r) w =
      glitchCone (domEnv a b ma mb r) w) : GlitchProbeIndependent w := by
  apply masked_probe x y (fun _ _ _ => false)
  intro a b ma mb r
  rw [Bool.false_xor r]
  exact h a b ma mb r

private theorem refresh_product (s b mb r : Bool) :
    xor (s && mb) (xor (s && b) r) = xor (s && xor b mb) r := by
  cases s <;> cases b <;> cases mb <;> cases r <;> rfl

private theorem latched_outputs_secure :
    GlitchProbeIndependent domLatchedOut0 ∧ GlitchProbeIndependent domLatchedOut1 := by
  constructor
  · apply masked_probe (fun _ => false) (fun _ => false) (fun _ b ma => ma && b)
    intro a b ma mb r
    dsimp only [domLatchedOut0, domReg00, domReg01, glitchCone, evalWire, domEnv]
    repeat rw [Bool.false_xor]
    rw [refresh_product]
  · apply masked_probe id id (fun a b ma => xor a ma && b)
    intro a b ma mb r
    have cancel : xor b (xor b mb) = mb := by cases b <;> cases mb <;> rfl
    dsimp only [domLatchedOut1, domReg10, domReg11, glitchCone, evalWire, domEnv, id]
    repeat rw [Bool.false_xor]
    rw [refresh_product, cancel]

/-- **Latched DOM Cross-Domain Glitch Security (`dom_latched_cross_domain_glitch_secure`):**
Every latched register (`domReg00`, `domReg01`, `domReg10`, `domReg11`), pre-register refreshed
cross-domain wire, and output share (`domLatchedOut0`, `domLatchedOut1`) of the 2-share DOM-indep
`AND` gate has **exact `0`-TV glitch-extended probe independence** from secret `(a, b)`. -/
theorem dom_latched_cross_domain_glitch_secure :
    GlitchProbeIndependent domReg00 ∧
    GlitchProbeIndependent domReg01 ∧
    GlitchProbeIndependent domReg10 ∧
    GlitchProbeIndependent domReg11 ∧
    GlitchProbeIndependent (.xorG (.andG (.input .a0) (.input .b1)) (.input .r)) ∧
    GlitchProbeIndependent (.xorG (.andG (.input .a1) (.input .b0)) (.input .r)) ∧
    GlitchProbeIndependent domLatchedOut0 ∧
    GlitchProbeIndependent domLatchedOut1 := by
  refine ⟨share_probe (fun _ => false) (fun _ => false) ?_,
    share_probe (fun _ => false) id ?_,
    share_probe id (fun _ => false) ?_,
    share_probe id id ?_,
    share_probe (fun _ => false) id ?_,
    share_probe id (fun _ => false) ?_,
    latched_outputs_secure⟩
  all_goals
    intro a b ma mb r
    dsimp only [glitchCone, evalWire, domEnv, id, domReg00, domReg01, domReg10, domReg11]
    repeat rw [Bool.false_xor]

-- One distinguishing outcome suffices. Avoid enumerating the full support
-- and all its multiplicities to establish a nonzero TV distance.
private theorem tv_pos_of_count_diff {α : Type} [DecidableEq α] {d e : SampleDist α}
    (x : α) (hm : x ∈ dedupList (d.vals ++ e.vals))
    (h : 0 < absDiff (countIn x d.vals * e.card) (countIn x e.vals * d.card)) :
    0 < (SampleDist.tv d e).num := by
  have bound (f : α → Nat) (xs : List α) (hx : x ∈ xs) : f x ≤ listSumNat (xs.map f) := by
    induction hx with
    | head => exact Nat.le_add_right _ _
    | tail _ _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)
  exact Nat.lt_of_lt_of_le h (bound
    (fun y => absDiff (countIn y d.vals * e.card) (countIn y e.vals * d.card)) _ hm)

/-- **Unlatched Glitch Leakage (`unlatched_glitch_xor_leaks_secret`):**
Omitting the clocked register barrier lets a single glitch-extended probe on `domUnlatchedOut0`
simultaneously witness `a₀ && b₀` and `a₀ && b₁` (whose XOR equals `a₀ && b`, directly revealing
secret `b` whenever `a₀ = true`) and yields strictly positive TV distinguishing advantage
(`¬ GlitchProbeIndependent domUnlatchedOut0`). -/
theorem unlatched_glitch_xor_leaks_secret :
    (∀ a b ma mb : Bool,
      xor (domEnv a b ma mb false .a0 && domEnv a b ma mb false .b0)
          (domEnv a b ma mb false .a0 && domEnv a b ma mb false .b1) =
        (domEnv a b ma mb false .a0 && b)) ∧
    (0 < (SampleDist.tv (domGlitchDist domUnlatchedOut0 false false)
                        (domGlitchDist domUnlatchedOut0 false true)).num) ∧
    ¬ GlitchProbeIndependent domUnlatchedOut0 := by
  have hPos : 0 < (SampleDist.tv (domGlitchDist domUnlatchedOut0 false false)
                                 (domGlitchDist domUnlatchedOut0 false true)).num :=
    tv_pos_of_count_diff [false,false,false,false,false] (.head _) (by decide)
  refine ⟨?_, hPos, fun h => (Nat.ne_of_gt hPos) (h false false false true)⟩
  intro a b ma mb
  cases a <;> cases b <;> cases ma <;> cases mb <;> rfl

/-- All probes in the list see the same mask triple. -/
@[expose] def domProbeDist (ws : List (DomGlitchWire DomInp)) (a b : Bool) : SampleDist (List Bool) :=
  ⟨8, by decide, fun i =>
    ws.flatMap (glitchCone (domEnv a b (i.val % 2 == 1) (i.val / 2 % 2 == 1)
      (i.val / 4 % 2 == 1)))⟩

@[expose] def DomProbeSetIndependent (d : Nat) (ws : List (DomGlitchWire DomInp)) : Prop :=
  ws.length ≤ d ∧ ∀ a b c e, (SampleDist.tv (domProbeDist ws a b) (domProbeDist ws c e)).num = 0

@[expose] def domLatchedWires : List (DomGlitchWire DomInp) :=
  [.input .a0, .input .a1, .input .b0, .input .b1, .input .r,
   .andG (.input .a0) (.input .b0), .andG (.input .a0) (.input .b1),
   .andG (.input .a1) (.input .b0), .andG (.input .a1) (.input .b1),
   .xorG (.andG (.input .a0) (.input .b1)) (.input .r),
   .xorG (.andG (.input .a1) (.input .b0)) (.input .r),
   domReg00, domReg01, domReg10, domReg11, domLatchedOut0, domLatchedOut1]

theorem dom_order1_all_single_wires_secure (ws : List (DomGlitchWire DomInp))
    (hw : ∀ w ∈ ws, w ∈ domLatchedWires) (hl : ws.length ≤ 1) :
    DomProbeSetIndependent 1 ws := by
  refine ⟨hl, ?_⟩
  cases ws with
  | nil => exact fun _ _ _ _ => sampleDist_tv_self _
  | cons w ws =>
    have h := hw w (.head _)
    have hnil : ws = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
    subst ws
    have single (a b : Bool) : domProbeDist [w] a b = domGlitchDist w a b := by
      simp [domProbeDist, domGlitchDist]
    simp only [single]
    change GlitchProbeIndependent w
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := dom_latched_cross_domain_glitch_secure
    simp only [domLatchedWires, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine share_probe (fun _ => false) (fun _ => false) ?_
      intro a b ma mb r
      simp only [glitchCone, domEnv, Bool.false_xor]
    · refine share_probe id (fun _ => false) ?_
      intro a b ma mb r
      simp only [glitchCone, domEnv, id_eq, Bool.false_xor]
    · refine share_probe (fun _ => false) (fun _ => false) ?_
      intro a b ma mb r
      simp only [glitchCone, domEnv, Bool.false_xor]
    · refine share_probe (fun _ => false) id ?_
      intro a b ma mb r
      simp only [glitchCone, domEnv, id_eq, Bool.false_xor]
    · refine share_probe (fun _ => false) (fun _ => false) ?_
      intro a b ma mb r
      simp only [glitchCone, domEnv]
    · refine share_probe (fun _ => false) (fun _ => false) ?_
      intro a b ma mb r
      simp only [glitchCone, domEnv, Bool.false_xor]
    · refine share_probe (fun _ => false) id ?_
      intro a b ma mb r
      simp only [glitchCone, domEnv, id_eq, Bool.false_xor]
    · refine share_probe id (fun _ => false) ?_
      intro a b ma mb r
      simp only [glitchCone, domEnv, id_eq, Bool.false_xor]
    · refine share_probe id id ?_
      intro a b ma mb r
      simp only [glitchCone, domEnv, id_eq, Bool.false_xor]
    · exact h₄
    · exact h₅
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₆
    · exact h₇

theorem dom_probe_set_witness : DomProbeSetIndependent 1 [domLatchedOut0] :=
  dom_order1_all_single_wires_secure _ (by simp [domLatchedWires]) (by decide)

@[expose] def decodeDomPair (bits : List Bool) : Bool :=
  bits.foldr xor false

theorem dom_order2_two_latched_shares_recover_secret :
    (∀ a b i, decodeDomPair ((domProbeDist [domLatchedOut0,domLatchedOut1] a b).sample i) = (a && b)) ∧
    ¬DomProbeSetIndependent 2 [domLatchedOut0,domLatchedOut1] := by
  have decode (a b c d : Bool) : decodeDomPair [a,b,c,d] = xor (xor a b) (xor c d) := by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  refine ⟨?_, ?_⟩
  · intro a b i
    let env := domEnv a b (i.val % 2 == 1) (i.val / 2 % 2 == 1) (i.val / 4 % 2 == 1)
    exact (decode (evalWire env domReg00) (evalWire env domReg01) (evalWire env domReg10)
      (evalWire env domReg11)).trans (dom_latched_and_correct a b (i.val % 2 == 1)
        (i.val / 2 % 2 == 1) (i.val / 4 % 2 == 1))
  intro h
  have he := h.2 false false true true
  have hPos : 0 < (SampleDist.tv (domProbeDist [domLatchedOut0,domLatchedOut1] false false)
                                 (domProbeDist [domLatchedOut0,domLatchedOut1] true true)).num :=
    tv_pos_of_count_diff [false,false,false,false] (.head _) (by decide)
  exact (Nat.ne_of_gt hPos) he

end Aurora.Prob.FinProb

end
