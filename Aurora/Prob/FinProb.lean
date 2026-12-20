module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prob.FinProb.Distributions
public import Aurora.Prob.FinProb.Sampling
public import Aurora.Prob.FinProb.Couplings
public import Aurora.Prob.FinProb.GlitchProbes

/-!
# `Aurora.Prob.FinProb` — Constructive Finite Rational Probability, Bunched `*`-Independence, & Glitch-Extended Hardware Probing

Mechanizes `AuroraProb` with **zero Mathlib**, **zero `ENNReal`**, and **zero `Classical.choice`**
on all computational definitions:

1. **Exact Rational Finite Distributions (`QProb := ExactRat`, `FinDist`, `SampleDist`) & Scaled Total Variation**:
   - `QProb := Aurora.Proof.Soundcalc.ExactRat` (`num : Nat`, `den : Nat`, `denPos : 0 < den`) with
     exact ordering `QProb.le`, equivalence `QProb.eq`, addition, and multiplication (`0` duplicate
     rational twins);
   - `FinDist α` (weighted discrete distribution with `pure`, `map`, `bind`, `probOf`) and
     `SampleDist α` (uniform finite sample space `Fin card → α` with `0 < card`);
   - Exact total-variation distance `sampleDistTv` over common denominator `2 * d₁.card * d₂.card`,
     proving **`sampleDistTv_triangle`**, **`sampleDist_tv_map_le`** (Data-Processing Inequality:
     deterministic post-processing never increases TV distance), **`sampleDist_tv_zero_of_bijection`**
     (bijection invariance of TV), and **`eris_credit_split_sound`** (sequential Eris error-credit
     union bound `ε ≤ ε₁ + ε₂` across adaptive two-step executions).

2. **Bunched `*`-Independence Over Disjoint Tape Footprints (`RandomTape`, `TapeFootprint`)**:
   - Models `RandomTape n := Fin n → Bool` with spatial bit-index footprints `TapeFootprint n`;
   - Proves **`disjoint_footprints_event_independent`**: for any two Boolean events depending on
     disjoint footprints `F₁ ⊥ F₂`, satisfying-assignment counts factor exactly
     (`tapeSatCount (E₁ && E₂) * 2^n = tapeSatCount E₁ * tapeSatCount E₂`), plus
     **`bunched_indep_expectation_mul`** for arbitrary `Nat`-valued observables and `QProb` events.

3. **Order-`d` `DOM` Glitch-Extended Hardware Probing (`DomGlitchWire`, `glitchCone`)**:
   - Models combinational XOR/AND wire cones alongside clocked `@[t, t+1)` register barriers
     (`CompReg`) that terminate glitch propagation;
   - Proves **`dom_latched_and_correct`** and **`dom_latched_cross_domain_glitch_secure`**
     (every internal and output wire of the 2-share latched DOM-indep `AND` gate has exact `0`-TV
     glitch-extended distribution independence from secret `(a, b)`), paired with
     **`unlatched_glitch_xor_leaks_secret`** demonstrating that omitting the register barrier lets
     a single glitch-extended probe recover secret bit `b`.
-/
