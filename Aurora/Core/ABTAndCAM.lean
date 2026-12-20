module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ABTAndCAM.Unfolding
public import Aurora.Core.ABTAndCAM.Annotated

/-!
# `Aurora.Core.ABTAndCAM` — Polarized Second-Order Binding Core (`ABT(KernelOp)`) & `CamSummary64`

Mechanizes the compact syntax, simultaneous substitution algebra, 64-bit hash-consed metadata
summaries, and controlled-unfolding fast-filter theorems of `AuroraCore`:

1. **Second-Order Binding Signature (`KernelOp`, `valence`, `ABT`, `ScopedKids`)**:
   Unifies universes & globular polygraph cells (`Univ`, `Hom`, `Coh`), uniform positive data
   (`Data`, `Con`, `ElimPos`), uniform negative codata (`Codata`, `Cocase`, `Obs`), zero-cost
   extrinsic intersection (`Isect`), polarized adjoint/sharing shifts & sequent cuts (`Shift`,
   `Cut`), and sealed globals / 64-bit primitives / reflective certificate cuts (`Const`,
   `Prim64`, `CertCut`) under one valence-indexed `ABT`.
   - Proves `rename_rename`, `rename_subst`, `subst_rename`, and `subst_subst` **once** for all
     `op : KernelOp` and arbitrary multi-binder valences.

2. **Packed 64-Bit `CamSummary64` & Fast-Filter Bypass Theorems**:
   Packs `tag(6b) | grade(3b) | looseB(1b) | hasGhost(1b) | sealSym(1b) | maxLooseBVar(16b) | hash36(36b)`
   into one `UInt64` word (`ofWord64_toWord64`), computed homomorphically at node construction:
   - `closed_subst_bypass`: `(summaryOf t).looseB = false → subst σ t = t`,
   - `open_cutoff_substAt_bypass`: `cutoff > (summaryOf t).maxLooseBVar → substAt cutoff arg t = t`,
   - `phase_invariant_of_no_sealSym`: under `EnvSealConsistent E`, controlled δβ-evaluation and
     conversion under unfolding set `U₁` agree identically with `U₂` whenever `(summaryOf t).sealSym = false`
     (paired with sharpness witness `sealSym_phase_sensitive_witness`).

3. **Checked arena readback and binding**
   - Validate a deserialized arena with `checkHomoiconicArenaValid` before using it as
     an interning base. Raw readback preserves annotations and only checks for missing
     slots and exhausted fuel.
   - `compareArenaRoots` validates both inputs. Only `some (.inl _)` certifies equal
     trees. The right branch carries evidence from both selected roots.
   - Readback and comparison follow paths, so shared descendants can be visited more
     than once. Fuel bounds depth only.
-/

public section
end
