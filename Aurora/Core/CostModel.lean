module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.CostModel.Rooflines
public import Aurora.Core.CostModel.Catalog

/-!
# `Aurora.Core.CostModel` — Single-Source First-Principles Symbolic `CostExpr` AST & Roofline Catalog

Defines the single-source symbolic polynomial/roofline cost AST (`CostExpr`), its total Lean
evaluator (`CostExpr.eval`), JSON serializer (`catalogToJsonString`), 4-tier cost accounting
(`L_problem`, `F_clear`, `C_theory`, and provenance-tagged `C_impl` distinguishing `workSlop` vs.
`perOpSlop` and quarantining historical unaudited measurements), multi-family cryptographic agility
taxonomy (`PcsFamilyKind`, `AssumptionKind`, `ExtractorKind`), 7 hardware roofline profiles, and
9 flagship parametric workload specifications exported directly into `auroradoc` (`lean_env.json`)
with zero JavaScript formula twins.
-/
