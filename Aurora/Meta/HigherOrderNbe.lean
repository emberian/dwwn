module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.KripkeNbe
public import Aurora.Meta.PolyTrace
public import Aurora.Meta.StagingLaws
public import Aurora.Meta.AffineFold
public import Aurora.Meta.Squaring
public import Aurora.Meta.Karatsuba

/-!
# Higher-order staging

The generic staging theorem is in KripkeNbe. StagingLaws relates quotation,
renaming and lets on arbitrary open terms. Squaring and Karatsuba exercise
the same compiler with scalar and product answers, respectively.
-/
