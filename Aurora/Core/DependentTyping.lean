module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.DependentTyping.Checker
public import Aurora.Core.DependentTyping.Erasure
public import Aurora.Core.DependentTyping.CoDepTelescope
public import Aurora.Core.DependentTyping.ConvBridge

/-!
# Dependent typing on valence-indexed ABTs

The checker returns intrinsic derivations. Conversion uses joinability under
guarded parallel reduction. The erasure and observation modules connect
these judgments to runtime representations and continuation protocols.
-/
public section
end
