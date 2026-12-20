module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.FoldCore
public import Aurora.Proof.BridgeCut.BitZ
public import Aurora.Proof.BridgeCut.TracePacking
public import Aurora.Proof.BridgeCut.GF8
public import Aurora.Proof.BridgeCut.Cospans

/-!
# Straight-line heterogeneous bridge cuts

* `BitZ` relates shared bit strings to integer arithmetic in the exponent
  and checks the width needed to avoid wraparound.
* `TracePacking` recovers bits with a dual basis and counts the accepting
  challenges for the two Frigo–Shelat checks.
* `GF8` instantiates the trace, packing and blinded checks over eight elements.
* `Cospans` pulls coterms through linear chains without intermediate commitments
  and combines both receivers at a shared boundary with additive bad counts.
-/
