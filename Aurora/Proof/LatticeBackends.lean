module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.PresSquares
public import Aurora.Proof.LatticeBackends.FiniteSums
public import Aurora.Proof.LatticeBackends.ModuleSis
public import Aurora.Proof.LatticeBackends.SetupAndCommitments
public import Aurora.Proof.LatticeBackends.MatrixFhe
public import Aurora.Proof.LatticeBackends.GadgetsAndPrivacy

/-!
# Lattice commitments, folding and matrix FHE

* `FiniteSums` supplies the finite ring and norm identities shared by the backends.
* `ModuleSis` proves bounds on negacyclic products and folded witnesses, and
  extracts a short kernel vector from conflicting openings under the no-wrap guard.
* `SetupAndCommitments` handles transpose deferral, unit-difference challenge sets,
  exact Whiteout acceptance counts, sparse Ajtai commitments and additive shares.
* `MatrixFhe` checks noise, rescaling and linear projection secrecy.
* `GadgetsAndPrivacy` covers decomposition, linear share encoding, Ajtai delta
  accumulation and the Whiteout dual-anchor shift bijection.
-/
