module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Proof.VirtualSpartanMosaic
public import Aurora.Proof.ProvableCircuit

public section
set_option autoImplicit false
namespace Aurora.Proof.VirtualSpartanMosaic
open Aurora.Prelude Aurora.Exec Aurora.Proof.MosaicHolography
open Aurora.Exec.Scaled (W)
open Aurora.Proof.JaggedRound Aurora.Proof.ProvableCircuit

/-- One implementation digest for three projections from disjoint committed slots.
The first public coordinate is a little-endian index in the packed table. -/
structure LeafStatement (L : MosaicSubcubeLayout) (n : Nat) where
  implVk : Hash256
  valid : checkDisjointMosaic L = true
  a : List (Source W L n)
  b : List (Source W L n)
  c : List (Source W L n)
  start : Nat

variable {L : MosaicSubcubeLayout} {n : Nat}

@[expose] def LeafStatement.segA (s : LeafStatement L n) : VirtualDerivedSegment W L n :=
  ⟨s.implVk, s.valid, s.a⟩
@[expose] def LeafStatement.segB (s : LeafStatement L n) : VirtualDerivedSegment W L n :=
  ⟨s.implVk, s.valid, s.b⟩
@[expose] def LeafStatement.segC (s : LeafStatement L n) : VirtualDerivedSegment W L n :=
  ⟨s.implVk, s.valid, s.c⟩

/-- The transmitted proof carries only prover messages and opening bytes. -/
structure LeafProof where
  outer : List (Words W)
  hats : Words W
  pairs : List (W × W)
  opening : ByteArray
  ports : List ByteArray
  deriving Inhabited

/-- The verifier supplies all challenge coordinates. -/
structure LeafTrace (n : Nat) where
  tau : Fin n → W
  tr : RoundLog W
  hats : Words W
  eta : W
  inner : Transcript W
  opening : ByteArray
  ports : List ByteArray

end Aurora.Proof.VirtualSpartanMosaic
end
