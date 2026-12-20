module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Rewrite.AurmCertEmit.Core
public import Aurora.MicroKernel.AurmC99Refine

/-! Reproducible AURM checks shared by the property runner and C differential suite. -/
public section

namespace Aurora.Testing.AurmVectors

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge
open Aurora.MicroKernel.AuroracMicro Aurora.Rewrite.AurmCertEmit

/-- Exercise open word expressions as well as closed computations, retaining
the full random word even if its low bits coincide with an existing atom. -/
private def wordCase (w : UInt64) (openTerm : Bool) : Option (ABT × ABT × ByteArray) := do
  let a := mkPrimLit w
  let b := mkPrimLit (CamSummary64.splitMix64 w)
  let x := ABT.bvar (w.toNat % 32)
  let add := mkPrimBin .add
  let mul := mkPrimBin .mul
  let lhs := if openTerm then add (mul a x) (mul b x) else mul (add a b) a
  let rhs := if openTerm then mul (add a b) x else mkPrimLit ((w + CamSummary64.splitMix64 w) * w)
  return (lhs, rhs, ← certifyRewriteToAurm lhs rhs)

/-- Eight cases per block. Six cover the cross product of regimes and
rewrite families. Two exercise full-width open and closed word arithmetic. -/
private def rewriteCase (w : UInt64) (i : Nat) : Option (ABT × ABT × ByteArray) := do
  let kind := i % 8
  if kind ≥ 6 then return ← wordCase w (kind == 6)
  let seed := ((w.toNat % (2^60)) * 6 + kind).toUInt64
  let cert ← sampleRewrite seed
  return (cert.lhs, cert.rhs, cert.bytes)

/-- Each damaged copy is required to fail, including mutations that leave
the framing intact and reach conversion, rule and derivation replay. -/
private def damage (i k : Nat) (bytes : ByteArray) (b : AurmBundle) : ByteArray :=
  match i % 8 with
  | 0 => bytes.extract 0 (k % bytes.size)
  | 1 => bytes.push (UInt8.ofNat k)
  | 2 => encodeAurm { b with maxArenaBytes := k % 64 }
  | 3 => encodeAurm { b with convSteps := #[.refl b.targetConvLhsH] }
  | 4 => encodeAurm { b with convSteps := #[.symm 0] }
  | 5 => encodeAurm { b with targetConclH := b.groundArena.nodes.size }
  | 6 => encodeAurm { b with rules := b.rules.reverse }
  | _ => encodeAurm { b with derivSteps := #[] }

structure Trial where
  valid : ByteArray
  invalid : ByteArray
  flipped : ByteArray

/-- Index each trial directly so a failing sample can be reproduced alone.
An arbitrary bit flip can still describe a different valid theorem. Only
the directed mutation has a fixed negative oracle. -/
def trial (seed : UInt64) (i : Nat) : Except String Trial := do
  let w := CamSummary64.splitMix64 (seed + i.toUInt64 * 0x9e3779b97f4a7c15)
  let k := (CamSummary64.splitMix64 (w + 1)).toNat
  let some (lhs, rhs, bytes) := rewriteCase w i
    | throw "producer refused a valid rewrite"
  let some b := decodeAurm bytes | throw "producer emitted malformed bytes"
  unless b.targetConvLhsH != b.targetConvRhsH && lhs != rhs && bytes == encodeAurm b &&
      verifyAurmBundle bytes && verifyAurmGoal lhs rhs bytes && !verifyAurmGoal rhs lhs bytes do
    throw "round trip or external goal binding failed"
  let invalid := damage (i + i / 8) k bytes b
  if verifyAurmBundle invalid then throw "accepted a directed mutation"
  let pos := k % bytes.size
  let some original := bytes[pos]? | throw "empty certificate"
  let flipped := bytes.set! pos (original ^^^ (1 <<< ((k / bytes.size) % 8).toUInt8))
  unless aurmC99VerifyBytes bytes && !aurmC99VerifyBytes invalid &&
      aurmC99VerifyBytes flipped == verifyAurmBundle flipped do
    throw "fixed-width replay differs from the byte verifier"
  return ⟨bytes, invalid, flipped⟩

def vectors (seed : UInt64) (samples : Nat) : Except String (List (String × ByteArray × Bool)) := do
  let mut out := #[]
  for i in [:samples] do
    match trial seed i with
    | .error message => throw s!"seed {seed}, trial {i}: {message}"
    | .ok t =>
      out := out.push (s!"valid_{i}.aurm", t.valid, true)
      out := out.push (s!"invalid_{i}.aurm", t.invalid, false)
      out := out.push (s!"flip_{i}.aurm", t.flipped, verifyAurmBundle t.flipped)
  return out.toList

end Aurora.Testing.AurmVectors

end
