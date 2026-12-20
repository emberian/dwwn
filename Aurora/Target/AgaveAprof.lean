module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveAprofWire
public import Aurora.Target.AgaveGf192

/-!
# sBPF verifier for the dynamic, witness-free gentle WHIR APRF v1 profile

The entry point is `verifyAgaveAprof`. r8 addresses a checked 1812-byte proof,
r9 the checked public [amount, decimals, oldRoot(4), newPortfolio(4), claim(3)].
The relation ID is 0x424f4e534149. On acceptance execution falls through with
r0 = 0. Failure exits with r0 = 1 before any account write or token CPI.

The two parity checks, three Horner openings, compressed round and SealC
arithmetic follow checkWhir and checkRoundAt in AgaveAprofProtocol. The
transcript and all field operands come from VM memory at execution time.
-/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Target.SbpfV3

namespace Aprof

@[expose] def add (d a b : Nat) : List SbpfInsn :=
  gfAddCode (slot d) (slot a) (slot b)

@[expose] def mul (d a b : Nat) := gfMulCode (slot d) (slot a) (slot b)
@[expose] def equal (a b : Nat) := compareWords a b 3
@[expose] def zeroAt (i : Nat) : List SbpfInsn :=
  .ldxdw .r1 .r10 (slot i) :: cmpImm .r1 0

/-- Reject a zero sealing mask and non-base-field data contractions. The
compressed polynomial for two affine factors must have zero cubic term. -/
@[expose] def checkShape : List SbpfInsn :=
  [169,170,172,173,19,20,21].flatMap zeroAt ++
  [.ldxdw .r1 .r10 (slot 22), .jneImm .r1 0 6,
   .ldxdw .r1 .r10 (slot 23), .jneImm .r1 0 4,
   .ldxdw .r1 .r10 (slot 24), .jneImm .r1 0 2] ++ reject

/-- g0 = a·b, claim = g0 + endpoint·root, g2 = (a+endpoint)·(b+root).
At challenge x the missing coefficient is claim + g2. Check the product
of the two lines independently of its polynomial evaluation. -/
@[expose] def round : List SbpfInsn :=
  checkShape ++
  mul 247 168 171 ++ equal 247 13 ++
  mul 247 226 6 ++ add 247 247 13 ++ equal 247 10 ++
  add 238 168 226 ++ add 241 171 6 ++ mul 247 238 241 ++ equal 247 16 ++
  mul 238 238 232 ++ add 238 238 168 ++
  mul 241 241 232 ++ add 241 241 171 ++
  mul 244 16 232 ++ add 244 244 10 ++ add 244 244 16 ++
  mul 244 244 232 ++ add 244 244 13 ++ mul 247 238 241 ++ equal 247 244

/-- With u,v,w in 238,241,244 check t=αv, z=eu+α and zv=ew+t. -/
@[expose] def sealCheck : List SbpfInsn :=
  mul 247 22 241 ++ equal 247 25 ++
  mul 247 235 238 ++ add 247 247 22 ++ equal 247 28 ++
  mul 247 28 241 ++ mul 250 235 244 ++ add 250 250 25 ++ equal 247 250

/-- The Reed-Solomon points are the pair j,j+1, both strictly below 16.
The highest coefficient seeds the accumulator, saving one multiplication. -/
@[expose] def horner (base degree point dst : Nat) (scalar : Bool) : List SbpfInsn :=
  saveWords (slot dst) (slot (base+3*degree)) 3 ++
  (List.range degree).reverse.flatMap fun j =>
    let product := if scalar then gfScaleCode (slot dst) (slot dst) (slot point) 4
      else mul dst dst point
    product ++ add dst dst (base+3*j)

/-- Σ_{i ≡ p mod 2} (i+1)·row[i]. The sixteenth multiplier still fits
five bits. Workspace 250 holds each selected symbol after scaling. -/
@[expose] def project (row p : Nat) : List SbpfInsn :=
  (List.range 8).flatMap fun k =>
    let i := 2*k + p
    setConstant 257 (UInt32.ofNat (i+1)) ++
    gfScaleCode (slot 250) (slot (row+3*i)) (slot 257) 5 ++
    if k = 0 then saveWords (slot 247) (slot 250) 3 else add 247 247 250

/-- Each parity contraction comes from the first three data blocks.
All eight projection coefficients participate in the two queried evaluations. -/
@[expose] def parity (p : Nat) : List SbpfInsn :=
  let coeff := 174 + 24*p
  add 247 coeff (coeff+3) ++ add 247 247 (coeff+6) ++ equal 247 (168+3*p) ++
  project 33 p ++ horner coeff 7 32 250 true ++ equal 247 250 ++
  project 81 p ++ horner coeff 7 256 250 true ++ equal 247 250

/-- Evaluate each row at r and the folded polynomial at both positions,
then bind the terminal value at r^16. -/
@[expose] def whir : List SbpfInsn :=
  parity 0 ++ parity 1 ++
  horner 33 15 229 247 false ++ horner 141 7 32 250 true ++ equal 247 250 ++
  horner 81 15 229 247 false ++ horner 141 7 256 250 true ++ equal 247 250 ++
  gfSquareCode (slot 253) (slot 229) ++
  (List.range 3).flatMap (fun _ => gfSquareCode (slot 253) (slot 253)) ++
  horner 141 7 253 247 false ++ equal 247 165

end Aprof

@[expose] def verifyAgaveAprof : List SbpfInsn :=
  Aprof.parse ++ Aprof.transcript ++ Aprof.authenticate ++ Aprof.round ++ Aprof.sealCheck ++
  Aprof.whir ++ [.mov32Imm .r0 0]


end Aurora.Target.ChainPackage
end
