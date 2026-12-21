module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax
public import Aurora.Core.JudgeSpec.ConvModel
public import Aurora.Target.TwoStratumReceiver

public section

namespace Aurora.Surface.Core

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Core.ABT
open Aurora.Target.Receiver

/-- Denotation of the word projection: the kernel word model in which free
operators denote zero (`Aurora.Core.Judge.WordModel.zero`), under the input
tape. Bound indices refer to the tape. The compiler rejects all non-word nodes
before executing the verifier. -/
@[expose] def evalWordABT (inputs : List UInt64) (t : ABT) : UInt64 :=
  Aurora.Core.Judge.WordModel.zero.den t (fun i => vTapeGet u64RingModel inputs i)

@[simp] theorem evalWordABT_bvar (inputs : List UInt64) (i : Nat) :
    evalWordABT inputs (.bvar i) = vTapeGet u64RingModel inputs i := rfl

@[simp] theorem evalWordABT_lit (inputs : List UInt64) (v : UInt64) :
    evalWordABT inputs (.node (.Prim64 (.lit v)) .nil) = v := rfl

@[simp] theorem evalWordABT_bin (inputs : List UInt64) (b : BinPrim64) (l r : ABT) :
    evalWordABT inputs (.node (.Prim64 (.bin b)) (.cons 0 l (.cons 0 r .nil))) =
      b.eval (evalWordABT inputs l) (evalWordABT inputs r) :=
  Aurora.Core.Judge.WordModel.den_bin _ b l r _

end Aurora.Surface.Core
