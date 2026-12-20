module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.SbpfHash

/-! Seven Solana Keccak invocations implement the Bonsai vault commitment.
The caller supplies the vault data pointer in r8 and the instruction length
pointer in r7. Preserve both through all calls. The six intermediate nodes,
domain, metadata, and SolBytes staging area live below the result in the
first stack frame. The account and its stored commitment remain untouched. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Target.SbpfV3

namespace Bonsai

open SbpfHash

/-- A negative r10 displacement for the signed 32-bit pointer adjustment. -/
@[expose] def localPtr (depth : Nat) : SbpfReg × Nat := (.r10, 2^32-depth)

/-- Ordered (output depth, left pointer, right pointer) calls. The last
argument of the mandate node selects the recorded or proposed portfolio. -/
@[expose] def nodes (next : Bool) :
    List (Nat × (SbpfReg × Nat) × (SbpfReg × Nat)) :=
  [(160, localPtr 352, (.r8, 48)),
   (192, (.r8, 80), (.r8, 112)),
   (224, localPtr 160, localPtr 192),
   (256, localPtr 320, (.r8, 208)),
   (288, localPtr 224, localPtr 256),
   (320, (.r8, 144), if next then (.r7, 64) else (.r8, 176)),
   (128, localPtr 288, localPtr 320)]

/-- Each checked call consumes the entire input snapshot. Reuse the metadata
slot at depth 320 once its digest has been produced. -/
@[expose] def node (p : Nat × (SbpfReg × Nat) × (SbpfReg × Nat)) : List SbpfInsn :=
  let (out, (l, lo), (r, ro)) := p
  compress256 l lo r ro 512 out ++ [.jeqImm .r0 0 1, .exit]

@[expose] def tag : List SbpfInsn :=
  emitLoadImm64 .r4 .r5 0x424f4e534149 ++
    [.stxdw .r10 .r4 (frame 352),
     .mov32Imm .r4 1, .stxdw .r10 .r4 (frame 344),
     .mov32Imm .r4 0, .stxdw .r10 .r4 (frame 336), .stxdw .r10 .r4 (frame 328)]

/-- Preflight overflow checks are the caller's responsibility. -/
@[expose] def metadata (next : Bool) : List SbpfInsn :=
  let increment := if next then [SbpfInsn.add64Imm .r4 1] else []
  [.ldxdw .r4 .r8 16, .stxdw .r10 .r4 (frame 320),
   .ldxdw .r4 .r8 24] ++ increment ++
  [.stxdw .r10 .r4 (frame 312), .ldxdw .r4 .r8 32, .stxdw .r10 .r4 (frame 304),
   .ldxdw .r4 .r8 40] ++ increment ++ [.stxdw .r10 .r4 (frame 296)]

end Bonsai

/-- Leave the four digest limbs at r10−128, r10−120, r10−112 and r10−104.
Each successful hash leaves r0 zero. A nonzero status goes directly to EXIT. -/
@[expose] def bonsaiCode (next : Bool) : List SbpfInsn :=
  Bonsai.tag ++ Bonsai.metadata next ++ (Bonsai.nodes next).flatMap Bonsai.node

theorem bonsaiCode_length (next : Bool) : (bonsaiCode next).length = if next then 266 else 264 := by
  cases next <;> decide +kernel

theorem bonsaiCode_calls (next : Bool) :
    ((bonsaiCode next).filterMap fun
      | .callSyscall h => some h
      | _ => none) = List.replicate 7 syscallKeccak256 := by
  cases next <;> decide +kernel

end Aurora.Target.ChainPackage
end
