module

public import Aurora.Exec.ProverInterface

set_option autoImplicit false

public section

namespace Aurora.Exec

open Aurora.Core.Syntax Aurora.Target.Receiver

@[expose] def evalTwoStratumExec (H256 : Hash256 → Hash256 → Hash256)
    (sponge : List UInt64 → Nat → UInt64) (initShell : ShellState)
    (inputs : List GF2_192) (prog : TwoStratumProg GF2_192) : TwoStratumResult GF2_192 :=
  let sh := evalShellProg H256 sponge initShell prog.shell
  let state := evalVProgExec (plainReceiverAlg GF2_192.ringModel) inputs prog.vops
  ⟨sh, state.1.toList, state.2, sh.ok && state.2⟩

theorem evalTwoStratumExec_eq_spec (H256 : Hash256 → Hash256 → Hash256)
    (sponge : List UInt64 → Nat → UInt64) (initShell : ShellState)
    (inputs : List GF2_192) (prog : TwoStratumProg GF2_192) :
    (evalTwoStratumExec H256 sponge initShell inputs prog).accepted =
    (evalTwoStratum H256 sponge (plainReceiverAlg GF2_192.ringModel) initShell inputs prog).accepted := by
  unfold evalTwoStratumExec evalTwoStratum
  rw [← evalVProgExec_eq_spec]
  rfl

end Aurora.Exec

end
