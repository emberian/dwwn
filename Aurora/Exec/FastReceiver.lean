module

public import Aurora.Exec.ProverInterface

set_option autoImplicit false

public section

namespace Aurora.Exec

open Aurora.Core.Syntax Aurora.Target.Receiver

section
variable {R H : Type} (A : ReceiverAlg R H)

@[expose] def evalVProgExec (inputs : List H) (ops : List (VOp R)) : Array H × Bool :=
  ops.foldl (evalVOpExec A inputs.toArray) (#[], true)

private theorem exec_fold (ins : Array H) (ops : List (VOp R)) (st : Array H × Bool) :
    Prod.map Array.toList id (ops.foldl (evalVOpExec A ins) st) =
      ops.foldl (evalVOpAlg A ins.toList) (st.1.toList, st.2) := by
  induction ops generalizing st with
  | nil => rfl
  | cons op ops ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    rw [← evalVOpExec_eq_spec A ins st op]
    rfl

theorem evalVProgExec_eq_spec (inputs : List H) (ops : List (VOp R)) :
    Prod.map Array.toList id (evalVProgExec A inputs ops) = evalVProgAlg A inputs ops := by
  simpa only [evalVProgExec, evalVProgAlg, List.toList_toArray, Array.toList_empty] using
    exec_fold A inputs.toArray ops (#[], true)
end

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
