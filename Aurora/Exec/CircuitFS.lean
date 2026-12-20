module

public import Aurora.Exec.KeccakDuplexMerkle.DuplexSponge

set_option autoImplicit false
public section

namespace Aurora.Exec.CircuitFS
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.KeccakDuplexMerkle

@[expose] def words (d : Digest384) : List UInt64 := [d.w0,d.w1,d.w2,d.w3,d.w4,d.w5]
@[expose] def sample (d : Digest384) : GF192Word := ⟨d.w0,d.w1,d.w2⟩

/-- Length-delimited, labelled chaining. Every new frame includes all six
words of the preceding digest and uses the capacity-framed duplex squeeze. -/
@[expose] def step (s : Digest384) (label : UInt64) (ws : List UInt64) : Digest384 :=
  let frame := [0x324653525541,label,UInt64.ofNat ws.length] ++ words s ++ ws
  let out := (execDuplexSqueezeBlock (execDuplexAbsorbList execDuplexInit frame)).st
  ⟨out.a00,out.a01,out.a02,out.a03,out.a04,out.a05⟩

open Aurora.Proof.QromDuplex

private theorem absorbList_fold (d : ExecDuplex) (xs : List UInt64) :
    (xs.map DuplexOp.absorb).foldl execDuplexStep d = execDuplexAbsorbList d xs := by
  induction xs generalizing d with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons, List.foldl_cons, ih, execDuplexAbsorbList]
    rfl

private theorem from_init :
    execDuplexToQrom execDuplexInit execDuplex_wf_witness = initDuplexState :=
  congrArg (fun ps => WordDuplexState.mk ps 0)
    (kStateToPermState25_permState25ToKState initDuplexState.permState)

/-- Absorb the whole frame, including any full blocks, then squeeze once.
The abstract run inserts the capacity marker at the same permutation call. -/
theorem absorbed_squeeze_run (xs : List UInt64) :
    kStateToPermState25 (execDuplexSqueezeBlock (execDuplexAbsorbList execDuplexInit xs)).st =
      (runDuplex keccakPerm25 initDuplexState
        (xs.map DuplexOp.absorb ++ [DuplexOp.squeeze])).permState := by
  obtain ⟨_,he⟩ := execDuplex_runDuplex (xs.map DuplexOp.absorb ++ [DuplexOp.squeeze])
    execDuplexInit execDuplex_wf_witness
  have lanes := congrArg WordDuplexState.permState he
  change kStateToPermState25 ((xs.map DuplexOp.absorb ++ [DuplexOp.squeeze]).foldl execDuplexStep
    execDuplexInit).st = _ at lanes
  rw [List.foldl_append, absorbList_fold, List.foldl_cons, List.foldl_nil, from_init] at lanes
  exact lanes

/-- Every labelled circuit step returns precisely the first six rate lanes
of the framed duplex on the domain, label, payload length, full prior digest
and payload. No restriction on the number of rate boundaries crossed. -/
theorem step_eq_runDuplex (s : Digest384) (label : UInt64) (ws : List UInt64) :
    let frame := [0x324653525541,label,UInt64.ofNat ws.length] ++ words s ++ ws
    step s label ws = squeezePreludeDigest384
      (runDuplex keccakPerm25 initDuplexState
        (frame.map DuplexOp.absorb ++ [DuplexOp.squeeze])).permState := by
  intro frame
  exact congrArg squeezePreludeDigest384 (absorbed_squeeze_run frame)

end Aurora.Exec.CircuitFS

end
