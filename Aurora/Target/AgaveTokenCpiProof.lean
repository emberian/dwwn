module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveCpiFields

/-! Assembling the complete transfer after the last proof check. The saved
pointer table remains intact across all six rows and the data packet. -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section
namespace Aurora.Target.ChainPackage.TokenCpi
open Aurora.Lift Aurora.Mounts.SvmMount Aurora.Target.SbpfV3 AgaveCursor

variable {b st : ByteArray} {r : Bank} {ix : Nat} {a : Nat → Nat}
    {tail : List SbpfInsn} {Q : UInt32 → Bank → ByteArray → Prop}

/-- Use the order of the six corresponding account metas for both tables. -/
@[expose] def writeTable (a : Nat → Nat) (b st : ByteArray)
    (rows : List ((Nat × UInt32) × Nat)) : ByteArray :=
  rows.foldl (fun s ((j,f),i) => writeFields b s i (a j) f) st

theorem table_requests (rows : List ((Nat × UInt32) × Nat)) (h : Layout r b st a ix)
    (bound : ∀ row ∈ rows, row.2 < 6 ∧ row.1.1 < 8)
    (k : ∀ r', let s := writeTable a b st rows
               Layout r' b s a ix → Requests tail r' b s Q) :
    Requests (rows.flatMap (fun ((j,f),i) => writeRole i j f) ++ tail) r b st Q := by
  induction rows generalizing st r with
  | nil =>
    simp only [writeTable, List.foldl_nil, List.flatMap_nil, List.nil_append] at k ⊢
    exact k r h
  | cons row rows ih =>
    obtain ⟨⟨j,f⟩,i⟩ := row
    have hi := bound _ (.head _)
    rw [List.flatMap_cons, List.append_assoc]
    refine role_requests h i j f hi.1 hi.2 ?_
    intro u s hu
    apply ih hu (fun x hx => bound x (.tail _ hx))
    simpa only [writeTable, List.foldl_cons, s] using k

/-- The complete CPI input, with no writable user data outside the given
stack slab. The signed instruction is never a borrowed pointer to arbitrary
caller-supplied bytes. -/
@[expose] def cpiFrame (a : Nat → Nat) (ix : Nat) (b st : ByteArray) : ByteArray :=
  let packetBytes := writePacket (loadLE64 b (ix+16) 8) (loadLE64 b (ix+24) 8) st
  let rows := writeTable a b (writeHeader a packetBytes) transferRoles.zipIdx
  writeSigner (writeSeeds a rows)

/-- The generated transfer code reaches the C invocation with the exact
arguments, stack image, callee and input bytes, for all mapped records and
amounts. The environment, separately exercised in the SPL integration tests,
decides whether the transfer is accepted. -/
theorem transferChecked_requests (h : Layout r b st a ix)
    (hdec : loadLE64 b (ix+24) 8 = loadLE64 b (a 4+132) 1) :
    Requests (transferCheckedCode ++ tail) r b st
      (fun key regs stack => key = syscallInvokeSignedC ∧ Args regs ∧
        stack = cpiFrame a ix b st ∧ Layout regs b stack a ix) := by
  simp only [transferCheckedCode, List.append_assoc]
  refine packet_requests h hdec ?_
  intro _ _ hp
  refine header_requests hp ?_
  intro _ hh
  refine table_requests transferRoles.zipIdx hh (by decide) ?_
  intro _ _ ht
  refine seed_requests ht ?_
  intro _ hs
  refine invoke_requests hs ?_
  intro _ args hi
  exact ⟨rfl,args,rfl,hi⟩

end Aurora.Target.ChainPackage.TokenCpi
end
