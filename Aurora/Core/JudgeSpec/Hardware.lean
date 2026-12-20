module

public import Aurora.Hardware.Fabulous.BitstreamReadback
public import Aurora.Hardware.Physics.Slotboom

/-! The hardware registry is imported by the hardware layer. This keeps target
dependencies out of the core conversion checker. A dispatch request carries a
typed claim and its witness. The requested protocol version is checked separately. -/

public section
namespace Aurora.Core.Judge

open Aurora.Hardware

inductive HardwareRequest where
  | readback (claim : Fabulous.Claim) (rank : List Nat)
  | device (claim : Physics.Slotboom.Claim) (solution : Physics.Slotboom.Certificate)

namespace HardwareRequest

@[expose] def key : HardwareRequest → String
  | .readback .. => "fabulous-readback@1"
  | .device .. => Physics.devsimDd1dKey

@[expose] def accepts (m : ExecModel) (budget : Nat) (version : String)
    (r : HardwareRequest) : Bool :=
  version == r.key && match r with
    | .readback c order => match Fabulous.fabulousReadbackJudgeSpec.check m budget c order with
      | .ok => true
      | .refused _ => false
    | .device c s => match Physics.devsimDd1dJudgeSpec.check m budget c s with
      | .ok => true
      | .refused _ => false

/-- Soundness for the *submitted* witness, stronger than existence of some
accepted witness for this claim. -/
def Valid : HardwareRequest → Prop
  | .readback c order => Fabulous.ReadbackMeaning c order
  | .device c s => Physics.Slotboom.Realizes c s

theorem accepts_sound (m : ExecModel) (budget : Nat) (version : String)
    (r : HardwareRequest) (h : r.accepts m budget version = true) :
    version = r.key ∧ r.Valid := by
  unfold accepts at h
  obtain ⟨hv, hc⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨eq_of_beq hv, ?_⟩
  cases r with
  | readback c order =>
    change Fabulous.ReadbackMeaning c order
    apply Fabulous.verifyFabulousCone_sound
    refine (Fabulous.checkReadback_ok (m := m) (b := budget) |>.mp ?_).2
    dsimp only at hc
    split at hc
    · assumption
    · contradiction
  | device c s =>
    change Physics.Slotboom.Realizes c s
    apply Physics.Slotboom.check_sound (m := m) (b := budget)
    dsimp only at hc
    split at hc
    · assumption
    · contradiction

theorem crossed_version_rejected (c : Fabulous.Claim) (ns : List Nat)
    (m : ExecModel) (fuel : Nat) :
    accepts m fuel "devsim-dd1d@2" (.readback c ns) = false := rfl

end HardwareRequest
end Aurora.Core.Judge
