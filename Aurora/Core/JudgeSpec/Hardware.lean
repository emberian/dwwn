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

/-- Expected frame layout and CRC of its bit stream, supplied by the
receiver. CRC detects transmission errors. It does not establish the
circuit semantics, which require replay of the readback certificate. -/
structure FrameCheck where
  version : String
  layout : List Fabulous.Address
  crc : BitVec 64

@[expose] def acceptsReadback (m : ExecModel) (budget : Nat) (expected : FrameCheck)
    (c : Fabulous.Claim) (order : List Nat) : Bool :=
  decide (expected.layout = c.frame.toList.map Prod.fst) &&
  decide (expected.crc = Fabulous.crc64 (c.frame.toList.map Prod.snd)) &&
  accepts m budget expected.version (.readback c order)

theorem acceptsReadback_sound {m : ExecModel} {budget : Nat} {expected : FrameCheck}
    {c : Fabulous.Claim} {order : List Nat}
    (ok : acceptsReadback m budget expected c order = true) :
    expected.version = "fabulous-readback@1" ∧
    expected.layout = c.frame.toList.map Prod.fst ∧
    expected.crc = Fabulous.crc64 (c.frame.toList.map Prod.snd) ∧
    Fabulous.ReadbackMeaning c order := by
  simp only [acceptsReadback, Bool.and_eq_true, decide_eq_true_eq] at ok
  have replay := accepts_sound m budget expected.version (.readback c order) ok.2
  exact ⟨replay.1, ok.1.1, ok.1.2, replay.2⟩

theorem crossed_version_rejected (c : Fabulous.Claim) (ns : List Nat)
    (m : ExecModel) (fuel : Nat) :
    accepts m fuel "devsim-dd1d@2" (.readback c ns) = false := rfl

end HardwareRequest
end Aurora.Core.Judge
