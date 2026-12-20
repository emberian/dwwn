module

public import Aurora.Hardware.Physics.QInterval
public import Aurora.Hardware.Physics.Taylor
public import Aurora.Hardware.Physics.Slotboom

/-! Power loss protection at the storage/plant boundary. All units are SI.
The checker compares the worst demand against the least recoverable energy,
including the time to zeroize after the force-unit-access operation. -/

public section
namespace Aurora.Hardware.Physics

structure HoldUp (α : Type) where
  capacitance : α
  initialV : α
  minimumV : α
  drainW : α
  fua : α
  zeroize : α
  deriving Repr, DecidableEq

namespace HoldUp

@[expose] def stored {α : Type} [Mul α] [Sub α] (p : HoldUp α) (half : α) : α :=
  half * p.capacitance * (p.initialV * p.initialV - p.minimumV * p.minimumV)

@[expose] def required {α : Type} [Mul α] [Add α] (p : HoldUp α) : α :=
  p.drainW * (p.fua + p.zeroize)

structure Covers (b : HoldUp QInterval) (p : HoldUp Rat) : Prop where
  cap : b.capacitance.Contains p.capacitance
  initial : b.initialV.Contains p.initialV
  minimum : b.minimumV.Contains p.minimumV
  power : b.drainW.Contains p.drainW
  fua : b.fua.Contains p.fua
  zero : b.zeroize.Contains p.zeroize

@[expose] def point (p : HoldUp Rat) : HoldUp QInterval :=
  ⟨.point p.capacitance, .point p.initialV, .point p.minimumV,
   .point p.drainW, .point p.fua, .point p.zeroize⟩

theorem covers_point (p : HoldUp Rat) : p.point.Covers p :=
  ⟨QInterval.contains_point _, QInterval.contains_point _, QInterval.contains_point _,
   QInterval.contains_point _, QInterval.contains_point _, QInterval.contains_point _⟩

/-- Reject empty process ranges, reversed thresholds and negative durations. -/
@[expose] def checkPlp (b : HoldUp QInterval) : Bool :=
  [b.capacitance, b.initialV, b.minimumV, b.drainW, b.fua, b.zeroize].all
    (fun i => decide (0 ≤ i.lo ∧ i.lo ≤ i.hi)) &&
  decide (0 < b.capacitance.lo ∧ b.minimumV.hi < b.initialV.lo ∧
    b.required.hi ≤ (b.stored (.point (1/2))).lo)

theorem checkPlp_sound (b : HoldUp QInterval) (p : HoldUp Rat)
    (hp : b.Covers p) (h : checkPlp b = true) :
    p.drainW * (p.fua + p.zeroize) ≤
      (1/2) * p.capacitance * (p.initialV * p.initialV - p.minimumV * p.minimumV) := by
  have hed := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  have hd := hp.power.mul (hp.fua.add hp.zero)
  have hs := ((QInterval.contains_point (1/2)).mul hp.cap).mul
    ((hp.initial.mul hp.initial).sub (hp.minimum.mul hp.minimum))
  exact Rat.le_trans hd.2 (Rat.le_trans hed.2.2 hs.1)

theorem undersized_rejected (b : HoldUp QInterval) (p : HoldUp Rat)
    (hp : b.Covers p) (h : p.stored (1/2) < p.required) :
    checkPlp b = false := by
  cases e : checkPlp b with
  | false => rfl
  | true => exact False.elim ((Rat.not_le.mpr h) (checkPlp_sound b p hp e))

/-- A 12 V rail dropping to 8 V gives exactly 40 mJ at 1 mF.
The same load needs 40 mJ. Losing one microfarad crosses the boundary. -/
@[expose] def rail (c : Rat) : HoldUp Rat := ⟨c, 12, 8, 10, 3/1000, 1/1000⟩

/-- Qualification over a range includes the least-energy part at
the demand boundary, as well as larger production capacitances. -/
def qualifiedRail : HoldUp QInterval :=
  { (rail (1/1000)).point with capacitance := ⟨1/1000, 11/10000⟩ }

theorem rail_boundary_covered :
    qualifiedRail.Covers (rail (1/1000)) ∧ checkPlp qualifiedRail = true := by
  constructor
  · constructor <;> decide +kernel
  · decide +kernel

theorem one_microfarad_short :
    checkPlp (rail (1/1000)).point = true ∧
    checkPlp (rail (999/1000000)).point = false := by
  constructor
  · decide +kernel
  · apply undersized_rejected _ _ (covers_point _)
    decide +kernel

end HoldUp
end Aurora.Hardware.Physics
