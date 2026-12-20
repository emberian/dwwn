module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public section
namespace Aurora.Hardware

/-- The same domain IDs as on timeline intervals. -/
abbrev ClockDom := Nat

structure Wire (clk : ClockDom) (w : Nat) where
  bits : BitVec w
  deriving DecidableEq, Repr

namespace Wire
variable {src dst clk : ClockDom} {w u v : Nat}

/-- Combinational logic only combines signals in one clock domain. -/
def map₂ (f : BitVec w → BitVec u → BitVec v) (x : Wire clk w) (y : Wire clk u) :
    Wire clk v := ⟨f x.bits y.bits⟩

/-- Two registers local to the receiving clock. The source signal is sampled
only at the first register. Assumes a clean sample of a stable source word. -/
structure Sync2 (dst : ClockDom) (w : Nat) where
  first : Wire dst w
  second : Wire dst w

@[expose] def Sync2.tick (s : Sync2 dst w) (sample : Wire src w) : Sync2 dst w :=
  ⟨⟨sample.bits⟩, s.first⟩

theorem Sync2.latency (s : Sync2 dst w) (a b : Wire src w) :
    ((s.tick a).tick b).second.bits = a.bits := rfl

end Wire
end Aurora.Hardware
