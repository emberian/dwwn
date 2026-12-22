module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.PresSquares
public import Aurora.OS.Soonvar.Projection
public import Aurora.OS.Soonvar.LVarAndWheel
public import Aurora.OS.Soonvar.LVarSemantics
public import Aurora.OS.Soonvar.LVarPool
public import Aurora.OS.Soonvar.WheelTrace
public import Aurora.OS.Soonvar.SlotBridge
public import Aurora.OS.Soonvar.HostMembrane
public import Aurora.OS.Soonvar.HostExecution
public import Aurora.OS.OpenWorld.BranchRightsAndOpticCut

/-!
# Soonvars and the host membrane

* `Projection` combines causal read logging with a monotone lattice trigger.
* `LVarAndWheel` schedules the deadline, escrows the two stakes and checks
  openings. A frozen bound admits only subsumed puts. Callers must handle
  the error returned by `narrowLVar` and `narrowLVarBatch`.
* `LVarSemantics` implements incompatible threshold reads and callback
  quiescence. Its single-cell scheduling laws preserve each task's reply
  across both successful orders.
* `LVarPool` schedules any number of tasks over any number of cells. Pools
  of puts and reads are deterministic; with seals they are quasi-deterministic
  under two stated premises, each shown necessary by a closed pool.
* `WheelTrace` relates the hierarchical timer wheel to a set of deadlines. Over
  any sequence of schedules, cancels and ticks, a scheduled timer that is not
  cancelled wakes once, at its deadline.
* `SlotBridge` parks a typed resumption with exactly the generation used by
  the expiry token. `dispatchSoonvar` resumes on a fill and aborts on expiry.
* `OpenWorld` bounds branch previews, joins per-device spend and LVar
  updates within an allocation, delivers standing threshold callbacks,
  and parks a graded optic with a quorum manifest and an expiry exit.
* `HostMembrane` supplies the portal, authenticated gap replay and Mode B
  spent-set transition. `HostExecution` executes the four anchorcalls and
  checks Mode A spending and commitment updates against the host ledger.
-/
