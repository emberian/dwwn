module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.GuardedClock.Reactive

/-! # Replacing a reactive server behind a finite client -/

public section

namespace Aurora.Link

open Aurora.Core.GuardedClock

/-- A finite client can use any approximation of a refined server, even
when the client's linking budget differs from the observation horizon. -/
theorem linkBiCTree_of_coind {Ev Ans Wit R S T : Type}
    (client : BiCTree Ev Ans Wit R) (fuel horizon : Nat)
    {impl : ReactiveBiCTree Ev Ans Wit Unit S}
    {spec : ReactiveBiCTree Ev Ans Wit Unit T}
    (h : CoindRefinesBiCTree impl spec) :
    RefinesBiCTree (linkBiCTree fuel client ((toClockedBiCTree impl).atStage horizon))
      (linkBiCTree fuel client ((toClockedBiCTree spec).atStage horizon)) :=
  linkBiCTree_congr fuel (refinesBiCTree_refl client)
    (coindRefinesBiCTree_implies_refinesAtAllHorizons h horizon)

/-- Feed the first reply back as the next request. -/
@[expose] def twoRequests (n : Nat) : BiCTree Nat Nat Unit Nat :=
  .visOut n (fun answer => .visOut answer (fun result => .ret result))

private theorem twoReplies {n : Nat} {t : BiCTree Nat Nat Unit Nat}
    (h : RefinesBiCTree (.tau (.tau (.ret n))) t) :
    t = .tau (.tau (.ret n)) := by
  cases h with
  | tau first =>
    cases first with
    | tau second => cases second; rfl

/-- The server can change its phase convention without changing the
external trace. Two silent handshakes suffice and no oracle is consulted. -/
theorem alternating_link_trace (n extra : Nat) :
    linkBiCTree (extra + 3) (twoRequests n)
      ((toClockedBiCTree (alternatingServer true)).atStage (extra + 3)) =
      .tau (.tau (.ret (n + 3))) := by
  apply twoReplies
  exact linkBiCTree_of_coind (twoRequests n) (extra + 3) (extra + 3)
    (alternatingServer_refines false)

/-- Reactive client equivalent to `twoRequests n` at every horizon `≥ 3`. -/
@[expose] def twoRequestsReactive (n : Nat) :
    ReactiveBiCTree Nat Nat Unit Nat (Sum Nat (Sum Nat Nat)) where
  init := .inl n
  step
    | .inl req => .visOut req (fun ans => .inr (.inl ans))
    | .inr (.inl ans) => .visOut ans (fun res => .inr (.inr res))
    | .inr (.inr res) => .ret res

/-- The guarded fixpoint linker (`biCTree_gfix_link`) computes the same
two-handshake trace as `linkBiCTree` at every horizon `extra + 3`. -/
theorem alternating_gfix_link_trace (n extra : Nat) :
    (gfix (biCTreeContractiveMap
      (linkReactiveBiCTree (twoRequestsReactive n) (alternatingServer true)).step)).atStage
        (extra + 3) ((twoRequestsReactive n).init, (alternatingServer true).init) =
      .tau (.tau (.ret (n + 3))) := by
  rw [biCTree_gfix_link]
  exact alternating_link_trace n extra

/-- Distinguish exhaustion of the linker and of the server from a full
two-reply run. A dropped request would reach the external oracle. -/
@[expose] def alternatingLinkCheck : Bool :=
  let run := fun (phase : Bool) (fuel depth : Nat) =>
    execVoprBiCTree (fun _ => 99) () [] (linkBiCTree fuel (twoRequests 39)
      ((toClockedBiCTree (alternatingServer phase)).atStage depth))
  [false, true].all fun phase =>
    (run phase 2 3).isNone && (run phase 3 1).isNone && run phase 3 3 == some 42

end Aurora.Link

end
