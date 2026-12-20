module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.RateStrips

set_option autoImplicit false
public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude Aurora.Protocol.CustodyAndDreggFi

/-! The same opening backs lending, orders and market reserves. Only
free senior shares can be spent. Outstanding strips still count toward
issued supply and the lending margin calculation. -/

structure LendVault (m : Nat) where
  wallet : Account m
  senior : Fin m → ShareAmount
  junior : Fin m → ShareAmount
  strips : Fin m → Option StripLot

structure LendEpoch (m S : Nat) where
  before : SharePoolHeader m
  after : SharePoolHeader m
  cone : RiskCone m S
  slot : Nat
  expiry : Nat
  domain : Hash256

variable {m S : Nat}

namespace LendVault

@[expose] def seniorTotal (u : LendVault m) (a : Fin m) : Nat :=
  u.senior a + lockedShares (u.strips a)

@[expose] def fundedLong (u : LendVault m) (p : SharePoolHeader m) (a : Fin m) : Nat :=
  (p a).redeemCash false (u.senior a) + stripValue (p a).seniorIndex (u.strips a)

@[expose] def healthy (u : LendVault m) (e : LendEpoch m S) : Bool :=
  coneHealthy e.cone (fun a => u.wallet.collateral a + u.fundedLong e.after a)
    (fun a => (e.after a).repayCash (u.wallet.debt a)) 0

end LendVault

/-- Temporary view for spending senior shares, never a second balance. -/
@[expose] def LendVault.seniorView (u : LendVault m) (H : Compress) : Account m :=
  refresh H {u.wallet with cash := u.senior}

@[expose] def LendEpoch.marketOpen (e : LendEpoch m S) : Bool :=
  decide (e.slot < e.expiry ∧ ∀ a, e.before a = e.after a ∧
    (e.after a).solvent ∧ 0 < (e.after a).seniorIndex)

end Aurora.Protocol.DreggFiSpine

end
