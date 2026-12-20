module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.DarkVenues

set_option autoImplicit false

public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude
open Aurora.Protocol.CustodyAndDreggFi
open Aurora.Proof.LatticeBackends

/-- The holder of one of a thousand units can take only two payment units
from the 2100-unit reserve. The issuer supplies no signature. -/
theorem launch_funded_witness (H : Compress) :
    let t : LaunchTerms 2 3 := ⟨0,1,0,8,2,3,4,6,1000,100⟩
    let a : Hash256 := ⟨1,0,0,0⟩
    let b : Hash256 := ⟨2,0,0,0⟩
    let c : Hash256 := ⟨3,0,0,0⟩
    let owner := fun i : Fin 3 =>
      let v : BonsaiVault := ⟨i.val.toUInt64, ⟨a,if i.val = 1 then b else default,c⟩,
        default,default,0,0,0,default⟩
      let units := if i.val = 0 then 0 else if i.val = 1 then 1 else 999
      refresh H (⟨v, fun j => if j.val = 0 then units else 0,
        fun _ => 0, fun _ => 0, 0, 0, 0⟩ : Account 2)
    let s : LaunchState 2 3 := ⟨owner, fun _ => none, 1000,true,0,2100⟩
    let z := (redeemLaunch H t s 1 1 [a,b]).getD s
    z.reserve = 2098 ∧ z.supply = 999 ∧ (z.wallets 1).cash 0 = 0 ∧
      (z.wallets 1).cash 1 = 2 ∧ (z.wallets 2).cash 0 = 999 := by
  intro t a b c owner s z
  have valid : (s.wallets 1).vault.custody.valid = true := by
    rw [ThreeKeyCustody.valid, decide_eq_true_eq]
    exact ⟨fun e => absurd (congrArg Hash256.w0 e) (by decide : (1 : UInt64) ≠ 2),
      fun e => absurd (congrArg Hash256.w0 e) (by decide : (1 : UInt64) ≠ 3),
      fun e => absurd (congrArg Hash256.w0 e) (by decide : (2 : UInt64) ≠ 3)⟩
  have auth : ownerAuthorized H (s.wallets 1) [a,b] = true := by
    rw [ownerAuthorized, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨accountOk_refresh _ _,?_⟩, List.mem_cons_of_mem _ List.mem_cons_self⟩
    rw [ThreeKeyCustody.authorizes, valid, Bool.true_and, decide_eq_true_eq]
    exact .inr ⟨List.mem_cons_self,.inl (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  unfold z redeemLaunch
  dsimp only
  rw [ite_eq_left]
  · dsimp only [Option.getD_some]
    simp only [refresh, addAt, subAt, ↓reduceIte, t, s, owner,
      LaunchState.supply, floorQuote]
    exact ⟨True.intro,True.intro,rfl,rfl,rfl⟩
  · exact ⟨rfl, show (0 : Fin 2) ≠ 1 by decide, by decide, show 1 ≤ 1000 by decide,
      Nat.le_refl 1,auth⟩

/-- Even a malformed, completely opaque issuer commitment is refundable.
This path only returns the signed seed. It cannot create inventory. -/
theorem launch_expired_issuer_no_phantom (H : Compress) :
    let t : LaunchTerms 2 1 := ⟨0,1,0,1,2,3,4,6,1000,100⟩
    let v : BonsaiVault := ⟨0, ⟨default,default,default⟩, default,default,0,0,0,default⟩
    let a : Account 2 := refresh H ⟨v,fun _ => 0,fun _ => 0,fun _ => 0,0,0,0⟩
    let s : LaunchState 2 1 := ⟨fun _ => a,fun _ => some (default,100),0,false,0,0⟩
    (reclaimLaunchEscrow H t 4 s 0).map (fun z =>
      (z.minted, (z.wallets 0).cash 0, (z.wallets 0).cash 1, z.locks 0)) = some (0,0,100,none) := by
  intro t v a s
  unfold reclaimLaunchEscrow
  rw [ite_eq_left]
  · rfl
  · exact ⟨rfl,rfl,rfl,show (0 : Fin 2) ≠ 1 by decide,accountOk_refresh _ _⟩

/-- An accepted sale releases exactly the quoted goods and returns the
unused part of a padded budget to each buyer at the unique clearing tick. -/
theorem clearLaunch_buyer_exact {m n : Nat} {H : Compress} {t : LaunchTerms m n}
    {s z : LaunchState m n} {now : Nat} {o : Fin n → FlowOrder} {salts : Fin n → Hash256}
    {c : TwoTickCert} {f : Fin n → Nat} (ok : clearLaunch H t now s o salts c f = some z)
    (i : Fin n) (bid : i ≠ t.issuer) :
    (z.wallets i).cash t.good = (s.wallets i).cash t.good + f i ∧
    (z.wallets i).cash t.payment + f i * c.priceTick =
      (s.wallets i).cash t.payment + s.budget i := by
  unfold clearLaunch at ok
  split at ok
  · next h =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,sep,all⟩ := h
    have paid := (all i).2.2.2.2.2 bid
    cases ok
    simp only [creditLaunch, refresh, addAt, ite_eq_right bid, sep, Ne.symm sep,
      ↓reduceIte, Nat.add_assoc, Nat.sub_add_cancel paid, and_self]
  · cases ok

end Aurora.Protocol.DreggFiSpine

end
