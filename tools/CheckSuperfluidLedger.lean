/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
import Aurora.Protocol.DreggFiSpine

/-! Start at the authenticated-order boundary. Exercise admission debits,
credit root replacement, settlement and the mutually exclusive expiry path.
Transaction signature verification belongs to the custody adapter. -/

open Aurora.Prelude Aurora.Protocol.CustodyAndDreggFi Aurora.Protocol.DreggFiSpine

private def exercise : Option Bool := do
  let H := defaultCompress256
  let keys : ThreeKeyCustody := ⟨⟨1,0,0,0⟩,⟨2,0,0,0⟩,⟨3,0,0,0⟩⟩
  let signer := [keys.ownerKey,keys.peerOrRecoveryKey]
  let wallet := fun (id : UInt64) =>
    let vault : BonsaiVault := ⟨id,keys,default,default,0,0,0,default⟩
    refresh H (⟨vault,fun _ => 0,fun _ => 0,fun _ => 0,0,0,0⟩ : Account 2)
  let owner := fun id => (⟨wallet id,fun _ => 40,fun _ => 0,fun _ => none⟩ : LendVault 2)
  let book := fun i : Fin 2 => if i.val = 0 then (⟨true,4,1,4⟩ : PwlOrder) else ⟨false,3,1,4⟩
  let w : PwlWindow 2 := ⟨0,1,1,4,5⟩
  let c : PwlCert 2 := ⟨11,2,fun _ => 5⟩
  let delivery : PwlDelivery 2 := ⟨fun _ => 10, fun _ => 11⟩
  let mark : StressVertex 2 := ⟨fun _ => 1,fun _ => 1,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩
  let pool : SharePoolHeader 2 := fun _ => ⟨75,25,100,0,0,ray,ray,ray⟩
  let epoch : LendEpoch 2 1 := ⟨pool,pool,⟨fun _ => mark⟩,0,10,default⟩
  let (bid,buy) ← fundSeniorPwl H epoch (owner 7) w (book 0) 6 26 signer
  let (ask,sell) ← fundSeniorPwl H epoch (owner 8) w (book 1) 6 16 signer
  let holders := fun i : Fin 2 => if i.val = 0 then bid else ask
  let locks := fun i : Fin 2 => if i.val = 0 then buy else sell
  let root := fun i => seniorOrderRoot epoch.domain (holders i) w (book i) (locks i)
  let index : VaultIndex := fun id =>
    if id = 7 then some (root 0) else if id = 8 then some (root 1) else none
  let bank : ShareLedger 2 := ⟨pool,index,epoch.domain,fun _ => 0,fun _ => 0,keys⟩
  let s : SharedLedger 2 2 1 := ⟨beginLaunch (fun i => wallet (20 + i.val.toUInt64)),bank,fun _ => none⟩
  let run := fun ledger now bills =>
    proposeSeniorPwl ledger {epoch with slot := now} holders w book locks c bills
  let (z,v) ← run s 5 delivery
  let auth : VenueAuthority := ⟨epoch.domain, keys.programPda, default, default, 0⟩
  let unsigned := commitSeniorPwl auth 0 5 ByteArray.empty s {epoch with slot := 5}
    holders w book locks c delivery
  let expire := fun bank now => expireSeniorOrder bank now bid w (book 0) buy
  let (expired,x) ← expire bank 6
  return decide ((v 0).senior 0 = 50 ∧ (v 0).senior 1 = 29 ∧
    (v 1).senior 0 = 30 ∧ (v 1).senior 1 = 51 ∧ x.senior 1 = 40 ∧
    z.credit.roots 7 = some ((v 0).digest H) ∧ z.credit.roots 8 = some ((v 1).digest H)) &&
    unsigned.isNone && (run s 4 delivery).isNone && (run s 6 delivery).isNone &&
    (run s 5 {delivery with cost := fun _ => 10}).isNone &&
    (run z 5 delivery).isNone && (expire z.credit 6).isNone &&
    (expire bank 5).isNone && (expire expired 6).isNone &&
    (run {s with credit := expired} 5 delivery).isNone

def main : IO Unit := do
  unless exercise == some true do throw (IO.userError "senior Flow ledger mismatch")
  IO.println "Senior Flow debits, deliveries, expiry and replay checks passed."
