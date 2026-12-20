/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
import Aurora.Protocol.DreggFi.PwlSettlement
import Aurora.Protocol.DreggFi.BasketSettlement
import Aurora.Protocol.DreggFi.Orbital
import Aurora.Protocol.DreggFi.Harberger
import Aurora.Protocol.DreggFi.CoveredDiscovery
import Aurora.Protocol.DreggFi.PropVault

/-! Read rows emitted by tools/superfluid_diffo.py. Only the wire format
lives here. Every decision, welfare value and state comes from the venue. -/

set_option autoImplicit false
open Aurora.Prelude Aurora.Protocol.DreggFiSpine Aurora.Protocol.CustodyAndDreggFi

private def response (ok : Bool) (welfare : Int) : List Int :=
  if ok then [1, welfare] else [0]

private def flowRow (settle : Bool) : List Nat → Option (List Int)
  | n :: den :: num :: fields => do
    guard (fields.length = if settle then 8*n+2 else 5*n)
    let book := fun i : Fin n =>
      let j := i.val * 5
      (⟨fields[j]! == 1, fields[j+1]!, fields[j+2]!, fields[j+3]!⟩ : PwlOrder)
    let c : PwlCert n := ⟨num, den, fun i => fields[i.val * 5 + 4]!⟩
    if settle then
      let w : PwlWindow 2 := ⟨0, 1, 0, fields[5*n]!, fields[5*n+1]!⟩
      let leg := fun (k : Nat) (i : Fin n) => fields[5*n+2+3*i.val+k]!
      let d : PwlDelivery n := ⟨leg 1, leg 2⟩
      if checkPwlDelivery w book c (leg 0) d then
        pure (1 :: (List.finRange n).flatMap fun i =>
          let credit := w.credit (book i) (leg 0 i) (d.units i) (d.cost i)
          [Int.ofNat (credit 0), Int.ofNat (credit 1)])
      else pure [0]
    else pure (response (checkFlowPwlCert book c) (flowPwlWelfare book c.den c.fill))
  | _ => none

private def rebalance {m n : Nat} (book : Fin n → BasketOrder m) (c : BasketCert m n) :
    List Int → Option (List Int)
  | slots :: signed :: cash => do
    guard (0 ≤ slots ∧ cash.length = n * (m+1) ∧ cash.all fun v => decide (0 ≤ v))
    let keys : ThreeKeyCustody := ⟨⟨0,0,0,0⟩,⟨1,0,0,0⟩,⟨2,0,0,0⟩⟩
    let sigs := fun i : Fin n => if i.val == 0 && signed == 0 then [keys.peerOrRecoveryKey]
      else [keys.ownerKey, keys.peerOrRecoveryKey]
    let wallet := fun i : Fin n =>
      let v : BonsaiVault := ⟨i.val.toUInt64,keys,default,default,0,0,0,default⟩
      refresh defaultCompress256 (⟨v,fun _ => 64,fun _ => 0,fun _ => 0,0,0,0⟩ : Account (m+1))
    let post := fun (i : Fin n) (a : Fin (m+1)) => cash[i.val*(m+1)+a.val]!.toNat
    match settleBasket defaultCompress256 slots.toNat wallet sigs book c post with
    | none => pure [0]
    | some z => pure (1 :: (List.finRange n).flatMap fun i =>
        (List.finRange (m+1)).map fun a => Int.ofNat ((z i).cash a))
  | _ => none

private def basketRow (settle : Bool) : List Int → Option (List Int)
  | n :: den :: size :: fields => do
    let m := size.toNat
    let count := m + n.toNat * (m + 4)
    guard (0 ≤ n ∧ 0 ≤ den ∧ 0 ≤ size ∧ fields.length = count + if settle then 2+n.toNat*(m+1) else 0)
    let index := fun i : Fin n.toNat => m + i.val * (m + 4)
    guard (∀ i, 0 ≤ fields[index i+m+1]! ∧ 0 ≤ fields[index i+m+2]! ∧ 0 ≤ fields[index i+m+3]!)
    let book := fun i : Fin n.toNat =>
      let j := index i
      (⟨fun a => fields[j+a.val]!, fields[j+m]!, fields[j+m+1]!.toNat,
        fields[j+m+2]!.toNat⟩ : BasketOrder m)
    let c : BasketCert m n.toNat :=
      ⟨den.toNat, fun a => fields[a.val]!, fun i => fields[index i+m+3]!.toNat⟩
    if settle then rebalance book c (fields.drop count)
    else pure (response (checkMultilateralKktCert book c) (basketWelfare book c.den c.fill))
  | _ => none

private def orbitalRow : List Nat → Option (List Int)
  | n :: r :: plane :: room :: bad :: high :: low :: v :: u :: i :: j :: fields => do
    guard (fields.length = 4 * n)
    if h : bad < n ∧ i < n ∧ j < n then
      let z : OrbitalIsolation n := ⟨r, plane, room, ⟨bad,h.1⟩, high, low⟩
      let inventory := fun (k : Nat) (i : Fin n) => fields[k*n + i.val]!
      let post := inventory 2
      let lot : OrbitalLot := ⟨1,v,u⟩
      let pair := orbitalPair z lot ⟨i,h.2.1⟩ ⟨j,h.2.2⟩
      let flags := [checkOrbitalSwap z (inventory 0) (inventory 1) post (inventory 3),
        checkOrbitalCap r plane post, checkOrbitalIsolated z post, checkOrbitalLot z lot]
      pure (flags.map (Int.ofNat ∘ Bool.toNat) ++ (List.finRange n).map (Int.ofNat ∘ pair))
    else none
  | _ => none

/-- Code zero means no manager. Bidders use codes 1 to 3. -/
private def manager : Nat → Option (Option (Fin 3))
  | 0 => some none
  | x+1 => if h : x < 3 then some (some ⟨x,h⟩) else none

private def actions : List Nat → Option (List (LeaseAction 3))
  | [] => some []
  | who :: rate :: slots :: signer :: buy :: sell :: rest => do
    let bid := (← manager who).map fun i => (⟨⟨i,rate⟩,slots⟩ : RentBid 3)
    let quote := (← manager signer).map fun i => (i,buy,sell)
    pure (⟨bid,quote⟩ :: (← actions rest))
  | _ => none

private def seat : Option (RentSeat 3) → List Nat
  | some x => [x.manager.val+1, x.rate]
  | none => [0, 0]

private def leaseRow : List Nat → Option (List Int)
  | delay :: a :: b :: c :: events => do
    let t : LeaseTerms := ⟨delay, 2, 10, 5, 100⟩
    let liquid := fun i : Fin 3 => if i.val == 0 then a else if i.val == 1 then b else c
    let z := runLease t (startLease t liquid 37) (← actions events)
    let balances := [z.lpAssets, z.fees.1, z.fees.2, z.liquid 0, z.liquid 1, z.liquid 2]
    let tail := seat (z.tailBid.map RentBid.seat) ++ [(z.tailBid.map RentBid.slots).getD 0]
    pure ((balances ++ z.plan.flatMap seat ++ tail).map Int.ofNat)
  | _ => none

private def segmentRow : List Nat → Option (List Int)
  | r :: s :: u :: v :: fields => do
    guard (fields.length = 9)
    let vec := fun (k : Nat) (i : Fin 3) => fields[3*k+i.val]!
    let anchor : OrbitalTick 3 := ⟨r, s, vec 1⟩
    let rim : OrbitalTick 3 := ⟨u, v, vec 2⟩
    let seg := checkOrbitalSegment ⟨r,s,u,v⟩ (vec 0) (vec 1) (vec 2)
    let stack := checkOrbitalStack anchor [anchor] [rim] fun i => vec 0 i + vec 1 i
    pure [Int.ofNat seg.toNat, Int.ofNat stack.toNat, Int.ofNat (orbitalSpread (vec 0))]
  | _ => none

private def swapRow : List Nat → Option (List Int)
  | [active, buy, x, y, pay, received, gross, out] =>
    let t : LeaseTerms := ⟨1, 2, 10, 5, 100⟩
    let s : LeaseState 3 := startLease t (fun _ => 100) 37
    let bid : Option (RentBid 3) := if active == 1 then some ⟨⟨0,3⟩,2⟩ else none
    let z := leaseStep t s bid (some (0,100,7))
    match leaseSwap z (buy == 1) x y pay received gross out with
    | none => some [0]
    | some f =>
      some ([1, f.poolIn, f.poolOut, f.clientIn, f.clientOut,
        f.manager.elim 0 (fun i => i.val+1), f.payout].map Int.ofNat)
  | _ => none

private def curves : List Int → Option (List (Discovery.Order 3 2))
  | [] => some []
  | a :: b :: tail => do
    pure (⟨fun i => if i.val == 0 then a else b, [1,2]⟩ :: (← curves tail))
  | _ => none

/-- Small functional fixture with nonzero noise and a standing LP sell order. -/
private def discoveryRow : List Int → Option (List Int)
  | qty :: fields => do
    let p : Discovery.Params := ⟨512,13,3,4,2,1⟩
    let s : Discovery.ModuleVec 2 2 := fun j t => if j.val == t.val then 1 else -1
    let a : Fin 3 → Discovery.ModuleVec 2 2 := fun j k t =>
      Int.ofNat (389 + j.val * 19 + k.val * 11 + t.val * 7)
    let e := fun (_ : Fin 3) (i : Fin 2) => if i.val == 0 then (1 : Int) else -1
    let key := Discovery.publicKey p s a e
    let offer : Discovery.Order 3 2 := ⟨fun i => if i.val == 0 then 0 else -qty, [0,2]⟩
    let lot : Escrow 2 := ⟨1, default, 0, qty.toNat, 8⟩
    let c : Discovery.Standing 2 2 2 := ⟨⟨lot,1,3,2⟩,1,Discovery.encrypt p key offer⟩
    let ws ← curves fields
    let xs := ws.map (Discovery.encrypt p key)
    if Discovery.checkBudget p 2 2 && Discovery.checkErrors p e &&
        decide (xs.length + 1 ≤ p.capacity) &&
        Discovery.checkSubmission p key c.fixed (c.order offer.coins) &&
        (ws.zip xs).all (fun z => Discovery.checkSubmission p key z.2 z.1) then
      let decoded := Discovery.decode p s (Discovery.evaluate p c xs)
      pure [1,decoded 0,decoded 1]
    else pure [0]
  | _ => none

private def propRow : List Nat → Option (List Int)
  | [qty, paid, stress, anchor, peer, withdraw] =>
    let H := defaultCompress256
    let x := mandateLeaf H (0 : Fin 2)
    let y := mandateLeaf H (1 : Fin 2)
    let policy : PropAmmMandate 2 := ⟨⟨H x y,30,100,1000,5,withdraw == 1⟩,0,2,stress⟩
    let vertex : StressVertex 2 := ⟨fun i => if i.val = 0 then 1 else 0,fun _ => 1,
      fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩
    let frame : PropFrame 2 1 := ⟨2,fun _ => ⟨100,0,100,0,0,ray,1,1⟩,
      fun _ => 1,⟨fun _ => vertex⟩⟩
    let wallet := fun (id : UInt64) (a b : Nat) =>
      let v : BonsaiVault := ⟨id,⟨⟨0,0,0,0⟩,⟨id,0,0,0⟩,⟨4,0,0,0⟩⟩,
        mandateDigest H policy.base,default,0,0,0,default⟩
      refresh H (⟨v,fun i => if i.val = 0 then a else b,fun _ => 0,fun _ => 0,
        0,0,0⟩ : Account 2)
    let sign := fun id : UInt64 => ([⟨0,0,0,0⟩,⟨id,0,0,0⟩] : List Hash256)
    let s : PropVault 2 := ⟨wallet 1 0 0,policy,[]⟩
    let order : PropOrder 2 := ⟨⟨0,1,qty,paid,[⟨y,true⟩],[⟨x,false⟩]⟩,⟨anchor,1,1,100⟩⟩
    match propDeposit H 1 s (wallet 2 100 0) (sign 1) (sign 2) 100 with
    | none => some [0]
    | some (funded,lp) =>
      let ms := if peer == 1 then sign 4 else sign 0
      match propSwap H frame funded (wallet 3 0 30) ms (sign 3) order with
      | none => some [0]
      | some (pool,taker) =>
        match propRedeem H 5 pool lp (sign 1) (sign 2) [] [] ⟨2,⟨2,0,0,0⟩,100⟩ with
        | none => some [0]
        | some (z,u) =>
          some ([1,u.cash 0,u.cash 1,taker.cash 0,taker.cash 1,z.supply].map Int.ofNat)
  | _ => none

private def decode : List String → Option (List Int)
  | "basket" :: fields => fields.mapM String.toInt? >>= basketRow false
  | "rebalance" :: fields => fields.mapM String.toInt? >>= basketRow true
  | "flow" :: fields => fields.mapM String.toNat? >>= flowRow false
  | "delivery" :: fields => fields.mapM String.toNat? >>= flowRow true
  | "orbital" :: fields => fields.mapM String.toNat? >>= orbitalRow
  | "lease" :: fields => fields.mapM String.toNat? >>= leaseRow
  | "segment" :: fields => fields.mapM String.toNat? >>= segmentRow
  | "swap" :: fields => fields.mapM String.toNat? >>= swapRow
  | "discovery" :: fields => fields.mapM String.toInt? >>= discoveryRow
  | "prop" :: fields => fields.mapM String.toNat? >>= propRow
  | _ => none

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some out := decode (line.trimAscii.toString.splitOn " ")
      | throw (IO.userError s!"Malformed row {line}")
    IO.println (String.intercalate " " (out.map toString))
