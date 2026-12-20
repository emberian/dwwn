module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Testing.ChameleanGen.Json
public import Aurora.Protocol.DreggFiSpine
public import Aurora.Protocol.DreggFi.Receipts
public import Aurora.Protocol.Custody.AttributedFault

public section

namespace Aurora.Testing.ChameleanGen

/-! ## Batched DreggFi differential rows (tools/dreggfi_diffo.py) -/

section
open Aurora.Prelude
open Aurora.Protocol.DreggFiSpine Aurora.Protocol.CustodyAndDreggFi

private def decodeFlows : List Nat → Option (List (FlowOrder × Nat))
  | [] => some []
  | key :: buy :: tick :: qty :: rate :: fill :: rest => do
    guard (key < 2^64 ∧ buy ≤ 1)
    let order : FlowOrder := ⟨⟨tick, qty, buy == 1, UInt64.ofNat key, 0⟩, rate⟩
    pure ((order, fill) :: (← decodeFlows rest))
  | _ => none

private def dreggPair (x y : Nat) (i : Fin 2) : Nat := if i.val == 0 then x else y

private def dreggKey (i : Nat) : Aurora.Prelude.Hash256 := ⟨UInt64.ofNat i, 0, 0, 0⟩

private def dreggVault : BonsaiVault :=
  ⟨1, ⟨dreggKey 0, dreggKey 1, dreggKey 2⟩, dreggKey 0, dreggKey 0, 0, 0, 0, dreggKey 1⟩

private def dreggBit (b : Bool) : Nat := if b then 1 else 0

/-- Full-width committed receiver with a deterministic matrix fixture. The
public check sees only the two commitments and aggregate mask. An altered
aggregate must be refused. Local range checking precedes commitment. -/
private def committedBalanceSmoke : Bool :=
  let A : Aurora.Proof.LatticeBackends.ModuleSisMatrix 2 (2+2) 256 :=
    ⟨fun i j t => ((i.val+1)*(j.val+2) + t.val : Nat)⟩
  let l : BdlopLeg 2 2 256 :=
    (fun a => if a.val = 0 then (flowCap : Int) else -3,
      fun j t => if t.val = j.val then 1 else 0)
  let r : BdlopLeg 2 2 256 :=
    (fun a => -l.1 a, fun _ t => if t.val = 3 then -1 else 0)
  let cs := [l,r].map (commitLeg A)
  let mask := sumBlind [l,r]
  let zero := fun _ : Fin 2 => (0 : Int)
  [l,r].all (shortLeg 1) &&
    checkBdlopAggregate A 1 cs zero mask &&
    !checkBdlopAggregate A 1 cs zero (fun _ _ => 0) &&
    !checkBdlopAggregate A 1 cs (fun _ : Fin 2 => (1 : Int)) mask &&
    !checkBdlopAggregate A 1 [fun _ _ => (qBdlop : Int)] zero (fun _ _ => 0) &&
    !shortLeg 1 (((fun _ => (flowCap : Int)+1), l.2) : BdlopLeg 2 2 256)

/-- Test signed arithmetic and the inclusive 48-bit range boundary in
a small shape. This relation is never used to accept a public packet. -/
private def dreggBalance : List Int → Option (List Nat)
  | [b, x, y, r, x', y', r'] => do
    guard (0 ≤ b)
    let A : Aurora.Proof.LatticeBackends.ModuleSisMatrix 2 (2 + 1) 1 :=
      ⟨fun i j _ => if j.val == 2 then Int.ofNat (2 + i.val)
        else if i.val == j.val then 1 else 0⟩
    let leg := fun (u v w : Int) =>
      (fun i : Fin 2 => if i.val == 0 then u else v, fun (_ : Fin 1) (_ : Fin 1) => w)
    pure [dreggBit (checkBdlopOpening (m := 2) (n := 1) A b.toNat [leg x y r, leg x' y' r'])]
  | _ => none

private def dreggFour (a b c d : Nat) (i : Fin 4) : Nat :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private def decodeAtoms : List Nat → Option (List (Fin 3 × Nat))
  | [] => some []
  | t :: w :: rest => do
    if h : t < 3 then pure ((⟨t, h⟩, w) :: (← decodeAtoms rest)) else none
  | _ => none

/-- Opening arithmetic for the tiny differential matrix. The public verifier
separately enforces production dimensions. No reserve signature is supplied. -/
private def lendCase (c debt qty tick slack now : Nat) : List Nat :=
  let h := Aurora.Prelude.defaultCompress256
  let a : Aurora.Proof.LatticeBackends.ModuleSisMatrix 2 (2+1) 1 :=
    ⟨fun i j _ => if j.val == 2 then Int.ofNat (2 + i.val)
      else if i.val == j.val then 1 else 0⟩
  let wallet := fun (id cash posted loan : Nat) =>
    let vault := {dreggVault with vaultId := UInt64.ofNat id}
    refresh h (⟨vault, dreggPair 0 cash, dreggPair posted 0, dreggPair 0 loan, 0,0,0⟩ : Account 2)
  let pool : LendPool 2 2 :=
    ⟨fun i => if i.val = 0 then wallet 0 0 c debt else wallet 1 12 0 0, wallet 2 6 0 0⟩
  let sell := closeLimit c
  let book := fun i : Fin 2 => if i.val = 0 then (⟨⟨tick,sell,false,0,0⟩,sell⟩ : FlowOrder)
    else ⟨⟨3,qty,true,1,0⟩,qty⟩
  let p := scanTwoTick 1 4 book
  let b : Liquidation 2 2 := ⟨0,1,1,4,book,p,priorityFill 1 book p⟩
  let keys := fun i : Fin 2 => [dreggKey 0, dreggKey (if i.val = 0 then 2 else 1)]
  let op : LendStep 2 2 1 1 :=
    ⟨⟨fun _ => 1, fun _ => 5000, now, 3⟩, .liquidate b, keys, [],
      dreggPair 0 slack, fun _ _ _ => 1, fun _ _ _ => -1⟩
  let valid := checkLendOpeningRelation h a 1 pool op
  let z := if valid then (lendProposal h pool op).2 else pool
  [dreggBit valid, (z.users 0).collateral 0, (z.users 0).debt 1,
    (z.users 0).cash 1, (z.users 1).cash 0, (z.users 1).cash 1, z.reserve.cash 1]

private def offsetCase (posted debt : Nat) : List Nat :=
  let h := Aurora.Prelude.defaultCompress256
  let a : Aurora.Proof.LatticeBackends.ModuleSisMatrix 2 (1+1) 1 :=
    ⟨fun i j _ => if i.val = j.val then 1 else 2⟩
  let wallet := fun (id : UInt64) (cash collateral loan : Nat) =>
    refresh h (⟨{dreggVault with vaultId := id}, fun _ => cash, fun _ => collateral,
      fun _ => loan, 0,0,0⟩ : Account 1)
  let pool : LendPool 1 1 := ⟨fun _ => wallet 0 0 posted debt, wallet 1 debt 0 0⟩
  let op : LendStep 1 1 1 1 :=
    ⟨⟨fun _ => 1, fun _ => 7000, 1, 3⟩, .offset 0 0, fun _ => [], [],
      fun _ => 2 * min posted debt, fun _ _ _ => 1, fun _ _ _ => -1⟩
  let valid := checkLendOpeningRelation h a 1 pool op
  let z := if valid then (lendProposal h pool op).2 else pool
  [dreggBit valid, (z.users 0).collateral 0, (z.users 0).debt 0,
    (z.users 0).cash 0, z.reserve.cash 0]

/-- Same uniform price on both sides. The operator submits a syntactically
clearable certificate, exercising the seller-side policy independently. -/
private def foreclosureCase (posted debt mark ask qty role : Nat) : List Nat :=
  let h := Aurora.Prelude.defaultCompress256
  let wallet := fun (id : UInt64) (cash collateral loan : Nat) =>
    refresh h (⟨{dreggVault with vaultId := id}, dreggPair 0 cash, dreggPair collateral 0,
      dreggPair 0 loan, 0,0,0⟩ : Account 2)
  let pool : LendPool 2 2 := ⟨fun i => if i.val = 0 then wallet 0 0 posted debt
    else wallet 1 (qty * ask) 0 0, wallet 2 debt 0 0⟩
  let book := fun i : Fin 2 => (⟨⟨ask,qty,i.val == 1,UInt64.ofNat i.val,0⟩,qty⟩ : FlowOrder)
  let b : Liquidation 2 2 := ⟨0,1,1,ask+1,book,⟨ask,ask,qty,ask+1⟩,fun _ => qty⟩
  let keys := fun i : Fin 2 => if i.val = 0 then [dreggKey 0,dreggKey role]
    else [dreggKey 0,dreggKey 1]
  let marks : RiskMarks 2 := ⟨dreggPair mark 1,fun _ => 8000,1,2⟩
  [dreggBit (checkLiquidation h pool marks keys b)]

private def dreggRow : String → List Nat → Option (List Nat)
  | "crt", [] => some [p61First, p61Second, qBdlop]
  | "offset", [c, d] => some (offsetCase c d)
  | "foreclosure", [c, d, mark, ask, qty, role] => some (foreclosureCase c d mark ask qty role)
  | "lend", [c, d, q, p, slack, now] => some (lendCase c d q p slack now)
  | "auction", slots :: grid :: price :: refTick :: volume :: size :: orders => do
    let rows ← decodeFlows orders
    let cert : TwoTickCert := ⟨price, refTick, volume, size⟩
    let book := fun i : Fin rows.length => (rows.get i).1
    let fills := fun i : Fin rows.length => (rows.get i).2
    if checkTwoTickClearing slots grid book cert fills then
      pure (1 :: rows.flatMap fun (o, f) =>
        let before := reserveFlow o
        let after := issueFlow cert o f
        [before.1, before.2, after.1, after.2])
    else pure [0]
  | "liquidation", [c, c', d, d', p, p', w, w'] =>
    some [dreggBit (liquidationEligible (dreggPair c c') (dreggPair d d')
      (dreggPair p p') (dreggPair w w'))]
  | "expiry", [now, expiry] =>
    some [dreggBit (settleOpen now expiry), dreggBit (refundOpen now expiry)]
  | "mandate", [now, outQty, inQty, used, peak, withdraw, pathOk, bound] =>
    let h := Aurora.Prelude.defaultCompress256
    let a := mandateLeaf h (0 : Fin 2)
    let b := mandateLeaf h (1 : Fin 2)
    let spec : MandateSpec := ⟨h a b, 10, 2000, 2500, 3, withdraw == 1⟩
    let md := if bound == 1 then mandateDigest h spec else dreggKey 0
    let vault := { dreggVault with mandateDigest := md }
    let s : Account 2 := ⟨vault, dreggPair 4 2, dreggPair 1 0, dreggPair 0 1, 1, used, peak⟩
    let q : MandateQuote 2 := ⟨0, 1, outQty, inQty, [⟨b, pathOk == 1⟩], [⟨a, false⟩]⟩
    some [dreggBit (checkMandate h now (dreggPair 2 1) spec s q)]
  | "custody", p :: owner :: peer :: signers => do
    guard ((p :: owner :: peer :: signers).all fun k => decide (k < 2^64))
    let keys : ThreeKeyCustody := ⟨dreggKey p, dreggKey owner, dreggKey peer⟩
    pure [dreggBit (keys.authorizes (signers.map dreggKey))]
  | "window", [op, cursor, bitmap, arg] => do
    guard (cursor < 2^64 ∧ bitmap < 2^64 ∧ op ≤ 1)
    let vault := { dreggVault with
      mmrCursor := UInt64.ofNat cursor, spentWindowBitmap := UInt64.ofNat bitmap }
    match (if op == 0 then vault.mark arg else vault.prune arg) with
    | none => pure [0]
    | some v => pure [1, v.mmrCursor.toNat, v.spentWindowBitmap.toNat]
  | "spline", [a, b, c, d, grid, t, actual, target, deposit] =>
    if h : t < grid + 1 then
      let claims := dreggFour a b c d
      let weights := cubicBSpline grid ⟨t, h⟩
      let paid := conditionalSettlement claims weights actual target deposit
      some [dreggBit (actual == target && payoutScale weights != 0), paid.1, paid.2, requiredActive claims,
        requiredResolved claims weights, weights 0, weights 1, weights 2, weights 3]
    else none
  | "price", a :: b :: c :: d :: raw => do
    let atoms ← decodeAtoms raw
    pure [dreggBit (checkFutarchyPrice (cubicBSpline 2) 8 (dreggFour a b c d) atoms)]
  | "fault", [principal, tab, bond, signer, independent, mismatch] =>
    let auth : FaultAuthority := ⟨default, 0, fun solver payload sig =>
      solver == 1 && payload == .scan default 1 [4,5] (9 + mismatch) && sig == [7]⟩
    match settleAttributedFault Aurora.Prelude.defaultCompress256 auth
        ⟨1, UInt64.ofNat (1 + independent), .scanColumnFault (UInt64.ofNat signer) [4,5]
          (9 + mismatch) [7], principal, tab, bond⟩ with
    | none => some [0]
    | some r => some [1, r.victimRecovered, r.victimPrincipalLoss, r.remainingTab, r.remainingBond]
  | _, _ => none

private def vaultIntegration : Bool := Id.run do
  let H := defaultCompress256
  let owner : Hash256 := ⟨1,2,3,4⟩
  let peer : Hash256 := ⟨2,3,4,5⟩
  let pda : Hash256 := ⟨3,4,5,6⟩
  let key : Hash256 := ⟨4,5,6,7⟩
  let v : BonsaiVault := ⟨7, ⟨pda,owner,peer⟩, owner, peer, 0, 0, 0, key⟩
  let r : MmrReceipt := ⟨7, 13, ⟨pda, 9, pool5Owner H key, peer⟩⟩
  let s := [owner, peer]
  let mut ps : MmrFrontier := []
  for i in List.range 20 do
    let prev := mmrRoot H ps
    let next := mmrCarry H (mmrLeaf H r i) ps
    let root := mmrRoot H next
    let path := mmrFreshPath ps
    if appendMmrReceipt H prev ps r != some root then return false
    if !checkMmrReceipt H root next r i path then return false
    if checkMmrReceipt H root next {r with vaultId := 8} i path then return false
    if checkMmrReceipt H root next r (i+1) path then return false
    if (scanMmrReceipt H root next v [pda,pda] r i path key).isSome then return false
    if (scanMmrReceipt H root next v s r i path owner).isSome then return false
    if (tachyonExit H root next v s r i path key ⟨13,[]⟩ 14).isSome then return false
    let old := commitBonsaiVault H v
    let waive := waiveMmrReceipt H old root next v
    let cm := pool5Commit H r.note
    if (waive [pda,peer] 13 i path cm).isSome then return false
    if (waive [owner] 13 i path cm).isSome then return false
    if (waive s 13 i path owner).isSome then return false
    if (waive s 14 i path cm).isSome then return false
    let some waived := waive s 13 i path cm | return false
    if waived.portfolioDigest != v.portfolioDigest then return false
    if (exitCurrentVault H (commitBonsaiVault H waived) root next waived s r i path key ⟨12,[]⟩ 13).isSome then return false
    if (exitCurrentVault H peer root next v s r i path key ⟨12,[]⟩ 13).isSome then return false
    let some (v', w', note) := exitCurrentVault H old root next v s r i path key ⟨12,[]⟩ 13 | return false
    if note != r.note || w'.epoch != 13 || w'.exits.length != 1 then return false
    if (scanMmrReceipt H root next v' s r i path key).isSome then return false
    if (tachyonExit H root next v s r i path key w' 13).isSome then return false
    if commitBonsaiVault H v == commitBonsaiVault H v' then return false
    ps := next
  -- One entire window for unrelated recipients, followed by our first credit.
  -- Proof construction uses only the public leaf header, never a foreign note.
  let hdr := fun i : Nat => (⟨UInt64.ofNat (100+i),13,H pda ⟨i.toUInt64,0,0,0⟩⟩ : PublicMmrHeader)
  let leaves := (List.range 64).map fun i =>
    sealedMmrLeaf H (hdr i).recipientTag (hdr i).epoch i (hdr i).noteCommit
  let peaks := leaves.foldl (fun acc leaf => mmrCarry H leaf acc) []
  let log := mmrCarry H (mmrLeaf H r 64) peaks
  let root := mmrRoot H log
  let mut nodes := leaves
  let mut layers := []
  for _ in List.range 6 do
    let row := nodes
    layers := row :: layers
    nodes := (List.range (row.length / 2)).map fun j => H (row.getD (2*j) default)
      (row.getD (2*j+1) default)
  let headers : List PublicMmrOpening := (List.range 64).map fun i =>
    let path := layers.reverse.zipIdx.map fun (row,l) =>
      let a := i / 2^l
      let left := a % 2 == 0
      (⟨row.getD (if left then a+1 else a-1) default,left⟩ : MerkleStep256)
    (i,hdr i,path)
  if (skipForeignMmrRange H root log v headers.reverse).isSome then return false
  if (skipForeignMmrRange H owner log v headers).isSome then return false
  let some next := skipForeignMmrRange H root log v headers | return false
  if next.mmrCursor != 64 || next.portfolioDigest != v.portfolioDigest then return false
  if (skipForeignMmrRange H root log next [(64,PublicMmrHeader.ofReceipt H r,[])]).isSome then return false
  let old := commitBonsaiVault H next
  if (exitCurrentVault H old root log next s r 64 [] key ⟨12,[]⟩ 12).isSome then return false
  let some (paid, burns, _) := exitCurrentVault H old root log next s r 64 [] key ⟨12,[]⟩ 19 | return false
  if (exitCurrentVault H (commitBonsaiVault H paid) root log paid s r 64 [] key burns 20).isSome then return false
  let some pruned := paid.prune 1 | return false
  if (exitCurrentVault H (commitBonsaiVault H pruned) root log pruned s r 64 [] key burns 22).isSome then return false
  let a := refresh H (⟨v,fun _ => 0,fun _ => 0,fun _ => 0,0,0,0⟩ : Account 1)
  let b := refresh H {a with cash := fun _ => 1}
  let c := refresh H {b with cash := fun _ => 0}
  if a.vault.salt == c.vault.salt || a.vault.portfolioDigest != c.vault.portfolioDigest ||
      commitBonsaiVault H a.vault == commitBonsaiVault H c.vault then return false
  if natDigest H 0 == natDigest H (2^64) || !wireAccount {a with cash := fun _ => 2^128-1} ||
      wireAccount {a with cash := fun _ => 2^128} then return false
  let auth : VenueAuthority := ⟨peer,pda,key,owner,0⟩
  let request : ReceiptRequest 1 := ⟨8,.prune 0,[],[pda,owner],[]⟩
  let run := dispatchReceipt auth 15 14 (fun _ => pda) root (commitBonsaiVault H a.vault) 8 ⟨14,[]⟩ a
  if (run request).isSome || (run {request with endorsements := [⟨pda,key,ByteArray.empty⟩]}).isSome then
    return false
  let mut cursor := v
  for i in (List.range 64).reverse do
    if (cursor.mark 64).isSome || (cursor.prune 1).isSome then return false
    let some filled := cursor.mark i | return false
    if (filled.mark i).isSome then return false
    cursor := filled
  let some clean := cursor.prune 64 | return false
  return clean.mmrCursor == 64 && clean.spentWindowBitmap == 0 &&
    (clean.mark 63).isNone && (clean.mark 64).isSome && (clean.mark 127).isSome && (clean.mark 128).isNone

private def launchSmoke : Bool :=
  let H := defaultCompress256
  let t : LaunchTerms 2 2 := ⟨0,1,0,8,2,3,4,6,1,5⟩
  let keys := fun i : Fin 2 =>
    (⟨⟨2,0,0,0⟩, ⟨UInt64.ofNat i.val,0,0,0⟩, ⟨3,0,0,0⟩⟩ : ThreeKeyCustody)
  let wallets := fun i : Fin 2 =>
    let v : BonsaiVault := ⟨UInt64.ofNat i.val, keys i, default, default, 0,0,0,default⟩
    refresh H (⟨v, fun j => if j.val = 0 then 0 else 6, fun _ => 0, fun _ => 0, 0,0,0⟩ : Account 2)
  let sign := fun i => [(keys i).ownerKey, (keys i).programPda]
  let o := fun i : Fin 2 => if i.val = 0 then twoTickTieBook 0 else twoTickTieBook 2
  let base := beginLaunch wallets
  let sealAt := fun i => launchSeal H t base i (o i) default
  let lock := LaunchAction.lock 1 sealAt (fun i => if i.val = 0 then 5 else 6) sign
  let s := launchSchedule H t base [lock]
  let sale := clearLaunch H t 3 s o (fun _ => default) ⟨2,2,1,6⟩ (fun _ => 1)
  let z := sale.getD s
  let paid := launchSchedule H t z [.burn 1 1 (sign 1)]
  let refund := launchSchedule H t s [.reclaim 4 1, .reclaim 4 1, .reclaim 4 0]
  z.raised && z.minted == 1 && poolReserve t z == 7 && (z.wallets 1).cash 0 == 1 &&
    (z.wallets 1).cash 1 == 4 && (launchStep H t z lock).isNone &&
    (redeemLaunch H t z 1 2 (sign 1)).isNone &&
    poolReserve t paid == 0 && (paid.wallets 1).cash 1 == 11 && (paid.wallets 1).cash 0 == 0 &&
    (reclaimLaunchEscrow H t 3 s 1).isNone &&
    (clearLaunch H t 3 s o (fun _ => ⟨7,0,0,0⟩) ⟨2,2,1,6⟩ (fun _ => 1)).isNone &&
    (clearLaunch H t 1 s o (fun _ => default) ⟨2,2,1,6⟩ (fun _ => 1)).isNone &&
    (clearLaunch H t 4 s o (fun _ => default) ⟨2,2,1,6⟩ (fun _ => 1)).isNone &&
    refund.locks 1 == none && (refund.wallets 1).cash 1 == 6 &&
    refund.minted == 0 && (refund.wallets 0).cash 0 == 0 && (refund.wallets 0).cash 1 == 6

/-- Empty credit compartment shared by arithmetic and signed venue tests.
Credit proofs are unavailable in these tests, so the policy rejects them. -/
def emptyTestCredit (m : Nat) (domain : Hash256) (keys : ThreeKeyCustody) : ShareLedger m :=
  ⟨fun _ => PoolAsset.empty, fun _ => none, domain, fun _ => 0, fun _ => 0, keys⟩

def testVenuePolicy (m now : Nat) : SharePolicy 2 m 4 2 256 where
  matrix := ⟨fun i j t => Int.ofNat (1 + i.val + 2 * j.val + t.val)⟩
  maskBound := 1
  now := now
  cone := ⟨fun _ => ⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩⟩
  check := fun _ _ _ => false
  checkSale := fun _ _ _ => false
  rateBook := fun _ => ⟨0,1,1,1,1,0,
    fun i => ⟨⟨0,0,false,UInt64.ofNat i.val,0⟩,0⟩,⟨1,0,0,1⟩,fun _ => 0⟩
  auth := fun _ _ => []

/-- Spend other cash while a lock is live, then refund against the current
opening. A stale snapshot would roll back the new pledge and restore ten. -/
private def mixedVenueSmoke : Bool :=
  let H := defaultCompress256
  let terms : LaunchTerms 2 3 := ⟨0,1,0,8,2,3,4,6,10,5⟩
  let wallet := fun (id x y : Nat) =>
    refresh H (⟨{dreggVault with vaultId := UInt64.ofNat id}, dreggPair x y,
      fun _ => 0,fun _ => 0,0,0,0⟩ : Account 2)
  let ws := fun i : Fin 3 => wallet i.val 10 5
  let credit := emptyTestCredit 2 (dreggKey 4) dreggVault.custody
  let initial : SharedLedger 2 3 4 := { venue := beginLaunch ws, credit, live := fun _ => none }
  let policy := testVenuePolicy 2 1
  let sigs := [dreggKey 1,dreggKey 2]
  let e : Escrow 2 := ⟨0,dreggKey 1,0,4,7⟩
  let offer : VenueOp 2 3 4 2 256 2 := .lock 1 0 sigs (.cover ⟨e,1,1,1⟩)
  let floorBreach := VenueOp.lock (m := 2) (n := 4) (k := 3) (r := 2) (d := 256) (κ := 2)
    1 0 sigs (.supplier {e with asset := 1} 0 1)
  -- Test arithmetic on proposals. The wire test executes the signed boundary.
  let run := fun (ops : List (VenueOp 2 3 4 2 256)) =>
    ops.foldl (fun s op =>
      match proposeVenue H policy terms s op with
      | some (next, _) => if sharedSafe terms next then next else s
      | none => s) initial
  let z := run [floorBreach, offer, .post 0 0 6 true sigs, .reclaim 7 0, .reclaim 7 0]
  let absent := run [offer, .fill 3 1 0 sigs, .reclaim 7 0]
  let present := run [offer, .lock 2 2 sigs (.supplier {e with vaultId := 2} 1 1), .fill 3 1 0 sigs]
  let orders := fun i : Fin 3 =>
    (⟨⟨if i.val = 0 then 2 else 5, 1, i.val != 0, UInt64.ofNat i.val, 0⟩,1⟩ : FlowOrder)
  let lock := fun i : Fin 3 =>
    let funding : Escrow 2 := ⟨UInt64.ofNat i.val, dreggKey 1, if i.val = 0 then 0 else 1,
      if i.val = 0 then 1 else 5, 4⟩
    (VenueOp.lock 1 i sigs (.flow funding 0 1 (orders i) 2 6) : VenueOp 2 3 4 2 256 2)
  let clear := fun now => (VenueOp.clear 2 now 6 0 1 orders ⟨2,5,1,6⟩
    (fun i => if i.val = 2 then 0 else 1) : VenueOp 2 3 4 2 256 2)
  let sale := run [lock 0, lock 2, lock 1, clear 3, clear 3, .reclaim 4 1]
  let late := run [lock 0, lock 2, lock 1, clear 4, .reclaim 4 1]
  let a := z.venue.wallets 0
  (sale.venue.wallets 0).cash 0 == 9 && (sale.venue.wallets 0).cash 1 == 7 &&
    (sale.venue.wallets 1).cash 0 == 11 && (sale.venue.wallets 1).cash 1 == 3 &&
    (sale.venue.wallets 2).cash 1 == 5 && (sale.live 1).isNone &&
    (late.venue.wallets 1).cash 1 == 5 && (late.live 0).isSome &&
    a.cash 0 == 4 && a.collateral 0 == 6 && a.cash 1 == 5 && (z.live 0).isNone &&
    (absent.venue.wallets 0).cash 0 == 6 && (absent.venue.wallets 0).cash 1 == 9 &&
    (present.venue.wallets 0).cash 0 == 10 && (present.venue.wallets 2).cash 1 == 9 &&
    (absent.venue.wallets 1).cash 0 == 14 && (absent.venue.wallets 1).cash 1 == 1 &&
    (present.venue.wallets 1).vault == (absent.venue.wallets 1).vault && (present.live 2).isNone

def handleDreggFi (req : JsonVal) : JsonVal :=
  match (do
    let tag ← (← req.getField? "tag").asStr?
    let rows ← (← req.getField? "rows").asArr?
    rows.mapM fun row => do
      let fields ← row.asArr?
      let ys ← if tag == "balance" then fields.mapM JsonVal.asInt? >>= dreggBalance
               else fields.mapM JsonVal.asNat? >>= dreggRow tag
      pure (JsonVal.jArr (ys.map fun y => .jInt (Int.ofNat y)))) with
  | none => .jObj [("status", .jStr "refusal"), ("reason", .jStr "invalid_dreggfi_row")]
  | some rows => .jObj [("status", .jStr "ok"), ("result", .jArr rows)]

end

def dreggFiSmoke : Bool :=
  committedBalanceSmoke && vaultIntegration && launchSmoke && mixedVenueSmoke &&
    lendCase 2 3 2 2 7 2 == [1,1,1,0,1,10,8] &&
          offsetCase 100 80 == [1,20,0,0,160] &&
          foreclosureCase 100 8000001 100000 1 100 2 == [0]

end Aurora.Testing.ChameleanGen

end
