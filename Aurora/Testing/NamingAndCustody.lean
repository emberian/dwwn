module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Naming.CyclotomicActiveVpirToprf
public import Aurora.Protocol.Custody.GgmTicketsAndAnonRecovery

meta import Aurora.Protocol.Naming.CyclotomicActiveVpirToprf
meta import Aurora.Protocol.Custody.GgmTicketsAndAnonRecovery

/-! Agreement and rejection checks for packed records, authenticated
directory openings, punctured ticket state and recovery quorums. -/

set_option exponentiation.threshold 512
public section
namespace Aurora.Testing.NamingAndCustody

open Aurora.Protocol.Naming Aurora.Protocol.CustodyAndSettlement
open Aurora.Core.Syntax Aurora.Proof.LatticeBackends

def packedReplyCheck : Bool :=
  let e := VpirRingSketch.Example.e
  let s := VpirRingSketch.Example.s
  let q := VpirRingSketch.Example.q
  let db := VpirRingSketch.Example.db
  let A := VpirRingSketch.Example.A
  let S := VpirRingSketch.build e A (Nat.le_refl 2) (fp61Mod * 2 / 5) (by decide) db
  let answer := e.epochPir q db
  let changed := fun (l : Fin 2) (i : Slot 2) (j : Fin 3) =>
    if l = 1 ∧ i = (1,0) ∧ j = 2 then Fp61.add (answer l i j) Fp61.one else answer l i j
  (checkedLimbs S 8 s q answer).any (fun x => x 0 == 3 && x 1 == 2) &&
    (checkedLimbs S 8 s q changed).isNone

def thresholdGapCheck : Bool :=
  let T : ToprfQuorum 2 3 2 :=
    ⟨2, by decide, by decide, by decide, ⟨1, rfl⟩,
      fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (congrArg (fun x : Fin 3 => x.val) h),
      fun i k => if k.val = 0 then 0 else if i.val = 0 then -2 else 1⟩
  let U : ToprfQuorum 2 3 2 :=
    ⟨2, by decide, by decide, by decide, ⟨1, rfl⟩,
      fun i => i.succ, fun i j h => Fin.ext (Nat.succ.inj (congrArg (fun x : Fin 3 => x.val) h)),
      fun i k => if k.val = 0 then 0 else if i.val = 0 then -3 else 2⟩
  let u : NegacyclicElem 2 := fun k => if k.val = 0 then 0 else 1
  let shares : Fin 3 → NegacyclicElem 2 := fun i k =>
    let j : Int := i.val + 1
    if k.val = 0 then -j else ((fp61Mod / 4 : Nat) : Int) + 7 + j
  let noise : Fin 3 → NegacyclicElem 2 := fun i k =>
    if k.val = 0 then 0 else if i.val = 1 then -1 else 1
  let key (Q : ToprfQuorum 2 3 2) :=
    thresholdNameKey Q 4 (fun _ => some (toprfReplies Q u shares noise)) default
  match key T, key U with
  | some k, some l =>
    let row : Record400 := ⟨k, 1, 0, Vector.replicate 1568 0⟩
    let req : ForcedRegistration400 := ⟨7, row, ByteArray.empty⟩
    let sealed := sealDirectory400 (fun _ => true) 4 11 [] [{req with enqueued := 8},req]
    let h := publish400 sealed.rows
    let gs := gaps400 sentinel400 [row]
    let hit := opening400 gs 1 (Nat.lt_succ_self 1)
    let absent := opening400 gs 0 (Nat.zero_lt_succ 1)
    k == l && key T == roundedNameKey default 4 (fun i : Fin 2 => i.val) &&
      sealed.pending.length == 1 && sealed.refusals.isEmpty &&
      verify400 h l hit && !(verify400 h l absent) && verify400 h (l - 1) absent
  | _, _ => false

def ticketRecoveryCheck : Bool :=
  let req : RecoveryRequest := ⟨⟨17,2⟩,Vector.replicate 32 3,[]⟩
  let H : TicketHash 256 := fun k => 2 * k.1 + (if k.2 = 0 then 0 else 1)
  let latch := BeltLatchState.init 7 2 default
  let key : RecoveryWallet.WalletTicketKey 256 := ⟨2,by decide,⟨30⟩⟩
  match RecoveryWallet.approveRequest H key latch req [true,false] with
  | none => false
  | some (post,token) =>
    (RecoveryWallet.approveRequest H key latch req [false,true,false]).isNone &&
    token == 122 && (evalAtCoPath H post.coPath [true,false]).isNone &&
      evalAtCoPath H post.coPath [false,true] == some 121 &&
      (RecoveryWallet.approveRequest H key (post.latch.crash .dropVolatile)
        req [true,false]).isNone

def guardianCheck : Bool :=
  let policy : StandardVcPolicy :=
    ⟨BitVec.ofNat 400 (2^399 + 5),false,17,19,[0],[1],[[1,2]],[3],[4],[[5]],[],[],none,[],0⟩
  let g : GuardianPolicy := ⟨11,2,[21,21,33]⟩
  let c : AnonCharter := ⟨7,guardianPolicyRoot 7 policy g,5,1⟩
  let scope : GuardianScope := ⟨7,8⟩
  let check (i : Nat) (commit : GuardianCommit) :=
    let r : RecoveryRequest := ⟨scope,Vector.replicate 32 4,
      [guardianNullifier scope 21,guardianNullifier scope commit]⟩
    checkGuardianWitness (fun _ _ _ _ => true) c r
      ⟨policy,g,[⟨0,21,[]⟩,⟨i,commit,[]⟩]⟩
  let r : RecoveryRequest := ⟨scope,Vector.replicate 32 4,
    [guardianNullifier scope 21,guardianNullifier scope 33]⟩
  let w : RecoveryWitness := ⟨policy,g,[⟨0,21,[]⟩,⟨2,33,[]⟩]⟩
  let v : GuardianProofSystem := ⟨fun _ _ _ _ => true,
    fun c r _ => checkGuardianWitness (fun _ _ _ _ => true) c r w, fun _ _ _ h => ⟨w,h⟩⟩
  let opens (c : AnonCharter) :=
    ((⟨c,8,[],⟨[],[],"",0,true,Vector.replicate 32 0⟩,fun _ => 0,fun _ => 0,none⟩ :
      RecoveryWallet).start v 0 r ByteArray.empty).isSome
  check 2 33 && !(check 1 21) && !(check 0 21) &&
    opens c && !opens {c with timelock := 0} && !opens {c with vetoCap := 0} &&
    policy.admitTag policy.digest 42 == some 0 &&
    policy.digest != ({policy with profileRoot := 5}).digest

#guard packedReplyCheck
#guard thresholdGapCheck
#guard ticketRecoveryCheck
#guard guardianCheck

end Aurora.Testing.NamingAndCustody
end
