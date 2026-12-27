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

open VpirRingSketch VpirRingSketch.Example Aurora.Proof.SableMoeBlock in
/-- A fixed tape with two full-field masks per slot. The affine limb
compensates both masks and adds the selector with a unit phase error.
Exact switch keys keep these masks through both rotations. -/
def fullWidthReplyCheck : Bool :=
  let E : BsgsSubringEngine 2 2 := { e with switchKey := fun _ j _ k =>
    if j = k then Fp61.one else Fp61.zero }
  let tape : Vector (Nat × Nat) 4 := #v[
    (914190042852933009,2205152993848108550), (1809168919826541483,1155552104105113527),
    (1562862346864639075,599102881968244499), (2095157518984126608,375049657330918503)]
  let query : Packed 2 2 := fun i j =>
    let (a,b) := tape[2 * i.1.val + i.2.val]'(by omega)
    if j = 0 then Fp61.ofNat a else if j = 1 then Fp61.ofNat b else
      Fp61.add (Fp61.add (BsgsSubringEngine.selector 16 (1,1) i) Fp61.one)
        (Fp61.neg (Fp61.ofNat (a + b)))
  let S := build E A moduleRankSafe_witness P db
  let z := serve E A query db Y
  let m := z.first
  let x := z.respond 2
  let wide := fun (a : Packed 2 2) => [0,1].all fun j : Fin 3 =>
    decide (fp61Mod / 3 < vecInfNorm (fun g b => fromFp61Signed (a (g,b) j)))
  let changed := fun (l : Fin 2) (i : Slot 2) (j : Fin 3) =>
    if l = 1 ∧ i = (1,0) ∧ j = 2 then Fp61.add (m.resp l i j) Fp61.one else m.resp l i j
  let accept := vpirPreDecryptRingVerify S query
  wide query && wide (m.resp 0) && wide (m.resp 1) &&
    accept m 2 x && accept m 5 (z.respond 5) &&
    (checkedLimbs S 16 s query m 2 x).any (fun v => v 0 == 3 && v 1 == 2) &&
    (checkedLimbs S 16 s query {m with resp := changed} 2 x).isNone &&
    !accept {m with maskCommit := fun _ _ _ => Fp61.zero} 2 x &&
    !accept {m with maskEval := fun _ _ _ => Fp61.zero} 2 x &&
    !accept m 0 (z.respond 0) && !accept m 6 (z.respond 6) &&
    vecInfNorm (x 0) == P.limit 2 &&
    !accept m 2 (fun l g b => if l = 0 ∧ g = 1 ∧ b = 1 then x l g b + 1 else x l g b) &&
    !accept m 2 (fun l g b => x l g b + (fp61Mod : Int))

open VpirRingSketch VpirRingSketch.Example Aurora.Proof.SableMoeBlock in
/-- Non-vacuity witness for the Module-SIS collision branch of
`vpirPreDecrypt_sound_or_sis_relation`: a rank-2 matrix with a unit kernel
vector yields a forged reply passing at two distinct coins whose integer
discrepancy is a genuine short nonzero-mod-`fp61Mod` kernel solution. -/
def sisCollisionBranchCheck : Bool :=
  let aKer : ModuleSisMatrix 2 2 2 :=
    ⟨fun row col b =>
      if b.val = 0 then (if col.val = 0 then (row.val + 1 : Int) else -((row.val + 1 : Int)))
      else 0⟩
  let P' : Bounds := ⟨4, 2, 5, by decide, by decide, by decide⟩
  let S' := build e aKer moduleRankSafe_witness P' db
  let kern : SignedColumns 2 2 := fun _ _ b => if b.val = 0 then 1 else 0
  let honestResp := e.epochPir q db
  let forgedResp : Fin 2 → Packed 2 2 := fun l i j =>
    Fp61.add (honestResp l i j) (e.epochPir q (encode kern) l i j)
  let m : First 2 2 2 2 := ⟨forgedResp, commit aKer Y, e.epochPir q (encode Y)⟩
  let openWith (c : Nat) : SignedColumns 2 2 := fun l g b =>
    opening Y c db l g b + (c : Int) * kern l g b
  let x := openWith 1
  let y := openWith 2
  let d0 := delta db 1 2 x y 0
  vpirPreDecryptRingVerify S' q m 1 x &&
  vpirPreDecryptRingVerify S' q m 2 y &&
  decide (forgedResp 0 (1, 1) 2 ≠ honestResp 0 (1, 1) 2) &&
  decide (vecInfNorm d0 ≤ 2 * P'.bound) &&
  decide (2 * vecInfNorm d0 < fp61Mod) &&
  decide (d0 0 0 % (fp61Mod : Int) ≠ 0) &&
  (List.finRange 2).all fun row => (List.finRange 2).all fun k => rawSis aKer d0 row k == 0

open VpirRingSketch.Example in
def packedReplyCheck : Bool :=
  (checkedLimbs sketch 16 s q server.first 2 (server.respond 2)).any
    (fun x => x 0 == 3 && x 1 == 2) && fullWidthReplyCheck && sisCollisionBranchCheck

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
