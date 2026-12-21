module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Custody.JortsAndPir
public import Aurora.Protocol.Custody.KeygateAndPtlc
public import Aurora.OS.Kernel.BeltAndDigest

/-!
# Attributed solver faults

The adjudicator supplies the batch commitment, its depth, and a solver-key
verifier independently of the submitted evidence. The verifier checks typed
messages including the batch domain. The two batch openings commit both sides
of each discrepancy, including both halves of the KEM seed.

The safety proof compares an opening to the actual record at the same address.
Its collision hypothesis concerns only the two leaf and path computations.
-/

public section
namespace Aurora.Protocol.CustodyAndSettlement

open Aurora.Proof.MBP (intRingModel)
open Aurora.Prelude (Hash256 MerkleStep256 verifyMerklePath256 merkleInputs
  verifyMerklePath_binding_on_paths CollisionBetween)
open Aurora.OS (BeltHeader detectEquivocation)

/-- The signing adapter must authenticate the complete message with its constructor tag. -/
inductive FaultPayload where
  | scan (batch : Hash256) (signer : UInt64) (column : List Nat) (reportedTotal : Nat)
  | belt (batch : Hash256) (header : BeltHeader)
  | response (batch serial : Hash256) (challenge answer : Int)
  deriving DecidableEq

structure FaultAuthority where
  trustedBatchRoot : Hash256
  batchDepth : Nat
  verifySig : UInt64 → FaultPayload → List UInt8 → Bool

inductive FaultRecord where
  | strip (solver index : UInt64) (payload digest : Hash256)
  | kem (gate : Hash256) (share : WitnessKemShare)
  deriving DecidableEq

/-- A fixed four-block body. A separate header binds the record type, solver,
strip number or KEM proof flag. No field is truncated. -/
@[expose] def FaultRecord.blocks : FaultRecord →
    Hash256 × Hash256 × Hash256 × Hash256 × Hash256
  | .strip s i p d => (⟨s,i,0,0x44524F50⟩,p,d,⟨0,0,0,0⟩,⟨0,0,0,0⟩)
  | .kem gate sh => (⟨sh.partyId,0,if sh.wfProofOk then 1 else 0,0x574B454D⟩,
      gate,sh.seed64.1,sh.seed64.2,sh.shareDigest)

private theorem blocks_injective {a b : FaultRecord} (h : a.blocks = b.blocks) : a = b := by
  cases a <;> cases b
  · simp [FaultRecord.blocks] at h ⊢
    exact ⟨h.1.1,h.1.2,h.2.1,h.2.2⟩
  · have e := congrArg (fun x => x.1.w3) h
    exact absurd e (by decide : (0x44524F50 : UInt64) ≠ 0x574B454D)
  · have e := congrArg (fun x => x.1.w3) h
    exact absurd e (by decide : (0x574B454D : UInt64) ≠ 0x44524F50)
  · rename_i g x g' y
    obtain ⟨s,⟨u,v⟩,d,f⟩ := x
    obtain ⟨t,⟨p,q⟩,r,k⟩ := y
    cases f <;> cases k <;> simp [FaultRecord.blocks] at h ⊢ <;> grind

variable (H : Hash256 → Hash256 → Hash256)

@[expose] def FaultRecord.leaf (r : FaultRecord) : Hash256 :=
  let (tag,a,b,c,d) := r.blocks
  H tag (H (H a b) (H c d))

@[expose] def FaultRecord.calls (r : FaultRecord) : List HashCall :=
  let (tag,a,b,c,d) := r.blocks
  [(tag,H (H a b) (H c d)), (H a b,H c d), (a,b), (c,d)]

structure FaultOpening where
  record : FaultRecord
  path : List MerkleStep256
  deriving DecidableEq

@[expose] def FaultOpening.dirs (o : FaultOpening) := o.path.map MerkleStep256.isRight

@[expose] def FaultOpening.calls (o : FaultOpening) : List HashCall :=
  o.record.calls H ++
    merkleInputs MerkleStep256.isRight MerkleStep256.sibling H (o.record.leaf H) o.path

@[expose] def FaultOpening.check (auth : FaultAuthority) (o : FaultOpening) : Bool :=
  o.path.length == auth.batchDepth &&
    verifyMerklePath256 H (o.record.leaf H) auth.trustedBatchRoot o.path

/-- Equality of any two pointed call results identifies both inputs unless
those calls witness a collision on the two finite traces. -/
private theorem calls_bind {xs ys : List HashCall} {a b c d : Hash256}
    (nc : ¬ CollisionBetween H xs ys) (l : (a,b) ∈ xs) (r : (c,d) ∈ ys)
    (eq : H a b = H c d) : a = c ∧ b = d := by
  if ac : a = c then
    if bd : b = d then exact ⟨ac,bd⟩
    else exact False.elim (nc ⟨a,b,c,d,l,r,.inr bd,eq⟩)
  else exact False.elim (nc ⟨a,b,c,d,l,r,.inl ac,eq⟩)

private theorem leaf_binds (o p : FaultOpening)
    (nc : ¬ CollisionBetween H (o.calls H) (p.calls H))
    (eq : o.record.leaf H = p.record.leaf H) : o.record = p.record := by
  apply blocks_injective
  unfold FaultOpening.calls FaultRecord.calls at nc
  unfold FaultRecord.leaf at eq
  generalize o.record.blocks = x at nc eq ⊢
  generalize p.record.blocks = y at nc eq ⊢
  obtain ⟨tag,a,b,c,d⟩ := x
  obtain ⟨tag',a',b',c',d'⟩ := y
  dsimp only [List.cons_append, List.nil_append] at nc eq
  have top := calls_bind H nc List.mem_cons_self List.mem_cons_self eq
  have sub := calls_bind H nc (.tail _ List.mem_cons_self) (.tail _ List.mem_cons_self) top.2
  have left := calls_bind H nc (.tail _ (.tail _ List.mem_cons_self)) (.tail _ (.tail _ List.mem_cons_self)) sub.1
  have right := calls_bind H nc (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
    (.tail _ (.tail _ (.tail _ List.mem_cons_self))) sub.2
  exact Prod.ext top.1 (Prod.ext left.1 (Prod.ext left.2 (Prod.ext right.1 right.2)))

theorem faultOpening_binds (auth : FaultAuthority) (o p : FaultOpening)
    (dirs : o.dirs = p.dirs) (ho : o.check H auth = true) (hp : p.check H auth = true)
    (nc : ¬ CollisionBetween H (o.calls H) (p.calls H)) :
    o.record = p.record := by
  rw [FaultOpening.check, Bool.and_eq_true] at ho hp
  have h := verifyMerklePath_binding_on_paths MerkleStep256.isRight MerkleStep256.sibling
    (· == ·) (fun _ _ => beq_iff_eq) H (o.record.leaf H) (p.record.leaf H)
    auth.trustedBatchRoot o.path p.path dirs ho.2 hp.2
  exact h.elim (leaf_binds H o p nc) (fun c => False.elim (nc
    (c.mono (fun _ m => List.mem_append_right _ m) (fun _ m => List.mem_append_right _ m))))

inductive AttributedFaultKind where
  | scanColumnFault (signer : UInt64) (column : List Nat) (reportedTotal : Nat) (sig : List UInt8)
  | dropletStripMismatch (index : UInt64) (payload committedDigest : Hash256)
      (path : List MerkleStep256)
  | witnessKemSeedFault (gateId : Hash256) (share : WitnessKemShare) (path : List MerkleStep256)
  | beltLatchEquivocation (first second : BeltHeader) (sig₁ sig₂ : List UInt8)
  | shamirDoubleShow (serial₁ serial₂ : Hash256) (secret slope x₁ y₁ x₂ y₂ : Int)
      (sig₁ sig₂ : List UInt8)
  deriving DecidableEq

@[expose] def verifyAttributedFault (auth : FaultAuthority) (solver : UInt64) :
    AttributedFaultKind → Bool
  | .scanColumnFault signer column reported sig =>
    signer == solver && auth.verifySig solver (.scan auth.trustedBatchRoot signer column reported) sig &&
      column.sum != reported
  | .dropletStripMismatch i bytes digest path =>
    FaultOpening.check H auth ⟨.strip solver i bytes digest, path⟩ &&
      H ⟨solver,i,0,0x44524F50⟩ bytes != digest
  | .witnessKemSeedFault gate sh path =>
    FaultOpening.check H auth ⟨.kem gate sh, path⟩ && sh.partyId == solver &&
      slashBadKemShare H gate sh
  | .beltLatchEquivocation a b sig₁ sig₂ =>
    a.lairId == solver.toNat &&
      detectEquivocation (fun hdr => auth.verifySig solver (.belt auth.trustedBatchRoot hdr))
        a b sig₁ sig₂
  | .shamirDoubleShow t₁ t₂ s k x₁ y₁ x₂ y₂ sig₁ sig₂ =>
    auth.verifySig solver (.response auth.trustedBatchRoot t₁ x₁ y₁) sig₁ &&
      auth.verifySig solver (.response auth.trustedBatchRoot t₂ x₂ y₂) sig₂ &&
      t₁ == t₂ && x₁ != x₂ && y₁ == shamirTag intRingModel s k x₁ &&
      y₂ == shamirTag intRingModel s k x₂ && s == Int.ofNat solver.toNat

/-- The adjudicator sources all three amounts from the trusted ledger for
this solver and claim. Only the fault evidence comes from the finder.
Settlement is pure accounting. The caller consumes a claim atomically when
applying its result to prevent replay. -/
structure FaultSettlementInput where
  solverId : UInt64
  finderId : UInt64
  faultKind : AttributedFaultKind
  victimPrincipal : Nat
  unsettledTabClaim : Nat
  solverBond : Nat
  deriving DecidableEq

structure FaultSettlementResult where
  victimRecovered : Nat
  victimPrincipalLoss : Nat
  remainingTab : Nat
  remainingBond : Nat
  deriving DecidableEq

@[expose] def settleAttributedFault (auth : FaultAuthority) (inp : FaultSettlementInput) :
    Option FaultSettlementResult :=
  if inp.finderId != inp.solverId && verifyAttributedFault H auth inp.solverId inp.faultKind then
    let fromTab := min inp.victimPrincipal inp.unsettledTabClaim
    let shortfall := inp.victimPrincipal - fromTab
    let fromBond := min shortfall inp.solverBond
    let recovered := fromTab + fromBond
    some ⟨recovered, inp.victimPrincipal - recovered,
      inp.unsettledTabClaim - fromTab, inp.solverBond - fromBond⟩
  else none

theorem victim_principal_loss_eq_zero (auth : FaultAuthority)
    (inp : FaultSettlementInput) (res : FaultSettlementResult)
    (ok : settleAttributedFault H auth inp = some res) :
    res.victimPrincipalLoss = 0 ↔ inp.victimPrincipal ≤ inp.unsettledTabClaim + inp.solverBond := by
  unfold settleAttributedFault at ok
  split at ok
  · cases ok
    dsimp only
    omega
  · cases ok

theorem slashAttributedFault_exact_conservation (auth : FaultAuthority)
    (inp : FaultSettlementInput) (res : FaultSettlementResult)
    (ok : settleAttributedFault H auth inp = some res) :
    res.victimRecovered + res.remainingTab + res.remainingBond = inp.unsettledTabClaim + inp.solverBond ∧
    res.victimRecovered + res.victimPrincipalLoss = inp.victimPrincipal := by
  unfold settleAttributedFault at ok
  split at ok
  · cases ok
    dsimp only
    omega
  · cases ok

/-! ## Safety against fabricated evidence -/

/-- Signed messages are logged by the honest solver. The second projection
serves the actual opening at an address in the trusted batch, bottom bit first.
Neither log is supplied by the submitter or consulted during execution. -/
structure FaultTrace where
  issued : List FaultPayload
  actual : List Bool → FaultOpening

@[expose] def FaultRecord.validFor (solver : UInt64) : FaultRecord → Prop
  | .strip s i bytes digest => s = solver → H ⟨s,i,0,0x44524F50⟩ bytes = digest
  | .kem gate sh => sh.partyId = solver →
      sh.wfProofOk = true ∧ sh.shareDigest = deriveExpectedKemShare H gate sh.partyId sh.seed64

/-- Honesty requires correct sums and committed data, a unique state and
delta vector per sequence number, and a single challenge per serial. -/
structure HonestSolverTrace (auth : FaultAuthority) (solver : UInt64) (trace : FaultTrace) : Prop where
  scans : ∀ s xs n, .scan auth.trustedBatchRoot s xs n ∈ trace.issued → xs.sum = n
  belts : ∀ a b, .belt auth.trustedBatchRoot a ∈ trace.issued →
    .belt auth.trustedBatchRoot b ∈ trace.issued → a.lairId = b.lairId → a.seq = b.seq →
    a.stateDigest = b.stateDigest ∧ a.deltaVec = b.deltaVec
  challenges : ∀ t x y u v, .response auth.trustedBatchRoot t x y ∈ trace.issued →
    .response auth.trustedBatchRoot t u v ∈ trace.issued → x = u
  committed : ∀ dirs : List Bool, dirs.length = auth.batchDepth →
    (trace.actual dirs).dirs = dirs ∧ (trace.actual dirs).check H auth = true ∧
    (trace.actual dirs).record.validFor H solver

/-- The exact signature requests issued for a particular piece of evidence. -/
@[expose] def AttributedFaultKind.requests (batch : Hash256) :
    AttributedFaultKind → List (FaultPayload × List UInt8)
  | .scanColumnFault s xs n sig => [(.scan batch s xs n,sig)]
  | .beltLatchEquivocation a b sa sb => [(.belt batch a,sa),(.belt batch b,sb)]
  | .shamirDoubleShow t u _ _ x y v w sa sb =>
    [(.response batch t x y,sa),(.response batch u v w,sb)]
  | _ => []

@[expose] def AttributedFaultKind.opening (solver : UInt64) :
    AttributedFaultKind → Option FaultOpening
  | .dropletStripMismatch i p d path => some ⟨.strip solver i p d,path⟩
  | .witnessKemSeedFault g sh path => some ⟨.kem g sh,path⟩
  | _ => none

/-- Local bad-event exclusions. A signature is unforgeable on the requests in
the submitted evidence, and no two distinct calls on the submitted and actual
opening traces have the same output. No global hash injectivity is required. -/
structure FaultAuthenticity (auth : FaultAuthority) (solver : UInt64)
    (trace : FaultTrace) (kind : AttributedFaultKind) : Prop where
  unforgeable : ∀ m sig, (m,sig) ∈ kind.requests auth.trustedBatchRoot →
    auth.verifySig solver m sig = true → m ∈ trace.issued
  collisionFree : ∀ o, kind.opening solver = some o → o.path.length = auth.batchDepth →
    ¬ CollisionBetween H (o.calls H) ((trace.actual o.dirs).calls H)

private theorem valid_opening {auth : FaultAuthority} {solver : UInt64}
    {trace : FaultTrace} {kind : AttributedFaultKind}
    (honest : HonestSolverTrace H auth solver trace)
    (trusted : FaultAuthenticity H auth solver trace kind)
    (o : FaultOpening) (present : kind.opening solver = some o) (checked : o.check H auth = true) :
    o.record.validFor H solver := by
  have depth : o.path.length = auth.batchDepth := by
    have eq := checked
    rw [FaultOpening.check, Bool.and_eq_true] at eq
    exact beq_iff_eq.mp eq.1
  have length : o.dirs.length = auth.batchDepth := (List.length_map _).trans depth
  obtain ⟨dirs,authentic,valid⟩ := honest.committed o.dirs length
  rw [faultOpening_binds H auth o (trace.actual o.dirs) dirs.symm checked authentic
    (trusted.collisionFree o present depth)]
  exact valid

theorem verifyAttributedFault_rejects_honest (auth : FaultAuthority) (solver : UInt64)
    (trace : FaultTrace) (kind : AttributedFaultKind)
    (honest : HonestSolverTrace H auth solver trace)
    (trusted : FaultAuthenticity H auth solver trace kind) :
    verifyAttributedFault H auth solver kind = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  cases kind with
  | scanColumnFault s xs n sig =>
    simp only [verifyAttributedFault, Bool.and_eq_true, bne_iff_ne] at ok
    have issued := trusted.unforgeable (.scan auth.trustedBatchRoot s xs n) sig
      List.mem_cons_self ok.1.2
    exact ok.2 (honest.scans s xs n issued)
  | dropletStripMismatch i p d path =>
    simp only [verifyAttributedFault, Bool.and_eq_true, bne_iff_ne] at ok
    have valid := valid_opening H honest trusted ⟨.strip solver i p d,path⟩ rfl ok.1
    exact ok.2 (valid rfl)
  | witnessKemSeedFault g sh path =>
    simp only [verifyAttributedFault, Bool.and_eq_true, beq_iff_eq] at ok
    have valid := valid_opening H honest trusted ⟨.kem g sh,path⟩ rfl ok.1.1
    obtain ⟨wf,digest⟩ := valid ok.1.2
    exact Bool.false_ne_true ((slashBadKemShare_never_slashes_honest H g sh wf digest).symm.trans ok.2)
  | beltLatchEquivocation a b sa sb =>
    simp only [verifyAttributedFault, detectEquivocation, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨_,⟨⟨⟨va,vb⟩,lair⟩,seq⟩,bad⟩ := ok
    have ia := trusted.unforgeable (.belt auth.trustedBatchRoot a) sa List.mem_cons_self va
    have ib := trusted.unforgeable (.belt auth.trustedBatchRoot b) sb
      (.tail _ List.mem_cons_self) vb
    obtain ⟨hd,hv⟩ := honest.belts a b ia ib lair seq
    simp [hd,hv] at bad
  | shamirDoubleShow t u s k x y v w sa sb =>
    simp only [verifyAttributedFault, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ok
    obtain ⟨⟨⟨⟨⟨⟨va,vb⟩,same⟩,diff⟩,_⟩,_⟩,_⟩ := ok
    have ia := trusted.unforgeable (.response auth.trustedBatchRoot t x y) sa List.mem_cons_self va
    have ib := trusted.unforgeable (.response auth.trustedBatchRoot u v w) sb
      (.tail _ List.mem_cons_self) vb
    rw [← same] at ib
    exact diff (honest.challenges t x y v w ia ib)

theorem settleAttributedFault_never_slashes_honest_solver (auth : FaultAuthority)
    (inp : FaultSettlementInput) (trace : FaultTrace)
    (honest : HonestSolverTrace H auth inp.solverId trace)
    (trusted : FaultAuthenticity H auth inp.solverId trace inp.faultKind) :
    settleAttributedFault H auth inp = none := by
  rw [settleAttributedFault, verifyAttributedFault_rejects_honest H auth _ _ _ honest trusted,
    Bool.and_false]
  rfl

/-! ## Regression examples

Signature bytes in these checks stand for a finite allowlist of issued messages.
The projection compressor is used only for small closed branch tests. -/

theorem slashAttributedFault_undercollateralized (H : Hash256 → Hash256 → Hash256) :
    let auth : FaultAuthority := ⟨default,0,fun s m sig =>
      s == 1 && m == .scan default 1 [4,5] 10 && sig == [7]⟩
    settleAttributedFault H auth ⟨1,2,.scanColumnFault 1 [4,5] 10 [7],100,0,10⟩ =
      some ⟨10,90,0,0⟩ ∧
    settleAttributedFault H auth ⟨1,2,.scanColumnFault 1 [4,5] 9 [7],100,0,10⟩ = none ∧
    settleAttributedFault H auth ⟨1,1,.scanColumnFault 1 [4,5] 10 [7],100,0,10⟩ = none ∧
    settleAttributedFault H auth ⟨1,2,.scanColumnFault 3 [4,5] 10 [7],100,0,10⟩ = none ∧
    settleAttributedFault H auth ⟨1,2,.scanColumnFault 1 [4,5] 10 [],100,0,10⟩ = none := by
  intro auth
  simp [settleAttributedFault, verifyAttributedFault, auth]

theorem honest_solver_trace_witness :
    let z : Hash256 := default
    let h := fun (_ b : Hash256) => b
    let auth : FaultAuthority := ⟨z,0,fun s m sig =>
      s == 42 && m == .scan z 42 [4,5] 9 && sig == [7]⟩
    let tr : FaultTrace := ⟨[.scan z 42 [4,5] 9],fun _ => ⟨.strip 42 0 z z,[]⟩⟩
    let inp : FaultSettlementInput := ⟨42,99,.scanColumnFault 42 [4,5] 10 [7],100,0,100⟩
    HonestSolverTrace h auth 42 tr ∧ FaultAuthenticity h auth 42 tr inp.faultKind ∧
    settleAttributedFault h auth inp = none := by
  intro z h auth tr inp
  have honest : HonestSolverTrace h auth 42 tr := by
    constructor
    · intro _ _ _ issued
      simp [tr,auth] at issued
      obtain ⟨rfl,rfl,rfl⟩ := issued
      rfl
    · intro _ _ issued
      simp [tr] at issued
    · intro _ _ _ _ _ issued
      simp [tr] at issued
    · intro dirs hd
      have e : dirs = [] := List.length_eq_zero_iff.mp hd
      subst dirs
      refine ⟨rfl,?_,fun _ => rfl⟩
      change (true && (z == z)) = true
      exact Bool.true_and _ |>.trans (beq_iff_eq.mpr rfl)
  have trusted : FaultAuthenticity h auth 42 tr inp.faultKind := by
    constructor
    · intro m sig _ ok
      simp only [auth,Bool.and_eq_true,beq_iff_eq] at ok
      exact List.mem_singleton.mpr ok.1.2
    · intro o present
      cases present
  exact ⟨honest,trusted,settleAttributedFault_never_slashes_honest_solver h auth inp tr honest trusted⟩

/-- One valid signature is insufficient in either paired-evidence branch.
The two honest-looking equations in the second case alone carry no authority. -/
theorem attributed_fault_paired_signatures :
    let z : Hash256 := default
    let a : BeltHeader := ⟨42,7,z,[]⟩
    let b : BeltHeader := ⟨42,7,z,[⟨1,5⟩]⟩
    let auth : FaultAuthority := ⟨z,0,fun s m sig =>
      s == 42 && [(.belt z a,[1]),(.belt z b,[2]),(.response z z 1 45,[3]),
        (.response z z 2 48,[4])].contains (m,sig)⟩
    let check := verifyAttributedFault (fun _ r => r) auth 42
    check (.beltLatchEquivocation a b [1] [2]) = true ∧
    check (.beltLatchEquivocation a b [1] [1]) = false ∧
    check (.beltLatchEquivocation a b [] [2]) = false ∧
    check (.shamirDoubleShow z z 42 3 1 45 2 48 [3] [4]) = true ∧
    check (.shamirDoubleShow z z 42 3 1 45 2 48 [3] []) = false ∧
    check (.shamirDoubleShow z z 42 3 1 45 2 48 [4] [4]) = false ∧
    check (.shamirDoubleShow z z 42 3 1 45 1 45 [3] [3]) = false := by
  intro z a b auth check
  simp [check, verifyAttributedFault, auth, detectEquivocation, a,b,
    shamirTag, intRingModel]

/-- A trusted two-leaf batch anchors both records. Substituting a sibling,
index, seed, or gate cannot authorize the corresponding altered fixture. -/
theorem attributed_fault_anchored_openings :
    let fixtureCombine (x y : Hash256) : Hash256 :=
      ⟨x.w0 + y.w0, x.w1 + y.w1, x.w2 + y.w2, x.w3 + y.w3⟩
    let z : Hash256 := ⟨0,0,0,0⟩
    let x : Hash256 := ⟨1,0,0,0⟩
    let sh : WitnessKemShare := ⟨42,(z,x),z,true⟩
    let l := FaultRecord.leaf fixtureCombine (.strip 42 0 z z)
    let r := FaultRecord.leaf fixtureCombine (.kem z sh)
    let auth : FaultAuthority := ⟨fixtureCombine l r,1,fun _ _ _ => false⟩
    let check := verifyAttributedFault fixtureCombine auth 42
    check (.dropletStripMismatch 0 z z [⟨r,true⟩]) = true ∧
    check (.dropletStripMismatch 1 z z [⟨r,true⟩]) = false ∧
    check (.dropletStripMismatch 0 z z [⟨z,true⟩]) = false ∧
    check (.witnessKemSeedFault z sh [⟨l,false⟩]) = true ∧
    check (.witnessKemSeedFault x sh [⟨l,false⟩]) = false ∧
    check (.witnessKemSeedFault z {sh with seed64 := (x,x)} [⟨l,false⟩]) = false ∧
    check (.witnessKemSeedFault z {sh with seed64 := (z,z)} [⟨l,false⟩]) = false ∧
    check (.witnessKemSeedFault z sh []) = false := by
  intro fixtureCombine z x sh l r auth check
  simp [check, verifyAttributedFault, FaultOpening.check, verifyMerklePath256,
    Aurora.Prelude.verifyMerklePath, Aurora.Prelude.computeMerkleRoot,
    auth,l,r,FaultRecord.leaf,FaultRecord.blocks,fixtureCombine,sh,x,z,
    slashBadKemShare,deriveExpectedKemShare]

theorem attributed_kem_matching_digest (auth : FaultAuthority) (gate : Hash256)
    (sh : WitnessKemShare) (path : List MerkleStep256)
    (opened : FaultOpening.check H auth ⟨.kem gate sh,path⟩ = true)
    (matched : sh.shareDigest = deriveExpectedKemShare H gate sh.partyId sh.seed64) :
    verifyAttributedFault H auth sh.partyId (.witnessKemSeedFault gate sh path) =
      !sh.wfProofOk := by
  simp [verifyAttributedFault, opened, slashBadKemShare, matched]

/-- A matching digest still requires a successful shortness proof. Checking
the proof flag before authenticating it would let a finder flip the bit. -/
theorem attributed_kem_proof_flag :
    let h (a _ : Hash256) := a
    let z : Hash256 := ⟨0,0,0,0⟩
    let sh (ok : Bool) : WitnessKemShare :=
      ⟨42,(z,z),deriveExpectedKemShare h z 42 (z,z),ok⟩
    let auth (ok : Bool) : FaultAuthority :=
      ⟨FaultRecord.leaf h (.kem z (sh ok)),0,fun _ _ _ => false⟩
    let check := fun committed submitted =>
      verifyAttributedFault h (auth committed) 42 (.witnessKemSeedFault z (sh submitted) [])
    check false false = true ∧ check true false = false ∧ check true true = false := by
  intro h z sh auth check
  simp [check, verifyAttributedFault, FaultOpening.check, verifyMerklePath256,
    Aurora.Prelude.verifyMerklePath, Aurora.Prelude.computeMerkleRoot,
    auth,FaultRecord.leaf,FaultRecord.blocks,h,sh,z,slashBadKemShare,deriveExpectedKemShare]

/-- A forged strip against an honestly committed record. The test compressor
need only be collision-free on the two specific four-call traces. -/
theorem honest_solver_commitment_witness :
    let h (a b : Hash256) : Hash256 := ⟨a.w0 * 7 + b.w0 + 1,0,0,0⟩
    let z : Hash256 := ⟨0,0,0,0⟩
    let d : Hash256 := h ⟨42,0,0,0x44524F50⟩ z
    let real : FaultOpening := ⟨.strip 42 0 z d,[]⟩
    let auth : FaultAuthority := ⟨real.record.leaf h,0,fun _ _ _ => false⟩
    let tr : FaultTrace := ⟨[],fun _ => real⟩
    let inp : FaultSettlementInput :=
      ⟨42,99,.dropletStripMismatch 0 ⟨1,0,0,0⟩ d [],100,0,100⟩
    HonestSolverTrace h auth 42 tr ∧ FaultAuthenticity h auth 42 tr inp.faultKind ∧
    settleAttributedFault h auth inp = none := by
  intro h z d real auth tr inp
  have honest : HonestSolverTrace h auth 42 tr := by
    constructor
    · simp [tr]
    · simp [tr]
    · simp [tr]
    · intro dirs hd
      have e : dirs = [] := List.length_eq_zero_iff.mp hd
      subst dirs
      refine ⟨rfl,?_,fun _ => rfl⟩
      change (true && (real.record.leaf h == real.record.leaf h)) = true
      exact Bool.true_and _ |>.trans (beq_iff_eq.mpr rfl)
  have trusted : FaultAuthenticity h auth 42 tr inp.faultKind := by
    constructor
    · simp [auth]
    · intro o present _
      cases present
      rintro ⟨a,b,c,e,ab,ce,ne,eq⟩
      simp only [tr,real,FaultOpening.calls,FaultRecord.calls,FaultRecord.blocks,
        merkleInputs,List.append_nil,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ab ce
      rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        rcases ce with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [z,d,h] at ne eq
  exact ⟨honest,trusted,settleAttributedFault_never_slashes_honest_solver h auth inp tr honest trusted⟩

end Aurora.Protocol.CustodyAndSettlement
end
