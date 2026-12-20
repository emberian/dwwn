module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Blender.SceneAndAffordance
public import Aurora.OS.Kernel.MerkleCert
public import Aurora.Core.BunchedUmem.GuardedWrite

/-!
# Attenuated workspace forks

A fork is a wire disclosure of a guarded spatial view. Internal nodes use the
kernel's four binary levels per nibble. The client receives only the digest
of each hidden subtree. No collision or hiding assumption is needed for
the forward simulation. In particular a digest may still reveal equality.
-/

public section
namespace Aurora.OS.BlenderGrove
open Aurora.Core.Umem

structure FrustumMembrane where
  read : SupportSet
  write : SupportSet

@[expose] def FrustumMembrane.allowsRead (m : FrustumMembrane) (p : NibPath) : Bool :=
  pathSelected m.read p

@[expose] def FrustumMembrane.allowsEdit (m : FrustumMembrane) (p : NibPath) : Bool :=
  m.allowsRead p && pathSelected m.write p

/-- Lossless field framing. No natural number is narrowed to a machine word. -/
@[expose] def frameExclusive : ExclKind → List Nat
  | .anchoredCell d => 0 :: d.data.toList.map UInt8.toNat
  | .rwTwistPage n => [1,n]
  | .soonSlot i g => [2,i,g]
  | .inFlightLease i g => [3,i,g]
  | .reuseCredit n => [4,n]
  | .parkedSlot i g => [5,i,g]
  | .padTicket n => [6,n]
  | .retiredPad n => [7,n]

@[expose] def radixRoot (H : Compress384) (gb gl bank : Nat) (s : Nib → Digest384) : Digest384 :=
  H (CapDigestTrace.fields H [3,gb,gl,bank]).root (capNode16SpineRoot H s)

@[expose] def umemRoot (H : Compress384) : UmemView → Digest384
  | .hole => (CapDigestTrace.fields H [0]).root
  | .roSensory d => (CapDigestTrace.fields H (1 :: d.data.toList.map UInt8.toNat)).root
  | .exclLeaf k => (CapDigestTrace.fields H (2 :: frameExclusive k)).root
  | .capNode gb gl b s => radixRoot H gb gl b fun i => umemRoot H (s i)

/-- Disclosure format only. Hidden payloads occupy six words, with no
pointer to the source. Fully disclosed subtrees use the existing carrier. -/
inductive FrustumPacket where
  | blindSibling (digest : Digest384)
  | visible (tree : UmemView)
  | branch (gb gl bank : Nat) (slots : Nib → FrustumPacket)

/-- Materialize all child packets before exporting the slot accessor, so
a closure over the original sibling selector does not escape the fork. -/
@[expose] def packetSlots (f : Nib → FrustumPacket) : Nib → FrustumPacket :=
  let children := Vector.ofFn f
  fun i => children[i.val]

theorem packetSlots_eq (f : Nib → FrustumPacket) : packetSlots f = f := by
  funext i
  simp only [packetSlots, Vector.getElem_ofFn]

/-- Residual read cone after crossing a compressed guard. A grant on an
ancestor must stay live through every further slot. -/
@[expose] def descendCone (S : SupportSet) : NibPath → SupportSet
  | [] => S
  | i :: p => if hasRootPath S then [[]] else descendCone (stepSupport i S) p

theorem descendCone_select (S : SupportSet) (g p : NibPath) :
    pathSelected (descendCone S g) p = pathSelected S (g ++ p) := by
  induction g generalizing S with
  | nil => rfl
  | cons i g ih =>
    rw [descendCone, List.cons_append, pathSelected]
    cases h : hasRootPath S with
    | true => cases p <;> rfl
    | false => exact ih (stepSupport i S)

/-- Only a partially selected branch needs a skeleton. An entirely
off-frustum guard (including its bank) is replaced by one stub. -/
@[expose] def disclose (H : Compress384) (S : SupportSet) : UmemView → FrustumPacket
  | .capNode gb gl b s =>
    let T := descendCone S (guardBitsToNibs gb gl)
    if T.isEmpty then .blindSibling (umemRoot H (.capNode gb gl b s))
    else if hasRootPath T then .visible (.capNode gb gl b s)
    else .branch gb gl b (packetSlots fun i => disclose H (stepSupport i T) (s i))
  | v => if hasRootPath S then .visible v else .blindSibling (umemRoot H v)

@[expose] def frustumDarken (H : Compress384) (m : FrustumMembrane) (v : UmemView) :=
  disclose H m.read v

@[expose] def FrustumPacket.root (H : Compress384) : FrustumPacket → Digest384
  | .blindSibling d => d
  | .visible v => umemRoot H v
  | .branch gb gl b s => radixRoot H gb gl b fun i => root H (s i)

theorem disclose_root (H : Compress384) (S : SupportSet) (v : UmemView) :
    (disclose H S v).root H = umemRoot H v := by
  induction v generalizing S with
  | hole | roSensory | exclLeaf =>
    simp only [disclose]
    split <;> rfl
  | capNode gb gl b s ih =>
    simp only [disclose, packetSlots_eq]
    split
    · rfl
    split
    · rfl
    rw [FrustumPacket.root, umemRoot]
    exact congrArg (radixRoot H gb gl b) (funext fun i => ih i _)

theorem frustumDarken_preserves_merkle_root (H : Compress384) (m : FrustumMembrane)
    (v : UmemView) : (frustumDarken H m v).root H = umemRoot H v :=
  disclose_root H m.read v

theorem offFrustum_single_stub (H : Compress384) (v : UmemView) :
    disclose H [] v = .blindSibling (umemRoot H v) := by
  cases v with
  | hole | roSensory | exclLeaf => rfl
  | capNode gb gl b s =>
    have empty (g : NibPath) : descendCone [] g = [] := by
      induction g with
      | nil => rfl
      | cons _ _ ih => exact ih
    simp only [disclose, empty, List.isEmpty, ↓reduceIte]

/-- Client lookup. A blind node never answers a read, even at its root. -/
@[expose] def FrustumPacket.lookup (p : NibPath) : FrustumPacket → Option ExclKind
  | .blindSibling _ => none
  | .visible v => guardedExclAt p v
  | .branch gb gl _ s =>
    match stripGuardNibs (guardBitsToNibs gb gl) p with
    | some (i :: rest) => lookup rest (s i)
    | _ => none

theorem disclose_lookup (H : Compress384) (S : SupportSet) (v : UmemView) (p : NibPath) :
    (disclose H S v).lookup p =
      if pathSelected S p then guardedExclAt p v else none := by
  induction v generalizing S p with
  | hole | roSensory | exclLeaf =>
    cases p <;> cases h : hasRootPath S <;>
      simp only [disclose, h, FrustumPacket.lookup, Bool.false_eq_true, ↓reduceIte,
        pathSelected, Bool.false_or, Bool.true_or] <;> first | rfl | split <;> rfl
  | capNode gb gl b s ih =>
    simp only [disclose, packetSlots_eq]
    generalize ht : descendCone S (guardBitsToNibs gb gl) = T
    cases hp : stripGuardNibs (guardBitsToNibs gb gl) p with
    | none =>
      split <;> (repeat' split) <;>
        simp only [FrustumPacket.lookup, guardedExclAt_capNode, hp]
    | some rest =>
      have hs : pathSelected S p = pathSelected T rest := by
        rw [stripGuardNibs_eq_some_imp _ _ _ hp, ← descendCone_select, ht]
      rw [hs]
      cases T with
      | nil =>
        have miss (xs : NibPath) : pathSelected [] xs = false := by
          induction xs with
          | nil => rfl
          | cons _ _ ih => exact ih
        rw [miss]; rfl
      | cons a as =>
        simp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte]
        cases h : hasRootPath (a :: as) with
        | true =>
          have hit : pathSelected (a :: as) rest = true := by
            cases rest <;> simp only [pathSelected, h, Bool.true_or]
          rw [hit]; rfl
        | false =>
          cases rest with
          | nil => simp only [FrustumPacket.lookup, hp, pathSelected, h,
              Bool.false_eq_true, ↓reduceIte]
          | cons i r =>
            simp only [FrustumPacket.lookup, hp, guardedExclAt_capNode, pathSelected, h,
              Bool.false_eq_true, ↓reduceIte, Bool.false_or]
            exact ih i _ _

/-- Patching a fork never rewrites a blind node. -/
@[expose] def FrustumPacket.patch (p : NibPath) (k : ExclKind) : FrustumPacket → FrustumPacket
  | .blindSibling d => .blindSibling d
  | .visible v => .visible (writeExcl p (some k) v)
  | .branch gb gl b s =>
    match stripGuardNibs (guardBitsToNibs gb gl) p with
    | some (i :: rest) =>
      .branch gb gl b fun j => if j = i then patch rest k (s i) else s j
    | _ => .branch gb gl b s

/-- Erase every public payload to inspect just the hidden frontier. -/
@[expose] def FrustumPacket.frontier : FrustumPacket → List Digest384
  | .blindSibling d => [d]
  | .visible _ => []
  | .branch _ _ _ s => (List.ofFn fun i => frontier (s i)).flatten

theorem FrustumPacket.patch_frontier (f : FrustumPacket) (p : NibPath) (k : ExclKind) :
    (f.patch p k).frontier = f.frontier := by
  induction f generalizing p with
  | blindSibling | visible => rfl
  | branch gb gl b s ih =>
    rw [patch]
    split
    · rename_i i r _
      rw [frontier, frontier]
      apply congrArg List.flatten
      apply congrArg List.ofFn
      funext j
      by_cases he : j = i
      · subst j; simp only [↓reduceIte, ih]
      · simp only [he, ↓reduceIte]
    · rfl

theorem disclose_patch (H : Compress384) (S : SupportSet) (v : UmemView) (p : NibPath)
    (old k : ExclKind) (h : (disclose H S v).lookup p = some old) :
    (disclose H S v).patch p k = disclose H S (writeExcl p (some k) v) := by
  induction v generalizing S p with
  | hole | roSensory =>
    rw [disclose_lookup] at h
    split at h
    · first | cases h | rw [guardedExclAt_roSensory] at h; cases h
    · cases h
  | exclLeaf =>
    simp only [disclose] at h ⊢
    split at h
    · rename_i hs
      cases p <;> simp only [writeExcl, List.isEmpty, ↓reduceIte, Bool.false_eq_true,
        disclose, hs, FrustumPacket.patch]
    · cases h
  | capNode gb gl b s ih =>
    rw [writeExcl]
    cases hp : stripGuardNibs (guardBitsToNibs gb gl) p with
    | none =>
      rw [disclose_lookup, guardedExclAt_capNode, hp] at h
      split at h <;> cases h
    | some r =>
      cases r with
      | nil =>
        rw [disclose_lookup, guardedExclAt_capNode, hp] at h
        split at h <;> cases h
      | cons i r =>
        simp only [disclose, packetSlots_eq] at h ⊢
        split at h
        · cases h
        · rename_i hn
          simp only [hn, Bool.false_eq_true, ↓reduceIte]
          split at h
          · rename_i hv
            simp only [hv, ↓reduceIte, FrustumPacket.patch, writeExcl, hp]
          · rename_i hv
            simp only [hv, Bool.false_eq_true, ↓reduceIte, FrustumPacket.patch, FrustumPacket.lookup, hp] at h ⊢
            apply congrArg (FrustumPacket.branch gb gl b)
            funext j
            by_cases he : j = i
            · subst j
              simp only [↓reduceIte]
              exact ih i _ _ h
            · simp only [he, ↓reduceIte]

/-- A compare-and-swap on one existing scene cell. A branch has no
operation to create a pad, lease, capability or fresh exclusive address. -/
structure ReanchoredFPU where
  path : NibPath
  before : ByteArray
  after : ByteArray

/-- Use the live projection as the new base. Disjoint changes can thus
be incorporated, while a concurrent change to this cell fails closed. -/
@[expose] def reanchorFpuCommit (H : Compress384) (m : FrustumMembrane)
    (liveRoot : Digest384) (f : FrustumPacket) (a : ReanchoredFPU) : Option FrustumPacket :=
  if m.allowsEdit a.path ∧ f.root H = liveRoot ∧
      f.lookup a.path = some (.anchoredCell a.before) then
    some (f.patch a.path (.anchoredCell a.after))
  else none

theorem reanchorFpuCommit_admits_iff (H : Compress384) (m : FrustumMembrane)
    (root : Digest384) (v : UmemView) (a : ReanchoredFPU) :
    (reanchorFpuCommit H m root (frustumDarken H m v) a).isSome = true ↔
      m.allowsEdit a.path = true ∧ umemRoot H v = root ∧
      guardedExclAt a.path v = some (.anchoredCell a.before) := by
  simp only [reanchorFpuCommit, frustumDarken, disclose_root, disclose_lookup,
    FrustumMembrane.allowsEdit, FrustumMembrane.allowsRead, Bool.and_eq_true]
  cases pathSelected m.read a.path <;> simp

/-- Host-side spatial pushout. Keep the original frame and reject an
edit whose new resource identity is already held anywhere in the world. -/
@[expose] def patchPushout (m : FrustumMembrane) (v : UmemView) (a : ReanchoredFPU) :
    Option UmemView :=
  if m.allowsEdit a.path ∧ guardedExclAt a.path v = some (.anchoredCell a.before) then
    checkedViewOp (writeExcl a.path (some (.anchoredCell a.after)) (restrictView m.write v))
      (complementView m.write v)
  else none

/-- Client and host commute for every admitted edit. The host need not
reveal the frame for the client to compute the new commitment. -/
theorem reanchoredFpu_blind_sibling_confidential_and_valid (H : Compress384)
    (m : FrustumMembrane) (v : UmemView) (a : ReanchoredFPU)
    (ha : m.allowsEdit a.path = true)
    (hold : guardedExclAt a.path v = some (.anchoredCell a.before)) :
    let next := writeExcl a.path (some (.anchoredCell a.after)) v
    let fork := frustumDarken H m v
    let edited := frustumDarken H m next
    reanchorFpuCommit H m (umemRoot H v) fork a = some edited ∧
    edited.frontier = fork.frontier ∧ edited.root H = umemRoot H next ∧
    patchPushout m v a = (some next).filter uniqueResourceIds ∧
    ∀ q, guardedReads q next =
      if q = a.path then (some (.anchoredCell a.after), none) else guardedReads q v := by
  intro next fork edited
  have both := ha
  simp only [FrustumMembrane.allowsEdit, Bool.and_eq_true] at both
  obtain ⟨hr, hw⟩ := both
  have read : fork.lookup a.path = some (.anchoredCell a.before) := by
    change pathSelected m.read a.path = true at hr
    rw [show fork = disclose H m.read v from rfl, disclose_lookup, hr, ite_eq_left rfl, hold]
  have step : fork.patch a.path (.anchoredCell a.after) = edited :=
    disclose_patch H m.read v a.path _ _ read
  have own : guardedExclAt a.path (restrictView m.write v) = some (.anchoredCell a.before) := by
    rw [exclAt_restrictView, hw, ite_eq_left rfl, hold]
  refine ⟨?_, step ▸ FrustumPacket.patch_frontier fork a.path (.anchoredCell a.after),
    frustumDarken_preserves_merkle_root H m next, ?_, guardedReads_writeExcl _ _ _ _ hold⟩
  · rw [reanchorFpuCommit, ite_eq_left ⟨ha, frustumDarken_preserves_merkle_root H m v, read⟩, step]
  · rw [patchPushout, ite_eq_left ⟨ha, hold⟩, checkedViewOp,
      viewOp_writeExcl _ _ _ _ _ _ own (splitView_support_valid m.write v)]


/-- A valid sibling write may change the trusted root, but cannot
invalidate the branch. Use its new blind frontier without replaying the
sibling preimage on the client. -/
theorem reanchor_after_disjoint_write (H : Compress384) (m : FrustumMembrane)
    (v : UmemView) (a : ReanchoredFPU) (q : NibPath) (old : ExclKind)
    (replacement : Option ExclKind) (ha : m.allowsEdit a.path = true)
    (hold : guardedExclAt a.path v = some (.anchoredCell a.before))
    (live : guardedExclAt q v = some old) (disjoint : a.path ≠ q) :
    let fresh := writeExcl q replacement v
    let next := writeExcl a.path (some (.anchoredCell a.after)) fresh
    reanchorFpuCommit H m (umemRoot H fresh) (frustumDarken H m fresh) a =
      some (frustumDarken H m next) ∧
    patchPushout m fresh a = (some next).filter uniqueResourceIds ∧
    guardedReads q next = (replacement, none) := by
  intro fresh next
  have hit := guardedReads_writeExcl q replacement v old live a.path
  rw [ite_eq_right disjoint, guardedReads_excl hold] at hit
  have localHit : guardedExclAt a.path fresh = some (.anchoredCell a.before) :=
    congrArg Prod.fst hit
  obtain ⟨client, _, _, host, reads⟩ :=
    reanchoredFpu_blind_sibling_confidential_and_valid H m fresh a ha localHit
  refine ⟨client, host, ?_⟩
  rw [reads q, ite_eq_right (Ne.symm disjoint), guardedReads_writeExcl _ _ _ _ live,
    ite_eq_left rfl]

/-! ## Explicit socket authority -/

/-- Only a name in the host cap space. Epochs, policies and the route
are resolved anew at each dial and are never carried by the asset. -/
structure CapSlot where
  path : NibPath

structure NetcapConnector where
  banks : SpaceBankTable
  nodes : Nat → Option CapNode16
  policy : MembranePolicy
  hops : Nat
  root : Nat
  interfaceVk : Digest256

/-- A dial is an externally visible write with a mandatory tag, right
and nonzero charge. Require an exact mount, disallowing an asset-chosen
suffix even when that suffix would be routable by ordinary IPC. -/
@[expose] def NetcapConnector.dial (c : NetcapConnector) (slot : Option CapSlot)
    (target : Nat × NibPath) (now : Nat) (sc : SchedCtx) : Option SchedCtx :=
  match slot with
  | none => none
  | some cap =>
    match resolveCap c.banks c.nodes c.policy c.hops c.root cap.path with
    | .remote pid pre vk [] m _ =>
      if (pid, pre) = target ∧ digest256Eq vk c.interfaceVk ∧ m.allows 0 1 1 true then
        consumeWcet sc now 1
      else none
    | _ => none

theorem NetcapConnector.no_ambient_dial (c : NetcapConnector) (slot : Option CapSlot)
    (target : Nat × NibPath) (now : Nat) (sc next : SchedCtx) :
    c.dial slot target now sc = some next ↔
      ∃ cap m epoch, slot = some cap ∧
        resolveCap c.banks c.nodes c.policy c.hops c.root cap.path =
          .remote target.1 target.2 c.interfaceVk [] m epoch ∧
        m.allows 0 1 1 true = true ∧ consumeWcet sc now 1 = some next := by
  constructor
  · intro ok
    unfold dial at ok
    cases slot with
    | none => contradiction
    | some cap =>
      dsimp only at ok
      split at ok
      · rename_i pid pre vk m epoch live
        split at ok
        · rename_i auth
          obtain ⟨rfl, hkey, allowed⟩ := auth
          have eq := (digest256Eq_eq_true_iff _ _).mp hkey
          subst vk
          exact ⟨cap, m, epoch, rfl, live, allowed, ok⟩
        · contradiction
      · contradiction
  · rintro ⟨cap, m, epoch, rfl, live, allowed, charged⟩
    simp only [dial, live, digest256Eq_eq_true_iff, allowed, and_self, ↓reduceIte, charged]

/-- Every emitted dial has an ordinary kernel forwarding derivation. -/
theorem NetcapConnector.forwarded (c : NetcapConnector) (slot : Option CapSlot)
    (target : Nat × NibPath) (now : Nat) (sc next : SchedCtx)
    (ok : c.dial slot target now sc = some next) :
    ∃ cap m, slot = some cap ∧
      admitCapCall c.banks c.nodes c.policy c.hops c.root cap.path c.interfaceVk
        0 1 1 true now sc (fun _ => []) = .forwardRemote target.1 target.2 m next := by
  obtain ⟨cap, m, epoch, h, live, allowed, charged⟩ :=
    (c.no_ambient_dial slot target now sc next).mp ok
  refine ⟨cap, m, h, ?_⟩
  simp only [admitCapCall, live, (digest256Eq_eq_true_iff _ _).mpr rfl, allowed,
    Bool.and_self, ↓reduceIte, charged, List.append_nil]

open CapChecks in
theorem dial_current_epoch_only :
    let c : NetcapConnector := ⟨banks, nodes, policy, 1, 0, vk⟩
    let dead := { c with banks := { banks with epochs := revokeEpochSlot banks.epochs 0 } }
    (c.dial (some ⟨[2]⟩) (7, [3]) 0 budget).isSome = true ∧
    c.dial (some ⟨[2]⟩) (7, [4]) 0 budget = none ∧
    dead.dial (some ⟨[2]⟩) (7, [3]) 0 budget = none ∧
    c.dial none (7, [3]) 0 budget = none := by
  decide +kernel

/-! ## Inbound proposals -/

/-- Policy, operator identity, grant, and crank cost come from the host.
Only the proposed edit and the support stamp come from the model. -/
structure HobGate where
  membrane : FrustumMembrane
  supportRoot : Digest384
  operator : Nat
  grant : Nat
  wcet : Nat
  confirmFor : NibPath → Bool

structure HobProposal where
  viewSupportDigest : Digest384
  edit : ReanchoredFPU

inductive HobResult where
  | rejected
  | confirmFor (operator : Nat) (proposal : HobProposal)
  | preview (branch : FrustumPacket) (remaining : Nat)

@[expose] def HobGate.agentRule (g : HobGate) (a : ReanchoredFPU) : GatedAffordance UmemView :=
  { opId := g.operator
    kind := .rule g.wcet
    requiredCap := g.grant
    isAmendable := false
    poll := fun _ _ => g.membrane.allowsEdit a.path
    exec := fun v => patchPushout g.membrane v a }

/-- Bind the physical fork commitment (including hidden siblings) to
the host's logical root for ranked support and derived-cell openings. -/
@[expose] def viewSupportDigest (H : Compress384) (physical supportIndex : Digest384) :
    Digest384 := H physical supportIndex

@[expose] def since (H : Compress384) (g : HobGate) (v : UmemView) (cap budget : Nat)
    (p : HobProposal) : Option (FrustumPacket × Nat) :=
  if p.viewSupportDigest = viewSupportDigest H ((frustumDarken H g.membrane v).root H) g.supportRoot then
    (invokeAffordance .automatedAgent cap (g.agentRule p.edit) v budget).map fun r =>
      (frustumDarken H g.membrane r.1, r.2)
  else none

/-- No commit constructor is exposed. The high authority branch returns
the exact proposal for the trusted display, withholding its preview. -/
@[expose] def hob (H : Compress384) (g : HobGate) (v : UmemView) (cap budget : Nat)
    (p : HobProposal) : HobResult :=
  match since H g v cap budget p with
  | none => .rejected
  | some (fork, remaining) =>
    if g.confirmFor p.edit.path then .confirmFor g.operator p else .preview fork remaining

theorem hob_rejects_stale (H : Compress384) (g : HobGate) (v : UmemView)
    (cap budget : Nat) (p : HobProposal) (stale : p.viewSupportDigest ≠ viewSupportDigest H (umemRoot H v) g.supportRoot) :
    hob H g v cap budget p = .rejected := by
  simp only [hob, since, frustumDarken_preserves_merkle_root, stale, ↓reduceIte]

theorem hob_high_authority_halts (H : Compress384) (g : HobGate) (v : UmemView)
    (cap budget : Nat) (p : HobProposal) (high : g.confirmFor p.edit.path = true) :
    hob H g v cap budget p = .rejected ∨
      hob H g v cap budget p = .confirmFor g.operator p := by
  unfold hob
  split
  · exact Or.inl rfl
  · exact Or.inr (ite_eq_left high)

theorem hob_preview_sound (H : Compress384) (g : HobGate) (v : UmemView)
    (cap budget : Nat) (p : HobProposal) (f : FrustumPacket) (rem : Nat)
    (ok : hob H g v cap budget p = .preview f rem) :
    p.viewSupportDigest = viewSupportDigest H (umemRoot H v) g.supportRoot ∧ cap = g.grant ∧
    g.confirmFor p.edit.path = false ∧ rem + g.wcet = budget ∧
    ∃ next, patchPushout g.membrane v p.edit = some next ∧ f = frustumDarken H g.membrane next := by
  unfold hob at ok
  split at ok
  · contradiction
  · rename_i fork remaining step
    split at ok
    · contradiction
    · rename_i low
      cases ok
      simp only [since, frustumDarken_preserves_merkle_root, invokeAffordance,
        HobGate.agentRule, Bool.and_eq_true, beq_iff_eq] at step
      split at step
      · rename_i fresh
        split at step
        · rename_i auth
          split at step
          · rename_i credit
            cases he : patchPushout g.membrane v p.edit with
            | none => rw [he] at step; contradiction
            | some next =>
              simp only [he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at step
              exact ⟨fresh, auth.1, Bool.eq_false_iff.mpr low,
                step.2 ▸ Nat.sub_add_cancel credit, next, rfl, step.1.symm⟩
          · contradiction
        · contradiction
      · contradiction

/-- A live, funded, spatially admissible proposal actually goes through
the common operator gate. Consent is requested only for a feasible edit. -/
theorem hob_admitted_edit (H : Compress384) (g : HobGate) (v : UmemView)
    (budget : Nat) (p : HobProposal)
    (fresh : p.viewSupportDigest = viewSupportDigest H (umemRoot H v) g.supportRoot)
    (credit : g.wcet ≤ budget)
    (ha : g.membrane.allowsEdit p.edit.path = true)
    (hold : guardedExclAt p.edit.path v = some (.anchoredCell p.edit.before))
    (legal : uniqueResourceIds
      (writeExcl p.edit.path (some (.anchoredCell p.edit.after)) v) = true) :
    hob H g v g.grant budget p =
      if g.confirmFor p.edit.path then .confirmFor g.operator p else
        .preview ((frustumDarken H g.membrane v).patch p.edit.path
          (.anchoredCell p.edit.after)) (budget - g.wcet) := by
  obtain ⟨_, _, _, host, _⟩ :=
    reanchoredFpu_blind_sibling_confidential_and_valid H g.membrane v p.edit ha hold
  have read : (disclose H g.membrane.read v).lookup p.edit.path =
      some (.anchoredCell p.edit.before) := by
    simp only [FrustumMembrane.allowsEdit, FrustumMembrane.allowsRead, Bool.and_eq_true] at ha
    rw [disclose_lookup, ite_eq_left ha.1, hold]
  simp only [hob, since, disclose_root, fresh, ↓reduceIte, invokeAffordance,
    HobGate.agentRule, beq_self_eq_true, ha, Bool.and_self, credit, host, Option.filter,
    legal, Option.map_some, frustumDarken, disclose_patch _ _ _ _ _ _ read]

/-! ## Outbound facts -/

/-- Identifiers are resolved by the host. A theorem name is never
satisfied by a scene cell carrying the same bytes or conversely. -/
inductive FactId where
  | umem (path : NibPath)
  | leanEnv (declName : String)

structure FactStore where
  membrane : FrustumMembrane
  live : UmemView
  leanEnv : String → Option ByteArray

@[expose] def FactStore.resolve (s : FactStore) : FactId → Option ByteArray
  | .leanEnv name => s.leanEnv name
  | .umem path =>
    if s.membrane.allowsRead path then
      match guardedReads path s.live with
      | (some (.anchoredCell d), _) | (_, some d) => some d
      | _ => none
    else none

/-- Only exact quoted facts cross the boundary. A digest of a true
statement cannot bless a different model-authored paraphrase. -/
structure AnchoredQuote where
  fact : FactId
  quoted : String
  stamp : Digest384

@[expose] def factDigest (H : Compress384) (data : ByteArray) : Digest384 :=
  (CapDigestTrace.fields H (4 :: data.data.toList.map UInt8.toNat)).root

@[expose] def AnchoredQuote.valid (H : Compress384) (s : FactStore) (q : AnchoredQuote) : Bool :=
  decide (s.resolve q.fact = some q.quoted.toUTF8 ∧
    q.stamp = factDigest H q.quoted.toUTF8)

/-- The fact-bearing part of an annotation or summary is a nonempty
sequence of checked claims. A failed claim rejects the entire emission. -/
@[expose] def enchant (H : Compress384) (s : FactStore) (facts : List AnchoredQuote) :
    Option (List AnchoredQuote) :=
  if !facts.isEmpty && facts.all (AnchoredQuote.valid H s) then some facts else none

theorem enchant_receipts (H : Compress384) (s : FactStore) (facts : List AnchoredQuote) :
    enchant H s facts = some facts ↔
      facts ≠ [] ∧ ∀ q ∈ facts, s.resolve q.fact = some q.quoted.toUTF8 ∧
        q.stamp = factDigest H q.quoted.toUTF8 := by
  simp [enchant, AnchoredQuote.valid, List.all_eq_true]

theorem enchant_rejects_unanchored_hallucinated_fact (H : Compress384)
    (s : FactStore) (facts : List AnchoredQuote) (q : AnchoredQuote)
    (member : q ∈ facts) (bad : s.resolve q.fact ≠ some q.quoted.toUTF8 ∨
      q.stamp ≠ factDigest H q.quoted.toUTF8) :
    enchant H s facts = none := by
  have deny : enchant H s facts ≠ some facts := by
    intro ok
    have receipt := ((enchant_receipts H s facts).mp ok).2 q member
    exact bad.elim (· receipt.1) (· receipt.2)
  unfold enchant at deny ⊢
  split
  · rename_i h
    exact False.elim (deny (ite_eq_left h))
  · rfl

end Aurora.OS.BlenderGrove
end
