module
/- Released under the GNU Affero General Public License v3.0. -/

public import Aurora.Proof.Fp61Cancel
public import Aurora.Proof.LatticeBackends.FiniteSums
public import Aurora.Protocol.Custody.BeltLatchWal

/-!
# Authenticated DORAM path operations and RAG revocation

A quorum is selected **before** fresh additive point keys are made, so every
size-t subset can serve. Authenticated seat identities are supplied by MPC.
This implements the full-vector FSS baseline over a single binary-tree path,
with replicated ciphertexts, one word per bucket. Expand blocks wordwise.
Verification, key slots and path-local targeting are private MPC operations.
The position map, fresh random path assignment and eviction scheduler are
external. No compact DPF or access-pattern theorem for that scheduler is assumed.

The two independent affine MAC planes protect the masked reconstruction.
The public view before opening is exactly the wire plus the acceptance bit.
Random tapes (including key slots) must be independent, uniform, one-use and
securely discarded. A snapshot of an old pad is outside the erasure model.
-/

public section

namespace Aurora.Protocol.Agency

open Aurora.Core.Syntax Aurora.Proof.MBP
open Aurora.Proof.LatticeBackends (finSum_delta finSum_swap finSum_mul_right)
open Aurora.Protocol.CustodyAndSettlement

local notation "F" => Fp61.ringModel

variable {d n t : Nat}

private theorem sub_add (x y : Fp61) : (F).add ((F).ringSub x y) y = x := by
  rw [Aurora.Prelude.CommRingModel.ringSub, (F).add_assoc, (F).add_left_neg, (F).add_zero]

private theorem add_sub (x y : Fp61) : (F).ringSub ((F).add x y) y = x := by
  rw [Aurora.Prelude.CommRingModel.ringSub, (F).add_assoc, (F).add_right_neg, (F).add_zero]

/-- Shift the pad when replacing a secret, keeping its masked value unchanged. -/
@[expose] def rekeyPad (x y r : Fp61) : Fp61 := (F).ringSub ((F).add x r) y

theorem rekeyPad_same_wire (x y r : Fp61) : (F).add y (rekeyPad x y r) = (F).add x r := by
  rw [(F).add_comm, rekeyPad, sub_add]

theorem rekeyPad_inverse (x y r : Fp61) : rekeyPad y x (rekeyPad x y r) = r := by
  unfold rekeyPad
  rw [(F).add_comm y, sub_add, (F).add_comm x, add_sub]

/-- One row per authenticated seat. The verifier also checks the configured
threshold against the actual number of rows. -/
structure VeriFSS (n t : Nat) where
  seats : Fin t → Nat
  row : Fin t → Fin n → Fp61

@[expose] def point (k i : Fin n) : Fp61 := if i = k then (F).one else (F).zero

@[expose] def splitPoint (seats : Fin (t+1) → Nat) (k : Fin n)
    (pads : Fin t → Fin n → Fp61) : VeriFSS n (t+1) :=
  ⟨seats, consFin (fun i => (F).ringSub (point k i) (finSum (F) fun j => pads j i)) pads⟩

@[expose] def VeriFSS.weight (q : VeriFSS n t) (i : Fin n) : Fp61 :=
  finSum (F) fun s => q.row s i

theorem splitPoint_exact (seats : Fin (t+1) → Nat) (k : Fin n)
    (pads : Fin t → Fin n → Fp61) (i : Fin n) :
    (splitPoint seats k pads).weight i = point k i :=
  sub_add (point k i) (finSum (F) fun j => pads j i)

/-- The missing seat either owns the residual row (none), or one tail
pad (some j). Move the entire selector difference to that seat. -/
@[expose] def coupleRows (x y : Fin n) (missing : Option (Fin t))
    (pads : Fin t → Fin n → Fp61) : Fin t → Fin n → Fp61 :=
  match missing with
  | none => pads
  | some j => fun s i => (F).add (pads s i)
      (if s = j then (F).ringSub (point y i) (point x i) else (F).zero)

theorem coupleRows_inverse (x y : Fin n) (missing : Option (Fin t))
    (pads : Fin t → Fin n → Fp61) :
    coupleRows y x missing (coupleRows x y missing pads) = pads := by
  cases missing with
  | none => rfl
  | some j =>
    funext s i
    by_cases hs : s = j
    · simp only [coupleRows, hs, ↓reduceIte, Aurora.Prelude.CommRingModel.ringSub]
      rw [(F).add_assoc, ← (F).add_assoc ((F).add (point y i) _), (F).add_assoc (point y i),
        (F).add_left_neg, (F).add_zero, (F).add_right_neg, (F).add_zero]
    · simp only [coupleRows, hs, ↓reduceIte, (F).add_zero]

@[expose] def missingSeat : Option (Fin t) → Fin (t+1)
  | none => ⟨0, Nat.zero_lt_succ t⟩
  | some j => j.succ

/-- Against all but one authenticated seat, the joint row view for
any two chosen slots is identical under a permutation of uniform pads. -/
theorem splitPoint_private (seats : Fin (t+1) → Nat) (x y : Fin n) (missing : Option (Fin t))
    (pads : Fin t → Fin n → Fp61) (s : Fin (t+1)) (visible : s ≠ missingSeat missing) :
    (splitPoint seats x pads).row s =
    (splitPoint seats y (coupleRows x y missing pads)).row s := by
  cases missing with
  | none =>
    obtain ⟨s, hs⟩ := s
    cases s with
    | zero => exact False.elim (visible rfl)
    | succ => rfl
  | some j =>
    obtain ⟨s, hs⟩ := s
    funext i
    cases s with
    | zero =>
      let δ := (F).ringSub (point y i) (point x i)
      change (F).ringSub (point x i) (finSum (F) fun k => pads k i) =
        (F).ringSub (point y i) (finSum (F) fun k => (F).add (pads k i)
          (if k = j then δ else (F).zero))
      have hsum := finSum_delta (F) j (fun _ => δ)
      rw [finSum_add (F) (fun k => pads k i) (fun k => if k = j then δ else (F).zero), hsum]
      have h := Aurora.Proof.LatticeBackends.ringSub_add_cancel (F) (point x i)
        (finSum (F) fun k => pads k i) δ
      rw [(F).add_comm (point x i) δ, show (F).add δ (point x i) = point y i from sub_add _ _] at h
      exact h.symm
    | succ k =>
      let l : Fin t := ⟨k, Nat.lt_of_succ_lt_succ hs⟩
      have miss : l ≠ j := fun e => visible (congrArg Fin.succ e)
      change pads l i = (F).add (pads l i)
        (if l = j then (F).ringSub (point y i) (point x i) else (F).zero)
      rw [ite_eq_right miss, (F).add_zero]

@[expose] def VeriFSS.verify (q : VeriFSS n t) (cfg : ThresholdConfig) (k : Fin n) : Bool :=
  cfg.valid && decide (cfg.threshold = t) && decide (List.ofFn q.seats).Nodup &&
    decide (∀ s, q.seats s < cfg.totalParties) && decide (∀ i, q.weight i = point k i)

theorem VeriFSS.verify_exact (q : VeriFSS n t) (cfg : ThresholdConfig) (k : Fin n) :
    q.verify cfg k = true ↔
    (((cfg.valid = true ∧ cfg.threshold = t) ∧ (List.ofFn q.seats).Nodup) ∧
      (∀ s, q.seats s < cfg.totalParties)) ∧ ∀ i, q.weight i = point k i := by
  simp only [VeriFSS.verify, Bool.and_eq_true, decide_eq_true_eq]

theorem VeriFSS.bad_weight_rejected (q : VeriFSS n t) (cfg : ThresholdConfig)
    (k i : Fin n) (bad : q.weight i ≠ point k i) : q.verify cfg k = false := by
  cases h : q.verify cfg k with
  | false => rfl
  | true => exact False.elim (bad (((q.verify_exact cfg k).mp h).2 i))

/-- Each seat performs its own inner product on the replicated ciphertext path. -/
@[expose] def VeriFSS.read (q : VeriFSS n t) (db : Fin n → Fp61) : Fp61 :=
  finSum (F) fun s => finSum (F) fun i => (F).mul (q.row s i) (db i)

/-- Add a secret delta at exactly the shared point. -/
@[expose] def VeriFSS.patch (q : VeriFSS n t) (delta : Fp61) (i : Fin n) : Fp61 :=
  finSum (F) fun s => (F).mul (q.row s i) delta

theorem VeriFSS.patch_exact (q : VeriFSS n t) (cfg : ThresholdConfig) (k : Fin n)
    (ok : q.verify cfg k = true) (delta : Fp61) (i : Fin n) :
    q.patch delta i = if i = k then delta else (F).zero := by
  unfold patch
  rw [← finSum_mul_right]
  change (F).mul (q.weight i) delta = _
  rw [((q.verify_exact cfg k).mp ok).2 i, point]
  split
  · exact (F).one_mul _
  · exact (F).zero_mul _

theorem VeriFSS.read_exact (q : VeriFSS n t) (cfg : ThresholdConfig) (k : Fin n)
    (ok : q.verify cfg k = true) (db : Fin n → Fp61) :
    q.read db = db k := by
  unfold read
  rw [finSum_swap (F) (fun s i => (F).mul (q.row s i) (db i))]
  change finSum (F) (fun i => q.patch (db i) i) = _
  simp only [q.patch_exact cfg k ok, finSum_delta]

/-! ## Two affine planes and exact pre-open coupling -/

abbrev Planes := Fp61 × Fp61

structure OpeningTape where
  pad : Fp61
  offsets : Planes

structure MaskedWord where
  masked : Fp61
  tags : Planes

@[expose] def maskWord (a : Planes) (r : OpeningTape) (x : Fp61) : MaskedWord :=
  ⟨(F).add x r.pad, itMacComputeTag (F) a.1 r.offsets.1 x,
    itMacComputeTag (F) a.2 r.offsets.2 x⟩

@[expose] def planeCheck (a b pad m tag : Fp61) : Bool :=
  decide (itMacMaskedCheckResidual (F) a ((F).ringSub b ((F).mul a pad)) m tag = (F).zero)

@[expose] def openPermit (a : Planes) (r : OpeningTape) (w : MaskedWord) : Bool :=
  planeCheck a.1 r.offsets.1 r.pad w.masked w.tags.1 &&
    planeCheck a.2 r.offsets.2 r.pad w.masked w.tags.2

/-- Arbitrary wire offsets. A strategy may depend on the entire masked wire. -/
@[expose] def injectError (w e : MaskedWord) : MaskedWord :=
  ⟨(F).add w.masked e.masked, (F).add w.tags.1 e.tags.1, (F).add w.tags.2 e.tags.2⟩

private theorem sub_zero_iff (x y : Fp61) : (F).ringSub x y = (F).zero ↔ x = y := by
  constructor
  · intro eq
    rw [← sub_add x y, eq, (F).zero_add]
  · intro eq
    rw [eq, (F).ringSub_self]

theorem openPermit_exact (a : Planes) (r : OpeningTape) (x : Fp61) (e : MaskedWord) :
    openPermit a r (injectError (maskWord a r x) e) = true ↔
      e.tags.1 = (F).mul a.1 e.masked ∧ e.tags.2 = (F).mul a.2 e.masked := by
  simp only [openPermit, planeCheck, injectError, maskWord, Bool.and_eq_true, decide_eq_true_eq,
    itMac_phase1_masked_check_exact_residual, sub_zero_iff]

theorem openPermit_honest (a : Planes) (r : OpeningTape) (x : Fp61) :
    openPermit a r (maskWord a r x) = true := by
  have h := (openPermit_exact a r x ⟨(F).zero, (F).zero, (F).zero⟩).mpr
    ⟨((F).mul_zero _).symm, ((F).mul_zero _).symm⟩
  simpa only [injectError, maskWord, (F).add_zero] using h

/-- For a fixed nonzero value tamper at most one independent key pair can pass. -/
theorem dualPlane_unique_forgery_key (a b : Planes) (r s : OpeningTape) (x y : Fp61)
    (e : MaskedWord) (bad : e.masked ≠ (F).zero)
    (ha : openPermit a r (injectError (maskWord a r x) e) = true)
    (hb : openPermit b s (injectError (maskWord b s y) e) = true) : a = b := by
  obtain ⟨a₁, a₂⟩ := (openPermit_exact _ _ _ _).mp ha
  obtain ⟨b₁, b₂⟩ := (openPermit_exact _ _ _ _).mp hb
  exact Prod.ext (Aurora.Proof.JaggedRound.cancel_fp61 _ _ _ bad (a₁.symm.trans b₁))
    (Aurora.Proof.JaggedRound.cancel_fp61 _ _ _ bad (a₂.symm.trans b₂))

@[expose] def coupleTape (a : Planes) (x y : Fp61) (r : OpeningTape) : OpeningTape :=
  ⟨rekeyPad x y r.pad, rekeyPad ((F).mul a.1 x) ((F).mul a.1 y) r.offsets.1,
    rekeyPad ((F).mul a.2 x) ((F).mul a.2 y) r.offsets.2⟩

@[expose] def preOpen (a : Planes) (r : OpeningTape) (x : Fp61)
    (attack : MaskedWord → MaskedWord) : MaskedWord × Bool :=
  let w := maskWord a r x
  (w, openPermit a r (injectError w (attack w)))

/-- Pointwise two-sided tape bijection, hence SD zero under uniform tapes,
even for a selective abort chosen after seeing the tags. -/
theorem preOpen_sd_zero (a : Planes) (x y : Fp61) (attack : MaskedWord → MaskedWord) :
    (∀ r, coupleTape a y x (coupleTape a x y r) = r) ∧
    (∀ s, coupleTape a x y (coupleTape a y x s) = s) ∧
    ∀ r, preOpen a r x attack = preOpen a (coupleTape a x y r) y attack := by
  refine ⟨fun r => ?_, fun s => ?_, fun r => ?_⟩
  · simp only [coupleTape, rekeyPad_inverse]
  · simp only [coupleTape, rekeyPad_inverse]
  · have hw : maskWord a (coupleTape a x y r) y = maskWord a r x := by
      simp only [maskWord, coupleTape, itMacComputeTag, rekeyPad_same_wire]
    unfold preOpen
    dsimp only
    apply Prod.ext hw.symm
    apply Bool.eq_iff_iff.mpr
    rw [openPermit_exact, openPermit_exact, hw]

/-! ## Binary-tree path access -/

abbrev Node (depth : Nat) := Fin (depth+1) × Nat
abbrev Route (depth : Nat) := Fin (2 ^ depth)

/-- Physical bucket at level i, dropping the low d-i bits of the route. -/
@[expose] def bucket (leaf : Route d) (i : Fin (d+1)) : Node d :=
  (i, leaf.val / 2 ^ (d - i.val))

/-- Only the versioned ciphertext replicas are untrusted. The key slots
and version/tag anchors reside inside the private, rollback-protected MPC
state. The secret affine offsets are indexed by address and generation. -/
structure Replica where
  version : Nat
  ct : Fp61
  deriving DecidableEq

structure RowAuth (depth : Nat) where
  α : Planes
  offset : Node depth → Nat → Planes
  unit : α.1 ≠ (F).zero

@[expose] def RowAuth.seal (a : RowAuth d) (i : Node d) (w : Replica) : Nat × Planes :=
  let b := a.offset i w.version
  (w.version, itMacComputeTag (F) a.α.1 b.1 w.ct, itMacComputeTag (F) a.α.2 b.2 w.ct)

structure MaliciousTreeRam (depth : Nat) where
  replica : Node depth → Replica
  key : Node depth → Option Fp61
  auth : RowAuth depth
  anchor : Node depth → Nat × Planes

@[expose] def authentic (ram : MaliciousTreeRam d) (i : Node d) : Prop :=
  ram.auth.seal i (ram.replica i) = ram.anchor i

instance (ram : MaliciousTreeRam d) (i : Node d) : Decidable (authentic ram i) :=
  inferInstanceAs (Decidable (ram.auth.seal i (ram.replica i) = ram.anchor i))

@[expose] def pathIntact (ram : MaliciousTreeRam d) (route : Route d) : Bool :=
  decide (∀ i, authentic ram (bucket route i))

theorem RowAuth.seal_binding (a : RowAuth d) (i : Node d) (x y : Replica)
    (h : a.seal i x = a.seal i y) : x = y := by
  obtain ⟨v, x⟩ := x
  obtain ⟨w, y⟩ := y
  simp only [RowAuth.seal, Prod.mk.injEq] at h
  obtain ⟨rfl, h₁, _⟩ := h
  have eq := congrArg (fun z => (F).ringSub z (a.offset i v).1) h₁
  simp only [itMacComputeTag, add_sub] at eq
  rw [(F).mul_comm _ x, (F).mul_comm _ y] at eq
  rw [Aurora.Proof.JaggedRound.cancel_fp61 _ _ _ a.unit eq]

/-- A changed version or ciphertext, even in another bucket of the same
path, aborts before the secret slot can influence the MAC ceremony. -/
theorem replica_tamper_rejected (ram : MaliciousTreeRam d) (route : Route d)
    (ok : pathIntact ram route = true) (other : Node d → Replica) (i : Fin (d+1))
    (bad : other (bucket route i) ≠ ram.replica (bucket route i)) :
    pathIntact { ram with replica := other } route = false := by
  simp only [pathIntact, decide_eq_true_eq, decide_eq_false_iff_not] at ok ⊢
  intro good
  exact bad (ram.auth.seal_binding _ _ _ ((good i).trans (ok i).symm))

@[expose] def readRag (ram : MaliciousTreeRam d) (id : Node d) : Option Fp61 :=
  if authentic ram id then (ram.key id).map fun r => (F).ringSub (ram.replica id).ct r
  else none

@[expose] def shredRagLeafKey (ram : MaliciousTreeRam d) (id : Node d) : MaliciousTreeRam d :=
  { ram with key := fun i => if i = id then none else ram.key i }

theorem shredRagLeafKey_revoked (ram : MaliciousTreeRam d) (id : Node d) :
    readRag (shredRagLeafKey ram id) id = none := by
  simp only [shredRagLeafKey, readRag, ↓reduceIte, Option.map_none, ite_self]

theorem shredRagLeafKey_frame (ram : MaliciousTreeRam d) (id j : Node d) (h : j ≠ id) :
    (shredRagLeafKey ram id).replica = ram.replica ∧
    readRag (shredRagLeafKey ram id) j = readRag ram j := by
  simp only [readRag, shredRagLeafKey, authentic, h, ↓reduceIte]
  exact ⟨trivial, rfl⟩

structure PathRequest (d t : Nat) where
  route : Route d
  slot : Fin (d+1)
  fss : VeriFSS (d+1) t

@[expose] def PathRequest.target (q : PathRequest d t) : Node d := bucket q.route q.slot

@[expose] def PathRequest.fetch (q : PathRequest d t) (ram : MaliciousTreeRam d) : Fp61 :=
  q.fss.read fun i => (ram.replica (bucket q.route i)).ct

/-- The caller sees no unmasked response and receives no write authority on
abort. One-use MAC keys/tapes are supplied by the caller's preprocessing. -/
@[expose] def guardPath (cfg : ThresholdConfig) (ram : MaliciousTreeRam d) (q : PathRequest d t)
    (a : Planes) (r : OpeningTape) (attack : MaskedWord → MaskedWord) : Option Fp61 :=
  if q.fss.verify cfg q.slot && pathIntact ram q.route then
    let w := maskWord a r (q.fetch ram)
    let received := injectError w (attack w)
    if openPermit a r received then some ((F).ringSub received.masked r.pad) else none
  else none

@[expose] def noFault : MaskedWord → MaskedWord := fun _ => ⟨(F).zero, (F).zero, (F).zero⟩

theorem guardPath_honest (cfg : ThresholdConfig) (ram : MaliciousTreeRam d) (q : PathRequest d t)
    (a : Planes) (r : OpeningTape) (ok : q.fss.verify cfg q.slot = true)
    (intact : pathIntact ram q.route = true) :
    guardPath cfg ram q a r noFault = some (ram.replica q.target).ct := by
  have hw (w : MaskedWord) : injectError w (noFault w) = w := by
    simp only [injectError, noFault, (F).add_zero]
  simp only [guardPath, ok, intact, Bool.and_self, ↓reduceIte, hw, openPermit_honest]
  change some ((F).ringSub ((F).add (q.fetch ram) r.pad) r.pad) = _
  rw [add_sub, PathRequest.fetch, q.fss.read_exact cfg q.slot ok]
  rfl

/-- Failure of just the second plane blocks opening even when the first passes. -/
theorem guardPath_second_plane_rejected (cfg : ThresholdConfig) (ram : MaliciousTreeRam d)
    (q : PathRequest d t) (a : Planes) (r : OpeningTape) (attack : MaskedWord → MaskedWord)
    (bad : let e := attack (maskWord a r (q.fetch ram))
           e.tags.2 ≠ (F).mul a.2 e.masked) :
    guardPath cfg ram q a r attack = none := by
  unfold guardPath
  split
  · dsimp only
    split
    · rename_i pass
      exact False.elim (bad (((openPermit_exact _ _ _ _).mp pass).2))
    · rfl
  · rfl

@[expose] def readPath (cfg : ThresholdConfig) (ram : MaliciousTreeRam d) (q : PathRequest d t)
    (a : Planes) (r : OpeningTape) (attack : MaskedWord → MaskedWord) : Option Fp61 := do
  let ct ← guardPath cfg ram q a r attack
  let pad ← ram.key q.target
  return (F).ringSub ct pad

theorem readPath_exact (cfg : ThresholdConfig) (ram : MaliciousTreeRam d) (q : PathRequest d t)
    (a : Planes) (r : OpeningTape) (ok : q.fss.verify cfg q.slot = true)
    (intact : pathIntact ram q.route = true) :
    readPath cfg ram q a r noFault = readRag ram q.target := by
  have good : ∀ i, authentic ram (bucket q.route i) := of_decide_eq_true intact
  rw [readPath, guardPath_honest cfg ram q a r ok intact, readRag, ite_eq_left (show authentic ram q.target from good q.slot)]
  cases ram.key q.target <;> rfl

theorem shredded_readPath_rejected (cfg : ThresholdConfig) (ram : MaliciousTreeRam d)
    (q : PathRequest d t) (a : Planes) (r : OpeningTape) (attack : MaskedWord → MaskedWord) :
    readPath cfg (shredRagLeafKey ram q.target) q a r attack = none := by
  unfold readPath
  cases guardPath cfg (shredRagLeafKey ram q.target) q a r attack with
  | none => rfl
  | some v =>
    have e : (shredRagLeafKey ram q.target).key q.target = none := by
      simp only [shredRagLeafKey, ↓reduceIte]
    rw [e]
    rfl

/-- Every bucket, including tombstones, gets a new version and fresh
independent field pad. Non-target live keys rotate by the same offset. -/
@[expose] def commitPath (ram : MaliciousTreeRam d) (route : Route d) (k : Fin (d+1))
    (raw fresh : Fin (d+1) → Fp61) : MaliciousTreeRam d :=
  let row := fun i : Node d => Replica.mk ((ram.replica i).version + 1)
    ((F).add (raw i.1) (fresh i.1))
  { ram with
    replica := fun i => if i = bucket route i.1 then row i else ram.replica i
    anchor := fun i => if i = bucket route i.1 then ram.auth.seal i (row i) else ram.anchor i
    key := fun i => if i = bucket route i.1 then
        if i.1 = k then some (fresh i.1) else (ram.key i).map fun r => (F).add r (fresh i.1)
      else ram.key i }

/-- `commitPath` with the `d + 1` path entries computed when the write happens.
An updated bucket reads its entry from the array and never re-enters the old
snapshot, whose `raw` closure itself reads the old replicas. Read through
closures, `k` writes on one path cost `2^k` reads of the first snapshot. -/
@[expose] def commitPathFast (ram : MaliciousTreeRam d) (route : Route d) (k : Fin (d+1))
    (raw fresh : Fin (d+1) → Fp61) : MaliciousTreeRam d :=
  let path := Vector.ofFn fun l : Fin (d+1) =>
    let node := bucket route l
    let row := Replica.mk ((ram.replica node).version + 1) ((F).add (raw l) (fresh l))
    (row, ram.auth.seal node row,
      if l = k then some (fresh l) else (ram.key node).map fun r => (F).add r (fresh l))
  { ram with
    replica := fun i => if i = bucket route i.1 then (path.get i.1).1 else ram.replica i
    anchor := fun i => if i = bucket route i.1 then (path.get i.1).2.1 else ram.anchor i
    key := fun i => if i = bucket route i.1 then (path.get i.1).2.2 else ram.key i }

private theorem vector_get_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  simp only [Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn, Fin.cast]

@[csimp] theorem commitPath_csimp : @commitPath = @commitPathFast := by
  funext d ram route k raw fresh
  simp only [commitPath, commitPathFast, vector_get_ofFn]
  congr 1 <;> funext ⟨l, x⟩ <;> by_cases h : (l, x) = bucket route l <;>
    simp only [h, ↓reduceIte] <;> (simp only [bucket, Prod.mk.injEq] at h; subst h; rfl)

@[expose] def replacement (ram : MaliciousTreeRam d) (route : Route d) (k : Fin (d+1)) (x : Fp61)
    (i : Fin (d+1)) : Fp61 :=
  if i = k then x else (ram.replica (bucket route i)).ct

@[expose] def install (ram : MaliciousTreeRam d) (route : Route d) (k : Fin (d+1))
    (x : Fp61) (fresh : Fin (d+1) → Fp61) : MaliciousTreeRam d :=
  commitPath ram route k (replacement ram route k x) fresh

theorem commitPath_authenticated (ram : MaliciousTreeRam d) (route : Route d) (k : Fin (d+1))
    (raw fresh : Fin (d+1) → Fp61) : pathIntact (commitPath ram route k raw fresh) route = true := by
  apply decide_eq_true
  intro i
  simp only [authentic, commitPath, bucket, ↓reduceIte]

theorem readRag_install (ram : MaliciousTreeRam d) (route : Route d) (k : Fin (d+1)) (j : Node d)
    (x : Fp61) (fresh : Fin (d+1) → Fp61) (ok : pathIntact ram route = true) :
    readRag (install ram route k x fresh) j = if j = bucket route k then some x else readRag ram j := by
  by_cases hj : j = bucket route j.1
  · have h : ∀ l, authentic ram (bucket route l) := of_decide_eq_true ok
    have old := h j.1
    rw [← hj] at old
    have h' : ∀ l, authentic (install ram route k x fresh) (bucket route l) :=
      of_decide_eq_true (commitPath_authenticated ram route k _ fresh)
    have new := h' j.1
    rw [← hj] at new
    simp only [readRag, new, old, ↓reduceIte]
    by_cases hk : j.1 = k
    · have e : j = bucket route k := hj.trans (congrArg (bucket route) hk)
      subst j
      simp only [install, commitPath, bucket, replacement, ↓reduceIte, Option.map_some, add_sub]
    · have e : j ≠ bucket route k := fun h => hk (congrArg Prod.fst h)
      simp only [install, commitPath, replacement, ite_eq_left hj, hk, e, ↓reduceIte]
      rw [← hj]
      cases ram.key j <;>
        simp only [Option.map_none, Option.map_some]
      exact congrArg some (Aurora.Proof.LatticeBackends.ringSub_add_cancel (F) _ _ _)
  · have e : j ≠ bucket route k := fun he => hj (by rw [he]; rfl)
    simp only [readRag, install, commitPath, authentic, hj, e, ↓reduceIte]
    rfl

/-- Bijection on the entire pad vector. It equates both public snapshots
for arbitrary writes to arbitrary slots on the same route. -/
@[expose] def movePads (u v fresh : Fin n → Fp61) : Fin n → Fp61 :=
  fun i => rekeyPad (u i) (v i) (fresh i)

theorem movePads_inverse (u v fresh : Fin n → Fp61) :
    movePads v u (movePads u v fresh) = fresh := funext fun _ => rekeyPad_inverse _ _ _

theorem commitPath_snapshot (ram : MaliciousTreeRam d) (route : Route d) (k l : Fin (d+1))
    (u v fresh : Fin (d+1) → Fp61) :
    (commitPath ram route k u fresh).replica =
      (commitPath ram route l v (movePads u v fresh)).replica := by
  simp only [commitPath, movePads, rekeyPad_same_wire]

theorem shredRagLeafKey_erasure (ram : MaliciousTreeRam d) (route : Route d) (k : Fin (d+1))
    (x y : Fp61) (fresh : Fin (d+1) → Fp61) :
    shredRagLeafKey (install ram route k x fresh) (bucket route k) =
    shredRagLeafKey (install ram route k y
      (movePads (replacement ram route k x) (replacement ram route k y) fresh)) (bucket route k) := by
  simp only [shredRagLeafKey, install, commitPath, movePads, rekeyPad_same_wire]
  congr 1
  funext i
  by_cases ht : i = bucket route k
  · rw [ite_eq_left ht, ite_eq_left ht]
  rw [ite_eq_right ht, ite_eq_right ht]
  by_cases hp : i = bucket route i.1
  · have hk : i.1 ≠ k := fun e => ht (hp.trans (congrArg (bucket route) e))
    have same (a b : Fp61) : rekeyPad a a b = b := by rw [rekeyPad, (F).add_comm a, add_sub]
    simp only [replacement, hk, ↓reduceIte, same]
  · rw [ite_eq_right hp, ite_eq_right hp]

@[expose] def writePath (cfg : ThresholdConfig) (ram : MaliciousTreeRam d) (q : PathRequest d t)
    (a : Planes) (r : OpeningTape) (attack : MaskedWord → MaskedWord) (x : Fp61)
    (fresh : Fin (d+1) → Fp61) : Option (MaliciousTreeRam d) :=
  match guardPath cfg ram q a r attack with
  | none => none
  | some old =>
    let delta := (F).ringSub x old
    let raw := fun i => (F).add (q.fss.patch delta i) (ram.replica (bucket q.route i)).ct
    some (commitPath ram q.route q.slot raw fresh)

theorem writePath_exact (cfg : ThresholdConfig) (ram : MaliciousTreeRam d) (q : PathRequest d t)
    (a : Planes) (r : OpeningTape) (x : Fp61) (fresh : Fin (d+1) → Fp61)
    (ok : q.fss.verify cfg q.slot = true) (intact : pathIntact ram q.route = true) :
    writePath cfg ram q a r noFault x fresh = some (install ram q.route q.slot x fresh) := by
  rw [writePath, guardPath_honest cfg ram q a r ok intact]
  dsimp only [install]
  congr 2
  funext i
  rw [q.fss.patch_exact cfg q.slot ok, replacement]
  split
  · rename_i hi
    subst i
    exact sub_add _ _
  · exact (F).zero_add _

theorem invalid_request_aborts (cfg : ThresholdConfig) (ram : MaliciousTreeRam d)
    (q : PathRequest d t) (a : Planes) (r : OpeningTape) (attack : MaskedWord → MaskedWord)
    (x : Fp61) (fresh : Fin (d+1) → Fp61) (bad : q.fss.verify cfg q.slot = false) :
    readPath cfg ram q a r attack = none ∧ writePath cfg ram q a r attack x fresh = none := by
  have closed : guardPath cfg ram q a r attack = none := by
    simp only [guardPath, bad, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [writePath, readPath, closed]
  exact ⟨rfl, rfl⟩

theorem writePath_shred_independent (cfg : ThresholdConfig) (ram : MaliciousTreeRam d)
    (q : PathRequest d t) (a : Planes) (r : OpeningTape) (x y : Fp61)
    (fresh : Fin (d+1) → Fp61) (ok : q.fss.verify cfg q.slot = true)
    (intact : pathIntact ram q.route = true) :
    let u := replacement ram q.route q.slot x
    let v := replacement ram q.route q.slot y
    (writePath cfg ram q a r noFault x fresh).map (fun m => shredRagLeafKey m q.target) =
    (writePath cfg ram q a r noFault y (movePads u v fresh)).map
      (fun m => shredRagLeafKey m q.target) := by
  dsimp only
  rw [writePath_exact cfg ram q a r _ _ ok intact, writePath_exact cfg ram q a r _ _ ok intact,
    Option.map_some, Option.map_some]
  exact congrArg some (shredRagLeafKey_erasure ram q.route q.slot x y fresh)

/-- Any authorized t-of-N subset, in any order, can issue fresh shares.
The calibrated check and both MAC planes are part of the executed read
and write. After revocation even a fresh valid query fails to read. -/
theorem splitPoint_read_write_shred (cfg : ThresholdConfig) (ram : MaliciousTreeRam d)
    (route : Route d) (k : Fin (d+1)) (seats : Fin (t+1) → Nat)
    (p₁ p₂ p₃ : Fin t → Fin (d+1) → Fp61)
    (a₁ a₂ a₃ : Planes) (r₁ r₂ r₃ : OpeningTape) (x : Fp61) (fresh : Fin (d+1) → Fp61)
    (intact : pathIntact ram route = true) (valid : cfg.valid = true) (size : cfg.threshold = t + 1)
    (distinct : (List.ofFn seats).Nodup) (bounded : ∀ s, seats s < cfg.totalParties) :
    let request := fun p => PathRequest.mk route k (splitPoint seats k p)
    ∃ ram',
      writePath cfg ram (request p₁) a₁ r₁ noFault x fresh = some ram' ∧
      readPath cfg ram' (request p₂) a₂ r₂ noFault = some x ∧
      (∀ j, j ≠ bucket route k → readRag ram' j = readRag ram j) ∧
      readPath cfg (shredRagLeafKey ram' (bucket route k)) (request p₃) a₃ r₃ noFault = none := by
  intro request
  have ok (p : Fin t → Fin (d+1) → Fp61) :
      (request p).fss.verify cfg (request p).slot = true :=
    (VeriFSS.verify_exact _ _ _).mpr
      ⟨⟨⟨⟨valid, size⟩, distinct⟩, bounded⟩, splitPoint_exact seats k p⟩
  refine ⟨install ram route k x fresh,
    writePath_exact cfg ram (request p₁) a₁ r₁ _ _ (ok p₁) intact, ?_, ?_,
    shredded_readPath_rejected cfg _ (request p₃) a₃ r₃ noFault⟩
  · rw [readPath_exact cfg (install ram route k x fresh) _ _ _ (ok p₂) (commitPath_authenticated ram route k _ fresh), readRag_install _ _ _ _ _ _ intact, ite_eq_left (show
        (request p₂).target = bucket route k from rfl)]
  · intro j h
    rw [readRag_install _ _ _ _ _ _ intact, ite_eq_right h]

/-- A nonconsecutive 2-of-3 path query with a nonzero pad. Duplicate
seats, a retargeted selector and a spoofed second MAC all fail closed. -/
theorem doram_quorum_regression :
    let cfg : ThresholdConfig := ⟨2, 3⟩
    let rows := splitPoint (fun s : Fin 2 => 2 * s.val) (1 : Fin 2)
      (fun _ i => Fp61.ofNat (5 + i.val))
    let q : PathRequest 1 2 := ⟨1, 1, rows⟩
    let auth : RowAuth 1 := ⟨((F).one, Fp61.ofNat 11), fun _ _ => ((F).one, (F).one), by decide⟩
    let w : Replica := ⟨2, Fp61.ofNat 13⟩
    let ram : MaliciousTreeRam 1 := ⟨fun _ => w, fun _ => some (Fp61.ofNat 6), auth, fun i => auth.seal i w⟩
    let a := (Fp61.ofNat 2, Fp61.ofNat 11)
    let r : OpeningTape := ⟨Fp61.ofNat 3, Fp61.ofNat 4, Fp61.ofNat 5⟩
    rows.verify cfg 1 = true ∧
    (VeriFSS.verify { rows with seats := fun _ => 2 } cfg 1 = false) ∧
    rows.verify cfg 0 = false ∧
    readPath cfg ram q a r noFault = some (Fp61.ofNat 7) ∧
    readPath cfg { ram with replica := fun _ => { w with version := 1 } } q a r noFault = none ∧
    readPath cfg { ram with replica := fun _ => { w with ct := Fp61.ofNat 12 } } q a r noFault = none ∧
    readPath cfg ram q a r (fun _ => ⟨(F).zero, (F).zero, (F).one⟩) = none := by
  decide

end Aurora.Protocol.Agency
end
