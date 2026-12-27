module

public import Aurora.OS.Kernel.CapSpace
public import Aurora.Hardware.Silicon.PastAndRack
public import Aurora.Exec.WhirOracle384
import all Aurora.Exec.FlatMerkle384
public import Aurora.Core.ABTAndCAM.Radix

/-!
# One ZNS extent per immutable codeword

A page is a decoded row extent. Zone capacityBlocks, wp and LBAs count
abstract variable-size row extents, without sector-level capacity accounting.
The parent manifest stores every expected header separately. The
model treats a superblock as the decoded root of an authenticated manifest
and the last acknowledged seal as persistent, independent of device reads.
Losing that evidence would make rollback indistinguishable from a clean boot.

Promotion checks every historical and current reference before the
single-block FUA. The switch itself is atomic. Serving a cached fiber
reads only selected rows and authentication siblings.

The crash classifier follows the evidence order of fn recovery. A bad hash
alone cannot distinguish damage from incomplete persistence. Only a credited
contradiction establishes damage. A dirty suffix can be cut only under both
crash-only and honest-fence assumptions.
-/

set_option autoImplicit false
public section
namespace Aurora.OS.Storage

open Aurora.Hardware Aurora.Core.Umem Aurora.Exec
open Aurora.Exec.Scaled (Payload Tab)
open Aurora.Exec.Scaled384 (rowHashSalted rowLeavesSalted oracle reveal authentic)

structure AllocationId where
  writerEpoch : Nat
  counter : Nat
  deriving DecidableEq, Inhabited

inductive Kind where
  | sensory | journal | parity
  deriving DecidableEq, Inhabited

structure Ref where
  domain : Nat
  lba : Nat
  allocationId : AllocationId
  kind : Kind
  len : Nat
  digest384 : Digest384
  widths : List Nat
  deriving DecidableEq, Inhabited

structure Page where
  header : Ref
  row : Payload
  deriving Inhabited

/-- Three 64-bit limbs per symbol in the canonical interleaved payload. -/
@[expose] def rowBytes (r : Payload) : Nat := 24 * r.flatten.length

@[expose] def verify (r : Ref) (p : Page) : Bool :=
  decide (p.header = r) && decide (rowBytes p.row = r.len) &&
    digest384Eq (rowHashSalted default p.row) r.digest384 && decide (p.row.map List.length = r.widths)

theorem verify_iff (r : Ref) (p : Page) :
    verify r p = true ↔ p.header = r ∧ rowBytes p.row = r.len ∧ rowHashSalted default p.row = r.digest384 ∧
      p.row.map List.length = r.widths := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, digest384Eq_eq_true_iff, and_assoc]

theorem miswrite_rejected (r : Ref) (p : Page) (bad : p.header.lba ≠ r.lba) :
    verify r p = false := by
  cases h : verify r p with
  | false => rfl
  | true => exact False.elim (bad (congrArg Ref.lba ((verify_iff r p).mp h).1))

abbrev Disk := Nat → Option Page

/-- Sparse writes over an arbitrary initial medium. No chain of range closures. -/
structure IndexedDisk where
  backing : Disk
  index : Aurora.Core.ABT.NatIndex Page := ∅

instance : Coe Disk IndexedDisk := ⟨fun f => { backing := f }⟩

@[expose] def IndexedDisk.read (d : IndexedDisk) (lba : Nat) : Option Page :=
  match d.index[lba]? with
  | some e => some e
  | none => d.backing lba

instance : CoeFun IndexedDisk (fun _ => Disk) := ⟨IndexedDisk.read⟩

@[expose] def checkedRead (d : Disk) (r : Ref) : Option Payload :=
  (d r.lba).bind fun p => if verify r p then some p.row else none

theorem checkedRead_sound {d : Disk} {r : Ref} {row : Payload}
    (ok : checkedRead d r = some row) :
    d r.lba = some ⟨r, row⟩ ∧ rowBytes row = r.len ∧ rowHashSalted default row = r.digest384 := by
  obtain ⟨⟨header, payload⟩, read, h⟩ := Option.bind_eq_some_iff.mp ok
  split at h
  · rename_i v
    obtain ⟨rfl, size, hash, _⟩ := (verify_iff _ _).mp v
    cases h
    exact ⟨read, size, hash⟩
  · cases h

/-- Equal flattened symbols cannot authorize a differently partitioned row. -/
theorem checkedRead_shape {d : Disk} {r : Ref} {row : Payload}
    (ok : checkedRead d r = some row) : row.map List.length = r.widths := by
  have page := (checkedRead_sound ok).1
  rw [checkedRead, page, Option.bind_some] at ok
  split at ok
  · exact ((verify_iff r ⟨r, row⟩).mp ‹_›).2.2.2
  · cases ok

/-- Alternate banks at every promotion, then rotate each bank's two slots. -/
@[expose] def anchorLba (g : Nat) := 2 + 2 * (g % 2) + (g / 2) % 2

theorem anchor_banks_alternate (g : Nat) :
    2 ≤ anchorLba g ∧ anchorLba g ≤ 5 ∧
    anchorLba (g+1) ≠ anchorLba g ∧ anchorLba (g+2) ≠ anchorLba g ∧
    anchorLba (g+4) = anchorLba g := by
  unfold anchorLba
  omega

structure Anchor where
  generation : Nat
  writerEpoch : Nat
  current : Array Ref
  history : List Ref
  deriving DecidableEq, Inhabited

@[expose] def Anchor.required (a : Anchor) := a.current.toList ++ a.history

@[expose] def Anchor.valid (a : Anchor) (d : IndexedDisk) :=
  a.required.all fun r => (checkedRead d r).isSome

/-- Fuse radix key generation with lookup during whole-manifest scans. -/
private def probe : Aurora.Core.ABT.NatIndex Page → Nat → Nat → Option Page
  | .empty, _, _ => none
  | .fork slot _ _, 0, _ => slot
  | .fork slot _ _, _ + 1, 0 => slot
  | .fork _ lo hi, fuel + 1, i + 1 =>
    probe (if (i+1) % 2 == 1 then hi else lo) fuel ((i+1) / 2)

private theorem probe_eq (m : Aurora.Core.ABT.NatIndex Page) (fuel i : Nat) :
    probe m fuel i = m.lookup (Aurora.Core.ABT.NatIndex.bits fuel i) := by
  induction fuel generalizing m i with
  | zero => cases m <;> rfl
  | succ fuel ih =>
    cases m with
    | empty => cases i <;> rfl
    | fork slot lo hi =>
      cases i with
      | zero => rfl
      | succ i => rw [probe, ih]; rfl

private def scanPage (d : IndexedDisk) (i : Nat) : Option Page :=
  match probe d.index i i with
  | some p => some p
  | none => d.backing i

private theorem scanPage_eq (d : IndexedDisk) (i : Nat) : scanPage d i = d i := by
  unfold scanPage
  rw [probe_eq]
  rfl

/-- A scan can reuse the previous payload summary across allocations with the
same contents. No verdict survives a disk change. Comparing the nested payload
includes its shape, and the full requested header is checked at every LBA. -/
private def describeRow (row : Payload) :=
  (rowBytes row, rowHashSalted default row, row.map List.length)

private abbrev RowInfo (row : Payload) :=
  {v : Nat × Digest384 × List Nat // v = describeRow row}

private abbrev LastRow := Option ((row : Payload) × RowInfo row)

private def inspectRow (prev : LastRow) (row : Payload) : RowInfo row :=
  match prev with
  | none => ⟨describeRow row, rfl⟩
  | some ⟨other, v⟩ =>
    if h : withPtrEq other row (fun _ => decide (other = row)) (fun e => decide_eq_true e) = true
    then ⟨v.val, by rw [v.property, of_decide_eq_true h]⟩
    else ⟨describeRow row, rfl⟩

private def validateRefs (d : IndexedDisk) (prev : LastRow) : List Ref → Bool
  | [] => true
  | r :: rs =>
    match scanPage d r.lba with
    | none => false
    | some p =>
      let v := inspectRow prev p.row
      withPtrEq p.header r (fun _ => decide (p.header = r)) (fun h => decide_eq_true h) &&
        decide (v.val.1 = r.len) && digest384Eq v.val.2.1 r.digest384 &&
        decide (v.val.2.2 = r.widths) && validateRefs d (some ⟨p.row, v⟩) rs

def Anchor.validFast (a : Anchor) (d : IndexedDisk) := validateRefs d none a.required

@[csimp] theorem Anchor.valid_csimp : @Anchor.valid = @Anchor.validFast := by
  funext a d
  suffices ∀ (rs : List Ref) (prev : LastRow),
      rs.all (fun r => (checkedRead d r).isSome) = validateRefs d prev rs from
    this a.required none
  intro rs
  induction rs with
  | nil => intro prev; rfl
  | cons r rs ih =>
    intro prev
    rw [List.all_cons, validateRefs, scanPage_eq]
    unfold checkedRead
    cases h : d r.lba with
    | none => rfl
    | some p =>
      simp only [Option.bind_some, withPtrEq, ← ih, (inspectRow prev p.row).property]
      change ((if verify r p then some p.row else none).isSome && _) = (verify r p && _)
      cases verify r p <;> rfl

@[expose] def Anchor.tree (a : Anchor) : FlatMerkleTree384 :=
  buildFlatMerkle384 (a.current.map Ref.digest384)

structure Media where
  zone : ZnsZone
  disk : IndexedDisk
  banks : Nat → Option Anchor
  «seal» : Anchor
  /-- Optional independently credited checkpoint from a witness. -/
  witness : Option Anchor
  /-- Occupied extents beyond the last acknowledged seal. -/
  tail : List Nat
  /-- Last durable flush marker for this zone and generation. -/
  marker : Nat × Nat × Nat
  /-- A volatile writer latch. Losing power always clears it. -/
  online : Bool := false
  /-- Authenticated predecessor chain of the seal, newest first. -/
  ancestors : List Anchor := []

@[expose] def crash (m : Media) : Media := { m with online := false }

@[expose] def openPage (m : Media) (r : Ref) := checkedRead m.disk r

@[expose] def mount (policy : MembranePolicy) (m : Media) : UmemView :=
  capTerminalView policy (.dataLeaf (.roShoutPage m.seal.tree.root))

structure Profile where
  crashOnly : Bool
  honestFences : Bool

inductive Outcome where
  | intact | tornTail | damaged | unknown
  deriving DecidableEq, Repr

@[expose] def checkpoint (m : Media) (generation : Nat) : Option Anchor :=
  (m.seal :: m.ancestors)[m.seal.generation - generation]?

@[expose] def contradicted (m : Media) : Bool :=
  match m.witness with
  | none => false
  | some w => decide (m.seal.generation < w.generation) ||
      (checkpoint m w.generation).any fun a => decide (a ≠ w)

@[expose] def comparable (m : Media) : Bool :=
  match m.witness with
  | none => true
  | some w => (checkpoint m w.generation).isSome

/-- Check the entire manifest's epoch bounds at recovery, so the boot
fence covers every acknowledged extent, including previous codewords. -/
@[expose] def bounded (m : Media) : Bool :=
  m.seal.required.all fun r => decide (r.allocationId.writerEpoch ≤ m.zone.writerEpoch)

@[expose] def sealed (m : Media) : Bool :=
  !m.zone.untrust && decide (m.banks (anchorLba m.seal.generation) = some m.seal) &&
    decide (m.zone.writerEpoch = m.seal.writerEpoch) && comparable m && bounded m && m.seal.valid m.disk

@[expose] def scan (p : Profile) (m : Media) : Outcome :=
  if contradicted m then .damaged
  else if !sealed m then .unknown
  else if m.tail.isEmpty then .intact
  else if p.crashOnly && p.honestFences then .tornTail
  else .unknown

theorem credited_checkpoint_conflict (p : Profile) (m : Media) (w a : Anchor)
    (credited : m.witness = some w) (record : checkpoint m w.generation = some a)
    (conflict : a ≠ w) : scan p m = .damaged := by
  simp [scan, contradicted, credited, record, conflict]

theorem missing_predecessor_unknown (p : Profile) (m : Media) (w : Anchor)
    (credited : m.witness = some w) (past : w.generation ≤ m.seal.generation)
    (missing : checkpoint m w.generation = none) : scan p m = .unknown := by
  simp [scan, contradicted, credited, missing, Nat.not_lt_of_ge past, sealed, comparable]

theorem unexplained_loss_below_seal_unknown (p : Profile) (m : Media) (r : Ref)
    (unexplained : contradicted m = false) (pinned : r ∈ m.seal.required)
    (loss : openPage m r = none) : scan p m = .unknown := by
  have bad : m.seal.valid m.disk = false := by
    cases h : m.seal.valid m.disk with
    | false => rfl
    | true =>
      have read : (openPage m r).isSome = true := List.all_eq_true.mp h r pinned
      rw [loss] at read
      cases read
  simp [scan, unexplained, sealed, bad]

theorem scan_admits_only_verified (p : Profile) (m : Media)
    (ok : scan p m = .intact ∨ scan p m = .tornTail) :
    sealed m = true ∧ ∀ r ∈ m.seal.required, ∃ row, openPage m r = some row := by
  cases e : sealed m with
  | false => cases c : contradicted m <;> simp [scan, c, e] at ok
  | true =>
    refine ⟨rfl, fun r hr => ?_⟩
    have v : m.seal.valid m.disk = true := (Bool.and_eq_true_iff.mp e).2
    exact Option.isSome_iff_exists.mp (List.all_eq_true.mp v r hr)

theorem torn_tail_needs_both_fences (p : Profile) (m : Media) (h : scan p m = .tornTail) :
    p.crashOnly = true ∧ p.honestFences = true := by
  unfold scan at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · exact Bool.and_eq_true_iff.mp ‹_›
  · cases h

inductive Fault where
  | ok | miswrite (lba : Nat) | lyingFlush | tornSector | eio
  deriving DecidableEq

/-- The volatile queue. A boot batch carries only a BEGIN_WRITER_EPOCH
marker. A payload batch occupies a consecutive range in the append zone. -/
structure Queue where
  first : Nat
  pages : Array Page
  boot : Bool

@[expose] def candidate (m : Media) (q : Queue) : Anchor :=
  { generation := m.seal.generation + 1
    writerEpoch := m.zone.writerEpoch + if q.boot then 1 else 0
    current := if q.boot then m.seal.current else q.pages.map Page.header
    history := if q.boot then m.seal.history else m.seal.required }

@[expose] def installPages (first : Nat) (d : IndexedDisk) : List Page → IndexedDisk
  | [] => d
  | p :: ps =>
    installPages (first + 1) { d with index := d.index.insert first p } ps

@[expose] def install (d : IndexedDisk) (first : Nat) (pages : Array Page) : IndexedDisk :=
  installPages first d pages.toList

/-- Pointwise refinement of range overwrite, including overlapping, empty
and sparse writes and an arbitrary backing function. -/
theorem install_read (d : IndexedDisk) (first : Nat) (pages : Array Page) (lba : Nat) :
    install d first pages lba =
      if first ≤ lba ∧ lba - first < pages.size then pages[lba - first]? else d lba := by
  suffices h : ∀ (ps : List Page) (i : Nat) (disk : IndexedDisk),
      installPages i disk ps lba =
        if i ≤ lba ∧ lba - i < ps.length then ps[lba - i]? else disk lba by
    simpa [install] using h pages.toList first d
  intro ps
  induction ps with
  | nil => intros; simp [installPages]
  | cons p ps ih =>
    intro i disk
    rw [installPages, ih, List.length_cons]
    by_cases he : i = lba
    · subst i
      simp [IndexedDisk.read, show ¬ lba + 1 ≤ lba by omega]
    · by_cases hr : i ≤ lba ∧ lba - i < ps.length + 1
      · rw [ite_eq_left hr, ite_eq_left (by omega), show lba - i = lba - (i + 1) + 1 by omega]
        rfl
      · rw [ite_eq_right hr, ite_eq_right (by omega)]
        simp [IndexedDisk.read, Aurora.Core.ABT.NatIndex.getElem?_insert, he]

/-- The device reports completion even on a lying flush. Durable readback
includes the marker and all parent refs. A torn final sector keeps only
whole symbols before that sector, leaving the full header unchanged. -/
@[expose] def flush (m : Media) (q : Queue) (fault : Fault) : Media :=
  let dirty := { m with tail := q.first :: m.tail }
  match fault with
  | .ok => { dirty with
      disk := install m.disk q.first q.pages
      marker := (m.zone.zoneId, m.seal.generation + 1, m.marker.2.2 + 1) }
  | .lyingFlush => m
  | .miswrite lba =>
    { dirty with
      disk := install m.disk lba q.pages
      banks := fun i => if lba ≤ i ∧ i - lba < q.pages.size then none else m.banks i }
  | .tornSector =>
    let cut := q.pages.modify (q.pages.size - 1) fun page =>
      { page with row := [page.row.flatten.take ((rowBytes page.row - 512) / 24)] }
    { dirty with disk := install m.disk q.first cut }
  | .eio => { m with zone := znsRecordEio m.zone }

/-- Readback precedes the single-LBA FUA switch. Marker reuse is rejected,
including a marker already left by a crashed attempt at this generation. -/
@[expose] def promote (m : Media) (q : Queue) (f : Fault) : Option Media :=
  let written := flush m q f
  let a := candidate m q
  if !written.zone.untrust && decide (written.marker ≠ m.marker) &&
      decide (written.marker = (m.zone.zoneId, a.generation, m.marker.2.2 + 1)) &&
      a.valid written.disk then
    some { written with
      zone := { written.zone with writerEpoch := a.writerEpoch, anchorEpoch := a.generation }
      banks := fun lba => if lba = anchorLba a.generation then some a else m.banks lba
      «seal» := a
      tail := []
      online := q.boot || m.online
      ancestors := m.seal :: m.ancestors }
  else none

theorem fua_requires_target_flush {m t : Media} {q : Queue} {f : Fault}
    (h : promote m q f = some t) :
    f = .ok ∧ t.marker = (m.zone.zoneId, m.seal.generation + 1, m.marker.2.2 + 1) ∧
    t.seal = candidate m q ∧ t.banks (anchorLba t.seal.generation) = some t.seal ∧
    t.seal.valid t.disk = true ∧
    t.banks (anchorLba m.seal.generation) = m.banks (anchorLba m.seal.generation) := by
  simp only [promote] at h
  split at h
  · rename_i accepted
    simp only [Bool.and_eq_true] at accepted
    obtain ⟨⟨⟨_, fresh⟩, marker⟩, valid⟩ := accepted
    have good : f = .ok := by
      cases f <;> simp [flush] at fresh ⊢
    cases h
    refine ⟨good, of_decide_eq_true marker, rfl, ?_, valid, ?_⟩
    · simp
    · exact ite_eq_right (Ne.symm (anchor_banks_alternate m.seal.generation).2.2.1)
  · cases h

theorem fua_extends_chain {m t : Media} {q : Queue} {f : Fault}
    (h : promote m q f = some t) (g : Nat) (old : g ≤ m.seal.generation) :
    checkpoint t g = checkpoint m g := by
  have index : t.seal.generation - g = (m.seal.generation - g) + 1 := by
    rw [(fua_requires_target_flush h).2.2.1]
    simp only [candidate]
    omega
  have extendsChain : t.ancestors = m.seal :: m.ancestors := by
    simp only [promote] at h
    split at h
    · cases h
      rfl
    · cases h
  rw [checkpoint, index, extendsChain]
  rfl

theorem miswrite_over_anchor_unknown (p : Profile) (m : Media) (q : Queue)
    (nonempty : 0 < q.pages.size) (noConflict : contradicted m = false) :
    scan p (flush m q (.miswrite (anchorLba m.seal.generation))) = .unknown := by
  have bad : sealed (flush m q (.miswrite (anchorLba m.seal.generation))) = false := by
    simp [sealed, flush, nonempty]
  have clear : contradicted (flush m q (.miswrite (anchorLba m.seal.generation))) = false :=
    noConflict
  simp [scan, clear, bad]

theorem lying_flush_rejected (m : Media) (q : Queue) :
    promote m q .lyingFlush = none := by
  cases h : promote m q .lyingFlush with
  | none => rfl
  | some t => cases (fua_requires_target_flush h).1

theorem eio_sticky (p : Profile) (m : Media) (q next : Queue) (f : Fault) :
    (flush (flush m q .eio) next f).zone.untrust = true ∧
    promote (flush m q .eio) next f = none ∧
    scan p (flush m q .eio) ≠ .intact := by
  have e : (flush (flush m q .eio) next f).zone.untrust = true := by cases f <;> rfl
  refine ⟨e, ?_, ?_⟩
  · simp [promote, e]
  · have bad : sealed (flush m q .eio) = false := by simp [sealed, flush, znsRecordEio]
    cases c : contradicted (flush m q .eio) <;> simp [scan, c, bad]

@[expose] def epochBatch (m : Media) : Queue := ⟨6 + m.zone.wp, #[], true⟩

@[expose] def beginWriterEpoch (p : Profile) (m : Media) (f : Fault) : Option Media :=
  if scan p m = .intact ∨ scan p m = .tornTail then promote m (epochBatch m) f else none

theorem boot_fenced {p : Profile} {m b : Media} {f : Fault}
    (ok : beginWriterEpoch p m f = some b) :
    b.zone.writerEpoch = m.zone.writerEpoch + 1 ∧ (scan p m = .intact ∨ scan p m = .tornTail) := by
  unfold beginWriterEpoch at ok
  split at ok
  · rename_i scanOk
    simp only [promote] at ok
    split at ok
    · cases ok
      exact ⟨rfl, scanOk⟩
    · cases ok
  · cases ok

theorem healthy_boot_succeeds {p : Profile} {m : Media}
    (ok : scan p m = .intact ∨ scan p m = .tornTail) :
    ∃ b, beginWriterEpoch p m .ok = some b := by
  have valid := (scan_admits_only_verified p m ok).1
  simp only [sealed, Bool.and_eq_true, Bool.not_eq_true'] at valid
  have marker : (m.zone.zoneId, m.seal.generation + 1, m.marker.2.2 + 1) ≠ m.marker := by
    intro contra
    exact Nat.succ_ne_self _ (congrArg (fun x : Nat × Nat × Nat => x.2.2) contra)
  have noWrites : install m.disk (6 + m.zone.wp) #[] = m.disk := by
    rfl
  have current : (candidate m (epochBatch m)).valid m.disk = true := valid.2
  simp [beginWriterEpoch, ok, promote, flush, valid.1.1.1.1.1, marker,
    show install m.disk (epochBatch m).first (epochBatch m).pages = m.disk from noWrites,
    current, show (candidate m (epochBatch m)).generation = m.seal.generation + 1 from rfl]

theorem allocation_never_aliases_after_boot {p : Profile} {m b : Media} {f : Fault}
    (ok : beginWriterEpoch p m f = some b) (old : AllocationId)
    (issued : old.writerEpoch ≤ m.zone.writerEpoch) (counter : Nat) :
    AllocationId.mk b.zone.writerEpoch counter ≠ old := by
  intro eq
  have e := congrArg AllocationId.writerEpoch eq
  change b.zone.writerEpoch = old.writerEpoch at e
  have := (boot_fenced ok).1
  omega

/-! ## Physical row layout and authenticated read-only fibers -/

/-- At append time evaluate the canonical shifted LCH columns once. A
physical row stores precisely the ordered symbols before verifier folding. -/
@[expose] def rowPage (m : Media) (domain i : Nat) (row : Payload) : Page :=
  ⟨⟨domain, 6 + m.zone.wp + i, ⟨m.zone.writerEpoch, m.zone.wp + i⟩,
    .sensory, rowBytes row, rowHashSalted default row, row.map List.length⟩, row⟩

@[expose] def stage0 (m : Media) (domain k n rate : Nat) (fs : List Tab) : Queue :=
  let code := oracle k n rate fs
  ⟨6 + m.zone.wp, Array.ofFn fun i : Fin (2^(n+rate)) =>
    rowPage m domain i.val (code.row i.val), false⟩

theorem issued_rows_fresh {p : Profile} {m b : Media} {f : Fault}
    (boot : beginWriterEpoch p m f = some b)
    (r : Ref) (mem : r ∈ m.seal.required) (domain i : Nat) (payload : Payload) :
    (rowPage b domain i payload).header.allocationId ≠ r.allocationId := by
  have checked := (scan_admits_only_verified p m (boot_fenced boot).2).1
  simp only [sealed, Bool.and_eq_true] at checked
  have prior := checked.1.2
  exact allocation_never_aliases_after_boot boot r.allocationId
    (of_decide_eq_true (List.all_eq_true.mp prior r mem)) _

/-- Reserve the append range before flushing. Preserve the consumed
write pointer and every durable fault effect even on an aborted switch.
A crash after flush leaves the previous seal and the new unsealed tail. -/
inductive Cut where
  | beforeFlush | afterFlush | afterFua

@[expose] def appendStage (m : Media) (domain k n rate : Nat) (fs : List Tab)
    (fault : Fault) (cut : Cut) : Media × Bool :=
  if !m.online then (m, false) else
  let q := stage0 m domain k n rate fs
  match znsZoneAppend m.zone q.pages.size with
  | none => (m, false)
  | some z =>
    let reserved := { m with zone := z }
    match cut with
    | .beforeFlush => (crash reserved, false)
    | .afterFlush => (crash (flush reserved q fault), false)
    | .afterFua =>
      match promote reserved q fault with
      | none => (crash (flush reserved q fault), false)
      | some t => (t, true)

/-- Avoid materializing even the power when the exponent exceeds the
remaining capacity's bit length. -/
private def reserveRows (z : ZnsZone) (e : Nat) : Option ZnsZone :=
  if (z.capacityBlocks - z.wp).log2 < e then none else znsZoneAppend z (2^e)

private theorem reserveRows_eq (z : ZnsZone) (e : Nat) :
    reserveRows z e = znsZoneAppend z (2^e) := by
  unfold reserveRows
  split
  · rename_i tooLarge
    have h : z.capacityBlocks - z.wp < 2^e := by
      by_cases hz : z.capacityBlocks - z.wp = 0
      · rw [hz]; exact Nat.two_pow_pos _
      · exact (Nat.log2_lt hz).mp tooLarge
    have no : ¬ z.wp + 2^e ≤ z.capacityBlocks := by omega
    simp [znsZoneAppend, no]
  · rfl

/-- Only the two durable cuts need the actual pages. -/
def appendStageFast (m : Media) (domain k n rate : Nat) (fs : List Tab)
    (fault : Fault) (cut : Cut) : Media × Bool :=
  if !m.online then (m, false) else
  match reserveRows m.zone (n + rate) with
  | none => (m, false)
  | some z =>
    let reserved := { m with zone := z }
    match cut with
    | .beforeFlush => (crash reserved, false)
    | .afterFlush => (crash (flush reserved (stage0 m domain k n rate fs) fault), false)
    | .afterFua =>
      let q := stage0 m domain k n rate fs
      match promote reserved q fault with
      | none => (crash (flush reserved q fault), false)
      | some t => (t, true)

@[csimp] theorem appendStage_csimp : @appendStage = @appendStageFast := by
  funext m domain k n rate fs fault cut
  have size : (stage0 m domain k n rate fs).pages.size = 2^(n+rate) := Array.size_ofFn
  simp only [appendStage, appendStageFast, size, reserveRows_eq]

theorem no_append_before_fence (m : Media) (domain k n rate : Nat) (fs : List Tab)
    (f : Fault) (cut : Cut) :
    appendStage (crash m) domain k n rate fs f cut = (crash m, false) := rfl

theorem boot_enables_writer {p : Profile} {m b : Media} {f : Fault}
    (ok : beginWriterEpoch p m f = some b) : b.online = true := by
  unfold beginWriterEpoch at ok
  split at ok
  · simp only [promote] at ok
    split at ok
    · cases ok
      rfl
    · cases ok
  · cases ok

@[expose] def zodaTree (q : Queue) :=
  buildFlatMerkle384 (q.pages.map fun p => rowHashSalted default p.row)

theorem stage0_leaves (m : Media) (domain k n rate : Nat) (fs : List Tab) :
    let q := stage0 m domain k n rate fs
    (q.pages.map Page.header).map Ref.digest384 = q.pages.map (fun p => rowHashSalted default p.row) ∧
    q.pages.map (fun p => rowHashSalted default p.row) =
      rowLeavesSalted (n+rate) (fun _ => default) (oracle k n rate fs).row := by
  simp only [stage0, rowPage, Array.map_ofFn, Function.comp_def, rowLeavesSalted, and_self]

theorem committed_layout {m t : Media} {domain k n rate : Nat} {fs : List Tab}
    {fault : Fault} {cut : Cut} (ok : appendStage m domain k n rate fs fault cut = (t, true)) :
    let q := stage0 m domain k n rate fs
    fault = .ok ∧ t.seal.current = q.pages.map Page.header ∧
    t.disk = install m.disk q.first q.pages ∧ m.zone.wp < t.zone.wp ∧
    t.zone.writerEpoch = m.zone.writerEpoch := by
  intro q
  simp only [appendStage] at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  rename_i z reserved
  cases cut with
  | beforeFlush | afterFlush => cases ok
  | afterFua =>
    dsimp only at ok
    split at ok
    · cases ok
    rename_i u promoted
    cases ok
    have good := (fua_requires_target_flush promoted).1
    subst fault
    have advance := (zns_zone_append_monotone_wp _ _ _ reserved).1
    have epoch : z.writerEpoch = m.zone.writerEpoch := by
      unfold znsZoneAppend at reserved
      split at reserved
      · cases reserved
        rfl
      · cases reserved
    simp only [promote] at promoted
    split at promoted
    · cases promoted
      exact ⟨rfl, rfl, rfl, advance, epoch⟩
    · cases promoted

/-- The root pinned by the kernel's actual passive sensory mount, the
tree over physical symbols and the canonical stage-zero oracle agree. -/
theorem stage0_codeword_is_storage_roots_eq {m t : Media} {domain k n rate : Nat}
    {fs : List Tab} {fault : Fault} {cut : Cut}
    (ok : appendStage m domain k n rate fs fault cut = (t, true))
    (policy : MembranePolicy) :
    let q := stage0 m domain k n rate fs
    t.seal.tree.root = (zodaTree q).root ∧
    (zodaTree q).root = (oracle k n rate fs).tree.root ∧
    mount policy t = .roSensory (capTerminalBytes policy
      (.dataLeaf (.roShoutPage (oracle k n rate fs).tree.root))) := by
  intro q
  have leaves := stage0_leaves m domain k n rate fs
  have umem : t.seal.tree = zodaTree q := by
    unfold Anchor.tree
    rw [(committed_layout ok).2.1, leaves.1]
    rfl
  have zoda : zodaTree q = (oracle k n rate fs).tree := by
    unfold zodaTree
    rw [leaves.2]
    rfl
  refine ⟨congrArg FlatMerkleTree384.root umem, congrArg FlatMerkleTree384.root zoda, ?_⟩
  rw [mount, umem, zoda]
  rfl

/-- Query by manifest index. Neither the source tables nor an FFT plan
are arguments to the read path. -/
@[expose] def pread (m : Media) (i : Nat) : Option Payload :=
  m.seal.current[i]?.bind (openPage m)

theorem pread_stage0 {m t : Media} {domain k n rate : Nat} {fs : List Tab}
    {fault : Fault} {cut : Cut} (ok : appendStage m domain k n rate fs fault cut = (t, true))
    (i : Nat) (hi : i < 2^(n+rate)) :
    pread t i = some ((oracle k n rate fs).row i) := by
  let q := stage0 m domain k n rate fs
  let p := rowPage m domain i ((oracle k n rate fs).row i)
  have ht := committed_layout ok
  have bound : i < q.pages.size := by simpa only [q, stage0, Array.size_ofFn] using hi
  have row : q.pages[i]? = some p := by
    rw [Array.getElem?_eq_getElem bound]
    exact congrArg some (Array.getElem_ofFn _)
  have ref : t.seal.current[i]? = some p.header := by
    rw [ht.2.1, Array.getElem?_map, row]
    rfl
  have loc : p.header.lba = q.first + i := rfl
  have read : t.disk p.header.lba = some p := by
    rw [ht.2.2.1, loc]
    change install m.disk q.first q.pages (q.first + i) = some p
    simp only [install_read, Nat.add_sub_cancel_left, Nat.le_add_right, bound, true_and,
      ite_true, row]
  have valid : verify p.header p = true := (verify_iff _ _).mpr ⟨rfl, rfl, rfl, rfl⟩
  rw [pread, ref, Option.bind_some, openPage, checkedRead, read, Option.bind_some,
    ite_eq_left valid]
  rfl

/-- A cached heap and the rows themselves suffice to ship a PCS opening. -/
@[expose] def fibers (m : Media) (tree : FlatMerkleTree384) (is : List Nat) :
    Option Scaled384.Opening := do
  let rows ← is.mapM (pread m)
  return ⟨rows, is.map (fun _ => default), packSteiner384 tree is.toArray⟩

theorem fibers_authenticate {m t : Media} {domain k n rate : Nat} {fs : List Tab}
    {fault : Fault} {cut : Cut} (ok : appendStage m domain k n rate fs fault cut = (t, true))
    (is : List Nat) (cap : n+rate ≤ 64) (ne : 0 < is.length)
    (ord : Steiner384.ordered (2^(n+rate)) 0 is = true) :
    ∃ a, fibers t t.seal.tree is = some a ∧
      authentic k (n+rate) fs.length t.seal.tree.root is a = true := by
  have leaves := stage0_leaves m domain k n rate fs
  have tree : t.seal.tree = (oracle k n rate fs).tree := by
    unfold Anchor.tree
    rw [(committed_layout ok).2.1, leaves.1, leaves.2]
    rfl
  have reads (xs : List Nat) (h : ∀ i ∈ xs, i < 2^(n+rate)) :
      xs.mapM (pread t) = some (xs.map (oracle k n rate fs).row) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.mapM_cons, pread_stage0 ok x (h x (.head _)), ih (fun i mem => h i (.tail _ mem))]
      rfl
  rw [tree]
  refine ⟨reveal (oracle k n rate fs) is, ?_, Scaled384.authentic_reveal k n rate fs is cap ne ord⟩
  unfold fibers
  rw [reads is (Steiner384.ordered_lt ord)]
  rfl

/-- Total restart interface for fault injection. A refused restart carries
the post-fault disk forward and leaves all writer authority offline. -/
@[expose] def reboot (p : Profile) (m : Media) (f : Fault) : Media :=
  match beginWriterEpoch p m f with
  | some b => b
  | none => if scan p m = .intact ∨ scan p m = .tornTail then
      crash (flush m (epochBatch m) f) else crash m

theorem reboot_online_iff (p : Profile) (m : Media) (f : Fault) :
    (reboot p m f).online = true ↔ ∃ b, beginWriterEpoch p m f = some b := by
  unfold reboot
  cases eq : beginWriterEpoch p m f with
  | some b => simp [boot_enables_writer eq]
  | none => dsimp only; split <;> simp [crash]

theorem reboot_eio (p : Profile) (m : Media)
    (attempt : scan p m = .intact ∨ scan p m = .tornTail) :
    (reboot p m .eio).zone.untrust = true ∧ (reboot p m .eio).online = false := by
  have bad : beginWriterEpoch p m .eio = none := by
    unfold beginWriterEpoch
    rw [ite_eq_left attempt]
    cases h : promote m (epochBatch m) .eio with
    | none => rfl
    | some t => cases (fua_requires_target_flush h).1
  simp [reboot, bad, attempt, crash, flush, znsRecordEio]

/-- A blank formatted volume starts offline, with the genesis seal at LBA 2. -/
@[expose] def formatted (capacity : Nat) : Media :=
  let genesis : Anchor := ⟨0, 0, #[], []⟩
  { zone := ⟨0, capacity, 0, 0, 0, 0, false, false, .openZone, false⟩
    disk := { backing := fun _ => none }
    banks := fun i => if i = 2 then some genesis else none
    «seal» := genesis
    witness := none
    tail := []
    marker := (0,0,0) }

/-- Before the first boot there is exactly one occupied anchor address,
no allocated extents, no active lease and no earlier flush serial. -/
theorem formatted_genesis (capacity lba : Nat) :
    let m := formatted capacity
    (m.banks lba).isSome = decide (lba = anchorLba 0) ∧
    m.seal.generation = 0 ∧ m.seal.writerEpoch = 0 ∧
    m.zone.zoneId = 0 ∧ m.zone.anchorEpoch = 0 ∧ m.zone.writerEpoch = 0 ∧
    m.zone.activeDmaLeases = 0 ∧ m.zone.wp = 0 ∧ m.marker = (0,0,0) ∧
    m.online = false ∧ m.disk lba = none := by
  by_cases h : lba = 2 <;> simp [formatted, anchorLba, h, IndexedDisk.read]

/-- A new zone starts with both release obligations outstanding.
Meeting either one alone cannot authorize destructive reset. -/
theorem formatted_reset_denied (capacity : Nat) :
    let z := (formatted capacity).zone
    znsZoneReset { z with retentionExpired := true } 0 = none ∧
    znsZoneReset { z with durableObsDone := true } 0 = none :=
  ⟨rfl, rfl⟩

theorem formatted_intact (capacity : Nat) (p : Profile) :
    scan p (formatted capacity) = .intact := by
  simp [scan, formatted, contradicted, comparable, sealed, bounded, Anchor.valid, Anchor.required, anchorLba]

private theorem installed_verified (m : Media) (z : ZnsZone) (domain k n rate : Nat)
    (fs : List Tab) (empty : m.seal.required = []) :
    let q := stage0 m domain k n rate fs
    (candidate { m with zone := z } q).valid (install m.disk q.first q.pages) = true := by
  intro q
  change ((q.pages.map Page.header).toList ++ m.seal.required).all _ = true
  rw [empty, List.append_nil, Array.toList_map]
  apply List.all_eq_true.mpr
  intro r mem
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
  simp only [q, stage0, Array.toList_ofFn] at hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  let p := rowPage m domain i.val ((oracle k n rate fs).row i.val)
  have bound : i.val < q.pages.size := by simpa only [q, stage0, Array.size_ofFn] using i.isLt
  have row : q.pages[i.val]? = some p := by
    rw [Array.getElem?_eq_getElem bound]
    exact congrArg some (Array.getElem_ofFn _)
  have valid : verify p.header p = true := (verify_iff _ _).mpr ⟨rfl, rfl, rfl, rfl⟩
  change (checkedRead (install m.disk q.first q.pages) p.header).isSome = true
  have loc : p.header.lba = q.first + i.val := rfl
  have read : install m.disk q.first q.pages p.header.lba = some p := by
    rw [loc]
    simp only [install_read, Nat.add_sub_cancel_left, Nat.le_add_right, bound, true_and, ite_true, row]
  rw [checkedRead, read, Option.bind_some, ite_eq_left valid]
  rfl

/-- The storage and PCS bridge has a successful execution for every input
geometry and every table list, provided the device has enough blocks. -/
theorem first_codeword_succeeds (domain k n rate : Nat) (fs : List Tab) (p : Profile) :
    ∃ m t, beginWriterEpoch p (formatted (2^(n+rate))) .ok = some m ∧
      appendStage m domain k n rate fs .ok .afterFua = (t, true) := by
  obtain ⟨m, boot⟩ := healthy_boot_succeeds (.inl (formatted_intact (2^(n+rate)) p))
  refine ⟨m, ?_⟩
  have online := boot_enables_writer boot
  have state : m.seal.required = [] ∧ m.zone.status = .openZone ∧ m.zone.untrust = false ∧
      m.zone.wp = 0 ∧ m.zone.capacityBlocks = 2^(n+rate) := by
    simp only [beginWriterEpoch, promote] at boot
    split at boot
    · split at boot
      · cases boot
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · cases boot
    · cases boot
  let q := stage0 m domain k n rate fs
  have size : q.pages.size = 2^(n+rate) := Array.size_ofFn
  have app : ∃ z, znsZoneAppend m.zone q.pages.size = some z ∧ z.untrust = false := by
    simp [znsZoneAppend, size, state.2.1, state.2.2.1, state.2.2.2.1, state.2.2.2.2,
      Nat.two_pow_pos]
  obtain ⟨z, hz, trust⟩ := app
  have valid := installed_verified m z domain k n rate fs state.1
  have marker : (z.zoneId, m.seal.generation + 1, m.marker.2.2 + 1) ≠ m.marker := by
    intro contra
    exact Nat.succ_ne_self _ (congrArg (fun x : Nat × Nat × Nat => x.2.2) contra)
  have promoteOk : ∃ t, promote { m with zone := z } q .ok = some t := by
    have val : (candidate { m with zone := z } q).valid (install m.disk q.first q.pages) = true := valid
    simp [promote, flush, trust, marker, val,
      show (candidate { m with zone := z } q).generation = m.seal.generation + 1 from rfl]
  obtain ⟨t, ht⟩ := promoteOk
  refine ⟨t, boot, ?_⟩
  simp only [appendStage, online, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hz]
  dsimp only
  rw [online] at ht
  rw [ht]


/-! ## Allocation fencing over arbitrary crash histories -/

/-- Even a cut before the FUA switch consumes all reserved IDs. -/
theorem append_frontier (m : Media) (domain k n rate : Nat) (fs : List Tab)
    (f : Fault) (cut : Cut) :
    let q := stage0 m domain k n rate fs
    let next := (appendStage m domain k n rate fs f cut).1
    next.zone.writerEpoch = m.zone.writerEpoch ∧
    next.zone.wp = if m.online && (znsZoneAppend m.zone q.pages.size).isSome
      then m.zone.wp + q.pages.size else m.zone.wp := by
  intro q next
  cases active : m.online with
  | false => simp [next, appendStage, active]
  | true =>
    simp only [next, appendStage, active, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.true_and]
    cases reserve : znsZoneAppend m.zone (stage0 m domain k n rate fs).pages.size with
    | none => exact ⟨rfl, rfl⟩
    | some z =>
      have state : z.writerEpoch = m.zone.writerEpoch ∧ z.wp = m.zone.wp + q.pages.size := by
        unfold znsZoneAppend at reserve
        split at reserve
        · cases reserve
          exact ⟨rfl, rfl⟩
        · cases reserve
      cases cut with
      | beforeFlush => exact state
      | afterFlush => cases f <;> exact state
      | afterFua =>
        dsimp only
        split
        · cases f <;> exact state
        · rename_i t issued
          have good := (fua_requires_target_flush issued).1
          subst f
          simp only [promote] at issued
          split at issued
          · cases issued
            exact state
          · cases issued

@[expose] def rebootFrontier (m : Media) (p : Profile) (f : Fault) : Nat × Nat :=
  ((reboot p m f).zone.writerEpoch, (reboot p m f).zone.wp)

theorem reboot_frontier (m : Media) (p : Profile) (f : Fault) :
    rebootFrontier m p f =
      (m.zone.writerEpoch + (if (reboot p m f).online then 1 else 0), m.zone.wp) := by
  unfold rebootFrontier reboot
  cases boot : beginWriterEpoch p m f with
  | none =>
    dsimp only
    split
    · cases f <;> rfl
    · rfl
  | some b =>
    dsimp only
    rw [boot_enables_writer boot, (boot_fenced boot).1]
    unfold beginWriterEpoch at boot
    split at boot
    · have good := (fua_requires_target_flush boot).1
      subst f
      simp only [promote] at boot
      split at boot
      · cases boot
        rfl
      · cases boot
    · cases boot

inductive Action where
  | powerLoss
  | restart (p : Profile) (fault : Fault)
  | write (domain k n rate : Nat) (fs : List Tab) (fault : Fault) (cut : Cut)

@[expose] def step (m : Media) : Action → Media
  | .powerLoss => crash m
  | .restart p f => reboot p m f
  | .write domain k n rate fs f cut => (appendStage m domain k n rate fs f cut).1

theorem trace_monotone (m : Media) (trace : List Action) :
    let t := trace.foldl step m
    m.zone.writerEpoch ≤ t.zone.writerEpoch ∧ m.zone.wp ≤ t.zone.wp := by
  induction trace generalizing m with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons action rest ih =>
    have one : m.zone.writerEpoch ≤ (step m action).zone.writerEpoch ∧
        m.zone.wp ≤ (step m action).zone.wp := by
      cases action with
      | powerLoss => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | restart p f =>
        have h := reboot_frontier m p f
        simp only [rebootFrontier, Prod.mk.injEq] at h
        rw [step, h.1, h.2]
        exact ⟨Nat.le_add_right _ _, Nat.le_refl _⟩
      | write domain k n rate fs f cut =>
        have h := append_frontier m domain k n rate fs f cut
        rw [step, h.1, h.2]
        exact ⟨Nat.le_refl _, by split <;> omega⟩
    exact ⟨Nat.le_trans one.1 (ih _).1, Nat.le_trans one.2 (ih _).2⟩

/-- Every row physically issued by an admitted append, even a torn or
unacknowledged one, has a different allocation ID from every later row. -/
theorem allocation_never_aliases_in_trace (m : Media) (domain k n rate : Nat)
    (fs : List Tab) (f : Fault) (cut : Cut) (trace : List Action)
    (active : m.online = true)
    (admitted : (znsZoneAppend m.zone (stage0 m domain k n rate fs).pages.size).isSome = true)
    (old : Page) (issued : old ∈ (stage0 m domain k n rate fs).pages)
    (newDomain i : Nat) (payload : Payload) :
    let next := (appendStage m domain k n rate fs f cut).1
    let t := trace.foldl step next
    old.header.allocationId ≠ (rowPage t newDomain i payload).header.allocationId := by
  intro next t
  have h := (append_frontier m domain k n rate fs f cut).2
  simp only [active, admitted, Bool.true_and, ↓reduceIte] at h
  simp only [stage0, Array.size_ofFn] at h
  have le : next.zone.wp ≤ t.zone.wp := (trace_monotone next trace).2
  have upper : next.zone.wp = m.zone.wp + 2^(n+rate) := h
  have mem := Array.mem_def.mp issued
  simp only [stage0, Array.toList_ofFn] at mem
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp mem
  intro eq
  have counters := congrArg AllocationId.counter eq
  change m.zone.wp + j.val = t.zone.wp + i at counters
  omega

end Aurora.OS.Storage
end
