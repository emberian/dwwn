module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveCustodyProof
public import Aurora.Target.AgaveEntry

/-! Link custody checks to PC zero of the actual loaded image. For a
non-initialization packet, its continuations may depend on the two-party
authorization derived here. Refusal skips the entire remaining verifier. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage.Custody
open Aurora.Prelude Aurora.Mounts.SvmMount Aurora.Target.SbpfV3
open VaultAbi AgaveCursor Bonsai
open Aurora.Protocol.DreggFiSpine

variable {b s : ByteArray} {a : Nat → Nat} {ix j : Nat} {r : Regs}
    {out : UInt64 × ByteArray} {tail : Code}

private structure Head (j ix : Nat) (r : Regs) : Prop where
  status : r 0 = agaveStatusInvalidAccountData
  ptr : r 4 = addr j
  input : r 6 = inputRegionStart
  packet : r 7 = addr ix
  frame : r 10 = stackRegionStart + 4096

private theorem head_guard : Guarded (Head j ix) := by
  refine ⟨?_,fun _ h => h.status⟩
  intro _ h i hi _
  rcases hi with rfl|rfl <;> exact ⟨h.status,h.ptr,h.input,h.packet,h.frame⟩

@[expose] def HeaderOK (b : ByteArray) (j ix : Nat) : Prop :=
  loadLE64 b (j+2) 1 = 1 ∧ loadLE64 b (j+3) 1 = 0 ∧
    (loadLE64 b (j+80) 8 = 2560 ∨ loadLE64 b (j+80) 8 = 3584) ∧
    (loadLE64 b ix 8 >>> 3) ≠ 0

private theorem size_test (h : Head j ix r)
    (base : Access b (Head j ix) .r4 j 80 8)
    (k : ∀ v, Head j ix v →
      (loadLE64 b (j+80) 8 = 2560 ∨ loadLE64 b (j+80) 8 = 3584) → Returns tail v b s out)
    (bad : ¬(loadLE64 b (j+80) 8 = 2560 ∨ loadLE64 b (j+80) 8 = 3584) →
      out = (agaveStatusInvalidAccountData,b)) :
    Returns ([.ldxdw .r1 .r4 80, .jeqImm .r1 (UInt32.ofNat stateSize) 2,
      .jeqImm .r1 (UInt32.ofNat extendedSize) 1, .exit] ++ tail) r b s out := by
  have k' := head_guard.stable _ h 1 (.inl rfl) (loadLE64 b (j+80) 8)
  refine readWord .r1 base h ?_
  refine branchSkip _ .eq (.imm 2560) [.jeqImm .r1 3584 1, .exit] 2 rfl rfl ?_ ?_
  · exact fun a => k _ k' (.inl (beq_iff_eq.mp a))
  · intro ne
    exact compareSkip 3584 k'.status (fun eq => k _ k' (.inr eq))
      (fun h2 => bad fun yes => yes.elim (fun e => ne (beq_iff_eq.mpr e)) h2)

private theorem data_test (h : Head j ix r) (size : b.size < 2^32)
    (room : ix+16 ≤ b.size)
    (k : ∀ v, At (j+88) ix (addr j) (v 5) v → (loadLE64 b ix 8 >>> 3) ≠ 0 →
      Returns tail v b s out)
    (bad : (loadLE64 b ix 8 >>> 3) = 0 → out = (agaveStatusInvalidAccountData,b)) :
    Returns ([.mov64Reg .r8 .r4, .add64Imm .r8 88, .ldxdw .r1 .r7 0, .mov32Imm .r2 3,
      .rsh64 .r1 .r2, .jneImm .r1 0 1, .exit] ++ tail) r b s out := by
  apply returns_alu _ .w64 .mov 8 (.reg 4) _ rfl rfl
  apply returns_alu _ .w64 .add 8 (.imm 88) _ rfl rfl
  have reach : Access b (fun v => v 7 = addr ix) .r7 ix 0 8 :=
    ⟨fun _ q => q, by decide, by omega, size⟩
  refine readWord .r1 reach ?_ ?_
  · exact h.packet
  apply returns_mov32
  apply returns_alu _ .w64 .rsh 1 (.reg 2) _ rfl rfl
  refine branchSkip _ .ne (.imm 0) [.exit] 1 rfl rfl ?_ ?_
  · intro nz
    refine k _ ⟨h.status,h.ptr,rfl,h.input,h.packet,?_,h.frame⟩ (bne_iff_ne.mp nz)
    exact (congrArg (· + UInt64.ofNat 88) h.ptr).trans (addr_add j 88)
  · intro zero
    have e : (loadLE64 b ix 8 >>> 3) = 0 :=
      Decidable.not_not.mp fun nz => zero (bne_iff_ne.mpr nz)
    rw [bad e, ← h.status]
    exact returns_exit

theorem returns_header (w : Window b s a) (room : ix+16 ≤ b.size)
    (status : r 0 = agaveStatusInvalidAccountData) (input : r 6 = inputRegionStart)
    (packet : r 7 = addr ix) (frame : r 10 = stackRegionStart + 4096)
    (k : ∀ v, At (a 0+88) ix (addr (a 0)) (v 5) v → HeaderOK b (a 0) ix → Returns tail v b s out)
    (bad : ¬HeaderOK b (a 0) ix → out = (agaveStatusInvalidAccountData,b)) :
    Returns (headerCode ++ tail) r b s out := by
  have access (d n : Nat) (len : d+n ≤ 488) : Access b (Head (a 0) ix) .r4 (a 0) d n :=
    ⟨fun _ h => h.ptr, by omega, Nat.le_trans (Nat.add_le_add_left len _) (w.room _ (by decide)), w.bound⟩
  have flags := (byteGuard (s := s) 1 head_guard (access 2 1 (by decide))).seq
    (byteGuard 0 head_guard (access 3 1 (by decide)))
  rw [headerCode, List.append_assoc, List.append_assoc, List.append_assoc,
    List.append_assoc, ← List.append_assoc (eqByte .r4 2 1)]
  refine w.record 0 (by decide) .r4 frame ?_
  refine flags (setRegFn r 4 (addr (a 0))) ⟨status,rfl,input,packet,frame⟩ _ _ ?_
    (fun h => bad fun ok => h ⟨ok.1,ok.2.1⟩)
  intro v hv f
  refine size_test hv (access 80 8 (by decide)) ?_ (fun h => bad fun ok => h ok.2.2.1)
  intro u hu n
  exact data_test hu w.bound room (fun z hz m => k z hz ⟨f.1,f.2,n,m⟩)
    (fun e => bad fun ok => ok.2.2.2 e)

/-- Account header offsets computed from all preceding lengths. -/
@[expose] def bases (ds : List Nat) (i : Nat) := skipRecords 8 (ds.take i)

private theorem monotone (p : Nat) (ds : List Nat) : p ≤ skipRecords p ds := by
  induction ds generalizing p with
  | nil => exact Nat.le_refl _
  | cons d ds ih =>
    rw [skipRecords_cons]
    exact Nat.le_trans (Nat.le_add_right _ _) (ih _)

private theorem enough (p : Nat) (ds : List Nat) (i : Nat) (hn : i < ds.length) :
    skipRecords p (ds.take i) + 488 ≤ skipRecords p ds := by
  induction ds generalizing p i with
  | nil => contradiction
  | cons d ds ih =>
    rw [skipRecords_cons]
    cases i with
    | zero =>
      change p + 488 ≤ _
      refine Nat.le_trans ?_ (monotone (p + stride d) ds)
      unfold stride
      omega
    | succ i =>
      rw [List.take_succ_cons, skipRecords_cons]
      exact ih _ i (Nat.lt_of_succ_lt_succ hn)

@[expose] def entry : Code := VaultAbi.prologue ++ dispatch .initialize firstWrite ++ verifyAccountState

theorem entry_eq :
    entry = agaveCursor 8 ++ (headerCode ++ checkKeys) := by
  simp only [entry, VaultAbi.prologue, headerCode, checkKeys, List.append_assoc]

/-- The error discriminator gives the same precedence as execution.
Malformed state or trailer data is checked before missing signatures. -/
@[expose] def refusal (b : ByteArray) (a : Nat → Nat) (ix : Nat) : UInt64 :=
  if loadLE64 b (a 0+2) 1 == 1 && loadLE64 b (a 0+3) 1 == 0 &&
     (loadLE64 b (a 0+80) 8 == 2560 || loadLE64 b (a 0+80) 8 == 3584) &&
     (loadLE64 b ix 8 >>> 3) != 0 && loadLE64 b (a 1+1) 1 != 1 then
    agaveStatusMissingSignature else agaveStatusInvalidAccountData

theorem refusal_ne (b : ByteArray) (a : Nat → Nat) (ix : Nat) : refusal b a ix ≠ 0 := by
  unfold refusal
  split
  · decide
  · decide

private theorem refused (b : ByteArray) (a : Nat → Nat) (ix : Nat) :
    refusal b a ix = agaveStatusMissingSignature ↔
      HeaderOK b (a 0) ix ∧ loadLE64 b (a 1+1) 1 ≠ 1 := by
  unfold refusal
  have ne : agaveStatusInvalidAccountData ≠ agaveStatusMissingSignature := by decide
  simp only [HeaderOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, and_assoc]
  split <;> rename_i h
  · exact iff_of_true rfl h
  · exact iff_of_false ne h

theorem returns_entry (ds : List Nat) (n : ds.length = 8)
    (space : b.size < 2^32) (room : skipRecords 8 ds + 16 ≤ b.size)
    (count : loadLE64 b 0 8 = 8) (headers : Headers b 8 ds)
    (op : loadLE64 b (skipRecords 8 ds+8) 8 ≠ 0)
    (input : r 1 = inputRegionStart) (fp : r 10 = stackRegionStart + 4096)
    (stack : 4096 ≤ s.size)
    (k : ∀ u t, Window b t (bases ds) →
      At (bases ds 0+88) (skipRecords 8 ds) (addr (bases ds 6)) (addr (bases ds 3)) u →
      HeaderOK b (bases ds 0) (skipRecords 8 ds) → Admitted b (bases ds) →
      let c := (opening b (bases ds 0 + 88)).custody
      c.authorizes (signedKeys b (bases ds)) = true →
      (∀ xs, (∀ key ∈ xs, key = c.programPda) → c.authorizes xs = false) →
      c.authorizes [c.ownerKey,c.peerOrRecoveryKey] = true → Returns tail u b t out)
    (err : ¬(HeaderOK b (bases ds 0) (skipRecords 8 ds) ∧ Admitted b (bases ds)) →
      out = (refusal b (bases ds) (skipRecords 8 ds), b)) :
    Returns (entry ++ tail) r b s out := by
  rw [entry_eq, ← n, List.append_assoc, List.append_assoc]
  refine returns_cursor ds (by omega) input fp stack (by omega) (by rw [n]; exact count)
    headers ?_
  intro z t status ibase tr _ _ frame sz slots
  have w : Window b t (bases ds) :=
    ⟨fun i hi => Nat.le_trans (enough 8 ds i (by omega)) (by omega),space,
      sz.symm ▸ stack,fun i hi => slots i (by omega)⟩
  have wrong (h : ¬(HeaderOK b (bases ds 0) (skipRecords 8 ds) ∧ Admitted b (bases ds)))
      (no : ¬(HeaderOK b (bases ds 0) (skipRecords 8 ds) ∧
        loadLE64 b (bases ds 1+1) 1 ≠ 1)) : out = (agaveStatusInvalidAccountData,b) := by
    rw [err h]
    have hn := mt (refused b (bases ds) (skipRecords 8 ds)).mp no
    unfold refusal at hn ⊢
    split at hn <;> rename_i cond
    · exact (hn rfl).elim
    · rw [ite_eq_right cond]
  refine returns_header w room status ibase tr (frame.trans fp) ?_
    (fun h => wrong (fun p => h p.1) (fun p => h p.1))
  intro u hu ok
  refine returns_checkKeys w hu room op ?_ ?_ ?_
  · intro v hv pass
    have evidence := custody_policy pass.2.1 pass.2.2.2
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,yes,alone,_,recover,_⟩ := evidence
    exact k v t w hv ok pass yes alone recover
  · intro sig
    rw [err (fun p => sig p.2.1), (refused _ _ _).mpr ⟨ok,sig⟩]
  · intro sig h
    exact wrong (fun p => h p.2) (fun p => p.2 sig)

/-- Admission of the guard prefix is equivalent to a legitimate request,
with no hypotheses on signer bytes, SPL metadata or program owner fields.
The test suffix is exactly the regular zero return. -/
theorem entry_result (ds : List Nat) (n : ds.length = 8)
    (space : b.size < 2^32) (room : skipRecords 8 ds + 16 ≤ b.size)
    (count : loadLE64 b 0 8 = 8) (headers : Headers b 8 ds)
    (op : loadLE64 b (skipRecords 8 ds+8) 8 ≠ 0)
    (input : r 1 = inputRegionStart) (fp : r 10 = stackRegionStart + 4096)
    (stack : 4096 ≤ s.size) :
    let ok := HeaderOK b (bases ds 0) (skipRecords 8 ds) ∧ Admitted b (bases ds)
    let code := entry ++ success
    runVault code.length (vaultState (code.map encodeInsnWord).toArray 0 code.length r b s) =
      some (0,b) ↔ ok := by
  intro ok code
  have len : code.length < 2^64 := by
    unfold code entry
    have hw := dispatch_fits.1
    rw [List.length_append, List.length_append, List.length_append,
      dispatch,List.length_append]
    have hp : VaultAbi.prologue.length < 65536 := by decide +kernel
    have hk : verifyAccountState.length < 65536 := by decide +kernel
    have hs : success.length = 2 := rfl
    rw [hs,List.length_cons,List.length_cons,List.length_nil]
    omega
  have pos : EncodedAt (code.map encodeInsnWord).toArray 0 code := by
    intro i ins h
    rw [Nat.zero_add, List.getElem?_toArray, List.getElem?_map, h]
    rfl
  constructor
  · intro observed
    apply Classical.byContradiction
    intro bad
    have run : Returns code r b s (refusal b (bases ds) (skipRecords 8 ds), b) :=
      returns_entry ds n space room count headers op input fp stack
        (fun _ _ _ _ good accept => (bad ⟨good,accept⟩).elim) (fun _ => rfl)
    have he := run _ _ code.length (by omega) (Nat.le_refl _) pos
    rw [observed,Option.some.injEq,Prod.mk.injEq] at he
    exact refusal_ne _ _ _ he.1.symm
  · intro accepted
    have run : Returns code r b s (0,b) := by
      refine returns_entry ds n space room count headers op input fp stack ?_
        (fun neg => (neg accepted).elim)
      intro u _ _ _ _ _ _ _ _ _
      apply returns_mov32
      exact returns_exit
    exact run _ _ _ (by omega) (Nat.le_refl _) pos

private theorem entry_prefix : ∃ tail, VaultAbi.before = entry ++ tail := by
  simp only [entry, VaultAbi.before, List.append_assoc]
  exact ⟨_,rfl⟩

/-- Refusal in the production ELF starts at PC zero and places no
obligation on the validity of the APRF or CPI request. The expected
account addresses are computed from actual serialized lengths. -/
theorem compiledBonsaiVault_custody_reject {elf : ByteArray}
    (built : compileBonsaiVault = some elf) (ds : List Nat) (n : ds.length = 8)
    (space : b.size < 2^32) (room : skipRecords 8 ds + 16 ≤ b.size)
    (count : loadLE64 b 0 8 = 8) (headers : Headers b 8 ds)
    (op : loadLE64 b (skipRecords 8 ds+8) 8 ≠ 0)
    (input : r 1 = inputRegionStart) (fp : r 10 = stackRegionStart + 4096)
    (stack : 4096 ≤ s.size)
    (denied : ¬(HeaderOK b (bases ds 0) (skipRecords 8 ds) ∧ Admitted b (bases ds))) :
    let err := refusal b (bases ds) (skipRecords 8 ds)
    ∃ img, loadStrictSbpfV3 elf = some img ∧ img.entryPc = 0 ∧ err ≠ 0 ∧
      ∀ cu, entry.length ≤ cu →
        runVault cu (vaultState img.words.toArray img.entryPc cu r b s) = some (err,b) := by
  intro err
  obtain ⟨img,body,loaded,h0,_,admissible,_,image⟩ := compiledBonsaiVault_image elf built
  obtain ⟨suffix,layout⟩ := entry_prefix
  have size := of_decide_eq_true (p := 0 < img.words.length ∧ 8 * img.words.length < 2^32)
    (Bool.and_eq_true_iff.mp admissible).1
  rw [layout,List.append_assoc entry,List.append_assoc entry] at image
  have hlen : entry.length ≤ img.words.length := by
    rw [image,List.length_map,List.length_append]; exact Nat.le_add_right _ _
  refine ⟨img,loaded,h0,refusal_ne _ _ _,?_⟩
  intro cu budget
  have run : Returns (entry ++ []) r b s (err,b) :=
    returns_entry ds n space room count headers op input fp stack
      (fun _ _ _ _ good pass => (denied ⟨good,pass⟩).elim) (fun _ => rfl)
  rw [List.append_nil] at run
  rw [h0]
  apply run _ _ _ (by omega) budget
  intro j i hj
  have lt := (List.getElem?_eq_some_iff.mp hj).choose
  rw [Nat.zero_add, List.getElem?_toArray, image, List.getElem?_map,
    List.getElem?_append_left lt, hj]
  rfl

namespace Example

def sizes : List Nat := [2560,0,0,165,82,165,355,36]
def atIndex := bases sizes

/-- Token account owners and the final program key encode Token-2022. -/
private def programByte (i : Nat) : UInt8 :=
  [6,221,246,225,238,117,143,222,24,66,93,188,228,108,205,218,
   182,26,252,77,131,185,13,39,254,189,249,40,216,161,139,252].getD i 0

private def octet (i : Nat) : UInt8 :=
  if 33616 ≤ i && i < 33648 then programByte (i-33616)
  else if 44120 ≤ i && i < 44152 then programByte (i-44120)
  else if 54544 ≤ i && i < 54576 then programByte (i-54544)
  else if 65048 ≤ i && i < 65080 then programByte (i-65048)
  else if 75712 ≤ i && i < 75744 then programByte (i-75712)
  else match i with
    | 0 => 8
    | 8 | 12904 | 23240 | 33576 | 44080 | 54504 | 65008 | 75704 => 255
    | 10 | 12905 | 75707 | 96 => 1
    | 89 => 10
    | 33656 | 54584 => 165
    | 44160 => 82
    | 65088 => 99
    | 65089 => 1
    | 75784 => 36
    | 65096 => 2
    | 65097 => 3
    | 65098 | 33772 | 44213 | 54700 => 1
    | 144 | 23248 | 65099 => 11
    | 176 | 12912 | 65131 => 12
    | 208 | 65163 | 54624 => 13
    | 368 | 33584 => 14
    | 400 | 44088 | 33664 | 54592 => 15
    | 432 | 54512 => 16
    | 464 | 65016 | 33696 => 17
    | 86080 => 112
    | 86088 => 1
    | _ => 0

def inputBytes : ByteArray := ⟨Array.ofFn fun i : Fin 86232 => octet i.val⟩

theorem size : inputBytes.size = 86232 := Array.size_ofFn

private def block (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (octet i).toNat + 256 * block (i+1) n

private theorem get (n i : Nat) (h : i<n) :
    (ByteArray.mk (Array.ofFn fun j : Fin n => octet j.val)).get! i = octet i := by
  let a := Array.ofFn fun j : Fin n => octet j.val
  change a[i]! = octet i
  rw [getElem!_pos a i (show i<a.size from by rw [show a.size=n from Array.size_ofFn]; exact h)]
  simp only [a, Array.getElem_ofFn]

private theorem field (i n : Nat) (h : i+n ≤ 86232) :
    loadLE64 inputBytes i n = UInt64.ofNat (block i n) := by
  apply congrArg UInt64.ofNat
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [loadLE, block, ih _ (by omega)]
    unfold inputBytes
    rw [get 86232 i (by omega)]

theorem fields : TokenPolicy inputBytes atIndex ∧ Pinned inputBytes atIndex ∧
    Admitted inputBytes atIndex ∧ HeaderOK inputBytes (atIndex 0) 86080 := by
  have t : TokenPolicy inputBytes atIndex := by
    unfold TokenPolicy
    simp (disch := decide +kernel) only [read32, tokenId, Ne, Hash256.mk.injEq, field]
    repeat' apply And.intro
    all_goals decide +kernel
  have p : Pinned inputBytes atIndex := by
    unfold Pinned
    simp (disch := decide +kernel) only [read32, Hash256.mk.injEq, field]
    decide +kernel
  refine ⟨t,p,⟨?_,t,?_,p⟩,?_⟩ <;>
    simp (disch := decide +kernel) only [HeaderOK,field] <;> decide +kernel

private theorem headers : Headers inputBytes 8 sizes := by
  simp (disch := decide +kernel) only [sizes, Headers, field, size]
  repeat' apply And.intro
  all_goals decide +kernel

private def frame := saveAll (zeroBytes 4096) 0 8 sizes

private def regs : Regs := fun i =>
  match i.val with
  | 0 => agaveStatusInvalidAccountData
  | 4 => addr (atIndex 6)
  | 5 => addr (atIndex 1)
  | 6 => inputRegionStart
  | 7 => addr 86080
  | 8 => addr (atIndex 0+88)
  | 10 => stackRegionStart + 4096
  | _ => 0

private abbrev bank := At (atIndex 0+88) 86080 (addr (atIndex 6)) (addr (atIndex 1))

private theorem window : Window inputBytes frame atIndex := by
  have hs : (zeroBytes 4096).size = 4096 := Array.size_replicate
  constructor
  · rw [size]
    intro i h
    have all : ∀ j, j < 8 → atIndex j + 488 ≤ 86232 := by
      simp only [Nat.forall_lt_succ_left, Nat.not_lt_zero, false_implies, forall_const, and_true]
      decide +kernel
    exact all i h
  · rw [size]; decide
  · rw [frame, saveAll_size,hs]; decide
  · intro i hi
    simpa only [frame, atIndex, bases, Nat.zero_add] using
      saved_pointer (zeroBytes 4096) 0 8 sizes i hi (by decide) (Nat.le_of_eq hs.symm)

private theorem window_witness :
    Window inputBytes frame atIndex ∧
    Head (atIndex 6) 86080 regs ∧
    At (atIndex 0+88) 86080 (addr (atIndex 6)) (addr (atIndex 1)) regs ∧
    Guarded bank ∧
    Access inputBytes bank .r4 (atIndex 6) 123 32 ∧
    Access inputBytes bank .r5 (atIndex 1) 8 32 ∧
    Guards inputBytes frame bank bank (sameWords .r4 123 .r5 8 4)
      (read32 inputBytes (atIndex 6+123) = read32 inputBytes (atIndex 1+8)) ∧
    Guards inputBytes frame bank bank (distinctKeys .r4 123 .r4 155)
      (read32 inputBytes (atIndex 6+123) ≠ read32 inputBytes (atIndex 6+155)) := by
  refine ⟨window, ⟨rfl,rfl,rfl,rfl,rfl⟩, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, at_guarded,
    window.r4 _ _ _ (by decide) (by decide), window.r5 _ _ _ (by decide) (by decide), ?_, ?_⟩
  · exact key_eq at_guarded (window.r4 6 123 32 (by decide) (by decide))
      (window.r5 1 8 32 (by decide) (by decide))
  · exact key_ne at_guarded (window.r4 6 123 32 (by decide) (by decide))
      (window.r4 6 155 32 (by decide) (by decide))

/-- The eight serialized records reach the success continuation. The owner
really signs, the multisig has a different recovery key, and the packet
begins beyond the positive range of signed 16-bit offsets. -/
theorem admitted_example :
    let code := entry ++ success
    let img := (code.map encodeInsnWord).toArray
    Headers inputBytes 8 sizes ∧ skipRecords 8 sizes = 86080 ∧
    runVault code.length (vaultState img 0 code.length sampleRegs inputBytes (zeroBytes 4096)) =
      some (0,inputBytes) := by
  have ptr : skipRecords 8 sizes = 86080 := by decide +kernel
  refine ⟨headers, ptr, ?_⟩
  apply (entry_result sizes rfl (by rw [size]; decide) (by rw [ptr,size]; decide)
    (by rw [field 0 8 (by decide)]; decide +kernel) headers
    (by rw [ptr, field _ _ (by decide)]; decide +kernel)
    rfl rfl (Nat.le_of_eq (show (zeroBytes 4096).size = 4096 from Array.size_replicate).symm)).mpr
  rw [ptr]
  exact ⟨fields.2.2.2,fields.2.2.1⟩

end Example

end Aurora.Target.ChainPackage.Custody
end
