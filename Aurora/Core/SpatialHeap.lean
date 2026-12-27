module

public import Aurora.Core.Syntax

/-!
Physical interpretation of guarded views. A mutable allocation is a whole
aligned 64-bit cell. Subword accesses start at its base and own the whole
word. This conservative granularity matches memStore,
which replaces the entire machine word even for a masked store.
-/
public section
namespace Aurora.Core.Spatial
open Aurora.Core.Syntax Aurora.Core.Umem

structure HeapModel where
  realizes : MachineState → UmemView → Prop
  intact : UmemView → MachineState → MachineState → Prop

/-- Prefix-free base-eight digits, low digit first. Each continuation
reduces the number by a factor of eight. The structural counter supplies
a conservative bound and is untouched on early return. -/
@[expose] def radixDigits (n : Nat) : NibPath := go n n
where
  go : Nat → Nat → NibPath
    | 0, m => [⟨m % 8, Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 8)) (by decide)⟩]
    | fuel+1, m =>
      if h : m < 8 then [⟨m, Nat.lt_trans h (by decide)⟩]
      else ⟨8 + m % 8, Nat.add_lt_add_left (Nat.mod_lt _ (by decide : 0 < 8)) 8⟩ ::
        go fuel (m / 8)

@[expose] def radix (n : Nat) : NibPath :=
  if h : n < 8 then [⟨n, Nat.lt_trans h (by decide)⟩] else radixDigits n

/-- Numerical projection of an isolated field of a spatial path. -/
@[expose] def radixValue : NibPath → Nat
  | [] => 0
  | i :: rest => i.val % 8 + 8 * radixValue rest

private theorem radixValue_go (fuel n : Nat) (h : n ≤ fuel) :
    radixValue (radixDigits.go fuel n) = n := by
  induction fuel generalizing n with
  | zero =>
    have hn := Nat.eq_zero_of_le_zero h
    subst n
    rfl
  | succ fuel ih =>
    rw [radixDigits.go]
    split
    · next small =>
      simp only [radixValue, Nat.mod_eq_of_lt small, Nat.mul_zero, Nat.add_zero]
    · next large =>
      have dec : n / 8 < n :=
        Nat.div_lt_self (Nat.lt_of_lt_of_le (by decide : 0 < 8) (Nat.le_of_not_lt large)) (by decide)
      rw [radixValue, ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le dec h))]
      simp only [Nat.add_mod_left, Nat.mod_mod, Nat.mod_add_div]

theorem radixValue_radix (n : Nat) : radixValue (radix n) = n := by
  rw [radix]
  split
  · next small => simp only [radixValue, Nat.mod_eq_of_lt small, Nat.mul_zero, Nat.add_zero]
  · exact radixValue_go n n (Nat.le_refl _)

theorem radix_injective {m n : Nat} (h : radix m = radix n) : m = n :=
  (radixValue_radix m).symm.trans ((congrArg radixValue h).trans (radixValue_radix n))

@[expose] def wordPath (space : Nat) (a : BitVec 64) : NibPath :=
  1 :: radix space ++ radix (a.toNat / 8)

@[expose] def padPath (nonce : Nat) : NibPath := 2 :: radix nonce

@[expose] def slotPath (i : Nat) : NibPath := 0 :: radix i

@[expose] def focus (p : NibPath) (v : UmemView) : UmemView :=
  (resolveGuardedView p v).getD .hole

/-- Resolution commutes with disjoint union, including compressed guards. -/
theorem focus_op (p : NibPath) {x y z : UmemView} (h : viewOp x y = some z) :
    viewOp (focus p x) (focus p y) = some (focus p z) := by
  induction x generalizing p y z with
  | hole =>
    rw [viewOp_hole_left] at h
    cases h
    exact viewOp_hole_left _
  | roSensory d =>
    cases y with
    | hole =>
      cases h
      exact viewOp_hole_right _
    | roSensory e =>
      simp only [viewOp] at h
      split at h
      · subst e
        cases h
        cases p with
        | nil => exact roSensory_idempotent d
        | cons => rfl
      · cases h
    | exclLeaf | capNode => cases h
  | exclLeaf k =>
    cases y with
    | hole =>
      cases h
      exact viewOp_hole_right _
    | roSensory | exclLeaf | capNode => cases h
  | capNode gb gl b u ih =>
    cases y with
    | hole =>
      rw [viewOp_hole_right] at h
      cases h
      exact viewOp_hole_right _
    | roSensory | exclLeaf => cases h
    | capNode gb' gl' b' v =>
      obtain ⟨rfl, rfl, rfl, w, hw, rfl⟩ :=
        (viewOp_capNode_eq_some_iff _ _ _ _ _ _ _ _ _).mp h
      unfold focus
      simp only [resolveGuardedView]
      cases stripGuardNibs (guardBitsToNibs gb gl) p with
      | none => rfl
      | some rest =>
        cases rest with
        | nil => exact h
        | cons i t => exact ih i t (hw i)

theorem exclusive_focus {x y z : UmemView} {p : NibPath} {k : ExclKind}
    (h : viewOp x y = some z) (hx : focus p x = .exclLeaf k) :
    focus p y = .hole ∧ focus p z = .exclLeaf k := by
  have he := focus_op p h
  rw [hx] at he
  generalize focus p y = b at *
  cases b <;> simp only [viewOp, Option.some.injEq] at he
  · exact ⟨rfl, he.symm⟩
  all_goals contradiction

/-- The phantom pointer type is irrelevant to physical exclusion. -/
@[expose] def OwnsBytes {α : Type} (_ty : α) (v : UmemView)
    (space : Nat) (base : BitVec 64) (bytes : Nat) : Prop :=
  ∀ i, i < bytes → ∃ k, focus (wordPath space (base + BitVec.ofNat 64 i)) v = .exclLeaf k ∧
    (k = .rwTwistPage 0 ∨ ∃ d, k = .anchoredCell d)

theorem overlapping_typed_pointers_refuted {α β : Type} {a : α} {b : β}
    {x y : UmemView} {space n m i j : Nat} {u v : BitVec 64}
    (hx : OwnsBytes a x space u n) (hy : OwnsBytes b y space v m)
    (hi : i < n) (hj : j < m)
    (alias : u + BitVec.ofNat 64 i = v + BitVec.ofNat 64 j) :
    viewOp x y = none := by
  obtain ⟨_, h₁, _⟩ := hx i hi
  obtain ⟨_, h₂, _⟩ := hy j hj
  rw [alias] at h₁
  cases h : viewOp x y with
  | none => rfl
  | some z =>
    rw [(exclusive_focus h h₁).1] at h₂
    cases h₂

@[expose] def bytesLE (v : BitVec 64) : ByteArray :=
  ⟨Array.ofFn fun i : Fin 8 => UInt8.ofNat (v.toNat / 256 ^ i.val)⟩

/-- Register pairs hold the generation and status. The DMA permit survives
both in-flight and draining states. The software permit expires on cancel. -/
@[expose] def leaseAt (s : MachineState) (i : Nat) (dma : Bool) : GenLeaseSlot :=
  let g := (s.regs (2*i)).toNat
  let status := s.regs (2*i+1)
  ⟨dma, if status = 1 then .inFlight g else if status = 2 then .canceling g else .idle g⟩

inductive Models (s : MachineState) : NibPath → UmemView → Prop where
  | empty (p) : Models s p .hole
  | branch (p x n b f) : Models s p (.capNode x n b f)
  | mutableWord (sp : Nat) (a : BitVec 64) (aligned : a.toNat % 8 = 0) :
      Models s (wordPath sp a) (.exclLeaf (.rwTwistPage 0))
  | exactWord (sp : Nat) (a : BitVec 64) (aligned : a.toNat % 8 = 0) :
      Models s (wordPath sp a) (.exclLeaf (.anchoredCell (bytesLE (s.mem sp a))))
  | sensory (sp : Nat) (a : BitVec 64) (aligned : a.toNat % 8 = 0) :
      Models s (wordPath sp a) (.roSensory (bytesLE (s.mem sp a)))
  | soon (i g) (gen : (s.regs (2*i)).toNat = g) (live : s.regs (2*i+1) = 1) :
      Models s (slotPath i) (.exclLeaf (.soonSlot i g))
  | parked (i g) (gen : (s.regs (2*i)).toNat = g) (live : s.regs (2*i+1) = 1) :
      Models s (slotPath i) (.exclLeaf (.parkedSlot i g))
  | fresh (n) (future : s.blindNonce ≤ n) : Models s (padPath n) (.exclLeaf (.padTicket n))
  | retired (n) (past : n < s.blindNonce) : Models s (padPath n) (.exclLeaf (.retiredPad n))
  | dma (i g) (gen : (s.regs (2*i)).toNat = g)
      (live : s.regs (2*i+1) = 1 ∨ s.regs (2*i+1) = 2) :
      Models s (slotPath i) (.exclLeaf (.inFlightLease i g))

@[expose] def concreteUmemHeapModel : HeapModel where
  realizes s v := ∀ p, Models s p (focus p v)
  intact f s t :=
    (∀ sp a, focus (wordPath sp a) f ≠ .hole → t.mem sp a = s.mem sp a) ∧
    (∀ i, focus (slotPath i) f ≠ .hole →
      t.regs (2*i) = s.regs (2*i) ∧ t.regs (2*i+1) = s.regs (2*i+1))

theorem concrete_intact_refl (f : UmemView) (s : MachineState) :
    concreteUmemHeapModel.intact f s s :=
  ⟨fun _ _ _ => rfl, fun _ _ => ⟨rfl,rfl⟩⟩

theorem concrete_intact_trans {f : UmemView} {s t u : MachineState}
    (h : concreteUmemHeapModel.intact f s t) (k : concreteUmemHeapModel.intact f t u) :
    concreteUmemHeapModel.intact f s u :=
  ⟨fun sp a ha => (k.1 sp a ha).trans (h.1 sp a ha), fun i hi =>
    ⟨(k.2 i hi).1.trans (h.2 i hi).1, (k.2 i hi).2.trans (h.2 i hi).2⟩⟩

private theorem focus_sub {x y z : UmemView} {p : NibPath}
    (h : viewOp x y = some z) (hne : focus p x ≠ .hole) : focus p z ≠ .hole := by
  intro e
  have k := focus_op p h
  rw [e] at k
  generalize focus p y = v at k
  cases hf : focus p x with
  | hole => exact hne hf
  | roSensory d =>
    rw [hf] at k
    cases v with
    | roSensory => simp only [viewOp] at k; split at k <;> cases k
    | _ => cases k
  | exclLeaf a =>
    rw [hf] at k
    cases v <;> cases k
  | capNode gb gl b u =>
    rw [hf] at k
    cases v with
    | capNode =>
      obtain ⟨_,_,_,_,_,he⟩ := (viewOp_capNode_eq_some_iff _ _ _ _ _ _ _ _ _).mp k
      cases he
    | _ => cases k

theorem concrete_intact_sub {x y z : UmemView} {s t : MachineState}
    (h : viewOp x y = some z) (hz : concreteUmemHeapModel.intact z s t) :
    concreteUmemHeapModel.intact x s t :=
  ⟨fun sp a ha => hz.1 sp a (focus_sub h ha), fun i hi => hz.2 i (focus_sub h hi)⟩

/-! The endpoint occupies words at 0 and 8, with a DMA token in slot 0.
The witness frame owns word 16. The update lemma quantifies over *all* frames. -/
@[expose] def node := UmemView.capNode 0 0 0

@[expose] def layout (token data extra : UmemView) : UmemView :=
  node fun i =>
    if i = 0 then node fun j => if j = 0 then token else .hole
    else if i = 1 then node fun j =>
      if j = 0 then node fun k =>
        if k = 0 ∨ k = 1 then data else if k = 2 then extra else .hole
      else .hole
    else .hole

@[expose] def ipcOwn (g : Nat) :=
  layout (.exclLeaf (.inFlightLease 0 g)) (.exclLeaf (.rwTwistPage 0)) .hole
@[expose] def ipcFrame :=
  layout .hole .hole (.exclLeaf (.rwTwistPage 0))
@[expose] def ipcTotal (g : Nat) :=
  layout (.exclLeaf (.inFlightLease 0 g)) (.exclLeaf (.rwTwistPage 0)) (.exclLeaf (.rwTwistPage 0))

theorem ipc_split (g : Nat) : viewOp (ipcOwn g) ipcFrame = some (ipcTotal g) := by
  unfold ipcOwn ipcFrame ipcTotal layout node
  apply viewOp_capNode_of_slots
  intro i
  split
  · apply viewOp_capNode_of_slots
    intro j
    split <;> rfl
  · split
    · apply viewOp_capNode_of_slots
      intro j
      split
      · apply viewOp_capNode_of_slots
        intro k
        split
        · rfl
        · split <;> rfl
      · rfl
    · rfl

theorem ipcFrame_nonempty :
    focus (wordPath 0 16) ipcFrame = .exclLeaf (.rwTwistPage 0) := by rfl

@[expose] def Located (s : MachineState) (p : NibPath) (v : UmemView) : Prop :=
  ∀ q, Models s (p ++ q) (focus q v)

theorem located_node {s p} {f : Nib → UmemView}
    (h : ∀ i, Located s (p ++ [i]) (f i)) : Located s p (node f) := by
  intro q
  cases q with
  | nil => exact .branch _ _ _ _ _
  | cons i q =>
    have h' := h i q
    rw [List.append_assoc] at h'
    exact h'

theorem located_empty {s p} : Located s p .hole := fun _ => .empty _

theorem located_leaf {s p k} (h : Models s p (.exclLeaf k)) :
    Located s p (.exclLeaf k) := by
  intro q
  cases q with
  | nil => rw [List.append_nil]; exact h
  | cons => exact .empty _

theorem ipc_realized (s : MachineState) (g : Nat) (hg : (s.regs 0).toNat = g)
    (hs : s.regs 1 = 1) : concreteUmemHeapModel.realizes s (ipcTotal g) := by
  change Located s [] (ipcTotal g)
  unfold ipcTotal layout
  apply located_node
  intro i
  split
  · subst i
    apply located_node
    intro j
    split
    · subst j
      exact located_leaf (.dma 0 g hg (.inl hs))
    · exact located_empty
  · split
    · subst i
      apply located_node
      intro j
      split
      · subst j
        apply located_node
        intro k
        split
        · next h =>
            rcases h with rfl | rfl
            · exact located_leaf (.mutableWord 0 0 rfl)
            · exact located_leaf (.mutableWord 0 8 rfl)
        · split
          · subst k
            exact located_leaf (.mutableWord 0 16 rfl)
          · exact located_empty
      · exact located_empty
    · exact located_empty

theorem ipc_update {s t : MachineState} {g : Nat} {f z : UmemView}
    (split : viewOp (ipcOwn g) f = some z) (hr : concreteUmemHeapModel.realizes s z)
    (hm : ∀ sp a, (sp = 0 ∧ a = 8) ∨ t.mem sp a = s.mem sp a)
    (hreg : ∀ i, i = 1 ∨ t.regs i = s.regs i)
    (hs : t.regs 1 = 1 ∨ t.regs 1 = 2) (hn : t.blindNonce = s.blindNonce) :
    concreteUmemHeapModel.realizes t z ∧ concreteUmemHeapModel.intact f s t := by
  have data := exclusive_focus (p := wordPath 0 8) (k := .rwTwistPage 0) split rfl
  have tok := exclusive_focus (p := slotPath 0) (k := .inFlightLease 0 g) split rfl
  have gen (i : Nat) : t.regs (2*i) = s.regs (2*i) :=
    (hreg _).resolve_left (by omega)
  have status (i : Nat) (h : i ≠ 0) : t.regs (2*i+1) = s.regs (2*i+1) :=
    (hreg _).resolve_left (by omega)
  constructor
  · intro p
    have h := hr p
    generalize he : focus p z = v at h ⊢
    cases h with
    | empty => exact .empty _
    | branch => exact .branch _ _ _ _ _
    | mutableWord sp a ha => exact .mutableWord sp a ha
    | exactWord sp a ha =>
      rcases hm sp a with ⟨rfl,rfl⟩ | eq
      · rw [data.2] at he; cases he
      · rw [← eq]; exact .exactWord sp a ha
    | sensory sp a ha =>
      rcases hm sp a with ⟨rfl,rfl⟩ | eq
      · rw [data.2] at he; cases he
      · rw [← eq]; exact .sensory sp a ha
    | soon i n hg hl =>
      cases i with
      | zero => rw [tok.2] at he; cases he
      | succ i => exact .soon _ _ (by rw [gen, hg]) (by rw [status _ (Nat.succ_ne_zero i), hl])
    | parked i n hg hl =>
      cases i with
      | zero => rw [tok.2] at he; cases he
      | succ i => exact .parked _ _ (by rw [gen, hg]) (by rw [status _ (Nat.succ_ne_zero i), hl])
    | fresh n h => exact .fresh n (hn.symm ▸ h)
    | retired n h => exact .retired n (hn.symm ▸ h)
    | dma i n hg hl =>
      refine .dma i n (by rw [gen, hg]) ?_
      cases i with
      | zero => exact hs
      | succ i => rw [status _ (Nat.succ_ne_zero i)]; exact hl
  · constructor
    · intro sp a ha
      rcases hm sp a with ⟨rfl,rfl⟩ | eq
      · exact absurd data.1 ha
      · exact eq
    · intro i hi
      exact ⟨gen i, status i (fun e => hi (e ▸ tok.1))⟩


/-- Changing a word cannot affect a different physical path. -/
theorem Models.transfer {s t : MachineState} {p : NibPath} {u : UmemView}
    (h : Models s p u) (hg : t.regs = s.regs)
    (hm : ∀ i a, p = wordPath i a → t.mem i a = s.mem i a)
    (hn : s.blindNonce ≤ t.blindNonce)
    (hf : ∀ n, p = padPath n → s.blindNonce ≤ n → t.blindNonce ≤ n) :
    Models t p u := by
  cases h with
  | empty => exact .empty _
  | branch => exact .branch _ _ _ _ _
  | mutableWord i a ha => exact .mutableWord i a ha
  | exactWord i a ha => rw [← hm i a rfl]; exact .exactWord i a ha
  | sensory i a ha => rw [← hm i a rfl]; exact .sensory i a ha
  | fresh n h => exact .fresh n (hf n rfl h)
  | retired n h => exact .retired n (Nat.lt_of_lt_of_le h hn)
  | soon i g h l => exact .soon i g (by rw [hg,h]) (by rw [hg,l])
  | parked i g h l => exact .parked i g (by rw [hg,h]) (by rw [hg,l])
  | dma i g h l => exact .dma i g (by rw [hg,h]) (by rw [hg]; exact l)

theorem word_intact {s t : MachineState} {f : UmemView} {sp : Nat} {a : BitVec 64}
    (hole : focus (wordPath sp a) f = .hole)
    (hm : ∀ i b, (i = sp ∧ b = a) ∨ t.mem i b = s.mem i b)
    (hg : t.regs = s.regs) : concreteUmemHeapModel.intact f s t := by
  refine ⟨?_, fun _ _ => by rw [hg]; exact ⟨rfl,rfl⟩⟩
  intro i b hb
  rcases hm i b with ⟨rfl,rfl⟩ | e
  · exact absurd hole hb
  · exact e

theorem mutable_update {s t : MachineState} {w f z : UmemView} {sp : Nat} {a : BitVec 64}
    (hw : focus (wordPath sp a) w = .exclLeaf (.rwTwistPage 0))
    (split : viewOp w f = some z) (hr : concreteUmemHeapModel.realizes s z)
    (hm : ∀ i b, (i = sp ∧ b = a) ∨ t.mem i b = s.mem i b)
    (hg : t.regs = s.regs) (hn : t.blindNonce = s.blindNonce) :
    concreteUmemHeapModel.realizes t z ∧ concreteUmemHeapModel.intact f s t := by
  obtain ⟨hole,total⟩ := exclusive_focus split hw
  refine ⟨?_, word_intact hole hm hg⟩
  intro p
  by_cases he : p = wordPath sp a
  · subst p
    have h := hr (wordPath sp a)
    rw [total] at h ⊢
    generalize ep : wordPath sp a = q at h ⊢
    cases h with
    | mutableWord i b hb => exact .mutableWord i b hb
  · refine (hr p).transfer hg ?_ (Nat.le_of_eq hn.symm) (fun n _ h => by rw [hn]; exact h)
    intro i b eq
    rcases hm i b with ⟨rfl,rfl⟩ | e
    · exact absurd eq he
    · exact e

/-- The high address-space bit reserves private regions. The label depends
only on the space, so aliases and replacement of an anchor preserve it. -/
@[expose] def regionSec (space : Nat) : SecrecyLabel :=
  if space < 2^63 then .pub else .hid

@[expose] def alignedWord (a : BitVec 64) : Bool := a.toNat % 8 == 0

theorem alignedWord_iff (a : BitVec 64) : alignedWord a = true ↔ a.toNat % 8 = 0 := by
  exact beq_iff_eq

theorem alignedWord_mask (a : BitVec 64) :
    ((a &&& 7#64) == 0#64) = true ↔ alignedWord a = true := by
  rw [alignedWord_iff, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_and]
  change a.toNat &&& (2^3 - 1) = 0 ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  <;> rfl

@[expose] def CanWrite (w : UmemView) (sp : Nat) (a : BitVec 64) (width : ByteWidth)
    (pcSec : SecrecyLabel := .pub) (valSec : SecrecyLabel := .pub) : Prop :=
  (alignedWord a = true ∧ width.byteCount ≤ 8 ∧ (pcSec.join valSec).le (regionSec sp) = true) ∧
    (focus (wordPath sp a) w = .exclLeaf (.rwTwistPage 0) ∨
      ∃ d, focus (wordPath sp a) w = .exclLeaf (.anchoredCell d))

@[expose] def CanRead (w : UmemView) (sp : Nat) (a : BitVec 64) (width : ByteWidth)
    (resultSec : SecrecyLabel := .pub) : Prop :=
  (regionSec sp).le resultSec = true ∧
    (CanWrite w sp a width ∨
      (alignedWord a = true ∧ width.byteCount ≤ 8 ∧ ∃ d, focus (wordPath sp a) w = .roSensory d))

/-- At aligned addresses the word index determines the evaluator key. -/
theorem aligned_word_key {sp : Nat} {a b : BitVec 64}
    (ha : alignedWord a = true) (hb : alignedWord b = true)
    (alias : wordPath sp a = wordPath sp b) : a = b := by
  have same : a.toNat / 8 = b.toNat / 8 :=
    radix_injective (List.append_cancel_left alias)
  apply BitVec.eq_of_toNat_eq
  rw [alignedWord_iff] at ha hb
  omega

/-- Even a one-byte masked store replaces a whole word at an exact key.
The last aligned word ends at the address-space limit without wrapping. -/
theorem CanWrite.ownsBytes {α : Type} (ty : α) {w sp a width pc val}
    (h : CanWrite w sp a width pc val) : OwnsBytes ty w sp a 8 := by
  intro i hi
  have aligned := (alignedWord_iff a).mp h.1.1
  have e : (a + BitVec.ofNat 64 i).toNat / 8 = a.toNat / 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have bound := a.isLt
    omega
  unfold wordPath
  rw [e]
  rcases h.2 with page | ⟨d,cell⟩
  · exact ⟨_,page,.inl rfl⟩
  · exact ⟨_,cell,.inr ⟨_,rfl⟩⟩

theorem unaligned_store_rejected {a : BitVec 64} (bad : alignedWord a ≠ true)
    (w : UmemView) (sp : Nat) (width : ByteWidth) (pc val : SecrecyLabel) :
    ¬ CanWrite w sp a width pc val := fun h => bad h.1.1

theorem public_store_rejects_hidden {sp : Nat} (pub : regionSec sp = .pub)
    {w a width pc val} (h : CanWrite w sp a width pc val) : pc = .pub ∧ val = .pub := by
  have e := h.1.2.2
  rw [pub] at e
  cases pc <;> cases val <;> first | exact ⟨rfl,rfl⟩ | cases e

theorem private_load_rejected {sp : Nat} (hid : regionSec sp = .hid)
    {w a width} : ¬ CanRead w sp a width := by
  intro h
  have e := h.1
  rw [hid] at e
  cases e

/-- The first hidden region. Permission checks still distinguish the label
of the loaded word from the label of the destination. -/
@[expose] def privSpace : Nat := 2^63

theorem privSpace_hidden : regionSec privSpace = .hid := by decide

theorem private_copy_boundaries (w : UmemView) (a : BitVec 64) :
    ¬ CanRead w privSpace a .b8 .pub ∧ ¬ CanWrite w 0 a .b8 .pub .hid :=
  ⟨private_load_rejected privSpace_hidden, fun h => by
    have bad := (public_store_rejects_hidden rfl h).2
    cases bad⟩

theorem ipc_read (g : Nat) : CanRead (ipcOwn g) 0 0 .b8 := ⟨rfl,.inl ⟨by decide, .inl rfl⟩⟩
theorem ipc_write (g : Nat) : CanWrite (ipcOwn g) 0 8 .b8 := ⟨by decide, .inl rfl⟩

theorem ipc_word_permissions :
    CanRead (ipcOwn 0) 0 0 .b8 ∧ CanWrite (ipcOwn 0) 0 8 .b8 ∧
    ¬ CanWrite (ipcOwn 0) 0 9 .b1 ∧ ¬ CanWrite (ipcOwn 0) 0 8 .b8 .hid .pub :=
  ⟨ipc_read 0, ipc_write 0, unaligned_store_rejected (by decide) _ _ _ _ _,
    fun h => by have e := (public_store_rejects_hidden rfl h).1; cases e⟩

/-- Populated physical entry, with distinct sender, receiver and frame words. -/
@[expose] def ipcInitial : MachineState :=
  { pc := 0, regs := fun i => if i == 1 then 1 else 0
    mem := fun _ a => a + 42
    transcript := [], squeezeCursor := 0, meter := 2, phaseOffset := 7 }

theorem ipc_initial_live :
    concreteUmemHeapModel.realizes ipcInitial (ipcTotal 0) ∧
    concreteUmemHeapModel.intact ipcFrame ipcInitial ipcInitial ∧
    Models ipcInitial (slotPath 0) (.exclLeaf (.inFlightLease 0 0)) ∧
    viewOp (ipcOwn 0) ipcFrame = some (ipcTotal 0) ∧
    ipcInitial.mem 0 0 ≠ ipcInitial.mem 0 8 ∧ ipcInitial.mem 0 16 = 58 :=
  ⟨ipc_realized _ _ rfl rfl, concrete_intact_refl _ _, .dma _ _ rfl (.inl rfl),
    ipc_split _, by decide, rfl⟩

theorem located_ipc : Located ipcInitial [] (ipcTotal 0) := ipc_initial_live.1

theorem ipc_receiver_bytes :
    OwnsBytes (Ty.word (Sig := stdAlgSig) 64) (ipcOwn 0) 0 8 8 ∧
    OwnsBytes (Ty.word (Sig := stdAlgSig) 8) (ipcOwn 0) 0 11 1 := by
  constructor
  · exact (ipc_write 0).ownsBytes _
  · intro i hi
    have h : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    exact ⟨.rwTwistPage 0,rfl,.inl rfl⟩

theorem ipc_alias_rejected : viewOp (ipcOwn 0) (ipcOwn 0) = none :=
  overlapping_typed_pointers_refuted (i := 3) (j := 0)
    ipc_receiver_bytes.1 ipc_receiver_bytes.2 (by decide) (by decide) rfl

/-! ## Word paths are a prefix code

A radix field ends at its first digit below eight, so two fields that start a
common list are the same field. Aligned word paths therefore name one
`(space, address)` pair, and the byte image of a word names one word. -/

inductive RadixCode : NibPath → Prop where
  | last (d : Nib) (h : d.val < 8) : RadixCode [d]
  | more (d : Nib) (h : 8 ≤ d.val) {rest : NibPath} (r : RadixCode rest) : RadixCode (d :: rest)

private theorem radixDigits_go_code (fuel m : Nat) : RadixCode (radixDigits.go fuel m) := by
  induction fuel generalizing m with
  | zero => exact .last _ (Nat.mod_lt _ (by decide))
  | succ fuel ih =>
    rw [radixDigits.go]
    split
    · next small => exact .last _ small
    · exact .more _ (Nat.le_add_right 8 _) (ih _)

theorem radix_code (n : Nat) : RadixCode (radix n) := by
  rw [radix]
  split
  · next small => exact .last _ small
  · exact radixDigits_go_code n n

theorem RadixCode.append_cancel {l₁ l₂ x y : NibPath} (h₁ : RadixCode l₁) (h₂ : RadixCode l₂)
    (e : l₁ ++ x = l₂ ++ y) : l₁ = l₂ ∧ x = y := by
  induction h₁ generalizing l₂ with
  | last d hd =>
    cases h₂ with
    | last d' hd' =>
      obtain ⟨rfl, rest⟩ := List.cons.inj e
      exact ⟨rfl, rest⟩
    | more d' hd' r =>
      obtain ⟨rfl, _⟩ := List.cons.inj e
      exact absurd hd (Nat.not_lt.mpr hd')
  | more d hd r ih =>
    cases h₂ with
    | last d' hd' =>
      obtain ⟨rfl, _⟩ := List.cons.inj e
      exact absurd hd' (Nat.not_lt.mpr hd)
    | more d' hd' r' =>
      obtain ⟨rfl, rest⟩ := List.cons.inj e
      obtain ⟨rfl, rfl⟩ := ih r' rest
      exact ⟨rfl, rfl⟩

/-- An aligned word path determines its address space and its address. -/
theorem wordPath_injective {sp sp' : Nat} {a a' : BitVec 64}
    (ha : alignedWord a = true) (ha' : alignedWord a' = true)
    (h : wordPath sp a = wordPath sp' a') : sp = sp' ∧ a = a' := by
  have fields := (List.cons.inj h).2
  obtain ⟨same, _⟩ := RadixCode.append_cancel (radix_code sp) (radix_code sp') fields
  have hs := radix_injective same
  subst hs
  exact ⟨rfl, aligned_word_key ha ha' h⟩

theorem bytesLE_injective {a b : BitVec 64} (h : bytesLE a = bytesLE b) : a = b := by
  have digit : ∀ k (hk : k < 8), (a.toNat / 256 ^ k) % 256 = (b.toNat / 256 ^ k) % 256 := by
    intro k hk
    have arr := congrArg ByteArray.data h
    have at_k := congrArg (fun xs : Array UInt8 => xs[k]?) arr
    simp only [bytesLE, Array.getElem?_ofFn, hk, ↓reduceDIte, Option.some.injEq] at at_k
    have nat := congrArg UInt8.toNat at_k
    simpa only [UInt8.toNat_ofNat'] using nat
  have h0 := digit 0 (by decide)
  have h1 := digit 1 (by decide)
  have h2 := digit 2 (by decide)
  have h3 := digit 3 (by decide)
  have h4 := digit 4 (by decide)
  have h5 := digit 5 (by decide)
  have h6 := digit 6 (by decide)
  have h7 := digit 7 (by decide)
  simp only [Nat.reducePow, Nat.div_one] at h0 h1 h2 h3 h4 h5 h6 h7
  apply BitVec.eq_of_toNat_eq
  have la := a.isLt
  have lb := b.isLt
  omega

/-- The machine word under an owned exact cell is the word the cell names. -/
theorem Models.anchored_value {s : MachineState} {sp : Nat} {a : BitVec 64} {d : ByteArray}
    (h : Models s (wordPath sp a) (.exclLeaf (.anchoredCell d)))
    (aligned : alignedWord a = true) : d = bytesLE (s.mem sp a) := by
  generalize ep : wordPath sp a = p at h
  cases h with
  | exactWord sp' a' al' =>
    obtain ⟨rfl, rfl⟩ := wordPath_injective aligned ((alignedWord_iff _).mpr al') ep
    rfl

/-- Joining two views that the same machine realizes gives a view it realizes. -/
theorem realizes_join {s : MachineState} {x y z : UmemView}
    (hx : concreteUmemHeapModel.realizes s x) (hy : concreteUmemHeapModel.realizes s y)
    (h : viewOp x y = some z) : concreteUmemHeapModel.realizes s z := by
  intro p
  have k := focus_op p h
  have a := hx p
  have b := hy p
  generalize focus p z = fz at k ⊢
  generalize focus p y = fy at k b
  generalize focus p x = fx at k a
  cases fx with
  | hole =>
    rw [viewOp_hole_left] at k
    cases k
    exact b
  | roSensory d =>
    cases fy with
    | hole => cases k; exact a
    | roSensory e =>
      simp only [viewOp] at k
      split at k
      · cases k; exact a
      · cases k
    | exclLeaf | capNode => cases k
  | exclLeaf e =>
    cases fy with
    | hole => cases k; exact a
    | roSensory | exclLeaf | capNode => cases k
  | capNode gb gl bk sl =>
    cases fy with
    | hole =>
      rw [viewOp_hole_right] at k
      cases k
      exact a
    | roSensory | exclLeaf => cases k
    | capNode gb' gl' bk' sl' =>
      obtain ⟨_, _, _, _, _, rfl⟩ := (viewOp_capNode_eq_some_iff _ _ _ _ _ _ _ _ _).mp k
      exact .branch _ _ _ _ _

/-- Shared radix prefix for the two mutable words of a private transfer. -/
@[expose] def privateWords : NibPath → UmemView
  | [] => node fun j => if j = 0 ∨ j = 1 then .exclLeaf (.rwTwistPage 0) else .hole
  | i :: p => node fun j => if j = i then privateWords p else .hole

@[expose] def privateOwn := privateWords (1 :: radix privSpace)

theorem privateWords_focus (p : NibPath) (j : Nib) (h : j = 0 ∨ j = 1) :
    focus (p ++ [j]) (privateWords p) = .exclLeaf (.rwTwistPage 0) := by
  induction p with
  | nil =>
    change focus [] (if j = 0 ∨ j = 1 then UmemView.exclLeaf (.rwTwistPage 0) else .hole) = _
    rw [ite_eq_left h]
    rfl
  | cons i p ih =>
    change focus (p ++ [j]) (if i = i then privateWords p else .hole) = _
    rw [ite_eq_left rfl, ih]

theorem private_realized (s : MachineState) : concreteUmemHeapModel.realizes s privateOwn := by
  suffices h : ∀ a p : NibPath, a ++ p = 1 :: radix privSpace → Located s a (privateWords p) from
    h [] _ rfl
  intro a p
  induction p generalizing a with
  | nil =>
    rw [List.append_nil]
    rintro rfl
    apply located_node
    intro j
    split
    · next h =>
      rcases h with rfl | rfl
      · exact located_leaf (.mutableWord privSpace 0 rfl)
      · exact located_leaf (.mutableWord privSpace 8 rfl)
    · exact located_empty
  | cons i p ih =>
    intro path
    apply located_node
    intro j
    split
    · subst j
      apply ih
      rw [List.append_assoc]
      exact path
    · exact located_empty

theorem private_permissions :
    CanRead privateOwn privSpace 0 .b8 .hid ∧ CanWrite privateOwn privSpace 8 .b8 .hid .hid :=
  ⟨⟨rfl,.inl ⟨by decide,.inl (privateWords_focus (1 :: radix privSpace) 0 (.inl rfl))⟩⟩,
    ⟨by decide,.inl (privateWords_focus (1 :: radix privSpace) 1 (.inr rfl))⟩⟩

end Aurora.Core.Spatial
