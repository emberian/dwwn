module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.EvmStackSched
public import Aurora.Target.EvmStackGuards

/-!
# Simulation for the stack scheduler

A delayed wire must always execute on any stack containing the modulus at the
advertised depth. Its value is required to equal the source value when the
calldata guards pass. On malformed input the guard flag is already false, but
execution still has to reach an explicit REVERT without a machine fault.
-/

set_option autoImplicit false
public section

namespace Aurora.Target.JauneEvm.StackSched
open Aurora.Core.Syntax
open Aurora.Mounts.JauneEvmMount (CancunOp EvmWord EvmMem readWordBE readWordBE_writeWordBE_eq memorySizeAfterAccess ceilDiv_32_mul readWordBE_writeWordBE_disjoint evmEq evmIsZero evmAddmod evmMulmod boolToWord)
open StackMount

abbrev Modulus := { n : Nat // 0 < n ∧ n < evmWordMod }
abbrev P (q : Modulus) : EvmWord := BitVec.ofNat 256 q.val
variable {q : Modulus}

private theorem P_nat : (P q).toNat = q.val := Nat.mod_eq_of_lt q.property.2


theorem mem_append {data : List UInt8} {s t : List EvmWord × EvmMem} {ops : List CancunOp}
    (h : memRun data s ops = some t) (more : List CancunOp) :
    memRun data s (ops ++ more) = memRun data t more := by
  unfold memRun at *
  rw [List.foldlM_append, h]
  rfl


/-- A later scheduler state keeps all populated scratch words as well as
the host's reserved prefix and everything past the allocation bound. -/
structure Extends (bound used : Nat) (m t : EvmMem) : Prop where
  le : m.activeSize ≤ t.activeSize
  keep : ∀ i, i+32 ≤ address used → readWordBE t.bytes i = readWordBE m.bytes i
  outside : ∀ i, i < 128 ∨ address bound ≤ i → t.bytes i = m.bytes i

variable {bound used : Nat}

theorem refl_ext (m : EvmMem) : Extends bound used m m :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Extends.trans {m t u : EvmMem} {j : Nat}
    (h : Extends bound used m t) (k : Extends bound j t u) (hj : used ≤ j) :
    Extends bound used m u :=
  ⟨Nat.le_trans h.le k.le, fun i hi =>
    (k.keep i (by unfold address at *; omega)).trans (h.keep i hi),
    fun i hi => (k.outside i hi).trans (h.outside i hi)⟩

theorem aligned_scratch (n : Nat) : ∃ k, scratchSize n = 32*k := by
  cases n with
  | zero => exact ⟨0, rfl⟩
  | succ n =>
    refine ⟨5+n, ?_⟩
    simp only [scratchSize, address, Nat.succ_ne_zero, ↓reduceIte]
    omega

private theorem run_modulus {data : List UInt8} {stk : List EvmWord} {d : Nat} {m : EvmMem}
    (h : stk[d]? = some (P q)) : memRun data (stk,m) [modulusAt d q.val] = some ((P q) :: stk,m) := by
  apply memRun_pure
  unfold modulusAt
  split
  · simp only [stackRun, List.foldlM, stackStep, Nat.add_sub_cancel, h]
    rfl
  · rfl

@[expose] def WireOK (q : Modulus) (data : List UInt8) (good : Bool) (m : EvmMem) (w : Wire) (n : Nat) : Prop :=
  (∀ (d : Nat) (s : List EvmWord), s[d]? = some (P q) →
    ∃ v : EvmWord, memRun data (s,m) (w.emit d) = some (v :: s,m) ∧
      (good = true → v.toNat = n)) ∧
  ∀ test, w.test = some test → ∀ ok : Bool,
    memRun data ([boolToWord (good && ok), (P q)],m) (test ()) =
      some ([boolToWord (good && (ok && decide (n = 0))), (P q)],m)

variable {data : List UInt8} {good : Bool} {a b : Nat} {x y : Wire} {m : EvmMem}

theorem literal_ok (n : Nat) : WireOK q data good m (literal n q.val) (n % q.val) := by
  refine ⟨?_, fun _ h => by cases h⟩
  intro d s _
  exact ⟨BitVec.ofNat 256 (n % q.val), rfl,
    fun _ => Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ q.property.1) q.property.2)⟩

private theorem binary_ok {op : CancunOp} (f : EvmWord → EvmWord → EvmWord)
    (g : Nat → Nat → Nat)
    (hop : ∀ u v s, memStep data (u :: v :: (P q) :: s,m) op = some (f u v :: s,m))
    (hval : ∀ u v, (f u v).toNat = g u.toNat v.toNat)
    (hx : WireOK q data good m x a) (hy : WireOK q data good m y b) :
    WireOK q data good m (binary op x y q.val) (g a b) := by
  refine ⟨?_, fun _ h => by cases h⟩
  intro d s hp
  simp only [binary, List.append_assoc]
  have exec (u v : EvmWord) :
      memRun data (u :: v :: (P q) :: s,m) [op] = some (f u v :: s,m) := by
    change (memStep data (u :: v :: (P q) :: s,m) op >>= fun st => some st) = _
    rw [hop]
    rfl
  split
  · obtain ⟨v,hv,ev⟩ := hy.1 d s hp
    obtain ⟨u,hu,eu⟩ := hx.1 (d+2) (v :: (P q) :: s) hp
    have hp' : (v :: s)[d+1]? = some (P q) := hp
    have sw : memRun data ((P q) :: v :: s,m) [.swap 1] = some (v :: (P q) :: s,m) := rfl
    refine ⟨f u v, ?_, fun ok => by rw [hval, eu ok, ev ok]⟩
    rw [mem_append hv, mem_append (run_modulus hp'), mem_append sw, mem_append hu]
    exact exec u v
  · split
    · obtain ⟨u,hu,eu⟩ := hx.1 d s hp
      obtain ⟨v,hv,ev⟩ := hy.1 (d+1) (u :: s) hp
      have hp' : (v :: u :: s)[d+2]? = some (P q) := hp
      refine ⟨f u v, ?_, fun ok => by rw [hval, eu ok, ev ok]⟩
      rw [mem_append hu, mem_append hv, mem_append (run_modulus hp')]
      exact exec u v
    · obtain ⟨v,hv,ev⟩ := hy.1 (d+1) ((P q) :: s) hp
      obtain ⟨u,hu,eu⟩ := hx.1 (d+2) (v :: (P q) :: s) hp
      refine ⟨f u v, ?_, fun ok => by rw [hval, eu ok, ev ok]⟩
      rw [mem_append (run_modulus hp), mem_append hv, mem_append hu]
      exact exec u v

private theorem twin_ok {op : CancunOp} (f : EvmWord → EvmWord → EvmWord)
    (g : Nat → Nat → Nat)
    (hop : ∀ u s, memStep data (u :: u :: (P q) :: s,m) op = some (f u u :: s,m))
    (hval : ∀ u v, (f u v).toNat = g u.toNat v.toNat)
    (hx : WireOK q data good m x a) :
    WireOK q data good m (twin op x q.val) (g a a) := by
  refine ⟨?_, fun _ h => by cases h⟩
  intro d s hp
  obtain ⟨u,hu,eu⟩ := hx.1 0 ((P q) :: s) rfl
  refine ⟨f u u, ?_, fun ok => by rw [hval, eu ok]⟩
  simp only [twin, List.append_assoc]
  rw [mem_append (run_modulus hp), mem_append hu]
  change (memStep data (u :: u :: (P q) :: s,m) op >>= fun st => some st) = _
  rw [hop]
  rfl

private theorem addmod_nat (u v : EvmWord) :
    (evmAddmod u v (P q)).toNat = (u.toNat + v.toNat) % q.val := by
  have hz : ((P q) == 0#256) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact Nat.ne_of_gt q.property.1 ((P_nat (q := q)).symm.trans (congrArg BitVec.toNat (eq_of_beq h)))
  simp only [evmAddmod, hz, Bool.false_eq_true, ↓reduceIte, P_nat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ q.property.1) q.property.2)

private theorem mulmod_nat (u v : EvmWord) :
    (evmMulmod u v (P q)).toNat = (u.toNat * v.toNat) % q.val := by
  have hz : ((P q) == 0#256) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact Nat.ne_of_gt q.property.1 ((P_nat (q := q)).symm.trans (congrArg BitVec.toNat (eq_of_beq h)))
  simp only [evmMulmod, hz, Bool.false_eq_true, ↓reduceIte, P_nat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ q.property.1) q.property.2)

private theorem add_ok (hx : WireOK q data good m x a) (hy : WireOK q data good m y b) :
    WireOK q data good m (binary .addmod x y q.val) ((a+b) % q.val) :=
  binary_ok (fun u v => evmAddmod u v (P q)) (fun i j => (i+j) % q.val)
    (fun _ _ _ => rfl) addmod_nat hx hy

private theorem mul_ok (hx : WireOK q data good m x a) (hy : WireOK q data good m y b) :
    WireOK q data good m (binary .mulmod x y q.val) ((a*b) % q.val) :=
  binary_ok (fun u v => evmMulmod u v (P q)) (fun i j => (i*j) % q.val)
    (fun _ _ _ => rfl) mulmod_nat hx hy

private theorem complement_ok (hy : WireOK q data good m y b) (hb : b < q.val) :
    WireOK q data good m (complement y q.val) (q.val - b) := by
  refine ⟨?_, fun _ h => by cases h⟩
  intro d s hp
  obtain ⟨v,hv,ev⟩ := hy.1 d s hp
  refine ⟨(P q) - v, ?_, ?_⟩
  · have hp' : (v :: s)[d+1]? = some (P q) := hp
    simp only [complement, List.append_assoc]
    rw [mem_append hv, mem_append (run_modulus hp')]
    rfl
  · intro ok
    have hle : v ≤ (P q) := by
      rw [BitVec.le_def, P_nat, ev ok]
      exact Nat.le_of_lt hb
    rw [BitVec.toNat_sub_of_le hle, P_nat, ev ok]

private theorem eq_iff_difference_zero (ha : a < q.val) (hb : b < q.val) :
    a = b ↔ (a + (q.val - b)) % q.val = 0 := by
  constructor
  · intro h
    rw [h, Nat.add_sub_of_le (Nat.le_of_lt hb), Nat.mod_self]
  · intro h
    calc
      a = (a + (q.val - b) + b) % q.val := by
        rw [Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hb), Nat.add_mod_right,
          Nat.mod_eq_of_lt ha]
      _ = b := by
        rw [Nat.add_mod, h, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hb]

private theorem difference_ok (hx : WireOK q data good m x a) (hy : WireOK q data good m y b)
    (ha : a < q.val) (hb : b < q.val) :
    WireOK q data good m (difference x y q.val) ((a + (q.val - b)) % q.val) := by
  refine ⟨(add_ok hx (complement_ok hy hb)).1, ?_⟩
  intro test ht ok
  simp only [difference, Option.some.injEq] at ht
  subst test
  obtain ⟨u,hu,eu⟩ := hx.1 1 [boolToWord (good && ok), (P q)] rfl
  obtain ⟨v,hv,ev⟩ := hy.1 2 [u, boolToWord (good && ok), (P q)] rfl
  rw [List.append_assoc, mem_append hu, mem_append hv]
  change some ([boolToWord (v == u) &&& boolToWord (good && ok), (P q)],m) = _
  cases good with
  | false =>
    simp only [Bool.false_and]
    cases v == u <;> rfl
  | true =>
    have he : (v == u) = decide ((a + (q.val - b)) % q.val = 0) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, decide_eq_true_eq, ← eq_iff_difference_zero ha hb,
        BitVec.toNat_eq, ev rfl, eu rfl]
      exact eq_comm
    rw [he]
    cases ok <;> cases decide ((a + (q.val - b)) % q.val = 0) <;> rfl

structure TapeOK (q : Modulus) (data : List UInt8) (good : Bool)
    (bound used : Nat) (m : EvmMem) (ws : Array Wire) (ns : List Nat) : Prop where
  len : ws.size = ns.length
  get : ∀ i t, Extends bound used m t → (∃ k, t.activeSize = 32*k) →
    WireOK q data good t (wireAt ws i) (p251TapeGet ns i q.val)

theorem empty_ok : TapeOK q data good bound used m #[] [] := by
  refine ⟨rfl, fun i _ _ _ => ?_⟩
  simp only [wireAt, p251TapeGet, List.getElem?_nil, Array.getElem?_empty, Option.getD_none]
  simpa only [literal, Nat.zero_mod, Option.getD_none] using (literal_ok (q := q) (data := data) (good := good) (m := _) 0)

theorem input_ok (arity : Nat) (ha : 32 * arity < evmWordMod) :
    TapeOK q data (canonical arity data q.val) bound used m ((List.range arity).map input).toArray
      (calldataInputs arity data) := by
  refine ⟨by simp only [calldataInputs, List.size_toArray, List.length_map], fun i t _ _ => ?_⟩
  simp only [calldataInputs, wireAt, List.getElem?_toArray, p251TapeGet, List.getElem?_map]
  rcases Nat.lt_or_ge i arity with hi|hi
  · rw [List.getElem?_range hi]
    refine ⟨?_, fun _ h => by cases h⟩
    intro d s _
    refine ⟨Aurora.Mounts.JauneEvmMount.readWordBE (fun j => data.getD j 0) (32 * i), ?_, ?_⟩
    · have hpos : (BitVec.ofNat 256 (32 * i)).toNat = 32 * i :=
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hi (by decide)) ha)
      change some (Aurora.Mounts.JauneEvmMount.readWordBE (fun j => data.getD j 0)
        (BitVec.ofNat 256 (32 * i)).toNat :: s,t) = _
      rw [hpos]
    · intro hc
      unfold canonical calldataInputs at hc
      rw [Bool.and_eq_true, List.all_eq_true] at hc
      have hm : readInput data i ∈ (List.range arity).map (readInput data) :=
        List.mem_map_of_mem (List.mem_range.mpr hi)
      have hlt : readInput data i < q.val :=
        of_decide_eq_true (hc.2 (readInput data i) hm)
      exact (Nat.mod_eq_of_lt hlt).symm
  · rw [List.getElem?_eq_none (by rw [List.length_range]; exact hi)]
    simpa only [literal, Nat.zero_mod, Option.map_none, Option.getD_none] using (literal_ok (q := q) (data := data) (good := canonical arity data q.val) (m := _) 0)


theorem TapeOK.append {ws : Array Wire} {ns : List Nat}
    (h : TapeOK q data good bound used m ws ns) {u : EvmMem} {j : Nat} (hu : Extends bound used m u) (hj : used ≤ j)
    (hx : ∀ t, Extends bound j u t → (∃ k, t.activeSize = 32*k) → WireOK q data good t x a)
    (ha : a < q.val) :
    TapeOK q data good bound j u (ws.push x) (ns ++ [a]) := by
  refine ⟨by rw [Array.size_push, List.length_append, h.len]; rfl, fun i t ht align => ?_⟩
  have ha' := h.get i t (hu.trans ht hj) align
  simp only [wireAt, Array.getElem?_push, p251TapeGet, h.len] at ha' ⊢
  rcases Nat.lt_or_ge i ns.length with hi|hi
  · rw [List.getElem?_append_left hi]
    rw [ite_eq_right (Nat.ne_of_lt hi)]
    exact ha'
  · rw [List.getElem?_append_right hi]
    by_cases heq : i = ns.length
    · subst i
      simp only [↓reduceIte, Nat.sub_self, List.getElem?_cons_zero,
        Nat.mod_eq_of_lt ha]
      exact hx t ht align
    · have hw : (ws.push x)[i]? = none := Array.getElem?_eq_none (by rw [Array.size_push,h.len]; omega)
      have hn : ([a] : List Nat)[i - ns.length]? = none := List.getElem?_eq_none (by simp; omega)
      simp only [hn]
      rw [← h.len, ← Array.getElem?_push, hw]
      simpa only [literal, Nat.zero_mod, Option.getD_none] using (literal_ok (q := q) (data := data) (good := good) (m := _) 0)
private theorem aligned_grow {b s : Nat} (hb : ∃ k, b = 32*k) (hs : ∃ k, s = 32*k) :
    ∃ k, max b s = 32*k := by
  rcases Nat.le_total b s with h|h
  · rw [Nat.max_eq_right h]
    exact hs
  · rw [Nat.max_eq_left h]
    exact hb

private theorem load_at (m : EvmMem) (off : Nat)
    (h : off+32 ≤ m.activeSize) (ha : ∃ k, m.activeSize = 32*k) :
    m.loadWord off = (readWordBE m.bytes off, m) := by
  have hx := Aurora.Mounts.JauneEvmMount.ceilDiv_le_of_le (d := 32) h
  rw [EvmMem.loadWord, memorySizeAfterAccess, ite_eq_right (by decide),
    show Nat.max _ _ = _ from Nat.max_eq_left hx]
  obtain ⟨k,hk⟩ := ha
  rw [hk, ceilDiv_32_mul, ← hk]

private theorem spill_correct (slot : Nat) (v : EvmWord) (hn : slot < bound)
    {b : Nat} (hb : ∃ k, b = 32*k) (hm : m.activeSize = max b (scratchSize slot)) :
    let u := m.storeWord (address slot) v
    Extends bound slot m u ∧ u.activeSize = max b (scratchSize (slot+1)) ∧
    ∀ t, Extends bound (slot+1) u t → (∃ k, t.activeSize = 32*k) →
      t.loadWord (address slot) = (v,t) := by
  intro u
  have le : scratchSize slot ≤ address slot + 32 := by
    unfold scratchSize
    split <;> omega
  have a : address slot + 32 = 32*(5+slot) := by unfold address; omega
  have a' : address slot + 32 = scratchSize (slot+1) := by
    rw [scratchSize, ite_eq_right (Nat.succ_ne_zero slot)]
    unfold address
    omega
  have c : u.activeSize = max b (address slot + 32) := by
    change memorySizeAfterAccess m.activeSize (address slot) 32 = _
    obtain ⟨k, h⟩ := aligned_grow hb (aligned_scratch slot)
    rw [memorySizeAfterAccess, ite_eq_right (by decide), hm, h, ceilDiv_32_mul, a, ceilDiv_32_mul]
    rw [show Nat.max k (5+slot) = max k (5+slot) by rfl, ← Nat.mul_max_mul_left,
      ← h, ← a, Nat.max_assoc, Nat.max_eq_right le]
  refine ⟨⟨?_, ?_, ?_⟩, c.trans (congrArg (max b) a'), ?_⟩
  · rw [hm,c]; omega
  · intro i hi
    exact readWordBE_writeWordBE_disjoint m.bytes (address slot) i v (.inl hi)
  · intro i hi
    change Aurora.Mounts.JauneEvmMount.writeWordBE _ _ _ i = _
    rw [Aurora.Mounts.JauneEvmMount.writeWordBE, ite_eq_right (by unfold address at *; omega)]
  · intro t ht ha
    have h : address slot + 32 ≤ t.activeSize :=
      Nat.le_trans (by rw [c]; omega : address slot + 32 ≤ u.activeSize) ht.le
    rw [load_at t _ h ha, ht.keep _ (by unfold address; omega)]
    exact congrArg (fun x => (x,t)) (readWordBE_writeWordBE_eq _ _ _)
private theorem reload_ok (slot : Nat) (hslot : address slot < evmWordMod)
    (v : EvmWord) (h : m.loadWord (address slot) = (v, m))
    (hv : good = true → v.toNat = a) : WireOK q data good m (reload slot) a := by
  refine ⟨?_, fun _ h => by cases h⟩
  intro d s _
  refine ⟨v, ?_, hv⟩
  have he : (BitVec.ofNat 256 (address slot)).toNat = address slot := Nat.mod_eq_of_lt hslot
  change some (((m.loadWord (BitVec.ofNat 256 (address slot)).toNat).1 :: s),
    (m.loadWord (BitVec.ofNat 256 (address slot)).toNat).2) = _
  rw [he,h]


variable {start : EvmMem}

@[expose] def Inv (q : Modulus) (data : List UInt8) (good : Bool) (start : EvmMem) (bound : Nat)
    (s : Stage) (t : List Nat × Bool) : Prop :=
  ∃ m : EvmMem,
    memRun data ([boolToWord good,(P q)],start) s.ops =
      some ([boolToWord (good && t.2), (P q)],m) ∧
    m.activeSize = max start.activeSize (scratchSize s.slots) ∧
    Extends bound 0 start m ∧ TapeOK q data good bound s.slots m s.wires t.1

theorem bind_ok {s : Stage} {t : List Nat × Bool} (uses : Array Nat)
    (h : Inv q data good start bound s t)
    (hs : address bound < evmWordMod) (hn : (bindWire uses s x).slots ≤ bound)
    (hb : ∃ k, start.activeSize = 32*k)
    (hx : ∀ m, Extends bound 0 start m → TapeOK q data good bound s.slots m s.wires t.1 →
      (∃ k, m.activeSize = 32*k) → WireOK q data good m x a) (ha : a < q.val) :
    Inv q data good start bound (bindWire uses s x) (t.1 ++ [a],t.2) := by
  obtain ⟨m,hr,hm,hext,ht⟩ := h
  unfold bindWire at hn ⊢
  split <;> rename_i hchoice
  · rw [ite_eq_left hchoice] at hn
    change s.slots + 1 ≤ bound at hn
    have hlo : address s.slots < evmWordMod := by unfold address at *; omega
    have hok := hx m hext ht (hm.symm ▸ aligned_grow hb (aligned_scratch s.slots))
    obtain ⟨v,hv,ev⟩ := hok.1 1 [boolToWord (good && t.2),(P q)] rfl
    obtain ⟨hu,hsize,hread⟩ := spill_correct s.slots v hn hb hm
    refine ⟨_,?_,hsize,hext.trans hu (Nat.zero_le _),
      ht.append hu (Nat.le_succ _) (fun u h a => reload_ok _ hlo v (hread u h a) ev) ha⟩
    simp only [Stage.ops, Array.toList_append, spill] at hr ⊢
    rw [mem_append hr, mem_append hv]
    have he : (BitVec.ofNat 256 (address s.slots)).toNat = address s.slots :=
      Nat.mod_eq_of_lt hlo
    change some (_,m.storeWord (BitVec.ofNat 256 (address s.slots)).toNat v) = _
    rw [he]
  · refine ⟨m,hr,hm,hext,ht.append (refl_ext m) (Nat.le_refl _) ?_ ha⟩
    intro u hu align
    exact hx u (hext.trans hu (Nat.zero_le _))
      ⟨ht.len, fun i _ h => ht.get i _ (hu.trans h (Nat.le_refl _))⟩ align
private theorem zero_merge (v : EvmWord) (ok : Bool) (hv : good = true → v.toNat = a) :
    (evmIsZero v &&& boolToWord (good && ok)) =
    boolToWord (good && (ok && decide (a = 0))) := by
  have eq : (v == 0#256) = decide (v.toNat = 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => h ▸ rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  rw [evmIsZero, eq]
  cases good with
  | false => simp only [Bool.false_and]; cases decide (v.toNat = 0) <;> rfl
  | true =>
    rw [hv rfl]
    cases ok <;> cases decide (a = 0) <;> rfl

theorem check_ok {s : Stage} {t : List Nat × Bool} (h : Inv q data good start bound s t) (hb : ∃ k, start.activeSize = 32*k) (i : Nat) :
    Inv q data good start bound { s with out := s.out ++ (residual (wireAt s.wires i)).toArray }
      (t.1, t.2 && decide (p251TapeGet t.1 i q.val = 0)) := by
  obtain ⟨m,hr,hm,hext,ht⟩ := h
  have hx := ht.get i m (refl_ext m) (hm.symm ▸ aligned_grow hb (aligned_scratch s.slots))
  refine ⟨m,?_,hm,hext,ht⟩
  simp only [Stage.ops, Array.toList_append] at hr ⊢
  rw [mem_append hr, residual]
  cases ht : (wireAt s.wires i).test with
  | some test => exact hx.2 test ht t.2
  | none =>
    obtain ⟨v, hv, ev⟩ := hx.1 1 [boolToWord (good && t.2), (P q)] rfl
    rw [mem_append hv, ← zero_merge v t.2 ev]
    rfl

theorem TapeOK.atHere {ws : Array Wire} {ns : List Nat}
    (h : TapeOK q data good bound used m ws ns) (align : ∃ k, m.activeSize = 32*k) (i : Nat) :
    WireOK q data good m (wireAt ws i) (p251TapeGet ns i q.val) :=
  h.get i m (refl_ext m) align

private theorem step_ok {ins : Array Wire} {vals : List Nat}
    (hIn : ∀ i m, Extends bound 0 start m → (∃ k, m.activeSize = 32*k) →
      WireOK q data good m (wireAt ins i) (p251TapeGet vals i q.val)) (s : Stage) (t : List Nat × Bool)
    (uses : Array Nat) (h : Inv q data good start bound s t)
    (hs : address bound < evmWordMod)
    (hb : ∃ k, start.activeSize = 32*k) (op : VOp Nat)
    (hn : (scheduleStep ins uses s op q.val).slots ≤ bound) :
    Inv q data good start bound (scheduleStep ins uses s op q.val) (evalVOpModP251 vals t op q.val) := by
  cases op with
  | loadConst n =>
    exact bind_ok uses h hs hn hb (fun _ _ _ _ => literal_ok n) (Nat.mod_lt _ q.property.1)
  | loadInput i =>
    exact bind_ok uses h hs hn hb (fun m h _ a => hIn i m h a) (p251TapeGet_lt_p251 _ _ q.val q.property.1)
  | addWires i j =>
    simp only [scheduleStep, evalVOpModP251] at hn ⊢
    split <;> rename_i he <;> simp only [he, ↓reduceIte] at hn
    · subst j
      refine bind_ok uses h hs hn hb ?_ (Nat.mod_lt _ q.property.1)
      intro m _ ht a
      exact twin_ok (op := .addmod) (fun u v => evmAddmod u v (P q))
        (fun k l => (k+l) % q.val) (fun _ _ => rfl) addmod_nat (ht.atHere a i)
    · exact bind_ok uses h hs hn hb (fun _ _ ht a => add_ok (ht.atHere a i) (ht.atHere a j))
        (Nat.mod_lt _ q.property.1)
  | subWires i j =>
    simp only [scheduleStep, evalVOpModP251] at hn ⊢
    split <;> rename_i he <;> simp only [he, ↓reduceIte] at hn
    · subst j
      rw [Nat.add_sub_of_le (Nat.le_of_lt (p251TapeGet_lt_p251 _ _ q.val q.property.1)), Nat.mod_self]
      exact bind_ok uses h hs hn hb (fun _ _ _ _ => literal_ok 0) q.property.1
    · exact bind_ok uses h hs hn hb (fun _ _ ht a => difference_ok (ht.atHere a i) (ht.atHere a j)
        (p251TapeGet_lt_p251 _ _ q.val q.property.1) (p251TapeGet_lt_p251 _ _ q.val q.property.1)) (Nat.mod_lt _ q.property.1)
  | mulWires i j =>
    simp only [scheduleStep, evalVOpModP251] at hn ⊢
    split <;> rename_i he <;> simp only [he, ↓reduceIte] at hn
    · subst j
      refine bind_ok uses h hs hn hb ?_ (Nat.mod_lt _ q.property.1)
      intro m _ ht a
      exact twin_ok (op := .mulmod) (fun u v => evmMulmod u v (P q))
        (fun k l => (k*l) % q.val) (fun _ _ => rfl) mulmod_nat (ht.atHere a i)
    · exact bind_ok uses h hs hn hb (fun _ _ ht a => mul_ok (ht.atHere a i) (ht.atHere a j))
        (Nat.mod_lt _ q.property.1)
  | negWire i =>
    refine bind_ok uses h hs hn hb ?_ (Nat.mod_lt _ q.property.1)
    intro m _ ht a
    have hn := add_ok (literal_ok 0) (complement_ok (ht.atHere a i) (p251TapeGet_lt_p251 _ _ q.val q.property.1))
    rw [Nat.zero_mod, Nat.zero_add] at hn
    exact hn
  | scaleWire k i =>
    exact bind_ok uses h hs hn hb (fun _ _ ht a => mul_ok (literal_ok k) (ht.atHere a i))
      (Nat.mod_lt _ q.property.1)
  | assertZero i => exact check_ok h hb i

theorem step_slots (s : Stage) (ins : Array Wire) (uses : Array Nat) (op : VOp Nat) :
    (scheduleStep ins uses s op q.val).slots ≤ s.slots + 1 := by
  have bound (w : Wire) : (bindWire uses s w).slots ≤ s.slots + 1 := by
    unfold bindWire
    split <;> first | exact Nat.le_refl _ | exact Nat.le_succ _
  cases op <;> first | exact bound _ | exact Nat.le_succ _

private theorem stage_mono (s : Stage) (ins : Array Wire) (uses : Array Nat) (op : VOp Nat) :
    s.slots ≤ (scheduleStep ins uses s op q.val).slots := by
  have h (w : Wire) : s.slots ≤ (bindWire uses s w).slots := by
    unfold bindWire
    split <;> first | exact Nat.le_refl _ | exact Nat.le_succ _
  cases op <;> first | exact h _ | exact Nat.le_refl _

private theorem fold_mono (s : Stage) (ins : Array Wire) (uses : Array Nat)
    (prog : List (VOp Nat)) : s.slots ≤ (prog.foldl (scheduleStep ins uses (modulusP := q.val)) s).slots := by
  induction prog generalizing s with
  | nil => exact Nat.le_refl _
  | cons op rest ih => exact Nat.le_trans (stage_mono s ins uses op) (ih _)

theorem schedule_slots (inputs : List Wire) (prog : List (VOp Nat)) :
    (schedule inputs prog q.val).slots ≤ prog.length := by
  suffices h : ∀ s uses, (prog.foldl (scheduleStep inputs.toArray uses (modulusP := q.val)) s).slots ≤
      s.slots + prog.length by
    simpa only [schedule, Nat.zero_add] using h {} (fanout prog)
  induction prog with
  | nil => intro s uses; exact Nat.le_refl _
  | cons op rest ih =>
    intro s uses
    rw [List.foldl_cons, List.length_cons]
    exact Nat.le_trans (ih _ uses) (by have := step_slots (q := q) s inputs.toArray uses op; omega)

private theorem fold_ok {ins : Array Wire} {vals : List Nat}
    (hIn : ∀ i m, Extends bound 0 start m → (∃ k, m.activeSize = 32*k) →
      WireOK q data good m (wireAt ins i) (p251TapeGet vals i q.val)) (prog : List (VOp Nat)) (uses : Array Nat)
    (s : Stage) (t : List Nat × Bool) (h : Inv q data good start bound s t)
    (hs : address bound < evmWordMod) (hn : (prog.foldl (scheduleStep ins uses (modulusP := q.val)) s).slots ≤ bound)
    (hb : ∃ k, start.activeSize = 32*k) :
    Inv q data good start bound (prog.foldl (scheduleStep ins uses (modulusP := q.val)) s) (prog.foldl (evalVOpModP251 vals (modulusP := q.val)) t) := by
  induction prog generalizing s t with
  | nil => exact h
  | cons op rest ih =>
    have stepBound := Nat.le_trans (fold_mono (q := q) (scheduleStep ins uses s op q.val) ins uses rest) hn
    exact ih _ _ (step_ok hIn s t uses h hs hb op stepBound) hn
private theorem run_schedule {inputs : List Wire} {values : List Nat}
    (prog : List (VOp Nat)) (data : List UInt8) (ok : Bool)
    (initial : EvmMem) (align : ∃ k, initial.activeSize = 32*k)
    (hs : address (schedule inputs prog q.val).slots < evmWordMod)
    (hIn : ∀ i m, Extends (schedule inputs prog q.val).slots 0 initial m →
      (∃ k, m.activeSize = 32*k) →
      WireOK q data ok m (wireAt inputs.toArray i) (p251TapeGet values i q.val)) :
    ∃ m, memRun data ([boolToWord ok,(P q)],initial) (schedule inputs prog q.val).ops =
        some ([boolToWord (ok && (evalVProgModP251 values prog q.val).2),(P q)],m) ∧
      m.activeSize = max initial.activeSize (scratchSize (schedule inputs prog q.val).slots) ∧
      Extends (schedule inputs prog q.val).slots 0 initial m := by
  have seed : Inv q data ok initial (schedule inputs prog q.val).slots {} ([], true) := by
    refine ⟨initial, ?_, (Nat.max_zero _).symm, refl_ext _, empty_ok⟩
    simp only [Bool.and_true]
    rfl
  obtain ⟨u,hr,ha,hk,_⟩ := fold_ok hIn prog (fanout prog) {} _ seed hs (Nat.le_refl _) align
  exact ⟨u,hr,ha,hk⟩

private theorem high_load {off : Nat} {u : EvmMem} (he : Extends bound 0 start u)
    (halign : ∃ k, u.activeSize = 32*k)
    (hi : address bound ≤ off) (hend : off+32 ≤ start.activeSize) :
    u.loadWord off = (readWordBE start.bytes off,u) := by
  rw [load_at u _ (Nat.le_trans hend he.le) halign]
  apply congrArg (fun w => (w,u))
  unfold readWordBE
  apply congrArg (BitVec.ofNat 256)
  suffices eq : ∀ n p, address bound ≤ p →
      Aurora.Mounts.JauneEvmMount.readBytesBE u.bytes p n =
      Aurora.Mounts.JauneEvmMount.readBytesBE start.bytes p n from eq _ _ hi
  intro n
  induction n with
  | zero => intro p _; rfl
  | succ n ih =>
    intro p hp
    rw [Aurora.Mounts.JauneEvmMount.readBytesBE, Aurora.Mounts.JauneEvmMount.readBytesBE,
      he.outside p (.inr hp), ih _ (by omega)]

/-- Execute shell-produced input words directly. The arithmetic stage may
overwrite only its allocated scratch and cannot touch the input vector. -/
theorem memoryInputs_sound_mod (q : Modulus) (values : List Nat) (prog : List (VOp Nat)) (data : List UInt8)
    (ok : Bool) (initial : EvmMem)
    (limit : address (schedule (memoryInputs values.length) prog q.val).slots ≤ 0x2000)
    (align : ∃ k, initial.activeSize = 32*k)
    (fits : 0x2000 + 32*values.length ≤ initial.activeSize)
    (hsize : 0x2000 + 32*values.length < evmWordMod)
    (cells : ∀ i, i < values.length → ok = true →
      (readWordBE initial.bytes (0x2000 + 32*i)).toNat = p251TapeGet values i q.val) :
    ∃ m, memRun data ([boolToWord ok,BitVec.ofNat 256 q.val],initial)
        (schedule (memoryInputs values.length) prog q.val).ops =
        some ([boolToWord (ok && (evalVProgModP251 values prog q.val).2),BitVec.ofNat 256 q.val],m) ∧
      m.activeSize = initial.activeSize ∧
      ∀ i, i < 128 ∨ address (schedule (memoryInputs values.length) prog q.val).slots ≤ i →
        m.bytes i = initial.bytes i := by
  have hs : address (schedule (memoryInputs values.length) prog q.val).slots < evmWordMod :=
    Nat.lt_of_le_of_lt limit (by decide)
  have high : 0x2000 ≤ initial.activeSize := by omega
  suffices h : ∀ i m, Extends (schedule (memoryInputs values.length) prog q.val).slots 0 initial m →
      (∃ k, m.activeSize = 32*k) →
      WireOK q data ok m (wireAt (memoryInputs values.length).toArray i) (p251TapeGet values i q.val) by
    obtain ⟨m,run,sz,he⟩ := run_schedule prog data ok initial align hs h
    rw [Nat.max_eq_left (by unfold scratchSize; split <;> omega)] at sz
    exact ⟨m,run,sz,he.outside⟩
  intro i m h ha
  simp only [wireAt, memoryInputs, List.getElem?_toArray, List.getElem?_map]
  rcases Nat.lt_or_ge i values.length with hi|hi
  · rw [List.getElem?_range hi]
    refine ⟨?_, fun _ h => by cases h⟩
    intro d s _
    refine ⟨_, ?_, cells i hi⟩
    have hx := high_load h ha (off := 0x2000 + 32*i) (by omega) (by omega)
    have pos : (BitVec.ofNat 256 (0x2000 + 32*i)).toNat = 0x2000 + 32*i :=
      Nat.mod_eq_of_lt (by unfold evmWordMod at hsize; omega)
    change some (((m.loadWord (BitVec.ofNat 256 (0x2000 + 32*i)).toNat).1 :: s),
      (m.loadWord (BitVec.ofNat 256 (0x2000 + 32*i)).toNat).2) = _
    rw [pos,hx]
  · rw [List.getElem?_eq_none (by rw [List.length_range]; exact hi), p251TapeGet,
      List.getElem?_eq_none hi]
    simpa only [literal, Nat.zero_mod, Option.map_none, Option.getD_none] using
      (literal_ok (q := q) (data := data) (good := ok) (m := m) 0)

/-- Specialization to the deployed p251 ABI. -/
theorem memoryInputs_sound (values : List Nat) (prog : List (VOp Nat)) (data : List UInt8)
    (ok : Bool) (initial : EvmMem)
    (limit : address (schedule (memoryInputs values.length) prog).slots ≤ 0x2000)
    (align : ∃ k, initial.activeSize = 32*k)
    (fits : 0x2000 + 32*values.length ≤ initial.activeSize)
    (hsize : 0x2000 + 32*values.length < evmWordMod)
    (cells : ∀ i, i < values.length → ok = true →
      (readWordBE initial.bytes (0x2000 + 32*i)).toNat = p251TapeGet values i) :
    ∃ m, memRun data ([boolToWord ok,BitVec.ofNat 256 p251],initial)
        (schedule (memoryInputs values.length) prog).ops =
        some ([boolToWord (ok && (evalVProgModP251 values prog).2),BitVec.ofNat 256 p251],m) ∧
      m.activeSize = initial.activeSize ∧
      ∀ i, i < 128 ∨ address (schedule (memoryInputs values.length) prog).slots ≤ i →
        m.bytes i = initial.bytes i :=
  memoryInputs_sound_mod ⟨p251,p251_bounds⟩ values prog data ok initial limit align fits hsize cells

/-- Any producer of canonical words can feed the arithmetic schedule. When
the incoming validity flag is false the memory accesses must still execute
normally, but the flag can never become true. Scratch begins at byte 128. -/
theorem schedule_sound (inputs : List Wire) (values : List Nat)
    (prog : List (VOp Nat)) (data : List UInt8) (ok : Bool)
    (hs : address prog.length < evmWordMod)
    (hIn : ∀ i m, i < values.length → (∃ k, m.activeSize = 32*k) →
      (∀ (d : Nat) (s : List EvmWord), s[d]? = some (BitVec.ofNat 256 q.val) →
        ∃ v : EvmWord, memRun data (s,m) ((wireAt inputs.toArray i).emit d) = some (v :: s,m) ∧
          (ok = true → v.toNat = p251TapeGet values i q.val)) ∧
      (wireAt inputs.toArray i).test = none)
    (hlen : inputs.length = values.length) :
    ∃ m, memRun data ([boolToWord ok,(BitVec.ofNat 256 q.val)],.empty) (schedule inputs prog q.val).ops =
        some ([boolToWord (ok && (evalVProgModP251 values prog q.val).2),(BitVec.ofNat 256 q.val)],m) ∧
      m.activeSize = scratchSize (schedule inputs prog q.val).slots := by
  have small := schedule_slots (q := q) inputs prog
  have limit : address (schedule inputs prog q.val).slots < evmWordMod := by
    unfold address at *; omega
  obtain ⟨m,run,sz,_⟩ := run_schedule (q := q) (values := values) prog data ok .empty
    ⟨0,rfl⟩ limit (fun i t _ ha => by
      rcases Nat.lt_or_ge i values.length with hi|hi
      · obtain ⟨hr,hz⟩ := hIn i t hi ha
        exact ⟨hr, fun _ h => by rw [hz] at h; contradiction⟩
      · rw [wireAt, List.getElem?_toArray, List.getElem?_eq_none (hlen.symm ▸ hi : inputs.length ≤ i),
          p251TapeGet, List.getElem?_eq_none hi]
        simpa only [literal, Nat.zero_mod, Option.getD_none] using
          (literal_ok (q := q) (data := data) (good := ok) (m := t) 0))
  exact ⟨m,run, by simpa only [show EvmMem.empty.activeSize = 0 by rfl, Nat.zero_max] using sz⟩

/-- The exact memory extent is derived from the emitted spills, independently
of calldata and of the final verdict. All stack, DUP and memory accesses in
the checked schedule have a defined result even on malformed calldata. -/
theorem checks_sound (arity : Nat) (prog : List (VOp Nat)) (data : List UInt8)
    (ha : 32 * arity < evmWordMod) (hs : address prog.length < evmWordMod) :
    ∃ m, memRun data ([boolToWord (canonical arity data q.val), BitVec.ofNat 256 q.val],.empty)
        (arithmetic arity prog q.val).ops =
      some ([boolToWord (accepts arity prog data q.val), BitVec.ofNat 256 q.val],m) ∧
      m.activeSize = scratchSize (arithmetic arity prog q.val).slots := by
  apply schedule_sound (q := q) ((List.range arity).map input) (calldataInputs arity data) prog
    data (canonical arity data q.val) hs
  · intro i m _ hm
    refine ⟨((input_ok (q := q) (bound := 0) (used := 0) (data := data) arity ha).atHere hm i).1, ?_⟩
    simp only [wireAt, List.getElem?_toArray, List.getElem?_map]
    cases (List.range arity)[i]? <;> rfl
  · simp only [calldataInputs, List.length_map]

/-- Nonempty scratch and a nonzero squaring inhabit the scheduler
invariants used by the proof. -/
private theorem simulation_witness :
    let q : Modulus := ⟨p251,p251_bounds⟩
    WireOK q [] true .empty (twin .mulmod (literal 7)) 49 ∧
    TapeOK q [] true 1 0 .empty #[literal 7, twin .mulmod (literal 7)] [7, 49] ∧
    Inv q [] true .empty 1 {} ([],true) ∧ Extends 1 0 .empty (.storeWord .empty 128 49) := by
  intro q
  have seven (m : EvmMem) : WireOK q [] true m (literal 7) 7 := literal_ok 7
  have sq (m : EvmMem) : WireOK q [] true m (twin .mulmod (literal 7)) 49 :=
    twin_ok (op := .mulmod) (fun u v => evmMulmod u v (BitVec.ofNat 256 p251)) (fun k l => (k*l) % p251)
      (fun _ _ => rfl) (mulmod_nat (q := q)) (seven m)
  have init := empty_ok (q := q) (bound := 1) (used := 0) (data := []) (good := true) (m := .empty)
  have t := (init.append (refl_ext _) (Nat.le_refl _) (fun m _ _ => seven m) (by decide)).append
    (refl_ext _) (Nat.le_refl _) (fun m _ _ => sq m) (by decide)
  exact ⟨sq _, t, ⟨.empty,rfl,rfl,refl_ext _,init⟩, (spill_correct (m := .empty) 0 49 (Nat.le_refl 1) (b := 0) ⟨0,rfl⟩ rfl).1⟩

end Aurora.Target.JauneEvm.StackSched
end
