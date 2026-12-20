module
/- SPDX-License-Identifier: AGPL-3.0-only -/

public import Aurora.Exec.LoopFusionSimdMimd
public import Aurora.Exec.FastReceiver

set_option autoImplicit false
public section
namespace Aurora.Exec.LoopOpt

open Aurora.Core.Syntax Aurora.Core.Umem Aurora.Target.Receiver

/-! ## A vector register per wire

All lanes share one decode and one wire index. Only the input gathers and
last transpose use separate arrays. Each assertion updates a mask, so
failures never stop execution in other lanes. -/

@[inline, expose] def splat4 {α : Type} (a : α) : Vec4 α := ⟨a,a,a,a⟩

@[inline, expose] def zipWith4 {α β γ : Type} (f : α → β → γ) (a : Vec4 α) (b : Vec4 β) :
    Vec4 γ :=
  ⟨f a.l0 b.l0, f a.l1 b.l1, f a.l2 b.l2, f a.l3 b.l3⟩

private theorem lane_splat {α : Type} (i : Fin 4) (x : α) :
    (splat4 x).lane i = x := by unfold Vec4.lane; split <;> rfl

private theorem lane_apply {α β : Type} (i : Fin 4) (f : α → β) (x : Vec4 α) :
    (Vec4.map f x).lane i = f (x.lane i) := by unfold Vec4.lane; split <;> rfl

private theorem lane_zip {α β γ : Type} (i : Fin 4) (f : α → β → γ) (x : Vec4 α) (y : Vec4 β) :
    (zipWith4 f x y).lane i = f (x.lane i) (y.lane i) := by
  unfold Vec4.lane
  split <;> rfl

abbrev PackedTape := Array (Vec4 UInt64) × Vec4 Bool

@[inline, expose] def evalVOpSimd4 (ins : Vec4 (Array UInt64)) (st : PackedTape) (op : VOp UInt64) :
    PackedTape :=
  let (tape, ok) := st
  let get := fun i : Nat => tape[i]?.getD (splat4 0)
  let A := plainReceiverAlg u64RingModel
  match op with
  | .loadConst c => (tape.push (splat4 c), ok)
  | .loadInput i => (tape.push (Vec4.map (fun xs => readTape A xs i) ins), ok)
  | .addWires i j => (tape.push (zipWith4 A.add (get i) (get j)), ok)
  | .subWires i j => (tape.push (zipWith4 A.sub (get i) (get j)), ok)
  | .mulWires i j => (tape.push (zipWith4 A.mul (get i) (get j)), ok)
  | .negWire i => (tape.push (Vec4.map A.neg (get i)), ok)
  | .scaleWire k i => (tape.push (Vec4.map (A.scale k) (get i)), ok)
  | .assertZero i => (tape, simdBlend4 ok (Vec4.map A.isZero (get i)) (splat4 false))

@[expose] def packedVProg (ops : List (VOp UInt64)) (ins : Vec4 (Array UInt64)) : PackedTape :=
  ops.foldl (evalVOpSimd4 ins) (#[], splat4 true)

@[inline, expose] def projectTape (i : Fin 4) (st : PackedTape) : Array UInt64 × Bool :=
  (st.1.map (·.lane i), st.2.lane i)

private theorem projectRead (i : Fin 4) (tape : Array (Vec4 UInt64)) (j : Nat) :
    (tape[j]?.getD (splat4 0)).lane i =
      readTape (plainReceiverAlg u64RingModel) (tape.map (·.lane i)) j := by
  rw [readTape, Array.getElem?_map]
  cases tape[j]? with
  | none => exact lane_splat i 0
  | some => rfl

private theorem projectStep (i : Fin 4) (ins : Vec4 (Array UInt64)) (st : PackedTape)
    (op : VOp UInt64) :
    projectTape i (evalVOpSimd4 ins st op) =
      evalVOpExec (plainReceiverAlg u64RingModel) (ins.lane i) (projectTape i st) op := by
  cases st with
  | mk tape ok =>
    cases op <;> simp only [evalVOpSimd4, evalVOpExec, projectTape, Array.map_push, lane_splat,
      lane_apply, lane_zip, simdBlend4_lane_eq, projectRead]
    all_goals cases ok.lane i <;> rfl

private theorem projectFold (i : Fin 4) (ins : Vec4 (Array UInt64)) (st : PackedTape)
    (ops : List (VOp UInt64)) :
    projectTape i (ops.foldl (evalVOpSimd4 ins) st) =
      ops.foldl (evalVOpExec (plainReceiverAlg u64RingModel) (ins.lane i)) (projectTape i st) := by
  induction ops generalizing st with
  | nil => rfl
  | cons op ops ih => rw [List.foldl_cons, List.foldl_cons, ih, projectStep]

/-- Full tape and verdict, even for rejected programs or out-of-scope wire references. -/
theorem packedVProg_lane (i : Fin 4) (ops : List (VOp UInt64)) (ins : Vec4 (Array UInt64)) :
    Prod.map Array.toList id (projectTape i (packedVProg ops ins)) =
      evalVProg u64RingModel (ins.lane i).toList ops := by
  rw [packedVProg, projectFold, ← evalVProgAlg_plain_eq, ← evalVProgExec_eq_spec]
  simp only [evalVProgExec, Array.toArray_toList, projectTape, Array.map_empty, lane_splat]

@[inline, expose] def acceptedTape (st : List UInt64 × Bool) : Option (Array UInt64) :=
  if st.2 then some st.1.toArray else none

@[inline, expose] def acceptedLane (i : Fin 4) (st : PackedTape) : Option (Array UInt64) :=
  if st.2.lane i then some (st.1.map (·.lane i)) else none

@[expose] def evalVProgSimd4 (ops : List (VOp UInt64)) (ins : Vec4 (Array UInt64)) :
    Vec4 (Option (Array UInt64)) :=
  let st := packedVProg ops ins
  ⟨acceptedLane 0 st, acceptedLane 1 st, acceptedLane 2 st, acceptedLane 3 st⟩

private theorem accept_eq (i : Fin 4) (ops : List (VOp UInt64)) (ins : Vec4 (Array UInt64)) :
    acceptedLane i (packedVProg ops ins) =
      acceptedTape (evalVProg u64RingModel (ins.lane i).toList ops) := by
  rw [← packedVProg_lane]
  simp only [acceptedLane, acceptedTape, Prod.map, projectTape, id, Array.toArray_toList]
  rfl

theorem evalVProgSimd4_eq_four_lanes (ops : List (VOp UInt64)) (ins : Vec4 (Array UInt64)) :
    evalVProgSimd4 ops ins =
      ⟨acceptedTape (evalVProg u64RingModel ins.l0.toList ops),
       acceptedTape (evalVProg u64RingModel ins.l1.toList ops),
       acceptedTape (evalVProg u64RingModel ins.l2.toList ops),
       acceptedTape (evalVProg u64RingModel ins.l3.toList ops)⟩ := by
  unfold evalVProgSimd4
  simp only [accept_eq]
  rfl

theorem assertMask_witness :
    evalVProgSimd4 [.loadInput 0, .assertZero 0, .loadConst 42] ⟨#[0], #[2], #[], #[3]⟩ =
      ⟨some #[0,42], none, some #[0,42], none⟩ := by
  rw [evalVProgSimd4_eq_four_lanes]
  rfl

private theorem vec4_ext {α : Type} {x y : Vec4 α} (h : ∀ i : Fin 4, x.lane i = y.lane i) :
    x = y := by
  have h0 : x.l0 = y.l0 := h 0
  have h1 : x.l1 = y.l1 := h 1
  have h2 : x.l2 = y.l2 := h 2
  have h3 : x.l3 = y.l3 := h 3
  cases x
  cases y
  simp only [Vec4.mk.injEq]
  exact ⟨h0,h1,h2,h3⟩

@[inline, expose] def allFour (ok : Vec4 Bool) : Bool := ok.l0 && ok.l1 && ok.l2 && ok.l3

/-- Each tile verifies independent packs. Only acceptance crosses a tile boundary. -/
@[expose] def verifyVProgBatch (ops : List (VOp UInt64)) (packs tileSize : Nat)
    (ins : Nat → Vec4 (Array UInt64)) : Bool :=
  auroraLoopOptSimdMimdContract.parMimdTileReduce Bool.and true packs (max 1 tileSize) fun j =>
    allFour (packedVProg ops (ins j)).2

theorem verifyVProgBatch_eq_scalar (ops : List (VOp UInt64)) (packs tileSize : Nat)
    (ins : Nat → Vec4 (Array UInt64)) :
    verifyVProgBatch ops packs tileSize ins =
      (List.range packs).foldl (fun ok j =>
        ok && allFour ((ins j).map fun xs => (evalVProg u64RingModel xs.toList ops).2)) true := by
  have h (i : Fin 4) (xs : Vec4 (Array UInt64)) :
      (packedVProg ops xs).2.lane i = (evalVProg u64RingModel (xs.lane i).toList ops).2 :=
    congrArg Prod.snd (packedVProg_lane i ops xs)
  have mask (xs : Vec4 (Array UInt64)) :
      (packedVProg ops xs).2 = xs.map fun x => (evalVProg u64RingModel x.toList ops).2 :=
    by
      apply vec4_ext
      intro i
      rw [lane_apply, h]
  rw [verifyVProgBatch, auroraLoopOptSimdMimdContract.parMimdTileReduce_eq Bool.and true Bool.and_assoc
    Bool.true_and Bool.and_true _ _ (by omega)]
  simp only [mask]

/-! ## Region 4, eight-byte loads

The reference checks the current tagged address on every visit. The
fast path subtracts the region origin in the wrapping UInt64 ring and
compares the resulting word index with the smaller of the physical
array size and the architectural region capacity. -/

@[inline, expose] def windowStep (acc word : UInt64) : UInt64 :=
  if acc.toInt64 < 0 then acc ^^^ word else acc + word

abbrev readableWord (base : UInt64) (size : Nat) : Prop :=
  base.toNat / 2^32 = 4 ∧ base.toNat % 8 = 0 ∧ base.toNat % 2^32 / 8 < size

@[expose] def checkedWith (check : UInt64 → Bool) (read : UInt64 → UInt64) :
    Nat → UInt64 → UInt64 → Option UInt64
  | 0, _, acc => some acc
  | n+1, base, acc =>
    if check base then checkedWith check read n (base + 8) (windowStep acc (read base)) else none

@[expose] def perIterChecked (n : Nat) (base : UInt64) (mem : Array UInt64) (acc : UInt64) :=
  checkedWith (fun p => decide (readableWord p mem.size))
    (fun p => mem.getD (p.toNat % 2^32 / 8) 0) n base acc

/-- Adjusted base with the start of the backing array at byte zero. -/
@[inline, expose] def adjOffset (base : UInt64) : Nat :=
  (base + (0 - 0x400000000)).toNat

abbrev windowSpan (n : Nat) (base : UInt64) (size : Nat) : Prop :=
  adjOffset base % 8 = 0 ∧ adjOffset base / 8 < min size (2^29) ∧
    n ≤ min size (2^29) - adjOffset base / 8

theorem windowSpan_one (base : UInt64) (size : Nat) :
    windowSpan 1 base size ↔ readableWord base size := by
  have hb := base.toNat_lt_size
  change base.toNat < 2^64 at hb
  unfold windowSpan adjOffset readableWord
  rw [UInt64.toNat_add, show (0 - 0x400000000 : UInt64).toNat = 2^64 - 2^34 by decide]
  omega

theorem adjOffset_exact (base : UInt64) (size : Nat) (h : readableWord base size) :
    adjOffset base = base.toNat % 2^32 ∧ adjOffset (base+8) = adjOffset base + 8 := by
  have htag := h.1
  unfold adjOffset
  simp only [UInt64.toNat_add, show (0 - 0x400000000 : UInt64).toNat = 2^64 - 2^34 by decide,
    show (8 : UInt64).toNat = 8 by decide]
  omega

private theorem shiftSpan (n : Nat) (base : UInt64) (size : Nat) (h : readableWord base size) :
    windowSpan (n+1) (base+8) size ↔ windowSpan (n+2) base size := by
  have h₁ := (windowSpan_one base size).mpr h
  have hs := (adjOffset_exact base size h).2
  unfold windowSpan at *
  omega

/-- The guard reads the base register only. False selects the accumulator. -/
@[expose] def windowGuard (n size : Nat) : MonotoneRecordedProjection Bool UInt64 Bool :=
  ⟨.read true fun base => .ret (decide (windowSpan n base size))⟩

@[expose] def windowBody (mem : Array UInt64) (i : Nat) (s : Bool → UInt64) : Bool → UInt64 :=
  let base := s true
  let acc := windowStep (s false) (mem.getD (adjOffset base / 8 + i) 0)
  fun key => if key then base else acc

private theorem checkWindow (n size : Nat) (s : Bool → UInt64) :
    ((windowGuard n size).evalWithLog s).1 = true ↔ windowSpan n (s true) size :=
  decide_eq_true_iff

private theorem requireReadable (n : Nat) (cursor : UInt64) (size : Nat)
    (hs : windowSpan (n+1) cursor size) : readableWord cursor size :=
  (windowSpan_one cursor size).mp ⟨hs.1, hs.2.1, Nat.le_trans (Nat.succ_pos n) hs.2.2⟩

private theorem guard_peel {K V : Type} (g : MonotoneRecordedProjection K V Bool)
    (body : Nat → (K → V) → K → V) (n i : Nat) (s : K → V)
    (hs : g.evalWithLog (body i s) = g.evalWithLog s) :
    runGuardedLoop g body (n+2) i s = runGuardedLoop g body (n+1) (i+1) (body i s) := by
  rw [runGuardedLoop]
  split
  · rfl
  · rename_i hn
    rw [runGuardedLoop, hs, ite_eq_right hn]


/-- A loop with a moving tagged cursor. The remaining span stays related
to the original full-span guard. An invalid cursor forces that guard to
be false. On a valid word we can defer a false guard until the last word. -/
private theorem checked_range (check : UInt64 → Bool) (read : UInt64 → UInt64)
    (g : MonotoneRecordedProjection Bool UInt64 Bool)
    (body : Nat → (Bool → UInt64) → Bool → UInt64)
    (stable : ∀ i s, g.evalWithLog (body i s) = g.evalWithLog s)
    (inv : Nat → Nat → (Bool → UInt64) → UInt64 → Prop)
    (step : ∀ n i s p, inv (n+1) i s p →
      if check p then
        body i s false = windowStep (s false) (read p) ∧
          (if n = 0 then (g.evalWithLog s).1 = true else inv n (i+1) (body i s) (p+8))
      else (g.evalWithLog s).1 = false)
    (n i : Nat) (s : Bool → UInt64) (p : UInt64) (h : inv n i s p) :
    checkedWith check read n p (s false) = (runGuardedLoop g body n i s).map (· false) := by
  induction n generalizing i s p with
  | zero => rfl
  | succ n ih =>
    have hs := step n i s p h
    rw [checkedWith]
    split at hs
    · rename_i chk
      rw [ite_eq_left chk, ← hs.1]
      cases n with
      | zero =>
        have h₀ : (g.evalWithLog s).1 = true := hs.2
        rw [runGuardedLoop, ite_eq_left h₀]
        rfl
      | succ n =>
        rw [guard_peel g body n i s (stable i s)]
        exact ih (i+1) _ _ (by simpa only [Nat.succ_ne_zero, ↓reduceIte] using hs.2)
    · rename_i chk
      rw [ite_eq_right chk, runGuardedLoop, hs]
      rfl

private theorem checked_eq_guarded (mem : Array UInt64) (n : Nat) (s : Bool → UInt64) :
    perIterChecked n (s true) mem (s false) =
      (runGuardedLoop (windowGuard n mem.size) (windowBody mem) n 0 s).map (· false) := by
  let inv := fun k i (st : Bool → UInt64) p =>
    adjOffset p / 8 = adjOffset (st true) / 8 + i ∧
    (windowSpan k p mem.size ↔ windowSpan n (st true) mem.size)
  unfold perIterChecked
  refine checked_range (fun p => decide (readableWord p mem.size))
    (fun p => mem.getD (p.toNat % 2^32 / 8) 0)
    (windowGuard n mem.size) (windowBody mem) ?_ inv ?_ n 0 s (s true) ?_
  · intro i st
    simp only [windowGuard, MonotoneRecordedProjection.evalWithLog, ReadTree.evalWithLog, windowBody, ↓reduceIte]
  · intro k i st p h
    obtain ⟨hx,hg⟩ := h
    split
    · rename_i hp
      have hRead := of_decide_eq_true hp
      obtain ⟨he,hs⟩ := adjOffset_exact p mem.size hRead
      refine ⟨?_, ?_⟩
      · simp only [windowBody, Bool.false_eq_true, ↓reduceIte, ← he, hx]
      · cases k with
        | zero => exact (checkWindow n mem.size st).mpr (hg.mp ((windowSpan_one p _).mpr hRead))
        | succ k =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, inv, windowBody]
          refine ⟨?_, (shiftSpan k p mem.size hRead).trans hg⟩
          clear hg he hRead hp
          omega
    · rename_i hp
      apply Bool.eq_false_iff.mpr
      intro hcheck
      exact hp (decide_eq_true (requireReadable k p mem.size (hg.mpr ((checkWindow _ _ _).mp hcheck))))
  · exact ⟨Nat.add_zero _ |>.symm,Iff.rfl⟩

/-- Bounds proofs are erased. The inner loop has a single array load and
no guest checks or default-value path. -/
@[expose] def scanWords {A : Type} (step : A → UInt64 → A) (mem : Array UInt64) :
    (n start : Nat) → start + n ≤ mem.size → A → A
  | 0, _, _, acc => acc
  | n+1, start, h, acc =>
    have hnext : start+1+n ≤ mem.size := by rw [Nat.add_right_comm]; exact h
    have hi : start < mem.size := Nat.le_trans (Nat.le_add_right (start+1) n) hnext
    scanWords step mem n (start+1) hnext (step acc mem[start])

theorem windowSpan_in_bounds (n : Nat) (base : UInt64) (size : Nat) (h : windowSpan n base size) :
    adjOffset base / 8 + n ≤ size := by
  rw [Nat.add_comm]
  exact Nat.le_trans (Nat.add_le_of_le_sub (Nat.le_of_lt h.2.1) h.2.2) (Nat.min_le_left _ _)

@[expose] def scanWindowWith {A : Type} (step : A → UInt64 → A) (n : Nat) (base : UInt64)
    (mem : Array UInt64) (acc : A) : Option A :=
  if n == 0 then some acc
  else if h : windowSpan n base mem.size then
    some (scanWords step mem n (adjOffset base / 8) (windowSpan_in_bounds _ _ _ h) acc)
  else none

@[expose] def hoistedWindowScan (n : Nat) (base : UInt64) (mem : Array UInt64) (acc : UInt64) :
    Option UInt64 :=
  scanWindowWith windowStep n base mem acc

private theorem scanWords_eq (mem : Array UInt64) (n i : Nat) (s : Bool → UInt64)
    (start : Nat) (h : start + n ≤ mem.size) (hx : start = adjOffset (s true) / 8 + i) :
    scanWords windowStep mem n start h (s false) =
      ((List.range' i n).foldl (fun st j => windowBody mem j st) s) false := by
  induction n generalizing start i s with
  | zero => rfl
  | succ n ih =>
    rw [scanWords, List.range'_succ, List.foldl_cons]
    dsimp only
    have hnext : start + 1 + n ≤ mem.size := by omega
    have ha : windowBody mem i s false = windowStep (s false) mem[start] := by
      have hi : start < mem.size := by omega
      simp only [windowBody, Bool.false_eq_true, ↓reduceIte, ← hx, Array.getD, hi, ↓reduceDIte]
      rfl
    rw [← ha]
    exact ih (i+1) (windowBody mem i s) (start+1) hnext
      (by rw [show windowBody mem i s true = s true by rfl]; omega)

private theorem hoist_scan (n : Nat) (mem : Array UInt64) (s : Bool → UInt64) :
    hoistedWindowScan n (s true) mem (s false) = perIterChecked n (s true) mem (s false) := by
  have hf : ∀ i st k, k ∈ ((windowGuard n mem.size).evalWithLog s).2 →
      windowBody mem i st k = st k := by
    intro i st k hk
    have : k = true := List.mem_singleton.mp hk
    subst k
    rfl
  have hc := checked_eq_guarded mem n s
  rw [auroraLoopOptSimdMimdContract.hoistPreheaderGuard_eq _ _ _ s hf] at hc
  refine Eq.trans ?_ hc.symm
  rw [hoistedWindowScan, scanWindowWith, runHoistedPreheaderLoop]
  split
  · rfl
  · by_cases hv : windowSpan n (s true) mem.size
    · simp only [dite_eq_left hv, checkWindow, ite_eq_left hv, Option.map_some, iterRange, List.range_eq_range']
      exact congrArg some (scanWords_eq mem n 0 s (adjOffset (s true) / 8)
        (windowSpan_in_bounds n (s true) mem.size hv) (Nat.add_zero _).symm)
    · simp only [dite_eq_right hv, checkWindow, ite_eq_right hv, Option.map_none]

/-- The reference may fault after a prefix. Since the only visible result is
the final register or a fault, the entire check may move to the preheader. -/
theorem hoistedWindowScan_eq_perIterChecked (n : Nat) (base : UInt64) (mem : Array UInt64)
    (acc : UInt64) : hoistedWindowScan n base mem acc = perIterChecked n base mem acc := by
  exact hoist_scan n mem (fun b => if b then base else acc)

/-- A load is shared by four independent accumulators. A sign mask selects
between wrapping addition and XOR without divergence. -/
@[inline, expose] def windowStep4 (reg : Vec4 UInt64) (word : UInt64) : Vec4 UInt64 :=
  simdBlend4 (reg.map (fun x => decide (x.toInt64 < 0)))
    (reg.map (· ^^^ word)) (reg.map (· + word))

@[expose] def hoistedWindowScan4 (n : Nat) (base : UInt64) (mem : Array UInt64) (reg : Vec4 UInt64) :
    Option (Vec4 UInt64) :=
  scanWindowWith windowStep4 n base mem reg

private theorem scanWords_lane (i : Fin 4) (mem : Array UInt64) (n start : Nat)
    (h : start + n ≤ mem.size) (reg : Vec4 UInt64) :
    (scanWords windowStep4 mem n start h reg).lane i =
      scanWords windowStep mem n start h (reg.lane i) := by
  induction n generalizing start reg with
  | zero => rfl
  | succ n ih =>
    rw [scanWords, scanWords, ih]
    simp only [windowStep4, simdBlend4_lane_eq, lane_apply, decide_eq_true_eq, windowStep]

theorem hoistedWindowScan4_lane (i : Fin 4) (n : Nat) (base : UInt64) (mem : Array UInt64)
    (reg : Vec4 UInt64) :
    (hoistedWindowScan4 n base mem reg).map (·.lane i) =
      perIterChecked n base mem (reg.lane i) := by
  rw [← hoistedWindowScan_eq_perIterChecked]
  unfold hoistedWindowScan4 hoistedWindowScan scanWindowWith
  split
  · rfl
  · split
    · exact congrArg some (scanWords_lane i _ _ _ _ reg)
    · rfl

theorem windowSpan_witness :
    readableWord 0x400000008 4 ∧ windowSpan 3 0x400000008 4 ∧
      adjOffset 0x400000008 / 8 + 3 ≤ (#[0,0,0,0] : Array UInt64).size :=
  by decide

theorem windowScan_witness :
    hoistedWindowScan 0 3 #[] 42 = some 42 ∧
    hoistedWindowScan 2 0x400000008 #[7,10] 1 = none ∧
    hoistedWindowScan 2 0x400000008 #[7,10,20] 1 = some 31 := by
  simp only [hoistedWindowScan_eq_perIterChecked]
  decide

end Aurora.Exec.LoopOpt
end
