module
/- SPDX-License-Identifier: AGPL-3.0-only -/

public import Aurora.Exec.LoopFusionInterface
public import Aurora.Exec.VectorLaws
public import Aurora.Exec.LazyDotWide

set_option autoImplicit false

public section

namespace Aurora.Exec.LoopOpt

open Aurora.Core.Umem Aurora.Core.Syntax
open Aurora.Exec.FieldsSoA Aurora.Exec.KeccakDuplexMerkle

/-! ## Read footprints and loop rotation -/

theorem hoistPreheaderGuard_eq {Key Val : Type}
    (guard : MonotoneRecordedProjection Key Val Bool)
    (body : Nat → (Key → Val) → (Key → Val)) (n : Nat) (s₀ : Key → Val)
    (frame : ∀ i s k, k ∈ (guard.evalWithLog s₀).2 → body i s k = s k) :
    runGuardedLoop guard body n 0 s₀ = runHoistedPreheaderLoop guard body n s₀ := by
  cases n with
  | zero => rfl
  | succ n =>
    cases he : (guard.evalWithLog s₀).1 with
    | false => simp only [runGuardedLoop, runHoistedPreheaderLoop, he, Nat.succ_ne_zero,
        beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
    | true =>
      have go (count i : Nat) (s : Key → Val)
          (agree : ∀ k, k ∈ (guard.evalWithLog s₀).2 → s₀ k = s k) :
          runGuardedLoop guard body count i s =
            some ((List.range' i count).foldl (fun u j => body j u) s) := by
        induction count generalizing i s with
        | zero => rfl
        | succ count ih =>
          rw [runGuardedLoop, ← recordedProjection_frame_invariance guard s₀ s agree,
            he, ite_eq_left rfl, List.range'_succ, List.foldl_cons]
          exact ih _ _ (fun k hk => (agree k hk).trans (frame i s k hk).symm)
      rw [go _ _ _ (fun _ _ => rfl)]
      simp only [runHoistedPreheaderLoop, iterRange, List.range_eq_range', he, beq_iff_eq,
        Nat.succ_ne_zero, ↓reduceIte]

/-- In particular, rotating the guard cannot introduce a fault on an empty loop. -/
theorem preheader_empty_witness :
    let g : MonotoneRecordedProjection Unit Unit Bool := ⟨.ret false⟩
    runHoistedPreheaderLoop g (fun _ s => s) 0 id = some id := rfl

section Theta
variable {Key Val A B C : Type} (read : MachineState → Key → Val)
    (g : MonotoneRecordedProjection Key Val Bool)
    (step : A → MachineState → StepOutcome (Sum A B) × StepObs)
    (cont : B → MachineState → StepOutcome C × StepObs)

@[expose] def checkedThetaStep (a : A) (s : MachineState) :
    StepOutcome (Sum A B) × StepObs :=
  if (g.evalWithLog (read s)).1 then step a s else (.trapped .capFault s, .empty)

@[expose] def hoistedTheta (fuel : Nat) (a : A) (s : MachineState) :
    StepOutcome C × StepObs :=
  if fuel == 0 || (g.evalWithLog (read s)).1 then runThetaLoop step cont fuel a s
  else (.trapped .capFault s, .empty)

/-- Only back edges must frame the initial read log. Faults and exits can write
anywhere. This equality preserves the complete trace, including exhaustion. -/
theorem runThetaLoop_hoist_preheader_sound (fuel : Nat) (a : A) (s₀ : MachineState)
    (frame : ∀ a s b t obs, step a s = (.ok (.inl b) t, obs) →
      ∀ k, k ∈ (g.evalWithLog (read s₀)).2 → read s k = read t k) :
    runThetaLoop (checkedThetaStep read g step) cont fuel a s₀ =
      hoistedTheta read g step cont fuel a s₀ := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    cases he : (g.evalWithLog (read s₀)).1 with
    | false =>
      simp only [hoistedTheta, runThetaLoop, checkedThetaStep, he, beq_iff_eq,
        Nat.succ_ne_zero, Bool.or_eq_true, Bool.false_eq_true, or_self, ↓reduceIte]
    | true =>
      have go (n : Nat) (x : A) (s : MachineState)
          (agree : ∀ k, k ∈ (g.evalWithLog (read s₀)).2 → read s₀ k = read s k) :
          runThetaLoop (checkedThetaStep read g step) cont n x s =
            runThetaLoop step cont n x s := by
        induction n generalizing x s with
        | zero => rfl
        | succ n ih =>
          rw [runThetaLoop, runThetaLoop, checkedThetaStep,
            ← recordedProjection_frame_invariance g _ _ agree, he, ite_eq_left rfl]
          generalize hs : step x s = o
          obtain ⟨out,obs⟩ := o
          cases out with
          | trapped => rfl
          | ok v t =>
            cases v with
            | inr b => rfl
            | inl b =>
              dsimp only
              rw [ih b t (fun k hk => (agree k hk).trans (frame _ _ _ _ _ hs k hk))]
      rw [go _ _ _ (fun _ _ => rfl), hoistedTheta, he, Bool.or_true, ite_eq_left rfl]
end Theta

/-! ## Horizontal fusion -/

theorem horizontalDisjointJam_eq {S : Type} (n : Nat) (f g : Nat → S → S)
    (comm : ∀ i j s, f i (g j s) = g j (f i s)) (s : S) :
    iterRange n g (iterRange n f s) = iterRange n (fun i x => g i (f i x)) s := by
  have slide (i : Nat) (l : List Nat) (x : S) :
      l.foldl (fun y j => g j y) (f i x) = f i (l.foldl (fun y j => g j y) x) := by
    induction l generalizing x with
    | nil => rfl
    | cons j l ih => rw [List.foldl_cons, ← comm, ih, List.foldl_cons]
  unfold iterRange
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [slide, ih]

/-- A writer computes each owned cell from a recorded observation, leaving
every other cell intact. The log may depend on the state and output key. -/
structure LoggedWriter (K V : Type) where
  owns : K → Bool
  cell : Nat → K → MonotoneRecordedProjection K V V

/-- In the optimized loop the read footprint is used only by the proof.
Follow the same adaptive queries without constructing a discarded list. -/
@[expose] def readValue {K V A : Type} (s : K → V) : ReadTree K V A → A
  | .ret a => a
  | .read k next => readValue s (next (s k))

theorem readValue_eq {K V A : Type} (s : K → V) (t : ReadTree K V A) :
    readValue s t = (t.evalWithLog s).1 := by
  induction t with
  | ret => rfl
  | read k _ ih => exact ih (s k)

namespace LoggedWriter
variable {K V : Type} (f g : LoggedWriter K V)

@[expose] def step (i : Nat) (s : K → V) (k : K) : V :=
  if f.owns k then readValue s (f.cell i k).tree else s k

theorem step_owned (i : Nat) (s : K → V) (k : K) (hk : f.owns k = true) :
    f.step i s k = ((f.cell i k).evalWithLog s).1 := by
  rw [step, hk, ite_eq_left rfl]
  exact readValue_eq _ _

theorem step_owned_witness :
    let w : LoggedWriter Bool Nat := ⟨id, fun i _ => ⟨.read false fun x => .ret (x+i)⟩⟩
    let s := fun b => if b = true then 0 else 40
    w.step 2 s true = 42 ∧ w.step 2 s false = 40 := by
  intro w s
  exact ⟨w.step_owned 2 s true rfl, rfl⟩

@[expose] def avoids : Prop :=
  ∀ i s k, f.owns k = true → ∀ p, p ∈ ((f.cell i k).evalWithLog s).2 → g.owns p = false

theorem avoids_witness :
    let w : LoggedWriter Bool Bool := ⟨id, fun _ _ => ⟨.read false .ret⟩⟩
    w.avoids w := by
  intro w _ _ _ _ p hp
  have : p = false := List.mem_singleton.mp hp
  exact this

theorem stable (h : f.avoids g) (i j : Nat) (s : K → V) (k : K) (hk : f.owns k = true) :
    f.step i (g.step j s) k = f.step i s k := by
  have eq := recordedProjection_frame_invariance (f.cell i k) s (g.step j s)
    (fun p hp => by rw [step, h i s k hk p hp, ite_eq_right (by decide)])
  rw [f.step_owned i _ k hk, f.step_owned i _ k hk, ← eq]
end LoggedWriter

theorem disjointKeys_steps_commute {K V : Type} (f g : LoggedWriter K V)
    (disj : ∀ k, f.owns k = true → g.owns k = false)
    (hf : f.avoids g) (hg : g.avoids f) (i j : Nat) (s : K → V) :
    f.step i (g.step j s) = g.step j (f.step i s) := by
  funext k
  cases hk : f.owns k with
  | true =>
    rw [f.stable g hf i j s k hk]
    conv => rhs; rw [LoggedWriter.step, disj k hk, ite_eq_right (by decide)]
  | false =>
    conv => lhs; rw [LoggedWriter.step, hk, ite_eq_right (by decide)]
    cases hgk : g.owns k with
    | true => exact (g.stable f hg j i s k hgk).symm
    | false => simp only [LoggedWriter.step, hgk, hk, Bool.false_eq_true, ↓reduceIte]

/-! ## Predication and four-way Keccak -/

@[inline, expose] def Vec4.lane {α : Type} (x : Vec4 α) (i : Fin 4) : α :=
  match i.val with
  | 0 => x.l0
  | 1 => x.l1
  | 2 => x.l2
  | _ => x.l3

theorem simdBlend4_lane_eq {α : Type} (m : Vec4 Bool) (x y : Vec4 α) (i : Fin 4) :
    (simdBlend4 m x y).lane i = if m.lane i then x.lane i else y.lane i := by
  unfold Vec4.lane
  split <;> rfl

/-- A public choice of two words has the same result and empty trace in
each lane. An effectful or secret branch would require a separate trace law. -/
theorem simdBlend4_gammaMux (m : Vec4 Bool) (x y : Vec4 (BitVec 64)) (i : Fin 4)
    (st : MachineState) :
    let t : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
      .gammaMux .nil (.litBool (sec := .pub) (m.lane i) .nil)
        (.ret (Nat.le_refl _) (.litWord (x.lane i) .nil))
        (.ret (Nat.le_refl _) (.litWord (y.lane i) .nil))
    evalSem .nil .nil st t = (.ok ((simdBlend4 m x y).lane i) st, .empty) := by
  rw [simdBlend4_lane_eq]
  cases m.lane i <;> rfl

@[inline, expose] def Vec4.map {α β : Type} (f : α → β) (x : Vec4 α) : Vec4 β :=
  ⟨f x.l0, f x.l1, f x.l2, f x.l3⟩

/-- Same iota schedule as the unrolled scalar permutation. -/
@[expose] def leafRC : List UInt64 :=
  [0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
   0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
   0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
   0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
   0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
   0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

@[expose] def rounds4 (rc : List UInt64) (s : Vec4 KState) : Vec4 KState :=
  rc.foldl (fun a c => a.map (fun t => roundS t c)) s

theorem rounds4_eq (rc : List UInt64) (s : Vec4 KState) :
    rounds4 rc s = s.map (fun t => rc.foldl roundS t) := by
  induction rc generalizing s with
  | nil => rfl
  | cons c rc ih => exact ih (s.map (fun t => roundS t c))

@[inline, expose] def leafPadded (words : Array UInt64) : KState := leafInput256 words

/-- Prefixes may have different numbers of complete blocks. The padded
final blocks share one lockstep 24-round loop. -/
@[expose] def keccakLeafHash256x4 (inputs : Vec4 (Array UInt64)) : Vec4 Hash256 :=
  (rounds4 leafRC (inputs.map leafPadded)).map fun s => ⟨s.a00, s.a01, s.a02, s.a03⟩

theorem keccakLeafHash256x4_eq (inputs : Vec4 (Array UInt64)) :
    keccakLeafHash256x4 inputs =
      ⟨keccakLeafHash256 inputs.l0, keccakLeafHash256 inputs.l1,
       keccakLeafHash256 inputs.l2, keccakLeafHash256 inputs.l3⟩ := by
  have schedule : (fun s => leafRC.foldl roundS s) = keccakF1600 := by funext s; rfl
  rw [keccakLeafHash256x4, rounds4_eq, schedule]
  rfl

/-! ## A single vector producer with ordered consumers -/

/-- Each packet has four independent producers. Only the final scalar
epilogue allocates an index list, with at most three elements. -/
@[specialize, expose] def stripPackets {A S : Type} (produce : Nat → A)
    (emit : S → Nat → A → S) (tail : Nat) : Nat → Nat → S → S
  | 0, i, s => (List.range' i tail).foldl (fun u j => emit u j (produce j)) s
  | q+1, i, s =>
    let v : Vec4 A := ⟨produce i, produce (i+1), produce (i+2), produce (i+3)⟩
    let s := emit (emit s i v.l0) (i+1) v.l1
    let s := emit (emit s (i+2) v.l2) (i+3) v.l3
    stripPackets produce emit tail q (i+4) s

@[inline, expose] def stripMineSimd4 {A S : Type} (n : Nat) (produce : Nat → A)
    (emit : S → Nat → A → S) (s : S) : S :=
  stripPackets produce emit (n % 4) (n / 4) 0 s

private theorem stripPackets_eq {A S : Type} (produce : Nat → A)
    (emit : S → Nat → A → S) (tail q i : Nat) (s : S) :
    stripPackets produce emit tail q i s =
      (List.range' i (4*q + tail)).foldl (fun u j => emit u j (produce j)) s := by
  induction q generalizing i s with
  | zero => rw [Nat.mul_zero, Nat.zero_add, stripPackets]
  | succ q ih =>
    rw [stripPackets, ih, show 4*(q+1) + tail = 4*q + tail + 1 + 1 + 1 + 1 by omega]
    simp only [List.range'_succ, List.foldl_cons]

theorem stripMineSimd4_eq {A S : Type} (n : Nat) (produce : Nat → A)
    (emit : S → Nat → A → S) (s : S) :
    stripMineSimd4 n produce emit s =
      (List.range n).foldl (fun u j => emit u j (produce j)) s := by
  rw [stripMineSimd4, stripPackets_eq, Nat.div_add_mod, List.range_eq_range']

@[expose] def soa3DotSimd4 (a b : SoA3GF192) : GF192Word :=
  stripMineSimd4 (min (soa3Size a) (soa3Size b))
    (fun i => gf192MulExec (soa3Get a i) (soa3Get b i)) (fun s _ v => gf192AddExec s v) gf192Zero

theorem soa3DotSimd4_eq (a b : SoA3GF192) : soa3DotSimd4 a b = soa3Dot a b := by
  rw [soa3DotSimd4, stripMineSimd4_eq, List.range_eq_range', soa3Dot_eq]

@[inline, expose] def foldValue (t : SoA3GF192) (r : GF192Word) (i : Nat) : GF192Word :=
  gf192AddExec (soa3Get t (2*i)) (gf192MulExec r (soa3Get t (2*i+1)))

private theorem foldLayer_range (t : SoA3GF192) (r : GF192Word)
    (n i : Nat) (u v w : Array UInt64) :
    soa3FoldLayerLoop t r n i u v w =
      (List.range' i (n-i)).foldl (fun s j => soa3Push s (foldValue t r j)) ⟨u,v,w⟩ := by
  rw [soa3FoldLayerLoop]
  split
  · rw [show n-i = n-(i+1)+1 by omega, List.range'_succ, List.foldl_cons]
    exact foldLayer_range t r n (i+1) _ _ _
  · rw [show n-i = 0 by omega]
    rfl
termination_by n-i

private theorem foldLayer_eq (t : SoA3GF192) (r : GF192Word) :
    soa3FoldLayer t r = (List.range (soa3Size t / 2)).foldl
      (fun s j => soa3Push s (foldValue t r j)) (soa3MkEmpty (soa3Size t / 2)) := by
  rw [List.range_eq_range']
  exact foldLayer_range t r _ 0 _ _ _

theorem soa3FoldLayer_size (t : SoA3GF192) (r : GF192Word) :
    soa3Size (soa3FoldLayer t r) = soa3Size t / 2 := by
  have size (l : List Nat) (s : SoA3GF192) :
      soa3Size (l.foldl (fun u j => soa3Push u (foldValue t r j)) s) = soa3Size s + l.length := by
    induction l generalizing s with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons, ih, List.length_cons]
      simp only [soa3Push, soa3Size, Array.size_push, Nat.succ_min_succ, Nat.succ_add]
      rfl
  rw [foldLayer_eq, size, List.length_range, show soa3Size (soa3MkEmpty (soa3Size t / 2)) = 0
    from rfl, Nat.zero_add]

@[expose] def soa3FoldLayerSimd4 (t : SoA3GF192) (r : GF192Word) : SoA3GF192 :=
  let n := soa3Size t / 2
  stripMineSimd4 n (foldValue t r) (fun s _ v => soa3Push s v) (soa3MkEmpty n)

theorem soa3FoldLayerSimd4_eq (t : SoA3GF192) (r : GF192Word) :
    soa3FoldLayerSimd4 t r = soa3FoldLayer t r := by
  rw [soa3FoldLayerSimd4, stripMineSimd4_eq, foldLayer_eq]

/-! ## Producer–consumer fusion -/

@[inline, expose] def gruenStep (eqEven eqOdd : Nat → GF192Word)
    (acc : GF192Word × GF192Word) (i : Nat) (v : GF192Word) : GF192Word × GF192Word :=
  let e := eqEven i
  (gf192AddExec acc.1 (gf192MulExec e v),
   gf192AddExec acc.2 (gf192MulExec (gf192AddExec e (eqOdd i)) v))

/-- The two sums are linear in the unreduced polynomials. Keep all six
product limbs until the end of the tile, as in the packed native loop. -/
@[inline, expose] def gruenWide (e o : Nat → GF192Word)
    (s : SoA3GF192 × GF192Wide × GF192Wide) (i : Nat) (v : GF192Word) :
    SoA3GF192 × GF192Wide × GF192Wide :=
  let x := e i
  (soa3Push s.1 v, s.2.1.add (GF192Wide.mul x v),
   s.2.2.add (GF192Wide.mul (gf192AddExec x (o i)) v))

@[inline, expose] def finishGruen (s : SoA3GF192 × GF192Wide × GF192Wide) :
    SoA3GF192 × GF192Word × GF192Word :=
  (s.1, s.2.1.reduce, s.2.2.reduce)

theorem finishGruen_step (e o : Nat → GF192Word)
    (s : SoA3GF192 × GF192Wide × GF192Wide) (i : Nat) (v : GF192Word) :
    finishGruen (gruenWide e o s i v) =
      (soa3Push s.1 v, gruenStep e o (finishGruen s).2 i v) := by
  simp only [finishGruen, gruenWide, GF192Wide.reduce_add, GF192Wide.reduce_mul, gruenStep]

/-- The odd input slots are coefficients. Callers with evaluation pairs
must supply their differences in the odd slots. -/
@[expose] def fusedFoldAndGruen (t : SoA3GF192) (r : GF192Word)
    (eqEven eqOdd : Nat → GF192Word) : SoA3GF192 × (GF192Word × GF192Word) :=
  let n := soa3Size t / 2
  let z : GF192Wide := ⟨0,0,0,0,0,0⟩
  finishGruen (stripMineSimd4 n (foldValue t r) (gruenWide eqEven eqOdd) (soa3MkEmpty n,z,z))

private theorem gruen_split (t : SoA3GF192) (r : GF192Word) (e o : Nat → GF192Word)
    (l : List Nat) (s : SoA3GF192 × GF192Wide × GF192Wide) (h : ∀ i ∈ l, i < soa3Size t / 2) :
    finishGruen (l.foldl (fun u i => gruenWide e o u i (foldValue t r i)) s) =
      (l.foldl (fun u i => soa3Push u (foldValue t r i)) s.1,
       l.foldl (fun a i => gruenStep e o a i (soa3Get (soa3FoldLayer t r) i)) (finishGruen s).2) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun j hj => h j (List.mem_cons_of_mem i hj)),
      soa3FoldLayer_get t r i (h i List.mem_cons_self), finishGruen_step]
    rfl

theorem verticalFoldGruenFuse_eq (t : SoA3GF192) (r : GF192Word)
    (eqEven eqOdd : Nat → GF192Word) :
    fusedFoldAndGruen t r eqEven eqOdd = unfusedFoldThenGruen t r eqEven eqOdd := by
  dsimp only [fusedFoldAndGruen]
  rw [stripMineSimd4_eq, gruen_split t r eqEven eqOdd _ _
    (fun _ hi => List.mem_range.mp hi), ← foldLayer_eq]
  dsimp only [unfusedFoldThenGruen, gruenStep]
  have z : GF192Wide.reduce ⟨0,0,0,0,0,0⟩ = gf192Zero := by
    simp only [GF192Wide.reduce, show reduce128_0x1b 0 0 = 0 from rfl, gf192Zero]
  simp only [soa3FoldLayer_size, finishGruen, z]

/-! ## Ordered reduction of independent SIMD tiles -/

/-- Each tile has its own four-lane producer, scalar tail and identity accumulator. -/
@[inline, expose] def reduceTile4 {M : Type} (op : M → M → M) (zero : M) (f : Nat → M)
    (start count : Nat) : M :=
  stripPackets f (fun acc _ x => op acc x) (count % 4) (count / 4) start zero

theorem reduceTile4_eq {M : Type} (op : M → M → M) (zero : M) (f : Nat → M)
    (start count : Nat) : reduceTile4 op zero f start count =
      (List.range' start count).foldl (fun acc i => op acc (f i)) zero := by
  rw [reduceTile4, stripPackets_eq, Nat.div_add_mod]

/-- A worker receives no accumulator from its predecessor. Only the final
reduction depends on tile order, so the operation need not commute. -/
@[expose] def parMimdTileReduce {M : Type} (op : M → M → M) (zero : M)
    (n tileSize : Nat) (f : Nat → M) : M :=
  let boundary := fun t => min n (t * tileSize)
  let partials := (List.range ((n + tileSize - 1) / tileSize)).map fun t =>
    reduceTile4 op zero f (boundary t) (boundary (t+1) - boundary t)
  partials.foldl op zero

theorem parMimdTileReduce_eq {M : Type} (op : M → M → M) (zero : M)
    (hAssoc : ∀ a b c, op (op a b) c = op a (op b c))
    (_hLeft : ∀ a, op zero a = a) (hRight : ∀ a, op a zero = a)
    (n tileSize : Nat) (hTile : 0 < tileSize) (f : Nat → M) :
    parMimdTileReduce op zero n tileSize f =
      (List.range n).foldl (fun acc i => op acc (f i)) zero := by
  let step := fun acc i => op acc (f i)
  let b := fun t => min n (t * tileSize)
  have merge (xs : List Nat) (x : M) :
      op x (xs.foldl step zero) = xs.foldl step x := by
    have h := List.foldl_hom (op x) (g₁ := step) (g₂ := step) (l := xs) (init := zero)
      (fun a i => hAssoc x a (f i))
    rw [hRight] at h
    exact h.symm
  have prefixAll (m : Nat) :
      (List.range m).foldl (fun acc t => op acc
        (reduceTile4 op zero f (b t) (b (t+1) - b t))) zero =
      (List.range' 0 (b m)).foldl step zero := by
    induction m with
    | zero => simp only [b, Nat.zero_mul, Nat.min_zero, List.range_zero, List.range'_zero, List.foldl_nil]
    | succ m ih =>
      have le : b m ≤ b (m+1) := by unfold b; rw [Nat.succ_mul]; omega
      have app := List.range'_append_1 (s := 0) (m := b m) (n := b (m+1) - b m)
      rw [Nat.zero_add, Nat.add_sub_of_le le] at app
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih, reduceTile4_eq, merge, ← List.foldl_append, app]
  have full : b ((n + tileSize - 1) / tileSize) = n := by
    apply Nat.min_eq_left
    rw [Nat.mul_comm]
    have h := Nat.div_add_mod (n + tileSize - 1) tileSize
    have h' := Nat.mod_lt (n + tileSize - 1) hTile
    omega
  unfold parMimdTileReduce
  dsimp only
  rw [List.foldl_map, List.range_eq_range' (n := n)]
  exact (prefixAll _).trans (by rw [full])

/-- Associative reduction at the worker boundary. Workers can finish both
wide sums independently and combine the reduced pairs in tile order. -/
@[inline, expose] def addGruen (a b : GF192Word × GF192Word) : GF192Word × GF192Word :=
  (gf192AddExec a.1 b.1, gf192AddExec a.2 b.2)

/-- Round-robin ownership changes the order in which tile sums arrive.
For GF192 pairs every such permutation is sound. -/
theorem addGruen_perm {xs ys : List (GF192Word × GF192Word)} (hp : xs.Perm ys)
    (seed : GF192Word × GF192Word) :
    xs.foldl addGruen seed = ys.foldl addGruen seed := by
  induction hp generalizing seed with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | trans _ _ ih₁ ih₂ => exact (ih₁ seed).trans (ih₂ seed)
  | swap a b l =>
    let C := gf192RingModel
    have swap (x y z : GF192Word) : C.add (C.add x y) z = C.add (C.add x z) y := by
      rw [C.add_assoc, C.add_comm y z, ← C.add_assoc]
    simp only [List.foldl_cons]
    exact congrArg (fun acc => l.foldl addGruen acc)
      (Prod.ext (swap seed.1 b.1 a.1) (swap seed.2 b.2 a.2) :
        addGruen (addGruen seed b) a = addGruen (addGruen seed a) b)

@[expose] def tiledGruen (t : SoA3GF192) (r : GF192Word) (e o : Nat → GF192Word)
    (tile : Nat) : GF192Word × GF192Word :=
  parMimdTileReduce addGruen (gf192Zero, gf192Zero) (soa3Size t / 2) tile fun i =>
    let v := foldValue t r i
    let x := e i
    (gf192MulExec x v, gf192MulExec (gf192AddExec x (o i)) v)

theorem tiledGruen_eq (t : SoA3GF192) (r : GF192Word) (e o : Nat → GF192Word)
    (tile : Nat) (ht : 0 < tile) :
    tiledGruen t r e o tile = (fusedFoldAndGruen t r e o).2 := by
  let C := gf192RingModel
  rw [tiledGruen, parMimdTileReduce_eq addGruen (gf192Zero, gf192Zero)
    (fun a b c => Prod.ext (C.add_assoc a.1 b.1 c.1) (C.add_assoc a.2 b.2 c.2))
    (fun a => Prod.ext (C.zero_add a.1) (C.zero_add a.2))
    (fun a => Prod.ext (C.add_zero a.1) (C.add_zero a.2)) _ _ ht, verticalFoldGruenFuse_eq]
  dsimp only [unfusedFoldThenGruen]
  rw [soa3FoldLayer_size]
  generalize h : List.range (soa3Size t / 2) = xs
  have bound : ∀ i ∈ xs, i < soa3Size t / 2 := by rw [← h]; exact fun _ hi => List.mem_range.mp hi
  clear h
  generalize (gf192Zero, gf192Zero) = z
  induction xs generalizing z with
  | nil => simp only [List.foldl_nil]
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [soa3FoldLayer_get t r x (bound x List.mem_cons_self)]
    exact ih (fun j hj => bound j (List.mem_cons_of_mem x hj)) _

@[expose] def soa3DotMimdTiled (a b : SoA3GF192) (tileSize : Nat) : GF192Word :=
  parMimdTileReduce gf192AddExec gf192Zero (min (soa3Size a) (soa3Size b)) tileSize
    (fun i => gf192MulExec (soa3Get a i) (soa3Get b i))

theorem soa3Dot_mimdTiled_eq (a b : SoA3GF192) (tileSize : Nat) (ht : 0 < tileSize) :
    soa3DotMimdTiled a b tileSize = soa3Dot a b := by
  rw [soa3DotMimdTiled, parMimdTileReduce_eq gf192AddExec gf192Zero gf192RingModel.add_assoc
    gf192RingModel.zero_add gf192RingModel.add_zero _ _ ht, List.range_eq_range', soa3Dot_eq]

private theorem reduceInSubmonoid {M N : Type}
    (op : M → M → M) (zero : M) (n tileSize : Nat) (f : Nat → M)
    (k : M → N) (op' : N → N → N) (hop : ∀ x y, op' (k x) (k y) = k (op x y))
    (h : parMimdTileReduce op zero n tileSize f =
      (List.range n).foldl (fun x i => op x (f i)) zero) :
    parMimdTileReduce op' (k zero) n tileSize (fun i => k (f i)) =
      (List.range n).foldl (fun x i => op' x (k (f i))) (k zero) := by
  have erase (is : List Nat) :
      is.foldl (fun x i => op' x (k (f i))) (k zero) =
      k (is.foldl (fun x i => op x (f i)) zero) :=
    List.foldl_hom k (g₁ := fun x i => op x (f i))
      (g₂ := fun x i => op' x (k (f i))) (fun x i => hop x (f i))
  rw [erase, ← h]
  simp only [parMimdTileReduce, List.foldl_map, reduceTile4_eq]
  apply List.foldl_hom k
  intro x t
  rw [erase, hop]

/-- The worker uses raw words. The proof below restricts addition to the
canonical carrier, avoiding an incorrect associativity claim on all UInt64s. -/
@[expose] def fp61VecDotMimdTiled (a b : Array UInt64) (tileSize : Nat) : UInt64 :=
  parMimdTileReduce fp61AddExec 0 (min a.size b.size) tileSize
    (fun i => fp61MulExec (a.getD i 0) (b.getD i 0))

private abbrev Limb61 := { x : UInt64 // x.toNat < fp61Mod }

private def add61 (a b : Limb61) : Limb61 :=
  ⟨fp61AddExec a.val b.val, fp61AddExec_lt _ _ a.property b.property⟩

private theorem add61_eq (a b : Limb61) :
    toSyntaxFp61 (add61 a b).val = Fp61.add (toSyntaxFp61 a.val) (toSyntaxFp61 b.val) :=
  fp61AddExec_eq_syntax _ _ a.property b.property

private theorem limb61_ext (a b : Limb61) (h : toSyntaxFp61 a.val = toSyntaxFp61 b.val) :
    a = b := by
  have hv := congrArg ModRing.val h
  change a.val.toNat % fp61Mod = b.val.toNat % fp61Mod at hv
  rw [Nat.mod_eq_of_lt a.property, Nat.mod_eq_of_lt b.property] at hv
  exact Subtype.ext (UInt64.toNat_inj.mp hv)

theorem fp61VecDot_mimdTiled_eq (a b : Array UInt64) (tileSize : Nat) (ht : 0 < tileSize)
    (ha : Fp61Canonical a) (hb : Fp61Canonical b) :
    fp61VecDotMimdTiled a b tileSize = fp61VecDot a b := by
  let z : Limb61 := ⟨0, by decide⟩
  let f := fun i => fp61MulExec (a.getD i 0) (b.getD i 0)
  let p := fun i => (⟨f i, fp61MulExec_lt _ _ (ha.get i) (hb.get i)⟩ : Limb61)
  have h := parMimdTileReduce_eq add61 z
    (fun x y w => limb61_ext _ _ (by
      simp only [add61_eq]
      exact Fp61.ringModel.add_assoc _ _ _))
    (fun x => limb61_ext _ _ (by rw [add61_eq]; exact Fp61.ringModel.zero_add _))
    (fun x => limb61_ext _ _ (by rw [add61_eq]; exact Fp61.ringModel.add_zero _))
    (min a.size b.size) tileSize ht p
  have h' := reduceInSubmonoid add61 z (min a.size b.size) tileSize p
    Subtype.val fp61AddExec (fun _ _ => rfl) h
  dsimp only [z, p, f] at h'
  rw [fp61VecDotMimdTiled, fp61VecDot_eq, ← List.range_eq_range']
  exact h'

/-- Concatenation checks order as well as coverage of the short final tile. -/
theorem parMimdTileReduce_order_witness :
    parMimdTileReduce (· ++ ·) ([] : List Nat) 5 2 (fun i => [i]) = [0,1,2,3,4] := by
  rw [parMimdTileReduce_eq (· ++ ·) ([] : List Nat) List.append_assoc
    List.nil_append List.append_nil 5 2 (by decide)]
  rfl

theorem canonicalTile_witness : Fp61Canonical #[fp61ModU64 - 1, 1, 3] := by
  intro i hi
  match i with
  | 0 | 1 | 2 => decide +revert
  | n+3 => simp at hi; omega

theorem fp61VecDot_mimdTiled_witness :
    let a := #[fp61ModU64 - 1, 1, 3]
    let b : Array UInt64 := #[1, 1, 2]
    fp61VecDotMimdTiled a b 2 = fp61VecDot a b := by
  apply fp61VecDot_mimdTiled_eq _ _ _ (by decide) canonicalTile_witness
  intro i hi
  match i with
  | 0 | 1 | 2 => decide +revert
  | n+3 => simp at hi; omega

/-- Ordered frontier at depth d. Each worker builds exactly one contiguous slice. -/
@[expose] def merkleSubtreeRoots256 (leaves : Array Hash256) (h d : Nat) : Array Hash256 :=
  let w := 2 ^ (h - d)
  Array.ofFn fun i : Fin (2 ^ d) =>
    (buildMerkleTree256 (leaves.extract (i.val * w) ((i.val + 1) * w))).root

private theorem merkleHeap256 (xs : Array Hash256) (k : Nat) (hs : xs.size = 2^k) :
    let atPos := fun p => (buildMerkleTree256 xs).nodes.getD p zeroHash256
    (∀ j, j < 2^k → atPos (2^k+j) = xs.getD j zeroHash256) ∧
    (∀ p, 0 < p → p < 2^k → atPos p = keccakCompress256 (atPos (2*p)) (atPos (2*p+1))) := by
  obtain ⟨_, leaf, branch⟩ := buildMerkleTree256_spec xs k hs
  exact ⟨fun j hj => leaf j (by omega), branch⟩

private theorem heapGet (a : Array Hash256) (i : Nat) (h : i < a.size) :
    a.getD i zeroHash256 = a[i] := by
  simp [Array.getD, h]

-- Equality at a frontier propagates through corresponding ancestors. No
-- associativity of the hash is used. The two heaps may have different widths.
private theorem merkleFrontier256 {n m : Nat} (a b : Nat → Hash256)
    (ha : ∀ p, 0 < p → p < n → a p = keccakCompress256 (a (2*p)) (a (2*p+1)))
    (hb : ∀ q, 0 < q → q < m → b q = keccakCompress256 (b (2*q)) (b (2*q+1)))
    (k p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (hf : (p+1) * 2^k ≤ 2*n) (hg : (q+1) * 2^k ≤ 2*m)
    (eq : ∀ j, j < 2^k → a (p * 2^k + j) = b (q * 2^k + j)) :
    a p = b q := by
  induction k generalizing p q with
  | zero => simpa only [Nat.pow_zero, Nat.mul_one, Nat.add_zero] using eq 0 (by decide)
  | succ k ih =>
    have pos := Nat.two_pow_pos k
    have := Nat.le_mul_of_pos_right (p+1) pos
    have := Nat.le_mul_of_pos_right (q+1) pos
    rw [Nat.pow_succ, ← Nat.mul_assoc] at hf hg
    rw [ha p hp (by omega), hb q hq (by omega)]
    simp only [Nat.pow_succ, ← Nat.mul_assoc] at eq
    simp only [Nat.add_mul, Nat.one_mul] at hf hg
    refine congr (congrArg keccakCompress256
      (ih (2*p) (2*q) (by omega) (by omega) ?_ ?_ ?_))
      (ih (2*p+1) (2*q+1) (by omega) (by omega) ?_ ?_ ?_)
    all_goals simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    · omega
    · omega
    · intro j hj
      simpa only [Nat.mul_comm 2 (p * 2^k), Nat.mul_comm 2 (q * 2^k)] using eq j (by omega)
    · omega
    · omega
    · intro j hj
      simpa only [Nat.mul_comm 2 (p * 2^k), Nat.mul_comm 2 (q * 2^k), Nat.add_assoc] using
        eq (2^k+j) (by omega)

theorem buildMerkleTree256_subtrees_indep (leaves : Array Hash256) (h d : Nat)
    (hs : leaves.size = 2^h) (hd : d ≤ h) :
    let roots := merkleSubtreeRoots256 leaves h d
    (∀ i, i < 2^d → roots.getD i zeroHash256 =
      (buildMerkleTree256 leaves).nodes.getD (2^d+i) zeroHash256) ∧
    (buildMerkleTree256 roots).root = (buildMerkleTree256 leaves).root := by
  intro roots
  have sz : roots.size = 2^d := Array.size_ofFn
  have width : 2^d * 2^(h-d) = 2^h := by rw [← Nat.pow_add, Nat.add_sub_of_le hd]
  obtain ⟨hl, hp⟩ := merkleHeap256 leaves h hs
  have layer : ∀ i, i < 2^d → roots.getD i zeroHash256 =
      (buildMerkleTree256 leaves).nodes.getD (2^d+i) zeroHash256 := by
    intro i hi
    let w := 2^(h-d)
    let part := leaves.extract (i*w) ((i+1)*w)
    have bound := Nat.mul_le_mul_right w hi
    change (i+1)*w ≤ 2^d*w at bound
    have fit : (i+1)*w ≤ 2^h := Nat.le_trans bound (Nat.le_of_eq width)
    have len : part.size = 2^(h-d) := by
      rw [Array.size_extract, hs, Nat.min_eq_left fit, Nat.succ_mul, Nat.add_sub_cancel_left]
    obtain ⟨il, ip⟩ := merkleHeap256 part _ len
    rw [heapGet _ _ (by omega)]
    unfold roots merkleSubtreeRoots256
    rw [Array.getElem_ofFn]
    refine merkleFrontier256 _ _ ip hp (h-d) 1 (2^d+i) (by decide)
      (Nat.add_pos_left (Nat.two_pow_pos _) _) (Nat.le_refl _) ?_ ?_
    · unfold w at fit
      rw [Nat.add_assoc, Nat.add_mul, width]
      omega
    · intro j hj
      dsimp only at il hl
      rw [Nat.one_mul, il j hj, Nat.add_mul, width, Nat.add_assoc, hl _ (by
        rw [Nat.succ_mul] at fit
        unfold w at fit
        omega)]
      rw [heapGet part j (by omega), Array.getElem_extract]
      symm
      exact heapGet _ _ _
  refine ⟨layer, ?_⟩
  obtain ⟨rl, rp⟩ := merkleHeap256 roots _ sz
  refine merkleFrontier256 _ _ rp hp d 1 1 (by decide) (by decide) (Nat.le_refl _) ?_ ?_
  · exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hd)
  · intro j hj
    rw [Nat.one_mul]
    exact (rl j hj).trans (layer j hj)

theorem merkleSubtreeRoots256_witness :
    let xs := #[zeroHash256, ⟨1,2,3,4⟩, ⟨5,6,7,8⟩, ⟨9,10,11,12⟩]
    (buildMerkleTree256 (merkleSubtreeRoots256 xs 2 1)).root = (buildMerkleTree256 xs).root :=
  (buildMerkleTree256_subtrees_indep _ 2 1 rfl (by decide)).2

/-- The actual optimizers, packaged against the shared contract. -/
@[expose] def auroraLoopOptSimdMimdContract : LockedLoopOptSimdMimdContract where
  fusedFoldAndGruen := fusedFoldAndGruen
  verticalFoldGruenFuse_eq := verticalFoldGruenFuse_eq
  horizontalDisjointJam_eq := horizontalDisjointJam_eq
  hoistPreheaderGuard_eq := hoistPreheaderGuard_eq
  soa3DotSimd4 := soa3DotSimd4
  soa3DotSimd4_eq := soa3DotSimd4_eq
  soa3FoldLayerSimd4 := soa3FoldLayerSimd4
  soa3FoldLayerSimd4_eq := soa3FoldLayerSimd4_eq
  keccakLeafHash256x4 := keccakLeafHash256x4
  keccakLeafHash256x4_eq := keccakLeafHash256x4_eq
  parMimdTileReduce := parMimdTileReduce
  parMimdTileReduce_eq := parMimdTileReduce_eq


/-- With one weight per output row, the first fused sum is exactly the
packed dot product against the independently vectorized layer. -/
theorem fusedFoldGruen_dot (c : LockedLoopOptSimdMimdContract)
    (t weights : SoA3GF192) (r : GF192Word) (o : Nat → GF192Word)
    (hw : soa3Size t / 2 ≤ soa3Size weights) :
    (c.fusedFoldAndGruen t r (soa3Get weights) o).2.1 =
      c.soa3DotSimd4 weights (c.soa3FoldLayerSimd4 t r) := by
  rw [c.verticalFoldGruenFuse_eq, c.soa3DotSimd4_eq, c.soa3FoldLayerSimd4_eq, soa3Dot_eq,
    Nat.min_eq_right (by rwa [soa3FoldLayer_size]), ← List.range_eq_range']
  dsimp only [unfusedFoldThenGruen]
  symm
  apply List.foldl_hom Prod.fst (init := (gf192Zero,gf192Zero))
  intro s i
  rfl

/-- Commit batches in lane order. No padding leaves are inserted: the
flat heap applies its own power-of-two prefix convention. -/
@[expose] def commitLeafPackets (c : LockedLoopOptSimdMimdContract)
    (packs : List (Vec4 (Array UInt64))) : ExecMerkleTree256 :=
  let leaves := packs.foldl (fun (acc : Array Hash256) packet =>
    let h := c.keccakLeafHash256x4 packet
    (((acc.push h.l0).push h.l1).push h.l2).push h.l3) #[]
  buildMerkleTree256 leaves

theorem commitLeafPackets_eq (c : LockedLoopOptSimdMimdContract)
    (packs : List (Vec4 (Array UInt64))) :
    commitLeafPackets c packs = buildMerkleTree256
      ((packs.flatMap fun x => [x.l0,x.l1,x.l2,x.l3]).map keccakLeafHash256).toArray := by
  unfold commitLeafPackets
  apply congrArg buildMerkleTree256
  apply Array.toList_inj.mp
  simp only [c.keccakLeafHash256x4_eq]
  suffices ∀ a : Array Hash256, (packs.foldl (fun (u : Array Hash256) x =>
        (((u.push (keccakLeafHash256 x.l0)).push (keccakLeafHash256 x.l1)).push
          (keccakLeafHash256 x.l2)).push (keccakLeafHash256 x.l3)) a).toList =
      a.toList ++ (packs.flatMap fun x => [x.l0,x.l1,x.l2,x.l3]).map keccakLeafHash256 by
    simpa only [Array.toList_empty, List.nil_append] using this #[]
  intro a
  induction packs generalizing a with
  | nil => simp only [List.foldl_nil, List.flatMap_nil, List.map_nil, List.append_nil]
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, List.flatMap_cons, List.map_cons,
      Array.toList_push, List.append_assoc, List.cons_append, List.nil_append]

/-- Exclusive capability paths supply write disjointness even when both
views also contain shared sensory resources. -/
theorem splitView_jam {V : Type} {Δ l r : UmemView} (sp : SplitView Δ l r)
    (f g : LoggedWriter NibPath V)
    (left : ∀ p, f.owns p = true → guardedExclAt p l ≠ none)
    (right : ∀ p, g.owns p = true → guardedExclAt p r ≠ none)
    (hf : f.avoids g) (hg : g.avoids f) (n : Nat) (s : NibPath → V) :
    iterRange n g.step (iterRange n f.step s) =
      iterRange n (fun i t => g.step i (f.step i t)) s := by
  apply auroraLoopOptSimdMimdContract.horizontalDisjointJam_eq
  apply disjointKeys_steps_commute f g _ hf hg
  intro p hp
  cases he : g.owns p with
  | false => rfl
  | true =>
    have part := splitView_exclAt_partition p sp
    split at part
    · exact (left p hp part.1).elim
    · rcases part with h | h
      · exact (right p he h.2).elim
      · exact (left p hp h.1).elim

/-- Both writers do useful work on different resources of a single split. -/
theorem splitView_jam_witness :
    let put := fun i : Nib => (⟨fun p => decide (p = [i]),
      fun j _ => ⟨.ret (j+1)⟩⟩ : LoggedWriter NibPath Nat)
    let f := (put 0).step
    let g := (put 1).step
    let s := fun _ : NibPath => 0
    iterRange 3 g (iterRange 3 f s) = iterRange 3 (fun i t => g i (f i t)) s := by
  intro put f g s
  let slot := fun i : Nib => UmemView.capNode 0 0 0 fun j =>
    if j = i then .exclLeaf (.reuseCredit (i.val+1)) else .hole
  have split : ∃ v, SplitView v (slot 0) (slot 1) := ⟨_, rfl⟩
  obtain ⟨v,hv⟩ := split
  apply splitView_jam hv (put 0) (put 1)
  · intro p hp
    have e : p = [0] := of_decide_eq_true hp
    subst p
    decide
  · intro p hp
    have e : p = [1] := of_decide_eq_true hp
    subst p
    decide
  · intro _ _ _ _ _ hp; cases hp
  · intro _ _ _ _ _ hp; cases hp

end Aurora.Exec.LoopOpt
end
