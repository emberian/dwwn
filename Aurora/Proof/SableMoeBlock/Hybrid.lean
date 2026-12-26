module
/- Released under the GNU Affero General Public License v3.0. -/

public import Aurora.Proof.SableMoeBlock.Arithmetic
public import Aurora.Proof.SableMoeBlock.Lookup
public import Aurora.Proof.OcpMxfp4AndTopK
public import Aurora.Proof.SableMoeBlock.Linear
public import Aurora.Proof.SableMoeBlock.Delta

/-!
One decoder step. The same computation collects projection demands and
tagged reads for both the clear evaluator and the proof checker. Matrices
are selected by their preprocessed roots. The verifier has no matrix store.
All scalar values between projections are centered fixed-point integers.
-/

public section
namespace Aurora.Proof.SableMoeBlock
open Aurora.Prelude Aurora.Core.Syntax Aurora.Proof.OcpMxfp4AndTopK

abbrev Channels (n : Nat) := Fin n → Int
abbrev FieldVec (n : Nat) := Fin n → Fp61

structure ProjectionDemand where
  rows : Nat
  cols : Nat
  root : Digest384
  x : FieldVec cols
  y : FieldVec rows

structure HybridTrace (α : Type) where
  value : α
  products : List ProjectionDemand := []
  reads : List SableTaggedRow := []

namespace HybridTrace
variable {α β : Type}
@[expose] def next (a : HybridTrace α) (f : α → HybridTrace β) : HybridTrace β :=
  let b := f a.value
  ⟨b.value, a.products ++ b.products, a.reads ++ b.reads⟩

instance : Bind HybridTrace := ⟨next⟩
instance : Pure HybridTrace := ⟨fun a => { value := a }⟩

@[expose] def collect (f : α → HybridTrace β) : List α → HybridTrace (List β)
  | [] => pure []
  | i :: is => do
    let x ← f i
    let xs ← collect f is
    pure (x :: xs)

/-- Accumulate each trace in reverse order, visiting only the new chunk on
each step. Reverse all three lists once at the end of the collection. -/
@[expose, inline] def collectFast (f : α → HybridTrace β) (xs : List α) :
    HybridTrace (List β) :=
  go xs [] [] []
where
  @[specialize] go : List α → List β → List ProjectionDemand → List SableTaggedRow →
      HybridTrace (List β)
    | [], vs, ps, rs => ⟨vs.reverse, ps.reverse, rs.reverse⟩
    | x :: rest, vs, ps, rs =>
      let t := f x
      go rest (t.value :: vs) (t.products.reverseAux ps) (t.reads.reverseAux rs)

@[csimp] theorem collect_csimp : @collect = @collectFast := by
  funext α β f xs
  have go (ys : List α) (vs : List β) (ps : List ProjectionDemand) (rs : List SableTaggedRow) :
      collectFast.go f ys vs ps rs =
        ⟨vs.reverse ++ (collect f ys).value, ps.reverse ++ (collect f ys).products,
          rs.reverse ++ (collect f ys).reads⟩ := by
    induction ys generalizing vs ps rs with
    | nil =>
      change _ = HybridTrace.mk (vs.reverse ++ []) (ps.reverse ++ []) (rs.reverse ++ [])
      simp only [collectFast.go, List.append_nil]
    | cons y ys ih =>
      rw [collectFast.go, ih]
      change _ = HybridTrace.mk (vs.reverse ++ (f y).value :: (collect f ys).value)
        (ps.reverse ++ ((f y).products ++ ((collect f ys).products ++ [])))
        (rs.reverse ++ ((f y).reads ++ ((collect f ys).reads ++ [])))
      simp only [List.reverse_cons, List.reverseAux_eq, List.reverse_append,
        List.reverse_reverse, List.append_assoc, List.append_nil, List.cons_append, List.nil_append]
  exact (go xs [] [] []).symm

end HybridTrace

structure HybridSource where
  project : (m n : Nat) → Digest384 → FieldVec n → FieldVec m
  unary : Fin 8 → Int → Int

structure MxLayer where
  root : Digest384
  shift : Nat
  /-- Public denominator alignment. Choose at least 128 minus the minimum
  scale byte. Preprocessing bounds the aligned integer MAC in the
  centered interval when interpreting the field computation over ℤ. -/
  alignBits : Nat := 0

@[expose] def MxLayer.round (l : MxLayer) (y : Fp61) : Int :=
  shiftRound (fromFp61Signed (Fp61.mul (Fp61.ofNat (2^l.alignBits)) y))
    (l.alignBits + l.shift)

theorem MxLayer.round_exact (l : MxLayer) (y : Fp61) (acc : Int)
    (aligned : Fp61.mul (Fp61.ofNat (2^l.alignBits)) y = toFp61Signed acc)
    (small : 2 * acc.natAbs < fp61Mod) :
    l.round y = shiftRound acc (l.alignBits + l.shift) := by
  rw [round, aligned, fromFp61Signed_exact small]

structure GatedExpert where
  gate : MxLayer
  up : MxLayer
  down : MxLayer
  productShift : Nat

structure QsaSelection where
  scores : Array Int
  mask : Array Bool
  pivot : Option Nat

structure QueryHead (n : Nat) where
  query : MxLayer
  gate : MxLayer
  gain : Channels n

/-- Each group projects K,V just once. Iteration over its queries implements
repeat_kv without expanding the cache. Past keys have already been rotated. -/
structure KeyGroup (n : Nat) where
  key : MxLayer
  value : MxLayer
  gain : Channels n
  past : List (Channels n × Channels n)
  selection : Option QsaSelection
  heads : List (QueryHead n)

structure HybridSpec (d h e n : Nat) where
  normBits : Nat
  normShift : Nat
  inputGain : Channels d
  mlpGain : Channels d
  rotaryPairs : Nat
  cosQ15 : Channels (n / 2)
  sinQ15 : Channels (n / 2)
  scoreShift : Nat
  groups : List (KeyGroup n)
  output : MxLayer
  router : MxLayer
  topK : Nat
  expert : Fin e → GatedExpert
  shared : GatedExpert
  sharedGate : MxLayer

variable {d h e n m : Nat}

@[expose] def HybridSource.linear (s : HybridSource) (rows : Nat) (l : MxLayer)
    (x : Channels m) : HybridTrace (Channels rows) :=
  let a := materializeVec (toFp61Signed ∘ x)
  let y := materializeVec (s.project rows m l.root a)
  ⟨materializeVec (fun i => l.round (y i)),
    [⟨rows, m, l.root, a, y⟩], []⟩

@[expose] def HybridSource.lookup (s : HybridSource) (tag : Fin 8) (x : Int) :
    HybridTrace Int :=
  let y := s.unary tag x
  ⟨y, [], [⟨tag, x, y, 0, 0, 0, 0⟩]⟩

@[expose] def HybridSource.activate (s : HybridSource) (tag : Fin 8) (x : Channels n) :
    HybridTrace (Channels n) := do
  let ys ← HybridTrace.collect (fun i => s.lookup tag (x i)) (List.finRange n)
  let a := ys.toArray
  pure fun i => a.getD i.val 0

/-- Rotate the two halves of the leading rotary slice, leaving the tail
unchanged. The same tables are used for Q and the newly appended K. -/
@[expose] def HybridSpec.rope (p : HybridSpec d h e n) (x : Channels n) : Channels n :=
  let r := min p.rotaryPairs (n / 2)
  materializeVec fun i =>
    if hi : i.val < r + r then
      let j := if i.val < r then i.val else i.val - r
      have hj : j < r := by unfold j; split <;> omega
      have hr : r ≤ n / 2 := Nat.min_le_right _ _
      let k : Fin (n / 2) := ⟨j, by omega⟩
      let a := x ⟨j, by omega⟩
      let b := x ⟨j + r, by omega⟩
      shiftRound (if i.val < r then a * p.cosQ15 k - b * p.sinQ15 k
        else b * p.cosQ15 k + a * p.sinQ15 k) 15
    else x i

@[expose] def KeyGroup.valid (g : KeyGroup n) : Bool :=
  !g.heads.isEmpty && match g.selection with
    | none => true
    | some a => checkQsaGroups (g.past.length + 1) a.scores a.mask a.pivot

@[expose] def KeyGroup.cache (g : KeyGroup n) (k v : Channels n) :=
  let kv := g.past ++ [(k,v)]
  let len := kv.length
  match g.selection with
  | none => kv
  | some a => (kv.zipIdx.filter fun (z : (Channels n × Channels n) × Nat) => qsaKeepsKey len a.mask z.2).map Prod.fst

@[expose] def HybridSource.weighted (s : HybridSource) (tag : Fin 8)
    (slots : List (Int × Channels n)) : HybridTrace (Channels n) := do
  let peak := slots.foldl (fun a b => max a b.1) ((slots.head?.map Prod.fst).getD 0)
  let ws ← HybridTrace.collect (fun z => s.lookup tag (peak - z.1)) slots
  let rows := ws.zip slots
  let den := ws.foldl (· + ·) 0
  pure (materializeVec fun i =>
    roundDiv (rows.foldl (fun t z => t + z.1 * z.2.2 i) 0) den)

@[expose] def HybridSpec.norm (p : HybridSpec d h e n) (x g : Channels m) :=
  materializeVec (rmsNorm p.normBits p.normShift x g)

@[expose] def HybridSpec.group (p : HybridSpec d h e n) (s : HybridSource)
    (u : Channels d) (g : KeyGroup n) : HybridTrace (List (Channels n)) := do
  let k ← s.linear n g.key u
  let v ← s.linear n g.value u
  let kv := g.cache (p.rope (p.norm k g.gain)) v
  HybridTrace.collect (fun head => do
    let q ← s.linear n head.query u
    let gate ← s.linear n head.gate u
    let rq := p.rope (p.norm q head.gain)
    let a ← s.weighted 2 (kv.map fun z => (shiftRound (sableDot rq z.1) p.scoreShift, z.2))
    let sig ← s.activate 4 gate
    pure (materializeVec fun i => shiftRound (a i * sig i) 15)) g.heads

@[expose] def HybridSpec.finishAttention (p : HybridSpec d h e n) (s : HybridSource)
    (x a : Channels d) : HybridTrace (Channels d) := do
  let y ← s.linear d p.output a
  pure (materializeVec fun i => x i + y i)


@[expose] def HybridSpec.gqa (p : HybridSpec d h e n) (s : HybridSource)
    (x : Channels d) : HybridTrace (Channels d) := do
  let heads ← HybridTrace.collect (p.group s (p.norm x p.inputGain)) p.groups
  let flat := (heads.flatten.flatMap fun a => List.ofFn a).toArray
  p.finishAttention s x (fun i : Fin d => flat.getD i.val 0)

@[expose] def HybridSpec.expertOut (_p : HybridSpec d h e n) (s : HybridSource)
    (u : Channels d) (w : GatedExpert) : HybridTrace (Channels d) := do
  let g ← s.linear h w.gate u
  let a ← s.linear h w.up u
  let silu ← s.activate 1 g
  s.linear d w.down (materializeVec fun i : Fin h => shiftRound (silu i * a i) w.productShift)

@[expose] def HybridSpec.moe (p : HybridSpec d h e n) (s : HybridSource)
    (x : Channels d) : HybridTrace (Channels d) := do
  let u := p.norm x p.mlpGain
  let z ← s.linear e p.router u
  let mask := stableTopK (Array.ofFn z) p.topK
  let ids := (List.finRange e).filter fun i => mask.getD i.val false
  let slots ← HybridTrace.collect (fun i => do
    let y ← p.expertOut s u (p.expert i)
    pure (z i, y)) ids
  let routed ← s.weighted 3 slots
  let shared ← p.expertOut s u p.shared
  let gate ← s.linear 1 p.sharedGate u
  let sig ← s.lookup 4 (gate 0)
  pure (materializeVec fun i => x i + routed i + shiftRound (shared i * sig) 15)

/- The proof is local to the demands actually made, including only the
active experts. The clear source is independent of the supplied trace. -/
namespace HybridTrace
variable {α β : Type} (ref trial : HybridSource)

@[expose] def Valid (a : HybridTrace α) : Prop :=
  (∀ z ∈ a.products, z.y = materializeVec (ref.project z.rows z.cols z.root z.x)) ∧
  (∀ r ∈ a.reads, r.col2 = ref.unary r.tag r.col1)

@[expose] def Agrees (a b : HybridTrace α) : Prop := Valid ref a → a.value = b.value

private theorem pure_eq (x : α) : Agrees ref (pure x) (pure x) := fun _ => rfl

theorem bind_eq {a b : HybridTrace α} {f g : α → HybridTrace β}
    (h : Agrees ref a b) (k : ∀ x, Agrees ref (f x) (g x)) :
    Agrees ref (a >>= f) (b >>= g) := by
  intro v
  change Valid ref (next a f) at v
  simp only [Valid, next, List.forall_mem_append] at v
  change (f a.value).value = (g b.value).value
  rw [← h ⟨v.1.1, v.2.1⟩]
  exact k _ ⟨v.1.2, v.2.2⟩

private theorem collect_eq {f g : α → HybridTrace β} {xs : List α}
    (k : ∀ x, Agrees ref (f x) (g x)) : Agrees ref (collect f xs) (collect g xs) := by
  induction xs with
  | nil => exact pure_eq ref []
  | cons x xs ih =>
    rw [collect, collect]
    exact bind_eq ref (k x) (fun _ => bind_eq ref ih (fun _ => pure_eq ref _))

private theorem linear_eq (l : MxLayer) (x : Channels m) :
    Agrees ref (trial.linear n l x) (ref.linear n l x) := by
  intro h
  have hy := h.1 _ List.mem_cons_self
  exact congrArg (fun y : FieldVec n =>
    materializeVec fun i => l.round (y i)) hy

private theorem lookup_eq (t : Fin 8) (x : Int) :
    Agrees ref (trial.lookup t x) (ref.lookup t x) := fun h => h.2 _ List.mem_cons_self

private theorem activate_eq (t : Fin 8) (x : Channels n) :
    Agrees ref (trial.activate t x) (ref.activate t x) := by
  unfold HybridSource.activate
  exact bind_eq ref (collect_eq ref fun _ => lookup_eq ref trial _ _) (fun _ => pure_eq ref _)

private theorem weighted_eq (t : Fin 8) (xs : List (Int × Channels n)) :
    Agrees ref (trial.weighted t xs) (ref.weighted t xs) := by
  unfold HybridSource.weighted
  exact bind_eq ref (collect_eq ref fun _ => lookup_eq ref trial _ _) (fun _ => pure_eq ref _)

variable (p : HybridSpec d h e n)

theorem finish_eq (x a : Channels d) :
    Agrees ref (p.finishAttention trial x a) (p.finishAttention ref x a) := by
  unfold HybridSpec.finishAttention
  exact bind_eq ref (linear_eq ref trial _ _) (fun _ => pure_eq ref _)

private theorem group_eq (u : Channels d) (g : KeyGroup n) :
    Agrees ref (p.group trial u g) (p.group ref u g) := by
  unfold HybridSpec.group
  apply bind_eq ref (linear_eq ref trial _ _)
  intro k
  apply bind_eq ref (linear_eq ref trial _ _)
  intro v
  apply collect_eq
  intro head
  apply bind_eq ref (linear_eq ref trial _ _)
  intro q
  apply bind_eq ref (linear_eq ref trial _ _)
  intro gate
  apply bind_eq ref (weighted_eq ref trial _ _)
  intro a
  exact bind_eq ref (activate_eq ref trial _ _) (fun _ => pure_eq ref _)

theorem gqa_eq (x : Channels d) :
    Agrees ref (p.gqa trial x) (p.gqa ref x) := by
  unfold HybridSpec.gqa
  exact bind_eq ref (collect_eq ref (group_eq ref trial p _)) (fun _ => finish_eq ref trial p _ _)

private theorem expert_eq (u : Channels d) (w : GatedExpert) :
    Agrees ref (p.expertOut trial u w) (p.expertOut ref u w) := by
  unfold HybridSpec.expertOut
  apply bind_eq ref (linear_eq ref trial _ _)
  intro g
  apply bind_eq ref (linear_eq ref trial _ _)
  intro a
  exact bind_eq ref (activate_eq ref trial _ _) (fun _ => linear_eq ref trial _ _)

theorem moe_eq (x : Channels d) :
    Agrees ref (p.moe trial x) (p.moe ref x) := by
  unfold HybridSpec.moe
  apply bind_eq ref (linear_eq ref trial _ _)
  intro z
  apply bind_eq
  · apply collect_eq
    intro i
    exact bind_eq ref (expert_eq ref trial p _ _) (fun _ => pure_eq ref _)
  intro slots
  apply bind_eq ref (weighted_eq ref trial _ _)
  intro routed
  apply bind_eq ref (expert_eq ref trial p _ _)
  intro shared
  apply bind_eq ref (linear_eq ref trial _ _)
  intro gate
  exact bind_eq ref (lookup_eq ref trial _ _) (fun _ => pure_eq ref _)

end HybridTrace
/-- A genuine nonlinear read, complete with a query obligation. -/
theorem hybridLookup_witness :
    let src : HybridSource := ⟨fun _ _ _ _ _ => Fp61.zero, fun _ x => x*x⟩
    HybridTrace.Agrees src (src.lookup 1 3) (src.lookup 1 3) ∧
      (src.lookup 1 3).reads = [⟨1,3,9,0,0,0,0⟩] :=
  ⟨fun _ => rfl, rfl⟩

namespace HybridProof
open Aurora.Proof.ProvableCircuit

@[expose] def queryWords (qs : List SableTaggedRow) : List UInt64 :=
  qs.flatMap fun r => [UInt64.ofNat r.tag.val, UInt64.ofNat (toFp61Signed r.col1).val,
    UInt64.ofNat (toFp61Signed r.col2).val]

@[expose] def decodeQueries : List UInt64 → List SableTaggedRow
  | t :: x :: y :: rest =>
    ⟨⟨t.toNat % 8, Nat.mod_lt _ (by decide)⟩, fromFp61Signed (Fp61.ofNat x.toNat),
      fromFp61Signed (Fp61.ofNat y.toNat), 0,0,0,0⟩ :: decodeQueries rest
  | _ => []

private theorem decode_field (x : Fp61) :
    Fp61.ofNat (UInt64.ofNat x.val).toNat = x := by
  apply ModRing.mk_eq
  have h : x.val < 2^64 := Nat.lt_trans x.lt (by decide)
  change (UInt64.ofNat x.val).toNat % fp61Mod = x.val
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt x.lt]

@[expose] def unaryColumns (r : SableTaggedRow) : SableTaggedRow :=
  ⟨r.tag, r.col1, r.col2, 0,0,0,0⟩

theorem queryWords_exact (qs : List SableTaggedRow)
    (small : ∀ r ∈ qs, fitsFp61 r.col1 = true ∧ fitsFp61 r.col2 = true) :
    decodeQueries (queryWords qs) = qs.map unaryColumns := by
  induction qs with
  | nil => rfl
  | cons r rs ih =>
    have h := small r List.mem_cons_self
    have ht : r.tag.val < 2^64 := Nat.lt_trans r.tag.isLt (by decide)
    have tag : (⟨(UInt64.ofNat r.tag.val).toNat % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = r.tag :=
      Fin.ext (by simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt r.tag.isLt])
    rw [queryWords, List.flatMap_cons, List.cons_append, List.cons_append, List.cons_append,
      List.nil_append, decodeQueries, decode_field, decode_field, fromFp61Signed_exact
        (of_decide_eq_true h.1), fromFp61Signed_exact (of_decide_eq_true h.2),
      tag]
    exact congrArg (List.cons (unaryColumns r)) (ih (fun w hw => small w (List.mem_cons_of_mem _ hw)))

/-- The query oracle uses low-bit-first order. Pad with a repeated row and
include the copies in the multiplicity polynomial. -/
@[expose] def queryTable (bits : Nat) (ws : List UInt64) (i : Fin bits → Bool) :=
  let qs := decodeQueries ws
  qs.getD (cubeIndex i) (qs.headD ⟨0,0,0,0,0,0,0⟩)

theorem padded_covers (qs : List SableTaggedRow)
    (small : ∀ r ∈ qs, fitsFp61 r.col1 = true ∧ fitsFp61 r.col2 = true)
    (r : SableTaggedRow) (hr : r ∈ qs) :
    ∃ i, queryTable (circuitDepth qs.length) (queryWords qs) i = unaryColumns r := by
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hr
  obtain ⟨i,hi⟩ := cubeIndex_surjective j (Nat.lt_of_lt_of_le hj (circuitDepth_fits _))
  exact ⟨i, by simp [queryTable, hi, List.getD, hj, queryWords_exact qs small]⟩

end HybridProof
variable {a : Nat}

structure HybridStatement (d h e a : Nat) where
  layer : HybridSpec d h e a
  contextRoot : Digest384
  tableRoot : Digest384
  tableBits : Nat
  recurrent : Option (DeltaInput d)

/-- Neither weight tensors nor the source table are verifier inputs. -/
structure HybridOpenings where
  weight : MxOracle
  lookup : LogUpOracle
  pad : {n : Nat} → Digest384 → FieldVec n → Fp61
  /-- Prior state and next virtual state are named by the context and
  residual transcript. No intermediate matrix is committed. -/
  previous : {n : Nat} → Digest384 → FieldVec n → FieldVec n → Fp61
  successor : {n : Nat} → Digest384 → FieldVec n → FieldVec n → Fp61

structure HybridProof (d : Nat) where
  values : HybridSource
  projection : ProjectionDemand → MxLinearProof
  multRoot : Digest384
  fractions : LogUpProof
  padRoot : Digest384
  maskedDelta : FieldVec d
  readout : FieldVec d

namespace HybridStatement

variable (s : HybridStatement d h e a)

@[expose] def run (src : HybridSource) (x : Channels d) (y : FieldVec d) :
    HybridTrace (Channels d) :=
  let att := match s.recurrent with
    | none => s.layer.gqa src x
    | some _ => s.layer.finishAttention src x (fromFp61Signed ∘ y)
  att >>= s.layer.moe src

theorem run_eq (ref trial : HybridSource) (x : Channels d) (y : FieldVec d) :
    HybridTrace.Agrees ref (s.run trial x y) (s.run ref x y) := by
  unfold run
  apply HybridTrace.bind_eq
  · cases s.recurrent
    · exact HybridTrace.gqa_eq ref trial _ _
    · exact HybridTrace.finish_eq ref trial _ _ _
  · exact HybridTrace.moe_eq ref trial s.layer

@[expose] def shape : Bool :=
  decide (0 < d ∧ 0 < h ∧ 0 < s.layer.topK ∧ s.layer.topK ≤ e) &&
  match s.recurrent with
  | some _ => true
  | none => s.layer.groups.all KeyGroup.valid &&
    decide (0 < a ∧ s.layer.rotaryPairs ≤ a / 2 ∧
      (s.layer.groups.map (fun g => g.heads.length)).sum * a = d)

end HybridStatement

end Aurora.Proof.SableMoeBlock
end
