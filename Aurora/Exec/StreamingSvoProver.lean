module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.SplitEqSvoSumcheck
public import Aurora.Proof.OcpMxfp4AndTopK
public import Aurora.Exec.FieldsSoA.Fp61

/-!
# Streaming E2M1 prover

Weights and challenges are supplied in chronological order. Each round
consumes one pair, but the message depends only on weights and *previous*
challenges. The optional second table is an independent multilinear factor.
-/
public section
namespace Aurora.Exec.StreamingSvoProver

open Aurora.Prelude Aurora.Proof.SplitEqSvoSumcheck
open Aurora.Core.Syntax Aurora.Exec.FieldsSoA
open Aurora.Proof.OcpMxfp4AndTopK Aurora.Proof.JaggedLayout

variable {R : Type} (C : CommRingModel R)

structure Transcript (R : Type) where
  messages : List (RoundPoly R)
  claim : R
  deriving Repr, DecidableEq

@[expose] def tab (m : Nat) (f : Nat → R) : Array R :=
  Array.ofFn (fun i : Fin (2 ^ m) => f i.val)

@[inline, expose] def readTable (a : Array R) (i : Nat) : R := a.getD i C.zero

theorem read_tab (m : Nat) (f : Nat → R) (i : Nat) (hi : i < 2 ^ m) :
    readTable C (tab m f) i = f i := by
  simp [tab, readTable, Array.getD, hi]

@[expose] def denseFold (m : Nat) (c : R) (a : Array R) : Array R :=
  tab m (fun i => interpolate C c (readTable C a (2*i)) (readTable C a (2*i+1)))

theorem denseFold_bound (m : Nat) (cs : List R) (c : R) (f : Nat → R) :
    denseFold C m c (tab (m+1) (bound C cs f)) = tab m (bound C (cs ++ [c]) f) := by
  apply Array.ext
  · simp only [denseFold, tab, Array.size_ofFn]
  intro i hi _
  have h : i < 2 ^ m := by simpa only [denseFold, tab, Array.size_ofFn] using hi
  have a : 2*i < 2 ^ (m+1) := by rw [Nat.pow_succ]; omega
  have b : 2*i+1 < 2 ^ (m+1) := by rw [Nat.pow_succ]; omega
  simp only [denseFold, tab, Array.getElem_ofFn, bound_snoc]
  exact congr (congrArg (interpolate C c) (read_tab C _ _ _ a)) (read_tab C _ _ _ b)

@[inline, expose] def advanceGain (gain w c : R) : R :=
  C.mul gain (interpolate C c (C.eq1 w false) w)

@[inline, expose] def prepend (g : RoundPoly R) (tr : Transcript R) : Transcript R :=
  ⟨g :: tr.messages, tr.claim⟩

/-- Dense prover. Each array contains evaluations, so the step uses
`even + c*(odd-even)`, including in the product case. -/
@[expose] def denseLoop :
    List (R × R) → R → Array R → Option (Array R) → List (RoundPoly R) → Transcript R
  | [], gain, q, x, out =>
    let z := C.mul gain (readTable C q 0)
    ⟨out.reverse, match x with | none => z | some a => C.mul z (readTable C a 0)⟩
  | (w,c) :: rest, gain, q, x, out =>
    let ws := rest.map Prod.fst
    let g := roundPolyMaterialized C gain w ws (readTable C q) (x.map (readTable C))
    let step := denseFold C rest.length c
    denseLoop rest (advanceGain C gain w c) (step q) (x.map step) (g :: out)

@[expose] def dense (rs : List (R × R)) (gain : R) (q : Array R) (x : Option (Array R)) :=
  denseLoop C rs gain q x []

private theorem denseLoop_snoc (rs : List (R × R)) (gain : R) (q : Array R)
    (x : Option (Array R)) (out : List (RoundPoly R)) (g : RoundPoly R) :
    denseLoop C rs gain q x (out ++ [g]) = prepend g (denseLoop C rs gain q x out) := by
  induction rs generalizing gain q x out with
  | nil => simp only [denseLoop, List.reverse_append, List.reverse_singleton, List.singleton_append,
      prepend]
  | cons p rs ih =>
    obtain ⟨w,c⟩ := p
    simp only [denseLoop]
    exact ih _ _ _ (_ :: out)

theorem dense_cons (w c gain : R) (rs : List (R × R)) (q : Array R) (x : Option (Array R)) :
    dense C ((w,c) :: rs) gain q x =
      prepend (roundPolyMaterialized C gain w (rs.map Prod.fst) (readTable C q) (x.map (readTable C)))
        (dense C rs (advanceGain C gain w c) (denseFold C rs.length c q)
          (x.map (denseFold C rs.length c))) := by
  unfold dense
  rw [denseLoop]
  exact denseLoop_snoc C rs _ _ _ [] _

/-- Initial expansion of Q in the reference prover. -/
@[expose] def naive (rounds : List (R × R)) (d : Nat → Fin 16)
    (x : Option (Nat → R)) : Transcript R :=
  dense C rounds C.one (tab rounds.length (decodeE2M1 C ∘ d)) (x.map (tab rounds.length))

/-- Re-evaluate an optional second input from its original values. No
pointwise multiplication is performed before binding the two inputs. -/
@[expose] def replayWith (weights : Array R) (k : Nat) (x : Nat → R) (s : Nat) : R :=
  reduceN C k (fun i => C.mul (weights.getD i C.zero) (x (s*k+i)))

@[expose] def replay (cs : List R) : (Nat → R) → Nat → R :=
  replayWith C (eqTable C cs) (2 ^ cs.length)

theorem replay_eq (cs : List R) : replay C cs = bound C cs := by
  funext f s
  unfold replay replayWith bound
  simp only [reduceN_eq]
  apply Aurora.Proof.JaggedLayout.sumRange_congr C
  intro i hi
  rw [eqTable_get C cs _ hi]

/-- Switch directly to the dense prover without allocating an intermediate
Q array at any earlier level. -/
@[expose] def resumeWith (kernel : BlockKernel R) (rounds : List (R × R)) (gain : R) (cs : List R)
    (d : Nat → Fin 16) (x : Option (Nat → R)) : Transcript R :=
  dense C rounds gain (continuationWith C kernel rounds.length cs d)
    (x.map fun f => tab rounds.length (replayWith C (eqTable C cs) (2 ^ cs.length) f))

@[expose] def resumeDense (rounds : List (R × R)) (gain : R) (cs : List R)
    (d : Nat → Fin 16) (x : Option (Nat → R)) : Transcript R :=
  resumeWith C (blockAt C) rounds gain cs d x

@[expose] def finish (out : List (RoundPoly R)) (tr : Transcript R) : Transcript R :=
  ⟨out.reverseAux tr.messages, tr.claim⟩

/-- The round implementation controls the order of contractions. With
per-block scales the prefix must be bound before the suffix reduction. -/
abbrev EmitRound (R : Type) :=
  R → R → Array R → Nat → List R → List R → (Nat → Fin 16) → Option (Nat → R) → RoundPoly R

@[expose] def streamingWith (kernel : BlockKernel R) (emit : EmitRound R) (d : Nat → Fin 16) (x : Option (Nat → R)) :
    Nat → List (R × R) → R → List R → List (RoundPoly R) → Transcript R
  | 0, rest, gain, past, out => finish out (resumeWith C kernel rest gain past.reverse d x)
  | _+1, [], gain, past, out => finish out (resumeWith C kernel [] gain past.reverse d x)
  | k+1, (w,c) :: rest, gain, past, out =>
    let ws := rest.map Prod.fst
    let n := (ws.length + 1) / 2
    let p := reversedTable C past
    let other := x.map (replayWith C p p.size)
    let g := emit gain w p p.size (ws.drop n) (ws.take n) d other
    streamingWith kernel emit d x k rest (advanceGain C gain w c) (c :: past) (g :: out)

@[expose] def streamingLoop (kernel : BlockKernel R) (d : Nat → Fin 16) (x : Option (Nat → R)) :=
  streamingWith C kernel (packedRoundWith C kernel) d x

@[expose] def streaming (d : Nat → Fin 16) (x : Option (Nat → R))
    (k : Nat) (rs : List (R × R)) (gain : R) (cs : List R) : Transcript R :=
  streamingLoop C (blockAt C) d x k rs gain cs.reverse []

private theorem resumeDense_eq (rs : List (R × R)) (gain : R) (cs : List R)
    (d : Nat → Fin 16) (x : Option (Nat → R)) :
    resumeDense C rs gain cs d x =
      dense C rs gain (tab rs.length (bound C cs (decodeE2M1 C ∘ d)))
        (x.map fun f => tab rs.length (bound C cs f)) := by
  change dense C rs gain (continuation C rs.length cs d)
    (x.map fun f => tab rs.length (replayWith C (eqTable C cs) (2 ^ cs.length) f)) = _
  rw [continuation_eq]
  have he := replay_eq C cs
  unfold replay at he
  simp only [he, tab]

@[expose] def denseFrom (rs : List (R × R)) (gain : R) (cs : List R)
    (q : Nat → R) (x : Option (Nat → R)) :=
  dense C rs gain (tab rs.length (bound C cs q))
    (x.map fun f => tab rs.length (bound C cs f))

theorem dense_one (w c gain : R) (rs : List (R × R)) (cs : List R)
    (q : Nat → R) (x : Option (Nat → R)) :
    denseFrom C ((w,c) :: rs) gain cs q x =
      prepend (roundPolyMaterialized C gain w (rs.map Prod.fst)
        (bound C cs q) (x.map (bound C cs)))
        (denseFrom C rs (advanceGain C gain w c) (cs ++ [c]) q x) := by
  rw [denseFrom, denseFrom, dense_cons]
  have h (f : Nat → R) (i : Nat) (hi : i < 2 ^ (rs.map Prod.fst).length * 2) :
      readTable C (tab (rs.length+1) f) i = f i := by
    rw [List.length_map] at hi
    exact read_tab C _ _ i (by rwa [Nat.pow_succ])
  cases x with
  | none =>
    simp only [List.length_cons, denseFold_bound, Option.map_none]
    exact congr (congrArg prepend (materialized_congr C gain w _ _ _ none (h _))) rfl
  | some f =>
    simp only [List.length_cons, denseFold_bound, Option.map_some, roundPolyMaterialized]
    refine congr (congrArg prepend (congrArg (withEquality C gain w) ?_)) rfl
    exact productSum_congr C _ _ _ _ _ _ _ (fun _ _ => rfl) (h _) (h _)

theorem streamingWith_eq (kernel : BlockKernel R) (emit : EmitRound R) (d : Nat → Fin 16)
    (q : Nat → R) (x : Option (Nat → R))
    (hk : ∀ cs : List R, kernel (eqTable C cs) (2 ^ cs.length) d = bound C cs q)
    (hemit : ∀ gain w cs l r other,
      emit gain w (eqTable C cs) (2 ^ cs.length) l r d other =
        roundPolyMaterialized C gain w (r ++ l) (bound C cs q) other)
    (k : Nat) (rs : List (R × R)) (gain : R) (past : List R) (out : List (RoundPoly R)) :
    streamingWith C kernel emit d x k rs gain past out =
      finish out (denseFrom C rs gain past.reverse q x) := by
  have h := replay_eq C
  unfold replay at h
  have resume (rs : List (R × R)) (g : R) (cs : List R) :
      resumeWith C kernel rs g cs d x = denseFrom C rs g cs q x := by
    simp only [resumeWith, continuationWith, hk, h, denseFrom, tab]
  induction k generalizing rs gain past out with
  | zero => rw [streamingWith, resume]
  | succ k ih =>
    cases rs with
    | nil => rw [streamingWith, resume]
    | cons p rs =>
      obtain ⟨w,c⟩ := p
      rw [streamingWith, ih, dense_one]
      simp only [reversedTable_eq, eqTable_size, hemit, List.take_append_drop, List.reverse_cons, h]
      rfl

theorem streamingLoop_eq (k : Nat) (rs : List (R × R)) (gain : R) (past : List R)
    (out : List (RoundPoly R)) (d : Nat → Fin 16) (x : Option (Nat → R)) :
    streamingLoop C (blockAt C) d x k rs gain past out = finish out (resumeDense C rs gain past.reverse d x) := by
  rw [streamingLoop, resumeDense_eq]
  exact streamingWith_eq C (blockAt C) (packedRoundWith C (blockAt C)) d (decodeE2M1 C ∘ d) x
    (fun cs => packedAt_eq C cs d)
    (fun gain w cs l r other => splitEqSvo_rounds_eq_materialized C gain w cs l r d other)
    k rs gain past out

theorem streaming_eq (k : Nat) (rs : List (R × R)) (gain : R) (cs : List R)
    (d : Nat → Fin 16) (x : Option (Nat → R)) :
    streaming C d x k rs gain cs = resumeDense C rs gain cs d x := by
  rw [streaming, streamingLoop_eq, List.reverse_reverse]
  rfl

theorem streaming_eq_naive (k : Nat) (rs : List (R × R)) (d : Nat → Fin 16)
    (x : Option (Nat → R)) :
    streaming C d x k rs C.one [] = naive C rs d x := by
  have nil : bound C [] = id := by funext f i; exact bound_nil C f i
  rw [streaming_eq, resumeDense_eq, nil]
  rfl


/-- Direct terminal evaluation. Restrict Q and the optional X separately.
This reference uses the full challenge vector, independently of the cut. -/
@[expose] def terminal (rs : List (R × R)) (gain : R) (cs : List R)
    (q : Nat → R) (x : Option (Nat → R)) : R :=
  let g := rs.foldl (fun a p => advanceGain C a p.1 p.2) gain
  let point := cs ++ rs.map Prod.snd
  let z := C.mul g (bound C point q 0)
  match x with
  | none => z
  | some f => C.mul z (replay C point f 0)

theorem denseFrom_spec (rs : List (R × R)) (gain : R) (cs : List R)
    (q : Nat → R) (x : Option (Nat → R)) :
    (denseFrom C rs gain cs q x).messages.length = rs.length ∧
    (denseFrom C rs gain cs q x).claim = terminal C rs gain cs q x := by
  induction rs generalizing gain cs with
  | nil =>
    cases x <;> simp [denseFrom, dense, denseLoop, terminal, replay_eq, tab, readTable, Array.getD]
  | cons p rs ih =>
    obtain ⟨w,c⟩ := p
    rw [dense_one]
    obtain ⟨hlen, hclaim⟩ := ih (advanceGain C gain w c) (cs ++ [c])
    refine ⟨congrArg Nat.succ hlen, ?_⟩
    simp only [prepend, hclaim, terminal, List.foldl_cons, List.map_cons, List.append_assoc,
      List.singleton_append]

@[expose] def finalValue (rs : List (R × R)) (gain : R) (cs : List R)
    (d : Nat → Fin 16) (x : Option (Nat → R)) : R :=
  terminal C rs gain cs (decodeE2M1 C ∘ d) x

theorem streaming_spec (k : Nat) (rs : List (R × R)) (gain : R) (cs : List R)
    (d : Nat → Fin 16) (x : Option (Nat → R)) :
    (streaming C d x k rs gain cs).messages.length = rs.length ∧
    (streaming C d x k rs gain cs).claim = finalValue C rs gain cs d x := by
  rw [streaming_eq, resumeDense_eq]
  exact denseFrom_spec C rs gain cs (decodeE2M1 C ∘ d) x

/-! ## Canonical machine words

The range proof erases. The underlying operations are FieldsSoA's UInt64
kernels, including in the histogram, equality tables and dense continuation.
-/
abbrev Word := {a : UInt64 // a.toNat < fp61Mod}

namespace Word

@[inline, expose] def ofRaw (x : UInt64) : Word :=
  ⟨x % fp61ModU64, by
    rw [UInt64.toNat_mod, fp61ModU64_toNat]
    exact Nat.mod_lt _ (by decide)⟩

@[inline, expose] def zero : Word := ⟨0, by decide⟩
@[inline, expose] def one : Word := ⟨1, by decide⟩

@[inline, expose] def add (a b : Word) : Word :=
  ⟨fp61AddExec a.val b.val, fp61AddExec_lt _ _ a.property b.property⟩

@[inline, expose] def mul (a b : Word) : Word :=
  ⟨fp61MulExec a.val b.val, (fp61MulExec_eq_syntax _ _ a.property b.property).2⟩

@[inline, expose] def neg (a : Word) : Word :=
  ⟨fp61SubExec 0 a.val, fp61SubExec_lt _ _ (by decide) a.property⟩

@[expose] def toField (x : Word) := toSyntaxFp61 x.val

@[inline, expose] def ofField (x : Fp61) : Word :=
  ⟨ofSyntaxFp61 x, by
    have h : x.val < 2^64 := Nat.lt_trans x.lt (by decide)
    rw [ofSyntaxFp61, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
    exact x.lt⟩

theorem toField_ofField (x : Fp61) : toField (ofField x) = x := by
  apply ModRing.mk_eq
  have h : x.val < 2^64 := Nat.lt_trans x.lt (by decide)
  change (UInt64.ofNat x.val).toNat % fp61Mod = x.val
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt x.lt]

theorem toField_inj {a b : Word} (h : toField a = toField b) : a = b := by
  have H := congrArg ModRing.val h
  change a.val.toNat % fp61Mod = b.val.toNat % fp61Mod at H
  rw [Nat.mod_eq_of_lt a.property, Nat.mod_eq_of_lt b.property] at H
  exact Subtype.ext (UInt64.toNat_inj.mp H)

local notation "F" => Fp61.ringModel

theorem field_zero : toField zero = (F).zero := rfl
theorem field_one : toField one = (F).one := rfl
theorem field_add (a b : Word) : toField (add a b) = (F).add (toField a) (toField b) :=
  fp61AddExec_eq_syntax _ _ a.property b.property
theorem field_mul (a b : Word) : toField (mul a b) = (F).mul (toField a) (toField b) := by
  simp only [toField, mul]
  exact (fp61MulExec_eq_syntax a.val b.val a.property b.property).1

theorem field_neg (a : Word) : toField (neg a) = (F).neg (toField a) :=
  (fp61SubExec_eq_syntax 0 a.val (by decide) a.property).trans ((F).zero_add _)

@[expose] def model : CommRingModel Word where
  zero := zero
  one := one
  add := add
  mul := mul
  neg := neg
  add_assoc := by
    intros; apply toField_inj; simp only [field_add, (F).add_assoc]
  add_comm := by
    intros; apply toField_inj; simp only [field_add, (F).add_comm]
  zero_add := by
    intros; apply toField_inj; simp only [field_add, field_zero, (F).zero_add]
  add_zero := by
    intros; apply toField_inj; simp only [field_add, field_zero, (F).add_zero]
  add_left_neg := by
    intros; apply toField_inj; simp only [field_add, field_zero, field_neg, (F).add_left_neg]
  mul_assoc := by
    intros; apply toField_inj; simp only [field_mul, (F).mul_assoc]
  mul_comm := by
    intros; apply toField_inj; simp only [field_mul, (F).mul_comm]
  one_mul := by
    intros; apply toField_inj; simp only [field_mul, field_one, (F).one_mul]
  mul_one := by
    intros; apply toField_inj; simp only [field_mul, field_one, (F).mul_one]
  zero_mul := by
    intros; apply toField_inj; simp only [field_mul, field_zero, (F).zero_mul]
  mul_zero := by
    intros; apply toField_inj; simp only [field_mul, field_zero, (F).mul_zero]
  left_distrib := by
    intros; apply toField_inj; simp only [field_add, field_mul, (F).left_distrib]
  right_distrib := by
    intros; apply toField_inj; simp only [field_add, field_mul, (F).right_distrib]

/-- Keep seven canonical UInt64 values in loop arguments. Each branch
passes scalars directly to the next iteration. The step lemma proves
that this specializes the ring transition without a per-row record. -/
@[expose] def binLoop (weights : Array Word) (d : Nat → Fin 16) (base : Nat) :
    Nat → Nat → Word → Word → Word → Word → Word → Word → Word → Word
  | 0, _, a, b, c, e, f, g, h =>
    let twice := fun x => add x x
    let three := fun x => add x (twice x)
    let hi := add (add e (three h)) (twice g)
    let mid := add (add b (three f)) (twice hi)
    add (add a (three c)) (twice mid)
  | n+1, i, a, b, c, e, f, g, h =>
    let next := binLoop weights d base n (i+1)
    let wt := weights.getD i zero
    match (d (base+i)).val with
    | 1  => next (add a wt) b c e f g h
    | 2  => next a (add b wt) c e f g h
    | 3  => next a b (add c wt) e f g h
    | 4  => next a b c (add e wt) f g h
    | 5  => next a b c e (add f wt) g h
    | 6  => next a b c e f (add g wt) h
    | 7  => next a b c e f g (add h wt)
    | 9  => next (add a (neg wt)) b c e f g h
    | 10 => next a (add b (neg wt)) c e f g h
    | 11 => next a b (add c (neg wt)) e f g h
    | 12 => next a b c (add e (neg wt)) f g h
    | 13 => next a b c e (add f (neg wt)) g h
    | 14 => next a b c e f (add g (neg wt)) h
    | 15 => next a b c e f g (add h (neg wt))
    | _  => next a b c e f g h

private theorem binLoop_step (weights : Array Word) (d : Nat → Fin 16) (base n i : Nat)
    (z : SevenBinAcc Word) :
    binLoop weights d base (n+1) i z.b1 z.b2 z.b3 z.b4 z.b6 z.b8 z.b12 =
      let a := pushBin model z (d (base+i)) (weights.getD i zero)
      binLoop weights d base n (i+1) a.b1 a.b2 a.b3 a.b4 a.b6 a.b8 a.b12 := by
  rw [binLoop]
  generalize d (base+i) = nib
  rcases nib with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, h⟩ <;>
    first | rfl | omega

theorem binLoop_eq (weights : Array Word) (d : Nat → Fin 16) (base n i : Nat)
    (z : SevenBinAcc Word) :
    binLoop weights d base n i z.b1 z.b2 z.b3 z.b4 z.b6 z.b8 z.b12 =
      sevenBinCombine model (n.fold (fun j _ acc =>
        pushBin model acc (d (base + (i+j))) (weights.getD (i+j) zero)) z) := by
  induction n generalizing i z with
  | zero => rw [binLoop, Nat.fold_zero]; rfl
  | succ n ih =>
    rw [binLoop_step]
    conv => rhs; arg 2; rw [Nat.add_comm n 1, Nat.fold_add]
    simp only [Nat.fold_succ, Nat.fold_zero, Nat.add_zero, ← Nat.add_assoc i 1]
    exact ih (i+1) (pushBin model z (d (base+i)) (weights.getD i zero))

@[expose] def contract : BlockKernel Word :=
  fun weights n d s => binLoop weights d (s*n) n 0 zero zero zero zero zero zero zero

theorem contract_eq : contract = blockAt model := by
  funext weights n d s
  have h := binLoop_eq weights d (s*n) n 0 (emptyBins model)
  simp only [Nat.zero_add] at h
  exact h

end Word

/-- Low nibble first. Missing bytes, X entries and challenges are zero,
and excess data is ignored. The weight vector fixes the dimension. -/
@[inline, expose] def packedNibble (bytes : ByteArray) (i : Nat) : Fin 16 :=
  let j := i / 2
  let b := if h : j < bytes.size then bytes[j].toNat else 0
  ⟨(if i % 2 = 0 then b else b / 16) % 16, Nat.mod_lt _ (by decide)⟩

@[expose] def schedule (w challenges : Array UInt64) : List (Word × Word) :=
  (List.range w.size).map fun i =>
    (Word.ofRaw (w.getD i 0), Word.ofRaw (challenges.getD i 0))

@[expose] def factor (x : Option (Array UInt64)) : Option (Nat → Word) :=
  x.map fun a i => Word.ofRaw (a.getD i 0)

@[expose] def toWords (tr : Transcript Word) : Transcript UInt64 :=
  ⟨tr.messages.map (fun g => ⟨g.c0.val, g.c1.val, g.c2.val, g.c3.val⟩), tr.claim.val⟩

@[expose] def proveSumcheckNaiveExec (bytes : ByteArray) (w challenges : Array UInt64)
    (x : Option (Array UInt64) := none) : Transcript UInt64 :=
  toWords (naive Word.model (schedule w challenges) (packedNibble bytes) (factor x))

@[expose] def proveSumcheckSplitEqSvoExec (bytes : ByteArray) (w challenges : Array UInt64)
    (x : Option (Array UInt64) := none) (k : Nat := 4) : Transcript UInt64 :=
  toWords (streamingLoop Word.model Word.contract (packedNibble bytes) (factor x) k
    (schedule w challenges) Word.one [] [])

/-- Exact word equality of all coefficients and the terminal claim. Covers
the empty cube, partial final windows, both signs of zero, and arbitrary
machine-word inputs including noncanonical residues. -/
theorem proveSumcheckSplitEqSvoExec_eq_naive (bytes : ByteArray) (w challenges : Array UInt64)
    (x : Option (Array UInt64)) (k : Nat) :
    proveSumcheckSplitEqSvoExec bytes w challenges x k =
      proveSumcheckNaiveExec bytes w challenges x :=
  by
    rw [proveSumcheckSplitEqSvoExec, Word.contract_eq]
    exact congrArg toWords (streaming_eq_naive Word.model k (schedule w challenges)
      (packedNibble bytes) (factor x))

/-! ## OCP MXFP4

The palette returns twice the element value. Therefore the effective scale
is 2^(byte-128), including for the smallest legal exponent. The finite
field factor below is characterized without signed exponentiation. -/
namespace Word

@[expose] def mxScales : Array Word :=
  Array.ofFn fun b : Fin 256 =>
    ofField (Fp61.mul (Fp61.ofNat (2 ^ b.val)) (Fp61.ofNat 2252637658725482497))

@[inline, expose] def mxScale (b : UInt8) : Word :=
  mxScales[b.toNat]'(by rw [mxScales, Array.size_ofFn]; exact b.toNat_lt)

theorem mxScale_spec (b : UInt8) :
    Fp61.mul (toField (mxScale b)) (Fp61.ofNat (2 ^ 128)) = Fp61.ofNat (2 ^ b.toNat) := by
  simp only [mxScale, mxScales, Array.getElem_ofFn, toField_ofField]
  change Fp61.ringModel.mul (Fp61.ringModel.mul (Fp61.ofNat (2 ^ b.toNat))
    (Fp61.ofNat 2252637658725482497)) (Fp61.ofNat (2 ^ 128)) = _
  rw [Fp61.ringModel.mul_assoc,
    show Fp61.ringModel.mul (Fp61.ofNat 2252637658725482497) (Fp61.ofNat (2 ^ 128)) =
      Fp61.ringModel.one by decide, Fp61.ringModel.mul_one]

end Word

@[inline, expose] def mxNibble (blocks : Array OcpMxBlock17) (i : Nat) : Fin 16 :=
  if h : i / 32 < blocks.size then
    blocks[i / 32].nibble ⟨i % 32, Nat.mod_lt _ (by decide)⟩
  else 0

@[inline, expose] def scaleAt (blocks : Array OcpMxBlock17) (j : Nat) : Word :=
  if h : j < blocks.size then Word.mxScale blocks[j].scale else Word.zero

@[expose] def mxValue (blocks : Array OcpMxBlock17) (i : Nat) : Word :=
  Word.model.mul (scaleAt blocks (i / 32)) (decodeE2M1 Word.model (mxNibble blocks i))

open Aurora.Proof.MoeFold in
/-- The dense reference reads the original low-first nibble. Clearing
the common 2^128 denominator recovers the raw signed OCP mantissa times
the power specified by the scale byte. -/
theorem mxValue_spec (blocks : Array OcpMxBlock17) (i : Nat) (hi : i / 32 < blocks.size) :
    Fp61.mul (Word.toField (mxValue blocks i)) (Fp61.ofNat (2 ^ 128)) =
      Fp61.mul (Fp61.ofNat (2 ^ blocks[i/32].scale.toNat))
        (ofIntRing Fp61.ringModel (ocpDecodeTwiceE2M1
          (blocks[i/32].nibble ⟨i%32, Nat.mod_lt _ (by decide)⟩))) := by
  have hn (n : Nat) : Word.toField (ofNatRing Word.model n) = ofNatRing Fp61.ringModel n := by
    induction n with
    | zero => exact Word.field_zero
    | succ n ih =>
      change Word.toField (Word.add Word.one (ofNatRing Word.model n)) = _
      rw [Word.field_add, Word.field_one, ih]
      rfl
  have hz (z : Int) : Word.toField (ofIntRing Word.model z) = ofIntRing Fp61.ringModel z := by
    unfold ofIntRing
    split
    · exact hn _
    · exact (Word.field_neg _).trans (congrArg Fp61.ringModel.neg (hn _))
  simp only [mxValue, scaleAt, mxNibble, hi, ↓reduceDIte, decodeE2M1, e2m1Val,
    ← ocpDecodeTwiceE2M1_eq_palette_recode]
  change Fp61.ringModel.mul (Word.toField (Word.mul _ _)) _ = _
  rw [Word.field_mul, hz, Fp61.ringModel.mul_comm _ (ofIntRing Fp61.ringModel _),
    Fp61.ringModel.mul_assoc, Fp61.ringModel.mul_comm (ofIntRing Fp61.ringModel _)]
  have scale (b : UInt8) (v : Fp61) :
      Fp61.ringModel.mul (Fp61.ringModel.mul (Word.toField (Word.mxScale b))
        (Fp61.ofNat (2 ^ 128))) v = Fp61.mul (Fp61.ofNat (2 ^ b.toNat)) v :=
    congrArg (fun a => Fp61.mul a v) (Word.mxScale_spec b)
  exact scale blocks[i/32].scale _

namespace Word

/-- The prefix has length n = 2^m. Its low five bits index a single MX
block. For shorter prefixes only one aligned sub-block is read. For longer
ones the histogram is reset at each scale boundary. The equality-table
cursor continues across blocks. -/
@[expose] def mxKernel (blocks : Array OcpMxBlock17) : BlockKernel Word :=
  fun weights n d s =>
    let m := n.log2
    let width := 2 ^ min m 5
    let base := s*n
    reduceN model (2 ^ (m-5)) fun j =>
      let start := j*width
      let acc := binLoop weights d base width start zero zero zero zero zero zero zero
      model.mul (scaleAt blocks ((base+start)/32)) acc

private theorem aligned (m a i : Nat) (hi : i < 2 ^ min m 5) :
    (a * 2 ^ min m 5 + i) / 32 = a * 2 ^ min m 5 / 32 := by
  have e : 32 = 2 ^ min m 5 * 2 ^ (5 - min m 5) := by
    rw [← Nat.pow_add, show min m 5 + (5 - min m 5) = 5 by omega]
  have pos := Nat.two_pow_pos (min m 5)
  rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt hi,
    Nat.zero_add, Nat.mul_div_cancel _ pos]

theorem mxKernel_eq (blocks : Array OcpMxBlock17) (cs : List Word) :
    mxKernel blocks (eqTable model cs) (2 ^ cs.length) (mxNibble blocks) =
      bound model cs (mxValue blocks) := by
  funext s
  let m := cs.length
  let width := 2 ^ min m 5
  let count := 2 ^ (m-5)
  let base := s*2^m
  have sz : count * width = 2^cs.length := by
    dsimp [count, width, m]
    rw [← Nat.pow_add, show cs.length - 5 + min cs.length 5 = cs.length by omega]
  have grouping (f : Nat → Word) :
      sumRange model f (2^cs.length) =
        sumRange model (fun j => sumRange model (fun i => f (j*width+i)) width) count := by
    exact (congrArg (sumRange model f) sz.symm).trans (sum_blocks model count width f)
  simp only [mxKernel, Nat.log2_two_pow, reduceN_eq, bound]
  rw [grouping]
  apply sumRange_congr model
  intro j hj
  have h := binLoop_eq (eqTable model cs) (mxNibble blocks) base width (j*width) (emptyBins model)
  change model.mul (scaleAt blocks ((base+j*width)/32))
    (binLoop _ _ base width (j*width) _ _ _ _ _ _ _) = _
  erw [h]
  change model.mul _ (sevenBinCombine model (sevenBinAccum1Pass model width
    (fun i => mxNibble blocks (base + (j*width+i)))
    (fun i => (eqTable model cs).getD (j*width+i) model.zero))) = _
  rw [sevenBin1Pass_eq_directDot, sum_scale]
  apply sumRange_congr model
  intro i hi
  have idx : j*width+i < 2^cs.length := by
    have lt := Nat.mul_le_mul_right width (show j+1 ≤ count from hj)
    rw [Nat.succ_mul, sz] at lt
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) lt
  have same : (base + (j*width+i)) / 32 = (base+j*width)/32 := by
    have b : base = s*count*width := by rw [Nat.mul_assoc, sz]
    rw [b, ← Nat.add_assoc, ← Nat.add_mul]
    exact aligned m _ _ hi
  rw [eqTable_get model cs _ idx]
  change model.mul _ (model.mul _ _) = model.mul _ (mxValue blocks (base+(j*width+i)))
  rw [mxValue, same, ← model.mul_assoc, model.mul_comm _ (fullEq model cs _)]

end Word

/-- Split the suffix equality but keep the MX input in physical order.
In particular, a prefix contraction that crosses an exponent boundary
does not commute with a permutation of just the nibbles. -/
@[expose] def mxRound (blocks : Array OcpMxBlock17) : EmitRound Word :=
  fun gain w p k l r d x =>
    let a := eqTable Word.model l
    let b := eqTable Word.model r
    let e := weightAt Word.model a b (2 ^ r.length)
    let q := Word.mxKernel blocks p k d
    let n := 2 ^ (r ++ l).length
    withEquality Word.model gain w (match x with
      | none => line Word.model (denseEndpoint Word.model n e q 0) (denseEndpoint Word.model n e q 1)
      | some f => productSum Word.model n e q f)

private theorem splitEndpoint_eq (l r : List R) (q : Nat → R) (bit : Nat) :
    denseEndpoint C (2 ^ (r ++ l).length) (splitWeight C l r) q bit =
      denseEndpoint C (2 ^ (r ++ l).length) (fun i => (eqTable C (r ++ l)).getD i C.zero) q bit := by
  simp only [denseEndpoint, reduceN_eq]
  apply sumRange_congr C
  intro i hi
  rw [splitWeight_eq C l r i hi]

theorem mxRound_eq (blocks : Array OcpMxBlock17) (gain w : Word) (cs l r : List Word)
    (x : Option (Nat → Word)) :
    mxRound blocks gain w (eqTable Word.model cs) (2 ^ cs.length) l r (mxNibble blocks) x =
      roundPolyMaterialized Word.model gain w (r ++ l) (bound Word.model cs (mxValue blocks)) x := by
  have he := splitWeight_eq Word.model l r
  unfold splitWeight at he
  cases x with
  | none =>
    simp only [mxRound, Word.mxKernel_eq, roundPolyMaterialized]
    exact congrArg (withEquality Word.model gain w)
      (congr (congrArg (line Word.model) (splitEndpoint_eq Word.model l r _ 0))
        (splitEndpoint_eq Word.model l r _ 1))
  | some f =>
    simp only [mxRound, Word.mxKernel_eq, roundPolyMaterialized]
    exact congrArg (withEquality Word.model gain w)
      (productSum_congr Word.model _ _ _ _ _ f f he (fun _ _ => rfl) (fun _ _ => rfl))

/-- Prover core for previously validated blocks. The first k rounds stream
the input, then only the restricted tables are materialized. -/
@[expose] def proveMx (blocks : Array OcpMxBlock17) (rs : List (Word × Word))
    (x : Option (Nat → Word)) (k : Nat) : Transcript Word :=
  streamingWith Word.model (Word.mxKernel blocks) (mxRound blocks) (mxNibble blocks) x
    k rs Word.one [] []

theorem proveMx_eq_from (blocks : Array OcpMxBlock17) (rs : List (Word × Word))
    (x : Option (Nat → Word)) (k : Nat) :
    proveMx blocks rs x k = denseFrom Word.model rs Word.one [] (mxValue blocks) x := by
  rw [proveMx, streamingWith_eq Word.model _ _ _ _ _ (Word.mxKernel_eq blocks) (mxRound_eq blocks)]
  rfl

/-- Equality of every cubic coefficient and the terminal opening. The
reference expands every scaled entry before any challenge is applied. -/
theorem proveMx_eq_dense (blocks : Array OcpMxBlock17) (rs : List (Word × Word))
    (x : Option (Nat → Word)) (k : Nat) :
    proveMx blocks rs x k = dense Word.model rs Word.one (tab rs.length (mxValue blocks))
      (x.map (tab rs.length)) := by
  have nil : bound Word.model [] = id := by funext f i; exact bound_nil Word.model f i
  rw [proveMx_eq_from, denseFrom, nil]
  rfl

theorem proveMx_spec (blocks : Array OcpMxBlock17) (rs : List (Word × Word))
    (x : Option (Nat → Word)) (k : Nat) :
    (proveMx blocks rs x k).messages.length = rs.length ∧
    (proveMx blocks rs x k).claim = terminal Word.model rs Word.one [] (mxValue blocks) x := by
  rw [proveMx_eq_from]
  exact denseFrom_spec Word.model rs Word.one [] (mxValue blocks) x

/-- Require exactly the blocks covering the cube. For fewer than five bits
only the first 2^n entries of the one supplied block are used. -/
@[expose] def proveMxChecked (blocks : Array OcpMxBlock17) (rs : List (Word × Word))
    (x : Option (Nat → Word)) (k : Nat) : Option (Transcript Word) :=
  if blocks.size = 2 ^ (rs.length - 5) ∧ blocks.all (fun b => (ocpDecodeE8M0? b.scale).isSome) then
    some (proveMx blocks rs x k)
  else none

theorem proveMxChecked_spec (blocks : Array OcpMxBlock17) (rs : List (Word × Word))
    (x : Option (Nat → Word)) (k : Nat) (tr : Transcript Word) :
    proveMxChecked blocks rs x k = some tr ↔
      blocks.size = 2 ^ (rs.length - 5) ∧ (∀ b ∈ blocks, b.scale ≠ 255) ∧
      dense Word.model rs Word.one (tab rs.length (mxValue blocks))
        (x.map (tab rs.length)) = tr := by
  simp [proveMxChecked, Array.all_eq_true, ocpDecodeE8M0?, proveMx_eq_dense, and_assoc]
  intro _ _
  exact ⟨fun h b hb => by
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hb
    exact h i hi, fun h i hi => h _ (Array.getElem_mem hi)⟩

end Aurora.Exec.StreamingSvoProver
