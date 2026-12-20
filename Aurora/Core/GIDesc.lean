module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades

/-!
# `Aurora.Core.GIDesc` — Graded Indexed Descriptions & Zero-Cost Ornaments (`Orn₀`)

Ported and generalized to the 6-point `Aurora.Core.FIPGrade` skew-semiring:
- `GIBranch I Γ`: dependent field-and-recursion telescope over index type `I` in context `Γ`;
- `GIDesc I`: closed branch table for a positive inductive or record layout;
- `Orn₀` / `DescOrn₀`: zero-cost index & erased-field ornaments preserving logical slot
  counts (`Orn₀.branchWords_eq`, `orn₀_runtimeWords_invariance`, `Orn₀.words_forget`).
- `MuGIDesc` gives a strictly positive indexed fixed point. `roll` and `unroll`
  identify its constructor layers with checked telescopes.
- `WordLayout` assigns verified, context-dependent field codecs. Projecting
  the whole tree preserves the serialized tag and payload stream.
-/

public section

namespace Aurora.Core.GIDesc

open Aurora.Core

universe u

/-- One constructor branch of a graded indexed datatype description in field context `Γ`. -/
inductive GIBranch (I : Type u) : Type u → Type (u + 1) where
  | done {Γ : Type u} (out : Γ → I) : GIBranch I Γ
  | field {Γ : Type u} (q : FIPGrade) (A : Γ → Type u)
      (rest : GIBranch I ((γ : Γ) × A γ)) : GIBranch I Γ
  | recur {Γ : Type u} (idx : Γ → I) (rest : GIBranch I Γ) : GIBranch I Γ

/-- Graded indexed datatype description: one closed constructor telescope per tag. -/
structure GIDesc (I : Type u) where
  branches : List (GIBranch I PUnit.{u + 1})

namespace GIBranch

variable {I J : Type u}

/-- Logical slots occupied by a constructor cell (`zero`-graded fields occupy 0 physical words). -/
@[expose] def branchWords : {Γ : Type u} → GIBranch I Γ → Nat
  | _, .done _ => 0
  | _, .field q _ rest => branchWords rest + q.runtimeWords
  | _, .recur _ rest => branchWords rest + 1

/-- Number of compile-time erased (`zero`-graded) fields in a branch. -/
@[expose] def ghostFields : {Γ : Type u} → GIBranch I Γ → Nat
  | _, .done _ => 0
  | _, .field q _ rest => ghostFields rest + (1 - q.runtimeWords)
  | _, .recur _ rest => ghostFields rest

/-- Semantic layer interpretation of a branch with recursive family `X : I → Type u`. -/
@[expose] def Interp (X : I → Type u) : {Γ : Type u} → GIBranch I Γ → Γ → Type u
  | _, .done _, _ => PUnit
  | _, .field _ A rest, γ => (a : A γ) × Interp X rest ⟨γ, a⟩
  | _, .recur idx rest, γ => X (idx γ) × Interp X rest γ

/-- Untyped physical word trace of an inhabited branch layer (`zero`-graded fields emit no words). -/
inductive RWord (X : I → Type u) : Type (u + 1) where
  | payload (q : FIPGrade) (A : Type u) (a : A)
  | child (i : I) (x : X i)

@[expose] def RWord.reindex {I' : Type u} (e : I' → I) {X : I → Type u} :
    RWord (fun i' => X (e i')) → RWord X
  | .payload q A a => .payload q A a
  | .child i' x => .child (e i') x

@[expose] def words {X : I → Type u} :
    {Γ : Type u} → (b : GIBranch I Γ) → (γ : Γ) → Interp X b γ → List (RWord X)
  | _, .done _, _, _ => []
  | _, .field q A rest, γ, l =>
      if q = .zero then words rest ⟨γ, l.1⟩ l.2
      else .payload q (A γ) l.1 :: words rest ⟨γ, l.1⟩ l.2
  | _, .recur idx rest, γ, l => .child (idx γ) l.1 :: words rest γ l.2

theorem words_length {X : I → Type u} {Γ : Type u} (b : GIBranch I Γ) (γ : Γ)
    (l : Interp X b γ) : (words b γ l).length = branchWords b := by
  induction b with
  | done => rfl
  | field q A rest ih =>
    by_cases hq : q = .zero
    · simp [words, branchWords, FIPGrade.runtimeWords, hq, ih]
    · simp [words, branchWords, FIPGrade.runtimeWords, hq, ih]
  | recur idx rest ih =>
    simp [words, branchWords, ih]

end GIBranch

/-- Per-constructor slot counts. Use `WordLayout` to realize payloads in machine words. -/
@[expose] def runtimeWords {I : Type u} (D : GIDesc I) : List Nat :=
  D.branches.map GIBranch.branchWords

/-- Zero-cost ornament `Orn₀ e π b' b`: inserts `zero`-graded fields and refines indices along `e`
without adding, dropping, or reordering any physical runtime word. -/
inductive Orn₀ {I' I : Type u} (e : I' → I) :
    {Γ' Γ : Type u} → (Γ' → Γ) → GIBranch I' Γ' → GIBranch I Γ → Type (u + 1) where
  | done {Γ' Γ : Type u} {π : Γ' → Γ} {out' : Γ' → I'} {out : Γ → I}
      (h : ∀ γ', e (out' γ') = out (π γ')) : Orn₀ e π (.done out') (.done out)
  | keep {Γ' Γ : Type u} {π : Γ' → Γ} (q : FIPGrade) (A : Γ → Type u)
      {rest' : GIBranch I' ((γ' : Γ') × A (π γ'))} {rest : GIBranch I ((γ : Γ) × A γ)}
      (t : Orn₀ e (fun p : (γ' : Γ') × A (π γ') => (⟨π p.1, p.2⟩ : (γ : Γ) × A γ)) rest' rest) :
      Orn₀ e π (.field q (fun γ' => A (π γ')) rest') (.field q A rest)
  | recur {Γ' Γ : Type u} {π : Γ' → Γ} {idx' : Γ' → I'} {idx : Γ → I}
      {rest' : GIBranch I' Γ'} {rest : GIBranch I Γ}
      (h : ∀ γ', e (idx' γ') = idx (π γ')) (t : Orn₀ e π rest' rest) :
      Orn₀ e π (.recur idx' rest') (.recur idx rest)
  | insert {Γ' Γ : Type u} {π : Γ' → Γ} (A' : Γ' → Type u)
      {rest' : GIBranch I' ((γ' : Γ') × A' γ')} {b : GIBranch I Γ}
      (t : Orn₀ e (fun p : (γ' : Γ') × A' γ' => π p.1) rest' b) :
      Orn₀ e π (.field .zero A' rest') b

namespace Orn₀

variable {I' I : Type u} {e : I' → I}

theorem branchWords_eq {Γ' Γ : Type u} {π : Γ' → Γ} {b' : GIBranch I' Γ'} {b : GIBranch I Γ}
    (t : Orn₀ e π b' b) : GIBranch.branchWords b' = GIBranch.branchWords b := by
  induction t with
  | done => rfl
  | keep q A t ih => simp [GIBranch.branchWords, ih]
  | recur h t ih => simp [GIBranch.branchWords, ih]
  | insert A' t ih => simp [GIBranch.branchWords, FIPGrade.runtimeWords, ih]

@[expose] def forget (X : I → Type u) : {Γ' Γ : Type u} → {π : Γ' → Γ} → {b' : GIBranch I' Γ'} →
    {b : GIBranch I Γ} → Orn₀ e π b' b → (γ' : Γ') →
    GIBranch.Interp (fun i' => X (e i')) b' γ' → GIBranch.Interp X b (π γ')
  | _, _, _, _, _, .done _, _, _ => ⟨⟩
  | _, _, _, _, _, .keep _ _ t, γ', l => ⟨l.1, forget X t ⟨γ', l.1⟩ l.2⟩
  | _, _, _, _, _, .recur h t, γ', l => ⟨h γ' ▸ l.1, forget X t γ' l.2⟩
  | _, _, _, _, _, .insert _ t, γ', l => forget X t ⟨γ', l.1⟩ l.2

private theorem child_cast {X : I → Type u} {i j : I} (h : i = j) (x : X i) :
    GIBranch.RWord.child j (h ▸ x) = GIBranch.RWord.child i x := by
  subst h; rfl

/-- Zero-cost physical memory representation theorem: forgetting an `Orn₀` ornament leaves the
exact sequence of runtime words intact. -/
theorem words_forget (X : I → Type u) {Γ' Γ : Type u} {π : Γ' → Γ} {b' : GIBranch I' Γ'}
    {b : GIBranch I Γ} (t : Orn₀ e π b' b) (γ' : Γ')
    (l : GIBranch.Interp (fun i' => X (e i')) b' γ') :
    GIBranch.words b (π γ') (forget X t γ' l) =
      (GIBranch.words b' γ' l).map (GIBranch.RWord.reindex e) := by
  induction t with
  | done => rfl
  | keep q A t ih =>
    by_cases hq : q = .zero
    · simp only [GIBranch.words, forget, hq, ↓reduceIte]
      exact ih ⟨γ', l.1⟩ l.2
    · simp only [GIBranch.words, forget, hq, ↓reduceIte, List.map_cons, GIBranch.RWord.reindex]
      exact congrArg _ (ih ⟨γ', l.1⟩ l.2)
  | recur h t ih =>
    simp only [GIBranch.words, forget, List.map_cons, GIBranch.RWord.reindex]
    rw [child_cast (X := X) (h γ') l.1]
    exact congrArg _ (ih γ' l.2)
  | insert A' t ih =>
    simp only [GIBranch.words, forget, ↓reduceIte]
    exact ih ⟨γ', l.1⟩ l.2

end Orn₀

/-- Pointwise ornament across all constructor branches of a `GIDesc`. -/
inductive DescOrn₀ {I' I : Type u} (e : I' → I) :
    List (GIBranch I' PUnit.{u + 1}) → List (GIBranch I PUnit.{u + 1}) → Type (u + 1) where
  | nil : DescOrn₀ e [] []
  | cons {b' : GIBranch I' PUnit.{u + 1}} {b : GIBranch I PUnit.{u + 1}}
      {bs' : List (GIBranch I' PUnit.{u + 1})} {bs : List (GIBranch I PUnit.{u + 1})}
      (t : Orn₀ e (fun γ => γ) b' b) (ts : DescOrn₀ e bs' bs) :
      DescOrn₀ e (b' :: bs') (b :: bs)

theorem DescOrn₀.map_branchWords {I' I : Type u} {e : I' → I}
    {bs' : List (GIBranch I' PUnit.{u + 1})} {bs : List (GIBranch I PUnit.{u + 1})}
    (t : DescOrn₀ e bs' bs) :
    bs'.map GIBranch.branchWords = bs.map GIBranch.branchWords := by
  induction t with
  | nil => rfl
  | cons t ts ih => simp [List.map_cons, t.branchWords_eq, ih]

/-- **Zero-Cost Ornament Width Invariance (`orn₀_runtimeWords_invariance`):**
Any `DescOrn₀` ornament preserves the exact per-constructor slot counts. -/
theorem orn₀_runtimeWords_invariance {I' I : Type u} {e : I' → I}
    {D' : GIDesc I'} {D : GIDesc I}
    (t : DescOrn₀ e D'.branches D.branches) : runtimeWords D' = runtimeWords D :=
  t.map_branchWords

open GIBranch
universe v
variable {I I' Γ Γ' : Type u} {e : I' → I} {π : Γ' → Γ}
  {b : GIBranch I Γ} {b' : GIBranch I' Γ'}

namespace GIBranch

@[expose] def outIdx {X : I → Type u} :
    {Δ : Type u} → (c : GIBranch I Δ) → (δ : Δ) → Interp X c δ → I
  | _, .done out, δ, _ => out δ
  | _, .field _ _ r, δ, l => outIdx r ⟨δ, l.1⟩ l.2
  | _, .recur _ r, δ, l => outIdx r δ l.2

/-- The output equation is checked after all dependent fields have been supplied. -/
abbrev InterpIdx (X : I → Type u) (c : GIBranch I Γ) (γ : Γ) (target : I) :=
  { l : Interp X c γ // c.outIdx (X := X) γ l = target }

abbrev Shape (c : GIBranch I Γ) (γ : Γ) := Interp (fun _ => PUnit) c γ

/-- A position is a path to a recursive slot. Fields can affect the index at
a position but never the number of positions. -/
@[expose] def Pos : {Δ : Type u} → GIBranch I Δ → Type u
  | _, .done _ => PEmpty
  | _, .field _ _ r => Pos r
  | _, .recur _ r => Option (Pos r)

@[expose] def atPos : {Δ : Type u} → (c : GIBranch I Δ) → (δ : Δ) →
    c.Shape δ → c.Pos → I
  | _, .done _, _, _, p => nomatch p
  | _, .field _ _ r, δ, s, p => atPos r ⟨δ, s.1⟩ s.2 p
  | _, .recur i r, δ, s, p => Option.casesOn p (i δ) (atPos r δ s.2)

abbrev Kids (X : I → Type u) (c : GIBranch I Γ) (γ : Γ) (s : c.Shape γ) :=
  (p : c.Pos) → X (c.atPos γ s p)

end GIBranch

theorem Orn₀.outIdx_forget (X : I → Type u) (t : Orn₀ e π b' b) (γ' : Γ')
    (l : Interp (fun i' => X (e i')) b' γ') :
    e (b'.outIdx γ' l) = b.outIdx (π γ') (t.forget X γ' l) := by
  induction t with
  | done h => exact h γ'
  | keep q A t ih => exact ih ⟨γ', l.1⟩ l.2
  | recur h t ih => exact ih γ' l.2
  | insert A t ih => exact ih ⟨γ', l.1⟩ l.2

def Orn₀.forgetIdx (X : I → Type u) (t : Orn₀ e π b' b) (γ' : Γ') {i' : I'}
    (l : InterpIdx (fun j => X (e j)) b' γ' i') : InterpIdx X b (π γ') (e i') :=
  ⟨t.forget X γ' l.val, (t.outIdx_forget X γ' l.val).symm.trans (congrArg e l.property)⟩

abbrev Orn₀.project (t : Orn₀ e π b' b) (γ' : Γ') (s : b'.Shape γ') : b.Shape (π γ') :=
  t.forget (fun _ => PUnit) γ' s

def Orn₀.projectKids (X : I → Type u) :
    {Δ' Δ : Type u} → {f : Δ' → Δ} → {c' : GIBranch I' Δ'} → {c : GIBranch I Δ} →
    (t : Orn₀ e f c' c) → (δ : Δ') → (s : c'.Shape δ) →
    Kids (fun i' => X (e i')) c' δ s → Kids X c (f δ) (t.project δ s)
  | _, _, _, _, _, .done _, _, _, _ => fun p => nomatch p
  | _, _, _, _, _, .keep _ _ t, δ, s, k => projectKids X t ⟨δ, s.1⟩ s.2 k
  | _, _, _, _, _, .insert _ t, δ, s, k => projectKids X t ⟨δ, s.1⟩ s.2 k
  | _, _, _, _, _, .recur h t, δ, s, k =>
    fun p => Option.casesOn p (Eq.mp (congrArg X (h δ)) (k none)) (projectKids X t δ s.2 (fun i => k (some i)))

abbrev GIDesc.Tag (D : GIDesc I) := Fin D.branches.length
abbrev GIDesc.branch (D : GIDesc I) (tag : D.Tag) := D.branches.get tag

/-- Indexed W representation of a table. The nonrecursive layer is checked
at the result index. Each child occupies a strictly positive function slot. -/
inductive MuGIDesc (D : GIDesc I) : I → Type u where
  | con {i : I} (tag : D.Tag)
      (s : InterpIdx (fun _ => PUnit) (D.branch tag) ⟨⟩ i)
      (kids : (p : (D.branch tag).Pos) → MuGIDesc D ((D.branch tag).atPos ⟨⟩ s.val p)) :
      MuGIDesc D i

def DescOrn₀.align :
    {bs' : List (GIBranch I' PUnit.{u+1})} → {bs : List (GIBranch I PUnit.{u+1})} →
    DescOrn₀ e bs' bs → (a : Fin bs'.length) →
    (j : Fin bs.length) × (Orn₀ e id (bs'.get a) (bs.get j) × PLift (j.val = a.val))
  | _, _, .nil, a => Fin.elim0 a
  | _, _, .cons t ts, ⟨0, _⟩ => ⟨⟨0, by simp⟩, t, ⟨rfl⟩⟩
  | _, _, .cons t ts, ⟨n+1, h⟩ =>
    let r := align ts ⟨n, Nat.lt_of_succ_lt_succ h⟩
    ⟨r.1.succ, r.2.1, ⟨congrArg Nat.succ r.2.2.down⟩⟩

namespace MuGIDesc

variable {D : GIDesc I} {D' : GIDesc I'} {i : I} {i' : I'}

abbrev Alg (P : (j : I) → MuGIDesc D j → Sort v) :=
  ∀ {j : I} (a : D.Tag) (s : InterpIdx (fun _ => PUnit) (D.branch a) ⟨⟩ j)
    (k : Kids (MuGIDesc D) (D.branch a) ⟨⟩ s.val),
    ((p : (D.branch a).Pos) → P _ (k p)) → P j (.con a s k)

def elim (P : (j : I) → MuGIDesc D j → Sort v) (alg : Alg P) :
    {j : I} → (x : MuGIDesc D j) → P j x
  | _, .con a s k => alg a s k (fun p => elim P alg (k p))

theorem elim_con (P : (j : I) → MuGIDesc D j → Sort v) (alg : Alg P) (a : D.Tag)
    (s : InterpIdx (fun _ => PUnit) (D.branch a) ⟨⟩ i)
    (k : Kids (MuGIDesc D) (D.branch a) ⟨⟩ s.val) :
    elim P alg (.con a s k) = alg a s k (fun p => elim P alg (k p)) := by
  rw [elim]

def forgetOrn₀ (t : DescOrn₀ e D'.branches D.branches) (x : MuGIDesc D' i') :
    MuGIDesc D (e i') :=
  elim (fun j _ => MuGIDesc D (e j)) (fun a s _ ih =>
    let r := t.align a
    .con r.1 (r.2.1.forgetIdx (fun _ => PUnit) ⟨⟩ s)
      (r.2.1.projectKids (MuGIDesc D) ⟨⟩ s.val ih)) x

end MuGIDesc

/-- Only live fields need a codec. No global assumption about encoding
all Lean types is required. -/
structure FieldWordCodec (A : Type u) (width : Nat) where
  encode : A → Vector UInt64 width
  decode : Vector UInt64 width → Option A
  decode_encode : ∀ x, decode (encode x) = some x

theorem FieldWordCodec.encode_injective {A : Type u} {n : Nat} (c : FieldWordCodec A n)
    {x y : A} (h : c.encode x = c.encode y) : x = y := by
  have hd := congrArg c.decode h
  rw [c.decode_encode, c.decode_encode] at hd
  exact Option.some.inj hd

def FieldWordCodec.words (n : Nat) : FieldWordCodec (Vector UInt64 n) n :=
  ⟨id, some, fun _ => rfl⟩

def FieldWordCodec.word : FieldWordCodec UInt64 1 where
  encode w := #v[w]
  decode v := some (v[0]'(Nat.zero_lt_succ 0))
  decode_encode _ := rfl

/-- A separate codec per field context. Its width can depend on the
values bound by the telescope up to this point. -/
@[expose] def WordLayout : {Δ : Type u} → GIBranch I Δ → Type u
  | _, .done _ => PUnit
  | _, .field q A r =>
    ((δ : _) → q ≠ .zero → (w : Nat) × FieldWordCodec (A δ) w) × WordLayout r
  | _, .recur _ r => WordLayout r

def Orn₀.pullLayout :
    {Δ' Δ : Type u} → {f : Δ' → Δ} → {c' : GIBranch I' Δ'} → {c : GIBranch I Δ} →
    Orn₀ e f c' c → WordLayout c → WordLayout c'
  | _, _, _, _, _, .done _, _ => ⟨⟩
  | _, _, f, _, _, .keep _ _ t, L => ⟨fun δ => L.1 (f δ), t.pullLayout L.2⟩
  | _, _, _, _, _, .insert _ t, L => ⟨fun _ h => False.elim (h rfl), t.pullLayout L⟩
  | _, _, _, _, _, .recur _ t, L => t.pullLayout L

/-- A writer appends to the unique accumulated prefix. Passing the buffer
forward avoids copying the entire suffix at every recursive ancestor. -/
abbrev Writer := Array UInt64 → Array UInt64

@[expose] def emit : {Δ : Type u} → (c : GIBranch I Δ) → WordLayout c →
    (δ : Δ) → c.Shape δ → (c.Pos → Writer) → Writer
  | _, .done _, _, _, _, _, acc => acc
  | _, .field q _ r, L, δ, s, k, acc =>
    let prefixWords := if h : q = .zero then acc
      else acc ++ ((L.1 δ h).2.encode s.1).toArray
    emit r L.2 ⟨δ, s.1⟩ s.2 k prefixWords
  | _, .recur _ r, L, δ, s, k, acc =>
    emit r L δ s.2 (fun p => k (some p)) (k none acc)

private theorem encode_cast {X : I → Type u} (f : (j : I) → X j → Writer)
    {i j : I} (h : i = j) (x : X i) : f j (Eq.mp (congrArg X h) x) = f i x := by
  cases h
  rfl

theorem Orn₀.emit_project (X : I → Type u) (f : (j : I) → X j → Writer)
    (t : Orn₀ e π b' b) (L : WordLayout b) (γ : Γ') (s : b'.Shape γ)
    (k : Kids (fun j => X (e j)) b' γ s) :
    emit b L (π γ) (t.project γ s) (fun p => f _ (t.projectKids X γ s k p)) =
      emit b' (t.pullLayout L) γ s (fun p => f _ (k p)) := by
  induction t with
  | done => rfl
  | keep q A t ih =>
    funext acc
    exact congrFun (ih L.2 ⟨γ, s.1⟩ s.2 k) _
  | insert A t ih =>
    funext acc
    exact congrFun (ih L ⟨γ, s.1⟩ s.2 k) acc
  | recur h t ih =>
    funext acc
    exact (congrFun (ih L γ s.2 (fun p => k (some p))) _).trans
      (congrArg _ (congrFun (encode_cast f (h γ) (k none)) acc))

variable {D : GIDesc I} {D' : GIDesc I'}

abbrev GIDesc.Layout (d : GIDesc I) := (a : d.Tag) → WordLayout (d.branch a)

def DescOrn₀.pullLayout (t : DescOrn₀ e D'.branches D.branches)
    (L : D.Layout) : D'.Layout :=
  fun a => (t.align a).2.1.pullLayout (L (t.align a).1)

private theorem smallerTag {n radix : Nat} (h : ¬ n < radix) (hr : 1 < radix) :
    n / radix < n := by
  have pos := Nat.lt_trans (Nat.zero_lt_succ 0) hr
  have hn := Nat.lt_of_lt_of_le pos (Nat.le_of_not_lt h)
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  have ht := Nat.mul_lt_mul_of_pos_left hr hn
  rw [Nat.mul_one] at ht
  exact ht

/-- One word for ordinary tags, with bit 63 marking another limb for
large tags. The tag is never silently truncated. -/
def tagWords (n : Nat) : Array UInt64 :=
  if _h : n < 9223372036854775808 then #[n.toUInt64]
  else #[((n % 9223372036854775808) + 9223372036854775808).toUInt64] ++
    tagWords (n / 9223372036854775808)
decreasing_by exact smallerTag _h (by decide)

theorem tagWords_single {n : Nat} (h : n < 9223372036854775808) :
    tagWords n = #[n.toUInt64] := by
  rw [tagWords, dite_eq_left h]

def readTag : List UInt64 → Option (Nat × List UInt64)
  | [] => none
  | w :: ws =>
    if w.toNat < 9223372036854775808 then some (w.toNat, ws)
    else (readTag ws).map fun t =>
      (w.toNat - 9223372036854775808 + 9223372036854775808 * t.1, t.2)

/-- Prefix decoding recovers the complete tag and leaves exactly the
payload, even when the first payload word has its high bit set. -/
theorem readTag_tagWords (n : Nat) (ws : List UInt64) :
    readTag ((tagWords n).toList ++ ws) = some (n, ws) := by
  rw [tagWords]
  split
  · rename_i h
    have le : n < UInt64.size := Nat.lt_trans h (by decide)
    simp [readTag, Nat.mod_eq_of_lt le, h]
  · rename_i h
    have lo := Nat.mod_lt n (by decide : 0 < 9223372036854775808)
    have le : n % 9223372036854775808 + 9223372036854775808 < UInt64.size :=
      Nat.add_lt_add_right lo _
    have step := readTag_tagWords (n / 9223372036854775808) ws
    simp [readTag, Nat.mod_eq_of_lt le, step, Nat.mod_add_div, Nat.not_lt.mpr (Nat.le_add_left _ _)]
termination_by n
decreasing_by exact smallerTag (by assumption) (by decide)

namespace MuGIDesc

def writeFlatWords (L : D.Layout) {i : I} (x : MuGIDesc D i) : Writer :=
  elim (fun _ _ => Writer) (fun a s _ ih acc =>
    emit (D.branch a) (L a) ⟨⟩ s.val ih (acc ++ tagWords a.val)) x

def encodeFlatWords (L : D.Layout) {i : I} (x : MuGIDesc D i) : Array UInt64 :=
  writeFlatWords L x #[]

theorem writeFlatWords_forget (t : DescOrn₀ e D'.branches D.branches)
    (L : D.Layout) {i' : I'} (x : MuGIDesc D' i') :
    writeFlatWords L (forgetOrn₀ t x) = writeFlatWords (t.pullLayout L) x := by
  induction x with
  | con a s k ih =>
    let r := t.align a
    have hr := r.2.1.emit_project (MuGIDesc D) (fun _ => writeFlatWords L)
      (L r.1) ⟨⟩ s.val (fun p => forgetOrn₀ t (k p))
    have hkids : (fun p => writeFlatWords L (forgetOrn₀ t (k p))) =
        (fun p => writeFlatWords (t.pullLayout L) (k p)) := funext ih
    funext acc
    have hs := hr.trans (congrArg (emit (D'.branch a) (t.pullLayout L a) ⟨⟩ s.val) hkids)
    exact (congrFun hs (acc ++ tagWords r.1.val)).trans
      (congrArg _ (congrArg (fun n => acc ++ tagWords n) r.2.2.down))

theorem encodeFlatWords_forgetOrn₀_eq (t : DescOrn₀ e D'.branches D.branches)
    (L : D.Layout) {i' : I'} (x : MuGIDesc D' i') :
    encodeFlatWords L (forgetOrn₀ t x) = encodeFlatWords (t.pullLayout L) x :=
  congrFun (writeFlatWords_forget t L x) #[]

end MuGIDesc

namespace GIBranch

variable {X : I → Type u}

/-- Extract the nonrecursive part and all child arguments of a layer. -/
def shapeOf : {Δ : Type u} → (c : GIBranch I Δ) → (δ : Δ) → Interp X c δ → c.Shape δ
  | _, .done _, _, _ => ⟨⟩
  | _, .field _ _ r, δ, l => ⟨l.1, shapeOf r ⟨δ, l.1⟩ l.2⟩
  | _, .recur _ r, δ, l => ⟨⟨⟩, shapeOf r δ l.2⟩

def kidsOf : {Δ : Type u} → (c : GIBranch I Δ) → (δ : Δ) → (l : Interp X c δ) →
    Kids X c δ (shapeOf c δ l)
  | _, .done _, _, _ => fun p => nomatch p
  | _, .field _ _ r, δ, l => kidsOf r ⟨δ, l.1⟩ l.2
  | _, .recur _ r, δ, l => fun p => Option.casesOn p l.1 (kidsOf r δ l.2)

def fill : {Δ : Type u} → (c : GIBranch I Δ) → (δ : Δ) → (s : c.Shape δ) →
    Kids X c δ s → Interp X c δ
  | _, .done _, _, _, _ => ⟨⟩
  | _, .field _ _ r, δ, s, k => ⟨s.1, fill r ⟨δ, s.1⟩ s.2 k⟩
  | _, .recur _ r, δ, s, k => ⟨k none, fill r δ s.2 (fun p => k (some p))⟩

theorem fill_outIdx (c : GIBranch I Γ) (γ : Γ) (s : c.Shape γ) (k : Kids X c γ s) :
    c.outIdx γ (c.fill γ s k) = c.outIdx γ s := by
  induction c with
  | done => rfl
  | field q A r ih => exact ih ⟨γ, s.1⟩ s.2 k
  | recur i r ih => exact ih γ s.2 (fun p => k (some p))

theorem fill_kidsOf (c : GIBranch I Γ) (γ : Γ) (l : Interp X c γ) :
    c.fill γ (c.shapeOf γ l) (c.kidsOf γ l) = l := by
  induction c with
  | done => rfl
  | field q A r ih => exact congrArg (Sigma.mk l.1) (ih ⟨γ, l.1⟩ l.2)
  | recur i r ih => exact congrArg (Prod.mk l.1) (ih γ l.2)

end GIBranch

namespace MuGIDesc

/-- Introduction directly from a checked telescope containing actual subtrees. -/
def roll {i : I} (a : D.Tag) (l : InterpIdx (MuGIDesc D) (D.branch a) ⟨⟩ i) :
    MuGIDesc D i :=
  let c := D.branch a
  let s := c.shapeOf ⟨⟩ l.val
  let k := c.kidsOf ⟨⟩ l.val
  .con a ⟨s, (c.fill_outIdx ⟨⟩ s k).symm.trans
    ((congrArg (c.outIdx (X := MuGIDesc D) ⟨⟩) (c.fill_kidsOf ⟨⟩ l.val)).trans l.property)⟩ k

def unroll : {i : I} → MuGIDesc D i →
    (a : D.Tag) × InterpIdx (MuGIDesc D) (D.branch a) ⟨⟩ i
  | _, .con a s k =>
    ⟨a, (D.branch a).fill ⟨⟩ s.val k, ((D.branch a).fill_outIdx ⟨⟩ s.val k).trans s.property⟩

theorem unroll_roll {i : I} (a : D.Tag) (l : InterpIdx (MuGIDesc D) (D.branch a) ⟨⟩ i) :
    unroll (roll a l) = ⟨a, l⟩ := by
  unfold roll
  rw [unroll]
  exact congrArg (Sigma.mk a) (Subtype.ext ((D.branch a).fill_kidsOf ⟨⟩ l.val))

end MuGIDesc

namespace GIBranch

abbrev Slots (X : I → Type u) (c : GIBranch I Γ) (γ : Γ) :=
  (s : c.Shape γ) × Kids X c γ s

theorem slots_fill {X : I → Type u} (c : GIBranch I Γ) (γ : Γ) (s : c.Shape γ)
    (k : Kids X c γ s) :
    (⟨c.shapeOf γ (c.fill γ s k), c.kidsOf γ (c.fill γ s k)⟩ : Slots X c γ) = ⟨s, k⟩ := by
  induction c with
  | done =>
    congr 1
    funext p
    exact nomatch p
  | field q A r ih =>
    exact congrArg (fun t : Slots X r ⟨γ, s.1⟩ =>
      (⟨⟨s.1, t.1⟩, t.2⟩ : Slots X (.field q A r) γ)) (ih ⟨γ, s.1⟩ s.2 k)
  | recur i r ih =>
    let push := fun t : Slots X r γ =>
      (⟨⟨⟨⟩, t.1⟩, fun p => Option.casesOn p (k none) t.2⟩ : Slots X (.recur i r) γ)
    refine (congrArg push (ih γ s.2 (fun p => k (some p)))).trans ?_
    apply congrArg (Sigma.mk s)
    funext p
    cases p <;> rfl

end GIBranch

private theorem MuGIDesc.con_eq_of_slots {i : I} (a : D.Tag)
    (l r : Slots (MuGIDesc D) (D.branch a) ⟨⟩)
    (hl : (D.branch a).outIdx ⟨⟩ l.1 = i) (hr : (D.branch a).outIdx ⟨⟩ r.1 = i)
    (h : l = r) :
    MuGIDesc.con (D := D) a ⟨l.1, hl⟩ l.2 = MuGIDesc.con a ⟨r.1, hr⟩ r.2 := by
  cases h
  rfl

theorem MuGIDesc.roll_unroll {i : I} (x : MuGIDesc D i) :
    roll x.unroll.1 x.unroll.2 = x := by
  cases x with
  | con a s k =>
    refine con_eq_of_slots a _ ⟨s.val, k⟩ ?_ s.property ((D.branch a).slots_fill ⟨⟩ s.val k)

end Aurora.Core.GIDesc
end
