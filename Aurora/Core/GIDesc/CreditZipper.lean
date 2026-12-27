module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Core.GIDesc.Derivative
public import Aurora.Core.ABTAndCAM.Node

/-! Stackless depth-first traversal by pointer reversal, on an array of words.
A cell stores (width, degree), child addresses, then the tag and field words.
A suspended edge holds the previous (parent + 1, child number) link. Zero
denotes the empty continuation. Only the proof refers to the tree and regions. -/
public section
namespace Aurora.Core.GIDesc

open GIBranch Umem FIPGrade
universe u

abbrev CreditStore := Array UInt64

/-- A physical address. Exclusivity is a property of the footprint that
supplies the credit, not of the numeric address in isolation. -/
structure Credit (k : Nat) where
  start : Nat

/-- Moving a present item to the head exposes the remainder constructively. -/
private theorem takeOwned {α : Type} [DecidableEq α] {x : α} {xs : List α} (hx : x ∈ xs) :
    xs.Perm (x :: xs.erase x) := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    by_cases h : y = x
    · subst y; rw [List.erase_cons_head]
    · rw [List.erase_cons_tail (by simpa using h)]
      exact ((ih ((List.mem_cons.mp hx).resolve_left (Ne.symm h))).cons y).trans (.swap _ _ _)

/-- Consume one named ownership entry, preserving all other entries. -/
def releaseOwned {α : Type} [DecidableEq α] {x : α} {xs : List α} (hx : x ∈ xs) :
    { rest : List α // xs.Perm (x :: rest) } := ⟨xs.erase x, takeOwned hx⟩

private theorem read_other {s : CreditStore} {i j : Nat} {v : UInt64} (h : i ≠ j) :
    (s.setIfInBounds i v)[j]? = s[j]? := by
  rw [Array.setIfInBounds_def]
  split
  · exact Array.getElem?_set_ne _ h
  · rfl

namespace Credit
variable {k : Nat}

def view (_ : Credit k) : UmemView := .exclLeaf (.reuseCredit k)

theorem exclusive (c : Credit k) : viewOp c.view c.view = none :=
  exclLeaf_self_disjoint _

def covers (c : Credit k) (i : Nat) : Prop := c.start ≤ i ∧ i < c.start + k

/-- Spend the slot by replacing a word, retaining all the other words
of the same cell. No copy of the cell is required for a pointer exchange. -/
@[inline] def reuse (c : Credit k) (s : CreditStore) (j : Fin k) (w : UInt64) : CreditStore :=
  s.setIfInBounds (c.start + j.val) w

theorem reuse_spec (c : Credit k) (s : CreditStore) (j : Fin k) (w : UInt64)
    (h : c.start + k ≤ s.size) :
    (c.reuse s j w).size = s.size ∧ (c.reuse s j w)[c.start+j.val]? = some w ∧
    ∀ i, ¬ c.covers i → (c.reuse s j w)[i]? = s[i]? := by
  have lt := Nat.add_lt_add_left j.isLt c.start
  refine ⟨Array.size_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt
    (Nat.lt_of_lt_of_le lt h), fun i hi => read_other ?_⟩
  rintro rfl
  exact hi ⟨Nat.le_add_right _ _, lt⟩

/-- Whole-cell replacement also uses the single-word exchange. The loop
carries only the remaining count and slab, even for a multiword payload. -/
def writePrefix (c : Credit k) (v : Fin k → UInt64) :
    (n : Nat) → n ≤ k → CreditStore → CreditStore
  | 0, _, s => s
  | n+1, h, s =>
    let i : Fin k := ⟨n,h⟩
    writePrefix c v n (Nat.le_of_lt h) (c.reuse s i (v i))

def overwrite (c : Credit k) (s : CreditStore) (v : Fin k → UInt64) :=
  c.writePrefix v k (Nat.le_refl _) s

theorem overwrite_spec (c : Credit k) (s : CreditStore) (v : Fin k → UInt64)
    (h : c.start + k ≤ s.size) :
    (c.overwrite s v).size = s.size ∧
    (∀ j : Fin k, (c.overwrite s v)[c.start+j.val]? = some (v j)) ∧
    ∀ i, ¬ c.covers i → (c.overwrite s v)[i]? = s[i]? := by
  have loop (n : Nat) (hn : n ≤ k) (s : CreditStore) (hs : c.start + k ≤ s.size) :
      let out := c.writePrefix v n hn s
      out.size = s.size ∧ (∀ j : Fin k, j.val < n → out[c.start+j.val]? = some (v j)) ∧
      ∀ i, i < c.start ∨ c.start+n ≤ i → out[i]? = s[i]? := by
    induction n generalizing s with
    | zero => exact ⟨rfl,fun j hj => False.elim (Nat.not_lt_zero _ hj),fun _ _ => rfl⟩
    | succ n ih =>
      let j : Fin k := ⟨n,hn⟩
      have w := c.reuse_spec s j (v j) hs
      have recd := ih (Nat.le_of_lt hn) _ (w.1.symm ▸ hs)
      refine ⟨recd.1.trans w.1, ?_, ?_⟩
      · intro i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e | lt
        · obtain rfl : i = j := Fin.ext e
          exact (recd.2.2 _ (.inr (Nat.le_refl _))).trans w.2.1
        · exact recd.2.1 i lt
      · intro i hi
        have ne : c.start + n ≠ i := by
          rintro rfl
          exact hi.elim (Nat.not_lt.mpr (Nat.le_add_right _ _)) (Nat.not_succ_le_self _)
        exact (recd.2.2 i (hi.imp_right Nat.le_of_succ_le)).trans (read_other ne)
  have full := loop k (Nat.le_refl _) s h
  refine ⟨full.1,fun j => full.2.1 j j.isLt,fun i hi => full.2.2 i ?_⟩
  rcases Nat.lt_or_ge i c.start with lt | ge
  · exact .inl lt
  · exact .inr (Nat.le_of_not_lt (fun e => hi ⟨ge,e⟩))

end Credit

structure SpaceBank (grade : FIPGrade) where
  words : CreditStore
  cursor : Nat
  bound : cursor ≤ words.size
  small : words.size ≤ 2147483648

namespace SpaceBank
abbrev SharedSlab (g : FIPGrade) := SpaceBank g
/-- Scratch and shared use separate backing stores. The handle selects the store. -/
structure ScratchSlab where
  bank : SpaceBank .uniq

def freeze (b : SharedSlab .uniq) : SharedSlab .omega :=
  ⟨b.words,b.cursor,b.bound,b.small⟩

theorem freeze_zero_copy (b : SharedSlab .uniq) :
    SubFIP .omega .uniq ∧ ¬ SubFIP .uniq .omega ∧
    (freeze b).words = b.words ∧ (freeze b).cursor = b.cursor :=
  ⟨uniqueness_linearity_opposite.2.1, uniqueness_linearity_opposite.2.2.1, rfl, rfl⟩

def ScratchSlab.reset (s : ScratchSlab) : ScratchSlab :=
  ⟨{ s.bank with cursor := 0, bound := Nat.zero_le _ }⟩

theorem ScratchSlab.reset_cursor (s : ScratchSlab) :
    s.reset.bank.cursor = 0 ∧ s.reset.bank.words = s.bank.words := ⟨rfl,rfl⟩

def sharedHandle {g : FIPGrade} (b : SharedSlab g) (i : Fin b.cursor) :=
  ABT.CamHandle.ofNat i.val

def ScratchSlab.handle (s : ScratchSlab) (i : Fin s.bank.cursor) :=
  ABT.CamHandle.ofNat (2147483648 + i.val)

theorem separated_handles {g : FIPGrade} (b : SharedSlab g) (s : ScratchSlab)
    (i : Fin b.cursor) (j : Fin s.bank.cursor) :
    (sharedHandle b i).toNat < 2147483648 ∧ 2147483648 ≤ (s.handle j).toNat := by
  have hi := Nat.lt_of_lt_of_le i.isLt (Nat.le_trans b.bound b.small)
  have hj := Nat.lt_of_lt_of_le j.isLt (Nat.le_trans s.bank.bound s.bank.small)
  have a : i.val < UInt32.size := Nat.lt_trans hi (by decide)
  have d : 2147483648 + j.val < UInt32.size := Nat.add_lt_add_left hj _
  unfold sharedHandle ScratchSlab.handle ABT.CamHandle.toNat ABT.CamHandle.ofNat
  change i.val % UInt32.size < _ ∧ _ ≤ (2147483648 + j.val) % UInt32.size
  rw [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt d]
  exact ⟨hi,Nat.le_add_right _ _⟩

def rem (b : SpaceBank .uniq) := b.words.size - b.cursor

def carveCredit (b : SpaceBank .uniq) (k : Nat) (h : k ≤ b.rem) :
    Credit k × SpaceBank .uniq :=
  (⟨b.cursor⟩, ⟨b.words, b.cursor + k,
    Nat.le_trans (Nat.add_le_add_left h _) (Nat.le_of_eq (Nat.add_sub_of_le b.bound)), b.small⟩)

theorem carve_partition (b : SpaceBank .uniq) (k : Nat) (h : k ≤ b.rem) :
    let (c,b') := b.carveCredit k h
    c.view = .exclLeaf (.reuseCredit k) ∧ b'.words = b.words ∧
    b'.rem + k = b.rem ∧ ∀ i, c.covers i → b.cursor ≤ i ∧ i < b'.cursor := by
  refine ⟨rfl, rfl, ?_, fun _ hi => hi⟩
  exact (congrArg (· + k) (Nat.sub_add_eq _ _ _)).trans (Nat.sub_add_cancel h)

/-- Initialize every word of a freshly carved slot. Both the preceding slab
and the unspent suffix are framed. No operation accepts a frozen bank. -/
def carveAndWrite (b : SpaceBank .uniq) (k : Nat) (h : k ≤ b.rem) (v : Fin k → UInt64) :
    SpaceBank .uniq :=
  let c := (b.carveCredit k h).1
  let b' := (b.carveCredit k h).2
  let s := c.overwrite b'.words v
  have size : s.size = b'.words.size := (c.overwrite_spec b'.words v b'.bound).1
  ⟨s, b'.cursor, size.symm ▸ b'.bound, size.symm ▸ b'.small⟩

theorem carveAndWrite_spec (b : SpaceBank .uniq) (k : Nat) (h : k ≤ b.rem) (v : Fin k → UInt64) :
    let out := b.carveAndWrite k h v
    out.words.size = b.words.size ∧ out.cursor = b.cursor + k ∧
    (∀ j : Fin k, out.words[b.cursor+j.val]? = some (v j)) ∧
    ∀ i, i < b.cursor ∨ out.cursor ≤ i → out.words[i]? = b.words[i]? := by
  have rule := (b.carveCredit k h).1.overwrite_spec b.words v (b.carveCredit k h).2.bound
  refine ⟨rule.1,rfl,rule.2.1,fun i hi => rule.2.2 i ?_⟩
  intro covered
  have inside := (carve_partition b k h).2.2.2 i covered
  exact hi.elim (Nat.not_lt.mpr inside.1) (Nat.not_le.mpr inside.2)

end SpaceBank

namespace Zipper

abbrev radix := 4294967296

@[inline] def pair (a b : Nat) := (radix * a + b).toUInt64
@[inline] def high (w : UInt64) := w.toNat / radix
@[inline] def low (w : UInt64) := w.toNat % radix

theorem unpack {a b : Nat} (ha : a < radix) (hb : b < radix) :
    high (pair a b) = a ∧ low (pair a b) = b := by
  have pos : 0 < radix := by decide
  have h : radix * a + b < UInt64.size :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _)
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left radix ha)
  have e : (pair a b).toNat = radix*a+b := Nat.mod_eq_of_lt h
  unfold high low
  rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.add_comm (radix*a),
    Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt hb, Nat.zero_add]
  exact ⟨rfl,rfl⟩

/-- Typed exchange inside a live descriptor or its equal-width frame. -/
@[inline] def exchange (s : CreditStore) (p k j : Nat) (w : UInt64) :=
  if h : j+1 < k then (Credit.mk (k := k) p).reuse s ⟨j+1,h⟩ w else s

abbrev Visit := UInt64 → Nat → UInt64 → UInt64

structure State where
  store : CreditStore
  addr : Nat
  link : UInt64
  next : Nat
  acc : UInt64
  returning : Bool

@[inline] def enter (s : CreditStore) (p : Nat) (l : UInt64) (j : Nat) (a : UInt64) : State :=
  ⟨s,p,l,j,a,false⟩
@[inline] def leave (s : CreditStore) (p : Nat) (l a : UInt64) : State :=
  ⟨s,p,l,0,a,true⟩

@[inline] def read (s : CreditStore) (i : Nat) := s[i]?.getD 0

/-- One transition. The caller supplies a scalar postorder visitor accepting
the accumulator, degree and first tag limb. Invalid input cannot grow the slab. -/
def transition (f : Visit) (s : CreditStore) (p₀ : Nat) (link : UInt64)
    (next : Nat) (acc : UInt64) (returning : Bool) : State :=
  if returning then
    if high link = 0 then ⟨s,p₀,link,next,acc,true⟩ else
    let p := high link - 1
    let j := low link
    let l := read s (p + (j+1))
    let k := high (read s p)
    enter (exchange s p k j p₀.toUInt64) p l (j+1) acc
  else
    let hdr := read s p₀
    let n := low hdr
    if next < n then
      let child := read s (p₀ + (next+1))
      enter (exchange s p₀ (high hdr) next link) child.toNat
        (pair (p₀+1) next) 0 acc
    else
      leave s p₀ link (f acc n (read s (p₀ + (n+1))))

@[inline] def step (f : Visit) (x : State) : State :=
  transition f x.store x.addr x.link x.next x.acc x.returning

/-- Tail loop. The only unbounded object in the state is the original slab. -/
def run (f : Visit) : Nat → State → State
  | 0, x => x
  | n+1, x => run f n (step f x)

theorem step_size (f : Visit) (x : State) : (step f x).store.size = x.store.size := by
  unfold step transition
  dsimp only
  split <;> split <;> simp [enter,leave,exchange,Credit.reuse] <;> split <;> simp

theorem run_size (f : Visit) (n : Nat) (x : State) : (run f n x).store.size = x.store.size := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact (ih _).trans (step_size f x)

theorem run_add (f : Visit) (m n : Nat) (x : State) :
    run f (m+n) x = run f n (run f m x) := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add]; exact ih (step f x)

/-- True iff `x` has returned to the root continuation (`x.returning && high x.link == 0`). -/
@[inline] def isRootDone (x : State) : Bool :=
  x.returning && (high x.link == 0)

theorem step_of_isRootDone (f : Visit) {x : State} (h : isRootDone x = true) :
    step f x = x := by
  cases x with
  | mk store addr link next acc returning =>
    simp only [isRootDone, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hHigh⟩
    simp [step, transition, hHigh]

theorem run_of_isRootDone (f : Visit) {x : State} (h : isRootDone x = true) :
    (n : Nat) → run f n x = x
  | 0 => rfl
  | n + 1 => by
    rw [run, step_of_isRootDone f h]
    exact run_of_isRootDone f h n

/-- Runs at most `fuel` transitions, stopping at the first state that has returned to the root
(`x.returning && high x.link == 0`), and counts the transitions taken. -/
def runUntilRootAux (f : Visit) : Nat → State → Nat → State × Nat
  | 0, x, steps => (x, steps)
  | fuel + 1, x, steps =>
    if x.returning && (high x.link == 0) then
      (x, steps)
    else
      runUntilRootAux f fuel (step f x) (steps + 1)

/-- `(final state, transitions taken)` of the early-halting run. -/
@[inline] def runUntilRoot (f : Visit) (fuel : Nat) (x : State) : State × Nat :=
  runUntilRootAux f fuel x 0

theorem runUntilRoot_done_zero_steps (f : Visit) (fuel : Nat) {x : State}
    (h : (x.returning && (high x.link == 0)) = true) :
    runUntilRoot f fuel x = (x, 0) := by
  cases fuel with
  | zero => rfl
  | succ fuel' => simp [runUntilRoot, runUntilRootAux, h]

theorem runUntilRoot_eq_one_of_step_done (f : Visit) {fuel : Nat} {x y : State}
    (hFuel : 2 ≤ fuel)
    (hStart : (x.returning && (high x.link == 0)) = false)
    (hStep : step f x = y)
    (hDone : (y.returning && (high y.link == 0)) = true) :
    runUntilRoot f fuel x = (y, 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 2 := ⟨fuel - 2, by omega⟩
  unfold runUntilRoot
  change (if x.returning && (high x.link == 0) then (x, 0)
    else runUntilRootAux f (k + 1) (step f x) 1) = (y, 1)
  rw [hStart]
  simp only [Bool.false_eq_true, ↓reduceIte, hStep]
  change (if y.returning && (high y.link == 0) then (y, 1)
    else runUntilRootAux f k (step f y) 2) = (y, 1)
  rw [hDone]
  simp only [↓reduceIte]

private theorem runUntilRootAux_fst_eq_run (f : Visit) :
    (fuel : Nat) → (x : State) → (steps : Nat) →
    (runUntilRootAux f fuel x steps).1 = run f fuel x
  | 0, _, _ => rfl
  | fuel + 1, x, steps => by
    unfold runUntilRootAux
    cases h : (x.returning && (high x.link == 0)) with
    | true =>
      simp only [↓reduceIte]
      exact (run_of_isRootDone f h (fuel + 1)).symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact runUntilRootAux_fst_eq_run f fuel (step f x) (steps + 1)

theorem runUntilRoot_fst_eq_run (f : Visit) (fuel : Nat) (x : State) :
    (runUntilRoot f fuel x).1 = run f fuel x :=
  runUntilRootAux_fst_eq_run f fuel x 0

private theorem runUntilRootAux_spec (f : Visit) :
    (fuel : Nat) → (x : State) → (acc : Nat) →
    ∃ k ≤ fuel,
      runUntilRootAux f fuel x acc = (run f k x, acc + k) ∧
      (∀ m < k, ((run f m x).returning && (high (run f m x).link == 0)) = false) ∧
      (k < fuel → ((run f k x).returning && (high (run f k x).link == 0)) = true)
  | 0, x, acc =>
    ⟨0, Nat.le_refl 0, by simp [runUntilRootAux, run],
      fun _ hm => False.elim (Nat.not_lt_zero _ hm),
      fun hk => False.elim (Nat.not_lt_zero _ hk)⟩
  | fuel + 1, x, acc => by
    dsimp only [runUntilRootAux]
    cases h : (x.returning && (high x.link == 0)) with
    | true =>
      simp only [↓reduceIte]
      exact ⟨0, Nat.zero_le _, by simp [run],
        fun _ hm => False.elim (Nat.not_lt_zero _ hm),
        fun _ => by simpa [run] using h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k, hkLe, hRes, hAct, hTerm⟩ := runUntilRootAux_spec f fuel (step f x) (acc + 1)
      refine ⟨k + 1, Nat.succ_le_succ hkLe, ?_, ?_, ?_⟩
      · rw [hRes]
        simp only [run, Nat.add_assoc, Nat.add_comm 1 k]
      · intro m hm
        cases m with
        | zero => simpa [run] using h
        | succ m' => simpa [run] using hAct m' (Nat.lt_of_succ_lt_succ hm)
      · intro hkLt
        simpa [run] using hTerm (Nat.lt_of_succ_lt_succ hkLt)

theorem runUntilRoot_spec (f : Visit) (fuel : Nat) (x : State) :
    let res := runUntilRoot f fuel x
    res.2 ≤ fuel ∧
    res.1 = run f res.2 x ∧
    (∀ m < res.2, ((run f m x).returning && (high (run f m x).link == 0)) = false) ∧
    (res.2 < fuel → (res.1.returning && (high res.1.link == 0)) = true) := by
  obtain ⟨k, hkLe, hRes, hAct, hTerm⟩ := runUntilRootAux_spec f fuel x 0
  rw [Nat.zero_add] at hRes
  dsimp only [runUntilRoot]
  rw [hRes]
  exact ⟨hkLe, rfl, hAct, hTerm⟩

theorem runUntilRoot_steps_le (f : Visit) (fuel n : Nat) (x y : State)
    (hDone : run f n x = y) (hRoot : (y.returning && (high y.link == 0)) = true) :
    (runUntilRoot f fuel x).2 ≤ n := by
  obtain ⟨_, _, hAct, _⟩ := runUntilRoot_spec f fuel x
  by_cases hLe : (runUntilRoot f fuel x).2 ≤ n
  · exact hLe
  · have hLt : n < (runUntilRoot f fuel x).2 := Nat.lt_of_not_le hLe
    have hFalse := hAct n hLt
    rw [hDone, hRoot] at hFalse
    cases hFalse

/-- The footprint is a ghost. Framing and single-word mutation discipline apply
to *every intermediate step*. -/
structure Walk (f : Visit) (R : List Nat) (n : Nat) (x y : State) : Prop where
  done : run f n x = y
  frame : ∀ m, m ≤ n → ∀ i, i ∉ R → (run f m x).store[i]? = x.store[i]?
  singleMut : ∀ m, m < n →
    let cur := (run f m x).store
    let nxt := (step f (run f m x)).store
    nxt = cur ∨ ∃ idx ∈ R, ∃ w : UInt64, nxt = cur.setIfInBounds idx w

namespace Walk
variable {f : Visit} {R Q : List Nat} {n m : Nat} {x y z : State}

theorem singleNoMut (h : step f x = y) (hStore : y.store = x.store) :
    Walk f R 1 x y := by
  refine ⟨h, ?_, ?_⟩
  · intro t ht
    cases t with
    | zero => exact fun _ _ => rfl
    | succ t =>
      obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ ht)
      rw [show run f 1 x = y from h, hStore]
      exact fun _ _ => rfl
  · intro t ht
    obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ ht)
    exact .inl (by simpa [run, h] using hStore)

theorem singleWrite {idx : Nat} {w : UInt64} (h : step f x = y)
    (hOwn : idx ∈ R) (hStore : y.store = x.store.setIfInBounds idx w) :
    Walk f R 1 x y := by
  refine ⟨h, ?_, ?_⟩
  · intro t ht
    cases t with
    | zero => exact fun _ _ => rfl
    | succ t =>
      obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ ht)
      intro i hi
      rw [show run f 1 x = y from h, hStore]
      exact read_other (fun hEq => hi (hEq ▸ hOwn))
  · intro t ht
    obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ ht)
    exact .inr ⟨idx, hOwn, w, by simpa [run, h] using hStore⟩

theorem weaken (h : Walk f R n x y) (sub : R ⊆ Q) : Walk f Q n x y :=
  ⟨h.done,
   fun t ht i hi => h.frame t ht i (fun hm => hi (sub hm)),
   fun t ht => (h.singleMut t ht).imp_right fun ⟨idx, hIdx, w, hw⟩ => ⟨idx, sub hIdx, w, hw⟩⟩

theorem thenWalk (a : Walk f R m x y) (b : Walk f R n y z) : Walk f R (m+n) x z := by
  refine ⟨by rw [run_add,a.done,b.done], ?_, ?_⟩
  · intro t ht i hi
    rcases Nat.le_total t m with h | h
    · exact a.frame t h i hi
    · have e := Nat.add_sub_of_le h
      have le := Nat.le_of_add_le_add_left (Nat.le_trans (Nat.le_of_eq e) ht)
      rw [← e,run_add,a.done,b.frame _ le i hi,← a.done]
      exact a.frame _ (Nat.le_refl _) i hi
  · intro t ht
    by_cases hLt : t < m
    · exact a.singleMut t hLt
    · have hGe : m ≤ t := Nat.le_of_not_lt hLt
      have e := Nat.add_sub_of_le hGe
      have ltSub : t - m < n := by omega
      rw [← e, run_add, a.done]
      exact b.singleMut (t - m) ltSub

end Walk

private theorem restore {s : CreditStore} {i : Nat} {w : UInt64} (h : s[i]? = some w)
    (v : UInt64) : (s.setIfInBounds i v).setIfInBounds i w = s := by
  obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp h
  rw [Array.setIfInBounds_setIfInBounds,Array.setIfInBounds_def,dite_eq_left lt]
  apply Array.ext (Array.size_set lt)
  intro j _ hj
  by_cases e : i = j
  · subst j; rw [Array.getElem_set_self]
  · exact Array.getElem_set_ne lt hj e

/-- One reversed link. The hypothesis on the child is a walk in the
modified heap. The return step must recover both the old link and the
original child address from machine state. -/
theorem across (f : Visit) (s : CreditStore) (R : List Nat) (p k d j n : Nat)
    (l a b w : UInt64) (hdr : read s p = pair k d) (hk : k < radix) (hd : d < radix)
    (hp : p+1 < radix) (hj : j < d) (fit : j+1 < k)
    (own : p+(j+1) ∈ R) (ptr : s[p+(j+1)]? = some w)
    (child : Walk f R n (enter (s.setIfInBounds (p+(j+1)) l) w.toNat (pair (p+1) j) 0 a)
      (leave (s.setIfInBounds (p+(j+1)) l) w.toNat (pair (p+1) j) b)) :
    Walk f R (1+n+1) (enter s p l j a) (enter s p l (j+1) b) := by
  have h := unpack hk hd
  have hl := unpack hp (Nat.lt_trans hj hd)
  have rd : read s (p+(j+1)) = w := by simp [read,ptr]
  have back : read (s.setIfInBounds (p+(j+1)) l) (p+(j+1)) = l := by
    obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp ptr
    unfold read
    rw [Array.getElem?_setIfInBounds_self_of_lt lt]; rfl
  have stable : read (s.setIfInBounds (p+(j+1)) l) p = pair k d := by
    unfold read
    rw [read_other (Nat.ne_of_gt (Nat.lt_add_of_pos_right (Nat.succ_pos j)))]
    exact hdr
  refine ((Walk.singleWrite (idx := p+(j+1)) (w := l) ?_ own rfl).thenWalk child).thenWalk
    (Walk.singleWrite (idx := p+(j+1)) (w := w) ?_ own (restore ptr l).symm)
  · simp [step,transition,enter,hdr,h.1,h.2,hj,rd,exchange,fit,Credit.reuse]
  · simp [step,transition,leave,hl.1,hl.2,back,stable,h.1,exchange,fit,Credit.reuse,restore ptr]


variable {I : Type u} {D : GIDesc I} {i : I}

/-- The reference fold has no addresses, credits, or machine transitions. -/
def spec (L : D.Layout) (f : Visit) (t : MuGIDesc D i) : UInt64 → UInt64 :=
  MuGIDesc.elim (fun _ _ => UInt64 → UInt64) (fun a s _ ih init =>
    let b := D.branch a
    let ws := payload b (L a) ⟨⟩ s.val (tagWords a.val)
    f (b.positions.foldl (fun acc j => ih j acc) init) b.positions.length (read ws 0)) t

def region (p k : Nat) := List.range' p k

theorem in_region {j k : Nat} (p : Nat) (h : j < k) : p+j ∈ region p k :=
  List.mem_range'.mpr ⟨j,h,by rw [Nat.one_mul]⟩

/-- Ownership of this constructor and its recursively disjoint children.
The entire footprint is checked against the slab at the root. -/
inductive Represents (L : D.Layout) (s : CreditStore) :
    {i : I} → MuGIDesc D i → Nat → List Nat → Prop where
  | node {i : I} (a : D.Tag)
      (shape : InterpIdx (fun _ => PUnit) (D.branch a) ⟨⟩ i)
      (kids : Kids (MuGIDesc D) (D.branch a) ⟨⟩ shape.val)
      (p : Nat) (ptr : (D.branch a).Pos → UInt64) (areas : (D.branch a).Pos → List Nat)
      (addr : p+1 < radix)
      (width : cellWords a.val (D.branch a) (L a) ⟨⟩ shape.val < radix)
      (hdr : s[p]? = some (pair (cellWords a.val (D.branch a) (L a) ⟨⟩ shape.val)
        (D.branch a).positions.length))
      (slots : ∀ j (h : j < (D.branch a).positions.length), s[p+(j+1)]? = some (ptr (D.branch a).positions[j]))
      (tag : 0 < (payload (D.branch a) (L a) ⟨⟩ shape.val (tagWords a.val)).size)
      (fields : ∀ j, j < (payload (D.branch a) (L a) ⟨⟩ shape.val (tagWords a.val)).size →
        s[p+((D.branch a).positions.length+1+j)]? =
          (payload (D.branch a) (L a) ⟨⟩ shape.val (tagWords a.val))[j]?)
      (children : ∀ q, Represents L s (kids q) (ptr q).toNat (areas q)) :
      ∀ {R : List Nat}, R = region p (cellWords a.val (D.branch a) (L a) ⟨⟩ shape.val) ++
          (D.branch a).positions.flatMap areas → Represents L s (.con a shape kids) p R

structure StoreTyped (L : D.Layout) (s : CreditStore) (t : MuGIDesc D i)
    (p : Nat) (R : List Nat) : Prop where
  tree : Represents L s t p R
  unique : R.Nodup
  bounded : R ⊆ List.range s.size

/-- Traverse an arbitrary suffix. Each descent and ascent costs one step.
The header, payload and all previously traversed siblings are restored
before the suffix induction hypothesis is applied. -/
private theorem siblings {P : Type u} (ps : List P) (areas : P → List Nat)
    (visit : P → UInt64 → UInt64) (f : Visit) (s : CreditStore) (p : Nat) (l tag : UInt64)
    (R : List Nat) (j d k : Nat) (acc : UInt64)
    (hdr : read s p = pair k d) (hk : k < radix) (hd : d < radix)
    (key : read s (p+(d+1)) = tag) (len : j + ps.length = d)
    (edge : ∀ t (h : t < ps.length) a, ∃ n, n ≤ (areas ps[t]).length * 3 ∧
      Walk f R n (enter s p l (j+t) a) (enter s p l (j+t+1) (visit ps[t] a))) :
    ∃ n, n ≤ (ps.flatMap areas).length * 3 + 1 ∧
      Walk f R n (enter s p l j acc)
        (leave s p l (f (ps.foldl (fun v q => visit q v) acc) d tag)) := by
  induction ps generalizing j acc with
  | nil =>
    change j = d at len
    subst j
    refine ⟨1,Nat.le_refl _,Walk.singleNoMut ?_ rfl⟩
    simp [step,transition,enter,hdr,(unpack hk hd).2,key]
  | cons q qs ih =>
    obtain ⟨m,hm,first⟩ := edge 0 (Nat.succ_pos _) acc
    have next : j+1+qs.length = d := by rw [Nat.succ_add]; exact len
    obtain ⟨n,hn,rest⟩ := ih (j+1) (visit q acc) next (by
      intro t hv
      rw [Nat.succ_add]
      exact edge (t+1) (Nat.succ_lt_succ hv))
    refine ⟨m+n,?_,first.thenWalk rest⟩
    rw [List.flatMap_cons,List.length_append,Nat.add_mul,Nat.add_assoc]
    exact Nat.add_le_add hm hn

private theorem area_unique {P : Type u} {ps : List P} {areas : P → List Nat} {q : P}
    (h : (ps.flatMap areas).Nodup) (hq : q ∈ ps) : (areas q).Nodup := by
  induction ps with
  | nil => cases hq
  | cons v vs ih =>
    rw [List.flatMap_cons,List.nodup_append] at h
    rcases List.mem_cons.mp hq with rfl | tail
    · exact h.1
    · exact ih h.2.1 tail

/-- Open a subtree for an independent traversal. Even a temporary write
to the parent cell cannot overlap any word in this child footprint. -/
theorem StoreTyped.child {L : D.Layout} {s : CreditStore} {a : D.Tag}
    {shape : InterpIdx (fun _ => PUnit) (D.branch a) ⟨⟩ i}
    {kids : Kids (MuGIDesc D) (D.branch a) ⟨⟩ shape.val} {p : Nat} {R : List Nat}
    (typed : StoreTyped L s (.con a shape kids) p R)
    (j : Fin (D.branch a).positions.length) :
    ∃ (w : UInt64) (r : List Nat), s[p+(j.val+1)]? = some w ∧
      StoreTyped L s (kids ((D.branch a).positions.get j)) w.toNat r ∧ r ⊆ R ∧
      ∀ x ∈ region p (cellWords a.val (D.branch a) (L a) ⟨⟩ shape.val), x ∉ r := by
  obtain ⟨tree,nd,bound⟩ := typed
  cases tree with
  | node _ _ _ _ ptr areas _ _ _ slots _ _ children eq =>
    subst eq
    let q := ((D.branch a).positions.get j)
    have hq := (D.branch a).positions_complete q
    have inside : areas q ⊆ (D.branch a).positions.flatMap areas :=
      fun _ hi => List.mem_flatMap_of_mem hq hi
    have sep := List.nodup_append.mp nd
    exact ⟨ptr q,areas q,slots _ j.isLt,
      ⟨children q,area_unique sep.2.1 hq,fun _ hi => bound (List.mem_append_right _ (inside hi))⟩,
      fun _ hi => List.mem_append_right _ (inside hi),
      fun x hx hx' => sep.2.2 x hx x (inside hx') rfl⟩

/-- A destructive match supplies precisely the exclusive resource needed
by the selected frame, including when fields occupy multiple words. -/
theorem destruct_uniq (a : D.Tag) (L : D.Layout)
    (shape : (D.branch a).Shape ⟨⟩) (q : (D.branch a).Pos) (p : Nat) :
    (Credit.mk (k := cellWords a.val (D.branch a) (L a) ⟨⟩ shape) p).view =
      .exclLeaf (.reuseCredit (frameWords a.val (D.branch a) q (L a) ⟨⟩ shape)) := by
  rw [deriv_frame_physical_words_eq]; rfl

/-- Execute a subtree under any external return link. Only its owned words need
to agree with the typed heap, so a parent may already be suspended. -/
theorem traverse_in_frame {L : D.Layout} {s : CreditStore} {t : MuGIDesc D i}
    {p : Nat} {R : List Nat} (f : Visit) (tree : Represents L s t p R)
    (nd : R.Nodup) (u : CreditStore) (same : ∀ i ∈ R, u[i]? = s[i]?) (l acc : UInt64) :
    ∃ n, n+2 ≤ R.length * 3 ∧
      Walk f R n (enter u p l 0 acc) (leave u p l (spec L f t acc)) := by
  induction tree generalizing u l acc with
  | node a shape kids p ptr areas addr width hdr slots tag fields children eq ih =>
    subst eq
    let b := D.branch a
    let d := b.positions.length
    let ws := payload b (L a) ⟨⟩ shape.val (tagWords a.val)
    let k := cellWords a.val b (L a) ⟨⟩ shape.val
    let R := region p k ++ b.positions.flatMap areas
    have dk : d+1 ≤ k := by
      change d+1 ≤ 1+d+ws.size
      rw [Nat.add_comm d 1]
      exact Nat.le_add_right _ _
    have kd : d+1 < k := by
      change d+1 < 1+d+ws.size
      rw [Nat.add_comm d 1]
      exact Nat.lt_add_of_pos_right tag
    have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) kd
    have small : d < radix := Nat.lt_trans dk width
    have here : ∀ j, j < k → p+j ∈ R :=
      fun _ hj => List.mem_append_left _ (in_region p hj)
    have head : read u p = pair k d := by
      unfold read
      rw [same p (here 0 pos),hdr]; rfl
    have key : read u (p+(d+1)) = read ws 0 := by
      unfold read
      rw [same _ (here _ kd)]
      exact congrArg (fun w : Option UInt64 => w.getD 0) (fields 0 tag)
    have sep := List.nodup_append.mp nd
    have go := siblings b.positions areas (fun q => spec L f (kids q)) f u p l (read ws 0)
      R 0 d k acc head width small key (Nat.zero_add d)
    have all : ∀ j (hj : j < b.positions.length) v,
        ∃ n, n ≤ (areas b.positions[j]).length * 3 ∧
          Walk f R n (enter u p l (0+j) v)
            (enter u p l (0+j+1) (spec L f (kids b.positions[j]) v)) := by
      intro j hj v
      let q := b.positions[j]
      rw [Nat.zero_add]
      have hq := b.positions_complete q
      have belongs : areas q ⊆ b.positions.flatMap areas :=
        fun _ hi => List.mem_flatMap_of_mem hq hi
      have sub : areas q ⊆ R := fun _ hi => List.mem_append_right _ (belongs hi)
      have fit : j+1 < k := by
        unfold k
        rw [← deriv_frame_physical_words_eq a.val b q (L a) ⟨⟩ shape.val]
        change j+1 < 1+(b.deriv q).positions.length + _ + 1
        rw [Nat.add_comm 1, (deriv_arity b q).2]
        exact Nat.succ_lt_succ (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))
      have z := in_region p fit
      have owned := here _ fit
      have saved : ∀ i ∈ areas q, (u.setIfInBounds (p+(j+1)) l)[i]? = s[i]? := by
        intro i hi
        rw [read_other (sep.2.2 _ z i (belongs hi)), same i (sub hi)]
      obtain ⟨m,hm,walk⟩ := ih q (area_unique sep.2.1 hq) _ saved (pair (p+1) j) v
      refine ⟨1+m+1, ?_, across f u R p k d j m l v _ (ptr q) head width small addr hj fit
        owned ((same _ owned).trans (slots j hj)) (walk.weaken sub)⟩
      rw [Nat.add_comm 1 m]
      exact hm
    obtain ⟨n,hn,walk⟩ := go all
    refine ⟨n,?_,?_⟩
    · rw [List.length_append,region,List.length_range',Nat.add_mul,Nat.add_comm (_ * 3)]
      exact Nat.le_trans (Nat.add_le_add_right hn 2)
        (Nat.add_le_add_left (Nat.mul_le_mul_right 3 pos) _)
    · unfold spec
      rw [MuGIDesc.elim_con]
      exact walk

/-- Constructive counting, using decidable equality on addresses. -/
private theorem fits {r t : List Nat} (nd : r.Nodup) (sub : r ⊆ t) : r.length ≤ t.length := by
  induction r generalizing t with
  | nil => exact Nat.zero_le _
  | cons a r ih =>
    have h := List.nodup_cons.mp nd
    have ha : a ∈ t := sub List.mem_cons_self
    have hs : r ⊆ t.erase a := by
      intro i hi
      have mem := (takeOwned ha).mem_iff.mp (sub (List.mem_cons_of_mem _ hi))
      exact (List.mem_cons.mp mem).resolve_left (fun e => h.1 (e ▸ hi))
    exact Nat.le_trans (Nat.succ_le_succ (ih h.2 hs))
      (Nat.le_of_eq (takeOwned ha).length_eq.symm)

/-- `Represents` depends only on the words inside the tree's footprint `R`, so embedding
a tree into a larger slab preserves typing verbatim. -/
theorem Represents.mono {L : D.Layout} {s u : CreditStore} {i : I}
    {t : MuGIDesc D i} {p : Nat} {R : List Nat}
    (tree : Represents L s t p R) (same : ∀ idx ∈ R, u[idx]? = s[idx]?) :
    Represents L u t p R := by
  induction tree with
  | node a shape kids p ptr areas addr width hdr slots tag fields _ eq ih =>
    subst eq
    let b := D.branch a
    let d := b.positions.length
    let ws := payload b (L a) ⟨⟩ shape.val (tagWords a.val)
    let k := cellWords a.val b (L a) ⟨⟩ shape.val
    have kd : d + 1 < k := by
      change d + 1 < 1 + d + ws.size
      rw [Nat.add_comm d 1]
      exact Nat.lt_add_of_pos_right tag
    have pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) kd
    have here : ∀ j, j < k → p + j ∈ region p k ++ b.positions.flatMap areas :=
      fun _ hj => List.mem_append_left _ (in_region p hj)
    refine Represents.node a shape kids p ptr areas addr width ?_ ?_ tag ?_ ?_ rfl
    · rw [same p (here 0 pos), hdr]
    · intro j hj
      have fit : j + 1 < k := Nat.lt_trans (Nat.succ_lt_succ hj) kd
      rw [same (p + (j + 1)) (here (j + 1) fit)]
      exact slots j hj
    · intro j hj
      have fit : d + 1 + j < k := by
        change d + 1 + j < 1 + d + ws.size
        rw [Nat.add_comm d 1]
        exact Nat.add_lt_add_left hj _
      rw [same (p + (d + 1 + j)) (here (d + 1 + j) fit)]
      exact fields j hj
    · intro q
      have hq := b.positions_complete q
      exact ih q (fun idx hIdx =>
        same idx (List.mem_append_right _ (List.mem_flatMap_of_mem hq hIdx)))

/-- Stackless postorder traversal; it stops as soon as it has returned to the root. -/
def traverse (f : Visit) (s : CreditStore) (p : Nat) (acc : UInt64) : State :=
  (runUntilRoot f (s.size * 3) (enter s p 0 0 acc)).1

theorem traverse_eq_run (f : Visit) (s : CreditStore) (p : Nat) (acc : UInt64) :
    traverse f s p acc = run f (s.size * 3) (enter s p 0 0 acc) :=
  runUntilRoot_fst_eq_run f (s.size * 3) (enter s p 0 0 acc)

theorem at_root (f : Visit) (s : CreditStore) (p : Nat) (a : UInt64) (n : Nat) :
    run f n (leave s p 0 a) = leave s p 0 a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,show step f (leave s p 0 a) = leave s p 0 a by simp [step,transition,leave,high]]
    exact ih

end Zipper

open Zipper

/-- Total postorder traversal. Every prefix respects the frame and the original
word budget. The returned slab equals the input, so the same typed tree remains
available for another traversal. -/
theorem zipper_traverse_fip_total_and_zero_alloc {I : Type u} {D : GIDesc I} {i : I}
    {L : D.Layout} {s : CreditStore} {p : Nat} {t : MuGIDesc D i} {R : List Nat}
    (f : Visit) (acc : UInt64) (ok : StoreTyped L s t p R) :
    traverse f s p acc = leave s p 0 (spec L f t acc) ∧
    (traverse f s p acc).store.size = s.size ∧
    StoreTyped L (traverse f s p acc).store t p R ∧
    ∀ m, (run f m (enter s p 0 0 acc)).store.size = s.size ∧
      ∀ i, i ∉ R → (run f m (enter s p 0 0 acc)).store[i]? = s[i]? := by
  obtain ⟨n,hn,walk⟩ := traverse_in_frame f ok.tree ok.unique s (fun _ _ => rfl) 0 acc
  have le := fits ok.unique ok.bounded
  rw [List.length_range] at le
  have enough := Nat.le_trans (Nat.le_add_right n 2) (Nat.le_trans hn (Nat.mul_le_mul_right 3 le))
  have after : ∀ m, n ≤ m → run f m (enter s p 0 0 acc) = leave s p 0 (spec L f t acc) := by
    intro m hm
    rw [← Nat.add_sub_of_le hm,run_add,walk.done,at_root]
  have out : traverse f s p acc = _ := (traverse_eq_run f s p acc).trans (after _ enough)
  rw [out]
  refine ⟨rfl,rfl,ok,fun m => ⟨run_size f m _,?_⟩⟩
  rcases Nat.le_total m n with h | h
  · exact walk.frame m h
  · rw [after m h]
    exact fun _ _ => rfl

/-- On a typed store, the early-halting run from the root:
1. ends at `leave s p 0 (spec L f t acc)` after `steps` transitions, with `steps + 2 ≤ 3 * R.length`
   (a bound in the tree's footprint `R`, not in the slab size `s.size`);
2. leaves the slab exactly as it found it, `(traverse f s p acc).store = s`;
3. takes no idle transition before it stops, and each transition keeps the slab size and either
   leaves the slab unchanged or writes one word at an index of `R`. -/
theorem zipper_runUntilRoot_footprint_bound_and_exact_restore {I : Type u} {D : GIDesc I} {i : I}
    {L : D.Layout} {s : CreditStore} {p : Nat} {t : MuGIDesc D i} {R : List Nat}
    (f : Visit) (acc : UInt64) (ok : StoreTyped L s t p R) :
    let res := runUntilRoot f (s.size * 3) (enter s p 0 0 acc)
    res.1 = leave s p 0 (spec L f t acc) ∧
    res.2 + 2 ≤ 3 * R.length ∧
    res.2 ≤ 3 * R.length ∧
    (traverse f s p acc).store = s ∧
    (∀ m < res.2,
      ((run f m (enter s p 0 0 acc)).returning &&
        (high (run f m (enter s p 0 0 acc)).link == 0)) = false) ∧
    (∀ m < res.2,
      let cur := (run f m (enter s p 0 0 acc)).store
      let nxt := (step f (run f m (enter s p 0 0 acc))).store
      nxt.size = s.size ∧
      (nxt = cur ∨
        ∃ idx ∈ R, idx < s.size ∧ ∃ w : UInt64,
          nxt = cur.setIfInBounds idx w ∧ ∀ j, j ≠ idx → nxt[j]? = cur[j]?)) := by
  obtain ⟨n, hn, walk⟩ := traverse_in_frame f ok.tree ok.unique s (fun _ _ => rfl) 0 acc
  have le := fits ok.unique ok.bounded
  rw [List.length_range] at le
  have enough : n ≤ s.size * 3 :=
    Nat.le_trans (Nat.le_add_right n 2) (Nat.le_trans hn (Nat.mul_le_mul_right 3 le))
  have after : ∀ m, n ≤ m → run f m (enter s p 0 0 acc) = leave s p 0 (spec L f t acc) := by
    intro m hm
    rw [← Nat.add_sub_of_le hm, run_add, walk.done, at_root]
  have hFst : (runUntilRoot f (s.size * 3) (enter s p 0 0 acc)).1 =
      leave s p 0 (spec L f t acc) :=
    (runUntilRoot_fst_eq_run f (s.size * 3) (enter s p 0 0 acc)).trans (after _ enough)
  have hRoot : ((leave s p 0 (spec L f t acc)).returning &&
      (high (leave s p 0 (spec L f t acc)).link == 0)) = true := by
    simp [leave, high]
  have hStepsLeN : (runUntilRoot f (s.size * 3) (enter s p 0 0 acc)).2 ≤ n :=
    runUntilRoot_steps_le f (s.size * 3) n _ _ walk.done hRoot
  have hStepsPlus2 : (runUntilRoot f (s.size * 3) (enter s p 0 0 acc)).2 + 2 ≤ 3 * R.length := by
    rw [Nat.mul_comm 3 R.length]
    exact Nat.le_trans (Nat.add_le_add_right hStepsLeN 2) hn
  have hStepsLe : (runUntilRoot f (s.size * 3) (enter s p 0 0 acc)).2 ≤ 3 * R.length :=
    Nat.le_trans (Nat.le_add_right _ 2) hStepsPlus2
  have hStoreEq : (traverse f s p acc).store = s := by
    unfold traverse
    rw [hFst]
    rfl
  obtain ⟨_, _, hAct, _⟩ := runUntilRoot_spec f (s.size * 3) (enter s p 0 0 acc)
  refine ⟨hFst, hStepsPlus2, hStepsLe, hStoreEq, hAct, ?_⟩
  intro m hm
  have hmLtN : m < n := Nat.lt_of_lt_of_le hm hStepsLeN
  have hSize : (step f (run f m (enter s p 0 0 acc))).store.size = s.size :=
    (step_size f _).trans (run_size f m (enter s p 0 0 acc))
  refine ⟨hSize, ?_⟩
  rcases walk.singleMut m hmLtN with hNoMut | ⟨idx, hIdxR, w, hSet⟩
  · exact .inl hNoMut
  · have hIdxLt : idx < s.size := List.mem_range.mp (ok.bounded hIdxR)
    exact .inr ⟨idx, hIdxR, hIdxLt, w, hSet, fun j hj => by rw [hSet]; exact read_other (Ne.symm hj)⟩

/-! Concrete binary branch with two differently tagged leaves. The ninth
word is outside the tree. A reversed sibling order changes the digest. -/
namespace Zipper.BinaryCheck

@[expose] def desc : GIDesc Unit :=
  ⟨[.done (fun _ => ()), .done (fun _ => ()),
    .recur (fun _ => ()) (.recur (fun _ => ()) (.done (fun _ => ())))]⟩

@[expose] def layout : desc.Layout
  | ⟨0,_⟩ => ⟨⟩
  | ⟨1,_⟩ => ⟨⟩
  | ⟨2,_⟩ => ⟨⟩
  | ⟨n+3,h⟩ => False.elim (Nat.not_lt_of_le (Nat.le_add_left 3 n) h)

@[expose] def firstTag : desc.Tag := ⟨0,by decide⟩
@[expose] def secondTag : desc.Tag := ⟨1,by decide⟩
def left : MuGIDesc desc () := .con firstTag ⟨PUnit.unit,rfl⟩ (fun j => PEmpty.elim j)
def right : MuGIDesc desc () := .con secondTag ⟨PUnit.unit,rfl⟩ (fun j => PEmpty.elim j)
@[expose] def root : desc.Tag := ⟨2,by decide⟩
def fork : MuGIDesc desc () := .con root ⟨⟨⟨⟩,⟨⟩,⟨⟩⟩,rfl⟩
  (fun q => Option.casesOn q left (fun _ => right))

def slab : CreditStore := #[pair 4 2,4,6,2,pair 2 0,0,pair 2 0,1,999]
def area := [0,1,2,3,4,5,6,7]
def digest : Visit := fun a _ tag => 10*a + tag

theorem digest_decimal : digest 12 0 3 = 123 ∧ digest 0 2 2 = 2 := ⟨rfl,rfl⟩

private theorem leaves :
    Represents layout slab left 4 [4,5] ∧ Represents layout slab right 6 [6,7] := by
  constructor
  · unfold left
    refine Represents.node firstTag _ _ 4 (fun _ => 0) (fun _ => []) (by decide) ?_ ?_
      (fun _ h => False.elim (Nat.not_lt_zero _ h)) ?_ ?_ (fun j => PEmpty.elim j) ?_
    all_goals try unfold cellWords
    all_goals rw [tagWords_single (by decide)]
    all_goals first | rfl | decide | intro j h; obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ h); rfl
  · unfold right
    refine Represents.node secondTag _ _ 6 (fun _ => 0) (fun _ => []) (by decide) ?_ ?_
      (fun _ h => False.elim (Nat.not_lt_zero _ h)) ?_ ?_ (fun j => PEmpty.elim j) ?_
    all_goals try unfold cellWords
    all_goals rw [tagWords_single (by decide)]
    all_goals first | rfl | decide | intro j h; obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ h); rfl

theorem binary_store : StoreTyped layout slab fork 0 area := by
  refine ⟨?_,by decide,?_⟩
  · unfold fork
    let ptr : (desc.branch root).Pos → UInt64 := fun j => Option.casesOn j 4 (fun _ => 6)
    let areas : (desc.branch root).Pos → List Nat := fun j => Option.casesOn j [4,5] (fun _ => [6,7])
    refine Represents.node _ _ _ 0 ptr areas (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · unfold cellWords
      rw [tagWords_single (by decide)]
      decide
    · unfold cellWords
      rw [tagWords_single (by decide)]
      rfl
    · intro j h
      match j with
      | 0 => rfl
      | 1 => rfl
      | n+2 => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 2 n) h)
    · rw [tagWords_single (by decide)]
      exact Nat.zero_lt_succ _
    · rw [tagWords_single (by decide)]
      intro j h
      obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ h)
      rfl
    · intro q
      cases q with
      | none => exact leaves.1
      | some j => exact leaves.2
    · unfold cellWords
      rw [tagWords_single (by decide)]
      rfl
  · intro i h
    exact List.mem_append_left [8] h

theorem binary_walk :
    Represents layout slab fork 0 area ∧
    ∃ n, Walk digest area n (enter slab 0 0 0 0) (leave slab 0 0 (spec layout digest fork 0)) := by
  obtain ⟨n,_,walk⟩ := traverse_in_frame digest binary_store.tree binary_store.unique slab
    (fun _ _ => rfl) 0 0
  exact ⟨binary_store.tree,n,walk⟩

def check : Bool :=
  let bank : SpaceBank .uniq := ⟨Array.replicate 9 0, 0, by decide, by decide⟩
  let tree := bank.carveAndWrite 8 (by decide) (fun j => read slab j.val)
  let ready := tree.carveAndWrite 1 (by decide) (fun _ => 777)
  let x := traverse digest ready.words 0 0
  x.returning && x.link.toNat == 0 && x.addr == 0 &&
    ready.cursor == 9 && (read x.store 8).toNat == 777 &&
    x.store.isEqv ready.words (fun a b => a.toNat == b.toNat) &&
    x.acc.toNat == 12 && x.acc.toNat == (spec layout digest fork 0).toNat

/-- The 9-word `slab` padded with zeros to 1,000,000 words. -/
def paddedSlab1M : CreditStore :=
  slab ++ Array.replicate (1000000 - slab.size) 0

theorem paddedSlab1M_size : paddedSlab1M.size = 1000000 ∧ paddedSlab1M.size * 3 = 3000000 := by
  have hs : paddedSlab1M.size = 1000000 := by
    rw [paddedSlab1M, Array.size_append, Array.size_replicate]
    decide
  exact ⟨hs, by omega⟩

theorem paddedSlab1M_left_store : StoreTyped layout paddedSlab1M left 4 [4, 5] := by
  have hSame : ∀ idx ∈ ([4, 5] : List Nat), paddedSlab1M[idx]? = slab[idx]? := by
    intro idx hIdx
    have hLt : idx < slab.size := by
      rcases List.mem_cons.mp hIdx with rfl | h2
      · decide
      · rcases List.mem_cons.mp h2 with rfl | hNil
        · decide
        · cases hNil
    rw [paddedSlab1M, Array.getElem?_append_left hLt]
  refine ⟨leaves.1.mono hSame, by decide, ?_⟩
  intro idx hIdx
  rw [List.mem_range, paddedSlab1M_size.1]
  rcases List.mem_cons.mp hIdx with rfl | h2
  · omega
  · rcases List.mem_cons.mp h2 with rfl | hNil
    · omega
    · cases hNil

private theorem leaf_early_halt_of_prefix (s : CreditStore)
    (hSize : s.size = 1000000)
    (h4 : s[4]? = some (pair 2 0))
    (h5 : s[5]? = some 0)
    (hTyped : StoreTyped layout s left 4 [4, 5]) :
    let res := runUntilRoot digest (s.size * 3) (enter s 4 0 0 0)
    s.size = 1000000 ∧
    s.size * 3 = 3000000 ∧
    res.1 = leave s 4 0 (spec layout digest left 0) ∧
    res.2 = 1 ∧
    res.2 ≤ 12 ∧
    (traverse digest s 4 0).store = s := by
  have hMul : s.size * 3 = 3000000 := by omega
  have hFuel : 2 ≤ s.size * 3 := by omega
  have hRd4 : read s 4 = pair 2 0 := by simp [read, h4]
  have hRd5 : read s 5 = 0 := by simp [read, h5]
  have hStep1 : step digest (enter s 4 0 0 0) = leave s 4 0 0 := by
    simp [step, transition, enter, leave, hRd4, hRd5,
      (unpack (by decide : 2 < radix) (by decide : 0 < radix)).2, digest]
  have hSpec : spec layout digest left 0 = 0 := by
    unfold spec left
    rw [MuGIDesc.elim_con]
    rw [tagWords_single (by decide)]
    rfl
  have hRun : runUntilRoot digest (s.size * 3) (enter s 4 0 0 0) = (leave s 4 0 0, 1) :=
    runUntilRoot_eq_one_of_step_done digest hFuel rfl hStep1 (by simp [leave, high])
  refine ⟨hSize, hMul, ?_, ?_, ?_, ?_⟩
  · rw [hRun, hSpec]
  · rw [hRun]
  · rw [hRun]
    exact (by decide : (1 : Nat) ≤ 12)
  · exact (zipper_runUntilRoot_footprint_bound_and_exact_restore digest 0 hTyped).2.2.2.1

/-- In a 1,000,000-word slab (fuel `3,000,000`), traversing the two-word leaf at `[4, 5]` stops
after one transition and restores the slab. -/
theorem paddedSlab1M_early_halt_witness :
    let res := runUntilRoot digest (paddedSlab1M.size * 3) (enter paddedSlab1M 4 0 0 0)
    paddedSlab1M.size = 1000000 ∧
    paddedSlab1M.size * 3 = 3000000 ∧
    res.1 = leave paddedSlab1M 4 0 (spec layout digest left 0) ∧
    res.2 = 1 ∧
    res.2 ≤ 12 ∧
    (traverse digest paddedSlab1M 4 0).store = paddedSlab1M := by
  have h4 : paddedSlab1M[4]? = some (pair 2 0) := by
    have hLt : 4 < slab.size := by decide
    rw [paddedSlab1M, Array.getElem?_append_left hLt]
    rfl
  have h5 : paddedSlab1M[5]? = some 0 := by
    have hLt : 5 < slab.size := by decide
    rw [paddedSlab1M, Array.getElem?_append_left hLt]
    rfl
  exact leaf_early_halt_of_prefix paddedSlab1M paddedSlab1M_size.1 h4 h5 paddedSlab1M_left_store

end Zipper.BinaryCheck

namespace Zipper.IndexedCheck

@[expose] def desc : GIDesc Bool :=
  ⟨[.done (fun _ => false), .recur (fun _ => false) (.done (fun _ => true))]⟩

@[expose] def layout : desc.Layout
  | ⟨0, _⟩ => ⟨⟩
  | ⟨1, _⟩ => ⟨⟩
  | ⟨n + 2, h⟩ => False.elim (Nat.not_lt_of_le (Nat.le_add_left 2 n) h)

@[expose] def leafTag : desc.Tag := ⟨0, by decide⟩
@[expose] def parentTag : desc.Tag := ⟨1, by decide⟩
def leaf : MuGIDesc desc false := .con leafTag ⟨PUnit.unit, rfl⟩ (fun j => PEmpty.elim j)
def parent : MuGIDesc desc true := .con parentTag ⟨⟨⟨⟩, ⟨⟩⟩, rfl⟩
  (fun q => Option.casesOn q leaf (fun j => PEmpty.elim j))

def slab : CreditStore := #[pair 3 1, 3, 1, pair 2 0, 0]
def area : List Nat := [0, 1, 2, 3, 4]

private theorem leaf_represents : Represents layout slab leaf 3 [3, 4] := by
  unfold leaf
  refine Represents.node leafTag _ _ 3 (fun _ => 0) (fun _ => []) (by decide) ?_ ?_
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) ?_ ?_ (fun j => PEmpty.elim j) ?_
  all_goals try unfold cellWords
  all_goals rw [tagWords_single (by decide)]
  all_goals first | rfl | decide | intro j h; obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ h); rfl

theorem parent_store : StoreTyped layout slab parent 0 area := by
  refine ⟨?_, by decide, ?_⟩
  · unfold parent
    let ptr : (desc.branch parentTag).Pos → UInt64 := fun _ => 3
    let areas : (desc.branch parentTag).Pos → List Nat := fun _ => [3, 4]
    refine Represents.node _ _ _ 0 ptr areas (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · unfold cellWords
      rw [tagWords_single (by decide)]
      decide
    · unfold cellWords
      rw [tagWords_single (by decide)]
      rfl
    · intro j h
      match j with
      | 0 => rfl
      | n + 1 => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 1 n) h)
    · rw [tagWords_single (by decide)]
      exact Nat.zero_lt_succ _
    · rw [tagWords_single (by decide)]
      intro j h
      obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ h)
      rfl
    · intro q
      cases q with
      | none => exact leaf_represents
      | some j => exact PEmpty.elim j
    · unfold cellWords
      rw [tagWords_single (by decide)]
      rfl
  · intro _ h
    exact h

end Zipper.IndexedCheck
end Aurora.Core.GIDesc
end
