namespace Aurora.Clean

/-! Statements aurora-lint must leave alone, in default mode and under `--strict-telescopes`. -/

-- Reflexivity and transitivity of a defined relation.
def Extends (a b : List Nat) : Prop := ∃ t, b = a ++ t
theorem Extends.refl (a : List Nat) : Extends a a := ⟨[], by simp⟩
theorem Extends.trans {a b c : List Nat} (h : Extends a b) (k : Extends b c) : Extends a c := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨u, rfl⟩ := k
  exact ⟨t ++ u, by simp⟩

-- An inductive relation with a diamond property: two premises that share a source.
inductive Red : Nat → Nat → Prop where
  | refl (a : Nat) : Red a a
  | dec (a : Nat) : Red (a + 1) a
theorem Red.diamond {a b c : Nat} (h : Red a b) (k : Red a c) : ∃ d, Red b d ∧ Red c d := by
  cases h with
  | refl => exact ⟨c, k, Red.refl c⟩
  | dec b =>
    cases k with
    | refl => exact ⟨b, Red.refl b, Red.dec b⟩
    | dec => exact ⟨b, Red.refl b, Red.refl b⟩

-- An invariant with an initial state and a preserving step.
def Inv (s : Nat × Nat) : Prop := s.1 ≤ s.2
def step (s : Nat × Nat) : Nat × Nat := (s.1, s.2 + 1)
theorem inv_init : Inv (0, 0) := Nat.le_refl 0
theorem step_preserves (s : Nat × Nat) (h : Inv s) : Inv (step s) := by
  unfold Inv at *; unfold step; simp; omega
theorem step_kat : step (1, 2) = (1, 3) := rfl

-- A proof-carrying record built by a real function, and a statement about what it builds.
structure Bounded where
  val : Nat
  ok : val < 100
def clamp (n : Nat) : Bounded := ⟨n % 100, Nat.mod_lt n (by decide)⟩
theorem clamp_idem (n : Nat) : (clamp (clamp n).val).val = (clamp n).val := by
  unfold clamp; simp

-- Two premises with no single producer, proved together by a consumer.
def IsEven (n : Nat) : Prop := n % 2 = 0
def IsBig (n : Nat) : Prop := 10 ≤ n
def half (n : Nat) : Nat := n / 2
theorem half_big (n : Nat) (h : IsEven n) (k : IsBig n) : 5 ≤ half n := by
  unfold IsEven at h; unfold IsBig at k; unfold half; omega
theorem half_twelve : 5 ≤ half 12 :=
  half_big 12 (rfl : 12 % 2 = 0) (by unfold IsBig; decide)

-- A predicate on lists established on a non-empty list.
def Sorted (xs : List Nat) : Prop := ∀ i j, i < j → j < xs.length → xs.getD i 0 ≤ xs.getD j 0
def firstLeLast (xs : List Nat) : Bool := xs.getD 0 0 ≤ xs.getD (xs.length - 1) 0
theorem sorted_pair : Sorted [1, 2] := by
  intro i j hij hj
  have hj' : j < 2 := hj
  have hi : i = 0 := by omega
  have hj2 : j = 1 := by omega
  subst hi; subst hj2; decide
theorem sorted_first_le_last (xs : List Nat) (h : Sorted xs) (hne : 1 < xs.length) :
    firstLeLast xs = true := by
  unfold firstLeLast
  have := h 0 (xs.length - 1) (by omega) (by omega)
  simpa using this

end Aurora.Clean
