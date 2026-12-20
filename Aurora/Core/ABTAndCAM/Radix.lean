module
public section
namespace Aurora.Core.ABT

/-- A sparse radix index. Valid arena handles require at most 31 steps.
Use the low bit first so dense prefixes share all their internal paths. -/
inductive NatIndex (V : Type) where
  | empty
  | fork (slot : Option V) (lo hi : NatIndex V)
  deriving DecidableEq, Repr

namespace NatIndex

variable {V : Type}

@[expose] def bits : Nat → Nat → List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | n + 1, i + 1 => ((i+1) % 2 == 1) :: bits n ((i+1) / 2)

private def number : List Bool → Nat
  | [] => 0
  | b :: bs => 2 * number bs + if b then 1 else 0

private theorem number_bits (n i : Nat) (h : i ≤ n) : number (bits n i) = i := by
  induction n generalizing i with
  | zero => have : i = 0 := by omega
            rw [this]; rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [bits, number, ih _ (by omega)]
      simp only [beq_iff_eq]
      split <;> omega

@[expose] def lookup : NatIndex V → List Bool → Option V
  | .empty, _ => none
  | .fork v _ _, [] => v
  | .fork _ l r, b :: bs => lookup (if b then r else l) bs

@[expose] def put : NatIndex V → List Bool → V → NatIndex V
  | .empty, [], x => .fork (some x) .empty .empty
  | .fork _ l r, [], x => .fork (some x) l r
  | .empty, false :: bs, x => .fork none (put .empty bs x) .empty
  | .empty, true :: bs, x => .fork none .empty (put .empty bs x)
  | .fork v l r, false :: bs, x => .fork v (put l bs x) r
  | .fork v l r, true :: bs, x => .fork v l (put r bs x)

theorem lookup_put (m : NatIndex V) (bs cs : List Bool) (x : V) :
    (put m bs x).lookup cs = if bs = cs then some x else m.lookup cs := by
  induction bs generalizing m cs with
  | nil => cases m <;> cases cs <;> simp [lookup,put]
  | cons b bs ih =>
    cases cs with
    | nil => cases m <;> cases b <;> simp [lookup,put]
    | cons c cs => cases b <;> cases c <;> cases m <;> simp [lookup,put,ih]

@[expose] def get? (m : NatIndex V) (i : Nat) := m.lookup (bits i i)

@[expose] def insert (m : NatIndex V) (i : Nat) (x : V) := m.put (bits i i) x

@[simp] theorem get?_empty (i : Nat) : (empty : NatIndex V).get? i = none := by
  simp [get?, lookup]

theorem get?_insert (m : NatIndex V) (i j : Nat) (x : V) :
    (m.insert i x).get? j = if i = j then some x else m.get? j := by
  have eq : bits i i = bits j j ↔ i = j := by
    constructor
    · intro h
      have hh := congrArg number h
      simpa only [number_bits _ _ (Nat.le_refl _)] using hh
    · intro h; rw [h]
  simp [get?,insert,lookup_put,eq]


instance : EmptyCollection (NatIndex V) := ⟨.empty⟩

instance : Membership Nat (NatIndex V) := ⟨fun m i => (m.get? i).isSome⟩

instance (m : NatIndex V) (i : Nat) : Decidable (i ∈ m) :=
  inferInstanceAs (Decidable ((m.get? i).isSome = true))

instance : GetElem? (NatIndex V) Nat V (fun m i => i ∈ m) where
  getElem m i h := (m.get? i).get h
  getElem? m i := m.get? i

variable {m : NatIndex V} {i j : Nat} {x : V}

@[simp] theorem getElem?_empty : (∅ : NatIndex V)[i]? = none := get?_empty _

theorem getElem?_insert :
    (m.insert i x)[j]? = if i == j then some x else m[j]? := by
  simp only [beq_iff_eq]
  exact get?_insert m i j x

@[simp] theorem getElem?_insert_self : (m.insert i x)[i]? = some x := by
  simp [getElem?_insert]

theorem mem_iff_isSome_getElem? : i ∈ m ↔ m[i]?.isSome := Iff.rfl

theorem mem_insert : j ∈ m.insert i x ↔ i == j ∨ j ∈ m := by
  rw [mem_iff_isSome_getElem?, getElem?_insert,mem_iff_isSome_getElem?]
  cases i == j <;> simp

@[simp] theorem not_mem_empty : i ∉ (∅ : NatIndex V) := by
  simp [mem_iff_isSome_getElem?]

/-- A b-bit key traverses at most b edges, independent of table size. -/
theorem bits_length (b i : Nat) (h : i < 2^b) (fuel : Nat) :
    (bits fuel i).length ≤ b := by
  induction b generalizing i fuel with
  | zero =>
    have : i = 0 := by simpa using h
    subst i
    cases fuel <;> simp [bits]
  | succ b ih =>
    cases fuel with
    | zero => simp [bits]
    | succ fuel =>
      cases i with
      | zero => simp [bits]
      | succ i =>
        rw [bits,List.length_cons,Nat.add_le_add_iff_right]
        rw [Nat.pow_succ] at h
        exact ih _ (by omega) _

end NatIndex
end Aurora.Core.ABT
end
