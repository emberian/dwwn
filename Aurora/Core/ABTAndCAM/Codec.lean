module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ABTAndCAM.Kernel

public section
namespace Aurora.Core.ABT

/-! ## 6. `CamSummary64v2` — 5b Tag | 3b Flags (`hasHid`, `hasGhost`, `sealSym`) | +1-Shifted `freeDepth16` | `hash40` -/

open Aurora.Prelude

/-- First-order declarative challenge-decoding codec replacing opaque host closures across both
24-tag `AuroraOp` and `Aurora.Core.Syntax.Term.squeezeChallenge`. -/
inductive ChallengeCodec where
  | gf2
  | gf2_64
  | gf2_192
  | fp61
  | cycloModQ
  | intRing
  deriving DecidableEq, Repr, Inhabited

namespace ChallengeCodec

/-- Number of 64-bit Fiat-Shamir sponge words consumed by each challenge codec. -/
@[expose] def wordCount : ChallengeCodec → Nat
  | .gf2       => 1
  | .gf2_64    => 1
  | .gf2_192   => 3
  | .fp61      => 1
  | .cycloModQ => 4
  | .intRing   => 1

/-- Canonical 64-bit domain-separation tag word for each `ChallengeCodec`. -/
@[expose] def tagWord : ChallengeCodec → UInt64
  | .gf2       => 1
  | .gf2_64    => 2
  | .gf2_192   => 3
  | .fp61      => 4
  | .cycloModQ => 5
  | .intRing   => 6

end ChallengeCodec

/-- All-ones is a continuation word worth 2^64 - 1. Every representable
in-memory list length below that needs only one word. -/
@[expose] def countBase : Nat := 18446744073709551615

@[expose] def encodeCount (n : Nat) : List UInt64 :=
  List.replicate (n / countBase) 0xffffffffffffffff ++ [UInt64.ofNat (n % countBase)]

private theorem count_parts (i j : Nat) (x y : UInt64) (xs ys : List UInt64)
    (hx : x ≠ 0xffffffffffffffff) (hy : y ≠ 0xffffffffffffffff)
    (h : List.replicate i 0xffffffffffffffff ++ x :: xs =
         List.replicate j 0xffffffffffffffff ++ y :: ys) :
    i = j ∧ x = y ∧ xs = ys := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨rfl, List.cons.inj h⟩
    | succ j => exact False.elim (hx (List.cons.inj h).1)
  | succ i ih =>
    cases j with
    | zero => exact False.elim (hy (List.cons.inj h.symm).1)
    | succ j =>
      obtain ⟨rfl, ht⟩ := ih j (List.cons.inj h).2
      exact ⟨rfl, ht⟩

private theorem count_cancel (a b : Nat) (xs ys : List UInt64)
    (h : encodeCount a ++ xs = encodeCount b ++ ys) : a = b ∧ xs = ys := by
  have small (n : Nat) : n % countBase < countBase := Nat.mod_lt _ (by decide)
  have exactRem (n : Nat) : (UInt64.ofNat (n % countBase)).toNat = n % countBase := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.lt_trans (small n) (by decide))
  have ne (n : Nat) : UInt64.ofNat (n % countBase) ≠ 0xffffffffffffffff :=
    fun he => Nat.ne_of_lt (small n) ((exactRem n).symm.trans (congrArg UInt64.toNat he))
  simp only [encodeCount, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hq, hr, ht⟩ := count_parts _ _ _ _ _ _ (ne a) (ne b) h
  have hm := (exactRem a).symm.trans ((congrArg UInt64.toNat hr).trans (exactRem b))
  refine ⟨?_, ht⟩
  calc a = a % countBase + countBase * (a / countBase) := (Nat.mod_add_div _ _).symm
       _ = b := by rw [hq, hm, Nat.mod_add_div]

/-- Least significant limb first, with zero represented by the empty vector. -/
@[expose] def natLimbs (n : Nat) : List UInt64 :=
  if n = 0 then [] else UInt64.ofNat n :: natLimbs (n / 18446744073709551616)
termination_by n
decreasing_by omega

private def fromLimbs : List UInt64 → Nat
  | [] => 0
  | w :: ws => w.toNat + 18446744073709551616 * fromLimbs ws

private theorem fromLimbs_natLimbs (n : Nat) : fromLimbs (natLimbs n) = n := by
  rw [natLimbs]
  split
  · subst n; rfl
  · rw [fromLimbs, fromLimbs_natLimbs, UInt64.toNat_ofNat']
    exact Nat.mod_add_div n 18446744073709551616
termination_by n
decreasing_by omega

@[expose] def encodeNatLimbs (n : Nat) : List UInt64 :=
  let limbs := natLimbs n
  encodeCount limbs.length ++ limbs

theorem encodeNatLimbs_append_injective {a b : Nat} {xs ys : List UInt64}
    (h : encodeNatLimbs a ++ xs = encodeNatLimbs b ++ ys) : a = b ∧ xs = ys := by
  simp only [encodeNatLimbs, List.append_assoc] at h
  obtain ⟨hl, ht⟩ := count_cancel _ _ _ _ h
  obtain ⟨he, hs⟩ := List.append_inj ht hl
  exact ⟨by simpa only [fromLimbs_natLimbs] using congrArg fromLimbs he, hs⟩

theorem encodeNatLimbs_injective {a b : Nat}
    (h : encodeNatLimbs a = encodeNatLimbs b) : a = b :=
  (encodeNatLimbs_append_injective (congrArg (· ++ ([] : List UInt64)) h)).1

@[expose] def encodeNatList (xs : List Nat) : List UInt64 :=
  encodeNatLimbs xs.length ++ xs.flatMap encodeNatLimbs

theorem encodeNatList_append_injective {as bs : List Nat} {xs ys : List UInt64}
    (h : encodeNatList as ++ xs = encodeNatList bs ++ ys) : as = bs ∧ xs = ys := by
  simp only [encodeNatList, List.append_assoc] at h
  obtain ⟨hl, ht⟩ := encodeNatLimbs_append_injective h
  clear h
  induction as generalizing bs with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
    cases bs with
    | nil => cases hl
    | cons b bs =>
      simp only [List.flatMap_cons, List.append_assoc] at ht
      obtain ⟨rfl, ht'⟩ := encodeNatLimbs_append_injective ht
      obtain ⟨rfl, rfl⟩ := ih (Nat.succ.inj hl) ht'
      exact ⟨rfl, rfl⟩

end Aurora.Core.ABT
end
