module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Naming.PackedRingSketch
public import Aurora.Protocol.Naming.ShortCoefficientToprf
public import Aurora.Protocol.Naming.SortedGapDirectory

/-!
# Authenticated lookup of a full-width name

The client holds the name, local book, phase key, encoding and decoding
functions. A server receives only the packed query. In particular, merging
a malformed opening with a negative result is forbidden. Public rejection
happens before decoding and all subsequent failures are local.
-/

@[expose] public section

namespace Aurora.Protocol.Naming

open Aurora.Core.Syntax Aurora.Prelude Aurora.Proof.LatticeBackends
open Aurora.Exec.KeccakDuplexMerkle Aurora.Protocol.CustodyAndSettlement
open VpirRingSketch

variable {κ d w r t N n : Nat}

/-- The output domain commits to all rounded coefficients in order. The
coefficient count is determined by the length, with eight bytes per symbol. -/
def roundedNameKey (h : Hash256) (p : Nat) (x : Fin n → Nat) : Option DirectoryKey :=
  if 1 < p ∧ p ≤ fp61Mod ∧ (∀ i, x i < p) then
    let body := leBytes 8 p ++ (List.finRange n).flatMap (fun i => leBytes 8 (x i))
    some (scopedKey400 (sha3_256Bytes
      ("Aurora/toprf/name/v1".toUTF8 ++ hash256ToBytes h ++ body.toByteArray)))
  else none

/-- The reply provider authenticates and unblinds the returned shares.
An absent quorum fails closed. The two scoped modes never invoke it. -/
def thresholdNameKey (T : ToprfQuorum t N n) (p : Nat)
    (replies : Hash256 → Option (Fin T.size → NegacyclicElem n))
    (h : Hash256) : Option DirectoryKey :=
  (replies h).bind fun v => roundedNameKey h p (toprfEval T p v)

theorem thresholdNameKey_independent {p Bcoeff Berr : Nat} (T U : ToprfQuorum t N n)
    (h : Hash256) (u secret : NegacyclicElem n)
    (shares noise₁ noise₂ : Fin N → NegacyclicElem n) (msg : Fin n → Fin p)
    (align : ToprfAligned p u secret msg)
    (hT : T.Admissible p Bcoeff Berr shares secret noise₁)
    (hU : U.Admissible p Bcoeff Berr shares secret noise₂) :
    thresholdNameKey T p (fun _ => some (toprfReplies T u shares noise₁)) h =
    thresholdNameKey U p (fun _ => some (toprfReplies U u shares noise₂)) h := by
  exact congrArg (roundedNameKey h p)
    (toprfEval_quorum_independent T U u secret shares noise₁ noise₂ msg align hT hU)

/-- A single public abort decision gates the use of the phase key. -/
def checkedLimbs (S : VpirRingSketch κ d w r) (p : Nat) (s q : Packed κ d)
    (resp : Fin w → Packed κ d) : Option (Fin w → Nat) :=
  if vpirPreDecryptRingVerify S q resp then some (S.engine.decodeLimbs s p resp) else none

theorem checkedLimbs_reject (S : VpirRingSketch κ d w r) (p : Nat) (s q : Packed κ d)
    (resp : Fin w → Packed κ d) (fail : vpirPreDecryptRingVerify S q resp = false) :
    checkedLimbs S p s q resp = none := by
  simp only [checkedLimbs, fail, Bool.false_eq_true, ↓reduceIte]

/-- Accepted active replies decode to the selected record or give a short,
nonzero modular relation. The phase hypothesis applies only to the honest
evaluation keys and input, never to the mirror's proposed response. -/
theorem checkedLimbs_exact_or_relation (e : BsgsSubringEngine κ d) (s q : Packed κ d)
    (db : Slot d → Fin w → Fp61) (p : Nat) (target : Slot d)
    (Bks : Fin (κ + 1) → Nat) (Bq : Nat)
    (ok : e.BoundedPhases s q p target Bks Bq) (plain : ∀ i l, (db i l).val < p)
    (budget : finMaxNat (e.epochPirBudget q db Bks Bq) < fp61Mod / (2 * p))
    (A : ModuleSisMatrix r w d) (hr : ModuleRankSafe r) (B : Nat) (hb : 2 * B < fp61Mod)
    (range : InRange B (e.epochPir q db)) (resp : Fin w → Packed κ d) (out : Fin w → Nat)
    (read : checkedLimbs (build e A hr B hb db) p s q resp = some out) :
    out = (fun l => (db target l).val) ∨ ∃ g j, IsModuleSisKernelSol fp61Mod A (2 * B)
      (vecSub (slice resp g j) (slice (e.epochPir q db) g j)) := by
  unfold checkedLimbs at read
  split at read
  · rename_i pass
    cases read
    rcases vpirPreDecrypt_sound_or_sis_relation _ q resp _ pass
      (vpirPreDecrypt_complete e A hr B hb db q range) with eq | relation
    · subst resp
      exact .inl (e.epochPir_round_exact s q db p target Bks Bq ok plain budget)
    · exact .inr relation
  · contradiction

/-- The local preparation algorithm maps a 400-bit key to the private
lookup ciphertext. Only the public ciphertext is passed to the mirror. -/
def resolveActive400 (book : PetnameBook) (a : Authority) (receipt : Hash256)
    (name : NameLocator) (header : DirectoryHeader400)
    (T : ToprfQuorum t N n) (roundMod : Nat)
    (replies : Hash256 → Option (Fin T.size → NegacyclicElem n))
    (S : VpirRingSketch κ d w r) (plainMod : Nat) (s : Packed κ d)
    (prepare : DirectoryKey → Packed κ d) (mirror : Packed κ d → Fin w → Packed κ d)
    (decode : (Fin w → Nat) → Option Opening400) : Option (Option Record400) :=
  resolve400 book a receipt (thresholdNameKey T roundMod replies) name header fun k =>
    let q := prepare k
    (checkedLimbs S plainMod s q (mirror q)).bind decode

end Aurora.Protocol.Naming
end
