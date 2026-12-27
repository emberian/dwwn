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
functions. A server receives the packed query and then a public challenge.
A malformed opening is distinct from an authenticated negative result.
Public rejection happens before decoding. Subsequent failures are local.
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

/-- Only the public first message, challenge and opening enter the check. -/
def checkedLimbs (S : VpirRingSketch κ d w r) (p : Nat) (s q : Packed κ d)
    (m : First κ d w r) (c : Nat) (x : SignedColumns d w) : Option (Fin w → Nat) :=
  if vpirPreDecryptRingVerify S q m c x then some (S.engine.decodeLimbs s p m.resp) else none

theorem checkedLimbs_reject (S : VpirRingSketch κ d w r) (p : Nat) (s q : Packed κ d)
    (m : First κ d w r) (c : Nat) (x : SignedColumns d w)
    (fail : vpirPreDecryptRingVerify S q m c x = false) :
    checkedLimbs S p s q m c x = none := by
  simp only [checkedLimbs, fail, Bool.false_eq_true, ↓reduceIte]

/-- Two accepting coins for one first message give exact decoding or a
short module relation. Only the honest evaluation needs a phase budget. -/
theorem checkedLimbs_exact_or_relation (S : VpirRingSketch κ d w r) (s q : Packed κ d)
    (db : Slot d → Fin w → Fp61) (p : Nat) (target : Slot d)
    (Bks : Fin (κ + 1) → Nat) (Bq : Nat)
    (ok : S.engine.BoundedPhases s q p target Bks Bq) (plain : ∀ i l, (db i l).val < p)
    (budget : finMaxNat (S.engine.epochPirBudget q db Bks Bq) < fp61Mod / (2 * p))
    (header : S.header = commit S.probe (columns db)) (hd : Short S.params.database (columns db))
    (m : First κ d w r) (c c' : Nat) (x y : SignedColumns d w) (ne : c ≠ c') (out : Fin w → Nat)
    (read : checkedLimbs S p s q m c x = some out)
    (second : vpirPreDecryptRingVerify S q m c' y = true) :
    out = (fun l => (db target l).val) ∨
      ∃ l, IsModuleSisKernelSol fp61Mod S.probe (2 * S.params.bound) (delta db c c' x y l) ∧
        2 * vecInfNorm (delta db c c' x y l) < fp61Mod := by
  unfold checkedLimbs at read
  split at read
  · rename_i pass
    cases read
    rcases vpirPreDecrypt_sound_or_sis_relation S db header hd q m c c' x y ne pass second with
      eq | relation
    · rw [eq]
      exact .inl (S.engine.epochPir_round_exact s q db p target Bks Bq ok plain budget)
    · exact .inr relation
  · contradiction

open VpirRingSketch.Example in
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
/-- The two accepting coins, phase budget, authenticated database and
actual decoded output coexist for the noisy full-width query. -/
theorem checkedLimbs_honest_witness :
    let Bks : Fin 3 → Nat := fun j => if j = 0 then 1 else 0
    e.BoundedPhases s q 16 (1,1) Bks 1 ∧ (∀ i l, (db i l).val < 16) ∧
      finMaxNat (e.epochPirBudget q db Bks 1) < fp61Mod / (2 * 16) ∧
      sketch.header = commit sketch.probe (columns db) ∧ Short sketch.params.database (columns db) ∧
      (2 : Nat) ≠ 5 ∧ vpirPreDecryptRingVerify sketch q server.first 5 (server.respond 5) = true ∧
      checkedLimbs sketch 16 s q server.first 2 (server.respond 2) =
        some (fun l => (db (1,1) l).val) := by
  intro Bks
  have ok : e.BoundedPhases s q 16 (1,1) Bks 1 := by
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · have column (j : Fin 3) :
          (e.keyError s (0,0) j (0,0)).centeredAbs ≤ Bks j := by
        decide +revert
      exact fun _ j _ => column j
    · rintro ⟨a,b⟩
      decide +revert
  have plain : ∀ i l, (db i l).val < 16 := by
    rintro ⟨a,b⟩ l
    decide +revert
  have budget : finMaxNat (e.epochPirBudget q db Bks 1) < fp61Mod / (2 * 16) := by decide
  obtain ⟨header,hd,_,_,_,ne,_,_,pass,second⟩ := two_transcript_witness
  refine ⟨ok,plain,budget,header,hd,ne,second,?_⟩
  rw [checkedLimbs, ite_eq_left pass]
  exact congrArg some (e.epochPir_round_exact s q db 16 (1,1) Bks 1 ok plain budget)

/-- The local preparation algorithm maps a 400-bit key to the private
lookup ciphertext. The coin is drawn after receiving the first message. -/
def resolveActive400 (book : PetnameBook) (a : Authority) (receipt : Hash256)
    (name : NameLocator) (header : DirectoryHeader400)
    (T : ToprfQuorum t N n) (roundMod : Nat)
    (replies : Hash256 → Option (Fin T.size → NegacyclicElem n))
    (S : VpirRingSketch κ d w r) (plainMod : Nat) (s : Packed κ d)
    (prepare : DirectoryKey → Packed κ d) (mirror : Packed κ d → Server κ d w r)
    (coin : Packed κ d → First κ d w r → Nat)
    (decode : (Fin w → Nat) → Option Opening400) : Option (Option Record400) :=
  resolve400 book a receipt (thresholdNameKey T roundMod replies) name header fun k =>
    let q := prepare k
    let z := mirror q
    let c := coin q z.first
    (checkedLimbs S plainMod s q z.first c (z.respond c)).bind decode

end Aurora.Protocol.Naming
end
