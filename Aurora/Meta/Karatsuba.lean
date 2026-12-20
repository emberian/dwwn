module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.KripkeNbe
public import Aurora.Meta.Stage
public import Aurora.Core.ScalarWidth
public import Aurora.Proof.Soundcalc

/-!
# Three output commitments for multiplication in the cubic tower

Karatsuba's sum products make cancellation explicit in characteristic two.
Compute in the six base-field coordinates and reduce modulo Z³ + Z + 1.
The saving in committed width comes from delaying commitment until each
degree-two output has been formed. The baseline commits every partial product.
-/

public section
namespace Aurora.Meta.HigherOrderNbe

open Aurora.Core Aurora.Core.Syntax Aurora.Proof.Soundcalc

set_option autoImplicit false
set_option backward.match.sparseCases false

private theorem sumProduct_cancel (u v x y : GF2_64) :
    GF2_64.add (GF2_64.mul (GF2_64.add u v) (GF2_64.add x y)) (GF2_64.mul u x) =
    GF2_64.add (GF2_64.add (GF2_64.mul u y) (GF2_64.mul v x)) (GF2_64.mul v y) := by
  rw [← Stage.gf2_64_karatsuba_cross u v x y, GF2_64.add_assoc _ (GF2_64.mul v y),
      GF2_64.char2_add_self, GF2_64.add_zero]

/-- Each expression is a sum of three products of linear forms. The two
copies of a₁b₁ in the middle coefficient and a₂b₂ in the last cancel. -/
private theorem reducedProduct (a b : GF2_192) :
    let sp := fun u v x y => GF2_64.mul (GF2_64.add u v) (GF2_64.add x y)
    let p00 := GF2_64.mul a.c0 b.c0
    let p11 := GF2_64.mul a.c1 b.c1
    let d0 := GF2_64.add (GF2_64.add p00 (GF2_64.mul a.c1 b.c2)) (GF2_64.mul a.c2 b.c1)
    let d1 := GF2_64.add (GF2_64.add (sp a.c0 a.c1 b.c0 b.c1) p00) (sp a.c1 a.c2 b.c1 b.c2)
    let d2 := GF2_64.add (GF2_64.add (sp a.c0 a.c2 b.c0 b.c2) p00) p11
    GF2_192.mk d0 d1 d2 = GF2_192.mul a b := by
  dsimp only
  rw [sumProduct_cancel, sumProduct_cancel,
      GF2_64.add_assoc _ (GF2_64.mul a.c1 b.c1),
      GF2_64.add_comm (GF2_64.mul a.c1 b.c1), sumProduct_cancel]
  unfold GF2_192.mul
  congr 1
  · rw [← GF2_64.add_assoc, ← GF2_64.add_assoc]
  · rw [GF2_64.add_assoc _ (GF2_64.mul a.c2 b.c2) (GF2_64.mul a.c1 b.c1),
        GF2_64.add_comm (GF2_64.mul a.c2 b.c2) (GF2_64.mul a.c1 b.c1),
        ← GF2_64.add_assoc _ (GF2_64.mul a.c1 b.c1) (GF2_64.mul a.c2 b.c2),
        GF2_64.add_assoc (GF2_64.mul a.c0 b.c2),
        GF2_64.add_comm (GF2_64.mul a.c2 b.c0) (GF2_64.mul a.c1 b.c1),
        ← GF2_64.add_assoc (GF2_64.mul a.c0 b.c2)]

/-- Degree charge for a single identity test with a uniform challenge
from a binary field. The challenge width is independent of the limb width. -/
@[expose] def roundDegreeCharge {Sig : AlgSig} {Φ Δ p q a s}
    (bits : Nat) (t : Term Sig Φ Δ p q a s) : ExactRat :=
  (ExactRat.ofNat (costStaticCircuit t).maxDegree).divPow2 bits

/-- The caller provides two elements as their six base-field limbs. -/
@[expose] def ext3PhiCtxAt (s : SecrecyLabel) : IntCtx stdAlgSig :=
  List.replicate 6 (.alg StdRegime.gf2_64, s)

@[expose] def ext3PhiEnvAt (s : SecrecyLabel) (a b : GF2_192) : PhiEnv (ext3PhiCtxAt s) :=
  .cons a.c0 (.cons a.c1 (.cons a.c2 (.cons b.c0 (.cons b.c1 (.cons b.c2 .nil)))))

abbrev ext3PhiCtx := ext3PhiCtxAt .pub
abbrev ext3PhiEnv := ext3PhiEnvAt .pub

abbrev limbTy : Ty stdAlgSig := .alg StdRegime.gf2_64
abbrev limbsTy : Ty stdAlgSig := .prod limbTy (.prod limbTy limbTy)
abbrev limbGen (s : SecrecyLabel) : HoMTy stdAlgSig := .polyGen StdRegime.gf2_64 s limbTy
abbrev limbsGen (s : SecrecyLabel) : HoMTy stdAlgSig := .polyGen StdRegime.gf2_64 s limbsTy
abbrev LimbCode (s : SecrecyLabel) (Γ : List (HoMTy stdAlgSig)) :=
  HoMTerm stdAlgSig (ext3PhiCtxAt s) Γ (limbGen s)

namespace Cubic

variable {s : SecrecyLabel} {Γ : List (HoMTy stdAlgSig)}

abbrev a₀ : LimbCode s Γ := .codePhiVar (.here (SecrecyLabel.le_refl s))
abbrev a₁ : LimbCode s Γ := .codePhiVar (.there (.here (SecrecyLabel.le_refl s)))
abbrev a₂ : LimbCode s Γ := .codePhiVar (.there (.there (.here (SecrecyLabel.le_refl s))))
abbrev b₀ : LimbCode s Γ :=
  .codePhiVar (.there (.there (.there (.here (SecrecyLabel.le_refl s)))))
abbrev b₁ : LimbCode s Γ :=
  .codePhiVar (.there (.there (.there (.there (.here (SecrecyLabel.le_refl s))))))
abbrev b₂ : LimbCode s Γ :=
  .codePhiVar (.there (.there (.there (.there (.there (.here (SecrecyLabel.le_refl s)))))))

abbrev prod (u v : LimbCode s Γ) : LimbCode s Γ := .codeBin .mul 0xD0 0xD1 u v
abbrev plus (u v : LimbCode s Γ) : LimbCode s Γ := .codeBin .add 0 0 u v

abbrev sumProductTy (s : SecrecyLabel) : HoMTy stdAlgSig :=
  let t := limbGen s
  .mArr t (.mArr t (.mArr t (.mArr t t)))

/-- Generate the product of two sums. Reused by the next program through
a single higher-order parameter. -/
@[expose] def karatsubaSumProductHoM (s : SecrecyLabel) :
    HoMTerm stdAlgSig (ext3PhiCtxAt s) [] (sumProductTy s) :=
  .lam (.lam (.lam (.lam (prod
    (plus (.var (.there (.there (.there .here)))) (.var (.there (.there .here))))
    (plus (.var (.there .here)) (.var .here))))))

abbrev outputHub (tag : UInt64) (x : LimbCode s Γ) : LimbCode s Γ :=
  .codeLetHub tag x (.codeHub (.var .here))

/-- Commit three output forms in sequence. No intermediate product
is a commitment, and the only pair is the returned value. -/
@[expose] def karatsubaExt3HoMAt (s : SecrecyLabel) :
    HoMTerm stdAlgSig (ext3PhiCtxAt s) [] (limbsGen s) :=
  let sp (u v x y : LimbCode s [sumProductTy s]) : LimbCode s [sumProductTy s] :=
    .app (.app (.app (.app (.var .here) u) v) x) y
  let p00 : LimbCode s [sumProductTy s] := prod a₀ b₀
  let d0 := plus (plus p00 (prod a₁ b₂)) (prod a₂ b₁)
  let d1 := plus (plus (sp a₀ a₁ b₀ b₁) p00) (sp a₁ a₂ b₁ b₂)
  let d2 := plus (plus (sp a₀ a₂ b₀ b₂) p00) (prod a₁ b₁)
  .app (.lam (.codePair (outputHub 0xE300 d0)
    (.codePair (outputHub 0xE301 d1) (outputHub 0xE302 d2)))) (karatsubaSumProductHoM s)

/-- Read an already committed base-field coordinate. -/
abbrev wire (v : HoMVar stdAlgSig Γ (.hubAtom StdRegime.gf2_64 s)) :
    LimbCode s Γ := .codeHub (.var v)

/-- Commit all nine pairwise products once. In particular, both consumers
of a₁b₂, a₂b₁ and a₂b₂ read the same three wires. -/
@[expose] def schoolbookExt3HoMAt (s : SecrecyLabel) :
    HoMTerm stdAlgSig (ext3PhiCtxAt s) [] (limbsGen s) :=
  .codeLetHub 0xF00 (prod a₀ b₀) <|
  .codeLetHub 0xF01 (prod a₀ b₁) <|
  .codeLetHub 0xF02 (prod a₀ b₂) <|
  .codeLetHub 0xF10 (prod a₁ b₀) <|
  .codeLetHub 0xF11 (prod a₁ b₁) <|
  .codeLetHub 0xF12 (prod a₁ b₂) <|
  .codeLetHub 0xF20 (prod a₂ b₀) <|
  .codeLetHub 0xF21 (prod a₂ b₁) <|
  .codeLetHub 0xF22 (prod a₂ b₂) <|
    let p22 : LimbCode s _ := wire .here
    let p21 : LimbCode s _ := wire (.there .here)
    let p20 : LimbCode s _ := wire (.there (.there .here))
    let p12 : LimbCode s _ := wire (.there (.there (.there .here)))
    let p11 : LimbCode s _ := wire (.there (.there (.there (.there .here))))
    let p10 : LimbCode s _ := wire (.there (.there (.there (.there (.there .here)))))
    let p02 : LimbCode s _ := wire (.there (.there (.there (.there (.there (.there .here))))))
    let p01 : LimbCode s _ := wire (.there (.there (.there (.there (.there (.there (.there .here)))))))
    let p00 : LimbCode s _ := wire (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))
    .codePair (plus (plus p00 p12) p21)
      (.codePair (plus (plus (plus (plus p01 p10) p12) p21) p22)
        (plus (plus (plus p02 p11) p20) p22))

end Cubic

export Cubic (karatsubaSumProductHoM karatsubaExt3HoMAt schoolbookExt3HoMAt)

abbrev karatsubaExt3HoM := karatsubaExt3HoMAt .pub
abbrev schoolbookExt3HoM := schoolbookExt3HoMAt .pub

abbrev Ext3Term (s : SecrecyLabel) := Term stdAlgSig (ext3PhiCtxAt s) [] 0 0 limbsTy s

@[expose] def gf192PolyDTermAt (s : SecrecyLabel) : Ext3Term s :=
  stageHoM 0 .localProver (karatsubaExt3HoMAt s)

@[expose] def gf192Aff1TermAt (s : SecrecyLabel) : Ext3Term s :=
  stageHoM 0 .localProver (schoolbookExt3HoMAt s)

abbrev gf192PolyDTerm := gf192PolyDTermAt .pub
abbrev gf192Aff1Term := gf192Aff1TermAt .pub

/-- Compute the exact extension-field result and retain failure as failure. -/
@[expose] def runExt3 {s : SecrecyLabel} (t : Ext3Term s) (a b : GF2_192)
    (st : MachineState) : Option GF2_192 :=
  match (evalSem (ext3PhiEnvAt s a b) .nil st t).1 with
  | .ok (x, y, z) _ => some ⟨x, y, z⟩
  | .trapped .. => none

private theorem runExt3_stage {s : SecrecyLabel}
    (t : HoMTerm stdAlgSig (ext3PhiCtxAt s) [] (limbsGen s))
    (a b : GF2_192) (st : MachineState) :
    let v : GF2_64 × GF2_64 × GF2_64 := (denoteHoM (ext3PhiEnvAt s a b) .nil t).value
    runExt3 (stageHoM 0 .localProver t) a b st = some ⟨v.1,v.2.1,v.2.2⟩ := by
  have h := (stageHoM_evalSem_sound 0 .localProver t (ext3PhiEnvAt s a b) st).1
  unfold runExt3
  cases he : (evalSem (ext3PhiEnvAt s a b) .nil st (stageHoM 0 .localProver t)).1 with
  | trapped _ _ => rw [he] at h; exact False.elim h
  | ok v _ =>
    rw [he] at h
    exact congrArg (fun w : GF2_64 × GF2_64 × GF2_64 =>
      some (GF2_192.mk w.1 w.2.1 w.2.2)) h

theorem karatsuba_polyD_eval_at (s : SecrecyLabel) (a b : GF2_192) (st : MachineState) :
    runExt3 (gf192PolyDTermAt s) a b st = some (GF2_192.mul a b) :=
  (runExt3_stage (karatsubaExt3HoMAt s) a b st).trans (congrArg some (reducedProduct a b))

theorem schoolbook_aff1_eval_at (s : SecrecyLabel) (a b : GF2_192) (st : MachineState) :
    runExt3 (gf192Aff1TermAt s) a b st = some (GF2_192.mul a b) :=
  runExt3_stage (schoolbookExt3HoMAt s) a b st

private theorem evalSem_of_runExt3 {s : SecrecyLabel} (t : Ext3Term s) (a b : GF2_192)
    (st : MachineState) {v : GF2_192} (h : runExt3 t a b st = some v) :
    ∃ post, (evalSem (ext3PhiEnvAt s a b) .nil st t).1 = .ok (v.c0, v.c1, v.c2) post := by
  unfold runExt3 at h
  cases he : (evalSem (ext3PhiEnvAt s a b) .nil st t).1 with
  | trapped _ _ => rw [he] at h; contradiction
  | ok w post =>
    rw [he] at h
    have hv : GF2_192.mk w.1 w.2.1 w.2.2 = v := Option.some.inj h
    exact ⟨post, hv ▸ rfl⟩

theorem karatsuba_polyD_gf192_evalSem_eq_mul (a b : GF2_192) (st : MachineState) :
    let v := GF2_192.mul a b
    ∃ post, (evalSem (ext3PhiEnv a b) .nil st gf192PolyDTerm).1 = .ok (v.c0, v.c1, v.c2) post :=
  evalSem_of_runExt3 gf192PolyDTerm a b st (karatsuba_polyD_eval_at .pub a b st)

theorem schoolbook_aff1_gf192_evalSem_eq_mul (a b : GF2_192) (st : MachineState) :
    let v := GF2_192.mul a b
    ∃ post, (evalSem (ext3PhiEnv a b) .nil st gf192Aff1Term).1 = .ok (v.c0, v.c1, v.c2) post :=
  evalSem_of_runExt3 gf192Aff1Term a b st (schoolbook_aff1_eval_at .pub a b st)

/-- Count binary multiplications in a polynomial expression. Reject any
operation outside the form language instead of assigning it cost zero. -/
@[expose] def polynomialProducts? {Sig : AlgSig} {Φ Δ a s} : Expr Sig Φ Δ a s → Option Nat
  | .litAlg .. | .phiVar .. | .deltaVar .. => some 0
  | .algNeg e | .algScale _ e | .readCommitted e => polynomialProducts? e
  | .pair _ l r => do return (← polynomialProducts? l) + (← polynomialProducts? r)
  | .algBin op _ l r => do
    return (← polynomialProducts? l) + (← polynomialProducts? r) + (if op == .mul then 1 else 0)
  | _ => none

/-- Multiplication counts for each committed right-hand side and the
returned expression in straight-line polynomial code. -/
@[expose] def productTrace? {Sig : AlgSig} {Φ Δ p q a s} :
    Term Sig Φ Δ p q a s → Option (List Nat × Nat)
  | .ret _ e => do return ([], ← polynomialProducts? e)
  | .shiftCommit _ _ _ _ _ rhs k => do
    let (xs, out) ← productTrace? k
    return ((← polynomialProducts? rhs) :: xs, out)
  | _ => none

/-- Check the three compact core folds together. -/
private theorem karatsuba_profile (s : SecrecyLabel) :
    ((gf192PolyDTermAt s).committedScalarElems = 3 ∧
     (costStaticCircuit (gf192PolyDTermAt s)).committedCells = 3 ∧
     (costStaticCircuit (gf192PolyDTermAt s)).maxDegree = 2) ∧
    productTrace? (gf192PolyDTermAt s) = some ([3,3,3], 0) := by
  cases s <;> decide +kernel

private theorem schoolbook_profile (s : SecrecyLabel) :
    ((gf192Aff1TermAt s).committedScalarElems = 9 ∧
     (costStaticCircuit (gf192Aff1TermAt s)).committedCells = 9 ∧
     (costStaticCircuit (gf192Aff1TermAt s)).maxDegree = 2) ∧
    productTrace? (gf192Aff1TermAt s) = some (List.replicate 9 1, 0) := by
  cases s <;> decide +kernel

/-- Static costs of the generated terms, including the payload-aware fold. -/
theorem karatsuba_polyD_metrics (s : SecrecyLabel) :
    (gf192PolyDTermAt s).committedScalarElems = 3 ∧
    (costStaticCircuit (gf192PolyDTermAt s)).committedCells = 3 ∧
    (costStaticCircuit (gf192PolyDTermAt s)).maxDegree = 2 :=
  (karatsuba_profile s).1

theorem schoolbook_aff1_metrics (s : SecrecyLabel) :
    (gf192Aff1TermAt s).committedScalarElems = 9 ∧
    (costStaticCircuit (gf192Aff1TermAt s)).committedCells = 9 ∧
    (costStaticCircuit (gf192Aff1TermAt s)).maxDegree = 2 :=
  (schoolbook_profile s).1

theorem karatsuba_polyD_gf192_committedCells_eq_three :
    (costStaticCircuit gf192PolyDTerm).committedCells = 3 :=
  (karatsuba_polyD_metrics .pub).2.1

theorem karatsuba_polyD_gf192_maxDegree_eq_two :
    (costStaticCircuit gf192PolyDTerm).maxDegree = 2 :=
  (karatsuba_polyD_metrics .pub).2.2

theorem schoolbook_aff1_gf192_committedCells_eq_nine :
    (costStaticCircuit gf192Aff1Term).committedCells = 9 ∧
    (costStaticCircuit gf192Aff1Term).maxDegree = 2 :=
  (schoolbook_aff1_metrics .pub).2

/-- Under a common binary challenge field both identity tests have
the same degree charge. The concrete uniform-challenge root bound for
the cubic field is proved in AuroraSoundness.KaratsubaRound. -/
theorem gf192_round_charges (s : SecrecyLabel) (bits : Nat) :
    roundDegreeCharge bits (gf192PolyDTermAt s) = (ExactRat.ofNat 2).divPow2 bits ∧
    roundDegreeCharge bits (gf192Aff1TermAt s) = (ExactRat.ofNat 2).divPow2 bits := by
  unfold roundDegreeCharge
  rw [(karatsuba_polyD_metrics s).2.2, (schoolbook_aff1_metrics s).2.2]
  exact ⟨rfl,rfl⟩

/-- The residual trees have nine multiplications each. Three sums of
three products replace nine individually committed products. -/
theorem gf192_staged_product_counts (s : SecrecyLabel) :
    productTrace? (gf192PolyDTermAt s) = some ([3,3,3], 0) ∧
    productTrace? (gf192Aff1TermAt s) = some (List.replicate 9 1, 0) :=
  ⟨(karatsuba_profile s).2, (schoolbook_profile s).2⟩

/-- Three scalar slots versus nine, with exact multiplication and
an unchanged per-round degree bound at either secrecy label. -/
theorem karatsuba_polyD_gf192_scalar_width_and_rbr (s : SecrecyLabel)
    (a b : GF2_192) (st : MachineState) :
    (gf192PolyDTermAt s).committedScalarElems = 3 ∧
    (gf192Aff1TermAt s).committedScalarElems = 9 ∧
    (costStaticCircuit (gf192PolyDTermAt s)).maxDegree = 2 ∧
    (costStaticCircuit (gf192Aff1TermAt s)).maxDegree = 2 ∧
    runExt3 (gf192PolyDTermAt s) a b st = some (GF2_192.mul a b) ∧
    runExt3 (gf192Aff1TermAt s) a b st = some (GF2_192.mul a b) ∧
    roundDegreeCharge 192 (gf192PolyDTermAt s) = ExactRat.mkPos 2 (2 ^ 192) ∧
    roundDegreeCharge 192 (gf192Aff1TermAt s) = ExactRat.mkPos 2 (2 ^ 192) :=
  ⟨(karatsuba_polyD_metrics s).1, (schoolbook_aff1_metrics s).1,
   (karatsuba_polyD_metrics s).2.2, (schoolbook_aff1_metrics s).2.2,
   karatsuba_polyD_eval_at s a b st, schoolbook_aff1_eval_at s a b st,
   gf192_round_charges s 192⟩

theorem karatsuba_hidden_witness :
    (gf192PolyDTermAt .hid).committedScalarElems = 3 ∧
    ∀ (a b : GF2_192) (st : MachineState),
      runExt3 (gf192PolyDTermAt .hid) a b st = some (GF2_192.mul a b) :=
  ⟨(karatsuba_polyD_metrics .hid).1, karatsuba_polyD_eval_at .hid⟩

end Aurora.Meta.HigherOrderNbe
end
