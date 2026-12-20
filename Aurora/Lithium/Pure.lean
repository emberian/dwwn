module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.Judges

/-!
# Pure obligations for Lithium

An open expression equality quantifies over every integer valuation. A program can
instantiate it at the environment produced by its loads. Certificate assertions
are closed implications. Their hypotheses remain explicit and are never assumed
by the spatial evaluator.
-/

public section
namespace Aurora.Lithium

open Aurora.Core.Judge
open Aurora.Proof.MBP (intRingModel)

@[expose] section
inductive PureExpr where
  | const (v : Int)
  | var (i : Nat)
  | add (a b : PureExpr)
  | sub (a b : PureExpr)
  | mul (a b : PureExpr)
  deriving DecidableEq, Repr
end

namespace PureExpr

@[expose] def eval (ρ : Nat → Int) : PureExpr → Int
  | .const v => v
  | .var i => ρ i
  | .add a b => eval ρ a + eval ρ b
  | .sub a b => eval ρ a - eval ρ b
  | .mul a b => eval ρ a * eval ρ b

/-- A trace instantiates the variables it actually bound. Missing loads remain
universally quantified, including when a program has no loads. -/
@[expose] def loadEnv (loads : Array UInt64) (ρ : Nat → Int) (i : Nat) : Int :=
  match loads[i]? with
  | some w => .ofNat w.toNat
  | none => ρ i

@[expose] def bindLoads (loads : Array UInt64) : PureExpr → PureExpr
  | .const v => .const v
  | .var i =>
    match loads[i]? with
    | some w => .const (.ofNat w.toNat)
    | none => .var i
  | .add a b => .add (bindLoads loads a) (bindLoads loads b)
  | .sub a b => .sub (bindLoads loads a) (bindLoads loads b)
  | .mul a b => .mul (bindLoads loads a) (bindLoads loads b)

theorem eval_bindLoads (loads : Array UInt64) (ρ : Nat → Int) : ∀ a : PureExpr,
    (a.bindLoads loads).eval ρ = a.eval (loadEnv loads ρ)
  | .const _ => rfl
  | .var i => by
    rw [bindLoads, eval, loadEnv]
    cases loads[i]? <;> rfl
  | .add a b => by
    rw [bindLoads, eval, eval_bindLoads loads ρ a, eval_bindLoads loads ρ b, eval]
  | .sub a b => by
    rw [bindLoads, eval, eval_bindLoads loads ρ a, eval_bindLoads loads ρ b, eval]
  | .mul a b => by
    rw [bindLoads, eval, eval_bindLoads loads ρ a, eval_bindLoads loads ρ b, eval]

/-- Term count and coefficient-plus-variable count before cancellation.
Check the second component before distributing products over sums. -/
@[expose] def expansion : PureExpr → Nat × Nat
  | .const _ => (1, 1)
  | .var _ => (1, 2)
  | .add a b | .sub a b =>
    let (p, u) := a.expansion
    let (q, v) := b.expansion
    (p + q, u + v)
  | .mul a b =>
    let (p, u) := a.expansion
    let (q, v) := b.expansion
    (p * q, u * q + p * (v - q))

/-- Emit signed terms into a suffix. Long chains of additions and subtractions
touch each operand once, regardless of association. Products need both factors
in full, and distribute only after the expansion budget check in the evaluator. -/
@[expose] def emitPoly (sign : Int) : PureExpr → Poly → Poly
  | .const v, tail => (sign * v, []) :: tail
  | .var i, tail => (sign, [i]) :: tail
  | .add a b, tail => emitPoly sign a (emitPoly sign b tail)
  | .sub a b, tail => emitPoly sign a (emitPoly (-sign) b tail)
  | .mul a b, tail =>
    (polyMul (emitPoly sign a []) (emitPoly 1 b [])).foldr List.cons tail

@[expose] def toPoly (a : PureExpr) : Poly := emitPoly 1 a []

private theorem evalSum (ρ : Nat → Int) : ∀ p q : Poly,
    polyEval ρ (p ++ q) = polyEval ρ p + polyEval ρ q
  | [], _ => (Int.zero_add _).symm
  | (c, m) :: p, q => by
    rw [List.cons_append, polyEval, polyEval, evalSum ρ p q, Int.add_assoc]

theorem eval_emitPoly (ρ : Nat → Int) : ∀ (a : PureExpr) (s : Int) (tail : Poly),
    polyEval ρ (emitPoly s a tail) = s * a.eval ρ + polyEval ρ tail
  | .const _, _, _ => by rw [emitPoly, polyEval, evalMonom, Int.mul_one, eval]
  | .var _, _, _ => by rw [emitPoly, polyEval, evalMonom, evalMonom, Int.mul_one, eval]
  | .add a b, s, _ => by
    rw [emitPoly, eval_emitPoly ρ a s, eval_emitPoly ρ b s, eval, Int.mul_add, Int.add_assoc]
  | .sub a b, s, _ => by
    rw [emitPoly, eval_emitPoly ρ a s, eval_emitPoly ρ b (-s), eval, Int.mul_sub,
      Int.sub_eq_add_neg, Int.neg_mul, Int.add_assoc]
  | .mul a b, s, _ => by
    rw [emitPoly, List.foldr_cons_eq_append', evalSum, polyEval_polyMul,
      eval_emitPoly ρ a s, eval_emitPoly ρ b 1, polyEval, Int.add_zero, Int.add_zero,
      Int.one_mul, eval, Int.mul_assoc]

theorem eval_toPoly (ρ : Nat → Int) (a : PureExpr) : polyEval ρ a.toPoly = a.eval ρ := by
  rw [toPoly, eval_emitPoly, polyEval, Int.add_zero, Int.one_mul]

/-- Bind the target to the difference of the *requested* expressions. -/
@[expose] def certifyEq (a b : PureExpr) (gens : List Poly) (proof : GrobnerCert) :
    CertCutPayload :=
  .grobner ⟨proof.claimId, gens, (a.sub b).toPoly⟩ proof

theorem certifyEq_sound (a b : PureExpr) (gens : List Poly) (proof : GrobnerCert)
    (h : CertCutMeaning (a.certifyEq b gens proof)) (ρ : Nat → Int)
    (hg : ∀ g ∈ gens, polyEval ρ g = 0) : a.eval ρ = b.eval ρ := by
  have hz : evalPolyInRing intRingModel ρ (a.sub b).toPoly = 0 :=
    h intRingModel ρ (fun g hm => (evalPolyInRing_int ρ g).trans (hg g hm))
  rw [evalPolyInRing_int, eval_toPoly, eval, Int.sub_eq_zero] at hz
  exact hz

/-- First-order signature for congruence certificates. Nullary symbols denote
natural literals, unary 0 reads a variable, unary n+1 denotes -(n+1), and
binary 0, 1 and 2 are the three arithmetic operations. -/
@[expose] def toGround : PureExpr → GroundTerm
  | .const (.ofNat n) => .sym n []
  | .const (.negSucc n) => .sym (n + 1) [.sym 0 []]
  | .var i => .sym 0 [.sym i []]
  | .add a b => .sym 0 [a.toGround, b.toGround]
  | .sub a b => .sym 1 [a.toGround, b.toGround]
  | .mul a b => .sym 2 [a.toGround, b.toGround]

@[expose] def model (ρ : Nat → Int) : GroundModel where
  carrier := Int
  interp tag args :=
    match args with
    | [] => .ofNat tag
    | [i] =>
      match tag with
      | 0 => ρ i.toNat
      | n + 1 => .negSucc n
    | [x, y] =>
      match tag with
      | 0 => x + y
      | 1 => x - y
      | 2 => x * y
      | _ => 0
    | _ => 0

theorem eval_toGround (ρ : Nat → Int) : ∀ a : PureExpr,
    (model ρ).eval a.toGround = a.eval ρ
  | .const (.ofNat _) | .const (.negSucc _) | .var _ => rfl
  | .add a b => congr (congrArg (fun x y : Int => x + y) (eval_toGround ρ a)) (eval_toGround ρ b)
  | .sub a b => congr (congrArg (fun x y : Int => x - y) (eval_toGround ρ a)) (eval_toGround ρ b)
  | .mul a b => congr (congrArg (fun x y : Int => x * y) (eval_toGround ρ a)) (eval_toGround ρ b)

@[expose] def certifyCc (a b : PureExpr) (hyps : List (PureExpr × PureExpr))
    (proof : CcCert) : CertCutPayload :=
  .cc ⟨proof.claimId, hyps.map fun p => (p.1.toGround, p.2.toGround),
    a.toGround, b.toGround⟩ proof

theorem certifyCc_sound (a b : PureExpr) (hyps : List (PureExpr × PureExpr))
    (proof : CcCert) (h : CertCutMeaning (a.certifyCc b hyps proof)) (ρ : Nat → Int)
    (hh : ∀ p ∈ hyps, p.1.eval ρ = p.2.eval ρ) : a.eval ρ = b.eval ρ := by
  rw [← eval_toGround, ← eval_toGround]
  apply h (model ρ)
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (eval_toGround ρ q.1).trans ((hh q hq).trans (eval_toGround ρ q.2).symm)

end PureExpr

@[expose] section
inductive PureClaim where
  | eqExpr (a b : PureExpr)
  | cert (payload : CertCutPayload)
  deriving DecidableEq, Repr
end

namespace PureClaim

@[expose] def Valid : PureClaim → Prop
  | .eqExpr a b => ∀ ρ, a.eval ρ = b.eval ρ
  | .cert payload => CertCutMeaning payload

/-- Open equality uses the empty ideal. Even without user-supplied cofactors,
the target is checked by normalization with the remaining budget. -/
@[expose] def check (c : PureClaim) (budget : Nat) : Bool :=
  match c with
  | .eqExpr a b =>
    if a.expansion.2 + b.expansion.2 ≤ budget then
      checkCertCutPayload .kernelOnly budget (a.certifyEq b [] ⟨0, []⟩)
    else false
  | .cert payload => checkCertCutPayload .kernelOnly budget payload

/-- Unspent budget following a successful check. The bounded scans avoid
materializing an unbounded cost for a shared congruence DAG. -/
@[expose] def remaining (c : PureClaim) (budget : Nat) : Nat :=
  match c with
  | .eqExpr a b => budget - (a.expansion.2 + b.expansion.2)
  | .cert (.lrat cl p) => ((lratWork cl p).run budget).getD 0
  | .cert (.farkas cl p) => budget - farkasWork cl.ineqs p.multipliers
  | .cert (.grobner cl p) => budget - grobnerCheckWork cl p
  | .cert (.cc cl p) => ((ccWork cl.hyps p.dag p.rootIdx).run budget).getD 0

theorem check_sound (c : PureClaim) (budget : Nat) : c.check budget = true → c.Valid := by
  intro h
  cases c with
  | eqExpr a b =>
    change (if a.expansion.2 + b.expansion.2 ≤ budget then
      checkCertCutPayload .kernelOnly budget (a.certifyEq b [] ⟨0, []⟩) else false) = true at h
    split at h
    · exact fun ρ => a.certifyEq_sound b [] ⟨0, []⟩
        (@checkCertCutPayload_sound .kernelOnly budget (a.certifyEq b [] ⟨0, []⟩) h)
        ρ (fun _ hm => nomatch hm)
    · cases h
  | cert payload => exact checkCertCutPayload_sound .kernelOnly budget payload h

/-- Certificate claims have their own universally bound variables. Only the
program expression form has free variables to be instantiated by a load. -/
@[expose] def rebind (c : PureClaim) (ρ : Nat → Int) : PureClaim :=
  match c with
  | .eqExpr a b => .eqExpr (.const (a.eval ρ)) (.const (b.eval ρ))
  | .cert p => .cert p

theorem valid_rebind_eqExpr (a b : PureExpr) (ρ : Nat → Int) :
    ((eqExpr a b).rebind ρ).Valid ↔ a.eval ρ = b.eval ρ :=
  ⟨fun h => h ρ, fun h _ => h⟩

@[expose] def bindLoads (c : PureClaim) (loads : Array UInt64) : PureClaim :=
  match c with
  | .eqExpr a b => .eqExpr (a.bindLoads loads) (b.bindLoads loads)
  | .cert p => .cert p

theorem valid_bindLoads_eqExpr (a b : PureExpr) (loads : Array UInt64) :
    ((eqExpr a b).bindLoads loads).Valid ↔
      ∀ ρ, a.eval (PureExpr.loadEnv loads ρ) = b.eval (PureExpr.loadEnv loads ρ) := by
  simp only [bindLoads, Valid, PureExpr.eval_bindLoads]

/-- A refutation of the hypotheses together with the negated conclusion.
The integer successor is essential for strict negation. -/
@[expose] def deriveGe (hyps : List LinIneq) (goal : LinIneq) (proof : FarkasCert) :
    PureClaim :=
  let counter : LinIneq := ⟨goal.coeffs.map (fun c => -c), -goal.rhs + 1⟩
  .cert (.farkas ⟨proof.claimId, counter :: hyps⟩ proof)

private theorem evalLinNeg (ρ : Nat → Int) : ∀ (i : Nat) (cs : List Int),
    evalLinExpr ρ i (cs.map fun c => -c) = -evalLinExpr ρ i cs
  | _, [] => rfl
  | i, c :: cs => by
    rw [List.map_cons, evalLinExpr, evalLinExpr, evalLinNeg ρ (i+1) cs, Int.neg_mul, Int.neg_add]

theorem deriveGe_sound (hyps : List LinIneq) (goal : LinIneq) (proof : FarkasCert)
    (h : (deriveGe hyps goal proof).Valid) (ρ : Nat → Int) (hh : satisfiesAll ρ hyps) :
    satisfiesIneq ρ goal := by
  apply Int.le_of_not_gt
  intro bad
  apply h
  refine ⟨ρ, ?_⟩
  intro iq hm
  rcases List.mem_cons.mp hm with rfl | hm
  · change -goal.rhs + 1 ≤ evalLinExpr ρ 0 (goal.coeffs.map fun c => -c)
    rw [evalLinNeg, Int.add_one_le_iff]
    exact Int.neg_lt_neg bad
  · exact hh iq hm

@[expose] def deriveLit (hyps : CnfFormula) (goal : CnfLit) (proof : LratCert) :
    PureClaim :=
  .cert (.lrat ⟨proof.claimId, [goal.neg] :: hyps⟩ proof)

theorem deriveLit_sound (hyps : CnfFormula) (goal : CnfLit) (proof : LratCert)
    (h : (deriveLit hyps goal proof).Valid) (ρ : Nat → Bool) (hh : evalCnf ρ hyps = true) :
    evalLit ρ goal = true := by
  cases hg : evalLit ρ goal with
  | true => rfl
  | false =>
    have hc : evalCnf ρ ([goal.neg] :: hyps) = false := h ρ
    change ((evalLit ρ goal.neg || false) && evalCnf ρ hyps) = false at hc
    rw [evalLit_neg, hg, hh] at hc
    cases hc

end PureClaim

/-! ## Structural digests used by specification invalidation

Hash all limbs, constructor tags, and proof references. The cone comparison
also checks structural equality, so no injectivity premise is needed.
-/
namespace PureDigest
open Aurora.Core.ABT

@[expose] def mix (acc word : UInt64) : UInt64 :=
  CamSummary64.splitMix64 (acc ^^^ (word * 0x9e3779b97f4a7c15 + 0x517cc1b727220a95))

@[expose] def nat (v : Nat) : UInt64 :=
  if v < 18446744073709551616 then mix 0 (UInt64.ofNat v)
  else (encodeNatLimbs v).foldl mix 1

@[expose] def int : Int → UInt64
  | .ofNat n => mix 2 (nat n)
  | .negSucc n => mix 3 (nat n)

@[expose] def seq {α : Type} (digest : α → UInt64) (xs : List α) : UInt64 :=
  xs.foldl (fun acc x => mix acc (digest x)) (nat xs.length)

@[expose] def expr : PureExpr → UInt64
  | .const x => mix 4 (int x)
  | .var x => mix 5 (nat x)
  | .add a b => mix (mix 6 (expr a)) (expr b)
  | .sub a b => mix (mix 7 (expr a)) (expr b)
  | .mul a b => mix (mix 8 (expr a)) (expr b)

mutual
  @[expose] def ground : GroundTerm → UInt64
    | .sym tag args => mix (nat tag) (arguments args)
  @[expose] def arguments : List GroundTerm → UInt64
    | [] => 9
    | x :: xs => mix (mix 10 (ground x)) (arguments xs)
end

@[expose] def step : CcStep → UInt64
  | .hyp i => mix 11 (nat i)
  | .refl t => mix 12 (ground t)
  | .symm i => mix 13 (nat i)
  | .trans i j => mix (mix 14 (nat i)) (nat j)
  | .congSym tag idxs => mix (mix 15 (nat tag)) (seq nat idxs)

@[expose] def clause : CnfClause → UInt64 :=
  seq fun lit => mix (nat lit.var) (if lit.pos then 1 else 0)

@[expose] def poly : Poly → UInt64 :=
  seq fun term => mix (int term.1) (seq nat term.2)

@[expose] def payload : CertCutPayload → UInt64
  | .lrat c p =>
    [nat c.claimId, seq clause c.cnf, nat p.claimId,
      seq (fun s : LratStep => mix (clause s.newClause) (seq nat s.hints)) p.steps].foldl mix 16
  | .farkas c p =>
    [nat c.claimId, seq (fun i : LinIneq => mix (seq int i.coeffs) (int i.rhs)) c.ineqs,
      nat p.claimId, seq nat p.multipliers].foldl mix 17
  | .grobner c p =>
    [nat c.claimId, seq poly c.gens, poly c.target, nat p.claimId, seq poly p.cofactors].foldl mix 18
  | .cc c p =>
    [nat c.claimId, seq (fun h : GroundTerm × GroundTerm => mix (ground h.1) (ground h.2)) c.hyps,
      ground c.lhs, ground c.rhs, nat p.claimId, seq step p.dag, nat p.rootIdx].foldl mix 19

end PureDigest

open PureDigest in
@[expose] def PureClaim.digest : PureClaim → UInt64
  | .eqExpr a b => mix (mix 20 (expr a)) (expr b)
  | .cert p => mix 21 (payload p)

/-! ## Reduction witnesses for the four routes -/

@[expose] def samplePureIdentity : PureClaim :=
  .eqExpr (.mul (.add (.var 0) (.const 2)) (.var 1))
    (.add (.mul (.var 0) (.var 1)) (.mul (.const 2) (.var 1)))

theorem samplePureIdentity_ok : samplePureIdentity.check 32 = true := rfl

theorem samplePureIdentity_budget :
    samplePureIdentity.check 9 = false ∧ samplePureIdentity.remaining 32 = 22 := ⟨rfl, rfl⟩

/-- Assigning zero to all free variables would unsoundly accept this claim.
It is true after an actual load of zero, false for a load of one. -/
theorem pureEqExpr_open_variable :
    let c := PureClaim.eqExpr (.var 0) (.const 0)
    c.check 32 = false ∧ (c.rebind (fun _ => 0)).check 32 = true ∧
      (c.rebind (fun _ => 1)).check 32 = false := ⟨rfl, rfl, rfl⟩

theorem pure_loaded_zero_requires_binding :
    let c := PureClaim.eqExpr (.var 1) (.const 0)
    (c.bindLoads #[0]).check 32 = false ∧ (c.bindLoads #[7, 0]).check 32 = true ∧
      (c.bindLoads #[0, 7]).check 32 = false := ⟨rfl, rfl, rfl⟩

@[expose] def samplePureFarkas : PureClaim :=
  .deriveGe [⟨[1], 1⟩, ⟨[0, 1], 2⟩] ⟨[1, 1], 3⟩ ⟨1, [1, 1, 1]⟩

theorem samplePureFarkas_ok : samplePureFarkas.check 32 = true := rfl

@[expose] def samplePureCc : PureClaim :=
  .cert (PureExpr.certifyCc (.add (.var 0) (.const 1)) (.add (.var 1) (.const 1))
    [(.var 0, .var 1)] ⟨1, [.hyp 0, .refl (.sym 1 []), .congSym 0 [0, 1]], 2⟩)

theorem samplePureCc_ok : samplePureCc.check 32 = true := rfl

@[expose] def samplePureLrat : PureClaim :=
  .deriveLit [[⟨0, true⟩], [⟨0, false⟩, ⟨1, true⟩]] ⟨1, true⟩ ⟨1, [⟨[], [1, 2, 0]⟩]⟩

theorem samplePureLrat_ok : samplePureLrat.check 32 = true := rfl

theorem pureClaims_valid :
    samplePureIdentity.Valid ∧ samplePureFarkas.Valid ∧ samplePureCc.Valid ∧ samplePureLrat.Valid ∧
      CertCutMeaning (PureExpr.certifyEq (.mul (.var 0) (.var 0)) (.const 1)
        sampleGrobnerClaim.gens sampleGrobnerCert) :=
  ⟨samplePureIdentity.check_sound 32 samplePureIdentity_ok,
    samplePureFarkas.check_sound 32 samplePureFarkas_ok,
    samplePureCc.check_sound 32 samplePureCc_ok,
    samplePureLrat.check_sound 32 samplePureLrat_ok,
    @checkCertCutPayload_sound .kernelOnly 45
      (PureExpr.certifyEq (.mul (.var 0) (.var 0)) (.const 1)
        sampleGrobnerClaim.gens sampleGrobnerCert) rfl⟩

theorem pureClaim_changed_conclusion_refused :
    (PureClaim.deriveGe [⟨[1], 1⟩, ⟨[0, 1], 2⟩] ⟨[1, 1], 4⟩ ⟨1, [1, 1, 1]⟩).check 32 = false ∧
    (PureClaim.deriveLit [[⟨0, true⟩], [⟨0, false⟩, ⟨1, true⟩]] ⟨1, false⟩
      ⟨1, [⟨[], [1, 2, 0]⟩]⟩).check 32 = false := ⟨rfl, rfl⟩

/-- Apply all four certificates to satisfying models. Each implication has
an inhabited hypothesis set, including the two nonempty ideal generators. -/
theorem pureClaims_apply :
    let coords := fun i : Nat => if i = 0 then (1 : Int) else 2
    let equal := fun _ : Nat => (1 : Int)
    let bits := fun i : Nat => decide (i < 2)
    satisfiesIneq coords ⟨[1, 1], 3⟩ ∧
    evalLit bits ⟨1, true⟩ = true ∧
    (PureExpr.add (.var 0) (.const 1)).eval equal =
      (PureExpr.add (.var 1) (.const 1)).eval equal ∧
    (PureExpr.mul (.var 0) (.var 0)).eval equal = (PureExpr.const 1).eval equal := by
  intro coords equal bits
  refine ⟨PureClaim.deriveGe_sound [⟨[1], 1⟩, ⟨[0, 1], 2⟩] ⟨[1, 1], 3⟩ ⟨1, [1, 1, 1]⟩
      pureClaims_valid.2.1 coords ?_,
    PureClaim.deriveLit_sound [[⟨0, true⟩], [⟨0, false⟩, ⟨1, true⟩]] ⟨1, true⟩
      ⟨1, [⟨[], [1, 2, 0]⟩]⟩ pureClaims_valid.2.2.2.1 bits rfl,
    PureExpr.certifyCc_sound (.add (.var 0) (.const 1)) (.add (.var 1) (.const 1))
      [(.var 0, .var 1)] ⟨1, [.hyp 0, .refl (.sym 1 []), .congSym 0 [0, 1]], 2⟩
      pureClaims_valid.2.2.1 equal ?_,
    PureExpr.certifyEq_sound (.mul (.var 0) (.var 0)) (.const 1)
      sampleGrobnerClaim.gens sampleGrobnerCert pureClaims_valid.2.2.2.2 equal ?_⟩
  · intro row hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Int.le_refl _
    · cases List.mem_singleton.mp hr
      exact Int.le_refl _
  · intro p hp
    cases List.mem_singleton.mp hp
    rfl
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · rfl
    · cases List.mem_singleton.mp hg
      rfl

end Aurora.Lithium
