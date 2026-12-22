module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.EqSat.Rules

/-!
# Search: e-matching, scheduling, and the optimizer

The matcher and the scheduler are not trusted: the planner proposes rule
instances, which `step` rechecks. `optimize` is saturation with this planner
followed by extraction from the cost table of `Extract.lean`. Three theorems
about it, for every rule list, fuel and node budget:

* `optimize_sound`: a returned term is convertible with the input, for
  every operator cost;
* `optimize_total`: with positive operator costs a term is always returned;
* `optimize_minimal`: with positive operator costs the returned term is
  represented by the input's class in the saturated bank and costs no more
  than any term that class represents; in particular (`optimize_cost_le`)
  no more than the input.
-/

public section

namespace Aurora.Rewrite.EqSat

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge

variable {E : Judge.GlobalEnv} {U : UnfoldSet}

/-- A snapshot of the classes. -/
structure View where
  root : Array Nat
  members : Array (List Nat)
  /-- Preferred member for a ring instance: a literal, else a word term. -/
  rep : Array Nat
  /-- Preferred member for the producer of a cut: a literal, else a value. -/
  valueRep : Array Nat

namespace View

@[expose] def rootOf (v : View) (i : Nat) : Nat := (v.root[i]?).getD i
@[expose] def membersOf (v : View) (r : Nat) : List Nat := (v.members[r]?).getD []
@[expose] def repOf (v : View) (r : Nat) : Nat := (v.rep[r]?).getD r
@[expose] def valueRepOf (v : View) (r : Nat) : Nat := (v.valueRep[r]?).getD r

end View

/-- Word purity per identifier, mirroring `isPurePrim64Term` on the bank. -/
@[expose] def pureIds (nodes : Array ENode) : Array Bool :=
  nodes.foldl (fun (ps : Array Bool) nd => ps.push (match nd with
    | .bvar _ => true
    | .app (.Prim64 (.lit _)) _ => true
    | .app (.Prim64 (.bin _)) [a, b] => (ps[a]?).getD false && (ps[b]?).getD false
    | .app (.Const sym) _ => (match sym.mode with | .L => !sym.isSealed | _ => false)
    | _ => false)) #[]

@[expose] def isLitNode : ENode → Bool
  | .app (.Prim64 (.lit _)) _ => true
  | _ => false

/-- Choose the member with the least rank, earliest identifier first. -/
@[expose] def pickBy (rank : Nat → Nat) (members : List Nat) (dflt : Nat) : Nat :=
  (members.foldl (fun (best : Option (Nat × Nat)) m =>
    match best with
    | none => some (rank m, m)
    | some (r, b) => if rank m < r then some (rank m, m) else some (r, b)) none).elim dflt (·.2)

@[expose] def View.of (g : EGraph E U) : View :=
  let n := g.nodes.size
  let root := EGraph.rootsOf g
  let members := (List.range n).foldr
    (fun i acc => acc.modify ((root[i]?).getD i) (i :: ·)) (Array.replicate n [])
  let pure := pureIds g.nodes
  let rank := fun m =>
    if isLitNode (g.nodeOf m) then 0 else if (pure[m]?).getD false then 1 else 2
  let vrank := fun m =>
    if isLitNode (g.nodeOf m) then 0 else if isCutValue (g.termOf m) then 1 else 2
  { root, members
    rep := (List.range n).toArray.map fun r => pickBy rank ((members[r]?).getD []) r
    valueRep := (List.range n).toArray.map fun r => pickBy vrank ((members[r]?).getD []) r }

/-! ## Matching -/

mutual
  /-- Identifier of a term already in the bank, without adding anything. -/
  @[expose] def lookupTerm (g : EGraph E U) : ABT → Option Nat
    | .bvar i => g.lookup (.bvar i)
    | .node op kids => (lookupKids g kids).bind fun is => g.lookup (.app op is)

  @[expose] def lookupKids (g : EGraph E U) : {ks : List Nat} → ScopedKids ks → Option (List Nat)
    | _, .nil => some []
    | _, .cons _ t rest =>
      match lookupTerm g t, lookupKids g rest with
      | some i, some is => some (i :: is)
      | _, _ => none
end

abbrev Subst := List (Nat × Nat)

/-- Concatenate results of `f` over `xs` until `limit` are collected. -/
@[expose] def collectUpTo {α β : Type} (limit : Nat) (xs : List α) (f : α → List β) : List β :=
  xs.foldl (fun acc x =>
    if limit ≤ acc.length then acc else acc ++ (f x).take (limit - acc.length)) []

/-- Start the list at position `k` modulo its length. -/
@[expose] def rotate {α : Type} (k : Nat) (xs : List α) : List α :=
  if xs.isEmpty then xs else xs.drop (k % xs.length) ++ xs.take (k % xs.length)

mutual
  /-- Up to `limit` ways the pattern matches the class `r`, extending `s`. A
  metavariable is bound to the class's preferred member; a repeated one
  must land in the same class. The bound keeps associative and commutative
  classes from multiplying the work; members are scanned from a position
  that moves as the bank grows, so the bound does not always keep the same
  ones. -/
  @[expose] def matchPat (g : EGraph E U) (v : View) (repOf : Nat → Nat) (limit : Nat) :
      Pat → Nat → Subst → List Subst
    | .var x, r, s =>
      match s.lookup x with
      | some i => if v.rootOf i == r then [s] else []
      | none => [(x, repOf r) :: s]
    | .bvar i, r, s =>
      match g.lookup (.bvar i) with
      | some c => if v.rootOf c == r then [s] else []
      | none => []
    | .term t, r, s =>
      match lookupTerm g t with
      | some c => if v.rootOf c == r then [s] else []
      | none => []
    | .node op ps, r, s =>
      collectUpTo limit (rotate g.nodes.size (v.membersOf r)) fun m =>
        match g.nodeOf m with
        | .app op' is => if op = op' then matchPats g v repOf limit ps (is.map v.rootOf) s else []
        | .bvar _ => []

  @[expose] def matchPats (g : EGraph E U) (v : View) (repOf : Nat → Nat) (limit : Nat) :
      Pats → List Nat → Subst → List Subst
    | .nil, [], s => [s]
    | .cons p ps, r :: rs, s =>
      collectUpTo limit (matchPat g v repOf limit p r s) fun s' =>
        matchPats g v repOf limit ps rs s'
    | _, _, _ => []
end

mutual
  /-- One more than the largest metavariable. -/
  @[expose] def Pat.bound : Pat → Nat
    | .var v => v + 1
    | .bvar _ => 0
    | .term _ => 0
    | .node _ kids => kids.bound

  @[expose] def Pats.bound : Pats → Nat
    | .nil => 0
    | .cons p ps => Nat.max p.bound ps.bound
end

@[expose] def idsOf (p : Pat) (s : Subst) : List Nat :=
  (List.range p.bound).map fun x => (s.lookup x).getD 0

@[expose] def planRules (rules : List (Rule E U)) (g : EGraph E U) (v : View) (cap : Nat) :
    List (Firing E U) :=
  let roots := (List.range g.nodes.size).filter fun i => v.rootOf i == i
  (rules.flatMap fun r =>
    let repOf := if r.kind == .beta then v.valueRepOf else v.repOf
    roots.flatMap fun c =>
      (matchPat g v repOf 16 r.lhs c []).filterMap fun s =>
        let ids := idsOf r.lhs s
        if g.wasFired r.name.hash ids then none else some ⟨r, ids⟩).take cap

/-- Propose rule instances while the bank is under the node budget. The
saturation loop closes the bank under congruence before every call. -/
@[expose] def plan (rules : List (Rule E U)) (budget : Nat) (g : EGraph E U) : List (Firing E U) :=
  if budget ≤ g.nodes.size then [] else planRules rules g (View.of g) budget

/-! ## The optimizer -/

/-- Equality saturation with the given rules, then cost-guided extraction. -/
@[expose] def optimize (rules : List (Rule E U)) (fuel budget : Nat) (opCost : KernelOp → Nat)
    (t : ABT) : Option ABT :=
  optimizeWith (plan rules budget) (bestTable opCost) fuel t

/-- For every input term, rule list, fuel, node budget and operator cost:
a returned term is convertible with the input. -/
theorem optimize_sound (rules : List (Rule E U)) (fuel budget : Nat) (opCost : KernelOp → Nat)
    {t t' : ABT} (ok : optimize rules fuel budget opCost t = some t') : ConvRel E U t t' :=
  optimizeWith_sound _ _ fuel ok

/-- With positive operator costs the returned term is one the input's class
represents in the saturated bank, and no term that class represents is
cheaper. Every term the class represents is convertible with the input
(`EGraph.represents_conv`), and the input is one of them. -/
theorem optimize_minimal (rules : List (Rule E U)) (fuel budget : Nat) {opCost : KernelOp → Nat}
    (pos : ∀ op, 0 < opCost op) {t t' : ABT} (ok : optimize rules fuel budget opCost t = some t') :
    (saturateTerm (plan rules budget) fuel t).1.Represents t'
        (saturateTerm (plan rules budget) fuel t).2 ∧
      ∀ u, (saturateTerm (plan rules budget) fuel t).1.Represents u
          (saturateTerm (plan rules budget) fuel t).2 → treeCost opCost t' ≤ treeCost opCost u := by
  have spec := saturateTerm_spec (plan rules budget) fuel t
  obtain ⟨u, hu, rep, least⟩ := extractBest_minimal opCost _ pos spec.1
  cases Option.some.inj (ok.symm.trans hu)
  exact ⟨rep, least⟩

/-- With positive operator costs `optimize` returns a term for every input,
rule list, fuel and budget. -/
theorem optimize_total (rules : List (Rule E U)) (fuel budget : Nat) {opCost : KernelOp → Nat}
    (pos : ∀ op, 0 < opCost op) (t : ABT) : ∃ t', optimize rules fuel budget opCost t = some t' := by
  obtain ⟨u, hu, _⟩ := extractBest_minimal opCost _ pos
    (saturateTerm_spec (plan rules budget) fuel t).1
  exact ⟨u, hu⟩

/-- With positive operator costs the returned term costs at most the input. -/
theorem optimize_cost_le (rules : List (Rule E U)) (fuel budget : Nat) {opCost : KernelOp → Nat}
    (pos : ∀ op, 0 < opCost op) {t t' : ABT} (ok : optimize rules fuel budget opCost t = some t') :
    treeCost opCost t' ≤ treeCost opCost t := by
  have spec := saturateTerm_spec (plan rules budget) fuel t
  have least := (optimize_minimal rules fuel budget pos ok).2 t
  apply least
  have rep := EGraph.represents_termOf _ _ spec.1
  rw [spec.2.1] at rep
  exact rep

/-! ## The word rule set -/

@[expose] def pbin (op : BinPrim64) (a b : Pat) : Pat := .app (.Prim64 (.bin op)) [a, b]
@[expose] def plit (w : UInt64) : Pat := .term (mkPrimLit w)

/-- Ring identities of 64-bit words in both the factoring and the expanding
direction, literal evaluation for the five binary operators, and cut
contraction at every polarity. Each ring pair is checked
per instance by `Rule.ring`; listing a pair here asserts nothing. -/
@[expose] def wordRules : List (Rule E U) :=
  let x : Pat := .var 0
  let y : Pat := .var 1
  let z : Pat := .var 2
  [ .ring "add-zero" (pbin .add x (plit 0)) x,
    .ring "zero-add" (pbin .add (plit 0) x) x,
    .ring "mul-one" (pbin .mul x (plit 1)) x,
    .ring "one-mul" (pbin .mul (plit 1) x) x,
    .ring "mul-zero" (pbin .mul x (plit 0)) (plit 0),
    .ring "zero-mul" (pbin .mul (plit 0) x) (plit 0),
    .ring "sub-zero" (pbin .sub x (plit 0)) x,
    .ring "sub-self" (pbin .sub x x) (plit 0),
    .ring "factor-left" (pbin .add (pbin .mul x y) (pbin .mul x z)) (pbin .mul x (pbin .add y z)),
    .ring "factor-right" (pbin .add (pbin .mul y x) (pbin .mul z x)) (pbin .mul (pbin .add y z) x),
    -- `prim64LeftDistrib` and its mirror, left to right. Expansion grows the
    -- bank; the match bound and the node budget are what keep it finite.
    .ring "distrib-left" (pbin .mul x (pbin .add y z)) (pbin .add (pbin .mul x y) (pbin .mul x z)),
    .ring "distrib-right" (pbin .mul (pbin .add y z) x) (pbin .add (pbin .mul y x) (pbin .mul z x)),
    .ring "cancel-left" (pbin .sub (pbin .add x y) x) y,
    .ring "cancel-right" (pbin .sub (pbin .add x y) y) x,
    .ring "double" (pbin .add x x) (pbin .mul (plit 2) x),
    -- c₁ * (c₂ * x + b₂) + b₁ = (c₁ * c₂) * x + (c₁ * b₂ + b₁)
    .ring "affine-fold"
      (pbin .add (pbin .mul y (pbin .add (pbin .mul z x) (.var 3))) (.var 4))
      (pbin .add (pbin .mul (pbin .mul y z) x) (pbin .add (pbin .mul y (.var 3)) (.var 4))),
    .ring "add-comm" (pbin .add x y) (pbin .add y x),
    .ring "mul-comm" (pbin .mul x y) (pbin .mul y x),
    .ring "add-assoc" (pbin .add (pbin .add x y) z) (pbin .add x (pbin .add y z)),
    .ring "mul-assoc" (pbin .mul (pbin .mul x y) z) (pbin .mul x (pbin .mul y z)),
    .eval "eval-add" (pbin .add x y) 2, .eval "eval-sub" (pbin .sub x y) 2,
    .eval "eval-mul" (pbin .mul x y) 2, .eval "eval-xor" (pbin .bitXor x y) 2,
    .eval "eval-and" (pbin .bitAnd x y) 2,
    .beta "beta-pos" .pos, .beta "beta-neg" .neg, .beta "beta-need" .need,
    .beta "beta-coneed" .coneed ]

end Aurora.Rewrite.EqSat
end
