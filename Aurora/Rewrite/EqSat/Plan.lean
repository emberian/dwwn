module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.EqSat.Rules

/-!
# Search: congruence closure, e-matching, cost-guided extraction

Nothing in this file is trusted. The planner proposes `Instr`s, which
`step` rechecks; the extraction choice proposes class members, which
`extract` rechecks. `optimize_sound` at the end is the pipeline theorem
specialised to this planner, and holds for every rule list, fuel, node
budget and cost function.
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
  let root := (List.range n).toArray.map g.find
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

/-! ## Congruence closure -/

/-- Group identifiers by operator and child representatives. Every second
occurrence of a signature in a different class is proposed for merging. -/
@[expose] def planCong (g : EGraph E U) (v : View) : List (Instr E U) :=
  let acc := (List.range g.nodes.size).foldl
    (fun (st : Array (List (ENode × Nat)) × List (Instr E U)) i =>
      match g.nodeOf i with
      | .app op is =>
        let sig : ENode := .app op (is.map v.rootOf)
        let h := EGraph.hashNode sig % EGraph.bucketCount
        match ((st.1[h]?).getD []).find? (fun e => e.1 == sig) with
        | some (_, j) =>
          if v.rootOf i != v.rootOf j then (st.1, Instr.cong i j :: st.2) else st
        | none => (st.1.modify h ((sig, i) :: ·), st.2)
      | .bvar _ => st)
    (Array.replicate EGraph.bucketCount [], [])
  acc.2.reverse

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
    List (Instr E U) :=
  let roots := (List.range g.nodes.size).filter fun i => v.rootOf i == i
  (rules.flatMap fun r =>
    let repOf := if r.kind == .beta then v.valueRepOf else v.repOf
    roots.flatMap fun c =>
      (matchPat g v repOf 16 r.lhs c []).filterMap fun s =>
        let ids := idsOf r.lhs s
        if g.wasFired r.name.hash ids then none else some (Instr.rule r ids)).take cap

/-- Close under congruence first; fire rules only on a closed bank that is
still under the node budget. -/
@[expose] def plan (rules : List (Rule E U)) (budget : Nat) (g : EGraph E U) : List (Instr E U) :=
  let v := View.of g
  let cs := planCong g v
  if !cs.isEmpty then cs
  else if budget ≤ g.nodes.size then []
  else planRules rules g v budget

/-! ## Extraction choice -/

@[expose] def nodeCost (opCost : KernelOp → Nat) : ENode → Nat
  | .bvar _ => 1
  | .app op _ => opCost op

/-- Cheapest known tree per class, `(cost, member)`, and the classes whose
entry improved and whose users have not been revisited yet. -/
structure CostState where
  best : Array (Option (Nat × Nat))
  queue : List Nat

/-- Recompute one member from the current costs of its children's classes.
A strictly cheaper tree replaces the class entry and queues the class; at
equal cost the earlier identifier wins and nothing is queued. -/
@[expose] def relax (cost : ENode → Nat) (g : EGraph E U) (root : Nat → Nat)
    (st : CostState) (m : Nat) : CostState :=
  let nd := g.nodeOf m
  let kids := nd.kids.foldl (fun (acc : Option Nat) k =>
    match acc, (st.best[root k]?).join with
    | some a, some (c, _) => some (a + c)
    | _, _ => none) (some 0)
  match kids with
  | none => st
  | some kc =>
    let c := cost nd + kc
    let r := root m
    match (st.best[r]?).join with
    | some (c₀, m₀) =>
      if c < c₀ then ⟨st.best.setIfInBounds r (some (c, m)), r :: st.queue⟩
      else if c == c₀ && m < m₀ then ⟨st.best.setIfInBounds r (some (c, m)), st.queue⟩
      else st
    | none => ⟨st.best.setIfInBounds r (some (c, m)), r :: st.queue⟩

/-- Propagate improvements to the members that use an improved class. -/
@[expose] def costLoop (cost : ENode → Nat) (g : EGraph E U) (root : Nat → Nat)
    (users : Array (List Nat)) : Nat → CostState → Array (Option (Nat × Nat))
  | 0, st => st.best
  | fuel + 1, st =>
    match st.queue with
    | [] => st.best
    | r :: rest =>
      costLoop cost g root users fuel
        (((users[r]?).getD []).foldl (relax cost g root) ⟨st.best, rest⟩)

/-- For each class the member that starts a cheapest tree. Identifiers are
in dependency order, so one pass gives every class a first tree; after that
only the users of an improved class are revisited. Ties keep the earliest
identifier, so an input that cannot be improved is returned as is. -/
@[expose] def bestChoice (cost : ENode → Nat) (g : EGraph E U) : Array Nat :=
  let n := g.nodes.size
  let root := (List.range n).toArray.map g.find
  let rootOf := fun i => (root[i]?).getD i
  let users := (List.range n).foldl (fun (us : Array (List Nat)) m =>
    (g.nodeOf m).kids.foldl (fun us k => us.modify (rootOf k) (m :: ·)) us)
    (Array.replicate n [])
  let first := (List.range n).foldl (relax cost g rootOf) ⟨Array.replicate n none, []⟩
  let best := costLoop cost g rootOf users (n * n + 1024) first
  (List.range n).toArray.map fun r => (((best[r]?).join).map (·.2)).getD r

/-- Equality saturation with the given rules, then cost-guided extraction. -/
@[expose] def optimize (rules : List (Rule E U)) (fuel budget : Nat) (opCost : KernelOp → Nat)
    (t : ABT) : Option ABT :=
  optimizeWith (plan rules budget) (bestChoice (nodeCost opCost)) fuel t

/-- For every input term, rule list, fuel, node budget and operator cost:
a returned term is convertible with the input. -/
theorem optimize_sound (rules : List (Rule E U)) (fuel budget : Nat) (opCost : KernelOp → Nat)
    {t t' : ABT} (ok : optimize rules fuel budget opCost t = some t') : ConvRel E U t t' :=
  optimizeWith_sound _ _ fuel ok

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
