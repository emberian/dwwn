module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.CutUses
public import Std.Data.HashMap.Lemmas
public import Std.Data.HashSet.Lemmas

set_option backward.match.sparseCases false
public section

namespace Aurora.Rewrite.CutAssign

open Aurora.Prelude Aurora.Core Aurora.Core.Syntax Aurora.Meta.Stage Aurora.Proof.FoldCore
open Aurora.Rewrite.CutDp

/-! ## Open compilation to Core

Algebraic inputs, wires, commitments and results all carry the caller's label.
A selector is a public Boolean, converted exactly once by a public letPhi with
literal arms. Hidden algebraic data never passes through letPhi. -/

namespace Lower

abbrev Port := Bool × Nat

@[expose] def portsOf {R : Type} : PolNodeOp R → List Port
  | .input i => [(false, i)]
  | .mux i _ _ => [(true, i)]
  | _ => []

@[expose] def portRefs {R : Type} (ns : List (PolNode R)) : List Port :=
  ns.flatMap fun nd => portsOf nd.op

@[expose] def freshPorts (seen : Std.HashSet Port) : List Port → List Port
  | [] => []
  | k :: ks =>
    if k ∈ seen then freshPorts seen ks else k :: freshPorts (seen.insert k) ks

private theorem mem_fresh (k : Port) (seen : Std.HashSet Port) (ks : List Port) :
    k ∈ freshPorts seen ks ↔ k ∈ ks ∧ k ∉ seen := by
  induction ks generalizing seen with
  | nil => simp only [freshPorts, List.not_mem_nil, false_and]
  | cons p ps ih =>
    rw [freshPorts]
    split
    · next h =>
      rw [ih, List.mem_cons]
      exact ⟨fun a => ⟨.inr a.1,a.2⟩, fun a =>
        ⟨a.1.resolve_left (fun e => a.2 (e.symm ▸ h)),a.2⟩⟩
    · next h =>
      rw [List.mem_cons, ih, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
      by_cases eq : k = p
      · subst p; simp only [true_or, h, not_false_eq_true, and_self]
      · simp only [eq, Ne.symm eq, false_or]

/-- Each input or selector occupies one typed slot, in first-use order. -/
@[expose] def ports {R : Type} (ns : List (PolNode R)) : List Port :=
  freshPorts ∅ (portRefs ns)

theorem mem_ports {R : Type} {ns : List (PolNode R)} {k : Port} :
    k ∈ ports ns ↔ k ∈ portRefs ns := by
  rw [ports, mem_fresh]
  simp

theorem ports_repeated_key :
    ports ([⟨.input 0, .neg⟩, ⟨.input 0, .neg⟩,
      ⟨.mux 0 0 1, .neg⟩, ⟨.mux 0 1 2, .neg⟩] : List (PolNode Int)) =
      [(false, 0), (true, 0)] := by
  simp [ports, portRefs, portsOf, freshPorts]

@[expose] def selectors (ps : List Port) : List Nat :=
  (ps.filter Prod.fst).map Prod.snd

theorem mem_selectors {i : Nat} {ps : List Port} :
    i ∈ selectors ps ↔ (true,i) ∈ ps := by
  simp only [selectors, List.mem_map, List.mem_filter]
  exact ⟨fun ⟨⟨b,j⟩,⟨h,eq⟩,eq'⟩ => by change b = true at eq; change j = i at eq'
                                      subst b; subst j; exact h,
         fun h => ⟨(true,i),⟨h,rfl⟩,rfl⟩⟩

variable (S : AlgSig) (r : S.Regime)

@[expose] def portTy : Port → Ty S
  | (false, _) => .alg r
  | (true, _) => .bool

@[expose] def portLabel (s : SecrecyLabel) (k : Port) : SecrecyLabel :=
  if k.1 then .pub else s

@[expose] def inputCtxAt (s : SecrecyLabel) : List Port → List (Ty S × SecrecyLabel)
  | [] => []
  | k :: ks => (portTy S r k, portLabel s k) :: inputCtxAt s ks

abbrev inputCtx := inputCtxAt S r .pub

@[expose] def inputValue (env : Nat → S.Carrier r) (guard : Nat → Bool) :
    (k : Port) → (portTy S r k).denote
  | (false, i) => env i
  | (true, i) => guard i

@[expose] def inputsAt (s : SecrecyLabel) : (ps : List Port) → (Nat → S.Carrier r) →
    (Nat → Bool) → PhiEnv (inputCtxAt S r s ps)
  | [], _, _ => .nil
  | p :: ps, env, guard => .cons (inputValue S r env guard p) (inputsAt s ps env guard)

@[expose] def inputs := inputsAt S r .pub

variable (s : SecrecyLabel)

/-- Pass the already-built context down the spine. Constructing a
fresh inputCtxAt at each there would take quadratic time per variable. -/
@[expose] def rawVarAux (k : Port) :
    (ps : List Port) → k ∈ ps → (Φ : List (Ty S × SecrecyLabel)) →
    Φ = inputCtxAt S r s ps → PhiVar Φ (portTy S r k) (portLabel s k)
  | [], h, _, _ => False.elim (List.not_mem_nil h)
  | p :: ps, h, Φ, ctx =>
    have e : (portTy S r p, portLabel s p) :: Φ.tail = Φ := by rw [ctx]; rfl
    e ▸ (if eq : p = k then eq ▸ (PhiVar.here (ty := portTy S r p) (Φ := Φ.tail)
      (sEntry := portLabel s p) (SecrecyLabel.le_refl _))
    else .there (rawVarAux k ps ((List.mem_cons.mp h).resolve_left (Ne.symm eq))
      Φ.tail (by rw [ctx]; rfl)))

@[expose] def rawVar (k : Port) (ps : List Port) (h : k ∈ ps) :
    PhiVar (inputCtxAt S r s ps) (portTy S r k) (portLabel s k) :=
  rawVarAux S r s k ps h (inputCtxAt S r s ps) rfl

private theorem rawVar_cons (k p : Port) (ps : List Port) (h : k ∈ p :: ps) :
    rawVar S r s k (p :: ps) h =
      if eq : p = k then eq ▸ (PhiVar.here (ty := portTy S r p) (Φ := inputCtxAt S r s ps)
        (sEntry := portLabel s p) (SecrecyLabel.le_refl _))
      else .there (rawVar S r s k ps ((List.mem_cons.mp h).resolve_left (Ne.symm eq))) := rfl

private theorem rawVar_eval (env : Nat → S.Carrier r) (guard : Nat → Bool)
    (k : Port) : ∀ (ps : List Port) (h : k ∈ ps),
      lookupPhi (inputsAt S r s ps env guard) (rawVar S r s k ps h) = inputValue S r env guard k
  | [], h => False.elim (List.not_mem_nil h)
  | p :: ps, h => by
    by_cases eq : p = k
    · subst p; simp only [inputsAt, rawVar_cons, ↓reduceDIte]; rfl
    · simp only [inputsAt, rawVar_cons, eq, ↓reduceDIte]
      exact rawVar_eval env guard k ps _

/-- A missing caller port has no value. -/
@[expose] def readPort? (ps : List Port) (φ : PhiEnv (inputCtxAt S r s ps)) (k : Port) :
    Option (portTy S r k).denote :=
  if h : k ∈ ps then some (lookupPhi φ (rawVar S r s k ps h)) else none

/-- Total extensions for evalPolDag only. Every key actually used by the
compiled term has a membership proof and is read with rawVar. -/
@[expose] def readInputs (ps : List Port) (φ : PhiEnv (inputCtx S r ps)) (i : Nat) :
    S.Carrier r := (readPort? S r .pub ps φ (false,i)).getD (S.ring r).zero

@[expose] def readGuards (ps : List Port) (φ : PhiEnv (inputCtx S r ps)) (i : Nat) :
    Bool := (readPort? S r .pub ps φ (true,i)).getD false

private theorem readPorts (ps : List Port) (φ : PhiEnv (inputCtx S r ps)) :
    ∀ k (h : k ∈ ps), lookupPhi φ (rawVar S r .pub k ps h) =
      inputValue S r (readInputs S r ps φ) (readGuards S r ps φ) k
  | (false, i), h => by simp only [inputValue, readInputs, readPort?, h, ↓reduceDIte]; rfl
  | (true, i), h => by simp only [inputValue, readGuards, readPort?, h, ↓reduceDIte]; rfl

@[expose] def viewCtx (ps : List Port) : List Nat → List (Ty S × SecrecyLabel)
  | [] => inputCtxAt S r s ps
  | _ :: ks => (.alg r, .pub) :: viewCtx ps ks

@[expose] def bit (b : Bool) : S.Carrier r := if b then (S.ring r).one else (S.ring r).zero

@[expose] def viewEnv (ps : List Port) (φ : PhiEnv (inputCtxAt S r s ps)) (guard : Nat → Bool) :
    (ks : List Nat) → PhiEnv (viewCtx S r s ps ks)
  | [] => φ
  | k :: ks => .cons (bit S r (guard k)) (viewEnv ps φ guard ks)

@[expose] def externalAux (ps : List Port) (k : Port) (h : k ∈ ps) :
    (ks : List Nat) → (Φ : List (Ty S × SecrecyLabel)) →
    Φ = viewCtx S r s ps ks → PhiVar Φ (portTy S r k) (portLabel s k)
  | [], Φ, ctx => rawVarAux S r s k ps h Φ ctx
  | _ :: ks, Φ, ctx =>
    have e : (.alg r, SecrecyLabel.pub) :: Φ.tail = Φ := by rw [ctx]; rfl
    e ▸ (.there (externalAux ps k h ks Φ.tail (by rw [ctx]; rfl)))

@[expose] def external (ps : List Port) (k : Port) (h : k ∈ ps) (ks : List Nat) :
    PhiVar (viewCtx S r s ps ks) (portTy S r k) (portLabel s k) :=
  externalAux S r s ps k h ks (viewCtx S r s ps ks) rfl

private theorem external_eval (ps : List Port) (φ : PhiEnv (inputCtxAt S r s ps))
    (guard : Nat → Bool) (k : Port) (h : k ∈ ps) : ∀ ks,
    lookupPhi (viewEnv S r s ps φ guard ks) (external S r s ps k h ks) =
      lookupPhi φ (rawVar S r s k ps h)
  | [] => rfl
  | _ :: ks => external_eval ps φ guard k h ks

@[expose] def selectorAux (ps : List Port) (i : Nat) :
    (ks : List Nat) → i ∈ ks → (Φ : List (Ty S × SecrecyLabel)) →
    Φ = viewCtx S r s ps ks → PhiVar Φ (.alg r) s
  | [], h, _, _ => False.elim (List.not_mem_nil h)
  | k :: ks, h, Φ, ctx =>
    have e : (.alg r, SecrecyLabel.pub) :: Φ.tail = Φ := by rw [ctx]; rfl
    e ▸ (if eq : i = k then .here rfl
      else .there (selectorAux ps i ks ((List.mem_cons.mp h).resolve_left eq)
        Φ.tail (by rw [ctx]; rfl)))

@[expose] def selector (ps : List Port) (i : Nat) (ks : List Nat) (h : i ∈ ks) :
    PhiVar (viewCtx S r s ps ks) (.alg r) s :=
  selectorAux S r s ps i ks h (viewCtx S r s ps ks) rfl

private theorem selector_cons (ps : List Port) (i k : Nat) (ks : List Nat) (h : i ∈ k :: ks) :
    selector S r s ps i (k :: ks) h =
      if eq : i = k then .here rfl
      else .there (selector S r s ps i ks ((List.mem_cons.mp h).resolve_left eq)) := rfl

private theorem selector_eval (ps : List Port) (φ : PhiEnv (inputCtxAt S r s ps))
    (guard : Nat → Bool) (i : Nat) : ∀ ks (h : i ∈ ks),
    lookupPhi (viewEnv S r s ps φ guard ks) (selector S r s ps i ks h) = bit S r (guard i)
  | [], h => False.elim (List.not_mem_nil h)
  | k :: ks, h => by
    by_cases eq : i = k
    · subst k; simp only [viewEnv, selector_cons, ↓reduceDIte]; rfl
    · simp only [viewEnv, selector_cons, eq, ↓reduceDIte]
      exact selector_eval ps φ guard i ks _

@[expose] def bindPort (ps : List Port) (ks : List Nat) (phase i : Nat) (h : (true,i) ∈ ps) :
    Term S (viewCtx S r s ps ks) [] phase phase (.alg r) .pub :=
  .gammaMux .nil (.phiVar (external S r s ps (true,i) h ks) .nil)
    (.ret (Nat.le_refl _) (.litAlg r (S.ring r).one .nil))
    (.ret (Nat.le_refl _) (.litAlg r (S.ring r).zero .nil))

@[expose] def prepare (ps : List Port) (phase : Nat) (ty : Ty S) :
    (ks : List Nat) → (∀ i ∈ ks, (true,i) ∈ ps) →
    Term S (viewCtx S r s ps ks) [] phase phase ty s →
    Term S (inputCtxAt S r s ps) [] phase phase ty s
  | [], _, t => t
  | i :: ks, h, t =>
    prepare ps phase ty ks (fun a ha => h a (.tail i ha))
      (.letPhi .nil (bindPort S r s ps ks phase i (h i (.head ks))) t)

private theorem prepare_eval (ps : List Port) (phase : Nat) (ty : Ty S)
    (env : Nat → S.Carrier r) (guard : Nat → Bool) (st : MachineState)
    (φ : PhiEnv (inputCtxAt S r s ps))
    (agree : ∀ k (h : k ∈ ps), lookupPhi φ (rawVar S r s k ps h) = inputValue S r env guard k) :
    ∀ (ks : List Nat) (h : ∀ i ∈ ks, (true,i) ∈ ps) (t : Term S (viewCtx S r s ps ks) [] phase phase ty s),
    (evalSem φ .nil st (prepare S r s ps phase ty ks h t)).1 =
      (evalSem (viewEnv S r s ps φ guard ks) .nil st t).1
  | [], _, _ => rfl
  | i :: ks, h, t => by
    rw [prepare, prepare_eval ps phase ty env guard st φ agree ks]
    have he : lookupPhi (ty := .bool) (viewEnv S r s ps φ guard ks)
        (external S r s ps (true,i) (h i (.head _)) ks) = guard i :=
      (external_eval S r s ps φ guard (true,i) _ ks).trans (agree _ _)
    simp only [bindPort, evalSem, evalExpr, splitDeltaEnv, he, viewEnv, bit]
    cases guard i <;> rfl

private theorem prepare_cost (ps : List Port) (phase : Nat) (ty : Ty S) :
    ∀ (ks : List Nat) (h : ∀ i ∈ ks, (true,i) ∈ ps) (t : Term S (viewCtx S r s ps ks) [] phase phase ty s),
    costStaticCircuit (prepare S r s ps phase ty ks h t) = costStaticCircuit t
  | [], _, _ => rfl
  | i :: ks, h, t => by
    rw [prepare, prepare_cost ps phase ty ks]
    simp only [costStaticCircuit, costStaticCircuitEnv, bindPort, viewCtx, List.length_cons,
       List.replicate_succ, CircuitMetrics.seq, CircuitMetrics.zero, exprDegreeEnv, Nat.max_zero,
       Nat.zero_add, Nat.zero_max]

/-! ## Indexed references

A bank maps chronological wire numbers to typed variables in the current
scope. Extend the split and weakening witnesses by one constructor per gate.
Only surviving variables cross that binder, exactly once per live wire and
independently of fan-out. The search's last-use analysis accounts for internal
reads. A separate bit keeps every output alive, including repeated outputs.
-/

abbrev Ctx (S : AlgSig) := List (BindEntry S)
abbrev Shared (Δ : Ctx S) := SplitCtx Δ Δ Δ
abbrev Ref (Δ : Ctx S) :=
  DeltaVar Δ (.alg r) s ⊕ DeltaVar Δ (.downPos (.alg r)) s
abbrev Bank (Δ : Ctx S) := Std.HashMap Nat (Ref S r s Δ)

@[expose] def binding (b : Bool) : BindEntry S :=
  ⟨if b then .downPos (.alg r) else .alg r, .omega, s⟩

variable {S : AlgSig} {r : S.Regime} {s : SecrecyLabel} {Δ : Ctx S}

@[expose] def newest (u : UnusedCtx Δ) :
    (b : Bool) → Ref S r s (binding S r s b :: Δ)
  | false => .inl (.here rfl (SecrecyLabel.le_refl _) u)
  | true => .inr (.here rfl (SecrecyLabel.le_refl _) u)

@[expose] def under (b : Bool) (v : Ref S r s Δ) : Ref S r s (binding S r s b :: Δ) :=
  Sum.map (DeltaVar.there rfl) (DeltaVar.there rfl) v

structure Uses where
  lastRead : Array Nat
  output : Array Bool

@[expose] def uses {R : Type} (d : PolDag R) : Uses :=
  ⟨computeLastUse d, outputFlags d.outputs d.nodes.length⟩

@[expose] def Uses.live (l : Uses) (n i : Nat) : Bool :=
  l.output.getD i false || decide (n ≤ l.lastRead.getD i 0)

@[expose] def advance (l : Uses) (n : Nat) (b : Bool) (u : UnusedCtx Δ) (t : Bank S r s Δ) :
    Bank S r s (binding S r s b :: Δ) :=
  let live := t.filterMap fun i v =>
    if l.live (n+1) i then some (under b v) else none
  live.insert n (newest u b)

variable {α : Type}

/-- Agreement is required for all live wires, and also records absence
of forward references. The same invariant transports values and degrees. -/
@[expose] def Agrees (l : Uses) (n : Nat) (t : Bank S r s Δ)
    (obs : Ref S r s Δ → α) (vs : Array α) : Prop :=
  ∀ i, (i < n → l.live n i = true) → (t[i]?).map obs = vs[i]?

private theorem extend_agrees (l : Uses) (n : Nat) (b : Bool) (u : UnusedCtx Δ)
    (t : Bank S r s Δ) (obs : Ref S r s Δ → α)
    (next : Ref S r s (binding S r s b :: Δ) → α) (vs : Array α) (x : α)
    (size : vs.size = n) (h : Agrees l n t obs vs)
    (new : next (newest u b) = x) (old : ∀ v, next (under b v) = obs v) :
    Agrees l (n+1) (advance l n b u t) next (vs.push x) := by
  intro i live
  simp only [advance, Std.HashMap.getElem?_insert, beq_iff_eq, Array.getElem?_push, size]
  by_cases hi : i = n
  · subst i; rw [ite_eq_left rfl, ite_eq_left rfl, Option.map_some, new]
  · rw [ite_eq_right (Ne.symm hi), ite_eq_right hi, Std.HashMap.getElem?_filterMap']
    by_cases lt : i < n
    · have yes := live (Nat.lt_succ_of_lt lt)
      have h' : l.live n i = true := by
        simp only [Uses.live, Bool.or_eq_true, decide_eq_true_eq] at yes ⊢
        exact yes.imp_right Nat.le_of_succ_le
      rw [← h i (fun _ => h')]
      cases t[i]? <;> simp only [Option.bind, yes, ↓reduceIte, Option.map, old]
    · have empty := h i (fun h => False.elim (lt h))
      rw [Array.getElem?_eq_none (size.symm ▸ Nat.le_of_not_lt lt)] at empty ⊢
      rw [Option.map_eq_none_iff.mp empty]
      rfl

variable {Φ : List (Ty S × SecrecyLabel)}

abbrev Wire (S : AlgSig) (r : S.Regime) (s : SecrecyLabel)
    (Φ : List (Ty S × SecrecyLabel)) (Δ : Ctx S) := Expr S Φ Δ (.alg r) s

@[expose] def deref : Ref S r s Δ → Wire S r s Φ Δ
  | .inl v => .deltaVar v
  | .inr v => .readCommitted (.deltaVar v)

/-- The total evaluator defines forward reads as zero. The checked entry
rejects them before lowering. A bank miss on a live in-scope read is
impossible by agrees_hit. -/
@[expose] def wire (u : UnusedCtx Δ) (t : Bank S r s Δ) (i : Nat) : Wire S r s Φ Δ :=
  match t[i]? with
  | some v => deref v
  | none => .litAlg r (S.ring r).zero u

theorem agrees_hit {l : Uses} {n : Nat} {t : Bank S r s Δ}
    {obs : Ref S r s Δ → α} {vs : Array α} (size : vs.size = n) (h : Agrees l n t obs vs)
    {i : Nat} (hi : i < n) (live : l.live n i = true) :
    ∃ v, t[i]? = some v ∧ obs v = vs[i]'(size.symm ▸ hi) :=
  Option.map_eq_some_iff.mp ((h i (fun _ => live)).trans (Array.getElem?_eq_getElem (size.symm ▸ hi)))

private theorem wire_obs (u : UnusedCtx Δ) (t : Bank S r s Δ)
    (f : Wire S r s Φ Δ → α) (vs : Array α) (zero : α)
    (hz : f (.litAlg r (S.ring r).zero u) = zero)
    (i : Nat) (eq : (t[i]?).map (fun v => f (deref v)) = vs[i]?) :
    f (wire u t i) = vs.getD i zero := by
  rw [wire, Array.getD_eq_getD_getElem?, ← eq]
  cases t[i]? <;> first | rfl | exact hz

private theorem operand (d : PolDag (S.Carrier r)) (n : Nat)
    (nd : PolNode (S.Carrier r)) (atNode : (d.nodes.drop n).head? = some nd)
    {t : Bank S r s Δ} {f : Ref S r s Δ → α} {vs : Array α}
    (h : Agrees (uses d) n t f vs) (i : Nat) (used : readsWire nd.op i) :
    (t[i]?).map f = vs[i]? :=
  h i fun lt => Bool.or_eq_true_iff.mpr (.inr (decide_eq_true (lastUse_covers d n i nd atNode used lt)))

private theorem atOutput (d : PolDag (S.Carrier r)) {t : Bank S r s Δ}
    {f : Ref S r s Δ → α} {vs : Array α}
    (h : Agrees (uses d) d.nodes.length t f vs) (i : Nat) (used : i ∈ d.outputs) :
    (t[i]?).map f = vs[i]? :=
  h i fun lt => Bool.or_eq_true_iff.mpr (.inl ((outputAt_iff _ _ _ lt).mpr used))

/-- A shared split duplicates only unrestricted bindings. -/
@[expose] def Duplicates (sp : Shared S Δ) : Prop :=
  ∀ δ, splitDeltaEnv sp δ = (δ,δ)

private theorem duplicates_cons {sp : Shared S Δ} (h : Duplicates sp)
    (a : Ty S) (s : SecrecyLabel) :
    Duplicates (Δ := ⟨a,.omega,s⟩ :: Δ) (.cons (by decide) (by decide) sp) := by
  intro δ
  cases δ with
  | cons v δ => rw [splitDeltaEnv, h]; rfl

abbrev Access (S : AlgSig) (r : S.Regime) (s : SecrecyLabel)
    (Φ : List (Ty S × SecrecyLabel)) (ps : List Port) :=
  ∀ k ∈ ps, PhiVar Φ (.alg r) s

@[expose] def access (S : AlgSig) (r : S.Regime) (s : SecrecyLabel) (ps : List Port) :
    Access S r s (viewCtx S r s ps (selectors ps)) ps
  | (false,i), h => external S r s ps (false,i) h (selectors ps)
  | (true,i), h => selector S r s ps i (selectors ps) (mem_selectors.mpr h)

@[expose] def portValue (S : AlgSig) (r : S.Regime) (env : Nat → S.Carrier r)
    (guard : Nat → Bool) : Port → S.Carrier r
  | (false,i) => env i
  | (true,i) => bit S r (guard i)

private theorem access_eval (ps : List Port) (φ : PhiEnv (inputCtxAt S r s ps))
    (env : Nat → S.Carrier r) (guard : Nat → Bool)
    (agree : ∀ k (h : k ∈ ps), lookupPhi φ (rawVar S r s k ps h) = inputValue S r env guard k) :
    ∀ k (h : k ∈ ps), lookupPhi (viewEnv S r s ps φ guard (selectors ps))
      (access S r s ps k h) = portValue S r env guard k
  | (false,i), h => (external_eval S r s ps φ guard (false,i) h _).trans (agree _ _)
  | (true,i), _ => selector_eval S r s ps φ guard i _ _

variable {ps : List Port}

/-- Compile each operation to an expression open in its typed reference bank. -/
@[expose] def gate (a : Access S r s Φ ps) (sp : Shared S Δ) (u : UnusedCtx Δ) :
    (op : PolNodeOp (S.Carrier r)) → (∀ k ∈ portsOf op, k ∈ ps) →
    Bank S r s Δ → Wire S r s Φ Δ
  | .input i, h => fun _ => .phiVar (a (false,i) (h _ (.head _))) u
  | .const c, _ => fun _ => .litAlg r c u
  | .add i j, _ => fun t => .algBin .add sp (wire u t i) (wire u t j)
  | .sub i j, _ => fun t => .algBin .sub sp (wire u t i) (wire u t j)
  | .mul i j, _ => fun t => .algBin .mul sp (wire u t i) (wire u t j)
  | .scale c i, _ => fun t => .algScale c (wire u t i)
  | .mux k i j, h => fun t => .algBin .add sp (wire u t j)
      (.algBin .mul sp (.phiVar (a (true,k) (h _ (.head _))) u)
        (.algBin .sub sp (wire u t i) (wire u t j)))

private theorem gate_eval (a : Access S r s Φ ps) (sp : Shared S Δ) (u : UnusedCtx Δ)
    (t : Bank S r s Δ) (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (vs : Array (S.Carrier r))
    (env : Nat → S.Carrier r) (guard : Nat → Bool)
    (agree : ∀ k h, lookupPhi φ (a k h) = portValue S r env guard k)
    (dup : Duplicates sp) (op : PolNodeOp (S.Carrier r))
    (h : ∀ k ∈ portsOf op, k ∈ ps)
    (ok : ∀ i, readsWire op i → (t[i]?).map (fun v => evalExpr φ δ (deref v)) = vs[i]?) :
    evalExpr φ δ (gate a sp u op h t) =
      evalNodeOp (S.ring r) env guard (fun i => vs.getD i (S.ring r).zero) op := by
  have read (i : Nat) (used : readsWire op i) :
      evalExpr φ δ (wire u t i) = vs.getD i (S.ring r).zero :=
    wire_obs u t (evalExpr φ δ) vs _ rfl i (ok i used)
  cases op with
  | input i => exact agree (false,i) _
  | const c => rfl
  | scale c i => rw [gate, evalExpr, read i rfl]; rfl
  | add i j | sub i j | mul i j =>
    simp only [gate, evalExpr, dup δ, evalAlgBin, read i (.inl rfl), read j (.inr rfl),
      evalNodeOp] <;> rfl
  | mux k i j =>
    simp only [gate, evalExpr, dup δ, evalAlgBin, read i (.inl rfl), read j (.inr rfl),
      evalNodeOp, agree, portValue, bit]
    cases guard k
    · simp only [Bool.false_eq_true, ↓reduceIte, (S.ring r).zero_mul, (S.ring r).add_zero]
      rfl
    · simp only [↓reduceIte, (S.ring r).one_mul]
      rw [(S.ring r).add_comm, (S.ring r).add_assoc, (S.ring r).add_left_neg, (S.ring r).add_zero]

private theorem unit_degree {a : Ty S} {s : SecrecyLabel}
    (v : PhiVar Φ a s) (n : Nat) : phiVarDeg (List.replicate n 1) v = 1 := by
  induction v generalizing n with
  | here => cases n <;> rfl
  | there v ih => cases n with
    | zero => rfl
    | succ n => exact ih n

private theorem gate_degree (a : Access S r s Φ ps) (sp : Shared S Δ) (u : UnusedCtx Δ)
    (t : Bank S r s Δ) (ds : Array Nat) (dd : List Nat)
    (op : PolNodeOp (S.Carrier r)) (h : ∀ k ∈ portsOf op, k ∈ ps)
    (ok : ∀ i, readsWire op i → (t[i]?).map (fun v =>
      exprDegreeEnv (List.replicate Φ.length 1) dd (deref (Φ := Φ) v)) = ds[i]?) :
    exprDegreeEnv (List.replicate Φ.length 1) dd (gate a sp u op h t) =
      rawDegOfOp ds op := by
  have read (i : Nat) (used : readsWire op i) :
      exprDegreeEnv (List.replicate Φ.length 1) dd (wire (Φ := Φ) u t i) = ds.getD i 0 :=
    wire_obs u t (exprDegreeEnv (List.replicate Φ.length 1) dd) ds 0 rfl i (ok i used)
  cases op with
  | input i => exact unit_degree _ _
  | const c => rfl
  | scale c i => rw [gate, exprDegreeEnv, read i rfl]; rfl
  | add i j | sub i j | mul i j | mux _ i j =>
    simp only [gate, exprDegreeEnv, unit_degree, read i (.inl rfl), read j (.inr rfl),
      rawDegOfOp, rawDegWith] <;>
      exact Nat.max_eq_right (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _))

/-- The nested product has one component per output slot. -/
@[expose] def resultTy (S : AlgSig) (r : S.Regime) : List Nat → Ty S
  | [] => .unit
  | _ :: os => .prod (.alg r) (resultTy S r os)

@[expose] def unpack (S : AlgSig) (r : S.Regime) :
    (os : List Nat) → (resultTy S r os).denote → List (S.Carrier r)
  | [], _ => []
  | _ :: os, x => x.1 :: unpack S r os x.2

/-- The result type already contains every suffix. Pass that suffix
directly to the recursive call, including for repeated outputs. -/
@[expose] def outputsAux (sp : Shared S Δ) (u : UnusedCtx Δ) (t : Bank S r s Δ) :
    (os : List Nat) → (ty : Ty S) → ty = resultTy S r os → Expr S Φ Δ ty s
  | [], _, eq => eq.symm ▸ (.litUnit u)
  | i :: os, ty, eq =>
    let b := match ty with | .prod _ b => b | _ => ty
    have suffix : b = resultTy S r os := by subst ty; rfl
    have pair : Ty.prod (.alg r) b = ty := by rw [suffix, eq]; rfl
    pair ▸ (.pair sp (wire u t i) (outputsAux sp u t os b suffix))

/-- Results retain order and repetitions. -/
@[expose] def outputs (sp : Shared S Δ) (u : UnusedCtx Δ) (t : Bank S r s Δ) (os : List Nat) :
    Expr S Φ Δ (resultTy S r os) s :=
  outputsAux sp u t os (resultTy S r os) rfl

private theorem outputs_cons (sp : Shared S Δ) (u : UnusedCtx Δ) (t : Bank S r s Δ)
    (i : Nat) (os : List Nat) :
    outputs (Φ := Φ) sp u t (i :: os) = .pair sp (wire u t i) (outputs sp u t os) := rfl

private theorem outputs_eval (sp : Shared S Δ) (u : UnusedCtx Δ) (t : Bank S r s Δ)
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (vs : Array (S.Carrier r)) (dup : Duplicates sp)
    (os : List Nat) (ok : ∀ i ∈ os, (t[i]?).map (fun v => evalExpr φ δ (deref v)) = vs[i]?) :
    unpack S r os (evalExpr φ δ (outputs sp u t os)) =
      os.map (fun i => vs.getD i (S.ring r).zero) := by
  induction os with
  | nil => rfl
  | cons i os ih =>
    simp only [outputs_cons, resultTy, evalExpr, dup δ, unpack, List.map_cons]
    exact congr (congrArg List.cons (wire_obs u t (evalExpr φ δ) vs _ rfl i (ok _ (.head _))))
      (ih (fun j hj => ok _ (.tail _ hj)))

private theorem outputs_degree (sp : Shared S Δ) (u : UnusedCtx Δ) (t : Bank S r s Δ)
    (ds : Array Nat) (dd : List Nat) (m : Nat) (bound : ∀ i, ds.getD i 0 ≤ m)
    (os : List Nat) (ok : ∀ i ∈ os, (t[i]?).map (fun v =>
      exprDegreeEnv (List.replicate Φ.length 1) dd (deref (Φ := Φ) v)) = ds[i]?) :
    exprDegreeEnv (List.replicate Φ.length 1) dd (outputs (Φ := Φ) sp u t os) ≤ m := by
  induction os with
  | nil => exact Nat.zero_le _
  | cons i os ih =>
    simp only [outputs_cons, resultTy, exprDegreeEnv]
    apply Nat.max_le.mpr
    exact ⟨Nat.le_trans (Nat.le_of_eq (wire_obs u t (exprDegreeEnv (List.replicate Φ.length 1) dd)
      ds 0 rfl i (ok _ (.head _)))) (bound i), ih (fun j hj => ok _ (.tail _ hj))⟩

/-- A Core continuation with typed holes for live references. -/
structure OpenBody (S : AlgSig) (r : S.Regime) (s : SecrecyLabel)
    (Φ : List (Ty S × SecrecyLabel)) (Δ : Ctx S) (phase : Nat) (ty : Ty S) where
  close : Bank S r s Δ → Term S Φ Δ phase phase ty s

variable {phase : Nat} {ty : Ty S}

@[expose] def wrap (l : Uses) (n : Nat) (sp : Shared S Δ) (u : UnusedCtx Δ)
    (rhs : Bank S r s Δ → Wire S r s Φ Δ) :
    (b : Bool) → OpenBody S r s Φ (binding S r s b :: Δ) phase ty →
    OpenBody S r s Φ Δ phase ty
  | false, k => ⟨fun t => .letNeed .omega ⟨by decide, rfl⟩
      sp (rhs t) (k.close (advance l n false u t))⟩
  | true, k => ⟨fun t => .shiftCommit .localProver (UInt64.ofNat n) .omega ⟨by decide, by decide⟩
      sp (rhs t) (k.close (advance l n true u t))⟩

/-- The open builder traverses the source in order and shares the suffix
under either kind of binder. Applying it instantiates live Core variables.
Each gate adds one split and one unused-context node. Each surviving bank
entry needs one new 'there' node, regardless of the distance of its reads. -/
@[expose] def emit (a : Access S r s Φ ps) (l : Uses) (ty : Ty S)
    (finish : ∀ {Δ : Ctx S}, Shared S Δ → UnusedCtx Δ → Bank S r s Δ → Expr S Φ Δ ty s)
    (phase : Nat) :
    (ns : List (PolNode (S.Carrier r))) → (∀ k ∈ portRefs ns, k ∈ ps) →
    List Bool → Nat → {Δ : Ctx S} → Shared S Δ → UnusedCtx Δ →
    OpenBody S r s Φ Δ phase ty
  | [], _, _, _, _, sp, u => ⟨fun t => .ret (Nat.le_refl _) (finish sp u t)⟩
  | nd :: ns, h, mask, n, Δ, sp, u =>
    let rhs := gate a sp u nd.op (fun k hk => h k (List.mem_append_left _ hk))
    let b := mask.headD false
    let k := emit a l ty finish phase ns (fun k hk => h k (List.mem_append_right _ hk))
      mask.tail (n+1) (Δ := binding S r s b :: Δ) (.cons (by decide) (by decide) sp) (.cons rfl u)
    wrap l n sp u rhs b k

private theorem eval_advance (l : Uses) (n : Nat) (b : Bool) (u : UnusedCtx Δ)
    (t : Bank S r s Δ) (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (vs : Array (S.Carrier r))
    (size : vs.size = n) (h : Agrees l n t (fun v => evalExpr φ δ (deref v)) vs)
    (x : S.Carrier r) (p : Nat) :
    let y : EntryDenote (binding S r s b) :=
      match b with
      | false => x
      | true => CommittedCell.mk x p
    Agrees l (n+1) (advance l n b u t)
      (fun v => evalExpr φ (.cons y δ) (deref v)) (vs.push x) := by
  cases b <;>
    exact extend_agrees l n _ u t _ _ vs x size h rfl (fun v => by cases v <;> rfl)

private theorem emit_eval (d : PolDag (S.Carrier r)) (a : Access S r s Φ ps) (phase : Nat)
    (φ : PhiEnv Φ) (env : Nat → S.Carrier r) (guard : Nat → Bool)
    (agree : ∀ k h, lookupPhi φ (a k h) = portValue S r env guard k)
    (ns : List (PolNode (S.Carrier r))) (h : ∀ k ∈ portRefs ns, k ∈ ps)
    (mask : List Bool) (n : Nat) (suffix : d.nodes.drop n = ns) (bound : n ≤ d.nodes.length)
    (sp : Shared S Δ) (u : UnusedCtx Δ) (t : Bank S r s Δ) (δ : DeltaEnv Δ)
    (vs : Array (S.Carrier r)) (size : vs.size = n) (dup : Duplicates sp)
    (ok : Agrees (uses d) n t (fun v => evalExpr φ δ (deref v)) vs) (st : MachineState) :
    (outcomeVal (evalSem φ δ st ((emit a (uses d) (resultTy S r d.outputs)
      (fun sp u t => outputs sp u t d.outputs) phase ns h mask n sp u).close t)).1).map
      (unpack S r d.outputs) =
    some (d.outputs.map fun i => (evalDagArray (S.ring r) env guard vs ns).getD i (S.ring r).zero) := by
  induction ns generalizing mask n Δ vs st with
  | nil =>
    have eq : n = d.nodes.length := Nat.le_antisymm bound (List.drop_eq_nil_iff.mp suffix)
    rw [eq] at ok
    exact congrArg some (outputs_eval sp u t φ δ vs dup d.outputs (atOutput d ok))
  | cons nd ns ih =>
    have atNode : (d.nodes.drop n).head? = some nd := by rw [suffix]; rfl
    have rest : d.nodes.drop (n+1) = ns := by rw [List.drop_add_one_eq_tail_drop, suffix]; rfl
    have bound' : n + 1 ≤ d.nodes.length := by
      have len := congrArg List.length suffix
      rw [List.length_drop, List.length_cons] at len
      omega
    have here : ∀ k ∈ portsOf nd.op, k ∈ ps := fun k hk => h k (List.mem_append_left _ hk)
    have tail : ∀ k ∈ portRefs ns, k ∈ ps := fun k hk => h k (List.mem_append_right _ hk)
    have gateEq := gate_eval a sp u t φ δ vs env guard agree dup nd.op here
      (operand d n nd atNode ok)
    rw [emit]
    dsimp only
    cases hb : mask.headD false <;>
      simp only [wrap, evalSem, dup δ, gateEq, evalDagArray] <;>
      refine ih tail mask.tail (n+1) rest bound' _ _ _ _ (vs.push (evalNodeOp (S.ring r) env guard (fun i => vs.getD i (S.ring r).zero) nd.op)) (by rw [Array.size_push, size])
        (duplicates_cons dup _ _) ?_ _
    · exact eval_advance (uses d) n false u t φ δ vs size ok _ 0
    · exact eval_advance (uses d) n true u t φ δ vs size ok _ (phase + st.phaseOffset)

/-! ## Static metrics

Core charges one for each commitment even when its RHS is constant.
Virtual constants, including a constant-only return, retain degree zero. -/

@[expose] def peak (st : SweepState) : Nat :=
  max st.maxRawDeg (if st.committedCells = 0 then 0 else 1)

@[expose] def step (cap : Nat) (st : SweepState) (b : Bool) (raw : Nat) : SweepState :=
  ⟨st.outDegs.push (if b then 1 else raw), max st.maxRawDeg raw,
    if b then st.committedCells + 1 else st.committedCells,
    st.ok && decide (cutGateDegree b raw ≤ cap)⟩

private theorem step_peak (cap : Nat) (st : SweepState) (b : Bool) (raw : Nat) :
    peak (step cap st b raw) = max (peak st) (cutGateDegree b raw) := by
  cases b
  · change max (max st.maxRawDeg raw) (if st.committedCells = 0 then 0 else 1) =
      max (max st.maxRawDeg (if st.committedCells = 0 then 0 else 1)) raw
    omega
  · have ne : st.committedCells + 1 ≠ 0 := Nat.succ_ne_zero _
    simp only [step, peak, ↓reduceIte, ne]
    change max (max st.maxRawDeg raw) 1 =
      max (max st.maxRawDeg (if st.committedCells = 0 then 0 else 1)) (max 1 raw)
    split <;> omega

private theorem step_bound (cap : Nat) (st : SweepState) (b : Bool) (raw i : Nat)
    (bound : ∀ j, st.outDegs.getD j 0 ≤ peak st) :
    (step cap st b raw).outDegs.getD i 0 ≤ peak (step cap st b raw) := by
  rw [step_peak, step, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split
  · exact Nat.le_trans ((cutGateDegree_bounds _ _ _).mp (Nat.le_refl _)).2 (Nat.le_max_right ..)
  · rw [← Array.getD_eq_getD_getElem?]
    exact Nat.le_trans (bound i) (Nat.le_max_left ..)

abbrev degrees (Φ : List (Ty S × SecrecyLabel)) (dd : List Nat) (v : Ref S r s Δ) : Nat :=
  exprDegreeEnv (List.replicate Φ.length 1) dd (deref (Φ := Φ) v)

private theorem degree_advance (l : Uses) (n : Nat) (b : Bool) (u : UnusedCtx Δ)
    (t : Bank S r s Δ) (Φ : List (Ty S × SecrecyLabel)) (dd : List Nat) (st : SweepState)
    (size : st.outDegs.size = n) (h : Agrees l n t (degrees Φ dd) st.outDegs)
    (cap raw : Nat) :
    Agrees l (n+1) (advance l n b u t)
      (degrees Φ ((if b then 1 else raw) :: dd)) (step cap st b raw).outDegs := by
  cases b <;>
    exact extend_agrees l n _ u t _ _ _ _ size h rfl (fun v => by cases v <;> rfl)

private theorem emit_degree (d : PolDag (S.Carrier r)) (a : Access S r s Φ ps) (phase cap : Nat)
    (ns : List (PolNode (S.Carrier r))) (h : ∀ k ∈ portRefs ns, k ∈ ps)
    (mask : List Bool) (n : Nat) (suffix : d.nodes.drop n = ns) (bound : n ≤ d.nodes.length)
    (sp : Shared S Δ) (u : UnusedCtx Δ) (t : Bank S r s Δ) (dd : List Nat)
    (st : SweepState) (size : st.outDegs.size = n)
    (ok : Agrees (uses d) n t (degrees Φ dd) st.outDegs)
    (fits : ∀ i, st.outDegs.getD i 0 ≤ peak st) (len : ns.length = mask.length) :
    max (peak st) (costStaticCircuitEnv (List.replicate Φ.length 1) dd
      ((emit a (uses d) (resultTy S r d.outputs)
      (fun sp u t => outputs sp u t d.outputs) phase ns h mask n sp u).close t)).maxDegree =
        peak (sweepDagGo cap st ns mask) := by
  induction ns generalizing mask n Δ dd st with
  | nil =>
    have eq : n = d.nodes.length := Nat.le_antisymm bound (List.drop_eq_nil_iff.mp suffix)
    rw [eq] at ok
    have hm : mask = [] := List.length_eq_zero_iff.mp len.symm
    subst mask
    exact Nat.max_eq_left (outputs_degree sp u t _ _ _ fits d.outputs (atOutput d ok))
  | cons nd ns ih =>
    cases mask with
    | nil => cases len
    | cons b mask =>
      have atNode : (d.nodes.drop n).head? = some nd := by rw [suffix]; rfl
      have rest : d.nodes.drop (n+1) = ns := by rw [List.drop_add_one_eq_tail_drop, suffix]; rfl
      have bound' : n + 1 ≤ d.nodes.length := by
        have len := congrArg List.length suffix
        rw [List.length_drop, List.length_cons] at len
        omega
      have here : ∀ k ∈ portsOf nd.op, k ∈ ps := fun k hk => h k (List.mem_append_left _ hk)
      have tail : ∀ k ∈ portRefs ns, k ∈ ps := fun k hk => h k (List.mem_append_right _ hk)
      have gateEq := gate_degree a sp u t st.outDegs dd nd.op here (operand d n nd atNode ok)
      let raw := rawDegOfOp st.outDegs nd.op
      have recEq := ih tail mask (n+1) rest bound'
        (Δ := binding S r s b :: Δ) (.cons (by decide) (by decide) sp) (.cons rfl u)
        (advance (uses d) n b u t) ((if b then 1 else raw) :: dd) (step cap st b raw)
        (by rw [step, Array.size_push, size])
        (degree_advance _ _ _ _ _ _ _ _ size ok cap raw)
        (fun i => step_bound _ _ _ _ i fits) (Nat.succ.inj len)
      rw [step_peak] at recEq
      cases b <;>
        simp only [emit, List.headD, List.tail, wrap, costStaticCircuitEnv,
          CircuitMetrics.seq, gateEq] <;> rw [← Nat.max_assoc] <;> exact recEq

private theorem emit_cells (a : Access S r s Φ ps) (l : Uses) (os : List Nat) (phase : Nat)
    (ns : List (PolNode (S.Carrier r))) (h : ∀ k ∈ portRefs ns, k ∈ ps)
    (mask : List Bool) (n : Nat) (sp : Shared S Δ) (u : UnusedCtx Δ) (t : Bank S r s Δ)
    (pd dd : List Nat) (len : ns.length = mask.length) :
    (costStaticCircuitEnv pd dd ((emit a l (resultTy S r os)
      (fun sp u t => outputs sp u t os) phase ns h mask n sp u).close t)).committedCells =
      popcountBoolList mask := by
  induction ns generalizing mask n Δ dd with
  | nil => cases mask with
    | nil => rfl
    | cons => cases len
  | cons nd ns ih =>
    cases mask with
    | nil => cases len
    | cons b mask =>
      cases b <;> simp only [emit, List.headD, List.tail, wrap, costStaticCircuitEnv,
        CircuitMetrics.seq, popcountBoolList, ↓reduceIte, Bool.false_eq_true, CircuitMetrics.zero] <;>
        exact congrArg (Nat.add _) (ih _ _ _ _ _ _ _ (Nat.succ.inj len))

private theorem peak_bound (cap : Nat) (ns : List (PolNode (S.Carrier r))) (mask : List Bool)
    (st : SweepState) (bound : peak st ≤ cap) (ok : (sweepDagGo cap st ns mask).ok = true) :
    peak (sweepDagGo cap st ns mask) ≤ cap := by
  induction ns generalizing mask st with
  | nil => cases mask <;> first | exact bound | contradiction
  | cons nd ns ih =>
    cases mask with
    | nil => contradiction
    | cons b mask =>
      let raw := rawDegOfOp st.outDegs nd.op
      have valid : (step cap st b raw).ok = true := by
        cases hf : (step cap st b raw).ok with
        | true => rfl
        | false =>
          exact Bool.noConfusion (ok.symm.trans
            (sweepDagGo_ok_false_sticky cap ns mask (step cap st b raw) hf))
      have charge : cutGateDegree b raw ≤ cap :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp valid).2
      exact ih mask (step cap st b raw) (step_peak cap st b raw ▸ Nat.max_le.mpr ⟨bound, charge⟩) ok

private theorem empty_agrees (l : Uses) (obs : Ref S r s [] → α) :
    Agrees l 0 ∅ obs #[] := by
  intro i _
  simp

end Lower

open Lower

/-- Construct the typed open Core program in a single gate traversal.
Closing the bank materializes Core's proof-relevant variables, with one
weakening per surviving wire per binder. -/
@[expose] def openCutAssign (S : AlgSig) (r : S.Regime) (s : SecrecyLabel) (phase : Nat)
    (d : PolDag (S.Carrier r)) (cert : CutAssignCert) :
    let ps := ports d.nodes
    OpenBody S r s (viewCtx S r s ps (selectors ps)) [] phase (resultTy S r d.outputs) :=
  emit (access S r s (ports d.nodes)) (uses d) (resultTy S r d.outputs)
    (fun sp u t => outputs sp u t d.outputs) phase d.nodes
    (fun _ h => mem_ports.mpr h) cert.cutMask 0 .nil .nil

@[expose] def lowerCutAssignAt (S : AlgSig) (r : S.Regime) (s : SecrecyLabel) (phase : Nat)
    (d : PolDag (S.Carrier r)) (cert : CutAssignCert) :
    Term S (inputCtxAt S r s (ports d.nodes)) [] phase phase (resultTy S r d.outputs) s :=
  prepare S r s (ports d.nodes) phase _ (selectors (ports d.nodes))
    (fun _ hk => mem_selectors.mp hk) ((openCutAssign S r s phase d cert).close ∅)

/-- Public specialization for the arena and loop consumers. As for
evalPolDag, this total specification covers even malformed graphs.
Use lowerCutAssign? to validate untrusted graphs and assignments. -/
@[expose] def lowerCutAssign (S : AlgSig) (r : S.Regime) (phase : Nat)
    (d : PolDag (S.Carrier r)) (cert : CutAssignCert) :
    Term S (inputCtx S r (ports d.nodes)) [] phase phase (resultTy S r d.outputs) .pub :=
  lowerCutAssignAt S r .pub phase d cert

/-- The checked pass builds a typed open program, leaving the unary
de Bruijn paths unmaterialized. The scope, polarity and degree sweeps
all finish before building the continuation. -/
@[expose] def openCutAssign? (S : AlgSig) (r : S.Regime) (s : SecrecyLabel) (phase : Nat)
    (d : PolDag (S.Carrier r)) (cert : CutAssignCert) :
    let ps := ports d.nodes
    Option (OpenBody S r s (viewCtx S r s ps (selectors ps)) [] phase (resultTy S r d.outputs)) :=
  if d.isWellScoped && matchesDagPols d cert && (sweepDagChecked d.nodes cert).ok then
    some (openCutAssign S r s phase d cert)
  else none

/-- Materialize unary Core references only when a consumer needs the
full syntax. The cost of this step includes the sum of live widths
and the lengths of the input and selector paths. -/
@[expose] def closeCutAssign (S : AlgSig) (r : S.Regime) (s : SecrecyLabel) (phase : Nat)
    (d : PolDag (S.Carrier r))
    (k : OpenBody S r s (viewCtx S r s (ports d.nodes) (selectors (ports d.nodes))) []
      phase (resultTy S r d.outputs)) :
    Term S (inputCtxAt S r s (ports d.nodes)) [] phase phase (resultTy S r d.outputs) s :=
  prepare S r s (ports d.nodes) phase _ (selectors (ports d.nodes))
    (fun _ hk => mem_selectors.mp hk) (k.close ∅)

/-- Reject malformed references, missing or surplus mask bits, inconsistent
polarities and over-cap gates before producing any Core syntax. -/
@[expose] def lowerCutAssign? (S : AlgSig) (r : S.Regime) (s : SecrecyLabel) (phase : Nat)
    (d : PolDag (S.Carrier r)) (cert : CutAssignCert) :
    Option (Term S (inputCtxAt S r s (ports d.nodes)) [] phase phase (resultTy S r d.outputs) s) :=
  (openCutAssign? S r s phase d cert).map (closeCutAssign S r s phase d)

private theorem eval_from_ports (S : AlgSig) (r : S.Regime) (s : SecrecyLabel) (phase : Nat)
    (d : PolDag (S.Carrier r)) (cert : CutAssignCert)
    (env : Nat → S.Carrier r) (guard : Nat → Bool) (st : MachineState)
    (φ : PhiEnv (inputCtxAt S r s (ports d.nodes)))
    (agree : ∀ k (h : k ∈ ports d.nodes),
      lookupPhi φ (rawVar S r s k (ports d.nodes) h) = inputValue S r env guard k) :
    (outcomeVal (evalSem φ .nil st
      (lowerCutAssignAt S r s phase d cert)).1).map (unpack S r d.outputs) =
        some (evalPolDag (S.ring r) env guard d) := by
  erw [lowerCutAssignAt, prepare_eval S r s _ phase _ env guard st φ agree]
  exact emit_eval d (access S r s (ports d.nodes)) phase _ env guard (access_eval _ φ _ _ agree)
    d.nodes (fun _ h => mem_ports.mpr h) cert.cutMask 0 rfl (Nat.zero_le _) .nil .nil ∅ .nil
    #[] rfl (fun δ => by cases δ; rfl) (empty_agrees _ _) st

theorem lowerCutAssignAt_evalSem (S : AlgSig) (r : S.Regime) (s : SecrecyLabel) (phase : Nat)
    (d : PolDag (S.Carrier r)) (cert : CutAssignCert)
    (env : Nat → S.Carrier r) (guard : Nat → Bool) (st : MachineState) :
    (outcomeVal (evalSem (inputsAt S r s (ports d.nodes) env guard) .nil st
      (lowerCutAssignAt S r s phase d cert)).1).map (unpack S r d.outputs) =
        some (evalPolDag (S.ring r) env guard d) :=
  eval_from_ports S r s phase d cert env guard st _ (fun k h => rawVar_eval S r s env guard k _ h)

/-- Every well-typed caller environment induces a Boolean-valued guard
function at the actual Core boundary. -/
theorem lowerCutAssign_all_inputs (S : AlgSig) (r : S.Regime) (phase : Nat)
    (d : PolDag (S.Carrier r)) (cert : CutAssignCert)
    (φ : PhiEnv (inputCtx S r (ports d.nodes))) (st : MachineState) :
    (outcomeVal (evalSem φ .nil st
      (lowerCutAssign S r phase d cert)).1).map (unpack S r d.outputs) =
        some (evalPolDag (S.ring r) (readInputs S r (ports d.nodes) φ)
          (readGuards S r (ports d.nodes) φ) d) :=
  eval_from_ports S r .pub phase d cert _ _ st φ (readPorts S r _ φ)

theorem lowerCutAssign_evalSem (S : AlgSig) (r : S.Regime) (phase : Nat)
    (d : PolDag (S.Carrier r)) (cert : CutAssignCert)
    (env : Nat → S.Carrier r) (guard : Nat → Bool) (st : MachineState) :
    (outcomeVal (evalSem (inputs S r (ports d.nodes) env guard) .nil st
      (lowerCutAssign S r phase d cert)).1).map (unpack S r d.outputs) =
        some (evalPolDag (S.ring r) env guard d) :=
  lowerCutAssignAt_evalSem S r .pub phase d cert env guard st

theorem lowerCutAssignAt_committedCells (S : AlgSig) (r : S.Regime) (s : SecrecyLabel) (phase : Nat)
    (d : PolDag (S.Carrier r)) (cert : CutAssignCert) (h : d.nodes.length = cert.cutMask.length) :
    (costStaticCircuit (lowerCutAssignAt S r s phase d cert)).committedCells =
      cert.cutMask.countP id := by
  rw [lowerCutAssignAt, prepare_cost, ← popcountBoolList_eq_countP]
  exact emit_cells (access S r s _) (uses d) d.outputs phase d.nodes
    (fun _ h => mem_ports.mpr h) _ 0 .nil .nil ∅ _ _ h

theorem lowerCutAssign_committedCells (S : AlgSig) (r : S.Regime) (phase : Nat)
    (d : PolDag (S.Carrier r)) (cert : CutAssignCert) (h : d.nodes.length = cert.cutMask.length) :
    (costStaticCircuit (lowerCutAssign S r phase d cert)).committedCells = cert.cutMask.countP id :=
  lowerCutAssignAt_committedCells S r .pub phase d cert h

/-- Exact static degree for arbitrary assignments of either secrecy label.
A constant-only virtual graph costs zero. A committed constant costs one. -/
theorem lowerCutAssignAt_maxDegree (S : AlgSig) (r : S.Regime) (s : SecrecyLabel) (phase : Nat)
    (d : PolDag (S.Carrier r)) (cert : CutAssignCert) (len : d.nodes.length = cert.cutMask.length) :
    (costStaticCircuit (lowerCutAssignAt S r s phase d cert)).maxDegree =
      peak (sweepDagChecked d.nodes cert) := by
  rw [lowerCutAssignAt, prepare_cost]
  have deg := emit_degree d (access S r s (ports d.nodes)) phase cert.maxDeg d.nodes
    (fun _ h => mem_ports.mpr h) cert.cutMask 0 rfl (Nat.zero_le _) .nil .nil ∅ []
    initSweepState rfl (empty_agrees _ _) (by intro i; simp [initSweepState]) len
  rw [show peak initSweepState = 0 from rfl, Nat.zero_max] at deg
  exact deg

theorem lowerCutAssign_maxDegree (S : AlgSig) (r : S.Regime) (phase : Nat)
    (d : PolDag (S.Carrier r)) (cert : CutAssignCert) (len : d.nodes.length = cert.cutMask.length) :
    (costStaticCircuit (lowerCutAssign S r phase d cert)).maxDegree =
      peak (sweepDagChecked d.nodes cert) :=
  lowerCutAssignAt_maxDegree S r .pub phase d cert len

private theorem maskLength {R : Type} {d : PolDag R} {cert : CutAssignCert}
    (h : matchesDagPols d cert = true) : d.nodes.length = cert.cutMask.length := by
  have eq : cert.cutMask = polMaskOfDag d := beq_iff_eq.mp h
  rw [eq, polMaskOfDag, List.length_map]

/-- The checked compiler rejects malformed references and establishes the
same degree cap, exact cell count and all-input result for either label. -/
theorem lowerCutAssign?_sound {S : AlgSig} {r : S.Regime} {s : SecrecyLabel} {phase : Nat}
    {d : PolDag (S.Carrier r)} {cert : CutAssignCert}
    {t : Term S (inputCtxAt S r s (ports d.nodes)) [] phase phase (resultTy S r d.outputs) s}
    (ok : lowerCutAssign? S r s phase d cert = some t) :
    d.isWellScoped = true ∧ matchesDagPols d cert = true ∧
    (costStaticCircuit t).maxDegree ≤ cert.maxDeg ∧
    (costStaticCircuit t).committedCells = cert.cutMask.countP id ∧
    ∀ env guard st, (outcomeVal (evalSem (inputsAt S r s (ports d.nodes) env guard)
      .nil st t).1).map (unpack S r d.outputs) = some (evalPolDag (S.ring r) env guard d) := by
  unfold lowerCutAssign? openCutAssign? at ok
  split at ok
  · next checked =>
    change some (lowerCutAssignAt S r s phase d cert) = some t at ok
    cases ok
    obtain ⟨⟨scope,mask⟩,sweep⟩ := (Bool.and_eq_true_iff.mp checked).imp_left Bool.and_eq_true_iff.mp
    have len := maskLength mask
    refine ⟨scope, mask, ?_, lowerCutAssignAt_committedCells S r s phase d cert len,
      lowerCutAssignAt_evalSem S r s phase d cert⟩
    rw [lowerCutAssignAt_maxDegree S r s phase d cert len]
    exact peak_bound (r := r) cert.maxDeg d.nodes cert.cutMask initSweepState (Nat.zero_le _) sweep
  · contradiction

/-- Index-based clients can use the checked sweep to read the exact
static costs without expanding a single Core variable. The closed body
has these costs and agrees with the source on every input. -/
theorem openCutAssign?_sound {S : AlgSig} {r : S.Regime} {s : SecrecyLabel} {phase : Nat}
    {d : PolDag (S.Carrier r)} {cert : CutAssignCert}
    {k : OpenBody S r s (viewCtx S r s (ports d.nodes) (selectors (ports d.nodes))) []
      phase (resultTy S r d.outputs)}
    (ok : openCutAssign? S r s phase d cert = some k) :
    let t := closeCutAssign S r s phase d k
    d.isWellScoped = true ∧
    (costStaticCircuit t).maxDegree = peak (sweepDagChecked d.nodes cert) ∧
    (costStaticCircuit t).maxDegree ≤ cert.maxDeg ∧
    (costStaticCircuit t).committedCells = cert.cutMask.countP id ∧
    ∀ env guard st, (outcomeVal (evalSem (inputsAt S r s (ports d.nodes) env guard)
      .nil st t).1).map (unpack S r d.outputs) = some (evalPolDag (S.ring r) env guard d) := by
  have closed : lowerCutAssign? S r s phase d cert = some (closeCutAssign S r s phase d k) :=
    congrArg (Option.map (closeCutAssign S r s phase d)) ok
  obtain ⟨scope,mask,rest⟩ := lowerCutAssign?_sound closed
  refine ⟨scope,?_,rest⟩
  unfold openCutAssign? at ok
  split at ok
  · cases ok
    exact lowerCutAssignAt_maxDegree S r s phase d cert (maskLength mask)
  · contradiction

theorem checkCutFeasible_lower_checked (S : AlgSig) (r : S.Regime) [DecidableEq (S.Carrier r)]
    (s : SecrecyLabel) (phase : Nat) (before after : PolDag (S.Carrier r)) (cert : CutAssignCert)
    (ok : checkCutFeasible before after cert = true) :
    lowerCutAssign? S r s phase after cert = some (lowerCutAssignAt S r s phase after cert) := by
  simp only [checkCutFeasible, Bool.and_eq_true] at ok
  rw [lowerCutAssign?, openCutAssign?, ok.1.1.1.2, ok.1.2, ok.2]
  rfl

/-- Compare Core to the backend's floor-at-one price convention. At cap
zero the exact Core degree remains zero even when pricing uses one. -/
theorem checkCutFeasible_lower_degree (S : AlgSig) (r : S.Regime) [DecidableEq (S.Carrier r)]
    (s : SecrecyLabel) (phase : Nat) (before after : PolDag (S.Carrier r)) (cert : CutAssignCert)
    (ok : checkCutFeasible before after cert = true) :
    let deg := (costStaticCircuit (lowerCutAssignAt S r s phase after cert)).maxDegree
    deg ≤ cert.maxDeg ∧ max 1 deg = (dagCircuitMetrics after).maxDegree := by
  have valid := lowerCutAssign?_sound (checkCutFeasible_lower_checked S r s phase before after cert ok)
  refine ⟨valid.2.2.1, ?_⟩
  obtain ⟨_, _, eq, _⟩ := sweepDagGo_ok_bounds cert.maxDeg after.nodes cert.cutMask initSweepState
    (Nat.zero_le _) (Bool.and_eq_true_iff.mp ok).2
  have mask : cert.cutMask = polMaskOfDag after := beq_iff_eq.mp valid.2.1
  rw [mask] at eq
  rw [lowerCutAssignAt_maxDegree S r s phase after cert (maskLength valid.2.1), peak,
    sweepDagChecked, mask, eq, dagCircuitMetrics, dagMetricsOfSweep]
  rw [← Nat.max_assoc]
  apply Nat.max_eq_left
  split
  · exact Nat.zero_le _
  · exact Nat.le_max_left _ _

theorem checkCutFeasible_lower_sound (S : AlgSig) (r : S.Regime) [DecidableEq (S.Carrier r)]
    (phase : Nat) (before after : PolDag (S.Carrier r)) (cert : CutAssignCert)
    (ok : checkCutFeasible before after cert = true) :
    (costStaticCircuit (lowerCutAssign S r phase after cert)).committedCells = cert.cutMask.countP id ∧
    ∀ env guard st, (outcomeVal (evalSem (inputs S r (ports after.nodes) env guard) .nil st
      (lowerCutAssign S r phase after cert)).1).map (unpack S r after.outputs) =
        some (evalPolDag (S.ring r) env guard before) := by
  have valid := lowerCutAssign?_sound (checkCutFeasible_lower_checked S r .pub phase before after cert ok)
  refine ⟨valid.2.2.2.1, ?_⟩
  intro env guard st
  exact (valid.2.2.2.2 env guard st).trans
    (congrArg some ((checkCutFeasible_sound (S.ring r) before after cert ok).1 env guard))

theorem checkCutAssign_lower_sound (S : AlgSig) (r : S.Regime) [DecidableEq (S.Carrier r)]
    (phase : Nat) (before after : PolDag (S.Carrier r)) (cert : CutAssignCert)
    (spec : ProofBackendSpec) (ok : checkCutAssign before after cert spec = true) :
    (costStaticCircuit (lowerCutAssign S r phase after cert)).committedCells = cert.cutMask.countP id ∧
    ∀ env guard st, (outcomeVal (evalSem (inputs S r (ports after.nodes) env guard) .nil st
      (lowerCutAssign S r phase after cert)).1).map (unpack S r after.outputs) =
        some (evalPolDag (S.ring r) env guard before) := by
  exact checkCutFeasible_lower_sound S r phase before after cert (Bool.and_eq_true_iff.mp ok).1

/-- A public choice between ten and twenty. -/
@[expose] def selectorExample : PolDag Int :=
  ⟨[⟨.const 10, .neg⟩, ⟨.const 20, .neg⟩, ⟨.mux 0 0 1, .neg⟩], [2]⟩

/-- Seven in an arithmetic selector slot would yield
`20 + 7 * (10 - 20) = -50`. The typed interface permits only ten or twenty. -/
theorem forged_selector_impossible (phase : Nat) (st : MachineState)
    (φ : PhiEnv (inputCtx stdAlgSig .intRing (ports selectorExample.nodes))) :
    let t := lowerCutAssign stdAlgSig .intRing phase selectorExample ⟨[false,false,false], 1⟩
    let out : Option (List Int) := (outcomeVal (evalSem φ .nil st t).1).map
      (unpack stdAlgSig .intRing selectorExample.outputs)
    (out = some [10] ∨ out = some [20]) ∧ out ≠ some [-50] := by
  dsimp only
  erw [lowerCutAssign_all_inputs stdAlgSig .intRing phase selectorExample _ φ st]
  let g := readGuards stdAlgSig .intRing (ports selectorExample.nodes) φ
  change (some [if g 0 then (10 : Int) else 20] = some [10] ∨
    some [if g 0 then (10 : Int) else 20] = some [20]) ∧
    some [if g 0 then (10 : Int) else 20] ≠ some [-50]
  cases g 0 <;> decide

/-- A virtual constant multiplier must not raise the degree of x². -/
theorem lowerCutAssign_constant_degree :
    let d : PolDag Int := ⟨[⟨.input 0, .neg⟩, ⟨.const 7, .neg⟩, ⟨.mul 0 0, .neg⟩,
      ⟨.mul 2 1, .neg⟩], [3]⟩
    let c : CutAssignCert := ⟨[false, false, false, false], 2⟩
    (sweepDagChecked d.nodes c).maxRawDeg = 2 ∧
      (costStaticCircuit (lowerCutAssign stdAlgSig .intRing 0 d c)).maxDegree = 2 :=
  by
    intro d c
    exact ⟨rfl, (lowerCutAssign_maxDegree stdAlgSig .intRing 0 d c rfl).trans rfl⟩

/-- A live selector raises a quadratic arm to degree three. A cut on
the product brings the mux back under the degree-two cap. -/
theorem mux_cut_degree :
    let ns : List (PolNode Int) :=
      [⟨.input 4, .neg⟩, ⟨.mul 0 0, .neg⟩, ⟨.mux 8 0 1, .neg⟩]
    (sweepDagChecked ns ⟨[false, false, false], 2⟩).ok = false ∧
    (sweepDagChecked ns ⟨[false, false, false], 3⟩).maxRawDeg = 3 ∧
    (sweepDagChecked ns ⟨[false, true, false], 2⟩).ok = true :=
  ⟨rfl, rfl, rfl⟩

/-- A hidden input, a committed square, a public Boolean selector and
repeated outputs exercise the checked compiler and the Core consumer. -/
theorem checked_hidden_mux :
    let d : PolDag Int :=
      ⟨[⟨.input 4, .neg⟩, ⟨.mul 0 0, .pos⟩, ⟨.mux 8 0 1, .neg⟩], [2,1,2]⟩
    let c : CutAssignCert := ⟨[false,true,false], 2⟩
    let t := lowerCutAssignAt stdAlgSig .intRing .hid 0 d c
    lowerCutAssign? stdAlgSig .intRing .hid 0 d c = some t ∧
      (costStaticCircuit t).maxDegree = 2 ∧ (costStaticCircuit t).committedCells = 1 ∧
      ∀ st, (outcomeVal (evalSem
        (inputsAt stdAlgSig .intRing .hid (ports d.nodes) (fun _ => (3 : Int)) (fun _ => false))
        .nil st t).1).map (unpack stdAlgSig .intRing d.outputs) = some [(9 : Int),9,9] := by
  intro d c t
  refine ⟨rfl, (lowerCutAssignAt_maxDegree stdAlgSig .intRing .hid 0 d c rfl).trans rfl,
    (lowerCutAssignAt_committedCells stdAlgSig .intRing .hid 0 d c rfl).trans rfl, ?_⟩
  intro st
  exact (lowerCutAssignAt_evalSem stdAlgSig .intRing .hid 0 d c
    (fun _ => (3 : Int)) (fun _ => false) st).trans rfl

/-- Neither a self-reference nor a missing output nor a short mask
gets a fabricated value at the checked entry. -/
theorem checked_rejects_bad_scope :
    let c : CutAssignCert := ⟨[false], 1⟩
    lowerCutAssign? stdAlgSig .intRing .pub 0 ⟨[⟨.add 0 0, .neg⟩], [0]⟩ c = none ∧
    lowerCutAssign? stdAlgSig .intRing .pub 0 ⟨[⟨.input 4, .neg⟩], [1]⟩ c = none ∧
    lowerCutAssign? stdAlgSig .intRing .pub 0 ⟨[⟨.input 4, .neg⟩], [0]⟩ ⟨[], 1⟩ = none :=
  ⟨rfl, rfl, rfl⟩

end Aurora.Rewrite.CutAssign

end
