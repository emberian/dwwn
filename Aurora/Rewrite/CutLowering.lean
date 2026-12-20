module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.CutAssign

public section

namespace Aurora.Rewrite.CutAssign

open Aurora.Prelude
open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Meta.Stage
open Aurora.Proof.MBP
open Aurora.Proof.FoldCore
open Aurora.Choreo
open Aurora.Rewrite

/-! ## Open compilation to Core

The ambient context contains only external ports. A selector is a Core Boolean.
Its two literal branches share the same continuation through letPhi.
The reverse cut prefix determines the type of every slot in the shared stack.
A cut is read through readCommitted, all other gates through letNeed. -/

namespace Lower
variable (S : AlgSig) (r : S.Regime)

abbrev Port := Bool × Nat

@[expose] def portsOf {R : Type} : PolNodeOp R → List Port
  | .input i => [(false, i)]
  | .mux i _ _ => [(true, i)]
  | _ => []

@[expose] def portRefs {R : Type} (ns : List (PolNode R)) : List Port :=
  ns.flatMap fun nd => portsOf nd.op

/-- Bind a repeated selector or external input only once. Algebraic input
indices and selector indices denote distinct ports even when equal. -/
@[expose] def ports {R : Type} (ns : List (PolNode R)) : List Port :=
  (portRefs ns).eraseDups

theorem ports_repeated_key :
    ports ([⟨.input 0, .neg⟩, ⟨.input 0, .neg⟩,
      ⟨.mux 0 0 1, .neg⟩, ⟨.mux 0 1 2, .neg⟩] : List (PolNode Int)) =
      [(false, 0), (true, 0)] := by decide

@[expose] def portValue (env : Nat → S.Carrier r) (guard : Nat → Bool) : Port → S.Carrier r
  | (false, i) => env i
  | (true, i) => if guard i then (S.ring r).one else (S.ring r).zero

/-- Public ports have different Core types. A Boolean port cannot be
inhabited by a caller-supplied algebraic value. -/
@[expose] def portTy : Port → Ty S
  | (false, _) => .alg r
  | (true, _) => .bool

@[expose] def inputCtx : List Port → List (Ty S × SecrecyLabel)
  | [] => []
  | k :: ks => (portTy S r k, .pub) :: inputCtx ks

@[expose] def inputValue (env : Nat → S.Carrier r) (guard : Nat → Bool) :
    (k : Port) → (portTy S r k).denote
  | (false, i) => env i
  | (true, i) => guard i

@[expose] def inputs : (ps : List Port) → (Nat → S.Carrier r) → (Nat → Bool) →
    PhiEnv (inputCtx S r ps)
  | [], _, _ => .nil
  | p :: ps, env, guard => .cons (inputValue S r env guard p) (inputs ps env guard)

/-- Introduce the algebraic port view from right to left. Its variables
are a prefix, with the caller's original typed ports at the end. -/
@[expose] def viewCtx (ps : List Port) : List Port → List (Ty S × SecrecyLabel)
  | [] => inputCtx S r ps
  | _ :: ks => (.alg r, .pub) :: viewCtx ps ks

@[expose] def viewEnv (ps : List Port) (φ : PhiEnv (inputCtx S r ps)) (env : Nat → S.Carrier r) (guard : Nat → Bool) :
    (ks : List Port) → PhiEnv (viewCtx S r ps ks)
  | [] => φ
  | k :: ks => .cons (portValue S r env guard k) (viewEnv ps φ env guard ks)

@[expose] def rawVar (k : Port) :
    (ps : List Port) → k ∈ ps → PhiVar (inputCtx S r ps) (portTy S r k) .pub
  | [], h => False.elim (List.not_mem_nil h)
  | p :: ps, h =>
    if eq : p = k then eq ▸ (PhiVar.here (ty := portTy S r p) (Φ := inputCtx S r ps)
      (sEntry := .pub) (sUse := .pub) rfl)
    else .there (rawVar k ps ((List.mem_cons.mp h).resolve_left (Ne.symm eq)))

private theorem rawVar_eval (env : Nat → S.Carrier r) (guard : Nat → Bool)
    (k : Port) : ∀ (ps : List Port) (h : k ∈ ps),
      lookupPhi (inputs S r ps env guard) (rawVar S r k ps h) = inputValue S r env guard k
  | [], h => False.elim (List.not_mem_nil h)
  | p :: ps, h => by
    by_cases eq : p = k
    · subst p; simp only [inputs, rawVar, ↓reduceDIte]; rfl
    · simp only [inputs, rawVar, eq, ↓reduceDIte]
      exact rawVar_eval env guard k ps _

@[expose] def external (ps : List Port) (k : Port) (h : k ∈ ps) :
    (ks : List Port) → PhiVar (viewCtx S r ps ks) (portTy S r k) .pub
  | [] => rawVar S r k ps h
  | _ :: ks => .there (external ps k h ks)

/-- Read the first occurrence of each logical key. Duplicate references
share that same port, even in a hand-constructed caller environment. -/
@[expose] def readInputs (ps : List Port) (φ : PhiEnv (inputCtx S r ps)) (i : Nat) :
    S.Carrier r :=
  if h : (false, i) ∈ ps then lookupPhi φ (rawVar S r (false, i) ps h) else (S.ring r).zero

@[expose] def readGuards (ps : List Port) (φ : PhiEnv (inputCtx S r ps)) (i : Nat) :
    Bool :=
  if h : (true, i) ∈ ps then lookupPhi φ (rawVar S r (true, i) ps h) else false

private theorem readPorts (ps : List Port) (φ : PhiEnv (inputCtx S r ps)) :
    ∀ k (h : k ∈ ps), lookupPhi φ (rawVar S r k ps h) =
      inputValue S r (readInputs S r ps φ) (readGuards S r ps φ) k
  | (false, i), h => by simp only [inputValue, readInputs, h, ↓reduceDIte]
  | (true, i), h => by simp only [inputValue, readGuards, h, ↓reduceDIte]

private theorem external_eval (env : Nat → S.Carrier r) (guard : Nat → Bool)
    (ps : List Port) (φ : PhiEnv (inputCtx S r ps))
    (agree : ∀ k (h : k ∈ ps), lookupPhi φ (rawVar S r k ps h) = inputValue S r env guard k) (k : Port) (h : k ∈ ps) : ∀ ks,
    lookupPhi (viewEnv S r ps φ env guard ks) (external S r ps k h ks) = inputValue S r env guard k
  | [] => agree k h
  | _ :: ks => external_eval env guard ps φ agree k h ks

/-- Convert a typed selector once, using two literal arms and one shared
continuation. This works for any commutative ring, including rings where
a test for idempotence would admit nontrivial idempotents. -/
@[expose] def bindPort (ps ks : List Port) (phase : Nat) :
    (k : Port) → k ∈ ps → Term S (viewCtx S r ps ks) [] phase phase (.alg r) .pub
  | (false, i), h =>
    .ret (Nat.le_refl _) (.phiVar (external S r ps (false, i) h ks) .nil)
  | (true, i), h =>
    .gammaMux .nil (.phiVar (external S r ps (true, i) h ks) .nil)
      (.ret (Nat.le_refl _) (.litAlg r (S.ring r).one .nil))
      (.ret (Nat.le_refl _) (.litAlg r (S.ring r).zero .nil))

private theorem bindPort_eval (env : Nat → S.Carrier r) (guard : Nat → Bool)
    (ps ks : List Port) (phase : Nat) (φ : PhiEnv (inputCtx S r ps))
    (agree : ∀ k (h : k ∈ ps), lookupPhi φ (rawVar S r k ps h) = inputValue S r env guard k)
    (k : Port) (h : k ∈ ps) (st : MachineState) :
    (evalSem (viewEnv S r ps φ env guard ks) .nil st (bindPort S r ps ks phase k h)).1 =
      .ok (portValue S r env guard k) st := by
  obtain ⟨b,i⟩ := k
  cases b
  · exact congrArg (fun x : S.Carrier r => StepOutcome.ok x st)
      (external_eval S r env guard ps φ agree (false, i) h ks)
  · have he : lookupPhi (ty := .bool) (viewEnv S r ps φ env guard ks)
        (external S r ps (true, i) h ks) = guard i :=
      external_eval S r env guard ps φ agree (true, i) h ks
    simp only [bindPort, evalSem, evalExpr, he, portValue]
    cases guard i <;> rfl

@[expose] def prepare (ps : List Port) (phase : Nat) (ty : Ty S) :
    (ks : List Port) → (∀ k ∈ ks, k ∈ ps) →
    Term S (viewCtx S r ps ks) [] phase phase ty .pub →
    Term S (inputCtx S r ps) [] phase phase ty .pub
  | [], _, t => t
  | k :: ks, h, t =>
    prepare ps phase ty ks (fun a ha => h a (.tail k ha))
      (.letPhi .nil (bindPort S r ps ks phase k (h k (.head ks))) t)

private theorem prepare_eval (ps : List Port) (phase : Nat) (ty : Ty S)
    (env : Nat → S.Carrier r) (guard : Nat → Bool) (st : MachineState)
    (φ : PhiEnv (inputCtx S r ps))
    (agree : ∀ k (h : k ∈ ps), lookupPhi φ (rawVar S r k ps h) = inputValue S r env guard k) :
    ∀ (ks : List Port) (h : ∀ k ∈ ks, k ∈ ps) (t : Term S (viewCtx S r ps ks) [] phase phase ty .pub),
    (evalSem φ .nil st (prepare S r ps phase ty ks h t)).1 =
      (evalSem (viewEnv S r ps φ env guard ks) .nil st t).1
  | [], _, _ => rfl
  | k :: ks, h, t => by
    rw [prepare, prepare_eval ps phase ty env guard st φ agree ks]
    have he := bindPort_eval S r env guard ps ks phase φ agree k (h k (.head ks)) st
    simp only [evalSem, splitDeltaEnv, he]
    rfl

private theorem prepare_cells (ps : List Port) (phase : Nat) (ty : Ty S) (n : Nat) :
    ∀ (ks : List Port) (h : ∀ k ∈ ks, k ∈ ps) (t : Term S (viewCtx S r ps ks) [] phase phase ty .pub),
    (∀ pd, (costStaticCircuitEnv pd [] t).committedCells = n) →
      (costStaticCircuit (prepare S r ps phase ty ks h t)).committedCells = n
  | [], _, _, h => h _
  | (b, i) :: ks, h, t, ih => by
    rw [prepare]
    apply prepare_cells ps phase ty n ks
    intro pd
    cases b <;> simp only [bindPort, costStaticCircuitEnv, CircuitMetrics.seq,
      CircuitMetrics.zero, Nat.zero_add] <;> exact ih _

@[expose] def stack : List Bool → List (BindEntry S)
  | [] => []
  | b :: bs => ⟨if b then .downPos (.alg r) else .alg r, .omega, .pub⟩ :: stack bs

@[expose] def unused : (bs : List Bool) → UnusedCtx (stack S r bs)
  | [] => .nil
  | _ :: bs => .cons rfl (unused bs)

@[expose] def share : (bs : List Bool) →
    SplitCtx (stack S r bs) (stack S r bs) (stack S r bs)
  | [] => .nil
  | _ :: bs => .cons (by decide) (by decide) (share bs)

private theorem share_eq : (bs : List Bool) → (δ : DeltaEnv (stack S r bs)) →
    splitDeltaEnv (share S r bs) δ = (δ, δ)
  | [], .nil => rfl
  | b :: bs, .cons v δ => by
    change (let (δ₁, δ₂) := splitDeltaEnv (share S r bs) δ
            (DeltaEnv.cons v δ₁, DeltaEnv.cons v δ₂)) = (DeltaEnv.cons v δ, DeltaEnv.cons v δ)
    rw [share_eq bs δ]

abbrev Wire (ps : List Port) (bs : List Bool) :=
  Expr S (viewCtx S r ps ps) (stack S r bs) (.alg r) .pub

@[expose] def viewVar (ps : List Port) (key : Port) :
    (ks : List Port) → Option (PhiVar (viewCtx S r ps ks) (.alg r) .pub)
  | [] => none
  | k :: ks =>
    if key = k then some (.here rfl)
    else (viewVar ps key ks).map PhiVar.there

@[expose] def port (ps : List Port) (bs : List Bool) (key : Port) : Wire S r ps bs :=
  match viewVar S r ps key ps with
  | some v => .phiVar v (unused S r bs)
  | none => .litAlg r (S.ring r).zero (unused S r bs)

private theorem viewVar_eval (ps : List Port) (φ : PhiEnv (inputCtx S r ps))
    (env : Nat → S.Carrier r) (guard : Nat → Bool)
    (key : Port) : ∀ (ks : List Port), key ∈ ks →
      ∃ v, viewVar S r ps key ks = some v ∧
        lookupPhi (viewEnv S r ps φ env guard ks) v = portValue S r env guard key
  | [], h => False.elim (List.not_mem_nil h)
  | k :: ks, h => by
    by_cases eq : key = k
    · subst k; exact ⟨.here rfl, by simp only [viewVar, ↓reduceIte], rfl⟩
    · obtain ⟨v,hv,he⟩ := viewVar_eval ps φ env guard key ks ((List.mem_cons.mp h).resolve_left eq)
      exact ⟨.there v, by simp only [viewVar, eq, ↓reduceIte, hv]; rfl, he⟩

private theorem port_eval (ps : List Port) (bs : List Bool) (φ : PhiEnv (inputCtx S r ps))
    (env : Nat → S.Carrier r)
    (guard : Nat → Bool) (δ : DeltaEnv (stack S r bs)) (key : Port) (h : key ∈ ps) :
    evalExpr (viewEnv S r ps φ env guard ps) δ (port S r ps bs key) = portValue S r env guard key := by
  obtain ⟨v, hv, he⟩ := viewVar_eval S r ps φ env guard key ps h
  simp only [port, hv, evalExpr, he]
  rfl

abbrev Ref (bs : List Bool) :=
  DeltaVar (stack S r bs) (.alg r) .pub ⊕ DeltaVar (stack S r bs) (.downPos (.alg r)) .pub

@[expose] def refAt : (bs : List Bool) → Nat → Option (Ref S r bs)
  | [], _ => none
  | false :: bs, 0 => some (.inl (.here rfl rfl (unused S r bs)))
  | true :: bs, 0 => some (.inr (.here rfl rfl (unused S r bs)))
  | _ :: bs, i+1 => (refAt bs i).map (Sum.map (DeltaVar.there rfl) (DeltaVar.there rfl))

@[expose] def readAt (ps : List Port) (bs : List Bool) (i : Nat) : Wire S r ps bs :=
  match refAt S r bs i with
  | some (.inl v) => .deltaVar v
  | some (.inr v) => .readCommitted (.deltaVar v)
  | none => .litAlg r (S.ring r).zero (unused S r bs)

-- The environment is a stack, whereas wire indices are chronological.
-- Project the stack into precisely the array used by the executable evaluator.
@[expose] def values : (bs : List Bool) → DeltaEnv (stack S r bs) → Array (S.Carrier r)
  | [], .nil => #[]
  | false :: bs, .cons v δ => (values bs δ).push v
  | true :: bs, .cons v δ => (values bs δ).push (show CommittedCell (S.Carrier r) from v).val

private theorem values_cons {b : Bool} {bs : List Bool}
    (δ : DeltaEnv (stack S r bs)) (v : EntryDenote
        (Sig := S) ⟨if b then .downPos (.alg r) else .alg r, .omega, .pub⟩) :
    ∃ y, values S r (b :: bs) (.cons v δ) = (values S r bs δ).push y := by
  cases b <;> exact ⟨_, rfl⟩

private theorem values_size : (bs : List Bool) → (δ : DeltaEnv (stack S r bs)) →
    (values S r bs δ).size = bs.length
  | [], .nil => rfl
  | b :: bs, .cons v δ => by
    obtain ⟨y, he⟩ := values_cons S r (b := b) δ v
    rw [he, Array.size_push, values_size bs δ, List.length_cons]

private theorem readAt_eval (ps : List Port) (φ : PhiEnv (viewCtx S r ps ps)) :
    (bs : List Bool) → (δ : DeltaEnv (stack S r bs)) → (i j : Nat) →
    i + j + 1 = bs.length →
    evalExpr φ δ (readAt S r ps bs i) = (values S r bs δ).getD j (S.ring r).zero
  | [], .nil, _, _, h => by cases h
  | b :: bs, .cons v δ, 0, j, h => by
    have hj : j = (values S r bs δ).size := by
      rw [values_size]
      exact Nat.succ.inj ((Nat.zero_add j ▸ h) : j + 1 = bs.length + 1)
    rw [hj]
    have push (vs : Array (S.Carrier r)) (x : S.Carrier r) :
        x = (vs.push x).getD vs.size (S.ring r).zero := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_size]; rfl
    cases b
    · exact push (values S r bs δ) v
    · exact push (values S r bs δ) (show CommittedCell _ from v).val
  | b :: bs, .cons v δ, i+1, j, h => by
    have ht : i + j + 1 = bs.length := by
      rw [Nat.succ_add] at h
      exact Nat.succ.inj h
    have hj : j < (values S r bs δ).size := by
      rw [values_size, ← ht]
      exact Nat.lt_succ_of_le (Nat.le_add_left _ _)
    have lookup : (values S r (b :: bs) (.cons v δ)).getD j (S.ring r).zero =
        (values S r bs δ).getD j (S.ring r).zero := by
      obtain ⟨y, he⟩ := values_cons S r (b := b) δ v
      rw [he, Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hj,
        Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj]
    rw [lookup, ← readAt_eval ps φ bs δ i j ht]
    unfold readAt
    simp only [refAt]
    cases refAt S r bs i with
    | none => rfl
    | some x => cases x <;> rfl

@[expose] def wire (ps : List Port) (bs : List Bool) (i : Nat) : Wire S r ps bs :=
  if i < bs.length then readAt S r ps bs (bs.length - 1 - i)
  else .litAlg r (S.ring r).zero (unused S r bs)

private theorem wire_eval (ps : List Port) (bs : List Bool)
    (φ : PhiEnv (viewCtx S r ps ps)) (δ : DeltaEnv (stack S r bs)) (i : Nat) :
    evalExpr φ δ (wire S r ps bs i) = (values S r bs δ).getD i (S.ring r).zero := by
  unfold wire
  split
  · rename_i hi
    exact readAt_eval S r ps φ bs δ _ i
      (by rw [Nat.sub_add_cancel (Nat.le_sub_one_of_lt hi), Nat.sub_add_cancel (Nat.zero_lt_of_lt hi)])
  · rename_i hi
    have hsize : ¬ i < (values S r bs δ).size := by rw [values_size]; exact hi
    rw [Array.getD, dite_eq_right hsize]
    rfl

@[expose] def gate (ps : List Port) (bs : List Bool) (op : PolNodeOp (S.Carrier r)) :
    Wire S r ps bs :=
  let w := wire S r ps bs
  let sp := share S r bs
  match op with
  | .input i => port S r ps bs (false, i)
  | .const c => .litAlg r c (unused S r bs)
  | .add i j => .algBin .add sp (w i) (w j)
  | .sub i j => .algBin .sub sp (w i) (w j)
  | .mul i j => .algBin .mul sp (w i) (w j)
  | .scale c i => .algScale c (w i)
  | .mux k i j => .algBin .add sp (w j)
      (.algBin .mul sp (port S r ps bs (true, k)) (.algBin .sub sp (w i) (w j)))

private theorem gate_eval (ps : List Port) (bs : List Bool) (φ : PhiEnv (inputCtx S r ps))
    (env : Nat → S.Carrier r)
    (guard : Nat → Bool) (δ : DeltaEnv (stack S r bs)) (op : PolNodeOp (S.Carrier r))
    (h : ∀ k ∈ portsOf op, k ∈ ps) :
    evalExpr (viewEnv S r ps φ env guard ps) δ (gate S r ps bs op) =
      evalNodeOp (S.ring r) env guard
        (fun i => (values S r bs δ).getD i (S.ring r).zero) op := by
  cases op with
  | input i => exact port_eval S r ps bs φ env guard δ (false, i) (h _ (.head _))
  | mux k i j =>
    simp only [gate, evalExpr, share_eq, evalAlgBin, wire_eval, evalNodeOp,
      port_eval S r ps bs φ env guard δ (true, k) (h _ (.head _)), portValue]
    cases guard k
    · simp only [Bool.false_eq_true, ↓reduceIte, (S.ring r).zero_mul, (S.ring r).add_zero]
      rfl
    · simp only [↓reduceIte, (S.ring r).one_mul]
      rw [(S.ring r).add_comm, (S.ring r).add_assoc, (S.ring r).add_left_neg, (S.ring r).add_zero]
  | _ => simp only [gate, evalExpr, share_eq, evalAlgBin, wire_eval, evalNodeOp] <;> rfl

/-- Right-nested products preserve the full output list, including repeated indices. -/
@[expose] def resultTy : List Nat → Ty S
  | [] => .unit
  | _ :: os => .prod (.alg r) (resultTy os)

@[expose] def unpack : (os : List Nat) → (resultTy S r os).denote → List (S.Carrier r)
  | [], _ => []
  | _ :: os, x => x.1 :: unpack os x.2

@[expose] def outputs (ps : List Port) (bs : List Bool) :
    (os : List Nat) → Expr S (viewCtx S r ps ps) (stack S r bs) (resultTy S r os) .pub
  | [] => .litUnit (unused S r bs)
  | i :: os => .pair (share S r bs) (wire S r ps bs i) (outputs ps bs os)

private theorem outputs_eval (ps : List Port) (bs : List Bool)
    (φ : PhiEnv (viewCtx S r ps ps)) (δ : DeltaEnv (stack S r bs)) :
    (os : List Nat) → unpack S r os (evalExpr φ δ (outputs S r ps bs os)) =
      os.map (fun i => (values S r bs δ).getD i (S.ring r).zero)
  | [] => rfl
  | _ :: os => by
    simp only [outputs, evalExpr, share_eq, unpack, wire_eval, outputs_eval ps bs φ δ os, List.map]

@[expose] def emit (ps : List Port) (os : List Nat) (phase : Nat) :
    (ns : List (PolNode (S.Carrier r))) → List Bool → (bs : List Bool) →
    Term S (viewCtx S r ps ps) (stack S r bs) phase phase (resultTy S r os) .pub
  | [], _, bs => .ret (Nat.le_refl _) (outputs S r ps bs os)
  | nd :: ns, mask, bs =>
    let rhs := gate S r ps bs nd.op
    if mask.headD false then
      .shiftCommit .localProver (UInt64.ofNat bs.length) .omega ⟨by decide, by decide⟩
        (share S r bs) rhs (emit ps os phase ns mask.tail (true :: bs))
    else
      .letNeed .omega ⟨by decide, by rfl⟩
        (share S r bs) rhs (emit ps os phase ns mask.tail (false :: bs))

private theorem emit_cells (ps : List Port) (os : List Nat) (phase : Nat) :
    (ns : List (PolNode (S.Carrier r))) → (mask bs : List Bool) → ns.length = mask.length →
    (pd dd : List Nat) →
    (costStaticCircuitEnv pd dd (emit S r ps os phase ns mask bs)).committedCells =
      popcountBoolList mask
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => by cases h
  | _ :: ns, b :: mask, bs, h, pd, dd => by
    cases b <;> simp only [emit, List.headD, List.tail, Bool.false_eq_true, ↓reduceIte,
      costStaticCircuitEnv, CircuitMetrics.seq, CircuitMetrics.zero, popcountBoolList] <;>
      exact congrArg (Nat.add _) (emit_cells ps os phase ns mask _ (Nat.succ.inj h) pd _)

private theorem emit_eval (ps : List Port) (os : List Nat) (phase : Nat)
    (φ : PhiEnv (inputCtx S r ps))
    (env : Nat → S.Carrier r) (guard : Nat → Bool) :
    (ns : List (PolNode (S.Carrier r))) → (mask bs : List Bool) →
    (∀ k ∈ portRefs ns, k ∈ ps) → (δ : DeltaEnv (stack S r bs)) → (st : MachineState) →
    (outcomeVal (evalSem (viewEnv S r ps φ env guard ps) δ st
      (emit S r ps os phase ns mask bs)).1).map (unpack S r os) =
    some (os.map (fun i => (evalDagArray (S.ring r) env guard
      (values S r bs δ) ns).getD i (S.ring r).zero))
  | [], _, bs, _, δ, _ => by
    exact congrArg some (outputs_eval S r ps bs (viewEnv S r ps φ env guard ps) δ os)
  | nd :: ns, mask, bs, h, δ, st => by
    have hOp : ∀ k ∈ portsOf nd.op, k ∈ ps := fun k hk => h k (List.mem_append_left _ hk)
    have ht : ∀ k ∈ portRefs ns, k ∈ ps := fun k hk => h k (List.mem_append_right _ hk)
    cases hb : mask.headD false <;>
      simp only [emit, hb, Bool.false_eq_true, ↓reduceIte, evalSem, share_eq,
        gate_eval S r ps bs φ env guard δ nd.op hOp, evalDagArray] <;>
      first | exact emit_eval ps os phase φ env guard ns mask.tail (false :: bs) ht _ _
            | exact emit_eval ps os phase φ env guard ns mask.tail (true :: bs) ht _ _

end Lower

open Lower

/-- Compile a public DAG once. Supply the open ring inputs and Boolean
selectors via Lower.inputs. Like Stage's public terms, local commitments
append their encodings to the transcript. The value theorem abstracts
over those transcript differences. Core's execution cost charges for each binder. -/
@[expose] def lowerCutAssign (S : AlgSig) (r : S.Regime) (phase : Nat)
    (d : PolDag (S.Carrier r)) (cert : CutAssignCert) :
    Term S (inputCtx S r (ports d.nodes)) [] phase phase (resultTy S r d.outputs) .pub :=
  prepare S r (ports d.nodes) phase _ (ports d.nodes) (fun _ hk => hk)
    (emit S r (ports d.nodes) d.outputs phase d.nodes cert.cutMask [])

private theorem eval_from_ports (S : AlgSig) (r : S.Regime) (phase : Nat)
    (d : PolDag (S.Carrier r)) (cert : CutAssignCert)
    (env : Nat → S.Carrier r) (guard : Nat → Bool) (st : MachineState)
    (φ : PhiEnv (inputCtx S r (ports d.nodes)))
    (agree : ∀ k (h : k ∈ ports d.nodes),
      lookupPhi φ (rawVar S r k (ports d.nodes) h) = inputValue S r env guard k) :
    (outcomeVal (evalSem φ .nil st
      (lowerCutAssign S r phase d cert)).1).map (unpack S r d.outputs) =
        some (evalPolDag (S.ring r) env guard d) := by
  erw [lowerCutAssign, prepare_eval S r _ phase _ env guard st φ agree]
  exact emit_eval S r (ports d.nodes) d.outputs phase φ env guard d.nodes cert.cutMask []
    (fun _ hk => List.mem_eraseDups.mpr hk) .nil st

/-- Every well-typed caller environment, even one not built by `inputs`,
induces a Boolean-valued guard function at the actual Core boundary. -/
theorem lowerCutAssign_all_inputs (S : AlgSig) (r : S.Regime) (phase : Nat)
    (d : PolDag (S.Carrier r)) (cert : CutAssignCert)
    (φ : PhiEnv (inputCtx S r (ports d.nodes))) (st : MachineState) :
    (outcomeVal (evalSem φ .nil st
      (lowerCutAssign S r phase d cert)).1).map (unpack S r d.outputs) =
        some (evalPolDag (S.ring r) (readInputs S r (ports d.nodes) φ)
          (readGuards S r (ports d.nodes) φ) d) :=
  eval_from_ports S r phase d cert _ _ st φ (readPorts S r _ φ)

theorem lowerCutAssign_evalSem (S : AlgSig) (r : S.Regime) (phase : Nat)
    (d : PolDag (S.Carrier r)) (cert : CutAssignCert)
    (env : Nat → S.Carrier r) (guard : Nat → Bool) (st : MachineState) :
    (outcomeVal (evalSem (inputs S r (ports d.nodes) env guard) .nil st
      (lowerCutAssign S r phase d cert)).1).map (unpack S r d.outputs) =
        some (evalPolDag (S.ring r) env guard d) := by
  exact eval_from_ports S r phase d cert env guard st _ (fun k h => rawVar_eval S r env guard k _ h)

theorem lowerCutAssign_committedCells (S : AlgSig) (r : S.Regime) (phase : Nat)
    (d : PolDag (S.Carrier r)) (cert : CutAssignCert) (h : d.nodes.length = cert.cutMask.length) :
    (costStaticCircuit (lowerCutAssign S r phase d cert)).committedCells = cert.cutMask.countP id := by
  rw [← popcountBoolList_eq_countP]
  exact prepare_cells S r _ phase _ _ _ _ _ (fun pd => emit_cells S r _ _ phase d.nodes cert.cutMask [] h pd [])

theorem checkCutFeasible_lower_sound (S : AlgSig) (r : S.Regime) [DecidableEq (S.Carrier r)]
    (phase : Nat) (before after : PolDag (S.Carrier r)) (cert : CutAssignCert)
    (ok : checkCutFeasible before after cert = true) :
    (costStaticCircuit (lowerCutAssign S r phase after cert)).committedCells = cert.cutMask.countP id ∧
    ∀ env guard st, (outcomeVal (evalSem (inputs S r (ports after.nodes) env guard) .nil st
      (lowerCutAssign S r phase after cert)).1).map (unpack S r after.outputs) =
        some (evalPolDag (S.ring r) env guard before) := by
  refine ⟨lowerCutAssign_committedCells S r phase after cert ?_, ?_⟩
  · have hm : cert.cutMask = polMaskOfDag after :=
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    rw [hm, polMaskOfDag, List.length_map]
  · intro env guard st
    rw [lowerCutAssign_evalSem, (checkCutFeasible_sound (S.ring r) before after cert ok).1]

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
  ⟨rfl, rfl⟩

/-- A live selector raises a quadratic arm to degree three. A cut on
the product brings the mux back under the degree-two cap. -/
theorem mux_cut_degree :
    let ns : List (PolNode Int) :=
      [⟨.input 4, .neg⟩, ⟨.mul 0 0, .neg⟩, ⟨.mux 8 0 1, .neg⟩]
    (sweepDagChecked ns ⟨[false, false, false], 2⟩).ok = false ∧
    (sweepDagChecked ns ⟨[false, false, false], 3⟩).maxRawDeg = 3 ∧
    (sweepDagChecked ns ⟨[false, true, false], 2⟩).ok = true :=
  ⟨rfl, rfl, rfl⟩

end Aurora.Rewrite.CutAssign

end
