module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ABTAndCAM.PackedScope
public import Aurora.Core.ABTAndCAM.CutValue

public section
namespace Aurora.Core.ABT

/-- Both evaluation and conversion consult the body's authoritative seal bit. -/
abbrev GlobalEnv := Nat → Option (ABT × Bool)

/-- Per-phase Controlled-Unfolding symbol allowlist (`U c = true` unlocks sealed symbol `c`). -/
abbrev UnfoldSet := Nat → Bool

/-- Gratzer / `AnTT` upward phase consistency for transparent definitions: any definition whose
public symbol may be referenced transparently (`isSealed = false`) contains no hidden sealed symbols. -/
@[expose] def EnvSealConsistent (E : GlobalEnv) : Prop :=
  ∀ (id : Nat) (body : ABT), E id = some (body, false) → (summaryOf body).sealSym = false

/-- Closed concrete witness establishing `EnvSealConsistent` for a ground-literal environment. -/
theorem envSealConsistent_lit_witness :
    EnvSealConsistent (fun id => if id = 0 then some (.node (.Prim64 (.lit 42)) .nil, false) else none) := by
  intro id body h
  by_cases h0 : id = 0
  · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true] at h
    subst h
    rfl
  · simp only [h0, ↓reduceIte] at h
    cases h

/-- Extract a ground 64-bit literal from an `ABT` node if present. -/
@[expose] def asPrimLit64? (t : ABT) : Option UInt64 :=
  match t with
  | .bvar _ => none
  | .node op _ =>
    match op with
    | .Prim64 p =>
      match p with
      | .lit w => some w
      | .bin _ => none
    | .Univ _ _ | .Hom | .Coh _ | .Data _ _ | .Con _ _ | .ElimPos _ _
    | .Codata _ _ | .Cocase _ | .Obs _ _ | .Isect _ | .Shift _ | .Cut _
    | .Const _ | .CertCut _ => none

/-- Extract the 1st and 2nd child of a binary `[0, 0]` child spine. -/
@[expose] def unpackBinKids (kids : ScopedKids [0, 0]) : ABT × ABT :=
  match kids with
  | .cons _ a₁ (.cons _ a₂ .nil) => (a₁, a₂)

/-- Extract `(prod, ty, consBody)` of a polarized `[0, 0, 1]` `Cut` child spine. -/
@[expose] def unpackCutKids (kids : ScopedKids [0, 0, 1]) : ABT × ABT × ABT :=
  match kids with
  | .cons _ prod (.cons _ ty (.cons _ consBody .nil)) => (prod, ty, consBody)

/-- Evaluate a binary `BinPrim64` node after its two children have been reduced. -/
@[expose] def evalPrimBinNode (bop : BinPrim64) (kids' : ScopedKids [0, 0]) : ABT :=
  let (a₁, a₂) := unpackBinKids kids'
  match asPrimLit64? a₁ with
  | none => .node (.Prim64 (.bin bop)) kids'
  | some w₁ =>
    match asPrimLit64? a₂ with
    | none => .node (.Prim64 (.bin bop)) kids'
    | some w₂ => .node (.Prim64 (.lit (bop.eval w₁ w₂))) .nil

/-- Only unbound arguments may be evaluated before a head step. A cut
demands its producer only at the two producer-focused signs. Type annotations,
suspended consumers and the code of a thunk are never run speculatively. -/
@[expose] def evalKid (op : KernelOp) (index binders : Nat) : Bool :=
  if binders = 0 then
    match op with
    | .Cut pol => if index = 0 then pol.isProducerFocused else false
    | .Cocase _ | .Shift .upM0K | .Shift .upM0L | .Shift .upGM0 | .Shift .boxDeLaM => false
    | _ => true
  else false

@[expose] def evalKids (op : KernelOp) (f : ABT → ABT) :
    {ks : List Nat} → Nat → ScopedKids ks → ScopedKids ks
  | _, _, .nil => .nil
  | _, i, .cons k body rest =>
    .cons k (if evalKid op i k then f body else body) (evalKids op f (i + 1) rest)

/-- Reject inconsistent seal annotations, even when the phase would
otherwise allow unfolding. This preserves the phase filter for terms with
no annotated seals, including terms presented by untrusted callers. -/
@[expose] def lookupControlled (E : GlobalEnv) (sym : SymRef) : Option ABT :=
  match E sym.id with
  | some (body, envSealed) => if envSealed = sym.isSealed then some body else none
  | none => none

/-- Head reduction after exactly the demanded children have been evaluated. -/
@[expose] def evalControlledHead (E : GlobalEnv) (U : UnfoldSet) (evalRec : ABT → ABT) :
    (op : KernelOp) → ScopedKids op.valence → ABT
  | .Const sym, kids' =>
    let mayOpen := if sym.isSealed then U sym.id else true
    if mayOpen then
      match lookupControlled E sym with
      | some body => evalRec body
      | none => .node (.Const sym) kids'
    else
      .node (.Const sym) kids'
  | .Cut pol, kids' =>
    let (prod, _, consBody) := unpackCutKids kids'
    if Judge.betaCutAllowed pol prod then
      evalRec (substAtFast 0 prod consBody)
    else .node (.Cut pol) kids'
  | .Prim64 (.lit w), kids' =>
    .node (.Prim64 (.lit w)) kids'
  | .Prim64 (.bin bop), kids' =>
    evalPrimBinNode bop kids'
  | .Univ lvl g, kids'    => .node (.Univ lvl g) kids'
  | .Hom, kids'           => .node .Hom kids'
  | .Coh n, kids'         => .node (.Coh n) kids'
  | .Data d n, kids'      => .node (.Data d n) kids'
  | .Con tag n, kids'     => .node (.Con tag n) kids'
  | .ElimPos p bs, kids'  => .node (.ElimPos p bs) kids'
  | .Codata c n, kids'    => .node (.Codata c n) kids'
  | .Cocase as, kids'     => .node (.Cocase as) kids'
  | .Obs s n, kids'       => .node (.Obs s n) kids'
  | .Isect f, kids'       => .node (.Isect f) kids'
  | .Shift adj, kids'     => .node (.Shift adj) kids'
  | .CertCut j, kids'     => .node (.CertCut j) kids'

/-- Fueled Controlled-Unfolding δβ-evaluator (structurally recursive on `fuel : Nat`):
- `.Const sym` requires consistent seals and phase permission for sealed entries.
- `.Cut pol` suspends the consumer until the same β guard as the conversion judge holds.
- `.Prim64` reduces ground 64-bit arithmetic and bitwise operations. -/
@[expose] def evalControlled (E : GlobalEnv) (U : UnfoldSet) : Nat → ABT → ABT
  | 0, t => t
  | fuel + 1, t =>
    match t with
    | .bvar i => .bvar i
    | .node op kids =>
      evalControlledHead E U (evalControlled E U fuel) op
        (evalKids op (evalControlled E U fuel) 0 kids)

/-! ## A shared, lazy table per recursion depth

A global environment is a function on unbounded natural numbers. Allocate
only requested paths, without enumerating declarations or forcing unused
bodies. Beyond the cached digits, call the original function on the suffix.
A thunk caches the answer even when that answer is a failed check.

The table and each layer are data passed as arguments, never values captured
by a returned function: the compiler moves such captured values into the
function body and would rebuild them on every call. -/
namespace GlobalMemo

private inductive Table (α : Type) where
  | leaf (f : Nat → α)
  | fork (f : Nat → α) (zero : Thunk α) (kids : Array (Thunk (Table α)))

private def build {α : Type} : Nat → (Nat → α) → Table α
  | 0, f => .leaf f
  | n+1, f => .fork f (Thunk.mk fun _ => f 0)
      (Array.ofFn fun (j : Fin 4) => Thunk.mk fun _ => build n (fun i => f (4*i + j.val)))

private def Table.get {α : Type} : Table α → Nat → α
  | .leaf f, i => f i
  | .fork f z kids, i =>
    if _h : i = 0 then z.get
    else match kids[i % 4]? with
      | some t => t.get.get (i / 4)
      | none => f i
termination_by _ i => i
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by decide)

private theorem lookup {α : Type} (n : Nat) (f : Nat → α) (i : Nat) :
    (build n f).get i = f i := by
  induction n generalizing f i with
  | zero => rw [build, Table.get]
  | succ n ih =>
    rw [build, Table.get]
    split
    · next h => subst h; rfl
    · rw [Array.getElem?_ofFn, dite_eq_left (Nat.mod_lt _ (by decide))]
      dsimp only [Thunk.get]
      rw [ih, Nat.div_add_mod]

private def key (s : SymRef) : Nat :=
  8*s.id + (if s.isSealed then 4 else 0) +
    match s.mode with | .L => 0 | .K => 1 | .M0 => 2 | .G => 3

private def symbol (i : Nat) : SymRef :=
  ⟨i/8, decide (4 ≤ i%8), match (i%8)%4 with | 0 => .L | 1 => .K | 2 => .M0 | _ => .G⟩

/-- A function on terms whose answers at global references are shared. The
table is allocated at the first lookup of a reference. -/
structure Memo (β : ABT → Type) where
  private rows : Thunk (Table ((s : SymRef) × β (.node (.Const s) .nil)))
  base : (t : ABT) → β t

/-- The table is shared only among identical full references, at a fixed
environment, phase, mode, stratum and remaining fuel. -/
def share {β : ABT → Type} (f : (t : ABT) → β t) : Memo β :=
  ⟨Thunk.mk fun _ => build 33 fun i => ⟨symbol i, f (.node (.Const (symbol i)) .nil)⟩, f⟩

def Memo.get {β : ABT → Type} (m : Memo β) : (t : ABT) → β t
  | .node (.Const s) .nil =>
    let x := m.rows.get.get (key s)
    if h : x.1 = s then h ▸ x.2 else m.base (.node (.Const s) .nil)
  | t => m.base t

theorem share_get {β : ABT → Type} (f : (t : ABT) → β t) : (share f).get = f := by
  funext t
  unfold Memo.get
  split
  · rename_i s
    have hx : (share f).rows.get.get (key s) =
        ⟨symbol (key s), f (.node (.Const (symbol (key s))) .nil)⟩ := lookup _ _ _
    dsimp only
    split
    · rename_i h
      revert h
      rw [hx]
      intro h
      dsimp only at h ⊢
      revert h
      generalize symbol (key s) = s'
      intro h
      subst h
      rfl
    · rfl
  · rfl

end GlobalMemo

/-- One layer is a function of the layer below, never of a value recomputed
inside the returned memo. The layer below is built when evaluation first
reaches it, so a small term costs no more layers than its depth. -/
@[noinline] private def evalLayer (E : GlobalEnv) (U : UnfoldSet)
    (prev : Thunk (GlobalMemo.Memo (fun _ => ABT))) : GlobalMemo.Memo (fun _ => ABT) :=
  GlobalMemo.share fun
    | .bvar i => .bvar i
    | .node op kids =>
      evalControlledHead E U prev.get.get op (evalKids op prev.get.get 0 kids)

private def evalLayers (E : GlobalEnv) (U : UnfoldSet) : Nat → GlobalMemo.Memo (fun _ => ABT)
  | 0 => GlobalMemo.share id
  | n+1 => evalLayer E U (Thunk.mk fun _ => evalLayers E U n)

mutual
  /-- What remains of a visit budget after scanning a term for global
  references. Zero means the term reaches the budget or has a reference.
  Reads only, allocates nothing. -/
  private def globalFreeLeft : Nat → ABT → Nat
    | 0, _ => 0
    | b+1, .bvar _ => b
    | _+1, .node (.Const _) _ => 0
    | b+1, .node _ kids => globalFreeLeftKids b kids
  termination_by structural _ t => t

  private def globalFreeLeftKids : Nat → {ks : List Nat} → ScopedKids ks → Nat
    | b, _, .nil => b
    | b, _, .cons _ x xs =>
      match globalFreeLeft b x with
      | 0 => 0
      | b => globalFreeLeftKids b xs
  termination_by structural _ _ ts => ts
end

private theorem evalLayers_get (E : GlobalEnv) (U : UnfoldSet) (n : Nat) :
    (evalLayers E U n).get = evalControlled E U n := by
  induction n with
  | zero => rw [evalLayers, GlobalMemo.share_get]; rfl
  | succ n ih =>
    rw [evalLayers, evalLayer, GlobalMemo.share_get]
    dsimp only [Thunk.get]
    rw [ih]
    funext t
    cases t <;> rfl

/-- Only global references are shared, so a small term without one keeps
the plain recursion, which builds no layers. -/
def evalControlledFast (E : GlobalEnv) (U : UnfoldSet) (n : Nat) (t : ABT) : ABT :=
  if globalFreeLeft 4096 t != 0 then evalControlled E U n t else (evalLayers E U n).get t

@[csimp] theorem evalControlled_csimp : @evalControlled = @evalControlledFast := by
  funext E U n t
  unfold evalControlledFast
  split
  · rfl
  · rw [evalLayers_get]

/-- Definitional conversion check under Controlled-Unfolding phase `U`. -/
@[expose] def convUnder (E : GlobalEnv) (U : UnfoldSet) (fuel : Nat) (a b : ABT) : Bool :=
  evalControlled E U fuel a == evalControlled E U fuel b

private theorem foldChildSummaries_sealSym_false :
    (children : List (Nat × CamSummary64)) →
    (CamSummary64.foldChildSummaries children).2.2.2.1 = false ↔
      ∀ p, p ∈ children → p.2.sealSym = false
  | [] => by simp [CamSummary64.foldChildSummaries]
  | (k, cs) :: rest => by
    simp only [CamSummary64.foldChildSummaries, Bool.or_eq_false_iff,
      foldChildSummaries_sealSym_false rest]
    constructor
    · rintro ⟨hcs, hrest⟩ p hp
      cases List.mem_cons.mp hp with
      | inl h => subst h; exact hcs
      | inr h => exact hrest p h
    · intro hall
      exact ⟨hall (k, cs) (.head _), fun p hp => hall p (.tail _ hp)⟩

private theorem node_sealSym_false_iff (op : KernelOp) (kids : ScopedKids op.valence) :
    (summaryOf (.node op kids)).sealSym = false ↔
      op.hasSealedHead = false ∧ ∀ p, p ∈ summaryKids kids → p.2.sealSym = false := by
  simp only [summaryOf, CamSummary64.ofNode, Bool.or_eq_false_iff,
    foldChildSummaries_sealSym_false]

mutual
  private theorem rename_preserves_no_sealSym (ξ : Nat → Nat) :
      (t : ABT) → (summaryOf t).sealSym = false → (summaryOf (rename ξ t)).sealSym = false
    | .bvar _, _ => rfl
    | .node op kids, h => by
      obtain ⟨hop, hkids⟩ := (node_sealSym_false_iff op kids).mp h
      exact (node_sealSym_false_iff op (renameKids ξ kids)).mpr
        ⟨hop, renameKids_preserves_no_sealSym ξ kids hkids⟩

  private theorem renameKids_preserves_no_sealSym (ξ : Nat → Nat) :
      {ks : List Nat} → (kids : ScopedKids ks) →
      (∀ p, p ∈ summaryKids kids → p.2.sealSym = false) →
      (∀ p, p ∈ summaryKids (renameKids ξ kids) → p.2.sealSym = false)
    | _, .nil, _, _, hp => by cases hp
    | _, .cons k body rest, hkids, p, hp => by
      cases List.mem_cons.mp hp with
      | inl heq =>
        subst heq
        exact rename_preserves_no_sealSym (liftRen k ξ) body (hkids (k, summaryOf body) (.head _))
      | inr htl =>
        exact renameKids_preserves_no_sealSym ξ rest (fun q hq => hkids q (.tail _ hq)) p htl
end

private theorem liftSubst_preserves_no_sealSym (k : Nat) (σ : Nat → ABT)
    (hσ : ∀ i, (summaryOf (σ i)).sealSym = false) (i : Nat) :
    (summaryOf (liftSubst k σ i)).sealSym = false := by
  unfold liftSubst
  by_cases hik : i < k
  · simp [hik, summaryOf, CamSummary64.ofBVar]
  · simp only [hik, ↓reduceIte]
    exact rename_preserves_no_sealSym (· + k) (σ (i - k)) (hσ (i - k))

mutual
  private theorem subst_preserves_no_sealSym (σ : Nat → ABT)
      (hσ : ∀ i, (summaryOf (σ i)).sealSym = false) :
      (t : ABT) → (summaryOf t).sealSym = false → (summaryOf (subst σ t)).sealSym = false
    | .bvar i, _ => hσ i
    | .node op kids, h => by
      obtain ⟨hop, hkids⟩ := (node_sealSym_false_iff op kids).mp h
      exact (node_sealSym_false_iff op (substKids σ kids)).mpr
        ⟨hop, substKids_preserves_no_sealSym σ hσ kids hkids⟩

  private theorem substKids_preserves_no_sealSym (σ : Nat → ABT)
      (hσ : ∀ i, (summaryOf (σ i)).sealSym = false) :
      {ks : List Nat} → (kids : ScopedKids ks) →
      (∀ p, p ∈ summaryKids kids → p.2.sealSym = false) →
      (∀ p, p ∈ summaryKids (substKids σ kids) → p.2.sealSym = false)
    | _, .nil, _, _, hp => by cases hp
    | _, .cons k body rest, hkids, p, hp => by
      cases List.mem_cons.mp hp with
      | inl heq =>
        subst heq
        exact subst_preserves_no_sealSym (liftSubst k σ)
          (liftSubst_preserves_no_sealSym k σ hσ) body (hkids (k, summaryOf body) (.head _))
      | inr htl =>
        exact substKids_preserves_no_sealSym σ hσ rest (fun q hq => hkids q (.tail _ hq)) p htl
end

private theorem substAt_preserves_no_sealSym (cutoff : Nat) (arg body : ABT)
    (hArg : (summaryOf arg).sealSym = false) (hBody : (summaryOf body).sealSym = false) :
    (summaryOf (substAt cutoff arg body)).sealSym = false := by
  apply subst_preserves_no_sealSym (substAtEnv cutoff arg) _ body hBody
  intro i
  unfold substAtEnv
  by_cases hlt : i < cutoff
  · simp [hlt, summaryOf, CamSummary64.ofBVar]
  · by_cases heq : i = cutoff
    · subst heq
      simp only [Nat.lt_irrefl, ↓reduceIte]
      exact rename_preserves_no_sealSym (· + i) arg hArg
    · simp [hlt, heq, summaryOf, CamSummary64.ofBVar]

private theorem unpackCutKids_no_sealSym (kids : ScopedKids [0, 0, 1])
    (hkids : ∀ p, p ∈ summaryKids kids → p.2.sealSym = false) :
    (summaryOf (unpackCutKids kids).1).sealSym = false ∧
    (summaryOf (unpackCutKids kids).2.2).sealSym = false := by
  match kids with
  | .cons _ prod (.cons _ _ (.cons _ consBody .nil)) =>
    refine ⟨hkids (0, summaryOf prod) (.head _), ?_⟩
    exact hkids (1, summaryOf consBody) (.tail _ (.tail _ (.head _)))

private theorem evalPrimBinNode_no_sealSym (bop : BinPrim64)
    (kids' : ScopedKids [0, 0])
    (hkids' : ∀ p, p ∈ summaryKids kids' → p.2.sealSym = false) :
    (summaryOf (evalPrimBinNode bop kids')).sealSym = false := by
  unfold evalPrimBinNode
  dsimp only
  cases asPrimLit64? (unpackBinKids kids').1 with
  | none => exact (node_sealSym_false_iff (.Prim64 (.bin bop)) kids').mpr ⟨rfl, hkids'⟩
  | some _ =>
    cases asPrimLit64? (unpackBinKids kids').2 with
    | none => exact (node_sealSym_false_iff (.Prim64 (.bin bop)) kids').mpr ⟨rfl, hkids'⟩
    | some _ => rfl

private theorem evalKids_from_term (op : KernelOp) (f₁ f₂ : ABT → ABT)
    (ihTerm : ∀ t : ABT, (summaryOf t).sealSym = false →
      (summaryOf (f₁ t)).sealSym = false ∧ f₁ t = f₂ t) :
    {ks : List Nat} → (i : Nat) → (kids : ScopedKids ks) →
      (∀ p, p ∈ summaryKids kids → p.2.sealSym = false) →
      (∀ p, p ∈ summaryKids (evalKids op f₁ i kids) → p.2.sealSym = false) ∧
      evalKids op f₁ i kids = evalKids op f₂ i kids
  | _, _, .nil, _ => ⟨(fun _ hp => by cases hp), rfl⟩
  | _, i, .cons k body rest, hAll => by
    have hBody0 : (summaryOf body).sealSym = false := hAll (k, summaryOf body) (.head _)
    have hBody :
        (summaryOf (if evalKid op i k then f₁ body else body)).sealSym = false ∧
        (if evalKid op i k then f₁ body else body) = (if evalKid op i k then f₂ body else body) := by
      split
      · exact ihTerm body hBody0
      · exact ⟨hBody0, rfl⟩
    obtain ⟨hRestSeal, hRestEq⟩ := evalKids_from_term op f₁ f₂ ihTerm (i + 1) rest
      (fun p hp => hAll p (.tail _ hp))
    refine ⟨fun p hp => ?_, ?_⟩
    · cases List.mem_cons.mp hp with
      | inl heq => subst heq; exact hBody.1
      | inr htl => exact hRestSeal p htl
    · rw [evalKids, evalKids, hBody.2, hRestEq]

private theorem evalControlledHead_preserves_and_agrees
    (E : GlobalEnv) (hEnv : EnvSealConsistent E) (U₁ U₂ : UnfoldSet)
    (f₁ f₂ : ABT → ABT)
    (ihTerm : ∀ t : ABT, (summaryOf t).sealSym = false →
      (summaryOf (f₁ t)).sealSym = false ∧ f₁ t = f₂ t)
    (op : KernelOp) (hop : op.hasSealedHead = false)
    (kids' : ScopedKids op.valence)
    (hkidsSeal : ∀ p, p ∈ summaryKids kids' → p.2.sealSym = false) :
    (summaryOf (evalControlledHead E U₁ f₁ op kids')).sealSym = false ∧
    evalControlledHead E U₁ f₁ op kids' = evalControlledHead E U₂ f₂ op kids' := by
  cases op with
  | Const sym =>
    have hNotSealed : sym.isSealed = false := hop
    simp only [evalControlledHead, lookupControlled, hNotSealed]
    have stuck := (node_sealSym_false_iff (.Const sym) kids').mpr ⟨hop, hkidsSeal⟩
    cases hLookup : E sym.id with
    | none => exact ⟨stuck, rfl⟩
    | some entry =>
      rcases entry with ⟨body, sealedFlag⟩
      cases sealedFlag
      · exact ihTerm body (hEnv sym.id body hLookup)
      · exact ⟨stuck, rfl⟩
  | Cut pol =>
    simp only [evalControlledHead, substAtFast_eq_substAt]
    split
    · obtain ⟨hProd, hCons⟩ := unpackCutKids_no_sealSym kids' hkidsSeal
      exact ihTerm _ (substAt_preserves_no_sealSym 0 _ _ hProd hCons)
    · exact ⟨(node_sealSym_false_iff (.Cut pol) kids').mpr ⟨hop, hkidsSeal⟩, rfl⟩
  | Prim64 p =>
    cases p with
    | lit w =>
      exact ⟨(node_sealSym_false_iff (.Prim64 (.lit w)) kids').mpr ⟨rfl, hkidsSeal⟩, rfl⟩
    | bin bop =>
      exact ⟨evalPrimBinNode_no_sealSym bop kids' hkidsSeal, rfl⟩
  | Univ _ _ | Hom | Coh _ | Data _ _ | Con _ _ | ElimPos _ _
  | Codata _ _ | Cocase _ | Obs _ _ | Isect _ | Shift _ | CertCut _ =>
    exact ⟨(node_sealSym_false_iff _ kids').mpr ⟨hop, hkidsSeal⟩, rfl⟩

private theorem evalControlled_preserves_and_agrees
    (E : GlobalEnv) (hEnv : EnvSealConsistent E) (U₁ U₂ : UnfoldSet) :
    (fuel : Nat) →
    ∀ t : ABT, (summaryOf t).sealSym = false →
      (summaryOf (evalControlled E U₁ fuel t)).sealSym = false ∧
      evalControlled E U₁ fuel t = evalControlled E U₂ fuel t
  | 0, _, h => ⟨h, rfl⟩
  | _ + 1, .bvar _, h => ⟨h, rfl⟩
  | fuel + 1, .node op kids, h => by
    have ihTerm := evalControlled_preserves_and_agrees E hEnv U₁ U₂ fuel
    obtain ⟨hop, hkids⟩ := (node_sealSym_false_iff op kids).mp h
    obtain ⟨hkidsSeal, hkidsEq⟩ :=
      evalKids_from_term op (evalControlled E U₁ fuel) (evalControlled E U₂ fuel) ihTerm 0 kids hkids
    simp only [evalControlled]
    rw [← hkidsEq]
    exact evalControlledHead_preserves_and_agrees E hEnv U₁ U₂
      (evalControlled E U₁ fuel) (evalControlled E U₂ fuel) ihTerm op hop
      (evalKids op (evalControlled E U₁ fuel) 0 kids) hkidsSeal

/-- **Fast-Filter Theorem 3 (`phase_invariant_of_no_sealSym`):**
Whenever `(summaryOf t).sealSym = false`, Controlled-Unfolding evaluation under phase `U₁`
produces the exact same normal form as under phase `U₂` for all fuel budgets — licensing
1-cycle phase-independent conversion memoization in `AuroraCAM`. -/
theorem phase_invariant_of_no_sealSym
    (E : GlobalEnv) (hEnv : EnvSealConsistent E) (U₁ U₂ : UnfoldSet) (fuel : Nat) (t : ABT)
    (hNoSeal : (summaryOf t).sealSym = false) :
    evalControlled E U₁ fuel t = evalControlled E U₂ fuel t :=
  (evalControlled_preserves_and_agrees E hEnv U₁ U₂ fuel t hNoSeal).2

/-- Conversion checking `convUnder` is likewise phase-invariant whenever both sides carry `sealSym = false`. -/
theorem convUnder_phase_invariant_of_no_sealSym
    (E : GlobalEnv) (hEnv : EnvSealConsistent E) (U₁ U₂ : UnfoldSet) (fuel : Nat) (a b : ABT)
    (hA : (summaryOf a).sealSym = false) (hB : (summaryOf b).sealSym = false) :
    convUnder E U₁ fuel a b = convUnder E U₂ fuel a b := by
  simp only [convUnder, phase_invariant_of_no_sealSym E hEnv U₁ U₂ fuel a hA,
    phase_invariant_of_no_sealSym E hEnv U₁ U₂ fuel b hB]

/-- **Sharpness Witness (`sealSym_phase_sensitive_witness`):**
When `(summaryOf t).sealSym = true`, evaluation genuinely depends on the unfolding phase `U`:
unlocking symbol `0` (`U₁ 0 = true`) unfolds and normalizes to `42`, whereas keeping symbol `0`
sealed (`U₂ 0 = false`) preserves the atomic neutral `.Const`. -/
theorem sealSym_phase_sensitive_witness :
    let sym : SymRef := { id := 0, isSealed := true, mode := .M0 }
    let t : ABT := .node (.Const sym) .nil
    let lit42 : ABT := .node (.Prim64 (.lit 42)) .nil
    let E : GlobalEnv := fun id => if id == 0 then some (lit42, true) else none
    let U₁ : UnfoldSet := fun _ => true
    let U₂ : UnfoldSet := fun _ => false
    (summaryOf t).sealSym = true ∧
    evalControlled E U₁ 2 t = lit42 ∧
    evalControlled E U₂ 2 t = t ∧
    evalControlled E U₁ 2 t ≠ evalControlled E U₂ 2 t := by
  intro sym t lit42 E U₁ U₂
  refine ⟨rfl, rfl, rfl, ?_⟩
  change lit42 ≠ t
  intro eq
  exact Bool.false_ne_true (congrArg (fun a => (summaryOf a).sealSym) eq)

end Aurora.Core.ABT
end
